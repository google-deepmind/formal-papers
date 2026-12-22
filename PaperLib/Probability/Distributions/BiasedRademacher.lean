/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Biased Rademacher Laws, Shifted Gaussian Sign Laws, and Strong Law

This module develops the one-parameter biased Rademacher family
`ProbabilityTheory.biasedRademacherMeasure p` on `ℝ`, assigning mass `(1 - p) / 2` to `-1` and
`(1 + p) / 2` to `1` for `p ∈ [-1, 1]` (with `p = 0` recovering
`TauCeti.Probability.rademacherMeasure`, and `p = ±1` giving the Dirac point masses
`Measure.dirac (±1)`), together with its exact realization as shifted Gaussian sign observables
and the resulting strong law of large numbers.

Specifically:
1. **Biased Rademacher measure and calculus**: total definition `biasedRademacherMeasure`,
   boundary identities (`biasedRademacherMeasure_zero`, `biasedRademacherMeasure_one`,
   `biasedRademacherMeasure_neg_one`), Bernoulli identification, probability characterization
   `isProbabilityMeasure_biasedRademacherMeasure_iff`, singleton masses, topological support,
   a.e. `±1` characterizations, Bochner integrability and exact integration, raw moments, variance
   `1 - p ^ 2`, cumulative distribution function, MGF, CGF, characteristic function, and `HasLaw`
   transfer theorems.
2. **Shifted 1D Gaussian sign laws**: for any `v ≠ 0`, `μ : ℝ`, and threshold `c : ℝ`, the sign
   observable `g ↦ Real.sign (g - c)` under `gaussianReal μ v` has law
   `biasedRademacherMeasure (TauCeti.Real.erf ((μ - c) / √(2 * v)))` (and in particular
   `TauCeti.Real.erf (-c / √(2 * v))` when `μ = 0`), with closed-form mean, variance, and power
   moments.
3. **Independent sequences and Strong Law of Large Numbers**: preservation of mutual and pairwise
   independence and identical distribution under `g ↦ Real.sign (g - c)`, plus almost-sure
   convergence of empirical averages to `p` for general pairwise-independent biased Rademacher
   sequences and to `TauCeti.Real.erf ((μ - c) / √(2 * v))` (and `TauCeti.Real.erf (-c / √(2 * v))`)
   for independent shifted Gaussian sign observables via `ProbabilityTheory.strong_law_ae`.
4. **Examples and boundary cases**: concrete evaluation at `p = 1 / 2`, an infinite-product
   standard Gaussian SLLN realization at `c = -√2`, the out-of-range parameter `p = 2`, the
   degenerate boundary `p = 1`, and the zero-variance Gaussian case `v = 0, c = 0`.

## Main declarations

* `ProbabilityTheory.biasedRademacherMeasure`, `ProbabilityTheory.biasedRademacherMeasure_def`,
  `ProbabilityTheory.biasedRademacherMeasure_zero`, `ProbabilityTheory.biasedRademacherMeasure_one`,
  `ProbabilityTheory.biasedRademacherMeasure_neg_one`,
  `ProbabilityTheory.biasedRademacherMeasure_eq_bernoulliMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_biasedRademacherMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_biasedRademacherMeasure_iff`.
* `ProbabilityTheory.biasedRademacherMeasure_singleton`,
  `ProbabilityTheory.support_biasedRademacherMeasure`,
  `ProbabilityTheory.support_biasedRademacherMeasure_eq_if`,
  `ProbabilityTheory.ae_mem_pair_biasedRademacherMeasure`,
  `ProbabilityTheory.ae_abs_eq_one_biasedRademacherMeasure`,
  `ProbabilityTheory.ae_sq_eq_one_biasedRademacherMeasure`,
  `ProbabilityTheory.integrable_biasedRademacherMeasure`,
  `ProbabilityTheory.eq_biasedRademacherMeasure`.
* `ProbabilityTheory.integral_biasedRademacherMeasure`,
  `ProbabilityTheory.integral_pow_biasedRademacherMeasure`,
  `ProbabilityTheory.integral_id_biasedRademacherMeasure`,
  `ProbabilityTheory.variance_id_biasedRademacherMeasure`,
  `ProbabilityTheory.cdf_biasedRademacherMeasure`,
  `ProbabilityTheory.mgf_id_biasedRademacherMeasure`,
  `ProbabilityTheory.cgf_id_biasedRademacherMeasure`,
  `ProbabilityTheory.charFun_biasedRademacherMeasure`.
* `ProbabilityTheory.ae_mem_pair_of_hasLaw_biasedRademacherMeasure`,
  `ProbabilityTheory.ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure`,
  `ProbabilityTheory.ae_sq_eq_one_of_hasLaw_biasedRademacherMeasure`,
  `ProbabilityTheory.integral_of_hasLaw_biasedRademacherMeasure`,
  `ProbabilityTheory.variance_of_hasLaw_biasedRademacherMeasure`.
* `ProbabilityTheory.hasLaw_sign_sub_gaussianReal`,
  `ProbabilityTheory.hasLaw_sign_sub_gaussianReal_zero`,
  `ProbabilityTheory.hasLaw_sign_add_gaussianReal`,
  `ProbabilityTheory.hasLaw_sign_add_gaussianReal_zero`,
  `ProbabilityTheory.HasLaw.sign_sub_gaussianReal`,
  `ProbabilityTheory.integral_sign_sub_gaussianReal`,
  `ProbabilityTheory.integral_sign_sub_gaussianReal_zero`,
  `ProbabilityTheory.variance_sign_sub_gaussianReal`.
* `ProbabilityTheory.tendsto_ae_empiricalMean_biasedRademacher`,
  `ProbabilityTheory.iIndepFun.tendsto_ae_empiricalMean_biasedRademacher`,
  `ProbabilityTheory.iIndepFun.sign_sub`, `ProbabilityTheory.pairwise_indepFun_sign_sub`,
  `ProbabilityTheory.identDistrib_sign_sub`, `ProbabilityTheory.identDistrib_sign_sub_of_hasLaw`,
  `ProbabilityTheory.tendsto_ae_empiricalMean_sign_sub_gaussianReal`,
  `ProbabilityTheory.tendsto_ae_empiricalMean_sign_sub_gaussianReal_zero`.
* `ProbabilityTheory.biasedRademacherMeasure_half_witness`,
  `ProbabilityTheory.exists_iIndepFun_sign_sub_stdGaussian_tendsto_ae`,
  `ProbabilityTheory.not_isProbabilityMeasure_biasedRademacherMeasure_two`,
  `ProbabilityTheory.biasedRademacherMeasure_one_boundary_witness`,
  `ProbabilityTheory.map_sign_sub_gaussianReal_zero_var_witness`.

## References

* Elena Agliari, Alberto Fachechi, Domenico Luongo, *A spectral approach to Hebbian-like neural
  networks*, arXiv:2401.16114 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Biased Rademacher law: definition, normalization, and support -/

/-- The biased Rademacher measure on `ℝ` with parameter `p : ℝ`, assigning mass
`ENNReal.ofReal ((1 - p) / 2)` to `-1` and `ENNReal.ofReal ((1 + p) / 2)` to `1`.

For `p ∈ [-1, 1]`, this is a probability measure with mean `p` and variance `1 - p ^ 2`; outside
`[-1, 1]`, the total mass strictly exceeds `1`. -/
def biasedRademacherMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (-1) +
    ENNReal.ofReal ((1 + p) / 2) • Measure.dirac 1

/-- Unfolding formula for `biasedRademacherMeasure p`. -/
theorem biasedRademacherMeasure_def (p : ℝ) :
    biasedRademacherMeasure p =
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (-1) +
        ENNReal.ofReal ((1 + p) / 2) • Measure.dirac 1 := by
  rfl

/-- At `p = 0`, `biasedRademacherMeasure 0` coincides with `TauCeti.Probability.rademacherMeasure`.
-/
@[simp]
theorem biasedRademacherMeasure_zero :
    biasedRademacherMeasure 0 = TauCeti.Probability.rademacherMeasure := by
  rw [biasedRademacherMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    ENNReal.smul_def, ENNReal.smul_def, ENNReal.coe_nnreal_eq]
  norm_num

/-- At `p = 1`, `biasedRademacherMeasure 1` degenerates to the Dirac mass at `1`. -/
@[simp]
theorem biasedRademacherMeasure_one :
    biasedRademacherMeasure 1 = Measure.dirac (1 : ℝ) := by
  rw [biasedRademacherMeasure_def]
  norm_num

/-- At `p = -1`, `biasedRademacherMeasure (-1)` degenerates to the Dirac mass at `-1`. -/
@[simp]
theorem biasedRademacherMeasure_neg_one :
    biasedRademacherMeasure (-1) = Measure.dirac (-1 : ℝ) := by
  rw [biasedRademacherMeasure_def]
  norm_num

/-- For `p ∈ [-1, 1]`, `biasedRademacherMeasure p` equals Mathlib's two-point Bernoulli measure
`Ber(-1, 1, ⟨(1 - p) / 2, ...⟩)`. -/
theorem biasedRademacherMeasure_eq_bernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    biasedRademacherMeasure p =
      Ber((-1 : ℝ), 1, ⟨(1 - p) / 2, by constructor <;> linarith [hp.1, hp.2]⟩) := by
  let q : unitInterval := ⟨(1 - p) / 2, by constructor <;> linarith [hp.1, hp.2]⟩
  rw [biasedRademacherMeasure_def, bernoulliMeasure_def,
    ENNReal.smul_def, ENNReal.smul_def,
    ENNReal.coe_nnreal_eq (unitInterval.toNNReal q),
    ENNReal.coe_nnreal_eq (unitInterval.toNNReal (unitInterval.symm q))]
  have h1 : (unitInterval.toNNReal q : ℝ) = (1 - p) / 2 := by
    simp [q]
  have h2 : (unitInterval.toNNReal (unitInterval.symm q) : ℝ) = (1 + p) / 2 := by
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, q]
    ring
  rw [h1, h2]

/-- Every `biasedRademacherMeasure p` is a finite measure on `ℝ`. -/
instance isFiniteMeasure_biasedRademacherMeasure (p : ℝ) :
    IsFiniteMeasure (biasedRademacherMeasure p) := by
  rw [biasedRademacherMeasure_def]
  exact ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩

/-- Total mass of `biasedRademacherMeasure p`. -/
theorem biasedRademacherMeasure_univ (p : ℝ) :
    biasedRademacherMeasure p Set.univ =
      ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal ((1 + p) / 2) := by
  rw [biasedRademacherMeasure_def]
  simp

/-- `biasedRademacherMeasure p` is never the zero measure for any `p : ℝ`. -/
theorem biasedRademacherMeasure_ne_zero (p : ℝ) : biasedRademacherMeasure p ≠ 0 := by
  intro h0
  have huniv : biasedRademacherMeasure p Set.univ = 0 := by simp [h0]
  rw [biasedRademacherMeasure_univ] at huniv
  rcases add_eq_zero.mp huniv with ⟨h1, h2⟩
  rw [ENNReal.ofReal_eq_zero] at h1 h2
  linarith

/-- For `p ∈ [-1, 1]`, `biasedRademacherMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (biasedRademacherMeasure p) := by
  constructor
  rw [biasedRademacherMeasure_univ,
    ← ENNReal.ofReal_add (by linarith [hp.2]) (by linarith [hp.1]),
    show (1 - p) / 2 + (1 + p) / 2 = 1 by ring, ENNReal.ofReal_one]

/-- `biasedRademacherMeasure p` is a probability measure if and only if `p ∈ [-1, 1]`. -/
@[simp]
theorem isProbabilityMeasure_biasedRademacherMeasure_iff {p : ℝ} :
    IsProbabilityMeasure (biasedRademacherMeasure p) ↔ p ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro hp
    have huniv : biasedRademacherMeasure p Set.univ = 1 := hp.measure_univ
    rw [biasedRademacherMeasure_univ] at huniv
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hzero : ENNReal.ofReal ((1 + p) / 2) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (by linarith)
      have hone : (1 : ℝ≥0∞) < ENNReal.ofReal ((1 - p) / 2) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
      rw [hzero, add_zero] at huniv
      exact hone.ne' huniv
    · have hzero : ENNReal.ofReal ((1 - p) / 2) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (by linarith)
      have hone : (1 : ℝ≥0∞) < ENNReal.ofReal ((1 + p) / 2) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
      rw [hzero, zero_add] at huniv
      exact hone.ne' huniv
  · exact isProbabilityMeasure_biasedRademacherMeasure

/-- Reflection reverses the bias parameter `p ↦ -p`. -/
@[simp]
theorem biasedRademacherMeasure_map_neg (p : ℝ) :
    (biasedRademacherMeasure p).map (fun x : ℝ ↦ -x) = biasedRademacherMeasure (-p) := by
  rw [biasedRademacherMeasure_def, biasedRademacherMeasure_def,
    Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg]
  simp [sub_eq_add_neg, add_comm]

/-- Singleton masses of `biasedRademacherMeasure p`. -/
@[simp, grind =]
theorem biasedRademacherMeasure_singleton (p x : ℝ) :
    biasedRademacherMeasure p {x} =
      if x = -1 then ENNReal.ofReal ((1 - p) / 2)
      else if x = 1 then ENNReal.ofReal ((1 + p) / 2) else 0 := by
  rw [biasedRademacherMeasure_def]
  simp only [add_apply, smul_apply, MeasurableSet.singleton, Measure.dirac_apply', smul_eq_mul]
  by_cases hxneg : x = -1
  · subst x
    norm_num
  · by_cases hxpos : x = 1
    · subst x
      simp [show (1 : ℝ) ≠ -1 by norm_num]
    · simp [hxneg, hxpos]

/-- Mass assigned by `biasedRademacherMeasure p` to `{-1}`. -/
theorem biasedRademacherMeasure_singleton_neg_one (p : ℝ) :
    biasedRademacherMeasure p {(-1 : ℝ)} = ENNReal.ofReal ((1 - p) / 2) := by
  simp

/-- Mass assigned by `biasedRademacherMeasure p` to `{1}`. -/
theorem biasedRademacherMeasure_singleton_one (p : ℝ) :
    biasedRademacherMeasure p {(1 : ℝ)} = ENNReal.ofReal ((1 + p) / 2) := by
  simp [show (1 : ℝ) ≠ -1 by norm_num]

/-- Evaluation of `biasedRademacherMeasure p` on an arbitrary measurable set `s`. -/
theorem biasedRademacherMeasure_apply (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    biasedRademacherMeasure p s =
      (if (-1 : ℝ) ∈ s then ENNReal.ofReal ((1 - p) / 2) else 0) +
        (if (1 : ℝ) ∈ s then ENNReal.ofReal ((1 + p) / 2) else 0) := by
  rw [biasedRademacherMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s <;> simp [hm1, hp1]

/-- For `p ∈ (-1, 1)`, the topological support of `biasedRademacherMeasure p` is `{-1, 1}`. -/
theorem support_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    (biasedRademacherMeasure p).support = {(-1 : ℝ), 1} := by
  have h1 : ENNReal.ofReal ((1 - p) / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hp.2])
  have h2 : ENNReal.ofReal ((1 + p) / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hp.1])
  rw [biasedRademacherMeasure_def, Measure.support_add,
    Measure.support_smul_measure _ _ h1, Measure.support_smul_measure _ _ h2,
    Measure.support_dirac, Measure.support_dirac, closure_singleton, closure_singleton]
  ext x
  simp [or_comm]

/-- For `p ≤ -1`, the topological support of `biasedRademacherMeasure p` is `{-1}`. -/
theorem support_biasedRademacherMeasure_of_le_neg_one {p : ℝ} (hp : p ≤ -1) :
    (biasedRademacherMeasure p).support = {(-1 : ℝ)} := by
  have h1 : ENNReal.ofReal ((1 - p) / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have h2 : ENNReal.ofReal ((1 + p) / 2) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (by linarith)
  rw [biasedRademacherMeasure_def, h2, zero_smul, add_zero,
    Measure.support_smul_measure _ _ h1, Measure.support_dirac, closure_singleton]

/-- For `1 ≤ p`, the topological support of `biasedRademacherMeasure p` is `{1}`. -/
theorem support_biasedRademacherMeasure_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    (biasedRademacherMeasure p).support = {(1 : ℝ)} := by
  have h1 : ENNReal.ofReal ((1 - p) / 2) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (by linarith)
  have h2 : ENNReal.ofReal ((1 + p) / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  rw [biasedRademacherMeasure_def, h1, zero_smul, zero_add,
    Measure.support_smul_measure _ _ h2, Measure.support_dirac, closure_singleton]

/-- Complete piecewise formula for the topological support of `biasedRademacherMeasure p`. -/
theorem support_biasedRademacherMeasure_eq_if (p : ℝ) :
    (biasedRademacherMeasure p).support =
      if p ≤ -1 then {(-1 : ℝ)} else if 1 ≤ p then {(1 : ℝ)} else {(-1 : ℝ), 1} := by
  by_cases hneg : p ≤ -1
  · rw [ite_eq_left hneg, support_biasedRademacherMeasure_of_le_neg_one hneg]
  · by_cases hpos : 1 ≤ p
    · rw [ite_eq_right hneg, ite_eq_left hpos, support_biasedRademacherMeasure_of_one_le hpos]
    · rw [ite_eq_right hneg, ite_eq_right hpos,
        support_biasedRademacherMeasure ⟨lt_of_not_ge hneg, lt_of_not_ge hpos⟩]

/-- For every `p : ℝ`, the support of `biasedRademacherMeasure p` is contained in `{-1, 1}`. -/
theorem support_biasedRademacherMeasure_subset (p : ℝ) :
    (biasedRademacherMeasure p).support ⊆ {(-1 : ℝ), 1} := by
  rw [support_biasedRademacherMeasure_eq_if]
  split_ifs <;> intro x hx <;> simp_all

/-- A sample from `biasedRademacherMeasure p` lies in `{-1, 1}` almost everywhere. -/
theorem ae_mem_pair_biasedRademacherMeasure (p : ℝ) :
    ∀ᵐ x ∂biasedRademacherMeasure p, x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
  rw [ae_iff, biasedRademacherMeasure_def]
  simp

/-- Almost everywhere under `biasedRademacherMeasure p`, `|x| = 1`. -/
theorem ae_abs_eq_one_biasedRademacherMeasure (p : ℝ) :
    ∀ᵐ x ∂biasedRademacherMeasure p, |x| = 1 := by
  filter_upwards [ae_mem_pair_biasedRademacherMeasure p] with x hx
  rcases hx with rfl | rfl <;> norm_num

/-- Almost everywhere under `biasedRademacherMeasure p`, `x ^ 2 = 1`. -/
theorem ae_sq_eq_one_biasedRademacherMeasure (p : ℝ) :
    ∀ᵐ x ∂biasedRademacherMeasure p, x ^ 2 = 1 := by
  filter_upwards [ae_mem_pair_biasedRademacherMeasure p] with x hx
  rcases hx with rfl | rfl <;> norm_num

/-- Every function into a normed additive commutative group is integrable under
`biasedRademacherMeasure p`. -/
@[simp]
theorem integrable_biasedRademacherMeasure {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (f : ℝ → E) :
    Integrable f (biasedRademacherMeasure p) := by
  rw [biasedRademacherMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

/-- The identity map belongs to `L^q` under `biasedRademacherMeasure p` for every `q`. -/
theorem memLp_id_biasedRademacherMeasure (p : ℝ) (q : ℝ≥0∞) :
    MemLp (id : ℝ → ℝ) q (biasedRademacherMeasure p) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_abs_eq_one_biasedRademacherMeasure p] with x hx
  simp [Real.norm_eq_abs, hx]

/-- Uniqueness criterion: any measure `ν` on `ℝ` carried almost everywhere by `{-1, 1}` with the
same singleton masses at `-1` and `1` as `biasedRademacherMeasure p` equals
`biasedRademacherMeasure p`. -/
theorem eq_biasedRademacherMeasure {ν : Measure ℝ} {p : ℝ}
    (hsupp : ∀ᵐ x ∂ν, x ∈ ({(-1 : ℝ), 1} : Set ℝ))
    (hneg : ν {(-1 : ℝ)} = ENNReal.ofReal ((1 - p) / 2))
    (hpos : ν {(1 : ℝ)} = ENNReal.ofReal ((1 + p) / 2)) :
    ν = biasedRademacherMeasure p := by
  classical
  ext s hs
  have hs_ae : s =ᵐ[ν] s ∩ ({(-1 : ℝ), 1} : Set ℝ) := by
    filter_upwards [hsupp] with x hx
    simp [hx]
  have hs_rad : s =ᵐ[biasedRademacherMeasure p] s ∩ ({(-1 : ℝ), 1} : Set ℝ) := by
    filter_upwards [ae_mem_pair_biasedRademacherMeasure p] with x hx
    simp [hx]
  rw [measure_congr hs_ae, measure_congr hs_rad]
  by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s
  · have hinter : s ∩ ({(-1 : ℝ), 1} : Set ℝ) = {(-1 : ℝ)} ∪ {(1 : ℝ)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro (rfl | rfl)
        · exact ⟨hm1, Or.inl rfl⟩
        · exact ⟨hp1, Or.inr rfl⟩
    have hdisj : Disjoint ({(-1 : ℝ)} : Set ℝ) {(1 : ℝ)} := by
      simp [show (-1 : ℝ) ≠ 1 by norm_num]
    rw [hinter, measure_union hdisj (measurableSet_singleton 1),
      measure_union hdisj (measurableSet_singleton 1), hneg, hpos,
      biasedRademacherMeasure_singleton_neg_one, biasedRademacherMeasure_singleton_one]
  · have hinter : s ∩ ({(-1 : ℝ), 1} : Set ℝ) = {(-1 : ℝ)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hp1
      · rintro rfl
        exact ⟨hm1, Or.inl rfl⟩
    rw [hinter, hneg, biasedRademacherMeasure_singleton_neg_one]
  · have hinter : s ∩ ({(-1 : ℝ), 1} : Set ℝ) = {(1 : ℝ)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx hm1
        · rfl
      · rintro rfl
        exact ⟨hp1, Or.inr rfl⟩
    rw [hinter, hpos, biasedRademacherMeasure_singleton_one]
  · have hinter : s ∩ ({(-1 : ℝ), 1} : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact hm1 hx
      · exact hp1 hx
    rw [hinter, measure_empty, measure_empty]

/-! ### Integration, moments, CDF, and transforms -/

/-- Integration against `biasedRademacherMeasure p` for `p ∈ [-1, 1]`. -/
theorem integral_biasedRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → E) :
    ∫ x, f x ∂biasedRademacherMeasure p = ((1 - p) / 2) • f (-1) + ((1 + p) / 2) • f 1 := by
  rw [biasedRademacherMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ (1 - p) / 2),
    ENNReal.toReal_ofReal (by linarith [hp.1] : 0 ≤ (1 + p) / 2)]

/-- Natural power moments of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`: `1` for even
exponents and `p` for odd exponents. -/
@[simp]
theorem integral_pow_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂biasedRademacherMeasure p = if Even n then 1 else p := by
  rw [integral_biasedRademacherMeasure hp]
  simp only [smul_eq_mul, one_pow, mul_one, neg_one_pow_eq_ite]
  split_ifs <;> ring

/-- Mean of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`. -/
@[simp]
theorem integral_id_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x, x ∂biasedRademacherMeasure p = p := by
  simpa using integral_pow_biasedRademacherMeasure hp 1

/-- Variance of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`:
`Var[id; biasedRademacherMeasure p] = 1 - p ^ 2`. -/
@[simp]
theorem variance_id_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    Var[id; biasedRademacherMeasure p] = 1 - p ^ 2 := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_id_biasedRademacherMeasure hp, integral_biasedRademacherMeasure hp]
  simp only [smul_eq_mul]
  ring

/-- Closed-form cumulative distribution function of `biasedRademacherMeasure p` for
`p ∈ [-1, 1]`. -/
theorem cdf_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    cdf (biasedRademacherMeasure p) x =
      if x < -1 then 0 else if x < 1 then (1 - p) / 2 else 1 := by
  classical
  let _ : IsProbabilityMeasure (biasedRademacherMeasure p) :=
    isProbabilityMeasure_biasedRademacherMeasure hp
  rw [cdf_eq_real, measureReal_def, biasedRademacherMeasure_apply p measurableSet_Iic]
  by_cases hxneg : x < -1
  · have h1 : (-1 : ℝ) ∉ Set.Iic x := by simp [hxneg]
    have h2 : (1 : ℝ) ∉ Set.Iic x := by simp only [Set.mem_Iic, not_le]; linarith
    simp [hxneg, h1, h2]
  · have hm1 : (-1 : ℝ) ∈ Set.Iic x := by simp [le_of_not_gt hxneg]
    by_cases hxpos : x < 1
    · have h2 : (1 : ℝ) ∉ Set.Iic x := by simp [hxpos]
      simp [hxneg, hxpos, hm1, h2, ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ (1 - p) / 2)]
    · have hp1 : (1 : ℝ) ∈ Set.Iic x := by simp [le_of_not_gt hxpos]
      have hsum : ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal ((1 + p) / 2) = 1 := by
        rw [← biasedRademacherMeasure_univ]
        exact (isProbabilityMeasure_biasedRademacherMeasure hp).measure_univ
      simp [hxneg, hxpos, hm1, hp1, hsum]

/-- Exponential integrability domain of `biasedRademacherMeasure p` is all of `ℝ`. -/
@[simp]
theorem integrableExpSet_id_biasedRademacherMeasure (p : ℝ) :
    integrableExpSet id (biasedRademacherMeasure p) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  exact integrable_biasedRademacherMeasure p _

/-- Moment-generating function of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`. -/
@[simp]
theorem mgf_id_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    mgf id (biasedRademacherMeasure p) t = Real.cosh t + p * Real.sinh t := by
  rw [mgf, integral_biasedRademacherMeasure hp, Real.cosh_eq, Real.sinh_eq]
  simp only [id_eq, smul_eq_mul, mul_neg_one, mul_one]
  ring

/-- The moment-generating function of `biasedRademacherMeasure p` is strictly positive for
`p ∈ [-1, 1]`. -/
theorem mgf_id_biasedRademacherMeasure_pos {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    0 < mgf id (biasedRademacherMeasure p) t := by
  rw [mgf_id_biasedRademacherMeasure hp, Real.cosh_eq, Real.sinh_eq]
  have heq : (Real.exp t + Real.exp (-t)) / 2 + p * ((Real.exp t - Real.exp (-t)) / 2) =
      ((1 - p) / 2) * Real.exp (-t) + ((1 + p) / 2) * Real.exp t := by
    ring
  rw [heq]
  have h1 : 0 ≤ (1 - p) / 2 := by linarith [hp.2]
  have h2 : 0 ≤ (1 + p) / 2 := by linarith [hp.1]
  rcases le_or_gt p 0 with hp0 | hp0
  · have hpos : 0 < (1 - p) / 2 := by linarith
    linarith [mul_pos hpos (Real.exp_pos (-t)), mul_nonneg h2 (Real.exp_pos t).le]
  · have hpos : 0 < (1 + p) / 2 := by linarith
    linarith [mul_nonneg h1 (Real.exp_pos (-t)).le, mul_pos hpos (Real.exp_pos t)]

/-- Cumulant-generating function of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`. -/
@[simp]
theorem cgf_id_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    cgf id (biasedRademacherMeasure p) t = Real.log (Real.cosh t + p * Real.sinh t) := by
  rw [cgf, mgf_id_biasedRademacherMeasure hp]

/-- Characteristic function of `biasedRademacherMeasure p` for `p ∈ [-1, 1]`. -/
@[simp]
theorem charFun_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    charFun (biasedRademacherMeasure p) t =
      (Real.cos t : ℂ) + (p : ℂ) * Complex.I * Real.sin t := by
  rw [charFun_apply_real, integral_biasedRademacherMeasure hp, Complex.ofReal_cos,
    Complex.ofReal_sin, Complex.cos, Complex.sin, Complex.real_smul, Complex.real_smul]
  push_cast
  simp only [mul_one, mul_neg, neg_mul]
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-! ### `HasLaw` transfer lemmas -/

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → ℝ} {p : ℝ}

/-- A random variable with law `biasedRademacherMeasure p` takes values in `{-1, 1}` almost
surely. -/
theorem ae_mem_pair_of_hasLaw_biasedRademacherMeasure
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    ∀ᵐ ω ∂P, ε ω ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
  have hset : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
    (measurableSet_singleton (-1)).union (measurableSet_singleton 1)
  have hae : ∀ᵐ x ∂P.map ε, x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    rw [hε.map_eq]
    exact ae_mem_pair_biasedRademacherMeasure p
  exact (ae_map_iff hε.aemeasurable hset).1 hae

/-- A random variable with law `biasedRademacherMeasure p` satisfies `|ε ω| = 1` almost surely. -/
theorem ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    ∀ᵐ ω ∂P, |ε ω| = 1 := by
  filter_upwards [ae_mem_pair_of_hasLaw_biasedRademacherMeasure hε] with ω hω
  rcases Set.mem_insert_iff.mp hω with h | h
  · simp [h]
  · rw [Set.mem_singleton_iff.mp h]
    simp

/-- A random variable with law `biasedRademacherMeasure p` satisfies `ε ω ^ 2 = 1` almost surely.
-/
theorem ae_sq_eq_one_of_hasLaw_biasedRademacherMeasure
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    ∀ᵐ ω ∂P, ε ω ^ 2 = 1 := by
  filter_upwards [ae_mem_pair_of_hasLaw_biasedRademacherMeasure hε] with ω hω
  rcases Set.mem_insert_iff.mp hω with h | h
  · simp [h]
  · rw [Set.mem_singleton_iff.mp h]
    simp

/-- A random variable with law `biasedRademacherMeasure p` is Bochner integrable. -/
theorem integrable_of_hasLaw_biasedRademacherMeasure
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    Integrable ε P :=
  hε.integrable (integrable_biasedRademacherMeasure p (id : ℝ → ℝ))

/-- Expectation of a random variable with law `biasedRademacherMeasure p` (`p ∈ [-1, 1]`). -/
theorem integral_of_hasLaw_biasedRademacherMeasure (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    P[ε] = p := by
  rw [hε.integral_eq, integral_id_biasedRademacherMeasure hp]

/-- Variance of a random variable with law `biasedRademacherMeasure p` (`p ∈ [-1, 1]`). -/
theorem variance_of_hasLaw_biasedRademacherMeasure (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hε : HasLaw ε (biasedRademacherMeasure p) P) :
    Var[ε; P] = 1 - p ^ 2 := by
  rw [hε.variance_eq, variance_id_biasedRademacherMeasure hp]

end HasLaw

/-! ### Shifted 1D Gaussian sign laws -/

private lemma abs_erf_lt_one_mem_Icc (x : ℝ) :
    TauCeti.Real.erf x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(TauCeti.Real.neg_one_lt_erf x).le, (TauCeti.Real.erf_lt_one x).le⟩

/-- For any real Gaussian `gaussianReal μ v` with nonzero variance `v ≠ 0` and threshold `c : ℝ`,
the shifted sign `g ↦ Real.sign (g - c)` has law
`biasedRademacherMeasure (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * v)))`. -/
theorem hasLaw_sign_sub_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    HasLaw (fun g ↦ Real.sign (g - c))
      (biasedRademacherMeasure (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ)))))
      (gaussianReal μ v) := by
  have hmeas : Measurable (fun g : ℝ ↦ Real.sign (g - c)) :=
    TauCeti.measurable_real_sign.comp (measurable_id.sub_const c)
  refine ⟨hmeas.aemeasurable, ?_⟩
  let _ : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hne : ∀ᵐ g ∂gaussianReal μ v, g ≠ c := by
    rw [ae_iff]
    simp [measure_singleton c]
  have hsupp : ∀ᵐ x ∂(gaussianReal μ v).map (fun g ↦ Real.sign (g - c)),
      x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    have hset : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
      (measurableSet_singleton (-1)).union (measurableSet_singleton 1)
    refine (ae_map_iff hmeas.aemeasurable hset).2 ?_
    filter_upwards [hne] with g hg
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · exact Or.inl (Real.sign_of_neg (sub_neg.mpr hlt))
    · exact Or.inr (Real.sign_of_pos (sub_pos.mpr hgt))
  have hpre_neg : (fun g : ℝ ↦ Real.sign (g - c)) ⁻¹' {(-1 : ℝ)} = Set.Iio c := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
    rcases lt_trichotomy g c with h | rfl | h
    · simp [Real.sign_of_neg (sub_neg.mpr h), h]
    · norm_num
    · rw [Real.sign_of_pos (sub_pos.mpr h)]
      exact ⟨fun h1 ↦ by norm_num at h1, fun hlt ↦ absurd h hlt.not_gt⟩
  have hpre_pos : (fun g : ℝ ↦ Real.sign (g - c)) ⁻¹' {(1 : ℝ)} = Set.Ioi c := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
    rcases lt_trichotomy g c with h | rfl | h
    · rw [Real.sign_of_neg (sub_neg.mpr h)]
      exact ⟨fun h1 ↦ by norm_num at h1, fun hgt ↦ absurd h hgt.not_gt⟩
    · norm_num
    · rw [Real.sign_of_pos (sub_pos.mpr h)]
      exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  have herf : TauCeti.Real.erf ((c - μ) / Real.sqrt (2 * (v : ℝ))) =
      -TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))) := by
    rw [← TauCeti.Real.erf_neg]
    congr 1
    ring
  have hneg : ((gaussianReal μ v).map (fun g ↦ Real.sign (g - c))) {(-1 : ℝ)} =
      ENNReal.ofReal ((1 - TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ)))) / 2) := by
    rw [Measure.map_apply hmeas (measurableSet_singleton (-1)), hpre_neg,
      measure_congr (Iio_ae_eq_Iic (μ := gaussianReal μ v) (a := c)), ← ofReal_cdf,
      TauCeti.Probability.cdf_gaussianReal_eq μ hv c, herf]
    congr 1
  have hpos : ((gaussianReal μ v).map (fun g ↦ Real.sign (g - c))) {(1 : ℝ)} =
      ENNReal.ofReal ((1 + TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ)))) / 2) := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 1), hpre_pos,
      ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal μ v) (Set.Ioi c)),
      ← measureReal_def, TauCeti.Probability.measureReal_Ioi_gaussianReal μ hv c,
      TauCeti.Real.erfc_def, herf]
    congr 1
    ring
  exact eq_biasedRademacherMeasure hsupp hneg hpos

/-- Centered specialization (`μ = 0`): for `v ≠ 0` and `c : ℝ`, `g ↦ Real.sign (g - c)` under
`gaussianReal 0 v` has law `biasedRademacherMeasure (TauCeti.Real.erf (-c / Real.sqrt (2 * v)))`.
-/
theorem hasLaw_sign_sub_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    HasLaw (fun g ↦ Real.sign (g - c))
      (biasedRademacherMeasure (TauCeti.Real.erf (-c / Real.sqrt (2 * (v : ℝ)))))
      (gaussianReal 0 v) := by
  simpa using hasLaw_sign_sub_gaussianReal 0 hv c

/-- Additive-shift form: for `v ≠ 0`, `μ : ℝ`, and `c : ℝ`, `g ↦ Real.sign (g + c)` under
`gaussianReal μ v` has law
`biasedRademacherMeasure (TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * v)))`. -/
theorem hasLaw_sign_add_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    HasLaw (fun g ↦ Real.sign (g + c))
      (biasedRademacherMeasure (TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * (v : ℝ)))))
      (gaussianReal μ v) := by
  simpa [sub_neg_eq_add] using hasLaw_sign_sub_gaussianReal μ hv (-c)

/-- Centered additive-shift specialization (`μ = 0`): `g ↦ Real.sign (g + c)` under
`gaussianReal 0 v` has law `biasedRademacherMeasure (TauCeti.Real.erf (c / Real.sqrt (2 * v)))`.
-/
theorem hasLaw_sign_add_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    HasLaw (fun g ↦ Real.sign (g + c))
      (biasedRademacherMeasure (TauCeti.Real.erf (c / Real.sqrt (2 * (v : ℝ)))))
      (gaussianReal 0 v) := by
  simpa using hasLaw_sign_add_gaussianReal 0 hv c

/-- Random-variable transfer: if `X` has law `gaussianReal μ v` (`v ≠ 0`), then `Real.sign (X - c)`
has law `biasedRademacherMeasure (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * v)))`. -/
theorem HasLaw.sign_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) :
    HasLaw (fun ω ↦ Real.sign (X ω - c))
      (biasedRademacherMeasure (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))))) P :=
  (hasLaw_sign_sub_gaussianReal μ hv c).fun_comp hX

/-- Random-variable transfer: if `X` has law `gaussianReal μ v` (`v ≠ 0`), then `Real.sign (X + c)`
has law `biasedRademacherMeasure (TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * v)))`. -/
theorem HasLaw.sign_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) :
    HasLaw (fun ω ↦ Real.sign (X ω + c))
      (biasedRademacherMeasure (TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * (v : ℝ))))) P :=
  (hasLaw_sign_add_gaussianReal μ hv c).fun_comp hX

/-- Expectation of `g ↦ Real.sign (g - c)` under `gaussianReal μ v` (`v ≠ 0`). -/
theorem integral_sign_sub_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ g, Real.sign (g - c) ∂gaussianReal μ v =
      TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))) :=
  integral_of_hasLaw_biasedRademacherMeasure (abs_erf_lt_one_mem_Icc _)
    (hasLaw_sign_sub_gaussianReal μ hv c)

/-- Expectation of `g ↦ Real.sign (g + c)` under `gaussianReal μ v` (`v ≠ 0`). -/
theorem integral_sign_add_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ g, Real.sign (g + c) ∂gaussianReal μ v =
      TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * (v : ℝ))) :=
  integral_of_hasLaw_biasedRademacherMeasure (abs_erf_lt_one_mem_Icc _)
    (hasLaw_sign_add_gaussianReal μ hv c)

/-- Expectation of `g ↦ Real.sign (g - c)` under `gaussianReal 0 v` (`v ≠ 0`). -/
theorem integral_sign_sub_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ g, Real.sign (g - c) ∂gaussianReal 0 v =
      TauCeti.Real.erf (-c / Real.sqrt (2 * (v : ℝ))) := by
  simpa using integral_sign_sub_gaussianReal 0 hv c

/-- Expectation of `g ↦ Real.sign (g + c)` under `gaussianReal 0 v` (`v ≠ 0`). -/
theorem integral_sign_add_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ g, Real.sign (g + c) ∂gaussianReal 0 v =
      TauCeti.Real.erf (c / Real.sqrt (2 * (v : ℝ))) := by
  simpa using integral_sign_add_gaussianReal 0 hv c

/-- Variance of `g ↦ Real.sign (g - c)` under `gaussianReal μ v` (`v ≠ 0`). -/
theorem variance_sign_sub_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[fun g ↦ Real.sign (g - c); gaussianReal μ v] =
      1 - TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))) ^ 2 :=
  variance_of_hasLaw_biasedRademacherMeasure (abs_erf_lt_one_mem_Icc _)
    (hasLaw_sign_sub_gaussianReal μ hv c)

/-- Variance of `g ↦ Real.sign (g + c)` under `gaussianReal μ v` (`v ≠ 0`). -/
theorem variance_sign_add_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[fun g ↦ Real.sign (g + c); gaussianReal μ v] =
      1 - TauCeti.Real.erf ((μ + c) / Real.sqrt (2 * (v : ℝ))) ^ 2 :=
  variance_of_hasLaw_biasedRademacherMeasure (abs_erf_lt_one_mem_Icc _)
    (hasLaw_sign_add_gaussianReal μ hv c)

/-- Natural power moments of `g ↦ Real.sign (g - c)` under `gaussianReal μ v` (`v ≠ 0`). -/
theorem integral_pow_sign_sub_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) (n : ℕ) :
    ∫ g, Real.sign (g - c) ^ n ∂gaussianReal μ v =
      if Even n then 1 else TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))) := by
  have hlaw := hasLaw_sign_sub_gaussianReal μ hv c
  calc
    ∫ g, Real.sign (g - c) ^ n ∂gaussianReal μ v
        = ∫ x, x ^ n ∂biasedRademacherMeasure
            (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ)))) := by
          rw [← hlaw.integral_comp (by fun_prop)]
          rfl
    _ = if Even n then 1 else TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))) :=
          integral_pow_biasedRademacherMeasure (abs_erf_lt_one_mem_Icc _) n

/-! ### Independent sequences and Strong Law of Large Numbers -/

/-- Pairwise independence of a sequence of random variables with law `biasedRademacherMeasure p`
automatically forces `P` to be a probability measure and `p ∈ [-1, 1]`. -/
theorem isProbabilityMeasure_of_pairwise_hasLaw_biasedRademacherMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℕ → Ω → ℝ} {p : ℝ}
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on ε))
    (hε : ∀ n, HasLaw (ε n) (biasedRademacherMeasure p) P) :
    IsProbabilityMeasure P ∧ p ∈ Set.Icc (-1 : ℝ) 1 := by
  have hP01 : ε 0 ⟂ᵢ[P] ε 1 := hind zero_ne_one
  have huniv_eq : P Set.univ = P Set.univ * P Set.univ := by
    have h01 := (indepFun_iff_measure_inter_preimage_eq_mul.mp hP01) Set.univ Set.univ
      MeasurableSet.univ MeasurableSet.univ
    simpa using h01
  have hmap : P Set.univ = biasedRademacherMeasure p Set.univ := by
    rw [← (hε 0).map_eq, Measure.map_apply_of_aemeasurable (hε 0).aemeasurable MeasurableSet.univ,
      Set.preimage_univ]
  have hpos : 0 < P Set.univ := by
    rw [hmap]
    exact Measure.measure_univ_pos.mpr (biasedRademacherMeasure_ne_zero p)
  have hne_top : P Set.univ ≠ ∞ := by
    rw [hmap]
    exact measure_ne_top (biasedRademacherMeasure p) Set.univ
  have hP_univ : P Set.univ = 1 := by
    have hmul : P.real Set.univ * 1 = P.real Set.univ * P.real Set.univ := by
      have hr : P.real Set.univ = P.real Set.univ * P.real Set.univ := by
        simpa [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal huniv_eq
      linarith
    have hpos_real : P.real Set.univ ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos hpos.ne' hne_top).ne'
    have hreal_one : P.real Set.univ = 1 := (mul_left_cancel₀ hpos_real hmul).symm
    rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, hreal_one, ENNReal.ofReal_one]
  have hprobP : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hprobRad : IsProbabilityMeasure (biasedRademacherMeasure p) :=
    (hε 0).isProbabilityMeasure_iff.mp hprobP
  exact ⟨hprobP, isProbabilityMeasure_biasedRademacherMeasure_iff.mp hprobRad⟩

/-- **Strong law of large numbers for biased Rademacher sequences.** Any pairwise-independent
sequence `(ε n)` of random variables with law `biasedRademacherMeasure p` has empirical mean
converging almost surely to `p`. -/
theorem tendsto_ae_empiricalMean_biasedRademacher
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℕ → Ω → ℝ} {p : ℝ}
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on ε))
    (hε : ∀ n, HasLaw (ε n) (biasedRademacherMeasure p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ε i ω)
      atTop (𝓝 p) := by
  obtain ⟨_, hp⟩ := isProbabilityMeasure_of_pairwise_hasLaw_biasedRademacherMeasure hind hε
  have hint : Integrable (ε 0) P := integrable_of_hasLaw_biasedRademacherMeasure (hε 0)
  have hident : ∀ n, IdentDistrib (ε n) (ε 0) P P := fun n ↦
    ⟨(hε n).aemeasurable, (hε 0).aemeasurable, (hε n).map_eq.trans (hε 0).map_eq.symm⟩
  have hslln := strong_law_ae ε hint hind hident
  rw [integral_of_hasLaw_biasedRademacherMeasure hp (hε 0)] at hslln
  filter_upwards [hslln] with ω hω
  simpa only [smul_eq_mul] using hω

/-- Mutually independent version of `tendsto_ae_empiricalMean_biasedRademacher`. -/
theorem iIndepFun.tendsto_ae_empiricalMean_biasedRademacher
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℕ → Ω → ℝ} {p : ℝ}
    (hind : iIndepFun ε P) (hε : ∀ n, HasLaw (ε n) (biasedRademacherMeasure p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ε i ω)
      atTop (𝓝 p) :=
  ProbabilityTheory.tendsto_ae_empiricalMean_biasedRademacher
    (fun _ _ hij ↦ hind.indepFun hij) hε

/-- Shifting and taking signs preserves mutual independence `iIndepFun`. -/
theorem iIndepFun.sign_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ι → Ω → ℝ} (hind : iIndepFun g P) (c : ℝ) :
    iIndepFun (fun n ω ↦ Real.sign (g n ω - c)) P := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.sign (x - c)) :=
    TauCeti.measurable_real_sign.comp (measurable_id.sub_const c)
  simpa [Function.comp_def] using hind.comp (fun _ x ↦ Real.sign (x - c)) (fun _ ↦ hmeas)

/-- Shifting and taking signs preserves pairwise independence. -/
theorem pairwise_indepFun_sign_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ι → Ω → ℝ} (hind : Pairwise ((· ⟂ᵢ[P] ·) on g)) (c : ℝ) :
    Pairwise ((· ⟂ᵢ[P] ·) on (fun n ω ↦ Real.sign (g n ω - c))) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.sign (x - c)) :=
    TauCeti.measurable_real_sign.comp (measurable_id.sub_const c)
  intro i j hij
  exact (hind hij).comp hmeas hmeas

/-- Shifting and taking signs preserves identical distribution. -/
theorem identDistrib_sign_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} (hident : ∀ n, IdentDistrib (g n) (g 0) P P) (c : ℝ) (n : ℕ) :
    IdentDistrib (fun ω ↦ Real.sign (g n ω - c)) (fun ω ↦ Real.sign (g 0 ω - c)) P P :=
  (hident n).comp (TauCeti.measurable_real_sign.comp (measurable_id.sub_const c))

/-- Any sequence of random variables sharing a common law induces identically distributed shifted
sign observables. -/
theorem identDistrib_sign_sub_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} {ν : Measure ℝ} (hg : ∀ n, HasLaw (g n) ν P) (c : ℝ) (n : ℕ) :
    IdentDistrib (fun ω ↦ Real.sign (g n ω - c)) (fun ω ↦ Real.sign (g 0 ω - c)) P P :=
  identDistrib_sign_sub (fun k ↦
    ⟨(hg k).aemeasurable, (hg 0).aemeasurable, (hg k).map_eq.trans (hg 0).map_eq.symm⟩) c n

/-- **Strong law of large numbers for shifted Gaussian sign observables.** If `(g n)` is a
mutually independent sequence of real Gaussian random variables with law `gaussianReal μ v`
(`v ≠ 0`), then the empirical averages of `Real.sign (g i - c)` converge almost surely to
`TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * v))`. -/
theorem tendsto_ae_empiricalMean_sign_sub_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (c : ℝ) (hind : iIndepFun g P) (hg : ∀ n, HasLaw (g n) (gaussianReal μ v) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.sign (g i ω - c))
      atTop (𝓝 (TauCeti.Real.erf ((μ - c) / Real.sqrt (2 * (v : ℝ))))) :=
  (hind.sign_sub c).tendsto_ae_empiricalMean_biasedRademacher fun n ↦
    (hg n).sign_sub_gaussianReal hv c

/-- Centered specialization (`μ = 0`) of `tendsto_ae_empiricalMean_sign_sub_gaussianReal`: the
empirical averages of `Real.sign (g i - c)` converge almost surely to
`TauCeti.Real.erf (-c / Real.sqrt (2 * v))`. -/
theorem tendsto_ae_empiricalMean_sign_sub_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (c : ℝ) (hind : iIndepFun g P) (hg : ∀ n, HasLaw (g n) (gaussianReal 0 v) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.sign (g i ω - c))
      atTop (𝓝 (TauCeti.Real.erf (-c / Real.sqrt (2 * (v : ℝ))))) := by
  simpa using tendsto_ae_empiricalMean_sign_sub_gaussianReal hv c hind hg

/-- Centered additive-shift specialization: for `g n ∼ gaussianReal 0 v` (`v ≠ 0`) independent, the
empirical averages of `Real.sign (g i + c)` converge almost surely to
`TauCeti.Real.erf (c / Real.sqrt (2 * v))`. -/
theorem tendsto_ae_empiricalMean_sign_add_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (c : ℝ) (hind : iIndepFun g P) (hg : ∀ n, HasLaw (g n) (gaussianReal 0 v) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.sign (g i ω + c))
      atTop (𝓝 (TauCeti.Real.erf (c / Real.sqrt (2 * (v : ℝ))))) := by
  simpa [sub_neg_eq_add] using tendsto_ae_empiricalMean_sign_sub_gaussianReal_zero hv (-c) hind hg

/-! ### Concrete examples and boundary cases -/

/-- At `p = 1 / 2`, `biasedRademacherMeasure (1 / 2)` is a probability measure with mean `1 / 2`,
variance `3 / 4`, and topological support `{-1, 1}`. -/
theorem biasedRademacherMeasure_half_witness :
    IsProbabilityMeasure (biasedRademacherMeasure (1 / 2)) ∧
      (∫ x, x ∂biasedRademacherMeasure (1 / 2) = 1 / 2) ∧
      (Var[id; biasedRademacherMeasure (1 / 2)] = 3 / 4) ∧
      ((biasedRademacherMeasure (1 / 2)).support = {(-1 : ℝ), 1}) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hp_open : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨isProbabilityMeasure_biasedRademacherMeasure hp,
    integral_id_biasedRademacherMeasure hp, ?_, support_biasedRademacherMeasure hp_open⟩
  rw [variance_id_biasedRademacherMeasure hp]
  norm_num

/-- Realization of the shifted-Gaussian sign SLLN on the canonical infinite product space
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))` at threshold `c = -√2`, where the
limiting expectation is `TauCeti.Real.erf 1 > 0`. -/
theorem exists_iIndepFun_sign_sub_stdGaussian_tendsto_ae :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
        iIndepFun g P ∧
        (∀ n, HasLaw (g n) (gaussianReal 0 1) P) ∧
        (∀ n, HasLaw (fun ω ↦ Real.sign (g n ω - (-Real.sqrt 2)))
          (biasedRademacherMeasure (TauCeti.Real.erf 1)) P) ∧
        0 < TauCeti.Real.erf 1 ∧
        ∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            Real.sign (g i ω - (-Real.sqrt 2)))
          atTop (𝓝 (TauCeti.Real.erf 1)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let g : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hind : iIndepFun g P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ n, HasLaw (g n) (gaussianReal 0 1) P := fun n ↦
    ⟨measurable_pi_apply n |>.aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have harg : -(-Real.sqrt 2) / Real.sqrt (2 * ((1 : ℝ≥0) : ℝ)) = 1 := by
    simp [Real.sqrt_ne_zero'.mpr two_pos]
  have hsign : ∀ n, HasLaw (fun ω ↦ Real.sign (g n ω - (-Real.sqrt 2)))
      (biasedRademacherMeasure (TauCeti.Real.erf 1)) P := fun n ↦ by
    simpa [harg] using (hlaw n).sign_sub_gaussianReal one_ne_zero (-Real.sqrt 2)
  have hslln : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.sign (g i ω - (-Real.sqrt 2)))
      atTop (𝓝 (TauCeti.Real.erf 1)) := by
    simpa [harg] using tendsto_ae_empiricalMean_sign_sub_gaussianReal_zero one_ne_zero
      (-Real.sqrt 2) hind hlaw
  exact ⟨ℕ → ℝ, inferInstance, P, g, inferInstance, hind, hlaw, hsign,
    TauCeti.Real.erf_pos one_pos, hslln⟩

/-- Outside `[-1, 1]` (for instance at `p = 2`), `biasedRademacherMeasure p` is not a probability
measure. -/
theorem not_isProbabilityMeasure_biasedRademacherMeasure_two :
    ¬ IsProbabilityMeasure (biasedRademacherMeasure 2) := by
  simp

/-- At the degenerate boundary `p = 1`, `biasedRademacherMeasure 1` is the Dirac mass at `1`,
has variance `0`, and has topological support `{1} ≠ {-1, 1}`. -/
theorem biasedRademacherMeasure_one_boundary_witness :
    biasedRademacherMeasure 1 = Measure.dirac (1 : ℝ) ∧
      Var[id; biasedRademacherMeasure 1] = 0 ∧
      (biasedRademacherMeasure 1).support = {(1 : ℝ)} ∧
      (biasedRademacherMeasure 1).support ≠ {(-1 : ℝ), 1} := by
  have hp : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hne : ({(1 : ℝ)} : Set ℝ) ≠ {(-1 : ℝ), 1} := by
    intro heq
    have hmem : (-1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := by
      rw [heq]
      exact Set.mem_insert (-1 : ℝ) {(1 : ℝ)}
    norm_num at hmem
  refine ⟨biasedRademacherMeasure_one, ?_, ?_, ?_⟩
  · rw [variance_id_biasedRademacherMeasure hp]
    norm_num
  · exact support_biasedRademacherMeasure_of_one_le le_rfl
  · rwa [support_biasedRademacherMeasure_of_one_le le_rfl]

/-- At zero variance (`v = 0`) and `c = 0`, the pushforward of `gaussianReal 0 0` under
`g ↦ Real.sign (g - 0)` is `Measure.dirac 0`, which differs from `biasedRademacherMeasure p` for
every `p : ℝ`. -/
theorem map_sign_sub_gaussianReal_zero_var_witness :
    (gaussianReal 0 0).map (fun g ↦ Real.sign (g - 0)) = Measure.dirac (0 : ℝ) ∧
      ∀ p : ℝ, (gaussianReal 0 0).map (fun g ↦ Real.sign (g - 0)) ≠ biasedRademacherMeasure p := by
  have hmap : (gaussianReal 0 0).map (fun g ↦ Real.sign (g - 0)) = Measure.dirac (0 : ℝ) := by
    rw [gaussianReal_zero_var, Measure.map_dirac' (by fun_prop)]
    simp
  refine ⟨hmap, fun p heq ↦ ?_⟩
  have h0 := congrArg (fun ν : Measure ℝ ↦ ν {(0 : ℝ)}) (hmap.symm.trans heq)
  simp at h0

end ProbabilityTheory
