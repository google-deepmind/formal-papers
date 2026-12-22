/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ExpScaledIntegral
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Quadratic Laplace Transforms and Expected Log-Rates of Proper Complex Gaussians

This module evaluates closed-form Laplace transforms (moment-generating functions at nonpositive
parameters) and expected logarithmic rate functionals for squared moduli of coordinates and rank-one
linear forms of proper complex Gaussian random vectors, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponential pushforward and coordinate expectation transfer**: pushing forward
   `‖v ⬝ᵥ x‖ ^ 2` under the standard circularly symmetric complex Gaussian law
   `properComplexGaussianMeasure 0 1` via the rank-one row matrix
   `L = Matrix.of (fun (_ : Fin 1) k ↦ v k)` and reducing expectations of measurable functions of
   `‖z i - m i‖ ^ 2` and `‖v ⬝ᵥ x‖ ^ 2` to scaled unit-rate exponential expectations.
2. **Quadratic Laplace transforms (MGFs)**: closed-form rational evaluation
   `∫ z, Real.exp (-c * ‖z i - m i‖ ^ 2) ∂(properComplexGaussianMeasure m C)` equal to
   `(1 + c * (C i i).re)⁻¹`, its rank-one standard complex Gaussian specialization
   `(1 + c * ∑ k, ‖v k‖ ^ 2)⁻¹`, and the scalar `stdComplexGaussianMeasure` specialization
   `(1 + c)⁻¹` for all `c ≥ 0` (including singular covariances and `c = 0`).
3. **Expected logarithmic rate integrals and integrability**: closed-form evaluation via
   integration by parts against the exponentially scaled exponential integral `Real.expScaledE1`,
   giving `Real.expScaledE1 (c * (C i i).re)`, `Real.expScaledE1 (c * ∑ k, ‖v k‖ ^ 2)`, and
   `Real.expScaledE1 c`, together with Bochner integrability certificates.
4. **Concrete `Fin 2` witnesses**: active non-diagonal Hermitian positive semidefinite and
   off-axis complex vector witnesses for both quadratic MGFs and expected log-rates, plus
   zero-coupling degeneracy witnesses.

## Main results

- Pushforward and coordinate expectation transfers:
  `ProbabilityTheory.map_normSq_dotProduct_stdComplexGaussian`,
  `ProbabilityTheory.integral_comp_normSq_sub_eval_properComplexGaussian`,
  `ProbabilityTheory.integral_comp_normSq_dotProduct_stdComplexGaussian`.
- Quadratic MGFs and integrability:
  `ProbabilityTheory.integrable_exp_neg_mul_normSq_properComplexGaussian`,
  `ProbabilityTheory.integral_exp_neg_mul_normSq_properComplexGaussian`,
  `ProbabilityTheory.integrable_exp_neg_mul_normSq_dotProduct_stdComplexGaussian`,
  `ProbabilityTheory.integral_exp_neg_mul_normSq_dotProduct_stdComplexGaussian`,
  `ProbabilityTheory.integral_exp_neg_mul_normSq_stdComplexGaussian`.
- Expected log-rates and integrability:
  `ProbabilityTheory.integrable_log_one_add_mul_normSq_properComplexGaussian`,
  `ProbabilityTheory.integral_log_one_add_mul_normSq_properComplexGaussian`,
  `ProbabilityTheory.integrable_log_one_add_mul_normSq_dotProduct_stdComplexGaussian`,
  `ProbabilityTheory.integral_log_one_add_mul_normSq_dotProduct_stdComplexGaussian`,
  `ProbabilityTheory.integral_log_one_add_mul_normSq_stdComplexGaussian`.
- Concrete `Fin 2` witnesses:
  `ProbabilityTheory.witness_finTwo_dotProduct_mgf`,
  `ProbabilityTheory.witness_finTwo_dotProduct_expectedLogRate`,
  `ProbabilityTheory.witness_finTwo_properComplexGaussian_mgf`,
  `ProbabilityTheory.witness_finTwo_properComplexGaussian_expectedLogRate`,
  `ProbabilityTheory.witness_finTwo_zeroCoupling_expectedLogRate`.

## References

- F. D. Neeser and J. L. Massey, "Proper complex random processes with applications to information
  theory", *IEEE Trans. Inf. Theory* **39** (1993), no. 4, 1293–1302, doi:10.1109/18.243446.
- I. E. Telatar, "Capacity of multi-antenna Gaussian channels", *Eur. Trans. Telecommun.* **10**
  (1999), no. 6, 585–595, doi:10.1002/ett.4460100604.
- M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions with Formulas, Graphs,
  and Mathematical Tables*, NBS Applied Mathematics Series **55**, 1964, Ch. 5.
* Zhiguo Ding, H. Vincent Poor, *Advantages of NOMA for Multi-User BackCom Networks*,
  arXiv:2105.14830 (2021) (source licensed under CC BY 4.0).

## Tags

complex Gaussian, Laplace transform, moment-generating function, exponential integral,
expected log-rate
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Topology

namespace ProbabilityTheory

section ExponentialTransferHelpers

private lemma log_one_add_mul_nonneg_and_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ Real.log (1 + a * t) ∧ Real.log (1 + a * t) ≤ a * t := by
  have h1at : 1 ≤ 1 + a * t := by nlinarith
  refine ⟨Real.log_nonneg h1at, ?_⟩
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a * t)]

private lemma integrableOn_log_one_add_mul_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.log (1 + a * t) * Real.exp (-t)) (Ioi 0) := by
  have hpow : Integrable (fun t : ℝ ↦ t) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have htexp : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ioi 0) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one] at hpow
    refine hpow.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [one_mul, smul_eq_mul]
    ring
  refine (htexp.const_mul a).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have ⟨hlog_nn, hlog_le⟩ := log_one_add_mul_nonneg_and_le ha ht.le
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn (Real.exp_pos _).le)]
  calc Real.log (1 + a * t) * Real.exp (-t)
    _ ≤ (a * t) * Real.exp (-t) := mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
    _ = a * (t * Real.exp (-t)) := by ring

private lemma integral_exp_neg_mul_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, Real.exp (-a * t) ∂(expMeasure 1) = (1 + a)⁻¹ := by
  change mgf id (expMeasure 1) (-a) = (1 + a)⁻¹
  rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by linarith), one_div, sub_neg_eq_add]

private lemma integral_log_one_add_mul_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, Real.log (1 + a * t) ∂(expMeasure 1) = Real.expScaledE1 a := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have hcongr : ∫ t in Ioi (0 : ℝ), (1 * Real.exp (-(1 * t))) • Real.log (1 + a * t) =
      ∫ t in Ioi (0 : ℝ), Real.log (1 + a * t) * Real.exp (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [one_mul, smul_eq_mul]
    rw [mul_comm]
  rw [hcongr, Real.expScaledE1_eq_integral_Ioi ha]
  let F : ℝ → ℝ := fun t ↦ -Real.log (1 + a * t) * Real.exp (-t)
  let f₁ : ℝ → ℝ := fun t ↦ Real.log (1 + a * t) * Real.exp (-t)
  let f₂ : ℝ → ℝ := fun t ↦ (a * Real.exp (-t)) / (1 + t * a)
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f₁ t - f₂ t) t := by
    intro t (ht : 0 ≤ t)
    have hden : 1 + a * t ≠ 0 := by positivity
    have hden' : 1 + t * a ≠ 0 := by positivity
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + a * u) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_add 1
    have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 + a * u)) (-(a / (1 + a * t))) t :=
      (hlin.log hden).neg
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (hlog.mul hexp).congr_deriv ?_
    dsimp only [f₁, f₂]
    field_simp [hden, hden']
    ring
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := integrableOn_log_one_add_mul_exp_neg ha
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := Real.integrableOn_mul_exp_neg_div_one_add ha
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ a * (t ^ 1 * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul a
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have ⟨hlog_nn, hlog_le⟩ := log_one_add_mul_nonneg_and_le ha ht
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hlog_nn,
      abs_of_pos (Real.exp_pos (-t))]
    calc Real.log (1 + a * t) * Real.exp (-t)
      _ ≤ (a * t) * Real.exp (-t) := mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
      _ = a * (t ^ 1 * Real.exp (-t)) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hf₁_int.sub hf₂_int) hF_tendsto
  have hF0 : F 0 = 0 := by simp [F]
  rw [integral_sub hf₁_int hf₂_int, hF0, sub_zero, sub_eq_zero] at hftc
  exact hftc

private lemma integral_comp_of_map_eq_scale_expMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ) (hg : Measurable g)
    {v : ℝ} (hmap : μ.map g = (expMeasure 1).map (fun t ↦ v * t))
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (g ω) ∂μ = ∫ t : ℝ, φ (v * t) ∂(expMeasure 1) := by
  rw [← integral_map hg.aemeasurable hφ.stronglyMeasurable.aestronglyMeasurable, hmap,
    integral_map (by fun_prop) hφ.stronglyMeasurable.aestronglyMeasurable]

private lemma integrable_exp_neg_mul_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ Real.exp (-c * g ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (-c * g ω)) μ :=
    (Real.measurable_exp.comp (measurable_const.mul hg)).stronglyMeasurable.aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hg_nn ω)

private lemma integrable_log_one_add_mul_of_map_eq_scale_expMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ) (hg : Measurable g)
    {v : ℝ} (hv : 0 ≤ v) (hmap : μ.map g = (expMeasure 1).map (fun t ↦ v * t))
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ Real.log (1 + c * g ω)) μ := by
  have hmeas : Measurable (fun y : ℝ ↦ Real.log (1 + c * y)) := by fun_prop
  change Integrable ((fun y : ℝ ↦ Real.log (1 + c * y)) ∘ g) μ
  rw [← integrable_map_measure hmeas.stronglyMeasurable.aestronglyMeasurable hg.aemeasurable,
    hmap, integrable_map_measure hmeas.stronglyMeasurable.aestronglyMeasurable (by fun_prop)]
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one]
  refine (integrableOn_log_one_add_mul_exp_neg (mul_nonneg hc hv)).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Function.comp_apply, one_mul, smul_eq_mul, mul_assoc]
  rw [mul_comm]

end ExponentialTransferHelpers

/-! ### 1. Rank-One Pushforward and Coordinate Expectation Transfers -/

section PushforwardTransfers

/-- Pushing forward the standard complex Gaussian measure `properComplexGaussianMeasure 0 1` on
`Fin K → ℂ` along `x ↦ ‖v ⬝ᵥ x‖ ^ 2` yields the rate-one exponential law scaled by
`∑ k : Fin K, ‖v k‖ ^ 2`, proved via the rank-one row matrix `L = Matrix.of (fun _ k ↦ v k)`. -/
@[simp]
theorem map_normSq_dotProduct_stdComplexGaussian {K : ℕ} (v : Fin K → ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1).map
        (fun x ↦ ‖v ⬝ᵥ x‖ ^ 2) =
      (expMeasure 1).map (fun t ↦ (∑ k : Fin K, ‖v k‖ ^ 2) * t) := by
  let L : Matrix (Fin 1) (Fin K) ℂ := Matrix.of (fun (_ : Fin 1) k ↦ v k)
  have hcomp : (fun x : Fin K → ℂ ↦ ‖v ⬝ᵥ x‖ ^ 2) =
      (fun w : Fin 1 → ℂ ↦ ‖w 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) ∘ (fun x ↦ L *ᵥ x + 0) := by
    ext x
    simp [L, Matrix.mulVec, dotProduct]
  have hL : (L * (1 : Matrix (Fin K) (Fin K) ℂ) * Lᴴ).PosSemidef :=
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hcov : ((L * (1 : Matrix (Fin K) (Fin K) ℂ) * Lᴴ) 0 0).re = ∑ k : Fin K, ‖v k‖ ^ 2 := by
    simp only [L, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin K → ℂ) Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero,
    TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hL 0,
    hcov]

/-- Expectation of a measurable function of `‖z i - m i‖ ^ 2` under
`properComplexGaussianMeasure m C` reduces to an integral against `expMeasure 1` scaled by
the coordinate variance `(C i i).re`. -/
theorem integral_comp_normSq_sub_eval_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ z : ι → ℂ, φ (‖z i - m i‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure m C) =
      ∫ t : ℝ, φ ((C i i).re * t) ∂(expMeasure 1) :=
  integral_comp_of_map_eq_scale_expMeasure_one (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2) (by fun_prop)
    (TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure m hC i) φ hφ

/-- Expectation of a measurable function of `‖v ⬝ᵥ x‖ ^ 2` under `properComplexGaussianMeasure 0 1`
reduces to an integral against `expMeasure 1` scaled by `∑ k : Fin K, ‖v k‖ ^ 2`. -/
theorem integral_comp_normSq_dotProduct_stdComplexGaussian
    {K : ℕ} (v : Fin K → ℂ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x : Fin K → ℂ, φ (‖v ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      ∫ t : ℝ, φ ((∑ k : Fin K, ‖v k‖ ^ 2) * t) ∂(expMeasure 1) :=
  integral_comp_of_map_eq_scale_expMeasure_one (fun x : Fin K → ℂ ↦ ‖v ⬝ᵥ x‖ ^ 2) (by fun_prop)
    (map_normSq_dotProduct_stdComplexGaussian v) φ hφ

end PushforwardTransfers

/-! ### 2. Quadratic Laplace Transforms (Moment-Generating Functions) -/

section QuadraticMGF

/-- Integrability of `z ↦ Real.exp (-c * ‖z i - m i‖ ^ 2)` under
`properComplexGaussianMeasure m C` for every `c ≥ 0`. -/
theorem integrable_exp_neg_mul_normSq_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : ι → ℂ ↦ Real.exp (-c * ‖z i - m i‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure m C) :=
  integrable_exp_neg_mul_of_nonneg (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2) (by fun_prop)
    (fun z ↦ sq_nonneg ‖z i - m i‖) hc

/-- Quadratic Laplace transform (MGF) of a proper complex Gaussian coordinate: for any
Hermitian positive semidefinite covariance `C`, coordinate `i`, and `c ≥ 0`,
`∫ z, Real.exp (-c * ‖z i - m i‖ ^ 2) ∂(properComplexGaussianMeasure m C)` equals
`(1 + c * (C i i).re)⁻¹`. -/
theorem integral_exp_neg_mul_normSq_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ι → ℂ, Real.exp (-c * ‖z i - m i‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure m C) =
      (1 + c * (C i i).re)⁻¹ := by
  have hdiag : 0 ≤ (C i i).re := (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  rw [integral_comp_normSq_sub_eval_properComplexGaussian m hC i
    (φ := fun y ↦ Real.exp (-c * y)) (by fun_prop)]
  simpa only [neg_mul, mul_assoc] using integral_exp_neg_mul_expMeasure_one (mul_nonneg hc hdiag)

/-- Integrability of `x ↦ Real.exp (-c * ‖v ⬝ᵥ x‖ ^ 2)` under
`properComplexGaussianMeasure 0 1` for every `c ≥ 0`. -/
theorem integrable_exp_neg_mul_normSq_dotProduct_stdComplexGaussian
    {K : ℕ} (v : Fin K → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : Fin K → ℂ ↦ Real.exp (-c * ‖v ⬝ᵥ x‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
  integrable_exp_neg_mul_of_nonneg (fun x : Fin K → ℂ ↦ ‖v ⬝ᵥ x‖ ^ 2) (by fun_prop)
    (fun x ↦ sq_nonneg ‖v ⬝ᵥ x‖) hc

/-- Quadratic Laplace transform (MGF) of a rank-one linear form `v ⬝ᵥ x` under the standard
circularly symmetric complex Gaussian law `properComplexGaussianMeasure 0 1`: for every `c ≥ 0`,
`∫ x, Real.exp (-c * ‖v ⬝ᵥ x‖ ^ 2) ∂(properComplexGaussianMeasure 0 1)` equals
`(1 + c * ∑ k, ‖v k‖ ^ 2)⁻¹`. -/
theorem integral_exp_neg_mul_normSq_dotProduct_stdComplexGaussian
    {K : ℕ} (v : Fin K → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : Fin K → ℂ, Real.exp (-c * ‖v ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      (1 + c * ∑ k : Fin K, ‖v k‖ ^ 2)⁻¹ := by
  have hsum : 0 ≤ ∑ k : Fin K, ‖v k‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [integral_comp_normSq_dotProduct_stdComplexGaussian v
    (φ := fun y ↦ Real.exp (-c * y)) (by fun_prop)]
  simpa only [neg_mul, mul_assoc] using integral_exp_neg_mul_expMeasure_one (mul_nonneg hc hsum)

/-- Quadratic Laplace transform (MGF) of the standard circularly symmetric complex Gaussian
measure `stdComplexGaussianMeasure` on `ℂ`: for every `c ≥ 0`,
`∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 2) ∂stdComplexGaussianMeasure = (1 + c)⁻¹`. -/
theorem integral_exp_neg_mul_normSq_stdComplexGaussian {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 2) ∂stdComplexGaussianMeasure = (1 + c)⁻¹ := by
  rw [← integral_map (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (f := fun y : ℝ ↦ Real.exp (-c * y))
      (by fun_prop) (by fun_prop),
    map_norm_sq_stdComplexGaussianMeasure]
  exact integral_exp_neg_mul_expMeasure_one hc

end QuadraticMGF

/-! ### 3. Expected Logarithmic Rates -/

section ExpectedLogRate

/-- Integrability of `z ↦ Real.log (1 + c * ‖z i - m i‖ ^ 2)` under
`properComplexGaussianMeasure m C` for any Hermitian positive semidefinite `C` and `c ≥ 0`. -/
theorem integrable_log_one_add_mul_normSq_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : ι → ℂ ↦ Real.log (1 + c * ‖z i - m i‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure m C) :=
  integrable_log_one_add_mul_of_map_eq_scale_expMeasure_one
    (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2) (by fun_prop)
    (RCLike.nonneg_iff.mp hC.diag_nonneg).1
    (TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure m hC i) hc

/-- Expected logarithmic rate of a proper complex Gaussian coordinate: for any Hermitian positive
semidefinite covariance `C`, coordinate `i`, and `c ≥ 0`,
`∫ z, Real.log (1 + c * ‖z i - m i‖ ^ 2) ∂(properComplexGaussianMeasure m C)` equals
`Real.expScaledE1 (c * (C i i).re)`. -/
theorem integral_log_one_add_mul_normSq_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ι → ℂ, Real.log (1 + c * ‖z i - m i‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure m C) =
      Real.expScaledE1 (c * (C i i).re) := by
  have hdiag : 0 ≤ (C i i).re := (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  rw [integral_comp_normSq_sub_eval_properComplexGaussian m hC i
    (φ := fun y ↦ Real.log (1 + c * y)) (by fun_prop)]
  simp_rw [← mul_assoc]
  exact integral_log_one_add_mul_expMeasure_one (mul_nonneg hc hdiag)

/-- Integrability of `x ↦ Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2)` under
`properComplexGaussianMeasure 0 1` for every `c ≥ 0`. -/
theorem integrable_log_one_add_mul_normSq_dotProduct_stdComplexGaussian
    {K : ℕ} (v : Fin K → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : Fin K → ℂ ↦ Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
  integrable_log_one_add_mul_of_map_eq_scale_expMeasure_one
    (fun x : Fin K → ℂ ↦ ‖v ⬝ᵥ x‖ ^ 2) (by fun_prop)
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (map_normSq_dotProduct_stdComplexGaussian v) hc

/-- Expected logarithmic rate of a rank-one linear form `v ⬝ᵥ x` under the standard circularly
symmetric complex Gaussian law `properComplexGaussianMeasure 0 1`: for every `c ≥ 0`,
`∫ x, Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2) ∂(properComplexGaussianMeasure 0 1)` equals
`Real.expScaledE1 (c * ∑ k, ‖v k‖ ^ 2)`. -/
theorem integral_log_one_add_mul_normSq_dotProduct_stdComplexGaussian
    {K : ℕ} (v : Fin K → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : Fin K → ℂ, Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      Real.expScaledE1 (c * ∑ k : Fin K, ‖v k‖ ^ 2) := by
  have hsum : 0 ≤ ∑ k : Fin K, ‖v k‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [integral_comp_normSq_dotProduct_stdComplexGaussian v
    (φ := fun y ↦ Real.log (1 + c * y)) (by fun_prop)]
  simp_rw [← mul_assoc]
  exact integral_log_one_add_mul_expMeasure_one (mul_nonneg hc hsum)

/-- Expected logarithmic rate of the standard circularly symmetric complex Gaussian measure
`stdComplexGaussianMeasure` on `ℂ`: for every `c ≥ 0`,
`∫ z : ℂ, Real.log (1 + c * ‖z‖ ^ 2) ∂stdComplexGaussianMeasure = Real.expScaledE1 c`. -/
theorem integral_log_one_add_mul_normSq_stdComplexGaussian {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ℂ, Real.log (1 + c * ‖z‖ ^ 2) ∂stdComplexGaussianMeasure = Real.expScaledE1 c := by
  have hmeas : Measurable (fun y : ℝ ↦ Real.log (1 + c * y)) := by fun_prop
  rw [← integral_map (by fun_prop) hmeas.stronglyMeasurable.aestronglyMeasurable,
    map_norm_sq_stdComplexGaussianMeasure]
  exact integral_log_one_add_mul_expMeasure_one hc

end ExpectedLogRate

/-! ### 4. Concrete `Fin 2` Complex Gaussian Quadratic MGF and Expected Log-Rate Witnesses -/

section Witnesses

private lemma posSemidef_finTwo_hermitian_offDiag :
    (Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    have hre : (star x ⬝ᵥ
        ((Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).re =
        ((x 0).re - (x 1).im) ^ 2 + ((x 0).im + (x 1).re) ^ 2 +
          (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    have him : (star x ⬝ᵥ
        ((Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).im =
        0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [RCLike.nonneg_iff]
    change 0 ≤ (star x ⬝ᵥ
        ((Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).re ∧
      (star x ⬝ᵥ
        ((Matrix.of ![![2, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).im = 0
    exact ⟨by rw [hre]; positivity, him⟩

private lemma normSq_finTwo_one_I :
    ∑ k : Fin 2, ‖(![(1 : ℂ), Complex.I] : Fin 2 → ℂ) k‖ ^ 2 = 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, norm_one, one_pow,
    Matrix.cons_val_one, Complex.norm_I]
  norm_num

/-- Active `Fin 2` quadratic MGF witness on an off-axis complex vector `![1, Complex.I]` at
coupling `c = 3 / 2`: `∫ x, Real.exp (-(3 / 2) * ‖![1, Complex.I] ⬝ᵥ x‖ ^ 2) = 1 / 4`. -/
theorem witness_finTwo_dotProduct_mgf :
    ∫ x : Fin 2 → ℂ, Real.exp (-(3 / 2 : ℝ) * ‖![1, Complex.I] ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      (1 / 4 : ℝ) := by
  have h := integral_exp_neg_mul_normSq_dotProduct_stdComplexGaussian
    ![(1 : ℂ), Complex.I] (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [normSq_finTwo_one_I, show (1 + (3 / 2 : ℝ) * 2)⁻¹ = (1 / 4 : ℝ) by norm_num] at h
  exact h

/-- Active `Fin 2` expected log-rate witness on an off-axis complex vector `![1, Complex.I]` at
coupling `c = 1 / 2`:
`∫ x, Real.log (1 + (1 / 2) * ‖![1, Complex.I] ⬝ᵥ x‖ ^ 2) = Real.expScaledE1 1`. -/
theorem witness_finTwo_dotProduct_expectedLogRate :
    ∫ x : Fin 2 → ℂ, Real.log (1 + (1 / 2 : ℝ) * ‖![1, Complex.I] ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      Real.expScaledE1 1 := by
  have h := integral_log_one_add_mul_normSq_dotProduct_stdComplexGaussian
    ![(1 : ℂ), Complex.I] (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [normSq_finTwo_one_I, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at h
  exact h

/-- Active `Fin 2` non-diagonal Hermitian positive semidefinite proper complex Gaussian MGF witness
at `c = 1` on coordinate `0` with nonzero complex mean `![1 + Complex.I, 2 - Complex.I]`. -/
theorem witness_finTwo_properComplexGaussian_mgf :
    let m : Fin 2 → ℂ := ![1 + Complex.I, 2 - Complex.I]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    ∫ z : Fin 2 → ℂ, Real.exp (-1 * ‖z 0 - m 0‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure m C) =
      (1 / 3 : ℝ) := by
  intro m C
  have h := integral_exp_neg_mul_normSq_properComplexGaussian m
    posSemidef_finTwo_hermitian_offDiag 0 (by norm_num : (0 : ℝ) ≤ 1)
  have hdiag : (C 0 0).re = 2 := by simp [C]
  rw [hdiag, show (1 + (1 : ℝ) * 2)⁻¹ = (1 / 3 : ℝ) by norm_num] at h
  exact h

/-- Active `Fin 2` non-diagonal Hermitian positive semidefinite proper complex Gaussian expected
log-rate witness at `c = 1 / 2` on coordinate `0` with nonzero complex mean. -/
theorem witness_finTwo_properComplexGaussian_expectedLogRate :
    let m : Fin 2 → ℂ := ![1 + Complex.I, 2 - Complex.I]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    ∫ z : Fin 2 → ℂ, Real.log (1 + (1 / 2 : ℝ) * ‖z 0 - m 0‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure m C) =
      Real.expScaledE1 1 := by
  intro m C
  have h := integral_log_one_add_mul_normSq_properComplexGaussian m
    posSemidef_finTwo_hermitian_offDiag 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hdiag : (C 0 0).re = 2 := by simp [C]
  rw [hdiag, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at h
  exact h

/-- Zero-coupling degeneracy witness on `Fin 2`: at `c = 0`, the expected logarithmic rate vanishes
identically (`Real.expScaledE1 0 = 0`). -/
theorem witness_finTwo_zeroCoupling_expectedLogRate (v : Fin 2 → ℂ) :
    ∫ x : Fin 2 → ℂ, Real.log (1 + (0 : ℝ) * ‖v ⬝ᵥ x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      0 := by
  have h := integral_log_one_add_mul_normSq_dotProduct_stdComplexGaussian v le_rfl
  rwa [zero_mul, Real.expScaledE1_zero] at h

end Witnesses

end ProbabilityTheory
