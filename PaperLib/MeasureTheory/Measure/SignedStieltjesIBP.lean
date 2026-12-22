/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation

/-!
# Cumulative Distribution Functions, Support Localization, and Stieltjes Integration by Parts

Connects finite signed Borel measures `MeasureTheory.RadonSignedMeasure (Icc (0 : ℝ) T)` and the
compact signed Riesz–Markov–Kakutani equivalence `MeasureTheory.signedRieszMarkovEquiv` with
right-continuous bounded-variation cumulative distribution functions on `[0, T]`, non-anticipative
support localization on `[0, t]`, and finite-horizon Lebesgue–Stieltjes integration by parts. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MeasureTheory.RadonSignedMeasure.cdfIcc`: cumulative distribution function
  `s ↦ μ {x : Icc (0 : ℝ) T | x.1 ≤ s}` of a finite signed Borel measure `μ` on `[0, T]`.

## Main results

* `MeasureTheory.RadonSignedMeasure.cdfIcc_of_lt_zero`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_of_le`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_sub_eq_Ioc`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_eq_posPart_sub_negPart`: boundary evaluations, algebraic
  linearity rules, Jordan-decomposition formula, and `(a, b]` increment identity for `cdfIcc`.
* `MeasureTheory.RadonSignedMeasure.boundedVariationOn_cdfIcc_univ`,
  `MeasureTheory.RadonSignedMeasure.boundedVariationOn_cdfIcc`,
  `MeasureTheory.RadonSignedMeasure.continuousWithinAt_cdfIcc`: bounded total variation and
  everywhere right-continuity of `cdfIcc T μ`.
* `MeasureTheory.RadonSignedMeasure.vectorMeasureIcc_cdfIcc_eq_restrict_map`,
  `MeasureTheory.RadonSignedMeasure.vectorMeasureIcc_cdfIcc_eq_map_restrict`,
  `MeasureTheory.RadonSignedMeasure.toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral`,
  `MeasureTheory.RadonSignedMeasure.toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral_extend`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral_extend`:
  pushforward-restriction identification of the finite-horizon Stieltjes vector measure and
  initial-atom splitting of continuous dual pairings on `C(Icc (0 : ℝ) T, ℝ)`.
* `MeasureTheory.RadonSignedMeasure.totalVariation_gt_eq_zero_of_support_Icc`,
  `MeasureTheory.RadonSignedMeasure.abs_gt_eq_zero_of_support_Icc`,
  `MeasureTheory.RadonSignedMeasure.apply_gt_eq_zero_of_support_Icc`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_eq_of_support_Icc`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_T_eq_apply_one`,
  `MeasureTheory.RadonSignedMeasure.cdfIcc_eq_zero_of_support_Icc_of_apply_one`:
  non-anticipative support localization for dual functionals vanishing on functions supported on
  `(t, T]`.
* `MeasureTheory.setIntegral_Ioc_stieltjes_ibp`,
  `MeasureTheory.setIntegral_Ioc_stieltjes_ibp_truncated`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_ibp`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_ibp_of_support_Icc`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_ibp_of_support_Icc_of_apply_one`:
  finite-horizon and non-anticipative Stieltjes integration by parts for continuous
  bounded-variation integrands.
* `MeasureTheory.cdfIcc_dirac_half_witness`,
  `MeasureTheory.stieltjes_ibp_dirac_half_witness`,
  `MeasureTheory.stieltjes_ibp_lebesgue_unitInterval_witness`,
  `MeasureTheory.toContinuousMapDual_dirac_zero_sharpness_witness`,
  `MeasureTheory.stieltjes_ibp_discontinuous_sharpness_witness`:
  concrete `[0, 1]` evaluation and sharpness checks.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  `doi:10.1007/978-3-662-06400-9`.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  John Wiley & Sons, 1999, `ISBN 0-471-31716-0`.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* E. Hewitt, *Integration by Parts for Stieltjes Integrals*, Amer. Math. Monthly **67** (1960),
  419–423, `doi:10.1080/00029890.1960.11989522`.
* Beso Chikvinidze, Michael Mania, Revaz Tevzadze, *Functional Equations for the Stochastic
  Exponential*, arXiv:2112.14189 (2021) (source licensed under CC0 1.0).

## Tags

signed measure, cumulative distribution function, bounded variation, Stieltjes integral,
integration by parts, Riesz-Markov-Kakutani
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Interval

namespace MeasureTheory

private lemma lsmul_real_eq_mul :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ := by
  ext; simp

private lemma lsmul_real_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
  ext; simp

private lemma measurableSet_subinterval_le (T s : ℝ) :
    MeasurableSet {x : Icc (0 : ℝ) T | x.val ≤ s} :=
  measurableSet_le continuous_subtypeVal.measurable measurable_const

private lemma measurableSet_subinterval_Ioc (T a b : ℝ) :
    MeasurableSet {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b} :=
  (measurableSet_lt measurable_const continuous_subtypeVal.measurable).inter
    (measurableSet_le continuous_subtypeVal.measurable measurable_const)

/-! ### 1. Cumulative distribution functions of `RadonSignedMeasure (Icc 0 T)` -/

namespace RadonSignedMeasure

/-- Cumulative distribution function `s ↦ μ {x : Icc (0 : ℝ) T | x.1 ≤ s}` of a finite signed
Borel measure `μ` on `[0, T]`. Equals `0` for `s < 0` and `μ Set.univ` for `T ≤ s`. -/
@[expose]
def cdfIcc (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) : ℝ :=
  μ {x : Icc (0 : ℝ) T | x.val ≤ s}

/-- Definitional unfolding of `cdfIcc T μ s`. -/
theorem cdfIcc_def (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T μ s = μ {x : Icc (0 : ℝ) T | x.val ≤ s} := rfl

/-- Below the left endpoint `0`, `cdfIcc T μ` vanishes identically. -/
@[simp, grind =]
theorem cdfIcc_of_lt_zero (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) {s : ℝ}
    (hs : s < 0) : cdfIcc T μ s = 0 := by
  have hempty : {x : Icc (0 : ℝ) T | x.val ≤ s} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    linarith [x.property.1]
  rw [cdfIcc_def, hempty, ← coe_toSignedMeasure, VectorMeasure.empty]

/-- At or above the right endpoint `T`, `cdfIcc T μ` equals the total mass `μ Set.univ`. -/
@[simp, grind =]
theorem cdfIcc_of_le (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) {s : ℝ}
    (hs : T ≤ s) : cdfIcc T μ s = μ Set.univ := by
  have huniv : {x : Icc (0 : ℝ) T | x.val ≤ s} = Set.univ := by
    ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact x.property.2.trans hs
  rw [cdfIcc_def, huniv]

/-- The cumulative distribution function of the zero signed measure is zero. -/
@[simp]
theorem cdfIcc_zero (T s : ℝ) : cdfIcc T 0 s = 0 := rfl

/-- `cdfIcc T` is additive in the signed measure argument. -/
@[simp]
theorem cdfIcc_add (T : ℝ) (μ ν : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T (μ + ν) s = cdfIcc T μ s + cdfIcc T ν s := rfl

/-- `cdfIcc T` commutes with negation of the signed measure. -/
@[simp]
theorem cdfIcc_neg (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T (-μ) s = -cdfIcc T μ s := rfl

/-- `cdfIcc T` preserves differences of signed measures. -/
@[simp]
theorem cdfIcc_sub (T : ℝ) (μ ν : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T (μ - ν) s = cdfIcc T μ s - cdfIcc T ν s := rfl

/-- `cdfIcc T` commutes with real scalar multiplication of the signed measure. -/
@[simp]
theorem cdfIcc_smul (T c : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T (c • μ) s = c * cdfIcc T μ s := rfl

/-- For a finite positive measure `ρ` on `[0, T]`, `cdfIcc T (ofMeasure ρ) s` is
`ρ.real {x | x.1 ≤ s}`. -/
@[simp]
theorem cdfIcc_ofMeasure (T : ℝ) (ρ : Measure (Icc (0 : ℝ) T)) [IsFiniteMeasure ρ] (s : ℝ) :
    cdfIcc T (ofMeasure ρ) s = ρ.real {x : Icc (0 : ℝ) T | x.val ≤ s} := by
  rw [cdfIcc_def, ofMeasure_apply (measurableSet_subinterval_le T s)]

/-- For a Dirac point mass at `x`, `cdfIcc T (dirac x) s` is the step function `1` if `x.1 ≤ s`
and `0` otherwise. -/
@[simp]
theorem cdfIcc_dirac (T : ℝ) (x : Icc (0 : ℝ) T) (s : ℝ) :
    cdfIcc T (dirac x) s = if x.val ≤ s then 1 else 0 := by
  classical
  rw [cdfIcc_def, dirac_apply x (measurableSet_subinterval_le T s)]
  by_cases hx : x.val ≤ s <;> simp [hx]

/-- Jordan-decomposition expression for `cdfIcc T μ`. -/
theorem cdfIcc_eq_posPart_sub_negPart (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    cdfIcc T μ s =
      μ.toSignedMeasure.toJordanDecomposition.posPart.real {x : Icc (0 : ℝ) T | x.val ≤ s} -
        μ.toSignedMeasure.toJordanDecomposition.negPart.real {x : Icc (0 : ℝ) T | x.val ≤ s} := by
  rw [cdfIcc_def, ← coe_toSignedMeasure]
  exact μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
    (measurableSet_subinterval_le T s)

/-- For `a ≤ b`, the increment `cdfIcc T μ b - cdfIcc T μ a` equals `μ {x | a < x.1 ∧ x.1 ≤ b}`. -/
theorem cdfIcc_sub_eq_Ioc (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) {a b : ℝ}
    (hab : a ≤ b) :
    cdfIcc T μ b - cdfIcc T μ a = μ {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b} := by
  have hunion : {x : Icc (0 : ℝ) T | x.val ≤ a} ∪ {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b} =
      {x : Icc (0 : ℝ) T | x.val ≤ b} := by
    ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h.trans hab
      · exact h
    · intro h
      rcases le_or_gt x.val a with hxa | hax
      · exact Or.inl hxa
      · exact Or.inr ⟨hax, h⟩
  have hdisj : Disjoint {x : Icc (0 : ℝ) T | x.val ≤ a}
      {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b} := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact not_lt.mpr hx1 hx2.1
  have hadd : μ {x : Icc (0 : ℝ) T | x.val ≤ b} =
      μ {x : Icc (0 : ℝ) T | x.val ≤ a} + μ {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b} := by
    change μ.toSignedMeasure {x : Icc (0 : ℝ) T | x.val ≤ b} =
      μ.toSignedMeasure {x : Icc (0 : ℝ) T | x.val ≤ a} +
        μ.toSignedMeasure {x : Icc (0 : ℝ) T | a < x.val ∧ x.val ≤ b}
    rw [← hunion]
    exact VectorMeasure.of_union hdisj (measurableSet_subinterval_le T a)
      (measurableSet_subinterval_Ioc T a b)
  rw [cdfIcc_def, cdfIcc_def, hadd]
  ring

private theorem boundedVariationOn_measureReal_Iic {T : ℝ} (ρ : Measure (Icc (0 : ℝ) T))
    [IsFiniteMeasure ρ] :
    BoundedVariationOn (fun s ↦ ρ.real {x : Icc (0 : ℝ) T | x.val ≤ s}) univ := by
  have hmono : MonotoneOn (fun s ↦ ρ.real {x : Icc (0 : ℝ) T | x.val ≤ s}) univ := by
    intro a _ b _ hab
    exact measureReal_mono fun _ hx ↦ le_trans hx hab
  refine hmono.boundedVariationOn (C := ρ.real Set.univ) fun s _ ↦ ?_
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- The cumulative distribution function `cdfIcc T μ` has bounded variation on `ℝ`. -/
theorem boundedVariationOn_cdfIcc_univ (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) :
    BoundedVariationOn (cdfIcc T μ) univ := by
  have hsub := (boundedVariationOn_measureReal_Iic
    μ.toSignedMeasure.toJordanDecomposition.posPart).sub
      (boundedVariationOn_measureReal_Iic μ.toSignedMeasure.toJordanDecomposition.negPart)
  exact hsub.congr fun s _ ↦ (cdfIcc_eq_posPart_sub_negPart T μ s).symm

/-- The cumulative distribution function `cdfIcc T μ` has bounded variation on every subset of `ℝ`
(in particular on `Icc 0 T`). -/
theorem boundedVariationOn_cdfIcc (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : Set ℝ) :
    BoundedVariationOn (cdfIcc T μ) s :=
  (boundedVariationOn_cdfIcc_univ T μ).mono (subset_univ s)

private theorem continuousWithinAt_measureReal_Iic {T : ℝ} (ρ : Measure (Icc (0 : ℝ) T))
    [IsFiniteMeasure ρ] (s : ℝ) :
    ContinuousWithinAt (fun t ↦ ρ.real {x : Icc (0 : ℝ) T | x.val ≤ t}) (Ici s) s := by
  let F : ℝ → ℝ := fun t ↦ ρ.real {x : Icc (0 : ℝ) T | x.val ≤ t}
  have hF_mono : Monotone F := fun a b hab ↦ measureReal_mono fun _ hx ↦ le_trans hx hab
  let u : ℕ → ℝ := fun n ↦ s + 1 / ((n : ℝ) + 1)
  have hu_anti : Antitone u := by
    intro m n hmn
    dsimp [u]
    gcongr
  have hu_gt (n : ℕ) : s < u n := by
    dsimp [u]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hinter : (⋂ n : ℕ, {x : Icc (0 : ℝ) T | x.val ≤ u n}) =
      {x : Icc (0 : ℝ) T | x.val ≤ s} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hxn := hx n
      dsimp [u] at hxn
      linarith
    · intro hx n
      exact hx.trans (hu_gt n).le
  have hmeas_tendsto : Tendsto (fun n : ℕ ↦ ρ {x : Icc (0 : ℝ) T | x.val ≤ u n}) atTop
      (𝓝 (ρ {x : Icc (0 : ℝ) T | x.val ≤ s})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_subinterval_le T (u n)).nullMeasurableSet)
      (fun m n hmn _ hx ↦ le_trans hx (hu_anti hmn))
      ⟨0, measure_ne_top ρ _⟩
  have hreal_tendsto : Tendsto (fun n : ℕ ↦ F (u n)) atTop (𝓝 (F s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hmeas_tendsto
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal_tendsto) ε hε
  have hNF : F (u N) - F s < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h
    exact h.2
  refine ⟨u N - s, sub_pos.mpr (hu_gt N), fun t ht_mem htdist ↦ ?_⟩
  have hst : s ≤ t := ht_mem
  have htu : t < u N := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at htdist
    linarith
  have hle1 : F s ≤ F t := hF_mono hst
  have hle2 : F t ≤ F (u N) := hF_mono htu.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- The cumulative distribution function `cdfIcc T μ` is right-continuous at every `s : ℝ`. -/
theorem continuousWithinAt_cdfIcc (T : ℝ) (μ : RadonSignedMeasure (Icc (0 : ℝ) T)) (s : ℝ) :
    ContinuousWithinAt (cdfIcc T μ) (Ici s) s := by
  have hdiff : ContinuousWithinAt
      (fun t ↦ μ.toSignedMeasure.toJordanDecomposition.posPart.real
        {x : Icc (0 : ℝ) T | x.val ≤ t} -
        μ.toSignedMeasure.toJordanDecomposition.negPart.real {x : Icc (0 : ℝ) T | x.val ≤ t})
      (Ici s) s :=
    (continuousWithinAt_measureReal_Iic _ s).sub (continuousWithinAt_measureReal_Iic _ s)
  exact hdiff.congr (fun t _ ↦ cdfIcc_eq_posPart_sub_negPart T μ t)
    (cdfIcc_eq_posPart_sub_negPart T μ s)

/-- Right-continuity of `cdfIcc T μ` restricted to `[s, b]`. -/
private theorem continuousWithinAt_cdfIcc_Icc {T b : ℝ} (μ : RadonSignedMeasure (Icc (0 : ℝ) T))
    (s : ℝ) : ContinuousWithinAt (cdfIcc T μ) (Icc s b) s :=
  (continuousWithinAt_cdfIcc T μ s).mono Icc_subset_Ici_self

/-- On `[0, T]`, the finite-horizon Stieltjes vector measure `hG.vectorMeasureIcc hT` of
`cdfIcc T μ` coincides with `(μ.toSignedMeasure.map Subtype.val).restrict (Ioc 0 T)`. -/
theorem vectorMeasureIcc_cdfIcc_eq_restrict_map {T : ℝ} (hT : 0 ≤ T)
    (μ : RadonSignedMeasure (Icc (0 : ℝ) T))
    (hG : BoundedVariationOn (cdfIcc T μ) (Icc 0 T)) :
    hG.vectorMeasureIcc hT =
      (μ.toSignedMeasure.map (Subtype.val : Icc (0 : ℝ) T → ℝ)).restrict (Ioc 0 T) := by
  refine VectorMeasure.ext_of_restrict_Ioc hT (hG.vectorMeasureIcc_restrict hT) ?_ fun x hx ↦ ?_
  · rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  · rw [hG.vectorMeasureIcc_Ioc hT (continuousWithinAt_cdfIcc_Icc μ 0)
        (continuousWithinAt_cdfIcc_Icc μ x) (left_mem_Icc.mpr hT) hx hx.1,
      cdfIcc_sub_eq_Ioc T μ hx.1,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      VectorMeasure.map_apply _ continuous_subtypeVal.measurable measurableSet_Ioc]
    rfl

/-- Equivalently, `hG.vectorMeasureIcc hT` is the pushforward of `μ.toSignedMeasure` restricted to
`{x : Icc (0 : ℝ) T | 0 < x.1}` along `Subtype.val`. -/
theorem vectorMeasureIcc_cdfIcc_eq_map_restrict {T : ℝ} (hT : 0 ≤ T)
    (μ : RadonSignedMeasure (Icc (0 : ℝ) T))
    (hG : BoundedVariationOn (cdfIcc T μ) (Icc 0 T)) :
    hG.vectorMeasureIcc hT =
      (μ.toSignedMeasure.restrict {x : Icc (0 : ℝ) T | 0 < x.val}).map
        (Subtype.val : Icc (0 : ℝ) T → ℝ) := by
  rw [vectorMeasureIcc_cdfIcc_eq_restrict_map hT μ hG,
    VectorMeasure.restrict_map _ continuous_subtypeVal.measurable measurableSet_Ioc]
  have hpre : (Subtype.val : Icc (0 : ℝ) T → ℝ) ⁻¹' Ioc 0 T =
      {x : Icc (0 : ℝ) T | 0 < x.val} := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ ↦ x.property.2
  rw [hpre]

/-- Pairing `μ : RadonSignedMeasure (Icc (0 : ℝ) T)` with a continuous function `f` splits into
the initial-atom contribution `f 0 * cdfIcc T μ 0` and the finite-horizon Stieltjes integral over
`Ioc 0 T`. -/
theorem toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral {T : ℝ} (hT : 0 ≤ T)
    (μ : RadonSignedMeasure (Icc (0 : ℝ) T))
    (hG : BoundedVariationOn (cdfIcc T μ) (Icc 0 T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    μ.toContinuousMapDual ⟨fun x ↦ f x.val, hf.domRestrict⟩ =
      f 0 * cdfIcc T μ 0 + ∫ᵛ s in Ioc 0 T, f s ∂• (hG.vectorMeasureIcc hT) := by
  -- Step 1: Rewrite the dual pairing as a full vector integral against `μ.toSignedMeasure`.
  let fIcc : C(Icc (0 : ℝ) T, ℝ) := ⟨fun x ↦ f x.val, hf.domRestrict⟩
  have hf_int : μ.toSignedMeasure.Integrable fIcc := by
    have hfin : IsFiniteMeasure μ.toSignedMeasure.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
    exact fIcc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdual : μ.toContinuousMapDual fIcc = ∫ᵛ x, f x.val ∂• μ.toSignedMeasure := by
    rw [toContinuousMapDual_apply, lsmul_real_eq_mul]
    exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
      μ.toSignedMeasure hf_int).symm
  -- Step 2: Partition `[0, T] = {0} ⊔ {x | 0 < x.1}` and evaluate both pieces.
  let x₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  let posSet : Set (Icc (0 : ℝ) T) := {x | 0 < x.val}
  have hposMeas : MeasurableSet posSet :=
    measurableSet_lt measurable_const continuous_subtypeVal.measurable
  have hdisj : Disjoint ({x₀} : Set (Icc (0 : ℝ) T)) posSet := by
    rw [disjoint_singleton_left]
    simp [posSet, x₀]
  have huniv : ({x₀} : Set (Icc (0 : ℝ) T)) ∪ posSet = Set.univ := by
    ext x
    simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem_univ, iff_true, posSet]
    rcases eq_or_lt_of_le x.property.1 with h0 | hpos
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr hpos
  have hsplit : ∫ᵛ x, f x.val ∂• μ.toSignedMeasure =
      ∫ᵛ x in ({x₀} : Set (Icc (0 : ℝ) T)), f x.val ∂• μ.toSignedMeasure +
        ∫ᵛ x in posSet, f x.val ∂• μ.toSignedMeasure := by
    rw [← VectorMeasure.setIntegral_univ, ← huniv]
    exact VectorMeasure.setIntegral_union hdisj (measurableSet_singleton x₀) hposMeas
      hf_int.integrableOn hf_int.integrableOn
  have hsing_eq : ({x₀} : Set (Icc (0 : ℝ) T)) = {x : Icc (0 : ℝ) T | x.val ≤ 0} := by
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, Subtype.ext_iff, x₀]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h x.property.1⟩
  have hzero_term : ∫ᵛ x in ({x₀} : Set (Icc (0 : ℝ) T)), f x.val ∂• μ.toSignedMeasure =
      f 0 * cdfIcc T μ 0 := by
    rw [VectorMeasure.integral_singleton, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      cdfIcc_def, hsing_eq, coe_toSignedMeasure]
  -- Step 3: Pull the Stieltjes integral back along the closed embedding `Subtype.val`.
  have hmap : ∫ᵛ s in Ioc 0 T, f s ∂• (hG.vectorMeasureIcc hT) =
      ∫ᵛ x in posSet, f x.val ∂• μ.toSignedMeasure := by
    rw [hG.vectorMeasureIcc_restrict hT, vectorMeasureIcc_cdfIcc_eq_restrict_map hT μ hG]
    change ∫ᵛ s in Ioc 0 T, f s ∂• (μ.toSignedMeasure.map Subtype.val) = _
    have hpre : (Subtype.val : Icc (0 : ℝ) T → ℝ) ⁻¹' Ioc 0 T = posSet := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, posSet, and_iff_left_iff_imp]
      exact fun _ ↦ x.property.2
    rw [(IsClosed.isClosedEmbedding_subtypeVal isClosed_Icc).setIntegral_map_vectorMeasure
      measurableSet_Ioc, hpre]
  rw [hdual, hsplit, hzero_term, hmap]

/-- Pairing `μ : RadonSignedMeasure (Icc (0 : ℝ) T)` with `f : C(Icc (0 : ℝ) T, ℝ)` expressed
via the zero-extension `Function.extend Subtype.val f 0`. -/
theorem toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral_extend {T : ℝ} (hT : 0 ≤ T)
    (μ : RadonSignedMeasure (Icc (0 : ℝ) T))
    (hG : BoundedVariationOn (cdfIcc T μ) (Icc 0 T))
    (f : C(Icc (0 : ℝ) T, ℝ)) :
    μ.toContinuousMapDual f =
      f ⟨0, left_mem_Icc.mpr hT⟩ * cdfIcc T μ 0 +
        ∫ᵛ s in Ioc 0 T, Function.extend Subtype.val f 0 s ∂• (hG.vectorMeasureIcc hT) := by
  let g : ℝ → ℝ := Function.extend Subtype.val f 0
  have hg_eq : EqOn g (Set.IccExtend hT f) (Icc 0 T) := fun x hx ↦ by
    rw [Set.IccExtend_of_mem hT f hx]
    exact Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (f.continuous.Icc_extend'.continuousOn).congr hg_eq
  have hf_eq : (⟨fun x : Icc (0 : ℝ) T ↦ g x.val, hg_cont.domRestrict⟩ :
      C(Icc (0 : ℝ) T, ℝ)) = f := by
    ext x
    exact Subtype.val_injective.extend_apply f 0 x
  have h := toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral hT μ hG hg_cont
  rw [hf_eq] at h
  have hg0 : g 0 = f ⟨0, left_mem_Icc.mpr hT⟩ :=
    Subtype.val_injective.extend_apply f 0 ⟨0, left_mem_Icc.mpr hT⟩
  rwa [hg0] at h

end RadonSignedMeasure

/-- Dual-pairing to Stieltjes integral identity for `Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)` via
`signedRieszMarkovEquiv Λ`. -/
theorem signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral {T : ℝ} (hT : 0 ≤ T)
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hG : BoundedVariationOn (RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ)) (Icc 0 T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Λ ⟨fun x ↦ f x.val, hf.domRestrict⟩ =
      f 0 * RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) 0 +
        ∫ᵛ s in Ioc 0 T, f s ∂• (hG.vectorMeasureIcc hT) := by
  have h := RadonSignedMeasure.toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral hT
    (signedRieszMarkovEquiv Λ) hG hf
  rwa [← signedRieszMarkovEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply] at h

/-- Dual-pairing to Stieltjes integral identity for `Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)` and
`f : C(Icc (0 : ℝ) T, ℝ)` via `Function.extend Subtype.val f 0`. -/
theorem signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral_extend {T : ℝ} (hT : 0 ≤ T)
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hG : BoundedVariationOn (RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ)) (Icc 0 T))
    (f : C(Icc (0 : ℝ) T, ℝ)) :
    Λ f = f ⟨0, left_mem_Icc.mpr hT⟩ * RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) 0 +
      ∫ᵛ s in Ioc 0 T, Function.extend Subtype.val f 0 s ∂• (hG.vectorMeasureIcc hT) := by
  have h := RadonSignedMeasure.toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral_extend hT
    (signedRieszMarkovEquiv Λ) hG f
  rwa [← signedRieszMarkovEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply] at h

/-! ### 2. Non-anticipative support localization -/

namespace RadonSignedMeasure

private theorem posPart_gt_eq_zero_of_support_Icc {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0) :
    (signedRieszMarkovEquiv Λ).toSignedMeasure.toJordanDecomposition.posPart
      {x : Icc (0 : ℝ) T | t < x.val} = 0 := by
  -- Step 1: Isolate `{x | t < x.1} \ S` on a Hahn carrier `S` for `(signedRieszMarkovEquiv Λ)`.
  let μ := signedRieszMarkovEquiv Λ
  let j := μ.toSignedMeasure.toJordanDecomposition
  let U : Set (Icc (0 : ℝ) T) := {x | t < x.val}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtypeVal
  obtain ⟨S, hS, hSpos, hSneg⟩ := j.mutuallySingular
  have hU_eq : j.posPart U = j.posPart (U ∩ Sᶜ) := by
    conv_lhs => rw [← Set.inter_union_compl U S]
    rw [measure_union (disjoint_compl_right.mono_left inter_subset_right |>.mono_right
      inter_subset_right) (hU_open.measurableSet.inter hS.compl)]
    have h0 : j.posPart (U ∩ S) = 0 := measure_mono_null inter_subset_right hSpos
    rw [h0, zero_add]
  suffices hreal : j.posPart.real (U ∩ Sᶜ) = 0 by
    rw [(measureReal_eq_zero_iff (measure_ne_top j.posPart (U ∩ Sᶜ))).mp hreal] at hU_eq
    exact hU_eq
  -- Step 2: Inner-approximate `U ∩ Sᶜ` and `S` by compacts `C₁` and `C₂` within `ε / 2`.
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨C₁, hC₁sub, hC₁comp, hC₁μ⟩ :=
    (hU_open.measurableSet.inter hS.compl).exists_isCompact_sdiff_lt
      (measure_ne_top j.posPart (U ∩ Sᶜ)) hδpos.ne'
  obtain ⟨C₂, hC₂sub, hC₂comp, hC₂μ⟩ :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top j.negPart S) hδpos.ne'
  have hC₁open : C₁ ⊆ U \ C₂ := fun x hx ↦
    ⟨(hC₁sub hx).1, fun hx₂ ↦ (hC₁sub hx).2 (hC₂sub hx₂)⟩
  -- Step 3: Build a Urysohn bump `φ` equal to `1` on `C₁` and vanishing outside `U \ C₂`.
  obtain ⟨φ, hφ1, _, hφsupp, hφ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hC₁comp (hU_open.sdiff hC₂comp.isClosed) hC₁open
  have hφ_vanish : ∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt.mpr hx (hφsupp hm).1
  have hΛφ : Λ φ = 0 := hsupp φ hφ_vanish
  rw [signedRieszMarkovEquiv_apply_integral Λ φ] at hΛφ
  have hφ_int_pos : Integrable (fun x ↦ φ x) j.posPart :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_int_neg : Integrable (fun x ↦ φ x) j.negPart :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC₁_meas : MeasurableSet C₁ := hC₁comp.isClosed.measurableSet
  have hpos_lower : j.posPart.real C₁ ≤ ∫ x, φ x ∂j.posPart := by
    rw [← integral_indicator_one hC₁_meas]
    refine integral_mono ((integrableOn_const (measure_ne_top j.posPart C₁)).integrable_indicator
      hC₁_meas) hφ_int_pos fun x ↦ ?_
    by_cases hx : x ∈ C₁
    · simp [hx, hφ1 hx]
    · simp [hx, (hφ01 x).1]
  have hSdiff_meas : MeasurableSet (S \ C₂) := hS.diff hC₂comp.isClosed.measurableSet
  have hneg_upper : ∫ x, φ x ∂j.negPart ≤ j.negPart.real (S \ C₂) := by
    rw [← integral_indicator_one hSdiff_meas]
    refine integral_mono_ae hφ_int_neg
      ((integrableOn_const (measure_ne_top j.negPart (S \ C₂))).integrable_indicator hSdiff_meas)
      ?_
    have haeS : ∀ᵐ x ∂j.negPart, x ∈ S := ae_iff.mpr hSneg
    filter_upwards [haeS] with x hxS
    by_cases hx₂ : x ∈ C₂
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hφsupp hm).2 hx₂
      simp [hφ0, show x ∉ S \ C₂ from fun h ↦ h.2 hx₂]
    · simp [hxS, hx₂, (hφ01 x).2]
  have hC₁_diff : j.posPart.real ((U ∩ Sᶜ) \ C₁) ≤ ε / 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hC₁μ.le
  have hC₂_diff : j.negPart.real (S \ C₂) ≤ ε / 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hC₂μ.le
  have hsplit_C₁ : j.posPart.real (U ∩ Sᶜ) =
      j.posPart.real C₁ + j.posPart.real ((U ∩ Sᶜ) \ C₁) := by
    conv_lhs => rw [← union_sdiff_cancel hC₁sub]
    exact measureReal_union disjoint_sdiff_self_right
      ((hU_open.measurableSet.inter hS.compl).diff hC₁_meas)
  linarith

/-- If `Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)` vanishes on all continuous functions vanishing on
`{x | x.1 ≤ t}`, then the total variation measure of `signedRieszMarkovEquiv Λ` vanishes on
`{x | t < x.1}`. -/
theorem totalVariation_gt_eq_zero_of_support_Icc {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0) :
    (signedRieszMarkovEquiv Λ).toSignedMeasure.totalVariation
      {x : Icc (0 : ℝ) T | t < x.val} = 0 := by
  have hpos := posPart_gt_eq_zero_of_support_Icc Λ hsupp
  have hneg_supp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → (-Λ) φ = 0 := fun φ hφ ↦ by
    rw [_root_.neg_apply, hsupp φ hφ, neg_zero]
  have hneg := posPart_gt_eq_zero_of_support_Icc (-Λ) hneg_supp
  have hneg_equiv : signedRieszMarkovEquiv (-Λ) = -signedRieszMarkovEquiv Λ :=
    LinearMap.map_neg signedRieszMarkovEquiv.toLinearMap Λ
  rw [hneg_equiv, toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart] at hneg
  rw [SignedMeasure.totalVariation, _root_.add_apply, hpos, hneg, add_zero]

/-- Under the support localization hypothesis on `[0, t]`, `|signedRieszMarkovEquiv Λ|` vanishes
on `{x : Icc (0 : ℝ) T | t < x.1}`. -/
theorem abs_gt_eq_zero_of_support_Icc {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0) :
    |signedRieszMarkovEquiv Λ| {x : Icc (0 : ℝ) T | t < x.val} = 0 := by
  rw [abs_eq_totalVariation, ofMeasure_apply
    (measurableSet_lt measurable_const continuous_subtypeVal.measurable), measureReal_def,
    totalVariation_gt_eq_zero_of_support_Icc Λ hsupp, ENNReal.toReal_zero]

/-- Under the support localization hypothesis on `[0, t]`, `signedRieszMarkovEquiv Λ` vanishes on
`{x : Icc (0 : ℝ) T | t < x.1}`. -/
theorem apply_gt_eq_zero_of_support_Icc {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0) :
    signedRieszMarkovEquiv Λ {x : Icc (0 : ℝ) T | t < x.val} = 0 := by
  rw [← coe_toSignedMeasure]
  exact SignedMeasure.null_of_totalVariation_zero _
    (totalVariation_gt_eq_zero_of_support_Icc Λ hsupp)

/-- Under the support localization hypothesis on `[0, t]`, `cdfIcc T (signedRieszMarkovEquiv Λ)`
is constant on `[t, ∞)`: for all `s` with `t ≤ s`, `cdfIcc T μ s = cdfIcc T μ t`. -/
theorem cdfIcc_eq_of_support_Icc {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0)
    {s : ℝ} (hts : t ≤ s) :
    cdfIcc T (signedRieszMarkovEquiv Λ) s = cdfIcc T (signedRieszMarkovEquiv Λ) t := by
  have hnull : (signedRieszMarkovEquiv Λ).toSignedMeasure.totalVariation
      {x : Icc (0 : ℝ) T | t < x.val ∧ x.val ≤ s} = 0 :=
    measure_mono_null (fun _ hx ↦ hx.1) (totalVariation_gt_eq_zero_of_support_Icc Λ hsupp)
  have hdiff : cdfIcc T (signedRieszMarkovEquiv Λ) s -
      cdfIcc T (signedRieszMarkovEquiv Λ) t = 0 := by
    rw [cdfIcc_sub_eq_Ioc T (signedRieszMarkovEquiv Λ) hts, ← coe_toSignedMeasure]
    exact SignedMeasure.null_of_totalVariation_zero _ hnull
  exact sub_eq_zero.mp hdiff

/-- Evaluation of `cdfIcc T (signedRieszMarkovEquiv Λ) T` equals `Λ 1`. -/
theorem cdfIcc_T_eq_apply_one (T : ℝ) (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)) :
    cdfIcc T (signedRieszMarkovEquiv Λ) T = Λ 1 := by
  have h1 := signedRieszMarkovEquiv_apply_integral Λ (1 : C(Icc (0 : ℝ) T, ℝ))
  simp only [one_apply, integral_const, smul_eq_mul, mul_one] at h1
  rw [cdfIcc_of_le T _ le_rfl, ← coe_toSignedMeasure,
    (signedRieszMarkovEquiv Λ).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
      MeasurableSet.univ]
  exact h1.symm

/-- If `Λ` is localized on `[0, t]` and vanishes on constants (`Λ 1 = 0`), then
`cdfIcc T (signedRieszMarkovEquiv Λ) s = 0` for all `s ≥ t` (and in particular at `t` and `T`
when `t ≤ T`). -/
theorem cdfIcc_eq_zero_of_support_Icc_of_apply_one {T t : ℝ}
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0)
    (h1 : Λ 1 = 0) {s : ℝ} (hts : t ≤ s) :
    cdfIcc T (signedRieszMarkovEquiv Λ) s = 0 := by
  rw [cdfIcc_eq_of_support_Icc Λ hsupp hts]
  rcases le_or_gt t T with htT | hTt
  · rw [← cdfIcc_eq_of_support_Icc Λ hsupp htT, cdfIcc_T_eq_apply_one, h1]
  · rw [cdfIcc_of_le T _ hTt.le, ← cdfIcc_of_le T (signedRieszMarkovEquiv Λ) le_rfl,
      cdfIcc_T_eq_apply_one, h1]

end RadonSignedMeasure

/-! ### 3. Stieltjes integration by parts for continuous BV integrands -/

section StieltjesIBP

/-- The truncated increment kernel `K(s) := if s ≤ t then G t - G s else 0` preserves bounded
variation on `[a, b]` for `t ∈ [a, b]`. -/
theorem boundedVariationOn_ite_sub_of_le {a b t : ℝ} (ht : t ∈ Icc a b) {G : ℝ → ℝ}
    (hG : BoundedVariationOn G (Icc a b)) :
    BoundedVariationOn (fun s ↦ if s ≤ t then G t - G s else 0) (Icc a b) := by
  let K : ℝ → ℝ := fun s ↦ if s ≤ t then G t - G s else 0
  have hunion : Icc a b = Icc a t ∪ Icc t b := (Icc_union_Icc_eq_Icc ht.1 ht.2).symm
  have hsplit : eVariationOn K (Icc a b) =
      eVariationOn K (Icc a t) + eVariationOn K (Icc t b) := by
    rw [hunion]
    exact eVariationOn.union K (isGreatest_Icc ht.1) (isLeast_Icc ht.2)
  have h1 : BoundedVariationOn K (Icc a t) := by
    have hconst : BoundedVariationOn (fun _ : ℝ ↦ G t) (Icc a t) :=
      monotoneOn_const.boundedVariationOn (C := |G t|) fun _ _ ↦ le_rfl
    have hdiff := hconst.sub (hG.mono (Icc_subset_Icc_right ht.2))
    exact hdiff.congr fun s hs ↦ by simp [K, hs.2]
  have h2 : eVariationOn K (Icc t b) = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro x hx y hy
    have hval (z : ℝ) (hz : z ∈ Icc t b) : K z = 0 := by
      dsimp [K]
      split_ifs with hzt
      · rw [le_antisymm hzt hz.1, sub_self]
      · rfl
    rw [hval x hx, hval y hy, edist_self]
  rw [BoundedVariationOn, hsplit, h2, add_zero]
  exact h1

/-- The truncated increment kernel `K(s) := if s ≤ t then G t - G s else 0` preserves
right-continuity within `[a, b]`, including at the cutoff point `t`. -/
theorem continuousWithinAt_ite_sub_of_le {a b : ℝ} (t : ℝ) {G : ℝ → ℝ}
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s) :
    ∀ s ∈ Icc a b,
      ContinuousWithinAt (fun u ↦ if u ≤ t then G t - G u else 0) (Icc s b) s := by
  intro s hs
  let K : ℝ → ℝ := fun u ↦ if u ≤ t then G t - G u else 0
  rcases lt_or_ge s t with hst | hts
  · have hsub : ContinuousWithinAt (fun u ↦ G t - G u) (Icc s b) s :=
      continuousWithinAt_const.sub (hG_rc s hs)
    have hev : (fun u ↦ G t - G u) =ᶠ[𝓝[Icc s b] s] K := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with u hu
      simp [K, (show u < t from hu).le]
    exact hsub.congr_of_eventuallyEq hev.symm (by simp [hst.le])
  · have hmem : ∀ u ∈ Icc s b, (if u ≤ t then G t - G u else 0) = 0 := fun u hu ↦ by
      split_ifs with hut
      · rw [le_antisymm hut (hts.trans hu.1), sub_self]
      · rfl
    exact continuousWithinAt_const.congr
      (fun u hu ↦ hmem u hu) (hmem s ⟨le_rfl, hs.2⟩)

private lemma vectorMeasureIcc_restrict_Ioc_self {a b t : ℝ} (ht : t ∈ Icc a b) {G : ℝ → ℝ}
    (hG_at : BoundedVariationOn G (Icc a t)) :
    (hG_at.vectorMeasureIcc ht.1).restrict (Ioc a b) = hG_at.vectorMeasureIcc ht.1 := by
  rw [← hG_at.vectorMeasureIcc_restrict ht.1,
    VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, min_eq_right ht.2]

private lemma vectorMeasureIcc_Ioc_trunc {a t x : ℝ} (hat : a ≤ t) {G : ℝ → ℝ}
    (hG_at : BoundedVariationOn G (Icc a t))
    (hG_at_rc : ∀ s ∈ Icc a t, ContinuousWithinAt G (Icc s t) s) (hax : a ≤ x) :
    hG_at.vectorMeasureIcc hat (Ioc a x) = G (min x t) - G a := by
  rcases le_or_gt x t with hxt | htx
  · rw [min_eq_left hxt]
    exact hG_at.vectorMeasureIcc_Ioc hat (hG_at_rc a (left_mem_Icc.mpr hat))
      (hG_at_rc x ⟨hax, hxt⟩) (left_mem_Icc.mpr hat) ⟨hax, hxt⟩ hax
  · rw [min_eq_right htx.le, ← hG_at.vectorMeasureIcc_restrict hat,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_right htx.le]
    exact hG_at.vectorMeasureIcc_Ioc hat (hG_at_rc a (left_mem_Icc.mpr hat))
      (hG_at_rc t (right_mem_Icc.mpr hat)) (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat

/-- As vector measures on `ℝ`, the finite-horizon Stieltjes measure of the truncated kernel
`K(s) := if s ≤ t then G t - G s else 0` on `[a, b]` is `- (hG_at.vectorMeasureIcc ht.1)`. -/
theorem vectorMeasureIcc_ite_sub_of_le_eq_neg {a b t : ℝ} (ht : t ∈ Icc a b) {G : ℝ → ℝ}
    (hG : BoundedVariationOn G (Icc a b))
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s)
    (hK : BoundedVariationOn (fun s ↦ if s ≤ t then G t - G s else 0) (Icc a b)) :
    hK.vectorMeasureIcc (ht.1.trans ht.2) =
      -((hG.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1) := by
  let hab := ht.1.trans ht.2
  let hG_at := hG.mono (Icc_subset_Icc_right ht.2)
  have hK_rc := continuousWithinAt_ite_sub_of_le t hG_rc
  have hG_at_rc : ∀ s ∈ Icc a t, ContinuousWithinAt G (Icc s t) s := fun s hs ↦
    (hG_rc s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)
  have hres_neg : (-(hG_at.vectorMeasureIcc ht.1)).restrict (Ioc a b) =
      -(hG_at.vectorMeasureIcc ht.1) := by
    rw [VectorMeasure.restrict_neg, vectorMeasureIcc_restrict_Ioc_self ht hG_at]
  refine VectorMeasure.ext_of_restrict_Ioc hab (hK.vectorMeasureIcc_restrict hab) hres_neg
    fun x hx ↦ ?_
  rw [hK.vectorMeasureIcc_Ioc hab (hK_rc a (left_mem_Icc.mpr hab)) (hK_rc x hx)
    (left_mem_Icc.mpr hab) hx hx.1, neg_apply,
    vectorMeasureIcc_Ioc_trunc ht.1 hG_at hG_at_rc hx.1]
  rcases le_or_gt x t with hxt | htx
  · simp [ht.1, hxt]
  · simp [ht.1, not_le.mpr htx, min_eq_right htx.le]

/-- Negating the Stieltjes integral against the truncated kernel `K` on `(a, b]` recovers the
Stieltjes integral against `G` on `(a, t]`. -/
theorem neg_setIntegral_Ioc_ite_sub_of_le_eq {a b t : ℝ} (ht : t ∈ Icc a b) (f : ℝ → ℝ)
    {G : ℝ → ℝ} (hG : BoundedVariationOn G (Icc a b))
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s)
    (hK : BoundedVariationOn (fun s ↦ if s ≤ t then G t - G s else 0) (Icc a b)) :
    -∫ᵛ s in Ioc a b, f s ∂• (hK.vectorMeasureIcc (ht.1.trans ht.2)) =
      ∫ᵛ s in Ioc a t, f s ∂• ((hG.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1) := by
  let hG_at := hG.mono (Icc_subset_Icc_right ht.2)
  change -∫ᵛ s, f s ∂• ((hK.vectorMeasureIcc (ht.1.trans ht.2)).restrict (Ioc a b)) =
    ∫ᵛ s, f s ∂• ((hG_at.vectorMeasureIcc ht.1).restrict (Ioc a t))
  rw [hK.vectorMeasureIcc_restrict (ht.1.trans ht.2), hG_at.vectorMeasureIcc_restrict ht.1,
    vectorMeasureIcc_ite_sub_of_le_eq_neg ht hG hG_rc hK,
    VectorMeasure.integral_neg_vectorMeasure, neg_neg]

/-- If `G` is constant on `[t, b]` (`G s = G t` for `s ∈ Icc t b`), then its finite-horizon
Stieltjes vector measure on `[a, b]` equals its finite-horizon Stieltjes vector measure on
`[a, t]`. -/
theorem vectorMeasureIcc_eq_of_eqOn_right {a b t : ℝ} (ht : t ∈ Icc a b) {G : ℝ → ℝ}
    (hG : BoundedVariationOn G (Icc a b))
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s)
    (hconst : ∀ s ∈ Icc t b, G s = G t) :
    hG.vectorMeasureIcc (ht.1.trans ht.2) =
      (hG.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1 := by
  let hab := ht.1.trans ht.2
  let hG_at := hG.mono (Icc_subset_Icc_right ht.2)
  have hG_at_rc : ∀ s ∈ Icc a t, ContinuousWithinAt G (Icc s t) s := fun s hs ↦
    (hG_rc s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)
  refine VectorMeasure.ext_of_restrict_Ioc hab (hG.vectorMeasureIcc_restrict hab)
    (vectorMeasureIcc_restrict_Ioc_self ht hG_at) fun x hx ↦ ?_
  rw [hG.vectorMeasureIcc_Ioc hab (hG_rc a (left_mem_Icc.mpr hab)) (hG_rc x hx)
    (left_mem_Icc.mpr hab) hx hx.1,
    vectorMeasureIcc_Ioc_trunc ht.1 hG_at hG_at_rc hx.1]
  rcases le_or_gt x t with hxt | htx
  · rw [min_eq_left hxt]
  · rw [min_eq_right htx.le, hconst x ⟨htx.le, hx.2⟩]

/-- If `G` is constant on `[t, b]`, the Stieltjes integral over `Ioc a b` equals the Stieltjes
integral over `Ioc a t`. -/
theorem setIntegral_Ioc_vectorMeasureIcc_eq_of_eqOn_right {a b t : ℝ} (ht : t ∈ Icc a b)
    (f : ℝ → ℝ) {G : ℝ → ℝ} (hG : BoundedVariationOn G (Icc a b))
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s)
    (hconst : ∀ s ∈ Icc t b, G s = G t) :
    ∫ᵛ s in Ioc a b, f s ∂• (hG.vectorMeasureIcc (ht.1.trans ht.2)) =
      ∫ᵛ s in Ioc a t, f s ∂• ((hG.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1) := by
  let hG_at := hG.mono (Icc_subset_Icc_right ht.2)
  change ∫ᵛ s, f s ∂• ((hG.vectorMeasureIcc (ht.1.trans ht.2)).restrict (Ioc a b)) =
    ∫ᵛ s, f s ∂• ((hG_at.vectorMeasureIcc ht.1).restrict (Ioc a t))
  rw [hG.vectorMeasureIcc_restrict (ht.1.trans ht.2), hG_at.vectorMeasureIcc_restrict ht.1,
    vectorMeasureIcc_eq_of_eqOn_right ht hG hG_rc hconst]

/-- **Stieltjes integration by parts for continuous BV integrands**: for `a ≤ b`, `f` continuous
and of bounded variation on `[a, b]`, and `G` right-continuous and of bounded variation on
`[a, b]`,
`∫ᵛ s in Ioc a b, f s ∂• dG = f a * (G b - G a) + ∫ᵛ s in Ioc a b, (G b - G s) ∂• df`. -/
theorem setIntegral_Ioc_stieltjes_ibp {a b : ℝ} (hab : a ≤ b) {f G : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hG : BoundedVariationOn G (Icc a b))
    (hG_rc : ∀ s ∈ Icc a b, ContinuousWithinAt G (Icc s b) s) :
    ∫ᵛ s in Ioc a b, f s ∂• (hG.vectorMeasureIcc hab) =
      f a * (G b - G a) + ∫ᵛ s in Ioc a b, (G b - G s) ∂• (hf.vectorMeasureIcc hab) := by
  -- Step 1: Constantly extend `f` and `G` off `[a, b]` to invoke global BV integration by parts.
  let fExt : ℝ → ℝ := Set.IccExtend hab (f ∘ Subtype.val)
  let GExt : ℝ → ℝ := Set.IccExtend hab (G ∘ Subtype.val)
  have hfExt : BoundedVariationOn fExt univ := (TauCeti.boundedVariationOn_IccExtend_iff hab).mpr hf
  have hGExt : BoundedVariationOn GExt univ := (TauCeti.boundedVariationOn_IccExtend_iff hab).mpr hG
  have hfExt_cont : Continuous fExt := hf_cont.domRestrict.comp continuous_projIcc
  have hGExt_rc : ∀ x, ContinuousWithinAt GExt (Ici x) x := fun x ↦
    TauCeti.continuousWithinAt_IccExtend_Ici hab fun hx ↦ hG_rc x (Ico_subset_Icc_self hx)
  have hibp := hfExt.setIntegral_Ioc_leftLim_smul_vectorMeasure_eq_sub hGExt hab
  -- Step 2: Collapse `leftLim`/`rightLim` of `fExt` and `GExt` back to `f` and `G` on `(a, b]`.
  have hL : ∫ᵛ x in Ioc a b, fExt.leftLim x ∂• hGExt.vectorMeasure =
      ∫ᵛ x in Ioc a b, f x ∂• (hG.vectorMeasureIcc hab) := by
    rw [hG.vectorMeasureIcc_restrict hab, hG.vectorMeasureIcc_def hab]
    refine VectorMeasure.setIntegral_congr_fun fun x hx ↦ ?_
    rw [hfExt_cont.continuousAt.continuousWithinAt.leftLim_eq]
    exact Set.IccExtend_of_mem hab (f ∘ Subtype.val) ⟨hx.1.le, hx.2⟩
  have hR : ∫ᵛ x in Ioc a b, GExt.rightLim x ∂<• hfExt.vectorMeasure =
      ∫ᵛ x in Ioc a b, G x ∂• (hf.vectorMeasureIcc hab) := by
    rw [hf.vectorMeasureIcc_restrict hab, hf.vectorMeasureIcc_def hab]
    have hflip : ∫ᵛ x in Ioc a b, GExt.rightLim x ∂<• hfExt.vectorMeasure =
        ∫ᵛ x in Ioc a b, GExt.rightLim x ∂• hfExt.vectorMeasure := by
      rw [lsmul_real_flip_eq]
    rw [hflip]
    refine VectorMeasure.setIntegral_congr_fun fun x hx ↦ ?_
    rw [(hGExt_rc x).rightLim_eq]
    exact Set.IccExtend_of_mem hab (G ∘ Subtype.val) ⟨hx.1.le, hx.2⟩
  have hf_rL (x : ℝ) : fExt.rightLim x = fExt x :=
    hfExt_cont.continuousAt.continuousWithinAt.rightLim_eq
  have hG_rL (x : ℝ) : GExt.rightLim x = GExt x := (hGExt_rc x).rightLim_eq
  rw [hL, hR, hf_rL, hf_rL, hG_rL, hG_rL, smul_eq_mul, smul_eq_mul] at hibp
  have hfa : fExt a = f a := Set.IccExtend_of_mem hab (f ∘ Subtype.val) (left_mem_Icc.mpr hab)
  have hfb : fExt b = f b := Set.IccExtend_of_mem hab (f ∘ Subtype.val) (right_mem_Icc.mpr hab)
  have hGa : GExt a = G a := Set.IccExtend_of_mem hab (G ∘ Subtype.val) (left_mem_Icc.mpr hab)
  have hGb : GExt b = G b := Set.IccExtend_of_mem hab (G ∘ Subtype.val) (right_mem_Icc.mpr hab)
  rw [hfa, hfb, hGa, hGb] at hibp
  -- Step 3: Rewrite `f b * G b - f a * G a - ∫ G df` as `f a * (G b - G a) + ∫ (G b - G) df`.
  have hG_int : (hf.vectorMeasureIcc hab).IntegrableOn G (Ioc a b) := by
    have hfin : IsFiniteMeasure ((hf.vectorMeasureIcc hab).restrict (Ioc a b)).variation := by
      rw [hf.vectorMeasureIcc_restrict hab]; infer_instance
    have hGExt_int : ((hf.vectorMeasureIcc hab).restrict (Ioc a b)).Integrable GExt :=
      hGExt.integrable
    refine hGExt_int.congr ?_
    rw [VectorMeasure.variation_restrict measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Set.IccExtend_of_mem hab (G ∘ Subtype.val) ⟨hx.1.le, hx.2⟩
  have hconst_int : (hf.vectorMeasureIcc hab).IntegrableOn (fun _ ↦ G b) (Ioc a b) :=
    integrable_const _
  have hsub_int : ∫ᵛ s in Ioc a b, (G b - G s) ∂• (hf.vectorMeasureIcc hab) =
      G b * (f b - f a) - ∫ᵛ s in Ioc a b, G s ∂• (hf.vectorMeasureIcc hab) := by
    rw [VectorMeasure.integral_fun_sub hconst_int hG_int,
      VectorMeasure.setIntegral_const, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      hf.vectorMeasureIcc_Ioc hab
        ((hf_cont a (left_mem_Icc.mpr hab)).mono (Icc_subset_Icc_left le_rfl))
        (Icc_self b ▸ continuousWithinAt_singleton)
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
  linarith

/-- Truncated Stieltjes integration by parts on `[0, T]` with cutoff `t ∈ [0, T]`. Connects the
truncated kernel `K(s) := if s ≤ t then G t - G s else 0` on `(0, T]` with the boundary-plus-IBP
formula on `(0, t]`. -/
theorem setIntegral_Ioc_stieltjes_ibp_truncated {T t : ℝ} (ht : t ∈ Icc 0 T) {f G : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc 0 T)) (hf_cont : ContinuousOn f (Icc 0 T))
    (hG : BoundedVariationOn G (Icc 0 T))
    (hG_rc : ∀ s ∈ Icc 0 T, ContinuousWithinAt G (Icc s T) s)
    (hK : BoundedVariationOn (fun s ↦ if s ≤ t then G t - G s else 0) (Icc 0 T)) :
    -∫ᵛ s in Ioc 0 T, f s ∂• (hK.vectorMeasureIcc (ht.1.trans ht.2)) =
      f 0 * (G t - G 0) +
        ∫ᵛ s in Ioc 0 t, (G t - G s) ∂• ((hf.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc
          ht.1) := by
  rw [neg_setIntegral_Ioc_ite_sub_of_le_eq ht f hG hG_rc hK]
  exact setIntegral_Ioc_stieltjes_ibp ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
    (hf_cont.mono (Icc_subset_Icc_right ht.2)) (hG.mono (Icc_subset_Icc_right ht.2))
    fun s hs ↦ (hG_rc s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)

/-- Full Riesz–Stieltjes integration by parts for `Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)` paired
against any continuous bounded-variation `f` on `[0, T]`. -/
theorem signedRieszMarkovEquiv_apply_ibp {T : ℝ} (hT : 0 ≤ T)
    (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ)) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc 0 T)) (hf_cont : ContinuousOn f (Icc 0 T)) :
    Λ ⟨fun x ↦ f x.val, hf_cont.domRestrict⟩ =
      f 0 * RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) T +
        ∫ᵛ s in Ioc 0 T, (RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) T -
          RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) s) ∂•
            (hf.vectorMeasureIcc hT) := by
  let μ := signedRieszMarkovEquiv Λ
  have hG : BoundedVariationOn (RadonSignedMeasure.cdfIcc T μ) (Icc 0 T) :=
    RadonSignedMeasure.boundedVariationOn_cdfIcc T μ (Icc 0 T)
  have hG_rc : ∀ s ∈ Icc 0 T, ContinuousWithinAt (RadonSignedMeasure.cdfIcc T μ) (Icc s T) s :=
    fun s _ ↦ (RadonSignedMeasure.continuousWithinAt_cdfIcc T μ s).mono Icc_subset_Ici_self
  rw [signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral hT Λ hG hf_cont,
    setIntegral_Ioc_stieltjes_ibp hT hf hf_cont hG hG_rc]
  ring

/-- Non-anticipative Riesz–Stieltjes integration by parts when `Λ` is localized on `[0, t]`. -/
theorem signedRieszMarkovEquiv_apply_ibp_of_support_Icc {T t : ℝ}
    (ht : t ∈ Icc 0 T) (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 T))
    (hf_cont : ContinuousOn f (Icc 0 T)) :
    Λ ⟨fun x ↦ f x.val, hf_cont.domRestrict⟩ =
      f 0 * RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) t +
        ∫ᵛ s in Ioc 0 t, (RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) t -
          RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) s) ∂•
            ((hf.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1) := by
  let hT := ht.1.trans ht.2
  let μ := signedRieszMarkovEquiv Λ
  have hGtT : RadonSignedMeasure.cdfIcc T μ T = RadonSignedMeasure.cdfIcc T μ t :=
    RadonSignedMeasure.cdfIcc_eq_of_support_Icc Λ hsupp ht.2
  rw [signedRieszMarkovEquiv_apply_ibp hT Λ hf hf_cont, hGtT]
  congr 1
  -- Step 1: Split `(0, T] = (0, t] ⊔ (t, T]`; localization forces the `(t, T]` piece to vanish.
  let g : ℝ → ℝ := fun s ↦ RadonSignedMeasure.cdfIcc T μ t - RadonSignedMeasure.cdfIcc T μ s
  have hsupp_zero : ∀ s ∈ Ioc t T, g s = 0 := fun s hs ↦ by
    dsimp [g]
    rw [RadonSignedMeasure.cdfIcc_eq_of_support_Icc Λ hsupp hs.1.le, sub_self]
  have hunion : Ioc 0 T = Ioc 0 t ∪ Ioc t T := (Ioc_union_Ioc_eq_Ioc ht.1 ht.2).symm
  have hdisj : Disjoint (Ioc 0 t) (Ioc t T) := by
    rw [disjoint_left]; intro s hs1 hs2; exact not_lt.mpr hs1.2 hs2.1
  have hg_int_0t : (hf.vectorMeasureIcc hT).IntegrableOn g (Ioc 0 t) := by
    have hfin : IsFiniteMeasure ((hf.vectorMeasureIcc hT).restrict (Ioc 0 t)).variation := by
      rw [VectorMeasure.variation_restrict measurableSet_Ioc]; infer_instance
    have hbv := (TauCeti.boundedVariationOn_IccExtend_iff hT).mpr
      (RadonSignedMeasure.boundedVariationOn_cdfIcc T μ (Icc 0 T))
    have hsub_int : ((hf.vectorMeasureIcc hT).restrict (Ioc 0 t)).Integrable
        (fun x ↦ RadonSignedMeasure.cdfIcc T μ t -
          Set.IccExtend hT (RadonSignedMeasure.cdfIcc T μ ∘ Subtype.val) x) :=
      (integrable_const _).sub hbv.integrable
    refine hsub_int.congr ?_
    rw [VectorMeasure.variation_restrict measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp [g]
    rw [Set.IccExtend_of_mem hT _ ⟨hx.1.le, hx.2.trans ht.2⟩]
    rfl
  have hg_int_tT : (hf.vectorMeasureIcc hT).IntegrableOn g (Ioc t T) := by
    have _hfin : IsFiniteMeasure ((hf.vectorMeasureIcc hT).restrict (Ioc t T)).variation := by
      rw [VectorMeasure.variation_restrict measurableSet_Ioc]; infer_instance
    refine (integrable_zero ℝ ℝ _).congr ?_
    rw [VectorMeasure.variation_restrict measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hsupp_zero x hx).symm
  rw [hunion, VectorMeasure.setIntegral_union hdisj measurableSet_Ioc measurableSet_Ioc
    hg_int_0t hg_int_tT,
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero hsupp_zero, add_zero]
  -- Step 2: Restrict `hf.vectorMeasureIcc hT` from `[0, T]` down to `[0, t]`.
  change ∫ᵛ s, g s ∂• ((hf.vectorMeasureIcc hT).restrict (Ioc 0 t)) =
    ∫ᵛ s, g s ∂• (((hf.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1).restrict (Ioc 0 t))
  rw [(hf.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc_restrict ht.1,
    hf.vectorMeasureIcc_restrict_Ioc hT
      (fun s hs ↦ (hf_cont.continuousWithinAt hs).mono (Icc_subset_Icc_left hs.1))
      (left_mem_Icc.mpr hT) ht ht.1]

/-- Non-anticipative Riesz–Stieltjes integration by parts when `Λ` is localized on `[0, t]` and
vanishes on constants (`Λ 1 = 0`). -/
theorem signedRieszMarkovEquiv_apply_ibp_of_support_Icc_of_apply_one {T t : ℝ}
    (ht : t ∈ Icc 0 T) (Λ : StrongDual ℝ C(Icc (0 : ℝ) T, ℝ))
    (hsupp : ∀ φ : C(Icc (0 : ℝ) T, ℝ),
      (∀ x : Icc (0 : ℝ) T, x.val ≤ t → φ x = 0) → Λ φ = 0)
    (h1 : Λ 1 = 0) {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 T))
    (hf_cont : ContinuousOn f (Icc 0 T)) :
    Λ ⟨fun x ↦ f x.val, hf_cont.domRestrict⟩ =
      -∫ᵛ s in Ioc 0 t, RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) s ∂•
        ((hf.mono (Icc_subset_Icc_right ht.2)).vectorMeasureIcc ht.1) := by
  have hGt : RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv Λ) t = 0 :=
    RadonSignedMeasure.cdfIcc_eq_zero_of_support_Icc_of_apply_one Λ hsupp h1 le_rfl
  rw [signedRieszMarkovEquiv_apply_ibp_of_support_Icc ht Λ hsupp hf hf_cont, hGt, mul_zero,
    zero_add]
  simp_rw [zero_sub, VectorMeasure.integral_fun_neg]

/-! ### 4. Concrete positive and sharpness witnesses on `[0, 1]` -/

section Witnesses

/-- Positive witness: `cdfIcc` of the Dirac mass at `1/2` on `[0, 1]` evaluates explicitly at
`0`, `1/2`, and `1`. -/
theorem cdfIcc_dirac_half_witness :
    let p : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    RadonSignedMeasure.cdfIcc 1 (RadonSignedMeasure.dirac p) 0 = 0 ∧
      RadonSignedMeasure.cdfIcc 1 (RadonSignedMeasure.dirac p) (1 / 2) = 1 ∧
      RadonSignedMeasure.cdfIcc 1 (RadonSignedMeasure.dirac p) 1 = 1 := by
  intro p
  simp only [RadonSignedMeasure.cdfIcc_dirac]
  norm_num

/-- Positive witness: explicit verification of the Riesz–Stieltjes integral and integration by parts
for the Dirac mass at `1/2` on `[0, 1]` paired with `f(s) = s`. -/
theorem stieltjes_ibp_dirac_half_witness :
    let p : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let μ := RadonSignedMeasure.dirac p
    let G := RadonSignedMeasure.cdfIcc 1 μ
    let hG := RadonSignedMeasure.boundedVariationOn_cdfIcc 1 μ (Icc 0 1)
    let hf : BoundedVariationOn id (Icc (0 : ℝ) 1) := BoundedVariationOn.id_Icc 0 1
    μ.toContinuousMapDual ⟨fun x ↦ x.val, continuous_subtypeVal⟩ = 1 / 2 ∧
      (∫ᵛ s in Ioc (0 : ℝ) 1, id s ∂• (hG.vectorMeasureIcc zero_le_one)) = 1 / 2 ∧
      ((0 : ℝ) * (G 1 - G 0) +
        ∫ᵛ s in Ioc (0 : ℝ) 1, (G 1 - G s) ∂• (hf.vectorMeasureIcc zero_le_one)) = 1 / 2 := by
  intro p μ G hG hf
  have hdual : μ.toContinuousMapDual ⟨fun x ↦ x.val, continuous_subtypeVal⟩ = 1 / 2 := by
    rw [RadonSignedMeasure.toContinuousMapDual_dirac]; rfl
  have hid_cont : ContinuousOn id (Icc (0 : ℝ) 1) := continuousOn_id
  have h1 := RadonSignedMeasure.toContinuousMapDual_eq_cdfIcc_zero_add_setIntegral
    zero_le_one μ hG hid_cont
  have hG0 : G 0 = 0 := by simp [G, μ, p]
  have hstieltjes : ∫ᵛ s in Ioc (0 : ℝ) 1, id s ∂• (hG.vectorMeasureIcc zero_le_one) = 1 / 2 := by
    have h1' : μ.toContinuousMapDual ⟨fun x ↦ x.val, continuous_subtypeVal⟩ =
        0 * G 0 + ∫ᵛ s in Ioc (0 : ℝ) 1, id s ∂• (hG.vectorMeasureIcc zero_le_one) := h1
    rw [hdual, hG0, mul_zero, zero_add] at h1'
    exact h1'.symm
  have hibp := setIntegral_Ioc_stieltjes_ibp zero_le_one hf hid_cont hG
    fun _ _ ↦ RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ _
  rw [hstieltjes] at hibp
  exact ⟨hdual, hstieltjes, hibp.symm⟩

/-- Positive witness: Lebesgue measure on `[0, 1]` has `cdfIcc s = s` on `[0, 1]`, Stieltjes
vector measure `(volume.restrict (Ioc 0 1)).toSignedMeasure`, and explicit IBP value `1 / 2`
against `f(s) = s`. -/
theorem stieltjes_ibp_lebesgue_unitInterval_witness :
    let ρ : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    have : IsFiniteMeasure ρ := ⟨by
      rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtypeVal measurableSet_Icc),
        image_univ, Subtype.range_coe, Real.volume_Icc]
      simp⟩
    let μ := RadonSignedMeasure.ofMeasure ρ
    let G := RadonSignedMeasure.cdfIcc 1 μ
    let hG := RadonSignedMeasure.boundedVariationOn_cdfIcc 1 μ (Icc 0 1)
    let hf : BoundedVariationOn id (Icc (0 : ℝ) 1) := BoundedVariationOn.id_Icc 0 1
    (∀ s ∈ Icc (0 : ℝ) 1, G s = s) ∧
      hG.vectorMeasureIcc zero_le_one = (volume.restrict (Ioc (0 : ℝ) 1)).toSignedMeasure ∧
      (∫ᵛ s in Ioc (0 : ℝ) 1, id s ∂• (hG.vectorMeasureIcc zero_le_one)) = 1 / 2 ∧
      ((0 : ℝ) * (G 1 - G 0) +
        ∫ᵛ s in Ioc (0 : ℝ) 1, (G 1 - G s) ∂• (hf.vectorMeasureIcc zero_le_one)) = 1 / 2 := by
  intro ρ _hfin μ G hG hf
  have hemb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hG_eq : ∀ s ∈ Icc (0 : ℝ) 1, G s = s := fun s hs ↦ by
    dsimp [G, μ]
    rw [RadonSignedMeasure.cdfIcc_ofMeasure, measureReal_def,
      MeasurableEmbedding.comap_apply hemb]
    have him : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' {x : Icc (0 : ℝ) 1 | x.val ≤ s} =
        Icc (0 : ℝ) s := by
      ext y; simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Icc]
      constructor
      · rintro ⟨x, hx, hxs, rfl⟩; exact ⟨hx.1, hxs⟩
      · intro hy; exact ⟨y, ⟨hy.1, hy.2.trans hs.2⟩, hy.2, rfl⟩
    rw [him, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs.1]
  have hvm :
      hG.vectorMeasureIcc zero_le_one = (volume.restrict (Ioc (0 : ℝ) 1)).toSignedMeasure := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have hres : (volume.restrict (Ioc (0 : ℝ) 1)).toSignedMeasure.restrict (Ioc 0 1) =
        (volume.restrict (Ioc (0 : ℝ) 1)).toSignedMeasure := by
      ext s hs
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
        Measure.toSignedMeasure_apply_measurable (hs.inter measurableSet_Ioc),
        Measure.toSignedMeasure_apply_measurable hs,
        measureReal_restrict_apply hs, measureReal_restrict_apply (hs.inter measurableSet_Ioc),
        inter_assoc, inter_self]
    refine VectorMeasure.ext_of_restrict_Ioc zero_le_one
      (hG.vectorMeasureIcc_restrict zero_le_one) hres fun x hx ↦ ?_
    rw [hG.vectorMeasureIcc_Ioc zero_le_one (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ 0)
      (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ x) (left_mem_Icc.mpr zero_le_one) hx
      hx.1]
    change G x - G 0 = (volume.restrict (Ioc (0 : ℝ) 1)).toSignedMeasure (Ioc 0 x)
    rw [hG_eq x hx, hG_eq 0 (by norm_num), sub_zero,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.1]
  have hstieltjes : ∫ᵛ s in Ioc (0 : ℝ) 1, id s ∂• (hG.vectorMeasureIcc zero_le_one) = 1 / 2 := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    rw [hvm, lsmul_real_flip_eq.symm, VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_self,
      ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ x in (0 : ℝ)..1, x = 1 / 2
    rw [integral_id]
    norm_num
  have hibp := setIntegral_Ioc_stieltjes_ibp zero_le_one hf continuousOn_id hG
    fun _ _ ↦ RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ _
  rw [hstieltjes] at hibp
  exact ⟨hG_eq, hvm, hstieltjes, hibp.symm⟩

/-- Sharpness witness: the Dirac mass at `0` on `[0, 1]` has constant `cdfIcc = 1` on `[0, 1]`
and zero finite-horizon Stieltjes measure `vectorMeasureIcc = 0`, so the initial-atom term
`f 0 * cdfIcc 1 μ 0` carries the entire dual pairing `1`. -/
theorem toContinuousMapDual_dirac_zero_sharpness_witness :
    let p0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let μ := RadonSignedMeasure.dirac p0
    let G := RadonSignedMeasure.cdfIcc 1 μ
    let hG := RadonSignedMeasure.boundedVariationOn_cdfIcc 1 μ (Icc 0 1)
    hG.vectorMeasureIcc zero_le_one = 0 ∧
      (∫ᵛ _ in Ioc (0 : ℝ) 1, (1 : ℝ) ∂• (hG.vectorMeasureIcc zero_le_one)) = 0 ∧
      μ.toContinuousMapDual (1 : C(Icc (0 : ℝ) 1, ℝ)) = 1 ∧
      (1 : ℝ) * G 0 = 1 := by
  intro p0 μ G hG
  have hvm : hG.vectorMeasureIcc zero_le_one = 0 := by
    refine VectorMeasure.ext_of_restrict_Ioc zero_le_one
      (hG.vectorMeasureIcc_restrict zero_le_one) VectorMeasure.restrict_zero fun x hx ↦ ?_
    rw [hG.vectorMeasureIcc_Ioc zero_le_one (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ 0)
      (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ x) (left_mem_Icc.mpr zero_le_one) hx
      hx.1]
    change G x - G 0 = 0
    simp [G, μ, p0, hx.1]
  refine ⟨hvm, by simp [hvm], ?_, by simp [G, μ, p0]⟩
  rw [RadonSignedMeasure.toContinuousMapDual_dirac]; rfl

/-- Sharpness witness for continuity of `f` in `setIntegral_Ioc_stieltjes_ibp`: for the shared
right-continuous indicator `f(s) = G(s) = 1_{[1/2, 1]}(s)`, both jump at `1/2`, causing
`∫_{(0,1]} f dG = 1` while `f 0 * (G 1 - G 0) + ∫_{(0,1]} (G 1 - G s) df(s) = 0`. -/
theorem stieltjes_ibp_discontinuous_sharpness_witness :
    let p : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let μ := RadonSignedMeasure.dirac p
    let G := RadonSignedMeasure.cdfIcc 1 μ
    let hG := RadonSignedMeasure.boundedVariationOn_cdfIcc 1 μ (Icc 0 1)
    (∫ᵛ s in Ioc (0 : ℝ) 1, G s ∂• (hG.vectorMeasureIcc zero_le_one)) ≠
      G 0 * (G 1 - G 0) +
        ∫ᵛ s in Ioc (0 : ℝ) 1, (G 1 - G s) ∂• (hG.vectorMeasureIcc zero_le_one) := by
  intro p μ G hG
  have hvm : hG.vectorMeasureIcc zero_le_one = VectorMeasure.dirac (1 / 2 : ℝ) (1 : ℝ) := by
    have hres : (VectorMeasure.dirac (1 / 2 : ℝ) (1 : ℝ)).restrict (Ioc 0 1) =
        VectorMeasure.dirac (1 / 2 : ℝ) (1 : ℝ) := by
      rw [VectorMeasure.restrict_dirac_of_mem measurableSet_Ioc (by norm_num)]
    refine VectorMeasure.ext_of_restrict_Ioc zero_le_one
      (hG.vectorMeasureIcc_restrict zero_le_one) hres fun x hx ↦ ?_
    rw [hG.vectorMeasureIcc_Ioc zero_le_one (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ 0)
      (RadonSignedMeasure.continuousWithinAt_cdfIcc_Icc μ x) (left_mem_Icc.mpr zero_le_one) hx
      hx.1]
    by_cases hhalf : (1 / 2 : ℝ) ≤ x
    · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Ioc ⟨by norm_num, hhalf⟩]
      change G x - G 0 = 1
      simp only [G, μ, RadonSignedMeasure.cdfIcc_dirac, p]
      split_ifs <;> norm_num at *
    · have hnot : (1 / 2 : ℝ) ∉ Ioc 0 x := fun h ↦ hhalf h.2
      rw [VectorMeasure.dirac_apply_of_notMem hnot]
      change G x - G 0 = 0
      simp only [G, μ, RadonSignedMeasure.cdfIcc_dirac, p]
      split_ifs <;> norm_num at *
  rw [hvm]
  have hmem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hlhs : ∫ᵛ s in Ioc (0 : ℝ) 1, G s ∂• VectorMeasure.dirac (1 / 2 : ℝ) (1 : ℝ) = 1 := by
    rw [VectorMeasure.setIntegral_dirac measurableSet_Ioc, ite_eq_left hmem]
    simp only [G, μ, RadonSignedMeasure.cdfIcc_dirac, p]
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one, ite_eq_left (by norm_num)]
  have hrhs : G 0 * (G 1 - G 0) +
      ∫ᵛ s in Ioc (0 : ℝ) 1, (G 1 - G s) ∂• VectorMeasure.dirac (1 / 2 : ℝ) (1 : ℝ) = 0 := by
    rw [VectorMeasure.setIntegral_dirac measurableSet_Ioc, ite_eq_left hmem]
    simp only [G, μ, RadonSignedMeasure.cdfIcc_dirac, p]
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one, ite_eq_right (by norm_num),
      ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
    ring
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end StieltjesIBP

end MeasureTheory
