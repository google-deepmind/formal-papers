module

public import PaperLib.Probability.Possibility.Independence
public import PaperLib.Probability.Possibility.Trapezoidal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reciprocal Expectations and Positive Product Realizations of Trapezoidal Variables

This module derives closed-form formulas, harmonic bounds, strict positivity, and parameter
monotonicity for the reciprocal $m_\lambda$-expected value $E_\lambda(1 / D)$ of positive
trapezoidal fuzzy variables $D = (r_1, r_2, r_3, r_4)$ ($0 < r_1 \le r_2 \le r_3 \le r_4$),
including degenerate triangular, interval, and crisp cases via the reciprocal logarithmic mean
`invLogMean`. It also constructs canonical positive product realizations
(`trapezoidalProductMeasure`, `clampedTrapezoidalFamily`) providing pointwise strictly positive,
mutually possibilistically independent trapezoidal fuzzy variables on `(ι → ℝ)`.

## Main declarations

- `ProbabilityTheory.invLogMean`, `ProbabilityTheory.invLogMean_bounds`,
  `ProbabilityTheory.invLogMean_strict_bounds`: reciprocal logarithmic mean and sharp harmonic
  sandwich inequalities.
- `ProbabilityTheory.isParametricIntegrable_inv_trapezoidal`,
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_general`,
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal`,
  `ProbabilityTheory.credibilityExpectation_inv_trapezoidal`,
  `ProbabilityTheory.parametricExpectation_inv_triangular`: reciprocal integrability and closed-form
  $m_\lambda$-expectation formulas.
- `ProbabilityTheory.inv_le_parametricExpectation_inv_trapezoidal`,
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_pos`,
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_mono_param`,
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_strictMono_param`: sharp lower bound,
  strict positivity for all $\lambda \in [0, 1]$, and monotonicity / strict monotonicity in
  $\lambda$.
- `ProbabilityTheory.isPossibilityDistribution_max_of_pos_trapezoidal`,
  `ProbabilityTheory.trapezoidalProductMeasure`, `ProbabilityTheory.clampedTrapezoidalFamily`,
  `ProbabilityTheory.isPossibilityDistribution_clampedTrapezoidalFamily`,
  `ProbabilityTheory.isPossibilisticIndepFamily_clampedTrapezoidalFamily`: positive product
  realization of independent trapezoidal fuzzy variables.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace ProbabilityTheory

section TrapezoidalReciprocalExpectation

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

/-- Reciprocal logarithmic mean `invLogMean a b`: equals `1 / a` when `a = b`, and
`Real.log (b / a) / (b - a)` when `a ≠ b`. -/
@[expose]
noncomputable def invLogMean (a b : ℝ) : ℝ :=
  if a = b then 1 / a else Real.log (b / a) / (b - a)

/-- Definitional unfolding of `invLogMean`. -/
lemma invLogMean_def (a b : ℝ) :
    invLogMean a b = if a = b then 1 / a else Real.log (b / a) / (b - a) := rfl

/-- Diagonal evaluation of `invLogMean`. -/
@[simp, grind =]
lemma invLogMean_self (a : ℝ) : invLogMean a a = 1 / a := by simp [invLogMean]

/-- Off-diagonal evaluation of `invLogMean`. -/
lemma invLogMean_of_ne {a b : ℝ} (h : a ≠ b) :
    invLogMean a b = Real.log (b / a) / (b - a) := by simp [invLogMean, h]

/-- Strict-order evaluation of `invLogMean`. -/
lemma invLogMean_of_lt {a b : ℝ} (h : a < b) :
    invLogMean a b = Real.log (b / a) / (b - a) := invLogMean_of_ne h.ne

/-- Sharp harmonic-sandwich bounds on `invLogMean a b` for `0 < a ≤ b`:
`1 / b ≤ invLogMean a b ≤ 1 / a`. -/
theorem invLogMean_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ invLogMean a b ∧ invLogMean a b ≤ 1 / a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [invLogMean_of_lt hlt]
    have hb : 0 < b := ha.trans hlt
    have hdiff : 0 < b - a := sub_pos.mpr hlt
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hdiff]
      have h1 : 1 - a / b ≤ Real.log (b / a) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
        rwa [inv_div] at hlog
      have h2 : (1 / b) * (b - a) = 1 - a / b := by field_simp [hb.ne']
      linarith
    · rw [div_le_iff₀ hdiff]
      have h1 : Real.log (b / a) ≤ b / a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hb ha)
      have h2 : (1 / a) * (b - a) = b / a - 1 := by field_simp [ha.ne']
      linarith

/-- Strict harmonic-sandwich bounds on `invLogMean a b` when `0 < a < b`:
`1 / b < invLogMean a b < 1 / a`. -/
theorem invLogMean_strict_bounds {a b : ℝ} (ha : 0 < a) (hlt : a < b) :
    1 / b < invLogMean a b ∧ invLogMean a b < 1 / a := by
  rw [invLogMean_of_lt hlt]
  have hb : 0 < b := ha.trans hlt
  have hdiff : 0 < b - a := sub_pos.mpr hlt
  have hba_ne : b / a ≠ 1 := ne_of_gt ((one_lt_div ha).mpr hlt)
  have hab_ne : a / b ≠ 1 := ne_of_lt ((div_lt_one hb).mpr hlt)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hdiff]
    have h1 : 1 - a / b < Real.log (b / a) := by
      have hlog := Real.log_lt_sub_one_of_pos (div_pos ha hb) hab_ne
      rw [Real.log_div ha.ne' hb.ne'] at hlog
      have hlog2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
      linarith
    have h2 : (1 / b) * (b - a) = 1 - a / b := by field_simp [hb.ne']
    linarith
  · rw [div_lt_iff₀ hdiff]
    have h1 : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hb ha) hba_ne
    have h2 : (1 / a) * (b - a) = b / a - 1 := by field_simp [ha.ne']
    linarith

private lemma inv_preimage_Ici_of_pos {D : Ω → ℝ} {r : ℝ} (hr : 0 < r) :
    {ω : Ω | r ≤ 1 / D ω} = D ⁻¹' Set.Ioc 0 (1 / r) := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc]
  refine ⟨fun h ↦ ?_, fun ⟨hd0, hdle⟩ ↦ (le_one_div hr hd0).mpr hdle⟩
  have hd0 : 0 < D ω := by
    by_contra hle
    have hinv : 1 / D ω ≤ 0 := one_div_nonpos.mpr (not_lt.mp hle)
    linarith
  exact ⟨hd0, (le_one_div hr hd0).mp h⟩

private lemma pos_inv_lt_eq_zero {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    Pos {ω | 1 / D ω < 1 / r₄} = 0 := by
  have hr₄ : 0 < r₄ := hr₁.trans_le ((hr₁₂.trans hr₂₃).trans hr₃₄)
  have hsub : {ω : Ω | 1 / D ω < 1 / r₄} ⊆ D ⁻¹' (Set.Iio r₁ ∪ Set.Ioi r₄) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    by_cases hd0 : D ω ≤ 0
    · exact Or.inl (hd0.trans_lt hr₁)
    · push Not at hd0
      exact Or.inr ((one_div_lt_one_div hd0 hr₄).mp hω)
  apply le_antisymm _ (Pos.apply_nonneg _)
  calc Pos {ω | 1 / D ω < 1 / r₄}
      ≤ Pos (D ⁻¹' (Set.Iio r₁ ∪ Set.Ioi r₄)) := Pos.mono hsub
    _ = 0 := by
        rw [hdist.apply]
        refine sSup_trapezoidal_eq_zero_of_forall fun y hy ↦ ?_
        rcases hy with hy1 | hy4
        · exact FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ hy1
        · exact FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄ hy4

private lemma pos_inv_gt_eq_zero {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    Pos {ω | 1 / r₁ < 1 / D ω} = 0 := by
  have hsub : {ω : Ω | 1 / r₁ < 1 / D ω} ⊆ D ⁻¹' Set.Iio r₁ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Set.mem_Iio]
    have hd0 : 0 < D ω := by
      by_contra hle
      linarith [one_div_nonpos.mpr (not_lt.mp hle), one_div_pos.mpr hr₁]
    exact (one_div_lt_one_div hr₁ hd0).mp hω
  apply le_antisymm _ (Pos.apply_nonneg _)
  calc Pos {ω | 1 / r₁ < 1 / D ω}
      ≤ Pos (D ⁻¹' Set.Iio r₁) := Pos.mono hsub
    _ = 0 := pos_lt_trapezoidal_eq_zero Pos hr₁₂ hr₂₃ le_rfl hdist

/-- Every positive trapezoidal fuzzy variable `D = (r₁, r₂, r₃, r₄)` (`0 < r₁ ≤ r₂ ≤ r₃ ≤ r₄`) has
an $m_\lambda$-integrable reciprocal `1 / D` for all `lam ∈ [0, 1]`. -/
theorem isParametricIntegrable_inv_trapezoidal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    IsParametricIntegrable Pos lam (fun ω ↦ 1 / D ω) :=
  isParametricIntegrable_of_pos_bounded Pos h0 h1
    (pos_inv_lt_eq_zero Pos hr₁ hr₁₂ hr₂₃ hr₃₄ hdist)
    (pos_inv_gt_eq_zero Pos hr₁ hr₁₂ hr₂₃ hdist)

private lemma sSup_trapezoidal_Ioc_zero_eq_Iic {r₁ r₂ r₃ r₄ u : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hu : 0 < u) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioc 0 u) =
      sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic u) := by
  apply le_antisymm
  · exact csSup_le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _)
      (Set.Nonempty.image _ ⟨u, ⟨hu, le_rfl⟩⟩) (Set.image_mono fun _ hy ↦ hy.2)
  · refine csSup_le (Set.Nonempty.image _ ⟨u, le_rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy0 : 0 < y
    · exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨y, ⟨hy0, hy⟩, rfl⟩
    · rw [FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ ((not_lt.mp hy0).trans_lt hr₁)]
      exact ((FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).nonneg
        (Set.mem_univ u)).trans
        (le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨u, ⟨hu, le_rfl⟩, rfl⟩)

private lemma sSup_trapezoidal_compl_Ioc_zero_eq_Ioi {r₁ r₂ r₃ r₄ u : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' (Set.Ioc 0 u)ᶜ) =
      sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi u) := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨0, fun h ↦ h.1.ne rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyu : u < y
    · exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨y, hyu, rfl⟩
    · have hy0 : y ≤ 0 := by
        by_contra hpos; exact hy ⟨not_le.mp hpos, not_lt.mp hyu⟩
      rw [FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ (hy0.trans_lt hr₁)]
      exact ((FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).nonneg
        (Set.mem_univ (u + 1))).trans
        (le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨u + 1, lt_add_one u, rfl⟩)
  · exact csSup_le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _)
      (Set.Nonempty.image _ ⟨u + 1, lt_add_one u⟩)
      (Set.image_mono fun _ hy hcon ↦ hy.not_ge hcon.2)

/-- General reciprocal $m_\lambda$-expectation formula for **any** positive trapezoidal fuzzy
variable `D = (r₁, r₂, r₃, r₄)` (`0 < r₁ ≤ r₂ ≤ r₃ ≤ r₄`, including degenerate `r₁ = r₂`, `r₂ = r₃`,
or `r₃ = r₄` cases) and `lam ∈ [0, 1]`:
`E_λ(1 / D) = λ * invLogMean r₁ r₂ + (1 - λ) * invLogMean r₃ r₄`. -/
theorem parametricExpectation_inv_trapezoidal_general {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      lam * invLogMean r₁ r₂ + (1 - lam) * invLogMean r₃ r₄ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans_le hr₂₃
  have hr₄ : 0 < r₄ := hr₃.trans_le hr₃₄
  rw [parametricExpectation_eq_add_integral Pos h0 h1
    (pos_inv_lt_eq_zero Pos hr₁ hr₁₂ hr₂₃ hr₃₄ hdist)
    (pos_inv_gt_eq_zero Pos hr₁ hr₁₂ hr₂₃ hdist)]
  let f : ℝ → ℝ := fun r ↦ Pos.parametricMeasure lam {ω | r ≤ 1 / D ω}
  have hf_meas : Measurable f :=
    (Antitone.measurable fun (_ _ : ℝ) hr ↦
      Pos.parametricMeasure_mono_set h0 h1 fun _ hω ↦ hr.trans hω)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := 1) (measure_Ioc_lt_top (μ := volume)).ne
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Pos.parametricMeasure_nonneg h0 {ω | r ≤ 1 / D ω}],
          Pos.parametricMeasure_le_one h1 {ω | r ≤ 1 / D ω}⟩)
  have hmem1 : ∀ {S : Set ℝ}, (Set.Icc r₂ r₃ ∩ S).Nonempty →
      sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' S) = 1 := by
    rintro S ⟨y, hyIcc, hyS⟩
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨y, hyS, rfl⟩⟩ ?_
      rintro _ ⟨z, -, rfl⟩
      exact (FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ Set.univ).le_one
        (Set.mem_univ z)
    · rw [← FuzzySet.generalTrapezoidalMembership_of_mem_Icc (r₁ := r₁) (r₄ := r₄) hyIcc]
      exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ S) ⟨y, hyS, rfl⟩
  have hA : ∫ r in (1 / r₄)..(1 / r₃), f r =
      (1 - lam) * invLogMean r₃ r₄ + lam / r₃ - 1 / r₄ := by
    rcases eq_or_lt_of_le hr₃₄ with rfl | hr₃₄'
    · simp; ring
    · have hlt_inv : 1 / r₄ < 1 / r₃ := one_div_lt_one_div_of_lt hr₃ hr₃₄'
      have hcon : ∫ r in (1 / r₄)..(1 / r₃), f r =
          ∫ r in (1 / r₄)..(1 / r₃),
            (((1 - lam) / (r₄ - r₃)) * (1 / r) + (lam * r₄ - r₃) / (r₄ - r₃)) := by
        rw [intervalIntegral.integral_of_le hlt_inv.le, intervalIntegral.integral_of_le hlt_inv.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr_pos : 0 < r := (one_div_pos.mpr hr₄).trans hr.1
        change Pos.parametricMeasure lam {ω | r ≤ 1 / D ω} = _
        rw [inv_preimage_Ici_of_pos hr_pos, hdist.parametricMeasure_apply,
          sSup_trapezoidal_Ioc_zero_eq_Iic hr₁ hr₁₂ hr₂₃ (one_div_pos.mpr hr_pos),
          sSup_trapezoidal_compl_Ioc_zero_eq_Ioi hr₁ hr₁₂ hr₂₃]
        have hu_mem : 1 / r ∈ Set.Icc r₃ r₄ :=
          ⟨((lt_one_div hr_pos hr₃).mp hr.2).le,
           ((one_div_lt hr₄ hr_pos).mp hr.1).le⟩
        have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic (1 / r)) = 1 :=
          hmem1 ⟨r₃, ⟨hr₂₃, le_rfl⟩, hu_mem.1⟩
        have hPc := sSup_trapezoidal_Ioi_of_mem_Icc_right (r₁ := r₁) hr₂₃ hr₃₄' hu_mem
        rw [hP, hPc]
        have hne : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄'.ne'
        field_simp [hne]; ring
      have hinv_int : IntervalIntegrable (fun r : ℝ ↦ 1 / r) volume (1 / r₄) (1 / r₃) := by
        refine (continuousOn_const.div continuousOn_id fun x hx ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le hlt_inv.le] at hx
        exact ((one_div_pos.mpr hr₄).trans_le hx.1).ne'
      rw [hcon, intervalIntegral.integral_add (hinv_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        integral_one_div_of_pos (one_div_pos.mpr hr₄) (one_div_pos.mpr hr₃),
        intervalIntegral.integral_const, smul_eq_mul, invLogMean_of_lt hr₃₄']
      have hdiv : (1 / r₃) / (1 / r₄) = r₄ / r₃ := by field_simp [hr₃.ne', hr₄.ne']
      rw [hdiv]
      have hne : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄'.ne'
      field_simp [hne, hr₃.ne', hr₄.ne']; ring
  have hB : ∫ r in (1 / r₃)..(1 / r₂), f r = lam / r₂ - lam / r₃ := by
    rcases eq_or_lt_of_le hr₂₃ with rfl | hr₂₃'
    · simp
    · have hlt_inv : 1 / r₃ < 1 / r₂ := one_div_lt_one_div_of_lt hr₂ hr₂₃'
      have hcon : ∫ r in (1 / r₃)..(1 / r₂), f r = ∫ _ in (1 / r₃)..(1 / r₂), lam := by
        rw [intervalIntegral.integral_of_le hlt_inv.le, intervalIntegral.integral_of_le hlt_inv.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr_pos : 0 < r := (one_div_pos.mpr hr₃).trans hr.1
        change Pos.parametricMeasure lam {ω | r ≤ 1 / D ω} = lam
        rw [inv_preimage_Ici_of_pos hr_pos, hdist.parametricMeasure_apply,
          sSup_trapezoidal_Ioc_zero_eq_Iic hr₁ hr₁₂ hr₂₃ (one_div_pos.mpr hr_pos),
          sSup_trapezoidal_compl_Ioc_zero_eq_Ioi hr₁ hr₁₂ hr₂₃]
        have hu_gt2 : r₂ < 1 / r := (lt_one_div hr_pos hr₂).mp hr.2
        have hu_lt3 : 1 / r < r₃ := (one_div_lt hr₃ hr_pos).mp hr.1
        have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic (1 / r)) = 1 :=
          hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hu_gt2.le⟩
        have hPc :
            sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi (1 / r)) = 1 :=
          hmem1 ⟨r₃, ⟨hr₂₃, le_rfl⟩, hu_lt3⟩
        rw [hP, hPc]; ring
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hC : ∫ r in (1 / r₂)..(1 / r₁), f r = lam * invLogMean r₁ r₂ - lam / r₂ := by
    rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁₂'
    · simp; ring
    · have hlt_inv : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁ hr₁₂'
      have hcon : ∫ r in (1 / r₂)..(1 / r₁), f r =
          ∫ r in (1 / r₂)..(1 / r₁),
            ((lam / (r₂ - r₁)) * (1 / r) - (lam * r₁) / (r₂ - r₁)) := by
        rw [intervalIntegral.integral_of_le hlt_inv.le, intervalIntegral.integral_of_le hlt_inv.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr_pos : 0 < r := (one_div_pos.mpr hr₂).trans hr.1
        change Pos.parametricMeasure lam {ω | r ≤ 1 / D ω} = _
        rw [inv_preimage_Ici_of_pos hr_pos, hdist.parametricMeasure_apply,
          sSup_trapezoidal_Ioc_zero_eq_Iic hr₁ hr₁₂ hr₂₃ (one_div_pos.mpr hr_pos),
          sSup_trapezoidal_compl_Ioc_zero_eq_Ioi hr₁ hr₁₂ hr₂₃]
        have hu_gt1 : r₁ < 1 / r := (lt_one_div hr_pos hr₁).mp hr.2
        have hu_lt2 : 1 / r < r₂ := (one_div_lt hr₂ hr_pos).mp hr.1
        have hP := sSup_trapezoidal_Iic_of_mem_Icc_left (r₄ := r₄) hr₁₂' hr₂₃ ⟨hu_gt1.le, hu_lt2.le⟩
        have hPc :
            sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi (1 / r)) = 1 :=
          hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hu_lt2⟩
        rw [hP, hPc]
        have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂'.ne'
        field_simp [hne]; ring
      have hinv_int : IntervalIntegrable (fun r : ℝ ↦ 1 / r) volume (1 / r₂) (1 / r₁) := by
        refine (continuousOn_const.div continuousOn_id fun x hx ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le hlt_inv.le] at hx
        exact ((one_div_pos.mpr hr₂).trans_le hx.1).ne'
      rw [hcon, intervalIntegral.integral_sub (hinv_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        integral_one_div_of_pos (one_div_pos.mpr hr₂) (one_div_pos.mpr hr₁),
        intervalIntegral.integral_const, smul_eq_mul, invLogMean_of_lt hr₁₂']
      have hdiv : (1 / r₁) / (1 / r₂) = r₂ / r₁ := by field_simp [hr₁.ne', hr₂.ne']
      rw [hdiv]
      have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂'.ne'
      field_simp [hne, hr₁.ne', hr₂.ne']
  have hsplit : ∫ r in (1 / r₄)..(1 / r₁), f r =
      (∫ r in (1 / r₄)..(1 / r₃), f r) + (∫ r in (1 / r₃)..(1 / r₂), f r) +
        ∫ r in (1 / r₂)..(1 / r₁), f r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int (1 / r₄) (1 / r₂))
        (hf_int (1 / r₂) (1 / r₁)),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int (1 / r₄) (1 / r₃))
        (hf_int (1 / r₃) (1 / r₂))]
  change 1 / r₄ + ∫ r in (1 / r₄)..(1 / r₁), f r = _
  rw [hsplit, hA, hB, hC]
  ring

/-- Closed-form reciprocal $m_\lambda$-expectation for non-degenerate positive trapezoidal fuzzy
variables (`0 < r₁ < r₂ ≤ r₃ < r₄`, `lam ∈ [0, 1]`):
`E_λ(1 / D) = (λ / (r₂ - r₁)) * log (r₂ / r₁) + ((1 - λ) / (r₄ - r₃)) * log (r₄ / r₃)`. -/
theorem parametricExpectation_inv_trapezoidal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / (r₂ - r₁)) * Real.log (r₂ / r₁) + ((1 - lam) / (r₄ - r₃)) * Real.log (r₄ / r₃) := by
  rw [parametricExpectation_inv_trapezoidal_general Pos h0 h1 hr₁ hr₁₂.le hr₂₃ hr₃₄.le hdist,
    invLogMean_of_lt hr₁₂, invLogMean_of_lt hr₃₄]
  ring

/-- Credibilistic reciprocal expectation (`lam = 1 / 2`) for non-degenerate positive trapezoidal
fuzzy variables (`0 < r₁ < r₂ ≤ r₃ < r₄`):
`E_C(1 / D) = (1 / (2 * (r₂ - r₁))) * log (r₂ / r₁) + (1 / (2 * (r₄ - r₃))) * log (r₄ / r₃)`. -/
theorem credibilityExpectation_inv_trapezoidal {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    credibilityExpectation Pos (fun ω ↦ 1 / D ω) =
      (1 / (2 * (r₂ - r₁))) * Real.log (r₂ / r₁) +
        (1 / (2 * (r₄ - r₃))) * Real.log (r₄ / r₃) := by
  rw [credibilityExpectation_eq_parametricExpectation,
    parametricExpectation_inv_trapezoidal Pos (by norm_num) (by norm_num) hr₁ hr₁₂ hr₂₃ hr₃₄ hdist]
  have h12 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂.ne'
  have h34 : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄.ne'
  field_simp [h12, h34]; ring

/-- Reciprocal $m_\lambda$-expectation for positive triangular fuzzy variables `D = (r₁, r₂, r₄)`
(`0 < r₁ < r₂ < r₄`):
`E_λ(1 / D) = (λ / (r₂ - r₁)) * log (r₂ / r₁) + ((1 - λ) / (r₄ - r₂)) * log (r₄ / r₂)`. -/
theorem parametricExpectation_inv_triangular {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₄ : r₂ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.triangularMembership r₁ r₂ r₄)) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / (r₂ - r₁)) * Real.log (r₂ / r₁) + ((1 - lam) / (r₄ - r₂)) * Real.log (r₄ / r₂) := by
  rw [← FuzzySet.generalTrapezoidalMembership_eq_triangularMembership hr₁₂ hr₂₄] at hdist
  exact parametricExpectation_inv_trapezoidal Pos h0 h1 hr₁ hr₁₂ le_rfl hr₂₄ hdist

/-- Sharp lower bound `1 / r₄ ≤ E_λ(1 / D)` for all `lam ∈ [0, 1]` and all positive trapezoidal
fuzzy variables (`0 < r₁ ≤ r₂ ≤ r₃ ≤ r₄`). -/
theorem inv_le_parametricExpectation_inv_trapezoidal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    1 / r₄ ≤ parametricExpectation Pos lam (fun ω ↦ 1 / D ω) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans_le hr₂₃
  rw [parametricExpectation_inv_trapezoidal_general Pos h0 h1 hr₁ hr₁₂ hr₂₃ hr₃₄ hdist]
  have h12 := (invLogMean_bounds hr₁ hr₁₂).1
  have h34 := (invLogMean_bounds hr₃ hr₃₄).1
  have hle_r4 : 1 / r₄ ≤ 1 / r₂ := one_div_le_one_div_of_le hr₂ (hr₂₃.trans hr₃₄)
  nlinarith [sub_nonneg.mpr h1]

/-- Strict positivity `0 < E_λ(1 / D)` for **all** `lam ∈ [0, 1]` (including `lam = 0`) and **all**
positive trapezoidal fuzzy variables (`0 < r₁ ≤ r₂ ≤ r₃ ≤ r₄`): in fact `1 / r₄ ≤ E_λ(1 / D)`. -/
theorem parametricExpectation_inv_trapezoidal_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    0 < parametricExpectation Pos lam (fun ω ↦ 1 / D ω) :=
  (one_div_pos.mpr (hr₁.trans_le ((hr₁₂.trans hr₂₃).trans hr₃₄))).trans_le
    (inv_le_parametricExpectation_inv_trapezoidal Pos h0 h1 hr₁ hr₁₂ hr₂₃ hr₃₄ hdist)

/-- Monotonicity of `E_λ(1 / D)` in `λ ∈ [0, 1]` for any positive trapezoidal fuzzy variable. -/
theorem parametricExpectation_inv_trapezoidal_mono_param {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁)
    (h12 : lam₁ ≤ lam₂) (h1 : lam₂ ≤ 1) {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam₁ (fun ω ↦ 1 / D ω) ≤
      parametricExpectation Pos lam₂ (fun ω ↦ 1 / D ω) :=
  parametricExpectation_mono_param Pos h12
    (isParametricIntegrable_inv_trapezoidal Pos h0 (h12.trans h1) hr₁ hr₁₂ hr₂₃ hr₃₄ hdist)
    (isParametricIntegrable_inv_trapezoidal Pos (h0.trans h12) h1 hr₁ hr₁₂ hr₂₃ hr₃₄ hdist)

/-- Strict monotonicity of `E_λ(1 / D)` in `λ ∈ [0, 1]` whenever `0 < r₁ ≤ r₂ ≤ r₃ ≤ r₄` has
non-crisp support `r₁ < r₄` and `lam₁ < lam₂`. -/
theorem parametricExpectation_inv_trapezoidal_strictMono_param {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁)
    (hlt : lam₁ < lam₂) (h1 : lam₂ ≤ 1) {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄) (hnc : r₁ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam₁ (fun ω ↦ 1 / D ω) <
      parametricExpectation Pos lam₂ (fun ω ↦ 1 / D ω) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans_le hr₂₃
  rw [parametricExpectation_inv_trapezoidal_general Pos h0 (hlt.le.trans h1) hr₁ hr₁₂ hr₂₃ hr₃₄
      hdist,
    parametricExpectation_inv_trapezoidal_general Pos (h0.trans hlt.le) h1 hr₁ hr₁₂ hr₂₃ hr₃₄ hdist]
  have hb12 := invLogMean_bounds hr₁ hr₁₂
  have hb34 := invLogMean_bounds hr₃ hr₃₄
  have hmid : 1 / r₃ ≤ 1 / r₂ := one_div_le_one_div_of_le hr₂ hr₂₃
  have hgap : invLogMean r₃ r₄ < invLogMean r₁ r₂ := by
    rcases eq_or_lt_of_le hr₁₂ with rfl | h12_lt
    · rcases eq_or_lt_of_le hr₂₃ with rfl | h23_lt
      · exact (invLogMean_strict_bounds hr₁ hnc).2.trans_le hb12.1
      · exact hb34.2.trans_lt ((one_div_lt_one_div_of_lt hr₁ h23_lt).trans_le hb12.1)
    · exact (hb34.2.trans hmid).trans_lt (invLogMean_strict_bounds hr₁ h12_lt).1
  nlinarith

end TrapezoidalReciprocalExpectation

section PositiveProductRealization

/-- Clamping a trapezoidal fuzzy variable below at any threshold `c < r₁` preserves its exact
trapezoidal possibility distribution while enforcing the pointwise lower bound `c` everywhere on
`Ω`. -/
theorem isPossibilityDistribution_max_of_pos_trapezoidal {Ω : Type*}
    {Pos : CompletePossibilityMeasure Ω}
    {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ c : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hc : c < r₁)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    IsPossibilityDistribution Pos (fun ω ↦ max c (ξ ω))
      (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄) := by
  intro A
  let μ := FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄
  let B : Set ℝ := (fun t ↦ max c t) ⁻¹' A
  have hpre : (fun ω ↦ max c (ξ ω)) ⁻¹' A = ξ ⁻¹' B := rfl
  rw [hpre, hdist.apply]
  change sSup (μ '' B) = sSup (μ '' A)
  have hμ_nonneg : ∀ z, 0 ≤ μ z := fun z ↦
    (FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ Set.univ).nonneg
      (Set.mem_univ z)
  by_cases hcA : c ∈ A
  · have hcB : c ∈ B := by simp [B, hcA]
    have hAB : A ⊆ B := fun y hy ↦ by
      simp only [B, Set.mem_preimage]
      by_cases hcy : c ≤ y
      · rwa [max_eq_right hcy]
      · rwa [max_eq_left (not_le.mp hcy).le]
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨c, hcB⟩) ?_
      rintro _ ⟨y, hyB, rfl⟩
      by_cases hcy : c < y
      · have hyA : y ∈ A := by simpa [B, max_eq_right hcy.le] using hyB
        exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ A) ⟨y, hyA, rfl⟩
      · have hy0 : μ y = 0 :=
          FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ ((not_lt.mp hcy).trans_lt hc)
        rw [hy0]
        exact (hμ_nonneg c).trans
          (le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ A) ⟨c, hcA, rfl⟩)
    · exact csSup_le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ B)
        (Set.Nonempty.image _ ⟨c, hcA⟩) (Set.image_mono hAB)
  · have hBA : B ⊆ A := fun y hyB ↦ by
      by_cases hcy : c ≤ y
      · simpa [B, max_eq_right hcy] using hyB
      · exfalso
        exact hcA (by simpa [B, max_eq_left (not_le.mp hcy).le] using hyB)
    rcases B.eq_empty_or_nonempty with hBe | ⟨y₀, hy₀⟩
    · rw [hBe, Set.image_empty, Real.sSup_empty]
      refine (sSup_trapezoidal_eq_zero_of_forall fun y hyA ↦ ?_).symm
      have hyc : y ≤ c := by
        by_contra hlt
        have hyB : y ∈ B := by simp [B, max_eq_right (not_le.mp hlt).le, hyA]
        rw [hBe] at hyB
        exact hyB
      exact FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ (hyc.trans_lt hc)
    · apply le_antisymm
      · exact csSup_le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ A)
          (Set.Nonempty.image _ ⟨y₀, hy₀⟩) (Set.image_mono hBA)
      · refine csSup_le (Set.Nonempty.image _ (hBA hy₀ |> fun h ↦ ⟨y₀, h⟩)) ?_
        rintro _ ⟨y, hyA, rfl⟩
        by_cases hcy : c < y
        · have hyB : y ∈ B := by simp [B, max_eq_right hcy.le, hyA]
          exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ B) ⟨y, hyB, rfl⟩
        · have hy0 : μ y = 0 :=
            FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ ((not_lt.mp hcy).trans_lt hc)
          rw [hy0]
          exact (hμ_nonneg y₀).trans
            (le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ B) ⟨y₀, hy₀, rfl⟩)

/-- Canonical non-interactive product possibility measure on `ι → ℝ` with trapezoidal coordinate
marginals `(r₁ i, r₂ i, r₃ i, r₄ i)` (`r₂ i ≤ r₃ i`). -/
@[expose]
noncomputable def trapezoidalProductMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (r₁ r₂ r₃ r₄ : ι → ℝ) (hr₂₃ : ∀ i, r₂ i ≤ r₃ i) : CompletePossibilityMeasure (ι → ℝ) :=
  CompletePossibilityMeasure.ofDistribution
    (nonInteractiveProductMembership fun i ↦
      FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i))
    (isUnitIntervalValued_of_isNonInteractiveMembership
      (isNonInteractiveMembership_nonInteractiveProductMembership _)
      fun i ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i)
        Set.univ)
    (isNormalizedMembership_of_isNonInteractiveMembership
      (isNonInteractiveMembership_nonInteractiveProductMembership _)
      (fun i ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership
        (r₁ i) (r₂ i) (r₃ i) (r₄ i) Set.univ)
      (fun i ↦ FuzzySet.isNormalizedMembership_generalTrapezoidalMembership (hr₂₃ i)))

/-- Definitional unfolding of `trapezoidalProductMeasure`. -/
lemma trapezoidalProductMeasure_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (r₁ r₂ r₃ r₄ : ι → ℝ) (hr₂₃ : ∀ i, r₂ i ≤ r₃ i) :
    trapezoidalProductMeasure r₁ r₂ r₃ r₄ hr₂₃ =
      CompletePossibilityMeasure.ofDistribution
        (nonInteractiveProductMembership fun i ↦
          FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i))
        (isUnitIntervalValued_of_isNonInteractiveMembership
          (isNonInteractiveMembership_nonInteractiveProductMembership _)
          fun i ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership
            (r₁ i) (r₂ i) (r₃ i) (r₄ i) Set.univ)
        (isNormalizedMembership_of_isNonInteractiveMembership
          (isNonInteractiveMembership_nonInteractiveProductMembership _)
          (fun i ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership
            (r₁ i) (r₂ i) (r₃ i) (r₄ i) Set.univ)
          (fun i ↦ FuzzySet.isNormalizedMembership_generalTrapezoidalMembership (hr₂₃ i))) := rfl

/-- Coordinatewise clamped fuzzy variables `x ↦ max (r₁ i / 2) (x i)` on `ι → ℝ`. -/
@[expose]
noncomputable def clampedTrapezoidalFamily {ι : Type*} (r₁ : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  max (r₁ i / 2) (x i)

/-- Definitional unfolding of `clampedTrapezoidalFamily`. -/
@[simp, grind =]
lemma clampedTrapezoidalFamily_apply {ι : Type*} (r₁ : ι → ℝ) (i : ι) (x : ι → ℝ) :
    clampedTrapezoidalFamily r₁ i x = max (r₁ i / 2) (x i) := rfl

/-- Pointwise strict positivity of `clampedTrapezoidalFamily r₁ i x` whenever `0 < r₁ i`. -/
theorem clampedTrapezoidalFamily_pos {ι : Type*} {r₁ : ι → ℝ} {i : ι} (hr₁ : 0 < r₁ i)
    (x : ι → ℝ) :
    0 < clampedTrapezoidalFamily r₁ i x :=
  (half_pos hr₁).trans_le (le_max_left _ _)

/-- Each coordinate `clampedTrapezoidalFamily r₁ i` has exact trapezoidal possibility distribution
`FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i)`. -/
theorem isPossibilityDistribution_clampedTrapezoidalFamily {ι : Type*} [Fintype ι] [Nonempty ι]
    {r₁ r₂ r₃ r₄ : ι → ℝ} (hr₁ : ∀ i, 0 < r₁ i) (hr₁₂ : ∀ i, r₁ i ≤ r₂ i)
    (hr₂₃ : ∀ i, r₂ i ≤ r₃ i) (i : ι) :
    IsPossibilityDistribution (trapezoidalProductMeasure r₁ r₂ r₃ r₄ hr₂₃)
      (clampedTrapezoidalFamily r₁ i)
      (FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i)) :=
  isPossibilityDistribution_max_of_pos_trapezoidal (hr₁₂ i) (hr₂₃ i) (half_lt_self (hr₁ i))
    (isPossibilityDistribution_of_isNonInteractiveMembership
      (isNonInteractiveMembership_nonInteractiveProductMembership _)
      (fun j ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership
        (r₁ j) (r₂ j) (r₃ j) (r₄ j) Set.univ)
      (fun j ↦ FuzzySet.isNormalizedMembership_generalTrapezoidalMembership (hr₂₃ j)) i)

/-- The family `clampedTrapezoidalFamily r₁` is mutually possibilistically independent under
`trapezoidalProductMeasure`. -/
theorem isPossibilisticIndepFamily_clampedTrapezoidalFamily {ι : Type*} [Fintype ι] [Nonempty ι]
    {r₁ r₂ r₃ r₄ : ι → ℝ} (hr₂₃ : ∀ i, r₂ i ≤ r₃ i) :
    IsPossibilisticIndepFamily (trapezoidalProductMeasure r₁ r₂ r₃ r₄ hr₂₃)
      (clampedTrapezoidalFamily r₁) :=
  isPossibilisticIndepFamily_comp
    (isPossibilisticIndepFamily_of_isNonInteractiveMembership
      (isNonInteractiveMembership_nonInteractiveProductMembership _)
      (fun j ↦ FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership
        (r₁ j) (r₂ j) (r₃ j) (r₄ j) Set.univ)
      (fun j ↦ FuzzySet.isNormalizedMembership_generalTrapezoidalMembership (hr₂₃ j)))
    (fun j t ↦ max (r₁ j / 2) t)

end PositiveProductRealization

end ProbabilityTheory
