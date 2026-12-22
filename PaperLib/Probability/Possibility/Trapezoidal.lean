module

public import PaperLib.Logic.ManyValued.FuzzyInteraction
public import PaperLib.Probability.Possibility.QuantileLinearity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Trapezoidal Fuzzy Variables, Cumulative $m_\lambda$-Distributions, and Expectations

This module develops general trapezoidal fuzzy membership distributions
(`FuzzySet.generalTrapezoidalMembership`, covering non-degenerate slopes $r_1 < r_2 \le r_3 < r_4$
and degenerate interval/triangular/crisp limits $r_1 \le r_2 \le r_3 \le r_4$ without division by
zero), connects them to `FuzzySet.IsAdmissibleFuzzySet` and `FuzzySet.triangularMembership`, and
derives closed-form formulas for:

1. The $m_\lambda$ cumulative distribution function $m_\lambda(\xi \le x)$ (`trapezoidalCDF`,
   `parametricMeasure_Iic_trapezoidal`).
2. The $m_\lambda$-expected value $E_\lambda(\xi) = (1-\lambda)\frac{r_1 + r_2}{2} +
   \lambda\frac{r_3 + r_4}{2}$ (`parametricExpectation_trapezoidal`), its credibilistic
   specialization (`credibilityExpectation_trapezoidal`), and its triangular specialization
   (`parametricExpectation_triangular`).

Reciprocal expectations $E_\lambda(1 / D)$ and positive product-space realizations live in
`PaperLib.Probability.Possibility.TrapezoidalReciprocal`.

## Main declarations

- `FuzzySet.generalTrapezoidalMembership`, `FuzzySet.generalTrapezoidalMembership_ge_iff`,
  `FuzzySet.isAdmissibleFuzzySet_generalTrapezoidalMembership`,
  `FuzzySet.generalTrapezoidalMembership_eq_triangularMembership`.
- `ProbabilityTheory.trapezoidalCDF`, `ProbabilityTheory.parametricMeasure_Iic_trapezoidal`.
- `ProbabilityTheory.parametricExpectation_trapezoidal`,
  `ProbabilityTheory.credibilityExpectation_trapezoidal`,
  `ProbabilityTheory.parametricExpectation_triangular`.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace FuzzySet

section TrapezoidalMembership

/-- The trapezoidal membership function on `ℝ` with support endpoints `r₁, r₄` and core `[r₂, r₃]`.
Defined without division by zero when `r₁ = r₂` or `r₃ = r₄` by evaluating to `1` on `[r₂, r₃]`,
`(x - r₁) / (r₂ - r₁)` on `(r₁, r₂)`, `(r₄ - x) / (r₄ - r₃)` on `(r₃, r₄)`, and `0` elsewhere. -/
noncomputable def generalTrapezoidalMembership (r₁ r₂ r₃ r₄ x : ℝ) : ℝ :=
  if x ∈ Set.Icc r₂ r₃ then 1
  else if x ∈ Set.Ioo r₁ r₂ then (x - r₁) / (r₂ - r₁)
  else if x ∈ Set.Ioo r₃ r₄ then (r₄ - x) / (r₄ - r₃)
  else 0

/-- Definitional unfolding of `generalTrapezoidalMembership`. -/
lemma generalTrapezoidalMembership_def (r₁ r₂ r₃ r₄ x : ℝ) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x =
      if x ∈ Set.Icc r₂ r₃ then 1
      else if x ∈ Set.Ioo r₁ r₂ then (x - r₁) / (r₂ - r₁)
      else if x ∈ Set.Ioo r₃ r₄ then (r₄ - x) / (r₄ - r₃)
      else 0 := rfl

/-- Pointwise evaluation formula for `generalTrapezoidalMembership`. -/
@[simp, grind =]
lemma generalTrapezoidalMembership_apply (r₁ r₂ r₃ r₄ x : ℝ) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x =
      if x ∈ Set.Icc r₂ r₃ then 1
      else if x ∈ Set.Ioo r₁ r₂ then (x - r₁) / (r₂ - r₁)
      else if x ∈ Set.Ioo r₃ r₄ then (r₄ - x) / (r₄ - r₃)
      else 0 := rfl

/-- On the core `[r₂, r₃]`, `generalTrapezoidalMembership` evaluates to `1`. -/
lemma generalTrapezoidalMembership_of_mem_Icc {r₁ r₂ r₃ r₄ x : ℝ} (hx : x ∈ Set.Icc r₂ r₃) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = 1 := by
  simp [hx]

/-- Strictly to the left of `r₁` (when `r₁ ≤ r₂`), `generalTrapezoidalMembership` vanishes. -/
lemma generalTrapezoidalMembership_of_lt_left {r₁ r₂ r₃ r₄ x : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hx : x < r₁) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = 0 := by
  have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ (hx.trans_le hr₁₂).not_ge h.1
  have hx2 : x ∉ Set.Ioo r₁ r₂ := fun h ↦ hx.not_gt h.1
  have hx3 : x ∉ Set.Ioo r₃ r₄ := fun h ↦ ((hx.trans_le hr₁₂).trans_le hr₂₃).not_gt h.1
  simp [hx1, hx2, hx3]

/-- For `x ≤ r₁` when `r₁ < r₂ ≤ r₃`, `generalTrapezoidalMembership` vanishes. -/
lemma generalTrapezoidalMembership_of_le_left {r₁ r₂ r₃ r₄ x : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃)
    (hx : x ≤ r₁) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = 0 := by
  have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ (hx.trans_lt hr₁₂).not_ge h.1
  have hx2 : x ∉ Set.Ioo r₁ r₂ := fun h ↦ hx.not_gt h.1
  have hx3 : x ∉ Set.Ioo r₃ r₄ := fun h ↦ ((hx.trans_lt hr₁₂).trans_le hr₂₃).not_gt h.1
  simp [hx1, hx2, hx3]

/-- Strictly to the right of `r₄` (when `r₂ ≤ r₃ ≤ r₄`), `generalTrapezoidalMembership` vanishes. -/
lemma generalTrapezoidalMembership_of_gt_right {r₁ r₂ r₃ r₄ x : ℝ} (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hx : r₄ < x) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = 0 := by
  have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ (hr₃₄.trans_lt hx).not_ge h.2
  have hx2 : x ∉ Set.Ioo r₁ r₂ := fun h ↦ ((hr₂₃.trans hr₃₄).trans_lt hx).not_ge h.2.le
  have hx3 : x ∉ Set.Ioo r₃ r₄ := fun h ↦ hx.not_gt h.2
  simp [hx1, hx2, hx3]

/-- For `r₄ ≤ x` when `r₂ ≤ r₃ < r₄`, `generalTrapezoidalMembership` vanishes. -/
lemma generalTrapezoidalMembership_of_ge_right {r₁ r₂ r₃ r₄ x : ℝ} (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hx : r₄ ≤ x) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = 0 := by
  have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ (hr₃₄.trans_le hx).not_ge h.2
  have hx2 : x ∉ Set.Ioo r₁ r₂ := fun h ↦ ((hr₂₃.trans_lt hr₃₄).trans_le hx).not_ge h.2.le
  have hx3 : x ∉ Set.Ioo r₃ r₄ := fun h ↦ hx.not_gt h.2
  simp [hx1, hx2, hx3]

/-- Left linear ramp formula on `[r₁, r₂]` when `r₁ < r₂ ≤ r₃`. -/
lemma generalTrapezoidalMembership_of_mem_Icc_left {r₁ r₂ r₃ r₄ x : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ ≤ r₃) (hx : x ∈ Set.Icc r₁ r₂) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = (x - r₁) / (r₂ - r₁) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt2
  · rw [generalTrapezoidalMembership_of_mem_Icc ⟨le_rfl, hr₂₃⟩, div_self (sub_ne_zero.mpr hr₁₂.ne')]
  · rcases eq_or_lt_of_le hx.1 with rfl | hgt1
    · rw [generalTrapezoidalMembership_of_le_left hr₁₂ hr₂₃ le_rfl, sub_self, zero_div]
    · have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ hlt2.not_ge h.1
      have hx2 : x ∈ Set.Ioo r₁ r₂ := ⟨hgt1, hlt2⟩
      simp [hx1, hx2]

/-- Right linear ramp formula on `[r₃, r₄]` when `r₂ ≤ r₃ < r₄`. -/
lemma generalTrapezoidalMembership_of_mem_Icc_right {r₁ r₂ r₃ r₄ x : ℝ} (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄) (hx : x ∈ Set.Icc r₃ r₄) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = (r₄ - x) / (r₄ - r₃) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt3
  · rw [generalTrapezoidalMembership_of_mem_Icc ⟨hr₂₃, le_rfl⟩, div_self (sub_ne_zero.mpr hr₃₄.ne')]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt4
    · rw [generalTrapezoidalMembership_of_ge_right hr₂₃ hr₃₄ le_rfl, sub_self, zero_div]
    · have hx1 : x ∉ Set.Icc r₂ r₃ := fun h ↦ hgt3.not_ge h.2
      have hx2 : x ∉ Set.Ioo r₁ r₂ := fun h ↦ (hr₂₃.trans_lt hgt3).not_gt h.2
      have hx3 : x ∈ Set.Ioo r₃ r₄ := ⟨hgt3, hlt4⟩
      simp [hx1, hx2, hx3]

/-- When `r₂ = r₃` and `r₁ < r₂ < r₄`, `generalTrapezoidalMembership r₁ r₂ r₂ r₄` coincides
pointwise with
`triangularMembership r₁ r₂ r₄`. -/
theorem generalTrapezoidalMembership_eq_triangularMembership {r₁ r₂ r₄ : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₄ : r₂ < r₄) :
    generalTrapezoidalMembership r₁ r₂ r₂ r₄ = triangularMembership r₁ r₂ r₄ := by
  ext x
  have h1 : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have h2 : 0 < r₄ - r₂ := sub_pos.mpr hr₂₄
  by_cases hx1 : x ≤ r₁
  · rw [generalTrapezoidalMembership_of_le_left hr₁₂ le_rfl hx1, triangularMembership_apply]
    have hle : (x - r₁) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    exact (max_eq_left ((min_le_left _ _).trans hle)).symm
  · push Not at hx1
    by_cases hx2 : x ≤ r₂
    · rw [generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ le_rfl ⟨hx1.le, hx2⟩,
        triangularMembership_apply]
      have hL1 : (x - r₁) / (r₂ - r₁) ≤ 1 := (div_le_one h1).mpr (by linarith)
      have hR1 : 1 ≤ (r₄ - x) / (r₄ - r₂) := (one_le_div h2).mpr (by linarith)
      rw [min_eq_left (hL1.trans hR1), max_eq_right (div_nonneg (by linarith) h1.le)]
    · push Not at hx2
      by_cases hx4 : x ≤ r₄
      · rw [generalTrapezoidalMembership_of_mem_Icc_right le_rfl hr₂₄ ⟨hx2.le, hx4⟩,
          triangularMembership_apply]
        have hR1 : (r₄ - x) / (r₄ - r₂) ≤ 1 := (div_le_one h2).mpr (by linarith)
        have hL1 : 1 ≤ (x - r₁) / (r₂ - r₁) := (one_le_div h1).mpr (by linarith)
        rw [min_eq_right (hR1.trans hL1), max_eq_right (div_nonneg (by linarith) h2.le)]
      · push Not at hx4
        rw [generalTrapezoidalMembership_of_ge_right le_rfl hr₂₄ hx4.le, triangularMembership_apply]
        have hle : (r₄ - x) / (r₄ - r₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
        exact (max_eq_left ((min_le_right _ _).trans hle)).symm

/-- Non-degenerate trapezoidal membership (`r₁ < r₂ ≤ r₃ < r₄`) equals the min-max clamping formula
and is therefore continuous on `ℝ`. -/
theorem generalTrapezoidalMembership_eq_max_min {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄) (x : ℝ) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ x =
      max 0 (min 1 (min ((x - r₁) / (r₂ - r₁)) ((r₄ - x) / (r₄ - r₃)))) := by
  have h1 : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have h2 : 0 < r₄ - r₃ := sub_pos.mpr hr₃₄
  by_cases hx1 : x ≤ r₁
  · rw [generalTrapezoidalMembership_of_le_left hr₁₂ hr₂₃ hx1]
    have hle : (x - r₁) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    exact (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hle))).symm
  · push Not at hx1
    by_cases hx2 : x ≤ r₂
    · rw [generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ hr₂₃ ⟨hx1.le, hx2⟩]
      have hL1 : (x - r₁) / (r₂ - r₁) ≤ 1 := (div_le_one h1).mpr (by linarith)
      have hR1 : 1 ≤ (r₄ - x) / (r₄ - r₃) := (one_le_div h2).mpr (by linarith)
      rw [min_eq_left (hL1.trans hR1), min_eq_right hL1,
        max_eq_right (div_nonneg (by linarith) h1.le)]
    · push Not at hx2
      by_cases hx3 : x ≤ r₃
      · rw [generalTrapezoidalMembership_of_mem_Icc ⟨hx2.le, hx3⟩]
        have hL1 : 1 ≤ (x - r₁) / (r₂ - r₁) := (one_le_div h1).mpr (by linarith)
        have hR1 : 1 ≤ (r₄ - x) / (r₄ - r₃) := (one_le_div h2).mpr (by linarith)
        rw [min_eq_left (le_min hL1 hR1), max_eq_right zero_le_one]
      · push Not at hx3
        by_cases hx4 : x ≤ r₄
        · rw [generalTrapezoidalMembership_of_mem_Icc_right hr₂₃ hr₃₄ ⟨hx3.le, hx4⟩]
          have hL1 : 1 ≤ (x - r₁) / (r₂ - r₁) := (one_le_div h1).mpr (by linarith)
          have hR1 : (r₄ - x) / (r₄ - r₃) ≤ 1 := (div_le_one h2).mpr (by linarith)
          rw [min_eq_right (hR1.trans hL1), min_eq_right hR1,
            max_eq_right (div_nonneg (by linarith) h2.le)]
        · push Not at hx4
          rw [generalTrapezoidalMembership_of_ge_right hr₂₃ hr₃₄ hx4.le]
          have hle : (r₄ - x) / (r₄ - r₃) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
          exact (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hle))).symm

/-- Continuity of `generalTrapezoidalMembership` on `ℝ` for `r₁ < r₂ ≤ r₃ < r₄`. -/
theorem continuous_generalTrapezoidalMembership {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄) :
    Continuous (generalTrapezoidalMembership r₁ r₂ r₃ r₄) := by
  have hfun : generalTrapezoidalMembership r₁ r₂ r₃ r₄ =
      fun x ↦ max 0 (min 1 (min ((x - r₁) / (r₂ - r₁)) ((r₄ - x) / (r₄ - r₃)))) :=
    funext (generalTrapezoidalMembership_eq_max_min hr₁₂ hr₂₃ hr₃₄)
  rw [hfun]
  exact continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _)))

/-- Universal positive-superlevel characterization for `generalTrapezoidalMembership`: for **all**
`r₁ ≤ r₂ ≤ r₃ ≤ r₄` (including degenerate cases `r₁ = r₂` or `r₃ = r₄`) and `a ∈ (0, 1]`,
`a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ x ↔
  x ∈ Set.Icc (r₁ + a * (r₂ - r₁)) (r₄ - a * (r₄ - r₃))`. -/
theorem generalTrapezoidalMembership_ge_iff {r₁ r₂ r₃ r₄ a x : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ x ↔
      x ∈ Set.Icc (r₁ + a * (r₂ - r₁)) (r₄ - a * (r₄ - r₃)) := by
  rw [generalTrapezoidalMembership_apply]
  split_ifs with hx1 hx2 hx3
  · rw [Set.mem_Icc]
    exact ⟨fun _ ↦ ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩, fun _ ↦ ha1⟩
  · have hpos : 0 < r₂ - r₁ := by linarith [hx2.1, hx2.2]
    rw [le_div_iff₀ hpos, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith, by nlinarith [hx2.2]⟩, fun ⟨h, _⟩ ↦ by linarith⟩
  · have hpos : 0 < r₄ - r₃ := by linarith [hx3.1, hx3.2]
    rw [le_div_iff₀ hpos, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨by nlinarith [hx3.1], by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩
  · rw [Set.mem_Icc]
    refine ⟨fun h ↦ absurd h (not_le.mpr ha0), fun ⟨hL, hR⟩ ↦ False.elim ?_⟩
    by_cases hlt2 : x < r₂
    · rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁₂'
      · linarith
      · exact hx2 ⟨by nlinarith, hlt2⟩
    · by_cases hgt3 : r₃ < x
      · rcases eq_or_lt_of_le hr₃₄ with rfl | hr₃₄'
        · linarith
        · exact hx3 ⟨hgt3, by nlinarith⟩
      · exact hx1 ⟨not_lt.mp hlt2, not_lt.mp hgt3⟩

/-- `generalTrapezoidalMembership r₁ r₂ r₃ r₄` takes values in `[0, 1]` on any `Z : Set ℝ`. -/
theorem isUnitIntervalValued_generalTrapezoidalMembership (r₁ r₂ r₃ r₄ : ℝ) (Z : Set ℝ) :
    IsUnitIntervalValued (generalTrapezoidalMembership r₁ r₂ r₃ r₄) Z := by
  refine ⟨fun x _ ↦ ?_⟩
  rw [generalTrapezoidalMembership_apply]
  split_ifs with hx1 hx2 hx3
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : 0 < r₂ - r₁ := by linarith [hx2.1, hx2.2]
    exact ⟨div_nonneg (by linarith [hx2.1]) hpos.le, (div_le_one hpos).mpr (by linarith [hx2.2])⟩
  · have hpos : 0 < r₄ - r₃ := by linarith [hx3.1, hx3.2]
    exact ⟨div_nonneg (by linarith [hx3.2]) hpos.le, (div_le_one hpos).mpr (by linarith [hx3.1])⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Whenever `r₂ ≤ r₃`, `generalTrapezoidalMembership r₁ r₂ r₃ r₄` is normalized on `Set.univ`
(attaining `1` at `r₂`). -/
theorem isNormalizedMembership_generalTrapezoidalMembership {r₁ r₂ r₃ r₄ : ℝ} (hr₂₃ : r₂ ≤ r₃) :
    IsNormalizedMembership (generalTrapezoidalMembership r₁ r₂ r₃ r₄) Set.univ := by
  have hunit := isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ Set.univ
  refine ⟨Set.univ_nonempty, hunit.bddAbove_image, le_antisymm ?_ ?_⟩
  · exact csSup_le (Set.univ_nonempty.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸ hunit.le_one hz
  · rw [← generalTrapezoidalMembership_of_mem_Icc (r₁ := r₁) (r₄ := r₄) ⟨le_rfl, hr₂₃⟩]
    exact le_csSup hunit.bddAbove_image ⟨r₂, Set.mem_univ r₂, rfl⟩

/-- Every trapezoidal fuzzy number with `r₁ ≤ r₂ ≤ r₃ ≤ r₄` defines an admissible fuzzy set on
`Set.Icc r₁ r₄` (including degenerate cases `r₁ = r₂` or `r₃ = r₄`). -/
theorem isAdmissibleFuzzySet_generalTrapezoidalMembership {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄) :
    IsAdmissibleFuzzySet (generalTrapezoidalMembership r₁ r₂ r₃ r₄) (Set.Icc r₁ r₄) := by
  refine
    { mem_Icc := (isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).mem_Icc
      domain_nonempty := Set.nonempty_Icc.mpr ((hr₁₂.trans hr₂₃).trans hr₃₄)
      domain_isClosed := isClosed_Icc
      domain_isCompact := isCompact_Icc
      domain_convex := convex_Icc r₁ r₄
      isClosed_superlevel := fun a ha0 ↦ ?_
      convex_fuzzy := ?_
      exists_eq_one := ⟨r₂, ⟨hr₁₂, hr₂₃.trans hr₃₄⟩,
        generalTrapezoidalMembership_of_mem_Icc ⟨le_rfl, hr₂₃⟩⟩ }
  · by_cases ha1 : a ≤ 1
    · have h_eq : {z : ℝ | z ∈ Set.Icc r₁ r₄ ∧ a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ z} =
          Set.Icc r₁ r₄ ∩ Set.Icc (r₁ + a * (r₂ - r₁)) (r₄ - a * (r₄ - r₃)) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [generalTrapezoidalMembership_ge_iff hr₁₂ hr₂₃ hr₃₄ ha0 ha1]
      rw [h_eq]; exact isClosed_Icc.inter isClosed_Icc
    · have h_empty : {z : ℝ | z ∈ Set.Icc r₁ r₄ ∧ a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ z} =
          ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz
        exact not_le.mpr ((isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄
          (Set.Icc r₁ r₄)).le_one hz |>.trans_lt (not_le.mp ha1))
      rw [h_empty]; exact isClosed_empty
  · rw [isConvexFuzzySet_iff_forall_convex_superlevel (convex_Icc r₁ r₄)]
    intro a
    by_cases ha0 : 0 < a
    · by_cases ha1 : a ≤ 1
      · have h_eq : {z : ℝ | z ∈ Set.Icc r₁ r₄ ∧ a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ z} =
            Set.Icc r₁ r₄ ∩ Set.Icc (r₁ + a * (r₂ - r₁)) (r₄ - a * (r₄ - r₃)) := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          rw [generalTrapezoidalMembership_ge_iff hr₁₂ hr₂₃ hr₃₄ ha0 ha1]
        rw [h_eq]; exact (convex_Icc _ _).inter (convex_Icc _ _)
      · have h_empty :
            {z : ℝ | z ∈ Set.Icc r₁ r₄ ∧ a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ z} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hz
          exact not_le.mpr ((isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄
            (Set.Icc r₁ r₄)).le_one hz |>.trans_lt (not_le.mp ha1))
        rw [h_empty]; exact convex_empty
    · have h_all : {z : ℝ | z ∈ Set.Icc r₁ r₄ ∧ a ≤ generalTrapezoidalMembership r₁ r₂ r₃ r₄ z} =
          Set.Icc r₁ r₄ := by
        ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hz
        exact (not_lt.mp ha0).trans
          ((isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).nonneg hz)
      rw [h_all]; exact convex_Icc r₁ r₄

/-- `generalTrapezoidalMembership r₁ r₂ r₃ r₄` is fuzzy-bounded between `r₁` and `r₄`. -/
theorem isFuzzyBoundedBetween_generalTrapezoidalMembership {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄) :
    IsFuzzyBoundedBetween (generalTrapezoidalMembership r₁ r₂ r₃ r₄) Set.univ r₁ r₄ :=
  ⟨fun _ _ hx ↦ generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ hx,
   fun _ _ hx ↦ generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄ hx⟩


/-- For non-degenerate side slopes `r₁ < r₂ ≤ r₃ < r₄`, `generalTrapezoidalMembership` agrees
pointwise with `FuzzySet.trapezoidalMembership`. -/
theorem generalTrapezoidalMembership_eq_trapezoidalMembership {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄) :
    generalTrapezoidalMembership r₁ r₂ r₃ r₄ = trapezoidalMembership r₁ r₂ r₃ r₄ := by
  ext x
  rw [generalTrapezoidalMembership_eq_max_min hr₁₂ hr₂₃ hr₃₄, trapezoidalMembership_apply]
  ac_rfl

end TrapezoidalMembership

end FuzzySet

namespace ProbabilityTheory

section TrapezoidalCDFAndMean

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

/-- Closed-form cumulative $m_\lambda$-distribution `m_λ(ξ ≤ x)` of a non-degenerate trapezoidal
fuzzy variable `(r₁, r₂, r₃, r₄)` (`r₁ < r₂ ≤ r₃ < r₄`). -/
noncomputable def trapezoidalCDF (lam r₁ r₂ r₃ r₄ x : ℝ) : ℝ :=
  if r₄ ≤ x then 1
  else if r₃ ≤ x then (lam * (r₄ - x) + x - r₃) / (r₄ - r₃)
  else if r₂ ≤ x then lam
  else if r₁ ≤ x then lam * (x - r₁) / (r₂ - r₁)
  else 0

/-- Definitional unfolding of `trapezoidalCDF`. -/
lemma trapezoidalCDF_def (lam r₁ r₂ r₃ r₄ x : ℝ) :
    trapezoidalCDF lam r₁ r₂ r₃ r₄ x =
      if r₄ ≤ x then 1
      else if r₃ ≤ x then (lam * (r₄ - x) + x - r₃) / (r₄ - r₃)
      else if r₂ ≤ x then lam
      else if r₁ ≤ x then lam * (x - r₁) / (r₂ - r₁)
      else 0 := rfl

/-- If a trapezoidal membership function vanishes on `S`, the supremum of its image on `S` is
`0`. -/
lemma sSup_trapezoidal_eq_zero_of_forall {r₁ r₂ r₃ r₄ : ℝ} {S : Set ℝ}
    (h0 : ∀ y ∈ S, FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ y = 0) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' S = {0} := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hyv⟩ ↦ hyv.symm.trans (h0 y hy),
        fun hv ↦ let ⟨y₀, hy₀⟩ := hne; ⟨y₀, hy₀, (h0 y₀ hy₀).trans hv.symm⟩⟩
    rw [himg, csSup_singleton]

/-- Every image of `FuzzySet.generalTrapezoidalMembership` is bounded above in `ℝ`. -/
lemma bddAbove_trapezoidal_image (r₁ r₂ r₃ r₄ : ℝ) (S : Set ℝ) :
    BddAbove (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' S) :=
  (FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).bddAbove_image.mono
    (Set.image_mono (Set.subset_univ S))

/-- Left-tail possibility vanishing for a trapezoidal fuzzy variable: `Pos {ξ < a} = 0` for all
`a ≤ r₁`. -/
theorem pos_lt_trapezoidal_eq_zero {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ a : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hr₂₃ : r₂ ≤ r₃) (ha : a ≤ r₁)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    Pos {ω | ξ ω < a} = 0 := by
  change Pos (ξ ⁻¹' Set.Iio a) = 0
  rw [hdist.apply]
  exact sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
    FuzzySet.generalTrapezoidalMembership_of_lt_left hr₁₂ hr₂₃ (lt_of_lt_of_le hy ha)

/-- Right-tail possibility vanishing for a trapezoidal fuzzy variable: `Pos {b < ξ} = 0` for all
`r₄ ≤ b`. -/
theorem pos_gt_trapezoidal_eq_zero {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ b : ℝ} (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ ≤ r₄) (hb : r₄ ≤ b)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    Pos {ω | b < ξ ω} = 0 := by
  change Pos (ξ ⁻¹' Set.Ioi b) = 0
  rw [hdist.apply]
  exact sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
    FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄ (hb.trans_lt hy)

/-- Every trapezoidal fuzzy variable (`r₁ ≤ r₂ ≤ r₃ ≤ r₄`) is $m_\lambda$-integrable for all
`lam ∈ [0, 1]`. -/
theorem isParametricIntegrable_trapezoidal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    IsParametricIntegrable Pos lam ξ :=
  isParametricIntegrable_of_pos_bounded Pos h0 h1
    (pos_lt_trapezoidal_eq_zero Pos hr₁₂ hr₂₃ le_rfl hdist)
    (pos_gt_trapezoidal_eq_zero Pos hr₂₃ hr₃₄ le_rfl hdist)

/-- Supremum of `FuzzySet.generalTrapezoidalMembership` on `(-∞, x]` for `x ∈ [r₁, r₂]`. -/
lemma sSup_trapezoidal_Iic_of_mem_Icc_left {r₁ r₂ r₃ r₄ x : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ ≤ r₃) (hx : x ∈ Set.Icc r₁ r₂) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic x) =
      (x - r₁) / (r₂ - r₁) := by
  have hpos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨x, le_rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy1 : y ≤ r₁
    · rw [FuzzySet.generalTrapezoidalMembership_of_le_left hr₁₂ hr₂₃ hy1]
      exact div_nonneg (by linarith [hx.1]) hpos.le
    · push Not at hy1
      rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ hr₂₃ ⟨hy1.le, hy.trans hx.2⟩]
      exact div_le_div_of_nonneg_right (by linarith [show y ≤ x from hy]) hpos.le
  · rw [← FuzzySet.generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ hr₂₃ hx]
    exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨x, le_rfl, rfl⟩

/-- Supremum of `FuzzySet.generalTrapezoidalMembership` on `(x, ∞)` for `x ∈ [r₃, r₄]`. -/
lemma sSup_trapezoidal_Ioi_of_mem_Icc_right {r₁ r₂ r₃ r₄ x : ℝ} (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄) (hx : x ∈ Set.Icc r₃ r₄) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) =
      (r₄ - x) / (r₄ - r₃) := by
  have hpos : 0 < r₄ - r₃ := sub_pos.mpr hr₃₄
  rcases eq_or_lt_of_le hx.2 with rfl | hlt4
  · rw [sub_self, zero_div]
    exact sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
      FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄.le hy
  · apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨r₄, hlt4⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hy4 : y ≤ r₄
      · rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right
          hr₂₃ hr₃₄ ⟨hx.1.trans hy.le, hy4⟩]
        exact div_le_div_of_nonneg_right (by linarith [show x < y from hy]) hpos.le
      · rw [FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄.le (not_le.mp hy4)]
        exact div_nonneg (by linarith) hpos.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let z := min r₄ (x + (ε / 2) * (r₄ - r₃))
      have hz_gt : x < z := lt_min hlt4 (lt_add_of_pos_right x (mul_pos (half_pos hε) hpos))
      have hz_mem : z ∈ Set.Icc r₃ r₄ := ⟨hx.1.trans hz_gt.le, min_le_left _ _⟩
      have hle_sup : FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ z ≤
          sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) :=
        le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨z, hz_gt, rfl⟩
      rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right hr₂₃ hr₃₄ hz_mem] at hle_sup
      have hz_ub : z ≤ x + (ε / 2) * (r₄ - r₃) := min_le_right _ _
      have hstep : (r₄ - x) / (r₄ - r₃) - ε / 2 ≤ (r₄ - z) / (r₄ - r₃) := by
        have hrew : (r₄ - x) / (r₄ - r₃) - ε / 2 =
            (r₄ - (x + (ε / 2) * (r₄ - r₃))) / (r₄ - r₃) := by field_simp [hpos.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      linarith

/-- Closed-form cumulative $m_\lambda$-distribution `m_λ(ξ ≤ x)` for any non-degenerate trapezoidal
fuzzy variable `ξ` (`r₁ < r₂ ≤ r₃ < r₄`):
- `0` for `x ≤ r₁`,
- `λ (x - r₁) / (r₂ - r₁)` for `r₁ ≤ x ≤ r₂`,
- `λ` for `r₂ ≤ x ≤ r₃`,
- `(λ (r₄ - x) + x - r₃) / (r₄ - r₃)` for `r₃ ≤ x ≤ r₄`,
- `1` for `r₄ ≤ x`. -/
theorem parametricMeasure_Iic_trapezoidal {lam : ℝ} {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄))
    (x : ℝ) :
    Pos.parametricMeasure lam {ω | ξ ω ≤ x} = trapezoidalCDF lam r₁ r₂ r₃ r₄ x := by
  change Pos.parametricMeasure lam (ξ ⁻¹' Set.Iic x) = trapezoidalCDF lam r₁ r₂ r₃ r₄ x
  rw [hdist.parametricMeasure_apply, Set.compl_Iic, trapezoidalCDF_def]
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
  split_ifs with hx4 hx3 hx2 hx1
  · have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic x) = 1 :=
      hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, (hr₂₃.trans hr₃₄.le).trans hx4⟩
    have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) = 0 :=
      sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
        FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄.le (hx4.trans_lt hy)
    rw [hP, hPc]; ring
  · push Not at hx4
    have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic x) = 1 :=
      hmem1 ⟨r₃, ⟨hr₂₃, le_rfl⟩, hx3⟩
    have hPc := sSup_trapezoidal_Ioi_of_mem_Icc_right (r₁ := r₁) hr₂₃ hr₃₄ ⟨hx3, hx4.le⟩
    rw [hP, hPc]
    have hne : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄.ne'
    field_simp [hne]; ring
  · push Not at hx3
    have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic x) = 1 :=
      hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hx2⟩
    have hPc_r3 := sSup_trapezoidal_Ioi_of_mem_Icc_right (r₁ := r₁) hr₂₃ hr₃₄ ⟨le_rfl, hr₃₄.le⟩
    rw [div_self (sub_ne_zero.mpr hr₃₄.ne')] at hPc_r3
    have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) = 1 := by
      apply le_antisymm
      · refine csSup_le (Set.Nonempty.image _ ⟨r₃, hx3⟩) ?_
        rintro _ ⟨z, -, rfl⟩
        exact (FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ _).le_one
          (Set.mem_univ z)
      · rw [← hPc_r3]
        exact csSup_le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _)
          (Set.Nonempty.image _ ⟨r₄, hr₃₄⟩)
          (Set.image_mono fun _ hz ↦ hx3.trans hz)
    rw [hP, hPc]; ring
  · push Not at hx2
    have hP := sSup_trapezoidal_Iic_of_mem_Icc_left (r₄ := r₄) hr₁₂ hr₂₃ ⟨hx1, hx2.le⟩
    have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) = 1 :=
      hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hx2⟩
    rw [hP, hPc]; ring
  · push Not at hx1
    have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iic x) = 0 :=
      sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
        FuzzySet.generalTrapezoidalMembership_of_le_left hr₁₂ hr₂₃ (hy.trans hx1.le)
    have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ioi x) = 1 :=
      hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hx1.trans hr₁₂⟩
    rw [hP, hPc]; ring

private lemma sSup_trapezoidal_Iio_of_mem_Ioo_left {r₁ r₂ r₃ r₄ r : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ ≤ r₃) (hr : r ∈ Set.Ioo r₁ r₂) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iio r) =
      (r - r₁) / (r₂ - r₁) := by
  have hpos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨r₁, hr.1⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy1 : y ≤ r₁
    · rw [FuzzySet.generalTrapezoidalMembership_of_le_left hr₁₂ hr₂₃ hy1]
      exact div_nonneg (by linarith [hr.1]) hpos.le
    · push Not at hy1
      rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ hr₂₃
        ⟨hy1.le, hy.le.trans hr.2.le⟩]
      exact div_le_div_of_nonneg_right (by linarith [show y < r from hy]) hpos.le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let z := max r₁ (r - (ε / 2) * (r₂ - r₁))
    have hz_lt : z < r := max_lt hr.1 (sub_lt_self r (mul_pos (half_pos hε) hpos))
    have hz_mem : z ∈ Set.Icc r₁ r₂ := ⟨le_max_left _ _, hz_lt.le.trans hr.2.le⟩
    have hle_sup : FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ z ≤
        sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iio r) :=
      le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨z, hz_lt, rfl⟩
    rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_left hr₁₂ hr₂₃ hz_mem] at hle_sup
    have hz_lb : r - (ε / 2) * (r₂ - r₁) ≤ z := le_max_right _ _
    have hstep : (r - r₁) / (r₂ - r₁) - ε / 2 ≤ (z - r₁) / (r₂ - r₁) := by
      have hrew : (r - r₁) / (r₂ - r₁) - ε / 2 =
          (r - (ε / 2) * (r₂ - r₁) - r₁) / (r₂ - r₁) := by field_simp [hpos.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    linarith

private lemma sSup_trapezoidal_Ici_of_mem_Ioo_right {r₁ r₂ r₃ r₄ r : ℝ} (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄) (hr : r ∈ Set.Ioo r₃ r₄) :
    sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ici r) =
      (r₄ - r) / (r₄ - r₃) := by
  have hpos : 0 < r₄ - r₃ := sub_pos.mpr hr₃₄
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨r, le_rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy4 : y ≤ r₄
    · rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right hr₂₃ hr₃₄ ⟨hr.1.le.trans hy, hy4⟩]
      exact div_le_div_of_nonneg_right (by linarith [show r ≤ y from hy]) hpos.le
    · rw [FuzzySet.generalTrapezoidalMembership_of_gt_right hr₂₃ hr₃₄.le (not_le.mp hy4)]
      exact div_nonneg (by linarith [hr.2]) hpos.le
  · rw [← FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right (r₁ := r₁) hr₂₃ hr₃₄
      ⟨hr.1.le, hr.2.le⟩]
    exact le_csSup (bddAbove_trapezoidal_image r₁ r₂ r₃ r₄ _) ⟨r, le_rfl, rfl⟩

/-- Closed-form $m_\lambda$-expected value of **any** trapezoidal fuzzy variable
`ξ = (r₁, r₂, r₃, r₄)` (`r₁ ≤ r₂ ≤ r₃ ≤ r₄`, including degenerate triangular/interval/crisp cases)
for `lam ∈ [0, 1]`: `E_λ(ξ) = (1 - λ) * ((r₁ + r₂) / 2) + λ * ((r₃ + r₄) / 2)`. -/
theorem parametricExpectation_trapezoidal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam ξ =
      (1 - lam) * ((r₁ + r₂) / 2) + lam * ((r₃ + r₄) / 2) := by
  rw [parametricExpectation_eq_add_integral Pos h0 h1
    (pos_lt_trapezoidal_eq_zero Pos hr₁₂ hr₂₃ le_rfl hdist)
    (pos_gt_trapezoidal_eq_zero Pos hr₂₃ hr₃₄ le_rfl hdist)]
  let f : ℝ → ℝ := fun r ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}
  have hf_meas : Measurable f :=
    (Antitone.measurable fun (_ _ : ℝ) hr ↦
      Pos.parametricMeasure_mono_set h0 h1 fun _ hω ↦ hr.trans hω)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := 1) (measure_Ioc_lt_top (μ := volume)).ne
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Pos.parametricMeasure_nonneg h0 {ω | r ≤ ξ ω}],
          Pos.parametricMeasure_le_one h1 {ω | r ≤ ξ ω}⟩)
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
  have h12 : ∫ r in r₁..r₂, f r = (1 + lam) * (r₂ - r₁) / 2 := by
    rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁₂'
    · simp
    · have hcon : ∫ r in r₁..r₂, f r =
          ∫ r in r₁..r₂, (lam + (1 - lam) * ((r₂ - r) / (r₂ - r₁))) := by
        rw [intervalIntegral.integral_of_le hr₁₂'.le, intervalIntegral.integral_of_le hr₁₂'.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        change Pos.parametricMeasure lam (ξ ⁻¹' Set.Ici r) = _
        rw [hdist.parametricMeasure_apply, Set.compl_Ici]
        have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ici r) = 1 :=
          hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hr.2.le⟩
        have hPc := sSup_trapezoidal_Iio_of_mem_Ioo_left (r₄ := r₄) hr₁₂' hr₂₃ hr
        rw [hP, hPc]
        have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂'.ne'
        field_simp [hne]; ring
      rw [hcon]
      have hrewrite : (fun r : ℝ ↦ lam + (1 - lam) * ((r₂ - r) / (r₂ - r₁))) =
          fun r ↦ (lam + (1 - lam) * r₂ / (r₂ - r₁)) - ((1 - lam) / (r₂ - r₁)) * r := by
        ext r; ring
      rw [hrewrite, intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_id.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
      have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂'.ne'
      field_simp [hne]; ring
  have h23 : ∫ r in r₂..r₃, f r = lam * (r₃ - r₂) := by
    rcases eq_or_lt_of_le hr₂₃ with rfl | hr₂₃'
    · simp
    · have hcon : ∫ r in r₂..r₃, f r = ∫ _ in r₂..r₃, lam := by
        rw [intervalIntegral.integral_of_le hr₂₃'.le, intervalIntegral.integral_of_le hr₂₃'.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        change Pos.parametricMeasure lam (ξ ⁻¹' Set.Ici r) = lam
        rw [hdist.parametricMeasure_apply, Set.compl_Ici]
        have hP : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Ici r) = 1 :=
          hmem1 ⟨r₃, ⟨hr₂₃, le_rfl⟩, hr.2.le⟩
        have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iio r) = 1 :=
          hmem1 ⟨r₂, ⟨le_rfl, hr₂₃⟩, hr.1⟩
        rw [hP, hPc]; ring
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h34 : ∫ r in r₃..r₄, f r = lam * (r₄ - r₃) / 2 := by
    rcases eq_or_lt_of_le hr₃₄ with rfl | hr₃₄'
    · simp
    · have hcon : ∫ r in r₃..r₄, f r = ∫ r in r₃..r₄, lam * ((r₄ - r) / (r₄ - r₃)) := by
        rw [intervalIntegral.integral_of_le hr₃₄'.le, intervalIntegral.integral_of_le hr₃₄'.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        change Pos.parametricMeasure lam (ξ ⁻¹' Set.Ici r) = _
        rw [hdist.parametricMeasure_apply, Set.compl_Ici]
        have hP := sSup_trapezoidal_Ici_of_mem_Ioo_right (r₁ := r₁) hr₂₃ hr₃₄' hr
        have hPc : sSup (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ '' Set.Iio r) = 1 :=
          hmem1 ⟨r₃, ⟨hr₂₃, le_rfl⟩, hr.1⟩
        rw [hP, hPc]; ring
      rw [hcon]
      have hrewrite : (fun r : ℝ ↦ lam * ((r₄ - r) / (r₄ - r₃))) =
          fun r ↦ (lam * r₄ / (r₄ - r₃)) - (lam / (r₄ - r₃)) * r := by
        ext r; ring
      rw [hrewrite, intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_id.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
      have hne : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄'.ne'
      field_simp [hne]; ring
  have hsplit : ∫ r in r₁..r₄, f r =
      (∫ r in r₁..r₂, f r) + (∫ r in r₂..r₃, f r) + ∫ r in r₃..r₄, f r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int r₁ r₃) (hf_int r₃ r₄),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int r₁ r₂) (hf_int r₂ r₃)]
  change r₁ + ∫ r in r₁..r₄, f r = _
  rw [hsplit, h12, h23, h34]
  ring

/-- Credibilistic expected value (`lam = 1 / 2`) of any trapezoidal fuzzy variable:
`E_C(ξ) = (r₁ + r₂ + r₃ + r₄) / 4`. -/
theorem credibilityExpectation_trapezoidal {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    credibilityExpectation Pos ξ = (r₁ + r₂ + r₃ + r₄) / 4 := by
  rw [credibilityExpectation_eq_parametricExpectation,
    parametricExpectation_trapezoidal Pos (by norm_num) (by norm_num) hr₁₂ hr₂₃ hr₃₄ hdist]
  ring

/-- $m_\lambda$-expected value of any triangular fuzzy variable `ξ = (r₁, r₂, r₄)` (`r₁ < r₂ < r₄`
under `FuzzySet.triangularMembership`, or via `generalTrapezoidalMembership r₁ r₂ r₂ r₄`):
`E_λ(ξ) = (1 - λ) * (r₁ / 2) + r₂ / 2 + λ * (r₄ / 2)`. -/
theorem parametricExpectation_triangular {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {r₁ r₂ r₄ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₄ : r₂ < r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.triangularMembership r₁ r₂ r₄)) :
    parametricExpectation Pos lam ξ =
      (1 - lam) * (r₁ / 2) + r₂ / 2 + lam * (r₄ / 2) := by
  rw [← FuzzySet.generalTrapezoidalMembership_eq_triangularMembership hr₁₂ hr₂₄] at hdist
  rw [parametricExpectation_trapezoidal Pos h0 h1 hr₁₂.le le_rfl hr₂₄.le hdist]
  ring

end TrapezoidalCDFAndMean

end ProbabilityTheory
