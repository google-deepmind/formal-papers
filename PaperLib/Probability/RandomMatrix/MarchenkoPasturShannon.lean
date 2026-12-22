module

public import PaperLib.Probability.SpikedSampleCovariance.ShannonTransform

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Evaluation of the Marchenko–Pastur Shannon Transform

This module extends `PaperLib.Probability.SpikedSampleCovariance.ShannonTransform` with the
auxiliary radical quantity
`δ(γ, s) = (√(s (1 + √γ)² + 1) - √(s (1 - √γ)² + 1))² / 4`
(`ProbabilityTheory.marchenkoPasturDelta`) and expresses the Marchenko–Pastur Shannon transform
`ProbabilityTheory.marchenkoPasturShannonTransform γ s`
(`∫ x, Real.log (1 + s * x) ∂marchenkoPasturMeasure γ`) directly in terms of `δ(γ, s)` for all
`γ ≥ 0` and `s ≥ 0`:
`marchenkoPasturShannonTransform γ s =`
`log (1 + s - δ(γ, s)) + γ⁻¹ * log (1 + γ * s - δ(γ, s)) - δ(γ, s) / (γ * s)`
(`ProbabilityTheory.marchenkoPasturShannonTransform_eq_closedForm`), together with algebraic
identities, positivity bounds, and concrete evaluations at `γ = 0` and `(γ, s) = (1, 1)` under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.marchenkoPasturDelta`, `ProbabilityTheory.marchenkoPasturDelta_def`,
  `ProbabilityTheory.marchenkoPasturDelta_eq_tulinoVerduAux`,
  `ProbabilityTheory.marchenkoPasturDelta_zero_left`,
  `ProbabilityTheory.marchenkoPasturDelta_zero_right`,
  `ProbabilityTheory.marchenkoPasturDelta_nonneg`,
  `ProbabilityTheory.mul_add_one_marchenkoPasturEdges`,
  `ProbabilityTheory.marchenkoPasturDelta_eq_sub_sqrt`,
  `ProbabilityTheory.marchenkoPasturDelta_eq_two_mul_div`,
  `ProbabilityTheory.marchenkoPasturDelta_pos`,
  `ProbabilityTheory.marchenkoPasturDelta_quad_eq`,
  `ProbabilityTheory.marchenkoPasturDelta_le_right`,
  `ProbabilityTheory.marchenkoPasturDelta_le_mul`,
  `ProbabilityTheory.marchenkoPasturDelta_lt_right`,
  `ProbabilityTheory.marchenkoPasturDelta_lt_mul`,
  `ProbabilityTheory.one_add_sub_marchenkoPasturDelta_pos`,
  `ProbabilityTheory.one_add_mul_sub_marchenkoPasturDelta_pos`: auxiliary radical quantity
  `δ(γ, s)`, bridge to `tulinoVerduAux`, and algebraic/positivity properties.
- `ProbabilityTheory.marchenkoPasturShannonClosedForm`,
  `ProbabilityTheory.marchenkoPasturShannonClosedForm_def`,
  `ProbabilityTheory.marchenkoPasturShannonClosedForm_zero_right`,
  `ProbabilityTheory.marchenkoPasturShannonClosedForm_zero_left`,
  `ProbabilityTheory.mul_marchenkoPasturShannonClosedForm`: closed-form formula in terms of
  `δ(γ, s)`.
- `ProbabilityTheory.marchenkoPasturShannonTransform_eq_closedForm`,
  `ProbabilityTheory.mul_marchenkoPasturShannonTransform`,
  `ProbabilityTheory.marchenkoPasturDelta_one_one`,
  `ProbabilityTheory.marchenkoPasturShannonTransform_zero_left`,
  `ProbabilityTheory.marchenkoPasturShannonTransform_one_one`: equality with
  `marchenkoPasturShannonTransform γ s` for all `0 ≤ γ` and `0 ≤ s` and concrete evaluations.

## References

* Raaz Dwivedi, Chandan Singh, Bin Yu, Martin J. Wainwright, *Revisiting minimum description
  length complexity in overparameterized models*, arXiv:2006.10189 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ProbabilityTheory

section Delta

/-- Auxiliary radical quantity `δ(γ, s) = (√(s (1 + √γ)² + 1) - √(s (1 - √γ)² + 1))² / 4`
appearing in the closed-form Shannon transform of the Marchenko–Pastur distribution. -/
noncomputable def marchenkoPasturDelta (γ s : ℝ) : ℝ :=
  (Real.sqrt (s * (1 + Real.sqrt γ) ^ 2 + 1) -
    Real.sqrt (s * (1 - Real.sqrt γ) ^ 2 + 1)) ^ 2 / 4

/-- Definitional formula for `marchenkoPasturDelta`. -/
theorem marchenkoPasturDelta_def (γ s : ℝ) :
    marchenkoPasturDelta γ s =
      (Real.sqrt (s * (1 + Real.sqrt γ) ^ 2 + 1) -
        Real.sqrt (s * (1 - Real.sqrt γ) ^ 2 + 1)) ^ 2 / 4 := (rfl)

/-- Bridge between `marchenkoPasturDelta γ s` and `tulinoVerduAux (γ * s) γ⁻¹` for `0 < γ`. -/
theorem marchenkoPasturDelta_eq_tulinoVerduAux {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    marchenkoPasturDelta γ s = tulinoVerduAux (γ * s) γ⁻¹ / 4 := by
  rw [marchenkoPasturDelta_def, tulinoVerduAux_def]
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have h1 : γ * s * (1 + Real.sqrt γ⁻¹) ^ 2 + 1 = s * (1 + Real.sqrt γ) ^ 2 + 1 := by
    rw [Real.sqrt_inv]
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  have h2 : γ * s * (1 - Real.sqrt γ⁻¹) ^ 2 + 1 = s * (1 - Real.sqrt γ) ^ 2 + 1 := by
    rw [Real.sqrt_inv]
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  rw [h1, h2]

/-- At `γ = 0`, the auxiliary quantity `marchenkoPasturDelta 0 s` vanishes identically. -/
@[simp, grind =] theorem marchenkoPasturDelta_zero_left (s : ℝ) :
    marchenkoPasturDelta 0 s = 0 := by
  simp [marchenkoPasturDelta_def]

/-- At `s = 0`, the auxiliary quantity `marchenkoPasturDelta γ 0` vanishes identically. -/
@[simp, grind =] theorem marchenkoPasturDelta_zero_right (γ : ℝ) :
    marchenkoPasturDelta γ 0 = 0 := by
  simp [marchenkoPasturDelta_def]

/-- The auxiliary quantity `marchenkoPasturDelta γ s` is nonnegative for all `γ, s : ℝ`. -/
theorem marchenkoPasturDelta_nonneg (γ s : ℝ) : 0 ≤ marchenkoPasturDelta γ s := by
  rw [marchenkoPasturDelta_def]
  positivity

/-- Expansion of the edge product `(s a_-(γ) + 1) (s a_+(γ) + 1)` for `0 ≤ γ`. -/
theorem mul_add_one_marchenkoPasturEdges {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    (s * marchenkoPasturLowerEdge γ + 1) * (s * marchenkoPasturUpperEdge γ + 1) =
      1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2 := by
  rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ
  have h1 : (1 - Real.sqrt γ) ^ 2 * (1 + Real.sqrt γ) ^ 2 = (1 - γ) ^ 2 := by
    calc (1 - Real.sqrt γ) ^ 2 * (1 + Real.sqrt γ) ^ 2
        = ((1 - Real.sqrt γ) * (1 + Real.sqrt γ)) ^ 2 := by ring
      _ = (1 - Real.sqrt γ ^ 2) ^ 2 := by ring
      _ = (1 - γ) ^ 2 := by rw [hsq]
  have h2 : (1 - Real.sqrt γ) ^ 2 + (1 + Real.sqrt γ) ^ 2 = 2 * (1 + γ) := by nlinarith [hsq]
  calc (s * (1 - Real.sqrt γ) ^ 2 + 1) * (s * (1 + Real.sqrt γ) ^ 2 + 1)
      = s ^ 2 * ((1 - Real.sqrt γ) ^ 2 * (1 + Real.sqrt γ) ^ 2) +
          s * ((1 - Real.sqrt γ) ^ 2 + (1 + Real.sqrt γ) ^ 2) + 1 := by ring
    _ = 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2 := by rw [h1, h2]; ring

private theorem mpRadicand_pos {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    0 < 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2 := by
  have : 0 ≤ 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2 := by positivity
  linarith

/-- Single-radical form of `marchenkoPasturDelta γ s` for `0 ≤ γ` and `0 ≤ s`. -/
theorem marchenkoPasturDelta_eq_sub_sqrt {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    marchenkoPasturDelta γ s =
      (s * (1 + γ) + 1 -
        Real.sqrt ((s * marchenkoPasturLowerEdge γ + 1) *
          (s * marchenkoPasturUpperEdge γ + 1))) / 2 := by
  have ha : 0 ≤ s * (1 + Real.sqrt γ) ^ 2 + 1 := by positivity
  have hb : 0 ≤ s * (1 - Real.sqrt γ) ^ 2 + 1 := by positivity
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ
  rw [marchenkoPasturDelta_def, marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
  have hmul :
      Real.sqrt (s * (1 + Real.sqrt γ) ^ 2 + 1) * Real.sqrt (s * (1 - Real.sqrt γ) ^ 2 + 1) =
        Real.sqrt ((s * (1 - Real.sqrt γ) ^ 2 + 1) * (s * (1 + Real.sqrt γ) ^ 2 + 1)) := by
    rw [← Real.sqrt_mul ha, mul_comm]
  have hsub :
      (Real.sqrt (s * (1 + Real.sqrt γ) ^ 2 + 1) -
          Real.sqrt (s * (1 - Real.sqrt γ) ^ 2 + 1)) ^ 2 =
        (s * (1 + Real.sqrt γ) ^ 2 + 1) + (s * (1 - Real.sqrt γ) ^ 2 + 1) -
          2 * (Real.sqrt (s * (1 + Real.sqrt γ) ^ 2 + 1) *
            Real.sqrt (s * (1 - Real.sqrt γ) ^ 2 + 1)) := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  rw [hsub, hmul]
  have hsum :
      (s * (1 + Real.sqrt γ) ^ 2 + 1) + (s * (1 - Real.sqrt γ) ^ 2 + 1) =
        2 * (s * (1 + γ) + 1) := by
    nlinarith [hsq]
  linarith

/-- Rationalized form of `marchenkoPasturDelta γ s` for `0 ≤ γ` and `0 ≤ s`. -/
theorem marchenkoPasturDelta_eq_two_mul_div {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    marchenkoPasturDelta γ s =
      2 * γ * s ^ 2 /
        (s * (1 + γ) + 1 +
          Real.sqrt ((s * marchenkoPasturLowerEdge γ + 1) *
            (s * marchenkoPasturUpperEdge γ + 1))) := by
  rw [marchenkoPasturDelta_eq_sub_sqrt hγ hs, mul_add_one_marchenkoPasturEdges hγ]
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hR_pos : 0 < R := mpRadicand_pos hγ hs
  have hden_pos : 0 < s * (1 + γ) + 1 + Real.sqrt R := by
    have : 0 ≤ s * (1 + γ) := by positivity
    linarith [Real.sqrt_nonneg R]
  rw [div_eq_div_iff two_ne_zero hden_pos.ne']
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
  nlinarith [hsq]

/-- For `0 < γ` and `0 < s`, `marchenkoPasturDelta γ s` is strictly positive. -/
theorem marchenkoPasturDelta_pos {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    0 < marchenkoPasturDelta γ s := by
  rw [marchenkoPasturDelta_eq_two_mul_div hγ.le hs.le]
  have hden : 0 < s * (1 + γ) + 1 +
      Real.sqrt ((s * marchenkoPasturLowerEdge γ + 1) * (s * marchenkoPasturUpperEdge γ + 1)) := by
    have : 0 ≤ s * (1 + γ) := by positivity
    linarith [Real.sqrt_nonneg
      ((s * marchenkoPasturLowerEdge γ + 1) * (s * marchenkoPasturUpperEdge γ + 1))]
  exact div_pos (by positivity) hden

/-- Quadratic equation `δ² - (1 + s + γ s) δ + γ s² = 0` satisfied by `marchenkoPasturDelta`. -/
theorem marchenkoPasturDelta_quad_eq {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    (marchenkoPasturDelta γ s) ^ 2 - (1 + s + γ * s) * marchenkoPasturDelta γ s +
      γ * s ^ 2 = 0 := by
  have hδ := marchenkoPasturDelta_eq_sub_sqrt hγ hs
  rw [mul_add_one_marchenkoPasturEdges hγ] at hδ
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt (mpRadicand_pos hγ hs).le
  have hlin : 2 * marchenkoPasturDelta γ s - (s * (1 + γ) + 1) = -Real.sqrt R := by linarith
  have hquad : (2 * marchenkoPasturDelta γ s - (s * (1 + γ) + 1)) ^ 2 = R := by
    rw [hlin, neg_sq, hsq]
  nlinarith [hquad]

/-- For `0 ≤ γ` and `0 ≤ s`, `marchenkoPasturDelta γ s ≤ s`. -/
theorem marchenkoPasturDelta_le_right {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    marchenkoPasturDelta γ s ≤ s := by
  rw [marchenkoPasturDelta_eq_sub_sqrt hγ hs, mul_add_one_marchenkoPasturEdges hγ]
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hcmp : (1 - (1 - γ) * s) ^ 2 ≤ R := by
    dsimp [R]
    nlinarith
  have hrt : 1 - (1 - γ) * s ≤ Real.sqrt R :=
    (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hcmp)
  linarith

/-- For `0 ≤ γ` and `0 ≤ s`, `marchenkoPasturDelta γ s ≤ γ * s`. -/
theorem marchenkoPasturDelta_le_mul {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    marchenkoPasturDelta γ s ≤ γ * s := by
  rw [marchenkoPasturDelta_eq_sub_sqrt hγ hs, mul_add_one_marchenkoPasturEdges hγ]
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hcmp : (1 - (γ - 1) * s) ^ 2 ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg hγ hs]
  have hrt : 1 - (γ - 1) * s ≤ Real.sqrt R :=
    (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hcmp)
  linarith

/-- For `0 ≤ γ` and `0 < s`, `marchenkoPasturDelta γ s < s`. -/
theorem marchenkoPasturDelta_lt_right {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 < s) :
    marchenkoPasturDelta γ s < s := by
  rw [marchenkoPasturDelta_eq_sub_sqrt hγ hs.le, mul_add_one_marchenkoPasturEdges hγ]
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hcmp : (1 - (1 - γ) * s) ^ 2 < R := by
    dsimp [R]
    nlinarith
  have hrt : 1 - (1 - γ) * s < Real.sqrt R :=
    (le_abs_self _).trans_lt <|
      (Real.sqrt_sq_eq_abs _).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hcmp)
  linarith

/-- For `0 < γ` and `0 < s`, `marchenkoPasturDelta γ s < γ * s`. -/
theorem marchenkoPasturDelta_lt_mul {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    marchenkoPasturDelta γ s < γ * s := by
  rw [marchenkoPasturDelta_eq_sub_sqrt hγ.le hs.le, mul_add_one_marchenkoPasturEdges hγ.le]
  set R := 1 + 2 * (1 + γ) * s + (1 - γ) ^ 2 * s ^ 2
  have hcmp : (1 - (γ - 1) * s) ^ 2 < R := by
    dsimp [R]
    nlinarith [mul_pos hγ hs]
  have hrt : 1 - (γ - 1) * s < Real.sqrt R :=
    (le_abs_self _).trans_lt <|
      (Real.sqrt_sq_eq_abs _).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hcmp)
  linarith

/-- For `0 ≤ γ` and `0 ≤ s`, the first logarithmic argument `1 + s - δ(γ, s)` is positive. -/
theorem one_add_sub_marchenkoPasturDelta_pos {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    0 < 1 + s - marchenkoPasturDelta γ s := by
  linarith [marchenkoPasturDelta_le_right hγ hs]

/-- For `0 ≤ γ` and `0 ≤ s`, the second logarithmic argument `1 + γ s - δ(γ, s)` is positive. -/
theorem one_add_mul_sub_marchenkoPasturDelta_pos {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    0 < 1 + γ * s - marchenkoPasturDelta γ s := by
  linarith [marchenkoPasturDelta_le_mul hγ hs]

end Delta

section ClosedForm

/-- Closed-form algebraic expression for the Marchenko–Pastur Shannon transform:
`log (1 + s - δ(γ, s)) + γ⁻¹ log (1 + γ s - δ(γ, s)) - δ(γ, s) / (γ s)`. -/
noncomputable def marchenkoPasturShannonClosedForm (γ s : ℝ) : ℝ :=
  Real.log (1 + s - marchenkoPasturDelta γ s) +
    γ⁻¹ * Real.log (1 + γ * s - marchenkoPasturDelta γ s) -
    marchenkoPasturDelta γ s / (γ * s)

/-- Definitional formula for `marchenkoPasturShannonClosedForm`. -/
theorem marchenkoPasturShannonClosedForm_def (γ s : ℝ) :
    marchenkoPasturShannonClosedForm γ s =
      Real.log (1 + s - marchenkoPasturDelta γ s) +
        γ⁻¹ * Real.log (1 + γ * s - marchenkoPasturDelta γ s) -
        marchenkoPasturDelta γ s / (γ * s) := (rfl)

/-- At `s = 0`, `marchenkoPasturShannonClosedForm γ 0` vanishes identically. -/
@[simp, grind =] theorem marchenkoPasturShannonClosedForm_zero_right (γ : ℝ) :
    marchenkoPasturShannonClosedForm γ 0 = 0 := by
  simp [marchenkoPasturShannonClosedForm_def]

/-- At `γ = 0`, `marchenkoPasturShannonClosedForm 0 s` reduces to `log (1 + s)`. -/
@[simp, grind =] theorem marchenkoPasturShannonClosedForm_zero_left (s : ℝ) :
    marchenkoPasturShannonClosedForm 0 s = Real.log (1 + s) := by
  simp [marchenkoPasturShannonClosedForm_def]

/-- Scaled identity for `γ * marchenkoPasturShannonClosedForm γ s` when `0 < γ`. -/
theorem mul_marchenkoPasturShannonClosedForm {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    γ * marchenkoPasturShannonClosedForm γ s =
      γ * Real.log (1 + s - marchenkoPasturDelta γ s) +
        Real.log (1 + γ * s - marchenkoPasturDelta γ s) -
        marchenkoPasturDelta γ s / s := by
  rw [marchenkoPasturShannonClosedForm_def]
  have hγ0 : γ ≠ 0 := hγ.ne'
  by_cases hs : s = 0
  · subst hs; simp
  · field_simp [hγ0, hs]

/-- **Closed-form Marchenko–Pastur Shannon transform**: for all `0 ≤ γ` and `0 ≤ s`,
`marchenkoPasturShannonTransform γ s = marchenkoPasturShannonClosedForm γ s`. -/
theorem marchenkoPasturShannonTransform_eq_closedForm {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    marchenkoPasturShannonTransform γ s = marchenkoPasturShannonClosedForm γ s := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [marchenkoPasturShannonTransform_def, marchenkoPasturMeasure_zero, integral_dirac,
      marchenkoPasturShannonClosedForm_zero_left, mul_one]
  · rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · have hinv : (γ⁻¹)⁻¹ = γ := inv_inv γ
      have htv := marchenkoPasturShannonTransform_inv_eq (inv_pos.mpr hγ_pos) hs_pos
      rw [hinv] at htv
      have hδ : tulinoVerduAux (s / γ⁻¹) γ⁻¹ / 4 = marchenkoPasturDelta γ s := by
        rw [div_inv_eq_mul, mul_comm s γ, marchenkoPasturDelta_eq_tulinoVerduAux hγ_pos s]
      rw [htv, marchenkoPasturShannonClosedForm_def]
      have h1 : 1 + s / γ⁻¹ - tulinoVerduAux (s / γ⁻¹) γ⁻¹ / 4 =
          1 + γ * s - marchenkoPasturDelta γ s := by
        rw [hδ, div_inv_eq_mul, mul_comm s γ]
      have h2 : 1 + s - tulinoVerduAux (s / γ⁻¹) γ⁻¹ / 4 =
          1 + s - marchenkoPasturDelta γ s := by
        rw [hδ]
      have h3 : γ⁻¹ / (4 * s) * tulinoVerduAux (s / γ⁻¹) γ⁻¹ =
          marchenkoPasturDelta γ s / (γ * s) := by
        calc γ⁻¹ / (4 * s) * tulinoVerduAux (s / γ⁻¹) γ⁻¹
            = (tulinoVerduAux (s / γ⁻¹) γ⁻¹ / 4) / (γ * s) := by
                field_simp [hγ_pos.ne', hs_pos.ne']
          _ = marchenkoPasturDelta γ s / (γ * s) := by rw [hδ]
      rw [h1, h2, h3]
      ring

/-- Scaled closed form of `γ * marchenkoPasturShannonTransform γ s` for `0 < γ` and `0 ≤ s`. -/
theorem mul_marchenkoPasturShannonTransform {γ s : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) :
    γ * marchenkoPasturShannonTransform γ s =
      γ * Real.log (1 + s - marchenkoPasturDelta γ s) +
        Real.log (1 + γ * s - marchenkoPasturDelta γ s) -
        marchenkoPasturDelta γ s / s := by
  rw [marchenkoPasturShannonTransform_eq_closedForm hγ.le hs,
    mul_marchenkoPasturShannonClosedForm hγ s]

/-- Concrete evaluation `marchenkoPasturDelta 1 1 = (3 - √5) / 2`. -/
theorem marchenkoPasturDelta_one_one : marchenkoPasturDelta 1 1 = (3 - Real.sqrt 5) / 2 := by
  rw [marchenkoPasturDelta_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num
  nlinarith [h5]

/-- Concrete evaluation at the degenerate limit `γ = 0`:
`marchenkoPasturShannonTransform 0 s = log (1 + s)` for `0 ≤ s`. -/
theorem marchenkoPasturShannonTransform_zero_left {s : ℝ} (hs : 0 ≤ s) :
    marchenkoPasturShannonTransform 0 s = Real.log (1 + s) := by
  rw [marchenkoPasturShannonTransform_eq_closedForm le_rfl hs,
    marchenkoPasturShannonClosedForm_zero_left]

/-- Concrete non-vacuous evaluation at `(γ, s) = (1, 1)`:
`marchenkoPasturShannonTransform 1 1 = 2 * log ((1 + √5) / 2) - (3 - √5) / 2`. -/
theorem marchenkoPasturShannonTransform_one_one :
    marchenkoPasturShannonTransform 1 1 =
      2 * Real.log ((1 + Real.sqrt 5) / 2) - (3 - Real.sqrt 5) / 2 := by
  rw [marchenkoPasturShannonTransform_eq_closedForm zero_le_one zero_le_one,
    marchenkoPasturShannonClosedForm_def, marchenkoPasturDelta_one_one]
  ring_nf

end ClosedForm

end ProbabilityTheory
