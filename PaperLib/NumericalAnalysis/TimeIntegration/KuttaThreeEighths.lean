module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Kutta's Fourth-Order Three-Eighths Runge–Kutta Method and Simpson's Three-Eighths Rule

Closed 4-point Newton–Cotes (`Simpson 3/8`) unit quadrature on real Banach spaces alongside
Kutta's (1901) 4-stage fourth-order `3/8`-rule explicit Runge–Kutta tableau and its fifth-order
Banach-space local truncation error under standard Lean axioms:
1. **Simpson `3/8` quadrature (`namespace Quadrature`)**: explicit weights of
   `closedNewtonCotesRule 3`, positivity, unit weight norm, non-exactness at degree `4`, and the
   `M₄ / 12 * h ^ 5` Bochner-integral remainder bound.
2. **Kutta's `3/8`-rule tableau and step (`namespace ButcherTableau`)**: explicit tableau
   `kuttaThreeEighths`, order-4 rooted-tree conditions (`IsOrderFour`), closed-form stages and
   step, equivalence with `explicitStepNonauto` and `explicitStep`, Dahlquist polynomial,
   quadrature reduction, and one-step Lipschitz stability.
3. **Fifth-order Banach-space local error (`namespace ButcherTableau`)**: `O(h ^ 5)` discrepancy
   between stage increment and Simpson `3/8` quadrature along `y'(t) = f(t, y(t))` for `C^4`
   vector fields, full `O(h ^ 5)` local truncation error, and non-exactness on `y' = y`.

## Main declarations

- `Quadrature.closedNewtonCotesRule_three`, `Quadrature.norm_simpsonThreeEighths_sub_integral_le`
- `ButcherTableau.kuttaThreeEighths`, `ButcherTableau.kuttaThreeEighths_isOrderFour`,
  `ButcherTableau.kuttaThreeEighthsStep`, `ButcherTableau.norm_kuttaThreeEighthsStep_sub_le`
- `ButcherTableau.exists_kuttaThreeEighths_stage_quad_diff_le`,
  `ButcherTableau.exists_kuttaThreeEighthsStep_local_error_le`,
  `ButcherTableau.kuttaThreeEighthsStep_exp_error_ne_zero`

## References

* Changxin Qiu, Aaron Bendickson, Joshua Kalyanapu, Jue Yan, *Accuracy and Architecture Studies
  of Residual Neural Network solving Ordinary Differential Equations*, arXiv:2101.03583 (2021)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### Closed 4-Point Newton–Cotes (`Simpson 3/8`) Unit Quadrature Rule -/

namespace Quadrature

/-- Explicit evaluation of the `4`-point closed Newton–Cotes (`Simpson 3/8`) quadrature rule on
`[0, 1]`: nodes `![0, 1/3, 2/3, 1]` and weights `![1/8, 3/8, 3/8, 1/8]`. -/
theorem closedNewtonCotesRule_three :
    closedNewtonCotesRule 3 =
      ⟨![(0 : ℝ), 1 / 3, 2 / 3, 1], ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩ := by
  have hnodes : equidistantUnitNodes 3 = ![(0 : ℝ), 1 / 3, 2 / 3, 1] := by
    ext j; fin_cases j <;> simp [equidistantUnitNodes_apply]
  let Q : UnitRule 4 := ⟨equidistantUnitNodes 3, ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩
  have hQ : Q.IsExactOfDegree 3 := UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl <;>
      simp [Q, hnodes, UnitRule.eval_apply, Fin.sum_univ_four] <;> norm_num
  exact (eq_interpolatoryUnitRule_of_isExactOfDegree (injective_equidistantUnitNodes 3)
    hQ).symm.trans (UnitRule.ext hnodes rfl)

/-- The `ℓ¹` weight norm of the 4-point closed Newton–Cotes (`Simpson 3/8`) rule is `1`. -/
theorem weightNorm_closedNewtonCotesRule_three :
    (closedNewtonCotesRule 3).weightNorm = 1 := by
  rw [closedNewtonCotesRule_three, UnitRule.weightNorm_apply, Fin.sum_univ_four]; norm_num

/-- All four weights of the closed Newton–Cotes (`Simpson 3/8`) rule are strictly positive. -/
theorem isPositive_closedNewtonCotesRule_three : (closedNewtonCotesRule 3).IsPositive := by
  rw [closedNewtonCotesRule_three, UnitRule.isPositive_iff]; intro j; fin_cases j <;> norm_num

/-- Sharpness of cubic exactness for `closedNewtonCotesRule 3`: not exact of degree `4`. -/
theorem not_isExactOfDegree_four_closedNewtonCotesRule_three :
    ¬ (closedNewtonCotesRule 3).IsExactOfDegree 4 := by
  intro h; have h4 := h.eval_pow (k := 4) le_rfl
  rw [closedNewtonCotesRule_three, UnitRule.eval_apply, Fin.sum_univ_four] at h4; norm_num at h4

/-- Interval evaluation formula for `closedNewtonCotesRule 3` on `[t₀, t₀ + h]`. -/
theorem evalInterval_closedNewtonCotesRule_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t₀ h : ℝ) (g : ℝ → E) :
    (closedNewtonCotesRule 3).evalInterval t₀ h g = (h / 8 : ℝ) •
      (g t₀ + (3 : ℝ) • g (t₀ + h / 3) + (3 : ℝ) • g (t₀ + 2 * h / 3) + g (t₀ + h)) := by
  rw [closedNewtonCotesRule_three, UnitRule.evalInterval_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show t₀ + h * 0 = t₀ by ring, show t₀ + h * (1 / 3) = t₀ + h / 3 by ring,
    show t₀ + h * (2 / 3) = t₀ + 2 * h / 3 by ring, show t₀ + h * 1 = t₀ + h by ring]; module

/-- **Banach-space Simpson `3/8` quadrature remainder bound**: for `0 < h` and `g : ℝ → E` of
class `C^4` on `[t₀, t₀ + h]` with `‖g^{(4)}‖ ≤ M₄`, the Simpson `3/8` rule approximates
`∫ t in t₀..(t₀ + h), g t` within `M₄ / 12 * h ^ 5`. -/
theorem norm_simpsonThreeEighths_sub_integral_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ h M₄ : ℝ} (hh : 0 < h) {g : ℝ → E} (hg : ContDiffOn ℝ 4 g (Set.Icc t₀ (t₀ + h)))
    (hM₄ : ∀ s ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDerivWithin 4 g (Set.Icc t₀ (t₀ + h)) s‖ ≤ M₄) :
    ‖(h / 8 : ℝ) •
        (g t₀ + (3 : ℝ) • g (t₀ + h / 3) + (3 : ℝ) • g (t₀ + 2 * h / 3) + g (t₀ + h)) -
      ∫ t in t₀..(t₀ + h), g t‖ ≤ M₄ / 12 * h ^ 5 := by
  rw [← evalInterval_closedNewtonCotesRule_three, norm_sub_rev]
  have hbound := UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (isInUnitInterval_closedNewtonCotesRule 3) (isExactOfDegree_closedNewtonCotesRule 3) hh hg hM₄
  have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [weightNorm_closedNewtonCotesRule_three, hfac] at hbound
  exact hbound.trans_eq (by ring)

end Quadrature

/-! ### Kutta's Four-Stage Fourth-Order `3/8`-Rule Butcher Tableau and Explicit Step -/

namespace ButcherTableau

/-- Kutta's (1901) 4-stage fourth-order explicit `3/8`-rule Butcher tableau with abscissae
`![0, 1/3, 2/3, 1]` and Simpson `3/8` quadrature weights `![1/8, 3/8, 3/8, 1/8]`. -/
noncomputable def kuttaThreeEighths : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 1, 0 => 1 / 3 | 2, 0 => -1 / 3 | 2, 1 => 1
    | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | _, _ => 0
  weights := ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]
  nodes := ![(0 : ℝ), 1 / 3, 2 / 3, 1]

lemma kuttaThreeEighths_def : kuttaThreeEighths =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with
        | 1, 0 => 1 / 3 | 2, 0 => -1 / 3 | 2, 1 => 1
        | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | _, _ => 0,
      ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8], ![(0 : ℝ), 1 / 3, 2 / 3, 1]⟩ := by rfl

@[simp, grind =] lemma kuttaThreeEighths_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    kuttaThreeEighths.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [kuttaThreeEighths]

@[simp] lemma kuttaThreeEighths_matrix_one_zero : kuttaThreeEighths.matrix 1 0 = 1 / 3 := by rfl

@[simp] lemma kuttaThreeEighths_matrix_two_zero : kuttaThreeEighths.matrix 2 0 = -1 / 3 := by rfl

@[simp] lemma kuttaThreeEighths_matrix_two_one : kuttaThreeEighths.matrix 2 1 = 1 := by rfl

@[simp] lemma kuttaThreeEighths_matrix_three_zero : kuttaThreeEighths.matrix 3 0 = 1 := by rfl

@[simp] lemma kuttaThreeEighths_matrix_three_one : kuttaThreeEighths.matrix 3 1 = -1 := by rfl

@[simp] lemma kuttaThreeEighths_matrix_three_two : kuttaThreeEighths.matrix 3 2 = 1 := by rfl

@[simp] lemma kuttaThreeEighths_weights_zero : kuttaThreeEighths.weights 0 = 1 / 8 := by rfl

@[simp] lemma kuttaThreeEighths_weights_one : kuttaThreeEighths.weights 1 = 3 / 8 := by rfl

@[simp] lemma kuttaThreeEighths_weights_two : kuttaThreeEighths.weights 2 = 3 / 8 := by rfl

@[simp] lemma kuttaThreeEighths_weights_three : kuttaThreeEighths.weights 3 = 1 / 8 := by rfl

@[simp, grind =] lemma kuttaThreeEighths_nodes_zero : kuttaThreeEighths.nodes 0 = 0 := by rfl

@[simp, grind =] lemma kuttaThreeEighths_nodes_one : kuttaThreeEighths.nodes 1 = 1 / 3 := by rfl

@[simp, grind =] lemma kuttaThreeEighths_nodes_two : kuttaThreeEighths.nodes 2 = 2 / 3 := by rfl

@[simp, grind =] lemma kuttaThreeEighths_nodes_three : kuttaThreeEighths.nodes 3 = 1 := by rfl

/-- The `ℓ¹` weight norm of `kuttaThreeEighths` is `1`. -/
@[simp, grind =] theorem kuttaThreeEighths_weightNorm : kuttaThreeEighths.weightNorm = 1 := by
  rw [weightNorm_def, Fin.sum_univ_four]; norm_num

/-- Kutta's `3/8`-rule Butcher tableau is strictly lower-triangular (explicit). -/
theorem kuttaThreeEighths_isExplicit : kuttaThreeEighths.IsExplicit :=
  fun _ _ hij ↦ kuttaThreeEighths_matrix_of_le hij

/-- Kutta's `3/8`-rule Butcher tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem kuttaThreeEighths_isNodeConsistent : kuttaThreeEighths.IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i; fin_cases i <;> simp [Fin.sum_univ_four]; norm_num

/-- Kutta's `3/8`-rule Butcher tableau satisfies the order-1 condition `∑_i b_i = 1`. -/
theorem kuttaThreeEighths_isOrderOne : kuttaThreeEighths.IsOrderOne := by
  rw [isOrderOne_iff, Fin.sum_univ_four]; norm_num

/-- Kutta's `3/8`-rule Butcher tableau satisfies the classical order-2 conditions. -/
theorem kuttaThreeEighths_isOrderTwo : kuttaThreeEighths.IsOrderTwo := by
  rw [isOrderTwo_iff]; refine ⟨kuttaThreeEighths_isOrderOne, ?_⟩; rw [Fin.sum_univ_four]; norm_num

/-- Kutta's `3/8`-rule Butcher tableau satisfies the classical order-3 conditions. -/
theorem kuttaThreeEighths_isOrderThree : kuttaThreeEighths.IsOrderThree := by
  rw [isOrderThree_iff]; refine ⟨kuttaThreeEighths_isOrderTwo, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_four] <;> norm_num

/-- Kutta's `3/8` tableau satisfies all eight classical order-4 rooted-tree conditions. -/
theorem kuttaThreeEighths_isOrderFour : kuttaThreeEighths.IsOrderFour := by
  rw [isOrderFour_iff]; refine ⟨kuttaThreeEighths_isOrderThree, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_four] <;> norm_num

section ExplicitStepAlgebraic

/-- First stage derivative `k₁ = f t₀ y₀` of Kutta's `3/8` rule. -/
def kuttaThreeEighthsStage1 {E : Type*} (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) : E := f t₀ y₀

lemma kuttaThreeEighthsStage1_def {E : Type*} (f : ℝ → E → E) :
    kuttaThreeEighthsStage1 f = f := by rfl

@[simp, grind =] lemma kuttaThreeEighthsStage1_apply {E : Type*} (f : ℝ → E → E) (t₀ : ℝ)
    (y₀ : E) : kuttaThreeEighthsStage1 f t₀ y₀ = f t₀ y₀ := by rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Second stage derivative `k₂ = f (t₀ + h / 3) (y₀ + (h / 3) • k₁)` of Kutta's `3/8` rule. -/
noncomputable def kuttaThreeEighthsStage2 (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  f (t₀ + h / 3) (y₀ + (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀)

lemma kuttaThreeEighthsStage2_def (f : ℝ → E → E) (t₀ h : ℝ) : kuttaThreeEighthsStage2 f t₀ h =
    fun y₀ ↦ f (t₀ + h / 3) (y₀ + (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀) := by rfl

@[simp, grind =] lemma kuttaThreeEighthsStage2_apply (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStage2 f t₀ h y₀ =
      f (t₀ + h / 3) (y₀ + (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀) := by rfl

/-- Stage 3 `k₃ = f (t₀ + 2 * h / 3) (y₀ - (h / 3) • k₁ + h • k₂)` of Kutta's `3/8` rule. -/
noncomputable def kuttaThreeEighthsStage3 (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  f (t₀ + 2 * h / 3)
    (y₀ - (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀ + h • kuttaThreeEighthsStage2 f t₀ h y₀)

lemma kuttaThreeEighthsStage3_def (f : ℝ → E → E) (t₀ h : ℝ) : kuttaThreeEighthsStage3 f t₀ h =
    fun y₀ ↦ f (t₀ + 2 * h / 3) (y₀ - (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀ +
      h • kuttaThreeEighthsStage2 f t₀ h y₀) := by rfl

@[simp, grind =] lemma kuttaThreeEighthsStage3_apply (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStage3 f t₀ h y₀ = f (t₀ + 2 * h / 3)
      (y₀ - (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀ +
        h • kuttaThreeEighthsStage2 f t₀ h y₀) := by rfl

/-- Stage 4 `k₄ = f (t₀ + h) (y₀ + h • k₁ - h • k₂ + h • k₃)` of Kutta's `3/8` rule. -/
noncomputable def kuttaThreeEighthsStage4 (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  f (t₀ + h) (y₀ + h • kuttaThreeEighthsStage1 f t₀ y₀ -
    h • kuttaThreeEighthsStage2 f t₀ h y₀ + h • kuttaThreeEighthsStage3 f t₀ h y₀)

lemma kuttaThreeEighthsStage4_def (f : ℝ → E → E) (t₀ h : ℝ) : kuttaThreeEighthsStage4 f t₀ h =
    fun y₀ ↦ f (t₀ + h) (y₀ + h • kuttaThreeEighthsStage1 f t₀ y₀ -
      h • kuttaThreeEighthsStage2 f t₀ h y₀ + h • kuttaThreeEighthsStage3 f t₀ h y₀) := by rfl

@[simp, grind =] lemma kuttaThreeEighthsStage4_apply (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStage4 f t₀ h y₀ = f (t₀ + h) (y₀ + h • kuttaThreeEighthsStage1 f t₀ y₀ -
      h • kuttaThreeEighthsStage2 f t₀ h y₀ + h • kuttaThreeEighthsStage3 f t₀ h y₀) := by rfl

/-- Weighted stage increment `(1 / 8) • (k₁ + 3 • k₂ + 3 • k₃ + k₄)` of Kutta's `3/8` rule. -/
noncomputable def kuttaThreeEighthsIncrement (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  (1 / 8 : ℝ) • (kuttaThreeEighthsStage1 f t₀ y₀ + (3 : ℝ) • kuttaThreeEighthsStage2 f t₀ h y₀ +
    (3 : ℝ) • kuttaThreeEighthsStage3 f t₀ h y₀ + kuttaThreeEighthsStage4 f t₀ h y₀)

lemma kuttaThreeEighthsIncrement_def (f : ℝ → E → E) (t₀ h : ℝ) :
    kuttaThreeEighthsIncrement f t₀ h = fun y₀ ↦ (1 / 8 : ℝ) •
      (kuttaThreeEighthsStage1 f t₀ y₀ + (3 : ℝ) • kuttaThreeEighthsStage2 f t₀ h y₀ +
        (3 : ℝ) • kuttaThreeEighthsStage3 f t₀ h y₀ + kuttaThreeEighthsStage4 f t₀ h y₀) := by rfl

@[simp, grind =] lemma kuttaThreeEighthsIncrement_apply (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsIncrement f t₀ h y₀ = (1 / 8 : ℝ) •
      (kuttaThreeEighthsStage1 f t₀ y₀ + (3 : ℝ) • kuttaThreeEighthsStage2 f t₀ h y₀ +
        (3 : ℝ) • kuttaThreeEighthsStage3 f t₀ h y₀ + kuttaThreeEighthsStage4 f t₀ h y₀) := by rfl

/-- One step `y₀ + h • kuttaThreeEighthsIncrement f t₀ h y₀` of Kutta's `3/8` rule. -/
noncomputable def kuttaThreeEighthsStep (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  y₀ + h • kuttaThreeEighthsIncrement f t₀ h y₀

lemma kuttaThreeEighthsStep_def (f : ℝ → E → E) (t₀ h : ℝ) : kuttaThreeEighthsStep f t₀ h =
    fun y₀ ↦ y₀ + h • kuttaThreeEighthsIncrement f t₀ h y₀ := by rfl

@[simp, grind =] lemma kuttaThreeEighthsStep_apply (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStep f t₀ h y₀ = y₀ + h • kuttaThreeEighthsIncrement f t₀ h y₀ := by rfl

/-- The general non-autonomous explicit Runge–Kutta step of `kuttaThreeEighths` agrees with the
closed-form operator `kuttaThreeEighthsStep`. -/
theorem kuttaThreeEighths_explicitStepNonauto_eq (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighths.explicitStepNonauto f t₀ h y₀ = kuttaThreeEighthsStep f t₀ h y₀ := by
  have h1 : kuttaThreeEighths.explicitStagesNonauto f t₀ h y₀ 1 =
      y₀ + (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀ := by
    rw [explicitStagesNonauto_apply, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; module
  have h2 : kuttaThreeEighths.explicitStagesNonauto f t₀ h y₀ 2 =
      y₀ - (h / 3) • kuttaThreeEighthsStage1 f t₀ y₀ + h • kuttaThreeEighthsStage2 f t₀ h y₀ := by
    rw [explicitStagesNonauto_apply, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
    rw [h1, show t₀ + h * (1 / 3 : ℝ) = t₀ + h / 3 by ring]
    simp only [kuttaThreeEighthsStage1_apply]; module
  have h3 : kuttaThreeEighths.explicitStagesNonauto f t₀ h y₀ 3 =
      y₀ + h • kuttaThreeEighthsStage1 f t₀ y₀ -
        h • kuttaThreeEighthsStage2 f t₀ h y₀ + h • kuttaThreeEighthsStage3 f t₀ h y₀ := by
    rw [explicitStagesNonauto_apply, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
    rw [h1, h2, show t₀ + h * (1 / 3 : ℝ) = t₀ + h / 3 by ring,
      show t₀ + h * (2 / 3 : ℝ) = t₀ + 2 * h / 3 by ring]
    simp only [kuttaThreeEighthsStage2_apply, kuttaThreeEighthsStage1_apply]; module
  rw [explicitStepNonauto_eq_add_smul, Fin.sum_univ_four, explicitStagesNonauto_zero, h1, h2, h3]
  simp only [kuttaThreeEighths_weights_zero, kuttaThreeEighths_weights_one,
    kuttaThreeEighths_weights_two, kuttaThreeEighths_weights_three, kuttaThreeEighths_nodes_zero,
    kuttaThreeEighths_nodes_one, kuttaThreeEighths_nodes_two, kuttaThreeEighths_nodes_three]
  rw [show t₀ + h * 0 = t₀ by ring, show t₀ + h * (1 / 3) = t₀ + h / 3 by ring,
    show t₀ + h * (2 / 3) = t₀ + 2 * h / 3 by ring, show t₀ + h * 1 = t₀ + h by ring]
  simp only [kuttaThreeEighthsStep_apply, kuttaThreeEighthsIncrement_apply,
    kuttaThreeEighthsStage4_apply, kuttaThreeEighthsStage3_apply,
    kuttaThreeEighthsStage2_apply, kuttaThreeEighthsStage1_apply]; module

/-- For an autonomous vector field `F : E → E`, `kuttaThreeEighths.explicitStep` coincides with
`kuttaThreeEighthsStep (fun _ ↦ F) 0`. -/
theorem kuttaThreeEighths_explicitStep_eq (F : E → E) (h : ℝ) (y₀ : E) :
    kuttaThreeEighths.explicitStep F h y₀ = kuttaThreeEighthsStep (fun _ ↦ F) 0 h y₀ := by
  rw [← explicitStepNonauto_const kuttaThreeEighths F 0 h y₀,
    kuttaThreeEighths_explicitStepNonauto_eq]

/-- Dahlquist linear test identity for `kuttaThreeEighthsStep`: on `y' = a • y`, one step scales
`y₀` by `1 + h * a + (h * a) ^ 2 / 2 + (h * a) ^ 3 / 6 + (h * a) ^ 4 / 24`. -/
theorem kuttaThreeEighthsStep_smul (a t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStep (fun _ z ↦ a • z) t₀ h y₀ =
      (1 + h * a + (h * a) ^ 2 / 2 + (h * a) ^ 3 / 6 + (h * a) ^ 4 / 24) • y₀ := by
  simp only [kuttaThreeEighthsStep_apply, kuttaThreeEighthsIncrement_apply,
    kuttaThreeEighthsStage4_apply, kuttaThreeEighthsStage3_apply,
    kuttaThreeEighthsStage2_apply, kuttaThreeEighthsStage1_apply]; module

/-- For a state-independent vector field `(t, _) ↦ g t`, `kuttaThreeEighthsStep` reduces to the
4-point closed Newton–Cotes (`Simpson 3/8`) quadrature rule on `[t₀, t₀ + h]`. -/
theorem kuttaThreeEighthsStep_stateIndependent (g : ℝ → E) (t₀ h : ℝ) (y₀ : E) :
    kuttaThreeEighthsStep (fun t _ ↦ g t) t₀ h y₀ =
      y₀ + (Quadrature.closedNewtonCotesRule 3).evalInterval t₀ h g := by
  rw [Quadrature.evalInterval_closedNewtonCotesRule_three]
  simp only [kuttaThreeEighthsStep_apply, kuttaThreeEighthsIncrement_apply,
    kuttaThreeEighthsStage4_apply, kuttaThreeEighthsStage3_apply,
    kuttaThreeEighthsStage2_apply, kuttaThreeEighthsStage1_apply]; module

end ExplicitStepAlgebraic

/-! ### One-Step Lipschitz Stability on Real Normed Spaces -/

private lemma norm_add4_le {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

private lemma norm_smul_le_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) {v : F} {b : ℝ} (hv : ‖v‖ ≤ b) : ‖a • v‖ ≤ |a| * b :=
  (norm_smul a v).le.trans
    (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg a))

/-- One-step Lipschitz stability bound for `kuttaThreeEighthsStep` on any real normed space:
if `f` is uniformly `L`-Lipschitz in its state argument, then one step amplifies state
perturbations by at most
`1 + |h| * L + (|h| * L) ^ 2 + (|h| * L) ^ 3 / 3 + (|h| * L) ^ 4 / 24`. -/
theorem norm_kuttaThreeEighthsStep_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {L : ℝ} (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (t₀ h : ℝ) (y₁ y₂ : E) :
    ‖kuttaThreeEighthsStep f t₀ h y₁ - kuttaThreeEighthsStep f t₀ h y₂‖ ≤
      (1 + |h| * L + (|h| * L) ^ 2 + (|h| * L) ^ 3 / 3 + (|h| * L) ^ 4 / 24) * ‖y₁ - y₂‖ := by
  by_cases hy : y₁ = y₂
  · subst hy; simp
  · have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf t₀ y₁ y₂))
      (norm_sub_pos_iff.mpr hy)
    let d : ℝ := ‖y₁ - y₂‖; let z : ℝ := |h| * L
    have hd : ‖y₁ - y₂‖ ≤ d := le_rfl
    have habs3 : |h / 3| = |h| / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have habs3n : |-h / 3| = |h| / 3 := by rw [neg_div, abs_neg, habs3]
    have habs8 : |h / 8| = |h| / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    let k1₁ := kuttaThreeEighthsStage1 f t₀ y₁; let k1₂ := kuttaThreeEighthsStage1 f t₀ y₂
    let k2₁ := kuttaThreeEighthsStage2 f t₀ h y₁; let k2₂ := kuttaThreeEighthsStage2 f t₀ h y₂
    let k3₁ := kuttaThreeEighthsStage3 f t₀ h y₁; let k3₂ := kuttaThreeEighthsStage3 f t₀ h y₂
    let k4₁ := kuttaThreeEighthsStage4 f t₀ h y₁; let k4₂ := kuttaThreeEighthsStage4 f t₀ h y₂
    have hk1 : ‖k1₁ - k1₂‖ ≤ L * d := hf t₀ y₁ y₂
    have hk2 : ‖k2₁ - k2₂‖ ≤ L * (1 + z / 3) * d := by
      refine (hf _ _ _).trans ((mul_le_mul_of_nonneg_left (c := (1 + z / 3) * d) ?_ hL).trans_eq
        (by ring))
      rw [show (y₁ + (h / 3) • k1₁) - (y₂ + (h / 3) • k1₂) =
        (y₁ - y₂) + (h / 3) • (k1₁ - k1₂) by module]
      exact ((norm_add_le _ _).trans (add_le_add hd (norm_smul_le_of_le _ hk1))).trans_eq
        (by rw [habs3]; dsimp only [z]; ring)
    have hk3 : ‖k3₁ - k3₂‖ ≤ L * (1 + 4 * z / 3 + z ^ 2 / 3) * d := by
      refine (hf _ _ _).trans ((mul_le_mul_of_nonneg_left
        (c := (1 + 4 * z / 3 + z ^ 2 / 3) * d) ?_ hL).trans_eq (by ring))
      rw [show (y₁ - (h / 3) • k1₁ + h • k2₁) - (y₂ - (h / 3) • k1₂ + h • k2₂) =
        (y₁ - y₂) + (-h / 3) • (k1₁ - k1₂) + h • (k2₁ - k2₂) by module]
      exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hd (norm_smul_le_of_le _ hk1))
          (norm_smul_le_of_le _ hk2))).trans_eq (by rw [habs3n]; dsimp only [z]; ring)
    have hk4 : ‖k4₁ - k4₂‖ ≤ L * (1 + 3 * z + 5 * z ^ 2 / 3 + z ^ 3 / 3) * d := by
      refine (hf _ _ _).trans ((mul_le_mul_of_nonneg_left
        (c := (1 + 3 * z + 5 * z ^ 2 / 3 + z ^ 3 / 3) * d) ?_ hL).trans_eq (by ring))
      rw [show (y₁ + h • k1₁ - h • k2₁ + h • k3₁) - (y₂ + h • k1₂ - h • k2₂ + h • k3₂) =
        (y₁ - y₂) + h • (k1₁ - k1₂) + (-h) • (k2₁ - k2₂) + h • (k3₁ - k3₂) by module]
      exact ((norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add hd
        (norm_smul_le_of_le _ hk1)) (norm_smul_le_of_le _ hk2))
        (norm_smul_le_of_le _ hk3))).trans_eq (by rw [abs_neg]; dsimp only [z]; ring)
    have hinc : ‖(k1₁ - k1₂) + (3 : ℝ) • (k2₁ - k2₂) + (3 : ℝ) • (k3₁ - k3₂) + (k4₁ - k4₂)‖ ≤
        8 * L * (1 + z + z ^ 2 / 3 + z ^ 3 / 24) * d :=
      ((norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add hk1
        (norm_smul_le_of_le 3 hk2)) (norm_smul_le_of_le 3 hk3)) hk4)).trans_eq
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring)
    rw [show kuttaThreeEighthsStep f t₀ h y₁ - kuttaThreeEighthsStep f t₀ h y₂ =
      (y₁ - y₂) + (h / 8 : ℝ) •
        ((k1₁ - k1₂) + (3 : ℝ) • (k2₁ - k2₂) + (3 : ℝ) • (k3₁ - k3₂) + (k4₁ - k4₂)) by
      simp only [kuttaThreeEighthsStep_apply, kuttaThreeEighthsIncrement_apply,
        k1₁, k1₂, k2₁, k2₂, k3₁, k3₂, k4₁, k4₂]; module]
    exact ((norm_add_le _ _).trans (add_le_add hd (norm_smul_le_of_le _ hinc))).trans_eq
      (by rw [habs8]; dsimp only [z]; ring)

/-! ### Fifth-Order Banach-Space Local Truncation Error and Sharpness -/

private lemma exists_nonneg_upper_bound_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {φ : X → ℝ} (hφ : ContinuousOn φ K) : ∃ M ≥ 0, ∀ x ∈ K, φ x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hφ
    exact ⟨max 0 (φ x₀), le_max_left 0 _, fun x hx ↦ (hmax hx).trans (le_max_right 0 _)⟩

private lemma iteratedDeriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : StrongDual ℝ F) {k : ℕ} {g : ℝ → F} (hg : ContDiff ℝ k g) (s : ℝ) :
    iteratedDeriv k (fun t ↦ ψ (g t)) s = ψ (iteratedDeriv k g s) := by
  have h := ψ.iteratedFDeriv_comp_left (hg.contDiffAt (x := s)) le_rfl
  change (iteratedFDeriv ℝ k (ψ ∘ g) s) (fun _ ↦ 1) = ψ ((iteratedFDeriv ℝ k g s) (fun _ ↦ 1))
  rw [h]; rfl

private lemma exists_taylor_rem_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {g : ℝ → F} (hg : ContDiff ℝ (d + 1) g) (t₀ h₀ : ℝ) :
    ∃ B ≥ 0, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ h ∈ Set.Icc 0 h₀,
      ‖g (t₀ + c * h) - ∑ k ∈ Finset.range (d + 1),
          ((k.factorial : ℝ)⁻¹ * (c * h) ^ k) • iteratedDeriv k g t₀‖ ≤ B * h ^ (d + 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_upper_bound_on_compact (isCompact_Icc (a := t₀)
    (b := t₀ + h₀)) (continuous_norm.comp (hg.continuous_iteratedDeriv _ le_rfl)).continuousOn
  refine ⟨M / ((d + 1).factorial : ℝ), by positivity, fun c hc h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1; let u : ℝ := c * h
  have hu : u ∈ Set.Icc 0 h₀ := ⟨mul_nonneg hc.1 hh0, (mul_le_of_le_one_left hh0 hc.2).trans hh.2⟩
  set rem : F := g (t₀ + u) -
    ∑ k ∈ Finset.range (d + 1), ((k.factorial : ℝ)⁻¹ * u ^ k) • iteratedDeriv k g t₀
  rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
  · refine (show ‖rem‖ = 0 by
      dsimp only [rem]; rw [← hu0, add_zero, Finset.sum_range_succ']
      simp [Nat.factorial]).le.trans (by positivity)
  · have hab : t₀ < t₀ + u := by linarith
    obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_dual_vector'' ℝ rem
    let G : ℝ → ℝ := fun t ↦ ψ (g t)
    have hG_cd : ContDiff ℝ (d + 1) G := ψ.contDiff.comp hg
    have huIcc : Set.uIcc t₀ (t₀ + u) = Set.Icc t₀ (t₀ + u) := Set.uIcc_of_le hab.le
    have hG_on : ContDiffOn ℝ (d + 1) G (Set.uIcc t₀ (t₀ + u)) := hG_cd.contDiffOn
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange hab.ne hG_on.of_succ
      ((hG_on.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        (uniqueDiffOn_uIcc hab.ne)).mono Set.Ioo_subset_Icc_self)
    have hξ_Icc : ξ ∈ Set.Icc t₀ (t₀ + u) :=
      Set.Ioo_subset_Icc_self (by rwa [Set.uIoo_of_le hab.le] at hξ_mem)
    have hψ_sum : ψ (∑ k ∈ Finset.range (d + 1),
          ((k.factorial : ℝ)⁻¹ * u ^ k) • iteratedDeriv k g t₀) =
        taylorWithinEval G d (Set.uIcc t₀ (t₀ + u)) t₀ (t₀ + u) := by
      rw [taylor_within_apply, map_sum, huIcc, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : (k : WithTop ℕ∞) ≤ (d + 1 : ℕ) :=
        Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d))
      rw [map_smul, smul_eq_mul, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc hab) ((hG_cd.of_le hkd).contDiffAt) (Set.left_mem_Icc.mpr hab.le),
        iteratedDeriv_clm_comp ψ (hg.of_le hkd) t₀]
    have hξ_bound : |iteratedDerivWithin (d + 1) G (Set.uIcc t₀ (t₀ + u)) ξ| ≤ M := by
      rw [huIcc, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        hG_cd.contDiffAt hξ_Icc, iteratedDeriv_clm_comp ψ hg ξ, ← Real.norm_eq_abs]
      exact (ψ.le_opNorm _).trans ((mul_le_mul hψ_norm
        (hM ξ ⟨hξ_Icc.1, by linarith [hξ_Icc.2, hu.2]⟩) (norm_nonneg _) zero_le_one).trans
          (one_mul M).le)
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hu_pow : u ^ (d + 1) ≤ h ^ (d + 1) := by
      rw [show u = c * h from rfl, mul_pow]
      exact mul_le_of_le_one_left (pow_nonneg hh0 _) (pow_le_one₀ hc.1 hc.2)
    rw [show ‖rem‖ = |ψ rem| by
      rw [hψ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)],
      show ψ rem = G (t₀ + u) - ψ _ from map_sub ψ _ _, hψ_sum, hξ_eq, add_sub_cancel_left,
      abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_nonneg (pow_nonneg hu_pos.le _),
      mul_div_right_comm]
    gcongr

private lemma contDiff_five_of_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} (hf : ContDiff ℝ 4 (Function.uncurry f))
    (hy : ∀ t, HasDerivAt y (f t (y t)) t) : ContDiff ℝ 5 y := by
  have hdiff : Differentiable ℝ y := fun t ↦ (hy t).differentiableAt
  have hderiv : deriv y = fun t ↦ Function.uncurry f (t, y t) := funext fun t ↦ (hy t).deriv
  have hstep : ∀ {k : ℕ}, k ≤ 4 → ContDiff ℝ k y → ContDiff ℝ (k + 1 : ℕ) y := fun {k} hk hyk ↦ by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, hderiv ▸ (hf.of_le (by exact_mod_cast hk)).comp
      (contDiff_id.prodMk hyk)⟩
  exact hstep le_rfl (hstep (by omega) (hstep (by omega) (hstep (by omega)
    (hstep (by omega) (contDiff_zero.mpr hdiff.continuous)))))

private noncomputable def spatialJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (p : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma contDiff_spatialJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} (hf : ContDiff ℝ 4 (Function.uncurry f)) :
    ContDiff ℝ 3 (spatialJacobian f) := by
  let postL : (ℝ × E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compSL E (ℝ × E) E (RingHom.id ℝ) (RingHom.id ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)
  exact postL.contDiff.comp (hf.fderiv_right (m := 3) (by norm_num))

private lemma norm_spatial_quad_rem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} (hf : ContDiff ℝ 4 (Function.uncurry f)) {t : ℝ} {z δ : E} {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (spatialJacobian f) (t, z + θ • δ)‖ ≤ H) :
    ‖f t (z + δ) - f t z - spatialJacobian f (t, z) δ‖ ≤ H * ‖δ‖ ^ 2 := by
  have hF_diff : Differentiable ℝ (Function.uncurry f) :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiable one_ne_zero
  have hJ_diff : Differentiable ℝ (spatialJacobian f) :=
    ((contDiff_spatialJacobian hf).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  have hseg : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ (t, z + s • δ)) ((0 : ℝ), δ) θ :=
    fun θ ↦ (hasDerivAt_const θ t).prodMk
      ((hasDerivAt_const θ z).add ((hasDerivAt_id θ).smul_const δ) |>.congr_deriv (by simp))
  have hJ_lip : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖spatialJacobian f (t, z + θ • δ) - spatialJacobian f (t, z)‖ ≤ H * ‖δ‖ := fun θ hθ ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := spatialJacobian f ∘ fun s : ℝ ↦ (t, z + s • δ))
      (f' := fun s : ℝ ↦ fderiv ℝ (spatialJacobian f) (t, z + s • δ) (0, δ))
      (s := Set.Icc (0 : ℝ) θ) (C := H * ‖δ‖)
      (fun s _ ↦ ((hJ_diff (t, z + s • δ)).hasFDerivAt.comp_hasDerivAt s
        (hseg s)).hasDerivWithinAt)
      (fun s hs ↦ ((fderiv ℝ (spatialJacobian f) (t, z + s • δ)).le_opNorm (0, δ)).trans
        (by rw [show ‖((0 : ℝ), δ)‖ = ‖δ‖ by simp [Prod.norm_def]]
            exact mul_le_mul_of_nonneg_right (hH s (Set.Icc_subset_Icc_right hθ.2 hs))
              (norm_nonneg δ)))
      (convex_Icc 0 θ) ⟨le_rfl, hθ.1⟩ ⟨hθ.1, le_rfl⟩
    simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hθ.1] at hmv
    exact hmv.trans ((mul_le_mul_of_nonneg_left hθ.2
      (mul_nonneg hH0 (norm_nonneg δ))).trans_eq (mul_one _))
  let ψ : ℝ → E := fun θ ↦ f t (z + θ • δ) - f t z - θ • spatialJacobian f (t, z) δ
  have hψ_deriv : ∀ θ : ℝ,
      HasDerivAt ψ ((spatialJacobian f (t, z + θ • δ) - spatialJacobian f (t, z)) δ) θ :=
    fun θ ↦ by
      have h1 := (hF_diff (t, z + θ • δ)).hasFDerivAt.comp_hasDerivAt θ (hseg θ)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • spatialJacobian f (t, z) δ)
          (spatialJacobian f (t, z) δ) θ := by
        simpa using (hasDerivAt_id θ).smul_const (spatialJacobian f (t, z) δ)
      exact ((h1.sub_const (f t z)).sub h2).congr_deriv (by simp [spatialJacobian])
  have hmv_ψ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (f' := fun θ ↦ (spatialJacobian f (t, z + θ • δ) - spatialJacobian f (t, z)) δ)
    (s := Set.Icc (0 : ℝ) 1) (C := H * ‖δ‖ ^ 2) (fun θ _ ↦ (hψ_deriv θ).hasDerivWithinAt)
    (fun θ hθ ↦ ((spatialJacobian f (t, z + θ • δ) - spatialJacobian f (t, z)).le_opNorm δ).trans
      ((mul_le_mul_of_nonneg_right (hJ_lip θ hθ) (norm_nonneg δ)).trans_eq (by ring)))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [ψ] using hmv_ψ

private lemma exists_stage_expansion_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} {J₀ J₁ : E →L[ℝ] E} {t₀ h₀ B_J c C_r : ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hy_cont : Continuous y)
    (hh₀ : 0 ≤ h₀) (hBJ : 0 ≤ B_J) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hCr : 0 ≤ C_r)
    (hJ_rem : ∀ v ∈ Set.Icc 0 h₀,
      ‖spatialJacobian f (t₀ + v, y (t₀ + v)) - (J₀ + v • J₁)‖ ≤ B_J * v ^ 2)
    (u : ℝ → E) (hu_cont : Continuous u) (v₂ v₃ : E)
    (hδ_rem : ∀ h ∈ Set.Icc 0 h₀,
      ‖(u h - y (t₀ + c * h)) - ((h ^ 2) • v₂ + (h ^ 3) • v₃)‖ ≤ C_r * h ^ 4) :
    ∃ C_k ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      ‖f (t₀ + c * h) (u h) - f (t₀ + c * h) (y (t₀ + c * h)) -
        ((h ^ 2) • J₀ v₂ + (h ^ 3) • (J₀ v₃ + c • J₁ v₂))‖ ≤ C_k * h ^ 4 := by
  have hH_cont : Continuous fun p : ℝ × E ↦ ‖fderiv ℝ (spatialJacobian f) p‖ :=
    continuous_norm.comp (((contDiff_spatialJacobian hf).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv one_ne_zero)
  let δ : ℝ → E := fun h ↦ u h - y (t₀ + c * h)
  obtain ⟨H, hH, hHb⟩ := exists_nonneg_upper_bound_on_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := h₀)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (hH_cont.comp (show Continuous fun q : ℝ × ℝ ↦
      (t₀ + c * q.1, y (t₀ + c * q.1) + q.2 • δ q.1) by fun_prop)).continuousOn
  set C_δ : ℝ := ‖v₂‖ + h₀ * ‖v₃‖ + C_r * h₀ ^ 2
  set C_k : ℝ := H * C_δ ^ 2 + B_J * C_δ + ‖J₀‖ * C_r + ‖J₁ v₃‖ + h₀ * ‖J₁‖ * C_r
  refine ⟨C_k, by positivity, fun h hh ↦ ?_⟩
  set r : E := δ h - ((h ^ 2) • v₂ + (h ^ 3) • v₃)
  have hr : ‖r‖ ≤ C_r * h ^ 4 := hδ_rem h hh
  have hδ_eq : δ h = (h ^ 2) • v₂ + (h ^ 3) • v₃ + r := by simp [r]
  have hδ_norm : ‖δ h‖ ≤ C_δ * h ^ 2 := by
    rw [hδ_eq]; refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg h), abs_of_nonneg (pow_nonneg hh.1 3)]
    have h1 : h * ‖v₃‖ ≤ h₀ * ‖v₃‖ := mul_le_mul_of_nonneg_right hh.2 (norm_nonneg v₃)
    have h2 : C_r * h ^ 2 ≤ C_r * h₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) hCr
    exact (add_le_add le_rfl hr).trans ((by ring : (h ^ 2 * ‖v₂‖ + h ^ 3 * ‖v₃‖) + C_r * h ^ 4 =
      (‖v₂‖ + h * ‖v₃‖ + C_r * h ^ 2) * h ^ 2) ▸
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))
  have hch_mem : c * h ∈ Set.Icc 0 h₀ :=
    ⟨mul_nonneg hc.1 hh.1, (mul_le_of_le_one_left hh.1 hc.2).trans hh.2⟩
  let Jc : E →L[ℝ] E := spatialJacobian f (t₀ + c * h, y (t₀ + c * h))
  have hJ_c : ‖Jc - (J₀ + (c * h) • J₁)‖ ≤ B_J * h ^ 2 :=
    (hJ_rem (c * h) hch_mem).trans (mul_le_mul_of_nonneg_left
      (by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg h) (pow_le_one₀ hc.1 hc.2)) hBJ)
  set q1 : E := f (t₀ + c * h) (u h) - f (t₀ + c * h) (y (t₀ + c * h)) - Jc (δ h)
  set q2 : E := (Jc - (J₀ + (c * h) • J₁)) (δ h)
  have htotal : f (t₀ + c * h) (u h) - f (t₀ + c * h) (y (t₀ + c * h)) -
      ((h ^ 2) • J₀ v₂ + (h ^ 3) • (J₀ v₃ + c • J₁ v₂)) =
      q1 + q2 + J₀ r + (c * h ^ 4) • J₁ v₃ + (c * h) • J₁ r := by
    have hlin : (J₀ + (c * h) • J₁) (δ h) - ((h ^ 2) • J₀ v₂ + (h ^ 3) • (J₀ v₃ + c • J₁ v₂)) =
        J₀ r + (c * h ^ 4) • J₁ v₃ + (c * h) • J₁ r := by
      rw [hδ_eq]; simp only [add_apply, smul_apply, map_add, map_smul]; module
    rw [show f (t₀ + c * h) (u h) - f (t₀ + c * h) (y (t₀ + c * h)) -
      ((h ^ 2) • J₀ v₂ + (h ^ 3) • (J₀ v₃ + c • J₁ v₂)) = q1 + q2 +
        ((J₀ + (c * h) • J₁) (δ h) - ((h ^ 2) • J₀ v₂ + (h ^ 3) • (J₀ v₃ + c • J₁ v₂))) by
          simp only [q1, q2, sub_apply]; abel, hlin]; abel
  have hq1 : ‖q1‖ ≤ H * C_δ ^ 2 * h ^ 4 := by
    have hquad : ‖q1‖ ≤ H * ‖δ h‖ ^ 2 := by
      dsimp only [q1, Jc]; rw [← add_sub_cancel (y (t₀ + c * h)) (u h)]
      exact norm_spatial_quad_rem_le hf hH fun θ hθ ↦ hHb (h, θ) ⟨hh, hθ⟩
    exact hquad.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2)
      hH).trans_eq (by ring))
  have hq2 : ‖q2‖ ≤ B_J * C_δ * h ^ 4 :=
    ((Jc - (J₀ + (c * h) • J₁)).le_opNorm (δ h)).trans
      ((mul_le_mul hJ_c hδ_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hq3 : ‖J₀ r‖ ≤ ‖J₀‖ * C_r * h ^ 4 :=
    (J₀.le_opNorm r).trans ((mul_le_mul_of_nonneg_left hr (norm_nonneg J₀)).trans_eq (by ring))
  have hq4 : ‖(c * h ^ 4) • J₁ v₃‖ ≤ ‖J₁ v₃‖ * h ^ 4 :=
    (norm_smul_le_of_le _ le_rfl).trans (by
      rw [abs_of_nonneg (mul_nonneg hc.1 (pow_nonneg hh.1 4)), mul_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pow_nonneg hh.1 4) hc.2) (norm_nonneg _))
  have hq5 : ‖(c * h) • J₁ r‖ ≤ h₀ * ‖J₁‖ * C_r * h ^ 4 :=
    (norm_smul_le_of_le _ ((J₁.le_opNorm r).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg J₁)))).trans (by
        rw [abs_of_nonneg (mul_nonneg hc.1 hh.1)]
        exact (mul_le_mul_of_nonneg_right hch_mem.2 (by positivity)).trans_eq (by ring))
  rw [htotal]
  exact (((norm_add_le _ _).trans (add_le_add (norm_add4_le _ _ _ _) le_rfl)).trans
    (add_le_add (add_le_add (add_le_add (add_le_add hq1 hq2) hq3) hq4) hq5)).trans_eq
      (by simp only [C_k]; ring)

/-- **Fifth-order stage-quadrature discrepancy bound for Kutta's `3/8` rule**: if
`Function.uncurry f` is `C^4` on a real normed space `E` and `y'(t) = f(t, y(t))` everywhere,
then on `[0, h₀]` (`0 ≤ h₀`) the difference between
`h • kuttaThreeEighthsIncrement f t₀ h (y t₀)` and the Simpson `3/8` quadrature sum of
`t ↦ f t (y t)` on `[t₀, t₀ + h]` is `O(h ^ 5)`. -/
theorem exists_kuttaThreeEighths_stage_quad_diff_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {y : ℝ → E} {t₀ h₀ : ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hy : ∀ t, HasDerivAt y (f t (y t)) t)
    (hh₀ : 0 ≤ h₀) :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      ‖h • kuttaThreeEighthsIncrement f t₀ h (y t₀) - (h / 8 : ℝ) •
        (f t₀ (y t₀) + (3 : ℝ) • f (t₀ + h / 3) (y (t₀ + h / 3)) +
          (3 : ℝ) • f (t₀ + 2 * h / 3) (y (t₀ + 2 * h / 3)) +
          f (t₀ + h) (y (t₀ + h)))‖ ≤ C * h ^ 5 := by
  have hy5 : ContDiff ℝ 5 y := contDiff_five_of_ode hf hy
  let g : ℝ → E := fun t ↦ f t (y t)
  have hderiv_y : deriv y = g := funext fun t ↦ (hy t).deriv
  have hg4 : ContDiff ℝ 4 g :=
    hf.comp (contDiff_id.prodMk (hy5.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)))
  let J : ℝ → E →L[ℝ] E := fun t ↦ spatialJacobian f (t, y t)
  have hJ3 : ContDiff ℝ 3 J := (contDiff_spatialJacobian hf).comp
    (contDiff_id.prodMk (hy5.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)))
  set y₀ : E := y t₀; set y₁ : E := g t₀
  set y₂ : E := deriv g t₀; set y₃ : E := iteratedDeriv 2 g t₀
  set J₀ : E →L[ℝ] E := J t₀; set J₁ : E →L[ℝ] E := deriv J t₀
  have hy_it1 : iteratedDeriv 1 y t₀ = y₁ := by rw [iteratedDeriv_one, hderiv_y]
  have hy_it2 : iteratedDeriv 2 y t₀ = y₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_y]
  have hy_it3 : iteratedDeriv 3 y t₀ = y₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hderiv_y]
  obtain ⟨B_y, hBy0, hBy⟩ := exists_taylor_rem_bound (d := 3)
    (hy5.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)) t₀ h₀
  have hy_c : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ h ∈ Set.Icc 0 h₀,
      ‖y (t₀ + c * h) - (y₀ + (c * h) • y₁ + ((c * h) ^ 2 / 2) • y₂ +
        ((c * h) ^ 3 / 6) • y₃)‖ ≤ B_y * h ^ 4 := fun c hc h hh ↦ by
    refine (hBy c hc h hh).trans_eq' ?_; congr 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, hy_it1, hy_it2, hy_it3, Nat.factorial]; module
  obtain ⟨B_g, hBg0, hBg⟩ := exists_taylor_rem_bound (d := 2)
    (hg4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) t₀ h₀
  have hg_c : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ h ∈ Set.Icc 0 h₀,
      ‖h • (g (t₀ + c * h) - (y₁ + (c * h) • y₂ + ((c * h) ^ 2 / 2) • y₃))‖ ≤
        B_g * h ^ 4 := fun c hc h hh ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1]
    refine (mul_le_mul_of_nonneg_left ((hBg c hc h hh).trans_eq' ?_) hh.1).trans_eq (by ring)
    congr 2; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]; module
  obtain ⟨B_J, hBJ0, hBJ⟩ := exists_taylor_rem_bound (d := 1)
    (hJ3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) t₀ h₀
  have hJ_tay : ∀ u ∈ Set.Icc 0 h₀, ‖J (t₀ + u) - (J₀ + u • J₁)‖ ≤ B_J * u ^ 2 := fun u hu ↦ by
    have h1 := hBJ 1 ⟨zero_le_one, le_rfl⟩ u hu; rw [one_mul] at h1; refine h1.trans_eq' ?_
    congr 2; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]; module
  let u₂ : ℝ → E := fun h ↦ y₀ + (1 / 3 * h) • y₁
  let k₂ : ℝ → E := fun h ↦ Function.uncurry f (t₀ + 1 / 3 * h, u₂ h)
  let u₃ : ℝ → E := fun h ↦ y₀ - (1 / 3 * h) • y₁ + h • k₂ h
  let k₃ : ℝ → E := fun h ↦ Function.uncurry f (t₀ + 2 / 3 * h, u₃ h)
  let u₄ : ℝ → E := fun h ↦ y₀ + h • y₁ - h • k₂ h + h • k₃ h
  let k₄ : ℝ → E := fun h ↦ f (t₀ + 1 * h) (u₄ h)
  have hf_cont : Continuous (Function.uncurry f) := hf.continuous
  have hy_cont : Continuous y := hy5.continuous
  have hk₂_cont : Continuous k₂ := by fun_prop
  have hk₃_cont : Continuous k₃ := by fun_prop
  have hc13 : (1 / 3 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hc23 : (2 / 3 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hc1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  set v₂ : E := -(1 / 18 : ℝ) • y₂; set v₃ : E := -(1 / 162 : ℝ) • y₃
  set p₂ : E := J₀ v₃ + (1 / 3 : ℝ) • J₁ v₂
  obtain ⟨C_k2, hCk2_0, hCk2⟩ := exists_stage_expansion_bound hf hy_cont hh₀ hBJ0 hc13 hBy0
    hJ_tay u₂ (by fun_prop) v₂ v₃ fun h hh ↦ by
      rw [show (u₂ h - y (t₀ + 1 / 3 * h)) - ((h ^ 2) • v₂ + (h ^ 3) • v₃) =
        -(y (t₀ + 1 / 3 * h) - (y₀ + (1 / 3 * h) • y₁ + ((1 / 3 * h) ^ 2 / 2) • y₂ +
          ((1 / 3 * h) ^ 3 / 6) • y₃)) by simp only [u₂, v₂, v₃]; module, norm_neg]
      exact hy_c (1 / 3) hc13 h hh
  set rk2 : ℝ → E := fun h ↦ k₂ h - g (t₀ + 1 / 3 * h) - ((h ^ 2) • J₀ v₂ + (h ^ 3) • p₂)
  have hrk2_h : ∀ h ∈ Set.Icc 0 h₀, ‖h • rk2 h‖ ≤ (h₀ * C_k2) * h ^ 4 := fun h hh ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact (mul_le_mul hh.2 (hCk2 h hh) (norm_nonneg _) hh₀).trans_eq (by ring)
  set w₂ : E := (1 / 9 : ℝ) • y₂; set w₃ : E := (1 / 162 : ℝ) • y₃ + J₀ v₂
  set p₃ : E := J₀ w₃ + (2 / 3 : ℝ) • J₁ w₂; set C_r3 : ℝ := B_y + B_g + ‖p₂‖ + h₀ * C_k2
  obtain ⟨C_k3, hCk3_0, hCk3⟩ := exists_stage_expansion_bound hf hy_cont hh₀ hBJ0 hc23
    (by positivity : 0 ≤ C_r3) hJ_tay u₃ (by fun_prop) w₂ w₃ fun h hh ↦ by
      have hid : (u₃ h - y (t₀ + 2 / 3 * h)) - ((h ^ 2) • w₂ + (h ^ 3) • w₃) =
          -(y (t₀ + 2 / 3 * h) - (y₀ + (2 / 3 * h) • y₁ + ((2 / 3 * h) ^ 2 / 2) • y₂ +
            ((2 / 3 * h) ^ 3 / 6) • y₃)) +
          h • (g (t₀ + 1 / 3 * h) - (y₁ + (1 / 3 * h) • y₂ + ((1 / 3 * h) ^ 2 / 2) • y₃)) +
          (h ^ 4) • p₂ + h • rk2 h := by simp only [u₃, w₂, w₃, rk2]; module
      have hp2 : ‖(h ^ 4) • p₂‖ ≤ ‖p₂‖ * h ^ 4 := (norm_smul_le_of_le _ le_rfl).trans_eq
        (by rw [abs_of_nonneg (pow_nonneg hh.1 4), mul_comm])
      rw [hid]; exact ((norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add
        ((norm_neg _).le.trans (hy_c (2 / 3) hc23 h hh)) (hg_c (1 / 3) hc13 h hh)) hp2)
        (hrk2_h h hh))).trans_eq (by simp only [C_r3]; ring)
  set rk3 : ℝ → E := fun h ↦ k₃ h - g (t₀ + 2 / 3 * h) - ((h ^ 2) • J₀ w₂ + (h ^ 3) • p₃)
  have hrk3_h : ∀ h ∈ Set.Icc 0 h₀, ‖h • rk3 h‖ ≤ (h₀ * C_k3) * h ^ 4 := fun h hh ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact (mul_le_mul hh.2 (hCk3 h hh) (norm_nonneg _) hh₀).trans_eq (by ring)
  set z₂ : E := -(1 / 6 : ℝ) • y₂; set z₃ : E := J₀ w₂ - J₀ v₂
  set C_r4 : ℝ := B_y + B_g + B_g + ‖p₂‖ + ‖p₃‖ + h₀ * C_k2 + h₀ * C_k3
  obtain ⟨C_k4, hCk4_0, hCk4⟩ := exists_stage_expansion_bound hf hy_cont hh₀ hBJ0 hc1
    (by positivity : 0 ≤ C_r4) hJ_tay u₄ (by fun_prop) z₂ z₃ fun h hh ↦ by
      set ry3 : E := y (t₀ + 1 * h) - (y₀ + (1 * h) • y₁ + ((1 * h) ^ 2 / 2) • y₂ +
        ((1 * h) ^ 3 / 6) • y₃)
      set rg1 : E := g (t₀ + 1 / 3 * h) - (y₁ + (1 / 3 * h) • y₂ + ((1 / 3 * h) ^ 2 / 2) • y₃)
      set rg2 : E := g (t₀ + 2 / 3 * h) - (y₁ + (2 / 3 * h) • y₂ + ((2 / 3 * h) ^ 2 / 2) • y₃)
      have hid : (u₄ h - y (t₀ + 1 * h)) - ((h ^ 2) • z₂ + (h ^ 3) • z₃) =
          ((-ry3 + -(h • rg1) + h • rg2 + (-h ^ 4) • p₂) + (h ^ 4) • p₃ +
            -(h • rk2 h) + h • rk3 h) := by
        simp only [u₄, z₂, z₃, ry3, rg1, rg2, rk2, rk3]; module
      have hp2 : ‖(-h ^ 4) • p₂‖ ≤ ‖p₂‖ * h ^ 4 := (norm_smul_le_of_le _ le_rfl).trans_eq
        (by rw [abs_neg, abs_of_nonneg (pow_nonneg hh.1 4), mul_comm])
      have hp3 : ‖(h ^ 4) • p₃‖ ≤ ‖p₃‖ * h ^ 4 := (norm_smul_le_of_le _ le_rfl).trans_eq
        (by rw [abs_of_nonneg (pow_nonneg hh.1 4), mul_comm])
      rw [hid]; exact (((norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add
        (norm_add4_le _ _ _ _) le_rfl) le_rfl) le_rfl)).trans (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add ((norm_neg _).le.trans (hy_c 1 hc1 h hh))
          ((norm_neg _).le.trans (hg_c (1 / 3) hc13 h hh))) (hg_c (2 / 3) hc23 h hh)) hp2) hp3)
        ((norm_neg _).le.trans (hrk2_h h hh))) (hrk3_h h hh))).trans_eq
          (by simp only [C_r4]; ring)
  set rk4 : ℝ → E :=
    fun h ↦ k₄ h - g (t₀ + 1 * h) - ((h ^ 2) • J₀ z₂ + (h ^ 3) • (J₀ z₃ + (1 : ℝ) • J₁ z₂))
  refine ⟨(3 * C_k2 + 3 * C_k3 + C_k4) / 8, by positivity, fun h hh ↦ ?_⟩
  have hcancel : (3 : ℝ) • ((h ^ 2) • J₀ v₂ + (h ^ 3) • p₂) +
      (3 : ℝ) • ((h ^ 2) • J₀ w₂ + (h ^ 3) • p₃) +
      ((h ^ 2) • J₀ z₂ + (h ^ 3) • (J₀ z₃ + (1 : ℝ) • J₁ z₂)) = 0 := by
    simp only [p₂, p₃, v₂, v₃, w₂, w₃, z₂, z₃, map_add, map_sub, map_smul]; module
  have hst_eq : kuttaThreeEighthsIncrement f t₀ h (y t₀) =
      (1 / 8 : ℝ) • (y₁ + (3 : ℝ) • k₂ h + (3 : ℝ) • k₃ h + k₄ h) := by
    simp only [kuttaThreeEighthsIncrement_apply, kuttaThreeEighthsStage4_apply,
      kuttaThreeEighthsStage3_apply, kuttaThreeEighthsStage2_apply, kuttaThreeEighthsStage1_apply,
      k₂, k₃, k₄, u₂, u₃, u₄, y₀, y₁, g, Function.uncurry_apply_pair]
    rw [show h / 3 = 1 / 3 * h by ring, show 2 * h / 3 = 2 / 3 * h by ring, one_mul]
  have hcomb : h • kuttaThreeEighthsIncrement f t₀ h (y t₀) -
      (h / 8 : ℝ) • (f t₀ (y t₀) + (3 : ℝ) • f (t₀ + h / 3) (y (t₀ + h / 3)) +
        (3 : ℝ) • f (t₀ + 2 * h / 3) (y (t₀ + 2 * h / 3)) + f (t₀ + h) (y (t₀ + h))) =
      (h / 8 : ℝ) • ((3 : ℝ) • rk2 h + (3 : ℝ) • rk3 h + rk4 h) := by
    have h3sum : (3 : ℝ) • (k₂ h - g (t₀ + 1 / 3 * h)) +
        (3 : ℝ) • (k₃ h - g (t₀ + 2 / 3 * h)) + (k₄ h - g (t₀ + 1 * h)) =
        ((3 : ℝ) • ((h ^ 2) • J₀ v₂ + (h ^ 3) • p₂) +
          (3 : ℝ) • ((h ^ 2) • J₀ w₂ + (h ^ 3) • p₃) +
          ((h ^ 2) • J₀ z₂ + (h ^ 3) • (J₀ z₃ + (1 : ℝ) • J₁ z₂))) +
        ((3 : ℝ) • rk2 h + (3 : ℝ) • rk3 h + rk4 h) := by simp only [rk2, rk3, rk4]; module
    rw [hcancel, zero_add] at h3sum; rw [hst_eq, ← h3sum]
    simp only [y₁, g, show t₀ + h / 3 = t₀ + 1 / 3 * h by ring,
      show t₀ + 2 * h / 3 = t₀ + 2 / 3 * h by ring, one_mul]; module
  have hrem_norm : ‖(3 : ℝ) • rk2 h + (3 : ℝ) • rk3 h + rk4 h‖ ≤
      (3 * C_k2 + 3 * C_k3 + C_k4) * h ^ 4 :=
    (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (norm_smul_le_of_le 3 (hCk2 h hh))
        (norm_smul_le_of_le 3 (hCk3 h hh))) (hCk4 h hh))).trans_eq
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring)
  rw [hcomb]
  exact (norm_smul_le_of_le _ hrem_norm).trans_eq
    (by rw [abs_of_nonneg (div_nonneg hh.1 (by norm_num))]; ring)

/-- **Fifth-order Banach-space local truncation error of Kutta's `3/8`-rule method**: if
`Function.uncurry f` is `C^4` on a real Banach space `E` and `y : ℝ → E` solves
`y'(t) = f(t, y(t))`, then on any compact step interval `[0, h₀]` (`0 ≤ h₀`) there exists `C ≥ 0`
such that `‖kuttaThreeEighthsStep f t₀ h (y t₀) - y (t₀ + h)‖ ≤ C * h ^ 5`. -/
theorem exists_kuttaThreeEighthsStep_local_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {y : ℝ → E} {t₀ h₀ : ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hy : ∀ t, HasDerivAt y (f t (y t)) t)
    (hh₀ : 0 ≤ h₀) :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      ‖kuttaThreeEighthsStep f t₀ h (y t₀) - y (t₀ + h)‖ ≤ C * h ^ 5 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_kuttaThreeEighths_stage_quad_diff_le hf hy hh₀
  have hy5 : ContDiff ℝ 5 y := contDiff_five_of_ode hf hy
  let g : ℝ → E := fun t ↦ f t (y t)
  have hg4 : ContDiff ℝ 4 g :=
    hf.comp (contDiff_id.prodMk (hy5.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)))
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_nonneg_upper_bound_on_compact
    (isCompact_Icc (a := t₀) (b := t₀ + h₀))
    (continuous_norm.comp (hg4.continuous_iteratedDeriv 4 le_rfl)).continuousOn
  refine ⟨C₁ + M₄ / 12, by positivity, fun h hh ↦ ?_⟩
  rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
  · simp [kuttaThreeEighthsStep_apply]
  · let qSum : E := (h / 8 : ℝ) •
      (g t₀ + (3 : ℝ) • g (t₀ + h / 3) + (3 : ℝ) • g (t₀ + 2 * h / 3) + g (t₀ + h))
    have hftc : ∫ t in t₀..(t₀ + h), g t = y (t₀ + h) - y t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hy t)
        (hg4.continuous.intervalIntegrable _ _)
    have hquad : ‖qSum - ∫ t in t₀..(t₀ + h), g t‖ ≤ M₄ / 12 * h ^ 5 :=
      Quadrature.norm_simpsonThreeEighths_sub_integral_le hh_pos hg4.contDiffOn fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
          hg4.contDiffAt hs]
        exact hM₄ s ⟨hs.1, by linarith [hs.2, hh.2]⟩
    rw [show kuttaThreeEighthsStep f t₀ h (y t₀) - y (t₀ + h) =
      (h • kuttaThreeEighthsIncrement f t₀ h (y t₀) - qSum) +
      (qSum - ∫ t in t₀..(t₀ + h), g t) by rw [hftc, kuttaThreeEighthsStep_apply]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (hC₁ h hh) hquad)).trans_eq (by ring)

/-- Sharpness witness for fourth-order accuracy of `kuttaThreeEighthsStep`: on the scalar ODE
`y' = y` with `y(0) = 1` and step size `h = 1`, `kuttaThreeEighthsStep` evaluates to `65 / 24`,
which is strictly less than `Real.exp 1`. -/
theorem kuttaThreeEighthsStep_exp_error_ne_zero :
    kuttaThreeEighthsStep (fun _ (y : ℝ) ↦ y) 0 1 1 ≠ Real.exp 1 := by
  have hstep : kuttaThreeEighthsStep (fun _ (y : ℝ) ↦ y) 0 1 1 = 65 / 24 := by
    have hsmul := kuttaThreeEighthsStep_smul (E := ℝ) 1 0 1 1
    simp only [smul_eq_mul, one_mul, mul_one] at hsmul; rw [hsmul]; norm_num
  have hexp : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; exact hsum
  rw [hstep]; linarith

end ButcherTableau
