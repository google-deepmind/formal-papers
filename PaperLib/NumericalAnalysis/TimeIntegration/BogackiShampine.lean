module

public import PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta

/-!
# Bogacki–Shampine 3(2) Embedded Runge–Kutta Pair

This module defines the classical 4-stage explicit Bogacki–Shampine 3(2) embedded Runge–Kutta
Butcher tableau `NumericalAnalysis.bogackiShampineTableau` (Bogacki and Shampine, 1989) on top of
`EmbeddedButcherTableau 4` and establishes its structural, order, First-Same-As-Last (FSAL), and
explicit-stage evaluation properties under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.bogackiShampineTableau`: the 4-stage explicit Bogacki–Shampine 3(2) embedded
  Runge–Kutta Butcher tableau with nodes `c = (0, 1/2, 3/4, 1)`, primary third-order weights
  `b = (2/9, 1/3, 4/9, 0)`, and embedded second-order weights `b̂ = (7/24, 1/4, 1/3, 1/8)`.
- `NumericalAnalysis.bogackiShampineTableau_isExplicit`,
  `NumericalAnalysis.bogackiShampineTableau_isNodeConsistent`,
  `NumericalAnalysis.bogackiShampineTableau_isStifflyAccurate`: explicitness, node consistency,
  and stiff accuracy (the First-Same-As-Last property).
- `NumericalAnalysis.bogackiShampineTableau_isOrderOne`,
  `NumericalAnalysis.bogackiShampineTableau_isOrderTwo`,
  `NumericalAnalysis.bogackiShampineTableau_isOrderThree`,
  `NumericalAnalysis.bogackiShampineTableau_embedded_isOrderOne`,
  `NumericalAnalysis.bogackiShampineTableau_embedded_isOrderTwo`,
  `NumericalAnalysis.not_bogackiShampineTableau_embedded_isOrderThree`: exact third-order primary
  Butcher accuracy and strict second-order embedded Butcher accuracy.
- `NumericalAnalysis.bogackiShampineTableau_explicitStages_one`,
  `NumericalAnalysis.bogackiShampineTableau_explicitStages_two`,
  `NumericalAnalysis.bogackiShampineTableau_explicitStages_three`,
  `NumericalAnalysis.bogackiShampineTableau_stageOut_apply`,
  `NumericalAnalysis.bogackiShampineTableau_embeddedStageOut_apply`,
  `NumericalAnalysis.bogackiShampineTableau_errorEstimate_apply`,
  `NumericalAnalysis.bogackiShampineTableau_fsal_stage_eq_stageOut`: closed-form stage equations,
  primary and embedded readouts, embedded local error estimator, and autonomous FSAL stage reuse.

## Formalization notes

None.

## References

* Akhilesh Gogikar, *Adaptive Runge-Kutta Step Control Buys Training Loss, Not Generalization:
  An Honest Compute-Matched Study of RK-Adam Optimizers*, arXiv:2607.14516 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Bogacki–Shampine 3(2) Embedded Butcher Tableau -/

/-- The 4-stage explicit Bogacki–Shampine 3(2) embedded Runge–Kutta Butcher tableau
with nodes `c = (0, 1/2, 3/4, 1)`, third-order primary weights `b = (2/9, 1/3, 4/9, 0)`,
and second-order embedded weights `b̂ = (7/24, 1/4, 1/3, 1/8)`. -/
noncomputable def bogackiShampineTableau : EmbeddedButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 => 1 / 2
    | 2, 1 => 3 / 4
    | 3, 0 => 2 / 9
    | 3, 1 => 1 / 3
    | 3, 2 => 4 / 9
    | _, _ => 0
  weights := fun i ↦
    match i.val with
    | 0 => 2 / 9
    | 1 => 1 / 3
    | 2 => 4 / 9
    | _ => 0
  nodes := fun i ↦
    match i.val with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 3 / 4
    | _ => 1
  embeddedWeights := fun i ↦
    match i.val with
    | 0 => 7 / 24
    | 1 => 1 / 4
    | 2 => 1 / 3
    | _ => 1 / 8

/-- Upper-triangular entries `i ≤ j` of `bogackiShampineTableau.matrix` vanish. -/
@[simp, grind =]
lemma bogackiShampineTableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    bogackiShampineTableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [bogackiShampineTableau]

@[simp, grind =]
lemma bogackiShampineTableau_matrix_one_zero :
    bogackiShampineTableau.matrix 1 0 = 1 / 2 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_matrix_two_zero :
    bogackiShampineTableau.matrix 2 0 = 0 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_matrix_two_one :
    bogackiShampineTableau.matrix 2 1 = 3 / 4 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_matrix_three_zero :
    bogackiShampineTableau.matrix 3 0 = 2 / 9 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_matrix_three_one :
    bogackiShampineTableau.matrix 3 1 = 1 / 3 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_matrix_three_two :
    bogackiShampineTableau.matrix 3 2 = 4 / 9 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_weights_zero :
    bogackiShampineTableau.weights 0 = 2 / 9 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_weights_one :
    bogackiShampineTableau.weights 1 = 1 / 3 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_weights_two :
    bogackiShampineTableau.weights 2 = 4 / 9 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_weights_three :
    bogackiShampineTableau.weights 3 = 0 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_nodes_zero :
    bogackiShampineTableau.nodes 0 = 0 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_nodes_one :
    bogackiShampineTableau.nodes 1 = 1 / 2 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_nodes_two :
    bogackiShampineTableau.nodes 2 = 3 / 4 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_nodes_three :
    bogackiShampineTableau.nodes 3 = 1 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_embeddedWeights_zero :
    bogackiShampineTableau.embeddedWeights 0 = 7 / 24 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_embeddedWeights_one :
    bogackiShampineTableau.embeddedWeights 1 = 1 / 4 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_embeddedWeights_two :
    bogackiShampineTableau.embeddedWeights 2 = 1 / 3 := by rfl

@[simp, grind =]
lemma bogackiShampineTableau_embeddedWeights_three :
    bogackiShampineTableau.embeddedWeights 3 = 1 / 8 := by rfl

/-! ### Explicitness, Node Consistency, Stiff Accuracy (FSAL), and Butcher Order -/

/-- The Bogacki–Shampine 3(2) tableau is explicit (`a_{i,j} = 0` for `i ≤ j`). -/
theorem bogackiShampineTableau_isExplicit : bogackiShampineTableau.IsExplicit :=
  fun _ _ hij ↦ bogackiShampineTableau_matrix_of_le hij

/-- The Bogacki–Shampine 3(2) tableau is node-consistent (`∑_j a_{i,j} = c_i`). -/
theorem bogackiShampineTableau_isNodeConsistent : bogackiShampineTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [bogackiShampineTableau]

/-- The Bogacki–Shampine 3(2) tableau is stiffly accurate (First-Same-As-Last): the final row
of its Butcher matrix coincides with its primary weight vector `b`. -/
theorem bogackiShampineTableau_isStifflyAccurate : bogackiShampineTableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- The primary Bogacki–Shampine tableau satisfies the order-1 Butcher condition (`∑ b_i = 1`). -/
theorem bogackiShampineTableau_isOrderOne : bogackiShampineTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
  norm_num

/-- The primary Bogacki–Shampine tableau satisfies the order-2 Butcher conditions. -/
theorem bogackiShampineTableau_isOrderTwo : bogackiShampineTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num

/-- The primary Bogacki–Shampine tableau satisfies all four order-3 Butcher conditions
(`∑ b_i = 1`, `∑ b_i c_i = 1/2`, `∑ b_i c_i^2 = 1/3`, `∑ b_i a_{i,j} c_j = 1/6`). -/
theorem bogackiShampineTableau_isOrderThree : bogackiShampineTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num

/-- The embedded Bogacki–Shampine tableau (`b̂ = (7/24, 1/4, 1/3, 1/8)`) satisfies the order-1
Butcher condition (`∑ b̂_i = 1`). -/
theorem bogackiShampineTableau_embedded_isOrderOne :
    bogackiShampineTableau.embeddedTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
  norm_num

/-- The embedded Bogacki–Shampine tableau (`b̂ = (7/24, 1/4, 1/3, 1/8)`) satisfies the order-2
Butcher conditions (`∑ b̂_i = 1`, `∑ b̂_i c_i = 1/2`). -/
theorem bogackiShampineTableau_embedded_isOrderTwo :
    bogackiShampineTableau.embeddedTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num

/-- The embedded Bogacki–Shampine tableau is strictly second-order and violates the order-3
Butcher conditions (`∑ b̂_i c_i^2 = 3/8 ≠ 1/3`). -/
theorem not_bogackiShampineTableau_embedded_isOrderThree :
    ¬ bogackiShampineTableau.embeddedTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num

/-! ### Explicit Stages, Readouts, Error Estimator, and Autonomous FSAL Reuse -/

section StageFormulas

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Primary third-order readout of `bogackiShampineTableau` for an arbitrary stage tuple `Y`. -/
theorem bogackiShampineTableau_stageOut_apply (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin 4 → E) :
    bogackiShampineTableau.stageOut f h y₀ Y =
      y₀ + h • ((2 / 9 : ℝ) • f (Y 0) + (1 / 3 : ℝ) • f (Y 1) + (4 / 9 : ℝ) • f (Y 2)) := by
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, bogackiShampineTableau_weights_zero,
    bogackiShampineTableau_weights_one, bogackiShampineTableau_weights_two,
    bogackiShampineTableau_weights_three, zero_smul, add_zero]

/-- Embedded second-order readout of `bogackiShampineTableau` for an arbitrary stage tuple `Y`. -/
theorem bogackiShampineTableau_embeddedStageOut_apply (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin 4 → E) :
    bogackiShampineTableau.embeddedStageOut f h y₀ Y =
      y₀ + h • ((7 / 24 : ℝ) • f (Y 0) + (1 / 4 : ℝ) • f (Y 1) +
        (1 / 3 : ℝ) • f (Y 2) + (1 / 8 : ℝ) • f (Y 3)) := by
  rw [EmbeddedButcherTableau.embeddedStageOut_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, bogackiShampineTableau_embeddedWeights_zero,
    bogackiShampineTableau_embeddedWeights_one, bogackiShampineTableau_embeddedWeights_two,
    bogackiShampineTableau_embeddedWeights_three]

/-- Closed-form local error estimator `ŷ₁ - y₁` of `bogackiShampineTableau` for any stage tuple
`Y`: `h • ((5/72) f(Y 0) - (1/12) f(Y 1) - (1/9) f(Y 2) + (1/8) f(Y 3))`. -/
theorem bogackiShampineTableau_errorEstimate_apply (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin 4 → E) :
    bogackiShampineTableau.errorEstimate f h y₀ Y =
      h • ((5 / 72 : ℝ) • f (Y 0) - (1 / 12 : ℝ) • f (Y 1) -
        (1 / 9 : ℝ) • f (Y 2) + (1 / 8 : ℝ) • f (Y 3)) := by
  rw [EmbeddedButcherTableau.errorEstimate_apply,
    bogackiShampineTableau_embeddedStageOut_apply,
    bogackiShampineTableau_stageOut_apply]
  module

/-- Explicit stage `Y 1` of `bogackiShampineTableau.explicitStages f h y₀`. -/
theorem bogackiShampineTableau_explicitStages_one (f : E → E) (h : ℝ) (y₀ : E) :
    bogackiShampineTableau.explicitStages f h y₀ 1 = y₀ + (1 / 2 * h) • f y₀ := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, show (0 : Fin 4).val < (1 : Fin 4).val by decide, ite_true,
    show ¬ ((1 : Fin 4).val < (1 : Fin 4).val) by decide,
    show ¬ ((2 : Fin 4).val < (1 : Fin 4).val) by decide,
    show ¬ ((3 : Fin 4).val < (1 : Fin 4).val) by decide, ite_false,
    bogackiShampineTableau_matrix_one_zero, ButcherTableau.explicitStages_zero]
  module

/-- Explicit stage `Y 2` of `bogackiShampineTableau.explicitStages f h y₀`. -/
theorem bogackiShampineTableau_explicitStages_two (f : E → E) (h : ℝ) (y₀ : E) :
    bogackiShampineTableau.explicitStages f h y₀ 2 =
      y₀ + (3 / 4 * h) • f (y₀ + (1 / 2 * h) • f y₀) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, show (0 : Fin 4).val < (2 : Fin 4).val by decide,
    show (1 : Fin 4).val < (2 : Fin 4).val by decide, ite_true,
    show ¬ ((2 : Fin 4).val < (2 : Fin 4).val) by decide,
    show ¬ ((3 : Fin 4).val < (2 : Fin 4).val) by decide, ite_false,
    bogackiShampineTableau_matrix_two_zero, bogackiShampineTableau_matrix_two_one,
    bogackiShampineTableau_explicitStages_one, zero_smul]
  module

/-- **First-Same-As-Last (FSAL) stage identity for `bogackiShampineTableau`**:
for any autonomous vector field `f : E → E`, step size `h : ℝ`, and state `y₀ : E`,
the final explicit stage `Y 3` coincides identically with the primary third-order readout
`stageOut f h y₀ Y`, so `f (Y 3)` equals the first stage evaluation at the post-step point. -/
theorem bogackiShampineTableau_fsal_stage_eq_stageOut (f : E → E) (h : ℝ) (y₀ : E) :
    bogackiShampineTableau.explicitStages f h y₀ 3 =
      bogackiShampineTableau.stageOut f h y₀ (bogackiShampineTableau.explicitStages f h y₀) := by
  have hSA := bogackiShampineTableau.stageOut_eq_last_of_isStageSolution
    bogackiShampineTableau_isStifflyAccurate
    (bogackiShampineTableau.isStageSolution_explicitStages
      bogackiShampineTableau_isExplicit f h y₀)
  exact hSA.symm

/-- Explicit stage `Y 3` of `bogackiShampineTableau.explicitStages f h y₀` expanded in terms of
the first three stage evaluations `f (Y 0)`, `f (Y 1)`, and `f (Y 2)`. -/
theorem bogackiShampineTableau_explicitStages_three (f : E → E) (h : ℝ) (y₀ : E) :
    let Y := bogackiShampineTableau.explicitStages f h y₀
    Y 3 = y₀ + h • ((2 / 9 : ℝ) • f (Y 0) + (1 / 3 : ℝ) • f (Y 1) + (4 / 9 : ℝ) • f (Y 2)) := by
  dsimp only
  rw [bogackiShampineTableau_fsal_stage_eq_stageOut, bogackiShampineTableau_stageOut_apply]

end StageFormulas

end NumericalAnalysis
