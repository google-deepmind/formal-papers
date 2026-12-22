module

public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Polynomial

/-!
# Embedded Runge–Kutta Pairs, Zero-Node Extensions, and Gauss–Legendre Error Estimation

Under standard Lean axioms, this module develops embedded Runge–Kutta Butcher tableaus
`EmbeddedButcherTableau`, local truncation defect comparisons, the classical Heun–Euler 2(1) pair
`heunEulerTableau`, canonical `c₀ = 0` embedded extensions `ButcherTableau.extendWithZeroNode`
(including first-same-as-last stage reuse under stiff accuracy and Vandermonde existence and
uniqueness of order-`s` embedded weights), and linear-autonomous stage uniqueness, diagonal Padé
`(4, 4)` stability, and exact embedded error estimation for the 4-stage order-8 Gauss–Legendre
collocation scheme `ButcherTableau.gaussCollocation 3`.

## Main declarations

- `EmbeddedButcherTableau`, `EmbeddedButcherTableau.embeddedTableau`,
  `EmbeddedButcherTableau.embeddedStageOut`, `EmbeddedButcherTableau.errorEstimate`,
  `EmbeddedButcherTableau.errorEstimate_eq_smul_sum`,
  `EmbeddedButcherTableau.errorEstimate_zero_step`,
  `EmbeddedButcherTableau.errorEstimate_eq_defect_sub`,
  `EmbeddedButcherTableau.abs_norm_sub_le_norm_errorEstimate`,
  `EmbeddedButcherTableau.norm_errorEstimate_le_of_localError`: embedded Runge–Kutta tableaus,
  embedded readouts, error estimators, and local truncation defect bounds.
- `heunEulerTableau`, `heunEulerTableau_isOrderTwo`, `heunEulerTableau_embedded_isOrderOne`,
  `not_heunEulerTableau_embedded_isOrderTwo`, `heunEulerTableau_errorEstimate_explicitStages`:
  classical explicit Heun–Euler 2(1) embedded pair and closed-form stage error estimator.
- `ButcherTableau.extendWithZeroNode`, `ButcherTableau.extendWithZeroNode_isNodeConsistent_iff`,
  `ButcherTableau.extendWithZeroNode_isExplicit_iff`,
  `ButcherTableau.extendWithZeroNode_stage_zero_eq`,
  `ButcherTableau.extendWithZeroNode_isStageSolution_iff`,
  `ButcherTableau.extendWithZeroNode_stageOut_eq`,
  `ButcherTableau.extendWithZeroNode_errorEstimate_eq`,
  `ButcherTableau.extendWithZeroNode_fsal_stage_reuse`,
  `ButcherTableau.HasQuadratureOrderUpTo`,
  `ButcherTableau.existsUnique_embeddedWeights_hasQuadratureOrderUpTo`,
  `ButcherTableau.not_embedded_hasQuadratureOrderUpTo_succ_of_ne_zero`: canonical `(s + 1)`-stage
  extension prepending `c₀ = 0`, stiffly accurate FSAL reuse, Vandermonde order-`s` embedded
  weights, and the order-`s + 1` obstruction for `γ₀ ≠ 0`.
- `eq_of_isStageSolution_gaussCollocation_linear_nonpos`, `pade44Numer`,
  `pade44Numer_pos_of_nonneg`, `existsUnique_gaussCollocation_three_linear_nonpos`,
  `gaussCollocation_three_stageOut_linear_nonpos`,
  `gaussCollocation_three_extended_errorEstimate_linear_nonpos`,
  `exists_gaussCollocation_three_extended_errorEstimate_witness`: stage uniqueness on dissipative
  linear scalar equations for all `(M + 1)`-stage Gauss–Legendre collocation schemes, diagonal
  Padé `(4, 4)` stability of 4-stage Gauss–Legendre, and exact `O(u^5)` embedded error formula.

## References

* Jakob Harzer, Jochem De Schutter, Moritz Diehl, *Integration Error Regularization in Direct
  Optimal Control using Embedded Runge Kutta Methods*, arXiv:2503.12621 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### Embedded Runge–Kutta Tableaus and Local Truncation Comparisons -/

/-- An `s`-stage embedded Runge–Kutta Butcher tableau `(A, b, b̂, c)` extending `ButcherTableau s`
with an embedded quadrature weight vector `embeddedWeights` for local error estimation. -/
@[ext]
structure EmbeddedButcherTableau (s : ℕ) extends ButcherTableau s where
  /-- The `s`-component embedded quadrature weight vector `b̂ = (b̂_i)`. -/
  embeddedWeights : Fin s → ℝ

namespace EmbeddedButcherTableau

section BasicOperations

variable {s : ℕ}

/-- The companion `s`-stage `ButcherTableau` obtained by replacing `T.weights` with
`T.embeddedWeights`. -/
def embeddedTableau (T : EmbeddedButcherTableau s) : ButcherTableau s :=
  ⟨T.matrix, T.embeddedWeights, T.nodes⟩

/-- Definitional unfolding of `EmbeddedButcherTableau.embeddedTableau`. -/
lemma embeddedTableau_def (T : EmbeddedButcherTableau s) :
    T.embeddedTableau = ⟨T.matrix, T.embeddedWeights, T.nodes⟩ := rfl

/-- Coefficient matrix of `T.embeddedTableau`. -/
@[simp, grind =] lemma embeddedTableau_matrix (T : EmbeddedButcherTableau s) :
    T.embeddedTableau.matrix = T.matrix := rfl

/-- Quadrature weights of `T.embeddedTableau`. -/
@[simp, grind =] lemma embeddedTableau_weights (T : EmbeddedButcherTableau s) :
    T.embeddedTableau.weights = T.embeddedWeights := rfl

/-- Stage abscissae of `T.embeddedTableau`. -/
@[simp, grind =] lemma embeddedTableau_nodes (T : EmbeddedButcherTableau s) :
    T.embeddedTableau.nodes = T.nodes := rfl

section Monoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The embedded Runge–Kutta stage readout `y₀ + h • ∑_i b̂_i • f(Y_i)`. -/
def embeddedStageOut (T : EmbeddedButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : E :=
  T.embeddedTableau.stageOut f h y₀ Y

/-- Definitional unfolding of `EmbeddedButcherTableau.embeddedStageOut`. -/
lemma embeddedStageOut_def (T : EmbeddedButcherTableau s) (f : E → E) (h : ℝ) :
    T.embeddedStageOut f h = fun y₀ Y ↦ T.embeddedTableau.stageOut f h y₀ Y := rfl

/-- Evaluation formula for `EmbeddedButcherTableau.embeddedStageOut`. -/
@[simp, grind =] lemma embeddedStageOut_apply (T : EmbeddedButcherTableau s) (f : E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.embeddedStageOut f h y₀ Y = y₀ + h • ∑ i : Fin s, T.embeddedWeights i • f (Y i) := rfl

end Monoid

section Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The embedded Runge–Kutta local error estimator
`T.embeddedStageOut f h y₀ Y - T.stageOut f h y₀ Y`. -/
def errorEstimate (T : EmbeddedButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : E :=
  T.embeddedStageOut f h y₀ Y - T.stageOut f h y₀ Y

/-- Definitional unfolding of `EmbeddedButcherTableau.errorEstimate`. -/
lemma errorEstimate_def (T : EmbeddedButcherTableau s) (f : E → E) (h : ℝ) :
    T.errorEstimate f h = fun y₀ Y ↦ T.embeddedStageOut f h y₀ Y - T.stageOut f h y₀ Y := rfl

/-- Evaluation formula for `EmbeddedButcherTableau.errorEstimate`. -/
@[simp, grind =] lemma errorEstimate_apply (T : EmbeddedButcherTableau s) (f : E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.errorEstimate f h y₀ Y = T.embeddedStageOut f h y₀ Y - T.stageOut f h y₀ Y := rfl

/-- Expansion of `T.errorEstimate f h y₀ Y` as `h • ∑_i (b̂_i - b_i) • f(Y_i)`. -/
theorem errorEstimate_eq_smul_sum (T : EmbeddedButcherTableau s) (f : E → E) (h : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    T.errorEstimate f h y₀ Y =
      h • ∑ i : Fin s, (T.embeddedWeights i - T.weights i) • f (Y i) := by
  rw [errorEstimate_apply, embeddedStageOut_apply, ButcherTableau.stageOut_apply,
    add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (T.embeddedWeights i) (T.weights i) (f (Y i))).symm

/-- At zero step size `h = 0`, `T.errorEstimate f 0 y₀ Y` vanishes identically. -/
@[grind =] lemma errorEstimate_zero_step (T : EmbeddedButcherTableau s) (f : E → E)
    (y₀ : E) (Y : Fin s → E) :
    T.errorEstimate f 0 y₀ Y = 0 := by
  rw [errorEstimate_eq_smul_sum, zero_smul]

/-- Decomposition of the embedded error estimator as the difference between the embedded and
primary local truncation defects relative to any reference evolution `φ`. -/
theorem errorEstimate_eq_defect_sub (T : EmbeddedButcherTableau s) (f : E → E)
    (φ : ℝ → E → E) (Y : ℝ → E → Fin s → E) (h : ℝ) (y₀ : E) :
    T.errorEstimate f h y₀ (Y h y₀) =
      localTruncationDefect (fun τ y ↦ T.embeddedStageOut f τ y (Y τ y)) φ h y₀ -
        localTruncationDefect (fun τ y ↦ T.stageOut f τ y (Y τ y)) φ h y₀ := by
  simp only [errorEstimate_apply, localTruncationDefect_apply]
  abel

end Group

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reverse-triangle local error comparison: the discrepancy between the embedded and primary
local truncation defect norms is bounded above by `‖T.errorEstimate f h y₀ (Y h y₀)‖`. -/
theorem abs_norm_sub_le_norm_errorEstimate (T : EmbeddedButcherTableau s) (f : E → E)
    (φ : ℝ → E → E) (Y : ℝ → E → Fin s → E) (h : ℝ) (y₀ : E) :
    |‖localTruncationDefect (fun τ y ↦ T.embeddedStageOut f τ y (Y τ y)) φ h y₀‖ -
        ‖localTruncationDefect (fun τ y ↦ T.stageOut f τ y (Y τ y)) φ h y₀‖| ≤
      ‖T.errorEstimate f h y₀ (Y h y₀)‖ := by
  rw [errorEstimate_eq_defect_sub T f φ Y h y₀]
  exact abs_norm_sub_norm_le _ _

/-- Upper bound on the embedded error estimator norm from local truncation defect bounds on the
embedded and primary methods. -/
theorem norm_errorEstimate_le_of_localError (T : EmbeddedButcherTableau s) (f : E → E)
    (φ : ℝ → E → E) (Y : ℝ → E → Fin s → E) {h ε_hat ε : ℝ} (y₀ : E)
    (hhat : ‖localTruncationDefect (fun τ y ↦ T.embeddedStageOut f τ y (Y τ y)) φ h y₀‖ ≤ ε_hat)
    (hmain : ‖localTruncationDefect (fun τ y ↦ T.stageOut f τ y (Y τ y)) φ h y₀‖ ≤ ε) :
    ‖T.errorEstimate f h y₀ (Y h y₀)‖ ≤ ε_hat + ε := by
  rw [errorEstimate_eq_defect_sub T f φ Y h y₀]
  exact (norm_sub_le _ _).trans (add_le_add hhat hmain)

end Normed

end BasicOperations

end EmbeddedButcherTableau

/-! ### Classical Heun–Euler 2(1) Embedded Pair -/

section HeunEulerPair

/-- The classical 2-stage Heun–Euler 2(1) embedded Runge–Kutta pair combining `heunTableau` with
the forward-Euler embedded weight vector `![1, 0]`. -/
noncomputable def heunEulerTableau : EmbeddedButcherTableau 2 where
  toButcherTableau := heunTableau
  embeddedWeights := ![1, 0]

/-- Definitional unfolding of `heunEulerTableau`. -/
lemma heunEulerTableau_def : heunEulerTableau = ⟨heunTableau, ![1, 0]⟩ := rfl

/-- Underlying primary `ButcherTableau` of `heunEulerTableau`. -/
@[simp, grind =] lemma heunEulerTableau_toButcherTableau :
    heunEulerTableau.toButcherTableau = heunTableau := rfl

/-- First embedded weight `b̂₀ = 1` of `heunEulerTableau`. -/
@[simp, grind =] lemma heunEulerTableau_embeddedWeights_zero :
    heunEulerTableau.embeddedWeights 0 = 1 := rfl

/-- Second embedded weight `b̂₁ = 0` of `heunEulerTableau`. -/
@[simp, grind =] lemma heunEulerTableau_embeddedWeights_one :
    heunEulerTableau.embeddedWeights 1 = 0 := rfl

/-- The primary method of `heunEulerTableau` satisfies the order-2 Butcher conditions. -/
theorem heunEulerTableau_isOrderTwo : heunEulerTableau.IsOrderTwo :=
  heunTableau_isOrderTwo

/-- The embedded method of `heunEulerTableau` satisfies the order-1 Butcher condition. -/
theorem heunEulerTableau_embedded_isOrderOne :
    heunEulerTableau.embeddedTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  simp

/-- The embedded method of `heunEulerTableau` does not satisfy the order-2 Butcher conditions. -/
theorem not_heunEulerTableau_embedded_isOrderTwo :
    ¬ heunEulerTableau.embeddedTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, Fin.sum_univ_two]
  norm_num

/-- Closed-form explicit stage error estimator for `heunEulerTableau` over any real module:
`(h / 2) • (f y₀ - f (y₀ + h • f y₀))`. -/
theorem heunEulerTableau_errorEstimate_explicitStages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    heunEulerTableau.errorEstimate f h y₀ (heunEulerTableau.explicitStages f h y₀) =
      (h / 2) • (f y₀ - f (y₀ + h • f y₀)) := by
  rw [EmbeddedButcherTableau.errorEstimate_eq_smul_sum, Fin.sum_univ_two]
  simp only [Fin.isValue, heunEulerTableau_embeddedWeights_zero,
    heunEulerTableau_embeddedWeights_one, heunEulerTableau_toButcherTableau,
    heunTableau_weights_apply, heunTableau_explicitStages_zero, heunTableau_explicitStages_one]
  have h0 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1 : (0 : ℝ) - 1 / 2 = -(1 / 2) := by norm_num
  rw [h0, h1, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul, mul_one_div]

end HeunEulerPair

/-! ### Canonical `c₀ = 0` Embedded Extensions, FSAL Reuse, and Vandermonde Weights -/

namespace ButcherTableau

section ZeroNodeExtension

variable {s : ℕ}

/-- Canonical `(s + 1)`-stage embedded extension `T.extendWithZeroNode γ₀ bHat` obtained by
prepending an explicit zero-node stage `(c₀ = 0, a_{0,j} = 0, a_{i+1,0} = 0)` with primary
weights `(0, b)` and embedded weights `(γ₀, b̂)`. -/
def extendWithZeroNode (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ) :
    EmbeddedButcherTableau (s + 1) where
  matrix := Matrix.of (Fin.cases (fun _ ↦ 0) (fun i ↦ Fin.cases 0 (fun j ↦ T.matrix i j)))
  weights := Fin.cases 0 T.weights
  nodes := Fin.cases 0 T.nodes
  embeddedWeights := Fin.cases γ₀ bHat

/-- Definitional unfolding of `ButcherTableau.extendWithZeroNode`. -/
lemma extendWithZeroNode_def (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ) :
    T.extendWithZeroNode γ₀ bHat =
      ⟨⟨Matrix.of (Fin.cases (fun _ ↦ 0) (fun i ↦ Fin.cases 0 (fun j ↦ T.matrix i j))),
        Fin.cases 0 T.weights, Fin.cases 0 T.nodes⟩, Fin.cases γ₀ bHat⟩ := rfl

/-- Initial node `c₀ = 0` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_nodes_zero (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).nodes 0 = 0 := rfl

/-- Shifted stage nodes `c_{i+1} = T.nodes i` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_nodes_succ (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (i : Fin s) :
    (T.extendWithZeroNode γ₀ bHat).nodes i.succ = T.nodes i := rfl

/-- First matrix row `a_{0,j} = 0` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_matrix_zero (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (j : Fin (s + 1)) :
    (T.extendWithZeroNode γ₀ bHat).matrix 0 j = 0 := rfl

/-- First matrix column entries `a_{i+1,0} = 0` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_matrix_succ_zero (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (i : Fin s) :
    (T.extendWithZeroNode γ₀ bHat).matrix i.succ 0 = 0 := rfl

/-- Shifted matrix block `a_{i+1,j+1} = T.matrix i j` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_matrix_succ_succ (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (i j : Fin s) :
    (T.extendWithZeroNode γ₀ bHat).matrix i.succ j.succ = T.matrix i j := rfl

/-- Initial primary weight `b₀ = 0` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_weights_zero (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).weights 0 = 0 := rfl

/-- Shifted primary weights `b_{i+1} = T.weights i` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_weights_succ (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (i : Fin s) :
    (T.extendWithZeroNode γ₀ bHat).weights i.succ = T.weights i := rfl

/-- Initial embedded weight `b̂₀ = γ₀` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_embeddedWeights_zero (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).embeddedWeights 0 = γ₀ := rfl

/-- Shifted embedded weights `b̂_{i+1} = bHat i` of `T.extendWithZeroNode γ₀ bHat`. -/
@[simp, grind =] lemma extendWithZeroNode_embeddedWeights_succ (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) (i : Fin s) :
    (T.extendWithZeroNode γ₀ bHat).embeddedWeights i.succ = bHat i := rfl

/-- `T.extendWithZeroNode γ₀ bHat` is node-consistent if and only if `T` is node-consistent. -/
theorem extendWithZeroNode_isNodeConsistent_iff (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).IsNodeConsistent ↔ T.IsNodeConsistent := by
  rw [isNodeConsistent_iff, isNodeConsistent_iff, Fin.forall_fin_succ]
  simp [Fin.sum_univ_succ]

/-- `T.extendWithZeroNode γ₀ bHat` is explicit if and only if `T` is explicit. -/
theorem extendWithZeroNode_isExplicit_iff (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).IsExplicit ↔ T.IsExplicit := by
  rw [isExplicit_iff, isExplicit_iff, Fin.forall_fin_succ]
  simp only [extendWithZeroNode_matrix_zero, implies_true, true_and, Fin.forall_fin_succ]
  refine forall_congr' fun i ↦ ⟨fun h j hij ↦ h.2 j (Fin.succ_le_succ_iff.mpr hij), fun h ↦ ?_⟩
  refine ⟨fun hle ↦ absurd (Fin.le_def.mp hle) (Nat.not_succ_le_zero i.val), fun j hij ↦ ?_⟩
  exact h j (Fin.succ_le_succ_iff.mp hij)

/-- Every stage solution `Y` of `T.extendWithZeroNode γ₀ bHat` satisfies `Y 0 = y₀`. -/
theorem extendWithZeroNode_stage_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : ButcherTableau s} {γ₀ : ℝ} {bHat : Fin s → ℝ} {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin (s + 1) → E} (hY : (T.extendWithZeroNode γ₀ bHat).IsStageSolution f h y₀ Y) :
    Y 0 = y₀ := by
  simpa using (isStageSolution_iff_forall.mp hY 0).symm

/-- Characterization of stage solutions of `T.extendWithZeroNode γ₀ bHat`: `Y` solves the
extended stage system if and only if `Y 0 = y₀` and the shifted tuple `i ↦ Y i.succ` solves
the base stage system for `T`. -/
theorem extendWithZeroNode_isStageSolution_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin (s + 1) → E) :
    (T.extendWithZeroNode γ₀ bHat).IsStageSolution f h y₀ Y ↔
      Y 0 = y₀ ∧ T.IsStageSolution f h y₀ (fun i ↦ Y i.succ) := by
  rw [isStageSolution_iff_forall, isStageSolution_iff_forall, Fin.forall_fin_succ]
  simp [Fin.sum_univ_succ, eq_comm]

/-- The primary stage readout of `T.extendWithZeroNode γ₀ bHat` depends only on the shifted
stages `i ↦ Y i.succ` and agrees identically with `T.stageOut f h y₀ (fun i ↦ Y i.succ)`. -/
theorem extendWithZeroNode_stageOut_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (γ₀ : ℝ) (bHat : Fin s → ℝ) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin (s + 1) → E) :
    (T.extendWithZeroNode γ₀ bHat).stageOut f h y₀ Y =
      T.stageOut f h y₀ (fun i ↦ Y i.succ) := by
  simp [stageOut_apply, Fin.sum_univ_succ]

/-- Closed-form embedded error estimator along any stage solution `Y` of
`T.extendWithZeroNode γ₀ bHat`:
`h • (γ₀ • f y₀ + ∑ i, (bHat i - T.weights i) • f (Y i.succ))`. -/
theorem extendWithZeroNode_errorEstimate_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} {γ₀ : ℝ} {bHat : Fin s → ℝ} {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin (s + 1) → E} (hY : (T.extendWithZeroNode γ₀ bHat).IsStageSolution f h y₀ Y) :
    (T.extendWithZeroNode γ₀ bHat).errorEstimate f h y₀ Y =
      h • (γ₀ • f y₀ + ∑ i : Fin s, (bHat i - T.weights i) • f (Y i.succ)) := by
  have hY0 : Y 0 = y₀ := extendWithZeroNode_stage_zero_eq hY
  rw [EmbeddedButcherTableau.errorEstimate_eq_smul_sum, Fin.sum_univ_succ]
  simp [hY0]

/-- **First-Same-As-Last (FSAL) inter-step stage reuse**: if `T : ButcherTableau (s + 1)` is
stiffly accurate, `Y_prev` solves `T` at `(h, x_prev)` for `u_prev`, `x_curr` is the primary
step readout, `Y_curr` solves `T.extendWithZeroNode γ₀ bHat` at `(h, x_curr)` for `u_curr`, and
`u_curr = u_prev`, then the explicit first stage `Y_curr 0` and its stage evaluation coincide with
`Y_prev (Fin.last s)` and `f (Y_prev (Fin.last s)) u_prev`. -/
theorem extendWithZeroNode_fsal_stage_reuse {X U : Type*} [AddCommMonoid X] [Module ℝ X]
    {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate) {γ₀ : ℝ} {bHat : Fin (s + 1) → ℝ}
    {f : X → U → X} {h : ℝ} {x_prev x_curr : X} {u_prev u_curr : U}
    {Y_prev : Fin (s + 1) → X} {Y_curr : Fin (s + 2) → X}
    (hY_prev : T.IsStageSolution (fun x ↦ f x u_prev) h x_prev Y_prev)
    (hx_curr : x_curr = T.stageOut (fun x ↦ f x u_prev) h x_prev Y_prev)
    (hY_curr : (T.extendWithZeroNode γ₀ bHat).toButcherTableau.IsStageSolution
      (fun x ↦ f x u_curr) h x_curr Y_curr)
    (hu : u_curr = u_prev) :
    Y_curr 0 = Y_prev (Fin.last s) ∧ f (Y_curr 0) u_curr = f (Y_prev (Fin.last s)) u_prev := by
  have hY0 : Y_curr 0 = Y_prev (Fin.last s) :=
    (extendWithZeroNode_stage_zero_eq hY_curr).trans
      (hx_curr.trans (T.stageOut_eq_last_of_isStageSolution hSA hY_prev))
  exact ⟨hY0, by rw [hY0, hu]⟩

/-! ### Vandermonde Existence and Uniqueness of Embedded Weights -/

/-- Quadrature order up to `m`: `∑_i b_i c_i^{k - 1} = 1 / k` for every `1 ≤ k ≤ m`. -/
def HasQuadratureOrderUpTo (T : ButcherTableau s) (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m → (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = 1 / (k : ℝ)

/-- Definitional equality unfolding `ButcherTableau.HasQuadratureOrderUpTo`. -/
lemma hasQuadratureOrderUpTo_def (T : ButcherTableau s) (m : ℕ) :
    T.HasQuadratureOrderUpTo m =
      ∀ k : ℕ, 1 ≤ k → k ≤ m →
        (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = 1 / (k : ℝ) := rfl

/-- Characterization of `ButcherTableau.HasQuadratureOrderUpTo` via monomial quadrature
moments `1 / k` for `1 ≤ k ≤ m`. -/
@[simp, grind =] lemma hasQuadratureOrderUpTo_iff {T : ButcherTableau s} {m : ℕ} :
    T.HasQuadratureOrderUpTo m ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ m →
        (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = 1 / (k : ℝ) := Iff.rfl

/-- Equivalence between `ButcherTableau.HasQuadratureOrderUpTo` and
`ButcherTableau.HasQuadratureOrder`. -/
theorem hasQuadratureOrderUpTo_iff_hasQuadratureOrder {T : ButcherTableau s} {m : ℕ} :
    T.HasQuadratureOrderUpTo m ↔ T.HasQuadratureOrder m := by
  simp only [hasQuadratureOrderUpTo_iff, hasQuadratureOrder_iff, one_div]

/-- Exact integration of any polynomial `p : ℝ[X]` with `p.natDegree < m` (`1 ≤ m`) under
`T.HasQuadratureOrderUpTo m`. -/
theorem HasQuadratureOrderUpTo.sum_weights_mul_eval_poly {T : ButcherTableau s} {m : ℕ}
    (hT : T.HasQuadratureOrderUpTo m) {p : ℝ[X]} (hp : p.natDegree < m) :
    (∑ i : Fin s, T.weights i * p.eval (T.nodes i)) = ∫ t in (0 : ℝ)..1, p.eval t := by
  have hsum : ∀ t : ℝ, p.eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := fun t ↦ by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum]
  have hq_lhs : (∑ i : Fin s, T.weights i * p.eval (T.nodes i)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (∑ i : Fin s, T.weights i * T.nodes i ^ k) := by
    simp_rw [hsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq_rhs : ∫ t in (0 : ℝ)..1, p.eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ t in (0 : ℝ)..1, t ^ k := by
    simp_rw [hsum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ p.coeff k * t ^ k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hq_lhs, hq_rhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp
  have hmom := hT (k + 1) (by omega) hk_lt
  have hint : ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [integral_pow]
    simp
  simpa [hint] using congrArg (p.coeff k * ·) hmom

private lemma extended_hasQuadratureOrderUpTo_iff_mulVec (T : ButcherTableau s) (γ₀ : ℝ)
    (bHat : Fin s → ℝ) :
    (T.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo s ↔
      (Matrix.vandermonde T.nodes)ᵀ *ᵥ bHat =
        fun k : Fin s ↦ if k.val = 0 then 1 - γ₀ else 1 / ((k.val : ℝ) + 1) := by
  rw [hasQuadratureOrderUpTo_iff, funext_iff]
  constructor
  · intro h k
    have hk := h (k.val + 1) (by omega) k.isLt
    rw [Fin.sum_univ_succ] at hk
    simp only [EmbeddedButcherTableau.embeddedTableau_weights,
      EmbeddedButcherTableau.embeddedTableau_nodes, extendWithZeroNode_embeddedWeights_zero,
      extendWithZeroNode_nodes_zero, extendWithZeroNode_embeddedWeights_succ,
      extendWithZeroNode_nodes_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hk
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm (T.nodes _ ^ k.val)]
    split_ifs with hk0
    · simp only [hk0, pow_zero, mul_one] at hk ⊢
      linarith
    · simp only [zero_pow hk0, mul_zero, zero_add] at hk
      exact hk
  · intro h k hk1 hks
    let m : Fin s := ⟨k - 1, by omega⟩
    have hm := h m
    rw [Matrix.mulVec, dotProduct] at hm
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm (T.nodes _ ^ m.val),
      m] at hm
    rw [Fin.sum_univ_succ]
    simp only [EmbeddedButcherTableau.embeddedTableau_weights,
      EmbeddedButcherTableau.embeddedTableau_nodes, extendWithZeroNode_embeddedWeights_zero,
      extendWithZeroNode_nodes_zero, extendWithZeroNode_embeddedWeights_succ,
      extendWithZeroNode_nodes_succ]
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    split_ifs at hm with hk0
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.sub_self, pow_zero, mul_one] at hm ⊢
      linarith
    · rw [zero_pow hk0, mul_zero, zero_add, hm, hk_cast]

/-- **Vandermonde existence and uniqueness of order-`s` embedded weights**: for any `s`-stage
tableau `T` with `0 < s` and pairwise distinct nodes `T.nodes`, and any free initial weight
`γ₀ : ℝ`, there exists a unique embedded weight vector `bHat : Fin s → ℝ` such that
`(T.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo s`. -/
theorem existsUnique_embeddedWeights_hasQuadratureOrderUpTo {T : ButcherTableau s}
    (hs : 0 < s) (hnodes : Function.Injective T.nodes) (γ₀ : ℝ) :
    ∃! bHat : Fin s → ℝ,
      (T.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let rhs : Fin (m + 1) → ℝ := Fin.cases (1 - γ₀) fun k ↦ 1 / ((k.val : ℝ) + 2)
  have hrhs : rhs = fun k : Fin (m + 1) ↦ if k.val = 0 then 1 - γ₀ else 1 / ((k.val : ℝ) + 1) := by
    ext k
    refine Fin.cases (by simp [rhs]) (fun j ↦ ?_) k
    simp [rhs, add_assoc]
    norm_num
  let Vt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (Matrix.vandermonde T.nodes)ᵀ
  have hdet : IsUnit Vt.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hnodes
  refine ⟨Vt⁻¹ *ᵥ rhs, (extended_hasQuadratureOrderUpTo_iff_mulVec T γ₀ _).mpr ?_,
    fun b hb ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Vt hdet, Matrix.one_mulVec, hrhs]
  · have hb' := (extended_hasQuadratureOrderUpTo_iff_mulVec T γ₀ b).mp hb
    have hdiff : Vt *ᵥ (b - Vt⁻¹ *ᵥ rhs) = 0 := by
      rw [Matrix.mulVec_sub, hb', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Vt hdet,
        Matrix.one_mulVec, hrhs, sub_self]
    have hzero : b - Vt⁻¹ *ᵥ rhs = 0 :=
      Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hnodes fun k ↦ by
        have hk := congrFun hdiff k
        simpa [Vt, Matrix.mulVec, dotProduct, mul_comm] using hk
    exact sub_eq_zero.mp hzero

/-- **Order barrier for nonzero initial embedded weight**: if `T` has quadrature order `s + 1`
and no node at `0` (`∀ i, T.nodes i ≠ 0`), then for any `γ₀ ≠ 0` and any `bHat : Fin s → ℝ`,
`(T.extendWithZeroNode γ₀ bHat).embeddedTableau` cannot achieve quadrature order `s + 1`. -/
theorem not_embedded_hasQuadratureOrderUpTo_succ_of_ne_zero {T : ButcherTableau s}
    (h0 : ∀ i : Fin s, T.nodes i ≠ 0) (hT : T.HasQuadratureOrderUpTo (s + 1))
    {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (bHat : Fin s → ℝ) :
    ¬ (T.extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo (s + 1) := by
  intro hb
  let Q : ℝ[X] := ∏ j : Fin s, (Polynomial.X - Polynomial.C (T.nodes j))
  have hterm : ∀ j : Fin s, (Polynomial.X - Polynomial.C (T.nodes j)).natDegree ≤ 1 := fun j ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  have hQ_deg : Q.natDegree < s + 1 := by
    have hle : Q.natDegree ≤ s :=
      (Polynomial.natDegree_prod_le _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp))
    omega
  have hint_emb := hb.sum_weights_mul_eval_poly hQ_deg
  have hint_base := hT.sum_weights_mul_eval_poly hQ_deg
  rw [Fin.sum_univ_succ] at hint_emb
  simp only [EmbeddedButcherTableau.embeddedTableau_weights,
    EmbeddedButcherTableau.embeddedTableau_nodes, extendWithZeroNode_embeddedWeights_zero,
    extendWithZeroNode_nodes_zero, extendWithZeroNode_embeddedWeights_succ,
    extendWithZeroNode_nodes_succ] at hint_emb
  have hnode_zero : ∀ i : Fin s, Q.eval (T.nodes i) = 0 := fun i ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hQ0 : Q.eval 0 = ∏ j : Fin s, (-T.nodes j) := by
    simp [Q, Polynomial.eval_prod]
  have hprod_ne : γ₀ * Q.eval 0 ≠ 0 := by
    rw [hQ0]
    exact mul_ne_zero hγ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (h0 j))
  have hzero : γ₀ * Q.eval 0 = 0 := by
    simp_rw [hnode_zero, mul_zero, Finset.sum_const_zero, add_zero] at hint_emb hint_base
    linarith
  exact hprod_ne hzero

end ZeroNodeExtension

end ButcherTableau

/-! ### Gauss–Legendre Linear Stage Uniqueness, Padé `(4, 4)`, and Embedded Error -/

section GaussCollocationPade44

open ButcherTableau

/-- **Stage uniqueness for Gauss–Legendre collocation on dissipative linear scalar equations**:
for any `M : ℕ`, `z ≤ 0`, and `y₀ : ℝ`, any two stage solutions `Y₁, Y₂ : Fin (M + 1) → ℝ` of
`(gaussCollocation M).IsStageSolution (fun y ↦ z * y) 1 y₀` coincide. -/
theorem eq_of_isStageSolution_gaussCollocation_linear_nonpos {M : ℕ} {z y₀ : ℝ}
    (hz : z ≤ 0) {Y₁ Y₂ : Fin (M + 1) → ℝ}
    (hY₁ : (gaussCollocation M).IsStageSolution (fun y ↦ z * y) 1 y₀ Y₁)
    (hY₂ : (gaussCollocation M).IsStageSolution (fun y ↦ z * y) 1 y₀ Y₂) :
    Y₁ = Y₂ := by
  let D : Fin (M + 1) → ℝ := fun i ↦ Y₁ i - Y₂ i
  have hD : (gaussCollocation M).IsStageSolution (fun y ↦ z * y) 1 0 D := by
    rw [isStageSolution_iff_forall]
    intro m
    have h1 := isStageSolution_iff_forall.mp hY₁ m
    have h2 := isStageSolution_iff_forall.mp hY₂ m
    simp only [smul_eq_mul, one_mul, zero_add] at h1 h2 ⊢
    calc
      ∑ j : Fin (M + 1), (gaussCollocation M).matrix m j * (z * D j)
          = ∑ j : Fin (M + 1),
              ((gaussCollocation M).matrix m j * (z * Y₁ j) -
                (gaussCollocation M).matrix m j * (z * Y₂ j)) :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [D]; ring
      _ = (y₀ + ∑ j : Fin (M + 1), (gaussCollocation M).matrix m j * (z * Y₁ j)) -
            (y₀ + ∑ j : Fin (M + 1), (gaussCollocation M).matrix m j * (z * Y₂ j)) := by
          rw [Finset.sum_sub_distrib]; ring
      _ = Y₁ m - Y₂ m := by rw [h1, h2]
  rcases hz.eq_or_lt with rfl | hz_lt
  · ext m
    have hm := (isStageSolution_iff_forall.mp hD m).symm
    simp only [zero_mul, smul_zero, Finset.sum_const_zero, add_zero] at hm
    exact sub_eq_zero.mp hm
  · let ξ := Quadrature.gaussLegendreUnitNodes M
    let Q := Quadrature.gaussLegendreUnitRule M
    have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes M
    let K : Fin (M + 1) → ℝ := fun j ↦ z * D j
    let q : ℝ[X] := ∑ j : Fin (M + 1), Polynomial.C (K j) * Lagrange.basis Finset.univ ξ j
    have hq_deg : q.natDegree ≤ M := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have hd := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
      exact hd.le
    have hq_eval : ∀ s : ℝ, q.eval s = Lagrange.nodalReconstruct ξ K s := fun s ↦ by
      simp [q, Lagrange.nodalReconstruct_apply, Polynomial.eval_finsetSum, mul_comm]
    let P : ℝ[X] := ∑ k ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
    have hP_deg : P.natDegree ≤ M + 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hP0 : P.eval 0 = 0 := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero k), mul_zero]
    have hP_deriv : P.derivative = q := by
      simp only [P, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
        Nat.add_sub_cancel]
      have hterm : ∀ k : ℕ,
          Polynomial.C (q.coeff k / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k =
            Polynomial.C (q.coeff k) * Polynomial.X ^ k := fun k ↦ by
        congr 1
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [div_mul_cancel₀ _ hk0]
      simp_rw [hterm]
      exact q.as_sum_range_C_mul_X_pow.symm
    have hP_node : ∀ j : Fin (M + 1), P.eval (ξ j) = D j := fun j ↦ by
      have hnode : collocationPoly 0 1 ξ 0 K (ξ j) =
          0 + (1 : ℝ) • ∑ r : Fin (M + 1), (collocation ξ).matrix j r • K r := by
        simpa using collocationPoly_node (t₀ := (0 : ℝ)) one_ne_zero ξ 0 K j
      have hint : (∫ s in (0 : ℝ)..ξ j, Lagrange.nodalReconstruct (fun r ↦ 0 + 1 * ξ r) K s) =
          P.eval (ξ j) := by
        have hfun : ∀ s : ℝ,
            Lagrange.nodalReconstruct (fun r ↦ 0 + 1 * ξ r) K s = P.derivative.eval s := fun s ↦ by
          have h1 : (fun r : Fin (M + 1) ↦ (0 : ℝ) + 1 * ξ r) = ξ := by ext r; ring
          rw [h1, ← hq_eval s, hP_deriv]
        simp_rw [hfun]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ P.hasDerivAt s)
          (P.derivative.continuous.intervalIntegrable _ _), hP0, sub_zero]
      have hDj := isStageSolution_iff_forall.mp hD j
      rw [gaussCollocation_def] at hDj
      have hcol := hnode.trans hDj
      rw [collocationPoly_apply, zero_add, hint] at hcol
      exact hcol
    have hP_deriv_node : ∀ j : Fin (M + 1), P.derivative.eval (ξ j) = z * D j := fun j ↦ by
      rw [hP_deriv, hq_eval, Lagrange.nodalReconstruct_node hξ]
    have hR_deg : (P * P.derivative).natDegree ≤ 2 * M + 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hPd : P.derivative.natDegree ≤ M := by rw [hP_deriv]; exact hq_deg
      omega
    have hint_quad : (∫ t in (0 : ℝ)..1, (P * P.derivative).eval t) =
        z * ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 := by
      have hP_node' : ∀ j, P.eval (Quadrature.gaussLegendreUnitNodes M j) = D j := hP_node
      have hPd_node' : ∀ j, P.derivative.eval (Quadrature.gaussLegendreUnitNodes M j) = z * D j :=
        hP_deriv_node
      rw [← (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) (P * P.derivative) hR_deg,
        Quadrature.UnitRule.eval_apply]
      simp_rw [Quadrature.gaussLegendreUnitRule_nodes, Polynomial.eval_mul, smul_eq_mul,
        hP_node', hPd_node', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ftc : (∫ t in (0 : ℝ)..1, (P * P.derivative).eval t) = (P.eval 1) ^ 2 / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (P.eval s) ^ 2 / 2) ((P * P.derivative).eval t) t := fun t _ ↦ by
        have hd := ((P.hasDerivAt t).pow 2).div_const 2
        have heq : ((2 : ℕ) : ℝ) * P.eval t ^ (2 - 1) * P.derivative.eval t / 2 =
            (P * P.derivative).eval t := by
          rw [Polynomial.eval_mul]
          norm_num
          ring
        exact hd.congr_deriv heq
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((P * P.derivative).continuous.intervalIntegrable _ _), hP0]
      ring
    have hsum_le : 0 ≤ z * ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 := by
      rw [← hint_quad, hint_ftc]
      exact div_nonneg (sq_nonneg _) zero_le_two
    have hsum_nonneg : 0 ≤ ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Quadrature.isPositive_gaussLegendreUnitRule M j).le (sq_nonneg (D j))
    have hsum_eq : ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 :=
        lt_of_le_of_ne hsum_nonneg (Ne.symm hne)
      have hneg : z * ∑ j : Fin (M + 1), Q.weights j * D j ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hz_lt hpos
      linarith
    have hterm_eq : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))), Q.weights j * D j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (Quadrature.isPositive_gaussLegendreUnitRule M j).le (sq_nonneg (D j))).mp
        hsum_eq
    ext j
    have hj := hterm_eq j (Finset.mem_univ j)
    have hw_ne : Q.weights j ≠ 0 := (Quadrature.isPositive_gaussLegendreUnitRule M j).ne'
    have hsq : D j ^ 2 = 0 := (mul_eq_zero.mp hj).resolve_left hw_ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Numerator polynomial `1 + z / 2 + 3 / 28 * z^2 + 1 / 84 * z^3 + 1 / 1680 * z^4` of the
diagonal `(4, 4)` Padé approximant to `exp z`. -/
noncomputable def pade44Numer (z : ℝ) : ℝ :=
  1 + z / 2 + 3 / 28 * z ^ 2 + 1 / 84 * z ^ 3 + 1 / 1680 * z ^ 4

/-- Definitional unfolding of `pade44Numer`. -/
lemma pade44Numer_def :
    pade44Numer =
      fun z : ℝ ↦ 1 + z / 2 + 3 / 28 * z ^ 2 + 1 / 84 * z ^ 3 + 1 / 1680 * z ^ 4 := rfl

/-- Evaluation formula for `pade44Numer`. -/
@[simp, grind =] lemma pade44Numer_apply (z : ℝ) :
    pade44Numer z = 1 + z / 2 + 3 / 28 * z ^ 2 + 1 / 84 * z ^ 3 + 1 / 1680 * z ^ 4 := rfl

/-- Strict positivity `0 < pade44Numer u` for every `0 ≤ u`. -/
theorem pade44Numer_pos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 < pade44Numer u := by
  rw [pade44Numer_apply]
  positivity

private lemma shiftedLegendreReal_four_eq :
    Quadrature.shiftedLegendreReal 4 =
      Polynomial.C 1 - Polynomial.C 20 * Polynomial.X + Polynomial.C 90 * Polynomial.X ^ 2 -
        Polynomial.C 140 * Polynomial.X ^ 3 + Polynomial.C 70 * Polynomial.X ^ 4 := by
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc6 : Nat.choose 6 4 = 15 := by decide
  have hc7 : Nat.choose 7 4 = 35 := by decide
  have hc8 : Nat.choose 8 4 = 70 := by decide
  ext k
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.coeff_map, eq_intCast]
  simp only [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp [hc2, hc6]
  · simp [hc7]
  · simp [hc8]
  · have hc : Nat.choose 4 (k + 5) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc]

private lemma shiftedLegendreReal_four_deriv1 :
    (Quadrature.shiftedLegendreReal 4).derivative =
      Polynomial.C (-20) + Polynomial.C 180 * Polynomial.X - Polynomial.C 420 * Polynomial.X ^ 2 +
        Polynomial.C 280 * Polynomial.X ^ 3 := by
  rw [shiftedLegendreReal_four_eq]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_X_pow]
  ext k
  rcases k with _ | _ | _ | _ | k <;> simp <;> norm_num

private lemma shiftedLegendreReal_four_deriv2 :
    Polynomial.derivative^[2] (Quadrature.shiftedLegendreReal 4) =
      Polynomial.C 180 - Polynomial.C 840 * Polynomial.X + Polynomial.C 840 * Polynomial.X ^ 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, shiftedLegendreReal_four_deriv1]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_X_pow]
  ext k
  rcases k with _ | _ | _ | k <;> simp <;> norm_num

private lemma shiftedLegendreReal_four_deriv3 :
    Polynomial.derivative^[3] (Quadrature.shiftedLegendreReal 4) =
      Polynomial.C (-840) + Polynomial.C 1680 * Polynomial.X := by
  rw [Function.iterate_succ_apply', shiftedLegendreReal_four_deriv2]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_X_pow]
  ext k
  rcases k with _ | _ | k
  · simp
  · simp; norm_num
  · simp

private lemma shiftedLegendreReal_four_deriv4 :
    Polynomial.derivative^[4] (Quadrature.shiftedLegendreReal 4) = Polynomial.C 1680 := by
  rw [Function.iterate_succ_apply', shiftedLegendreReal_four_deriv3]
  simp

private noncomputable def gl8LinearPoly (u : ℝ) : ℝ[X] :=
  let L4 := Quadrature.shiftedLegendreReal 4
  Polynomial.C (u ^ 4) * L4 - Polynomial.C (u ^ 3) * L4.derivative +
    Polynomial.C (u ^ 2) * (Polynomial.derivative^[2] L4) -
    Polynomial.C u * (Polynomial.derivative^[3] L4) +
    (Polynomial.derivative^[4] L4)

private lemma gl8LinearPoly_deriv_eq (u : ℝ) :
    (gl8LinearPoly u).derivative =
      Polynomial.C (u ^ 4) * (Quadrature.shiftedLegendreReal 4).derivative -
        Polynomial.C (u ^ 3) * (Polynomial.derivative^[2] (Quadrature.shiftedLegendreReal 4)) +
        Polynomial.C (u ^ 2) * (Polynomial.derivative^[3] (Quadrature.shiftedLegendreReal 4)) -
        Polynomial.C u * (Polynomial.derivative^[4] (Quadrature.shiftedLegendreReal 4)) := by
  have h4 : (Polynomial.derivative^[4] (Quadrature.shiftedLegendreReal 4)).derivative = 0 := by
    rw [shiftedLegendreReal_four_deriv4, Polynomial.derivative_C]
  rw [gl8LinearPoly, Polynomial.derivative_add, h4, add_zero]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq]

private lemma gl8LinearPoly_deriv_natDegree_le (u : ℝ) :
    (gl8LinearPoly u).derivative.natDegree ≤ 3 := by
  rw [gl8LinearPoly_deriv_eq, shiftedLegendreReal_four_deriv4, shiftedLegendreReal_four_deriv3,
    shiftedLegendreReal_four_deriv2, shiftedLegendreReal_four_deriv1]
  have hd1 : (Polynomial.C (-20) + Polynomial.C 180 * Polynomial.X -
      Polynomial.C 420 * Polynomial.X ^ 2 + Polynomial.C 280 * Polynomial.X ^ 3 : ℝ[X]).natDegree ≤
      3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hd2 : (Polynomial.C 180 - Polynomial.C 840 * Polynomial.X +
      Polynomial.C 840 * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hd3 : (Polynomial.C (-840) + Polynomial.C 1680 * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
    ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans hd1)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))

private lemma gl8LinearPoly_eval_eq (u t : ℝ) :
    (gl8LinearPoly u).eval t =
      u ^ 4 * (1 - 20 * t + 90 * t ^ 2 - 140 * t ^ 3 + 70 * t ^ 4) -
        u ^ 3 * (-20 + 180 * t - 420 * t ^ 2 + 280 * t ^ 3) +
        u ^ 2 * (180 - 840 * t + 840 * t ^ 2) -
        u * (-840 + 1680 * t) + 1680 := by
  rw [gl8LinearPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_C, shiftedLegendreReal_four_deriv4, shiftedLegendreReal_four_deriv3,
    shiftedLegendreReal_four_deriv2, shiftedLegendreReal_four_deriv1,
    shiftedLegendreReal_four_eq]
  simp

private lemma gl8LinearPoly_eval_zero (u : ℝ) :
    (gl8LinearPoly u).eval 0 = 1680 * pade44Numer u := by
  rw [gl8LinearPoly_eval_eq, pade44Numer_apply]
  ring

private lemma gl8LinearPoly_eval_one (u : ℝ) :
    (gl8LinearPoly u).eval 1 = 1680 * pade44Numer (-u) := by
  rw [gl8LinearPoly_eval_eq, pade44Numer_apply]
  ring

private lemma gl8LinearPoly_ode_eval (u t : ℝ) :
    (gl8LinearPoly u).derivative.eval t + u * (gl8LinearPoly u).eval t =
      u ^ 5 * (Quadrature.shiftedLegendreReal 4).eval t := by
  rw [gl8LinearPoly_deriv_eq, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
    shiftedLegendreReal_four_deriv4, shiftedLegendreReal_four_deriv3,
    shiftedLegendreReal_four_deriv2, shiftedLegendreReal_four_deriv1,
    gl8LinearPoly_eval_eq, shiftedLegendreReal_four_eq]
  simp
  ring

private noncomputable def gl8TailPoly (u : ℝ) : ℝ[X] :=
  gl8LinearPoly u - Polynomial.C (u ^ 4) * Quadrature.shiftedLegendreReal 4

private lemma gl8TailPoly_natDegree_le (u : ℝ) : (gl8TailPoly u).natDegree ≤ 3 := by
  have htail_eq : gl8TailPoly u =
      -Polynomial.C (u ^ 3) * (Quadrature.shiftedLegendreReal 4).derivative +
        Polynomial.C (u ^ 2) * (Polynomial.derivative^[2] (Quadrature.shiftedLegendreReal 4)) -
        Polynomial.C u * (Polynomial.derivative^[3] (Quadrature.shiftedLegendreReal 4)) +
        (Polynomial.derivative^[4] (Quadrature.shiftedLegendreReal 4)) := by
    dsimp only [gl8TailPoly, gl8LinearPoly]
    ring
  rw [htail_eq, shiftedLegendreReal_four_deriv4, shiftedLegendreReal_four_deriv3,
    shiftedLegendreReal_four_deriv2, shiftedLegendreReal_four_deriv1]
  have hd1 : (Polynomial.C (-20) + Polynomial.C 180 * Polynomial.X -
      Polynomial.C 420 * Polynomial.X ^ 2 + Polynomial.C 280 * Polynomial.X ^ 3 : ℝ[X]).natDegree ≤
      3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hd2 : (Polynomial.C 180 - Polynomial.C 840 * Polynomial.X +
      Polynomial.C 840 * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hd3 : (Polynomial.C (-840) + Polynomial.C 1680 * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
    ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
    ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
  rw [neg_mul, Polynomial.natDegree_neg]
  exact (Polynomial.natDegree_C_mul_le _ _).trans hd1

private lemma gl8LinearPoly_split_eval (u t : ℝ) :
    (gl8LinearPoly u).eval t =
      u ^ 4 * (Quadrature.shiftedLegendreReal 4).eval t + (gl8TailPoly u).eval t := by
  rw [gl8TailPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma isStageSolution_gl8LinearPoly {u y₀ : ℝ} (hu : 0 ≤ u) :
    (gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀
      (fun j ↦ (y₀ / (1680 * pade44Numer u)) *
        (gl8LinearPoly u).eval (Quadrature.gaussLegendreUnitNodes 3 j)) := by
  let ξ := Quadrature.gaussLegendreUnitNodes 3
  have hξ : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes 3
  let c : ℝ := y₀ / (1680 * pade44Numer u)
  let P : ℝ[X] := Polynomial.C c * gl8LinearPoly u
  have hdenom : (1680 : ℝ) * pade44Numer u ≠ 0 := by
    have hpos := pade44Numer_pos_of_nonneg hu
    positivity
  have hP0 : P.eval 0 = y₀ := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, gl8LinearPoly_eval_zero]
    dsimp only [c]
    exact div_mul_cancel₀ y₀ hdenom
  have hPd_deg : P.derivative.natDegree ≤ 3 := by
    have hderiv : P.derivative = Polynomial.C c * (gl8LinearPoly u).derivative := by simp [P]
    rw [hderiv]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (gl8LinearPoly_deriv_natDegree_le u)
  have hP_node_ode : ∀ j : Fin 4, P.derivative.eval (ξ j) = -u * P.eval (ξ j) := fun j ↦ by
    have hderiv : P.derivative = Polynomial.C c * (gl8LinearPoly u).derivative := by simp [P]
    rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C]
    have hode := gl8LinearPoly_ode_eval u (ξ j)
    have hroot : (Quadrature.shiftedLegendreReal 4).eval (ξ j) = 0 :=
      Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes 3 j
    rw [hroot, mul_zero] at hode
    have hstep : (gl8LinearPoly u).derivative.eval (ξ j) = -u * (gl8LinearPoly u).eval (ξ j) := by
      linarith
    rw [hstep]
    ring
  rw [isStageSolution_iff_forall]
  intro m
  let Y₀ : Fin 4 → ℝ := fun j ↦ P.eval (ξ j)
  let K : Fin 4 → ℝ := fun j ↦ -u * Y₀ j
  have hrecon : ∀ s : ℝ, Lagrange.nodalReconstruct ξ K s = P.derivative.eval s := fun s ↦ by
    have hK_eq : K = fun j ↦ P.derivative.eval (ξ j) := funext fun j ↦ (hP_node_ode j).symm
    rw [hK_eq]
    exact Lagrange.nodalReconstruct_eval_poly hξ hPd_deg s
  have hnode := collocationPoly_node (t₀ := (0 : ℝ)) one_ne_zero ξ y₀ K m
  have hint : (∫ s in (0 : ℝ)..ξ m, Lagrange.nodalReconstruct (fun j ↦ 0 + 1 * ξ j) K s) =
      P.eval (ξ m) - y₀ := by
    have hfun : ∀ s : ℝ,
        Lagrange.nodalReconstruct (fun j ↦ 0 + 1 * ξ j) K s = P.derivative.eval s := fun s ↦ by
      have h1 : (fun j : Fin 4 ↦ (0 : ℝ) + 1 * ξ j) = ξ := by ext j; ring
      rw [h1, hrecon s]
    simp_rw [hfun]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ P.hasDerivAt s)
      (P.derivative.continuous.intervalIntegrable _ _), hP0]
  rw [gaussCollocation_def]
  calc
    y₀ + (1 : ℝ) • ∑ j : Fin 4,
        (collocation ξ).matrix m j • (-u * (c * (gl8LinearPoly u).eval (ξ j)))
        = y₀ + (1 : ℝ) • ∑ j : Fin 4, (collocation ξ).matrix m j • (-u * P.eval (ξ j)) := by
            congr 2
            exact Finset.sum_congr rfl fun j _ ↦ by simp [P]
    _ = collocationPoly 0 1 ξ y₀ K (0 + 1 * ξ m) := hnode.symm
    _ = y₀ + ∫ s in (0 : ℝ)..ξ m, Lagrange.nodalReconstruct (fun j ↦ 0 + 1 * ξ j) K s := by
        rw [collocationPoly_apply, zero_add, one_mul]
    _ = y₀ + (P.eval (ξ m) - y₀) := by rw [hint]
    _ = c * (gl8LinearPoly u).eval (ξ m) := by simp [P]

private lemma gl8StageSolution_eq {u y₀ : ℝ} (hu : 0 ≤ u) {Y : Fin 4 → ℝ}
    (hY : (gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y) :
    Y = fun j ↦ (y₀ / (1680 * pade44Numer u)) *
      (gl8LinearPoly u).eval (Quadrature.gaussLegendreUnitNodes 3 j) :=
  eq_of_isStageSolution_gaussCollocation_linear_nonpos (neg_nonpos.mpr hu) hY
    (isStageSolution_gl8LinearPoly hu)

/-- **Existence and uniqueness of 4-stage Gauss–Legendre (GL8) stages on dissipative linear
scalar equations**: for every `0 ≤ u` and `y₀ : ℝ`, there exists a unique stage vector
`Y : Fin 4 → ℝ` solving `(gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y`. -/
theorem existsUnique_gaussCollocation_three_linear_nonpos {u : ℝ} (hu : 0 ≤ u) (y₀ : ℝ) :
    ∃! Y : Fin 4 → ℝ,
      (gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y :=
  ⟨_, isStageSolution_gl8LinearPoly hu, fun _ hY ↦
    eq_of_isStageSolution_gaussCollocation_linear_nonpos (neg_nonpos.mpr hu) hY
      (isStageSolution_gl8LinearPoly hu)⟩

/-- **Diagonal Padé `(4, 4)` stability function of 4-stage Gauss–Legendre (GL8)**: along any
stage solution `Y` of `gaussCollocation 3` for `y' = -u y` (`0 ≤ u`, step `h = 1`),
`stageOut` equals `(pade44Numer (-u) / pade44Numer u) * y₀`. -/
theorem gaussCollocation_three_stageOut_linear_nonpos {u y₀ : ℝ} (hu : 0 ≤ u)
    {Y : Fin 4 → ℝ}
    (hY : (gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y) :
    (gaussCollocation 3).stageOut (fun y ↦ -u * y) 1 y₀ Y =
      (pade44Numer (-u) / pade44Numer u) * y₀ := by
  let ξ := Quadrature.gaussLegendreUnitNodes 3
  let c : ℝ := y₀ / (1680 * pade44Numer u)
  let P : ℝ[X] := Polynomial.C c * gl8LinearPoly u
  have hdenom : (1680 : ℝ) * pade44Numer u ≠ 0 := by
    have hpos := pade44Numer_pos_of_nonneg hu
    positivity
  have hP0 : P.eval 0 = y₀ := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, gl8LinearPoly_eval_zero]
    dsimp only [c]
    exact div_mul_cancel₀ y₀ hdenom
  have hP1 : P.eval 1 = (pade44Numer (-u) / pade44Numer u) * y₀ := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, gl8LinearPoly_eval_one]
    dsimp only [c]
    field_simp [hdenom]
  have hPd_deg : P.derivative.natDegree ≤ 3 := by
    have hderiv : P.derivative = Polynomial.C c * (gl8LinearPoly u).derivative := by simp [P]
    rw [hderiv]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (gl8LinearPoly_deriv_natDegree_le u)
  have hY_eq := gl8StageSolution_eq hu hY
  have hnode_ode : ∀ j : Fin 4, -u * Y j = P.derivative.eval (ξ j) := fun j ↦ by
    have hderiv : P.derivative = Polynomial.C c * (gl8LinearPoly u).derivative := by simp [P]
    rw [hY_eq, hderiv, Polynomial.eval_mul, Polynomial.eval_C]
    have hode := gl8LinearPoly_ode_eval u (ξ j)
    have hroot : (Quadrature.shiftedLegendreReal 4).eval (ξ j) = 0 :=
      Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes 3 j
    rw [hroot, mul_zero] at hode
    have hstep : (gl8LinearPoly u).derivative.eval (ξ j) = -u * (gl8LinearPoly u).eval (ξ j) := by
      linarith
    rw [hstep]
    dsimp only [c]
    ring
  rw [stageOut_apply, gaussCollocation_weights_eq_gaussLegendreUnitRule]
  have hsum : (∑ j : Fin 4, (Quadrature.gaussLegendreUnitRule 3).weights j • (-u * Y j)) =
      ∫ t in (0 : ℝ)..1, P.derivative.eval t := by
    rw [← (Quadrature.isExactOfDegree_gaussLegendreUnitRule 3) P.derivative (by omega),
      Quadrature.UnitRule.eval_apply]
    simp only [Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hnode_ode j]
  rw [one_smul, hsum, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ P.hasDerivAt s)
    (P.derivative.continuous.intervalIntegrable _ _), hP0, hP1, add_sub_cancel]

/-- **Exact `O(u^5)` embedded error estimate for the zero-node extension of 4-stage
Gauss–Legendre (GL8)**: for `0 ≤ u`, any `γ₀ : ℝ`, any order-4 embedded weights `bHat`, and any
extended stage solution `Y` for `y' = -u y` at step `h = 1`, the embedded error estimator equals
`-(γ₀ * u ^ 5 / (1680 * pade44Numer u)) * y₀`. -/
theorem gaussCollocation_three_extended_errorEstimate_linear_nonpos {u γ₀ y₀ : ℝ}
    {bHat : Fin 4 → ℝ} {Y : Fin 5 → ℝ} (hu : 0 ≤ u)
    (hb : ((gaussCollocation 3).extendWithZeroNode
      γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo 4)
    (hY : ((gaussCollocation 3).extendWithZeroNode
      γ₀ bHat).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y) :
    ((gaussCollocation 3).extendWithZeroNode
      γ₀ bHat).errorEstimate (fun y ↦ -u * y) 1 y₀ Y =
      -(γ₀ * u ^ 5 / (1680 * pade44Numer u)) * y₀ := by
  have hY_base :
      (gaussCollocation 3).IsStageSolution (fun y ↦ -u * y) 1 y₀ (fun i ↦ Y i.succ) :=
    ((extendWithZeroNode_isStageSolution_iff (gaussCollocation 3) γ₀ bHat
      (fun y ↦ -u * y) 1 y₀ Y).mp hY).2
  have hY_eq := gl8StageSolution_eq hu hY_base
  let ξ := Quadrature.gaussLegendreUnitNodes 3
  let c : ℝ := y₀ / (1680 * pade44Numer u)
  have hbase_ord : (gaussCollocation 3).HasQuadratureOrderUpTo 4 :=
    hasQuadratureOrderUpTo_iff_hasQuadratureOrder.mpr
      ((gaussCollocation_hasQuadratureOrder 3).mono (by omega))
  have htail_deg : (gl8TailPoly u).natDegree < 4 :=
    Nat.lt_succ_of_le (gl8TailPoly_natDegree_le u)
  have hint_emb := hb.sum_weights_mul_eval_poly htail_deg
  have hint_base := hbase_ord.sum_weights_mul_eval_poly htail_deg
  rw [Fin.sum_univ_succ] at hint_emb
  simp only [EmbeddedButcherTableau.embeddedTableau_weights,
    EmbeddedButcherTableau.embeddedTableau_nodes, extendWithZeroNode_embeddedWeights_zero,
    extendWithZeroNode_nodes_zero, extendWithZeroNode_embeddedWeights_succ,
    extendWithZeroNode_nodes_succ, gaussCollocation_nodes_apply] at hint_emb hint_base
  have htail_diff : γ₀ * (gl8TailPoly u).eval 0 +
      ∑ i : Fin 4, (bHat i - (gaussCollocation 3).weights i) * (gl8TailPoly u).eval (ξ i) = 0 := by
    have hsub :
        ∑ i : Fin 4, (bHat i - (gaussCollocation 3).weights i) * (gl8TailPoly u).eval (ξ i) =
        (∑ i : Fin 4, bHat i * (gl8TailPoly u).eval (ξ i)) -
          ∑ i : Fin 4, (gaussCollocation 3).weights i * (gl8TailPoly u).eval (ξ i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]
    linarith
  have hL4_zero : (Quadrature.shiftedLegendreReal 4).eval 0 = 1 := by
    rw [shiftedLegendreReal_four_eq]
    simp
  have hL4_node : ∀ i : Fin 4, (Quadrature.shiftedLegendreReal 4).eval (ξ i) = 0 :=
    Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes 3
  have hQ0 : (gl8LinearPoly u).eval 0 = u ^ 4 + (gl8TailPoly u).eval 0 := by
    rw [gl8LinearPoly_split_eval, hL4_zero, mul_one]
  have hQi : ∀ i : Fin 4, (gl8LinearPoly u).eval (ξ i) = (gl8TailPoly u).eval (ξ i) := fun i ↦ by
    rw [gl8LinearPoly_split_eval, hL4_node i, mul_zero, zero_add]
  have hcomb : γ₀ * (gl8LinearPoly u).eval 0 +
      ∑ i : Fin 4, (bHat i - (gaussCollocation 3).weights i) * (gl8LinearPoly u).eval (ξ i) =
      γ₀ * u ^ 4 := by
    rw [hQ0]
    simp_rw [hQi]
    linarith
  rw [extendWithZeroNode_errorEstimate_eq hY, one_smul]
  have hy₀_eq : y₀ = c * (gl8LinearPoly u).eval 0 := by
    have hdenom : (1680 : ℝ) * pade44Numer u ≠ 0 := by
      have hpos := pade44Numer_pos_of_nonneg hu
      positivity
    rw [gl8LinearPoly_eval_zero]
    dsimp only [c]
    exact (div_mul_cancel₀ y₀ hdenom).symm
  have hsum_eq : γ₀ • (-u * y₀) +
      ∑ i : Fin 4, (bHat i - (gaussCollocation 3).weights i) • (-u * Y i.succ) =
      (-u * c) * (γ₀ * (gl8LinearPoly u).eval 0 +
        ∑ i : Fin 4, (bHat i - (gaussCollocation 3).weights i) * (gl8LinearPoly u).eval (ξ i)) := by
    have hYi : ∀ i : Fin 4, Y i.succ = c * (gl8LinearPoly u).eval (ξ i) := fun i ↦
      congrFun hY_eq i
    simp only [smul_eq_mul]
    simp_rw [hYi]
    rw [hy₀_eq, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, hcomb]
  dsimp only [c]
  ring

/-- **Joint non-vacuity witness for the extended 4-stage Gauss–Legendre error estimator**: for
every `0 ≤ u`, `γ₀ : ℝ`, and `y₀ : ℝ`, there exist embedded weights `bHat : Fin 4 → ℝ` and
extended stage values `Y : Fin 5 → ℝ` satisfying both order-4 embedded quadrature accuracy and the
extended stage equations, realizing the exact `-(γ₀ * u ^ 5 / (1680 * pade44Numer u)) * y₀`
embedded error estimate. -/
theorem exists_gaussCollocation_three_extended_errorEstimate_witness {u : ℝ} (hu : 0 ≤ u)
    (γ₀ y₀ : ℝ) :
    ∃ (bHat : Fin 4 → ℝ) (Y : Fin 5 → ℝ),
      ((gaussCollocation 3).extendWithZeroNode γ₀ bHat).embeddedTableau.HasQuadratureOrderUpTo 4 ∧
        ((gaussCollocation 3).extendWithZeroNode γ₀ bHat).IsStageSolution (fun y ↦ -u * y) 1 y₀ Y ∧
        ((gaussCollocation 3).extendWithZeroNode γ₀ bHat).errorEstimate (fun y ↦ -u * y) 1 y₀ Y =
          -(γ₀ * u ^ 5 / (1680 * pade44Numer u)) * y₀ := by
  obtain ⟨bHat, hb, -⟩ := existsUnique_embeddedWeights_hasQuadratureOrderUpTo
    (T := gaussCollocation 3) (by omega) (Quadrature.injective_gaussLegendreUnitNodes 3) γ₀
  obtain ⟨Y_base, hY_base, -⟩ := existsUnique_gaussCollocation_three_linear_nonpos hu y₀
  have hY_ext : ((gaussCollocation 3).extendWithZeroNode γ₀ bHat).IsStageSolution
      (fun y ↦ -u * y) 1 y₀ (Fin.cases y₀ Y_base) :=
    (extendWithZeroNode_isStageSolution_iff (gaussCollocation 3) γ₀ bHat
      (fun y ↦ -u * y) 1 y₀ (Fin.cases y₀ Y_base)).mpr ⟨rfl, by simpa using hY_base⟩
  exact ⟨bHat, Fin.cases y₀ Y_base, hb, hY_ext,
    gaussCollocation_three_extended_errorEstimate_linear_nonpos hu hb hY_ext⟩

end GaussCollocationPade44
