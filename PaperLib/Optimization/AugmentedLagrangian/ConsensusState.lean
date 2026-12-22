/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consensus ADMM State Space, Weighted Seminorms, and Saddle Optimality

Universe-polymorphic primal--dual state space, diagonal-weighted quadratic forms, skew-symmetric
variational operator, and saddle-point optimality theory for distributed consensus optimization
over finite worker and coordinate index types `(J D : Type*)`, proved under standard Lean axioms.

## Main declarations

- **Consensus state space and ergodic averages**:
  `Optimization.ConsensusADMM.State`, `Optimization.ConsensusADMM.avgState`.
- **Diagonal-weighted norms and primal--dual metric seminorm**:
  `Optimization.ConsensusADMM.diagWeightNormSq`,
  `Optimization.ConsensusADMM.invDiagWeightNormSq`,
  `Optimization.ConsensusADMM.consensusWeightNormSq`,
  `Optimization.ConsensusADMM.metricSeminormSq`,
  `Optimization.ConsensusADMM.diagWeightNormSq_eq_dotProduct_diagonal`,
  `Optimization.ConsensusADMM.invDiagWeightNormSq_eq_dotProduct_diagonal`,
  `Optimization.ConsensusADMM.consensusWeightNormSq_eq_dotProduct_diagonal`.
- **Variational operator and skew-symmetry**:
  `Optimization.ConsensusADMM.totalObj`, `Optimization.ConsensusADMM.viOperator`,
  `Optimization.ConsensusADMM.stateInner`,
  `Optimization.ConsensusADMM.stateInner_viOperator_self`,
  `Optimization.ConsensusADMM.stateInner_sub_viOperator_eq`.
- **Saddle optimality and consensus reformulation**:
  `Optimization.ConsensusADMM.consensusFeasibleSet`,
  `Optimization.ConsensusADMM.isMinOn_consensusFeasibleSet_iff`,
  `Optimization.ConsensusADMM.IsSaddleOptimal`,
  `Optimization.ConsensusADMM.IsSaddleOptimal.vi_nonneg`,
  `Optimization.ConsensusADMM.IsSaddleOptimal.isMinOn_consensus`.

## References

* Jianping Ye, Caleb Wan, Samy Wu Fung, *Adaptive Uncertainty-Weighted ADMM for Distributed
  Optimization*, arXiv:2109.01089 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace Optimization.ConsensusADMM

/-! ### Primal--Dual State Space and Ergodic Averages -/

section AlgebraicState

variable {J D : Type*}

/-- Primal--dual consensus state `y = (u; v; λ)` indexed by worker type `J` and coordinate type
`D`, storing local primal variables `u : J → D → ℝ`, global consensus variable `v : D → ℝ`, and
dual multipliers `lam : J → D → ℝ`. -/
@[ext]
structure State (J D : Type*) where
  /-- Local primal variables `u_j : D → ℝ` for each worker `j : J`. -/
  u : J → D → ℝ
  /-- Global consensus variable `v : D → ℝ`. -/
  v : D → ℝ
  /-- Dual multipliers `λ_j : D → ℝ` for each worker `j : J`. -/
  lam : J → D → ℝ

/-- Pointwise addition of consensus states. -/
instance instAddState : Add (State J D) where
  add y₁ y₂ := ⟨fun j d ↦ y₁.u j d + y₂.u j d, fun d ↦ y₁.v d + y₂.v d,
    fun j d ↦ y₁.lam j d + y₂.lam j d⟩

/-- Pointwise subtraction of consensus states. -/
instance instSubState : Sub (State J D) where
  sub y₁ y₂ := ⟨fun j d ↦ y₁.u j d - y₂.u j d, fun d ↦ y₁.v d - y₂.v d,
    fun j d ↦ y₁.lam j d - y₂.lam j d⟩

/-- Zero consensus state. -/
instance instZeroState : Zero (State J D) where
  zero := ⟨0, 0, 0⟩

/-- Pointwise negation of consensus states. -/
instance instNegState : Neg (State J D) where
  neg y := ⟨fun j d ↦ -y.u j d, fun d ↦ -y.v d, fun j d ↦ -y.lam j d⟩

/-- Real scalar multiplication on consensus states. -/
instance instSMulState : SMul ℝ (State J D) where
  smul c y := ⟨fun j d ↦ c * y.u j d, fun d ↦ c * y.v d, fun j d ↦ c * y.lam j d⟩

@[simp, grind =] theorem add_u (y₁ y₂ : State J D) (j : J) (d : D) :
    (y₁ + y₂).u j d = y₁.u j d + y₂.u j d := by rfl

@[simp, grind =] theorem add_v (y₁ y₂ : State J D) (d : D) :
    (y₁ + y₂).v d = y₁.v d + y₂.v d := by rfl

@[simp, grind =] theorem add_lam (y₁ y₂ : State J D) (j : J) (d : D) :
    (y₁ + y₂).lam j d = y₁.lam j d + y₂.lam j d := by rfl

@[simp, grind =] theorem sub_u (y₁ y₂ : State J D) (j : J) (d : D) :
    (y₁ - y₂).u j d = y₁.u j d - y₂.u j d := by rfl

@[simp, grind =] theorem sub_v (y₁ y₂ : State J D) (d : D) :
    (y₁ - y₂).v d = y₁.v d - y₂.v d := by rfl

@[simp, grind =] theorem sub_lam (y₁ y₂ : State J D) (j : J) (d : D) :
    (y₁ - y₂).lam j d = y₁.lam j d - y₂.lam j d := by rfl

@[simp, grind =] theorem zero_u (j : J) (d : D) :
    (0 : State J D).u j d = 0 := by rfl

@[simp, grind =] theorem zero_v (d : D) :
    (0 : State J D).v d = 0 := by rfl

@[simp, grind =] theorem zero_lam (j : J) (d : D) :
    (0 : State J D).lam j d = 0 := by rfl

@[simp, grind =] theorem neg_u (y : State J D) (j : J) (d : D) :
    (-y).u j d = -y.u j d := by rfl

@[simp, grind =] theorem neg_v (y : State J D) (d : D) :
    (-y).v d = -y.v d := by rfl

@[simp, grind =] theorem neg_lam (y : State J D) (j : J) (d : D) :
    (-y).lam j d = -y.lam j d := by rfl

@[simp, grind =] theorem smul_u (c : ℝ) (y : State J D) (j : J) (d : D) :
    (c • y).u j d = c * y.u j d := by rfl

@[simp, grind =] theorem smul_v (c : ℝ) (y : State J D) (d : D) :
    (c • y).v d = c * y.v d := by rfl

@[simp, grind =] theorem smul_lam (c : ℝ) (y : State J D) (j : J) (d : D) :
    (c • y).lam j d = c * y.lam j d := by rfl

/-- Ergodic (Cesàro) average `i⁻¹ ∑_{k=0}^{i-1} s k` of a sequence of consensus states. -/
def avgState (s : ℕ → State J D) (i : ℕ) : State J D where
  u := fun j d ↦ (∑ k ∈ Finset.range i, (s k).u j d) / (i : ℝ)
  v := fun d ↦ (∑ k ∈ Finset.range i, (s k).v d) / (i : ℝ)
  lam := fun j d ↦ (∑ k ∈ Finset.range i, (s k).lam j d) / (i : ℝ)

theorem avgState_def (s : ℕ → State J D) (i : ℕ) :
    avgState s i =
      ⟨fun j d ↦ (∑ k ∈ Finset.range i, (s k).u j d) / (i : ℝ),
       fun d ↦ (∑ k ∈ Finset.range i, (s k).v d) / (i : ℝ),
       fun j d ↦ (∑ k ∈ Finset.range i, (s k).lam j d) / (i : ℝ)⟩ := by rfl

@[simp, grind =] theorem avgState_u (s : ℕ → State J D) (i : ℕ) (j : J) (d : D) :
    (avgState s i).u j d = (∑ k ∈ Finset.range i, (s k).u j d) / (i : ℝ) := by rfl

@[simp, grind =] theorem avgState_v (s : ℕ → State J D) (i : ℕ) (d : D) :
    (avgState s i).v d = (∑ k ∈ Finset.range i, (s k).v d) / (i : ℝ) := by rfl

@[simp, grind =] theorem avgState_lam (s : ℕ → State J D) (i : ℕ) (j : J) (d : D) :
    (avgState s i).lam j d = (∑ k ∈ Finset.range i, (s k).lam j d) / (i : ℝ) := by rfl

/-- Consensus feasible subspace `{(u, v) | ∀ j d, u j d = v d}` coupling local copies `u_j` to a
common global vector `v`. -/
def consensusFeasibleSet (J D : Type*) : Set ((J → D → ℝ) × (D → ℝ)) :=
  {p | ∀ j d, p.1 j d = p.2 d}

@[simp, grind =] theorem mem_consensusFeasibleSet_iff {p : (J → D → ℝ) × (D → ℝ)} :
    p ∈ consensusFeasibleSet J D ↔ ∀ j d, p.1 j d = p.2 d := by rfl

end AlgebraicState

/-! ### Worker-Summed Consensus Objective and Variational Operator -/

section WorkerFintype

variable {J D : Type*} [Fintype J]

/-- Total separable consensus objective `φ(u, v) = ∑_j f_j(u_j) + g(v)`. -/
def totalObj (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (u : J → D → ℝ) (v : D → ℝ) : ℝ :=
  (∑ j : J, f j (u j)) + g v

theorem totalObj_def (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (u : J → D → ℝ) (v : D → ℝ) :
    totalObj f g u v = (∑ j : J, f j (u j)) + g v := by rfl

/-- Exact equivalence between unconstrained global minimization of `v ↦ ∑_j f_j(v) + g(v)` and
constrained minimization of `(u, v) ↦ φ(u, v)` over `consensusFeasibleSet J D`. -/
theorem isMinOn_consensusFeasibleSet_iff (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (vStar : D → ℝ) :
    IsMinOn (fun p : (J → D → ℝ) × (D → ℝ) ↦ totalObj f g p.1 p.2)
      (consensusFeasibleSet J D) (fun _ ↦ vStar, vStar) ↔
    IsMinOn (fun v : D → ℝ ↦ (∑ j : J, f j v) + g v) Set.univ vStar := by
  refine ⟨fun h v _ ↦ ?_, fun h p hp ↦ ?_⟩
  · have hmem : ((fun _ : J ↦ v), v) ∈ consensusFeasibleSet J D := fun _ _ ↦ rfl
    exact h hmem
  · have hu : ∀ j, p.1 j = p.2 := fun j ↦ funext (hp j)
    have hv := h (Set.mem_univ p.2)
    change totalObj f g (fun _ ↦ vStar) vStar ≤ totalObj f g p.1 p.2
    simp only [totalObj, hu]
    exact hv

/-- Linear variational operator `F(u; v; λ) = (-λ; ∑_j λ_j; (u_j - v)_j)` associated with the
consensus constraint `u_j - v = 0`. -/
def viOperator (y : State J D) : State J D where
  u := fun j d ↦ -y.lam j d
  v := fun d ↦ ∑ j : J, y.lam j d
  lam := fun j d ↦ y.u j d - y.v d

theorem viOperator_def (y : State J D) :
    viOperator y =
      ⟨fun j d ↦ -y.lam j d, fun d ↦ ∑ j : J, y.lam j d, fun j d ↦ y.u j d - y.v d⟩ := by rfl

@[simp, grind =] theorem viOperator_u (y : State J D) (j : J) (d : D) :
    (viOperator y).u j d = -y.lam j d := by rfl

@[simp, grind =] theorem viOperator_v (y : State J D) (d : D) :
    (viOperator y).v d = ∑ j : J, y.lam j d := by rfl

@[simp, grind =] theorem viOperator_lam (y : State J D) (j : J) (d : D) :
    (viOperator y).lam j d = y.u j d - y.v d := by rfl

end WorkerFintype

/-! ### Diagonal-Weighted Quadratic Forms, Skew-Symmetry, and Saddle Optimality -/

section WeightedNormsAndSaddle

variable {J D : Type*} [Fintype J] [Fintype D]

/-- Diagonal-weighted squared Euclidean norm `‖x‖_W² = ∑_j ∑_d w_{j,d} x_{j,d}²`. -/
def diagWeightNormSq (w : J → D → ℝ) (x : J → D → ℝ) : ℝ :=
  ∑ j : J, ∑ d : D, w j d * (x j d) ^ 2

theorem diagWeightNormSq_def (w x : J → D → ℝ) :
    diagWeightNormSq w x = ∑ j : J, ∑ d : D, w j d * (x j d) ^ 2 := by rfl

/-- Inverse-diagonal-weighted squared Euclidean norm `‖x‖_{W⁻¹}² = ∑_j ∑_d x_{j,d}² / w_{j,d}`. -/
def invDiagWeightNormSq (w : J → D → ℝ) (x : J → D → ℝ) : ℝ :=
  ∑ j : J, ∑ d : D, (x j d) ^ 2 / w j d

theorem invDiagWeightNormSq_def (w x : J → D → ℝ) :
    invDiagWeightNormSq w x = ∑ j : J, ∑ d : D, (x j d) ^ 2 / w j d := by rfl

/-- Consensus-block weighted squared norm `‖B v‖_W² = vᵀ (Bᵀ W B) v = ∑_j ∑_d w_{j,d} v_d²`. -/
def consensusWeightNormSq (w : J → D → ℝ) (v : D → ℝ) : ℝ :=
  ∑ j : J, ∑ d : D, w j d * (v d) ^ 2

theorem consensusWeightNormSq_def (w : J → D → ℝ) (v : D → ℝ) :
    consensusWeightNormSq w v = ∑ j : J, ∑ d : D, w j d * (v d) ^ 2 := by rfl

/-- Primal--dual metric seminorm squared `‖y‖_T² = ‖B v‖_W² + ‖λ‖_{W⁻¹}²` associated with the
block metric `T = diag(0, Bᵀ W B, W⁻¹)`. -/
def metricSeminormSq (w : J → D → ℝ) (y : State J D) : ℝ :=
  consensusWeightNormSq w y.v + invDiagWeightNormSq w y.lam

theorem metricSeminormSq_def (w : J → D → ℝ) (y : State J D) :
    metricSeminormSq w y = consensusWeightNormSq w y.v + invDiagWeightNormSq w y.lam := by rfl

/-- Matrix quadratic-form representation `‖x‖_W² = ∑_j x_jᵀ diag(w_j) x_j`. -/
theorem diagWeightNormSq_eq_dotProduct_diagonal [DecidableEq D] (w x : J → D → ℝ) :
    diagWeightNormSq w x =
      ∑ j : J, dotProduct (x j) ((Matrix.diagonal (w j)).mulVec (x j)) := by
  simp [diagWeightNormSq, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]

/-- Matrix quadratic-form representation `‖x‖_{W⁻¹}² = ∑_j x_jᵀ diag(w_j⁻¹) x_j`. -/
theorem invDiagWeightNormSq_eq_dotProduct_diagonal [DecidableEq D] (w x : J → D → ℝ) :
    invDiagWeightNormSq w x =
      ∑ j : J, dotProduct (x j) ((Matrix.diagonal fun d ↦ (w j d)⁻¹).mulVec (x j)) := by
  simp only [invDiagWeightNormSq, dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Matrix quadratic-form representation `‖B v‖_W² = vᵀ diag(∑_j w_j) v`. -/
theorem consensusWeightNormSq_eq_dotProduct_diagonal [DecidableEq D] (w : J → D → ℝ) (v : D → ℝ) :
    consensusWeightNormSq w v =
      dotProduct v ((Matrix.diagonal fun d ↦ ∑ j : J, w j d).mulVec v) := by
  simp only [consensusWeightNormSq, dotProduct, Matrix.mulVec_diagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_mul]
  ring

/-- Nonnegativity of `diagWeightNormSq` for nonnegative diagonal weights. -/
theorem diagWeightNormSq_nonneg {w : J → D → ℝ} (hw : ∀ j d, 0 ≤ w j d) (x : J → D → ℝ) :
    0 ≤ diagWeightNormSq w x :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦
    mul_nonneg (hw j d) (sq_nonneg _)

/-- Nonnegativity of `invDiagWeightNormSq` for positive diagonal weights. -/
theorem invDiagWeightNormSq_nonneg {w : J → D → ℝ} (hw : ∀ j d, 0 < w j d) (x : J → D → ℝ) :
    0 ≤ invDiagWeightNormSq w x :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦
    div_nonneg (sq_nonneg _) (hw j d).le

/-- Nonnegativity of `consensusWeightNormSq` for nonnegative diagonal weights. -/
theorem consensusWeightNormSq_nonneg {w : J → D → ℝ} (hw : ∀ j d, 0 ≤ w j d) (v : D → ℝ) :
    0 ≤ consensusWeightNormSq w v :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦
    mul_nonneg (hw j d) (sq_nonneg _)

/-- Nonnegativity of `metricSeminormSq` for positive diagonal weights. -/
theorem metricSeminormSq_nonneg {w : J → D → ℝ} (hw : ∀ j d, 0 < w j d) (y : State J D) :
    0 ≤ metricSeminormSq w y :=
  add_nonneg (consensusWeightNormSq_nonneg (fun j d ↦ (hw j d).le) y.v)
    (invDiagWeightNormSq_nonneg hw y.lam)

/-- Symmetry of `metricSeminormSq` on state differences. -/
theorem metricSeminormSq_sub_comm (w : J → D → ℝ) (y₁ y₂ : State J D) :
    metricSeminormSq w (y₁ - y₂) = metricSeminormSq w (y₂ - y₁) := by
  simp only [metricSeminormSq, consensusWeightNormSq, invDiagWeightNormSq, sub_v, sub_lam]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  · rw [sub_sq_comm]
  · rw [sub_sq_comm]

/-- Standard Euclidean inner product on the primal--dual consensus state space. -/
def stateInner (y₁ y₂ : State J D) : ℝ :=
  (∑ j : J, ∑ d : D, y₁.u j d * y₂.u j d) +
  (∑ d : D, y₁.v d * y₂.v d) +
  (∑ j : J, ∑ d : D, y₁.lam j d * y₂.lam j d)

theorem stateInner_def (y₁ y₂ : State J D) :
    stateInner y₁ y₂ =
      (∑ j : J, ∑ d : D, y₁.u j d * y₂.u j d) +
      (∑ d : D, y₁.v d * y₂.v d) +
      (∑ j : J, ∑ d : D, y₁.lam j d * y₂.lam j d) := by rfl

/-- Skew-symmetry of `viOperator`: `⟨y, F(y)⟩ = 0` for every consensus state `y`. -/
@[simp, grind =]
theorem stateInner_viOperator_self (y : State J D) :
    stateInner y (viOperator y) = 0 := by
  simp only [stateInner, viOperator_u, viOperator_v, viOperator_lam, mul_neg, mul_sub,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap : (∑ d : D, ∑ j : J, y.v d * y.lam j d) =
      ∑ j : J, ∑ d : D, y.lam j d * y.v d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  have hu : (∑ j : J, ∑ d : D, y.u j d * y.lam j d) =
      ∑ j : J, ∑ d : D, y.lam j d * y.u j d :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  rw [hswap, hu]
  ring

/-- Skew-symmetry transfer: `⟨y - y', F(y)⟩ = ⟨y - y', F(y')⟩` for all states `y, y'`. -/
theorem stateInner_sub_viOperator_eq (y y' : State J D) :
    stateInner (y - y') (viOperator y) = stateInner (y - y') (viOperator y') := by
  have hdiff : stateInner (y - y') (viOperator y) - stateInner (y - y') (viOperator y') =
      stateInner (y - y') (viOperator (y - y')) := by
    simp only [stateInner, viOperator_u, viOperator_v, viOperator_lam, sub_u, sub_v, sub_lam]
    have hv : ∑ d : D, (y.v d - y'.v d) * ∑ j : J, (y.lam j d - y'.lam j d) =
        (∑ d : D, (y.v d - y'.v d) * ∑ j : J, y.lam j d) -
        ∑ d : D, (y.v d - y'.v d) * ∑ j : J, y'.lam j d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hv]
    have hu : (∑ j : J, ∑ d : D, (y.u j d - y'.u j d) * -(y.lam j d - y'.lam j d)) =
        (∑ j : J, ∑ d : D, (y.u j d - y'.u j d) * -y.lam j d) -
        ∑ j : J, ∑ d : D, (y.u j d - y'.u j d) * -y'.lam j d := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have hlam : (∑ j : J, ∑ d : D,
          (y.lam j d - y'.lam j d) * (y.u j d - y'.u j d - (y.v d - y'.v d))) =
        (∑ j : J, ∑ d : D, (y.lam j d - y'.lam j d) * (y.u j d - y.v d)) -
        ∑ j : J, ∑ d : D, (y.lam j d - y'.lam j d) * (y'.u j d - y'.v d) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hu, hlam]
    ring
  rw [stateInner_viOperator_self] at hdiff
  linarith

/-- Primal--dual saddle optimality of `yStar = (u*; v*; λ*)` for consensus minimization of
`∑_j f_j(u_j) + g(v)` subject to `u_j = v`: consensus feasibility `u*_j = v*`, local subgradient
inclusion `λ*_j ∈ ∂f_j(u*_j)`, and global subgradient inclusion `-∑_j λ*_j ∈ ∂g(v*)`. -/
structure IsSaddleOptimal (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (yStar : State J D) : Prop where
  /-- Consensus feasibility `u*_j = v*` for every worker `j`. -/
  consensus : ∀ j d, yStar.u j d = yStar.v d
  /-- Local subgradient condition `λ*_j ∈ ∂f_j(u*_j)`. -/
  local_subgrad : ∀ j (u : D → ℝ),
    f j (yStar.u j) + ∑ d : D, yStar.lam j d * (u d - yStar.u j d) ≤ f j u
  /-- Global subgradient condition `-∑_j λ*_j ∈ ∂g(v*)`. -/
  global_subgrad : ∀ v : D → ℝ,
    g yStar.v + ∑ d : D, (-(∑ j : J, yStar.lam j d)) * (v d - yStar.v d) ≤ g v

/-- Logical characterization of `IsSaddleOptimal`. -/
theorem isSaddleOptimal_iff (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (yStar : State J D) :
    IsSaddleOptimal f g yStar ↔
      (∀ j d, yStar.u j d = yStar.v d) ∧
      (∀ j (u : D → ℝ),
        f j (yStar.u j) + ∑ d : D, yStar.lam j d * (u d - yStar.u j d) ≤ f j u) ∧
      (∀ v : D → ℝ,
        g yStar.v + ∑ d : D, (-(∑ j : J, yStar.lam j d)) * (v d - yStar.v d) ≤ g v) := by
  exact ⟨fun h ↦ ⟨h.consensus, h.local_subgrad, h.global_subgrad⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Variational inequality characterization: if `yStar` is saddle-optimal, then
`φ(u, v) - φ(u*, v*) + ⟨y - y*, F(y)⟩ ≥ 0` for every state `y`. -/
theorem IsSaddleOptimal.vi_nonneg {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {yStar : State J D} (hopt : IsSaddleOptimal f g yStar) (y : State J D) :
    0 ≤ totalObj f g y.u y.v - totalObj f g yStar.u yStar.v +
      stateInner (y - yStar) (viOperator y) := by
  rw [stateInner_sub_viOperator_eq]
  have hf : ∑ j : J, (f j (yStar.u j) +
      ∑ d : D, yStar.lam j d * (y.u j d - yStar.u j d)) ≤ ∑ j : J, f j (y.u j) :=
    Finset.sum_le_sum fun j _ ↦ hopt.local_subgrad j (y.u j)
  have hg := hopt.global_subgrad y.v
  have hinner : stateInner (y - yStar) (viOperator yStar) =
      -(∑ j : J, ∑ d : D, yStar.lam j d * (y.u j d - yStar.u j d)) +
      ∑ d : D, (y.v d - yStar.v d) * ∑ j : J, yStar.lam j d := by
    simp only [stateInner, viOperator_u, viOperator_v, viOperator_lam, sub_u, sub_v, sub_lam]
    have hcons : ∑ j : J, ∑ d : D,
        (y.lam j d - yStar.lam j d) * (yStar.u j d - yStar.v d) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        rw [hopt.consensus j d, sub_self, mul_zero]
    rw [hcons, add_zero]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hg_rewrite : ∑ d : D, (-(∑ j : J, yStar.lam j d)) * (y.v d - yStar.v d) =
      -(∑ d : D, (y.v d - yStar.v d) * ∑ j : J, yStar.lam j d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [Finset.sum_add_distrib] at hf
  rw [hg_rewrite] at hg
  rw [totalObj_def, totalObj_def, hinner]
  linarith

/-- If `yStar` is saddle-optimal, then `yStar.v` globally minimizes the original distributed
consensus objective `v ↦ ∑_j f_j(v) + g(v)`. -/
theorem IsSaddleOptimal.isMinOn_consensus {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {yStar : State J D} (hopt : IsSaddleOptimal f g yStar) :
    IsMinOn (fun v ↦ (∑ j : J, f j v) + g v) Set.univ yStar.v := by
  intro v _
  have hvi := hopt.vi_nonneg ⟨fun _ ↦ v, v, yStar.lam⟩
  have hcons_u : ∀ j, yStar.u j = yStar.v := fun j ↦ funext (hopt.consensus j)
  have hinner : stateInner (⟨fun _ ↦ v, v, yStar.lam⟩ - yStar)
      (viOperator ⟨fun _ ↦ v, v, yStar.lam⟩) = 0 := by
    rw [stateInner_sub_viOperator_eq]
    simp only [stateInner, viOperator_u, viOperator_v, viOperator_lam, sub_u, sub_v, sub_lam]
    have h1 : ∑ j : J, ∑ d : D, (v d - yStar.u j d) * -yStar.lam j d =
        -(∑ d : D, (v d - yStar.v d) * ∑ j : J, yStar.lam j d) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hopt.consensus j d]; ring
    have h2 : ∑ j : J, ∑ d : D,
        (yStar.lam j d - yStar.lam j d) * (yStar.u j d - yStar.v d) = 0 := by
      simp
    rw [h1, h2]
    ring
  simp only [totalObj_def, hcons_u, hinner, add_zero] at hvi
  change (∑ j : J, f j yStar.v) + g yStar.v ≤ (∑ j : J, f j v) + g v
  linarith

end WeightedNormsAndSaddle

end Optimization.ConsensusADMM
