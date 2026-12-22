module

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.InvariantSet

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Steady-State-Aware Model Predictive Control: Plant, Terminal Law, and Problem Formulation

Core definitions and algebraic identities for discrete-time linear-quadratic steady-state-aware
Model Predictive Control (MPC) on canonical `Matrix` carriers over $\mathbb{R}$:

1. **Matrix quadratic form (`SteadyStateMPC.quadForm`)**: weighted quadratic norm
   $\|v\|_Q^2 = v \cdot (Q v)$ with zero, negation, scaling, symmetric polarization
   (`quadForm_add`, `quadForm_sub`), positive (semi)definiteness, and coercive Euclidean lower
   bound (`exists_pos_mul_dotProduct_le_quadForm`).
2. **Tracking plant and well-posedness (`SteadyStateMPC.TrackingPlant`,
   `SteadyStateMPC.TrackingPlant.IsWellPosed`)**: discrete-time LTI plant $(A, B, C)$, steady-state
   target parametrization $(M, L, W)$, prediction horizon $N$, stage/terminal/tracking/target
   weights $(Q_x, Q_u, Q_N, Q_r, Q_{fx}, Q_{fu})$, constraint sets $(\mathcal{U}, \Omega)$, and
   well-posedness bundling $N > 0$, steady-state consistency $A M + B W = M$ and $C M = L$,
   weight definiteness, and stabilizing DARE solvability.
3. **Terminal feedback controller and terminal constraint set**: LQR terminal gain
   `SteadyStateMPC.terminalGain`, affine steady-state-tracking terminal law
   `SteadyStateMPC.terminalControl`, closed-loop matrix `SteadyStateMPC.terminalClosedLoopMat`
   with Schur stability (`isSchurStable_terminalClosedLoopMat`), closed-loop rollout
   `SteadyStateMPC.terminalRollout`, predicted terminal control
   `SteadyStateMPC.terminalPredControl` with closed-form powers and $W = 0$ telescoping sum
   representations (`terminalRollout_sub_eq`, `terminalPredControl_eq`,
   `terminalPredControl_eq_sum_of_W_eq_zero`), and finite-horizon admissible terminal set
   `SteadyStateMPC.terminalSet`.
4. **Finite-horizon prediction rollout, objective, feasibility, and optimality**:
   zero-padded control extension `SteadyStateMPC.extendControl`, predicted trajectory
   `SteadyStateMPC.predState`, steady-state-aware MPC cost `SteadyStateMPC.cost` (with
   nonnegativity `cost_nonneg` and $W = 0, u_{\mathrm{des}} = 0$ simplification
   `cost_of_W_eq_zero_of_u_des_eq_zero`), feasibility `SteadyStateMPC.IsFeasible`, optimality
   `SteadyStateMPC.IsOptimal`, and a concrete two-state well-posedness and optimality witness.

## Main declarations

- `SteadyStateMPC.quadForm`, `SteadyStateMPC.quadForm_def`, `SteadyStateMPC.quadForm_apply`,
  `SteadyStateMPC.quadForm_zero_right`, `SteadyStateMPC.quadForm_zero_left`,
  `SteadyStateMPC.quadForm_neg`, `SteadyStateMPC.quadForm_smul`, `SteadyStateMPC.quadForm_add`,
  `SteadyStateMPC.quadForm_sub`, `SteadyStateMPC.quadForm_sub_comm`,
  `SteadyStateMPC.quadForm_nonneg`, `SteadyStateMPC.quadForm_pos`,
  `SteadyStateMPC.quadForm_eq_zero_iff`,
  `SteadyStateMPC.exists_pos_mul_dotProduct_le_quadForm`.
- `SteadyStateMPC.TrackingPlant`, `SteadyStateMPC.TrackingPlant.IsWellPosed`,
  `SteadyStateMPC.TrackingPlant.isWellPosed_def`, `SteadyStateMPC.TrackingPlant.isWellPosed_iff`.
- `SteadyStateMPC.terminalGain`, `SteadyStateMPC.terminalControl`,
  `SteadyStateMPC.terminalClosedLoopMat`, `SteadyStateMPC.isSchurStable_terminalClosedLoopMat`,
  `SteadyStateMPC.terminalStep`, `SteadyStateMPC.terminalRollout`,
  `SteadyStateMPC.terminalPredControl`, `SteadyStateMPC.terminalRollout_sub_eq`,
  `SteadyStateMPC.terminalPredControl_eq`,
  `SteadyStateMPC.terminalPredControl_eq_sum_of_W_eq_zero`, `SteadyStateMPC.terminalSet`,
  `SteadyStateMPC.steady_state_mem_terminalSet`.
- `SteadyStateMPC.extendControl`, `SteadyStateMPC.predState`, `SteadyStateMPC.predState_eq_of_le`,
  `SteadyStateMPC.predState_congr`, `SteadyStateMPC.predState_steady_state`,
  `SteadyStateMPC.cost`, `SteadyStateMPC.cost_nonneg`,
  `SteadyStateMPC.cost_of_W_eq_zero_of_u_des_eq_zero`, `SteadyStateMPC.IsFeasible`,
  `SteadyStateMPC.IsOptimal`, `SteadyStateMPC.isOptimal_of_isFeasible_of_cost_eq_zero`,
  `SteadyStateMPC.isOptimal_steady_state`.
- `SteadyStateMPC.exampleTrackingPlant`, `SteadyStateMPC.isWellPosed_exampleTrackingPlant`,
  `SteadyStateMPC.isOptimal_exampleTrackingPlant_steady_state`.

## References

* Mohsen Amiri, Mehdi Hosseinzadeh, *Closed-Loop Model Identification and MPC-based Navigation
  of Quadcopters: A Case Study of Parrot Bebop 2*, arXiv:2404.07267 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace SteadyStateMPC

/-! ### 1. Matrix quadratic form -/

section QuadForm

variable {n : Type*} [Fintype n]

/-- Weighted quadratic form $\|v\|_Q^2 = v \cdot (Q v)$ associated with a real square matrix
`Q : Matrix n n ℝ` and vector `v : n → ℝ`. -/
def quadForm (Q : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ (Q *ᵥ v)

/-- Definitional formula for `SteadyStateMPC.quadForm`. -/
theorem quadForm_def (Q : Matrix n n ℝ) (v : n → ℝ) :
    quadForm Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

/-- Pointwise evaluation of `SteadyStateMPC.quadForm`. -/
@[simp, grind =]
lemma quadForm_apply (Q : Matrix n n ℝ) (v : n → ℝ) :
    quadForm Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

/-- Quadratic form evaluated at the zero vector vanishes. -/
theorem quadForm_zero_right (Q : Matrix n n ℝ) : quadForm Q 0 = 0 := by
  simp

/-- Quadratic form of the zero matrix vanishes identically. -/
theorem quadForm_zero_left (v : n → ℝ) : quadForm (0 : Matrix n n ℝ) v = 0 := by
  simp

/-- Quadratic form is invariant under vector negation: $\|{-v}\|_Q^2 = \|v\|_Q^2$. -/
theorem quadForm_neg (Q : Matrix n n ℝ) (v : n → ℝ) : quadForm Q (-v) = quadForm Q v := by
  simp [Matrix.mulVec_neg]

/-- Quadratic homogeneity under scalar multiplication: $\|c v\|_Q^2 = c^2 \|v\|_Q^2$. -/
theorem quadForm_smul (Q : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) :
    quadForm Q (c • v) = c ^ 2 * quadForm Q v := by
  simp only [quadForm_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Polarization expansion for `quadForm Q (u + v)` when `Q` is symmetric. -/
theorem quadForm_add {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (u v : n → ℝ) :
    quadForm Q (u + v) = quadForm Q u + quadForm Q v + 2 * (u ⬝ᵥ (Q *ᵥ v)) :=
  hQ.add_dotProduct_mulVec_add u v

/-- Polarization expansion for `quadForm Q (u - v)` when `Q` is symmetric. -/
theorem quadForm_sub {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (u v : n → ℝ) :
    quadForm Q (u - v) = quadForm Q u + quadForm Q v - 2 * (u ⬝ᵥ (Q *ᵥ v)) :=
  hQ.sub_dotProduct_mulVec_sub u v

/-- Symmetry of `quadForm Q (u - v)` in `u` and `v`. -/
theorem quadForm_sub_comm (Q : Matrix n n ℝ) (u v : n → ℝ) :
    quadForm Q (u - v) = quadForm Q (v - u) := by
  rw [← neg_sub u v, quadForm_neg]

/-- Nonnegativity of `quadForm Q v` when `Q` is positive semidefinite. -/
theorem quadForm_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (v : n → ℝ) :
    0 ≤ quadForm Q v := by
  simpa only [quadForm_apply, star_trivial] using hQ.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadForm Q v` for nonzero `v` when `Q` is positive definite. -/
theorem quadForm_pos {Q : Matrix n n ℝ} (hQ : Q.PosDef) {v : n → ℝ} (hv : v ≠ 0) :
    0 < quadForm Q v := by
  simpa only [quadForm_apply, star_trivial] using hQ.dotProduct_mulVec_pos hv

/-- Definiteness characterization: for `Q.PosDef`, `quadForm Q v = 0` iff `v = 0`. -/
theorem quadForm_eq_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) (v : n → ℝ) :
    quadForm Q v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hQv : Q *ᵥ v = 0 := hQ.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hQ.mulVec_injective (by simpa using hQv)

/-- Coercive Euclidean lower bound for a positive-definite quadratic form: there exists `μ > 0`
such that `μ * (v ⬝ᵥ v) ≤ quadForm Q v` for all `v : n → ℝ`. -/
theorem exists_pos_mul_dotProduct_le_quadForm {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v : n → ℝ, μ * (v ⬝ᵥ v) ≤ quadForm Q v := by
  classical
  have hnorm_sq : ∀ v : n → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := fun v ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨μ, hμ, fun v ↦ ?_⟩
  simpa [quadForm_apply, hnorm_sq, Matrix.toQuadraticForm'_apply] using
    (hbds () (WithLp.toLp 2 v)).1

end QuadForm

/-! ### 2. Steady-state-aware MPC plant and well-posedness -/

/-- Discrete-time linear-quadratic steady-state-aware MPC plant bundling system matrices
`(A, B, C)`, steady-state manifold parametrization `(M, L, W)`, prediction horizon `N`, quadratic
cost matrices `(Qx, Qu, QN, Qr, Qfx, Qfu)`, and input/terminal constraint sets `(U, Omega)`. -/
@[ext]
structure TrackingPlant (n_x n_u n_y n_θ : Type*)
    [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ] where
  /-- State transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix n_x n_x ℝ
  /-- Input matrix $B \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix n_x n_u ℝ
  /-- Output matrix $C \in \mathbb{R}^{n_y \times n_x}$. -/
  C : Matrix n_y n_x ℝ
  /-- Steady-state state parametrization matrix $M \in \mathbb{R}^{n_x \times n_\theta}$. -/
  M : Matrix n_x n_θ ℝ
  /-- Steady-state output parametrization matrix $L \in \mathbb{R}^{n_y \times n_\theta}$. -/
  L : Matrix n_y n_θ ℝ
  /-- Steady-state input parametrization matrix $W \in \mathbb{R}^{n_u \times n_\theta}$. -/
  W : Matrix n_u n_θ ℝ
  /-- Prediction horizon $N \in \mathbb{N}$. -/
  N : ℕ
  /-- Stage state weighting matrix $Q_x \in \mathbb{R}^{n_x \times n_x}$. -/
  Qx : Matrix n_x n_x ℝ
  /-- Stage input weighting matrix $Q_u \in \mathbb{R}^{n_u \times n_u}$. -/
  Qu : Matrix n_u n_u ℝ
  /-- Terminal state weighting matrix $Q_N \in \mathbb{R}^{n_x \times n_x}$. -/
  QN : Matrix n_x n_x ℝ
  /-- Output reference tracking weighting matrix $Q_r \in \mathbb{R}^{n_y \times n_y}$. -/
  Qr : Matrix n_y n_y ℝ
  /-- Steady-state state deviation weighting matrix $Q_{fx} \in \mathbb{R}^{n_x \times n_x}$. -/
  Qfx : Matrix n_x n_x ℝ
  /-- Steady-state input deviation weighting matrix $Q_{fu} \in \mathbb{R}^{n_u \times n_u}$. -/
  Qfu : Matrix n_u n_u ℝ
  /-- Control input constraint set $\mathcal{U} \subseteq \mathbb{R}^{n_u}$. -/
  U : Set (n_u → ℝ)
  /-- Joint terminal state-parameter constraint set
  $\Omega \subseteq \mathbb{R}^{n_x} \times \mathbb{R}^{n_\theta}$. -/
  Omega : Set ((n_x → ℝ) × (n_θ → ℝ))

namespace TrackingPlant

section WellPosed

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]
  [DecidableEq n_x] [DecidableEq n_u]

/-- Well-posedness predicate for a steady-state-aware MPC `TrackingPlant`: positive prediction
horizon `0 < sys.N`, steady-state subspace invariance `sys.A * sys.M + sys.B * sys.W = sys.M` and
`sys.C * sys.M = sys.L`, positive (semi)definiteness of all weighting matrices, and `sys.QN`
being a stabilizing solution of the discrete-time algebraic Riccati equation for
`(sys.A, sys.B, sys.Qx, sys.Qu)`. -/
def IsWellPosed (sys : TrackingPlant n_x n_u n_y n_θ) : Prop :=
  0 < sys.N ∧
    sys.A * sys.M + sys.B * sys.W = sys.M ∧
    sys.C * sys.M = sys.L ∧
    sys.Qx.PosSemidef ∧
    sys.Qu.PosDef ∧
    sys.QN.PosSemidef ∧
    sys.Qr.PosDef ∧
    sys.Qfx.PosSemidef ∧
    sys.Qfu.PosSemidef ∧
    Matrix.IsStabilizingDARE sys.A sys.B sys.Qx sys.Qu sys.QN

/-- Definitional unfolding of `TrackingPlant.IsWellPosed`. -/
theorem isWellPosed_def (sys : TrackingPlant n_x n_u n_y n_θ) :
    sys.IsWellPosed =
      (0 < sys.N ∧
        sys.A * sys.M + sys.B * sys.W = sys.M ∧
        sys.C * sys.M = sys.L ∧
        sys.Qx.PosSemidef ∧
        sys.Qu.PosDef ∧
        sys.QN.PosSemidef ∧
        sys.Qr.PosDef ∧
        sys.Qfx.PosSemidef ∧
        sys.Qfu.PosSemidef ∧
        Matrix.IsStabilizingDARE sys.A sys.B sys.Qx sys.Qu sys.QN) := rfl

/-- Characterization of `TrackingPlant.IsWellPosed`. -/
@[simp, grind =]
lemma isWellPosed_iff {sys : TrackingPlant n_x n_u n_y n_θ} :
    sys.IsWellPosed ↔
      0 < sys.N ∧
        sys.A * sys.M + sys.B * sys.W = sys.M ∧
        sys.C * sys.M = sys.L ∧
        sys.Qx.PosSemidef ∧
        sys.Qu.PosDef ∧
        sys.QN.PosSemidef ∧
        sys.Qr.PosDef ∧
        sys.Qfx.PosSemidef ∧
        sys.Qfu.PosSemidef ∧
        Matrix.IsStabilizingDARE sys.A sys.B sys.Qx sys.Qu sys.QN :=
  Iff.rfl

namespace IsWellPosed

variable {sys : TrackingPlant n_x n_u n_y n_θ}

/-- Positive prediction horizon `0 < sys.N` from `sys.IsWellPosed`. -/
lemma N_pos (h : sys.IsWellPosed) : 0 < sys.N := h.1

/-- Steady-state state equation `sys.A * sys.M + sys.B * sys.W = sys.M` from `sys.IsWellPosed`. -/
lemma steady_state_eq (h : sys.IsWellPosed) :
    sys.A * sys.M + sys.B * sys.W = sys.M := h.2.1

/-- Steady-state output equation `sys.C * sys.M = sys.L` from `sys.IsWellPosed`. -/
lemma steady_output_eq (h : sys.IsWellPosed) : sys.C * sys.M = sys.L := h.2.2.1

/-- Positive semidefiniteness of `sys.Qx` from `sys.IsWellPosed`. -/
lemma posSemidef_Qx (h : sys.IsWellPosed) : sys.Qx.PosSemidef := h.2.2.2.1

/-- Positive definiteness of `sys.Qu` from `sys.IsWellPosed`. -/
lemma posDef_Qu (h : sys.IsWellPosed) : sys.Qu.PosDef := h.2.2.2.2.1

/-- Positive semidefiniteness of `sys.QN` from `sys.IsWellPosed`. -/
lemma posSemidef_QN (h : sys.IsWellPosed) : sys.QN.PosSemidef := h.2.2.2.2.2.1

/-- Positive definiteness of `sys.Qr` from `sys.IsWellPosed`. -/
lemma posDef_Qr (h : sys.IsWellPosed) : sys.Qr.PosDef := h.2.2.2.2.2.2.1

/-- Positive semidefiniteness of `sys.Qfx` from `sys.IsWellPosed`. -/
lemma posSemidef_Qfx (h : sys.IsWellPosed) : sys.Qfx.PosSemidef := h.2.2.2.2.2.2.2.1

/-- Positive semidefiniteness of `sys.Qfu` from `sys.IsWellPosed`. -/
lemma posSemidef_Qfu (h : sys.IsWellPosed) : sys.Qfu.PosSemidef := h.2.2.2.2.2.2.2.2.1

/-- Stabilizing DARE certificate for `(sys.A, sys.B, sys.Qx, sys.Qu, sys.QN)`. -/
lemma isStabilizingDARE (h : sys.IsWellPosed) :
    Matrix.IsStabilizingDARE sys.A sys.B sys.Qx sys.Qu sys.QN := h.2.2.2.2.2.2.2.2.2

/-- Riccati equation `Matrix.riccatiStep sys.A sys.B sys.Qx sys.Qu sys.QN = sys.QN`. -/
lemma dare_eq (h : sys.IsWellPosed) :
    Matrix.riccatiStep sys.A sys.B sys.Qx sys.Qu sys.QN = sys.QN :=
  (Matrix.isStabilizingDARE_iff.mp h.isStabilizingDARE).2.1

/-- Symmetry of `sys.Qx` from `sys.IsWellPosed`. -/
lemma isSymm_Qx (h : sys.IsWellPosed) : sys.Qx.IsSymm :=
  h.posSemidef_Qx.isHermitian.isSymm

/-- Symmetry of `sys.Qu` from `sys.IsWellPosed`. -/
lemma isSymm_Qu (h : sys.IsWellPosed) : sys.Qu.IsSymm :=
  h.posDef_Qu.isHermitian.isSymm

/-- Symmetry of `sys.QN` from `sys.IsWellPosed`. -/
lemma isSymm_QN (h : sys.IsWellPosed) : sys.QN.IsSymm :=
  h.posSemidef_QN.isHermitian.isSymm

/-- Symmetry of `sys.Qr` from `sys.IsWellPosed`. -/
lemma isSymm_Qr (h : sys.IsWellPosed) : sys.Qr.IsSymm :=
  h.posDef_Qr.isHermitian.isSymm

/-- Symmetry of `sys.Qfx` from `sys.IsWellPosed`. -/
lemma isSymm_Qfx (h : sys.IsWellPosed) : sys.Qfx.IsSymm :=
  h.posSemidef_Qfx.isHermitian.isSymm

/-- Symmetry of `sys.Qfu` from `sys.IsWellPosed`. -/
lemma isSymm_Qfu (h : sys.IsWellPosed) : sys.Qfu.IsSymm :=
  h.posSemidef_Qfu.isHermitian.isSymm

end IsWellPosed

end WellPosed

end TrackingPlant

/-! ### 3. Terminal feedback controller and terminal constraint set -/

section TerminalController

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Terminal LQR state-feedback gain
$K = -(Q_u + B^\top Q_N B)^{-1} B^\top Q_N A = -K^\star(A, B, Q_u, Q_N)$. -/
noncomputable def terminalGain [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    Matrix n_u n_x ℝ :=
  - Matrix.lqrGain sys.A sys.B sys.Qu sys.QN

/-- Definitional formula for `SteadyStateMPC.terminalGain`. -/
theorem terminalGain_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    terminalGain sys = - Matrix.lqrGain sys.A sys.B sys.Qu sys.QN := rfl

/-- Entrywise evaluation of `SteadyStateMPC.terminalGain`. -/
@[simp, grind =]
lemma terminalGain_apply [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (i : n_u) (j : n_x) :
    terminalGain sys i j = (- Matrix.lqrGain sys.A sys.B sys.Qu sys.QN) i j := rfl

/-- Affine steady-state-tracking terminal feedback control law
$\kappa(x, \theta) = W \theta + K (x - M \theta)$. -/
noncomputable def terminalControl [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) : n_u → ℝ :=
  sys.W *ᵥ θ + terminalGain sys *ᵥ (x - sys.M *ᵥ θ)

/-- Curried definitional formula for `SteadyStateMPC.terminalControl`. -/
theorem terminalControl_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    terminalControl sys = fun x θ ↦ sys.W *ᵥ θ + terminalGain sys *ᵥ (x - sys.M *ᵥ θ) := rfl

/-- Pointwise evaluation of `SteadyStateMPC.terminalControl`. -/
@[simp, grind =]
lemma terminalControl_apply [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalControl sys x θ = sys.W *ᵥ θ + terminalGain sys *ᵥ (x - sys.M *ᵥ θ) := rfl

/-- At steady state `x = sys.M *ᵥ θ`, `terminalControl` equals `sys.W *ᵥ θ`. -/
theorem terminalControl_steady_state [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (θ : n_θ → ℝ) :
    terminalControl sys (sys.M *ᵥ θ) θ = sys.W *ᵥ θ := by
  simp

/-- Closed-loop terminal state-transition matrix $A_{\mathrm{cl}} = A + B K$. -/
noncomputable def terminalClosedLoopMat [DecidableEq n_u]
    (sys : TrackingPlant n_x n_u n_y n_θ) : Matrix n_x n_x ℝ :=
  sys.A + sys.B * terminalGain sys

/-- Definitional formula for `SteadyStateMPC.terminalClosedLoopMat`. -/
theorem terminalClosedLoopMat_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    terminalClosedLoopMat sys = sys.A + sys.B * terminalGain sys := rfl

/-- Entrywise evaluation of `SteadyStateMPC.terminalClosedLoopMat`. -/
@[simp, grind =]
lemma terminalClosedLoopMat_apply [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (i j : n_x) :
    terminalClosedLoopMat sys i j = (sys.A + sys.B * terminalGain sys) i j := rfl

/-- Rewrite `terminalClosedLoopMat sys` in terms of `Matrix.lqrGain`. -/
theorem terminalClosedLoopMat_eq_sub [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    terminalClosedLoopMat sys =
      sys.A - sys.B * Matrix.lqrGain sys.A sys.B sys.Qu sys.QN := by
  rw [terminalClosedLoopMat_def, terminalGain_def, Matrix.mul_neg, sub_eq_add_neg]

/-- Under `sys.IsWellPosed`, the closed-loop terminal matrix `terminalClosedLoopMat sys` is
Schur stable. -/
theorem isSchurStable_terminalClosedLoopMat [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (h : sys.IsWellPosed) :
    (terminalClosedLoopMat sys).IsSchurStable := by
  rw [terminalClosedLoopMat_eq_sub]
  exact (Matrix.isStabilizingDARE_iff.mp h.isStabilizingDARE).2.2

/-- Augmented closed-loop transition map `(x, θ) ↦ (A x + B κ(x, θ), θ)` on state-parameter
pairs. -/
noncomputable def terminalStep [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    (n_x → ℝ) × (n_θ → ℝ) → (n_x → ℝ) × (n_θ → ℝ) :=
  fun p ↦ (sys.A *ᵥ p.1 + sys.B *ᵥ terminalControl sys p.1 p.2, p.2)

/-- Definitional formula for `SteadyStateMPC.terminalStep`. -/
theorem terminalStep_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    terminalStep sys =
      fun p ↦ (sys.A *ᵥ p.1 + sys.B *ᵥ terminalControl sys p.1 p.2, p.2) := rfl

/-- Pointwise evaluation of `SteadyStateMPC.terminalStep`. -/
@[simp, grind =]
lemma terminalStep_apply [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (p : (n_x → ℝ) × (n_θ → ℝ)) :
    terminalStep sys p = (sys.A *ᵥ p.1 + sys.B *ᵥ terminalControl sys p.1 p.2, p.2) := rfl

/-- Closed-loop state trajectory under the terminal control law `terminalControl sys · θ`
starting from `x`. -/
noncomputable def terminalRollout [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) : ℕ → (n_x → ℝ)
  | 0 => x
  | ω + 1 =>
    let xω := terminalRollout sys x θ ω
    sys.A *ᵥ xω + sys.B *ᵥ terminalControl sys xω θ

/-- Structural `Nat.rec` characterization of `SteadyStateMPC.terminalRollout`. -/
theorem terminalRollout_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalRollout sys x θ =
      Nat.rec x (fun _ xω ↦ sys.A *ᵥ xω + sys.B *ᵥ terminalControl sys xω θ) := by
  funext ω
  induction ω with
  | zero => rfl
  | succ ω ih => simp only [terminalRollout, ih]

/-- At step `0`, `terminalRollout sys x θ 0` equals `x`. -/
@[simp, grind =]
lemma terminalRollout_zero [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalRollout sys x θ 0 = x := rfl

/-- One-step recursion for `SteadyStateMPC.terminalRollout`. -/
@[simp, grind =]
lemma terminalRollout_succ [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (ω : ℕ) :
    terminalRollout sys x θ (ω + 1) =
      sys.A *ᵥ terminalRollout sys x θ ω +
        sys.B *ᵥ terminalControl sys (terminalRollout sys x θ ω) θ := rfl

/-- Iteration of `terminalStep sys` agrees with `(terminalRollout sys x θ ω, θ)`. -/
theorem terminalStep_iterate [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (ω : ℕ) :
    (terminalStep sys)^[ω] (x, θ) = (terminalRollout sys x θ ω, θ) := by
  induction ω with
  | zero => rfl
  | succ ω ih => rw [Function.iterate_succ_apply', ih, terminalStep_apply, terminalRollout_succ]

/-- Predicted terminal control input at horizon step `ω` starting from `(x, θ)`. -/
noncomputable def terminalPredControl [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) : n_u → ℝ :=
  terminalControl sys (terminalRollout sys x θ ω) θ

/-- Definitional formula for `SteadyStateMPC.terminalPredControl`. -/
theorem terminalPredControl_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω x θ = terminalControl sys (terminalRollout sys x θ ω) θ := rfl

/-- Pointwise evaluation of `SteadyStateMPC.terminalPredControl`. -/
@[simp, grind =]
lemma terminalPredControl_apply [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω x θ = terminalControl sys (terminalRollout sys x θ ω) θ := rfl

/-- Closed-form deviation of `terminalRollout` from the steady state `sys.M *ᵥ θ`:
$x_{\mathrm{term}}(\omega) - M \theta = (A + B K)^\omega (x - M \theta)$ whenever
$A M + B W = M$. -/
theorem terminalRollout_sub_eq [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (ω : ℕ) :
    terminalRollout sys x θ ω - sys.M *ᵥ θ =
      (terminalClosedLoopMat sys ^ ω) *ᵥ (x - sys.M *ᵥ θ) := by
  induction ω with
  | zero => simp
  | succ ω ih =>
    have hMθ : sys.A *ᵥ (sys.M *ᵥ θ) + sys.B *ᵥ (sys.W *ᵥ θ) = sys.M *ᵥ θ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hss]
    rw [terminalRollout_succ, terminalControl_apply]
    have hstep :
        sys.A *ᵥ terminalRollout sys x θ ω +
            sys.B *ᵥ (sys.W *ᵥ θ + terminalGain sys *ᵥ (terminalRollout sys x θ ω - sys.M *ᵥ θ)) -
            sys.M *ᵥ θ =
          terminalClosedLoopMat sys *ᵥ (terminalRollout sys x θ ω - sys.M *ᵥ θ) := by
      simp only [terminalClosedLoopMat_def, Matrix.add_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
      linear_combination hMθ
    rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Closed-form expression for the predicted terminal control input whenever
$A M + B W = M$:
$\hat{u}(\omega \mid x, \theta) = K (A + B K)^\omega (x - M \theta) + W \theta$. -/
theorem terminalPredControl_eq [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω x θ =
      terminalGain sys *ᵥ ((terminalClosedLoopMat sys ^ ω) *ᵥ (x - sys.M *ᵥ θ)) +
        sys.W *ᵥ θ := by
  rw [terminalPredControl_apply, terminalControl_apply, terminalRollout_sub_eq hss, add_comm]

private lemma closedLoop_pow_mulVec_steady [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (hAM : sys.A * sys.M = sys.M)
    (θ : n_θ → ℝ) (ω : ℕ) :
    (terminalClosedLoopMat sys ^ ω) *ᵥ (sys.M *ᵥ θ) =
      (∑ j ∈ Finset.range ω,
        (terminalClosedLoopMat sys ^ j) *ᵥ (sys.B *ᵥ (terminalGain sys *ᵥ (sys.M *ᵥ θ)))) +
        sys.M *ᵥ θ := by
  induction ω with
  | zero => simp
  | succ ω ih =>
    have hone :
        terminalClosedLoopMat sys *ᵥ (sys.M *ᵥ θ) =
          sys.M *ᵥ θ + sys.B *ᵥ (terminalGain sys *ᵥ (sys.M *ᵥ θ)) := by
      rw [terminalClosedLoopMat_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, hAM,
        ← Matrix.mulVec_mulVec]
    have hpow :
        (terminalClosedLoopMat sys ^ (ω + 1)) *ᵥ (sys.M *ᵥ θ) =
          terminalClosedLoopMat sys *ᵥ ((terminalClosedLoopMat sys ^ ω) *ᵥ (sys.M *ᵥ θ)) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hsum :
        terminalClosedLoopMat sys *ᵥ
            (∑ j ∈ Finset.range ω,
              (terminalClosedLoopMat sys ^ j) *ᵥ
                (sys.B *ᵥ (terminalGain sys *ᵥ (sys.M *ᵥ θ)))) =
          ∑ j ∈ Finset.range ω,
            (terminalClosedLoopMat sys ^ (j + 1)) *ᵥ
              (sys.B *ᵥ (terminalGain sys *ᵥ (sys.M *ᵥ θ))) := by
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hpow, ih, Matrix.mulVec_add, hone, hsum, Finset.sum_range_succ', pow_zero,
      Matrix.one_mulVec]
    abel

/-- Telescoping sum representation of `terminalPredControl` when `sys.W = 0` and
`sys.A * sys.M = sys.M`:
$\hat{u}(\omega \mid x, \theta) = K A_{\mathrm{cl}}^\omega x -
K \sum_{j=0}^{\omega - 1} A_{\mathrm{cl}}^j B K M \theta - K M \theta$. -/
theorem terminalPredControl_eq_sum_of_W_eq_zero [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hW : sys.W = 0) (hAM : sys.A * sys.M = sys.M)
    (ω : ℕ) (x : n_x → ℝ) (θ : n_θ → ℝ) :
    terminalPredControl sys ω x θ =
      terminalGain sys *ᵥ ((terminalClosedLoopMat sys ^ ω) *ᵥ x) -
        terminalGain sys *ᵥ
          (∑ j ∈ Finset.range ω,
            (terminalClosedLoopMat sys ^ j) *ᵥ
              (sys.B *ᵥ (terminalGain sys *ᵥ (sys.M *ᵥ θ)))) -
        terminalGain sys *ᵥ (sys.M *ᵥ θ) := by
  have hss : sys.A * sys.M + sys.B * sys.W = sys.M := by simp [hW, hAM]
  rw [terminalPredControl_eq hss, hW, Matrix.zero_mulVec, add_zero, Matrix.mulVec_sub,
    Matrix.mulVec_sub, closedLoop_pow_mulVec_steady hAM θ ω, Matrix.mulVec_add]
  abel

/-- Finite-horizon admissible terminal constraint set
$\Omega_{\omega^\star} = \{(x, \theta) \mid \forall \omega \le \omega^\star,\,
\hat{u}(\omega \mid x, \theta) \in \mathcal{U}\}$. -/
noncomputable def terminalSet [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω_star : ℕ) : Set ((n_x → ℝ) × (n_θ → ℝ)) :=
  {p | ∀ ω ≤ ω_star, terminalPredControl sys ω p.1 p.2 ∈ sys.U}

/-- Definitional characterization of `SteadyStateMPC.terminalSet`. -/
theorem terminalSet_def [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ)
    (ω_star : ℕ) :
    terminalSet sys ω_star =
      {p | ∀ ω ≤ ω_star, terminalPredControl sys ω p.1 p.2 ∈ sys.U} := rfl

/-- Membership characterization of `SteadyStateMPC.terminalSet`. -/
@[simp, grind =]
lemma mem_terminalSet_iff [DecidableEq n_u] {sys : TrackingPlant n_x n_u n_y n_θ}
    {ω_star : ℕ} {p : (n_x → ℝ) × (n_θ → ℝ)} :
    p ∈ terminalSet sys ω_star ↔ ∀ ω ≤ ω_star, terminalPredControl sys ω p.1 p.2 ∈ sys.U :=
  Iff.rfl

/-- Antitonicity of `terminalSet sys` in the horizon parameter `ω_star`. -/
theorem terminalSet_antitone [DecidableEq n_u] (sys : TrackingPlant n_x n_u n_y n_θ) :
    Antitone (terminalSet sys) :=
  fun _ _ hle _ hp ω hω ↦ hp ω (hω.trans hle)

/-- Every steady-state pair `(sys.M *ᵥ θ, θ)` with `sys.W *ᵥ θ ∈ sys.U` belongs to
`terminalSet sys ω_star` for all `ω_star : ℕ`. -/
theorem steady_state_mem_terminalSet [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ}
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M)
    {θ : n_θ → ℝ} (hu : sys.W *ᵥ θ ∈ sys.U) (ω_star : ℕ) :
    (sys.M *ᵥ θ, θ) ∈ terminalSet sys ω_star := by
  intro ω _
  have hroll : ∀ k : ℕ, terminalRollout sys (sys.M *ᵥ θ) θ k = sys.M *ᵥ θ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [terminalRollout_succ, ih, terminalControl_steady_state, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hss]
  rw [terminalPredControl_apply, hroll ω, terminalControl_steady_state]
  exact hu

end TerminalController

/-! ### 4. Prediction rollout, MPC objective, feasibility, and optimality -/

section PredictionAndOptimization

variable {n_x n_u n_y n_θ : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_y] [Fintype n_θ]

/-- Zero-padded extension of a finite-horizon control sequence `u : Fin N → (n_u → ℝ)` to
`ℕ → (n_u → ℝ)`. -/
def extendControl {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ)) : ℕ → (n_u → ℝ) :=
  fun s ↦ if h : s < N then u ⟨s, h⟩ else 0

/-- Definitional formula for `SteadyStateMPC.extendControl`. -/
theorem extendControl_def {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ)) :
    extendControl u = fun s ↦ if h : s < N then u ⟨s, h⟩ else 0 := rfl

/-- Within horizon `s < N`, `extendControl u s` equals `u ⟨s, h⟩`. -/
@[simp, grind =]
lemma extendControl_of_lt {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ))
    {s : ℕ} (h : s < N) :
    extendControl u s = u ⟨s, h⟩ := by
  simp [extendControl, h]

/-- Beyond horizon `N ≤ s`, `extendControl u s` vanishes. -/
@[simp, grind =]
lemma extendControl_of_le {n_u : Type*} {N : ℕ} (u : Fin N → (n_u → ℝ))
    {s : ℕ} (h : N ≤ s) :
    extendControl u s = 0 := by
  simp [extendControl, not_lt_of_ge h]

/-- Predicted open-loop state trajectory $\hat{x}(s)$ starting from `x` under finite control
sequence `u : Fin sys.N → (n_u → ℝ)`. -/
def predState (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) (s : ℕ) : n_x → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x (extendControl u) s

/-- Definitional formula for `SteadyStateMPC.predState`. -/
theorem predState_def (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) (s : ℕ) :
    predState sys x u s = Matrix.controlTrajectory sys.A sys.B x (extendControl u) s := rfl

/-- At prediction step `0`, `predState sys x u 0` equals the initial state `x`. -/
@[simp, grind =]
lemma predState_zero (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) :
    predState sys x u 0 = x := rfl

/-- General one-step transition equation for `SteadyStateMPC.predState`. -/
theorem predState_succ (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) (s : ℕ) :
    predState sys x u (s + 1) =
      sys.A *ᵥ predState sys x u s + sys.B *ᵥ extendControl u s := rfl

/-- Within horizon `s < sys.N`, `predState sys x u (s + 1)` advances using `u ⟨s, h⟩`. -/
@[simp, grind =]
lemma predState_succ_of_lt (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) {s : ℕ} (h : s < sys.N) :
    predState sys x u (s + 1) = sys.A *ᵥ predState sys x u s + sys.B *ᵥ u ⟨s, h⟩ := by
  rw [predState_succ, extendControl_of_lt u h]

/-- Agreement of `predState sys x u s` with `Matrix.controlTrajectory sys.A sys.B x v s` for
`s ≤ sys.N` whenever `v : ℕ → (n_u → ℝ)` agrees with `u` on `k < sys.N`. -/
theorem predState_eq_of_le (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) (v : ℕ → (n_u → ℝ))
    (huv : ∀ (k : ℕ) (hk : k < sys.N), v k = u ⟨k, hk⟩)
    {s : ℕ} (hs : s ≤ sys.N) :
    predState sys x u s = Matrix.controlTrajectory sys.A sys.B x v s := by
  refine Matrix.controlTrajectory_congr fun k hk ↦ ?_
  have hkN : k < sys.N := lt_of_lt_of_le hk hs
  rw [extendControl_of_lt u hkN, huv k hkN]

/-- Strict causality of `predState`: for `s ≤ sys.N`, `predState sys x u₁ s` depends only on
inputs at steps `k < s`. -/
theorem predState_congr (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ)
    {u₁ u₂ : Fin sys.N → (n_u → ℝ)} {s : ℕ} (hs : s ≤ sys.N)
    (h : ∀ (k : ℕ) (hk : k < s),
      u₁ ⟨k, lt_of_lt_of_le hk hs⟩ = u₂ ⟨k, lt_of_lt_of_le hk hs⟩) :
    predState sys x u₁ s = predState sys x u₂ s := by
  refine Matrix.controlTrajectory_congr fun k hk ↦ ?_
  have hkN : k < sys.N := lt_of_lt_of_le hk hs
  rw [extendControl_of_lt u₁ hkN, extendControl_of_lt u₂ hkN, h k hk]

/-- Along the constant steady-state input `fun _ ↦ sys.W *ᵥ θ` starting from `sys.M *ᵥ θ`, the
predicted state remains `sys.M *ᵥ θ` for all `s ≤ sys.N` whenever
`sys.A * sys.M + sys.B * sys.W = sys.M`. -/
theorem predState_steady_state {sys : TrackingPlant n_x n_u n_y n_θ}
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M) (θ : n_θ → ℝ) {s : ℕ} (hs : s ≤ sys.N) :
    predState sys (sys.M *ᵥ θ) (fun _ ↦ sys.W *ᵥ θ) s = sys.M *ᵥ θ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hsN : s < sys.N := hs
    rw [predState_succ_of_lt sys (sys.M *ᵥ θ) _ hsN, ih (Nat.le_of_succ_le hs),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hss]

/-- Steady-state-aware MPC finite-horizon objective functional:
$$J(\theta, \mathbf{u} \mid x) = \sum_{s=0}^{N-1} \|\hat{x}(s) - M \theta\|_{Q_x}^2 +
\sum_{s=0}^{N-1} \|u(s) - W \theta\|_{Q_u}^2 + \|\hat{x}(N) - M \theta\|_{Q_N}^2 +
\|r - L \theta\|_{Q_r}^2 + \|M \theta - x_{\mathrm{des}}\|_{Q_{fx}}^2 +
\|W \theta - u_{\mathrm{des}}\|_{Q_{fu}}^2.$$ -/
def cost (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) : ℝ :=
  (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ)) +
    (∑ s : Fin sys.N, quadForm sys.Qu (u s - sys.W *ᵥ θ)) +
    quadForm sys.QN (predState sys x u sys.N - sys.M *ᵥ θ) +
    quadForm sys.Qr (r - sys.L *ᵥ θ) +
    quadForm sys.Qfx (sys.M *ᵥ θ - x_des) +
    quadForm sys.Qfu (sys.W *ᵥ θ - u_des)

/-- Definitional sum formula for `SteadyStateMPC.cost`. -/
theorem cost_def (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) :
    cost sys r x_des u_des x θ u =
      (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ)) +
        (∑ s : Fin sys.N, quadForm sys.Qu (u s - sys.W *ᵥ θ)) +
        quadForm sys.QN (predState sys x u sys.N - sys.M *ᵥ θ) +
        quadForm sys.Qr (r - sys.L *ᵥ θ) +
        quadForm sys.Qfx (sys.M *ᵥ θ - x_des) +
        quadForm sys.Qfu (sys.W *ᵥ θ - u_des) := rfl

/-- Nonnegativity of `SteadyStateMPC.cost` whenever all six weighting matrices are positive
semidefinite. -/
theorem cost_nonneg {sys : TrackingPlant n_x n_u n_y n_θ}
    (hQx : sys.Qx.PosSemidef) (hQu : sys.Qu.PosSemidef)
    (hQN : sys.QN.PosSemidef) (hQr : sys.Qr.PosSemidef)
    (hQfx : sys.Qfx.PosSemidef) (hQfu : sys.Qfu.PosSemidef)
    (r : n_y → ℝ) (x_des : n_x → ℝ) (u_des : n_u → ℝ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (u : Fin sys.N → (n_u → ℝ)) :
    0 ≤ cost sys r x_des u_des x θ u := by
  rw [cost_def]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hQx _
  · exact Finset.sum_nonneg fun s _ ↦ quadForm_nonneg hQu _
  · exact quadForm_nonneg hQN _
  · exact quadForm_nonneg hQr _
  · exact quadForm_nonneg hQfx _
  · exact quadForm_nonneg hQfu _

/-- Nonnegativity of `SteadyStateMPC.cost` for a well-posed `TrackingPlant`. -/
theorem TrackingPlant.IsWellPosed.cost_nonneg [DecidableEq n_x] [DecidableEq n_u]
    {sys : TrackingPlant n_x n_u n_y n_θ} (h : sys.IsWellPosed)
    (r : n_y → ℝ) (x_des : n_x → ℝ) (u_des : n_u → ℝ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (u : Fin sys.N → (n_u → ℝ)) :
    0 ≤ cost sys r x_des u_des x θ u :=
  SteadyStateMPC.cost_nonneg h.posSemidef_Qx h.posDef_Qu.posSemidef h.posSemidef_QN
    h.posDef_Qr.posSemidef h.posSemidef_Qfx h.posSemidef_Qfu r x_des u_des x θ u

/-- Simplification of `SteadyStateMPC.cost` when `sys.W = 0` and `u_des = 0`, eliminating the
steady-state input deviation penalty. -/
theorem cost_of_W_eq_zero_of_u_des_eq_zero {sys : TrackingPlant n_x n_u n_y n_θ}
    {u_des : n_u → ℝ} (hW : sys.W = 0) (hu : u_des = 0) (r : n_y → ℝ) (x_des : n_x → ℝ)
    (x : n_x → ℝ) (θ : n_θ → ℝ) (u : Fin sys.N → (n_u → ℝ)) :
    cost sys r x_des u_des x θ u =
      (∑ s : Fin sys.N, quadForm sys.Qx (predState sys x u s - sys.M *ᵥ θ)) +
        (∑ s : Fin sys.N, quadForm sys.Qu (u s)) +
        quadForm sys.QN (predState sys x u sys.N - sys.M *ᵥ θ) +
        quadForm sys.Qr (r - sys.L *ᵥ θ) +
        quadForm sys.Qfx (sys.M *ᵥ θ - x_des) := by
  simp [cost_def, hW, hu]

/-- Feasibility predicate for a steady-state-aware MPC decision pair `(θ, u)` at state `x`:
all predicted controls `u s` lie in `sys.U` and the terminal state-parameter pair
`(predState sys x u sys.N, θ)` lies in `sys.Omega`. -/
def IsFeasible (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) : Prop :=
  (∀ s : Fin sys.N, u s ∈ sys.U) ∧ (predState sys x u sys.N, θ) ∈ sys.Omega

/-- Definitional unfolding of `SteadyStateMPC.IsFeasible`. -/
theorem isFeasible_def (sys : TrackingPlant n_x n_u n_y n_θ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) :
    IsFeasible sys x θ u =
      ((∀ s : Fin sys.N, u s ∈ sys.U) ∧ (predState sys x u sys.N, θ) ∈ sys.Omega) := rfl

/-- Characterization of `SteadyStateMPC.IsFeasible`. -/
@[simp, grind =]
lemma isFeasible_iff {sys : TrackingPlant n_x n_u n_y n_θ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} :
    IsFeasible sys x θ u ↔
      (∀ s : Fin sys.N, u s ∈ sys.U) ∧ (predState sys x u sys.N, θ) ∈ sys.Omega :=
  Iff.rfl

/-- Input-constraint satisfaction extracted from `SteadyStateMPC.IsFeasible`. -/
lemma IsFeasible.control_mem {sys : TrackingPlant n_x n_u n_y n_θ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} (h : IsFeasible sys x θ u) (s : Fin sys.N) :
    u s ∈ sys.U := h.1 s

/-- Terminal-constraint satisfaction extracted from `SteadyStateMPC.IsFeasible`. -/
lemma IsFeasible.terminal_mem {sys : TrackingPlant n_x n_u n_y n_θ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} (h : IsFeasible sys x θ u) :
    (predState sys x u sys.N, θ) ∈ sys.Omega := h.2

/-- Global optimality predicate for the steady-state-aware MPC optimization problem at initial
state `x` and target `(r, x_des, u_des)`. -/
def IsOptimal (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) : Prop :=
  IsFeasible sys x θ u ∧
    ∀ (θ' : n_θ → ℝ) (u' : Fin sys.N → (n_u → ℝ)),
      IsFeasible sys x θ' u' →
        cost sys r x_des u_des x θ u ≤ cost sys r x_des u_des x θ' u'

/-- Definitional unfolding of `SteadyStateMPC.IsOptimal`. -/
theorem isOptimal_def (sys : TrackingPlant n_x n_u n_y n_θ) (r : n_y → ℝ)
    (x_des : n_x → ℝ) (u_des : n_u → ℝ) (x : n_x → ℝ) (θ : n_θ → ℝ)
    (u : Fin sys.N → (n_u → ℝ)) :
    IsOptimal sys r x_des u_des x θ u =
      (IsFeasible sys x θ u ∧
        ∀ (θ' : n_θ → ℝ) (u' : Fin sys.N → (n_u → ℝ)),
          IsFeasible sys x θ' u' →
            cost sys r x_des u_des x θ u ≤ cost sys r x_des u_des x θ' u') := rfl

/-- Characterization of `SteadyStateMPC.IsOptimal`. -/
@[simp, grind =]
lemma isOptimal_iff {sys : TrackingPlant n_x n_u n_y n_θ} {r : n_y → ℝ}
    {x_des : n_x → ℝ} {u_des : n_u → ℝ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} :
    IsOptimal sys r x_des u_des x θ u ↔
      IsFeasible sys x θ u ∧
        ∀ (θ' : n_θ → ℝ) (u' : Fin sys.N → (n_u → ℝ)),
          IsFeasible sys x θ' u' →
            cost sys r x_des u_des x θ u ≤ cost sys r x_des u_des x θ' u' :=
  Iff.rfl

/-- Feasibility extracted from `SteadyStateMPC.IsOptimal`. -/
lemma IsOptimal.isFeasible {sys : TrackingPlant n_x n_u n_y n_θ} {r : n_y → ℝ}
    {x_des : n_x → ℝ} {u_des : n_u → ℝ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} (h : IsOptimal sys r x_des u_des x θ u) :
    IsFeasible sys x θ u := h.1

/-- Objective comparison extracted from `SteadyStateMPC.IsOptimal`. -/
lemma IsOptimal.cost_le {sys : TrackingPlant n_x n_u n_y n_θ} {r : n_y → ℝ}
    {x_des : n_x → ℝ} {u_des : n_u → ℝ} {x : n_x → ℝ} {θ : n_θ → ℝ}
    {u : Fin sys.N → (n_u → ℝ)} (h : IsOptimal sys r x_des u_des x θ u)
    {θ' : n_θ → ℝ} {u' : Fin sys.N → (n_u → ℝ)} (h' : IsFeasible sys x θ' u') :
    cost sys r x_des u_des x θ u ≤ cost sys r x_des u_des x θ' u' := h.2 θ' u' h'

/-- Any feasible pair `(θ, u)` achieving zero objective cost is globally optimal when all six
cost weight matrices are positive semidefinite. -/
theorem isOptimal_of_isFeasible_of_cost_eq_zero {sys : TrackingPlant n_x n_u n_y n_θ}
    (hQx : sys.Qx.PosSemidef) (hQu : sys.Qu.PosSemidef)
    (hQN : sys.QN.PosSemidef) (hQr : sys.Qr.PosSemidef)
    (hQfx : sys.Qfx.PosSemidef) (hQfu : sys.Qfu.PosSemidef)
    {r : n_y → ℝ} {x_des : n_x → ℝ} {u_des : n_u → ℝ}
    {x : n_x → ℝ} {θ : n_θ → ℝ} {u : Fin sys.N → (n_u → ℝ)}
    (hfeas : IsFeasible sys x θ u) (hcost : cost sys r x_des u_des x θ u = 0) :
    IsOptimal sys r x_des u_des x θ u :=
  ⟨hfeas, fun θ' u' _ ↦
    hcost.symm ▸ cost_nonneg hQx hQu hQN hQr hQfx hQfu r x_des u_des x θ' u'⟩

/-- Global optimality of the constant steady-state control `fun _ ↦ sys.W *ᵥ θ` when starting
at the steady state `sys.M *ᵥ θ` matching target `(sys.L *ᵥ θ, sys.M *ᵥ θ, sys.W *ᵥ θ)`. -/
theorem isOptimal_steady_state {sys : TrackingPlant n_x n_u n_y n_θ}
    (hQx : sys.Qx.PosSemidef) (hQu : sys.Qu.PosSemidef)
    (hQN : sys.QN.PosSemidef) (hQr : sys.Qr.PosSemidef)
    (hQfx : sys.Qfx.PosSemidef) (hQfu : sys.Qfu.PosSemidef)
    (hss : sys.A * sys.M + sys.B * sys.W = sys.M)
    {θ : n_θ → ℝ} (huU : sys.W *ᵥ θ ∈ sys.U) (hOm : (sys.M *ᵥ θ, θ) ∈ sys.Omega) :
    IsOptimal sys (sys.L *ᵥ θ) (sys.M *ᵥ θ) (sys.W *ᵥ θ) (sys.M *ᵥ θ) θ
      (fun _ ↦ sys.W *ᵥ θ) := by
  have hN : predState sys (sys.M *ᵥ θ) (fun _ ↦ sys.W *ᵥ θ) sys.N = sys.M *ᵥ θ :=
    predState_steady_state hss θ le_rfl
  refine isOptimal_of_isFeasible_of_cost_eq_zero hQx hQu hQN hQr hQfx hQfu
    ⟨fun _ ↦ huU, by rw [hN]; exact hOm⟩ ?_
  rw [cost_def, hN]
  simp only [sub_self, quadForm_zero_right, Finset.sum_const_zero, add_zero]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [predState_steady_state hss θ s.isLt.le, sub_self, quadForm_zero_right]

end PredictionAndOptimization

/-! ### 5. Two-state benchmark witness -/

section BenchmarkWitness

/-- Concrete two-state, single-input, single-output steady-state tracking plant on
`Fin 2 × Fin 1 × Fin 1 × Fin 1` with $A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$, $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$,
$M = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $L = 1$, $W = 0$, $N = 1$, $Q_x = I_2$, $Q_u = 1$,
and stabilizing DARE solution $Q_N = \begin{pmatrix} 3 & 2 \\ 2 & 3 \end{pmatrix}$. -/
def exampleTrackingPlant : TrackingPlant (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  A := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  B := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  C := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  M := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  L := 1
  W := 0
  N := 1
  Qx := 1
  Qu := 1
  QN := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else 2
  Qr := 1
  Qfx := 1
  Qfu := 1
  U := {u : Fin 1 → ℝ | |u 0| ≤ 1}
  Omega := {p : (Fin 2 → ℝ) × (Fin 1 → ℝ) | |p.2 0| ≤ 1}

private lemma exampleTrackingPlant_QN_posSemidef : exampleTrackingPlant.QN.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleTrackingPlant]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, exampleTrackingPlant,
      Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Non-vacuity witness: `exampleTrackingPlant` satisfies `TrackingPlant.IsWellPosed`. -/
theorem isWellPosed_exampleTrackingPlant : exampleTrackingPlant.IsWellPosed := by
  refine ⟨Nat.zero_lt_one, ?_, ?_, Matrix.PosSemidef.one, Matrix.PosDef.one,
    exampleTrackingPlant_QN_posSemidef, Matrix.PosDef.one, Matrix.PosSemidef.one,
    Matrix.PosSemidef.one, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleTrackingPlant, Matrix.mul_apply]
  · ext i j
    fin_cases i
    fin_cases j
    simp [exampleTrackingPlant, Matrix.mul_apply]
  · refine ⟨exampleTrackingPlant_QN_posSemidef, ?_, ?_⟩
    · rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [exampleTrackingPlant, Matrix.mul_apply] <;> norm_num
    · set Acl : Matrix (Fin 2) (Fin 2) ℝ :=
        exampleTrackingPlant.A -
          exampleTrackingPlant.B *
            Matrix.lqrGain exampleTrackingPlant.A exampleTrackingPlant.B
              exampleTrackingPlant.Qu exampleTrackingPlant.QN
      have hAcl_sq : Acl * Acl = (1 / 2 : ℝ) • Acl := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Acl, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
            exampleTrackingPlant, Matrix.mul_apply] <;>
          norm_num
      have hAcl_pow : ∀ k : ℕ, Acl ^ (k + 1) = (1 / 2 : ℝ) ^ k • Acl := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, Matrix.smul_mul, hAcl_sq, smul_smul, ← pow_succ]
      rw [Matrix.isSchurStable_iff, ← tendsto_add_atTop_iff_nat 1]
      simp_rw [hAcl_pow]
      have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hhalf.smul_const Acl

/-- Steady-state optimality witness on `exampleTrackingPlant` for any bounded reference `r`
with `|r 0| ≤ 1`. -/
theorem isOptimal_exampleTrackingPlant_steady_state {r : Fin 1 → ℝ} (hr : |r 0| ≤ 1) :
    IsOptimal exampleTrackingPlant r (exampleTrackingPlant.M *ᵥ r) 0
      (exampleTrackingPlant.M *ᵥ r) r (fun _ ↦ 0) := by
  have hwp := isWellPosed_exampleTrackingPlant
  have hL : exampleTrackingPlant.L *ᵥ r = r := by
    simp [exampleTrackingPlant]
  have hW : exampleTrackingPlant.W *ᵥ r = 0 := by
    simp [exampleTrackingPlant]
  have hopt := isOptimal_steady_state hwp.posSemidef_Qx hwp.posDef_Qu.posSemidef
    hwp.posSemidef_QN hwp.posDef_Qr.posSemidef hwp.posSemidef_Qfx hwp.posSemidef_Qfu
    hwp.steady_state_eq (θ := r)
    (by simp [exampleTrackingPlant]) (by simp [exampleTrackingPlant, hr])
  simpa [hL, hW] using hopt

end BenchmarkWitness

end SteadyStateMPC
