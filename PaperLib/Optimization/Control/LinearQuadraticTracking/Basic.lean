/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Time-Varying Finite-Horizon Linear-Quadratic Tracking and Completion of Squares

Core definitions, backward Riccati and costate recursions, and single-step completion-of-squares
theory for time-varying finite-horizon discrete-time linear-quadratic tracking (LQT) on canonical
`Matrix` carriers, handling empty index types (`IsEmpty n`, `IsEmpty m`) without extra
nonemptiness hypotheses:

1. **Time-varying discrete-time linear state trajectory
   (`PaperLib.Matrix.tvControlTrajectory`)**: rollout of $x_{k+1} = A_k x_k + B_k u_k$ via
   `PaperLib.Dynamics.stateRollout`, strict causality, Markov time-shift, and time-invariant
   reduction to `Matrix.controlTrajectory`.
2. **Finite-horizon LQT cost functional (`PaperLib.Matrix.lqtFiniteCost`)**: quadratic tracking
   error cost with stage and terminal penalties, base and extension identities, and time-invariant
   zero-target reduction to `Matrix.lqrFiniteCost`.
3. **Backward LQT Riccati, costate, and constant recursions**: horizon-indexed value matrices
   `PaperLib.Matrix.lqtBackwardMat` / `PaperLib.Matrix.lqtStageP`, feedback gains
   `PaperLib.Matrix.lqtFeedbackGain`, costate vectors `PaperLib.Matrix.lqtBackwardVec` /
   `PaperLib.Matrix.lqtStageQ`, feedforward terms `PaperLib.Matrix.lqtFeedforward`, and scalar
   offsets `PaperLib.Matrix.lqtBackwardConst` / `PaperLib.Matrix.lqtStageConst`, with symmetry,
   positive semidefiniteness, stage control-Hessian positivity/invertibility, and LQR/zero-target
   reductions.
4. **Single-step LQT completion of squares (`PaperLib.Matrix.lqt_step_completion_of_squares`)**:
   exact quadratic-plus-affine-plus-constant identity, stage-indexed Bellman step identity,
   pointwise lower bound, and unique minimizer characterization.

## Main declarations

- `PaperLib.Matrix.tvControlTrajectory`, `PaperLib.Matrix.tvControlTrajectory_def`,
  `PaperLib.Matrix.tvControlTrajectory_zero`, `PaperLib.Matrix.tvControlTrajectory_succ`,
  `PaperLib.Matrix.tvControlTrajectory_congr`,
  `PaperLib.Matrix.tvControlTrajectory_congr_dynamics`,
  `PaperLib.Matrix.tvControlTrajectory_add_time`,
  `PaperLib.Matrix.tvControlTrajectory_const_eq_controlTrajectory`.
- `PaperLib.Matrix.lqtFiniteCost`, `PaperLib.Matrix.lqtFiniteCost_def`,
  `PaperLib.Matrix.lqtFiniteCost_zero`, `PaperLib.Matrix.lqtFiniteCost_succ`,
  `PaperLib.Matrix.lqtFiniteCost_const_zero_eq_lqrFiniteCost`.
- `PaperLib.Matrix.lqtBackwardMat`, `PaperLib.Matrix.lqtBackwardMat_def`,
  `PaperLib.Matrix.lqtBackwardMat_zero`, `PaperLib.Matrix.lqtBackwardMat_succ`,
  `PaperLib.Matrix.isSymm_lqtBackwardMat`, `PaperLib.Matrix.posSemidef_lqtBackwardMat`.
- `PaperLib.Matrix.lqtStageP`, `PaperLib.Matrix.lqtStageP_def`,
  `PaperLib.Matrix.lqtStageP_self`, `PaperLib.Matrix.lqtStageP_of_le`,
  `PaperLib.Matrix.lqtStageP_of_lt`, `PaperLib.Matrix.isSymm_lqtStageP`,
  `PaperLib.Matrix.posSemidef_lqtStageP`, `PaperLib.Matrix.posDef_lqtControlHessian_stage`,
  `PaperLib.Matrix.isUnit_lqtControlHessian_stage`,
  `PaperLib.Matrix.lqtStageP_const_eq_riccatiIter`.
- `PaperLib.Matrix.lqtFeedbackGain`, `PaperLib.Matrix.lqtFeedbackGain_def`,
  `PaperLib.Matrix.lqtFeedbackGain_apply`,
  `PaperLib.Matrix.lqrControlHessian_mul_lqtFeedbackGain`,
  `PaperLib.Matrix.transpose_lqtFeedbackGain_mul_lqrControlHessian`.
- `PaperLib.Matrix.lqtBackwardVec`, `PaperLib.Matrix.lqtBackwardVec_def`,
  `PaperLib.Matrix.lqtBackwardVec_zero`, `PaperLib.Matrix.lqtBackwardVec_succ`,
  `PaperLib.Matrix.lqtStageQ`, `PaperLib.Matrix.lqtStageQ_def`,
  `PaperLib.Matrix.lqtStageQ_self`, `PaperLib.Matrix.lqtStageQ_of_le`,
  `PaperLib.Matrix.lqtStageQ_of_lt`, `PaperLib.Matrix.lqtStageQ_zero_eq_zero`.
- `PaperLib.Matrix.lqtFeedforward`, `PaperLib.Matrix.lqtFeedforward_def`,
  `PaperLib.Matrix.lqtFeedforward_apply`,
  `PaperLib.Matrix.lqtControlHessian_mul_lqtFeedforward`,
  `PaperLib.Matrix.lqtFeedforward_zero_eq_zero`.
- `PaperLib.Matrix.lqtBackwardConst`, `PaperLib.Matrix.lqtBackwardConst_def`,
  `PaperLib.Matrix.lqtBackwardConst_zero`, `PaperLib.Matrix.lqtBackwardConst_succ`,
  `PaperLib.Matrix.lqtStageConst`, `PaperLib.Matrix.lqtStageConst_def`,
  `PaperLib.Matrix.lqtStageConst_self`, `PaperLib.Matrix.lqtStageConst_of_le`,
  `PaperLib.Matrix.lqtStageConst_of_lt`, `PaperLib.Matrix.lqtStageConst_zero_eq_zero`.
- `PaperLib.Matrix.lqt_step_completion_of_squares`, `PaperLib.Matrix.le_lqt_step_cost`,
  `PaperLib.Matrix.lqt_step_cost_eq_iff`, `PaperLib.Matrix.lqt_stage_step_completion_of_squares`.

## References

* Kun Cao, Muqing Cao, Shenghai Yuan, Lihua Xie, *DIRECT: A Differential Dynamic Programming
  Based Framework for Trajectory Generation*, arXiv:2109.04686 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Private quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma dotProduct_mulVec_transpose {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (q : n → ℝ) (v : m → ℝ) :
    q ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ q) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

end PrivateHelpers

/-! ### Time-varying discrete-time linear trajectories -/

section TimeVaryingTrajectory
variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Time-varying discrete-time linear state trajectory $x(k; A, B, x_0, u)$ starting at
$x_0 \in R^n$ under matrix sequences $A : \mathbb{N} \to M_n(R)$,
$B : \mathbb{N} \to M_{n \times m}(R)$, and control sequence $u : \mathbb{N} \to R^m$, defined
via `PaperLib.Dynamics.stateRollout`. -/
def tvControlTrajectory (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) : ℕ → n → R :=
  PaperLib.Dynamics.stateRollout (fun k x v ↦ A k *ᵥ x + B k *ᵥ v) x₀ u

/-- Definitional `PaperLib.Dynamics.stateRollout` characterization of
`PaperLib.Matrix.tvControlTrajectory`. -/
theorem tvControlTrajectory_def (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) :
    tvControlTrajectory A B x₀ u =
      PaperLib.Dynamics.stateRollout (fun k x v ↦ A k *ᵥ x + B k *ᵥ v) x₀ u := by rfl

/-- At time step $0$, `PaperLib.Matrix.tvControlTrajectory A B x₀ u` equals the initial state
$x_0$. -/
@[simp, grind =]
lemma tvControlTrajectory_zero (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) :
    tvControlTrajectory A B x₀ u 0 = x₀ := by rfl

/-- One-step state transition equation for `PaperLib.Matrix.tvControlTrajectory`:
$x(k + 1) = A_k x(k) + B_k u(k)$. -/
@[simp, grind =]
lemma tvControlTrajectory_succ (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (k : ℕ) :
    tvControlTrajectory A B x₀ u (k + 1) =
      A k *ᵥ tvControlTrajectory A B x₀ u k + B k *ᵥ u k := by rfl

/-- **Strict causality** of `PaperLib.Matrix.tvControlTrajectory` in the controls: the state at
step $N$ depends only on the control inputs $u(0), \dots, u(N - 1)$. -/
theorem tvControlTrajectory_congr {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R} {x₀ : n → R}
    {u v : ℕ → m → R} {N : ℕ} (huv : ∀ k < N, u k = v k) :
    tvControlTrajectory A B x₀ u N = tvControlTrajectory A B x₀ v N :=
  PaperLib.Dynamics.stateRollout_congr_control huv

/-- **Joint strict causality** of `PaperLib.Matrix.tvControlTrajectory` in the dynamics and
controls: the state at step $N$ depends only on $A_k$, $B_k$, and $u(k)$ for $k < N$. -/
theorem tvControlTrajectory_congr_dynamics {A₁ A₂ : ℕ → Matrix n n R}
    {B₁ B₂ : ℕ → Matrix n m R} {x₀ : n → R} {u₁ u₂ : ℕ → m → R} {N : ℕ}
    (hA : ∀ k < N, A₁ k = A₂ k) (hB : ∀ k < N, B₁ k = B₂ k) (hu : ∀ k < N, u₁ k = u₂ k) :
    tvControlTrajectory A₁ B₁ x₀ u₁ N = tvControlTrajectory A₂ B₂ x₀ u₂ N :=
  PaperLib.Dynamics.stateRollout_congr (fun k hk ↦ by ext x v; rw [hA k hk, hB k hk]) hu

/-- **Time-shift semigroup property** of `PaperLib.Matrix.tvControlTrajectory`: advancing $N + k$
steps from $x_0$ equals advancing $k$ steps from `tvControlTrajectory A B x₀ u N` under the
$N$-shifted system
and control sequences. -/
theorem tvControlTrajectory_add_time (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (N k : ℕ) :
    tvControlTrajectory A B x₀ u (N + k) =
      tvControlTrajectory (fun j ↦ A (N + j)) (fun j ↦ B (N + j))
        (tvControlTrajectory A B x₀ u N) (fun j ↦ u (N + j)) k :=
  PaperLib.Dynamics.stateRollout_add (fun t x v ↦ A t *ᵥ x + B t *ᵥ v) x₀ u N k

/-- **Time-invariant reduction**: when $A$ and $B$ are constant sequences,
`PaperLib.Matrix.tvControlTrajectory` coincides identically with `Matrix.controlTrajectory`. -/
theorem tvControlTrajectory_const_eq_controlTrajectory (A : Matrix n n R) (B : Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) :
    tvControlTrajectory (fun _ ↦ A) (fun _ ↦ B) x₀ u = controlTrajectory A B x₀ u :=
  PaperLib.Dynamics.stateRollout_linear_eq_controlTrajectory A B x₀ u

end TimeVaryingTrajectory

/-! ### Finite-horizon LQT cost functional -/

section CostFunctional
variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **$N$-step finite-horizon LQT cost functional**
$J_N^{\mathrm{LQT}}(x_0, u) = \sum_{k=0}^{N-1} ((x_k - x^g_k) \cdot Q_k (x_k - x^g_k) +
u(k) \cdot R_k u(k)) + (x_N - x^g_N) \cdot Q_N (x_N - x^g_N)$,
where $x_k = x(k; A, B, x_0, u)$. -/
def lqtFiniteCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  let x := tvControlTrajectory A B x₀ u
  (∑ k ∈ Finset.range N, ((x k - xg k) ⬝ᵥ (Q k *ᵥ (x k - xg k)) + u k ⬝ᵥ (R k *ᵥ u k))) +
    (x N - xg N) ⬝ᵥ (Q N *ᵥ (x N - xg N))

/-- Definitional sum formula for `PaperLib.Matrix.lqtFiniteCost`. -/
theorem lqtFiniteCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ u =
      (∑ k ∈ Finset.range N,
          ((tvControlTrajectory A B x₀ u k - xg k) ⬝ᵥ
              (Q k *ᵥ (tvControlTrajectory A B x₀ u k - xg k)) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        (tvControlTrajectory A B x₀ u N - xg N) ⬝ᵥ
          (Q N *ᵥ (tvControlTrajectory A B x₀ u N - xg N)) := by rfl

/-- At horizon $0$, `PaperLib.Matrix.lqtFiniteCost` reduces to the terminal tracking error
$(x_0 - x^g_0) \cdot (Q_0 (x_0 - x^g_0))$. -/
@[simp, grind =]
lemma lqtFiniteCost_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg 0 x₀ u = (x₀ - xg 0) ⬝ᵥ (Q 0 *ᵥ (x₀ - xg 0)) := by
  simp [lqtFiniteCost]

/-- One-step horizon extension formula for `PaperLib.Matrix.lqtFiniteCost` at $N + 1$. -/
theorem lqtFiniteCost_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg (N + 1) x₀ u =
      (∑ k ∈ Finset.range N,
          ((tvControlTrajectory A B x₀ u k - xg k) ⬝ᵥ
              (Q k *ᵥ (tvControlTrajectory A B x₀ u k - xg k)) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        ((tvControlTrajectory A B x₀ u N - xg N) ⬝ᵥ
            (Q N *ᵥ (tvControlTrajectory A B x₀ u N - xg N)) +
          u N ⬝ᵥ (R N *ᵥ u N) +
          (tvControlTrajectory A B x₀ u (N + 1) - xg (N + 1)) ⬝ᵥ
            (Q (N + 1) *ᵥ (tvControlTrajectory A B x₀ u (N + 1) - xg (N + 1)))) := by
  rw [lqtFiniteCost_def, Finset.sum_range_succ, add_assoc]

/-- **Time-invariant zero-target reduction**: for constant $(A, B, Q, R)$ and zero reference
trajectory $x^g = 0$, `PaperLib.Matrix.lqtFiniteCost` equals `Matrix.lqrFiniteCost` with terminal
penalty $Q$. -/
theorem lqtFiniteCost_const_zero_eq_lqrFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) 0 N x₀ u =
      lqrFiniteCost A B Q R Q N x₀ u := by
  simp [lqtFiniteCost_def, lqrFiniteCost_def, tvControlTrajectory_const_eq_controlTrajectory]

end CostFunctional

/-! ### Backward LQT Riccati, costate, feedforward, and constant recursions -/

section BackwardRecursion
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Backward LQT Riccati matrix recursion** indexed by remaining steps $r \in \mathbb{N}$ on
horizon $N$: $P^{(0)} = Q_N$ and
$P^{(r + 1)} = \mathcal{T}_{A_{N - 1 - r}, B_{N - 1 - r}, Q_{N - 1 - r}, R_{N - 1 - r}}(P^{(r)})$.
-/
noncomputable def lqtBackwardMat (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) : ℕ → Matrix n n ℝ
  | 0 => Q N
  | r + 1 =>
      riccatiStep (A (N - 1 - r)) (B (N - 1 - r)) (Q (N - 1 - r)) (R (N - 1 - r))
        (lqtBackwardMat A B Q R N r)

/-- Structural recursion characterization of `PaperLib.Matrix.lqtBackwardMat`. -/
theorem lqtBackwardMat_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) :
    lqtBackwardMat A B Q R N =
      Nat.rec (Q N) (fun r Pr ↦
        riccatiStep (A (N - 1 - r)) (B (N - 1 - r)) (Q (N - 1 - r)) (R (N - 1 - r)) Pr) := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (riccatiStep _ _ _ _) ih

/-- At $r = 0$, `PaperLib.Matrix.lqtBackwardMat` equals the terminal weight matrix $Q_N$. -/
@[simp, grind =]
lemma lqtBackwardMat_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) :
    lqtBackwardMat A B Q R N 0 = Q N := by rfl

/-- One-step recursion for `PaperLib.Matrix.lqtBackwardMat` at $r + 1$. -/
@[simp, grind =]
lemma lqtBackwardMat_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N r : ℕ) :
    lqtBackwardMat A B Q R N (r + 1) =
      riccatiStep (A (N - 1 - r)) (B (N - 1 - r)) (Q (N - 1 - r)) (R (N - 1 - r))
        (lqtBackwardMat A B Q R N r) := by rfl

/-- Symmetry of `PaperLib.Matrix.lqtBackwardMat` for $r \le N$ whenever all $Q_k$ ($k \le N$)
and $R_k$ ($k < N$) are symmetric. -/
theorem isSymm_lqtBackwardMat (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm) {r : ℕ} (hr : r ≤ N) :
    (lqtBackwardMat A B Q R N r).IsSymm := by
  induction r with
  | zero => exact hQ N le_rfl
  | succ r ih =>
    rw [lqtBackwardMat_succ]
    exact isSymm_riccatiStep (A (N - 1 - r)) (B (N - 1 - r))
      (hQ (N - 1 - r) (by omega)) (hR (N - 1 - r) (by omega)) (ih (by omega))

/-- Positive semidefiniteness of `PaperLib.Matrix.lqtBackwardMat` for $r \le N$ whenever
$Q_k \succeq 0$ for $k \le N$ and $R_k \succ 0$ for $k < N$. -/
theorem posSemidef_lqtBackwardMat (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) {r : ℕ} (hr : r ≤ N) :
    (lqtBackwardMat A B Q R N r).PosSemidef := by
  induction r with
  | zero => exact hQ N le_rfl
  | succ r ih =>
    rw [lqtBackwardMat_succ]
    exact posSemidef_riccatiStep (A (N - 1 - r)) (B (N - 1 - r))
      (hQ (N - 1 - r) (by omega)) (hR (N - 1 - r) (by omega)) (ih (by omega))

/-- **Forward-time-indexed LQT Riccati matrix** $P_k := P^{(N - k)}$ at stage $k$ on horizon
$N$. -/
noncomputable def lqtStageP (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix n n ℝ :=
  lqtBackwardMat A B Q R N (N - k)

/-- Definitional formula for `PaperLib.Matrix.lqtStageP`. -/
theorem lqtStageP_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtStageP A B Q R N k = lqtBackwardMat A B Q R N (N - k) := by rfl

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtStageP` equals $Q_N$. -/
@[simp, grind =]
lemma lqtStageP_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) :
    lqtStageP A B Q R N N = Q N := by
  simp [lqtStageP]

/-- For $N \le k$, `PaperLib.Matrix.lqtStageP` equals the terminal weight matrix $Q_N$. -/
theorem lqtStageP_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {N k : ℕ} (hk : N ≤ k) :
    lqtStageP A B Q R N k = Q N := by
  rw [lqtStageP_def, Nat.sub_eq_zero_of_le hk, lqtBackwardMat_zero]

/-- Backward Riccati step relation for `PaperLib.Matrix.lqtStageP` at $k < N$:
$P_k = \mathcal{T}_{A_k, B_k, Q_k, R_k}(P_{k + 1})$. -/
theorem lqtStageP_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {N k : ℕ} (hk : k < N) :
    lqtStageP A B Q R N k =
      riccatiStep (A k) (B k) (Q k) (R k) (lqtStageP A B Q R N (k + 1)) := by
  rw [lqtStageP_def, lqtStageP_def, show N - k = (N - (k + 1)) + 1 by omega, lqtBackwardMat_succ,
    show N - 1 - (N - (k + 1)) = k by omega]

/-- Symmetry of `PaperLib.Matrix.lqtStageP` at every stage $k \in \mathbb{N}$ when $Q_j$
($j \le N$) and $R_j$ ($j < N$) are symmetric. -/
theorem isSymm_lqtStageP (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).IsSymm) (hR : ∀ j < N, (R j).IsSymm) (k : ℕ) :
    (lqtStageP A B Q R N k).IsSymm :=
  isSymm_lqtBackwardMat A B hQ hR (Nat.sub_le N k)

/-- Positive semidefiniteness of `PaperLib.Matrix.lqtStageP` at every stage $k \in \mathbb{N}$ when
$Q_j \succeq 0$ ($j \le N$) and $R_j \succ 0$ ($j < N$). -/
theorem posSemidef_lqtStageP (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) (k : ℕ) :
    (lqtStageP A B Q R N k).PosSemidef :=
  posSemidef_lqtBackwardMat A B hQ hR (Nat.sub_le N k)

/-- Positive definiteness of the stage-$k$ control Hessian $S_k = R_k + B_k^\top P_{k + 1} B_k$
for $k < N$. -/
theorem posDef_lqtControlHessian_stage (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) {k : ℕ} (hk : k < N) :
    (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1))).PosDef :=
  posDef_lqrControlHessian (B k) (hR k hk) (posSemidef_lqtStageP A B hQ hR (k + 1))

/-- Invertibility (`IsUnit`) of the stage-$k$ control Hessian $S_k = R_k + B_k^\top P_{k + 1} B_k$
for $k < N$. -/
theorem isUnit_lqtControlHessian_stage (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) {k : ℕ} (hk : k < N) :
    IsUnit (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1))) :=
  (posDef_lqtControlHessian_stage A B hQ hR hk).isUnit

/-- **Time-invariant LQR reduction for `PaperLib.Matrix.lqtStageP`**: for constant $(A, B, Q, R)$,
`PaperLib.Matrix.lqtStageP` equals `Matrix.riccatiIter A B Q R Q (N - k)`. -/
theorem lqtStageP_const_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    lqtStageP (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) N k =
      riccatiIter A B Q R Q (N - k) := by
  rw [lqtStageP_def]
  induction N - k with
  | zero => simp
  | succ r ih => rw [lqtBackwardMat_succ, ih, riccatiIter_succ]

/-- **Stage-$k$ LQT feedback gain** $K_k = K^\star(A_k, B_k, R_k, P_{k + 1})$. -/
noncomputable def lqtFeedbackGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix m n ℝ :=
  lqrGain (A k) (B k) (R k) (lqtStageP A B Q R N (k + 1))

/-- Definitional formula for `PaperLib.Matrix.lqtFeedbackGain`. -/
theorem lqtFeedbackGain_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtFeedbackGain A B Q R N k = lqrGain (A k) (B k) (R k) (lqtStageP A B Q R N (k + 1)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.lqtFeedbackGain`. -/
@[simp, grind =]
lemma lqtFeedbackGain_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) (i : m) (j : n) :
    lqtFeedbackGain A B Q R N k i j =
      ((lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))⁻¹ *
        ((B k)ᵀ * lqtStageP A B Q R N (k + 1) * A k)) i j := by rfl

/-- Left multiplication $S_k K_k = B_k^\top P_{k + 1} A_k$ when $S_k$ is invertible. -/
theorem lqrControlHessian_mul_lqtFeedbackGain {A : ℕ → Matrix n n ℝ}
    {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N k : ℕ}
    (hS : IsUnit (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))) :
    lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) *
      lqtFeedbackGain A B Q R N k =
      (B k)ᵀ * lqtStageP A B Q R N (k + 1) * A k :=
  lqrControlHessian_mul_lqrGain (A k) (B k) hS

/-- Right multiplication $K_k^\top S_k = A_k^\top P_{k + 1} B_k$ when $R_k, P_{k + 1}$ are
symmetric and $S_k$ is invertible. -/
theorem transpose_lqtFeedbackGain_mul_lqrControlHessian {A : ℕ → Matrix n n ℝ}
    {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N k : ℕ}
    (hR : (R k).IsSymm) (hP : (lqtStageP A B Q R N (k + 1)).IsSymm)
    (hS : IsUnit (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))) :
    (lqtFeedbackGain A B Q R N k)ᵀ *
      lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) =
      (A k)ᵀ * lqtStageP A B Q R N (k + 1) * B k :=
  transpose_lqrGain_mul_lqrControlHessian (A k) (B k) hR hP hS

/-- **Backward LQT costate vector recursion** indexed by remaining steps $r \in \mathbb{N}$ on
horizon $N$: $q^{(0)} = Q_N x^g_N$ and
$q^{(r + 1)} = (A_k - B_k K^\star(A_k, B_k, R_k, P^{(r)}))^\top q^{(r)} + Q_k x^g_k$ for
$k = N - 1 - r$. -/
noncomputable def lqtBackwardVec (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    ℕ → n → ℝ
  | 0 => Q N *ᵥ xg N
  | r + 1 =>
      let k := N - 1 - r
      (A k - B k * lqrGain (A k) (B k) (R k) (lqtBackwardMat A B Q R N r))ᵀ *ᵥ
        lqtBackwardVec A B Q R xg N r + Q k *ᵥ xg k

/-- Structural recursion characterization of `PaperLib.Matrix.lqtBackwardVec`. -/
theorem lqtBackwardVec_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtBackwardVec A B Q R xg N =
      Nat.rec (Q N *ᵥ xg N) (fun r qr ↦
        let k := N - 1 - r
        (A k - B k * lqrGain (A k) (B k) (R k) (lqtBackwardMat A B Q R N r))ᵀ *ᵥ qr +
          Q k *ᵥ xg k) := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => dsimp only [lqtBackwardVec]; rw [ih]

/-- At $r = 0$, `PaperLib.Matrix.lqtBackwardVec` equals $Q_N x^g_N$. -/
@[simp, grind =]
lemma lqtBackwardVec_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtBackwardVec A B Q R xg N 0 = Q N *ᵥ xg N := by rfl

/-- One-step recursion for `PaperLib.Matrix.lqtBackwardVec` at $r + 1$. -/
@[simp, grind =]
lemma lqtBackwardVec_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N r : ℕ) :
    lqtBackwardVec A B Q R xg N (r + 1) =
      (A (N - 1 - r) -
          B (N - 1 - r) *
            lqrGain (A (N - 1 - r)) (B (N - 1 - r)) (R (N - 1 - r))
              (lqtBackwardMat A B Q R N r))ᵀ *ᵥ
        lqtBackwardVec A B Q R xg N r + Q (N - 1 - r) *ᵥ xg (N - 1 - r) := by rfl

/-- **Forward-time-indexed LQT costate vector** $q_k := q^{(N - k)}$ at stage $k$ on horizon $N$.
-/
noncomputable def lqtStageQ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) : n → ℝ :=
  lqtBackwardVec A B Q R xg N (N - k)

/-- Definitional formula for `PaperLib.Matrix.lqtStageQ`. -/
theorem lqtStageQ_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) :
    lqtStageQ A B Q R xg N k = lqtBackwardVec A B Q R xg N (N - k) := by rfl

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtStageQ` equals $Q_N x^g_N$. -/
@[simp, grind =]
lemma lqtStageQ_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtStageQ A B Q R xg N N = Q N *ᵥ xg N := by
  simp [lqtStageQ]

/-- For $N \le k$, `PaperLib.Matrix.lqtStageQ` equals $Q_N x^g_N$. -/
theorem lqtStageQ_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N k : ℕ} (hk : N ≤ k) :
    lqtStageQ A B Q R xg N k = Q N *ᵥ xg N := by
  rw [lqtStageQ_def, Nat.sub_eq_zero_of_le hk, lqtBackwardVec_zero]

/-- Backward costate step relation for `PaperLib.Matrix.lqtStageQ` at $k < N$:
$q_k = (A_k - B_k K_k)^\top q_{k + 1} + Q_k x^g_k$. -/
theorem lqtStageQ_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N k : ℕ} (hk : k < N) :
    lqtStageQ A B Q R xg N k =
      (A k - B k * lqtFeedbackGain A B Q R N k)ᵀ *ᵥ lqtStageQ A B Q R xg N (k + 1) +
        Q k *ᵥ xg k := by
  rw [lqtStageQ_def, lqtStageQ_def, show N - k = (N - (k + 1)) + 1 by omega, lqtBackwardVec_succ,
    show N - 1 - (N - (k + 1)) = k by omega, lqtFeedbackGain_def, lqtStageP_def]

private lemma lqtBackwardVec_zero_eq_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N r : ℕ) :
    lqtBackwardVec A B Q R 0 N r = 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [lqtBackwardVec_succ, ih]; simp

/-- When the reference trajectory is identically zero ($x^g = 0$), `PaperLib.Matrix.lqtStageQ`
vanishes at every stage $k \in \mathbb{N}$. -/
theorem lqtStageQ_zero_eq_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtStageQ A B Q R 0 N k = 0 :=
  lqtBackwardVec_zero_eq_zero A B Q R N (N - k)

/-- **Stage-$k$ LQT feedforward vector**
$k_k^{\mathrm{ff}} = S_k^{-1} B_k^\top q_{k + 1}$. -/
noncomputable def lqtFeedforward (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) : m → ℝ :=
  (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))⁻¹ *ᵥ
    ((B k)ᵀ *ᵥ lqtStageQ A B Q R xg N (k + 1))

/-- Definitional formula for `PaperLib.Matrix.lqtFeedforward`. -/
theorem lqtFeedforward_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) :
    lqtFeedforward A B Q R xg N k =
      (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))⁻¹ *ᵥ
        ((B k)ᵀ *ᵥ lqtStageQ A B Q R xg N (k + 1)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.lqtFeedforward`. -/
@[simp, grind =]
lemma lqtFeedforward_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) (i : m) :
    lqtFeedforward A B Q R xg N k i =
      ((lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))⁻¹ *ᵥ
        ((B k)ᵀ *ᵥ lqtStageQ A B Q R xg N (k + 1))) i := by rfl

/-- Left multiplication $S_k k_k^{\mathrm{ff}} = B_k^\top q_{k + 1}$ when $S_k$ is invertible. -/
theorem lqtControlHessian_mul_lqtFeedforward {A : ℕ → Matrix n n ℝ}
    {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    (xg : ℕ → n → ℝ) {N k : ℕ}
    (hS : IsUnit (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)))) :
    lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) *ᵥ
      lqtFeedforward A B Q R xg N k =
      (B k)ᵀ *ᵥ lqtStageQ A B Q R xg N (k + 1) := by
  rw [lqtFeedforward_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), one_mulVec]

/-- When the reference trajectory is identically zero ($x^g = 0$), `PaperLib.Matrix.lqtFeedforward`
vanishes at every stage $k \in \mathbb{N}$. -/
theorem lqtFeedforward_zero_eq_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtFeedforward A B Q R 0 N k = 0 := by
  rw [lqtFeedforward_def, lqtStageQ_zero_eq_zero, mulVec_zero, mulVec_zero]

/-- **Backward LQT constant-offset recursion** indexed by remaining steps $r \in \mathbb{N}$ on
horizon $N$: $c^{(0)} = x^g_N \cdot (Q_N x^g_N)$ and
$c^{(r + 1)} = c^{(r)} + x^g_k \cdot (Q_k x^g_k) - k_{\mathrm{ff}} \cdot (S_k k_{\mathrm{ff}})$
for $k = N - 1 - r$. -/
noncomputable def lqtBackwardConst (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => xg N ⬝ᵥ (Q N *ᵥ xg N)
  | r + 1 =>
      let k := N - 1 - r
      let S := lqrControlHessian (B k) (R k) (lqtBackwardMat A B Q R N r)
      let kf := S⁻¹ *ᵥ ((B k)ᵀ *ᵥ lqtBackwardVec A B Q R xg N r)
      lqtBackwardConst A B Q R xg N r + xg k ⬝ᵥ (Q k *ᵥ xg k) - kf ⬝ᵥ (S *ᵥ kf)

/-- Structural recursion characterization of `PaperLib.Matrix.lqtBackwardConst`. -/
theorem lqtBackwardConst_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtBackwardConst A B Q R xg N =
      Nat.rec (xg N ⬝ᵥ (Q N *ᵥ xg N)) (fun r cr ↦
        let k := N - 1 - r
        let S := lqrControlHessian (B k) (R k) (lqtBackwardMat A B Q R N r)
        let kf := S⁻¹ *ᵥ ((B k)ᵀ *ᵥ lqtBackwardVec A B Q R xg N r)
        cr + xg k ⬝ᵥ (Q k *ᵥ xg k) - kf ⬝ᵥ (S *ᵥ kf)) := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => dsimp only [lqtBackwardConst]; rw [ih]

/-- At $r = 0$, `PaperLib.Matrix.lqtBackwardConst` equals $x^g_N \cdot (Q_N x^g_N)$. -/
@[simp, grind =]
lemma lqtBackwardConst_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtBackwardConst A B Q R xg N 0 = xg N ⬝ᵥ (Q N *ᵥ xg N) := by rfl

/-- One-step recursion for `PaperLib.Matrix.lqtBackwardConst` at $r + 1$. -/
@[simp, grind =]
lemma lqtBackwardConst_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N r : ℕ) :
    lqtBackwardConst A B Q R xg N (r + 1) =
      lqtBackwardConst A B Q R xg N r + xg (N - 1 - r) ⬝ᵥ (Q (N - 1 - r) *ᵥ xg (N - 1 - r)) -
        ((lqrControlHessian (B (N - 1 - r)) (R (N - 1 - r)) (lqtBackwardMat A B Q R N r))⁻¹ *ᵥ
          ((B (N - 1 - r))ᵀ *ᵥ lqtBackwardVec A B Q R xg N r)) ⬝ᵥ
          (lqrControlHessian (B (N - 1 - r)) (R (N - 1 - r)) (lqtBackwardMat A B Q R N r) *ᵥ
            ((lqrControlHessian (B (N - 1 - r)) (R (N - 1 - r))
              (lqtBackwardMat A B Q R N r))⁻¹ *ᵥ
              ((B (N - 1 - r))ᵀ *ᵥ lqtBackwardVec A B Q R xg N r))) := by rfl

/-- **Forward-time-indexed LQT scalar value-function offset** $c_k := c^{(N - k)}$ at stage $k$
on horizon $N$. -/
noncomputable def lqtStageConst (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) : ℝ :=
  lqtBackwardConst A B Q R xg N (N - k)

/-- Definitional formula for `PaperLib.Matrix.lqtStageConst`. -/
theorem lqtStageConst_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N k : ℕ) :
    lqtStageConst A B Q R xg N k = lqtBackwardConst A B Q R xg N (N - k) := by rfl

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtStageConst` equals
$x^g_N \cdot (Q_N x^g_N)$. -/
@[simp, grind =]
lemma lqtStageConst_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) :
    lqtStageConst A B Q R xg N N = xg N ⬝ᵥ (Q N *ᵥ xg N) := by
  simp [lqtStageConst]

/-- For $N \le k$, `PaperLib.Matrix.lqtStageConst` equals $x^g_N \cdot (Q_N x^g_N)$. -/
theorem lqtStageConst_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N k : ℕ} (hk : N ≤ k) :
    lqtStageConst A B Q R xg N k = xg N ⬝ᵥ (Q N *ᵥ xg N) := by
  rw [lqtStageConst_def, Nat.sub_eq_zero_of_le hk, lqtBackwardConst_zero]

/-- Backward scalar-offset step relation for `PaperLib.Matrix.lqtStageConst` at $k < N$:
$c_k = c_{k + 1} + x^g_k \cdot (Q_k x^g_k) - k_k^{\mathrm{ff}} \cdot (S_k k_k^{\mathrm{ff}})$. -/
theorem lqtStageConst_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N k : ℕ} (hk : k < N) :
    lqtStageConst A B Q R xg N k =
      lqtStageConst A B Q R xg N (k + 1) + xg k ⬝ᵥ (Q k *ᵥ xg k) -
        lqtFeedforward A B Q R xg N k ⬝ᵥ
          (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) *ᵥ
            lqtFeedforward A B Q R xg N k) := by
  rw [lqtStageConst_def, lqtStageConst_def, show N - k = (N - (k + 1)) + 1 by omega,
    lqtBackwardConst_succ, show N - 1 - (N - (k + 1)) = k by omega, ← lqtStageP_def,
    ← lqtStageQ_def, ← lqtFeedforward_def]

/-- When the reference trajectory is identically zero ($x^g = 0$), `PaperLib.Matrix.lqtStageConst`
vanishes at every stage $k \in \mathbb{N}$. -/
theorem lqtStageConst_zero_eq_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtStageConst A B Q R 0 N k = 0 := by
  rw [lqtStageConst_def]
  induction N - k with
  | zero => simp
  | succ r ih =>
    rw [lqtBackwardConst_succ, ih, lqtBackwardVec_zero_eq_zero]
    simp

end BackwardRecursion

/-! ### Single-step LQT completion of squares -/

section CompletionOfSquares
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Single-step LQT completion of squares**: for $Q \succeq 0$, $R \succ 0$, and $P^+ \succeq 0$,
with $S = R + B^\top P^+ B$, $K = S^{-1} B^\top P^+ A$, and $k_{\mathrm{ff}} = S^{-1} B^\top q^+$,
the one-step LQT Bellman sum of stage cost and next-stage quadratic-affine value equals the
updated stage value plus the control-deviation quadratic form in $S$. -/
theorem lqt_step_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Pnext.PosSemidef)
    (xg qnext : n → ℝ) (cnext : ℝ) (x : n → ℝ) (u : m → ℝ) :
    (x - xg) ⬝ᵥ (Q *ᵥ (x - xg)) + u ⬝ᵥ (R *ᵥ u) +
      ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) -
        2 * (qnext ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + cnext) =
      (x ⬝ᵥ (riccatiStep A B Q R Pnext *ᵥ x) -
        2 * (((A - B * lqrGain A B R Pnext)ᵀ *ᵥ qnext + Q *ᵥ xg) ⬝ᵥ x) +
        (cnext + xg ⬝ᵥ (Q *ᵥ xg) -
          ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)) ⬝ᵥ
            (lqrControlHessian B R Pnext *ᵥ
              ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext))))) +
        (u + lqrGain A B R Pnext *ᵥ x -
          (lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)) ⬝ᵥ
          (lqrControlHessian B R Pnext *ᵥ
            (u + lqrGain A B R Pnext *ᵥ x -
              (lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext))) := by
  let S := lqrControlHessian B R Pnext
  let K := lqrGain A B R Pnext
  let kf := S⁻¹ *ᵥ (Bᵀ *ᵥ qnext)
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hPsymm : Pnext.IsSymm := hP.isHermitian.isSymm
  have hSsymm : S.IsSymm := isSymm_lqrControlHessian B hRsymm hPsymm
  have hSunit : IsUnit S := isUnit_lqrControlHessian B hR hP
  have hlqr := lqr_step_completion_of_squares A B Q hR hP x u
  have hQsub : (x - xg) ⬝ᵥ (Q *ᵥ (x - xg)) =
      x ⬝ᵥ (Q *ᵥ x) + xg ⬝ᵥ (Q *ᵥ xg) - 2 * ((Q *ᵥ xg) ⬝ᵥ x) := by
    rw [hQsymm.sub_dotProduct_mulVec_sub x xg, dotProduct_comm x (Q *ᵥ xg)]
  have hSkf : S *ᵥ kf = Bᵀ *ᵥ qnext := by
    dsimp only [kf]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSunit), one_mulVec]
  have hSsub : (u + K *ᵥ x - kf) ⬝ᵥ (S *ᵥ (u + K *ᵥ x - kf)) =
      (u + K *ᵥ x) ⬝ᵥ (S *ᵥ (u + K *ᵥ x)) + kf ⬝ᵥ (S *ᵥ kf) -
        2 * (u ⬝ᵥ (Bᵀ *ᵥ qnext) + (K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ qnext)) := by
    rw [hSsymm.sub_dotProduct_mulVec_sub (u + K *ᵥ x) kf, hSkf,
      add_dotProduct u (K *ᵥ x) (Bᵀ *ᵥ qnext)]
  have hBu : u ⬝ᵥ (Bᵀ *ᵥ qnext) = qnext ⬝ᵥ (B *ᵥ u) :=
    (dotProduct_mulVec_transpose B qnext u).symm
  have hBKx : (K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ qnext) = ((B * K)ᵀ *ᵥ qnext) ⬝ᵥ x := by
    rw [← dotProduct_mulVec_transpose B qnext (K *ᵥ x), mulVec_mulVec,
      dotProduct_mulVec_transpose (B * K) qnext x, dotProduct_comm]
  have hlin_next : qnext ⬝ᵥ (A *ᵥ x + B *ᵥ u) =
      (Aᵀ *ᵥ qnext) ⬝ᵥ x + qnext ⬝ᵥ (B *ᵥ u) := by
    rw [dotProduct_add, dotProduct_mulVec_transpose A qnext x, dotProduct_comm x]
  have hlin_curr : ((A - B * K)ᵀ *ᵥ qnext + Q *ᵥ xg) ⬝ᵥ x =
      (Aᵀ *ᵥ qnext) ⬝ᵥ x - ((B * K)ᵀ *ᵥ qnext) ⬝ᵥ x + (Q *ᵥ xg) ⬝ᵥ x := by
    rw [transpose_sub, sub_mulVec, add_dotProduct, sub_dotProduct]
  change (x - xg) ⬝ᵥ (Q *ᵥ (x - xg)) + u ⬝ᵥ (R *ᵥ u) +
      ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) -
        2 * (qnext ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + cnext) =
    (x ⬝ᵥ (riccatiStep A B Q R Pnext *ᵥ x) -
      2 * (((A - B * K)ᵀ *ᵥ qnext + Q *ᵥ xg) ⬝ᵥ x) +
      (cnext + xg ⬝ᵥ (Q *ᵥ xg) - kf ⬝ᵥ (S *ᵥ kf))) +
      (u + K *ᵥ x - kf) ⬝ᵥ (S *ᵥ (u + K *ᵥ x - kf))
  rw [hQsub, hSsub, hBu, hBKx, hlin_next, hlin_curr]
  linarith [hlqr]

/-- Pointwise single-step LQT lower bound: for every $u \in \mathbb{R}^m$, the one-step LQT
Bellman objective is bounded below by the updated quadratic-affine-constant value at $x$. -/
theorem le_lqt_step_cost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Pnext.PosSemidef)
    (xg qnext : n → ℝ) (cnext : ℝ) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (riccatiStep A B Q R Pnext *ᵥ x) -
        2 * (((A - B * lqrGain A B R Pnext)ᵀ *ᵥ qnext + Q *ᵥ xg) ⬝ᵥ x) +
        (cnext + xg ⬝ᵥ (Q *ᵥ xg) -
          ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)) ⬝ᵥ
            (lqrControlHessian B R Pnext *ᵥ
              ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)))) ≤
      (x - xg) ⬝ᵥ (Q *ᵥ (x - xg)) + u ⬝ᵥ (R *ᵥ u) +
        ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) -
          2 * (qnext ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + cnext) := by
  rw [lqt_step_completion_of_squares A B hQ hR hP xg qnext cnext x u]
  exact le_add_of_nonneg_right (posSemidef_quad_nonneg
    (posDef_lqrControlHessian B hR hP).posSemidef _)

/-- Unique pointwise minimization of the one-step LQT Bellman objective at
$u = -K x + k_{\mathrm{ff}}$. -/
theorem lqt_step_cost_eq_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Pnext.PosSemidef)
    (xg qnext : n → ℝ) (cnext : ℝ) (x : n → ℝ) (u : m → ℝ) :
    (x - xg) ⬝ᵥ (Q *ᵥ (x - xg)) + u ⬝ᵥ (R *ᵥ u) +
        ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) -
          2 * (qnext ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + cnext) =
      x ⬝ᵥ (riccatiStep A B Q R Pnext *ᵥ x) -
        2 * (((A - B * lqrGain A B R Pnext)ᵀ *ᵥ qnext + Q *ᵥ xg) ⬝ᵥ x) +
        (cnext + xg ⬝ᵥ (Q *ᵥ xg) -
          ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)) ⬝ᵥ
            (lqrControlHessian B R Pnext *ᵥ
              ((lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext)))) ↔
      u = -(lqrGain A B R Pnext *ᵥ x) + (lqrControlHessian B R Pnext)⁻¹ *ᵥ (Bᵀ *ᵥ qnext) := by
  rw [lqt_step_completion_of_squares A B hQ hR hP xg qnext cnext x u, add_eq_left,
    posDef_quad_eq_zero_iff (posDef_lqrControlHessian B hR hP), sub_eq_zero,
    add_comm u, eq_neg_add_iff_add_eq]

/-- **Stage-indexed single-step LQT completion of squares** for $k < N$: expresses the stage-$k$
cost plus the stage-$(k + 1)$ value-to-go in terms of the stage-$k$ value-to-go and the
stage-$k$ control deviation $u + K_k x - k_k^{\mathrm{ff}}$. -/
theorem lqt_stage_step_completion_of_squares (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N k : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) (hk : k < N)
    (x : n → ℝ) (u : m → ℝ) :
    (x - xg k) ⬝ᵥ (Q k *ᵥ (x - xg k)) + u ⬝ᵥ (R k *ᵥ u) +
      ((A k *ᵥ x + B k *ᵥ u) ⬝ᵥ (lqtStageP A B Q R N (k + 1) *ᵥ (A k *ᵥ x + B k *ᵥ u)) -
        2 * (lqtStageQ A B Q R xg N (k + 1) ⬝ᵥ (A k *ᵥ x + B k *ᵥ u)) +
        lqtStageConst A B Q R xg N (k + 1)) =
      (x ⬝ᵥ (lqtStageP A B Q R N k *ᵥ x) -
        2 * (lqtStageQ A B Q R xg N k ⬝ᵥ x) +
        lqtStageConst A B Q R xg N k) +
        (u + lqtFeedbackGain A B Q R N k *ᵥ x - lqtFeedforward A B Q R xg N k) ⬝ᵥ
          (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) *ᵥ
            (u + lqtFeedbackGain A B Q R N k *ᵥ x - lqtFeedforward A B Q R xg N k)) := by
  have hcomp := lqt_step_completion_of_squares (A k) (B k) (hQ k hk.le) (hR k hk)
    (posSemidef_lqtStageP A B hQ hR (k + 1)) (xg k) (lqtStageQ A B Q R xg N (k + 1))
    (lqtStageConst A B Q R xg N (k + 1)) x u
  rwa [← lqtStageP_of_lt A B Q R hk, ← lqtFeedbackGain_def, ← lqtStageQ_of_lt A B Q R xg hk,
    ← lqtFeedforward_def, ← lqtStageConst_of_lt A B Q R xg hk] at hcomp

end CompletionOfSquares

end PaperLib.Matrix
