/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.LinearQuadraticTracking.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Horizon LQT Dynamic Programming and Exact One-Iteration DDP Equivalence

Dynamic programming completion of squares, closed-loop optimal affine feedback-plus-feedforward
control, global optimality and uniqueness, exact one-iteration Differential Dynamic Programming
(DDP) equivalence, and concrete 2D tracking and sharpness witnesses for time-varying finite-horizon
discrete-time linear-quadratic tracking (LQT) on canonical `Matrix` carriers over $\mathbb{R}$,
handling empty index types (`IsEmpty n`, `IsEmpty m`) without extra hypotheses:

1. **Finite-horizon LQT dynamic programming
   (`PaperLib.Matrix.lqtFiniteCost_eq_completion_of_squares`)**: telescoping
   completion-of-squares identity, closed-loop optimal state trajectory
   `PaperLib.Matrix.lqtOptimalTrajectory` and affine controller
   `PaperLib.Matrix.lqtOptimalControl`, global optimality
   `PaperLib.Matrix.lqtFiniteCost_lqtOptimalControl_le`, and control uniqueness
   `PaperLib.Matrix.lqtFiniteCost_eq_optimal_iff`.
2. **Single-iteration DDP for LQT**: backward Q-function expansion
   (`PaperLib.Matrix.lqtDdpQxx`, `PaperLib.Matrix.lqtDdpQux`, `PaperLib.Matrix.lqtDdpQuu`,
   `PaperLib.Matrix.lqtDdpQx`, `PaperLib.Matrix.lqtDdpQu`), value Hessian, value half-gradient,
   and expected reduction (`PaperLib.Matrix.lqtDdpStageP`, `PaperLib.Matrix.lqtDdpStageV`,
   `PaperLib.Matrix.lqtDdpStageE`), DDP gains (`PaperLib.Matrix.lqtDdpGain`,
   `PaperLib.Matrix.lqtDdpFeedforward`), and full-step forward rollout
   (`PaperLib.Matrix.lqtDdpTrajectory`, `PaperLib.Matrix.lqtDdpControl`).
3. **Exact one-iteration DDP equivalence**: backward-pass identification
   (`PaperLib.Matrix.lqtDdpStageP_eq_lqtStageP`, `PaperLib.Matrix.lqtDdpStageV_eq`,
   `PaperLib.Matrix.lqtDdpGain_eq_lqtFeedbackGain`, `PaperLib.Matrix.lqtDdpFeedforward_eq`),
   exact one-step global optimality (`PaperLib.Matrix.lqtDdpControl_eq_lqtOptimalControl`,
   `PaperLib.Matrix.lqtFiniteCost_lqtDdpControl_eq_optimal`), and exact cost-reduction identity
   with strict improvement away from optimality
   (`PaperLib.Matrix.lqtFiniteCost_sub_lqtDdpControl_eq_expectedReduction`,
   `PaperLib.Matrix.lqtFiniteCost_lqtDdpControl_lt`).
4. **2D tracking, DDP, and control-penalty sharpness witnesses**:
   `PaperLib.Matrix.lqtFinTwoTrackingWitness`, `PaperLib.Matrix.lqtFinTwoSharpness_zeroPenalty`, and
   `PaperLib.Matrix.lqtFinTwoSharpness_negDef`.

## Main declarations

- `PaperLib.Matrix.lqtFiniteCost_eq_completion_of_squares`.
- `PaperLib.Matrix.lqtOptimalTrajectory`, `PaperLib.Matrix.lqtOptimalTrajectory_def`,
  `PaperLib.Matrix.lqtOptimalTrajectory_zero`, `PaperLib.Matrix.lqtOptimalTrajectory_succ`.
- `PaperLib.Matrix.lqtOptimalControl`, `PaperLib.Matrix.lqtOptimalControl_def`,
  `PaperLib.Matrix.lqtOptimalControl_of_lt`, `PaperLib.Matrix.lqtOptimalControl_of_le`.
- `PaperLib.Matrix.tvControlTrajectory_lqtOptimalControl`,
  `PaperLib.Matrix.lqtFiniteCost_lqtOptimalControl`,
  `PaperLib.Matrix.lqtFiniteCost_lqtOptimalControl_le`,
  `PaperLib.Matrix.lqtFiniteCost_eq_optimal_iff`.
- `PaperLib.Matrix.lqtDdpStageP`, `PaperLib.Matrix.lqtDdpStageV`,
  `PaperLib.Matrix.lqtDdpStageE`, `PaperLib.Matrix.lqtDdpQxx`, `PaperLib.Matrix.lqtDdpQux`,
  `PaperLib.Matrix.lqtDdpQuu`, `PaperLib.Matrix.lqtDdpQx`, `PaperLib.Matrix.lqtDdpQu`,
  `PaperLib.Matrix.lqtDdpGain`, `PaperLib.Matrix.lqtDdpFeedforward`,
  `PaperLib.Matrix.lqtDdpTrajectory`, `PaperLib.Matrix.lqtDdpControl`.
- `PaperLib.Matrix.lqtDdpStageP_eq_lqtStageP`, `PaperLib.Matrix.lqtDdpStageV_eq`,
  `PaperLib.Matrix.lqtDdpQuu_eq_lqrControlHessian`,
  `PaperLib.Matrix.lqtDdpGain_eq_lqtFeedbackGain`,
  `PaperLib.Matrix.lqtDdpFeedforward_eq`,
  `PaperLib.Matrix.lqtDdpTrajectory_eq_lqtOptimalTrajectory`,
  `PaperLib.Matrix.lqtDdpControl_eq_lqtOptimalControl`,
  `PaperLib.Matrix.tvControlTrajectory_lqtDdpControl`,
  `PaperLib.Matrix.lqtFiniteCost_lqtDdpControl_eq_optimal`,
  `PaperLib.Matrix.lqtFiniteCost_sub_lqtDdpControl_eq_expectedReduction`,
  `PaperLib.Matrix.lqtFiniteCost_lqtDdpControl_lt`.
- `PaperLib.Matrix.lqtFinTwoTrackingWitness`, `PaperLib.Matrix.lqtFinTwoSharpness_zeroPenalty`,
  `PaperLib.Matrix.lqtFinTwoSharpness_negDef`.

## References

* Kun Cao, Muqing Cao, Shenghai Yuan, Lihua Xie, *DIRECT: A Differential Dynamic Programming
  Based Framework for Trajectory Generation*, arXiv:2109.04686 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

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

private lemma isSymm_sub_dotProduct_mulVec_sub {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) :
    (x - y) ⬝ᵥ (M *ᵥ (x - y)) =
      x ⬝ᵥ (M *ᵥ x) - 2 * ((M *ᵥ y) ⬝ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
  have hxy : y ⬝ᵥ (M *ᵥ x) = (M *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_mulVec_transpose, hM.eq, dotProduct_comm]
  have hxy' : x ⬝ᵥ (M *ᵥ y) = (M *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxy, hxy']
  ring

end PrivateHelpers

/-! ### Finite-horizon LQT dynamic programming -/

section FiniteHorizonDynamicProgramming
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Finite-horizon LQT completion-of-squares identity**: for any horizon $N$, initial state $x_0$,
and control sequence $u$, `PaperLib.Matrix.lqtFiniteCost A B Q R xg N x₀ u` equals
$x_0 \cdot P_0 x_0 - 2 q_0 \cdot x_0 + c_0$ plus the sum of quadratic control-deviation penalties
over $0 \le k < N$. -/
theorem lqtFiniteCost_eq_completion_of_squares (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ u =
      (x₀ ⬝ᵥ (lqtStageP A B Q R N 0 *ᵥ x₀) -
        2 * (lqtStageQ A B Q R xg N 0 ⬝ᵥ x₀) +
        lqtStageConst A B Q R xg N 0) +
        ∑ k ∈ Finset.range N,
          (u k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ u k -
              lqtFeedforward A B Q R xg N k) ⬝ᵥ
            (lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) *ᵥ
              (u k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ u k -
                lqtFeedforward A B Q R xg N k)) := by
  let x := tvControlTrajectory A B x₀ u
  let P := lqtStageP A B Q R N
  let q := lqtStageQ A B Q R xg N
  let c := lqtStageConst A B Q R xg N
  let K := lqtFeedbackGain A B Q R N
  let kff := lqtFeedforward A B Q R xg N
  let V : ℕ → (n → ℝ) → ℝ := fun k y ↦ y ⬝ᵥ (P k *ᵥ y) - 2 * (q k ⬝ᵥ y) + c k
  have hstep : ∀ k < N,
      ((x k - xg k) ⬝ᵥ (Q k *ᵥ (x k - xg k)) + u k ⬝ᵥ (R k *ᵥ u k)) =
        (V k (x k) - V (k + 1) (x (k + 1))) +
          (u k + K k *ᵥ x k - kff k) ⬝ᵥ
            (lqrControlHessian (B k) (R k) (P (k + 1)) *ᵥ (u k + K k *ᵥ x k - kff k)) := by
    intro k hk
    have hcomp := lqt_stage_step_completion_of_squares A B xg hQ hR hk (x k) (u k)
    have hxsucc : x (k + 1) = A k *ᵥ x k + B k *ᵥ u k :=
      tvControlTrajectory_succ A B x₀ u k
    change (x k - xg k) ⬝ᵥ (Q k *ᵥ (x k - xg k)) + u k ⬝ᵥ (R k *ᵥ u k) =
      (V k (x k) - V (k + 1) (x (k + 1))) +
        (u k + K k *ᵥ x k - kff k) ⬝ᵥ
          (lqrControlHessian (B k) (R k) (P (k + 1)) *ᵥ (u k + K k *ᵥ x k - kff k))
    dsimp only [V, P, q, c, K, kff]
    rw [hxsucc]
    linarith
  have htele : ∀ M ≤ N,
      (∑ k ∈ Finset.range M, (V k (x k) - V (k + 1) (x (k + 1)))) = V 0 (x 0) - V M (x M) := by
    intro M _
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt (by omega))]
      ring
  have hsum_eq :
      (∑ k ∈ Finset.range N, ((x k - xg k) ⬝ᵥ (Q k *ᵥ (x k - xg k)) + u k ⬝ᵥ (R k *ᵥ u k))) =
        (∑ k ∈ Finset.range N, (V k (x k) - V (k + 1) (x (k + 1)))) +
          ∑ k ∈ Finset.range N,
            (u k + K k *ᵥ x k - kff k) ⬝ᵥ
              (lqrControlHessian (B k) (R k) (P (k + 1)) *ᵥ (u k + K k *ᵥ x k - kff k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  have hVN : V N (x N) = (x N - xg N) ⬝ᵥ (Q N *ᵥ (x N - xg N)) := by
    have hQNsymm : (Q N).IsSymm := (hQ N le_rfl).isHermitian.isSymm
    dsimp only [V, P, q, c]
    rw [lqtStageP_self, lqtStageQ_self, lqtStageConst_self,
      isSymm_sub_dotProduct_mulVec_sub hQNsymm (x N) (xg N)]
  rw [lqtFiniteCost_def]
  change (∑ k ∈ Finset.range N, ((x k - xg k) ⬝ᵥ (Q k *ᵥ (x k - xg k)) + u k ⬝ᵥ (R k *ᵥ u k))) +
      (x N - xg N) ⬝ᵥ (Q N *ᵥ (x N - xg N)) = _
  rw [hsum_eq, htele N le_rfl, hVN]
  have hx0 : x 0 = x₀ := tvControlTrajectory_zero A B x₀ u
  change (V 0 (x 0) - (x N - xg N) ⬝ᵥ (Q N *ᵥ (x N - xg N)) + _) +
      (x N - xg N) ⬝ᵥ (Q N *ᵥ (x N - xg N)) = V 0 x₀ + _
  rw [hx0]
  ring

/-- Optimal finite-horizon closed-loop LQT state trajectory $x^\star_k$ for horizon $N$, evolving
under affine feedback-plus-feedforward $-K_k x^\star_k + k_k^{\mathrm{ff}}$ for $k < N$ and free
dynamics $A_k x^\star_k$ for $k \ge N$. -/
noncomputable def lqtOptimalTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := lqtOptimalTrajectory A B Q R xg N x₀ k
      if k < N then
        A k *ᵥ xk + B k *ᵥ (-(lqtFeedbackGain A B Q R N k *ᵥ xk) + lqtFeedforward A B Q R xg N k)
      else A k *ᵥ xk

/-- Structural recursion characterization of `PaperLib.Matrix.lqtOptimalTrajectory`. -/
theorem lqtOptimalTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) :
    lqtOptimalTrajectory A B Q R xg N x₀ =
      Nat.rec x₀ (fun k xk ↦
        if k < N then
          A k *ᵥ xk +
            B k *ᵥ (-(lqtFeedbackGain A B Q R N k *ᵥ xk) + lqtFeedforward A B Q R xg N k)
        else A k *ᵥ xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if k < N then
        A k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k +
          B k *ᵥ (-(lqtFeedbackGain A B Q R N k *ᵥ
            lqtOptimalTrajectory A B Q R xg N x₀ k) + lqtFeedforward A B Q R xg N k)
      else A k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) = _
    rw [ih]

/-- At time step $0$, `PaperLib.Matrix.lqtOptimalTrajectory` equals the initial state $x_0$. -/
@[simp, grind =]
lemma lqtOptimalTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ) :
    lqtOptimalTrajectory A B Q R xg N x₀ 0 = x₀ := by rfl

/-- One-step recursion for `PaperLib.Matrix.lqtOptimalTrajectory` at step $k + 1$. -/
@[simp, grind =]
lemma lqtOptimalTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    lqtOptimalTrajectory A B Q R xg N x₀ (k + 1) =
      if k < N then
        A k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k +
          B k *ᵥ (-(lqtFeedbackGain A B Q R N k *ᵥ
            lqtOptimalTrajectory A B Q R xg N x₀ k) + lqtFeedforward A B Q R xg N k)
      else A k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k := by rfl

/-- Optimal finite-horizon closed-loop LQT control sequence
$u^\star(k) = -K_k x^\star_k + k_k^{\mathrm{ff}}$ for $k < N$ and $0$ for $k \ge N$. -/
noncomputable def lqtOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    (k : ℕ) : m → ℝ :=
  if k < N then
    -(lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) +
      lqtFeedforward A B Q R xg N k
  else 0

/-- Definitional piecewise formula for `PaperLib.Matrix.lqtOptimalControl`. -/
theorem lqtOptimalControl_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    lqtOptimalControl A B Q R xg N x₀ k =
      if k < N then
        -(lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) +
          lqtFeedforward A B Q R xg N k
      else 0 := by rfl

/-- For $k < N$, `PaperLib.Matrix.lqtOptimalControl` equals $-K_k x^\star_k + k_k^{\mathrm{ff}}$. -/
@[simp, grind =]
lemma lqtOptimalControl_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    {k : ℕ} (hk : k < N) :
    lqtOptimalControl A B Q R xg N x₀ k =
      -(lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) +
        lqtFeedforward A B Q R xg N k := by
  simp [lqtOptimalControl, hk]

/-- For $k \ge N$, `PaperLib.Matrix.lqtOptimalControl` vanishes. -/
@[simp, grind =]
lemma lqtOptimalControl_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    {k : ℕ} (hk : N ≤ k) :
    lqtOptimalControl A B Q R xg N x₀ k = 0 := by
  simp [lqtOptimalControl, not_lt_of_ge hk]

/-- For every step $k \in \mathbb{N}$, the state trajectory generated by `lqtOptimalControl` equals
`lqtOptimalTrajectory`. -/
theorem tvControlTrajectory_lqtOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    tvControlTrajectory A B x₀ (lqtOptimalControl A B Q R xg N x₀) k =
      lqtOptimalTrajectory A B Q R xg N x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvControlTrajectory_succ, ih, lqtOptimalTrajectory_succ]
    by_cases hk : k < N <;> simp [hk, not_lt.mp]

/-- The $N$-step LQT cost of `lqtOptimalControl` equals $x_0 \cdot P_0 x_0 - 2 q_0 \cdot x_0 + c_0$.
-/
theorem lqtFiniteCost_lqtOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) (x₀ : n → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ (lqtOptimalControl A B Q R xg N x₀) =
      x₀ ⬝ᵥ (lqtStageP A B Q R N 0 *ᵥ x₀) -
        2 * (lqtStageQ A B Q R xg N 0 ⬝ᵥ x₀) +
        lqtStageConst A B Q R xg N 0 := by
  rw [lqtFiniteCost_eq_completion_of_squares A B xg hQ hR x₀
      (lqtOptimalControl A B Q R xg N x₀),
    Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
  rw [lqtOptimalControl_of_lt A B Q R xg N x₀ (Finset.mem_range.mp hk),
    tvControlTrajectory_lqtOptimalControl]
  have hzero :
      -(lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) +
          lqtFeedforward A B Q R xg N k +
        lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k -
          lqtFeedforward A B Q R xg N k = 0 := by
    abel
  rw [hzero, zero_dotProduct]

/-- **Global optimality of finite-horizon LQT affine feedback**: for every control sequence $u$,
$J_N^{\mathrm{LQT}}(x_0, u^\star) \le J_N^{\mathrm{LQT}}(x_0, u)$. -/
theorem lqtFiniteCost_lqtOptimalControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ (lqtOptimalControl A B Q R xg N x₀) ≤
      lqtFiniteCost A B Q R xg N x₀ u := by
  rw [lqtFiniteCost_lqtOptimalControl A B xg hQ hR x₀,
    lqtFiniteCost_eq_completion_of_squares A B xg hQ hR x₀ u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ posSemidef_quad_nonneg
    (posDef_lqtControlHessian_stage A B hQ hR (Finset.mem_range.mp hk)).posSemidef _)

/-- **Uniqueness of the finite-horizon LQT optimal control**:
$J_N^{\mathrm{LQT}}(x_0, u) = J_N^{\mathrm{LQT}}(x_0, u^\star)$ if and only if
$u(k) = u^\star(k)$ for all $0 \le k < N$. -/
theorem lqtFiniteCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ u =
        lqtFiniteCost A B Q R xg N x₀ (lqtOptimalControl A B Q R xg N x₀) ↔
      ∀ k < N, u k = lqtOptimalControl A B Q R xg N x₀ k := by
  rw [lqtFiniteCost_lqtOptimalControl A B xg hQ hR x₀,
    lqtFiniteCost_eq_completion_of_squares A B xg hQ hR x₀ u, add_eq_left]
  let v : ℕ → m → ℝ := fun k ↦
    u k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ u k -
      lqtFeedforward A B Q R xg N k
  let S : ℕ → Matrix m m ℝ := fun k ↦ lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1))
  have hnn : ∀ k ∈ Finset.range N, 0 ≤ v k ⬝ᵥ (S k *ᵥ v k) := fun k hk ↦
    posSemidef_quad_nonneg
      (posDef_lqtControlHessian_stage A B hQ hR (Finset.mem_range.mp hk)).posSemidef (v k)
  change (∑ k ∈ Finset.range N, v k ⬝ᵥ (S k *ᵥ v k)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have hv0 : ∀ k < N, v k = 0 := fun k hk ↦
      (posDef_quad_eq_zero_iff (posDef_lqtControlHessian_stage A B hQ hR hk) (v k)).mp
        (h k (Finset.mem_range.mpr hk))
    have htraj : ∀ k ≤ N,
        tvControlTrajectory A B x₀ u k = lqtOptimalTrajectory A B Q R xg N x₀ k := by
      intro k hkN
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hkN
        have ihk := ih (Nat.le_of_lt hk_lt)
        have hvk : u k =
            -(lqtFeedbackGain A B Q R N k *ᵥ lqtOptimalTrajectory A B Q R xg N x₀ k) +
              lqtFeedforward A B Q R xg N k := by
          have hsub : u k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ u k =
              lqtFeedforward A B Q R xg N k := sub_eq_zero.mp (hv0 k hk_lt)
          rw [ihk] at hsub
          exact eq_neg_add_of_add_eq (by rw [add_comm]; exact hsub)
        rw [tvControlTrajectory_succ, ihk, hvk, lqtOptimalTrajectory_succ]
        simp [hk_lt]
    intro k hk
    have hsub : u k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ u k =
        lqtFeedforward A B Q R xg N k := sub_eq_zero.mp (hv0 k hk)
    rw [htraj k (Nat.le_of_lt hk)] at hsub
    rw [lqtOptimalControl_of_lt A B Q R xg N x₀ hk]
    exact eq_neg_add_of_add_eq (by rw [add_comm]; exact hsub)
  · have hk' : k < N := Finset.mem_range.mp hk
    have htraj : tvControlTrajectory A B x₀ u k =
        tvControlTrajectory A B x₀ (lqtOptimalControl A B Q R xg N x₀) k :=
      tvControlTrajectory_congr fun j hj ↦ h j (lt_trans hj hk')
    rw [posDef_quad_eq_zero_iff (posDef_lqtControlHessian_stage A B hQ hR hk')]
    dsimp only [v]
    rw [h k hk', htraj, tvControlTrajectory_lqtOptimalControl,
      lqtOptimalControl_of_lt A B Q R xg N x₀ hk']
    abel

end FiniteHorizonDynamicProgramming

/-! ### Single-iteration DDP for LQT and exact one-step equivalence -/

section DdpIteration
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Backward DDP value Hessian recursion indexed by remaining steps $r \in \mathbb{N}$ on horizon
$N$: $P^{\mathrm{DDP},(0)} = Q_N$ and
$P^{\mathrm{DDP},(r + 1)} = Q_{xx,k} - Q_{ux,k}^\top Q_{uu,k}^{-1} Q_{ux,k}$ for $k = N - 1 - r$. -/
noncomputable def lqtDdpBackwardMat (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) : ℕ → Matrix n n ℝ
  | 0 => Q N
  | r + 1 =>
      let k := N - 1 - r
      let Pnext := lqtDdpBackwardMat A B Q R N r
      let Qxx := Q k + (A k)ᵀ * Pnext * A k
      let Qux := (B k)ᵀ * Pnext * A k
      let Quu := R k + (B k)ᵀ * Pnext * B k
      Qxx - Quxᵀ * Quu⁻¹ * Qux

/-- **Forward-time-indexed DDP value Hessian** $P_k^{\mathrm{DDP}} := P^{\mathrm{DDP},(N - k)}$
at stage $k$ on horizon $N$. -/
noncomputable def lqtDdpStageP (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix n n ℝ :=
  lqtDdpBackwardMat A B Q R N (N - k)

/-- Definitional formula for `PaperLib.Matrix.lqtDdpStageP`. -/
theorem lqtDdpStageP_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) :
    lqtDdpStageP A B Q R N k = lqtDdpBackwardMat A B Q R N (N - k) := by rfl

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtDdpStageP` equals $Q_N$. -/
@[simp, grind =]
lemma lqtDdpStageP_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ) :
    lqtDdpStageP A B Q R N N = Q N := by
  simp [lqtDdpStageP, lqtDdpBackwardMat]

/-- DDP second-order $Q$-function state Hessian
$Q_{xx,k} = Q_k + A_k^\top P_{k+1}^{\mathrm{DDP}} A_k$. -/
noncomputable def lqtDdpQxx (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix n n ℝ :=
  Q k + (A k)ᵀ * lqtDdpStageP A B Q R N (k + 1) * A k

/-- DDP second-order $Q$-function cross Hessian $Q_{ux,k} = B_k^\top P_{k+1}^{\mathrm{DDP}} A_k$. -/
noncomputable def lqtDdpQux (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix m n ℝ :=
  (B k)ᵀ * lqtDdpStageP A B Q R N (k + 1) * A k

/-- DDP second-order $Q$-function control Hessian
$Q_{uu,k} = R_k + B_k^\top P_{k+1}^{\mathrm{DDP}} B_k$. -/
noncomputable def lqtDdpQuu (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix m m ℝ :=
  R k + (B k)ᵀ * lqtDdpStageP A B Q R N (k + 1) * B k

/-- DDP feedback gain $K_k^{\mathrm{DDP}} = Q_{uu,k}^{-1} Q_{ux,k}$. -/
noncomputable def lqtDdpGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N k : ℕ) : Matrix m n ℝ :=
  (lqtDdpQuu A B Q R N k)⁻¹ * lqtDdpQux A B Q R N k

/-- Backward DDP recursion step for `PaperLib.Matrix.lqtDdpStageP` at $k < N$. -/
theorem lqtDdpStageP_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {N k : ℕ} (hk : k < N) :
    lqtDdpStageP A B Q R N k =
      lqtDdpQxx A B Q R N k -
        (lqtDdpQux A B Q R N k)ᵀ * (lqtDdpQuu A B Q R N k)⁻¹ * lqtDdpQux A B Q R N k := by
  rw [lqtDdpStageP_def, show N - k = (N - (k + 1)) + 1 by omega]
  dsimp only [lqtDdpBackwardMat]
  rw [show N - 1 - (N - (k + 1)) = k by omega]
  rfl

/-- Backward DDP value half-gradient recursion indexed by remaining steps $r \in \mathbb{N}$ around
nominal control $\bar{u}$ with nominal trajectory $\bar{x}_k = x(k; A, B, x_0, \bar{u})$. -/
noncomputable def lqtDdpBackwardVec (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => Q N *ᵥ (tvControlTrajectory A B x₀ ubar N - xg N)
  | r + 1 =>
      let k := N - 1 - r
      let xbar := tvControlTrajectory A B x₀ ubar
      let vnext := lqtDdpBackwardVec A B Q R xg N x₀ ubar r
      let Qx := Q k *ᵥ (xbar k - xg k) + (A k)ᵀ *ᵥ vnext
      let Qu := R k *ᵥ ubar k + (B k)ᵀ *ᵥ vnext
      let Kddp := lqtDdpGain A B Q R N k
      Qx - Kddpᵀ *ᵥ Qu

/-- **Forward-time-indexed DDP value half-gradient** $v_k := v^{(N - k)}$ at stage $k$ on horizon
$N$. -/
noncomputable def lqtDdpStageV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : n → ℝ :=
  lqtDdpBackwardVec A B Q R xg N x₀ ubar (N - k)

/-- Definitional formula for `PaperLib.Matrix.lqtDdpStageV`. -/
theorem lqtDdpStageV_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) :
    lqtDdpStageV A B Q R xg N x₀ ubar k =
      lqtDdpBackwardVec A B Q R xg N x₀ ubar (N - k) := by rfl

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtDdpStageV` equals $Q_N(\bar{x}_N - x_N^g)$. -/
@[simp, grind =]
lemma lqtDdpStageV_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtDdpStageV A B Q R xg N x₀ ubar N =
      Q N *ᵥ (tvControlTrajectory A B x₀ ubar N - xg N) := by
  simp [lqtDdpStageV, lqtDdpBackwardVec]

/-- DDP $Q$-function state half-gradient $Q_{x,k} = Q_k(\bar{x}_k - x_k^g) + A_k^\top v_{k+1}$. -/
noncomputable def lqtDdpQx (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : n → ℝ :=
  Q k *ᵥ (tvControlTrajectory A B x₀ ubar k - xg k) +
    (A k)ᵀ *ᵥ lqtDdpStageV A B Q R xg N x₀ ubar (k + 1)

/-- DDP $Q$-function control half-gradient $Q_{u,k} = R_k \bar{u}(k) + B_k^\top v_{k+1}$. -/
noncomputable def lqtDdpQu (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  R k *ᵥ ubar k + (B k)ᵀ *ᵥ lqtDdpStageV A B Q R xg N x₀ ubar (k + 1)

/-- DDP feedforward control increment $k_k^{\mathrm{DDP}} = -Q_{uu,k}^{-1} Q_{u,k}$. -/
noncomputable def lqtDdpFeedforward (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  -((lqtDdpQuu A B Q R N k)⁻¹ *ᵥ lqtDdpQu A B Q R xg N x₀ ubar k)

/-- Backward DDP half-gradient step for `PaperLib.Matrix.lqtDdpStageV` at $k < N$:
$v_k = Q_{x,k} - (K_k^{\mathrm{DDP}})^\top Q_{u,k}$. -/
theorem lqtDdpStageV_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N : ℕ}
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    lqtDdpStageV A B Q R xg N x₀ ubar k =
      lqtDdpQx A B Q R xg N x₀ ubar k -
        (lqtDdpGain A B Q R N k)ᵀ *ᵥ lqtDdpQu A B Q R xg N x₀ ubar k := by
  rw [lqtDdpStageV_def, show N - k = (N - (k + 1)) + 1 by omega]
  dsimp only [lqtDdpBackwardVec]
  rw [show N - 1 - (N - (k + 1)) = k by omega]
  rfl

/-- Backward DDP expected cost-reduction recursion indexed by remaining steps $r \in \mathbb{N}$:
$E^{(0)} = 0$ and $E^{(r + 1)} = E^{(r)} + k_k^{\mathrm{DDP}} \cdot (Q_{uu,k} k_k^{\mathrm{DDP}})$
for $k = N - 1 - r$. -/
noncomputable def lqtDdpBackwardReduction (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
      let k := N - 1 - r
      let kddp := lqtDdpFeedforward A B Q R xg N x₀ ubar k
      lqtDdpBackwardReduction A B Q R xg N x₀ ubar r +
        kddp ⬝ᵥ (lqtDdpQuu A B Q R N k *ᵥ kddp)

/-- **Forward-time-indexed DDP expected cost reduction** $E_k := E^{(N - k)}$ at stage $k$ on
horizon $N$. -/
noncomputable def lqtDdpStageE (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : ℝ :=
  lqtDdpBackwardReduction A B Q R xg N x₀ ubar (N - k)

/-- At the terminal time $k = N$, `PaperLib.Matrix.lqtDdpStageE` equals `0`. -/
@[simp, grind =]
lemma lqtDdpStageE_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtDdpStageE A B Q R xg N x₀ ubar N = 0 := by
  simp [lqtDdpStageE, lqtDdpBackwardReduction]

/-- Backward recursion step for `PaperLib.Matrix.lqtDdpStageE` at $k < N$. -/
theorem lqtDdpStageE_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) {N : ℕ}
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    lqtDdpStageE A B Q R xg N x₀ ubar k =
      lqtDdpStageE A B Q R xg N x₀ ubar (k + 1) +
        lqtDdpFeedforward A B Q R xg N x₀ ubar k ⬝ᵥ
          (lqtDdpQuu A B Q R N k *ᵥ lqtDdpFeedforward A B Q R xg N x₀ ubar k) := by
  rw [lqtDdpStageE, show N - k = (N - (k + 1)) + 1 by omega]
  dsimp only [lqtDdpBackwardReduction]
  rw [show N - 1 - (N - (k + 1)) = k by omega]
  rfl

/-- Sum formula for `PaperLib.Matrix.lqtDdpStageE` at stage $0$:
$E_0 = \sum_{k=0}^{N-1} k_k^{\mathrm{DDP}} \cdot (Q_{uu,k} k_k^{\mathrm{DDP}})$. -/
theorem lqtDdpStageE_zero_eq_sum (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtDdpStageE A B Q R xg N x₀ ubar 0 =
      ∑ k ∈ Finset.range N,
        lqtDdpFeedforward A B Q R xg N x₀ ubar k ⬝ᵥ
          (lqtDdpQuu A B Q R N k *ᵥ lqtDdpFeedforward A B Q R xg N x₀ ubar k) := by
  have hrec : ∀ r ≤ N,
      lqtDdpStageE A B Q R xg N x₀ ubar (N - r) =
        ∑ k ∈ Finset.Ico (N - r) N,
          lqtDdpFeedforward A B Q R xg N x₀ ubar k ⬝ᵥ
            (lqtDdpQuu A B Q R N k *ᵥ lqtDdpFeedforward A B Q R xg N x₀ ubar k) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hk : N - (r + 1) < N := by omega
      have hsucc : N - (r + 1) + 1 = N - r := by omega
      rw [lqtDdpStageE_of_lt A B Q R xg x₀ ubar hk, hsucc, ih (Nat.le_of_succ_le hr),
        Finset.sum_eq_sum_Ico_succ_bot hk, hsucc, add_comm]
  simpa using hrec N le_rfl

/-- Full-step DDP forward trajectory $x_k^{\mathrm{DDP}}$ initialized at $x_0^{\mathrm{DDP}} = x_0$
with step size $\alpha = 1$. -/
noncomputable def lqtDdpTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := lqtDdpTrajectory A B Q R xg N x₀ ubar k
      let xbar := tvControlTrajectory A B x₀ ubar k
      if k < N then
        A k *ᵥ xk + B k *ᵥ (ubar k + lqtDdpFeedforward A B Q R xg N x₀ ubar k -
          lqtDdpGain A B Q R N k *ᵥ (xk - xbar))
      else A k *ᵥ xk

/-- At time step $0$, `PaperLib.Matrix.lqtDdpTrajectory` equals $x_0$. -/
@[simp, grind =]
lemma lqtDdpTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtDdpTrajectory A B Q R xg N x₀ ubar 0 = x₀ := by rfl

/-- One-step recursion for `PaperLib.Matrix.lqtDdpTrajectory` at step $k + 1$. -/
@[simp, grind =]
lemma lqtDdpTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) :
    lqtDdpTrajectory A B Q R xg N x₀ ubar (k + 1) =
      if k < N then
        A k *ᵥ lqtDdpTrajectory A B Q R xg N x₀ ubar k +
          B k *ᵥ (ubar k + lqtDdpFeedforward A B Q R xg N x₀ ubar k -
            lqtDdpGain A B Q R N k *ᵥ
              (lqtDdpTrajectory A B Q R xg N x₀ ubar k - tvControlTrajectory A B x₀ ubar k))
      else A k *ᵥ lqtDdpTrajectory A B Q R xg N x₀ ubar k := by rfl

/-- Full-step DDP updated control $u^{\mathrm{DDP}}(k)$ for $k < N$, vanishing for $k \ge N$. -/
noncomputable def lqtDdpControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  if k < N then
    ubar k + lqtDdpFeedforward A B Q R xg N x₀ ubar k -
      lqtDdpGain A B Q R N k *ᵥ
        (lqtDdpTrajectory A B Q R xg N x₀ ubar k - tvControlTrajectory A B x₀ ubar k)
  else 0

/-- For $k < N$, `PaperLib.Matrix.lqtDdpControl` evaluates the full-step affine DDP update. -/
@[simp, grind =]
lemma lqtDdpControl_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    lqtDdpControl A B Q R xg N x₀ ubar k =
      ubar k + lqtDdpFeedforward A B Q R xg N x₀ ubar k -
        lqtDdpGain A B Q R N k *ᵥ
          (lqtDdpTrajectory A B Q R xg N x₀ ubar k - tvControlTrajectory A B x₀ ubar k) := by
  simp [lqtDdpControl, hk]

/-- For $k \ge N$, `PaperLib.Matrix.lqtDdpControl` vanishes. -/
@[simp, grind =]
lemma lqtDdpControl_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : N ≤ k) :
    lqtDdpControl A B Q R xg N x₀ ubar k = 0 := by
  simp [lqtDdpControl, not_lt_of_ge hk]

/-- For every $k \in \mathbb{N}$, the state trajectory generated by `lqtDdpControl` equals
`lqtDdpTrajectory`. -/
theorem tvControlTrajectory_lqtDdpControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (xg : ℕ → n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) :
    tvControlTrajectory A B x₀ (lqtDdpControl A B Q R xg N x₀ ubar) k =
      lqtDdpTrajectory A B Q R xg N x₀ ubar k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvControlTrajectory_succ, ih, lqtDdpTrajectory_succ]
    by_cases hk : k < N <;> simp [hk, not_lt.mp]

/-- **Backward-pass Hessian equivalence**: $P_k^{\mathrm{DDP}} = P_k$ for all $k \in \mathbb{N}$
whenever all $Q_j$ ($j \le N$) and $R_j$ ($j < N$) are symmetric. -/
theorem lqtDdpStageP_eq_lqtStageP (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).IsSymm) (hR : ∀ j < N, (R j).IsSymm) (k : ℕ) :
    lqtDdpStageP A B Q R N k = lqtStageP A B Q R N k := by
  rw [lqtDdpStageP_def, lqtStageP_def]
  have hrec : ∀ r ≤ N, lqtDdpBackwardMat A B Q R N r = lqtBackwardMat A B Q R N r := by
    intro r hr
    induction r with
    | zero => rw [lqtBackwardMat_zero]; rfl
    | succ r ih =>
      have hr_le : r ≤ N := Nat.le_of_succ_le hr
      have hPsymm : (lqtBackwardMat A B Q R N r).IsSymm := isSymm_lqtBackwardMat A B hQ hR hr_le
      dsimp only [lqtDdpBackwardMat]
      rw [lqtBackwardMat_succ, ih hr_le, riccatiStep_def, lqrControlHessian_def, sub_eq_add_neg,
        add_assoc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPsymm.eq]
      simp only [Matrix.mul_assoc, sub_eq_add_neg, add_assoc]
  exact hrec (N - k) (Nat.sub_le N k)

/-- **Control-Hessian identification**: $Q_{uu,k} = S_k$ for all $k \in \mathbb{N}$. -/
theorem lqtDdpQuu_eq_lqrControlHessian (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).IsSymm) (hR : ∀ j < N, (R j).IsSymm) (k : ℕ) :
    lqtDdpQuu A B Q R N k = lqrControlHessian (B k) (R k) (lqtStageP A B Q R N (k + 1)) := by
  rw [lqtDdpQuu, lqtDdpStageP_eq_lqtStageP A B hQ hR (k + 1), lqrControlHessian_def]

/-- **DDP feedback gain identification**: $K_k^{\mathrm{DDP}} = K_k$ for all $k \in \mathbb{N}$. -/
theorem lqtDdpGain_eq_lqtFeedbackGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).IsSymm) (hR : ∀ j < N, (R j).IsSymm) (k : ℕ) :
    lqtDdpGain A B Q R N k = lqtFeedbackGain A B Q R N k := by
  rw [lqtDdpGain, lqtDdpQuu_eq_lqrControlHessian A B hQ hR k, lqtDdpQux,
    lqtDdpStageP_eq_lqtStageP A B hQ hR (k + 1), lqtFeedbackGain_def, lqrGain_def]

/-- **Backward-pass value-gradient identification**: for $k \le N$,
$v_k = P_k \bar{x}_k - q_k$. -/
theorem lqtDdpStageV_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : k ≤ N) :
    lqtDdpStageV A B Q R xg N x₀ ubar k =
      lqtStageP A B Q R N k *ᵥ tvControlTrajectory A B x₀ ubar k -
        lqtStageQ A B Q R xg N k := by
  have hQsymm : ∀ j ≤ N, (Q j).IsSymm := fun j hj ↦ (hQ j hj).isHermitian.isSymm
  have hRsymm : ∀ j < N, (R j).IsSymm := fun j hj ↦ (hR j hj).isHermitian.isSymm
  have hrec : ∀ r ≤ N,
      lqtDdpStageV A B Q R xg N x₀ ubar (N - r) =
        lqtStageP A B Q R N (N - r) *ᵥ tvControlTrajectory A B x₀ ubar (N - r) -
          lqtStageQ A B Q R xg N (N - r) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.sub_zero, lqtDdpStageV_self, lqtStageP_self, lqtStageQ_self, mulVec_sub]
    | succ r ih =>
      have hk_lt : N - (r + 1) < N := by omega
      let j := N - (r + 1)
      have hj1 : j + 1 = N - r := by omega
      have ih_j1 :
          lqtDdpStageV A B Q R xg N x₀ ubar (j + 1) =
            lqtStageP A B Q R N (j + 1) *ᵥ tvControlTrajectory A B x₀ ubar (j + 1) -
              lqtStageQ A B Q R xg N (j + 1) := by
        simpa [hj1] using ih (Nat.le_of_succ_le hr)
      let xbar := tvControlTrajectory A B x₀ ubar j
      let Pnext := lqtStageP A B Q R N (j + 1)
      let qnext := lqtStageQ A B Q R xg N (j + 1)
      let S := lqrControlHessian (B j) (R j) Pnext
      let K := lqtFeedbackGain A B Q R N j
      let kff := lqtFeedforward A B Q R xg N j
      have hSunit : IsUnit S := isUnit_lqtControlHessian_stage A B hQ hR hk_lt
      have hRsymm_j : (R j).IsSymm := hRsymm j hk_lt
      have hPsymm : Pnext.IsSymm := isSymm_lqtStageP A B hQsymm hRsymm (j + 1)
      have hSK : S * K = (B j)ᵀ * Pnext * A j := lqrControlHessian_mul_lqtFeedbackGain hSunit
      have hKS : Kᵀ * S = (A j)ᵀ * Pnext * B j :=
        transpose_lqtFeedbackGain_mul_lqrControlHessian hRsymm_j hPsymm hSunit
      have hSkff : S *ᵥ kff = (B j)ᵀ *ᵥ qnext := lqtControlHessian_mul_lqtFeedforward xg hSunit
      have hQu : lqtDdpQu A B Q R xg N x₀ ubar j = S *ᵥ (ubar j + K *ᵥ xbar - kff) := by
        rw [lqtDdpQu, ih_j1, tvControlTrajectory_succ]
        change R j *ᵥ ubar j + (B j)ᵀ *ᵥ (Pnext *ᵥ (A j *ᵥ xbar + B j *ᵥ ubar j) - qnext) =
          S *ᵥ (ubar j + K *ᵥ xbar - kff)
        have hrhs1 : S *ᵥ (K *ᵥ xbar) = ((B j)ᵀ * Pnext * A j) *ᵥ xbar := by
          rw [mulVec_mulVec, hSK]
        have hlhs1 : (B j)ᵀ *ᵥ (Pnext *ᵥ (A j *ᵥ xbar + B j *ᵥ ubar j) - qnext) =
            ((B j)ᵀ * Pnext * A j) *ᵥ xbar + ((B j)ᵀ * Pnext * B j) *ᵥ ubar j -
              (B j)ᵀ *ᵥ qnext := by
          rw [mulVec_sub, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
            mulVec_mulVec]
        rw [hlhs1, mulVec_sub, mulVec_add, hrhs1, hSkff,
          show S = R j + (B j)ᵀ * Pnext * B j from lqrControlHessian_def _ _ _, add_mulVec]
        abel
      have hKQu : Kᵀ *ᵥ lqtDdpQu A B Q R xg N x₀ ubar j =
          (Kᵀ * S * K) *ᵥ xbar + ((A j)ᵀ * Pnext * B j) *ᵥ ubar j -
            ((B j * K)ᵀ *ᵥ qnext) := by
        have h1 : Kᵀ *ᵥ (S *ᵥ ubar j) = ((A j)ᵀ * Pnext * B j) *ᵥ ubar j := by
          rw [mulVec_mulVec, hKS]
        have h2 : Kᵀ *ᵥ (S *ᵥ (K *ᵥ xbar)) = (Kᵀ * S * K) *ᵥ xbar := by
          rw [mulVec_mulVec, mulVec_mulVec]
        have h3 : Kᵀ *ᵥ (S *ᵥ kff) = (B j * K)ᵀ *ᵥ qnext := by
          rw [hSkff, mulVec_mulVec, ← Matrix.transpose_mul]
        rw [hQu, mulVec_sub, mulVec_add, mulVec_sub, mulVec_add, h1, h2, h3]
        abel
      have hQx : lqtDdpQx A B Q R xg N x₀ ubar j =
          Q j *ᵥ xbar - Q j *ᵥ xg j + ((A j)ᵀ * Pnext * A j) *ᵥ xbar +
            ((A j)ᵀ * Pnext * B j) *ᵥ ubar j - (A j)ᵀ *ᵥ qnext := by
        rw [lqtDdpQx, ih_j1, tvControlTrajectory_succ]
        change Q j *ᵥ (xbar - xg j) +
            (A j)ᵀ *ᵥ (Pnext *ᵥ (A j *ᵥ xbar + B j *ᵥ ubar j) - qnext) = _
        simp only [mulVec_sub, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc]
        abel
      have hPj : lqtStageP A B Q R N j = Q j + (A j)ᵀ * Pnext * A j - Kᵀ * S * K := by
        rw [lqtStageP_of_lt A B Q R hk_lt, riccatiStep_def, sub_eq_add_neg]
        change Q j + (A j)ᵀ * Pnext * A j -
            (A j)ᵀ * Pnext * B j * S⁻¹ * ((B j)ᵀ * Pnext * A j) = _
        rw [← hSK, Matrix.mul_assoc ((A j)ᵀ * Pnext * B j) S⁻¹ (S * K),
          ← Matrix.mul_assoc S⁻¹ S K,
          Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hSunit), Matrix.one_mul, ← hKS,
          Matrix.mul_assoc]
      have hqj : lqtStageQ A B Q R xg N j =
          (A j)ᵀ *ᵥ qnext - (B j * K)ᵀ *ᵥ qnext + Q j *ᵥ xg j := by
        rw [lqtStageQ_of_lt A B Q R xg hk_lt, transpose_sub, sub_mulVec]
      rw [lqtDdpStageV_of_lt A B Q R xg x₀ ubar hk_lt,
        lqtDdpGain_eq_lqtFeedbackGain A B hQsymm hRsymm j, hQx, hKQu,
        hPj, hqj, sub_mulVec, add_mulVec]
      dsimp only [xbar, j]
      abel
  simpa [show N - (N - k) = k by omega] using hrec (N - k) (Nat.sub_le N k)

/-- **Exact DDP feedforward formula**: for $k < N$,
$k_k^{\mathrm{DDP}} = -(\bar{u}(k) + K_k \bar{x}_k - k_k^{\mathrm{ff}})$. -/
theorem lqtDdpFeedforward_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    lqtDdpFeedforward A B Q R xg N x₀ ubar k =
      -(ubar k + lqtFeedbackGain A B Q R N k *ᵥ tvControlTrajectory A B x₀ ubar k -
          lqtFeedforward A B Q R xg N k) := by
  have hQsymm : ∀ j ≤ N, (Q j).IsSymm := fun j hj ↦ (hQ j hj).isHermitian.isSymm
  have hRsymm : ∀ j < N, (R j).IsSymm := fun j hj ↦ (hR j hj).isHermitian.isSymm
  let Pnext := lqtStageP A B Q R N (k + 1)
  let qnext := lqtStageQ A B Q R xg N (k + 1)
  let S := lqrControlHessian (B k) (R k) Pnext
  let K := lqtFeedbackGain A B Q R N k
  let kff := lqtFeedforward A B Q R xg N k
  let xbar := tvControlTrajectory A B x₀ ubar k
  have hSunit : IsUnit S := isUnit_lqtControlHessian_stage A B hQ hR hk
  have hSK : S * K = (B k)ᵀ * Pnext * A k := lqrControlHessian_mul_lqtFeedbackGain hSunit
  have hSkff : S *ᵥ kff = (B k)ᵀ *ᵥ qnext := lqtControlHessian_mul_lqtFeedforward xg hSunit
  have hQu : lqtDdpQu A B Q R xg N x₀ ubar k = S *ᵥ (ubar k + K *ᵥ xbar - kff) := by
    rw [lqtDdpQu, lqtDdpStageV_eq A B xg hQ hR x₀ ubar hk, tvControlTrajectory_succ]
    change R k *ᵥ ubar k + (B k)ᵀ *ᵥ (Pnext *ᵥ (A k *ᵥ xbar + B k *ᵥ ubar k) - qnext) =
      S *ᵥ (ubar k + K *ᵥ xbar - kff)
    have hrhs1 : S *ᵥ (K *ᵥ xbar) = ((B k)ᵀ * Pnext * A k) *ᵥ xbar := by
      rw [mulVec_mulVec, hSK]
    have hlhs1 : (B k)ᵀ *ᵥ (Pnext *ᵥ (A k *ᵥ xbar + B k *ᵥ ubar k) - qnext) =
        ((B k)ᵀ * Pnext * A k) *ᵥ xbar + ((B k)ᵀ * Pnext * B k) *ᵥ ubar k -
          (B k)ᵀ *ᵥ qnext := by
      rw [mulVec_sub, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        mulVec_mulVec]
    rw [hlhs1, mulVec_sub, mulVec_add, hrhs1, hSkff,
      show S = R k + (B k)ᵀ * Pnext * B k from lqrControlHessian_def _ _ _, add_mulVec]
    abel
  rw [lqtDdpFeedforward, lqtDdpQuu_eq_lqrControlHessian A B hQsymm hRsymm k, hQu]
  change -(S⁻¹ *ᵥ (S *ᵥ (ubar k + K *ᵥ xbar - kff))) = -(ubar k + K *ᵥ xbar - kff)
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hSunit), one_mulVec]

/-- **One-iteration DDP trajectory optimality**: $x_k^{\mathrm{DDP}} = x_k^\star$ for all
$k \in \mathbb{N}$. -/
theorem lqtDdpTrajectory_eq_lqtOptimalTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) :
    lqtDdpTrajectory A B Q R xg N x₀ ubar k = lqtOptimalTrajectory A B Q R xg N x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lqtDdpTrajectory_succ, lqtOptimalTrajectory_succ, ih]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte,
        lqtDdpGain_eq_lqtFeedbackGain A B (fun j hj ↦ (hQ j hj).isHermitian.isSymm)
          (fun j hj ↦ (hR j hj).isHermitian.isSymm) k,
        lqtDdpFeedforward_eq A B xg hQ hR x₀ ubar hk]
      congr 2
      rw [mulVec_sub]
      abel
    · simp [hk]

/-- **One-iteration DDP control optimality**: $u^{\mathrm{DDP}}(k) = u^\star(k)$ for all
$k \in \mathbb{N}$. -/
theorem lqtDdpControl_eq_lqtOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) (k : ℕ) :
    lqtDdpControl A B Q R xg N x₀ ubar k = lqtOptimalControl A B Q R xg N x₀ k := by
  by_cases hk : k < N
  · rw [lqtDdpControl_of_lt A B Q R xg N x₀ ubar hk,
      lqtOptimalControl_of_lt A B Q R xg N x₀ hk,
      lqtDdpGain_eq_lqtFeedbackGain A B (fun j hj ↦ (hQ j hj).isHermitian.isSymm)
        (fun j hj ↦ (hR j hj).isHermitian.isSymm) k,
      lqtDdpFeedforward_eq A B xg hQ hR x₀ ubar hk,
      lqtDdpTrajectory_eq_lqtOptimalTrajectory A B xg hQ hR x₀ ubar k, mulVec_sub]
    abel
  · rw [lqtDdpControl_of_le A B Q R xg N x₀ ubar (not_lt.mp hk),
      lqtOptimalControl_of_le A B Q R xg N x₀ (not_lt.mp hk)]

/-- **Exact one-iteration global optimality of DDP**: one full-step DDP iteration from any nominal
control $\bar{u}$ attains the global minimum LQT cost $J_N^{\mathrm{LQT}}(x_0, u^\star)$. -/
theorem lqtFiniteCost_lqtDdpControl_eq_optimal (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ (lqtDdpControl A B Q R xg N x₀ ubar) =
      lqtFiniteCost A B Q R xg N x₀ (lqtOptimalControl A B Q R xg N x₀) := by
  have heq : lqtDdpControl A B Q R xg N x₀ ubar = lqtOptimalControl A B Q R xg N x₀ :=
    funext (lqtDdpControl_eq_lqtOptimalControl A B xg hQ hR x₀ ubar)
  rw [heq]

/-- **Exact DDP cost-reduction identity**:
$J_N^{\mathrm{LQT}}(x_0, \bar{u}) - J_N^{\mathrm{LQT}}(x_0, u^{\mathrm{DDP}}) = E_0 \ge 0$. -/
theorem lqtFiniteCost_sub_lqtDdpControl_eq_expectedReduction (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ)
    {N : ℕ} (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R xg N x₀ ubar -
        lqtFiniteCost A B Q R xg N x₀ (lqtDdpControl A B Q R xg N x₀ ubar) =
      lqtDdpStageE A B Q R xg N x₀ ubar 0 ∧
      0 ≤ lqtDdpStageE A B Q R xg N x₀ ubar 0 := by
  have hQsymm : ∀ j ≤ N, (Q j).IsSymm := fun j hj ↦ (hQ j hj).isHermitian.isSymm
  have hRsymm : ∀ j < N, (R j).IsSymm := fun j hj ↦ (hR j hj).isHermitian.isSymm
  have hdiff :
      lqtFiniteCost A B Q R xg N x₀ ubar -
          lqtFiniteCost A B Q R xg N x₀ (lqtDdpControl A B Q R xg N x₀ ubar) =
        lqtDdpStageE A B Q R xg N x₀ ubar 0 := by
    rw [lqtFiniteCost_lqtDdpControl_eq_optimal A B xg hQ hR x₀ ubar,
      lqtFiniteCost_lqtOptimalControl A B xg hQ hR x₀,
      lqtFiniteCost_eq_completion_of_squares A B xg hQ hR x₀ ubar,
      lqtDdpStageE_zero_eq_sum, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [lqtDdpFeedforward_eq A B xg hQ hR x₀ ubar hk_lt,
      lqtDdpQuu_eq_lqrControlHessian A B hQsymm hRsymm k,
      mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  refine ⟨hdiff, ?_⟩
  rw [lqtDdpStageE_zero_eq_sum]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  rw [lqtDdpQuu_eq_lqrControlHessian A B hQsymm hRsymm k]
  exact posSemidef_quad_nonneg (posDef_lqtControlHessian_stage A B hQ hR hk_lt).posSemidef _

/-- **Strict cost reduction of DDP**: whenever $\bar{u}(k) \ne u^\star(k)$ at some $k < N$, one
full-step DDP iteration strictly decreases the LQT cost:
$J_N^{\mathrm{LQT}}(x_0, u^{\mathrm{DDP}}) < J_N^{\mathrm{LQT}}(x_0, \bar{u})$. -/
theorem lqtFiniteCost_lqtDdpControl_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (xg : ℕ → n → ℝ) {N : ℕ}
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (x₀ : n → ℝ) (ubar : ℕ → m → ℝ)
    (hne : ∃ k < N, ubar k ≠ lqtOptimalControl A B Q R xg N x₀ k) :
    lqtFiniteCost A B Q R xg N x₀ (lqtDdpControl A B Q R xg N x₀ ubar) <
      lqtFiniteCost A B Q R xg N x₀ ubar := by
  have hle :
      lqtFiniteCost A B Q R xg N x₀ (lqtDdpControl A B Q R xg N x₀ ubar) ≤
        lqtFiniteCost A B Q R xg N x₀ ubar := by
    rw [lqtFiniteCost_lqtDdpControl_eq_optimal A B xg hQ hR x₀ ubar]
    exact lqtFiniteCost_lqtOptimalControl_le A B xg hQ hR x₀ ubar
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [lqtFiniteCost_lqtDdpControl_eq_optimal A B xg hQ hR x₀ ubar] at heq
  have hopt := (lqtFiniteCost_eq_optimal_iff A B xg hQ hR x₀ ubar).mp heq.symm
  obtain ⟨k, hk, hne_k⟩ := hne
  exact hne_k (hopt k hk)

end DdpIteration

/-! ### Two-dimensional tracking, exact DDP, and positivity-sharpness witnesses -/

section FinTwoWitnesses

/-- **2D time-varying tracking and exact one-iteration DDP witness**: on horizon $N = 2$ with
$A_0 = \mathrm{diag}(1, 2)$, $A_1 = B_0 = B_1 = Q_j = R_j = I_2$, $x_0 = (1, 0)^\top$, and
$x^g = ((0, 0)^\top, (2, 0)^\top, (2, 2)^\top)$, verifies all backward LQT parameters, the unique
optimal trajectory and cost $J_2^{\mathrm{LQT}}(x_0, u^\star) = \frac{16}{5}$, and exact
one-iteration DDP recovery from $\bar{u} \equiv 0$ ($J_2^{\mathrm{LQT}}(x_0, 0) = 7$,
$E_0 = \frac{19}{5}$). -/
theorem lqtFinTwoTrackingWitness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      if k = 0 then Matrix.diagonal ![1, 2] else 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let xg : ℕ → Fin 2 → ℝ := fun k ↦
      if k = 0 then ![0, 0] else if k = 1 then ![2, 0] else ![2, 2]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    lqtStageP A B Q R 2 0 = Matrix.diagonal ![8 / 5, 17 / 5] ∧
    lqtStageQ A B Q R xg 2 0 = ![6 / 5, 4 / 5] ∧
    lqtStageConst A B Q R xg 2 0 = 4 ∧
    lqtOptimalControl A B Q R xg 2 x₀ 0 = ![3 / 5, 2 / 5] ∧
    lqtOptimalControl A B Q R xg 2 x₀ 1 = ![1 / 5, 4 / 5] ∧
    lqtFiniteCost A B Q R xg 2 x₀ (lqtOptimalControl A B Q R xg 2 x₀) = 16 / 5 ∧
    lqtFiniteCost A B Q R xg 2 x₀ 0 = 7 ∧
    lqtDdpControl A B Q R xg 2 x₀ 0 = lqtOptimalControl A B Q R xg 2 x₀ ∧
    lqtDdpStageE A B Q R xg 2 x₀ 0 0 = 19 / 5 := by
  intro A B Q R xg x₀
  have hQ : ∀ j ≤ 2, (Q j).PosSemidef := fun _ _ ↦ PosSemidef.one
  have hR : ∀ j < 2, (R j).PosDef := fun _ _ ↦ PosDef.one
  have hP1 : lqtStageP A B Q R 2 1 = Matrix.diagonal ![3 / 2, 3 / 2] := by
    rw [lqtStageP_of_lt A B Q R (by omega : 1 < 2), lqtStageP_self, riccatiStep_def,
      lqrControlHessian_def]
    have hS1_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1ᵀ * 1 * 1)⁻¹ =
        Matrix.diagonal ![1 / 2, 1 / 2] := by
      apply Matrix.inv_eq_right_inv
      ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
    simp only [A, B, Q, R, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [hS1_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hS0_inv :
      (lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 2 1))⁻¹ =
        Matrix.diagonal ![2 / 5, 2 / 5] := by
    apply Matrix.inv_eq_right_inv
    rw [lqrControlHessian_def, hP1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, R] <;> norm_num
  have hK0 : lqtFeedbackGain A B Q R 2 0 = Matrix.diagonal ![3 / 5, 6 / 5] := by
    rw [lqtFeedbackGain_def, lqrGain_def, hS0_inv, hP1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num
  have hK1 : lqtFeedbackGain A B Q R 2 1 = Matrix.diagonal ![1 / 2, 1 / 2] := by
    have hS1_inv : (lqrControlHessian (B 1) (R 1) (lqtStageP A B Q R 2 2))⁻¹ =
        Matrix.diagonal ![1 / 2, 1 / 2] := by
      apply Matrix.inv_eq_right_inv
      rw [lqrControlHessian_def, lqtStageP_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Q, R] <;> norm_num
    rw [lqtFeedbackGain_def, lqrGain_def, hS1_inv, lqtStageP_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Q]
  have hP0 : lqtStageP A B Q R 2 0 = Matrix.diagonal ![8 / 5, 17 / 5] := by
    rw [lqtStageP_of_lt A B Q R (by omega : 0 < 2), riccatiStep_def, hS0_inv, hP1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Q] <;> norm_num
  have hq1 : lqtStageQ A B Q R xg 2 1 = ![3, 1] := by
    rw [lqtStageQ_of_lt A B Q R xg (by omega : 1 < 2), lqtStageQ_self, hK1]
    ext i; fin_cases i <;> simp [A, B, Q, xg, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hq0 : lqtStageQ A B Q R xg 2 0 = ![6 / 5, 4 / 5] := by
    rw [lqtStageQ_of_lt A B Q R xg (by omega : 0 < 2), hK0, hq1]
    ext i; fin_cases i <;> simp [A, B, Q, xg, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hkff1 : lqtFeedforward A B Q R xg 2 1 = ![1, 1] := by
    have hS1_inv : (lqrControlHessian (B 1) (R 1) (lqtStageP A B Q R 2 2))⁻¹ =
        Matrix.diagonal ![1 / 2, 1 / 2] := by
      apply Matrix.inv_eq_right_inv
      rw [lqrControlHessian_def, lqtStageP_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Q, R] <;> norm_num
    rw [lqtFeedforward_def, hS1_inv, lqtStageQ_self]
    ext i; fin_cases i <;> simp [B, Q, xg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hkff0 : lqtFeedforward A B Q R xg 2 0 = ![6 / 5, 2 / 5] := by
    rw [lqtFeedforward_def, hS0_inv, hq1]
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hc1 : lqtStageConst A B Q R xg 2 1 = 8 := by
    rw [lqtStageConst_of_lt A B Q R xg (by omega : 1 < 2), lqtStageConst_self, hkff1,
      lqrControlHessian_def, lqtStageP_self]
    simp [B, Q, R, xg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hc0 : lqtStageConst A B Q R xg 2 0 = 4 := by
    rw [lqtStageConst_of_lt A B Q R xg (by omega : 0 < 2), hc1, hkff0, lqrControlHessian_def, hP1]
    simp [B, Q, R, xg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hu0 : lqtOptimalControl A B Q R xg 2 x₀ 0 = ![3 / 5, 2 / 5] := by
    rw [lqtOptimalControl_of_lt A B Q R xg 2 x₀ (by omega : 0 < 2), lqtOptimalTrajectory_zero,
      hK0, hkff0]
    ext i; fin_cases i <;> simp [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hx1 : lqtOptimalTrajectory A B Q R xg 2 x₀ 1 = ![8 / 5, 2 / 5] := by
    rw [lqtOptimalTrajectory_succ, ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
      ← lqtOptimalControl_of_lt A B Q R xg 2 x₀ (by omega : 0 < 2), hu0,
      lqtOptimalTrajectory_zero]
    ext i; fin_cases i <;> simp [A, B, x₀, Matrix.mulVec_diagonal]; norm_num
  have hu1 : lqtOptimalControl A B Q R xg 2 x₀ 1 = ![1 / 5, 4 / 5] := by
    rw [lqtOptimalControl_of_lt A B Q R xg 2 x₀ (by omega : 1 < 2), hx1, hK1, hkff1]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hopt_cost : lqtFiniteCost A B Q R xg 2 x₀ (lqtOptimalControl A B Q R xg 2 x₀) = 16 / 5 := by
    rw [lqtFiniteCost_lqtOptimalControl A B xg hQ hR x₀, hP0, hq0, hc0]
    simp [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hnom_cost : lqtFiniteCost A B Q R xg 2 x₀ 0 = 7 := by
    rw [lqtFiniteCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hxbar1 : tvControlTrajectory A B x₀ 0 1 = ![1, 0] := by
      rw [tvControlTrajectory_succ, tvControlTrajectory_zero]
      ext i; fin_cases i <;> simp [A, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hxbar2 : tvControlTrajectory A B x₀ 0 2 = ![1, 0] := by
      rw [tvControlTrajectory_succ, hxbar1]
      ext i; fin_cases i <;> simp [A]
    rw [tvControlTrajectory_zero, hxbar1, hxbar2]
    simp [Q, R, xg, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hddp_eq : lqtDdpControl A B Q R xg 2 x₀ 0 = lqtOptimalControl A B Q R xg 2 x₀ :=
    funext (lqtDdpControl_eq_lqtOptimalControl A B xg hQ hR x₀ 0)
  have hE0 : lqtDdpStageE A B Q R xg 2 x₀ 0 0 = 19 / 5 := by
    have hred := (lqtFiniteCost_sub_lqtDdpControl_eq_expectedReduction A B xg hQ hR x₀ 0).1
    rw [← hred, hnom_cost, hddp_eq, hopt_cost]
    norm_num
  exact ⟨hP0, hq0, hc0, hu0, hu1, hopt_cost, hnom_cost, hddp_eq, hE0⟩

/-- **Control-penalty sharpness (degenerate zero penalty)**: on horizon $N = 1$ with
$A_0 = Q_0 = Q_1 = I_2$, $x^g \equiv 0$, $R_0 = 0 \succeq 0$, and $B_0 = 0$, the Hessian $S_0 = 0$
is singular and every control $u$ attains $J_1^{\mathrm{LQT}}(x_0, u) = 2 (x_0 \cdot x_0)$,
violating optimal control uniqueness. -/
theorem lqtFinTwoSharpness_zeroPenalty (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 1 1) = 0 ∧
      ¬ IsUnit (lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 1 1)) ∧
      lqtFiniteCost A B Q R 0 1 x₀ u = 2 * (x₀ ⬝ᵥ x₀) := by
  intro A B Q R
  have hS : lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 1 1) = 0 := by
    simp [lqrControlHessian_def, B, R]
  refine ⟨hS, ?_, ?_⟩
  · rw [hS]
    exact not_isUnit_zero
  · rw [lqtFiniteCost_def, Finset.sum_range_one, tvControlTrajectory_zero, tvControlTrajectory_succ,
      tvControlTrajectory_zero]
    simp only [A, B, Q, R, Pi.zero_apply, sub_zero, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, dotProduct_zero]
    ring

/-- **Control-penalty sharpness (indefinite $R_0 = -2 I_2$)**: on horizon $N = 1$ with
$A_0 = B_0 = Q_0 = Q_1 = I_2$, $x^g \equiv 0$, $R_0 = -2 I_2$, and $x_0 = 0$, we have $S_0 = -I_2$
and along $u^{(t)}(0) = (t, 0)^\top$ the cost satisfies $J_1^{\mathrm{LQT}}(0, u^{(t)}) = -t^2$,
unbounded below as $t \to \infty$. -/
theorem lqtFinTwoSharpness_negDef (t : ℝ) :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-2 : ℝ) • 1
    let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![t, 0]
    lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 1 1) = -1 ∧
      lqtFiniteCost A B Q R 0 1 0 u = -(t ^ 2) := by
  intro A B Q R u
  have hS : lqrControlHessian (B 0) (R 0) (lqtStageP A B Q R 1 1) = -1 := by
    rw [lqrControlHessian_def, lqtStageP_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Q, R] <;> norm_num
  refine ⟨hS, ?_⟩
  rw [lqtFiniteCost_def, Finset.sum_range_one, tvControlTrajectory_zero, tvControlTrajectory_succ,
    tvControlTrajectory_zero]
  simp only [A, B, Q, R, u, Pi.zero_apply, sub_zero, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, zero_add, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end FinTwoWitnesses

end PaperLib.Matrix
