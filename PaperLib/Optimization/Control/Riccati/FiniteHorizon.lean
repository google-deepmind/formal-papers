module

public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Horizon LQR Dynamic Programming

Dynamic programming completion of squares, optimal closed-loop trajectory and feedback control,
global optimality, and uniqueness of the finite-horizon discrete-time linear-quadratic regulator
(LQR) on canonical `Matrix` carriers over $\mathbb{R}$, handling empty index types without extra
hypotheses.

## Main declarations

- `Matrix.lqrFiniteCost_eq_completion_of_squares`.
- `Matrix.lqrOptimalTrajectory`, `Matrix.lqrOptimalTrajectory_def`,
  `Matrix.lqrOptimalTrajectory_zero`, `Matrix.lqrOptimalTrajectory_succ`.
- `Matrix.lqrOptimalControl`, `Matrix.lqrOptimalControl_def`,
  `Matrix.lqrOptimalControl_of_lt`, `Matrix.lqrOptimalControl_of_le`.
- `Matrix.controlTrajectory_lqrOptimalControl`, `Matrix.lqrFiniteCost_lqrOptimalControl`,
  `Matrix.lqrFiniteCost_lqrOptimalControl_le`, `Matrix.lqrFiniteCost_eq_optimal_iff`.

## References

* Behrooz Amini, Robert R. Bitmead, *LQG Control Performance with Low Bitrate Periodic Coding*,
  arXiv:2004.03648 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section PrivateHelpers
private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)
end PrivateHelpers

/-! ### Finite-horizon LQR dynamic programming -/

section FiniteHorizonDynamicProgramming
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Finite-horizon LQR completion-of-squares identity**: for any horizon $N$, initial state $x_0$,
and control sequence $u$, $J_N(x_0, u; P_f)$ equals $x_0 \cdot (P^{(N)} x_0)$ plus the sum of
quadratic control-deviation penalties over $0 \le k < N$. -/
theorem lqrFiniteCost_eq_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf N x₀ u =
      x₀ ⬝ᵥ (riccatiIter A B Q R Pf N *ᵥ x₀) +
        ∑ k ∈ Finset.range N,
          (u k + lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
              controlTrajectory A B x₀ u k) ⬝ᵥ
            (lqrControlHessian B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
              (u k + lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
                controlTrajectory A B x₀ u k)) := by
  let x := controlTrajectory A B x₀ u
  let P := riccatiIter A B Q R Pf
  have hstep : ∀ k < N,
      (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k)) =
        (x k ⬝ᵥ (P (N - k) *ᵥ x k) - x (k + 1) ⬝ᵥ (P (N - 1 - k) *ᵥ x (k + 1))) +
          (u k + lqrGain A B R (P (N - 1 - k)) *ᵥ x k) ⬝ᵥ
            (lqrControlHessian B R (P (N - 1 - k)) *ᵥ
              (u k + lqrGain A B R (P (N - 1 - k)) *ᵥ x k)) := fun k hk ↦ by
    have hexp : N - k = (N - 1 - k) + 1 := by omega
    have hcomp := lqr_step_completion_of_squares A B Q hR
      (posSemidef_riccatiIter A B hQ hR hPf (N - 1 - k)) (x k) (u k)
    have hxsucc : x (k + 1) = A *ᵥ x k + B *ᵥ u k := controlTrajectory_succ A B x₀ u k
    have hPsucc : P (N - k) = riccatiStep A B Q R (P (N - 1 - k)) := by
      dsimp only [P]; rw [hexp, riccatiIter_succ]
    rw [hxsucc, hPsucc]; linarith
  have htele : ∀ M ≤ N,
      (∑ k ∈ Finset.range M,
          (x k ⬝ᵥ (P (N - k) *ᵥ x k) - x (k + 1) ⬝ᵥ (P (N - 1 - k) *ᵥ x (k + 1)))) =
        x 0 ⬝ᵥ (P N *ᵥ x 0) - x M ⬝ᵥ (P (N - M) *ᵥ x M) := by
    intro M hMN; induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hMN)]
      have hidx : N - 1 - M = N - (M + 1) := by omega
      rw [hidx]; ring
  have hsum_eq :
      (∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))) =
        (∑ k ∈ Finset.range N,
            (x k ⬝ᵥ (P (N - k) *ᵥ x k) - x (k + 1) ⬝ᵥ (P (N - 1 - k) *ᵥ x (k + 1)))) +
          ∑ k ∈ Finset.range N,
            (u k + lqrGain A B R (P (N - 1 - k)) *ᵥ x k) ⬝ᵥ
              (lqrControlHessian B R (P (N - 1 - k)) *ᵥ
                (u k + lqrGain A B R (P (N - 1 - k)) *ᵥ x k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  rw [lqrFiniteCost_def]
  change (∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))) +
      x N ⬝ᵥ (Pf *ᵥ x N) = _
  rw [hsum_eq, htele N le_rfl]
  have hx0 : x 0 = x₀ := controlTrajectory_zero A B x₀ u
  have hPN0 : P (N - N) = Pf := by simp [P]
  rw [hx0, hPN0]; ring

/-- Optimal finite-horizon closed-loop state trajectory $x^\star_k$ for horizon $N$, evolving under
feedback $-K^\star(A, B, R, P^{(N - 1 - k)})$ for $k < N$ and free dynamics $A$ for $k \ge N$. -/
noncomputable def lqrOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := lqrOptimalTrajectory A B Q R Pf N x₀ k
      if k < N then
        A *ᵥ xk + B *ᵥ (-(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ xk))
      else A *ᵥ xk

/-- Structural recursion characterization of `Matrix.lqrOptimalTrajectory`. -/
theorem lqrOptimalTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) :
    lqrOptimalTrajectory A B Q R Pf N x₀ =
      Nat.rec x₀ (fun k xk ↦
        if k < N then
          A *ᵥ xk + B *ᵥ (-(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ xk))
        else A *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change (if k < N then
        A *ᵥ lqrOptimalTrajectory A B Q R Pf N x₀ k +
          B *ᵥ (-(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
            lqrOptimalTrajectory A B Q R Pf N x₀ k))
      else A *ᵥ lqrOptimalTrajectory A B Q R Pf N x₀ k) = _
    rw [ih]

/-- At time step $0$, `Matrix.lqrOptimalTrajectory` equals the initial state $x_0$. -/
@[simp, grind =]
lemma lqrOptimalTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) :
    lqrOptimalTrajectory A B Q R Pf N x₀ 0 = x₀ := rfl

/-- One-step recursion for `Matrix.lqrOptimalTrajectory` at step $k + 1$. -/
@[simp, grind =]
lemma lqrOptimalTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrOptimalTrajectory A B Q R Pf N x₀ (k + 1) =
      if k < N then
        A *ᵥ lqrOptimalTrajectory A B Q R Pf N x₀ k +
          B *ᵥ (-(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
            lqrOptimalTrajectory A B Q R Pf N x₀ k))
      else A *ᵥ lqrOptimalTrajectory A B Q R Pf N x₀ k := rfl

/-- Optimal finite-horizon closed-loop control sequence $u^\star(k) = -K_k x^\star_k$ for $k < N$
and $0$ for $k \ge N$. -/
noncomputable def lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) : m → ℝ :=
  if k < N then
    -(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
      lqrOptimalTrajectory A B Q R Pf N x₀ k)
  else 0

/-- Definitional piecewise formula for `Matrix.lqrOptimalControl`. -/
theorem lqrOptimalControl_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrOptimalControl A B Q R Pf N x₀ k =
      if k < N then
        -(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
          lqrOptimalTrajectory A B Q R Pf N x₀ k)
      else 0 := rfl

/-- For $k < N$, `Matrix.lqrOptimalControl` applies the backward-Riccati optimal feedback gain to
`Matrix.lqrOptimalTrajectory` at step $k$. -/
@[simp, grind =]
lemma lqrOptimalControl_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) {k : ℕ}
    (hk : k < N) : lqrOptimalControl A B Q R Pf N x₀ k =
      -(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
        lqrOptimalTrajectory A B Q R Pf N x₀ k) := by simp [lqrOptimalControl, hk]

/-- For $k \ge N$, `Matrix.lqrOptimalControl` vanishes. -/
@[simp, grind =]
lemma lqrOptimalControl_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) {k : ℕ}
    (hk : N ≤ k) : lqrOptimalControl A B Q R Pf N x₀ k = 0 := by
  simp [lqrOptimalControl, not_lt_of_ge hk]

/-- For every step $k \in \mathbb{N}$ (and in particular $k \le N$), the state trajectory generated
by `lqrOptimalControl` equals `lqrOptimalTrajectory`. -/
theorem controlTrajectory_lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    controlTrajectory A B x₀ (lqrOptimalControl A B Q R Pf N x₀) k =
      lqrOptimalTrajectory A B Q R Pf N x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [controlTrajectory_succ, ih, lqrOptimalTrajectory_succ]
    by_cases hk : k < N <;> simp [hk, not_lt.mp]

/-- The $N$-step LQR cost of `lqrOptimalControl` equals $x_0 \cdot (P^{(N)} x_0)$. -/
theorem lqrFiniteCost_lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) (x₀ : n → ℝ) :
    lqrFiniteCost A B Q R Pf N x₀ (lqrOptimalControl A B Q R Pf N x₀) =
      x₀ ⬝ᵥ (riccatiIter A B Q R Pf N *ᵥ x₀) := by
  rw [lqrFiniteCost_eq_completion_of_squares A B hQ hR hPf N x₀
    (lqrOptimalControl A B Q R Pf N x₀), Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
  rw [lqrOptimalControl_of_lt A B Q R Pf N x₀ (Finset.mem_range.mp hk),
    controlTrajectory_lqrOptimalControl, neg_add_cancel, zero_dotProduct]

/-- **Global optimality of finite-horizon LQR feedback**: for every control sequence $u$,
$J_N(x_0, u^\star; P_f) \le J_N(x_0, u; P_f)$. -/
theorem lqrFiniteCost_lqrOptimalControl_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf N x₀ (lqrOptimalControl A B Q R Pf N x₀) ≤
      lqrFiniteCost A B Q R Pf N x₀ u := by
  rw [lqrFiniteCost_lqrOptimalControl A B hQ hR hPf N x₀,
    lqrFiniteCost_eq_completion_of_squares A B hQ hR hPf N x₀ u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ posSemidef_quad_nonneg
    (posDef_lqrControlHessian B hR
      (posSemidef_riccatiIter A B hQ hR hPf (N - 1 - k))).posSemidef _)

/-- **Uniqueness of the finite-horizon LQR optimal control**: $J_N(x_0, u; P_f) =
J_N(x_0, u^\star; P_f)$ if and only if $u(k) = u^\star(k)$ for all $0 \le k < N$. -/
theorem lqrFiniteCost_eq_optimal_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf N x₀ u =
        lqrFiniteCost A B Q R Pf N x₀ (lqrOptimalControl A B Q R Pf N x₀) ↔
      ∀ k < N, u k = lqrOptimalControl A B Q R Pf N x₀ k := by
  rw [lqrFiniteCost_lqrOptimalControl A B hQ hR hPf N x₀,
    lqrFiniteCost_eq_completion_of_squares A B hQ hR hPf N x₀ u, add_eq_left]
  let v : ℕ → m → ℝ := fun k ↦
    u k + lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ controlTrajectory A B x₀ u k
  let S : ℕ → Matrix m m ℝ := fun k ↦ lqrControlHessian B R (riccatiIter A B Q R Pf (N - 1 - k))
  have hS_pos : ∀ k : ℕ, (S k).PosDef := fun k ↦
    posDef_lqrControlHessian B hR (posSemidef_riccatiIter A B hQ hR hPf (N - 1 - k))
  have hnn : ∀ k ∈ Finset.range N, 0 ≤ v k ⬝ᵥ (S k *ᵥ v k) := fun k _ ↦
    posSemidef_quad_nonneg (hS_pos k).posSemidef (v k)
  change (∑ k ∈ Finset.range N, v k ⬝ᵥ (S k *ᵥ v k)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have hv0 : ∀ k < N, v k = 0 := fun k hk ↦
      (posDef_quad_eq_zero_iff (hS_pos k) (v k)).mp (h k (Finset.mem_range.mpr hk))
    have htraj : ∀ k ≤ N,
        controlTrajectory A B x₀ u k = lqrOptimalTrajectory A B Q R Pf N x₀ k := by
      intro k hkN; induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hkN
        have ihk := ih (Nat.le_of_lt hk_lt)
        have hvk : u k = -(lqrGain A B R (riccatiIter A B Q R Pf (N - 1 - k)) *ᵥ
            lqrOptimalTrajectory A B Q R Pf N x₀ k) := by
          have := add_eq_zero_iff_eq_neg.mp (hv0 k hk_lt); rwa [ihk] at this
        rw [controlTrajectory_succ, ihk, hvk, lqrOptimalTrajectory_succ]; simp [hk_lt]
    intro k hk
    have hvk := add_eq_zero_iff_eq_neg.mp (hv0 k hk)
    rw [htraj k (Nat.le_of_lt hk)] at hvk
    rwa [lqrOptimalControl_of_lt A B Q R Pf N x₀ hk]
  · have hk' : k < N := Finset.mem_range.mp hk
    have htraj : controlTrajectory A B x₀ u k =
        controlTrajectory A B x₀ (lqrOptimalControl A B Q R Pf N x₀) k :=
      controlTrajectory_congr fun j hj ↦ h j (lt_trans hj hk')
    rw [posDef_quad_eq_zero_iff (hS_pos k)]; dsimp only [v]
    rw [h k hk', htraj, controlTrajectory_lqrOptimalControl,
      lqrOptimalControl_of_lt A B Q R Pf N x₀ hk', neg_add_cancel]

end FiniteHorizonDynamicProgramming

end Matrix
