module

public import PaperLib.Probability.Filtering.KalmanBoundedness

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closed-Loop Exponential Stability and State Boundedness of Kalman Filters

This module develops closed-loop transition operators, quadratic Lyapunov contraction under uniform
complete observability (UCO) and uniform complete controllability (UCC), and uniform state-estimate
boundedness for discrete-time linear time-varying Kalman filters (Jazwinski Theorem 7.4).

## Main declarations

- `ProbabilityTheory.kalmanClosedLoopStep`, `ProbabilityTheory.kalmanClosedLoopTransition`:
  one-step closed-loop transition matrix $\Psi_k = (I - K_k H_k) F_k$ and multi-step product
  $\Psi(m, k)$.
- `ProbabilityTheory.one_sub_seqKalmanGain_mul_predictedCov`,
  `ProbabilityTheory.kalmanClosedLoopStep_eq_filteredCov_mul_inv`,
  `ProbabilityTheory.filteredState_succ_eq_closedLoop`,
  `ProbabilityTheory.filteredState_eq_closedLoop_sum`: algebraic identities relating the closed-loop
  transition operator to posterior precision and the affine state recursion.
- `ProbabilityTheory.closedLoop_lyapunov_step_le`,
  `ProbabilityTheory.closedLoop_lyapunov_window_contraction`: one-step Lyapunov dissipation and
  $L$-step quadratic contraction of $V_k(x) = x^\top P_{k|k}^{-1} x$ under UCO, UCC, and uniform
  system bounds.
- `ProbabilityTheory.exists_exp_decay_kalmanClosedLoopTransition`,
  `ProbabilityTheory.exists_norm_filteredState_le_of_uco_ucc`: exponential stability of
  $\Psi(m, k)$ and uniform boundedness of $\hat{x}_{m|m}$ under bounded inputs and measurements.
- `ProbabilityTheory.exists_kalmanStateStability_witness`,
  `ProbabilityTheory.exists_unbounded_filteredState_without_matrix_bounds`: positive non-vacuity and
  sharpness witnesses on `Fin 1`.

## References

* Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario, *Adaptive Metropolis Algorithm
  Using Variational Bayesian Adaptive Kalman Filter*, arXiv:1308.5875 (2013) (source licensed
  under CC BY 3.0).
-/

public section

open Matrix

namespace ProbabilityTheory

section ClosedLoopDefs

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- One-step closed-loop Kalman filter transition matrix $\Psi_k = (I - K_k H_k) F_k$. -/
@[expose] noncomputable def kalmanClosedLoopStep (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  (1 - seqKalmanGain P₀ F G Θ H R k * H k) * F k

/-- Definitional unfolding of `kalmanClosedLoopStep`. -/
lemma kalmanClosedLoopStep_def (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) :
    kalmanClosedLoopStep P₀ F G Θ H R k =
      (1 - seqKalmanGain P₀ F G Θ H R k * H k) * F k := rfl

/-- Entry `(i, j)` of `kalmanClosedLoopStep`. -/
@[simp, grind =] lemma kalmanClosedLoopStep_apply (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) (i j : nx) :
    kalmanClosedLoopStep P₀ F G Θ H R k i j =
      (((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) * F k) i j := rfl

/-- Multi-step forward closed-loop transition matrix $\Psi(m, k) = \Psi_{m-1} \cdots \Psi_k$ for
$k \le m$, equal to `1` when $m \le k$. -/
@[expose] noncomputable def kalmanClosedLoopTransition (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (m k : ℕ) : Matrix nx nx ℝ :=
  Nat.rec (1 : Matrix nx nx ℝ)
    (fun d acc ↦ kalmanClosedLoopStep P₀ F G Θ H R (k + d) * acc) (m - k)

/-- Definitional unfolding of `kalmanClosedLoopTransition`. -/
lemma kalmanClosedLoopTransition_def (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (m k : ℕ) :
    kalmanClosedLoopTransition P₀ F G Θ H R m k =
      Nat.rec (1 : Matrix nx nx ℝ)
        (fun d acc ↦ kalmanClosedLoopStep P₀ F G Θ H R (k + d) * acc) (m - k) := rfl

/-- At equal time indices, `kalmanClosedLoopTransition ... m m = 1`. -/
@[simp] lemma kalmanClosedLoopTransition_self (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (m : ℕ) :
    kalmanClosedLoopTransition P₀ F G Θ H R m m = 1 := by
  rw [kalmanClosedLoopTransition_def, Nat.sub_self]; rfl

/-- Left successor recursion for `kalmanClosedLoopTransition` when `k ≤ m`. -/
lemma kalmanClosedLoopTransition_succ_left (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {m k : ℕ} (hkm : k ≤ m) :
    kalmanClosedLoopTransition P₀ F G Θ H R (m + 1) k =
      kalmanClosedLoopStep P₀ F G Θ H R m * kalmanClosedLoopTransition P₀ F G Θ H R m k := by
  rw [kalmanClosedLoopTransition_def, Nat.succ_sub hkm]
  dsimp only; rw [Nat.add_sub_cancel' hkm, kalmanClosedLoopTransition_def]

/-- Right successor recursion for `kalmanClosedLoopTransition` when `k < m`. -/
lemma kalmanClosedLoopTransition_succ_right (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {m k : ℕ} (hkm : k < m) :
    kalmanClosedLoopTransition P₀ F G Θ H R m k =
      kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *
        kalmanClosedLoopStep P₀ F G Θ H R k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with hlt | rfl
    · rw [kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ hlt.le,
        kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ hlt, ih hlt, Matrix.mul_assoc]
    · rw [kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ le_rfl,
        kalmanClosedLoopTransition_self, kalmanClosedLoopTransition_self,
        Matrix.mul_one, Matrix.one_mul]

/-- Semigroup composition of `kalmanClosedLoopTransition` for `n ≤ k ≤ m`. -/
lemma kalmanClosedLoopTransition_comp (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {m k n : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) :
    kalmanClosedLoopTransition P₀ F G Θ H R m k *
        kalmanClosedLoopTransition P₀ F G Θ H R k n =
      kalmanClosedLoopTransition P₀ F G Θ H R m n := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm; obtain rfl : n = 0 := Nat.le_zero.mp hnk
    rw [kalmanClosedLoopTransition_self, Matrix.one_mul]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ hkm',
        kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ (hnk.trans hkm'),
        Matrix.mul_assoc, ih hkm']
    · rw [kalmanClosedLoopTransition_self, Matrix.one_mul]

end ClosedLoopDefs

section AlgebraicIdentities

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Posterior covariance identity $(I - K_k H_k) P_{k+1|k} = P_{k+1|k+1}$. -/
theorem one_sub_seqKalmanGain_mul_predictedCov (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) :
    (1 - seqKalmanGain P₀ F G Θ H R k * H k) * predictedCov P₀ F G Θ H R k =
      filteredCov P₀ F G Θ H R (k + 1) := by
  rw [filteredCov_succ, kalmanMeasUpdateCov_def, seqKalmanGain_def]

/-- Factorization $\Psi_k = P_{k+1|k+1} P_{k+1|k}^{-1} F_k$ when $P_{k+1|k} \succ 0$. -/
theorem kalmanClosedLoopStep_eq_filteredCov_mul_inv {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef)
    (hF : ∀ k, IsUnit (F k)) (k : ℕ) :
    kalmanClosedLoopStep P₀ F G Θ H R k =
      filteredCov P₀ F G Θ H R (k + 1) * (predictedCov P₀ F G Θ H R k)⁻¹ * F k := by
  have hPpred := posDef_predictedCov F G H hP₀ hCov hF k
  let _ := hPpred.isUnit.invertible
  rw [← one_sub_seqKalmanGain_mul_predictedCov P₀ F G Θ H R k, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (predictedCov P₀ F G Θ H R k),
    Matrix.mul_inv_of_invertible, Matrix.one_mul, kalmanClosedLoopStep_def]

/-- Affine closed-loop state update
$\hat{x}_{k+1|k+1} = \Psi_k \hat{x}_{k|k} + (I - K_k H_k) B_k u_k + K_k z_k$. -/
theorem filteredState_succ_eq_closedLoop [Fintype nu] (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    filteredState m₀ P₀ F B u G Θ H R z (k + 1) =
      kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k +
        ((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
        seqKalmanGain P₀ F G Θ H R k *ᵥ z k := by
  simp only [filteredState_succ, predictedState_apply, seqInnovation_apply,
    kalmanClosedLoopStep_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

private lemma mulVec_finset_sum {α m n : Type*} [Fintype n] (A : Matrix m n ℝ) (s : Finset α)
    (f : α → n → ℝ) : A *ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, A *ᵥ f k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Unrolled affine representation of $\hat{x}_{m|m}$ in terms of $\Psi(m, \cdot)$. -/
theorem filteredState_eq_closedLoop_sum [Fintype nu] (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (m : ℕ) :
    filteredState m₀ P₀ F B u G Θ H R z m =
      kalmanClosedLoopTransition P₀ F G Θ H R m 0 *ᵥ m₀ +
        ∑ k ∈ Finset.range m,
          kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ
            (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
              seqKalmanGain P₀ F G Θ H R k *ᵥ z k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [filteredState_succ_eq_closedLoop, ih, Matrix.mulVec_add]
    conv_lhs =>
      rw [Matrix.mulVec_mulVec,
        ← kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ (Nat.zero_le m)]
    rw [Finset.sum_range_succ, kalmanClosedLoopTransition_self, Matrix.one_mulVec,
      mulVec_finset_sum, add_assoc, add_assoc]
    congr 2; ext i; simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Matrix.mulVec_mulVec,
      ← kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ (Finset.mem_range.mp hk)]

end AlgebraicIdentities

section LyapunovAndStability

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (v : n → ℝ) (w : m → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Aᵀ *ᵥ w :=
  (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec A v w).symm

private lemma quad_inv_conj_eq {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℝ}
    (hA : IsUnit A) (hP : P.PosDef) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A * P * Aᵀ)⁻¹ *ᵥ (A *ᵥ x) = x ⬝ᵥ P⁻¹ *ᵥ x := by
  have hS : (A * P * Aᵀ).PosDef := by
    simpa [Matrix.star_eq_conjTranspose] using hA.posDef_star_right_conjugate_iff.mpr hP
  have hAT : IsUnit Aᵀ := (Aᵀ).isUnit_iff_isUnit_det.mpr
    (by rw [Matrix.det_transpose]; exact A.isUnit_iff_isUnit_det.mp hA)
  let _ := hAT.invertible; let _ := hP.isUnit.invertible; let _ := hS.isUnit.invertible
  let z : n → ℝ := (Aᵀ)⁻¹ *ᵥ (P⁻¹ *ᵥ x)
  have hSz : (A * P * Aᵀ) *ᵥ z = A *ᵥ x := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (A * P), Matrix.mul_inv_of_invertible,
      Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.mul_one]
  have hz : (A * P * Aᵀ)⁻¹ *ᵥ (A *ᵥ x) = z := by
    rw [← hSz, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [hz, dotProduct_mulVec_left]; dsimp only [z]
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

private lemma inv_sub_inv_psd {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hAB
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  have hblockA : (fromBlocks A (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ A⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ _ _ hA).mpr (by simpa using Matrix.PosSemidef.zero)
  have hpad : (fromBlocks (B - A) (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext (i | i) (j | j) <;>
        simp [hAB.isHermitian.isSymm.apply]
    · have hmv : fromBlocks (B - A) (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) 0 *ᵥ x =
          Sum.elim ((B - A) *ᵥ (x ∘ Sum.inl)) 0 := by
        ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
      rw [hmv]
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simpa [star_trivial, dotProduct] using hAB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hblockB : (fromBlocks B (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ A⁻¹).PosSemidef := by
    convert hblockA.add hpad using 1; ext (i | i) (j | j) <;> simp
  simpa using (Matrix.PosDef.fromBlocks₁₁ _ _ hB).mp hblockB

private lemma psd_sub_dotProduct {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : (B - A).PosSemidef) (x : n → ℝ) : x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    h.dotProduct_mulVec_nonneg x

/-- One-step quadratic Lyapunov dissipation inequality for $V_k(x) = x^\top P_{k|k}^{-1} x$:
$V_{k+1}(\Psi_k x) + (H_k F_k x)^\top S_k^{-1} (H_k F_k x) \le V_k(x)$. -/
theorem closedLoop_lyapunov_step_le {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef)
    (hF : ∀ k, IsUnit (F k)) (k : ℕ) (x : nx → ℝ) :
    (kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x) ⬝ᵥ
        (filteredCov P₀ F G Θ H R (k + 1))⁻¹ *ᵥ
          (kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x) +
      (H k *ᵥ (F k *ᵥ x)) ⬝ᵥ (seqInnovCov P₀ F G Θ H R k)⁻¹ *ᵥ (H k *ᵥ (F k *ᵥ x)) ≤
      x ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x := by
  set Ppred := predictedCov P₀ F G Θ H R k
  set Ppost := filteredCov P₀ F G Θ H R (k + 1)
  set K := seqKalmanGain P₀ F G Θ H R k
  set S := seqInnovCov P₀ F G Θ H R k
  have hPpred := posDef_predictedCov F G H hP₀ hCov hF k
  have hPpost := posDef_filteredCov F G H hP₀ hCov hF (k + 1)
  have hS := posDef_seqInnovCov F G H hCov k
  let _ := hPpred.isUnit.invertible
  let _ := hPpost.isUnit.invertible
  let _ := hS.isUnit.invertible
  set y : nx → ℝ := F k *ᵥ x
  have hpsi_y : kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x = Ppost *ᵥ (Ppred⁻¹ *ᵥ y) := by
    rw [kalmanClosedLoopStep_eq_filteredCov_mul_inv G H hCov hP₀ hF k,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hVpost : (kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x) ⬝ᵥ Ppost⁻¹ *ᵥ
      (kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x) =
      y ⬝ᵥ (Ppred⁻¹ - (H k)ᵀ * S⁻¹ * H k) *ᵥ y := by
    rw [hpsi_y, Matrix.mulVec_mulVec (Ppred⁻¹ *ᵥ y) Ppost⁻¹ Ppost, Matrix.inv_mul_of_invertible,
      Matrix.one_mulVec, dotProduct_mulVec_left,
      show Ppostᵀ = Ppost from hPpost.isHermitian.isSymm.eq, dotProduct_mulVec_left,
      show (Ppred⁻¹)ᵀ = Ppred⁻¹ from hPpred.inv.isHermitian.isSymm.eq,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hPpost_eq : Ppost = Ppred - K * H k * Ppred := by
      dsimp only [Ppost, Ppred, K]
      rw [← one_sub_seqKalmanGain_mul_predictedCov P₀ F G Θ H R k, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc]
    have hK_eq : K = Ppred * (H k)ᵀ * S⁻¹ := rfl
    have hmat : Ppred⁻¹ * Ppost * Ppred⁻¹ = Ppred⁻¹ - (H k)ᵀ * S⁻¹ * H k := by
      rw [hPpost_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.inv_mul_of_invertible,
        Matrix.one_mul, Matrix.mul_assoc Ppred⁻¹ (K * H k * Ppred),
        Matrix.mul_assoc (K * H k) Ppred, Matrix.mul_inv_of_invertible, Matrix.mul_one, hK_eq]
      simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hmat]
  have hquad_split : y ⬝ᵥ (Ppred⁻¹ - (H k)ᵀ * S⁻¹ * H k) *ᵥ y =
      y ⬝ᵥ Ppred⁻¹ *ᵥ y - (H k *ᵥ y) ⬝ᵥ S⁻¹ *ᵥ (H k *ᵥ y) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; congr 1
    symm
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hFPF_le : (Ppred - F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ).PosSemidef := by
    have heq : Ppred - F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ =
        G k * Θ k * (G k)ᵀ := by
      simp only [Ppred, predictedCov_apply, kalmanTimeUpdateCov_def, add_sub_cancel_left]
    rw [heq]; exact (hCov.2.1 k).mul_mul_conjTranspose_same (G k)
  have hFPF_pd : (F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ).PosDef := by
    simpa [Matrix.star_eq_conjTranspose] using
      (hF k).posDef_star_right_conjugate_iff.mpr (posDef_filteredCov F G H hP₀ hCov hF k)
  have hy_le : y ⬝ᵥ Ppred⁻¹ *ᵥ y ≤ x ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x := by
    have hdiff := inv_sub_inv_psd hFPF_pd hFPF_le
    have h1 := psd_sub_dotProduct hdiff y
    simpa only [y, quad_inv_conj_eq (hF k) (posDef_filteredCov F G H hP₀ hCov hF k) x] using h1
  linarith only [hVpost, hquad_split, hy_le]

private lemma single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    (v : ι → ℝ) : Pi.single k (1 : ℝ) ⬝ᵥ v = v k := by
  simp [dotProduct, Pi.single_apply]

private lemma mulVec_dotProduct_le_of_entry_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * M ^ 2 * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  have hrow : ∀ i : m, (∑ j : n, A i j * x j) ^ 2 ≤
      (Fintype.card n : ℝ) * M ^ 2 * ∑ j : n, x j ^ 2 := fun i ↦ by
    have hcs : (∑ j : n, A i j * x j) ^ 2 ≤ (∑ j : n, A i j ^ 2) * ∑ j : n, x j ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    have hA2 : ∑ j : n, A i j ^ 2 ≤ (Fintype.card n : ℝ) * M ^ 2 := by
      have hterm : ∀ j : n, A i j ^ 2 ≤ M ^ 2 := fun j ↦ by
        have hij := hA i j
        nlinarith only [hij, hM, abs_nonneg (A i j), le_abs_self (A i j), neg_le_abs (A i j)]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    exact hcs.trans (mul_le_mul_of_nonneg_right hA2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ i : m, (∑ j : n, A i j * x j) * ∑ j : n, A i j * x j
      = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    _ ≤ ∑ _i : m, ((Fintype.card n : ℝ) * M ^ 2 * ∑ j : n, x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * M ^ 2 * ∑ j : n, x j * x j := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc, mul_left_comm]

private lemma entry_abs_le_of_posSemidef_le {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hA : A.PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - A).PosSemidef) (i j : n) : |A i j| ≤ c := by
  let _ := Fintype.ofFinite n
  have hdiag : ∀ k : n, 0 ≤ A k k ∧ A k k ≤ c := fun k ↦ by
    have h0 := hA.dotProduct_mulVec_nonneg (Pi.single k 1)
    have h1 := hc.dotProduct_mulVec_nonneg (Pi.single k 1)
    simp only [star_trivial, mulVec_single, MulOpposite.op_one, one_smul, single_one_dotProduct,
      Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, sub_nonneg] at h0 h1
    exact ⟨h0, h1⟩
  have hc0 : 0 ≤ c := (hdiag i).1.trans (hdiag i).2
  have h2x2 : ∀ t : ℝ, 0 ≤ A i i + 2 * t * A i j + t ^ 2 * A j j := fun t ↦ by
    have h0 := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + t • Pi.single j 1)
    have hsym : A j i = A i j := hA.isHermitian.isSymm.apply i j
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_single, MulOpposite.op_one,
      one_smul, single_one_dotProduct, Matrix.col_apply, smul_eq_mul, hsym] at h0
    ring_nf at h0 ⊢
    linarith only [h0]
  have hsq : A i j ^ 2 ≤ A i i * A j j := by
    by_cases hjj : A j j = 0
    · by_contra hne
      have haij : A i j ≠ 0 := fun h ↦ hne (by simp [h, hjj])
      have := h2x2 (-(A i i + 1) / (2 * A i j))
      rw [hjj, mul_zero, add_zero] at this
      have hcancel : 2 * (-(A i i + 1) / (2 * A i j)) * A i j = -(A i i + 1) := by
        field_simp [haij]
      linarith only [this, hcancel]
    · have hjj_pos : 0 < A j j := lt_of_le_of_ne (hdiag j).1 (Ne.symm hjj)
      have := h2x2 (-A i j / A j j)
      have hsimp : A i i + 2 * (-A i j / A j j) * A i j + (-A i j / A j j) ^ 2 * A j j =
          A i i - A i j ^ 2 / A j j := by field_simp [hjj_pos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hjj_pos] at this
      linarith only [this]
  have hprod : A i i * A j j ≤ c ^ 2 := by
    nlinarith only [(hdiag i).1, (hdiag i).2, (hdiag j).1, (hdiag j).2, hc0]
  exact abs_le.mpr ⟨by nlinarith only [hsq, hprod, hc0], by nlinarith only [hsq, hprod, hc0]⟩

private lemma entry_mul_le {m n p : Type*} [Fintype n] {A : Matrix m n ℝ} {B : Matrix n p ℝ}
    {M_A M_B : ℝ} (hMA : 0 ≤ M_A)
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ j k, |B j k| ≤ M_B) (i : m) (k : p) :
    |(A * B) i k| ≤ (Fintype.card n : ℝ) * M_A * M_B := by
  calc |(A * B) i k| = |∑ j : n, A i j * B j k| := by rw [Matrix.mul_apply]
    _ ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, M_A * M_B := Finset.sum_le_sum fun j _ ↦
        (abs_mul _ _).trans_le (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) hMA)
    _ = (Fintype.card n : ℝ) * M_A * M_B := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma kalmanTransition_entry_le {F : ℕ → Matrix nx nx ℝ} (hF : ∀ k, IsUnit (F k))
    {M_Finv : ℝ} (hM : 0 ≤ M_Finv) (hFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ M_Finv)
    {k m : ℕ} (hkm : k ≤ m) (i j : nx) :
    |kalmanTransition F k m i j| ≤ ((Fintype.card nx : ℝ) * M_Finv + 1) ^ (m - k) := by
  set B := (Fintype.card nx : ℝ) * M_Finv + 1
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hM)
  induction m, hkm using Nat.le_induction generalizing i j with
  | base =>
    rw [Nat.sub_self, pow_zero, kalmanTransition_self, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m hkm ih =>
    rw [kalmanTransition_succ_right hF k m, Nat.succ_sub hkm, pow_succ]
    refine (entry_mul_le (pow_nonneg (zero_le_one.trans hB1) _)
      (fun a b ↦ ih a b) (hFinv m) i j).trans ?_
    have hle : (Fintype.card nx : ℝ) * M_Finv ≤ B := le_add_of_nonneg_right zero_le_one
    calc (Fintype.card nx : ℝ) * B ^ (m - k) * M_Finv
        = B ^ (m - k) * ((Fintype.card nx : ℝ) * M_Finv) := by ring
      _ ≤ B ^ (m - k) * B := mul_le_mul_of_nonneg_left hle (pow_nonneg (zero_le_one.trans hB1) _)

private lemma closedLoop_back_unroll {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hF : ∀ k, IsUnit (F k)) (N M : ℕ) (x₀ : nx → ℝ)
    {k : ℕ} (hkN : N ≤ k) (hkM : k ≤ M) :
    let x : ℕ → nx → ℝ := fun j ↦ kalmanClosedLoopTransition P₀ F G Θ H R j N *ᵥ x₀
    let u : ℕ → nz → ℝ := fun j ↦ H j *ᵥ (F j *ᵥ x j)
    x k = kalmanTransition F k M *ᵥ x M +
      ∑ j ∈ Finset.Ico k M,
        kalmanTransition F k (j + 1) *ᵥ (seqKalmanGain P₀ F G Θ H R j *ᵥ u j) := by
  intro x u
  obtain ⟨d, rfl⟩ : ∃ d, M = k + d := ⟨M - k, (Nat.add_sub_of_le hkM).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : x (k + d + 1) = F (k + d) *ᵥ x (k + d) -
        seqKalmanGain P₀ F G Θ H R (k + d) *ᵥ u (k + d) := by
      simp only [x, u, kalmanClosedLoopTransition_succ_left _ _ _ _ _ _
        (hkN.trans (Nat.le_add_right k d)), ← Matrix.mulVec_mulVec,
        kalmanClosedLoopStep_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
        Matrix.mul_assoc]
    have htrans1 : kalmanTransition F k (k + d) *ᵥ x (k + d) =
        kalmanTransition F k (k + d + 1) *ᵥ (x (k + d + 1) +
          seqKalmanGain P₀ F G Θ H R (k + d) *ᵥ u (k + d)) := by
      rw [hstep, sub_add_cancel, kalmanTransition_succ_right hF k (k + d),
        Matrix.mulVec_mulVec (x (k + d)) (kalmanTransition F k (k + d) * (F (k + d))⁻¹)
          (F (k + d)),
        Matrix.mul_assoc]
      let _ := (hF (k + d)).invertible
      rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k d), ih (Nat.le_add_right k d),
      htrans1, Matrix.mulVec_add]
    abel

private lemma sum_Ico_sub_seq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- **Uniform $L$-window Lyapunov contraction** (Jazwinski Theorem 7.4 core): under UCO, UCC, and
uniform bounds on the system matrices and noise covariances, there exists $\rho \in (0, 1)$ such
that for every $M \ge L$ and $x \in \mathbb{R}^{n_x}$,
$V_M(\Psi(M, M - L) x) \le \rho\,V_{M - L}(x)$. -/
theorem closedLoop_lyapunov_window_contraction {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂)
    {M_F M_Finv M_G M_Θ M_H r₁ r₂ : ℝ}
    (hMF : ∀ k i j, |F k i j| ≤ M_F) (hMFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ M_Finv)
    (hMG : ∀ k i j, |G k i j| ≤ M_G) (hMΘ : ∀ k i j, |Θ k i j| ≤ M_Θ)
    (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hr₁ : 0 < r₁) (hR_lo : ∀ k, (R k - r₁ • (1 : Matrix nz nz ℝ)).PosSemidef)
    (hR_hi : ∀ k, (r₂ • (1 : Matrix nz nz ℝ) - R k).PosSemidef) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ M : ℕ, L ≤ M → ∀ x : nx → ℝ,
      (kalmanClosedLoopTransition P₀ F G Θ H R M (M - L) *ᵥ x) ⬝ᵥ
          (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ
            (kalmanClosedLoopTransition P₀ F G Θ H R M (M - L) *ᵥ x) ≤
        ρ * (x ⬝ᵥ (filteredCov P₀ F G Θ H R (M - L))⁻¹ *ᵥ x) := by
  obtain ⟨c_lo, c_hi, hc_lo, hc_lohi, hP_bnd⟩ :=
    exists_posDef_bounds_filteredCov hCov hP₀ hF hUCO hUCC
  have hc_hi0 : 0 ≤ c_hi := hc_lo.le.trans hc_lohi
  rw [isUniformlyCompletelyObservable_iff] at hUCO
  rw [isUniformlyCompletelyControllable_iff] at hUCC
  by_cases hnx : Nonempty nx
  swap
  · refine ⟨1 / 2, by norm_num, by norm_num, fun M _ x ↦ ?_⟩
    have hx : x = 0 := funext fun i ↦ False.elim (hnx ⟨i⟩)
    simp [hx]
  obtain ⟨ix⟩ := hnx
  by_cases hnw : Nonempty nw
  swap
  · exfalso
    have h0 := (hUCC.2.2.2 L le_rfl).1.dotProduct_mulVec_nonneg (Pi.single ix 1)
    have hcm : kalmanControlMatrix F G Θ (L - L) L = 0 := by
      rw [kalmanControlMatrix_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hG0 : G k = 0 := by ext i w; exact False.elim (hnw ⟨w⟩)
      simp [hG0]
    rw [hcm] at h0
    simp only [star_trivial, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_neg, dotProduct_smul, single_one_dotProduct, Pi.single_eq_same, smul_eq_mul,
      mul_one, Left.nonneg_neg_iff] at h0
    linarith only [hUCC.2.1, h0]
  obtain ⟨iw⟩ := hnw
  by_cases hnz : Nonempty nz
  swap
  · exfalso
    have h0 := (hUCO.2.2.2 L le_rfl).1.dotProduct_mulVec_nonneg (Pi.single ix 1)
    have him : kalmanInfoMatrix F H R (L - L) L = 0 := by
      rw [kalmanInfoMatrix_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hH0 : H k = 0 := by ext z i; exact False.elim (hnz ⟨z⟩)
      simp [hH0]
    rw [him] at h0
    simp only [star_trivial, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_neg, dotProduct_smul, single_one_dotProduct, Pi.single_eq_same, smul_eq_mul,
      mul_one, Left.nonneg_neg_iff] at h0
    linarith only [hUCO.2.1, h0]
  obtain ⟨iz⟩ := hnz
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 ix ix)
  have hMFinv0 : 0 ≤ M_Finv := (abs_nonneg _).trans (hMFinv 0 ix ix)
  have hMG0 : 0 ≤ M_G := (abs_nonneg _).trans (hMG 0 ix iw)
  have hMΘ0 : 0 ≤ M_Θ := (abs_nonneg _).trans (hMΘ 0 iw iw)
  have hMH0 : 0 ≤ M_H := (abs_nonneg _).trans (hMH 0 iz ix)
  have hr₁₂ : r₁ ≤ r₂ := by
    have h0 := (hR_lo 0).dotProduct_mulVec_nonneg (Pi.single iz 1)
    have h1 := (hR_hi 0).dotProduct_mulVec_nonneg (Pi.single iz 1)
    simp only [star_trivial, single_one_dotProduct, Matrix.mulVec_single, MulOpposite.op_one,
      one_smul, Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, sub_nonneg] at h0 h1
    linarith only [h0, h1]
  have hRinv_entry : ∀ k i j, |(R k)⁻¹ i j| ≤ r₁⁻¹ := fun k i j ↦ by
    have hlo' : (r₁⁻¹ • (1 : Matrix nz nz ℝ) - (R k)⁻¹).PosSemidef := by
      have h := inv_sub_inv_psd (Matrix.PosDef.one.smul hr₁) (hR_lo k)
      have hinv1 : (r₁ • (1 : Matrix nz nz ℝ))⁻¹ = r₁⁻¹ • (1 : Matrix nz nz ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hr₁.ne',
          one_smul]
      rwa [hinv1] at h
    exact entry_abs_le_of_posSemidef_le (hCov.2.2 k).inv.posSemidef hlo' i j
  let c_P : ℝ := c_hi * (Fintype.card nx : ℝ) ^ 2 * M_F ^ 2 +
    (Fintype.card nx : ℝ) * (Fintype.card nw : ℝ) * M_G ^ 2 *
      ((Fintype.card nw : ℝ) * M_Θ)
  let c_S : ℝ := c_P * (Fintype.card nz : ℝ) * (Fintype.card nx : ℝ) * M_H ^ 2 + r₂
  have hcS_pos : 0 < c_S := by
    have : 0 ≤ c_P := by dsimp only [c_P]; positivity
    have : 0 < r₂ := hr₁.trans_le hr₁₂
    dsimp only [c_S]; positivity
  have hS_ub : ∀ k, (c_S • (1 : Matrix nz nz ℝ) - seqInnovCov P₀ F G Θ H R k).PosSemidef :=
    fun k ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        ((isSymm_one.smul c_S).sub (posDef_seqInnovCov F G H hCov k).isHermitian.isSymm)) fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, seqInnovCov_def,
      kalmanInnovCov_def, Matrix.add_mulVec, dotProduct_add]
    have h1 : v ⬝ᵥ (H k * predictedCov P₀ F G Θ H R k * (H k)ᵀ) *ᵥ v ≤
        c_P * (Fintype.card nz : ℝ) * (Fintype.card nx : ℝ) * M_H ^ 2 * (v ⬝ᵥ v) := by
      have hquad : ∀ Q : Matrix nx nx ℝ,
          v ⬝ᵥ (H k * Q * (H k)ᵀ) *ᵥ v = ((H k)ᵀ *ᵥ v) ⬝ᵥ Q *ᵥ ((H k)ᵀ *ᵥ v) := fun Q ↦ by
        symm
        rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      rw [predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_mulVec, dotProduct_add, hquad, hquad]
      set w : nx → ℝ := (H k)ᵀ *ᵥ v
      have hw_norm : w ⬝ᵥ w ≤ (Fintype.card nx : ℝ) * (Fintype.card nz : ℝ) * M_H ^ 2 * (v ⬝ᵥ v) :=
        mulVec_dotProduct_le_of_entry_le hMH0 (fun i j ↦ by simpa using hMH k j i) v
      have hFPF : w ⬝ᵥ (F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ) *ᵥ w ≤
          c_hi * (Fintype.card nx : ℝ) ^ 2 * M_F ^ 2 * (w ⬝ᵥ w) := by
        have hq : w ⬝ᵥ (F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ) *ᵥ w =
            ((F k)ᵀ *ᵥ w) ⬝ᵥ filteredCov P₀ F G Θ H R k *ᵥ ((F k)ᵀ *ᵥ w) := by
          symm
          rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
        rw [hq]
        have hP := (hP_bnd k).2.dotProduct_mulVec_nonneg ((F k)ᵀ *ᵥ w)
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hP
        have hF2 := mulVec_dotProduct_le_of_entry_le hMF0 (fun i j ↦ by simpa using hMF k j i) w
        calc ((F k)ᵀ *ᵥ w) ⬝ᵥ filteredCov P₀ F G Θ H R k *ᵥ ((F k)ᵀ *ᵥ w)
            ≤ c_hi * (((F k)ᵀ *ᵥ w) ⬝ᵥ ((F k)ᵀ *ᵥ w)) := hP
          _ ≤ c_hi * ((Fintype.card nx : ℝ) * (Fintype.card nx : ℝ) * M_F ^ 2 * (w ⬝ᵥ w)) :=
              mul_le_mul_of_nonneg_left hF2 hc_hi0
          _ = c_hi * (Fintype.card nx : ℝ) ^ 2 * M_F ^ 2 * (w ⬝ᵥ w) := by ring
      have hGQG : w ⬝ᵥ (G k * Θ k * (G k)ᵀ) *ᵥ w ≤
          (Fintype.card nx : ℝ) * (Fintype.card nw : ℝ) * M_G ^ 2 *
            ((Fintype.card nw : ℝ) * M_Θ) * (w ⬝ᵥ w) := by
        have hq : w ⬝ᵥ (G k * Θ k * (G k)ᵀ) *ᵥ w =
            ((G k)ᵀ *ᵥ w) ⬝ᵥ Θ k *ᵥ ((G k)ᵀ *ᵥ w) := by
          symm
          rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
        rw [hq]
        set q : nw → ℝ := (G k)ᵀ *ᵥ w
        have hΘ_quad : q ⬝ᵥ Θ k *ᵥ q ≤ ((Fintype.card nw : ℝ) * M_Θ) * (q ⬝ᵥ q) := by
          have hcs := mulVec_dotProduct_le_of_entry_le hMΘ0 (hMΘ k) q
          have hlin : (q ⬝ᵥ Θ k *ᵥ q) ^ 2 ≤ (q ⬝ᵥ q) * ((Θ k *ᵥ q) ⬝ᵥ (Θ k *ᵥ q)) := by
            simpa only [dotProduct, sq] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (Θ k *ᵥ q)
          have hrhs : ((q ⬝ᵥ q) * ((Θ k *ᵥ q) ⬝ᵥ (Θ k *ᵥ q))) ≤
              (((Fintype.card nw : ℝ) * M_Θ) * (q ⬝ᵥ q)) ^ 2 := by
            calc (q ⬝ᵥ q) * ((Θ k *ᵥ q) ⬝ᵥ (Θ k *ᵥ q))
                ≤ (q ⬝ᵥ q) * ((Fintype.card nw : ℝ) * (Fintype.card nw : ℝ) * M_Θ ^ 2 * (q ⬝ᵥ q)) :=
                  mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
              _ = (((Fintype.card nw : ℝ) * M_Θ) * (q ⬝ᵥ q)) ^ 2 := by ring
          have hnn : 0 ≤ ((Fintype.card nw : ℝ) * M_Θ) * (q ⬝ᵥ q) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          nlinarith only [hlin, hrhs, hnn]
        have hG2 := mulVec_dotProduct_le_of_entry_le hMG0 (fun i j ↦ by simpa using hMG k j i) w
        calc q ⬝ᵥ Θ k *ᵥ q ≤ ((Fintype.card nw : ℝ) * M_Θ) * (q ⬝ᵥ q) := hΘ_quad
          _ ≤ ((Fintype.card nw : ℝ) * M_Θ) *
                ((Fintype.card nw : ℝ) * (Fintype.card nx : ℝ) * M_G ^ 2 * (w ⬝ᵥ w)) :=
              mul_le_mul_of_nonneg_left hG2 (by positivity)
          _ = (Fintype.card nx : ℝ) * (Fintype.card nw : ℝ) * M_G ^ 2 *
                ((Fintype.card nw : ℝ) * M_Θ) * (w ⬝ᵥ w) := by ring
      calc w ⬝ᵥ (F k * filteredCov P₀ F G Θ H R k * (F k)ᵀ) *ᵥ w +
              w ⬝ᵥ (G k * Θ k * (G k)ᵀ) *ᵥ w
          ≤ c_P * (w ⬝ᵥ w) := by dsimp only [c_P]; linarith only [hFPF, hGQG]
        _ ≤ c_P * ((Fintype.card nx : ℝ) * (Fintype.card nz : ℝ) * M_H ^ 2 * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hw_norm (by dsimp only [c_P]; positivity)
        _ = c_P * (Fintype.card nz : ℝ) * (Fintype.card nx : ℝ) * M_H ^ 2 * (v ⬝ᵥ v) := by ring
    have h2 : v ⬝ᵥ R k *ᵥ v ≤ r₂ * (v ⬝ᵥ v) := by
      have h := (hR_hi k).dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
      exact h
    dsimp only [c_S]; linarith only [h1, h2]
  have hK_entry : ∀ j a b, |seqKalmanGain P₀ F G Θ H R j a b| ≤
      (Fintype.card nz : ℝ) * ((Fintype.card nx : ℝ) * c_hi * M_H) * r₁⁻¹ := fun j a b ↦ by
    rw [seqKalmanGain_eq_filteredCov_succ_mul_inv (P₀ := P₀) F G H hCov j]
    exact entry_mul_le (by positivity)
      (entry_mul_le hc_hi0
        (fun i l ↦ entry_abs_le_of_posSemidef_le (posSemidef_filteredCov F G H hCov (j + 1))
          (hP_bnd (j + 1)).2 i l)
        (fun l c ↦ show |(H j)ᵀ l c| ≤ M_H from hMH j c l))
      (hRinv_entry j) a b
  let M_K : ℝ := (Fintype.card nz : ℝ) * ((Fintype.card nx : ℝ) * c_hi * M_H) * r₁⁻¹
  let B_F : ℝ := (Fintype.card nx : ℝ) * M_Finv + 1
  let M_A : ℝ := (Fintype.card nx : ℝ) * ((Fintype.card nx : ℝ) * M_H * B_F ^ L) * M_K
  let C_A : ℝ := (Fintype.card nz : ℝ) * (Fintype.card nz : ℝ) * M_A ^ 2
  let C_tot : ℝ := r₁⁻¹ * c_S * ((L : ℝ) + 1) * (1 + (L : ℝ) * C_A)
  have hCtot_pos : 0 < C_tot := by
    have : 0 < (L : ℝ) + 1 := by positivity
    have : 0 ≤ C_A := by positivity
    dsimp only [C_tot]; positivity
  let ρ : ℝ := (1 + β₁ * c_lo / C_tot)⁻¹
  have hα_pos : 0 < β₁ * c_lo / C_tot := div_pos (mul_pos hUCO.2.1 hc_lo) hCtot_pos
  refine ⟨ρ, inv_pos.mpr (by linarith only [hα_pos]),
    inv_lt_one_of_one_lt₀ (by linarith only [hα_pos]), fun M hM x₀ ↦ ?_⟩
  set N := M - L
  have hNM : N ≤ M := Nat.sub_le M L
  let x : ℕ → nx → ℝ := fun j ↦ kalmanClosedLoopTransition P₀ F G Θ H R j N *ᵥ x₀
  let u : ℕ → nz → ℝ := fun j ↦ H j *ᵥ (F j *ᵥ x j)
  have hxN : x N = x₀ := by simp [x]
  have hu_sum : ∑ k ∈ Finset.Ico N M, u k ⬝ᵥ (seqInnovCov P₀ F G Θ H R k)⁻¹ *ᵥ u k ≤
      x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
        x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M := by
    have htel := sum_Ico_sub_seq
      (fun k ↦ x k ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x k) hNM
    rw [hxN, Finset.sum_sub_distrib] at htel
    have hle := Finset.sum_le_sum (s := Finset.Ico N M) fun k hk ↦ by
      have hstep := closedLoop_lyapunov_step_le G H hCov hP₀ hF k (x k)
      have hxsucc : kalmanClosedLoopStep P₀ F G Θ H R k *ᵥ x k = x (k + 1) := by
        simp only [x, kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ (Finset.mem_Ico.mp hk).1,
          Matrix.mulVec_mulVec]
      rwa [hxsucc] at hstep
    rw [Finset.sum_add_distrib] at hle
    dsimp only [u]
    linarith only [htel, hle]
  have hu_norm_le : ∀ k, u k ⬝ᵥ u k ≤ c_S * (u k ⬝ᵥ (seqInnovCov P₀ F G Θ H R k)⁻¹ *ᵥ u k) :=
    fun k ↦ by
      have hS_pd := posDef_seqInnovCov F G H hCov k
      have hinv := inv_sub_inv_psd hS_pd (hS_ub k)
      have hinv1 : (c_S • (1 : Matrix nz nz ℝ))⁻¹ = c_S⁻¹ • (1 : Matrix nz nz ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hcS_pos.ne',
          one_smul]
      rw [hinv1] at hinv
      have hq := hinv.dotProduct_mulVec_nonneg (u k)
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcS_pos), inv_mul_cancel_left₀ hcS_pos.ne']
      linarith only [hq]
  have hV_gap : β₁ * (x M ⬝ᵥ x M) ≤
      C_tot * (x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
        x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M) := by
    have huco := (hUCO.2.2.2 M hM).1.dotProduct_mulVec_nonneg (x M)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, kalmanInfoMatrix_def,
      Matrix.sum_mulVec, dotProduct_sum] at huco
    have hterm_le : ∀ k ∈ Finset.Ico N M,
        x M ⬝ᵥ ((kalmanTransition F (k + 1) M)ᵀ * (H k)ᵀ * (R k)⁻¹ * H k *
          kalmanTransition F (k + 1) M) *ᵥ x M ≤
        r₁⁻¹ * (((L : ℝ) + 1) * ((u k ⬝ᵥ u k) +
          C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j))) := fun k hk ↦ by
      obtain ⟨hkN, hkM⟩ := Finset.mem_Ico.mp hk
      have hback := closedLoop_back_unroll (P₀ := P₀) G Θ H R hF N M x₀ hkN hkM.le
      have hFk : F k *ᵥ x k = kalmanTransition F (k + 1) M *ᵥ x M +
          ∑ j ∈ Finset.Ico k M,
            kalmanTransition F (k + 1) (j + 1) *ᵥ (seqKalmanGain P₀ F G Θ H R j *ᵥ u j) := by
        have h1 := congr_arg (fun v ↦ F k *ᵥ v) hback
        simp only [Matrix.mulVec_add, mulVec_finset_sum] at h1
        rw [Matrix.mulVec_mulVec (x M) (F k) (kalmanTransition F k M),
          ← kalmanTransition_succ_left hF k M] at h1
        rw [h1]
        refine congr_arg (kalmanTransition F (k + 1) M *ᵥ x M + ·) ?_
        ext i; simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_mulVec _ (F k) (kalmanTransition F k (j + 1)),
          ← kalmanTransition_succ_left hF k (j + 1)]
      let v_term : ℕ → nz → ℝ := fun j ↦
        (H k * kalmanTransition F (k + 1) (j + 1) * seqKalmanGain P₀ F G Θ H R j) *ᵥ u j
      set s : nz → ℝ := ∑ j ∈ Finset.Ico k M, v_term j
      have hw_eq : H k *ᵥ (kalmanTransition F (k + 1) M *ᵥ x M) = u k - s := by
        have h1 : u k = H k *ᵥ (kalmanTransition F (k + 1) M *ᵥ x M) +
            ∑ j ∈ Finset.Ico k M, H k *ᵥ (kalmanTransition F (k + 1) (j + 1) *ᵥ
              (seqKalmanGain P₀ F G Θ H R j *ᵥ u j)) := by
          have := congr_arg (fun v ↦ H k *ᵥ v) hFk
          simpa only [Matrix.mulVec_add, mulVec_finset_sum] using this
        have hs_eq : s = ∑ j ∈ Finset.Ico k M, H k *ᵥ (kalmanTransition F (k + 1) (j + 1) *ᵥ
            (seqKalmanGain P₀ F G Θ H R j *ᵥ u j)) := by
          dsimp only [s, v_term]
          ext i; simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [eq_sub_iff_add_eq, h1, hs_eq]
      have hlhs : x M ⬝ᵥ ((kalmanTransition F (k + 1) M)ᵀ * (H k)ᵀ * (R k)⁻¹ * H k *
          kalmanTransition F (k + 1) M) *ᵥ x M = (u k - s) ⬝ᵥ (R k)⁻¹ *ᵥ (u k - s) := by
        symm
        rw [← hw_eq, dotProduct_mulVec_left (H k),
          dotProduct_mulVec_left (kalmanTransition F (k + 1) M)]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hR_le : (u k - s) ⬝ᵥ (R k)⁻¹ *ᵥ (u k - s) ≤ r₁⁻¹ * ((u k - s) ⬝ᵥ (u k - s)) := by
        have hlo' : (r₁⁻¹ • (1 : Matrix nz nz ℝ) - (R k)⁻¹).PosSemidef := by
          have h := inv_sub_inv_psd (Matrix.PosDef.one.smul hr₁) (hR_lo k)
          have hinv1 : (r₁ • (1 : Matrix nz nz ℝ))⁻¹ = r₁⁻¹ • (1 : Matrix nz nz ℝ) := by
            apply Matrix.inv_eq_right_inv
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
              mul_inv_cancel₀ hr₁.ne', one_smul]
          rwa [hinv1] at h
        have hq := hlo'.dotProduct_mulVec_nonneg (u k - s)
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
        simpa only [dotProduct_sub] using hq
      have hs_sq : s ⬝ᵥ s ≤ (L : ℝ) * (C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j)) := by
        simp only [s, dotProduct, Finset.sum_apply]
        have hcs : ∀ i : nz, (∑ j ∈ Finset.Ico k M, v_term j i) ^ 2 ≤
            (L : ℝ) * ∑ j ∈ Finset.Ico k M, v_term j i ^ 2 :=
          fun i ↦ by
            have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k M) (fun _ ↦ (1 : ℝ))
              (fun j ↦ v_term j i)
            simp only [one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
              one_mul] at h1
            have hcard : ((M - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show M - k ≤ L by omega)
            exact h1.trans (mul_le_mul_of_nonneg_right hcard
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        calc ∑ i : nz, (∑ j ∈ Finset.Ico k M, v_term j i) * (∑ j ∈ Finset.Ico k M, v_term j i)
            = ∑ i : nz, (∑ j ∈ Finset.Ico k M, v_term j i) ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
          _ ≤ ∑ i : nz, (L : ℝ) * ∑ j ∈ Finset.Ico k M, v_term j i ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hcs i
          _ = (L : ℝ) * ∑ j ∈ Finset.Ico k M, (v_term j ⬝ᵥ v_term j) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              simp only [dotProduct, sq]
          _ ≤ (L : ℝ) * ∑ j ∈ Finset.Ico k M, C_A * (u j ⬝ᵥ u j) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (Nat.cast_nonneg L)
              obtain ⟨hkj, _⟩ := Finset.mem_Ico.mp hj
              have hB1 : 1 ≤ B_F := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hMFinv0)
              have hT_bd : ∀ a b, |kalmanTransition F (k + 1) (j + 1) a b| ≤ B_F ^ L := fun a b ↦
                (kalmanTransition_entry_le hF hMFinv0 hMFinv (Nat.add_le_add_right hkj 1) a b).trans
                  (by rw [Nat.add_sub_add_right]; exact pow_le_pow_right₀ hB1 (by omega))
              have hA_ent : ∀ a b,
                  |(H k * kalmanTransition F (k + 1) (j + 1) * seqKalmanGain P₀ F G Θ H R j) a b| ≤
                    M_A :=
                fun a b ↦ entry_mul_le (by positivity)
                  (entry_mul_le hMH0 (hMH k) hT_bd)
                  (hK_entry j) a b
              exact mulVec_dotProduct_le_of_entry_le (by dsimp only [M_A]; positivity) hA_ent (u j)
          _ ≤ (L : ℝ) * (C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hkN)
                  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
                (by positivity)) (Nat.cast_nonneg L)
      have hus : (u k - s) ⬝ᵥ (u k - s) ≤
          ((L : ℝ) + 1) * ((u k ⬝ᵥ u k) + C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j)) := by
        have hdiff_id : (u k - s) ⬝ᵥ (u k - s) = (u k ⬝ᵥ u k) - 2 * (u k ⬝ᵥ s) + (s ⬝ᵥ s) := by
          simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm s (u k)]; ring
        have hneg : -2 * (u k ⬝ᵥ s) ≤ (L : ℝ) * (u k ⬝ᵥ u k) + (L : ℝ)⁻¹ * (s ⬝ᵥ s) := by
          have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hUCO.1
          have hsq0 : 0 ≤ ∑ i : nz, ((L : ℝ) * u k i + s i) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hexp : ∑ i : nz, ((L : ℝ) * u k i + s i) ^ 2 =
              (L : ℝ) ^ 2 * (u k ⬝ᵥ u k) + 2 * (L : ℝ) * (u k ⬝ᵥ s) + (s ⬝ᵥ s) := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hexp] at hsq0
          rw [← mul_le_mul_iff_right₀ hLpos]
          have hmul : (L : ℝ) * ((L : ℝ) * (u k ⬝ᵥ u k) + (L : ℝ)⁻¹ * (s ⬝ᵥ s)) =
              (L : ℝ) ^ 2 * (u k ⬝ᵥ u k) + (s ⬝ᵥ s) := by
            field_simp [hLpos.ne']
          linarith only [hsq0, hmul]
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hUCO.1
        have hLinv_s : (1 + (L : ℝ)⁻¹) * (s ⬝ᵥ s) ≤
            ((L : ℝ) + 1) * (C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j)) := by
          calc (1 + (L : ℝ)⁻¹) * (s ⬝ᵥ s)
              ≤ (1 + (L : ℝ)⁻¹) * ((L : ℝ) * (C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j))) :=
                mul_le_mul_of_nonneg_left hs_sq (by positivity)
            _ = ((L : ℝ) + 1) * (C_A * ∑ j ∈ Finset.Ico N M, (u j ⬝ᵥ u j)) := by
                field_simp [hLpos.ne']
        linarith only [hdiff_id, hneg, hLinv_s]
      rw [hlhs]
      exact hR_le.trans (mul_le_mul_of_nonneg_left hus (inv_nonneg.mpr hr₁.le))
    have hsum_all := huco.trans (Finset.sum_le_sum hterm_le)
    rw [← Finset.mul_sum, ← Finset.mul_sum (Finset.Ico N M) _ ((L : ℝ) + 1),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show M - N = L by omega] at hsum_all
    have hu_total : ∑ k ∈ Finset.Ico N M, (u k ⬝ᵥ u k) ≤
        c_S * (x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
          x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M) :=
      ((Finset.sum_le_sum fun k _ ↦ hu_norm_le k).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left hu_sum hcS_pos.le)
    have hfactor : r₁⁻¹ * (((L : ℝ) + 1) * ((∑ k ∈ Finset.Ico N M, u k ⬝ᵥ u k) +
        (L : ℝ) * (C_A * ∑ j ∈ Finset.Ico N M, u j ⬝ᵥ u j))) =
        (r₁⁻¹ * ((L : ℝ) + 1) * (1 + (L : ℝ) * C_A)) *
          ∑ k ∈ Finset.Ico N M, u k ⬝ᵥ u k := by ring
    rw [hfactor] at hsum_all
    refine hsum_all.trans ((mul_le_mul_of_nonneg_left hu_total (by positivity)).trans_eq ?_)
    dsimp only [C_tot]; ring
  have hVM_lb : c_lo * (x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M) ≤ x M ⬝ᵥ x M := by
    have hPM := posDef_filteredCov F G H hP₀ hCov hF M
    have hlo' := inv_sub_inv_psd (Matrix.PosDef.one.smul hc_lo) (hP_bnd M).1
    have hinv1 : (c_lo • (1 : Matrix nx nx ℝ))⁻¹ = c_lo⁻¹ • (1 : Matrix nx nx ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc_lo.ne',
        one_smul]
    rw [hinv1] at hlo'
    have hq := hlo'.dotProduct_mulVec_nonneg (x M)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hc_lo), inv_mul_cancel_left₀ hc_lo.ne']
    linarith only [hq]
  have hstep_VM : (β₁ * c_lo / C_tot) * (x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M) ≤
      x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
        x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M := by
    have h1 := (mul_le_mul_of_nonneg_left hVM_lb hUCO.2.1.le).trans hV_gap
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCtot_pos.le)
    calc (β₁ * c_lo / C_tot) * (x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M)
        = C_tot⁻¹ * (β₁ * (c_lo * (x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M))) := by ring
      _ ≤ C_tot⁻¹ * (C_tot * (x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
            x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M)) := h2
      _ = x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ -
            x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M :=
          inv_mul_cancel_left₀ hCtot_pos.ne' _
  have h1 : (1 + β₁ * c_lo / C_tot) * (x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M) ≤
      x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀ := by
    linarith only [hstep_VM]
  change x M ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ x M ≤
    (1 + β₁ * c_lo / C_tot)⁻¹ * (x₀ ⬝ᵥ (filteredCov P₀ F G Θ H R N)⁻¹ *ᵥ x₀)
  rw [le_inv_mul_iff₀ (by linarith only [hα_pos])]
  exact h1

/-- **Exponential decay of the closed-loop Kalman transition matrix**: under UCO, UCC, and uniform
system bounds, there exist $C > 0$ and $\lambda \in (0, 1)$ such that
$\sqrt{(\Psi(m, k) x) \cdot (\Psi(m, k) x)} \le C \lambda^{m - k} \sqrt{x \cdot x}$ for all
$k \le m$ and $x \in \mathbb{R}^{n_x}$. -/
theorem exists_exp_decay_kalmanClosedLoopTransition {P₀ : Matrix nx nx ℝ}
    {F : ℕ → Matrix nx nx ℝ} {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ}
    {H : ℕ → Matrix nz nx ℝ} {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂)
    {M_F M_Finv M_G M_Θ M_H r₁ r₂ : ℝ}
    (hMF : ∀ k i j, |F k i j| ≤ M_F) (hMFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ M_Finv)
    (hMG : ∀ k i j, |G k i j| ≤ M_G) (hMΘ : ∀ k i j, |Θ k i j| ≤ M_Θ)
    (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hr₁ : 0 < r₁) (hR_lo : ∀ k, (R k - r₁ • (1 : Matrix nz nz ℝ)).PosSemidef)
    (hR_hi : ∀ k, (r₂ • (1 : Matrix nz nz ℝ) - R k).PosSemidef) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ ∀ {k m : ℕ}, k ≤ m → ∀ x : nx → ℝ,
      Real.sqrt ((kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x)) ≤
        C * lam ^ (m - k) * Real.sqrt (x ⬝ᵥ x) := by
  obtain ⟨c_lo, c_hi, hc_lo, hc_lohi, hP_bnd⟩ :=
    exists_posDef_bounds_filteredCov hCov hP₀ hF hUCO hUCC
  obtain ⟨ρ, hρ0, hρ1, hwin⟩ := closedLoop_lyapunov_window_contraction
    hCov hP₀ hF hUCO hUCC hMF hMFinv hMG hMΘ hMH hr₁ hR_lo hR_hi
  rw [isUniformlyCompletelyObservable_iff] at hUCO
  have h1step : ∀ j y, (kalmanClosedLoopStep P₀ F G Θ H R j *ᵥ y) ⬝ᵥ
      (filteredCov P₀ F G Θ H R (j + 1))⁻¹ *ᵥ (kalmanClosedLoopStep P₀ F G Θ H R j *ᵥ y) ≤
      y ⬝ᵥ (filteredCov P₀ F G Θ H R j)⁻¹ *ᵥ y := fun j y ↦ by
    have hS_nn := (posDef_seqInnovCov F G H hCov j).inv.posSemidef.dotProduct_mulVec_nonneg
      (H j *ᵥ (F j *ᵥ y))
    simp only [star_trivial] at hS_nn
    linarith only [closedLoop_lyapunov_step_le G H hCov hP₀ hF j y, hS_nn]
  have hnonexp : ∀ {a b : ℕ}, a ≤ b → ∀ y,
      (kalmanClosedLoopTransition P₀ F G Θ H R b a *ᵥ y) ⬝ᵥ
        (filteredCov P₀ F G Θ H R b)⁻¹ *ᵥ (kalmanClosedLoopTransition P₀ F G Θ H R b a *ᵥ y) ≤
      y ⬝ᵥ (filteredCov P₀ F G Θ H R a)⁻¹ *ᵥ y := by
    intro a b hab y
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [kalmanClosedLoopTransition_succ_left _ _ _ _ _ _ hab, ← Matrix.mulVec_mulVec]
      exact (h1step b _).trans ih
  have hblocks : ∀ (q k : ℕ) (x : nx → ℝ),
      (kalmanClosedLoopTransition P₀ F G Θ H R (k + q * L) k *ᵥ x) ⬝ᵥ
        (filteredCov P₀ F G Θ H R (k + q * L))⁻¹ *ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R (k + q * L) k *ᵥ x) ≤
      ρ ^ q * (x ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x) := fun q k x ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : k + (q + 1) * L = (k + q * L) + L := by ring
      rw [hsplit, ← kalmanClosedLoopTransition_comp _ _ _ _ _ _
        (Nat.le_add_right k (q * L)) (Nat.le_add_right _ L), ← Matrix.mulVec_mulVec]
      have hw := hwin (k + q * L + L) (by omega)
        (kalmanClosedLoopTransition P₀ F G Θ H R (k + q * L) k *ᵥ x)
      rw [Nat.add_sub_cancel] at hw
      rw [pow_succ', mul_assoc]
      exact hw.trans (mul_le_mul_of_nonneg_left ih hρ0.le)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hUCO.1
  let lam : ℝ := ρ ^ ((2 * (L : ℝ))⁻¹)
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hρ0 _
  have hlam1 : lam < 1 := Real.rpow_lt_one hρ0.le hρ1 (inv_pos.mpr (by positivity))
  have hlam_pow : lam ^ (2 * L) = ρ := by
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, Nat.cast_mul, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  let C : ℝ := Real.sqrt (c_hi / (ρ * c_lo))
  have hC0 : 0 < C := Real.sqrt_pos.mpr (div_pos (hc_lo.trans_le hc_lohi) (mul_pos hρ0 hc_lo))
  refine ⟨C, lam, hC0, hlam0, hlam1, fun {k m} hkm x ↦ ?_⟩
  set q := (m - k) / L
  have hkq : k + q * L ≤ m := by
    have h1 := Nat.div_mul_le_self (m - k) L
    change k + ((m - k) / L) * L ≤ m
    omega
  have hm_lt : m - k < (q + 1) * L := by
    have h1 := Nat.lt_mul_div_succ (m - k) hUCO.1
    rw [Nat.mul_comm L] at h1
    exact h1
  have hVm : (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
      (filteredCov P₀ F G Θ H R m)⁻¹ *ᵥ
        (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ≤
      ρ ^ q * (x ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x) := by
    rw [← kalmanClosedLoopTransition_comp _ _ _ _ _ _ (Nat.le_add_right k (q * L)) hkq,
      ← Matrix.mulVec_mulVec]
    exact (hnonexp hkq _).trans (hblocks q k x)
  have hV_lb : (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
      (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ≤
      c_hi * ((kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
        (filteredCov P₀ F G Θ H R m)⁻¹ *ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x)) := by
    have hhi' := inv_sub_inv_psd (posDef_filteredCov F G H hP₀ hCov hF m) (hP_bnd m).2
    have hinv1 : (c_hi • (1 : Matrix nx nx ℝ))⁻¹ = c_hi⁻¹ • (1 : Matrix nx nx ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (hc_lo.trans_le hc_lohi).ne', one_smul]
    rw [hinv1] at hhi'
    have hq := hhi'.dotProduct_mulVec_nonneg (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    have hc_hi_pos : 0 < c_hi := hc_lo.trans_le hc_lohi
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hc_hi_pos), inv_mul_cancel_left₀ hc_hi_pos.ne']
    linarith only [hq]
  have hV_ub : x ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ x ≤ c_lo⁻¹ * (x ⬝ᵥ x) := by
    have hlo' := inv_sub_inv_psd (Matrix.PosDef.one.smul hc_lo) (hP_bnd k).1
    have hinv1 : (c_lo • (1 : Matrix nx nx ℝ))⁻¹ = c_lo⁻¹ • (1 : Matrix nx nx ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc_lo.ne',
        one_smul]
    rw [hinv1] at hlo'
    have hq := hlo'.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    exact hq
  have hpow_le : ρ ^ q ≤ ρ⁻¹ * (lam ^ (m - k)) ^ 2 := by
    rw [← pow_mul, ← hlam_pow, ← pow_mul]
    have hle_exp : 2 * (m - k) ≤ 2 * L * (q + 1) := by nlinarith only [hm_lt]
    have h1 : lam ^ (2 * L * (q + 1)) ≤ lam ^ (2 * (m - k)) :=
      pow_le_pow_of_le_one hlam0.le hlam1.le hle_exp
    rw [show 2 * L * (q + 1) = 2 * L + 2 * L * q by ring, pow_add] at h1
    rw [← mul_le_mul_iff_right₀ (pow_pos hlam0 (2 * L)), ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hlam0 (2 * L)).ne', one_mul, Nat.mul_comm (m - k) 2]
    exact h1
  have hsq : (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
      (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ≤
      (C * lam ^ (m - k)) ^ 2 * (x ⬝ᵥ x) := by
    have hCsq : C ^ 2 = c_hi / (ρ * c_lo) :=
      Real.sq_sqrt (div_nonneg (hc_lo.le.trans hc_lohi) (mul_nonneg hρ0.le hc_lo.le))
    have hxx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcomb : c_hi * (ρ ^ q * (c_lo⁻¹ * (x ⬝ᵥ x))) ≤ (C * lam ^ (m - k)) ^ 2 * (x ⬝ᵥ x) := by
      calc c_hi * (ρ ^ q * (c_lo⁻¹ * (x ⬝ᵥ x)))
          ≤ c_hi * ((ρ⁻¹ * (lam ^ (m - k)) ^ 2) * (c_lo⁻¹ * (x ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg (inv_nonneg.mpr hc_lo.le) hxx0)) (hc_lo.le.trans hc_lohi)
        _ = (c_hi / (ρ * c_lo) * (lam ^ (m - k)) ^ 2) * (x ⬝ᵥ x) := by ring
        _ = (C * lam ^ (m - k)) ^ 2 * (x ⬝ᵥ x) := by rw [mul_pow, hCsq]
    exact hV_lb.trans ((mul_le_mul_of_nonneg_left
      (hVm.trans (mul_le_mul_of_nonneg_left hV_ub (pow_nonneg hρ0.le q)))
      (hc_lo.le.trans hc_lohi)).trans hcomb)
  calc Real.sqrt ((kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x) ⬝ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R m k *ᵥ x))
      ≤ Real.sqrt ((C * lam ^ (m - k)) ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hsq
    _ = C * lam ^ (m - k) * Real.sqrt (x ⬝ᵥ x) := by
        rw [Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hC0.le (pow_nonneg hlam0.le _))]

private lemma sqrt_dotProduct_add_le {n : Type*} [Fintype n] (v w : n → ℝ) :
    Real.sqrt ((v + w) ⬝ᵥ (v + w)) ≤ Real.sqrt (v ⬝ᵥ v) + Real.sqrt (w ⬝ᵥ w) := by
  have hv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hvw : v ⬝ᵥ w ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (w ⬝ᵥ w) := by
    rw [← Real.sqrt_mul hv0]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs))
  have hexp : (v + w) ⬝ᵥ (v + w) = (v ⬝ᵥ v) + 2 * (v ⬝ᵥ w) + (w ⬝ᵥ w) := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w v]; ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt hv0, Real.sq_sqrt hw0]
  linarith only [hvw]

/-- **Jazwinski Theorem 7.4 (Uniform Boundedness of Kalman State Estimates)**: under UCO, UCC,
uniform bounds on the system matrices and noise covariances, and uniformly bounded inputs and
measurements, the filtered state sequence $\{\hat{x}_{m|m}\}_{m \ge 0}$ is uniformly bounded in
Euclidean norm (and hence in every coordinate). -/
theorem exists_norm_filteredState_le_of_uco_ucc [Fintype nu] (m₀ : nx → ℝ)
    {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ} {B : ℕ → Matrix nx nu ℝ}
    {u : ℕ → nu → ℝ} {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ}
    {H : ℕ → Matrix nz nx ℝ} {R : ℕ → Matrix nz nz ℝ} {z : ℕ → nz → ℝ}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂)
    {M_F M_Finv M_B M_G M_Θ M_H r₁ r₂ M_u M_z : ℝ}
    (hMF : ∀ k i j, |F k i j| ≤ M_F) (hMFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ M_Finv)
    (hMB : ∀ k i j, |B k i j| ≤ M_B) (hMG : ∀ k i j, |G k i j| ≤ M_G)
    (hMΘ : ∀ k i j, |Θ k i j| ≤ M_Θ) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hr₁ : 0 < r₁) (hR_lo : ∀ k, (R k - r₁ • (1 : Matrix nz nz ℝ)).PosSemidef)
    (hR_hi : ∀ k, (r₂ • (1 : Matrix nz nz ℝ) - R k).PosSemidef)
    (hu_bd : ∀ k, Real.sqrt (u k ⬝ᵥ u k) ≤ M_u)
    (hz_bd : ∀ k, Real.sqrt (z k ⬝ᵥ z k) ≤ M_z) :
    ∃ M_x : ℝ, 0 ≤ M_x ∧ ∀ m : ℕ,
      Real.sqrt (filteredState m₀ P₀ F B u G Θ H R z m ⬝ᵥ
        filteredState m₀ P₀ F B u G Θ H R z m) ≤ M_x := by
  obtain ⟨c_lo, c_hi, hc_lo, hc_lohi, hP_bnd⟩ :=
    exists_posDef_bounds_filteredCov hCov hP₀ hF hUCO hUCC
  have hc_hi0 : 0 ≤ c_hi := hc_lo.le.trans hc_lohi
  obtain ⟨C, lam, hC0, hlam0, hlam1, hdecay⟩ := exists_exp_decay_kalmanClosedLoopTransition
    hCov hP₀ hF hUCO hUCC hMF hMFinv hMG hMΘ hMH hr₁ hR_lo hR_hi
  set M_B' : ℝ := max M_B 0
  set M_H' : ℝ := max M_H 0
  have hMB0 : 0 ≤ M_B' := le_max_right _ _
  have hMH0 : 0 ≤ M_H' := le_max_right _ _
  have hMB' : ∀ k i j, |B k i j| ≤ M_B' := fun k i j ↦ (hMB k i j).trans (le_max_left _ _)
  have hMH' : ∀ k i j, |H k i j| ≤ M_H' := fun k i j ↦ (hMH k i j).trans (le_max_left _ _)
  have hMu0 : 0 ≤ M_u := (Real.sqrt_nonneg _).trans (hu_bd 0)
  have hMz0 : 0 ≤ M_z := (Real.sqrt_nonneg _).trans (hz_bd 0)
  have hRinv_entry : ∀ k i j, |(R k)⁻¹ i j| ≤ r₁⁻¹ := fun k i j ↦ by
    have hlo' : (r₁⁻¹ • (1 : Matrix nz nz ℝ) - (R k)⁻¹).PosSemidef := by
      have h := inv_sub_inv_psd (Matrix.PosDef.one.smul hr₁) (hR_lo k)
      have hinv1 : (r₁ • (1 : Matrix nz nz ℝ))⁻¹ = r₁⁻¹ • (1 : Matrix nz nz ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hr₁.ne',
          one_smul]
      rwa [hinv1] at h
    exact entry_abs_le_of_posSemidef_le (hCov.2.2 k).inv.posSemidef hlo' i j
  let M_K : ℝ := (Fintype.card nz : ℝ) * ((Fintype.card nx : ℝ) * c_hi * M_H') * r₁⁻¹
  let M_IB : ℝ := (Fintype.card nx : ℝ) * (1 + (Fintype.card nz : ℝ) * M_K * M_H') * M_B'
  let M_d : ℝ :=
    Real.sqrt ((Fintype.card nx : ℝ) * (Fintype.card nu : ℝ) * M_IB ^ 2) * M_u +
      Real.sqrt ((Fintype.card nx : ℝ) * (Fintype.card nz : ℝ) * M_K ^ 2) * M_z
  have hd_bd : ∀ k, Real.sqrt
      ((((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
          seqKalmanGain P₀ F G Θ H R k *ᵥ z k) ⬝ᵥ
        (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
          seqKalmanGain P₀ F G Θ H R k *ᵥ z k)) ≤ M_d := fun k ↦ by
    have hK_ent : ∀ a b, |seqKalmanGain P₀ F G Θ H R k a b| ≤ M_K := fun a b ↦ by
      rw [seqKalmanGain_eq_filteredCov_succ_mul_inv (P₀ := P₀) F G H hCov k]
      exact entry_mul_le (by positivity)
        (entry_mul_le hc_hi0
          (fun i l ↦ entry_abs_le_of_posSemidef_le (posSemidef_filteredCov F G H hCov (k + 1))
            (hP_bnd (k + 1)).2 i l)
          (fun l c ↦ show |(H k)ᵀ l c| ≤ M_H' from hMH' k c l))
        (hRinv_entry k) a b
    have hIB_ent : ∀ a b,
        |(((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) * B k) a b| ≤ M_IB :=
      fun a b ↦ entry_mul_le (by dsimp only [M_K]; positivity) (fun (i : nx) (j : nx) ↦ by
        rw [Matrix.sub_apply, Matrix.one_apply]
        have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h2 := entry_mul_le (by dsimp only [M_K]; positivity) hK_ent (hMH' k) i j
        exact (abs_sub _ _).trans (add_le_add h1 h2)) (hMB' k) a b
    have h1 : Real.sqrt ((((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k) ⬝ᵥ
        (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k)) ≤
        Real.sqrt ((Fintype.card nx : ℝ) * (Fintype.card nu : ℝ) * M_IB ^ 2) * M_u := by
      have hsq := mulVec_dotProduct_le_of_entry_le
        (by dsimp only [M_IB, M_K]; positivity) hIB_ent (u k)
      have hu_sq : u k ⬝ᵥ u k ≤ M_u ^ 2 := by
        have hnn : 0 ≤ u k ⬝ᵥ u k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu_bd k) 2
      refine (Real.sqrt_le_sqrt
        (hsq.trans (mul_le_mul_of_nonneg_left hu_sq (by positivity)))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hMu0]
    have h2 : Real.sqrt ((seqKalmanGain P₀ F G Θ H R k *ᵥ z k) ⬝ᵥ
        (seqKalmanGain P₀ F G Θ H R k *ᵥ z k)) ≤
        Real.sqrt ((Fintype.card nx : ℝ) * (Fintype.card nz : ℝ) * M_K ^ 2) * M_z := by
      have hsq := mulVec_dotProduct_le_of_entry_le (by dsimp only [M_K]; positivity) hK_ent (z k)
      have hz_sq : z k ⬝ᵥ z k ≤ M_z ^ 2 := by
        have hnn : 0 ≤ z k ⬝ᵥ z k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz_bd k) 2
      refine (Real.sqrt_le_sqrt
        (hsq.trans (mul_le_mul_of_nonneg_left hz_sq (by positivity)))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hMz0]
    exact (sqrt_dotProduct_add_le _ _).trans (add_le_add h1 h2)
  let M_x : ℝ := C * Real.sqrt (m₀ ⬝ᵥ m₀) + C * M_d / (1 - lam)
  refine ⟨M_x, by dsimp only [M_x, M_d]; positivity, fun m ↦ ?_⟩
  rw [filteredState_eq_closedLoop_sum]
  have hsum_tri : ∀ n : ℕ, Real.sqrt ((∑ k ∈ Finset.range n,
      kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ
        (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
          seqKalmanGain P₀ F G Θ H R k *ᵥ z k)) ⬝ᵥ
      (∑ k ∈ Finset.range n,
        kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ
          (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
            seqKalmanGain P₀ F G Θ H R k *ᵥ z k))) ≤
      ∑ k ∈ Finset.range n, Real.sqrt
        ((kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ
            (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
              seqKalmanGain P₀ F G Θ H R k *ᵥ z k)) ⬝ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ
            (((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
              seqKalmanGain P₀ F G Θ H R k *ᵥ z k))) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (sqrt_dotProduct_add_le _ _).trans (add_le_add ih le_rfl)
  let d_vec : ℕ → nx → ℝ := fun k ↦
    ((1 - seqKalmanGain P₀ F G Θ H R k * H k) * B k) *ᵥ u k +
      seqKalmanGain P₀ F G Θ H R k *ᵥ z k
  have hterm : ∑ k ∈ Finset.range m, Real.sqrt
      ((kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k) ⬝ᵥ
        (kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k)) ≤
      C * M_d / (1 - lam) := by
    have h1 : ∀ k ∈ Finset.range m, Real.sqrt
        ((kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k) ⬝ᵥ
          (kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k)) ≤
        C * M_d * lam ^ (m - (k + 1)) := fun k hk ↦ by
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      calc Real.sqrt ((kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k) ⬝ᵥ
              (kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k))
          ≤ C * lam ^ (m - (k + 1)) * Real.sqrt (d_vec k ⬝ᵥ d_vec k) := hdecay hkm (d_vec k)
        _ ≤ C * lam ^ (m - (k + 1)) * M_d :=
            mul_le_mul_of_nonneg_left (hd_bd k) (mul_nonneg hC0.le (pow_nonneg hlam0.le _))
        _ = C * M_d * lam ^ (m - (k + 1)) := by ring
    have hgeom : ∑ k ∈ Finset.range m, lam ^ (m - (k + 1)) ≤ (1 - lam)⁻¹ := by
      have hrev : ∑ k ∈ Finset.range m, lam ^ (m - (k + 1)) = ∑ j ∈ Finset.range m, lam ^ j :=
        (Finset.sum_congr rfl fun k _ ↦ by congr 1; omega).trans
          (Finset.sum_range_reflect (fun j ↦ lam ^ j) m)
      rw [hrev]
      exact sum_le_hasSum (Finset.range m) (fun _ _ ↦ pow_nonneg hlam0.le _)
        (hasSum_geometric_of_lt_one hlam0.le hlam1)
    calc ∑ k ∈ Finset.range m, Real.sqrt
          ((kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k) ⬝ᵥ
            (kalmanClosedLoopTransition P₀ F G Θ H R m (k + 1) *ᵥ d_vec k))
        ≤ ∑ k ∈ Finset.range m, C * M_d * lam ^ (m - (k + 1)) := Finset.sum_le_sum h1
      _ = C * M_d * ∑ k ∈ Finset.range m, lam ^ (m - (k + 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * M_d * (1 - lam)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by dsimp only [M_d]; positivity)
      _ = C * M_d / (1 - lam) := div_eq_mul_inv _ _
  have hinit : Real.sqrt ((kalmanClosedLoopTransition P₀ F G Θ H R m 0 *ᵥ m₀) ⬝ᵥ
      (kalmanClosedLoopTransition P₀ F G Θ H R m 0 *ᵥ m₀)) ≤ C * Real.sqrt (m₀ ⬝ᵥ m₀) := by
    calc Real.sqrt ((kalmanClosedLoopTransition P₀ F G Θ H R m 0 *ᵥ m₀) ⬝ᵥ
            (kalmanClosedLoopTransition P₀ F G Θ H R m 0 *ᵥ m₀))
        ≤ C * lam ^ (m - 0) * Real.sqrt (m₀ ⬝ᵥ m₀) := hdecay (Nat.zero_le m) m₀
      _ ≤ C * 1 * Real.sqrt (m₀ ⬝ᵥ m₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_one₀ hlam0.le hlam1.le) hC0.le) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt (m₀ ⬝ᵥ m₀) := by ring
  exact (sqrt_dotProduct_add_le _ _).trans (add_le_add hinit ((hsum_tri m).trans hterm))

end LyapunovAndStability

section Witnesses

/-- **Positive non-vacuity witness on `Fin 1`**: a concrete 1-dimensional Kalman filter with
non-identity dynamics, non-zero control, and bounded time-varying measurements satisfies all
hypotheses of `exists_norm_filteredState_le_of_uco_ucc` and has uniformly bounded state
estimates. -/
theorem exists_kalmanStateStability_witness :
    ∃ (m₀ : Fin 1 → ℝ) (P₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (F B G H Θ R : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (u z : ℕ → Fin 1 → ℝ),
      IsWellPosedStateSpaceCov P₀ Θ R ∧ P₀.PosDef ∧ (∀ k, IsUnit (F k)) ∧
      IsUniformlyCompletelyObservable F H R 1 1 1 ∧
      IsUniformlyCompletelyControllable F G Θ 1 1 1 ∧
      (∀ k i j, |F k i j| ≤ 1) ∧ (∀ k i j, |(F k)⁻¹ i j| ≤ 1) ∧
      (∀ k i j, |B k i j| ≤ 1) ∧ (∀ k i j, |G k i j| ≤ 1) ∧
      (∀ k i j, |Θ k i j| ≤ 1) ∧ (∀ k i j, |H k i j| ≤ 1) ∧
      (∀ k, (R k - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
        ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R k).PosSemidef) ∧
      (∀ k, Real.sqrt (u k ⬝ᵥ u k) ≤ 1) ∧ (∀ k, Real.sqrt (z k ⬝ᵥ z k) ≤ 1) ∧
      m₀ ≠ 0 ∧ (∀ k, u k ≠ 0) ∧ (∀ k, z k ≠ 0) ∧
      (∃ M_x : ℝ, 0 ≤ M_x ∧ ∀ m : ℕ,
        Real.sqrt (filteredState m₀ P₀ F B u G Θ H R z m ⬝ᵥ
          filteredState m₀ P₀ F B u G Θ H R z m) ≤ M_x) := by
  let m₀ : Fin 1 → ℝ := fun _ ↦ 1
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Θ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : ℕ → Fin 1 → ℝ := fun k _ ↦ if k % 2 = 0 then 1 else -1
  have hCov : IsWellPosedStateSpaceCov P₀ Θ R :=
    ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.PosDef.one⟩
  have hUCO : IsUniformlyCompletelyObservable F H R 1 1 1 := by
    rw [isUniformlyCompletelyObservable_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun M hM ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have hI : kalmanInfoMatrix F H R (k + 1 - 1) (k + 1) = 1 := by
      rw [kalmanInfoMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      simp [F, H, R]
    rw [hI, one_smul, sub_self]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hUCC : IsUniformlyCompletelyControllable F G Θ 1 1 1 := by
    rw [isUniformlyCompletelyControllable_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun M hM ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have hC : kalmanControlMatrix F G Θ (k + 1 - 1) (k + 1) = 1 := by
      rw [kalmanControlMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      simp [F, G, Θ]
    rw [hC, one_smul, sub_self]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have h1 : ∀ (_ : ℕ) (i j : Fin 1), |(1 : Matrix (Fin 1) (Fin 1) ℝ) i j| ≤ 1 := fun _ i j ↦ by
    fin_cases i; fin_cases j; norm_num
  have hFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ 1 := fun k i j ↦ by
    dsimp only [F]
    rw [inv_one]
    exact h1 k i j
  have hR_bnd : ∀ k, (R k - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R k).PosSemidef := fun _ ↦
    ⟨by simp [R, Matrix.PosSemidef.zero], by simp [R, Matrix.PosSemidef.zero]⟩
  have hu_bd : ∀ k, Real.sqrt (u k ⬝ᵥ u k) ≤ 1 := fun _ ↦ by simp [u, dotProduct]
  have hz_bd : ∀ k, Real.sqrt (z k ⬝ᵥ z k) ≤ 1 := fun k ↦ by
    dsimp only [z]; split_ifs <;> simp [dotProduct]
  have hm0_ne : m₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [m₀] at h0
  have hu_ne : ∀ k, u k ≠ 0 := fun k h ↦ by
    have h0 := congr_fun h 0
    norm_num [u] at h0
  have hz_ne : ∀ k, z k ≠ 0 := fun k h ↦ by
    have h0 := congr_fun h 0
    dsimp only [z] at h0
    split_ifs at h0 <;> norm_num at h0
  exact ⟨m₀, P₀, F, B, G, H, Θ, R, u, z, hCov, Matrix.PosDef.one, fun _ ↦ isUnit_one,
    hUCO, hUCC, h1, hFinv, h1, h1, h1, h1, hR_bnd, hu_bd, hz_bd, hm0_ne, hu_ne, hz_ne,
    exists_norm_filteredState_le_of_uco_ucc m₀ hCov Matrix.PosDef.one
      (fun _ ↦ isUnit_one) hUCO hUCC (M_F := 1) (M_Finv := 1) (M_B := 1) (M_G := 1)
      (M_Θ := 1) (M_H := 1) (r₁ := 1) (r₂ := 1) (M_u := 1) (M_z := 1)
      h1 hFinv h1 h1 h1 h1 zero_lt_one (fun k ↦ (hR_bnd k).1) (fun k ↦ (hR_bnd k).2)
      hu_bd hz_bd⟩

/-- **Sharpness witness on `Fin 1`**: uniform complete observability, uniform complete
controllability, and bounded measurements alone do NOT imply boundedness of the Kalman state
estimate $\hat{x}_{m|m}$ without uniform bounds on the system matrices and noise covariances:
taking $F_k = G_k = \Theta_k = I$, $B_k = 0$, $u_k = 0$, $H_k = 2^{-k} I$, $R_k = 4^{-k} I$, and
$z_k = 1$, all matrices are bounded above (`|F_k|, |F_k⁻¹|, |G_k|, |Θ_k|, |H_k| ≤ 1`,
`R_k ≼ I`), UCO and UCC hold with constants $1$ on horizon $1$, and `R_k` fails every uniform
positive lower bound `r₁ • I ≼ R_k`, yielding $\hat{x}_{k+1|k+1} \ge 2^{k-1} \to \infty$. -/
theorem exists_unbounded_filteredState_without_matrix_bounds :
    ∃ (m₀ : Fin 1 → ℝ) (P₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (F B G H Θ R : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (u z : ℕ → Fin 1 → ℝ),
      IsWellPosedStateSpaceCov P₀ Θ R ∧ P₀.PosDef ∧ (∀ k, IsUnit (F k)) ∧
      (∀ k, B k = 0) ∧ (∀ k, u k = 0) ∧
      (∀ k i j, |F k i j| ≤ 1) ∧ (∀ k i j, |(F k)⁻¹ i j| ≤ 1) ∧
      (∀ k i j, |G k i j| ≤ 1) ∧ (∀ k i j, |Θ k i j| ≤ 1) ∧
      (∀ k i j, |H k i j| ≤ 1) ∧
      (∀ k, ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R k).PosSemidef) ∧
      (∀ r₁ : ℝ, 0 < r₁ → ∃ k, ¬ (R k - r₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef) ∧
      IsUniformlyCompletelyObservable F H R 1 1 1 ∧
      IsUniformlyCompletelyControllable F G Θ 1 1 1 ∧
      (∀ k, Real.sqrt (z k ⬝ᵥ z k) ≤ 1) ∧
      ∀ C : ℝ, ∃ m : ℕ, C < Real.sqrt (filteredState m₀ P₀ F B u G Θ H R z m ⬝ᵥ
        filteredState m₀ P₀ F B u G Θ H R z m) := by
  let m₀ : Fin 1 → ℝ := fun _ ↦ 0
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ ((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Θ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ ((1 / 4 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let z : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hR_pd : ∀ k, (R k).PosDef := fun k ↦
    Matrix.PosDef.one.smul (pow_pos (by norm_num) k)
  have hCov : IsWellPosedStateSpaceCov P₀ Θ R :=
    ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one, hR_pd⟩
  have h1 : ∀ (_ : ℕ) (i j : Fin 1), |(1 : Matrix (Fin 1) (Fin 1) ℝ) i j| ≤ 1 := fun _ i j ↦ by
    fin_cases i; fin_cases j; norm_num
  have hFinv : ∀ k i j, |(F k)⁻¹ i j| ≤ 1 := fun k i j ↦ by
    dsimp only [F]; rw [inv_one]; exact h1 k i j
  have hH_bd : ∀ k i j, |H k i j| ≤ 1 := fun k i j ↦ by
    fin_cases i; fin_cases j; dsimp only [H]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) k)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hR_ub : ∀ k, ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R k).PosSemidef := fun k ↦ by
    have heq : (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R k =
        (1 - (1 / 4 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by dsimp only [R]; rw [sub_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have hR_no_lb : ∀ r₁ : ℝ, 0 < r₁ →
      ∃ k, ¬ (R k - r₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := fun r₁ hr₁ ↦ by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r₁⁻¹ (by norm_num : (1 : ℝ) < 4)
    refine ⟨k, fun hpsd ↦ ?_⟩
    have hd := hpsd.diag_nonneg (i := (0 : Fin 1))
    dsimp only [R] at hd
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_nonneg] at hd
    have hlt : (1 / 4 : ℝ) ^ k < r₁ := by
      rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos (by norm_num) k) hr₁]; exact hk
    linarith only [hd, hlt]
  have hR_inv : ∀ k, (R k)⁻¹ = ((4 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    apply Matrix.inv_eq_right_inv
    dsimp only [R]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← mul_pow]
    norm_num
  have hHRH : ∀ k, (H k)ᵀ * (R k)⁻¹ * H k = 1 := fun k ↦ by
    dsimp only [H]; rw [hR_inv k]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    have hsc : ((1 / 2 : ℝ) ^ k) * ((4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k)) = 1 := by
      calc ((1 / 2 : ℝ) ^ k) * ((4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k))
          = ((1 / 2 : ℝ) * 4 * (1 / 2 : ℝ)) ^ k := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by norm_num
    rw [hsc, one_smul]
  have hUCO : IsUniformlyCompletelyObservable F H R 1 1 1 := by
    rw [isUniformlyCompletelyObservable_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun M hM ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have hI : kalmanInfoMatrix F H R (k + 1 - 1) (k + 1) = 1 := by
      rw [kalmanInfoMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
        Finset.Ico_self, Finset.sum_empty, zero_add, kalmanTransition_self, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, hHRH]
    rw [hI, one_smul, sub_self]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hUCC : IsUniformlyCompletelyControllable F G Θ 1 1 1 := by
    rw [isUniformlyCompletelyControllable_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun M hM ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have hC : kalmanControlMatrix F G Θ (k + 1 - 1) (k + 1) = 1 := by
      rw [kalmanControlMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      simp [F, G, Θ]
    rw [hC, one_smul, sub_self]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hP_val : ∀ k, ∃ p : ℝ, 1 / 2 ≤ p ∧ p ≤ 1 ∧
      filteredCov P₀ F G Θ H R k = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    induction k with
    | zero => exact ⟨1, by norm_num, le_rfl, by simp [P₀]⟩
    | succ k ih =>
      obtain ⟨p, hp1, hp2, hPk⟩ := ih
      have hp2_pos : 0 < p + 2 := by linarith only [hp1]
      refine ⟨(p + 1) / (p + 2), by rw [le_div_iff₀ hp2_pos]; linarith only [hp1],
        by rw [div_le_iff₀ hp2_pos]; linarith only [hp2], ?_⟩
      have hPpred : predictedCov P₀ F G Θ H R k = (p + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp [predictedCov_apply, kalmanTimeUpdateCov_def, F, G, Θ, hPk, add_smul]
      have hPpred_pd : (predictedCov P₀ F G Θ H R k).PosDef := by
        rw [hPpred]; exact Matrix.PosDef.one.smul (by linarith only [hp1])
      rw [filteredCov_succ_eq_inv_precision hCov hPpred_pd, hPpred, hHRH]
      apply Matrix.inv_eq_right_inv
      have h1 : ((p + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          (p + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ (by linarith only [hp1]), one_smul]
      rw [h1]
      conv_lhs =>
        arg 1; arg 2
        rw [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
      rw [← add_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      have hsc : ((p + 1)⁻¹ + 1) * ((p + 1) / (p + 2)) = 1 := by
        field_simp [show p + 1 ≠ 0 by linarith only [hp1], hp2_pos.ne']
        ring
      rw [hsc, one_smul]
  have hK_step : ∀ (k : ℕ) (p : ℝ),
      filteredCov P₀ F G Θ H R (k + 1) = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) →
      seqKalmanGain P₀ F G Θ H R k = (p * (2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        seqKalmanGain P₀ F G Θ H R k * H k = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro k p hPk1
    have hK : seqKalmanGain P₀ F G Θ H R k =
        (p * (2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [seqKalmanGain_eq_filteredCov_succ_mul_inv (P₀ := P₀) F G H hCov k, hPk1, hR_inv k]
      dsimp only [H]
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      congr 1
      calc (4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * p)
          = p * ((1 / 2 : ℝ) * 4) ^ k := by rw [mul_pow]; ring
        _ = p * (2 : ℝ) ^ k := by norm_num
    refine ⟨hK, ?_⟩
    rw [hK]; dsimp only [H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    calc (1 / 2 : ℝ) ^ k * (p * (2 : ℝ) ^ k)
        = p * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_pow]; ring
      _ = p := by norm_num
  have hx_nonneg : ∀ k, 0 ≤ filteredState m₀ P₀ F B u G Θ H R z k 0 := fun k ↦ by
    induction k with
    | zero => simp [m₀]
    | succ k ih =>
      obtain ⟨p, hp1, hp2, hPk1⟩ := hP_val (k + 1)
      obtain ⟨hK, hKH⟩ := hK_step k p hPk1
      rw [filteredState_succ_eq_closedLoop, kalmanClosedLoopStep_def, hKH, hK]
      simp only [F, B, u, z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, Matrix.one_apply_eq]
      have h1 : 0 ≤ (1 - p) * filteredState m₀ P₀ F B u G Θ H R z k 0 :=
        mul_nonneg (by linarith only [hp2]) ih
      have h2 : 0 ≤ p * (2 : ℝ) ^ k := by positivity
      linarith only [h1, h2]
  have hx_growth : ∀ k, (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤
      filteredState m₀ P₀ F B u G Θ H R z (k + 1) 0 := fun k ↦ by
    obtain ⟨p, hp1, hp2, hPk1⟩ := hP_val (k + 1)
    obtain ⟨hK, hKH⟩ := hK_step k p hPk1
    rw [filteredState_succ_eq_closedLoop, kalmanClosedLoopStep_def, hKH, hK]
    simp only [F, B, u, z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, Matrix.one_apply_eq]
    have h1 : 0 ≤ (1 - p) * filteredState m₀ P₀ F B u G Θ H R z k 0 :=
      mul_nonneg (by linarith only [hp2]) (hx_nonneg k)
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ p * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hp1 (pow_nonneg (by norm_num) k)
    linarith only [h1, h2]
  refine ⟨m₀, P₀, F, B, G, H, Θ, R, u, z, hCov, Matrix.PosDef.one, fun _ ↦ isUnit_one,
    fun _ ↦ rfl, fun _ ↦ rfl, h1, hFinv, h1, h1, hH_bd, hR_ub, hR_no_lb,
    hUCO, hUCC, fun _ ↦ by simp [z, dotProduct], fun C ↦ ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 0 * 2 + 1) one_lt_two
  refine ⟨k + 1, ?_⟩
  have hval := hx_growth k
  have hsqrt : Real.sqrt (filteredState m₀ P₀ F B u G Θ H R z (k + 1) ⬝ᵥ
      filteredState m₀ P₀ F B u G Θ H R z (k + 1)) =
      filteredState m₀ P₀ F B u G Θ H R z (k + 1) 0 := by
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, ← sq]
    exact Real.sqrt_sq (hx_nonneg (k + 1))
  rw [hsqrt]
  linarith only [hk, hval, le_max_left C 0, le_max_right C 0]

end Witnesses

end ProbabilityTheory
