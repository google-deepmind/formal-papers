module

public import PaperLib.Optimization.Control.TimeVaryingLQG

import PaperLib.Optimization.Control.TimeVaryingLQR
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Orthogonal Kalman Estimation and Separation Principle for Time-Varying Gaussian LQG

Elementary, axiom-free formalization of pathwise disturbed LQR completion of squares, orthogonal
$L^2$ Kalman state estimation over arbitrary positive semidefinite (possibly singular) disturbance
covariances, and the stochastic separation decomposition of expected finite-horizon quadratic cost.

## Main declarations

- `Optimization.lqgRiccatiMatrix`, `Optimization.lqgStateFeedbackGain`,
  `Optimization.lqgControlHessian`, `Optimization.posDef_lqgControlHessian`.
- `Optimization.tvStateRollout_eq_ctrl_add_noise`, `Optimization.tvStateRollout_noise_eq_batch`,
  `Optimization.tvStateRollout_ctrl_eq_batch`, `Optimization.lqgNoiseState`,
  `Optimization.lqgNoiseState_def`, `Optimization.lqgNoiseObs`, `Optimization.lqgNoiseObs_def`,
  `Optimization.lqgNoiseObsPrefix`, `Optimization.lqgNoiseObsPrefix_apply`.
- `Optimization.exists_kalmanEstimator_of_gaussian`, `Optimization.lqgBaselineCost`,
  `Optimization.expectedQuadraticCost_eq_baseline_add_feedback`,
  `Optimization.exists_gaussianLQG_separation_fin_one_witness`.

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Optimization

/-! ### Section 1: Pathwise disturbed LQR completion of squares -/

section DisturbedLQR

private def natExtendZero {T : ℕ} {α β : Type*} (M : Fin T → Matrix α β ℝ) (k : ℕ) :
    Matrix α β ℝ :=
  if hk : k < T then M ⟨k, hk⟩ else 0

private def natExtendOne {T : ℕ} {α : Type*} [DecidableEq α] (M : Fin T → Matrix α α ℝ)
    (k : ℕ) : Matrix α α ℝ :=
  if hk : k < T then M ⟨k, hk⟩ else 1

/-- Backward time-varying LQR Riccati value matrix $S_k$ over horizon $T$. -/
noncomputable def lqgRiccatiMatrix {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    Matrix n n ℝ :=
  Matrix.ltvRiccatiValue (natExtendZero A) (natExtendZero B) (natExtendZero Q)
    (natExtendOne R) P T k

private lemma lqgRiccatiMatrix_self {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqgRiccatiMatrix A B Q R P T = P :=
  Matrix.ltvRiccatiValue_self _ _ _ _ _ le_rfl

private lemma lqgRiccatiMatrix_lt {T : ℕ} {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) (t : Fin T) :
    lqgRiccatiMatrix A B Q R P t.val =
      Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqgRiccatiMatrix A B Q R P (t.val + 1)) := by
  simpa [lqgRiccatiMatrix, natExtendZero, natExtendOne, t.isLt] using
    Matrix.ltvRiccatiValue_lt (natExtendZero A) (natExtendZero B) (natExtendZero Q)
      (natExtendOne R) P t.isLt

private lemma posSemidef_lqgRiccatiMatrix {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (k : ℕ) :
    (lqgRiccatiMatrix A B Q R P k).PosSemidef := by
  refine Matrix.posSemidef_ltvRiccatiValue _ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_) hP k
  · by_cases hj : j < T <;> simp [natExtendZero, hj, hQ, Matrix.PosSemidef.zero]
  · by_cases hj : j < T <;> simp [natExtendOne, hj, hR, Matrix.PosDef.one]

/-- Stage-$t$ LQR state-feedback gain $K^{\mathrm{LQR}}_t = (R_t + B_t^\top S_{t+1} B_t)^{-1}
B_t^\top S_{t+1} A_t$. -/
noncomputable def lqgStateFeedbackGain {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) (t : Fin T) :
    Matrix m n ℝ :=
  Matrix.lqrGain (A t) (B t) (R t) (lqgRiccatiMatrix A B Q R P (t.val + 1))

/-- Stage-$t$ LQR control Hessian $R_t + B_t^\top S_{t+1} B_t$. -/
noncomputable def lqgControlHessian {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ) (P : Matrix n n ℝ) (t : Fin T) :
    Matrix m m ℝ :=
  Matrix.lqrControlHessian (B t) (R t) (lqgRiccatiMatrix A B Q R P (t.val + 1))

/-- Positive definiteness of `lqgControlHessian` when $P \succeq 0$, $Q_t \succeq 0$, and
$R_t \succ 0$. -/
theorem posDef_lqgControlHessian {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (t : Fin T) :
    (lqgControlHessian A B Q R P t).PosDef :=
  Matrix.posDef_lqrControlHessian (B t) (hR t) (posSemidef_lqgRiccatiMatrix A B hP hQ hR
      (t.val + 1))

private lemma isSymm_lqgControlHessian {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (t : Fin T) :
    (lqgControlHessian A B Q R P t).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_lqgControlHessian A B hP hQ hR t).isHermitian

private lemma symm_add_dotProduct_mulVec_add {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (a b : n → ℝ) :
    (a + b) ⬝ᵥ (S *ᵥ (a + b)) =
      a ⬝ᵥ (S *ᵥ a) + 2 * (a ⬝ᵥ (S *ᵥ b)) + b ⬝ᵥ (S *ᵥ b) := by
  have hcomm : b ⬝ᵥ (S *ᵥ a) = a ⬝ᵥ (S *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hS.eq]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcomm]
  ring

private lemma sum_fin_telescope {T : ℕ} (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin T, (f t.castSucc - f t.succ)) = f 0 - f (Fin.last T) := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Fin.sum_univ_castSucc]
      have h := ih (fun k ↦ f k.castSucc)
      have heq : (∑ i : Fin T, (f i.castSucc.castSucc - f i.castSucc.succ)) =
          ∑ i : Fin T, (f i.castSucc.castSucc - f i.succ.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
      rw [heq, h, Fin.castSucc_zero, Fin.succ_last]
      ring

private lemma quadraticTrajectoryCost_eq_disturbed_completion_of_squares
    {T : ℕ} {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) :
    let x := tvStateRollout A B x₀ u v
    quadraticTrajectoryCost P Q R x u =
      x₀ ⬝ᵥ (lqgRiccatiMatrix A B Q R P 0 *ᵥ x₀) +
        ∑ t : Fin T, v t ⬝ᵥ (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ v t) +
        2 * ∑ t : Fin T, (A t *ᵥ x t.castSucc + B t *ᵥ u t) ⬝ᵥ
          (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ v t) +
        ∑ t : Fin T,
          (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc) ⬝ᵥ
            (lqgControlHessian A B Q R P t *ᵥ
              (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc)) := by
  dsimp only
  set x := tvStateRollout A B x₀ u v with hx_def
  let S := lqgRiccatiMatrix A B Q R P
  have hstep : ∀ t : Fin T,
      x t.castSucc ⬝ᵥ (Q t *ᵥ x t.castSucc) + u t ⬝ᵥ (R t *ᵥ u t) =
        (x t.castSucc ⬝ᵥ (S t.val *ᵥ x t.castSucc) - x t.succ ⬝ᵥ (S (t.val + 1) *ᵥ x t.succ)) +
          v t ⬝ᵥ (S (t.val + 1) *ᵥ v t) +
          2 * ((A t *ᵥ x t.castSucc + B t *ᵥ u t) ⬝ᵥ (S (t.val + 1) *ᵥ v t)) +
          (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc) ⬝ᵥ
            (lqgControlHessian A B Q R P t *ᵥ
              (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc)) := by
    intro t
    have hS_psd := posSemidef_lqgRiccatiMatrix A B hP hQ hR (t.val + 1)
    have hS_sym : (S (t.val + 1)).IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
    have hcomp := Matrix.lqr_step_completion_of_squares (A t) (B t) (Q t) (hR t) hS_psd
      (x t.castSucc) (u t)
    have hexp : x t.succ ⬝ᵥ (S (t.val + 1) *ᵥ x t.succ) =
        (A t *ᵥ x t.castSucc + B t *ᵥ u t) ⬝ᵥ
          (S (t.val + 1) *ᵥ (A t *ᵥ x t.castSucc + B t *ᵥ u t)) +
          2 * ((A t *ᵥ x t.castSucc + B t *ᵥ u t) ⬝ᵥ (S (t.val + 1) *ᵥ v t)) +
          v t ⬝ᵥ (S (t.val + 1) *ᵥ v t) := by
      have hx_succ : x t.succ = A t *ᵥ x t.castSucc + B t *ᵥ u t + v t := by
        rw [hx_def, tvStateRollout_succ]
      rw [hx_succ, symm_add_dotProduct_mulVec_add hS_sym]
    have hSt := lqgRiccatiMatrix_lt A B Q R P t
    have hgain : Matrix.lqrGain (A t) (B t) (R t) (lqgRiccatiMatrix A B Q R P (t.val + 1)) =
        lqgStateFeedbackGain A B Q R P t := rfl
    have hhess : Matrix.lqrControlHessian (B t) (R t) (lqgRiccatiMatrix A B Q R P (t.val + 1)) =
        lqgControlHessian A B Q R P t := rfl
    rw [hgain, hhess, ← hSt] at hcomp
    dsimp only [S] at hexp ⊢
    linarith
  have hsum :
      (∑ t : Fin T, (x t.castSucc ⬝ᵥ (Q t *ᵥ x t.castSucc) + u t ⬝ᵥ (R t *ᵥ u t))) =
        (∑ t : Fin T,
          (x t.castSucc ⬝ᵥ (S t.val *ᵥ x t.castSucc) - x t.succ ⬝ᵥ (S (t.val + 1) *ᵥ x t.succ))) +
          (∑ t : Fin T, v t ⬝ᵥ (S (t.val + 1) *ᵥ v t)) +
          2 * (∑ t : Fin T, (A t *ᵥ x t.castSucc + B t *ᵥ u t) ⬝ᵥ (S (t.val + 1) *ᵥ v t)) +
          ∑ t : Fin T, (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc) ⬝ᵥ
            (lqgControlHessian A B Q R P t *ᵥ
              (u t + lqgStateFeedbackGain A B Q R P t *ᵥ x t.castSucc)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ hstep t
  have htele :
      (∑ t : Fin T,
          (x t.castSucc ⬝ᵥ (S t.val *ᵥ x t.castSucc) - x t.succ ⬝ᵥ (S (t.val + 1) *ᵥ x t.succ))) =
        x 0 ⬝ᵥ (S 0 *ᵥ x 0) - x (Fin.last T) ⬝ᵥ (S T *ᵥ x (Fin.last T)) := by
    simpa [Fin.val_castSucc, Fin.val_succ] using
      sum_fin_telescope (fun k : Fin (T + 1) ↦ x k ⬝ᵥ (S k.val *ᵥ x k))
  have hx0 : x 0 = x₀ := by rw [hx_def, tvStateRollout_zero]
  rw [quadraticTrajectoryCost_def, hsum, htele, hx0]
  dsimp only [S]
  rw [lqgRiccatiMatrix_self A B Q R P]
  ring

/-- Superposition decomposition of `tvStateRollout` into control-driven state and
disturbance-driven state. -/
theorem tvStateRollout_eq_ctrl_add_noise {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) (t : Fin (T + 1)) :
    tvStateRollout A B x₀ u v t =
      tvStateRollout A B 0 u 0 t + tvStateRollout A B x₀ 0 v t := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => simp [show (⟨0, hk⟩ : Fin (T + 1)) = 0 from Fin.ext rfl]
  | succ k ih =>
      let s : Fin T := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
      have hs : (⟨k + 1, hk⟩ : Fin (T + 1)) = s.succ := Fin.ext rfl
      have hc : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (T + 1)) = s.castSucc := Fin.ext rfl
      have ih' := ih (Nat.lt_of_succ_lt hk)
      rw [hc] at ih'
      rw [hs, tvStateRollout_succ, tvStateRollout_succ, tvStateRollout_succ, ih', Matrix.mulVec_add]
      simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero]
      abel

private lemma tvStateRollout_eq_sum_lt {T : ℕ} {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) (k : ℕ) (hk : k ≤ T) :
    tvStateRollout A B x₀ u v ⟨k, Nat.lt_succ_of_le hk⟩ =
      stateTransitionProd A 0 k *ᵥ x₀ +
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
          stateTransitionProd A (s.val + 1) k *ᵥ (B s *ᵥ u s + v s) := by
  induction k with
  | zero => simp [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = 0 from Fin.ext rfl]
  | succ k ih =>
      let s0 : Fin T := ⟨k, hk⟩
      have hs : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = s0.succ := Fin.ext rfl
      have hc : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (T + 1)) = s0.castSucc :=
        Fin.ext rfl
      rw [hs, tvStateRollout_succ, ← hc, ih (Nat.le_of_succ_le hk), Matrix.mulVec_add,
        Matrix.mulVec_sum, Matrix.mulVec_mulVec,
        ← stateTransitionProd_succ_of_le A (Nat.zero_le k) hk]
      have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.val < k + 1) =
          insert s0 (Finset.univ.filter (fun s : Fin T ↦ s.val < k)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, s0]; omega
      rw [hfilt, Finset.sum_insert (by simp [s0]), stateTransitionProd_self, Matrix.one_mulVec]
      have hsum : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
            A s0 *ᵥ (stateTransitionProd A (s.val + 1) k *ᵥ (B s *ᵥ u s + v s)) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
            stateTransitionProd A (s.val + 1) (k + 1) *ᵥ (B s *ᵥ u s + v s) := by
        refine Finset.sum_congr rfl fun s hs' ↦ ?_
        rw [Matrix.mulVec_mulVec, ← stateTransitionProd_succ_of_le A (by simp at hs'; omega) hk]
      rw [hsum]; abel

/-- Batch matrix formula for the noise-driven state rollout `tvStateRollout A B x₀ 0 v`. -/
theorem tvStateRollout_noise_eq_batch {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (t : Fin (T + 1)) (i : n) :
    tvStateRollout A B x₀ 0 v t i =
      (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) (t, i) := by
  have ht := congrFun (tvStateRollout_eq_sum_lt A B x₀ 0 v t.val (Nat.le_of_lt_succ t.isLt)) i
  simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add, Pi.add_apply, Matrix.mulVec, dotProduct,
    batchStateMatrix_apply, batchProcessMatrix_apply, Fintype.sum_prod_type] at ht ⊢
  rw [ht, Finset.sum_apply, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hst : s.val < t.val <;> simp [hst, Matrix.mulVec, dotProduct]

/-- Batch matrix formula for the control-driven state rollout `tvStateRollout A B 0 u 0`. -/
theorem tvStateRollout_ctrl_eq_batch {T : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (u : Fin T → m → ℝ) (t : Fin (T + 1)) (i : n) :
    tvStateRollout A B 0 u 0 t i =
      (batchInputMatrix A B *ᵥ packStepVec u) (t, i) := by
  have ht := congrFun (tvStateRollout_eq_sum_lt A B 0 u 0 t.val (Nat.le_of_lt_succ t.isLt)) i
  simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, zero_add] at ht
  rw [ht, Finset.sum_apply, Finset.sum_filter, batchInputMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    batchProcessMatrix_apply, batchInputBlockMatrix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hst : s.val < t.val
  · simp only [hst, ↓reduceIte]
    have h1 : ∀ r : m, (∑ q : Fin T, ∑ j : n,
          (if q.val < t.val then stateTransitionProd A (q.val + 1) t.val i j else 0) *
            (if q = s then B q j r else 0)) =
        ∑ j : n, stateTransitionProd A (s.val + 1) t.val i j * B s j r := fun r ↦ by
      rw [Finset.sum_eq_single s
        (fun q _ hqs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hqs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hst]
    simp_rw [h1, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [hst, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_left ?_ _
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hqs : q = s <;> [subst hqs; skip] <;> simp_all

/-- Disturbance-driven state vector $x^{\mathrm{noise}} = L x_0 + G_{\mathrm{proc}} v$. -/
def lqgNoiseState {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) (v : Fin T → n → ℝ) :
    Fin (T + 1) × n → ℝ :=
  batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v

/-- Definitional formula for `lqgNoiseState`. -/
theorem lqgNoiseState_def {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (x₀ : n → ℝ) (v : Fin T → n → ℝ) :
    lqgNoiseState A x₀ v = batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v := by
  rw [lqgNoiseState]

/-- Noise-induced observation vector $\eta = C_{\mathrm{batch}} x^{\mathrm{noise}} + w$. -/
def lqgNoiseObs {T : ℕ} {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    Fin T × p → ℝ :=
  batchObsMatrix C *ᵥ lqgNoiseState A x₀ v + packStepVec w

/-- Definitional formula for `lqgNoiseObs`. -/
theorem lqgNoiseObs_def {T : ℕ} {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    lqgNoiseObs A C x₀ v w =
      batchObsMatrix C *ᵥ lqgNoiseState A x₀ v + packStepVec w := by
  rw [lqgNoiseObs]

/-- Prefix truncation $\eta_{\le t}$ of the noise-induced observation vector up to time `t`. -/
def lqgNoiseObsPrefix {T : ℕ} {p : Type*} (t : Fin T) (η : Fin T × p → ℝ) :
    Fin (t + 1) × p → ℝ :=
  fun r ↦ η (⟨r.1.val, by omega⟩, r.2)

/-- Pointwise evaluation of `lqgNoiseObsPrefix`. -/
@[simp, grind =] lemma lqgNoiseObsPrefix_apply {T : ℕ} {p : Type*} (t : Fin T)
    (η : Fin T × p → ℝ) (r : Fin (t + 1) × p) :
    lqgNoiseObsPrefix t η r = η (⟨r.1.val, by omega⟩, r.2) := by
  rw [lqgNoiseObsPrefix]

end DisturbedLQR

/-! ### Section 2: Second-moment bounds and cross-term vanishing -/

section SecondMomentsAndCrossTerms

private lemma posDef_spectral_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ι → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (S *ᵥ z) := by
  classical
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hS.eigenvalues_pos i, ?_⟩
  intro z
  let U : Matrix ι ι ℝ := hS.1.eigenvectorUnitary
  have hUDU : (U * Matrix.diagonal (fun i ↦ hS.1.eigenvalues i - c) * Uᴴ).PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))).mul_mul_conjTranspose_same U
  have hdiag : Matrix.diagonal (fun i ↦ hS.1.eigenvalues i - c) =
      Matrix.diagonal hS.1.eigenvalues - c • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec0 := hS.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec0
  have hfn : (RCLike.ofReal ∘ hS.1.eigenvalues : ι → ℝ) = hS.1.eigenvalues := rfl
  have hspec : S = U * Matrix.diagonal hS.1.eigenvalues * Uᴴ := by
    change S = U * Matrix.diagonal (RCLike.ofReal ∘ hS.1.eigenvalues) * Uᴴ at hspec0
    rwa [hfn] at hspec0
  have hU : U * Uᴴ = (1 : Matrix ι ι ℝ) := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
  have heq : U * Matrix.diagonal (fun i ↦ hS.1.eigenvalues i - c) * Uᴴ =
      S - c • (1 : Matrix ι ι ℝ) := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU]
  rw [heq] at hUDU
  have hnonneg : 0 ≤ z ⬝ᵥ ((S - c • (1 : Matrix ι ι ℝ)) *ᵥ z) := by
    simpa only [star_trivial] using hUDU.dotProduct_mulVec_nonneg z
  rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hnonneg

private noncomputable def euclidCoordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

private lemma measurable_ofLp {ι : Type*} [Finite ι] :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) :=
  measurable_pi_iff.mpr fun i ↦ (euclidCoordCLM i).continuous.measurable

private lemma measurable_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (M : Matrix ι κ ℝ) {f : Ω → κ → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ M *ᵥ f ω) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hf)

private lemma memLp_coord_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X μ) (i : ι) :
    MemLp (fun ω ↦ (X ω).ofLp i) 2 μ :=
  have := Fintype.ofFinite ι
  (euclidCoordCLM i).comp_memLp' hX.memLp_two

private lemma integral_coord_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X μ)
    (hzero : ∫ ω, X ω ∂μ = 0) (i : ι) :
    ∫ ω, (X ω).ofLp i ∂μ = 0 := by
  simpa [euclidCoordCLM, hzero] using (euclidCoordCLM i).integral_comp_comm hX.integrable

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      have hadd : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = f i + fun ω ↦ ∑ j ∈ s, f j ω := by
        funext ω; simp [Finset.sum_insert hi]
      rw [hadd]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma memLp_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} (M : Matrix ι κ ℝ) {f : Ω → κ → ℝ}
    (hf : ∀ j, MemLp (fun ω ↦ f ω j) 2 μ) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ f ω) i) 2 μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finset_sum_fun fun j _ ↦ (hf j).const_mul _

private lemma integrable_and_integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hi_int := hf i (Finset.mem_insert_self i s)
      have hadd := hi_int.add hsum_int
      have hfun : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = fun ω ↦ f i ω + ∑ j ∈ s, f j ω := by
        funext ω; exact Finset.sum_insert hi
      rw [hfun]
      exact ⟨hadd, by rw [integral_add hi_int hsum_int, Finset.sum_insert hi, hsum_eq]⟩

private lemma integrable_add₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

private lemma integral_add₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, (f ω + g ω) ∂μ = (∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ :=
  integral_add hf hg

private lemma memLp_and_integral_mulVec_eq_zero {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] {μ : Measure Ω} [IsProbabilityMeasure μ] (M : Matrix ι κ ℝ) {f : Ω → κ → ℝ}
    (hf : ∀ j, MemLp (fun ω ↦ f ω j) 2 μ) (hf0 : ∀ j, ∫ ω, f ω j ∂μ = 0) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ f ω) i) 2 μ ∧ ∫ ω, (M *ᵥ f ω) i ∂μ = 0 := by
  refine ⟨memLp_mulVec_coord M hf i, ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [(integrable_and_integral_finset_sum_fun Finset.univ
    (f := fun j ω ↦ M i j * f ω j)
    fun j _ ↦ ((hf j).const_mul (M i j)).integrable (by simp)).2]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hf0 j, mul_zero]

private lemma integrable_quadForm_of_memLp {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} (M : Matrix ι κ ℝ)
    {f : Ω → ι → ℝ} {g : Ω → κ → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct]]
  exact (integrable_and_integral_finset_sum_fun Finset.univ
    (f := fun i ω ↦ f ω i * (M *ᵥ g ω) i)
    fun i _ ↦ (hf i).integrable_mul (memLp_mulVec_coord M hg i)).1

private lemma memLp_closedLoopTraj_of_expectedQuadraticCostENNReal_ne_top
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Finite p] [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t))
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀m : Measurable x₀) (hvm : ∀ t, Measurable (v t)) (hwm : ∀ t, Measurable (w t))
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ)
    (hfin : expectedQuadraticCostENNReal μ P Q R A B C π
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≠ ⊤) :
    let traj := fun ω ↦ closedLoopTraj A B C π
      (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)
    (∀ (t : Fin (T + 1)) (i : n), MemLp (fun ω ↦ (traj ω).1 t i) 2 μ) ∧
      (∀ (t : Fin T) (i : m), MemLp (fun ω ↦ (traj ω).2.1 t i) 2 μ) ∧
      (∀ (t : Fin T) (j : p), MemLp (fun ω ↦ (traj ω).2.2 t j) 2 μ) := by
  classical
  have := Fintype.ofFinite p
  intro traj
  have htraj_meas : Measurable traj := measurable_closedLoopTraj A B C hπ
    (measurable_ofLp.comp hx₀m) (fun t ↦ measurable_ofLp.comp (hvm t))
    (fun t ↦ measurable_ofLp.comp (hwm t))
  have hR_psd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hint := integrable_quadraticTrajectoryCost_of_expectedQuadraticCostENNReal_ne_top
    A B C hπ (measurable_ofLp.comp hx₀m) (fun t ↦ measurable_ofLp.comp (hvm t))
    (fun t ↦ measurable_ofLp.comp (hwm t)) hP hQ hR_psd hfin
  have hu_mem : ∀ (t : Fin T) (i : m), MemLp (fun ω ↦ (traj ω).2.1 t i) 2 μ := by
    intro t i
    have : Nonempty m := ⟨i⟩
    obtain ⟨c, hc, hR_lb⟩ := posDef_spectral_lower_bound (hR t)
    have hcoord_m : Measurable (fun ω ↦ (traj ω).2.1 t i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply t).comp htraj_meas.snd.fst)
    have hbound : ∀ ω, ‖((traj ω).2.1 t i) ^ 2‖ ≤
        c⁻¹ * quadraticTrajectoryCost P Q R (traj ω).1 (traj ω).2.1 := fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hc]
      have hi_le : ((traj ω).2.1 t i) ^ 2 ≤ (traj ω).2.1 t ⬝ᵥ (traj ω).2.1 t := by
        simp only [dotProduct, ← sq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hRt_le : (traj ω).2.1 t ⬝ᵥ (R t *ᵥ (traj ω).2.1 t) ≤
          quadraticTrajectoryCost P Q R (traj ω).1 (traj ω).2.1 := by
        rw [quadraticTrajectoryCost_def]
        have hq0 : 0 ≤ (traj ω).1 t.castSucc ⬝ᵥ (Q t *ᵥ (traj ω).1 t.castSucc) := by
          simpa only [star_trivial] using (hQ t).dotProduct_mulVec_nonneg _
        have hp0 : 0 ≤ (traj ω).1 (Fin.last T) ⬝ᵥ (P *ᵥ (traj ω).1 (Fin.last T)) := by
          simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
        have hle_sum := Finset.single_le_sum (f := fun s ↦
            (traj ω).1 s.castSucc ⬝ᵥ (Q s *ᵥ (traj ω).1 s.castSucc) +
            (traj ω).2.1 s ⬝ᵥ (R s *ᵥ (traj ω).2.1 s))
          (fun s _ ↦ add_nonneg
            (by simpa only [star_trivial] using (hQ s).dotProduct_mulVec_nonneg _)
            (by simpa only [star_trivial] using (hR_psd s).dotProduct_mulVec_nonneg _))
          (Finset.mem_univ t)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hi_le hc.le) (le_trans (hR_lb _) hRt_le)
    exact (memLp_two_iff_integrable_sq hcoord_m.aestronglyMeasurable).mpr
      ((hint.const_mul c⁻¹).mono' (hcoord_m.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall hbound))
  have hx_mem : ∀ (t : Fin (T + 1)) (i : n), MemLp (fun ω ↦ (traj ω).1 t i) 2 μ := by
    suffices h : ∀ (k : ℕ) (hk : k ≤ T) (i : n),
        MemLp (fun ω ↦ (traj ω).1 ⟨k, Nat.lt_succ_of_le hk⟩ i) 2 μ from
      fun ⟨k, hk⟩ i ↦ h k (Nat.le_of_lt_succ hk) i
    intro k
    induction k with
    | zero =>
        intro hk i
        simp_rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = 0 from Fin.ext rfl,
          traj, closedLoopTraj_zero]
        exact memLp_coord_of_hasGaussianLaw hx₀g i
    | succ k ih =>
        intro hk i
        let s : Fin T := ⟨k, hk⟩
        have hih : ∀ j, MemLp (fun ω ↦ (traj ω).1 s.castSucc j) 2 μ := fun j ↦ by
          simpa [show (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (T + 1)) = s.castSucc
            from Fin.ext rfl] using ih (Nat.le_of_succ_le hk) j
        have hfun : (fun ω ↦ (traj ω).1 ⟨k + 1, Nat.lt_succ_of_le hk⟩ i) = fun ω ↦
            (A s *ᵥ (traj ω).1 s.castSucc) i + (B s *ᵥ (traj ω).2.1 s) i + (v s ω).ofLp i := by
          funext ω; change (traj ω).1 s.succ i = _; rw [closedLoopTraj_succ]; rfl
        rw [hfun]
        exact ((memLp_mulVec_coord (A s) hih i).add (memLp_mulVec_coord (B s) (hu_mem s) i)).add
          (memLp_coord_of_hasGaussianLaw (hvg s) i)
  have hy_mem : ∀ (t : Fin T) (j : p), MemLp (fun ω ↦ (traj ω).2.2 t j) 2 μ := fun t j ↦ by
    rw [show (fun ω ↦ (traj ω).2.2 t j) = fun ω ↦ (C t *ᵥ (traj ω).1 t.castSucc) j +
      (w t ω).ofLp j from funext fun ω ↦ by rw [closedLoopTraj_output]; rfl]
    exact (memLp_mulVec_coord (C t) (hx_mem t.castSucc) j).add
      (memLp_coord_of_hasGaussianLaw (hwg t) j)
  exact ⟨hx_mem, hu_mem, hy_mem⟩

private lemma indepFun_prod_of_indepFun
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → α} {X₂ : Ω → β} {Y : Ω → γ}
    (mX₁ : Measurable X₁) (mX₂ : Measurable X₂) (mY : Measurable Y)
    (h₁₂ : X₁ ⟂ᵢ[μ] X₂) (h₁₂Y : (fun ω ↦ (X₁ ω, X₂ ω)) ⟂ᵢ[μ] Y) :
    (fun ω ↦ (X₁ ω, Y ω)) ⟂ᵢ[μ] X₂ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (mX₁.prodMk mY).aemeasurable mX₂.aemeasurable).mpr ?_
  let e : (α × β) × γ ≃ᵐ (α × γ) × β :=
    (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).trans
      (((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β)).trans
        (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β)).symm)
  have hmp : MeasurePreserving e (((μ.map X₁).prod (μ.map X₂)).prod (μ.map Y))
      (((μ.map X₁).prod (μ.map Y)).prod (μ.map X₂)) :=
    ((measurePreserving_prodAssoc (μ.map X₁) (μ.map Y) (μ.map X₂)).symm _).comp
      (((MeasurePreserving.id (μ.map X₁)).prod
        (Measure.measurePreserving_swap (μ := μ.map X₂) (ν := μ.map Y))).comp
        (measurePreserving_prodAssoc (μ.map X₁) (μ.map X₂) (μ.map Y)))
  have hmap : μ.map (fun ω ↦ ((X₁ ω, Y ω), X₂ ω)) =
      (μ.map (fun ω ↦ ((X₁ ω, X₂ ω), Y ω))).map e := by
    rw [Measure.map_map e.measurable ((mX₁.prodMk mX₂).prodMk mY)]; rfl
  rw [hmap, h₁₂Y.map_prod_eq_prod_map_map (mX₁.prodMk mX₂).aemeasurable mY.aemeasurable,
    h₁₂.map_prod_eq_prod_map_map mX₁.aemeasurable mX₂.aemeasurable, hmp.map_eq,
    ← (h₁₂Y.comp measurable_fst measurable_id).map_prod_eq_prod_map_map
      mX₁.aemeasurable mY.aemeasurable]

private lemma closedLoopTraj_congr_v_lt
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : n → ℝ) (v₁ v₂ : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T), (∀ s : Fin T, s.val < k → v₁ s = v₂ s) →
      (∀ (j : ℕ) (hj : j ≤ k),
        (closedLoopTraj A B C π x₀ v₁ w).1 ⟨j, by omega⟩ =
          (closedLoopTraj A B C π x₀ v₂ w).1 ⟨j, by omega⟩) ∧
      (∀ (ht : k < T),
        (closedLoopTraj A B C π x₀ v₁ w).2.1 ⟨k, ht⟩ =
          (closedLoopTraj A B C π x₀ v₂ w).2.1 ⟨k, ht⟩) := by
  intro k; induction k with
  | zero =>
      intro hk _
      refine ⟨fun j hj ↦ ?_, fun ht ↦ ?_⟩
      · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        rw [show (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) = 0 from Fin.ext rfl,
          closedLoopTraj_zero, closedLoopTraj_zero]
      · rw [closedLoopTraj_input, closedLoopTraj_input]
        congr 1; funext τ
        have hidx : (⟨τ.val, by omega⟩ : Fin T) = ⟨0, ht⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ τ.isLt))
        rw [hidx, closedLoopTraj_output, closedLoopTraj_output,
          show (⟨0, ht⟩ : Fin T).castSucc = 0 from Fin.ext rfl,
          closedLoopTraj_zero, closedLoopTraj_zero]
  | succ k ih =>
      intro hk hv
      obtain ⟨ih_x, ih_u⟩ := ih (Nat.le_of_succ_le hk) fun s hs ↦ hv s (Nat.lt_succ_of_lt hs)
      have hx_eq : ∀ (j : ℕ) (hj : j ≤ k + 1),
          (closedLoopTraj A B C π x₀ v₁ w).1 ⟨j, by omega⟩ =
            (closedLoopTraj A B C π x₀ v₂ w).1 ⟨j, by omega⟩ := fun j hj ↦ by
        rcases Nat.eq_or_lt_of_le hj with rfl | hjk
        · let t : Fin T := ⟨k, hk⟩
          rw [show (⟨k + 1, by omega⟩ : Fin (T + 1)) = t.succ from Fin.ext rfl,
            closedLoopTraj_succ, closedLoopTraj_succ,
            show t.castSucc = (⟨k, by omega⟩ : Fin (T + 1)) from Fin.ext rfl,
            ih_x k le_rfl, ih_u hk, hv t (Nat.lt_succ_self k)]
        · exact ih_x j (Nat.le_of_lt_succ hjk)
      refine ⟨hx_eq, fun ht ↦ ?_⟩
      rw [closedLoopTraj_input, closedLoopTraj_input]; congr 1; funext τ
      rw [closedLoopTraj_output, closedLoopTraj_output,
        show (⟨τ.val, by omega⟩ : Fin T).castSucc = ⟨τ.val, by omega⟩ from Fin.ext rfl,
        hx_eq τ.val (Nat.le_of_lt_succ τ.isLt)]

private lemma integral_dotProduct_eq_zero_of_indepFun
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ι → ℝ} {g : Ω → κ → ℝ} (M : Matrix ι κ ℝ)
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ)
    (hg0 : ∀ j, ∫ ω, g ω j ∂μ = 0) (hind : f ⟂ᵢ[μ] g) :
    ∫ ω, f ω ⬝ᵥ (M *ᵥ g ω) ∂μ = 0 := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct],
    (integrable_and_integral_finset_sum_fun Finset.univ
      (f := fun i ω ↦ f ω i * (M *ᵥ g ω) i)
      fun i _ ↦ (hf i).integrable_mul (memLp_mulVec_coord M hg i)).2]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcoord : (fun ω ↦ f ω i) ⟂ᵢ[μ] (fun ω ↦ (M *ᵥ g ω) i) :=
    hind.comp (measurable_pi_apply i)
      ((measurable_pi_apply i).comp (measurable_mulVec M measurable_id))
  rw [hcoord.integral_fun_mul_eq_mul_integral (hf i).aestronglyMeasurable
    (memLp_mulVec_coord M hg i).aestronglyMeasurable,
    (memLp_and_integral_mulVec_eq_zero M hg hg0 i).2, mul_zero]

private lemma integral_lqgCrossTerm_eq_zero
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Finite p] [DecidableEq m]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t))
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀m : Measurable x₀) (hvm : ∀ t, Measurable (v t)) (hwm : ∀ t, Measurable (w t))
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ) (hv0 : ∀ t, ∫ ω, v t ω ∂μ = 0)
    (hind_xv : iIndepFun (Option.elim · x₀ v) μ)
    (hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω))
    (hfin : expectedQuadraticCostENNReal μ P Q R A B C π
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≠ ⊤)
    (t : Fin T) :
    ∫ ω, (A t *ᵥ (closedLoopTraj A B C π (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
      (fun s ↦ (w s ω).ofLp)).1 t.castSucc +
      B t *ᵥ (closedLoopTraj A B C π (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
      (fun s ↦ (w s ω).ofLp)).2.1 t) ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp) ∂μ = 0 := by
  have := Fintype.ofFinite p
  let traj := fun ω ↦ closedLoopTraj A B C π
    (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)
  obtain ⟨hx_mem, hu_mem, _⟩ := memLp_closedLoopTraj_of_expectedQuadraticCostENNReal_ne_top
    A B C hπ hP hQ hR hx₀m hvm hwm hx₀g hvg hwg hfin
  let S_lt : Finset (Option (Fin T)) :=
    insert none ((Finset.univ.filter (fun s : Fin T ↦ s.val < t.val)).map
      ⟨some, Option.some_injective _⟩)
  have hdisj : Disjoint S_lt {some t} := by
    rw [Finset.disjoint_singleton_right]
    simp only [S_lt, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, Option.some.injEq, reduceCtorEq, false_or]
    rintro ⟨s, hs, rfl⟩; exact Nat.lt_irrefl _ hs
  have hf_meas : ∀ o : Option (Fin T), Measurable (Option.elim o x₀ v) := by
    rintro (_ | s) <;> [exact hx₀m; exact hvm s]
  have h_lt_t : IndepFun (fun ω (a : S_lt) ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)) (v t) μ := by
    have hcomp := (hind_xv.indepFun_finset S_lt {some t} hdisj hf_meas).comp measurable_id
      (measurable_pi_apply ⟨some t, Finset.mem_singleton_self _⟩)
    have h1 : (fun ω (a : S_lt) ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)) =
        fun ω (a : S_lt) ↦ (Option.elim a.val x₀ v) ω := by
      funext ω a; rcases a with ⟨_ | s, _⟩ <;> rfl
    rw [h1]
    exact hcomp
  have hm_lt : Measurable (fun ω (a : S_lt) ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)) :=
    measurable_pi_iff.mpr fun a ↦ by rcases a with ⟨_ | s, _⟩ <;> [exact hx₀m; exact hvm s]
  have h_lt_t_w :
      IndepFun (fun ω ↦ ((fun a : S_lt ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)), v t ω))
        (fun ω s ↦ w s ω) μ := by
    have hg : Measurable fun q : EuclideanSpace ℝ n × (Fin T → EuclideanSpace ℝ n) ↦
        ((fun a : S_lt ↦ Option.elim a.val q.1 (fun s ↦ q.2 s)), q.2 t) :=
      (measurable_pi_iff.mpr fun a ↦ by
        rcases a with ⟨_ | s, _⟩ <;>
          [exact measurable_fst; exact (measurable_pi_apply s).comp measurable_snd]).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
    exact hind_xvw.comp hg measurable_id
  have h_all_ind :=
    indepFun_prod_of_indepFun hm_lt (hvm t) (measurable_pi_iff.mpr hwm) h_lt_t h_lt_t_w
  let Dom := (S_lt → EuclideanSpace ℝ n) × (Fin T → EuclideanSpace ℝ p)
  let truncV (z : S_lt → EuclideanSpace ℝ n) (s : Fin T) : n → ℝ :=
    if hs : some s ∈ S_lt then (z ⟨some s, hs⟩).ofLp else 0
  have hnone : (none : Option (Fin T)) ∈ S_lt := Finset.mem_insert_self _ _
  let phi : Dom → n → ℝ := fun q ↦
    let tr := closedLoopTraj A B C π (q.1 ⟨none, hnone⟩).ofLp (truncV q.1) (fun s ↦ (q.2 s).ofLp)
    A t *ᵥ tr.1 t.castSucc + B t *ᵥ tr.2.1 t
  have hphi_meas : Measurable phi := by
    have hm1 : Measurable (fun q : Dom ↦ (q.1 ⟨none, hnone⟩).ofLp) :=
      measurable_ofLp.comp ((measurable_pi_apply (⟨none, hnone⟩ : S_lt)).comp measurable_fst)
    have hm2 : ∀ s, Measurable (fun q : Dom ↦ truncV q.1 s) := fun s ↦ by
      by_cases hs : some s ∈ S_lt
      · simp only [truncV, hs, ↓reduceDIte]
        exact measurable_ofLp.comp ((measurable_pi_apply (⟨some s, hs⟩ : S_lt)).comp measurable_fst)
      · simp only [truncV, hs, ↓reduceDIte]; exact measurable_const
    have hm3 : ∀ s, Measurable (fun q : Dom ↦ (q.2 s).ofLp) :=
      fun s ↦ measurable_ofLp.comp ((measurable_pi_apply s).comp measurable_snd)
    have htr := measurable_closedLoopTraj A B C hπ hm1 hm2 hm3
    exact (measurable_mulVec (A t) ((measurable_pi_apply t.castSucc).comp htr.fst)).add
      (measurable_mulVec (B t) ((measurable_pi_apply t).comp htr.snd.fst))
  have hphi_eq : ∀ ω,
      phi ((fun a : S_lt ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)), fun s ↦ w s ω) =
        A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t := fun ω ↦ by
    have hv_agree : ∀ s : Fin T, s.val < t.val →
        truncV (fun a : S_lt ↦ Option.elim a.val (x₀ ω) (fun s ↦ v s ω)) s = (v s ω).ofLp := by
      intro s hs
      have hmem : some s ∈ S_lt := Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      simp [truncV, hmem]
    obtain ⟨hx_c, hu_c⟩ := closedLoopTraj_congr_v_lt A B C π (x₀ ω).ofLp _ _
      (fun s ↦ (w s ω).ofLp) t.val (Nat.le_of_lt t.isLt) hv_agree
    have hxt := hx_c t.val le_rfl
    rw [show (⟨t.val, Nat.lt_succ_of_le (Nat.le_of_lt t.isLt)⟩ : Fin (T + 1)) = t.castSucc from
      Fin.ext rfl] at hxt
    simp only [phi, Option.elim_none]
    change A t *ᵥ (closedLoopTraj A B C π (x₀ ω).ofLp _ _).1 t.castSucc +
        B t *ᵥ (closedLoopTraj A B C π (x₀ ω).ofLp _ _).2.1 t =
      A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t
    rw [hxt, hu_c t.isLt]
  have h_ctrl_ind : IndepFun (fun ω ↦ A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t)
      (fun ω ↦ (v t ω).ofLp) μ := by
    simpa only [Function.comp_def, hphi_eq] using h_all_ind.comp hphi_meas measurable_ofLp
  exact integral_dotProduct_eq_zero_of_indepFun (lqgRiccatiMatrix A B Q R P (t.val + 1))
    (fun i ↦ (memLp_mulVec_coord (A t) (hx_mem t.castSucc) i).add
      (memLp_mulVec_coord (B t) (hu_mem t) i))
    (memLp_coord_of_hasGaussianLaw (hvg t))
    (fun j ↦ integral_coord_eq_zero (hvg t) (hv0 t) j) h_ctrl_ind

end SecondMomentsAndCrossTerms

/-! ### Section 3: Orthogonal Kalman estimator and separation principle -/

section OrthogonalKalmanAndSeparation

private lemma lqgNoiseState_add {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (x₁ x₂ : n → ℝ) (v₁ v₂ : Fin T → n → ℝ) :
    lqgNoiseState A (x₁ + x₂) (v₁ + v₂) = lqgNoiseState A x₁ v₁ + lqgNoiseState A x₂ v₂ := by
  simp only [lqgNoiseState_def]
  rw [show packStepVec (v₁ + v₂) = packStepVec v₁ + packStepVec v₂ from rfl,
    Matrix.mulVec_add, Matrix.mulVec_add]
  abel

private lemma lqgNoiseState_smul {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (c : ℝ) (x₀ : n → ℝ) (v : Fin T → n → ℝ) :
    lqgNoiseState A (c • x₀) (c • v) = c • lqgNoiseState A x₀ v := by
  simp only [lqgNoiseState_def]
  rw [show packStepVec (c • v) = c • packStepVec v from rfl,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add]

private lemma lqgNoiseObs_add {T : ℕ} {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    (x₁ x₂ : n → ℝ) (v₁ v₂ : Fin T → n → ℝ) (w₁ w₂ : Fin T → p → ℝ) :
    lqgNoiseObs A C (x₁ + x₂) (v₁ + v₂) (w₁ + w₂) =
      lqgNoiseObs A C x₁ v₁ w₁ + lqgNoiseObs A C x₂ v₂ w₂ := by
  simp only [lqgNoiseObs_def, lqgNoiseState_add]
  rw [show packStepVec (w₁ + w₂) = packStepVec w₁ + packStepVec w₂ from rfl, Matrix.mulVec_add]
  abel

private lemma lqgNoiseObs_smul {T : ℕ} {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    (c : ℝ) (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    lqgNoiseObs A C (c • x₀) (c • v) (c • w) = c • lqgNoiseObs A C x₀ v w := by
  simp only [lqgNoiseObs_def, lqgNoiseState_smul]
  rw [show packStepVec (c • w) = c • packStepVec w from rfl, Matrix.mulVec_smul, smul_add]

private lemma closedLoopTraj_output_eq_ctrl_add_noiseObs
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ)
    (t : Fin T) :
    let traj := closedLoopTraj A B C π x₀ v w
    traj.2.2 t =
      C t *ᵥ tvStateRollout A B 0 traj.2.1 0 t.castSucc +
        fun j ↦ lqgNoiseObs A C x₀ v w (t, j) := by
  dsimp only
  funext j
  rw [Pi.add_apply, closedLoopTraj_output, closedLoopTraj_state_eq_tvStateRollout,
    tvStateRollout_eq_ctrl_add_noise, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, add_assoc]
  congr 1
  rw [lqgNoiseObs_def, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchObsMatrix_apply]
  rw [Finset.sum_eq_single t.castSucc
    (fun s _ hs ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hs])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [↓reduceIte]
  rw [tvStateRollout_noise_eq_batch A B x₀ v t.castSucc i, lqgNoiseState_def]

private lemma exists_measurable_ctrl_of_lqgNoiseObsPrefix
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Finite p] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      ∃ (fx : (Fin k × p → ℝ) → Fin (k + 1) → n → ℝ)
        (fy : (Fin k × p → ℝ) → Fin k → p → ℝ),
        Measurable fx ∧ Measurable fy ∧
        (∀ x₀ v w,
          let traj := closedLoopTraj A B C π x₀ v w
          let ηk : Fin k × p → ℝ := fun r ↦ lqgNoiseObs A C x₀ v w (⟨r.1.val, by omega⟩, r.2)
          (∀ j : Fin (k + 1), fx ηk j = tvStateRollout A B 0 traj.2.1 0 ⟨j.val, by omega⟩) ∧
          (∀ s : Fin k, fy ηk s = traj.2.2 ⟨s.val, by omega⟩)) := by
  have := Fintype.ofFinite p
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨fun _ _ _ ↦ 0, fun _ s ↦ Fin.elim0 s, measurable_const,
        measurable_pi_iff.mpr fun s ↦ Fin.elim0 s, fun x₀ v w ↦ ⟨fun j ↦ ?_, fun s ↦ Fin.elim0 s⟩⟩
      have hj0 : (⟨j.val, by omega⟩ : Fin (T + 1)) = 0 :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      rw [hj0, tvStateRollout_zero]
      rfl
  | succ k ih =>
      intro hk
      let t : Fin T := ⟨k, hk⟩
      obtain ⟨fx0, fy0, hfx0, hfy0, hagree0⟩ := ih (Nat.le_of_succ_le hk)
      let trunc : (Fin (k + 1) × p → ℝ) → Fin k × p → ℝ := fun η r ↦ η (r.1.castSucc, r.2)
      have htrunc : Measurable trunc := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      let yk : (Fin (k + 1) × p → ℝ) → p → ℝ :=
        fun η j ↦ (C t *ᵥ fx0 (trunc η) (Fin.last k)) j + η (Fin.last k, j)
      let fy1 : (Fin (k + 1) × p → ℝ) → Fin (k + 1) → p → ℝ :=
        fun η ↦ Fin.snoc (fy0 (trunc η)) (yk η)
      let uk : (Fin (k + 1) × p → ℝ) → m → ℝ := fun η ↦ π t (fy1 η)
      let xk1 : (Fin (k + 1) × p → ℝ) → n → ℝ :=
        fun η ↦ A t *ᵥ fx0 (trunc η) (Fin.last k) + B t *ᵥ uk η
      let fx1 : (Fin (k + 1) × p → ℝ) → Fin (k + 2) → n → ℝ :=
        fun η ↦ Fin.snoc (fx0 (trunc η)) (xk1 η)
      have hfx_last : Measurable (fun η ↦ fx0 (trunc η) (Fin.last k)) :=
        (measurable_pi_apply (Fin.last k)).comp (hfx0.comp htrunc)
      have hyk_m : Measurable yk := (measurable_mulVec (C t) hfx_last).add
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.last k, j))
      have hfy1_m : Measurable fy1 := measurable_pi_iff.mpr fun s ↦ by
        rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
        · simp only [fy1, Fin.snoc_castSucc]
          exact (measurable_pi_apply s').comp (hfy0.comp htrunc)
        · simp only [fy1, Fin.snoc_last]; exact hyk_m
      have hxk1_m : Measurable xk1 := (measurable_mulVec (A t) hfx_last).add
        (measurable_mulVec (B t) ((hπ t).comp hfy1_m))
      have hfx1_m : Measurable fx1 := measurable_pi_iff.mpr fun j ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · simp only [fx1, Fin.snoc_castSucc]
          exact (measurable_pi_apply j').comp (hfx0.comp htrunc)
        · simp only [fx1, Fin.snoc_last]; exact hxk1_m
      refine ⟨fx1, fy1, hfx1_m, hfy1_m, fun x₀ v w ↦ ?_⟩
      dsimp only
      let traj := closedLoopTraj A B C π x₀ v w
      let ηk1 : Fin (k + 1) × p → ℝ := fun r ↦ lqgNoiseObs A C x₀ v w (⟨r.1.val, by omega⟩, r.2)
      let ηk0 : Fin k × p → ℝ := fun r ↦ lqgNoiseObs A C x₀ v w (⟨r.1.val, by omega⟩, r.2)
      have htr_eq : trunc ηk1 = ηk0 := rfl
      obtain ⟨hx0_eq, hy0_eq⟩ := hagree0 x₀ v w
      have hfl : (⟨(Fin.last k).val, by omega⟩ : Fin (T + 1)) = t.castSucc := Fin.ext rfl
      have hy1_eq : ∀ s : Fin (k + 1), fy1 ηk1 s = traj.2.2 ⟨s.val, by omega⟩ := by
        intro s
        rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
        · simp only [fy1, Fin.snoc_castSucc, htr_eq]; exact hy0_eq s'
        · simp only [fy1, Fin.snoc_last, yk, htr_eq]
          rw [hx0_eq (Fin.last k), hfl]
          have ht_eq : (⟨(Fin.last k).val, by omega⟩ : Fin T) = t := Fin.ext rfl
          rw [ht_eq, closedLoopTraj_output_eq_ctrl_add_noiseObs A B C π x₀ v w t]
          rfl
      have hu_eq : uk ηk1 = traj.2.1 t := by
        change π t (fy1 ηk1) = (closedLoopTraj A B C π x₀ v w).2.1 t
        rw [closedLoopTraj_input]
        congr 1
        funext τ
        exact hy1_eq ⟨τ.val, τ.isLt⟩
      refine ⟨fun j ↦ ?_, hy1_eq⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp only [fx1, Fin.snoc_castSucc]; exact hx0_eq j'
      · simp only [fx1, Fin.snoc_last, xk1]
        rw [htr_eq, hx0_eq (Fin.last k), hfl, hu_eq]
        have hs_eq : (⟨(Fin.last (k + 1)).val, by omega⟩ : Fin (T + 1)) = t.succ := Fin.ext rfl
        rw [hs_eq, tvStateRollout_succ]
        dsimp only [traj]
        simp only [Pi.zero_apply, add_zero]

private lemma exists_measurable_ctrl_and_input_of_prefix
    {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Finite p] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t)) (t : Fin T) :
    ∃ (fx : (Fin (t + 1) × p → ℝ) → n → ℝ) (fu : (Fin (t + 1) × p → ℝ) → m → ℝ),
      Measurable fx ∧ Measurable fu ∧
      (∀ x₀ v w,
        let traj := closedLoopTraj A B C π x₀ v w
        let ηt := lqgNoiseObsPrefix t (lqgNoiseObs A C x₀ v w)
        fx ηt = tvStateRollout A B 0 traj.2.1 0 t.castSucc ∧
        fu ηt = traj.2.1 t) := by
  obtain ⟨fx, fy, hfx, hfy, hagree⟩ :=
    exists_measurable_ctrl_of_lqgNoiseObsPrefix A B C hπ (t.val + 1) t.isLt
  refine ⟨fun η ↦ fx η (Fin.last t.val).castSucc, fun η ↦ π t (fy η),
    (measurable_pi_apply (Fin.last t.val).castSucc).comp hfx, (hπ t).comp hfy, fun x₀ v w ↦ ?_⟩
  obtain ⟨hx_eq, hy_eq⟩ := hagree x₀ v w
  have hx' := hx_eq (Fin.last t.val).castSucc
  have hc : (⟨(Fin.last t.val).castSucc.val, by omega⟩ : Fin (T + 1)) = t.castSucc := Fin.ext rfl
  rw [hc] at hx'
  refine ⟨hx', ?_⟩
  change π t (fy _) = (closedLoopTraj A B C π x₀ v w).2.1 t
  rw [closedLoopTraj_input]
  congr 1
  funext τ
  exact hy_eq ⟨τ.val, τ.isLt⟩

private lemma toLp_finset_sum_smul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {c : ι → ℝ} {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    (⇑(∑ i ∈ s, c i • (hf i).toLp (f i)) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, c i * f i ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω hω
      simpa using hω
  | insert i s hi ih =>
      have hadd := Lp.coeFn_add (c i • (hf i).toLp (f i)) (∑ j ∈ s, c j • (hf j).toLp (f j))
      have hsmul := Lp.coeFn_smul (c i) ((hf i).toLp (f i))
      filter_upwards [hadd, hsmul, (hf i).coeFn_toLp, ih] with ω h1 h2 h3 h4
      simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply] at h1 h2 h4 ⊢
      rw [h1, h2, h3, h4]
      rfl

private lemma memLp_and_integral_lqgNoiseState_obs
    {T : ℕ} {n p Ω : Type*} [Fintype n] [Fintype p] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ)
    (hx₀0 : ∫ ω, x₀ ω ∂μ = 0) (hv0 : ∀ t, ∫ ω, v t ω ∂μ = 0) (hw0 : ∀ t, ∫ ω, w t ω ∂μ = 0) :
    (∀ k : Fin (T + 1) × n,
      MemLp (fun ω ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k) 2 μ ∧
      ∫ ω, lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k ∂μ = 0) ∧
    (∀ r : Fin T × p,
      MemLp (fun ω ↦ lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
        (fun s ↦ (w s ω).ofLp) r) 2 μ ∧
      ∫ ω, lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
        (fun s ↦ (w s ω).ofLp) r ∂μ = 0) := by
  have hx_st : ∀ k : Fin (T + 1) × n,
      MemLp (fun ω ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k) 2 μ ∧
      ∫ ω, lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k ∂μ = 0 := by
    intro k
    have h1 := memLp_and_integral_mulVec_eq_zero (batchStateMatrix A)
      (memLp_coord_of_hasGaussianLaw hx₀g) (integral_coord_eq_zero hx₀g hx₀0) k
    have h2 := memLp_and_integral_mulVec_eq_zero (batchProcessMatrix A)
      (f := fun ω (c : Fin T × n) ↦ (v c.1 ω).ofLp c.2)
      (fun c ↦ memLp_coord_of_hasGaussianLaw (hvg c.1) c.2)
      (fun c ↦ integral_coord_eq_zero (hvg c.1) (hv0 c.1) c.2) k
    have hfun : (fun ω ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) k) =
        fun ω ↦ (batchStateMatrix A *ᵥ (x₀ ω).ofLp) k +
          (batchProcessMatrix A *ᵥ (fun (c : Fin T × n) ↦ (v c.1 ω).ofLp c.2)) k := rfl
    rw [hfun]
    refine ⟨h1.1.add h2.1, ?_⟩
    rw [integral_add (h1.1.integrable (by simp)) (h2.1.integrable (by simp)), h1.2, h2.2, add_zero]
  refine ⟨hx_st, fun r ↦ ?_⟩
  have h1 := memLp_and_integral_mulVec_eq_zero (batchObsMatrix C)
    (fun k ↦ (hx_st k).1) (fun k ↦ (hx_st k).2) r
  have h2 := memLp_coord_of_hasGaussianLaw (hwg r.1) r.2
  have hfun : (fun ω ↦ lqgNoiseObs A C (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)
      (fun s ↦ (w s ω).ofLp) r) =
      fun ω ↦ (batchObsMatrix C *ᵥ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp)) r +
        (w r.1 ω).ofLp r.2 := rfl
  rw [hfun]
  refine ⟨h1.1.add h2, ?_⟩
  rw [integral_add (h1.1.integrable (by simp)) (h2.integrable (by simp)),
    h1.2, integral_coord_eq_zero (hwg r.1) (hw0 r.1) r.2, add_zero]

/-- **Orthogonal $L^2$ Kalman Estimator under Arbitrary PSD Gaussian Covariances**: for mutually
independent zero-mean Gaussian disturbances, orthogonal $L^2(\mu)$ projection of
$x^{\mathrm{noise}}_t$ onto $\mathrm{span}(\eta_{\le t})$ produces a causal linear estimator
matrix $L_{\mathrm{est}, t}$ whose estimation error $\tilde{x}_t$ is centered and statistically
independent of $\eta_{\le t}$. -/
theorem exists_kalmanEstimator_of_gaussian
    {T : ℕ} {n p Ω : Type*} [Fintype n] [Fintype p] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Fin T → Matrix n n ℝ) (C : Fin T → Matrix p n ℝ)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ)
    (hx₀0 : ∫ ω, x₀ ω ∂μ = 0) (hv0 : ∀ t, ∫ ω, v t ω ∂μ = 0) (hw0 : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hind_xv : iIndepFun (Option.elim · x₀ v) μ)
    (hind_w : iIndepFun w μ)
    (hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω)) :
    ∃ L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ,
      ∀ t : Fin T,
        let x_noise_t : Ω → n → ℝ :=
          fun ω i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)
        let η_prefix_t : Ω → Fin (t + 1) × p → ℝ :=
          fun ω ↦ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
            (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
        let xtilde_t : Ω → n → ℝ := fun ω ↦ x_noise_t ω - L_est t *ᵥ η_prefix_t ω
        (∀ i, MemLp (fun ω ↦ xtilde_t ω i) 2 μ) ∧
        (∀ i, ∫ ω, xtilde_t ω i ∂μ = 0) ∧
        (∀ r, MemLp (fun ω ↦ η_prefix_t ω r) 2 μ) ∧
        (xtilde_t ⟂ᵢ[μ] η_prefix_t) := by
  classical
  obtain ⟨hx_st, hη_obs⟩ :=
    memLp_and_integral_lqgNoiseState_obs A C hx₀g hvg hwg hx₀0 hv0 hw0
  have hind_xv' : iIndepFun (fun o ω ↦ Option.elim o (x₀ ω) (fun s ↦ v s ω)) μ := by
    convert hind_xv using 1; funext o ω; rcases o <;> rfl
  have hxv_g : HasGaussianLaw (fun ω o ↦ Option.elim o (x₀ ω) (fun s ↦ v s ω)) μ :=
    hind_xv'.hasGaussianLaw (fun o ↦ by rcases o with _ | s <;> [exact hx₀g; exact hvg s])
  have hw_g : HasGaussianLaw (fun ω s ↦ w s ω) μ := hind_w.hasGaussianLaw hwg
  have hind_zw :
      IndepFun (fun ω o ↦ Option.elim o (x₀ ω) (fun s ↦ v s ω)) (fun ω s ↦ w s ω) μ := by
    let g : EuclideanSpace ℝ n × (Fin T → EuclideanSpace ℝ n) →
        (Option (Fin T) → EuclideanSpace ℝ n) := fun q o ↦ Option.elim o q.1 q.2
    have hg : Measurable g := measurable_pi_iff.mpr fun o ↦ by
      rcases o with _ | s <;>
        [exact measurable_fst; exact (measurable_pi_apply s).comp measurable_snd]
    exact hind_xvw.comp hg measurable_id
  have hxvw_gauss :
      HasGaussianLaw (fun ω ↦ (fun o : Option (Fin T) ↦ Option.elim o (x₀ ω) (fun s ↦ v s ω),
        fun s : Fin T ↦ w s ω)) μ :=
    hind_zw.hasGaussianLaw hxv_g hw_g
  have h_each : ∀ t : Fin T, ∃ L_t : Matrix n (Fin (t + 1) × p) ℝ,
      let x_noise_t : Ω → n → ℝ :=
        fun ω i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)
      let η_prefix_t : Ω → Fin (t + 1) × p → ℝ :=
        fun ω ↦ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
          (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
      let xtilde_t : Ω → n → ℝ := fun ω ↦ x_noise_t ω - L_t *ᵥ η_prefix_t ω
      (∀ i, MemLp (fun ω ↦ xtilde_t ω i) 2 μ) ∧
      (∀ i, ∫ ω, xtilde_t ω i ∂μ = 0) ∧
      (∀ r, MemLp (fun ω ↦ η_prefix_t ω r) 2 μ) ∧
      (xtilde_t ⟂ᵢ[μ] η_prefix_t) := by
    intro t
    let x_noise_t : Ω → n → ℝ :=
      fun ω i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)
    let η_prefix_t : Ω → Fin (t + 1) × p → ℝ :=
      fun ω ↦ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
        (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
    have hx_lp : ∀ i, MemLp (fun ω ↦ x_noise_t ω i) 2 μ := fun i ↦ (hx_st (t.castSucc, i)).1
    have hη_lp : ∀ r, MemLp (fun ω ↦ η_prefix_t ω r) 2 μ :=
      fun r ↦ (hη_obs (⟨r.1.val, by omega⟩, r.2)).1
    let v_gen : Fin (t + 1) × p → Lp ℝ 2 μ := fun r ↦ (hη_lp r).toLp (fun ω ↦ η_prefix_t ω r)
    let K : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range v_gen)
    have hfinK : FiniteDimensional ℝ K := Module.Finite.span_of_finite ℝ (Set.finite_range v_gen)
    have hcompK : CompleteSpace K := inferInstance
    have hprojK : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    let proj : n → Lp ℝ 2 μ := fun i ↦ K.starProjection ((hx_lp i).toLp (fun ω ↦ x_noise_t ω i))
    have hrow : ∀ i : n, ∃ c : Fin (t + 1) × p → ℝ, ∑ r, c r • v_gen r = proj i := fun i ↦
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.starProjection_apply_mem K _)
    let L_t : Matrix n (Fin (t + 1) × p) ℝ := fun i ↦ Classical.choose (hrow i)
    have hL_spec : ∀ i : n, ∑ r, L_t i r • v_gen r = proj i :=
      fun i ↦ Classical.choose_spec (hrow i)
    let xtilde_t : Ω → n → ℝ := fun ω ↦ x_noise_t ω - L_t *ᵥ η_prefix_t ω
    have hxt_lp : ∀ i, MemLp (fun ω ↦ xtilde_t ω i) 2 μ := fun i ↦
      (hx_lp i).sub (memLp_mulVec_coord L_t hη_lp i)
    have hL0 := memLp_and_integral_mulVec_eq_zero L_t hη_lp
      (fun r ↦ (hη_obs (⟨r.1.val, by omega⟩, r.2)).2)
    have hxt_0 : ∀ i, ∫ ω, xtilde_t ω i ∂μ = 0 := fun i ↦ by
      rw [show (fun ω ↦ xtilde_t ω i) = fun ω ↦ x_noise_t ω i - (L_t *ᵥ η_prefix_t ω) i from rfl,
        integral_sub ((hx_lp i).integrable (by simp)) ((hL0 i).1.integrable (by simp)),
        (hx_st (t.castSucc, i)).2, (hL0 i).2, sub_zero]
    have hcov : ∀ i r, cov[fun ω ↦ xtilde_t ω i, fun ω ↦ η_prefix_t ω r; μ] = 0 := by
      intro i r
      have h_inner0 : ⟪(hx_lp i).toLp (fun ω ↦ x_noise_t ω i) - proj i, v_gen r⟫ = 0 :=
        Submodule.starProjection_inner_eq_zero ((hx_lp i).toLp _) (v_gen r)
          (Submodule.subset_span ⟨r, rfl⟩)
      rw [MeasureTheory.L2.inner_def] at h_inner0
      have h2 := toLp_finset_sum_smul (s := Finset.univ) (c := L_t i) hη_lp
      rw [hL_spec i] at h2
      have h_ae1 :
          (⇑((hx_lp i).toLp (fun ω ↦ x_noise_t ω i) - proj i) : Ω → ℝ) =ᵐ[μ]
            fun ω ↦ xtilde_t ω i := by
        filter_upwards [Lp.coeFn_sub ((hx_lp i).toLp _) (proj i), (hx_lp i).coeFn_toLp, h2]
          with ω ha hb hc
        simp only [Pi.sub_apply] at ha
        rw [ha, hb, hc]; rfl
      have hint_prod : ∫ ω, xtilde_t ω i * η_prefix_t ω r ∂μ = 0 := by
        rw [← h_inner0]
        refine integral_congr_ae ?_
        filter_upwards [h_ae1, (hη_lp r).coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [covariance_eq_sub (hxt_lp i) (hη_lp r)]
      have hmul_eq : μ[(fun ω ↦ xtilde_t ω i) * (fun ω ↦ η_prefix_t ω r)] = 0 := hint_prod
      rw [hmul_eq, hxt_0 i, zero_mul, sub_zero]
    let Φ_lin :
        ((Option (Fin T) → EuclideanSpace ℝ n) × (Fin T → EuclideanSpace ℝ p)) →ₗ[ℝ]
          ((n → ℝ) × (Fin (t + 1) × p → ℝ)) :=
      { toFun := fun q ↦
          let ηt := lqgNoiseObsPrefix t (lqgNoiseObs A C (q.1 none).ofLp
            (fun s ↦ (q.1 (some s)).ofLp) (fun s ↦ (q.2 s).ofLp))
          (fun i ↦ lqgNoiseState A (q.1 none).ofLp (fun s ↦ (q.1 (some s)).ofLp)
            (t.castSucc, i) - (L_t *ᵥ ηt) i, ηt)
        map_add' := fun q₁ q₂ ↦ by
          have hs : (q₁.1 none + q₂.1 none).ofLp = (q₁.1 none).ofLp + (q₂.1 none).ofLp := rfl
          have hv : (fun s ↦ (q₁.1 (some s) + q₂.1 (some s)).ofLp) =
            (fun s ↦ (q₁.1 (some s)).ofLp) + (fun s ↦ (q₂.1 (some s)).ofLp) := rfl
          have hw : (fun s ↦ (q₁.2 s + q₂.2 s).ofLp) =
            (fun s ↦ (q₁.2 s).ofLp) + (fun s ↦ (q₂.2 s).ofLp) := rfl
          have hpref : ∀ a b : Fin T × p → ℝ,
              lqgNoiseObsPrefix t (a + b) = lqgNoiseObsPrefix t a + lqgNoiseObsPrefix t b :=
            fun _ _ ↦ rfl
          ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hs, hv, hw,
            lqgNoiseState_add, lqgNoiseObs_add, hpref, Matrix.mulVec_add]
          ring
        map_smul' := fun c q ↦ by
          have hs : (c • q.1 none).ofLp = c • (q.1 none).ofLp := rfl
          have hv : (fun s ↦ (c • q.1 (some s)).ofLp) = c • (fun s ↦ (q.1 (some s)).ofLp) := rfl
          have hw : (fun s ↦ (c • q.2 s).ofLp) = c • (fun s ↦ (q.2 s).ofLp) := rfl
          have hpref : ∀ a : Fin T × p → ℝ,
              lqgNoiseObsPrefix t (c • a) = c • lqgNoiseObsPrefix t a := fun _ ↦ rfl
          ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, hs, hv, hw, lqgNoiseState_smul, lqgNoiseObs_smul, hpref,
            Matrix.mulVec_smul]
          ring }
    have hgauss_pair :
        HasGaussianLaw (fun ω ↦ (fun i ↦ xtilde_t ω i, fun r ↦ η_prefix_t ω r)) μ :=
      hxvw_gauss.map_fun Φ_lin.toContinuousLinearMap
    exact ⟨L_t, hxt_lp, hxt_0, hη_lp, hgauss_pair.indepFun_of_covariance_eval hcov⟩
  exact ⟨fun t ↦ Classical.choose (h_each t), fun t ↦ Classical.choose_spec (h_each t)⟩

/-- Policy-independent baseline expected LQG cost comprising initial-state Riccati cost,
process-noise Riccati cost, and irreducible Kalman estimation-error quadratic cost. -/
noncomputable def lqgBaselineCost
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (x₀ : Ω → EuclideanSpace ℝ n) (v : Fin T → Ω → EuclideanSpace ℝ n)
    (w : Fin T → Ω → EuclideanSpace ℝ p)
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ) : ℝ :=
  (∫ ω, (x₀ ω).ofLp ⬝ᵥ (lqgRiccatiMatrix A B Q R P 0 *ᵥ (x₀ ω).ofLp) ∂μ) +
    (∑ t : Fin T, ∫ ω, (v t ω).ofLp ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp) ∂μ) +
    ∑ t : Fin T,
      let xtilde_t : Ω → n → ℝ := fun ω ↦
        (fun i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)) -
          L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
            (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
      ∫ ω, (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde_t ω) ⬝ᵥ
        (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde_t ω)) ∂μ

/-- **Stochastic Separation Principle for Expected Quadratic Cost**: for any measurable causal
output-feedback policy `π` with finite `expectedQuadraticCostENNReal`, the expected quadratic cost
equals `lqgBaselineCost` plus the nonnegative feedback mismatch integral
$\sum_{t=0}^{T-1} \mathbb{E}[\|u_t + K^{\mathrm{LQR}}_t \hat{x}_t\|_{H_t}^2]$. -/
theorem expectedQuadraticCost_eq_baseline_add_feedback
    {T : ℕ} {n m p Ω : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t))
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀m : Measurable x₀) (hvm : ∀ t, Measurable (v t)) (hwm : ∀ t, Measurable (w t))
    (hx₀g : HasGaussianLaw x₀ μ) (hvg : ∀ t, HasGaussianLaw (v t) μ)
    (hwg : ∀ t, HasGaussianLaw (w t) μ) (hv0 : ∀ t, ∫ ω, v t ω ∂μ = 0)
    (hind_xv : iIndepFun (Option.elim · x₀ v) μ)
    (hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω))
    (L_est : (t : Fin T) → Matrix n (Fin (t + 1) × p) ℝ)
    (hL : ∀ t : Fin T,
      let x_noise_t : Ω → n → ℝ :=
        fun ω i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)
      let η_prefix_t : Ω → Fin (t + 1) × p → ℝ :=
        fun ω ↦ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
          (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
      let xtilde_t : Ω → n → ℝ := fun ω ↦ x_noise_t ω - L_est t *ᵥ η_prefix_t ω
      (∀ i, MemLp (fun ω ↦ xtilde_t ω i) 2 μ) ∧
      (∀ i, ∫ ω, xtilde_t ω i ∂μ = 0) ∧
      (∀ r, MemLp (fun ω ↦ η_prefix_t ω r) 2 μ) ∧
      (xtilde_t ⟂ᵢ[μ] η_prefix_t))
    (hfin : expectedQuadraticCostENNReal μ P Q R A B C π
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) ≠ ⊤) :
    let traj := fun ω ↦ closedLoopTraj A B C π
      (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)
    let xhat : Fin T → Ω → n → ℝ := fun t ω ↦
      tvStateRollout A B 0 (traj ω).2.1 0 t.castSucc +
        L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
          (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
    let z : Fin T → Ω → m → ℝ := fun t ω ↦
      (traj ω).2.1 t + lqgStateFeedbackGain A B Q R P t *ᵥ xhat t ω
    expectedQuadraticCost μ P Q R A B C π
        (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      lqgBaselineCost μ P Q R A B C x₀ v w L_est +
        ∑ t : Fin T, ∫ ω, z t ω ⬝ᵥ (lqgControlHessian A B Q R P t *ᵥ z t ω) ∂μ := by
  intro traj xhat z
  obtain ⟨hx_mem, hu_mem, _⟩ :=
    memLp_closedLoopTraj_of_expectedQuadraticCostENNReal_ne_top
      A B C hπ hP hQ hR hx₀m hvm hwm hx₀g hvg hwg hfin
  let xtilde : Fin T → Ω → n → ℝ := fun t ω ↦
    (fun i ↦ lqgNoiseState A (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)) -
      L_est t *ᵥ lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
        (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))
  have hx_split : ∀ t ω, (traj ω).1 t.castSucc = xhat t ω + xtilde t ω := fun t ω ↦ by
    funext i
    simp only [xhat, xtilde, Pi.add_apply, Pi.sub_apply]
    have h1 := congrFun (closedLoopTraj_state_eq_tvStateRollout A B C π
      (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)) t.castSucc
    have h2 := congrFun (tvStateRollout_eq_ctrl_add_noise A B (x₀ ω).ofLp
      (traj ω).2.1 (fun s ↦ (v s ω).ofLp) t.castSucc) i
    have h3 := tvStateRollout_noise_eq_batch A B (x₀ ω).ofLp
      (fun s ↦ (v s ω).ofLp) t.castSucc i
    rw [congrFun h1 i, h2]
    rw [Pi.add_apply, h3, ← lqgNoiseState_def]
    ring
  have hpath : ∀ ω, quadraticTrajectoryCost P Q R (traj ω).1 (traj ω).2.1 =
      (x₀ ω).ofLp ⬝ᵥ (lqgRiccatiMatrix A B Q R P 0 *ᵥ (x₀ ω).ofLp) +
        ∑ t : Fin T, (v t ω).ofLp ⬝ᵥ (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp) +
        2 * ∑ t : Fin T, (A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t) ⬝ᵥ
          (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp) +
        ∑ t : Fin T, z t ω ⬝ᵥ (lqgControlHessian A B Q R P t *ᵥ z t ω) +
        2 * ∑ t : Fin T, z t ω ⬝ᵥ
          (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω)) +
        ∑ t : Fin T, (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω) ⬝ᵥ
          (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω)) := by
    intro ω
    have hcomp := quadraticTrajectoryCost_eq_disturbed_completion_of_squares
      A B hP hQ hR (x₀ ω).ofLp (traj ω).2.1 (fun s ↦ (v s ω).ofLp)
    have hst : tvStateRollout A B (x₀ ω).ofLp (traj ω).2.1 (fun s ↦ (v s ω).ofLp) = (traj ω).1 :=
      (closedLoopTraj_state_eq_tvStateRollout A B C π _ _ _).symm
    rw [hst] at hcomp
    have hquad : ∀ t : Fin T,
        ((traj ω).2.1 t + lqgStateFeedbackGain A B Q R P t *ᵥ (traj ω).1 t.castSucc) ⬝ᵥ
          (lqgControlHessian A B Q R P t *ᵥ
            ((traj ω).2.1 t + lqgStateFeedbackGain A B Q R P t *ᵥ (traj ω).1 t.castSucc)) =
          z t ω ⬝ᵥ (lqgControlHessian A B Q R P t *ᵥ z t ω) +
            2 * (z t ω ⬝ᵥ (lqgControlHessian A B Q R P t *ᵥ
              (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω))) +
            (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω) ⬝ᵥ
              (lqgControlHessian A B Q R P t *ᵥ
                (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω)) := by
      intro t
      have harg : (traj ω).2.1 t + lqgStateFeedbackGain A B Q R P t *ᵥ (traj ω).1 t.castSucc =
          z t ω + lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω := by
        rw [hx_split t ω, Matrix.mulVec_add]; simp only [z]; abel
      rw [harg, symm_add_dotProduct_mulVec_add (isSymm_lqgControlHessian A B hP hQ hR t)]
    simp_rw [hquad, Finset.sum_add_distrib, ← Finset.mul_sum] at hcomp
    rw [hcomp]; ring
  have hz_mem : ∀ t i, MemLp (fun ω ↦ z t ω i) 2 μ := fun t i ↦ by
    have hxhat_mem : ∀ j, MemLp (fun ω ↦ xhat t ω j) 2 μ := fun j ↦ by
      have heq : (fun ω ↦ xhat t ω j) = fun ω ↦ (traj ω).1 t.castSucc j - xtilde t ω j := by
        funext ω; rw [hx_split t ω]; simp
      rw [heq]; exact (hx_mem t.castSucc j).sub ((hL t).1 j)
    exact (hu_mem t i).add (memLp_mulVec_coord (lqgStateFeedbackGain A B Q R P t) hxhat_mem i)
  have hi0 : Integrable (fun ω ↦ (x₀ ω).ofLp ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P 0 *ᵥ (x₀ ω).ofLp)) μ :=
    integrable_quadForm_of_memLp _ (memLp_coord_of_hasGaussianLaw hx₀g)
      (memLp_coord_of_hasGaussianLaw hx₀g)
  have hi1 : ∀ t, Integrable (fun ω ↦ (v t ω).ofLp ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp)) μ := fun t ↦
    integrable_quadForm_of_memLp _ (memLp_coord_of_hasGaussianLaw (hvg t))
      (memLp_coord_of_hasGaussianLaw (hvg t))
  have hi2 : ∀ t, Integrable (fun ω ↦ (A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t) ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp)) μ := fun t ↦
    integrable_quadForm_of_memLp _
      (fun i ↦ (memLp_mulVec_coord (A t) (hx_mem t.castSucc) i).add
        (memLp_mulVec_coord (B t) (hu_mem t) i))
      (memLp_coord_of_hasGaussianLaw (hvg t))
  have hi3 : ∀ t, Integrable (fun ω ↦ z t ω ⬝ᵥ (lqgControlHessian A B Q R P t *ᵥ z t ω)) μ :=
    fun t ↦ integrable_quadForm_of_memLp _ (hz_mem t) (hz_mem t)
  have hi4 : ∀ t, Integrable (fun ω ↦ z t ω ⬝ᵥ
      (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω))) μ :=
    fun t ↦ by
      simp_rw [Matrix.mulVec_mulVec]
      exact integrable_quadForm_of_memLp _ (hz_mem t) (hL t).1
  have hi5 : ∀ t, Integrable (fun ω ↦ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω) ⬝ᵥ
      (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω))) μ :=
    fun t ↦ integrable_quadForm_of_memLp _
      (memLp_mulVec_coord _ (hL t).1) (memLp_mulVec_coord _ (hL t).1)
  have hcross1 : ∀ t, ∫ ω, (A t *ᵥ (traj ω).1 t.castSucc + B t *ᵥ (traj ω).2.1 t) ⬝ᵥ
      (lqgRiccatiMatrix A B Q R P (t.val + 1) *ᵥ (v t ω).ofLp) ∂μ = 0 := fun t ↦
    integral_lqgCrossTerm_eq_zero A B C hπ hP hQ hR hx₀m hvm hwm hx₀g hvg hwg hv0
      hind_xv hind_xvw hfin t
  have hcross2 : ∀ t, ∫ ω, z t ω ⬝ᵥ
      (lqgControlHessian A B Q R P t *ᵥ (lqgStateFeedbackGain A B Q R P t *ᵥ xtilde t ω)) ∂μ =
      0 := by
    intro t
    obtain ⟨fx, fu, hfx, hfu, hagree⟩ := exists_measurable_ctrl_and_input_of_prefix A B C hπ t
    let φ : (Fin (t + 1) × p → ℝ) → m → ℝ :=
      fun η ↦ fu η + lqgStateFeedbackGain A B Q R P t *ᵥ (fx η + L_est t *ᵥ η)
    have hφ_m : Measurable φ :=
      hfu.add (measurable_mulVec _ (hfx.add (measurable_mulVec _ measurable_id)))
    have hφ_eq : (fun ω ↦ φ (lqgNoiseObsPrefix t (lqgNoiseObs A C (x₀ ω).ofLp
        (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)))) = z t := by
      funext ω
      obtain ⟨hx_a, hu_a⟩ := hagree (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp)
      simp only [φ, z, xhat]; rw [hu_a, hx_a]
    obtain ⟨hxt_lp, hxt_0, _, hind_pair⟩ := hL t
    have hind_z : z t ⟂ᵢ[μ] xtilde t := by
      rw [← hφ_eq]; exact hind_pair.symm.comp hφ_m measurable_id
    simp_rw [Matrix.mulVec_mulVec]
    exact integral_dotProduct_eq_zero_of_indepFun _ (hz_mem t) hxt_lp hxt_0 hind_z
  have hs : ∀ (f : Fin T → Ω → ℝ), (∀ a, Integrable (f a) μ) →
      Integrable (fun ω ↦ ∑ a : Fin T, f a ω) μ :=
    fun f hf ↦ (integrable_and_integral_finset_sum_fun Finset.univ fun a _ ↦ hf a).1
  have hs_eq : ∀ (f : Fin T → Ω → ℝ), (∀ a, Integrable (f a) μ) →
      ∫ ω, (∑ a : Fin T, f a ω) ∂μ = ∑ a : Fin T, ∫ ω, f a ω ∂μ :=
    fun f hf ↦ (integrable_and_integral_finset_sum_fun Finset.univ fun a _ ↦ hf a).2
  rw [expectedQuadraticCost_def]
  change ∫ ω, quadraticTrajectoryCost P Q R (traj ω).1 (traj ω).2.1 ∂μ = _
  simp_rw [hpath]
  have ha1 := integrable_add₂ hi0 (hs _ hi1)
  have ha2 := integrable_add₂ ha1 ((hs _ hi2).const_mul 2)
  have ha3 := integrable_add₂ ha2 (hs _ hi3)
  have ha4 := integrable_add₂ ha3 ((hs _ hi4).const_mul 2)
  rw [integral_add₂ ha4 (hs _ hi5), integral_add₂ ha3 ((hs _ hi4).const_mul 2),
    integral_add₂ ha2 (hs _ hi3), integral_add₂ ha1 ((hs _ hi2).const_mul 2),
    integral_add₂ hi0 (hs _ hi1),
    hs_eq _ hi1, integral_const_mul,
    hs_eq _ hi2, hs_eq _ hi3,
    integral_const_mul, hs_eq _ hi4,
    hs_eq _ hi5]
  simp only [hcross1, hcross2, Finset.sum_const_zero, mul_zero, add_zero]
  dsimp only [lqgBaselineCost, xtilde]
  ring

/-- Non-vacuity witness on `T = 1, n = m = p = Fin 1` for orthogonal Kalman estimation under
standard Gaussian disturbances. -/
theorem exists_gaussianLQG_separation_fin_one_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1))
      (v w : Fin 1 → Ω → EuclideanSpace ℝ (Fin 1))
      (L_est : (t : Fin 1) → Matrix (Fin 1) (Fin (t + 1) × Fin 1) ℝ),
      HasGaussianLaw x₀ μ ∧
      ∀ t : Fin 1,
        (fun ω ↦ (fun i ↦ lqgNoiseState (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (t.castSucc, i)) -
          L_est t *ᵥ lqgNoiseObsPrefix t
            (lqgNoiseObs (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
              (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))) ⟂ᵢ[μ]
        (fun ω ↦ lqgNoiseObsPrefix t
          (lqgNoiseObs (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
            (x₀ ω).ofLp (fun s ↦ (v s ω).ofLp) (fun s ↦ (w s ω).ofLp))) := by
  let I := Option (Fin 1) ⊕ Fin 1
  let E := EuclideanSpace ℝ (Fin 1)
  let g1 : Measure E := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Ω := I → E
  let μ : Measure Ω := Measure.pi (fun _ : I ↦ g1)
  let x₀ : Ω → E := fun ω ↦ ω (Sum.inl none)
  let v : Fin 1 → Ω → E := fun t ω ↦ ω (Sum.inl (some t))
  let w : Fin 1 → Ω → E := fun t ω ↦ ω (Sum.inr t)
  have hlaw : ∀ i : I, HasLaw (fun ω : Ω ↦ ω i) g1 μ := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (μ := fun _ : I ↦ g1) i).map_eq }
  have hgauss : ∀ i : I, HasGaussianLaw (fun ω : Ω ↦ ω i) μ := fun i ↦ (hlaw i).hasGaussianLaw
  have hzero : ∀ i : I, ∫ ω, ω i ∂μ = 0 := fun i ↦ by
    rw [(hlaw i).integral_eq, integral_id_multivariateGaussian]
  have hind_all : iIndepFun (fun i (ω : Ω) ↦ ω i) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_xv : iIndepFun (Option.elim · x₀ v) μ := by
    have hpre := hind_all.precomp Sum.inl_injective
    convert hpre using 1; funext o ω; rcases o <;> rfl
  have hind_w : iIndepFun w μ := hind_all.precomp Sum.inr_injective
  have hind_xvw : (fun ω ↦ (x₀ ω, fun t ↦ v t ω)) ⟂ᵢ[μ] (fun ω t ↦ w t ω) := by
    let S₁ : Finset I := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset I := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, Finset.disjoint_left]
    have hfin := hind_all.indepFun_finset S₁ S₂ hdisj (fun i ↦ measurable_pi_apply i)
    let f₁ : (S₁ → E) → E × (Fin 1 → E) := fun q ↦
      (q ⟨Sum.inl none, Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩,
       fun t ↦ q ⟨Sum.inl (some t), Finset.mem_map.mpr ⟨some t, Finset.mem_univ _, rfl⟩⟩)
    let f₂ : (S₂ → E) → (Fin 1 → E) := fun q t ↦
      q ⟨Sum.inr t, Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
    have hf₁ : Measurable f₁ :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hfin.comp hf₁ hf₂
  obtain ⟨L_est, hL⟩ := exists_kalmanEstimator_of_gaussian
    (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (hgauss _) (fun _ ↦ hgauss _) (fun _ ↦ hgauss _)
    (hzero _) (fun _ ↦ hzero _) (fun _ ↦ hzero _)
    hind_xv hind_w hind_xvw
  exact ⟨Ω, inferInstance, μ, inferInstance, x₀, v, w, L_est, hgauss _, fun t ↦ (hL t).2.2.2⟩

end OrthogonalKalmanAndSeparation

end Optimization
