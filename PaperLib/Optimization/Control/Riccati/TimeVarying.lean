module

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Finite-Horizon Time-Varying LQR with Cross-Terms and Matrix Trajectories
Time-varying discrete-time finite-horizon linear-quadratic regulation (LQR) with stagewise
state-input cross-terms $C^{\mathrm{xu}}_k$, over canonical `Matrix` carriers on $\mathbb{R}$
and commutative semirings, handling empty index types (`IsEmpty n`, `IsEmpty m`, `IsEmpty p`)
without extra hypotheses:

- **Time-varying state and matrix trajectories**: `Matrix.ltvControlTrajectory` starting at an
  arbitrary initial step $k_0 \in \mathbb{N}$ ($x_k = x_0$ for $k \le k_0$,
  $x_{k+1} = A_k x_k + B_k u_k$ for $k \ge k_0$), its matrix-valued counterpart
  `Matrix.ltvControlMatrixTrajectory`, causal congruence, columnwise characterization, and bridges
  to `PaperLib.Dynamics.stateRollout` and time-invariant `Matrix.controlTrajectory`.
- **Cross-term stage cost and time-varying Riccati recursion**: `Matrix.stageQuadCost`,
  `Matrix.stageCostBlock`, `Matrix.tvLqrControlHessian`, `Matrix.tvLqrGain`,
  `Matrix.tvRiccatiStep`, and backward recursion `Matrix.tvRiccatiMatrix` from terminal weight
  $S_f$ at horizon $N$.
- **Single-step completion of squares & Joseph representation**: vector and matrix completion of
  squares, pointwise Bellman optimality, symmetric positive-semidefinite Joseph representation,
  and propagation of positive semidefiniteness along `Matrix.tvRiccatiMatrix`.
- **Finite-horizon dynamic programming (vector & Frobenius matrix forms)**: exact
  completion-of-squares telescoping on `[k₀, N)`, global optimality, and **uniqueness** of the
  optimal feedback trajectory and controls for both vector LQR and matrix-valued Frobenius LQR
  (`Matrix.tvLqrMatrixFiniteCost`), plus recovery of `Matrix.lqrFiniteCost` when time-invariant
  with zero cross-terms and `k₀ = 0`, and `Fin 2` witnesses.

## Main declarations

- `Matrix.ltvControlTrajectory`, `Matrix.ltvControlMatrixTrajectory`,
  `Matrix.ltvControlTrajectory_eq_stateRollout`, `Matrix.ltvControlTrajectory_const_eq`.
- `Matrix.stageQuadCost`, `Matrix.stageCostBlock`, `Matrix.tvLqrControlHessian`,
  `Matrix.tvLqrGain`, `Matrix.tvRiccatiStep`, `Matrix.tvRiccatiMatrix`,
  `Matrix.tvLqrFiniteCost`, `Matrix.tvLqrMatrixFiniteCost`.
- `Matrix.posDef_tvLqrControlHessian`, `Matrix.tv_lqr_step_completion_of_squares`,
  `Matrix.tv_lqr_matrix_joseph_completion_of_squares`, `Matrix.tvRiccatiStep_eq_joseph`,
  `Matrix.posSemidef_tvRiccatiStep`, `Matrix.posSemidef_tvRiccatiMatrix`.
- `Matrix.tvLqrFiniteCost_eq_completion_of_squares`, `Matrix.tvLqrOptimalTrajectory`,
  `Matrix.tvLqrOptimalControl`, `Matrix.tvLqrFiniteCost_lqrOptimalControl`,
  `Matrix.tvLqrFiniteCost_lqrOptimalControl_le`, `Matrix.tvLqrFiniteCost_eq_optimal_iff`.
- `Matrix.tvLqrOptimalMatrixTrajectory`, `Matrix.tvLqrOptimalMatrixControl`,
  `Matrix.tvLqrMatrixFiniteCost_eq_sum_cols`,
  `Matrix.tvLqrMatrixFiniteCost_optimal_le`, `Matrix.tvLqrMatrixFiniteCost_eq_optimal_iff`,
  `Matrix.tvLqrFiniteCost_const_zero_cross_eq`.
- `Matrix.exists_tvLqr_indefinite_stageBlock_neg_cost_fin2`.

## References

* Antoine P. Leeman, Johannes Köhler, Florian Messerer, Amon Lahr, Moritz Diehl, et al., *Fast
  System Level Synthesis: Robust Model Predictive Control using Riccati Recursions*,
  arXiv:2401.13762 (2024) (source licensed under CC BY 4.0). -/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa only [star_trivial] using h x

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ x)) : M₁ = M₂ :=
  open scoped MatrixOrder in
  le_antisymm
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₂.sub h₁) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₁.sub h₂) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_transpose_mulVec_comm {n m : Type*} [Fintype n] [Fintype m]
    (C : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    u ⬝ᵥ (Cᵀ *ᵥ x) = x ⬝ᵥ (C *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma trace_transpose_mul_mul_eq_sum_cols {q p : Type*} [Fintype q] [Fintype p]
    (M : Matrix q p ℝ) (S : Matrix q q ℝ) :
    (Mᵀ * S * M).trace = ∑ i : p, (fun r ↦ M r i) ⬝ᵥ (S *ᵥ fun r ↦ M r i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma isSymm_of_posSemidef_stageBlock {n m : Type*} {Cx : Matrix n n ℝ}
    {Cxu : Matrix n m ℝ} {Cu : Matrix m m ℝ}
    (hM : (Matrix.fromBlocks Cx Cxu Cxuᵀ Cu).PosSemidef) :
    Cx.IsSymm ∧ Cu.IsSymm := by
  have hsym : (Matrix.fromBlocks Cx Cxu Cxuᵀ Cu).IsSymm := hM.isHermitian.isSymm
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hsym.eq (Sum.inl i)) (Sum.inl j)
    simpa using hij
  · ext i j
    have hij := congr_fun (congr_fun hsym.eq (Sum.inr i)) (Sum.inr j)
    simpa using hij

end PrivateHelpers

/-! ### 1. Time-varying linear state and matrix trajectories -/

section LtvTrajectories

variable {R n m p : Type*} [Semiring R] [Fintype n] [Fintype m]

/-- Discrete-time linear time-varying (LTV) vector state trajectory starting at time `k₀` with
state `x₀`: `x k = x₀` for `k ≤ k₀`, and `x (k + 1) = A k *ᵥ x k + B k *ᵥ u k` for `k ≥ k₀`. -/
@[expose] def ltvControlTrajectory (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (x₀ : n → R) (u : ℕ → m → R) : ℕ → n → R
  | 0 => x₀
  | k + 1 => if k < k₀ then x₀ else A k *ᵥ ltvControlTrajectory A B k₀ x₀ u k + B k *ᵥ u k

/-- Structural `Nat.rec` characterization of `Matrix.ltvControlTrajectory`. -/
theorem ltvControlTrajectory_def (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (x₀ : n → R) (u : ℕ → m → R) :
    ltvControlTrajectory A B k₀ x₀ u =
      Nat.rec x₀ (fun k xk ↦ if k < k₀ then x₀ else A k *ᵥ xk + B k *ᵥ u k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ltvControlTrajectory, ih]

/-- At `k = 0`, `Matrix.ltvControlTrajectory` equals `x₀`. -/
@[simp, grind =]
lemma ltvControlTrajectory_zero (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (x₀ : n → R) (u : ℕ → m → R) :
    ltvControlTrajectory A B k₀ x₀ u 0 = x₀ := rfl

/-- At `k + 1`, `Matrix.ltvControlTrajectory` equals `x₀` if `k < k₀` and otherwise advances by
`A k *ᵥ x k + B k *ᵥ u k`. -/
@[simp, grind =]
lemma ltvControlTrajectory_succ (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    ltvControlTrajectory A B k₀ x₀ u (k + 1) =
      if k < k₀ then x₀ else A k *ᵥ ltvControlTrajectory A B k₀ x₀ u k + B k *ᵥ u k := rfl

/-- For any `k ≤ k₀`, `Matrix.ltvControlTrajectory` equals `x₀`. -/
theorem ltvControlTrajectory_of_le (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) {k₀ k : ℕ}
    (hk : k ≤ k₀) (x₀ : n → R) (u : ℕ → m → R) :
    ltvControlTrajectory A B k₀ x₀ u k = x₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [ltvControlTrajectory_succ, Nat.lt_of_succ_le hk]

/-- For `k₀ ≤ k`, `Matrix.ltvControlTrajectory` advances by `A k *ᵥ x k + B k *ᵥ u k`. -/
theorem ltvControlTrajectory_succ_of_le (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) {k₀ k : ℕ}
    (hk : k₀ ≤ k) (x₀ : n → R) (u : ℕ → m → R) :
    ltvControlTrajectory A B k₀ x₀ u (k + 1) =
      A k *ᵥ ltvControlTrajectory A B k₀ x₀ u k + B k *ᵥ u k := by
  simp [ltvControlTrajectory_succ, not_lt_of_ge hk]

/-- From zero initial state under zero control, `Matrix.ltvControlTrajectory` vanishes. -/
theorem ltvControlTrajectory_zero_init_zero_control (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (k₀ k : ℕ) : ltvControlTrajectory A B k₀ 0 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => by_cases hk : k < k₀ <;> simp [ltvControlTrajectory_succ, hk, ih]

/-- Joint additivity of `Matrix.ltvControlTrajectory` in initial state and control sequence. -/
theorem ltvControlTrajectory_add (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (x₀ y₀ : n → R) (u v : ℕ → m → R) (k : ℕ) :
    ltvControlTrajectory A B k₀ (x₀ + y₀) (u + v) k =
      ltvControlTrajectory A B k₀ x₀ u k + ltvControlTrajectory A B k₀ y₀ v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlTrajectory_succ, hk]
    · simp only [ltvControlTrajectory_succ, hk, ↓reduceIte, ih, Pi.add_apply, mulVec_add]
      abel

/-- Joint scalar homogeneity of `Matrix.ltvControlTrajectory` over a commutative semiring. -/
theorem ltvControlTrajectory_smul {R' : Type*} [CommSemiring R'] (A : ℕ → Matrix n n R')
    (B : ℕ → Matrix n m R') (k₀ : ℕ) (c : R') (x₀ : n → R') (u : ℕ → m → R') (k : ℕ) :
    ltvControlTrajectory A B k₀ (c • x₀) (c • u) k = c • ltvControlTrajectory A B k₀ x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlTrajectory_succ, hk]
    · simp [ltvControlTrajectory_succ, hk, ih, mulVec_smul, smul_add]

/-- Joint negation of `Matrix.ltvControlTrajectory` over a ring. -/
theorem ltvControlTrajectory_neg {R' : Type*} [Ring R'] (A : ℕ → Matrix n n R')
    (B : ℕ → Matrix n m R') (k₀ : ℕ) (x₀ : n → R') (u : ℕ → m → R') (k : ℕ) :
    ltvControlTrajectory A B k₀ (-x₀) (-u) k = -ltvControlTrajectory A B k₀ x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlTrajectory_succ, hk]
    · simp [ltvControlTrajectory_succ, hk, ih, mulVec_neg, add_comm]

/-- Joint subtraction of `Matrix.ltvControlTrajectory` over a ring. -/
theorem ltvControlTrajectory_sub {R' : Type*} [Ring R'] (A : ℕ → Matrix n n R')
    (B : ℕ → Matrix n m R') (k₀ : ℕ) (x₀ y₀ : n → R') (u v : ℕ → m → R') (k : ℕ) :
    ltvControlTrajectory A B k₀ (x₀ - y₀) (u - v) k =
      ltvControlTrajectory A B k₀ x₀ u k - ltvControlTrajectory A B k₀ y₀ v k := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ltvControlTrajectory_add, ltvControlTrajectory_neg,
    ← sub_eq_add_neg]

/-- Superposition decomposition into unforced response plus zero-state forced response. -/
theorem ltvControlTrajectory_eq_zero_control_add_zero_init (A : ℕ → Matrix n n R)
    (B : ℕ → Matrix n m R) (k₀ : ℕ) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    ltvControlTrajectory A B k₀ x₀ u k =
      ltvControlTrajectory A B k₀ x₀ 0 k + ltvControlTrajectory A B k₀ 0 u k := by
  simpa using ltvControlTrajectory_add A B k₀ x₀ 0 0 u k

/-- Time-shift semigroup law for `Matrix.ltvControlTrajectory` starting at `k₀ = 0`. -/
theorem ltvControlTrajectory_add_time (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) (N k : ℕ) :
    ltvControlTrajectory A B 0 x₀ u (N + k) =
      ltvControlTrajectory (fun j ↦ A (N + j)) (fun j ↦ B (N + j)) 0
        (ltvControlTrajectory A B 0 x₀ u N) (fun j ↦ u (N + j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ltvControlTrajectory_succ_of_le A B (Nat.zero_le _),
      ltvControlTrajectory_succ_of_le _ _ (Nat.zero_le _), ih]

/-- Strict causality of `Matrix.ltvControlTrajectory`: state `k` depends only on `u t` for
`k₀ ≤ t < k`. -/
theorem ltvControlTrajectory_congr {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R} {k₀ : ℕ}
    {x₀ : n → R} {u₁ u₂ : ℕ → m → R} {k : ℕ} (hu : ∀ t, k₀ ≤ t → t < k → u₁ t = u₂ t) :
    ltvControlTrajectory A B k₀ x₀ u₁ k = ltvControlTrajectory A B k₀ x₀ u₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlTrajectory_succ, hk]
    · have hk₀ : k₀ ≤ k := not_lt.mp hk
      rw [ltvControlTrajectory_succ_of_le A B hk₀, ltvControlTrajectory_succ_of_le A B hk₀,
        ih (fun t ht htk ↦ hu t ht (Nat.lt_succ_of_lt htk)), hu k hk₀ (Nat.lt_succ_self k)]

/-- Congruence of `Matrix.ltvControlTrajectory` under agreement of `(A, B, u)` on `k₀ ≤ t < k`. -/
theorem ltvControlTrajectory_congr_sys {A₁ A₂ : ℕ → Matrix n n R} {B₁ B₂ : ℕ → Matrix n m R}
    {k₀ : ℕ} {x₀ : n → R} {u₁ u₂ : ℕ → m → R} {k : ℕ}
    (hA : ∀ t, k₀ ≤ t → t < k → A₁ t = A₂ t) (hB : ∀ t, k₀ ≤ t → t < k → B₁ t = B₂ t)
    (hu : ∀ t, k₀ ≤ t → t < k → u₁ t = u₂ t) :
    ltvControlTrajectory A₁ B₁ k₀ x₀ u₁ k = ltvControlTrajectory A₂ B₂ k₀ x₀ u₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlTrajectory_succ, hk]
    · have hk₀ : k₀ ≤ k := not_lt.mp hk
      rw [ltvControlTrajectory_succ_of_le A₁ B₁ hk₀, ltvControlTrajectory_succ_of_le A₂ B₂ hk₀,
        ih (fun t ht htk ↦ hA t ht (Nat.lt_succ_of_lt htk))
          (fun t ht htk ↦ hB t ht (Nat.lt_succ_of_lt htk))
          (fun t ht htk ↦ hu t ht (Nat.lt_succ_of_lt htk)),
        hA k hk₀ (Nat.lt_succ_self k), hB k hk₀ (Nat.lt_succ_self k),
        hu k hk₀ (Nat.lt_succ_self k)]

/-- Any sequence `z` satisfying `z (k + 1) = A k *ᵥ z k + B k *ᵥ u k` for `k < H` agrees with
`Matrix.ltvControlTrajectory A B 0 (z 0) u k` for all `k ≤ H`. -/
theorem ltvControlTrajectory_eq_of_rec {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R}
    {u : ℕ → m → R} {z : ℕ → n → R} {H : ℕ}
    (hz : ∀ k < H, z (k + 1) = A k *ᵥ z k + B k *ᵥ u k) :
    ∀ k ≤ H, z k = ltvControlTrajectory A B 0 (z 0) u k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < H := Nat.lt_of_succ_le hk
    rw [hz k hk', ltvControlTrajectory_succ_of_le A B (Nat.zero_le k), ih hk'.le]

/-- When `k₀ = 0`, `Matrix.ltvControlTrajectory` equals `PaperLib.Dynamics.stateRollout`. -/
theorem ltvControlTrajectory_eq_stateRollout (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) :
    ltvControlTrajectory A B 0 x₀ u =
      PaperLib.Dynamics.stateRollout (fun k x v ↦ A k *ᵥ x + B k *ᵥ v) x₀ u := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For time-invariant `(A, B)` and `k₀ = 0`, `Matrix.ltvControlTrajectory` recovers
`Matrix.controlTrajectory`. -/
theorem ltvControlTrajectory_const_eq {R' : Type*} [CommRing R'] (A : Matrix n n R')
    (B : Matrix n m R') (x₀ : n → R') (u : ℕ → m → R') :
    ltvControlTrajectory (fun _ ↦ A) (fun _ ↦ B) 0 x₀ u = controlTrajectory A B x₀ u := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Discrete-time LTV matrix state trajectory starting at `k₀` with initial matrix `X₀`:
`X k = X₀` for `k ≤ k₀`, and `X (k + 1) = A k * X k + B k * U k` for `k ≥ k₀`. -/
@[expose] def ltvControlMatrixTrajectory (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) : ℕ → Matrix n p R
  | 0 => X₀
  | k + 1 =>
    if k < k₀ then X₀ else A k * ltvControlMatrixTrajectory A B k₀ X₀ U k + B k * U k

/-- Structural `Nat.rec` characterization of `Matrix.ltvControlMatrixTrajectory`. -/
theorem ltvControlMatrixTrajectory_def (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) :
    ltvControlMatrixTrajectory A B k₀ X₀ U =
      Nat.rec X₀ (fun k Xk ↦ if k < k₀ then X₀ else A k * Xk + B k * U k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ltvControlMatrixTrajectory, ih]

@[simp, grind =]
lemma ltvControlMatrixTrajectory_zero (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) :
    ltvControlMatrixTrajectory A B k₀ X₀ U 0 = X₀ := rfl

@[simp, grind =]
lemma ltvControlMatrixTrajectory_succ (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) (k : ℕ) :
    ltvControlMatrixTrajectory A B k₀ X₀ U (k + 1) =
      if k < k₀ then X₀ else A k * ltvControlMatrixTrajectory A B k₀ X₀ U k + B k * U k := rfl

/-- For any `k ≤ k₀`, `Matrix.ltvControlMatrixTrajectory` equals `X₀`. -/
theorem ltvControlMatrixTrajectory_of_le (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) {k₀ k : ℕ}
    (hk : k ≤ k₀) (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) :
    ltvControlMatrixTrajectory A B k₀ X₀ U k = X₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [ltvControlMatrixTrajectory_succ, Nat.lt_of_succ_le hk]

/-- For `k₀ ≤ k`, `Matrix.ltvControlMatrixTrajectory` advances by `A k * X k + B k * U k`. -/
theorem ltvControlMatrixTrajectory_succ_of_le (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    {k₀ k : ℕ} (hk : k₀ ≤ k) (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) :
    ltvControlMatrixTrajectory A B k₀ X₀ U (k + 1) =
      A k * ltvControlMatrixTrajectory A B k₀ X₀ U k + B k * U k := by
  simp [ltvControlMatrixTrajectory_succ, not_lt_of_ge hk]

/-- Column `i` of `Matrix.ltvControlMatrixTrajectory` equals `Matrix.ltvControlTrajectory` applied
to column `i` of `X₀` and columns `i` of `U`. -/
theorem ltvControlMatrixTrajectory_col (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (k₀ : ℕ)
    (X₀ : Matrix n p R) (U : ℕ → Matrix m p R) (k : ℕ) (i : p) :
    (fun r ↦ ltvControlMatrixTrajectory A B k₀ X₀ U k r i) =
      ltvControlTrajectory A B k₀ (fun r ↦ X₀ r i) (fun t r ↦ U t r i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < k₀
    · simp [ltvControlMatrixTrajectory_succ, ltvControlTrajectory_succ, hk]
    · ext r
      rw [ltvControlMatrixTrajectory_succ_of_le A B (not_lt.mp hk),
        ltvControlTrajectory_succ_of_le A B (not_lt.mp hk), ← ih]
      simp [Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- Strict causality of `Matrix.ltvControlMatrixTrajectory`: step `k` depends only on `U t` for
`k₀ ≤ t < k`. -/
theorem ltvControlMatrixTrajectory_congr {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R} {k₀ : ℕ}
    {X₀ : Matrix n p R} {U₁ U₂ : ℕ → Matrix m p R} {k : ℕ}
    (hU : ∀ t, k₀ ≤ t → t < k → U₁ t = U₂ t) :
    ltvControlMatrixTrajectory A B k₀ X₀ U₁ k = ltvControlMatrixTrajectory A B k₀ X₀ U₂ k := by
  ext r i
  have hcol := ltvControlTrajectory_congr (A := A) (B := B) (k₀ := k₀)
    (x₀ := fun s ↦ X₀ s i) (u₁ := fun t s ↦ U₁ t s i) (u₂ := fun t s ↦ U₂ t s i)
    (fun t ht htk ↦ by rw [hU t ht htk])
  have h1 := congr_fun (ltvControlMatrixTrajectory_col A B k₀ X₀ U₁ k i) r
  have h2 := congr_fun (ltvControlMatrixTrajectory_col A B k₀ X₀ U₂ k i) r
  exact (h1.trans (congr_fun hcol r)).trans h2.symm

end LtvTrajectories

/-! ### 2. Stage cost, block cost matrix, Riccati operator, and finite-horizon objectives -/

section StageAndRiccatiDefs

variable {n m p : Type*}

/-- Quadratic stage cost with cross-term $C^{\mathrm{xu}}$:
$x \cdot C^{\mathrm{x}} x + 2\, x \cdot C^{\mathrm{xu}} u + u \cdot C^{\mathrm{u}} u$. -/
@[expose] def stageQuadCost [Fintype n] [Fintype m] (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ)
    (Cu : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ (Cx *ᵥ x) + 2 * (x ⬝ᵥ (Cxu *ᵥ u)) + u ⬝ᵥ (Cu *ᵥ u)

theorem stageQuadCost_def [Fintype n] [Fintype m] (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ)
    (Cu : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    stageQuadCost Cx Cxu Cu x u =
      x ⬝ᵥ (Cx *ᵥ x) + 2 * (x ⬝ᵥ (Cxu *ᵥ u)) + u ⬝ᵥ (Cu *ᵥ u) := rfl

@[simp, grind =]
lemma stageQuadCost_zero_cross [Fintype n] [Fintype m] (Cx : Matrix n n ℝ) (Cu : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    stageQuadCost Cx 0 Cu x u = x ⬝ᵥ (Cx *ᵥ x) + u ⬝ᵥ (Cu *ᵥ u) := by
  simp [stageQuadCost_def]

/-- Symmetric block stage-cost matrix $\begin{bmatrix} C^{\mathrm{x}} & C^{\mathrm{xu}} \\
(C^{\mathrm{xu}})^\top & C^{\mathrm{u}} \end{bmatrix}$. -/
@[expose] def stageCostBlock (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks Cx Cxu Cxuᵀ Cu

theorem stageCostBlock_def (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) :
    stageCostBlock Cx Cxu Cu = Matrix.fromBlocks Cx Cxu Cxuᵀ Cu := rfl

@[simp, grind =]
lemma stageCostBlock_apply_inl_inl (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ)
    (i j : n) : stageCostBlock Cx Cxu Cu (Sum.inl i) (Sum.inl j) = Cx i j := rfl

@[simp, grind =]
lemma stageCostBlock_apply_inl_inr (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ)
    (i : n) (j : m) : stageCostBlock Cx Cxu Cu (Sum.inl i) (Sum.inr j) = Cxu i j := rfl

@[simp, grind =]
lemma stageCostBlock_apply_inr_inl (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ)
    (i : m) (j : n) : stageCostBlock Cx Cxu Cu (Sum.inr i) (Sum.inl j) = Cxu j i := rfl

@[simp, grind =]
lemma stageCostBlock_apply_inr_inr (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ)
    (i j : m) : stageCostBlock Cx Cxu Cu (Sum.inr i) (Sum.inr j) = Cu i j := rfl

/-- Evaluation of `Matrix.stageCostBlock` on `Sum.elim x u` equals `Matrix.stageQuadCost`. -/
theorem sumElim_dotProduct_stageCostBlock_mulVec [Fintype n] [Fintype m] (Cx : Matrix n n ℝ)
    (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (stageCostBlock Cx Cxu Cu *ᵥ Sum.elim x u) =
      stageQuadCost Cx Cxu Cu x u := by
  rw [stageCostBlock_def, stageQuadCost_def]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    transpose_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hcross : (∑ i : m, ∑ j : n, u i * (Cxu j i * x j)) =
      ∑ j : n, ∑ i : m, x j * (Cxu j i * u i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross]
  have h2 : ∑ j : n, ∑ i : m, x j * (Cxu j i * u i) +
      ∑ j : n, ∑ i : m, x j * (Cxu j i * u i) =
      ∑ j : n, ∑ i : m, 2 * (x j * (Cxu j i * u i)) := by
    simp only [two_mul, Finset.sum_add_distrib]
  linarith [h2]

/-- Symmetry of `Matrix.stageCostBlock` when `Cx` and `Cu` are symmetric. -/
theorem isSymm_stageCostBlock {Cx : Matrix n n ℝ} (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ}
    (hCx : Cx.IsSymm) (hCu : Cu.IsSymm) : (stageCostBlock Cx Cxu Cu).IsSymm := by
  rw [stageCostBlock_def, IsSymm, fromBlocks_transpose, hCx.eq, hCu.eq, transpose_transpose]

/-- Positive semidefiniteness of `Matrix.stageCostBlock` with zero cross-term when `Cx` and
`Cu` are positive semidefinite. -/
theorem posSemidef_stageCostBlock_zero_cross [Finite n] [Finite m] {Cx : Matrix n n ℝ}
    {Cu : Matrix m m ℝ} (hCx : Cx.PosSemidef) (hCu : Cu.PosSemidef) :
    (stageCostBlock Cx 0 Cu).PosSemidef := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_stageCostBlock 0 hCx.isHermitian.isSymm hCu.isHermitian.isSymm) fun z ↦ ?_
  have hz : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) := by
    ext r; cases r <;> rfl
  rw [hz, sumElim_dotProduct_stageCostBlock_mulVec, stageQuadCost_zero_cross]
  exact add_nonneg (posSemidef_quad_nonneg hCx _) (posSemidef_quad_nonneg hCu _)

/-- Frobenius norm squared of `C * Matrix.fromRows X U` when
`Cᵀ * C = stageCostBlock Cx Cxu Cu`. -/
theorem frobenius_norm_sq_stageBlock_mul [Fintype n] [Fintype m] [Fintype p] {q : Type*}
    [Fintype q] (C : Matrix q (n ⊕ m) ℝ) {Cx : Matrix n n ℝ} {Cxu : Matrix n m ℝ}
    {Cu : Matrix m m ℝ} (hC : Cᵀ * C = stageCostBlock Cx Cxu Cu) (X : Matrix n p ℝ)
    (U : Matrix m p ℝ) :
    ‖C * Matrix.fromRows X U‖ ^ 2 =
      ∑ i : p, stageQuadCost Cx Cxu Cu (fun r ↦ X r i) (fun r ↦ U r i) := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Cᵀ, hC, ← Matrix.mul_assoc, trace_transpose_mul_mul_eq_sum_cols]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (fun r : n ⊕ m ↦ Matrix.fromRows X U r i) =
      Sum.elim (fun r ↦ X r i) (fun r ↦ U r i) := by
    ext r; cases r <;> rfl
  rw [hcol, sumElim_dotProduct_stageCostBlock_mulVec]

section WithFintype
variable [Fintype n]

/-- The **LQR control-Hessian matrix** with time-varying `(B, Cu, S)`:
$H_u(B, C^{\mathrm{u}}, S) = C^{\mathrm{u}} + B^\top S B \in M_m(\mathbb{R})$. -/
@[expose] def tvLqrControlHessian (B : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    Matrix m m ℝ :=
  Cu + Bᵀ * S * B

theorem tvLqrControlHessian_def (B : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    tvLqrControlHessian B Cu S = Cu + Bᵀ * S * B := rfl

@[simp, grind =]
lemma tvLqrControlHessian_apply (B : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ)
    (i j : m) : tvLqrControlHessian B Cu S i j = (Cu + Bᵀ * S * B) i j := rfl

theorem isSymm_tvLqrControlHessian (B : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hCu : Cu.IsSymm) (hS : S.IsSymm) : (tvLqrControlHessian B Cu S).IsSymm :=
  hCu.add (isSymm_transpose_mul_mul B hS)

theorem posDef_tvLqrControlHessian (B : Matrix n m ℝ) {Cu : Matrix m m ℝ}
    {S : Matrix n n ℝ} (hCu : Cu.PosDef) (hS : S.PosSemidef) :
    (tvLqrControlHessian B Cu S).PosDef := by
  rw [tvLqrControlHessian_def]
  exact hCu.add_posSemidef (posSemidef_transpose_mul_mul B hS)

theorem isUnit_tvLqrControlHessian [Fintype m] [DecidableEq m] (B : Matrix n m ℝ)
    {Cu : Matrix m m ℝ} {S : Matrix n n ℝ} (hCu : Cu.PosDef) (hS : S.PosSemidef) :
    IsUnit (tvLqrControlHessian B Cu S) :=
  (posDef_tvLqrControlHessian B hCu hS).isUnit

end WithFintype

section WithFintypeNM
variable [Fintype n] [Fintype m]

/-- The **time-varying Kalman–LQR feedback gain** (with negative sign absorbed, so $u = K x$):
$K(A, B, C^{\mathrm{xu}}, C^{\mathrm{u}}, S) = -(C^{\mathrm{u}} + B^\top S B)^{-1}
((C^{\mathrm{xu}})^\top + B^\top S A) \in M_{m \times n}(\mathbb{R})$. -/
@[expose] noncomputable def tvLqrGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) : Matrix m n ℝ :=
  -((tvLqrControlHessian B Cu S)⁻¹ * (Cxuᵀ + Bᵀ * S * A))

theorem tvLqrGain_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Cxu : Matrix n m ℝ)
    (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    tvLqrGain A B Cxu Cu S = -((tvLqrControlHessian B Cu S)⁻¹ * (Cxuᵀ + Bᵀ * S * A)) := rfl

@[simp, grind =]
lemma tvLqrGain_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Cxu : Matrix n m ℝ)
    (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) (i : m) (j : n) :
    tvLqrGain A B Cxu Cu S i j =
      (-((tvLqrControlHessian B Cu S)⁻¹ * (Cxuᵀ + Bᵀ * S * A))) i j := rfl

@[simp, grind =]
lemma tvLqrGain_zero_cross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    tvLqrGain A B 0 Cu S = -lqrGain A B Cu S := by
  simp [tvLqrGain_def, lqrGain_def, tvLqrControlHessian_def, lqrControlHessian_def]

theorem tvLqrControlHessian_mul_tvLqrGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hH : IsUnit (tvLqrControlHessian B Cu S)) :
    tvLqrControlHessian B Cu S * tvLqrGain A B Cxu Cu S = -(Cxuᵀ + Bᵀ * S * A) := by
  rw [tvLqrGain_def, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH), Matrix.one_mul]

theorem transpose_tvLqrGain_mul_tvLqrControlHessian [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hCu : Cu.IsSymm) (hS : S.IsSymm) (hH : IsUnit (tvLqrControlHessian B Cu S)) :
    (tvLqrGain A B Cxu Cu S)ᵀ * tvLqrControlHessian B Cu S = -(Cxu + Aᵀ * S * B) := by
  have htr := congrArg Matrix.transpose (tvLqrControlHessian_mul_tvLqrGain A B Cxu hH)
  rwa [Matrix.transpose_mul, (isSymm_tvLqrControlHessian B hCu hS).eq, Matrix.transpose_neg,
    Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, ← Matrix.mul_assoc] at htr

/-- One-step **time-varying discrete-time Riccati operator** with cross-term $C^{\mathrm{xu}}$:
$\mathcal{T}(S) = C^{\mathrm{x}} + A^\top S A + (C^{\mathrm{xu}} + A^\top S B) K$. -/
@[expose] noncomputable def tvRiccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Cx + Aᵀ * S * A + (Cxu + Aᵀ * S * B) * tvLqrGain A B Cxu Cu S

theorem tvRiccatiStep_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    tvRiccatiStep A B Cx Cxu Cu S =
      Cx + Aᵀ * S * A + (Cxu + Aᵀ * S * B) * tvLqrGain A B Cxu Cu S := rfl

@[simp, grind =]
lemma tvRiccatiStep_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cx : Matrix n n ℝ) (Cxu : Matrix n m ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ)
    (i j : n) :
    tvRiccatiStep A B Cx Cxu Cu S i j =
      (Cx + Aᵀ * S * A + (Cxu + Aᵀ * S * B) * tvLqrGain A B Cxu Cu S) i j := rfl

@[simp, grind =]
lemma tvRiccatiStep_zero_cross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Cx : Matrix n n ℝ) (Cu : Matrix m m ℝ) (S : Matrix n n ℝ) :
    tvRiccatiStep A B Cx 0 Cu S = riccatiStep A B Cx Cu S := by
  simp only [tvRiccatiStep_def, riccatiStep_def, tvLqrGain_zero_cross, zero_add, Matrix.mul_neg,
    lqrGain_def, lqrControlHessian_def, ← sub_eq_add_neg, Matrix.mul_assoc]

theorem isSymm_tvRiccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Cx : Matrix n n ℝ} (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hCx : Cx.IsSymm) (hCu : Cu.IsSymm) (hS : S.IsSymm) :
    (tvRiccatiStep A B Cx Cxu Cu S).IsSymm := by
  rw [tvRiccatiStep_def, tvLqrGain_def, Matrix.mul_neg, ← sub_eq_add_neg]
  refine (hCx.add (isSymm_transpose_mul_mul A hS)).sub ?_
  have htr : (Cxuᵀ + Bᵀ * S * A)ᵀ = Cxu + Aᵀ * S * B := by
    rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, ← Matrix.mul_assoc]
  rw [← htr, ← Matrix.mul_assoc]
  exact isSymm_transpose_mul_mul (Cxuᵀ + Bᵀ * S * A) (isSymm_tvLqrControlHessian B hCu hS).inv

/-- Backward **time-varying Riccati recursion** from terminal cost $S_f$ at horizon $N$:
$S_k = S_f$ for $k \ge N$, and $S_k = \mathcal{T}_k(S_{k+1})$ for $k < N$. -/
@[expose] noncomputable def tvRiccatiMatrix [DecidableEq m] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (N k : ℕ) : Matrix n n ℝ :=
  if k < N then
    tvRiccatiStep (A k) (B k) (Cx k) (Cxu k) (Cu k)
      (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))
  else Sf
termination_by N - k

theorem tvRiccatiMatrix_of_le [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) {N k : ℕ} (hk : N ≤ k) :
    tvRiccatiMatrix A B Cx Cxu Cu Sf N k = Sf := by
  rw [tvRiccatiMatrix]; simp [not_lt_of_ge hk]

@[simp, grind =]
lemma tvRiccatiMatrix_self [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (N : ℕ) :
    tvRiccatiMatrix A B Cx Cxu Cu Sf N N = Sf :=
  tvRiccatiMatrix_of_le A B Cx Cxu Cu Sf le_rfl

theorem tvRiccatiMatrix_of_lt [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) {N k : ℕ} (hk : k < N) :
    tvRiccatiMatrix A B Cx Cxu Cu Sf N k =
      tvRiccatiStep (A k) (B k) (Cx k) (Cxu k) (Cu k)
        (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) := by
  conv_lhs => rw [tvRiccatiMatrix]
  simp [hk]

/-- Horizon-tail congruence of `Matrix.tvRiccatiMatrix`: step `k` depends only on the system and
cost matrices at indices `k ≤ j < N`. -/
theorem tvRiccatiMatrix_congr [DecidableEq m] {A₁ A₂ : ℕ → Matrix n n ℝ}
    {B₁ B₂ : ℕ → Matrix n m ℝ} {Cx₁ Cx₂ : ℕ → Matrix n n ℝ} {Cxu₁ Cxu₂ : ℕ → Matrix n m ℝ}
    {Cu₁ Cu₂ : ℕ → Matrix m m ℝ} (Sf : Matrix n n ℝ) {N k : ℕ}
    (hA : ∀ j, k ≤ j → j < N → A₁ j = A₂ j) (hB : ∀ j, k ≤ j → j < N → B₁ j = B₂ j)
    (hCx : ∀ j, k ≤ j → j < N → Cx₁ j = Cx₂ j)
    (hCxu : ∀ j, k ≤ j → j < N → Cxu₁ j = Cxu₂ j)
    (hCu : ∀ j, k ≤ j → j < N → Cu₁ j = Cu₂ j) :
    tvRiccatiMatrix A₁ B₁ Cx₁ Cxu₁ Cu₁ Sf N k =
      tvRiccatiMatrix A₂ B₂ Cx₂ Cxu₂ Cu₂ Sf N k := by
  suffices ∀ d k, N - k = d →
      (∀ j, k ≤ j → j < N → A₁ j = A₂ j) → (∀ j, k ≤ j → j < N → B₁ j = B₂ j) →
      (∀ j, k ≤ j → j < N → Cx₁ j = Cx₂ j) → (∀ j, k ≤ j → j < N → Cxu₁ j = Cxu₂ j) →
      (∀ j, k ≤ j → j < N → Cu₁ j = Cu₂ j) →
      tvRiccatiMatrix A₁ B₁ Cx₁ Cxu₁ Cu₁ Sf N k =
        tvRiccatiMatrix A₂ B₂ Cx₂ Cxu₂ Cu₂ Sf N k from this (N - k) k rfl hA hB hCx hCxu hCu
  intro d; induction d with
  | zero =>
    intro k hk _ _ _ _ _
    simp only [tvRiccatiMatrix_of_le _ _ _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hk)]
  | succ d ih =>
    intro k hk hAk hBk hCxk hCxuk hCuk
    have hkN : k < N := by omega
    rw [tvRiccatiMatrix_of_lt _ _ _ _ _ _ hkN, tvRiccatiMatrix_of_lt _ _ _ _ _ _ hkN,
      hAk k le_rfl hkN, hBk k le_rfl hkN, hCxk k le_rfl hkN, hCxuk k le_rfl hkN,
      hCuk k le_rfl hkN, ih (k + 1) (by omega)
        (fun j hj₁ ↦ hAk j (Nat.le_of_succ_le hj₁))
        (fun j hj₁ ↦ hBk j (Nat.le_of_succ_le hj₁))
        (fun j hj₁ ↦ hCxk j (Nat.le_of_succ_le hj₁))
        (fun j hj₁ ↦ hCxuk j (Nat.le_of_succ_le hj₁))
        (fun j hj₁ ↦ hCuk j (Nat.le_of_succ_le hj₁))]

/-- Symmetry of every backward iterate `Matrix.tvRiccatiMatrix` when stage and terminal state/input
weights are symmetric on `j < N`. -/
theorem isSymm_tvRiccatiMatrix [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Cx : ℕ → Matrix n n ℝ} (Cxu : ℕ → Matrix n m ℝ) {Cu : ℕ → Matrix m m ℝ}
    {Sf : Matrix n n ℝ} {N : ℕ} (hCx : ∀ k < N, (Cx k).IsSymm)
    (hCu : ∀ k < N, (Cu k).IsSymm) (hSf : Sf.IsSymm) (k : ℕ) :
    (tvRiccatiMatrix A B Cx Cxu Cu Sf N k).IsSymm := by
  suffices ∀ d k, N - k = d → (tvRiccatiMatrix A B Cx Cxu Cu Sf N k).IsSymm from
    this (N - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk; rw [tvRiccatiMatrix_of_le _ _ _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hk)]; exact hSf
  | succ d ih =>
    intro k hk; have hkN : k < N := by omega
    rw [tvRiccatiMatrix_of_lt _ _ _ _ _ _ hkN]
    exact isSymm_tvRiccatiStep (A k) (B k) (Cxu k) (hCx k hkN) (hCu k hkN) (ih (k + 1) (by omega))

/-- Finite-horizon time-varying LQR cost on $[k_0, N]$ with stage cross-terms $C^{\mathrm{xu}}_k$
and terminal weight $S_f$. -/
@[expose] def tvLqrFiniteCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico k₀ N,
      stageQuadCost (Cx k) (Cxu k) (Cu k) (ltvControlTrajectory A B k₀ x₀ u k) (u k)) +
    ltvControlTrajectory A B k₀ x₀ u N ⬝ᵥ (Sf *ᵥ ltvControlTrajectory A B k₀ x₀ u N)

theorem tvLqrFiniteCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u =
      (∑ k ∈ Finset.Ico k₀ N,
          stageQuadCost (Cx k) (Cxu k) (Cu k) (ltvControlTrajectory A B k₀ x₀ u k) (u k)) +
        ltvControlTrajectory A B k₀ x₀ u N ⬝ᵥ (Sf *ᵥ ltvControlTrajectory A B k₀ x₀ u N) := rfl

@[simp, grind =]
lemma tvLqrFiniteCost_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) {k₀ N : ℕ} (hNk : N ≤ k₀) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u = x₀ ⬝ᵥ (Sf *ᵥ x₀) := by
  rw [tvLqrFiniteCost_def, Finset.Ico_eq_empty (not_lt_of_ge hNk), Finset.sum_empty, zero_add,
    ltvControlTrajectory_of_le A B hNk]

/-- Locality of `Matrix.tvLqrFiniteCost`: two controls agreeing on `k₀ ≤ k < N` yield the same
cost. -/
theorem tvLqrFiniteCost_congr {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Cx : ℕ → Matrix n n ℝ} {Cxu : ℕ → Matrix n m ℝ} {Cu : ℕ → Matrix m m ℝ}
    {Sf : Matrix n n ℝ} {k₀ N : ℕ} {x₀ : n → ℝ} {u v : ℕ → m → ℝ}
    (huv : ∀ k, k₀ ≤ k → k < N → u k = v k) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u =
      tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ v := by
  rw [tvLqrFiniteCost_def, tvLqrFiniteCost_def, ltvControlTrajectory_congr huv]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk0, hkN⟩ := Finset.mem_Ico.mp hk
  rw [huv k hk0 hkN, ltvControlTrajectory_congr fun j hj0 hjk ↦ huv j hj0 (lt_trans hjk hkN)]

/-- Nonnegativity of `Matrix.tvLqrFiniteCost` when stage block matrices on `[k₀, N)` and terminal
weight `Sf` are positive semidefinite. -/
theorem tvLqrFiniteCost_nonneg (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Cx : ℕ → Matrix n n ℝ} {Cxu : ℕ → Matrix n m ℝ} {Cu : ℕ → Matrix m m ℝ}
    {Sf : Matrix n n ℝ} {k₀ N : ℕ}
    (hM : ∀ k, k₀ ≤ k → k < N → (stageCostBlock (Cx k) (Cxu k) (Cu k)).PosSemidef)
    (hSf : Sf.PosSemidef) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    0 ≤ tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u := by
  rw [tvLqrFiniteCost_def]
  refine add_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (posSemidef_quad_nonneg hSf _)
  obtain ⟨hk0, hkN⟩ := Finset.mem_Ico.mp hk
  rw [← sumElim_dotProduct_stageCostBlock_mulVec]
  exact posSemidef_quad_nonneg (hM k hk0 hkN) _

/-- Matrix-valued finite-horizon time-varying LQR cost on $[k_0, N]$ using trace pairings of the
block stage quadratic forms. -/
@[expose] def tvLqrMatrixFiniteCost [Fintype p] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) (U : ℕ → Matrix m p ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico k₀ N,
      ((Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k))ᵀ *
        stageCostBlock (Cx k) (Cxu k) (Cu k) *
        Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k)).trace) +
    ((ltvControlMatrixTrajectory A B k₀ X₀ U N)ᵀ * Sf *
      ltvControlMatrixTrajectory A B k₀ X₀ U N).trace

theorem tvLqrMatrixFiniteCost_def [Fintype p] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) (U : ℕ → Matrix m p ℝ) :
    tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀ U =
      (∑ k ∈ Finset.Ico k₀ N,
          ((Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k))ᵀ *
            stageCostBlock (Cx k) (Cxu k) (Cu k) *
            Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k)).trace) +
        ((ltvControlMatrixTrajectory A B k₀ X₀ U N)ᵀ * Sf *
          ltvControlMatrixTrajectory A B k₀ X₀ U N).trace := rfl

/-- Column decomposition of `Matrix.tvLqrMatrixFiniteCost` as the sum of vector costs over
columns `i : p`. -/
theorem tvLqrMatrixFiniteCost_eq_sum_cols [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ)
    (U : ℕ → Matrix m p ℝ) :
    tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀ U =
      ∑ i : p, tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) (fun t r ↦ U t r i) := by
  rw [tvLqrMatrixFiniteCost_def]
  have hsum : (∑ k ∈ Finset.Ico k₀ N,
        ((Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k))ᵀ *
          stageCostBlock (Cx k) (Cxu k) (Cu k) *
          Matrix.fromRows (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k)).trace) =
      ∑ i : p, ∑ k ∈ Finset.Ico k₀ N,
        stageQuadCost (Cx k) (Cxu k) (Cu k)
          (ltvControlTrajectory A B k₀ (fun r ↦ X₀ r i) (fun t r ↦ U t r i) k)
          (fun r ↦ U k r i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [trace_transpose_mul_mul_eq_sum_cols]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : (fun r : n ⊕ m ↦ Matrix.fromRows
          (ltvControlMatrixTrajectory A B k₀ X₀ U k) (U k) r i) =
        Sum.elim (ltvControlTrajectory A B k₀ (fun r ↦ X₀ r i) (fun t r ↦ U t r i) k)
          (fun r ↦ U k r i) := by
      ext r
      cases r with
      | inl s => exact congr_fun (ltvControlMatrixTrajectory_col A B k₀ X₀ U k i) s
      | inr s => rfl
    rw [hcol, sumElim_dotProduct_stageCostBlock_mulVec]
  have hterm : ((ltvControlMatrixTrajectory A B k₀ X₀ U N)ᵀ * Sf *
        ltvControlMatrixTrajectory A B k₀ X₀ U N).trace =
      ∑ i : p,
        ltvControlTrajectory A B k₀ (fun r ↦ X₀ r i) (fun t r ↦ U t r i) N ⬝ᵥ
          (Sf *ᵥ ltvControlTrajectory A B k₀ (fun r ↦ X₀ r i) (fun t r ↦ U t r i) N) := by
    rw [trace_transpose_mul_mul_eq_sum_cols]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ltvControlMatrixTrajectory_col]
  rw [hsum, hterm, ← Finset.sum_add_distrib]
  rfl

end WithFintypeNM

end StageAndRiccatiDefs

/-! ### 3. Single-step completion of squares, Joseph form, and positive semidefiniteness -/

section StepCompletionAndJoseph

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Vector single-step completion of squares with cross-term $C^{\mathrm{xu}}$**:
when $C^{\mathrm{x}}, C^{\mathrm{u}}, S$ are symmetric, $C^{\mathrm{u}} \succ 0$, and $S \succeq 0$,
$\mathrm{stageQuadCost}\,C^{\mathrm{x}}\,C^{\mathrm{xu}}\,C^{\mathrm{u}}\,x\,u +
(A x + B u) \cdot S(A x + B u) = x \cdot \mathcal{T}(S) x + (u - K x) \cdot H_u(u - K x)$. -/
theorem tv_lqr_step_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Cx : Matrix n n ℝ} (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hCu : Cu.PosDef) (hS : S.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    stageQuadCost Cx Cxu Cu x u + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (S *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (tvRiccatiStep A B Cx Cxu Cu S *ᵥ x) +
        (u - tvLqrGain A B Cxu Cu S *ᵥ x) ⬝ᵥ
          (tvLqrControlHessian B Cu S *ᵥ (u - tvLqrGain A B Cxu Cu S *ᵥ x)) := by
  let Hu := tvLqrControlHessian B Cu S
  let K := tvLqrGain A B Cxu Cu S
  have hSsym : S.IsSymm := hS.isHermitian.isSymm
  have hCusym : Cu.IsSymm := hCu.isHermitian.isSymm
  have hHusym : Hu.IsSymm := isSymm_tvLqrControlHessian B hCusym hSsym
  have hHunit : IsUnit Hu := isUnit_tvLqrControlHessian B hCu hS
  have hHuK : Hu * K = -(Cxuᵀ + Bᵀ * S * A) := tvLqrControlHessian_mul_tvLqrGain A B Cxu hHunit
  have hKTHu : Kᵀ * Hu = -(Cxu + Aᵀ * S * B) :=
    transpose_tvLqrGain_mul_tvLqrControlHessian A B Cxu hCusym hSsym hHunit
  have hKTHuK : Kᵀ * Hu * K = -((Cxu + Aᵀ * S * B) * K) := by rw [hKTHu, Matrix.neg_mul]
  have hcross1 : x ⬝ᵥ (Cxu *ᵥ u) + (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ u)) = -(u ⬝ᵥ (Hu *ᵥ (K *ᵥ x))) := by
    rw [mulVec_mulVec x Hu K, hHuK, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec_comm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u Bᵀ (S *ᵥ (A *ᵥ x)), vecMul_transpose, hSsym.dotProduct_mulVec_comm]
    ring
  have hHu_u : u ⬝ᵥ (Hu *ᵥ u) = u ⬝ᵥ (Cu *ᵥ u) + u ⬝ᵥ ((Bᵀ * S * B) *ᵥ u) := by
    dsimp only [Hu]; rw [tvLqrControlHessian_def, add_mulVec, dotProduct_add]
  have hricc : x ⬝ᵥ (tvRiccatiStep A B Cx Cxu Cu S *ᵥ x) =
      x ⬝ᵥ (Cx *ᵥ x) + x ⬝ᵥ ((Aᵀ * S * A) *ᵥ x) - x ⬝ᵥ ((Kᵀ * Hu * K) *ᵥ x) := by
    rw [tvRiccatiStep_def, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hKTHuK,
      neg_mulVec, dotProduct_neg]
    ring
  have hSadd : (A *ᵥ x + B *ᵥ u) ⬝ᵥ (S *ᵥ (A *ᵥ x + B *ᵥ u)) =
      (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ x)) + 2 * ((A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ u))) +
        (B *ᵥ u) ⬝ᵥ (S *ᵥ (B *ᵥ u)) := by
    rw [hSsym.add_dotProduct_mulVec_add]; ring
  have hHu_sub : (u - K *ᵥ x) ⬝ᵥ (Hu *ᵥ (u - K *ᵥ x)) =
      u ⬝ᵥ (Hu *ᵥ u) - 2 * (u ⬝ᵥ (Hu *ᵥ (K *ᵥ x))) + (K *ᵥ x) ⬝ᵥ (Hu *ᵥ (K *ᵥ x)) := by
    rw [sub_eq_add_neg, hHusym.add_dotProduct_mulVec_add, mulVec_neg, dotProduct_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
    ring
  rw [stageQuadCost_def, hSadd, hHu_sub, hricc,
    ← dotProduct_transpose_mul_mul_mulVec A S x, ← dotProduct_transpose_mul_mul_mulVec B S u,
    ← dotProduct_transpose_mul_mul_mulVec K Hu x, hHu_u]
  linarith [hcross1]

/-- **Matrix Joseph completion-of-squares identity** for any candidate feedback gain `K`:
$\begin{bmatrix} I \\ K \end{bmatrix}^\top \mathrm{stageCostBlock}(C^{\mathrm{x}}, C^{\mathrm{xu}},
C^{\mathrm{u}}) \begin{bmatrix} I \\ K \end{bmatrix} + (A + B K)^\top S (A + B K) =
\mathcal{T}(S) + (K - K^\star)^\top H_u (K - K^\star)$. -/
theorem tv_lqr_matrix_joseph_completion_of_squares [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Cx : Matrix n n ℝ} (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ}
    {S : Matrix n n ℝ} (hCx : Cx.IsSymm) (hCu : Cu.PosDef) (hS : S.PosSemidef)
    (K : Matrix m n ℝ) :
    (Matrix.fromRows (1 : Matrix n n ℝ) K)ᵀ * stageCostBlock Cx Cxu Cu *
        Matrix.fromRows (1 : Matrix n n ℝ) K + (A + B * K)ᵀ * S * (A + B * K) =
      tvRiccatiStep A B Cx Cxu Cu S +
        (K - tvLqrGain A B Cxu Cu S)ᵀ * tvLqrControlHessian B Cu S *
          (K - tvLqrGain A B Cxu Cu S) := by
  have hCusym : Cu.IsSymm := hCu.isHermitian.isSymm
  have hSsym : S.IsSymm := hS.isHermitian.isSymm
  refine eq_of_isSymm_of_forall_dotProduct_mulVec_eq
    ((isSymm_transpose_mul_mul _ (isSymm_stageCostBlock Cxu hCx hCusym)).add
      (isSymm_transpose_mul_mul (A + B * K) hSsym))
    ((isSymm_tvRiccatiStep A B Cxu hCx hCusym hSsym).add
      (isSymm_transpose_mul_mul (K - tvLqrGain A B Cxu Cu S)
        (isSymm_tvLqrControlHessian B hCusym hSsym)))
    fun x ↦ ?_
  have hvec := tv_lqr_step_completion_of_squares A B (Cx := Cx) Cxu hCu hS x (K *ᵥ x)
  have hmul : (Matrix.fromRows (1 : Matrix n n ℝ) K) *ᵥ x = Sum.elim x (K *ᵥ x) := by
    ext r
    cases r with
    | inl i => simp [mulVec, dotProduct, Matrix.one_apply]
    | inr i => simp [mulVec, dotProduct]
  have hcl : A *ᵥ x + B *ᵥ (K *ᵥ x) = A *ᵥ x + (B * K) *ᵥ x := by
    rw [mulVec_mulVec]
  have hdiff : K *ᵥ x - tvLqrGain A B Cxu Cu S *ᵥ x = (K - tvLqrGain A B Cxu Cu S) *ᵥ x := by
    rw [sub_mulVec]
  simp only [add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec, hmul,
    sumElim_dotProduct_stageCostBlock_mulVec]
  rw [hcl, hdiff] at hvec
  exact hvec

/-- **Symmetric positive-semidefinite Joseph representation** of `Matrix.tvRiccatiStep`:
$\mathcal{T}(S) = \begin{bmatrix} I \\ K^\star \end{bmatrix}^\top \mathrm{stageCostBlock}
\begin{bmatrix} I \\ K^\star \end{bmatrix} + (A + B K^\star)^\top S (A + B K^\star)$. -/
theorem tvRiccatiStep_eq_joseph [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Cx : Matrix n n ℝ} (Cxu : Matrix n m ℝ) {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hCx : Cx.IsSymm) (hCu : Cu.PosDef) (hS : S.PosSemidef) :
    tvRiccatiStep A B Cx Cxu Cu S =
      (Matrix.fromRows (1 : Matrix n n ℝ) (tvLqrGain A B Cxu Cu S))ᵀ *
          stageCostBlock Cx Cxu Cu *
            Matrix.fromRows (1 : Matrix n n ℝ) (tvLqrGain A B Cxu Cu S) +
        (A + B * tvLqrGain A B Cxu Cu S)ᵀ * S * (A + B * tvLqrGain A B Cxu Cu S) := by
  have hj := tv_lqr_matrix_joseph_completion_of_squares A B Cxu hCx hCu hS
    (tvLqrGain A B Cxu Cu S)
  rw [sub_self, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hj
  exact hj.symm

/-- When `stageCostBlock Cx Cxu Cu` is positive semidefinite, `Cu` is positive definite, and
`S` is positive semidefinite, `tvRiccatiStep A B Cx Cxu Cu S` is positive semidefinite. -/
theorem posSemidef_tvRiccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Cx : Matrix n n ℝ} {Cxu : Matrix n m ℝ} {Cu : Matrix m m ℝ} {S : Matrix n n ℝ}
    (hM : (stageCostBlock Cx Cxu Cu).PosSemidef) (hCu : Cu.PosDef) (hS : S.PosSemidef) :
    (tvRiccatiStep A B Cx Cxu Cu S).PosSemidef := by
  classical
  have hCx : Cx.IsSymm := (isSymm_of_posSemidef_stageBlock hM).1
  rw [tvRiccatiStep_eq_joseph A B Cxu hCx hCu hS]
  exact (posSemidef_transpose_mul_mul _ hM).add (posSemidef_transpose_mul_mul _ hS)

/-- Every backward iterate `tvRiccatiMatrix A B Cx Cxu Cu Sf N k` is positive semidefinite when
each stage block `stageCostBlock (Cx t) (Cxu t) (Cu t) succeq 0`, `(Cu t).PosDef`, and
`Sf.PosSemidef`. -/
theorem posSemidef_tvRiccatiMatrix (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef) (N k : ℕ) :
    (tvRiccatiMatrix A B Cx Cxu Cu Sf N k).PosSemidef := by
  suffices ∀ d k : ℕ, N - k = d → (tvRiccatiMatrix A B Cx Cxu Cu Sf N k).PosSemidef from
    this (N - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk; rw [tvRiccatiMatrix_of_le A B Cx Cxu Cu Sf (Nat.le_of_sub_eq_zero hk)]; exact hSf
  | succ d ih =>
    intro k hk; have hkN : k < N := by omega
    rw [tvRiccatiMatrix_of_lt A B Cx Cxu Cu Sf hkN]
    exact posSemidef_tvRiccatiStep (A k) (B k) (hM k) (hCu k) (ih (k + 1) (by omega))

end StepCompletionAndJoseph

/-! ### 4. Finite-horizon dynamic programming (vector and matrix Frobenius forms) -/

section FiniteHorizonDP

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Finite-horizon LTV completion-of-squares identity** on $[k_0, N]$:
$J_{k_0, N}(x_0, u; S_f) = x_0 \cdot S_{k_0} x_0 +
\sum_{k=k_0}^{N-1} (u_k - K_k x_k) \cdot H_{u, k}(u_k - K_k x_k)$. -/
theorem tvLqrFiniteCost_eq_completion_of_squares (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u =
      x₀ ⬝ᵥ (tvRiccatiMatrix A B Cx Cxu Cu Sf N k₀ *ᵥ x₀) +
        ∑ k ∈ Finset.Ico k₀ N,
          (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k)
              (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
                ltvControlTrajectory A B k₀ x₀ u k) ⬝ᵥ
            (tvLqrControlHessian (B k) (Cu k)
                (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
              (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k)
                  (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
                    ltvControlTrajectory A B k₀ x₀ u k)) := by
  let x := ltvControlTrajectory A B k₀ x₀ u
  let S := tvRiccatiMatrix A B Cx Cxu Cu Sf N
  have hstep : ∀ k ∈ Finset.Ico k₀ N,
      stageQuadCost (Cx k) (Cxu k) (Cu k) (x k) (u k) =
        (x k ⬝ᵥ (S k *ᵥ x k) - x (k + 1) ⬝ᵥ (S (k + 1) *ᵥ x (k + 1))) +
          (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k) (S (k + 1)) *ᵥ x k) ⬝ᵥ
            (tvLqrControlHessian (B k) (Cu k) (S (k + 1)) *ᵥ
              (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k) (S (k + 1)) *ᵥ x k)) := fun k hk ↦ by
    obtain ⟨hk0, hkN⟩ := Finset.mem_Ico.mp hk
    have hcomp := tv_lqr_step_completion_of_squares (A k) (B k) (Cx := Cx k) (Cxu k) (hCu k)
      (posSemidef_tvRiccatiMatrix A B Cx Cxu Cu Sf hM hCu hSf N (k + 1)) (x k) (u k)
    have hxsucc : x (k + 1) = A k *ᵥ x k + B k *ᵥ u k :=
      ltvControlTrajectory_succ_of_le A B hk0 x₀ u
    have hSk : S k = tvRiccatiStep (A k) (B k) (Cx k) (Cxu k) (Cu k) (S (k + 1)) :=
      tvRiccatiMatrix_of_lt A B Cx Cxu Cu Sf hkN
    rw [hxsucc, hSk]; linarith
  have htele : ∀ M, k₀ ≤ M → M ≤ N →
      (∑ k ∈ Finset.Ico k₀ M, (x k ⬝ᵥ (S k *ᵥ x k) - x (k + 1) ⬝ᵥ (S (k + 1) *ᵥ x (k + 1)))) =
        x k₀ ⬝ᵥ (S k₀ *ᵥ x k₀) - x M ⬝ᵥ (S M *ᵥ x M) := by
    intro M hkM hMN; induction M with
    | zero => obtain rfl : k₀ = 0 := Nat.eq_zero_of_le_zero hkM; simp
    | succ M ih =>
      by_cases hlt : k₀ ≤ M
      · rw [Finset.sum_Ico_succ_top hlt, ih hlt (Nat.le_of_succ_le hMN)]; ring
      · obtain rfl : k₀ = M + 1 := by omega
        simp
  have hsum_eq :
      (∑ k ∈ Finset.Ico k₀ N, stageQuadCost (Cx k) (Cxu k) (Cu k) (x k) (u k)) =
        (∑ k ∈ Finset.Ico k₀ N, (x k ⬝ᵥ (S k *ᵥ x k) - x (k + 1) ⬝ᵥ (S (k + 1) *ᵥ x (k + 1)))) +
          ∑ k ∈ Finset.Ico k₀ N,
            (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k) (S (k + 1)) *ᵥ x k) ⬝ᵥ
              (tvLqrControlHessian (B k) (Cu k) (S (k + 1)) *ᵥ
                (u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k) (S (k + 1)) *ᵥ x k)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hstep
  rw [tvLqrFiniteCost_def]
  change (∑ k ∈ Finset.Ico k₀ N, stageQuadCost (Cx k) (Cxu k) (Cu k) (x k) (u k)) +
      x N ⬝ᵥ (Sf *ᵥ x N) = _
  have hxk0 : x k₀ = x₀ := ltvControlTrajectory_of_le A B le_rfl x₀ u
  have hSN : S N = Sf := tvRiccatiMatrix_self A B Cx Cxu Cu Sf N
  rw [hsum_eq, htele N hk₀N le_rfl, hxk0, hSN]; ring

/-- Optimal closed-loop state trajectory starting at `k₀` with initial state `x₀`. -/
@[expose] noncomputable def tvLqrOptimalTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k
    if k < k₀ then x₀
    else if k < N then
      (A k + B k * tvLqrGain (A k) (B k) (Cxu k) (Cu k)
        (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))) *ᵥ xk
    else A k *ᵥ xk

@[simp, grind =]
lemma tvLqrOptimalTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) :
    tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma tvLqrOptimalTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ (k + 1) =
      if k < k₀ then x₀
      else if k < N then
        (A k + B k * tvLqrGain (A k) (B k) (Cxu k) (Cu k)
          (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))) *ᵥ
            tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k
      else A k *ᵥ tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k := rfl

theorem tvLqrOptimalTrajectory_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) {k₀ k : ℕ} (hk : k ≤ k₀) (N : ℕ) (x₀ : n → ℝ) :
    tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k = x₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [tvLqrOptimalTrajectory_succ, Nat.lt_of_succ_le hk]

/-- Optimal closed-loop control sequence $u^\star_k = K_k x^\star_k$ for $k_0 \le k < N$ and $0$
otherwise. -/
@[expose] noncomputable def tvLqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (k : ℕ) : m → ℝ :=
  if k₀ ≤ k ∧ k < N then
    tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
      tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k
  else 0

theorem tvLqrOptimalControl_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀ k =
      if k₀ ≤ k ∧ k < N then
        tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
          tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k
      else 0 := rfl

@[simp, grind =]
lemma tvLqrOptimalControl_of_mem (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) {k₀ N k : ℕ} (hk₀ : k₀ ≤ k) (hkN : k < N) (x₀ : n → ℝ) :
    tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀ k =
      tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
        tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k := by
  simp [tvLqrOptimalControl_def, hk₀, hkN]

/-- The trajectory generated by `tvLqrOptimalControl` equals `tvLqrOptimalTrajectory`. -/
theorem ltvControlTrajectory_tvLqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ) (k₀ N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    ltvControlTrajectory A B k₀ x₀ (tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀) k =
      tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ltvControlTrajectory_succ, tvLqrOptimalTrajectory_succ]
    by_cases hk0 : k < k₀
    · simp [hk0]
    · have hk₀ : k₀ ≤ k := not_lt.mp hk0
      by_cases hkN : k < N
      · simp [hk0, hkN, ih, tvLqrOptimalControl_of_mem A B Cx Cxu Cu Sf hk₀ hkN,
          add_mulVec, mulVec_mulVec]
      · simp [hk0, hkN, ih, tvLqrOptimalControl_def]

/-- Optimal cost of `tvLqrOptimalControl` on $[k_0, N]$ equals $x_0 \cdot S_{k_0} x_0$. -/
theorem tvLqrFiniteCost_lqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (x₀ : n → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ (tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀) =
      x₀ ⬝ᵥ (tvRiccatiMatrix A B Cx Cxu Cu Sf N k₀ *ᵥ x₀) := by
  rw [tvLqrFiniteCost_eq_completion_of_squares A B Cx Cxu Cu Sf hM hCu hSf hk₀N,
    Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
  obtain ⟨hk0, hkN⟩ := Finset.mem_Ico.mp hk
  rw [tvLqrOptimalControl_of_mem A B Cx Cxu Cu Sf hk0 hkN,
    ltvControlTrajectory_tvLqrOptimalControl, sub_self, zero_dotProduct]

/-- **Global optimality of finite-horizon time-varying LQR feedback** on $[k_0, N]$. -/
theorem tvLqrFiniteCost_lqrOptimalControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ (tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀) ≤
      tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u := by
  rw [tvLqrFiniteCost_lqrOptimalControl A B Cx Cxu Cu Sf hM hCu hSf hk₀N,
    tvLqrFiniteCost_eq_completion_of_squares A B Cx Cxu Cu Sf hM hCu hSf hk₀N]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ posSemidef_quad_nonneg
    (posDef_tvLqrControlHessian (B k) (hCu k)
      (posSemidef_tvRiccatiMatrix A B Cx Cxu Cu Sf hM hCu hSf N (k + 1))).posSemidef _)

/-- **Uniqueness of the finite-horizon time-varying LQR optimal control** on $[k_0, N)$:
cost equality holds iff $u_k = u^\star_k$ for all $k_0 \le k < N$. -/
theorem tvLqrFiniteCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ) (Cu : ℕ → Matrix m m ℝ)
    (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀ u =
        tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N x₀
          (tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀) ↔
      ∀ k, k₀ ≤ k → k < N → u k = tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀ k := by
  rw [tvLqrFiniteCost_lqrOptimalControl A B Cx Cxu Cu Sf hM hCu hSf hk₀N,
    tvLqrFiniteCost_eq_completion_of_squares A B Cx Cxu Cu Sf hM hCu hSf hk₀N, add_eq_left]
  let v : ℕ → m → ℝ := fun k ↦
    u k - tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *ᵥ
      ltvControlTrajectory A B k₀ x₀ u k
  let H : ℕ → Matrix m m ℝ := fun k ↦
    tvLqrControlHessian (B k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))
  have hH_pos : ∀ k : ℕ, (H k).PosDef := fun k ↦
    posDef_tvLqrControlHessian (B k) (hCu k)
      (posSemidef_tvRiccatiMatrix A B Cx Cxu Cu Sf hM hCu hSf N (k + 1))
  have hnn : ∀ k ∈ Finset.Ico k₀ N, 0 ≤ v k ⬝ᵥ (H k *ᵥ v k) := fun k _ ↦
    posSemidef_quad_nonneg (hH_pos k).posSemidef (v k)
  change (∑ k ∈ Finset.Ico k₀ N, v k ⬝ᵥ (H k *ᵥ v k)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h k hk0 hkN ↦ ?_, fun h k hk ↦ ?_⟩
  · have hv0 : ∀ t, k₀ ≤ t → t < N → v t = 0 := fun t ht0 htN ↦
      (posDef_quad_eq_zero_iff (hH_pos t) (v t)).mp (h t (Finset.mem_Ico.mpr ⟨ht0, htN⟩))
    have htraj : ∀ t ≤ N,
        ltvControlTrajectory A B k₀ x₀ u t =
          tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ t := by
      intro t htN
      induction t with
      | zero => rfl
      | succ t ih =>
        by_cases ht0 : t < k₀
        · rw [ltvControlTrajectory_of_le A B ht0, tvLqrOptimalTrajectory_of_le A B Cx Cxu Cu Sf ht0]
        · have ht_ge : k₀ ≤ t := not_lt.mp ht0
          have ht_lt : t < N := Nat.lt_of_succ_le htN
          have iht := ih (Nat.le_of_lt ht_lt)
          have hvt : u t = tvLqrGain (A t) (B t) (Cxu t) (Cu t)
                (tvRiccatiMatrix A B Cx Cxu Cu Sf N (t + 1)) *ᵥ
                  tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N x₀ t := by
            have := sub_eq_zero.mp (hv0 t ht_ge ht_lt); rwa [iht] at this
          rw [ltvControlTrajectory_succ_of_le A B ht_ge, iht, hvt, tvLqrOptimalTrajectory_succ]
          simp [ht0, ht_lt, add_mulVec, mulVec_mulVec]
    have hvk := sub_eq_zero.mp (hv0 k hk0 hkN)
    rw [htraj k hkN.le] at hvk
    rwa [tvLqrOptimalControl_of_mem A B Cx Cxu Cu Sf hk0 hkN]
  · obtain ⟨hk0, hkN⟩ := Finset.mem_Ico.mp hk
    have htraj : ltvControlTrajectory A B k₀ x₀ u k =
        ltvControlTrajectory A B k₀ x₀ (tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N x₀) k :=
      ltvControlTrajectory_congr fun t ht htk ↦ h t ht (lt_trans htk hkN)
    rw [posDef_quad_eq_zero_iff (hH_pos k)]; dsimp only [v]
    rw [h k hk0 hkN, htraj, ltvControlTrajectory_tvLqrOptimalControl,
      tvLqrOptimalControl_of_mem A B Cx Cxu Cu Sf hk0 hkN, sub_self]

/-- Optimal matrix state trajectory `X_k` starting at `k₀` with initial matrix `X₀`. -/
@[expose] noncomputable def tvLqrOptimalMatrixTrajectory [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) :
    ℕ → Matrix n p ℝ
  | 0 => X₀
  | k + 1 =>
    let Xk := tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k
    if k < k₀ then X₀
    else if k < N then
      (A k + B k * tvLqrGain (A k) (B k) (Cxu k) (Cu k)
        (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))) * Xk
    else A k * Xk

@[simp, grind =]
lemma tvLqrOptimalMatrixTrajectory_zero [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) :
    tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ 0 = X₀ := rfl

@[simp, grind =]
lemma tvLqrOptimalMatrixTrajectory_succ [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) (k : ℕ) :
    tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ (k + 1) =
      if k < k₀ then X₀
      else if k < N then
        (A k + B k * tvLqrGain (A k) (B k) (Cxu k) (Cu k)
          (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1))) *
            tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k
      else A k * tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k := rfl

theorem tvLqrOptimalMatrixTrajectory_col [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) (k : ℕ)
    (i : p) :
    (fun r ↦ tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k r i) =
      tvLqrOptimalTrajectory A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tvLqrOptimalMatrixTrajectory_succ, tvLqrOptimalTrajectory_succ]
    by_cases hk0 : k < k₀
    · simp [hk0]
    · by_cases hkN : k < N <;>
      · ext r; simp only [hk0, ↓reduceIte, hkN]
        have hcol := congr_fun ih
        simp only [Matrix.mul_apply, mulVec, dotProduct] at hcol ⊢
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hcol s]

/-- Optimal matrix-valued feedback control $U^\star_k = K_k X^\star_k$ for $k_0 \le k < N$ and
$0$ otherwise. -/
@[expose] noncomputable def tvLqrOptimalMatrixControl [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ)
    (k : ℕ) : Matrix m p ℝ :=
  if k₀ ≤ k ∧ k < N then
    tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *
      tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k
  else 0

theorem tvLqrOptimalMatrixControl_def [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ)
    (k : ℕ) :
    tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ k =
      if k₀ ≤ k ∧ k < N then
        tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *
          tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k
      else 0 := rfl

@[simp, grind =]
lemma tvLqrOptimalMatrixControl_of_mem [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) {k₀ N k : ℕ} (hk₀ : k₀ ≤ k) (hkN : k < N)
    (X₀ : Matrix n p ℝ) :
    tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ k =
      tvLqrGain (A k) (B k) (Cxu k) (Cu k) (tvRiccatiMatrix A B Cx Cxu Cu Sf N (k + 1)) *
        tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k := by
  simp [tvLqrOptimalMatrixControl_def, hk₀, hkN]

theorem tvLqrOptimalMatrixControl_col [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ)
    (k : ℕ) (i : p) :
    (fun r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ k r i) =
      tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) k := by
  rw [tvLqrOptimalMatrixControl_def, tvLqrOptimalControl_def]
  by_cases h : k₀ ≤ k ∧ k < N
  · ext r; simp only [h, and_self, ↓reduceIte, mulVec, dotProduct, Matrix.mul_apply]
    have hcol := tvLqrOptimalMatrixTrajectory_col A B Cx Cxu Cu Sf k₀ N X₀ k i
    exact Finset.sum_congr rfl fun s _ ↦ by rw [congr_fun hcol s]
  · ext r; simp [h]

theorem ltvControlMatrixTrajectory_tvLqrOptimalMatrixControl [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ) (k₀ N : ℕ) (X₀ : Matrix n p ℝ) (k : ℕ) :
    ltvControlMatrixTrajectory A B k₀ X₀ (tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀) k =
      tvLqrOptimalMatrixTrajectory A B Cx Cxu Cu Sf k₀ N X₀ k := by
  ext r i
  rw [congr_fun (ltvControlMatrixTrajectory_col A B k₀ X₀ _ k i) r,
    congr_fun (tvLqrOptimalMatrixTrajectory_col A B Cx Cxu Cu Sf k₀ N X₀ k i) r]
  have heq : (fun t s ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t s i) =
      tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N (fun s ↦ X₀ s i) :=
    funext fun t ↦ tvLqrOptimalMatrixControl_col A B Cx Cxu Cu Sf k₀ N X₀ t i
  rw [heq, ltvControlTrajectory_tvLqrOptimalControl]

/-- **Global optimality of the matrix-valued finite-horizon time-varying LQR solution**. -/
theorem tvLqrMatrixFiniteCost_optimal_le [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (X₀ : Matrix n p ℝ) (U : ℕ → Matrix m p ℝ) :
    tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀
        (tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀) ≤
      tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀ U := by
  rw [tvLqrMatrixFiniteCost_eq_sum_cols, tvLqrMatrixFiniteCost_eq_sum_cols]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heq : (fun t r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t r i) =
      tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) :=
    funext fun t ↦ tvLqrOptimalMatrixControl_col A B Cx Cxu Cu Sf k₀ N X₀ t i
  rw [heq]
  exact tvLqrFiniteCost_lqrOptimalControl_le A B Cx Cxu Cu Sf hM hCu hSf hk₀N
    (fun r ↦ X₀ r i) (fun t r ↦ U t r i)

/-- **Uniqueness of the matrix-valued finite-horizon time-varying LQR optimal controller** on
$[k_0, N)$. -/
theorem tvLqrMatrixFiniteCost_eq_optimal_iff [Fintype p] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Cx : ℕ → Matrix n n ℝ) (Cxu : ℕ → Matrix n m ℝ)
    (Cu : ℕ → Matrix m m ℝ) (Sf : Matrix n n ℝ)
    (hM : ∀ t, (stageCostBlock (Cx t) (Cxu t) (Cu t)).PosSemidef)
    (hCu : ∀ t, (Cu t).PosDef) (hSf : Sf.PosSemidef)
    {k₀ N : ℕ} (hk₀N : k₀ ≤ N) (X₀ : Matrix n p ℝ) (U : ℕ → Matrix m p ℝ) :
    tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀ U =
        tvLqrMatrixFiniteCost A B Cx Cxu Cu Sf k₀ N X₀
          (tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀) ↔
      ∀ k, k₀ ≤ k → k < N → U k = tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ k := by
  rw [tvLqrMatrixFiniteCost_eq_sum_cols, tvLqrMatrixFiniteCost_eq_sum_cols]
  have heq_col : ∀ i : p,
      (fun t r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t r i) =
        tvLqrOptimalControl A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) := fun i ↦
    funext fun t ↦ tvLqrOptimalMatrixControl_col A B Cx Cxu Cu Sf k₀ N X₀ t i
  have hle : ∀ i ∈ (Finset.univ : Finset p),
      tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i)
          (fun t r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t r i) ≤
        tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) (fun t r ↦ U t r i) := fun i _ ↦ by
    rw [heq_col i]; exact tvLqrFiniteCost_lqrOptimalControl_le A B Cx Cxu Cu Sf hM hCu hSf hk₀N _ _
  have hsum_iff :
      (∑ i : p, tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) (fun t r ↦ U t r i)) =
          (∑ i : p, tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i)
            (fun t r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t r i)) ↔
        ∀ i ∈ (Finset.univ : Finset p),
          tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i) (fun t r ↦ U t r i) =
            tvLqrFiniteCost A B Cx Cxu Cu Sf k₀ N (fun r ↦ X₀ r i)
              (fun t r ↦ tvLqrOptimalMatrixControl A B Cx Cxu Cu Sf k₀ N X₀ t r i) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ sub_nonneg.mpr (hle i hi)]
    exact forall₂_congr fun i _ ↦ sub_eq_zero
  rw [hsum_iff]
  refine ⟨fun h k hk0 hkN ↦ ext fun r i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i); rw [heq_col i] at hi
    have hopt := (tvLqrFiniteCost_eq_optimal_iff A B Cx Cxu Cu Sf hM hCu hSf hk₀N
      (fun s ↦ X₀ s i) (fun t s ↦ U t s i)).mp hi k hk0 hkN
    rw [← heq_col i] at hopt; exact congr_fun hopt r
  · rw [heq_col i, tvLqrFiniteCost_eq_optimal_iff A B Cx Cxu Cu Sf hM hCu hSf hk₀N]
    intro k hk0 hkN; rw [← heq_col i, h k hk0 hkN]

omit [DecidableEq m] in
/-- Bridge recovering time-invariant `Matrix.lqrFiniteCost` when `k₀ = 0`, `A, B, Q, R` are
constant, and cross-terms vanish. -/
theorem tvLqrFiniteCost_const_zero_cross_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    tvLqrFiniteCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ R) Pf 0 N x₀ u =
      lqrFiniteCost A B Q R Pf N x₀ u := by
  simp only [tvLqrFiniteCost_def, lqrFiniteCost_def, Nat.Ico_zero_eq_range,
    ltvControlTrajectory_const_eq, stageQuadCost_zero_cross]

end FiniteHorizonDP

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

private def witnessStageBlockFin2 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.of fun i _ ↦ if i = 0 then 1 else 0)
    (Matrix.of fun _ j ↦ if j = 0 then 1 else 0) (Matrix.of fun _ _ ↦ (2 : ℝ))

private lemma witnessStageBlockFin2_posSemidef : witnessStageBlockFin2.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext a b; fin_cases a <;> fin_cases b <;> simp [witnessStageBlockFin2, Matrix.conjTranspose]
  · have hz : star z ⬝ᵥ (witnessStageBlockFin2 *ᵥ z) =
        (z (Sum.inl 0) + z (Sum.inr 0)) ^ 2 + z (Sum.inl 1) ^ 2 + z (Sum.inr 0) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, witnessStageBlockFin2, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply]
      norm_num [one_apply]; ring
    rw [hz]; positivity

/-- Positive witness: `tvRiccatiStep` with nonzero cross-term $C^{\mathrm{xu}} = [1; 0]$ reduces
the optimal value below the uncoupled $C^{\mathrm{xu}} = 0$ value and matches the optimal feedback
$u_0 = -x_{0,0}/3$. -/
private theorem exists_tvLqr_nonzero_cross_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Cx : Matrix (Fin 2) (Fin 2) ℝ) (Cxu : Matrix (Fin 2) (Fin 1) ℝ)
      (Cu : Matrix (Fin 1) (Fin 1) ℝ) (Sf : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Fin 2 → ℝ),
      (stageCostBlock Cx Cxu Cu).PosSemidef ∧ Cu.PosDef ∧ Sf.PosSemidef ∧
      tvLqrOptimalControl (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu) (fun _ ↦ Cu)
          Sf 0 1 x₀ 0 0 = -(1 / 3 : ℝ) ∧
      tvLqrFiniteCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu) (fun _ ↦ Cu) Sf 0 1 x₀
          (tvLqrOptimalControl (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu) (fun _ ↦ Cu)
            Sf 0 1 x₀) = (2 / 3 : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Cx : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Cxu : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Cu : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let Sf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hM : (stageCostBlock Cx Cxu Cu).PosSemidef := by
    simpa only [stageCostBlock_def, Cx, Cxu, Cu, witnessStageBlockFin2,
      show Cxuᵀ = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0 by
        ext i j; simp [Cxu]] using witnessStageBlockFin2_posSemidef
  have hCu : Cu.PosDef := PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) fun v hv ↦ by
      have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
      rw [show star v ⬝ᵥ (Cu *ᵥ v) = 2 * v 0 ^ 2 by simp [Cu, dotProduct, mulVec]; ring]
      exact mul_pos zero_lt_two (sq_pos_of_ne_zero hv0)
  have hSf : Sf.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Sf]) fun v ↦ by
      rw [show star v ⬝ᵥ (Sf *ᵥ v) = v 0 ^ 2 by
        simp [Sf, dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity
  have hHu : tvLqrControlHessian B Cu Sf = Matrix.of fun _ _ ↦ (3 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [tvLqrControlHessian_apply, B, Cu, Sf, Matrix.mul_apply, Fin.sum_univ_two,
      Finset.filter_eq']
    norm_num
  have hHu_inv : (tvLqrControlHessian B Cu Sf)⁻¹ = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) := by
    rw [hHu]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hK : tvLqrGain A B Cxu Cu Sf = Matrix.of fun _ j ↦ if j = 0 then -(1 / 3 : ℝ) else 0 := by
    rw [tvLqrGain_def, hHu_inv]; ext i j; fin_cases i; fin_cases j <;>
      simp [A, B, Cxu, Sf, Matrix.mul_apply]
  have hctrl : tvLqrOptimalControl (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu)
      (fun _ ↦ Cu) Sf 0 1 x₀ 0 0 = -(1 / 3 : ℝ) := by
    rw [tvLqrOptimalControl_of_mem _ _ _ _ _ _ le_rfl Nat.zero_lt_one,
      tvLqrOptimalTrajectory_of_le _ _ _ _ _ _ le_rfl, tvRiccatiMatrix_self, hK]
    simp [mulVec, dotProduct, x₀]
  have hcost : tvLqrFiniteCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu)
      (fun _ ↦ Cu) Sf 0 1 x₀ (tvLqrOptimalControl (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx)
        (fun _ ↦ Cxu) (fun _ ↦ Cu) Sf 0 1 x₀) = (2 / 3 : ℝ) := by
    have h0 := tvLqrFiniteCost_lqrOptimalControl (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Cx) (fun _ ↦ Cxu)
      (fun _ ↦ Cu) Sf (fun _ ↦ hM) (fun _ ↦ hCu) hSf (Nat.zero_le 1) x₀
    rw [h0, tvRiccatiMatrix_of_lt _ _ _ _ _ _ Nat.zero_lt_one, tvRiccatiMatrix_self,
      tvRiccatiStep_def, hK]
    simp [A, B, Cx, Cxu, Sf, x₀, dotProduct, mulVec, Matrix.mul_apply]; norm_num
  exact ⟨A, B, Cx, Cxu, Cu, Sf, x₀, hM, hCu, hSf, hctrl, hcost⟩

/-- Negative sharpness witness: when `Cx ≻ 0` and `Cu ≻ 0` individually yet `stageCostBlock`
fails `PosSemidef` (`Cxu` too large), `tvRiccatiStep` fails `PosSemidef` and produces negative
optimal cost. -/
theorem exists_tvLqr_indefinite_stageBlock_neg_cost_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Cx : Matrix (Fin 2) (Fin 2) ℝ) (Cxu : Matrix (Fin 2) (Fin 1) ℝ)
      (Cu : Matrix (Fin 1) (Fin 1) ℝ) (Sf : Matrix (Fin 2) (Fin 2) ℝ),
      Cx.PosDef ∧ Cu.PosDef ∧ Sf.PosSemidef ∧
      ¬ (stageCostBlock Cx Cxu Cu).PosSemidef ∧
      ¬ (tvRiccatiStep A B Cx Cxu Cu Sf).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let Cx : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Cxu : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  let Cu : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Sf : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hM_not : ¬ (stageCostBlock Cx Cxu Cu).PosSemidef := fun hM ↦ by
    have hnn := posSemidef_quad_nonneg hM (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 0)
      (fun _ ↦ -1))
    rw [sumElim_dotProduct_stageCostBlock_mulVec] at hnn
    simp [stageQuadCost_def, Cx, Cxu, Cu, dotProduct, mulVec] at hnn; linarith
  have hR_not : ¬ (tvRiccatiStep A B Cx Cxu Cu Sf).PosSemidef := fun hR ↦ by
    have hnn := posSemidef_quad_nonneg hR (fun i ↦ if i = 0 then (1 : ℝ) else 0)
    have hK : tvLqrGain A B Cxu Cu Sf = Matrix.of fun _ j ↦ if j = 0 then (-2 : ℝ) else 0 := by
      have hHu : tvLqrControlHessian B Cu Sf = 1 := by simp [tvLqrControlHessian_def, B, Cu, Sf]
      rw [tvLqrGain_def, hHu, inv_one, Matrix.one_mul]
      ext i j; fin_cases i; fin_cases j <;> simp [A, B, Cxu, Sf]
    rw [tvRiccatiStep_def, hK] at hnn
    simp [A, B, Cx, Cxu, Sf, dotProduct, mulVec, Matrix.mul_apply] at hnn; linarith
  exact ⟨A, B, Cx, Cxu, Cu, Sf, Matrix.PosDef.one, Matrix.PosDef.one, PosSemidef.zero,
    hM_not, hR_not⟩

end Witnesses

end Matrix
