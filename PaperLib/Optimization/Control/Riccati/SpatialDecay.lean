module

public import PaperLib.Optimization.Control.Riccati.BandedInverseDecay

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Spatial Exponential Decay for Discrete-Time Algebraic Riccati Equations

This module proves network-size-independent spatial exponential decay (`Matrix.HasSpatialExpDecay`)
for both the optimal feedback gain `K = lqrGain A B R P` (Shin–Anitescu–Zavala, 2022) and the
stabilizing solution `P` of the discrete-time algebraic Riccati equation (DARE) (Sperl–Saluzzi–
Kalise–Grüne, 2023/2025) on bounded-degree symmetric graphs, via the finite-horizon LQR
Karush–Kuhn–Tucker (KKT) saddle-point operator:

1. **Horizon-`N` graph-partitioned LQR KKT saddle-point operator (`lqrKKTFiber`, `lqrKKTMatrix`)**:
   symmetry, horizon-independent `b`-block-bandedness on `D`, and horizon- and dimension-independent
   spectral norm bound `‖lqrKKTMatrix A B Q R N‖ ≤ 3 * L + 2`.
2. **Horizon- and dimension-independent coercivity (`lqrKKTMatrix_coercive`)**:
   using the exact KKT energy identity, forward `ℓ²` geometric convolution along the detectable
   injection `A - L_det * C`, and backward anticausal `ℓ²` geometric convolution along the
   stabilizable feedback `A - B * K_stab`, we prove
   `α * ‖z‖ ≤ ‖(lqrKKTMatrix A B (Cᵀ * C) R N).toEuclideanLin z‖`
   with `0 < α` depending **only** on `(L, η, κ, μ)` and **independent** of both the horizon `N`
   and `Fintype.card V`.
3. **Exact finite-horizon dynamic-programming / KKT block-inverse bridge and infinite-horizon limit
   (`riccatiIter_and_lqrGain_eq_of_lqrKKTMatrix_inv`, `hasSpatialExpDecay_isStabilizingDARE`)**:
   exact extraction of `lqrGain A B R (riccatiIter A B (Cᵀ * C) R 0 N)` and
   `riccatiIter A B (Cᵀ * C) R 0 (N + 1)` from `(lqrKKTMatrix A B (Cᵀ * C) R (N + 1))⁻¹`,
   passing to the infinite-horizon limit `N → ∞` via `HasSpatialExpDecay.of_tendsto` to obtain
   uniform `(C_P, ρ)` and `(C_K, ρ)` independent of `Fintype.card V`.
4. **Concrete non-vacuity witness**: non-diagonal coupled `Fin 3` path-graph DARE witness with
   verified stabilizing DARE and spatial exponential decay.

## Main declarations

- `Matrix.lqrKKTFiber`, `Matrix.lqrKKTMatrix`, `Matrix.isSymm_lqrKKTMatrix`,
  `Matrix.isGraphBlockBanded_lqrKKTMatrix`, `Matrix.lqrKKTMatrix_opNorm_le`
- `Matrix.lqrKKTCoercivityAlpha`, `Matrix.lqrKKTCoercivityAlpha_pos`,
  `Matrix.lqrKKTMatrix_coercive`
- `Matrix.riccatiIter_and_lqrGain_eq_of_lqrKKTMatrix_inv`,
  `Matrix.hasSpatialExpDecay_isStabilizingDARE`,
  `Matrix.exists_hasSpatialExpDecay_dare_constants`
- `Matrix.exists_coupled_dare_spatial_decay_fin_three`

## References

* Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne, *Separable Approximations of Optimal
  Value Functions and Their Representation by Neural Networks*, arXiv:2502.08559 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology
namespace Matrix
/-! ### 1. Horizon-`N` graph-partitioned LQR KKT saddle-point operator and upper norm bound -/
section KKTOperator
private lemma l2_opNorm_tr_real {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- Horizon-`N` graph-partitioned symmetric LQR Karush–Kuhn–Tucker (KKT) saddle-point matrix. -/
def lqrKKTMatrix {V : Type*} [DecidableEq V] {ι κ : V → Type*} [∀ i, DecidableEq (ι i)]
    (A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)
    (B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ)
    (Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)
    (R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ) (N : ℕ) :
    Matrix (Σ i : V, lqrKKTFiber ι κ N i) (Σ j : V, lqrKKTFiber ι κ N j) ℝ
  | ⟨i, Sum.inl (k, a)⟩, ⟨j, Sum.inl (k', c)⟩ => if k = k' then R ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨_, Sum.inl _⟩, ⟨_, Sum.inr (Sum.inl _)⟩ => 0
  | ⟨i, Sum.inl (k, a)⟩, ⟨j, Sum.inr (Sum.inr (k', c))⟩ => if k = k' then Bᵀ ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨_, Sum.inr (Sum.inl _)⟩, ⟨_, Sum.inl _⟩ => 0
  | ⟨i, Sum.inr (Sum.inl (k, a))⟩, ⟨j, Sum.inr (Sum.inl (k', c))⟩ =>
      if k = k' ∧ k.val + 1 < N then Q ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨i, Sum.inr (Sum.inl (k, a))⟩, ⟨j, Sum.inr (Sum.inr (k', c))⟩ =>
      (if k = k' then -(1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ) ⟨i, a⟩ ⟨j, c⟩ else 0) +
        if k.val + 1 = k'.val then Aᵀ ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨i, Sum.inr (Sum.inr (k, a))⟩, ⟨j, Sum.inl (k', c)⟩ => if k = k' then B ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨i, Sum.inr (Sum.inr (k, a))⟩, ⟨j, Sum.inr (Sum.inl (k', c))⟩ =>
      (if k = k' then -(1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ) ⟨i, a⟩ ⟨j, c⟩ else 0) +
        if k'.val + 1 = k.val then A ⟨i, a⟩ ⟨j, c⟩ else 0
  | ⟨_, Sum.inr (Sum.inr _)⟩, ⟨_, Sum.inr (Sum.inr _)⟩ => 0

/-- Symmetry of `lqrKKTMatrix A B Q R N` whenever `Q` and `R` are symmetric. -/
theorem isSymm_lqrKKTMatrix {V : Type*} [DecidableEq V] {ι κ : V → Type*} [∀ i, DecidableEq (ι i)]
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ} {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ} {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    (lqrKKTMatrix A B Q R N).IsSymm := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rcases r with ⟨k, a⟩ | ⟨k, a⟩ | ⟨k, a⟩ <;> rcases c with ⟨k', c'⟩ | ⟨k', c'⟩ | ⟨k', c'⟩
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]
    by_cases hkk : k = k'
    · subst hkk; simp only [↓reduceIte]; exact congrFun (congrFun hR ⟨i, a⟩) ⟨j, c'⟩
    · have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk']
  · rfl
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]
    by_cases hkk : k = k' <;> [simp [hkk]; (have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk'])]
  · rfl
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]
    by_cases hkk : k = k'
    · subst hkk; by_cases hlt : k.val + 1 < N
      · simp only [true_and, hlt, ↓reduceIte]; exact congrFun (congrFun hQ ⟨i, a⟩) ⟨j, c'⟩
      · simp [hlt]
    · have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk']
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]; congr 1
    by_cases hkk : k = k'
    · subst hkk; simpa using congrFun (congrFun (isSymm_one.neg :
        (-(1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)).IsSymm) ⟨i, a⟩) ⟨j, c'⟩
    · have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk']
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]
    by_cases hkk : k = k' <;> [simp [hkk]; (have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk'])]
  · dsimp [Matrix.transpose_apply, lqrKKTMatrix]; congr 1
    by_cases hkk : k = k'
    · subst hkk; simpa using congrFun (congrFun (isSymm_one.neg :
        (-(1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)).IsSymm) ⟨i, a⟩) ⟨j, c'⟩
    · have hkk' : k' ≠ k := Ne.symm hkk; simp [hkk, hkk']
  · rfl

/-- **Graph-block-bandedness of `lqrKKTMatrix` is independent of the horizon `N`**. -/
theorem isGraphBlockBanded_lqrKKTMatrix {V : Type*} [DecidableEq V] {ι κ : V → Type*}
    [∀ i, DecidableEq (ι i)] {D : Digraph V} (hsymm : D.IsSymmetric) {b : ℕ}
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ} {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ} {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    (hA : IsGraphBlockBanded D b A) (hB : IsGraphBlockBanded D b B)
    (hQ : IsGraphBlockBanded D b Q) (hR : IsGraphBlockBanded D b R) (N : ℕ) :
    IsGraphBlockBanded D b (lqrKKTMatrix A B Q R N) := by
  intro i j hgt; have hij : i ≠ j := by rintro rfl; simp at hgt
  have hAt := hA.transpose hsymm i j hgt; have hBt := hB.transpose hsymm i j hgt
  have hAi := hA i j hgt; have hBi := hB i j hgt; have hQi := hQ i j hgt; have hRi := hR i j hgt
  have hne : ∀ (a : ι i) (c' : ι j), (⟨i, a⟩ : Σ v, ι v) ≠ ⟨j, c'⟩ :=
    fun _ _ h ↦ hij (congrArg Sigma.fst h)
  ext r c
  rcases r with ⟨k, a⟩ | ⟨k, a⟩ | ⟨k, a⟩ <;> rcases c with ⟨k', c'⟩ | ⟨k', c'⟩ | ⟨k', c'⟩
  · dsimp [sigmaBlock_apply, lqrKKTMatrix]; split_ifs; · exact congrFun (congrFun hRi a) c'
    · rfl
  · rfl
  · dsimp [sigmaBlock_apply, lqrKKTMatrix]; split_ifs; · exact congrFun (congrFun hBt a) c'
    · rfl
  · rfl
  · dsimp [sigmaBlock_apply, lqrKKTMatrix]; split_ifs; · exact congrFun (congrFun hQi a) c'
    · rfl
  · change (if k = k' then -((1 : Matrix (Σ v, ι v) (Σ v, ι v) ℝ) ⟨i, a⟩ ⟨j, c'⟩) else 0) +
        (if k.val + 1 = k'.val then Aᵀ ⟨i, a⟩ ⟨j, c'⟩ else 0) = 0
    rw [Matrix.one_apply_ne (hne a c'), neg_zero, ite_self, zero_add]
    split_ifs; · exact congrFun (congrFun hAt a) c'
    · rfl
  · dsimp [sigmaBlock_apply, lqrKKTMatrix]; split_ifs; · exact congrFun (congrFun hBi a) c'
    · rfl
  · change (if k = k' then -((1 : Matrix (Σ v, ι v) (Σ v, ι v) ℝ) ⟨i, a⟩ ⟨j, c'⟩) else 0) +
        (if k'.val + 1 = k.val then A ⟨i, a⟩ ⟨j, c'⟩ else 0) = 0
    rw [Matrix.one_apply_ne (hne a c'), neg_zero, ite_self, zero_add]
    split_ifs; · exact congrFun (congrFun hAi a) c'
    · rfl
  · rfl

section KKTSlicesAndBounds

variable {V : Type*} [Fintype V]
variable {ι κ : V → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

private def kktU {N : ℕ} (z : (Σ i : V, lqrKKTFiber ι κ N i) → ℝ) (k : Fin N) :
    (Σ i : V, κ i) → ℝ := fun p ↦ z ⟨p.1, Sum.inl (k, p.2)⟩

private def kktX {N : ℕ} (z : (Σ i : V, lqrKKTFiber ι κ N i) → ℝ) (k : Fin N) :
    (Σ i : V, ι i) → ℝ := fun p ↦ z ⟨p.1, Sum.inr (Sum.inl (k, p.2))⟩

private def kktL {N : ℕ} (z : (Σ i : V, lqrKKTFiber ι κ N i) → ℝ) (k : Fin N) :
    (Σ i : V, ι i) → ℝ := fun p ↦ z ⟨p.1, Sum.inr (Sum.inr (k, p.2))⟩

private lemma kkt_norm_sq_eq {N : ℕ} (z : EuclideanSpace ℝ (Σ i : V, lqrKKTFiber ι κ N i)) :
    ‖z‖ ^ 2 =
      (∑ k : Fin N, ‖WithLp.toLp 2 (kktU z.ofLp k)‖ ^ 2) +
        (∑ k : Fin N, ‖WithLp.toLp 2 (kktX z.ofLp k)‖ ^ 2) +
        ∑ k : Fin N, ‖WithLp.toLp 2 (kktL z.ofLp k)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; rw [Fintype.sum_sigma]
  have hsplit : ∀ i : V,
      (∑ r : lqrKKTFiber ι κ N i, (z.ofLp ⟨i, r⟩) ^ 2) =
        (∑ k : Fin N, ∑ a : κ i, (z.ofLp ⟨i, Sum.inl (k, a)⟩) ^ 2) +
          (∑ k : Fin N, ∑ a : ι i, (z.ofLp ⟨i, Sum.inr (Sum.inl (k, a))⟩) ^ 2) +
          ∑ k : Fin N, ∑ a : ι i, (z.ofLp ⟨i, Sum.inr (Sum.inr (k, a))⟩) ^ 2 := fun i ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_sigma (f := fun p : Σ i, κ i ↦
        (z.ofLp ⟨p.1, Sum.inl (k, p.2)⟩) ^ 2)).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_sigma (f := fun p : Σ i, ι i ↦
        (z.ofLp ⟨p.1, Sum.inr (Sum.inl (k, p.2))⟩) ^ 2)).symm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_sigma (f := fun p : Σ i, ι i ↦
      (z.ofLp ⟨p.1, Sum.inr (Sum.inr (k, p.2))⟩) ^ 2)).symm

private lemma kkt_mulVec_slices [DecidableEq V] [∀ i, DecidableEq (ι i)]
    (A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)
    (B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ)
    (Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)
    (R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ)
    {N : ℕ} (z : (Σ i : V, lqrKKTFiber ι κ N i) → ℝ) (k : Fin N) :
    let r := lqrKKTMatrix A B Q R N *ᵥ z
    kktU r k = R *ᵥ kktU z k + Bᵀ *ᵥ kktL z k ∧
      kktX r k =
        (if k.val + 1 < N then Q *ᵥ kktX z k else 0) - kktL z k +
          (if hk : k.val + 1 < N then Aᵀ *ᵥ kktL z ⟨k.val + 1, hk⟩ else 0) ∧
      kktL r k =
        B *ᵥ kktU z k - kktX z k +
          (if hk0 : 0 < k.val then A *ᵥ kktX z ⟨k.val - 1, by omega⟩ else 0) := by
  intro r
  let OneS : Matrix (Σ v, ι v) (Σ v, ι v) ℝ := 1
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, a⟩
    simp only [kktU, kktL, r, mulVec, dotProduct, Fintype.sum_sigma, Pi.add_apply]
    have hrow : ∀ j : V,
        (∑ c : lqrKKTFiber ι κ N j, lqrKKTMatrix A B Q R N ⟨i, Sum.inl (k, a)⟩ ⟨j, c⟩ * z ⟨j, c⟩) =
          (∑ c : κ j, R ⟨i, a⟩ ⟨j, c⟩ * z ⟨j, Sum.inl (k, c)⟩) +
            ∑ c : ι j, Bᵀ ⟨i, a⟩ ⟨j, c⟩ * z ⟨j, Sum.inr (Sum.inr (k, c))⟩ := fun j ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]; simp [lqrKKTMatrix]
    simp_rw [hrow, Finset.sum_add_distrib]
  · ext ⟨i, a⟩
    have hrow : ∀ j : V,
        (∑ c : lqrKKTFiber ι κ N j,
            lqrKKTMatrix A B Q R N ⟨i, Sum.inr (Sum.inl (k, a))⟩ ⟨j, c⟩ * z ⟨j, c⟩) =
          (∑ k' : Fin N, ∑ c : ι j,
              (if k = k' ∧ k.val + 1 < N then Q ⟨i, a⟩ ⟨j, c⟩ else 0) *
                z ⟨j, Sum.inr (Sum.inl (k', c))⟩) +
            (∑ c : ι j, (-OneS ⟨i, a⟩ ⟨j, c⟩) * z ⟨j, Sum.inr (Sum.inr (k, c))⟩) +
            ∑ k' : Fin N, ∑ c : ι j,
              (if k.val + 1 = k'.val then Aᵀ ⟨i, a⟩ ⟨j, c⟩ else 0) *
                z ⟨j, Sum.inr (Sum.inr (k', c))⟩ := fun j ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [lqrKKTMatrix, zero_mul, Finset.sum_const_zero, zero_add, add_mul,
        Finset.sum_add_distrib, add_assoc]
      congr 1; congr 1
      change ∑ x : Fin N, ∑ y : ι j,
          (if k = x then -OneS ⟨i, a⟩ ⟨j, y⟩ else 0) * z ⟨j, Sum.inr (Sum.inr (x, y))⟩ = _
      simp
    simp only [kktX, r, mulVec, dotProduct, Fintype.sum_sigma, Pi.add_apply, Pi.sub_apply]
    have hrhs1 : (if k.val + 1 < N then Q *ᵥ kktX z k else 0) ⟨i, a⟩ =
        if k.val + 1 < N then (Q *ᵥ kktX z k) ⟨i, a⟩ else 0 := by split_ifs <;> rfl
    have hrhs2 : (if hk : k.val + 1 < N then Aᵀ *ᵥ kktL z ⟨k.val + 1, hk⟩ else 0) ⟨i, a⟩ =
        if hk : k.val + 1 < N then (Aᵀ *ᵥ kktL z ⟨k.val + 1, hk⟩) ⟨i, a⟩ else 0 := by
      split_ifs <;> rfl
    rw [hrhs1, hrhs2]
    simp_rw [hrow, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    · congr 1
      · by_cases hlt : k.val + 1 < N <;> simp [hlt, mulVec, dotProduct, Fintype.sum_sigma, kktX]
      · have hneg1 : (∑ p : Σ x : V, ι x, (-OneS ⟨i, a⟩ p) * z ⟨p.1, Sum.inr (Sum.inr (k, p.2))⟩) =
            -kktL z k ⟨i, a⟩ := by simp [OneS, Matrix.one_apply, kktL]
        simpa only [Fintype.sum_sigma] using hneg1
    · by_cases hlt : k.val + 1 < N
      · have hfin : ∀ k' : Fin N, (k.val + 1 = k'.val) ↔ k' = ⟨k.val + 1, hlt⟩ :=
          fun k' ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
        simp [hlt, hfin, mulVec, dotProduct, Fintype.sum_sigma, kktL]
      · simp only [hlt, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k' _ ↦ by
          have hne : k.val + 1 ≠ k'.val := by have := k'.isLt; omega
          simp [hne]
  · ext ⟨i, a⟩
    have hrow : ∀ j : V,
        (∑ c : lqrKKTFiber ι κ N j,
            lqrKKTMatrix A B Q R N ⟨i, Sum.inr (Sum.inr (k, a))⟩ ⟨j, c⟩ * z ⟨j, c⟩) =
          (∑ c : κ j, B ⟨i, a⟩ ⟨j, c⟩ * z ⟨j, Sum.inl (k, c)⟩) +
            (∑ c : ι j, (-OneS ⟨i, a⟩ ⟨j, c⟩) * z ⟨j, Sum.inr (Sum.inl (k, c))⟩) +
            ∑ k' : Fin N, ∑ c : ι j,
              (if k'.val + 1 = k.val then A ⟨i, a⟩ ⟨j, c⟩ else 0) *
                z ⟨j, Sum.inr (Sum.inl (k', c))⟩ := fun j ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [lqrKKTMatrix, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
        Finset.sum_add_distrib, add_assoc]
      congr 1; · simp
      · congr 1
        change ∑ x : Fin N, ∑ y : ι j,
            (if k = x then -OneS ⟨i, a⟩ ⟨j, y⟩ else 0) * z ⟨j, Sum.inr (Sum.inl (x, y))⟩ = _
        simp
    simp only [kktL, r, mulVec, dotProduct, Fintype.sum_sigma, Pi.add_apply, Pi.sub_apply]
    have hrhs : (if hk0 : 0 < k.val then A *ᵥ kktX z ⟨k.val - 1, by omega⟩ else 0) ⟨i, a⟩ =
        if hk0 : 0 < k.val then (A *ᵥ kktX z ⟨k.val - 1, by omega⟩) ⟨i, a⟩ else 0 := by
      split_ifs <;> rfl
    rw [hrhs]
    simp_rw [hrow, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    · congr 1
      have hneg1 : (∑ p : Σ x : V, ι x, (-OneS ⟨i, a⟩ p) * z ⟨p.1, Sum.inr (Sum.inl (k, p.2))⟩) =
          -kktX z k ⟨i, a⟩ := by simp [OneS, Matrix.one_apply, kktX]
      simpa only [Fintype.sum_sigma] using hneg1
    · by_cases hk0 : 0 < k.val
      · have hlt_pred : k.val - 1 < N := by have := k.isLt; omega
        have hfin : ∀ k' : Fin N, (k'.val + 1 = k.val) ↔ k' = ⟨k.val - 1, hlt_pred⟩ :=
          fun k' ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega⟩
        simp [hk0, hfin, mulVec, dotProduct, Fintype.sum_sigma, kktX]
      · simp only [hk0, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k' _ ↦ by
          have hne : k'.val + 1 ≠ k.val := by omega
          simp [hne]

/-- **Horizon- and dimension-independent upper spectral norm bound on `lqrKKTMatrix`**:
if `‖A‖, ‖B‖, ‖Q‖, ‖R‖ ≤ L` (`0 ≤ L`), then `‖lqrKKTMatrix A B Q R N‖ ≤ 3 * L + 2` for every
`N : ℕ`. -/
theorem lqrKKTMatrix_opNorm_le [DecidableEq V] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hA : ‖A‖ ≤ L) (hB : ‖B‖ ≤ L) (hQ : ‖Q‖ ≤ L) (hR : ‖R‖ ≤ L)
    (N : ℕ) :
    ‖lqrKKTMatrix A B Q R N‖ ≤ 3 * L + 2 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z ↦ ?_
  have hAt : ‖Aᵀ‖ ≤ L := (l2_opNorm_tr_real A).trans_le hA
  have hBt : ‖Bᵀ‖ ≤ L := (l2_opNorm_tr_real B).trans_le hB
  set r := (lqrKKTMatrix A B Q R N).toEuclideanLin z
  let uE : Fin N → EuclideanSpace ℝ (Σ i : V, κ i) := fun k ↦ WithLp.toLp 2 (kktU z.ofLp k)
  let xE : Fin N → EuclideanSpace ℝ (Σ i : V, ι i) := fun k ↦ WithLp.toLp 2 (kktX z.ofLp k)
  let lE : Fin N → EuclideanSpace ℝ (Σ i : V, ι i) := fun k ↦ WithLp.toLp 2 (kktL z.ofLp k)
  let nu : Fin N → ℝ := fun k ↦ ‖uE k‖
  let nx : Fin N → ℝ := fun k ↦ ‖xE k‖
  let nl : Fin N → ℝ := fun k ↦ ‖lE k‖
  have hru : ∀ k : Fin N, ‖WithLp.toLp 2 (kktU r.ofLp k)‖ ^ 2 ≤
      2 * L ^ 2 * ((nu k) ^ 2 + (nl k) ^ 2) := fun k ↦ by
    obtain ⟨hu, -, -⟩ := kkt_mulVec_slices A B Q R z.ofLp k
    have h1 : ‖WithLp.toLp 2 (kktU r.ofLp k)‖ ≤ L * nu k + L * nl k := by
      change ‖WithLp.toLp 2 (kktU (lqrKKTMatrix A B Q R N *ᵥ z.ofLp) k)‖ ≤ _
      rw [hu, WithLp.toLp_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((R.l2_opNorm_mulVec (uE k)).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
        ((Bᵀ.l2_opNorm_mulVec (lE k)).trans (mul_le_mul_of_nonneg_right hBt (norm_nonneg _))))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (nu k - nl k)]
  have hrx : ∀ k : Fin N, ‖WithLp.toLp 2 (kktX r.ofLp k)‖ ^ 2 ≤
      3 * L ^ 2 * (nx k) ^ 2 + 3 * (nl k) ^ 2 +
        3 * L ^ 2 * (if hk : k.val + 1 < N then (nl ⟨k.val + 1, hk⟩) ^ 2 else 0) := fun k ↦ by
    obtain ⟨-, hx, -⟩ := kkt_mulVec_slices A B Q R z.ofLp k
    let c : ℝ := if hk : k.val + 1 < N then nl ⟨k.val + 1, hk⟩ else 0
    have hc_sq : c ^ 2 = if hk : k.val + 1 < N then (nl ⟨k.val + 1, hk⟩) ^ 2 else 0 := by
      dsimp [c]; split_ifs <;> simp
    have h1 : ‖WithLp.toLp 2 (kktX r.ofLp k)‖ ≤ L * nx k + nl k + L * c := by
      change ‖WithLp.toLp 2 (kktX (lqrKKTMatrix A B Q R N *ᵥ z.ofLp) k)‖ ≤ _
      rw [hx, WithLp.toLp_add, WithLp.toLp_sub]
      refine (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
      · split_ifs
        · exact (Q.l2_opNorm_mulVec (xE k)).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
        · rw [WithLp.toLp_zero, norm_zero]; exact mul_nonneg hL (norm_nonneg _)
      · dsimp [c]; split_ifs with hk
        · exact (Aᵀ.l2_opNorm_mulVec (lE ⟨k.val + 1, hk⟩)).trans
            (mul_le_mul_of_nonneg_right hAt (norm_nonneg _))
        · rw [WithLp.toLp_zero, norm_zero, mul_zero]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← hc_sq]
    nlinarith [sq_nonneg (L * nx k - nl k), sq_nonneg (L * nx k - L * c), sq_nonneg (nl k - L * c)]
  have hrl : ∀ k : Fin N, ‖WithLp.toLp 2 (kktL r.ofLp k)‖ ^ 2 ≤
      3 * L ^ 2 * (nu k) ^ 2 + 3 * (nx k) ^ 2 +
        3 * L ^ 2 * (if hk0 : 0 < k.val then (nx ⟨k.val - 1, by omega⟩) ^ 2 else 0) := fun k ↦ by
    obtain ⟨-, -, hl⟩ := kkt_mulVec_slices A B Q R z.ofLp k
    let c : ℝ := if hk0 : 0 < k.val then nx ⟨k.val - 1, by omega⟩ else 0
    have hc_sq : c ^ 2 = if hk0 : 0 < k.val then (nx ⟨k.val - 1, by omega⟩) ^ 2 else 0 := by
      dsimp [c]; split_ifs <;> simp
    have h1 : ‖WithLp.toLp 2 (kktL r.ofLp k)‖ ≤ L * nu k + nx k + L * c := by
      change ‖WithLp.toLp 2 (kktL (lqrKKTMatrix A B Q R N *ᵥ z.ofLp) k)‖ ≤ _
      rw [hl, WithLp.toLp_add, WithLp.toLp_sub]
      refine (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
      · exact (B.l2_opNorm_mulVec (uE k)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      · dsimp [c]; split_ifs with hk0
        · exact (A.l2_opNorm_mulVec (xE ⟨k.val - 1, by omega⟩)).trans
            (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        · rw [WithLp.toLp_zero, norm_zero, mul_zero]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← hc_sq]
    nlinarith [sq_nonneg (L * nu k - nx k), sq_nonneg (L * nu k - L * c), sq_nonneg (nx k - L * c)]
  have hshift_l : (∑ k : Fin N, if hk : k.val + 1 < N then (nl ⟨k.val + 1, hk⟩) ^ 2 else 0) ≤
      ∑ k : Fin N, (nl k) ^ 2 := by
    have heq : (∑ k : Fin N, if hk : k.val + 1 < N then (nl ⟨k.val + 1, hk⟩) ^ 2 else 0) =
        ∑ k : Fin N, ∑ j : Fin N, if k.val + 1 = j.val then (nl j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k.val + 1 < N
        · have hfin : ∀ j : Fin N, (k.val + 1 = j.val) ↔ j = ⟨k.val + 1, hk⟩ :=
            fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
          simp [hk, hfin]
        · simp only [hk, ↓reduceDIte]
          exact (Finset.sum_eq_zero fun j _ ↦ by
            have hne : k.val + 1 ≠ j.val := by have := j.isLt; omega
            simp [hne]).symm
    rw [heq, Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj0 : 0 < j.val
    · have hlt : j.val - 1 < N := by have := j.isLt; omega
      have hfin : ∀ k : Fin N, (k.val + 1 = j.val) ↔ k = ⟨j.val - 1, hlt⟩ := fun k ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega⟩
      simp [hfin]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        have hne : k.val + 1 ≠ j.val := by omega
        simp [hne]]
      exact sq_nonneg _
  have hshift_x : (∑ k : Fin N, if hk0 : 0 < k.val then (nx ⟨k.val - 1, by omega⟩) ^ 2 else 0) ≤
      ∑ k : Fin N, (nx k) ^ 2 := by
    have heq : (∑ k : Fin N, if hk0 : 0 < k.val then (nx ⟨k.val - 1, by omega⟩) ^ 2 else 0) =
        ∑ k : Fin N, ∑ j : Fin N, if j.val + 1 = k.val then (nx j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk0 : 0 < k.val
        · have hlt : k.val - 1 < N := by have := k.isLt; omega
          have hfin : ∀ j : Fin N, (j.val + 1 = k.val) ↔ j = ⟨k.val - 1, hlt⟩ := fun j ↦
            ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega⟩
          simp [hk0, hfin]
        · simp only [hk0, ↓reduceDIte]
          exact (Finset.sum_eq_zero fun j _ ↦ by
            have hne : j.val + 1 ≠ k.val := by omega
            simp [hne]).symm
    rw [heq, Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.val + 1 < N
    · have hfin : ∀ k : Fin N, (j.val + 1 = k.val) ↔ k = ⟨j.val + 1, hj⟩ :=
        fun k ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
      simp [hfin]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        have hne : j.val + 1 ≠ k.val := by have := k.isLt; omega
        simp [hne]]
      exact sq_nonneg _
  have hr_sq : ‖r‖ ^ 2 ≤ (3 * L + 2) ^ 2 * ‖z‖ ^ 2 := by
    rw [kkt_norm_sq_eq r, kkt_norm_sq_eq z]
    have hsu := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hru k
    have hsx := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrx k
    have hsl := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrl k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsu hsx hsl
    have hmul_l := mul_le_mul_of_nonneg_left hshift_l (by positivity : 0 ≤ 3 * L ^ 2)
    have hmul_x := mul_le_mul_of_nonneg_left hshift_x (by positivity : 0 ≤ 3 * L ^ 2)
    have hU_nn : 0 ≤ ∑ k : Fin N, (nu k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hX_nn : 0 ≤ ∑ k : Fin N, (nx k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hL_nn : 0 ≤ ∑ k : Fin N, (nl k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (∑ k : Fin N, ‖WithLp.toLp 2 (kktU r.ofLp k)‖ ^ 2) +
        (∑ k : Fin N, ‖WithLp.toLp 2 (kktX r.ofLp k)‖ ^ 2) +
        (∑ k : Fin N, ‖WithLp.toLp 2 (kktL r.ofLp k)‖ ^ 2) ≤
      (3 * L + 2) ^ 2 * ((∑ k : Fin N, (nu k) ^ 2) + (∑ k : Fin N, (nx k) ^ 2) +
        ∑ k : Fin N, (nl k) ^ 2)
    nlinarith
  exact le_of_sq_le_sq (hr_sq.trans_eq (mul_pow _ _ 2).symm)
    (mul_nonneg (by linarith) (norm_nonneg z))

/-- Explicit horizon- and dimension-independent coercivity constant `α(L, η, κ, μ) > 0` for
`lqrKKTMatrix A B (Cᵀ * C) R N` under uniform norm bound `L`, control-cost coercivity `η`, and
uniform stabilizability/detectability decay `(κ, μ)`. -/
noncomputable def lqrKKTCoercivityAlpha (L η κ μ : ℝ) : ℝ :=
  let γ : ℝ := κ / (1 - μ)
  let cU : ℝ := 1 + 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 4
  let cC : ℝ := 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 2
  let cR : ℝ := 3 * γ ^ 2 + 4 * γ ^ 2 * (1 + L ^ 2)
  let mC : ℝ := max (cU / η) cC
  1 / √(mC ^ 2 + 2 * cR)

/-- Strict positivity and upper bound `lqrKKTCoercivityAlpha L η κ μ ≤ 3 * L + 2` for `0 ≤ L`,
`0 < η`, `1 ≤ κ`, and `μ ∈ Set.Ioo 0 1`. -/
theorem lqrKKTCoercivityAlpha_pos {L η κ μ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hκ : 1 ≤ κ) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lqrKKTCoercivityAlpha L η κ μ ∧ lqrKKTCoercivityAlpha L η κ μ ≤ 3 * L + 2 := by
  dsimp only [lqrKKTCoercivityAlpha]
  set γ : ℝ := κ / (1 - μ)
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have h1μ_le : 1 - μ ≤ 1 := by linarith [hμ.1]
  have hγ_ge_one : 1 ≤ γ := (one_le_div h1μ).mpr (h1μ_le.trans hκ)
  have hγ_sq : 1 ≤ γ ^ 2 := by nlinarith
  set cU : ℝ := 1 + 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 4
  set cC : ℝ := 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 2
  set cR : ℝ := 3 * γ ^ 2 + 4 * γ ^ 2 * (1 + L ^ 2)
  set mC : ℝ := max (cU / η) cC
  have hcR_ge_one : 1 ≤ cR := by
    have : 0 ≤ 4 * γ ^ 2 * (1 + L ^ 2) := by positivity
    dsimp [cR]; linarith
  have hrad_ge_one : 1 ≤ mC ^ 2 + 2 * cR := by nlinarith [sq_nonneg mC]
  have hsqrt_ge_one : 1 ≤ √(mC ^ 2 + 2 * cR) := Real.one_le_sqrt.mpr hrad_ge_one
  refine ⟨one_div_pos.mpr ( zero_lt_one.trans_le hsqrt_ge_one ), ?_⟩
  have hle_one : 1 / √(mC ^ 2 + 2 * cR) ≤ 1 := div_le_one_of_le₀ hsqrt_ge_one (by positivity)
  linarith

/-- **Horizon- and dimension-independent coercivity of `lqrKKTMatrix`**:
suppose `‖A‖, ‖B‖, ‖C‖, ‖R‖ ≤ L` (`0 ≤ L`), `(R - η • 1).PosSemidef` (`0 < η`), and there exist
feedback/injection gains `K_stab` (`‖K_stab‖ ≤ L`) and `L_det` (`‖L_det‖ ≤ L`) whose closed-loop
matrices `A - B * K_stab` and `A - L_det * C` satisfy the uniform power decay
`‖(·) ^ m‖ ≤ κ₀ * μ ^ m` (`1 ≤ κ₀`, `μ ∈ (0, 1)`). Then for **every** horizon `N : ℕ` and
**every** vector `z`,
`lqrKKTCoercivityAlpha L η κ₀ μ * ‖z‖ ≤ ‖(lqrKKTMatrix A B (Cᵀ * C) R N).toEuclideanLin z‖`. -/
theorem lqrKKTMatrix_coercive [DecidableEq V] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
    {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {C : Matrix p (Σ j : V, ι j) ℝ}
    {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    {K_stab : Matrix (Σ i : V, κ i) (Σ j : V, ι j) ℝ}
    {L_det : Matrix (Σ i : V, ι i) p ℝ}
    {L η κ₀ μ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hκ : 1 ≤ κ₀) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hB : ‖B‖ ≤ L) (hC : ‖C‖ ≤ L) (hR : ‖R‖ ≤ L)
    (hK : ‖K_stab‖ ≤ L) (hLd : ‖L_det‖ ≤ L)
    (hR_lo : (R - η • (1 : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ)).PosSemidef)
    (hstab : ∀ m : ℕ, ‖(A - B * K_stab) ^ m‖ ≤ κ₀ * μ ^ m)
    (hdet : ∀ m : ℕ, ‖(A - L_det * C) ^ m‖ ≤ κ₀ * μ ^ m)
    (N : ℕ) (z : EuclideanSpace ℝ (Σ i : V, lqrKKTFiber ι κ N i)) :
    lqrKKTCoercivityAlpha L η κ₀ μ * ‖z‖ ≤
      ‖(lqrKKTMatrix A B (Cᵀ * C) R N).toEuclideanLin z‖ := by
  set Q := Cᵀ * C
  set H := lqrKKTMatrix A B Q R N
  set r := H.toEuclideanLin z
  let u : Fin N → (Σ i : V, κ i) → ℝ := kktU z.ofLp
  let x : Fin N → (Σ i : V, ι i) → ℝ := kktX z.ofLp
  let lam : Fin N → (Σ i : V, ι i) → ℝ := kktL z.ofLp
  let ru : Fin N → (Σ i : V, κ i) → ℝ := kktU r.ofLp
  let rx : Fin N → (Σ i : V, ι i) → ℝ := kktX r.ofLp
  let rl : Fin N → (Σ i : V, ι i) → ℝ := kktL r.ofLp
  let nu : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (u k)‖
  let nx : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (x k)‖
  let nl : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (lam k)‖
  let nru : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (ru k)‖
  let nrx : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (rx k)‖
  let nrl : Fin N → ℝ := fun k ↦ ‖WithLp.toLp 2 (rl k)‖
  let nc : Fin N → ℝ := fun k ↦ if k.val + 1 < N then ‖WithLp.toLp 2 (C *ᵥ x k)‖ else 0
  have hCt : ‖Cᵀ‖ ≤ L := (l2_opNorm_tr_real C).trans_le hC
  have hKt : ‖K_stabᵀ‖ ≤ L := (l2_opNorm_tr_real K_stab).trans_le hK
  -- Step 1: KKT saddle-point energy identity!
  have henergy :
      η * (∑ k : Fin N, (nu k) ^ 2) + (∑ k : Fin N, (nc k) ^ 2) ≤ ‖z‖ * ‖r‖ := by
    have hcancel :
        (∑ k : Fin N, u k ⬝ᵥ (R *ᵥ u k)) +
            (∑ k : Fin N, if k.val + 1 < N then x k ⬝ᵥ (Q *ᵥ x k) else 0) =
          (∑ k : Fin N, u k ⬝ᵥ ru k) + (∑ k : Fin N, x k ⬝ᵥ rx k) -
            ∑ k : Fin N, lam k ⬝ᵥ rl k := by
      have hu_eq : ∀ k : Fin N, u k ⬝ᵥ ru k = u k ⬝ᵥ (R *ᵥ u k) + lam k ⬝ᵥ (B *ᵥ u k) := fun k ↦ by
        obtain ⟨hu, -, -⟩ := kkt_mulVec_slices A B Q R z.ofLp k
        change u k ⬝ᵥ kktU (H *ᵥ z.ofLp) k = _
        rw [hu, dotProduct_add, dotProduct_mulVec (u k) Bᵀ (lam k), vecMul_transpose,
          dotProduct_comm (B *ᵥ u k) (lam k)]
      have hx_eq : ∀ k : Fin N, x k ⬝ᵥ rx k =
          (if k.val + 1 < N then x k ⬝ᵥ (Q *ᵥ x k) else 0) - lam k ⬝ᵥ x k +
            if hk : k.val + 1 < N then lam ⟨k.val + 1, hk⟩ ⬝ᵥ (A *ᵥ x k) else 0 := fun k ↦ by
        obtain ⟨-, hx, -⟩ := kkt_mulVec_slices A B Q R z.ofLp k
        change x k ⬝ᵥ kktX (H *ᵥ z.ofLp) k = _
        rw [hx, dotProduct_add, dotProduct_sub, dotProduct_comm (x k) (lam k)]
        congr 1
        · congr 1; split_ifs <;> [rfl; simp]
        · split_ifs with hk
          · rw [dotProduct_mulVec (x k) Aᵀ (lam ⟨k.val + 1, hk⟩), vecMul_transpose,
              dotProduct_comm (A *ᵥ x k)]
          · simp
      have hl_eq : ∀ k : Fin N, lam k ⬝ᵥ rl k =
          lam k ⬝ᵥ (B *ᵥ u k) - lam k ⬝ᵥ x k +
            if hk0 : 0 < k.val then lam k ⬝ᵥ (A *ᵥ x ⟨k.val - 1, by omega⟩) else 0 := fun k ↦ by
        obtain ⟨-, -, hl⟩ := kkt_mulVec_slices A B Q R z.ofLp k
        change lam k ⬝ᵥ kktL (H *ᵥ z.ofLp) k = _
        rw [hl, dotProduct_add, dotProduct_sub]
        congr 1; split_ifs <;> [rfl; simp]
      have hshift_A :
          (∑ k : Fin N, if hk : k.val + 1 < N then lam ⟨k.val + 1, hk⟩ ⬝ᵥ (A *ᵥ x k) else 0) =
            ∑ j : Fin N, if hj0 : 0 < j.val then lam j ⬝ᵥ (A *ᵥ x ⟨j.val -
                1, by omega⟩) else 0 := by
        have h1 : (∑ k : Fin N, if hk : k.val + 1 < N then lam ⟨k.val +
            1, hk⟩ ⬝ᵥ (A *ᵥ x k) else 0) =
            ∑ k : Fin N, ∑ j : Fin N, if k.val + 1 = j.val then lam j ⬝ᵥ (A *ᵥ x k) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k.val + 1 < N
            · have hfin : ∀ j : Fin N, (k.val + 1 = j.val) ↔ j = ⟨k.val + 1, hk⟩ :=
                fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
              simp [hk, hfin]
            · simp only [hk, ↓reduceDIte]
              exact (Finset.sum_eq_zero fun j _ ↦ by
                have hne : k.val + 1 ≠ j.val := by have := j.isLt; omega
                simp [hne]).symm
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : 0 < j.val
        · have hlt : j.val - 1 < N := by have := j.isLt; omega
          have hfin : ∀ k : Fin N, (k.val + 1 = j.val) ↔ k = ⟨j.val - 1, hlt⟩ := fun k ↦
            ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega⟩
          simp [hj0, hfin]
        · simp only [hj0, ↓reduceDIte]
          exact Finset.sum_eq_zero fun k _ ↦ by
            have hne : k.val + 1 ≠ j.val := by omega
            simp [hne]
      simp_rw [hu_eq, hx_eq, hl_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift_A]
      ring
    -- Bound the RHS of `hcancel` by `‖z‖ * ‖r‖` via Cauchy–Schwarz!
    have hrhs_le :
        (∑ k : Fin N, u k ⬝ᵥ ru k) + (∑ k : Fin N, x k ⬝ᵥ rx k) -
            (∑ k : Fin N, lam k ⬝ᵥ rl k) ≤ ‖z‖ * ‖r‖ := by
      let z_flip : EuclideanSpace ℝ (Σ i : V, lqrKKTFiber ι κ N i) :=
        WithLp.toLp 2 fun p ↦ match p.2 with
          | Sum.inl (k, a) => z.ofLp ⟨p.1, Sum.inl (k, a)⟩
          | Sum.inr (Sum.inl (k, a)) => z.ofLp ⟨p.1, Sum.inr (Sum.inl (k, a))⟩
          | Sum.inr (Sum.inr (k, a)) => -z.ofLp ⟨p.1, Sum.inr (Sum.inr (k, a))⟩
      have hflip_norm : ‖z_flip‖ = ‖z‖ := by
        have hsq : ‖z_flip‖ ^ 2 = ‖z‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          refine Fintype.sum_congr _ _ fun p ↦ ?_
          rcases p with ⟨i, ⟨k, a⟩ | ⟨k, a⟩ | ⟨k, a⟩⟩ <;> simp [z_flip]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hflip_inner : ⟪z_flip, r⟫_ℝ =
          (∑ k : Fin N, u k ⬝ᵥ ru k) + (∑ k : Fin N, x k ⬝ᵥ rx k) -
            ∑ k : Fin N, lam k ⬝ᵥ rl k := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Fintype.sum_sigma]
        have hsp : ∀ i : V,
            (∑ idx : lqrKKTFiber ι κ N i, r.ofLp ⟨i, idx⟩ * z_flip.ofLp ⟨i, idx⟩) =
              (∑ k : Fin N, ∑ a : κ i, z.ofLp ⟨i, Sum.inl (k, a)⟩ * r.ofLp ⟨i, Sum.inl (k, a)⟩) +
                (∑ k : Fin N, ∑ a : ι i,
                  z.ofLp ⟨i, Sum.inr (Sum.inl (k, a))⟩ * r.ofLp ⟨i, Sum.inr (Sum.inl (k, a))⟩) -
                ∑ k : Fin N, ∑ a : ι i,
                  z.ofLp ⟨i, Sum.inr (Sum.inr (k, a))⟩ * r.ofLp ⟨i, Sum.inr (Sum.inr (k, a))⟩ :=
          fun i ↦ by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
              Fintype.sum_prod_type, Fintype.sum_prod_type]
            simp only [z_flip, mul_neg, Finset.sum_neg_distrib]
            simp_rw [mul_comm (r.ofLp _)]
            ring
        simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦
              (Fintype.sum_sigma (f := fun p : Σ i, κ i ↦ u k p * ru k p)).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦
              (Fintype.sum_sigma (f := fun p : Σ i, ι i ↦ x k p * rx k p)).symm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦
            (Fintype.sum_sigma (f := fun p : Σ i, ι i ↦ lam k p * rl k p)).symm
      calc (∑ k : Fin N, u k ⬝ᵥ ru k) + (∑ k : Fin N, x k ⬝ᵥ rx k) - ∑ k : Fin N, lam k ⬝ᵥ rl k
          = ⟪z_flip, r⟫_ℝ := hflip_inner.symm
        _ ≤ ‖z_flip‖ * ‖r‖ := (le_abs_self _).trans (abs_real_inner_le_norm z_flip r)
        _ = ‖z‖ * ‖r‖ := by rw [hflip_norm]
    have hu_lo : ∀ k : Fin N, η * (nu k) ^ 2 ≤ u k ⬝ᵥ (R *ᵥ u k) := fun k ↦ by
      have hdot := hR_lo.dotProduct_mulVec_nonneg (u k)
      have hsq : (nu k) ^ 2 = u k ⬝ᵥ u k := by
        simpa [dotProduct, Real.norm_eq_abs, sq, nu] using
          EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (u k))
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, ← hsq] at hdot
      exact hdot
    have hx_eq_nc : ∀ k : Fin N,
        (if k.val + 1 < N then x k ⬝ᵥ (Q *ᵥ x k) else 0) = (nc k) ^ 2 := fun k ↦ by
      dsimp only [nc, Q]
      by_cases hlt : k.val + 1 < N
      · simp only [hlt, ↓reduceIte]
        rw [← mulVec_mulVec, dotProduct_mulVec (x k) Cᵀ (C *ᵥ x k), vecMul_transpose]
        simpa [dotProduct, Real.norm_eq_abs, sq] using
          (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (C *ᵥ x k))).symm
      · simp [hlt]
    calc η * (∑ k : Fin N, (nu k) ^ 2) + (∑ k : Fin N, (nc k) ^ 2)
        = (∑ k : Fin N, η * (nu k) ^ 2) +
            ∑ k : Fin N, (if k.val + 1 < N then x k ⬝ᵥ (Q *ᵥ x k) else 0) := by
          rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hx_eq_nc k).symm
      _ ≤ (∑ k : Fin N, u k ⬝ᵥ (R *ᵥ u k)) +
            ∑ k : Fin N, (if k.val + 1 < N then x k ⬝ᵥ (Q *ᵥ x k) else 0) :=
          add_le_add (Finset.sum_le_sum fun k _ ↦ hu_lo k) le_rfl
      _ ≤ ‖z‖ * ‖r‖ := hcancel ▸ hrhs_le
  -- Step 2: Forward recurrence for `x` along `A_det := A - L_det * C`!
  set A_det := A - L_det * C
  let wx : Fin N → (Σ i : V, ι i) → ℝ := fun k ↦
    B *ᵥ u k - rl k +
      if hk0 : 0 < k.val then L_det *ᵥ (C *ᵥ x ⟨k.val - 1, by omega⟩) else 0
  have hx_rec : ∀ k : Fin N,
      x k = wx k + if hk0 : 0 < k.val then A_det *ᵥ x ⟨k.val - 1, by omega⟩ else 0 := fun k ↦ by
    obtain ⟨-, -, hl⟩ := kkt_mulVec_slices A B Q R z.ofLp k
    have hrl_eq : rl k = B *ᵥ u k - x k +
        if hk0 : 0 < k.val then A *ᵥ x ⟨k.val - 1, by omega⟩ else 0 := hl
    ext p
    have hp := congrFun hrl_eq p
    simp only [wx, A_det, Pi.add_apply, Pi.sub_apply] at hp ⊢
    by_cases hk0 : 0 < k.val
    · simp only [hk0, ↓reduceDIte] at hp ⊢
      have hdecomp : (A *ᵥ x ⟨k.val - 1, by omega⟩) p =
          (L_det *ᵥ (C *ᵥ x ⟨k.val - 1, by omega⟩)) p +
            ((A - L_det * C) *ᵥ x ⟨k.val - 1, by omega⟩) p := by
        rw [sub_mulVec, mulVec_mulVec, Pi.sub_apply]; ring
      linarith
    · simp only [hk0, ↓reduceDIte, Pi.zero_apply] at hp ⊢
      linarith
  have hwx_sq : (∑ k : Fin N, ‖WithLp.toLp 2 (wx k)‖ ^ 2) ≤
      3 * L ^ 2 * (∑ k : Fin N, (nu k) ^ 2) + 3 * (∑ k : Fin N, (nrl k) ^ 2) +
        3 * L ^ 2 * ∑ k : Fin N, (nc k) ^ 2 := by
    have hpt : ∀ k : Fin N, ‖WithLp.toLp 2 (wx k)‖ ^ 2 ≤
        3 * L ^ 2 * (nu k) ^ 2 + 3 * (nrl k) ^ 2 +
          3 * L ^ 2 * (if hk0 : 0 < k.val then (nc ⟨k.val - 1, by omega⟩) ^ 2 else 0) := fun k ↦ by
      let d : ℝ := if hk0 : 0 < k.val then nc ⟨k.val - 1, by omega⟩ else 0
      have hd_sq : d ^ 2 = if hk0 : 0 < k.val then (nc ⟨k.val - 1, by omega⟩) ^ 2 else 0 := by
        dsimp [d]; split_ifs <;> simp
      have h1 : ‖WithLp.toLp 2 (wx k)‖ ≤ L * nu k + nrl k + L * d := by
        dsimp only [wx]
        rw [WithLp.toLp_add, WithLp.toLp_sub]
        refine (norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
        · exact (B.l2_opNorm_mulVec (WithLp.toLp 2 (u k))).trans
            (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        · dsimp [d, nc]; split_ifs with hk0 hlt
          · exact (L_det.l2_opNorm_mulVec (WithLp.toLp 2 (C *ᵥ x ⟨k.val - 1, by omega⟩))).trans
              (mul_le_mul_of_nonneg_right hLd (norm_nonneg _))
          · exfalso; have := k.isLt; omega
          · rw [WithLp.toLp_zero, norm_zero, mul_zero]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [← hd_sq]
      nlinarith [sq_nonneg (L * nu k - nrl k), sq_nonneg (L * nu k - L * d),
        sq_nonneg (nrl k - L * d)]
    have hshift_c : (∑ k : Fin N, if hk0 : 0 < k.val then (nc ⟨k.val - 1, by omega⟩) ^ 2 else 0) ≤
        ∑ j : Fin N, (nc j) ^ 2 := by
      have heq : (∑ k : Fin N, if hk0 : 0 < k.val then (nc ⟨k.val - 1, by omega⟩) ^ 2 else 0) =
          ∑ k : Fin N, ∑ j : Fin N, if j.val + 1 = k.val then (nc j) ^ 2 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk0 : 0 < k.val
          · have hlt : k.val - 1 < N := by have := k.isLt; omega
            have hfin : ∀ j : Fin N, (j.val + 1 = k.val) ↔ j = ⟨k.val - 1, hlt⟩ := fun j ↦
              ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            simp [hk0, hfin]
          · simp only [hk0, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              have hne : j.val + 1 ≠ k.val := by omega
              simp [hne]).symm
      rw [heq, Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j.val + 1 < N
      · have hfin : ∀ k : Fin N, (j.val + 1 = k.val) ↔ k = ⟨j.val + 1, hj⟩ :=
          fun k ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
        simp [hfin]
      · rw [Finset.sum_eq_zero fun k _ ↦ by
          have hne : j.val + 1 ≠ k.val := by have := k.isLt; omega
          simp [hne]]
        exact sq_nonneg _
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hshift_c (by positivity : 0 ≤ 3 * L ^ 2)
    linarith
  have hx_bound : (∑ k : Fin N, (nx k) ^ 2) ≤ (κ₀ / (1 - μ)) ^ 2 *
      (3 * L ^ 2 * (∑ k : Fin N, (nu k) ^ 2) + 3 * (∑ k : Fin N, (nrl k) ^ 2) +
        3 * L ^ 2 * ∑ k : Fin N, (nc k) ^ 2) := by
    have hconv := norm_le_sum_of_forward_recurrence A_det hdet x wx hx_rec
    exact (sum_sq_le_of_causal_geom_conv (fun _ ↦ norm_nonneg _) hμ hconv).trans
      (mul_le_mul_of_nonneg_left hwx_sq (sq_nonneg _))
  -- Step 3: Backward recurrence for `lam` along `A_stabᵀ := (A - B * K_stab)ᵀ`!
  set A_stab := A - B * K_stab
  have hAstab_pow : ∀ m : ℕ, ‖(A_stabᵀ) ^ m‖ ≤ κ₀ * μ ^ m := fun m ↦ by
    rw [← transpose_pow, l2_opNorm_tr_real]; exact hstab m
  let vl : Fin N → (Σ i : V, ι i) → ℝ := fun k ↦
    (if k.val + 1 < N then Cᵀ *ᵥ (C *ᵥ x k) else 0) - rx k +
      if hk : k.val + 1 < N then K_stabᵀ *ᵥ (ru ⟨k.val + 1, hk⟩ - R *ᵥ u ⟨k.val + 1, hk⟩) else 0
  have hlam_rec : ∀ k : Fin N,
      lam k = vl k + if hk : k.val + 1 < N then A_stabᵀ *ᵥ lam ⟨k.val + 1, hk⟩ else 0 := fun k ↦ by
    obtain ⟨-, hx, -⟩ := kkt_mulVec_slices A B Q R z.ofLp k
    have hrx_eq : rx k = (if k.val + 1 < N then Q *ᵥ x k else 0) - lam k +
        if hk : k.val + 1 < N then Aᵀ *ᵥ lam ⟨k.val + 1, hk⟩ else 0 := hx
    ext p
    have hp := congrFun hrx_eq p
    simp only [vl, A_stab, Q, Pi.add_apply, Pi.sub_apply] at hp ⊢
    by_cases hk : k.val + 1 < N
    · obtain ⟨hu_next, -, -⟩ := kkt_mulVec_slices A B Q R z.ofLp ⟨k.val + 1, hk⟩
      have hbt : Bᵀ *ᵥ lam ⟨k.val + 1, hk⟩ = ru ⟨k.val + 1, hk⟩ - R *ᵥ u ⟨k.val + 1, hk⟩ := by
        ext q; have hq := congrFun hu_next q
        change ru ⟨k.val + 1, hk⟩ q = (R *ᵥ u ⟨k.val + 1, hk⟩ + Bᵀ *ᵥ lam ⟨k.val + 1, hk⟩) q at hq
        rw [Pi.add_apply] at hq; rw [Pi.sub_apply]; linarith
      simp only [hk, ↓reduceIte, ↓reduceDIte] at hp ⊢
      have hC_eq : ((Cᵀ * C) *ᵥ x k) p = (Cᵀ *ᵥ (C *ᵥ x k)) p := by rw [mulVec_mulVec]
      have hdecomp : (Aᵀ *ᵥ lam ⟨k.val + 1, hk⟩) p =
          (K_stabᵀ *ᵥ (ru ⟨k.val + 1, hk⟩ - R *ᵥ u ⟨k.val + 1, hk⟩)) p +
            ((A - B * K_stab)ᵀ *ᵥ lam ⟨k.val + 1, hk⟩) p := by
        rw [← hbt, transpose_sub, transpose_mul, sub_mulVec, mulVec_mulVec, Pi.sub_apply]; ring
      linarith
    · simp only [hk, ↓reduceIte, ↓reduceDIte, Pi.zero_apply] at hp ⊢
      linarith
  have hvl_sq : (∑ k : Fin N, ‖WithLp.toLp 2 (vl k)‖ ^ 2) ≤
      4 * L ^ 2 * (∑ k : Fin N, (nc k) ^ 2) + 4 * (∑ k : Fin N, (nrx k) ^ 2) +
        4 * L ^ 2 * (∑ k : Fin N, (nru k) ^ 2) + 4 * L ^ 4 * ∑ k : Fin N, (nu k) ^ 2 := by
    have hpt : ∀ k : Fin N, ‖WithLp.toLp 2 (vl k)‖ ^ 2 ≤
        4 * L ^ 2 * (nc k) ^ 2 + 4 * (nrx k) ^ 2 +
          4 * L ^ 2 * (if hk : k.val + 1 < N then (nru ⟨k.val + 1, hk⟩) ^ 2 else 0) +
          4 * L ^ 4 * (if hk : k.val + 1 < N then (nu ⟨k.val + 1, hk⟩) ^ 2 else 0) := fun k ↦ by
      let d₁ : ℝ := if hk : k.val + 1 < N then nru ⟨k.val + 1, hk⟩ else 0
      let d₂ : ℝ := if hk : k.val + 1 < N then nu ⟨k.val + 1, hk⟩ else 0
      have hd₁_sq : d₁ ^ 2 = if hk : k.val + 1 < N then (nru ⟨k.val + 1, hk⟩) ^ 2 else 0 := by
        dsimp [d₁]; split_ifs <;> simp
      have hd₂_sq : d₂ ^ 2 = if hk : k.val + 1 < N then (nu ⟨k.val + 1, hk⟩) ^ 2 else 0 := by
        dsimp [d₂]; split_ifs <;> simp
      have h1 : ‖WithLp.toLp 2 (vl k)‖ ≤ L * nc k + nrx k + L * d₁ + L ^ 2 * d₂ := by
        dsimp only [vl]
        rw [WithLp.toLp_add, WithLp.toLp_sub, add_assoc (L * nc k + nrx k)]
        refine (norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
        · dsimp [nc]; split_ifs
          · exact (Cᵀ.l2_opNorm_mulVec (WithLp.toLp 2 (C *ᵥ x k))).trans
              (mul_le_mul_of_nonneg_right hCt (norm_nonneg _))
          · rw [WithLp.toLp_zero, norm_zero, mul_zero]
        · dsimp [d₁, d₂]; split_ifs with hk
          · have hsub : ‖WithLp.toLp 2 (K_stabᵀ *ᵥ (ru ⟨k.val + 1, hk⟩ - R *ᵥ u ⟨k.val + 1, hk⟩))‖ ≤
                L * (nru ⟨k.val + 1, hk⟩ + L * nu ⟨k.val + 1, hk⟩) := by
              let diffE : EuclideanSpace ℝ (Σ i : V, κ i) :=
                WithLp.toLp 2 (ru ⟨k.val + 1, hk⟩ - R *ᵥ u ⟨k.val + 1, hk⟩)
              let uNextE : EuclideanSpace ℝ (Σ i : V, κ i) :=
                WithLp.toLp 2 (u ⟨k.val + 1, hk⟩)
              refine (K_stabᵀ.l2_opNorm_mulVec diffE).trans
                ((mul_le_mul_of_nonneg_right hKt (norm_nonneg diffE)).trans
                  (mul_le_mul_of_nonneg_left ?_ hL))
              dsimp [diffE]
              exact (norm_sub_le _ _).trans (add_le_add le_rfl
                ((R.l2_opNorm_mulVec uNextE).trans
                  (mul_le_mul_of_nonneg_right hR (norm_nonneg uNextE))))
            linarith
          · rw [WithLp.toLp_zero, norm_zero]; simp
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [← hd₁_sq, ← hd₂_sq]
      set a₁ := L * nc k; set a₂ := nrx k; set a₃ := L * d₁; set a₄ := L ^ 2 * d₂
      have h4sq : (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
          sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
      have : a₁ ^ 2 = L ^ 2 * d₁ ^ 2 + (L ^ 2 * (nc k) ^ 2 - L ^ 2 * d₁ ^ 2) := by ring
      -- Direct ring/linarith from `hsq` and `h4sq`:
      have ha1 : a₁ ^ 2 = L ^ 2 * (nc k) ^ 2 := by dsimp [a₁]; ring
      have ha3 : a₃ ^ 2 = L ^ 2 * d₁ ^ 2 := by dsimp [a₃]; ring
      have ha4 : a₄ ^ 2 = L ^ 4 * d₂ ^ 2 := by dsimp [a₄]; ring
      linarith
    have hshift_next : ∀ f : Fin N → ℝ,
        (∑ k : Fin N, if hk : k.val + 1 < N then (f ⟨k.val + 1, hk⟩) ^ 2 else 0) ≤
          ∑ j : Fin N, (f j) ^ 2 := fun f ↦ by
      have heq : (∑ k : Fin N, if hk : k.val + 1 < N then (f ⟨k.val + 1, hk⟩) ^ 2 else 0) =
          ∑ k : Fin N, ∑ j : Fin N, if k.val + 1 = j.val then (f j) ^ 2 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k.val + 1 < N
          · have hfin : ∀ j : Fin N, (k.val + 1 = j.val) ↔ j = ⟨k.val + 1, hk⟩ :=
              fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
            simp [hk, hfin]
          · simp only [hk, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              have hne : k.val + 1 ≠ j.val := by have := j.isLt; omega
              simp [hne]).symm
      rw [heq, Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj0 : 0 < j.val
      · have hlt : j.val - 1 < N := by have := j.isLt; omega
        have hfin : ∀ k : Fin N, (k.val + 1 = j.val) ↔ k = ⟨j.val - 1, hlt⟩ := fun k ↦
          ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega⟩
        simp [hfin]
      · rw [Finset.sum_eq_zero fun k _ ↦ by
          have hne : k.val + 1 ≠ j.val := by omega
          simp [hne]]
        exact sq_nonneg _
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hm1 := mul_le_mul_of_nonneg_left (hshift_next nru) (by positivity : 0 ≤ 4 * L ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left (hshift_next nu) (by positivity : 0 ≤ 4 * L ^ 4)
    linarith
  have hlam_bound : (∑ k : Fin N, (nl k) ^ 2) ≤ (κ₀ / (1 - μ)) ^ 2 *
      (4 * L ^ 2 * (∑ k : Fin N, (nc k) ^ 2) + 4 * (∑ k : Fin N, (nrx k) ^ 2) +
        4 * L ^ 2 * (∑ k : Fin N, (nru k) ^ 2) + 4 * L ^ 4 * ∑ k : Fin N, (nu k) ^ 2) := by
    have hconv := norm_le_sum_of_backward_recurrence A_stabᵀ hAstab_pow lam vl hlam_rec
    exact (sum_sq_le_of_anticausal_geom_conv (fun _ ↦ norm_nonneg _) hμ hconv).trans
      (mul_le_mul_of_nonneg_left hvl_sq (sq_nonneg _))
  -- Combine scalar bounds!
  set γ : ℝ := κ₀ / (1 - μ)
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hγ_pos : 0 < γ := div_pos (zero_lt_one.trans_le hκ) h1μ
  set SU := ∑ k : Fin N, (nu k) ^ 2
  set SC := ∑ k : Fin N, (nc k) ^ 2
  set SRU := ∑ k : Fin N, (nru k) ^ 2
  set SRX := ∑ k : Fin N, (nrx k) ^ 2
  set SRL := ∑ k : Fin N, (nrl k) ^ 2
  set SX := ∑ k : Fin N, (nx k) ^ 2
  set SL := ∑ k : Fin N, (nl k) ^ 2
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSC_nn : 0 ≤ SC := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSRU_nn : 0 ≤ SRU := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSRX_nn : 0 ≤ SRX := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSRL_nn : 0 ≤ SRL := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz_norm_sq : ‖z‖ ^ 2 = SU + SX + SL := kkt_norm_sq_eq z
  have hr_norm_sq : ‖r‖ ^ 2 = SRU + SRX + SRL := kkt_norm_sq_eq r
  set nz : ℝ := ‖z‖
  set nr : ℝ := ‖r‖
  have hnz_nn : 0 ≤ nz := norm_nonneg z
  have hnr_nn : 0 ≤ nr := norm_nonneg r
  clear_value SU SC SRU SRX SRL SX SL nz nr
  clear u x lam ru rx rl nu nx nl nru nrx nrl nc A_det wx hx_rec hwx_sq A_stab hAstab_pow vl
    hlam_rec hvl_sq Q H r z hCt hKt hB hC hR hK hLd hR_lo hstab hdet
  set cU : ℝ := 1 + 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 4
  set cC : ℝ := 3 * γ ^ 2 * L ^ 2 + 4 * γ ^ 2 * L ^ 2
  set cR : ℝ := 3 * γ ^ 2 + 4 * γ ^ 2 * (1 + L ^ 2)
  set mC : ℝ := max (cU / η) cC
  have hz_le_lin : nz ^ 2 ≤ cU * SU + cC * SC + cR * nr ^ 2 := by
    rw [hz_norm_sq, hr_norm_sq]
    have hdiff : cU * SU + cC * SC + cR * (SRU + SRX + SRL) -
        (SU + γ ^ 2 * (3 * L ^ 2 * SU + 3 * SRL + 3 * L ^ 2 * SC) +
          γ ^ 2 * (4 * L ^ 2 * SC + 4 * SRX + 4 * L ^ 2 * SRU + 4 * L ^ 4 * SU)) =
      3 * γ ^ 2 * (SRU + SRX) + 4 * γ ^ 2 * L ^ 2 * (SRX + SRL) + 4 * γ ^ 2 * (SRU + SRL) := by
      dsimp only [cU, cC, cR]; ring
    have hnn1 : 0 ≤ 3 * γ ^ 2 * (SRU + SRX) := by positivity
    have hnn2 : 0 ≤ 4 * γ ^ 2 * L ^ 2 * (SRX + SRL) := by positivity
    have hnn3 : 0 ≤ 4 * γ ^ 2 * (SRU + SRL) := by positivity
    linarith [hx_bound, hlam_bound]
  have hmC_nn : 0 ≤ mC := le_trans (by positivity : 0 ≤ cC) (le_max_right _ _)
  have hcU_le : cU ≤ mC * η := (div_le_iff₀ hη).mp (le_max_left _ _)
  have hcC_le : cC ≤ mC := le_max_right _ _
  have hz_le_energy : nz ^ 2 ≤ mC * nz * nr + cR * nr ^ 2 := by
    have h1u : cU * SU ≤ (mC * η) * SU := mul_le_mul_of_nonneg_right hcU_le hSU_nn
    have h1c : cC * SC ≤ mC * SC := mul_le_mul_of_nonneg_right hcC_le hSC_nn
    have h2 : mC * (η * SU + SC) ≤ mC * (nz * nr) :=
      mul_le_mul_of_nonneg_left henergy hmC_nn
    linarith
  have hyoung : mC * nz * nr ≤ (1 / 2) * nz ^ 2 + (1 / 2) * mC ^ 2 * nr ^ 2 := by
    have hsq0 : 0 ≤ (nz - mC * nr) ^ 2 := sq_nonneg _
    have hexp : (nz - mC * nr) ^ 2 = nz ^ 2 - 2 * (mC * nz * nr) + mC ^ 2 * nr ^ 2 := by ring
    linarith
  have hz_sq_final : nz ^ 2 ≤ (mC ^ 2 + 2 * cR) * nr ^ 2 := by linarith
  have hrad_pos : 0 < mC ^ 2 + 2 * cR := by
    have hcR_pos : 0 < cR := by dsimp [cR]; positivity
    have hmC_sq : 0 ≤ mC ^ 2 := sq_nonneg mC
    linarith
  have hsqrt_pos : 0 < √(mC ^ 2 + 2 * cR) := Real.sqrt_pos.mpr hrad_pos
  have hz_le_sqrt : nz ≤ √(mC ^ 2 + 2 * cR) * nr := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hsqrt_pos.le hnr_nn)
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    exact hz_sq_final
  change (1 / √(mC ^ 2 + 2 * cR)) * nz ≤ nr
  rw [one_div, inv_mul_le_iff₀ hsqrt_pos]
  exact hz_le_sqrt

end KKTSlicesAndBounds

end KKTOperator

/-! ### 2. Exact finite-horizon DP / KKT block-inverse bridge and infinite-horizon DARE decay -/

section DARESpatialDecay

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {ι κ : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- **Exact finite-horizon dynamic-programming / KKT block-inverse identity**:
for `Q.PosSemidef`, `R.PosDef`, and invertible `H := lqrKKTMatrix A B Q R (N + 1)`, the optimal
horizon-`(N + 1)` initial feedback gain `lqrGain A B R (riccatiIter A B Q R 0 N)` and value iterate
`riccatiIter A B Q R 0 (N + 1)` are extracted algebraically from `H⁻¹` via:
1. `lqrGain A B R (riccatiIter A B Q R 0 N) =
     lqrKKTInitControlProj N * H⁻¹ * (lqrKKTInitCostateEmb N * A)`;
2. `riccatiIter A B Q R 0 (N + 1) =
     Q - Aᵀ * (lqrKKTInitCostateProj N * H⁻¹ * (lqrKKTInitCostateEmb N * A))`. -/
theorem riccatiIter_and_lqrGain_eq_of_lqrKKTMatrix_inv
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {Q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (hH : IsUnit (lqrKKTMatrix A B Q R (N + 1))) :
    let H := lqrKKTMatrix A B Q R (N + 1)
    let P_N := riccatiIter A B Q R 0 N
    lqrGain A B R P_N =
        lqrKKTInitControlProj (V := V) (ι := ι) (κ := κ) N * H⁻¹ *
          (lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N * A) ∧
      riccatiIter A B Q R 0 (N + 1) =
        Q - Aᵀ *
          (lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N * H⁻¹ *
            (lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N * A)) := by
  intro H P_N
  let P : ℕ → Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ := riccatiIter A B Q R 0
  have hP_psd : ∀ m, (P m).PosSemidef := fun m ↦
    posSemidef_riccatiIter A B hQ hR PosSemidef.zero m
  have hH_det : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH
  have hricc_step_acl : ∀ m : ℕ,
      riccatiStep A B Q R (P m) = Q + Aᵀ * P m * (A - B * lqrGain A B R (P m)) := fun m ↦ by
    rw [riccatiStep_def, lqrGain_def, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  let xOpt (x₀ : (Σ i : V, ι i) → ℝ) : ℕ → (Σ i : V, ι i) → ℝ :=
    lqrOptimalTrajectory A B Q R 0 (N + 1) x₀
  let uOpt (x₀ : (Σ i : V, ι i) → ℝ) : ℕ → (Σ i : V, κ i) → ℝ :=
    lqrOptimalControl A B Q R 0 (N + 1) x₀
  let lamOpt (x₀ : (Σ i : V, ι i) → ℝ) (k : Fin (N + 1)) : (Σ i : V, ι i) → ℝ :=
    P (N - k.val) *ᵥ xOpt x₀ (k.val + 1)
  let zStar (x₀ : (Σ i : V, ι i) → ℝ) : (Σ i : V, lqrKKTFiber ι κ (N + 1) i) → ℝ := fun p ↦
    match p.2 with
    | Sum.inl (k, a) => uOpt x₀ k.val ⟨p.1, a⟩
    | Sum.inr (Sum.inl (k, a)) => xOpt x₀ (k.val + 1) ⟨p.1, a⟩
    | Sum.inr (Sum.inr (k, a)) => lamOpt x₀ k ⟨p.1, a⟩
  have hxOpt_step : ∀ (x₀ : (Σ i : V, ι i) → ℝ) (k : ℕ), k < N + 1 →
      xOpt x₀ (k + 1) = A *ᵥ xOpt x₀ k + B *ᵥ uOpt x₀ k := fun x₀ k hk ↦ by
    dsimp only [xOpt, uOpt]
    rw [lqrOptimalTrajectory_succ, ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
      lqrOptimalControl_of_lt A B Q R 0 (N + 1) x₀ hk]
  have huOpt_step : ∀ (x₀ : (Σ i : V, ι i) → ℝ) (k : ℕ), k < N + 1 →
      uOpt x₀ k = -(lqrGain A B R (P (N - k)) *ᵥ xOpt x₀ k) := fun x₀ k hk ↦ by
    dsimp only [uOpt, xOpt, P]
    have hidx : N + 1 - 1 - k = N - k := by omega
    rw [lqrOptimalControl_of_lt A B Q R 0 (N + 1) x₀ hk, hidx]
  have hz_eq : ∀ x₀ : (Σ i : V, ι i) → ℝ,
      H *ᵥ zStar x₀ = -(lqrKKTInitCostateEmb N *ᵥ (A *ᵥ x₀)) := fun x₀ ↦ by
    have hkkt : ∀ k : Fin (N + 1),
        kktU (H *ᵥ zStar x₀) k = 0 ∧
          kktX (H *ᵥ zStar x₀) k = 0 ∧
          kktL (H *ᵥ zStar x₀) k = if k = 0 then -(A *ᵥ x₀) else 0 := fun k ↦ by
      obtain ⟨hu, hx, hl⟩ := kkt_mulVec_slices A B Q R (zStar x₀) k
      have hkU : kktU (zStar x₀) k = uOpt x₀ k.val := rfl
      have hkX : kktX (zStar x₀) k = xOpt x₀ (k.val + 1) := rfl
      have hkL : kktL (zStar x₀) k = lamOpt x₀ k := rfl
      refine ⟨?_, ?_, ?_⟩
      · change kktU (lqrKKTMatrix A B Q R (N + 1) *ᵥ zStar x₀) k = 0
        rw [hu, hkU, hkL]; dsimp only [lamOpt]
        rw [hxOpt_step x₀ k.val k.isLt, huOpt_step x₀ k.val k.isLt]
        have hS_unit := isUnit_lqrControlHessian B hR (hP_psd (N - k.val))
        have hSK := lqrControlHessian_mul_lqrGain A B hS_unit
        set Kk := lqrGain A B R (P (N - k.val))
        set xk := xOpt x₀ k.val
        calc R *ᵥ (-(Kk *ᵥ xk)) + Bᵀ *ᵥ (P (N - k.val) *ᵥ (A *ᵥ xk + B *ᵥ (-(Kk *ᵥ xk))))
            = -((lqrControlHessian B R (P (N - k.val)) * Kk) *ᵥ xk) +
                (Bᵀ * P (N - k.val) * A) *ᵥ xk := by
              rw [lqrControlHessian_def, Matrix.add_mul, add_mulVec]
              simp only [mulVec_neg, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
              abel
          _ = 0 := by rw [hSK, neg_add_cancel]
      · change kktX (lqrKKTMatrix A B Q R (N + 1) *ᵥ zStar x₀) k = 0
        rw [hx, hkX, hkL]
        by_cases hlt : k.val + 1 < N + 1
        · simp only [hlt, ↓reduceIte, ↓reduceDIte]
          change Q *ᵥ xOpt x₀ (k.val + 1) - P (N - k.val) *ᵥ xOpt x₀ (k.val + 1) +
              Aᵀ *ᵥ (P (N - (k.val + 1)) *ᵥ xOpt x₀ (k.val + 1 + 1)) = 0
          have hm : N - k.val = (N - (k.val + 1)) + 1 := by omega
          set m := N - (k.val + 1)
          have hstep2 : xOpt x₀ (k.val + 1 + 1) =
              (A - B * lqrGain A B R (P m)) *ᵥ xOpt x₀ (k.val + 1) := by
            rw [hxOpt_step x₀ (k.val + 1) hlt, huOpt_step x₀ (k.val + 1) hlt, mulVec_neg,
              sub_mulVec, mulVec_mulVec, sub_eq_add_neg]
          have hPm : P (N - k.val) = Q + Aᵀ * P m * (A - B * lqrGain A B R (P m)) := by
            rw [hm]; exact (riccatiIter_succ A B Q R 0 m).trans (hricc_step_acl m)
          rw [hstep2, hPm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
          abel
        · simp only [hlt, ↓reduceIte, ↓reduceDIte, zero_sub, add_zero]
          have hkN : k.val = N := by have := k.isLt; omega
          dsimp only [lamOpt]
          rw [hkN, Nat.sub_self]
          change -(riccatiIter A B Q R 0 0 *ᵥ xOpt x₀ (N + 1)) = 0
          simp
      · change kktL (lqrKKTMatrix A B Q R (N + 1) *ᵥ zStar x₀) k = _
        rw [hl, hkU, hkX]
        by_cases hk0 : 0 < k.val
        · have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk0
          simp only [hk0, hk_ne, ↓reduceDIte, ↓reduceIte]
          change B *ᵥ uOpt x₀ k.val - xOpt x₀ (k.val + 1) + A *ᵥ xOpt x₀ (k.val - 1 + 1) = 0
          have hpred : k.val - 1 + 1 = k.val := by omega
          rw [hpred, hxOpt_step x₀ k.val k.isLt]
          abel
        · have hk_eq0 : k = 0 := Fin.ext (by dsimp; omega)
          subst hk_eq0
          simp only [↓reduceIte]
          have hval0 : (0 : Fin (N + 1)).val = 0 := rfl
          simp only [hval0, lt_self_iff_false, ↓reduceDIte, add_zero, zero_add]
          rw [hxOpt_step x₀ 0 (Nat.succ_pos N)]
          change B *ᵥ uOpt x₀ 0 - (A *ᵥ lqrOptimalTrajectory A B Q R 0 (N + 1) x₀ 0 +
            B *ᵥ uOpt x₀ 0) = -(A *ᵥ x₀)
          rw [lqrOptimalTrajectory_zero]
          abel
    ext ⟨i, r⟩
    rcases r with ⟨k, a⟩ | ⟨k, a⟩ | ⟨k, a⟩
    · have h1 := congrFun (hkkt k).1 ⟨i, a⟩
      have h2 : (-(lqrKKTInitCostateEmb N *ᵥ (A *ᵥ x₀))) ⟨i, Sum.inl (k, a)⟩ = 0 := by
        simp only [Pi.neg_apply, neg_eq_zero, mulVec, dotProduct,
          lqrKKTInitCostateEmb_apply, ite_mul, one_mul, zero_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        have hij : i = p.1 := congrArg Sigma.fst h
        rcases p with ⟨j, c⟩; dsimp at hij; subst hij; simp at h
      exact h1.trans h2.symm
    · have h1 := congrFun (hkkt k).2.1 ⟨i, a⟩
      have h2 : (-(lqrKKTInitCostateEmb (κ := κ) N *ᵥ (A *ᵥ x₀)))
          ⟨i, Sum.inr (Sum.inl (k, a))⟩ = 0 := by
        simp only [Pi.neg_apply, neg_eq_zero, mulVec, dotProduct,
          lqrKKTInitCostateEmb_apply, ite_mul, one_mul, zero_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        have hij : i = p.1 := congrArg Sigma.fst h
        rcases p with ⟨j, c⟩; dsimp at hij; subst hij; simp at h
      exact h1.trans h2.symm
    · have h1 := congrFun (hkkt k).2.2 ⟨i, a⟩
      change (H *ᵥ zStar x₀) ⟨i, Sum.inr (Sum.inr (k, a))⟩ =
        (if k = 0 then -(A *ᵥ x₀) else 0) ⟨i, a⟩ at h1
      rw [h1]
      simp only [Pi.neg_apply, mulVec, dotProduct, lqrKKTInitCostateEmb_apply,
        ite_mul, one_mul, zero_mul]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, Pi.neg_apply]; congr 1; symm
        rw [Fintype.sum_eq_single (⟨i, a⟩ : Σ j, ι j)]
        · simp [mulVec, dotProduct]
        · intro p hp
          refine ite_eq_right_iff.mpr fun h ↦ (hp ?_).elim
          rcases p with ⟨j, c⟩
          have hij : i = j := congrArg Sigma.fst h
          subst hij; have hac : a = c := by simpa using h
          subst hac; rfl
      · simp only [hk, ↓reduceIte, Pi.zero_apply]; symm; rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        rcases p with ⟨j, c⟩
        have hij : i = j := congrArg Sigma.fst h
        subst hij; simp [hk] at h
  have hz_inv : ∀ x₀ : (Σ i : V, ι i) → ℝ,
      zStar x₀ = -(H⁻¹ *ᵥ (lqrKKTInitCostateEmb N *ᵥ (A *ᵥ x₀))) := fun x₀ ↦ by
    have hmul := congrArg (H⁻¹ *ᵥ ·) (hz_eq x₀)
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul H hH_det, one_mulVec, mulVec_neg] at hmul
  refine ⟨?_, ?_⟩
  · ext p q
    let e_q : (Σ j : V, ι j) → ℝ := Pi.single q 1
    have hproj : ∀ z : (Σ i : V, lqrKKTFiber ι κ (N + 1) i) → ℝ,
        (lqrKKTInitControlProj N *ᵥ z) p = z ⟨p.1, Sum.inl (0, p.2)⟩ := fun z ↦ by
      simp [mulVec, dotProduct]
    have hlhs : (lqrGain A B R P_N *ᵥ e_q) p = -(zStar e_q ⟨p.1, Sum.inl (0, p.2)⟩) := by
      change (lqrGain A B R P_N *ᵥ e_q) p = -(uOpt e_q 0 p)
      have h0 : (lqrOptimalTrajectory A B Q R 0 (N + 1) e_q 0) = e_q :=
        lqrOptimalTrajectory_zero A B Q R 0 (N + 1) e_q
      rw [huOpt_step e_q 0 (Nat.succ_pos N), Nat.sub_zero]
      change (lqrGain A B R P_N *ᵥ e_q) p = -(-(lqrGain A B R (P N) *ᵥ
        lqrOptimalTrajectory A B Q R 0 (N + 1) e_q 0) p)
      rw [h0, neg_neg]
    have hrhs : ((lqrKKTInitControlProj N * H⁻¹ * (lqrKKTInitCostateEmb N * A)) *ᵥ e_q) p =
        -(zStar e_q ⟨p.1, Sum.inl (0, p.2)⟩) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, hproj, ← mulVec_mulVec, ← mulVec_mulVec]
      have h1 := congrFun (hz_inv e_q) ⟨p.1, Sum.inl (0, p.2)⟩
      simp only [Pi.neg_apply] at h1; linarith
    have hcol : ∀ M : Matrix (Σ i : V, κ i) (Σ j : V, ι j) ℝ, (M *ᵥ e_q) p = M p q := fun M ↦ by
      simp [e_q, mulVec_single]
    rw [← hcol (lqrGain A B R P_N), ← hcol (lqrKKTInitControlProj N * H⁻¹ * _), hlhs, hrhs]
  · ext p q
    let e_q : (Σ j : V, ι j) → ℝ := Pi.single q 1
    have hproj_apply : ∀ z : (Σ i : V, lqrKKTFiber ι κ (N + 1) i) → ℝ,
        lqrKKTInitCostateProj N *ᵥ z = fun r ↦ z ⟨r.1, Sum.inr (Sum.inr (0, r.2))⟩ := fun z ↦ by
      ext r; simp [mulVec, dotProduct]
    have hlam0 : lqrKKTInitCostateProj N *ᵥ zStar e_q =
        (P_N * (A - B * lqrGain A B R P_N)) *ᵥ e_q := by
      rw [hproj_apply]
      change lamOpt e_q 0 = _
      dsimp only [lamOpt]
      have h0 : (lqrOptimalTrajectory A B Q R 0 (N + 1) e_q 0) = e_q :=
        lqrOptimalTrajectory_zero A B Q R 0 (N + 1) e_q
      have hsub0 : N - (0 : Fin (N + 1)).val = N := Nat.sub_zero N
      have hadd0 : (0 : Fin (N + 1)).val + 1 = 1 := rfl
      rw [hadd0, hsub0, hxOpt_step e_q 0 (Nat.succ_pos N),
        huOpt_step e_q 0 (Nat.succ_pos N), Nat.sub_zero]
      change P N *ᵥ (A *ᵥ lqrOptimalTrajectory A B Q R 0 (N + 1) e_q 0 +
        B *ᵥ (-(lqrGain A B R (P N) *ᵥ lqrOptimalTrajectory A B Q R 0 (N + 1) e_q 0))) = _
      rw [h0, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec e_q B, ← sub_mulVec, mulVec_mulVec]
    have hcostate_inv :
        (lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N * H⁻¹ *
          (lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N * A)) *ᵥ e_q =
          -((P_N * (A - B * lqrGain A B R P_N)) *ᵥ e_q) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      have h1 := congrArg (lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N *ᵥ ·) (hz_inv e_q)
      rw [mulVec_neg, hlam0] at h1
      exact neg_eq_iff_eq_neg.mp h1.symm
    have hPsucc : riccatiIter A B Q R 0 (N + 1) = Q + Aᵀ * P_N * (A - B * lqrGain A B R P_N) :=
      (riccatiIter_succ A B Q R 0 N).trans (hricc_step_acl N)
    have hcol : ∀ M : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ, (M *ᵥ e_q) p = M p q := fun M ↦ by
      simp [e_q, mulVec_single]
    rw [← hcol (riccatiIter A B Q R 0 (N + 1)), ← hcol (Q - _), hPsucc]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec e_q Aᵀ, hcostate_inv, mulVec_neg, sub_neg_eq_add]
    have hassoc : (Aᵀ * P_N * (A - B * lqrGain A B R P_N)) *ᵥ e_q =
        Aᵀ *ᵥ ((P_N * (A - B * lqrGain A B R P_N)) *ᵥ e_q) := by
      rw [Matrix.mul_assoc, mulVec_mulVec]
    rw [hassoc]

/-- **Main Theorem — Uniform Network-Size-Independent Spatial Exponential Decay of the DARE
Stabilizing Solution and Optimal Kalman–LQR Feedback Gain**:
let `D : Digraph V` be symmetric with maximum outdegree `≤ Δ`, let `1 ≤ b`, and let `(A, B, C, R)`
be `b`-block-banded (`C : Matrix (Σ i, π i) (Σ j, ι j) ℝ` so `Cᵀ * C` is `(2 * b)`-block-banded)
with `‖A‖, ‖B‖, ‖C‖, ‖R‖ ≤ L`, `R.PosDef`, `(R - η • 1).PosSemidef` (`0 < η`), and uniform
stabilizability/detectability witnesses `K_stab`, `L_det` (`‖K_stab‖, ‖L_det‖ ≤ L`,
`‖(A - B * K_stab) ^ m‖ ≤ κ₀ * μ ^ m`, `‖(A - L_det * C) ^ m‖ ≤ κ₀ * μ ^ m` with `1 ≤ κ₀`,
`μ ∈ (0, 1)`).
Then for **every** stabilizing DARE solution `P` (`IsStabilizingDARE A B (Cᵀ * C) R P`), both `P`
and the optimal feedback gain `lqrGain A B R P` satisfy `HasSpatialExpDecay` on `D` with explicit
decay rate `ρ ∈ (0, 1)` and amplitudes `C_P, C_K` depending **only** on `(b, Δ, L, η, κ₀, μ)` and
**completely independent** of `Fintype.card V` and the local fiber dimensions! -/
theorem hasSpatialExpDecay_isStabilizingDARE
    {π : V → Type*} [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)]
    {D : Digraph V} (hsymm : D.IsSymmetric) {Δ : ℕ} (hΔ : ∀ v : V, D.outDegree v ≤ Δ)
    {b : ℕ} (hb : 1 ≤ b)
    {A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    {B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ}
    {C : Matrix (Σ i : V, π i) (Σ j : V, ι j) ℝ}
    {R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ}
    {K_stab : Matrix (Σ i : V, κ i) (Σ j : V, ι j) ℝ}
    {L_det : Matrix (Σ i : V, ι i) (Σ j : V, π j) ℝ}
    (hA_band : IsGraphBlockBanded D b A) (hB_band : IsGraphBlockBanded D b B)
    (hC_band : IsGraphBlockBanded D b C) (hR_band : IsGraphBlockBanded D b R)
    {L η κ₀ μ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hκ : 1 ≤ κ₀) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hA_norm : ‖A‖ ≤ L) (hB_norm : ‖B‖ ≤ L) (hC_norm : ‖C‖ ≤ L) (hR_norm : ‖R‖ ≤ L)
    (hK_norm : ‖K_stab‖ ≤ L) (hLd_norm : ‖L_det‖ ≤ L)
    (hR_pd : R.PosDef)
    (hR_lo : (R - η • (1 : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ)).PosSemidef)
    (hstab : ∀ m : ℕ, ‖(A - B * K_stab) ^ m‖ ≤ κ₀ * μ ^ m)
    (hdet : ∀ m : ℕ, ‖(A - L_det * C) ^ m‖ ≤ κ₀ * μ ^ m)
    {P : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    (hP : IsStabilizingDARE A B (Cᵀ * C) R P) :
    let b₂ : ℕ := 2 * b
    let L_Q : ℝ := max L (L ^ 2)
    let M_hi : ℝ := 3 * L_Q + 2
    let α : ℝ := lqrKKTCoercivityAlpha L η κ₀ μ
    let μ_kkt : ℝ := M_hi ^ 2 / (M_hi ^ 2 + α ^ 2)
    let ρ : ℝ := μ_kkt ^ ((1 : ℝ) / ((2 * b₂ : ℕ) : ℝ))
    let B_b : ℝ := ((Δ : ℝ) + 1) ^ b
    let B_b2 : ℝ := ((Δ : ℝ) + 1) ^ b₂
    let C_Hinv : ℝ := B_b2 * (α ^ 2)⁻¹ * M_hi * (ρ⁻¹) ^ b₂
    let C_K : ℝ := B_b * C_Hinv * L * (ρ⁻¹) ^ b
    let C_P : ℝ := L ^ 2 * (ρ⁻¹) ^ b₂ + B_b * L * C_K * (ρ⁻¹) ^ b
    HasSpatialExpDecay D C_P ρ P ∧
      HasSpatialExpDecay D C_K ρ (lqrGain A B R P) := by
  intro b₂ L_Q M_hi α μ_kkt ρ B_b B_b2 C_Hinv C_K C_P
  set Q := Cᵀ * C
  have hQ_psd : Q.PosSemidef := by
    simpa only [Q, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  have hQ_band : IsGraphBlockBanded D b₂ Q := by
    dsimp only [Q, b₂]; rw [two_mul]; exact (hC_band.transpose hsymm).mul hC_band
  have hQ_norm : ‖Q‖ ≤ L ^ 2 := by
    calc ‖Cᵀ * C‖ ≤ ‖Cᵀ‖ * ‖C‖ := l2_opNorm_mul _ _
      _ ≤ L ^ 2 := by
          rw [l2_opNorm_tr_real, sq]
          exact mul_le_mul hC_norm hC_norm (norm_nonneg _) hL
  have hL_Q_nn : 0 ≤ L_Q := hL.trans (le_max_left L (L ^ 2))
  have hb₂_ge : 1 ≤ b₂ := by dsimp [b₂]; omega
  have hb_le_b₂ : b ≤ b₂ := by dsimp [b₂]; omega
  obtain ⟨hα_pos, hα_le_3L⟩ := lqrKKTCoercivityAlpha_pos hL hη hκ hμ
  have hα_le_M : α ≤ M_hi := by
    dsimp only [M_hi, α]
    have : L ≤ L_Q := le_max_left L (L ^ 2)
    linarith
  have hrev : D.reverse = D := Digraph.isSymmetric_iff_reverse_eq.mp hsymm
  have hball_b : ∀ v : V, ((digraphClosedBall D v b).card : ℝ) ≤ B_b := fun v ↦ by
    dsimp only [B_b]; exact_mod_cast card_digraphClosedBall_le_pow hΔ v b
  have hball_in_b : ∀ v : V, ((digraphClosedBall D.reverse v b).card : ℝ) ≤ B_b := fun v ↦ by
    rw [hrev]; exact hball_b v
  -- Step 1: Uniform spatial exponential decay for every finite-horizon iterate `N`!
  have hiter_sed : ∀ N : ℕ,
      HasSpatialExpDecay D C_K ρ (lqrGain A B R (riccatiIter A B Q R 0 N)) ∧
        HasSpatialExpDecay D C_P ρ (riccatiIter A B Q R 0 (N + 1)) := fun N ↦ by
    let H := lqrKKTMatrix A B Q R (N + 1)
    have hH_band : IsGraphBlockBanded D b₂ H :=
      isGraphBlockBanded_lqrKKTMatrix hsymm (hA_band.mono hb_le_b₂) (hB_band.mono hb_le_b₂)
        hQ_band (hR_band.mono hb_le_b₂) (N + 1)
    have hH_upper : ‖H‖ ≤ M_hi :=
      lqrKKTMatrix_opNorm_le hL_Q_nn (hA_norm.trans (le_max_left _ _))
        (hB_norm.trans (le_max_left _ _)) (hQ_norm.trans (le_max_right _ _))
        (hR_norm.trans (le_max_left _ _)) (N + 1)
    have hH_coerc : ∀ z, α * ‖z‖ ≤ ‖H.toEuclideanLin z‖ :=
      lqrKKTMatrix_coercive hL hη hκ hμ hB_norm hC_norm hR_norm hK_norm hLd_norm hR_lo hstab hdet
        (N + 1)
    obtain ⟨hH_unit, hHinv_sed⟩ :=
      hH_band.hasSpatialExpDecay_inv_of_norm_bounds hsymm hΔ hb₂_ge hα_pos hα_le_M hH_upper
        hH_coerc
    have hHinv_sed' : HasSpatialExpDecay D C_Hinv ρ H⁻¹ := hHinv_sed
    have hρ_mem : ρ ∈ Set.Ioo 0 1 := hHinv_sed'.2.1
    -- `E_A := lqrKKTInitCostateEmb N * A` is `b`-block-banded with `‖E_A‖ ≤ L`:
    let E_A := lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N * A
    have hEA_band : IsGraphBlockBanded D b E_A := by
      simpa using (isGraphBlockBanded_lqrKKTInitCostateEmb D 0 N).mul hA_band
    have hEA_norm : ‖E_A‖ ≤ L := by
      calc ‖E_A‖ ≤ ‖lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N‖ * ‖A‖ :=
            l2_opNorm_mul _ _
        _ ≤ 1 * L := mul_le_mul (l2_opNorm_lqrKKTInitCostateEmb_le_one N) hA_norm
            (norm_nonneg _) zero_le_one
        _ = L := one_mul L
    have hprod_sed : HasSpatialExpDecay D C_K ρ (H⁻¹ * E_A) :=
      hHinv_sed'.mul_isGraphBlockBanded hEA_band hL hEA_norm (by positivity) hball_in_b
    obtain ⟨hK_eq, hP_eq⟩ := riccatiIter_and_lqrGain_eq_of_lqrKKTMatrix_inv hQ_psd hR_pd N hH_unit
    have hK_sed : HasSpatialExpDecay D C_K ρ (lqrGain A B R (riccatiIter A B Q R 0 N)) := by
      rw [hK_eq, Matrix.mul_assoc]
      exact hprod_sed.lqrKKTInitControlProj_mul
    have hP_sed : HasSpatialExpDecay D C_P ρ (riccatiIter A B Q R 0 (N + 1)) := by
      rw [hP_eq, Matrix.mul_assoc (lqrKKTInitCostateProj N)]
      have hcostate_sed : HasSpatialExpDecay D C_K ρ
          (lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N * (H⁻¹ * E_A)) :=
        hprod_sed.lqrKKTInitCostateProj_mul
      have hAt_prod_sed : HasSpatialExpDecay D (B_b * L * C_K * (ρ⁻¹) ^ b) ρ
          (Aᵀ * (lqrKKTInitCostateProj N * (H⁻¹ * E_A))) :=
        (hA_band.transpose hsymm).mul_hasSpatialExpDecay hL
          ((l2_opNorm_tr_real A).trans_le hA_norm) hcostate_sed (by positivity) hball_b
      have hQ_sed : HasSpatialExpDecay D (L ^ 2 * (ρ⁻¹) ^ b₂) ρ Q :=
        hQ_band.hasSpatialExpDecay (sq_nonneg L) hQ_norm hρ_mem
      have hsub_sed := hQ_sed.sub hAt_prod_sed
      rwa [max_self] at hsub_sed
    exact ⟨hK_sed, hP_sed⟩
  -- Step 2: Pass to the limit `N → ∞` using `tendsto_riccatiIter_zero` and uniqueness of
  -- stabilizing DARE!
  have hstab_pair : IsStabilizable A B :=
    ⟨K_stab, isSchurStable_iff_exists_mulVec_norm_bound.mpr ⟨κ₀, zero_lt_one.trans_le hκ, μ, hμ,
      fun k x ↦ ((WithLp.toLp 2 x |> ((A - B * K_stab) ^ k).l2_opNorm_mulVec)).trans
        (mul_le_mul_of_nonneg_right (hstab k) (norm_nonneg (WithLp.toLp 2 x)))⟩⟩
  have hdet_pair : IsDetectable A C :=
    isDetectable_iff.mpr ⟨L_det, isSchurStable_iff_exists_mulVec_norm_bound.mpr
      ⟨κ₀, zero_lt_one.trans_le hκ, μ, hμ, fun k x ↦
        (((A - L_det * C) ^ k).l2_opNorm_mulVec (WithLp.toLp 2 x)).trans
          (mul_le_mul_of_nonneg_right (hdet k) (norm_nonneg (WithLp.toLp 2 x)))⟩⟩
  have hlim_Pstar : Tendsto (riccatiIter A B Q R 0) atTop
      (𝓝 (loewnerLim (riccatiIter A B Q R 0))) :=
    tendsto_riccatiIter_zero hQ_psd hR_pd hstab_pair
  have hPstar_dare : IsStabilizingDARE A B Q R (loewnerLim (riccatiIter A B Q R 0)) :=
    isStabilizingDARE_loewnerLim_riccatiIter hR_pd hstab_pair hdet_pair
  have hP_eq_lim : P = loewnerLim (riccatiIter A B Q R 0) :=
    eq_of_isStabilizingDARE hQ_psd hR_pd hP hPstar_dare
  have hlim_P_succ : Tendsto (fun N : ℕ ↦ riccatiIter A B Q R 0 (N + 1)) atTop (𝓝 P) :=
    (hP_eq_lim ▸ hlim_Pstar).comp (tendsto_add_atTop_nat 1)
  have hP_sed_final : HasSpatialExpDecay D C_P ρ P :=
    HasSpatialExpDecay.of_tendsto hlim_P_succ fun N ↦ (hiter_sed N).2
  have hlim_K : Tendsto (fun N : ℕ ↦ lqrGain A B R (riccatiIter A B Q R 0 N)) atTop
      (𝓝 (lqrGain A B R P)) := by
    have hlim_PN : Tendsto (riccatiIter A B Q R 0) atTop (𝓝 P) := hP_eq_lim ▸ hlim_Pstar
    have hSinv : ContinuousAt (fun M ↦ (lqrControlHessian B R M)⁻¹) P := by
      simp only [lqrControlHessian_def]
      exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)).continuousAt.matrix_inv
        (posDef_lqrControlHessian B hR_pd hP.1).det_pos.ne'
    have hg : Continuous fun q : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ ×
          Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ ↦ q.2 * (Bᵀ * q.1 * A) :=
      continuous_snd.matrix_mul
        ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const)
    simpa only [Function.comp_def, lqrGain_def] using
      (hg.tendsto (P, (lqrControlHessian B R P)⁻¹)).comp
        (hlim_PN.prodMk_nhds (hSinv.tendsto.comp hlim_PN))
  exact ⟨hP_sed_final, HasSpatialExpDecay.of_tendsto hlim_K fun N ↦ (hiter_sed N).1⟩

/-- **Existential uniform DARE spatial decay constant theorem**:
the spatial decay rate `ρ ∈ (0, 1)` and amplitudes `C_P, C_K` are chosen **before** quantifying
over the finite vertex type `V`, local fiber dimensions `ι, κ, π`, digraph `D`, and system matrices
`(A, B, C, R, P)`, certifying complete network-size independence. -/
theorem exists_hasSpatialExpDecay_dare_constants
    (b Δ : ℕ) (hb : 1 ≤ b) {L η κ₀ μ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hκ : 1 ≤ κ₀) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (C_P C_K ρ : ℝ), 0 ≤ C_P ∧ 0 ≤ C_K ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V]
        (ι κ π : V → Type*) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
        [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)]
        (D : Digraph V), D.IsSymmetric → (∀ v : V, D.outDegree v ≤ Δ) →
        ∀ (A : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)
        (B : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ)
        (C : Matrix (Σ i : V, π i) (Σ j : V, ι j) ℝ)
        (R : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ)
        (K_stab : Matrix (Σ i : V, κ i) (Σ j : V, ι j) ℝ)
        (L_det : Matrix (Σ i : V, ι i) (Σ j : V, π j) ℝ)
        (P : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ),
        IsGraphBlockBanded D b A → IsGraphBlockBanded D b B →
        IsGraphBlockBanded D b C → IsGraphBlockBanded D b R →
        ‖A‖ ≤ L → ‖B‖ ≤ L → ‖C‖ ≤ L → ‖R‖ ≤ L →
        ‖K_stab‖ ≤ L → ‖L_det‖ ≤ L → R.PosDef →
        (R - η • (1 : Matrix (Σ i : V, κ i) (Σ j : V, κ j) ℝ)).PosSemidef →
        (∀ m : ℕ, ‖(A - B * K_stab) ^ m‖ ≤ κ₀ * μ ^ m) →
        (∀ m : ℕ, ‖(A - L_det * C) ^ m‖ ≤ κ₀ * μ ^ m) →
        IsStabilizingDARE A B (Cᵀ * C) R P →
        HasSpatialExpDecay D C_P ρ P ∧ HasSpatialExpDecay D C_K ρ (lqrGain A B R P) := by
  let b₂ : ℕ := 2 * b; let L_Q : ℝ := max L (L ^ 2); let M_hi : ℝ := 3 * L_Q + 2
  let α : ℝ := lqrKKTCoercivityAlpha L η κ₀ μ
  let μ_kkt : ℝ := M_hi ^ 2 / (M_hi ^ 2 + α ^ 2)
  let ρ : ℝ := μ_kkt ^ ((1 : ℝ) / ((2 * b₂ : ℕ) : ℝ))
  let B_b : ℝ := ((Δ : ℝ) + 1) ^ b; let B_b2 : ℝ := ((Δ : ℝ) + 1) ^ b₂
  let C_Hinv : ℝ := B_b2 * (α ^ 2)⁻¹ * M_hi * (ρ⁻¹) ^ b₂
  let C_K : ℝ := B_b * C_Hinv * L * (ρ⁻¹) ^ b
  let C_P : ℝ := L ^ 2 * (ρ⁻¹) ^ b₂ + B_b * L * C_K * (ρ⁻¹) ^ b
  obtain ⟨hα_pos, _⟩ := lqrKKTCoercivityAlpha_pos hL hη hκ hμ
  have hM_pos : 0 < M_hi := by
    have : 0 ≤ L_Q := hL.trans (le_max_left L (L ^ 2)); dsimp [M_hi]; linarith
  have hμ_pos : 0 < μ_kkt := div_pos (sq_pos_of_pos hM_pos) (by positivity)
  have hμ_lt : μ_kkt < 1 := (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos hα_pos])
  have hb4_pos : (0 : ℝ) < ((2 * b₂ : ℕ) : ℝ) := by
    exact_mod_cast (by dsimp [b₂]; omega : 0 < 2 * b₂)
  refine ⟨C_P, C_K, ρ, by positivity, by positivity,
    ⟨Real.rpow_pos_of_pos hμ_pos _,
      Real.rpow_lt_one hμ_pos.le hμ_lt (div_pos zero_lt_one hb4_pos)⟩, ?_⟩
  intro V _ _ ι κ π _ _ _ _ _ _ D hsymm hΔ A B C R K_stab L_det P
    hAb hBb hCb hRb hAn hBn hCn hRn hKn hLdn hRpd hRlo hstab hdet hP
  exact hasSpatialExpDecay_isStabilizingDARE hsymm hΔ hb hAb hBb hCb hRb
    hL hη hκ hμ hAn hBn hCn hRn hKn hLdn hRpd hRlo hstab hdet hP

end DARESpatialDecay

/-! ### 3. Non-diagonal coupled `Fin 3` path-graph DARE spatial decay witness -/

section CoupledFinThreeWitness

/-- Concrete non-diagonal coupled `Fin 3` path-graph DARE system (`A` has nearest-neighbor coupling
`1 / 8` along `0 ↔ 1 ↔ 2` so `A` is genuinely non-diagonal and coupled across all three vertices,
`B = C = R = 1`) admitting a unique stabilizing DARE solution `P` with verified
`HasSpatialExpDecay` on `pathDigraphFinThree`. -/
theorem exists_coupled_dare_spatial_decay_fin_three :
    ∃ (A B C R P : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ) (C_P C_K ρ : ℝ),
      A ⟨0, ()⟩ ⟨1, ()⟩ ≠ 0 ∧
      IsGraphBlockBanded pathDigraphFinThree 1 A ∧
      IsStabilizingDARE A B (Cᵀ * C) R P ∧
      HasSpatialExpDecay pathDigraphFinThree C_P ρ P ∧
      HasSpatialExpDecay pathDigraphFinThree C_K ρ (lqrGain A B R P) := by
  let A : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ :=
    Matrix.of fun p q ↦ if pathDigraphFinThree.Adj p.1 q.1 then (1 / 8 : ℝ) else 0
  let I3 : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ := 1
  have hA01 : A ⟨0, ()⟩ ⟨1, ()⟩ ≠ 0 := by simp [A]
  have hA_band : IsGraphBlockBanded pathDigraphFinThree 1 A := fun i j hgt ↦ by
    ext ⟨⟩ ⟨⟩; simp only [sigmaBlock_apply, A, Matrix.of_apply, Matrix.zero_apply]
    refine ite_eq_right_iff.mpr fun hadj ↦ ?_
    have hle1 : pathDigraphFinThree.edist i j ≤ ((1 : ℕ) : ENat) :=
      pathDigraphFinThree.edist_le_iff_exists_arrowWalk.mpr
        ⟨TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil i) (t := i) (x := j) (PLift.up hadj),
          le_rfl⟩
    exact (not_lt_of_ge hle1 hgt).elim
  have hA_norm : ‖A‖ ≤ (1 / 2 : ℝ) := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hval : ∀ p : Σ _ : Fin 3, Unit,
        ((A *ᵥ x.ofLp) p) ^ 2 ≤ (1 / 32 : ℝ) * ∑ q : Σ _ : Fin 3, Unit, (x.ofLp q) ^ 2 :=
      fun p ↦ by
        have hsum : (A *ᵥ x.ofLp) p = ∑ q : Σ _ : Fin 3, Unit,
            (if pathDigraphFinThree.Adj p.1 q.1 then (1 / 8 : ℝ) else 0) * x.ofLp q := by
          simp [A, mulVec, dotProduct]
        rw [hsum]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun q : Σ _ : Fin 3, Unit ↦ if pathDigraphFinThree.Adj p.1 q.1 then (1 / 8 : ℝ) else 0)
          (fun q ↦ x.ofLp q)
        have hcard : (∑ q : Σ _ : Fin 3, Unit,
            (if pathDigraphFinThree.Adj p.1 q.1 then (1 / 8 : ℝ) else 0) ^ 2) ≤ 1 / 32 := by
          rcases p with ⟨i, ⟨⟩⟩
          fin_cases i <;>
            simp [Fintype.sum_sigma, Fin.sum_univ_three, pathDigraphFinThree_adj_iff] <;>
            norm_num
        exact hcs.trans (mul_le_mul_of_nonneg_right hcard
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      calc (∑ p : Σ _ : Fin 3, Unit, ((A.toEuclideanLin x).ofLp p) ^ 2)
          ≤ ∑ _p : Σ _ : Fin 3, Unit,
              (1 / 32 : ℝ) * ∑ q : Σ _ : Fin 3, Unit, (x.ofLp q) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hval p
        _ = (3 / 32 : ℝ) * ∑ q : Σ _ : Fin 3, Unit, (x.ofLp q) ^ 2 := by
            simp [Fintype.sum_sigma]; ring
        _ ≤ (1 / 4 : ℝ) * ∑ q : Σ _ : Fin 3, Unit, (x.ofLp q) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ((1 / 2 : ℝ) * √(∑ q : Σ _ : Fin 3, Unit, (x.ofLp q) ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; norm_num
        _ = ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
            congr 2; rw [← Real.sqrt_sq (norm_nonneg x)]
            congr 1; simp [EuclideanSpace.norm_sq_eq]
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg x))
  have hApow : ∀ m : ℕ, ‖(A - I3 * (0 : Matrix _ _ ℝ)) ^ m‖ ≤ 1 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [Matrix.mul_zero, sub_zero, one_mul]
    cases m with
    | zero => rw [pow_zero, pow_zero]; exact l2_opNorm_one_le
    | succ m =>
      exact (norm_pow_le' A (Nat.succ_pos m)).trans
        (pow_le_pow_left₀ (norm_nonneg A) hA_norm (m + 1))
  have hApow_det : ∀ m : ℕ, ‖(A - (0 : Matrix _ _ ℝ) * I3) ^ m‖ ≤ 1 * (1 / 2 : ℝ) ^ m :=
    fun m ↦ by simpa using hApow m
  have hdeg : ∀ v : Fin 3, pathDigraphFinThree.outDegree v ≤ 3 := fun v ↦ by
    rw [pathDigraphFinThree.outDegree_eq_ncard]
    exact (Set.ncard_le_ncard (t := Set.univ) (Set.subset_univ _) Set.finite_univ).trans (by simp)
  have hA_schur : A.IsSchurStable :=
    isSchurStable_iff_exists_mulVec_norm_bound.mpr
      ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k x ↦ by
        have hk : ‖A ^ k‖ ≤ 1 * (1 / 2 : ℝ) ^ k := by
          have := hApow k; rwa [Matrix.mul_zero, sub_zero] at this
        exact ((A ^ k).l2_opNorm_mulVec (WithLp.toLp 2 x)).trans
          (mul_le_mul_of_nonneg_right hk (norm_nonneg (WithLp.toLp 2 x)))⟩
  have hstab : IsStabilizable A I3 := ⟨0, by simpa using hA_schur⟩
  have hdet : IsDetectable A I3 := isDetectable_iff.mpr ⟨0, by simpa using hA_schur⟩
  let P := loewnerLim (riccatiIter A I3 (I3ᵀ * I3) I3 0)
  have hP_dare : IsStabilizingDARE A I3 (I3ᵀ * I3) I3 P :=
    isStabilizingDARE_loewnerLim_riccatiIter PosDef.one hstab hdet
  have hI_band : IsGraphBlockBanded pathDigraphFinThree 1 I3 :=
    isGraphBlockBanded_one pathDigraphFinThree 1
  have hI_lo : (I3 - (1 : ℝ) • I3).PosSemidef := by rw [one_smul, sub_self]; exact PosSemidef.zero
  have hsed := hasSpatialExpDecay_isStabilizingDARE
    isSymmetric_pathDigraphFinThree hdeg le_rfl hA_band hI_band hI_band hI_band
    (L := 1) (η := 1) (κ₀ := 1) (μ := 1 / 2)
    zero_le_one zero_lt_one le_rfl ⟨by norm_num, by norm_num⟩
    (hA_norm.trans (by norm_num)) l2_opNorm_one_le l2_opNorm_one_le l2_opNorm_one_le
    (by simp) (by simp) PosDef.one hI_lo hApow hApow_det hP_dare
  exact ⟨A, I3, I3, I3, P, _, _, _, hA01, hA_band, hP_dare, hsed.1, hsed.2⟩

end CoupledFinThreeWitness

end Matrix
