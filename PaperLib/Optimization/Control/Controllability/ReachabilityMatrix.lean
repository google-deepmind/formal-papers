module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Steering
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Chebyshev

/-!
# Reverse-Ordered Reachability Matrices, Affine Trajectories, and Stacked Euclidean Bounds

This module develops the reverse-ordered $k$-step reachability matrix
$\mathcal{R}_k(A, M) = \begin{bmatrix} A^{k-1} M & \cdots & A M & M \end{bmatrix}$, discrete-time
affine/noisy state trajectories, block-vector stacking helpers, and stacked Euclidean $L^2$ norm
estimates:

1. **Reverse-ordered reachability matrix (`Matrix.reachabilityMatrix`)**: block-column matrix
   `Matrix.reachabilityMatrix A M k : Matrix n (Fin k × m) R`, base cases at $k = 0, 1$,
   block-column indexing identities, linearity in $M$, ring-homomorphism compatibility,
   matrix-vector multiplication expansion, and exact Gramian product factorization
   `Matrix.reachabilityMatrix_mul_transpose_eq_controllabilityGramian`.
2. **Affine/noisy trajectories (`Matrix.affineControlTrajectory`)**: recursive evolution
   $x_{t+1} = A x_t + B u_t + w_t$ over commutative rings, zero-noise reduction to
   `Matrix.controlTrajectory`, decomposition into forced and disturbance trajectories, linearity,
   causality, time-shift semigroup law, and variation-of-constants sum formula
   `Matrix.affineControlTrajectory_eq_pow_add_sum`.
3. **Stacked block-vector helper (`Matrix.windowBlockVec`) and exact block-matrix trajectory laws**:
   contiguous time-window stacking `Matrix.windowBlockVec f t k`, block matrix-vector identity
   `Matrix.reachabilityMatrix_mulVec_windowBlockVec`, and exact block-matrix trajectory formulas
   `Matrix.affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix` and
   `Matrix.controlTrajectory_eq_pow_add_reachabilityMatrix_mulVec`.
4. **Subspace, rank, and similarity bridges**: exact column-space equality
   `Matrix.range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo`, stabilization of rank to
   `Matrix.controllabilityRank` at and above `Fintype.card n`, rank domination
   `Matrix.rank_reachabilityMatrix_le_controllabilityRank`, and similarity conjugation identity
   `Matrix.reachabilityMatrix_conj`.
5. **Stacked Euclidean $L^2$ bounds (`WithLp.toLp 2`)**: exact norm-squared sum
   `Matrix.norm_toLp_blockVec_sq`, quartic Cauchy–Schwarz bound
   `Matrix.norm_toLp_blockVec_pow_four_le`, component domination
   `Matrix.norm_component_le_norm_toLp_blockVec`, uniform-bound estimate
   `Matrix.norm_toLp_blockVec_le_sqrt_mul`, and $L^2$ operator-norm trajectory bounds.
6. **Concrete `Fin 2` witnesses**: full-rank 2-step reachable pair using `Matrix.shiftMatrixFinTwo`
   and uncontrollable `(1, e₀)` witness with rank $1 < 2$.

## Main declarations

- `Matrix.reachabilityMatrix`, `Matrix.reachabilityMatrix_def`, `Matrix.reachabilityMatrix_apply`,
  `Matrix.reachabilityMatrix_zero`, `Matrix.reachabilityMatrix_one`,
  `Matrix.reachabilityMatrix_mul_transpose_eq_controllabilityGramian`.
- `Matrix.affineControlTrajectory`, `Matrix.affineControlTrajectory_def`,
  `Matrix.affineControlTrajectory_zero`, `Matrix.affineControlTrajectory_succ`,
  `Matrix.affineControlTrajectory_zero_noise`, `Matrix.affineControlTrajectory_add_time`,
  `Matrix.affineControlTrajectory_eq_pow_add_sum`.
- `Matrix.windowBlockVec`, `Matrix.windowBlockVec_def`, `Matrix.windowBlockVec_apply`,
  `Matrix.reachabilityMatrix_mulVec_windowBlockVec`.
- `Matrix.affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix`,
  `Matrix.controlTrajectory_eq_pow_add_reachabilityMatrix_mulVec`.
- `Matrix.range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo`,
  `Matrix.rank_reachabilityMatrix_card_eq_controllabilityRank`,
  `Matrix.rank_reachabilityMatrix_le_controllabilityRank`,
  `Matrix.rank_reachabilityMatrix_eq_controllabilityRank_of_card_le`,
  `Matrix.isControllable_iff_rank_reachabilityMatrix_card`,
  `Matrix.isControllable_of_rank_reachabilityMatrix_eq_card`,
  `Matrix.posDef_controllabilityGramian_iff_rank_reachabilityMatrix`,
  `Matrix.reachabilityMatrix_conj`.
- `Matrix.norm_toLp_windowBlockVec_sq`, `Matrix.norm_toLp_windowBlockVec_pow_four_le`,
  `Matrix.norm_component_le_norm_toLp_windowBlockVec`,
  `Matrix.norm_toLp_windowBlockVec_le_sqrt_mul`.
- `Matrix.rank_reachabilityMatrix_shiftMatrixFinTwo_two`,
  `Matrix.rank_reachabilityMatrix_one_replicateCol_single_zero`,
  `Matrix.exists_reachabilityMatrix_fin_two_witnesses`.

## References

* Debasish Chatterjee, Peter Hokayem, Federico Ramponi, John Lygeros, *On mean-square
  boundedness of stochastic linear systems with quantized observations*, arXiv:1103.4959 (2011)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Matrix

/-! ### Reverse-ordered $k$-step reachability matrix -/

section ReachabilityMatrix
variable {R n m : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- The reverse-ordered $k$-step reachability matrix
$\mathcal{R}_k(A, M) = \begin{bmatrix} A^{k-1} M & \cdots & A M & M \end{bmatrix}$ over a
semiring $R$, with columns indexed by `Fin k × m`. -/
def reachabilityMatrix (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    Matrix n (Fin k × m) R :=
  Matrix.of fun i p ↦ (A ^ (k - 1 - (p.1 : ℕ)) * M) i p.2

/-- Definitional entrywise formula for `Matrix.reachabilityMatrix`. -/
theorem reachabilityMatrix_def (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    reachabilityMatrix A M k =
      Matrix.of fun i p ↦ (A ^ (k - 1 - (p.1 : ℕ)) * M) i p.2 := rfl

/-- Entrywise evaluation of `Matrix.reachabilityMatrix`. -/
@[simp, grind =]
lemma reachabilityMatrix_apply (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (i : n) (p : Fin k × m) :
    reachabilityMatrix A M k i p = (A ^ (k - 1 - (p.1 : ℕ)) * M) i p.2 := rfl

/-- At horizon $0$, `Matrix.reachabilityMatrix A M 0` has empty column index and equals `0`. -/
@[simp, grind =]
lemma reachabilityMatrix_zero (A : Matrix n n R) (M : Matrix n m R) :
    reachabilityMatrix A M 0 = 0 := by
  ext i p
  exact p.1.elim0

/-- At horizon $1$, `Matrix.reachabilityMatrix A M 1` agrees with `M` reindexed along `Prod.snd`. -/
theorem reachabilityMatrix_one (A : Matrix n n R) (M : Matrix n m R) :
    reachabilityMatrix A M 1 = M.submatrix id Prod.snd := by
  ext i p
  simp [Fin.eq_zero p.1]

/-- Entrywise evaluation of `Matrix.reachabilityMatrix A M 1`. -/
theorem reachabilityMatrix_one_apply (A : Matrix n n R) (M : Matrix n m R)
    (i : n) (p : Fin 1 × m) :
    reachabilityMatrix A M 1 i p = M i p.2 := by
  simp [Fin.eq_zero p.1]

/-- Column $0$ of `Matrix.reachabilityMatrix A M (k + 1)` is the block $A^k M$. -/
theorem reachabilityMatrix_apply_zero (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (i : n) (c : m) :
    reachabilityMatrix A M (k + 1) i (0, c) = (A ^ k * M) i c := by
  simp

/-- Column `j.succ` of `Matrix.reachabilityMatrix A M (k + 1)` agrees with column `j` of
`Matrix.reachabilityMatrix A M k`. -/
theorem reachabilityMatrix_apply_succ (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (i : n) (j : Fin k) (c : m) :
    reachabilityMatrix A M (k + 1) i (j.succ, c) = reachabilityMatrix A M k i (j, c) := by
  rw [reachabilityMatrix_apply, reachabilityMatrix_apply, Fin.val_succ,
    show k + 1 - 1 - ((j : ℕ) + 1) = k - 1 - (j : ℕ) by omega]

/-- Column `Fin.last k` of `Matrix.reachabilityMatrix A M (k + 1)` is the block $M$. -/
theorem reachabilityMatrix_apply_last (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (i : n) (c : m) :
    reachabilityMatrix A M (k + 1) i (Fin.last k, c) = M i c := by
  simp

/-- Column `j.castSucc` of `Matrix.reachabilityMatrix A M (k + 1)` equals the `j`-th column of
`A * reachabilityMatrix A M k`. -/
theorem reachabilityMatrix_apply_castSucc (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (i : n) (j : Fin k) (c : m) :
    reachabilityMatrix A M (k + 1) i (j.castSucc, c) =
      (A * reachabilityMatrix A M k) i (j, c) := by
  have hlt : (j : ℕ) < k := j.isLt
  have hexp : k + 1 - 1 - (j : ℕ) = (k - 1 - (j : ℕ)) + 1 := by omega
  rw [reachabilityMatrix_apply, Fin.val_castSucc, hexp, pow_succ', Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- With zero matrix $M = 0$, `Matrix.reachabilityMatrix A 0 k` is zero. -/
@[simp]
lemma reachabilityMatrix_zero_right (A : Matrix n n R) (k : ℕ) :
    reachabilityMatrix A (0 : Matrix n m R) k = 0 := by
  ext i p
  simp

/-- Additivity of `Matrix.reachabilityMatrix` in the right matrix factor. -/
theorem reachabilityMatrix_add_right (A : Matrix n n R) (M₁ M₂ : Matrix n m R) (k : ℕ) :
    reachabilityMatrix A (M₁ + M₂) k =
      reachabilityMatrix A M₁ k + reachabilityMatrix A M₂ k := by
  ext i p
  simp [Matrix.mul_add]

/-- Ring-homomorphism compatibility of `Matrix.reachabilityMatrix`. -/
theorem reachabilityMatrix_map {S : Type*} [Semiring S] (f : R →+* S)
    (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    reachabilityMatrix (A.map f) (M.map f) k = (reachabilityMatrix A M k).map f := by
  ext i p
  have hpow : (A.map f) ^ (k - 1 - (p.1 : ℕ)) = (A ^ (k - 1 - (p.1 : ℕ))).map f := by
    simpa only [f.mapMatrix_apply] using
      (map_pow f.mapMatrix A (k - 1 - (p.1 : ℕ))).symm
  simp only [reachabilityMatrix_apply, map_apply, hpow, Matrix.mul_apply, map_sum, map_mul]

/-- Expansion of `reachabilityMatrix A M k *ᵥ v` as a sum over `Fin k` of block matrix-vector
products. -/
theorem reachabilityMatrix_mulVec [Fintype m] (A : Matrix n n R) (M : Matrix n m R) (k : ℕ)
    (v : Fin k × m → R) :
    reachabilityMatrix A M k *ᵥ v =
      ∑ j : Fin k, (A ^ (k - 1 - (j : ℕ)) * M) *ᵥ (fun c ↦ v (j, c)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

end ReachabilityMatrix

section ReachabilityMatrixComm
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Scalar homogeneity of `Matrix.reachabilityMatrix` in the right matrix factor. -/
theorem reachabilityMatrix_smul_right (A : Matrix n n R) (c : R) (M : Matrix n m R) (k : ℕ) :
    reachabilityMatrix A (c • M) k = c • reachabilityMatrix A M k := by
  ext i p
  simp [Matrix.mul_smul]

/-- Exact factorization of the $k$-step controllability Gramian through the reverse-ordered
reachability matrix: $\mathcal{R}_k(A, B) \mathcal{R}_k(A, B)^\top = W_c(A, B, k)$. -/
theorem reachabilityMatrix_mul_transpose_eq_controllabilityGramian [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    reachabilityMatrix A B k * (reachabilityMatrix A B k)ᵀ = controllabilityGramian A B k := by
  ext i j
  rw [controllabilityGramian_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, reachabilityMatrix_apply]
  have hblock (t : Fin k) :
      (∑ c : m, (A ^ (k - 1 - (t : ℕ)) * B) i c * (A ^ (k - 1 - (t : ℕ)) * B) j c) =
        ((A ^ (k - 1 - (t : ℕ)) * B) * (A ^ (k - 1 - (t : ℕ)) * B)ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hblock, Fin.sum_univ_eq_sum_range (fun t ↦
    ((A ^ (k - 1 - t) * B) * (A ^ (k - 1 - t) * B)ᵀ) i j),
    Finset.sum_range_reflect (fun t ↦ ((A ^ t * B) * (A ^ t * B)ᵀ) i j) k,
    Matrix.sum_apply]

end ReachabilityMatrixComm

/-! ### Affine / noisy discrete-time trajectories and stacked block vectors -/

section AffineTrajectory
variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Affine / noisy discrete-time linear state trajectory starting at $x_0 \in R^n$ under
transition matrix $A \in M_n(R)$, input matrix $B \in M_{n \times m}(R)$, control sequence
$u : \mathbb{N} \to R^m$, and additive disturbance $w : \mathbb{N} \to R^n$, defined recursively
by $x(0) = x_0$ and $x(t + 1) = A x(t) + B u(t) + w(t)$. -/
def affineControlTrajectory (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) : ℕ → n → R
  | 0 => x₀
  | t + 1 => A *ᵥ affineControlTrajectory A B x₀ u w t + B *ᵥ u t + w t

/-- Structural recursion characterization of `Matrix.affineControlTrajectory`. -/
theorem affineControlTrajectory_def (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) :
    affineControlTrajectory A B x₀ u w =
      Nat.rec x₀ (fun t xt ↦ A *ᵥ xt + B *ᵥ u t + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [affineControlTrajectory, ih]

/-- At time step $0$, `Matrix.affineControlTrajectory A B x₀ u w 0` equals $x_0$. -/
@[simp, grind =]
lemma affineControlTrajectory_zero (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) :
    affineControlTrajectory A B x₀ u w 0 = x₀ := rfl

/-- One-step recursion for `Matrix.affineControlTrajectory`:
$x(t + 1) = A x(t) + B u(t) + w(t)$. -/
@[simp, grind =]
lemma affineControlTrajectory_succ (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) (t : ℕ) :
    affineControlTrajectory A B x₀ u w (t + 1) =
      A *ᵥ affineControlTrajectory A B x₀ u w t + B *ᵥ u t + w t := rfl

/-- With zero disturbance $w = 0$, `Matrix.affineControlTrajectory` reduces to
`Matrix.controlTrajectory`. -/
@[simp]
theorem affineControlTrajectory_zero_noise (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) :
    affineControlTrajectory A B x₀ u 0 = controlTrajectory A B x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- From zero initial state, zero control, and zero noise, `Matrix.affineControlTrajectory` remains
zero. -/
theorem affineControlTrajectory_zero_init_zero_control_zero_noise (A : Matrix n n R)
    (B : Matrix n m R) (t : ℕ) :
    affineControlTrajectory A B 0 0 0 t = 0 := by
  simp [controlTrajectory_zero_init_zero_control]

/-- Joint additivity of `Matrix.affineControlTrajectory` in initial state, control, and noise. -/
theorem affineControlTrajectory_add (A : Matrix n n R) (B : Matrix n m R) (x₀ y₀ : n → R)
    (u₁ u₂ : ℕ → m → R) (w₁ w₂ : ℕ → n → R) (t : ℕ) :
    affineControlTrajectory A B (x₀ + y₀) (u₁ + u₂) (w₁ + w₂) t =
      affineControlTrajectory A B x₀ u₁ w₁ t + affineControlTrajectory A B y₀ u₂ w₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [affineControlTrajectory_succ, ih, Pi.add_apply, mulVec_add]
    abel

/-- Joint scalar homogeneity of `Matrix.affineControlTrajectory` in initial state, control, and
noise. -/
theorem affineControlTrajectory_smul (A : Matrix n n R) (B : Matrix n m R) (c : R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) (t : ℕ) :
    affineControlTrajectory A B (c • x₀) (c • u) (c • w) t =
      c • affineControlTrajectory A B x₀ u w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [affineControlTrajectory_succ, ih, Pi.smul_apply, mulVec_smul, smul_add]

/-- Joint negation of `Matrix.affineControlTrajectory`. -/
theorem affineControlTrajectory_neg (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) (t : ℕ) :
    affineControlTrajectory A B (-x₀) (-u) (-w) t =
      -affineControlTrajectory A B x₀ u w t := by
  simpa using affineControlTrajectory_smul A B (-1 : R) x₀ u w t

/-- Joint subtraction of `Matrix.affineControlTrajectory`. -/
theorem affineControlTrajectory_sub (A : Matrix n n R) (B : Matrix n m R) (x₀ y₀ : n → R)
    (u₁ u₂ : ℕ → m → R) (w₁ w₂ : ℕ → n → R) (t : ℕ) :
    affineControlTrajectory A B (x₀ - y₀) (u₁ - u₂) (w₁ - w₂) t =
      affineControlTrajectory A B x₀ u₁ w₁ t - affineControlTrajectory A B y₀ u₂ w₂ t := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, affineControlTrajectory_add,
    affineControlTrajectory_neg, ← sub_eq_add_neg]

/-- Causality of `Matrix.affineControlTrajectory`: the state at step $N$ depends only on controls
and disturbances at steps $t < N$. -/
theorem affineControlTrajectory_congr {A : Matrix n n R} {B : Matrix n m R} {x₀ : n → R}
    {u₁ u₂ : ℕ → m → R} {w₁ w₂ : ℕ → n → R} {N : ℕ}
    (hu : ∀ t < N, u₁ t = u₂ t) (hw : ∀ t < N, w₁ t = w₂ t) :
    affineControlTrajectory A B x₀ u₁ w₁ N = affineControlTrajectory A B x₀ u₂ w₂ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [affineControlTrajectory_succ, affineControlTrajectory_succ,
      ih (fun t ht ↦ hu t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)),
      hu N (Nat.lt_succ_self N), hw N (Nat.lt_succ_self N)]

/-- Time-shift semigroup property of `Matrix.affineControlTrajectory`. -/
theorem affineControlTrajectory_add_time (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (w : ℕ → n → R) (t k : ℕ) :
    affineControlTrajectory A B x₀ u w (t + k) =
      affineControlTrajectory A B (affineControlTrajectory A B x₀ u w t)
        (fun j ↦ u (t + j)) (fun j ↦ w (t + j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, affineControlTrajectory_succ, affineControlTrajectory_succ, ih]

/-- Superposition decomposition of `Matrix.affineControlTrajectory` into the nominal control
trajectory plus the zero-initial-state disturbance response. -/
theorem affineControlTrajectory_eq_controlTrajectory_add [DecidableEq n] (A : Matrix n n R)
    (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (w : ℕ → n → R) (N : ℕ) :
    affineControlTrajectory A B x₀ u w N =
      controlTrajectory A B x₀ u N + controlTrajectory A (1 : Matrix n n R) 0 w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [affineControlTrajectory_succ, controlTrajectory_succ, controlTrajectory_succ, ih,
      mulVec_add, one_mulVec]
    abel

/-- Discrete-time affine variation-of-constants formula:
$x(N; A, B, x_0, u, w) = A^N x_0 + \sum_{k=0}^{N-1} A^{N - 1 - k} B u(k)
+ \sum_{k=0}^{N-1} A^{N - 1 - k} w(k)$. -/
theorem affineControlTrajectory_eq_pow_add_sum [DecidableEq n] (A : Matrix n n R)
    (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (w : ℕ → n → R) (N : ℕ) :
    affineControlTrajectory A B x₀ u w N =
      (A ^ N) *ᵥ x₀ + ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k +
        ∑ k ∈ Finset.range N, (A ^ (N - 1 - k)) *ᵥ w k := by
  rw [affineControlTrajectory_eq_controlTrajectory_add, controlTrajectory_eq_pow_add_sum,
    controlTrajectory_eq_pow_add_sum]
  simp only [mulVec_zero, zero_add, Matrix.mul_one]

end AffineTrajectory

section BlockVec
variable {R m : Type*}

/-- Stacked block vector assembling the contiguous window $f(t), f(t + 1), \dots, f(t + k - 1)$
of a vector-valued sequence $f : \mathbb{N} \to (m \to R)$ into `Fin k × m → R`. -/
def windowBlockVec (f : ℕ → m → R) (t k : ℕ) : Fin k × m → R :=
  fun p ↦ f (t + p.1) p.2

/-- Definitional function characterization of `Matrix.windowBlockVec`. -/
theorem windowBlockVec_def (f : ℕ → m → R) (t k : ℕ) :
    windowBlockVec f t k = fun p ↦ f (t + p.1) p.2 := rfl

/-- Pointwise evaluation of `Matrix.windowBlockVec`. -/
@[simp, grind =]
lemma windowBlockVec_apply (f : ℕ → m → R) (t k : ℕ) (p : Fin k × m) :
    windowBlockVec f t k p = f (t + p.1) p.2 := rfl

/-- Stacking the identically zero sequence yields `0`. -/
@[simp]
lemma windowBlockVec_zero_left [Zero R] (t k : ℕ) :
    windowBlockVec (0 : ℕ → m → R) t k = 0 := rfl

/-- Pointwise additivity of `Matrix.windowBlockVec`. -/
theorem windowBlockVec_add [Add R] (f g : ℕ → m → R) (t k : ℕ) :
    windowBlockVec (f + g) t k = windowBlockVec f t k + windowBlockVec g t k := rfl

/-- Pointwise negation of `Matrix.windowBlockVec`. -/
theorem windowBlockVec_neg [Neg R] (f : ℕ → m → R) (t k : ℕ) :
    windowBlockVec (-f) t k = -windowBlockVec f t k := rfl

/-- Pointwise subtraction of `Matrix.windowBlockVec`. -/
theorem windowBlockVec_sub [Sub R] (f g : ℕ → m → R) (t k : ℕ) :
    windowBlockVec (f - g) t k = windowBlockVec f t k - windowBlockVec g t k := rfl

/-- Scalar homogeneity of `Matrix.windowBlockVec`. -/
theorem windowBlockVec_smul {α : Type*} [SMul α R] (c : α) (f : ℕ → m → R) (t k : ℕ) :
    windowBlockVec (c • f) t k = c • windowBlockVec f t k := rfl

/-- Congruence of `Matrix.windowBlockVec` on `[t, t + k)`. -/
theorem windowBlockVec_congr {f g : ℕ → m → R} {t k : ℕ} (h : ∀ j < k, f (t + j) = g (t + j)) :
    windowBlockVec f t k = windowBlockVec g t k := by
  ext p
  simp [h p.1.val p.1.isLt]

end BlockVec

section BlockMatrixTrajectory
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Exact block-matrix evaluation of `Matrix.reachabilityMatrix` on a stacked block vector
`Matrix.windowBlockVec f t k`:
$\mathcal{R}_k(A, M) \cdot \mathrm{windowBlockVec}(f, t, k)
= \sum_{j=0}^{k-1} A^{k - 1 - j} M f(t + j)$. -/
theorem reachabilityMatrix_mulVec_windowBlockVec [Fintype m] (A : Matrix n n R) (M : Matrix n m R)
    (f : ℕ → m → R) (t k : ℕ) :
    reachabilityMatrix A M k *ᵥ windowBlockVec f t k =
      ∑ j ∈ Finset.range k, (A ^ (k - 1 - j) * M) *ᵥ f (t + j) := by
  rw [reachabilityMatrix_mulVec]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ (A ^ (k - 1 - j) * M) *ᵥ f (t + j)) k

/-- Exact $k$-step block-matrix evolution formula for `Matrix.affineControlTrajectory` starting at
time $t$:
$x(t + k) = A^k x(t) + \mathcal{R}_k(A, B)\,\mathrm{windowBlockVec}(u, t, k)
+ \mathcal{R}_k(A, I)\,\mathrm{windowBlockVec}(w, t, k)$. -/
theorem affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (w : ℕ → n → R)
    (t k : ℕ) :
    affineControlTrajectory A B x₀ u w (t + k) =
      (A ^ k) *ᵥ affineControlTrajectory A B x₀ u w t +
        reachabilityMatrix A B k *ᵥ windowBlockVec u t k +
        reachabilityMatrix A (1 : Matrix n n R) k *ᵥ windowBlockVec w t k := by
  rw [affineControlTrajectory_add_time, affineControlTrajectory_eq_pow_add_sum,
    reachabilityMatrix_mulVec_windowBlockVec, reachabilityMatrix_mulVec_windowBlockVec]
  simp only [Matrix.mul_one]

/-- Exact $k$-step block-matrix formula for `Matrix.affineControlTrajectory` from time $0$. -/
theorem affineControlTrajectory_eq_pow_add_reachabilityMatrix_mulVec [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (w : ℕ → n → R)
    (k : ℕ) :
    affineControlTrajectory A B x₀ u w k =
      (A ^ k) *ᵥ x₀ + reachabilityMatrix A B k *ᵥ windowBlockVec u 0 k +
        reachabilityMatrix A (1 : Matrix n n R) k *ᵥ windowBlockVec w 0 k := by
  simpa using affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix A B x₀ u w 0 k

/-- Exact $k$-step block-matrix formula for `Matrix.controlTrajectory`:
$x(k; A, B, x_0, u) = A^k x_0 + \mathcal{R}_k(A, B)\,\mathrm{windowBlockVec}(u, 0, k)$. -/
theorem controlTrajectory_eq_pow_add_reachabilityMatrix_mulVec [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B x₀ u k =
      (A ^ k) *ᵥ x₀ + reachabilityMatrix A B k *ᵥ windowBlockVec u 0 k := by
  have h := affineControlTrajectory_eq_pow_add_reachabilityMatrix_mulVec A B x₀ u 0 k
  simpa using h

/-- Exact $k$-step block-matrix time-shift formula for `Matrix.controlTrajectory` starting at
time $t$. -/
theorem controlTrajectory_add_time_eq_pow_add_reachabilityMatrix [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (t k : ℕ) :
    controlTrajectory A B x₀ u (t + k) =
      (A ^ k) *ᵥ controlTrajectory A B x₀ u t +
        reachabilityMatrix A B k *ᵥ windowBlockVec u t k := by
  have h := affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix A B x₀ u 0 t k
  simpa using h

end BlockMatrixTrajectory

/-! ### Subspace, rank, and similarity bridges -/

section SubspaceRankConjugation
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Over any commutative ring `R`, the column space of `Matrix.reachabilityMatrix A B k` equals
the $k$-step reachable submodule `Matrix.reachableSubmoduleUpTo A B k`. -/
theorem range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    LinearMap.range (reachabilityMatrix A B k).mulVecLin = reachableSubmoduleUpTo A B k := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨u, rfl⟩
    rw [mulVecLin_apply, reachabilityMatrix_mulVec]
    exact Submodule.sum_mem _ fun t _ ↦
      pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) _
  · rw [reachableSubmoduleUpTo_def]
    refine iSup₂_le fun j hj ↦ ?_
    rintro y ⟨v, rfl⟩
    have hjk : j < k := Finset.mem_range.mp hj
    let t₀ : Fin k := ⟨k - 1 - j, by omega⟩
    refine ⟨fun p ↦ if p.1 = t₀ then v p.2 else 0, ?_⟩
    rw [mulVecLin_apply, reachabilityMatrix_mulVec, Finset.sum_eq_single t₀]
    · have hexp : k - 1 - (t₀ : ℕ) = j := by simp [t₀]; omega
      simp only [hexp, ↓reduceIte, mulVecLin_apply]
    · intro t _ hne
      simp [hne, show (fun _ : m ↦ (0 : R)) = 0 from rfl]
    · intro hmem
      exact (hmem (Finset.mem_univ t₀)).elim

/-- Membership in `Matrix.reachableSubmoduleUpTo A B k` characterized by column-space membership
of `Matrix.reachabilityMatrix A B k`. -/
theorem mem_reachableSubmoduleUpTo_iff_exists_reachabilityMatrix_mulVec [Fintype m]
    {A : Matrix n n R} {B : Matrix n m R} {k : ℕ} {x : n → R} :
    x ∈ reachableSubmoduleUpTo A B k ↔
      ∃ u : Fin k × m → R, reachabilityMatrix A B k *ᵥ u = x := by
  rw [← range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo, LinearMap.mem_range]
  rfl

/-- Monotonicity of the column space of `Matrix.reachabilityMatrix A B k` with respect to the
horizon $k$. -/
theorem range_reachabilityMatrix_mulVecLin_mono [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) :
    Monotone (fun k ↦ LinearMap.range (reachabilityMatrix A B k).mulVecLin) := by
  intro k₁ k₂ hk
  simp only [range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo]
  exact reachableSubmoduleUpTo_mono A B hk

/-- At horizon `Fintype.card n`, the column space of `Matrix.reachabilityMatrix` equals the
full Kalman reachable submodule `Matrix.reachableSubmodule A B`. -/
theorem range_reachabilityMatrix_mulVecLin_card [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) :
    LinearMap.range (reachabilityMatrix A B (Fintype.card n)).mulVecLin =
      reachableSubmodule A B := by
  rw [range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo, reachableSubmoduleUpTo_card]

/-- For every horizon $k \ge |n|$, the column space of `Matrix.reachabilityMatrix A B k` equals
`Matrix.controllabilitySubspace A B`. -/
theorem range_reachabilityMatrix_mulVecLin_eq_controllabilitySubspace_of_card_le [Fintype m]
    {A : Matrix n n R} {B : Matrix n m R} {k : ℕ} (hk : Fintype.card n ≤ k) :
    LinearMap.range (reachabilityMatrix A B k).mulVecLin = controllabilitySubspace A B := by
  rw [range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo,
    reachableSubmoduleUpTo_eq_of_card_le hk, controllabilitySubspace_eq_reachableSubmodule]

/-- Over any commutative ring `R`, the matrix rank of `Matrix.reachabilityMatrix A B k` stabilizes
to `Matrix.controllabilityRank A B` for every horizon $k \ge |n|$. -/
theorem rank_reachabilityMatrix_eq_controllabilityRank_of_card_le [Fintype m]
    {A : Matrix n n R} {B : Matrix n m R} {k : ℕ} (hk : Fintype.card n ≤ k) :
    (reachabilityMatrix A B k).rank = controllabilityRank A B := by
  rw [← Matrix.finrank_range_mulVecLin,
    range_reachabilityMatrix_mulVecLin_eq_controllabilitySubspace_of_card_le hk,
    controllabilityRank_def]

/-- Over any commutative ring `R`, the matrix rank of
`Matrix.reachabilityMatrix A B (Fintype.card n)` equals `Matrix.controllabilityRank A B`. -/
theorem rank_reachabilityMatrix_card_eq_controllabilityRank [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) :
    (reachabilityMatrix A B (Fintype.card n)).rank = controllabilityRank A B :=
  rank_reachabilityMatrix_eq_controllabilityRank_of_card_le le_rfl

/-- Over any commutative ring `R`, the matrix rank of `Matrix.reachabilityMatrix A B k` never
exceeds `Matrix.controllabilityRank A B`. -/
theorem rank_reachabilityMatrix_le_controllabilityRank [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    (reachabilityMatrix A B k).rank ≤ controllabilityRank A B := by
  have hle : LinearMap.range (reachabilityMatrix A B k).mulVecLin ≤
      LinearMap.range (controllabilityMatrix A B).mulVecLin := by
    rw [range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo, ← controllabilitySubspace_def,
      controllabilitySubspace_eq_reachableSubmodule]
    exact reachableSubmoduleUpTo_le_reachableSubmodule A B k
  rw [← Matrix.finrank_range_mulVecLin, controllabilityRank_def, controllabilitySubspace_def]
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim
      (LinearMap.range (reachabilityMatrix A B k).mulVecLin)
      (LinearMap.range (controllabilityMatrix A B).mulVecLin)]
  · have : Module.Finite R (LinearMap.range (controllabilityMatrix A B).mulVecLin) :=
      Module.Finite.range _
    exact Submodule.finrank_mono hle

/-- Over a field `K`, `(A, B)` is controllable if and only if
`Matrix.reachabilityMatrix A B (Fintype.card n)` has full row rank `Fintype.card n`. -/
theorem isControllable_iff_rank_reachabilityMatrix_card {K : Type*} [Field K] [Fintype m]
    (A : Matrix n n K) (B : Matrix n m K) :
    IsControllable A B ↔ (reachabilityMatrix A B (Fintype.card n)).rank = Fintype.card n := by
  rw [rank_reachabilityMatrix_card_eq_controllabilityRank,
    controllabilityRank_eq_card_iff_isControllable]

/-- Over a field `K`, if `Matrix.reachabilityMatrix A B k` has full row rank `Fintype.card n` at
some horizon `k`, then `(A, B)` is controllable. -/
theorem isControllable_of_rank_reachabilityMatrix_eq_card {K : Type*} [Field K] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {k : ℕ}
    (hrank : (reachabilityMatrix A B k).rank = Fintype.card n) :
    IsControllable A B := by
  rw [← controllabilityRank_eq_card_iff_isControllable]
  exact le_antisymm (controllabilityRank_le A B)
    (hrank ▸ rank_reachabilityMatrix_le_controllabilityRank A B k)

/-- Over $\mathbb{R}$, the $k$-step controllability Gramian is positive definite if and only if
`Matrix.reachabilityMatrix A B k` has full row rank `Fintype.card n`. -/
theorem posDef_controllabilityGramian_iff_rank_reachabilityMatrix [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    (controllabilityGramian A B k).PosDef ↔
      (reachabilityMatrix A B k).rank = Fintype.card n := by
  rw [posDef_controllabilityGramian_iff,
    ← range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo,
    ← Matrix.finrank_range_mulVecLin, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- Similarity / conjugation identity for `Matrix.reachabilityMatrix`: when `P` is invertible
(`IsUnit P`), $\mathcal{R}_k(P A P^{-1}, P M) = P\,\mathcal{R}_k(A, M)$. -/
theorem reachabilityMatrix_conj {P : Matrix n n R} (hP : IsUnit P)
    (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    reachabilityMatrix (P * A * P⁻¹) (P * M) k = P * reachabilityMatrix A M k := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  have hpow : ∀ r : ℕ, (P * A * P⁻¹) ^ r = P * A ^ r * P⁻¹ := fun r ↦ by
    induction r with
    | zero => simp [hPPinv]
    | succ r ih =>
      calc
        (P * A * P⁻¹) ^ (r + 1) = (P * A * P⁻¹) ^ r * (P * A * P⁻¹) := pow_succ _ r
        _ = P * A ^ r * P⁻¹ * (P * A * P⁻¹) := by rw [ih]
        _ = P * A ^ r * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (A ^ r * A) * P⁻¹ := by simp [hPinvP, Matrix.mul_assoc]
        _ = P * A ^ (r + 1) * P⁻¹ := by rw [pow_succ]
  ext i p
  have hmul : (P * A * P⁻¹) ^ (k - 1 - (p.1 : ℕ)) * (P * M) =
      P * (A ^ (k - 1 - (p.1 : ℕ)) * M) := by
    rw [hpow]
    calc
      P * A ^ (k - 1 - (p.1 : ℕ)) * P⁻¹ * (P * M) =
          P * A ^ (k - 1 - (p.1 : ℕ)) * (P⁻¹ * P) * M := by simp only [Matrix.mul_assoc]
      _ = P * (A ^ (k - 1 - (p.1 : ℕ)) * M) := by simp [hPinvP, Matrix.mul_assoc]
  rw [reachabilityMatrix_apply, hmul, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- Inverse-first similarity / conjugation identity for `Matrix.reachabilityMatrix`: when
`IsUnit P`, $\mathcal{R}_k(P^{-1} A P, P^{-1} M) = P^{-1}\,\mathcal{R}_k(A, M)$. -/
theorem reachabilityMatrix_conj_inv {P : Matrix n n R} (hP : IsUnit P)
    (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    reachabilityMatrix (P⁻¹ * A * P) (P⁻¹ * M) k = P⁻¹ * reachabilityMatrix A M k := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPinv : IsUnit P⁻¹ := (isUnit_iff_isUnit_det P⁻¹).mpr (isUnit_nonsing_inv_det P hdet)
  simpa only [nonsing_inv_nonsing_inv P hdet] using reachabilityMatrix_conj hPinv A M k

/-- Similarity invariance of the rank of `Matrix.reachabilityMatrix` over any commutative ring `R`
when `IsUnit P`. -/
theorem rank_reachabilityMatrix_conj [Finite m] {P : Matrix n n R} (hP : IsUnit P)
    (A : Matrix n n R) (M : Matrix n m R) (k : ℕ) :
    (reachabilityMatrix (P * A * P⁻¹) (P * M) k).rank = (reachabilityMatrix A M k).rank := by
  rw [reachabilityMatrix_conj hP,
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det P).mp hP)]

/-- Conjugation equivariance of the finite-horizon reachable submodule when `IsUnit P`. -/
theorem reachableSubmoduleUpTo_conj [Fintype m] {P : Matrix n n R} (hP : IsUnit P)
    (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    reachableSubmoduleUpTo (P * A * P⁻¹) (P * B) k =
      Submodule.map P.mulVecLin (reachableSubmoduleUpTo A B k) := by
  rw [← range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo,
    ← range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo,
    reachabilityMatrix_conj hP, mulVecLin_mul, LinearMap.range_comp]

/-- Conjugation invariance of `Matrix.IsControllable` over any commutative ring `R` when
`IsUnit P`. -/
theorem isControllable_conj_iff [Fintype m] {P : Matrix n n R} (hP : IsUnit P)
    {A : Matrix n n R} {B : Matrix n m R} :
    IsControllable (P * A * P⁻¹) (P * B) ↔ IsControllable A B := by
  rw [isControllable_iff_reachableSubmoduleUpTo_card,
    isControllable_iff_reachableSubmoduleUpTo_card, reachableSubmoduleUpTo_conj hP]
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hbij : Function.Bijective P.mulVecLin := by
    refine ⟨mulVec_injective_of_det_mem_nonZeroDivisors hdet.mem_nonZeroDivisors, fun y ↦ ?_⟩
    exact ⟨P⁻¹ *ᵥ y, by simp [mulVec_mulVec, mul_nonsing_inv P hdet]⟩
  constructor
  · intro htop
    rw [Submodule.eq_top_iff']
    intro x
    have hx :
        P.mulVecLin x ∈
          Submodule.map P.mulVecLin (reachableSubmoduleUpTo A B (Fintype.card n)) := by
      rw [htop]
      trivial
    rcases hx with ⟨y, hy, hyx⟩
    exact hbij.1 hyx ▸ hy
  · intro htop
    rw [htop, Submodule.map_top, LinearMap.range_eq_top]
    exact hbij.2

end SubspaceRankConjugation

/-! ### Stacked Euclidean $L^2$ norm identities and bounds -/

section EuclideanNorms
variable {E m : Type*} [SeminormedAddCommGroup E] [Fintype m]

/-- Squared Euclidean $L^2$ norm of a stacked block vector equals the sum of squared Euclidean
$L^2$ norms of its $k$ time slices. -/
theorem norm_toLp_windowBlockVec_sq (f : ℕ → m → E) (t k : ℕ) :
    ‖WithLp.toLp 2 (windowBlockVec f t k)‖ ^ 2 =
      ∑ j : Fin k, ‖WithLp.toLp 2 (f (t + j))‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Fintype.sum_prod_type]
  rfl

/-- Range-sum form of `Matrix.norm_toLp_windowBlockVec_sq`. -/
theorem norm_toLp_windowBlockVec_sq_eq_sum_range (f : ℕ → m → E) (t k : ℕ) :
    ‖WithLp.toLp 2 (windowBlockVec f t k)‖ ^ 2 =
      ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 (f (t + j))‖ ^ 2 := by
  rw [norm_toLp_windowBlockVec_sq,
    Fin.sum_univ_eq_sum_range (fun j ↦ ‖WithLp.toLp 2 (f (t + j))‖ ^ 2) k]

/-- At horizon $0$, the Euclidean $L^2$ norm of `Matrix.windowBlockVec f t 0` is `0`. -/
@[simp]
lemma norm_toLp_windowBlockVec_zero (f : ℕ → m → E) (t : ℕ) :
    ‖WithLp.toLp 2 (windowBlockVec f t 0)‖ = 0 := by
  have hsq : ‖WithLp.toLp 2 (windowBlockVec f t 0)‖ ^ 2 = 0 := by
    simp [norm_toLp_windowBlockVec_sq]
  exact sq_eq_zero_iff.mp hsq

/-- Quartic Cauchy–Schwarz bound for a stacked block vector:
$\|\mathrm{windowBlockVec}(f, t, k)\|_2^4 \le k \sum_{j=0}^{k-1} \|f(t + j)\|_2^4$. -/
theorem norm_toLp_windowBlockVec_pow_four_le (f : ℕ → m → E) (t k : ℕ) :
    ‖WithLp.toLp 2 (windowBlockVec f t k)‖ ^ 4 ≤
      (k : ℝ) * ∑ j : Fin k, ‖WithLp.toLp 2 (f (t + j))‖ ^ 4 := by
  have hpow : ‖WithLp.toLp 2 (windowBlockVec f t k)‖ ^ 4 =
      (‖WithLp.toLp 2 (windowBlockVec f t k)‖ ^ 2) ^ 2 := by ring
  rw [hpow, norm_toLp_windowBlockVec_sq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun j ↦ ‖WithLp.toLp 2 (f (t + j))‖ ^ 2)
  simpa only [Finset.card_univ, Fintype.card_fin, show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 from
    fun _ ↦ by ring] using hcs

/-- Every time slice of `Matrix.windowBlockVec f t k` has Euclidean $L^2$ norm at most the Euclidean
$L^2$ norm of the stacked block vector. -/
theorem norm_component_le_norm_toLp_windowBlockVec (f : ℕ → m → E) (t k : ℕ) :
    ∀ j : Fin k, ‖WithLp.toLp 2 (f (t + j))‖ ≤ ‖WithLp.toLp 2 (windowBlockVec f t k)‖ := by
  intro j
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_windowBlockVec_sq]
  exact Finset.single_le_sum (f := fun i : Fin k ↦ ‖WithLp.toLp 2 (f (t + i))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- If each of the $k$ time slices $f(t), \dots, f(t + k - 1)$ has $L^2$ norm at most $C \ge 0$,
then the stacked block vector has $L^2$ norm at most $\sqrt{k}\,C$. -/
theorem norm_toLp_windowBlockVec_le_sqrt_mul {f : ℕ → m → E} {t k : ℕ} {C : ℝ}
    (hf : ∀ j < k, ‖WithLp.toLp 2 (f (t + j))‖ ≤ C) (hC : 0 ≤ C) :
    ‖WithLp.toLp 2 (windowBlockVec f t k)‖ ≤ Real.sqrt k * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp ?_
  rw [norm_toLp_windowBlockVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    ∑ j : Fin k, ‖WithLp.toLp 2 (f (t + j))‖ ^ 2 ≤ ∑ _j : Fin k, C ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hf j.val j.isLt)
    _ = (k : ℝ) * C ^ 2 := by simp

end EuclideanNorms

section EuclideanMatrixNorms
variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

open scoped Matrix.Norms.L2Operator in
/-- Euclidean $L^2$ operator-norm bound for `Matrix.reachabilityMatrix` acting on a vector. -/
theorem norm_toLp_reachabilityMatrix_mulVec_le (A : Matrix n n 𝕜) (M : Matrix n m 𝕜)
    (k : ℕ) (v : Fin k × m → 𝕜) :
    ‖WithLp.toLp 2 (reachabilityMatrix A M k *ᵥ v)‖ ≤
      ‖reachabilityMatrix A M k‖ * ‖WithLp.toLp 2 v‖ :=
  (reachabilityMatrix A M k).l2_opNorm_mulVec (WithLp.toLp 2 v)

open scoped Matrix.Norms.L2Operator in
/-- Euclidean $L^2$ operator-norm bound for `Matrix.reachabilityMatrix` acting on
`Matrix.windowBlockVec`. -/
theorem norm_toLp_reachabilityMatrix_mulVec_windowBlockVec_le (A : Matrix n n 𝕜) (M : Matrix n m 𝕜)
    (f : ℕ → m → 𝕜) (t k : ℕ) :
    ‖WithLp.toLp 2 (reachabilityMatrix A M k *ᵥ windowBlockVec f t k)‖ ≤
      ‖reachabilityMatrix A M k‖ * ‖WithLp.toLp 2 (windowBlockVec f t k)‖ :=
  norm_toLp_reachabilityMatrix_mulVec_le A M k (windowBlockVec f t k)

open scoped Matrix.Norms.L2Operator in
/-- Uniform slice-norm bound for `reachabilityMatrix A M k *ᵥ windowBlockVec f t k` over
`[RCLike 𝕜]`. -/
theorem norm_toLp_reachabilityMatrix_mulVec_windowBlockVec_le_sqrt_mul {A : Matrix n n 𝕜}
    {M : Matrix n m 𝕜} {f : ℕ → m → 𝕜} {t k : ℕ} {C : ℝ}
    (hf : ∀ j < k, ‖WithLp.toLp 2 (f (t + j))‖ ≤ C) (hC : 0 ≤ C) :
    ‖WithLp.toLp 2 (reachabilityMatrix A M k *ᵥ windowBlockVec f t k)‖ ≤
      ‖reachabilityMatrix A M k‖ * (Real.sqrt k * C) :=
  (norm_toLp_reachabilityMatrix_mulVec_windowBlockVec_le A M f t k).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_windowBlockVec_le_sqrt_mul hf hC) (norm_nonneg _))

end EuclideanMatrixNorms

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Positive `Fin 2` witness: the 2-step reachability matrix of `(shiftMatrixFinTwo,
singleInputFinTwo)` over $\mathbb{R}$ has full rank `2`. -/
theorem rank_reachabilityMatrix_shiftMatrixFinTwo_two :
    (reachabilityMatrix shiftMatrixFinTwo singleInputFinTwo 2).rank = 2 := by
  calc
    (reachabilityMatrix shiftMatrixFinTwo singleInputFinTwo 2).rank
        = (reachabilityMatrix shiftMatrixFinTwo singleInputFinTwo (Fintype.card (Fin 2))).rank := by
      rw [Fintype.card_fin]
    _ = controllabilityRank shiftMatrixFinTwo singleInputFinTwo :=
      rank_reachabilityMatrix_card_eq_controllabilityRank _ _
    _ = 2 := by
      rw [(controllabilityRank_eq_card_iff_isControllable shiftMatrixFinTwo
        singleInputFinTwo).mpr isControllable_shiftMatrixFinTwo, Fintype.card_fin]

/-- Negative `Fin 2` witness: for `(1, e₀)` over $\mathbb{R}$, the 2-step reachability matrix has
rank `1 < 2`. -/
theorem rank_reachabilityMatrix_one_replicateCol_single_zero :
    (reachabilityMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (replicateCol (Fin 1) (Pi.single 0 1)) 2).rank = 1 := by
  let b : Fin 2 → ℝ := Pi.single 0 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := replicateCol (Fin 1) b
  have hspan : LinearMap.range (reachabilityMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) B 2).mulVecLin =
      Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)) := by
    rw [range_reachabilityMatrix_mulVecLin_eq_reachableSubmoduleUpTo]
    refine le_antisymm ?_ ?_
    · rw [reachableSubmoduleUpTo_def]
      refine iSup₂_le fun j _ ↦ ?_
      rintro y ⟨v, rfl⟩
      rw [one_pow, Matrix.one_mul]
      have hBv : B *ᵥ v = v 0 • b := by
        ext i
        simp [B, b, Matrix.mulVec, dotProduct, replicateCol_apply, mul_comm]
      rw [mulVecLin_apply, hBv]
      exact Submodule.smul_mem _ (v 0) (Submodule.subset_span (Set.mem_singleton b))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hb : B *ᵥ (fun _ ↦ 1) = b := by
        ext i
        simp [B, b, Matrix.mulVec, dotProduct, replicateCol_apply]
      simpa [hb] using
        pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (B := B) (k := 0) (N := 2) (by decide) (fun _ ↦ 1)
  have hbne : b ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [b] at h0
  rw [← Matrix.finrank_range_mulVecLin, hspan, finrank_span_singleton hbne]

/-- The uncontrollable pair `(1, e₀)` on `Fin 2` over $\mathbb{R}$ fails `Matrix.IsControllable`. -/
theorem not_isControllable_one_replicateCol_single_zero :
    ¬ IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (replicateCol (Fin 1) (Pi.single 0 1)) := by
  intro hctrl
  have h2 := (controllabilityRank_eq_card_iff_isControllable
    (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (B := replicateCol (Fin 1) (Pi.single 0 1))).mpr hctrl
  rw [← rank_reachabilityMatrix_card_eq_controllabilityRank, Fintype.card_fin,
    rank_reachabilityMatrix_one_replicateCol_single_zero] at h2
  omega

/-- Combined `Fin 2` separation witness exhibiting both a 2-step reachable pair of rank `2` and an
uncontrollable pair `(1, e₀)` of rank `1 < 2` over $\mathbb{R}$. -/
theorem exists_reachabilityMatrix_fin_two_witnesses :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      (reachabilityMatrix A B 2).rank = 2 ∧ IsControllable A B) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
        (reachabilityMatrix A B 2).rank = 1 ∧ (reachabilityMatrix A B 2).rank < 2 ∧
          ¬ IsControllable A B) :=
  ⟨⟨shiftMatrixFinTwo, singleInputFinTwo, rank_reachabilityMatrix_shiftMatrixFinTwo_two,
      isControllable_shiftMatrixFinTwo⟩,
    ⟨1, replicateCol (Fin 1) (Pi.single 0 1),
      rank_reachabilityMatrix_one_replicateCol_single_zero,
      by rw [rank_reachabilityMatrix_one_replicateCol_single_zero]; omega,
      not_isControllable_one_replicateCol_single_zero⟩⟩

end Witnesses

end Matrix
