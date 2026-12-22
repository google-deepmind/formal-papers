module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Data.Matrix.DotProduct

/-!
# Controllability and Observability Gramians, Positivity, and Kalman Duality

This module develops finite-horizon controllability and observability Gramians for discrete-time
linear systems $(A, B)$ and $(A, C)$ over commutative rings and over $\mathbb{R}$:

1. **Algebraic Gramians and transpose duality**: the $N$-step controllability Gramian
   `Matrix.controllabilityGramian` and observability Gramian `Matrix.observabilityGramian`,
   expanded transpose-power formulas, symmetry, quadratic-form identities, range containment in
   `Matrix.reachableSubmoduleUpTo`, and exact transpose duality
   `Matrix.observabilityGramian_eq_controllabilityGramian_transpose`.
2. **Real Gramian positivity and kernel–image geometry**: positive semidefiniteness and Loewner
   monotonicity in the horizon $N$, kernel identification
   `Matrix.ker_controllabilityGramian_eq_unobservableSubmoduleUpTo`, orthogonal-complement
   characterization, and the exact image identity
   `Matrix.range_controllabilityGramian_eq_reachableSubmoduleUpTo`.
3. **Kalman duality and Gramian positive definiteness**: full equivalence between controllability,
   transpose observability, and positive definiteness of the $|n|$-step (or some $N$-step)
   controllability and observability Gramians over $\mathbb{R}$.

## Main declarations

- `Matrix.controllabilityGramian`, `Matrix.observabilityGramian`,
  `Matrix.observabilityGramian_eq_controllabilityGramian_transpose`,
  `Matrix.dotProduct_controllabilityGramian_mulVec`,
  `Matrix.dotProduct_observabilityGramian_mulVec`.
- `Matrix.posSemidef_controllabilityGramian`, `Matrix.posSemidef_sub_controllabilityGramian_of_le`,
  `Matrix.posSemidef_observabilityGramian`, `Matrix.posSemidef_sub_observabilityGramian_of_le`.
- `Matrix.ker_controllabilityGramian_eq_unobservableSubmoduleUpTo`,
  `Matrix.range_controllabilityGramian_eq_reachableSubmoduleUpTo`,
  `Matrix.ker_observabilityGramian_eq_unobservableSubmoduleUpTo`,
  `Matrix.range_observabilityGramian_eq_reachableSubmoduleUpTo`.
- `Matrix.isControllable_iff_isObservable_transpose`,
  `Matrix.isObservable_iff_isControllable_transpose`,
  `Matrix.isControllable_iff_posDef_controllabilityGramian_card`,
  `Matrix.isObservable_iff_posDef_observabilityGramian_card`.

## References

* Giorgio Picci, Lucia Falconi, Augusto Ferrante, Mattia Zorzi, *Hidden Factor estimation in
  Dynamic Generalized Factor Analysis Models*, arXiv:2211.12789 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Finite-horizon controllability and observability Gramians -/

section ControllabilityGramian
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

/-- The $N$-step controllability Gramian
$W_c(A, B, N) = \sum_{k=0}^{N-1} (A^k B)(A^k B)^\top \in M_n(R)$. -/
def controllabilityGramian (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) : Matrix n n R :=
  ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᵀ

/-- Defining sum formula for `Matrix.controllabilityGramian`. -/
theorem controllabilityGramian_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    controllabilityGramian A B N = ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᵀ := rfl

/-- Expanded transpose-power representation
$W_c(A, B, N) = \sum_{k=0}^{N-1} A^k B B^\top (A^\top)^k$. -/
theorem controllabilityGramian_eq_sum_mul_transpose_pow (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) :
    controllabilityGramian A B N = ∑ k ∈ Finset.range N, A ^ k * B * Bᵀ * (Aᵀ ^ k) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mul_assoc]

/-- At horizon $0$, the controllability Gramian $W_c(A, B, 0)$ vanishes. -/
@[simp, grind =]
lemma controllabilityGramian_zero (A : Matrix n n R) (B : Matrix n m R) :
    controllabilityGramian A B 0 = 0 := by
  simp [controllabilityGramian]

/-- One-step recursion for `Matrix.controllabilityGramian`. -/
theorem controllabilityGramian_succ (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    controllabilityGramian A B (N + 1) =
      controllabilityGramian A B N + (A ^ N * B) * (A ^ N * B)ᵀ :=
  Finset.sum_range_succ _ N

/-- Transposing the $N$-step controllability Gramian leaves it unchanged. -/
@[simp]
lemma transpose_controllabilityGramian (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    (controllabilityGramian A B N)ᵀ = controllabilityGramian A B N := by
  simp [controllabilityGramian, Matrix.transpose_sum, Matrix.transpose_mul]

/-- The $N$-step controllability Gramian is symmetric. -/
theorem isSymm_controllabilityGramian (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    (controllabilityGramian A B N).IsSymm :=
  transpose_controllabilityGramian A B N

/-- Over any commutative ring, the image of $W_c(A, B, N)$ is contained in $\mathscr{R}_N(A, B)$. -/
theorem range_controllabilityGramian_le_reachableSubmoduleUpTo (A : Matrix n n R)
    (B : Matrix n m R) (N : ℕ) :
    LinearMap.range (controllabilityGramian A B N).mulVecLin ≤ reachableSubmoduleUpTo A B N := by
  rintro y ⟨x, rfl⟩
  change controllabilityGramian A B N *ᵥ x ∈ reachableSubmoduleUpTo A B N
  rw [controllabilityGramian_def, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [← mulVec_mulVec]
  exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Finset.mem_range.mp hk) _

/-- Quadratic form identity for `Matrix.controllabilityGramian` over any commutative ring:
$x \cdot (W_c(A, B, N) x) = \sum_{k=0}^{N-1} (B^\top (A^\top)^k x) \cdot (B^\top (A^\top)^k x)$. -/
theorem dotProduct_controllabilityGramian_mulVec (A : Matrix n n R) (B : Matrix n m R) (N : ℕ)
    (x : n → R) :
    x ⬝ᵥ (controllabilityGramian A B N *ᵥ x) =
      ∑ k ∈ Finset.range N, (Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ x)) := by
  rw [controllabilityGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm,
    Matrix.transpose_mul, Matrix.transpose_pow, ← mulVec_mulVec]

end ControllabilityGramian

section ObservabilityGramian
variable {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype p]

/-- The $N$-step observability Gramian
$W_o(A, C, N) = \sum_{k=0}^{N-1} (C A^k)^\top (C A^k) \in M_n(R)$. -/
def observabilityGramian (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) : Matrix n n R :=
  ∑ k ∈ Finset.range N, (C * A ^ k)ᵀ * (C * A ^ k)

/-- Defining sum formula for `Matrix.observabilityGramian`. -/
theorem observabilityGramian_def (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    observabilityGramian A C N = ∑ k ∈ Finset.range N, (C * A ^ k)ᵀ * (C * A ^ k) := rfl

/-- Expanded transpose-power representation
$W_o(A, C, N) = \sum_{k=0}^{N-1} (A^\top)^k C^\top C A^k$. -/
theorem observabilityGramian_eq_sum_transpose_pow_mul (A : Matrix n n R) (C : Matrix p n R)
    (N : ℕ) :
    observabilityGramian A C N = ∑ k ∈ Finset.range N, (Aᵀ ^ k) * Cᵀ * C * A ^ k :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mul_assoc]

/-- At horizon $0$, the observability Gramian $W_o(A, C, 0)$ vanishes. -/
@[simp, grind =]
lemma observabilityGramian_zero (A : Matrix n n R) (C : Matrix p n R) :
    observabilityGramian A C 0 = 0 := by
  simp [observabilityGramian]

/-- One-step recursion for `Matrix.observabilityGramian`. -/
theorem observabilityGramian_succ (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    observabilityGramian A C (N + 1) =
      observabilityGramian A C N + (C * A ^ N)ᵀ * (C * A ^ N) :=
  Finset.sum_range_succ _ N

/-- Exact transpose duality: $W_o(A, C, N) = W_c(A^\top, C^\top, N)$. -/
theorem observabilityGramian_eq_controllabilityGramian_transpose (A : Matrix n n R)
    (C : Matrix p n R) (N : ℕ) :
    observabilityGramian A C N = controllabilityGramian Aᵀ Cᵀ N :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact transpose duality: $W_c(A, B, N) = W_o(A^\top, B^\top, N)$. -/
theorem controllabilityGramian_eq_observabilityGramian_transpose (A : Matrix n n R)
    (B : Matrix n p R) (N : ℕ) :
    controllabilityGramian A B N = observabilityGramian Aᵀ Bᵀ N := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose]

/-- Simplification form of Gramian transpose duality: $W_c(A^\top, C^\top, N) = W_o(A, C, N)$. -/
@[simp, grind =]
lemma controllabilityGramian_transpose (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    controllabilityGramian Aᵀ Cᵀ N = observabilityGramian A C N :=
  (observabilityGramian_eq_controllabilityGramian_transpose A C N).symm

/-- Simplification form of Gramian transpose duality: $W_o(A^\top, B^\top, N) = W_c(A, B, N)$. -/
@[simp, grind =]
lemma observabilityGramian_transpose (A : Matrix n n R) (B : Matrix n p R) (N : ℕ) :
    observabilityGramian Aᵀ Bᵀ N = controllabilityGramian A B N :=
  (controllabilityGramian_eq_observabilityGramian_transpose A B N).symm

/-- Transposing the $N$-step observability Gramian leaves it unchanged. -/
@[simp]
lemma transpose_observabilityGramian (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    (observabilityGramian A C N)ᵀ = observabilityGramian A C N := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose, transpose_controllabilityGramian]

/-- The $N$-step observability Gramian is symmetric. -/
theorem isSymm_observabilityGramian (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    (observabilityGramian A C N).IsSymm :=
  transpose_observabilityGramian A C N

/-- Quadratic form identity for `Matrix.observabilityGramian` over any commutative ring:
$x \cdot (W_o(A, C, N) x) = \sum_{k=0}^{N-1} (C A^k x) \cdot (C A^k x)$. -/
theorem dotProduct_observabilityGramian_mulVec (A : Matrix n n R) (C : Matrix p n R) (N : ℕ)
    (x : n → R) :
    x ⬝ᵥ (observabilityGramian A C N *ᵥ x) =
      ∑ k ∈ Finset.range N, ((C * A ^ k) *ᵥ x) ⬝ᵥ ((C * A ^ k) *ᵥ x) := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose,
    dotProduct_controllabilityGramian_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose, mulVec_mulVec]

end ObservabilityGramian

/-! ### Real Gramian positivity, kernel–image geometry, and Kalman duality -/

section RealControllabilityGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Over $\mathbb{R}$, the $N$-step controllability Gramian is positive semidefinite. -/
theorem posSemidef_controllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    (controllabilityGramian A B N).PosSemidef :=
  posSemidef_sum (Finset.range N) fun k _ ↦ posSemidef_self_mul_conjTranspose (A ^ k * B)

/-- Loewner monotonicity step $W_c(A, B, N) \preceq W_c(A, B, N + 1)$ over $\mathbb{R}$. -/
theorem posSemidef_sub_controllabilityGramian_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) :
    (controllabilityGramian A B (N + 1) - controllabilityGramian A B N).PosSemidef := by
  rw [controllabilityGramian_succ, add_sub_cancel_left]
  exact posSemidef_self_mul_conjTranspose (A ^ N * B)

/-- Loewner monotonicity of `Matrix.controllabilityGramian` for $N_1 \le N_2$. -/
theorem posSemidef_sub_controllabilityGramian_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    (controllabilityGramian A B N₂ - controllabilityGramian A B N₁).PosSemidef := by
  induction hN with
  | refl => rw [sub_self]; exact PosSemidef.zero
  | @step k _ ih =>
    rw [show controllabilityGramian A B (k + 1) - controllabilityGramian A B N₁ =
      (controllabilityGramian A B k - controllabilityGramian A B N₁) +
        (controllabilityGramian A B (k + 1) - controllabilityGramian A B k) by abel]
    exact ih.add (posSemidef_sub_controllabilityGramian_succ A B k)

/-- Over $\mathbb{R}$, the kernel of $W_c(A, B, N)$ equals the $N$-step unobservable submodule
$\mathscr{U}_N(A^\top, B^\top)$. -/
theorem ker_controllabilityGramian_eq_unobservableSubmoduleUpTo (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (N : ℕ) :
    LinearMap.ker (controllabilityGramian A B N).mulVecLin =
      unobservableSubmoduleUpTo Aᵀ Bᵀ N := by
  ext x
  change controllabilityGramian A B N *ᵥ x = 0 ↔ x ∈ unobservableSubmoduleUpTo Aᵀ Bᵀ N
  rw [← (posSemidef_controllabilityGramian A B N).dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_controllabilityGramian_mulVec,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ dotProduct_self_nonneg _,
    mem_unobservableSubmoduleUpTo_iff]
  exact forall_congr' fun k ↦ by rw [Finset.mem_range, dotProduct_self_eq_zero, mulVec_mulVec]

/-- Orthogonal-complement characterization: $x \in \mathscr{U}_N(A^\top, B^\top)$ if and only if
$x \cdot y = 0$ for all $y \in \mathscr{R}_N(A, B)$. -/
theorem mem_unobservableSubmoduleUpTo_transpose_iff_forall_dotProduct_eq_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {x : n → ℝ} :
    x ∈ unobservableSubmoduleUpTo Aᵀ Bᵀ N ↔
      ∀ y ∈ reachableSubmoduleUpTo A B N, x ⬝ᵥ y = 0 := by
  rw [mem_unobservableSubmoduleUpTo_iff]
  refine ⟨fun hx ↦ ?_, fun h k hk ↦ ?_⟩
  · have hle : reachableSubmoduleUpTo A B N ≤
        LinearMap.ker (Matrix.toBilin' (1 : Matrix n n ℝ) x) := by
      rw [reachableSubmoduleUpTo_def]
      exact iSup₂_le fun k hk _ ⟨v, hv⟩ ↦ by
        rw [LinearMap.mem_ker, toBilin'_apply', one_mulVec, ← hv, mulVecLin_apply,
          ← dotProduct_transpose_mulVec, Matrix.transpose_mul, Matrix.transpose_pow,
          hx k (Finset.mem_range.mp hk), dotProduct_zero]
    intro y hy
    simpa [toBilin'_apply'] using hle hy
  · set w : m → ℝ := (Bᵀ * Aᵀ ^ k) *ᵥ x
    have hw := h ((A ^ k * B) *ᵥ w) (pow_mul_mulVec_mem_reachableSubmoduleUpTo hk w)
    rw [← dotProduct_transpose_mulVec, Matrix.transpose_mul, Matrix.transpose_pow] at hw
    exact dotProduct_self_eq_zero.mp hw

/-- Over $\mathbb{R}$, $W_c(A, B, N) x = 0$ if and only if $x$ is orthogonal to
$\mathscr{R}_N(A, B)$. -/
theorem controllabilityGramian_mulVec_eq_zero_iff_forall_dotProduct_eq_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {x : n → ℝ} :
    controllabilityGramian A B N *ᵥ x = 0 ↔
      ∀ y ∈ reachableSubmoduleUpTo A B N, x ⬝ᵥ y = 0 := by
  change x ∈ LinearMap.ker (controllabilityGramian A B N).mulVecLin ↔ _
  rw [ker_controllabilityGramian_eq_unobservableSubmoduleUpTo,
    mem_unobservableSubmoduleUpTo_transpose_iff_forall_dotProduct_eq_zero]

/-- Over $\mathbb{R}$, the image of the $N$-step controllability Gramian equals the $N$-step
reachable submodule: $\mathrm{im}(W_c(A, B, N)) = \mathscr{R}_N(A, B)$. -/
theorem range_controllabilityGramian_eq_reachableSubmoduleUpTo (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (N : ℕ) :
    LinearMap.range (controllabilityGramian A B N).mulVecLin = reachableSubmoduleUpTo A B N := by
  let S := reachableSubmoduleUpTo A B N
  let W := controllabilityGramian A B N
  have hWS : LinearMap.range W.mulVecLin ≤ S :=
    range_controllabilityGramian_le_reachableSubmoduleUpTo A B N
  refine le_antisymm hWS fun y hy ↦ ?_
  let f : S →ₗ[ℝ] S :=
    (W.mulVecLin.comp S.subtype).codRestrict S fun z ↦ hWS (LinearMap.mem_range_self _ z.val)
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have horth :=
      (controllabilityGramian_mulVec_eq_zero_iff_forall_dotProduct_eq_zero.mp
        (congrArg Subtype.val hz)) z.val z.property
    exact Subtype.ext (dotProduct_self_eq_zero.mp horth)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hfinj ⟨y, hy⟩
  exact ⟨z.val, congrArg Subtype.val hz⟩

/-- Over $\mathbb{R}$, $W_c(A, B, N)$ is positive definite if and only if
$\mathscr{R}_N(A, B) = \mathbb{R}^n$. -/
theorem posDef_controllabilityGramian_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    (controllabilityGramian A B N).PosDef ↔ reachableSubmoduleUpTo A B N = ⊤ := by
  rw [(posSemidef_controllabilityGramian A B N).posDef_iff_mulVec_injective]
  change Function.Injective (controllabilityGramian A B N).mulVecLin ↔ _
  rw [LinearMap.injective_iff_surjective, ← LinearMap.range_eq_top,
    range_controllabilityGramian_eq_reachableSubmoduleUpTo]

/-- Over $\mathbb{R}$, $(A, B)$ is controllable if and only if the $|n|$-step controllability
Gramian $W_c(A, B, |n|)$ is positive definite. -/
theorem isControllable_iff_posDef_controllabilityGramian_card {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsControllable A B ↔ (controllabilityGramian A B (Fintype.card n)).PosDef := by
  rw [isControllable_iff_reachableSubmoduleUpTo_card, posDef_controllabilityGramian_iff]

/-- Over $\mathbb{R}$, $(A, B)$ is controllable if and only if $W_c(A, B, N)$ is positive definite
for some horizon $N \in \mathbb{N}$. -/
theorem isControllable_iff_exists_posDef_controllabilityGramian {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsControllable A B ↔ ∃ N : ℕ, (controllabilityGramian A B N).PosDef := by
  refine ⟨fun h ↦ ⟨Fintype.card n, isControllable_iff_posDef_controllabilityGramian_card.mp h⟩, ?_⟩
  rintro ⟨N, hN⟩
  rw [posDef_controllabilityGramian_iff] at hN
  rw [isControllable_iff, eq_top_iff, ← hN]
  exact reachableSubmoduleUpTo_le_reachableSubmodule A B N

end RealControllabilityGramian

section RealObservabilityAndDuality
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Over $\mathbb{R}$, the $N$-step observability Gramian is positive semidefinite. -/
theorem posSemidef_observabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    (observabilityGramian A C N).PosSemidef := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose]
  exact posSemidef_controllabilityGramian Aᵀ Cᵀ N

/-- Loewner monotonicity step $W_o(A, C, N) \preceq W_o(A, C, N + 1)$ over $\mathbb{R}$. -/
theorem posSemidef_sub_observabilityGramian_succ (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    (observabilityGramian A C (N + 1) - observabilityGramian A C N).PosSemidef := by
  simp only [observabilityGramian_eq_controllabilityGramian_transpose]
  exact posSemidef_sub_controllabilityGramian_succ Aᵀ Cᵀ N

/-- Loewner monotonicity of `Matrix.observabilityGramian` for $N_1 \le N_2$. -/
theorem posSemidef_sub_observabilityGramian_of_le (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    (observabilityGramian A C N₂ - observabilityGramian A C N₁).PosSemidef := by
  simp only [observabilityGramian_eq_controllabilityGramian_transpose]
  exact posSemidef_sub_controllabilityGramian_of_le Aᵀ Cᵀ hN

/-- Over $\mathbb{R}$, the kernel of $W_o(A, C, N)$ equals the $N$-step unobservable submodule
$\mathscr{U}_N(A, C)$. -/
theorem ker_observabilityGramian_eq_unobservableSubmoduleUpTo (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (N : ℕ) :
    LinearMap.ker (observabilityGramian A C N).mulVecLin = unobservableSubmoduleUpTo A C N := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose,
    ker_controllabilityGramian_eq_unobservableSubmoduleUpTo, Matrix.transpose_transpose,
    Matrix.transpose_transpose]

/-- Over $\mathbb{R}$, $W_o(A, C, N) x = 0$ if and only if $x$ is orthogonal to
$\mathscr{R}_N(A^\top, C^\top)$. -/
theorem observabilityGramian_mulVec_eq_zero_iff_forall_dotProduct_eq_zero
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ} {x : n → ℝ} :
    observabilityGramian A C N *ᵥ x = 0 ↔
      ∀ y ∈ reachableSubmoduleUpTo Aᵀ Cᵀ N, x ⬝ᵥ y = 0 := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose,
    controllabilityGramian_mulVec_eq_zero_iff_forall_dotProduct_eq_zero]

/-- Over $\mathbb{R}$, the image of $W_o(A, C, N)$ equals $\mathscr{R}_N(A^\top, C^\top)$. -/
theorem range_observabilityGramian_eq_reachableSubmoduleUpTo (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (N : ℕ) :
    LinearMap.range (observabilityGramian A C N).mulVecLin =
      reachableSubmoduleUpTo Aᵀ Cᵀ N := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose,
    range_controllabilityGramian_eq_reachableSubmoduleUpTo]

/-- Over $\mathbb{R}$, $W_o(A, C, N)$ is positive definite if and only if
$\mathscr{U}_N(A, C) = \{0\}$. -/
theorem posDef_observabilityGramian_iff (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    (observabilityGramian A C N).PosDef ↔ unobservableSubmoduleUpTo A C N = ⊥ := by
  rw [(posSemidef_observabilityGramian A C N).posDef_iff_mulVec_injective]
  change Function.Injective (observabilityGramian A C N).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ker_observabilityGramian_eq_unobservableSubmoduleUpTo]

/-- Over $\mathbb{R}$, $(A, C)$ is observable if and only if the $|n|$-step observability Gramian
$W_o(A, C, |n|)$ is positive definite. -/
theorem isObservable_iff_posDef_observabilityGramian_card {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsObservable A C ↔ (observabilityGramian A C (Fintype.card n)).PosDef := by
  rw [isObservable_iff_unobservableSubmoduleUpTo_card, posDef_observabilityGramian_iff]

/-- Kalman controllability–observability duality over $\mathbb{R}$: $(A, B)$ is controllable if
and only if $(A^\top, B^\top)$ is observable. -/
theorem isControllable_iff_isObservable_transpose {A : Matrix n n ℝ} {B : Matrix n p ℝ} :
    IsControllable A B ↔ IsObservable Aᵀ Bᵀ := by
  rw [isControllable_iff_posDef_controllabilityGramian_card,
    isObservable_iff_posDef_observabilityGramian_card, observabilityGramian_transpose]

/-- Kalman observability–controllability duality over $\mathbb{R}$: $(A, C)$ is observable if and
only if $(A^\top, C^\top)$ is controllable. -/
theorem isObservable_iff_isControllable_transpose {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsObservable A C ↔ IsControllable Aᵀ Cᵀ := by
  rw [isObservable_iff_posDef_observabilityGramian_card,
    isControllable_iff_posDef_controllabilityGramian_card, controllabilityGramian_transpose]

/-- Over $\mathbb{R}$, $(A, C)$ is observable if and only if $W_o(A, C, N)$ is positive definite
for some horizon $N \in \mathbb{N}$. -/
theorem isObservable_iff_exists_posDef_observabilityGramian {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} :
    IsObservable A C ↔ ∃ N : ℕ, (observabilityGramian A C N).PosDef := by
  simp_rw [isObservable_iff_isControllable_transpose,
    isControllable_iff_exists_posDef_controllabilityGramian, controllabilityGramian_transpose]

end RealObservabilityAndDuality

end Matrix
