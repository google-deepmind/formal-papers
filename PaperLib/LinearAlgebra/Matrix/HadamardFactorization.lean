module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hadamard Products, Schur Rank Bounds, and Low-Rank Factorization

This module develops domain-agnostic linear-algebraic infrastructure for the entrywise (Hadamard or
Schur) product `A ⊙ B` of matrices, low-rank `(r, s)`-Hadamard expressibility, factor-rank
saturation at the Schur rank bound, exact-rank factorizations over principal ideal domains (PIDs),
scalar-extension rank invariance, and ring-homomorphism descent obstructions.

## Main declarations

- **Hadamard product calculus**:
  `Matrix.hadamard_def`, `Matrix.map_hadamard`, `Matrix.map_hadamard_ringHom`,
  `Matrix.vecMulVec_hadamard_vecMulVec`, `Matrix.mul_hadamard_mul`,
  `Matrix.diagonal_mul_hadamard`, `Matrix.hadamard_diagonal_mul`, `Matrix.mul_diagonal_hadamard`,
  `Matrix.hadamard_mul_diagonal`.
- **`(r, s)`-Hadamard expressibility and factor-rank saturation**:
  `Matrix.IsHadamardExpressible`, `Matrix.isHadamardExpressible_def`,
  `Matrix.isHadamardExpressible_iff`, `Matrix.IsHadamardExpressible.symm`,
  `Matrix.isHadamardExpressible_comm`, `Matrix.IsHadamardExpressible.mono`,
  `Matrix.isHadamardExpressible_zero`, `Matrix.rank_of_one_le`,
  `Matrix.isHadamardExpressible_of_rank_le_left`, `Matrix.isHadamardExpressible_of_rank_le_right`,
  `Matrix.IsHadamardExpressible.submatrix_equiv`,
  `Matrix.isHadamardExpressible_submatrix_equiv_iff`, `Matrix.IsHadamardExpressible.transpose`,
  `Matrix.isHadamardExpressible_transpose_iff`, `Matrix.isHadamardExpressible_transpose_iff_self`,
  `Matrix.IsHadamardExpressible.rank_le_mul`, `Matrix.rank_eq_of_hadamard_eq_of_rank_eq_mul`,
  `Matrix.isHadamardExpressible_iff_exists_rank_eq_of_rank_eq_mul`.
- **PID rank factorization, fraction-field invariance, and ring-homomorphism descent**:
  `Matrix.moduleFinite_range_mulVecLin`, `Matrix.moduleFree_range_mulVecLin_of_pid`,
  `Matrix.exists_eq_mul_fin_rank_of_pid`, `Matrix.rank_map_le_of_pid`,
  `Matrix.rank_hadamard_le_of_pid`, `Matrix.rank_map_algebraMap_eq_of_isFractionRing`,
  `Matrix.rank_map_intCast_rat`, `Matrix.rank_map_intCast_field`,
  `Matrix.IsHadamardExpressible.map_of_pid`, `Matrix.not_isHadamardExpressible_of_map_pid`.
- **Concrete saturation and sharpness witnesses**:
  `Matrix.exists_hadamard_rank_eq_mul_fin_four`, `Matrix.exists_not_pid_rank_map_gt`,
  `Matrix.exists_not_pid_isHadamardExpressible_not_map`.

## References

* Igor Rivin, *Computational Resolution of Hadamard Product Factorization for $4 \times 4$
  Matrices*, arXiv:2508.14901 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: Map Functoriality, Face-Splitting, and Diagonal Scaling -/

section HadamardCalculus

/-- Definitional characterization of the Hadamard product `A ⊙ B` as entrywise multiplication. -/
theorem hadamard_def {m n α : Type*} [Mul α] (A B : Matrix m n α) :
    hadamard A B = Matrix.of fun i j ↦ A i j * B i j :=
  rfl

/-- Entrywise application of a multiplicative map `f` distributes over the Hadamard product. -/
theorem map_hadamard {m n α β : Type*} [Mul α] [Mul β] (f : α → β)
    (hf : ∀ x y, f (x * y) = f x * f y) (A B : Matrix m n α) :
    (A ⊙ B).map f = A.map f ⊙ B.map f :=
  ext fun i j ↦ hf (A i j) (B i j)

/-- Entrywise application of a ring homomorphism `φ : R →+* S` commutes with the Hadamard
product. -/
@[simp, grind =]
theorem map_hadamard_ringHom {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (A B : Matrix m n R) :
    (A ⊙ B).map φ = A.map φ ⊙ B.map φ :=
  map_hadamard φ φ.map_mul A B

/-- Over a commutative semigroup, the Hadamard product of two outer-product matrices is the outer
product of the pointwise products of their defining vectors. -/
@[simp, grind =]
theorem vecMulVec_hadamard_vecMulVec {m n R : Type*} [CommSemigroup R]
    (u₁ u₂ : m → R) (v₁ v₂ : n → R) :
    vecMulVec u₁ v₁ ⊙ vecMulVec u₂ v₂ = vecMulVec (u₁ * u₂) (v₁ * v₂) :=
  ext fun i j ↦ mul_mul_mul_comm (u₁ i) (v₁ j) (u₂ i) (v₂ j)

/-- **Face-splitting (Khatri--Rao) identity for Hadamard products.** Over a commutative semiring,
the Hadamard product `(L₁ * R₁) ⊙ (L₂ * R₂)` of two matrix products through finite inner index
types `ι₁` and `ι₂` factors as a single matrix product through `ι₁ × ι₂`. -/
theorem mul_hadamard_mul {m n ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommSemiring R]
    (L₁ : Matrix m ι₁ R) (R₁ : Matrix ι₁ n R) (L₂ : Matrix m ι₂ R) (R₂ : Matrix ι₂ n R) :
    (L₁ * R₁) ⊙ (L₂ * R₂) =
      (Matrix.of fun i (pq : ι₁ × ι₂) ↦ L₁ i pq.1 * L₂ i pq.2) *
        (Matrix.of fun (pq : ι₁ × ι₂) j ↦ R₁ pq.1 j * R₂ pq.2 j) := by
  ext i j
  simp only [hadamard_apply, Matrix.mul_apply, of_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    mul_mul_mul_comm (L₁ i p) (R₁ p j) (L₂ i q) (R₂ q j)

/-- Left scaling the first factor of a Hadamard product by a diagonal matrix scales the Hadamard
product on the left. -/
@[simp, grind =]
theorem diagonal_mul_hadamard {m n R : Type*} [Fintype m] [DecidableEq m] [NonUnitalSemiring R]
    (d : m → R) (A B : Matrix m n R) :
    (diagonal d * A) ⊙ B = diagonal d * (A ⊙ B) :=
  ext fun i j ↦ by simp [mul_assoc]

/-- Left scaling the second factor of a Hadamard product by a diagonal matrix over a commutative
semiring scales the Hadamard product on the left. -/
@[simp, grind =]
theorem hadamard_diagonal_mul {m n R : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalCommSemiring R] (d : m → R) (A B : Matrix m n R) :
    A ⊙ (diagonal d * B) = diagonal d * (A ⊙ B) :=
  ext fun i j ↦ by simp [mul_left_comm]

/-- Right scaling the first factor of a Hadamard product by a diagonal matrix over a commutative
semiring scales the Hadamard product on the right. -/
@[simp, grind =]
theorem mul_diagonal_hadamard {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalCommSemiring R] (e : n → R) (A B : Matrix m n R) :
    (A * diagonal e) ⊙ B = (A ⊙ B) * diagonal e :=
  ext fun i j ↦ by simp [mul_right_comm]

/-- Right scaling the second factor of a Hadamard product by a diagonal matrix scales the Hadamard
product on the right. -/
@[simp, grind =]
theorem hadamard_mul_diagonal {m n R : Type*} [Fintype n] [DecidableEq n] [NonUnitalSemiring R]
    (e : n → R) (A B : Matrix m n R) :
    A ⊙ (B * diagonal e) = (A ⊙ B) * diagonal e :=
  ext fun i j ↦ by simp [mul_assoc]

end HadamardCalculus

/-! ### Section 2: `(r, s)`-Hadamard Expressibility and Structural Symmetries -/

section IsHadamardExpressible

/-- A matrix `M : Matrix m n R` is `(r, s)`-Hadamard expressible if `M = A ⊙ B` for some matrices
`A, B : Matrix m n R` satisfying `A.rank ≤ r` and `B.rank ≤ s`. -/
def IsHadamardExpressible {m n R : Type*} [CommSemiring R]
    (r s : ℕ) (M : Matrix m n R) : Prop :=
  ∃ A B : Matrix m n R, A.rank ≤ r ∧ B.rank ≤ s ∧ M = A ⊙ B

/-- Definitional unfolding of `Matrix.IsHadamardExpressible` as an equality of propositions. -/
theorem isHadamardExpressible_def {m n R : Type*} [CommSemiring R]
    (r s : ℕ) (M : Matrix m n R) :
    IsHadamardExpressible r s M =
      (∃ A B : Matrix m n R, A.rank ≤ r ∧ B.rank ≤ s ∧ M = A ⊙ B) :=
  rfl

/-- Equivalence unfolding of `Matrix.IsHadamardExpressible`. -/
theorem isHadamardExpressible_iff {m n R : Type*} [CommSemiring R]
    {r s : ℕ} {M : Matrix m n R} :
    IsHadamardExpressible r s M ↔
      ∃ A B : Matrix m n R, A.rank ≤ r ∧ B.rank ≤ s ∧ M = A ⊙ B :=
  Iff.rfl

/-- Symmetry of `(r, s)`-Hadamard expressibility in the rank bounds `r` and `s`. -/
theorem IsHadamardExpressible.symm {m n R : Type*} [CommSemiring R]
    {r s : ℕ} {M : Matrix m n R} (h : IsHadamardExpressible r s M) :
    IsHadamardExpressible s r M := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact ⟨B, A, hB, hA, hadamard_comm A B⟩

/-- `(r, s)`-Hadamard expressibility is symmetric in `r` and `s`. -/
theorem isHadamardExpressible_comm {m n R : Type*} [CommSemiring R]
    (r s : ℕ) (M : Matrix m n R) :
    IsHadamardExpressible r s M ↔ IsHadamardExpressible s r M :=
  ⟨IsHadamardExpressible.symm, IsHadamardExpressible.symm⟩

/-- Monotonicity of `Matrix.IsHadamardExpressible` in both rank parameters. -/
theorem IsHadamardExpressible.mono {m n R : Type*} [CommSemiring R]
    {r r' s s' : ℕ} {M : Matrix m n R} (hr : r ≤ r') (hs : s ≤ s')
    (h : IsHadamardExpressible r s M) :
    IsHadamardExpressible r' s' M := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact ⟨A, B, hA.trans hr, hB.trans hs, rfl⟩

/-- Over any nontrivial commutative semiring, the zero matrix is `(r, s)`-Hadamard expressible for
all `r, s : ℕ`. -/
@[simp, grind .]
theorem isHadamardExpressible_zero {m n R : Type*} [CommSemiring R] [Nontrivial R]
    (r s : ℕ) :
    IsHadamardExpressible r s (0 : Matrix m n R) :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- The all-ones matrix `Matrix.of 1` over a commutative semiring with the strong rank condition
has rank at most `1`. -/
theorem rank_of_one_le {m n R : Type*} [Finite n] [CommSemiring R] [StrongRankCondition R] :
    (Matrix.of (1 : m → n → R)).rank ≤ 1 := by
  have h : Matrix.of (1 : m → n → R) = vecMulVec (1 : m → R) (1 : n → R) := by
    ext i j
    simp [vecMulVec_apply]
  rw [h]
  exact rank_vecMulVec_le 1 1

/-- Any matrix `M` with `M.rank ≤ r` is `(r, s)`-Hadamard expressible whenever `1 ≤ s`, via
`M = M ⊙ Matrix.of 1`. -/
theorem isHadamardExpressible_of_rank_le_left {m n R : Type*} [Finite n]
    [CommSemiring R] [StrongRankCondition R] {r s : ℕ} {M : Matrix m n R}
    (hs : 1 ≤ s) (hM : M.rank ≤ r) :
    IsHadamardExpressible r s M :=
  ⟨M, Matrix.of 1, hM, rank_of_one_le.trans hs, (hadamard_of_one M).symm⟩

/-- Any matrix `M` with `M.rank ≤ s` is `(r, s)`-Hadamard expressible whenever `1 ≤ r`, via
`M = Matrix.of 1 ⊙ M`. -/
theorem isHadamardExpressible_of_rank_le_right {m n R : Type*} [Finite n]
    [CommSemiring R] [StrongRankCondition R] {r s : ℕ} {M : Matrix m n R}
    (hr : 1 ≤ r) (hM : M.rank ≤ s) :
    IsHadamardExpressible r s M :=
  (isHadamardExpressible_of_rank_le_left hr hM).symm

/-- `(r, s)`-Hadamard expressibility is preserved under bijective row and column reindexing. -/
theorem IsHadamardExpressible.submatrix_equiv {m n m' n' R : Type*}
    [CommSemiring R] (e₁ : m' ≃ m) (e₂ : n' ≃ n) {r s : ℕ} {M : Matrix m n R}
    (h : IsHadamardExpressible r s M) :
    IsHadamardExpressible r s (M.submatrix e₁ e₂) := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨A.submatrix e₁ e₂, B.submatrix e₁ e₂, ?_, ?_, submatrix_hadamard A B e₁ e₂⟩
  · rwa [rank_submatrix]
  · rwa [rank_submatrix]

/-- Bijective row and column reindexing preserves and reflects `(r, s)`-Hadamard expressibility. -/
@[simp, grind =]
theorem isHadamardExpressible_submatrix_equiv_iff {m n m' n' R : Type*}
    [CommSemiring R] (e₁ : m' ≃ m) (e₂ : n' ≃ n) (r s : ℕ) (M : Matrix m n R) :
    IsHadamardExpressible r s (M.submatrix e₁ e₂) ↔ IsHadamardExpressible r s M := by
  refine ⟨fun h ↦ ?_, IsHadamardExpressible.submatrix_equiv e₁ e₂⟩
  simpa [submatrix_submatrix] using h.submatrix_equiv e₁.symm e₂.symm

/-- Over a field with finite row and column index types, matrix transposition preserves
`(r, s)`-Hadamard expressibility. -/
theorem IsHadamardExpressible.transpose {m n F : Type*} [Finite m] [Finite n] [Field F]
    {r s : ℕ} {M : Matrix m n F} (h : IsHadamardExpressible r s M) :
    IsHadamardExpressible r s Mᵀ := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨Aᵀ, Bᵀ, ?_, ?_, transpose_hadamard A B⟩
  · rwa [rank_transpose]
  · rwa [rank_transpose]

/-- Over a field with finite row and column index types, `Mᵀ` is `(r, s)`-Hadamard expressible if
and only if `M` is `(s, r)`-Hadamard expressible. -/
@[simp, grind =]
theorem isHadamardExpressible_transpose_iff {m n F : Type*} [Finite m] [Finite n] [Field F]
    (r s : ℕ) (M : Matrix m n F) :
    IsHadamardExpressible r s Mᵀ ↔ IsHadamardExpressible s r M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm.transpose⟩
  simpa [transpose_transpose] using h.transpose.symm

/-- Over a field with finite row and column index types, `Mᵀ` is `(r, s)`-Hadamard expressible if
and only if `M` is `(r, s)`-Hadamard expressible. -/
theorem isHadamardExpressible_transpose_iff_self {m n F : Type*} [Finite m] [Finite n] [Field F]
    (r s : ℕ) (M : Matrix m n F) :
    IsHadamardExpressible r s Mᵀ ↔ IsHadamardExpressible r s M :=
  (isHadamardExpressible_transpose_iff r s M).trans (isHadamardExpressible_comm s r M)

/-- **Schur rank bound for `(r, s)`-Hadamard expressible matrices.** Over a field, any
`(r, s)`-Hadamard expressible matrix has rank at most `r * s`. -/
theorem IsHadamardExpressible.rank_le_mul {m n F : Type*} [Finite n] [Field F]
    {r s : ℕ} {M : Matrix m n F} (h : IsHadamardExpressible r s M) :
    M.rank ≤ r * s := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact (rank_hadamard_le A B).trans (Nat.mul_le_mul hA hB)

/-- **Factor-rank saturation at the Schur bound.** Over a field, if `0 < r`, `0 < s`, and
`M = A ⊙ B` has maximal possible rank `M.rank = r * s` subject to `A.rank ≤ r` and `B.rank ≤ s`,
then both factors saturate their rank bounds: `A.rank = r` and `B.rank = s`. -/
theorem rank_eq_of_hadamard_eq_of_rank_eq_mul {m n F : Type*} [Finite n] [Field F]
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {M A B : Matrix m n F}
    (hM : M.rank = r * s) (hA : A.rank ≤ r) (hB : B.rank ≤ s) (hAB : M = A ⊙ B) :
    A.rank = r ∧ B.rank = s := by
  have hle : r * s ≤ A.rank * B.rank := by
    rw [← hM, hAB]
    exact rank_hadamard_le A B
  refine ⟨le_antisymm hA ?_, le_antisymm hB ?_⟩
  · by_contra! hlt
    exact absurd ((Nat.mul_le_mul_left A.rank hB).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt hs)) (not_lt_of_ge hle)
  · by_contra! hlt
    exact absurd ((Nat.mul_le_mul_right B.rank hA).trans_lt
      (Nat.mul_lt_mul_of_pos_left hlt hr)) (not_lt_of_ge hle)

/-- When `0 < r`, `0 < s`, and `M.rank = r * s` over a field, `(r, s)`-Hadamard expressibility of
`M` is equivalent to the existence of exact-rank factors `A` (`A.rank = r`) and `B` (`B.rank = s`)
with `M = A ⊙ B`. -/
theorem isHadamardExpressible_iff_exists_rank_eq_of_rank_eq_mul {m n F : Type*} [Finite n]
    [Field F] {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {M : Matrix m n F} (hM : M.rank = r * s) :
    IsHadamardExpressible r s M ↔
      ∃ A B : Matrix m n F, A.rank = r ∧ B.rank = s ∧ M = A ⊙ B := by
  refine ⟨fun ⟨A, B, hA, hB, hAB⟩ ↦ ?_, fun ⟨A, B, hA, hB, hAB⟩ ↦ ⟨A, B, hA.le, hB.le, hAB⟩⟩
  obtain ⟨rfl, rfl⟩ := rank_eq_of_hadamard_eq_of_rank_eq_mul hr hs hM hA hB hAB
  exact ⟨A, B, rfl, rfl, hAB⟩

end IsHadamardExpressible

/-! ### Section 3: PID Rank Factorization, Fraction-Field Invariance, and Scalar Descent -/

section PIDRankFactorization

/-- Over any commutative semiring with finite column index type `n`, the column space
`LinearMap.range A.mulVecLin` is a finitely generated `R`-module. -/
theorem moduleFinite_range_mulVecLin {m n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) :
    Module.Finite R (LinearMap.range A.mulVecLin) :=
  inferInstance

section PID

variable {m n R : Type*} [Finite m] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain `R` with finite row and column index types, the column space
`LinearMap.range A.mulVecLin` is a free `R`-module. -/
theorem moduleFree_range_mulVecLin_of_pid [Fintype n] (A : Matrix m n R) :
    Module.Free R (LinearMap.range A.mulVecLin) := by
  classical
  cases nonempty_fintype m
  obtain ⟨_, bN⟩ := (LinearMap.range A.mulVecLin).basisOfPid (Pi.basisFun R m)
  exact Module.Free.of_basis bN

variable [Finite n]

/-- **Exact-rank factorization over a PID.** Every `m × n` matrix `A` over a principal ideal
domain `R` (with `m` and `n` finite) factors as `A = L * C` through `Fin A.rank`. -/
theorem exists_eq_mul_fin_rank_of_pid (A : Matrix m n R) :
    ∃ (L : Matrix m (Fin A.rank) R) (C : Matrix (Fin A.rank) n R), A = L * C := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  obtain ⟨k, bN⟩ := (LinearMap.range A.mulVecLin).basisOfPid (Pi.basisFun R m)
  have hk : k = A.rank := by
    rw [← finrank_range_mulVecLin, Module.finrank_eq_card_basis bN, Fintype.card_fin]
  let b : Module.Basis (Fin A.rank) R (LinearMap.range A.mulVecLin) := bN.reindex (finCongr hk)
  let e : LinearMap.range A.mulVecLin ≃ₗ[R] (Fin A.rank → R) := b.equivFun
  let l : (Fin A.rank → R) →ₗ[R] (m → R) :=
    (LinearMap.range A.mulVecLin).subtype.comp e.symm.toLinearMap
  let c : (n → R) →ₗ[R] (Fin A.rank → R) := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  have h : l.comp c = A.mulVecLin := by
    ext v i
    simp [l, c, LinearMap.comp_apply]
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' c, ?_⟩
  rw [← LinearMap.toMatrix'_comp, h, Matrix.toMatrix'_mulVecLin]

/-- **Ring-homomorphism rank descent out of a PID.** For any ring homomorphism `φ : R →+* S` from
a principal ideal domain `R` into a commutative semiring `S` satisfying the strong rank condition,
applying `φ` entrywise cannot increase matrix rank: `(A.map φ).rank ≤ A.rank`. -/
theorem rank_map_le_of_pid {S : Type*} [CommSemiring S] [StrongRankCondition S]
    (φ : R →+* S) (A : Matrix m n R) :
    (A.map φ).rank ≤ A.rank := by
  obtain ⟨L, C, hA⟩ := exists_eq_mul_fin_rank_of_pid A
  have hmap : A.map φ = L.map φ * C.map φ := by
    rw [← Matrix.map_mul, ← hA]
  calc
    (A.map φ).rank = (L.map φ * C.map φ).rank := by rw [hmap]
    _ ≤ (L.map φ).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin A.rank) := rank_le_card_width _
    _ = A.rank := Fintype.card_fin A.rank

/-- **Schur product rank inequality over a PID.** For any `m × n` matrices `A, B` over a principal
ideal domain `R` with `m` and `n` finite, `(A ⊙ B).rank ≤ A.rank * B.rank`. -/
theorem rank_hadamard_le_of_pid (A B : Matrix m n R) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  obtain ⟨LA, CA, hA⟩ := exists_eq_mul_fin_rank_of_pid A
  obtain ⟨LB, CB, hB⟩ := exists_eq_mul_fin_rank_of_pid B
  let L : Matrix m (Fin A.rank × Fin B.rank) R := Matrix.of fun i pq ↦ LA i pq.1 * LB i pq.2
  let C : Matrix (Fin A.rank × Fin B.rank) n R := Matrix.of fun pq j ↦ CA pq.1 j * CB pq.2 j
  have hAB : A ⊙ B = L * C := by
    have hmul := mul_hadamard_mul LA CA LB CB
    rwa [← hA, ← hB] at hmul
  calc
    (A ⊙ B).rank = (L * C).rank := by rw [hAB]
    _ ≤ L.rank := rank_mul_le_left L C
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := rank_le_card_width L
    _ = A.rank * B.rank := by simp

/-- **Fraction-field rank invariance over a PID.** Extending scalars from a principal ideal domain
`R` to any fraction field `K` preserves matrix rank: `(A.map (algebraMap R K)).rank = A.rank`. -/
theorem rank_map_algebraMap_eq_of_isFractionRing {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (A : Matrix m n R) :
    (A.map (algebraMap R K)).rank = A.rank := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  refine le_antisymm (rank_map_le_of_pid (algebraMap R K) A) ?_
  obtain ⟨k, bN⟩ := (LinearMap.range A.mulVecLin).basisOfPid (Pi.basisFun R m)
  have hk : k = A.rank := by
    rw [← finrank_range_mulVecLin, Module.finrank_eq_card_basis bN, Fintype.card_fin]
  have hfaith : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr (IsFractionRing.injective R K)
  have hliR : LinearIndependent R (fun t : Fin k ↦ (bN t : m → R)) :=
    bN.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype (Submodule.ker_subtype _)
  have hliK : LinearIndependent K
      (fun t : Fin k ↦ algebraMap R K ∘ (bN t : m → R)) :=
    (linearIndependent_algebraMap_comp_iff (R := R) (S := K)
      (v := fun t : Fin k ↦ (bN t : m → R))).mpr hliR
  have hmem : ∀ t : Fin k,
      algebraMap R K ∘ (bN t : m → R) ∈
        LinearMap.range (A.map (algebraMap R K)).mulVecLin := by
    intro t
    obtain ⟨x, hx⟩ := (bN t).property
    refine ⟨algebraMap R K ∘ x, ?_⟩
    ext i
    have hmv := RingHom.map_mulVec (algebraMap R K) A x i
    have hxi : (A *ᵥ x) i = (bN t : m → R) i := congrFun hx i
    simpa [mulVecLin_apply, Function.comp_def, hxi] using hmv.symm
  let w : Fin k → LinearMap.range (A.map (algebraMap R K)).mulVecLin :=
    fun t ↦ ⟨_, hmem t⟩
  have hliW : LinearIndependent K w :=
    LinearIndependent.of_comp (LinearMap.range (A.map (algebraMap R K)).mulVecLin).subtype hliK
  have hcard := hliW.fintype_card_le_finrank
  rw [Fintype.card_fin, hk, finrank_range_mulVecLin] at hcard
  exact hcard

/-- `(r, s)`-Hadamard expressibility over a PID descends along any ring homomorphism `φ : R →+* S`
into a commutative semiring `S` satisfying the strong rank condition. -/
theorem IsHadamardExpressible.map_of_pid {S : Type*} [CommSemiring S] [StrongRankCondition S]
    (φ : R →+* S) {r s : ℕ} {M : Matrix m n R} (h : IsHadamardExpressible r s M) :
    IsHadamardExpressible r s (M.map φ) := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact ⟨A.map φ, B.map φ, (rank_map_le_of_pid φ A).trans hA,
    (rank_map_le_of_pid φ B).trans hB, map_hadamard_ringHom φ A B⟩

/-- **Obstruction transfer out of a PID.** If `M.map φ` is not `(r, s)`-Hadamard expressible over
`S`, then `M` is not `(r, s)`-Hadamard expressible over the PID `R`. -/
theorem not_isHadamardExpressible_of_map_pid {S : Type*} [CommSemiring S] [StrongRankCondition S]
    (φ : R →+* S) {r s : ℕ} {M : Matrix m n R}
    (h : ¬ IsHadamardExpressible r s (M.map φ)) :
    ¬ IsHadamardExpressible r s M :=
  fun hM ↦ h (hM.map_of_pid φ)

end PID

/-- Casting an integer matrix `A : Matrix m n ℤ` to `ℚ` via `Int.castRingHom ℚ` preserves rank. -/
@[grind =]
theorem rank_map_intCast_rat {m n : Type*} [Finite m] [Finite n] (A : Matrix m n ℤ) :
    (A.map (Int.castRingHom ℚ)).rank = A.rank :=
  rank_map_algebraMap_eq_of_isFractionRing (K := ℚ) A

/-- Casting an integer matrix `A : Matrix m n ℤ` entrywise to any characteristic-zero field `K`
preserves rank. -/
@[simp, grind =]
theorem rank_map_intCast_field {m n K : Type*} [Finite m] [Finite n] [Field K] [CharZero K]
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → K)).rank = A.rank := by
  have hcomp : (Int.cast : ℤ → K) = (Rat.castHom K) ∘ (Int.castRingHom ℚ) := by
    ext x
    simp
  rw [hcomp, ← Matrix.map_map, rank_map _ (Rat.castHom K), rank_map_intCast_rat]

end PIDRankFactorization

/-! ### Section 4: Concrete Nontrivial Saturation and Sharpness Witnesses -/

section Witnesses

/-- **Characteristic-free `4 × 4` Schur rank saturation witness.** Over every field `F`, there
exist `A, B : Matrix (Fin 4) (Fin 4) F` with `A.rank = 2`, `B.rank = 2`, and `(A ⊙ B).rank = 4`
(specifically `I₂ ⊗ₖ J₂` and `J₂ ⊗ₖ I₂` reindexed along `finProdFinEquiv`, whose Hadamard product
is the `4 × 4` identity matrix). -/
theorem exists_hadamard_rank_eq_mul_fin_four (F : Type*) [Field F] :
    ∃ A B : Matrix (Fin 4) (Fin 4) F,
      A.rank = 2 ∧ B.rank = 2 ∧ (A ⊙ B).rank = 4 := by
  let A₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
    Matrix.of fun pq p'q' ↦ if pq.1 = p'q'.1 then 1 else 0
  let B₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
    A₀.submatrix (Equiv.prodComm (Fin 2) (Fin 2)) (Equiv.prodComm (Fin 2) (Fin 2))
  let L₀ : Matrix (Fin 2 × Fin 2) (Fin 2) F :=
    Matrix.of fun pq k ↦ if pq.1 = k then 1 else 0
  let R₀ : Matrix (Fin 2) (Fin 2 × Fin 2) F :=
    Matrix.of fun k p'q' ↦ if k = p'q'.1 then 1 else 0
  have hA₀_fac : A₀ = L₀ * R₀ := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp only [A₀, L₀, R₀, Matrix.mul_apply, of_apply]
    by_cases hp : p = p'
    · subst hp
      rw [Finset.sum_eq_single p]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · simp only [hp, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hpk : p = k
      · subst hpk
        simp [hp]
      · simp [hpk]
  have hA₀_le : A₀.rank ≤ 2 := by
    calc
      A₀.rank = (L₀ * R₀).rank := by rw [hA₀_fac]
      _ ≤ L₀.rank := rank_mul_le_left L₀ R₀
      _ ≤ Fintype.card (Fin 2) := rank_le_card_width L₀
      _ = 2 := Fintype.card_fin 2
  have hA₀_sub : A₀.submatrix (fun k : Fin 2 ↦ (k, 0)) (fun k : Fin 2 ↦ (k, 0)) = 1 := by
    ext i j
    simp [A₀, Matrix.one_apply]
  have hA₀_ge : 2 ≤ A₀.rank := by
    calc
      2 = (1 : Matrix (Fin 2) (Fin 2) F).rank := by simp
      _ = (A₀.submatrix (fun k : Fin 2 ↦ (k, 0)) (fun k : Fin 2 ↦ (k, 0))).rank := by
            rw [hA₀_sub]
      _ ≤ A₀.rank := rank_submatrix_le A₀ _ _
  have hA₀_rank : A₀.rank = 2 := le_antisymm hA₀_le hA₀_ge
  have hB₀_rank : B₀.rank = 2 := by
    rw [rank_submatrix, hA₀_rank]
  have hAB₀ : A₀ ⊙ B₀ = 1 := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [A₀, B₀, Matrix.one_apply, hp, hq]
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
  refine ⟨A₀.submatrix e e, B₀.submatrix e e, ?_, ?_, ?_⟩
  · rw [rank_submatrix, hA₀_rank]
  · rw [rank_submatrix, hB₀_rank]
  · rw [← submatrix_hadamard, hAB₀]
    have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F).submatrix e e = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [h1, rank_one, Fintype.card_fin]

private lemma zmod_six_matrix_two_rank_zero :
    (Matrix.of fun _ _ : Fin 1 ↦ (2 : ZMod 6)).rank = 0 := by
  let A : Matrix (Fin 1) (Fin 1) (ZMod 6) := Matrix.of fun _ _ ↦ 2
  change A.rank = 0
  rw [← finrank_range_mulVecLin, Module.finrank]
  suffices h0 : Module.rank (ZMod 6) (LinearMap.range A.mulVecLin) = 0 by
    simp [h0]
  rw [Module.rank_def]
  refine le_antisymm (ciSup_le fun ⟨s, hs⟩ ↦ ?_) zero_le
  have hsempty : s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨x, hx⟩ := v.property
    have h3v : (3 : ZMod 6) • v = 0 := by
      ext i
      fin_cases i
      have h0 := congrFun hx 0
      simp only [A, mulVecLin_apply, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, of_apply] at h0
      change (3 : ZMod 6) * (v : Fin 1 → ZMod 6) 0 = 0
      rw [← h0, ← mul_assoc]
      have h32 : (3 : ZMod 6) * 2 = 0 := by decide
      rw [h32, zero_mul]
    have hlin := linearIndepOn_iff.mp hs (Finsupp.single v (3 : ZMod 6)) (by
      intro w hw
      rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]) (by simpa using h3v)
    have h30 : (3 : ZMod 6) = 0 := by simpa using DFunLike.congr_fun hlin v
    exact absurd h30 (by decide)
  simp [hsempty]

/-- **Sharpness of the PID hypothesis in `Matrix.rank_map_le_of_pid`.** Over the non-domain
quotient ring `ZMod 6`, the `1 × 1` matrix `A = (2)` satisfies `A.rank = 0`, whereas under the
canonical reduction homomorphism `φ : ZMod 6 →+* ZMod 3` its image `A.map φ` satisfies
`(A.map φ).rank = 1`. -/
theorem exists_not_pid_rank_map_gt :
    ∃ (A : Matrix (Fin 1) (Fin 1) (ZMod 6)) (φ : ZMod 6 →+* ZMod 3),
      A.rank = 0 ∧ (A.map φ).rank = 1 := by
  let A : Matrix (Fin 1) (Fin 1) (ZMod 6) := Matrix.of fun _ _ ↦ 2
  let φ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  refine ⟨A, φ, zmod_six_matrix_two_rank_zero, ?_⟩
  have hdet : (A.map φ).det ≠ 0 := by
    rw [det_fin_one]
    decide
  simpa using rank_of_det_ne_zero hdet

/-- **Sharpness of the PID hypothesis in `Matrix.IsHadamardExpressible.map_of_pid`.** Over
`ZMod 6`, there exist a `1 × 1` matrix `A` and a ring homomorphism `φ : ZMod 6 →+* ZMod 3` such
that `IsHadamardExpressible 0 1 A` holds over `ZMod 6`, while
`IsHadamardExpressible 0 1 (A.map φ)` fails over `ZMod 3`. -/
theorem exists_not_pid_isHadamardExpressible_not_map :
    ∃ (A : Matrix (Fin 1) (Fin 1) (ZMod 6)) (φ : ZMod 6 →+* ZMod 3),
      IsHadamardExpressible 0 1 A ∧ ¬ IsHadamardExpressible 0 1 (A.map φ) := by
  have : Fact (1 < 6) := ⟨by decide⟩
  let A : Matrix (Fin 1) (Fin 1) (ZMod 6) := Matrix.of fun _ _ ↦ 2
  let φ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  refine ⟨A, φ, ?_, ?_⟩
  · exact isHadamardExpressible_of_rank_le_left (le_refl 1) zmod_six_matrix_two_rank_zero.le
  · intro h
    have hle := h.rank_le_mul
    have hdet : (A.map φ).det ≠ 0 := by
      rw [det_fin_one]
      decide
    have hrank : (A.map φ).rank = 1 := by simpa using rank_of_det_ne_zero hdet
    omega

end Witnesses

end Matrix
