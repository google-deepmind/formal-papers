module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Column-Wise Khatri–Rao Product and Kronecker–Hadamard Intertwining Laws

This module extends `PaperLib.LinearAlgebra.Matrix.CrossApproximation` and
`PaperLib.LinearAlgebra.Matrix.Kronecker` with infix notation `A ⊙ₖᵣ B` for `Matrix.khatriRao`,
ring and reindexing laws, the mixed-product property
`(A ⊗ₖ B) * (C ⊙ₖᵣ D) = (A * C) ⊙ₖᵣ (B * D)`, the Hadamard-form Gram identity
`(A ⊙ₖᵣ B)ᵀ * (C ⊙ₖᵣ D) = (Aᵀ * C) ⊙ (Bᵀ * D)`, the Kronecker commutation laws
`kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A` and
`kroneckerComm R m n = ∑ i, ∑ j, (single i j 1) ⊗ₖ (single i j 1)ᵀ`, vectorized bilinear diagonal
extraction `((Bᵀ ⊙ₖᵣ Aᵀ)ᵀ *ᵥ X.vec) = Matrix.diag (A * X * Bᵀ)`, and `Fin 2` witnesses.

## Main declarations

* `Matrix.neg_khatriRao`, `Matrix.khatriRao_neg`, `Matrix.sub_khatriRao`, `Matrix.khatriRao_sub`,
  `Matrix.submatrix_khatriRao`: ring and submatrix reindexing laws for `Matrix.khatriRao`.
* `Matrix.mul_kronecker_mul_khatriRao`: mixed-product identity
  `(A ⊗ₖ B) * (C ⊙ₖᵣ D) = (A * C) ⊙ₖᵣ (B * D)` over any commutative semiring.
* `Matrix.transpose_khatriRao_mul_khatriRao_eq_hadamard`: Hadamard-form Gram identity
  `(A ⊙ₖᵣ B)ᵀ * (C ⊙ₖᵣ D) = (Aᵀ * C) ⊙ (Bᵀ * D)`.
* `Matrix.kroneckerComm_mul_khatriRao`: row-swap commutation law
  `kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A`.
* `Matrix.kroneckerComm_eq_sum_single`: elementary rank-one Kronecker decomposition of
  `kroneckerComm R m n`.
* `Matrix.transpose_khatriRao_mulVec_vec`: vectorized bilinear diagonal extraction
  `(Bᵀ ⊙ₖᵣ Aᵀ)ᵀ *ᵥ X.vec = Matrix.diag (A * X * Bᵀ)`.
* `Matrix.kronecker_transpose_eq_khatriRao`: identification of a Kronecker product `Aᵀ ⊗ₖ Bᵀ`
  with a Khatri–Rao product over product column indices.
* `Matrix.khatriRao_witness_fin_two`: concrete `Fin 2` non-vacuity and non-commutativity witness.

## References

* Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland, *Tensor-based empirical
  interpolation method and its application in model reduction*, arXiv:2410.21770 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker Matrix

section KhatriRaoBasic

variable {R m n k : Type*}

@[inherit_doc Matrix.khatriRao]
scoped[Kronecker] infixl:100 " ⊙ₖᵣ " => Matrix.khatriRao

@[simp]
theorem neg_khatriRao [Ring R] (A : Matrix m k R) (B : Matrix n k R) :
    (-A) ⊙ₖᵣ B = -(A ⊙ₖᵣ B) := by
  ext ij c; simp

@[simp]
theorem khatriRao_neg [Ring R] (A : Matrix m k R) (B : Matrix n k R) :
    A ⊙ₖᵣ (-B) = -(A ⊙ₖᵣ B) := by
  ext ij c; simp

theorem sub_khatriRao [Ring R] (A₁ A₂ : Matrix m k R) (B : Matrix n k R) :
    (A₁ - A₂) ⊙ₖᵣ B = A₁ ⊙ₖᵣ B - A₂ ⊙ₖᵣ B := by
  ext ij c; simp [sub_mul]

theorem khatriRao_sub [Ring R] (A : Matrix m k R) (B₁ B₂ : Matrix n k R) :
    A ⊙ₖᵣ (B₁ - B₂) = A ⊙ₖᵣ B₁ - A ⊙ₖᵣ B₂ := by
  ext ij c; simp [mul_sub]

/-- Submatrix reindexing commutes with the column-wise Khatri–Rao product. -/
theorem submatrix_khatriRao {m' n' k' : Type*} [Mul R] (A : Matrix m k R) (B : Matrix n k R)
    (r₁ : m' → m) (r₂ : n' → n) (c : k' → k) :
    (A ⊙ₖᵣ B).submatrix (Prod.map r₁ r₂) c = (A.submatrix r₁ c) ⊙ₖᵣ (B.submatrix r₂ c) := by
  ext ⟨i, j⟩ a; rfl

end KhatriRaoBasic

section KhatriRaoIdentities

variable {R l m n p q k k₁ k₂ : Type*}

/-- **Mixed-product identity** for Kronecker and column-wise Khatri–Rao products over a
commutative semiring: `(A ⊗ₖ B) * (C ⊙ₖᵣ D) = (A * C) ⊙ₖᵣ (B * D)`. -/
theorem mul_kronecker_mul_khatriRao [CommSemiring R] [Fintype m] [Fintype q]
    (A : Matrix l m R) (B : Matrix p q R) (C : Matrix m k R) (D : Matrix q k R) :
    (A ⊗ₖ B) * (C ⊙ₖᵣ D) = (A * C) ⊙ₖᵣ (B * D) :=
  kronecker_mul_khatriRao A B C D

/-- **Transpose–Hadamard Gram identity** for column-wise Khatri–Rao products over a commutative
semiring: `(A ⊙ₖᵣ B)ᵀ * (C ⊙ₖᵣ D) = (Aᵀ * C) ⊙ (Bᵀ * D)`. -/
theorem transpose_khatriRao_mul_khatriRao_eq_hadamard [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix m k₁ R) (B : Matrix n k₁ R) (C : Matrix m k₂ R) (D : Matrix n k₂ R) :
    (A ⊙ₖᵣ B)ᵀ * (C ⊙ₖᵣ D) = (Aᵀ * C) ⊙ (Bᵀ * D) := by
  rw [transpose_khatriRao_mul_khatriRao_of]
  rfl

/-- **Kronecker commutation law** for column-wise Khatri–Rao products with pairwise commuting
entries: `kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A`. -/
theorem kroneckerComm_mul_khatriRao_of_commute [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m k R) (B : Matrix n k R)
    (hcomm : ∀ i j c, Commute (A i c) (B j c)) :
    kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A := by
  rw [kroneckerComm_mul]
  ext ⟨j, i⟩ c
  simpa using (hcomm i j c).eq

/-- **Kronecker commutation law** for column-wise Khatri–Rao products over a commutative semiring:
`kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A`. -/
theorem kroneckerComm_mul_khatriRao [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m k R) (B : Matrix n k R) :
    kroneckerComm R n m * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A :=
  kroneckerComm_mul_khatriRao_of_commute A B fun _ _ _ ↦ Commute.all _ _

/-- **Elementary rank-one Kronecker decomposition** of the commutation matrix:
`kroneckerComm R m n = ∑ i : m, ∑ j : n, (single i j (1 : R)) ⊗ₖ (single i j (1 : R))ᵀ`. -/
theorem kroneckerComm_eq_sum_single [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    kroneckerComm R m n =
      ∑ i : m, ∑ j : n, (single i j (1 : R)) ⊗ₖ (single i j (1 : R))ᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kroneckerComm_apply, Matrix.sum_apply, kroneckerMap_apply, transpose_apply,
    single_apply]
  rw [Finset.sum_eq_single a
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp_all)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single b
    (fun j _ hj ↦ by split_ifs <;> simp_all)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  split_ifs <;> simp_all

/-- **Vectorized bilinear diagonal extraction**: multiplying `(Bᵀ ⊙ₖᵣ Aᵀ)ᵀ` on the right by `X.vec`
extracts the diagonal of `A * X * Bᵀ`. -/
theorem transpose_khatriRao_mulVec_vec [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix k m R) (B : Matrix k n R) (X : Matrix m n R) :
    (Bᵀ ⊙ₖᵣ Aᵀ)ᵀ *ᵥ X.vec = (A * X * Bᵀ).diag := by
  ext c
  simp only [mulVec, dotProduct, transpose_apply, khatriRao_apply, vec, diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- A Kronecker product `Aᵀ ⊗ₖ Bᵀ` is canonically a Khatri–Rao product over product column indices.
-/
theorem kronecker_transpose_eq_khatriRao {m₁ n₁ m₂ n₂ : Type*} [Mul R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    Aᵀ ⊗ₖ Bᵀ = (Aᵀ.submatrix id Prod.fst) ⊙ₖᵣ (Bᵀ.submatrix id Prod.snd) := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rfl

end KhatriRaoIdentities

section Witnesses

/-- Concrete `Fin 2` non-vacuity and commutation witness for `Matrix.khatriRao`. -/
theorem khatriRao_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 5 else 6) else (if j = 0 then 7 else 8)
    ((A ⊙ₖᵣ B) (0, 1) 1 = 16) ∧
      (kroneckerComm ℤ (Fin 2) (Fin 2) * (A ⊙ₖᵣ B) = B ⊙ₖᵣ A) ∧
      (A ⊙ₖᵣ B ≠ B ⊙ₖᵣ A) := by
  intro A B
  refine ⟨by decide, kroneckerComm_mul_khatriRao A B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h (0, 1)) 0
  revert h01
  decide

end Witnesses

end Matrix
