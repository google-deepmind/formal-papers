module

public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# The Einstein Tensor Product, Matrix Flattening, Frobenius Geometry, and Stacked Mode Calculus

This module develops the canonical algebraic, Frobenius-geometric, and stacked-mode calculus of
the **Einstein tensor product** inside `namespace PaperLib.Matrix`, built directly on `Mathlib` and
`PaperLib.LinearAlgebra.TensorProduct.{OuterProduct,ModeProduct,Rank}`.

An order-$(N + M)$ tensor over a scalar type `R` partitioned into $N$ row modes
`I : Fin N → ℕ` and $M$ column modes `J : Fin M → ℕ` is represented directly as
`EinsteinTensor I J R := Matrix (MultiIdx I) (MultiIdx J) R`, where
`MultiIdx I := (k : Fin N) → Fin (I k)`. Under column-major flattening `Matrix.colMajorEquiv`,
`PaperLib.Matrix.einsteinMatrixEquiv` and `PaperLib.Matrix.einsteinRingEquiv` identify Einstein
tensor operations with ordinary matrix algebra while preserving multi-index structure.

## Main declarations

* `PaperLib.Matrix.MultiIdx`, `PaperLib.Matrix.EinsteinTensor`, `PaperLib.Matrix.concatDim`,
  `PaperLib.Matrix.splitMultiIdxEquiv`, `PaperLib.Matrix.unfoldEinsteinEquiv`,
  `PaperLib.Matrix.einsteinMatrixEquiv`, `PaperLib.Matrix.einsteinRingEquiv`:
  canonical multi-index carriers, dimension concatenation, multi-index splitting, and linear/ring
  flattening equivalences.
* `PaperLib.Matrix.einsteinMul`, `PaperLib.Matrix.einsteinMulVec`,
  `PaperLib.Matrix.einsteinTranspose`, `PaperLib.Matrix.IsEinsteinDiag`,
  `PaperLib.Matrix.einsteinOne`, `PaperLib.Matrix.IsEinsteinInvertible`,
  `PaperLib.Matrix.einsteinInv`, `PaperLib.Matrix.einsteinTrace`,
  `PaperLib.Matrix.einsteinInner`, `PaperLib.Matrix.einsteinFrobNorm`: the Einstein product,
  tensor–tensor contraction, transpose, diagonal predicate, identity tensor, invertibility and
  inverse, trace, Frobenius inner product, and Frobenius norm with full flattening and adjointness
  laws.
* `PaperLib.Matrix.modeRestUpdateEquiv`, `PaperLib.Matrix.modeUnfold_modeProd`,
  `PaperLib.Matrix.eq_modeProd_iff_modeUnfold`:
  the $n$-mode matricization identity $\mathcal{C} = \mathcal{A} \times_n B \iff
  \mathcal{C}_{(n)} = B \mathcal{A}_{(n)}$.
* `PaperLib.Matrix.snocDim`, `PaperLib.Matrix.snocMultiIdxEquiv`,
  `PaperLib.Matrix.tensorStack`, `PaperLib.Matrix.tensorStackEquiv`,
  `PaperLib.Matrix.tensorStackSlice`, `PaperLib.Matrix.modeProdLast`,
  `PaperLib.Matrix.einsteinMulStack`, `PaperLib.Matrix.tensorVecOuter`,
  `PaperLib.Matrix.isOrthonormalCols_iff_frobeniusInner`,
  `PaperLib.Matrix.frobeniusInner_mulVec_of_isOrthonormalCols`,
  `PaperLib.Matrix.frobeniusNorm_mulVec_of_isOrthonormalCols`,
  `PaperLib.Matrix.einsteinMul_transpose_tensorStack_eq_one_iff`: stacked tensors, last-mode
  products, Einstein-product / mode-product associativity, tensor–vector outer products, and
  orthonormal tensor-stack isometries.
* `PaperLib.Matrix.exists_isEinsteinDiag_and_not_fin_two`,
  `PaperLib.Matrix.exists_isEinsteinInvertible_and_not_fin_two`,
  `PaperLib.Matrix.exists_einsteinMul_noncomm_fin_two`: concrete order-$(2, 1)$ and $(2, 2)$
  non-vacuity and sharpness witnesses.

## References

* Anas El Hachimi, Khalide Jbilou, Mustapha Hached, Ahmed Ratnani, *Tensor Golub Kahan based on
  Einstein product*, arXiv:2311.03109 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Canonical Carriers and Flattening Equivalences -/

section Carriers

/-- Multi-index type `(k : Fin N) → Fin (I k)` for an `N`-mode dimension profile `I : Fin N → ℕ`.
-/
abbrev MultiIdx {N : ℕ} (I : Fin N → ℕ) := (k : Fin N) → Fin (I k)

/-- An order-`(N + M)` coordinate tensor over `R` partitioned into `N` row modes `I` and `M` column
modes `J`, represented directly as `Matrix (MultiIdx I) (MultiIdx J) R`. -/
abbrev EinsteinTensor {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ) (R : Type*) :=
  Matrix (MultiIdx I) (MultiIdx J) R

section Split
variable {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ)

/-- Concatenation `Fin.append I J` of an `N`-mode dimension profile `I` and an `M`-mode dimension
profile `J` into an `(N + M)`-mode profile. -/
abbrev concatDim : Fin (N + M) → ℕ := Fin.append I J

/-- Definitional expansion of `Matrix.concatDim`. -/
theorem concatDim_def : concatDim I J = Fin.append I J := by rfl

@[grind =] theorem concatDim_castAdd (k : Fin N) :
    concatDim I J (Fin.castAdd M k) = I k := Fin.append_left I J k

@[grind =] theorem concatDim_natAdd (k : Fin M) :
    concatDim I J (Fin.natAdd N k) = J k := Fin.append_right I J k

/-- Canonical bijection splitting a concatenated multi-index `MultiIdx (concatDim I J)` into its
left `N`-mode part `MultiIdx I` and right `M`-mode part `MultiIdx J`. -/
def splitMultiIdxEquiv : MultiIdx (concatDim I J) ≃ MultiIdx I × MultiIdx J where
  toFun idx :=
    (fun k ↦ Fin.cast (concatDim_castAdd I J k) (idx (Fin.castAdd M k)),
      fun k ↦ Fin.cast (concatDim_natAdd I J k) (idx (Fin.natAdd N k)))
  invFun p := Fin.addCases (motive := fun k ↦ Fin (concatDim I J k))
    (fun k ↦ Fin.cast (concatDim_castAdd I J k).symm (p.1 k))
    (fun k ↦ Fin.cast (concatDim_natAdd I J k).symm (p.2 k))
  left_inv idx := by
    funext k
    refine Fin.addCases (motive := fun k ↦
      Fin.addCases (motive := fun k ↦ Fin (concatDim I J k))
        (fun a ↦ Fin.cast (concatDim_castAdd I J a).symm
          (Fin.cast (concatDim_castAdd I J a) (idx (Fin.castAdd M a))))
        (fun b ↦ Fin.cast (concatDim_natAdd I J b).symm
          (Fin.cast (concatDim_natAdd I J b) (idx (Fin.natAdd N b)))) k = idx k)
      (fun a ↦ by simp) (fun b ↦ by simp) k
  right_inv p := by rcases p with ⟨i, j⟩; ext k <;> simp

/-- Definitional expansion of `Matrix.splitMultiIdxEquiv`. -/
theorem splitMultiIdxEquiv_def (idx : MultiIdx (concatDim I J)) :
    splitMultiIdxEquiv I J idx =
      (fun k ↦ Fin.cast (concatDim_castAdd I J k) (idx (Fin.castAdd M k)),
        fun k ↦ Fin.cast (concatDim_natAdd I J k) (idx (Fin.natAdd N k))) := by rfl

@[simp, grind =] theorem splitMultiIdxEquiv_fst (idx : MultiIdx (concatDim I J)) (k : Fin N) :
    (splitMultiIdxEquiv I J idx).1 k = Fin.cast (concatDim_castAdd I J k) (idx (Fin.castAdd M k)) :=
  by rfl

@[simp, grind =] theorem splitMultiIdxEquiv_snd (idx : MultiIdx (concatDim I J)) (k : Fin M) :
    (splitMultiIdxEquiv I J idx).2 k = Fin.cast (concatDim_natAdd I J k) (idx (Fin.natAdd N k)) :=
  by rfl

@[simp, grind =] theorem splitMultiIdxEquiv_symm_castAdd (p : MultiIdx I × MultiIdx J) (k : Fin N) :
    (splitMultiIdxEquiv I J).symm p (Fin.castAdd M k) =
      Fin.cast (concatDim_castAdd I J k).symm (p.1 k) := by simp [splitMultiIdxEquiv]

@[simp, grind =] theorem splitMultiIdxEquiv_symm_natAdd (p : MultiIdx I × MultiIdx J) (k : Fin M) :
    (splitMultiIdxEquiv I J).symm p (Fin.natAdd N k) =
      Fin.cast (concatDim_natAdd I J k).symm (p.2 k) := by simp [splitMultiIdxEquiv]

end Split

section Flattening

/-- Canonical `R`-linear equivalence identifying flat `(N + M)`-mode coordinate tensors
`MultiIdx (concatDim I J) → R` with partitioned tensors `EinsteinTensor I J R`. -/
def unfoldEinsteinEquiv (R : Type*) [Semiring R] {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ) :
    (MultiIdx (concatDim I J) → R) ≃ₗ[R] EinsteinTensor I J R where
  toFun A := Matrix.of fun i j ↦ A ((splitMultiIdxEquiv I J).symm (i, j))
  invFun B idx := B (splitMultiIdxEquiv I J idx).1 (splitMultiIdxEquiv I J idx).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext idx; simp
  right_inv B := by ext i j; simp

/-- Definitional expansion of `Matrix.unfoldEinsteinEquiv`. -/
theorem unfoldEinsteinEquiv_def (R : Type*) [Semiring R] {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ)
    (A : MultiIdx (concatDim I J) → R) :
    unfoldEinsteinEquiv R I J A =
      Matrix.of fun i j ↦ A ((splitMultiIdxEquiv I J).symm (i, j)) := by rfl

@[simp, grind =] theorem unfoldEinsteinEquiv_apply {R : Type*} [Semiring R] {N M : ℕ}
    (I : Fin N → ℕ) (J : Fin M → ℕ) (A : MultiIdx (concatDim I J) → R)
    (i : MultiIdx I) (j : MultiIdx J) :
    unfoldEinsteinEquiv R I J A i j = A ((splitMultiIdxEquiv I J).symm (i, j)) := by rfl

@[simp, grind =] theorem unfoldEinsteinEquiv_symm_apply {R : Type*} [Semiring R] {N M : ℕ}
    (I : Fin N → ℕ) (J : Fin M → ℕ) (B : EinsteinTensor I J R) (idx : MultiIdx (concatDim I J)) :
    (unfoldEinsteinEquiv R I J).symm B idx =
      B (splitMultiIdxEquiv I J idx).1 (splitMultiIdxEquiv I J idx).2 := by rfl

/-- Column-major matrix flattening `R`-linear equivalence mapping `EinsteinTensor I J R` to
`Matrix (Fin (∏ k, I k)) (Fin (∏ k, J k)) R` via `Matrix.colMajorEquiv`. -/
def einsteinMatrixEquiv (R : Type*) [Semiring R] {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ) :
    EinsteinTensor I J R ≃ₗ[R] Matrix (Fin (∏ k, I k)) (Fin (∏ k, J k)) R :=
  Matrix.reindexLinearEquiv R R (colMajorEquiv I) (colMajorEquiv J)

/-- Definitional expansion of `Matrix.einsteinMatrixEquiv`. -/
theorem einsteinMatrixEquiv_def (R : Type*) [Semiring R] {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ)
    (A : EinsteinTensor I J R) :
    einsteinMatrixEquiv R I J A = A.submatrix (colMajorEquiv I).symm (colMajorEquiv J).symm := by
  rfl

@[simp, grind =] theorem einsteinMatrixEquiv_apply {R : Type*} [Semiring R] {N M : ℕ}
    (I : Fin N → ℕ) (J : Fin M → ℕ) (A : EinsteinTensor I J R)
    (p : Fin (∏ k, I k)) (q : Fin (∏ k, J k)) :
    einsteinMatrixEquiv R I J A p q = A ((colMajorEquiv I).symm p) ((colMajorEquiv J).symm q) :=
  by rfl

@[simp, grind =] theorem einsteinMatrixEquiv_symm_apply {R : Type*} [Semiring R] {N M : ℕ}
    (I : Fin N → ℕ) (J : Fin M → ℕ) (B : Matrix (Fin (∏ k, I k)) (Fin (∏ k, J k)) R)
    (i : MultiIdx I) (j : MultiIdx J) :
    (einsteinMatrixEquiv R I J).symm B i j = B (colMajorEquiv I i) (colMajorEquiv J j) := by rfl

/-- Column-major ring isomorphism identifying square Einstein tensors `EinsteinTensor I I R` with
`Matrix (Fin (∏ k, I k)) (Fin (∏ k, I k)) R`, preserving `0`, `1`, `+`, and `*`. -/
def einsteinRingEquiv (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    EinsteinTensor I I R ≃+* Matrix (Fin (∏ k, I k)) (Fin (∏ k, I k)) R :=
  Matrix.reindexRingEquiv R (colMajorEquiv I)

/-- Definitional expansion of `Matrix.einsteinRingEquiv`. -/
theorem einsteinRingEquiv_def (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinTensor I I R) :
    einsteinRingEquiv R I A = einsteinMatrixEquiv R I I A := by rfl

@[simp, grind =] theorem einsteinRingEquiv_apply {R : Type*} [Semiring R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinTensor I I R) (p q : Fin (∏ k, I k)) :
    einsteinRingEquiv R I A p q = A ((colMajorEquiv I).symm p) ((colMajorEquiv I).symm q) := by rfl

@[simp, grind =] theorem einsteinRingEquiv_symm_apply {R : Type*} [Semiring R] {N : ℕ}
    (I : Fin N → ℕ) (B : Matrix (Fin (∏ k, I k)) (Fin (∏ k, I k)) R) (i j : MultiIdx I) :
    (einsteinRingEquiv R I).symm B i j = B (colMajorEquiv I i) (colMajorEquiv I j) := by rfl

end Flattening

end Carriers

/-! ### 2. Einstein Product, Transpose, Diagonal, Identity, Invertibility, Trace, and Frobenius -/

section EinsteinAlgebra

section SemiringOps
variable {R : Type*} [Semiring R] {N K M L : ℕ}
  {I : Fin N → ℕ} {P : Fin K → ℕ} {J : Fin M → ℕ} {Q : Fin L → ℕ}

/-- The Einstein tensor product `A *_K B` contracting the trailing `K` modes `P` of
`A : EinsteinTensor I P R` against the leading `K` modes `P` of `B : EinsteinTensor P J R`. -/
def einsteinMul (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) : EinsteinTensor I J R :=
  A * B

/-- Definitional expansion of `Matrix.einsteinMul`. -/
theorem einsteinMul_def (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinMul A B = A * B := by rfl

@[simp, grind =] theorem einsteinMul_apply (A : EinsteinTensor I P R) (B : EinsteinTensor P J R)
    (i : MultiIdx I) (j : MultiIdx J) :
    einsteinMul A B i j = ∑ k : MultiIdx P, A i k * B k j := by rfl

/-- Associativity of `Matrix.einsteinMul`. -/
theorem einsteinMul_assoc (A : EinsteinTensor I P R) (B : EinsteinTensor P J R)
    (C : EinsteinTensor J Q R) :
    einsteinMul (einsteinMul A B) C = einsteinMul A (einsteinMul B C) := Matrix.mul_assoc A B C

theorem einsteinMul_add (A : EinsteinTensor I P R) (B₁ B₂ : EinsteinTensor P J R) :
    einsteinMul A (B₁ + B₂) = einsteinMul A B₁ + einsteinMul A B₂ := Matrix.mul_add A B₁ B₂

theorem add_einsteinMul (A₁ A₂ : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinMul (A₁ + A₂) B = einsteinMul A₁ B + einsteinMul A₂ B := Matrix.add_mul A₁ A₂ B

@[simp, grind =] theorem einsteinMul_zero (A : EinsteinTensor I P R) :
    einsteinMul A (0 : EinsteinTensor P J R) = 0 := Matrix.mul_zero A

@[simp, grind =] theorem zero_einsteinMul (B : EinsteinTensor P J R) :
    einsteinMul (0 : EinsteinTensor I P R) B = 0 := Matrix.zero_mul B

theorem smul_einsteinMul (c : R) (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinMul (c • A) B = c • einsteinMul A B := Matrix.smul_mul c A B

theorem einsteinMul_smul {S : Type*} [CommSemiring S] (c : S)
    (A : EinsteinTensor I P S) (B : EinsteinTensor P J S) :
    einsteinMul A (c • B) = c • einsteinMul A B := Matrix.mul_smul A c B

/-- Column-major flattening intertwines `Matrix.einsteinMul` with ordinary matrix multiplication. -/
theorem einsteinMatrixEquiv_einsteinMul (A : EinsteinTensor I P R) (B : EinsteinTensor P J R) :
    einsteinMatrixEquiv R I J (einsteinMul A B) =
      einsteinMatrixEquiv R I P A * einsteinMatrixEquiv R P J B := by
  rw [einsteinMatrixEquiv_def, einsteinMatrixEquiv_def, einsteinMatrixEquiv_def, einsteinMul_def]
  exact (Matrix.submatrix_mul_equiv A B (colMajorEquiv I).symm (colMajorEquiv P).symm
    (colMajorEquiv J).symm).symm

/-- Einstein tensor–tensor contraction `A *_M x` acting on a coordinate tensor `x : MultiIdx J → R`
to produce `MultiIdx I → R`. -/
def einsteinMulVec (A : EinsteinTensor I J R) (x : MultiIdx J → R) : MultiIdx I → R := A *ᵥ x

/-- Definitional expansion of `Matrix.einsteinMulVec`. -/
theorem einsteinMulVec_def (A : EinsteinTensor I J R) (x : MultiIdx J → R) :
    einsteinMulVec A x = A *ᵥ x := by rfl

@[simp, grind =] theorem einsteinMulVec_apply (A : EinsteinTensor I J R) (x : MultiIdx J → R)
    (i : MultiIdx I) : einsteinMulVec A x i = ∑ j : MultiIdx J, A i j * x j := by rfl

theorem einsteinMulVec_add (A : EinsteinTensor I J R) (x y : MultiIdx J → R) :
    einsteinMulVec A (x + y) = einsteinMulVec A x + einsteinMulVec A y := Matrix.mulVec_add A x y

theorem einsteinMulVec_smul {S : Type*} [CommSemiring S] (A : EinsteinTensor I J S) (c : S)
    (x : MultiIdx J → S) : einsteinMulVec A (c • x) = c • einsteinMulVec A x :=
  Matrix.mulVec_smul A c x

@[simp, grind =] theorem einsteinMulVec_zero (A : EinsteinTensor I J R) :
    einsteinMulVec A 0 = 0 := Matrix.mulVec_zero A

theorem add_einsteinMulVec (A B : EinsteinTensor I J R) (x : MultiIdx J → R) :
    einsteinMulVec (A + B) x = einsteinMulVec A x + einsteinMulVec B x := Matrix.add_mulVec A B x

theorem smul_einsteinMulVec (c : R) (A : EinsteinTensor I J R) (x : MultiIdx J → R) :
    einsteinMulVec (c • A) x = c • einsteinMulVec A x := Matrix.smul_mulVec c A x

@[simp, grind =] theorem zero_einsteinMulVec (x : MultiIdx J → R) :
    einsteinMulVec (0 : EinsteinTensor I J R) x = 0 := Matrix.zero_mulVec x

/-- Compatibility of `Matrix.einsteinMulVec` with `Matrix.einsteinMul`. -/
theorem einsteinMulVec_einsteinMul (A : EinsteinTensor I P R) (B : EinsteinTensor P J R)
    (x : MultiIdx J → R) :
    einsteinMulVec (einsteinMul A B) x = einsteinMulVec A (einsteinMulVec B x) :=
  (Matrix.mulVec_mulVec x A B).symm

/-- Column-major vectorization intertwines `Matrix.einsteinMulVec` with flattened `mulVec`. -/
theorem colMajorVecEquiv_einsteinMulVec (A : EinsteinTensor I J R) (x : MultiIdx J → R) :
    colMajorVecEquiv R I (einsteinMulVec A x) =
      einsteinMatrixEquiv R I J A *ᵥ colMajorVecEquiv R J x := by
  ext p
  simp only [colMajorVecEquiv_apply, einsteinMulVec_apply, mulVec, dotProduct,
    einsteinMatrixEquiv_apply]
  exact ((colMajorEquiv J).symm.sum_comp (fun j ↦ A ((colMajorEquiv I).symm p) j * x j)).symm

end SemiringOps

section TransposeDiagOne
variable {R : Type*} {N K M : ℕ} {I : Fin N → ℕ} {P : Fin K → ℕ} {J : Fin M → ℕ}

/-- The Einstein transpose `Aᵀ` exchanging the `N` row modes `I` and `M` column modes `J`. -/
def einsteinTranspose (A : EinsteinTensor I J R) : EinsteinTensor J I R := Aᵀ

/-- Definitional expansion of `Matrix.einsteinTranspose`. -/
theorem einsteinTranspose_def (A : EinsteinTensor I J R) : einsteinTranspose A = Aᵀ := by rfl

@[simp, grind =] theorem einsteinTranspose_apply (A : EinsteinTensor I J R)
    (j : MultiIdx J) (i : MultiIdx I) : einsteinTranspose A j i = A i j := by rfl

@[simp, grind =] theorem einsteinTranspose_einsteinTranspose (A : EinsteinTensor I J R) :
    einsteinTranspose (einsteinTranspose A) = A := Matrix.transpose_transpose A

theorem einsteinTranspose_add [Add R] (A B : EinsteinTensor I J R) :
    einsteinTranspose (A + B) = einsteinTranspose A + einsteinTranspose B :=
  Matrix.transpose_add A B

theorem einsteinTranspose_smul {S : Type*} [SMul S R] (c : S) (A : EinsteinTensor I J R) :
    einsteinTranspose (c • A) = c • einsteinTranspose A := Matrix.transpose_smul c A

@[simp, grind =] theorem einsteinTranspose_zero [Zero R] :
    einsteinTranspose (0 : EinsteinTensor I J R) = 0 := Matrix.transpose_zero

/-- Column-major flattening intertwines `Matrix.einsteinTranspose` with matrix transposition. -/
theorem einsteinMatrixEquiv_einsteinTranspose [Semiring R] (A : EinsteinTensor I J R) :
    einsteinMatrixEquiv R J I (einsteinTranspose A) = (einsteinMatrixEquiv R I J A)ᵀ := by rfl

/-- Over a commutative semiring, `Matrix.einsteinTranspose` reverses `Matrix.einsteinMul`:
`(A *_K B)ᵀ = Bᵀ *_K Aᵀ`. -/
theorem einsteinTranspose_einsteinMul [CommSemiring R] (A : EinsteinTensor I P R)
    (B : EinsteinTensor P J R) :
    einsteinTranspose (einsteinMul A B) =
      einsteinMul (einsteinTranspose B) (einsteinTranspose A) := Matrix.transpose_mul A B

/-- An Einstein tensor `D : EinsteinTensor I J R` is *diagonal* if `D i j = 0` whenever some common
leading mode `k < min N M` has `(i k : ℕ) ≠ (j k : ℕ)`. -/
def IsEinsteinDiag [Zero R] (D : EinsteinTensor I J R) : Prop :=
  ∀ (i : MultiIdx I) (j : MultiIdx J),
    (∃ k : Fin (min N M),
      (i ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left N M)⟩ : ℕ) ≠
        (j ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right N M)⟩ : ℕ)) → D i j = 0

/-- Definitional expansion of `Matrix.IsEinsteinDiag`. -/
theorem isEinsteinDiag_def [Zero R] (D : EinsteinTensor I J R) :
    IsEinsteinDiag D ↔ ∀ (i : MultiIdx I) (j : MultiIdx J),
      (∃ k : Fin (min N M),
        (i ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left N M)⟩ : ℕ) ≠
          (j ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right N M)⟩ : ℕ)) → D i j = 0 := Iff.rfl

@[grind =] theorem isEinsteinDiag_iff [Zero R] {D : EinsteinTensor I J R} :
    IsEinsteinDiag D ↔ ∀ (i : MultiIdx I) (j : MultiIdx J),
      (∃ k : Fin (min N M),
        (i ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left N M)⟩ : ℕ) ≠
          (j ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right N M)⟩ : ℕ)) → D i j = 0 := Iff.rfl

theorem isEinsteinDiag_zero [Zero R] : IsEinsteinDiag (0 : EinsteinTensor I J R) := fun _ _ _ ↦ rfl

/-- `Matrix.IsEinsteinDiag` is preserved by `Matrix.einsteinTranspose`. -/
theorem IsEinsteinDiag.transpose [Zero R] {D : EinsteinTensor I J R} (hD : IsEinsteinDiag D) :
    IsEinsteinDiag (einsteinTranspose D) := fun j i ⟨k, hk⟩ ↦
  hD i j ⟨⟨k.val, lt_of_lt_of_le k.isLt (by rw [min_comm])⟩, Ne.symm hk⟩

/-- For a square tensor `D : EinsteinTensor I I R`, `Matrix.IsEinsteinDiag D` is equivalent to
vanishing off the diagonal `i = j`. -/
theorem isEinsteinDiag_iff_eq_zero_of_ne [Zero R] {D : EinsteinTensor I I R} :
    IsEinsteinDiag D ↔ ∀ i j : MultiIdx I, i ≠ j → D i j = 0 := by
  constructor
  · intro hD i j hij
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    exact hD i j ⟨⟨k.val, by simp⟩, fun hval ↦ hk (Fin.ext hval)⟩
  · intro hD i j ⟨k, hk⟩
    exact hD i j fun heq ↦ hk
      (congr_arg Fin.val (congr_fun heq ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left N N)⟩))

/-- The square Einstein identity tensor `I_N : EinsteinTensor I I R`, defined as `1`. -/
def einsteinOne [Zero R] [One R] (I : Fin N → ℕ) : EinsteinTensor I I R := 1

/-- Definitional expansion of `Matrix.einsteinOne`. -/
theorem einsteinOne_def [Zero R] [One R] (I : Fin N → ℕ) : einsteinOne (R := R) I = 1 := by rfl

@[simp, grind =] theorem einsteinOne_apply [Zero R] [One R] (I : Fin N → ℕ) (i j : MultiIdx I) :
    einsteinOne (R := R) I i j = if i = j then 1 else 0 := by simp [einsteinOne, Matrix.one_apply]

theorem isEinsteinDiag_einsteinOne [Zero R] [One R] (I : Fin N → ℕ) :
    IsEinsteinDiag (einsteinOne (R := R) I) :=
  isEinsteinDiag_iff_eq_zero_of_ne.mpr fun _ _ hij ↦ by simp [hij]

@[simp, grind =] theorem einsteinMul_einsteinOne [Semiring R] (A : EinsteinTensor I J R) :
    einsteinMul A (einsteinOne J) = A := Matrix.mul_one A

@[simp, grind =] theorem einsteinOne_einsteinMul [Semiring R] (A : EinsteinTensor I J R) :
    einsteinMul (einsteinOne I) A = A := Matrix.one_mul A

@[simp, grind =] theorem einsteinTranspose_einsteinOne [Zero R] [One R] (I : Fin N → ℕ) :
    einsteinTranspose (einsteinOne (R := R) I) = einsteinOne I := Matrix.transpose_one

@[simp, grind =] theorem einsteinMulVec_einsteinOne [Semiring R] (x : MultiIdx I → R) :
    einsteinMulVec (einsteinOne I) x = x := Matrix.one_mulVec x

@[simp, grind =] theorem einsteinMatrixEquiv_einsteinOne [Semiring R] (I : Fin N → ℕ) :
    einsteinMatrixEquiv R I I (einsteinOne I) = 1 := (einsteinRingEquiv R I).map_one

end TransposeDiagOne

section Invertibility
variable {N : ℕ} {I : Fin N → ℕ}

/-- A square Einstein tensor `A : EinsteinTensor I I R` is *Einstein-invertible* if there exists a
two-sided Einstein inverse `X` satisfying `A *_N X = I_N` and `X *_N A = I_N`. -/
def IsEinsteinInvertible {R : Type*} [Semiring R] (A : EinsteinTensor I I R) : Prop :=
  ∃ X : EinsteinTensor I I R, einsteinMul A X = einsteinOne I ∧ einsteinMul X A = einsteinOne I

/-- Definitional expansion of `Matrix.IsEinsteinInvertible`. -/
theorem isEinsteinInvertible_def {R : Type*} [Semiring R] (A : EinsteinTensor I I R) :
    IsEinsteinInvertible A ↔ ∃ X : EinsteinTensor I I R,
      einsteinMul A X = einsteinOne I ∧ einsteinMul X A = einsteinOne I := Iff.rfl

/-- `Matrix.IsEinsteinInvertible A` is equivalent to `IsUnit A` in the matrix semiring. -/
theorem isEinsteinInvertible_iff_isUnit {R : Type*} [Semiring R] (A : EinsteinTensor I I R) :
    IsEinsteinInvertible A ↔ IsUnit A :=
  ⟨fun ⟨X, hAX, hXA⟩ ↦ ⟨⟨A, X, hAX, hXA⟩, rfl⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩⟩

/-- Uniqueness of the two-sided Einstein inverse of a square tensor `A`. -/
theorem IsEinsteinInvertible.unique_inv {R : Type*} [Semiring R] {A X Y : EinsteinTensor I I R}
    (hAX : einsteinMul A X = einsteinOne I) (hYA : einsteinMul Y A = einsteinOne I) :
    X = Y := by
  calc X = einsteinMul (einsteinOne I) X := (einsteinOne_einsteinMul X).symm
    _ = einsteinMul (einsteinMul Y A) X := by rw [hYA]
    _ = einsteinMul Y (einsteinMul A X) := einsteinMul_assoc Y A X
    _ = einsteinMul Y (einsteinOne I) := by rw [hAX]
    _ = Y := einsteinMul_einsteinOne Y

/-- A square tensor `A` is Einstein-invertible if and only if its column-major flattening
`Matrix.einsteinMatrixEquiv R I I A` is a unit. -/
theorem isEinsteinInvertible_iff_einsteinMatrixEquiv {R : Type*} [Semiring R]
    (A : EinsteinTensor I I R) :
    IsEinsteinInvertible A ↔ IsUnit (einsteinMatrixEquiv R I I A) := by
  rw [isEinsteinInvertible_iff_isUnit, ← einsteinRingEquiv_def]
  exact (MulEquiv.isUnit_map (einsteinRingEquiv R I).toMulEquiv).symm

/-- The nonsingular Einstein inverse `A⁻¹` of a square Einstein tensor over a commutative ring `R`
(defaulting to `0` when `det A` is not a unit, following `Matrix.inv`). -/
noncomputable def einsteinInv {R : Type*} [CommRing R] (A : EinsteinTensor I I R) :
    EinsteinTensor I I R := A⁻¹

/-- Definitional expansion of `Matrix.einsteinInv`. -/
theorem einsteinInv_def {R : Type*} [CommRing R] (A : EinsteinTensor I I R) :
    einsteinInv A = A⁻¹ := by rfl

/-- Right inverse identity `A *_N A⁻¹ = I_N` for an Einstein-invertible tensor over a commutative
ring. -/
theorem IsEinsteinInvertible.einsteinMul_einsteinInv {R : Type*} [CommRing R]
    {A : EinsteinTensor I I R} (hA : IsEinsteinInvertible A) :
    einsteinMul A (einsteinInv A) = einsteinOne I :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp
    ((isEinsteinInvertible_iff_isUnit A).mp hA))

/-- Left inverse identity `A⁻¹ *_N A = I_N` for an Einstein-invertible tensor over a commutative
ring. -/
theorem IsEinsteinInvertible.einsteinInv_einsteinMul {R : Type*} [CommRing R]
    {A : EinsteinTensor I I R} (hA : IsEinsteinInvertible A) :
    einsteinMul (einsteinInv A) A = einsteinOne I :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp
    ((isEinsteinInvertible_iff_isUnit A).mp hA))

/-- Column-major flattening intertwines `Matrix.einsteinInv` with `Matrix.inv`. -/
theorem einsteinMatrixEquiv_einsteinInv {R : Type*} [CommRing R] (A : EinsteinTensor I I R) :
    einsteinMatrixEquiv R I I (einsteinInv A) = (einsteinMatrixEquiv R I I A)⁻¹ := by
  rw [einsteinMatrixEquiv_def, einsteinMatrixEquiv_def, einsteinInv_def,
    Matrix.inv_submatrix_equiv]

end Invertibility

section Trace
variable {R : Type*} {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- The Einstein trace `∑ i : MultiIdx I, A i i` of a square tensor `A : EinsteinTensor I I R`. -/
def einsteinTrace [AddCommMonoid R] (A : EinsteinTensor I I R) : R := Matrix.trace A

/-- Definitional expansion of `Matrix.einsteinTrace`. -/
theorem einsteinTrace_def [AddCommMonoid R] (A : EinsteinTensor I I R) :
    einsteinTrace A = Matrix.trace A := by rfl

theorem einsteinTrace_eq_sum [AddCommMonoid R] (A : EinsteinTensor I I R) :
    einsteinTrace A = ∑ i : MultiIdx I, A i i := by rfl

@[simp, grind =] theorem einsteinTrace_zero [AddCommMonoid R] :
    einsteinTrace (0 : EinsteinTensor I I R) = 0 := Matrix.trace_zero _ _

theorem einsteinTrace_add [AddCommMonoid R] (A B : EinsteinTensor I I R) :
    einsteinTrace (A + B) = einsteinTrace A + einsteinTrace B := Matrix.trace_add A B

theorem einsteinTrace_smul {S : Type*} [Monoid S] [AddCommMonoid R] [DistribMulAction S R]
    (c : S) (A : EinsteinTensor I I R) :
    einsteinTrace (c • A) = c • einsteinTrace A := Matrix.trace_smul c A

@[simp, grind =] theorem einsteinTrace_einsteinTranspose [AddCommMonoid R]
    (A : EinsteinTensor I I R) : einsteinTrace (einsteinTranspose A) = einsteinTrace A :=
  Matrix.trace_transpose A

/-- Cyclicity of `Matrix.einsteinTrace` for rectangular Einstein products over a commutative
semiring: `tr(A *_M B) = tr(B *_N A)`. -/
theorem einsteinTrace_einsteinMul_comm [CommSemiring R] (A : EinsteinTensor I J R)
    (B : EinsteinTensor J I R) :
    einsteinTrace (einsteinMul A B) = einsteinTrace (einsteinMul B A) := Matrix.trace_mul_comm A B

/-- Column-major flattening preserves the trace. -/
theorem einsteinTrace_eq_trace_einsteinMatrixEquiv [Semiring R] (A : EinsteinTensor I I R) :
    einsteinTrace A = Matrix.trace (einsteinMatrixEquiv R I I A) := by
  simp only [einsteinTrace_eq_sum, Matrix.trace, Matrix.diag_apply, einsteinMatrixEquiv_apply]
  exact ((colMajorEquiv I).symm.sum_comp (fun i ↦ A i i)).symm

end Trace

section Frobenius
variable {N K M : ℕ} {I : Fin N → ℕ} {P : Fin K → ℕ} {J : Fin M → ℕ}

/-- Real Frobenius inner product `tr(Aᵀ *_N B)` on `EinsteinTensor I J ℝ`. -/
def einsteinInner (A B : EinsteinTensor I J ℝ) : ℝ :=
  einsteinTrace (einsteinMul (einsteinTranspose A) B)

/-- Definitional expansion of `Matrix.einsteinInner`. -/
theorem einsteinInner_def (A B : EinsteinTensor I J ℝ) :
    einsteinInner A B = einsteinTrace (einsteinMul (einsteinTranspose A) B) := by rfl

/-- Coordinate double-sum expansion `einsteinInner A B = ∑ i, ∑ j, A i j * B i j`. -/
theorem einsteinInner_eq_sum (A B : EinsteinTensor I J ℝ) :
    einsteinInner A B = ∑ i : MultiIdx I, ∑ j : MultiIdx J, A i j * B i j := by
  rw [einsteinInner_def, einsteinTrace_eq_sum]
  simp only [einsteinMul_apply, einsteinTranspose_apply]
  exact Finset.sum_comm

/-- Bridge identifying `Matrix.einsteinInner` with `Matrix.frobeniusInner` on flat
`(N + M)`-mode coordinate tensors via `(Matrix.unfoldEinsteinEquiv ℝ I J).symm`. -/
theorem einsteinInner_eq_frobeniusInner (A B : EinsteinTensor I J ℝ) :
    einsteinInner A B =
      frobeniusInner ((unfoldEinsteinEquiv ℝ I J).symm A) ((unfoldEinsteinEquiv ℝ I J).symm B) := by
  rw [einsteinInner_eq_sum, frobeniusInner_def, ← Fintype.sum_prod_type']
  exact ((splitMultiIdxEquiv I J).sum_comp
    (fun p : MultiIdx I × MultiIdx J ↦ A p.1 p.2 * B p.1 p.2)).symm

theorem einsteinInner_comm (A B : EinsteinTensor I J ℝ) :
    einsteinInner A B = einsteinInner B A := by
  rw [einsteinInner_eq_frobeniusInner, einsteinInner_eq_frobeniusInner, frobeniusInner_comm]

theorem einsteinInner_add_left (A₁ A₂ B : EinsteinTensor I J ℝ) :
    einsteinInner (A₁ + A₂) B = einsteinInner A₁ B + einsteinInner A₂ B := by
  rw [einsteinInner_eq_frobeniusInner, map_add, frobeniusInner_add_left,
    ← einsteinInner_eq_frobeniusInner, ← einsteinInner_eq_frobeniusInner]

theorem einsteinInner_add_right (A B₁ B₂ : EinsteinTensor I J ℝ) :
    einsteinInner A (B₁ + B₂) = einsteinInner A B₁ + einsteinInner A B₂ := by
  rw [einsteinInner_eq_frobeniusInner, map_add, frobeniusInner_add_right,
    ← einsteinInner_eq_frobeniusInner, ← einsteinInner_eq_frobeniusInner]

theorem einsteinInner_sub_left (A₁ A₂ B : EinsteinTensor I J ℝ) :
    einsteinInner (A₁ - A₂) B = einsteinInner A₁ B - einsteinInner A₂ B := by
  rw [einsteinInner_eq_frobeniusInner, map_sub, frobeniusInner_sub_left,
    ← einsteinInner_eq_frobeniusInner, ← einsteinInner_eq_frobeniusInner]

theorem einsteinInner_sub_right (A B₁ B₂ : EinsteinTensor I J ℝ) :
    einsteinInner A (B₁ - B₂) = einsteinInner A B₁ - einsteinInner A B₂ := by
  rw [einsteinInner_eq_frobeniusInner, map_sub, frobeniusInner_sub_right,
    ← einsteinInner_eq_frobeniusInner, ← einsteinInner_eq_frobeniusInner]

theorem einsteinInner_smul_left (c : ℝ) (A B : EinsteinTensor I J ℝ) :
    einsteinInner (c • A) B = c * einsteinInner A B := by
  rw [einsteinInner_eq_frobeniusInner, map_smul, frobeniusInner_smul_left,
    ← einsteinInner_eq_frobeniusInner]

theorem einsteinInner_smul_right (c : ℝ) (A B : EinsteinTensor I J ℝ) :
    einsteinInner A (c • B) = c * einsteinInner A B := by
  rw [einsteinInner_eq_frobeniusInner, map_smul, frobeniusInner_smul_right,
    ← einsteinInner_eq_frobeniusInner]

@[simp, grind =] theorem einsteinInner_zero_left (B : EinsteinTensor I J ℝ) :
    einsteinInner 0 B = 0 := by
  rw [einsteinInner_eq_frobeniusInner, map_zero, frobeniusInner_zero_left]

@[simp, grind =] theorem einsteinInner_zero_right (A : EinsteinTensor I J ℝ) :
    einsteinInner A 0 = 0 := by
  rw [einsteinInner_eq_frobeniusInner, map_zero, frobeniusInner_zero_right]

theorem einsteinInner_self_nonneg (A : EinsteinTensor I J ℝ) : 0 ≤ einsteinInner A A := by
  rw [einsteinInner_eq_frobeniusInner]; exact frobeniusInner_self_nonneg _

@[simp, grind =] theorem einsteinInner_self_eq_zero (A : EinsteinTensor I J ℝ) :
    einsteinInner A A = 0 ↔ A = 0 := by
  rw [einsteinInner_eq_frobeniusInner, frobeniusInner_self_eq_zero,
    LinearEquiv.map_eq_zero_iff]

/-- Left adjointness of `Matrix.einsteinMul`: `⟨A *_K B, C⟩ = ⟨B, Aᵀ *_N C⟩`. -/
theorem einsteinInner_einsteinMul_left (A : EinsteinTensor I P ℝ) (B : EinsteinTensor P J ℝ)
    (C : EinsteinTensor I J ℝ) :
    einsteinInner (einsteinMul A B) C = einsteinInner B (einsteinMul (einsteinTranspose A) C) := by
  rw [einsteinInner_def, einsteinInner_def, einsteinTranspose_einsteinMul, einsteinMul_assoc]

/-- Right adjointness of `Matrix.einsteinMul`: `⟨A, B *_K C⟩ = ⟨A *_M Cᵀ, B⟩`. -/
theorem einsteinInner_einsteinMul_right (A : EinsteinTensor I J ℝ) (B : EinsteinTensor I P ℝ)
    (C : EinsteinTensor P J ℝ) :
    einsteinInner A (einsteinMul B C) = einsteinInner (einsteinMul A (einsteinTranspose C)) B := by
  rw [einsteinInner_def, einsteinInner_def, einsteinTranspose_einsteinMul,
    einsteinTranspose_einsteinTranspose, ← einsteinMul_assoc, einsteinTrace_einsteinMul_comm,
    einsteinMul_assoc]

/-- Transpose adjointness of `Matrix.einsteinMulVec` with respect to `Matrix.frobeniusInner`:
`⟨A *_M x, y⟩_F = ⟨x, Aᵀ *_N y⟩_F`. -/
theorem frobeniusInner_einsteinMulVec_left (A : EinsteinTensor I J ℝ) (x : MultiIdx J → ℝ)
    (y : MultiIdx I → ℝ) :
    frobeniusInner (einsteinMulVec A x) y =
      frobeniusInner x (einsteinMulVec (einsteinTranspose A) y) := by
  simp only [frobeniusInner_def, einsteinMulVec_apply, einsteinTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Real Frobenius norm `√⟨A, A⟩` on `EinsteinTensor I J ℝ`. -/
noncomputable def einsteinFrobNorm (A : EinsteinTensor I J ℝ) : ℝ := Real.sqrt (einsteinInner A A)

/-- Definitional expansion of `Matrix.einsteinFrobNorm`. -/
theorem einsteinFrobNorm_def (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm A = Real.sqrt (einsteinInner A A) := by rfl

theorem einsteinFrobNorm_nonneg (A : EinsteinTensor I J ℝ) : 0 ≤ einsteinFrobNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem einsteinFrobNorm_zero :
    einsteinFrobNorm (0 : EinsteinTensor I J ℝ) = 0 := by simp [einsteinFrobNorm_def]

@[simp, grind =] theorem einsteinFrobNorm_eq_zero_iff (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm A = 0 ↔ A = 0 := by
  rw [einsteinFrobNorm_def, Real.sqrt_eq_zero (einsteinInner_self_nonneg A),
    einsteinInner_self_eq_zero]

@[simp, grind =] theorem sq_einsteinFrobNorm (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm A ^ 2 = einsteinInner A A := Real.sq_sqrt (einsteinInner_self_nonneg A)

/-- Bridge identifying `Matrix.einsteinFrobNorm A` with `Matrix.frobeniusNorm` of the unfolded
`(N + M)`-mode coordinate tensor `(Matrix.unfoldEinsteinEquiv ℝ I J).symm A`. -/
theorem einsteinFrobNorm_eq_frobeniusNorm (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm A = frobeniusNorm ((unfoldEinsteinEquiv ℝ I J).symm A) := by
  rw [einsteinFrobNorm_def, frobeniusNorm_def, einsteinInner_eq_frobeniusInner]

theorem einsteinFrobNorm_smul (c : ℝ) (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (c • A) = |c| * einsteinFrobNorm A := by
  rw [einsteinFrobNorm_eq_frobeniusNorm, map_smul, frobeniusNorm_smul,
    ← einsteinFrobNorm_eq_frobeniusNorm]

@[simp, grind =] theorem einsteinFrobNorm_neg (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (-A) = einsteinFrobNorm A := by
  rw [einsteinFrobNorm_eq_frobeniusNorm, map_neg, frobeniusNorm_neg,
    ← einsteinFrobNorm_eq_frobeniusNorm]

@[simp, grind =] theorem einsteinFrobNorm_einsteinTranspose (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (einsteinTranspose A) = einsteinFrobNorm A := by
  rw [einsteinFrobNorm_def, einsteinFrobNorm_def, einsteinInner_def, einsteinInner_def,
    einsteinTranspose_einsteinTranspose, einsteinTrace_einsteinMul_comm]

/-- Triangle inequality for `Matrix.einsteinFrobNorm`. -/
theorem einsteinFrobNorm_add_le (A B : EinsteinTensor I J ℝ) :
    einsteinFrobNorm (A + B) ≤ einsteinFrobNorm A + einsteinFrobNorm B := by
  rw [einsteinFrobNorm_eq_frobeniusNorm, map_add, einsteinFrobNorm_eq_frobeniusNorm,
    einsteinFrobNorm_eq_frobeniusNorm]
  exact frobeniusNorm_add_le _ _

/-- Cauchy–Schwarz inequality `|⟨A, B⟩| ≤ ‖A‖_F ‖B‖_F` for `Matrix.einsteinInner`. -/
theorem abs_einsteinInner_le_mul_einsteinFrobNorm (A B : EinsteinTensor I J ℝ) :
    |einsteinInner A B| ≤ einsteinFrobNorm A * einsteinFrobNorm B := by
  rw [einsteinInner_eq_frobeniusInner, einsteinFrobNorm_eq_frobeniusNorm,
    einsteinFrobNorm_eq_frobeniusNorm]
  exact abs_frobeniusInner_le_mul_frobeniusNorm _ _

/-- Flattened sum-of-squares formula identifying `einsteinFrobNorm A ^ 2` with the sum of squared
entries of `Matrix.einsteinMatrixEquiv ℝ I J A`. -/
theorem einsteinFrobNorm_eq_einsteinMatrixEquiv (A : EinsteinTensor I J ℝ) :
    einsteinFrobNorm A ^ 2 =
      ∑ p : Fin (∏ k, I k), ∑ q : Fin (∏ k, J k), (einsteinMatrixEquiv ℝ I J A p q) ^ 2 := by
  rw [sq_einsteinFrobNorm, einsteinInner_eq_sum]
  rw [← (colMajorEquiv I).symm.sum_comp (fun i ↦ ∑ j : MultiIdx J, A i j * A i j)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← (colMajorEquiv J).symm.sum_comp
    (fun j ↦ A ((colMajorEquiv I).symm p) j * A ((colMajorEquiv I).symm p) j)]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [sq]

end Frobenius

end EinsteinAlgebra

/-! ### 3. n-Mode Matricization Bridge and Stacked Tensor / Mode-Product Calculus -/

section ModeUnfoldBridge
variable {d : ℕ} (n : Fin d → ℕ) (k : Fin d) (m : ℕ)

/-- Equivalence identifying complementary multi-indices after updating mode `k` of `n` to `m` with
the original complementary multi-indices on `{j : Fin d // j ≠ k}`. -/
def modeRestUpdateEquiv :
    ((j : {j : Fin d // j ≠ k}) → Fin (Function.update n k m j)) ≃
      ((j : {j : Fin d // j ≠ k}) → Fin (n j)) where
  toFun r j := Fin.cast (Function.update_of_ne j.property m n) (r j)
  invFun r j := Fin.cast (Function.update_of_ne j.property m n).symm (r j)
  left_inv r := by funext j; simp
  right_inv r := by funext j; simp

/-- Definitional expansion of `Matrix.modeRestUpdateEquiv`. -/
theorem modeRestUpdateEquiv_def
    (r : (j : {j : Fin d // j ≠ k}) → Fin (Function.update n k m j)) (j : {j : Fin d // j ≠ k}) :
    modeRestUpdateEquiv n k m r j = Fin.cast (Function.update_of_ne j.property m n) (r j) := by rfl

@[simp, grind =] theorem modeRestUpdateEquiv_apply
    (r : (j : {j : Fin d // j ≠ k}) → Fin (Function.update n k m j)) (j : {j : Fin d // j ≠ k}) :
    modeRestUpdateEquiv n k m r j = Fin.cast (Function.update_of_ne j.property m n) (r j) := by rfl

@[simp, grind =] theorem modeRestUpdateEquiv_symm_apply
    (r : (j : {j : Fin d // j ≠ k}) → Fin (n j)) (j : {j : Fin d // j ≠ k}) :
    (modeRestUpdateEquiv n k m).symm r j =
        Fin.cast (Function.update_of_ne j.property m n).symm (r j) :=
  by rfl

/-- **Mode-`k` matricization of `Matrix.modeProd`**: reindexing the rows and columns of
`modeUnfold k (modeProd k B A)` along `Function.update_self` and `Matrix.modeRestUpdateEquiv`
yields `B * modeUnfold k A`. -/
theorem modeUnfold_modeProd {R : Type*} [CommSemiring R] {N J : ℕ} {I : Fin N → ℕ} (k : Fin N)
    (B : Matrix (Fin J) (Fin (I k)) R) (A : ((d : Fin N) → Fin (I d)) → R) :
    (modeUnfold k (modeProd k B A)).submatrix
        (Fin.cast (Function.update_self k J I).symm)
        (modeRestUpdateEquiv I k J).symm = B * modeUnfold k A := by
  ext a rest
  simp only [submatrix_apply, modeUnfold_apply, Matrix.mul_apply]
  rw [modeProd_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrow :
      Fin.cast (Function.update_self k J I)
        (if h : k = k then h ▸ Fin.cast (Function.update_self k J I).symm a
          else (modeRestUpdateEquiv I k J).symm rest ⟨k, h⟩) = a := by simp
  rw [hrow]
  congr 1
  refine congr_arg A (funext fun d ↦ ?_)
  by_cases hdk : d = k
  · subst hdk; simp
  · rw [updateModeIndex_ne hdk]; simp [hdk]

private lemma if_eq_rec_fin_eq {N : ℕ} {n : Fin N → ℕ} (k : Fin N)
    (x : (j : Fin N) → Fin (n j)) :
    (fun j ↦ if h : j = k then h ▸ x k else x j) = x := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- **Matricization characterization of the $n$-mode product**:
`C = modeProd k B A` holds if and only if the reindexed mode-`k` unfolding of `C` equals
`B * modeUnfold k A`. -/
theorem eq_modeProd_iff_modeUnfold {R : Type*} [CommSemiring R] {N J : ℕ} {I : Fin N → ℕ}
    (k : Fin N) (B : Matrix (Fin J) (Fin (I k)) R) (A : ((d : Fin N) → Fin (I d)) → R)
    (C : ((d : Fin N) → Fin (Function.update I k J d)) → R) :
    C = modeProd k B A ↔
      (modeUnfold k C).submatrix
          (Fin.cast (Function.update_self k J I).symm)
          (modeRestUpdateEquiv I k J).symm = B * modeUnfold k A := by
  constructor
  · rintro rfl; exact modeUnfold_modeProd k B A
  · intro h
    rw [← modeUnfold_modeProd k B A] at h
    ext idx
    have hEntry := congr_fun (congr_fun h (Fin.cast (Function.update_self k J I) (idx k)))
      (modeRestUpdateEquiv I k J (fun j ↦ idx j.val))
    simp only [submatrix_apply, modeUnfold_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Equiv.symm_apply_apply] at hEntry
    simpa only [if_eq_rec_fin_eq k idx] using hEntry

end ModeUnfoldBridge

section TensorStack

section Snoc
variable {N : ℕ} (I : Fin N → ℕ) (m : ℕ)

/-- Dimension profile `Fin.snoc I m` appending a trailing stack mode of length `m` to an `N`-mode
profile `I : Fin N → ℕ`. -/
def snocDim : Fin (N + 1) → ℕ := Fin.snoc I m

/-- Definitional expansion of `Matrix.snocDim`. -/
theorem snocDim_def : snocDim I m = Fin.snoc I m := by rfl

@[simp, grind =] theorem snocDim_castSucc (k : Fin N) :
    snocDim I m k.castSucc = I k := by simp [snocDim]

@[simp, grind =] theorem snocDim_last : snocDim I m (Fin.last N) = m := by simp [snocDim]

/-- Updating the trailing mode `Fin.last N` of `Matrix.snocDim I m` to `p` gives `snocDim I p`. -/
theorem snocDim_update_last (p : ℕ) :
    Function.update (snocDim I m) (Fin.last N) p = snocDim I p := by
  ext k
  refine Fin.lastCases (by simp) (fun j ↦ by
    rw [Function.update_of_ne (Fin.castSucc_ne_last j)]; simp) k

/-- Canonical bijection splitting a stacked multi-index `MultiIdx (snocDim I m)` into its leading
`N`-mode multi-index `MultiIdx I` and trailing stack coordinate `Fin m`. -/
def snocMultiIdxEquiv : MultiIdx (snocDim I m) ≃ MultiIdx I × Fin m where
  toFun idx :=
    (fun k ↦ Fin.cast (snocDim_castSucc I m k) (idx k.castSucc),
      Fin.cast (snocDim_last I m) (idx (Fin.last N)))
  invFun p := Fin.snoc (α := fun k ↦ Fin (snocDim I m k))
    (fun k ↦ Fin.cast (snocDim_castSucc I m k).symm (p.1 k))
    (Fin.cast (snocDim_last I m).symm p.2)
  left_inv idx := by funext k; refine Fin.lastCases (by simp) (fun j ↦ by simp) k
  right_inv p := by rcases p with ⟨i, r⟩; ext <;> simp

/-- Definitional expansion of `Matrix.snocMultiIdxEquiv`. -/
theorem snocMultiIdxEquiv_def (idx : MultiIdx (snocDim I m)) :
    snocMultiIdxEquiv I m idx =
      (fun k ↦ Fin.cast (snocDim_castSucc I m k) (idx k.castSucc),
        Fin.cast (snocDim_last I m) (idx (Fin.last N))) := by rfl

@[simp, grind =] theorem snocMultiIdxEquiv_fst (idx : MultiIdx (snocDim I m)) (k : Fin N) :
    (snocMultiIdxEquiv I m idx).1 k = Fin.cast (snocDim_castSucc I m k) (idx k.castSucc) := by rfl

@[simp, grind =] theorem snocMultiIdxEquiv_snd (idx : MultiIdx (snocDim I m)) :
    (snocMultiIdxEquiv I m idx).2 = Fin.cast (snocDim_last I m) (idx (Fin.last N)) := by rfl

@[simp, grind =] theorem snocMultiIdxEquiv_symm_castSucc (p : MultiIdx I × Fin m) (k : Fin N) :
    (snocMultiIdxEquiv I m).symm p k.castSucc = Fin.cast (snocDim_castSucc I m k).symm (p.1 k) := by
  simp [snocMultiIdxEquiv]

@[simp, grind =] theorem snocMultiIdxEquiv_symm_last (p : MultiIdx I × Fin m) :
    (snocMultiIdxEquiv I m).symm p (Fin.last N) = Fin.cast (snocDim_last I m).symm p.2 := by
  simp [snocMultiIdxEquiv]

end Snoc

section StackDefs
variable {R : Type*} {N m : ℕ} {I : Fin N → ℕ}

/-- Packs an `m`-column matrix `P : Matrix (MultiIdx I) (Fin m) R` into a stacked `(N + 1)`-mode
coordinate tensor `MultiIdx (snocDim I m) → R`. -/
def tensorStack (P : Matrix (MultiIdx I) (Fin m) R) : MultiIdx (snocDim I m) → R :=
  fun idx ↦ P (snocMultiIdxEquiv I m idx).1 (snocMultiIdxEquiv I m idx).2

/-- Definitional expansion of `Matrix.tensorStack`. -/
theorem tensorStack_def (P : Matrix (MultiIdx I) (Fin m) R) :
    tensorStack P = fun idx ↦ P (snocMultiIdxEquiv I m idx).1 (snocMultiIdxEquiv I m idx).2 := by
  rfl

@[simp, grind =] theorem tensorStack_apply (P : Matrix (MultiIdx I) (Fin m) R)
    (idx : MultiIdx (snocDim I m)) :
    tensorStack P idx = P (snocMultiIdxEquiv I m idx).1 (snocMultiIdxEquiv I m idx).2 := by rfl

/-- Extracts the `r`-th `N`-mode tensor slice of a stacked tensor
`T : MultiIdx (snocDim I m) → R`. -/
def tensorStackSlice (T : MultiIdx (snocDim I m) → R) (r : Fin m) : MultiIdx I → R :=
  fun i ↦ T ((snocMultiIdxEquiv I m).symm (i, r))

/-- Definitional expansion of `Matrix.tensorStackSlice`. -/
theorem tensorStackSlice_def (T : MultiIdx (snocDim I m) → R) (r : Fin m) :
    tensorStackSlice T r = fun i ↦ T ((snocMultiIdxEquiv I m).symm (i, r)) := by rfl

@[simp, grind =] theorem tensorStackSlice_apply (T : MultiIdx (snocDim I m) → R) (r : Fin m)
    (i : MultiIdx I) : tensorStackSlice T r i = T ((snocMultiIdxEquiv I m).symm (i, r)) := by rfl

@[simp, grind =] theorem tensorStackSlice_tensorStack (P : Matrix (MultiIdx I) (Fin m) R)
    (r : Fin m) : tensorStackSlice (tensorStack P) r = fun i ↦ P i r := by ext i; simp

/-- Slicewise extensionality for stacked tensors. -/
theorem tensorStack_ext_iff (T₁ T₂ : MultiIdx (snocDim I m) → R) :
    T₁ = T₂ ↔ ∀ r : Fin m, tensorStackSlice T₁ r = tensorStackSlice T₂ r := by
  constructor
  · rintro rfl _; rfl
  · intro h
    ext idx
    have hEq := congr_fun (h (snocMultiIdxEquiv I m idx).2) (snocMultiIdxEquiv I m idx).1
    rw [tensorStackSlice_apply, tensorStackSlice_apply, Prod.mk.eta,
      Equiv.symm_apply_apply] at hEq
    exact hEq

/-- `R`-linear equivalence identifying `Matrix (MultiIdx I) (Fin m) R` with stacked tensors
`MultiIdx (snocDim I m) → R`. -/
def tensorStackEquiv (R : Type*) [Semiring R] {N m : ℕ} (I : Fin N → ℕ) :
    Matrix (MultiIdx I) (Fin m) R ≃ₗ[R] (MultiIdx (snocDim I m) → R) where
  toFun := tensorStack
  invFun T := Matrix.of fun i r ↦ tensorStackSlice T r i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv P := by ext i r; simp
  right_inv T := by
    ext idx
    change T ((snocMultiIdxEquiv I m).symm
      ((snocMultiIdxEquiv I m idx).1, (snocMultiIdxEquiv I m idx).2)) = T idx
    rw [Prod.mk.eta, Equiv.symm_apply_apply]

/-- Definitional expansion of `Matrix.tensorStackEquiv`. -/
theorem tensorStackEquiv_def (R : Type*) [Semiring R] {N m : ℕ} (I : Fin N → ℕ)
    (P : Matrix (MultiIdx I) (Fin m) R) : tensorStackEquiv R I P = tensorStack P := by rfl

@[simp, grind =] theorem tensorStackEquiv_apply {R : Type*} [Semiring R] {N m : ℕ} (I : Fin N → ℕ)
    (P : Matrix (MultiIdx I) (Fin m) R) (idx : MultiIdx (snocDim I m)) :
    tensorStackEquiv R I P idx = P (snocMultiIdxEquiv I m idx).1 (snocMultiIdxEquiv I m idx).2 :=
  by rfl

@[simp, grind =] theorem tensorStackEquiv_symm_apply {R : Type*} [Semiring R] {N m : ℕ}
    (I : Fin N → ℕ) (T : MultiIdx (snocDim I m) → R) (i : MultiIdx I) (r : Fin m) :
    (tensorStackEquiv R I).symm T i r = tensorStackSlice T r i := by rfl

end StackDefs

section ModeProdLast
variable {R : Type*} [CommSemiring R] {N m p q : ℕ} {I : Fin N → ℕ}

/-- Last-mode product `T ×_{N + 1} U` contracting the trailing stack mode `Fin.last N` of a stacked
tensor `T : MultiIdx (snocDim I m) → R` by `U : Matrix (Fin p) (Fin m) R`. -/
def modeProdLast (U : Matrix (Fin p) (Fin m) R) (T : MultiIdx (snocDim I m) → R) :
    MultiIdx (snocDim I p) → R :=
  castDimTensor (snocDim_update_last I m p)
    (modeProd (Fin.last N) (U.submatrix id (Fin.cast (snocDim_last I m))) T)

/-- Definitional expansion of `Matrix.modeProdLast`. -/
theorem modeProdLast_def (U : Matrix (Fin p) (Fin m) R) (T : MultiIdx (snocDim I m) → R) :
    modeProdLast U T =
      castDimTensor (snocDim_update_last I m p)
        (modeProd (Fin.last N) (U.submatrix id (Fin.cast (snocDim_last I m))) T) := by rfl

/-- Last-mode product on a stacked tensor `Matrix.tensorStack P` right-multiplies by `Uᵀ`:
`modeProdLast U (tensorStack P) = tensorStack (P * Uᵀ)`. -/
theorem modeProdLast_tensorStack (U : Matrix (Fin p) (Fin m) R)
    (P : Matrix (MultiIdx I) (Fin m) R) :
    modeProdLast U (tensorStack P) = tensorStack (P * Uᵀ) := by
  ext idx
  rw [modeProdLast_def, castDimTensor_apply, modeProd_apply, tensorStack_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (finCongr (snocDim_last I m)) _ _ fun s ↦ ?_
  have hfst :
      (snocMultiIdxEquiv I m
        (updateModeIndex (Fin.last N)
          (fun d ↦ Fin.cast (congr_fun (snocDim_update_last I m p).symm d) (idx d)) s)).1 =
        (snocMultiIdxEquiv I p idx).1 := by
    funext k
    rw [snocMultiIdxEquiv_fst, updateModeIndex_ne (Fin.castSucc_ne_last k)]
    simp [snocMultiIdxEquiv_fst]
  have hsnd :
      (snocMultiIdxEquiv I m
        (updateModeIndex (Fin.last N)
          (fun d ↦ Fin.cast (congr_fun (snocDim_update_last I m p).symm d) (idx d)) s)).2 =
        finCongr (snocDim_last I m) s := by simp [snocMultiIdxEquiv_snd, finCongr]
  simp only [submatrix_apply, id_eq, tensorStack_apply, hfst, hsnd, transpose_apply]
  rw [mul_comm]; rfl

/-- Slicewise formula for `Matrix.modeProdLast U (Matrix.tensorStack P)`. -/
theorem tensorStackSlice_modeProdLast (U : Matrix (Fin p) (Fin m) R)
    (P : Matrix (MultiIdx I) (Fin m) R) (j : Fin p) :
    tensorStackSlice (modeProdLast U (tensorStack P)) j =
      fun i ↦ ∑ r : Fin m, U j r * P i r := by
  rw [modeProdLast_tensorStack, tensorStackSlice_tensorStack]
  ext i
  simp only [Matrix.mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Composition law for `Matrix.modeProdLast`:
`modeProdLast V (modeProdLast U T) = modeProdLast (V * U) T`. -/
theorem modeProdLast_modeProdLast (V : Matrix (Fin q) (Fin p) R) (U : Matrix (Fin p) (Fin m) R)
    (T : MultiIdx (snocDim I m) → R) :
    modeProdLast V (modeProdLast U T) = modeProdLast (V * U) T := by
  obtain ⟨P, rfl⟩ := (tensorStackEquiv R I).surjective T
  change modeProdLast V (modeProdLast U (tensorStack P)) = modeProdLast (V * U) (tensorStack P)
  rw [modeProdLast_tensorStack, modeProdLast_tensorStack, modeProdLast_tensorStack,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem modeProdLast_add (U : Matrix (Fin p) (Fin m) R) (T₁ T₂ : MultiIdx (snocDim I m) → R) :
    modeProdLast U (T₁ + T₂) = modeProdLast U T₁ + modeProdLast U T₂ := by
  obtain ⟨P₁, rfl⟩ := (tensorStackEquiv R I).surjective T₁
  obtain ⟨P₂, rfl⟩ := (tensorStackEquiv R I).surjective T₂
  change modeProdLast U (tensorStack (P₁ + P₂)) =
    modeProdLast U (tensorStack P₁) + modeProdLast U (tensorStack P₂)
  rw [modeProdLast_tensorStack, modeProdLast_tensorStack, modeProdLast_tensorStack, Matrix.add_mul]
  rfl

theorem modeProdLast_smul (U : Matrix (Fin p) (Fin m) R) (c : R) (T : MultiIdx (snocDim I m) → R) :
    modeProdLast U (c • T) = c • modeProdLast U T := by
  obtain ⟨P, rfl⟩ := (tensorStackEquiv R I).surjective T
  change modeProdLast U (tensorStack (c • P)) = c • modeProdLast U (tensorStack P)
  rw [modeProdLast_tensorStack, modeProdLast_tensorStack, Matrix.smul_mul]; rfl

@[simp, grind =] theorem modeProdLast_zero (U : Matrix (Fin p) (Fin m) R) :
    modeProdLast U (0 : MultiIdx (snocDim I m) → R) = 0 := by
  have h0 : (0 : MultiIdx (snocDim I m) → R) = tensorStack (0 : Matrix (MultiIdx I) (Fin m) R) :=
    rfl
  rw [h0, modeProdLast_tensorStack, Matrix.zero_mul]; rfl

/-- Contraction of a stacked tensor against a row vector `Matrix.replicateRow (Fin 1) u` forms the
linear combination `P *ᵥ u = ∑ r, u r • tensorStackSlice (tensorStack P) r`. -/
theorem modeProdLast_rowVec (P : Matrix (MultiIdx I) (Fin m) R) (u : Fin m → R) :
    tensorStackSlice (modeProdLast (Matrix.replicateRow (Fin 1) u) (tensorStack P)) 0 = P *ᵥ u ∧
      P *ᵥ u = ∑ r : Fin m, u r • tensorStackSlice (tensorStack P) r := by
  constructor
  · rw [tensorStackSlice_modeProdLast]
    ext i
    simp only [Matrix.replicateRow_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · ext i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      tensorStackSlice_tensorStack]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

end ModeProdLast

section EinsteinMulStack
variable {R : Type*} {N M m p : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Einstein product `A *_M T` of an Einstein tensor `A : EinsteinTensor I J R` with a stacked
tensor `T : MultiIdx (snocDim J m) → R`. -/
def einsteinMulStack [Semiring R] (A : EinsteinTensor I J R) (T : MultiIdx (snocDim J m) → R) :
    MultiIdx (snocDim I m) → R := tensorStack (A * (tensorStackEquiv R J).symm T)

/-- Definitional expansion of `Matrix.einsteinMulStack`. -/
theorem einsteinMulStack_def [Semiring R] (A : EinsteinTensor I J R)
    (T : MultiIdx (snocDim J m) → R) :
    einsteinMulStack A T = tensorStack (A * (tensorStackEquiv R J).symm T) := by rfl

/-- Applying `Matrix.einsteinMulStack` to `Matrix.tensorStack P` reduces to
`Matrix.tensorStack (A * P)`. -/
@[simp, grind =] theorem einsteinMulStack_tensorStack [Semiring R] (A : EinsteinTensor I J R)
    (P : Matrix (MultiIdx J) (Fin m) R) :
    einsteinMulStack A (tensorStack P) = tensorStack (A * P) := by
  rw [einsteinMulStack_def]
  change tensorStack (A * (tensorStackEquiv R J).symm (tensorStackEquiv R J P)) =
    tensorStack (A * P)
  rw [LinearEquiv.symm_apply_apply]

/-- Extracting the `r`-th slice of `Matrix.einsteinMulStack A T` yields `Matrix.einsteinMulVec A`
applied to the `r`-th slice of `T`. -/
@[simp, grind =] theorem tensorStackSlice_einsteinMulStack [Semiring R] (A : EinsteinTensor I J R)
    (T : MultiIdx (snocDim J m) → R) (r : Fin m) :
    tensorStackSlice (einsteinMulStack A T) r = einsteinMulVec A (tensorStackSlice T r) := by
  ext i
  simp only [einsteinMulStack_def, tensorStackSlice_tensorStack, Matrix.mul_apply,
    tensorStackEquiv_symm_apply, einsteinMulVec_apply]

/-- Identification of `Matrix.einsteinMulStack` with `Matrix.einsteinMul` on an `(M, 1)`-mode
Einstein tensor of column dimension `fun _ : Fin 1 ↦ m` via the canonical equivalence
`(Fin 1 → Fin m) ≃ Fin m`. -/
theorem einsteinMulStack_eq_einsteinMul [Semiring R] (A : EinsteinTensor I J R)
    (T : MultiIdx (snocDim J m) → R) (i : MultiIdx I) (r : Fin m) :
    tensorStackSlice (einsteinMulStack A T) r i =
      einsteinMul A
        (Matrix.of fun j (c : MultiIdx (fun _ : Fin 1 ↦ m)) ↦ tensorStackSlice T (c 0) j)
        i (fun _ ↦ r) := by
  simp only [tensorStackSlice_einsteinMulStack, einsteinMulVec_apply, einsteinMul_apply,
    Matrix.of_apply]

/-- Associativity between `Matrix.einsteinMulStack` and `Matrix.modeProdLast`:
`A *_M (T ×_{M + 1} U) = (A *_M T) ×_{N + 1} U`. -/
theorem einsteinMulStack_modeProdLast [CommSemiring R] (A : EinsteinTensor I J R)
    (U : Matrix (Fin p) (Fin m) R) (T : MultiIdx (snocDim J m) → R) :
    einsteinMulStack A (modeProdLast U T) = modeProdLast U (einsteinMulStack A T) := by
  obtain ⟨P, rfl⟩ := (tensorStackEquiv R J).surjective T
  change einsteinMulStack A (modeProdLast U (tensorStack P)) =
    modeProdLast U (einsteinMulStack A (tensorStack P))
  rw [modeProdLast_tensorStack, einsteinMulStack_tensorStack, einsteinMulStack_tensorStack,
    modeProdLast_tensorStack, Matrix.mul_assoc]

/-- Tensor–vector outer product `r ∘ v` producing a stacked tensor in
`MultiIdx (snocDim I m) → R` whose `j`-th slice is `v j • r`. -/
def tensorVecOuter [Mul R] (r : MultiIdx I → R) (v : Fin m → R) :
    MultiIdx (snocDim I m) → R := tensorStack (Matrix.vecMulVec r v)

/-- Definitional expansion of `Matrix.tensorVecOuter`. -/
theorem tensorVecOuter_def [Mul R] (r : MultiIdx I → R) (v : Fin m → R) :
    tensorVecOuter r v = tensorStack (Matrix.vecMulVec r v) := by rfl

@[simp, grind =] theorem tensorStackSlice_tensorVecOuter [CommSemiring R] (r : MultiIdx I → R)
    (v : Fin m → R) (j : Fin m) :
    tensorStackSlice (tensorVecOuter r v) j = v j • r := by
  ext i; simp [tensorVecOuter_def, Matrix.vecMulVec_apply, mul_comm]

/-- Applying `Matrix.modeProdLast U` to `Matrix.tensorVecOuter r v` transforms the vector factor
to `U *ᵥ v`. -/
theorem modeProdLast_tensorVecOuter [CommSemiring R] (U : Matrix (Fin p) (Fin m) R)
    (r : MultiIdx I → R) (v : Fin m → R) :
    modeProdLast U (tensorVecOuter r v) = tensorVecOuter r (U *ᵥ v) := by
  rw [tensorVecOuter_def, tensorVecOuter_def, modeProdLast_tensorStack]
  congr 1; ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Contracting `Matrix.tensorVecOuter r (Pi.single j 1)` along a row vector
`Matrix.replicateRow (Fin 1) u` extracts `u j • r`. -/
theorem tensorStackSlice_modeProdLast_tensorVecOuter_single [CommSemiring R] (r : MultiIdx I → R)
    (u : Fin m → R) (j : Fin m) :
    tensorStackSlice
        (modeProdLast (Matrix.replicateRow (Fin 1) u) (tensorVecOuter r (Pi.single j 1))) 0 =
      u j • r := by
  rw [modeProdLast_tensorVecOuter, tensorStackSlice_tensorVecOuter]
  congr 1
  simp only [mulVec, dotProduct, Matrix.replicateRow_apply]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  simp

end EinsteinMulStack

section OrthonormalStack
variable {N m : ℕ} {I : Fin N → ℕ}

/-- Column-orthonormality of a stacked tensor matrix `P : Matrix (MultiIdx I) (Fin m) ℝ` is
equivalent to pairwise Frobenius orthonormality of its tensor slices. -/
theorem isOrthonormalCols_iff_frobeniusInner (P : Matrix (MultiIdx I) (Fin m) ℝ) :
    P.IsOrthonormalCols ↔
      ∀ a b : Fin m, frobeniusInner (fun i ↦ P i a) (fun i ↦ P i b) = if a = b then 1 else 0 := by
  rw [isOrthonormalCols_iff]
  constructor
  · intro h a b
    have hab := congr_fun (congr_fun h a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, frobeniusInner_def] using hab
  · intro h
    ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply, frobeniusInner_def] using h a b

/-- An orthonormal tensor stack `P` is an inner-product isometry from `Fin m → ℝ` into
`MultiIdx I → ℝ`: `⟨P *ᵥ u, P *ᵥ v⟩_F = u ⬝ᵥ v`. -/
theorem frobeniusInner_mulVec_of_isOrthonormalCols {P : Matrix (MultiIdx I) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (u v : Fin m → ℝ) :
    frobeniusInner (P *ᵥ u) (P *ᵥ v) = u ⬝ᵥ v := by
  rw [frobeniusInner_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]

/-- An orthonormal tensor stack `P` preserves Euclidean norms: `‖P *ᵥ u‖_F = √(u ⬝ᵥ u)`. -/
theorem frobeniusNorm_mulVec_of_isOrthonormalCols {P : Matrix (MultiIdx I) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (u : Fin m → ℝ) :
    frobeniusNorm (P *ᵥ u) = Real.sqrt (u ⬝ᵥ u) := by
  rw [frobeniusNorm_def, frobeniusInner_mulVec_of_isOrthonormalCols hP]

/-- Orthonormality `P.IsOrthonormalCols` (`Pᵀ * P = 1`) is equivalent to the Einstein-product
identity `P_Eᵀ *_N P_E = I_1` on the order-`(N, 1)` Einstein tensor associated with `P`. -/
theorem einsteinMul_transpose_tensorStack_eq_one_iff {R : Type*} [Semiring R]
    (P : Matrix (MultiIdx I) (Fin m) R) :
    P.IsOrthonormalCols ↔
      einsteinMul
          (einsteinTranspose
            (Matrix.of fun (i : MultiIdx I) (c : MultiIdx (fun _ : Fin 1 ↦ m)) ↦ P i (c 0)))
          (Matrix.of fun (i : MultiIdx I) (c : MultiIdx (fun _ : Fin 1 ↦ m)) ↦ P i (c 0)) =
        einsteinOne (fun _ : Fin 1 ↦ m) := by
  rw [isOrthonormalCols_iff]
  constructor
  · intro h
    ext a b
    have hab := congr_fun (congr_fun h (a 0)) (b 0)
    have hiff : a = b ↔ a 0 = b 0 :=
      ⟨fun hEq ↦ congr_fun hEq 0, fun h0 ↦ funext fun k ↦ by fin_cases k; exact h0⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hab
    rw [einsteinMul_apply, einsteinOne_apply]
    simp only [einsteinTranspose_apply, Matrix.of_apply, transpose_apply] at hab ⊢
    rw [hab]; simp [hiff]
  · intro h
    ext a b
    have hab := congr_fun (congr_fun h (fun _ : Fin 1 ↦ a)) (fun _ : Fin 1 ↦ b)
    have hiff : ((fun _ : Fin 1 ↦ a) = fun _ : Fin 1 ↦ b) ↔ a = b :=
      ⟨fun hEq ↦ congr_fun hEq 0, fun h0 ↦ funext fun _ ↦ h0⟩
    rw [einsteinMul_apply, einsteinOne_apply] at hab
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [einsteinTranspose_apply, Matrix.of_apply, transpose_apply] at hab ⊢
    rw [hab]; simp [hiff]

end OrthonormalStack

end TensorStack

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def zeroIdx22 : MultiIdx ![2, 2] := fun k ↦ ⟨0, by fin_cases k <;> decide⟩

private def oneIdx22 : MultiIdx ![2, 2] := fun k ↦ ⟨1, by fin_cases k <;> decide⟩

private def zeroIdx2 : MultiIdx ![2] := fun k ↦ ⟨0, by fin_cases k; decide⟩

private def oneIdx2 : MultiIdx ![2] := fun k ↦ ⟨1, by fin_cases k; decide⟩

private lemma zeroIdx22_ne_oneIdx22 : zeroIdx22 ≠ oneIdx22 := fun h ↦ by
  have h0 := congr_arg Fin.val (congr_fun h 0)
  simp [zeroIdx22, oneIdx22] at h0

/-- Positive and negative witnesses for `Matrix.IsEinsteinDiag` on order-`(2, 1)` tensors
`EinsteinTensor ![2, 2] ![2] ℝ`: a nonzero diagonal tensor and a non-diagonal tensor. -/
theorem exists_isEinsteinDiag_and_not_fin_two :
    ∃ D₁ D₂ : EinsteinTensor ![2, 2] ![2] ℝ,
      IsEinsteinDiag D₁ ∧ D₁ ≠ 0 ∧ ¬ IsEinsteinDiag D₂ := by
  let D₁ : EinsteinTensor ![2, 2] ![2] ℝ :=
    Matrix.of fun i j ↦ if (i 0 : ℕ) = (j 0 : ℕ) then 1 else 0
  let D₂ : EinsteinTensor ![2, 2] ![2] ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨D₁, D₂, ?_, ?_, ?_⟩
  · intro i j ⟨k, hk⟩
    have hk0 : k.val = 0 := by have := k.isLt; omega
    have hne : (i 0 : ℕ) ≠ (j 0 : ℕ) := by
      have hi : (⟨k.val, lt_of_lt_of_le k.isLt (min_le_left 2 1)⟩ : Fin 2) = 0 := Fin.ext hk0
      have hj : (⟨k.val, lt_of_lt_of_le k.isLt (min_le_right 2 1)⟩ : Fin 1) = 0 := Fin.ext hk0
      rwa [hi, hj] at hk
    simp [D₁, hne]
  · intro h0
    have h := congr_fun (congr_fun h0 zeroIdx22) zeroIdx2
    simp [D₁, zeroIdx22, zeroIdx2] at h
  · intro hD₂
    have h0 := hD₂ zeroIdx22 oneIdx2 ⟨⟨0, by decide⟩, by simp [zeroIdx22, oneIdx2]⟩
    simp [D₂] at h0

/-- Positive and negative witnesses for `Matrix.IsEinsteinInvertible` on order-`(2, 2)` tensors
`EinsteinTensor ![2, 2] ![2, 2] ℝ`: a non-diagonal invertible shear tensor and a nonzero singular
tensor. -/
theorem exists_isEinsteinInvertible_and_not_fin_two :
    ∃ A B : EinsteinTensor ![2, 2] ![2, 2] ℝ,
      IsEinsteinInvertible A ∧ ¬ IsEinsteinDiag A ∧ B ≠ 0 ∧ ¬ IsEinsteinInvertible B := by
  let E : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
    Matrix.of fun i j ↦ if i = zeroIdx22 ∧ j = oneIdx22 then 1 else 0
  let A : EinsteinTensor ![2, 2] ![2, 2] ℝ := einsteinOne ![2, 2] + E
  let Ainv : EinsteinTensor ![2, 2] ![2, 2] ℝ := einsteinOne ![2, 2] - E
  have hEsq : einsteinMul E E = 0 := by
    ext i j
    rw [einsteinMul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = oneIdx22
    · subst hk; simp [E, Ne.symm zeroIdx22_ne_oneIdx22]
    · simp [E, hk]
  refine ⟨A, E, ?_, ?_, ?_, ?_⟩
  · refine ⟨Ainv, ?_, ?_⟩
    · change (1 + E) * (1 - E) = 1
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, show E * E = 0 from hEsq]
      abel
    · change (1 - E) * (1 + E) = 1
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, show E * E = 0 from hEsq]
      abel
  · intro hdiag
    have h0 := isEinsteinDiag_iff_eq_zero_of_ne.mp hdiag zeroIdx22 oneIdx22 zeroIdx22_ne_oneIdx22
    simp [A, E, zeroIdx22_ne_oneIdx22] at h0
  · intro h0
    have h := congr_fun (congr_fun h0 zeroIdx22) oneIdx22
    simp [E] at h
  · rintro ⟨X, hEX, -⟩
    have h1 := congr_fun (congr_fun hEX oneIdx22) oneIdx22
    rw [einsteinMul_apply, einsteinOne_apply] at h1
    have hzero : (∑ k : MultiIdx ![2, 2], E oneIdx22 k * X k oneIdx22) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [E, Ne.symm zeroIdx22_ne_oneIdx22]
    rw [hzero] at h1
    simp at h1

/-- Non-commuting order-`(2, 2)` Einstein product witness on `EinsteinTensor ![2, 2] ![2, 2] ℝ`,
simultaneously verifying `einsteinMul A B ≠ einsteinMul B A` and the transpose reversal law. -/
theorem exists_einsteinMul_noncomm_fin_two :
    ∃ A B : EinsteinTensor ![2, 2] ![2, 2] ℝ,
      einsteinMul A B ≠ einsteinMul B A ∧
        einsteinTranspose (einsteinMul A B) =
          einsteinMul (einsteinTranspose B) (einsteinTranspose A) := by
  let A : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
    Matrix.of fun i j ↦ if i = zeroIdx22 ∧ j = oneIdx22 then 1 else 0
  let B : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
    Matrix.of fun i j ↦ if i = oneIdx22 ∧ j = zeroIdx22 then 1 else 0
  refine ⟨A, B, ?_, einsteinTranspose_einsteinMul A B⟩
  intro hcomm
  have h00 := congr_fun (congr_fun hcomm zeroIdx22) zeroIdx22
  rw [einsteinMul_apply, einsteinMul_apply] at h00
  have hlhs : (∑ k : MultiIdx ![2, 2], A zeroIdx22 k * B k zeroIdx22) = 1 := by
    rw [Finset.sum_eq_single oneIdx22]
    · simp [A, B]
    · intro k _ hk; simp [A, hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrhs : (∑ k : MultiIdx ![2, 2], B zeroIdx22 k * A k zeroIdx22) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [B, zeroIdx22_ne_oneIdx22]
  rw [hlhs, hrhs] at h00
  exact one_ne_zero h00

end Witnesses

end PaperLib.Matrix
