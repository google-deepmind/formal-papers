/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.Fuglede
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Doubly Commuting Matrix Families and Tensor-Slot Operators

This module develops doubly commuting operator and matrix families together with tensor-slot matrix
tuples, pure tensor vectors, and fiberwise slice decompositions over finite tensor products of
complex Euclidean spaces under standard Lean axioms.

Given dimensions `p : Fin d → ℕ` and matrices `X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ`, the
`j`-th **tensor-slot matrix** `Matrix.tensorSlotMatrix p X j` acts on the product index type
`∀ i : Fin d, Fin (p i)` as $I_{p_0} \otimes \dots \otimes X_j \otimes \dots \otimes I_{p_{d-1}}$.
Operators in distinct slots commute both with each other and with each other's conjugate
transposes, so every tensor-slot tuple is doubly commuting
(`Matrix.isDoublyCommuting_tensorSlotMatrix`).
On `EuclideanSpace ℂ (∀ i : Fin d, Fin (p i))`, pure tensor vectors (`Matrix.pureTensorVec`)
factorize inner products, norms, and Rayleigh quotients across slots, while fiberwise slice vectors
(`Matrix.tensorSliceVec`) yield Parseval identities, quadratic-form decompositions, and the exact
$\ell^2$ operator-norm sum identity
`‖∑ j, (tensorSlotMatrix p X j)ᴴ * tensorSlotMatrix p X j‖ = ∑ j, ‖X j‖ ^ 2` when all dimensions
`p j` are positive (`Matrix.l2_opNorm_sum_conjTranspose_mul_tensorSlotMatrix`). Finally, the
tensor-slot pair built from the $2 \times 2$ nilpotent Jordan block (`Matrix.jordanTensorPair`)
provides a concrete doubly commuting tuple whose factors are not normal.

## Main declarations

* `OperatorDilation.IsDoublyCommuting.adjoint`, `OperatorDilation.IsDoublyCommuting.add_smul_id`,
  `OperatorDilation.IsDoublyCommuting.sub_smul_id`,
  `OperatorDilation.IsDoublyCommuting.of_commute_isStarNormal`: Hilbert-space invariance properties
  and the Fuglede–Putnam theorem for pairwise commuting normal bounded operators.
* `Matrix.IsDoublyCommuting`, `Matrix.isDoublyCommuting_toEuclideanCLM_iff`,
  `Matrix.IsDoublyCommuting.conjTranspose`, `Matrix.IsDoublyCommuting.reindex`,
  `Matrix.isDoublyCommuting_reindex_iff`, `Matrix.IsDoublyCommuting.blockDiagonal'`,
  `Matrix.isDoublyCommuting_blockDiagonal'_iff`, `Matrix.IsDoublyCommuting.conj_unitary`,
  `Matrix.IsDoublyCommuting.add_smul_one`, `Matrix.IsDoublyCommuting.sub_smul_one`,
  `Matrix.IsDoublyCommuting.of_commute_isStarNormal`: doubly commuting matrix families, structural
  invariances, equivalence with `OperatorDilation.IsDoublyCommuting`, and matrix Fuglede–Putnam.
* `Matrix.tensorSlotMatrix`, `Matrix.conjTranspose_tensorSlotMatrix`,
  `Matrix.sum_tensorSlotMatrix_mul_fn`, `Matrix.tensorSlotMatrix_mul_same`,
  `Matrix.tensorSlotMatrix_mul_ne`, `Matrix.isDoublyCommuting_tensorSlotMatrix`: tensor-slot
  matrices and their algebraic and $*$-commutation identities.
* `Matrix.pureTensorVec`, `Matrix.inner_pureTensorVec`, `Matrix.norm_pureTensorVec_sq`,
  `Matrix.norm_pureTensorVec_eq_one`, `Matrix.toEuclideanCLM_tensorSlotMatrix_pureTensorVec`,
  `Matrix.norm_tensorSlotMatrix_pureTensorVec_sq_of_unit`,
  `Matrix.norm_toEuclideanCLM_tensorSlotMatrix_pureTensorVec`,
  `Matrix.inner_tensorSlotMatrix_pureTensorVec`: pure tensor vectors and slotwise action formulas.
* `Matrix.tensorSliceVec`, `Matrix.sum_inner_tensorSliceVec`, `Matrix.sum_norm_tensorSliceVec_sq`,
  `Matrix.tensorSliceVec_toEuclideanCLM_tensorSlotMatrix`,
  `Matrix.inner_tensorSlotMatrix_eq_sum_tensorSliceVec`,
  `Matrix.norm_toEuclideanCLM_tensorSlotMatrix_sq`, `Matrix.l2_opNorm_tensorSlotMatrix_le`,
  `Matrix.exists_unit_norm_toEuclideanCLM_eq`, `Matrix.l2_opNorm_tensorSlotMatrix`,
  `Matrix.l2_opNorm_sum_conjTranspose_mul_tensorSlotMatrix`,
  `Matrix.norm_toEuclideanCLM_tensorSliceVec_eq_of_sum_sq_eq`: fiberwise slice vectors, Parseval
  and Rayleigh decompositions, and $\ell^2$ operator-norm identities.
* `Matrix.jordanTwoMatrix`, `Matrix.not_isStarNormal_jordanTwoMatrix`, `Matrix.jordanTensorPair`,
  `Matrix.isDoublyCommuting_jordanTensorPair`, `Matrix.not_isStarNormal_jordanTensorPair`: concrete
  non-normal doubly commuting $4 \times 4$ witness.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct Matrix ComplexConjugate

/-! ### Hilbert-Space Doubly Commuting Families and Fuglede–Putnam -/

namespace OperatorDilation

section HilbertSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Taking Hilbert-space adjoints preserves `OperatorDilation.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.adjoint {ι : Type*} {T : ι → H →L[𝕜] H} (hT : IsDoublyCommuting T) :
    IsDoublyCommuting (fun i ↦ (T i)†) := by
  rw [isDoublyCommuting_iff] at hT ⊢
  exact ⟨fun i j ↦ by rw [← adjoint_comp, hT.1 j i, adjoint_comp],
    fun i j hij ↦ by rw [adjoint_adjoint]; exact (hT.2 j i hij.symm).symm⟩

omit [CompleteSpace H] in
private lemma comm_add_smul_id {X Y : H →L[𝕜] H} (a b : 𝕜) (hXY : X ∘L Y = Y ∘L X) :
    (X + a • ContinuousLinearMap.id 𝕜 H) ∘L (Y + b • ContinuousLinearMap.id 𝕜 H) =
      (Y + b • ContinuousLinearMap.id 𝕜 H) ∘L (X + a • ContinuousLinearMap.id 𝕜 H) := by
  simp only [add_comp, comp_add, smul_comp, comp_smul, id_comp, comp_id, smul_add, smul_smul, hXY,
    mul_comm a b]
  abel

/-- Shifting a doubly commuting operator family by scalar multiples of the identity operator
`T i + z i • id` preserves `OperatorDilation.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.add_smul_id {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsDoublyCommuting T) (z : ι → 𝕜) :
    IsDoublyCommuting (fun i ↦ T i + z i • ContinuousLinearMap.id 𝕜 H) := by
  rw [isDoublyCommuting_iff] at hT ⊢
  refine ⟨fun i j ↦ comm_add_smul_id (z i) (z j) (hT.1 i j), fun i j hij ↦ ?_⟩
  rw [map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
  exact comm_add_smul_id (starRingEnd 𝕜 (z j)) (z i) (hT.2 i j hij)

/-- Shifting a doubly commuting operator family by scalar multiples of the identity operator
`T i - z i • id` preserves `OperatorDilation.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.sub_smul_id {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsDoublyCommuting T) (z : ι → 𝕜) :
    IsDoublyCommuting (fun i ↦ T i - z i • ContinuousLinearMap.id 𝕜 H) := by
  simpa only [sub_eq_add_neg, neg_smul] using hT.add_smul_id (fun i ↦ -z i)

end HilbertSpace

/-- **Fuglede–Putnam theorem for Hilbert-space operators**: any pairwise commuting family of
normal bounded linear operators on a complex Hilbert space is doubly commuting. -/
theorem IsDoublyCommuting.of_commute_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} {T : ι → H →L[ℂ] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (hnorm : ∀ i, IsStarNormal (T i)) :
    IsDoublyCommuting T := by
  let _ : CStarAlgebra (H →L[ℂ] H) := {}
  refine isDoublyCommuting_iff.mpr ⟨hcomm, fun i j _ ↦ ?_⟩
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (hnorm j).commute_star_left (hcomm j i)

end OperatorDilation

/-! ### Section 1: Doubly Commuting Matrix Families -/

namespace Matrix

section DoublyCommutingSemiring

variable {ι m n R : Type*} [Fintype m] [Fintype n] [Semiring R] [StarRing R]

/-- A family of square matrices `A : ι → Matrix n n R` is **doubly commuting** if it commutes
pairwise (`A i * A j = A j * A i`) and `(A j)ᴴ * A i = A i * (A j)ᴴ` whenever `i ≠ j`. -/
def IsDoublyCommuting (A : ι → Matrix n n R) : Prop :=
  (∀ i j, A i * A j = A j * A i) ∧ ∀ i j, i ≠ j → (A j)ᴴ * A i = A i * (A j)ᴴ

/-- Definitional unfolding of `Matrix.IsDoublyCommuting`. -/
theorem isDoublyCommuting_def (A : ι → Matrix n n R) : IsDoublyCommuting A =
    ((∀ i j, A i * A j = A j * A i) ∧ ∀ i j, i ≠ j → (A j)ᴴ * A i = A i * (A j)ᴴ) := by rfl

/-- Characterization of `Matrix.IsDoublyCommuting` by pairwise commutativity and distinct-index
adjoint commutativity. -/
@[simp, grind =] theorem isDoublyCommuting_iff {A : ι → Matrix n n R} : IsDoublyCommuting A ↔
    (∀ i j, A i * A j = A j * A i) ∧ ∀ i j, i ≠ j → (A j)ᴴ * A i = A i * (A j)ᴴ := by rfl

/-- Taking entrywise conjugate transposes preserves `Matrix.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.conjTranspose {A : ι → Matrix n n R} (hA : IsDoublyCommuting A) :
    IsDoublyCommuting (fun i ↦ (A i)ᴴ) := by
  rw [isDoublyCommuting_iff] at hA ⊢
  exact ⟨fun i j ↦ by rw [← conjTranspose_mul, hA.1 j i, conjTranspose_mul],
    fun i j hij ↦ by rw [conjTranspose_conjTranspose]; exact (hA.2 j i hij.symm).symm⟩

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves
`Matrix.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.reindex (e : n ≃ m) {A : ι → Matrix n n R}
    (hA : IsDoublyCommuting A) : IsDoublyCommuting (fun i ↦ Matrix.reindex e e (A i)) := by
  rw [isDoublyCommuting_iff] at hA ⊢
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · change submatrix (A i) e.symm e.symm * submatrix (A j) e.symm e.symm =
      submatrix (A j) e.symm e.symm * submatrix (A i) e.symm e.symm
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hA.1 i j]
  · rw [conjTranspose_reindex]
    change submatrix (A j)ᴴ e.symm e.symm * submatrix (A i) e.symm e.symm =
      submatrix (A i) e.symm e.symm * submatrix (A j)ᴴ e.symm e.symm
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hA.2 i j hij]

/-- Reindexing rows and columns along `e : n ≃ m` is Doubly Commuting if and only if the original
family is doubly commuting. -/
theorem isDoublyCommuting_reindex_iff (e : n ≃ m) {A : ι → Matrix n n R} :
    IsDoublyCommuting (fun i ↦ Matrix.reindex e e (A i)) ↔ IsDoublyCommuting A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have heq : (fun i ↦ Matrix.reindex e.symm e.symm (Matrix.reindex e e (A i))) = A := by
    ext i a b; simp
  exact heq ▸ h.reindex e.symm

/-- Block-diagonalizing doubly commuting matrix families via `Matrix.blockDiagonal'` produces a
doubly commuting matrix family. -/
theorem IsDoublyCommuting.blockDiagonal' {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → Type*} [∀ k, Fintype (s k)] {B : ι → ∀ k : κ, Matrix (s k) (s k) R}
    (hB : ∀ k, IsDoublyCommuting (fun i ↦ B i k)) :
    IsDoublyCommuting (fun i ↦ Matrix.blockDiagonal' (B i)) := by
  rw [isDoublyCommuting_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun k ↦ (isDoublyCommuting_iff.mp (hB k)).1 i j)
  · rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal'
      (funext fun k ↦ (isDoublyCommuting_iff.mp (hB k)).2 i j hij)

/-- A `Matrix.blockDiagonal'` family is doubly commuting if and only if every diagonal block family
is doubly commuting. -/
theorem isDoublyCommuting_blockDiagonal'_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → Type*} [∀ k, Fintype (s k)] {B : ι → ∀ k : κ, Matrix (s k) (s k) R} :
    IsDoublyCommuting (fun i ↦ Matrix.blockDiagonal' (B i)) ↔
      ∀ k, IsDoublyCommuting (fun i ↦ B i k) := by
  refine ⟨fun h k ↦ ?_, IsDoublyCommuting.blockDiagonal'⟩
  rw [isDoublyCommuting_iff] at h ⊢
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 := h.1 i j
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul] at h1
    exact congr_fun (blockDiagonal'_injective h1) k
  · have h2 := h.2 i j hij
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul] at h2
    exact congr_fun (blockDiagonal'_injective h2) k

end DoublyCommutingSemiring

section DoublyCommutingCommRing

variable {ι n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Conjugation by a unitary matrix `U ∈ Matrix.unitaryGroup n R` preserves
`Matrix.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.conj_unitary {A : ι → Matrix n n R}
    (hA : IsDoublyCommuting A) {U : Matrix n n R} (hU : U ∈ Matrix.unitaryGroup n R) :
    IsDoublyCommuting (fun i ↦ U * A i * Uᴴ) := by
  have hU₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hmul : ∀ X Y : Matrix n n R, (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ :=
    fun X Y ↦ by
      calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by simp [mul_assoc]
        _ = U * (X * Y) * Uᴴ := by rw [hU₁, mul_one, mul_assoc U X Y]
  have hstar : ∀ X : Matrix n n R, (U * X * Uᴴ)ᴴ = U * Xᴴ * Uᴴ :=
    fun X ↦ by simp [conjTranspose_mul, mul_assoc]
  rw [isDoublyCommuting_iff] at hA ⊢
  exact ⟨fun i j ↦ by rw [hmul, hmul, hA.1 i j],
    fun i j hij ↦ by rw [hstar, hmul, hmul, hA.2 i j hij]⟩

omit [StarRing R] in
private lemma comm_add_smul_one {X Y : Matrix n n R} (a b : R) (hXY : X * Y = Y * X) :
    (X + a • (1 : Matrix n n R)) * (Y + b • (1 : Matrix n n R)) =
      (Y + b • (1 : Matrix n n R)) * (X + a • (1 : Matrix n n R)) := by
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, hXY, mul_comm a b]
  abel

/-- Shifting a doubly commuting matrix family by scalar multiples of the identity matrix
`A i + z i • 1` preserves `Matrix.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.add_smul_one {A : ι → Matrix n n R} (hA : IsDoublyCommuting A)
    (z : ι → R) : IsDoublyCommuting (fun i ↦ A i + z i • (1 : Matrix n n R)) := by
  rw [isDoublyCommuting_iff] at hA ⊢
  refine ⟨fun i j ↦ comm_add_smul_one (z i) (z j) (hA.1 i j), fun i j hij ↦ ?_⟩
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]
  exact comm_add_smul_one (star (z j)) (z i) (hA.2 i j hij)

/-- Shifting a doubly commuting matrix family by scalar multiples of the identity matrix
`A i - z i • 1` preserves `Matrix.IsDoublyCommuting`. -/
theorem IsDoublyCommuting.sub_smul_one {A : ι → Matrix n n R} (hA : IsDoublyCommuting A)
    (z : ι → R) : IsDoublyCommuting (fun i ↦ A i - z i • (1 : Matrix n n R)) := by
  simpa only [sub_eq_add_neg, neg_smul] using hA.add_smul_one (fun i ↦ -z i)

end DoublyCommutingCommRing

section DoublyCommutingComplex

/-- A family of complex matrices is doubly commuting if and only if the induced family of operators
on `EuclideanSpace ℂ n` satisfies `OperatorDilation.IsDoublyCommuting`. -/
@[simp] theorem isDoublyCommuting_toEuclideanCLM_iff {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℂ} :
    OperatorDilation.IsDoublyCommuting (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) ↔
      Matrix.IsDoublyCommuting A := by
  rw [OperatorDilation.isDoublyCommuting_iff, isDoublyCommuting_iff]
  have hmul : ∀ X Y : Matrix n n ℂ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) X ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) Y =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (X * Y) := fun X Y ↦ (map_mul _ X Y).symm
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (by rw [← hmul, ← hmul, h1 i j]), fun i j hij ↦
      EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) <| by
        have h := h2 i j hij
        rwa [Matrix.adjoint_toEuclideanCLM, hmul, hmul] at h⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ by rw [hmul, hmul, h1 i j],
      fun i j hij ↦ by rw [Matrix.adjoint_toEuclideanCLM, hmul, hmul, h2 i j hij]⟩⟩

/-- **Fuglede–Putnam theorem for normal matrices**: any pairwise commuting family of normal complex
matrices is doubly commuting. -/
theorem IsDoublyCommuting.of_commute_isStarNormal {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℂ} (hcomm : ∀ i j, A i * A j = A j * A i)
    (hnorm : ∀ i, IsStarNormal (A i)) : IsDoublyCommuting A := by
  classical
  let _ := Matrix.instL2OpNormedAddCommGroup (n := n) (m := n) (𝕜 := ℂ)
  let _ := Matrix.instL2OpNormedRing (n := n) (𝕜 := ℂ)
  let _ := Matrix.instL2OpNormedSpace (n := n) (m := n) (𝕜 := ℂ)
  let _ := Matrix.instL2OpNormedAlgebra (n := n) (𝕜 := ℂ)
  let _ := Matrix.instCStarRing (n := n) (𝕜 := ℂ)
  let _ := Matrix.instCStarAlgebra (n := n)
  exact isDoublyCommuting_iff.mpr ⟨hcomm, fun i j _ ↦ (hnorm j).commute_star_left (hcomm j i)⟩

end DoublyCommutingComplex

/-! ### Section 2: Tensor-Slot Matrices, Pure Tensor Vectors, and Slice Decompositions -/

section TensorSlot

/-- The `j`-th **tensor-slot matrix**
$I_{p_0} \otimes \dots \otimes X_j \otimes \dots \otimes I_{p_{d-1}}$ acting on the product index
type `∀ i : Fin d, Fin (p i)`. -/
def tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ) (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ)
    (j : Fin d) : Matrix (∀ i : Fin d, Fin (p i)) (∀ i : Fin d, Fin (p i)) ℂ :=
  Matrix.of fun α β ↦ if ∀ i : Fin d, i ≠ j → α i = β i then X j (α j) (β j) else 0

/-- Definitional unfolding of `Matrix.tensorSlotMatrix`. -/
theorem tensorSlotMatrix_def {d : ℕ} (p : Fin d → ℕ) (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ)
    (j : Fin d) : tensorSlotMatrix p X j =
      Matrix.of fun α β ↦ if ∀ i : Fin d, i ≠ j → α i = β i then X j (α j) (β j) else 0 := by rfl

/-- Entrywise formula for `Matrix.tensorSlotMatrix`. -/
@[simp, grind =] theorem tensorSlotMatrix_apply {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (j : Fin d) (α β : ∀ i : Fin d, Fin (p i)) :
    tensorSlotMatrix p X j α β =
      if ∀ i : Fin d, i ≠ j → α i = β i then X j (α j) (β j) else 0 := by rfl

/-- The conjugate transpose of a tensor-slot matrix is the tensor-slot matrix of the conjugate
transposes. -/
@[simp] theorem conjTranspose_tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (j : Fin d) :
    (tensorSlotMatrix p X j)ᴴ = tensorSlotMatrix p (fun i ↦ (X i)ᴴ) j := by
  ext α β
  simp only [conjTranspose_apply, tensorSlotMatrix_apply]
  have hiff : (∀ i : Fin d, i ≠ j → β i = α i) ↔ ∀ i : Fin d, i ≠ j → α i = β i :=
    ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  simp only [hiff]
  split_ifs
  · rfl
  · exact star_zero ℂ

/-- Row-sum contraction for `Matrix.tensorSlotMatrix p X j` against a function on product indices:
only updates `Function.update α j q` along slot `j` contribute. -/
theorem sum_tensorSlotMatrix_mul_fn {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (j : Fin d) (α : ∀ i : Fin d, Fin (p i))
    (f : (∀ i : Fin d, Fin (p i)) → ℂ) :
    ∑ β, tensorSlotMatrix p X j α β * f β = ∑ q, X j (α j) q * f (Function.update α j q) := by
  let g : Fin (p j) → ∀ i : Fin d, Fin (p i) := fun q ↦ Function.update α j q
  have hg_inj : ∀ q₁ ∈ (Finset.univ : Finset (Fin (p j))),
      ∀ q₂ ∈ (Finset.univ : Finset (Fin (p j))), g q₁ = g q₂ → q₁ = q₂ :=
    fun q₁ _ q₂ _ h ↦ by simpa [g] using congr_fun h j
  trans ∑ β ∈ Finset.univ.image g, tensorSlotMatrix p X j α β * f β
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hβ
    have hnot : ¬ ∀ i : Fin d, i ≠ j → α i = β i := fun hall ↦
      hβ ⟨β j, funext fun i ↦ if hij : i = j then by subst hij; simp [g]
        else by simp [g, hij, hall i hij]⟩
    rw [tensorSlotMatrix_apply]
    split_ifs
    exact zero_mul _
  · rw [Finset.sum_image hg_inj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hall : ∀ i : Fin d, i ≠ j → α i = g q i := fun i hi ↦ by simp [g, hi]
    rw [tensorSlotMatrix_apply]
    split_ifs
    simp [g]

/-- Multiplying two tensor-slot matrices in the same slot `j` multiplies their `j`-th factors. -/
theorem tensorSlotMatrix_mul_same {d : ℕ} (p : Fin d → ℕ)
    (X Y : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (j : Fin d) :
    tensorSlotMatrix p X j * tensorSlotMatrix p Y j =
      tensorSlotMatrix p (fun i ↦ X i * Y i) j := by
  ext α γ
  rw [Matrix.mul_apply, sum_tensorSlotMatrix_mul_fn, tensorSlotMatrix_apply]
  split_ifs with h
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [tensorSlotMatrix_apply]
    split_ifs with hq
    · simp
    · exact (hq fun i hi ↦ by rw [Function.update_of_ne hi, h i hi]).elim
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [tensorSlotMatrix_apply]
    split_ifs with hq
    · exact (h fun i hi ↦ by simpa [hi] using hq i hi).elim
    · exact mul_zero _

private lemma tensorSlotMatrix_mul_ne_apply {d : ℕ} (p : Fin d → ℕ)
    (X Y : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) {i j : Fin d} (hij : i ≠ j)
    (α γ : ∀ k : Fin d, Fin (p k)) : (tensorSlotMatrix p X i * tensorSlotMatrix p Y j) α γ =
      if ∀ k : Fin d, k ≠ i → k ≠ j → α k = γ k then X i (α i) (γ i) * Y j (α j) (γ j) else 0 := by
  rw [Matrix.mul_apply, sum_tensorSlotMatrix_mul_fn]
  split_ifs with h
  · rw [Finset.sum_eq_single (γ i)]
    · rw [tensorSlotMatrix_apply]
      split_ifs with hall
      · rw [Function.update_of_ne hij.symm]
      · exact (hall fun k hkj ↦ if hki : k = i then by subst hki; simp
          else by rw [Function.update_of_ne hki, h k hki hkj]).elim
    · intro q _ hq
      rw [tensorSlotMatrix_apply]
      split_ifs with hall
      · exact (hq (by simpa using hall i hij)).elim
      · exact mul_zero _
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [tensorSlotMatrix_apply]
    split_ifs with hall
    · exact (h fun k hki hkj ↦ by simpa [hki] using hall k hkj).elim
    · exact mul_zero _

/-- Tensor-slot matrices placed in distinct slots `i ≠ j` commute. -/
theorem tensorSlotMatrix_mul_ne {d : ℕ} {p : Fin d → ℕ}
    {X Y : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ} {i j : Fin d} (hij : i ≠ j) :
    tensorSlotMatrix p X i * tensorSlotMatrix p Y j =
      tensorSlotMatrix p Y j * tensorSlotMatrix p X i := by
  ext α γ
  rw [tensorSlotMatrix_mul_ne_apply p X Y hij, tensorSlotMatrix_mul_ne_apply p Y X hij.symm]
  have hiff : (∀ k : Fin d, k ≠ i → k ≠ j → α k = γ k) ↔
      ∀ k : Fin d, k ≠ j → k ≠ i → α k = γ k :=
    ⟨fun h k hkj hki ↦ h k hki hkj, fun h k hki hkj ↦ h k hkj hki⟩
  simp only [hiff]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Every tuple of tensor-slot matrices `j ↦ tensorSlotMatrix p X j` is doubly commuting. -/
theorem isDoublyCommuting_tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) : IsDoublyCommuting (tensorSlotMatrix p X) := by
  rw [isDoublyCommuting_iff]
  refine ⟨fun i j ↦ if hij : i = j then by subst hij; rfl else tensorSlotMatrix_mul_ne hij,
    fun i j hij ↦ by rw [conjTranspose_tensorSlotMatrix]; exact tensorSlotMatrix_mul_ne hij.symm⟩

/-- The **pure tensor vector** $x_0 \otimes \dots \otimes x_{d-1}$ in
`EuclideanSpace ℂ (∀ i : Fin d, Fin (p i))` with coordinates `α ↦ ∏ j : Fin d, x j (α j)`. -/
def pureTensorVec {d : ℕ} {p : Fin d → ℕ} (x : ∀ j : Fin d, EuclideanSpace ℂ (Fin (p j))) :
    EuclideanSpace ℂ (∀ i : Fin d, Fin (p i)) :=
  WithLp.toLp 2 (fun α ↦ ∏ j : Fin d, x j (α j))

/-- Definitional unfolding of `Matrix.pureTensorVec`. -/
theorem pureTensorVec_def {d : ℕ} {p : Fin d → ℕ}
    (x : ∀ j : Fin d, EuclideanSpace ℂ (Fin (p j))) :
    pureTensorVec x = WithLp.toLp 2 (fun α ↦ ∏ j : Fin d, x j (α j)) := by rfl

/-- Coordinate formula for `Matrix.pureTensorVec`. -/
@[simp, grind =] theorem pureTensorVec_apply {d : ℕ} {p : Fin d → ℕ}
    (x : ∀ j : Fin d, EuclideanSpace ℂ (Fin (p j))) (α : ∀ i : Fin d, Fin (p i)) :
    pureTensorVec x α = ∏ j : Fin d, x j (α j) := by rfl

/-- The inner product of two pure tensor vectors factors as the product of the slotwise inner
products. -/
@[simp] theorem inner_pureTensorVec {d : ℕ} {p : Fin d → ℕ}
    (x y : ∀ j, EuclideanSpace ℂ (Fin (p j))) :
    ⟪pureTensorVec x, pureTensorVec y⟫_ℂ = ∏ j : Fin d, ⟪x j, y j⟫_ℂ := by
  simp only [PiLp.inner_apply, pureTensorVec_apply, RCLike.inner_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j q ↦ y j q * conj (x j q)).symm

/-- The squared $\ell^2$ norm of `Matrix.pureTensorVec x` equals `∏ j, ‖x j‖ ^ 2`. -/
theorem norm_pureTensorVec_sq {d : ℕ} {p : Fin d → ℕ} (x : ∀ j, EuclideanSpace ℂ (Fin (p j))) :
    ‖pureTensorVec x‖ ^ 2 = ∏ j : Fin d, ‖x j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, pureTensorVec_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun j q ↦ ‖x j q‖ ^ 2).symm

/-- A pure tensor of unit vectors is a unit vector. -/
theorem norm_pureTensorVec_eq_one {d : ℕ} {p : Fin d → ℕ}
    {x : ∀ j, EuclideanSpace ℂ (Fin (p j))} (hx : ∀ j, ‖x j‖ = 1) : ‖pureTensorVec x‖ = 1 := by
  have hsq : ‖pureTensorVec x‖ ^ 2 = 1 := by simp [norm_pureTensorVec_sq, hx]
  nlinarith [norm_nonneg (pureTensorVec x)]

/-- The Euclidean operator of `Matrix.tensorSlotMatrix p X j` acts on `Matrix.pureTensorVec x` by
applying `(X j).toEuclideanCLM` in the `j`-th tensor factor. -/
theorem toEuclideanCLM_tensorSlotMatrix_pureTensorVec {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (x : ∀ j, EuclideanSpace ℂ (Fin (p j)))
    (j : Fin d) : Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) (pureTensorVec x) =
      pureTensorVec (Function.update x j (Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j))) := by
  ext α
  rw [Matrix.toEuclideanCLM_apply_apply, pureTensorVec_apply]
  simp only [pureTensorVec_apply]
  rw [sum_tensorSlotMatrix_mul_fn]
  have hsplit : ∀ q : Fin (p j), (∏ i : Fin d, x i (Function.update α j q i)) =
      x j q * ∏ i ∈ Finset.univ.erase j, x i (α i) := fun q ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg (x j q * ·) (Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  simp_rw [hsplit, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Matrix.toEuclideanCLM_apply_apply]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- On a pure tensor of unit vectors, the squared norm of
`(tensorSlotMatrix p X j).toEuclideanCLM (pureTensorVec x)` equals
`‖(X j).toEuclideanCLM (x j)‖ ^ 2`. -/
theorem norm_tensorSlotMatrix_pureTensorVec_sq_of_unit {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) {x : ∀ j, EuclideanSpace ℂ (Fin (p j))}
    (hx1 : ∀ j, ‖x j‖ = 1) (j : Fin d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) (pureTensorVec x)‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)‖ ^ 2 := by
  rw [toEuclideanCLM_tensorSlotMatrix_pureTensorVec, norm_pureTensorVec_sq,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  have h1 : (∏ i ∈ Finset.univ.erase j,
      ‖Function.update x j (Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)) i‖ ^ 2) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), hx1 i, one_pow]
  rw [h1, mul_one]

/-- On a pure tensor of unit vectors, the norm of
`(tensorSlotMatrix p X j).toEuclideanCLM (pureTensorVec x)` equals
`‖(X j).toEuclideanCLM (x j)‖`. -/
theorem norm_toEuclideanCLM_tensorSlotMatrix_pureTensorVec {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) {x : ∀ j, EuclideanSpace ℂ (Fin (p j))}
    (hx1 : ∀ j, ‖x j‖ = 1) (j : Fin d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) (pureTensorVec x)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_tensorSlotMatrix_pureTensorVec_sq_of_unit p X hx1 j)

/-- On a pure tensor of unit vectors, the Rayleigh inner product of `Matrix.tensorSlotMatrix p X j`
reduces to the Rayleigh inner product of `X j` at `x j`. -/
theorem inner_tensorSlotMatrix_pureTensorVec {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) {x : ∀ j, EuclideanSpace ℂ (Fin (p j))}
    (hx : ∀ i, ‖x i‖ = 1) (j : Fin d) :
    ⟪pureTensorVec x,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) (pureTensorVec x)⟫_ℂ =
      ⟪x j, Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)⟫_ℂ := by
  rw [toEuclideanCLM_tensorSlotMatrix_pureTensorVec, inner_pureTensorVec,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  have hrest : (∏ i ∈ Finset.univ.erase j,
      ⟪x i, Function.update x j (Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)) i⟫_ℂ) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), inner_self_eq_norm_sq_to_K, hx i]
      norm_num
  simpa using congrArg (⟪x j, Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) (x j)⟫_ℂ * ·) hrest

private def sliceIndexEquiv {d : ℕ} (p : Fin d → ℕ) (i : Fin d) :
    (∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) × Fin (p i) ≃ ∀ j : Fin d, Fin (p j) where
  toFun w j := if h : j = i then w.2.cast (congrArg p h.symm) else w.1 ⟨j, h⟩
  invFun α := (fun r ↦ α r.val, α i)
  left_inv w := Prod.ext (funext fun r ↦ by simp [r.property]) (by simp)
  right_inv α := funext fun j ↦ if h : j = i then by subst h; simp else by simp [h]

/-- The **slice vector** of `x : EuclideanSpace ℂ (∀ j : Fin d, Fin (p j))` along coordinate
`i : Fin d` at the complementary fiber `α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)`. -/
def tensorSliceVec {d : ℕ} {p : Fin d → ℕ} (x : EuclideanSpace ℂ (∀ j : Fin d, Fin (p j)))
    (i : Fin d) (α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) : EuclideanSpace ℂ (Fin (p i)) :=
  WithLp.toLp 2 fun q ↦ x (fun j ↦ if h : j = i then q.cast (congrArg p h.symm) else α' ⟨j, h⟩)

/-- Definitional unfolding of `Matrix.tensorSliceVec`. -/
theorem tensorSliceVec_def {d : ℕ} {p : Fin d → ℕ} (x : EuclideanSpace ℂ (∀ j, Fin (p j)))
    (i : Fin d) (α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) : tensorSliceVec x i α' =
      WithLp.toLp 2 fun q ↦
        x (fun j ↦ if h : j = i then q.cast (congrArg p h.symm) else α' ⟨j, h⟩) := by rfl

/-- Coordinate formula for `Matrix.tensorSliceVec`. -/
@[simp, grind =] theorem tensorSliceVec_apply {d : ℕ} {p : Fin d → ℕ}
    (x : EuclideanSpace ℂ (∀ j, Fin (p j))) (i : Fin d)
    (α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) (q : Fin (p i)) : tensorSliceVec x i α' q =
      x (fun j ↦ if h : j = i then q.cast (congrArg p h.symm) else α' ⟨j, h⟩) := by rfl

/-- Summing the inner products of all `i`-slices of `x` and `y` recovers `⟪x, y⟫_ℂ`. -/
theorem sum_inner_tensorSliceVec {d : ℕ} {p : Fin d → ℕ}
    (x y : EuclideanSpace ℂ (∀ j, Fin (p j))) (i : Fin d) :
    ∑ α', ⟪tensorSliceVec x i α', tensorSliceVec y i α'⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorSliceVec_apply, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (sliceIndexEquiv p i) fun α ↦ ⟪x α, y α⟫_ℂ

/-- **Parseval identity for slice vectors**: summing the squared norms of all `i`-slices of `x`
recovers `‖x‖ ^ 2`. -/
theorem sum_norm_tensorSliceVec_sq {d : ℕ} {p : Fin d → ℕ}
    (x : EuclideanSpace ℂ (∀ j, Fin (p j))) (i : Fin d) :
    (∑ α', ‖tensorSliceVec x i α'‖ ^ 2) = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, tensorSliceVec_apply, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (sliceIndexEquiv p i) fun α ↦ ‖x α‖ ^ 2

/-- Taking the `i`-slice of `(tensorSlotMatrix p X i).toEuclideanCLM x` at fiber `α'` applies
`(X i).toEuclideanCLM` to `tensorSliceVec x i α'`. -/
theorem tensorSliceVec_toEuclideanCLM_tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (x : EuclideanSpace ℂ (∀ j, Fin (p j)))
    (i : Fin d) (α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) :
    tensorSliceVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i) x) i α' =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i α') := by
  ext q
  rw [tensorSliceVec_apply, Matrix.toEuclideanCLM_apply_apply,
    sum_tensorSlotMatrix_mul_fn, Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  have h1 : (if h : i = i then q.cast (congrArg p h.symm) else α' ⟨i, h⟩) = q := by simp
  have h2 : Function.update
      (fun j : Fin d ↦ if h : j = i then q.cast (congrArg p h.symm) else α' ⟨j, h⟩) i q' =
      (fun j : Fin d ↦ if h : j = i then q'.cast (congrArg p h.symm) else α' ⟨j, h⟩) :=
    funext fun j ↦ if h : j = i then by subst h; simp else by simp [h]
  rw [h1, h2, ← tensorSliceVec_apply]

/-- **Quadratic form decomposition for tensor-slot matrices**: the Rayleigh inner product of
`tensorSlotMatrix p X i` at `x` equals the sum of the Rayleigh inner products of `X i` over all
complementary fibers `α'`. -/
theorem inner_tensorSlotMatrix_eq_sum_tensorSliceVec {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (x : EuclideanSpace ℂ (∀ j, Fin (p j)))
    (i : Fin d) : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i) x⟫_ℂ =
      ∑ α', ⟪tensorSliceVec x i α',
        Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i α')⟫_ℂ := by
  rw [← sum_inner_tensorSliceVec x _ i]
  exact Finset.sum_congr rfl fun α' _ ↦ by rw [tensorSliceVec_toEuclideanCLM_tensorSlotMatrix]

/-- **Norm-squared action for tensor-slot matrices**: the squared norm of
`(tensorSlotMatrix p X i).toEuclideanCLM x` equals the sum of squared norms of
`(X i).toEuclideanCLM` applied to the slices `tensorSliceVec x i α'`. -/
theorem norm_toEuclideanCLM_tensorSlotMatrix_sq {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (x : EuclideanSpace ℂ (∀ j, Fin (p j)))
    (i : Fin d) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i) x‖ ^ 2 =
      ∑ α', ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i α')‖ ^ 2 := by
  rw [← sum_norm_tensorSliceVec_sq (Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i) x) i]
  exact Finset.sum_congr rfl fun α' _ ↦ by rw [tensorSliceVec_toEuclideanCLM_tensorSlotMatrix]

open scoped Matrix.Norms.L2Operator in
/-- The $\ell^2$ operator norm of `Matrix.tensorSlotMatrix p X i` is at most `‖X i‖`. -/
theorem l2_opNorm_tensorSlotMatrix_le {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (i : Fin d) :
    ‖tensorSlotMatrix p X i‖ ≤ ‖X i‖ := by
  rw [← l2_opNorm_toEuclideanCLM, ← l2_opNorm_toEuclideanCLM]
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i)
  set S := Matrix.toEuclideanCLM (𝕜 := ℂ) (X i)
  refine T.opNorm_le_bound (norm_nonneg S) fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (‖S‖ * ‖x‖) ^ 2 :=
    calc ‖T x‖ ^ 2 = ∑ α', ‖S (tensorSliceVec x i α')‖ ^ 2 :=
          norm_toEuclideanCLM_tensorSlotMatrix_sq p X x i
      _ ≤ ∑ α', (‖S‖ * ‖tensorSliceVec x i α'‖) ^ 2 := Finset.sum_le_sum fun α' _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (tensorSliceVec x i α')) 2
      _ = ‖S‖ ^ 2 * ∑ α', ‖tensorSliceVec x i α'‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (‖S‖ * ‖x‖) ^ 2 := by rw [sum_norm_tensorSliceVec_sq, mul_pow]
  nlinarith [norm_nonneg (T x), mul_nonneg (norm_nonneg S) (norm_nonneg x)]

/-- Every complex square matrix `M` of positive dimension `0 < m` admits a unit vector `v` in
`EuclideanSpace ℂ (Fin m)` attaining the operator norm of `M.toEuclideanCLM`. -/
theorem exists_unit_norm_toEuclideanCLM_eq {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℂ) : ∃ v : EuclideanSpace ℂ (Fin m), ‖v‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere 0 1
  have hne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ), by simp [S]⟩
  obtain ⟨v, hvS, hvmax⟩ :=
    (isCompact_sphere 0 1).exists_isMaxOn hne (continuous_norm.comp T.continuous).continuousOn
  have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
  have hle_op : ‖T v‖ ≤ ‖T‖ := by simpa only [hv1, mul_one] using T.le_opNorm v
  refine ⟨v, hv1, le_antisymm hle_op (T.opNorm_le_bound (norm_nonneg (T v)) fun w ↦ ?_)⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hn : ‖((‖w‖ : ℂ)⁻¹)‖ = ‖w‖⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    have hle : ‖T (((‖w‖ : ℂ)⁻¹) • w)‖ ≤ ‖T v‖ :=
      hvmax (by simp [norm_smul, hn, inv_mul_cancel₀ hw_pos.ne'])
    rwa [map_smul, norm_smul, hn, inv_mul_le_iff₀ hw_pos, mul_comm] at hle

open scoped Matrix.Norms.L2Operator in
/-- When all tensor-slot dimensions are positive, `‖tensorSlotMatrix p X i‖ = ‖X i‖`. -/
theorem l2_opNorm_tensorSlotMatrix {d : ℕ} {p : Fin d → ℕ} (hp : ∀ j, 0 < p j)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) (i : Fin d) :
    ‖tensorSlotMatrix p X i‖ = ‖X i‖ := by
  refine le_antisymm (l2_opNorm_tensorSlotMatrix_le p X i) ?_
  choose x hx1 hxnorm using fun j : Fin d ↦ exists_unit_norm_toEuclideanCLM_eq (hp j) (X j)
  let u := pureTensorVec x
  let T_i := Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i)
  have hu1 : ‖u‖ = 1 := norm_pureTensorVec_eq_one hx1
  have hju : ‖T_i u‖ ^ 2 = ‖X i‖ ^ 2 := by
    rw [norm_tensorSlotMatrix_pureTensorVec_sq_of_unit p X hx1 i, hxnorm i,
      l2_opNorm_toEuclideanCLM]
  have hle : ‖T_i u‖ ≤ ‖T_i‖ := by simpa only [hu1, mul_one] using T_i.le_opNorm u
  rw [show ‖T_i‖ = ‖tensorSlotMatrix p X i‖ from l2_opNorm_toEuclideanCLM _] at hle
  have hsq : ‖X i‖ ^ 2 ≤ ‖tensorSlotMatrix p X i‖ ^ 2 :=
    hju ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [norm_nonneg (X i), norm_nonneg (tensorSlotMatrix p X i)]

open scoped Matrix.Norms.L2Operator in
/-- When all tensor-slot dimensions are positive (`∀ j, 0 < p j`), the $\ell^2$ operator norm of
`∑ j, (tensorSlotMatrix p X j)ᴴ * tensorSlotMatrix p X j` equals `∑ j, ‖X j‖ ^ 2`. -/
theorem l2_opNorm_sum_conjTranspose_mul_tensorSlotMatrix {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ j, 0 < p j) (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) :
    ‖∑ j : Fin d, (tensorSlotMatrix p X j)ᴴ * tensorSlotMatrix p X j‖ =
      ∑ j : Fin d, ‖X j‖ ^ 2 := by
  let S_mat := ∑ j : Fin d, (tensorSlotMatrix p X j)ᴴ * tensorSlotMatrix p X j
  refine le_antisymm ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [l2_opNorm_conjTranspose_mul_self, sq, l2_opNorm_tensorSlotMatrix hp X j]))) ?_
  choose x hx1 hxnorm using fun j : Fin d ↦ exists_unit_norm_toEuclideanCLM_eq (hp j) (X j)
  let u := pureTensorVec x
  let T_S := Matrix.toEuclideanCLM (𝕜 := ℂ) S_mat
  have hu1 : ‖u‖ = 1 := norm_pureTensorVec_eq_one hx1
  have hray : ⟪u, T_S u⟫_ℂ = ((∑ j : Fin d, ‖X j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [T_S, S_mat, map_sum, sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [norm_tensorSlotMatrix_pureTensorVec_sq_of_unit p X hx1 j, hxnorm j,
      l2_opNorm_toEuclideanCLM]
    rfl
  have hcs : ‖⟪u, T_S u⟫_ℂ‖ ≤ ‖S_mat‖ :=
    calc ‖⟪u, T_S u⟫_ℂ‖ ≤ ‖u‖ * ‖T_S u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T_S‖ * ‖u‖) := by gcongr; exact T_S.le_opNorm u
      _ = ‖S_mat‖ := by rw [hu1, one_mul, mul_one, l2_opNorm_toEuclideanCLM]
  rwa [hray, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs

open scoped Matrix.Norms.L2Operator in
/-- **Slice norm-attainment criterion**: if `x` attains the total squared norm bound
`∑ j, ‖(tensorSlotMatrix p X j).toEuclideanCLM x‖ ^ 2 = (∑ j, ‖X j‖ ^ 2) * ‖x‖ ^ 2`, then every
slice `tensorSliceVec x i α'` satisfies
`‖(X i).toEuclideanCLM (tensorSliceVec x i α')‖ = ‖X i‖ * ‖tensorSliceVec x i α'‖`. -/
theorem norm_toEuclideanCLM_tensorSliceVec_eq_of_sum_sq_eq {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) {x : EuclideanSpace ℂ (∀ j, Fin (p j))}
    (hsum : ∑ j : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) x‖ ^ 2 =
      (∑ j : Fin d, ‖X j‖ ^ 2) * ‖x‖ ^ 2)
    (i : Fin d) (α' : ∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i α')‖ =
      ‖X i‖ * ‖tensorSliceVec x i α'‖ := by
  have hslot_le : ∀ j : Fin d,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j) x‖ ^ 2 ≤ ‖X j‖ ^ 2 * ‖x‖ ^ 2 :=
    fun j ↦ by
      have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j)).le_opNorm x
      rw [l2_opNorm_toEuclideanCLM] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (l2_opNorm_tensorSlotMatrix_le p X j)
        (norm_nonneg x))
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (mul_pow _ _ 2)
  have hslot_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X i) x‖ ^ 2 =
      ‖X i‖ ^ 2 * ‖x‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hslot_le j).mp
      (hsum.trans (Finset.sum_mul _ _ _)) i (Finset.mem_univ i)
  have hslice_le : ∀ β' : (∀ r : {r : Fin d // r ≠ i}, Fin (p r.val)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i β')‖ ^ 2 ≤
        (‖X i‖ * ‖tensorSliceVec x i β'‖) ^ 2 := fun β' ↦ by
    have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (X i)).le_opNorm (tensorSliceVec x i β')
    rw [l2_opNorm_toEuclideanCLM] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hslice_sum : ∑ β', ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X i) (tensorSliceVec x i β')‖ ^ 2 =
      ∑ β', (‖X i‖ * ‖tensorSliceVec x i β'‖) ^ 2 := by
    rw [← norm_toEuclideanCLM_tensorSlotMatrix_sq, hslot_eq, ← sum_norm_tensorSliceVec_sq x i,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_pow _ _ 2).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((Finset.sum_eq_sum_iff_of_le fun β' _ ↦ hslice_le β').mp hslice_sum α' (Finset.mem_univ α'))

end TensorSlot

/-! ### Section 3: Non-Normal Doubly Commuting Witness -/

section NonNormalWitness

/-- The $2 \times 2$ nilpotent Jordan block $J_2 = E_{0,1}$ over `ℂ`. -/
def jordanTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.jordanTwoMatrix`. -/
theorem jordanTwoMatrix_def :
    jordanTwoMatrix = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Entrywise formula for `Matrix.jordanTwoMatrix`. -/
@[simp, grind =] theorem jordanTwoMatrix_apply (i j : Fin 2) :
    jordanTwoMatrix i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- The $2 \times 2$ Jordan block `Matrix.jordanTwoMatrix` is not normal. -/
theorem not_isStarNormal_jordanTwoMatrix : ¬ IsStarNormal jordanTwoMatrix := by
  intro h
  have heq := congr_fun (congr_fun h.star_comm_self 0) 0
  simp [Matrix.mul_apply] at heq

/-- The non-normal doubly commuting tensor-slot pair $(J_2 \otimes I_2, I_2 \otimes J_2)$ acting
on `∀ _ : Fin 2, Fin 2`. -/
def jordanTensorPair : Fin 2 → Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ :=
  tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix)

/-- Definitional unfolding of `Matrix.jordanTensorPair`. -/
theorem jordanTensorPair_def :
    jordanTensorPair = tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) := by rfl

/-- Slotwise evaluation of `Matrix.jordanTensorPair`. -/
@[simp, grind =] theorem jordanTensorPair_apply (j : Fin 2) :
    jordanTensorPair j = tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) j := by rfl

/-- `Matrix.jordanTensorPair` is a doubly commuting pair of $4 \times 4$ complex matrices. -/
theorem isDoublyCommuting_jordanTensorPair : IsDoublyCommuting jordanTensorPair :=
  isDoublyCommuting_tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix)

/-- Neither matrix in `Matrix.jordanTensorPair` is normal, demonstrating that doubly commuting
matrix tuples need not consist of normal matrices. -/
theorem not_isStarNormal_jordanTensorPair (j : Fin 2) : ¬ IsStarNormal (jordanTensorPair j) := by
  intro h
  have heq := congr_fun (congr_fun h.star_comm_self (fun _ ↦ 0)) (fun _ ↦ 0)
  rw [jordanTensorPair_def] at heq
  change ((tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) j)ᴴ *
      tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) j) (fun _ ↦ 0) (fun _ ↦ 0) =
    (tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) j *
      (tensorSlotMatrix (fun _ ↦ 2) (fun _ ↦ jordanTwoMatrix) j)ᴴ) (fun _ ↦ 0) (fun _ ↦ 0) at heq
  rw [conjTranspose_tensorSlotMatrix, tensorSlotMatrix_mul_same, tensorSlotMatrix_mul_same] at heq
  simp [tensorSlotMatrix_apply, Matrix.mul_apply] at heq

end NonNormalWitness

end Matrix
