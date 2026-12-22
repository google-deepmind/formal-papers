module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli

import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Binary Symplectic Space, Symplectic Duality, Pauli Weight, and the Pauli Group Bridge

This module formalizes the binary symplectic representation of multi-qubit Pauli operators over
`ZMod 2`. For any finite index type `ι`, the binary symplectic form on `ι ⊕ ι → ZMod 2` is
governed by the standard symplectic matrix `Matrix.J ι (ZMod 2)`, which over `ZMod 2` is
symmetric and involutive. The resulting alternating nondegenerate bilinear form `symplecticInner`
induces the symplectic dual `symplecticDual` on binary linear codes `TauCeti.LinearCode (ZMod 2)
(ι ⊕ ι)`, satisfying dimension complementarity, biduality, parity-check duality, and the matrix
characterization `H * Matrix.J ι (ZMod 2) * Hᵀ = 0` of symplectic self-orthogonality.

We further define the Pauli (symplectic) weight `symplecticWeight` on `ι ⊕ ι → ZMod 2`, relate it to
the Hamming weight `hammingNorm` by `symplecticWeight v ≤ hammingNorm v ≤ 2 * symplecticWeight v`,
and construct the canonical surjective homomorphism `pauliToBinary` from the $n$-qubit Pauli group
`QuantumInformation.pauliQubitGroup n` onto `Fin n ⊕ Fin n → ZMod 2`, proving the exact
phase-commutation identity showing that two $n$-qubit Pauli operators commute if and only if
their binary symplectic inner product vanishes. All results are proved under standard Lean axioms.

## Main declarations

* `QuantumCode.symplecticMatrix`, `QuantumCode.symplecticInner`, `QuantumCode.symplecticEquiv`:
  the binary symplectic matrix `Matrix.J ι (ZMod 2)`, the alternating nondegenerate symplectic
  inner product, and the induced linear involution on `ι ⊕ ι → ZMod 2`.
* `QuantumCode.symplecticDual`, `QuantumCode.IsSymplecticSelfOrthogonal`: the symplectic dual of
  a binary linear code, its relation to `Submodule.euclideanDual`, dimension identity
  `finrank_add_finrank_symplecticDual`, biduality `symplecticDual_symplecticDual`, matrix check
  characterization `symplecticDual_generatedBy_eq_checkedBy_mul_J`, and self-orthogonality
  criterion `isSymplecticSelfOrthogonal_generatedBy_iff`.
* `QuantumCode.symplecticWeight`: Pauli weight on `ι ⊕ ι → ZMod 2`, subadditivity, coordinate
  reindexing invariance, and the comparison bounds `symplecticWeight_le_hammingNorm`,
  `hammingNorm_le_two_mul_symplecticWeight`, and `symplecticWeight_eq_hammingNorm_of_disjoint`.
* `QuantumCode.boolToZMod2`, `QuantumCode.zmod2ToBool`, `QuantumCode.pauliToBinary`,
  `QuantumCode.pauliNUnitary_mul_swap_phase`, `QuantumCode.pauliNUnitary_commute_iff`,
  `QuantumCode.commute_pauliQubitGroup_iff_symplecticInner_eq_zero`,
  `QuantumCode.pauliGroupWeight`: the binary symplectic representation and weight of elements of
  `QuantumInformation.pauliQubitGroup n`.

## References

* Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi Lai, *Efficient Approximate Degenerate Ordered
  Statistics Decoding for Quantum Codes via Reliable Subset Reduction*, arXiv:2412.21118 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace QuantumCode

open Matrix

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod2_matrix_neg_eq {α β : Type*} (M : Matrix α β (ZMod 2)) : -M = M := by
  ext i j; exact zmod2_neg_eq (M i j)

/-! ### 1. Binary Symplectic Matrix and Inner Product -/

section SymplecticInner

/-- The canonical binary symplectic matrix `Matrix.J ι (ZMod 2)` on `ι ⊕ ι`. -/
def symplecticMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2) :=
  Matrix.J ι (ZMod 2)

/-- Definitional unfolding of `symplecticMatrix`. -/
theorem symplecticMatrix_def (ι : Type*) [DecidableEq ι] :
    symplecticMatrix ι = Matrix.J ι (ZMod 2) := by rfl

/-- The upper-left block of `symplecticMatrix ι` is zero. -/
@[simp]
theorem symplecticMatrix_apply_inl_inl {ι : Type*} [DecidableEq ι] (i j : ι) :
    symplecticMatrix ι (Sum.inl i) (Sum.inl j) = 0 := by
  rw [symplecticMatrix_def, Matrix.J, Matrix.fromBlocks_apply₁₁]; rfl

/-- The upper-right block of `symplecticMatrix ι` is the identity matrix. -/
@[simp]
theorem symplecticMatrix_apply_inl_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    symplecticMatrix ι (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  rw [symplecticMatrix_def, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, zmod2_neg_eq,
    Matrix.one_apply]

/-- The lower-left block of `symplecticMatrix ι` is the identity matrix. -/
@[simp]
theorem symplecticMatrix_apply_inr_inl {ι : Type*} [DecidableEq ι] (i j : ι) :
    symplecticMatrix ι (Sum.inr i) (Sum.inl j) = if i = j then 1 else 0 := by
  rw [symplecticMatrix_def, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]

/-- The lower-right block of `symplecticMatrix ι` is zero. -/
@[simp]
theorem symplecticMatrix_apply_inr_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    symplecticMatrix ι (Sum.inr i) (Sum.inr j) = 0 := by
  rw [symplecticMatrix_def, Matrix.J, Matrix.fromBlocks_apply₂₂]; rfl

/-- Over `ZMod 2`, the symplectic matrix is symmetric. -/
@[simp]
theorem symplecticMatrix_transpose (ι : Type*) [DecidableEq ι] :
    (symplecticMatrix ι)ᵀ = symplecticMatrix ι := by
  rw [symplecticMatrix_def, Matrix.J_transpose, zmod2_matrix_neg_eq]

/-- Over `ZMod 2`, the symplectic matrix is an involution. -/
@[simp]
theorem symplecticMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    symplecticMatrix ι * symplecticMatrix ι = 1 := by
  rw [symplecticMatrix_def, Matrix.J_squared, zmod2_matrix_neg_eq]

/-- Left multiplication by `symplecticMatrix ι` maps the `Z`-block into the `X`-block. -/
@[simp]
theorem symplecticMatrix_mulVec_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) (i : ι) :
    (symplecticMatrix ι *ᵥ v) (Sum.inl i) = v (Sum.inr i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Left multiplication by `symplecticMatrix ι` maps the `X`-block into the `Z`-block. -/
@[simp]
theorem symplecticMatrix_mulVec_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) (i : ι) :
    (symplecticMatrix ι *ᵥ v) (Sum.inr i) = v (Sum.inl i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Applying `symplecticMatrix ι *ᵥ ·` twice recovers the original vector. -/
theorem symplecticMatrix_mulVec_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) :
    symplecticMatrix ι *ᵥ (symplecticMatrix ι *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, symplecticMatrix_mul_self, Matrix.one_mulVec]

/-- Left multiplication by `symplecticMatrix ι` is an involution on `ι ⊕ ι → ZMod 2`. -/
theorem symplecticMatrix_mulVec_involutive (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Involutive (symplecticMatrix ι *ᵥ ·) :=
  symplecticMatrix_mulVec_mulVec

/-- Over `ZMod 2`, `symplecticMatrix ι` is a unit in the matrix ring. -/
theorem symplecticMatrix_isUnit (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsUnit (symplecticMatrix ι) :=
  ⟨⟨symplecticMatrix ι, symplecticMatrix ι, symplecticMatrix_mul_self ι,
    symplecticMatrix_mul_self ι⟩, rfl⟩

/-- The binary symplectic inner product `u ⬝ᵥ (Matrix.J ι (ZMod 2) *ᵥ v)` on `ι ⊕ ι → ZMod 2`. -/
def symplecticInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι ⊕ ι → ZMod 2) : ZMod 2 :=
  u ⬝ᵥ (Matrix.J ι (ZMod 2) *ᵥ v)

/-- Definitional unfolding of `symplecticInner`. -/
theorem symplecticInner_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι ⊕ ι → ZMod 2) :
    symplecticInner u v = u ⬝ᵥ (Matrix.J ι (ZMod 2) *ᵥ v) := by rfl

/-- Explicit coordinate sum formula for `symplecticInner`. -/
theorem symplecticInner_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι ⊕ ι → ZMod 2) :
    symplecticInner u v =
      ∑ i : ι, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  rw [symplecticInner_def, ← symplecticMatrix_def, dotProduct, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symplecticMatrix_mulVec_apply_inl, symplecticMatrix_mulVec_apply_inr]

/-- The binary symplectic inner product is symmetric. -/
theorem symplecticInner_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι ⊕ ι → ZMod 2) :
    symplecticInner u v = symplecticInner v u := by
  rw [symplecticInner_eq_sum, symplecticInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The binary symplectic inner product is alternating (`symplecticInner u u = 0`). -/
@[simp]
theorem symplecticInner_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι ⊕ ι → ZMod 2) :
    symplecticInner u u = 0 := by
  rw [symplecticInner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm (u (Sum.inr i)) (u (Sum.inl i)), zmod2_add_self]

/-- The symplectic inner product with `0` on the left is `0`. -/
@[simp]
theorem symplecticInner_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) :
    symplecticInner 0 v = 0 := by
  rw [symplecticInner_def, zero_dotProduct]

/-- The symplectic inner product with `0` on the right is `0`. -/
@[simp]
theorem symplecticInner_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι ⊕ ι → ZMod 2) :
    symplecticInner u 0 = 0 := by
  rw [symplecticInner_def, Matrix.mulVec_zero, dotProduct_zero]

/-- Left additivity of `symplecticInner`. -/
theorem symplecticInner_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u₁ u₂ v : ι ⊕ ι → ZMod 2) :
    symplecticInner (u₁ + u₂) v = symplecticInner u₁ v + symplecticInner u₂ v := by
  rw [symplecticInner_def, symplecticInner_def, symplecticInner_def, add_dotProduct]

/-- Right additivity of `symplecticInner`. -/
theorem symplecticInner_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v₁ v₂ : ι ⊕ ι → ZMod 2) :
    symplecticInner u (v₁ + v₂) = symplecticInner u v₁ + symplecticInner u v₂ := by
  rw [symplecticInner_def, symplecticInner_def, symplecticInner_def, Matrix.mulVec_add,
    dotProduct_add]

/-- Left scalar linearity of `symplecticInner`. -/
theorem symplecticInner_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ZMod 2) (u v : ι ⊕ ι → ZMod 2) :
    symplecticInner (c • u) v = c * symplecticInner u v := by
  rw [symplecticInner_def, symplecticInner_def, smul_dotProduct, smul_eq_mul]

/-- Right scalar linearity of `symplecticInner`. -/
theorem symplecticInner_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ZMod 2) (u v : ι ⊕ ι → ZMod 2) :
    symplecticInner u (c • v) = c * symplecticInner u v := by
  rw [symplecticInner_def, symplecticInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Nondegeneracy of the binary symplectic inner product. -/
theorem symplecticInner_nondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι ⊕ ι → ZMod 2} (h : ∀ v, symplecticInner u v = 0) : u = 0 := by
  funext x
  cases x with
  | inl i =>
    have hi := h (Pi.single (Sum.inr i) 1)
    rw [symplecticInner_eq_sum] at hi
    simpa [Pi.single_apply] using hi
  | inr i =>
    have hi := h (Pi.single (Sum.inl i) 1)
    rw [symplecticInner_eq_sum] at hi
    simpa [Pi.single_apply] using hi

/-- The linear involution `v ↦ symplecticMatrix ι *ᵥ v` on `ι ⊕ ι → ZMod 2`. -/
def symplecticEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι ⊕ ι → ZMod 2) ≃ₗ[ZMod 2] (ι ⊕ ι → ZMod 2) :=
  LinearEquiv.ofLinearMap (symplecticMatrix ι).mulVecLin (symplecticMatrix ι).mulVecLin
    (by
      apply LinearMap.ext
      intro v
      exact symplecticMatrix_mulVec_mulVec v)
    (by
      apply LinearMap.ext
      intro v
      exact symplecticMatrix_mulVec_mulVec v)

/-- The underlying linear map of `symplecticEquiv ι` is `(symplecticMatrix ι).mulVecLin`. -/
theorem symplecticEquiv_toLinearMap (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (symplecticEquiv ι).toLinearMap = (symplecticMatrix ι).mulVecLin := by rfl

/-- Evaluation of `symplecticEquiv ι`. -/
@[simp]
theorem symplecticEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) :
    symplecticEquiv ι v = symplecticMatrix ι *ᵥ v := by rfl

/-- Evaluation of `(symplecticEquiv ι).symm`. -/
@[simp]
theorem symplecticEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → ZMod 2) :
    (symplecticEquiv ι).symm v = symplecticMatrix ι *ᵥ v := by rfl

/-- `symplecticEquiv ι` is its own inverse. -/
theorem symplecticEquiv_symm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (symplecticEquiv ι).symm = symplecticEquiv ι := by
  apply LinearEquiv.ext
  intro v
  rw [symplecticEquiv_symm_apply, symplecticEquiv_apply]

/-- `symplecticEquiv ι` is an involution. -/
theorem symplecticEquiv_involutive (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Involutive (symplecticEquiv ι) := by
  intro v
  rw [symplecticEquiv_apply, symplecticEquiv_apply, symplecticMatrix_mulVec_mulVec]

end SymplecticInner

/-! ### 2. Symplectic Dual and Self-Orthogonality for Binary Linear Codes -/

section SymplecticDual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symplectic dual of a binary linear code `C ≤ (ι ⊕ ι → ZMod 2)`. -/
def symplecticDual (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    TauCeti.LinearCode (ZMod 2) (ι ⊕ ι) where
  carrier := {v | ∀ u ∈ C, symplecticInner u v = 0}
  add_mem' ha hb u hu := by rw [symplecticInner_add_right, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := symplecticInner_zero_right u
  smul_mem' c _ hv u hu := by rw [symplecticInner_smul_right, hv u hu, mul_zero]

/-- Membership characterization of `symplecticDual`. -/
@[simp]
theorem mem_symplecticDual_iff {C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)}
    {v : ι ⊕ ι → ZMod 2} :
    v ∈ symplecticDual C ↔ ∀ u ∈ C, symplecticInner u v = 0 := by rfl

private lemma symplecticMatrix_mulVec_dotProduct (u v : ι ⊕ ι → ZMod 2) :
    (symplecticMatrix ι *ᵥ u) ⬝ᵥ v = symplecticInner u v := by
  rw [dotProduct_comm, symplecticMatrix_def, ← symplecticInner_def, symplecticInner_comm]

/-- The symplectic dual is the Euclidean dual of the `symplecticEquiv`-image of `C`. -/
theorem symplecticDual_eq_euclideanDual_map (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    symplecticDual C = (C.map (symplecticEquiv ι).toLinearMap).euclideanDual := by
  ext v
  rw [mem_symplecticDual_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hv w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, symplecticEquiv_apply, symplecticMatrix_mulVec_dotProduct]
    exact hv u hu
  · intro hv u hu
    have hw : (symplecticEquiv ι).toLinearMap u ∈ C.map (symplecticEquiv ι).toLinearMap :=
      Submodule.mem_map_of_mem hu
    have h := hv _ hw
    rwa [LinearEquiv.coe_toLinearMap, symplecticEquiv_apply,
      symplecticMatrix_mulVec_dotProduct] at h

/-- The symplectic dual is the `symplecticEquiv`-image of the Euclidean dual of `C`. -/
theorem symplecticDual_eq_map_euclideanDual (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    symplecticDual C = C.euclideanDual.map (symplecticEquiv ι).toLinearMap := by
  ext v
  rw [mem_symplecticDual_iff, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨symplecticEquiv ι v, ?_, ?_⟩
    · rw [Submodule.mem_euclideanDual]
      intro u hu
      rw [symplecticEquiv_apply, symplecticMatrix_def, ← symplecticInner_def]
      exact hv u hu
    · rw [LinearEquiv.coe_toLinearMap, symplecticEquiv_involutive]
  · rintro ⟨w, hw, rfl⟩ u hu
    rw [LinearEquiv.coe_toLinearMap, symplecticEquiv_apply, symplecticInner_def,
      ← symplecticMatrix_def, symplecticMatrix_mulVec_mulVec]
    exact Submodule.mem_euclideanDual.mp hw u hu

/-- Taking symplectic duals is order-reversing. -/
theorem symplecticDual_antitone : Antitone (symplecticDual (ι := ι)) :=
  fun _ _ hCD _ hv u hu ↦ hv u (hCD hu)

/-- The symplectic dual of the trivial code is the whole space. -/
@[simp]
theorem symplecticDual_bot :
    symplecticDual (⊥ : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) = ⊤ := by
  ext v; simp

/-- The symplectic dual of the whole space is the trivial code. -/
@[simp]
theorem symplecticDual_top :
    symplecticDual (⊤ : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) = ⊥ := by
  ext v
  simp only [mem_symplecticDual_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun hv ↦ symplecticInner_nondegenerate fun u ↦ by rw [symplecticInner_comm]; exact hv u,
    fun hv u ↦ by rw [hv, symplecticInner_zero_right]⟩

/-- The symplectic dual converts joins to meets. -/
theorem symplecticDual_sup (C D : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    symplecticDual (C ⊔ D) = symplecticDual C ⊓ symplecticDual D := by
  rw [symplecticDual_eq_euclideanDual_map, symplecticDual_eq_euclideanDual_map,
    symplecticDual_eq_euclideanDual_map, Submodule.map_sup, Submodule.euclideanDual_sup]

/-- The symplectic dual converts meets to joins. -/
theorem symplecticDual_inf (C D : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    symplecticDual (C ⊓ D) = symplecticDual C ⊔ symplecticDual D := by
  rw [symplecticDual_eq_euclideanDual_map, symplecticDual_eq_euclideanDual_map,
    symplecticDual_eq_euclideanDual_map,
    Submodule.map_inf _ (symplecticEquiv ι).injective, Submodule.euclideanDual_inf]

/-- Symplectic biduality: `(C^{⊥_s})^{⊥_s} = C`. -/
@[simp]
theorem symplecticDual_symplecticDual (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    symplecticDual (symplecticDual C) = C := by
  rw [symplecticDual_eq_euclideanDual_map, symplecticDual_eq_map_euclideanDual,
    ← Submodule.map_comp]
  have hcomp : (symplecticEquiv ι).toLinearMap.comp (symplecticEquiv ι).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact symplecticEquiv_involutive ι v
  rw [hcomp, Submodule.map_id, Submodule.euclideanDual_euclideanDual]

/-- The symplectic dual has the same dimension as the Euclidean dual. -/
theorem finrank_symplecticDual (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    Module.finrank (ZMod 2) (symplecticDual C) =
      Module.finrank (ZMod 2) C.euclideanDual := by
  rw [symplecticDual_eq_map_euclideanDual]
  exact LinearEquiv.finrank_map_eq (symplecticEquiv ι) C.euclideanDual

/-- Dimension complementarity for the binary symplectic dual. -/
theorem finrank_add_finrank_symplecticDual (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (symplecticDual C) =
      2 * Fintype.card ι := by
  rw [finrank_symplecticDual, Submodule.finrank_add_finrank_euclideanDual, Fintype.card_sum,
    two_mul]

/-- The symplectic dual of the row code of `H` is the kernel of `H * Matrix.J ι (ZMod 2)`. -/
theorem symplecticDual_generatedBy_eq_checkedBy_mul_J {ρ : Type*} [Fintype ρ]
    (H : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    symplecticDual H.generatedBy = (H * Matrix.J ι (ZMod 2)).checkedBy := by
  ext v
  rw [mem_symplecticDual_iff, Matrix.mem_checkedBy_iff, ← Matrix.mulVec_mulVec,
    ← Matrix.mem_checkedBy_iff, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    Submodule.mem_euclideanDual]
  exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ by rw [symplecticInner_def]

/-- A binary linear code `C ≤ (ι ⊕ ι → ZMod 2)` is symplectic self-orthogonal if
`C ≤ symplecticDual C`. -/
def IsSymplecticSelfOrthogonal (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) : Prop :=
  C ≤ symplecticDual C

/-- Definitional unfolding of `IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_def (C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)) :
    IsSymplecticSelfOrthogonal C ↔ C ≤ symplecticDual C := by rfl

/-- Elementwise characterization of symplectic self-orthogonality. -/
theorem isSymplecticSelfOrthogonal_iff {C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)} :
    IsSymplecticSelfOrthogonal C ↔ ∀ u ∈ C, ∀ v ∈ C, symplecticInner u v = 0 := by
  rw [isSymplecticSelfOrthogonal_def]
  exact ⟨fun h u hu v hv ↦ (mem_symplecticDual_iff.mp (h hv)) u hu,
    fun h v hv ↦ mem_symplecticDual_iff.mpr fun u hu ↦ h u hu v hv⟩

/-- Any symplectic self-orthogonal binary code on `ι ⊕ ι` has dimension at most `|ι|`. -/
theorem IsSymplecticSelfOrthogonal.finrank_le {C : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι)}
    (hC : IsSymplecticSelfOrthogonal C) :
    Module.finrank (ZMod 2) C ≤ Fintype.card ι := by
  have hle : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (symplecticDual C) :=
    Submodule.finrank_mono hC
  have hsum := finrank_add_finrank_symplecticDual C
  omega

/-- Matrix characterization of symplectic self-orthogonality for row codes:
`H.generatedBy` is symplectic self-orthogonal iff `H * Matrix.J ι (ZMod 2) * Hᵀ = 0`. -/
theorem isSymplecticSelfOrthogonal_generatedBy_iff {ρ : Type*} [Fintype ρ]
    (H : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    IsSymplecticSelfOrthogonal H.generatedBy ↔ H * Matrix.J ι (ZMod 2) * Hᵀ = 0 := by
  rw [isSymplecticSelfOrthogonal_def, symplecticDual_generatedBy_eq_checkedBy_mul_J,
    Matrix.generatedBy_le_checkedBy_iff]

end SymplecticDual

/-! ### 3. Pauli (Symplectic) Weight on `ι ⊕ ι → ZMod 2` -/

section SymplecticWeight

/-- The Pauli (symplectic) weight of `v : ι ⊕ ι → ZMod 2`, counting the sites `i : ι` where
at least one of the `X`-component `v (Sum.inl i)` or `Z`-component `v (Sum.inr i)` is nonzero. -/
def symplecticWeight {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0).card

/-- Definitional unfolding of `symplecticWeight`. -/
theorem symplecticWeight_def {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    symplecticWeight v =
      (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0).card := by rfl

/-- The Pauli weight of the zero vector is `0`. -/
@[simp]
theorem symplecticWeight_zero {ι : Type*} [Fintype ι] :
    symplecticWeight (0 : ι ⊕ ι → ZMod 2) = 0 := by
  simp [symplecticWeight_def]

/-- A binary symplectic vector has Pauli weight `0` iff it is the zero vector. -/
theorem symplecticWeight_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι ⊕ ι → ZMod 2} :
    symplecticWeight v = 0 ↔ v = 0 := by
  rw [symplecticWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext x
    cases x with
    | inl i => have hi := h (Finset.mem_univ i); push Not at hi; exact hi.1
    | inr i => have hi := h (Finset.mem_univ i); push Not at hi; exact hi.2
  · rintro rfl i _; simp

/-- A binary symplectic vector has positive Pauli weight iff it is nonzero. -/
theorem symplecticWeight_pos_iff {ι : Type*} [Fintype ι] {v : ι ⊕ ι → ZMod 2} :
    0 < symplecticWeight v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symplecticWeight_eq_zero_iff]

/-- The Pauli weight of a vector on `ι ⊕ ι` is at most `Fintype.card ι`. -/
theorem symplecticWeight_le_card {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    symplecticWeight v ≤ Fintype.card ι := by
  rw [symplecticWeight_def]
  exact Finset.card_filter_le _ _

/-- Triangle inequality (subadditivity) for `symplecticWeight`. -/
theorem symplecticWeight_add_le {ι : Type*} [Fintype ι] (u v : ι ⊕ ι → ZMod 2) :
    symplecticWeight (u + v) ≤ symplecticWeight u + symplecticWeight v := by
  classical
  rw [symplecticWeight_def, symplecticWeight_def, symplecticWeight_def]
  calc
    (Finset.univ.filter fun i : ι ↦ (u + v) (Sum.inl i) ≠ 0 ∨ (u + v) (Sum.inr i) ≠ 0).card
        ≤ ((Finset.univ.filter fun i : ι ↦ u (Sum.inl i) ≠ 0 ∨ u (Sum.inr i) ≠ 0) ∪
            (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0)).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_contra hnot
          push Not at hnot
          have hu := hnot.1 (Finset.mem_univ i)
          have hv := hnot.2 (Finset.mem_univ i)
          rcases hi.2 with h1 | h2
          · exact h1 (by simp [hu.1, hv.1])
          · exact h2 (by simp [hu.2, hv.2])
    _ ≤ (Finset.univ.filter fun i : ι ↦ u (Sum.inl i) ≠ 0 ∨ u (Sum.inr i) ≠ 0).card +
          (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0).card :=
          Finset.card_union_le _ _

/-- Decomposition of the Hamming weight on `ι ⊕ ι → ZMod 2` into `X`- and `Z`-components. -/
theorem hammingNorm_eq_card_inl_add_card_inr {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    hammingNorm v =
      (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0).card +
        (Finset.univ.filter fun i : ι ↦ v (Sum.inr i) ≠ 0).card := by
  classical
  let sL : Finset (ι ⊕ ι) :=
    (Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩
  let sR : Finset (ι ⊕ ι) :=
    (Finset.univ.filter fun i : ι ↦ v (Sum.inr i) ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩
  have hsum : (Finset.univ.filter fun x : ι ⊕ ι ↦ v x ≠ 0) = sL ∪ sR := by
    ext x; cases x <;> simp [sL, sR]
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, _, h⟩
    cases h
  rw [hammingNorm, hsum, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- The Pauli weight of a binary symplectic vector never exceeds its Hamming weight. -/
theorem symplecticWeight_le_hammingNorm {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    symplecticWeight v ≤ hammingNorm v := by
  classical
  rw [symplecticWeight_def, hammingNorm_eq_card_inl_add_card_inr, Finset.filter_or]
  exact Finset.card_union_le _ _

/-- The Hamming weight of a binary symplectic vector is at most twice its Pauli weight. -/
theorem hammingNorm_le_two_mul_symplecticWeight {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    hammingNorm v ≤ 2 * symplecticWeight v := by
  classical
  rw [hammingNorm_eq_card_inl_add_card_inr, symplecticWeight_def, Finset.filter_or, two_mul]
  exact Nat.add_le_add
    (Finset.card_le_card Finset.subset_union_left)
    (Finset.card_le_card Finset.subset_union_right)

/-- When the `X`- and `Z`-supports are disjoint, Pauli weight coincides with Hamming weight. -/
theorem symplecticWeight_eq_hammingNorm_of_disjoint {ι : Type*} [Fintype ι] {v : ι ⊕ ι → ZMod 2}
    (h : ∀ i : ι, v (Sum.inl i) = 0 ∨ v (Sum.inr i) = 0) :
    symplecticWeight v = hammingNorm v := by
  classical
  rw [symplecticWeight_def, hammingNorm_eq_card_inl_add_card_inr, Finset.filter_or]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [Finset.mem_filter] at h1 h2
  rcases h i with hx | hz
  · exact h1.2 hx
  · exact h2.2 hz

/-- A single-site `X`-basis vector has Pauli weight `1`. -/
@[simp]
theorem symplecticWeight_single_inl {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    symplecticWeight (Pi.single (Sum.inl i) (1 : ZMod 2)) = 1 := by
  rw [symplecticWeight_def]
  let f : ι ⊕ ι → ZMod 2 := Pi.single (Sum.inl i) (1 : ZMod 2)
  have h : (Finset.univ.filter fun j : ι ↦ f (Sum.inl j) ≠ 0 ∨ f (Sum.inr j) ≠ 0) = {i} := by
    ext j
    simp [f, Pi.single_apply, eq_comm]
  rw [h, Finset.card_singleton]

/-- A single-site `Z`-basis vector has Pauli weight `1`. -/
@[simp]
theorem symplecticWeight_single_inr {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    symplecticWeight (Pi.single (Sum.inr i) (1 : ZMod 2)) = 1 := by
  rw [symplecticWeight_def]
  let f : ι ⊕ ι → ZMod 2 := Pi.single (Sum.inr i) (1 : ZMod 2)
  have h : (Finset.univ.filter fun j : ι ↦ f (Sum.inl j) ≠ 0 ∨ f (Sum.inr j) ≠ 0) = {i} := by
    ext j
    simp [f, Pi.single_apply, eq_comm]
  rw [h, Finset.card_singleton]

/-- Pauli weight is invariant under qubit index permutations `e : ι ≃ ι'`. -/
theorem symplecticWeight_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (v : ι' ⊕ ι' → ZMod 2) :
    symplecticWeight (v ∘ Sum.map e e) = symplecticWeight v := by
  rw [symplecticWeight_def, symplecticWeight_def]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro _ _ _ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa [Function.comp_apply] using hj.2⟩

end SymplecticWeight

/-! ### 4. Bridge to the Multi-Qubit Pauli Group -/

section PauliGroupBridge

/-- Canonical embedding of `Bool` into `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Definitional unfolding of `boolToZMod2`. -/
theorem boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := by rfl

/-- Canonical projection of `ZMod 2` onto `Bool`. -/
def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a ≠ 0)

/-- Definitional unfolding of `zmod2ToBool`. -/
theorem zmod2ToBool_def (a : ZMod 2) : zmod2ToBool a = decide (a ≠ 0) := by rfl

/-- `boolToZMod2` sends `false` to `0`. -/
@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

/-- `boolToZMod2` sends `true` to `1`. -/
@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

/-- `zmod2ToBool` sends `0` to `false`. -/
@[simp]
theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by rfl

/-- `zmod2ToBool` sends `1` to `true`. -/
@[simp]
theorem zmod2ToBool_one : zmod2ToBool 1 = true := by rfl

/-- Round-trip identity `zmod2ToBool (boolToZMod2 b) = b`. -/
@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

/-- Round-trip identity `boolToZMod2 (zmod2ToBool a) = a`. -/
@[simp]
theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  fin_cases a <;> rfl

/-- `boolToZMod2` converts boolean `xor` to addition in `ZMod 2`. -/
@[simp]
theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2 b = 0` iff `b = false`. -/
theorem boolToZMod2_eq_zero_iff (b : Bool) : boolToZMod2 b = 0 ↔ b = false := by
  cases b <;> decide

/-- `boolToZMod2 b ≠ 0` iff `b = true`. -/
theorem boolToZMod2_ne_zero_iff (b : Bool) : boolToZMod2 b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- `boolToZMod2` is injective. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 :=
  Function.LeftInverse.injective zmod2ToBool_boolToZMod2

/-- `zmod2ToBool` is injective. -/
theorem zmod2ToBool_injective : Function.Injective zmod2ToBool :=
  Function.LeftInverse.injective boolToZMod2_zmod2ToBool

private lemma two_mul_val_zmod2_add (a b : ZMod 2) :
    (2 : ZMod 4) * ((a + b).val : ZMod 4) =
      (2 : ZMod 4) * (a.val : ZMod 4) + (2 : ZMod 4) * (b.val : ZMod 4) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma two_mul_val_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 4) * ((∑ i ∈ s, f i).val : ZMod 4) =
      ∑ i ∈ s, (2 : ZMod 4) * ((f i).val : ZMod 4) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, two_mul_val_zmod2_add, ih]

private lemma pauliMulPhase_sub_swap (x₁ z₁ x₂ z₂ : Bool) :
    QuantumInformation.pauliMulPhase x₁ z₁ x₂ z₂ -
        QuantumInformation.pauliMulPhase x₂ z₂ x₁ z₁ =
      (2 : ZMod 4) *
        ((boolToZMod2 x₁ * boolToZMod2 z₂ + boolToZMod2 z₁ * boolToZMod2 x₂).val : ZMod 4) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

private lemma two_mul_val_zmod2_eq_zero_iff (a : ZMod 2) :
    (2 : ZMod 4) * (a.val : ZMod 4) = 0 ↔ a = 0 := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl <;> decide

/-- Canonical binary symplectic representation of an element of `QuantumInformation.pauliQubitGroup
n` as a vector in `Fin n ⊕ Fin n → ZMod 2`. -/
noncomputable def pauliToBinary {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    Fin n ⊕ Fin n → ZMod 2 :=
  let p := (QuantumInformation.equivPauliQubitGroup n).symm g
  Sum.elim (fun i ↦ boolToZMod2 (p.2.1 i)) (fun i ↦ boolToZMod2 (p.2.2 i))

/-- Definitional unfolding of `pauliToBinary`. -/
theorem pauliToBinary_def {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliToBinary g =
      let p := (QuantumInformation.equivPauliQubitGroup n).symm g
      Sum.elim (fun i ↦ boolToZMod2 (p.2.1 i)) (fun i ↦ boolToZMod2 (p.2.2 i)) := by rfl

/-- Evaluation of `pauliToBinary` on `pauliNUnitary k x z`. -/
@[simp]
theorem pauliToBinary_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliToBinary ⟨QuantumInformation.pauliNUnitary k x z,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      Sum.elim (fun i ↦ boolToZMod2 (x i)) (fun i ↦ boolToZMod2 (z i)) := by
  simp [pauliToBinary_def]

/-- Evaluation of the `X`-block of `pauliToBinary g`. -/
@[simp]
theorem pauliToBinary_apply_inl {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) (i : Fin n) :
    pauliToBinary g (Sum.inl i) =
      boolToZMod2 (((QuantumInformation.equivPauliQubitGroup n).symm g).2.1 i) := by
  rw [pauliToBinary_def]
  rfl

/-- Evaluation of the `Z`-block of `pauliToBinary g`. -/
@[simp]
theorem pauliToBinary_apply_inr {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) (i : Fin n) :
    pauliToBinary g (Sum.inr i) =
      boolToZMod2 (((QuantumInformation.equivPauliQubitGroup n).symm g).2.2 i) := by
  rw [pauliToBinary_def]
  rfl

private lemma equivPauliQubitGroup_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    QuantumInformation.equivPauliQubitGroup n (k, x, z) =
      ⟨QuantumInformation.pauliNUnitary k x z,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ :=
  Subtype.ext (QuantumInformation.equivPauliQubitGroup_apply (k, x, z))

/-- The identity element of `pauliQubitGroup n` maps to `0`. -/
@[simp]
theorem pauliToBinary_one {n : ℕ} :
    pauliToBinary (1 : ↥(QuantumInformation.pauliQubitGroup n)) = 0 := by
  have h1 : (1 : ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨QuantumInformation.pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ :=
    Subtype.ext QuantumInformation.pauliNUnitary_zero_false_false.symm
  rw [h1, pauliToBinary_pauliNUnitary]
  ext s; cases s <;> simp

/-- `pauliToBinary` sends group multiplication in `pauliQubitGroup n` to vector addition in
`Fin n ⊕ Fin n → ZMod 2`. -/
theorem pauliToBinary_mul {n : ℕ} (g h : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliToBinary (g * h) = pauliToBinary g + pauliToBinary h := by
  obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective g
  obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective h
  rw [equivPauliQubitGroup_mk, equivPauliQubitGroup_mk]
  have hmul :
      (⟨QuantumInformation.pauliNUnitary k₁ x₁ z₁,
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :
          ↥(QuantumInformation.pauliQubitGroup n)) *
        ⟨QuantumInformation.pauliNUnitary k₂ x₂ z₂,
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ =
        ⟨QuantumInformation.pauliNUnitary
            (k₁ + k₂ + ∑ i : Fin n, QuantumInformation.pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
            (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)),
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
    Subtype.ext (QuantumInformation.pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)
  rw [hmul, pauliToBinary_pauliNUnitary, pauliToBinary_pauliNUnitary, pauliToBinary_pauliNUnitary]
  ext s; cases s <;> simp

/-- Inverses in `pauliQubitGroup n` have the same binary symplectic vector. -/
@[simp]
theorem pauliToBinary_inv {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliToBinary g⁻¹ = pauliToBinary g := by
  obtain ⟨⟨k, x, z⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective g
  rw [equivPauliQubitGroup_mk]
  have hinv :
      (⟨QuantumInformation.pauliNUnitary k x z,
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ :
          ↥(QuantumInformation.pauliQubitGroup n))⁻¹ =
        ⟨QuantumInformation.pauliNUnitary (-k) x z,
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup (-k) x z⟩ :=
    Subtype.ext (QuantumInformation.pauliNUnitary_inv k x z)
  rw [hinv, pauliToBinary_pauliNUnitary, pauliToBinary_pauliNUnitary]

/-- `pauliToBinary` is surjective onto `Fin n ⊕ Fin n → ZMod 2`. -/
theorem pauliToBinary_surjective {n : ℕ} :
    Function.Surjective (pauliToBinary (n := n)) := by
  intro v
  refine ⟨⟨QuantumInformation.pauliNUnitary 0
      (fun i ↦ zmod2ToBool (v (Sum.inl i))) (fun i ↦ zmod2ToBool (v (Sum.inr i))),
    QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩, ?_⟩
  rw [pauliToBinary_pauliNUnitary]
  ext s; cases s <;> simp

/-- The kernel of `pauliToBinary` consists precisely of the scalar phase elements `i^k I`. -/
theorem pauliToBinary_eq_zero_iff {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliToBinary g = 0 ↔
      ∃ k : ZMod 4, g =
        ⟨QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := by
  obtain ⟨⟨k, x, z⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective g
  rw [equivPauliQubitGroup_mk, pauliToBinary_pauliNUnitary]
  constructor
  · intro h
    have hx : x = fun _ ↦ false := funext fun i ↦ by
      have hi := congrFun h (Sum.inl i)
      simpa [boolToZMod2_eq_zero_iff] using hi
    have hz : z = fun _ ↦ false := funext fun i ↦ by
      have hi := congrFun h (Sum.inr i)
      simpa [boolToZMod2_eq_zero_iff] using hi
    exact ⟨k, by subst hx; subst hz; rfl⟩
  · rintro ⟨k', hk'⟩
    have hval : QuantumInformation.pauliNUnitary k x z =
        QuantumInformation.pauliNUnitary k' (fun _ ↦ false) (fun _ ↦ false) :=
      congrArg Subtype.val hk'
    have hinj := @QuantumInformation.pauliNUnitary_injective n (k, x, z)
      (k', fun _ ↦ false, fun _ ↦ false) hval
    simp only [Prod.mk.injEq] at hinj
    rcases hinj with ⟨_, hx, hz⟩
    subst hx; subst hz
    ext s; cases s <;> simp

/-- Exact phase commutation law for $n$-qubit Pauli unitaries: swapping two Pauli operators
introduces the scalar phase `i^(2 * ⟨u, v⟩_s) = (-1)^(⟨u, v⟩_s)`, so any two Pauli operators
either commute or anticommute. -/
theorem pauliNUnitary_mul_swap_phase {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    QuantumInformation.pauliNUnitary k₁ x₁ z₁ * QuantumInformation.pauliNUnitary k₂ x₂ z₂ =
      QuantumInformation.pauliNUnitary
        ((2 : ZMod 4) * ((symplecticInner
          (Sum.elim (fun i ↦ boolToZMod2 (x₁ i)) (fun i ↦ boolToZMod2 (z₁ i)))
          (Sum.elim (fun i ↦ boolToZMod2 (x₂ i)) (fun i ↦ boolToZMod2 (z₂ i)))).val : ZMod 4))
        (fun _ ↦ false) (fun _ ↦ false) *
      (QuantumInformation.pauliNUnitary k₂ x₂ z₂ * QuantumInformation.pauliNUnitary k₁ x₁ z₁) := by
  rw [QuantumInformation.pauliNUnitary_mul, QuantumInformation.pauliNUnitary_mul,
    QuantumInformation.pauliNUnitary_mul]
  have hphase_diff :
      (∑ i : Fin n, QuantumInformation.pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) -
        (∑ i : Fin n, QuantumInformation.pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
        (2 : ZMod 4) * ((symplecticInner
          (Sum.elim (fun i ↦ boolToZMod2 (x₁ i)) (fun i ↦ boolToZMod2 (z₁ i)))
          (Sum.elim (fun i ↦ boolToZMod2 (x₂ i)) (fun i ↦ boolToZMod2 (z₂ i)))).val : ZMod 4) := by
    rw [← Finset.sum_sub_distrib, symplecticInner_eq_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [two_mul_val_zmod2_sum]
    exact Finset.sum_congr rfl fun i _ ↦ pauliMulPhase_sub_swap (x₁ i) (z₁ i) (x₂ i) (z₂ i)
  have hzero :
      ∀ i : Fin n,
        QuantumInformation.pauliMulPhase false false (xor (x₂ i) (x₁ i)) (xor (z₂ i) (z₁ i)) = 0 :=
    fun i ↦ QuantumInformation.pauliMulPhase_false_false_left _ _
  simp_rw [hzero, Finset.sum_const_zero, Bool.false_xor]
  congr 1
  · rw [← hphase_diff]; ring
  · funext i; exact Bool.xor_comm (x₁ i) (x₂ i)
  · funext i; exact Bool.xor_comm (z₁ i) (z₂ i)

/-- Two $n$-qubit Pauli unitaries commute iff the symplectic inner product of their binary
vectors vanishes. -/
theorem pauliNUnitary_commute_iff {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    QuantumInformation.pauliNUnitary k₁ x₁ z₁ * QuantumInformation.pauliNUnitary k₂ x₂ z₂ =
      QuantumInformation.pauliNUnitary k₂ x₂ z₂ * QuantumInformation.pauliNUnitary k₁ x₁ z₁ ↔
      symplecticInner
        (Sum.elim (fun i ↦ boolToZMod2 (x₁ i)) (fun i ↦ boolToZMod2 (z₁ i)))
        (Sum.elim (fun i ↦ boolToZMod2 (x₂ i)) (fun i ↦ boolToZMod2 (z₂ i))) = 0 := by
  let s : ZMod 2 := symplecticInner
    (Sum.elim (fun i ↦ boolToZMod2 (x₁ i)) (fun i ↦ boolToZMod2 (z₁ i)))
    (Sum.elim (fun i ↦ boolToZMod2 (x₂ i)) (fun i ↦ boolToZMod2 (z₂ i)))
  rw [pauliNUnitary_mul_swap_phase k₁ k₂ x₁ z₁ x₂ z₂]
  change QuantumInformation.pauliNUnitary ((2 : ZMod 4) * (s.val : ZMod 4))
      (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) *
      (QuantumInformation.pauliNUnitary k₂ x₂ z₂ * QuantumInformation.pauliNUnitary k₁ x₁ z₁) =
      QuantumInformation.pauliNUnitary k₂ x₂ z₂ * QuantumInformation.pauliNUnitary k₁ x₁ z₁ ↔
      s = 0
  constructor
  · intro h
    have hmul :
        QuantumInformation.pauliNUnitary ((2 : ZMod 4) * (s.val : ZMod 4))
          (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) =
        QuantumInformation.pauliNUnitary 0 (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) := by
      rw [QuantumInformation.pauliNUnitary_zero_false_false]
      exact mul_right_cancel (h.trans (one_mul _).symm)
    have hk : (2 : ZMod 4) * (s.val : ZMod 4) = 0 :=
      congrArg Prod.fst (@QuantumInformation.pauliNUnitary_injective n
        ((2 : ZMod 4) * (s.val : ZMod 4), fun _ ↦ false, fun _ ↦ false)
        (0, fun _ ↦ false, fun _ ↦ false) hmul)
    exact (two_mul_val_zmod2_eq_zero_iff s).mp hk
  · intro h
    rw [h]
    simp

/-- Two elements of `QuantumInformation.pauliQubitGroup n` commute iff the binary symplectic inner
product of their `pauliToBinary` images vanishes. -/
theorem commute_pauliQubitGroup_iff_symplecticInner_eq_zero {n : ℕ}
    (g h : ↥(QuantumInformation.pauliQubitGroup n)) :
    g * h = h * g ↔ symplecticInner (pauliToBinary g) (pauliToBinary h) = 0 := by
  obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective g
  obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective h
  rw [equivPauliQubitGroup_mk, equivPauliQubitGroup_mk, pauliToBinary_pauliNUnitary,
    pauliToBinary_pauliNUnitary, ← pauliNUnitary_commute_iff k₁ k₂ x₁ z₁ x₂ z₂]
  exact ⟨fun heq ↦ congrArg Subtype.val heq, fun heq ↦ Subtype.ext heq⟩

/-- Pauli weight of an element of `QuantumInformation.pauliQubitGroup n`, defined as the number of
qubits on which it acts nontrivially. -/
noncomputable def pauliGroupWeight {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) : ℕ :=
  symplecticWeight (pauliToBinary g)

/-- Definitional unfolding of `pauliGroupWeight`. -/
theorem pauliGroupWeight_def {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliGroupWeight g = symplecticWeight (pauliToBinary g) := by rfl

/-- The identity element of `pauliQubitGroup n` has Pauli weight `0`. -/
@[simp]
theorem pauliGroupWeight_one {n : ℕ} :
    pauliGroupWeight (1 : ↥(QuantumInformation.pauliQubitGroup n)) = 0 := by
  rw [pauliGroupWeight_def, pauliToBinary_one, symplecticWeight_zero]

/-- Inverses in `pauliQubitGroup n` have the same Pauli weight. -/
@[simp]
theorem pauliGroupWeight_inv {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliGroupWeight g⁻¹ = pauliGroupWeight g := by
  rw [pauliGroupWeight_def, pauliGroupWeight_def, pauliToBinary_inv]

/-- Subadditivity of `pauliGroupWeight` under Pauli group multiplication. -/
theorem pauliGroupWeight_mul_le {n : ℕ} (g h : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliGroupWeight (g * h) ≤ pauliGroupWeight g + pauliGroupWeight h := by
  rw [pauliGroupWeight_def, pauliGroupWeight_def, pauliGroupWeight_def, pauliToBinary_mul]
  exact symplecticWeight_add_le (pauliToBinary g) (pauliToBinary h)

/-- The Pauli weight of an $n$-qubit Pauli operator is at most `n`. -/
theorem pauliGroupWeight_le {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliGroupWeight g ≤ n := by
  rw [pauliGroupWeight_def]
  simpa using symplecticWeight_le_card (pauliToBinary g)

/-- An $n$-qubit Pauli operator has Pauli weight `0` iff it is a scalar phase multiple of `1`. -/
theorem pauliGroupWeight_eq_zero_iff {n : ℕ} (g : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliGroupWeight g = 0 ↔
      ∃ k : ZMod 4, g =
        ⟨QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := by
  rw [pauliGroupWeight_def, symplecticWeight_eq_zero_iff, pauliToBinary_eq_zero_iff]

end PauliGroupBridge

end QuantumCode
