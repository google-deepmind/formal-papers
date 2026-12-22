module

public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Kronecker
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Tensor-Product Endomorphisms, Sylvester Operators, and Integral Separation Witnesses

Matrix and basis-free Sylvester operator determinants, characteristic polynomials, and
unconditional bidirectional Sylvester–Rosenblum coprimality criteria over arbitrary commutative
rings, tensor-product and Kronecker-sum endomorphism resultant and split formulas on finite free
modules, and `2 × 2` integral vs. rational Sylvester invertibility separation and unimodular
witnesses.

## Main declarations

* `Matrix.det_sylvesterMap_eq_resultant`, `Matrix.det_sylvesterMap_eq_resultant_of_nontrivial`,
  `Matrix.charpoly_sylvesterMap_eq_resultant`,
  `Matrix.bijective_sylvesterMap_iff_isCoprime_charpoly`,
  `Matrix.isUnit_sylvesterMap_iff_isCoprime_charpoly`,
  `Matrix.surjective_sylvesterMap_iff_isCoprime_charpoly`,
  `Matrix.isUnit_resultant_charpoly_iff_isCoprime`: universal resultant formulas and unconditional
  coprimality criteria for `Matrix.sylvesterMap`.
* `LinearMap.toMatrix_tensorProduct_map`, `LinearMap.toMatrix_rTensor`,
  `LinearMap.toMatrix_lTensor`, `LinearMap.charpoly_tensorProduct_map_eq_resultant`,
  `LinearMap.reverse_charpoly_tensorProduct_map_eq_resultant`,
  `LinearMap.det_rTensor_add_lTensor_eq_resultant`,
  `LinearMap.det_rTensor_sub_lTensor_eq_resultant`,
  `LinearMap.charpoly_rTensor_add_lTensor_eq_resultant`,
  `LinearMap.charpoly_rTensor_sub_lTensor_eq_resultant`,
  `LinearMap.charpoly_tensorProduct_map_of_splits`,
  `LinearMap.charpoly_rTensor_add_lTensor_of_splits`,
  `LinearMap.charpoly_rTensor_sub_lTensor_of_splits`: basis-free tensor-product and Kronecker-sum
  characteristic polynomials and determinants on finite free modules.
* `LinearMap.homSylvester`, `LinearMap.homSylvester_def`, `LinearMap.homSylvester_apply`,
  `LinearMap.homSylvester_zero_zero`, `LinearMap.conj_toMatrix_homSylvester`,
  `LinearMap.det_homSylvester_eq_resultant`,
  `LinearMap.det_homSylvester_eq_resultant_of_nontrivial`,
  `LinearMap.charpoly_homSylvester_eq_resultant`,
  `LinearMap.bijective_homSylvester_iff_isCoprime_charpoly`,
  `LinearMap.isUnit_homSylvester_iff_isCoprime_charpoly`,
  `LinearMap.surjective_homSylvester_iff_isCoprime_charpoly`: basis-free homomorphism-space
  Sylvester operator and its resultant and coprimality equivalences.
* `Matrix.unimodularSylvesterInt`, `Matrix.unimodularSylvesterInt_def`,
  `Matrix.unimodularSylvesterInt_apply`, `Matrix.det_sylvesterMap_two_smul_one_zero_fin_two`,
  `Matrix.injective_sylvesterMap_two_smul_one_zero_fin_two`,
  `Matrix.bijective_sylvesterMap_two_smul_one_zero_rat_fin_two`,
  `Matrix.not_isCoprime_charpoly_two_smul_one_zero_fin_two`,
  `Matrix.not_surjective_sylvesterMap_two_smul_one_zero_fin_two`,
  `Matrix.charpoly_unimodularSylvesterInt`,
  `Matrix.isCoprime_charpoly_unimodularSylvesterInt_zero`,
  `Matrix.det_sylvesterMap_unimodularSylvesterInt_zero`,
  `Matrix.bijective_sylvesterMap_unimodularSylvesterInt_zero`,
  `Matrix.exists_sylvesterMap_int_rat_separation_witnesses`: `2 × 2` integral vs. rational
  Sylvester invertibility separation and unimodular witnesses.
-/

public section

/-! ### 1. Sylvester operator determinant, characteristic polynomial, and coprimality -/

namespace Matrix

open Polynomial
open scoped Kronecker

section SylvesterResultant

private lemma reindex_prodComm_sub_kronecker_transpose {m n R : Type*}
    [DecidableEq m] [DecidableEq n] [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    ((1 : Matrix n n R) ⊗ₖ A - Bᵀ ⊗ₖ (1 : Matrix m m R)).reindex
      (Equiv.prodComm n m) (Equiv.prodComm n m) =
      A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.one_apply]

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Universal Sylvester determinant formula.** Over any commutative ring `R`, the determinant of
the Sylvester linear operator `X ↦ A * X - X * B` on `Matrix m n R` is the Sylvester resultant of
`A.charpoly` and `B.charpoly` with degree bounds `|m|` and `|n|`. -/
theorem det_sylvesterMap_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    LinearMap.det (A.sylvesterMap B) =
      A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) := by
  have hconj : LinearMap.det ((vecLinearEquiv R).conj (A.sylvesterMap B)) =
      LinearMap.det (A.sylvesterMap B) := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [← hconj, conj_vecLinearEquiv_sylvesterMap, det_mulVecLin,
    ← det_reindex_self (Equiv.prodComm n m), reindex_prodComm_sub_kronecker_transpose,
    det_kronecker_sub_eq_resultant, charpoly_transpose]

/-- Over a nontrivial commutative ring `R`, `LinearMap.det (A.sylvesterMap B)` equals the
unbounded Sylvester resultant `A.charpoly.resultant B.charpoly`. -/
theorem det_sylvesterMap_eq_resultant_of_nontrivial [Nontrivial R]
    (A : Matrix m m R) (B : Matrix n n R) :
    LinearMap.det (A.sylvesterMap B) = A.charpoly.resultant B.charpoly := by
  rw [det_sylvesterMap_eq_resultant, ← charpoly_natDegree_eq_dim A,
    ← charpoly_natDegree_eq_dim B]

/-- **Universal Sylvester characteristic polynomial formula.** Over any commutative ring `R`,
`(A.sylvesterMap B).charpoly = (-1) ^ (|m| * |n|) * Res_X(χ_A(X), χ_B(X - T))` with degree bounds
`|m|` and `|n|`. -/
theorem charpoly_sylvesterMap_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A.sylvesterMap B).charpoly =
      (-1) ^ (Fintype.card m * Fintype.card n) *
        (A.charpoly.map C).resultant ((B.charpoly.map C).comp (X - C X))
          (Fintype.card m) (Fintype.card n) := by
  rw [← (vecLinearEquiv R).charpoly_conj (A.sylvesterMap B),
    conj_vecLinearEquiv_sylvesterMap, charpoly_mulVecLin,
    ← charpoly_reindex (Equiv.prodComm n m), reindex_prodComm_sub_kronecker_transpose,
    charpoly_kronecker_sub_eq_resultant, charpoly_transpose]

end SylvesterResultant

section SylvesterCoprime
variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Unconditional bidirectional Sylvester–Rosenblum theorem.** Over any commutative ring `R`
(including rings with zero divisors and nilpotents), `A.sylvesterMap B` is bijective on
`Matrix m n R` if and only if `A.charpoly` and `B.charpoly` are coprime in `R[X]`. -/
theorem bijective_sylvesterMap_iff_isCoprime_charpoly (A : Matrix m m R) (B : Matrix n n R) :
    Function.Bijective (A.sylvesterMap B) ↔ IsCoprime A.charpoly B.charpoly := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ Function.bijective_of_subsingleton _⟩
    rw [Subsingleton.elim A.charpoly 1]; exact isCoprime_one_left
  | inr _ =>
    rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det,
      det_sylvesterMap_eq_resultant_of_nontrivial, isUnit_resultant_iff_isCoprime A.charpoly_monic]

/-- Over any commutative ring `R`, `A.sylvesterMap B` is a unit in `Module.End R (Matrix m n R)`
if and only if `A.charpoly` and `B.charpoly` are coprime in `R[X]`. -/
theorem isUnit_sylvesterMap_iff_isCoprime_charpoly (A : Matrix m m R) (B : Matrix n n R) :
    IsUnit (A.sylvesterMap B) ↔ IsCoprime A.charpoly B.charpoly := by
  rw [Module.End.isUnit_iff, bijective_sylvesterMap_iff_isCoprime_charpoly]

/-- By Orzech rigidity on finite free modules, surjectivity of `A.sylvesterMap B` over any
commutative ring `R` is equivalent to coprimality of `A.charpoly` and `B.charpoly`. -/
theorem surjective_sylvesterMap_iff_isCoprime_charpoly (A : Matrix m m R) (B : Matrix n n R) :
    Function.Surjective (A.sylvesterMap B) ↔ IsCoprime A.charpoly B.charpoly := by
  rw [← bijective_sylvesterMap_iff_isCoprime_charpoly]
  exact ⟨OrzechProperty.bijective_of_surjective_endomorphism (A.sylvesterMap B),
    Function.Bijective.surjective⟩

/-- Over any commutative ring `R`, `IsUnit (A.charpoly.resultant B.charpoly (Fintype.card m)
(Fintype.card n))` is equivalent to coprimality of `A.charpoly` and `B.charpoly`. -/
theorem isUnit_resultant_charpoly_iff_isCoprime (A : Matrix m m R) (B : Matrix n n R) :
    IsUnit (A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n)) ↔
      IsCoprime A.charpoly B.charpoly := by
  rw [← det_sylvesterMap_eq_resultant, ← LinearMap.isUnit_iff_isUnit_det,
    isUnit_sylvesterMap_iff_isCoprime_charpoly]

end SylvesterCoprime

end Matrix

/-! ### 2. Basis-free tensor-product, Kronecker-sum, and Hom Sylvester operators -/

namespace LinearMap

open Matrix Polynomial
open scoped TensorProduct Kronecker

section ToMatrixTensor
variable {R M₁ M₂ N₁ N₂ ι₁ ι₂ κ₁ κ₂ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
  [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Finite κ₂]

/-- In a tensor-product basis `bM₁.tensorProduct bN₁` and `bM₂.tensorProduct bN₂`, the matrix of
`TensorProduct.map f g` is the Kronecker product `toMatrix bM₁ bM₂ f ⊗ₖ toMatrix bN₁ bN₂ g`. -/
theorem toMatrix_tensorProduct_map (bM₁ : Module.Basis ι₁ R M₁) (bM₂ : Module.Basis ι₂ R M₂)
    (bN₁ : Module.Basis κ₁ R N₁) (bN₂ : Module.Basis κ₂ R N₂)
    (f : M₁ →ₗ[R] M₂) (g : N₁ →ₗ[R] N₂) :
    toMatrix (bM₁.tensorProduct bN₁) (bM₂.tensorProduct bN₂) (TensorProduct.map f g) =
      toMatrix bM₁ bM₂ f ⊗ₖ toMatrix bN₁ bN₂ g := by
  ext ⟨i₂, j₂⟩ ⟨i₁, j₁⟩
  simp [toMatrix_apply, mul_comm]

/-- In `bM₁.tensorProduct bN`, the matrix of `f.rTensor N` is `toMatrix bM₁ bM₂ f ⊗ₖ 1`. -/
theorem toMatrix_rTensor (bM₁ : Module.Basis ι₁ R M₁) (bM₂ : Module.Basis ι₂ R M₂)
    (bN : Module.Basis κ₁ R N₁) (f : M₁ →ₗ[R] M₂) :
    toMatrix (bM₁.tensorProduct bN) (bM₂.tensorProduct bN) (f.rTensor N₁) =
      toMatrix bM₁ bM₂ f ⊗ₖ (1 : Matrix κ₁ κ₁ R) := by
  rw [rTensor_def, toMatrix_tensorProduct_map, toMatrix_id]

/-- In `bM.tensorProduct bN₁`, the matrix of `g.lTensor M` is `1 ⊗ₖ toMatrix bN₁ bN₂ g`. -/
theorem toMatrix_lTensor (bM : Module.Basis ι₁ R M₁) (bN₁ : Module.Basis κ₁ R N₁)
    (bN₂ : Module.Basis κ₂ R N₂) (g : N₁ →ₗ[R] N₂) :
    toMatrix (bM.tensorProduct bN₁) (bM.tensorProduct bN₂) (g.lTensor M₁) =
      (1 : Matrix ι₁ ι₁ R) ⊗ₖ toMatrix bN₁ bN₂ g := by
  rw [lTensor_def, toMatrix_tensorProduct_map, toMatrix_id]

end ToMatrixTensor

section TensorCharpolyCommRing
variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- **Resultant formula for `TensorProduct.map f g`** on finite free modules over any commutative
ring `R`. -/
theorem charpoly_tensorProduct_map_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    (TensorProduct.map f g).charpoly =
      (f.charpoly.map C).resultant
        (homogenizeRev (Module.finrank R N) (g.charpoly.reflect (Module.finrank R N)))
        (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← charpoly_toMatrix (TensorProduct.map f g)
      ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    toMatrix_tensorProduct_map, charpoly_kronecker_eq_resultant, charpoly_toMatrix,
    charpolyRev_eq_reflect, charpoly_toMatrix, Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_chooseBasisIndex]

/-- **Reversed characteristic polynomial of `TensorProduct.map f g`** as a Sylvester resultant on
finite free modules over any commutative ring `R`. -/
theorem reverse_charpoly_tensorProduct_map_eq_resultant (f : Module.End R M)
    (g : Module.End R N) :
    (TensorProduct.map f g).charpoly.reverse =
      (f.charpoly.map C).resultant ((g.charpoly.reverse.map C).comp (C X * X))
        (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← charpoly_toMatrix (TensorProduct.map f g)
      ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    Matrix.reverse_charpoly, toMatrix_tensorProduct_map, charpolyRev_kronecker_eq_resultant,
    charpoly_toMatrix, ← Matrix.reverse_charpoly, charpoly_toMatrix,
    Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_chooseBasisIndex]

/-- **Determinant of the Kronecker sum `f.rTensor N + g.lTensor M`** on finite free modules as a
Sylvester resultant over any commutative ring `R`. -/
theorem det_rTensor_add_lTensor_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (f.rTensor N + g.lTensor M) =
      f.charpoly.resultant ((-g).charpoly) (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← det_toMatrix ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    map_add, toMatrix_rTensor, toMatrix_lTensor, ← kroneckerSum_def,
    det_kroneckerSum_eq_resultant, charpoly_toMatrix, ← map_neg, charpoly_toMatrix,
    Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_chooseBasisIndex]

/-- **Determinant of the Kronecker difference `f.rTensor N - g.lTensor M`** on finite free modules
as the Sylvester resultant `Res(χ_f, χ_g)` over any commutative ring `R`. -/
theorem det_rTensor_sub_lTensor_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (f.rTensor N - g.lTensor M) =
      f.charpoly.resultant g.charpoly (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← det_toMatrix ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    map_sub, toMatrix_rTensor, toMatrix_lTensor, det_kronecker_sub_eq_resultant,
    charpoly_toMatrix, charpoly_toMatrix, Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_chooseBasisIndex]

/-- **Characteristic polynomial of `f.rTensor N + g.lTensor M`** on finite free modules as a
Sylvester resultant over any commutative ring `R`. -/
theorem charpoly_rTensor_add_lTensor_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    (f.rTensor N + g.lTensor M).charpoly =
      (f.charpoly.map C).resultant ((g.charpoly.map C).comp (C X - X))
        (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← charpoly_toMatrix (f.rTensor N + g.lTensor M)
      ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    map_add, toMatrix_rTensor, toMatrix_lTensor, ← kroneckerSum_def,
    charpoly_kroneckerSum_eq_resultant, charpoly_toMatrix, charpoly_toMatrix,
    Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_chooseBasisIndex]

/-- **Characteristic polynomial of `f.rTensor N - g.lTensor M`** on finite free modules as a
Sylvester resultant over any commutative ring `R`. -/
theorem charpoly_rTensor_sub_lTensor_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    (f.rTensor N - g.lTensor M).charpoly =
      (-1) ^ (Module.finrank R M * Module.finrank R N) *
        (f.charpoly.map C).resultant ((g.charpoly.map C).comp (X - C X))
          (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← charpoly_toMatrix (f.rTensor N - g.lTensor M)
      ((Module.Free.chooseBasis R M).tensorProduct (Module.Free.chooseBasis R N)),
    map_sub, toMatrix_rTensor, toMatrix_lTensor, charpoly_kronecker_sub_eq_resultant,
    charpoly_toMatrix, charpoly_toMatrix, Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_chooseBasisIndex]

end TensorCharpolyCommRing

section TensorCharpolySplits
variable {K M N : Type*} [CommRing K] [IsDomain K]
  [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N]

/-- Over an integral domain `K`, when `f.charpoly` and `g.charpoly` split, the characteristic
polynomial of `TensorProduct.map f g` factors over all products `α * β` of characteristic roots. -/
theorem charpoly_tensorProduct_map_of_splits {f : Module.End K M} {g : Module.End K N}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly =
      ((f.charpoly.roots ×ˢ g.charpoly.roots).map fun pq ↦ X - C (pq.1 * pq.2)).prod := by
  classical
  rw [← charpoly_toMatrix (TensorProduct.map f g)
      ((Module.Free.chooseBasis K M).tensorProduct (Module.Free.chooseBasis K N)),
    toMatrix_tensorProduct_map,
    charpoly_kronecker_of_splits (by rwa [charpoly_toMatrix]) (by rwa [charpoly_toMatrix]),
    charpoly_toMatrix, charpoly_toMatrix]

/-- Over an integral domain `K`, when `f.charpoly` and `g.charpoly` split, the characteristic
polynomial of `f.rTensor N + g.lTensor M` factors over all sums `α + β` of characteristic roots. -/
theorem charpoly_rTensor_add_lTensor_of_splits {f : Module.End K M} {g : Module.End K N}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (f.rTensor N + g.lTensor M).charpoly =
      ((f.charpoly.roots ×ˢ g.charpoly.roots).map fun pq ↦ X - C (pq.1 + pq.2)).prod := by
  classical
  rw [← charpoly_toMatrix (f.rTensor N + g.lTensor M)
      ((Module.Free.chooseBasis K M).tensorProduct (Module.Free.chooseBasis K N)),
    map_add, toMatrix_rTensor, toMatrix_lTensor, ← kroneckerSum_def,
    charpoly_kroneckerSum_of_splits (by rwa [charpoly_toMatrix]) (by rwa [charpoly_toMatrix]),
    charpoly_toMatrix, charpoly_toMatrix]

/-- Over an integral domain `K`, when `f.charpoly` and `g.charpoly` split, the characteristic
polynomial of `f.rTensor N - g.lTensor M` factors over all differences `α - β` of characteristic
roots. -/
theorem charpoly_rTensor_sub_lTensor_of_splits {f : Module.End K M} {g : Module.End K N}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (f.rTensor N - g.lTensor M).charpoly =
      ((f.charpoly.roots ×ˢ g.charpoly.roots).map fun pq ↦ X - C (pq.1 - pq.2)).prod := by
  classical
  rw [← charpoly_toMatrix (f.rTensor N - g.lTensor M)
      ((Module.Free.chooseBasis K M).tensorProduct (Module.Free.chooseBasis K N)),
    map_sub, toMatrix_rTensor, toMatrix_lTensor,
    charpoly_kronecker_sub_of_splits (by rwa [charpoly_toMatrix]) (by rwa [charpoly_toMatrix]),
    charpoly_toMatrix, charpoly_toMatrix]

end TensorCharpolySplits

section HomSylvester

section RingDef
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The basis-free homomorphism-space Sylvester operator `h ↦ f ∘ₗ h - h ∘ₗ g` on `N →ₗ[R] M`
associated to endomorphisms `f : Module.End R M` and `g : Module.End R N`. -/
def homSylvester (f : Module.End R M) (g : Module.End R N) :
    (N →ₗ[R] M) →ₗ[R] (N →ₗ[R] M) :=
  f.compRight R - g.lcomp R M

/-- Definitional expansion of `LinearMap.homSylvester`. -/
theorem homSylvester_def (f : Module.End R M) (g : Module.End R N) :
    homSylvester f g = f.compRight R - g.lcomp R M := by rfl

/-- Pointwise evaluation formula for `LinearMap.homSylvester`. -/
@[simp, grind =] theorem homSylvester_apply (f : Module.End R M) (g : Module.End R N)
    (h : N →ₗ[R] M) : homSylvester f g h = f ∘ₗ h - h ∘ₗ g := by rfl

/-- The Sylvester operator attached to zero endomorphisms is zero. -/
@[simp, grind =] theorem homSylvester_zero_zero :
    homSylvester (0 : Module.End R M) (0 : Module.End R N) = 0 := by ext h x; simp

/-- Conjugating `LinearMap.homSylvester f g` by `LinearMap.toMatrix bN bM` yields
`Matrix.sylvesterMap (toMatrix bM bM f) (toMatrix bN bN g)`. -/
theorem conj_toMatrix_homSylvester {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (bM : Module.Basis m R M) (bN : Module.Basis n R N)
    (f : Module.End R M) (g : Module.End R N) :
    (toMatrix bN bM).conj (homSylvester f g) =
      (toMatrix bM bM f).sylvesterMap (toMatrix bN bN g) := by
  apply LinearMap.ext; intro X
  rw [LinearEquiv.conj_apply_apply, homSylvester_apply, map_sub, toMatrix_comp bN bM bM,
    toMatrix_comp bN bN bM, LinearEquiv.apply_symm_apply, sylvesterMap_apply]

end RingDef

section FiniteFree
variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- **Determinant of `LinearMap.homSylvester`** on finite free modules as the Sylvester resultant of
`f.charpoly` and `g.charpoly`. -/
theorem det_homSylvester_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (homSylvester f g) =
      f.charpoly.resultant g.charpoly (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  let e := toMatrix (Module.Free.chooseBasis R N) (Module.Free.chooseBasis R M)
  have hconj : LinearMap.det (e.conj (homSylvester f g)) = LinearMap.det (homSylvester f g) := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [← hconj, conj_toMatrix_homSylvester, det_sylvesterMap_eq_resultant, charpoly_toMatrix,
    charpoly_toMatrix, Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_chooseBasisIndex]

/-- Over a nontrivial commutative ring `R`, `LinearMap.det (homSylvester f g)` equals the unbounded
Sylvester resultant `f.charpoly.resultant g.charpoly`. -/
theorem det_homSylvester_eq_resultant_of_nontrivial [Nontrivial R]
    (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (homSylvester f g) = f.charpoly.resultant g.charpoly := by
  rw [det_homSylvester_eq_resultant, ← charpoly_natDegree f, ← charpoly_natDegree g]

/-- **Characteristic polynomial of `LinearMap.homSylvester`** on finite free modules as a Sylvester
resultant over any commutative ring `R`. -/
theorem charpoly_homSylvester_eq_resultant (f : Module.End R M) (g : Module.End R N) :
    (homSylvester f g).charpoly =
      (-1) ^ (Module.finrank R M * Module.finrank R N) *
        (f.charpoly.map C).resultant ((g.charpoly.map C).comp (X - C X))
          (Module.finrank R M) (Module.finrank R N) := by
  classical
  nontriviality R
  rw [← (toMatrix (Module.Free.chooseBasis R N) (Module.Free.chooseBasis R M)).charpoly_conj
      (homSylvester f g),
    conj_toMatrix_homSylvester, charpoly_sylvesterMap_eq_resultant, charpoly_toMatrix,
    charpoly_toMatrix, Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_chooseBasisIndex]

/-- **Basis-free unconditional Sylvester–Rosenblum theorem**: on finite free modules over any
commutative ring `R`, `LinearMap.homSylvester f g` is bijective if and only if `f.charpoly` and
`g.charpoly` are coprime in `R[X]`. -/
theorem bijective_homSylvester_iff_isCoprime_charpoly (f : Module.End R M) (g : Module.End R N) :
    Function.Bijective (homSylvester f g) ↔ IsCoprime f.charpoly g.charpoly := by
  classical
  let e := toMatrix (Module.Free.chooseBasis R N) (Module.Free.chooseBasis R M)
  have hbij : Function.Bijective (e.conj (homSylvester f g)) ↔
      Function.Bijective (homSylvester f g) := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.coe_comp, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, Function.Bijective.of_comp_iff'
          e.bijective,
      e.symm.bijective.of_comp_iff]
  rw [← hbij, conj_toMatrix_homSylvester, bijective_sylvesterMap_iff_isCoprime_charpoly,
    charpoly_toMatrix, charpoly_toMatrix]

/-- On finite free modules over any commutative ring `R`, `LinearMap.homSylvester f g` is a unit
in `Module.End R (N →ₗ[R] M)` if and only if `IsCoprime f.charpoly g.charpoly`. -/
theorem isUnit_homSylvester_iff_isCoprime_charpoly (f : Module.End R M) (g : Module.End R N) :
    IsUnit (homSylvester f g) ↔ IsCoprime f.charpoly g.charpoly := by
  rw [Module.End.isUnit_iff, bijective_homSylvester_iff_isCoprime_charpoly]

/-- On finite free modules over any commutative ring `R`, surjectivity of `LinearMap.homSylvester`
is equivalent to coprimality of `f.charpoly` and `g.charpoly`. -/
theorem surjective_homSylvester_iff_isCoprime_charpoly (f : Module.End R M) (g : Module.End R N) :
    Function.Surjective (homSylvester f g) ↔ IsCoprime f.charpoly g.charpoly := by
  rw [← bijective_homSylvester_iff_isCoprime_charpoly]
  exact ⟨OrzechProperty.bijective_of_surjective_endomorphism (homSylvester f g),
    Function.Bijective.surjective⟩

end FiniteFree

end HomSylvester

end LinearMap

/-! ### 3. Integral vs. rational Sylvester invertibility separation witnesses -/

namespace Matrix

open Polynomial

section Witnesses

/-- Unimodular `2 × 2` integer matrix `[[0, -1], [1, 1]]` of characteristic polynomial
`X ^ 2 - X + 1`, whose Sylvester operator against `0` has determinant `1` and is bijective over `ℤ`.
-/
def unimodularSylvesterInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else 1

/-- Definitional expansion of `Matrix.unimodularSylvesterInt`. -/
theorem unimodularSylvesterInt_def :
    unimodularSylvesterInt =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (0 : ℤ) else -1) else 1 := by rfl

/-- Entrywise evaluation formula for `Matrix.unimodularSylvesterInt`. -/
@[simp, grind =]
theorem unimodularSylvesterInt_apply (i j : Fin 2) :
    unimodularSylvesterInt i j = if i = 0 then (if j = 0 then 0 else -1) else 1 := by rfl

/-- For `A = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)` and `B = 0`, the Sylvester operator
`X ↦ 2 • X` has determinant `Res_{(2, 2)}((X - 2) ^ 2, X ^ 2) = 16`. -/
theorem det_sylvesterMap_two_smul_one_zero_fin_two :
    LinearMap.det
      (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℤ)) =
      16 := by
  have hsylv : ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).sylvesterMap
      (0 : Matrix (Fin 2) (Fin 2) ℤ) = (2 : ℤ) • LinearMap.id := by
    apply LinearMap.ext; intro X
    rw [sylvesterMap_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero, sub_zero,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [hsylv, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self]
  norm_num

/-- `sylvesterMap ((2 : ℤ) • 1) 0` is injective on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem injective_sylvesterMap_two_smul_one_zero_fin_two :
    Function.Injective
      (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro X Y hXY
  rw [sylvesterMap_apply, sylvesterMap_apply, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_zero, Matrix.mul_zero, sub_zero, sub_zero] at hXY
  ext i j
  have hij := congr_fun₂ hXY i j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- After scalar extension `ℤ → ℚ`, `((2 : ℤ) • 1).map (algebraMap ℤ ℚ)` and `0` have bijective
Sylvester operator on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem bijective_sylvesterMap_two_smul_one_zero_rat_fin_two :
    Function.Bijective
      ((((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (algebraMap ℤ ℚ)).sylvesterMap
        ((0 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ))) := by
  rw [bijective_sylvesterMap_iff_isCoprime_charpoly, ← isUnit_resultant_iff_isCoprime
    (charpoly_monic _), ← det_sylvesterMap_eq_resultant_of_nontrivial]
  have hdet : LinearMap.det
      ((((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (algebraMap ℤ ℚ)).sylvesterMap
        ((0 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ))) = 16 := by
    rw [det_sylvesterMap_eq_resultant, Matrix.charpoly_map, Matrix.charpoly_map, resultant_map_map,
      ← det_sylvesterMap_eq_resultant, det_sylvesterMap_two_smul_one_zero_fin_two]
    norm_num
  rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Over `ℤ`, the characteristic polynomials of `(2 : ℤ) • 1` and `0` on `Fin 2` are not coprime in
`ℤ[X]`. -/
theorem not_isCoprime_charpoly_two_smul_one_zero_fin_two :
    ¬ IsCoprime ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).charpoly
        (0 : Matrix (Fin 2) (Fin 2) ℤ).charpoly := by
  rw [← isUnit_resultant_iff_isCoprime (charpoly_monic _),
    ← det_sylvesterMap_eq_resultant_of_nontrivial, det_sylvesterMap_two_smul_one_zero_fin_two,
    Int.isUnit_iff]
  omega

/-- Over `ℤ`, `sylvesterMap ((2 : ℤ) • 1) 0` is not surjective on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem not_surjective_sylvesterMap_two_smul_one_zero_fin_two :
    ¬ Function.Surjective
      (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℤ)) :=
  surjective_sylvesterMap_iff_isCoprime_charpoly _ _ |>.not.mpr
    not_isCoprime_charpoly_two_smul_one_zero_fin_two

/-- The characteristic polynomial of `unimodularSylvesterInt` is `X ^ 2 - X + 1`. -/
theorem charpoly_unimodularSylvesterInt : unimodularSylvesterInt.charpoly = X ^ 2 - X + 1 := by
  rw [charpoly_fin_two]
  have htr : unimodularSylvesterInt.trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : unimodularSylvesterInt.det = 1 := by rw [det_fin_two]; simp
  rw [htr, hdet, map_one]; ring

/-- Over `ℤ`, `unimodularSylvesterInt.charpoly = X ^ 2 - X + 1` and
`(0 : Matrix (Fin 2) (Fin 2) ℤ).charpoly = X ^ 2` are coprime via
`(X + 1) * (X ^ 2 - X + 1) + (-X) * X ^ 2 = 1`. -/
theorem isCoprime_charpoly_unimodularSylvesterInt_zero :
    IsCoprime unimodularSylvesterInt.charpoly (0 : Matrix (Fin 2) (Fin 2) ℤ).charpoly := by
  rw [charpoly_unimodularSylvesterInt, charpoly_zero, Fintype.card_fin]
  exact ⟨X + 1, -X, by ring⟩

/-- For `unimodularSylvesterInt` and `0`, `LinearMap.det (sylvesterMap A 0) = 1`. -/
theorem det_sylvesterMap_unimodularSylvesterInt_zero :
    LinearMap.det (unimodularSylvesterInt.sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
  rw [det_sylvesterMap_eq_resultant, charpoly_unimodularSylvesterInt, charpoly_zero,
    Fintype.card_fin, resultant_X_pow_right _ 2 2 ((natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le 2)
        (natDegree_X_le.trans (by decide)))) (by simp)))]
  simp

/-- `unimodularSylvesterInt.sylvesterMap 0` is bijective on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem bijective_sylvesterMap_unimodularSylvesterInt_zero :
    Function.Bijective (unimodularSylvesterInt.sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℤ)) :=
  (bijective_sylvesterMap_iff_isCoprime_charpoly _ _).2
    isCoprime_charpoly_unimodularSylvesterInt_zero

/-- Combined non-vacuity and integral-vs.-rational separation witnesses on
`Matrix (Fin 2) (Fin 2) ℤ`: an injective `ℚ`-bijective pair that is neither coprime nor surjective
over `ℤ`, alongside a unimodular `ℤ`-bijective pair of determinant `1`. -/
theorem exists_sylvesterMap_int_rat_separation_witnesses :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      LinearMap.det (A.sylvesterMap B) ≠ 0 ∧ Function.Injective (A.sylvesterMap B) ∧
      Function.Bijective ((A.map (algebraMap ℤ ℚ)).sylvesterMap (B.map (algebraMap ℤ ℚ))) ∧
      ¬ IsCoprime A.charpoly B.charpoly ∧ ¬ Function.Surjective (A.sylvesterMap B)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      LinearMap.det (A.sylvesterMap B) = 1 ∧ IsCoprime A.charpoly B.charpoly ∧
      Function.Bijective (A.sylvesterMap B)) :=
  ⟨⟨⟨0, 1, fun h ↦ by simpa using congr_fun₂ h 0 0⟩⟩,
    ⟨(2 : ℤ) • 1, 0, by rw [det_sylvesterMap_two_smul_one_zero_fin_two]; decide,
      injective_sylvesterMap_two_smul_one_zero_fin_two,
      bijective_sylvesterMap_two_smul_one_zero_rat_fin_two,
      not_isCoprime_charpoly_two_smul_one_zero_fin_two,
      not_surjective_sylvesterMap_two_smul_one_zero_fin_two⟩,
    ⟨unimodularSylvesterInt, 0, det_sylvesterMap_unimodularSylvesterInt_zero,
      isCoprime_charpoly_unimodularSylvesterInt_zero,
      bijective_sylvesterMap_unimodularSylvesterInt_zero⟩⟩

end Witnesses

end Matrix
