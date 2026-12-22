/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Positivity

/-!
# Tensor Product Codes, Hadamard Products, and Robust Testability

Under standard Lean axioms, this module develops the algebraic and metric foundations of tensor
product linear codes, coordinatewise Hadamard products, coordinate restriction (puncturing) on
product domains, and normalized Hamming-distance robustness for tensor-product testing:

1. **Outer products and matrix slices**: defines
   `PaperLib.InformationTheory.TensorCode.outerProduct` as a bilinear map
   `(ι → R) →ₗ[R] (κ → R) →ₗ[R] (ι × κ → R)`, together with coordinate row slices
   `PaperLib.InformationTheory.TensorCode.rowSlice`
   (`PaperLib.InformationTheory.TensorCode.rowSliceLinearMap`) and column slices
   `PaperLib.InformationTheory.TensorCode.colSlice`
   (`PaperLib.InformationTheory.TensorCode.colSliceLinearMap`) and Hamming-weight decompositions
   along slices.
2. **Tensor product of linear codes**: defines
   `PaperLib.InformationTheory.TensorCode.tensorProduct` as the `R`-linear span of outer products
   `outerProduct f g` for `f ∈ C₁` and `g ∈ C₂`, proves row-slice and column-slice closure over
   arbitrary commutative semirings, establishes the row-and-column characterization
   `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_iff` over fields on finite coordinate
   types (along with the one-sided `⊤` specializations
   `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_top_right` and
   `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_top_left`), constructs the canonical
   isomorphism `PaperLib.InformationTheory.TensorCode.tensorProductEquiv` identifying
   `C₁ ⊗[F] C₂` with `tensorProduct C₁ C₂`, and proves the dimension product formula
   `PaperLib.InformationTheory.TensorCode.finrank_tensorProduct` and the minimum Hamming distance
   product formula `PaperLib.InformationTheory.TensorCode.hammingMinDist_tensorProduct`.
3. **Coordinate restriction and puncturing**: defines
   `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv` identifying `↥A × ↥B` with `↥(A ×ˢ B)`
   and proves that puncturing commutes with tensor products
   (`PaperLib.InformationTheory.TensorCode.map_puncture_tensorProduct` and
   `PaperLib.InformationTheory.TensorCode.exists_mem_tensorProduct_restrict_eq`).
4. **Hadamard product of linear codes**: defines
   `PaperLib.InformationTheory.TensorCode.hadamardProduct` as submodule multiplication `C₁ * C₂` in
   `ι → R`, identifies it with the `R`-linear span of coordinatewise products `f * g`
   (`PaperLib.InformationTheory.TensorCode.hadamardProduct_def`), and proves commutativity,
   associativity, monotonicity, and compatibility with tensor products.
5. **Normalized Hamming distance and tensor-product robustness**: defines
   `PaperLib.InformationTheory.TensorCode.relHammingDist` and
   `PaperLib.InformationTheory.TensorCode.relCodeDist` together with nonnegativity, unit upper
   bound, attainment, and triangle inequalities, defines `ρ`-robust tensor product codes
   `PaperLib.InformationTheory.TensorCode.IsRobustTensorCode`, establishes monotonicity in `ρ` and
   boundary cases, and certifies concrete binary repetition tensor-product witnesses and sharpness
   bounds.

## Main declarations

* `PaperLib.InformationTheory.TensorCode.outerProduct`,
  `PaperLib.InformationTheory.TensorCode.outerProduct_def`,
  `PaperLib.InformationTheory.TensorCode.outerProduct_apply`,
  `PaperLib.InformationTheory.TensorCode.hammingNorm_outerProduct`: outer product bilinear map and
  multiplicativity of Hamming weight on outer products.
* `PaperLib.InformationTheory.TensorCode.rowSlice`,
  `PaperLib.InformationTheory.TensorCode.rowSlice_def`,
  `PaperLib.InformationTheory.TensorCode.rowSlice_apply`,
  `PaperLib.InformationTheory.TensorCode.colSlice`,
  `PaperLib.InformationTheory.TensorCode.colSlice_def`,
  `PaperLib.InformationTheory.TensorCode.colSlice_apply`,
  `PaperLib.InformationTheory.TensorCode.rowSliceLinearMap`,
  `PaperLib.InformationTheory.TensorCode.rowSliceLinearMap_def`,
  `PaperLib.InformationTheory.TensorCode.rowSliceLinearMap_apply`,
  `PaperLib.InformationTheory.TensorCode.colSliceLinearMap`,
  `PaperLib.InformationTheory.TensorCode.colSliceLinearMap_def`,
  `PaperLib.InformationTheory.TensorCode.colSliceLinearMap_apply`: row and column slice maps.
* `PaperLib.InformationTheory.TensorCode.tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.tensorProduct_def`,
  `PaperLib.InformationTheory.TensorCode.outerProduct_mem_tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.rowSlice_mem_of_mem_tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.colSlice_mem_of_mem_tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_iff`,
  `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_top_right`,
  `PaperLib.InformationTheory.TensorCode.mem_tensorProduct_top_left`,
  `PaperLib.InformationTheory.TensorCode.tensorProductLift`,
  `PaperLib.InformationTheory.TensorCode.range_tensorProductLift`,
  `PaperLib.InformationTheory.TensorCode.injective_tensorProductLift`,
  `PaperLib.InformationTheory.TensorCode.tensorProductEquiv`,
  `PaperLib.InformationTheory.TensorCode.finrank_tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.hammingMinDist_tensorProduct`: tensor product codes, slice
  membership, dimension, and minimum Hamming distance.
* `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv`,
  `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv_apply`,
  `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv_symm_apply`,
  `PaperLib.InformationTheory.TensorCode.map_puncture_tensorProduct`,
  `PaperLib.InformationTheory.TensorCode.exists_mem_tensorProduct_restrict_eq`: coordinate
  restriction and puncturing of tensor product codes.
* `PaperLib.InformationTheory.TensorCode.hadamardProduct`,
  `PaperLib.InformationTheory.TensorCode.hadamardProduct_def`,
  `PaperLib.InformationTheory.TensorCode.hadamardProduct_eq_mul`,
  `PaperLib.InformationTheory.TensorCode.mul_mem_hadamardProduct`,
  `PaperLib.InformationTheory.TensorCode.hadamardProduct_comm`,
  `PaperLib.InformationTheory.TensorCode.hadamardProduct_mono`,
  `PaperLib.InformationTheory.TensorCode.hadamardProduct_tensorProduct`: Hadamard product of linear
  codes.
* `PaperLib.InformationTheory.TensorCode.relHammingDist`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_def`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_self`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_comm`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_nonneg`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_le_one`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_triangle`,
  `PaperLib.InformationTheory.TensorCode.relHammingDist_eq_zero`: normalized Hamming distance.
* `PaperLib.InformationTheory.TensorCode.relCodeDist`,
  `PaperLib.InformationTheory.TensorCode.relCodeDist_def`,
  `PaperLib.InformationTheory.TensorCode.relCodeDist_nonneg`,
  `PaperLib.InformationTheory.TensorCode.relCodeDist_le`,
  `PaperLib.InformationTheory.TensorCode.relCodeDist_le_one`,
  `PaperLib.InformationTheory.TensorCode.exists_relHammingDist_eq_relCodeDist`,
  `PaperLib.InformationTheory.TensorCode.relCodeDist_triangle`: normalized Hamming distance to a
  code.
* `PaperLib.InformationTheory.TensorCode.IsRobustTensorCode`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_def`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_iff`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_mono`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_zero`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_top_right`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_top_left`,
  `PaperLib.InformationTheory.TensorCode.repCodeTwo`,
  `PaperLib.InformationTheory.TensorCode.isRobustTensorCode_repCodeTwo_zmod_two`,
  `PaperLib.InformationTheory.TensorCode.not_isRobustTensorCode_repCodeTwo_zmod_two_one`,
  `PaperLib.InformationTheory.TensorCode.exists_isRobustTensorCode_fin_two`: tensor-product
  robustness and concrete witnesses.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, `doi:10.1016/s0924-6509(08)x7030-8`,
  ISBN `0-444-85193-3`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN `978-0-521-78280-7`.
* E. Ben-Sasson and M. Sudan, *Robust locally testable codes and products of codes*, Random
  Structures & Algorithms 28 (2004), 387–402, `doi:10.1002/rsa.20120`.
* Paolo Santini, Giulia Rafaiani, Massimo Battaglioni, Franco Chiaraluce, Marco Baldi,
  *Optimization of a Reed-Solomon code-based protocol against blockchain data availability
  attacks*, arXiv:2201.08261 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.InformationTheory.TensorCode

open TauCeti

/-! ### 1. Outer products and matrix slices -/

section OuterAndSlices

/-- The outer product bilinear map `(ι → R) →ₗ[R] (κ → R) →ₗ[R] (ι × κ → R)` sending `(f, g)`
to `fun p ↦ f p.1 * g p.2`. -/
@[expose] def outerProduct {R ι κ : Type*} [CommSemiring R] :
    (ι → R) →ₗ[R] (κ → R) →ₗ[R] (ι × κ → R) where
  toFun f :=
    { toFun := fun g p ↦ f p.1 * g p.2
      map_add' := fun _ _ ↦ by ext p; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
  map_add' _ _ := by ext g p; simp [add_mul]
  map_smul' _ _ := by ext g p; simp [mul_assoc]

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.outerProduct`. -/
theorem outerProduct_def {R ι κ : Type*} [CommSemiring R] :
    (outerProduct : (ι → R) →ₗ[R] (κ → R) →ₗ[R] (ι × κ → R)) =
      { toFun := fun f ↦
          { toFun := fun g p ↦ f p.1 * g p.2
            map_add' := fun _ _ ↦ by ext p; simp [mul_add]
            map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
        map_add' := fun _ _ ↦ by ext g p; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext g p; simp [mul_assoc] } := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.TensorCode.outerProduct`. -/
@[simp, grind =]
theorem outerProduct_apply {R ι κ : Type*} [CommSemiring R] (f : ι → R) (g : κ → R)
    (p : ι × κ) : outerProduct f g p = f p.1 * g p.2 := rfl

/-- The `y`-th row slice `fun x ↦ A (x, y)` of a two-dimensional array `A : ι × κ → α`. -/
@[expose] def rowSlice {α ι κ : Type*} (A : ι × κ → α) (y : κ) : ι → α :=
  fun x ↦ A (x, y)

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.rowSlice`. -/
theorem rowSlice_def {α ι κ : Type*} (A : ι × κ → α) (y : κ) :
    rowSlice A y = fun x ↦ A (x, y) := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.TensorCode.rowSlice`. -/
@[simp, grind =]
theorem rowSlice_apply {α ι κ : Type*} (A : ι × κ → α) (y : κ) (x : ι) :
    rowSlice A y x = A (x, y) := rfl

/-- The `x`-th column slice `fun y ↦ A (x, y)` of a two-dimensional array `A : ι × κ → α`. -/
@[expose] def colSlice {α ι κ : Type*} (A : ι × κ → α) (x : ι) : κ → α :=
  fun y ↦ A (x, y)

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.colSlice`. -/
theorem colSlice_def {α ι κ : Type*} (A : ι × κ → α) (x : ι) :
    colSlice A x = fun y ↦ A (x, y) := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.TensorCode.colSlice`. -/
@[simp, grind =]
theorem colSlice_apply {α ι κ : Type*} (A : ι × κ → α) (x : ι) (y : κ) :
    colSlice A x y = A (x, y) := rfl

/-- Extracting the `y`-th row slice as an `R`-linear map `(ι × κ → R) →ₗ[R] (ι → R)`. -/
@[expose] def rowSliceLinearMap {R ι κ : Type*} [Semiring R] (y : κ) :
    (ι × κ → R) →ₗ[R] (ι → R) where
  toFun A := rowSlice A y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.rowSliceLinearMap`. -/
theorem rowSliceLinearMap_def {R ι κ : Type*} [Semiring R] (y : κ) :
    (rowSliceLinearMap y : (ι × κ → R) →ₗ[R] (ι → R)) =
      { toFun := fun A ↦ rowSlice A y
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `PaperLib.InformationTheory.TensorCode.rowSliceLinearMap`. -/
@[simp, grind =]
theorem rowSliceLinearMap_apply {R ι κ : Type*} [Semiring R] (y : κ)
    (A : ι × κ → R) : rowSliceLinearMap y A = rowSlice A y := rfl

/-- Extracting the `x`-th column slice as an `R`-linear map `(ι × κ → R) →ₗ[R] (κ → R)`. -/
@[expose] def colSliceLinearMap {R ι κ : Type*} [Semiring R] (x : ι) :
    (ι × κ → R) →ₗ[R] (κ → R) where
  toFun A := colSlice A x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.colSliceLinearMap`. -/
theorem colSliceLinearMap_def {R ι κ : Type*} [Semiring R] (x : ι) :
    (colSliceLinearMap x : (ι × κ → R) →ₗ[R] (κ → R)) =
      { toFun := fun A ↦ colSlice A x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `PaperLib.InformationTheory.TensorCode.colSliceLinearMap`. -/
@[simp, grind =]
theorem colSliceLinearMap_apply {R ι κ : Type*} [Semiring R] (x : ι)
    (A : ι × κ → R) : colSliceLinearMap x A = colSlice A x := rfl

/-- The `y`-th row slice of `outerProduct f g` is `g y • f`. -/
@[simp]
theorem rowSlice_outerProduct {R ι κ : Type*} [CommSemiring R]
    (f : ι → R) (g : κ → R) (y : κ) :
    rowSlice (outerProduct f g) y = g y • f := by
  ext x
  simp [mul_comm]

/-- The `x`-th column slice of `outerProduct f g` is `f x • g`. -/
@[simp]
theorem colSlice_outerProduct {R ι κ : Type*} [CommSemiring R]
    (f : ι → R) (g : κ → R) (x : ι) :
    colSlice (outerProduct f g) x = f x • g := by
  ext y
  simp

/-- Two arrays on `ι × κ` are equal if and only if all of their row slices coincide. -/
theorem ext_rowSlice {α ι κ : Type*} {A B : ι × κ → α}
    (h : ∀ y : κ, rowSlice A y = rowSlice B y) : A = B := by
  ext ⟨x, y⟩
  exact congrFun (h y) x

/-- Two arrays on `ι × κ` are equal if and only if all of their column slices coincide. -/
theorem ext_colSlice {α ι κ : Type*} {A B : ι × κ → α}
    (h : ∀ x : ι, colSlice A x = colSlice B x) : A = B := by
  ext ⟨x, y⟩
  exact congrFun (h x) y

/-- Over a domain, the Hamming weight of an outer product `outerProduct f g` is the product of
the Hamming weights of `f` and `g`. -/
@[simp]
theorem hammingNorm_outerProduct {R ι κ : Type*} [CommSemiring R] [IsDomain R] [DecidableEq R]
    [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) :
    hammingNorm (outerProduct f g) = hammingNorm f * hammingNorm g := by
  classical
  simp only [hammingNorm, outerProduct_apply]
  rw [← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  by_cases hx : f x = 0 <;> by_cases hy : g y = 0 <;> simp [hx, hy]

/-- The Hamming weight of an array `M : ι × κ → A` equals the sum of the Hamming weights of its
row slices. -/
theorem hammingNorm_eq_sum_rowSlice {A ι κ : Type*} [AddCommMonoid A] [DecidableEq A]
    [Fintype ι] [Fintype κ] (M : ι × κ → A) :
    hammingNorm M = ∑ y : κ, hammingNorm (rowSlice M y) := by
  simp_rw [hammingNorm, Finset.card_filter, rowSlice_apply]
  exact Fintype.sum_prod_type_right _

/-- The Hamming weight of an array `M : ι × κ → A` equals the sum of the Hamming weights of its
column slices. -/
theorem hammingNorm_eq_sum_colSlice {A ι κ : Type*} [AddCommMonoid A] [DecidableEq A]
    [Fintype ι] [Fintype κ] (M : ι × κ → A) :
    hammingNorm M = ∑ x : ι, hammingNorm (colSlice M x) := by
  simp_rw [hammingNorm, Finset.card_filter, colSlice_apply]
  exact Fintype.sum_prod_type _

end OuterAndSlices

/-! ### 2. Tensor product of linear codes -/

section TensorProductCode

/-- The tensor product `tensorProduct C₁ C₂` of two linear codes `C₁ : LinearCode R ι` and
`C₂ : LinearCode R κ`, defined as the `R`-linear span of all outer products `outerProduct f g`
with `f ∈ C₁` and `g ∈ C₂`. -/
@[expose] def tensorProduct {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) : LinearCode R (ι × κ) :=
  Submodule.span R {w | ∃ f ∈ C₁, ∃ g ∈ C₂, outerProduct f g = w}

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.tensorProduct`. -/
theorem tensorProduct_def {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) :
    tensorProduct C₁ C₂ = Submodule.span R {w | ∃ f ∈ C₁, ∃ g ∈ C₂, outerProduct f g = w} := rfl

/-- Every outer product `outerProduct f g` of codewords `f ∈ C₁` and `g ∈ C₂` belongs to
`tensorProduct C₁ C₂`. -/
theorem outerProduct_mem_tensorProduct {R ι κ : Type*} [CommSemiring R]
    {C₁ : LinearCode R ι} {C₂ : LinearCode R κ} {f : ι → R} {g : κ → R}
    (hf : f ∈ C₁) (hg : g ∈ C₂) :
    outerProduct f g ∈ tensorProduct C₁ C₂ :=
  Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

/-- Tensor product of linear codes is monotone in both arguments. -/
@[gcongr]
theorem tensorProduct_mono {R ι κ : Type*} [CommSemiring R]
    {C₁ C₁' : LinearCode R ι} {C₂ C₂' : LinearCode R κ} (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    tensorProduct C₁ C₂ ≤ tensorProduct C₁' C₂' := by
  refine Submodule.span_mono ?_
  rintro w ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, h₁ hf, g, h₂ hg, rfl⟩

/-- Tensoring on the left with the zero code yields the zero code. -/
@[simp]
theorem tensorProduct_bot_left {R ι κ : Type*} [CommSemiring R]
    (C₂ : LinearCode R κ) :
    tensorProduct (⊥ : LinearCode R ι) C₂ = ⊥ := by
  rw [eq_bot_iff, tensorProduct_def, Submodule.span_le]
  rintro w ⟨f, hf, g, _, rfl⟩
  rw [Submodule.mem_bot] at hf
  subst hf
  ext p
  simp

/-- Tensoring on the right with the zero code yields the zero code. -/
@[simp]
theorem tensorProduct_bot_right {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) :
    tensorProduct C₁ (⊥ : LinearCode R κ) = ⊥ := by
  rw [eq_bot_iff, tensorProduct_def, Submodule.span_le]
  rintro w ⟨f, _, g, hg, rfl⟩
  rw [Submodule.mem_bot] at hg
  subst hg
  ext p
  simp

/-- Every row slice of a codeword in `tensorProduct C₁ C₂` belongs to `C₁`. -/
theorem rowSlice_mem_of_mem_tensorProduct {R ι κ : Type*} [CommSemiring R]
    {C₁ : LinearCode R ι} {C₂ : LinearCode R κ} {A : ι × κ → R}
    (hA : A ∈ tensorProduct C₁ C₂) (y : κ) :
    rowSlice A y ∈ C₁ := by
  have hle : tensorProduct C₁ C₂ ≤ C₁.comap (rowSliceLinearMap y) := by
    rw [tensorProduct_def, Submodule.span_le]
    rintro w ⟨f, hf, g, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, rowSliceLinearMap_apply, rowSlice_outerProduct]
    exact C₁.smul_mem (g y) hf
  exact hle hA

/-- Every column slice of a codeword in `tensorProduct C₁ C₂` belongs to `C₂`. -/
theorem colSlice_mem_of_mem_tensorProduct {R ι κ : Type*} [CommSemiring R]
    {C₁ : LinearCode R ι} {C₂ : LinearCode R κ} {A : ι × κ → R}
    (hA : A ∈ tensorProduct C₁ C₂) (x : ι) :
    colSlice A x ∈ C₂ := by
  have hle : tensorProduct C₁ C₂ ≤ C₂.comap (colSliceLinearMap x) := by
    rw [tensorProduct_def, Submodule.span_le]
    rintro w ⟨f, _, g, hg, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, colSliceLinearMap_apply, colSlice_outerProduct]
    exact C₂.smul_mem (f x) hg
  exact hle hA

/-- For finite column index type `κ`, an array belongs to `tensorProduct C₁ ⊤` if and only if
every row slice belongs to `C₁`. -/
@[simp]
theorem mem_tensorProduct_top_right {F ι κ : Type*} [Field F] [Finite κ]
    {C₁ : LinearCode F ι} {A : ι × κ → F} :
    A ∈ tensorProduct C₁ (⊤ : LinearCode F κ) ↔ ∀ y, rowSlice A y ∈ C₁ := by
  refine ⟨fun hA ↦ rowSlice_mem_of_mem_tensorProduct hA, fun hrow ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite κ
  have hA : A = ∑ y : κ, outerProduct (rowSlice A y) (Pi.single y 1) := by
    ext ⟨x, y'⟩
    simp [Pi.single_apply]
  rw [hA]
  exact (tensorProduct C₁ (⊤ : LinearCode F κ)).sum_mem fun y _ ↦
    outerProduct_mem_tensorProduct (hrow y) Submodule.mem_top

/-- For finite row index type `ι`, an array belongs to `tensorProduct ⊤ C₂` if and only if
every column slice belongs to `C₂`. -/
@[simp]
theorem mem_tensorProduct_top_left {F ι κ : Type*} [Field F] [Finite ι]
    {C₂ : LinearCode F κ} {A : ι × κ → F} :
    A ∈ tensorProduct (⊤ : LinearCode F ι) C₂ ↔ ∀ x, colSlice A x ∈ C₂ := by
  refine ⟨fun hA ↦ colSlice_mem_of_mem_tensorProduct hA, fun hcol ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite ι
  have hA : A = ∑ x : ι, outerProduct (Pi.single x 1) (colSlice A x) := by
    ext ⟨x', y⟩
    simp [Pi.single_apply]
  rw [hA]
  exact (tensorProduct (⊤ : LinearCode F ι) C₂).sum_mem fun x _ ↦
    outerProduct_mem_tensorProduct Submodule.mem_top (hcol x)

private lemma exists_finset_sum_mul_eq_single {F ι α : Type*} [Field F] [DecidableEq α]
    {v : α → (ι → F)} (hv : LinearIndependent F v) (s : Finset α) (a₀ : α) :
    ∃ (t : Finset ι) (u : ι → F),
      ∀ a ∈ s, ∑ x ∈ t, u x * v a x = if a = a₀ then 1 else 0 := by
  classical
  by_cases ha₀ : a₀ ∈ s
  · let M : Submodule F (↥s → F) :=
      Submodule.span F (Set.range fun x : ι ↦ (fun a : ↥s ↦ v a.val x))
    have hM : M = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ0, hMker⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.mpr hne)
      have hdecomp : ∀ g : ↥s → F, g = ∑ a : ↥s, g a • Pi.single a (1 : F) := by
        intro g
        ext b
        simp [Pi.single_apply]
      have hφ_eval : ∀ g : ↥s → F, φ g = ∑ a : ↥s, g a * φ (Pi.single a 1) := by
        intro g
        conv_lhs => rw [hdecomp g]
        simp [map_sum, map_smul, smul_eq_mul]
      have hsum_zero : ∑ a : ↥s, φ (Pi.single a 1) • v a.val = 0 := by
        ext x
        have hxmem : (fun a : ↥s ↦ v a.val x) ∈ M := Submodule.subset_span ⟨x, rfl⟩
        have h0 := LinearMap.mem_ker.mp (hMker hxmem)
        rw [hφ_eval] at h0
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
      have hv_sub : LinearIndependent F (fun a : ↥s ↦ v a.val) :=
        hv.comp Subtype.val Subtype.val_injective
      have hcoeff : ∀ a : ↥s, φ (Pi.single a 1) = 0 :=
        Fintype.linearIndependent_iff.mp hv_sub _ hsum_zero
      apply hφ0
      refine LinearMap.ext fun g ↦ ?_
      rw [hφ_eval]
      simp [hcoeff]
    have hmem : Pi.single (⟨a₀, ha₀⟩ : ↥s) (1 : F) ∈ M := hM ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine ⟨c.support, c, fun a ha ↦ ?_⟩
    have hpt := congrFun hc ⟨a, ha⟩
    rw [Finsupp.sum, Finset.sum_apply] at hpt
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Subtype.mk.injEq] at hpt
    exact hpt
  · refine ⟨∅, 0, fun a ha ↦ ?_⟩
    have hne : a ≠ a₀ := fun h ↦ ha₀ (h ▸ ha)
    simp [hne]

/-- Over a field with finite coordinate types `ι` and `κ`, an array belongs to
`tensorProduct C₁ C₂` if and only if every row slice belongs to `C₁` and every column slice
belongs to `C₂`. -/
theorem mem_tensorProduct_iff {F ι κ : Type*} [Field F] [Finite ι] [Finite κ]
    {C₁ : LinearCode F ι} {C₂ : LinearCode F κ} {A : ι × κ → F} :
    A ∈ tensorProduct C₁ C₂ ↔ (∀ y, rowSlice A y ∈ C₁) ∧ (∀ x, colSlice A x ∈ C₂) := by
  refine ⟨fun hA ↦ ⟨rowSlice_mem_of_mem_tensorProduct hA, colSlice_mem_of_mem_tensorProduct hA⟩, ?_⟩
  rintro ⟨hrow, hcol⟩
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let W : Submodule F (ι → F) := Submodule.span F (Set.range (rowSlice A))
  have hWC₁ : W ≤ C₁ := Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact hrow y)
  let r := Module.finrank F W
  let b : Module.Basis (Fin r) F W := Module.finBasis F W
  let v : Fin r → (ι → F) := fun i ↦ (b i).val
  have hv : LinearIndependent F v := b.linearIndependent.map' W.subtype W.ker_subtype
  let c : Fin r → (κ → F) := fun i y ↦
    b.repr ⟨rowSlice A y, Submodule.subset_span ⟨y, rfl⟩⟩ i
  have hrow_eq : ∀ y : κ, rowSlice A y = ∑ i : Fin r, c i y • v i := by
    intro y
    have hsum := b.sum_repr ⟨rowSlice A y, Submodule.subset_span ⟨y, rfl⟩⟩
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    exact hval.symm
  have hA_eq : A = ∑ i : Fin r, outerProduct (v i) (c i) := by
    ext ⟨x, y⟩
    have h1 := congrFun (hrow_eq y) x
    simp only [rowSlice_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      outerProduct_apply] at h1 ⊢
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hc_mem : ∀ i : Fin r, c i ∈ C₂ := by
    intro i₀
    obtain ⟨t, u, htu⟩ := exists_finset_sum_mul_eq_single hv Finset.univ i₀
    have hg : (∑ x ∈ t, u x • colSlice A x) ∈ C₂ :=
      C₂.sum_mem fun x _ ↦ C₂.smul_mem (u x) (hcol x)
    have hceq : c i₀ = ∑ x ∈ t, u x • colSlice A x := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colSlice_apply]
      have hxy : ∀ x, A (x, y) = ∑ i : Fin r, v i x * c i y := fun x ↦ by
        have h1 := congrFun (hrow_eq y) x
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
      simp_rw [hxy, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin r,
          (∑ x ∈ t, u x * (v i x * c i y)) = (if i = i₀ then 1 else 0) * c i y := by
        intro i
        have h1 := htu i (Finset.mem_univ i)
        calc
          ∑ x ∈ t, u x * (v i x * c i y)
              = ∑ x ∈ t, (u x * v i x) * c i y := by
                  refine Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
          _ = (∑ x ∈ t, u x * v i x) * c i y := (Finset.sum_mul _ _ _).symm
          _ = (if i = i₀ then 1 else 0) * c i y := by rw [h1]
      simp [hterm]
    exact hceq ▸ hg
  rw [hA_eq]
  exact (tensorProduct C₁ C₂).sum_mem fun i _ ↦
    outerProduct_mem_tensorProduct (hWC₁ (b i).property) (hc_mem i)

/-- Tensoring two full ambient spaces on finite coordinate types yields the full ambient space. -/
@[simp]
theorem tensorProduct_top_top {F ι κ : Type*} [Field F] [Finite ι] [Finite κ] :
    tensorProduct (⊤ : LinearCode F ι) (⊤ : LinearCode F κ) = ⊤ := by
  ext A
  simp [mem_tensorProduct_iff]

/-- Over a field with finite coordinate types, `tensorProduct C₁ C₂` is the intersection of
`tensorProduct C₁ ⊤` and `tensorProduct ⊤ C₂`. -/
theorem tensorProduct_eq_inf {F ι κ : Type*} [Field F] [Finite ι] [Finite κ]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    tensorProduct C₁ C₂ =
      tensorProduct C₁ (⊤ : LinearCode F κ) ⊓ tensorProduct (⊤ : LinearCode F ι) C₂ := by
  ext A
  simp [mem_tensorProduct_iff]

/-- The canonical `R`-linear map from `C₁ ⊗[R] C₂` to `ι × κ → R` sending `f ⊗ₜ g` to
`outerProduct f.1 g.1`. -/
@[expose] def tensorProductLift {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) :
    (C₁ ⊗[R] C₂) →ₗ[R] (ι × κ → R) :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦ outerProduct f.val g.val
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext g p; simp
      map_smul' := fun _ _ ↦ by ext g p; simp }

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.tensorProductLift`. -/
theorem tensorProductLift_def {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) :
    tensorProductLift C₁ C₂ =
      TensorProduct.lift
        { toFun := fun f ↦
            { toFun := fun g ↦ outerProduct f.val g.val
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext g p; simp
          map_smul' := fun _ _ ↦ by ext g p; simp } := rfl

/-- Action of `PaperLib.InformationTheory.TensorCode.tensorProductLift` on a pure tensor
`f ⊗ₜ g`. -/
@[simp]
theorem tensorProductLift_tmul {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) (f : C₁) (g : C₂) :
    tensorProductLift C₁ C₂ (f ⊗ₜ[R] g) = outerProduct f.val g.val := rfl

/-- The range of `PaperLib.InformationTheory.TensorCode.tensorProductLift` is
`tensorProduct C₁ C₂`. -/
theorem range_tensorProductLift {R ι κ : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) (C₂ : LinearCode R κ) :
    LinearMap.range (tensorProductLift C₁ C₂) = tensorProduct C₁ C₂ := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul f g => exact outerProduct_mem_tensorProduct f.property g.property
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
  · rw [tensorProduct_def, Submodule.span_le]
    rintro w ⟨f, hf, g, hg, rfl⟩
    exact ⟨⟨f, hf⟩ ⊗ₜ ⟨g, hg⟩, rfl⟩

/-- Over a field `F`, `PaperLib.InformationTheory.TensorCode.tensorProductLift` is injective. -/
theorem injective_tensorProductLift {F ι κ : Type*} [Field F]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    Function.Injective (tensorProductLift C₁ C₂) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨α, b₁⟩ := Module.Free.exists_basis (R := F) (M := C₁)
  obtain ⟨β, b₂⟩ := Module.Free.exists_basis (R := F) (M := C₂)
  let b : Module.Basis (α × β) F (C₁ ⊗[F] C₂) := b₁.tensorProduct b₂
  apply b.repr.injective
  ext ⟨a₀, b₀⟩
  simp only [map_zero, zero_apply]
  let s := (b.repr z).support
  let v : α → (ι → F) := fun a ↦ (b₁ a).val
  let w : β → (κ → F) := fun b ↦ (b₂ b).val
  have hv : LinearIndependent F v := b₁.linearIndependent.map' C₁.subtype C₁.ker_subtype
  have hw : LinearIndependent F w := b₂.linearIndependent.map' C₂.subtype C₂.ker_subtype
  obtain ⟨t₁, u₁, htu₁⟩ := exists_finset_sum_mul_eq_single hv (s.image Prod.fst) a₀
  obtain ⟨t₂, u₂, htu₂⟩ := exists_finset_sum_mul_eq_single hw (s.image Prod.snd) b₀
  have hz_eq : z = ∑ p ∈ s, b.repr z p • (b₁ p.1 ⊗ₜ[F] b₂ p.2) := by
    have h : Finsupp.linearCombination F b (b.repr z) = z := b.linearCombination_repr z
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [Module.Basis.tensorProduct_apply]
  have hsum_zero : ∑ x ∈ t₁, ∑ y ∈ t₂, u₁ x * u₂ y * tensorProductLift C₁ C₂ z (x, y) = 0 := by
    simp [hz]
  have hsum_eval :
      (∑ x ∈ t₁, ∑ y ∈ t₂, u₁ x * u₂ y * tensorProductLift C₁ C₂ z (x, y)) =
        b.repr z (a₀, b₀) := by
    have hpt : ∀ x y,
        tensorProductLift C₁ C₂ z (x, y) = ∑ p ∈ s, b.repr z p * (v p.1 x * w p.2 y) := by
      intro x y
      conv_lhs => rw [hz_eq]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, tensorProductLift_tmul, outerProduct_apply]
    simp_rw [hpt, Finset.mul_sum]
    have hinner : ∀ x ∈ t₁,
        (∑ y ∈ t₂, ∑ p ∈ s, (u₁ x * u₂ y) * (b.repr z p * (v p.1 x * w p.2 y))) =
          ∑ p ∈ s, (b.repr z p * (u₁ x * v p.1 x)) * (∑ y ∈ t₂, u₂ y * w p.2 y) := by
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    calc
      (∑ x ∈ t₁, ∑ y ∈ t₂, ∑ p ∈ s, (u₁ x * u₂ y) * (b.repr z p * (v p.1 x * w p.2 y)))
          = ∑ x ∈ t₁, ∑ p ∈ s, (b.repr z p * (u₁ x * v p.1 x)) *
              (∑ y ∈ t₂, u₂ y * w p.2 y) := Finset.sum_congr rfl hinner
      _ = ∑ p ∈ s, ∑ x ∈ t₁, (b.repr z p * (u₁ x * v p.1 x)) *
              (∑ y ∈ t₂, u₂ y * w p.2 y) := Finset.sum_comm
      _ = ∑ p ∈ s, b.repr z p * (∑ x ∈ t₁, u₁ x * v p.1 x) *
              (∑ y ∈ t₂, u₂ y * w p.2 y) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ = ∑ p ∈ s, b.repr z p * (if p.1 = a₀ then 1 else 0) *
              (if p.2 = b₀ then 1 else 0) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [htu₁ p.1 (Finset.mem_image_of_mem Prod.fst hp),
              htu₂ p.2 (Finset.mem_image_of_mem Prod.snd hp)]
      _ = b.repr z (a₀, b₀) := by
            by_cases hmem : (a₀, b₀) ∈ s
            · rw [Finset.sum_eq_single (a₀, b₀)]
              · simp
              · intro p _ hp
                by_cases h1 : p.1 = a₀ <;> by_cases h2 : p.2 = b₀
                · exact absurd (Prod.ext (x := p) (y := (a₀, b₀)) h1 h2) hp
                · simp [h1, h2]
                · simp [h1, h2]
                · simp [h1, h2]
              · intro hnot
                exact absurd hmem hnot
            · have hzero : ∀ p ∈ s,
                  b.repr z p * (if p.1 = a₀ then 1 else 0) * (if p.2 = b₀ then 1 else 0) = 0 := by
                intro p hp
                by_cases h1 : p.1 = a₀ <;> by_cases h2 : p.2 = b₀
                · exact absurd ((Prod.ext (x := p) (y := (a₀, b₀)) h1 h2) ▸ hp) hmem
                · simp [h1, h2]
                · simp [h1, h2]
                · simp [h1, h2]
              rw [Finset.sum_eq_zero hzero, Finsupp.notMem_support_iff.mp hmem]
  exact hsum_eval.symm.trans hsum_zero

/-- Canonical `F`-linear equivalence identifying the abstract tensor product `C₁ ⊗[F] C₂` of two
linear codes over a field `F` with `tensorProduct C₁ C₂`. -/
@[expose] noncomputable def tensorProductEquiv {F ι κ : Type*} [Field F]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    (C₁ ⊗[F] C₂) ≃ₗ[F] tensorProduct C₁ C₂ :=
  (LinearEquiv.ofInjective (tensorProductLift C₁ C₂) (injective_tensorProductLift C₁ C₂)).trans
    (LinearEquiv.ofEq _ _ (range_tensorProductLift C₁ C₂))

/-- Action of `PaperLib.InformationTheory.TensorCode.tensorProductEquiv` on a pure tensor
`f ⊗ₜ g`. -/
@[simp]
theorem tensorProductEquiv_tmul {F ι κ : Type*} [Field F]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) (f : C₁) (g : C₂) :
    ((tensorProductEquiv C₁ C₂) (f ⊗ₜ[F] g) : ι × κ → F) = outerProduct f.val g.val := rfl

/-- The dimension of `tensorProduct C₁ C₂` is the product of the dimensions of `C₁` and `C₂`. -/
theorem finrank_tensorProduct {F ι κ : Type*} [Field F]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    Module.finrank F (tensorProduct C₁ C₂) =
      Module.finrank F C₁ * Module.finrank F C₂ := by
  rw [← (tensorProductEquiv C₁ C₂).finrank_eq, Module.finrank_tensorProduct]

/-- The minimum Hamming distance of `tensorProduct C₁ C₂` for nonzero linear codes `C₁` and `C₂`
is the product of their minimum Hamming distances. -/
theorem hammingMinDist_tensorProduct {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (hC₁ : C₁ ≠ ⊥) (hC₂ : C₂ ≠ ⊥) :
    Set.hammingMinDist (tensorProduct C₁ C₂ : Set (ι × κ → F)) =
      Set.hammingMinDist (C₁ : Set (ι → F)) * Set.hammingMinDist (C₂ : Set (κ → F)) := by
  classical
  have hC₁' : C₁.toAddSubgroup ≠ ⊥ := fun h ↦ hC₁ (Submodule.toAddSubgroup_injective h)
  have hC₂' : C₂.toAddSubgroup ≠ ⊥ := fun h ↦ hC₂ (Submodule.toAddSubgroup_injective h)
  obtain ⟨f, hf, hf0, hfd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC₁'
  obtain ⟨g, hg, hg0, hgd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC₂'
  rw [Submodule.mem_toAddSubgroup] at hf hg
  rw [Submodule.coe_toAddSubgroup] at hfd hgd
  have hfg_mem : outerProduct f g ∈ tensorProduct C₁ C₂ := outerProduct_mem_tensorProduct hf hg
  have hfg0 : outerProduct f g ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf0
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg0
    exact Function.ne_iff.mpr ⟨(x₀, y₀), by
      rw [Pi.zero_apply, outerProduct_apply]
      exact mul_ne_zero hx₀ hy₀⟩
  have hle : Set.hammingMinDist (tensorProduct C₁ C₂ : Set (ι × κ → F)) ≤
      Set.hammingMinDist (C₁ : Set (ι → F)) * Set.hammingMinDist (C₂ : Set (κ → F)) := by
    calc
      Set.hammingMinDist (tensorProduct C₁ C₂ : Set (ι × κ → F))
          ≤ hammingNorm (outerProduct f g) :=
            Set.hammingMinDist_le_hammingNorm (tensorProduct C₁ C₂).zero_mem hfg_mem hfg0
      _ = hammingNorm f * hammingNorm g := hammingNorm_outerProduct f g
      _ = Set.hammingMinDist (C₁ : Set (ι → F)) * Set.hammingMinDist (C₂ : Set (κ → F)) := by
            rw [hfd, hgd]
  have hne_bot : (tensorProduct C₁ C₂).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : tensorProduct C₁ C₂ = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot'] at hfg_mem
    exact hfg0 ((Submodule.mem_bot F).mp hfg_mem)
  have hge : Set.hammingMinDist (C₁ : Set (ι → F)) * Set.hammingMinDist (C₂ : Set (κ → F)) ≤
      Set.hammingMinDist (tensorProduct C₁ C₂ : Set (ι × κ → F)) := by
    rw [← Submodule.coe_toAddSubgroup (tensorProduct C₁ C₂),
      Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro M hM hM0
    rw [Submodule.mem_toAddSubgroup] at hM
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := Function.ne_iff.mp hM0
    have hcol_mem : colSlice M x₀ ∈ C₂ := colSlice_mem_of_mem_tensorProduct hM x₀
    have hcol0 : colSlice M x₀ ≠ 0 := Function.ne_iff.mpr ⟨y₀, by simpa using hxy₀⟩
    have hd₂ : Set.hammingMinDist (C₂ : Set (κ → F)) ≤ hammingNorm (colSlice M x₀) :=
      Set.hammingMinDist_le_hammingNorm C₂.zero_mem hcol_mem hcol0
    let S : Finset κ := Finset.univ.filter fun y ↦ colSlice M x₀ y ≠ 0
    have hScard : Set.hammingMinDist (C₂ : Set (κ → F)) ≤ S.card := by
      simpa [S, hammingNorm] using hd₂
    have hrow_ge : ∀ y ∈ S, Set.hammingMinDist (C₁ : Set (ι → F)) ≤ hammingNorm (rowSlice M y) := by
      intro y hy
      have hy0 : rowSlice M y x₀ ≠ 0 := (Finset.mem_filter.mp hy).2
      have hrow0 : rowSlice M y ≠ 0 := Function.ne_iff.mpr ⟨x₀, hy0⟩
      exact Set.hammingMinDist_le_hammingNorm C₁.zero_mem
        (rowSlice_mem_of_mem_tensorProduct hM y) hrow0
    calc
      Set.hammingMinDist (C₁ : Set (ι → F)) * Set.hammingMinDist (C₂ : Set (κ → F))
          = Set.hammingMinDist (C₂ : Set (κ → F)) * Set.hammingMinDist (C₁ : Set (ι → F)) :=
              mul_comm _ _
      _ ≤ S.card * Set.hammingMinDist (C₁ : Set (ι → F)) := Nat.mul_le_mul_right _ hScard
      _ = ∑ _y ∈ S, Set.hammingMinDist (C₁ : Set (ι → F)) := (Finset.sum_const _).symm
      _ ≤ ∑ y ∈ S, hammingNorm (rowSlice M y) := Finset.sum_le_sum hrow_ge
      _ ≤ ∑ y : κ, hammingNorm (rowSlice M y) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = hammingNorm M := (hammingNorm_eq_sum_rowSlice M).symm
  exact le_antisymm hle hge

end TensorProductCode

/-! ### 3. Coordinate restriction and puncturing of tensor product codes -/

section PunctureSubtype

/-- Canonical equivalence identifying the product `↥A × ↥B` of two subtypes with the subtype
`↥(A ×ˢ B)` of the product set. -/
@[expose] def prodSubtypeEquiv {ι κ : Type*} (A : Set ι) (B : Set κ) :
    (↥A × ↥B) ≃ ↥(A ×ˢ B) where
  toFun p := ⟨(p.1.val, p.2.val), Set.mk_mem_prod p.1.property p.2.property⟩
  invFun p := (⟨p.val.1, (Set.mem_prod.mp p.property).1⟩, ⟨p.val.2, (Set.mem_prod.mp p.property).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv`. -/
theorem prodSubtypeEquiv_def {ι κ : Type*} (A : Set ι) (B : Set κ) :
    prodSubtypeEquiv A B =
      { toFun := fun p ↦ ⟨(p.1.val, p.2.val), Set.mk_mem_prod p.1.property p.2.property⟩
        invFun := fun p ↦ (⟨p.val.1, (Set.mem_prod.mp p.property).1⟩, ⟨p.val.2,
            (Set.mem_prod.mp p.property).2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Forward evaluation of `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv`. -/
@[simp]
theorem prodSubtypeEquiv_apply {ι κ : Type*} (A : Set ι) (B : Set κ) (p : ↥A × ↥B) :
    prodSubtypeEquiv A B p = ⟨(p.1.val, p.2.val), Set.mk_mem_prod p.1.property p.2.property⟩ := rfl

/-- Inverse evaluation of `PaperLib.InformationTheory.TensorCode.prodSubtypeEquiv`. -/
@[simp]
theorem prodSubtypeEquiv_symm_apply {ι κ : Type*} (A : Set ι) (B : Set κ) (p : ↥(A ×ˢ B)) :
    (prodSubtypeEquiv A B).symm p =
      (⟨p.val.1, (Set.mem_prod.mp p.property).1⟩, ⟨p.val.2, (Set.mem_prod.mp p.property).2⟩) := rfl

end PunctureSubtype

section PunctureTensorProduct

/-- Puncturing commutes with tensor products up to the canonical coordinate equivalence
`prodSubtypeEquiv A B`. -/
theorem map_puncture_tensorProduct {F ι κ : Type*} [Field F]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) (A : Set ι) (B : Set κ) :
    (tensorProduct (puncture C₁ A) (puncture C₂ B)).map
        (LinearEquiv.funCongrLeft F F (prodSubtypeEquiv A B).symm).toLinearMap =
      puncture (tensorProduct C₁ C₂) (A ×ˢ B) := by
  let φ := (LinearEquiv.funCongrLeft F F (prodSubtypeEquiv A B).symm).toLinearMap
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorProduct_def, Submodule.span_le]
    rintro w ⟨f', hf', g', hg', rfl⟩
    obtain ⟨f, hf, hff'⟩ := mem_puncture.mp hf'
    obtain ⟨g, hg, hgg'⟩ := mem_puncture.mp hg'
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_puncture]
    refine ⟨outerProduct f g, outerProduct_mem_tensorProduct hf hg, fun p ↦ ?_⟩
    change f p.val.1 * g p.val.2 =
      f' ⟨p.val.1, (Set.mem_prod.mp p.property).1⟩ * g' ⟨p.val.2, (Set.mem_prod.mp p.property).2⟩
    rw [← hff', ← hgg']
  · rw [puncture_def, Submodule.map_le_iff_le_comap, tensorProduct_def, Submodule.span_le]
    rintro w ⟨f, hf, g, hg, rfl⟩
    let f' : ↥A → F := fun x ↦ f x.val
    let g' : ↥B → F := fun y ↦ g y.val
    have hf' : f' ∈ puncture C₁ A := mem_puncture.mpr ⟨f, hf, fun _ ↦ rfl⟩
    have hg' : g' ∈ puncture C₂ B := mem_puncture.mpr ⟨g, hg, fun _ ↦ rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine ⟨outerProduct f' g', outerProduct_mem_tensorProduct hf' hg', ?_⟩
    ext p
    rfl

/-- Any codeword in `tensorProduct (puncture C₁ A) (puncture C₂ B)` is the
restriction to `A ×ˢ B` of a codeword in `tensorProduct C₁ C₂`. -/
theorem exists_mem_tensorProduct_restrict_eq {F ι κ : Type*} [Field F]
    {C₁ : LinearCode F ι} {C₂ : LinearCode F κ} {A : Set ι} {B : Set κ}
    {M : ↥A × ↥B → F}
    (hM : M ∈ tensorProduct (puncture C₁ A) (puncture C₂ B)) :
    ∃ N ∈ tensorProduct C₁ C₂, ∀ (x : ↥A) (y : ↥B), N (x.val, y.val) = M (x, y) := by
  let φ := (LinearEquiv.funCongrLeft F F (prodSubtypeEquiv A B).symm).toLinearMap
  have hmap : φ M ∈ puncture (tensorProduct C₁ C₂) (A ×ˢ B) := by
    rw [← map_puncture_tensorProduct C₁ C₂ A B]
    exact Submodule.mem_map_of_mem hM
  obtain ⟨N, hN, hNM⟩ := mem_puncture.mp hmap
  refine ⟨N, hN, fun x y ↦ ?_⟩
  have h1 := hNM (prodSubtypeEquiv A B (x, y))
  simpa [φ, LinearEquiv.funCongrLeft_apply] using h1

end PunctureTensorProduct

/-! ### 4. Hadamard product of linear codes -/

section HadamardProduct

open scoped Pointwise

/-- The Hadamard (coordinatewise) product `hadamardProduct C₁ C₂` of two linear codes
`C₁ C₂ : LinearCode R ι`, defined as submodule multiplication `C₁ * C₂` in `ι → R`. -/
@[expose] def hadamardProduct {R ι : Type*} [CommSemiring R]
    (C₁ C₂ : LinearCode R ι) : LinearCode R ι :=
  C₁ * C₂

/-- Defining span presentation for `PaperLib.InformationTheory.TensorCode.hadamardProduct`. -/
theorem hadamardProduct_def {R ι : Type*} [CommSemiring R]
    (C₁ C₂ : LinearCode R ι) :
    hadamardProduct C₁ C₂ = Submodule.span R {w | ∃ f ∈ C₁, ∃ g ∈ C₂, f * g = w} := by
  rw [hadamardProduct, Submodule.mul_eq_span_mul_set]
  congr 1

/-- The Hadamard product of two linear codes coincides with their submodule product in the
function algebra `ι → R`. -/
theorem hadamardProduct_eq_mul {R ι : Type*} [CommSemiring R]
    (C₁ C₂ : LinearCode R ι) :
    hadamardProduct C₁ C₂ = C₁ * C₂ := rfl

/-- The coordinatewise product `f * g` of codewords `f ∈ C₁` and `g ∈ C₂` belongs to
`hadamardProduct C₁ C₂`. -/
theorem mul_mem_hadamardProduct {R ι : Type*} [CommSemiring R]
    {C₁ C₂ : LinearCode R ι} {f g : ι → R} (hf : f ∈ C₁) (hg : g ∈ C₂) :
    f * g ∈ hadamardProduct C₁ C₂ :=
  Submodule.mul_mem_mul hf hg

/-- The Hadamard product of linear codes is commutative. -/
theorem hadamardProduct_comm {R ι : Type*} [CommSemiring R]
    (C₁ C₂ : LinearCode R ι) :
    hadamardProduct C₁ C₂ = hadamardProduct C₂ C₁ :=
  mul_comm C₁ C₂

/-- The Hadamard product of linear codes is associative. -/
theorem hadamardProduct_assoc {R ι : Type*} [CommSemiring R]
    (C₁ C₂ C₃ : LinearCode R ι) :
    hadamardProduct (hadamardProduct C₁ C₂) C₃ =
      hadamardProduct C₁ (hadamardProduct C₂ C₃) :=
  mul_assoc C₁ C₂ C₃

/-- The Hadamard product of linear codes is monotone in both arguments. -/
@[gcongr]
theorem hadamardProduct_mono {R ι : Type*} [CommSemiring R]
    {C₁ C₁' C₂ C₂' : LinearCode R ι} (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    hadamardProduct C₁ C₂ ≤ hadamardProduct C₁' C₂' :=
  mul_le_mul' h₁ h₂

/-- Hadamard product on the left with the zero code yields the zero code. -/
@[simp]
theorem hadamardProduct_bot_left {R ι : Type*} [CommSemiring R]
    (C₂ : LinearCode R ι) :
    hadamardProduct (⊥ : LinearCode R ι) C₂ = ⊥ :=
  Submodule.bot_mul C₂

/-- Hadamard product on the right with the zero code yields the zero code. -/
@[simp]
theorem hadamardProduct_bot_right {R ι : Type*} [CommSemiring R]
    (C₁ : LinearCode R ι) :
    hadamardProduct C₁ (⊥ : LinearCode R ι) = ⊥ :=
  Submodule.mul_bot C₁

/-- Every code is contained in its Hadamard product with the ambient word space. -/
theorem le_hadamardProduct_top_right {R ι : Type*} [CommSemiring R]
    (C : LinearCode R ι) :
    C ≤ hadamardProduct C (⊤ : LinearCode R ι) := fun f hf ↦ by
  simpa using mul_mem_hadamardProduct hf (Submodule.mem_top (x := (1 : ι → R)))

/-- The Hadamard product commutes with the tensor product of linear codes. -/
theorem hadamardProduct_tensorProduct {R ι κ : Type*} [CommSemiring R]
    (C₁ D₁ : LinearCode R ι) (C₂ D₂ : LinearCode R κ) :
    hadamardProduct (tensorProduct C₁ C₂) (tensorProduct D₁ D₂) =
      tensorProduct (hadamardProduct C₁ D₁) (hadamardProduct C₂ D₂) := by
  have hmul : ∀ (f₁ f₂ : ι → R) (g₁ g₂ : κ → R),
      outerProduct f₁ g₁ * outerProduct f₂ g₂ = outerProduct (f₁ * f₂) (g₁ * g₂) := by
    intro f₁ f₂ g₁ g₂
    ext ⟨x, y⟩
    simp [mul_mul_mul_comm]
  apply le_antisymm
  · rw [hadamardProduct_eq_mul, Submodule.mul_le]
    intro A hA B hB
    induction hA using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f₁, hf₁, g₁, hg₁, rfl⟩ := h
      induction hB using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨f₂, hf₂, g₂, hg₂, rfl⟩ := h'
        rw [hmul]
        exact outerProduct_mem_tensorProduct
          (mul_mem_hadamardProduct hf₁ hf₂) (mul_mem_hadamardProduct hg₁ hg₂)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hx
  · rw [tensorProduct_def, Submodule.span_le]
    rintro w ⟨f, hf, g, hg, rfl⟩
    rw [hadamardProduct_def] at hf hg
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := h
      induction hg using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := h'
        rw [← hmul]
        exact mul_mem_hadamardProduct
          (outerProduct_mem_tensorProduct hf₁ hg₁) (outerProduct_mem_tensorProduct hf₂ hg₂)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul]
        exact Submodule.smul_mem _ r hx
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply]
      exact add_mem hx hy
    | smul r x _ hx =>
      simp only [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r hx

end HadamardProduct

/-! ### 5. Normalized Hamming distance, distance to a code, and tensor-product robustness -/

section Robustness

/-- Normalized Hamming distance `hammingDist f g / Fintype.card ι` between two words
`f g : ι → α` on a finite coordinate type `ι` (taking value `0` when `ι` is empty). -/
@[expose] noncomputable def relHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f g : ι → α) : ℝ :=
  (hammingDist f g : ℝ) / (Fintype.card ι : ℝ)

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.relHammingDist`. -/
theorem relHammingDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    relHammingDist f g = (hammingDist f g : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- The normalized Hamming distance from any word to itself is zero. -/
@[simp]
theorem relHammingDist_self {ι α : Type*} [Fintype ι] [DecidableEq α] (f : ι → α) :
    relHammingDist f f = 0 := by
  simp [relHammingDist_def]

/-- Normalized Hamming distance is symmetric. -/
theorem relHammingDist_comm {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    relHammingDist f g = relHammingDist g f := by
  simp [relHammingDist_def, hammingDist_comm]

/-- Normalized Hamming distance is nonnegative. -/
theorem relHammingDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    0 ≤ relHammingDist f g := by
  rw [relHammingDist_def]
  positivity

/-- Normalized Hamming distance never exceeds `1`. -/
theorem relHammingDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    relHammingDist f g ≤ 1 := by
  rw [relHammingDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- Triangle inequality for normalized Hamming distance. -/
theorem relHammingDist_triangle {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f g h : ι → α) :
    relHammingDist f h ≤ relHammingDist f g + relHammingDist g h := by
  rw [relHammingDist_def, relHammingDist_def, relHammingDist_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hammingDist_triangle f g h

/-- On a nonempty finite coordinate type, normalized Hamming distance vanishes if and only if the
two words are equal. -/
@[simp]
theorem relHammingDist_eq_zero {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    {f g : ι → α} :
    relHammingDist f g = 0 ↔ f = g := by
  rw [relHammingDist_def, div_eq_zero_iff]
  simp [Fintype.card_ne_zero]

/-- Normalized Hamming distance from a word `f : ι → α` to a code `C : Set (ι → α)`
(taking value `0` when `C` or `ι` is empty). -/
@[expose] noncomputable def relCodeDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (C : Set (ι → α)) : ℝ :=
  ((sInf {d : ℕ | ∃ g ∈ C, hammingDist f g = d} : ℕ) : ℝ) / (Fintype.card ι : ℝ)

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.relCodeDist`. -/
theorem relCodeDist_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (C : Set (ι → α)) :
    relCodeDist f C =
      ((sInf {d : ℕ | ∃ g ∈ C, hammingDist f g = d} : ℕ) : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Normalized Hamming distance to a code is nonnegative. -/
theorem relCodeDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (C : Set (ι → α)) :
    0 ≤ relCodeDist f C := by
  rw [relCodeDist_def]
  positivity

/-- The normalized Hamming distance from `f` to `C` is bounded above by the normalized Hamming
distance from `f` to any codeword `g ∈ C`. -/
theorem relCodeDist_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f g : ι → α} {C : Set (ι → α)} (hg : g ∈ C) :
    relCodeDist f C ≤ relHammingDist f g := by
  rw [relCodeDist_def, relHammingDist_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg, rfl⟩)

/-- For a nonempty code `C`, the normalized Hamming distance from any word to `C` is at most
`1`. -/
theorem relCodeDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) {C : Set (ι → α)} (hC : C.Nonempty) :
    relCodeDist f C ≤ 1 := by
  obtain ⟨g, hg⟩ := hC
  exact (relCodeDist_le hg).trans (relHammingDist_le_one f g)

/-- Every codeword `f ∈ C` has normalized Hamming distance `0` to `C`. -/
@[simp]
theorem relCodeDist_eq_zero_of_mem {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : ι → α} {C : Set (ι → α)} (hf : f ∈ C) :
    relCodeDist f C = 0 :=
  le_antisymm ((relCodeDist_le hf).trans_eq (relHammingDist_self f)) (relCodeDist_nonneg f C)

/-- For a nonempty code `C`, the normalized Hamming distance from `f` to `C` is attained by some
codeword `g ∈ C`. -/
theorem exists_relHammingDist_eq_relCodeDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) {C : Set (ι → α)} (hC : C.Nonempty) :
    ∃ g ∈ C, relHammingDist f g = relCodeDist f C := by
  obtain ⟨g₀, hg₀⟩ := hC
  obtain ⟨g, hg, hdist⟩ := Nat.sInf_mem
    (s := {d : ℕ | ∃ g ∈ C, hammingDist f g = d}) ⟨_, g₀, hg₀, rfl⟩
  exact ⟨g, hg, by rw [relHammingDist_def, relCodeDist_def, hdist]⟩

/-- Triangle inequality for normalized Hamming distance to a nonempty code. -/
theorem relCodeDist_triangle {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f g : ι → α) {C : Set (ι → α)} (hC : C.Nonempty) :
    relCodeDist f C ≤ relHammingDist f g + relCodeDist g C := by
  obtain ⟨c, hc, hdist⟩ := exists_relHammingDist_eq_relCodeDist g hC
  calc
    relCodeDist f C ≤ relHammingDist f c := relCodeDist_le hc
    _ ≤ relHammingDist f g + relHammingDist g c := relHammingDist_triangle f g c
    _ = relHammingDist f g + relCodeDist g C := by rw [hdist]

/-- Inclusion reverses normalized Hamming distance to a nonempty code. -/
theorem relCodeDist_anti {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) {C D : Set (ι → α)} (hCD : C ⊆ D) (hC : C.Nonempty) :
    relCodeDist f D ≤ relCodeDist f C := by
  obtain ⟨c, hc, hdist⟩ := exists_relHammingDist_eq_relCodeDist f hC
  exact hdist ▸ relCodeDist_le (hCD hc)

/-- A pair of linear codes `(C₁, C₂)` is **`ρ`-robust** as a tensor product code if `0 ≤ ρ ≤ 1`
and for every matrix `M : ι × κ → F`, `ρ * relCodeDist M (tensorProduct C₁ C₂)` is bounded
above by `(1 / 2) * (relCodeDist M (tensorProduct C₁ ⊤) + relCodeDist M (tensorProduct ⊤ C₂))`.
-/
@[expose] def IsRobustTensorCode {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧
    ∀ M : ι × κ → F,
      ρ * relCodeDist M (tensorProduct C₁ C₂ : Set (ι × κ → F)) ≤
        (1 / 2) *
          (relCodeDist M (tensorProduct C₁ (⊤ : LinearCode F κ) : Set (ι × κ → F)) +
            relCodeDist M (tensorProduct (⊤ : LinearCode F ι) C₂ : Set (ι × κ → F)))

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.IsRobustTensorCode`. -/
theorem isRobustTensorCode_def {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) (ρ : ℝ) :
    IsRobustTensorCode C₁ C₂ ρ =
      (0 ≤ ρ ∧ ρ ≤ 1 ∧
        ∀ M : ι × κ → F,
          ρ * relCodeDist M (tensorProduct C₁ C₂ : Set (ι × κ → F)) ≤
            (1 / 2) *
              (relCodeDist M (tensorProduct C₁ (⊤ : LinearCode F κ) : Set (ι × κ → F)) +
                relCodeDist M (tensorProduct (⊤ : LinearCode F ι) C₂ : Set (ι × κ → F)))) := rfl

/-- Logical characterization of `PaperLib.InformationTheory.TensorCode.IsRobustTensorCode`. -/
@[grind =]
theorem isRobustTensorCode_iff {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) (ρ : ℝ) :
    IsRobustTensorCode C₁ C₂ ρ ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧
        ∀ M : ι × κ → F,
          ρ * relCodeDist M (tensorProduct C₁ C₂ : Set (ι × κ → F)) ≤
            (1 / 2) *
              (relCodeDist M (tensorProduct C₁ (⊤ : LinearCode F κ) : Set (ι × κ → F)) +
                relCodeDist M (tensorProduct (⊤ : LinearCode F ι) C₂ : Set (ι × κ → F))) :=
  Iff.rfl

/-- Tensor-product robustness is monotone downward in the robustness parameter `ρ ∈ [0, 1]`. -/
theorem isRobustTensorCode_mono {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    {ρ ρ' : ℝ} (h : IsRobustTensorCode C₁ C₂ ρ) (h0 : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    IsRobustTensorCode C₁ C₂ ρ' := by
  refine ⟨h0, hρ.trans h.2.1, fun M ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hρ (relCodeDist_nonneg _ _)).trans (h.2.2 M)

/-- Every pair of linear codes is `0`-robust. -/
theorem isRobustTensorCode_zero {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    IsRobustTensorCode C₁ C₂ 0 := by
  refine ⟨le_rfl, zero_le_one, fun M ↦ ?_⟩
  rw [zero_mul]
  exact mul_nonneg (by norm_num) (add_nonneg (relCodeDist_nonneg _ _) (relCodeDist_nonneg _ _))

/-- Tensoring any linear code on the right with the ambient space `⊤` is `(1 / 2)`-robust. -/
theorem isRobustTensorCode_top_right {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C₁ : LinearCode F ι) :
    IsRobustTensorCode C₁ (⊤ : LinearCode F κ) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun M ↦ ?_⟩
  have h0 : 0 ≤ relCodeDist M
      ((tensorProduct (⊤ : LinearCode F ι) (⊤ : LinearCode F κ) : LinearCode F (ι × κ)) :
        Set (ι × κ → F)) := relCodeDist_nonneg _ _
  linarith

/-- Tensoring any linear code on the left with the ambient space `⊤` is `(1 / 2)`-robust. -/
theorem isRobustTensorCode_top_left {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C₂ : LinearCode F κ) :
    IsRobustTensorCode (⊤ : LinearCode F ι) C₂ (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun M ↦ ?_⟩
  have h0 : 0 ≤ relCodeDist M
      ((tensorProduct (⊤ : LinearCode F ι) (⊤ : LinearCode F κ) : LinearCode F (ι × κ)) :
        Set (ι × κ → F)) := relCodeDist_nonneg _ _
  linarith

/-- The ambient tensor product `tensorProduct ⊤ ⊤` is `1`-robust. -/
theorem isRobustTensorCode_top_top {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] :
    IsRobustTensorCode (⊤ : LinearCode F ι) (⊤ : LinearCode F κ) 1 := by
  refine ⟨zero_le_one, le_rfl, fun M ↦ ?_⟩
  simp [tensorProduct_top_top]

end Robustness

/-! ### 6. Domain-authentic witnesses and sharpness -/

section Witnesses

/-- The length-`2` repetition code over a field `F`. -/
@[expose] def repCodeTwo (F : Type*) [Field F] : LinearCode F (Fin 2) :=
  Submodule.span F {fun _ : Fin 2 ↦ (1 : F)}

/-- Defining equation for `PaperLib.InformationTheory.TensorCode.repCodeTwo`. -/
theorem repCodeTwo_def (F : Type*) [Field F] :
    repCodeTwo F = Submodule.span F {fun _ : Fin 2 ↦ (1 : F)} := rfl

private lemma mem_repCodeTwo_zmod_two_iff (f : Fin 2 → ZMod 2) :
    f ∈ repCodeTwo (ZMod 2) ↔ f = 0 ∨ f = fun _ ↦ 1 := by
  rw [repCodeTwo_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma mem_repCodeTwo_zmod_two_tensor_iff (M : Fin 2 × Fin 2 → ZMod 2) :
    M ∈ tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) ↔
      M = 0 ∨ M = fun _ ↦ 1 := by
  rw [mem_tensorProduct_iff]
  constructor
  · rintro ⟨hrow, hcol⟩
    rcases (mem_repCodeTwo_zmod_two_iff (rowSlice M 0)).mp (hrow 0) with h0 | h0
    · left
      ext ⟨x, y⟩
      have hx0 : M (x, 0) = 0 := congrFun h0 x
      rcases (mem_repCodeTwo_zmod_two_iff (colSlice M x)).mp (hcol x) with hcx | hcx
      · exact congrFun hcx y
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        exact absurd (hx0.symm.trans (congrFun hcx 0)) h01
    · right
      ext ⟨x, y⟩
      have hx0 : M (x, 0) = 1 := congrFun h0 x
      rcases (mem_repCodeTwo_zmod_two_iff (colSlice M x)).mp (hcol x) with hcx | hcx
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        exact absurd (hx0.symm.trans (congrFun hcx 0)) h10
      · exact congrFun hcx y
  · rintro (rfl | rfl)
    · exact ⟨fun y ↦ (repCodeTwo (ZMod 2)).zero_mem, fun x ↦ (repCodeTwo (ZMod 2)).zero_mem⟩
    · refine ⟨fun y ↦ (mem_repCodeTwo_zmod_two_iff _).mpr (Or.inr rfl),
        fun x ↦ (mem_repCodeTwo_zmod_two_iff _).mpr (Or.inr rfl)⟩

private lemma hammingDist_zero_even_of_rowSlice (A : Fin 2 × Fin 2 → ZMod 2)
    (hA : ∀ y : Fin 2, rowSlice A y ∈ repCodeTwo (ZMod 2)) :
    hammingDist A 0 = 0 ∨ hammingDist A 0 = 2 ∨ hammingDist A 0 = 4 := by
  have hrow : ∀ y : Fin 2, hammingDist (rowSlice A y) 0 = 0 ∨
      hammingDist (rowSlice A y) 0 = 2 := by
    intro y
    rcases (mem_repCodeTwo_zmod_two_iff (rowSlice A y)).mp (hA y) with hry | hry
    · left; rw [hry, hammingDist_self]
    · right; rw [hry]; decide
  have hsum : hammingDist A 0 =
      hammingDist (rowSlice A 0) 0 + hammingDist (rowSlice A 1) 0 := by
    simpa only [hammingDist_zero_right, Fin.sum_univ_two] using
      hammingNorm_eq_sum_rowSlice A
  rcases hrow 0 with h0 | h0 <;> rcases hrow 1 with h1 | h1 <;> omega

private lemma hammingDist_zero_even_of_colSlice (A : Fin 2 × Fin 2 → ZMod 2)
    (hA : ∀ x : Fin 2, colSlice A x ∈ repCodeTwo (ZMod 2)) :
    hammingDist A 0 = 0 ∨ hammingDist A 0 = 2 ∨ hammingDist A 0 = 4 := by
  have hcol : ∀ x : Fin 2, hammingDist (colSlice A x) 0 = 0 ∨
      hammingDist (colSlice A x) 0 = 2 := by
    intro x
    rcases (mem_repCodeTwo_zmod_two_iff (colSlice A x)).mp (hA x) with hcx | hcx
    · left; rw [hcx, hammingDist_self]
    · right; rw [hcx]; decide
  have hsum : hammingDist A 0 =
      hammingDist (colSlice A 0) 0 + hammingDist (colSlice A 1) 0 := by
    simpa only [hammingDist_zero_right, Fin.sum_univ_two] using
      hammingNorm_eq_sum_colSlice A
  rcases hcol 0 with h0 | h0 <;> rcases hcol 1 with h1 | h1 <;> omega

private lemma even_hammingDist_add_hammingDist_zero (A B : Fin 2 × Fin 2 → ZMod 2) :
    ∃ k : ℕ, hammingDist A B + hammingDist A 0 + hammingDist B 0 = 2 * k := by
  have hpt : ∀ p : Fin 2 × Fin 2,
      ∃ k : ℕ,
        (if A p ≠ B p then 1 else 0) + (if A p ≠ 0 then 1 else 0) +
          (if B p ≠ 0 then 1 else 0) = 2 * k := by
    intro p
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (A p) with ha | ha <;> rcases h01 (B p) with hb | hb
    · exact ⟨0, by simp [ha, hb]⟩
    · exact ⟨1, by simp [ha, hb]⟩
    · exact ⟨1, by simp [ha, hb]⟩
    · exact ⟨1, by simp [ha, hb]⟩
  choose f hf using hpt
  refine ⟨∑ p : Fin 2 × Fin 2, f p, ?_⟩
  rw [hammingDist, hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hf p

private lemma half_le_relCodeDist_of_even_code (M : Fin 2 × Fin 2 → ZMod 2)
    (C : LinearCode (ZMod 2) (Fin 2 × Fin 2)) (hMC : M ∉ C) (hM2 : hammingDist M 0 = 2)
    (hC_even : ∀ G ∈ C, hammingDist G 0 = 0 ∨ hammingDist G 0 = 2 ∨ hammingDist G 0 = 4) :
    1 / 2 ≤ relCodeDist M (C : Set (Fin 2 × Fin 2 → ZMod 2)) := by
  obtain ⟨G, hGC, hGdist⟩ := exists_relHammingDist_eq_relCodeDist M ⟨0, C.zero_mem⟩
  rw [← hGdist, relHammingDist_def]
  have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
  rw [hcard]
  have hne0 : hammingDist M G ≠ 0 := fun h0 ↦ hMC ((hammingDist_eq_zero.mp h0) ▸ hGC)
  have hne1 : hammingDist M G ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := even_hammingDist_add_hammingDist_zero M G
    rcases hC_even G hGC with h0 | h2 | h4 <;> omega
  have hge2 : (2 : ℝ) ≤ hammingDist M G := by exact_mod_cast (by omega : 2 ≤ hammingDist M G)
  linarith

/-- The binary `[2, 1, 2]` repetition code tensor square is `(1 / 2)`-robust. -/
theorem isRobustTensorCode_repCodeTwo_zmod_two :
    IsRobustTensorCode (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun M ↦ ?_⟩
  have hsum_wt : hammingDist M 0 + hammingDist M (fun _ ↦ (1 : ZMod 2)) = 4 := by
    rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    calc
      (∑ x : Fin 2 × Fin 2,
          ((if M x ≠ 0 then 1 else 0) + (if M x ≠ (1 : ZMod 2) then 1 else 0)))
          = ∑ _x : Fin 2 × Fin 2, 1 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rcases h01 (M p) with hp | hp <;> simp [hp]
      _ = 4 := by decide
  have hmin_le : min (hammingDist M 0) (hammingDist M (fun _ ↦ (1 : ZMod 2))) ≤ 2 := by omega
  have htensor_le :
      relCodeDist M
          (tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) :
            Set (Fin 2 × Fin 2 → ZMod 2)) ≤
        1 / 2 := by
    have h0 : (0 : Fin 2 × Fin 2 → ZMod 2) ∈
        tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) :=
      Submodule.zero_mem _
    have h1 : (fun _ : Fin 2 × Fin 2 ↦ (1 : ZMod 2)) ∈
        tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) :=
      (mem_repCodeTwo_zmod_two_tensor_iff _).mpr (Or.inr rfl)
    have hd0 := relCodeDist_le (f := M) h0
    have hd1 := relCodeDist_le (f := M) h1
    rw [relHammingDist_def] at hd0 hd1
    have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    rw [hcard] at hd0 hd1
    rcases le_total (hammingDist M 0) (hammingDist M (fun _ ↦ (1 : ZMod 2))) with h | h
    · have hle2 : (hammingDist M 0 : ℝ) ≤ 2 := by exact_mod_cast (min_eq_left h ▸ hmin_le)
      linarith
    · have hle2 : (hammingDist M (fun _ ↦ (1 : ZMod 2)) : ℝ) ≤ 2 := by
        exact_mod_cast (min_eq_right h ▸ hmin_le)
      linarith
  by_cases hM : M ∈ tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2))
  · rw [relCodeDist_eq_zero_of_mem hM, mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (relCodeDist_nonneg _ _) (relCodeDist_nonneg _ _))
  · have hnot : M ∉ tensorProduct (repCodeTwo (ZMod 2)) (⊤ : LinearCode (ZMod 2) (Fin 2)) ∨
        M ∉ tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2)) := by
      by_contra hboth
      push Not at hboth
      rw [mem_tensorProduct_top_right] at hboth
      rw [mem_tensorProduct_top_left] at hboth
      exact hM (mem_tensorProduct_iff.mpr hboth)
    have hge_quarter : ∀ (C : LinearCode (ZMod 2) (Fin 2 × Fin 2)),
        M ∉ C → 1 / 4 ≤ relCodeDist M (C : Set (Fin 2 × Fin 2 → ZMod 2)) := by
      intro C hMC
      obtain ⟨G, hGC, hGdist⟩ := exists_relHammingDist_eq_relCodeDist M ⟨0, C.zero_mem⟩
      rw [← hGdist, relHammingDist_def]
      have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
      rw [hcard]
      have hne : M ≠ G := fun h ↦ hMC (h ▸ hGC)
      have hpos : 1 ≤ hammingDist M G := hammingDist_pos.mpr hne
      have hposR : (1 : ℝ) ≤ hammingDist M G := by exact_mod_cast hpos
      linarith
    have hwt2_of_even :
        hammingDist M 0 = 0 ∨ hammingDist M 0 = 2 ∨ hammingDist M 0 = 4 →
          hammingDist M 0 = 2 := by
      rintro (h0 | h2' | h4)
      · exact absurd ((mem_repCodeTwo_zmod_two_tensor_iff M).mpr
          (Or.inl (hammingDist_eq_zero.mp h0))) hM
      · exact h2'
      · have h1' : M = fun _ ↦ 1 := by
          rw [← hammingDist_eq_zero]
          omega
        exact absurd ((mem_repCodeTwo_zmod_two_tensor_iff M).mpr (Or.inr h1')) hM
    rcases hnot with h1 | h2
    · by_cases h2 : M ∈ tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2))
      · rw [mem_tensorProduct_top_left] at h2
        have hM_wt2 : hammingDist M 0 = 2 :=
          hwt2_of_even (hammingDist_zero_even_of_colSlice M h2)
        have hr1_half := half_le_relCodeDist_of_even_code M
          (tensorProduct (repCodeTwo (ZMod 2)) (⊤ : LinearCode (ZMod 2) (Fin 2))) h1 hM_wt2
          fun R hRC ↦ hammingDist_zero_even_of_rowSlice R
            (mem_tensorProduct_top_right.mp hRC)
        have hr2 := relCodeDist_nonneg M
          ((tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2)) :
            LinearCode (ZMod 2) (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2 → ZMod 2))
        linarith
      · have hr1 := hge_quarter _ h1
        have hr2 := hge_quarter _ h2
        linarith
    · by_cases h1 : M ∈ tensorProduct (repCodeTwo (ZMod 2)) (⊤ : LinearCode (ZMod 2) (Fin 2))
      · rw [mem_tensorProduct_top_right] at h1
        have hM_wt2 : hammingDist M 0 = 2 :=
          hwt2_of_even (hammingDist_zero_even_of_rowSlice M h1)
        have hr2_half := half_le_relCodeDist_of_even_code M
          (tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2))) h2 hM_wt2
          fun C hCC ↦ hammingDist_zero_even_of_colSlice C
            (mem_tensorProduct_top_left.mp hCC)
        have hr1 := relCodeDist_nonneg M
          ((tensorProduct (repCodeTwo (ZMod 2)) (⊤ : LinearCode (ZMod 2) (Fin 2)) :
            LinearCode (ZMod 2) (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2 → ZMod 2))
        linarith
      · have hr1 := hge_quarter _ h1
        have hr2 := hge_quarter _ h2
        linarith

/-- Sharpness witness: the binary `[2, 1, 2]` repetition code tensor square is not `1`-robust.
-/
theorem not_isRobustTensorCode_repCodeTwo_zmod_two_one :
    ¬ IsRobustTensorCode (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) 1 := by
  intro h
  let M : Fin 2 × Fin 2 → ZMod 2 := fun p ↦ if p.1 = 0 then 1 else 0
  have hspec := h.2.2 M
  have hM_col : M ∈ tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2)) := by
    rw [mem_tensorProduct_top_left]
    intro x
    fin_cases x
    · exact (mem_repCodeTwo_zmod_two_iff _).mpr (Or.inr (by ext y; simp [M]))
    · exact (mem_repCodeTwo_zmod_two_iff _).mpr (Or.inl (by ext y; simp [M]))
  have hd_col : relCodeDist M
      ((tensorProduct (⊤ : LinearCode (ZMod 2) (Fin 2)) (repCodeTwo (ZMod 2)) :
        LinearCode (ZMod 2) (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2 → ZMod 2)) = 0 :=
    relCodeDist_eq_zero_of_mem hM_col
  have hd_row : relCodeDist M
      ((tensorProduct (repCodeTwo (ZMod 2)) (⊤ : LinearCode (ZMod 2) (Fin 2)) :
        LinearCode (ZMod 2) (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2 → ZMod 2)) ≤ 1 / 2 := by
    refine (relCodeDist_le (f := M) (g := 0) (Submodule.zero_mem _)).trans_eq ?_
    rw [relHammingDist_def]
    have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    have hdist : hammingDist M 0 = 2 := by decide
    rw [hcard, hdist]
    norm_num
  have hd_tensor :
      1 / 2 ≤
        relCodeDist M
          (tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)) :
            Set (Fin 2 × Fin 2 → ZMod 2)) := by
    obtain ⟨G, hGC, hGdist⟩ := exists_relHammingDist_eq_relCodeDist M
      ⟨0, Submodule.zero_mem (tensorProduct (repCodeTwo (ZMod 2)) (repCodeTwo (ZMod 2)))⟩
    rw [← hGdist, relHammingDist_def]
    have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    rw [hcard]
    rcases (mem_repCodeTwo_zmod_two_tensor_iff G).mp hGC with rfl | rfl
    · have hdist : hammingDist M 0 = 2 := by decide
      rw [hdist]
      norm_num
    · have hdist : hammingDist M (fun _ ↦ 1) = 2 := by decide
      rw [hdist]
      norm_num
  linarith

/-- Non-vacuity and sharpness witness: there exist a field `F` and a linear code
`C : LinearCode F (Fin 2)` such that `(C, C)` is `(1 / 2)`-robust yet not `1`-robust. -/
theorem exists_isRobustTensorCode_fin_two :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (C : LinearCode F (Fin 2)),
      IsRobustTensorCode C C (1 / 2) ∧ ¬ IsRobustTensorCode C C 1 :=
  ⟨ZMod 2, inferInstance, inferInstance, repCodeTwo (ZMod 2),
    isRobustTensorCode_repCodeTwo_zmod_two, not_isRobustTensorCode_repCodeTwo_zmod_two_one⟩

end Witnesses

end PaperLib.InformationTheory.TensorCode
