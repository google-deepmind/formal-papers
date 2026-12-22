/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Bochner.CharFun.PosDef
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Product Reproducing Kernels, Scalar Gram Matrices, and Radial Basis Kernels

This file develops scalar positive-semidefinite and strictly positive-definite kernels on arbitrary
data types, finite Gram matrices and kernel evaluation vectors, Kronecker-product factorization and
permanence for product kernels, the bridge to Mathlib's Moore--Aronszajn reproducing kernel Hilbert
space construction `RKHS.OfKernel`, and concrete radial basis kernels on real inner product spaces
(the Gaussian kernel, the inverse multiquadric kernel, and the non-PSD Hardy forward multiquadric).

## Main declarations

* `RKHS.gramMatrix`, `RKHS.kernelVec`: finite Gram matrix and kernel evaluation vector.
* `RKHS.IsPsdKernel`, `RKHS.IsStrictPdKernel`: symmetric positive-semidefinite and strictly
  positive-definite scalar kernels on an arbitrary type `Z`.
* `RKHS.prodKernel`, `RKHS.gramMatrix_prodKernel_prod`, `RKHS.kernelVec_prodKernel_prod`,
  `RKHS.inv_gramMatrix_prodKernel_prod`, `RKHS.IsPsdKernel.prod`, `RKHS.IsStrictPdKernel.prod`:
  product kernels, Kronecker factorization of product-grid Gram matrices and inverses, and closure
  of PSD and strictly PD kernels under products.
* `RKHS.toOpKernel`, `RKHS.IsPsdKernel.posSemidef_toOpKernel`, `RKHS.inner_kerFun_one`,
  `RKHS.kerFun_one_apply`, `RKHS.inner_kerFun_one_kerFun_one`: lifting a real PSD kernel to
  Mathlib's operator-valued RKHS `RKHS.OfKernel`.
* `RKHS.gaussianKernel`, `RKHS.isPsdKernel_gaussianKernel`, `RKHS.isStrictPdKernel_gaussianKernel`:
  the Gaussian radial basis kernel on any real inner product space, proved positive semidefinite
  and strictly positive definite for `σ > 0`.
* `RKHS.hardyForwardMultiquadric`, `RKHS.not_isPsdKernel_hardyForwardMultiquadric`: the
  positive-exponent Hardy multiquadric is not positive semidefinite on `ℝ`.
* `RKHS.inverseMultiquadric`, `RKHS.isPsdKernel_inverseMultiquadric`,
  `RKHS.isStrictPdKernel_inverseMultiquadric`: the inverse multiquadric kernel as a Laplace scale
  mixture of Gaussian kernels, proved positive semidefinite and strictly positive definite for
  `σ > 0`.

## References

* Thomas de Jong, Siep Weiland, Mircea Lazar, *A Kernelized Operator Approach to Nonlinear
  Data-Enabled Predictive Control*, arXiv:2501.17500 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped Kronecker InnerProductSpace ComplexOrder Topology

namespace RKHS

/-! ### Core scalar kernel API -/

section ScalarKernel

variable {Z : Type*}

/-- The Gram matrix of a scalar kernel `k : Z → Z → ℝ` on an indexed family `z : ι → Z`, with
`(i, j)`-entry `k (z i) (z j)`. -/
def gramMatrix (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (z i) (z j)

/-- Definitional equation for `RKHS.gramMatrix`. -/
theorem gramMatrix_def (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) :
    gramMatrix k z = Matrix.of fun i j ↦ k (z i) (z j) := by
  rfl

@[simp, grind =]
theorem gramMatrix_apply (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) (i j : ι) :
    gramMatrix k z i j = k (z i) (z j) := by
  rfl

/-- The kernel evaluation (feature) vector of `k : Z → Z → ℝ` at a query point `w : Z` against a
sample family `z : ι → Z`, with `i`-th entry `k w (z i)`. -/
def kernelVec (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) (w : Z) : ι → ℝ :=
  fun i ↦ k w (z i)

/-- Definitional equation for `RKHS.kernelVec`. -/
theorem kernelVec_def (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) (w : Z) :
    kernelVec k z w = fun i ↦ k w (z i) := by
  rfl

@[simp, grind =]
theorem kernelVec_apply (k : Z → Z → ℝ) {ι : Type*} (z : ι → Z) (w : Z) (i : ι) :
    kernelVec k z w i = k w (z i) := by
  rfl

/-- A real scalar kernel `k : Z → Z → ℝ` is **positive semidefinite** if it is symmetric and every
finite Gram matrix `gramMatrix k z` for `z : Fin T → Z` is positive semidefinite. -/
def IsPsdKernel (k : Z → Z → ℝ) : Prop :=
  (∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧ ∀ (T : ℕ) (z : Fin T → Z), (gramMatrix k z).PosSemidef

/-- Definitional equation for `RKHS.IsPsdKernel`. -/
theorem isPsdKernel_def (k : Z → Z → ℝ) :
    IsPsdKernel k =
      ((∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧ ∀ (T : ℕ) (z : Fin T → Z), (gramMatrix k z).PosSemidef) := by
  rfl

/-- Characterization of `RKHS.IsPsdKernel` by symmetry and positive semidefiniteness of all
`Fin T`-indexed Gram matrices. -/
@[grind =]
theorem isPsdKernel_iff {k : Z → Z → ℝ} :
    IsPsdKernel k ↔
      (∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧ ∀ (T : ℕ) (z : Fin T → Z), (gramMatrix k z).PosSemidef := by
  rfl

/-- A positive-semidefinite scalar kernel is symmetric. -/
theorem IsPsdKernel.symm {k : Z → Z → ℝ} (hk : IsPsdKernel k) (z₁ z₂ : Z) :
    k z₁ z₂ = k z₂ z₁ :=
  hk.1 z₁ z₂

/-- For any finite index type `ι` and sample family `z : ι → Z`, the Gram matrix of a
positive-semidefinite scalar kernel is positive semidefinite. -/
theorem IsPsdKernel.posSemidef_gramMatrix {k : Z → Z → ℝ} (hk : IsPsdKernel k)
    {ι : Type*} [Finite ι] (z : ι → Z) : (gramMatrix k z).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsub : gramMatrix k z = (gramMatrix k (z ∘ e.symm)).submatrix e e := by
    ext i j
    simp
  rw [hsub]
  exact (hk.2 (Fintype.card ι) (z ∘ e.symm)).submatrix e

/-- Every diagonal value `k z z` of a positive-semidefinite scalar kernel is nonnegative. -/
theorem IsPsdKernel.diag_nonneg {k : Z → Z → ℝ} (hk : IsPsdKernel k) (z : Z) : 0 ≤ k z z := by
  simpa using (hk.2 1 (fun _ ↦ z)).diag_nonneg (i := (0 : Fin 1))

/-- A real scalar kernel `k : Z → Z → ℝ` is **strictly positive definite** if it is symmetric and
every finite Gram matrix `gramMatrix k z` on an injective family `z : Fin T → Z` is positive
definite. -/
def IsStrictPdKernel (k : Z → Z → ℝ) : Prop :=
  (∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧
    ∀ (T : ℕ) (z : Fin T → Z), Function.Injective z → (gramMatrix k z).PosDef

/-- Definitional equation for `RKHS.IsStrictPdKernel`. -/
theorem isStrictPdKernel_def (k : Z → Z → ℝ) :
    IsStrictPdKernel k =
      ((∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧
        ∀ (T : ℕ) (z : Fin T → Z), Function.Injective z → (gramMatrix k z).PosDef) := by
  rfl

/-- Characterization of `RKHS.IsStrictPdKernel` by symmetry and positive definiteness of all
`Fin T`-indexed Gram matrices on injective families. -/
@[grind =]
theorem isStrictPdKernel_iff {k : Z → Z → ℝ} :
    IsStrictPdKernel k ↔
      (∀ z₁ z₂, k z₁ z₂ = k z₂ z₁) ∧
        ∀ (T : ℕ) (z : Fin T → Z), Function.Injective z → (gramMatrix k z).PosDef := by
  rfl

/-- A strictly positive-definite scalar kernel is symmetric. -/
theorem IsStrictPdKernel.symm {k : Z → Z → ℝ} (hk : IsStrictPdKernel k) (z₁ z₂ : Z) :
    k z₁ z₂ = k z₂ z₁ :=
  hk.1 z₁ z₂

/-- For any finite index type `ι` and injective family `z : ι → Z`, the Gram matrix of a strictly
positive-definite scalar kernel is positive definite. -/
theorem IsStrictPdKernel.posDef_gramMatrix {k : Z → Z → ℝ} (hk : IsStrictPdKernel k)
    {ι : Type*} [Finite ι] {z : ι → Z} (hz : Function.Injective z) :
    (gramMatrix k z).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsub : gramMatrix k z = (gramMatrix k (z ∘ e.symm)).submatrix e e := by
    ext i j
    simp
  rw [hsub]
  exact (hk.2 (Fintype.card ι) (z ∘ e.symm) (hz.comp e.symm.injective)).submatrix e.injective

/-- Every strictly positive-definite scalar kernel is positive semidefinite. -/
theorem IsStrictPdKernel.isPsdKernel {k : Z → Z → ℝ} (hk : IsStrictPdKernel k) :
    IsPsdKernel k := by
  classical
  refine ⟨hk.1, fun T z ↦ ?_⟩
  let S : Finset Z := Finset.univ.image z
  let u : S → Z := Subtype.val
  have hu : (gramMatrix k u).PosDef := hk.posDef_gramMatrix Subtype.val_injective
  let φ : Fin T → S := fun i ↦ ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
  have hsub : gramMatrix k z = (gramMatrix k u).submatrix φ φ := by
    ext i j
    simp [u, φ]
  rw [hsub]
  exact hu.posSemidef.submatrix φ

/-- Every diagonal value `k z z` of a strictly positive-definite scalar kernel is strictly
positive. -/
theorem IsStrictPdKernel.diag_pos {k : Z → Z → ℝ} (hk : IsStrictPdKernel k) (z : Z) :
    0 < k z z := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ z) := fun a b _ ↦ Subsingleton.elim a b
  simpa using (hk.2 1 (fun _ ↦ z) hinj).diag_pos (i := (0 : Fin 1))

end ScalarKernel

/-! ### Product kernels and Kronecker factorization -/

section ProductKernel

variable {Z₁ Z₂ : Type*}

/-- The product kernel `(k₁ ⊗ k₂)((u₁, x₁), (u₂, x₂)) = k₁ u₁ u₂ * k₂ x₁ x₂` on `Z₁ × Z₂`. -/
def prodKernel (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ) : (Z₁ × Z₂) → (Z₁ × Z₂) → ℝ :=
  fun p q ↦ k₁ p.1 q.1 * k₂ p.2 q.2

/-- Definitional equation for `RKHS.prodKernel`. -/
theorem prodKernel_def (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ) :
    prodKernel k₁ k₂ = fun p q ↦ k₁ p.1 q.1 * k₂ p.2 q.2 := by
  rfl

@[simp, grind =]
theorem prodKernel_apply (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ) (p q : Z₁ × Z₂) :
    prodKernel k₁ k₂ p q = k₁ p.1 q.1 * k₂ p.2 q.2 := by
  rfl

/-- The Gram matrix of the product kernel on a product grid `(i, j) ↦ (u i, x j)` equals the
Kronecker product of the factor Gram matrices. -/
theorem gramMatrix_prodKernel_prod (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ)
    {ι₁ ι₂ : Type*} (u : ι₁ → Z₁) (x : ι₂ → Z₂) :
    gramMatrix (prodKernel k₁ k₂) (fun p : ι₁ × ι₂ ↦ (u p.1, x p.2)) =
      gramMatrix k₁ u ⊗ₖ gramMatrix k₂ x := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply]

/-- The kernel evaluation vector of the product kernel on a product grid factors entrywise as the
product of the factor kernel evaluation vectors. -/
theorem kernelVec_prodKernel_prod (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ)
    {ι₁ ι₂ : Type*} (u : ι₁ → Z₁) (x : ι₂ → Z₂) (u' : Z₁) (x' : Z₂) :
    kernelVec (prodKernel k₁ k₂) (fun p : ι₁ × ι₂ ↦ (u p.1, x p.2)) (u', x') =
      fun p ↦ kernelVec k₁ u u' p.1 * kernelVec k₂ x x' p.2 := by
  ext ⟨i, j⟩
  simp

/-- The product of two positive-semidefinite scalar kernels is positive semidefinite (by the Schur
product theorem). -/
theorem IsPsdKernel.prod {k₁ : Z₁ → Z₁ → ℝ} {k₂ : Z₂ → Z₂ → ℝ}
    (hk₁ : IsPsdKernel k₁) (hk₂ : IsPsdKernel k₂) :
    IsPsdKernel (prodKernel k₁ k₂) := by
  refine ⟨fun p q ↦ by simp [hk₁.symm p.1 q.1, hk₂.symm p.2 q.2], fun T z ↦ ?_⟩
  have hhad : gramMatrix (prodKernel k₁ k₂) z =
      Matrix.hadamard (gramMatrix k₁ (Prod.fst ∘ z)) (gramMatrix k₂ (Prod.snd ∘ z)) := by
    ext i j
    simp
  rw [hhad]
  exact (hk₁.2 T (Prod.fst ∘ z)).hadamard (hk₂.2 T (Prod.snd ∘ z))

/-- If the factor Gram matrices `gramMatrix k₁ u` and `gramMatrix k₂ x` are positive definite on
finite index sets `ι₁` and `ι₂`, then the product-grid Gram matrix of `prodKernel k₁ k₂` is
positive definite. -/
theorem posDef_gramMatrix_prodKernel_prod {k₁ : Z₁ → Z₁ → ℝ} {k₂ : Z₂ → Z₂ → ℝ}
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] {u : ι₁ → Z₁} {x : ι₂ → Z₂}
    (hu : (gramMatrix k₁ u).PosDef) (hx : (gramMatrix k₂ x).PosDef) :
    (gramMatrix (prodKernel k₁ k₂) (fun p : ι₁ × ι₂ ↦ (u p.1, x p.2))).PosDef := by
  rw [gramMatrix_prodKernel_prod]
  exact hu.kronecker hx

/-- The inverse of the product-grid Gram matrix of `prodKernel k₁ k₂` equals the Kronecker product
of the inverses of the factor Gram matrices. -/
theorem inv_gramMatrix_prodKernel_prod (k₁ : Z₁ → Z₁ → ℝ) (k₂ : Z₂ → Z₂ → ℝ)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (u : ι₁ → Z₁) (x : ι₂ → Z₂) :
    (gramMatrix (prodKernel k₁ k₂) (fun p : ι₁ × ι₂ ↦ (u p.1, x p.2)))⁻¹ =
      (gramMatrix k₁ u)⁻¹ ⊗ₖ (gramMatrix k₂ x)⁻¹ := by
  rw [gramMatrix_prodKernel_prod, Matrix.inv_kronecker]

/-- The product of two strictly positive-definite scalar kernels is strictly positive definite. -/
theorem IsStrictPdKernel.prod {k₁ : Z₁ → Z₁ → ℝ} {k₂ : Z₂ → Z₂ → ℝ}
    (hk₁ : IsStrictPdKernel k₁) (hk₂ : IsStrictPdKernel k₂) :
    IsStrictPdKernel (prodKernel k₁ k₂) := by
  classical
  refine ⟨fun p q ↦ by simp [hk₁.symm p.1 q.1, hk₂.symm p.2 q.2], fun T z hz ↦ ?_⟩
  let S₁ : Finset Z₁ := Finset.univ.image (Prod.fst ∘ z)
  let S₂ : Finset Z₂ := Finset.univ.image (Prod.snd ∘ z)
  let u : S₁ → Z₁ := Subtype.val
  let x : S₂ → Z₂ := Subtype.val
  have hgrid : (gramMatrix (prodKernel k₁ k₂) (fun p : S₁ × S₂ ↦ (u p.1, x p.2))).PosDef :=
    posDef_gramMatrix_prodKernel_prod (hk₁.posDef_gramMatrix Subtype.val_injective)
      (hk₂.posDef_gramMatrix Subtype.val_injective)
  let φ : Fin T → S₁ × S₂ := fun i ↦
    (⟨(z i).1, Finset.mem_image_of_mem (Prod.fst ∘ z) (Finset.mem_univ i)⟩,
     ⟨(z i).2, Finset.mem_image_of_mem (Prod.snd ∘ z) (Finset.mem_univ i)⟩)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    apply hz
    apply Prod.ext
    · exact congrArg (fun p : S₁ × S₂ ↦ p.1.val) hij
    · exact congrArg (fun p : S₁ × S₂ ↦ p.2.val) hij
  have hsub : gramMatrix (prodKernel k₁ k₂) z =
      (gramMatrix (prodKernel k₁ k₂) (fun p : S₁ × S₂ ↦ (u p.1, x p.2))).submatrix φ φ := by
    ext i j
    simp [φ, u, x]
  rw [hsub]
  exact hgrid.submatrix hφ_inj

end ProductKernel

/-! ### Bridge to Mathlib's `RKHS.OfKernel` -/

section OpKernelBridge

variable {Z : Type*}

/-- Lift a real scalar kernel `k : Z → Z → ℝ` to a matrix of bounded linear operators
`ℝ →L[ℝ] ℝ` given by scalar multiplication `k x y • ContinuousLinearMap.id ℝ ℝ`. -/
def toOpKernel (k : Z → Z → ℝ) : Matrix Z Z (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id ℝ ℝ

/-- Definitional equation for `RKHS.toOpKernel`. -/
theorem toOpKernel_def (k : Z → Z → ℝ) :
    toOpKernel k = Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

@[simp, grind =]
theorem toOpKernel_apply (k : Z → Z → ℝ) (x y : Z) :
    toOpKernel k x y = k x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- Every positive-semidefinite real scalar kernel lifts via `RKHS.toOpKernel` to a positive
semidefinite operator-valued kernel in the sense of Mathlib's `RKHS.OfKernel`. -/
theorem IsPsdKernel.posSemidef_toOpKernel {k : Z → Z → ℝ} (hk : IsPsdKernel k) :
    (toOpKernel k).PosSemidef := by
  classical
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, hk.symm x y]
  · let S : Finset Z := vv.support
    let z : S → Z := Subtype.val
    let c : S → ℝ := fun i ↦ vv i.val
    have hpsd := (hk.posSemidef_gramMatrix z).dotProduct_mulVec_nonneg c
    have hsum : vv.sum (fun x w ↦ vv.sum fun x' w' ↦ ⟪toOpKernel k x' x w, w'⟫_ℝ) =
        star c ⬝ᵥ gramMatrix k z *ᵥ c := by
      simp only [Finsupp.sum, S, toOpKernel_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, dotProduct, mulVec, Pi.star_apply,
        star_trivial, gramMatrix_apply, z, c]
      rw [← Finset.sum_attach vv.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach vv.support, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hk.symm j.val i.val]
      ring
    rw [RCLike.re_to_real, hsum]
    exact hpsd

/-- Reproducing property of `RKHS.OfKernel (toOpKernel k)`: the inner product of `f` with the
scalar kernel section `kerFun (OfKernel (toOpKernel k)) x 1` equals `f x`. -/
theorem inner_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (f : OfKernel (toOpKernel k)) (x : Z) :
    ⟪f, kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ = f x := by
  simp [RKHS.inner_kerFun]

/-- Pointwise evaluation of the scalar kernel section `kerFun (OfKernel (toOpKernel k)) y 1` at `x`
equals `k x y`. -/
theorem kerFun_one_apply {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef] (y x : Z) :
    kerFun (OfKernel (toOpKernel k)) y 1 x = k x y := by
  simp [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]

/-- Inner product of two scalar kernel sections in `RKHS.OfKernel (toOpKernel k)`:
`⟪kerFun _ y 1, kerFun _ x 1⟫_ℝ = k x y`. -/
theorem inner_kerFun_one_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef] (x y : Z) :
    ⟪kerFun (OfKernel (toOpKernel k)) y 1, kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ = k x y := by
  rw [inner_kerFun_one, kerFun_one_apply]

end OpKernelBridge

/-! ### Concrete radial kernels on real inner product spaces -/

section RadialKernelDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The real Gaussian radial basis kernel `k_σ(x, y) = exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2)` on a
normed additive commutative group `E`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2)

/-- Definitional equation for `RKHS.gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianKernel_self (σ : ℝ) (x : E) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel]

/-- Symmetry of the Gaussian kernel `gaussianKernel σ`. -/
theorem gaussianKernel_symm (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  simp [gaussianKernel, norm_sub_rev]

/-- The Gaussian kernel takes strictly positive values everywhere. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : E) : 0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is bounded above by `1`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : E) : gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel, Real.exp_le_one_iff]
  have h : 0 ≤ (1 / σ ^ 2) * ‖x - y‖ ^ 2 := by positivity
  linarith

/-- The Hardy forward (positive-exponent) multiquadric function
`h(x, y) = √(1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2)` on a normed additive commutative group `E`. -/
noncomputable def hardyForwardMultiquadric (σ : ℝ) (x y : E) : ℝ :=
  Real.sqrt (1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2)

/-- Definitional equation for `RKHS.hardyForwardMultiquadric`. -/
theorem hardyForwardMultiquadric_def (σ : ℝ) (x y : E) :
    hardyForwardMultiquadric σ x y = Real.sqrt (1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2) := by
  rfl

/-- The inverse multiquadric radial basis kernel
`h_inv(x, y) = (1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2) ^ (-(1 / 2 : ℝ))` on a normed additive commutative
group `E`. -/
noncomputable def inverseMultiquadric (σ : ℝ) (x y : E) : ℝ :=
  (1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional equation for `RKHS.inverseMultiquadric`. -/
theorem inverseMultiquadric_def (σ : ℝ) (x y : E) :
    inverseMultiquadric σ x y = (1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem inverseMultiquadric_self (σ : ℝ) (x : E) : inverseMultiquadric σ x x = 1 := by
  simp [inverseMultiquadric]

/-- Symmetry of the inverse multiquadric kernel `inverseMultiquadric σ`. -/
theorem inverseMultiquadric_symm (σ : ℝ) (x y : E) :
    inverseMultiquadric σ x y = inverseMultiquadric σ y x := by
  simp [inverseMultiquadric, norm_sub_rev]

/-- The inverse multiquadric kernel takes strictly positive values everywhere. -/
theorem inverseMultiquadric_pos (σ : ℝ) (x y : E) : 0 < inverseMultiquadric σ x y := by
  rw [inverseMultiquadric]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The inverse multiquadric kernel is bounded above by `1`. -/
theorem inverseMultiquadric_le_one (σ : ℝ) (x y : E) : inverseMultiquadric σ x y ≤ 1 := by
  rw [inverseMultiquadric]
  have hge : (1 : ℝ) ≤ 1 + (1 / σ ^ 2) * ‖x - y‖ ^ 2 := by
    have h : 0 ≤ (1 / σ ^ 2) * ‖x - y‖ ^ 2 := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)

end RadialKernelDefs

section RadialKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every real bandwidth parameter `σ`, the Gaussian radial basis kernel `gaussianKernel σ` is
a positive-semidefinite scalar kernel on `E`. -/
theorem isPsdKernel_gaussianKernel (σ : ℝ) :
    IsPsdKernel (gaussianKernel (E := E) σ) := by
  refine ⟨gaussianKernel_symm σ, fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, gaussianKernel_symm]
  · have hc : 0 ≤ (1 / σ ^ 2 : ℝ) := by positivity
    have hC := (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := E) hc).submatrix z
    have hquad := hC.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℂ))
    have hre : ((star x ⬝ᵥ gramMatrix (gaussianKernel σ) z *ᵥ x : ℝ) : ℂ) =
        star (fun i ↦ (x i : ℂ)) ⬝ᵥ
          (Matrix.submatrix (fun a b : E ↦ Complex.exp (-((1 / σ ^ 2) * ‖a - b‖ ^ 2 : ℝ))) z z) *ᵥ
            (fun i ↦ (x i : ℂ)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, RCLike.star_def,
        Complex.conj_ofReal, gramMatrix_apply, gaussianKernel, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_exp, neg_mul, Complex.ofReal_neg]
      rfl
    rw [← hre, Complex.zero_le_real] at hquad
    exact hquad

/-- Helper: in any real inner product space, a finite family of nonzero vectors admits a vector `w`
with nonzero inner product against every member of the family. -/
private theorem exists_forall_inner_ne_zero {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite I] {u : I → V} (hu : ∀ i, u i ≠ 0) :
    ∃ w : V, ∀ i, ⟪w, u i⟫_ℝ ≠ 0 := by
  classical
  have hfin : ∀ n (v : Fin n → V), (∀ k, v k ≠ 0) → ∃ w : V, ∀ k, ⟪w, v k⟫_ℝ ≠ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ ↦ ⟨0, fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro v hv
      obtain ⟨w₀, hw₀⟩ := ih (fun k : Fin m ↦ v k.castSucc) (fun k ↦ hv k.castSucc)
      let bad : Fin (m + 1) → ℝ := fun k ↦ -⟪w₀, v k⟫_ℝ / ⟪v (Fin.last m), v k⟫_ℝ
      have hcard : ((Finset.univ : Finset (Fin (m + 1))).image bad).card <
          ((Finset.range (m + 2)).image (Nat.cast : ℕ → ℝ)).card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Finset.card_image_le.trans_lt (by simp)
      obtain ⟨t, _, ht_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨w₀ + t • v (Fin.last m), fun k hzero ↦ ?_⟩
      rw [inner_add_left, real_inner_smul_left] at hzero
      by_cases hsl : ⟪v (Fin.last m), v k⟫_ℝ = 0
      · rw [hsl, mul_zero, add_zero] at hzero
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · exact hw₀ j hzero
        · exact hv (Fin.last m) (inner_self_eq_zero.mp hsl)
      · exact ht_not_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
          dsimp [bad]
          rw [div_eq_iff hsl]
          linarith⟩)
  let _ : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  obtain ⟨w, hw⟩ := hfin (Fintype.card I) (fun k ↦ u (e k)) (fun k ↦ hu (e k))
  exact ⟨w, fun i ↦ by simpa using hw (e.symm i)⟩

/-- Helper: derivative of `s ↦ ∑ i, c i * α i ^ k * exp (α i * s)` is the `(k + 1)`-st sum. -/
private theorem hasDerivAt_sum_cexp_pow {T : ℕ} (α c : Fin T → ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin T, c i * α i ^ k * Complex.exp (α i * (s : ℂ)))
      (∑ i : Fin T, c i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
  have hterm (i : Fin T) :
      HasDerivAt (fun s : ℝ ↦ c i * α i ^ k * Complex.exp (α i * (s : ℂ)))
        (c i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α i * (s : ℂ)) (α i) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (α i)
    have heq : c i * α i ^ k * (Complex.exp (α i * (t : ℂ)) * α i) =
        c i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ)) := by ring
    exact heq ▸ h1.cexp.const_mul (c i * α i ^ k)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin T))) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin T, fun s : ℝ ↦ c i * α i ^ k * Complex.exp (α i * (s : ℂ))) =
      fun s : ℝ ↦ ∑ i : Fin T, c i * α i ^ k * Complex.exp (α i * (s : ℂ)) := by
    ext s
    simp [Finset.sum_apply]
  exact hfun ▸ hsum

/-- Helper: distinct complex exponentials `t ↦ exp (α i * t)` are linearly independent on `ℝ`. -/
private theorem eq_zero_of_forall_sum_cexp_eq_zero {T : ℕ} {α : Fin T → ℂ}
    (hα : Function.Injective α) {c : Fin T → ℂ}
    (hsum : ∀ t : ℝ, ∑ i : Fin T, c i * Complex.exp (α i * (t : ℂ)) = 0) :
    c = 0 := by
  have hk : ∀ (k : ℕ) (t : ℝ),
      ∑ i : Fin T, c i * α i ^ k * Complex.exp (α i * (t : ℂ)) = 0 := by
    intro k
    induction k with
    | zero => exact fun t ↦ by simpa using hsum t
    | succ k ih =>
      intro t
      have hconst : (fun s : ℝ ↦ ∑ i : Fin T, c i * α i ^ k * Complex.exp (α i * (s : ℂ))) =
          fun _ ↦ (0 : ℂ) := funext ih
      have hderiv := (hasDerivAt_sum_cexp_pow α c k t).deriv
      rw [hconst, deriv_const] at hderiv
      exact hderiv.symm
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα fun k ↦ by
    simpa using hk (k : ℕ) 0

/-- Helper: the standard Gaussian measure on a finite-dimensional real inner product space has
full support (`IsOpenPosMeasure`). -/
private theorem isOpenPosMeasure_stdGaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (stdGaussian V).IsOpenPosMeasure := by
  have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have _ : (Measure.pi fun _ : Fin (Module.finrank ℝ V) ↦ gaussianReal 0 1).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : Fin (Module.finrank ℝ V) ↦ gaussianReal 0 1)
  let b := stdOrthonormalBasis ℝ V
  let f : (Fin (Module.finrank ℝ V) → ℝ) → V := fun x ↦ ∑ i, x i • b i
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hf_surj : Function.Surjective f := fun v ↦
    ⟨fun i ↦ b.repr v i, b.sum_repr v⟩
  simpa [stdGaussian, b, f] using hf_cont.isOpenPosMeasure_map (μ := Measure.pi fun _ ↦
    gaussianReal 0 1) hf_surj

/-- For every `σ > 0`, the Gaussian radial basis kernel `gaussianKernel σ` is strictly positive
definite on any real inner product space `E`. -/
theorem isStrictPdKernel_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    IsStrictPdKernel (gaussianKernel (E := E) σ) := by
  refine ⟨gaussianKernel_symm σ, fun T z hz ↦ ?_⟩
  have hpsd := (isPsdKernel_gaussianKernel (E := E) σ).2 T z
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have hnonneg : 0 ≤ star x ⬝ᵥ gramMatrix (gaussianKernel σ) z *ᵥ x :=
    hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  let W := Submodule.span ℝ (Set.range z)
  have _ : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range z)
  let _mW : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  let _ : (stdGaussian W).IsOpenPosMeasure := isOpenPosMeasure_stdGaussian
  let w : Fin T → W := fun i ↦ ⟨z i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hw_inj : Function.Injective w := fun i j hij ↦ hz (congrArg Subtype.val hij)
  let c₀ : ℝ := 1 / σ ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  let s : ℝ := Real.sqrt (2 * c₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let t : Fin T → W := fun i ↦ s • w i
  let c : Fin T → ℂ := fun i ↦ (x i : ℂ)
  have hint_eq : ((star x ⬝ᵥ gramMatrix (gaussianKernel σ) z *ᵥ x : ℝ) : ℂ) =
      ((∫ y, ‖∑ i : Fin T, c i * Complex.exp ((⟪y, t i⟫_ℝ : ℂ) * I)‖ ^ 2 ∂stdGaussian W : ℝ) :
        ℂ) := by
    rw [← TauCeti.charFun_sum_mul_conj_eq_integral (μ := stdGaussian W) Finset.univ c t]
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
      gaussianKernel, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, c]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcf : charFun (stdGaussian W) (t i - t j) =
        Complex.exp (-((1 / σ ^ 2) * ‖z i - z j‖ ^ 2 : ℝ)) := by
      have hsub : t i - t j = s • (w i - w j) := by
        simp [t, smul_sub]
      rw [hsub, TauCeti.charFun_stdGaussian_sqrt_smul hc₀_pos.le]
      simp [c₀, w]
    rw [hcf, Complex.conj_ofReal, Complex.ofReal_exp, neg_mul, Complex.ofReal_neg]
    ring
  have hint_zero :
      ∫ y, ‖∑ i : Fin T, c i * Complex.exp ((⟪y, t i⟫_ℝ : ℂ) * I)‖ ^ 2 ∂stdGaussian W = 0 := by
    apply Complex.ofReal_injective
    rw [← hint_eq, ← hzero, Complex.ofReal_zero]
  let Φ : W → ℂ := fun y ↦ ∑ i : Fin T, c i * Complex.exp ((⟪y, t i⟫_ℝ : ℂ) * I)
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const))
  have hΨ_cont : Continuous (fun y : W ↦ ‖Φ y‖ ^ 2) := (continuous_norm.comp hΦ_cont).pow 2
  have hΨ_int : Integrable (fun y : W ↦ ‖Φ y‖ ^ 2) (stdGaussian W) := by
    have hbd : ∀ y : W, ‖‖Φ y‖ ^ 2‖ ≤ (∑ i : Fin T, ‖c i‖) ^ 2 := fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖Φ y‖
          ≤ ∑ i : Fin T, ‖c i * Complex.exp ((⟪y, t i⟫_ℝ : ℂ) * I)‖ := norm_sum_le _ _
        _ = ∑ i : Fin T, ‖c i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (integrable_const ((∑ i : Fin T, ‖c i‖) ^ 2)).mono'
      hΨ_cont.aestronglyMeasurable (ae_of_all _ hbd)
  have hΨ_ae_zero : (fun y : W ↦ ‖Φ y‖ ^ 2) =ᵐ[stdGaussian W] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΨ_int).mp hint_zero
  have hΨ_eq_zero : (fun y : W ↦ ‖Φ y‖ ^ 2) = 0 :=
    (stdGaussian W).eq_of_ae_eq hΨ_ae_zero hΨ_cont continuous_const
  have hΦ_zero : ∀ y : W, Φ y = 0 := fun y ↦ by
    have hy : ‖Φ y‖ ^ 2 = 0 := congrFun hΨ_eq_zero y
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  let P := {p : Fin T × Fin T // p.1 ≠ p.2}
  obtain ⟨v, hv⟩ := exists_forall_inner_ne_zero (V := W) (I := P)
    (u := fun p ↦ t p.val.1 - t p.val.2) fun p ↦ by
      refine sub_ne_zero.mpr fun h ↦ p.property ?_
      exact hw_inj (smul_right_injective W hs_pos.ne' h)
  let α : Fin T → ℂ := fun i ↦ (⟪v, t i⟫_ℝ : ℂ) * I
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    by_contra hne
    have hinner : ⟪v, t i⟫_ℝ = ⟪v, t j⟫_ℝ :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hij)
    exact hv ⟨(i, j), hne⟩ (by rw [inner_sub_right, hinner, sub_self])
  have hline : ∀ r : ℝ, ∑ i : Fin T, c i * Complex.exp (α i * (r : ℂ)) = 0 := fun r ↦ by
    have hval := hΦ_zero (r • v)
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hval
    congr 2
    simp only [α, real_inner_smul_left, Complex.ofReal_mul]
    ring
  have hc0 : c = 0 := eq_zero_of_forall_sum_cexp_eq_zero hα_inj hline
  ext i
  exact Complex.ofReal_injective (congrFun hc0 i)

/-- The Hardy forward multiquadric is not positive semidefinite on `ℝ` for any `σ > 0`: its
`2 × 2` Gram matrix at `0` and `σ` evaluates on `![1, -1]` to `2 - 2 √ 2 < 0`. -/
theorem not_isPsdKernel_hardyForwardMultiquadric {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsPsdKernel (hardyForwardMultiquadric (E := ℝ) σ) := by
  intro hpsd
  let z : Fin 2 → ℝ := ![0, σ]
  let c : Fin 2 → ℝ := ![1, -1]
  have hnonneg : 0 ≤ star c ⬝ᵥ gramMatrix (hardyForwardMultiquadric σ) z *ᵥ c :=
    (hpsd.2 2 z).dotProduct_mulVec_nonneg c
  have hσ2 : (1 / σ ^ 2) * σ ^ 2 = 1 := by
    field_simp [hσ.ne']
  have h00 : hardyForwardMultiquadric (E := ℝ) σ 0 0 = 1 := by
    simp [hardyForwardMultiquadric]
  have h11 : hardyForwardMultiquadric (E := ℝ) σ σ σ = 1 := by
    simp [hardyForwardMultiquadric]
  have h01 : hardyForwardMultiquadric (E := ℝ) σ 0 σ = Real.sqrt 2 := by
    rw [hardyForwardMultiquadric, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, hσ2]
    norm_num
  have h10 : hardyForwardMultiquadric (E := ℝ) σ σ 0 = Real.sqrt 2 := by
    rw [hardyForwardMultiquadric, sub_zero, Real.norm_eq_abs, sq_abs, hσ2]
    norm_num
  have hval : star c ⬝ᵥ gramMatrix (hardyForwardMultiquadric σ) z *ᵥ c = 2 - 2 * Real.sqrt 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, c, z, h00, h11, h01, h10]
    ring
  rw [hval] at hnonneg
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Laplace integral representation of `r ^ (-(1 / 2))` for `r > 0`:
`r ^ (-(1 / 2)) = (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi 0, t ^ (-(1 / 2)) * exp (-(r * t))`. -/
private theorem rpow_neg_half_eq_integral {r : ℝ} (hr : 0 < r) :
    r ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t : ℝ in Set.Ioi 0, t ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * t)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) (r := r) (by norm_num) hr
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.Gamma_one_half_eq] at h
  have hrpow : (1 / r) ^ (1 / 2 : ℝ) = r ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  rw [hrpow] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h]
  field_simp [hpi]

/-- Integrability of `t ↦ t ^ (-(1 / 2)) * exp (-(r * t))` on `Set.Ioi 0` for `r ≥ 1`. -/
private theorem integrableOn_rpow_neg_half_mul_exp {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * t))) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * t)))
      (volume.restrict (Set.Ioi 0)) := by
    have hm1 : Measurable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) :=
      measurable_id.pow_const _
    have hm2 : Measurable (fun t : ℝ ↦ Real.exp (-(r * t))) :=
      Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg)
    exact (hm1.mul hm2).aestronglyMeasurable
  refine hbase.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_le : Real.exp (-(r * t)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpow : t ^ ((1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [hpow, mul_comm]
  exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg ht_pos.le _)

omit [InnerProductSpace ℝ E] in
/-- Quadratic-form Laplace representation for the inverse multiquadric kernel:
`xᵀ K_inv x = (√π)⁻¹ ∫_{t > 0} t^{-1/2} e^{-t} (xᵀ K_{gauss}(σ / √t) x) dt`. -/
private theorem quadForm_inverseMultiquadric_eq_integral (σ : ℝ) {T : ℕ} (z : Fin T → E)
    (x : Fin T → ℝ) :
    star x ⬝ᵥ gramMatrix (inverseMultiquadric σ) z *ᵥ x =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t : ℝ in Set.Ioi 0,
          t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            (star x ⬝ᵥ gramMatrix (gaussianKernel (σ / Real.sqrt t)) z *ᵥ x) := by
  have hr_ge (i j : Fin T) : 1 ≤ 1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2 := by
    have h : 0 ≤ (1 / σ ^ 2) * ‖z i - z j‖ ^ 2 := by positivity
    linarith
  have hint_term (i j : Fin T) :
      IntegrableOn
        (fun t : ℝ ↦
          x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t)))))
        (Set.Ioi 0) :=
    ((integrableOn_rpow_neg_half_mul_exp (hr_ge i j)).const_mul (x j)).const_mul (x i)
  have hcongr :
      ∫ t : ℝ in Set.Ioi 0,
          t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            (star x ⬝ᵥ gramMatrix (gaussianKernel (σ / Real.sqrt t)) z *ᵥ x) =
        ∫ t : ℝ in Set.Ioi 0,
          ∑ i : Fin T, ∑ j : Fin T,
            x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
      gaussianKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp :
        Real.exp (-t) * Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2) =
          Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t)) := by
      rw [← Real.exp_add]
      congr 1
      rw [div_pow, hsq]
      by_cases hσ0 : σ = 0
      · simp [hσ0]
      · field_simp [hσ0, ht_pos.ne']
        ring
    calc t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
          (x i * (Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2) * x j))
        = x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-t) * Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2)))) := by
          ring
      _ = x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t)))) := by
          rw [hexp]
  rw [hcongr]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term _ j,
    integral_const_mul]
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
    inverseMultiquadric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hr_pos : 0 < 1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2 := lt_of_lt_of_le zero_lt_one (hr_ge i j)
  rw [rpow_neg_half_eq_integral hr_pos]
  ring

/-- For every real bandwidth parameter `σ`, the inverse multiquadric kernel `inverseMultiquadric σ`
is a positive-semidefinite scalar kernel on `E`. -/
theorem isPsdKernel_inverseMultiquadric (σ : ℝ) :
    IsPsdKernel (inverseMultiquadric (E := E) σ) := by
  refine ⟨inverseMultiquadric_symm σ, fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, inverseMultiquadric_symm]
  · rw [quadForm_inverseMultiquadric_eq_integral σ z x]
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have hq : 0 ≤ star x ⬝ᵥ gramMatrix (gaussianKernel (σ / Real.sqrt t)) z *ᵥ x :=
      ((isPsdKernel_gaussianKernel (E := E) (σ / Real.sqrt t)).2 T z).dotProduct_mulVec_nonneg x
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hq

/-- For every `σ > 0`, the inverse multiquadric kernel `inverseMultiquadric σ` is strictly positive
definite on any real inner product space `E`. -/
theorem isStrictPdKernel_inverseMultiquadric {σ : ℝ} (hσ : 0 < σ) :
    IsStrictPdKernel (inverseMultiquadric (E := E) σ) := by
  refine ⟨inverseMultiquadric_symm σ, fun T z hz ↦ ?_⟩
  have hpsd := (isPsdKernel_inverseMultiquadric (E := E) σ).2 T z
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  rw [quadForm_inverseMultiquadric_eq_integral σ z x]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) ?_
  let f : ℝ → ℝ := fun t ↦
    t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
      (star x ⬝ᵥ gramMatrix (gaussianKernel (σ / Real.sqrt t)) z *ᵥ x)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hr_ge (i j : Fin T) : 1 ≤ 1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2 := by
      have h : 0 ≤ (1 / σ ^ 2) * ‖z i - z j‖ ^ 2 := by positivity
      linarith
    have hsum_int : IntegrableOn
        (fun t : ℝ ↦ ∑ i : Fin T, ∑ j : Fin T,
          x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t))))) (Set.Ioi 0) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((integrableOn_rpow_neg_half_mul_exp (hr_ge i j)).const_mul (x j)).const_mul (x i)
    refine hsum_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    simp only [f, dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
      gaussianKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp :
        Real.exp (-t) * Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2) =
          Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t)) := by
      rw [← Real.exp_add]
      congr 1
      rw [div_pow, hsq]
      field_simp [hσ.ne', ht_pos.ne']
      ring
    calc x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((1 + (1 / σ ^ 2) * ‖z i - z j‖ ^ 2) * t))))
        = x i * (x j * (t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-t) * Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2)))) := by
          rw [← hexp]
      _ = t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            (x i * (Real.exp (-(1 / (σ / Real.sqrt t) ^ 2) * ‖z i - z j‖ ^ 2) * x j)) := by
          ring
  have hf_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hσt : 0 < σ / Real.sqrt t := div_pos hσ (Real.sqrt_pos.mpr ht_pos)
    have hq : 0 < star x ⬝ᵥ gramMatrix (gaussianKernel (σ / Real.sqrt t)) z *ᵥ x :=
      ((isStrictPdKernel_gaussianKernel (E := E) hσt).2 T z hz).dotProduct_mulVec_pos hx
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.exp_pos _)) hq
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hf_pos t ht).le) hf_int]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support f ∩ Set.Ioi 0 := fun t ht ↦
    ⟨(hf_pos t ht).ne', ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

end RadialKernels

end RKHS
