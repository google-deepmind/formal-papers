/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module


public import TauCeti.LinearAlgebra.SesquilinearForm.Separating
public import PaperLib.Algebra.Algebra.SelfDualCorner

/-!
# Symmetrizing Traces, Gram Determinants, and Dual Bases

Let `R` be a commutative ring and `A` an associative unital `R`-algebra with a finite `R`-basis
`b = {a_i}_{i ∈ ι}`. For an `R`-linear functional `τ : A →ₗ[R] R`, its **multiplication Gram
matrix** on `b` is `G_{τ, b} = (τ (b i * b j))_{i, j ∈ ι}`. Building on
`LinearMap.mulBilinForm` and `LinearMap.IsFrobeniusFunctional`, this module develops ring-general
dual-basis calculus, proved unconditionally under standard Lean axioms:

1. **Gram determinant unitness and perfect pairings**: over any commutative ring `R`, invertibility
   of `(τ.mulGramMatrix b).det` in `R` is independent of the choice of finite basis `b`, is
   equivalent to `τ.mulBilinForm.IsPerfPair` (that is, `a ↦ τ (a * -)` and `b ↦ τ (- * b)` are
   `R`-linear isomorphisms `A ≃ₗ[R] Module.Dual R A`), implies `τ.IsFrobeniusFunctional`, and
   agrees with `τ.IsFrobeniusFunctional` when `R` is a field.
2. **Dual bases and symmetric trace identities**: whenever `(τ.mulGramMatrix b).det` is a unit,
   there is a unique dual basis `D = {D_i}_{i ∈ ι}` of `A` satisfying `τ (D j * b i) = δ_{i, j}`.
   When `τ` is symmetric (`τ (x * y) = τ (y * x)`), also `τ (b i * D j) = δ_{i, j}`, structure
   constants `b i * b j = ∑ k, r_{i, j, k} • b k` give
   `b i * D j = ∑ k, r_{k, i, j} • D k` and `D i * b j = ∑ k, r_{j, k, i} • D k`, and any second
   functional `τ'` with unit Gram determinant and dual basis `D'` satisfies
   `D' i = ∑ j, τ (b j * D' i) • D j`.
3. **Central-unit anti-automorphism twist**: for an `R`-linear involutive anti-automorphism `i` of
   `A` and a symmetric perfect trace `τ`, the twisted functional `τ ∘ i` is again a symmetric
   perfect trace, and there is a unique central unit `z ∈ Subalgebra.center R A` satisfying
   `z * (i z).unop = 1` and `τ (i a).unop = τ (z * a)` for all `a : A`.
4. **Concrete witnesses and sharpness**: on `Matrix (Fin 2) (Fin 2) ℤ`, the standard matrix trace
   has unit Gram determinant with transposed matrix-unit dual basis, whereas on `ℤ` the trace
   `a ↦ 2 * a` is a symmetric Frobenius functional whose Gram determinant `2` is not a unit in `ℤ`.

## Main definitions

* `LinearMap.mulGramMatrix`: multiplication Gram matrix `(τ (b i * b j))_{i, j}` of `τ` on `b`.
* `LinearMap.dualBasis`: the unique dual `R`-basis `{D_i}` satisfying `τ (D j * b i) = δ_{i, j}`
  when `IsUnit (τ.mulGramMatrix b).det`.
* `LinearMap.IsSymmetricPerfTrace`: predicate asserting that `τ` is tracial and
  `τ.mulBilinForm` is a perfect pairing `A ≃ₗ[R] Module.Dual R A`.

## Main results

* `LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair`,
  `LinearMap.isUnit_det_mulGramMatrix_iff_of_basis`,
  `LinearMap.isFrobeniusFunctional_of_isUnit_det_mulGramMatrix`,
  `LinearMap.isUnit_det_mulGramMatrix_iff_isFrobeniusFunctional`: ring-general Gram-determinant
  criterion, basis independence, and Frobenius equivalence over fields.
* `LinearMap.dualBasis_mul_basis`, `LinearMap.basis_mul_dualBasis`,
  `LinearMap.dualBasis_repr_apply`, `LinearMap.eq_sum_dualBasis_mul`,
  `LinearMap.basis_repr_eq_apply_dualBasis_mul`, `LinearMap.eq_dualBasis_of_forall_apply_mul`,
  `LinearMap.basis_mul_dualBasis_eq`, `LinearMap.dualBasis_mul_basis_eq`,
  `LinearMap.dualBasis_eq_sum_dualBasis`: biorthogonality, coordinate expansions, uniqueness,
  structure-constant multiplication rules, and change-of-trace expansion.
* `LinearMap.IsSymmetricPerfTrace.comp_antiInvolution`,
  `LinearMap.existsUnique_centralUnit_apply_antiInvolution`: anti-involution twist and unique
  central unit `z` with `τ (i a).unop = τ (z * a)` and `z * (i z).unop = 1`.
* `Matrix.isUnit_det_mulGramMatrix_traceLinearMap_finTwo_int`,
  `Matrix.dualBasis_traceLinearMap_finTwo_int`,
  `LinearMap.twoMulId_isSymmetricFrobeniusFunctional_and_not_isUnit_det`: `M₂(ℤ)` unit-determinant
  dual-basis witness and `ℤ`-sharpness counterexample.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch.
  II–III, ISBN 3-540-64243-9, Zbl 0904.00001.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  Section 16, doi:10.1007/978-1-4612-0525-8.
* Yanbo Li, *Radicals of symmetric cellular algebras*, arXiv:0911.3524 (2009) (source licensed
  under CC BY 3.0).

## Tags

Frobenius functional, symmetric algebra, Gram matrix, dual basis, anti-automorphism
-/

public section

open Module
open scoped Matrix

namespace LinearMap

section GramMatrix

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The multiplication Gram matrix `(τ (b i * b j))_{i, j}` of an `R`-linear functional
`τ : A →ₗ[R] R` with respect to an `ι`-indexed `R`-basis `b` of `A`. -/
@[expose] noncomputable def mulGramMatrix (τ : A →ₗ[R] R) (b : Basis ι R A) : Matrix ι ι R :=
  Matrix.of fun i j ↦ τ (b i * b j)

/-- Definitional expansion of `LinearMap.mulGramMatrix`. -/
theorem mulGramMatrix_def (τ : A →ₗ[R] R) (b : Basis ι R A) :
    τ.mulGramMatrix b = Matrix.of fun i j ↦ τ (b i * b j) := rfl

/-- Entrywise evaluation of `LinearMap.mulGramMatrix`. -/
@[simp, grind =]
theorem mulGramMatrix_apply (τ : A →ₗ[R] R) (b : Basis ι R A) (i j : ι) :
    τ.mulGramMatrix b i j = τ (b i * b j) := rfl

/-- The multiplication Gram matrix `τ.mulGramMatrix b` equals the bilinear-form matrix of
`τ.mulBilinForm` with respect to the basis `b`. -/
@[simp]
theorem mulBilinForm_toMatrix (τ : A →ₗ[R] R) [Fintype ι] [DecidableEq ι] (b : Basis ι R A) :
    LinearMap.BilinForm.toMatrix b τ.mulBilinForm = τ.mulGramMatrix b := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, mulBilinForm_apply, mulGramMatrix_apply]

/-- When `τ` is symmetric (`∀ a b, τ (a * b) = τ (b * a)`), its multiplication Gram matrix on any
basis is symmetric. -/
theorem isSymm_mulGramMatrix {τ : A →ₗ[R] R} (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (b : Basis ι R A) : (τ.mulGramMatrix b).IsSymm := by
  ext i j
  exact hτ (b j) (b i)

private theorem toMatrix_equiv_comp_mulBilinForm_flip [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    LinearMap.toMatrix b b
        ((b.dualBasis.repr.trans b.repr.symm).toLinearMap ∘ₗ τ.mulBilinForm.flip) =
      τ.mulGramMatrix b := by
  ext i j
  simp [LinearMap.toMatrix_apply, Basis.dualBasis_repr]

private theorem toMatrix_equiv_comp_mulBilinForm [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    LinearMap.toMatrix b b
        ((b.dualBasis.repr.trans b.repr.symm).toLinearMap ∘ₗ τ.mulBilinForm) =
      (τ.mulGramMatrix b)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix_apply, Basis.dualBasis_repr]

private theorem bijective_iff_isUnit_toMatrix_equiv_comp [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (f : A →ₗ[R] Module.Dual R A) :
    Function.Bijective f ↔
      IsUnit (LinearMap.toMatrix b b ((b.dualBasis.repr.trans b.repr.symm).toLinearMap ∘ₗ f)) := by
  let e := b.dualBasis.repr.trans b.repr.symm
  rw [LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
  exact ⟨fun hf ↦ e.bijective.comp hf, fun hef ↦
    ⟨fun x y h ↦ hef.injective (congrArg e h), fun y ↦ by
      obtain ⟨x, hx⟩ := hef.surjective (e y)
      exact ⟨x, e.injective hx⟩⟩⟩

private theorem isUnit_mulGramMatrix_iff_bijective_left [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    IsUnit (τ.mulGramMatrix b) ↔ Function.Bijective τ.mulBilinForm := by
  rw [← Matrix.isUnit_transpose (A := τ.mulGramMatrix b),
    ← toMatrix_equiv_comp_mulBilinForm τ b,
    ← bijective_iff_isUnit_toMatrix_equiv_comp b τ.mulBilinForm]

private theorem isUnit_mulGramMatrix_iff_bijective_right [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    IsUnit (τ.mulGramMatrix b) ↔ Function.Bijective τ.mulBilinForm.flip := by
  rw [← toMatrix_equiv_comp_mulBilinForm_flip τ b,
    ← bijective_iff_isUnit_toMatrix_equiv_comp b τ.mulBilinForm.flip]

/-- Over any commutative ring `R`, the Gram determinant of `τ` on a finite basis `b` is a unit if
and only if `τ.mulBilinForm` is a perfect pairing (`A ≃ₗ[R] Module.Dual R A` on both sides). -/
theorem isUnit_det_mulGramMatrix_iff_isPerfPair [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    IsUnit (τ.mulGramMatrix b).det ↔ τ.mulBilinForm.IsPerfPair := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h ↦ ⟨(isUnit_mulGramMatrix_iff_bijective_left τ b).mp h,
    (isUnit_mulGramMatrix_iff_bijective_right τ b).mp h⟩,
    fun h ↦ (isUnit_mulGramMatrix_iff_bijective_left τ b).mpr h.bijective_left⟩

/-- Equivalence between Gram-determinant invertibility and bijectivity of `a ↦ (b ↦ τ (a * b))`. -/
theorem isUnit_det_mulGramMatrix_iff_bijective [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    IsUnit (τ.mulGramMatrix b).det ↔ Function.Bijective ((LinearMap.mul R A).compr₂ τ) := by
  refine (isUnit_det_mulGramMatrix_iff_isPerfPair τ b).trans ⟨fun h ↦ h.bijective_left, fun h ↦ ?_⟩
  have hL : IsUnit (τ.mulGramMatrix b) := (isUnit_mulGramMatrix_iff_bijective_left τ b).mpr h
  exact ⟨h, (isUnit_mulGramMatrix_iff_bijective_right τ b).mp hL⟩

/-- **Basis independence of Gram-determinant invertibility.** Over any commutative ring `R`,
`IsUnit (τ.mulGramMatrix b).det` is independent of the choice of finite `R`-basis `b` of `A`. -/
theorem isUnit_det_mulGramMatrix_iff_of_basis {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (τ : A →ₗ[R] R) (b : Basis ι R A) (b' : Basis κ R A) :
    IsUnit (τ.mulGramMatrix b).det ↔ IsUnit (τ.mulGramMatrix b').det := by
  rw [isUnit_det_mulGramMatrix_iff_isPerfPair τ b,
    isUnit_det_mulGramMatrix_iff_isPerfPair τ b']

/-- If `IsUnit (τ.mulGramMatrix b).det` for some finite basis `b`, then `τ` is a Frobenius
functional on `A`. -/
theorem isFrobeniusFunctional_of_isUnit_det_mulGramMatrix [Fintype ι] [DecidableEq ι]
    {τ : A →ₗ[R] R} {b : Basis ι R A} (hτ : IsUnit (τ.mulGramMatrix b).det) :
    τ.IsFrobeniusFunctional :=
  (nondegenerate_mulBilinForm_iff_isFrobeniusFunctional τ).mp
    ((isUnit_det_mulGramMatrix_iff_isPerfPair τ b).mp hτ).nondegenerate

/-- Over a field `K`, a linear functional `τ : A →ₗ[K] K` on a finite-dimensional algebra with
basis `b` is a Frobenius functional if and only if `(τ.mulGramMatrix b).det ≠ 0`. -/
theorem isUnit_det_mulGramMatrix_iff_isFrobeniusFunctional {K : Type*} [Field K] [Algebra K A]
    [Fintype ι] [DecidableEq ι] (τ : A →ₗ[K] K) (b : Basis ι K A) :
    (τ.mulGramMatrix b).det ≠ 0 ↔ τ.IsFrobeniusFunctional := by
  rw [← isUnit_iff_ne_zero, isUnit_det_mulGramMatrix_iff_isPerfPair]
  have := b.finiteDimensional_of_finite
  exact ⟨fun hp ↦ (nondegenerate_mulBilinForm_iff_isFrobeniusFunctional τ).mp hp.nondegenerate,
    fun h ↦ h.isPerfPair⟩

end GramMatrix

section DualBasis

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

/-- Given a finite `R`-basis `b` of `A` and a linear functional `τ : A →ₗ[R] R` with invertible
Gram determinant `hτ : IsUnit (τ.mulGramMatrix b).det`, `LinearMap.dualBasis τ b hτ` is the
unique dual `R`-basis `{D_i}` of `A` characterized by `τ (D_j * b_i) = δ_{i, j}`. -/
@[expose] noncomputable def dualBasis (τ : A →ₗ[R] R) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) : Basis ι R A :=
  let toDual : A ≃ₗ[R] Module.Dual R A :=
    LinearEquiv.ofBijective τ.mulBilinForm
      ((isUnit_det_mulGramMatrix_iff_bijective τ b).mp hτ)
  b.dualBasis.map toDual.symm

/-- Fundamental biorthogonality relation `τ (D_j * b_i) = δ_{i, j}` for `LinearMap.dualBasis`. -/
@[simp, grind =]
theorem dualBasis_mul_basis (τ : A →ₗ[R] R) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (j i : ι) :
    τ (τ.dualBasis b hτ j * b i) = if i = j then 1 else 0 := by
  let toDual : A ≃ₗ[R] Module.Dual R A :=
    LinearEquiv.ofBijective τ.mulBilinForm
      ((isUnit_det_mulGramMatrix_iff_bijective τ b).mp hτ)
  have happly := LinearMap.congr_fun
    (toDual.apply_symm_apply (b.dualBasis j)) (b i)
  change τ (τ.dualBasis b hτ j * b i) = b.dualBasis j (b i) at happly
  rw [happly, Basis.dualBasis_apply_self]

/-- Symmetric biorthogonality relation `τ (b_i * D_j) = δ_{i, j}` when `τ` is symmetric. -/
@[simp, grind =]
theorem basis_mul_dualBasis {τ : A →ₗ[R] R} (hsym : ∀ x y : A, τ (x * y) = τ (y * x))
    (b : Basis ι R A) (hτ : IsUnit (τ.mulGramMatrix b).det) (i j : ι) :
    τ (b i * τ.dualBasis b hτ j) = if i = j then 1 else 0 := by
  rw [hsym, dualBasis_mul_basis]

/-- Coordinates of any `x : A` in `τ.dualBasis b hτ` are given by `τ (x * b i)`. -/
@[simp, grind =]
theorem dualBasis_repr_apply (τ : A →ₗ[R] R) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (x : A) (i : ι) :
    (τ.dualBasis b hτ).repr x i = τ (x * b i) := by
  let toDual : A ≃ₗ[R] Module.Dual R A :=
    LinearEquiv.ofBijective τ.mulBilinForm
      ((isUnit_det_mulGramMatrix_iff_bijective τ b).mp hτ)
  change (b.dualBasis.map toDual.symm).repr x i = _
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr]
  rfl

/-- Expansion of any `x : A` in the dual basis: `x = ∑ i, τ (x * b i) • D i`. -/
theorem eq_sum_dualBasis_mul (τ : A →ₗ[R] R) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (x : A) :
    x = ∑ i, τ (x * b i) • τ.dualBasis b hτ i := by
  conv_lhs => rw [← (τ.dualBasis b hτ).sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_repr_apply]

/-- The coordinates of `x : A` in `b` are given by `τ (D_i * x)`. -/
theorem basis_repr_eq_apply_dualBasis_mul (τ : A →ₗ[R] R) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (x : A) (i : ι) :
    b.repr x i = τ (τ.dualBasis b hτ i * x) := by
  conv_rhs => rw [← b.sum_repr x, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [dualBasis_mul_basis]
  · intro j _ hj
    simp [dualBasis_mul_basis, hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Uniqueness of the dual basis: any family `d : ι → A` satisfying `τ (d j * b i) = δ_{i, j}`
equals `τ.dualBasis b hτ`. -/
theorem eq_dualBasis_of_forall_apply_mul {τ : A →ₗ[R] R} (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) {d : ι → A}
    (hd : ∀ i j : ι, τ (d j * b i) = if i = j then 1 else 0) (j : ι) :
    d j = τ.dualBasis b hτ j := by
  refine (τ.dualBasis b hτ).ext_elem fun i ↦ ?_
  rw [dualBasis_repr_apply, hd i j, Basis.repr_self, Finsupp.single_apply]

/-- Left multiplication structure constants on the dual basis: if `b k * b i = ∑ j, r_{k,i,j} b j`
and `τ` is symmetric, then `b i * D j = ∑ k, r_{k, i, j} • D k`. -/
theorem basis_mul_dualBasis_eq {τ : A →ₗ[R] R} (hsym : ∀ x y : A, τ (x * y) = τ (y * x))
    (b : Basis ι R A) (hτ : IsUnit (τ.mulGramMatrix b).det) (i j : ι) :
    b i * τ.dualBasis b hτ j = ∑ k, b.repr (b k * b i) j • τ.dualBasis b hτ k := by
  refine (τ.dualBasis b hτ).ext_elem fun k ↦ ?_
  rw [congrFun ((τ.dualBasis b hτ).repr_sum_self fun m ↦ b.repr (b m * b i) j) k,
    dualBasis_repr_apply, hsym (b i * τ.dualBasis b hτ j) (b k), ← mul_assoc, hsym (b k * b i),
    basis_repr_eq_apply_dualBasis_mul τ b hτ]

/-- Right multiplication structure constants on the dual basis: if `b j * b k = ∑ i, r_{j,k,i} b i`,
then `D i * b j = ∑ k, r_{j, k, i} • D k`. -/
theorem dualBasis_mul_basis_eq (τ : A →ₗ[R] R)
    (b : Basis ι R A) (hτ : IsUnit (τ.mulGramMatrix b).det) (i j : ι) :
    τ.dualBasis b hτ i * b j = ∑ k, b.repr (b j * b k) i • τ.dualBasis b hτ k := by
  refine (τ.dualBasis b hτ).ext_elem fun k ↦ ?_
  rw [congrFun ((τ.dualBasis b hτ).repr_sum_self fun m ↦ b.repr (b j * b m) i) k,
    dualBasis_repr_apply, mul_assoc, basis_repr_eq_apply_dualBasis_mul τ b hτ]

/-- Expansion of a dual basis `D'` (for `τ'`) in terms of `D` (for `τ`):
`D'_i = ∑ j, τ (D'_i * b j) • D j`. -/
theorem dualBasis_eq_sum_dualBasis_mul {τ τ' : A →ₗ[R] R} (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (hτ' : IsUnit (τ'.mulGramMatrix b).det) (i : ι) :
    τ'.dualBasis b hτ' i = ∑ j, τ (τ'.dualBasis b hτ' i * b j) • τ.dualBasis b hτ j :=
  eq_sum_dualBasis_mul τ b hτ (τ'.dualBasis b hτ' i)

/-- Change-of-trace formula for dual bases: given a symmetric functional `τ` with invertible Gram
determinant on `b` and a second trace `τ'` with invertible Gram determinant, the dual basis `D'`
of `τ'` expands in `D` of `τ` via `D'_i = ∑ j, τ (b j * D'_i) • D j`. -/
theorem dualBasis_eq_sum_dualBasis {τ τ' : A →ₗ[R] R}
    (hsym : ∀ x y : A, τ (x * y) = τ (y * x)) (b : Basis ι R A)
    (hτ : IsUnit (τ.mulGramMatrix b).det) (hτ' : IsUnit (τ'.mulGramMatrix b).det) (i : ι) :
    τ'.dualBasis b hτ' i = ∑ j, τ (b j * τ'.dualBasis b hτ' i) • τ.dualBasis b hτ j := by
  simpa only [hsym] using dualBasis_eq_sum_dualBasis_mul b hτ hτ' i

end DualBasis

section SymmetricPerfTrace

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **symmetric perfect trace** on an `R`-algebra `A` is an `R`-linear functional
`τ : A →ₗ[R] R` such that `τ (a * b) = τ (b * a)` and the multiplication bilinear form
`(a, b) ↦ τ (a * b)` is a perfect pairing `A ≃ₗ[R] Module.Dual R A` on both sides. Over any
finite free `R`-basis, this is equivalent to invertibility of the Gram determinant. -/
structure IsSymmetricPerfTrace (τ : A →ₗ[R] R) : Prop where
  /-- The multiplication bilinear form `τ.mulBilinForm` is a perfect pairing. -/
  isPerfPair : τ.mulBilinForm.IsPerfPair
  /-- The trace is symmetric in products: `τ (a * b) = τ (b * a)`. -/
  apply_mul_comm : ∀ a b : A, τ (a * b) = τ (b * a)

/-- Unfolding lemma for `LinearMap.IsSymmetricPerfTrace`. -/
theorem isSymmetricPerfTrace_iff (τ : A →ₗ[R] R) :
    τ.IsSymmetricPerfTrace ↔ τ.mulBilinForm.IsPerfPair ∧ ∀ a b : A, τ (a * b) = τ (b * a) :=
  ⟨fun h ↦ ⟨h.isPerfPair, h.apply_mul_comm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every symmetric perfect trace is a symmetric Frobenius functional. -/
theorem IsSymmetricPerfTrace.isSymmetricFrobeniusFunctional {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : τ.IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional :=
    (nondegenerate_mulBilinForm_iff_isFrobeniusFunctional τ).mp hτ.isPerfPair.nondegenerate
  apply_mul_comm := hτ.apply_mul_comm

/-- Characterization of `IsSymmetricPerfTrace` on a finite free `R`-basis `b`: symmetric
product trace plus unit Gram determinant. -/
theorem isSymmetricPerfTrace_iff_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[R] R) (b : Basis ι R A) :
    τ.IsSymmetricPerfTrace ↔
      IsUnit (τ.mulGramMatrix b).det ∧ ∀ a b : A, τ (a * b) = τ (b * a) := by
  rw [isSymmetricPerfTrace_iff, isUnit_det_mulGramMatrix_iff_isPerfPair]

/-- Over a field `K` and finite-dimensional `K`-algebra `A`, `IsSymmetricPerfTrace` agrees with
`IsSymmetricFrobeniusFunctional`. -/
theorem isSymmetricPerfTrace_iff_isSymmetricFrobeniusFunctional {K : Type*} [Field K]
    [Algebra K A] [FiniteDimensional K A] (τ : A →ₗ[K] K) :
    τ.IsSymmetricPerfTrace ↔ τ.IsSymmetricFrobeniusFunctional :=
  ⟨IsSymmetricPerfTrace.isSymmetricFrobeniusFunctional,
    fun h ↦ ⟨h.isFrobeniusFunctional.isPerfPair, h.apply_mul_comm⟩⟩

/-- Composing a symmetric perfect trace `τ` with an involutive `R`-linear anti-automorphism
`i : A ≃ₐ[R] Aᵐᵒᵖ` yields a symmetric perfect trace `a ↦ τ (i a).unop`. -/
theorem IsSymmetricPerfTrace.comp_antiInvolution {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (i : A ≃ₐ[R] Aᵐᵒᵖ)
    (hi : ∀ a : A, (i (i a).unop).unop = a) :
    (τ ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
      i.toLinearMap).IsSymmetricPerfTrace := by
  let invLin : A ≃ₗ[R] A :=
    { toFun := fun a ↦ (i a).unop
      invFun := fun a ↦ (i a).unop
      left_inv := hi
      right_inv := hi
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  let τ' : A →ₗ[R] R := τ ∘ₗ invLin.toLinearMap
  have hsym' : ∀ a b : A, τ' (a * b) = τ' (b * a) := fun a b ↦ by
    change τ (i (a * b)).unop = τ (i (b * a)).unop
    rw [map_mul, MulOpposite.unop_mul, hτ.apply_mul_comm, ← MulOpposite.unop_mul, ← map_mul]
  have hperfL : Function.Bijective τ'.mulBilinForm := by
    have hcomp : τ'.mulBilinForm =
        invLin.symm.dualMap.toLinearMap ∘ₗ τ.mulBilinForm ∘ₗ invLin.toLinearMap := by
      ext a b
      change τ (i (a * b)).unop = τ (invLin a * invLin.symm b)
      simp [invLin, hτ.apply_mul_comm]
    change Function.Bijective τ'.mulBilinForm
    rw [hcomp]
    exact invLin.symm.dualMap.bijective.comp
      (hτ.isPerfPair.bijective_left.comp invLin.bijective)
  have hperfR : Function.Bijective τ'.mulBilinForm.flip := by
    have hflip : τ'.mulBilinForm.flip = τ'.mulBilinForm := by
      ext a b
      exact hsym' b a
    rw [hflip]
    exact hperfL
  exact ⟨⟨hperfL, hperfR⟩, hsym'⟩

private theorem centralUnit_mem_center {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    (i : A ≃ₐ[R] Aᵐᵒᵖ) {z : A} (hz : ∀ a : A, τ (i a).unop = τ (z * a)) :
    z ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  refine hτ.isPerfPair.bijective_left.injective (LinearMap.ext fun b ↦ ?_)
  change τ ((a * z) * b) = τ ((z * a) * b)
  calc
    τ ((a * z) * b) = τ (a * (z * b)) := by rw [mul_assoc]
    _ = τ ((z * b) * a) := hτ.apply_mul_comm _ _
    _ = τ (z * (b * a)) := by rw [mul_assoc]
    _ = τ (i (b * a)).unop := (hz (b * a)).symm
    _ = τ ((i a).unop * (i b).unop) := by simp
    _ = τ ((i b).unop * (i a).unop) := hτ.apply_mul_comm _ _
    _ = τ (i (a * b)).unop := by simp
    _ = τ (z * (a * b)) := hz (a * b)
    _ = τ ((z * a) * b) := by rw [mul_assoc]

private theorem centralUnit_mul_antiInvolution {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    (i : A ≃ₐ[R] Aᵐᵒᵖ) (hi : ∀ a : A, (i (i a).unop).unop = a) {z : A}
    (hz : ∀ a : A, τ (i a).unop = τ (z * a)) :
    z * (i z).unop = 1 := by
  refine hτ.isPerfPair.bijective_left.injective (LinearMap.ext fun b ↦ ?_)
  change τ ((z * (i z).unop) * b) = τ (1 * b)
  calc
    τ ((z * (i z).unop) * b) = τ (z * ((i z).unop * b)) := by rw [mul_assoc]
    _ = τ (i ((i z).unop * b)).unop := (hz _).symm
    _ = τ ((i b).unop * (i (i z).unop).unop) := by simp
    _ = τ ((i b).unop * z) := by rw [hi z]
    _ = τ (z * (i b).unop) := hτ.apply_mul_comm _ _
    _ = τ (i (i b).unop).unop := (hz (i b).unop).symm
    _ = τ b := by rw [hi b]
    _ = τ (1 * b) := by rw [one_mul]

/-- **Central-unit anti-automorphism twist over an arbitrary commutative ring.** For a symmetric
perfect trace `τ` and an involutive `R`-linear anti-automorphism `i : A ≃ₐ[R] Aᵐᵒᵖ`, there exists a
unique element `z : A` such that `∀ a : A, τ (i a).unop = τ (z * a)`. Moreover, `z` lies in the
center `Subalgebra.center R A`, is a unit, and satisfies `z * (i z).unop = 1`. -/
theorem existsUnique_centralUnit_apply_antiInvolution {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (i : A ≃ₐ[R] Aᵐᵒᵖ)
    (hi : ∀ a : A, (i (i a).unop).unop = a) :
    ∃! z : A, (∀ a : A, τ (i a).unop = τ (z * a)) ∧
      z ∈ Subalgebra.center R A ∧ IsUnit z ∧ z * (i z).unop = 1 := by
  -- Step 1: realize the twisted functional `τ ∘ i` via `toDual.symm`
  let toDual : A ≃ₗ[R] Module.Dual R A :=
    LinearEquiv.ofBijective τ.mulBilinForm hτ.isPerfPair.bijective_left
  let τ' : A →ₗ[R] R := τ ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ i.toLinearMap
  let z : A := toDual.symm τ'
  have hz_apply : ∀ a : A, τ (i a).unop = τ (z * a) := fun a ↦
    (LinearMap.congr_fun (toDual.apply_symm_apply τ') a).symm
  -- Step 2: deduce centrality, involutive inverse `z * i(z) = 1`, and unitness
  have hz_center : z ∈ Subalgebra.center R A := centralUnit_mem_center hτ i hz_apply
  have hz_inv : z * (i z).unop = 1 := centralUnit_mul_antiInvolution hτ i hi hz_apply
  have hz_unit : IsUnit z :=
    ⟨⟨z, (i z).unop, hz_inv, (Subalgebra.mem_center_iff.mp hz_center (i z).unop).trans hz_inv⟩,
      rfl⟩
  -- Step 3: conclude uniqueness by injectivity of `x ↦ τ (x * -)`
  refine ⟨z, ⟨hz_apply, hz_center, hz_unit, hz_inv⟩, fun w hw ↦ ?_⟩
  refine hτ.isPerfPair.bijective_left.injective (LinearMap.ext fun a ↦ ?_)
  change τ (w * a) = τ (z * a)
  rw [← hw.1 a, hz_apply a]

end SymmetricPerfTrace

end LinearMap

section Witnesses

private theorem traceLinearMap_finTwo_surjective (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ,
      (Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulBilinForm Y = f := by
  refine ⟨Matrix.of fun i j ↦ f (Matrix.single j i 1), LinearMap.ext fun X ↦ ?_⟩
  rw [LinearMap.mulBilinForm_apply, Matrix.traceLinearMap_apply, Matrix.trace_mul_comm]
  calc
    (X * Matrix.of fun i j ↦ f (Matrix.single j i 1)).trace
        = ∑ i : Fin 2, ∑ j : Fin 2, X i j * f (Matrix.single i j 1) := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = f (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (X i j)) := by
          simp only [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    _ = f X := by rw [← Matrix.matrix_eq_sum_single X]

/-- On `Matrix (Fin 2) (Fin 2) ℤ`, the standard matrix trace is a symmetric perfect trace whose
Gram matrix on the standard matrix-unit basis has determinant `1` (a unit in `ℤ`). -/
theorem Matrix.isUnit_det_mulGramMatrix_traceLinearMap_finTwo_int :
    let b := Matrix.stdBasis ℤ (Fin 2) (Fin 2)
    IsUnit (((Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulGramMatrix b).det) := by
  intro b
  have hL : Function.Bijective (Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulBilinForm :=
    ⟨fun A B h ↦ Matrix.ext_iff_trace_mul_right.mpr fun X ↦ by
        simpa using LinearMap.congr_fun h X,
      traceLinearMap_finTwo_surjective⟩
  have hR : Function.Bijective (Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulBilinForm.flip := by
    have hflip : (Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulBilinForm.flip =
        (Matrix.traceLinearMap (Fin 2) ℤ ℤ).mulBilinForm := by
      ext A B
      exact Matrix.trace_mul_comm B A
    rw [hflip]
    exact hL
  exact (LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair _ b).mpr ⟨hL, hR⟩

/-- For `Matrix.traceLinearMap (Fin 2) ℤ ℤ`, the dual basis of `Matrix.stdBasis ℤ (Fin 2) (Fin 2)`
sends `(i, j)` to the transposed matrix unit `Matrix.single j i 1`. -/
theorem Matrix.dualBasis_traceLinearMap_finTwo_int (i j : Fin 2) :
    (Matrix.traceLinearMap (Fin 2) ℤ ℤ).dualBasis
      (Matrix.stdBasis ℤ (Fin 2) (Fin 2))
      Matrix.isUnit_det_mulGramMatrix_traceLinearMap_finTwo_int (i, j) = Matrix.single j i 1 := by
  symm
  refine LinearMap.eq_dualBasis_of_forall_apply_mul (Matrix.stdBasis ℤ (Fin 2) (Fin 2))
    Matrix.isUnit_det_mulGramMatrix_traceLinearMap_finTwo_int
    (d := fun p ↦ Matrix.single p.2 p.1 (1 : ℤ)) (fun p q ↦ ?_) (i, j)
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp only [Matrix.traceLinearMap_apply, Matrix.stdBasis_eq_single]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Sharpness over non-fields: on `ℤ`, `τ = (2 : ℤ) • LinearMap.id` is a symmetric Frobenius
functional, yet its multiplication Gram matrix determinant is `2` (not a unit in `ℤ`), so it is
not a symmetric perfect trace. -/
theorem LinearMap.twoMulId_isSymmetricFrobeniusFunctional_and_not_isUnit_det :
    let τ : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    let b : Basis Unit ℤ ℤ := Basis.singleton Unit ℤ
    τ.IsSymmetricFrobeniusFunctional ∧ ¬ IsUnit (τ.mulGramMatrix b).det := by
  intro τ b
  refine ⟨⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b' hb ↦ ?_⟩,
      fun x y ↦ by simp [τ, mul_comm]⟩, ?_⟩
  · have h1 := ha 1
    simp only [τ, LinearMap.coe_smul, Pi.smul_apply, LinearMap.id_coe, id_eq, mul_one,
      smul_eq_mul] at h1
    omega
  · have h1 := hb 1
    simp only [τ, LinearMap.coe_smul, Pi.smul_apply, LinearMap.id_coe, id_eq, one_mul,
      smul_eq_mul] at h1
    omega
  · have hdet : (τ.mulGramMatrix b).det = 2 := by
      simp [τ, b, Matrix.det_unique]
    rw [hdet]
    decide

-- Non-vacuity and sharpness sanity check on `Matrix (Fin 2) (Fin 2) ℤ` with transpose involution.
example :
    ∃! z : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        Matrix.traceLinearMap (Fin 2) ℤ ℤ Aᵀ =
          Matrix.traceLinearMap (Fin 2) ℤ ℤ (z * A)) ∧
        z ∈ Subalgebra.center ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
        IsUnit z ∧ z * zᵀ = 1 := by
  let b := Matrix.stdBasis ℤ (Fin 2) (Fin 2)
  have hperf : (Matrix.traceLinearMap (Fin 2) ℤ ℤ).IsSymmetricPerfTrace :=
    (LinearMap.isSymmetricPerfTrace_iff_isUnit_det _ b).mpr
      ⟨Matrix.isUnit_det_mulGramMatrix_traceLinearMap_finTwo_int,
        fun A B ↦ Matrix.trace_mul_comm A B⟩
  let i : Matrix (Fin 2) (Fin 2) ℤ ≃ₐ[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ :=
    { toFun := fun A ↦ MulOpposite.op Aᵀ
      invFun := fun A ↦ A.unopᵀ
      left_inv := fun A ↦ Matrix.transpose_transpose A
      right_inv := fun A ↦ by simp
      map_mul' := fun A B ↦ by simp [Matrix.transpose_mul]
      map_add' := fun A B ↦ by simp [Matrix.transpose_add]
      map_smul' := fun r A ↦ by simp }
  exact LinearMap.existsUnique_centralUnit_apply_antiInvolution hperf i
    fun A ↦ Matrix.transpose_transpose A

end Witnesses

end
