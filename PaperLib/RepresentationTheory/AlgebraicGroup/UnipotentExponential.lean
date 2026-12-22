module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.UpperUnitriangular
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Coordinate.HopfAlgebra
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Unipotent
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Exponential Coordinates for Connected Unipotent Algebraic Groups

In characteristic zero, every connected unipotent affine algebraic group over an algebraically
closed field `C` is isomorphic as an affine scheme to affine space `𝔸ᵈ` of dimension
`d = dim_C Lie(U)`. Equivalently, its coordinate Hopf algebra `U` is isomorphic as a `C`-algebra
to the polynomial ring `C[T₀, …, T_{d-1}]`, sending the counit to evaluation at `0`.

## Main definitions

* `PaperLib.AlgebraicGroup.unipotentCoordinateAlgEquiv`: for a connected unipotent affine group over
  an algebraically closed field of characteristic zero, an explicit `C`-algebra isomorphism
  `U ≃ₐ[C] MvPolynomial (Fin d) C` with `d = dim_C Lie(U)`.
* `PaperLib.AlgebraicGroup.unipotentFractionRingAlgEquiv`: the induced `C`-algebra isomorphism on
  fraction fields `FractionRing U ≃ₐ[C] FractionRing (MvPolynomial (Fin d) C)`.
* `PaperLib.AlgebraicGroup.unipotentLocalizationAwayOneAlgEquiv`: localization-at-`1` coordinate
  isomorphism `U_1 ≃ₐ[C] C[T₀, …, T_{d-1}]_1`.

## Main results

* `PaperLib.AlgebraicGroup.isDomain_of_charZero_of_connected`: a connected finite-type commutative
  Hopf algebra over a field of characteristic zero is an integral domain.
* `PaperLib.AlgebraicGroup.eval_zero_unipotentCoordinateAlgEquiv`: the coordinate isomorphism sends
  the counit to evaluation at `0`.
* `PaperLib.AlgebraicGroup.unipotentFractionRingAlgEquiv_algebraMap` and
  `PaperLib.AlgebraicGroup.unipotentLocalizationAwayOneAlgEquiv_algebraMap`: compatibility with the
  canonical embeddings.
* `PaperLib.AlgebraicGroup.exists_localizationAwayOne_chart_of_unipotent`: global chart data at `1`.
* `PaperLib.AlgebraicGroup.exists_nonabelian_connected_unipotent`: existence of a three-dimensional
  non-abelian connected unipotent group (`U₃`).

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.
* G. Hochschild, *Basic Theory of Algebraic Groups and Lie Algebras*, Graduate Texts in
  Mathematics 75, Springer, 1981, Chapter VIII.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Chapter 14.
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open scoped TensorProduct

universe u

section Domain

/-- A connected finite-type commutative Hopf algebra over a field of characteristic zero is an
integral domain. -/
theorem isDomain_of_charZero_of_connected {C : Type u} [Field C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H)) : IsDomain H := by
  have _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  let _ : ConnectedSpace (PrimeSpectrum H.obj) := hconn
  have _ : IrreducibleSpace (PrimeSpectrum H.obj) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace C H.obj
  have hnil_prime : (nilradical (H : Type u)).IsPrime :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp inferInstance
  rw [nilradical_eq_zero] at hnil_prime
  exact IsDomain.of_bot_isPrime H

end Domain

section ExponentialHelpers

open WithConv

private lemma matrix_eq_sum_single {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M = ∑ r : Fin n, ∑ s : Fin n, M r s • Matrix.single r s (1 : R) := by
  ext i j; simp [Matrix.single, ite_and]

/-- Extend a `C`-linear functional on `n × n` matrices over `C` to `n × n` matrices over any
`C`-algebra `A`, acting entrywise via the standard matrix basis. -/
private noncomputable def extendMatLin {C : Type u} {A : Type*} [CommRing C] [CommRing A]
    [Algebra C A] {n : ℕ} (f : Matrix (Fin n) (Fin n) C →ₗ[C] C) :
    Matrix (Fin n) (Fin n) A →ₗ[C] A where
  toFun M := ∑ r : Fin n, ∑ s : Fin n, f (Matrix.single r s 1) • M r s
  map_add' M N := by simp only [Matrix.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply, smul_comm c, RingHom.id_apply, Finset.smul_sum]

private lemma extendMatLin_map {C : Type u} {A B : Type*} [CommRing C] [CommRing A]
    [CommRing B] [Algebra C A] [Algebra C B] {n : ℕ}
    (f : Matrix (Fin n) (Fin n) C →ₗ[C] C) (g : A →ₐ[C] B) (M : Matrix (Fin n) (Fin n) A) :
    g (extendMatLin f M) = extendMatLin f (M.map g) := by
  simp only [extendMatLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Matrix.map_apply]

private lemma extendMatLin_map_algebraMap {C : Type u} {A : Type*} [CommRing C] [CommRing A]
    [Algebra C A] {n : ℕ} (f : Matrix (Fin n) (Fin n) C →ₗ[C] C)
    (N : Matrix (Fin n) (Fin n) C) :
    extendMatLin (A := A) f (N.map (algebraMap C A)) = algebraMap C A (f N) := by
  have hlhs : extendMatLin (A := A) f (N.map (algebraMap C A)) =
      algebraMap C A (∑ r : Fin n, ∑ s : Fin n, N r s * f (Matrix.single r s 1)) := by
    simp only [extendMatLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply,
      Algebra.smul_def, mul_comm, ← map_mul, ← map_sum]
  have hrhs : f N = ∑ r : Fin n, ∑ s : Fin n, N r s * f (Matrix.single r s 1) := by
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul]
  rw [hlhs, hrhs]

private lemma extendMatLin_smul {C : Type u} {A : Type*} [CommRing C] [CommRing A]
    [Algebra C A] {n : ℕ} (f : Matrix (Fin n) (Fin n) C →ₗ[C] C)
    (a : A) (M : Matrix (Fin n) (Fin n) A) :
    extendMatLin f (a • M) = a * extendMatLin f M := by
  simp only [extendMatLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]

private lemma extendMatLin_sum_smul {C : Type u} {A : Type*} [CommRing C] [CommRing A]
    [Algebra C A] {n d : ℕ} (f : Matrix (Fin n) (Fin n) C →ₗ[C] C)
    (t : Fin d → A) (B : Fin d → Matrix (Fin n) (Fin n) C) :
    extendMatLin f (∑ j : Fin d, t j • (B j).map (algebraMap C A)) =
      ∑ j : Fin d, t j * algebraMap C A (f (B j)) := by
  simp only [map_sum, extendMatLin_smul, extendMatLin_map_algebraMap]

/-- Equivalence of tangent Lie spaces induced by a bialgebra equivalence. -/
private noncomputable def derivEquivOfBialgEquiv {C : Type u} [Field C]
    {H K : Type u} [CommRing H] [CommRing K] [Bialgebra C H] [Bialgebra C K] (e : H ≃ₐc[C] K) :
    Derivation C K (Bialgebra.CounitAlgebra C K C) ≃ₗ[C]
      Derivation C H (Bialgebra.CounitAlgebra C H C) where
  toFun := (TauCeti.derivationCompLieHom (B := C) e.toBialgHom).toLinearMap
  invFun := (TauCeti.derivationCompLieHom (B := C) e.symm.toBialgHom).toLinearMap
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv d := by
    have hcomp := TauCeti.derivationCompLieHom_comp (B := C) e.toBialgHom e.symm.toBialgHom
    have hid : e.toBialgHom.comp e.symm.toBialgHom = BialgHom.id C K := by ext x; simp
    have h := congrArg (fun φ ↦ φ d) hcomp
    rw [hid, TauCeti.derivationCompLieHom_id] at h; exact h.symm
  right_inv d := by
    have hcomp := TauCeti.derivationCompLieHom_comp (B := C) e.symm.toBialgHom e.toBialgHom
    have hid : e.symm.toBialgHom.comp e.toBialgHom = BialgHom.id C H := by ext x; simp
    have h := congrArg (fun φ ↦ φ d) hcomp
    rw [hid, TauCeti.derivationCompLieHom_id] at h; exact h.symm

/-- Structure packaging the exponential coordinates construction for an embedded subgroup of
`Uₙ`. -/
private structure ExpCoordBundle
    {C : Type u} [Field C] {U : Type u} [CommRing U] [HopfAlgebra C U] where
  coordAlgEquiv : U ≃ₐ[C] MvPolynomial (Fin (Module.finrank C
    (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C
  eval_zero : ∀ x : U, MvPolynomial.eval 0 (coordAlgEquiv x) = Coalgebra.counit (R := C) x

section GivenEmbedding

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The surjective coordinate morphism `O(GLₙ) → U` obtained by factoring through `O(Uₙ)`. -/
private noncomputable def coordMapFromGL
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular) :
    GeneralLinear.coordinateHopfAlgebra C n →ₐc[C] U :=
  (Comodule.upperUnitriangularCoordinateBialgHom (H := U) b hb).comp
    (UpperUnitriangular.coordinateMap C n).hom

private lemma coordMapFromGL_genericMatrix_apply
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular) (i j : Fin n) :
    coordMapFromGL b hb (GeneralLinear.genericMatrix C n i j) =
      Comodule.coefficientMatrix (C := U) b i j := by
  rw [coordMapFromGL, BialgHom.comp_apply, GeneralLinear.genericMatrix_apply,
    UpperUnitriangular.coordinateMap_genericMatrix_apply,
    Comodule.upperUnitriangularCoordinateBialgHom_genericMatrix_apply]

private lemma isUpperUnitriangular_map_genericMatrix
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular) :
    ((GeneralLinear.genericMatrix C n).map
      (coordMapFromGL b hb).toAlgHom).IsUpperUnitriangular := by
  have hmat : (GeneralLinear.genericMatrix C n).map (coordMapFromGL b hb).toAlgHom =
      Comodule.coefficientMatrix (C := U) b := by
    ext i j; exact coordMapFromGL_genericMatrix_apply b hb i j
  rw [hmat]; exact hb

/-- Every matrix in the Lie algebra of a subgroup embedded in `Uₙ` is strictly upper
triangular. -/
private lemma strictlyUpperTriangular_of_mem_lieSubalgebra
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
      (B := C)).map (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom)
    {i j : Fin n} (hji : j ≤ i) : X i j = 0 := by
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  obtain ⟨d, hdI, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hX
  rw [LieEquiv.coe_toLieHom, GeneralLinear.tangentLieEquivMatrix_apply,
    GeneralLinear.tangentMatrix_apply, ← GeneralLinear.genericMatrix_apply]
  have hd : ∀ x ∈ I.toIdeal, d x = 0 := (HopfIdeal.mem_lieSubalgebra_iff I d).mp hdI
  rcases eq_or_lt_of_le hji with hij | hlt
  · have hmem : GeneralLinear.genericMatrix C n i i - 1 ∈ I.toIdeal := by
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective, map_sub,
        coordMapFromGL_genericMatrix_apply, hb.apply_diag i, map_one, sub_self]
    have hd0 := hd _ hmem
    rw [map_sub, d.map_one_eq_zero, sub_zero] at hd0
    rw [hij, hd0, map_zero]
  · have hmem : GeneralLinear.genericMatrix C n i j ∈ I.toIdeal := by
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective,
        coordMapFromGL_genericMatrix_apply, hb.isUpperTriangular hlt]
    rw [hd _ hmem, map_zero]

private lemma isNilpotent_of_mem_lieSubalgebra
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
      (B := C)).map (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom) :
    IsNilpotent X :=
  Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero
    (fun _ _ hlt ↦ strictlyUpperTriangular_of_mem_lieSubalgebra b hb hsurj hX hlt.le)
    (fun i ↦ strictlyUpperTriangular_of_mem_lieSubalgebra b hb hsurj hX (i := i) (j := i) le_rfl)

/-- Linear equivalence between `Lie(U)` and the matrix Lie subalgebra `L ⊆ 𝔤𝔩ₙ(C)`. -/
private noncomputable def tangentEquivMatrixLie
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) :
    Derivation C U (Bialgebra.CounitAlgebra C U C) ≃ₗ[C]
      (((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
        (B := C)).map
        (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom).toSubmodule :=
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  let eQuot := HopfIdeal.kerLiftBialgEquiv (coordMapFromGL b hb) hsurj
  let f : Derivation C (GeneralLinear.coordinateHopfAlgebra C n)
      (Bialgebra.CounitAlgebra C (GeneralLinear.coordinateHopfAlgebra C n) C) →ₗ[C]
      Matrix (Fin n) (Fin n) C :=
    (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLinearEquiv.toLinearMap
  let eMap : (I.lieSubalgebra (B := C)).toSubmodule ≃ₗ[C]
      ((I.lieSubalgebra (B := C)).toSubmodule.map f) :=
    (I.lieSubalgebra (B := C)).toSubmodule.equivMapOfInjective f
      (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).injective
  have heq : (I.lieSubalgebra (B := C)).toSubmodule.map f =
      ((I.lieSubalgebra (B := C)).map
        (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom).toSubmodule := by
    ext X; simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]; rfl
  (derivEquivOfBialgEquiv eQuot).trans
    ((I.quotientLieEquiv (B := C)).toLinearEquiv.trans (eMap.trans (LinearEquiv.ofEq _ _ heq)))

/-- Basis and linear retraction data for the matrix Lie subalgebra `L ⊆ 𝔤𝔩ₙ(C)`. -/
private structure MatrixLieChartData
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) where
  basisVec : Fin (Module.finrank C
    (Derivation C U (Bialgebra.CounitAlgebra C U C))) → Matrix (Fin n) (Fin n) C
  basisVec_mem : ∀ j, basisVec j ∈
    ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra (B := C)).map
      (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom
  coord : Fin (Module.finrank C
    (Derivation C U (Bialgebra.CounitAlgebra C U C))) → (Matrix (Fin n) (Fin n) C →ₗ[C] C)
  coord_basis : ∀ j k, coord j (basisVec k) = if j = k then 1 else 0
  sum_coord : ∀ X ∈ ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
      (B := C)).map (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom,
    ∑ j, coord j X • basisVec j = X

private noncomputable def chooseMatrixLieChartData
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) : MatrixLieChartData b hb hsurj := by
  classical
  let d := Module.finrank C (Derivation C U (Bialgebra.CounitAlgebra C U C))
  let L := ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
    (B := C)).map (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom
  have hfin : Module.finrank C L.toSubmodule = d :=
    (tangentEquivMatrixLie b hb hsurj).finrank_eq.symm
  let B : Module.Basis (Fin d) C L.toSubmodule :=
    (Module.finBasis C L.toSubmodule).reindex (finCongr hfin)
  let hexQ := Submodule.exists_isCompl L.toSubmodule
  let Q := Classical.choose hexQ
  let hcompl : IsCompl L.toSubmodule Q := Classical.choose_spec hexQ
  let π : Matrix (Fin n) (Fin n) C →ₗ[C] L.toSubmodule :=
    LinearMap.linearProjOfIsCompl Q L.toSubmodule.subtype Subtype.val_injective
      (by simpa only [Submodule.range_subtype] using hcompl)
  refine ⟨fun j ↦ (B j : Matrix (Fin n) (Fin n) C), fun j ↦ (B j).property,
    fun j ↦ (B.coord j).comp π, ?_, ?_⟩
  · intro j k; simp only [LinearMap.comp_apply]
    change B.coord j (π (L.toSubmodule.subtype (B k))) = if j = k then 1 else 0
    rw [LinearMap.linearProjOfIsCompl_apply_left Q L.toSubmodule.subtype Subtype.val_injective]
    by_cases hjk : j = k
    · subst hjk; simp [B.coord_apply, B.repr_self]
    · simp [B.coord_apply, B.repr_self, hjk]
  · intro X hX; let X' : L.toSubmodule := ⟨X, hX⟩
    have hval := congrArg Subtype.val (B.sum_repr X')
    change (∑ j : Fin d, B.coord j (π (L.toSubmodule.subtype X')) •
      (B j : Matrix (Fin n) (Fin n) C)) = X
    rw [LinearMap.linearProjOfIsCompl_apply_left Q L.toSubmodule.subtype Subtype.val_injective]
    simpa only [Submodule.coe_sum, SetLike.val_smul, B.coord_apply] using hval

private noncomputable def genericMatImg
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular) :
    Matrix (Fin n) (Fin n) U :=
  (GeneralLinear.genericMatrix C n).map (coordMapFromGL b hb).toAlgHom

private lemma isNilpotent_genericMatImg_sub_one
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular) :
    IsNilpotent (genericMatImg b hb - 1) :=
  (isUpperUnitriangular_map_genericMatrix b hb).isNilpotent_sub_one

private noncomputable def polyToAlgebraHom
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] [Algebra ℚ U] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    MvPolynomial (Fin (Module.finrank C
      (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C →ₐ[C] U :=
  MvPolynomial.aeval fun j ↦ extendMatLin (data.coord j) (IsNilpotent.log (genericMatImg b hb))

private noncomputable def polyLieMatrix
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (Module.finrank C
      (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C) :=
  let P := MvPolynomial (Fin (Module.finrank C
    (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C
  ∑ j, (MvPolynomial.X j : P) • (data.basisVec j).map (algebraMap C P)

private lemma polyLieMatrix_strictlyUpper
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj)
    {i j : Fin n} (hji : j ≤ i) : polyLieMatrix b hb hsurj data i j = 0 := by
  simp only [polyLieMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : data.basisVec k i j = 0 :=
    strictlyUpperTriangular_of_mem_lieSubalgebra b hb hsurj (data.basisVec_mem k) hji
  simp [hk0]

private lemma isNilpotent_polyLieMatrix
    {C U M : Type u} [Field C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    IsNilpotent (polyLieMatrix b hb hsurj data) :=
  Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero
    (fun _ _ hlt ↦ polyLieMatrix_strictlyUpper b hb hsurj data hlt.le)
    (fun i ↦ polyLieMatrix_strictlyUpper b hb hsurj data (i := i) (j := i) le_rfl)

private noncomputable def glToPolyAlgHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    GeneralLinear.coordinateHopfAlgebra C n →ₐ[C]
      MvPolynomial (Fin (Module.finrank C
        (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C :=
  (GeneralLinear.generalLinearToPoint (R := C) n
    (TauCeti.nilpotentExpUnit (isNilpotent_polyLieMatrix b hb hsurj data))).ofConv

private lemma glToPolyAlgHom_genericMatrix
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj)
    (i j : Fin n) :
    glToPolyAlgHom b hb hsurj data (GeneralLinear.genericMatrix C n i j) =
      IsNilpotent.exp (polyLieMatrix b hb hsurj data) i j := by
  rw [glToPolyAlgHom, GeneralLinear.genericMatrix_apply, GeneralLinear.generalLinearToPoint_apply]
  simp [TauCeti.coe_nilpotentExpUnit]

private lemma aeval_comp_glToPolyAlgHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj)
    (a : Fin (Module.finrank C (Derivation C U (Bialgebra.CounitAlgebra C U C))) → C) :
    let X_a : Matrix (Fin n) (Fin n) C := ∑ j, a j • data.basisVec j
    have hX_a : IsNilpotent X_a := by
      let L := ((HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).lieSubalgebra
        (B := C)).map (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom
      exact isNilpotent_of_mem_lieSubalgebra b hb hsurj
        (Submodule.sum_mem L.toSubmodule fun j _ ↦ L.smul_mem (a j) (data.basisVec_mem j))
    (MvPolynomial.aeval a).comp (glToPolyAlgHom b hb hsurj data) =
      (GeneralLinear.generalLinearToPoint (R := C) n (TauCeti.nilpotentExpUnit hX_a)).ofConv := by
  intro X_a hX_a
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext C n; intro i j
  rw [← GeneralLinear.genericMatrix_apply, AlgHom.comp_apply,
    glToPolyAlgHom_genericMatrix b hb hsurj data i j]
  have hmapM : (polyLieMatrix b hb hsurj data).map (MvPolynomial.aeval a).toRingHom = X_a := by
    ext r s
    simp only [polyLieMatrix, X_a, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.aeval_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have hexp := congrArg (fun M : Matrix (Fin n) (Fin n) C ↦ M i j)
    (IsNilpotent.map_exp (isNilpotent_polyLieMatrix b hb hsurj data)
      (MvPolynomial.aeval a).toRingHom.mapMatrix)
  change ((IsNilpotent.exp (polyLieMatrix b hb hsurj data)).map _) i j =
    IsNilpotent.exp ((polyLieMatrix b hb hsurj data).map _) i j at hexp
  rw [hmapM] at hexp
  change ((IsNilpotent.exp (polyLieMatrix b hb hsurj data)).map
    (MvPolynomial.aeval a).toRingHom) i j = _
  rw [hexp, GeneralLinear.genericMatrix_apply, GeneralLinear.generalLinearToPoint_apply]
  simp [TauCeti.coe_nilpotentExpUnit]

private lemma kernelIdeal_le_ker_glToPolyAlgHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj)
    (x : GeneralLinear.coordinateHopfAlgebra C n)
    (hx : x ∈ (HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj).toIdeal) :
    glToPolyAlgHom b hb hsurj data x = 0 := by
  let _ : Infinite C := Infinite.of_injective (Nat.cast : ℕ → C) Nat.cast_injective
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  let L := (I.lieSubalgebra (B := C)).map
    (GeneralLinear.tangentLieEquivMatrix (R := C) (B := C) n).toLieHom
  apply MvPolynomial.funext; intro a; simp only [map_zero]
  have hev : MvPolynomial.eval a (glToPolyAlgHom b hb hsurj data x) =
      ((MvPolynomial.aeval a).comp (glToPolyAlgHom b hb hsurj data)) x :=
    (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval a) _).symm
  rw [hev, aeval_comp_glToPolyAlgHom b hb hsurj data a]
  let X_a : Matrix (Fin n) (Fin n) C := ∑ j, a j • data.basisVec j
  have hX_aL : X_a ∈ L :=
    Submodule.sum_mem L.toSubmodule fun j _ ↦ L.smul_mem (a j) (data.basisVec_mem j)
  have hX_a : IsNilpotent X_a := isNilpotent_of_mem_lieSubalgebra b hb hsurj hX_aL
  have hmem : TauCeti.nilpotentExpUnit hX_a ∈ GeneralLinear.hopfIdealPointsSubgroup n I C :=
    GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup n I hX_a hX_aL
  have hmem' : GeneralLinear.pointToGeneralLinear n
      (toConv (GeneralLinear.generalLinearToPoint (R := C) n
        (TauCeti.nilpotentExpUnit hX_a)).ofConv) ∈
      GeneralLinear.hopfIdealPointsSubgroup n I C := by
    change GeneralLinear.pointToGeneralLinear n
        (GeneralLinear.generalLinearToPoint (R := C) n (TauCeti.nilpotentExpUnit hX_a)) ∈ _
    rw [GeneralLinear.pointToGeneralLinear_generalLinearToPoint]; exact hmem
  have hker :=
    (GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker
      n I C _).mp hmem'
  exact RingHom.mem_ker.mp (hker hx)

private noncomputable def algebraToPolyHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    U →ₐ[C] MvPolynomial (Fin (Module.finrank C
      (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C :=
  let eQuot := HopfIdeal.kerLiftBialgEquiv (coordMapFromGL b hb) hsurj
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  (Ideal.Quotient.liftₐ I.toIdeal (glToPolyAlgHom b hb hsurj data)
    (kernelIdeal_le_ker_glToPolyAlgHom b hb hsurj data)).comp
    eQuot.symm.toBialgHom.toAlgHom

private lemma algebraToPolyHom_comp_coordMapFromGL
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    (algebraToPolyHom b hb hsurj data).comp (coordMapFromGL b hb).toAlgHom =
      glToPolyAlgHom b hb hsurj data := by
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  let eQuot := HopfIdeal.kerLiftBialgEquiv (coordMapFromGL b hb) hsurj
  apply AlgHom.ext; intro x
  simp only [algebraToPolyHom, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  have hmk : eQuot.symm (coordMapFromGL b hb x) = Ideal.Quotient.mk I.toIdeal x := by
    apply eQuot.toAlgEquiv.injective
    change eQuot (eQuot.symm (coordMapFromGL b hb x)) = eQuot (Ideal.Quotient.mk I.toIdeal x)
    rw [eQuot.apply_symm_apply]
    exact (HopfIdeal.kerLiftBialgHom_mk (coordMapFromGL b hb) hsurj x).symm.trans
      (HopfIdeal.kerLiftBialgEquiv_apply (coordMapFromGL b hb) hsurj _).symm
  change Ideal.Quotient.liftₐ I.toIdeal (glToPolyAlgHom b hb hsurj data) _
    (eQuot.symm (coordMapFromGL b hb x)) = glToPolyAlgHom b hb hsurj data x
  rw [hmk]; rfl

private lemma map_genericMatImg_algebraToPolyHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    (genericMatImg b hb).map (algebraToPolyHom b hb hsurj data).toRingHom =
      IsNilpotent.exp (polyLieMatrix b hb hsurj data) := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := AlgHom.congr_fun (algebraToPolyHom_comp_coordMapFromGL b hb hsurj data)
    (GeneralLinear.genericMatrix C n i j)
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] at hij
  simp only [genericMatImg, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom]
  exact hij.trans (glToPolyAlgHom_genericMatrix b hb hsurj data i j)

private lemma algebraToPolyHom_comp_polyToAlgebraHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] [Algebra ℚ U] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    (algebraToPolyHom b hb hsurj data).comp (polyToAlgebraHom b hb hsurj data) =
      AlgHom.id C _ := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.comp_apply, polyToAlgebraHom, MvPolynomial.aeval_X, AlgHom.id_apply]
  rw [extendMatLin_map (data.coord j) (algebraToPolyHom b hb hsurj data)
    (IsNilpotent.log (genericMatImg b hb))]
  have hlog := IsNilpotent.map_log (isNilpotent_genericMatImg_sub_one b hb)
    (algebraToPolyHom b hb hsurj data).toRingHom.mapMatrix
  change (IsNilpotent.log (genericMatImg b hb)).map _ =
    IsNilpotent.log ((genericMatImg b hb).map _) at hlog
  rw [map_genericMatImg_algebraToPolyHom b hb hsurj data,
    IsNilpotent.log_exp (isNilpotent_polyLieMatrix b hb hsurj data)] at hlog
  change extendMatLin (data.coord j) ((IsNilpotent.log (genericMatImg b hb)).map
    (algebraToPolyHom b hb hsurj data).toRingHom) = MvPolynomial.X j
  rw [hlog, polyLieMatrix, extendMatLin_sum_smul]
  simp only [data.coord_basis j, apply_ite, map_one, map_zero, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma polyToAlgebraHom_comp_algebraToPolyHom
    {C U M : Type u} [Field C] [IsAlgClosed C] [CharZero C] [CommRing U] [HopfAlgebra C U]
    [Algebra.FiniteType C U] [IsReduced U] [Algebra ℚ U] [AddCommMonoid M] [Module C M]
    [Comodule C U M] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    (polyToAlgebraHom b hb hsurj data).comp (algebraToPolyHom b hb hsurj data) =
      AlgHom.id C U := by
  apply AlgHom.ext; intro u; rw [AlgHom.id_apply]
  refine TauCeti.eq_of_forall_algHom_apply_eq (k := C) (A := U) (K := C) fun g ↦ ?_
  let I := HopfIdeal.kerOfSurjective (coordMapFromGL b hb) hsurj
  let a : Fin (Module.finrank C (Derivation C U (Bialgebra.CounitAlgebra C U C))) → C :=
    fun j ↦ g (polyToAlgebraHom b hb hsurj data (MvPolynomial.X j))
  have hgΨ : g.comp (polyToAlgebraHom b hb hsurj data) = MvPolynomial.aeval a := by
    apply MvPolynomial.algHom_ext; intro j; simp [a]
  have hg_coord : ∀ j, a j = data.coord j
      (IsNilpotent.log ((genericMatImg b hb).map g.toRingHom)) := by
    intro j; dsimp only [a, polyToAlgebraHom]
    rw [MvPolynomial.aeval_X, extendMatLin_map (data.coord j) g
      (IsNilpotent.log (genericMatImg b hb))]
    have hlog := IsNilpotent.map_log (isNilpotent_genericMatImg_sub_one b hb)
      g.toRingHom.mapMatrix
    change (IsNilpotent.log (genericMatImg b hb)).map g.toRingHom =
      IsNilpotent.log ((genericMatImg b hb).map g.toRingHom) at hlog
    change extendMatLin (data.coord j)
      ((IsNilpotent.log (genericMatImg b hb)).map g.toRingHom) = _
    rw [hlog]
    have hmapC : (IsNilpotent.log ((genericMatImg b hb).map g.toRingHom)).map
        (algebraMap C C) = IsNilpotent.log ((genericMatImg b hb).map g.toRingHom) := by
      ext r s; simp
    rw [← hmapC, extendMatLin_map_algebraMap]; simp
  let g_GL : Matrix.GeneralLinearGroup (Fin n) C :=
    GeneralLinear.pointToGeneralLinear n (toConv (g.comp (coordMapFromGL b hb).toAlgHom))
  have hg_GL_coe : (g_GL : Matrix (Fin n) (Fin n) C) =
      (genericMatImg b hb).map g.toRingHom := by
    ext i j
    rw [GeneralLinear.pointToGeneralLinear_apply, ofConv_toConv, AlgHom.comp_apply,
      ← GeneralLinear.genericMatrix_apply]; rfl
  have hg_GL_mem : g_GL ∈ GeneralLinear.hopfIdealPointsSubgroup n I C := by
    rw [GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker]
    intro x hx
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    have hfx : coordMapFromGL b hb x = 0 := (HopfIdeal.mem_kerOfSurjective _ hsurj).mp hx
    rw [show (coordMapFromGL b hb).toAlgHom x = 0 from hfx, map_zero]
  have hg_GL_nil : IsNilpotent ((g_GL : Matrix (Fin n) (Fin n) C) - 1) := by
    rw [hg_GL_coe]
    exact ((isUpperUnitriangular_map_genericMatrix b hb).map g.toRingHom).isNilpotent_sub_one
  have hlog_mem := GeneralLinear.log_mem_map_lieSubalgebra n I g_GL hg_GL_nil hg_GL_mem
  rw [hg_GL_coe] at hlog_mem
  have hX_a_eq : ∑ j, a j • data.basisVec j =
      IsNilpotent.log ((genericMatImg b hb).map g.toRingHom) := by
    simp only [hg_coord]; exact data.sum_coord _ hlog_mem
  have hcomp_eq : (MvPolynomial.aeval a).comp (glToPolyAlgHom b hb hsurj data) =
      g.comp (coordMapFromGL b hb).toAlgHom := by
    rw [aeval_comp_glToPolyAlgHom b hb hsurj data a]
    apply GeneralLinear.coordinateHopfAlgebra_algHom_ext C n; intro i j
    rw [GeneralLinear.generalLinearToPoint_apply]
    simp only [TauCeti.coe_nilpotentExpUnit]
    rw [hX_a_eq, IsNilpotent.exp_log (hg_GL_coe ▸ hg_GL_nil),
      ← GeneralLinear.genericMatrix_apply]; rfl
  have hcomp_U : (g.comp (polyToAlgebraHom b hb hsurj data)).comp
      (algebraToPolyHom b hb hsurj data) = g := by
    rw [hgΨ]; apply AlgHom.ext; intro v
    obtain ⟨w, rfl⟩ := hsurj v
    have hw := AlgHom.congr_fun hcomp_eq w
    have hφ := AlgHom.congr_fun (algebraToPolyHom_comp_coordMapFromGL b hb hsurj data) w
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] using
      (congrArg (MvPolynomial.aeval a) hφ).trans hw
  exact AlgHom.congr_fun hcomp_U u

private lemma counit_comp_polyToAlgebraHom
    {C U M : Type u} [Field C] [CharZero C] [CommRing U] [HopfAlgebra C U] [AddCommMonoid M]
    [Module C M] [Comodule C U M] [Algebra ℚ U] {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) (data : MatrixLieChartData b hb hsurj) :
    (Bialgebra.counitAlgHom C U).comp (polyToAlgebraHom b hb hsurj data) =
      MvPolynomial.aeval (0 : Fin (Module.finrank C
        (Derivation C U (Bialgebra.CounitAlgebra C U C))) → C) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.comp_apply, polyToAlgebraHom, MvPolynomial.aeval_X, Pi.zero_apply]
  rw [extendMatLin_map (data.coord j) (Bialgebra.counitAlgHom C U)
    (IsNilpotent.log (genericMatImg b hb))]
  have hlog := IsNilpotent.map_log (isNilpotent_genericMatImg_sub_one b hb)
    (Bialgebra.counitAlgHom C U).toRingHom.mapMatrix
  change (IsNilpotent.log (genericMatImg b hb)).map _ =
    IsNilpotent.log ((genericMatImg b hb).map _) at hlog
  have hcounit_G : (genericMatImg b hb).map (Bialgebra.counitAlgHom C U).toRingHom = 1 := by
    ext r s
    simp only [genericMatImg, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Bialgebra.counitAlgHom_apply]
    change Coalgebra.counit (R := C)
      (coordMapFromGL b hb (GeneralLinear.genericMatrix C n r s)) = _
    rw [CoalgHomClass.counit_comp_apply]
    have hgen := congrFun (congrFun (GeneralLinear.map_counit_genericMatrix (R := C) n) r) s
    simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply] using hgen
  change extendMatLin (data.coord j) ((IsNilpotent.log (genericMatImg b hb)).map
    (Bialgebra.counitAlgHom C U).toRingHom) = 0
  rw [hlog, hcounit_G, IsNilpotent.log_one]
  simp only [extendMatLin, Matrix.zero_apply, smul_zero, Finset.sum_const_zero,
    LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def buildExpCoordBundle
    {C U M : Type u} [Field C] [IsAlgClosed C] [CharZero C] [CommRing U] [HopfAlgebra C U]
    [Algebra.FiniteType C U] [IsReduced U] [AddCommMonoid M] [Module C M] [Comodule C U M]
    {n : ℕ} (b : Module.Basis (Fin n) C M)
    (hb : (Comodule.coefficientMatrix (C := U) b).IsUpperUnitriangular)
    (hsurj : Function.Surjective (coordMapFromGL b hb)) : ExpCoordBundle (C := C) (U := U) :=
  let _ : Algebra ℚ U := Algebra.compHom U (algebraMap ℚ C)
  let data := chooseMatrixLieChartData b hb hsurj
  let e : U ≃ₐ[C] MvPolynomial (Fin (Module.finrank C
      (Derivation C U (Bialgebra.CounitAlgebra C U C)))) C :=
    AlgEquiv.ofAlgHom (algebraToPolyHom b hb hsurj data) (polyToAlgebraHom b hb hsurj data)
      (algebraToPolyHom_comp_polyToAlgebraHom b hb hsurj data)
      (polyToAlgebraHom_comp_algebraToPolyHom b hb hsurj data)
  { coordAlgEquiv := e
    eval_zero := fun x ↦ by
      obtain ⟨p, rfl⟩ := e.symm.surjective x; rw [e.apply_symm_apply]
      have hp := AlgHom.congr_fun (counit_comp_polyToAlgebraHom b hb hsurj data) p
      rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] at hp
      have hev : MvPolynomial.aeval (0 : Fin (Module.finrank C
          (Derivation C U (Bialgebra.CounitAlgebra C U C))) → C) p = MvPolynomial.eval 0 p :=
        RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval _) p
      exact hev.symm.trans hp.symm }

end GivenEmbedding

open TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty in
private noncomputable def unipotentBundle
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) :=
  let _ : IsDomain U := isDomain_of_charZero_of_connected U hconn
  let hex := exists_isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom
    (k := C) (H := (U : Type u)) hunip
  let M := Classical.choose hex
  let hex₁ := Classical.choose_spec hex
  let n := Classical.choose hex₁
  let hex₂ := Classical.choose_spec hex₁
  let b := Classical.choose hex₂
  let hex₃ := Classical.choose_spec hex₂
  let hb := Classical.choose hex₃
  let hclosed := Classical.choose_spec hex₃
  let hsurj : Function.Surjective (coordMapFromGL (U := U) (M := M) b hb) :=
    ((Comodule.isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom_iff b hb).mp
      hclosed).comp (UpperUnitriangular.coordinateMap_surjective C n)
  buildExpCoordBundle (U := U) (M := M) b hb hsurj

end ExponentialHelpers

section MainTheorems

/-- For a connected unipotent affine algebraic group over an algebraically closed field of
characteristic zero, its coordinate Hopf algebra is `C`-algebra isomorphic to the polynomial ring
in `d = dim_C Lie(U)` variables. -/
noncomputable def unipotentCoordinateAlgEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) :
    U ≃ₐ[C] MvPolynomial (Fin (Module.finrank C
      (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C :=
  (unipotentBundle U hconn hunip).coordAlgEquiv

/-- The polynomial coordinate isomorphism sends evaluation at the origin `0` to the counit of
`U`. -/
theorem eval_zero_unipotentCoordinateAlgEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) (x : U) :
    MvPolynomial.eval 0 (unipotentCoordinateAlgEquiv U hconn hunip x) =
      Coalgebra.counit (R := C) x :=
  (unipotentBundle U hconn hunip).eval_zero x

/-- Induced `C`-algebra isomorphism on fraction fields `Frac(U) ≃ₐ[C] Frac(C[T₀, …, T_{d-1}])`
for a connected unipotent affine group over an algebraically closed field of characteristic
zero. -/
noncomputable def unipotentFractionRingAlgEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) :
    FractionRing U ≃ₐ[C] FractionRing (MvPolynomial (Fin (Module.finrank C
      (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C) :=
  let _ : IsDomain U := isDomain_of_charZero_of_connected U hconn
  IsFractionRing.algEquivOfAlgEquiv (unipotentCoordinateAlgEquiv U hconn hunip)

/-- The fraction-field isomorphism intertwines the canonical embeddings of `U` and
`C[T₀, …, T_{d-1}]` via `unipotentCoordinateAlgEquiv`. -/
@[simp]
theorem unipotentFractionRingAlgEquiv_algebraMap
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) (x : U) :
    unipotentFractionRingAlgEquiv U hconn hunip (algebraMap U (FractionRing U) x) =
      algebraMap
        (MvPolynomial (Fin (Module.finrank C
          (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C)
        (FractionRing (MvPolynomial (Fin (Module.finrank C
          (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C))
        (unipotentCoordinateAlgEquiv U hconn hunip x) := by
  let _ : IsDomain U := isDomain_of_charZero_of_connected U hconn
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap (unipotentCoordinateAlgEquiv U hconn hunip) x

/-- Localization-at-`1` isomorphism `U_1 ≃ₐ[C] C[T₀, …, T_{d-1}]_1` induced by exponential
coordinates. -/
noncomputable def unipotentLocalizationAwayOneAlgEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) :
    Localization.Away (1 : U) ≃ₐ[C] Localization.Away (1 : MvPolynomial (Fin (Module.finrank C
      (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C) :=
  let P := MvPolynomial (Fin (Module.finrank C
    (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C
  let eU : U ≃ₐ[C] Localization.Away (1 : U) :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom C U (Localization.Away (1 : U)))
      (IsLocalization.atOne U (Localization.Away (1 : U))).bijective
  let eP : P ≃ₐ[C] Localization.Away (1 : P) :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom C P (Localization.Away (1 : P)))
      (IsLocalization.atOne P (Localization.Away (1 : P))).bijective
  eU.symm.trans ((unipotentCoordinateAlgEquiv U hconn hunip).trans eP)

/-- The localization-at-`1` isomorphism intertwines the canonical localization maps via
`unipotentCoordinateAlgEquiv`. -/
@[simp]
theorem unipotentLocalizationAwayOneAlgEquiv_algebraMap
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) (x : U) :
    unipotentLocalizationAwayOneAlgEquiv U hconn hunip
        (algebraMap U (Localization.Away (1 : U)) x) =
      algebraMap
        (MvPolynomial (Fin (Module.finrank C
          (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C)
        (Localization.Away (1 : MvPolynomial (Fin (Module.finrank C
          (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)))) C))
        (unipotentCoordinateAlgEquiv U hconn hunip x) := by
  dsimp only [unipotentLocalizationAwayOneAlgEquiv]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  have h1 : (AlgEquiv.ofBijective (IsScalarTower.toAlgHom C U (Localization.Away (1 : U)))
      (IsLocalization.atOne U (Localization.Away (1 : U))).bijective).symm
        (algebraMap U (Localization.Away (1 : U)) x) = x := AlgEquiv.symm_apply_apply _ x
  rw [h1]; rfl

/-- Every connected unipotent affine algebraic group over an algebraically closed field of
characteristic zero admits a global chart at `1` (`f = 1`, `q = 1`) identifying `U_1` with
`C[T₀, …, T_{d-1}]_1` and intertwining counit with evaluation at `0`. -/
theorem exists_localizationAwayOne_chart_of_unipotent
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum U))
    (hunip : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj) :
    let d := Module.finrank C (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C))
    ∃ (f : U) (hf : IsUnit (Coalgebra.counit (R := C) f))
      (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
      (φ : Localization.Away f ≃ₐ[C] Localization.Away q),
      f = 1 ∧ q = 1 ∧
      Function.Injective (algebraMap U (Localization.Away f)) ∧
        (IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin d → C)) q
          (by simpa only [← MvPolynomial.coe_aeval_eq_eval, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe] using hq)).comp φ.toAlgHom =
          IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C U) f
            (by simpa only [Bialgebra.counitAlgHom_apply] using hf) := by
  let d := Module.finrank C (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C))
  let P := MvPolynomial (Fin d) C
  let φ := unipotentLocalizationAwayOneAlgEquiv U hconn hunip
  have hf : IsUnit (Coalgebra.counit (R := C) (1 : U)) := by simp
  have hq : IsUnit (MvPolynomial.eval 0 (1 : P)) := by simp
  have hq' : IsUnit (MvPolynomial.aeval (0 : Fin d → C) (1 : P)) := by simp
  have hf' : IsUnit (Bialgebra.counitAlgHom C U (1 : U)) := by simp
  refine ⟨1, hf, 1, hq, φ, rfl, rfl,
    (IsLocalization.atOne U (Localization.Away (1 : U))).bijective.injective, ?_⟩
  apply IsLocalization.algHom_ext (Submonoid.powers (1 : U)); ext x
  change
    (IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin d → C)) (1 : P) hq')
      (φ (algebraMap U (Localization.Away (1 : U)) x)) =
    (IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C U) (1 : U) hf')
      (algebraMap U (Localization.Away (1 : U)) x)
  rw [unipotentLocalizationAwayOneAlgEquiv_algebraMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.counitAlgHom_apply]
  have hev : MvPolynomial.aeval (0 : Fin d → C) (unipotentCoordinateAlgEquiv U hconn hunip x) =
      MvPolynomial.eval 0 (unipotentCoordinateAlgEquiv U hconn hunip x) :=
    RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval _) _
  rw [hev]; exact eval_zero_unipotentCoordinateAlgEquiv U hconn hunip x

end MainTheorems

section Witness

open TauCeti.UpperUnitriangular in
private lemma witness_u3_properties
    {C : Type u} [Field C] [CharZero C]
    (U : CommHopfAlgCat.{u} C) [Algebra.FiniteType C U]
    (hobj : U = coordinateHopfAlgebra C (Fin 3)) :
    ConnectedSpace (PrimeSpectrum U) ∧
      TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U ∧
      ¬ Coalgebra.IsCocomm C U ∧
      Module.finrank C (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)) = 3 := by
  subst hobj
  let ePoly : coordinateHopfAlgebra C (Fin 3) ≃ₐ[C] MvPolynomial (Index (Fin 3)) C :=
    (coordinateHopfAlgebraAlgEquiv C (Fin 3)).symm
  refine ⟨(PrimeSpectrum.homeomorphOfRingEquiv ePoly.toRingEquiv).connectedSpace_iff.mpr
      inferInstance,
    geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra 3 C, ?_, ?_⟩
  · intro hc
    let _ : Coalgebra.IsCocomm C (coordinateHopfAlgebra C (Fin 3)) := hc
    let x01 : Index (Fin 3) := ⟨(0, 1), by decide⟩
    let x12 : Index (Fin 3) := ⟨(1, 2), by decide⟩
    let f₁ : coordinateHopfAlgebra C (Fin 3) →ₐ[C] C :=
      (MvPolynomial.aeval fun idx ↦ if idx = x01 then (1 : C) else 0).comp ePoly.toAlgHom
    let f₂ : coordinateHopfAlgebra C (Fin 3) →ₐ[C] C :=
      (MvPolynomial.aeval fun idx ↦ if idx = x12 then (1 : C) else 0).comp ePoly.toAlgHom
    let g : coordinateHopfAlgebra C (Fin 3) ⊗[C] coordinateHopfAlgebra C (Fin 3) →ₐ[C] C :=
      Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ mul_comm _ _)
    let z : coordinateHopfAlgebra C (Fin 3) :=
      coordinateHopfAlgebraAlgEquiv C (Fin 3) (genericMatrix C (Fin 3) 0 2)
    have hcomm := congrArg g (Coalgebra.comm_comul (R := C) z)
    have hcomul : Coalgebra.comul (R := C) z = ∑ k : Fin 3,
        coordinateHopfAlgebraAlgEquiv C (Fin 3) (genericMatrix C (Fin 3) 0 k) ⊗ₜ[C]
          coordinateHopfAlgebraAlgEquiv C (Fin 3) (genericMatrix C (Fin 3) k 2) :=
      coordinateHopfAlgebra_comul_genericMatrix_apply C (Fin 3) 0 2
    have hlift : ∀ x y : coordinateHopfAlgebra C (Fin 3), g (x ⊗ₜ[C] y) = f₁ x * f₂ y :=
      fun x y ↦ Algebra.TensorProduct.lift_tmul f₁ f₂ (fun _ _ ↦ mul_comm _ _) x y
    have h101 : ∀ h : (0 : Fin 3) < 1,
        f₁ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(0, 1), h⟩)) = 1 :=
      fun _ ↦ by simp [f₁, ePoly, x01]
    have h102 : ∀ h : (0 : Fin 3) < 2,
        f₁ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(0, 2), h⟩)) = 0 :=
      fun h ↦ by have hne : (⟨(0, 2), h⟩ : Index (Fin 3)) ≠ x01 := by simp [x01]
                 simp [f₁, ePoly, hne]
    have h112 : ∀ h : (1 : Fin 3) < 2,
        f₁ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(1, 2), h⟩)) = 0 :=
      fun h ↦ by have hne : (⟨(1, 2), h⟩ : Index (Fin 3)) ≠ x01 := by simp [x01]
                 simp [f₁, ePoly, hne]
    have h201 : ∀ h : (0 : Fin 3) < 1,
        f₂ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(0, 1), h⟩)) = 0 :=
      fun h ↦ by have hne : (⟨(0, 1), h⟩ : Index (Fin 3)) ≠ x12 := by simp [x12]
                 simp [f₂, ePoly, hne]
    have h202 : ∀ h : (0 : Fin 3) < 2,
        f₂ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(0, 2), h⟩)) = 0 :=
      fun h ↦ by have hne : (⟨(0, 2), h⟩ : Index (Fin 3)) ≠ x12 := by simp [x12]
                 simp [f₂, ePoly, hne]
    have h212 : ∀ h : (1 : Fin 3) < 2,
        f₂ (coordinateHopfAlgebraAlgEquiv C (Fin 3) (MvPolynomial.X ⟨(1, 2), h⟩)) = 1 :=
      fun _ ↦ by simp [f₂, ePoly, x12]
    have hlhs : g (TensorProduct.comm C (coordinateHopfAlgebra C (Fin 3))
        (coordinateHopfAlgebra C (Fin 3)) (Coalgebra.comul (R := C) z)) = 0 := by
      rw [hcomul, map_sum, map_sum, Fin.sum_univ_three]
      simp only [TensorProduct.comm_tmul, genericMatrix_apply_diag, map_one,
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (0 : Fin 3) < 1),
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (0 : Fin 3) < 2),
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (1 : Fin 3) < 2)]
      simp only [hlift, map_one, h102, h112, h201, h202]; norm_num
    have hrhs : g (Coalgebra.comul (R := C) z) = 1 := by
      rw [hcomul, map_sum, Fin.sum_univ_three]
      simp only [genericMatrix_apply_diag, map_one,
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (0 : Fin 3) < 1),
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (0 : Fin 3) < 2),
        genericMatrix_apply_of_lt C (Fin 3) (by decide : (1 : Fin 3) < 2)]
      simp only [hlift, map_one, h101, h102, h202, h212]; norm_num
    rw [hlhs, hrhs] at hcomm; exact zero_ne_one hcomm
  · have hkrull : (Module.finrank C (Derivation C (coordinateHopfAlgebra C (Fin 3))
        (TauCeti.Bialgebra.CounitAlgebra C (coordinateHopfAlgebra C (Fin 3)) C)) : WithBot ℕ∞) =
        ringKrullDim (coordinateHopfAlgebra C (Fin 3)) :=
      TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero C
        (coordinateHopfAlgebra C (Fin 3))
    have hpoly : ringKrullDim (coordinateHopfAlgebra C (Fin 3)) =
        ringKrullDim (MvPolynomial (Index (Fin 3)) C) :=
          ringKrullDim_eq_of_ringEquiv ePoly.toRingEquiv
    have hmv : ringKrullDim (MvPolynomial (Index (Fin 3)) C) =
        ringKrullDim C + Nat.card (Index (Fin 3)) :=
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
    have hcard : Nat.card (Index (Fin 3)) = 3 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hpoly, hmv, ringKrullDim_eq_zero_of_field, hcard, zero_add] at hkrull; exact_mod_cast hkrull

/-- Non-degenerate witness: the three-dimensional upper-unitriangular group `U₃` is a connected,
geometrically unipotent, non-abelian affine algebraic group of dimension `3`. -/
theorem exists_nonabelian_connected_unipotent
    {C : Type u} [Field C] [CharZero C] :
    ∃ U : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C,
      ConnectedSpace (PrimeSpectrum U) ∧
      TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty C U.obj ∧
      ¬ Coalgebra.IsCocomm C U ∧
      Module.finrank C (Derivation C U (TauCeti.Bialgebra.CounitAlgebra C U C)) = 3 :=
  let U := TauCeti.UpperUnitriangular.finiteTypeCoordinateHopfAlgebra C (Fin 3)
  ⟨U, witness_u3_properties U.obj
    (TauCeti.UpperUnitriangular.finiteTypeCoordinateHopfAlgebra_obj C (Fin 3))⟩

end Witness

end PaperLib.AlgebraicGroup
