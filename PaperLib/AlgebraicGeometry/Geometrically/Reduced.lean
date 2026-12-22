module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.MvPolynomial.Noetherian
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometrically Reduced Algebras, Scheme Equivalence, and Noetherian-Free Fiber Products

This module establishes the equivalence between commutative-algebraic geometric reducedness
(`Algebra.IsGeometricallyReduced`) and scheme-theoretic geometric reducedness
(`AlgebraicGeometry.GeometricallyReduced`) over an arbitrary commutative base ring, proves
permanence of geometrically reduced algebras under localization and multivariate or univariate
polynomial extensions, and establishes reducedness, geometric reducedness, integrality, and
geometric integrality of fiber products of schemes over a field with **no** locally Noetherian or
finiteness assumptions.

Specifically:
1. **Permanence and field-fiber characterization of geometrically reduced algebras**:
   * Over an arbitrary commutative ring `R`, `Algebra.IsGeometricallyReduced R A` is preserved
     under localization at any multiplicative submonoid `M : Submonoid A`
     (`Algebra.IsGeometricallyReduced.of_isLocalization`,
     `Algebra.IsGeometricallyReduced.localization`,
     `Algebra.IsGeometricallyReduced.localizationAway`,
     `Algebra.IsGeometricallyReduced.localizationAtPrime`) and under polynomial extensions
     `MvPolynomial σ A` (for any index type `σ`) and `A[X]`
     (`Algebra.IsGeometricallyReduced.mvPolynomial`, `Algebra.IsGeometricallyReduced.polynomial`).
   * Over an arbitrary commutative ring `R : Type u`, a commutative `R`-algebra `A` is
     geometrically reduced if and only if `K ⊗[R] A` is reduced for every field `K : Type u` over
     `R` (`Algebra.isGeometricallyReduced_iff_forall_field_tensorProduct`).
2. **Equivalence of algebraic and scheme-theoretic geometric reducedness**:
   * For any commutative ring `R : Type u` and commutative `R`-algebra `A : Type u`,
     `Spec A ⟶ Spec R` is geometrically reduced if and only if `A` is a geometrically reduced
     `R`-algebra (`AlgebraicGeometry.geometricallyReduced_Spec_iff`,
     `AlgebraicGeometry.geometricallyReduced_specAlgebraMap_iff`,
     `AlgebraicGeometry.instGeometricallyReducedSpecMapAlgebraMap`,
     `AlgebraicGeometry.instGeometricallyReducedSpecAlgebraMap`).
   * For any scheme `X : Scheme.{u}` and morphism `f : X ⟶ Spec (.of R)`, `GeometricallyReduced f`
     holds if and only if the coordinate algebra `Γ(X, U)` of every affine open `U` of `X` is a
     geometrically reduced `R`-algebra
     (`AlgebraicGeometry.geometricallyReduced_iff_forall_affineOpens`,
     `AlgebraicGeometry.geometricallyReduced_over_iff_forall_affineOpens`), and if and only if this
     holds on the members of an affine open cover of `X`
     (`AlgebraicGeometry.geometricallyReduced_iff_forall_isAffine_openCover`,
     `AlgebraicGeometry.geometricallyReduced_iff_exists_isAffine_openCover`).
3. **Noetherian-free reducedness and integrality of fiber products over a field**:
   * Over any field `k : Type u`, with zero locally Noetherian or finiteness hypotheses on `X` or
     `Y`, if `f : X ⟶ Spec (.of k)` is geometrically reduced and `Y` is reduced, then
     `pullback f g` is reduced
     (`AlgebraicGeometry.GeometricallyReduced.isReduced_pullback_of_field`,
     `AlgebraicGeometry.GeometricallyReduced.isReduced_pullback_of_field'`,
     `AlgebraicGeometry.instIsReducedPullbackOfFieldLeft`,
     `AlgebraicGeometry.instIsReducedPullbackOfFieldRight`). If both `f` and `g` are geometrically
     reduced, their fiber product is geometrically reduced over `Spec (.of k)`
     (`AlgebraicGeometry.GeometricallyReduced.pullback_comp_of_field`,
     `AlgebraicGeometry.GeometricallyReduced.pullback_snd_comp_of_field`). Over a perfect field `k`,
     the fiber product of any two reduced `k`-schemes is reduced and geometrically reduced over `k`
     (`AlgebraicGeometry.isReduced_pullback_of_perfectField`,
     `AlgebraicGeometry.geometricallyReduced_pullback_of_perfectField`).
   * Combining Noetherian-free reducedness with automatic universal openness over a field yields
     Noetherian-free integrality and geometric integrality of fiber products over `Spec (.of k)`
     (`AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback_of_field`,
     `AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback_of_field'`,
     `AlgebraicGeometry.instIsIntegralPullbackOfFieldLeft`,
     `AlgebraicGeometry.instIsIntegralPullbackOfFieldRight`,
     `AlgebraicGeometry.GeometricallyIntegral.pullback_comp_of_field`,
     `AlgebraicGeometry.GeometricallyIntegral.pullback_snd_comp_of_field`).
4. **Explicit nontrivial non-Noetherian and imperfect witnesses**:
   * Over any field `k : Type u`, the infinite-dimensional polynomial scheme
     `X = Spec (.of (MvPolynomial ℕ k))` is `Nontrivial`, satisfies `¬ IsLocallyNoetherian X`,
     is `GeometricallyIntegral` and `GeometricallyReduced` over `Spec (.of k)`, and has integral
     self-fiber-product (`AlgebraicGeometry.nontrivial_Spec_mvPolynomial_nat`,
     `AlgebraicGeometry.not_isLocallyNoetherian_Spec_mvPolynomial_nat`,
     `AlgebraicGeometry.nonNoetherian_mvPolynomial_pullback_isIntegral`), directly witnessing the
     genuinely non-Noetherian regime beyond Mathlib's `IsLocallyNoetherian` instances.
   * Over the imperfect field `k = RatFunc (ZMod 2)`, the curve
     `Y = Spec (.of (AdjoinRoot (X ^ 2 - C RatFunc.X))[X])` is `Nontrivial` and `IsIntegral` (hence
     `IsReduced`), yet its structure morphism `g` is `¬ GeometricallyReduced g` and `pullback g g`
     satisfies `¬ IsReduced (pullback g g)`
     (`AlgebraicGeometry.imperfect_polynomial_curve_pullback_not_isReduced`).

## Main declarations

* `Algebra.IsGeometricallyReduced.self`,
  `Algebra.IsGeometricallyReduced.of_isLocalization`,
  `Algebra.IsGeometricallyReduced.localization`,
  `Algebra.IsGeometricallyReduced.localizationAway`,
  `Algebra.IsGeometricallyReduced.localizationAtPrime`: identity and localization permanence of
  geometrically reduced algebras over any commutative ring.
* `Algebra.IsGeometricallyReduced.mvPolynomial`, `Algebra.IsGeometricallyReduced.polynomial`:
  multivariate and univariate polynomial permanence of geometrically reduced algebras over any
  commutative ring.
* `Algebra.isGeometricallyReduced_iff_forall_field_tensorProduct`: universal field-base-change
  characterization of `Algebra.IsGeometricallyReduced R A`.
* `AlgebraicGeometry.geometricallyReduced_Spec_iff`,
  `AlgebraicGeometry.geometricallyReduced_specAlgebraMap_iff`,
  `AlgebraicGeometry.instGeometricallyReducedSpecMapAlgebraMap`,
  `AlgebraicGeometry.instGeometricallyReducedSpecAlgebraMap`: equivalence of `GeometricallyReduced`
  on `Spec A ⟶ Spec R` with `Algebra.IsGeometricallyReduced R A`.
* `AlgebraicGeometry.geometricallyReduced_iff_forall_affineOpens`,
  `AlgebraicGeometry.geometricallyReduced_over_iff_forall_affineOpens`,
  `AlgebraicGeometry.geometricallyReduced_iff_forall_isAffine_openCover`,
  `AlgebraicGeometry.geometricallyReduced_iff_exists_isAffine_openCover`: affine-open and
  affine-cover characterizations of `GeometricallyReduced` over `Spec R`.
* `AlgebraicGeometry.GeometricallyReduced.isReduced_pullback_of_field`,
  `AlgebraicGeometry.GeometricallyReduced.isReduced_pullback_of_field'`,
  `AlgebraicGeometry.instIsReducedPullbackOfFieldLeft`,
  `AlgebraicGeometry.instIsReducedPullbackOfFieldRight`,
  `AlgebraicGeometry.GeometricallyReduced.pullback_comp_of_field`,
  `AlgebraicGeometry.GeometricallyReduced.pullback_snd_comp_of_field`: Noetherian-free reducedness
  and geometric reducedness of fiber products over a field.
* `AlgebraicGeometry.isReduced_pullback_of_perfectField`,
  `AlgebraicGeometry.geometricallyReduced_pullback_of_perfectField`,
  `AlgebraicGeometry.instIsReducedPullbackOfPerfectField`: Noetherian-free reducedness and geometric
  reducedness of fiber products over a perfect field.
* `AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback_of_field`,
  `AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback_of_field'`,
  `AlgebraicGeometry.instIsIntegralPullbackOfFieldLeft`,
  `AlgebraicGeometry.instIsIntegralPullbackOfFieldRight`,
  `AlgebraicGeometry.GeometricallyIntegral.pullback_comp_of_field`,
  `AlgebraicGeometry.GeometricallyIntegral.pullback_snd_comp_of_field`: Noetherian-free integrality
  and geometric integrality of fiber products over a field.
* `AlgebraicGeometry.nontrivial_Spec_mvPolynomial_nat`,
  `AlgebraicGeometry.not_isLocallyNoetherian_Spec_mvPolynomial_nat`,
  `AlgebraicGeometry.instGeometricallyIrreducibleSpecMvPolynomial`,
  `AlgebraicGeometry.instGeometricallyIntegralSpecMvPolynomial`,
  `AlgebraicGeometry.nonNoetherian_mvPolynomial_pullback_isIntegral`,
  `AlgebraicGeometry.imperfect_polynomial_curve_pullback_not_isReduced`: nontrivial non-Noetherian
  positive witness and imperfect-field negative witness.
-/

@[expose] public section

open scoped TensorProduct Polynomial
open CategoryTheory Limits Opposite

universe u

/-! ### Private Commutative-Algebra Helpers for Field and Reduced Tensor Products -/

section PrivateRingHelpers

private theorem isReduced_field_tensorProduct_aux {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.IsGeometricallyReduced k A] (F : Type*) [Field F] [Algebra k F] :
    _root_.IsReduced (F ⊗[k] A) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
  have : Algebra.IsGeometricallyReduced k B :=
    Algebra.IsGeometricallyReduced.of_injective B.val Subtype.val_injective
  let K := AlgebraicClosure k
  let Ω := AlgebraicClosure F
  let ι : K →ₐ[k] Ω := IsAlgClosed.lift
  let _ : Algebra K Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have : _root_.IsReduced (K ⊗[k] B) :=
    (Algebra.isGeometricallyReduced_field_iff k B).mp inferInstance
  have : Algebra.FiniteType K (K ⊗[k] B) := inferInstance
  have : _root_.IsReduced ((K ⊗[k] B) ⊗[K] Ω) :=
    TauCeti.instIsReducedTensorProductOfIsAlgClosed K (K ⊗[k] B) Ω
  let e : Ω ⊗[k] B ≃ₐ[K] (K ⊗[k] B) ⊗[K] Ω :=
    (Algebra.TensorProduct.cancelBaseChange k K K Ω B).symm.trans
      (Algebra.TensorProduct.comm K Ω (K ⊗[k] B))
  have : _root_.IsReduced (Ω ⊗[k] B) := isReduced_of_injective e e.injective
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F Ω) (AlgHom.id k B))
    (Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap F Ω).injective)

private theorem isReduced_tensorProduct_of_field_aux {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyReduced R A] (K : Type*) [Field K] [Algebra R K] :
    _root_.IsReduced (K ⊗[R] A) := by
  set p : Ideal R := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p rfl
  let κ := p.ResidueField
  let Ω := AlgebraicClosure κ
  have : Algebra.IsGeometricallyReduced κ (κ ⊗[R] A) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R κ κ Ω A)
      (Algebra.TensorProduct.cancelBaseChange R κ κ Ω A).injective
  have : _root_.IsReduced (K ⊗[κ] (κ ⊗[R] A)) :=
    isReduced_field_tensorProduct_aux (k := κ) (A := κ ⊗[R] A) K
  exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm
    (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm.injective

private theorem isReduced_tensorProduct_aux {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.IsGeometricallyReduced k A] [_root_.IsReduced B] :
    _root_.IsReduced (A ⊗[k] B) := by
  classical
  refine ⟨fun z hz ↦ ?_⟩
  apply (Algebra.TensorProduct.comm k A B).injective
  rw [map_zero]
  let ψ : ∀ p : PrimeSpectrum B,
      p.asIdeal.ResidueField →ₗ[k] ∀ q : PrimeSpectrum B, q.asIdeal.ResidueField :=
    fun p ↦ LinearMap.single k (fun q : PrimeSpectrum B ↦ q.asIdeal.ResidueField) p
  apply TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun p : PrimeSpectrum B ↦ (ψ p).comp
      (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField).toLinearMap)
    (fun b hb ↦ by
      have hmem : b ∈ nilradical B := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        intro I hI
        have : I.IsPrime := hI
        have hbp := congrFun (hb ⟨I, hI⟩) ⟨I, hI⟩
        simp only [ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          IsScalarTower.toAlgHom_apply, LinearMap.coe_single, Pi.single_eq_same,
          Pi.zero_apply] at hbp
        exact (Ideal.algebraMap_residueField_eq_zero (I := I)).mp hbp
      rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem)
  intro p
  have := isReduced_field_tensorProduct_aux (k := k) (A := A) p.asIdeal.ResidueField
  let φ : B ⊗[k] A →ₐ[k] p.asIdeal.ResidueField ⊗[k] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField) (AlgHom.id k A)
  have hcomp :
      LinearMap.rTensor A
        ((ψ p).comp (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField).toLinearMap) =
      (LinearMap.rTensor A (ψ p)).comp φ.toLinearMap := by
    ext b a
    rfl
  rw [DFunLike.congr_fun hcomp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hφ0 : φ (Algebra.TensorProduct.comm k A B z) = 0 :=
    ((hz.map (Algebra.TensorProduct.comm k A B).toAlgHom).map φ).eq_zero
  rw [hφ0, map_zero]

end PrivateRingHelpers

/-! ### Localization and Polynomial Permanence of Geometrically Reduced Algebras -/

namespace Algebra

/-- Over any commutative ring `R : Type u`, a commutative `R`-algebra `A` is geometrically reduced
if and only if `K ⊗[R] A` is reduced for every field `K : Type u` over `R`. -/
theorem isGeometricallyReduced_iff_forall_field_tensorProduct (R : Type u) [CommRing R]
    (A : Type*) [CommRing A] [Algebra R A] :
    IsGeometricallyReduced R A ↔
      ∀ (K : Type u) [Field K] [Algebra R K], _root_.IsReduced (K ⊗[R] A) :=
  ⟨fun _ K _ _ ↦ isReduced_tensorProduct_of_field_aux K,
    fun h ↦ ⟨fun p _ ↦ h (AlgebraicClosure p.ResidueField)⟩⟩

namespace IsGeometricallyReduced

/-- Every commutative ring `R` is geometrically reduced as an algebra over itself. -/
instance self (R : Type*) [CommRing R] : Algebra.IsGeometricallyReduced R R where
  isReduced_algebraicClosure_tensorProduct p _ :=
    isReduced_of_injective (Algebra.TensorProduct.rid R R (AlgebraicClosure p.ResidueField))
      (Algebra.TensorProduct.rid R R (AlgebraicClosure p.ResidueField)).injective

section Permanence

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsGeometricallyReduced R A]

/-- If `A` is a geometrically reduced commutative `R`-algebra over an arbitrary commutative ring `R`
and `B` is a localization of `A` at a multiplicative submonoid `M : Submonoid A`, then `B` is a
geometrically reduced `R`-algebra. -/
theorem of_isLocalization (M : Submonoid A) {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [IsLocalization M B] :
    Algebra.IsGeometricallyReduced R B where
  isReduced_algebraicClosure_tensorProduct p _ := by
    let Ω := AlgebraicClosure p.ResidueField
    have : _root_.IsReduced (A ⊗[R] Ω) :=
      isReduced_of_injective (Algebra.TensorProduct.comm R A Ω)
        (Algebra.TensorProduct.comm R A Ω).injective
    have : _root_.IsReduced (B ⊗[R] Ω) :=
      TauCeti.isReduced_tensorProduct_of_isLocalization M B Ω
    exact isReduced_of_injective (Algebra.TensorProduct.comm R Ω B)
      (Algebra.TensorProduct.comm R Ω B).injective

/-- Localization `Localization M` of a geometrically reduced `R`-algebra `A` at any multiplicative
submonoid `M : Submonoid A` is geometrically reduced over `R`. -/
instance localization (M : Submonoid A) :
    Algebra.IsGeometricallyReduced R (Localization M) :=
  of_isLocalization M

/-- Principal localization `Localization.Away f` of a geometrically reduced `R`-algebra `A` away
from `f : A` is geometrically reduced over `R`. -/
instance localizationAway (f : A) :
    Algebra.IsGeometricallyReduced R (Localization.Away f) :=
  of_isLocalization (Submonoid.powers f)

/-- Prime localization `Localization.AtPrime p` of a geometrically reduced `R`-algebra `A` at any
prime ideal `p : Ideal A` is geometrically reduced over `R`. -/
instance localizationAtPrime (p : Ideal A) [p.IsPrime] :
    Algebra.IsGeometricallyReduced R (Localization.AtPrime p) :=
  of_isLocalization p.primeCompl

/-- For any commutative ring `R`, any geometrically reduced commutative `R`-algebra `A`, and any
indexing type `σ`, the multivariate polynomial algebra `MvPolynomial σ A` is geometrically reduced
over `R`. -/
instance mvPolynomial {σ : Type*} :
    Algebra.IsGeometricallyReduced R (MvPolynomial σ A) where
  isReduced_algebraicClosure_tensorProduct p _ :=
    isReduced_of_injective
      (MvPolynomial.rTensorAlgEquiv (R := R) (S := AlgebraicClosure p.ResidueField)
        (N := A) (σ := σ))
      MvPolynomial.rTensorAlgEquiv.injective

/-- For any commutative ring `R` and any geometrically reduced commutative `R`-algebra `A`, the
univariate polynomial algebra `A[X]` is geometrically reduced over `R`. -/
instance polynomial :
    Algebra.IsGeometricallyReduced R A[X] where
  isReduced_algebraicClosure_tensorProduct p _ := by
    let Ω := AlgebraicClosure p.ResidueField
    let e : Ω ⊗[R] A[X] ≃ₐ[R] Ω ⊗[R] MvPolynomial Unit A :=
      Algebra.TensorProduct.congr AlgEquiv.refl
        ((MvPolynomial.uniqueAlgEquiv A Unit).symm.restrictScalars R)
    exact isReduced_of_injective e e.injective

end Permanence

end IsGeometricallyReduced

end Algebra

/-! ### Equivalence of Algebraic and Scheme-Theoretic Geometric Reducedness -/

namespace AlgebraicGeometry

section SpecEquivalence

private lemma comp_of_isOpenImmersion_aux {U X S : Scheme.{u}} (j : U ⟶ X) (f : X ⟶ S)
    [IsOpenImmersion j] [GeometricallyReduced f] : GeometricallyReduced (j ≫ f) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have : IsReduced (pullback f y) :=
    pullback_of_geometrically GeometricallyReduced.geometrically_isReduced K y
  have : IsReduced (pullback j (pullback.fst f y)) :=
    isReduced_of_isOpenImmersion (pullback.snd j (pullback.fst f y))
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso f y j).inv

private lemma geometricallyReduced_iff_of_openCover_aux {X S : Scheme.{u}} (𝒰 : X.OpenCover)
    (f : X ⟶ S) :
    GeometricallyReduced f ↔ ∀ i, GeometricallyReduced (𝒰.f i ≫ f) := by
  refine ⟨fun _ i ↦ comp_of_isOpenImmersion_aux (𝒰.f i) f, fun h ↦ ?_⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f y
  have (i : 𝒱.I₀) : IsReduced (𝒱.X i) :=
    pullback_of_geometrically (h i).geometrically_isReduced K y
  exact IsReduced.of_openCover _ 𝒱

/-- Over any commutative ring `R : Type u`, the affine morphism
`Spec.map (CommRingCat.ofHom (algebraMap R A)) : Spec (.of A) ⟶ Spec (.of R)` is geometrically
reduced if and only if `A` is a geometrically reduced `R`-algebra. -/
@[simp, grind =]
theorem geometricallyReduced_Spec_iff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap R A))) ↔
      Algebra.IsGeometricallyReduced R A := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine ⟨fun h ↦ ⟨fun p _ ↦ ?_⟩, fun _ K _ _ ↦ ?_⟩
  · let Ω : Type u := AlgebraicClosure p.ResidueField
    have : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))) := h Ω
    have hSpec : IsReduced (Spec (.of (A ⊗[R] Ω))) :=
      isReduced_of_isOpenImmersion (pullbackSpecIso R A Ω).inv
    have : _root_.IsReduced (A ⊗[R] Ω) := (affine_isReduced_iff (.of (A ⊗[R] Ω))).mp hSpec
    exact isReduced_of_injective (Algebra.TensorProduct.comm R Ω A)
      (Algebra.TensorProduct.comm R Ω A).injective
  · have : _root_.IsReduced (K ⊗[R] A) := isReduced_tensorProduct_of_field_aux K
    have : _root_.IsReduced (A ⊗[R] K) :=
      isReduced_of_injective (Algebra.TensorProduct.comm R A K)
        (Algebra.TensorProduct.comm R A K).injective
    have : IsReduced (Spec (.of (A ⊗[R] K))) :=
      (affine_isReduced_iff (.of (A ⊗[R] K))).mpr this
    exact isReduced_of_isOpenImmersion (pullbackSpecIso R A K).hom

/-- `Spec.algebraMap R A` is geometrically reduced if and only if `A` is a geometrically reduced
`R`-algebra. -/
theorem geometricallyReduced_specAlgebraMap_iff (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    GeometricallyReduced (Spec.algebraMap R A) ↔ Algebra.IsGeometricallyReduced R A :=
  geometricallyReduced_Spec_iff

/-- When `A` is a geometrically reduced `R`-algebra, `Spec.map (CommRingCat.ofHom (algebraMap R A))`
is geometrically reduced. -/
instance instGeometricallyReducedSpecMapAlgebraMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyReduced R A] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  geometricallyReduced_Spec_iff.mpr inferInstance

/-- When `A` is a geometrically reduced `R`-algebra, `Spec.algebraMap R A` is geometrically
reduced. -/
instance instGeometricallyReducedSpecAlgebraMap (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyReduced R A] :
    GeometricallyReduced (Spec.algebraMap R A) :=
  instGeometricallyReducedSpecMapAlgebraMap

private lemma isAffine_geometricallyReduced_iff_aux {R : Type u} [CommRing R] {U : Scheme.{u}}
    [IsAffine U] (g : U ⟶ Spec (.of R)) :
    GeometricallyReduced g ↔
      @Algebra.IsGeometricallyReduced R Γ(U, ⊤) _ _
        ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra := by
  let _ : Algebra R Γ(U, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
  have hg : U.isoSpec.inv ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R Γ(U, ⊤))) := by
    have h1 := IsAffineOpen.fromSpec_comp_eq_SpecMap g (isAffineOpen_top U)
    rw [IsAffineOpen.fromSpec_top] at h1
    exact h1.trans (congrArg Spec.map (congrArg (_ ≫ ·) (Scheme.Hom.appLE_eq_app g)))
  have hiso : GeometricallyReduced g ↔ GeometricallyReduced (U.isoSpec.inv ≫ g) := by
    refine ⟨fun _ ↦ comp_of_isOpenImmersion_aux U.isoSpec.inv g, fun _ ↦ ?_⟩
    have := comp_of_isOpenImmersion_aux U.isoSpec.hom (U.isoSpec.inv ≫ g)
    simpa using this
  rw [hiso, hg]
  exact geometricallyReduced_Spec_iff

/-- A morphism `f : X ⟶ Spec (.of R)` is geometrically reduced if and only if for every affine
open subscheme `U : X.affineOpens`, the coordinate algebra `Γ(X, U.1)` is a geometrically reduced
`R`-algebra under the induced `R`-algebra structure. -/
theorem geometricallyReduced_iff_forall_affineOpens {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    GeometricallyReduced f ↔
      ∀ U : X.affineOpens, @Algebra.IsGeometricallyReduced R Γ(X, U.val) _ _
        ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.val le_top).hom.toAlgebra := by
  refine ⟨fun _ U ↦ ?_, fun h ↦ ?_⟩
  · rcases U with ⟨U, hU⟩
    let _ : Algebra R Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    have hcomp : GeometricallyReduced (hU.fromSpec ≫ f) :=
      comp_of_isOpenImmersion_aux hU.fromSpec f
    rw [hU.fromSpec_comp_eq_SpecMap f] at hcomp
    exact geometricallyReduced_Spec_iff.mp hcomp
  · rw [geometricallyReduced_iff_of_openCover_aux X.affineCover f]
    intro i
    let U : X.Opens := (X.affineCover.f i).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange (X.affineCover.f i)
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let _ : Algebra R Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
    have hSpec : GeometricallyReduced (hU.fromSpec ≫ f) := by
      rw [hU.fromSpec_comp_eq_SpecMap f]
      exact geometricallyReduced_Spec_iff.mpr (h ⟨U, hU⟩)
    let j : X.affineCover.X i ⟶ Spec Γ(X, U) :=
      IsOpenImmersion.lift hU.fromSpec (X.affineCover.f i) (by simp [U])
    have hj : j ≫ hU.fromSpec ≫ f = X.affineCover.f i ≫ f := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
    rw [← hj]
    exact comp_of_isOpenImmersion_aux j (hU.fromSpec ≫ f)

/-- For a scheme `X` equipped with `[X.Over (Spec (.of R))]`, the structure morphism
`X ↘ Spec (.of R)` is geometrically reduced if and only if for every `U : X.affineOpens`, the
coordinate ring `Γ(X, U.1)` is a geometrically reduced `R`-algebra for the canonical
structure-sheaf action `(X.baseRingToStructurePresheaf R).app (op U.1)`. -/
theorem geometricallyReduced_over_iff_forall_affineOpens (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    GeometricallyReduced (X ↘ Spec (.of R)) ↔
      ∀ U : X.affineOpens, @Algebra.IsGeometricallyReduced R Γ(X, U.val) _ _
        ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra := by
  rw [geometricallyReduced_iff_forall_affineOpens (X ↘ Spec (.of R))]
  refine forall_congr' fun U ↦ ?_
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]

/-- Given an affine open cover `𝒰` of `X`, a morphism `f : X ⟶ Spec (.of R)` is geometrically
reduced if and only if the coordinate algebra `Γ(𝒰.X i, ⊤)` of each chart `𝒰.X i` is a
geometrically reduced `R`-algebra. -/
theorem geometricallyReduced_iff_forall_isAffine_openCover {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (𝒰 : X.OpenCover) [∀ i, IsAffine (𝒰.X i)] :
    GeometricallyReduced f ↔
      ∀ i : 𝒰.I₀, @Algebra.IsGeometricallyReduced R Γ(𝒰.X i, ⊤) _ _
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝒰.f i ≫ f).appTop).hom.toAlgebra := by
  rw [geometricallyReduced_iff_of_openCover_aux 𝒰 f]
  exact forall_congr' fun i ↦ isAffine_geometricallyReduced_iff_aux (𝒰.f i ≫ f)

/-- A morphism `f : X ⟶ Spec (.of R)` is geometrically reduced if and only if `X` admits an affine
open cover `𝒰` in the same universe whose chart algebras are geometrically reduced
`R`-algebras. -/
theorem geometricallyReduced_iff_exists_isAffine_openCover {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    GeometricallyReduced f ↔
      ∃ (𝒰 : Scheme.OpenCover.{u} X) (_ : ∀ i, IsAffine (𝒰.X i)),
        ∀ i : 𝒰.I₀, @Algebra.IsGeometricallyReduced R Γ(𝒰.X i, ⊤) _ _
          ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝒰.f i ≫ f).appTop).hom.toAlgebra :=
  ⟨fun hf ↦ ⟨X.affineCover, inferInstance,
      (geometricallyReduced_iff_forall_isAffine_openCover f X.affineCover).mp hf⟩,
    fun ⟨𝒰, _, h𝒰⟩ ↦
      (geometricallyReduced_iff_forall_isAffine_openCover f 𝒰).mpr h𝒰⟩

end SpecEquivalence

/-! ### Noetherian-Free Reducedness and Integrality of Fiber Products over a Field -/

section PullbackOverField

private noncomputable def pullbackCompBaseIso {C : Type*} [Category C] {X Y S T : C}
    (f : X ⟶ S) (g : Y ⟶ S) (y : T ⟶ S)
    [HasPullback f g] [HasPullback f y] [HasPullback g y]
    [HasPullback (pullback.fst f g ≫ f) y]
    [HasPullback (pullback.snd f y) (pullback.snd g y)] :
    pullback (pullback.fst f g ≫ f) y ≅ pullback (pullback.snd f y) (pullback.snd g y) where
  hom := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst f g) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans (pullback.condition (f := pullback.fst f g ≫ f) (g := y))))
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd f g) (pullback.snd _ _)
      (calc (pullback.fst (pullback.fst f g ≫ f) y ≫ pullback.snd f g) ≫ g
          _ = pullback.fst _ _ ≫ pullback.snd f g ≫ g := Category.assoc _ _ _
          _ = pullback.fst _ _ ≫ pullback.fst f g ≫ f := by
            rw [← pullback.condition (f := f) (g := g)]
          _ = pullback.snd _ _ ≫ y :=
            pullback.condition (f := pullback.fst f g ≫ f) (g := y)))
    (by simp)
  inv := pullback.lift
    (pullback.map _ _ _ _ (pullback.fst f y) (pullback.fst g y) y
      pullback.condition.symm pullback.condition.symm)
    (pullback.fst _ _ ≫ pullback.snd f y)
    (by simp [pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [pullback.condition]

/-- **Noetherian-free reducedness of fiber products over a field**: if `k` is a field,
`f : X ⟶ Spec (.of k)` is geometrically reduced, and `Y` is a reduced scheme with a morphism
`g : Y ⟶ Spec (.of k)` (with zero locally Noetherian or finiteness assumptions on `X` or `Y`),
then the fiber product `pullback f g` is a reduced scheme. -/
theorem GeometricallyReduced.isReduced_pullback_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [IsReduced Y] :
    IsReduced (pullback f g) := by
  let 𝒲 := Scheme.Pullback.openCoverOfLeftRight X.affineCover Y.affineCover f g
  have hW : ∀ ij : 𝒲.I₀, IsReduced (𝒲.X ij) := by
    rintro ⟨i, j⟩
    dsimp [𝒲]
    obtain ⟨φ, hφ⟩ :=
      Spec.map_surjective ((X.affineCover.X i).isoSpec.inv ≫ X.affineCover.f i ≫ f)
    obtain ⟨ψ, hψ⟩ :=
      Spec.map_surjective ((Y.affineCover.X j).isoSpec.inv ≫ Y.affineCover.f j ≫ g)
    let A : Type u := Γ(X.affineCover.X i, ⊤)
    let B : Type u := Γ(Y.affineCover.X j, ⊤)
    algebraize [φ.hom, ψ.hom]
    have hgr : GeometricallyReduced (Spec.map φ) := by
      rw [hφ]
      have := comp_of_isOpenImmersion_aux (X.affineCover.f i) f
      exact comp_of_isOpenImmersion_aux (X.affineCover.X i).isoSpec.inv (X.affineCover.f i ≫ f)
    have hA : Algebra.IsGeometricallyReduced k A :=
      geometricallyReduced_Spec_iff.mp hgr
    have hBScheme : IsReduced (Spec Γ(Y.affineCover.X j, ⊤)) :=
      isReduced_of_isOpenImmersion ((Y.affineCover.X j).isoSpec.inv ≫ Y.affineCover.f j)
    have hB : _root_.IsReduced B :=
      (affine_isReduced_iff Γ(Y.affineCover.X j, ⊤)).mp hBScheme
    have hAB : _root_.IsReduced (A ⊗[k] B) :=
      isReduced_tensorProduct_aux (k := k) (A := A) (B := B)
    have hSpecAB : IsReduced (Spec (.of (A ⊗[k] B))) :=
      (affine_isReduced_iff (.of (A ⊗[k] B))).mpr hAB
    have hpbSpec : IsReduced (pullback (Spec.map φ) (Spec.map ψ)) :=
      isReduced_of_isOpenImmersion (pullbackSpecIso k A B).hom
    let ePull : pullback (X.affineCover.f i ≫ f) (Y.affineCover.f j ≫ g) ≅
        pullback (Spec.map φ) (Spec.map ψ) :=
      { hom := pullback.map _ _ _ _
          (X.affineCover.X i).isoSpec.hom (Y.affineCover.X j).isoSpec.hom (𝟙 _)
          (by rw [Category.comp_id, hφ, Iso.hom_inv_id_assoc])
          (by rw [Category.comp_id, hψ, Iso.hom_inv_id_assoc])
        inv := pullback.map _ _ _ _
          (X.affineCover.X i).isoSpec.inv (Y.affineCover.X j).isoSpec.inv (𝟙 _)
          (by rw [Category.comp_id, hφ])
          (by rw [Category.comp_id, hψ])
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    exact ObjectProperty.prop_of_iso (P := (IsReduced ·)) ePull.symm hpbSpec
  exact IsReduced.of_openCover _ 𝒲

/-- Symmetric form of `AlgebraicGeometry.GeometricallyReduced.isReduced_pullback_of_field`: if `X`
is reduced and `g : Y ⟶ Spec (.of k)` is geometrically reduced over a field `k`, then
`pullback f g` is reduced, with no locally Noetherian or finiteness assumptions. -/
theorem GeometricallyReduced.isReduced_pullback_of_field' {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [GeometricallyReduced g] :
    IsReduced (pullback f g) := by
  have := GeometricallyReduced.isReduced_pullback_of_field g f
  exact isReduced_of_isOpenImmersion (pullbackSymmetry f g).hom

/-- Instance form of `GeometricallyReduced.isReduced_pullback_of_field` over `Spec (.of k)`. -/
instance (priority := low) instIsReducedPullbackOfFieldLeft {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [IsReduced Y] :
    IsReduced (pullback f g) :=
  GeometricallyReduced.isReduced_pullback_of_field f g

/-- Instance form of `GeometricallyReduced.isReduced_pullback_of_field'` over `Spec (.of k)`. -/
instance (priority := low) instIsReducedPullbackOfFieldRight {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [GeometricallyReduced g] :
    IsReduced (pullback f g) :=
  GeometricallyReduced.isReduced_pullback_of_field' f g

/-- If `f : X ⟶ Spec (.of k)` and `g : Y ⟶ Spec (.of k)` are both geometrically reduced over a
field `k`, then the composite `pullback.fst f g ≫ f` is geometrically reduced. -/
theorem GeometricallyReduced.pullback_comp_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [GeometricallyReduced g] :
    GeometricallyReduced (pullback.fst f g ≫ f) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have : IsReduced (pullback g y) :=
    pullback_of_geometrically GeometricallyReduced.geometrically_isReduced K y
  have hred : IsReduced (pullback (pullback.snd f y) (pullback.snd g y)) :=
    GeometricallyReduced.isReduced_pullback_of_field (pullback.snd f y) (pullback.snd g y)
  exact ObjectProperty.prop_of_iso (P := (IsReduced ·)) (pullbackCompBaseIso f g y).symm hred

/-- Symmetric form of `GeometricallyReduced.pullback_comp_of_field` along the second projection
`pullback.snd f g ≫ g`. -/
theorem GeometricallyReduced.pullback_snd_comp_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [GeometricallyReduced g] :
    GeometricallyReduced (pullback.snd f g ≫ g) := by
  rw [← pullback.condition]
  exact GeometricallyReduced.pullback_comp_of_field f g

private lemma geometricallyReduced_of_perfectField_aux {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsReduced X] :
    GeometricallyReduced f := by
  rw [geometricallyReduced_iff_forall_isAffine_openCover f X.affineCover]
  intro i
  let _ : Algebra k Γ(X.affineCover.X i, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X.affineCover.f i ≫ f).appTop).hom.toAlgebra
  have : IsReduced (X.affineCover.X i) := inferInstance
  exact TauCeti.instIsGeometricallyReducedOfPerfectField k Γ(X.affineCover.X i, ⊤)

/-- Over a perfect field `k`, the fiber product `pullback f g` of any two reduced `k`-schemes `X`
and `Y` is reduced, with zero locally Noetherian or finiteness assumptions. -/
theorem isReduced_pullback_of_perfectField {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [IsReduced Y] :
    IsReduced (pullback f g) := by
  have : GeometricallyReduced f := geometricallyReduced_of_perfectField_aux f
  exact GeometricallyReduced.isReduced_pullback_of_field f g

/-- Low-priority instance making `pullback f g` reduced for any two reduced schemes over a perfect
field `k`. -/
instance (priority := low) instIsReducedPullbackOfPerfectField {k : Type u} [Field k]
    [PerfectField k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [IsReduced Y] :
    IsReduced (pullback f g) :=
  isReduced_pullback_of_perfectField f g

/-- Over a perfect field `k`, the fiber product `pullback f g` of any two reduced `k`-schemes `X`
and `Y` is geometrically reduced over `Spec (.of k)`, with zero locally Noetherian or finiteness
assumptions. -/
theorem geometricallyReduced_pullback_of_perfectField {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [IsReduced Y] :
    GeometricallyReduced (pullback.fst f g ≫ f) := by
  have : GeometricallyReduced f := geometricallyReduced_of_perfectField_aux f
  have : GeometricallyReduced g := geometricallyReduced_of_perfectField_aux g
  exact GeometricallyReduced.pullback_comp_of_field f g

/-- **Noetherian-free integrality of fiber products over a field**: if `f : X ⟶ Spec (.of k)` is
geometrically integral over a field `k` and `Y` is an integral scheme with `g : Y ⟶ Spec (.of k)`
(with zero locally Noetherian or finiteness assumptions on `X` or `Y`), then `pullback f g` is an
integral scheme. -/
theorem GeometricallyIntegral.isIntegral_pullback_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyIntegral f] [IsIntegral Y] :
    IsIntegral (pullback f g) := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨inferInstance, GeometricallyReduced.isReduced_pullback_of_field f g⟩

/-- Symmetric form of `AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback_of_field`: if `X`
is integral and `g : Y ⟶ Spec (.of k)` is geometrically integral over a field `k`, then
`pullback f g` is integral, with zero locally Noetherian or finiteness assumptions. -/
theorem GeometricallyIntegral.isIntegral_pullback_of_field' {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsIntegral X] [GeometricallyIntegral g] :
    IsIntegral (pullback f g) := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨inferInstance, GeometricallyReduced.isReduced_pullback_of_field' f g⟩

/-- Instance form of `GeometricallyIntegral.isIntegral_pullback_of_field` over `Spec (.of k)`. -/
instance (priority := low) instIsIntegralPullbackOfFieldLeft {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyIntegral f] [IsIntegral Y] :
    IsIntegral (pullback f g) :=
  GeometricallyIntegral.isIntegral_pullback_of_field f g

/-- Instance form of `GeometricallyIntegral.isIntegral_pullback_of_field'` over `Spec (.of k)`. -/
instance (priority := low) instIsIntegralPullbackOfFieldRight {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsIntegral X] [GeometricallyIntegral g] :
    IsIntegral (pullback f g) :=
  GeometricallyIntegral.isIntegral_pullback_of_field' f g

/-- If `f : X ⟶ Spec (.of k)` and `g : Y ⟶ Spec (.of k)` are both geometrically integral over a
field `k`, then `pullback.fst f g ≫ f : pullback f g ⟶ Spec (.of k)` is geometrically integral,
with zero locally Noetherian or finiteness assumptions. -/
theorem GeometricallyIntegral.pullback_comp_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyIntegral f] [GeometricallyIntegral g] :
    GeometricallyIntegral (pullback.fst f g ≫ f) := by
  have : GeometricallyReduced (pullback.fst f g ≫ f) :=
    GeometricallyReduced.pullback_comp_of_field f g
  have : GeometricallyIrreducible (pullback.fst f g ≫ f) :=
    GeometricallyIrreducible.comp (pullback.fst f g) f
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- Symmetric form of `GeometricallyIntegral.pullback_comp_of_field` along the second projection
`pullback.snd f g ≫ g`. -/
theorem GeometricallyIntegral.pullback_snd_comp_of_field {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyIntegral f] [GeometricallyIntegral g] :
    GeometricallyIntegral (pullback.snd f g ≫ g) := by
  rw [← pullback.condition]
  exact GeometricallyIntegral.pullback_comp_of_field f g

end PullbackOverField

/-! ### Explicit Nontrivial Non-Noetherian and Imperfect-Field Witnesses -/

section Witnesses

/-- Over any field `k : Type u` and any index type `σ : Type u`, the polynomial spectrum
`Spec (.of (MvPolynomial σ k))` is geometrically irreducible over `Spec (.of k)`. -/
instance instGeometricallyIrreducibleSpecMvPolynomial (k : Type u) [Field k] (σ : Type u) :
    GeometricallyIrreducible (Spec.algebraMap k (MvPolynomial σ k)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr fun K _ _ ↦ ?_⟩
  let e : (MvPolynomial σ k ⊗[k] K) ≃+* MvPolynomial σ K :=
    (Algebra.TensorProduct.comm k (MvPolynomial σ k) K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv
  have : IsDomain (MvPolynomial σ k ⊗[k] K) := e.toMulEquiv.isDomain (MvPolynomial σ K)
  have : IrreducibleSpace (Spec (.of (MvPolynomial σ k ⊗[k] K))) := inferInstance
  exact (pullbackSpecIso k (MvPolynomial σ k) K).inv.homeomorph.irreducibleSpace_iff.mp this

/-- Over any field `k : Type u` and any index type `σ : Type u`, the polynomial spectrum
`Spec (.of (MvPolynomial σ k))` is geometrically integral over `Spec (.of k)`. -/
instance instGeometricallyIntegralSpecMvPolynomial (k : Type u) [Field k] (σ : Type u) :
    GeometricallyIntegral (Spec.algebraMap k (MvPolynomial σ k)) :=
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- Over any field `k : Type u`, the infinite-dimensional polynomial scheme
`Spec (.of (MvPolynomial ℕ k))` is nontrivial, witnessed by `(0)` and `ker constantCoeff`. -/
theorem nontrivial_Spec_mvPolynomial_nat (k : Type u) [Field k] :
    Nontrivial (Spec (.of (MvPolynomial ℕ k))) := by
  let p₀ : Spec (.of (MvPolynomial ℕ k)) := (⊥ : PrimeSpectrum (MvPolynomial ℕ k))
  let φ : MvPolynomial ℕ k →+* k := MvPolynomial.constantCoeff
  have hφsurj : Function.Surjective φ := fun c ↦ ⟨MvPolynomial.C c, by simp [φ]⟩
  have hker_max : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφsurj
  let p₁ : Spec (.of (MvPolynomial ℕ k)) := ⟨RingHom.ker φ, hker_max.isPrime⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hId : (⊥ : Ideal (MvPolynomial ℕ k)) = RingHom.ker φ :=
    congrArg PrimeSpectrum.asIdeal h
  have hmem : (MvPolynomial.X 0 : MvPolynomial ℕ k) ∈ RingHom.ker φ := by simp [φ]
  exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (hId.symm ▸ hmem))

/-- Over any field `k : Type u`, the infinite-dimensional polynomial scheme
`Spec (.of (MvPolynomial ℕ k))` is **not** locally Noetherian. -/
theorem not_isLocallyNoetherian_Spec_mvPolynomial_nat (k : Type u) [Field k] :
    ¬ IsLocallyNoetherian (Spec (.of (MvPolynomial ℕ k))) := by
  rw [isLocallyNoetherian_Spec, MvPolynomial.isNoetherianRing_iff]
  exact fun ⟨_, hf⟩ ↦ @not_finite _ _ hf

/-- **Non-Noetherian positive witness**: over any field `k : Type u`, let
`X = Spec (.of (MvPolynomial (ULift.{u} ℕ) k))` and
`f = Spec.algebraMap k (MvPolynomial (ULift.{u} ℕ) k)`. Then `X` is `Nontrivial` and
`¬ IsLocallyNoetherian X` (so Mathlib's `IsLocallyNoetherian` pullback instances do not apply),
while `f` is `GeometricallyIntegral` and `GeometricallyReduced` and `pullback f f` is `IsIntegral`
(hence `IsReduced`) and `GeometricallyIntegral` over `Spec (.of k)`. -/
theorem nonNoetherian_mvPolynomial_pullback_isIntegral (k : Type u) [Field k] :
    let X : Scheme.{u} := Spec (.of (MvPolynomial (ULift.{u} ℕ) k))
    let f : X ⟶ Spec (.of k) := Spec.algebraMap k (MvPolynomial (ULift.{u} ℕ) k)
    Nontrivial X ∧
      ¬ IsLocallyNoetherian X ∧
      GeometricallyIntegral f ∧
      GeometricallyReduced f ∧
      IsIntegral (pullback f f) ∧
      IsReduced (pullback f f) ∧
      GeometricallyIntegral (pullback.fst f f ≫ f) := by
  intro X f
  have hNontriv : Nontrivial X := by
    let p₀ : X := (⊥ : PrimeSpectrum (MvPolynomial (ULift.{u} ℕ) k))
    let φ : MvPolynomial (ULift.{u} ℕ) k →+* k := MvPolynomial.constantCoeff
    have hφsurj : Function.Surjective φ := fun c ↦ ⟨MvPolynomial.C c, by simp [φ]⟩
    have hker_max : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφsurj
    let p₁ : X := ⟨RingHom.ker φ, hker_max.isPrime⟩
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have hId : (⊥ : Ideal (MvPolynomial (ULift.{u} ℕ) k)) = RingHom.ker φ :=
      congrArg PrimeSpectrum.asIdeal h
    have hmem :
        (MvPolynomial.X (ULift.up 0) : MvPolynomial (ULift.{u} ℕ) k) ∈ RingHom.ker φ := by
      simp [φ]
    exact MvPolynomial.X_ne_zero (ULift.up 0) (Ideal.mem_bot.mp (hId.symm ▸ hmem))
  have hNotNoeth : ¬ IsLocallyNoetherian X := by
    rw [isLocallyNoetherian_Spec, MvPolynomial.isNoetherianRing_iff]
    exact fun ⟨_, hf⟩ ↦ @not_finite _ _ hf
  exact ⟨hNontriv, hNotNoeth, inferInstance, inferInstance,
    GeometricallyIntegral.isIntegral_pullback_of_field f f,
    GeometricallyReduced.isReduced_pullback_of_field f f,
    GeometricallyIntegral.pullback_comp_of_field f f⟩

private lemma not_isSquare_X_ratFunc_zmod_two_aux :
    ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hr)
  have hdeg := congrArg RatFunc.intDegree hr
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hr0 hr0] at hdeg
  omega

/-- **Imperfect-field negative witness**: over `k = RatFunc (ZMod 2)`, let
`p = X ^ 2 - C RatFunc.X : k[X]`, `L = AdjoinRoot p`, and `Y = Spec (.of L[X])` with structure
morphism `g = Spec.algebraMap k L[X] : Y ⟶ Spec (.of k)`. Then `Y` is `Nontrivial` and
`IsIntegral` (hence `IsReduced`), yet `¬ GeometricallyReduced g` and
`¬ IsReduced (pullback g g)`. -/
theorem imperfect_polynomial_curve_pullback_not_isReduced :
    let k := RatFunc (ZMod 2)
    let p : k[X] := Polynomial.X ^ 2 - Polynomial.C RatFunc.X
    let L := AdjoinRoot p
    let Y : Scheme.{0} := Spec (.of L[X])
    let g : Y ⟶ Spec (.of k) := Spec.algebraMap k L[X]
    Nontrivial Y ∧
      IsIntegral Y ∧
      IsReduced Y ∧
      ¬ GeometricallyReduced g ∧
      ¬ IsReduced (pullback g g) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k p L Y g
  have hchark : CharP k 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k) 2 (by decide)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hirr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hroot ↦ ?_
    · rw [hdeg]; decide
    · rw [Polynomial.IsRoot.def] at hroot
      simp only [p, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, sq] at hroot
      exact not_isSquare_X_ratFunc_zmod_two_aux ⟨r, by simpa using hroot.symm⟩
  let _ : Fact (Irreducible p) := ⟨hirr⟩
  let _ : Field L := AdjoinRoot.instField
  have hNontriv : Nontrivial Y := by
    let p₀ : Y := (⊥ : PrimeSpectrum L[X])
    let p₁ : Y := ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := L))).mpr Polynomial.prime_X⟩
    refine ⟨⟨p₀, p₁, fun h ↦ Polynomial.X_ne_zero (R := L) ?_⟩⟩
    have hId : (⊥ : Ideal L[X]) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
    exact Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self Polynomial.X)
  have hmonic : p.Monic := by
    dsimp [p]
    monicity!
  have hpb_dim : (AdjoinRoot.powerBasis hmonic.ne_zero).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, hdeg]
  let idx0 : Fin (AdjoinRoot.powerBasis hmonic.ne_zero).dim := ⟨0, by omega⟩
  let idx1 : Fin (AdjoinRoot.powerBasis hmonic.ne_zero).dim := ⟨1, by omega⟩
  let φ : L →ₗ[k] k := (AdjoinRoot.powerBasis hmonic.ne_zero).basis.coord idx1
  have hφ1 : φ 1 = 0 := by
    have hb0 : (AdjoinRoot.powerBasis hmonic.ne_zero).basis idx0 = 1 := by
      simp [idx0, AdjoinRoot.powerBasis_gen]
    rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    simp [idx0, idx1]
  have hφroot : φ (AdjoinRoot.root p) = 1 := by
    have hb1 : (AdjoinRoot.powerBasis hmonic.ne_zero).basis idx1 = AdjoinRoot.root p := by
      simp [idx1, AdjoinRoot.powerBasis_gen]
    rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let ev0 : L[X] →ₐ[k] L :=
    { Polynomial.evalRingHom 0 with
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  let π : L[X] ⊗[k] L[X] →ₐ[k] L ⊗[k] L := Algebra.TensorProduct.map ev0 ev0
  let w : L[X] ⊗[k] L[X] :=
    Polynomial.C (AdjoinRoot.root p) ⊗ₜ[k] 1 - 1 ⊗ₜ[k] Polynomial.C (AdjoinRoot.root p)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hmap := congrArg (_root_.TensorProduct.lid k L ∘ LinearMap.rTensor L φ ∘ π) hw0
    simp only [Function.comp_apply, map_zero, w, π, ev0, map_sub, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_mk, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_one,
      LinearMap.rTensor_tmul, hφroot, hφ1, _root_.TensorProduct.lid_tmul, one_smul, zero_smul,
      sub_zero] at hmap
    exact one_ne_zero hmap
  have : Nontrivial (L[X] ⊗[k] L[X]) := ⟨⟨w, 0, hw_ne⟩⟩
  have hinj_alg : Function.Injective (algebraMap k (L[X] ⊗[k] L[X])) :=
    RingHom.injective (algebraMap k (L[X] ⊗[k] L[X]))
  have hcharT : CharP (L[X] ⊗[k] L[X]) 2 := charP_of_injective_algebraMap hinj_alg 2
  have hw_sq : w ^ 2 = 0 := by
    have hroot_sq : (AdjoinRoot.root p) ^ 2 = algebraMap k L RatFunc.X := by
      have h0 := AdjoinRoot.eval₂_root p
      simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      rw [AdjoinRoot.algebraMap_eq]
      exact sub_eq_zero.mp h0
    have hC_sq : (Polynomial.C (AdjoinRoot.root p) : L[X]) ^ 2 = algebraMap k L[X] RatFunc.X := by
      rw [← map_pow, hroot_sq]
      rfl
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      hC_sq, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  have hnot_red_ring : ¬ _root_.IsReduced (L[X] ⊗[k] L[X]) := fun hr ↦
    hw_ne (hr.eq_zero w ⟨2, hw_sq⟩)
  have hnot_red_pb : ¬ IsReduced (pullback g g) := by
    intro hpb
    have hSpec : IsReduced (Spec (.of (L[X] ⊗[k] L[X]))) :=
      isReduced_of_isOpenImmersion (pullbackSpecIso k L[X] L[X]).inv
    exact hnot_red_ring ((affine_isReduced_iff (.of (L[X] ⊗[k] L[X]))).mp hSpec)
  have hnot_gr : ¬ GeometricallyReduced g := fun hgr ↦
    hnot_red_pb (@GeometricallyReduced.isReduced_pullback_of_field k _ Y Y g g hgr inferInstance)
  exact ⟨hNontriv, inferInstance, inferInstance, hnot_gr, hnot_red_pb⟩

end Witnesses

end AlgebraicGeometry
