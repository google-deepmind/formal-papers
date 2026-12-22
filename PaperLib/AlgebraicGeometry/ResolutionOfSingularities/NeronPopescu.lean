module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronCharP
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Category.AlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.RingTheory.Flat.Colimit

/-!
# Néron–Popescu General Desingularization

Proves the canonical Néron–Popescu General Desingularization theorem
(`Algebra.neronPopescu_desingularization`) under standard Lean axioms alongside its regular-map
foundations,
unit-preimage localization theorem, filtered-colimit transfer principle, corollaries, and
base-case and hypothesis-sharpness witnesses.

## Main declarations

* `TauCeti.Excellence.GeometricallyRegular.of_perfectField_isRegularRing`,
  `TauCeti.Excellence.geometricallyRegular_iff_isRegularRing`,
  `TauCeti.Excellence.RegularAlgebraMap.of_perfectField_isRegularRing`,
  `TauCeti.Excellence.regularAlgebraMap_iff_isRegularRing`: perfect-field regularity.
* `Algebra.IsLocalizationOfSmoothFiniteType`, `Algebra.HasSmoothFilteredColimit`,
  `Algebra.HasSemilocalSmoothLocalizationFilteredColimit`,
  `Algebra.HasLocalSmoothLocalizationFilteredColimit`: smooth filtered-colimit predicates.
* `Algebra.HasSmoothFilteredColimit.toSemilocalSmoothLocalization`, `.toLocalSmoothLocalization`,
  `.flat`, `.isReduced`, `.exists_smooth_factorization_of_finitePresentation`, `.injective_app`,
  `.surjective_app`, `.bijective_app`,
  `Algebra.HasSemilocalSmoothLocalizationFilteredColimit.injective_app`, `.surjective_app`,
  `.bijective_app`: proved under standard Lean axioms, localization, obstructions, factorization,
  and transfer.
* `Algebra.neronPopescu_desingularization`: Néron–Popescu general desingularization theorem
  (Popescu 1985/1986; Swan 1998; Spivakovsky 1999; Stacks Project, Tag 07GC).
* `Algebra.hasSmoothFilteredColimit_of_perfectField_isRegularRing`,
  `Algebra.hasSemilocalSmoothLocalizationFilteredColimit_of_regularAlgebraMap`,
  `Algebra.hasSemilocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing`,
  `Algebra.hasLocalSmoothLocalizationFilteredColimit_of_regularAlgebraMap`,
  `Algebra.hasLocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing`,
  `Algebra.exists_smooth_factorization_of_finitePresentation`,
  `Algebra.injective_app_of_regularAlgebraMap_of_preservesFilteredColimits`,
  `Algebra.surjective_app_of_regularAlgebraMap_of_preservesFilteredColimits`,
  `Algebra.bijective_app_of_regularAlgebraMap_of_preservesFilteredColimits`,
  `Algebra.injective_app_of_perfectField_isRegularRing_semilocal`,
  `Algebra.surjective_app_of_perfectField_isRegularRing_semilocal`,
  `Algebra.bijective_app_of_perfectField_isRegularRing_semilocal`: consequences in Lean with
  standard axioms.
* `Algebra.isLocalizationOfSmoothFiniteType_rat`,
  `Algebra.not_isLocalizationOfSmoothFiniteType_zmod_two`,
  `Algebra.hasSmoothFilteredColimit_polynomial_rat`,
  `Algebra.hasSmoothFilteredColimit_polynomial_int`,
  `Algebra.hasLocalSmoothLocalizationFilteredColimit_rat`,
  `Algebra.not_hasSmoothFilteredColimit_zmod_two`,
  `Algebra.not_hasSmoothFilteredColimit_trivSqZeroExt`: proved under standard Lean axioms,
  base-case and sharpness witnesses.
-/

public section

/-! ### 1. standard Lean axioms Regular-Map Foundations over Perfect Fields -/

section PerfectFieldRegularity

universe u v

open scoped TensorProduct

namespace TauCeti.Excellence

/-- Over a perfect field `k`, every regular Noetherian `k`-algebra `B` is geometrically regular
over `k`: every finite purely inseparable extension `L / k` is also separable, hence isomorphic to
`k`. -/
theorem GeometricallyRegular.of_perfectField_isRegularRing {k : Type u} {B : Type v}
    [Field k] [PerfectField k] [CommRing B] [Algebra k B] [IsRegularRing B] :
    GeometricallyRegular k B where
  isNoetherianRing := inferInstance
  isRegularRing_tensorProduct L _ _ _ _ := by
    have : Algebra.IsAlgebraic k L := .of_finite k L
    have : Algebra.IsSeparable k L := inferInstance
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k L)
    exact .of_ringEquiv ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k B)).symm.toRingEquiv

/-- Over a perfect field `k`, a `k`-algebra `B` is geometrically regular iff `B` is a regular
Noetherian ring. -/
theorem geometricallyRegular_iff_isRegularRing (k : Type u) (B : Type v) [Field k] [PerfectField k]
    [CommRing B] [Algebra k B] : GeometricallyRegular k B ↔ IsRegularRing B :=
  ⟨fun _ ↦ GeometricallyRegular.isRegularRing k, fun _ ↦ .of_perfectField_isRegularRing⟩

/-- Over a perfect field `k`, every regular Noetherian `k`-algebra `B` has a regular structure
homomorphism `k → B`. -/
theorem RegularAlgebraMap.of_perfectField_isRegularRing {k : Type u} {B : Type v}
    [Field k] [PerfectField k] [CommRing B] [Algebra k B] [IsRegularRing B] :
    RegularAlgebraMap k B :=
  (regularAlgebraMap_iff_geometricallyRegular k B).mpr .of_perfectField_isRegularRing

/-- Over a perfect field `k`, a `k`-algebra `B` has a regular structure homomorphism iff `B` is a
regular Noetherian ring. -/
theorem regularAlgebraMap_iff_isRegularRing (k : Type u) (B : Type v) [Field k] [PerfectField k]
    [CommRing B] [Algebra k B] : RegularAlgebraMap k B ↔ IsRegularRing B :=
  (regularAlgebraMap_iff_geometricallyRegular k B).trans
    (geometricallyRegular_iff_isRegularRing k B)

end TauCeti.Excellence

end PerfectFieldRegularity

/-! ### 2. standard Lean axioms Smooth Filtered-Colimit Predicates -/

section SmoothFilteredPredicates

universe u

open CategoryTheory Limits

namespace Algebra

section PredicateDefs

variable (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]

/-- A commutative `A`-algebra `R` is a localization of a smooth finite-type `A`-algebra if there
exist a smooth `A`-algebra `B` and a submonoid `S ⊆ B` presenting `R` as `S⁻¹ B` over `A`. -/
@[expose]
def IsLocalizationOfSmoothFiniteType : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra B R) (_ : IsScalarTower A B R)
    (S : Submonoid B), Algebra.Smooth A B ∧ IsLocalization S R

/-- Definitional equality unfolding `IsLocalizationOfSmoothFiniteType A R`. -/
theorem isLocalizationOfSmoothFiniteType_def :
    IsLocalizationOfSmoothFiniteType A R =
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra B R) (_ : IsScalarTower A B R)
        (S : Submonoid B), Algebra.Smooth A B ∧ IsLocalization S R := rfl

/-- Characterization of `IsLocalizationOfSmoothFiniteType A R` as the existence of a smooth
`A`-algebra `B` and submonoid `S ⊆ B` presenting `R` as `S⁻¹ B` over `A`. -/
@[grind =]
theorem isLocalizationOfSmoothFiniteType_iff :
    IsLocalizationOfSmoothFiniteType A R ↔
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra B R) (_ : IsScalarTower A B R)
        (S : Submonoid B), Algebra.Smooth A B ∧ IsLocalization S R := Iff.rfl

/-- A commutative `A`-algebra `R` admits a smooth filtered colimit presentation if `R` is the vertex
of a colimit cocone of a small filtered diagram of smooth finite-type `A`-algebras in
`CommAlgCat A`. -/
@[expose]
def HasSmoothFilteredColimit : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
    (c : Limits.Cocone D) (_ : Limits.IsColimit c),
    c.pt = CommAlgCat.of A R ∧ ∀ i : I, Algebra.Smooth A (D.obj i)

/-- Definitional equality unfolding `HasSmoothFilteredColimit A R`. -/
theorem hasSmoothFilteredColimit_def :
    HasSmoothFilteredColimit A R =
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧ ∀ i : I, Algebra.Smooth A (D.obj i) := rfl

/-- Characterization of `HasSmoothFilteredColimit A R` as a small filtered colimit cocone of smooth
finite-type `A`-algebras with apex `CommAlgCat.of A R`. -/
@[grind =]
theorem hasSmoothFilteredColimit_iff :
    HasSmoothFilteredColimit A R ↔
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧ ∀ i : I, Algebra.Smooth A (D.obj i) := Iff.rfl

/-- A commutative `A`-algebra `R` admits a semilocal smooth-localization filtered colimit
presentation if `R` is the colimit of a small filtered diagram of semilocal localizations of smooth
finite-type `A`-algebras. -/
@[expose]
def HasSemilocalSmoothLocalizationFilteredColimit : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
    (c : Limits.Cocone D) (_ : Limits.IsColimit c),
    c.pt = CommAlgCat.of A R ∧
      ∀ i : I, Finite (MaximalSpectrum (D.obj i)) ∧
        Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i)

/-- Definitional equality unfolding `HasSemilocalSmoothLocalizationFilteredColimit A R`. -/
theorem hasSemilocalSmoothLocalizationFilteredColimit_def :
    HasSemilocalSmoothLocalizationFilteredColimit A R =
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧
          ∀ i : I, Finite (MaximalSpectrum (D.obj i)) ∧
            Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i) := rfl

/-- Characterization of `HasSemilocalSmoothLocalizationFilteredColimit A R` as a small filtered
colimit cocone of semilocal localizations of smooth finite-type `A`-algebras with apex
`CommAlgCat.of A R`. -/
@[grind =]
theorem hasSemilocalSmoothLocalizationFilteredColimit_iff :
    HasSemilocalSmoothLocalizationFilteredColimit A R ↔
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧
          ∀ i : I, Finite (MaximalSpectrum (D.obj i)) ∧
            Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i) := Iff.rfl

/-- A commutative `A`-algebra `R` admits a local smooth-localization filtered colimit presentation
if `R` is the colimit of a small filtered diagram of local localizations of smooth finite-type
`A`-algebras whose colimit legs `D.obj i → R` are local homomorphisms. -/
@[expose]
def HasLocalSmoothLocalizationFilteredColimit : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
    (c : Limits.Cocone D) (_ : Limits.IsColimit c),
    c.pt = CommAlgCat.of A R ∧
      ∀ i : I, IsLocalRing (D.obj i) ∧
        Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i) ∧ IsLocalHom (c.ι.app i).hom

/-- Definitional equality unfolding `HasLocalSmoothLocalizationFilteredColimit A R`. -/
theorem hasLocalSmoothLocalizationFilteredColimit_def :
    HasLocalSmoothLocalizationFilteredColimit A R =
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧
          ∀ i : I, IsLocalRing (D.obj i) ∧
            Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i) ∧ IsLocalHom (c.ι.app i).hom :=
  rfl

/-- Characterization of `HasLocalSmoothLocalizationFilteredColimit A R` as a small filtered colimit
cocone of local localizations of smooth finite-type `A`-algebras with local colimit legs and apex
`CommAlgCat.of A R`. -/
@[grind =]
theorem hasLocalSmoothLocalizationFilteredColimit_iff :
    HasLocalSmoothLocalizationFilteredColimit A R ↔
      ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
        (c : Limits.Cocone D) (_ : Limits.IsColimit c),
        c.pt = CommAlgCat.of A R ∧
          ∀ i : I, IsLocalRing (D.obj i) ∧
            Algebra.IsLocalizationOfSmoothFiniteType A (D.obj i) ∧ IsLocalHom (c.ι.app i).hom :=
  Iff.rfl

end PredicateDefs

namespace IsLocalizationOfSmoothFiniteType

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- Every localization `R` of a smooth `A`-algebra `B` at `S ⊆ B` satisfies
`IsLocalizationOfSmoothFiniteType A R`. -/
theorem of_isLocalization {B : Type u} [CommRing B] [Algebra A B] [Algebra B R]
    [IsScalarTower A B R] (S : Submonoid B) [Algebra.Smooth A B] [IsLocalization S R] :
    IsLocalizationOfSmoothFiniteType A R :=
  ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, S, inferInstance, inferInstance⟩

/-- Every smooth `A`-algebra is a localization of a smooth finite-type `A`-algebra (at `Rˣ`). -/
@[simp]
theorem of_smooth [Algebra.Smooth A R] : IsLocalizationOfSmoothFiniteType A R := by
  have : IsLocalization (IsUnit.submonoid R) R :=
    .of_le_isUnit_of_bijective Algebra.algebraMapSubmonoid_isUnit_le Function.bijective_id
  exact of_isLocalization (B := R) (IsUnit.submonoid R)

/-- `IsLocalizationOfSmoothFiniteType` transfers across `A`-algebra isomorphisms. -/
theorem of_algEquiv {R' : Type u} [CommRing R'] [Algebra A R'] (e : R ≃ₐ[A] R')
    (h : IsLocalizationOfSmoothFiniteType A R) : IsLocalizationOfSmoothFiniteType A R' := by
  obtain ⟨B, _, _, _, _, S, hsm, hloc⟩ := h
  let : Algebra B R' := (e.toRingHom.comp (algebraMap B R)).toAlgebra
  have : IsScalarTower A B R' := .of_algebraMap_eq fun a ↦ by
    change algebraMap A R' a = e (algebraMap B R (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B R a, e.commutes]
  let eB : R ≃ₐ[B] R' := AlgEquiv.ofCommutes e.toRingEquiv fun _ ↦ rfl
  have : IsLocalization S R' := IsLocalization.isLocalization_of_algEquiv S eB
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, S, hsm, inferInstance⟩

/-- Every localization of a smooth finite-type `A`-algebra is essentially of finite type over
`A`. -/
theorem essFiniteType (h : IsLocalizationOfSmoothFiniteType A R) : Algebra.EssFiniteType A R := by
  obtain ⟨B, _, _, _, _, S, _, _⟩ := h
  have : Algebra.EssFiniteType B R := Algebra.EssFiniteType.of_isLocalization R S
  exact Algebra.EssFiniteType.comp A B R

/-- Every localization of a smooth finite-type `A`-algebra is formally smooth over `A`. -/
theorem formallySmooth (h : IsLocalizationOfSmoothFiniteType A R) : Algebra.FormallySmooth A R := by
  obtain ⟨B, _, _, _, _, S, _, _⟩ := h
  have : Algebra.FormallySmooth B R := Algebra.FormallySmooth.of_isLocalization S
  exact Algebra.FormallySmooth.comp A B R

/-- Every localization of a smooth finite-type `A`-algebra is flat over `A`. -/
theorem flat (h : IsLocalizationOfSmoothFiniteType A R) : Module.Flat A R := by
  obtain ⟨B, _, _, _, _, S, _, _⟩ := h
  have : Module.Flat B R := IsLocalization.flat R S
  exact Module.Flat.trans A B R

/-- Over a regular Noetherian ring `A`, every localization of a smooth finite-type `A`-algebra is a
regular Noetherian ring. -/
theorem isRegularRing_of_isRegularRing [IsRegularRing A]
    (h : IsLocalizationOfSmoothFiniteType A R) : IsRegularRing R := by
  obtain ⟨B, _, _, _, _, S, _, _⟩ := h
  have : IsRegularRing B := TauCeti.IsRegularRing.of_smooth (R := A)
  exact TauCeti.IsRegularRing.of_isLocalization (R := B) S R

end IsLocalizationOfSmoothFiniteType

private lemma isFiltered_discrete_punit : IsFiltered (Discrete PUnit.{u + 1}) where
  cocone_objs _ _ := ⟨⟨PUnit.unit⟩, Discrete.eqToHom (Subsingleton.elim _ _),
    Discrete.eqToHom (Subsingleton.elim _ _), trivial⟩
  cocone_maps {_ _} _ _ := ⟨⟨PUnit.unit⟩, Discrete.eqToHom (Subsingleton.elim _ _),
    Subsingleton.elim _ _⟩
  nonempty := ⟨⟨PUnit.unit⟩⟩

section ConstAndTransfer

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

variable (A R) in
private def constPUnitCocone :
    Cocone ((Functor.const (Discrete PUnit.{u + 1})).obj (CommAlgCat.of A R)) where
  pt := CommAlgCat.of A R
  ι := { app := fun _ ↦ 𝟙 (CommAlgCat.of A R), naturality := fun _ _ _ ↦ by simp }

variable (A R) in
private def isColimit_constPUnitCocone : IsColimit (constPUnitCocone A R) where
  desc s := s.ι.app ⟨PUnit.unit⟩
  fac s j := by rcases j with ⟨⟨⟩⟩; simp [constPUnitCocone]
  uniq s m hm := by rw [← Category.id_comp m]; exact hm ⟨PUnit.unit⟩

/-- Every smooth `A`-algebra admits a smooth filtered colimit presentation over `A`. -/
@[simp]
theorem HasSmoothFilteredColimit.of_smooth [Algebra.Smooth A R] : HasSmoothFilteredColimit A R :=
  ⟨Discrete PUnit.{u + 1}, inferInstance, isFiltered_discrete_punit,
    (Functor.const _).obj (CommAlgCat.of A R), constPUnitCocone A R,
    isColimit_constPUnitCocone A R, rfl, fun _ ↦ inferInstanceAs (Algebra.Smooth A R)⟩

/-- `HasSmoothFilteredColimit` transfers across `A`-algebra isomorphisms. -/
theorem HasSmoothFilteredColimit.of_algEquiv {R' : Type u} [CommRing R'] [Algebra A R']
    (e : R ≃ₐ[A] R') (h : HasSmoothFilteredColimit A R) : HasSmoothFilteredColimit A R' := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let iso : c.pt ≅ CommAlgCat.of A R' := eqToIso hpt ≪≫ CommAlgCat.isoMk e
  exact ⟨I, inferInstance, inferInstance, D, c.extend iso.hom, IsColimit.extendIso iso.hom hc,
    rfl, hsm⟩

/-- Every semilocal localization of a smooth finite-type `A`-algebra admits a semilocal
smooth-localization filtered colimit presentation over `A`. -/
theorem HasSemilocalSmoothLocalizationFilteredColimit.of_isLocalizationOfSmoothFiniteType
    [Finite (MaximalSpectrum R)] (h : IsLocalizationOfSmoothFiniteType A R) :
    HasSemilocalSmoothLocalizationFilteredColimit A R :=
  ⟨Discrete PUnit.{u + 1}, inferInstance, isFiltered_discrete_punit,
    (Functor.const _).obj (CommAlgCat.of A R), constPUnitCocone A R,
    isColimit_constPUnitCocone A R, rfl,
    fun _ ↦ ⟨inferInstanceAs (Finite (MaximalSpectrum R)), h⟩⟩

/-- Every smooth semilocal `A`-algebra admits a semilocal smooth-localization presentation. -/
@[simp]
theorem HasSemilocalSmoothLocalizationFilteredColimit.of_smooth [Algebra.Smooth A R]
    [Finite (MaximalSpectrum R)] : HasSemilocalSmoothLocalizationFilteredColimit A R :=
  .of_isLocalizationOfSmoothFiniteType .of_smooth

/-- Every local localization of a smooth finite-type `A`-algebra admits a local smooth-localization
filtered colimit presentation over `A`. -/
theorem HasLocalSmoothLocalizationFilteredColimit.of_isLocalizationOfSmoothFiniteType
    [IsLocalRing R] (h : IsLocalizationOfSmoothFiniteType A R) :
    HasLocalSmoothLocalizationFilteredColimit A R :=
  ⟨Discrete PUnit.{u + 1}, inferInstance, isFiltered_discrete_punit,
    (Functor.const _).obj (CommAlgCat.of A R), constPUnitCocone A R,
    isColimit_constPUnitCocone A R, rfl,
    fun _ ↦ ⟨inferInstanceAs (IsLocalRing R), h, ⟨fun _ ha ↦ ha⟩⟩⟩

/-- Every smooth local `A`-algebra admits a local smooth-localization presentation. -/
@[simp]
theorem HasLocalSmoothLocalizationFilteredColimit.of_smooth [Algebra.Smooth A R] [IsLocalRing R] :
    HasLocalSmoothLocalizationFilteredColimit A R :=
  .of_isLocalizationOfSmoothFiniteType .of_smooth

/-- Every local smooth-localization filtered colimit presentation is in particular semilocal. -/
theorem HasLocalSmoothLocalizationFilteredColimit.toSemilocal
    (h : HasLocalSmoothLocalizationFilteredColimit A R) :
    HasSemilocalSmoothLocalizationFilteredColimit A R := by
  obtain ⟨I, _, _, D, c, hc, hpt, hloc⟩ := h
  refine ⟨I, inferInstance, inferInstance, D, c, hc, hpt, fun i ↦ ?_⟩
  have : IsLocalRing (D.obj i) := (hloc i).1
  exact ⟨inferInstance, (hloc i).2.1⟩

end ConstAndTransfer

/-! ### 3. standard Lean axioms Unit-Preimage Localization, Filtered-Colimit Transfer &
Obstructions -/

section UnitPreimageAndTransfer

universe v

open ConcreteCategory

section UnitPreimageHelpers

variable {A : Type u} [CommRing A] {I : Type u} [SmallCategory I] {D : I ⥤ CommAlgCat.{u} A}

private noncomputable def unitPreimageSubmonoid (c : Cocone D) (i : I) : Submonoid (D.obj i) :=
  (IsUnit.submonoid c.pt).comap (c.ι.app i).hom.toMonoidHom

private lemma map_mem_unitPreimageSubmonoid (c : Cocone D) {i j : I} (f : i ⟶ j) {b : D.obj i}
    (hb : b ∈ unitPreimageSubmonoid c i) : (D.map f).hom b ∈ unitPreimageSubmonoid c j := by
  change IsUnit ((c.ι.app j).hom ((D.map f).hom b))
  have hw : (c.ι.app j).hom ((D.map f).hom b) = (c.ι.app i).hom b := congr_hom (c.w f) b
  rw [hw]; exact hb

private noncomputable def localizedMap (c : Cocone D) {i j : I} (f : i ⟶ j) :
    Localization (unitPreimageSubmonoid c i) →ₐ[A] Localization (unitPreimageSubmonoid c j) :=
  IsLocalization.liftAlgHom (M := unitPreimageSubmonoid c i)
    (S := Localization (unitPreimageSubmonoid c i))
    (f := (IsScalarTower.toAlgHom A (D.obj j)
      (Localization (unitPreimageSubmonoid c j))).comp (D.map f).hom)
    fun y ↦ IsLocalization.map_units (Localization (unitPreimageSubmonoid c j))
      ⟨(D.map f).hom y.val, map_mem_unitPreimageSubmonoid c f y.property⟩

private lemma localizedMap_algebraMap (c : Cocone D) {i j : I} (f : i ⟶ j) (b : D.obj i) :
    localizedMap c f (algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b) =
      algebraMap (D.obj j) (Localization (unitPreimageSubmonoid c j)) ((D.map f).hom b) :=
  IsLocalization.lift_eq _ b

private lemma localizedMap_mk' (c : Cocone D) {i j : I} (f : i ⟶ j) (b : D.obj i)
    (s : unitPreimageSubmonoid c i) :
    localizedMap c f (IsLocalization.mk' (Localization (unitPreimageSubmonoid c i)) b s) =
      IsLocalization.mk' (Localization (unitPreimageSubmonoid c j)) ((D.map f).hom b)
        ⟨(D.map f).hom s.val, map_mem_unitPreimageSubmonoid c f s.property⟩ := by
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr; dsimp only
  rw [← localizedMap_algebraMap c f s.val, ← map_mul, IsLocalization.mk'_spec,
    localizedMap_algebraMap]

private lemma localizedHom_ext (c : Cocone D) (i : I) {T : CommAlgCat.{u} A}
    {φ ψ : CommAlgCat.of A (Localization (unitPreimageSubmonoid c i)) ⟶ T}
    (h : ∀ b : D.obj i,
      φ.hom (algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b) =
        ψ.hom (algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b)) : φ = ψ := by
  apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (S := Localization (unitPreimageSubmonoid c i))
    (unitPreimageSubmonoid c i) ?_
  ext b; exact h b

private noncomputable def localizedDiagram (c : Cocone D) : I ⥤ CommAlgCat.{u} A where
  obj i := CommAlgCat.of A (Localization (unitPreimageSubmonoid c i))
  map f := CommAlgCat.ofHom (localizedMap c f)
  map_id i := localizedHom_ext c i fun b ↦ by
    change localizedMap c (𝟙 i) (algebraMap (D.obj i) _ b) = algebraMap (D.obj i) _ b
    rw [localizedMap_algebraMap]; simp
  map_comp {i j k} f g := localizedHom_ext c i fun b ↦ by
    change localizedMap c (f ≫ g) (algebraMap (D.obj i) _ b) =
      localizedMap c g (localizedMap c f (algebraMap (D.obj i) _ b))
    rw [localizedMap_algebraMap, localizedMap_algebraMap, localizedMap_algebraMap]; simp

private noncomputable def localizedLeg (c : Cocone D) (i : I) :
    Localization (unitPreimageSubmonoid c i) →ₐ[A] c.pt :=
  IsLocalization.liftAlgHom (M := unitPreimageSubmonoid c i)
    (S := Localization (unitPreimageSubmonoid c i)) (f := (c.ι.app i).hom) fun y ↦ y.property

private lemma localizedLeg_algebraMap (c : Cocone D) (i : I) (b : D.obj i) :
    localizedLeg c i (algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b) =
      (c.ι.app i).hom b :=
  IsLocalization.lift_eq _ b

private noncomputable def localizedCocone (c : Cocone D) : Cocone (localizedDiagram c) where
  pt := c.pt
  ι :=
    { app := fun i ↦ CommAlgCat.ofHom (localizedLeg c i)
      naturality := fun i j f ↦ localizedHom_ext c i fun b ↦ by
        change localizedLeg c j (localizedMap c f (algebraMap (D.obj i) _ b)) =
          localizedLeg c i (algebraMap (D.obj i) _ b)
        rw [localizedMap_algebraMap, localizedLeg_algebraMap, localizedLeg_algebraMap]
        exact congr_hom (c.w f) b }

private lemma isLocalHom_localizedLeg (c : Cocone D) (i : I) : IsLocalHom (localizedLeg c i) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (unitPreimageSubmonoid c i) x
  have hmk : algebraMap (D.obj i) _ s.val *
      IsLocalization.mk' (Localization (unitPreimageSubmonoid c i)) b s =
      algebraMap (D.obj i) _ b := IsLocalization.mk'_spec' _ b s
  have hψ := congrArg (localizedLeg c i) hmk
  rw [map_mul, localizedLeg_algebraMap, localizedLeg_algebraMap] at hψ
  have hub : b ∈ unitPreimageSubmonoid c i :=
      show IsUnit ((c.ι.app i).hom b) from hψ ▸ s.property.mul hx
  have hunit_b : IsUnit (algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b) :=
    IsLocalization.map_units (Localization (unitPreimageSubmonoid c i)) ⟨b, hub⟩
  exact isUnit_of_mul_isUnit_right (hmk.symm ▸ hunit_b)

private noncomputable def isColimit_localizedCocone [IsFiltered I] (c : Cocone D)
    (hc : IsColimit c) : IsColimit (localizedCocone c) := by
  have : ReflectsColimitsOfShape I (forget (CommAlgCat.{u} A)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget (CommAlgCat.{u} A))
    (Types.FilteredColimit.isColimitOf' _
      ((forget (CommAlgCat.{u} A)).mapCocone (localizedCocone c)) ?_ ?_)
  · intro r
    obtain ⟨i, b, rfl⟩ := Concrete.isColimit_exists_rep D hc r
    exact ⟨i, algebraMap (D.obj i) (Localization (unitPreimageSubmonoid c i)) b,
      (localizedLeg_algebraMap c i b).symm⟩
  · intro i (x : Localization (unitPreimageSubmonoid c i))
      (y : Localization (unitPreimageSubmonoid c i)) hxy
    obtain ⟨⟨b₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (unitPreimageSubmonoid c i) x
    obtain ⟨⟨b₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (unitPreimageSubmonoid c i) y
    have hR₁ := congrArg (localizedLeg c i) (IsLocalization.mk'_spec'
      (Localization (unitPreimageSubmonoid c i)) b₁ s₁)
    have hR₂ := congrArg (localizedLeg c i) (IsLocalization.mk'_spec'
      (Localization (unitPreimageSubmonoid c i)) b₂ s₂)
    rw [map_mul, localizedLeg_algebraMap, localizedLeg_algebraMap] at hR₁ hR₂
    have hcross : (c.ι.app i).hom (b₁ * s₂.val) = (c.ι.app i).hom (b₂ * s₁.val) := by
      rw [map_mul, map_mul, ← hR₁, ← hR₂]
      change localizedLeg c i _ = localizedLeg c i _ at hxy; rw [hxy]; ring
    obtain ⟨j, f, hfj⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff'
        (isColimitOfPreserves (forget (CommAlgCat.{u} A)) hc) (b₁ * s₂.val) (b₂ * s₁.val)).mp hcross
    refine ⟨j, f, ?_⟩
    change localizedMap c f _ = localizedMap c f _
    rw [localizedMap_mk', localizedMap_mk', IsLocalization.mk'_eq_iff_eq]; dsimp only
    rw [← map_mul, ← map_mul, mul_comm s₂.val b₁]
    change (D.map f).hom (b₁ * s₂.val) = (D.map f).hom (b₂ * s₁.val) at hfj
    rw [hfj, mul_comm b₂ s₁.val]

private lemma finite_maximalSpectrum_localization_unitPreimage (c : Cocone D)
    [Finite (MaximalSpectrum c.pt)] (i : I) :
    Finite (MaximalSpectrum (Localization (unitPreimageSubmonoid c i))) := by
  let S := unitPreimageSubmonoid c i
  let φ : D.obj i →+* c.pt := (c.ι.app i).hom.toRingHom
  let g : Ideal c.pt → Ideal (Localization S) := fun m ↦
    (m.comap φ).map (algebraMap (D.obj i) (Localization S))
  have hfinR : ({m : Ideal c.pt | m.IsMaximal}).Finite := by
    rw [← MaximalSpectrum.range_asIdeal]; exact Set.finite_range MaximalSpectrum.asIdeal
  have hsub_fin : ({M : Ideal (Localization S) | M.IsMaximal}).Finite := by
    refine (hfinR.image g).subset fun M hM ↦ ?_
    let q : Ideal (D.obj i) := M.comap (algebraMap (D.obj i) (Localization S))
    have hdisj : Disjoint (S : Set (D.obj i)) (q : Set (D.obj i)) :=
      Set.disjoint_left.mpr fun s hs hsq ↦
        hM.ne_top (Ideal.eq_top_of_isUnit_mem M hsq
          (IsLocalization.map_units (Localization S) ⟨s, hs⟩))
    have hsub : (q : Set (D.obj i)) ⊆
        ⋃ m ∈ {m : Ideal c.pt | m.IsMaximal}, ((m.comap φ) : Set (D.obj i)) := by
      intro b hbq
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(c.ι.app i).hom b})
        (Ideal.span_singleton_ne_top (Set.disjoint_right.mp hdisj hbq))
      exact Set.mem_biUnion hm (hle (Ideal.mem_span_singleton_self _))
    obtain ⟨m₀, -, -⟩ := Set.mem_iUnion₂.mp (hsub q.zero_mem)
    obtain ⟨m, hm, hqm⟩ := (Ideal.subset_union_prime_finite hfinR m₀ m₀
      (fun m hm _ _ ↦ hm.isPrime.comap φ)).mp hsub
    have hm_disj : Disjoint (S : Set (D.obj i)) ((m.comap φ) : Set (D.obj i)) :=
      Set.disjoint_left.mpr fun s hs hsm ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m hsm hs)
    have hmap_prime : (g m).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint S (Localization S) (m.comap φ)
        (hm.isPrime.comap φ) hm_disj
    have hM_le : M ≤ g m := by
      rw [← IsLocalization.map_under S (Localization S) M]; exact Ideal.map_mono hqm
    exact ⟨m, hm, (hM.eq_of_le hmap_prime.ne_top hM_le).symm⟩
  have : Finite {M : Ideal (Localization S) // M.IsMaximal} := hsub_fin.to_subtype
  exact Finite.of_equiv _ (MaximalSpectrum.equivSubtype (Localization S)).symm

private lemma isLocalRing_localization_unitPreimage (c : Cocone D) [IsLocalRing c.pt] (i : I) :
    IsLocalRing (Localization (unitPreimageSubmonoid c i)) := by
  let p : Ideal (D.obj i) := (IsLocalRing.maximalIdeal c.pt).comap (c.ι.app i).hom.toRingHom
  have hp : p.IsPrime := (IsLocalRing.maximalIdeal.isMaximal c.pt).isPrime.comap _
  have hS : unitPreimageSubmonoid c i = p.primeCompl := by
    ext b; exact IsLocalRing.notMem_maximalIdeal.symm
  have hloc : IsLocalization.AtPrime (Localization (unitPreimageSubmonoid c i)) p := by
    rw [IsLocalization.AtPrime, ← hS]; infer_instance
  exact @IsLocalization.AtPrime.isLocalRing (D.obj i) _
    (Localization (unitPreimageSubmonoid c i)) _ _ p hp hloc

end UnitPreimageHelpers

section SmoothProperties

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- **Unit-Preimage Localization (Semilocal Case)**: localizing any smooth filtered colimit
presentation of a semilocal `A`-algebra `R` at `S_i = φ_i⁻¹(Rˣ)` produces a semilocal
smooth-localization filtered colimit presentation of `R`. -/
theorem HasSmoothFilteredColimit.toSemilocalSmoothLocalization [Finite (MaximalSpectrum R)]
    (h : HasSmoothFilteredColimit A R) : HasSemilocalSmoothLocalizationFilteredColimit A R := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let c' : Cocone D := c.extend (eqToHom hpt)
  have hc' : IsColimit c' := IsColimit.extendIso (eqToHom hpt) hc
  have : Finite (MaximalSpectrum c'.pt) := inferInstanceAs (Finite (MaximalSpectrum R))
  refine ⟨I, inferInstance, inferInstance, localizedDiagram c', localizedCocone c',
    isColimit_localizedCocone c' hc', rfl, fun i ↦ ?_⟩
  have : Algebra.Smooth A (D.obj i) := hsm i
  exact ⟨finite_maximalSpectrum_localization_unitPreimage c' i,
    show IsLocalizationOfSmoothFiniteType A (Localization (unitPreimageSubmonoid c' i)) from
      .of_isLocalization (B := D.obj i) (unitPreimageSubmonoid c' i)⟩

/-- **Unit-Preimage Localization (Local Case)**: localizing any smooth filtered colimit presentation
of a local `A`-algebra `R` at `S_i = φ_i⁻¹(Rˣ) = D(i) \ φ_i⁻¹(𝔪_R)` produces a local
smooth-localization filtered colimit presentation of `R` with local colimit homomorphisms. -/
theorem HasSmoothFilteredColimit.toLocalSmoothLocalization [IsLocalRing R]
    (h : HasSmoothFilteredColimit A R) : HasLocalSmoothLocalizationFilteredColimit A R := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let c' : Cocone D := c.extend (eqToHom hpt)
  have hc' : IsColimit c' := IsColimit.extendIso (eqToHom hpt) hc
  have : IsLocalRing c'.pt := inferInstanceAs (IsLocalRing R)
  refine ⟨I, inferInstance, inferInstance, localizedDiagram c', localizedCocone c',
    isColimit_localizedCocone c' hc', rfl, fun i ↦ ?_⟩
  have : Algebra.Smooth A (D.obj i) := hsm i
  exact ⟨isLocalRing_localization_unitPreimage c' i,
    show IsLocalizationOfSmoothFiniteType A (Localization (unitPreimageSubmonoid c' i)) from
      .of_isLocalization (B := D.obj i) (unitPreimageSubmonoid c' i),
    isLocalHom_localizedLeg c' i⟩

/-- Every `A`-algebra admitting a smooth filtered colimit presentation over `A` is flat over `A`. -/
theorem HasSmoothFilteredColimit.flat (h : HasSmoothFilteredColimit A R) : Module.Flat A R := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let c' : Cocone D := c.extend (eqToHom hpt)
  have hc' : IsColimit c' := IsColimit.extendIso (eqToHom hpt) hc
  let G := forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)
  have (i : I) : Module.Flat A ((D ⋙ G).obj i) := by
    have : Algebra.Smooth A (D.obj i) := hsm i
    exact inferInstanceAs (Module.Flat A (D.obj i))
  exact Module.Flat.of_isColimit (isColimitOfPreserves G hc')

/-- Over a regular Noetherian ring `A` (in particular, any field `k`), every `A`-algebra admitting a
smooth filtered colimit presentation is reduced. -/
theorem HasSmoothFilteredColimit.isReduced [IsRegularRing A] (h : HasSmoothFilteredColimit A R) :
    IsReduced R := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let c' : Cocone D := c.extend (eqToHom hpt)
  have hc' : IsColimit c' := IsColimit.extendIso (eqToHom hpt) hc
  refine ⟨fun r ⟨n, hrn⟩ ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep D hc' r
  have h0 : (c'.ι.app i).hom (x ^ n) = (c'.ι.app i).hom 0 := by rw [map_pow, map_zero]; exact hrn
  obtain ⟨j, f, hfj⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget (CommAlgCat.{u} A)) hc') (x ^ n) (0 : D.obj i)).mp h0
  have : Algebra.Smooth A (D.obj j) := hsm j
  have : IsRegularRing (D.obj j) := TauCeti.IsRegularRing.of_smooth (R := A)
  have hpow : ((D.map f).hom x) ^ n = 0 := by
    rw [← map_pow]
    change (D.map f).hom (x ^ n) = (D.map f).hom 0 at hfj; rw [hfj, map_zero]
  have hfx0 : (D.map f).hom x = 0 := IsReduced.eq_zero _ ⟨n, hpow⟩
  have hw : (c'.ι.app j).hom ((D.map f).hom x) = (c'.ι.app i).hom x := congr_hom (c'.w f) x
  change (c'.ι.app i).hom x = 0; rw [← hw, hfx0, map_zero]

/-- If `R` admits a smooth filtered colimit presentation over `A`, every `A`-algebra homomorphism
`f : B →ₐ[A] R` from a finitely presented `A`-algebra `B` factors through a smooth `A`-algebra. -/
theorem HasSmoothFilteredColimit.exists_smooth_factorization_of_finitePresentation
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (h : HasSmoothFilteredColimit A R) (f : B →ₐ[A] R) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
      Algebra.Smooth A C ∧ k.comp g = f := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  let c' : Cocone D := c.extend (eqToHom hpt)
  have hc' : IsColimit c' := IsColimit.extendIso (eqToHom hpt) hc
  let U := forget₂ (CommAlgCat.{u} A) CommRingCat.{u}
  have : PreservesColimitsOfShape I (U ⋙ forget CommRingCat.{u}) :=
    preservesColimitsOfShape_of_natIso (eqToIso HasForget₂.forget_comp).symm
  have : ReflectsColimit (D ⋙ U) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  have : PreservesColimit D U :=
    preservesColimit_of_reflects_of_preserves U (forget CommRingCat.{u})
  let α : (Functor.const I).obj (CommRingCat.of A) ⟶ D ⋙ U :=
    { app := fun i ↦ CommRingCat.ofHom (algebraMap A (D.obj i))
      naturality := fun _ _ u ↦ by ext a; exact ((D.map u).hom.commutes a).symm }
  obtain ⟨i, g', hg', hfac⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (CommRingCat.of A) (D ⋙ U) α (CommRingCat.ofHom (algebraMap A B)) (U.mapCocone c')
      (isColimitOfPreserves U hc') (RingHom.finitePresentation_algebraMap.mpr inferInstance)
      (CommRingCat.ofHom f.toRingHom) (fun i ↦ by
        ext a; exact (f.commutes a).trans ((c'.ι.app i).hom.commutes a).symm)
  let g : B →ₐ[A] D.obj i :=
    { g'.hom with
      commutes' := fun a ↦ congrArg (fun φ : CommRingCat.of A ⟶ U.obj (D.obj i) ↦ φ a) hg' }
  refine ⟨D.obj i, inferInstance, inferInstance, g, (c'.ι.app i).hom, hsm i, ?_⟩
  ext b; exact (congrArg (fun φ : CommRingCat.of B ⟶ CommRingCat.of R ↦ φ b) hfac).symm

end SmoothProperties

section TransferHelpers

variable {A : Type u} [CommRing A] {I : Type u} [SmallCategory I] {D : I ⥤ CommAlgCat.{u} A}

private lemma surjective_app_of_isColimit (c : Cocone D) (hc : IsColimit c)
    {F G : CommAlgCat.{u} A ⥤ Type v} [PreservesColimitsOfShape I G] (η : F ⟶ G)
    (hsurj : ∀ i : I, Function.Surjective (η.app (D.obj i))) :
    Function.Surjective (η.app c.pt) := by
  intro y
  obtain ⟨i, yi : G.obj (D.obj i), rfl⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves G hc) y
  obtain ⟨xi, rfl⟩ := hsurj i yi
  exact ⟨F.map (c.ι.app i) xi, congr_hom (η.naturality (c.ι.app i)) xi⟩

private lemma injective_app_of_isColimit [IsFiltered I] (c : Cocone D) (hc : IsColimit c)
    {F G : CommAlgCat.{u} A ⥤ Type v}
    [PreservesColimitsOfShape I F] [PreservesColimitsOfShape I G] (η : F ⟶ G)
    (hinj : ∀ i : I, Function.Injective (η.app (D.obj i))) :
    Function.Injective (η.app c.pt) := by
  have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  intro x x' hxx'
  obtain ⟨i₁, x₁ : F.obj (D.obj i₁), rfl⟩ := Types.jointly_surjective_of_isColimit hcF x
  obtain ⟨i₂, x₂ : F.obj (D.obj i₂), rfl⟩ := Types.jointly_surjective_of_isColimit hcF x'
  let k := IsFiltered.max i₁ i₂
  let y₁ : F.obj (D.obj k) := F.map (D.map (IsFiltered.leftToMax i₁ i₂)) x₁
  let y₂ : F.obj (D.obj k) := F.map (D.map (IsFiltered.rightToMax i₁ i₂)) x₂
  have hy₁ : (F.mapCocone c).ι.app k y₁ = (F.mapCocone c).ι.app i₁ x₁ :=
    congr_hom ((F.mapCocone c).w (IsFiltered.leftToMax i₁ i₂)) x₁
  have hy₂ : (F.mapCocone c).ι.app k y₂ = (F.mapCocone c).ι.app i₂ x₂ :=
    congr_hom ((F.mapCocone c).w (IsFiltered.rightToMax i₁ i₂)) x₂
  have hGeq : (G.mapCocone c).ι.app k (η.app (D.obj k) y₁) =
      (G.mapCocone c).ι.app k (η.app (D.obj k) y₂) := by
    calc (G.mapCocone c).ι.app k (η.app (D.obj k) y₁)
        = η.app c.pt ((F.mapCocone c).ι.app k y₁) :=
            (congr_hom (η.naturality (c.ι.app k)) y₁).symm
      _ = η.app c.pt ((F.mapCocone c).ι.app i₁ x₁) := congrArg (η.app c.pt) hy₁
      _ = η.app c.pt ((F.mapCocone c).ι.app i₂ x₂) := hxx'
      _ = η.app c.pt ((F.mapCocone c).ι.app k y₂) := congrArg (η.app c.pt) hy₂.symm
      _ = (G.mapCocone c).ι.app k (η.app (D.obj k) y₂) :=
            congr_hom (η.naturality (c.ι.app k)) y₂
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcG _ _).mp hGeq
  have hfy : F.map (D.map f) y₁ = F.map (D.map f) y₂ := hinj j <| by
    calc η.app (D.obj j) (F.map (D.map f) y₁)
        = (D ⋙ G).map f (η.app (D.obj k) y₁) := congr_hom (η.naturality (D.map f)) y₁
      _ = (D ⋙ G).map f (η.app (D.obj k) y₂) := hf
      _ = η.app (D.obj j) (F.map (D.map f) y₂) := (congr_hom (η.naturality (D.map f)) y₂).symm
  calc (F.mapCocone c).ι.app i₁ x₁
      = (F.mapCocone c).ι.app k y₁ := hy₁.symm
    _ = (F.mapCocone c).ι.app j (F.map (D.map f) y₁) :=
          (congr_hom ((F.mapCocone c).w f) y₁).symm
    _ = (F.mapCocone c).ι.app j (F.map (D.map f) y₂) := congrArg ((F.mapCocone c).ι.app j) hfy
    _ = (F.mapCocone c).ι.app k y₂ := congr_hom ((F.mapCocone c).w f) y₂
    _ = (F.mapCocone c).ι.app i₂ x₂ := hy₂

end TransferHelpers

section TransferTheorems

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {F G : CommAlgCat.{u} A ⥤ Type v}

/-- Transfers injectivity of `η : F ⟶ G` from smooth `A`-algebras across a smooth filtered
colimit presentation. -/
theorem HasSmoothFilteredColimit.injective_app (h : HasSmoothFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hinj : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Injective (η.app B)) :
    Function.Injective (η.app (CommAlgCat.of A R)) := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  exact injective_app_of_isColimit (c.extend (eqToHom hpt)) (IsColimit.extendIso (eqToHom hpt) hc)
    η fun i ↦ hinj (D.obj i) (hsm i)

/-- Transfers surjectivity of `η : F ⟶ G` from smooth `A`-algebras across a smooth filtered
colimit presentation. -/
theorem HasSmoothFilteredColimit.surjective_app (h : HasSmoothFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} G] (η : F ⟶ G)
    (hsurj : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Surjective (η.app B)) :
    Function.Surjective (η.app (CommAlgCat.of A R)) := by
  obtain ⟨I, _, _, D, c, hc, hpt, hsm⟩ := h
  exact surjective_app_of_isColimit (c.extend (eqToHom hpt)) (IsColimit.extendIso (eqToHom hpt) hc)
    η fun i ↦ hsurj (D.obj i) (hsm i)

/-- Transfers bijectivity of `η : F ⟶ G` from smooth `A`-algebras across a smooth filtered
colimit presentation. -/
theorem HasSmoothFilteredColimit.bijective_app (h : HasSmoothFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hbij : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Bijective (η.app B)) :
    Function.Bijective (η.app (CommAlgCat.of A R)) :=
  ⟨h.injective_app η fun B hB ↦ (hbij B hB).1, h.surjective_app η fun B hB ↦ (hbij B hB).2⟩

/-- Transfers injectivity of `η : F ⟶ G` from semilocal localizations of smooth finite-type
`A`-algebras across a semilocal smooth-localization filtered colimit presentation. -/
theorem HasSemilocalSmoothLocalizationFilteredColimit.injective_app
    (h : HasSemilocalSmoothLocalizationFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hinj : ∀ B : CommAlgCat.{u} A, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType A B → Function.Injective (η.app B)) :
    Function.Injective (η.app (CommAlgCat.of A R)) := by
  obtain ⟨I, _, _, D, c, hc, hpt, hloc⟩ := h
  exact injective_app_of_isColimit (c.extend (eqToHom hpt)) (IsColimit.extendIso (eqToHom hpt) hc)
    η fun i ↦ hinj (D.obj i) (hloc i).1 (hloc i).2

/-- Transfers surjectivity of `η : F ⟶ G` from semilocal localizations of smooth finite-type
`A`-algebras across a semilocal smooth-localization filtered colimit presentation. -/
theorem HasSemilocalSmoothLocalizationFilteredColimit.surjective_app
    (h : HasSemilocalSmoothLocalizationFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} G] (η : F ⟶ G)
    (hsurj : ∀ B : CommAlgCat.{u} A, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType A B → Function.Surjective (η.app B)) :
    Function.Surjective (η.app (CommAlgCat.of A R)) := by
  obtain ⟨I, _, _, D, c, hc, hpt, hloc⟩ := h
  exact surjective_app_of_isColimit (c.extend (eqToHom hpt)) (IsColimit.extendIso (eqToHom hpt) hc)
    η fun i ↦ hsurj (D.obj i) (hloc i).1 (hloc i).2

/-- Transfers bijectivity of `η : F ⟶ G` from semilocal localizations of smooth finite-type
`A`-algebras across a semilocal smooth-localization filtered colimit presentation. -/
theorem HasSemilocalSmoothLocalizationFilteredColimit.bijective_app
    (h : HasSemilocalSmoothLocalizationFilteredColimit A R)
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hbij : ∀ B : CommAlgCat.{u} A, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType A B → Function.Bijective (η.app B)) :
    Function.Bijective (η.app (CommAlgCat.of A R)) :=
  ⟨h.injective_app η fun B h₁ h₂ ↦ (hbij B h₁ h₂).1,
    h.surjective_app η fun B h₁ h₂ ↦ (hbij B h₁ h₂).2⟩

end TransferTheorems

end UnitPreimageAndTransfer

/-! ### 4. Néron–Popescu General Desingularization & Corollaries -/

section NeronPopescuPillarAndCorollaries

universe v

/-- **Néron–Popescu General Desingularization** (Popescu 1985/1986, *Nagoya Math. J.* 100 & 104;
Swan 1998, *Lect. Algebra Geom.* 2; Spivakovsky 1999, *J. Amer. Math. Soc.* 12; Stacks Project,
Tag 07GC): every regular homomorphism `A → R` of Noetherian commutative rings presents `R` as a
small filtered colimit of smooth finite-type `A`-algebras. -/
theorem neronPopescu_desingularization (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] [IsNoetherianRing R] [TauCeti.Excellence.RegularAlgebraMap A R] :
    Algebra.HasSmoothFilteredColimit A R :=
  neronPopescu_desingularization_proof A R

/-- Every regular Noetherian algebra over a perfect field admits a smooth filtered colimit
presentation. -/
theorem hasSmoothFilteredColimit_of_perfectField_isRegularRing (k R : Type u) [Field k]
    [PerfectField k] [CommRing R] [Algebra k R] [IsRegularRing R] : HasSmoothFilteredColimit k R :=
  have : TauCeti.Excellence.RegularAlgebraMap k R := .of_perfectField_isRegularRing
  neronPopescu_desingularization k R

/-- Every semilocal Noetherian algebra with regular structure map admits a semilocal
smooth-localization filtered colimit presentation. -/
theorem hasSemilocalSmoothLocalizationFilteredColimit_of_regularAlgebraMap (A R : Type u)
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A] [IsNoetherianRing R]
    [TauCeti.Excellence.RegularAlgebraMap A R] [Finite (MaximalSpectrum R)] :
    HasSemilocalSmoothLocalizationFilteredColimit A R :=
  (neronPopescu_desingularization A R).toSemilocalSmoothLocalization

/-- Every semilocal regular Noetherian algebra over a perfect field admits a semilocal
smooth-localization filtered colimit presentation. -/
theorem hasSemilocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing (k R : Type u)
    [Field k] [PerfectField k] [CommRing R] [Algebra k R] [IsRegularRing R]
    [Finite (MaximalSpectrum R)] : HasSemilocalSmoothLocalizationFilteredColimit k R :=
  (hasSmoothFilteredColimit_of_perfectField_isRegularRing k R).toSemilocalSmoothLocalization

/-- Every local Noetherian algebra with regular structure map admits a local smooth-localization
filtered colimit presentation with local colimit homomorphisms. -/
theorem hasLocalSmoothLocalizationFilteredColimit_of_regularAlgebraMap (A R : Type u)
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A] [IsNoetherianRing R]
    [TauCeti.Excellence.RegularAlgebraMap A R] [IsLocalRing R] :
    HasLocalSmoothLocalizationFilteredColimit A R :=
  (neronPopescu_desingularization A R).toLocalSmoothLocalization

/-- Every regular local algebra over a perfect field admits a local smooth-localization filtered
colimit presentation with local colimit homomorphisms. -/
theorem hasLocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing (k R : Type u)
    [Field k] [PerfectField k] [CommRing R] [Algebra k R] [IsRegularRing R] [IsLocalRing R] :
    HasLocalSmoothLocalizationFilteredColimit k R :=
  (hasSmoothFilteredColimit_of_perfectField_isRegularRing k R).toLocalSmoothLocalization

section RegularMapCorollaries

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
  [IsNoetherianRing R] [TauCeti.Excellence.RegularAlgebraMap A R]

/-- **Finite-Presentation Smoothing**: every `A`-algebra map `B →ₐ[A] R` from a finitely presented
`A`-algebra `B` to a regular Noetherian `A`-algebra `R` factors through a smooth `A`-algebra. -/
theorem exists_smooth_factorization_of_finitePresentation {B : Type u} [CommRing B] [Algebra A B]
    [Algebra.FinitePresentation A B] (f : B →ₐ[A] R) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
      Algebra.Smooth A C ∧ k.comp g = f :=
  (neronPopescu_desingularization A R).exists_smooth_factorization_of_finitePresentation f

variable {F G : CommAlgCat.{u} A ⥤ Type v}

/-- Transfers injectivity of `η : F ⟶ G` from smooth `A`-algebras to regular Noetherian
`A`-algebras over a Noetherian ring `A`. -/
theorem injective_app_of_regularAlgebraMap_of_preservesFilteredColimits
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hinj : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Injective (η.app B)) :
    Function.Injective (η.app (CommAlgCat.of A R)) :=
  (neronPopescu_desingularization A R).injective_app η hinj

/-- Transfers surjectivity of `η : F ⟶ G` from smooth `A`-algebras to regular Noetherian
`A`-algebras over a Noetherian ring `A`. -/
theorem surjective_app_of_regularAlgebraMap_of_preservesFilteredColimits
    [PreservesFilteredColimitsOfSize.{u, u} G] (η : F ⟶ G)
    (hsurj : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Surjective (η.app B)) :
    Function.Surjective (η.app (CommAlgCat.of A R)) :=
  (neronPopescu_desingularization A R).surjective_app η hsurj

/-- Transfers bijectivity of `η : F ⟶ G` from smooth `A`-algebras to regular Noetherian
`A`-algebras over a Noetherian ring `A`. -/
theorem bijective_app_of_regularAlgebraMap_of_preservesFilteredColimits
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hbij : ∀ B : CommAlgCat.{u} A, Algebra.Smooth A B → Function.Bijective (η.app B)) :
    Function.Bijective (η.app (CommAlgCat.of A R)) :=
  (neronPopescu_desingularization A R).bijective_app η hbij

end RegularMapCorollaries

section PerfectFieldSemilocalTransfer

variable {k R : Type u} [Field k] [PerfectField k] [CommRing R] [Algebra k R] [IsRegularRing R]
  [Finite (MaximalSpectrum R)] {F G : CommAlgCat.{u} k ⥤ Type v}

/-- Over a perfect field `k`, transfers injectivity of `η : F ⟶ G` from semilocal localizations
of smooth finite-type `k`-algebras to semilocal regular Noetherian `k`-algebras. -/
theorem injective_app_of_perfectField_isRegularRing_semilocal
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hinj : ∀ B : CommAlgCat.{u} k, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType k B → Function.Injective (η.app B)) :
    Function.Injective (η.app (CommAlgCat.of k R)) :=
  (hasSemilocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing k R).injective_app
    η hinj

/-- Over a perfect field `k`, transfers surjectivity of `η : F ⟶ G` from semilocal localizations
of smooth finite-type `k`-algebras to semilocal regular Noetherian `k`-algebras. -/
theorem surjective_app_of_perfectField_isRegularRing_semilocal
    [PreservesFilteredColimitsOfSize.{u, u} G] (η : F ⟶ G)
    (hsurj : ∀ B : CommAlgCat.{u} k, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType k B → Function.Surjective (η.app B)) :
    Function.Surjective (η.app (CommAlgCat.of k R)) :=
  (hasSemilocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing k R).surjective_app
    η hsurj

/-- Over a perfect field `k`, transfers bijectivity of `η : F ⟶ G` from semilocal localizations
of smooth finite-type `k`-algebras to semilocal regular Noetherian `k`-algebras. -/
theorem bijective_app_of_perfectField_isRegularRing_semilocal
    [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : F ⟶ G) (hbij : ∀ B : CommAlgCat.{u} k, Finite (MaximalSpectrum B) →
      IsLocalizationOfSmoothFiniteType k B → Function.Bijective (η.app B)) :
    Function.Bijective (η.app (CommAlgCat.of k R)) :=
  (hasSemilocalSmoothLocalizationFilteredColimit_of_perfectField_isRegularRing k R).bijective_app
    η hbij

end PerfectFieldSemilocalTransfer

end NeronPopescuPillarAndCorollaries

/-! ### 5. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section WitnessesAndSharpness

private lemma smooth_polynomial (R : Type*) [CommRing R] : Algebra.Smooth R (Polynomial R) where
  formallySmooth := inferInstance
  finitePresentation := by
    have : Algebra.FinitePresentation R (MvPolynomial (Fin 1) R) := inferInstance
    exact Algebra.FinitePresentation.equiv (MvPolynomial.uniqueAlgEquiv R (Fin 1))

private lemma not_flat_int_zmod_two : ¬ Module.Flat ℤ (ZMod 2) := fun _ ↦
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod 2)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  one_ne_zero (hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0 by decide))

/-- Base-case (under standard Lean axioms) witness: `ℚ` is a localization of a smooth finite-type
`ℚ`-algebra. -/
theorem isLocalizationOfSmoothFiniteType_rat : IsLocalizationOfSmoothFiniteType ℚ ℚ :=
  .of_smooth

/-- Sharpness (under standard Lean axioms) counterexample (flatness required): `ℤ → ZMod 2` is not
flat
(`2 • 1 = 0` in `ZMod 2`), so `ZMod 2` is not a localization of a smooth finite-type
`ℤ`-algebra. -/
theorem not_isLocalizationOfSmoothFiniteType_zmod_two :
    ¬ IsLocalizationOfSmoothFiniteType ℤ (ZMod 2) :=
  fun h ↦ not_flat_int_zmod_two h.flat

/-- Base-case (under standard Lean axioms) witness: `ℚ[X]` admits a smooth filtered colimit
presentation over `ℚ`. -/
theorem hasSmoothFilteredColimit_polynomial_rat : HasSmoothFilteredColimit ℚ (Polynomial ℚ) :=
  have : Algebra.Smooth ℚ (Polynomial ℚ) := smooth_polynomial ℚ
  .of_smooth

/-- Base-case (under standard Lean axioms) witness: `ℤ[X]` admits a smooth filtered colimit
presentation over `ℤ`. -/
theorem hasSmoothFilteredColimit_polynomial_int : HasSmoothFilteredColimit ℤ (Polynomial ℤ) :=
  have : Algebra.Smooth ℤ (Polynomial ℤ) := smooth_polynomial ℤ
  .of_smooth

/-- Base-case (under standard Lean axioms) witness: `ℚ` admits a local smooth-localization filtered
colimit
presentation over `ℚ`. -/
theorem hasLocalSmoothLocalizationFilteredColimit_rat :
    HasLocalSmoothLocalizationFilteredColimit ℚ ℚ :=
  .of_smooth

/-- Sharpness (under standard Lean axioms) counterexample (flatness / regularity required): `ℤ →
  ZMod
2` is not flat
(`2 • 1 = 0` in `ZMod 2`), so `ZMod 2` admits no smooth filtered colimit presentation over `ℤ`. -/
theorem not_hasSmoothFilteredColimit_zmod_two : ¬ HasSmoothFilteredColimit ℤ (ZMod 2) :=
  fun h ↦ not_flat_int_zmod_two h.flat

/-- Sharpness (under standard Lean axioms) counterexample (geometric regularity / reducedness
required): over any field
`k`, `TrivSqZeroExt k k` is flat and Artinian over `k` yet non-reduced, so it admits no smooth
filtered colimit presentation over `k`. -/
theorem not_hasSmoothFilteredColimit_trivSqZeroExt (k : Type u) [Field k] :
    ¬ HasSmoothFilteredColimit k (TrivSqZeroExt k k) := by
  intro h
  have : IsReduced (TrivSqZeroExt k k) := h.isReduced
  have hε : IsNilpotent (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) :=
    ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  simpa using congrArg TrivSqZeroExt.snd hε.eq_zero

end WitnessesAndSharpness

end Algebra

end SmoothFilteredPredicates
