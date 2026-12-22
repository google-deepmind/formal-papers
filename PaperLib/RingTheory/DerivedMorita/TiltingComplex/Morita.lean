module

public import PaperLib.RingTheory.Morita.TiltingComplex.Defs
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Morita
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor

import Mathlib.Algebra.Category.ModuleCat.Ulift
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Equivalence Relation, `Perf` Comparison, Classical Morita Lift, and Converse Realization

We establish that `R`-linear derived Morita equivalence is an equivalence relation across
arbitrary universes, prove its equivalence with `R`-linear triangulated equivalences
`Perf(A) ≌ Perf(B)`, transport tilting complexes and endomorphism algebras along derived
equivalences, prove `R`-linearity of derived and projective-restriction functors over arbitrary
semirings `R`, lift classical Morita equivalences (including matrix Morita equivalences
`A ≃_{der, R} M_n(A)`) to derived Morita equivalences, and construct the converse Rickard–Keller
tilting realizations `ofTiltingRealization` and `ofPerfectTiltingRealization`.

## Main declarations

* `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.refl`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.symm`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.trans`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.refl`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.symm`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.trans`:
  equivalence-relation structure across arbitrary universes.
* `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.toPerfectEquivalence`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofPerfectEquivalence`,
  `TauCeti.isDerivedMoritaEquivalent_iff_exists_perfect_equiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.tiltingObj`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.isTilting_tiltingObj`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.endOpAlgEquiv`,
  `TauCeti.isTilting_perfectEquivalence_obj_regular`, `TauCeti.perfectEquivalenceEndOpAlgEquiv`:
  `Perf` comparison and tilting complex transport.
* `CategoryTheory.Functor.instLinearMapDerivedCategoryOfSemiring`,
  `CategoryTheory.Functor.instLinearMapBoundedDerivedCategoryOfSemiring`,
  `CategoryTheory.Equivalence.instLinearFiniteProjectiveModulesEquivalenceFunctor`,
  `CategoryTheory.Equivalence.instLinearMapDerivedCategoryFunctorOfSemiring`,
  `CategoryTheory.Equivalence.instLinearMapBoundedDerivedCategoryFunctorOfSemiring`:
  semiring-linear derived and projective restriction instances.
* `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofMoritaEquivalence`,
  `IsMoritaEquivalent.isDerivedMoritaEquivalent`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv`,
  `TauCeti.moritaEquivalenceMatrixOfCommSemiring`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.matrix`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.matrix`,
  `PaperLib.RingTheory.Morita.TiltingRealization.equivBoundedProjectiveOfAlgEquiv`,
  `PaperLib.RingTheory.Morita.TiltingRealization.equivPerfectOfAlgEquiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofTiltingRealization`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_tiltingRealization`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofPerfectTiltingRealization`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_perfectTiltingRealization`:
  classical Morita/matrix lifts and converse tilting realizations.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject
open scoped ModuleCat.Algebra Matrix.Module

universe w w₁ w₂ v v' u u' u''

/-! ### 1. Equivalence Relation, `Perf` Comparison, and Tilting Transport -/

namespace PaperLib.RingTheory.Morita
open TauCeti
namespace DerivedMoritaEquivalence
section EquivalenceRelationAndPerf

/-- Reflexivity of `DerivedMoritaEquivalence` for any `R`-algebra `A`. -/
@[expose] noncomputable def refl (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] :
    DerivedMoritaEquivalence R A A where
  eqv := CategoryTheory.Equivalence.refl
  commShift := inferInstance
  isTriangulated := inferInstance
  linear := Functor.instLinearId

@[simp, grind =] theorem refl_eqv (R : Type w) [CommSemiring R] (A : Type u) [Ring A]
    [Algebra R A] :
    (refl R A).eqv = CategoryTheory.Equivalence.refl := rfl

section ImplicitBase
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Symmetry of `DerivedMoritaEquivalence` across arbitrary universes `u` and `u'`. -/
@[expose] noncomputable def symm (E : DerivedMoritaEquivalence R A B) :
    DerivedMoritaEquivalence R B A where
  eqv := E.eqv.symm
  commShift := inferInstanceAs (E.eqv.inverse.CommShift ℤ)
  isTriangulated := inferInstanceAs E.eqv.inverse.IsTriangulated
  linear := inferInstanceAs (E.eqv.inverse.Linear R)

@[simp, grind =] theorem symm_eqv (E : DerivedMoritaEquivalence R A B) :
    E.symm.eqv = E.eqv.symm := rfl

/-- Transitivity of `DerivedMoritaEquivalence` across arbitrary universes `u`, `u'`, and `u''`. -/
@[expose] noncomputable def trans {C : Type u''} [Ring C] [Algebra R C]
    (E₁ : DerivedMoritaEquivalence R A B) (E₂ : DerivedMoritaEquivalence R B C) :
    DerivedMoritaEquivalence R A C where
  eqv := E₁.eqv.trans E₂.eqv
  commShift := inferInstance
  isTriangulated := inferInstance
  linear := Functor.instLinearComp E₁.eqv.functor E₂.eqv.functor

@[simp, grind =] theorem trans_eqv {C : Type u''} [Ring C] [Algebra R C]
    (E₁ : DerivedMoritaEquivalence R A B) (E₂ : DerivedMoritaEquivalence R B C) :
    (E₁.trans E₂).eqv = E₁.eqv.trans E₂.eqv := rfl

/-- Transporting `E : DerivedMoritaEquivalence R A B` across `boundedProjectiveEquivPerfect`
produces an `R`-linear triangulated equivalence `Perf(A) ≌ Perf(B)`. -/
noncomputable abbrev toPerfectEquivalence
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (E : DerivedMoritaEquivalence R A B) :
    ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B) :=
  (boundedProjectiveEquivPerfect A).symm.trans (E.eqv.trans (boundedProjectiveEquivPerfect B))

/-- `(E.toPerfectEquivalence).functor` is `R`-linear. -/
instance instLinearToPerfectEquivalenceFunctor
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (E : DerivedMoritaEquivalence R A B) : E.toPerfectEquivalence.functor.Linear R :=
  let _ : (boundedProjectiveEquivPerfect A).symm.functor.Linear R :=
    (boundedProjectiveEquivPerfect A).inverseLinear R
  let _ : (E.eqv.trans (boundedProjectiveEquivPerfect B)).functor.Linear R :=
    Functor.instLinearComp _ _
  Functor.instLinearComp _ _
end ImplicitBase

/-- Constructing a `DerivedMoritaEquivalence R A B` from an `R`-linear triangulated equivalence
`e : Perf(A) ≌ Perf(B)`. -/
@[expose] noncomputable def ofPerfectEquivalence (R : Type w) [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] {B : Type u'} [Ring B] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] [e.functor.Linear R] :
    DerivedMoritaEquivalence R A B where
  eqv := (boundedProjectiveEquivPerfect A).trans (e.trans (boundedProjectiveEquivPerfect B).symm)
  commShift := inferInstance
  isTriangulated := by
    let G₁ := (boundedProjectiveEquivPerfect A).functor
    let G₂ := e.functor; let G₃ := (boundedProjectiveEquivPerfect B).inverse
    have : (G₂ ⋙ G₃).IsTriangulated := Functor.IsTriangulated.instComp (F := G₂) (G := G₃)
    exact Functor.IsTriangulated.instComp (F := G₁) (G := G₂ ⋙ G₃)
  linear :=
    let _ : (boundedProjectiveEquivPerfect B).symm.functor.Linear R :=
      (boundedProjectiveEquivPerfect B).inverseLinear R
    let _ : (e.trans (boundedProjectiveEquivPerfect B).symm).functor.Linear R :=
      Functor.instLinearComp _ _
    Functor.instLinearComp _ _

@[simp, grind =] theorem ofPerfectEquivalence_eqv (R : Type w) [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] {B : Type u'} [Ring B] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] [e.functor.Linear R] :
    (ofPerfectEquivalence R e).eqv =
      (boundedProjectiveEquivPerfect A).trans (e.trans (boundedProjectiveEquivPerfect B).symm) :=
  rfl
end EquivalenceRelationAndPerf
end DerivedMoritaEquivalence

namespace IsDerivedMoritaEquivalent
/-- Reflexivity of `IsDerivedMoritaEquivalent`. -/
theorem refl (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] :
    IsDerivedMoritaEquivalent R A A := ⟨DerivedMoritaEquivalence.refl R A⟩

/-- Symmetry of `IsDerivedMoritaEquivalent` across arbitrary universes. -/
theorem symm {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (h : IsDerivedMoritaEquivalent R A B) :
    IsDerivedMoritaEquivalent R B A := h.map DerivedMoritaEquivalence.symm

/-- Transitivity of `IsDerivedMoritaEquivalent` across arbitrary universes. -/
theorem trans {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] {C : Type u''} [Ring C] [Algebra R C]
    (h₁ : IsDerivedMoritaEquivalent R A B) (h₂ : IsDerivedMoritaEquivalent R B C) :
    IsDerivedMoritaEquivalent R A C := Nonempty.map2 DerivedMoritaEquivalence.trans h₁ h₂
end IsDerivedMoritaEquivalent
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita

/-- Two `R`-algebras `A` and `B` are derived Morita equivalent over `R` if and only if there exists
an `R`-linear triangulated equivalence `Perf(A) ≌ Perf(B)`. -/
@[grind =] theorem isDerivedMoritaEquivalent_iff_exists_perfect_equiv
    {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)] :
    IsDerivedMoritaEquivalent R A B ↔
      ∃ (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
          ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
        (cs : e.functor.CommShift ℤ),
        (let _ := cs; e.functor.IsTriangulated) ∧ e.functor.Linear R := by
  constructor
  · rintro ⟨E⟩
    let G₁ := (boundedProjectiveEquivPerfect A).inverse
    let G₂ := E.eqv.functor; let G₃ := (boundedProjectiveEquivPerfect B).functor
    have : (G₂ ⋙ G₃).IsTriangulated := Functor.IsTriangulated.instComp (F := G₂) (G := G₃)
    exact ⟨E.toPerfectEquivalence, inferInstance,
      Functor.IsTriangulated.instComp (F := G₁) (G := G₂ ⋙ G₃), inferInstance⟩
  · rintro ⟨e, cs, hTr, hLin⟩
    let _ := cs; let _ := hTr; let _ := hLin
    exact ⟨DerivedMoritaEquivalence.ofPerfectEquivalence R e⟩

section TiltingTransport
private theorem isTilting_equivalence_functor_obj
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    {G : C} (hG : IsTilting G) : IsTilting (e.functor.obj G) := by
  have : (ObjectProperty.singleton G).Nonempty := ⟨G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have : (ObjectProperty.singleton (e.functor.obj G)).Nonempty :=
    ⟨e.functor.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  refine (isTilting_iff _).mpr ⟨(isPretilting_map_iff e.functor G).mpr hG.isPretilting, ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  let P : ObjectProperty C :=
    (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.inverseImage e.functor
  have : P.IsStableUnderRetracts := ⟨fun r hY ↦
    (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.prop_of_retract
      (r.map e.functor) hY⟩
  have hTop : (⊤ : ObjectProperty C) ≤ P := by
    have hGen := hG.generates; rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    rw [← hGen, ObjectProperty.triangEnvelope_le_iff]; intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact (ObjectProperty.singleton (e.functor.obj G)).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  exact fun Y _ ↦ (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.prop_of_iso
    (e.counitIso.app Y) (hTop (e.inverse.obj Y) trivial)
end TiltingTransport
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
namespace DerivedMoritaEquivalence
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- The tilting complex `T := E.eqv.functor.obj (A[0])` in `K^b(proj-B)` transported along `E`. -/
@[expose] noncomputable def tiltingObj (E : DerivedMoritaEquivalence R A B) :
    HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory :=
  E.eqv.functor.obj (boundedProjectiveRegularGenerator A)

theorem tiltingObj_def (E : DerivedMoritaEquivalence R A B) :
    E.tiltingObj = E.eqv.functor.obj (boundedProjectiveRegularGenerator A) := rfl

/-- **Tilting Complex Transport (`K^b(proj)`)**: `E.tiltingObj = E(A[0])` is tilting in
`K^b(proj-B)`. -/
theorem isTilting_tiltingObj (E : DerivedMoritaEquivalence R A B) : IsTilting E.tiltingObj :=
  isTilting_equivalence_functor_obj E.eqv (isTilting_boundedProjectiveRegularGenerator A)

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] (End E.tiltingObj)ᵐᵒᵖ` induced by `E`. -/
@[expose] noncomputable def endOpAlgEquiv (E : DerivedMoritaEquivalence R A B) :
    A ≃ₐ[R] (End E.tiltingObj)ᵐᵒᵖ :=
  (boundedProjectiveRegularEndOpAlgEquiv A R).trans
    (AlgEquiv.op (AlgEquiv.ofBijective
      (E.eqv.functor.mapEndAlgHom R (boundedProjectiveRegularGenerator A))
      ((E.eqv.functor.mapEndAlgHom_bijective_iff R _).mpr
        ⟨E.eqv.functor.map_injective, E.eqv.functor.map_surjective⟩)))

theorem endOpAlgEquiv_def (E : DerivedMoritaEquivalence R A B) :
    E.endOpAlgEquiv = (boundedProjectiveRegularEndOpAlgEquiv A R).trans
      (AlgEquiv.op (AlgEquiv.ofBijective
        (E.eqv.functor.mapEndAlgHom R (boundedProjectiveRegularGenerator A))
        ((E.eqv.functor.mapEndAlgHom_bijective_iff R _).mpr
          ⟨E.eqv.functor.map_injective, E.eqv.functor.map_surjective⟩))) := rfl

@[simp, grind =] theorem endOpAlgEquiv_apply_unop_asHom (E : DerivedMoritaEquivalence R A B)
    (a : A) : (E.endOpAlgEquiv a).unop.asHom =
      E.eqv.functor.map ((HomotopyCategory.Bounded.singleFunctor
        (finiteProjectiveModules A).FullSubcategory 0).map
          (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A a)))) := by
  change (E.eqv.functor.mapEndAlgHom R _
    (boundedProjectiveRegularEndOpAlgEquiv A R a).unop).asHom = _
  rw [Functor.mapEndAlgHom_asHom, boundedProjectiveRegularEndOpAlgEquiv_apply]; rfl
end DerivedMoritaEquivalence
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section TiltingTransport

/-- **Tilting Complex Transport (`Perf`)**: any triangulated equivalence `e : Perf(A) ≌ Perf(B)`
sends `perfectRegularGenerator A` (`A[0]`) to a tilting object in `Perf(B)`. -/
theorem isTilting_perfectEquivalence_obj_regular {A : Type u} [Ring A] {B : Type u'} [Ring B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    IsTilting (e.functor.obj (perfectRegularGenerator A)) :=
  isTilting_equivalence_functor_obj e (isTilting_perfectRegularGenerator A)

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] (End (e.functor.obj (perfectRegularGenerator A)))ᵐᵒᵖ`
induced by an `R`-linear equivalence `e : Perf(A) ≌ Perf(B)`. -/
@[expose] noncomputable def perfectEquivalenceEndOpAlgEquiv (R : Type w) [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] {B : Type u'} [Ring B] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
    [e.functor.Additive] [e.functor.Linear R] :
    A ≃ₐ[R] (End (e.functor.obj (perfectRegularGenerator A)))ᵐᵒᵖ :=
  (perfectRegularEndOpAlgEquiv A R).trans (AlgEquiv.op (AlgEquiv.ofBijective
    (e.functor.mapEndAlgHom R (perfectRegularGenerator A))
    ((e.functor.mapEndAlgHom_bijective_iff R _).mpr
      ⟨e.functor.map_injective, e.functor.map_surjective⟩)))

theorem perfectEquivalenceEndOpAlgEquiv_def (R : Type w) [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] {B : Type u'} [Ring B] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u'} B)]
    (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
    [e.functor.Additive] [e.functor.Linear R] :
    perfectEquivalenceEndOpAlgEquiv R e = (perfectRegularEndOpAlgEquiv A R).trans
      (AlgEquiv.op (AlgEquiv.ofBijective (e.functor.mapEndAlgHom R (perfectRegularGenerator A))
        ((e.functor.mapEndAlgHom_bijective_iff R _).mpr
          ⟨e.functor.map_injective, e.functor.map_surjective⟩))) := rfl
end TiltingTransport
end TauCeti

/-! ### 2. Classical Morita, Matrix Equivalences, and Converse Tilting Realization -/

namespace CategoryTheory.Functor
section LinearDerived
variable (R : Type w) [Semiring R]
  {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Linear R C] [HasDerivedCategory.{w₁} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [CategoryTheory.Linear R D]
  [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.Linear R] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Over any semiring `R`, if `F : C ⥤ D` is an `R`-linear exact functor between `R`-linear abelian
categories, then `F.mapDerivedCategory : D(C) ⥤ D(D)` is `R`-linear. -/
instance instLinearMapDerivedCategoryOfSemiring : F.mapDerivedCategory.Linear R := by
  rw [← Localization.functor_linear_iff_of_semiring DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) R
    (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) F.mapDerivedCategory]
  infer_instance

/-- Over any semiring `R`, if `F : C ⥤ D` is an `R`-linear exact functor between `R`-linear abelian
categories, then `F.mapBoundedDerivedCategory : D^b(C) ⥤ D^b(D)` is `R`-linear. -/
instance instLinearMapBoundedDerivedCategoryOfSemiring : F.mapBoundedDerivedCategory.Linear R :=
  have : (F.mapBoundedDerivedCategory ⋙ DerivedCategory.Bounded.ι).Linear R :=
    Functor.linear_of_iso R F.mapBoundedDerivedCategoryCompιIso.symm
  Functor.linear_of_comp_faithful R F.mapBoundedDerivedCategory DerivedCategory.Bounded.ι
end LinearDerived
end CategoryTheory.Functor

namespace CategoryTheory.Equivalence
/-- For an `R`-linear equivalence `e : ModuleCat.{u} A ≌ ModuleCat.{u'} B`, the restricted
equivalence `e.finiteProjectiveModulesEquivalence : proj-A ≌ proj-B` is `R`-linear. -/
instance instLinearFiniteProjectiveModulesEquivalenceFunctor
    (R : Type w) [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (e : ModuleCat.{u} A ≌ ModuleCat.{u'} B)
    [e.functor.Linear R] : e.finiteProjectiveModulesEquivalence.functor.Linear R := by
  let P_A := TauCeti.finiteProjectiveModules A; let P_B := TauCeti.finiteProjectiveModules B
  have hIso : e.finiteProjectiveModulesEquivalence.functor ⋙ P_B.ι ≅ P_A.ι ⋙ e.functor :=
    NatIso.ofComponents (fun M ↦ eqToIso (e.finiteProjectiveModulesEquivalence_functor_obj_obj M))
      fun f ↦ by
        change (e.finiteProjectiveModulesEquivalence.functor.map f).hom ≫ _ = _
        rw [e.finiteProjectiveModulesEquivalence_functor_map_hom]; simp
  have : (e.finiteProjectiveModulesEquivalence.functor ⋙ P_B.ι).Linear R :=
    Functor.linear_of_iso R hIso.symm
  exact Functor.linear_of_comp_faithful R e.finiteProjectiveModulesEquivalence.functor P_B.ι

section AbelianEquiv
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (e : C ≌ D) [e.functor.Additive]

/-- Over any semiring `R`, for an `R`-linear additive equivalence `e : C ≌ D` of abelian categories,
`e.mapDerivedCategory.functor` is `R`-linear. -/
instance instLinearMapDerivedCategoryFunctorOfSemiring (R : Type w) [Semiring R]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [e.functor.Linear R] :
    e.mapDerivedCategory.functor.Linear R := by rw [e.mapDerivedCategory_functor]; infer_instance

/-- Over any semiring `R`, for an `R`-linear additive equivalence `e : C ≌ D` of abelian categories,
`e.mapBoundedDerivedCategory.functor` is `R`-linear. -/
instance instLinearMapBoundedDerivedCategoryFunctorOfSemiring (R : Type w) [Semiring R]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [e.functor.Linear R] :
    e.mapBoundedDerivedCategory.functor.Linear R := by
  rw [e.mapBoundedDerivedCategory_functor]; infer_instance

/-- `e.mapBoundedDerivedCategory.inverse` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftMapBoundedDerivedCategoryInverse :
    e.mapBoundedDerivedCategory.inverse.CommShift ℤ :=
  e.mapBoundedDerivedCategory.commShiftInverse ℤ

/-- `e.mapBoundedDerivedCategory` commutes with `ℤ`-shifts as an equivalence. -/
instance instCommShiftMapBoundedDerivedCategory : e.mapBoundedDerivedCategory.CommShift ℤ :=
  e.mapBoundedDerivedCategory.commShift_of_functor ℤ

/-- `e.mapBoundedDerivedCategory` is a triangulated equivalence. -/
instance instIsTriangulatedMapBoundedDerivedCategory :
    e.mapBoundedDerivedCategory.IsTriangulated := Equivalence.IsTriangulated.mk' _ inferInstance
end AbelianEquiv
end CategoryTheory.Equivalence

namespace TauCeti
section ClassicalMoritaAndConverse

private instance (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] :
    (ModuleCat.uliftFunctor.{v, u} A).Linear R where
  map_smul {X Y} f r := ModuleCat.hom_ext <| LinearMap.ext fun (x : ULift.{v, u} X) ↦ by
    change (ULift.moduleEquiv.symm ((r • f.hom) (ULift.moduleEquiv x)) : ULift.{v, u} Y) =
      r • (ULift.moduleEquiv.symm (f.hom (ULift.moduleEquiv x)) : ULift.{v, u} Y)
    ext; simp

private def finiteProjInUniv (A : Type u) [Ring A] : ObjectProperty (ModuleCat.{v} A) :=
  fun M ↦ Module.Finite A M ∧ Module.Projective A M

private instance (A : Type u) [Ring A] :
    (finiteProjInUniv.{v, u} A).IsClosedUnderIsomorphisms where
  of_iso e hM := by
    have := hM.1; have := hM.2
    exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv e.toLinearEquiv⟩

private noncomputable abbrev uliftFiniteProjFunctor (A : Type u) [Ring A] :
    (finiteProjectiveModules A).FullSubcategory ⥤
      (finiteProjInUniv.{max u v, u} A).FullSubcategory :=
  (finiteProjInUniv.{max u v, u} A).lift
    ((finiteProjectiveModules A).ι ⋙ ModuleCat.uliftFunctor.{v, u} A) fun X ↦
      ⟨Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := X.obj)).symm,
       Module.Projective.of_equiv (ULift.moduleEquiv (R := A) (M := X.obj)).symm⟩

private instance (A : Type u) [Ring A] : (uliftFiniteProjFunctor.{v, u} A).IsEquivalence := by
  let F := uliftFiniteProjFunctor.{v, u} A
  have hFF0 :=
    (finiteProjectiveModules A).fullyFaithfulι.comp (ModuleCat.fullyFaithfulUliftFunctor A)
  have hFF : F.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := (finiteProjInUniv.{max u v, u} A).ι)
      (Functor.FullyFaithful.ofIso hFF0 (ObjectProperty.liftCompιIso _ _ _).symm)
  have := hFF.full; have := hFF.faithful
  have : F.EssSurj := ⟨fun Y ↦ by
    have := Y.property.1; have := Y.property.2
    obtain ⟨n, f, s, -, -, hfs⟩ := Module.Finite.exists_comp_eq_id_of_projective A Y.obj
    let eYQ : Y.obj ≃ₗ[A] LinearMap.range s := LinearEquiv.ofInjective s fun x y hxy ↦ by
      simpa using congr($hfs x).symm.trans ((congrArg f hxy).trans congr($hfs y))
    exact ⟨⟨ModuleCat.of A (LinearMap.range s), finiteProjectiveModules_iff.mpr
        ⟨Module.Finite.equiv eYQ, Module.Projective.of_equiv eYQ⟩⟩,
      ⟨ObjectProperty.isoMk _ (((ULift.moduleEquiv.{u, u, v} (R := A)
        (M := LinearMap.range s)).trans eYQ.symm).toModuleIso)⟩⟩⟩
  exact {}

private lemma finiteProjInUniv_inverseImage_morita
    {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (e : MoritaEquivalence R A B) :
    (finiteProjInUniv.{max u u', u'} B).inverseImage e.eqv.functor =
      finiteProjInUniv.{max u u', u} A := by
  funext M; have : Small.{max u u'} A := small_max.{u'} A
  have : Small.{max u u'} B := small_max.{u} B; apply propext
  change (Module.Finite B (e.eqv.functor.obj M) ∧ Module.Projective B (e.eqv.functor.obj M)) ↔
    Module.Finite A M ∧ Module.Projective A M
  rw [e.eqv.finite_functor_obj_iff, e.eqv.projective_functor_obj_iff]

section MoritaRestriction
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

private noncomputable def moritaFiniteProjectiveEquivalence (e : MoritaEquivalence R A B) :
    (finiteProjectiveModules A).FullSubcategory ≌ (finiteProjectiveModules B).FullSubcategory :=
  let PB' := finiteProjInUniv.{max u u', u'} B; let PB := finiteProjInUniv.{max u' u, u'} B
  let eMid := e.eqv.congrFullSubcategory (finiteProjInUniv_inverseImage_morita e)
  let eSwap : PB'.FullSubcategory ≌ PB.FullSubcategory :=
    { functor := PB.lift PB'.ι (fun X ↦ X.property), inverse := PB'.lift PB.ι (fun X ↦ X.property)
      unitIso := Iso.refl _, counitIso := Iso.refl _ }
  (uliftFiniteProjFunctor.{u', u} A).asEquivalence.trans
    (eMid.trans (eSwap.trans (uliftFiniteProjFunctor.{u, u'} B).asEquivalence.symm))

private instance (e : MoritaEquivalence R A B) :
    (moritaFiniteProjectiveEquivalence e).functor.Additive := by
  let PB' := finiteProjInUniv.{max u u', u'} B; let PB := finiteProjInUniv.{max u' u, u'} B
  let eMid := e.eqv.congrFullSubcategory (finiteProjInUniv_inverseImage_morita e)
  have : eMid.functor.Additive := inferInstance
  have : (PB.lift PB'.ι (fun X ↦ X.property)).Additive := inferInstance
  dsimp [moritaFiniteProjectiveEquivalence]; infer_instance

private instance (e : MoritaEquivalence R A B) :
    (moritaFiniteProjectiveEquivalence e).functor.Linear R := by
  let PA := finiteProjInUniv.{max u u', u} A
  let PB' := finiteProjInUniv.{max u u', u'} B; let PB := finiteProjInUniv.{max u' u, u'} B
  let hInv := finiteProjInUniv_inverseImage_morita e
  let eMid : PA.FullSubcategory ≌ PB'.FullSubcategory := e.eqv.congrFullSubcategory hInv
  have : eMid.functor.Linear R :=
    ⟨fun f r ↦ ObjectProperty.hom_ext _ (e.eqv.functor.map_smul r f.hom)⟩
  have hLinB : ((uliftFiniteProjFunctor.{u, u'} B).asEquivalence).functor.Linear R :=
    CategoryTheory.ObjectProperty.instLinearLift _ _ _
  have hLinA : ((uliftFiniteProjFunctor.{u', u} A).asEquivalence).functor.Linear R :=
    CategoryTheory.ObjectProperty.instLinearLift _ _ _
  let FSwap : PB'.FullSubcategory ⥤ PB.FullSubcategory := PB.lift PB'.ι (fun X ↦ X.property)
  let GInv : PB.FullSubcategory ⥤ (finiteProjectiveModules B).FullSubcategory :=
    (uliftFiniteProjFunctor.{u, u'} B).asEquivalence.symm.functor
  have : GInv.Linear R := (uliftFiniteProjFunctor.{u, u'} B).asEquivalence.inverseLinear R
  have : (FSwap ⋙ GInv).Linear R := Functor.instLinearComp FSwap GInv
  have : (eMid.functor ⋙ FSwap ⋙ GInv).Linear R := Functor.instLinearComp eMid.functor _
  dsimp [moritaFiniteProjectiveEquivalence]
  exact Functor.instLinearComp (uliftFiniteProjFunctor.{u', u} A).asEquivalence.functor _

end MoritaRestriction
end ClassicalMoritaAndConverse
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section ClassicalMoritaAndConverse
section MoritaRestriction
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- **Classical Morita to Derived Morita Equivalence**: every `e : MoritaEquivalence R A B` across
arbitrary universes lifts degreewise to `DerivedMoritaEquivalence R A B`. -/
noncomputable def DerivedMoritaEquivalence.ofMoritaEquivalence (e : MoritaEquivalence R A B) :
    DerivedMoritaEquivalence R A B where
  eqv := (moritaFiniteProjectiveEquivalence e).mapHomotopyCategoryBounded
  commShift := inferInstance
  isTriangulated := inferInstance
  linear := inferInstance

/-- Any `R`-algebra isomorphism `f : A ≃ₐ[R] B` induces `DerivedMoritaEquivalence R A B`. -/
@[expose] noncomputable def DerivedMoritaEquivalence.ofAlgEquiv (f : A ≃ₐ[R] B) :
    DerivedMoritaEquivalence R A B :=
  DerivedMoritaEquivalence.ofMoritaEquivalence (MoritaEquivalence.ofAlgEquiv f)

theorem DerivedMoritaEquivalence.ofAlgEquiv_def (f : A ≃ₐ[R] B) :
    DerivedMoritaEquivalence.ofAlgEquiv f =
      DerivedMoritaEquivalence.ofMoritaEquivalence (MoritaEquivalence.ofAlgEquiv f) := rfl

/-- Isomorphic `R`-algebras are derived Morita equivalent over `R`. -/
theorem IsDerivedMoritaEquivalent.of_algEquiv (f : A ≃ₐ[R] B) :
    IsDerivedMoritaEquivalent R A B := ⟨DerivedMoritaEquivalence.ofAlgEquiv f⟩
end MoritaRestriction
end ClassicalMoritaAndConverse
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section ClassicalMoritaAndConverse

/-- `ModuleCat.matrixEquivalence A i` upgraded to an `R`-linear
`MoritaEquivalence R A (Matrix ι ι A)` over an arbitrary commutative semiring `R`. -/
@[expose] def moritaEquivalenceMatrixOfCommSemiring
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (i : ι) : MoritaEquivalence R A (Matrix ι ι A) where
  eqv := ModuleCat.matrixEquivalence A i
  linear := by
    rw [ModuleCat.matrixEquivalence_functor]
    refine ⟨fun {X Y} f r ↦ ModuleCat.hom_ext <| LinearMap.ext fun (v : ι → X) ↦ funext fun j ↦ ?_⟩
    change (r • f.hom) (v j) = ((algebraMap R (Matrix ι ι A) r) • (f.hom.mapMatrixModule ι v)) j
    simp [Matrix.algebraMap_matrix_apply]

@[simp, grind =] theorem moritaEquivalenceMatrixOfCommSemiring_eqv
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (i : ι) :
    (moritaEquivalenceMatrixOfCommSemiring R A i).eqv = ModuleCat.matrixEquivalence A i := rfl
end ClassicalMoritaAndConverse
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section ClassicalMoritaAndConverse

/-- **Matrix Derived Morita Equivalence**: `A` and `Matrix (Fin n) (Fin n) A` (`[NeZero n]`) are
`R`-linearly derived Morita equivalent over any commutative semiring `R`. -/
@[expose] noncomputable def DerivedMoritaEquivalence.matrix
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] (n : ℕ) [NeZero n] :
    DerivedMoritaEquivalence R A (Matrix (Fin n) (Fin n) A) :=
  DerivedMoritaEquivalence.ofMoritaEquivalence
    (moritaEquivalenceMatrixOfCommSemiring R A (0 : Fin n))

theorem DerivedMoritaEquivalence.matrix_def
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] (n : ℕ) [NeZero n] :
    DerivedMoritaEquivalence.matrix R A n = DerivedMoritaEquivalence.ofMoritaEquivalence
      (moritaEquivalenceMatrixOfCommSemiring R A (0 : Fin n)) := rfl

/-- Existence form of matrix derived Morita equivalence: `A ≃_{der, R} M_n(A)` for `n ≥ 1`. -/
theorem IsDerivedMoritaEquivalent.matrix
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] (n : ℕ) [NeZero n] :
    IsDerivedMoritaEquivalent R A (Matrix (Fin n) (Fin n) A) :=
  ⟨DerivedMoritaEquivalence.matrix R A n⟩

namespace TiltingRealization
variable {R : Type w} [CommSemiring R]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C] [Pretriangulated C]
  [IsTriangulated C] [IsIdempotentComplete C]

/-- **Rickard–Keller Converse Realization (`C ≌ K^b(proj-A)`)** along `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
noncomputable abbrev equivBoundedProjectiveOfAlgEquiv [Linear R C]
    {A : Type u'} [Ring A] [Algebra R A] {T : C} (hT : IsTilting T)
    (real : TiltingRealization T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    C ≌ HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory :=
  (real.equivBoundedProjective hT).trans (DerivedMoritaEquivalence.ofAlgEquiv φ.symm).eqv

/-- `(real.equivBoundedProjectiveOfAlgEquiv hT φ).functor` is `R`-linear. -/
instance instLinearEquivBoundedProjectiveOfAlgEquivFunctor [Linear R C]
    {A : Type u'} [Ring A] [Algebra R A] {T : C} (hT : IsTilting T)
    (real : TiltingRealization T) [real.functor.Linear R] (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (real.equivBoundedProjectiveOfAlgEquiv hT φ).functor.Linear R := Functor.instLinearComp _ _

/-- **Rickard–Keller Converse Realization (`C ≌ Perf(A)`)** along `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
noncomputable abbrev equivPerfectOfAlgEquiv [Linear R C]
    {A : Type u'} [Ring A] [Algebra R A] [HasDerivedCategory.{w₁} (ModuleCat.{u'} A)]
    {T : C} (hT : IsTilting T) (real : TiltingRealization T)
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : C ≌ ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) :=
  (real.equivBoundedProjectiveOfAlgEquiv hT φ).trans (boundedProjectiveEquivPerfect A)

/-- `(real.equivPerfectOfAlgEquiv hT φ).functor` is `R`-linear. -/
instance instLinearEquivPerfectOfAlgEquivFunctor [Linear R C]
    {A : Type u'} [Ring A] [Algebra R A] [HasDerivedCategory.{w₁} (ModuleCat.{u'} A)]
    {T : C} (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (real.equivPerfectOfAlgEquiv hT φ).functor.Linear R := Functor.instLinearComp _ _
end TiltingRealization

private theorem isTriangulated_equivBoundedProjectiveOfAlgEquiv_inverse {R : Type w}
    [CommSemiring R] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C] [Pretriangulated C]
    [IsTriangulated C] [IsIdempotentComplete C] [Linear R C]
    {A : Type u'} [Ring A] [Algebra R A] {T : C} (hT : IsTilting T)
    (real : TiltingRealization T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    let _ := real.isEquivalence hT
    let _ := (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShiftInverse ℤ
    (real.equivBoundedProjectiveOfAlgEquiv hT φ).inverse.IsTriangulated := by
  let _ := real.isEquivalence hT
  let G₁ := (real.equivBoundedProjective hT).functor
  let G₂ := (DerivedMoritaEquivalence.ofAlgEquiv φ.symm).eqv.functor
  have hFwd : (real.equivBoundedProjectiveOfAlgEquiv hT φ).functor.IsTriangulated :=
    Functor.IsTriangulated.instComp (F := G₁) (G := G₂)
  let _ := (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShiftInverse ℤ
  have : (real.equivBoundedProjectiveOfAlgEquiv hT φ).CommShift ℤ :=
    (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShift_of_functor ℤ
  have : (real.equivBoundedProjectiveOfAlgEquiv hT φ).IsTriangulated :=
    Equivalence.IsTriangulated.mk' _ hFwd
  infer_instance

namespace DerivedMoritaEquivalence
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- **Derived Morita Realization from a Tilting Complex in `K^b(proj-B)`**. -/
@[expose] noncomputable def ofTiltingRealization
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : DerivedMoritaEquivalence R A B where
  eqv := (real.equivBoundedProjectiveOfAlgEquiv hT φ).symm
  commShift := by
    let _ := real.isEquivalence hT
    exact (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShiftInverse ℤ
  isTriangulated := by exact isTriangulated_equivBoundedProjectiveOfAlgEquiv_inverse hT real φ
  linear := by exact (real.equivBoundedProjectiveOfAlgEquiv hT φ).inverseLinear R

@[simp, grind =] theorem ofTiltingRealization_eqv
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (ofTiltingRealization hT real φ).eqv = (real.equivBoundedProjectiveOfAlgEquiv hT φ).symm := rfl

/-- **Derived Morita Realization from a Tilting Complex in `Perf(B)`**. -/
@[expose] noncomputable def ofPerfectTiltingRealization [HasDerivedCategory.{w₁} (ModuleCat.{u'} B)]
    {T : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B)}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : DerivedMoritaEquivalence R A B where
  eqv := (real.equivBoundedProjectiveOfAlgEquiv hT φ).symm.trans
    (boundedProjectiveEquivPerfect B).symm
  commShift := by
    let _ := real.isEquivalence hT
    let _ := (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShiftInverse ℤ; infer_instance
  isTriangulated := by
    let _ := real.isEquivalence hT
    let _ := (real.equivBoundedProjectiveOfAlgEquiv hT φ).commShiftInverse ℤ
    have := isTriangulated_equivBoundedProjectiveOfAlgEquiv_inverse hT real φ
    exact Functor.IsTriangulated.instComp
      (F := (real.equivBoundedProjectiveOfAlgEquiv hT φ).inverse)
      (G := (boundedProjectiveEquivPerfect B).inverse)
  linear := by
    let _ : (real.equivBoundedProjectiveOfAlgEquiv hT φ).symm.functor.Linear R :=
      (real.equivBoundedProjectiveOfAlgEquiv hT φ).inverseLinear R
    let _ : (boundedProjectiveEquivPerfect B).symm.functor.Linear R :=
      (boundedProjectiveEquivPerfect B).inverseLinear R
    exact Functor.instLinearComp _ _

@[simp, grind =] theorem ofPerfectTiltingRealization_eqv
    [HasDerivedCategory.{w₁} (ModuleCat.{u'} B)]
    {T : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B)}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (ofPerfectTiltingRealization hT real φ).eqv =
      (real.equivBoundedProjectiveOfAlgEquiv hT φ).symm.trans
        (boundedProjectiveEquivPerfect B).symm := rfl
end DerivedMoritaEquivalence

namespace IsDerivedMoritaEquivalent
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Existence form of `DerivedMoritaEquivalence.ofTiltingRealization` on `K^b(proj-B)`. -/
theorem of_tiltingRealization
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : IsDerivedMoritaEquivalent R A B :=
  ⟨DerivedMoritaEquivalence.ofTiltingRealization hT real φ⟩

/-- Existence form of `DerivedMoritaEquivalence.ofPerfectTiltingRealization` on `Perf(B)`. -/
theorem of_perfectTiltingRealization [HasDerivedCategory.{w₁} (ModuleCat.{u'} B)]
    {T : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B)}
    (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : IsDerivedMoritaEquivalent R A B :=
  ⟨DerivedMoritaEquivalence.ofPerfectTiltingRealization hT real φ⟩
end IsDerivedMoritaEquivalent
end ClassicalMoritaAndConverse
end PaperLib.RingTheory.Morita

/-- Classical `R`-Morita equivalence implies `R`-linear derived Morita equivalence across arbitrary
universes over any commutative semiring `R`. -/
theorem IsMoritaEquivalent.isDerivedMoritaEquivalent
    {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (h : IsMoritaEquivalent R A B) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent R A B :=
  h.cond.map PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofMoritaEquivalence
