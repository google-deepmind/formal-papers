module

public import PaperLib.RingTheory.DerivedMorita.Beilinson
public import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence

import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation

/-!
# Tilting Realizations, Derived Morita Equivalence, and Abstract Tilting Equivalence

We introduce the degree-zero tilting generator `T[0]` in `K^b(add(T))`, tilting realizations
`PaperLib.RingTheory.Morita.TiltingRealization`, `R`-linear derived Morita equivalences
`PaperLib.RingTheory.Morita.DerivedMoritaEquivalence` and
`PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent` over an arbitrary commutative semiring `R`,
and prove the abstract Rickard–Keller tilting realization theorem identifying `K^b(proj-(End T)ᵐᵒᵖ)`
and `Perf((End T)ᵐᵒᵖ)` with `thick_C(T)` (and with `C` whenever `T` is tilting).

## Main declarations

* `PaperLib.RingTheory.Morita.additiveClosureSingleZeroObj`,
  `PaperLib.RingTheory.Morita.isPretilting_additiveClosureSingleZero`,
  `PaperLib.RingTheory.Morita.isClassicalTriangulatedGenerator_additiveClosureSingleZero`,
  `PaperLib.RingTheory.Morita.isTilting_additiveClosureSingleZero`: the degree-zero tilting
  generator `T[0]` in `K^b(add(T))`.
* `PaperLib.RingTheory.Morita.TiltingRealization`,
  `PaperLib.RingTheory.Morita.TiltingRealization.endRingEquiv`,
  `PaperLib.RingTheory.Morita.TiltingRealization.endAlgEquiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent`,
  `PaperLib.RingTheory.Morita.isDerivedMoritaEquivalent_iff`: tilting realizations and
  `R`-linear derived Morita equivalences across arbitrary universes.
* `PaperLib.RingTheory.Morita.TiltingRealization.isShiftedHomBijective_singleZero`,
  `PaperLib.RingTheory.Morita.TiltingRealization.fullyFaithful`,
  `PaperLib.RingTheory.Morita.TiltingRealization.essImage_eq_triangEnvelope`,
  `PaperLib.RingTheory.Morita.TiltingRealization.equivTriangEnvelope`,
  `PaperLib.RingTheory.Morita.TiltingRealization.boundedProjectiveEquivTriangEnvelope`,
  `PaperLib.RingTheory.Morita.TiltingRealization.perfectEquivTriangEnvelope`,
  `PaperLib.RingTheory.Morita.TiltingRealization.isEquivalence`,
  `PaperLib.RingTheory.Morita.TiltingRealization.toEquivalence`,
  `PaperLib.RingTheory.Morita.TiltingRealization.equivBoundedProjective`,
  `PaperLib.RingTheory.Morita.TiltingRealization.equivPerfect`:
  abstract Rickard–Keller tilting realization theorem.

## References

* J. Rickard, *Morita Theory for Derived Categories*, J. London Math. Soc. (2) 39 (1989),
  436–456.
* A. A. Beilinson, *Coherent sheaves on $\mathbf{P}^n$ and problems of linear algebra*,
  Functional Anal. Appl. 12 (1978), 214–216.
* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), 63–102.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*,
  Cambridge University Press, 1988.
* A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer, 2014.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open TauCeti CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject
open scoped ModuleCat.Algebra

universe w w₁ v u u'

/-! ### 1. Tilting Realizations and Derived Morita Equivalence Definitions -/

namespace PaperLib.RingTheory.Morita
section SingleZeroGenerator
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasFiniteBiproducts C]

/-- The degree-zero single complex `T[0]` inside `K^b(add(T))` associated to `T : C`. -/
@[expose] noncomputable def additiveClosureSingleZeroObj (T : C) :
    HomotopyCategory.Bounded (additiveClosure T).FullSubcategory :=
  (HomotopyCategory.Bounded.singleFunctor (additiveClosure T).FullSubcategory 0).obj
    (additiveClosureSelfObj T)

theorem additiveClosureSingleZeroObj_def (T : C) :
    additiveClosureSingleZeroObj T = (HomotopyCategory.Bounded.singleFunctor
      (additiveClosure T).FullSubcategory 0).obj (additiveClosureSelfObj T) := rfl

/-- Inside `K^b(add(T))`, the degree-zero generator `T[0]` is pretilting. -/
theorem isPretilting_additiveClosureSingleZero (T : C) :
    IsPretilting (additiveClosureSingleZeroObj T) := by
  rw [additiveClosureSingleZeroObj_def,
    ← isPretilting_map_iff (HomotopyCategory.Bounded.ι (additiveClosure T).FullSubcategory)]
  exact (isPretilting_iff_of_iso ((HomotopyCategory.Bounded.singleFunctorCompιIso
      (additiveClosure T).FullSubcategory 0).app (additiveClosureSelfObj T))).mpr
    (HomotopyCategory.isPretilting_singleFunctor_obj (additiveClosureSelfObj T) 0)

/-- Inside `K^b(add(T))`, the singleton `{T[0]}` is a classical triangulated generator. -/
theorem isClassicalTriangulatedGenerator_additiveClosureSingleZero (T : C) :
    (ObjectProperty.singleton
      (additiveClosureSingleZeroObj T)).IsClassicalTriangulatedGenerator := by
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  let S₀ := HomotopyCategory.Bounded.singleFunctor (additiveClosure T).FullSubcategory 0
  let Env := (ObjectProperty.singleton (additiveClosureSingleZeroObj T)).triangEnvelope
  have : (ObjectProperty.singleton (additiveClosureSingleZeroObj T)).Nonempty :=
    ⟨additiveClosureSingleZeroObj T, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hAddLe : additiveClosure (additiveClosureSingleZeroObj T) ≤ Env :=
    additiveClosure_le_triangEnvelope ((ObjectProperty.singleton _).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl))
  intro K _; obtain ⟨K_bdd, rfl⟩ := HomotopyCategory.Bounded.quotient_obj_surjective K
  refine HomotopyCategory.Bounded.prop_quotient_obj Env K_bdd fun m ↦ ?_
  let Xm := K_bdd.obj.X m; obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.mp Xm.property
  let F : Fin n → (additiveClosure T).FullSubcategory := fun _ ↦ additiveClosureSelfObj T
  let r_mod := r.trans ((additiveClosure T).ι.mapBiproduct F).symm.retract
  let r_sub : Retract Xm (⨁ F) :=
    { i := (additiveClosure T).fullyFaithfulι.preimage r_mod.i
      r := (additiveClosure T).fullyFaithfulι.preimage r_mod.r
      retract := (additiveClosure T).ι.map_injective (by simp [r_mod.retract]) }
  exact hAddLe _ (additiveClosure_iff.mpr ⟨n, ⟨(r_sub.map S₀).trans (S₀.mapBiproduct F).retract⟩⟩)

/-- Inside `K^b(add(T))`, the degree-zero generator `T[0]` is a tilting object. -/
theorem isTilting_additiveClosureSingleZero (T : C) :
    IsTilting (additiveClosureSingleZeroObj T) :=
  (isTilting_iff _).mpr ⟨isPretilting_additiveClosureSingleZero T,
    isClassicalTriangulatedGenerator_additiveClosureSingleZero T⟩
end SingleZeroGenerator

section TiltingRealizationDef
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C] [Pretriangulated C]

/-- A *tilting realization* of `T` in a pretriangulated category `C` with finite biproducts is a
triangulated functor `Ψ : K^b(add(T)) ⥤ C` with `θ : Ψ(T[0]) ≅ T` bijective on `End(T[0])`. -/
structure TiltingRealization (T : C) where
  /-- The underlying realization functor `Ψ : K^b(add(T)) ⥤ C`. -/
  functor : HomotopyCategory.Bounded (additiveClosure T).FullSubcategory ⥤ C
  /-- Compatibility of `functor` with `ℤ`-shifts. -/
  commShift : functor.CommShift ℤ := by infer_instance
  /-- Preservation of distinguished triangles by `functor`. -/
  isTriangulated : functor.IsTriangulated := by infer_instance
  /-- Identification `θ : Ψ(T[0]) ≅ T` of the degree-zero generator image with `T`. -/
  singleZeroIso : functor.obj (additiveClosureSingleZeroObj T) ≅ T
  /-- Bijectivity of `functor.map` on unshifted endomorphisms of `T[0]`. -/
  map_end_bijective : Function.Bijective (functor.map :
    (additiveClosureSingleZeroObj T ⟶ additiveClosureSingleZeroObj T) →
      (functor.obj (additiveClosureSingleZeroObj T) ⟶
        functor.obj (additiveClosureSingleZeroObj T)))

namespace TiltingRealization
attribute [instance] commShift isTriangulated

/-- `real.functor` is additive (inherited from `IsTriangulated`). -/
instance instAdditiveFunctor {T : C} (real : TiltingRealization T) : real.functor.Additive :=
  inferInstance

/-- Ring isomorphism `End_{K^b(add(T))}(T[0]) ≃+* End_C(T)` via `real.functor` and conjugation by
`real.singleZeroIso`. -/
@[expose] noncomputable def endRingEquiv {T : C} (real : TiltingRealization T) :
    End (additiveClosureSingleZeroObj T) ≃+* End T :=
  (RingEquiv.ofBijective (real.functor.mapEndAlgHom ℤ (additiveClosureSingleZeroObj T)).toRingHom
    ((real.functor.mapEndAlgHom_bijective_iff ℤ _).mpr real.map_end_bijective)).trans
    (real.singleZeroIso.conjAlgEquiv ℤ).toRingEquiv

theorem endRingEquiv_def {T : C} (real : TiltingRealization T) :
    real.endRingEquiv = (RingEquiv.ofBijective
      (real.functor.mapEndAlgHom ℤ (additiveClosureSingleZeroObj T)).toRingHom
      ((real.functor.mapEndAlgHom_bijective_iff ℤ _).mpr real.map_end_bijective)).trans
      (real.singleZeroIso.conjAlgEquiv ℤ).toRingEquiv := rfl

@[simp, grind =] theorem endRingEquiv_apply_asHom {T : C} (real : TiltingRealization T)
    (f : End (additiveClosureSingleZeroObj T)) :
    (real.endRingEquiv f).asHom =
      real.singleZeroIso.inv ≫ real.functor.map f.asHom ≫ real.singleZeroIso.hom := by
  rw [endRingEquiv_def, RingEquiv.trans_apply]
  change (real.singleZeroIso.conjAlgEquiv ℤ
      (real.functor.mapEndAlgHom ℤ (additiveClosureSingleZeroObj T) f)).asHom = _
  rw [Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom, Functor.mapEndAlgHom_asHom]

/-- `R`-algebra isomorphism `End_{K^b(add(T))}(T[0]) ≃ₐ[R] End_C(T)` induced by an `R`-linear
tilting realization `real` over a commutative semiring `R`. -/
@[expose] noncomputable def endAlgEquiv (R : Type w) [CommSemiring R] [Linear R C] {T : C}
    (real : TiltingRealization T) [real.functor.Linear R] :
    End (additiveClosureSingleZeroObj T) ≃ₐ[R] End T :=
  (AlgEquiv.ofBijective (real.functor.mapEndAlgHom R (additiveClosureSingleZeroObj T))
    ((real.functor.mapEndAlgHom_bijective_iff R _).mpr real.map_end_bijective)).trans
    (real.singleZeroIso.conjAlgEquiv R)

theorem endAlgEquiv_def (R : Type w) [CommSemiring R] [Linear R C] {T : C}
    (real : TiltingRealization T) [real.functor.Linear R] :
    real.endAlgEquiv R = (AlgEquiv.ofBijective
      (real.functor.mapEndAlgHom R (additiveClosureSingleZeroObj T))
      ((real.functor.mapEndAlgHom_bijective_iff R _).mpr real.map_end_bijective)).trans
      (real.singleZeroIso.conjAlgEquiv R) := rfl

@[simp, grind =] theorem endAlgEquiv_apply_asHom (R : Type w) [CommSemiring R] [Linear R C] {T : C}
    (real : TiltingRealization T) [real.functor.Linear R]
    (f : End (additiveClosureSingleZeroObj T)) :
    (real.endAlgEquiv R f).asHom =
      real.singleZeroIso.inv ≫ real.functor.map f.asHom ≫ real.singleZeroIso.hom := by
  rw [endAlgEquiv_def, AlgEquiv.trans_apply]
  change (real.singleZeroIso.conjAlgEquiv R
      (real.functor.mapEndAlgHom R (additiveClosureSingleZeroObj T) f)).asHom = _
  rw [Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom, Functor.mapEndAlgHom_asHom]

@[simp, grind =] theorem endAlgEquiv_toRingEquiv (R : Type w) [CommSemiring R] [Linear R C] {T : C}
    (real : TiltingRealization T) [real.functor.Linear R] :
    (real.endAlgEquiv R).toRingEquiv = real.endRingEquiv := by
  ext f : 2; exact (real.endAlgEquiv_apply_asHom R f).trans (real.endRingEquiv_apply_asHom f).symm
end TiltingRealization
end TiltingRealizationDef

section DerivedMoritaDef
/-- An *`R`-linear derived Morita equivalence* between two `R`-algebras `A` and `B` over a
commutative semiring `R` is an `R`-linear triangulated equivalence `K^b(proj-A) ≌ K^b(proj-B)`. -/
structure DerivedMoritaEquivalence (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] where
  /-- The underlying equivalence `K^b(proj-A) ≌ K^b(proj-B)`. -/
  eqv : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory ≌
    HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory
  /-- Compatibility of `eqv.functor` with `ℤ`-shifts. -/
  commShift : eqv.functor.CommShift ℤ := by infer_instance
  /-- Preservation of distinguished triangles by `eqv.functor`. -/
  isTriangulated : eqv.functor.IsTriangulated := by infer_instance
  /-- Scalar `R`-linearity of `eqv.functor`. -/
  linear : eqv.functor.Linear R := by infer_instance

namespace DerivedMoritaEquivalence
attribute [instance] commShift isTriangulated linear
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- `E.eqv.functor` is additive. -/
instance instAdditiveFunctor (E : DerivedMoritaEquivalence R A B) : E.eqv.functor.Additive :=
  inferInstance

/-- `E.eqv.inverse` is additive. -/
instance instAdditiveInverse (E : DerivedMoritaEquivalence R A B) : E.eqv.inverse.Additive :=
  E.eqv.inverse_additive

/-- `E.eqv.inverse` commutes with `ℤ`-shifts via the canonical mate. -/
noncomputable instance instCommShiftInverse (E : DerivedMoritaEquivalence R A B) :
    E.eqv.inverse.CommShift ℤ := E.eqv.commShiftInverse ℤ

/-- `E.eqv` commutes with `ℤ`-shifts as an equivalence. -/
instance instCommShiftEquivalence (E : DerivedMoritaEquivalence R A B) : E.eqv.CommShift ℤ :=
  E.eqv.commShift_of_functor ℤ

/-- `E.eqv` is a triangulated equivalence. -/
instance instIsTriangulatedEquivalence (E : DerivedMoritaEquivalence R A B) :
    E.eqv.IsTriangulated := Equivalence.IsTriangulated.mk' E.eqv inferInstance

/-- `E.eqv.inverse` is a triangulated functor. -/
instance instIsTriangulatedInverse (E : DerivedMoritaEquivalence R A B) :
    E.eqv.inverse.IsTriangulated := inferInstance

/-- `E.eqv.inverse` is `R`-linear. -/
instance instLinearInverse (E : DerivedMoritaEquivalence R A B) : E.eqv.inverse.Linear R :=
  E.eqv.inverseLinear R
end DerivedMoritaEquivalence

/-- Two `R`-algebras `A` and `B` over a commutative semiring `R` are *derived Morita equivalent
over `R`* (`A ≃_{der, R} B`) if there exists an `R`-linear derived Morita equivalence between them.
-/
@[expose] def IsDerivedMoritaEquivalent (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] : Prop :=
  Nonempty (DerivedMoritaEquivalence R A B)

theorem isDerivedMoritaEquivalent_def (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] :
    IsDerivedMoritaEquivalent R A B = Nonempty (DerivedMoritaEquivalence R A B) := rfl

/-- `IsDerivedMoritaEquivalent R A B` holds iff `DerivedMoritaEquivalence R A B` is nonempty. -/
@[simp low, grind =] theorem isDerivedMoritaEquivalent_iff (R : Type w) [CommSemiring R]
    (A : Type u) [Ring A] [Algebra R A] (B : Type u') [Ring B] [Algebra R B] :
    IsDerivedMoritaEquivalent R A B ↔ Nonempty (DerivedMoritaEquivalence R A B) := Iff.rfl
end DerivedMoritaDef

/-! ### 2. Abstract Tilting Realization Theorem -/

section AbstractTiltingRealization
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C] [Pretriangulated C]

namespace TiltingRealization
private instance instNonemptySingleton {D : Type*} [Category* D] (X : D) :
    (ObjectProperty.singleton X).Nonempty := ⟨X, (ObjectProperty.singleton_iff X X).mpr rfl⟩

/-- For pretilting `T : C` and `real : TiltingRealization T`, `(T[0], T[0])` is shifted
`real.functor`-bijective across all integer degrees. -/
theorem isShiftedHomBijective_singleZero {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) :
    real.functor.IsShiftedHomBijective
      (additiveClosureSingleZeroObj T) (additiveClosureSingleZeroObj T) :=
  (real.functor.isShiftedHomBijective_iff_map_bijective_of_isPretilting
    (isPretilting_additiveClosureSingleZero T)
    ((isPretilting_iff_of_iso real.singleZeroIso).mpr hT)).mpr real.map_end_bijective

/-- Bundled full faithfulness of `real.functor : K^b(add(T)) ⥤ C` when `T` is pretilting. -/
noncomputable def fullyFaithful {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) : real.functor.FullyFaithful :=
  real.functor.beilinsonFullyFaithful (isClassicalTriangulatedGenerator_additiveClosureSingleZero T)
    fun X Y hX hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff _ X).mp hX
      obtain rfl := (ObjectProperty.singleton_iff _ Y).mp hY
      exact real.isShiftedHomBijective_singleZero hT

/-- When `T` is pretilting, `real.functor` is full. -/
theorem full {T : C} (hT : IsPretilting T) (real : TiltingRealization T) :
    real.functor.Full := (real.fullyFaithful hT).full

/-- When `T` is pretilting, `real.functor` is faithful. -/
theorem faithful {T : C} (hT : IsPretilting T) (real : TiltingRealization T) :
    real.functor.Faithful := (real.fullyFaithful hT).faithful

section TriangulatedAmbient
variable [IsTriangulated C]

private lemma map_singleton_singleZero_triangEnvelope_eq {T : C} (real : TiltingRealization T) :
    ((ObjectProperty.singleton (additiveClosureSingleZeroObj T)).map real.functor).triangEnvelope =
      (ObjectProperty.singleton T).triangEnvelope := by
  have : ((ObjectProperty.singleton (additiveClosureSingleZeroObj T)).map real.functor).Nonempty :=
    ⟨_, _, (ObjectProperty.singleton_iff _ _).mpr rfl, ⟨Iso.refl _⟩⟩
  refine (le_antisymm ?_ ?_).trans (triangEnvelope_singleton_eq_of_iso real.singleZeroIso)
  · rw [ObjectProperty.triangEnvelope_le_iff]; rintro Y ⟨Z, hZ, ⟨e⟩⟩
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact (ObjectProperty.singleton _).triangEnvelope.prop_of_iso e
      ((ObjectProperty.singleton _).le_triangEnvelope _
        ((ObjectProperty.singleton_iff _ _).mpr rfl))
  · rw [ObjectProperty.triangEnvelope_le_iff]; intro Y hY
    obtain rfl := (ObjectProperty.singleton_iff _ _).mp hY
    exact ((ObjectProperty.singleton _).map real.functor).le_triangEnvelope _
      ⟨_, (ObjectProperty.singleton_iff _ _).mpr rfl, ⟨Iso.refl _⟩⟩

section IdempotentComplete
variable [IsIdempotentComplete C]

private instance instIsIdempotentCompleteBoundedAdditiveClosure (T : C) :
    IsIdempotentComplete (HomotopyCategory.Bounded (additiveClosure T).FullSubcategory) :=
  CategoryTheory.Idempotents.Equivalence.isIdempotentComplete
    (boundedHomotopyProjectivization T).symm inferInstance

/-- **Rickard–Keller Essential Image Characterization**: for pretilting `T : C` in an
idempotent-complete triangulated category `C` with finite biproducts, `real.functor.essImage =
thick_C(T)`. -/
theorem essImage_eq_triangEnvelope {T : C} (hT : IsPretilting T) (real : TiltingRealization T) :
    real.functor.essImage = (ObjectProperty.singleton T).triangEnvelope :=
  (real.functor.essImage_eq_triangEnvelope_map
    (isClassicalTriangulatedGenerator_additiveClosureSingleZero T) fun X Y hX hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff _ X).mp hX
      obtain rfl := (ObjectProperty.singleton_iff _ Y).mp hY
      exact real.isShiftedHomBijective_singleZero hT).trans
    (map_singleton_singleZero_triangEnvelope_eq real)

/-- Functor `K^b(add(T)) ⥤ thick_C(T)` lifting `real.functor` onto its essential image. -/
noncomputable abbrev toTriangEnvelope {T : C} (hT : IsPretilting T) (real : TiltingRealization T) :
    HomotopyCategory.Bounded (additiveClosure T).FullSubcategory ⥤
      ((ObjectProperty.singleton T).triangEnvelope).FullSubcategory :=
  ((ObjectProperty.singleton T).triangEnvelope).lift real.functor fun X ↦ by
    rw [← real.essImage_eq_triangEnvelope hT]; exact real.functor.obj_mem_essImage X

/-- `real.toTriangEnvelope hT` is an equivalence of categories. -/
instance instIsEquivalenceToTriangEnvelope {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) : (real.toTriangEnvelope hT).IsEquivalence := by
  have : (real.toTriangEnvelope hT).EssSurj := by
    rw [ObjectProperty.essSurj_lift_iff, real.essImage_eq_triangEnvelope hT]
  have hFF : (real.toTriangEnvelope hT).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := ((ObjectProperty.singleton T).triangEnvelope).ι)
      (real.fullyFaithful hT)
  have := hFF.full; have := hFF.faithful; exact {}

/-- Triangulated equivalence `K^b(add(T)) ≌ thick_C(T)` induced by a tilting realization `real` of
a pretilting object `T`. -/
noncomputable abbrev equivTriangEnvelope {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) :
    HomotopyCategory.Bounded (additiveClosure T).FullSubcategory ≌
      ((ObjectProperty.singleton T).triangEnvelope).FullSubcategory :=
  (real.toTriangEnvelope hT).asEquivalence

/-- **Rickard–Keller Thick-Subcategory Equivalence (`K^b(proj)`)**: `K^b(proj-(End T)ᵐᵒᵖ) ≌
thick_C(T)` for pretilting `T : C` and `real : TiltingRealization T`. -/
noncomputable abbrev boundedProjectiveEquivTriangEnvelope {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) :
    HomotopyCategory.Bounded (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory ≌
      ((ObjectProperty.singleton T).triangEnvelope).FullSubcategory :=
  (boundedHomotopyProjectivization T).symm.trans (real.equivTriangEnvelope hT)

/-- `(real.boundedProjectiveEquivTriangEnvelope hT).functor` is `R`-linear when `C` and
`real.functor` are `R`-linear. -/
instance instLinearBoundedProjectiveEquivTriangEnvelopeFunctor (R : Type w) [CommSemiring R]
    [Linear R C] {T : C} (hT : IsPretilting T) (real : TiltingRealization T)
    [real.functor.Linear R] :
    (real.boundedProjectiveEquivTriangEnvelope hT).functor.Linear R :=
  let _ : (boundedHomotopyProjectivization T).symm.functor.Linear R :=
    (boundedHomotopyProjectivization T).inverseLinear R
  Functor.instLinearComp _ _

/-- **Rickard–Keller Thick-Subcategory Equivalence (`Perf`)**: `Perf((End T)ᵐᵒᵖ) ≌ thick_C(T)` for
pretilting `T : C` and `real : TiltingRealization T`. -/
noncomputable abbrev perfectEquivTriangEnvelope {T : C} (hT : IsPretilting T)
    (real : TiltingRealization T) [HasDerivedCategory.{w₁} (ModuleCat.{v} (End T)ᵐᵒᵖ)] :
    ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect (End T)ᵐᵒᵖ) ≌
      ((ObjectProperty.singleton T).triangEnvelope).FullSubcategory :=
  (boundedProjectiveEquivPerfect (End T)ᵐᵒᵖ).symm.trans
    (real.boundedProjectiveEquivTriangEnvelope hT)

/-- `(real.perfectEquivTriangEnvelope hT).functor` is `R`-linear when `C` and `real.functor` are
`R`-linear. -/
instance instLinearPerfectEquivTriangEnvelopeFunctor (R : Type w) [CommSemiring R]
    [Linear R C] {T : C} (hT : IsPretilting T) (real : TiltingRealization T)
    [real.functor.Linear R] [HasDerivedCategory.{w₁} (ModuleCat.{v} (End T)ᵐᵒᵖ)] :
    (real.perfectEquivTriangEnvelope hT).functor.Linear R :=
  let _ : (boundedProjectiveEquivPerfect (End T)ᵐᵒᵖ).symm.functor.Linear R :=
    (boundedProjectiveEquivPerfect (End T)ᵐᵒᵖ).inverseLinear R
  Functor.instLinearComp _ _

/-- **Rickard–Keller Tilting Realization Criterion (`IsEquivalence`)**: when `T` is tilting in an
idempotent-complete triangulated category `C` with finite biproducts, `real.functor` is an
equivalence of categories. -/
theorem isEquivalence {T : C} (hT : IsTilting T) (real : TiltingRealization T) :
    real.functor.IsEquivalence :=
  real.functor.isEquivalence_of_beilinson_generator
    (isClassicalTriangulatedGenerator_additiveClosureSingleZero T)
    (by rw [ObjectProperty.isClassicalTriangulatedGenerator_iff,
          triangEnvelope_singleton_eq_of_iso real.singleZeroIso]; exact hT.generates)
    (real.isShiftedHomBijective_singleZero hT.isPretilting)

/-- **Rickard–Keller Tilting Realization Equivalence (`K^b(add(T)) ≌ C`)** when `T` is tilting. -/
noncomputable abbrev toEquivalence {T : C} (hT : IsTilting T) (real : TiltingRealization T) :
    HomotopyCategory.Bounded (additiveClosure T).FullSubcategory ≌ C :=
  let _ : real.functor.IsEquivalence := real.isEquivalence hT
  real.functor.asEquivalence

/-- **Rickard–Keller Tilting Equivalence (`C ≌ K^b(proj-(End T)ᵐᵒᵖ)`)** when `T` is tilting. -/
noncomputable abbrev equivBoundedProjective {T : C} (hT : IsTilting T)
    (real : TiltingRealization T) :
    C ≌ HomotopyCategory.Bounded (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory :=
  (real.toEquivalence hT).symm.trans (boundedHomotopyProjectivization T)

/-- `(real.equivBoundedProjective hT).functor` is `R`-linear when `C` and `real.functor` are
`R`-linear. -/
instance instLinearEquivBoundedProjectiveFunctor (R : Type w) [CommSemiring R] [Linear R C]
    {T : C} (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R] :
    (real.equivBoundedProjective hT).functor.Linear R :=
  let _ : real.functor.IsEquivalence := real.isEquivalence hT
  let _ : (real.toEquivalence hT).symm.functor.Linear R := (real.toEquivalence hT).inverseLinear R
  Functor.instLinearComp _ _

/-- **Rickard–Keller Tilting Equivalence (`C ≌ Perf((End T)ᵐᵒᵖ)`)** when `T` is tilting. -/
noncomputable abbrev equivPerfect {T : C} (hT : IsTilting T) (real : TiltingRealization T)
    [HasDerivedCategory.{w₁} (ModuleCat.{v} (End T)ᵐᵒᵖ)] :
    C ≌ ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect (End T)ᵐᵒᵖ) :=
  (real.equivBoundedProjective hT).trans (boundedProjectiveEquivPerfect (End T)ᵐᵒᵖ)

/-- `(real.equivPerfect hT).functor` is `R`-linear when `C` and `real.functor` are `R`-linear. -/
instance instLinearEquivPerfectFunctor (R : Type w) [CommSemiring R] [Linear R C]
    {T : C} (hT : IsTilting T) (real : TiltingRealization T) [real.functor.Linear R]
    [HasDerivedCategory.{w₁} (ModuleCat.{v} (End T)ᵐᵒᵖ)] :
    (real.equivPerfect hT).functor.Linear R := Functor.instLinearComp _ _
end IdempotentComplete
end TriangulatedAmbient
end TiltingRealization
end AbstractTiltingRealization
end PaperLib.RingTheory.Morita
