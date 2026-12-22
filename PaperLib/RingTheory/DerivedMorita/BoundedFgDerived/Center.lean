module

public import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Morita
public import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.Defs
public import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.GrothendieckGroup
public import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.Projective
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs

import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Morita Lifts Across Derived Levels and Central Actions on Tilting Complexes

This module lifts classical Morita equivalences, `R`-algebra isomorphisms, and matrix equivalences
across `D(Mod-A)`, `D^b(Mod-A)`, and `D^b_{fg}(Mod-A)`, establishes Noetherianity of opposite
finite-dimensional algebras and upper-triangular `2 × 2` matrix algebras `T₂(K)`, builds the
canonical central action `Z(A) → Z(End(T))` on `K^b(proj-A)`, proves its bijectivity on the regular
generator `A[0]` and faithfulness on central idempotents for tilting complexes, and deduces the
connectedness obstruction against a tilting complex on `K × K` with opposite endomorphism ring `K`.

## Main declarations

* `PaperLib.Triangulated.LinearTriangulatedEquivalence.ofMoritaEquivalenceUnbounded`,
  `PaperLib.Triangulated.LinearTriangulatedEquivalence.ofMoritaEquivalenceBounded`,
  `PaperLib.Triangulated.LinearTriangulatedEquivalence.ofMoritaEquivalenceBoundedFg`,
  `TauCeti.isNoetherianRing_mop_of_finite`, `TauCeti.instIsNoetherianRingUpperTriangularTwo`,
  `TauCeti.exists_tilting_of_algEquiv`, `TauCeti.exists_tilting_of_isMoritaEquivalent`,
  `TauCeti.exists_tilting_matrix`.
* `TauCeti.subringCenterToBoundedProjectiveEndCenterRingHom`,
  `TauCeti.centerToBoundedProjectiveEndCenterAlgHom`,
  `TauCeti.centerToBoundedProjectiveEndCenterAlgHom_regular_bijective`,
  `TauCeti.centerToBoundedProjectiveEndCenterAlgHom_eq_zero_iff_of_isIdempotentElem`,
  `TauCeti.not_exists_tilting_prod_self_to_field`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open PaperLib.Triangulated (LinearTriangulatedEquivalence)
open scoped ModuleCat.Algebra
universe w w₁ w₂ u u' u'' v v' v''
namespace TauCeti
open PaperLib.RingTheory.Morita
/-! ### Section 3: standard Lean axioms Morita, Algebra-Isomorphism, and Matrix Lifts -/
section MoritaLifts
variable {R : Type w} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
private lemma isFgCohomology_mapDerivedCategory_of_morita (e : MoritaEquivalence R A B)
    (X : DerivedCategory (ModuleCat.{u} A)) (hX : isFgCohomology A X) :
    isFgCohomology B (e.eqv.functor.mapDerivedCategory.obj X) := fun n ↦ by
  let K := DerivedCategory.Q.objPreimage X
  let isoKX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let F := e.eqv.functor; let isoFX : F.mapDerivedCategory.obj X ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
    F.mapDerivedCategory.mapIso isoKX.symm ≪≫ F.mapDerivedCategoryFactors.app K
  let isoH : (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj
      (F.mapDerivedCategory.obj X) ≅
      F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) :=
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).mapIso isoFX ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) n).app _ ≪≫
      ((K.sc n).mapHomologyIso F) ≪≫
      F.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).symm.app K ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapIso isoKX)
  have : Module.Finite B (F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)) :=
    (e.eqv.finite_functor_obj_iff _).mpr (hX n)
  exact Module.Finite.equiv isoH.symm.toLinearEquiv

/-- Exact `R`-linear Morita equivalences induce `R`-linear derived functors over semiring `R`. -/
theorem linear_mapDerivedCategory_of_morita (e : MoritaEquivalence R A B) :
    e.eqv.mapDerivedCategory.functor.Linear R := by
  have : e.eqv.functor.Linear R := e.linear
  have : e.eqv.functor.mapDerivedCategory.Linear R :=
    (Localization.functor_linear_iff_of_semiring DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{u} A) (.up ℤ)) R
      (e.eqv.functor.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
      e.eqv.functor.mapDerivedCategory).mp inferInstance
  exact Functor.linear_of_iso R (eqToIso e.eqv.mapDerivedCategory_functor.symm)

/-- A Morita equivalence `e` pulls `isBoundedFgDerived B` back to `isBoundedFgDerived A`. -/
theorem isBoundedFgDerived_inverseImage_of_morita (e : MoritaEquivalence R A B) :
    (isBoundedFgDerived B).inverseImage e.eqv.mapDerivedCategory.functor =
      isBoundedFgDerived A := by
  ext X; simp only [ObjectProperty.prop_inverseImage_iff, Equivalence.mapDerivedCategory_functor,
    isBoundedFgDerived_iff]
  constructor
  · intro ⟨hB, hfg⟩
    have hunit : X ≅ e.eqv.inverse.mapDerivedCategory.obj
        (e.eqv.functor.mapDerivedCategory.obj X) := by
      simpa only [Equivalence.mapDerivedCategory_functor, Equivalence.mapDerivedCategory_inverse,
        Functor.comp_obj, Functor.id_obj] using e.eqv.mapDerivedCategory.unitIso.app X
    refine ⟨ObjectProperty.prop_of_iso _ hunit.symm
        (e.eqv.inverse.bounded_mapDerivedCategory _ hB), ObjectProperty.prop_of_iso _ hunit.symm
        (isFgCohomology_mapDerivedCategory_of_morita (e.symm R) _ hfg)⟩
  · intro ⟨hB, hfg⟩
    exact ⟨e.eqv.functor.bounded_mapDerivedCategory X hB,
      isFgCohomology_mapDerivedCategory_of_morita e X hfg⟩
end MoritaLifts
end TauCeti
namespace PaperLib.Triangulated.LinearTriangulatedEquivalence
open TauCeti PaperLib.RingTheory.Morita
section MoritaLifts
variable {R : Type w} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Lift a Morita equivalence `e : MoritaEquivalence R A B` to `D(Mod-A) ≌ D(Mod-B)`. -/
noncomputable def ofMoritaEquivalenceUnbounded
    (e : MoritaEquivalence R A B) :
    LinearTriangulatedEquivalence R (DerivedCategory (ModuleCat.{u} A))
      (DerivedCategory (ModuleCat.{u} B)) where
  eqv := e.eqv.mapDerivedCategory
  linear := linear_mapDerivedCategory_of_morita e

@[simp, grind =] theorem ofMoritaEquivalenceUnbounded_eqv
    (e : MoritaEquivalence R A B) :
    (ofMoritaEquivalenceUnbounded e).eqv =
      e.eqv.mapDerivedCategory := rfl

/-- Lift a Morita equivalence `e : MoritaEquivalence R A B` to `D^b(Mod-A) ≌ D^b(Mod-B)`. -/
noncomputable def ofMoritaEquivalenceBounded
    (e : MoritaEquivalence R A B) :
    LinearTriangulatedEquivalence R (DerivedCategory.Bounded (ModuleCat.{u} A))
      (DerivedCategory.Bounded (ModuleCat.{u} B)) where
  eqv := e.eqv.mapBoundedDerivedCategory
  linear := by
    have : e.eqv.mapDerivedCategory.functor.Linear R := linear_mapDerivedCategory_of_morita e
    have : e.eqv.functor.mapDerivedCategory.Linear R :=
      Functor.linear_of_iso R (eqToIso e.eqv.mapDerivedCategory_functor)
    have : (e.eqv.mapBoundedDerivedCategory.functor ⋙ DerivedCategory.Bounded.ι).Linear R :=
      Functor.linear_of_iso R e.eqv.mapBoundedDerivedCategoryFunctorCompιIso.symm
    exact Functor.linear_of_comp_faithful R _ DerivedCategory.Bounded.ι

@[simp, grind =] theorem ofMoritaEquivalenceBounded_eqv
    (e : MoritaEquivalence R A B) :
    (ofMoritaEquivalenceBounded e).eqv =
      e.eqv.mapBoundedDerivedCategory := rfl

/-- Lift `e : MoritaEquivalence R A B` (Noetherian) to `D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)`. -/
noncomputable def ofMoritaEquivalenceBoundedFg
    [IsNoetherianRing A] [IsNoetherianRing B] (e : MoritaEquivalence R A B) :
    LinearTriangulatedEquivalence R (isBoundedFgDerived A).FullSubcategory
      (isBoundedFgDerived B).FullSubcategory :=
  let eqv := e.eqv.mapDerivedCategory.congrFullSubcategory
    (isBoundedFgDerived_inverseImage_of_morita e)
  let isoι : eqv.functor ⋙ (isBoundedFgDerived B).ι ≅
      (isBoundedFgDerived A).ι ⋙ e.eqv.mapDerivedCategory.functor :=
    Functor.isoWhiskerRight (eqToIso (Equivalence.congrFullSubcategory_functor _ _)) _ ≪≫
      ObjectProperty.liftCompιIso _ _ _
  let _ : eqv.functor.CommShift ℤ := Functor.CommShift.ofComp isoι ℤ
  let _ : NatTrans.CommShift isoι.hom ℤ := Functor.CommShift.ofComp_compatibility _ _
  { eqv := eqv
    commShift := inferInstance
    isTriangulated := by rw [Functor.isTriangulated_iff_comp_right isoι]; infer_instance
    linear := by
      have : e.eqv.mapDerivedCategory.functor.Linear R := linear_mapDerivedCategory_of_morita e
      have : (eqv.functor ⋙ (isBoundedFgDerived B).ι).Linear R := Functor.linear_of_iso R isoι.symm
      exact Functor.linear_of_comp_faithful R _ (isBoundedFgDerived B).ι }
end MoritaLifts
end PaperLib.Triangulated.LinearTriangulatedEquivalence
section IsMoritaEquivalentLifts
variable {R : Type w} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Classical Morita equivalence implies unbounded derived equivalence over `R`. -/
theorem IsMoritaEquivalent.isUnboundedDerivedEquivalent (h : IsMoritaEquivalent R A B) :
    PaperLib.RingTheory.Morita.IsUnboundedDerivedEquivalent R A B :=
  h.cond.map LinearTriangulatedEquivalence.ofMoritaEquivalenceUnbounded

/-- Classical Morita equivalence implies bounded derived equivalence over `R`. -/
theorem IsMoritaEquivalent.isBoundedDerivedEquivalent (h : IsMoritaEquivalent R A B) :
    PaperLib.RingTheory.Morita.IsBoundedDerivedEquivalent R A B :=
  h.cond.map LinearTriangulatedEquivalence.ofMoritaEquivalenceBounded

/-- Classical Morita equivalence implies bounded fg derived equivalence over `R`. -/
theorem IsMoritaEquivalent.isBoundedFgDerivedEquivalent [IsNoetherianRing A] [IsNoetherianRing B]
    (h : IsMoritaEquivalent R A B) :
    PaperLib.RingTheory.Morita.IsBoundedFgDerivedEquivalent R A B :=
  h.cond.map LinearTriangulatedEquivalence.ofMoritaEquivalenceBoundedFg
end IsMoritaEquivalentLifts
namespace TauCeti
open PaperLib.RingTheory.Morita
section AlgEquivLifts
variable {R : Type w} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- An `R`-algebra isomorphism induces an unbounded derived equivalence. -/
theorem IsUnboundedDerivedEquivalent.of_algEquiv (f : A ≃ₐ[R] B) :
    IsUnboundedDerivedEquivalent R A B :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceUnbounded (MoritaEquivalence.ofAlgEquiv f)⟩

/-- An `R`-algebra isomorphism induces a bounded derived equivalence. -/
theorem IsBoundedDerivedEquivalent.of_algEquiv (f : A ≃ₐ[R] B) : IsBoundedDerivedEquivalent R A B :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceBounded (MoritaEquivalence.ofAlgEquiv f)⟩

/-- An `R`-algebra iso between left Noetherian algebras induces `IsBoundedFgDerivedEquivalent`. -/
theorem IsBoundedFgDerivedEquivalent.of_algEquiv [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A ≃ₐ[R] B) : IsBoundedFgDerivedEquivalent R A B :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceBoundedFg (MoritaEquivalence.ofAlgEquiv f)⟩
end AlgEquivLifts
section MatrixLifts
variable (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
  (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (Matrix ι ι A))]
/-- Any `R`-algebra `A` is unbounded derived equivalent to `Matrix ι ι A`. -/
theorem IsUnboundedDerivedEquivalent.matrix : IsUnboundedDerivedEquivalent R A (Matrix ι ι A) :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceUnbounded
    (moritaEquivalenceMatrixOfCommSemiring R A (Classical.arbitrary ι))⟩

/-- Any `R`-algebra `A` is bounded derived equivalent to `Matrix ι ι A`. -/
theorem IsBoundedDerivedEquivalent.matrix : IsBoundedDerivedEquivalent R A (Matrix ι ι A) :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceBounded
    (moritaEquivalenceMatrixOfCommSemiring R A (Classical.arbitrary ι))⟩

/-- Any left Noetherian `R`-algebra `A` is bounded finitely generated derived equivalent to `Matrix
ι ι A`. -/
theorem IsBoundedFgDerivedEquivalent.matrix [IsNoetherianRing A] :
    IsBoundedFgDerivedEquivalent R A (Matrix ι ι A) :=
  ⟨LinearTriangulatedEquivalence.ofMoritaEquivalenceBoundedFg
    (moritaEquivalenceMatrixOfCommSemiring R A (Classical.arbitrary ι))⟩
end MatrixLifts
/-- A finite-dimensional algebra over a field `K` has left Noetherian opposite ring `Aᵐᵒᵖ`. -/
theorem isNoetherianRing_mop_of_finite (K : Type w) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Module.Finite K A] : IsNoetherianRing Aᵐᵒᵖ := by
  have : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K (M := A))
  have : IsNoetherian K Aᵐᵒᵖ := isNoetherian_of_isNoetherianRing_of_finite K Aᵐᵒᵖ
  refine isNoetherianRing_iff.mpr ⟨fun I ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.restrictScalars K)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have : x ∈ I.restrictScalars K := hs ▸ Submodule.subset_span hx; exact this
  · exact Submodule.span_le_restrictScalars K Aᵐᵒᵖ (s : Set Aᵐᵒᵖ) (hs.symm ▸ hx)

/-- Over any commutative Noetherian ring `K`, the upper-triangular matrix algebra `T₂(K)` is
left Noetherian (as a `K`-submodule of the finitely generated `K`-module `M₂(K)`). -/
instance instIsNoetherianRingUpperTriangularTwo (K : Type u) [CommRing K] [IsNoetherianRing K] :
    IsNoetherianRing (UpperTriangularTwo K) := by
  have : IsNoetherian K (Matrix (Fin 2) (Fin 2) K) :=
    isNoetherian_of_isNoetherianRing_of_finite K _
  have : IsNoetherian K (UpperTriangularTwo K) :=
    inferInstanceAs (IsNoetherian K (upperTriangularTwoSubalgebra K).toSubmodule)
  refine isNoetherianRing_iff.mpr ⟨fun I ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.restrictScalars K)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have : x ∈ I.restrictScalars K := hs ▸ Submodule.subset_span hx; exact this
  · have hx' : x ∈ I.restrictScalars K := hx
    exact Submodule.span_le_restrictScalars K (UpperTriangularTwo K)
      (s : Set (UpperTriangularTwo K)) (hs.symm ▸ hx')
section TiltingExistence
section AlgMoritaTilt
variable {R : Type w} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
/-- An `R`-algebra iso `A ≃ₐ[R] B` yields a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_of_algEquiv (f : A ≃ₐ[R] B) :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) := let E := DerivedMoritaEquivalence.ofAlgEquiv f
  ⟨E.tiltingObj, E.isTilting_tiltingObj, ⟨E.endOpAlgEquiv⟩⟩

/-- Morita equivalence `A ~ B` yields a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_of_isMoritaEquivalent (h : IsMoritaEquivalent R A B) :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  h.cond.elim fun e ↦ let E := DerivedMoritaEquivalence.ofMoritaEquivalence e
    ⟨E.tiltingObj, E.isTilting_tiltingObj, ⟨E.endOpAlgEquiv⟩⟩
end AlgMoritaTilt
/-- Matrix algebras `Matrix ι ι A` admit a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_matrix (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules (Matrix ι ι A)).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  let E := DerivedMoritaEquivalence.ofMoritaEquivalence
    (moritaEquivalenceMatrixOfCommSemiring R A (Classical.arbitrary ι))
  ⟨E.tiltingObj, E.isTilting_tiltingObj, ⟨E.endOpAlgEquiv⟩⟩
end TiltingExistence
/-! ### Section 4: Central Action on Tilting Complexes, Base Cases, and Sharpness -/
section CenterRingHom
variable (A : Type u) [Ring A]
/-- The canonical ring homomorphism `Subring.center A →+* Subring.center (End T)` on `K^b(proj-A)`.
-/
noncomputable def subringCenterToBoundedProjectiveEndCenterRingHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    Subring.center A →+* Subring.center (End T) :=
  (CatCenter.evalCenterRingHom T).comp (centerToBoundedProjectiveCatCenterRingHom A)

theorem subringCenterToBoundedProjectiveEndCenterRingHom_def
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    subringCenterToBoundedProjectiveEndCenterRingHom A T =
      (CatCenter.evalCenterRingHom T).comp (centerToBoundedProjectiveCatCenterRingHom A) := rfl

@[simp, grind =] theorem subringCenterToBoundedProjectiveEndCenterRingHom_coe_apply_asHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (z : Subring.center A) :
    ((subringCenterToBoundedProjectiveEndCenterRingHom A T z : End T)).asHom =
      (centerToBoundedProjectiveCatCenterRingHom A z).app T := rfl
end CenterRingHom
section CenterAlgHom
variable (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
/-- The canonical `R`-algebra homomorphism `Subalgebra.center R A →ₐ[R] Subalgebra.center R (End
T)` for any object `T ∈ K^b(proj-A)`. -/
noncomputable def centerToBoundedProjectiveEndCenterAlgHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    Subalgebra.center R A →ₐ[R] Subalgebra.center R (End T) where
  toFun z := ⟨((subringCenterToBoundedProjectiveEndCenterRingHom A T
      ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩) : End
          T),
    Subalgebra.mem_center_iff.mpr fun g ↦
      Subring.mem_center_iff.mp (subringCenterToBoundedProjectiveEndCenterRingHom A T
        ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property
            a⟩).property g⟩
  map_one' := Subtype.ext <| congrArg Subtype.val
    (map_one (subringCenterToBoundedProjectiveEndCenterRingHom A T))
  map_zero' := Subtype.ext <| congrArg Subtype.val
    (map_zero (subringCenterToBoundedProjectiveEndCenterRingHom A T))
  map_mul' z₁ z₂ := Subtype.ext <| congrArg Subtype.val
    (map_mul (subringCenterToBoundedProjectiveEndCenterRingHom A T)
      ⟨z₁.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z₁.property a⟩
      ⟨z₂.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z₂.property a⟩)
  map_add' z₁ z₂ := Subtype.ext <| congrArg Subtype.val
    (map_add (subringCenterToBoundedProjectiveEndCenterRingHom A T)
      ⟨z₁.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z₁.property a⟩
      ⟨z₂.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z₂.property a⟩)
  commutes' r := by
    apply Subtype.ext; apply End.ext
    let c : Subring.center A := ⟨algebraMap R A r, Subring.mem_center_iff.mpr fun a ↦
      (Algebra.commutes r a).symm⟩
    have hsmul : (centerToBoundedProjectiveCatCenterRingHom A c).app T = r • 𝟙 T := by
      rw [centerToBoundedProjectiveCatCenterRingHom_apply_app]; apply ObjectProperty.hom_ext
      change c • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as) =
        r • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as)
      have hcm : c • 𝟙 T.obj.as = r • 𝟙 T.obj.as := by
        apply HomologicalComplex.hom_ext; intro n; apply ObjectProperty.hom_ext
        exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ algebraMap_smul A r x
      rw [← CategoryTheory.Functor.map_smul, ← CategoryTheory.Functor.map_smul, hcm]
    have hr : (algebraMap R (Subalgebra.center R (End T)) r).val.asHom = r • 𝟙 T := by
      rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, Subalgebra.coe_one, End.smul_asHom,
        End.one_asHom]
    have hc_eq : (⟨(algebraMap R (Subalgebra.center R A) r : A),
        Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp
          (algebraMap R (Subalgebra.center R A) r).property a⟩ : Subring.center A) = c :=
      Subtype.ext (by rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, Subalgebra.coe_one,
        Algebra.smul_def, mul_one])
    change (centerToBoundedProjectiveCatCenterRingHom A _).app T =
      (algebraMap R (Subalgebra.center R (End T)) r).val.asHom
    rw [hc_eq, hr, hsmul]

theorem centerToBoundedProjectiveEndCenterAlgHom_coe_apply
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (z : Subalgebra.center R A) :
    (centerToBoundedProjectiveEndCenterAlgHom R A T z : End T) =
      (subringCenterToBoundedProjectiveEndCenterRingHom A T
        ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩ :
            End T) := rfl

@[simp, grind =] theorem centerToBoundedProjectiveEndCenterAlgHom_coe_apply_asHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (z : Subalgebra.center R A) :
    ((centerToBoundedProjectiveEndCenterAlgHom R A T z : End T)).asHom =
      (centerToBoundedProjectiveCatCenterRingHom A
        ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩).app
            T := rfl

/-- On the regular generator `A[0]`, the central action `Z(A) → Z(End(A[0]))` is bijective. -/
theorem centerToBoundedProjectiveEndCenterAlgHom_regular_bijective :
    Function.Bijective
      (centerToBoundedProjectiveEndCenterAlgHom R A (boundedProjectiveRegularGenerator A)) := by
  let φ := boundedProjectiveRegularEndOpAlgEquiv A R
  let ψ := centerToBoundedProjectiveEndCenterAlgHom R A (boundedProjectiveRegularGenerator A)
  have hcomp : ∀ z : Subalgebra.center R A, (ψ z : End (boundedProjectiveRegularGenerator A)) =
      (φ z.val).unop := fun z ↦ by
    apply End.ext; rw [centerToBoundedProjectiveEndCenterAlgHom_coe_apply_asHom]
    let c : Subring.center A := ⟨z.val, Subring.mem_center_iff.mpr fun a ↦
      Subalgebra.mem_center_iff.mp z.property a⟩
    have happ := congrArg (fun η ↦ η.app (finiteProjectiveRegularObj A))
      (pullback_singleFunctor_centerToBoundedProjective (A := A) c)
    rw [boundedProjectiveRegularEndOpAlgEquiv_apply]
    have hmap : ((HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory
        0).map (((finiteProjectiveCatCenterRingEquiv A).symm c).app
          (finiteProjectiveRegularObj A))) = (centerToBoundedProjectiveCatCenterRingHom A c).app
          (boundedProjectiveRegularGenerator A) := by
      rw [← happ, Functor.map_pullbackCatCenterRingHom_app]; rfl
    rw [← hmap]; congr 1; apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext <| LinearMap.ext fun (x : A) ↦
        (Subalgebra.mem_center_iff.mp z.property x).symm
  refine ⟨fun z₁ z₂ h ↦ Subtype.ext (φ.injective (MulOpposite.unop_injective
      (by rw [← hcomp z₁, ← hcomp z₂, h]))), fun f ↦ ?_⟩
  let a : A := φ.symm (MulOpposite.op f.val)
  have ha_mem : a ∈ Subalgebra.center R A := Subalgebra.mem_center_iff.mpr fun x ↦ by
    apply φ.injective; apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
      show (φ a).unop = f.val by simp [a]]
    exact (Subalgebra.mem_center_iff.mp f.property (φ x).unop).symm
  exact ⟨⟨a, ha_mem⟩, Subtype.ext (by rw [hcomp]; simp [a])⟩

/-- If `T` is a tilting complex in `K^b(proj-A)` and `z ∈ Z(A)` is a central idempotent, then `z`
acts by `0` on `T` if and only if `z = 0`. -/
theorem centerToBoundedProjectiveEndCenterAlgHom_eq_zero_iff_of_isIdempotentElem
    {T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory}
    (hT : IsTilting T) {z : Subalgebra.center R A} (hz : IsIdempotentElem z) :
    centerToBoundedProjectiveEndCenterAlgHom R A T z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    let c : Subring.center A := ⟨z.val, Subring.mem_center_iff.mpr fun a ↦
      Subalgebra.mem_center_iff.mp z.property a⟩
    let ε := centerToBoundedProjectiveCatCenterRingHom A c
    have hc : IsIdempotentElem c := Subtype.ext (congrArg Subtype.val hz)
    have hε : IsIdempotentElem ε := hc.map (centerToBoundedProjectiveCatCenterRingHom A)
    have hε0 : ε = 0 := by
      apply End.ext; apply NatTrans.ext; funext X
      have hX : (ObjectProperty.singleton T).triangEnvelope X := by
        rw [(ObjectProperty.isClassicalTriangulatedGenerator_iff _).mp hT.generates]; trivial
      exact CatCenter.app_eq_zero_of_triangEnvelope (P := ObjectProperty.singleton T) hε
        (fun Y hY ↦ by
          rcases (ObjectProperty.singleton_iff _ _).mp hY with rfl
          exact (centerToBoundedProjectiveEndCenterAlgHom_coe_apply_asHom R A T z).symm.trans
            (congrArg (fun u : Subalgebra.center R (End T) ↦ u.val.asHom) h0)) hX
    exact Subtype.ext (congrArg Subtype.val
      (centerToBoundedProjectiveCatCenterRingHom_injective A (hε0.trans (map_zero _).symm)))
  · intro h0; rw [h0, map_zero]
end CenterAlgHom
/-- Connectedness obstruction: no tilting `T ∈ K^b(proj-(K × K))` has `(End T)ᵐᵒᵖ ≃+* K`
(in particular, no `K`-algebra isomorphism `K ≃ₐ[K] (End T)ᵐᵒᵖ`). -/
theorem not_exists_tilting_prod_self_to_field (K : Type u) [Field K] :
    ¬ ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules (K × K)).FullSubcategory,
      IsTilting T ∧ Nonempty (K ≃+* (End T)ᵐᵒᵖ) := by
  rintro ⟨T, hT, ⟨e⟩⟩
  let z : Subalgebra.center K (K × K) := ⟨(1, 0), Subalgebra.mem_center_iff.mpr fun p ↦ by
    ext <;> simp⟩
  have hz : IsIdempotentElem z := Subtype.ext (by ext <;> simp [z])
  let φ := centerToBoundedProjectiveEndCenterAlgHom K (K × K) T
  let f : K := e.symm (MulOpposite.op (φ z).val)
  have hf : f * f = f := by
    change e.symm (MulOpposite.op (φ z).val) * e.symm (MulOpposite.op (φ z).val) =
      e.symm (MulOpposite.op (φ z).val)
    rw [← map_mul, ← MulOpposite.op_mul]
    exact congrArg (fun u : Subalgebra.center K (End T) ↦ e.symm (MulOpposite.op u.val)) (hz.map φ)
  rcases mul_eq_zero.mp (show f * (f - 1) = 0 by rw [mul_sub, mul_one, hf, sub_self]) with hf0 | hf1
  · have hφ0 : φ z = 0 := Subtype.ext (MulOpposite.op_injective (by simpa [f] using congrArg e hf0))
    exact one_ne_zero (congrArg (fun u : Subalgebra.center K (K × K) ↦ u.val.1)
      ((centerToBoundedProjectiveEndCenterAlgHom_eq_zero_iff_of_isIdempotentElem
        K (K × K) hT hz).mp hφ0))
  · have hφ1 : φ z = 1 := Subtype.ext (MulOpposite.op_injective
      (by simpa [f] using congrArg e (sub_eq_zero.mp hf1)))
    have h1z : IsIdempotentElem (1 - z) := Subtype.ext (by ext <;> simp [z])
    have hz1 : 1 - z = 0 :=
      (centerToBoundedProjectiveEndCenterAlgHom_eq_zero_iff_of_isIdempotentElem
        K (K × K) hT h1z).mp (by rw [map_sub, map_one, hφ1, sub_self])
    have h2 := congrArg (fun u : Subalgebra.center K (K × K) ↦ u.val.2) hz1; simp [z] at h2
end TauCeti
