module

public import PaperLib.CategoryTheory.Triangulated.LinearEquivalence
public import PaperLib.RingTheory.Morita.TiltingComplex.Defs

/-!
# Derived Equivalence Levels and Bounded Finitely Generated Derived Categories

This module defines the unbounded, bounded, and bounded finitely generated derived equivalence
relations (`D(Mod-A)`, `D^b(Mod-A)`, `D^b_{fg}(Mod-A)`) using
`PaperLib.Triangulated.LinearTriangulatedEquivalence`, the canonical embedding
`K^b(proj-A) ⥤ D^b_{fg}(Mod-A)` over left Noetherian rings, and explicit separating witnesses
between `D(Mod-A)`, `D^b(Mod-A)`, and `D^b_{fg}(Mod-A)`.

## Main declarations

* `PaperLib.RingTheory.Morita.IsUnboundedDerivedEquivalent`,
  `PaperLib.RingTheory.Morita.IsBoundedDerivedEquivalent`,
  `PaperLib.RingTheory.Morita.isFgCohomology`,
  `PaperLib.RingTheory.Morita.isBoundedFgDerived`,
  `PaperLib.RingTheory.Morita.boundedProjectiveToBoundedFgDerived`,
  `PaperLib.RingTheory.Morita.boundedFgDerivedRegularObj`,
  `PaperLib.RingTheory.Morita.boundedFgDerivedRegularEndOpAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsBoundedFgDerivedEquivalent`.
* `PaperLib.RingTheory.Morita.constCochainComplex`,
  `PaperLib.RingTheory.Morita.not_isBounded_constCochainComplex`,
  `PaperLib.RingTheory.Morita.not_isBoundedFgDerived_constCochainComplex`,
  `PaperLib.RingTheory.Morita.isBounded_single_finsupp_nat`,
  `PaperLib.RingTheory.Morita.not_isFgCohomology_single_finsupp_nat`.

## References

* J. Rickard, *Morita Theory for Derived Categories*, J. London Math. Soc. (2) 39 (1989),
  436–456.
* A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer, 2014.
* A. Yekutieli, *Derived Categories*, Cambridge University Press, 2019.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section
open TauCeti CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open PaperLib.Triangulated (LinearTriangulatedEquivalence)
open scoped ModuleCat.Algebra
universe w w₁ w₂ u u' u'' v v' v''
namespace PaperLib.RingTheory.Morita
/-! ### Section 1: Derived Equivalence Levels -/
namespace DerivedMoritaEquivalence
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]
/-- Convert a `DerivedMoritaEquivalence R A B` into a `LinearTriangulatedEquivalence`. -/
@[expose] def toLinearTriangulatedEquivalence (E : DerivedMoritaEquivalence R A B) :
    LinearTriangulatedEquivalence R
      (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
      (HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) where eqv := E.eqv

@[simp, grind =] theorem toLinearTriangulatedEquivalence_eqv (E : DerivedMoritaEquivalence R A B) :
    E.toLinearTriangulatedEquivalence.eqv = E.eqv := rfl

/-- Convert a `LinearTriangulatedEquivalence` on `K^b(proj-)` into `DerivedMoritaEquivalence`. -/
@[expose] def ofLinearTriangulatedEquivalence (E : LinearTriangulatedEquivalence R
      (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
      (HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)) :
    DerivedMoritaEquivalence R A B where eqv := E.eqv

@[simp, grind =] theorem ofLinearTriangulatedEquivalence_eqv (E : LinearTriangulatedEquivalence R
      (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
      (HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)) :
    (ofLinearTriangulatedEquivalence E).eqv = E.eqv := rfl
end DerivedMoritaEquivalence
section DerivedLevelsDef
variable (R : Type w) [CommSemiring R] (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- `A` and `B` are unbounded derived equivalent over `R` if `D(Mod-A) ≌ D(Mod-B)` `R`-linearly. -/
@[expose] def IsUnboundedDerivedEquivalent : Prop :=
  Nonempty (LinearTriangulatedEquivalence R (DerivedCategory (ModuleCat.{u} A))
    (DerivedCategory (ModuleCat.{u} B)))

theorem isUnboundedDerivedEquivalent_def : IsUnboundedDerivedEquivalent R A B =
    Nonempty (LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B))) := rfl

@[simp low, grind =] theorem isUnboundedDerivedEquivalent_iff :
    IsUnboundedDerivedEquivalent R A B ↔ Nonempty (LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B))) := Iff.rfl

/-- `A` and `B` are bounded derived equivalent over `R` if `D^b(Mod-A) ≌ D^b(Mod-B)`. -/
@[expose] def IsBoundedDerivedEquivalent : Prop :=
  Nonempty (LinearTriangulatedEquivalence R (DerivedCategory.Bounded (ModuleCat.{u} A))
    (DerivedCategory.Bounded (ModuleCat.{u} B)))

theorem isBoundedDerivedEquivalent_def : IsBoundedDerivedEquivalent R A B =
    Nonempty (LinearTriangulatedEquivalence R (DerivedCategory.Bounded (ModuleCat.{u} A))
      (DerivedCategory.Bounded (ModuleCat.{u} B))) := rfl

@[simp low, grind =] theorem isBoundedDerivedEquivalent_iff :
    IsBoundedDerivedEquivalent R A B ↔ Nonempty (LinearTriangulatedEquivalence R
      (DerivedCategory.Bounded (ModuleCat.{u} A)) (DerivedCategory.Bounded (ModuleCat.{u} B))) :=
  Iff.rfl
end DerivedLevelsDef
section DerivedLevelsEquivRel
variable {R : Type w} [CommSemiring R]
/-- Reflexivity of unbounded derived equivalence. -/
theorem IsUnboundedDerivedEquivalent.refl (A : Type u) [Ring A] [Algebra R A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] : IsUnboundedDerivedEquivalent R A A :=
  ⟨LinearTriangulatedEquivalence.refl R (DerivedCategory (ModuleCat.{u} A))⟩

/-- Reflexivity of bounded derived equivalence. -/
theorem IsBoundedDerivedEquivalent.refl (A : Type u) [Ring A] [Algebra R A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] : IsBoundedDerivedEquivalent R A A :=
  ⟨LinearTriangulatedEquivalence.refl R (DerivedCategory.Bounded (ModuleCat.{u} A))⟩
section SymmTrans
variable {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Symmetry of unbounded derived equivalence. -/
theorem IsUnboundedDerivedEquivalent.symm (h : IsUnboundedDerivedEquivalent R A B) :
    IsUnboundedDerivedEquivalent R B A := h.map LinearTriangulatedEquivalence.symm

/-- Symmetry of bounded derived equivalence. -/
theorem IsBoundedDerivedEquivalent.symm (h : IsBoundedDerivedEquivalent R A B) :
    IsBoundedDerivedEquivalent R B A := h.map LinearTriangulatedEquivalence.symm

/-- Transitivity of unbounded derived equivalence. -/
theorem IsUnboundedDerivedEquivalent.trans {C : Type u} [Ring C] [Algebra R C]
    [HasDerivedCategory.{v} (ModuleCat.{u} C)] (h₁ : IsUnboundedDerivedEquivalent R A B)
    (h₂ : IsUnboundedDerivedEquivalent R B C) : IsUnboundedDerivedEquivalent R A C :=
  h₁.elim fun e₁ ↦ h₂.map fun e₂ ↦ e₁.trans e₂

/-- Transitivity of bounded derived equivalence. -/
theorem IsBoundedDerivedEquivalent.trans {C : Type u} [Ring C] [Algebra R C]
    [HasDerivedCategory.{v} (ModuleCat.{u} C)] (h₁ : IsBoundedDerivedEquivalent R A B)
    (h₂ : IsBoundedDerivedEquivalent R B C) : IsBoundedDerivedEquivalent R A C :=
  h₁.elim fun e₁ ↦ h₂.map fun e₂ ↦ e₁.trans e₂
end SymmTrans
end DerivedLevelsEquivRel
/-! ### Section 2: Bounded Finitely Generated Cohomology Derived Category `D^b_{fg}(Mod-A)` -/
private lemma module_finite_of_exact_noetherian (A : Type u) [Ring A] [IsNoetherianRing A]
    {X₁ X₂ X₃ : ModuleCat.{u} A} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (hfg : f ≫ g = 0)
    (h : (ShortComplex.mk f g hfg).Exact) [Module.Finite A X₁] [Module.Finite A X₃] :
    Module.Finite A X₂ := by
  have hkr : LinearMap.ker g.hom = LinearMap.range f.hom := by
    ext x; refine ⟨fun hx ↦ (ShortComplex.moduleCat_exact_iff _).mp h x hx, ?_⟩
    rintro ⟨x₁, rfl⟩; exact congr(($hfg).hom x₁)
  have : Module.Finite A (LinearMap.ker g.hom) := by rw [hkr]; exact Module.Finite.range f.hom
  have : Module.Finite A (LinearMap.range g.hom) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite A (X₂ ⧸ LinearMap.ker g.hom) :=
    Module.Finite.equiv g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g.hom)

private lemma isZero_of_retract_local {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C}
    (r : Retract X Y) (hY : IsZero Y) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (by rw [← r.retract, hY.eq_of_src r.r 0, comp_zero])
section BoundedFgDerived
variable (A : Type u) [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
/-- The property of having finitely generated cohomology modules in every degree. -/
@[expose] def isFgCohomology : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  fun X ↦ ∀ n : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)

theorem isFgCohomology_def : isFgCohomology A = fun X ↦ ∀ n : ℤ,
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) := rfl

@[grind =] theorem isFgCohomology_iff (X : DerivedCategory (ModuleCat.{u} A)) :
    isFgCohomology A X ↔
      ∀ n : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) :=
  Iff.rfl

/-- `isFgCohomology A` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsFgCohomology :
    (isFgCohomology A).IsClosedUnderIsomorphisms where
  of_iso e hX n := have := hX n; Module.Finite.equiv
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapIso e).toLinearEquiv

/-- `isFgCohomology A` is stable under retracts. -/
instance instIsStableUnderRetractsIsFgCohomology : (isFgCohomology A).IsStableUnderRetracts where
  of_retract r hY n := by
    have := hY n; let fr := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map r.r
    let fi := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map r.i
    refine Module.Finite.of_surjective fr.hom fun x ↦ ⟨fi.hom x, ?_⟩
    have hr : fi ≫ fr = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
    exact congr(($hr).hom x)

/-- `isFgCohomology A` contains zero objects. -/
instance instContainsZeroIsFgCohomology : (isFgCohomology A).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, fun n ↦ by
    have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj 0) :=
      ModuleCat.subsingleton_of_isZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map_isZero (Limits.isZero_zero _))
    infer_instance⟩

/-- `isFgCohomology A` is stable under shifts. -/
instance instIsStableUnderShiftIsFgCohomology : (isFgCohomology A).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun X hX n ↦ by
        have : Module.Finite A
            (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shift (n + a)).obj X) :=
          hX (n + a)
        exact Module.Finite.equiv (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso
          a n (n + a) (add_comm a n)).app X).symm.toLinearEquiv }

/-- Over a left Noetherian ring `A`, `isFgCohomology A` is closed under extensions. -/
instance instIsTriangulatedClosed₂IsFgCohomology [IsNoetherianRing A] :
    (isFgCohomology A).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ n ↦ by
    have := h₁ n; have := h₃ n; exact module_finite_of_exact_noetherian A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map T.mor₁)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map T.mor₂)
      (by rw [← CategoryTheory.Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT,
        CategoryTheory.Functor.map_zero])
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map_distinguished_exact T hT)

/-- Over a left Noetherian ring `A`, `isFgCohomology A` is triangulated in `D(Mod-A)`. -/
instance instIsTriangulatedIsFgCohomology [IsNoetherianRing A] :
    (isFgCohomology A).IsTriangulated where

/-- The property of being bounded with finitely generated cohomology (`D^b_{fg}(Mod-A)`). -/
@[expose] def isBoundedFgDerived : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  DerivedCategory.TStructure.t.bounded ⊓ isFgCohomology A

theorem isBoundedFgDerived_def :
    isBoundedFgDerived A = DerivedCategory.TStructure.t.bounded ⊓ isFgCohomology A := rfl

@[grind =] theorem isBoundedFgDerived_iff (X : DerivedCategory (ModuleCat.{u} A)) :
    isBoundedFgDerived A X ↔ DerivedCategory.TStructure.t.bounded X ∧ isFgCohomology A X := Iff.rfl

/-- `isBoundedFgDerived A` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsBoundedFgDerived :
    (isBoundedFgDerived A).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨ObjectProperty.prop_of_iso _ e hX.1, ObjectProperty.prop_of_iso _ e hX.2⟩

/-- `isBoundedFgDerived A` is stable under retracts. -/
instance instIsStableUnderRetractsIsBoundedFgDerived :
    (isBoundedFgDerived A).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    refine ⟨?_, ObjectProperty.prop_of_retract _ r hY.2⟩
    rcases hY.1 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, (DerivedCategory.isGE_iff X a).mpr fun n hn ↦ isZero_of_retract_local
        (r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n))
        ((DerivedCategory.isGE_iff Y a).mp ha n hn)⟩,
      ⟨b, (DerivedCategory.isLE_iff X b).mpr fun n hn ↦ isZero_of_retract_local
        (r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n))
        ((DerivedCategory.isLE_iff Y b).mp hb n hn)⟩⟩

/-- `isBoundedFgDerived A` contains zero objects. -/
instance instContainsZeroIsBoundedFgDerived : (isBoundedFgDerived A).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _,
    ⟨ObjectProperty.prop_zero DerivedCategory.TStructure.t.bounded,
      ObjectProperty.prop_zero (isFgCohomology A)⟩⟩

/-- `isBoundedFgDerived A` is stable under shifts. -/
instance instIsStableUnderShiftIsBoundedFgDerived : (isBoundedFgDerived A).IsStableUnderShift ℤ :=
  inferInstanceAs ((DerivedCategory.TStructure.t.bounded ⊓ isFgCohomology A).IsStableUnderShift ℤ)

/-- Over a left Noetherian ring `A`, `isBoundedFgDerived A` is triangulated in `D(Mod-A)`. -/
instance instIsTriangulatedIsBoundedFgDerived [IsNoetherianRing A] :
    (isBoundedFgDerived A).IsTriangulated :=
  inferInstanceAs ((DerivedCategory.TStructure.t.bounded ⊓ isFgCohomology A).IsTriangulated)

/-- Over a left Noetherian ring `A`, `isBoundedFgDerived A` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsBoundedFgDerived [IsNoetherianRing A] :
    (isBoundedFgDerived A).IsClosedUnderBinaryProducts := inferInstance

/-- Over a left Noetherian ring `A`, `isBoundedFgDerived A` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsIsBoundedFgDerived [IsNoetherianRing A] :
    (isBoundedFgDerived A).IsClosedUnderFiniteProducts := inferInstance

/-- Over a left Noetherian ring `A`, `D^b_{fg}(Mod-A)` has finite biproducts. -/
instance instHasFiniteBiproductsBoundedFgDerived [IsNoetherianRing A] :
    HasFiniteBiproducts (isBoundedFgDerived A).FullSubcategory := inferInstance

private lemma isZero_homologyFunctor_singleFunctor_obj_local (M : ModuleCat.{u} A)
    {a n : ℤ} (h : a ≠ n) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M)) :=
  (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) a M n h.symm).isZero_homology.of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).app _)

/-- Any finitely generated `A`-module placed in degree `0` belongs to `isBoundedFgDerived A`. -/
theorem isBoundedFgDerived_single_zero (M : ModuleCat.{u} A) [Module.Finite A M] :
    isBoundedFgDerived A ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) := by
  refine ⟨⟨⟨0, (DerivedCategory.isGE_iff _ 0).mpr fun n hn ↦
      isZero_homologyFunctor_singleFunctor_obj_local A M (by omega)⟩,
      ⟨0, (DerivedCategory.isLE_iff _ 0).mpr fun n hn ↦
        isZero_homologyFunctor_singleFunctor_obj_local A M (by omega)⟩⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    have : Module.Finite A ((𝟭 (ModuleCat.{u} A)).obj M) := ‹Module.Finite A M›
    exact Module.Finite.equiv
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
        M).symm.toLinearEquiv
  · have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_homologyFunctor_singleFunctor_obj_local A M (Ne.symm hn))
    infer_instance

/-- A finitely generated `A`-module `M` viewed as an object `M[0]` of `D^b_{fg}(Mod-A)`. -/
@[expose] noncomputable def boundedFgDerivedSingleObj (M : ModuleCat.{u} A) [Module.Finite A M] :
    (isBoundedFgDerived A).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M, isBoundedFgDerived_single_zero A M⟩

theorem boundedFgDerivedSingleObj_def (M : ModuleCat.{u} A) [Module.Finite A M] :
    boundedFgDerivedSingleObj A M = ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M,
        isBoundedFgDerived_single_zero A M⟩ := rfl

@[simp, grind =] theorem boundedFgDerivedSingleObj_obj (M : ModuleCat.{u} A) [Module.Finite A M] :
    (boundedFgDerivedSingleObj A M).obj =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M := rfl

/-- The regular module `A[0]` as an object of `D^b_{fg}(Mod-A)`. -/
@[expose] noncomputable def boundedFgDerivedRegularObj : (isBoundedFgDerived A).FullSubcategory :=
  boundedFgDerivedSingleObj A (ModuleCat.of A A)

theorem boundedFgDerivedRegularObj_def :
    boundedFgDerivedRegularObj A = boundedFgDerivedSingleObj A (ModuleCat.of A A) := rfl

@[simp, grind =] theorem boundedFgDerivedRegularObj_obj : (boundedFgDerivedRegularObj A).obj =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) := rfl

/-- The canonical `R`-algebra isomorphism `A ≃ₐ[R] (End (boundedFgDerivedRegularObj A))ᵐᵒᵖ`. -/
@[expose] noncomputable def boundedFgDerivedRegularEndOpAlgEquiv (R : Type*) [CommSemiring R]
    [Algebra R A] : A ≃ₐ[R] (End (boundedFgDerivedRegularObj A))ᵐᵒᵖ :=
  let D₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let ff := Functor.FullyFaithful.ofFullyFaithful D₀
  { toFun := fun a ↦ MulOpposite.op (End.of (ObjectProperty.homMk
      (X := boundedFgDerivedRegularObj A) (Y := boundedFgDerivedRegularObj A)
      (D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a)))))
    invFun := fun f ↦ (ff.preimage f.unop.asHom.hom).hom 1
    left_inv := fun a ↦ by
      change (ff.preimage (D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a)))).hom 1 = a
      rw [ff.preimage_map]; exact one_mul a
    right_inv := fun f ↦ by
      apply MulOpposite.unop_injective; apply End.ext; apply ObjectProperty.hom_ext
      let g : D₀.obj (ModuleCat.of A A) ⟶ D₀.obj (ModuleCat.of A A) := f.unop.asHom.hom
      change D₀.map (ModuleCat.ofHom (LinearMap.mulRight A ((ff.preimage g).hom 1))) = g
      have hlin : ModuleCat.ofHom (LinearMap.mulRight A ((ff.preimage g).hom 1)) =
          ff.preimage g := ModuleCat.hom_ext <| LinearMap.ext fun (x : A) ↦ by
        change x * (ff.preimage g).hom 1 = (ff.preimage g).hom x
        rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [hlin, ff.map_preimage]
    map_mul' := fun a b ↦ by
      apply MulOpposite.unop_injective; apply End.ext; apply ObjectProperty.hom_ext
      change D₀.map (ModuleCat.ofHom (LinearMap.mulRight A (a * b))) =
        D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a)) ≫
          D₀.map (ModuleCat.ofHom (LinearMap.mulRight A b))
      rw [← CategoryTheory.Functor.map_comp]; congr 1
      exact ModuleCat.hom_ext <| LinearMap.ext fun (x : A) ↦ (mul_assoc x a b).symm
    map_add' := fun a b ↦ by
      apply MulOpposite.unop_injective; apply End.ext; apply ObjectProperty.hom_ext
      change D₀.map (ModuleCat.ofHom (LinearMap.mulRight A (a + b))) =
        D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a)) +
          D₀.map (ModuleCat.ofHom (LinearMap.mulRight A b))
      rw [← CategoryTheory.Functor.map_add]; congr 1
      exact ModuleCat.hom_ext <| LinearMap.ext fun (x : A) ↦ mul_add x a b
    map_smul' := fun r a ↦ by
      apply MulOpposite.unop_injective; apply End.ext; apply ObjectProperty.hom_ext
      change D₀.map (ModuleCat.ofHom (LinearMap.mulRight A (r • a))) =
        r • D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a))
      rw [← D₀.map_smul]
      exact congrArg D₀.map (ModuleCat.hom_ext <| LinearMap.ext fun (x : A) ↦ by
        simp only [ModuleCat.hom_ofHom, ModuleCat.hom_smul, LinearMap.smul_apply,
          LinearMap.mulRight_apply]
        change x * (r • a) = algebraMap R A r * (x * a)
        rw [Algebra.smul_def, ← mul_assoc, (Algebra.commutes r x).symm, mul_assoc]) }

@[simp, grind =] theorem boundedFgDerivedRegularEndOpAlgEquiv_apply (R : Type*) [CommSemiring R]
    [Algebra R A] (a : A) :
    boundedFgDerivedRegularEndOpAlgEquiv A R a = MulOpposite.op (End.of (ObjectProperty.homMk
      (X := boundedFgDerivedRegularObj A) (Y := boundedFgDerivedRegularObj A)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
        (ModuleCat.ofHom (LinearMap.mulRight A a))))) := rfl

@[simp, grind =] theorem boundedFgDerivedRegularEndOpAlgEquiv_symm_apply (R : Type*)
    [CommSemiring R] [Algebra R A] (f : (End (boundedFgDerivedRegularObj A))ᵐᵒᵖ) :
    (boundedFgDerivedRegularEndOpAlgEquiv A R).symm f = (((Functor.FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0)).preimage f.unop.asHom.hom).hom 1) := rfl

/-- For a nontrivial ring `A`, `A[0]` is a nonzero object of `D^b_{fg}(Mod-A)`. -/
theorem not_isZero_boundedFgDerivedRegularObj [Nontrivial A] :
    ¬ IsZero (boundedFgDerivedRegularObj A) := fun hz ↦ by
  have h0 : 𝟙 (ModuleCat.of A A) = 0 :=
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_injective (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
      exact congrArg (fun f : boundedFgDerivedRegularObj A ⟶ boundedFgDerivedRegularObj A ↦ f.hom)
        ((IsZero.iff_id_eq_zero _).mp hz))
  exact one_ne_zero (congr(($h0).hom (1 : A)))

/-- Over a left Noetherian ring `A`, `boundedProjectiveToDerived A` lands in `D^b_{fg}`. -/
theorem isBoundedFgDerived_boundedProjectiveToDerived_obj [IsNoetherianRing A]
    (X : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    isBoundedFgDerived A ((boundedProjectiveToDerived A).obj X) := by
  have hmem : DerivedDeRham.IsPerfect A ((boundedProjectiveToDerived A).obj X) :=
    boundedProjectiveToDerived_obj_mem_isPerfect A X
  rw [isPerfect_eq_triangEnvelope_single_regular A] at hmem
  exact ((ObjectProperty.triangEnvelope_le_iff _).mpr fun Y hY ↦ by
    rcases (ObjectProperty.singleton_iff _ _).mp hY with rfl
    exact isBoundedFgDerived_single_zero A (ModuleCat.of A A)) _ hmem

/-- Over a left Noetherian ring `A`, the canonical embedding `K^b(proj-A) ⥤ D^b_{fg}(Mod-A)`. -/
@[expose] noncomputable def boundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory ⥤
      (isBoundedFgDerived A).FullSubcategory :=
  ObjectProperty.lift (isBoundedFgDerived A) (boundedProjectiveToDerived A)
    (isBoundedFgDerived_boundedProjectiveToDerived_obj A)

theorem boundedProjectiveToBoundedFgDerived_def [IsNoetherianRing A] :
    boundedProjectiveToBoundedFgDerived A =
      ObjectProperty.lift (isBoundedFgDerived A) (boundedProjectiveToDerived A)
        (isBoundedFgDerived_boundedProjectiveToDerived_obj A) := rfl

@[simp, grind =] theorem boundedProjectiveToBoundedFgDerived_obj_obj [IsNoetherianRing A]
    (X : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    ((boundedProjectiveToBoundedFgDerived A).obj X).obj =
      (boundedProjectiveToDerived A).obj X := rfl

@[simp, grind =] theorem boundedProjectiveToBoundedFgDerived_map_hom [IsNoetherianRing A]
    {X Y : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory} (f : X ⟶ Y) :
    ((boundedProjectiveToBoundedFgDerived A).map f).hom =
      (boundedProjectiveToDerived A).map f := rfl

/-- Natural iso `boundedProjectiveToBoundedFgDerived A ⋙ ι ≅ boundedProjectiveToDerived A`. -/
@[expose] noncomputable def boundedProjectiveToBoundedFgDerivedCompιIso [IsNoetherianRing A] :
    boundedProjectiveToBoundedFgDerived A ⋙ (isBoundedFgDerived A).ι ≅
      boundedProjectiveToDerived A := ObjectProperty.liftCompιIso _ _ _

/-- `boundedProjectiveToBoundedFgDerived A` is full. -/
instance instFullBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).Full :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Full)

/-- `boundedProjectiveToBoundedFgDerived A` is faithful. -/
instance instFaithfulBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).Faithful :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Faithful)

/-- `boundedProjectiveToBoundedFgDerived A` is additive. -/
instance instAdditiveBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).Additive :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Additive)

/-- `boundedProjectiveToBoundedFgDerived A` commutes with shifts. -/
noncomputable instance instCommShiftBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

/-- `boundedProjectiveToBoundedFgDerived A` is triangulated. -/
instance instIsTriangulatedBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).IsTriangulated :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).IsTriangulated)

/-- `boundedProjectiveToBoundedFgDerived A` is `R`-linear. -/
instance instLinearBoundedProjectiveToBoundedFgDerived [IsNoetherianRing A]
    (R : Type*) [CommSemiring R] [Algebra R A] : (boundedProjectiveToBoundedFgDerived A).Linear R :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Linear R)

/-- Iso identifying `(boundedProjectiveToBoundedFgDerived A).obj A[0]` with `A[0]`. -/
@[expose] noncomputable def boundedProjectiveToBoundedFgDerivedRegularIso [IsNoetherianRing A] :
    (boundedProjectiveToBoundedFgDerived A).obj (boundedProjectiveRegularGenerator A) ≅
      boundedFgDerivedRegularObj A :=
  ObjectProperty.isoMk _ ((boundedProjectiveSingleToDerivedIso A 0).app
    (finiteProjectiveRegularObj A))

theorem boundedProjectiveToBoundedFgDerivedRegularIso_def [IsNoetherianRing A] :
    boundedProjectiveToBoundedFgDerivedRegularIso A = ObjectProperty.isoMk _
      ((boundedProjectiveSingleToDerivedIso A 0).app (finiteProjectiveRegularObj A)) := rfl
end BoundedFgDerived
section BoundedFgEquivDef
variable (R : Type w) [CommSemiring R] (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [IsNoetherianRing A] [IsNoetherianRing B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Left Noetherian `A, B` are bounded fg derived equivalent over `R`. -/
@[expose] def IsBoundedFgDerivedEquivalent : Prop :=
  Nonempty (LinearTriangulatedEquivalence R (isBoundedFgDerived A).FullSubcategory
    (isBoundedFgDerived B).FullSubcategory)

theorem isBoundedFgDerivedEquivalent_def : IsBoundedFgDerivedEquivalent R A B =
    Nonempty (LinearTriangulatedEquivalence R (isBoundedFgDerived A).FullSubcategory
      (isBoundedFgDerived B).FullSubcategory) := rfl

@[simp low, grind =] theorem isBoundedFgDerivedEquivalent_iff :
    IsBoundedFgDerivedEquivalent R A B ↔ Nonempty (LinearTriangulatedEquivalence R
      (isBoundedFgDerived A).FullSubcategory (isBoundedFgDerived B).FullSubcategory) := Iff.rfl
end BoundedFgEquivDef
namespace IsBoundedFgDerivedEquivalent
variable {R : Type w} [CommSemiring R]
/-- Reflexivity of bounded finitely generated derived equivalence. -/
theorem refl (A : Type u) [Ring A] [Algebra R A] [IsNoetherianRing A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] : IsBoundedFgDerivedEquivalent R A A :=
  ⟨LinearTriangulatedEquivalence.refl R (isBoundedFgDerived A).FullSubcategory⟩
section SymmTransFg
variable {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [IsNoetherianRing A] [IsNoetherianRing B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Symmetry of bounded finitely generated derived equivalence. -/
theorem symm (h : IsBoundedFgDerivedEquivalent R A B) : IsBoundedFgDerivedEquivalent R B A :=
  h.map LinearTriangulatedEquivalence.symm

/-- Transitivity of bounded finitely generated derived equivalence. -/
theorem trans {C : Type u} [Ring C] [Algebra R C] [IsNoetherianRing C]
    [HasDerivedCategory.{v} (ModuleCat.{u} C)] (h₁ : IsBoundedFgDerivedEquivalent R A B)
    (h₂ : IsBoundedFgDerivedEquivalent R B C) : IsBoundedFgDerivedEquivalent R A C :=
  h₁.elim fun e₁ ↦ h₂.map fun e₂ ↦ e₁.trans e₂
end SymmTransFg
end IsBoundedFgDerivedEquivalent
/-! #### Separating witnesses between `D(Mod-A)`, `D^b(Mod-A)`, and `D^b_{fg}(Mod-A)` -/
section SeparatingWitnesses
variable (A : Type u) [Ring A]
/-- The constant cochain complex with `A` in every degree `ℤ` and zero differentials. -/
@[expose] def constCochainComplex : CochainComplex (ModuleCat.{u} A) ℤ where
  X _ := ModuleCat.of A A; d _ _ := 0

@[simp, grind =] theorem constCochainComplex_X (n : ℤ) :
    (constCochainComplex A).X n = ModuleCat.of A A := rfl

@[simp, grind =] theorem constCochainComplex_d (i j : ℤ) : (constCochainComplex A).d i j = 0 := rfl

theorem constCochainComplex_def :
    constCochainComplex A = { X := fun _ ↦ ModuleCat.of A A, d := fun _ _ ↦ 0 } := rfl

/-- For nontrivial `A`, `constCochainComplex A` is unbounded in `D(Mod-A)` (outside `D^b(Mod-A)`).
-/
theorem not_isBounded_constCochainComplex [Nontrivial A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    ¬ DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj (constCochainComplex A)) := by
  intro ⟨_, ⟨b, hb⟩⟩
  let n : ℤ := b + 1; have h0 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
      (DerivedCategory.Q.obj (constCochainComplex A))) :=
    (DerivedCategory.isLE_iff _ b).mp hb n (by omega)
  have h0' : IsZero ((constCochainComplex A).homology n) :=
    h0.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).app _).symm
  let S := (constCochainComplex A).sc n; have : IsIso S.iCycles := S.isIso_iCycles rfl
  have hA0 : IsZero (ModuleCat.of A A) :=
    (h0'.of_iso (S.asIsoHomologyπ rfl)).of_iso (asIso S.iCycles).symm
  have : Subsingleton A := ModuleCat.subsingleton_of_isZero hA0
  exact false_of_nontrivial_of_subsingleton A

/-- For nontrivial `A`, `constCochainComplex A` is unbounded, hence not in `D^b_{fg}(Mod-A)`. -/
theorem not_isBoundedFgDerived_constCochainComplex [Nontrivial A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    ¬ isBoundedFgDerived A (DerivedCategory.Q.obj (constCochainComplex A)) :=
  fun h ↦ not_isBounded_constCochainComplex A h.1

/-- The free countably generated module `(ℕ →₀ A)[0]` lies in `D^b(Mod-A)`. -/
theorem isBounded_single_finsupp_nat [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    DerivedCategory.TStructure.t.bounded
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ℕ →₀ A))) :=
  ⟨⟨0, (DerivedCategory.isGE_iff _ 0).mpr fun n hn ↦
      isZero_homologyFunctor_singleFunctor_obj_local A _ (by omega)⟩,
   ⟨0, (DerivedCategory.isLE_iff _ 0).mpr fun n hn ↦
      isZero_homologyFunctor_singleFunctor_obj_local A _ (by omega)⟩⟩

/-- For a nontrivial ring `A`, `(ℕ →₀ A)[0]` does not have finitely generated cohomology. -/
theorem not_isFgCohomology_single_finsupp_nat [Nontrivial A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] : ¬ isFgCohomology A
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ℕ →₀ A))) := by
  intro hfg; have : Module.Finite A ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ℕ →₀ A))) := hfg 0
  have hfin : Module.Finite A (ℕ →₀ A) := Module.Finite.equiv
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
      (ModuleCat.of A (ℕ →₀ A))).toLinearEquiv
  obtain ⟨s, hs⟩ := hfin.fg_top; let N : ℕ := (s.biUnion fun f ↦ f.support).sup id + 1
  have hvan : ∀ g ∈ Submodule.span A (s : Set (ℕ →₀ A)), g N = 0 := by
    intro g hg
    refine Submodule.span_induction (p := fun (g : ℕ →₀ A) _ ↦ g N = 0)
      (fun f hf ↦ ?_) rfl (fun x y _ _ hx hy ↦ by rw [add_apply, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_apply, hx, smul_zero]) hg
    by_contra hne
    have hle : N ≤ (s.biUnion fun f ↦ f.support).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨f, hf, Finsupp.mem_support_iff.mpr hne⟩)
    omega
  have h1 := hvan (Finsupp.single N (1 : A)) (hs.symm ▸ Submodule.mem_top)
  rw [Finsupp.single_eq_same] at h1; exact one_ne_zero h1
end SeparatingWitnesses
end PaperLib.RingTheory.Morita
