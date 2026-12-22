module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
public import TauCeti.CategoryTheory.Preadditive.Projectivization.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.Projectivization.SelfInjective

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Projectivization of Additive Closures, Bounded Homotopy Lift, and Central Idempotent Loci

For an object `M` of a preadditive category `C` with finite biproducts and endomorphism ring
`Γ = End M`, `TauCeti.projectivizationFunctor M` restricts `Hom(M, -)` to `add(M)` with values in
`TauCeti.finiteProjectiveModules Γᵐᵒᵖ`. This module establishes: (1) zero-object, biproduct, and
Karoubian closure for `proj-A` and `add(M)` plus `TauCeti.finiteProjectiveRegularObj`;
(2) `TauCeti.additiveClosureSelfObj`, `TauCeti.projectivizationFunctorSelfIso`, `R`-linearity of
`preadditiveCoyonedaObj` and `projectivizationFunctor`, and `TauCeti.projectivizationEquivalence`;
(3) the triangulated `R`-linear bounded homotopy lift `TauCeti.boundedHomotopyProjectivization` and
single-complex generator isomorphism; (4) `CategoryTheory.Functor.pullbackCatCenterRingHom`, center
isomorphisms `TauCeti.finiteProjectiveCatCenterRingEquiv` and
`TauCeti.additiveClosureCatCenterRingEquiv`, the split surjection from `Z(K^b(proj-A))` to `Z(A)`,
and thick closure of `CategoryTheory.CatCenter.zeroLocus` for shift-commuting central idempotents;
and (5) nontriviality over `ℤ` and sharpness of `[IsIdempotentComplete C]` over `ℤ × ℤ`.

## Main declarations

* `TauCeti.finiteProjectiveRegularObj`, `TauCeti.additiveClosureSelfObj`,
  `TauCeti.projectivizationFunctorSelfIso`, `TauCeti.projectivizationEquivalence`,
  `TauCeti.boundedHomotopyProjectivization`, `TauCeti.boundedHomotopyProjectivizationSingleSelfIso`:
  regular generator, `R`-linear projectivization, and triangulated bounded homotopy lift.
* `TauCeti.HomotopyCategory.Bounded.instLinearSingleFunctor`,
  `CategoryTheory.Functor.pullbackCatCenterRingHom`, `TauCeti.finiteProjectiveCatCenterRingEquiv`,
  `TauCeti.additiveClosureCatCenterRingEquiv`, `TauCeti.centerToBoundedProjectiveCatCenterRingHom`,
  `TauCeti.boundedProjectiveCatCenterToCenterRingHom`, `CategoryTheory.CatCenter.zeroLocus`,
  `CategoryTheory.CatCenter.app_eq_zero_of_triangEnvelope`, `TauCeti.prodFstCenterElem`:
  `K`-linearity of `singleFunctor`, center pullbacks, projective/additive-closure centers, split
  surjection, and zero loci.
* `TauCeti.not_isZero_finiteProjectiveRegularObj_int`,
  `TauCeti.instNontrivialCatCenterFiniteProjectiveInt`,
  `TauCeti.not_isIdempotentComplete_finiteFreeModulesProdInt`,
  `TauCeti.not_essSurj_projectivizationFunctor_finiteFreeProdInt`: nontriviality and sharpness.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
open scoped ModuleCat.Algebra

universe w v v' v'' u u' u''

/-! ### 1. Full-Subcategory Linearity, Additive Closure, and Regular Projective Generator -/

namespace CategoryTheory.ObjectProperty
/-- Lifting an `R`-linear functor through an object property preserves `R`-linearity. -/
instance instLinearLift {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C]
    [CategoryTheory.Linear R C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [CategoryTheory.Linear R D] (P : ObjectProperty D) (F : C ⥤ D) [F.Linear R]
    (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Linear R :=
  have : ((P.lift F hF) ⋙ P.ι).Linear R := Functor.linear_of_iso R (P.liftCompιIso F hF).symm
  Functor.linear_of_comp_faithful R (P.lift F hF) P.ι

/-- Induced shift functors on a shift-stable full subcategory of an `R`-linear category are
`R`-linear whenever the ambient shifts are `R`-linear. -/
instance instLinearShiftFunctorFullSubcategory {R : Type w} [Semiring R] {C : Type u}
    [Category.{v} C] [Preadditive C] [CategoryTheory.Linear R C] {A : Type*} [AddMonoid A]
    [HasShift C A] [∀ n : A, (shiftFunctor C n).Linear R] (P : ObjectProperty C)
    [P.IsStableUnderShift A] (n : A) : (shiftFunctor P.FullSubcategory n).Linear R :=
  have : (shiftFunctor P.FullSubcategory n ⋙ P.ι).Linear R :=
    Functor.linear_of_iso R (P.ι.commShiftIso n).symm
  Functor.linear_of_comp_faithful R (shiftFunctor P.FullSubcategory n) P.ι
end CategoryTheory.ObjectProperty

namespace TauCeti
/-- `TauCeti.finiteProjectiveModules A` is closed under finite products in `ModuleCat.{u} A`. -/
instance instIsClosedUnderFiniteProductsFiniteProjectiveModules (A : Type u) [Ring A] :
    (finiteProjectiveModules A).IsClosedUnderFiniteProducts := .mk'

/-- `(TauCeti.additiveClosure M).FullSubcategory` admits binary biproducts. -/
instance instHasBinaryBiproductsAdditiveClosureFullSubcategory {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] (M : C) :
    HasBinaryBiproducts (additiveClosure M).FullSubcategory :=
  hasBinaryBiproducts_of_finite_biproducts _

example {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C]
    [IsIdempotentComplete C] (M : C) (A : Type u') [Ring A] :
    HasZeroObject (additiveClosure M).FullSubcategory ∧
      HasBinaryBiproducts (additiveClosure M).FullSubcategory ∧
      HasFiniteBiproducts (additiveClosure M).FullSubcategory ∧
      IsIdempotentComplete (additiveClosure M).FullSubcategory ∧
      HasZeroObject (finiteProjectiveModules A).FullSubcategory ∧
      HasBinaryBiproducts (finiteProjectiveModules A).FullSubcategory ∧
      HasFiniteBiproducts (finiteProjectiveModules A).FullSubcategory ∧
      IsIdempotentComplete (finiteProjectiveModules A).FullSubcategory :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The regular left `A`-module `ModuleCat.of A A` is finitely generated and projective. -/
theorem finiteProjectiveModules_regular (A : Type u) [Ring A] :
    finiteProjectiveModules A (ModuleCat.of A A) :=
  finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The regular left `A`-module inside `(TauCeti.finiteProjectiveModules A).FullSubcategory`. -/
def finiteProjectiveRegularObj (A : Type u) [Ring A] :
    (finiteProjectiveModules A).FullSubcategory :=
  ⟨ModuleCat.of A A, finiteProjectiveModules_regular A⟩

theorem finiteProjectiveRegularObj_def (A : Type u) [Ring A] :
    finiteProjectiveRegularObj A = ⟨ModuleCat.of A A, finiteProjectiveModules_regular A⟩ := rfl

@[simp, grind =] theorem finiteProjectiveRegularObj_obj (A : Type u) [Ring A] :
    (finiteProjectiveRegularObj A).obj = ModuleCat.of A A := rfl
end TauCeti

/-! ### 2. Generator Image, `R`-Linearity, and Equivalence Packaging of Projectivization -/

namespace CategoryTheory
/-- Over a commutative semiring `R`, `preadditiveCoyonedaObj M` on an `R`-linear category `C` is
`R`-linear. -/
instance instLinearPreadditiveCoyonedaObj (R : Type w) [CommSemiring R] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear R C] (M : C) :
    (preadditiveCoyonedaObj M).Linear R where
  map_smul f r := ModuleCat.hom_ext <| LinearMap.ext fun (g : M ⟶ _) ↦ by
    change g ≫ (r • f) = (MulOpposite.op (algebraMap R (End M) r) : (End M)ᵐᵒᵖ) • (g ≫ f)
    rw [Linear.comp_smul, End.smul_left]
    change r • (g ≫ f) = ((algebraMap R (End M) r).asHom) ≫ (g ≫ f)
    rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom,
      Linear.smul_comp, Category.id_comp]
end CategoryTheory

namespace TauCeti
section ProjectivizationAPI
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The generator `M` as a canonical object of `(TauCeti.additiveClosure M).FullSubcategory`. -/
def additiveClosureSelfObj (M : C) : (additiveClosure M).FullSubcategory :=
  ⟨M, additiveClosure_self M⟩

theorem additiveClosureSelfObj_def (M : C) :
    additiveClosureSelfObj M = ⟨M, additiveClosure_self M⟩ := rfl

@[simp, grind =] theorem additiveClosureSelfObj_obj (M : C) :
    (additiveClosureSelfObj M).obj = M := rfl

/-- Canonical ring isomorphism identifying `End (TauCeti.additiveClosureSelfObj M)` with `End M`. -/
def additiveClosureSelfEndRingEquiv (M : C) : End (additiveClosureSelfObj M) ≃+* End M where
  toFun f := .of f.asHom.hom; invFun g := .of (ObjectProperty.homMk g.asHom)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

theorem additiveClosureSelfEndRingEquiv_def (M : C) (f : End (additiveClosureSelfObj M)) :
    additiveClosureSelfEndRingEquiv M f = .of f.asHom.hom := rfl

@[simp, grind =] theorem additiveClosureSelfEndRingEquiv_apply_asHom (M : C)
    (f : End (additiveClosureSelfObj M)) :
    (additiveClosureSelfEndRingEquiv M f).asHom = f.asHom.hom := rfl

@[simp, grind =] theorem additiveClosureSelfEndRingEquiv_symm_apply_asHom_hom (M : C) (g : End M) :
    ((additiveClosureSelfEndRingEquiv M).symm g).asHom.hom = g.asHom := rfl

/-- `TauCeti.projectivizationFunctor M` is an additive functor. -/
instance instAdditiveProjectivizationFunctor (M : C) : (projectivizationFunctor M).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

/-- When `C` is `R`-linear over a commutative semiring `R`, `TauCeti.projectivizationFunctor M` is
`R`-linear. -/
instance instLinearProjectivizationFunctor (R : Type w) [CommSemiring R] [Linear R C] (M : C) :
    (projectivizationFunctor M).Linear R := inferInstanceAs ((ObjectProperty.lift _ _ _).Linear R)

/-- `TauCeti.projectivizationFunctor M` sends `TauCeti.additiveClosureSelfObj M` via
`f ↦ MulOpposite.op (End.of f)` to `TauCeti.finiteProjectiveRegularObj (End M)ᵐᵒᵖ`. -/
noncomputable def projectivizationFunctorSelfIso (M : C) :
    (projectivizationFunctor M).obj (additiveClosureSelfObj M) ≅
      finiteProjectiveRegularObj (End M)ᵐᵒᵖ :=
  ObjectProperty.isoMk _ (Preadditive.homSelfLinearEquivEndMulOpposite M).toModuleIso

theorem projectivizationFunctorSelfIso_def (M : C) :
    projectivizationFunctorSelfIso M =
      ObjectProperty.isoMk _ (Preadditive.homSelfLinearEquivEndMulOpposite M).toModuleIso := rfl

@[grind =] theorem projectivizationFunctorSelfIso_hom_hom_apply (M : C) (f : M ⟶ M) :
    (projectivizationFunctorSelfIso M).hom.hom.hom f = MulOpposite.op (End.of f) := rfl

@[grind =] theorem projectivizationFunctorSelfIso_inv_hom_apply (M : C) (γ : (End M)ᵐᵒᵖ) :
    (projectivizationFunctorSelfIso M).inv.hom.hom γ = γ.unop.asHom := rfl

section Equivalence
variable [IsIdempotentComplete C]

/-- When `C` is idempotent complete, `TauCeti.projectivizationFunctor M` packages into an
equivalence `(TauCeti.additiveClosure M).FullSubcategory ≌ proj-(End M)ᵐᵒᵖ`. -/
noncomputable def projectivizationEquivalence (M : C) :
    (additiveClosure M).FullSubcategory ≌ (finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  (projectivizationFunctor M).asEquivalence

theorem projectivizationEquivalence_def (M : C) :
    projectivizationEquivalence M = (projectivizationFunctor M).asEquivalence := rfl

@[simp, grind =] theorem projectivizationEquivalence_functor (M : C) :
    (projectivizationEquivalence M).functor = projectivizationFunctor M := rfl

/-- `(TauCeti.projectivizationEquivalence M).functor` is additive. -/
instance instAdditiveProjectivizationEquivalenceFunctor (M : C) :
    (projectivizationEquivalence M).functor.Additive :=
  inferInstanceAs (projectivizationFunctor M).Additive

/-- `(TauCeti.projectivizationEquivalence M).inverse` is additive. -/
instance instAdditiveProjectivizationEquivalenceInverse (M : C) :
    (projectivizationEquivalence M).inverse.Additive :=
  (projectivizationEquivalence M).inverse_additive

/-- When `C` is `R`-linear, `(TauCeti.projectivizationEquivalence M).functor` is `R`-linear. -/
instance instLinearProjectivizationEquivalenceFunctor (R : Type w) [CommSemiring R] [Linear R C]
    (M : C) : (projectivizationEquivalence M).functor.Linear R :=
  inferInstanceAs ((projectivizationFunctor M).Linear R)
end Equivalence
end ProjectivizationAPI
end TauCeti

/-! ### 3. Bounded Homotopy Projectivization Lift -/

namespace CategoryTheory.Functor
/-- For any `R`-linear additive functor `F`, `F.mapHomotopyCategoryBounded` is `R`-linear. -/
instance instLinearMapHomotopyCategoryBounded (R : Type w) [Semiring R] {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive] [F.Linear R] :
    F.mapHomotopyCategoryBounded.Linear R :=
  have : (F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D).Linear R :=
    Functor.linear_of_iso R F.mapHomotopyCategoryBoundedCompι.symm
  Functor.linear_of_comp_faithful R F.mapHomotopyCategoryBounded
    (TauCeti.HomotopyCategory.Bounded.ι D)
end CategoryTheory.Functor

namespace CategoryTheory.Equivalence
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Preadditive C]
  [Preadditive D]

/-- `e.mapHomotopyCategoryBounded.inverse` commutes with `ℤ`-shifts via the canonical mate. -/
noncomputable instance instCommShiftMapHomotopyCategoryBoundedInverse (e : C ≌ D)
    [e.functor.Additive] : e.mapHomotopyCategoryBounded.inverse.CommShift ℤ :=
  e.mapHomotopyCategoryBounded.commShiftInverse ℤ

/-- `e.mapHomotopyCategoryBounded` is compatible with `ℤ`-shifts as an equivalence. -/
instance instCommShiftMapHomotopyCategoryBounded (e : C ≌ D) [e.functor.Additive] :
    e.mapHomotopyCategoryBounded.CommShift ℤ := e.mapHomotopyCategoryBounded.commShift_of_functor ℤ

/-- When `C` and `D` have zero objects and binary biproducts, `e.mapHomotopyCategoryBounded` is a
triangulated equivalence. -/
instance instIsTriangulatedMapHomotopyCategoryBounded (e : C ≌ D) [e.functor.Additive]
    [HasZeroObject C] [HasBinaryBiproducts C] [HasZeroObject D] [HasBinaryBiproducts D] :
    e.mapHomotopyCategoryBounded.IsTriangulated :=
  Equivalence.IsTriangulated.mk' e.mapHomotopyCategoryBounded inferInstance

/-- When `e.functor` is `R`-linear and additive, `e.mapHomotopyCategoryBounded.functor` is
`R`-linear. -/
instance instLinearMapHomotopyCategoryBoundedFunctor (R : Type w) [Semiring R]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] (e : C ≌ D) [e.functor.Additive]
    [e.functor.Linear R] : e.mapHomotopyCategoryBounded.functor.Linear R := by
  rw [e.mapHomotopyCategoryBounded_functor]; infer_instance
end CategoryTheory.Equivalence

namespace TauCeti
section BoundedHomotopyProjectivization
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [IsIdempotentComplete C]

/-- Degreewise bounded homotopy projectivization equivalence
`K^b(add(M)) ≌ K^b(proj-(End M)ᵐᵒᵖ)`. -/
noncomputable def boundedHomotopyProjectivization (M : C) :
    HomotopyCategory.Bounded (additiveClosure M).FullSubcategory ≌
      HomotopyCategory.Bounded (finiteProjectiveModules (End M)ᵐᵒᵖ).FullSubcategory :=
  (projectivizationEquivalence M).mapHomotopyCategoryBounded

theorem boundedHomotopyProjectivization_def (M : C) :
    boundedHomotopyProjectivization M =
      (projectivizationEquivalence M).mapHomotopyCategoryBounded := rfl

@[simp, grind =] theorem boundedHomotopyProjectivization_functor (M : C) :
    (boundedHomotopyProjectivization M).functor =
      (projectivizationFunctor M).mapHomotopyCategoryBounded :=
  (projectivizationEquivalence M).mapHomotopyCategoryBounded_functor

@[simp, grind =] theorem boundedHomotopyProjectivization_inverse (M : C) :
    (boundedHomotopyProjectivization M).inverse =
      (projectivizationEquivalence M).inverse.mapHomotopyCategoryBounded :=
  (projectivizationEquivalence M).mapHomotopyCategoryBounded_inverse

/-- `(TauCeti.boundedHomotopyProjectivization M).functor` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedHomotopyProjectivizationFunctor (M : C) :
    (boundedHomotopyProjectivization M).functor.CommShift ℤ :=
  inferInstanceAs ((projectivizationEquivalence M).mapHomotopyCategoryBounded.functor.CommShift ℤ)

/-- `(TauCeti.boundedHomotopyProjectivization M).inverse` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedHomotopyProjectivizationInverse (M : C) :
    (boundedHomotopyProjectivization M).inverse.CommShift ℤ :=
  inferInstanceAs ((projectivizationEquivalence M).mapHomotopyCategoryBounded.inverse.CommShift ℤ)

/-- `TauCeti.boundedHomotopyProjectivization M` commutes with `ℤ`-shifts as an equivalence. -/
instance instCommShiftBoundedHomotopyProjectivization (M : C) :
    (boundedHomotopyProjectivization M).CommShift ℤ :=
  inferInstanceAs ((projectivizationEquivalence M).mapHomotopyCategoryBounded.CommShift ℤ)

/-- `TauCeti.boundedHomotopyProjectivization M` is a triangulated equivalence. -/
instance instIsTriangulatedBoundedHomotopyProjectivization [HasZeroObject C] (M : C) :
    (boundedHomotopyProjectivization M).IsTriangulated :=
  inferInstanceAs ((projectivizationEquivalence M).mapHomotopyCategoryBounded.IsTriangulated)

/-- When `C` is `R`-linear, `(TauCeti.boundedHomotopyProjectivization M).functor` is `R`-linear. -/
instance instLinearBoundedHomotopyProjectivizationFunctor (R : Type w) [CommSemiring R]
    [Linear R C] (M : C) : (boundedHomotopyProjectivization M).functor.Linear R := by
  rw [boundedHomotopyProjectivization_functor]; infer_instance

/-- In every degree `n : ℤ`, `TauCeti.boundedHomotopyProjectivization M` identifies `M[n]` with
`(End M)ᵐᵒᵖ[n]`. -/
noncomputable def boundedHomotopyProjectivizationSingleSelfIso [HasZeroObject C] (M : C) (n : ℤ) :
    (boundedHomotopyProjectivization M).functor.obj
        ((HomotopyCategory.Bounded.singleFunctor _ n).obj (additiveClosureSelfObj M)) ≅
      (HomotopyCategory.Bounded.singleFunctor _ n).obj (finiteProjectiveRegularObj (End M)ᵐᵒᵖ) :=
  eqToIso (congrArg (fun F ↦ F.obj ((HomotopyCategory.Bounded.singleFunctor
      (additiveClosure M).FullSubcategory n).obj (additiveClosureSelfObj M)))
    (boundedHomotopyProjectivization_functor M)) ≪≫
    ((projectivizationFunctor M).mapHomotopyCategoryBoundedSingleFunctorIso n).app
      (additiveClosureSelfObj M) ≪≫
    (HomotopyCategory.Bounded.singleFunctor _ n).mapIso (projectivizationFunctorSelfIso M)

theorem boundedHomotopyProjectivizationSingleSelfIso_def [HasZeroObject C] (M : C) (n : ℤ) :
    boundedHomotopyProjectivizationSingleSelfIso M n =
      eqToIso (congrArg (fun F ↦ F.obj ((HomotopyCategory.Bounded.singleFunctor
          (additiveClosure M).FullSubcategory n).obj (additiveClosureSelfObj M)))
        (boundedHomotopyProjectivization_functor M)) ≪≫
        ((projectivizationFunctor M).mapHomotopyCategoryBoundedSingleFunctorIso n).app
          (additiveClosureSelfObj M) ≪≫
        (HomotopyCategory.Bounded.singleFunctor _ n).mapIso (projectivizationFunctorSelfIso M) :=
  rfl
end BoundedHomotopyProjectivization
end TauCeti

/-! ### 4. Center Pullback, Projective & Additive-Closure Centers, and Central Idempotent Loci -/

namespace CategoryTheory.Functor
variable {A : Type u} {B : Type u'} {E : Type u''}
  [Category.{v} A] [Category.{v'} B] [Category.{v''} E]
  [Preadditive A] [Preadditive B] [Preadditive E]

/-- Pulling back central natural endomorphisms along a fully faithful additive functor `F : A ⥤ B`
via `F.preimage (ζ.app (F.obj X))` defines a unital ring homomorphism `CatCenter B →+* CatCenter A`.
-/
noncomputable def pullbackCatCenterRingHom (F : A ⥤ B) [F.Additive] [F.Full] [F.Faithful] :
    CatCenter B →+* CatCenter A where
  toFun ζ := .of
    { app X := F.preimage (ζ.app (F.obj X))
      naturality {_ _} u := F.map_injective (by
        rw [F.map_comp, F.map_preimage, F.map_comp, F.map_preimage]
        exact ζ.naturality (F.map u)) }
  map_one' := CatCenter.ext _ _ fun X ↦ F.map_injective (by rw [F.map_preimage]; simp)
  map_mul' ζ₁ ζ₂ := CatCenter.ext _ _ fun X ↦ F.map_injective (by
    rw [CatCenter.mul_app', F.map_comp, F.map_preimage, F.map_preimage, F.map_preimage,
      CatCenter.mul_app'])
  map_zero' := CatCenter.ext _ _ fun X ↦ F.map_injective (by rw [F.map_preimage]; simp)
  map_add' ζ₁ ζ₂ := CatCenter.ext _ _ fun X ↦ F.map_injective (by
    change F.map (F.preimage ((ζ₁ + ζ₂).app (F.obj X))) =
      F.map (F.preimage (ζ₁.app (F.obj X)) + F.preimage (ζ₂.app (F.obj X)))
    rw [F.map_preimage, F.map_add, F.map_preimage, F.map_preimage]; rfl)

theorem pullbackCatCenterRingHom_def (F : A ⥤ B) [F.Additive] [F.Full] [F.Faithful]
    (ζ : CatCenter B) (X : A) :
    (F.pullbackCatCenterRingHom ζ).app X = F.preimage (ζ.app (F.obj X)) := rfl

@[simp, grind =] theorem map_pullbackCatCenterRingHom_app (F : A ⥤ B) [F.Additive] [F.Full]
    [F.Faithful] (ζ : CatCenter B) (X : A) :
    F.map ((F.pullbackCatCenterRingHom ζ).app X) = ζ.app (F.obj X) := F.map_preimage _

/-- Uniqueness characterization of `F.pullbackCatCenterRingHom ζ`. -/
theorem eq_pullbackCatCenterRingHom_iff (F : A ⥤ B) [F.Additive] [F.Full] [F.Faithful]
    (ζ : CatCenter B) (η : CatCenter A) :
    η = F.pullbackCatCenterRingHom ζ ↔ ∀ X : A, F.map (η.app X) = ζ.app (F.obj X) :=
  ⟨fun h X ↦ by rw [h, map_pullbackCatCenterRingHom_app], fun h ↦ CatCenter.ext _ _ fun X ↦
    F.map_injective (by rw [h X, map_pullbackCatCenterRingHom_app])⟩

@[simp, grind =] theorem pullbackCatCenterRingHom_id :
    (𝟭 A).pullbackCatCenterRingHom = RingHom.id (CatCenter A) :=
  RingHom.ext fun ζ ↦ CatCenter.ext _ _ fun X ↦
    (𝟭 A).map_injective ((𝟭 A).map_pullbackCatCenterRingHom_app ζ X)

@[simp, grind =] theorem pullbackCatCenterRingHom_comp (F : A ⥤ B) (G : B ⥤ E)
    [F.Additive] [F.Full] [F.Faithful] [G.Additive] [G.Full] [G.Faithful] :
    (F ⋙ G).pullbackCatCenterRingHom =
      F.pullbackCatCenterRingHom.comp G.pullbackCatCenterRingHom :=
  RingHom.ext fun ζ ↦ CatCenter.ext _ _ fun X ↦ (F ⋙ G).map_injective (by
    change G.map (F.map (((F ⋙ G).pullbackCatCenterRingHom ζ).app X)) =
      G.map (F.map ((F.pullbackCatCenterRingHom (G.pullbackCatCenterRingHom ζ)).app X))
    rw [← Functor.comp_map, map_pullbackCatCenterRingHom_app, map_pullbackCatCenterRingHom_app,
      map_pullbackCatCenterRingHom_app]; rfl)
end CategoryTheory.Functor

namespace CategoryTheory.Equivalence
/-- Along an additive equivalence `e : A ≌ B`, `e.functor.pullbackCatCenterRingHom` agrees with
`(e.catCenterRingEquiv.symm : CatCenter B →+* CatCenter A)`. -/
@[simp, grind =] theorem pullbackCatCenterRingHom_functor {A : Type u} {B : Type u'}
    [Category.{v} A] [Category.{v'} B] [Preadditive A] [Preadditive B]
    (e : A ≌ B) [e.functor.Additive] :
    e.functor.pullbackCatCenterRingHom =
      (e.catCenterRingEquiv.symm : CatCenter B →+* CatCenter A) :=
  RingHom.ext fun ζ ↦ ((e.functor.eq_pullbackCatCenterRingHom_iff ζ _).mpr fun X ↦ by
    have h := e.catCenterRingEquiv_apply_app_functor (e.catCenterRingEquiv.symm ζ) X
    rw [RingEquiv.apply_symm_apply] at h; exact h.symm).symm
end CategoryTheory.Equivalence

namespace TauCeti
/-- Evaluating central natural transformations at `TauCeti.finiteProjectiveRegularObj A` on `1 : A`
defines a canonical ring isomorphism `CatCenter (proj-A) ≃+* Subring.center A`, with inverse given
by left scalar multiplication by `z : Subring.center A`. -/
def finiteProjectiveCatCenterRingEquiv (A : Type u) [Ring A] :
    CatCenter (finiteProjectiveModules A).FullSubcategory ≃+* Subring.center A where
  toFun η := ⟨((η.app (finiteProjectiveRegularObj A)).hom.hom (1 : A) : A), by
    let f : A →ₗ[A] A := (η.app (finiteProjectiveRegularObj A)).hom.hom
    refine Subring.mem_center_iff.mpr fun a ↦ ?_
    let ρ : finiteProjectiveRegularObj A ⟶ finiteProjectiveRegularObj A :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a))
    have hnat : f ((1 : A) • a) = f 1 • a := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.mp (congrArg InducedCategory.Hom.hom (η.naturality ρ))) (1 : A)
    rw [one_smul, smul_eq_mul] at hnat
    exact (show f a = a * f 1 by simpa using f.map_smul a (1 : A)).symm.trans hnat⟩
  invFun z := Linear.toCatCenter (Subring.center A) (finiteProjectiveModules A).FullSubcategory z
  left_inv η := CatCenter.ext _ _ fun P ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      let fA : A →ₗ[A] A := (η.app (finiteProjectiveRegularObj A)).hom.hom
      let fP : P.obj →ₗ[A] P.obj := (η.app P).hom.hom
      change fA 1 • x = fP x
      let lx : finiteProjectiveRegularObj A ⟶ P :=
        ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton A P.obj x))
      have hnat : fP ((1 : A) • x) = fA 1 • x := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (congrArg InducedCategory.Hom.hom (η.naturality lx))) (1 : A)
      rw [one_smul] at hnat; exact hnat.symm
  right_inv z := Subtype.ext (mul_one z.val)
  map_mul' η₁ η₂ := Subtype.ext <| by
    let f₁ : A →ₗ[A] A := (η₁.app (finiteProjectiveRegularObj A)).hom.hom
    let f₂ : A →ₗ[A] A := (η₂.app (finiteProjectiveRegularObj A)).hom.hom
    change f₁ (f₂ 1) = f₁ 1 * f₂ 1
    let ρ : finiteProjectiveRegularObj A ⟶ finiteProjectiveRegularObj A :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton A A (f₂ 1)))
    have hnat : f₁ ((1 : A) • f₂ 1) = f₁ 1 • f₂ 1 := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.mp (congrArg InducedCategory.Hom.hom (η₁.naturality ρ))) (1 : A)
    simpa [smul_eq_mul] using hnat
  map_add' _ _ := rfl

@[simp, grind =] theorem finiteProjectiveCatCenterRingEquiv_apply_coe {A : Type u} [Ring A]
    (η : CatCenter (finiteProjectiveModules A).FullSubcategory) :
    (finiteProjectiveCatCenterRingEquiv A η : A) =
      (η.app (finiteProjectiveRegularObj A)).hom.hom (1 : A) := rfl

@[simp, grind =] theorem finiteProjectiveCatCenterRingEquiv_symm_apply_app {A : Type u} [Ring A]
    (z : Subring.center A) (P : (finiteProjectiveModules A).FullSubcategory) :
    (((finiteProjectiveCatCenterRingEquiv A).symm z).app P) = z • 𝟙 P := rfl

@[grind =] theorem finiteProjectiveCatCenterRingEquiv_symm_apply_app_hom_apply {A : Type u}
    [Ring A] (z : Subring.center A) (P : (finiteProjectiveModules A).FullSubcategory) (x : P.obj) :
    (((finiteProjectiveCatCenterRingEquiv A).symm z).app P).hom.hom x = z.val • x := rfl

@[simp] theorem pullbackCatCenterRingHom_finiteProjectiveModules_ι {A : Type u} [Ring A]
    (ζ : CatCenter (ModuleCat.{u} A)) :
    finiteProjectiveCatCenterRingEquiv A
        ((finiteProjectiveModules A).ι.pullbackCatCenterRingHom ζ) =
      ModuleCat.catCenterRingEquiv A ζ :=
  Subtype.ext <| LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((finiteProjectiveModules A).ι.map_pullbackCatCenterRingHom_app ζ
      (finiteProjectiveRegularObj A))) (1 : A)

section AdditiveClosureCenter
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [IsIdempotentComplete C]

/-- Canonical ring isomorphism `CatCenter (TauCeti.additiveClosure M).FullSubcategory ≃+*
Subring.center (End M)` sending `η` to evaluation at `M`. -/
noncomputable def additiveClosureCatCenterRingEquiv (M : C) :
    CatCenter (additiveClosure M).FullSubcategory ≃+* Subring.center (End M) :=
  ((projectivizationEquivalence M).catCenterRingEquiv.trans
    (finiteProjectiveCatCenterRingEquiv (End M)ᵐᵒᵖ)).trans Subring.centerToMulOpposite.symm

theorem additiveClosureCatCenterRingEquiv_def (M : C) :
    additiveClosureCatCenterRingEquiv M =
      ((projectivizationEquivalence M).catCenterRingEquiv.trans
        (finiteProjectiveCatCenterRingEquiv (End M)ᵐᵒᵖ)).trans
        Subring.centerToMulOpposite.symm := rfl

@[simp, grind =] theorem additiveClosureCatCenterRingEquiv_apply_coe_asHom (M : C)
    (η : CatCenter (additiveClosure M).FullSubcategory) :
    ((additiveClosureCatCenterRingEquiv M η : End M)).asHom =
      (η.app (additiveClosureSelfObj M)).hom := by
  let ζ := (projectivizationEquivalence M).catCenterRingEquiv η
  let φ := projectivizationFunctorSelfIso M
  have hstep := (LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (congrArg InducedCategory.Hom.hom (ζ.naturality φ.inv)))
    (1 : (End M)ᵐᵒᵖ)).symm
  change φ.inv.hom.hom
      ((ζ.app (finiteProjectiveRegularObj (End M)ᵐᵒᵖ)).hom.hom (1 : (End M)ᵐᵒᵖ)) =
    (ζ.app ((projectivizationEquivalence M).functor.obj (additiveClosureSelfObj M))).hom.hom
      (φ.inv.hom.hom (1 : (End M)ᵐᵒᵖ)) at hstep
  rw [(projectivizationEquivalence M).catCenterRingEquiv_apply_app_functor η
      (additiveClosureSelfObj M), show φ.inv.hom.hom (1 : (End M)ᵐᵒᵖ) = 𝟙 M from rfl] at hstep
  exact hstep.trans (Category.id_comp _)

/-- `TauCeti.additiveClosureCatCenterRingEquiv M` agrees with `CatCenter.evalCenterRingHom` at
`TauCeti.additiveClosureSelfObj M` composed with `TauCeti.additiveClosureSelfEndRingEquiv M`. -/
theorem additiveClosureCatCenterRingEquiv_apply_coe (M : C)
    (η : CatCenter (additiveClosure M).FullSubcategory) :
    (additiveClosureCatCenterRingEquiv M η : End M) =
      additiveClosureSelfEndRingEquiv M
        (CatCenter.evalCenterRingHom (additiveClosureSelfObj M) η :
          End (additiveClosureSelfObj M)) :=
  End.ext (additiveClosureCatCenterRingEquiv_apply_coe_asHom M η)
end AdditiveClosureCenter
end TauCeti

/-! ### 5. Split Surjection from `Z(K^b(proj-A))` to `Z(A)` -/

namespace CategoryTheory.Linear
/-- Every central scalar endomorphism `Linear.toCatCenter R C r` commutes with `A`-shifts when the
shift functors on `C` are `R`-linear. -/
instance instCommShiftToCatCenter {R : Type w} [Ring R] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] {A : Type*} [AddMonoid A] [HasShift C A]
    [∀ n : A, (shiftFunctor C n).Linear R] (r : R) :
    NatTrans.CommShift (Linear.toCatCenter R C r).asHom A where
  shift_comm a := by
    ext X
    change ((𝟭 C).commShiftIso a).hom.app X ≫ (shiftFunctor C a).map (r • 𝟙 X) =
      (r • 𝟙 (X⟦a⟧)) ≫ ((𝟭 C).commShiftIso a).hom.app X
    rw [(shiftFunctor C a).map_smul, (shiftFunctor C a).map_id, Linear.comp_smul, Linear.smul_comp]
    simp
end CategoryTheory.Linear

namespace TauCeti
namespace HomotopyCategory.Bounded
section SingleFunctor
variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- `TauCeti.HomotopyCategory.Bounded.singleFunctor C n` is full in every degree `n : ℤ`. -/
instance instFullSingleFunctor (n : ℤ) : (singleFunctor C n).Full :=
  Functor.Full.of_comp_faithful_iso (singleFunctorCompιIso C n)

/-- `TauCeti.HomotopyCategory.Bounded.singleFunctor C n` is faithful in every degree `n : ℤ`. -/
instance instFaithfulSingleFunctor (n : ℤ) : (singleFunctor C n).Faithful :=
  Functor.Faithful.of_comp_iso (singleFunctorCompιIso C n)

/-- Bundled full faithfulness of `TauCeti.HomotopyCategory.Bounded.singleFunctor C n`. -/
noncomputable def singleFunctorFullyFaithful (n : ℤ) : (singleFunctor C n).FullyFaithful :=
  .ofFullyFaithful _

theorem singleFunctorFullyFaithful_def (n : ℤ) :
    singleFunctorFullyFaithful C n = .ofFullyFaithful (singleFunctor C n) := rfl
end SingleFunctor

/-- `TauCeti.HomotopyCategory.Bounded.singleFunctor C n` is `K`-linear whenever `C` is `K`-linear
over a semiring `K`. -/
instance instLinearSingleFunctor {K : Type*} [Semiring K] {C : Type*} [Category* C]
    [Preadditive C] [HasZeroObject C] [CategoryTheory.Linear K C] (n : ℤ) :
    (HomotopyCategory.Bounded.singleFunctor C n).Linear K := by
  have : (CochainComplex.singleFunctor C n).Linear K :=
    { map_smul := fun f r => by
        ext
        change ((HomologicalComplex.single C (.up ℤ) n).map (r • f)).f n =
          r • ((HomologicalComplex.single C (.up ℤ) n).map f).f n
        simp [HomologicalComplex.single_map_f_self] }
  have : (HomotopyCategory.singleFunctor C n).Linear K :=
    inferInstanceAs (Functor.Linear K (CochainComplex.singleFunctor C n ⋙
      HomotopyCategory.quotient _ _))
  have : (HomotopyCategory.Bounded.singleFunctor C n ⋙
      HomotopyCategory.Bounded.ι C).Linear K :=
    Functor.linear_of_iso K (HomotopyCategory.Bounded.singleFunctorCompιIso C n).symm
  exact Functor.linear_of_comp_faithful K _ (HomotopyCategory.Bounded.ι C)
end HomotopyCategory.Bounded

/-- Canonical ring section `σ_A : Subring.center A →+* CatCenter (K^b(proj-A))` acting degreewise
by left scalar multiplication `z • 𝟙 K`. -/
noncomputable def centerToBoundedProjectiveCatCenterRingHom (A : Type u) [Ring A] :
    Subring.center A →+*
      CatCenter (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :=
  Linear.toCatCenter (Subring.center A)
    (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)

theorem centerToBoundedProjectiveCatCenterRingHom_def (A : Type u) [Ring A] :
    centerToBoundedProjectiveCatCenterRingHom A =
      Linear.toCatCenter (Subring.center A)
        (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) := rfl

@[simp, grind =] theorem centerToBoundedProjectiveCatCenterRingHom_apply_app {A : Type u} [Ring A]
    (z : Subring.center A)
    (K : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    (centerToBoundedProjectiveCatCenterRingHom A z).app K = z • 𝟙 K := rfl

/-- Every `TauCeti.centerToBoundedProjectiveCatCenterRingHom A z` commutes with `ℤ`-shifts. -/
instance instCommShiftCenterToBoundedProjectiveCatCenterRingHom (A : Type u) [Ring A]
    (z : Subring.center A) :
    NatTrans.CommShift ((centerToBoundedProjectiveCatCenterRingHom A z).asHom) ℤ := by
  rw [centerToBoundedProjectiveCatCenterRingHom_def]; infer_instance

/-- Canonical ring homomorphism `ρ_A : CatCenter (K^b(proj-A)) →+* Subring.center A` pulling back
along `singleFunctor _ 0` and applying `TauCeti.finiteProjectiveCatCenterRingEquiv A`. -/
noncomputable def boundedProjectiveCatCenterToCenterRingHom (A : Type u) [Ring A] :
    CatCenter (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) →+*
      Subring.center A :=
  (finiteProjectiveCatCenterRingEquiv A).toRingHom.comp
    (HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0
      |>.pullbackCatCenterRingHom)

theorem boundedProjectiveCatCenterToCenterRingHom_def (A : Type u) [Ring A]
    (ζ : CatCenter (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)) :
    boundedProjectiveCatCenterToCenterRingHom A ζ =
      finiteProjectiveCatCenterRingEquiv A ((HomotopyCategory.Bounded.singleFunctor
        (finiteProjectiveModules A).FullSubcategory 0).pullbackCatCenterRingHom ζ) := rfl

@[simp, grind =] theorem pullback_singleFunctor_centerToBoundedProjective {A : Type u} [Ring A]
    (z : Subring.center A) :
    (HomotopyCategory.Bounded.singleFunctor
        (finiteProjectiveModules A).FullSubcategory 0).pullbackCatCenterRingHom
      (centerToBoundedProjectiveCatCenterRingHom A z) =
      (finiteProjectiveCatCenterRingEquiv A).symm z := by
  symm; rw [Functor.eq_pullbackCatCenterRingHom_iff]; intro P
  let S := HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0
  rw [finiteProjectiveCatCenterRingEquiv_symm_apply_app, S.map_smul, S.map_id]; rfl

/-- Split identity `ρ_A (σ_A z) = z` for every `z : Subring.center A`. -/
@[simp, grind =] theorem boundedProjectiveCatCenterToCenterRingHom_centerToBoundedProjective
    (A : Type u) [Ring A] (z : Subring.center A) :
    boundedProjectiveCatCenterToCenterRingHom A
      (centerToBoundedProjectiveCatCenterRingHom A z) = z := by
  rw [boundedProjectiveCatCenterToCenterRingHom_def,
    pullback_singleFunctor_centerToBoundedProjective, RingEquiv.apply_symm_apply]

/-- `TauCeti.centerToBoundedProjectiveCatCenterRingHom A` is injective for every ring `A`. -/
theorem centerToBoundedProjectiveCatCenterRingHom_injective (A : Type u) [Ring A] :
    Function.Injective (centerToBoundedProjectiveCatCenterRingHom A) :=
  Function.RightInverse.injective
    (boundedProjectiveCatCenterToCenterRingHom_centerToBoundedProjective A)

/-- `TauCeti.boundedProjectiveCatCenterToCenterRingHom A` is surjective for every ring `A`. -/
theorem boundedProjectiveCatCenterToCenterRingHom_surjective (A : Type u) [Ring A] :
    Function.Surjective (boundedProjectiveCatCenterToCenterRingHom A) :=
  Function.RightInverse.surjective
    (boundedProjectiveCatCenterToCenterRingHom_centerToBoundedProjective A)
end TauCeti

/-! ### 6. Shift-Commuting Central Idempotent Loci in Triangulated Categories -/

namespace CategoryTheory.CatCenter
section PreadditiveZeroLocus
variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- The vanishing locus `Z(ε) := {X ∈ T | ε.app X = 0}` of `ε : CatCenter T`. -/
def zeroLocus (ε : CatCenter T) : ObjectProperty T := fun X ↦ ε.app X = 0

theorem zeroLocus_def (ε : CatCenter T) : zeroLocus ε = fun X ↦ ε.app X = 0 := rfl

@[simp, grind =] theorem zeroLocus_iff (ε : CatCenter T) (X : T) :
    zeroLocus ε X ↔ ε.app X = 0 := Iff.rfl

/-- `CategoryTheory.CatCenter.zeroLocus ε` contains zero objects whenever `T` has a zero object. -/
instance instContainsZeroZeroLocus [HasZeroObject T] (ε : CatCenter T) :
    (zeroLocus ε).ContainsZero where
  exists_zero := ⟨0, isZero_zero T, (isZero_zero T).eq_of_src _ _⟩

/-- `CategoryTheory.CatCenter.zeroLocus ε` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsZeroLocus (ε : CatCenter T) :
    (zeroLocus ε).IsClosedUnderIsomorphisms where
  of_iso φ hX := by rw [zeroLocus_iff] at hX ⊢; rw [← cancel_epi φ.hom, ε.naturality, hX]; simp

/-- `CategoryTheory.CatCenter.zeroLocus ε` is stable under retracts. -/
instance instIsStableUnderRetractsZeroLocus (ε : CatCenter T) :
    (zeroLocus ε).IsStableUnderRetracts where
  of_retract r hY := by
    rw [zeroLocus_iff] at hY ⊢
    rw [← Category.id_comp (ε.app _), ← r.retract, Category.assoc, ε.naturality, hY,
      zero_comp, comp_zero]

/-- When `T` has binary biproducts, `zeroLocus ε` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsZeroLocus [HasBinaryBiproducts T] (ε : CatCenter T) :
    (zeroLocus ε).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hX hY ↦
    biprod.hom_ext' _ _ (by rw [ε.naturality, hX, zero_comp, comp_zero])
      (by rw [ε.naturality, hY, zero_comp, comp_zero])

/-- When `T` has finite biproducts and a zero object, `zeroLocus ε` is closed under finite
products. -/
instance instIsClosedUnderFiniteProductsZeroLocus [HasZeroObject T] [HasFiniteBiproducts T]
    (ε : CatCenter T) : (zeroLocus ε).IsClosedUnderFiniteProducts :=
  let _ : HasBinaryBiproducts T := hasBinaryBiproducts_of_finite_biproducts T
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Whenever `ε.asHom` commutes with `ℤ`-shifts, `zeroLocus ε` is stable under `ℤ`-shifts. -/
instance instIsStableUnderShiftZeroLocus [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    (ε : CatCenter T) [NatTrans.CommShift ε.asHom ℤ] : (zeroLocus ε).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift X hX := by
        rw [zeroLocus_iff] at hX; change ε.asHom.app (X⟦n⟧) = 0
        rw [NatTrans.app_shift ε.asHom n X]; change _ ≫ (ε.app X)⟦n⟧' ≫ _ = 0
        rw [hX, Functor.map_zero, zero_comp, comp_zero] }
end PreadditiveZeroLocus

section TriangulatedZeroLocus
variable {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- In a pretriangulated category `T`, if `ε : CatCenter T` is idempotent, then `zeroLocus ε` is
closed under extensions in distinguished triangles (`ε_{X₂} = ε_{X₂}² = 0`). -/
theorem isTriangulatedClosed₂_zeroLocus {ε : CatCenter T} (hε : IsIdempotentElem ε) :
    (zeroLocus ε).IsTriangulatedClosed₂ := by
  refine ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ ↦ ?_
  rw [zeroLocus_iff] at h₁ h₃ ⊢
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ Δ hΔ (ε.app Δ.obj₂)
    (by rw [← ε.naturality, h₃, comp_zero])
  have hsq : ε.app Δ.obj₂ ≫ ε.app Δ.obj₂ = 0 := by
    nth_rw 1 [hg]; rw [Category.assoc, ε.naturality, h₁, zero_comp, comp_zero]
  have hidem := congrArg (fun x : CatCenter T ↦ x.app Δ.obj₂) hε.eq
  rwa [CatCenter.mul_app, hsq, eq_comm] at hidem

/-- In a pretriangulated category `T`, the vanishing locus `zeroLocus ε` of a shift-commuting
central idempotent `ε : CatCenter T` is a triangulated subcategory. -/
theorem isTriangulated_zeroLocus {ε : CatCenter T} (hε : IsIdempotentElem ε)
    [NatTrans.CommShift ε.asHom ℤ] : (zeroLocus ε).IsTriangulated :=
  let _ : (zeroLocus ε).IsTriangulatedClosed₂ := isTriangulatedClosed₂_zeroLocus hε
  { }

/-- If `ε : CatCenter T` is a shift-commuting central idempotent in a pretriangulated category `T`
and `ε.app X = 0` for all `X` satisfying `P : ObjectProperty T`, then `ε.app Y = 0` for all `Y` in
`P.triangEnvelope`. -/
theorem app_eq_zero_of_triangEnvelope {P : ObjectProperty T}
    {ε : CatCenter T} (hε : IsIdempotentElem ε) [NatTrans.CommShift ε.asHom ℤ]
    (hP : ∀ X : T, P X → ε.app X = 0) {Y : T} (hY : P.triangEnvelope Y) : ε.app Y = 0 := by
  let _ : (zeroLocus ε).IsTriangulated := isTriangulated_zeroLocus hε
  exact ((P.triangEnvelope_le_iff (Q := zeroLocus ε)).mpr hP) Y hY
end TriangulatedZeroLocus
end CategoryTheory.CatCenter

namespace CategoryTheory.Equivalence
private lemma commShift_catCenterMulEquiv_aux {T₁ : Type u} {T₂ : Type u'} [Category.{v} T₁]
    [Category.{v'} T₂] [HasShift T₁ ℤ] [HasShift T₂ ℤ] (e : T₁ ≌ T₂) [e.functor.CommShift ℤ]
    (ε : CatCenter T₁) [NatTrans.CommShift ε.asHom ℤ] :
    NatTrans.CommShift (e.catCenterMulEquiv ε).asHom ℤ := by
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have : e.CommShift ℤ := e.commShift_of_functor ℤ
  let σ : 𝟭 T₁ ⋙ e.functor ⟶ 𝟭 T₁ ⋙ e.functor := Functor.whiskerRight ε.asHom e.functor
  let τ : e.inverse ⋙ e.functor ⟶ e.inverse ⋙ e.functor :=
    Functor.whiskerLeft e.inverse (e.functor.leftUnitor.inv ≫ σ ≫ e.functor.leftUnitor.hom)
  have : NatTrans.CommShift σ ℤ := inferInstance
  have : NatTrans.CommShift τ ℤ := inferInstance
  have hε : (e.catCenterMulEquiv ε).asHom = e.counitIso.inv ≫ τ ≫ e.counitIso.hom := by
    ext Y; simp [τ, σ]
  rw [hε]; infer_instance

/-- Along an equivalence `e : T₁ ≌ T₂` whose forward functor commutes with `ℤ`-shifts,
`e.catCenterMulEquiv` preserves and reflects `NatTrans.CommShift (·.asHom) ℤ`. -/
@[simp, grind =] theorem commShift_catCenterMulEquiv_iff {T₁ : Type u} {T₂ : Type u'}
    [Category.{v} T₁] [Category.{v'} T₂] [HasShift T₁ ℤ] [HasShift T₂ ℤ] (e : T₁ ≌ T₂)
    [e.functor.CommShift ℤ] (ε : CatCenter T₁) :
    NatTrans.CommShift (e.catCenterMulEquiv ε).asHom ℤ ↔ NatTrans.CommShift ε.asHom ℤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by let _ := h; exact commShift_catCenterMulEquiv_aux e ε⟩
  let _ := h
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have hsymm := commShift_catCenterMulEquiv_aux e.symm (e.catCenterMulEquiv ε)
  rwa [e.catCenterMulEquiv_symm, MulEquiv.symm_apply_apply] at hsymm

/-- Along an additive equivalence `e : T₁ ≌ T₂` whose forward functor commutes with `ℤ`-shifts,
`e.catCenterRingEquiv` preserves and reflects `NatTrans.CommShift (·.asHom) ℤ`. -/
@[simp, grind =] theorem commShift_catCenterRingEquiv_iff {T₁ : Type u} {T₂ : Type u'}
    [Category.{v} T₁] [Category.{v'} T₂] [Preadditive T₁] [Preadditive T₂] [HasShift T₁ ℤ]
    [HasShift T₂ ℤ] (e : T₁ ≌ T₂) [e.functor.Additive] [e.functor.CommShift ℤ]
    (ε : CatCenter T₁) :
    NatTrans.CommShift (e.catCenterRingEquiv ε).asHom ℤ ↔ NatTrans.CommShift ε.asHom ℤ := by
  rw [e.catCenterRingEquiv_def]; exact e.commShift_catCenterMulEquiv_iff ε

/-- `e.catCenterRingEquiv` preserves and reflects central idempotents (`IsIdempotentElem`). -/
@[simp, grind =] theorem isIdempotentElem_catCenterRingEquiv_iff {T₁ : Type u} {T₂ : Type u'}
    [Category.{v} T₁] [Category.{v'} T₂] [Preadditive T₁] [Preadditive T₂] (e : T₁ ≌ T₂)
    [e.functor.Additive] (ε : CatCenter T₁) :
    IsIdempotentElem (e.catCenterRingEquiv ε) ↔ IsIdempotentElem ε :=
  ⟨fun h ↦ e.catCenterRingEquiv.injective (by
      change e.catCenterRingEquiv (ε * ε) = e.catCenterRingEquiv ε; rw [map_mul, h.eq]),
   fun h ↦ h.map (e.catCenterRingEquiv : CatCenter T₁ →+* CatCenter T₂)⟩
end CategoryTheory.Equivalence

namespace TauCeti
/-- In any product ring `A₁ × A₂`, `e₁ = (1, 0)` belongs to `Subring.center (A₁ × A₂)`. -/
def prodFstCenterElem (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] : Subring.center (A₁ × A₂) :=
  ⟨(1, 0), Subring.mem_center_iff.mpr fun _ ↦ Prod.ext (by simp) (by simp)⟩

@[simp, grind =] theorem prodFstCenterElem_coe (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] :
    (prodFstCenterElem A₁ A₂ : A₁ × A₂) = (1, 0) := rfl

/-- `TauCeti.prodFstCenterElem A₁ A₂` is an idempotent element of `Subring.center (A₁ × A₂)`. -/
theorem isIdempotentElem_prodFstCenterElem (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] :
    IsIdempotentElem (prodFstCenterElem A₁ A₂) := by
  change prodFstCenterElem A₁ A₂ * prodFstCenterElem A₁ A₂ = prodFstCenterElem A₁ A₂; ext <;> simp

/-- For `A = A₁ × A₂`, `σ_A (e₁)` is a central idempotent in `CatCenter (K^b(proj-(A₁ × A₂)))`. -/
theorem isIdempotentElem_centerToBoundedProjective_prodFst (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] :
    IsIdempotentElem
      (centerToBoundedProjectiveCatCenterRingHom (A₁ × A₂) (prodFstCenterElem A₁ A₂)) :=
  (isIdempotentElem_prodFstCenterElem A₁ A₂).map
    (centerToBoundedProjectiveCatCenterRingHom (A₁ × A₂))

/-- Whenever `A₁` is nontrivial, `σ_{A₁ × A₂}(1, 0) ≠ 0` in `CatCenter (K^b(proj-(A₁ × A₂)))`. -/
theorem centerToBoundedProjective_prodFst_ne_zero (A₁ A₂ : Type u) [Ring A₁] [Ring A₂]
    [Nontrivial A₁] :
    centerToBoundedProjectiveCatCenterRingHom (A₁ × A₂) (prodFstCenterElem A₁ A₂) ≠ 0 := fun h0 ↦
  one_ne_zero (congrArg (fun z : Subring.center (A₁ × A₂) ↦ z.val.1)
    ((centerToBoundedProjectiveCatCenterRingHom_injective (A₁ × A₂)) (h0.trans (map_zero _).symm)))

/-- Whenever `A₂` is nontrivial, `σ_{A₁ × A₂}(1, 0) ≠ 1` in `CatCenter (K^b(proj-(A₁ × A₂)))`. -/
theorem centerToBoundedProjective_prodFst_ne_one (A₁ A₂ : Type u) [Ring A₁] [Ring A₂]
    [Nontrivial A₂] :
    centerToBoundedProjectiveCatCenterRingHom (A₁ × A₂) (prodFstCenterElem A₁ A₂) ≠ 1 := fun h1 ↦
  zero_ne_one (congrArg (fun z : Subring.center (A₁ × A₂) ↦ z.val.2)
    ((centerToBoundedProjectiveCatCenterRingHom_injective (A₁ × A₂)) (h1.trans (map_one _).symm)))

/-! ### 7. Nontriviality over `ℤ` and Sharpness of `[IsIdempotentComplete C]` over `ℤ × ℤ` -/

section NontrivialityAndSharpness
/-- Over `A = ℤ`, `TauCeti.finiteProjectiveRegularObj ℤ` in `proj-ℤ` is not a zero object. -/
theorem not_isZero_finiteProjectiveRegularObj_int :
    ¬ IsZero (finiteProjectiveRegularObj ℤ) := fun h0 ↦
  ModuleCat.not_isZero_int ((finiteProjectiveModules ℤ).ι.map_isZero h0)

/-- Over `A = ℤ`, `CatCenter (TauCeti.finiteProjectiveModules ℤ).FullSubcategory` is nontrivial. -/
instance instNontrivialCatCenterFiniteProjectiveInt :
    Nontrivial (CatCenter (finiteProjectiveModules ℤ).FullSubcategory) :=
  (finiteProjectiveCatCenterRingEquiv ℤ).toEquiv.nontrivial

/-- Object property on `ModuleCat.{0} (ℤ × ℤ)` cutting out finite free `(ℤ × ℤ)`-modules. -/
def finiteFreeModulesProdInt : ObjectProperty (ModuleCat.{0} (ℤ × ℤ)) :=
  fun X ↦ ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ))

theorem finiteFreeModulesProdInt_def :
    finiteFreeModulesProdInt =
      fun X ↦ ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) := rfl

@[simp, grind =] theorem finiteFreeModulesProdInt_iff (X : ModuleCat.{0} (ℤ × ℤ)) :
    finiteFreeModulesProdInt X ↔
      ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) := Iff.rfl

/-- `TauCeti.finiteFreeModulesProdInt` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFiniteFreeModulesProdInt :
    finiteFreeModulesProdInt.IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, ⟨φ⟩⟩ ↦ ⟨n, ⟨e.symm ≪≫ φ⟩⟩

/-- `TauCeti.finiteFreeModulesProdInt` contains a zero object (`n = 0`). -/
instance instContainsZeroFiniteFreeModulesProdInt : finiteFreeModulesProdInt.ContainsZero where
  exists_zero := ⟨⨁ fun _ : Fin 0 ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ),
    isZero_biproduct_of_isEmpty _, ⟨0, ⟨Iso.refl _⟩⟩⟩

/-- `TauCeti.finiteFreeModulesProdInt` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsFiniteFreeModulesProdInt :
    finiteFreeModulesProdInt.IsClosedUnderBinaryProducts := by
  refine ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ ?_
  rintro _ _ ⟨n, ⟨eX⟩⟩ ⟨m, ⟨eY⟩⟩
  let R := ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)
  exact ⟨n + m, ⟨biprod.mapIso eX eY ≪≫
    (biproductSumIso (fun _ : Fin n ↦ R) (fun _ : Fin m ↦ R)).symm ≪≫
    biproduct.whiskerEquiv finSumFinEquiv fun | .inl _ => Iso.refl R | .inr _ => Iso.refl R⟩⟩

/-- `TauCeti.finiteFreeModulesProdInt` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsFiniteFreeModulesProdInt :
    finiteFreeModulesProdInt.IsClosedUnderFiniteProducts := .mk'

/-- The full subcategory `finiteFreeModulesProdInt.FullSubcategory` admits finite biproducts. -/
instance instHasFiniteBiproductsFiniteFreeModulesProdIntFullSubcategory :
    HasFiniteBiproducts finiteFreeModulesProdInt.FullSubcategory := inferInstance

/-- The regular module `ℤ × ℤ` belongs to `TauCeti.finiteFreeModulesProdInt` (`n = 1`). -/
theorem finiteFreeModulesProdInt_regular :
    finiteFreeModulesProdInt (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) :=
  ⟨1, ⟨{ hom := biproduct.lift fun _ ↦ 𝟙 _, inv := biproduct.π _ 0, hom_inv_id := by simp
         inv_hom_id := biproduct.hom_ext _ _ fun j ↦ by fin_cases j; simp }⟩⟩

/-- The regular `(ℤ × ℤ)`-module viewed inside `finiteFreeModulesProdInt.FullSubcategory`. -/
def finiteFreeProdIntSelfObj : finiteFreeModulesProdInt.FullSubcategory :=
  ⟨ModuleCat.of (ℤ × ℤ) (ℤ × ℤ), finiteFreeModulesProdInt_regular⟩

theorem finiteFreeProdIntSelfObj_def :
    finiteFreeProdIntSelfObj =
      ⟨ModuleCat.of (ℤ × ℤ) (ℤ × ℤ), finiteFreeModulesProdInt_regular⟩ := rfl

@[simp, grind =] theorem finiteFreeProdIntSelfObj_obj :
    finiteFreeProdIntSelfObj.obj = ModuleCat.of (ℤ × ℤ) (ℤ × ℤ) := rfl

/-- Inside `finiteFreeModulesProdInt.FullSubcategory`, the additive closure of `ℤ × ℤ` is `⊤`. -/
theorem additiveClosure_finiteFreeProdIntSelfObj_eq_top :
    additiveClosure finiteFreeProdIntSelfObj = ⊤ := by
  rw [eq_top_iff]; rintro ⟨X, n, ⟨e⟩⟩ htop; let _ := htop
  let φ := finiteFreeModulesProdInt.ι.mapBiproduct fun _ : Fin n ↦ finiteFreeProdIntSelfObj
  exact (additiveClosure finiteFreeProdIntSelfObj).prop_of_iso
    (ObjectProperty.isoMk _ (φ ≪≫ e.symm)) (additiveClosure_biproduct n)

private noncomputable abbrev coordZModTwo (sel : ℤ × ℤ →+* ℤ) : ModuleCat.{0} (ℤ × ℤ) :=
  (ModuleCat.restrictScalars ((Int.castRingHom (ZMod 2)).comp sel)).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))

private noncomputable def homCoordZModTwoEquiv (sel : ℤ × ℤ →+* ℤ) :
    (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ) ⟶ coordZModTwo sel) ≃ ZMod 2 :=
  (ModuleCat.semilinearMapAddEquiv ((Int.castRingHom (ZMod 2)).comp sel)
    (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) (ModuleCat.of (ZMod 2) (ZMod 2))).symm.toEquiv.trans
    { toFun f := f (1 : ℤ × ℤ)
      invFun c := { toFun p := (sel p : ZMod 2) * c, map_add' _ _ := by simp [add_mul],
                    map_smul' _ _ := by simp [mul_assoc] }
      left_inv f := LinearMap.ext fun p ↦ by
        conv_rhs => rw [show p = p • (1 : ℤ × ℤ) by ext <;> simp]
        exact (f.map_smulₛₗ p (1 : ℤ × ℤ)).symm
      right_inv _ := by simp }

private lemma natCard_hom_fst_eq_snd_of_finiteFree {X : ModuleCat.{0} (ℤ × ℤ)}
    (hX : finiteFreeModulesProdInt X) :
    Nat.card (X ⟶ coordZModTwo (RingHom.fst ℤ ℤ)) =
      Nat.card (X ⟶ coordZModTwo (RingHom.snd ℤ ℤ)) := by
  obtain ⟨n, ⟨e⟩⟩ := hX
  let bEq (S : ModuleCat.{0} (ℤ × ℤ)) :
      ((⨁ fun _ : Fin n ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) ⟶ S) ≃
        (Fin n → (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ) ⟶ S)) :=
    { toFun f i := biproduct.ι (fun _ : Fin n ↦ ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) i ≫ f
      invFun := biproduct.desc
      left_inv _ := biproduct.hom_ext' _ _ fun i ↦ biproduct.ι_desc _ i
      right_inv g := funext fun i ↦ biproduct.ι_desc g i }
  have eqv (sel : ℤ × ℤ →+* ℤ) : (X ⟶ coordZModTwo sel) ≃ (Fin n → ZMod 2) :=
    (Iso.homCongr e (Iso.refl _)).trans
      ((bEq _).trans (Equiv.piCongrRight fun _ ↦ homCoordZModTwoEquiv sel))
  exact Nat.card_congr ((eqv (RingHom.fst ℤ ℤ)).trans (eqv (RingHom.snd ℤ ℤ)).symm)

/-- Sharpness of `[IsIdempotentComplete C]`: the full subcategory
`finiteFreeModulesProdInt.FullSubcategory` of finite free `(ℤ × ℤ)`-modules has finite biproducts
and equals `add(ℤ × ℤ)`, yet is not idempotent complete. -/
theorem not_isIdempotentComplete_finiteFreeModulesProdInt :
    ¬ IsIdempotentComplete finiteFreeModulesProdInt.FullSubcategory := by
  intro hIC
  let pMod : finiteFreeProdIntSelfObj.obj ⟶ finiteFreeProdIntSelfObj.obj :=
    ModuleCat.ofHom (LinearMap.lsmul (ℤ × ℤ) (ℤ × ℤ) ((1, 0) : ℤ × ℤ))
  let p : finiteFreeProdIntSelfObj ⟶ finiteFreeProdIntSelfObj := ObjectProperty.homMk pMod
  have hp : p ≫ p = p := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
    fun (x : ℤ × ℤ) ↦ by
      change ((1, 0) : ℤ × ℤ) * (((1, 0) : ℤ × ℤ) * x) = ((1, 0) : ℤ × ℤ) * x; ext <;> simp))
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split finiteFreeProdIntSelfObj p hp
  have hie_hom : i.hom ≫ e.hom = 𝟙 Y.obj := congrArg InducedCategory.Hom.hom hie
  have hei_hom : e.hom ≫ i.hom = pMod := congrArg InducedCategory.Hom.hom hei
  have hip : i.hom ≫ pMod = i.hom :=
    congrArg InducedCategory.Hom.hom
      (show i ≫ p = i by rw [← hei, ← Category.assoc, hie, Category.id_comp])
  have hy_smul (y : Y.obj) : ((1, 0) : ℤ × ℤ) • y = y := by
    have hinj : Function.Injective i.hom.hom := fun y₁ y₂ hy ↦ by
      have hcomp : (i.hom ≫ e.hom).hom = LinearMap.id := congrArg ModuleCat.Hom.hom hie_hom
      exact (LinearMap.congr_fun hcomp y₁).symm.trans
        ((congrArg e.hom.hom hy).trans (LinearMap.congr_fun hcomp y₂))
    exact hinj ((i.hom.hom.map_smul _ y).trans
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hip) y))
  have hsub : Subsingleton (Y.obj ⟶ coordZModTwo (RingHom.snd ℤ ℤ)) :=
    ⟨fun f g ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
      have hz (h : Y.obj ⟶ coordZModTwo (RingHom.snd ℤ ℤ)) : h.hom y = 0 := by
        rw [← hy_smul y, h.hom.map_smul, ModuleCat.restrictScalars.smul_def]
        exact zero_smul (ZMod 2) (show ZMod 2 from h.hom y)
      exact (hz f).trans (hz g).symm⟩
  have hfin_fst : Finite (Y.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ)) := by
    have : Finite (finiteFreeProdIntSelfObj.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ)) :=
      Finite.of_equiv (ZMod 2) (homCoordZModTwoEquiv (RingHom.fst ℤ ℤ)).symm
    refine Finite.of_injective
      (fun f : Y.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ) ↦ e.hom ≫ f) fun f₁ f₂ hf ↦ ?_
    have hi := i.hom ≫= hf
    rwa [← Category.assoc, ← Category.assoc, hie_hom, Category.id_comp, Category.id_comp] at hi
  have hnt_fst : Nontrivial (Y.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ)) := by
    let φ₁ : finiteFreeProdIntSelfObj.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ) :=
      (homCoordZModTwoEquiv (RingHom.fst ℤ ℤ)).symm 1
    refine ⟨0, i.hom ≫ φ₁, fun h0 ↦ ?_⟩
    have hcomp := e.hom ≫= h0.symm
    rw [comp_zero, ← Category.assoc, hei_hom] at hcomp
    have heval : (show ZMod 2 from φ₁.hom (pMod.hom (1 : ℤ × ℤ))) = (0 : ZMod 2) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) (1 : ℤ × ℤ)
    have hp1 : pMod.hom (1 : ℤ × ℤ) = ((1, 0) : ℤ × ℤ) :=
      Prod.ext (mul_one 1) (mul_one 0)
    rw [hp1] at heval
    have hφ1 : (show ZMod 2 from φ₁.hom ((1, 0) : ℤ × ℤ)) = (1 : ZMod 2) := by
      change (((1 : ℤ) : ZMod 2) * 1 : ZMod 2) = 1; simp
    exact one_ne_zero (hφ1.symm.trans heval)
  have hcard_eq := natCard_hom_fst_eq_snd_of_finiteFree Y.property
  have hc1 : 1 < Nat.card (Y.obj ⟶ coordZModTwo (RingHom.fst ℤ ℤ)) := Finite.one_lt_card
  have hc2 : Nat.card (Y.obj ⟶ coordZModTwo (RingHom.snd ℤ ℤ)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩
  omega

/-- Sharpness of `[IsIdempotentComplete C]` for `TauCeti.projectivizationFunctor`: on the full
subcategory `finiteFreeModulesProdInt.FullSubcategory` of finite free `(ℤ × ℤ)`-modules,
`TauCeti.projectivizationFunctor finiteFreeProdIntSelfObj` is not essentially surjective. -/
theorem not_essSurj_projectivizationFunctor_finiteFreeProdInt :
    ¬ (projectivizationFunctor finiteFreeProdIntSelfObj).EssSurj := by
  intro hEss
  have : (projectivizationFunctor finiteFreeProdIntSelfObj).IsEquivalence := { }
  let e1 : finiteFreeModulesProdInt.FullSubcategory ≌
      (additiveClosure finiteFreeProdIntSelfObj).FullSubcategory :=
    { functor := (additiveClosure finiteFreeProdIntSelfObj).lift (𝟭 _) fun X ↦ by
        rw [additiveClosure_finiteFreeProdIntSelfObj_eq_top]; trivial
      inverse := (additiveClosure finiteFreeProdIntSelfObj).ι
      unitIso := Iso.refl _, counitIso := Iso.refl _ }
  let e := e1.trans (projectivizationFunctor finiteFreeProdIntSelfObj).asEquivalence
  exact not_isIdempotentComplete_finiteFreeModulesProdInt
    ((Idempotents.isIdempotentComplete_iff_of_equivalence e).mpr inferInstance)
end NontrivialityAndSharpness
end TauCeti
