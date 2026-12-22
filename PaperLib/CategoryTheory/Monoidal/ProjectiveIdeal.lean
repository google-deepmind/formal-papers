module

public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.RepresentationTheory.FDRep.Pivotal

import Mathlib.Algebra.Field.ZMod
import TauCeti.CategoryTheory.Abelian.Injective.Basic

/-!
# Projective and Injective Tensor Ideals in Rigid Monoidal Categories

This module develops the homological algebra of projective and injective objects in rigid and
pivotal monoidal categories:

- Adjoint mates invert monomorphisms and epimorphisms
  (`PaperLib.CategoryTheory.mono_rightAdjointMate_iff_epi`,
  `PaperLib.CategoryTheory.epi_rightAdjointMate_iff_mono`,
  `PaperLib.CategoryTheory.mono_leftAdjointMate_iff_epi`,
  `PaperLib.CategoryTheory.epi_leftAdjointMate_iff_mono`).
- Right and left dualization swap projective and injective objects
  (`PaperLib.CategoryTheory.projective_rightDual_iff`,
  `PaperLib.CategoryTheory.injective_rightDual_iff`,
  `PaperLib.CategoryTheory.projective_leftDual_iff`,
  `PaperLib.CategoryTheory.injective_leftDual_iff`) and equate `EnoughProjectives` with
  `EnoughInjectives` (`PaperLib.CategoryTheory.enoughProjectives_iff_enoughInjectives`).
- Projective and injective objects form two-sided tensor ideals with respect to objects whose dual
  again admits a dual (`PaperLib.CategoryTheory.projective_tensorObj_right`,
  `PaperLib.CategoryTheory.projective_tensorObj_left`,
  `PaperLib.CategoryTheory.injective_tensorObj_right`,
  `PaperLib.CategoryTheory.injective_tensorObj_left`), and unconditionally in a rigid category
  (`PaperLib.CategoryTheory.projective_tensorObj_of_left`,
  `PaperLib.CategoryTheory.projective_tensorObj_of_right`,
  `PaperLib.CategoryTheory.injective_tensorObj_of_left`,
  `PaperLib.CategoryTheory.injective_tensorObj_of_right`).
- Categorical Maschke criteria: universal projectivity/injectivity is equivalent to projectivity or
  injectivity of the tensor unit
  (`PaperLib.CategoryTheory.forall_projective_iff_projective_unit_of_rightRigid`,
  `PaperLib.CategoryTheory.forall_injective_iff_injective_unit_of_rightRigid`,
  `PaperLib.CategoryTheory.forall_projective_iff_projective_unit_of_leftRigid`,
  `PaperLib.CategoryTheory.forall_injective_iff_injective_unit_of_leftRigid`,
  `PaperLib.CategoryTheory.projective_unit_iff_injective_unit`,
  `PaperLib.CategoryTheory.forall_projective_iff_forall_injective_of_rigid`); any projective object
  with split-epimorphic evaluation or invertible pivotal dimension forces projectivity of the
  tensor unit and hence of all objects
  (`PaperLib.CategoryTheory.projective_unit_of_isSplitEpi_evaluation_left`,
  `PaperLib.CategoryTheory.projective_unit_of_isSplitEpi_evaluation_right`,
  `PaperLib.CategoryTheory.isSplitEpi_evaluation_of_isIso_leftDim`,
  `PaperLib.CategoryTheory.projective_unit_of_projective_of_isIso_leftDim`,
  `PaperLib.CategoryTheory.projective_unit_of_projective_of_isIso_rightDim`,
  `PaperLib.CategoryTheory.projective_of_projective_of_isIso_leftDim`), yielding `SplitEpiCategory`
  and `SplitMonoCategory` (`PaperLib.CategoryTheory.splitEpiCategory_of_projective_unit`,
  `PaperLib.CategoryTheory.splitMonoCategory_of_projective_unit`).
- Nontrivial separation witnesses: `𝟙_ (FGModuleCat ℚ)` is projective with nontrivial endomorphisms
  (`PaperLib.CategoryTheory.nontrivial_end_unit_fgModuleCat_rat`,
  `PaperLib.CategoryTheory.projective_unit_fgModuleCat_rat`), whereas in modular characteristic
  `𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))` has nontrivial endomorphisms and is neither
  projective nor injective (`PaperLib.CategoryTheory.nontrivial_end_unit_fdRep_zmod_two`,
  `PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two`,
  `PaperLib.CategoryTheory.not_injective_unit_fdRep_zmod_two`).

## Main declarations

- `PaperLib.CategoryTheory.mono_rightAdjointMate_iff_epi`,
  `PaperLib.CategoryTheory.epi_rightAdjointMate_iff_mono`,
  `PaperLib.CategoryTheory.mono_leftAdjointMate_iff_epi`,
  `PaperLib.CategoryTheory.epi_leftAdjointMate_iff_mono`: mates swap monomorphisms and
  epimorphisms.
- `PaperLib.CategoryTheory.projective_rightDual_iff`,
  `PaperLib.CategoryTheory.injective_rightDual_iff`,
  `PaperLib.CategoryTheory.projective_leftDual_iff`,
  `PaperLib.CategoryTheory.injective_leftDual_iff`,
  `PaperLib.CategoryTheory.enoughProjectives_iff_enoughInjectives`: duality between projective and
  injective objects and presentations.
- `PaperLib.CategoryTheory.projective_tensorObj_right`,
  `PaperLib.CategoryTheory.projective_tensorObj_left`,
  `PaperLib.CategoryTheory.injective_tensorObj_right`,
  `PaperLib.CategoryTheory.injective_tensorObj_left`: tensor-ideal absorption under dualizable
  objects.
- `PaperLib.CategoryTheory.forall_projective_iff_projective_unit_of_rightRigid`,
  `PaperLib.CategoryTheory.projective_unit_iff_injective_unit`,
  `PaperLib.CategoryTheory.isSplitEpi_evaluation_of_isIso_leftDim`,
  `PaperLib.CategoryTheory.projective_of_projective_of_isIso_leftDim`,
  `PaperLib.CategoryTheory.splitEpiCategory_of_projective_unit`,
  `PaperLib.CategoryTheory.splitMonoCategory_of_projective_unit`: tensor-unit projectivity and
  Maschke-type splitting criteria.
- `PaperLib.CategoryTheory.projective_unit_fgModuleCat_rat`,
  `PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two`,
  `PaperLib.CategoryTheory.not_injective_unit_fdRep_zmod_two`: nontrivial positive and negative
  separation witnesses.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Limits MonoidalCategory ExactPairing

universe v u

section MatesMonoEpi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category, the right adjoint mate of an epimorphism is a monomorphism. -/
theorem mono_rightAdjointMate_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Mono (fᘁ) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg leftAdjointMate hgh
  rw [comp_leftAdjointMate, comp_leftAdjointMate, leftAdjointMate_rightAdjointMate] at h1
  simpa only [rightAdjointMate_leftAdjointMate] using
    congrArg rightAdjointMate ((cancel_epi f).mp h1)

/-- In a rigid monoidal category, if the right adjoint mate `fᘁ` is a monomorphism, then `f` is an
epimorphism. -/
theorem epi_of_mono_rightAdjointMate {X Y : C} (f : X ⟶ Y) [Mono (fᘁ)] : Epi f := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg rightAdjointMate hgh
  rw [comp_rightAdjointMate, comp_rightAdjointMate] at h1
  simpa only [leftAdjointMate_rightAdjointMate] using
    congrArg leftAdjointMate ((cancel_mono (fᘁ)).mp h1)

/-- In a rigid monoidal category, the right adjoint mate `fᘁ` is a monomorphism if and only if `f`
is an epimorphism. -/
theorem mono_rightAdjointMate_iff_epi {X Y : C} (f : X ⟶ Y) : Mono (fᘁ) ↔ Epi f :=
  ⟨fun h ↦ @epi_of_mono_rightAdjointMate _ _ _ _ _ _ f h,
    fun h ↦ @mono_rightAdjointMate_of_epi _ _ _ _ _ _ f h⟩

/-- In a rigid monoidal category, the right adjoint mate of a monomorphism is an epimorphism. -/
theorem epi_rightAdjointMate_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : Epi (fᘁ) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg leftAdjointMate hgh
  rw [comp_leftAdjointMate, comp_leftAdjointMate, leftAdjointMate_rightAdjointMate] at h1
  simpa only [rightAdjointMate_leftAdjointMate] using
    congrArg rightAdjointMate ((cancel_mono f).mp h1)

/-- In a rigid monoidal category, if the right adjoint mate `fᘁ` is an epimorphism, then `f` is a
monomorphism. -/
theorem mono_of_epi_rightAdjointMate {X Y : C} (f : X ⟶ Y) [Epi (fᘁ)] : Mono f := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg rightAdjointMate hgh
  rw [comp_rightAdjointMate, comp_rightAdjointMate] at h1
  simpa only [leftAdjointMate_rightAdjointMate] using
    congrArg leftAdjointMate ((cancel_epi (fᘁ)).mp h1)

/-- In a rigid monoidal category, the right adjoint mate `fᘁ` is an epimorphism if and only if `f`
is a monomorphism. -/
theorem epi_rightAdjointMate_iff_mono {X Y : C} (f : X ⟶ Y) : Epi (fᘁ) ↔ Mono f :=
  ⟨fun h ↦ @mono_of_epi_rightAdjointMate _ _ _ _ _ _ f h,
    fun h ↦ @epi_rightAdjointMate_of_mono _ _ _ _ _ _ f h⟩

/-- In a rigid monoidal category, the left adjoint mate of an epimorphism is a monomorphism. -/
theorem mono_leftAdjointMate_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Mono (ᘁf) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg rightAdjointMate hgh
  rw [comp_rightAdjointMate, comp_rightAdjointMate, rightAdjointMate_leftAdjointMate] at h1
  simpa only [leftAdjointMate_rightAdjointMate] using
    congrArg leftAdjointMate ((cancel_epi f).mp h1)

/-- In a rigid monoidal category, if the left adjoint mate `ᘁf` is a monomorphism, then `f` is an
epimorphism. -/
theorem epi_of_mono_leftAdjointMate {X Y : C} (f : X ⟶ Y) [Mono (ᘁf)] : Epi f := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg leftAdjointMate hgh
  rw [comp_leftAdjointMate, comp_leftAdjointMate] at h1
  simpa only [rightAdjointMate_leftAdjointMate] using
    congrArg rightAdjointMate ((cancel_mono (ᘁf)).mp h1)

/-- In a rigid monoidal category, the left adjoint mate `ᘁf` is a monomorphism if and only if `f`
is an epimorphism. -/
theorem mono_leftAdjointMate_iff_epi {X Y : C} (f : X ⟶ Y) : Mono (ᘁf) ↔ Epi f :=
  ⟨fun h ↦ @epi_of_mono_leftAdjointMate _ _ _ _ _ _ f h,
    fun h ↦ @mono_leftAdjointMate_of_epi _ _ _ _ _ _ f h⟩

/-- In a rigid monoidal category, the left adjoint mate of a monomorphism is an epimorphism. -/
theorem epi_leftAdjointMate_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : Epi (ᘁf) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg rightAdjointMate hgh
  rw [comp_rightAdjointMate, comp_rightAdjointMate, rightAdjointMate_leftAdjointMate] at h1
  simpa only [leftAdjointMate_rightAdjointMate] using
    congrArg leftAdjointMate ((cancel_mono f).mp h1)

/-- In a rigid monoidal category, if the left adjoint mate `ᘁf` is an epimorphism, then `f` is a
monomorphism. -/
theorem mono_of_epi_leftAdjointMate {X Y : C} (f : X ⟶ Y) [Epi (ᘁf)] : Mono f := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have h1 := congrArg leftAdjointMate hgh
  rw [comp_leftAdjointMate, comp_leftAdjointMate] at h1
  simpa only [rightAdjointMate_leftAdjointMate] using
    congrArg rightAdjointMate ((cancel_epi (ᘁf)).mp h1)

/-- In a rigid monoidal category, the left adjoint mate `ᘁf` is an epimorphism if and only if `f`
is a monomorphism. -/
theorem epi_leftAdjointMate_iff_mono {X Y : C} (f : X ⟶ Y) : Epi (ᘁf) ↔ Mono f :=
  ⟨fun h ↦ @mono_of_epi_leftAdjointMate _ _ _ _ _ _ f h,
    fun h ↦ @epi_leftAdjointMate_of_mono _ _ _ _ _ _ f h⟩

end MatesMonoEpi

section DualityProjectiveInjective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category, the right dual `Xᘁ` of an injective object `X` is projective. -/
theorem projective_rightDual_of_injective (X : C) [Injective X] : Projective (Xᘁ) where
  factors {E Y} f e _ := by
    have : Mono (ᘁe) := mono_leftAdjointMate_of_epi e
    obtain ⟨g, hg⟩ := Injective.factors (ᘁf) (ᘁe)
    refine ⟨gᘁ, ?_⟩
    have h := congrArg rightAdjointMate hg
    rwa [comp_rightAdjointMate, rightAdjointMate_leftAdjointMate,
      rightAdjointMate_leftAdjointMate] at h

/-- In a rigid monoidal category, if the right dual `Xᘁ` is projective, then `X` is injective. -/
theorem injective_of_projective_rightDual (X : C) [Projective (Xᘁ)] : Injective X where
  factors {A B} g f _ := by
    have : Epi (fᘁ) := epi_rightAdjointMate_of_mono f
    obtain ⟨k, hk⟩ := Projective.factors (gᘁ) (fᘁ)
    refine ⟨ᘁk, ?_⟩
    have h := congrArg leftAdjointMate hk
    rwa [comp_leftAdjointMate, leftAdjointMate_rightAdjointMate,
      leftAdjointMate_rightAdjointMate] at h

/-- In a rigid monoidal category, the right dual `Xᘁ` is projective if and only if `X` is
injective. -/
@[grind =]
theorem projective_rightDual_iff (X : C) : Projective (Xᘁ) ↔ Injective X :=
  ⟨fun h ↦ @injective_of_projective_rightDual _ _ _ _ X h,
    fun h ↦ @projective_rightDual_of_injective _ _ _ _ X h⟩

/-- In a rigid monoidal category, the right dual `Xᘁ` of a projective object `X` is injective. -/
theorem injective_rightDual_of_projective (X : C) [Projective X] : Injective (Xᘁ) where
  factors {A B} g f _ := by
    have : Epi (ᘁf) := epi_leftAdjointMate_of_mono f
    obtain ⟨k, hk⟩ := Projective.factors (ᘁg) (ᘁf)
    refine ⟨kᘁ, ?_⟩
    have h := congrArg rightAdjointMate hk
    rwa [comp_rightAdjointMate, rightAdjointMate_leftAdjointMate,
      rightAdjointMate_leftAdjointMate] at h

/-- In a rigid monoidal category, if the right dual `Xᘁ` is injective, then `X` is projective. -/
theorem projective_of_injective_rightDual (X : C) [Injective (Xᘁ)] : Projective X where
  factors {E Y} f e _ := by
    have : Mono (eᘁ) := mono_rightAdjointMate_of_epi e
    obtain ⟨k, hk⟩ := Injective.factors (fᘁ) (eᘁ)
    refine ⟨ᘁk, ?_⟩
    have h := congrArg leftAdjointMate hk
    rwa [comp_leftAdjointMate, leftAdjointMate_rightAdjointMate,
      leftAdjointMate_rightAdjointMate] at h

/-- In a rigid monoidal category, the right dual `Xᘁ` is injective if and only if `X` is
projective. -/
@[grind =]
theorem injective_rightDual_iff (X : C) : Injective (Xᘁ) ↔ Projective X :=
  ⟨fun h ↦ @projective_of_injective_rightDual _ _ _ _ X h,
    fun h ↦ @injective_rightDual_of_projective _ _ _ _ X h⟩

/-- In a rigid monoidal category, the left dual `ᘁX` of an injective object `X` is projective. -/
theorem projective_leftDual_of_injective (X : C) [Injective X] : Projective (ᘁX) where
  factors {E Y} f e _ := by
    have : Mono (eᘁ) := mono_rightAdjointMate_of_epi e
    obtain ⟨g, hg⟩ := Injective.factors (fᘁ) (eᘁ)
    refine ⟨ᘁg, ?_⟩
    have h := congrArg leftAdjointMate hg
    rwa [comp_leftAdjointMate, leftAdjointMate_rightAdjointMate,
      leftAdjointMate_rightAdjointMate] at h

/-- In a rigid monoidal category, if the left dual `ᘁX` is projective, then `X` is injective. -/
private theorem injective_of_projective_leftDual (X : C) [Projective (ᘁX)] : Injective X where
  factors {A B} g f _ := by
    have : Epi (ᘁf) := epi_leftAdjointMate_of_mono f
    obtain ⟨k, hk⟩ := Projective.factors (ᘁg) (ᘁf)
    refine ⟨kᘁ, ?_⟩
    have h := congrArg rightAdjointMate hk
    rwa [comp_rightAdjointMate, rightAdjointMate_leftAdjointMate,
      rightAdjointMate_leftAdjointMate] at h

/-- In a rigid monoidal category, the left dual `ᘁX` is projective if and only if `X` is
injective. -/
@[grind =]
theorem projective_leftDual_iff (X : C) : Projective (ᘁX) ↔ Injective X :=
  ⟨fun h ↦ @injective_of_projective_leftDual _ _ _ _ X h,
    fun h ↦ @projective_leftDual_of_injective _ _ _ _ X h⟩

/-- In a rigid monoidal category, the left dual `ᘁX` of a projective object `X` is injective. -/
theorem injective_leftDual_of_projective (X : C) [Projective X] : Injective (ᘁX) where
  factors {A B} g f _ := by
    have : Epi (fᘁ) := epi_rightAdjointMate_of_mono f
    obtain ⟨k, hk⟩ := Projective.factors (gᘁ) (fᘁ)
    refine ⟨ᘁk, ?_⟩
    have h := congrArg leftAdjointMate hk
    rwa [comp_leftAdjointMate, leftAdjointMate_rightAdjointMate,
      leftAdjointMate_rightAdjointMate] at h

/-- In a rigid monoidal category, if the left dual `ᘁX` is injective, then `X` is projective. -/
private theorem projective_of_injective_leftDual (X : C) [Injective (ᘁX)] : Projective X where
  factors {E Y} f e _ := by
    have : Mono (ᘁe) := mono_leftAdjointMate_of_epi e
    obtain ⟨k, hk⟩ := Injective.factors (ᘁf) (ᘁe)
    refine ⟨kᘁ, ?_⟩
    have h := congrArg rightAdjointMate hk
    rwa [comp_rightAdjointMate, rightAdjointMate_leftAdjointMate,
      rightAdjointMate_leftAdjointMate] at h

/-- In a rigid monoidal category, the left dual `ᘁX` is injective if and only if `X` is
projective. -/
@[grind =]
theorem injective_leftDual_iff (X : C) : Injective (ᘁX) ↔ Projective X :=
  ⟨fun h ↦ @projective_of_injective_leftDual _ _ _ _ X h,
    fun h ↦ @injective_leftDual_of_projective _ _ _ _ X h⟩

variable (C) in
/-- A rigid monoidal category with enough projectives also has enough injectives: dualizing a
projective presentation `P ↠ ᘁX` produces a monomorphism `X ≅ (ᘁX)ᘁ ↪ Pᘁ` into the
injective object `Pᘁ`. -/
theorem enoughInjectivesOfEnoughProjectives [EnoughProjectives C] : EnoughInjectives C where
  presentation X := by
    obtain ⟨P⟩ := EnoughProjectives.presentation (ᘁX)
    let e := rightDualIso (HasLeftDual.exact (Y := X)) (RightRigidCategory.rightDual (ᘁX)).exact
    let m : (RightRigidCategory.rightDual (ᘁX)).rightDual ⟶ P.pᘁ :=
      @rightAdjointMate C _ _ P.p (ᘁX) (RightRigidCategory.rightDual P.p)
        (RightRigidCategory.rightDual (ᘁX)) P.f
    have : Mono m := mono_rightAdjointMate_of_epi P.f
    exact ⟨{ J := P.pᘁ
             injective := injective_rightDual_of_projective P.p
             f := e.hom ≫ m
             mono := mono_comp e.hom m }⟩

variable (C) in
/-- A rigid monoidal category with enough injectives also has enough projectives: dualizing an
injective presentation `Xᘁ ↪ I` produces an epimorphism `ᘁI ↠ ᘁ(Xᘁ) ≅ X` out of the
projective object `ᘁI`. -/
theorem enoughProjectivesOfEnoughInjectives [EnoughInjectives C] : EnoughProjectives C where
  presentation X := by
    obtain ⟨I⟩ := EnoughInjectives.presentation (Xᘁ)
    let e := leftDualIso (LeftRigidCategory.leftDual (Xᘁ)).exact (HasRightDual.exact (X := X))
    let q : (ᘁI.J : C) ⟶ (LeftRigidCategory.leftDual (Xᘁ)).leftDual :=
      @leftAdjointMate C _ _ (Xᘁ) I.J (LeftRigidCategory.leftDual (Xᘁ))
        (LeftRigidCategory.leftDual I.J) I.f
    have : Epi q := epi_leftAdjointMate_of_mono I.f
    exact ⟨{ p := ᘁI.J
             projective := projective_leftDual_of_injective I.J
             f := q ≫ e.hom
             epi := epi_comp q e.hom }⟩

variable (C) in
/-- A rigid monoidal category has enough projectives if and only if it has enough injectives. -/
theorem enoughProjectives_iff_enoughInjectives : EnoughProjectives C ↔ EnoughInjectives C :=
  ⟨fun _ ↦ enoughInjectivesOfEnoughProjectives C,
    fun _ ↦ enoughProjectivesOfEnoughInjectives C⟩

end DualityProjectiveInjective

section TensorIdealGeneral

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring a projective object `P` on the right with `X` preserves projectivity whenever `X`
admits a right dual `Xᘁ` which itself admits a right dual (making `- ⊗ Xᘁ` an exact right adjoint
to `- ⊗ X`). -/
theorem projective_tensorObj_right (P X : C) [Projective P] [HasRightDual X]
    [HasRightDual (Xᘁ)] : Projective (P ⊗ X) := by
  have : (tensorRight (Xᘁ)).IsLeftAdjoint :=
    (tensorRightAdjunction (Xᘁ) ((Xᘁ)ᘁ)).isLeftAdjoint
  exact (tensorRightAdjunction X (Xᘁ)).map_projective P ‹Projective P›

/-- Tensoring a projective object `P` on the left with `X` preserves projectivity whenever `X`
admits a left dual `ᘁX` which itself admits a left dual (making `ᘁX ⊗ -` an exact right adjoint
to `X ⊗ -`). -/
theorem projective_tensorObj_left (X P : C) [Projective P] [HasLeftDual X]
    [HasLeftDual (ᘁX)] : Projective (X ⊗ P) := by
  have : (tensorLeft (ᘁX)).IsLeftAdjoint :=
    (tensorLeftAdjunction (ᘁ(ᘁX)) (ᘁX)).isLeftAdjoint
  exact (tensorLeftAdjunction (ᘁX) X).map_projective P ‹Projective P›

/-- Tensoring an injective object `I` on the right with `X` preserves injectivity whenever `X`
admits a left dual `ᘁX` which itself admits a left dual (making `- ⊗ ᘁX` an exact left adjoint
to `- ⊗ X`). -/
theorem injective_tensorObj_right (I X : C) [Injective I] [HasLeftDual X]
    [HasLeftDual (ᘁX)] : Injective (I ⊗ X) := by
  have : (tensorRight (ᘁX)).IsRightAdjoint :=
    (tensorRightAdjunction (ᘁ(ᘁX)) (ᘁX)).isRightAdjoint
  exact (tensorRightAdjunction (ᘁX) X).map_injective I ‹Injective I›

/-- Tensoring an injective object `I` on the left with `X` preserves injectivity whenever `X`
admits a right dual `Xᘁ` which itself admits a right dual (making `Xᘁ ⊗ -` an exact left adjoint
to `X ⊗ -`). -/
theorem injective_tensorObj_left (X I : C) [Injective I] [HasRightDual X]
    [HasRightDual (Xᘁ)] : Injective (X ⊗ I) := by
  have : (tensorLeft (Xᘁ)).IsRightAdjoint :=
    (tensorLeftAdjunction (Xᘁ) ((Xᘁ)ᘁ)).isRightAdjoint
  exact (tensorLeftAdjunction X (Xᘁ)).map_injective I ‹Injective I›

end TensorIdealGeneral

section TensorIdealRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category, projective objects absorb arbitrary objects under right tensor
multiplication. -/
theorem projective_tensorObj_of_left (P X : C) [Projective P] : Projective (P ⊗ X) :=
  projective_tensorObj_right P X

/-- In a rigid monoidal category, projective objects absorb arbitrary objects under left tensor
multiplication. -/
theorem projective_tensorObj_of_right (X P : C) [Projective P] : Projective (X ⊗ P) :=
  projective_tensorObj_left X P

/-- In a rigid monoidal category, injective objects absorb arbitrary objects under right tensor
multiplication. -/
theorem injective_tensorObj_of_left (I X : C) [Injective I] : Injective (I ⊗ X) :=
  injective_tensorObj_right I X

/-- In a rigid monoidal category, injective objects absorb arbitrary objects under left tensor
multiplication. -/
theorem injective_tensorObj_of_right (X I : C) [Injective I] : Injective (X ⊗ I) :=
  injective_tensorObj_left X I

end TensorIdealRigid

section UnitOneSidedRigid

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- In a right rigid monoidal category, every object is projective if and only if the tensor unit
`𝟙_ C` is projective. -/
theorem forall_projective_iff_projective_unit_of_rightRigid [RightRigidCategory C] :
    (∀ X : C, Projective X) ↔ Projective (𝟙_ C) :=
  ⟨fun h ↦ h (𝟙_ C), fun h X ↦
    @Projective.of_iso _ _ _ _ (λ_ X) (@projective_tensorObj_right _ _ _ (𝟙_ C) X h _ _)⟩

/-- In a right rigid monoidal category, every object is injective if and only if the tensor unit
`𝟙_ C` is injective. -/
theorem forall_injective_iff_injective_unit_of_rightRigid [RightRigidCategory C] :
    (∀ X : C, Injective X) ↔ Injective (𝟙_ C) :=
  ⟨fun h ↦ h (𝟙_ C), fun h X ↦
    @Injective.of_iso _ _ _ _ (ρ_ X) (@injective_tensorObj_left _ _ _ X (𝟙_ C) h _ _)⟩

/-- In a right rigid monoidal category with projective tensor unit, every epimorphism splits. -/
theorem splitEpiCategory_of_projective_unit [RightRigidCategory C] [Projective (𝟙_ C)] :
    SplitEpiCategory C where
  isSplitEpi_of_epi {X Y} f _ := by
    have : Projective Y :=
      (forall_projective_iff_projective_unit_of_rightRigid C).mpr ‹Projective (𝟙_ C)› Y
    exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp (𝟙 Y) f⟩

/-- In a left rigid monoidal category, every object is projective if and only if the tensor unit
`𝟙_ C` is projective. -/
theorem forall_projective_iff_projective_unit_of_leftRigid [LeftRigidCategory C] :
    (∀ X : C, Projective X) ↔ Projective (𝟙_ C) :=
  ⟨fun h ↦ h (𝟙_ C), fun h X ↦
    @Projective.of_iso _ _ _ _ (ρ_ X) (@projective_tensorObj_left _ _ _ X (𝟙_ C) h _ _)⟩

/-- In a left rigid monoidal category, every object is injective if and only if the tensor unit
`𝟙_ C` is injective. -/
theorem forall_injective_iff_injective_unit_of_leftRigid [LeftRigidCategory C] :
    (∀ X : C, Injective X) ↔ Injective (𝟙_ C) :=
  ⟨fun h ↦ h (𝟙_ C), fun h X ↦
    @Injective.of_iso _ _ _ _ (λ_ X) (@injective_tensorObj_right _ _ _ (𝟙_ C) X h _ _)⟩

end UnitOneSidedRigid

section UnitRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

variable (C) in
/-- In a rigid monoidal category, the tensor unit `𝟙_ C` is projective if and only if it is
injective. -/
theorem projective_unit_iff_injective_unit : Projective (𝟙_ C) ↔ Injective (𝟙_ C) := by
  have e := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  rw [← Projective.iso_iff e, projective_rightDual_iff]

variable (C) in
/-- In a rigid monoidal category, every object is projective if and only if every object is
injective. -/
theorem forall_projective_iff_forall_injective_of_rigid :
    (∀ X : C, Projective X) ↔ (∀ X : C, Injective X) := by
  rw [forall_projective_iff_projective_unit_of_rightRigid,
    forall_injective_iff_injective_unit_of_rightRigid, projective_unit_iff_injective_unit]

/-- In a rigid monoidal category, if `ExactPairing X Y` has a split-epimorphic evaluation
`ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` and `X` is projective, then the tensor unit `𝟙_ C` is projective. -/
theorem projective_unit_of_isSplitEpi_evaluation_left {X Y : C} [ExactPairing X Y]
    [IsSplitEpi (ε_ X Y)] [Projective X] : Projective (𝟙_ C) := by
  have : Projective (Y ⊗ X) := projective_tensorObj_of_right Y X
  exact Retract.projective { i := section_ (ε_ X Y), r := ε_ X Y, retract := IsSplitEpi.id _ }

/-- In a rigid monoidal category, if `ExactPairing X Y` has a split-epimorphic evaluation
`ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` and `Y` is projective, then the tensor unit `𝟙_ C` is projective. -/
theorem projective_unit_of_isSplitEpi_evaluation_right {X Y : C} [ExactPairing X Y]
    [IsSplitEpi (ε_ X Y)] [Projective Y] : Projective (𝟙_ C) := by
  have : Projective (Y ⊗ X) := projective_tensorObj_of_left Y X
  exact Retract.projective { i := section_ (ε_ X Y), r := ε_ X Y, retract := IsSplitEpi.id _ }

end UnitRigid

section PivotalMaschke

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]

/-- In a pivotal category, if the left dimension `TauCeti.leftDim X` of `X` is an isomorphism in
`End (𝟙_ C)`, then the evaluation morphism `ε_ X (Xᘁ) : Xᘁ ⊗ X ⟶ 𝟙_ C` is a split epimorphism. -/
theorem isSplitEpi_evaluation_of_isIso_leftDim (X : C) [IsIso (TauCeti.leftDim X)] :
    IsSplitEpi (ε_ X (Xᘁ)) := by
  refine IsSplitEpi.mk' ⟨inv (TauCeti.leftDim X) ≫
    @coevaluation C _ _ (Xᘁ) X (TauCeti.pivotalExactPairing X), ?_⟩
  have hd : @coevaluation C _ _ (Xᘁ) X (TauCeti.pivotalExactPairing X) ≫ ε_ X (Xᘁ) =
      TauCeti.leftDim X := by
    rw [← TauCeti.leftTrace_id, TauCeti.leftTrace_def, whiskerLeft_id, Category.id_comp]
  rw [Category.assoc, hd, IsIso.inv_hom_id]

/-- In a pivotal category, the existence of a projective object `P` with invertible left dimension
forces the tensor unit `𝟙_ C` to be projective. -/
theorem projective_unit_of_projective_of_isIso_leftDim (P : C) [Projective P]
    [IsIso (TauCeti.leftDim P)] : Projective (𝟙_ C) := by
  have : IsSplitEpi (ε_ P (Pᘁ)) := isSplitEpi_evaluation_of_isIso_leftDim P
  exact projective_unit_of_isSplitEpi_evaluation_left (X := P) (Y := Pᘁ)

/-- In a pivotal category, the existence of a projective object `P` with invertible right dimension
forces the tensor unit `𝟙_ C` to be projective. -/
theorem projective_unit_of_projective_of_isIso_rightDim (P : C) [Projective P]
    [IsIso (TauCeti.rightDim P)] : Projective (𝟙_ C) := by
  have hdim : IsIso (TauCeti.leftDim (Pᘁ)) := by rwa [TauCeti.leftDim_rightDual]
  have : IsSplitEpi (ε_ (Pᘁ) ((Pᘁ)ᘁ)) := isSplitEpi_evaluation_of_isIso_leftDim (Pᘁ)
  have : Projective ((Pᘁ)ᘁ) := Projective.of_iso (TauCeti.pivotalIsoApp P) ‹Projective P›
  exact projective_unit_of_isSplitEpi_evaluation_right (X := Pᘁ) (Y := (Pᘁ)ᘁ)

/-- Categorical Maschke theorem for pivotal categories: if `C` admits a projective object `P` with
invertible left dimension, then every object `X : C` is projective. -/
theorem projective_of_projective_of_isIso_leftDim (P : C) [Projective P]
    [IsIso (TauCeti.leftDim P)] (X : C) : Projective X :=
  (forall_projective_iff_projective_unit_of_rightRigid C).mpr
    (projective_unit_of_projective_of_isIso_leftDim P) X

end PivotalMaschke

section SplitMonoRigid

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]

/-- In an abelian rigid monoidal category with projective tensor unit, every monomorphism splits. -/
theorem splitMonoCategory_of_projective_unit [Projective (𝟙_ C)] : SplitMonoCategory C where
  isSplitMono_of_mono {X Y} f _ := by
    have hI : Injective (𝟙_ C) := (projective_unit_iff_injective_unit C).mp ‹Projective (𝟙_ C)›
    have : Injective X := (forall_injective_iff_injective_unit_of_rightRigid C).mpr hI X
    exact (TauCeti.injective_iff_forall_isSplitMono X).mp this f

end SplitMonoRigid

section SeparationWitnesses

/-- The endomorphism ring of the tensor unit `𝟙_ (FGModuleCat ℚ)` is nontrivial (`0 ≠ 𝟙`). -/
theorem nontrivial_end_unit_fgModuleCat_rat :
    Nontrivial (𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) :=
  ⟨0, 𝟙 (𝟙_ (FGModuleCat ℚ)), fun h ↦
    one_ne_zero ((congrArg (fun φ : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ) ↦
      φ.hom.hom (1 : ℚ)) h).symm)⟩

/-- Positive Maschke witness: in `FGModuleCat ℚ`, the tensor unit is projective. -/
theorem projective_unit_fgModuleCat_rat : Projective (𝟙_ (FGModuleCat ℚ)) :=
  FGModuleCat.projective ℚ (𝟙_ (FGModuleCat ℚ))

/-- The endomorphism algebra of the trivial representation
`𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))` in modular characteristic `2` is nontrivial. -/
theorem nontrivial_end_unit_fdRep_zmod_two :
    Nontrivial (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))) ⟶
      𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))) :=
  ⟨0, 𝟙 (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))), fun h ↦ by
    have hunit : 𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))) =
        FDRep.of (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) := rfl
    have h1 := congrArg (fun φ : 𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))) ⟶
        𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))) ↦
      (Eq.mp (congrArg (fun X : FDRep (ZMod 2) (Multiplicative (ZMod 2)) ↦ X ⟶ X) hunit) φ)
        |>.hom.hom.hom (1 : ZMod 2)) h
    exact one_ne_zero h1.symm⟩

/-- Negative modular Maschke witness: in `FDRep (ZMod 2) (Multiplicative (ZMod 2))`, where the group
order `2` vanishes in `ZMod 2`, the tensor unit is not projective because the augmentation
epimorphism from the two-coordinate swap representation `ZMod 2 × ZMod 2` has no equivariant
section. -/
theorem not_projective_unit_fdRep_zmod_two :
    ¬ Projective (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))) := by
  intro hP
  let G := Multiplicative (ZMod 2)
  have hunit : 𝟙_ (FDRep (ZMod 2) G) = FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2)) := rfl
  have hP' : Projective (FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2))) := hunit ▸ hP
  let swapLin : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2) |>.toLinearMap
  let ρSwap : Representation (ZMod 2) G (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else swapLin
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply LinearMap.ext
        intro ⟨a, b⟩
        change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then (1 : _ →ₗ[_] _)
            else swapLin) (a, b) =
          (if Multiplicative.toAdd x = 0 then (1 : _ →ₗ[_] _) else swapLin)
            ((if Multiplicative.toAdd y = 0 then (1 : _ →ₗ[_] _) else swapLin) (a, b))
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd x) with hx | hx <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd y) with hy | hy
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [hx, hy, h11, h10, swapLin] }
  let V : FDRep (ZMod 2) G := FDRep.of ρSwap
  let sumLin : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) + LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
  let π : V ⟶ FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2)) :=
    { hom := FGModuleCat.ofHom sumLin
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro ⟨a, b⟩
        change sumLin ((if Multiplicative.toAdd g = 0 then 1 else swapLin) (a, b)) =
          sumLin (a, b)
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g) with hg | hg
        · simp [hg]
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [hg, h10, ↓reduceIte, swapLin, sumLin, LinearMap.add_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
            LinearMap.fst_apply, LinearMap.snd_apply]
          exact add_comm b a }
  have hsurj : Function.Surjective π.hom.hom.hom := fun (r : ZMod 2) ↦
    ⟨(r, 0), by change r + 0 = r; exact add_zero r⟩
  have hEpiMod : Epi ((forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map π.hom) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hEpiFG : Epi π.hom :=
    (forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).epi_of_epi_map hEpiMod
  have hEpi : Epi π := (Action.forget (FGModuleCat (ZMod 2)) G).epi_of_epi_map hEpiFG
  obtain ⟨s, hs⟩ := @Projective.factors _ _ _ hP' V _ (𝟙 _) π hEpi
  let v : ZMod 2 × ZMod 2 := s.hom.hom.hom (1 : ZMod 2)
  let g0 : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hfix : ρSwap g0 v = v := by
    have h1 := congrArg (fun t : (FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2))).V ⟶ V.V ↦
      t.hom.hom (1 : ZMod 2)) (s.comm g0)
    exact h1.symm
  have hcoords : v.2 = v.1 := by
    have hswap : ρSwap g0 v = (v.2, v.1) := rfl
    exact (Prod.ext_iff.mp (hswap.symm.trans hfix)).1
  have hsum1 : v.1 + v.2 = 1 := by
    have h1 := congrArg (fun φ : FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2)) ⟶
        FDRep.of (Representation.trivial (ZMod 2) G (ZMod 2)) ↦
      φ.hom.hom.hom (1 : ZMod 2)) hs
    exact h1
  have hsum0 : v.1 + v.2 = 0 := by
    rw [hcoords]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) v.1 with ha | ha <;>
      · rw [ha]; decide
  exact one_ne_zero (hsum1.symm.trans hsum0)

/-- Negative modular Maschke witness for injectivity: in
`FDRep (ZMod 2) (Multiplicative (ZMod 2))`, the tensor unit is not injective. -/
theorem not_injective_unit_fdRep_zmod_two :
    ¬ Injective (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))) :=
  mt (projective_unit_iff_injective_unit (FDRep (ZMod 2) (Multiplicative (ZMod 2)))).mpr
    not_projective_unit_fdRep_zmod_two

end SeparationWitnesses

end PaperLib.CategoryTheory
