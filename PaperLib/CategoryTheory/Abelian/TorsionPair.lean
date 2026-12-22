module

public import PaperLib.CategoryTheory.Abelian.Preradical
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Dickson Torsion Pairs, Torsion Theories, and Hereditary Torsion Classes

This module develops Dickson torsion pairs `(T, F)`, torsion theories, and hereditary torsion
classes in abelian categories, connecting Hom-orthogonality, canonical short exact decompositions,
idempotent radicals and idempotent quotient functors, Dickson's closure theorem in well-powered
categories with coproducts, the hereditary subobject intersection and left-exactness criteria, and
the classical torsion decomposition in `ModuleCat ℤ`.

## Main declarations
* `CategoryTheory.ShortComplex.ShortExact.isIso_g_of_f_eq_zero`, `isIso_f_of_g_eq_zero`:
  zero-arrow isomorphism criteria in short exact sequences.
* `CategoryTheory.Abelian.IsDicksonTorsionPair`, `IsDicksonTorsionClass`,
  `IsDicksonTorsionFreeClass`, `IsHereditaryTorsionPair`, `IsHereditaryTorsionClass`:
  Dickson torsion pairs, torsion / torsion-free classes, and hereditary torsion pairs / classes.
* `CategoryTheory.Abelian.IsDicksonTorsionPair.torsionPreradical`, `torsionSubfunctor`,
  `torsionFreeQuotientFunctor`, `CategoryTheory.Abelian.Preradical.isDicksonTorsionPair`,
  `CategoryTheory.CopointedEndofunctor.isDicksonTorsionPair`,
  `CategoryTheory.Abelian.Preradical.torsionSubfunctorIso`: functorial torsion decomposition,
  idempotent radical / quotient functor, converse bridges, and round-trip isomorphism.
* `CategoryTheory.Abelian.isDicksonTorsionPair_tfae_of_wellPowered`,
  `CategoryTheory.Abelian.IsDicksonTorsionPair.torsionSubobject_eq_sSup`, `isHereditary_tfae`:
  Dickson's closure theorem, supremum formula, and three-way hereditary characterization.
* `ModuleCat.isDicksonTorsionPair_of_exists_submodule`, `ModuleCat.intTorsionClass`,
  `ModuleCat.intTorsionFreeClass`, `ModuleCat.isHereditaryTorsionPair_int`,
  `ModuleCat.intDivisibleClass`, `ModuleCat.intReducedClass`,
  `ModuleCat.isDicksonTorsionPair_intDivisible`,
  `ModuleCat.not_isHereditaryTorsionPair_intDivisible`,
  `ModuleCat.not_isHereditaryTorsionClass_intDivisibleClass`: submodule criterion in `ModuleCat R`,
  classical hereditary torsion pair `(T_ℤ, F_ℤ)`, non-hereditary divisible--reduced Dickson torsion
  pair `(D_ℤ, R_ℤ)` on `ModuleCat ℤ`, and separation witnesses.
-/

@[expose] public section

namespace CategoryTheory
open Limits ZeroObject
universe w v u

section ZeroOrthogonal
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
/-- Every left Hom-orthogonal `Q.leftOrthogonal` contains all zero objects. -/
theorem ObjectProperty.leftOrthogonal_of_isZero (Q : ObjectProperty C) {X : C} (hX : IsZero X) :
    Q.leftOrthogonal X := (Q.leftOrthogonal_iff X).mpr fun _ φ _ ↦ hX.eq_of_src φ 0

/-- Every right Hom-orthogonal `P.rightOrthogonal` contains all zero objects. -/
theorem ObjectProperty.rightOrthogonal_of_isZero (P : ObjectProperty C) {Y : C} (hY : IsZero Y) :
    P.rightOrthogonal Y := (P.rightOrthogonal_iff Y).mpr fun _ φ _ ↦ hY.eq_of_tgt φ 0
end ZeroOrthogonal

section ShortExactZeroCriteria
variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C]
/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `f = 0`, then `g` is an isomorphism. -/
theorem ShortComplex.ShortExact.isIso_g_of_f_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (hf : S.f = 0) : IsIso S.g := by
  have := hS.mono_f; exact hS.isIso_g_iff.mpr (.of_mono_eq_zero S.f hf)

/-- In a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `g = 0`, then `f` is an isomorphism. -/
theorem ShortComplex.ShortExact.isIso_f_of_g_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (hg : S.g = 0) : IsIso S.f := by
  have := hS.epi_g; exact hS.isIso_f_iff.mpr (.of_epi_eq_zero S.g hg)
end ShortExactZeroCriteria

namespace Abelian

section PreradicalClasses
variable {C : Type u} [Category.{v} C]
namespace Preradical
/-- Torsion class `{X : C | IsIso (Φ.ι.app X)}` associated to a preradical `Φ`. -/
def torsionClass (Φ : Preradical C) : ObjectProperty C := fun X ↦ IsIso (Φ.ι.app X)

/-- Definitional formula for `Φ.torsionClass X`. -/
lemma torsionClass_def (Φ : Preradical C) (X : C) : Φ.torsionClass X = IsIso (Φ.ι.app X) := rfl

/-- Membership in `Φ.torsionClass` is equivalent to `IsIso (Φ.ι.app X)`. -/
@[simp, grind =] theorem mem_torsionClass_iff (Φ : Preradical C) (X : C) :
    Φ.torsionClass X ↔ IsIso (Φ.ι.app X) := Iff.rfl

/-- Torsion-free class `{Y : C | IsZero (Φ.r.obj Y)}` associated to a preradical `Φ`. -/
def torsionFreeClass (Φ : Preradical C) : ObjectProperty C := fun Y ↦ IsZero (Φ.r.obj Y)

/-- Definitional formula for `Φ.torsionFreeClass Y`. -/
lemma torsionFreeClass_def (Φ : Preradical C) (Y : C) :
    Φ.torsionFreeClass Y = IsZero (Φ.r.obj Y) := rfl

/-- Membership in `Φ.torsionFreeClass` is equivalent to `IsZero (Φ.r.obj Y)`. -/
@[simp, grind =] theorem mem_torsionFreeClass_iff (Φ : Preradical C) (Y : C) :
    Φ.torsionFreeClass Y ↔ IsZero (Φ.r.obj Y) := Iff.rfl

/-- `Φ.torsionClass` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTorsionClass (Φ : Preradical C) :
    Φ.torsionClass.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    rw [mem_torsionClass_iff] at hX ⊢
    have : IsIso (Φ.r.map e.hom) := inferInstanceAs (IsIso (Φ.r.mapIso e).hom)
    exact IsIso.of_isIso_fac_left ((Φ.ι.naturality e.hom).trans (by dsimp))

/-- `Φ.torsionFreeClass` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTorsionFreeClass (Φ : Preradical C) :
    Φ.torsionFreeClass.IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso (Φ.r.mapIso e).symm
end Preradical
end PreradicalClasses

section GeneralAbelian
variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Definitions: Dickson Torsion Pairs, Classes, and Hereditariness -/

/-- `(T, F)` is a **Dickson torsion pair** if `T` and `F` are closed under isomorphisms,
`Hom(X, Y) = 0` for `X ∈ T`, `Y ∈ F`, and every `X` has a short exact `(T, F)`-decomposition. -/
def IsDicksonTorsionPair (T F : ObjectProperty C) : Prop :=
  T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
    (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → φ = 0) ∧
    ∀ X : C, ∃ S : ShortComplex C, S.X₂ = X ∧ S.ShortExact ∧ T S.X₁ ∧ F S.X₃

/-- Definitional formula for `IsDicksonTorsionPair T F`. -/
lemma isDicksonTorsionPair_def (T F : ObjectProperty C) :
    IsDicksonTorsionPair T F = (T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → φ = 0) ∧
      ∀ X : C, ∃ S : ShortComplex C, S.X₂ = X ∧ S.ShortExact ∧ T S.X₁ ∧ F S.X₃) := rfl

/-- Characterization of `IsDicksonTorsionPair T F` as iso-closure, Hom-orthogonality, and
existence of short exact `(T, F)`-decompositions. -/
@[grind =] theorem isDicksonTorsionPair_iff {T F : ObjectProperty C} :
    IsDicksonTorsionPair T F ↔ T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → φ = 0) ∧
      ∀ X : C, ∃ S : ShortComplex C, S.X₂ = X ∧ S.ShortExact ∧ T S.X₁ ∧ F S.X₃ := Iff.rfl

/-- `T` is a **Dickson torsion class** if `(T, F)` is a Dickson torsion pair for some `F`. -/
def IsDicksonTorsionClass (T : ObjectProperty C) : Prop := ∃ F, IsDicksonTorsionPair T F

/-- Definitional formula for `IsDicksonTorsionClass T`. -/
lemma isDicksonTorsionClass_def (T : ObjectProperty C) :
    IsDicksonTorsionClass T = ∃ F, IsDicksonTorsionPair T F := rfl

/-- `T` is a Dickson torsion class iff `(T, F)` is a Dickson torsion pair for some `F`. -/
@[grind =] theorem isDicksonTorsionClass_iff {T : ObjectProperty C} :
    IsDicksonTorsionClass T ↔ ∃ F, IsDicksonTorsionPair T F := Iff.rfl

/-- `F` is a **Dickson torsion-free class** if `(T, F)` is a Dickson torsion pair for some `T`. -/
def IsDicksonTorsionFreeClass (F : ObjectProperty C) : Prop := ∃ T, IsDicksonTorsionPair T F

/-- Definitional formula for `IsDicksonTorsionFreeClass F`. -/
lemma isDicksonTorsionFreeClass_def (F : ObjectProperty C) :
    IsDicksonTorsionFreeClass F = ∃ T, IsDicksonTorsionPair T F := rfl

/-- `F` is a Dickson torsion-free class iff `(T, F)` is a Dickson torsion pair for some `T`. -/
@[grind =] theorem isDicksonTorsionFreeClass_iff {F : ObjectProperty C} :
    IsDicksonTorsionFreeClass F ↔ ∃ T, IsDicksonTorsionPair T F := Iff.rfl

/-- A Dickson torsion pair `(T, F)` is **hereditary** if `T` is closed under subobjects. -/
def IsHereditaryTorsionPair (T F : ObjectProperty C) : Prop :=
  IsDicksonTorsionPair T F ∧ T.IsClosedUnderSubobjects

/-- Definitional formula for `IsHereditaryTorsionPair T F`. -/
lemma isHereditaryTorsionPair_def (T F : ObjectProperty C) :
    IsHereditaryTorsionPair T F = (IsDicksonTorsionPair T F ∧ T.IsClosedUnderSubobjects) := rfl

/-- `(T, F)` is a hereditary Dickson torsion pair iff it is a Dickson torsion pair and `T` is
closed under subobjects. -/
@[grind =] theorem isHereditaryTorsionPair_iff {T F : ObjectProperty C} :
    IsHereditaryTorsionPair T F ↔ IsDicksonTorsionPair T F ∧ T.IsClosedUnderSubobjects := Iff.rfl

/-- A torsion class `T` is **hereditary** if `IsTorsionClass T` and `T.IsClosedUnderSubobjects`. -/
class IsHereditaryTorsionClass (T : ObjectProperty C) : Prop extends
  IsTorsionClass T, T.IsClosedUnderSubobjects

/-- `T` is a hereditary torsion class iff `IsTorsionClass T` and `T.IsClosedUnderSubobjects`. -/
@[grind =] theorem isHereditaryTorsionClass_iff {T : ObjectProperty C} :
    IsHereditaryTorsionClass T ↔ IsTorsionClass T ∧ T.IsClosedUnderSubobjects :=
  ⟨fun h ↦ ⟨h.toIsTorsionClass, h.toIsClosedUnderSubobjects⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsHereditaryTorsionClass.mk _ _ _ _ h₁ h₂⟩

/-! ### Chosen Short Exact Decomposition and Double-Orthogonal Closure -/

namespace IsDicksonTorsionPair
/-- `T` is closed under isomorphisms for `(T, F)` a Dickson torsion pair. -/
theorem closedUnderIsomorphisms_left {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    T.IsClosedUnderIsomorphisms := hTF.1

/-- `F` is closed under isomorphisms for `(T, F)` a Dickson torsion pair. -/
theorem closedUnderIsomorphisms_right {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    F.IsClosedUnderIsomorphisms := hTF.2.1

/-- Every morphism from `X ∈ T` to `Y ∈ F` in a Dickson torsion pair `(T, F)` is zero. -/
theorem hom_eq_zero {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) {X Y : C}
    (φ : X ⟶ Y) (hX : T X) (hY : F Y) : φ = 0 := hTF.2.2.1 φ hX hY

/-- Every `X : C` admits a short exact `(T, F)`-decomposition in `IsDicksonTorsionPair`. -/
theorem exists_shortExact {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    ∃ S : ShortComplex C, S.X₂ = X ∧ S.ShortExact ∧ T S.X₁ ∧ F S.X₃ := hTF.2.2.2 X

/-- Construct `IsDicksonTorsionPair T F` from explicit short exact `(T, F)`-decompositions. -/
theorem of_exists_shortExact {T F : ObjectProperty C}
    [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms]
    (hom_zero : ∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → φ = 0)
    (decomp : ∀ X : C, ∃ (TX FX : C) (σ : TX ⟶ X) (τ : X ⟶ FX) (w : σ ≫ τ = 0),
      (ShortComplex.mk σ τ w).ShortExact ∧ T TX ∧ F FX) : IsDicksonTorsionPair T F :=
  ⟨inferInstance, inferInstance, hom_zero, fun X ↦
    let ⟨_, _, σ, τ, w, hS, hT, hF⟩ := decomp X; ⟨ShortComplex.mk σ τ w, rfl, hS, hT, hF⟩⟩

/-- Chosen torsion object `t(X) ∈ T` of `X : C` for a Dickson torsion pair. -/
noncomputable def torsionObj {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    C := (hTF.exists_shortExact X).choose.X₁

/-- Chosen torsion-free quotient object `f(X) ∈ F` of `X : C` for a Dickson torsion pair. -/
noncomputable def torsionFreeObj {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) : C := (hTF.exists_shortExact X).choose.X₃

/-- Chosen monomorphism `σ_X : t(X) ⟶ X` of a Dickson torsion pair. -/
noncomputable def σ {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionObj X ⟶ X :=
  (hTF.exists_shortExact X).choose.f ≫ eqToHom (hTF.exists_shortExact X).choose_spec.1

/-- Chosen epimorphism `τ_X : X ⟶ f(X)` of a Dickson torsion pair. -/
noncomputable def τ {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    X ⟶ hTF.torsionFreeObj X :=
  eqToHom (hTF.exists_shortExact X).choose_spec.1.symm ≫ (hTF.exists_shortExact X).choose.g

/-- The composite `hTF.σ X ≫ hTF.τ X` vanishes. -/
@[reassoc (attr := simp)] lemma σ_comp_τ {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) : hTF.σ X ≫ hTF.τ X = 0 := by
  dsimp [σ, τ, torsionObj, torsionFreeObj]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (hTF.exists_shortExact X).choose.zero

/-- Canonical short complex `0 ⟶ t(X) ⟶ X ⟶ f(X) ⟶ 0` at `X : C`. -/
@[simps!] noncomputable def decompShortComplex {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) (X : C) : ShortComplex C :=
  ShortComplex.mk (hTF.σ X) (hTF.τ X) (hTF.σ_comp_τ X)

/-- The canonical decomposition `0 ⟶ t(X) ⟶ X ⟶ f(X) ⟶ 0` of `X : C` is short exact. -/
theorem shortExact_decompShortComplex {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) : (hTF.decompShortComplex X).ShortExact := by
  let S := (hTF.exists_shortExact X).choose
  let e : S ≅ hTF.decompShortComplex X := ShortComplex.isoMk (Iso.refl S.X₁)
    (eqToIso (hTF.exists_shortExact X).choose_spec.1) (Iso.refl S.X₃) (Category.id_comp _)
    (by dsimp [decompShortComplex, τ, torsionFreeObj]; rw [eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso e (hTF.exists_shortExact X).choose_spec.2.1
section DecompProps
variable {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C)
/-- `σ_X : t(X) ⟶ X` is a monomorphism. -/
theorem mono_σ : Mono (hTF.σ X) := (hTF.shortExact_decompShortComplex X).mono_f

/-- `τ_X : X ⟶ f(X)` is an epimorphism. -/
theorem epi_τ : Epi (hTF.τ X) := (hTF.shortExact_decompShortComplex X).epi_g

/-- The chosen torsion object `t(X)` belongs to `T`. -/
theorem prop_torsionObj : T (hTF.torsionObj X) := (hTF.exists_shortExact X).choose_spec.2.2.1

/-- The chosen torsion-free quotient `f(X)` belongs to `F`. -/
theorem prop_torsionFreeObj : F (hTF.torsionFreeObj X) :=
  (hTF.exists_shortExact X).choose_spec.2.2.2
end DecompProps

/-- For every Dickson torsion pair `(T, F)`, `T.rightOrthogonal = F`. -/
theorem rightOrthogonal_eq {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    T.rightOrthogonal = F := by
  have := hTF.closedUnderIsomorphisms_right; ext Y; rw [ObjectProperty.rightOrthogonal_iff]
  refine ⟨fun hY ↦ ?_, fun hFY X φ hTX ↦ hTF.hom_eq_zero φ hTX hFY⟩
  have : IsIso (hTF.τ Y) := (hTF.shortExact_decompShortComplex Y).isIso_g_of_f_eq_zero
    (hY (hTF.σ Y) (hTF.prop_torsionObj Y))
  exact F.prop_of_iso (asIso (hTF.τ Y)).symm (hTF.prop_torsionFreeObj Y)

/-- For every Dickson torsion pair `(T, F)`, `F.leftOrthogonal = T`. -/
theorem leftOrthogonal_eq {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    F.leftOrthogonal = T := by
  have := hTF.closedUnderIsomorphisms_left; ext X; rw [ObjectProperty.leftOrthogonal_iff]
  refine ⟨fun hX ↦ ?_, fun hTX Y φ hFY ↦ hTF.hom_eq_zero φ hTX hFY⟩
  have : IsIso (hTF.σ X) := (hTF.shortExact_decompShortComplex X).isIso_f_of_g_eq_zero
    (hX (hTF.τ X) (hTF.prop_torsionFreeObj X))
  exact T.prop_of_iso (asIso (hTF.σ X)) (hTF.prop_torsionObj X)

section ClassBridges
variable {T F : ObjectProperty C}
/-- Every Dickson torsion pair `(T, F)` is a torsion theory (`F = T^⊥` and `T = ^⊥ F`). -/
theorem torsionTheory (hTF : IsDicksonTorsionPair T F) : TorsionTheory T F :=
  ⟨hTF.leftOrthogonal_eq, hTF.rightOrthogonal_eq⟩

/-- `T` is a torsion class for `(T, F)` a Dickson torsion pair. -/
theorem isTorsionClass (hTF : IsDicksonTorsionPair T F) : IsTorsionClass T :=
  hTF.torsionTheory.isTorsionClass

/-- `F` is a torsion-free class for `(T, F)` a Dickson torsion pair. -/
theorem isTorsionFreeClass (hTF : IsDicksonTorsionPair T F) : IsTorsionFreeClass F :=
  hTF.torsionTheory.isTorsionFreeClass

/-- `T` is a Dickson torsion class for `(T, F)` a Dickson torsion pair. -/
theorem isDicksonTorsionClass (hTF : IsDicksonTorsionPair T F) : IsDicksonTorsionClass T := ⟨F, hTF⟩

/-- `F` is a Dickson torsion-free class for `(T, F)` a Dickson torsion pair. -/
theorem isDicksonTorsionFreeClass (hTF : IsDicksonTorsionPair T F) : IsDicksonTorsionFreeClass F :=
  ⟨T, hTF⟩
end ClassBridges

/-- Opposite-category duality: `(F.op, T.op)` is a Dickson torsion pair in `Cᵒᵖ`. -/
theorem op {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    IsDicksonTorsionPair F.op T.op := by
  have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
  exact of_exists_shortExact
    (fun _ _ φ hFX hTY ↦ Quiver.Hom.unop_inj (hTF.hom_eq_zero φ.unop hTY hFX)) fun X ↦
    ⟨.op (hTF.torsionFreeObj X.unop), .op (hTF.torsionObj X.unop), (hTF.τ X.unop).op,
      (hTF.σ X.unop).op, by rw [← op_comp, hTF.σ_comp_τ, op_zero],
      (hTF.shortExact_decompShortComplex X.unop).op,
      hTF.prop_torsionFreeObj X.unop, hTF.prop_torsionObj X.unop⟩

/-- Un-opposite duality: `(F.unop, T.unop)` is a Dickson torsion pair in `C`. -/
theorem unop {T F : ObjectProperty Cᵒᵖ} (hTF : IsDicksonTorsionPair T F) :
    IsDicksonTorsionPair F.unop T.unop := by
  have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
  exact of_exists_shortExact
    (fun _ _ φ hFX hTY ↦ Quiver.Hom.op_inj (hTF.hom_eq_zero φ.op hTY hFX)) fun X ↦
    ⟨(hTF.torsionFreeObj (.op X)).unop, (hTF.torsionObj (.op X)).unop, (hTF.τ (.op X)).unop,
      (hTF.σ (.op X)).unop, by rw [← unop_comp, hTF.σ_comp_τ, unop_zero],
      (hTF.shortExact_decompShortComplex (.op X)).unop,
      hTF.prop_torsionFreeObj (.op X), hTF.prop_torsionObj (.op X)⟩

/-- An object `X : C` belongs to `T` iff `σ_X : t(X) ⟶ X` is an isomorphism. -/
theorem iff_isIso_σ {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    T X ↔ IsIso (hTF.σ X) := by
  have := hTF.closedUnderIsomorphisms_left
  refine ⟨fun hTX ↦ (hTF.shortExact_decompShortComplex X).isIso_f_of_g_eq_zero
    (hTF.hom_eq_zero (hTF.τ X) hTX (hTF.prop_torsionFreeObj X)), fun h ↦ ?_⟩
  exact let _ := h; T.prop_of_iso (asIso (hTF.σ X)) (hTF.prop_torsionObj X)

/-- An object `Y : C` belongs to `F` iff `τ_Y : Y ⟶ f(Y)` is an isomorphism. -/
theorem iff_isIso_τ {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (Y : C) :
    F Y ↔ IsIso (hTF.τ Y) := by
  have := hTF.closedUnderIsomorphisms_right
  refine ⟨fun hFY ↦ (hTF.shortExact_decompShortComplex Y).isIso_g_of_f_eq_zero
    (hTF.hom_eq_zero (hTF.σ Y) (hTF.prop_torsionObj Y) hFY), fun h ↦ ?_⟩
  exact let _ := h; F.prop_of_iso (asIso (hTF.τ Y)).symm (hTF.prop_torsionFreeObj Y)

/-- An object `Y : C` belongs to `F` iff its torsion subobject `t(Y)` is a zero object. -/
theorem iff_isZero_torsionObj {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (Y : C) :
    F Y ↔ IsZero (hTF.torsionObj Y) :=
  (hTF.iff_isIso_τ Y).trans (hTF.shortExact_decompShortComplex Y).isIso_g_iff

/-- An object `X : C` belongs to `T` iff its torsion-free quotient `f(X)` is a zero object. -/
theorem iff_isZero_torsionFreeObj {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) : T X ↔ IsZero (hTF.torsionFreeObj X) :=
  (hTF.iff_isIso_σ X).trans (hTF.shortExact_decompShortComplex X).isIso_f_iff
end IsDicksonTorsionPair

/-- `T` is a Dickson torsion class iff `(T, T.rightOrthogonal)` is a Dickson torsion pair. -/
theorem isDicksonTorsionClass_iff_rightOrthogonal (T : ObjectProperty C) :
    IsDicksonTorsionClass T ↔ IsDicksonTorsionPair T T.rightOrthogonal :=
  ⟨fun ⟨_, hTF⟩ ↦ hTF.rightOrthogonal_eq ▸ hTF, fun h ↦ ⟨T.rightOrthogonal, h⟩⟩

/-- `F` is a Dickson torsion-free class iff `(F.leftOrthogonal, F)` is a Dickson torsion pair. -/
theorem isDicksonTorsionFreeClass_iff_leftOrthogonal (F : ObjectProperty C) :
    IsDicksonTorsionFreeClass F ↔ IsDicksonTorsionPair F.leftOrthogonal F :=
  ⟨fun ⟨_, hTF⟩ ↦ hTF.leftOrthogonal_eq ▸ hTF, fun h ↦ ⟨F.leftOrthogonal, h⟩⟩

/-- Every Dickson torsion class is a torsion class. -/
theorem IsDicksonTorsionClass.isTorsionClass {T : ObjectProperty C} (hT : IsDicksonTorsionClass T) :
    IsTorsionClass T := let ⟨_, hTF⟩ := hT; hTF.isTorsionClass

/-- Every Dickson torsion-free class is a torsion-free class. -/
theorem IsDicksonTorsionFreeClass.isTorsionFreeClass {F : ObjectProperty C}
    (hF : IsDicksonTorsionFreeClass F) : IsTorsionFreeClass F :=
  let ⟨_, hTF⟩ := hF; hTF.isTorsionFreeClass

/-- The torsion class `T` of a hereditary Dickson torsion pair `(T, F)` is hereditary. -/
theorem IsHereditaryTorsionPair.isHereditaryTorsionClass {T F : ObjectProperty C}
    (h : IsHereditaryTorsionPair T F) : IsHereditaryTorsionClass T :=
  @IsHereditaryTorsionClass.mk _ _ _ _ h.1.isTorsionClass h.2

/-- The extremal pair `(⊤, IsZero)` is a Dickson torsion pair on `C`. -/
theorem isDicksonTorsionPair_top_isZero :
    IsDicksonTorsionPair (⊤ : ObjectProperty C) (IsZero (C := C)) :=
  IsDicksonTorsionPair.of_exists_shortExact (fun _ _ φ _ hY ↦ hY.eq_of_tgt φ 0) fun X ↦
    ⟨X, 0, 𝟙 X, 0, comp_zero, ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_epi (ShortComplex.mk (𝟙 X) (0 : X ⟶ (0 : C)) comp_zero) rfl).mpr
        inferInstance) inferInstance ((isZero_zero C).epi _), trivial, isZero_zero C⟩

/-- The extremal pair `(⊤, IsZero)` is a hereditary Dickson torsion pair on `C`. -/
theorem isHereditaryTorsionPair_top_isZero :
    IsHereditaryTorsionPair (⊤ : ObjectProperty C) (IsZero (C := C)) :=
  ⟨isDicksonTorsionPair_top_isZero, inferInstance⟩

/-- The extremal pair `(IsZero, ⊤)` is a Dickson torsion pair on `C`. -/
theorem isDicksonTorsionPair_isZero_top :
    IsDicksonTorsionPair (IsZero (C := C)) (⊤ : ObjectProperty C) :=
  IsDicksonTorsionPair.of_exists_shortExact (fun _ _ φ hX _ ↦ hX.eq_of_src φ 0) fun X ↦
    ⟨0, X, 0, 𝟙 X, zero_comp, ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_mono (ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) zero_comp) rfl).mpr
        inferInstance) ((isZero_zero C).mono _) inferInstance, isZero_zero C, trivial⟩

/-- The extremal pair `(IsZero, ⊤)` is a hereditary Dickson torsion pair on `C`. -/
theorem isHereditaryTorsionPair_isZero_top :
    IsHereditaryTorsionPair (IsZero (C := C)) (⊤ : ObjectProperty C) :=
  ⟨isDicksonTorsionPair_isZero_top, inferInstance⟩

private lemma not_isTorsionFreeClass_of_not_zero {P : ObjectProperty C} (h0 : ¬ P 0) :
    ¬ IsTorsionFreeClass P :=
  fun h ↦ h0 (h.rightOrthogonal_leftOrthogonal_eq ▸ P.leftOrthogonal.rightOrthogonal.prop_zero)

private lemma not_isoClosure_singleton_zero_of_not_isZero {X : C} (hX : ¬ IsZero X) :
    ¬ (ObjectProperty.singleton X).isoClosure (0 : C) := by
  rintro ⟨Y, hY, ⟨e⟩⟩
  exact hX (((ObjectProperty.singleton_iff X Y).mp hY) ▸ (isZero_zero C).of_iso e.symm)

/-- The empty class `⊥` is not a torsion class. -/
theorem not_isTorsionClass_bot : ¬ IsTorsionClass (⊥ : ObjectProperty C) :=
  fun _ ↦ (⊥ : ObjectProperty C).prop_zero

/-- The empty class `⊥` is not a Dickson torsion class. -/
theorem not_isDicksonTorsionClass_bot : ¬ IsDicksonTorsionClass (⊥ : ObjectProperty C) :=
  fun h ↦ not_isTorsionClass_bot h.isTorsionClass

/-- The empty class `⊥` is not a torsion-free class. -/
theorem not_isTorsionFreeClass_bot : ¬ IsTorsionFreeClass (⊥ : ObjectProperty C) :=
  not_isTorsionFreeClass_of_not_zero id

/-- The empty class `⊥` is not a Dickson torsion-free class. -/
theorem not_isDicksonTorsionFreeClass_bot : ¬ IsDicksonTorsionFreeClass (⊥ : ObjectProperty C) :=
  fun h ↦ not_isTorsionFreeClass_bot h.isTorsionFreeClass

/-- For a nonzero object `X`, `(singleton X).isoClosure` is not a torsion class. -/
theorem not_isTorsionClass_isoClosure_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsTorsionClass (ObjectProperty.singleton X).isoClosure :=
  fun _ ↦ not_isoClosure_singleton_zero_of_not_isZero hX
    (ObjectProperty.singleton X).isoClosure.prop_zero

/-- For a nonzero object `X`, `(singleton X).isoClosure` is not a Dickson torsion class. -/
theorem not_isDicksonTorsionClass_isoClosure_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsDicksonTorsionClass (ObjectProperty.singleton X).isoClosure :=
  fun h ↦ not_isTorsionClass_isoClosure_singleton hX h.isTorsionClass

/-- For a nonzero object `X`, `{X}` (`singleton X`) is not a torsion class. -/
theorem not_isTorsionClass_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsTorsionClass (ObjectProperty.singleton X) :=
  fun _ ↦ not_isoClosure_singleton_zero_of_not_isZero hX
    ((ObjectProperty.singleton X).le_isoClosure 0 (ObjectProperty.singleton X).prop_zero)

/-- For a nonzero object `X`, `{X}` (`singleton X`) is not a Dickson torsion class. -/
theorem not_isDicksonTorsionClass_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsDicksonTorsionClass (ObjectProperty.singleton X) :=
  fun h ↦ not_isTorsionClass_singleton hX h.isTorsionClass

/-- For a nonzero object `X`, `(singleton X).isoClosure` is not a torsion-free class. -/
theorem not_isTorsionFreeClass_isoClosure_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsTorsionFreeClass (ObjectProperty.singleton X).isoClosure :=
  not_isTorsionFreeClass_of_not_zero (not_isoClosure_singleton_zero_of_not_isZero hX)

/-- For a nonzero object `X`, `(singleton X).isoClosure` is not a Dickson torsion-free class. -/
theorem not_isDicksonTorsionFreeClass_isoClosure_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsDicksonTorsionFreeClass (ObjectProperty.singleton X).isoClosure :=
  fun h ↦ not_isTorsionFreeClass_isoClosure_singleton hX h.isTorsionFreeClass

/-- For a nonzero object `X`, `{X}` (`singleton X`) is not a torsion-free class. -/
theorem not_isTorsionFreeClass_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsTorsionFreeClass (ObjectProperty.singleton X) :=
  not_isTorsionFreeClass_of_not_zero fun h ↦
    not_isoClosure_singleton_zero_of_not_isZero hX ((ObjectProperty.singleton X).le_isoClosure 0 h)

/-- For a nonzero object `X`, `{X}` (`singleton X`) is not a Dickson torsion-free class. -/
theorem not_isDicksonTorsionFreeClass_singleton {X : C} (hX : ¬ IsZero X) :
    ¬ IsDicksonTorsionFreeClass (ObjectProperty.singleton X) :=
  fun h ↦ not_isTorsionFreeClass_singleton hX h.isTorsionFreeClass

/-- Whenever some `X : C` has `Nontrivial (X ⟶ X)`, `(⊤, ⊤)` is not a Dickson torsion pair. -/
theorem not_isDicksonTorsionPair_top_top (h : ∃ X : C, Nontrivial (X ⟶ X)) :
    ¬ IsDicksonTorsionPair (⊤ : ObjectProperty C) ⊤ :=
  fun hTF ↦ let ⟨X, hX⟩ := h; let ⟨φ, hφ⟩ := @exists_ne (X ⟶ X) hX 0
  hφ (hTF.hom_eq_zero φ trivial trivial)

/-- Whenever some `X : C` has `Nontrivial (X ⟶ X)`, `(⊤, ⊤)` is not a torsion theory. -/
theorem not_torsionTheory_top_top (h : ∃ X : C, Nontrivial (X ⟶ X)) :
    ¬ TorsionTheory (⊤ : ObjectProperty C) ⊤ :=
  fun hTF ↦ let ⟨X, hX⟩ := h; let ⟨φ, hφ⟩ := @exists_ne (X ⟶ X) hX 0
  hφ ((hTF.torsion_iff X).mp trivial φ trivial)

/-! ### Functoriality Across Short Exact Sequences & Equivalence with Idempotent Radicals -/

/-- Given short complexes `S₁` and `S₂` with `Hom(S₁.X₁, S₂.X₃) = 0`, any `φ : S₁.X₂ ⟶ S₂.X₂`
satisfies `S₁.f ≫ φ ≫ S₂.g = 0` (`g₂ ∘ φ ∘ f₁ = 0`). -/
theorem ShortExact.comp_eq_zero_of_homOrthogonal {S₁ S₂ : ShortComplex C}
    (horth : ∀ ψ : S₁.X₁ ⟶ S₂.X₃, ψ = 0) (φ : S₁.X₂ ⟶ S₂.X₂) : S₁.f ≫ φ ≫ S₂.g = 0 := horth _

/-- Given short exact `S₂` and `Hom(S₁.X₁, S₂.X₃) = 0`, any `φ : S₁.X₂ ⟶ S₂.X₂` induces a unique
morphism `φ₁ : S₁.X₁ ⟶ S₂.X₁` with `φ₁ ≫ S₂.f = S₁.f ≫ φ`. -/
theorem ShortExact.existsUnique_hom_left_of_homOrthogonal {S₁ S₂ : ShortComplex C}
    (hS₂ : S₂.ShortExact) (horth : ∀ ψ : S₁.X₁ ⟶ S₂.X₃, ψ = 0) (φ : S₁.X₂ ⟶ S₂.X₂) :
    ∃! φ₁ : S₁.X₁ ⟶ S₂.X₁, φ₁ ≫ S₂.f = S₁.f ≫ φ := by
  have := hS₂.mono_f
  obtain ⟨φ₁, hφ₁⟩ := KernelFork.IsLimit.lift' hS₂.fIsKernel (S₁.f ≫ φ)
    (by rw [Category.assoc]; exact horth _)
  exact ⟨φ₁, hφ₁, fun _ hψ ↦ (cancel_mono S₂.f).mp (hψ.trans hφ₁.symm)⟩

/-- Given short exact `S₁` and `Hom(S₁.X₁, S₂.X₃) = 0`, any `φ : S₁.X₂ ⟶ S₂.X₂` induces a unique
morphism `φ₃ : S₁.X₃ ⟶ S₂.X₃` with `S₁.g ≫ φ₃ = φ ≫ S₂.g`. -/
theorem ShortExact.existsUnique_hom_right_of_homOrthogonal {S₁ S₂ : ShortComplex C}
    (hS₁ : S₁.ShortExact) (horth : ∀ ψ : S₁.X₁ ⟶ S₂.X₃, ψ = 0) (φ : S₁.X₂ ⟶ S₂.X₂) :
    ∃! φ₃ : S₁.X₃ ⟶ S₂.X₃, S₁.g ≫ φ₃ = φ ≫ S₂.g := by
  have := hS₁.epi_g
  obtain ⟨φ₃, hφ₃⟩ := CokernelCofork.IsColimit.desc' hS₁.gIsCokernel (φ ≫ S₂.g) (horth _)
  exact ⟨φ₃, hφ₃, fun _ hψ ↦ (cancel_epi S₁.g).mp (hψ.trans hφ₃.symm)⟩

namespace IsDicksonTorsionPair

/-- Given a Dickson torsion pair `(T, F)`, short exact sequences `S₁` with `S₁.X₁ ∈ T` and `S₂`
with `S₂.X₃ ∈ F`, and `φ : S₁.X₂ ⟶ S₂.X₂`, the composite `S₁.f ≫ φ ≫ S₂.g` vanishes and `φ`
induces unique morphisms `φ₁ : S₁.X₁ ⟶ S₂.X₁` and `φ₃ : S₁.X₃ ⟶ S₂.X₃` commuting with `S₁`, `S₂`. -/
theorem existsUnique_hom_of_shortExact {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (hT₁ : T S₁.X₁)
    (hS₂ : S₂.ShortExact) (hF₂ : F S₂.X₃) (φ : S₁.X₂ ⟶ S₂.X₂) :
    S₁.f ≫ φ ≫ S₂.g = 0 ∧ (∃! φ₁ : S₁.X₁ ⟶ S₂.X₁, φ₁ ≫ S₂.f = S₁.f ≫ φ) ∧
      (∃! φ₃ : S₁.X₃ ⟶ S₂.X₃, S₁.g ≫ φ₃ = φ ≫ S₂.g) :=
  let horth : ∀ ψ : S₁.X₁ ⟶ S₂.X₃, ψ = 0 := fun ψ ↦ hTF.hom_eq_zero ψ hT₁ hF₂
  ⟨ShortExact.comp_eq_zero_of_homOrthogonal horth φ,
    ShortExact.existsUnique_hom_left_of_homOrthogonal hS₂ horth φ,
    ShortExact.existsUnique_hom_right_of_homOrthogonal hS₁ horth φ⟩

/-- Unique isomorphism between any two short exact `(T, F)`-decompositions of `X : C` over `𝟙 X`. -/
noncomputable def decompositionUniqueIso {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    {X T₁ F₁ T₂ F₂ : C} {σ₁ : T₁ ⟶ X} {τ₁ : X ⟶ F₁} {w₁ : σ₁ ≫ τ₁ = 0}
    {σ₂ : T₂ ⟶ X} {τ₂ : X ⟶ F₂} {w₂ : σ₂ ≫ τ₂ = 0}
    (hS₁ : (ShortComplex.mk σ₁ τ₁ w₁).ShortExact) (hT₁ : T T₁) (hF₁ : F F₁)
    (hS₂ : (ShortComplex.mk σ₂ τ₂ w₂).ShortExact) (hT₂ : T T₂) (hF₂ : F F₂) :
    ShortComplex.mk σ₁ τ₁ w₁ ≅ ShortComplex.mk σ₂ τ₂ w₂ := by
  have := hS₁.mono_f; have := hS₂.mono_f; have := hS₁.epi_g; have := hS₂.epi_g
  obtain ⟨l₁₂, hl₁₂ : l₁₂ ≫ σ₂ = σ₁⟩ :=
    KernelFork.IsLimit.lift' hS₂.fIsKernel σ₁ (hTF.hom_eq_zero _ hT₁ hF₂)
  obtain ⟨l₂₁, hl₂₁ : l₂₁ ≫ σ₁ = σ₂⟩ :=
    KernelFork.IsLimit.lift' hS₁.fIsKernel σ₂ (hTF.hom_eq_zero _ hT₂ hF₁)
  obtain ⟨d₁₂, hd₁₂ : τ₁ ≫ d₁₂ = τ₂⟩ :=
    CokernelCofork.IsColimit.desc' hS₁.gIsCokernel τ₂ (hTF.hom_eq_zero _ hT₁ hF₂)
  obtain ⟨d₂₁, hd₂₁ : τ₂ ≫ d₂₁ = τ₁⟩ :=
    CokernelCofork.IsColimit.desc' hS₂.gIsCokernel τ₁ (hTF.hom_eq_zero _ hT₂ hF₁)
  exact ShortComplex.isoMk
    ⟨l₁₂, l₂₁, (cancel_mono σ₁).mp (by dsimp; rw [Category.assoc, hl₂₁, hl₁₂, Category.id_comp]),
      (cancel_mono σ₂).mp (by dsimp; rw [Category.assoc, hl₁₂, hl₂₁, Category.id_comp])⟩
    (Iso.refl X)
    ⟨d₁₂, d₂₁, (cancel_epi τ₁).mp (by dsimp; rw [← Category.assoc, hd₁₂, hd₂₁, Category.comp_id]),
      (cancel_epi τ₂).mp (by dsimp; rw [← Category.assoc, hd₂₁, hd₁₂, Category.comp_id])⟩
    (by dsimp; rw [hl₁₂, Category.comp_id]) (by dsimp; rw [Category.id_comp, hd₁₂])

/-- Uniqueness of morphisms of `(T, F)`-decompositions over `𝟙 X`. -/
theorem decomposition_hom_unique {X T₁ F₁ T₂ F₂ : C}
    {σ₁ : T₁ ⟶ X} {τ₁ : X ⟶ F₁} {w₁ : σ₁ ≫ τ₁ = 0}
    {σ₂ : T₂ ⟶ X} {τ₂ : X ⟶ F₂} {w₂ : σ₂ ≫ τ₂ = 0}
    (hS₁ : (ShortComplex.mk σ₁ τ₁ w₁).ShortExact) (hS₂ : (ShortComplex.mk σ₂ τ₂ w₂).ShortExact)
    (α β : ShortComplex.mk σ₁ τ₁ w₁ ⟶ ShortComplex.mk σ₂ τ₂ w₂)
    (hα : α.τ₂ = 𝟙 X) (hβ : β.τ₂ = 𝟙 X) : α = β := by
  have := hS₂.mono_f; have := hS₁.epi_g
  exact ShortComplex.hom_ext _ _
    ((cancel_mono σ₂).mp (α.comm₁₂.trans (by rw [hα, ← hβ, ← β.comm₁₂]))) (hα.trans hβ.symm)
    ((cancel_epi τ₁).mp (α.comm₂₃.symm.trans (by rw [hα, ← hβ, β.comm₂₃])))

/-- Induced morphism `t(φ) : t(X) ⟶ t(Y)` on torsion subobjects for `φ : X ⟶ Y`. -/
noncomputable def torsionMap {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) {X Y : C}
    (φ : X ⟶ Y) : hTF.torsionObj X ⟶ hTF.torsionObj Y :=
  (ShortExact.existsUnique_hom_left_of_homOrthogonal (S₁ := hTF.decompShortComplex X)
    (hTF.shortExact_decompShortComplex Y)
    (fun ψ ↦ hTF.hom_eq_zero ψ (hTF.prop_torsionObj X) (hTF.prop_torsionFreeObj Y)) φ).exists.choose

/-- Compatibility `hTF.torsionMap φ ≫ hTF.σ Y = hTF.σ X ≫ φ`. -/
@[reassoc (attr := simp)] lemma torsionMap_comp_σ {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) {X Y : C} (φ : X ⟶ Y) :
    hTF.torsionMap φ ≫ hTF.σ Y = hTF.σ X ≫ φ :=
  (ShortExact.existsUnique_hom_left_of_homOrthogonal (S₁ := hTF.decompShortComplex X)
    (hTF.shortExact_decompShortComplex Y)
    (fun ψ ↦ hTF.hom_eq_zero ψ (hTF.prop_torsionObj X)
      (hTF.prop_torsionFreeObj Y)) φ).exists.choose_spec

/-- Induced morphism `f(φ) : f(X) ⟶ f(Y)` on torsion-free quotients for `φ : X ⟶ Y`. -/
noncomputable def torsionFreeMap {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) {X Y : C}
    (φ : X ⟶ Y) : hTF.torsionFreeObj X ⟶ hTF.torsionFreeObj Y :=
  (ShortExact.existsUnique_hom_right_of_homOrthogonal (S₂ := hTF.decompShortComplex Y)
    (hTF.shortExact_decompShortComplex X)
    (fun ψ ↦ hTF.hom_eq_zero ψ (hTF.prop_torsionObj X) (hTF.prop_torsionFreeObj Y)) φ).exists.choose

/-- Compatibility `hTF.τ X ≫ hTF.torsionFreeMap φ = φ ≫ hTF.τ Y`. -/
@[reassoc (attr := simp)] lemma τ_comp_torsionFreeMap {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) {X Y : C} (φ : X ⟶ Y) :
    hTF.τ X ≫ hTF.torsionFreeMap φ = φ ≫ hTF.τ Y :=
  (ShortExact.existsUnique_hom_right_of_homOrthogonal (S₂ := hTF.decompShortComplex Y)
    (hTF.shortExact_decompShortComplex X)
    (fun ψ ↦ hTF.hom_eq_zero ψ (hTF.prop_torsionObj X)
      (hTF.prop_torsionFreeObj Y)) φ).exists.choose_spec

/-- The copointed endofunctor `(t, σ)` of a Dickson torsion pair. -/
noncomputable def torsionSubfunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : CopointedEndofunctor C :=
  CopointedEndofunctor.mk
    { obj X := hTF.torsionObj X, map φ := hTF.torsionMap φ
      map_id X := by have := hTF.mono_σ X; exact (cancel_mono (hTF.σ X)).mp (by simp)
      map_comp {X Y Z} φ ψ := by have := hTF.mono_σ Z; exact (cancel_mono (hTF.σ Z)).mp (by simp) }
    { app X := hTF.σ X, naturality _ _ φ := hTF.torsionMap_comp_σ φ }

/-- Object action of `hTF.torsionSubfunctor` is `hTF.torsionObj`. -/
@[simp, grind =] lemma torsionSubfunctor_toFunctor_obj {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionSubfunctor.toFunctor.obj X = hTF.torsionObj X := rfl

/-- Morphism action of `hTF.torsionSubfunctor` is `hTF.torsionMap`. -/
@[simp, grind =] lemma torsionSubfunctor_toFunctor_map {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) {X Y : C} (φ : X ⟶ Y) :
    hTF.torsionSubfunctor.toFunctor.map φ = hTF.torsionMap φ := rfl

/-- Counit component of `hTF.torsionSubfunctor` at `X` is `hTF.σ X`. -/
@[simp, grind =] lemma torsionSubfunctor_counit_app {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionSubfunctor.counit.app X = hTF.σ X := rfl

/-- `(t, σ)` is a subfunctor of `𝟭 C`. -/
instance instIsSubfunctorOfIdTorsionSubfunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionSubfunctor.IsSubfunctorOfId :=
  ⟨fun X ↦ hTF.mono_σ X⟩

/-- The Stenström preradical `Φ_T : Preradical C` associated to a Dickson torsion pair. -/
noncomputable def torsionPreradical {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    Preradical C := hTF.torsionSubfunctor.toPreradical
section TorsionPreradicalSimp
variable {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
/-- Object action of `hTF.torsionPreradical.r` is `hTF.torsionObj`. -/
@[simp, grind =] lemma torsionPreradical_r_obj (X : C) :
    hTF.torsionPreradical.r.obj X = hTF.torsionObj X := rfl

/-- Inclusion component of `hTF.torsionPreradical` at `X` is `hTF.σ X`. -/
@[simp, grind =] lemma torsionPreradical_ι_app (X : C) :
    hTF.torsionPreradical.ι.app X = hTF.σ X := rfl

/-- Morphism action of `hTF.torsionPreradical.r` is `hTF.torsionMap`. -/
@[simp, grind =] lemma torsionPreradical_r_map {X Y : C} (φ : X ⟶ Y) :
    hTF.torsionPreradical.r.map φ = hTF.torsionMap φ := rfl
end TorsionPreradicalSimp
/-- The torsion subobject `t_sub(X) := Subobject.mk σ_X : Subobject X` of `X : C`. -/
noncomputable abbrev torsionSubobject {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) : Subobject X := hTF.torsionPreradical.subobject X

/-- Definitional formula for `hTF.torsionSubobject X`. -/
lemma torsionSubobject_def {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionSubobject X = @Subobject.mk _ _ _ _ (hTF.σ X) (hTF.mono_σ X) := rfl

/-- The pointed endofunctor `(f, τ)` of a Dickson torsion pair. -/
noncomputable def torsionFreeQuotientFunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : PointedEndofunctor C :=
  PointedEndofunctor.mk
    { obj X := hTF.torsionFreeObj X, map φ := hTF.torsionFreeMap φ
      map_id X := by have := hTF.epi_τ X; exact (cancel_epi (hTF.τ X)).mp (by simp)
      map_comp {X Y Z} φ ψ := by have := hTF.epi_τ X; exact (cancel_epi (hTF.τ X)).mp (by simp) }
    { app X := hTF.τ X, naturality _ _ φ := (hTF.τ_comp_torsionFreeMap φ).symm }

/-- Object action of `hTF.torsionFreeQuotientFunctor` is `hTF.torsionFreeObj`. -/
@[simp, grind =] lemma torsionFreeQuotientFunctor_toFunctor_obj {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionFreeQuotientFunctor.toFunctor.obj X = hTF.torsionFreeObj X := rfl

/-- Morphism action of `hTF.torsionFreeQuotientFunctor` is `hTF.torsionFreeMap`. -/
@[simp, grind =] lemma torsionFreeQuotientFunctor_toFunctor_map {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) {X Y : C} (φ : X ⟶ Y) :
    hTF.torsionFreeQuotientFunctor.toFunctor.map φ = hTF.torsionFreeMap φ := rfl

/-- Unit component of `hTF.torsionFreeQuotientFunctor` at `X` is `hTF.τ X`. -/
@[simp, grind =] lemma torsionFreeQuotientFunctor_unit_app {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) (X : C) :
    hTF.torsionFreeQuotientFunctor.unit.app X = hTF.τ X := rfl

/-- `(f, τ)` is a quotient functor of `𝟭 C`. -/
instance instIsQuotientFunctorOfIdTorsionFreeQuotientFunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionFreeQuotientFunctor.IsQuotientFunctorOfId :=
  ⟨fun X ↦ hTF.epi_τ X⟩

/-- Natural isomorphism identifying `(t, σ).cokernelQuotient` with `(f, τ)`. -/
noncomputable def cokernelQuotientIsoTorsionFree {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) :
    hTF.torsionSubfunctor.cokernelQuotient ≅ hTF.torsionFreeQuotientFunctor := by
  let P := hTF.torsionSubfunctor; let Q := hTF.torsionFreeQuotientFunctor
  let isoObj (X : C) : P.cokernelQuotient.toFunctor.obj X ≅ Q.toFunctor.obj X :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (hTF.σ X))
      (hTF.shortExact_decompShortComplex X).gIsCokernel
  have hcomp (X : C) : P.cokernelQuotient.unit.app X ≫ (isoObj X).hom = Q.unit.app X :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (hTF.σ X))
      (hTF.shortExact_decompShortComplex X).gIsCokernel .one
  exact PointedEndofunctor.isoMk (NatIso.ofComponents isoObj
    (PointedEndofunctor.naturality_of_unit_comp (fun X ↦ (isoObj X).hom) hcomp))
    (by ext X; exact hcomp X)

/-- `(t, σ)` is idempotent as a copointed endofunctor. -/
instance instIsIdempotentTorsionSubfunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionSubfunctor.IsIdempotent := by
  rw [← hTF.torsionSubfunctor.isIdempotentSubfunctor_iff_isIdempotent,
    CopointedEndofunctor.isIdempotentSubfunctor_iff]
  intro X; rw [hTF.torsionSubfunctor.map_counit_app]
  exact (hTF.iff_isIso_σ (hTF.torsionObj X)).mp (hTF.prop_torsionObj X)

/-- The preradical `hTF.torsionPreradical` of a Dickson torsion pair is idempotent. -/
instance instIsIdempotentTorsionPreradical {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionPreradical.IsIdempotent :=
  hTF.torsionPreradical.isIdempotent_iff_toCopointedEndofunctor.mpr
    hTF.instIsIdempotentTorsionSubfunctor

/-- `(t, σ)` is a radical (`CopointedEndofunctor.IsRadical`). -/
instance instIsRadicalTorsionSubfunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionSubfunctor.IsRadical where
  isZero_obj_cokernel X := by
    have := hTF.closedUnderIsomorphisms_right
    exact (hTF.iff_isZero_torsionObj _).mp (F.prop_of_iso
      ((PointedEndofunctor.toFunctorIso hTF.cokernelQuotientIsoTorsionFree).app X).symm
      (hTF.prop_torsionFreeObj X))

/-- The preradical `hTF.torsionPreradical` of a Dickson torsion pair is a radical. -/
theorem isRadical_torsionPreradical {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    Preradical.isRadical C hTF.torsionPreradical :=
  hTF.torsionPreradical.isRadical_iff_toCopointedEndofunctor.mpr hTF.instIsRadicalTorsionSubfunctor

/-- Bundled `Radical C` associated to a Dickson torsion pair. -/
noncomputable def toRadical {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    Radical C := ⟨hTF.torsionPreradical, hTF.isRadical_torsionPreradical⟩

/-- The underlying preradical of `hTF.toRadical` is `hTF.torsionPreradical`. -/
@[simp, grind =] lemma toRadical_obj {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    hTF.toRadical.obj = hTF.torsionPreradical := rfl

/-- The cokernel quotient functor `(f, τ)` of a Dickson torsion pair is idempotent. -/
instance instIsIdempotentTorsionFreeQuotientFunctor {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) : hTF.torsionFreeQuotientFunctor.IsIdempotent := by
  have := hTF.instIsSubfunctorOfIdTorsionSubfunctor
  have := hTF.instIsQuotientFunctorOfIdTorsionFreeQuotientFunctor
  have := hTF.instIsRadicalTorsionSubfunctor
  exact (PointedEndofunctor.isIdempotent_iff_of_iso_of_isQuotientFunctorOfId
    hTF.cokernelQuotientIsoTorsionFree).mp
    (hTF.torsionSubfunctor.isRadical_iff_isIdempotent_cokernelQuotient.mp inferInstance)

/-- The torsion endofunctor `t : C ⥤ C` of any Dickson torsion pair is additive. -/
instance instAdditiveTorsionFunctor {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    hTF.torsionPreradical.r.Additive where
  map_add {X Y} f g := by
    apply (cancel_mono (hTF.torsionPreradical.ι.app Y)).mp
    have hnat (u : X ⟶ Y) :
        hTF.torsionPreradical.r.map u ≫ hTF.torsionPreradical.ι.app Y =
          hTF.torsionPreradical.ι.app X ≫ u :=
      (hTF.torsionPreradical.ι.naturality u).trans (by dsimp)
    rw [Preadditive.add_comp, hnat (f + g), hnat f, hnat g, Preadditive.comp_add]
end IsDicksonTorsionPair

/-! ### Converse Construction: Dickson Torsion Pair from an Idempotent Radical -/

/-- Every idempotent radical `Φ : Preradical C` defines `IsDicksonTorsionPair` on its classes. -/
theorem Preradical.isDicksonTorsionPair (Φ : Preradical C) [Φ.IsIdempotent]
    (hRad : Preradical.isRadical C Φ) :
    IsDicksonTorsionPair Φ.torsionClass Φ.torsionFreeClass := by
  refine IsDicksonTorsionPair.of_exists_shortExact (fun X Y ψ hX hY ↦ ?_) fun X ↦ ?_
  · rw [Preradical.mem_torsionClass_iff] at hX; rw [Preradical.mem_torsionFreeClass_iff] at hY
    have hnat : Φ.ι.app X ≫ ψ = Φ.r.map ψ ≫ Φ.ι.app Y :=
      (by dsimp : Φ.ι.app X ≫ ψ = Φ.ι.app X ≫ (𝟭 C).map ψ).trans (Φ.ι.naturality ψ).symm
    have hzero : Φ.ι.app X ≫ ψ = 0 := by rw [hnat, hY.eq_of_src (Φ.ι.app Y) 0, comp_zero]
    exact (cancel_epi (Φ.ι.app X)).mp (hzero.trans comp_zero.symm)
  · exact ⟨Φ.r.obj X, Φ.quotient.obj X, Φ.ι.app X, Φ.π.app X, Φ.ι_π_app X,
      Φ.shortExact_shortComplexObj X, (Preradical.mem_torsionClass_iff Φ _).mpr inferInstance,
      (Preradical.mem_torsionFreeClass_iff Φ _).mpr ((Φ.isRadical_iff_forall_isZero.mp hRad) X)⟩

/-- Every idempotent radical subfunctor `P` of `𝟭 C` defines a Dickson torsion pair. -/
theorem _root_.CategoryTheory.CopointedEndofunctor.isDicksonTorsionPair
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] [P.IsIdempotent] [P.IsRadical] :
    IsDicksonTorsionPair (fun X ↦ IsIso (P.counit.app X)) (fun Y ↦ IsZero (P.toFunctor.obj Y)) := by
  have heq : P.toPreradical.toCopointedEndofunctor = P := P.ofMonoOver_toMonoOver
  have : P.toPreradical.IsIdempotent :=
    P.toPreradical.isIdempotent_iff_toCopointedEndofunctor.mpr (by rw [heq]; infer_instance)
  exact P.toPreradical.isDicksonTorsionPair
    (P.toPreradical.isRadical_iff_toCopointedEndofunctor.mpr (by rw [heq]; infer_instance))

/-- Recovering `(T, F)` from its associated idempotent radical `hTF.torsionPreradical`. -/
theorem IsDicksonTorsionPair.torsionPreradical_classes_eq {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) :
    hTF.torsionPreradical.torsionClass = T ∧ hTF.torsionPreradical.torsionFreeClass = F :=
  ⟨funext fun X ↦ propext (hTF.iff_isIso_σ X).symm,
    funext fun Y ↦ propext (hTF.iff_isZero_torsionObj Y).symm⟩

/-- Round-trip isomorphism `(Φ.isDicksonTorsionPair hRad).torsionSubfunctor ≅ Φ`. -/
noncomputable def Preradical.torsionSubfunctorIso (Φ : Preradical C) [Φ.IsIdempotent]
    (hRad : Preradical.isRadical C Φ) :
    (Φ.isDicksonTorsionPair hRad).torsionSubfunctor ≅ Φ.toCopointedEndofunctor := by
  let hTF := Φ.isDicksonTorsionPair hRad
  let eS (X : C) : hTF.decompShortComplex X ≅ Φ.shortComplexObj X :=
    hTF.decompositionUniqueIso (hTF.shortExact_decompShortComplex X) (hTF.prop_torsionObj X)
      (hTF.prop_torsionFreeObj X) (Φ.shortExact_shortComplexObj X)
      ((Preradical.mem_torsionClass_iff Φ _).mpr inferInstance)
      ((Preradical.mem_torsionFreeClass_iff Φ _).mpr ((Φ.isRadical_iff_forall_isZero.mp hRad) X))
  let isoObj (X : C) : hTF.torsionSubfunctor.toFunctor.obj X ≅
      Φ.toCopointedEndofunctor.toFunctor.obj X := ShortComplex.π₁.mapIso (eS X)
  have hcomp (X : C) : (isoObj X).hom ≫ Φ.toCopointedEndofunctor.counit.app X =
      hTF.torsionSubfunctor.counit.app X := ((eS X).hom.comm₁₂).trans (Category.comp_id _)
  exact CopointedEndofunctor.isoMk (NatIso.ofComponents isoObj
    (CopointedEndofunctor.naturality_of_counit_comp (fun X ↦ (isoObj X).hom) hcomp))
    (by ext X; exact hcomp X)

/-! ### Dickson's Closure Theorem in Well-Powered Categories with Coproducts -/

/-- **Dickson's closure theorem**: in `w`-locally small, `w`-well-powered `C` with `w`-small
coproducts, for isomorphism-closed `T`, `IsDicksonTorsionPair T T^⊥`, `TorsionTheory T T^⊥`, and
closure of `T` under quotients, extensions, and `w`-small coproducts are equivalent. -/
theorem isDicksonTorsionPair_tfae_of_wellPowered (T : ObjectProperty C)
    [T.IsClosedUnderIsomorphisms] [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C] :
    List.TFAE
      [IsDicksonTorsionPair T T.rightOrthogonal, TorsionTheory T T.rightOrthogonal,
       T.IsClosedUnderQuotients ∧ T.IsClosedUnderExtensions ∧
         ∀ J : Type w, T.IsClosedUnderColimitsOfShape (Discrete J)] := by
  tfae_have 1 → 2 := fun h ↦ h.torsionTheory
  tfae_have 2 → 3 := fun h ↦ (isTorsionClass_iff_of_wellPowered.{w} T).mp h.isTorsionClass
  tfae_have 3 → 1 := by
    rintro ⟨hQ, hE, hC⟩
    refine IsDicksonTorsionPair.of_exists_shortExact
      (fun X Y φ hTX hFY ↦ (T.rightOrthogonal_iff Y).mp hFY φ hTX) fun X ↦ ?_
    let A : Subobject X := Subobject.sSup {B : Subobject X | T (B : C)}
    exact ⟨(A : C), cokernel A.arrow, A.arrow, cokernel.π A.arrow, cokernel.condition _,
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) },
      T.prop_subobjectSSup _ fun _ hB ↦ hB, T.rightOrthogonal_cokernel_sSup X⟩
  tfae_finish

/-- Equivalence between `IsDicksonTorsionPair T T^⊥` and `TorsionTheory T T^⊥`. -/
theorem isDicksonTorsionPair_iff_torsionTheory_of_wellPowered (T : ObjectProperty C)
    [T.IsClosedUnderIsomorphisms] [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C] :
    IsDicksonTorsionPair T T.rightOrthogonal ↔ TorsionTheory T T.rightOrthogonal :=
  (isDicksonTorsionPair_tfae_of_wellPowered.{w} T).out 1 2

/-- In a `w`-locally small, `w`-well-powered abelian category with `w`-small coproducts, the
torsion subobject `t_sub(X)` equals `Subobject.sSup {A : Subobject X | T (A : C)}`. -/
theorem IsDicksonTorsionPair.torsionSubobject_eq_sSup {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] (X : C) :
    hTF.torsionSubobject X = Subobject.sSup {A : Subobject X | T (A : C)} := by
  have := hTF.closedUnderIsomorphisms_left; have := hTF.mono_σ X
  refine le_antisymm (Subobject.le_sSup _ _ <|
    T.prop_of_iso (Subobject.underlyingIso (hTF.σ X)).symm (hTF.prop_torsionObj X))
    (Subobject.sSup_le _ _ fun A hA ↦ ?_)
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' (hTF.shortExact_decompShortComplex X).fIsKernel A.arrow
    (hTF.hom_eq_zero _ hA (hTF.prop_torsionFreeObj X))
  rw [torsionSubobject_def]; exact Subobject.le_mk_of_comm u hu

/-! ### Hereditary Subobject Intersection and Left-Exactness Criterion -/

namespace IsDicksonTorsionPair
/-- For `X : C` and `Y : Subobject X`, `(Subobject.map Y.arrow).obj (t_sub(Y)) ≤ Y ⊓ t_sub(X)`. -/
theorem map_torsionSubobject_le_inf {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F)
    (X : C) (Y : Subobject X) :
    (Subobject.map Y.arrow).obj (hTF.torsionSubobject (Y : C)) ≤ Y ⊓ hTF.torsionSubobject X := by
  have := hTF.mono_σ (Y : C); have := hTF.mono_σ X
  rw [hTF.torsionSubobject_def (Y : C), hTF.torsionSubobject_def X, Subobject.map_mk]
  exact le_inf (Subobject.mk_le_of_comm (hTF.σ (Y : C)) rfl)
    (Subobject.mk_le_mk_of_comm (hTF.torsionMap Y.arrow) (hTF.torsionMap_comp_σ Y.arrow))

/-- **Hereditary subobject and left-exactness characterization**: for a Dickson torsion pair
`(T, F)` with torsion endofunctor `t = hTF.torsionPreradical.r`, the following are equivalent:
(1) `IsHereditaryTorsionPair T F`; (2) `(Subobject.map Y.arrow).obj (t_sub(Y)) = Y ⊓ t_sub(X)` for
all `X` and `Y ≤ X`; (3) `PreservesFiniteLimits hTF.torsionPreradical.r`. -/
theorem isHereditary_tfae {T F : ObjectProperty C} (hTF : IsDicksonTorsionPair T F) :
    List.TFAE
      [IsHereditaryTorsionPair T F,
       ∀ (X : C) (Y : Subobject X),
         (Subobject.map Y.arrow).obj (hTF.torsionSubobject (Y : C)) = Y ⊓ hTF.torsionSubobject X,
       PreservesFiniteLimits hTF.torsionPreradical.r] := by
  let Φ := hTF.torsionPreradical
  have hnat : ∀ {A B : C} (u : A ⟶ B), Φ.r.map u ≫ Φ.ι.app B = Φ.ι.app A ≫ u :=
    fun u ↦ (Φ.ι.naturality u).trans (by dsimp)
  have := hTF.closedUnderIsomorphisms_left; have := hTF.instAdditiveTorsionFunctor
  tfae_have 1 → 2 := by
    rintro ⟨_, hSub⟩ X Y; have := hTF.mono_σ (Y : C); have := hTF.mono_σ X
    refine le_antisymm (hTF.map_torsionSubobject_le_inf X Y) ?_
    let I : Subobject X := Y ⊓ hTF.torsionSubobject X
    have hIT : T (I : C) := @ObjectProperty.prop_of_mono _ _ T hSub _ _
      (Subobject.ofLE I (hTF.torsionSubobject X) inf_le_right) inferInstance
      (T.prop_of_iso (Subobject.underlyingIso (Φ.ι.app X)).symm (hTF.prop_torsionObj X))
    obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift'
      (hTF.shortExact_decompShortComplex (Y : C)).fIsKernel (Subobject.ofLE I Y inf_le_left)
      (hTF.hom_eq_zero _ hIT (hTF.prop_torsionFreeObj (Y : C)))
    have hv' : v ≫ hTF.σ (Y : C) = Subobject.ofLE I Y inf_le_left := hv
    rw [hTF.torsionSubobject_def (Y : C), Subobject.map_mk]
    exact Subobject.le_mk_of_comm v ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.arrow) hv').trans (Subobject.ofLE_arrow inf_le_left)))
  tfae_have 2 → 1 := by
    refine fun hInter ↦ ⟨hTF, ⟨fun {Y X} i hi hTX ↦ ?_⟩⟩
    have := hTF.mono_σ X
    have hTop : hTF.torsionSubobject X = ⊤ := hTF.torsionSubobject_def X ▸
      (Subobject.isIso_iff_mk_eq_top _).mp ((hTF.iff_isIso_σ X).mp hTX)
    let S : Subobject X := Subobject.mk i; have := hTF.mono_σ (S : C)
    have heq := hInter X S; rw [hTop, inf_top_eq] at heq
    have hSTop : hTF.torsionSubobject (S : C) = ⊤ := Subobject.map_obj_injective S.arrow
      (heq.trans (by rw [Subobject.map_top, Subobject.mk_arrow]))
    rw [hTF.torsionSubobject_def (S : C)] at hSTop
    exact T.prop_of_iso (Subobject.underlyingIso i)
      ((hTF.iff_isIso_σ (S : C)).mpr ((Subobject.isIso_iff_mk_eq_top _).mpr hSTop))
  tfae_have 3 → 2 := by
    intro hLim X Y; have := hTF.mono_σ (Y : C); have := hTF.mono_σ X
    refine le_antisymm (hTF.map_torsionSubobject_le_inf X Y) ?_
    let I : Subobject X := Y ⊓ hTF.torsionSubobject X
    let v : (I : C) ⟶ Φ.r.obj X := Subobject.ofLE I (hTF.torsionSubobject X) inf_le_right ≫
      (Subobject.underlyingIso (Φ.ι.app X)).hom
    have hv : v ≫ Φ.ι.app X = I.arrow := (Category.assoc _ _ _).trans
      ((congrArg _ (Subobject.underlyingIso_hom_comp_eq_mk (Φ.ι.app X))).trans
        (Subobject.ofLE_arrow inf_le_right))
    let S : ShortComplex C := ShortComplex.mk Y.arrow (cokernel.π Y.arrow) (cokernel.condition _)
    have hMap := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono Φ.r).mp hLim S
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have : Mono (S.map Φ.r).f := hMap.2
    have hv0 : v ≫ Φ.r.map (cokernel.π Y.arrow) = 0 := (cancel_mono (Φ.ι.app _)).mp <| by
      rw [zero_comp, Category.assoc, hnat (cokernel.π Y.arrow), ← Category.assoc, hv,
        ← Subobject.ofLE_arrow (h := (inf_le_left : I ≤ Y)), Category.assoc, cokernel.condition,
        comp_zero]
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' hMap.1.fIsKernel v hv0
    let w' : (I : C) ⟶ Φ.r.obj (Y : C) := w; have hw' : w' ≫ Φ.r.map Y.arrow = v := hw
    have hmk : (Subobject.map Y.arrow).obj (hTF.torsionSubobject (Y : C)) =
        Subobject.mk (Φ.ι.app (Y : C) ≫ Y.arrow) := Subobject.map_mk _ _
    rw [hmk]; exact Subobject.le_mk_of_comm w' ((Category.assoc _ _ _).symm.trans
      (by rw [Category.assoc, ← hnat Y.arrow, ← Category.assoc, hw', hv]))
  tfae_have 2 → 3 := by
    intro hInter
    have : ∀ ⦃X Z : C⦄ (h : X ⟶ Z), PreservesLimit (parallelPair h 0) Φ.r := fun {X Z} h ↦ by
      refine preservesLimit_of_preserves_limit_cone (kernelIsKernel h)
        ((KernelFork.isLimitMapConeEquiv _ Φ.r).invFun ?_)
      let Y : Subobject X := kernelSubobject h
      have heq : Subobject.mk (Φ.ι.app (Y : C) ≫ Y.arrow) = Y ⊓ hTF.torsionSubobject X :=
        (Subobject.map_mk _ _).symm.trans (hInter X Y)
      have : Mono (Φ.r.map (kernel.ι h)) := mono_of_mono_fac (hnat (kernel.ι h))
      have hFac {W : C} (u : W ⟶ Φ.r.obj X) (hu : u ≫ Φ.r.map h = 0) :
          (Subobject.mk (Φ.ι.app (Y : C) ≫ Y.arrow)).Factors (u ≫ Φ.ι.app X) := by
        rw [heq, Subobject.inf_factors]
        exact ⟨kernelSubobject_factors h (u ≫ Φ.ι.app X)
          (by rw [Category.assoc, ← hnat h, ← Category.assoc, hu, zero_comp]),
          (Subobject.mk_factors_iff _ _).mpr ⟨u, rfl⟩⟩
      let liftOf {W : C} (u : W ⟶ Φ.r.obj X) (hu : u ≫ Φ.r.map h = 0) : W ⟶ Φ.r.obj (kernel h) :=
        (Subobject.mk (Φ.ι.app (Y : C) ≫ Y.arrow)).factorThru (u ≫ Φ.ι.app X) (hFac u hu) ≫
          (Subobject.underlyingIso (Φ.ι.app (Y : C) ≫ Y.arrow)).hom ≫
          Φ.r.map (kernelSubobjectIso h).hom
      have hLift {W : C} (u : W ⟶ Φ.r.obj X) (hu : u ≫ Φ.r.map h = 0) :
          liftOf u hu ≫ Φ.r.map (kernel.ι h) = u := (cancel_mono (Φ.ι.app X)).mp <| by
        have hcomp : Φ.r.map (kernelSubobjectIso h).hom ≫ Φ.r.map (kernel.ι h) ≫ Φ.ι.app X =
            Φ.ι.app (Y : C) ≫ Y.arrow := by
          rw [hnat (kernel.ι h), ← Category.assoc, hnat (kernelSubobjectIso h).hom,
            Category.assoc, kernelSubobject_arrow]
        dsimp [liftOf]; rw [Category.assoc, Category.assoc, Category.assoc, hcomp,
          Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
      exact Limits.isLimitAux _ (fun s ↦ liftOf s.ι s.condition)
        (fun s ↦ hLift s.ι s.condition) fun s m hm ↦ (cancel_mono (Φ.r.map (kernel.ι h))).mp
          ((hm : m ≫ Φ.r.map (kernel.ι h) = s.ι).trans (hLift s.ι s.condition).symm)
    exact Functor.preservesFiniteLimits_of_preservesKernels Φ.r
  tfae_finish

/-- `(T, F)` is hereditary iff `(Subobject.map Y.arrow).obj (t_sub(Y)) = Y ⊓ t_sub(X)` for all
`X : C` and `Y : Subobject X`. -/
theorem isHereditary_iff_map_torsionSubobject_eq_inf {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) :
    IsHereditaryTorsionPair T F ↔ ∀ (X : C) (Y : Subobject X),
      (Subobject.map Y.arrow).obj (hTF.torsionSubobject (Y : C)) = Y ⊓ hTF.torsionSubobject X :=
  hTF.isHereditary_tfae.out 1 2

/-- `(T, F)` is hereditary iff the torsion endofunctor `t` preserves finite limits. -/
theorem isHereditary_iff_preservesFiniteLimits {T F : ObjectProperty C}
    (hTF : IsDicksonTorsionPair T F) :
    IsHereditaryTorsionPair T F ↔ PreservesFiniteLimits hTF.torsionPreradical.r :=
  hTF.isHereditary_tfae.out 1 3
end IsDicksonTorsionPair
end GeneralAbelian
end Abelian
end CategoryTheory

/-! ### Submodule Criterion in `ModuleCat R` and Classical Torsion in `ModuleCat ℤ` -/

namespace ModuleCat
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe v u

section SubmoduleCriterion
variable {R : Type u} [Ring R]
/-- **Submodule criterion in `ModuleCat R`**: isomorphism-closed Hom-orthogonal `(T, F)` form a
Dickson torsion pair if every `M` has `N : Submodule R M` with `N ∈ T` and `M ⧸ N ∈ F`. -/
theorem isDicksonTorsionPair_of_exists_submodule (T F : ObjectProperty (ModuleCat.{v} R))
    [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms]
    (hom_zero : ∀ ⦃X Y : ModuleCat.{v} R⦄ (φ : X ⟶ Y), T X → F Y → φ = 0)
    (hSub : ∀ M : ModuleCat.{v} R, ∃ N : Submodule R M,
      T (ModuleCat.of R N) ∧ F (ModuleCat.of R (M ⧸ N))) :
    IsDicksonTorsionPair T F :=
  IsDicksonTorsionPair.of_exists_shortExact hom_zero fun M ↦
    let ⟨N, hTN, hFN⟩ := hSub M
    ⟨N.quotientShortComplex.X₁, N.quotientShortComplex.X₃, N.quotientShortComplex.f,
      N.quotientShortComplex.g, N.quotientShortComplex.zero,
      N.shortExact_quotientShortComplex, hTN, hFN⟩
end SubmoduleCriterion

section ClassicalAbTorsion

/-- Classical torsion class `T_ℤ = {X ∈ Ab | ∀ x ∈ X, ∃ n ≠ 0, n • x = 0}` on `ModuleCat.{u} ℤ`. -/
def intTorsionClass : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun X ↦ ∀ x : X, ∃ n : ℤ, n ≠ 0 ∧ n • x = 0

/-- Definitional formula for `intTorsionClass X`. -/
lemma intTorsionClass_def (X : ModuleCat.{u} ℤ) :
    intTorsionClass X = (∀ x : X, ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) := rfl

/-- Membership in `intTorsionClass` means every element is annihilated by a nonzero integer. -/
@[grind =] theorem mem_intTorsionClass_iff (X : ModuleCat.{u} ℤ) :
    intTorsionClass X ↔ ∀ x : X, ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := Iff.rfl

/-- Classical torsion-free class `F_ℤ = {Y ∈ Ab | ∀ y, ∀ n ≠ 0, n • y = 0 → y = 0}`. -/
def intTorsionFreeClass : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun Y ↦ ∀ (y : Y) (n : ℤ), n ≠ 0 → n • y = 0 → y = 0

/-- Definitional formula for `intTorsionFreeClass Y`. -/
lemma intTorsionFreeClass_def (Y : ModuleCat.{u} ℤ) :
    intTorsionFreeClass Y = (∀ (y : Y) (n : ℤ), n ≠ 0 → n • y = 0 → y = 0) := rfl

/-- Membership in `intTorsionFreeClass` means only `0` is annihilated by a nonzero integer. -/
@[grind =] theorem mem_intTorsionFreeClass_iff (Y : ModuleCat.{u} ℤ) :
    intTorsionFreeClass Y ↔ ∀ (y : Y) (n : ℤ), n ≠ 0 → n • y = 0 → y = 0 := Iff.rfl

/-- `intTorsionClass` is closed under monomorphic subobjects. -/
scoped instance instIsClosedUnderSubobjectsIntTorsionClass :
    intTorsionClass.{u}.IsClosedUnderSubobjects where
  prop_of_mono {X Y} i hi hY x := by
    obtain ⟨n, hn, hnx⟩ := hY (i.hom x)
    exact ⟨n, hn, (ModuleCat.mono_iff_injective i).mp hi (by rw [map_zsmul, hnx, map_zero])⟩

/-- `intTorsionFreeClass` is closed under monomorphic subobjects. -/
scoped instance instIsClosedUnderSubobjectsIntTorsionFreeClass :
    intTorsionFreeClass.{u}.IsClosedUnderSubobjects where
  prop_of_mono {X Y} i hi hY x n hn hnx := (ModuleCat.mono_iff_injective i).mp hi <| by
    rw [map_zero]; exact hY (i.hom x) n hn (by rw [← map_zsmul, hnx, map_zero])

/-- Every morphism in `ModuleCat.{u} ℤ` from `intTorsionClass` to `intTorsionFreeClass` is `0`. -/
theorem hom_eq_zero_of_intTorsion_of_intTorsionFree {X Y : ModuleCat.{u} ℤ} (φ : X ⟶ Y)
    (hX : intTorsionClass X) (hY : intTorsionFreeClass Y) : φ = 0 := by
  ext x; obtain ⟨n, hn, hnx⟩ := hX x
  exact hY (φ.hom x) n hn (by rw [← map_zsmul, hnx, map_zero])

/-- Classical torsion submodule `t_ℤ(X) = {x ∈ X | ∃ n ≠ 0, n • x = 0}` of `X : ModuleCat.{u} ℤ`. -/
def intTorsionSubmodule (X : ModuleCat.{u} ℤ) : Submodule ℤ X where
  carrier := {x : X | ∃ n : ℤ, n ≠ 0 ∧ n • x = 0}
  zero_mem' := ⟨1, one_ne_zero, zsmul_zero 1⟩
  add_mem' := by
    rintro x y ⟨m, hm, hmx⟩ ⟨n, hn, hny⟩; refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    rw [zsmul_add, mul_comm m n, mul_zsmul, hmx, zsmul_zero, zero_add, mul_comm n m, mul_zsmul,
      hny, zsmul_zero]
  smul_mem' := by
    rintro r x ⟨n, hn, hnx⟩; refine ⟨n, hn, ?_⟩
    have hrx : @HSMul.hSMul ℤ X X (@instHSMul ℤ X X.isModule.toSMul) r x = r • x :=
      int_smul_eq_zsmul X.isModule r x
    rw [hrx, ← mul_zsmul, mul_comm n r, mul_zsmul, hnx, zsmul_zero]

/-- An element `x : X` belongs to `intTorsionSubmodule X` iff `∃ n ≠ 0, n • x = 0`. -/
@[grind =] theorem mem_intTorsionSubmodule_iff {X : ModuleCat.{u} ℤ} {x : X} :
    x ∈ intTorsionSubmodule X ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := Iff.rfl

/-- For every `X : ModuleCat.{u} ℤ`, `intTorsionSubmodule X` belongs to `intTorsionClass`. -/
theorem intTorsionClass_torsionSubmodule (X : ModuleCat.{u} ℤ) :
    intTorsionClass (ModuleCat.of ℤ (intTorsionSubmodule X)) := fun x ↦
  let ⟨n, hn, hnx⟩ := mem_intTorsionSubmodule_iff.mp x.property; ⟨n, hn, Subtype.ext hnx⟩

/-- For every `X : ModuleCat.{u} ℤ`, `X ⧸ intTorsionSubmodule X` is in `intTorsionFreeClass`. -/
theorem intTorsionFreeClass_quotient_torsionSubmodule (X : ModuleCat.{u} ℤ) :
    intTorsionFreeClass (ModuleCat.of ℤ (X ⧸ intTorsionSubmodule X)) := by
  intro q n hn hnq
  induction q using Submodule.Quotient.induction_on with | _ x =>
  have hmk : n • (Submodule.Quotient.mk x : X ⧸ intTorsionSubmodule X) =
      Submodule.Quotient.mk (n • x) := (map_zsmul (intTorsionSubmodule X).mkQ n x).symm
  rw [hmk, Submodule.Quotient.mk_eq_zero, mem_intTorsionSubmodule_iff] at hnq
  obtain ⟨m, hm, hmnx⟩ := hnq; rw [Submodule.Quotient.mk_eq_zero, mem_intTorsionSubmodule_iff]
  exact ⟨m * n, mul_ne_zero hm hn, (mul_zsmul x m n).trans hmnx⟩

/-- `(intTorsionClass, intTorsionFreeClass)` is a Dickson torsion pair on `ModuleCat.{u} ℤ`. -/
theorem isDicksonTorsionPair_int :
    IsDicksonTorsionPair intTorsionClass.{u} intTorsionFreeClass.{u} :=
  isDicksonTorsionPair_of_exists_submodule intTorsionClass intTorsionFreeClass
    (fun _ _ φ hX hY ↦ hom_eq_zero_of_intTorsion_of_intTorsionFree φ hX hY)
    fun M ↦ ⟨intTorsionSubmodule M, intTorsionClass_torsionSubmodule M,
      intTorsionFreeClass_quotient_torsionSubmodule M⟩

/-- `intTorsionFreeClass` equals `(intTorsionClass).rightOrthogonal`. -/
theorem intTorsionFreeClass_eq_rightOrthogonal :
    intTorsionFreeClass.{u} = intTorsionClass.{u}.rightOrthogonal :=
  isDicksonTorsionPair_int.rightOrthogonal_eq.symm

/-- `intTorsionClass` equals `(intTorsionFreeClass).leftOrthogonal`. -/
theorem intTorsionClass_eq_leftOrthogonal :
    intTorsionClass.{u} = intTorsionFreeClass.{u}.leftOrthogonal :=
  isDicksonTorsionPair_int.leftOrthogonal_eq.symm

/-- `(intTorsionClass, intTorsionFreeClass)` is a hereditary Dickson torsion pair. -/
theorem isHereditaryTorsionPair_int :
    IsHereditaryTorsionPair intTorsionClass.{u} intTorsionFreeClass.{u} :=
  ⟨isDicksonTorsionPair_int, inferInstance⟩

/-- `intTorsionClass` is a hereditary torsion class on `ModuleCat.{u} ℤ`. -/
scoped instance instIsHereditaryTorsionClassInt : IsHereditaryTorsionClass intTorsionClass.{u} :=
  isHereditaryTorsionPair_int.isHereditaryTorsionClass

/-! ### Nontrivial Separation Witnesses in `Ab = ModuleCat.{0} ℤ` -/

/-- `ZMod 2` belongs to `intTorsionClass` in `ModuleCat.{0} ℤ`. -/
theorem intTorsionClass_zmodTwo : intTorsionClass (ModuleCat.of ℤ (ZMod 2)) :=
  fun x ↦ ⟨2, by decide, by revert x; decide⟩

/-- `ZMod 2` does not belong to `intTorsionFreeClass` in `ModuleCat.{0} ℤ`. -/
theorem not_intTorsionFreeClass_zmodTwo : ¬ intTorsionFreeClass (ModuleCat.of ℤ (ZMod 2)) :=
  fun h ↦ absurd (h (1 : ZMod 2) 2 (by decide) (by decide)) (by decide)

/-- `ℤ` belongs to `intTorsionFreeClass` in `ModuleCat.{0} ℤ`. -/
theorem intTorsionFreeClass_int : intTorsionFreeClass (ModuleCat.of ℤ ℤ) :=
  fun _ _ hn hny ↦ (mul_eq_zero.mp hny).resolve_left hn

/-- `ℤ` does not belong to `intTorsionClass` in `ModuleCat.{0} ℤ`. -/
theorem not_intTorsionClass_int : ¬ intTorsionClass (ModuleCat.of ℤ ℤ) := fun h ↦ by
  obtain ⟨n, hn, h1⟩ := h (1 : ℤ); exact hn (by simpa using h1)

/-- In `ModuleCat.{0} ℤ`, `ℤ ∈ (ZMod 2)^⊥`. -/
theorem rightOrthogonalObj_zmodTwo_int :
    PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj
      (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) :=
  (PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj_iff _ _).mpr fun φ ↦
    hom_eq_zero_of_intTorsion_of_intTorsionFree φ intTorsionClass_zmodTwo intTorsionFreeClass_int

/-- In `ModuleCat.{0} ℤ`, `ZMod 2 ∈ ^⊥ ℤ`. -/
theorem leftOrthogonalObj_int_zmodTwo :
    PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ (ZMod 2)) :=
  (PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_iff_rightOrthogonalObj _ _).mpr
    rightOrthogonalObj_zmodTwo_int

/-- In `ModuleCat.{0} ℤ`, `ℤ ∉ ℤ^⊥`. -/
theorem not_rightOrthogonalObj_intMod_self :
    ¬ PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) := fun h ↦
  not_subsingleton ℤ <| ModuleCat.isZero_iff_subsingleton.mp <|
    (IsZero.iff_id_eq_zero _).mpr
      ((PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj_iff _ _).mp h (𝟙 _))

/-- In `ModuleCat.{0} ℤ`, `ℤ ∉ ^⊥ ℤ`. -/
theorem not_leftOrthogonalObj_intMod_self :
    ¬ PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) :=
  mt (PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_iff_rightOrthogonalObj _ _).mp
    not_rightOrthogonalObj_intMod_self

/-- The biproduct `ZMod 2 ⊞ ℤ` in `ModuleCat.{0} ℤ` does not belong to `intTorsionClass`. -/
theorem not_intTorsionClass_biprod_zmodTwo_int :
    ¬ intTorsionClass (ModuleCat.of ℤ (ZMod 2) ⊞ ModuleCat.of ℤ ℤ) := by
  have := isDicksonTorsionPair_int.{0}.isTorsionClass
  exact fun h ↦ not_intTorsionClass_int (ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h)

/-- The biproduct `ZMod 2 ⊞ ℤ` in `ModuleCat.{0} ℤ` does not belong to `intTorsionFreeClass`. -/
theorem not_intTorsionFreeClass_biprod_zmodTwo_int :
    ¬ intTorsionFreeClass (ModuleCat.of ℤ (ZMod 2) ⊞ ModuleCat.of ℤ ℤ) := by
  have := isDicksonTorsionPair_int.{0}.isTorsionFreeClass
  exact fun h ↦
    not_intTorsionFreeClass_zmodTwo (ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h)

/-- `intTorsionClass` is distinct from `⊤` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionClass_ne_top : intTorsionClass.{0} ≠ (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) :=
  fun h ↦ not_intTorsionClass_int (h ▸ trivial)

/-- `intTorsionClass` is distinct from `IsZero` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionClass_ne_isZero :
    intTorsionClass.{0} ≠ (IsZero (C := ModuleCat.{0} ℤ)) := fun h ↦
  not_subsingleton (ZMod 2) (ModuleCat.isZero_iff_subsingleton.mp (h ▸ intTorsionClass_zmodTwo))

/-- `intTorsionFreeClass` is distinct from `IsZero` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionFreeClass_ne_isZero :
    intTorsionFreeClass.{0} ≠ (IsZero (C := ModuleCat.{0} ℤ)) := fun h ↦
  not_subsingleton ℤ (ModuleCat.isZero_iff_subsingleton.mp (h ▸ intTorsionFreeClass_int))

/-- `intTorsionFreeClass` is distinct from `⊤` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionFreeClass_ne_top :
    intTorsionFreeClass.{0} ≠ (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) :=
  fun h ↦ not_intTorsionFreeClass_zmodTwo (h ▸ trivial)

/-- `(intTorsionClass, intTorsionFreeClass)` is distinct from `(⊤, IsZero)` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionPair_ne_top_isZero : (intTorsionClass.{0}, intTorsionFreeClass.{0}) ≠
    ((⊤ : ObjectProperty (ModuleCat.{0} ℤ)), IsZero (C := ModuleCat.{0} ℤ)) :=
  fun h ↦ intTorsionClass_ne_top (Prod.mk.inj h).1

/-- `(intTorsionClass, intTorsionFreeClass)` is distinct from `(IsZero, ⊤)` on `ModuleCat.{0} ℤ`. -/
theorem intTorsionPair_ne_isZero_top : (intTorsionClass.{0}, intTorsionFreeClass.{0}) ≠
    (IsZero (C := ModuleCat.{0} ℤ), (⊤ : ObjectProperty (ModuleCat.{0} ℤ))) :=
  fun h ↦ intTorsionClass_ne_isZero (Prod.mk.inj h).1
end ClassicalAbTorsion

section DivisibleAbTorsion

/-- Class of divisible abelian groups
`D_ℤ = {X ∈ Ab | ∀ x ∈ X, ∀ n ≠ 0, ∃ y ∈ X, n • y = x}` on `ModuleCat.{u} ℤ`. -/
def intDivisibleClass : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun X ↦ ∀ (x : X) (n : ℤ), n ≠ 0 → ∃ y : X, n • y = x

/-- Definitional formula for `intDivisibleClass X`. -/
lemma intDivisibleClass_def (X : ModuleCat.{u} ℤ) :
    intDivisibleClass X = (∀ (x : X) (n : ℤ), n ≠ 0 → ∃ y : X, n • y = x) := rfl

/-- Membership in `intDivisibleClass` means every element is divisible by every nonzero integer. -/
@[grind =] theorem mem_intDivisibleClass_iff (X : ModuleCat.{u} ℤ) :
    intDivisibleClass X ↔ ∀ (x : X) (n : ℤ), n ≠ 0 → ∃ y : X, n • y = x := Iff.rfl

/-- Class of reduced abelian groups `R_ℤ = D_ℤ^⊥` on `ModuleCat.{u} ℤ`. -/
def intReducedClass : ObjectProperty (ModuleCat.{u} ℤ) :=
  intDivisibleClass.rightOrthogonal

/-- Definitional formula for `intReducedClass Y`. -/
lemma intReducedClass_def (Y : ModuleCat.{u} ℤ) :
    intReducedClass Y = intDivisibleClass.rightOrthogonal Y := rfl

/-- Membership in `intReducedClass` means every morphism from a divisible `ℤ`-module vanishes. -/
@[grind =] theorem mem_intReducedClass_iff (Y : ModuleCat.{u} ℤ) :
    intReducedClass Y ↔ ∀ ⦃X : ModuleCat.{u} ℤ⦄ (φ : X ⟶ Y), intDivisibleClass X → φ = 0 :=
  intDivisibleClass.rightOrthogonal_iff Y

/-- `intDivisibleClass` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsIntDivisibleClass :
    intDivisibleClass.{u}.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX y n hn := by
    obtain ⟨x, hx⟩ := hX (e.inv.hom y) n hn
    refine ⟨e.hom.hom x, ?_⟩
    rw [← map_zsmul, hx]
    exact ConcreteCategory.congr_hom e.inv_hom_id y

/-- `intReducedClass` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsIntReducedClass :
    intReducedClass.{u}.IsClosedUnderIsomorphisms :=
  inferInstanceAs intDivisibleClass.{u}.rightOrthogonal.IsClosedUnderIsomorphisms

/-- Largest divisible submodule of `X : ModuleCat.{u} ℤ`. -/
def intDivisibleSubmodule (X : ModuleCat.{u} ℤ) : Submodule ℤ X :=
  sSup {N : Submodule ℤ X | ∀ (x : N) (n : ℤ), n ≠ 0 → ∃ y : N, n • y = x}

/-- Definitional formula for `intDivisibleSubmodule X`. -/
lemma intDivisibleSubmodule_def (X : ModuleCat.{u} ℤ) :
    intDivisibleSubmodule X =
      sSup {N : Submodule ℤ X | ∀ (x : N) (n : ℤ), n ≠ 0 → ∃ y : N, n • y = x} := rfl

private lemma moduleCat_int_eq_of_module {G : Type u} [AddCommGroup G]
    (m₁ m₂ : Module ℤ G) :
    @ModuleCat.of ℤ _ G _ m₁ = @ModuleCat.of ℤ _ G _ m₂ := by
  congr 1; ext r x; exact (int_smul_eq_zsmul m₁ r x).trans (int_smul_eq_zsmul m₂ r x).symm

/-- For every `X : ModuleCat.{u} ℤ`, `intDivisibleSubmodule X` belongs to `intDivisibleClass`. -/
theorem intDivisibleClass_divisibleSubmodule (X : ModuleCat.{u} ℤ) :
    intDivisibleClass (ModuleCat.of ℤ (intDivisibleSubmodule X)) := by
  intro x n hn
  let M := intDivisibleSubmodule X
  let P : Submodule ℤ X :=
    { carrier := {z : X | ∃ y ∈ M, n • y = z}
      zero_mem' := ⟨0, M.zero_mem, zsmul_zero n⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, M.add_mem hy₁ hy₂, zsmul_add y₁ y₂ n⟩
      smul_mem' := by
        rintro r _ ⟨y, hy, rfl⟩
        have h1 : @HSMul.hSMul ℤ X X (@instHSMul ℤ X X.isModule.toSMul) r y = r • y :=
          int_smul_eq_zsmul X.isModule r y
        have h2 : @HSMul.hSMul ℤ X X (@instHSMul ℤ X X.isModule.toSMul) r (n • y) = r • (n • y) :=
          int_smul_eq_zsmul X.isModule r (n • y)
        refine ⟨r • y, h1 ▸ M.smul_mem r hy, ?_⟩
        rw [h2, ← mul_zsmul, mul_comm n r, mul_zsmul] }
  have hMP : M ≤ P := sSup_le fun N hN z hz ↦ by
    obtain ⟨y, hy⟩ := hN ⟨z, hz⟩ n hn
    exact ⟨y.val, (le_sSup hN : N ≤ M) y.property, congrArg Subtype.val hy⟩
  obtain ⟨y, hyM, hny⟩ := hMP x.property
  exact ⟨⟨y, hyM⟩, Subtype.ext hny⟩

/-- For every `X : ModuleCat.{u} ℤ`, `X ⧸ intDivisibleSubmodule X` is in `intReducedClass`. -/
theorem intReducedClass_quotient_divisibleSubmodule (X : ModuleCat.{u} ℤ) :
    intReducedClass (ModuleCat.of ℤ (X ⧸ intDivisibleSubmodule X)) := by
  let M := intDivisibleSubmodule X
  rw [mem_intReducedClass_iff]
  intro D φ hD
  let N : Submodule ℤ X :=
    { carrier := {x : X | ∃ d : D, φ.hom d = Submodule.Quotient.mk x}
      zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
      add_mem' := by
        rintro x₁ x₂ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
        exact ⟨d₁ + d₂, by rw [map_add, hd₁, hd₂]; rfl⟩
      smul_mem' := by
        rintro r x ⟨d, hd⟩
        refine ⟨r • d, ?_⟩
        have h2 : @HSMul.hSMul ℤ X X (@instHSMul ℤ X X.isModule.toSMul) r x = r • x :=
          int_smul_eq_zsmul X.isModule r x
        rw [map_zsmul, hd, h2]
        exact (map_zsmul M.mkQ r x).symm }
  have hNdiv : ∀ (x : N) (n : ℤ), n ≠ 0 → ∃ y : N, n • y = x := by
    intro x n hn
    obtain ⟨d, hd⟩ := x.property
    obtain ⟨d', hd'⟩ := hD d n hn
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective M (φ.hom d')
    have hm : x.val - n • z ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change M.mkQ (x.val - n • z) = 0
      rw [map_sub, map_zsmul]
      change (Submodule.Quotient.mk x.val : X ⧸ M) -
        n • (Submodule.Quotient.mk z : X ⧸ M) = 0
      rw [hz, ← hd, ← map_zsmul, hd', sub_self]
    obtain ⟨w, hw⟩ := intDivisibleClass_divisibleSubmodule X ⟨x.val - n • z, hm⟩ n hn
    have hnw : n • w.val = x.val - n • z := congrArg Subtype.val hw
    have hyN : z + w.val ∈ N := by
      refine ⟨d', ?_⟩
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).mpr w.property, add_zero]
      exact hz.symm
    refine ⟨⟨z + w.val, hyN⟩, Subtype.ext ?_⟩
    change n • (z + w.val) = x.val
    rw [zsmul_add, hnw, add_sub_cancel]
  have hNM : N ≤ M := le_sSup hNdiv
  ext d
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective M (φ.hom d)
  have hxN : x ∈ N := ⟨d, hx.symm⟩
  exact hx.symm.trans ((Submodule.Quotient.mk_eq_zero M).mpr (hNM hxN))

/-- `(intDivisibleClass, intReducedClass)` is a Dickson torsion pair on `ModuleCat.{u} ℤ`. -/
theorem isDicksonTorsionPair_intDivisible :
    IsDicksonTorsionPair intDivisibleClass.{u} intReducedClass.{u} :=
  isDicksonTorsionPair_of_exists_submodule intDivisibleClass intReducedClass
    (fun _ _ φ hX hY ↦ (mem_intReducedClass_iff _).mp hY φ hX)
    fun M ↦ ⟨intDivisibleSubmodule M, intDivisibleClass_divisibleSubmodule M,
      (moduleCat_int_eq_of_module (G := M ⧸ intDivisibleSubmodule M)
        (AddCommGroup.toIntModule (M ⧸ intDivisibleSubmodule M))
        (Submodule.Quotient.module (intDivisibleSubmodule M))) ▸
        intReducedClass_quotient_divisibleSubmodule M⟩

/-- `intDivisibleClass` equals `(intReducedClass).leftOrthogonal`. -/
theorem intDivisibleClass_eq_leftOrthogonal :
    intDivisibleClass.{u} = intReducedClass.{u}.leftOrthogonal :=
  isDicksonTorsionPair_intDivisible.leftOrthogonal_eq.symm

/-- `intDivisibleClass` is a torsion class on `ModuleCat.{u} ℤ`. -/
scoped instance instIsTorsionClassIntDivisibleClass : IsTorsionClass intDivisibleClass.{u} :=
  isDicksonTorsionPair_intDivisible.isTorsionClass

/-- `ℚ` belongs to `intDivisibleClass` in `ModuleCat.{0} ℤ`. -/
theorem intDivisibleClass_rat : intDivisibleClass (ModuleCat.of ℤ ℚ) := fun q n hn ↦
  ⟨q / (n : ℚ), by
    change n • (q / (n : ℚ)) = q
    rw [zsmul_eq_mul, mul_div_cancel₀ q (Int.cast_ne_zero.mpr hn)]⟩

/-- `ℤ` does not belong to `intDivisibleClass` in `ModuleCat.{0} ℤ`. -/
theorem not_intDivisibleClass_int : ¬ intDivisibleClass (ModuleCat.of ℤ ℤ) := fun h ↦ by
  obtain ⟨y, hy⟩ := h (1 : ℤ) 2 (by decide)
  let y' : ℤ := y
  have hy' : 2 * y' = 1 := by simpa [y', zsmul_eq_mul] using hy
  omega

/-- `ℤ` belongs to `intReducedClass` in `ModuleCat.{0} ℤ`. -/
theorem intReducedClass_int : intReducedClass (ModuleCat.of ℤ ℤ) := by
  rw [mem_intReducedClass_iff]
  intro X φ hX
  ext x
  let a : ℤ := φ.hom x
  change a = 0
  by_contra ha
  obtain ⟨y, hy⟩ := hX x (2 * a) (by omega)
  let b : ℤ := φ.hom y
  have hmul : (2 * a) * b = a := by
    have hmap := congrArg φ.hom hy
    rw [map_zsmul, zsmul_eq_mul] at hmap
    exact hmap
  have h1 : a * (2 * b) = a * 1 := by
    rw [mul_one, ← mul_assoc, mul_comm a 2]
    exact hmul
  have h2 : 2 * b = 1 := mul_left_cancel₀ ha h1
  omega

/-- `ℚ` does not belong to `intReducedClass` in `ModuleCat.{0} ℤ`. -/
theorem not_intReducedClass_rat : ¬ intReducedClass (ModuleCat.of ℤ ℚ) := fun h ↦
  not_subsingleton ℚ <| ModuleCat.isZero_iff_subsingleton.mp <|
    (IsZero.iff_id_eq_zero _).mpr ((mem_intReducedClass_iff _).mp h (𝟙 _) intDivisibleClass_rat)

/-- `intDivisibleClass` is not closed under subobjects in `ModuleCat.{0} ℤ`: `ℤ ↪ ℚ`. -/
theorem not_isClosedUnderSubobjects_intDivisibleClass :
    ¬ intDivisibleClass.{0}.IsClosedUnderSubobjects := fun h ↦ by
  let f : ℤ →ₗ[ℤ] ℚ :=
    { toFun := Int.cast
      map_add' := Int.cast_add
      map_smul' := fun r x ↦ by simp [zsmul_eq_mul] }
  let i : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ := ModuleCat.ofHom f
  have hi : Mono i := (ModuleCat.mono_iff_injective i).mpr Int.cast_injective
  exact not_intDivisibleClass_int (h.prop_of_mono i intDivisibleClass_rat)

/-- `intDivisibleClass` is a torsion class that is not a hereditary torsion class on
`ModuleCat.{0} ℤ`. -/
theorem not_isHereditaryTorsionClass_intDivisibleClass :
    ¬ IsHereditaryTorsionClass intDivisibleClass.{0} :=
  fun h ↦ not_isClosedUnderSubobjects_intDivisibleClass h.toIsClosedUnderSubobjects

/-- `(intDivisibleClass, intReducedClass)` is a Dickson torsion pair that is not hereditary on
`ModuleCat.{0} ℤ`. -/
theorem not_isHereditaryTorsionPair_intDivisible :
    ¬ IsHereditaryTorsionPair intDivisibleClass.{0} intReducedClass.{0} :=
  fun h ↦ not_isClosedUnderSubobjects_intDivisibleClass h.2

end DivisibleAbTorsion
end ModuleCat
