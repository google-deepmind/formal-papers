module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Dagger Categories

This module develops foundational infrastructure for dagger categories
(`CategoryTheory.DaggerCategory`), defined as categories equipped with an identity-on-objects
contravariant involutive functor `dagger : (X ⟶ Y) → (Y ⟶ X)` (with scoped postfix notation `f†`).

We establish:
- Basic dagger calculus (`dagger_id`, `dagger_comp`, `dagger_dagger`, `dagger_injective`,
  `dagger_inj`, `dagger_eq_iff`, `eq_dagger_iff`, `dagger_involutive`, `daggerEquiv`), isomorphism
  and monomorphism/epimorphism duality (`daggerIso`, `isIso_dagger_iff`, `inv_dagger`,
  `epi_dagger_iff`, `mono_dagger_iff`), the involution functor and equivalence
  `daggerFunctor : C ⥤ Cᵒᵖ` and `daggerEquivalence : C ≌ Cᵒᵖ`, and `Opposite.instDaggerCategory`.
- Distinguished morphism classes: self-adjoint endomorphisms (`DaggerCategory.IsSelfAdjoint`),
  isometries (`DaggerCategory.IsIsometry`, `f ≫ f† = 𝟙 X`), and unitary morphisms
  (`DaggerCategory.IsUnitary`, `f ≫ f† = 𝟙 X ∧ f† ≫ f = 𝟙 Y`), with `_def` and `@[simp, grind =]`
  characterizations (`_iff`), closure laws, and `IsUnitary.toIso`.
- Dagger functors via `Functor.IsDagger` (preservation and faithful reflection) and bundled
  `DaggerFunctor C D`, plus `DaggerCategory.endStarMul (X : C) : StarMul (End X)` and
  `DaggerCategory.daggerEndMulEquiv : End X ≃* (End X)ᵐᵒᵖ`.
- Canonical instances on `RelCat` (`RelCat.instDaggerCategory`, relational characterizations of
  self-adjoint, isometric, and unitary morphisms, `RelCat.isUnitary_iff_isIso`,
  `RelCat.opFunctor_eq_daggerFunctor`), groupoids (`DaggerCategory.ofGroupoid`), Cartesian products
  (`Prod.instDaggerCategory`), and discrete categories (`Discrete.instDaggerCategory`).
- Concrete separating witnesses on `RelCat` over `Fin 2` and `Fin 3` (`RelCat.asymRel`,
  `RelCat.projRel`, `RelCat.embedFinTwoToFinThree`, `RelCat.cycleFinThree`).

## Main declarations

- `CategoryTheory.DaggerCategory`, `CategoryTheory.DaggerCategory.daggerEquiv`,
  `CategoryTheory.DaggerCategory.daggerIso`, `CategoryTheory.DaggerCategory.daggerFunctor`,
  `CategoryTheory.DaggerCategory.daggerOppositeFunctor`,
  `CategoryTheory.DaggerCategory.daggerEquivalence`, `CategoryTheory.Opposite.instDaggerCategory`.
- `CategoryTheory.DaggerCategory.IsSelfAdjoint`, `CategoryTheory.DaggerCategory.IsIsometry`,
  `CategoryTheory.DaggerCategory.IsUnitary`, `CategoryTheory.DaggerCategory.IsUnitary.toIso`.
- `CategoryTheory.Functor.IsDagger`, `CategoryTheory.DaggerFunctor`,
  `CategoryTheory.DaggerCategory.endStarMul`, `CategoryTheory.DaggerCategory.daggerEndMulEquiv`.
- `CategoryTheory.RelCat.instDaggerCategory`, `CategoryTheory.DaggerCategory.ofGroupoid`,
  `CategoryTheory.Prod.instDaggerCategory`, `CategoryTheory.Discrete.instDaggerCategory`.
- `CategoryTheory.RelCat.asymRel`, `CategoryTheory.RelCat.projRel`,
  `CategoryTheory.RelCat.embedFinTwoToFinThree`, `CategoryTheory.RelCat.cycleFinThree`.

## References

* Bernard Rybołowicz, Carlos Zapata-Carratalá, *Biunit pairs in semiheaps and associated
  semigroups*, arXiv:2209.07203 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-- A dagger category is a category equipped with an identity-on-objects involutive contravariant
endofunctor `dagger : (X ⟶ Y) → (Y ⟶ X)`. -/
@[univ_out_params, pp_with_univ]
class DaggerCategory (C : Type u) : Type max u (v + 1) extends Category.{v} C where
  /-- The adjoint (dagger) of a morphism `f : X ⟶ Y`, returning `Y ⟶ X`. -/
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  /-- Dagger preserves identities: `dagger (𝟙 X) = 𝟙 X`. -/
  dagger_id : ∀ (X : C), dagger (𝟙 X) = 𝟙 X := by cat_disch
  /-- Dagger reverses composition: `dagger (f ≫ g) = dagger g ≫ dagger f`. -/
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  /-- Dagger is an involution: `dagger (dagger f) = f`. -/
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f

initialize_simps_projections DaggerCategory (-Hom)

namespace DaggerCategory

/-- Scoped postfix notation `f†` for `DaggerCategory.dagger f`. -/
scoped postfix:max "†" => DaggerCategory.dagger

attribute [simp, grind =] dagger_id dagger_comp dagger_dagger
attribute [reassoc] dagger_comp

section Calculus

variable {C : Type u} [DaggerCategory.{v} C]

/-- Taking the dagger of morphisms `X ⟶ Y` is injective. -/
lemma dagger_injective {X Y : C} : Function.Injective (dagger : (X ⟶ Y) → (Y ⟶ X)) :=
  fun _ _ h ↦ by simpa using congrArg dagger h

/-- Injectivity equivalence for `dagger`: `f† = g† ↔ f = g`. -/
@[simp, grind =] lemma dagger_inj {X Y : C} {f g : X ⟶ Y} : f† = g† ↔ f = g :=
  dagger_injective.eq_iff

/-- Moving `dagger` across equality: `f† = g ↔ f = g†`. -/
lemma dagger_eq_iff {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} : f† = g ↔ f = g† :=
  ⟨fun h ↦ by rw [← h, dagger_dagger], fun h ↦ by rw [h, dagger_dagger]⟩

/-- Moving `dagger` across equality (symmetric form): `f = g† ↔ f† = g`. -/
lemma eq_dagger_iff {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} : f = g† ↔ f† = g := dagger_eq_iff.symm

/-- On endomorphisms of `X`, `dagger` is an involution (`Function.Involutive`). -/
lemma dagger_involutive (X : C) : Function.Involutive (dagger : (X ⟶ X) → (X ⟶ X)) := dagger_dagger

/-- Taking the dagger induces a canonical bijection `(X ⟶ Y) ≃ (Y ⟶ X)`. -/
@[simps] def daggerEquiv {X Y : C} : (X ⟶ Y) ≃ (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger

/-- Symmetric form of `daggerEquiv` equals `daggerEquiv` in the opposite direction. -/
lemma daggerEquiv_symm {X Y : C} : (daggerEquiv (X := X) (Y := Y)).symm = daggerEquiv := rfl

/-- Taking the dagger sends an isomorphism `e : X ≅ Y` to `e† : Y ≅ X`. -/
@[simps] def daggerIso {X Y : C} (e : X ≅ Y) : Y ≅ X where
  hom := e.hom†
  inv := e.inv†
  hom_inv_id := by rw [← dagger_comp, e.inv_hom_id, dagger_id]
  inv_hom_id := by rw [← dagger_comp, e.hom_inv_id, dagger_id]

/-- Applying `daggerIso` twice recovers the original isomorphism. -/
@[simp] lemma daggerIso_daggerIso {X Y : C} (e : X ≅ Y) : daggerIso (daggerIso e) = e :=
  Iso.ext (dagger_dagger e.hom)

/-- The dagger of the identity isomorphism is the identity isomorphism. -/
@[simp] lemma daggerIso_refl (X : C) : daggerIso (Iso.refl X) = Iso.refl X :=
  Iso.ext (dagger_id X)

/-- `daggerIso` reverses isomorphism composition. -/
@[simp] lemma daggerIso_trans {X Y Z : C} (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    daggerIso (e₁ ≪≫ e₂) = daggerIso e₂ ≪≫ daggerIso e₁ := Iso.ext (dagger_comp e₁.hom e₂.hom)

/-- If `f` is an isomorphism, then `f†` is an isomorphism. -/
instance isIso_dagger {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso f† :=
  ⟨⟨(inv f)†, by rw [← dagger_comp, IsIso.inv_hom_id, dagger_id],
    by rw [← dagger_comp, IsIso.hom_inv_id, dagger_id]⟩⟩

/-- If `f†` is an isomorphism, then `f` is an isomorphism. -/
lemma isIso_of_isIso_dagger {X Y : C} (f : X ⟶ Y) [IsIso f†] : IsIso f :=
  dagger_dagger f ▸ (inferInstance : IsIso f††)

/-- A morphism is an isomorphism if and only if its dagger is an isomorphism. -/
@[simp] lemma isIso_dagger_iff {X Y : C} (f : X ⟶ Y) : IsIso f† ↔ IsIso f :=
  ⟨fun _ ↦ isIso_of_isIso_dagger f, fun _ ↦ inferInstance⟩

/-- The inverse of `f†` is `(inv f)†`. -/
@[simp] lemma inv_dagger {X Y : C} (f : X ⟶ Y) [IsIso f] : inv f† = (inv f)† :=
  (IsIso.eq_inv_of_hom_inv_id (f := f†) (by rw [← dagger_comp, IsIso.inv_hom_id, dagger_id])).symm

/-- The dagger of a monomorphism is an epimorphism. -/
instance epi_dagger_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : Epi f† where
  left_cancellation g h hgh := dagger_injective <| (cancel_mono f).mp <| by
    simpa only [dagger_comp, dagger_dagger] using congrArg dagger hgh

/-- The dagger of an epimorphism is a monomorphism. -/
instance mono_dagger_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Mono f† where
  right_cancellation g h hgh := dagger_injective <| (cancel_epi f).mp <| by
    simpa only [dagger_comp, dagger_dagger] using congrArg dagger hgh

/-- `f†` is an epimorphism if and only if `f` is a monomorphism. -/
@[simp] lemma epi_dagger_iff {X Y : C} (f : X ⟶ Y) : Epi f† ↔ Mono f where
  mp _ := dagger_dagger f ▸ (inferInstance : Mono f††)
  mpr _ := inferInstance

/-- `f†` is a monomorphism if and only if `f` is an epimorphism. -/
@[simp] lemma mono_dagger_iff {X Y : C} (f : X ⟶ Y) : Mono f† ↔ Epi f where
  mp _ := dagger_dagger f ▸ (inferInstance : Epi f††)
  mpr _ := inferInstance

end Calculus

section Opposite

open Opposite

/-- The opposite category `Cᵒᵖ` of a dagger category inherits a canonical dagger structure given
by `(f : X ⟶ Y)† := (f.unop†).op`. -/
instance _root_.CategoryTheory.Opposite.instDaggerCategory {C : Type u} [DaggerCategory.{v} C] :
    DaggerCategory.{v} Cᵒᵖ where
  dagger f := (f.unop†).op
  dagger_id X := by simp
  dagger_comp f g := by simp
  dagger_dagger f := by simp

/-- Definitional formula for `dagger` in the opposite dagger category `Cᵒᵖ`. -/
lemma _root_.CategoryTheory.Opposite.dagger_def {C : Type u} [DaggerCategory.{v} C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : f† = (f.unop†).op := rfl

/-- Applying `dagger` in `Cᵒᵖ` to `f.op` yields `(f†).op`. -/
@[simp, grind =]
lemma _root_.CategoryTheory.Opposite.dagger_op {C : Type u} [DaggerCategory.{v} C]
    {X Y : C} (f : X ⟶ Y) : (f.op)† = (f†).op := rfl

/-- Unwrapping `dagger` in `Cᵒᵖ` moves `unop` inside `dagger`. -/
@[simp, grind =]
lemma _root_.CategoryTheory.Opposite.unop_dagger {C : Type u} [DaggerCategory.{v} C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : (f†).unop = f.unop† := rfl

/-- The canonical contravariant involution functor `C ⥤ Cᵒᵖ` sending `X ↦ op X` and
`f ↦ (f†).op`. -/
@[simps]
def daggerFunctor (C : Type u) [DaggerCategory.{v} C] : C ⥤ Cᵒᵖ where
  obj := op
  map f := (f†).op
  map_id X := by simp
  map_comp f g := by simp

/-- The inverse involution functor `Cᵒᵖ ⥤ C` sending `X ↦ unop X` and `f ↦ f.unop†`. -/
@[simps]
def daggerOppositeFunctor (C : Type u) [DaggerCategory.{v} C] : Cᵒᵖ ⥤ C where
  obj := unop
  map f := f.unop†
  map_id X := by simp
  map_comp f g := by simp

/-- The canonical equivalence `C ≌ Cᵒᵖ` witnessing self-duality of a dagger category `C`. -/
@[simps functor inverse]
def daggerEquivalence (C : Type u) [DaggerCategory.{v} C] : C ≌ Cᵒᵖ where
  functor := daggerFunctor C
  inverse := daggerOppositeFunctor C
  unitIso :=
    { hom := { app := fun _ ↦ 𝟙 _, naturality := fun {_ _} f ↦ by change f ≫ 𝟙 _ = 𝟙 _ ≫ f††; simp }
      inv := { app := fun _ ↦ 𝟙 _, naturality := fun {_ _} f ↦ by change f†† ≫ 𝟙 _ = 𝟙 _ ≫ f; simp }
      hom_inv_id := by ext; dsimp [daggerFunctor, daggerOppositeFunctor]; simp
      inv_hom_id := by ext; dsimp [daggerFunctor, daggerOppositeFunctor]; simp }
  counitIso :=
    { hom :=
        { app := fun _ ↦ 𝟙 _
          naturality := fun {_ _} f ↦ by change ((f.unop†)†).op ≫ 𝟙 _ = 𝟙 _ ≫ f; simp }
      inv :=
        { app := fun _ ↦ 𝟙 _
          naturality := fun {_ _} f ↦ by change f ≫ 𝟙 _ = 𝟙 _ ≫ ((f.unop†)†).op; simp }
      hom_inv_id := by ext; dsimp [daggerFunctor, daggerOppositeFunctor]; simp
      inv_hom_id := by ext; dsimp [daggerFunctor, daggerOppositeFunctor]; simp }
  functor_unitIso_comp X := by
    change (𝟙 X)†.op ≫ 𝟙 (op X) = 𝟙 (op X)
    simp

instance instIsEquivalenceDaggerFunctor (C : Type u) [DaggerCategory.{v} C] :
    (daggerFunctor C).IsEquivalence := (daggerEquivalence C).isEquivalence_functor

instance instIsEquivalenceDaggerOppositeFunctor (C : Type u) [DaggerCategory.{v} C] :
    (daggerOppositeFunctor C).IsEquivalence := (daggerEquivalence C).isEquivalence_inverse

end Opposite

section MorphismClasses

variable {C : Type u} [DaggerCategory.{v} C]

/-- An endomorphism `f : X ⟶ X` in a dagger category is *self-adjoint* if `f† = f`. -/
def IsSelfAdjoint {X : C} (f : X ⟶ X) : Prop := f† = f

/-- Definitional characterization of `DaggerCategory.IsSelfAdjoint`. -/
lemma isSelfAdjoint_def {X : C} (f : X ⟶ X) : IsSelfAdjoint f ↔ f† = f := Iff.rfl

/-- Characterization of `DaggerCategory.IsSelfAdjoint`. -/
@[simp, grind =] lemma isSelfAdjoint_iff {X : C} (f : X ⟶ X) : IsSelfAdjoint f ↔ f† = f := Iff.rfl

namespace IsSelfAdjoint

/-- Every identity morphism `𝟙 X` is self-adjoint. -/
lemma id (X : C) : IsSelfAdjoint (𝟙 X) := dagger_id X

/-- If `f` is self-adjoint, then `f†` is self-adjoint. -/
lemma dagger {X : C} {f : X ⟶ X} (hf : IsSelfAdjoint f) : IsSelfAdjoint f† := by
  rwa [isSelfAdjoint_iff, dagger_dagger, eq_comm]

/-- `f†` is self-adjoint if and only if `f` is self-adjoint. -/
lemma dagger_iff {X : C} (f : X ⟶ X) : IsSelfAdjoint f† ↔ IsSelfAdjoint f :=
  ⟨fun h ↦ dagger_dagger f ▸ h.dagger, IsSelfAdjoint.dagger⟩

/-- For any morphism `f : X ⟶ Y`, `f ≫ f† : X ⟶ X` is self-adjoint. -/
lemma comp_dagger_self {X Y : C} (f : X ⟶ Y) : IsSelfAdjoint (f ≫ f†) := by simp [isSelfAdjoint_iff]

/-- For any morphism `f : X ⟶ Y`, `f† ≫ f : Y ⟶ Y` is self-adjoint. -/
lemma dagger_comp_self {X Y : C} (f : X ⟶ Y) : IsSelfAdjoint (f† ≫ f) := by simp [isSelfAdjoint_iff]

/-- The composite `f ≫ g` of two self-adjoint endomorphisms is self-adjoint iff they commute. -/
lemma comp_iff_comm {X : C} {f g : X ⟶ X} (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) :
    IsSelfAdjoint (f ≫ g) ↔ f ≫ g = g ≫ f := by
  rw [isSelfAdjoint_iff, dagger_comp, hf, hg, eq_comm]

/-- Commuting self-adjoint endomorphisms compose to a self-adjoint endomorphism. -/
lemma comp_of_comm {X : C} {f g : X ⟶ X} (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g)
    (hcomm : f ≫ g = g ≫ f) : IsSelfAdjoint (f ≫ g) := (comp_iff_comm hf hg).mpr hcomm

/-- Congruence closure: if `f : X ⟶ X` is self-adjoint and `g : Y ⟶ X`, then `g ≫ f ≫ g†` is
self-adjoint. -/
lemma conj {X Y : C} {f : X ⟶ X} (hf : IsSelfAdjoint f) (g : Y ⟶ X) :
    IsSelfAdjoint (g ≫ f ≫ g†) := by rw [isSelfAdjoint_iff] at hf ⊢; simp [hf, Category.assoc]

/-- Dual congruence closure: if `f : Y ⟶ Y` is self-adjoint and `g : Y ⟶ X`, then `g† ≫ f ≫ g`
is self-adjoint. -/
lemma conjDagger {X Y : C} {f : Y ⟶ Y} (hf : IsSelfAdjoint f) (g : Y ⟶ X) :
    IsSelfAdjoint (g† ≫ f ≫ g) := by rw [isSelfAdjoint_iff] at hf ⊢; simp [hf, Category.assoc]

end IsSelfAdjoint

/-- A morphism `f : X ⟶ Y` in a dagger category is an *isometry* if `f ≫ f† = 𝟙 X` (equivalently
`f† ∘ f = id` in functional composition). -/
def IsIsometry {X Y : C} (f : X ⟶ Y) : Prop := f ≫ f† = 𝟙 X

/-- Definitional characterization of `DaggerCategory.IsIsometry`. -/
lemma isIsometry_def {X Y : C} (f : X ⟶ Y) : IsIsometry f ↔ f ≫ f† = 𝟙 X := Iff.rfl

/-- Characterization of `DaggerCategory.IsIsometry`. -/
@[simp, grind =] lemma isIsometry_iff {X Y : C} (f : X ⟶ Y) : IsIsometry f ↔ f ≫ f† = 𝟙 X := Iff.rfl

namespace IsIsometry

/-- Every identity morphism `𝟙 X` is an isometry. -/
lemma id (X : C) : IsIsometry (𝟙 X) := by simp [isIsometry_iff]

/-- Isometries are closed under composition. -/
lemma comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIsometry f) (hg : IsIsometry g) :
    IsIsometry (f ≫ g) := by
  rw [isIsometry_iff] at hf hg ⊢
  calc
    (f ≫ g) ≫ (f ≫ g)† = f ≫ (g ≫ g†) ≫ f† := by simp [Category.assoc]
    _ = f ≫ 𝟙 Y ≫ f† := by rw [hg]
    _ = 𝟙 X := by simp [hf]

/-- Every isometry is a split monomorphism (with retraction `f†`), hence a monomorphism. -/
lemma mono {X Y : C} {f : X ⟶ Y} (hf : IsIsometry f) : Mono f where
  right_cancellation g h hgh := calc
    g = g ≫ (f ≫ f†) := by rw [hf, Category.comp_id]
    _ = (g ≫ f) ≫ f† := (Category.assoc _ _ _).symm
    _ = (h ≫ f) ≫ f† := by rw [hgh]
    _ = h := by rw [Category.assoc, hf, Category.comp_id]

end IsIsometry

/-- A morphism `f : X ⟶ Y` in a dagger category is *unitary* if `f ≫ f† = 𝟙 X` and
`f† ≫ f = 𝟙 Y` (so `f†` is a two-sided inverse to `f`). -/
def IsUnitary {X Y : C} (f : X ⟶ Y) : Prop := f ≫ f† = 𝟙 X ∧ f† ≫ f = 𝟙 Y

/-- Definitional characterization of `DaggerCategory.IsUnitary`. -/
lemma isUnitary_def {X Y : C} (f : X ⟶ Y) :
    IsUnitary f ↔ f ≫ f† = 𝟙 X ∧ f† ≫ f = 𝟙 Y := Iff.rfl

/-- Characterization of `DaggerCategory.IsUnitary`. -/
@[simp, grind =] lemma isUnitary_iff {X Y : C} (f : X ⟶ Y) :
    IsUnitary f ↔ f ≫ f† = 𝟙 X ∧ f† ≫ f = 𝟙 Y := Iff.rfl

/-- A morphism `f` is unitary if and only if both `f` and `f†` are isometries. -/
lemma isUnitary_iff_isIsometry_and_isIsometry_dagger {X Y : C} (f : X ⟶ Y) :
    IsUnitary f ↔ IsIsometry f ∧ IsIsometry f† := by simp [isUnitary_iff, isIsometry_iff]

namespace IsUnitary

/-- Every identity morphism `𝟙 X` is unitary. -/
lemma id (X : C) : IsUnitary (𝟙 X) := by simp [isUnitary_iff]

/-- Every unitary morphism is an isometry. -/
lemma isIsometry {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsIsometry f := hf.1

/-- The dagger of a unitary morphism is an isometry. -/
lemma isIsometry_dagger {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsIsometry f† := by
  simpa [isIsometry_iff] using hf.2

/-- The dagger of a unitary morphism is unitary. -/
lemma dagger {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsUnitary f† := by
  simpa [isUnitary_iff] using ⟨hf.2, hf.1⟩

/-- `f†` is unitary if and only if `f` is unitary. -/
lemma dagger_iff {X Y : C} (f : X ⟶ Y) : IsUnitary f† ↔ IsUnitary f :=
  ⟨fun h ↦ dagger_dagger f ▸ h.dagger, IsUnitary.dagger⟩

/-- Unitary morphisms are closed under composition. -/
lemma comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ≫ g) :=
  (isUnitary_iff_isIsometry_and_isIsometry_dagger _).mpr
    ⟨hf.isIsometry.comp hg.isIsometry, by
      simpa only [dagger_comp] using hg.isIsometry_dagger.comp hf.isIsometry_dagger⟩

/-- A unitary morphism `f : X ⟶ Y` promotes to an isomorphism `X ≅ Y` with `(toIso hf).hom = f`
and `(toIso hf).inv = f†`. -/
@[simps] def toIso {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : X ≅ Y where
  hom := f
  inv := f†
  hom_inv_id := hf.1
  inv_hom_id := hf.2

/-- Every unitary morphism is an isomorphism. -/
lemma isIso {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsIso f := ⟨⟨f†, hf.1, hf.2⟩⟩

/-- For a unitary isomorphism `f`, `inv f = f†`. -/
lemma inv_eq_dagger {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) [IsIso f] : inv f = f† :=
  (IsIso.eq_inv_of_hom_inv_id hf.1).symm

/-- A unitary self-adjoint endomorphism is an involution (`f ≫ f = 𝟙 X`). -/
lemma comp_self_of_isSelfAdjoint {X : C} {f : X ⟶ X} (hf : IsUnitary f)
    (hsa : IsSelfAdjoint f) : f ≫ f = 𝟙 X := by
  have h : f† = f := hsa
  calc
    f ≫ f = f ≫ f† := by rw [h]
    _ = 𝟙 X := hf.1

end IsUnitary

/-- An isomorphism `f` is unitary if and only if its inverse equals `f†`. -/
lemma isUnitary_iff_inv_eq_dagger {X Y : C} (f : X ⟶ Y) [IsIso f] : IsUnitary f ↔ inv f = f† where
  mp hf := hf.inv_eq_dagger
  mpr h := ⟨by rw [← h, IsIso.hom_inv_id], by rw [← h, IsIso.inv_hom_id]⟩

end MorphismClasses

section EndStarMul

variable {C : Type u} [DaggerCategory.{v} C]

/-- Equip the endomorphism monoid `CategoryTheory.End X` of an object `X` in a dagger category with
the `StarMul` structure given by `star f := End.of f.asHom†`. -/
@[instance_reducible]
def endStarMul (X : C) : StarMul (End X) where
  star f := .of f.asHom†
  star_involutive f := End.ext (dagger_dagger f.asHom)
  star_mul f g := End.ext (dagger_comp g.asHom f.asHom)

section

attribute [local instance] endStarMul

/-- The underlying morphism of `star f` under `endStarMul X` is `f.asHom†`. -/
@[simp, grind =]
lemma endStarMul_star_asHom {X : C} (f : End X) : (star f).asHom = f.asHom† := rfl

/-- Applying `star` under `endStarMul X` to `End.of f` yields `End.of f†`. -/
@[simp, grind =]
lemma endStarMul_star_of {X : C} (f : X ⟶ X) : star (End.of f) = End.of f† := rfl

end

/-- Taking the dagger on `End X` induces a multiplicative equivalence `End X ≃* (End X)ᵐᵒᵖ`
sending `f` to `MulOpposite.op (End.of f.asHom†)`. -/
@[simps]
def daggerEndMulEquiv (X : C) : End X ≃* (End X)ᵐᵒᵖ where
  toFun f := MulOpposite.op (.of f.asHom†)
  invFun g := .of g.unop.asHom†
  left_inv f := End.ext (dagger_dagger f.asHom)
  right_inv g := MulOpposite.unop_injective (End.ext (dagger_dagger g.unop.asHom))
  map_mul' f g := MulOpposite.unop_injective (End.ext (dagger_comp g.asHom f.asHom))

end EndStarMul

end DaggerCategory

section DaggerFunctors

open DaggerCategory

/-- A functor `F : C ⥤ D` between dagger categories is a *dagger functor* if it commutes with
`dagger`: `F.map (f†) = (F.map f)†`. -/
class Functor.IsDagger {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) : Prop where
  /-- A dagger functor preserves daggers of all morphisms. -/
  map_dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map f† = (F.map f)†

attribute [simp, grind =] Functor.IsDagger.map_dagger

namespace Functor.IsDagger

/-- The identity functor on a dagger category is a dagger functor. -/
instance id (C : Type u₁) [DaggerCategory.{v₁} C] : (𝟭 C).IsDagger where
  map_dagger _ := rfl

/-- Composition of dagger functors is a dagger functor. -/
instance comp {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {E : Type u₃} [DaggerCategory.{v₃} E]
    (F : C ⥤ D) [F.IsDagger] (G : D ⥤ E) [G.IsDagger] : (F ⋙ G).IsDagger where
  map_dagger f := by rw [Functor.comp_map, map_dagger, map_dagger, ← Functor.comp_map]

/-- The opposite functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ` of a dagger functor is a dagger functor. -/
instance op {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] : F.op.IsDagger where
  map_dagger f := by simp

section Preservation

variable {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
  (F : C ⥤ D) [F.IsDagger]

/-- Every dagger functor preserves self-adjoint endomorphisms. -/
lemma map_isSelfAdjoint {X : C} {f : X ⟶ X} (hf : IsSelfAdjoint f) :
    IsSelfAdjoint (F.map f) := by rw [isSelfAdjoint_iff, ← map_dagger, hf]

/-- A faithful dagger functor reflects self-adjoint endomorphisms. -/
lemma map_isSelfAdjoint_iff [F.Faithful] {X : C} (f : X ⟶ X) :
    IsSelfAdjoint (F.map f) ↔ IsSelfAdjoint f :=
  ⟨fun h ↦ F.map_injective (by simpa [isSelfAdjoint_iff] using h), map_isSelfAdjoint F⟩

/-- Every dagger functor preserves isometries. -/
lemma map_isIsometry {X Y : C} {f : X ⟶ Y} (hf : IsIsometry f) :
    IsIsometry (F.map f) := by rw [isIsometry_iff, ← map_dagger, ← F.map_comp, hf, F.map_id]

/-- A faithful dagger functor reflects isometries. -/
lemma map_isIsometry_iff [F.Faithful] {X Y : C} (f : X ⟶ Y) :
    IsIsometry (F.map f) ↔ IsIsometry f :=
  ⟨fun h ↦ F.map_injective (by simpa [isIsometry_iff, ← F.map_comp] using h), map_isIsometry F⟩

/-- Every dagger functor preserves unitary morphisms. -/
lemma map_isUnitary {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsUnitary (F.map f) :=
  ⟨by rw [← map_dagger, ← F.map_comp, hf.1, F.map_id],
    by rw [← map_dagger, ← F.map_comp, hf.2, F.map_id]⟩

/-- A faithful dagger functor reflects unitary morphisms. -/
lemma map_isUnitary_iff [F.Faithful] {X Y : C} (f : X ⟶ Y) :
    IsUnitary (F.map f) ↔ IsUnitary f :=
  ⟨fun h ↦ ⟨F.map_injective (by simpa [← F.map_comp] using h.1),
      F.map_injective (by simpa [← F.map_comp] using h.2)⟩, map_isUnitary F⟩

/-- `F.mapEnd X` intertwines the `dagger` operation on endomorphisms. -/
lemma mapEnd_dagger {X : C} (f : End X) : F.mapEnd X (.of f.asHom†) = .of (F.map f.asHom)† :=
  End.ext (map_dagger f.asHom)

end Preservation

end Functor.IsDagger

/-- The involution functor `daggerFunctor C : C ⥤ Cᵒᵖ` is a dagger functor. -/
instance DaggerCategory.instIsDaggerDaggerFunctor (C : Type u) [DaggerCategory.{v} C] :
    (daggerFunctor C).IsDagger where
  map_dagger _ := rfl

/-- The inverse involution functor `daggerOppositeFunctor C : Cᵒᵖ ⥤ C` is a dagger functor. -/
instance DaggerCategory.instIsDaggerDaggerOppositeFunctor (C : Type u) [DaggerCategory.{v} C] :
    (daggerOppositeFunctor C).IsDagger where
  map_dagger _ := rfl

/-- A bundled dagger functor between dagger categories `C` and `D`. -/
@[ext]
structure DaggerFunctor (C : Type u₁) [DaggerCategory.{v₁} C]
    (D : Type u₂) [DaggerCategory.{v₂} D] extends C ⥤ D where
  /-- A dagger functor commutes with `dagger`. -/
  map_dagger' : ∀ {X Y : C} (f : X ⟶ Y), map f† = (map f)† := by cat_disch

namespace DaggerFunctor

section

variable {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
  {E : Type u₃} [DaggerCategory.{v₃} E]

/-- Every bundled `DaggerFunctor` carries `Functor.IsDagger` on its underlying functor. -/
instance instIsDaggerToFunctor (F : DaggerFunctor C D) : F.toFunctor.IsDagger where
  map_dagger := F.map_dagger'

/-- Preservation of `dagger` by a bundled `DaggerFunctor`. -/
@[grind =]
lemma map_dagger (F : DaggerFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.map f† = (F.map f)† := F.map_dagger' f

/-- Bundle any functor `F : C ⥤ D` carrying `[F.IsDagger]` as a `DaggerFunctor`. -/
@[simps toFunctor]
def of (F : C ⥤ D) [F.IsDagger] : DaggerFunctor C D where
  toFunctor := F
  map_dagger' := Functor.IsDagger.map_dagger

/-- The identity `DaggerFunctor` on a dagger category `C`. -/
@[simps toFunctor]
def id (C : Type u₁) [DaggerCategory.{v₁} C] : DaggerFunctor C C where
  toFunctor := 𝟭 C
  map_dagger' _ := rfl

/-- Composition of bundled `DaggerFunctor`s. -/
@[simps toFunctor]
def comp (F : DaggerFunctor C D) (G : DaggerFunctor D E) : DaggerFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_dagger' f := by simp

end

end DaggerFunctor

end DaggerFunctors

section Instances

open DaggerCategory

section Groupoid

/-- Any groupoid carries a canonical dagger category structure given by taking inverses:
`f† := Groupoid.inv f`. -/
@[instance_reducible]
def DaggerCategory.ofGroupoid (C : Type u) [Groupoid.{v} C] : DaggerCategory.{v} C where
  dagger f := Groupoid.inv f
  dagger_id X := by simp
  dagger_comp f g := by simp
  dagger_dagger f := by simp

section

attribute [local instance] DaggerCategory.ofGroupoid

/-- Definitional formula for `dagger` in `DaggerCategory.ofGroupoid`. -/
lemma DaggerCategory.ofGroupoid_dagger {C : Type u} [Groupoid.{v} C] {X Y : C} (f : X ⟶ Y) :
    f† = Groupoid.inv f := rfl

/-- Every morphism in a groupoid (equipped with `DaggerCategory.ofGroupoid`) is unitary. -/
lemma DaggerCategory.isUnitary_ofGroupoid {C : Type u} [Groupoid.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsUnitary f := ⟨Groupoid.comp_inv f, Groupoid.inv_comp f⟩

/-- Every morphism in a groupoid (equipped with `DaggerCategory.ofGroupoid`) is an isometry. -/
lemma DaggerCategory.isIsometry_ofGroupoid {C : Type u} [Groupoid.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsIsometry f := (isUnitary_ofGroupoid f).isIsometry

/-- In a groupoid (equipped with `DaggerCategory.ofGroupoid`), an endomorphism is self-adjoint
if and only if it is an involution (`f ≫ f = 𝟙 X`). -/
lemma DaggerCategory.isSelfAdjoint_ofGroupoid_iff {C : Type u} [Groupoid.{v} C] {X : C}
    (f : X ⟶ X) : IsSelfAdjoint f ↔ f ≫ f = 𝟙 X := by
  rw [isSelfAdjoint_iff, ofGroupoid_dagger, Groupoid.inv_eq_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ (IsIso.eq_inv_of_hom_inv_id h).symm⟩
  calc
    f ≫ f = f ≫ inv f := by rw [h]
    _ = 𝟙 X := IsIso.hom_inv_id f

end

end Groupoid

section Prod

/-- The Cartesian product `C × D` of two dagger categories carries the componentwise dagger
structure `(f, g)† := (f†, g†)`. -/
instance Prod.instDaggerCategory {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] : DaggerCategory.{max v₁ v₂} (C × D) where
  dagger f := (f.1†, f.2†)
  dagger_id _ := Prod.ext (dagger_id _) (dagger_id _)
  dagger_comp _ _ := Prod.ext (dagger_comp _ _) (dagger_comp _ _)
  dagger_dagger _ := Prod.ext (dagger_dagger _) (dagger_dagger _)

variable {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]

/-- First coordinate of `f†` in `C × D`. -/
@[simp, grind =] lemma Prod.dagger_fst {X Y : C × D} (f : X ⟶ Y) : (f†).1 = f.1† := rfl

/-- Second coordinate of `f†` in `C × D`. -/
@[simp, grind =] lemma Prod.dagger_snd {X Y : C × D} (f : X ⟶ Y) : (f†).2 = f.2† := rfl

/-- Self-adjointness in `C × D` holds componentwise. -/
lemma Prod.isSelfAdjoint_iff {X : C × D} (f : X ⟶ X) :
    IsSelfAdjoint f ↔ IsSelfAdjoint f.1 ∧ IsSelfAdjoint f.2 := by
  simp [DaggerCategory.isSelfAdjoint_iff, Prod.ext_iff]

/-- Isometry in `C × D` holds componentwise. -/
lemma Prod.isIsometry_iff {X Y : C × D} (f : X ⟶ Y) :
    IsIsometry f ↔ IsIsometry f.1 ∧ IsIsometry f.2 := by
  simp [DaggerCategory.isIsometry_iff, Prod.ext_iff]

/-- Unitarity in `C × D` holds componentwise. -/
lemma Prod.isUnitary_iff {X Y : C × D} (f : X ⟶ Y) :
    IsUnitary f ↔ IsUnitary f.1 ∧ IsUnitary f.2 := by
  simp [DaggerCategory.isUnitary_iff, Prod.ext_iff, and_and_and_comm]

/-- The first projection `Prod.fst C D` is a dagger functor. -/
instance Prod.instIsDaggerFst : (Prod.fst C D).IsDagger where map_dagger _ := rfl

/-- The second projection `Prod.snd C D` is a dagger functor. -/
instance Prod.instIsDaggerSnd : (Prod.snd C D).IsDagger where map_dagger _ := rfl

/-- The factor-swap functor `Prod.swap C D` is a dagger functor. -/
instance Prod.instIsDaggerSwap : (Prod.swap C D).IsDagger where map_dagger _ := rfl

/-- The product of two dagger functors is a dagger functor. -/
instance Functor.instIsDaggerProd {A : Type u₁} [DaggerCategory.{v₁} A]
    {B : Type u₂} [DaggerCategory.{v₂} B] {C' : Type u₃} [DaggerCategory.{v₃} C']
    (F : A ⥤ B) (G : C' ⥤ D) [F.IsDagger] [G.IsDagger] : (F.prod G).IsDagger where
  map_dagger f := Prod.ext (Functor.IsDagger.map_dagger f.1) (Functor.IsDagger.map_dagger f.2)

/-- Pairing two dagger functors `F : A ⥤ C` and `G : A ⥤ D` yields a dagger functor. -/
instance Functor.instIsDaggerProd' {A : Type u₃} [DaggerCategory.{v₃} A]
    (F : A ⥤ C) (G : A ⥤ D) [F.IsDagger] [G.IsDagger] : (F.prod' G).IsDagger where
  map_dagger f := Prod.ext (Functor.IsDagger.map_dagger f) (Functor.IsDagger.map_dagger f)

/-- The diagonal functor `Functor.diag C : C ⥤ C × C` is a dagger functor. -/
instance Functor.instIsDaggerDiag (C : Type u) [DaggerCategory.{v} C] :
    (Functor.diag C).IsDagger where map_dagger _ := rfl

end Prod

section Discrete

/-- Every discrete category `Discrete α` carries a canonical dagger structure sending each
equality morphism `X ⟶ Y` to its symmetry `Y ⟶ X`. -/
instance Discrete.instDaggerCategory (α : Type u) : DaggerCategory.{u} (Discrete α) where
  dagger f := Discrete.eqToHom (Discrete.eq_of_hom f).symm
  dagger_id _ := Discrete.hom_eq
  dagger_comp _ _ := Discrete.hom_eq
  dagger_dagger _ := Discrete.hom_eq

/-- Every morphism in `Discrete α` is unitary. -/
lemma Discrete.isUnitary {α : Type u} {X Y : Discrete α} (f : X ⟶ Y) : IsUnitary f :=
  ⟨Discrete.hom_eq, Discrete.hom_eq⟩

/-- Every morphism in `Discrete α` is an isometry. -/
lemma Discrete.isIsometry {α : Type u} {X Y : Discrete α} (f : X ⟶ Y) : IsIsometry f :=
  (Discrete.isUnitary f).isIsometry

/-- Every endomorphism in `Discrete α` is self-adjoint. -/
lemma Discrete.isSelfAdjoint {α : Type u} {X : Discrete α} (f : X ⟶ X) : IsSelfAdjoint f :=
  Discrete.hom_eq

end Discrete

section RelCat

open SetRel

/-- Mathlib's category `RelCat` of types and binary relations is a dagger category under relational
converse `f† := .ofRel f.rel.inv`. -/
instance RelCat.instDaggerCategory : DaggerCategory.{u, u + 1} RelCat.{u} where
  dagger f := .ofRel f.rel.inv
  dagger_id _ := RelCat.Hom.ext _ _ SetRel.inv_id
  dagger_comp f g := RelCat.Hom.ext _ _ (SetRel.inv_comp f.rel g.rel)
  dagger_dagger _ := RelCat.Hom.ext _ _ SetRel.inv_inv

/-- The underlying relation of `f†` in `RelCat` is `f.rel.inv`. -/
@[simp, grind =]
lemma RelCat.dagger_rel {X Y : RelCat.{u}} (f : X ⟶ Y) : (f†).rel = f.rel.inv := rfl

/-- Elementwise characterization of `f†` in `RelCat`: `y ~[(f†).rel] x ↔ x ~[f.rel] y`. -/
lemma RelCat.dagger_apply₂ {X Y : RelCat.{u}} (f : X ⟶ Y) (x : X) (y : Y) :
    y ~[(f†).rel] x ↔ x ~[f.rel] y := Iff.rfl

/-- An endomorphism in `RelCat` is self-adjoint if and only if its underlying relation is
symmetric. -/
lemma RelCat.isSelfAdjoint_iff {X : RelCat.{u}} (f : X ⟶ X) :
    IsSelfAdjoint f ↔ ∀ x y : X, y ~[f.rel] x ↔ x ~[f.rel] y := by
  rw [DaggerCategory.isSelfAdjoint_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ RelCat.Hom.ext _ _ (Set.ext fun ⟨x, y⟩ ↦ h x y)⟩
  calc
    y ~[f.rel] x ↔ y ~[(f†).rel] x := by rw [h]
    _ ↔ x ~[f.rel] y := RelCat.dagger_apply₂ f x y

/-- A morphism `f : X ⟶ Y` in `RelCat` is an isometry if and only if `f.rel` is total (entire)
and injective (left-unique). -/
lemma RelCat.isIsometry_iff {X Y : RelCat.{u}} (f : X ⟶ Y) :
    IsIsometry f ↔ (∀ x : X, ∃ y : Y, x ~[f.rel] y) ∧
      (∀ x₁ x₂ : X, ∀ y : Y, x₁ ~[f.rel] y → x₂ ~[f.rel] y → x₁ = x₂) := by
  rw [DaggerCategory.isIsometry_iff]
  constructor
  · intro h
    have hmem : ∀ x₁ x₂ : X, (∃ y : Y, x₁ ~[f.rel] y ∧ x₂ ~[f.rel] y) ↔ x₁ = x₂ := by
      intro x₁ x₂
      have heq := congrArg (fun r : X ⟶ X ↦ x₁ ~[r.rel] x₂) h
      simp only [RelCat.Hom.rel_comp_apply₂, RelCat.dagger_rel, RelCat.Hom.rel_id_apply₂,
        eq_iff_iff] at heq
      exact heq
    refine ⟨fun x ↦ ?_, fun x₁ x₂ y h₁ h₂ ↦ (hmem x₁ x₂).mp ⟨y, h₁, h₂⟩⟩
    obtain ⟨y, hy, _⟩ := (hmem x x).mpr rfl
    exact ⟨y, hy⟩
  · rintro ⟨htot, hinj⟩
    refine RelCat.Hom.ext _ _ (Set.ext fun ⟨x₁, x₂⟩ ↦ ?_)
    change (∃ y : Y, x₁ ~[f.rel] y ∧ x₂ ~[f.rel] y) ↔ x₁ = x₂
    refine ⟨fun ⟨y, h₁, h₂⟩ ↦ hinj x₁ x₂ y h₁ h₂, fun h ↦ ?_⟩
    subst h
    obtain ⟨y, hy⟩ := htot x₁
    exact ⟨y, hy, hy⟩

/-- The graph of a type isomorphism `e : X ≅ Y` has dagger equal to the graph of `e.inv`. -/
lemma RelCat.dagger_graphFunctor_map_iso {X Y : Type u} (e : X ≅ Y) :
    (RelCat.graphFunctor.map e.hom)† = RelCat.graphFunctor.map e.inv := by
  refine RelCat.Hom.ext _ _ (Set.ext fun ⟨(y : Y), (x : X)⟩ ↦ ?_)
  change x ~[(RelCat.graphFunctor.map e.hom).rel] y ↔ y ~[(RelCat.graphFunctor.map e.inv).rel] x
  simp only [RelCat.rel_graphFunctor_map]
  constructor
  · intro h
    change e.hom x = y at h
    change e.inv y = x
    rw [← h]
    simp
  · intro h
    change e.inv y = x at h
    change e.hom x = y
    rw [← h]
    simp

private lemma RelCat.isUnitary_graphFunctor_map_iso {X Y : Type u} (e : X ≅ Y) :
    IsUnitary (RelCat.graphFunctor.map e.hom) := by
  have hdag := RelCat.dagger_graphFunctor_map_iso e
  rw [DaggerCategory.isUnitary_iff, hdag]
  exact ⟨by rw [← RelCat.graphFunctor.map_comp, e.hom_inv_id, RelCat.graphFunctor.map_id],
    by rw [← RelCat.graphFunctor.map_comp, e.inv_hom_id, RelCat.graphFunctor.map_id]⟩

/-- A morphism in `RelCat` is unitary if and only if it is an isomorphism in `RelCat` (hence the
graph of a bijection). -/
lemma RelCat.isUnitary_iff_isIso {X Y : RelCat.{u}} (f : X ⟶ Y) :
    IsUnitary f ↔ IsIso f := by
  refine ⟨fun hf ↦ hf.isIso, fun hf ↦ ?_⟩
  obtain ⟨e, he⟩ := (RelCat.rel_iso_iff f).mp hf
  rw [← he]
  exact @RelCat.isUnitary_graphFunctor_map_iso X Y e

/-- Mathlib's `RelCat.opFunctor` coincides strictly with `DaggerCategory.daggerFunctor RelCat`. -/
lemma RelCat.opFunctor_eq_daggerFunctor :
    (RelCat.opFunctor : RelCat.{u} ⥤ RelCat.{u}ᵒᵖ) = daggerFunctor RelCat.{u} := rfl

section Witnesses

/-- Asymmetric relation `{(0, 1)}` on `Fin 2` in `RelCat`. -/
def RelCat.asymRel : RelCat.graphFunctor.obj (Fin 2) ⟶ RelCat.graphFunctor.obj (Fin 2) :=
  RelCat.Hom.ofRel ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2))

/-- Definitional unfolding of `RelCat.asymRel`. -/
lemma RelCat.asymRel_def :
    RelCat.asymRel = RelCat.Hom.ofRel ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2)) :=
  rfl

/-- `RelCat.asymRel` is strictly distinct from its dagger (`{(1, 0)} ≠ {(0, 1)}`). -/
theorem RelCat.asymRel_dagger_ne : RelCat.asymRel† ≠ RelCat.asymRel := by
  intro h
  have hmem : ((1 : Fin 2), (0 : Fin 2)) ∈ (RelCat.asymRel†).rel := Set.mem_singleton _
  rw [h] at hmem
  have h1 := congrArg _root_.Prod.fst hmem
  change (1 : Fin 2) = 0 at h1
  exact absurd h1 (by decide)

/-- `RelCat.asymRel` is not self-adjoint. -/
theorem RelCat.not_isSelfAdjoint_asymRel : ¬ IsSelfAdjoint RelCat.asymRel :=
  RelCat.asymRel_dagger_ne

/-- `RelCat.asymRel ≫ RelCat.asymRel† ≠ 𝟙 (RelCat.graphFunctor.obj (Fin 2))`. -/
theorem RelCat.asymRel_comp_dagger_ne_id :
    RelCat.asymRel ≫ RelCat.asymRel† ≠ 𝟙 (RelCat.graphFunctor.obj (Fin 2)) := by
  intro h
  have hmem : ((1 : Fin 2), (1 : Fin 2)) ∈
      RelCat.Hom.rel (𝟙 (RelCat.graphFunctor.obj (Fin 2))) := rfl
  rw [← h] at hmem
  obtain ⟨_, hy, _⟩ := hmem
  have h1 := congrArg _root_.Prod.fst hy
  change (1 : Fin 2) = 0 at h1
  exact absurd h1 (by decide)

/-- `RelCat.asymRel† ≫ RelCat.asymRel ≠ 𝟙 (RelCat.graphFunctor.obj (Fin 2))`. -/
theorem RelCat.dagger_comp_asymRel_ne_id :
    RelCat.asymRel† ≫ RelCat.asymRel ≠ 𝟙 (RelCat.graphFunctor.obj (Fin 2)) := by
  intro h
  have hmem : ((0 : Fin 2), (0 : Fin 2)) ∈
      RelCat.Hom.rel (𝟙 (RelCat.graphFunctor.obj (Fin 2))) := rfl
  rw [← h] at hmem
  obtain ⟨_, hy, _⟩ := hmem
  have h1 := congrArg _root_.Prod.snd hy
  change (0 : Fin 2) = 1 at h1
  exact absurd h1 (by decide)

/-- `RelCat.asymRel` is not an isometry. -/
theorem RelCat.not_isIsometry_asymRel : ¬ IsIsometry RelCat.asymRel :=
  RelCat.asymRel_comp_dagger_ne_id

/-- `RelCat.asymRel` is not unitary. -/
theorem RelCat.not_isUnitary_asymRel : ¬ IsUnitary RelCat.asymRel :=
  fun h ↦ RelCat.asymRel_comp_dagger_ne_id h.1

/-- The rank-one projection relation `{(0, 0)}` on `Fin 2` in `RelCat`, witnessing that
self-adjointness does not imply unitarity. -/
def RelCat.projRel : RelCat.graphFunctor.obj (Fin 2) ⟶ RelCat.graphFunctor.obj (Fin 2) :=
  RelCat.Hom.ofRel ({((0 : Fin 2), (0 : Fin 2))} : SetRel (Fin 2) (Fin 2))

/-- `RelCat.projRel` is self-adjoint. -/
theorem RelCat.isSelfAdjoint_projRel : IsSelfAdjoint RelCat.projRel := by
  refine RelCat.Hom.ext _ _ (Set.ext fun ⟨(x : Fin 2), (y : Fin 2)⟩ ↦ ?_)
  change ((y : Fin 2), (x : Fin 2)) = (0, 0) ↔ ((x : Fin 2), (y : Fin 2)) = (0, 0)
  simp [Prod.ext_iff, and_comm]

/-- `RelCat.projRel` is not unitary (nor an isometry). -/
theorem RelCat.not_isUnitary_projRel : ¬ IsUnitary RelCat.projRel := by
  intro h
  have hmem : ((1 : Fin 2), (1 : Fin 2)) ∈
      RelCat.Hom.rel (𝟙 (RelCat.graphFunctor.obj (Fin 2))) := rfl
  rw [← h.1] at hmem
  obtain ⟨_, hy, _⟩ := hmem
  have h1 := congrArg _root_.Prod.fst hy
  change (1 : Fin 2) = 0 at h1
  exact absurd h1 (by decide)

/-- Graph of the standard inclusion `Fin.castSucc : Fin 2 → Fin 3` in `RelCat`, witnessing that an
isometry need not be unitary. -/
def RelCat.embedFinTwoToFinThree :
    RelCat.graphFunctor.obj (Fin 2) ⟶ RelCat.graphFunctor.obj (Fin 3) :=
  RelCat.graphFunctor.map (↾(Fin.castSucc : Fin 2 → Fin 3))

/-- `RelCat.embedFinTwoToFinThree` is an isometry in `RelCat`. -/
theorem RelCat.isIsometry_embedFinTwoToFinThree : IsIsometry RelCat.embedFinTwoToFinThree := by
  rw [RelCat.isIsometry_iff]
  refine ⟨fun x ↦ ⟨Fin.castSucc (x : Fin 2), rfl⟩, fun x₁ x₂ y h₁ h₂ ↦ Fin.ext ?_⟩
  change Fin.castSucc (x₁ : Fin 2) = (y : Fin 3) at h₁
  change Fin.castSucc (x₂ : Fin 2) = (y : Fin 3) at h₂
  have h1 : (x₁ : Fin 2).val = (y : Fin 3).val := congrArg Fin.val h₁
  have h2 : (x₂ : Fin 2).val = (y : Fin 3).val := congrArg Fin.val h₂
  exact h1.trans h2.symm

/-- `RelCat.embedFinTwoToFinThree` is not unitary. -/
theorem RelCat.not_isUnitary_embedFinTwoToFinThree :
    ¬ IsUnitary RelCat.embedFinTwoToFinThree := by
  intro h
  have hmem : ((2 : Fin 3), (2 : Fin 3)) ∈
      RelCat.Hom.rel (𝟙 (RelCat.graphFunctor.obj (Fin 3))) := rfl
  rw [← h.2] at hmem
  obtain ⟨x, hx, _⟩ := hmem
  change Fin.castSucc (x : Fin 2) = (2 : Fin 3) at hx
  have hlt : (x : Fin 2).val < 2 := (x : Fin 2).isLt
  have heq : (x : Fin 2).val = 2 := congrArg Fin.val hx
  omega

/-- Graph of the 3-cycle shift `i ↦ i + 1` on `Fin 3` in `RelCat`, witnessing a non-identity
unitary morphism that is not self-adjoint. -/
def RelCat.cycleFinThree :
    RelCat.graphFunctor.obj (Fin 3) ⟶ RelCat.graphFunctor.obj (Fin 3) :=
  RelCat.graphFunctor.map (↾fun i : Fin 3 ↦ i + 1)

private def cycleFinThreeIso : (Fin 3 : Type 0) ≅ (Fin 3 : Type 0) where
  hom := ↾fun i : Fin 3 ↦ i + 1
  inv := ↾fun i : Fin 3 ↦ i + 2
  hom_inv_id := by ext i; revert i; decide
  inv_hom_id := by ext i; revert i; decide

/-- `RelCat.cycleFinThree` is unitary in `RelCat`. -/
theorem RelCat.isUnitary_cycleFinThree : IsUnitary RelCat.cycleFinThree := by
  rw [RelCat.isUnitary_iff_isIso]
  exact (RelCat.rel_iso_iff RelCat.cycleFinThree).mpr ⟨cycleFinThreeIso, rfl⟩

/-- `RelCat.cycleFinThree` is distinct from its dagger (`cycleFinThree† ≠ cycleFinThree`). -/
theorem RelCat.cycleFinThree_dagger_ne : RelCat.cycleFinThree† ≠ RelCat.cycleFinThree := by
  intro h
  have hmem : ((1 : Fin 3), (0 : Fin 3)) ∈ RelCat.Hom.rel (RelCat.cycleFinThree†) := by
    change (0 : Fin 3) + 1 = 1
    rfl
  rw [h] at hmem
  change (1 : Fin 3) + 1 = (0 : Fin 3) at hmem
  exact absurd hmem (by decide)

/-- `RelCat.cycleFinThree` is not self-adjoint, separating unitarity from self-adjointness. -/
theorem RelCat.not_isSelfAdjoint_cycleFinThree : ¬ IsSelfAdjoint RelCat.cycleFinThree :=
  RelCat.cycleFinThree_dagger_ne

/-- `RelCat.cycleFinThree` is not the identity on `Fin 3`. -/
theorem RelCat.cycleFinThree_ne_id :
    RelCat.cycleFinThree ≠ 𝟙 (RelCat.graphFunctor.obj (Fin 3)) := by
  intro h
  have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ RelCat.Hom.rel RelCat.cycleFinThree := by
    change (0 : Fin 3) + 1 = 1
    rfl
  rw [h] at hmem
  change (0 : Fin 3) = (1 : Fin 3) at hmem
  exact absurd hmem (by decide)

end Witnesses

end RelCat

end Instances

end CategoryTheory
