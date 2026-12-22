/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.RepresentationTheory.FDRep

/-!
# Rack and Quandle Representations and Equivalence with Enveloping Group Representations

This module develops categorical and linear representations of racks and quandles in an arbitrary
category `V` (`RackAction V R`) and on finitely generated modules (`Quandle.FDRep k R`).
Using the universal property of `Rack.EnvelGroup R`, we establish a strict category isomorphism
`Cat.of (RackAction V R) ≅ Cat.of (Action V (Rack.EnvelGroup R))` and an equivalence that is
`Additive`, `k`-`Linear`, and `Monoidal` (for `[MonoidalCategory V]`). Specializing to
`V = FGModuleCat.{u} k` identifies `Quandle.FDRep k R` with `FDRep k (Rack.EnvelGroup R)` as
additive, `k`-linear, and monoidal categories, and provides the unbundled bijection between quandle
representations `R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)` and group representations
`Rack.EnvelGroup R →* LinearMap.GeneralLinearGroup k V`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `RackAction`, `RackAction.Hom`, `RackAction.instCategory`, `RackAction.mkIso`,
  `RackAction.forget`, `RackAction.trivial`, `RackAction.instPreadditive`, `RackAction.instLinear`,
  `RackAction.tensorρ`, `RackAction.instMonoidalCategory`, `RackAction.instMonoidalForget`,
  `RackAction.instMonoidalPreadditive`, `RackAction.instMonoidalLinear`: bundled rack and quandle
  actions in `V`, intertwining morphisms, and additive, linear, and diagonal-tensor monoidal
  structures.
* `RackAction.toActionEnvelGroup`, `RackAction.ofActionEnvelGroup`,
  `RackAction.equivActionEnvelGroup`, `RackAction.catIsoActionEnvelGroup`: equivalence and strict
  `Cat` isomorphism `Cat.of (RackAction V R) ≅ Cat.of (Action V (Rack.EnvelGroup R))`, together
  with `Additive`, `Linear`, and `Monoidal` functor instances and transfer of limits, colimits,
  finite biproducts, and abelian structure.
* `RackAction.res`, `RackAction.resEquiv`, `RackAction.catIsoOfShelfEquiv`,
  `CategoryTheory.Action.catIsoOfMulEquiv`: restriction along rack and shelf homomorphisms or
  isomorphisms, and strict `Cat` isomorphisms from group/monoid isomorphisms.
* `Quandle.FDRep`, `Quandle.FDRep.autEquivGeneralLinearGroup`,
  `Quandle.FDRep.generalLinearGroupEquivAut`, `Quandle.FDRep.unbundledRepEquiv`,
  `Quandle.FDRep.of`, `Quandle.FDRep.equivFDRepEnvelGroup`, `Quandle.FDRep.catIsoFDRepEnvelGroup`:
  finitely generated `k`-linear quandle representations and their correspondence with
  representations of `Rack.EnvelGroup R`.

## Main results

* `Rack.EnvelGroup.monoidHom_ext`: monoid-homomorphism extensionality on `Rack.EnvelGroup R` by
  agreement on the generators `Rack.toEnvelGroup R x`.
* `RackAction.of_to_obj`, `RackAction.to_of_obj`: strict round-trip object identities between
  `RackAction V R` and `Action V (Rack.EnvelGroup R)`.
* `RackAction.toActionEnvelGroup_ε`, `RackAction.toActionEnvelGroup_μ`,
  `RackAction.ofActionEnvelGroup_ε`, `RackAction.ofActionEnvelGroup_μ`,
  `CategoryTheory.Action.res_ε`, `CategoryTheory.Action.res_μ`: strict monoidal unit and
  tensorator identities.
* `Quandle.FDRep.unbundledRepEquiv_apply`, `Quandle.FDRep.unbundledRepEquiv_symm_apply`,
  `Quandle.FDRep.of_V`, `Quandle.FDRep.of_ρ_apply`: evaluation and underlying-module laws for
  unbundled and bundled linear quandle representations.

## References

* M. Elhamdadi and E.-M. Moutuou, *Foundations of topological racks and quandles*, Comm. Algebra
  46 (2018), no. 11, 4787--4802, doi:10.1080/00927872.2018.1455102.
* D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra 23 (1982),
  no. 1, 37--65, doi:10.1016/0022-4049(82)90077-9.
* R. Fenn and C. Rourke, *Racks and links in codimension two*, J. Knot Theory Ramifications 1
  (1992), no. 4, 343--406, doi:10.1142/s0218216592000203, MR1194995.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics 5, Springer, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* Mohamad Maassarani, *Quandles with isomorphic representation categories*, arXiv:2610.17769
  (2026) (source licensed under CC BY 4.0).

## Tags

rack, quandle, representation, enveloping group, monoidal category, abelian category
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Quandles

universe w v u u'

/-! ### Monoidal Structure on Group Action Restriction and Strict Cat Isomorphism -/

namespace CategoryTheory.Action

section MonoidalRes

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
variable {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)

/-- Restriction `Action.res V f` along a monoid homomorphism `f : G →* H` is strict monoidal. -/
scoped instance instMonoidalRes : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun g ↦ by
        change ((𝟙_ (Action V G)).ρ g).asHom ≫ 𝟙 (𝟙_ V) =
          𝟙 (𝟙_ V) ≫ (((𝟙_ (Action V H)).ρ (f g))).asHom
        rw [Action.tensorUnit_ρ, Action.tensorUnit_ρ]
        rfl
      μIso := fun X Y ↦ Action.mkIso (Iso.refl _) fun g ↦ by
        change (((X.ρ (f g)).asHom ⊗ₘ (Y.ρ (f g)).asHom) ≫ 𝟙 (X.V ⊗ Y.V)) =
          𝟙 (X.V ⊗ Y.V) ≫ (((X ⊗ Y).ρ (f g))).asHom
        rw [Action.tensor_ρ, Category.comp_id, Category.id_comp]
      μIso_hom_natural_left := fun _ _ ↦ by
        apply Action.hom_ext; dsimp [Action.res, Action.mkIso, Iso.refl]; simp
      μIso_hom_natural_right := fun _ _ ↦ by
        apply Action.hom_ext; dsimp [Action.res, Action.mkIso, Iso.refl]; simp
      associativity := fun _ _ _ ↦ by
        apply Action.hom_ext; dsimp [Action.res, Action.mkIso, Iso.refl]; simp
      left_unitality := fun _ ↦ by
        apply Action.hom_ext; dsimp [Action.res, Action.mkIso, Iso.refl]; simp
      right_unitality := fun _ ↦ by
        apply Action.hom_ext; dsimp [Action.res, Action.mkIso, Iso.refl]; simp }

/-- Unit constraint of `Action.res V f` is the identity on `𝟙_ V`. -/
@[scoped simp]
lemma res_ε (f : G →* H) :
    (Functor.LaxMonoidal.ε (Action.res V f)).hom = 𝟙 (𝟙_ V) := rfl

/-- Tensorator of `Action.res V f` is the identity on `X.V ⊗ Y.V`. -/
@[scoped simp]
lemma res_μ (f : G →* H) (X Y : Action V H) :
    (Functor.LaxMonoidal.μ (Action.res V f) X Y).hom = 𝟙 (X.V ⊗ Y.V) := rfl

end MonoidalRes

section CatIso

variable (V : Type u) [Category.{v} V]

/-- A group/monoid isomorphism `e : G ≃* H` induces a strict isomorphism in `Cat` between
`Action V H` and `Action V G`. -/
@[expose] def catIsoOfMulEquiv {G H : Type u'} [Monoid G] [Monoid H] (e : G ≃* H) :
    Cat.of (Action V H) ≅ Cat.of (Action V G) :=
  let hunit (X : Action V H) :
      (Action.resEquiv V e).inverse.obj ((Action.resEquiv V e).functor.obj X) = X := by
    cases X
    dsimp [Action.resEquiv, Action.res]
    congr 1
    ext g
    simp
  let hcounit (Y : Action V G) :
      (Action.resEquiv V e).functor.obj ((Action.resEquiv V e).inverse.obj Y) = Y := by
    cases Y
    dsimp [Action.resEquiv, Action.res]
    congr 1
    ext h
    simp
  let hom_hext {G : Type u'} [Monoid G] {X₁ X₂ Y₁ Y₂ : Action V G}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : f.hom ≍ g.hom) : f ≍ g := by
    subst hX hY
    exact heq_of_eq (Action.hom_ext _ _ (eq_of_heq hf))
  { hom := (Action.resEquiv V e).functor.toCatHom
    inv := (Action.resEquiv V e).inverse.toCatHom
    hom_inv_id := Cat.ext (C := Cat.of (Action V H)) (D := Cat.of (Action V H)) <|
      CategoryTheory.Functor.hext hunit fun X Y _ ↦
        hom_hext (hunit X) (hunit Y) HEq.rfl
    inv_hom_id := Cat.ext (C := Cat.of (Action V G)) (D := Cat.of (Action V G)) <|
      CategoryTheory.Functor.hext hcounit fun X Y _ ↦
        hom_hext (hcounit X) (hcounit Y) HEq.rfl }

end CatIso

end CategoryTheory.Action

/-! ### Bundled Rack and Quandle Representations in an Arbitrary Category -/

/-- A representation (action) of a rack `R` on an object of a category `V`, given by a
shelf/rack homomorphism `ρ : R →◃ Quandle.Conj (CategoryTheory.Aut X)`. -/
structure RackAction (V : Type u) [Category.{v} V] (R : Type w) [Rack R] where
  /-- The underlying object in `V`. -/
  V : V
  /-- The rack homomorphism into the conjugation quandle of automorphisms of `V`. -/
  ρ : R →◃ Quandle.Conj (Aut V)

namespace RackAction

section Category

variable {V : Type u} [Category.{v} V] {R : Type w} [Rack R]

/-- An intertwining morphism between two `RackAction V R` objects. -/
@[ext]
structure Hom (M N : RackAction V R) where
  /-- The underlying morphism in `V`. -/
  hom : M.V ⟶ N.V
  /-- Equivariance with respect to the rack action on all generators `x : R`. -/
  comm : ∀ x : R, (M.ρ x).asIso.hom ≫ hom = hom ≫ (N.ρ x).asIso.hom := by cat_disch

namespace Hom

attribute [reassoc (attr := simp)] comm

/-- The identity morphism on a `RackAction V R`. -/
@[expose, simps]
def id (M : RackAction V R) : Hom M M where
  hom := 𝟙 M.V

/-- Default identity morphism on a `RackAction V R`. -/
instance (M : RackAction V R) : Inhabited (Hom M M) :=
  ⟨id M⟩

/-- Composition of intertwining morphisms of `RackAction V R`. -/
@[expose, simps]
def comp {M N K : RackAction V R} (p : Hom M N) (q : Hom N K) : Hom M K where
  hom := p.hom ≫ q.hom
  comm x := by rw [← Category.assoc, p.comm x, Category.assoc, q.comm x, Category.assoc]

end Hom

/-- Category instance on `RackAction V R` with equivariant intertwining morphisms. -/
instance instCategory : Category (RackAction V R) where
  Hom M N := Hom M N
  id M := Hom.id M
  comp f g := Hom.comp f g

/-- Underlying-morphism map `Hom.hom` on `RackAction V R` is injective. -/
lemma hom_injective {M N : RackAction V R} :
    Function.Injective (Hom.hom : (M ⟶ N) → (M.V ⟶ N.V)) :=
  fun _ _ ↦ Hom.ext

/-- Two morphisms in `RackAction V R` are equal if their underlying morphisms in `V` are
equal. -/
@[ext]
lemma hom_ext {M N : RackAction V R} {φ₁ φ₂ : M ⟶ N} (h : φ₁.hom = φ₂.hom) : φ₁ = φ₂ :=
  Hom.ext h

/-- Underlying morphism of `𝟙 M` in `RackAction V R` is `𝟙 M.V`. -/
@[simp]
theorem id_hom (M : RackAction V R) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V :=
  rfl

/-- Underlying morphism of `f ≫ g` in `RackAction V R` is `f.hom ≫ g.hom`. -/
@[simp, reassoc]
theorem comp_hom {M N K : RackAction V R} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Construct an isomorphism in `RackAction V R` from an isomorphism of underlying objects that
commutes with the action of `R`. -/
@[expose, simps]
def mkIso {M N : RackAction V R} (f : M.V ≅ N.V)
    (comm : ∀ x : R, (M.ρ x).asIso.hom ≫ f.hom = f.hom ≫ (N.ρ x).asIso.hom := by cat_disch) :
    M ≅ N where
  hom := ⟨f.hom, comm⟩
  inv := ⟨f.inv, fun x ↦ by
    have w := comm x =≫ f.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at w
    simp [w]⟩

/-- A morphism `f` in `RackAction V R` is an isomorphism whenever `f.hom` is an isomorphism in
`V`. -/
instance (priority := 100) isIso_of_hom_isIso {M N : RackAction V R} (f : M ⟶ N) [IsIso f.hom] :
    IsIso f :=
  (mkIso (asIso f.hom) f.comm).isIso_hom

variable (V R) in
/-- The forgetful functor `RackAction V R ⥤ V` sending a rack action to its underlying object. -/
@[expose, implicit_reducible, simps]
def forget : RackAction V R ⥤ V where
  obj M := M.V
  map f := f.hom

/-- `RackAction.forget V R` is faithful. -/
instance : (forget V R).Faithful where
  map_injective h := Hom.ext h

/-- The trivial representation of `R` on an object `X : V`, mapping every `x : R` to `𝟙 X`. -/
@[expose, simps]
def trivial (X : V) : RackAction V R where
  V := X
  ρ := ⟨fun _ ↦ 1, by simp⟩

/-- `RackAction V R` is inhabited by `RackAction.trivial default` whenever `V` is inhabited. -/
instance [Inhabited V] : Inhabited (RackAction V R) :=
  ⟨trivial default⟩

end Category

/-! ### Additive and `k`-Linear Structures on `RackAction V R` -/

section PreadditiveAndLinear

variable {V : Type u} [Category.{v} V] {R : Type w} [Rack R]

section HasZeroMorphisms

variable [HasZeroMorphisms V]

/-- Zero intertwining morphism on `RackAction V R`. -/
instance {X Y : RackAction V R} : Zero (X ⟶ Y) :=
  ⟨⟨0, by simp⟩⟩

/-- Underlying morphism of `0 : X ⟶ Y` in `RackAction V R` is `0`. -/
@[simp]
theorem zero_hom {X Y : RackAction V R} : (0 : X ⟶ Y).hom = 0 :=
  rfl

/-- `RackAction V R` has zero morphisms whenever `V` does. -/
instance instHasZeroMorphisms : HasZeroMorphisms (RackAction V R) where

/-- `RackAction.forget V R` preserves zero morphisms. -/
instance forget_preservesZeroMorphisms : Functor.PreservesZeroMorphisms (forget V R) where

end HasZeroMorphisms

section Preadditive

variable [Preadditive V] {X Y : RackAction V R}

/-- Pointwise addition of intertwining morphisms in `RackAction V R`. -/
instance : Add (X ⟶ Y) where
  add f g := ⟨f.hom + g.hom, by simp [f.comm, g.comm]⟩

/-- Negation of an intertwining morphism in `RackAction V R`. -/
instance : Neg (X ⟶ Y) where
  neg f := ⟨-f.hom, by simp [f.comm]⟩

/-- Subtraction of intertwining morphisms in `RackAction V R`. -/
instance : Sub (X ⟶ Y) where
  sub f g := ⟨f.hom - g.hom, by simp [f.comm, g.comm]⟩

/-- Natural-number scalar multiplication on `RackAction V R` morphisms. -/
instance : SMul ℕ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, by simp [f.comm]⟩

/-- Integer scalar multiplication on `RackAction V R` morphisms. -/
instance : SMul ℤ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, by simp [f.comm]⟩

/-- Underlying morphism of `f + g` in `RackAction V R`. -/
@[simp] lemma add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- Underlying morphism of `-f` in `RackAction V R`. -/
@[simp] lemma neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl

/-- Underlying morphism of `f - g` in `RackAction V R`. -/
@[simp] lemma sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl

/-- Underlying morphism of `n • f` (`n : ℕ`) in `RackAction V R`. -/
@[simp] lemma nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

/-- Underlying morphism of `n • f` (`n : ℤ`) in `RackAction V R`. -/
@[simp] lemma zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

/-- `RackAction V R` is preadditive whenever `V` is preadditive. -/
instance instPreadditive : Preadditive (RackAction V R) where
  homGroup X Y :=
    hom_injective.addCommGroup (M₂ := X.V ⟶ Y.V) _ zero_hom add_hom neg_hom sub_hom
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext <| Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext <| Preadditive.comp_add _ _ _ _ _ _

/-- `RackAction.forget V R` is an additive functor. -/
instance forget_additive : Functor.Additive (forget V R) where

end Preadditive

section Linear

variable [Preadditive V] {k : Type*} [Semiring k] [CategoryTheory.Linear k V]

/-- `RackAction V R` is `k`-linear whenever `V` is `k`-linear. -/
instance instLinear : CategoryTheory.Linear k (RackAction V R) where
  homModule X Y :=
    { smul := fun r f ↦ ⟨r • f.hom, by simp [f.comm]⟩
      one_smul := fun _ ↦ hom_ext <| one_smul _ _
      smul_zero := fun _ ↦ hom_ext <| smul_zero _
      zero_smul := fun _ ↦ hom_ext <| zero_smul _ _
      add_smul := fun _ _ _ ↦ hom_ext <| add_smul _ _ _
      smul_add := fun _ _ _ ↦ hom_ext <| smul_add _ _ _
      mul_smul := fun _ _ _ ↦ hom_ext <| mul_smul _ _ _ }
  smul_comp _ _ _ _ _ _ := hom_ext <| Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := hom_ext <| Linear.comp_smul _ _ _ _ _ _

/-- Underlying morphism of `r • f` in `RackAction V R`. -/
@[simp]
theorem smul_hom {X Y : RackAction V R} (r : k) (f : X ⟶ Y) : (r • f).hom = r • f.hom :=
  rfl

/-- `RackAction.forget V R` is a `k`-linear functor. -/
instance forget_linear : Functor.Linear k (forget V R) where

end Linear

end PreadditiveAndLinear

/-! ### Monoidal Structure on `RackAction V R` via the Diagonal Action -/

section Monoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {R : Type w} [Rack R]

/-- Diagonal tensor product representation `(X ⊗ Y).ρ x = (X.ρ x) ⊗ᵢ (Y.ρ x)` of a rack `R`. -/
@[expose] def tensorρ (X Y : RackAction V R) : R →◃ Quandle.Conj (Aut (X.V ⊗ Y.V)) where
  toFun x := Aut.of ((X.ρ x).asIso ⊗ᵢ (Y.ρ x).asIso)
  map_act' {x y} := by
    apply Aut.ext
    apply Iso.ext
    have hx : (X.ρ (x ◃ y)).asIso.hom =
        (X.ρ x).asIso.inv ≫ (X.ρ y).asIso.hom ≫ (X.ρ x).asIso.hom := by
      simp [Quandle.Conj]
    have hy : (Y.ρ (x ◃ y)).asIso.hom =
        (Y.ρ x).asIso.inv ≫ (Y.ρ y).asIso.hom ≫ (Y.ρ x).asIso.hom := by
      simp [Quandle.Conj]
    dsimp [Quandle.Conj]
    simp only [hx, hy, tensorHom_comp_tensorHom]

/-- Underlying isomorphism of the diagonal tensor representation `tensorρ X Y x`. -/
@[simp]
lemma tensorρ_apply (X Y : RackAction V R) (x : R) :
    (tensorρ X Y x).asIso = (X.ρ x).asIso ⊗ᵢ (Y.ρ x).asIso := rfl

/-- Monoidal category structure data on `RackAction V R` with diagonal action and trivial unit. -/
@[instance_reducible]
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (RackAction V R) where
  tensorObj X Y := ⟨X.V ⊗ Y.V, tensorρ X Y⟩
  whiskerLeft X {Y₁ Y₂} f :=
    ⟨X.V ◁ f.hom, fun x ↦ by
      change ((X.ρ x).asIso.hom ⊗ₘ (Y₁.ρ x).asIso.hom) ≫ (X.V ◁ f.hom) =
        (X.V ◁ f.hom) ≫ ((X.ρ x).asIso.hom ⊗ₘ (Y₂.ρ x).asIso.hom)
      rw [tensorHom_comp_whiskerLeft, f.comm x, whiskerLeft_comp_tensorHom]⟩
  whiskerRight {X₁ X₂} f Y :=
    ⟨f.hom ▷ Y.V, fun x ↦ by
      change ((X₁.ρ x).asIso.hom ⊗ₘ (Y.ρ x).asIso.hom) ≫ (f.hom ▷ Y.V) =
        (f.hom ▷ Y.V) ≫ ((X₂.ρ x).asIso.hom ⊗ₘ (Y.ρ x).asIso.hom)
      rw [tensorHom_comp_whiskerRight, f.comm x, whiskerRight_comp_tensorHom]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    ⟨f.hom ⊗ₘ g.hom, fun x ↦ by
      change ((X₁.ρ x).asIso.hom ⊗ₘ (X₂.ρ x).asIso.hom) ≫ (f.hom ⊗ₘ g.hom) =
        (f.hom ⊗ₘ g.hom) ≫ ((Y₁.ρ x).asIso.hom ⊗ₘ (Y₂.ρ x).asIso.hom)
      simp only [tensorHom_comp_tensorHom, f.comm x, g.comm x]⟩
  tensorUnit := trivial (𝟙_ V)
  associator X Y Z :=
    mkIso (α_ X.V Y.V Z.V) fun x ↦ by
      change (((X.ρ x).asIso.hom ⊗ₘ (Y.ρ x).asIso.hom) ⊗ₘ (Z.ρ x).asIso.hom) ≫
          (α_ X.V Y.V Z.V).hom =
        (α_ X.V Y.V Z.V).hom ≫
          ((X.ρ x).asIso.hom ⊗ₘ ((Y.ρ x).asIso.hom ⊗ₘ (Z.ρ x).asIso.hom))
      simp only [associator_naturality]
  leftUnitor X :=
    mkIso (λ_ X.V) fun x ↦ by
      change (𝟙 (𝟙_ V) ⊗ₘ (X.ρ x).asIso.hom) ≫ (λ_ X.V).hom =
        (λ_ X.V).hom ≫ (X.ρ x).asIso.hom
      simp
  rightUnitor X :=
    mkIso (ρ_ X.V) fun x ↦ by
      change ((X.ρ x).asIso.hom ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ X.V).hom =
        (ρ_ X.V).hom ≫ (X.ρ x).asIso.hom
      simp

/-- Monoidal inducing functor data for `RackAction.forget V R`. -/
@[expose, implicit_reducible]
def forgetInducingFunctorData : Monoidal.InducingFunctorData (forget V R) where
  μIso := fun _ _ ↦ Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := fun X {_ _} f ↦ by
    change X.V ◁ f.hom = 𝟙 (X.V ⊗ _) ≫ X.V ◁ f.hom ≫ 𝟙 (X.V ⊗ _)
    simp
  whiskerRight_eq := fun {_ _} f Y ↦ by
    change f.hom ▷ Y.V = 𝟙 (_ ⊗ Y.V) ≫ f.hom ▷ Y.V ≫ 𝟙 (_ ⊗ Y.V)
    simp
  tensorHom_eq := fun {_ _ _ _} f g ↦ by
    change f.hom ⊗ₘ g.hom = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  associator_eq := fun X Y Z ↦ by
    change (α_ X.V Y.V Z.V).hom = (𝟙 ((X.V ⊗ Y.V) ⊗ Z.V) ≫ (𝟙 (X.V ⊗ Y.V) ⊗ₘ 𝟙 Z.V)) ≫
      (α_ X.V Y.V Z.V).hom ≫ ((𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V)) ≫ 𝟙 (X.V ⊗ (Y.V ⊗ Z.V)))
    simp
  leftUnitor_eq := fun X ↦ by
    change (λ_ X.V).hom = (𝟙 (𝟙_ V ⊗ X.V) ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 X.V)) ≫ (λ_ X.V).hom
    simp
  rightUnitor_eq := fun X ↦ by
    change (ρ_ X.V).hom = (𝟙 (X.V ⊗ 𝟙_ V) ≫ (𝟙 X.V ⊗ₘ 𝟙 (𝟙_ V))) ≫ (ρ_ X.V).hom
    simp

/-- Monoidal category structure on `RackAction V R` induced along `RackAction.forget V R`. -/
@[instance_reducible]
instance instMonoidalCategory : MonoidalCategory (RackAction V R) :=
  Monoidal.induced (forget V R) forgetInducingFunctorData

/-- Underlying object of a tensor product in `RackAction V R` is `X.V ⊗ Y.V`. -/
@[simp]
theorem tensorObj_V (X Y : RackAction V R) : (X ⊗ Y).V = X.V ⊗ Y.V := rfl

/-- Diagonal action isomorphism of `X ⊗ Y` at `x : R`. -/
theorem tensorObj_ρ_asIso (X Y : RackAction V R) (x : R) :
    ((X ⊗ Y).ρ x).asIso = (X.ρ x).asIso ⊗ᵢ (Y.ρ x).asIso := rfl

/-- Underlying object of the tensor unit `𝟙_ (RackAction V R)` is `𝟙_ V`. -/
@[simp]
theorem tensorUnit_V : (𝟙_ (RackAction V R)).V = 𝟙_ V := rfl

/-- Tensor unit `𝟙_ (RackAction V R)` acts trivially at every `x : R`. -/
theorem tensorUnit_ρ (x : R) : (𝟙_ (RackAction V R)).ρ x = 1 := rfl

/-- Underlying morphism of `X ◁ f` in `RackAction V R`. -/
@[simp]
theorem whiskerLeft_hom (X : RackAction V R) {Y₁ Y₂ : RackAction V R} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom = X.V ◁ f.hom := rfl

/-- Underlying morphism of `f ▷ Y` in `RackAction V R`. -/
@[simp]
theorem whiskerRight_hom {X₁ X₂ : RackAction V R} (f : X₁ ⟶ X₂) (Y : RackAction V R) :
    (f ▷ Y).hom = f.hom ▷ Y.V := rfl

/-- Underlying morphism of `f ⊗ₘ g` in `RackAction V R`. -/
@[simp]
theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : RackAction V R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

/-- Underlying morphism of `(α_ X Y Z).hom` in `RackAction V R`. -/
@[simp]
theorem associator_hom_hom (X Y Z : RackAction V R) :
    (α_ X Y Z).hom.hom = (α_ X.V Y.V Z.V).hom := rfl

/-- Underlying morphism of `(α_ X Y Z).inv` in `RackAction V R`. -/
@[simp]
theorem associator_inv_hom (X Y Z : RackAction V R) :
    (α_ X Y Z).inv.hom = (α_ X.V Y.V Z.V).inv := rfl

/-- Underlying morphism of `(λ_ X).hom` in `RackAction V R`. -/
@[simp]
theorem leftUnitor_hom_hom (X : RackAction V R) :
    (λ_ X).hom.hom = (λ_ X.V).hom := rfl

/-- Underlying morphism of `(λ_ X).inv` in `RackAction V R`. -/
@[simp]
theorem leftUnitor_inv_hom (X : RackAction V R) :
    (λ_ X).inv.hom = (λ_ X.V).inv := rfl

/-- Underlying morphism of `(ρ_ X).hom` in `RackAction V R`. -/
@[simp]
theorem rightUnitor_hom_hom (X : RackAction V R) :
    (ρ_ X).hom.hom = (ρ_ X.V).hom := rfl

/-- Underlying morphism of `(ρ_ X).inv` in `RackAction V R`. -/
@[simp]
theorem rightUnitor_inv_hom (X : RackAction V R) :
    (ρ_ X).inv.hom = (ρ_ X.V).inv := rfl

/-- Forgetful functor `RackAction.forget V R` is strict monoidal. -/
instance instMonoidalForget : (forget V R).Monoidal :=
  Monoidal.fromInducedMonoidal (forget V R) forgetInducingFunctorData

/-- `RackAction V R` is monoidal preadditive when `V` is. -/
instance instMonoidalPreadditive [Preadditive V] [MonoidalPreadditive V] :
    MonoidalPreadditive (RackAction V R) :=
  monoidalPreadditive_of_faithful (forget V R)

/-- `RackAction V R` is monoidal `k`-linear when `V` is. -/
instance instMonoidalLinear [Preadditive V] [MonoidalPreadditive V]
    {k : Type*} [Semiring k] [CategoryTheory.Linear k V] [MonoidalLinear k V] :
    MonoidalLinear k (RackAction V R) :=
  MonoidalLinear.ofFaithful k (forget V R)

end Monoidal

end RackAction

namespace Rack.EnvelGroup

/-- Two monoid homomorphisms from `Rack.EnvelGroup R` into an arbitrary `Monoid` coincide if they
agree on every generator `Rack.toEnvelGroup R x`. -/
theorem monoidHom_ext {R : Type*} [Rack R] {M : Type*} [Monoid M]
    {φ ψ : EnvelGroup R →* M}
    (h : ∀ x : R, φ (toEnvelGroup R x) = ψ (toEnvelGroup R x)) : φ = ψ := by
  ext w
  have hw : w ∈ Subgroup.closure (Set.range (toEnvelGroup R)) := by
    rw [closure_range_toEnvelGroup]
    trivial
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    exact h x
  | one =>
    rw [map_one, map_one]
  | mul u v _ _ ihu ihv =>
    rw [map_mul, map_mul, ihu, ihv]
  | inv u _ ih =>
    calc
      φ u⁻¹ = φ u⁻¹ * (ψ u * ψ u⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = (φ u⁻¹ * φ u) * ψ u⁻¹ := by
        rw [← ih, mul_assoc]
      _ = ψ u⁻¹ := by
        rw [← map_mul, inv_mul_cancel, map_one, one_mul]

end Rack.EnvelGroup

namespace RackAction

/-! ### Equivalence and Strict `Cat` Isomorphism with `Action V (Rack.EnvelGroup R)` -/

section EnvelGroupEquiv

variable (V : Type u) [Category.{v} V] (R : Type w) [Rack R]

/-- The functor sending a rack representation `M : RackAction V R` to the corresponding enveloping
group representation in `Action V (Rack.EnvelGroup R)`. -/
@[expose, simps]
def toActionEnvelGroup : RackAction V R ⥤ Action V (Rack.EnvelGroup R) where
  obj M :=
    { V := M.V
      ρ := Aut.toEnd.comp (Rack.toEnvelGroup.map M.ρ) }
  map {M N} f :=
    { hom := f.hom
      comm := fun w ↦ by
        have hw : w ∈ Subgroup.closure (Set.range (Rack.toEnvelGroup R)) := by
          rw [Rack.EnvelGroup.closure_range_toEnvelGroup]
          trivial
        induction hw using Subgroup.closure_induction with
        | mem u hu =>
          obtain ⟨x, rfl⟩ := hu
          simpa only [MonoidHom.comp_apply, Rack.toEnvelGroup.map_toEnvelGroup,
            Aut.toEnd_apply_asHom] using f.comm x
        | one =>
          simp
        | mul u v _ _ ihu ihv =>
          simp only [map_mul, End.mul_asHom, Category.assoc]
          rw [ihu, ← Category.assoc, ihv, Category.assoc]
        | inv u _ ih =>
          let φM := Aut.toEnd.comp (Rack.toEnvelGroup.map M.ρ)
          let φN := Aut.toEnd.comp (Rack.toEnvelGroup.map N.ρ)
          have hM_mul : (φM u⁻¹).asHom ≫ (φM u).asHom = 𝟙 M.V := by
            rw [← End.mul_asHom, ← map_mul, mul_inv_cancel, map_one, End.one_asHom]
          have hN_mul : (φN u).asHom ≫ (φN u⁻¹).asHom = 𝟙 N.V := by
            rw [← End.mul_asHom, ← map_mul, inv_mul_cancel, map_one, End.one_asHom]
          calc
            (φM u⁻¹).asHom ≫ f.hom
                = (φM u⁻¹).asHom ≫ f.hom ≫ ((φN u).asHom ≫ (φN u⁻¹).asHom) := by
                    rw [hN_mul, Category.comp_id]
            _ = (φM u⁻¹).asHom ≫ (f.hom ≫ (φN u).asHom) ≫ (φN u⁻¹).asHom := by
                  simp only [Category.assoc]
            _ = ((φM u⁻¹).asHom ≫ (φM u).asHom) ≫ f.hom ≫ (φN u⁻¹).asHom := by
                  rw [← ih, Category.assoc, Category.assoc]
            _ = f.hom ≫ (φN u⁻¹).asHom := by
                  rw [hM_mul, Category.id_comp] }

/-- The functor sending an enveloping group representation `A : Action V (Rack.EnvelGroup R)` to the
restricted rack representation in `RackAction V R`. -/
@[expose, simps]
def ofActionEnvelGroup : Action V (Rack.EnvelGroup R) ⥤ RackAction V R where
  obj A :=
    { V := A.V
      ρ := (Quandle.Conj.map A.ρAut).comp (Rack.toEnvelGroup R) }
  map f :=
    { hom := f.hom
      comm := fun x ↦ f.comm (Rack.toEnvelGroup R x) }

/-- Round-trip identity `(ofActionEnvelGroup V R).obj ((toActionEnvelGroup V R).obj M) = M`. -/
lemma of_to_obj (M : RackAction V R) :
    (ofActionEnvelGroup V R).obj ((toActionEnvelGroup V R).obj M) = M := by
  cases M with
  | mk X ρ =>
    dsimp [toActionEnvelGroup, ofActionEnvelGroup]
    congr 1

/-- Round-trip identity `(toActionEnvelGroup V R).obj ((ofActionEnvelGroup V R).obj A) = A`. -/
lemma to_of_obj (A : Action V (Rack.EnvelGroup R)) :
    (toActionEnvelGroup V R).obj ((ofActionEnvelGroup V R).obj A) = A := by
  cases A with
  | mk X ρ =>
    dsimp [ofActionEnvelGroup, toActionEnvelGroup]
    congr 1
    refine Rack.EnvelGroup.monoidHom_ext fun x ↦ ?_
    ext
    rfl

/-- Categorical equivalence between representations of a rack `R` in `V` and representations of
its enveloping group `Rack.EnvelGroup R` in `V`. -/
@[expose, simps! functor inverse]
def equivActionEnvelGroup : RackAction V R ≌ Action V (Rack.EnvelGroup R) where
  functor := toActionEnvelGroup V R
  inverse := ofActionEnvelGroup V R
  unitIso := NatIso.ofComponents
    (fun M ↦ mkIso (Iso.refl M.V) fun x ↦ by
      change (M.ρ x).asIso.hom ≫ 𝟙 M.V = 𝟙 M.V ≫ (M.ρ x).asIso.hom
      simp)
    (fun {M N} f ↦ by
      apply hom_ext
      change f.hom ≫ 𝟙 N.V = 𝟙 M.V ≫ f.hom
      simp)
  counitIso := NatIso.ofComponents
    (fun A ↦ Action.mkIso (Iso.refl A.V) fun w ↦ by
      have hρ : ((toActionEnvelGroup V R).obj ((ofActionEnvelGroup V R).obj A)).ρ = A.ρ := by
        refine Rack.EnvelGroup.monoidHom_ext fun x ↦ ?_
        ext
        rfl
      have hw : (((toActionEnvelGroup V R).obj ((ofActionEnvelGroup V R).obj A)).ρ w).asHom =
          (A.ρ w).asHom := congrArg End.asHom (DFunLike.congr_fun hρ w)
      exact (Category.comp_id _).trans (hw.trans (Category.id_comp _).symm))
    (fun {A B} f ↦ by
      apply Action.hom_ext
      change f.hom ≫ 𝟙 B.V = 𝟙 A.V ≫ f.hom
      simp)
  functor_unitIso_comp M := by
    apply Action.hom_ext
    dsimp [toActionEnvelGroup, mkIso, Action.mkIso, Iso.refl]
    exact Category.id_comp _

/-- Strict isomorphism in `Cat` between `RackAction V R` and `Action V (Rack.EnvelGroup R)`. -/
@[expose] def catIsoActionEnvelGroup :
    Cat.of (RackAction V R) ≅ Cat.of (Action V (Rack.EnvelGroup R)) :=
  let hom_hext_rack {X₁ X₂ Y₁ Y₂ : RackAction V R}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : f.hom ≍ g.hom) : f ≍ g := by
    subst hX hY
    exact heq_of_eq (hom_ext (eq_of_heq hf))
  let hom_hext_action {X₁ X₂ Y₁ Y₂ : Action V (Rack.EnvelGroup R)}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : f.hom ≍ g.hom) : f ≍ g := by
    subst hX hY
    exact heq_of_eq (Action.hom_ext _ _ (eq_of_heq hf))
  { hom := (toActionEnvelGroup V R).toCatHom
    inv := (ofActionEnvelGroup V R).toCatHom
    hom_inv_id := Cat.ext (C := Cat.of (RackAction V R)) (D := Cat.of (RackAction V R)) <|
      CategoryTheory.Functor.hext (of_to_obj V R) fun X Y _ ↦
        hom_hext_rack (of_to_obj V R X) (of_to_obj V R Y) HEq.rfl
    inv_hom_id := Cat.ext (C := Cat.of (Action V (Rack.EnvelGroup R)))
        (D := Cat.of (Action V (Rack.EnvelGroup R))) <|
      CategoryTheory.Functor.hext (to_of_obj V R) fun X Y _ ↦
        hom_hext_action (to_of_obj V R X) (to_of_obj V R Y) HEq.rfl }

/-- `RackAction.toActionEnvelGroup V R` preserves zero morphisms. -/
instance [HasZeroMorphisms V] : (toActionEnvelGroup V R).PreservesZeroMorphisms where

/-- `RackAction.ofActionEnvelGroup V R` preserves zero morphisms. -/
instance [HasZeroMorphisms V] : (ofActionEnvelGroup V R).PreservesZeroMorphisms where

/-- `RackAction.toActionEnvelGroup V R` is an additive functor. -/
instance [Preadditive V] : (toActionEnvelGroup V R).Additive where

/-- `RackAction.ofActionEnvelGroup V R` is an additive functor. -/
instance [Preadditive V] : (ofActionEnvelGroup V R).Additive where

/-- `RackAction.toActionEnvelGroup V R` is a `k`-linear functor. -/
instance [Preadditive V] {k : Type*} [Semiring k] [CategoryTheory.Linear k V] :
    (toActionEnvelGroup V R).Linear k where

/-- `RackAction.ofActionEnvelGroup V R` is a `k`-linear functor. -/
instance [Preadditive V] {k : Type*} [Semiring k] [CategoryTheory.Linear k V] :
    (ofActionEnvelGroup V R).Linear k where

section MonoidalEquiv

variable [MonoidalCategory V]

/-- `RackAction.toActionEnvelGroup V R` is a strict monoidal functor. -/
instance instMonoidalToActionEnvelGroup : (toActionEnvelGroup V R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun w ↦ by
        have hρ : (𝟙_ (Action V (Rack.EnvelGroup R))).ρ =
            ((toActionEnvelGroup V R).obj (𝟙_ (RackAction V R))).ρ := by
          refine Rack.EnvelGroup.monoidHom_ext fun x ↦ ?_
          ext
          rfl
        have hw : ((𝟙_ (Action V (Rack.EnvelGroup R))).ρ w).asHom =
            (((toActionEnvelGroup V R).obj (𝟙_ (RackAction V R))).ρ w).asHom :=
          congrArg End.asHom (DFunLike.congr_fun hρ w)
        exact (Category.comp_id _).trans (hw.trans (Category.id_comp _).symm)
      μIso := fun X Y ↦ Action.mkIso (Iso.refl _) fun w ↦ by
        have hρ : ((toActionEnvelGroup V R).obj X ⊗ (toActionEnvelGroup V R).obj Y).ρ =
            ((toActionEnvelGroup V R).obj (X ⊗ Y)).ρ := by
          refine Rack.EnvelGroup.monoidHom_ext fun x ↦ ?_
          ext
          simp [Action.tensor_ρ]
          rfl
        have hw : (((toActionEnvelGroup V R).obj X ⊗ (toActionEnvelGroup V R).obj Y).ρ w).asHom =
            (((toActionEnvelGroup V R).obj (X ⊗ Y)).ρ w).asHom :=
          congrArg End.asHom (DFunLike.congr_fun hρ w)
        exact (Category.comp_id _).trans (hw.trans (Category.id_comp _).symm)
      μIso_hom_natural_left := fun _ _ ↦ by
        apply Action.hom_ext; dsimp [toActionEnvelGroup, Action.mkIso, Iso.refl]; simp
      μIso_hom_natural_right := fun _ _ ↦ by
        apply Action.hom_ext; dsimp [toActionEnvelGroup, Action.mkIso, Iso.refl]; simp
      associativity := fun _ _ _ ↦ by
        apply Action.hom_ext; dsimp [toActionEnvelGroup, Action.mkIso, Iso.refl]; simp
      left_unitality := fun _ ↦ by
        apply Action.hom_ext; dsimp [toActionEnvelGroup, Action.mkIso, Iso.refl]; simp
      right_unitality := fun _ ↦ by
        apply Action.hom_ext
        dsimp [toActionEnvelGroup, Action.mkIso, Iso.refl, tensorUnit_V, instMonoidalCategoryStruct,
          trivial]
        simp }

/-- Unit constraint of `toActionEnvelGroup V R` is the identity on `𝟙_ V`. -/
@[simp]
lemma toActionEnvelGroup_ε :
    (Functor.LaxMonoidal.ε (toActionEnvelGroup V R)).hom = 𝟙 (𝟙_ V) := by
  dsimp [Functor.LaxMonoidal.ε, Functor.CoreMonoidal.toLaxMonoidal, Action.mkIso, Iso.refl]

/-- Tensorator of `toActionEnvelGroup V R` is the identity on `X.V ⊗ Y.V`. -/
@[simp]
lemma toActionEnvelGroup_μ (X Y : RackAction V R) :
    (Functor.LaxMonoidal.μ (toActionEnvelGroup V R) X Y).hom = 𝟙 (X.V ⊗ Y.V) := by
  dsimp [Functor.LaxMonoidal.μ, Functor.CoreMonoidal.toLaxMonoidal, Action.mkIso, Iso.refl]
  rfl

/-- `RackAction.ofActionEnvelGroup V R` is a strict monoidal functor. -/
instance instMonoidalOfActionEnvelGroup : (ofActionEnvelGroup V R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Iso.refl _) fun x ↦ by
        change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) =
          𝟙 (𝟙_ V) ≫ ((𝟙_ (Action V (Rack.EnvelGroup R))).ρ (Rack.toEnvelGroup R x)).asHom
        rw [Action.tensorUnit_ρ]
        rfl
      μIso := fun X Y ↦ mkIso (Iso.refl _) fun x ↦ by
        change (((X.ρ (Rack.toEnvelGroup R x)).asHom ⊗ₘ
              (Y.ρ (Rack.toEnvelGroup R x)).asHom) ≫ 𝟙 (X.V ⊗ Y.V)) =
          𝟙 (X.V ⊗ Y.V) ≫ ((X ⊗ Y).ρ (Rack.toEnvelGroup R x)).asHom
        rw [Action.tensor_ρ, Category.comp_id, Category.id_comp]
      μIso_hom_natural_left := fun _ _ ↦ by
        apply hom_ext; dsimp [ofActionEnvelGroup, mkIso, Iso.refl]; simp
      μIso_hom_natural_right := fun _ _ ↦ by
        apply hom_ext; dsimp [ofActionEnvelGroup, mkIso, Iso.refl]; simp
      associativity := fun _ _ _ ↦ by
        apply hom_ext; dsimp [ofActionEnvelGroup, mkIso, Iso.refl]; simp
      left_unitality := fun _ ↦ by
        apply hom_ext; dsimp [ofActionEnvelGroup, mkIso, Iso.refl]; simp
      right_unitality := fun _ ↦ by
        apply hom_ext; dsimp [ofActionEnvelGroup, mkIso, Iso.refl]; simp }

/-- Unit constraint of `ofActionEnvelGroup V R` is the identity on `𝟙_ V`. -/
@[simp]
lemma ofActionEnvelGroup_ε :
    (Functor.LaxMonoidal.ε (ofActionEnvelGroup V R)).hom = 𝟙 (𝟙_ V) := rfl

/-- Tensorator of `ofActionEnvelGroup V R` is the identity on `X.V ⊗ Y.V`. -/
@[simp]
lemma ofActionEnvelGroup_μ (X Y : Action V (Rack.EnvelGroup R)) :
    (Functor.LaxMonoidal.μ (ofActionEnvelGroup V R) X Y).hom = 𝟙 (X.V ⊗ Y.V) := rfl

end MonoidalEquiv

section LimitsAndAbelian

/-- `RackAction V R` inherits all `J`-shaped limits from `V`. -/
instance hasLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J V] :
    HasLimitsOfShape J (RackAction V R) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equivActionEnvelGroup V R).functor

/-- `RackAction V R` inherits all `J`-shaped colimits from `V`. -/
instance hasColimitsOfShape {J : Type*} [Category* J] [HasColimitsOfShape J V] :
    HasColimitsOfShape J (RackAction V R) :=
  Adjunction.hasColimitsOfShape_of_equivalence (equivActionEnvelGroup V R).functor

/-- `RackAction V R` has finite products whenever `V` does. -/
instance [HasFiniteProducts V] : HasFiniteProducts (RackAction V R) where
  out _ := inferInstance

/-- `RackAction V R` has finite coproducts whenever `V` does. -/
instance [HasFiniteCoproducts V] : HasFiniteCoproducts (RackAction V R) where
  out _ := inferInstance

/-- `RackAction V R` has finite limits whenever `V` does. -/
instance [HasFiniteLimits V] : HasFiniteLimits (RackAction V R) where
  out _ _ _ := inferInstance

/-- `RackAction V R` has finite colimits whenever `V` does. -/
instance [HasFiniteColimits V] : HasFiniteColimits (RackAction V R) where
  out _ _ _ := inferInstance

/-- `RackAction V R` has finite biproducts whenever `V` is preadditive with finite coproducts. -/
instance [Preadditive V] [HasFiniteCoproducts V] : HasFiniteBiproducts (RackAction V R) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- `RackAction V R` is abelian whenever `V` is abelian. -/
noncomputable instance [Abelian V] : Abelian (RackAction V R) :=
  abelianOfEquivalence (equivActionEnvelGroup V R).functor

end LimitsAndAbelian

end EnvelGroupEquiv

/-! ### Functoriality Along Shelf Homomorphisms and Isomorphisms -/

section Functoriality

variable (V : Type u) [Category.{v} V]

/-- Restriction of rack actions along a shelf homomorphism `f : R₁ →◃ R₂`. -/
@[expose, simps]
def res {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    RackAction V R₂ ⥤ RackAction V R₁ where
  obj M := ⟨M.V, M.ρ.comp f⟩
  map φ := ⟨φ.hom, fun x ↦ φ.comm (f x)⟩

/-- Restriction `RackAction.res V f` preserves zero morphisms. -/
instance [HasZeroMorphisms V] {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    (res V f).PreservesZeroMorphisms where

/-- Restriction `RackAction.res V f` is an additive functor. -/
instance [Preadditive V] {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    (res V f).Additive where

/-- Restriction `RackAction.res V f` is a `k`-linear functor. -/
instance [Preadditive V] {k : Type*} [Semiring k] [CategoryTheory.Linear k V]
    {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    (res V f).Linear k where

section MonoidalRes

variable [MonoidalCategory V] {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂)

/-- Restriction `RackAction.res V f` is a strict monoidal functor. -/
instance instMonoidalRes : (res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Iso.refl (𝟙_ V)) fun x ↦ by
        change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)
        simp
      μIso := fun X Y ↦ mkIso (Iso.refl (X.V ⊗ Y.V)) fun x ↦ by
        change ((X.ρ (f x)).asIso.hom ⊗ₘ (Y.ρ (f x)).asIso.hom) ≫ 𝟙 (X.V ⊗ Y.V) =
          𝟙 (X.V ⊗ Y.V) ≫ ((X.ρ (f x)).asIso.hom ⊗ₘ (Y.ρ (f x)).asIso.hom)
        simp
      μIso_hom_natural_left := fun _ _ ↦ by
        apply hom_ext; dsimp [res, mkIso, Iso.refl]; simp
      μIso_hom_natural_right := fun _ _ ↦ by
        apply hom_ext; dsimp [res, mkIso, Iso.refl]; simp
      associativity := fun _ _ _ ↦ by
        apply hom_ext; dsimp [res, mkIso, Iso.refl]; simp
      left_unitality := fun _ ↦ by
        apply hom_ext; dsimp [res, mkIso, Iso.refl]; simp
      right_unitality := fun _ ↦ by
        apply hom_ext; dsimp [res, mkIso, Iso.refl]; simp }

end MonoidalRes

/-- Equivalence between `RackAction V R₂` and `RackAction V R₁` induced by a rack isomorphism
`e : R₁ ≃◃ R₂`. -/
@[expose, simps! functor inverse]
def resEquiv {R₁ R₂ : Type u'} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    RackAction V R₂ ≌ RackAction V R₁ where
  functor := res V e.toShelfHom
  inverse := res V e.symm.toShelfHom
  unitIso := NatIso.ofComponents (fun M ↦ mkIso (Iso.refl M.V) fun x ↦ by
    change (M.ρ x).asIso.hom ≫ 𝟙 M.V = 𝟙 M.V ≫ (M.ρ (e (e.symm x))).asIso.hom
    simp)
    (fun {M N} f ↦ by
      apply hom_ext
      change f.hom ≫ 𝟙 N.V = 𝟙 M.V ≫ f.hom
      simp)
  counitIso := NatIso.ofComponents (fun N ↦ mkIso (Iso.refl N.V) fun x ↦ by
    change (N.ρ (e.symm (e x))).asIso.hom ≫ 𝟙 N.V = 𝟙 N.V ≫ (N.ρ x).asIso.hom
    simp)
    (fun {M N} f ↦ by
      apply hom_ext
      change f.hom ≫ 𝟙 N.V = 𝟙 M.V ≫ f.hom
      simp)
  functor_unitIso_comp M := by
    apply hom_ext
    change 𝟙 M.V ≫ 𝟙 M.V = 𝟙 M.V
    simp

/-- Strict isomorphism in `Cat` between `RackAction V R₁` and `RackAction V R₂` induced by a rack
isomorphism `e : R₁ ≃◃ R₂`. -/
@[expose] def catIsoOfShelfEquiv {R₁ R₂ : Type u'} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    Cat.of (RackAction V R₁) ≅ Cat.of (RackAction V R₂) :=
  let hunit (M : RackAction V R₂) :
      (res V e.symm.toShelfHom).obj ((res V e.toShelfHom).obj M) = M := by
    cases M
    dsimp [res]
    congr 1
    ext x
    simp
  let hcounit (N : RackAction V R₁) :
      (res V e.toShelfHom).obj ((res V e.symm.toShelfHom).obj N) = N := by
    cases N
    dsimp [res]
    congr 1
    ext x
    simp
  let hom_hext {R : Type u'} [Rack R] {X₁ X₂ Y₁ Y₂ : RackAction V R}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : f.hom ≍ g.hom) : f ≍ g := by
    subst hX hY
    exact heq_of_eq (hom_ext (eq_of_heq hf))
  { hom := (res V e.symm.toShelfHom).toCatHom
    inv := (res V e.toShelfHom).toCatHom
    hom_inv_id := Cat.ext (C := Cat.of (RackAction V R₁)) (D := Cat.of (RackAction V R₁)) <|
      CategoryTheory.Functor.hext hcounit fun X Y _ ↦
        hom_hext (hcounit X) (hcounit Y) HEq.rfl
    inv_hom_id := Cat.ext (C := Cat.of (RackAction V R₂)) (D := Cat.of (RackAction V R₂)) <|
      CategoryTheory.Functor.hext hunit fun X Y _ ↦
        hom_hext (hunit X) (hunit Y) HEq.rfl }

end Functoriality

end RackAction

/-! ### Finite-Dimensional Linear Quandle Representations (`Quandle.FDRep`) -/

namespace Quandle

/-- The category of finite-dimensional (finitely generated) `k`-linear representations of a rack
or quandle `R`, modeled as `RackAction (FGModuleCat.{u} k) R`. -/
abbrev FDRep (k : Type u) (R : Type w) [Ring k] [Rack R] :=
  RackAction (FGModuleCat.{u} k) R

namespace FDRep

section Unbundled

variable {k : Type u} [Ring k]

/-- Multiplicative isomorphism `Aut V ≃* LinearMap.GeneralLinearGroup k V` for any
`V : FGModuleCat.{u} k`. -/
@[expose] def autEquivGeneralLinearGroup (V : FGModuleCat.{u} k) :
    Aut V ≃* LinearMap.GeneralLinearGroup k V where
  toFun a :=
    { val := a.asIso.hom.hom.hom
      inv := a.asIso.inv.hom.hom
      val_inv := by
        change (a.asIso.inv ≫ a.asIso.hom).hom.hom = LinearMap.id
        rw [Iso.inv_hom_id, FGModuleCat.hom_hom_id]
      inv_val := by
        change (a.asIso.hom ≫ a.asIso.inv).hom.hom = LinearMap.id
        rw [Iso.hom_inv_id, FGModuleCat.hom_hom_id] }
  invFun g :=
    Aut.of
      { hom := FGModuleCat.ofHom (g : V →ₗ[k] V)
        inv := FGModuleCat.ofHom (g.inv : V →ₗ[k] V)
        hom_inv_id := by
          ext x
          exact congrArg (fun f : V →ₗ[k] V ↦ f x) g.inv_val
        inv_hom_id := by
          ext x
          exact congrArg (fun f : V →ₗ[k] V ↦ f x) g.val_inv }
  left_inv a := by ext; rfl
  right_inv g := by ext; rfl
  map_mul' a b := by ext; rfl

/-- Underlying `k`-linear endomorphism of `autEquivGeneralLinearGroup V a`. -/
@[simp]
theorem coe_autEquivGeneralLinearGroup_apply (V : FGModuleCat.{u} k) (a : Aut V) :
    ((autEquivGeneralLinearGroup V a : LinearMap.GeneralLinearGroup k V) : V →ₗ[k] V) =
      a.asIso.hom.hom.hom := by
  rfl

/-- Underlying `k`-linear endomorphism of `(autEquivGeneralLinearGroup V).symm g`. -/
@[simp]
theorem coe_autEquivGeneralLinearGroup_symm_apply (V : FGModuleCat.{u} k)
    (g : LinearMap.GeneralLinearGroup k V) :
    ((autEquivGeneralLinearGroup V).symm g).asIso.hom.hom.hom = (g : V →ₗ[k] V) := by
  rfl

/-- Multiplicative isomorphism `LinearMap.GeneralLinearGroup k V ≃* Aut (FGModuleCat.of k V)` for a
finitely generated `k`-module `V`. -/
@[expose] def generalLinearGroupEquivAut
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] :
    LinearMap.GeneralLinearGroup k V ≃* Aut (FGModuleCat.of k V) :=
  (autEquivGeneralLinearGroup (FGModuleCat.of k V)).symm

/-- Unbundled 1-to-1 correspondence between quandle/rack representations
`R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)` and group representations
`Rack.EnvelGroup R →* LinearMap.GeneralLinearGroup k V`. -/
@[expose] def unbundledRepEquiv (R : Type w) [Rack R] {V : Type*} [AddCommMonoid V] [Module k V] :
    (R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) ≃
      (Rack.EnvelGroup R →* LinearMap.GeneralLinearGroup k V) :=
  Rack.toEnvelGroup.map

/-- Evaluation of `Quandle.FDRep.unbundledRepEquiv R ρ` on a generator `Rack.toEnvelGroup R x`. -/
@[simp]
theorem unbundledRepEquiv_apply (R : Type w) [Rack R] {V : Type*} [AddCommMonoid V] [Module k V]
    (ρ : R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) (x : R) :
    unbundledRepEquiv R ρ (Rack.toEnvelGroup R x) = ρ x :=
  Rack.toEnvelGroup.map_toEnvelGroup ρ x

/-- Evaluation of `(Quandle.FDRep.unbundledRepEquiv R).symm φ` at `x : R`. -/
@[simp]
theorem unbundledRepEquiv_symm_apply (R : Type w) [Rack R] {V : Type*} [AddCommMonoid V]
    [Module k V] (φ : Rack.EnvelGroup R →* LinearMap.GeneralLinearGroup k V) (x : R) :
    (unbundledRepEquiv R).symm φ x = φ (Rack.toEnvelGroup R x) := rfl

end Unbundled

section Bundled

variable (k : Type u) [Ring k]

/-- Lift an unbundled rack/quandle representation
`ρ : R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)` on a finitely generated `k`-module `V`
to an object of `Quandle.FDRep k R`. -/
@[expose] def of {R : Type w} [Rack R] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) :
    Quandle.FDRep k R where
  V := FGModuleCat.of k V
  ρ := (Conj.map (generalLinearGroupEquivAut (k := k)).toMonoidHom).comp ρ

/-- Underlying object of `Quandle.FDRep.of k ρ`. -/
@[simp]
theorem of_V {R : Type w} [Rack R] {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) :
    (of k ρ).V = FGModuleCat.of k V := rfl

/-- Underlying `k`-linear automorphism of `Quandle.FDRep.of k ρ` at `x : R`. -/
theorem of_ρ_apply {R : Type w} [Rack R] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : R →◃ Quandle.Conj (LinearMap.GeneralLinearGroup k V)) (x : R) :
    ((of k ρ).ρ x).asIso.hom.hom.hom = (ρ x : V →ₗ[k] V) :=
  coe_autEquivGeneralLinearGroup_symm_apply (FGModuleCat.of k V) (ρ x)

/-- Categorical equivalence between finite-dimensional quandle representations `Quandle.FDRep k R`
and finite-dimensional enveloping group representations `_root_.FDRep k (Rack.EnvelGroup R)`. -/
abbrev equivFDRepEnvelGroup (R : Type w) [Rack R] :
    Quandle.FDRep k R ≌ _root_.FDRep k (Rack.EnvelGroup R) :=
  RackAction.equivActionEnvelGroup (FGModuleCat.{u} k) R

/-- Strict category isomorphism between `Quandle.FDRep k R` and
`_root_.FDRep k (Rack.EnvelGroup R)`. -/
@[expose] def catIsoFDRepEnvelGroup (R : Type w) [Rack R] :
    Cat.of (Quandle.FDRep k R) ≅ Cat.of (_root_.FDRep k (Rack.EnvelGroup R)) :=
  RackAction.catIsoActionEnvelGroup (FGModuleCat.{u} k) R

end Bundled

end FDRep

end Quandle

end
