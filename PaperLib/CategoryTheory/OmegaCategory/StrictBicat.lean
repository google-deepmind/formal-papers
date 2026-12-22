module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Small Strict Bicategories and Total Two-Cell Carriers

Bundled category `CategoryTheory.StrictBicat` of small strict bicategories with strict
pseudofunctors as morphisms, together with the total $2$-cell carrier
`CategoryTheory.TwoCellSigma` and its horizontal Godement product and strict pseudofunctorial
transport. These structures provide the multi-sorted bicategorical target and total-cell bridge
underlying the equivalence between single-sorted strict $2$-categories and small strict
bicategories.

## Main declarations

- `CategoryTheory.StrictBicat`, `CategoryTheory.StrictBicat.of`,
  `CategoryTheory.StrictBicat.instCategory`, `CategoryTheory.StrictBicat.instNontrivial`:
  bundled small strict bicategories, category structure with `StrictPseudofunctor` morphisms, and
  universe-polymorphic nontriviality witness.
- `CategoryTheory.StrictBicat.strictPseudofunctor_ext`: extensionality of strict pseudofunctors
  from object equality and heterogeneous equality on $1$-morphisms and $2$-morphisms.
- `CategoryTheory.TwoCellSigma`, `CategoryTheory.TwoCellSigma.ext_heq`,
  `CategoryTheory.TwoCellSigma.idZero`, `CategoryTheory.TwoCellSigma.idOne`,
  `CategoryTheory.TwoCellSigma.idZero_inj`, `CategoryTheory.TwoCellSigma.idOne_inj`,
  `CategoryTheory.TwoCellSigma.instNontrivial`: total $2$-cell carrier of a bicategory,
  heterogeneous extensionality, degenerate $0$-cell and $1$-cell embeddings, injectivity, and
  nontriviality.
- `CategoryTheory.TwoCellSigma.hComp₂`, `CategoryTheory.TwoCellSigma.hComp₂_def`,
  `CategoryTheory.TwoCellSigma.hComp₂_id`, `CategoryTheory.TwoCellSigma.hComp₂_comp`: horizontal
  Godement product of $2$-cells, unit laws, and middle-four interchange.
- `CategoryTheory.TwoCellSigma.mapPseudofunctor`,
  `CategoryTheory.TwoCellSigma.mapPseudofunctor_id`,
  `CategoryTheory.TwoCellSigma.mapPseudofunctor_comp`,
  `CategoryTheory.TwoCellSigma.mapPseudofunctor_idZero`,
  `CategoryTheory.TwoCellSigma.mapPseudofunctor_idOne`: functorial action of strict
  pseudofunctors on total $2$-cells and preservation of degenerate cells.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe u

/-- Bundled object of the category `StrictBicat` of small strict bicategories (strict
$2$-categories in multi-sorted presentation), with `StrictPseudofunctor`s as morphisms. -/
structure StrictBicat : Type (u + 1) where
  /-- Underlying $0$-cell carrier type. -/
  Carrier : Type u
  /-- Underlying `Bicategory` structure on `Carrier`. -/
  [instBicategory : Bicategory.{u, u} Carrier]
  /-- Strictness proof for `instBicategory`. -/
  [instStrict : Bicategory.Strict Carrier]

namespace StrictBicat

attribute [instance] instBicategory instStrict

/-- Projection of `StrictBicat.mk` onto its underlying $0$-cell carrier type. -/
@[simp]
lemma mk_carrier (B : Type u) [hb : Bicategory.{u, u} B] [hs : Bicategory.Strict B] :
    (@StrictBicat.mk B hb hs).Carrier = B := rfl

/-- Coercion of a bundled `StrictBicat` object to its underlying $0$-cell carrier type. -/
instance instCoeSort : CoeSort StrictBicat.{u} (Type u) := ⟨StrictBicat.Carrier⟩

/-- Construct a bundled `StrictBicat` from a type equipped with `Bicategory` and
`Bicategory.Strict` instances. -/
def of (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] : StrictBicat.{u} :=
  ⟨B⟩

/-- Unfolding equation for `StrictBicat.of`. -/
lemma of_def (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    of B = ⟨B⟩ := rfl

/-- Carrier of `StrictBicat.of B`. -/
@[simp, grind =]
lemma of_carrier (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    (of B).Carrier = B := rfl

/-- Extensionality for `StrictPseudofunctor`s between small bicategories from equality of object
maps and heterogeneous equality of $1$-morphism and $2$-morphism actions. -/
lemma strictPseudofunctor_ext {B C : Type u} [Bicategory.{u, u} B] [Bicategory.{u, u} C]
    {F G : StrictPseudofunctor B C}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : B} (f : x ⟶ y), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {x y : B} {f g : x ⟶ y} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) :
    F = G := by
  cases F with | mk Fsu Fmc Fmceq =>
  cases G with | mk Gsu Gmc Gmceq =>
  cases Fsu with | mk Fps Fmid Fmideq =>
  cases Gsu with | mk Gps Gmid Gmideq =>
  cases Fps with | mk Fpl FmapId FmapComp _ _ _ _ _ =>
  cases Gps with | mk Gpl GmapId GmapComp _ _ _ _ _ =>
  cases Fpl with | mk Fps' _ _ =>
  cases Gpl with | mk Gps' _ _ =>
  cases Fps' with | mk Fpf Fmap₂ =>
  cases Gps' with | mk Gpf Gmap₂ =>
  cases Fpf with | mk Fobj Fmap =>
  cases Gpf with | mk Gobj Gmap =>
  dsimp at hobj hmap hmap₂
  subst hobj
  have hm : @Fmap = @Gmap := by
    funext x y f
    exact eq_of_heq (hmap f)
  subst hm
  have hm2 : @Fmap₂ = @Gmap₂ := by
    funext x y f g η
    exact eq_of_heq (hmap₂ η)
  subst hm2
  congr
  · funext x
    exact (Fmideq x).trans (Gmideq x).symm
  · funext x y z f g
    exact (Fmceq f g).trans (Gmceq f g).symm

/-- Category structure on `StrictBicat.{u}` with `StrictPseudofunctor`s as morphisms. -/
instance instCategory : Category.{u} StrictBicat.{u} where
  Hom B C := StrictPseudofunctor B C
  id B := StrictPseudofunctor.id B
  comp F G := StrictPseudofunctor.comp F G
  id_comp _ := strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  comp_id _ := strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  assoc _ _ _ := strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Object action of the identity morphism in `StrictBicat`. -/
@[simp, grind =]
lemma id_obj (B : StrictBicat.{u}) (x : B) : (𝟙 B : B ⟶ B).obj x = x := rfl

/-- $1$-morphism action of the identity morphism in `StrictBicat`. -/
@[simp, grind =]
lemma id_map (B : StrictBicat.{u}) {x y : B} (f : x ⟶ y) :
    (𝟙 B : B ⟶ B).map f = f := rfl

/-- $2$-morphism action of the identity morphism in `StrictBicat`. -/
@[simp, grind =]
lemma id_map₂ (B : StrictBicat.{u}) {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    (𝟙 B : B ⟶ B).map₂ η = η := rfl

/-- Object action of a composite morphism in `StrictBicat`. -/
@[simp, grind =]
lemma comp_obj {B C D : StrictBicat.{u}} (F : B ⟶ C) (G : C ⟶ D) (x : B) :
    (F ≫ G).obj x = G.obj (F.obj x) := rfl

/-- $1$-morphism action of a composite morphism in `StrictBicat`. -/
@[simp, grind =]
lemma comp_map {B C D : StrictBicat.{u}} (F : B ⟶ C) (G : C ⟶ D) {x y : B} (f : x ⟶ y) :
    (F ≫ G).map f = G.map (F.map f) := rfl

/-- $2$-morphism action of a composite morphism in `StrictBicat`. -/
@[simp, grind =]
lemma comp_map₂ {B C D : StrictBicat.{u}} (F : B ⟶ C) (G : C ⟶ D)
    {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    (F ≫ G).map₂ η = G.map₂ (F.map₂ η) := rfl

/-- Universe-polymorphic nontriviality of `StrictBicat.{u}`, witnessed by the locally discrete
strict bicategories on two-element and three-element discrete categories. -/
instance instNontrivial : Nontrivial StrictBicat.{u} := by
  refine ⟨of (LocallyDiscrete (Discrete (ULift.{u} Bool))),
    of (LocallyDiscrete (Discrete (ULift.{u} (Option Bool)))), fun h ↦ ?_⟩
  have hT :
      LocallyDiscrete (Discrete (ULift.{u} Bool)) =
        LocallyDiscrete (Discrete (ULift.{u} (Option Bool))) :=
    congrArg StrictBicat.Carrier h
  let toBool : Option Bool → Bool := fun x ↦ (cast hT.symm ⟨⟨⟨x⟩⟩⟩).as.as.down
  let toOpt : Bool → Option Bool := fun b ↦ (cast hT ⟨⟨⟨b⟩⟩⟩).as.as.down
  have hleft : ∀ x : Option Bool, toOpt (toBool x) = x := fun x ↦ by
    have hcast :
        cast hT (cast hT.symm (⟨⟨⟨x⟩⟩⟩ : LocallyDiscrete (Discrete (ULift.{u} (Option Bool))))) =
          ⟨⟨⟨x⟩⟩⟩ :=
      eq_of_heq ((cast_heq hT _).trans (cast_heq hT.symm _))
    exact congrArg (fun z ↦ z.as.as.down) hcast
  have hinj : ∀ x y : Option Bool, toBool x = toBool y → x = y :=
    fun x y hxy ↦ (hleft x).symm.trans ((congrArg toOpt hxy).trans (hleft y))
  cases h0 : toBool none <;> cases h1 : toBool (some false) <;> cases h2 : toBool (some true) <;>
    first
    | exact absurd (hinj _ _ (h0.trans h1.symm)) (by decide)
    | exact absurd (hinj _ _ (h0.trans h2.symm)) (by decide)
    | exact absurd (hinj _ _ (h1.trans h2.symm)) (by decide)

end StrictBicat

/-- Total $2$-cell carrier `Σ (X Y : B) (f g : X ⟶ Y), (f ⟶ g)` of a small bicategory `B`,
packaging each $2$-cell together with its $0$-dimensional and $1$-dimensional boundaries. -/
@[ext]
structure TwoCellSigma (B : Type u) [Bicategory.{u, u} B] : Type u where
  /-- Source $0$-cell. -/
  dom₀ : B
  /-- Target $0$-cell. -/
  cod₀ : B
  /-- Source $1$-cell `dom₀ ⟶ cod₀`. -/
  dom₁ : dom₀ ⟶ cod₀
  /-- Target $1$-cell `dom₀ ⟶ cod₀`. -/
  cod₁ : dom₀ ⟶ cod₀
  /-- Underlying $2$-cell `dom₁ ⟶ cod₁`. -/
  hom₂ : dom₁ ⟶ cod₁

namespace TwoCellSigma

variable {B : Type u} [Bicategory.{u, u} B]

/-- Source $0$-cell of `TwoCellSigma.mk`. -/
@[simp]
lemma mk_dom₀ (X Y : B) (f g : X ⟶ Y) (η : f ⟶ g) :
    (TwoCellSigma.mk X Y f g η).dom₀ = X := rfl

/-- Target $0$-cell of `TwoCellSigma.mk`. -/
@[simp]
lemma mk_cod₀ (X Y : B) (f g : X ⟶ Y) (η : f ⟶ g) :
    (TwoCellSigma.mk X Y f g η).cod₀ = Y := rfl

/-- Source $1$-cell of `TwoCellSigma.mk`. -/
@[simp]
lemma mk_dom₁ (X Y : B) (f g : X ⟶ Y) (η : f ⟶ g) :
    (TwoCellSigma.mk X Y f g η).dom₁ = f := rfl

/-- Target $1$-cell of `TwoCellSigma.mk`. -/
@[simp]
lemma mk_cod₁ (X Y : B) (f g : X ⟶ Y) (η : f ⟶ g) :
    (TwoCellSigma.mk X Y f g η).cod₁ = g := rfl

/-- Underlying $2$-cell of `TwoCellSigma.mk`. -/
@[simp]
lemma mk_hom₂ (X Y : B) (f g : X ⟶ Y) (η : f ⟶ g) :
    (TwoCellSigma.mk X Y f g η).hom₂ = η := rfl

/-- Equality criterion for `TwoCellSigma` from equality of $0$-cell boundaries and heterogeneous
equality of $1$-cell boundaries and underlying $2$-cells. -/
lemma ext_heq {α β : TwoCellSigma B}
    (hd₀ : α.dom₀ = β.dom₀) (hc₀ : α.cod₀ = β.cod₀)
    (hd₁ : HEq α.dom₁ β.dom₁) (hc₁ : HEq α.cod₁ β.cod₁)
    (hh₂ : HEq α.hom₂ β.hom₂) : α = β := by
  rcases α with ⟨x₁, y₁, f₁, g₁, η₁⟩
  rcases β with ⟨x₂, y₂, f₂, g₂, η₂⟩
  dsimp at hd₀ hc₀ hd₁ hc₁ hh₂
  subst hd₀ hc₀
  cases eq_of_heq hd₁
  cases eq_of_heq hc₁
  cases eq_of_heq hh₂
  rfl

/-- Degenerate identity $2$-cell `𝟙 (𝟙 X)` on the identity $1$-cell `𝟙 X` of a $0$-cell `X : B`,
packaged as an element of `TwoCellSigma B`. -/
def idZero (X : B) : TwoCellSigma B :=
  ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 (𝟙 X)⟩

/-- Unfolding equation for `TwoCellSigma.idZero`. -/
lemma idZero_def (X : B) : idZero X = ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 (𝟙 X)⟩ := rfl

/-- Degenerate identity $2$-cell `𝟙 f` on a $1$-cell `f : X ⟶ Y`, packaged as an element of
`TwoCellSigma B`. -/
def idOne {X Y : B} (f : X ⟶ Y) : TwoCellSigma B :=
  ⟨X, Y, f, f, 𝟙 f⟩

/-- Unfolding equation for `TwoCellSigma.idOne`. -/
lemma idOne_def {X Y : B} (f : X ⟶ Y) : idOne f = ⟨X, Y, f, f, 𝟙 f⟩ := rfl

/-- Source $0$-cell of `idZero X`. -/
@[simp, grind =]
lemma idZero_dom₀ (X : B) : (idZero X).dom₀ = X := rfl

/-- Target $0$-cell of `idZero X`. -/
@[simp, grind =]
lemma idZero_cod₀ (X : B) : (idZero X).cod₀ = X := rfl

/-- Source $1$-cell of `idZero X`. -/
@[simp]
lemma idZero_dom₁ (X : B) : (idZero X).dom₁ = 𝟙 X := rfl

/-- Target $1$-cell of `idZero X`. -/
@[simp]
lemma idZero_cod₁ (X : B) : (idZero X).cod₁ = 𝟙 X := rfl

/-- Underlying $2$-cell of `idZero X`. -/
@[simp]
lemma idZero_hom₂ (X : B) : (idZero X).hom₂ = 𝟙 (𝟙 X) := rfl

/-- Source $0$-cell of `idOne f`. -/
@[simp, grind =]
lemma idOne_dom₀ {X Y : B} (f : X ⟶ Y) : (idOne f).dom₀ = X := rfl

/-- Target $0$-cell of `idOne f`. -/
@[simp, grind =]
lemma idOne_cod₀ {X Y : B} (f : X ⟶ Y) : (idOne f).cod₀ = Y := rfl

/-- Source $1$-cell of `idOne f`. -/
@[simp]
lemma idOne_dom₁ {X Y : B} (f : X ⟶ Y) : (idOne f).dom₁ = f := rfl

/-- Target $1$-cell of `idOne f`. -/
@[simp]
lemma idOne_cod₁ {X Y : B} (f : X ⟶ Y) : (idOne f).cod₁ = f := rfl

/-- Underlying $2$-cell of `idOne f`. -/
@[simp]
lemma idOne_hom₂ {X Y : B} (f : X ⟶ Y) : (idOne f).hom₂ = 𝟙 f := rfl

/-- Injectivity of the $0$-cell embedding `idZero : B → TwoCellSigma B`. -/
lemma idZero_inj {X Y : B} (h : idZero X = idZero Y) : X = Y :=
  congrArg TwoCellSigma.dom₀ h

/-- Injectivity of the $1$-cell embedding `idOne` on parallel $1$-cells `X ⟶ Y`. -/
lemma idOne_inj {X Y : B} {f g : X ⟶ Y} (h : idOne f = idOne g) : f = g :=
  eq_of_heq (TwoCellSigma.mk.inj h).2.2.1

/-- Whenever a bicategory `B` has at least two distinct $0$-cells, its total $2$-cell carrier
`TwoCellSigma B` is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (TwoCellSigma B) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne B
  exact ⟨idZero x, idZero y, fun h ↦ hxy (idZero_inj h)⟩

/-- Horizontal Godement product of two $2$-cells `η : f₁ ⟶ f₂` (`X ⟶ Y`) and `θ : g₁ ⟶ g₂`
(`Y ⟶ Z`) in a bicategory, defined by `f₁ ◁ θ ≫ η ▷ g₂`. -/
def hComp₂ {X Y Z : B} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    (f₁ ≫ g₁) ⟶ (f₂ ≫ g₂) :=
  Bicategory.whiskerLeft f₁ θ ≫ Bicategory.whiskerRight η g₂

/-- Unfolding equation for `TwoCellSigma.hComp₂`. -/
lemma hComp₂_def {X Y Z : B} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    hComp₂ η θ = Bicategory.whiskerLeft f₁ θ ≫ Bicategory.whiskerRight η g₂ := rfl

/-- Left identity $2$-cell law for `hComp₂`: horizontal Godement product with `𝟙 f` on the left
reduces to left whiskering `f ◁ θ`. -/
@[simp, grind =]
lemma hComp₂_id_left {X Y Z : B} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} (θ : g₁ ⟶ g₂) :
    hComp₂ (𝟙 f) θ = Bicategory.whiskerLeft f θ := by
  simp [hComp₂]

/-- Right identity $2$-cell law for `hComp₂`: horizontal Godement product with `𝟙 g` on the right
reduces to right whiskering `η ▷ g`. -/
@[simp, grind =]
lemma hComp₂_id_right {X Y Z : B} {f₁ f₂ : X ⟶ Y} (η : f₁ ⟶ f₂) (g : Y ⟶ Z) :
    hComp₂ η (𝟙 g) = Bicategory.whiskerRight η g := by
  simp [hComp₂]

/-- Horizontal Godement product of identity $2$-cells `𝟙 f` and `𝟙 g` is the identity $2$-cell
`𝟙 (f ≫ g)`. -/
lemma hComp₂_id {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hComp₂ (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) := by
  simp

/-- Middle-four interchange law for the horizontal Godement product with respect to vertical
composition of $2$-cells. -/
lemma hComp₂_comp {X Y Z : B} {f₁ f₂ f₃ : X ⟶ Y} {g₁ g₂ g₃ : Y ⟶ Z}
    (η₁ : f₁ ⟶ f₂) (η₂ : f₂ ⟶ f₃) (θ₁ : g₁ ⟶ g₂) (θ₂ : g₂ ⟶ g₃) :
    hComp₂ (η₁ ≫ η₂) (θ₁ ≫ θ₂) = hComp₂ η₁ θ₁ ≫ hComp₂ η₂ θ₂ := by
  simp [hComp₂, ← Bicategory.whisker_exchange_assoc]

/-- Functorial action of a `StrictPseudofunctor` on total $2$-cells `TwoCellSigma`. -/
def mapPseudofunctor {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : TwoCellSigma C :=
  ⟨F.obj α.dom₀, F.obj α.cod₀, F.map α.dom₁, F.map α.cod₁, F.map₂ α.hom₂⟩

/-- Unfolding equation for `TwoCellSigma.mapPseudofunctor`. -/
lemma mapPseudofunctor_def {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) :
    mapPseudofunctor F α =
      ⟨F.obj α.dom₀, F.obj α.cod₀, F.map α.dom₁, F.map α.cod₁, F.map₂ α.hom₂⟩ := rfl

/-- Source $0$-cell of `mapPseudofunctor F α`. -/
@[simp, grind =]
lemma mapPseudofunctor_dom₀ {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : (mapPseudofunctor F α).dom₀ = F.obj α.dom₀ := rfl

/-- Target $0$-cell of `mapPseudofunctor F α`. -/
@[simp, grind =]
lemma mapPseudofunctor_cod₀ {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : (mapPseudofunctor F α).cod₀ = F.obj α.cod₀ := rfl

/-- Source $1$-cell of `mapPseudofunctor F α`. -/
@[simp]
lemma mapPseudofunctor_dom₁ {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : (mapPseudofunctor F α).dom₁ = F.map α.dom₁ := rfl

/-- Target $1$-cell of `mapPseudofunctor F α`. -/
@[simp]
lemma mapPseudofunctor_cod₁ {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : (mapPseudofunctor F α).cod₁ = F.map α.cod₁ := rfl

/-- Underlying $2$-cell of `mapPseudofunctor F α`. -/
@[simp]
lemma mapPseudofunctor_hom₂ {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (α : TwoCellSigma B) : (mapPseudofunctor F α).hom₂ = F.map₂ α.hom₂ := rfl

/-- Action of the identity strict pseudofunctor on `TwoCellSigma B`. -/
@[simp, grind =]
lemma mapPseudofunctor_id (α : TwoCellSigma B) :
    mapPseudofunctor (StrictPseudofunctor.id B) α = α := rfl

/-- Action of a composite strict pseudofunctor on `TwoCellSigma B`. -/
@[simp, grind =]
lemma mapPseudofunctor_comp {C D : Type u} [Bicategory.{u, u} C] [Bicategory.{u, u} D]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) (α : TwoCellSigma B) :
    mapPseudofunctor (F.comp G) α = mapPseudofunctor G (mapPseudofunctor F α) := rfl

/-- A strict pseudofunctor maps the degenerate $0$-cell element `idZero X` to `idZero (F.obj X)`. -/
@[simp, grind =]
lemma mapPseudofunctor_idZero {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    (X : B) : mapPseudofunctor F (idZero X) = idZero (F.obj X) := by
  dsimp [mapPseudofunctor, idZero]
  refine ext_heq rfl rfl (heq_of_eq (F.map_id X)) (heq_of_eq (F.map_id X)) ?_
  rw [F.map₂_id, F.map_id]

/-- A strict pseudofunctor maps the degenerate $1$-cell element `idOne f` to `idOne (F.map f)`. -/
@[simp, grind =]
lemma mapPseudofunctor_idOne {C : Type u} [Bicategory.{u, u} C] (F : StrictPseudofunctor B C)
    {X Y : B} (f : X ⟶ Y) : mapPseudofunctor F (idOne f) = idOne (F.map f) := by
  dsimp [mapPseudofunctor, idOne]
  rw [F.map₂_id]

end TwoCellSigma

end CategoryTheory
