module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Sesquicategories and Two-Categories via Interchange

Formalizes sesquicategories and $2$-categories in the style of Street and Morehouse:

1. **Sesquicategories (`CategoryTheory.Sesquicategory`)**: a category of $0$-cells and $1$-cells
   equipped with vertical hom-categories of $2$-cells and left/right $1$-cell whiskering
   operations satisfying strict $2$-cell composition, $2$-whiskering functoriality,
   $2$-whiskering algebra laws (compatibilities with $1$-cell identity and composition modulo
   `eqToHom` reassociation), and the $2$-whiskering bialgebra law.
2. **$2$-Categories (`CategoryTheory.TwoCategory`)**: a sesquicategory satisfying the interchange
   law `(α ▷₂ g) ≫ (f' ◁₂ β) = (f ◁₂ β) ≫ (α ▷₂ g')`, together with derived horizontal
   composition `hComp₂`, proof that $(0\text{-cells}, 2\text{-cells})$ form a category
   (`hComp₂_id_left`, `hComp₂_id_right`, `hComp₂_assoc`), and the middle-four exchange law
   (`middle_four_exchange`).
3. **Strict bicategory bridge and separation witnesses**: conversions
   `TwoCategory.toBicategory` (with `Bicategory.Strict`) and `TwoCategory.ofStrictBicategory`,
   a canonical `TwoCategory` instance on `Cat.{v, u}`, and a concrete `[Nontrivial]`
   sesquicategory (`NonInterchangeSesqui`) witnessing that sesquicategories strictly generalize
   $2$-categories.

## Main declarations

- `CategoryTheory.Sesquicategory`, `CategoryTheory.Sesquicategory.whiskerLeft`,
  `CategoryTheory.Sesquicategory.whiskerRight`.
- `CategoryTheory.TwoCategory`, `CategoryTheory.TwoCategory.hComp₂`,
  `CategoryTheory.TwoCategory.hComp₂_def`, `CategoryTheory.TwoCategory.hComp₂_id_left`,
  `CategoryTheory.TwoCategory.hComp₂_id_right`, `CategoryTheory.TwoCategory.hComp₂_assoc`,
  `CategoryTheory.TwoCategory.middle_four_exchange`.
- `CategoryTheory.TwoCategory.toBicategory`, `CategoryTheory.TwoCategory.instStrictToBicategory`,
  `CategoryTheory.TwoCategory.ofStrictBicategory`, `CategoryTheory.TwoCategory.cat`.
- `CategoryTheory.Sesquicategory.NonInterchangeSesqui`,
  `CategoryTheory.Sesquicategory.not_twoCategory_nonInterchangeSesqui`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe w v u

/-- A **sesquicategory** consists of a category of $0$-cells and $1$-cells together with
hom-categories of $2$-cells and left/right $1$-cell whiskering operations satisfying functoriality,
whiskering algebra laws, and the whiskering bialgebra law. -/
class Sesquicategory (C : Type u) extends Category.{v} C where
  /-- Vertical category structure on $1$-cells `A ⟶ B` with $2$-cells as morphisms. -/
  homCategory : ∀ (A B : C), Category.{w} (A ⟶ B) := by infer_instance
  /-- Left whiskering `f ◁₂ β : f ≫ g ⟶ f ≫ g'` of a $2$-cell by a $1$-cell on the left. -/
  whiskerLeft {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g') : f ≫ g ⟶ f ≫ g'
  /-- Right whiskering `α ▷₂ g : f ≫ g ⟶ f' ≫ g` of a $2$-cell by a $1$-cell on the right. -/
  whiskerRight {A B D : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) : f ≫ g ⟶ f' ≫ g
  /-- Left whiskering preserves vertical identities. -/
  whiskerLeft_id :
    ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), whiskerLeft f (𝟙 g) = 𝟙 (f ≫ g) := by cat_disch
  /-- Left whiskering preserves vertical composition. -/
  whiskerLeft_comp :
    ∀ {A B D : C} (f : A ⟶ B) {g g' g'' : B ⟶ D} (β : g ⟶ g') (γ : g' ⟶ g''),
      whiskerLeft f (β ≫ γ) = whiskerLeft f β ≫ whiskerLeft f γ := by cat_disch
  /-- Right whiskering preserves vertical identities. -/
  id_whiskerRight :
    ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), whiskerRight (𝟙 f) g = 𝟙 (f ≫ g) := by cat_disch
  /-- Right whiskering preserves vertical composition. -/
  comp_whiskerRight :
    ∀ {A B D : C} {f f' f'' : A ⟶ B} (α : f ⟶ f') (β : f' ⟶ f'') (g : B ⟶ D),
      whiskerRight (α ≫ β) g = whiskerRight α g ≫ whiskerRight β g := by cat_disch
  /-- Left whiskering by an identity $1$-cell acts as identity up to `Category.id_comp`. -/
  id_whiskerLeft :
    ∀ {A B : C} {f f' : A ⟶ B} (α : f ⟶ f'),
      whiskerLeft (𝟙 A) α =
        eqToHom (Category.id_comp f) ≫ α ≫ eqToHom (Category.id_comp f').symm := by cat_disch
  /-- Right whiskering by an identity $1$-cell acts as identity up to `Category.comp_id`. -/
  whiskerRight_id :
    ∀ {A B : C} {f f' : A ⟶ B} (α : f ⟶ f'),
      whiskerRight α (𝟙 B) =
        eqToHom (Category.comp_id f) ≫ α ≫ eqToHom (Category.comp_id f').symm := by cat_disch
  /-- Left whiskering by a composite $1$-cell agrees with iterated left whiskering modulo
  `Category.assoc`. -/
  comp_whiskerLeft :
    ∀ {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) {h h' : D ⟶ E} (γ : h ⟶ h'),
      whiskerLeft (f ≫ g) γ =
        eqToHom (Category.assoc f g h) ≫ whiskerLeft f (whiskerLeft g γ) ≫
          eqToHom (Category.assoc f g h').symm := by cat_disch
  /-- Right whiskering by a composite $1$-cell agrees with iterated right whiskering modulo
  `Category.assoc`. -/
  whiskerRight_comp :
    ∀ {A B D E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) (h : D ⟶ E),
      whiskerRight α (g ≫ h) =
        eqToHom (Category.assoc f g h).symm ≫ whiskerRight (whiskerRight α g) h ≫
          eqToHom (Category.assoc f' g h) := by cat_disch
  /-- Bialgebra compatibility between left and right whiskering modulo `Category.assoc`. -/
  whisker_assoc :
    ∀ {A B D E : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g') (h : D ⟶ E),
      whiskerRight (whiskerLeft f β) h =
        eqToHom (Category.assoc f g h) ≫ whiskerLeft f (whiskerRight β h) ≫
          eqToHom (Category.assoc f g' h).symm := by cat_disch

namespace Sesquicategory

attribute [instance_reducible, instance 90] homCategory

@[inherit_doc] scoped infixr:81 " ◁₂ " => Sesquicategory.whiskerLeft
@[inherit_doc] scoped infixl:81 " ▷₂ " => Sesquicategory.whiskerRight

attribute [simp]
  whiskerLeft_id whiskerLeft_comp id_whiskerRight comp_whiskerRight
  id_whiskerLeft whiskerRight_id comp_whiskerLeft whiskerRight_comp whisker_assoc

attribute [reassoc]
  whiskerLeft_id whiskerLeft_comp id_whiskerRight comp_whiskerRight
  id_whiskerLeft whiskerRight_id comp_whiskerLeft whiskerRight_comp whisker_assoc

section BasicLemmas

variable {C : Type u} [Sesquicategory.{w, v} C]

/-- Left whiskering as a functor on hom-categories `(B ⟶ D) ⥤ (A ⟶ D)`. -/
@[simps]
def whiskerLeftFunctor {A B D : C} (f : A ⟶ B) : (B ⟶ D) ⥤ (A ⟶ D) where
  obj := (f ≫ ·)
  map β := f ◁₂ β

/-- Right whiskering as a functor on hom-categories `(A ⟶ B) ⥤ (A ⟶ D)`. -/
@[simps]
def whiskerRightFunctor {A B D : C} (g : B ⟶ D) : (A ⟶ B) ⥤ (A ⟶ D) where
  obj := (· ≫ g)
  map α := α ▷₂ g

/-- Conjugating a $2$-cell by `eqToHom` inside right whiskering. -/
lemma whiskerRight_eqToHom {A B D : C} {f f' : A ⟶ B} (h : f = f') (g : B ⟶ D) :
    (eqToHom h) ▷₂ g = eqToHom (congrArg (· ≫ g) h) := by
  cases h; simp

/-- Conjugating a $2$-cell by `eqToHom` inside left whiskering. -/
lemma whiskerLeft_eqToHom {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (h : g = g') :
    f ◁₂ (eqToHom h) = eqToHom (congrArg (f ≫ ·) h) := by
  cases h; simp

end BasicLemmas

end Sesquicategory

open scoped Sesquicategory

/-- A **$2$-category** is a sesquicategory satisfying the interchange law between left and right
whiskering. -/
class TwoCategory (C : Type u) extends Sesquicategory.{w, v} C where
  /-- Interchange law: `(α ▷₂ g) ≫ (f' ◁₂ β) = (f ◁₂ β) ≫ (α ▷₂ g')`. -/
  whisker_exchange :
    ∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g'),
      (α ▷₂ g) ≫ (f' ◁₂ β) = (f ◁₂ β) ≫ (α ▷₂ g') := by cat_disch

namespace TwoCategory

attribute [reassoc] whisker_exchange

section HorizontalComposition

variable {C : Type u} [TwoCategory.{w, v} C]

/-- Horizontal composition of $2$-cells in a $2$-category, defined via whiskering. -/
def hComp₂ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    f ≫ g ⟶ f' ≫ g' :=
  (α ▷₂ g) ≫ (f' ◁₂ β)

@[inherit_doc] scoped infixl:75 " ·₂ " => TwoCategory.hComp₂

/-- Unfolding lemma for horizontal composition `α ·₂ β`. -/
lemma hComp₂_def {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    α ·₂ β = (α ▷₂ g) ≫ (f' ◁₂ β) := rfl

/-- Alternative decomposition of `α ·₂ β` via the interchange law. -/
lemma hComp₂_eq_whiskerLeft_comp_whiskerRight {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (α : f ⟶ f') (β : g ⟶ g') :
    α ·₂ β = (f ◁₂ β) ≫ (α ▷₂ g') :=
  whisker_exchange α β

@[simp]
lemma id_hComp₂ {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} (β : g ⟶ g') :
    (𝟙 f) ·₂ β = f ◁₂ β := by
  simp [hComp₂_def]

@[simp]
lemma hComp₂_id {A B D : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ D) :
    α ·₂ (𝟙 g) = α ▷₂ g := by
  simp [hComp₂_def]

/-- Horizontal unit $2$-cell `𝟙 (𝟙 A)` on a $0$-cell `A`. -/
abbrev hId₂ (A : C) : 𝟙 A ≫ 𝟙 A ⟶ 𝟙 A ≫ 𝟙 A :=
  𝟙 (𝟙 A ≫ 𝟙 A)

/-- Left unit law for horizontal composition of $2$-cells (`(𝟙 (𝟙 A)) ·₂ α` up to `eqToHom`). -/
lemma hComp₂_id_left {A B : C} {f f' : A ⟶ B} (α : f ⟶ f') :
    (𝟙 (𝟙 A)) ·₂ α =
      eqToHom (Category.id_comp f) ≫ α ≫ eqToHom (Category.id_comp f').symm := by
  simp

/-- Right unit law for horizontal composition of $2$-cells (`α ·₂ (𝟙 (𝟙 B))` up to `eqToHom`). -/
lemma hComp₂_id_right {A B : C} {f f' : A ⟶ B} (α : f ⟶ f') :
    α ·₂ (𝟙 (𝟙 B)) =
      eqToHom (Category.comp_id f) ≫ α ≫ eqToHom (Category.comp_id f').symm := by
  simp

/-- Associativity of horizontal composition of $2$-cells up to `Category.assoc`. -/
lemma hComp₂_assoc {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D} {h h' : D ⟶ E}
    (α : f ⟶ f') (β : g ⟶ g') (γ : h ⟶ h') :
    (α ·₂ β) ·₂ γ =
      eqToHom (Category.assoc f g h) ≫ (α ·₂ (β ·₂ γ)) ≫
        eqToHom (Category.assoc f' g' h').symm := by
  calc
    (α ·₂ β) ·₂ γ
        = ((α ▷₂ g) ≫ (f' ◁₂ β)) ▷₂ h ≫ (f' ≫ g') ◁₂ γ := rfl
    _ = ((α ▷₂ g) ▷₂ h ≫ (f' ◁₂ β) ▷₂ h) ≫
          (eqToHom (Category.assoc f' g' h) ≫ f' ◁₂ (g' ◁₂ γ) ≫
            eqToHom (Category.assoc f' g' h').symm) := by
          rw [Sesquicategory.comp_whiskerRight, Sesquicategory.comp_whiskerLeft]
    _ = (α ▷₂ g) ▷₂ h ≫
          (eqToHom (Category.assoc f' g h) ≫ f' ◁₂ (β ▷₂ h) ≫
            eqToHom (Category.assoc f' g' h).symm) ≫
          eqToHom (Category.assoc f' g' h) ≫ f' ◁₂ (g' ◁₂ γ) ≫
            eqToHom (Category.assoc f' g' h').symm := by
          rw [Sesquicategory.whisker_assoc]
          simp only [Category.assoc]
    _ = (α ▷₂ g) ▷₂ h ≫ eqToHom (Category.assoc f' g h) ≫
          (f' ◁₂ (β ▷₂ h) ≫ f' ◁₂ (g' ◁₂ γ)) ≫
          eqToHom (Category.assoc f' g' h').symm := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = eqToHom (Category.assoc f g h) ≫
          (α ▷₂ (g ≫ h) ≫ f' ◁₂ ((β ▷₂ h) ≫ (g' ◁₂ γ))) ≫
          eqToHom (Category.assoc f' g' h').symm := by
          rw [← Sesquicategory.whiskerLeft_comp, Sesquicategory.whiskerRight_comp]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = eqToHom (Category.assoc f g h) ≫ (α ·₂ (β ·₂ γ)) ≫
          eqToHom (Category.assoc f' g' h').symm := by
          simp only [hComp₂_def, Category.assoc]

/-- Middle-four exchange law for $2$-cells:
`(α ≫ γ) ·₂ (β ≫ δ) = (α ·₂ β) ≫ (γ ·₂ δ)`. -/
lemma middle_four_exchange {A B D : C} {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ D}
    (α : f ⟶ f') (γ : f' ⟶ f'') (β : g ⟶ g') (δ : g' ⟶ g'') :
    (α ≫ γ) ·₂ (β ≫ δ) = (α ·₂ β) ≫ (γ ·₂ δ) := by
  simp only [hComp₂_def, Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerLeft_comp,
    Category.assoc]
  rw [← Category.assoc (γ ▷₂ g), whisker_exchange γ β, Category.assoc]

end HorizontalComposition

section BicategoryBridge

private lemma toBicategory_pentagon {C : Type u} [TwoCategory.{w, v} C]
    {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (eqToHom (Category.assoc f g h)) ▷₂ i ≫
        eqToHom (Category.assoc f (g ≫ h) i) ≫
        f ◁₂ (eqToHom (Category.assoc g h i)) =
      eqToHom (Category.assoc (f ≫ g) h i) ≫ eqToHom (Category.assoc f g (h ≫ i)) := by
  rw [Sesquicategory.whiskerRight_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
    eqToHom_trans, eqToHom_trans, eqToHom_trans]

private lemma toBicategory_triangle {C : Type u} [TwoCategory.{w, v} C]
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom (Category.assoc f (𝟙 b) g) ≫ f ◁₂ eqToHom (Category.id_comp g) =
      (eqToHom (Category.comp_id f)) ▷₂ g := by
  rw [Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom, eqToHom_trans]

private lemma bicat_id_whiskerLeft_aux {C : Type u} [TwoCategory.{w, v} C]
    {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    (𝟙 a) ◁₂ η = (eqToIso (Category.id_comp f)).hom ≫ η ≫
      (eqToIso (Category.id_comp g)).inv := by
  simp

private lemma bicat_comp_whiskerLeft_aux {C : Type u} [TwoCategory.{w, v} C]
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    (f ≫ g) ◁₂ η = (eqToIso (Category.assoc f g h)).hom ≫ f ◁₂ (g ◁₂ η) ≫
      (eqToIso (Category.assoc f g h')).inv := by
  simp

private lemma bicat_whiskerRight_id_aux {C : Type u} [TwoCategory.{w, v} C]
    {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷₂ (𝟙 b) = (eqToIso (Category.comp_id f)).hom ≫ η ≫
      (eqToIso (Category.comp_id g)).inv := by
  simp

private lemma bicat_whiskerRight_comp_aux {C : Type u} [TwoCategory.{w, v} C]
    {a b c d : C} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷₂ (g ≫ h) = (eqToIso (Category.assoc f g h)).inv ≫ (η ▷₂ g) ▷₂ h ≫
      (eqToIso (Category.assoc f' g h)).hom := by
  simp

private lemma bicat_whisker_assoc_aux {C : Type u} [TwoCategory.{w, v} C]
    {a b c d : C} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    (f ◁₂ η) ▷₂ h = (eqToIso (Category.assoc f g h)).hom ≫ f ◁₂ (η ▷₂ h) ≫
      (eqToIso (Category.assoc f g' h)).inv := by
  simp

/-- Every `TwoCategory` induces a strict `Bicategory` on the same $0$-, $1$-, and $2$-cells. -/
@[instance_reducible]
def toBicategory (C : Type u) [TwoCategory.{w, v} C] : Bicategory.{w, v} C where
  toCategoryStruct := Category.toCategoryStruct
  homCategory A B := Sesquicategory.homCategory A B
  whiskerLeft := @fun {_ _ _} f {_ _} β => f ◁₂ β
  whiskerRight := @fun {_ _ _ _ _} α g => α ▷₂ g
  associator := @fun {_ _ _ _} f g h => eqToIso (Category.assoc f g h)
  leftUnitor := @fun {_ _} f => eqToIso (Category.id_comp f)
  rightUnitor := @fun {_ _} f => eqToIso (Category.comp_id f)
  whiskerLeft_id := @fun {_ _ _} f g => Sesquicategory.whiskerLeft_id f g
  whiskerLeft_comp := @fun {_ _ _} f {_ _ _} η θ => Sesquicategory.whiskerLeft_comp f η θ
  id_whiskerLeft := @fun {_ _ _ _} η => by exact bicat_id_whiskerLeft_aux η
  comp_whiskerLeft := @fun {_ _ _ _} f g {_ _} η => by exact bicat_comp_whiskerLeft_aux f g η
  id_whiskerRight := @fun {_ _ _} f g => Sesquicategory.id_whiskerRight f g
  comp_whiskerRight := @fun {_ _ _ _ _ _} η θ i => Sesquicategory.comp_whiskerRight η θ i
  whiskerRight_id := @fun {_ _ _ _} η => by exact bicat_whiskerRight_id_aux η
  whiskerRight_comp := @fun {_ _ _ _ _ _} η g h => by exact bicat_whiskerRight_comp_aux η g h
  whisker_assoc := @fun {_ _ _ _} f {_ _} η h => by exact bicat_whisker_assoc_aux f η h
  whisker_exchange := @fun {_ _ _ _ _ _ _} η θ => (whisker_exchange η θ).symm
  pentagon := @fun {_ _ _ _ _} f g h i => by exact toBicategory_pentagon f g h i
  triangle := @fun {_ _ _} f g => by exact toBicategory_triangle f g

/-- The `Bicategory` induced by a `TwoCategory` is `Bicategory.Strict`. -/
lemma instStrictToBicategory (C : Type u) [TwoCategory.{w, v} C] :
    @Bicategory.Strict C (toBicategory C) :=
  @Bicategory.Strict.mk C (toBicategory C)
    (fun {_ _} f => Category.id_comp f)
    (fun {_ _} f => Category.comp_id f)
    (fun {_ _ _ _} f g h => Category.assoc f g h)
    (fun {_ _} _ => rfl)
    (fun {_ _} _ => rfl)
    (fun {_ _ _ _} _ _ _ => rfl)

private lemma ofStrictBicategory_id_whiskerLeft {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B]
    {a b : B} {f f' : a ⟶ b} (α : f ⟶ f') :
    Bicategory.whiskerLeft (𝟙 a) α =
      eqToHom (Bicategory.Strict.id_comp f) ≫ α ≫
        eqToHom (Bicategory.Strict.id_comp f').symm := by
  rw [Bicategory.id_whiskerLeft]
  simp [Bicategory.Strict.leftUnitor_eqToIso]

private lemma ofStrictBicategory_whiskerRight_id {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B]
    {a b : B} {f f' : a ⟶ b} (α : f ⟶ f') :
    Bicategory.whiskerRight α (𝟙 b) =
      eqToHom (Bicategory.Strict.comp_id f) ≫ α ≫
        eqToHom (Bicategory.Strict.comp_id f').symm := by
  rw [Bicategory.whiskerRight_id]
  simp [Bicategory.Strict.rightUnitor_eqToIso]

private lemma ofStrictBicategory_comp_whiskerLeft {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B]
    {a b d e : B} (f : a ⟶ b) (g : b ⟶ d) {h h' : d ⟶ e} (γ : h ⟶ h') :
    Bicategory.whiskerLeft (f ≫ g) γ =
      eqToHom (Bicategory.Strict.assoc f g h) ≫
        Bicategory.whiskerLeft f (Bicategory.whiskerLeft g γ) ≫
          eqToHom (Bicategory.Strict.assoc f g h').symm := by
  rw [Bicategory.comp_whiskerLeft]
  simp [Bicategory.Strict.associator_eqToIso]

private lemma ofStrictBicategory_whiskerRight_comp {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B]
    {a b d e : B} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ d) (h : d ⟶ e) :
    Bicategory.whiskerRight α (g ≫ h) =
      eqToHom (Bicategory.Strict.assoc f g h).symm ≫
        Bicategory.whiskerRight (Bicategory.whiskerRight α g) h ≫
          eqToHom (Bicategory.Strict.assoc f' g h) := by
  rw [Bicategory.whiskerRight_comp]
  simp [Bicategory.Strict.associator_eqToIso]

private lemma ofStrictBicategory_whisker_assoc {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B]
    {a b d e : B} (f : a ⟶ b) {g g' : b ⟶ d} (β : g ⟶ g') (h : d ⟶ e) :
    Bicategory.whiskerRight (Bicategory.whiskerLeft f β) h =
      eqToHom (Bicategory.Strict.assoc f g h) ≫
        Bicategory.whiskerLeft f (Bicategory.whiskerRight β h) ≫
          eqToHom (Bicategory.Strict.assoc f g' h).symm := by
  rw [Bicategory.whisker_assoc]
  simp [Bicategory.Strict.associator_eqToIso]

private lemma ofStrictBicategory_whisker_exchange {B : Type u} [Bicategory.{w, v} B]
    {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    Bicategory.whiskerRight α g ≫ Bicategory.whiskerLeft f' β =
      Bicategory.whiskerLeft f β ≫ Bicategory.whiskerRight α g' :=
  (Bicategory.whisker_exchange α β).symm

/-- Every `Bicategory.Strict` bicategory induces a `TwoCategory`. -/
@[instance_reducible]
def ofStrictBicategory (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] :
    TwoCategory.{w, v} B where
  toCategory := StrictBicategory.category B
  homCategory A B := Bicategory.homCategory A B
  whiskerLeft := @fun {_ _ _} f {_ _} β => Bicategory.whiskerLeft f β
  whiskerRight := @fun {_ _ _ _ _} α g => Bicategory.whiskerRight α g
  whiskerLeft_id := @fun {_ _ _} f g => Bicategory.whiskerLeft_id f g
  whiskerLeft_comp := @fun {_ _ _} f {_ _ _} β γ => Bicategory.whiskerLeft_comp f β γ
  id_whiskerRight := @fun {_ _ _} f g => Bicategory.id_whiskerRight f g
  comp_whiskerRight := @fun {_ _ _ _ _ _} α β g => Bicategory.comp_whiskerRight α β g
  id_whiskerLeft := @fun {_ _ _ _} α => by exact ofStrictBicategory_id_whiskerLeft α
  whiskerRight_id := @fun {_ _ _ _} α => by exact ofStrictBicategory_whiskerRight_id α
  comp_whiskerLeft := @fun {_ _ _ _} f g {_ _} γ => by
    exact ofStrictBicategory_comp_whiskerLeft f g γ
  whiskerRight_comp := @fun {_ _ _ _ _ _} α g h => by
    exact ofStrictBicategory_whiskerRight_comp α g h
  whisker_assoc := @fun {_ _ _ _} f {_ _} β h => by exact ofStrictBicategory_whisker_assoc f β h
  whisker_exchange := @fun {_ _ _ _ _ _ _} α β => by exact ofStrictBicategory_whisker_exchange α β

/-- Canonical `TwoCategory` structure on `Cat.{v, u}`. -/
@[instance_reducible]
def cat : TwoCategory.{max u v, max u v} Cat.{v, u} :=
  ofStrictBicategory Cat.{v, u}

end BicategoryBridge


end TwoCategory

namespace Sesquicategory

/-- A concrete one-object, one-arrow sesquicategory whose $2$-cell monoid is the non-commutative
$3$-element monoid `{id, left, right}` (with `left * x = left` and `right * x = right`), witnessing
that sesquicategories strictly generalize $2$-categories. -/
inductive NonInterchangeSesqui : Type
  | pt : NonInterchangeSesqui
  deriving DecidableEq

/-- The three $2$-cells of `NonInterchangeSesqui`. -/
inductive NonInterchangeCell : Type
  | id : NonInterchangeCell
  | left : NonInterchangeCell
  | right : NonInterchangeCell
  deriving DecidableEq

namespace NonInterchangeCell

/-- Non-commutative associative composition on `NonInterchangeCell` with two-sided unit `id`
and left-absorbing elements `left`, `right`. -/
def comp : NonInterchangeCell → NonInterchangeCell → NonInterchangeCell
  | .id, x => x
  | .left, _ => .left
  | .right, _ => .right

@[simp] lemma id_comp (x : NonInterchangeCell) : comp .id x = x := rfl

@[simp] lemma comp_id : ∀ x : NonInterchangeCell, comp x .id = x
  | .id => rfl
  | .left => rfl
  | .right => rfl

@[simp] lemma comp_assoc : ∀ x y z : NonInterchangeCell,
    comp (comp x y) z = comp x (comp y z)
  | .id, _, _ => rfl
  | .left, _, _ => rfl
  | .right, _, _ => rfl

end NonInterchangeCell

/-- Category structure on `NonInterchangeSesqui` with unique $1$-cell `PUnit.unit`. -/
instance instCategoryNonInterchangeSesqui : Category.{0} NonInterchangeSesqui where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Vertical category structure on `NonInterchangeSesqui` $1$-cells using `NonInterchangeCell`. -/
instance instCategoryNonInterchangeHom (A B : NonInterchangeSesqui) :
    Category.{0} (A ⟶ B) where
  Hom _ _ := NonInterchangeCell
  id _ := NonInterchangeCell.id
  comp := NonInterchangeCell.comp
  id_comp := NonInterchangeCell.id_comp
  comp_id := NonInterchangeCell.comp_id
  assoc := NonInterchangeCell.comp_assoc

/-- `Sesquicategory` instance on `NonInterchangeSesqui` with trivial whiskerings. -/
instance instSesquicategoryNonInterchangeSesqui : Sesquicategory.{0, 0} NonInterchangeSesqui where
  homCategory := instCategoryNonInterchangeHom
  whiskerLeft _ _ _ β := β
  whiskerRight α _ := α
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight := by intros; rfl
  id_whiskerLeft _ := by simp
  whiskerRight_id _ := by simp
  comp_whiskerLeft _ _ _ := by simp
  whiskerRight_comp _ _ _ := by simp
  whisker_assoc _ _ _ := by simp

/-- In `NonInterchangeSesqui`, the interchange equation fails for `left` and `right`. -/
theorem not_interchange_nonInterchangeSesqui :
    let u : NonInterchangeSesqui.pt ⟶ NonInterchangeSesqui.pt := PUnit.unit
    ((NonInterchangeCell.left : u ⟶ u) ▷₂ u) ≫ (u ◁₂ NonInterchangeCell.right) ≠
      (u ◁₂ NonInterchangeCell.right) ≫ ((NonInterchangeCell.left : u ⟶ u) ▷₂ u) := by
  intro u h
  cases h

/-- `NonInterchangeSesqui` does not admit any `TwoCategory` structure extending its
`Sesquicategory` instance, because `left ≫ right = left ≠ right = right ≫ left`. -/
theorem not_twoCategory_nonInterchangeSesqui :
    ¬ ∃ (h : TwoCategory.{0, 0} NonInterchangeSesqui),
      h.toSesquicategory = instSesquicategoryNonInterchangeSesqui := by
  rintro ⟨h, hh⟩
  let u : NonInterchangeSesqui.pt ⟶ NonInterchangeSesqui.pt := PUnit.unit
  have hex := @TwoCategory.whisker_exchange _ h .pt .pt .pt
  cases h with
  | mk _ =>
    dsimp at hh
    subst hh
    have h1 := hex (f := u) (f' := u) (g := u) (g' := u)
      NonInterchangeCell.left NonInterchangeCell.right
    exact not_interchange_nonInterchangeSesqui h1

end Sesquicategory

end CategoryTheory
