module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray

/-!
# Strict $2$-Natural Transformations and the Strict $3$-Category of Small $2$-Categories

Formalizes strict $2$-natural transformations (`CategoryTheory.StrictTwoTrans`) between strict
$2$-functors and the canonical `TwoCategory` and `StrictThreeCategory` structures on small strict
$2$-categories (`CategoryTheory.TwoCatStrict`):

1. **Strict $2$-natural transformations (`StrictTwoTrans`)**: component $1$-cells `app A` satisfying
   strict naturality `F.map f ≫ app B = app A ≫ G.map f` on $1$-cells and $2$-cell naturality modulo
   `eqToHom`, together with faithful embedding (`toOplax`) into `OplaxTwoTrans`, vertical
   composition (`vcomp`), and strict $2$-functor whiskerings (`whiskerLeft`, `whiskerRight`).
2. **Modification operations and strict interchanger (`StrictTwoTrans.hComp₃`, `modWhiskerLeft`,
   `modWhiskerRight`, `interchange`)**: transported modification operations whose interchanger
   reduces componentwise to `eqToHom (β.nat_eq (α.app A))`.
3. **The strict $3$-category `TwoCatStrict.{u}`**: wrapper around `TwoCat.{u}` (with wrapped
   $1$-cells `TwoCatStrict.Hom` avoiding hom-category instance diamonds with `OplaxTwoTrans`)
   carrying canonical `Sesquicategory`, `TwoCategory`, `BoxCategory`, `OplaxGrayCategory`, and
   `StrictThreeCategory` instances, plus separation showing `StrictTwoTrans.toOplax` is not
   surjective (`sepBeta` fails strict naturality).

## Main declarations

- `CategoryTheory.StrictTwoTrans`, `CategoryTheory.StrictTwoTrans.toOplax`,
  `CategoryTheory.StrictTwoTrans.id`, `CategoryTheory.StrictTwoTrans.vcomp`,
  `CategoryTheory.StrictTwoTrans.whiskerLeft`, `CategoryTheory.StrictTwoTrans.whiskerRight`,
  `CategoryTheory.StrictTwoTrans.hComp₃`, `CategoryTheory.StrictTwoTrans.modWhiskerLeft`,
  `CategoryTheory.StrictTwoTrans.modWhiskerRight`, `CategoryTheory.StrictTwoTrans.interchange`.
- `CategoryTheory.StrictTwoTrans.instCategoryStrictTwoTrans`,
  `CategoryTheory.instCategoryTwoFunctorStrict`.
- `CategoryTheory.TwoCatStrict`, `CategoryTheory.TwoCatStrict.Hom`,
  `CategoryTheory.TwoCatStrict.instSesquicategoryTwoCatStrict`,
  `CategoryTheory.TwoCatStrict.instTwoCategoryTwoCatStrict`,
  `CategoryTheory.TwoCatStrict.instBoxCategoryTwoCatStrict`,
  `CategoryTheory.TwoCatStrict.instOplaxGrayCategoryTwoCatStrict`,
  `CategoryTheory.TwoCatStrict.instStrictThreeCategoryTwoCatStrict`.
- `CategoryTheory.StrictTwoTrans.not_surjective_toOplax`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory BoxCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

section EqToHomHelpers

private def IsEqToHom {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ _ : X = Y, HEq f (𝟙 X)

private lemma isEqToHom_id {C : Type*} [Category C] (X : C) : IsEqToHom (𝟙 X) := ⟨rfl, HEq.rfl⟩

private lemma isEqToHom_eqToHom {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    IsEqToHom (eqToHom h) := ⟨h, by cases h; rfl⟩

private lemma isEqToHom_comp {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEqToHom f) (hg : IsEqToHom g) : IsEqToHom (f ≫ g) := by
  rcases hf with ⟨rfl, hf⟩; rcases hg with ⟨rfl, hg⟩
  exact ⟨rfl, by rw [eq_of_heq hf, eq_of_heq hg, Category.id_comp]⟩

private lemma isEqToHom_whiskerLeft {C : Type*} [Sesquicategory C]
    {A B D : C} (f : A ⟶ B) {g g' : B ⟶ D} {α : g ⟶ g'} (hα : IsEqToHom α) :
    IsEqToHom (f ◁₂ α) := by
  rcases hα with ⟨rfl, hα⟩; rw [eq_of_heq hα, Sesquicategory.whiskerLeft_id]; exact isEqToHom_id _

private lemma isEqToHom_whiskerRight {C : Type*} [Sesquicategory C]
    {A B D : C} {f f' : A ⟶ B} {α : f ⟶ f'} (hα : IsEqToHom α) (g : B ⟶ D) :
    IsEqToHom (α ▷₂ g) := by
  rcases hα with ⟨rfl, hα⟩; rw [eq_of_heq hα, Sesquicategory.id_whiskerRight]; exact isEqToHom_id _

private lemma isEqToHom_hComp₂ {C : Type*} [TwoCategory C]
    {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} {α : f ⟶ f'} {β : g ⟶ g'}
    (hα : IsEqToHom α) (hβ : IsEqToHom β) : IsEqToHom (α ·₂ β) := by
  rw [TwoCategory.hComp₂_def]
  exact isEqToHom_comp (isEqToHom_whiskerRight hα g) (isEqToHom_whiskerLeft f' hβ)

private lemma isEqToHom_map₂ {C : Type*} [TwoCategory C] {D : Type*} [TwoCategory D]
    (H : TwoFunctor C D) {A B : C} {f f' : A ⟶ B} {α : f ⟶ f'} (hα : IsEqToHom α) :
    IsEqToHom (H.map₂ α) := by
  rcases hα with ⟨rfl, hα⟩; rw [eq_of_heq hα, H.map₂_id]; exact isEqToHom_id _

private lemma eq_of_isEqToHom {C : Type*} [Category C] {X Y : C}
    {f g : X ⟶ Y} (hf : IsEqToHom f) (hg : IsEqToHom g) : f = g := by
  rcases hf with ⟨_, hf⟩; rcases hg with ⟨_, hg⟩; exact eq_of_heq (hf.trans hg.symm)

private lemma eqToHom_conj_rfl_id {C : Type*} [Category C] {X Y : C}
    (h₁ : X = X) (h₂ : Y = Y) (f : X ⟶ Y) : eqToHom h₁ ≫ f ≫ eqToHom h₂ = f := by simp

private lemma hComp₂_id_id_conj {C : Type*} [TwoCategory C] {X Y : C} {f f' : X ⟶ Y}
    {h₁ : f = 𝟙 X ≫ (f ≫ 𝟙 Y)} {h₂ : 𝟙 X ≫ (f' ≫ 𝟙 Y) = f'} (γ : f ⟶ f') :
    γ = eqToHom h₁ ≫ ((𝟙 (𝟙 X)) ·₂ (γ ·₂ (𝟙 (𝟙 Y)))) ≫ eqToHom h₂ := by
  rw [TwoCategory.hComp₂_id_right, TwoCategory.hComp₂_id_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.id_comp]

private lemma hComp₂_id_right_comp {C : Type*} [TwoCategory C] {X Y Z : C}
    {f f' : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (φ : f ⟶ f') (ψ : f' ≫ g ⟶ k) :
    (φ ·₂ 𝟙 g) ≫ ψ = (φ ▷₂ g) ≫ ψ := by simp

private lemma comp_id_hComp₂ {C : Type*} [TwoCategory C] {X Y Z : C}
    {h : X ⟶ Z} {f : X ⟶ Y} {g g' : Y ⟶ Z} (ψ : h ⟶ f ≫ g) (φ : g ⟶ g') :
    ψ ≫ (𝟙 f ·₂ φ) = ψ ≫ (f ◁₂ φ) := by simp

private lemma id_hComp₂_comp {C : Type*} [TwoCategory C] {X Y Z : C}
    {f : X ⟶ Y} {g g' : Y ⟶ Z} {k : X ⟶ Z} (φ : g ⟶ g') (ψ : f ≫ g' ⟶ k) :
    (𝟙 f ·₂ φ) ≫ ψ = (f ◁₂ φ) ≫ ψ := by simp

private lemma comp_hComp₂_id {C : Type*} [TwoCategory C] {X Y Z : C}
    {h : X ⟶ Z} {f f' : X ⟶ Y} {g : Y ⟶ Z} (ψ : h ⟶ f ≫ g) (φ : f ⟶ f') :
    ψ ≫ (φ ·₂ 𝟙 g) = ψ ≫ (φ ▷₂ g) := by simp

end EqToHomHelpers

/-! ## Strict 2-natural transformations -/

section StrictSection

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]

/-- A **strict $2$-natural transformation** `α : F ⟶ G` between strict $2$-functors consists of
$1$-cells `α.app A : F.obj A ⟶ G.obj A` with strict equality `F.map f ≫ α.app B = α.app A ≫ G.map f`
and naturality with respect to $2$-cells modulo `eqToHom`. -/
structure StrictTwoTrans (F G : TwoFunctor C D) where
  /-- Component $1$-cell at each $0$-cell `A : C`. -/
  app (A : C) : F.obj A ⟶ G.obj A
  /-- Strict naturality equality at each $1$-cell `f : A ⟶ B`. -/
  nat_eq {A B : C} (f : A ⟶ B) : F.map f ≫ app B = app A ≫ G.map f := by cat_disch
  /-- Naturality with respect to $2$-cells `φ : f ⟶ f'`. -/
  nat_naturality {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    (F.map₂ φ ▷₂ app B) ≫ eqToHom (nat_eq f') =
      eqToHom (nat_eq f) ≫ (app A ◁₂ G.map₂ φ) := by cat_disch

namespace StrictTwoTrans

/-- Pointwise extensionality for `StrictTwoTrans`. -/
@[ext (iff := false)]
lemma ext {F G : TwoFunctor C D} {α β : StrictTwoTrans F G}
    (happ : ∀ A : C, α.app A = β.app A) : α = β := by
  have hfun : α.app = β.app := funext happ
  cases α with | mk aapp _ _ =>
  cases β with | mk bapp _ _ =>
  dsimp at hfun
  subst hfun
  rfl

/-- Embed a `StrictTwoTrans` into an `OplaxTwoTrans` with `nat f = eqToHom (nat_eq f)`. -/
def toOplax {F G : TwoFunctor C D} (α : StrictTwoTrans F G) : OplaxTwoTrans F G where
  app := α.app
  nat f := eqToHom (α.nat_eq f)
  nat_id _ := by simp
  nat_comp _ _ := by
    simp only [Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      eqToHom_trans]
  nat_naturality φ := α.nat_naturality φ

@[simp] lemma toOplax_app {F G : TwoFunctor C D} (α : StrictTwoTrans F G) (A : C) :
    α.toOplax.app A = α.app A := rfl

@[simp] lemma toOplax_nat {F G : TwoFunctor C D} (α : StrictTwoTrans F G) {A B : C} (f : A ⟶ B) :
    α.toOplax.nat f = eqToHom (α.nat_eq f) := rfl

/-- Embedding `StrictTwoTrans` into `OplaxTwoTrans` is injective. -/
lemma toOplax_injective {F G : TwoFunctor C D} :
    Function.Injective (@StrictTwoTrans.toOplax _ _ _ _ F G) := by
  intro α β h
  exact ext (fun A => congrArg (fun γ : OplaxTwoTrans F G => γ.app A) h)

variable (F : TwoFunctor C D) in
/-- Identity strict $2$-natural transformation on `F`. -/
def id : StrictTwoTrans F F where
  app A := 𝟙 (F.obj A)
  nat_eq f := by rw [Category.comp_id, Category.id_comp]
  nat_naturality φ := by
    simp only [Sesquicategory.whiskerRight_id, Sesquicategory.id_whiskerLeft,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Vertical composition of strict $2$-natural transformations. -/
def vcomp {F G H : TwoFunctor C D} (α : StrictTwoTrans F G) (β : StrictTwoTrans G H) :
    StrictTwoTrans F H where
  app A := α.app A ≫ β.app A
  nat_eq {A B} f := by
    rw [← Category.assoc, α.nat_eq f, Category.assoc, β.nat_eq f, Category.assoc]
  nat_naturality {A B} f f' φ := by
    calc
      (F.map₂ φ ▷₂ (α.app B ≫ β.app B)) ≫ eqToHom (by rw [← Category.assoc, α.nat_eq f',
          Category.assoc, β.nat_eq f', Category.assoc])
          = (eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫
              ((F.map₂ φ ▷₂ α.app B) ▷₂ β.app B) ≫
              eqToHom (Category.assoc (F.map f') (α.app B) (β.app B))) ≫
              eqToHom (by rw [← Category.assoc, α.nat_eq f', Category.assoc, β.nat_eq f',
                Category.assoc]) := by
            rw [Sesquicategory.whiskerRight_comp]
      _ = eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫
              (((F.map₂ φ ▷₂ α.app B) ≫ eqToHom (α.nat_eq f')) ▷₂ β.app B) ≫
              eqToHom (by rw [Category.assoc, β.nat_eq f', Category.assoc]) := by
            rw [Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerRight_eqToHom]
            simp only [Category.assoc, eqToHom_trans]
      _ = eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫
              ((eqToHom (α.nat_eq f) ≫ (α.app A ◁₂ G.map₂ φ)) ▷₂ β.app B) ≫
              eqToHom (by rw [Category.assoc, β.nat_eq f', Category.assoc]) := by
            rw [α.nat_naturality φ]
      _ = eqToHom (by rw [← Category.assoc, α.nat_eq f, Category.assoc]) ≫
              (α.app A ◁₂ ((G.map₂ φ ▷₂ β.app B) ≫ eqToHom (β.nat_eq f'))) ≫
              eqToHom (Category.assoc (α.app A) (β.app A) (H.map f')).symm := by
            rw [Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerRight_eqToHom,
              Sesquicategory.whiskerLeft_comp, Sesquicategory.whiskerLeft_eqToHom]
            simp only [Category.assoc, Sesquicategory.whisker_assoc_assoc, eqToHom_trans_assoc,
              eqToHom_trans]
      _ = eqToHom (by rw [← Category.assoc, α.nat_eq f, Category.assoc]) ≫
              (α.app A ◁₂ (eqToHom (β.nat_eq f) ≫ (β.app A ◁₂ H.map₂ φ))) ≫
              eqToHom (Category.assoc (α.app A) (β.app A) (H.map f')).symm := by
            rw [β.nat_naturality φ]
      _ = _ := by
            rw [Sesquicategory.whiskerLeft_comp, Sesquicategory.whiskerLeft_eqToHom,
              Sesquicategory.comp_whiskerLeft]
            simp only [Category.assoc, eqToHom_trans_assoc]

/-- Left whiskering of a strict $2$-natural transformation by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E} (β : StrictTwoTrans G G') :
    StrictTwoTrans (F.comp G) (F.comp G') where
  app A := β.app (F.obj A)
  nat_eq f := β.nat_eq (F.map f)
  nat_naturality φ := β.nat_naturality (F.map₂ φ)

/-- Right whiskering of a strict $2$-natural transformation by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} (α : StrictTwoTrans F F') (H : TwoFunctor D E) :
    StrictTwoTrans (F.comp H) (F'.comp H) where
  app A := H.map (α.app A)
  nat_eq f := by
    change H.map (F.map f) ≫ H.map (α.app _) = H.map (α.app _) ≫ H.map (F'.map f)
    rw [← H.map_comp, α.nat_eq f, H.map_comp]
  nat_naturality {A B} f f' φ := by
    change (H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B)) ≫ eqToHom _ =
      eqToHom _ ≫ (H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ))
    have hl : H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B) =
        eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (F.map₂ φ ▷₂ α.app B) ≫
          eqToHom (H.map_comp (F.map f') (α.app B)) := by
      rw [H.map₂_whiskerRight]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hr : H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ) =
        eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.app A ◁₂ F'.map₂ φ) ≫
          eqToHom (H.map_comp (α.app A) (F'.map f')) := by
      rw [H.map₂_whiskerLeft]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hp₁ : eqToHom (by rw [← H.map_comp, α.nat_eq f, H.map_comp] :
          H.map (F.map f) ≫ H.map (α.app B) = H.map (α.app A) ≫ H.map (F'.map f)) ≫
          eqToHom (H.map_comp (α.app A) (F'.map f)).symm =
        eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (eqToHom (α.nat_eq f)) :=
      eq_of_isEqToHom (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_eqToHom _))
        (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_map₂ H (isEqToHom_eqToHom _)))
    have hp₂ : eqToHom (H.map_comp (F.map f') (α.app B)) ≫
          eqToHom (by rw [← H.map_comp, α.nat_eq f', H.map_comp] :
            H.map (F.map f') ≫ H.map (α.app B) = H.map (α.app A) ≫ H.map (F'.map f')) =
        H.map₂ (eqToHom (α.nat_eq f')) ≫ eqToHom (H.map_comp (α.app A) (F'.map f')) :=
      eq_of_isEqToHom (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_eqToHom _))
        (isEqToHom_comp (isEqToHom_map₂ H (isEqToHom_eqToHom _)) (isEqToHom_eqToHom _))
    have hnat := congrArg H.map₂ (α.nat_naturality φ)
    simp only [H.map₂_comp] at hnat
    rw [hl, hr, Category.assoc, Category.assoc, hp₂,
      ← Category.assoc (H.map₂ (F.map₂ φ ▷₂ α.app B)), hnat, Category.assoc,
      ← Category.assoc (eqToHom _), ← hp₁]
    simp only [Category.assoc]

@[simp] lemma id_app (F : TwoFunctor C D) (A : C) :
    (StrictTwoTrans.id F).app A = 𝟙 (F.obj A) := rfl

@[simp] lemma vcomp_app {F G H : TwoFunctor C D}
    (α : StrictTwoTrans F G) (β : StrictTwoTrans G H) (A : C) :
    (α.vcomp β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : StrictTwoTrans G G') (A : C) :
    (StrictTwoTrans.whiskerLeft F β).app A = β.app (F.obj A) := rfl

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D}
    (α : StrictTwoTrans F F') (H : TwoFunctor D E) (A : C) :
    (StrictTwoTrans.whiskerRight α H).app A = H.map (α.app A) := rfl

@[simp] lemma toOplax_id (F : TwoFunctor C D) :
    (StrictTwoTrans.id F).toOplax = OplaxTwoTrans.id F := by
  refine OplaxTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  rw [toOplax_nat, OplaxTwoTrans.id_nat_apply]
  exact eq_of_isEqToHom (isEqToHom_eqToHom _)
    (isEqToHom_comp (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_eqToHom _)))

@[simp] lemma toOplax_vcomp {F G H : TwoFunctor C D}
    (α : StrictTwoTrans F G) (β : StrictTwoTrans G H) :
    (α.vcomp β).toOplax = α.toOplax.vcomp β.toOplax := by
  refine OplaxTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  rw [toOplax_nat, OplaxTwoTrans.vcomp_nat, toOplax_nat, toOplax_nat]
  refine eq_of_isEqToHom (isEqToHom_eqToHom _) ?_
  repeat' first | apply isEqToHom_comp | apply isEqToHom_whiskerRight |
    apply isEqToHom_whiskerLeft | exact isEqToHom_eqToHom _

@[simp] lemma toOplax_whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : StrictTwoTrans G G') :
    (StrictTwoTrans.whiskerLeft F β).toOplax = OplaxTwoTrans.whiskerLeft F β.toOplax := by
  refine OplaxTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  rw [toOplax_nat, OplaxTwoTrans.whiskerLeft_nat, toOplax_nat]
  exact eq_of_isEqToHom (isEqToHom_eqToHom _)
    (isEqToHom_comp (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_eqToHom _)))

@[simp] lemma toOplax_whiskerRight {F F' : TwoFunctor C D}
    (α : StrictTwoTrans F F') (H : TwoFunctor D E) :
    (StrictTwoTrans.whiskerRight α H).toOplax = OplaxTwoTrans.whiskerRight α.toOplax H := by
  refine OplaxTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  rw [toOplax_nat, OplaxTwoTrans.whiskerRight_nat, toOplax_nat]
  refine eq_of_isEqToHom (isEqToHom_eqToHom _) ?_
  repeat' first | apply isEqToHom_comp | apply isEqToHom_map₂ | exact isEqToHom_eqToHom _

/-- Vertical `Category` instance on `StrictTwoTrans F G` with `TwoModification` as $3$-cells. -/
@[instance_reducible]
instance instCategoryStrictTwoTrans {F G : TwoFunctor C D} : Category (StrictTwoTrans F G) where
  Hom α β := TwoModification α.toOplax β.toOplax
  id α := TwoModification.id α.toOplax
  comp Γ Δ := TwoModification.vcomp Γ Δ
  id_comp _ := by exact TwoModification.hom_ext (fun _ => Category.id_comp _)
  comp_id _ := by exact TwoModification.hom_ext (fun _ => Category.comp_id _)
  assoc _ _ _ := by exact TwoModification.hom_ext (fun _ => Category.assoc _ _ _)

@[simp] lemma id_hom_app {F G : TwoFunctor C D} (α : StrictTwoTrans F G) (A : C) :
    (𝟙 α : α ⟶ α).app A = 𝟙 (α.app A) := rfl

@[simp] lemma comp_hom_app {F G : TwoFunctor C D} {α β γ : StrictTwoTrans F G}
    (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C) :
    (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

@[simp] lemma eqToHom_hom_app {F G : TwoFunctor C D} {α β : StrictTwoTrans F G}
    (h : α = β) (A : C) :
    (eqToHom h : α ⟶ β).app A = eqToHom (congrArg (fun τ : StrictTwoTrans F G => τ.app A) h) := by
  cases h; rfl

/-- Not every oplax $2$-natural transformation comes from a strict $2$-natural transformation:
`TwoCat.sepBeta` fails strict naturality at `step : false ⟶ true` (`p ≠ q`). -/
theorem not_surjective_toOplax :
    ¬ Function.Surjective
      (@StrictTwoTrans.toOplax TwoCat.WalkArrow.{u} TwoCat.instTwoCategoryWalkArrow.{u}
        TwoCat.WalkCell.{u} TwoCat.instTwoCategoryWalkCell.{u}
        TwoCat.sepG.{u} TwoCat.sepG'.{u}) := by
  intro hsurj
  rcases hsurj TwoCat.sepBeta.{u} with ⟨β, hβ⟩
  have happ : ∀ b : TwoCat.WalkArrow.{u}, β.app b = (TwoCat.sepBeta.{u}).app b :=
    fun b => congrArg (fun τ : OplaxTwoTrans _ _ => τ.app b) hβ
  have hstep := β.nat_eq (⟨.step⟩ : (⟨⟨false⟩⟩ : TwoCat.WalkArrow.{u}) ⟶ ⟨⟨true⟩⟩)
  rw [happ, happ] at hstep
  have hdown := congrArg ULift.down hstep
  change TwoCat.WalkCell1.p = TwoCat.WalkCell1.q at hdown
  cases hdown

end StrictTwoTrans

/-- Non-global `Category` on `TwoFunctor C D` with strict $2$-natural transformations
as $2$-cells. -/
@[instance_reducible]
def instCategoryTwoFunctorStrict : Category (TwoFunctor C D) where
  Hom F G := StrictTwoTrans F G
  id F := StrictTwoTrans.id F
  comp α β := α.vcomp β
  id_comp _ := by exact StrictTwoTrans.ext (fun _ => Category.id_comp _)
  comp_id _ := by exact StrictTwoTrans.ext (fun _ => Category.comp_id _)
  assoc _ _ _ := by exact StrictTwoTrans.ext (fun _ => Category.assoc _ _ _)

/-- Horizontal composition of modifications between strict $2$-natural transformations. -/
def StrictTwoTrans.hComp₃ {F G H : TwoFunctor C D}
    {α α' : StrictTwoTrans F G} {β β' : StrictTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') : α.vcomp β ⟶ α'.vcomp β' :=
  TwoModification.vcomp (eqToHom (StrictTwoTrans.toOplax_vcomp α β))
    (TwoModification.vcomp (TwoModification.hComp₃ Γ Δ)
      (eqToHom (StrictTwoTrans.toOplax_vcomp α' β').symm))

/-- Left whiskering of a modification between strict $2$-natural transformations. -/
def StrictTwoTrans.modWhiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : StrictTwoTrans G G'} (Φ : β ⟶ β') :
    StrictTwoTrans.whiskerLeft F β ⟶ StrictTwoTrans.whiskerLeft F β' :=
  TwoModification.vcomp (eqToHom (StrictTwoTrans.toOplax_whiskerLeft F β))
    (TwoModification.vcomp (TwoModification.whiskerLeft F Φ)
      (eqToHom (StrictTwoTrans.toOplax_whiskerLeft F β').symm))

/-- Right whiskering of a modification between strict $2$-natural transformations. -/
def StrictTwoTrans.modWhiskerRight {F F' : TwoFunctor C D}
    {α α' : StrictTwoTrans F F'} (Γ : α ⟶ α') (H : TwoFunctor D E) :
    StrictTwoTrans.whiskerRight α H ⟶ StrictTwoTrans.whiskerRight α' H :=
  TwoModification.vcomp (eqToHom (StrictTwoTrans.toOplax_whiskerRight α H))
    (TwoModification.vcomp (TwoModification.whiskerRight Γ H)
      (eqToHom (StrictTwoTrans.toOplax_whiskerRight α' H).symm))

/-- Canonical interchanger modification between strict $2$-natural transformations, with
`(interchange α β).app A = eqToHom (β.nat_eq (α.app A))` definitionally (`rfl`). -/
def StrictTwoTrans.interchange {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : StrictTwoTrans F F') (β : StrictTwoTrans G G') :
    (StrictTwoTrans.whiskerRight α G).vcomp (StrictTwoTrans.whiskerLeft F' β) ⟶
      (StrictTwoTrans.whiskerLeft F β).vcomp (StrictTwoTrans.whiskerRight α G') where
  app A := eqToHom (β.nat_eq (α.app A))
  nat _ := by
    simp only [StrictTwoTrans.toOplax_nat]
    exact eq_of_isEqToHom
      (isEqToHom_comp (isEqToHom_whiskerLeft _ (isEqToHom_eqToHom _)) (isEqToHom_eqToHom _))
      (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_whiskerRight (isEqToHom_eqToHom _) _))

@[simp] lemma StrictTwoTrans.hComp₃_app {F G H : TwoFunctor C D}
    {α α' : StrictTwoTrans F G} {β β' : StrictTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C) :
    (StrictTwoTrans.hComp₃ Γ Δ).app A = Γ.app A ·₂ Δ.app A := by
  change (TwoModification.vcomp _ (TwoModification.vcomp _ _)).app A = _
  simp only [TwoModification.vcomp_app, TwoModification.eqToHom_app, TwoModification.hComp₃_app]
  exact eqToHom_conj_rfl_id _ _ _

@[simp] lemma StrictTwoTrans.modWhiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : StrictTwoTrans G G'} (Φ : β ⟶ β') (A : C) :
    (StrictTwoTrans.modWhiskerLeft F Φ).app A = Φ.app (F.obj A) := by
  change (TwoModification.vcomp _ (TwoModification.vcomp _ _)).app A = _
  simp only [TwoModification.vcomp_app, TwoModification.eqToHom_app,
    TwoModification.whiskerLeft_app]
  exact eqToHom_conj_rfl_id _ _ _

@[simp] lemma StrictTwoTrans.modWhiskerRight_app {F F' : TwoFunctor C D}
    {α α' : StrictTwoTrans F F'} (Γ : α ⟶ α') (H : TwoFunctor D E) (A : C) :
    (StrictTwoTrans.modWhiskerRight Γ H).app A = H.map₂ (Γ.app A) := by
  change (TwoModification.vcomp _ (TwoModification.vcomp _ _)).app A = _
  simp only [TwoModification.vcomp_app, TwoModification.eqToHom_app,
    TwoModification.whiskerRight_app]
  exact eqToHom_conj_rfl_id _ _ _

@[simp] lemma StrictTwoTrans.interchange_app {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : StrictTwoTrans F F') (β : StrictTwoTrans G G') (A : C) :
    (StrictTwoTrans.interchange α β).app A = eqToHom (β.nat_eq (α.app A)) := rfl

@[simp] lemma StrictTwoTrans.whiskerLeft_vcomp (F : TwoFunctor C D) {G G' G'' : TwoFunctor D E}
    (β : StrictTwoTrans G G') (γ : StrictTwoTrans G' G'') :
    StrictTwoTrans.whiskerLeft F (β.vcomp γ) =
      (StrictTwoTrans.whiskerLeft F β).vcomp (StrictTwoTrans.whiskerLeft F γ) :=
  StrictTwoTrans.ext (fun _ => rfl)

end StrictSection

/-! ## The strict 3-category TwoCatStrict -/

/-- Wrapper around `TwoCat.{u}` carrying the canonical `TwoCategory` and `StrictThreeCategory`
structures with strict $2$-natural transformations as $2$-cells and modifications as $3$-cells. -/
structure TwoCatStrict : Type (u + 1) where
  /-- Underlying small strict $2$-category. -/
  toTwoCat : TwoCat.{u}

namespace TwoCatStrict

/-- Construct a bundled `TwoCatStrict` from a type equipped with `TwoCategory.{u, u}`. -/
def of (C : Type u) [TwoCategory.{u, u} C] : TwoCatStrict.{u} := ⟨TwoCat.of C⟩

@[simp] lemma of_toTwoCat (C : Type u) [TwoCategory.{u, u} C] :
    (of C).toTwoCat = TwoCat.of C := rfl

/-- $1$-cells of `TwoCatStrict`: strict $2$-functors between the underlying small $2$-categories,
wrapped so `Category (C ⟶ D)` does not collide with `instCategoryTwoFunctor` (`OplaxTwoTrans`). -/
@[ext]
structure Hom (C D : TwoCatStrict.{u}) : Type u where
  /-- Underlying strict $2$-functor. -/
  toTwoFunctor : C.toTwoCat ⟶ D.toTwoCat

/-- Underlying `Category` on `TwoCatStrict.{u}` with strict $2$-functors as $1$-cells. -/
@[instance_reducible]
instance instCategoryTwoCatStrict : Category.{u} TwoCatStrict.{u} where
  Hom := Hom
  id C := ⟨𝟙 C.toTwoCat⟩
  comp F G := ⟨F.toTwoFunctor ≫ G.toTwoFunctor⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_toTwoFunctor (C : TwoCatStrict.{u}) :
    (𝟙 C : C ⟶ C).toTwoFunctor = 𝟙 C.toTwoCat := rfl

@[simp] lemma comp_toTwoFunctor {C D E : TwoCatStrict.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toTwoFunctor = F.toTwoFunctor ≫ G.toTwoFunctor := rfl

/-- Universe-polymorphic nontriviality of `TwoCatStrict.{u}`. -/
instance instNontrivial : Nontrivial TwoCatStrict.{u} :=
  ⟨⟨⟨TwoCat.terminal⟩, ⟨TwoCat.walkArrowTwoCat⟩, fun h => by
    have hT := congrArg (fun X : TwoCatStrict.{u} => X.toTwoCat) h
    have hc : ULift.{u} PUnit.{1} = TwoCat.WalkArrow.{u} := congrArg TwoCat.Carrier hT
    let _ : Subsingleton TwoCat.WalkArrow.{u} :=
      hc ▸ (inferInstance : Subsingleton (ULift.{u} PUnit.{1}))
    have heq : (⟨⟨true⟩⟩ : TwoCat.WalkArrow.{u}) = ⟨⟨false⟩⟩ := Subsingleton.elim _ _
    exact Bool.noConfusion (congrArg (fun x => x.toBool.down) heq)⟩⟩

/-- Hom-category on `C ⟶ D` in `TwoCatStrict.{u}` with `StrictTwoTrans` as $2$-cells. -/
@[instance_reducible]
instance instCategoryHom (C D : TwoCatStrict.{u}) : Category.{u} (C ⟶ D) where
  Hom F G := StrictTwoTrans F.toTwoFunctor G.toTwoFunctor
  id F := StrictTwoTrans.id F.toTwoFunctor
  comp α β := α.vcomp β
  id_comp _ := by exact StrictTwoTrans.ext (fun _ => Category.id_comp _)
  comp_id _ := by exact StrictTwoTrans.ext (fun _ => Category.comp_id _)
  assoc _ _ _ := by exact StrictTwoTrans.ext (fun _ => Category.assoc _ _ _)

/-- Vertical $3$-cell category on `F ⟶ G` in `TwoCatStrict.{u}` with `TwoModification` as
$3$-cells. -/
@[instance_reducible]
instance instCategoryCell {C D : TwoCatStrict.{u}} (F G : C ⟶ D) : Category.{u} (F ⟶ G) :=
  StrictTwoTrans.instCategoryStrictTwoTrans

@[simp] lemma id₂_app {C D : TwoCatStrict.{u}} (F : C ⟶ D) (A : C.toTwoCat) :
    (𝟙 F : F ⟶ F).app A = 𝟙 (F.toTwoFunctor.obj A) := rfl

@[simp] lemma comp₂_app {C D : TwoCatStrict.{u}} {F G H : C ⟶ D}
    (α : F ⟶ G) (β : G ⟶ H) (A : C.toTwoCat) :
    (α ≫ β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma eqToHom₂_app {C D : TwoCatStrict.{u}} {F G : C ⟶ D} (h : F = G) (A : C.toTwoCat) :
    (eqToHom h : F ⟶ G).app A = eqToHom (congrArg (fun K : C ⟶ D => K.toTwoFunctor.obj A) h) := by
  cases h; rfl

@[simp] lemma id₃_app {C D : TwoCatStrict.{u}} {F G : C ⟶ D} (α : F ⟶ G) (A : C.toTwoCat) :
    (𝟙 α : α ⟶ α).app A = 𝟙 (α.app A) := rfl

@[simp] lemma comp₃_app {C D : TwoCatStrict.{u}} {F G : C ⟶ D} {α β γ : F ⟶ G}
    (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C.toTwoCat) : (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

@[simp] lemma eqToHom₃_app {C D : TwoCatStrict.{u}} {F G : C ⟶ D} {α β : F ⟶ G}
    (h : α = β) (A : C.toTwoCat) :
    (eqToHom h : α ⟶ β).app A = eqToHom (congrArg (fun τ : F ⟶ G => τ.app A) h) := by
  cases h; rfl

/-- Canonical `Sesquicategory` instance on `TwoCatStrict.{u}` with strict $2$-natural
transformations as $2$-cells. -/
@[instance_reducible]
instance instSesquicategoryTwoCatStrict : Sesquicategory.{u, u} TwoCatStrict.{u} where
  toCategory := instCategoryTwoCatStrict
  homCategory := instCategoryHom
  whiskerLeft := @fun _ _ _ F _ _ β => StrictTwoTrans.whiskerLeft F.toTwoFunctor β
  whiskerRight := @fun _ _ _ _ _ α H => StrictTwoTrans.whiskerRight α H.toTwoFunctor
  whiskerLeft_id := @fun _ _ _ _ _ => by exact StrictTwoTrans.ext (fun _ => rfl)
  whiskerLeft_comp := @fun _ _ _ F _ _ _ β γ => by
    exact StrictTwoTrans.whiskerLeft_vcomp F.toTwoFunctor β γ
  id_whiskerRight := @fun _ _ _ F H => by
    exact StrictTwoTrans.ext (fun A => H.toTwoFunctor.map_id (F.toTwoFunctor.obj A))
  comp_whiskerRight := @fun _ _ _ _ _ _ α β H => by
    exact StrictTwoTrans.ext (fun A => H.toTwoFunctor.map_comp (α.app A) (β.app A))
  id_whiskerLeft := @fun _ _ _ _ α => by
    refine StrictTwoTrans.ext (fun A => ?_)
    simp only [StrictTwoTrans.whiskerLeft_app, comp₂_app, eqToHom₂_app]
    exact (eqToHom_conj_rfl_id _ _ _).symm
  whiskerRight_id := @fun _ _ _ _ α => by
    refine StrictTwoTrans.ext (fun A => ?_)
    simp only [StrictTwoTrans.whiskerRight_app, comp₂_app, eqToHom₂_app, id_toTwoFunctor,
      TwoCat.id_map]
    exact (eqToHom_conj_rfl_id _ _ _).symm
  comp_whiskerLeft := @fun _ _ _ _ _ _ _ _ γ => by
    refine StrictTwoTrans.ext (fun A => ?_)
    simp only [StrictTwoTrans.whiskerLeft_app, comp₂_app, eqToHom₂_app]
    exact (eqToHom_conj_rfl_id _ _ _).symm
  whiskerRight_comp := @fun _ _ _ _ _ _ α _ _ => by
    refine StrictTwoTrans.ext (fun A => ?_)
    simp only [StrictTwoTrans.whiskerRight_app, comp₂_app, eqToHom₂_app, comp_toTwoFunctor,
      TwoCat.comp_map]
    exact (eqToHom_conj_rfl_id _ _ _).symm
  whisker_assoc := @fun _ _ _ _ _ _ _ β _ => by
    refine StrictTwoTrans.ext (fun A => ?_)
    simp only [StrictTwoTrans.whiskerRight_app, StrictTwoTrans.whiskerLeft_app, comp₂_app,
      eqToHom₂_app]
    exact (eqToHom_conj_rfl_id _ _ _).symm

@[simp] lemma whiskerLeft_twoCatStrict_app {C D E : TwoCatStrict.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    (β : G ⟶ G') (A : C.toTwoCat) : (F ◁₂ β).app A = β.app (F.toTwoFunctor.obj A) := rfl

@[simp] lemma whiskerRight_twoCatStrict_app {C D E : TwoCatStrict.{u}} {F F' : C ⟶ D}
    (α : F ⟶ F') (H : D ⟶ E) (A : C.toTwoCat) :
    (α ▷₂ H).app A = H.toTwoFunctor.map (α.app A) := rfl

/-- Canonical `TwoCategory` instance on `TwoCatStrict.{u}`: horizontal whiskerings of strict
$2$-natural transformations satisfy `whisker_exchange` on the nose. -/
@[instance_reducible]
instance instTwoCategoryTwoCatStrict : TwoCategory.{u, u} TwoCatStrict.{u} where
  toSesquicategory := instSesquicategoryTwoCatStrict
  whisker_exchange := @fun _ _ _ _ _ _ _ α β => by
    exact StrictTwoTrans.ext (fun A => β.nat_eq (α.app A))

private lemma strict_cell_conj_ext {C D : TwoCatStrict.{u}} {F G : C ⟶ D}
    {α β α' β' : F ⟶ G} {h₁ : α = α'} {h₂ : β' = β} {Γ : α' ⟶ β'} {Δ : α ⟶ β}
    (happ : ∀ A : C.toTwoCat,
      Δ.app A = eqToHom (congrArg (fun τ : F ⟶ G => τ.app A) h₁) ≫ Γ.app A ≫
        eqToHom (congrArg (fun τ : F ⟶ G => τ.app A) h₂)) :
    Δ = eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TwoModification.hom_ext (fun A => (happ A).trans (eqToHom_conj_rfl_id _ _ (Γ.app A)))

/-- Canonical `BoxCategory` instance on `TwoCatStrict.{u}` with `TwoModification` as $3$-cells. -/
@[instance_reducible]
instance instBoxCategoryTwoCatStrict : BoxCategory.{u, u, u} TwoCatStrict.{u} where
  toSesquicategory := instSesquicategoryTwoCatStrict
  cellHomCategory := instCategoryCell
  hComp₃ := @fun _ _ _ _ _ _ _ _ _ Γ Δ => StrictTwoTrans.hComp₃ Γ Δ
  whiskerLeft₃ := @fun _ _ _ F _ _ _ _ Φ => StrictTwoTrans.modWhiskerLeft F.toTwoFunctor Φ
  whiskerRight₃ := @fun _ _ _ _ _ _ _ Γ H => StrictTwoTrans.modWhiskerRight Γ H.toTwoFunctor
  hComp₃_id := @fun _ _ _ _ _ α β => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.hComp₃_app, id₃_app, comp₂_app,
      TwoCategory.id_hComp₂, Sesquicategory.whiskerLeft_id]; rfl
  hComp₃_id_left := @fun _ _ _ _ _ _ Γ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.hComp₃_app, id₃_app, id₂_app]
    exact TwoCategory.hComp₂_id_left (Γ.app A)
  hComp₃_id_right := @fun _ _ _ _ _ _ Γ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.hComp₃_app, id₃_app, id₂_app]
    exact TwoCategory.hComp₂_id_right (Γ.app A)
  hComp₃_assoc := @fun _ _ _ _ _ _ _ _ _ _ _ _ Γ Δ Λ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.hComp₃_app]
    exact TwoCategory.hComp₂_assoc (Γ.app A) (Δ.app A) (Λ.app A)
  middle_four_exchange₃ := @fun _ _ _ _ _ _ _ _ _ _ _ Γ Φ Δ Ψ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.hComp₃_app, comp₃_app]
    exact TwoCategory.middle_four_exchange (Γ.app A) (Φ.app A) (Δ.app A) (Ψ.app A)
  id_whiskerRight₃ := @fun _ _ _ _ _ _ H => by
    apply TwoModification.hom_ext; intro _
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app, id₃_app,
      whiskerRight_twoCatStrict_app, H.toTwoFunctor.map₂_id]; rfl
  whiskerLeft₃_id := @fun _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro _
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerLeft_app, id₃_app,
      whiskerLeft_twoCatStrict_app]; rfl
  comp_whiskerRight₃ := @fun _ _ _ _ _ _ _ _ _ _ H => by
    apply TwoModification.hom_ext; intro _
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app, comp₃_app]
    exact H.toTwoFunctor.map₂_comp _ _
  whiskerLeft₃_comp := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro _
    simp only [StrictTwoTrans.modWhiskerLeft_app, comp₃_app]; rfl
  whiskerRight₃_hComp₃ := @fun _ _ _ _ _ _ _ _ _ _ Γ Δ H => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app,
      StrictTwoTrans.hComp₃_app]
    exact H.toTwoFunctor.map_hComp₂ (Γ.app A) (Δ.app A)
  whiskerLeft₃_hComp₃ := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    refine strict_cell_conj_ext (fun _ => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerLeft_app,
      StrictTwoTrans.hComp₃_app]
    exact (eqToHom_conj_rfl_id _ _ _).symm
  whiskerRight₃_id := @fun _ _ _ _ _ _ Γ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app,
      StrictTwoTrans.hComp₃_app, id₃_app]
    exact hComp₂_id_id_conj (Γ.app A)
  id_whiskerLeft₃ := @fun _ _ _ _ _ _ Γ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerLeft_app,
      StrictTwoTrans.hComp₃_app, id₃_app]
    exact hComp₂_id_id_conj (Γ.app A)
  whiskerRight₃_comp := @fun _ _ _ _ _ _ _ _ Γ G H => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app,
      StrictTwoTrans.hComp₃_app, id₃_app]
    exact hComp₂_id_id_conj (H.toTwoFunctor.map₂ (G.toTwoFunctor.map₂ (Γ.app A)))
  comp_whiskerLeft₃ := @fun _ _ _ _ F G _ _ _ _ Λ => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerLeft_app,
      StrictTwoTrans.hComp₃_app, id₃_app]
    exact hComp₂_id_id_conj (Λ.app (G.toTwoFunctor.obj (F.toTwoFunctor.obj A)))
  whisker_assoc₃ := @fun _ _ _ _ F _ _ _ _ Δ H => by
    refine strict_cell_conj_ext (fun A => ?_)
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.modWhiskerRight_app,
      StrictTwoTrans.modWhiskerLeft_app, StrictTwoTrans.hComp₃_app, id₃_app]
    exact hComp₂_id_id_conj (H.toTwoFunctor.map₂ (Δ.app (F.toTwoFunctor.obj A)))

@[simp] lemma hComp₃_twoCatStrict_app {C D : TwoCatStrict.{u}} {F G H : C ⟶ D}
    {α α' : F ⟶ G} {β β' : G ⟶ H} (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C.toTwoCat) :
    (Γ ·₃ Δ).app A = Γ.app A ·₂ Δ.app A := StrictTwoTrans.hComp₃_app Γ Δ A

@[simp] lemma whiskerLeft₃_twoCatStrict_app {C D E : TwoCatStrict.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    {β β' : G ⟶ G'} (Φ : β ⟶ β') (A : C.toTwoCat) :
    (F ◁₃ Φ).app A = Φ.app (F.toTwoFunctor.obj A) :=
  StrictTwoTrans.modWhiskerLeft_app F.toTwoFunctor Φ A

@[simp] lemma whiskerRight₃_twoCatStrict_app {C D E : TwoCatStrict.{u}} {F F' : C ⟶ D}
    {α α' : F ⟶ F'} (Γ : α ⟶ α') (H : D ⟶ E) (A : C.toTwoCat) :
    (Γ ▷₃ H).app A = H.toTwoFunctor.map₂ (Γ.app A) :=
  StrictTwoTrans.modWhiskerRight_app Γ H.toTwoFunctor A

/-- Canonical `OplaxGrayCategory` instance on `TwoCatStrict.{u}`. -/
@[instance_reducible]
instance instOplaxGrayCategoryTwoCatStrict : OplaxGrayCategory.{u, u, u} TwoCatStrict.{u} where
  toBoxCategory := instBoxCategoryTwoCatStrict
  interchange := @fun _ _ _ _ _ _ _ α β => StrictTwoTrans.interchange α β
  interchange_id_left := @fun _ _ _ _ _ _ _ => by
    refine strict_cell_conj_ext (fun A => ?_)
    dsimp only [StrictTwoTrans.toOplax_app]; rw [StrictTwoTrans.interchange_app, id₃_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_comp (isEqToHom_id _) (isEqToHom_eqToHom _)))
  interchange_id_right := @fun _ _ _ _ _ _ _ => by
    refine strict_cell_conj_ext (fun A => ?_)
    dsimp only [StrictTwoTrans.toOplax_app]; rw [StrictTwoTrans.interchange_app, id₃_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_comp (isEqToHom_id _) (isEqToHom_eqToHom _)))
  interchange_comp_left := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.interchange_app, comp₃_app,
      eqToHom₃_app, hComp₃_twoCatStrict_app, id₃_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _)
        (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_id _) (isEqToHom_eqToHom _))
          (isEqToHom_comp (isEqToHom_eqToHom _)
            (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_eqToHom _) (isEqToHom_id _))
              (isEqToHom_eqToHom _)))))
  interchange_comp_right := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.interchange_app, comp₃_app,
      eqToHom₃_app, hComp₃_twoCatStrict_app, id₃_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _)
        (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_eqToHom _) (isEqToHom_id _))
          (isEqToHom_comp (isEqToHom_eqToHom _)
            (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_id _) (isEqToHom_eqToHom _))
              (isEqToHom_eqToHom _)))))
  interchange_whiskerLeft := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.interchange_app, comp₃_app,
      eqToHom₃_app, hComp₃_twoCatStrict_app, id₃_app, whiskerLeft₃_twoCatStrict_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _)
        (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_id _)
          (isEqToHom_hComp₂ (isEqToHom_eqToHom _) (isEqToHom_id _)))
          (isEqToHom_eqToHom _)))
  interchange_whiskerRight := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.interchange_app, comp₃_app,
      eqToHom₃_app, hComp₃_twoCatStrict_app, id₃_app, whiskerRight₃_twoCatStrict_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _)
        (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_id _)
          (isEqToHom_hComp₂ (isEqToHom_map₂ _ (isEqToHom_eqToHom _)) (isEqToHom_id _)))
          (isEqToHom_eqToHom _)))
  interchange_medial := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, StrictTwoTrans.interchange_app, comp₃_app,
      eqToHom₃_app, hComp₃_twoCatStrict_app, id₃_app]
    exact eq_of_isEqToHom (isEqToHom_eqToHom _)
      (isEqToHom_comp (isEqToHom_eqToHom _)
        (isEqToHom_comp (isEqToHom_hComp₂ (isEqToHom_id _)
          (isEqToHom_hComp₂ (isEqToHom_eqToHom _) (isEqToHom_id _)))
          (isEqToHom_eqToHom _)))
  interchange_natural_left := @fun _ _ _ _ _ _ _ _ _ Γ β => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, comp₃_app, hComp₃_twoCatStrict_app, id₃_app,
      whiskerRight₃_twoCatStrict_app, StrictTwoTrans.interchange_app, whiskerLeft_twoCatStrict_app]
    exact (hComp₂_id_right_comp _ _).trans ((β.nat_naturality (Γ.app A)).trans
      (comp_id_hComp₂ _ _).symm)
  interchange_natural_right := @fun _ _ _ _ _ _ _ α _ _ Δ => by
    apply TwoModification.hom_ext; intro A
    simp only [StrictTwoTrans.toOplax_app, comp₃_app, hComp₃_twoCatStrict_app, id₃_app,
      whiskerLeft₃_twoCatStrict_app, StrictTwoTrans.interchange_app, whiskerRight_twoCatStrict_app]
    exact (id_hComp₂_comp _ _).trans ((Δ.nat (α.app A)).trans (comp_hComp₂_id _ _).symm)

@[simp] lemma interchange_twoCatStrict_app {C D E : TwoCatStrict.{u}}
    {F F' : C ⟶ D} {G G' : D ⟶ E} (α : F ⟶ F') (β : G ⟶ G') (A : C.toTwoCat) :
    (OplaxGrayCategory.interchange α β).app A = eqToHom (β.nat_eq (α.app A)) := rfl

/-- Canonical `StrictThreeCategory` instance on `TwoCatStrict.{u}`: strict $2$-natural
transformations commute strictly under horizontal whiskering and interchangers reduce to
`eqToHom`. -/
@[instance_reducible]
instance instStrictThreeCategoryTwoCatStrict : StrictThreeCategory.{u, u, u} TwoCatStrict.{u} where
  toOplaxGrayCategory := instOplaxGrayCategoryTwoCatStrict
  whisker_exchange := @fun _ _ _ _ _ _ _ α β => by exact TwoCategory.whisker_exchange α β
  interchange_eq_eqToHom := @fun _ _ _ _ _ _ _ α β => by
    apply TwoModification.hom_ext; intro A
    rw [interchange_twoCatStrict_app, eqToHom₃_app]; rfl

end TwoCatStrict

end CategoryTheory
