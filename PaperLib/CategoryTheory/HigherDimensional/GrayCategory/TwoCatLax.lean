module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatPseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Oplax

/-!
# Lax $2$-Natural Transformations and the Lax Gray-Category of Small $2$-Categories

Formalizes lax $2$-natural transformations (`CategoryTheory.LaxTwoTrans`), lax modifications
(`CategoryTheory.LaxTwoModification`), and the canonical `LaxGrayCategory` structure on small strict
$2$-categories (`CategoryTheory.TwoCatLax`):

1. **Lax $2$-natural transformations (`LaxTwoTrans`)**: component $1$-cells `app A` and reversed
   arrow-component $2$-cells `nat f : app A ≫ G.map f ⟶ F.map f ≫ app B`, equipped with vertical
   composition (`vcomp`), strict $2$-functor whiskerings (`whiskerLeft`, `whiskerRight`), round-trip
   bridges (`toMathlib`, `ofMathlib`) to Mathlib's `Oplax.LaxTrans`, and mutually inverse bridges
   (`PseudoTwoTrans.toLaxTwoTrans`, `LaxTwoTrans.toPseudoTwoTrans`) between pseudonatural
   transformations and vertically invertible lax $2$-natural transformations.
2. **Lax modifications and the lax interchanger (`LaxTwoModification`,
   `LaxTwoTrans.laxInterchange`)**: vertical and horizontal $3$-cell compositions (`vcomp`,
   `hComp₃`), strict $2$-functor whiskerings (`whiskerLeft`, `whiskerRight`), pointwise vertical
   isomorphism characterization (`isoMk`, `isIso_of_isIso_app`), round-trip bridges to Mathlib's
   `Oplax.LaxTrans.Modification`, and the canonical lax interchanger modification whose component at
   `A` is `β.nat (α.app A)`.
3. **The lax Gray-category `TwoCatLax.{u}`**: wrapper around `TwoCat.{u}` (with wrapped $1$-cells
   `TwoCatLax.Hom` avoiding hom-category instance diamonds with `OplaxTwoTrans`) carrying canonical
   `Sesquicategory`, `BoxCategory`, and `LaxGrayCategory` instances, together with explicit
   universe-polymorphic separation witnesses (`not_strict_whisker_exchange_twoCatLax`,
   `not_isIso_laxInterchange_twoCatLax`, `not_twoCategory_twoCatLax`).

## Main declarations

- `CategoryTheory.LaxTwoTrans`, `CategoryTheory.LaxTwoTrans.id`, `CategoryTheory.LaxTwoTrans.vcomp`,
  `CategoryTheory.LaxTwoTrans.whiskerLeft`, `CategoryTheory.LaxTwoTrans.whiskerRight`,
  `CategoryTheory.LaxTwoTrans.toMathlib`, `CategoryTheory.LaxTwoTrans.ofMathlib`,
  `CategoryTheory.LaxTwoTrans.toPseudoTwoTrans`, `CategoryTheory.PseudoTwoTrans.toLaxTwoTrans`,
  `CategoryTheory.LaxTwoTrans.laxInterchange`.
- `CategoryTheory.LaxTwoModification`, `CategoryTheory.LaxTwoModification.hComp₃`,
  `CategoryTheory.LaxTwoModification.whiskerLeft`, `CategoryTheory.LaxTwoModification.whiskerRight`,
  `CategoryTheory.LaxTwoModification.isoMk`, `CategoryTheory.LaxTwoModification.isIso_of_isIso_app`,
  `CategoryTheory.LaxTwoModification.toMathlib`, `CategoryTheory.LaxTwoModification.ofMathlib`.
- `CategoryTheory.LaxTwoTrans.instCategoryLaxTwoTrans`,
  `CategoryTheory.instCategoryTwoFunctorLax`.
- `CategoryTheory.TwoCatLax`, `CategoryTheory.TwoCatLax.Hom`,
  `CategoryTheory.TwoCatLax.instSesquicategoryTwoCatLax`,
  `CategoryTheory.TwoCatLax.instBoxCategoryTwoCatLax`,
  `CategoryTheory.TwoCatLax.instLaxGrayCategoryTwoCatLax`.
- `CategoryTheory.TwoCatLax.not_strict_whisker_exchange_twoCatLax`,
  `CategoryTheory.TwoCatLax.not_isIso_laxInterchange_twoCatLax`,
  `CategoryTheory.TwoCatLax.not_twoCategory_twoCatLax`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory BoxCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

section WhiskerHelpers

private lemma whiskerRight_whiskerRight_aux {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ E') (h : E' ⟶ K) :
    (α ▷₂ g) ▷₂ h =
      eqToHom (Category.assoc f g h) ≫ (α ▷₂ (g ≫ h)) ≫
        eqToHom (Category.assoc f' g h).symm := by
  rw [Sesquicategory.whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private lemma whiskerLeft_whiskerLeft_aux {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} (f : A ⟶ B) (g : B ⟶ E') {h h' : E' ⟶ K} (γ : h ⟶ h') :
    f ◁₂ (g ◁₂ γ) =
      eqToHom (Category.assoc f g h).symm ≫ ((f ≫ g) ◁₂ γ) ≫
        eqToHom (Category.assoc f g h') := by
  rw [Sesquicategory.comp_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private lemma whiskerLeft_whiskerRight_aux {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} (f : A ⟶ B) {g g' : B ⟶ E'} (β : g ⟶ g') (h : E' ⟶ K) :
    f ◁₂ (β ▷₂ h) =
      eqToHom (Category.assoc f g h).symm ≫ ((f ◁₂ β) ▷₂ h) ≫
        eqToHom (Category.assoc f g' h) := by
  rw [Sesquicategory.whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

end WhiskerHelpers

/-! ## Lax $2$-natural transformations and modifications -/

section LaxTransformations

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]

/-- A **lax $2$-natural transformation** `α : F ⟶ G` between strict $2$-functors consists of
$1$-cells `α.app A : F.obj A ⟶ G.obj A` and lax naturality $2$-cells
`α.nat f : α.app A ≫ G.map f ⟶ F.map f ≫ α.app B` oriented opposite to `OplaxTwoTrans.nat`. -/
structure LaxTwoTrans (F G : TwoFunctor C D) where
  /-- Component $1$-cell at each $0$-cell `A : C`. -/
  app (A : C) : F.obj A ⟶ G.obj A
  /-- Lax naturality $2$-cell at each $1$-cell `f : A ⟶ B`. -/
  nat {A B : C} (f : A ⟶ B) : app A ≫ G.map f ⟶ F.map f ≫ app B
  /-- Compatibility with identity $1$-cells. -/
  nat_id (A : C) :
    nat (𝟙 A) = eqToHom (by rw [G.map_id, F.map_id, Category.comp_id, Category.id_comp]) := by
      cat_disch
  /-- Compatibility with $1$-cell composition. -/
  nat_comp {A B E' : C} (f : A ⟶ B) (g : B ⟶ E') :
    nat (f ≫ g) =
      eqToHom (by rw [G.map_comp, ← Category.assoc]) ≫
        (nat f ▷₂ G.map g) ≫
        eqToHom (Category.assoc (F.map f) (app B) (G.map g)) ≫
        (F.map f ◁₂ nat g) ≫
        eqToHom (by rw [← Category.assoc, ← F.map_comp]) := by cat_disch
  /-- Naturality with respect to $2$-cells `φ : f ⟶ f'`. -/
  nat_naturality {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    (app A ◁₂ G.map₂ φ) ≫ nat f' = nat f ≫ (F.map₂ φ ▷₂ app B) := by cat_disch

namespace LaxTwoTrans

attribute [reassoc (attr := simp)] nat_naturality

private lemma ext_heq {F G : TwoFunctor C D} {α β : LaxTwoTrans F G}
    (happ : α.app = β.app) (hnat : ∀ {A B : C} (f : A ⟶ B), HEq (α.nat f) (β.nat f)) :
    α = β := by
  cases α with | mk αapp αnat _ _ _ =>
  cases β with | mk βapp βnat _ _ _ =>
  dsimp at happ hnat; subst happ
  have hn : @αnat = @βnat := by funext A B f; exact eq_of_heq (hnat f)
  subst hn; rfl

/-- Extensionality for `LaxTwoTrans` modulo `eqToHom` along pointwise equality of `app`. -/
@[ext (iff := false)]
lemma ext {F G : TwoFunctor C D} {α β : LaxTwoTrans F G}
    (happ : ∀ A : C, α.app A = β.app A)
    (hnat : ∀ {A B : C} (f : A ⟶ B),
      α.nat f = eqToHom (congrArg (· ≫ G.map f) (happ A)) ≫ β.nat f ≫
        eqToHom (congrArg (F.map f ≫ ·) (happ B)).symm) : α = β := by
  refine ext_heq (funext happ) (fun {A B} f => ?_)
  have hf := hnat f
  cases α with | mk αapp αnat _ _ _ =>
  cases β with | mk βapp βnat _ _ _ =>
  dsimp at hf; have happ' : αapp = βapp := funext happ; subst happ'; simpa using hf

variable (F : TwoFunctor C D) in
/-- Identity lax $2$-natural transformation on `F`. -/
def id : LaxTwoTrans F F where
  app A := 𝟙 (F.obj A)
  nat {_ _} f := eqToHom (by rw [Category.id_comp, Category.comp_id])
  nat_comp _ _ := by
    simp only [Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      eqToHom_trans]
  nat_naturality _ := by
    simp only [Sesquicategory.id_whiskerLeft, Sesquicategory.whiskerRight_id,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

@[simp] lemma id_app_apply (F : TwoFunctor C D) (A : C) :
    (LaxTwoTrans.id F).app A = 𝟙 (F.obj A) := rfl

@[simp] lemma id_nat_apply (F : TwoFunctor C D) {A B : C} (f : A ⟶ B) :
    (LaxTwoTrans.id F).nat f =
      eqToHom ((Category.id_comp (F.map f)).trans (Category.comp_id (F.map f)).symm) := rfl

/-- Vertical composition of lax $2$-natural transformations. -/
def vcomp {F G H : TwoFunctor C D} (α : LaxTwoTrans F G) (β : LaxTwoTrans G H) :
    LaxTwoTrans F H where
  app A := α.app A ≫ β.app A
  nat {A B} f :=
    eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)) ≫ (α.app A ◁₂ β.nat f) ≫
      eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
      eqToHom (Category.assoc (F.map f) (α.app B) (β.app B))
  nat_id A := by
    rw [α.nat_id, β.nat_id, Sesquicategory.whiskerLeft_eqToHom,
      Sesquicategory.whiskerRight_eqToHom]
    simp only [eqToHom_trans]
  nat_comp {A B E'} f g := by
    rw [α.nat_comp, β.nat_comp]
    simp only [Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
      Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      Category.assoc, eqToHom_trans_assoc]
    rw [whiskerLeft_whiskerRight_aux (α.app A) (β.nat f) (H.map g),
      whiskerLeft_whiskerLeft_aux, whiskerRight_whiskerRight_aux]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((α.app A ≫ G.map f) ◁₂ β.nat g),
      ← TwoCategory.whisker_exchange (α.nat f) (β.nat g),
      Category.assoc (α.nat f ▷₂ (β.app B ≫ H.map g)),
      Sesquicategory.whiskerRight_comp, Sesquicategory.comp_whiskerLeft]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [whiskerLeft_whiskerRight_aux (F.map f) (α.nat g) (β.app E')]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  nat_naturality {A B} f f' φ := by
    rw [Sesquicategory.comp_whiskerLeft, Sesquicategory.whiskerRight_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α.app A ◁₂ (β.app A ◁₂ H.map₂ φ)),
      ← Sesquicategory.whiskerLeft_comp, β.nat_naturality φ, Sesquicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whiskerLeft_whiskerRight_aux (α.app A) (G.map₂ φ) (β.app B)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((α.app A ◁₂ G.map₂ φ) ▷₂ β.app B),
      ← Sesquicategory.comp_whiskerRight, α.nat_naturality φ, Sesquicategory.comp_whiskerRight]
    simp only [Category.assoc]

@[simp] lemma vcomp_app {F G H : TwoFunctor C D}
    (α : LaxTwoTrans F G) (β : LaxTwoTrans G H) (A : C) :
    (α.vcomp β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma vcomp_nat {F G H : TwoFunctor C D}
    (α : LaxTwoTrans F G) (β : LaxTwoTrans G H) {A B : C} (f : A ⟶ B) :
    (α.vcomp β).nat f =
      eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)) ≫ (α.app A ◁₂ β.nat f) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
        eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)) := rfl

/-- Left identity law for vertical composition of lax $2$-natural transformations. -/
lemma vcomp_id_left {F G : TwoFunctor C D} (α : LaxTwoTrans F G) : (id F).vcomp α = α := by
  refine ext (fun _ => Category.id_comp _) (fun {A B} f => ?_)
  simp [id, vcomp, Sesquicategory.whiskerRight_eqToHom]

/-- Right identity law for vertical composition of lax $2$-natural transformations. -/
lemma vcomp_id_right {F G : TwoFunctor C D} (α : LaxTwoTrans F G) : α.vcomp (id G) = α := by
  refine ext (fun _ => Category.comp_id _) (fun {A B} f => ?_)
  simp [id, vcomp, Sesquicategory.whiskerLeft_eqToHom]

/-- Associativity of vertical composition of lax $2$-natural transformations. -/
lemma vcomp_assoc {F G H K : TwoFunctor C D}
    (α : LaxTwoTrans F G) (β : LaxTwoTrans G H) (γ : LaxTwoTrans H K) :
    (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) := by
  refine ext (fun _ => Category.assoc _ _ _) (fun {A B} f => ?_)
  change
    (eqToHom (Category.assoc (α.app A ≫ β.app A) (γ.app A) (K.map f)) ≫
      ((α.app A ≫ β.app A) ◁₂ γ.nat f) ≫
      eqToHom (Category.assoc (α.app A ≫ β.app A) (H.map f) (γ.app B)).symm ≫
      ((eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)) ≫ (α.app A ◁₂ β.nat f) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
        eqToHom (Category.assoc (F.map f) (α.app B) (β.app B))) ▷₂ γ.app B) ≫
      eqToHom (Category.assoc (F.map f) (α.app B ≫ β.app B) (γ.app B))) =
    eqToHom (congrArg (· ≫ K.map f) (Category.assoc (α.app A) (β.app A) (γ.app A))) ≫
      (eqToHom (Category.assoc (α.app A) (β.app A ≫ γ.app A) (K.map f)) ≫
      (α.app A ◁₂ (eqToHom (Category.assoc (β.app A) (γ.app A) (K.map f)) ≫
        (β.app A ◁₂ γ.nat f) ≫ eqToHom (Category.assoc (β.app A) (H.map f) (γ.app B)).symm ≫
        (β.nat f ▷₂ γ.app B) ≫ eqToHom (Category.assoc (G.map f) (β.app B) (γ.app B)))) ≫
      eqToHom (Category.assoc (α.app A) (G.map f) (β.app B ≫ γ.app B)).symm ≫
      (α.nat f ▷₂ (β.app B ≫ γ.app B)) ≫
      eqToHom (Category.assoc (F.map f) (α.app B) (β.app B ≫ γ.app B))) ≫
      eqToHom (congrArg (F.map f ≫ ·) (Category.assoc (α.app B) (β.app B) (γ.app B))).symm
  simp only [Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerLeft_comp,
    Sesquicategory.whiskerRight_eqToHom, Sesquicategory.whiskerLeft_eqToHom, Category.assoc]
  rw [whiskerLeft_whiskerLeft_aux, Sesquicategory.whisker_assoc_assoc,
    whiskerRight_whiskerRight_aux]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Left whiskering of a lax $2$-natural transformation by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E} (β : LaxTwoTrans G G') :
    LaxTwoTrans (F.comp G) (F.comp G') where
  app A := β.app (F.obj A)
  nat f := β.nat (F.map f)
  nat_id A := by
    have h := β.nat_naturality (eqToHom (F.map_id A).symm)
    have h' := congrArg ((β.app (F.obj A) ◁₂ G'.map₂ (eqToHom (F.map_id A))) ≫ ·) h
    simp only [TwoFunctor.map₂_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
      Sesquicategory.whiskerRight_eqToHom, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, β.nat_id] at h'
    exact h'
  nat_comp {A B E'} f g := by
    have h := β.nat_naturality (eqToHom (F.map_comp f g).symm)
    have h' := congrArg ((β.app (F.obj A) ◁₂ G'.map₂ (eqToHom (F.map_comp f g))) ≫ ·) h
    simp only [TwoFunctor.map₂_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
      Sesquicategory.whiskerRight_eqToHom, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, β.nat_comp] at h'
    refine h'.trans ?_
    simp only [Category.assoc, eqToHom_trans]
    rfl
  nat_naturality φ := β.nat_naturality (F.map₂ φ)

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : LaxTwoTrans G G') (A : C) :
    (whiskerLeft F β).app A = β.app (F.obj A) := rfl

@[simp] lemma whiskerLeft_nat (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : LaxTwoTrans G G') {A B : C} (f : A ⟶ B) :
    (whiskerLeft F β).nat f = β.nat (F.map f) := rfl

/-- Right whiskering of a lax $2$-natural transformation by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} (α : LaxTwoTrans F F') (H : TwoFunctor D E) :
    LaxTwoTrans (F.comp H) (F'.comp H) where
  app A := H.map (α.app A)
  nat {A B} f :=
    eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
      eqToHom (H.map_comp (F.map f) (α.app B))
  nat_id A := by
    have h :
        eqToHom (H.map_comp (α.app A) (F'.map (𝟙 A))).symm ≫ H.map₂ (α.nat (𝟙 A)) ≫
            eqToHom (H.map_comp (F.map (𝟙 A)) (α.app A)) =
          eqToHom (by rw [F'.map_id, H.map_id, Category.comp_id,
            F.map_id, H.map_id, Category.id_comp]) := by
      rw [α.nat_id, H.map₂_eqToHom]
      simp only [eqToHom_trans]
    exact h
  nat_comp {A B E'} f g := by
    have h :
        eqToHom (H.map_comp (α.app A) (F'.map (f ≫ g))).symm ≫ H.map₂ (α.nat (f ≫ g)) ≫
            eqToHom (H.map_comp (F.map (f ≫ g)) (α.app E')) =
          eqToHom (by rw [F'.map_comp, H.map_comp, ← Category.assoc]) ≫
            ((eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (F.map f) (α.app B))) ▷₂ H.map (F'.map g)) ≫
            eqToHom (Category.assoc (H.map (F.map f)) (H.map (α.app B)) (H.map (F'.map g))) ≫
            (H.map (F.map f) ◁₂ (eqToHom (H.map_comp (α.app B) (F'.map g)).symm ≫
              H.map₂ (α.nat g) ≫ eqToHom (H.map_comp (F.map g) (α.app E')))) ≫
            eqToHom (by rw [← Category.assoc, ← H.map_comp, ← F.map_comp]) := by
      rw [α.nat_comp]
      simp only [H.map₂_comp, H.map₂_eqToHom, H.map₂_whiskerLeft, H.map₂_whiskerRight,
        Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
        Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact h
  nat_naturality {A B} f f' φ := by
    have h :
        (H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ)) ≫
            (eqToHom (H.map_comp (α.app A) (F'.map f')).symm ≫ H.map₂ (α.nat f') ≫
              eqToHom (H.map_comp (F.map f') (α.app B))) =
          (eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (F.map f) (α.app B))) ≫
            (H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B)) := by
      have hl : H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ) =
          eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.app A ◁₂ F'.map₂ φ) ≫
            eqToHom (H.map_comp (α.app A) (F'.map f')) := by
        rw [H.map₂_whiskerLeft]; simp [Category.assoc]
      have hr : H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B) =
          eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (F.map₂ φ ▷₂ α.app B) ≫
            eqToHom (H.map_comp (F.map f') (α.app B)) := by
        rw [H.map₂_whiskerRight]; simp [Category.assoc]
      rw [hl, hr]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← H.map₂_comp_assoc, α.nat_naturality φ, H.map₂_comp_assoc]
    exact h

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D}
    (α : LaxTwoTrans F F') (H : TwoFunctor D E) (A : C) :
    (whiskerRight α H).app A = H.map (α.app A) := rfl

@[simp] lemma whiskerRight_nat {F F' : TwoFunctor C D}
    (α : LaxTwoTrans F F') (H : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    (whiskerRight α H).nat f =
      eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
        eqToHom (H.map_comp (F.map f) (α.app B)) := rfl

/-- Naturality component of `(α.vcomp β).whiskerRight H` decomposed into the composite of
`α.whiskerRight H` and `β.whiskerRight H`. -/
lemma map₂_vcomp_nat {F F' F'' : TwoFunctor C D}
    (α : LaxTwoTrans F F') (β : LaxTwoTrans F' F'')
    (H : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    eqToHom (H.map_comp (α.app A ≫ β.app A) (F''.map f)).symm ≫
        H.map₂ ((α.vcomp β).nat f) ≫
        eqToHom (H.map_comp (F.map f) (α.app B ≫ β.app B)) =
      eqToHom (by rw [H.map_comp]) ≫
        (eqToHom (Category.assoc (H.map (α.app A)) (H.map (β.app A)) (H.map (F''.map f))) ≫
          (H.map (α.app A) ◁₂ (eqToHom (H.map_comp (β.app A) (F''.map f)).symm ≫
            H.map₂ (β.nat f) ≫ eqToHom (H.map_comp (F'.map f) (β.app B)))) ≫
          eqToHom (Category.assoc (H.map (α.app A)) (H.map (F'.map f)) (H.map (β.app B))).symm ≫
          ((eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
            eqToHom (H.map_comp (F.map f) (α.app B))) ▷₂ H.map (β.app B)) ≫
          eqToHom (Category.assoc (H.map (F.map f)) (H.map (α.app B)) (H.map (β.app B)))) ≫
        eqToHom (by rw [H.map_comp]) := by
  dsimp only [LaxTwoTrans.vcomp]
  simp only [H.map₂_comp, H.map₂_eqToHom, H.map₂_whiskerRight, H.map₂_whiskerLeft,
    Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerLeft_comp,
    Sesquicategory.whiskerRight_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

section MathlibBridge

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert a `LaxTwoTrans` into Mathlib's `Oplax.LaxTrans` on `TwoCategory.toBicategory`. -/
def toMathlib {F G : TwoFunctor C D} (α : LaxTwoTrans F G) :
    @Oplax.LaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor where
  app := α.app
  naturality := α.nat
  naturality_naturality φ := (α.nat_naturality φ).symm
  naturality_id a := by
    have h : α.nat (𝟙 a) ≫ (eqToHom (F.map_id a) ▷₂ α.app a) =
        (α.app a ◁₂ eqToHom (G.map_id a)) ≫ eqToHom (Category.comp_id (α.app a)) ≫
          eqToHom (Category.id_comp (α.app a)).symm := by
      rw [α.nat_id, Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom]
      simp only [eqToHom_trans]
    exact h
  naturality_comp {a b c} f g := by
    have h : α.nat (f ≫ g) ≫ (eqToHom (F.map_comp f g) ▷₂ α.app c) =
        (α.app a ◁₂ eqToHom (G.map_comp f g)) ≫
          eqToHom (Category.assoc (α.app a) (G.map f) (G.map g)).symm ≫
          (α.nat f ▷₂ G.map g) ≫
          eqToHom (Category.assoc (F.map f) (α.app b) (G.map g)) ≫
          (F.map f ◁₂ α.nat g) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) (α.app c)).symm := by
      rw [α.nat_comp, Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact h

/-- Convert Mathlib's `Oplax.LaxTrans` on `TwoCategory.toBicategory` into a `LaxTwoTrans`. -/
def ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.LaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : LaxTwoTrans F G where
  app := η.app
  nat := η.naturality
  nat_naturality φ := (η.naturality_naturality φ).symm
  nat_id a := by
    let aa : F.obj a ⟶ G.obj a := η.app a
    let na : aa ≫ G.map (𝟙 a) ⟶ F.map (𝟙 a) ≫ aa := η.naturality (𝟙 a)
    have h : na ≫ (eqToHom (F.map_id a) ▷₂ aa) =
        (aa ◁₂ eqToHom (G.map_id a)) ≫ eqToHom (Category.comp_id aa) ≫
          eqToHom (Category.id_comp aa).symm := η.naturality_id a
    have h' := congrArg (· ≫ eqToHom (congrArg (· ≫ aa) (F.map_id a)).symm) h
    have hl : (na ≫ (eqToHom (F.map_id a) ▷₂ aa)) ≫
          eqToHom (congrArg (· ≫ aa) (F.map_id a)).symm = na := by
      rw [Sesquicategory.whiskerRight_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hr : ((aa ◁₂ eqToHom (G.map_id a)) ≫ eqToHom (Category.comp_id aa) ≫
          eqToHom (Category.id_comp aa).symm) ≫
          eqToHom (congrArg (· ≫ aa) (F.map_id a)).symm =
        eqToHom (by rw [G.map_id, F.map_id, Category.comp_id, Category.id_comp]) := by
      rw [Sesquicategory.whiskerLeft_eqToHom]
      simp only [eqToHom_trans]
    exact hl.symm.trans (h'.trans hr)
  nat_comp {a b c} f g := by
    let aa : F.obj a ⟶ G.obj a := η.app a
    let ab : F.obj b ⟶ G.obj b := η.app b
    let ac : F.obj c ⟶ G.obj c := η.app c
    let nf : aa ≫ G.map f ⟶ F.map f ≫ ab := η.naturality f
    let ng : ab ≫ G.map g ⟶ F.map g ≫ ac := η.naturality g
    let nfg : aa ≫ G.map (f ≫ g) ⟶ F.map (f ≫ g) ≫ ac := η.naturality (f ≫ g)
    have h : nfg ≫ (eqToHom (F.map_comp f g) ▷₂ ac) =
        (aa ◁₂ eqToHom (G.map_comp f g)) ≫
          eqToHom (Category.assoc aa (G.map f) (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) ac).symm := η.naturality_comp f g
    have h' := congrArg (· ≫ eqToHom (congrArg (· ≫ ac) (F.map_comp f g)).symm) h
    have hl : (nfg ≫ (eqToHom (F.map_comp f g) ▷₂ ac)) ≫
          eqToHom (congrArg (· ≫ ac) (F.map_comp f g)).symm = nfg := by
      rw [Sesquicategory.whiskerRight_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hr : ((aa ◁₂ eqToHom (G.map_comp f g)) ≫
          eqToHom (Category.assoc aa (G.map f) (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) ac).symm) ≫
          eqToHom (congrArg (· ≫ ac) (F.map_comp f g)).symm =
        eqToHom (by rw [G.map_comp, ← Category.assoc]) ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (by rw [← Category.assoc, ← F.map_comp]) := by
      rw [Sesquicategory.whiskerLeft_eqToHom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact hl.symm.trans (h'.trans hr)

@[simp] lemma ofMathlib_toMathlib {F G : TwoFunctor C D} (α : LaxTwoTrans F G) :
    ofMathlib α.toMathlib = α := rfl

@[simp] lemma toMathlib_ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.LaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : (ofMathlib η).toMathlib = η := rfl

end MathlibBridge

end LaxTwoTrans

/-! ## Bridge between `PseudoTwoTrans` and vertically invertible `LaxTwoTrans` -/

/-- Convert a `PseudoTwoTrans` into a `LaxTwoTrans` by inverting each arrow-component `α.nat f`. -/
noncomputable def PseudoTwoTrans.toLaxTwoTrans {F G : TwoFunctor C D}
    (α : PseudoTwoTrans F G) : LaxTwoTrans F G where
  app := α.app
  nat f := inv (α.nat f)
  nat_id A := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [α.nat_id]
    simp
  nat_comp {A B E'} f g := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [α.nat_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α.nat f ▷₂ G.map g), ← Sesquicategory.comp_whiskerRight,
      IsIso.hom_inv_id, Sesquicategory.id_whiskerRight, Category.id_comp]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.map f ◁₂ α.nat g), ← Sesquicategory.whiskerLeft_comp,
      IsIso.hom_inv_id, Sesquicategory.whiskerLeft_id, Category.id_comp]
    simp
  nat_naturality φ := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (α.nat_naturality φ).symm

@[simp] lemma PseudoTwoTrans.toLaxTwoTrans_app {F G : TwoFunctor C D}
    (α : PseudoTwoTrans F G) (A : C) : α.toLaxTwoTrans.app A = α.app A := rfl

@[simp] lemma PseudoTwoTrans.toLaxTwoTrans_nat {F G : TwoFunctor C D}
    (α : PseudoTwoTrans F G) {A B : C} (f : A ⟶ B) :
    α.toLaxTwoTrans.nat f = inv (α.nat f) := rfl

/-- Each arrow-component of `α.toLaxTwoTrans` is vertically invertible. -/
instance PseudoTwoTrans.instIsIsoToLaxTwoTransNat {F G : TwoFunctor C D}
    (α : PseudoTwoTrans F G) {A B : C} (f : A ⟶ B) : IsIso (α.toLaxTwoTrans.nat f) := by
  change IsIso (inv (α.nat f))
  infer_instance

/-- Convert a `LaxTwoTrans` whose arrow-components are vertically invertible into a
`PseudoTwoTrans` by inverting each `α.nat f`. -/
noncomputable def LaxTwoTrans.toPseudoTwoTrans {F G : TwoFunctor C D}
    (α : LaxTwoTrans F G) (h : ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f)) :
    PseudoTwoTrans F G where
  app := α.app
  nat f := @inv _ _ _ _ (α.nat f) (h f)
  nat_id A := by
    let _ := h (𝟙 A)
    apply IsIso.inv_eq_of_hom_inv_id
    rw [α.nat_id]
    simp
  nat_comp {A B E'} f g := by
    let _ := h f
    let _ := h g
    let _ := h (f ≫ g)
    apply IsIso.inv_eq_of_hom_inv_id
    rw [α.nat_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.map f ◁₂ α.nat g), ← Sesquicategory.whiskerLeft_comp,
      IsIso.hom_inv_id, Sesquicategory.whiskerLeft_id, Category.id_comp]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α.nat f ▷₂ G.map g), ← Sesquicategory.comp_whiskerRight,
      IsIso.hom_inv_id, Sesquicategory.id_whiskerRight, Category.id_comp]
    simp
  nat_naturality {A B f f'} φ := by
    let _ := h f
    let _ := h f'
    change (F.map₂ φ ▷₂ α.app B) ≫ inv (α.nat f') = inv (α.nat f) ≫ (α.app A ◁₂ G.map₂ φ)
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (α.nat_naturality φ).symm
  isIso_nat f := by
    let _ := h f
    change IsIso (inv (α.nat f))
    infer_instance

@[simp] lemma LaxTwoTrans.toPseudoTwoTrans_app {F G : TwoFunctor C D}
    (α : LaxTwoTrans F G) (h : ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f)) (A : C) :
    (α.toPseudoTwoTrans h).app A = α.app A := rfl

@[simp] lemma LaxTwoTrans.toPseudoTwoTrans_nat {F G : TwoFunctor C D}
    (α : LaxTwoTrans F G) (h : ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f))
    {A B : C} (f : A ⟶ B) :
    (α.toPseudoTwoTrans h).nat f = @inv _ _ _ _ (α.nat f) (h f) := rfl

@[simp] lemma PseudoTwoTrans.toPseudoTwoTrans_toLaxTwoTrans {F G : TwoFunctor C D}
    (α : PseudoTwoTrans F G)
    (h : ∀ {A B : C} (f : A ⟶ B), IsIso (α.toLaxTwoTrans.nat f)) :
    α.toLaxTwoTrans.toPseudoTwoTrans h = α := by
  refine PseudoTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  change @inv _ _ _ _ (α.toLaxTwoTrans.nat f) (h f) = eqToHom rfl ≫ α.nat f ≫ eqToHom rfl
  have heq : @inv _ _ _ _ (α.toLaxTwoTrans.nat f) (h f) =
      @inv _ _ _ _ (inv (α.nat f)) inferInstance := rfl
  rw [heq, IsIso.inv_inv, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

@[simp] lemma LaxTwoTrans.toLaxTwoTrans_toPseudoTwoTrans {F G : TwoFunctor C D}
    (α : LaxTwoTrans F G) (h : ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f)) :
    (α.toPseudoTwoTrans h).toLaxTwoTrans = α := by
  refine LaxTwoTrans.ext (fun _ => rfl) (fun f => ?_)
  let _ := h f
  change @inv _ _ _ _ ((α.toPseudoTwoTrans h).nat f)
      ((α.toPseudoTwoTrans h).isIso_nat f) = eqToHom rfl ≫ α.nat f ≫ eqToHom rfl
  have heq : @inv _ _ _ _ ((α.toPseudoTwoTrans h).nat f)
        ((α.toPseudoTwoTrans h).isIso_nat f) =
      @inv _ _ _ _ (inv (α.nat f)) inferInstance := rfl
  rw [heq, IsIso.inv_inv, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Non-global `Category` on `TwoFunctor C D` with lax $2$-natural transformations as $2$-cells. -/
@[instance_reducible]
def instCategoryTwoFunctorLax : Category (TwoFunctor C D) where
  Hom F G := LaxTwoTrans F G
  id F := LaxTwoTrans.id F
  comp α β := α.vcomp β
  id_comp := LaxTwoTrans.vcomp_id_left
  comp_id := LaxTwoTrans.vcomp_id_right
  assoc := LaxTwoTrans.vcomp_assoc

/-! ## Lax modifications and the canonical lax interchanger -/

/-- A **lax modification** `Γ : α ⟶ β` between lax $2$-natural transformations `α β : F ⟶ G`
consists of component $2$-cells `Γ.app A : α.app A ⟶ β.app A` compatible with lax naturality
squares. -/
@[ext]
structure LaxTwoModification {F G : TwoFunctor C D} (α β : LaxTwoTrans F G) where
  /-- Component $2$-cell at each $0$-cell `A : C`. -/
  app (A : C) : α.app A ⟶ β.app A
  /-- Lax modification naturality along every $1$-cell `f : A ⟶ B`. -/
  nat {A B : C} (f : A ⟶ B) :
    (app A ▷₂ G.map f) ≫ β.nat f = α.nat f ≫ (F.map f ◁₂ app B) := by cat_disch

namespace LaxTwoModification

attribute [reassoc (attr := simp)] nat

variable {F G H : TwoFunctor C D}

/-- Identity modification on a lax $2$-natural transformation. -/
@[simps]
def id (α : LaxTwoTrans F G) : LaxTwoModification α α where app A := 𝟙 (α.app A)

/-- Vertical composition of lax modifications. -/
@[simps]
def vcomp {α β γ : LaxTwoTrans F G}
    (Γ : LaxTwoModification α β) (Δ : LaxTwoModification β γ) : LaxTwoModification α γ where
  app A := Γ.app A ≫ Δ.app A
  nat {A B} f := by
    rw [Sesquicategory.comp_whiskerRight_assoc, Δ.nat f, ← Category.assoc, Γ.nat f,
      Category.assoc, Sesquicategory.whiskerLeft_comp]

end LaxTwoModification

/-- Vertical `Category` instance on `LaxTwoTrans F G` with `LaxTwoModification` as $3$-cells. -/
@[instance_reducible]
instance LaxTwoTrans.instCategoryLaxTwoTrans {F G : TwoFunctor C D} :
    Category (LaxTwoTrans F G) where
  Hom α β := LaxTwoModification α β
  id := LaxTwoModification.id
  comp := LaxTwoModification.vcomp

namespace LaxTwoModification

variable {F G H : TwoFunctor C D}

@[ext] lemma hom_ext {α β : LaxTwoTrans F G} {Γ Δ : α ⟶ β}
    (h : ∀ A : C, Γ.app A = Δ.app A) : Γ = Δ := LaxTwoModification.ext (funext h)

@[simp] lemma id_hom_app (α : LaxTwoTrans F G) (A : C) :
    (𝟙 α : α ⟶ α).app A = 𝟙 (α.app A) := rfl

@[simp] lemma comp_app {α β γ : LaxTwoTrans F G} (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C) :
    (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

@[simp] lemma eqToHom_app {α β : LaxTwoTrans F G} (h : α = β) (A : C) :
    (eqToHom h : α ⟶ β).app A = eqToHom (congrArg (fun τ : LaxTwoTrans F G => τ.app A) h) := by
  cases h; rfl

/-- Construct a lax modification isomorphism from object-wise $2$-isomorphisms. -/
@[simps]
def isoMk {α β : LaxTwoTrans F G} (app : ∀ A : C, α.app A ≅ β.app A)
    (nat : ∀ {A B : C} (f : A ⟶ B),
      ((app A).hom ▷₂ G.map f) ≫ β.nat f = α.nat f ≫ (F.map f ◁₂ (app B).hom)) :
    α ≅ β where
  hom := ⟨fun A => (app A).hom, nat⟩
  inv :=
    { app := fun A => (app A).inv
      nat := @fun A B f => by
        calc
          ((app A).inv ▷₂ G.map f) ≫ α.nat f
              = ((app A).inv ▷₂ G.map f) ≫ (α.nat f ≫ (F.map f ◁₂ (app B).hom)) ≫
                  (F.map f ◁₂ (app B).inv) := by
                rw [Category.assoc (α.nat f), ← Sesquicategory.whiskerLeft_comp,
                  Iso.hom_inv_id, Sesquicategory.whiskerLeft_id, Category.comp_id]
          _ = ((app A).inv ▷₂ G.map f) ≫ (((app A).hom ▷₂ G.map f) ≫ β.nat f) ≫
                (F.map f ◁₂ (app B).inv) := by rw [← nat f]
          _ = β.nat f ≫ (F.map f ◁₂ (app B).inv) := by
                rw [← Category.assoc ((app A).inv ▷₂ G.map f),
                  ← Category.assoc ((app A).inv ▷₂ G.map f),
                  ← Sesquicategory.comp_whiskerRight, Iso.inv_hom_id,
                  Sesquicategory.id_whiskerRight, Category.id_comp] }
  hom_inv_id := by ext A; exact (app A).hom_inv_id
  inv_hom_id := by ext A; exact (app A).inv_hom_id

/-- A lax modification whose components are pointwise $2$-isomorphisms is an isomorphism. -/
lemma isIso_of_isIso_app {α β : LaxTwoTrans F G} (Γ : α ⟶ β)
    (h : ∀ A : C, IsIso (Γ.app A)) : IsIso Γ := by
  let e : α ≅ β := isoMk (fun A => @asIso _ _ _ _ (Γ.app A) (h A)) Γ.nat
  have he : e.hom = Γ := by ext A; rfl
  rw [← he]; infer_instance

/-- Horizontal composition of lax modifications along `LaxTwoTrans.vcomp`. -/
def hComp₃ {α α' : LaxTwoTrans F G} {β β' : LaxTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') : α.vcomp β ⟶ α'.vcomp β' where
  app A := Γ.app A ·₂ Δ.app A
  nat {A B} f := by
    dsimp only [LaxTwoTrans.vcomp]
    simp only [TwoCategory.hComp₂_def, Sesquicategory.comp_whiskerRight,
      Sesquicategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerRight_whiskerRight_aux,
      ← Category.assoc ((α'.app A ◁₂ Δ.app A) ▷₂ H.map f),
      Sesquicategory.whisker_assoc]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α'.app A ◁₂ (Δ.app A ▷₂ H.map f)),
      ← Sesquicategory.whiskerLeft_comp, Δ.nat f, Sesquicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whiskerLeft_whiskerLeft_aux]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (Γ.app A ▷₂ (β.app A ≫ H.map f)),
      TwoCategory.whisker_exchange (Γ.app A) (β.nat f),
      Category.assoc (α.app A ◁₂ β.nat f), Sesquicategory.whiskerRight_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((α'.app A ≫ G.map f) ◁₂ Δ.app B),
      ← TwoCategory.whisker_exchange (α'.nat f) (Δ.app B),
      Category.assoc (α'.nat f ▷₂ β.app B),
      ← Category.assoc ((Γ.app A ▷₂ G.map f) ▷₂ β.app B),
      ← Sesquicategory.comp_whiskerRight, Γ.nat f, Sesquicategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [whiskerLeft_whiskerRight_aux (F.map f) (Γ.app B) (β.app B),
      whiskerLeft_whiskerLeft_aux]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp] lemma hComp₃_app {α α' : LaxTwoTrans F G} {β β' : LaxTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C) : (hComp₃ Γ Δ).app A = Γ.app A ·₂ Δ.app A := rfl

/-- Left whiskering of a lax modification by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : LaxTwoTrans G G'} (Φ : β ⟶ β') :
    LaxTwoTrans.whiskerLeft F β ⟶ LaxTwoTrans.whiskerLeft F β' where
  app A := Φ.app (F.obj A)
  nat f := Φ.nat (F.map f)

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : LaxTwoTrans G G'} (Φ : β ⟶ β') (A : C) :
    (whiskerLeft F Φ).app A = Φ.app (F.obj A) := rfl

/-- Right whiskering of a lax modification by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} {α α' : LaxTwoTrans F F'}
    (Γ : α ⟶ α') (H : TwoFunctor D E) :
    LaxTwoTrans.whiskerRight α H ⟶ LaxTwoTrans.whiskerRight α' H where
  app A := H.map₂ (Γ.app A)
  nat {A B} f := by
    have h :
        (H.map₂ (Γ.app A) ▷₂ H.map (F'.map f)) ≫
            (eqToHom (H.map_comp (α'.app A) (F'.map f)).symm ≫ H.map₂ (α'.nat f) ≫
              eqToHom (H.map_comp (F.map f) (α'.app B))) =
          (eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (F.map f) (α.app B))) ≫
            (H.map (F.map f) ◁₂ H.map₂ (Γ.app B)) := by
      have hl : H.map₂ (Γ.app A) ▷₂ H.map (F'.map f) =
          eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (Γ.app A ▷₂ F'.map f) ≫
            eqToHom (H.map_comp (α'.app A) (F'.map f)) := by
        rw [H.map₂_whiskerRight]; simp [Category.assoc]
      have hr : H.map (F.map f) ◁₂ H.map₂ (Γ.app B) =
          eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (F.map f ◁₂ Γ.app B) ≫
            eqToHom (H.map_comp (F.map f) (α'.app B)) := by
        rw [H.map₂_whiskerLeft]; simp [Category.assoc]
      rw [hl, hr]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← H.map₂_comp_assoc, Γ.nat f, H.map₂_comp_assoc]
    exact h

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D} {α α' : LaxTwoTrans F F'}
    (Γ : α ⟶ α') (H : TwoFunctor D E) (A : C) :
    (whiskerRight Γ H).app A = H.map₂ (Γ.app A) := rfl

section MathlibBridge

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert a `LaxTwoModification` into Mathlib's `Oplax.LaxTrans.Modification`. -/
def toMathlib {α β : LaxTwoTrans F G} (Γ : LaxTwoModification α β) :
    @Oplax.LaxTrans.Modification C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor α.toMathlib β.toMathlib where
  app := Γ.app
  naturality := Γ.nat

/-- Convert Mathlib's `Oplax.LaxTrans.Modification` into a `LaxTwoModification`. -/
def ofMathlib {α β : LaxTwoTrans F G}
    (Γ : @Oplax.LaxTrans.Modification C (TwoCategory.toBicategory C) D
      (TwoCategory.toBicategory D) F.toOplaxFunctor G.toOplaxFunctor
      α.toMathlib β.toMathlib) : LaxTwoModification α β where
  app A := (Γ.app A : α.app A ⟶ β.app A)
  nat f := Γ.naturality f

@[simp] lemma ofMathlib_toMathlib {α β : LaxTwoTrans F G} (Γ : LaxTwoModification α β) :
    ofMathlib Γ.toMathlib = Γ := rfl

@[simp] lemma toMathlib_ofMathlib {α β : LaxTwoTrans F G}
    (Γ : @Oplax.LaxTrans.Modification C (TwoCategory.toBicategory C) D
      (TwoCategory.toBicategory D) F.toOplaxFunctor G.toOplaxFunctor
      α.toMathlib β.toMathlib) :
    (ofMathlib Γ).toMathlib = Γ := rfl

end MathlibBridge

end LaxTwoModification

namespace LaxTwoTrans

/-- Canonical lax interchanger modification for composable lax $2$-natural transformations:
`(laxInterchange α β).app A = β.nat (α.app A)` definitionally (`rfl`). -/
def laxInterchange {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : LaxTwoTrans F F') (β : LaxTwoTrans G G') :
    (LaxTwoTrans.whiskerLeft F β).vcomp (LaxTwoTrans.whiskerRight α G') ⟶
      (LaxTwoTrans.whiskerRight α G).vcomp (LaxTwoTrans.whiskerLeft F' β) where
  app A := β.nat (α.app A)
  nat {A B} f := by
    have h :
        (β.nat (α.app A) ▷₂ G'.map (F'.map f)) ≫
            (eqToHom (Category.assoc (G.map (α.app A)) (β.app (F'.obj A))
                (G'.map (F'.map f))) ≫
              (G.map (α.app A) ◁₂ β.nat (F'.map f)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (G.map (F'.map f))
                (β.app (F'.obj B))).symm ≫
              ((eqToHom (G.map_comp (α.app A) (F'.map f)).symm ≫ G.map₂ (α.nat f) ≫
                eqToHom (G.map_comp (F.map f) (α.app B))) ▷₂ β.app (F'.obj B)) ≫
              eqToHom (Category.assoc (G.map (F.map f)) (G.map (α.app B))
                (β.app (F'.obj B)))) =
          (eqToHom (Category.assoc (β.app (F.obj A)) (G'.map (α.app A))
                (G'.map (F'.map f))) ≫
              (β.app (F.obj A) ◁₂ (eqToHom (G'.map_comp (α.app A) (F'.map f)).symm ≫
                G'.map₂ (α.nat f) ≫ eqToHom (G'.map_comp (F.map f) (α.app B)))) ≫
              eqToHom (Category.assoc (β.app (F.obj A)) (G'.map (F.map f))
                (G'.map (α.app B))).symm ≫
              (β.nat (F.map f) ▷₂ G'.map (α.app B)) ≫
              eqToHom (Category.assoc (G.map (F.map f)) (β.app (F.obj B))
                (G'.map (α.app B)))) ≫
            (G.map (F.map f) ◁₂ β.nat (α.app B)) := by
      simp only [Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
        Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom, Category.assoc,
        eqToHom_trans_assoc]
      have hL :
          (β.nat (α.app A) ▷₂ G'.map (F'.map f)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (β.app (F'.obj A))
                (G'.map (F'.map f))) ≫
              (G.map (α.app A) ◁₂ β.nat (F'.map f)) =
            eqToHom (by rw [G'.map_comp, Category.assoc]) ≫
              β.nat (α.app A ≫ F'.map f) ≫
              eqToHom (by rw [← Category.assoc, ← G.map_comp]) := by
        rw [β.nat_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      have hL' : ∀ {Z : G.obj (F.obj A) ⟶ G'.obj (F'.obj B)}
          (k : G.map (α.app A) ≫ (G.map (F'.map f) ≫ β.app (F'.obj B)) ⟶ Z),
          (β.nat (α.app A) ▷₂ G'.map (F'.map f)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (β.app (F'.obj A))
                (G'.map (F'.map f))) ≫
              (G.map (α.app A) ◁₂ β.nat (F'.map f)) ≫ k =
            eqToHom (by rw [G'.map_comp, Category.assoc]) ≫
              β.nat (α.app A ≫ F'.map f) ≫
              eqToHom (by rw [← Category.assoc, ← G.map_comp]) ≫ k := by
        intro Z k
        rw [← Category.assoc (eqToHom _) (G.map (α.app A) ◁₂ β.nat (F'.map f)) k,
          ← Category.assoc (β.nat (α.app A) ▷₂ G'.map (F'.map f)) _ k, hL]
        simp only [Category.assoc]
      have hR :
          (β.nat (F.map f) ▷₂ G'.map (α.app B)) ≫
              eqToHom (Category.assoc (G.map (F.map f)) (β.app (F.obj B))
                (G'.map (α.app B))) ≫
              (G.map (F.map f) ◁₂ β.nat (α.app B)) =
            eqToHom (by rw [G'.map_comp, Category.assoc]) ≫
              β.nat (F.map f ≫ α.app B) ≫
              eqToHom (by rw [← Category.assoc, ← G.map_comp]) := by
        rw [β.nat_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      rw [hL']
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (β.nat (α.app A ≫ F'.map f)), ← β.nat_naturality (α.nat f)]
      simp only [Category.assoc]
      rw [hR]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    exact h

@[simp] lemma laxInterchange_app {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : LaxTwoTrans F F') (β : LaxTwoTrans G G') (A : C) :
    (laxInterchange α β).app A = β.nat (α.app A) := rfl

end LaxTwoTrans

end LaxTransformations

/-! ## The lax Gray-category `TwoCatLax` -/

/-- Wrapper around `TwoCat.{u}` carrying the canonical `LaxGrayCategory` structure with
lax $2$-natural transformations as $2$-cells and lax modifications as $3$-cells. -/
structure TwoCatLax : Type (u + 1) where
  /-- Underlying small strict $2$-category. -/
  toTwoCat : TwoCat.{u}

namespace TwoCatLax

/-- Construct a bundled `TwoCatLax` from a type equipped with `TwoCategory.{u, u}`. -/
def of (C : Type u) [TwoCategory.{u, u} C] : TwoCatLax.{u} := ⟨TwoCat.of C⟩

@[simp] lemma of_toTwoCat (C : Type u) [TwoCategory.{u, u} C] :
    (of C).toTwoCat = TwoCat.of C := rfl

/-- $1$-cells of `TwoCatLax`: strict $2$-functors between the underlying small $2$-categories,
wrapped so `Category (C ⟶ D)` does not collide with `instCategoryTwoFunctor` (`OplaxTwoTrans`). -/
@[ext]
structure Hom (C D : TwoCatLax.{u}) : Type u where
  /-- Underlying strict $2$-functor. -/
  toTwoFunctor : C.toTwoCat ⟶ D.toTwoCat

/-- Underlying `Category` on `TwoCatLax.{u}` with strict $2$-functors as $1$-cells. -/
@[instance_reducible]
instance instCategoryTwoCatLax : Category.{u} TwoCatLax.{u} where
  Hom := Hom
  id C := ⟨𝟙 C.toTwoCat⟩
  comp F G := ⟨F.toTwoFunctor ≫ G.toTwoFunctor⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_toTwoFunctor (C : TwoCatLax.{u}) :
    (𝟙 C : C ⟶ C).toTwoFunctor = 𝟙 C.toTwoCat := rfl

@[simp] lemma comp_toTwoFunctor {C D E : TwoCatLax.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toTwoFunctor = F.toTwoFunctor ≫ G.toTwoFunctor := rfl

/-- Universe-polymorphic nontriviality of `TwoCatLax.{u}`. -/
instance instNontrivial : Nontrivial TwoCatLax.{u} :=
  ⟨⟨⟨TwoCat.terminal⟩, ⟨TwoCat.walkArrowTwoCat⟩, fun h => by
    have hT := congrArg (fun X : TwoCatLax.{u} => X.toTwoCat) h
    have hc : ULift.{u} PUnit.{1} = TwoCat.WalkArrow.{u} := congrArg TwoCat.Carrier hT
    let _ : Subsingleton TwoCat.WalkArrow.{u} :=
      hc ▸ (inferInstance : Subsingleton (ULift.{u} PUnit.{1}))
    have heq : (⟨⟨true⟩⟩ : TwoCat.WalkArrow.{u}) = ⟨⟨false⟩⟩ := Subsingleton.elim _ _
    exact Bool.noConfusion (congrArg (fun x => x.toBool.down) heq)⟩⟩

/-- Hom-category on `C ⟶ D` in `TwoCatLax.{u}` with `LaxTwoTrans` as $2$-cells. -/
@[instance_reducible]
instance instCategoryHom (C D : TwoCatLax.{u}) : Category.{u} (C ⟶ D) where
  Hom F G := LaxTwoTrans F.toTwoFunctor G.toTwoFunctor
  id F := LaxTwoTrans.id F.toTwoFunctor
  comp α β := α.vcomp β
  id_comp := LaxTwoTrans.vcomp_id_left
  comp_id := LaxTwoTrans.vcomp_id_right
  assoc := LaxTwoTrans.vcomp_assoc

/-- Vertical $3$-cell category on `F ⟶ G` in `TwoCatLax.{u}` with `LaxTwoModification` as
$3$-cells. -/
@[instance_reducible]
instance instCategoryCell {C D : TwoCatLax.{u}} (F G : C ⟶ D) : Category.{u} (F ⟶ G) :=
  LaxTwoTrans.instCategoryLaxTwoTrans

private lemma eq_of_heq_hom {C : Type u₁} [Category.{v₁} C] {X₁ X₂ Y₁ Y₂ : C}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (h : HEq f g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX; subst hY; simp [eq_of_heq h]

private lemma eqToHom_conj_ext {C D : TwoCatLax.{u}} {F₁ F₂ F₃ F₄ : C ⟶ D}
    {β : F₁ ⟶ F₄} (h₁ : F₁ = F₂) (α : F₂ ⟶ F₃) (h₂ : F₃ = F₄)
    (happ : ∀ A : C.toTwoCat, HEq (β.app A) (α.app A))
    (hnat : ∀ {A B : C.toTwoCat} (f : A ⟶ B), HEq (β.nat f) (α.nat f)) :
    β = eqToHom h₁ ≫ α ≫ eqToHom h₂ := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact LaxTwoTrans.ext (fun A => eq_of_heq (happ A)) (fun {A B} f =>
    eq_of_heq_hom (congrArg (· ≫ F₃.toTwoFunctor.map f) (eq_of_heq (happ A)))
      (congrArg (F₁.toTwoFunctor.map f ≫ ·) (eq_of_heq (happ B))) (hnat f))

/-- Canonical `Sesquicategory` instance on `TwoCatLax.{u}` with lax $2$-natural transformations
as $2$-cells. -/
@[instance_reducible]
instance instSesquicategoryTwoCatLax : Sesquicategory.{u, u} TwoCatLax.{u} where
  toCategory := instCategoryTwoCatLax
  homCategory := instCategoryHom
  whiskerLeft := @fun _ _ _ F _ _ β => LaxTwoTrans.whiskerLeft F.toTwoFunctor β
  whiskerRight := @fun _ _ _ _ _ α H => LaxTwoTrans.whiskerRight α H.toTwoFunctor
  whiskerLeft_id := @fun _ _ _ F G => by
    refine LaxTwoTrans.ext (fun _ => rfl) (fun {A B} f => ?_)
    have h : (LaxTwoTrans.id G.toTwoFunctor).nat (F.toTwoFunctor.map f) =
        eqToHom (rfl : 𝟙 (G.toTwoFunctor.obj (F.toTwoFunctor.obj A)) ≫
            G.toTwoFunctor.map (F.toTwoFunctor.map f) = _) ≫
          eqToHom ((Category.id_comp (G.toTwoFunctor.map (F.toTwoFunctor.map f))).trans
            (Category.comp_id (G.toTwoFunctor.map (F.toTwoFunctor.map f))).symm) ≫
          eqToHom (rfl : G.toTwoFunctor.map (F.toTwoFunctor.map f) ≫
            𝟙 (G.toTwoFunctor.obj (F.toTwoFunctor.obj B)) = _) := by
      rw [LaxTwoTrans.id_nat_apply]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    exact h
  whiskerLeft_comp := @fun _ _ _ _ _ _ _ _ _ => rfl
  id_whiskerRight := @fun _ _ _ F H => by
    refine LaxTwoTrans.ext (fun A => H.toTwoFunctor.map_id (F.toTwoFunctor.obj A))
      (fun {A B} f => ?_)
    have h :
        eqToHom (H.toTwoFunctor.map_comp (𝟙 (F.toTwoFunctor.obj A)) (F.toTwoFunctor.map f)).symm ≫
            H.toTwoFunctor.map₂ ((LaxTwoTrans.id F.toTwoFunctor).nat f) ≫
            eqToHom (H.toTwoFunctor.map_comp (F.toTwoFunctor.map f) (𝟙 (F.toTwoFunctor.obj B))) =
          eqToHom (by rw [H.toTwoFunctor.map_id]) ≫
            eqToHom ((Category.id_comp (H.toTwoFunctor.map (F.toTwoFunctor.map f))).trans
              (Category.comp_id (H.toTwoFunctor.map (F.toTwoFunctor.map f))).symm) ≫
            eqToHom (by rw [H.toTwoFunctor.map_id]) := by
      rw [LaxTwoTrans.id_nat_apply]
      simp [H.toTwoFunctor.map₂_eqToHom, eqToHom_trans]
    exact h
  comp_whiskerRight := @fun _ _ _ _ _ _ α β H => by
    exact LaxTwoTrans.ext (fun A => H.toTwoFunctor.map_comp (α.app A) (β.app A))
      (fun f => LaxTwoTrans.map₂_vcomp_nat α β H.toTwoFunctor f)
  id_whiskerLeft := @fun _ _ _ _ α => by
    exact eqToHom_conj_ext _ α _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  whiskerRight_id := @fun _ _ F F' α => by
    exact eqToHom_conj_ext _ α _ (fun _ => HEq.rfl) (fun {X Y} f => by
      have h : eqToHom (rfl : α.app X ≫ F'.toTwoFunctor.map f = _).symm ≫
          α.nat f ≫ eqToHom (rfl : F.toTwoFunctor.map f ≫ α.app Y = _) = α.nat f := by
        simp
      exact heq_of_eq h)
  comp_whiskerLeft := @fun _ _ _ _ _ _ _ _ _ => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  whiskerRight_comp := @fun _ _ _ _ F F' α G H => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun {X Y} f => by
      have h :
          eqToHom (by rw [G.toTwoFunctor.map_comp, H.toTwoFunctor.map_comp] :
              H.toTwoFunctor.map (G.toTwoFunctor.map (α.app X ≫ F'.toTwoFunctor.map f)) = _).symm ≫
            H.toTwoFunctor.map₂ (G.toTwoFunctor.map₂ (α.nat f)) ≫
            eqToHom (by rw [G.toTwoFunctor.map_comp, H.toTwoFunctor.map_comp] :
              H.toTwoFunctor.map (G.toTwoFunctor.map (F.toTwoFunctor.map f ≫ α.app Y)) = _) =
          eqToHom (H.toTwoFunctor.map_comp (G.toTwoFunctor.map (α.app X))
              (G.toTwoFunctor.map (F'.toTwoFunctor.map f))).symm ≫
            H.toTwoFunctor.map₂ (eqToHom (G.toTwoFunctor.map_comp (α.app X)
                (F'.toTwoFunctor.map f)).symm ≫
              G.toTwoFunctor.map₂ (α.nat f) ≫
              eqToHom (G.toTwoFunctor.map_comp (F.toTwoFunctor.map f) (α.app Y))) ≫
            eqToHom (H.toTwoFunctor.map_comp (G.toTwoFunctor.map (F.toTwoFunctor.map f))
              (G.toTwoFunctor.map (α.app Y))) := by
        simp [H.toTwoFunctor.map₂_comp, H.toTwoFunctor.map₂_eqToHom, eqToHom_trans_assoc,
          eqToHom_trans]
      exact heq_of_eq h)
  whisker_assoc := @fun _ _ _ _ _ _ _ _ _ => by
    exact eqToHom_conj_ext _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp] lemma whiskerLeft_twoCatLax_app {C D E : TwoCatLax.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    (β : G ⟶ G') (A : C.toTwoCat) : (F ◁₂ β).app A = β.app (F.toTwoFunctor.obj A) := rfl

@[simp] lemma whiskerRight_twoCatLax_app {C D E : TwoCatLax.{u}} {F F' : C ⟶ D}
    (α : F ⟶ F') (H : D ⟶ E) (A : C.toTwoCat) :
    (α ▷₂ H).app A = H.toTwoFunctor.map (α.app A) := rfl

private lemma heq_of_eq_conj {C : Type u₁} [Category.{v₁} C] {X₁ X₂ Y₁ Y₂ : C}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {hX : X₁ = X₂} {hY : Y₂ = Y₁}
    (h : f = eqToHom hX ≫ g ≫ eqToHom hY) : HEq f g := by
  subst hX; subst hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

private lemma heq_of_eq_conj_rfl {C : Type u₁} [Category.{v₁} C] {X₁ X₁' X₂ Y₁ Y₁' Y₂ : C}
    {f : X₁ ⟶ Y₁} {f' : X₁' ⟶ Y₁'} {g : X₂ ⟶ Y₂} {hX : X₁' = X₂} {hY : Y₂ = Y₁'}
    (h : f' = eqToHom hX ≫ g ≫ eqToHom hY) (hf : HEq f f' := by exact HEq.rfl) :
    HEq f g :=
  hf.trans (heq_of_eq_conj (hX := hX) (hY := hY) h)

private lemma mod_eqToHom_conj_ext {C D : TwoCatLax.{u}} {F G : C ⟶ D}
    {α₁ α₂ α₃ α₄ : F ⟶ G} {Δ : α₁ ⟶ α₄}
    (h₁ : α₁ = α₂) (Γ : α₂ ⟶ α₃) (h₂ : α₃ = α₄)
    (happ : ∀ A : C.toTwoCat, HEq (Δ.app A) (Γ.app A)) :
    Δ = eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact LaxTwoModification.hom_ext (fun A => eq_of_heq (happ A))

private lemma mod_comp2_conj_ext {C D : TwoCatLax.{u}} {F G : C ⟶ D}
    {α₁ α₂ α₃ α₄ α₅ α₆ : F ⟶ G} {Δ : α₁ ⟶ α₆}
    (h₁ : α₁ = α₂) (Γ₁ : α₂ ⟶ α₃) (h₂ : α₃ = α₄) (Γ₂ : α₄ ⟶ α₅) (h₃ : α₅ = α₆)
    (happ : ∀ A : C.toTwoCat, ∃ (p₁ : α₁.app A = α₂.app A) (p₂ : α₃.app A = α₄.app A)
      (p₃ : α₅.app A = α₆.app A),
      Δ.app A = eqToHom p₁ ≫ Γ₁.app A ≫ eqToHom p₂ ≫ Γ₂.app A ≫ eqToHom p₃) :
    Δ = eqToHom h₁ ≫ Γ₁ ≫ eqToHom h₂ ≫ Γ₂ ≫ eqToHom h₃ := by
  subst h₁; subst h₂; subst h₃
  refine LaxTwoModification.hom_ext (fun A => ?_)
  rcases happ A with ⟨p₁, p₂, p₃, hA⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hA ⊢
  exact hA

private lemma mod_hComp₃_id_eqToHom {C D : TwoCatLax.{u}} {F₁ F₃ : C ⟶ D}
    {α β : F₁ ⟶ F₃} (Γ : α ⟶ β)
    (p₁ : F₁ ⟶ F₁) (hp₁ : p₁ = 𝟙 F₁)
    (p₃ : F₃ ⟶ F₃) (hp₃ : p₃ = 𝟙 F₃)
    (h₁ : (p₁ ≫ (α ≫ p₃)) = α)
    (h₂ : β = (p₁ ≫ (β ≫ p₃))) :
    LaxTwoModification.hComp₃ (LaxTwoModification.id p₁)
      (LaxTwoModification.hComp₃ Γ (LaxTwoModification.id p₃)) =
      eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst hp₁; subst hp₃
  refine mod_eqToHom_conj_ext _ Γ _ (fun A => ?_)
  have hf :
      𝟙 (𝟙 (F₁.toTwoFunctor.obj A)) ·₂ (Γ.app A ·₂ 𝟙 (𝟙 (F₃.toTwoFunctor.obj A))) =
        eqToHom (by rw [Category.comp_id, Category.id_comp]) ≫
          Γ.app A ≫
          eqToHom (by rw [Category.comp_id, Category.id_comp]) := by
    rw [TwoCategory.hComp₂_id_left, TwoCategory.hComp₂_id_right]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact heq_of_eq_conj_rfl hf

private lemma mod_whisker_conj_ext {C D : TwoCatLax.{u}} {F₁ F₂ F₃ F₄ : C ⟶ D}
    {δ₁ δ₂ : F₁ ⟶ F₄} (Δ : δ₁ ⟶ δ₂)
    (e₁ : F₁ = F₂) {α β : F₂ ⟶ F₃} (Γ : α ⟶ β) (e₂ : F₃ = F₄)
    (h₁ : δ₁ = eqToHom e₁ ≫ α ≫ eqToHom e₂)
    (h₂ : eqToHom e₁ ≫ β ≫ eqToHom e₂ = δ₂)
    (happ : ∀ A : C.toTwoCat, HEq (Δ.app A) (Γ.app A)) :
    Δ = eqToHom h₁ ≫ (LaxTwoModification.hComp₃ (LaxTwoModification.id (eqToHom e₁ : F₁ ⟶ F₂))
      (LaxTwoModification.hComp₃ Γ (LaxTwoModification.id (eqToHom e₂ : F₃ ⟶ F₄)))) ≫
      eqToHom h₂ := by
  subst e₁; subst e₂
  have hp₁ : ((eqToHom (rfl : F₁ = F₁) : F₁ ⟶ F₁) ≫ (α ≫ (eqToHom (rfl : F₃ = F₃)))) = α := by
    simp
  have hp₂ : β = ((eqToHom (rfl : F₁ = F₁) : F₁ ⟶ F₁) ≫ (β ≫ (eqToHom (rfl : F₃ = F₃)))) := by
    simp
  have hmid := mod_hComp₃_id_eqToHom Γ _ (eqToHom_refl F₁ rfl) _ (eqToHom_refl F₃ rfl) hp₁ hp₂
  rw [hmid, Category.assoc (eqToHom hp₁) (Γ ≫ eqToHom hp₂) (eqToHom h₂),
    ← Category.assoc (eqToHom h₁) (eqToHom hp₁), eqToHom_trans,
    Category.assoc Γ (eqToHom hp₂) (eqToHom h₂), eqToHom_trans]
  exact mod_eqToHom_conj_ext _ Γ _ happ

/-- Canonical `BoxCategory` instance on `TwoCatLax.{u}` with `LaxTwoModification` as $3$-cells. -/
@[instance_reducible]
noncomputable instance instBoxCategoryTwoCatLax : BoxCategory.{u, u, u} TwoCatLax.{u} where
  toSesquicategory := instSesquicategoryTwoCatLax
  cellHomCategory := instCategoryCell
  hComp₃ := @fun _ _ _ _ _ _ _ _ _ Γ Δ => LaxTwoModification.hComp₃ Γ Δ
  whiskerLeft₃ := @fun _ _ _ F _ _ _ _ Φ => LaxTwoModification.whiskerLeft F.toTwoFunctor Φ
  whiskerRight₃ := @fun _ _ _ _ _ _ _ Γ H => LaxTwoModification.whiskerRight Γ H.toTwoFunctor
  hComp₃_id := @fun _ _ _ _ _ α β => by
    apply LaxTwoModification.hom_ext; intro A
    change (𝟙 (α.app A) ·₂ 𝟙 (β.app A)) = 𝟙 (α.app A ≫ β.app A)
    simp [TwoCategory.hComp₂_def]
  hComp₃_id_left := @fun _ _ _ _ _ _ Γ => by
    exact mod_eqToHom_conj_ext _ Γ _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_id_left (Γ.app A)))
  hComp₃_id_right := @fun _ _ _ _ _ _ Γ => by
    exact mod_eqToHom_conj_ext _ Γ _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_id_right (Γ.app A)))
  hComp₃_assoc := @fun _ _ _ _ _ _ _ _ _ _ _ _ Γ Δ Λ => by
    exact mod_eqToHom_conj_ext _ (LaxTwoModification.hComp₃ Γ (LaxTwoModification.hComp₃ Δ Λ)) _
      (fun A => heq_of_eq_conj_rfl (TwoCategory.hComp₂_assoc (Γ.app A) (Δ.app A) (Λ.app A)))
  middle_four_exchange₃ := @fun _ _ _ _ _ _ _ _ _ _ _ Γ Φ Δ Ψ => by
    exact LaxTwoModification.hom_ext (fun A =>
      TwoCategory.middle_four_exchange (Γ.app A) (Φ.app A) (Δ.app A) (Ψ.app A))
  id_whiskerRight₃ := @fun _ _ _ _ _ α H => by
    exact LaxTwoModification.hom_ext (fun A => H.toTwoFunctor.map₂_id (α.app A))
  whiskerLeft₃_id := @fun _ _ _ _ _ _ _ => by exact LaxTwoModification.hom_ext (fun _ => rfl)
  comp_whiskerRight₃ := @fun _ _ _ _ _ _ _ _ Γ Γ' H => by
    exact LaxTwoModification.hom_ext (fun A => H.toTwoFunctor.map₂_comp (Γ.app A) (Γ'.app A))
  whiskerLeft₃_comp := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    exact LaxTwoModification.hom_ext (fun _ => rfl)
  whiskerRight₃_hComp₃ := @fun _ _ _ _ _ _ _ _ _ _ Γ Δ H => by
    exact mod_eqToHom_conj_ext _
      (LaxTwoModification.hComp₃ (LaxTwoModification.whiskerRight Γ H.toTwoFunctor)
        (LaxTwoModification.whiskerRight Δ H.toTwoFunctor))
      _ (fun A => heq_of_eq_conj_rfl (H.toTwoFunctor.map_hComp₂ (Γ.app A) (Δ.app A)))
  whiskerLeft₃_hComp₃ := @fun _ _ _ F _ _ _ _ _ _ _ Φ Ψ => by
    exact mod_eqToHom_conj_ext _
      (LaxTwoModification.hComp₃ (LaxTwoModification.whiskerLeft F.toTwoFunctor Φ)
        (LaxTwoModification.whiskerLeft F.toTwoFunctor Ψ))
      _ (fun _ => HEq.rfl)
  whiskerRight₃_id := @fun _ _ _ _ _ _ Γ => by
    exact mod_whisker_conj_ext _ _ Γ _ _ _ (fun _ => HEq.rfl)
  id_whiskerLeft₃ := @fun _ _ _ _ _ _ Γ => by
    exact mod_whisker_conj_ext _ _ Γ _ _ _ (fun _ => HEq.rfl)
  whiskerRight₃_comp := @fun _ _ _ _ _ _ _ _ Γ G H => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoModification.whiskerRight
        (LaxTwoModification.whiskerRight Γ G.toTwoFunctor) H.toTwoFunctor)
      _ _ _ (fun _ => HEq.rfl)
  comp_whiskerLeft₃ := @fun _ _ _ _ F G _ _ _ _ Γ => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoModification.whiskerLeft F.toTwoFunctor
        (LaxTwoModification.whiskerLeft G.toTwoFunctor Γ))
      _ _ _ (fun _ => HEq.rfl)
  whisker_assoc₃ := @fun _ _ _ _ F _ _ _ _ Φ H => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoModification.whiskerLeft F.toTwoFunctor
        (LaxTwoModification.whiskerRight Φ H.toTwoFunctor))
      _ _ _ (fun _ => HEq.rfl)

@[simp] lemma hComp₃_twoCatLax_app {C D : TwoCatLax.{u}} {F G H : C ⟶ D}
    {α α' : F ⟶ G} {β β' : G ⟶ H} (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C.toTwoCat) :
    (Γ ·₃ Δ).app A = Γ.app A ·₂ Δ.app A := rfl

@[simp] lemma whiskerLeft₃_twoCatLax_app {C D E : TwoCatLax.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    {β β' : G ⟶ G'} (Φ : β ⟶ β') (A : C.toTwoCat) :
    (F ◁₃ Φ).app A = Φ.app (F.toTwoFunctor.obj A) := rfl

@[simp] lemma whiskerRight₃_twoCatLax_app {C D E : TwoCatLax.{u}} {F F' : C ⟶ D}
    {α α' : F ⟶ F'} (Γ : α ⟶ α') (H : D ⟶ E) (A : C.toTwoCat) :
    (Γ ▷₃ H).app A = H.toTwoFunctor.map₂ (Γ.app A) := rfl

/-- Canonical `LaxGrayCategory` instance on `TwoCatLax.{u}`, whose lax interchangers satisfy
`(LaxGrayCategory.laxInterchange α β).app A = β.nat (α.app A)` definitionally (`rfl`). -/
@[instance_reducible]
noncomputable instance instLaxGrayCategoryTwoCatLax : LaxGrayCategory.{u, u, u} TwoCatLax.{u} where
  toBoxCategory := instBoxCategoryTwoCatLax
  laxInterchange := @fun _ _ _ _ _ _ _ α β => LaxTwoTrans.laxInterchange α β
  laxInterchange_id_left := @fun _ _ _ F g g' β => by
    exact mod_eqToHom_conj_ext _ (𝟙 _) _ (fun A => by
      have h : β.nat (𝟙 (F.toTwoFunctor.obj A)) =
          eqToHom (by rw [g'.toTwoFunctor.map_id, Category.comp_id]) ≫
            𝟙 (β.app (F.toTwoFunctor.obj A)) ≫
            eqToHom (by rw [g.toTwoFunctor.map_id, Category.id_comp]) := by
        rw [β.nat_id (F.toTwoFunctor.obj A)]; simp
      exact heq_of_eq_conj_rfl h)
  laxInterchange_id_right := @fun _ _ _ _ _ α G => by
    exact mod_eqToHom_conj_ext _ (𝟙 _) _ (fun A => by
      have h : (LaxTwoTrans.id G.toTwoFunctor).nat (α.app A) =
          eqToHom (Category.id_comp (G.toTwoFunctor.map (α.app A))) ≫
            𝟙 (G.toTwoFunctor.map (α.app A)) ≫
            eqToHom (Category.comp_id (G.toTwoFunctor.map (α.app A))).symm := by
        rw [LaxTwoTrans.id_nat_apply]; simp
      exact heq_of_eq_conj_rfl h)
  laxInterchange_comp_left := @fun _ _ _ f _ _ g g' α α' β => by
    exact mod_comp2_conj_ext _ _ _ _ _ (fun A => ⟨_, _, _, by
      have h0 : β.nat (α.app A ≫ α'.app A) =
          eqToHom (by rw [g'.toTwoFunctor.map_comp, ← Category.assoc] :
              β.app (f.toTwoFunctor.obj A) ≫ g'.toTwoFunctor.map (α.app A ≫ α'.app A) = _) ≫
            (β.nat (α.app A) ·₂ 𝟙 (g'.toTwoFunctor.map (α'.app A))) ≫
            eqToHom (Category.assoc (g.toTwoFunctor.map (α.app A)) _
              (g'.toTwoFunctor.map (α'.app A))) ≫
            (𝟙 (g.toTwoFunctor.map (α.app A)) ·₂ β.nat (α'.app A)) ≫
            eqToHom (by rw [← Category.assoc, ← g.toTwoFunctor.map_comp] :
              _ = g.toTwoFunctor.map (α.app A ≫ α'.app A) ≫ β.app _) := by
        rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂, β.nat_comp (α.app A) (α'.app A)]
      exact h0⟩)
  laxInterchange_comp_right := @fun _ _ _ f f' g _ g'' α β β' => by
    exact mod_comp2_conj_ext _ _ _ _ _ (fun A => ⟨_, _, _, by
      have h0 : (β.vcomp β').nat (α.app A) =
          eqToHom (Category.assoc (β.app (f.toTwoFunctor.obj A))
              (β'.app (f.toTwoFunctor.obj A)) (g''.toTwoFunctor.map (α.app A))) ≫
            (𝟙 (β.app (f.toTwoFunctor.obj A)) ·₂ β'.nat (α.app A)) ≫
            eqToHom (Category.assoc (β.app (f.toTwoFunctor.obj A)) _
              (β'.app (f'.toTwoFunctor.obj A))).symm ≫
            (β.nat (α.app A) ·₂ 𝟙 (β'.app (f'.toTwoFunctor.obj A))) ≫
            eqToHom (Category.assoc (g.toTwoFunctor.map (α.app A))
              (β.app (f'.toTwoFunctor.obj A)) (β'.app (f'.toTwoFunctor.obj A))) := by
        rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]; rfl
      exact h0⟩)
  laxInterchange_whiskerLeft := @fun _ _ _ _ f _ _ _ _ β γ => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoModification.whiskerLeft f.toTwoFunctor (LaxTwoTrans.laxInterchange β γ))
      _ _ _ (fun _ => HEq.rfl)
  laxInterchange_whiskerRight := @fun _ _ _ _ _ _ _ _ α β h => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoModification.whiskerRight (LaxTwoTrans.laxInterchange α β) h.toTwoFunctor)
      _ _ _ (fun A =>
        heq_of_eq_conj_rfl (rfl : (LaxTwoTrans.whiskerRight β h.toTwoFunctor).nat (α.app A) = _))
  laxInterchange_medial := @fun _ _ _ _ _ _ α g _ _ γ => by
    exact mod_whisker_conj_ext _ _
      (LaxTwoTrans.laxInterchange α (LaxTwoTrans.whiskerLeft g.toTwoFunctor γ))
      _ _ _ (fun _ => HEq.rfl)
  laxInterchange_natural_left := @fun _ _ _ f f' g g' _ _ Γ β => by
    apply LaxTwoModification.hom_ext; intro x
    change (𝟙 (β.app (f.toTwoFunctor.obj x)) ·₂ g'.toTwoFunctor.map₂ (Γ.app x)) ≫ β.nat _ =
      β.nat _ ≫ (g.toTwoFunctor.map₂ (Γ.app x) ·₂ 𝟙 (β.app (f'.toTwoFunctor.obj x)))
    rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]
    exact β.nat_naturality (Γ.app x)
  laxInterchange_natural_right := @fun _ _ _ f f' g g' α _ _ Δ => by
    apply LaxTwoModification.hom_ext; intro x
    change (Δ.app (f.toTwoFunctor.obj x) ·₂ 𝟙 (g'.toTwoFunctor.map (α.app x))) ≫ _ =
      _ ≫ (𝟙 (g.toTwoFunctor.map (α.app x)) ·₂ Δ.app (f'.toTwoFunctor.obj x))
    rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂]
    exact Δ.nat (α.app x)

@[simp] lemma laxInterchange_twoCatLax_app {C D E : TwoCatLax.{u}}
    {F F' : C ⟶ D} {G G' : D ⟶ E} (α : F ⟶ F') (β : G ⟶ G') (A : C.toTwoCat) :
    (LaxGrayCategory.laxInterchange α β).app A = β.nat (α.app A) := rfl

/-! ## Non-pseudo and non-strict separation for `TwoCatLax` -/

section SeparationWitness

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` in `TwoCatLax.{u}` picking `false`. -/
def sepLaxF : (⟨TwoCat.terminal.{u}⟩ : TwoCatLax.{u}) ⟶ ⟨TwoCat.walkArrowTwoCat.{u}⟩ :=
  ⟨TwoCat.sepF.{u}⟩

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` in `TwoCatLax.{u}` picking `true`. -/
def sepLaxF' : (⟨TwoCat.terminal.{u}⟩ : TwoCatLax.{u}) ⟶ ⟨TwoCat.walkArrowTwoCat.{u}⟩ :=
  ⟨TwoCat.sepF'.{u}⟩

/-- Strict $2$-functor `𝟐 ⟶ C₂` in `TwoCatLax.{u}` sending `step ↦ q`. -/
def sepLaxG : (⟨TwoCat.walkArrowTwoCat.{u}⟩ : TwoCatLax.{u}) ⟶ ⟨TwoCat.walkCellTwoCat.{u}⟩ :=
  ⟨TwoCat.sepG'.{u}⟩

/-- Strict $2$-functor `𝟐 ⟶ C₂` in `TwoCatLax.{u}` sending `step ↦ p`. -/
def sepLaxG' : (⟨TwoCat.walkArrowTwoCat.{u}⟩ : TwoCatLax.{u}) ⟶ ⟨TwoCat.walkCellTwoCat.{u}⟩ :=
  ⟨TwoCat.sepG.{u}⟩

section
attribute [local instance] TwoCat.terminalTwoCategory

/-- Lax $2$-natural transformation `sepLaxF ⟶ sepLaxF'` in `TwoCatLax.{u}` picking
`step : false ⟶ true`. -/
def sepLaxAlpha : (sepLaxF.{u}) ⟶ (sepLaxF'.{u}) :=
  @LaxTwoTrans.mk (ULift.{u} PUnit.{1}) TwoCat.terminalTwoCategory.{u}
    TwoCat.WalkArrow.{u} TwoCat.instTwoCategoryWalkArrow.{u} TwoCat.sepF TwoCat.sepF'
    (fun _ => ⟨.step⟩)
    (fun _ => ⟨⟨rfl⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

end

/-- Lax $2$-natural transformation `sepLaxG ⟶ sepLaxG'` in `TwoCatLax.{u}` with lax arrow-component
`θ : p ⇒ q` at `step : false ⟶ true`. -/
def sepLaxBeta : (sepLaxG.{u}) ⟶ (sepLaxG'.{u}) :=
  let nat0 : {a b : Bool} → (f : TwoCat.WalkArrowHom0 a b) →
      TwoCat.WalkCell2 (TwoCat.walkCellComp (.id a) (TwoCat.sepGMap f))
        (TwoCat.walkCellComp (TwoCat.sepG'Map f) (.id b))
    | _, _, .id b => .id (.id b)
    | _, _, .step => .theta
  @LaxTwoTrans.mk TwoCat.WalkArrow.{u} TwoCat.instTwoCategoryWalkArrow.{u}
    TwoCat.WalkCell.{u} TwoCat.instTwoCategoryWalkCell.{u} TwoCat.sepG' TwoCat.sepG
    (fun b => ⟨.id b.toBool.down⟩)
    (fun f => ⟨nat0 f.down⟩)
    (by intros; exact congrArg ULift.up (TwoCat.walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (TwoCat.walkCell2_subsingleton _ _))
    (by intros; exact congrArg ULift.up (TwoCat.walkCell2_subsingleton _ _))

/-- In `TwoCatLax.{u}`, the two horizontal whiskering orders of `sepLaxAlpha` and `sepLaxBeta`
disagree on $0$-cell components (`q ≠ p`). -/
theorem not_strict_whisker_exchange_twoCatLax :
    ((sepLaxAlpha.{u} ▷₂ sepLaxG.{u}) ≫ (sepLaxF'.{u} ◁₂ sepLaxBeta.{u})) ≠
      ((sepLaxF.{u} ◁₂ sepLaxBeta.{u}) ≫ (sepLaxAlpha.{u} ▷₂ sepLaxG'.{u})) := by
  intro h
  have happ := congrArg (fun γ : (sepLaxF.{u} ≫ sepLaxG.{u}) ⟶
    (sepLaxF'.{u} ≫ sepLaxG'.{u}) => (γ.app ⟨⟨⟩⟩).down) h
  change TwoCat.WalkCell1.q = TwoCat.WalkCell1.p at happ
  cases happ

/-- In `TwoCatLax.{u}`, the lax interchanger `LaxGrayCategory.laxInterchange sepLaxAlpha sepLaxBeta`
has component `θ : p ⇒ q` with no reverse $2$-cell `q ⇒ p`, hence is not vertically invertible. -/
theorem not_isIso_laxInterchange_twoCatLax :
    ¬ IsIso (LaxGrayCategory.laxInterchange (sepLaxAlpha.{u}) (sepLaxBeta.{u})) := by
  intro h
  let chi := LaxGrayCategory.laxInterchange (sepLaxAlpha.{u}) (sepLaxBeta.{u})
  have hinv := @inv _ (instCategoryCell (sepLaxF.{u} ≫ sepLaxG.{u})
    (sepLaxF'.{u} ≫ sepLaxG'.{u})) _ _ chi h
  have hq : TwoCat.WalkCell2 .q .p := (hinv.app ⟨⟨⟩⟩).down
  exact nomatch hq

/-- `TwoCatLax.{u}` equipped with `instSesquicategoryTwoCatLax` admits no `TwoCategory`
structure extending its sesquicategory structure. -/
theorem not_twoCategory_twoCatLax :
    ¬ ∃ (h : TwoCategory.{u, u} TwoCatLax.{u}),
      h.toSesquicategory = instSesquicategoryTwoCatLax.{u} := by
  rintro ⟨h, hh⟩
  have hex := @TwoCategory.whisker_exchange TwoCatLax.{u} h
  let P : Sesquicategory.{u, u} TwoCatLax.{u} → Prop := fun s =>
    ∀ {A B D : TwoCatLax.{u}}
      {f f' : @Quiver.Hom TwoCatLax.{u} s.toQuiver A B}
      {g g' : @Quiver.Hom TwoCatLax.{u} s.toQuiver B D}
      (α : @Quiver.Hom _ (@Sesquicategory.homCategory _ s A B).toQuiver f f')
      (β : @Quiver.Hom _ (@Sesquicategory.homCategory _ s B D).toQuiver g g'),
      @CategoryStruct.comp _ (@Sesquicategory.homCategory _ s A D).toCategoryStruct _ _ _
        (@Sesquicategory.whiskerRight _ s A B D f f' α g)
        (@Sesquicategory.whiskerLeft _ s A B D f' g g' β) =
      @CategoryStruct.comp _ (@Sesquicategory.homCategory _ s A D).toCategoryStruct _ _ _
        (@Sesquicategory.whiskerLeft _ s A B D f g g' β)
        (@Sesquicategory.whiskerRight _ s A B D f f' α g')
  have hP : P h.toSesquicategory := @hex
  rw [hh] at hP
  exact not_strict_whisker_exchange_twoCatLax
    (hP (sepLaxAlpha.{u}) (sepLaxBeta.{u}))

end SeparationWitness

end TwoCatLax

end CategoryTheory
