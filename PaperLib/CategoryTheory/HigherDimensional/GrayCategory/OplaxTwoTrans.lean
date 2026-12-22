module

public import Mathlib.CategoryTheory.Bicategory.Modification.Oplax
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoFunctor

/-!
# Oplax $2$-Natural Transformations and Modifications

Formalizes oplax $2$-natural transformations (`CategoryTheory.OplaxTwoTrans`), modifications
(`CategoryTheory.TwoModification`), and canonical oplax interchangers (`OplaxTwoTrans.interchange`)
between strict $2$-functors (`CategoryTheory.TwoFunctor`):

1. **Oplax $2$-natural transformations (`OplaxTwoTrans`)**: vertical composition (`vcomp`), strict
   functor whiskerings (`whiskerLeft`, `whiskerRight`), `instCategoryTwoFunctor`, and round-trip
   bridges to Mathlib's `Oplax.OplaxTrans`.
2. **Modifications (`TwoModification`)**: vertical and horizontal $3$-cell compositions (`vcomp`,
   `hComp₃`), functor whiskerings (`whiskerLeft`, `whiskerRight`), vertical isomorphism lift
   (`isoMk`, `isIso_of_isIso_app`), and round-trip bridges to Mathlib's
   `Oplax.OplaxTrans.Modification`.
3. **Interchanger modifications (`OplaxTwoTrans.interchange`)**: canonical interchanger
   modification whose component at `A` is `β.nat (α.app A)`.

## Main declarations

- `CategoryTheory.OplaxTwoTrans`, `CategoryTheory.OplaxTwoTrans.vcomp`,
  `CategoryTheory.OplaxTwoTrans.whiskerLeft`, `CategoryTheory.OplaxTwoTrans.whiskerRight`,
  `CategoryTheory.OplaxTwoTrans.toMathlib`, `CategoryTheory.OplaxTwoTrans.ofMathlib`,
  `CategoryTheory.OplaxTwoTrans.interchange`.
- `CategoryTheory.TwoModification`, `CategoryTheory.TwoModification.hComp₃`,
  `CategoryTheory.TwoModification.whiskerLeft`, `CategoryTheory.TwoModification.whiskerRight`,
  `CategoryTheory.TwoModification.isoMk`, `CategoryTheory.TwoModification.isIso_of_isIso_app`,
  `CategoryTheory.TwoModification.toMathlib`, `CategoryTheory.TwoModification.ofMathlib`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

/-! ## Transformations and modifications -/

section WhiskerAssocHelpers

private lemma whiskerRight_whiskerRight_eq {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ E') (h : E' ⟶ K) :
    (α ▷₂ g) ▷₂ h =
      eqToHom (Category.assoc f g h) ≫ (α ▷₂ (g ≫ h)) ≫
        eqToHom (Category.assoc f' g h).symm := by
  rw [Sesquicategory.whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private lemma whiskerLeft_whiskerLeft_eq {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} (f : A ⟶ B) (g : B ⟶ E') {h h' : E' ⟶ K} (γ : h ⟶ h') :
    f ◁₂ (g ◁₂ γ) =
      eqToHom (Category.assoc f g h).symm ≫ ((f ≫ g) ◁₂ γ) ≫
        eqToHom (Category.assoc f g h') := by
  rw [Sesquicategory.comp_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private lemma whiskerLeft_whiskerRight_eq {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    {A B E' K : D} (f : A ⟶ B) {g g' : B ⟶ E'} (β : g ⟶ g') (h : E' ⟶ K) :
    f ◁₂ (β ▷₂ h) =
      eqToHom (Category.assoc f g h).symm ≫ ((f ◁₂ β) ▷₂ h) ≫
        eqToHom (Category.assoc f g' h) := by
  rw [Sesquicategory.whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

end WhiskerAssocHelpers

section Transformations

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]

/-- An **oplax $2$-natural transformation** `α : F ⟶ G` between strict $2$-functors consists of
$1$-cells `α.app A : F.obj A ⟶ G.obj A` and $2$-cells
`α.nat f : F.map f ≫ α.app B ⟶ α.app A ≫ G.map f`. -/
structure OplaxTwoTrans (F G : TwoFunctor C D) where
  /-- Component $1$-cell at each $0$-cell `A : C`. -/
  app (A : C) : F.obj A ⟶ G.obj A
  /-- Oplax naturality $2$-cell at each $1$-cell `f : A ⟶ B`. -/
  nat {A B : C} (f : A ⟶ B) : F.map f ≫ app B ⟶ app A ≫ G.map f
  /-- Compatibility with identity $1$-cells. -/
  nat_id (A : C) :
    nat (𝟙 A) = eqToHom (by rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]) := by
      cat_disch
  /-- Compatibility with $1$-cell composition. -/
  nat_comp {A B E' : C} (f : A ⟶ B) (g : B ⟶ E') :
    nat (f ≫ g) =
      eqToHom (by rw [F.map_comp, Category.assoc]) ≫
        (F.map f ◁₂ nat g) ≫
        eqToHom (Category.assoc (F.map f) (app B) (G.map g)).symm ≫
        (nat f ▷₂ G.map g) ≫
        eqToHom (by rw [Category.assoc, G.map_comp]) := by cat_disch
  /-- Naturality with respect to $2$-cells `φ : f ⟶ f'`. -/
  nat_naturality {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    (F.map₂ φ ▷₂ app B) ≫ nat f' = nat f ≫ (app A ◁₂ G.map₂ φ) := by cat_disch

namespace OplaxTwoTrans

attribute [reassoc (attr := simp)] nat_naturality

/-- Heterogeneous extensionality for `OplaxTwoTrans`. -/
lemma ext_heq {F G : TwoFunctor C D} {α β : OplaxTwoTrans F G}
    (happ : α.app = β.app) (hnat : ∀ {A B : C} (f : A ⟶ B), HEq (α.nat f) (β.nat f)) :
    α = β := by
  cases α with | mk αapp αnat _ _ _ =>
  cases β with | mk βapp βnat _ _ _ =>
  dsimp at happ hnat; subst happ
  have hn : @αnat = @βnat := by funext A B f; exact eq_of_heq (hnat f)
  subst hn; rfl

/-- Extensionality for `OplaxTwoTrans` modulo `eqToHom` along pointwise equality of `app`. -/
@[ext (iff := false)]
lemma ext {F G : TwoFunctor C D} {α β : OplaxTwoTrans F G}
    (happ : ∀ A : C, α.app A = β.app A)
    (hnat : ∀ {A B : C} (f : A ⟶ B),
      α.nat f = eqToHom (congrArg (F.map f ≫ ·) (happ B)) ≫ β.nat f ≫
        eqToHom (congrArg (· ≫ G.map f) (happ A)).symm) : α = β := by
  refine ext_heq (funext happ) (fun {A B} f => ?_)
  have hf := hnat f
  cases α with | mk αapp αnat _ _ _ =>
  cases β with | mk βapp βnat _ _ _ =>
  dsimp at hf; have happ' : αapp = βapp := funext happ; subst happ'; simpa using hf

variable (F : TwoFunctor C D) in
/-- Identity oplax $2$-natural transformation on `F`. -/
def id : OplaxTwoTrans F F where
  app A := 𝟙 (F.obj A)
  nat {_ _} f := eqToHom (by rw [Category.comp_id, Category.id_comp])
  nat_comp _ _ := by
    simp only [Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      eqToHom_trans]
  nat_naturality _ := by
    simp only [Sesquicategory.whiskerRight_id, Sesquicategory.id_whiskerLeft,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

@[simp] lemma id_app_apply (F : TwoFunctor C D) (A : C) :
    (OplaxTwoTrans.id F).app A = 𝟙 (F.obj A) := rfl

@[simp] lemma id_nat_apply (F : TwoFunctor C D) {A B : C} (f : A ⟶ B) :
    (OplaxTwoTrans.id F).nat f =
      eqToHom ((Category.comp_id (F.map f)).trans (Category.id_comp (F.map f)).symm) := rfl

/-- Vertical composition of oplax $2$-natural transformations. -/
def vcomp {F G H : TwoFunctor C D} (α : OplaxTwoTrans F G) (β : OplaxTwoTrans G H) :
    OplaxTwoTrans F H where
  app A := α.app A ≫ β.app A
  nat {A B} f :=
    eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
      eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)) ≫ (α.app A ◁₂ β.nat f) ≫
      eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)).symm
  nat_id A := by
    rw [α.nat_id, β.nat_id, Sesquicategory.whiskerRight_eqToHom,
      Sesquicategory.whiskerLeft_eqToHom]; simp only [eqToHom_trans]
  nat_comp {A B E'} f g := by
    rw [α.nat_comp, β.nat_comp]
    simp only [Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
      Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      Category.assoc, eqToHom_trans_assoc]
    rw [Sesquicategory.whisker_assoc_assoc, whiskerRight_whiskerRight_eq,
      whiskerLeft_whiskerLeft_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α.nat f ▷₂ (G.map g ≫ β.app E')),
      TwoCategory.whisker_exchange (α.nat f) (β.nat g),
      Category.assoc ((F.map f ≫ α.app B) ◁₂ β.nat g),
      Sesquicategory.comp_whiskerLeft, Sesquicategory.whiskerRight_comp]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [whiskerLeft_whiskerRight_eq (α.app A) (β.nat f) (H.map g)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  nat_naturality {A B} f f' φ := by
    rw [Sesquicategory.whiskerRight_comp, Sesquicategory.comp_whiskerLeft]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((F.map₂ φ ▷₂ α.app B) ▷₂ β.app B), ← Sesquicategory.comp_whiskerRight,
      α.nat_naturality φ, Sesquicategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [Sesquicategory.whisker_assoc_assoc]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α.app A ◁₂ (G.map₂ φ ▷₂ β.app B)), ← Sesquicategory.whiskerLeft_comp,
      β.nat_naturality φ, Sesquicategory.whiskerLeft_comp]
    simp only [Category.assoc]

@[simp] lemma vcomp_app {F G H : TwoFunctor C D}
    (α : OplaxTwoTrans F G) (β : OplaxTwoTrans G H) (A : C) :
    (α.vcomp β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma vcomp_nat {F G H : TwoFunctor C D}
    (α : OplaxTwoTrans F G) (β : OplaxTwoTrans G H) {A B : C} (f : A ⟶ B) :
    (α.vcomp β).nat f =
      eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)) ≫ (α.app A ◁₂ β.nat f) ≫
        eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)).symm := rfl

lemma vcomp_id_left {F G : TwoFunctor C D} (α : OplaxTwoTrans F G) : (id F).vcomp α = α := by
  refine ext (fun _ => Category.id_comp _) (fun {A B} f => ?_)
  simp [id, vcomp, Sesquicategory.whiskerRight_eqToHom]

lemma vcomp_id_right {F G : TwoFunctor C D} (α : OplaxTwoTrans F G) : α.vcomp (id G) = α := by
  refine ext (fun _ => Category.comp_id _) (fun {A B} f => ?_)
  simp [id, vcomp, Sesquicategory.whiskerLeft_eqToHom]

lemma vcomp_assoc {F G H K : TwoFunctor C D}
    (α : OplaxTwoTrans F G) (β : OplaxTwoTrans G H) (γ : OplaxTwoTrans H K) :
    (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) := by
  refine ext (fun _ => Category.assoc _ _ _) (fun {A B} f => ?_)
  change
    (eqToHom (Category.assoc (F.map f) (α.app B ≫ β.app B) (γ.app B)).symm ≫
      ((eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)) ≫ (α.app A ◁₂ β.nat f) ≫
        eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)).symm) ▷₂ γ.app B) ≫
      eqToHom (Category.assoc (α.app A ≫ β.app A) (H.map f) (γ.app B)) ≫
      ((α.app A ≫ β.app A) ◁₂ γ.nat f) ≫
      eqToHom (Category.assoc (α.app A ≫ β.app A) (γ.app A) (K.map f)).symm) =
    eqToHom (congrArg (F.map f ≫ ·) (Category.assoc (α.app B) (β.app B) (γ.app B))) ≫
      (eqToHom (Category.assoc (F.map f) (α.app B) (β.app B ≫ γ.app B)).symm ≫
      (α.nat f ▷₂ (β.app B ≫ γ.app B)) ≫
      eqToHom (Category.assoc (α.app A) (G.map f) (β.app B ≫ γ.app B)) ≫
      (α.app A ◁₂ (eqToHom (Category.assoc (G.map f) (β.app B) (γ.app B)).symm ≫
        (β.nat f ▷₂ γ.app B) ≫ eqToHom (Category.assoc (β.app A) (H.map f) (γ.app B)) ≫
        (β.app A ◁₂ γ.nat f) ≫ eqToHom (Category.assoc (β.app A) (γ.app A) (K.map f)).symm)) ≫
      eqToHom (Category.assoc (α.app A) (β.app A ≫ γ.app A) (K.map f)).symm) ≫
      eqToHom (congrArg (· ≫ K.map f) (Category.assoc (α.app A) (β.app A) (γ.app A))).symm
  simp only [Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerLeft_comp,
    Sesquicategory.whiskerRight_eqToHom, Sesquicategory.whiskerLeft_eqToHom, Category.assoc]
  rw [whiskerRight_whiskerRight_eq, Sesquicategory.whisker_assoc_assoc, whiskerLeft_whiskerLeft_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Left whiskering of an oplax $2$-natural transformation by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E} (β : OplaxTwoTrans G G') :
    OplaxTwoTrans (F.comp G) (F.comp G') where
  app A := β.app (F.obj A)
  nat f := β.nat (F.map f)
  nat_id A := by
    have h := β.nat_naturality (eqToHom (F.map_id A))
    have h' := congrArg (· ≫ (β.app (F.obj A) ◁₂ G'.map₂ (eqToHom (F.map_id A).symm))) h
    simp only [TwoFunctor.map₂_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
      Sesquicategory.whiskerRight_eqToHom, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, β.nat_id] at h'
    exact h'.symm
  nat_comp f g := by
    have h := β.nat_naturality (eqToHom (F.map_comp f g))
    have h' := congrArg (· ≫ (β.app (F.obj _) ◁₂ G'.map₂ (eqToHom (F.map_comp f g).symm))) h
    simp only [TwoFunctor.map₂_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
      Sesquicategory.whiskerRight_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, β.nat_comp] at h'
    exact h'.symm
  nat_naturality φ := β.nat_naturality (F.map₂ φ)

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : OplaxTwoTrans G G') (A : C) :
    (whiskerLeft F β).app A = β.app (F.obj A) := rfl

@[simp] lemma whiskerLeft_nat (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : OplaxTwoTrans G G') {A B : C} (f : A ⟶ B) :
    (whiskerLeft F β).nat f = β.nat (F.map f) := rfl

/-- Right whiskering of an oplax $2$-natural transformation by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} (α : OplaxTwoTrans F F') (H : TwoFunctor D E) :
    OplaxTwoTrans (F.comp H) (F'.comp H) where
  app A := H.map (α.app A)
  nat {A B} f :=
    eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
      eqToHom (H.map_comp (α.app A) (F'.map f))
  nat_id A := by
    have h :
        eqToHom (H.map_comp (F.map (𝟙 A)) (α.app A)).symm ≫ H.map₂ (α.nat (𝟙 A)) ≫
            eqToHom (H.map_comp (α.app A) (F'.map (𝟙 A))) =
          eqToHom (by rw [F.map_id, H.map_id, Category.id_comp,
            F'.map_id, H.map_id, Category.comp_id]) := by
      rw [α.nat_id, H.map₂_eqToHom]
      simp only [eqToHom_trans]
    exact h
  nat_comp {A B E'} f g := by
    have h :
        eqToHom (H.map_comp (F.map (f ≫ g)) (α.app E')).symm ≫ H.map₂ (α.nat (f ≫ g)) ≫
            eqToHom (H.map_comp (α.app A) (F'.map (f ≫ g))) =
          eqToHom (by rw [F.map_comp, H.map_comp, Category.assoc]) ≫
            (H.map (F.map f) ◁₂ (eqToHom (H.map_comp (F.map g) (α.app E')).symm ≫
              H.map₂ (α.nat g) ≫ eqToHom (H.map_comp (α.app B) (F'.map g)))) ≫
            eqToHom (Category.assoc (H.map (F.map f)) (H.map (α.app B)) (H.map (F'.map g))).symm ≫
            ((eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (α.app A) (F'.map f))) ▷₂ H.map (F'.map g)) ≫
            eqToHom (by rw [Category.assoc, F'.map_comp, H.map_comp]) := by
      rw [α.nat_comp]
      simp only [H.map₂_comp, H.map₂_eqToHom, H.map₂_whiskerLeft, H.map₂_whiskerRight,
        Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
        Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact h
  nat_naturality {A B} f f' φ := by
    have h :
        (H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B)) ≫
            (eqToHom (H.map_comp (F.map f') (α.app B)).symm ≫ H.map₂ (α.nat f') ≫
              eqToHom (H.map_comp (α.app A) (F'.map f'))) =
          (eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (α.app A) (F'.map f))) ≫
            (H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ)) := by
      have hl : H.map₂ (F.map₂ φ) ▷₂ H.map (α.app B) =
          eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (F.map₂ φ ▷₂ α.app B) ≫
            eqToHom (H.map_comp (F.map f') (α.app B)) := by
        rw [H.map₂_whiskerRight]; simp [Category.assoc]
      have hr : H.map (α.app A) ◁₂ H.map₂ (F'.map₂ φ) =
          eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (α.app A ◁₂ F'.map₂ φ) ≫
            eqToHom (H.map_comp (α.app A) (F'.map f')) := by
        rw [H.map₂_whiskerLeft]; simp [Category.assoc]
      rw [hl, hr]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← H.map₂_comp_assoc, α.nat_naturality φ, H.map₂_comp_assoc]
    exact h

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D}
    (α : OplaxTwoTrans F F') (H : TwoFunctor D E) (A : C) :
    (whiskerRight α H).app A = H.map (α.app A) := rfl

@[simp] lemma whiskerRight_nat {F F' : TwoFunctor C D}
    (α : OplaxTwoTrans F F') (H : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    (whiskerRight α H).nat f =
      eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
        eqToHom (H.map_comp (α.app A) (F'.map f)) := rfl

/-- Naturality component of `(α.vcomp β).whiskerRight H` decomposed into the composite of
`α.whiskerRight H` and `β.whiskerRight H`. -/
lemma map₂_vcomp_nat {F F' F'' : TwoFunctor C D}
    (α : OplaxTwoTrans F F') (β : OplaxTwoTrans F' F'')
    (H : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    eqToHom (H.map_comp (F.map f) (α.app B ≫ β.app B)).symm ≫
        H.map₂ ((α.vcomp β).nat f) ≫
        eqToHom (H.map_comp (α.app A ≫ β.app A) (F''.map f)) =
      eqToHom (by rw [H.map_comp]) ≫
        (eqToHom (Category.assoc (H.map (F.map f)) (H.map (α.app B)) (H.map (β.app B))).symm ≫
          ((eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
            eqToHom (H.map_comp (α.app A) (F'.map f))) ▷₂ H.map (β.app B)) ≫
          eqToHom (Category.assoc (H.map (α.app A)) (H.map (F'.map f)) (H.map (β.app B))) ≫
          (H.map (α.app A) ◁₂ (eqToHom (H.map_comp (F'.map f) (β.app B)).symm ≫
            H.map₂ (β.nat f) ≫ eqToHom (H.map_comp (β.app A) (F''.map f)))) ≫
          eqToHom (Category.assoc (H.map (α.app A)) (H.map (β.app A))
            (H.map (F''.map f))).symm) ≫
        eqToHom (by rw [H.map_comp]) := by
  dsimp only [OplaxTwoTrans.vcomp]
  simp only [H.map₂_comp, H.map₂_eqToHom, H.map₂_whiskerRight, H.map₂_whiskerLeft,
    Sesquicategory.comp_whiskerRight, Sesquicategory.whiskerLeft_comp,
    Sesquicategory.whiskerRight_eqToHom, Sesquicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

section MathlibBridge

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert an `OplaxTwoTrans` into a Mathlib `Oplax.OplaxTrans` on `toBicategory`. -/
def toMathlib {F G : TwoFunctor C D} (α : OplaxTwoTrans F G) :
    @Oplax.OplaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor where
  app := α.app
  naturality := α.nat
  naturality_naturality := α.nat_naturality
  naturality_id a := by
    have h : α.nat (𝟙 a) ≫ (α.app a ◁₂ eqToHom (G.map_id a)) =
        (eqToHom (F.map_id a) ▷₂ α.app a) ≫ eqToHom (Category.id_comp (α.app a)) ≫
          eqToHom (Category.comp_id (α.app a)).symm := by
      rw [α.nat_id, Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom]
      simp only [eqToHom_trans]
    exact h
  naturality_comp {a b c} f g := by
    have h : α.nat (f ≫ g) ≫ (α.app a ◁₂ eqToHom (G.map_comp f g)) =
        (eqToHom (F.map_comp f g) ▷₂ α.app c) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) (α.app c)) ≫
          (F.map f ◁₂ α.nat g) ≫
          eqToHom (Category.assoc (F.map f) (α.app b) (G.map g)).symm ≫
          (α.nat f ▷₂ G.map g) ≫
          eqToHom (Category.assoc (α.app a) (G.map f) (G.map g)) := by
      rw [α.nat_comp, Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact h

/-- Convert a Mathlib `Oplax.OplaxTrans` on `toBicategory` into an `OplaxTwoTrans`. -/
def ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.OplaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : OplaxTwoTrans F G where
  app := η.app
  nat := η.naturality
  nat_naturality := η.naturality_naturality
  nat_id a := by
    let aa : F.obj a ⟶ G.obj a := η.app a
    let na : F.map (𝟙 a) ≫ aa ⟶ aa ≫ G.map (𝟙 a) := η.naturality (𝟙 a)
    have h : na ≫ (aa ◁₂ eqToHom (G.map_id a)) =
        (eqToHom (F.map_id a) ▷₂ aa) ≫ eqToHom (Category.id_comp aa) ≫
          eqToHom (Category.comp_id aa).symm := η.naturality_id a
    have h' : (na ≫ (aa ◁₂ eqToHom (G.map_id a))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_id a)).symm =
        ((eqToHom (F.map_id a) ▷₂ aa) ≫ eqToHom (Category.id_comp aa) ≫
          eqToHom (Category.comp_id aa).symm) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_id a)).symm :=
      congrArg (· ≫ eqToHom (congrArg (aa ≫ ·) (G.map_id a)).symm) h
    have hl : (na ≫ (aa ◁₂ eqToHom (G.map_id a))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_id a)).symm = na := by
      rw [Sesquicategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hr : ((eqToHom (F.map_id a) ▷₂ aa) ≫ eqToHom (Category.id_comp aa) ≫
          eqToHom (Category.comp_id aa).symm) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_id a)).symm =
        eqToHom (by rw [F.map_id, Category.id_comp, G.map_id, Category.comp_id]) := by
      rw [Sesquicategory.whiskerRight_eqToHom]
      simp only [eqToHom_trans]
    exact hl.symm.trans (h'.trans hr)
  nat_comp {a b c} f g := by
    let aa : F.obj a ⟶ G.obj a := η.app a
    let ab : F.obj b ⟶ G.obj b := η.app b
    let ac : F.obj c ⟶ G.obj c := η.app c
    let nf : F.map f ≫ ab ⟶ aa ≫ G.map f := η.naturality f
    let ng : F.map g ≫ ac ⟶ ab ≫ G.map g := η.naturality g
    let nfg : F.map (f ≫ g) ≫ ac ⟶ aa ≫ G.map (f ≫ g) := η.naturality (f ≫ g)
    have h : nfg ≫ (aa ◁₂ eqToHom (G.map_comp f g)) =
        (eqToHom (F.map_comp f g) ▷₂ ac) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) ac) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc aa (G.map f) (G.map g)) := η.naturality_comp f g
    have h' : (nfg ≫ (aa ◁₂ eqToHom (G.map_comp f g))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_comp f g)).symm =
        ((eqToHom (F.map_comp f g) ▷₂ ac) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) ac) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc aa (G.map f) (G.map g))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_comp f g)).symm :=
      congrArg (· ≫ eqToHom (congrArg (aa ≫ ·) (G.map_comp f g)).symm) h
    have hl : (nfg ≫ (aa ◁₂ eqToHom (G.map_comp f g))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_comp f g)).symm = nfg := by
      rw [Sesquicategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hr : ((eqToHom (F.map_comp f g) ▷₂ ac) ≫
          eqToHom (Category.assoc (F.map f) (F.map g) ac) ≫
          (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (Category.assoc aa (G.map f) (G.map g))) ≫
          eqToHom (congrArg (aa ≫ ·) (G.map_comp f g)).symm =
        eqToHom (by rw [F.map_comp, Category.assoc]) ≫ (F.map f ◁₂ ng) ≫
          eqToHom (Category.assoc (F.map f) ab (G.map g)).symm ≫
          (nf ▷₂ G.map g) ≫
          eqToHom (by rw [Category.assoc, G.map_comp]) := by
      rw [Sesquicategory.whiskerRight_eqToHom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact hl.symm.trans (h'.trans hr)

@[simp] lemma ofMathlib_toMathlib {F G : TwoFunctor C D} (α : OplaxTwoTrans F G) :
    ofMathlib α.toMathlib = α := rfl

@[simp] lemma toMathlib_ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.OplaxTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : (ofMathlib η).toMathlib = η := rfl

end MathlibBridge

end OplaxTwoTrans

/-- Category instance on `TwoFunctor C D` with `OplaxTwoTrans` as $2$-cells. -/
instance instCategoryTwoFunctor : Category (TwoFunctor C D) where
  Hom F G := OplaxTwoTrans F G
  id F := OplaxTwoTrans.id F
  comp α β := α.vcomp β
  id_comp := OplaxTwoTrans.vcomp_id_left
  comp_id := OplaxTwoTrans.vcomp_id_right
  assoc := OplaxTwoTrans.vcomp_assoc

@[simp] lemma OplaxTwoTrans.id_app (F : TwoFunctor C D) (A : C) :
    (𝟙 F : F ⟶ F).app A = 𝟙 (F.obj A) := rfl

@[simp] lemma OplaxTwoTrans.id_nat (F : TwoFunctor C D) {A B : C} (f : A ⟶ B) :
    (𝟙 F : F ⟶ F).nat f =
      eqToHom ((Category.comp_id (F.map f)).trans (Category.id_comp (F.map f)).symm) := rfl

@[simp] lemma OplaxTwoTrans.comp_app {F G H : TwoFunctor C D} (α : F ⟶ G) (β : G ⟶ H) (A : C) :
    (α ≫ β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma OplaxTwoTrans.eqToHom_app {F G : TwoFunctor C D} (h : F = G) (A : C) :
    (eqToHom h : F ⟶ G).app A = eqToHom (congrArg (fun K : TwoFunctor C D => K.obj A) h) := by
  cases h; rfl

@[simp] lemma OplaxTwoTrans.eqToHom_nat {F G : TwoFunctor C D} (h : F = G) {A B : C}
    (f : A ⟶ B) :
    (eqToHom h : F ⟶ G).nat f =
      eqToHom (by cases h; simp) := by
  cases h; rfl

/-- A **modification** `Γ : α ⟶ β` between oplax $2$-natural transformations `α β : F ⟶ G`
consists of component $2$-cells `Γ.app A : α.app A ⟶ β.app A` compatible with naturality squares. -/
@[ext]
structure TwoModification {F G : TwoFunctor C D} (α β : OplaxTwoTrans F G) where
  /-- Component $2$-cell at each $0$-cell `A : C`. -/
  app (A : C) : α.app A ⟶ β.app A
  /-- Modification naturality along every $1$-cell `f : A ⟶ B`. -/
  nat {A B : C} (f : A ⟶ B) :
    (F.map f ◁₂ app B) ≫ β.nat f = α.nat f ≫ (app A ▷₂ G.map f) := by cat_disch

namespace TwoModification

attribute [reassoc (attr := simp)] nat

variable {F G H : TwoFunctor C D}

/-- Identity modification on an oplax $2$-natural transformation. -/
@[simps]
def id (α : OplaxTwoTrans F G) : TwoModification α α where app A := 𝟙 (α.app A)

/-- Vertical composition of modifications along `OplaxTwoTrans`. -/
@[simps]
def vcomp {α β γ : OplaxTwoTrans F G}
    (Γ : TwoModification α β) (Δ : TwoModification β γ) : TwoModification α γ where
  app A := Γ.app A ≫ Δ.app A
  nat {A B} f := by
    rw [Sesquicategory.whiskerLeft_comp_assoc, Δ.nat f, ← Category.assoc, Γ.nat f,
      Category.assoc, Sesquicategory.comp_whiskerRight]

/-- Vertical `Category` instance on `OplaxTwoTrans F G` with `TwoModification` as $3$-cells. -/
instance instCategoryOplaxTwoTrans : Category (OplaxTwoTrans F G) where
  Hom α β := TwoModification α β
  id := id
  comp := vcomp

@[ext] lemma hom_ext {α β : OplaxTwoTrans F G} {Γ Δ : α ⟶ β}
    (h : ∀ A : C, Γ.app A = Δ.app A) : Γ = Δ := TwoModification.ext (funext h)

@[simp] lemma comp_app {α β γ : OplaxTwoTrans F G} (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C) :
    (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

@[simp] lemma eqToHom_app {α β : OplaxTwoTrans F G} (h : α = β) (A : C) :
    (eqToHom h).app A = eqToHom (congrArg (fun τ : OplaxTwoTrans F G => τ.app A) h) := by
  cases h; rfl

/-- Construct a modification isomorphism from object-wise $2$-isomorphisms. -/
@[simps]
def isoMk {α β : OplaxTwoTrans F G} (app : ∀ A : C, α.app A ≅ β.app A)
    (nat : ∀ {A B : C} (f : A ⟶ B),
      (F.map f ◁₂ (app B).hom) ≫ β.nat f = α.nat f ≫ ((app A).hom ▷₂ G.map f)) :
    α ≅ β where
  hom := ⟨fun A => (app A).hom, nat⟩
  inv :=
    { app := fun A => (app A).inv
      nat := @fun A B f => by
        calc
          (F.map f ◁₂ (app B).inv) ≫ α.nat f
              = (F.map f ◁₂ (app B).inv) ≫ (α.nat f ≫ ((app A).hom ▷₂ G.map f)) ≫
                  ((app A).inv ▷₂ G.map f) := by
                rw [Category.assoc (α.nat f), ← Sesquicategory.comp_whiskerRight,
                  Iso.hom_inv_id, Sesquicategory.id_whiskerRight, Category.comp_id]
          _ = (F.map f ◁₂ (app B).inv) ≫ ((F.map f ◁₂ (app B).hom) ≫ β.nat f) ≫
                ((app A).inv ▷₂ G.map f) := by rw [← nat f]
          _ = β.nat f ≫ ((app A).inv ▷₂ G.map f) := by
                rw [← Category.assoc (F.map f ◁₂ (app B).inv),
                  ← Category.assoc (F.map f ◁₂ (app B).inv),
                  ← Sesquicategory.whiskerLeft_comp, Iso.inv_hom_id,
                  Sesquicategory.whiskerLeft_id, Category.id_comp] }
  hom_inv_id := by ext A; exact (app A).hom_inv_id
  inv_hom_id := by ext A; exact (app A).inv_hom_id

/-- A modification whose components are pointwise $2$-isomorphisms is an isomorphism. -/
lemma isIso_of_isIso_app {α β : OplaxTwoTrans F G} (Γ : α ⟶ β)
    (h : ∀ A : C, IsIso (Γ.app A)) : IsIso Γ := by
  let e : α ≅ β := isoMk (fun A => @asIso _ _ _ _ (Γ.app A) (h A)) Γ.nat
  have he : e.hom = Γ := by ext A; rfl
  rw [← he]; infer_instance

/-- Horizontal composition of modifications along `OplaxTwoTrans.vcomp`. -/
def hComp₃ {α α' : OplaxTwoTrans F G} {β β' : OplaxTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') : α.vcomp β ⟶ α'.vcomp β' where
  app A := Γ.app A ·₂ Δ.app A
  nat {A B} f := by
    dsimp only [OplaxTwoTrans.vcomp]
    simp only [TwoCategory.hComp₂_def, Sesquicategory.whiskerLeft_comp,
      Sesquicategory.comp_whiskerRight, Category.assoc]
    rw [whiskerLeft_whiskerRight_eq, whiskerLeft_whiskerLeft_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((F.map f ≫ α'.app B) ◁₂ Δ.app B),
      ← TwoCategory.whisker_exchange (α'.nat f) (Δ.app B),
      Category.assoc (α'.nat f ▷₂ β.app B),
      ← Category.assoc ((F.map f ◁₂ Γ.app B) ▷₂ β.app B),
      ← Sesquicategory.comp_whiskerRight, Γ.nat f, Sesquicategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [whiskerRight_whiskerRight_eq]
    simp only [Category.assoc]
    rw [← Category.assoc ((α'.app A ≫ G.map f) ◁₂ Δ.app B), Sesquicategory.comp_whiskerLeft]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (α'.app A ◁₂ (G.map f ◁₂ Δ.app B)),
      ← Sesquicategory.whiskerLeft_comp, Δ.nat f, Sesquicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whiskerLeft_whiskerRight_eq]
    simp only [Category.assoc]
    rw [← Category.assoc (Γ.app A ▷₂ (G.map f ≫ β.app B)),
      TwoCategory.whisker_exchange (Γ.app A) (β.nat f),
      Category.assoc (α.app A ◁₂ β.nat f), Sesquicategory.whiskerRight_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, eqToHom_trans]

@[simp] lemma hComp₃_app {α α' : OplaxTwoTrans F G} {β β' : OplaxTwoTrans G H}
    (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C) : (hComp₃ Γ Δ).app A = Γ.app A ·₂ Δ.app A := rfl

/-- Left whiskering of a modification by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : OplaxTwoTrans G G'} (Φ : β ⟶ β') :
    OplaxTwoTrans.whiskerLeft F β ⟶ OplaxTwoTrans.whiskerLeft F β' where
  app A := Φ.app (F.obj A)
  nat f := Φ.nat (F.map f)

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    {β β' : OplaxTwoTrans G G'} (Φ : β ⟶ β') (A : C) :
    (whiskerLeft F Φ).app A = Φ.app (F.obj A) := rfl

/-- Right whiskering of a modification by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} {α α' : OplaxTwoTrans F F'}
    (Γ : α ⟶ α') (H : TwoFunctor D E) :
    OplaxTwoTrans.whiskerRight α H ⟶ OplaxTwoTrans.whiskerRight α' H where
  app A := H.map₂ (Γ.app A)
  nat {A B} f := by
    have h :
        (H.map (F.map f) ◁₂ H.map₂ (Γ.app B)) ≫
            (eqToHom (H.map_comp (F.map f) (α'.app B)).symm ≫ H.map₂ (α'.nat f) ≫
              eqToHom (H.map_comp (α'.app A) (F'.map f))) =
          (eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
              eqToHom (H.map_comp (α.app A) (F'.map f))) ≫
            (H.map₂ (Γ.app A) ▷₂ H.map (F'.map f)) := by
      have hl : H.map (F.map f) ◁₂ H.map₂ (Γ.app B) =
          eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (F.map f ◁₂ Γ.app B) ≫
            eqToHom (H.map_comp (F.map f) (α'.app B)) := by
        rw [H.map₂_whiskerLeft]; simp [Category.assoc]
      have hr : H.map₂ (Γ.app A) ▷₂ H.map (F'.map f) =
          eqToHom (H.map_comp (α.app A) (F'.map f)).symm ≫ H.map₂ (Γ.app A ▷₂ F'.map f) ≫
            eqToHom (H.map_comp (α'.app A) (F'.map f)) := by
        rw [H.map₂_whiskerRight]; simp [Category.assoc]
      rw [hl, hr]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← H.map₂_comp_assoc, Γ.nat f, H.map₂_comp_assoc]
    exact h

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D} {α α' : OplaxTwoTrans F F'}
    (Γ : α ⟶ α') (H : TwoFunctor D E) (A : C) :
    (whiskerRight Γ H).app A = H.map₂ (Γ.app A) := rfl

section MathlibBridge

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert a `TwoModification` into a Mathlib `Oplax.OplaxTrans.Modification`. -/
def toMathlib {α β : OplaxTwoTrans F G} (Γ : TwoModification α β) :
    @Oplax.OplaxTrans.Modification C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor α.toMathlib β.toMathlib where
  app := Γ.app
  naturality := Γ.nat

/-- Convert a Mathlib `Oplax.OplaxTrans.Modification` into a `TwoModification`. -/
def ofMathlib {α β : OplaxTwoTrans F G}
    (Γ : @Oplax.OplaxTrans.Modification C (TwoCategory.toBicategory C) D
      (TwoCategory.toBicategory D) F.toOplaxFunctor G.toOplaxFunctor
      α.toMathlib β.toMathlib) : TwoModification α β where
  app A := (Γ.app A : α.app A ⟶ β.app A)
  nat f := Γ.naturality f

@[simp] lemma ofMathlib_toMathlib {α β : OplaxTwoTrans F G} (Γ : TwoModification α β) :
    ofMathlib Γ.toMathlib = Γ := rfl

@[simp] lemma toMathlib_ofMathlib {α β : OplaxTwoTrans F G}
    (Γ : @Oplax.OplaxTrans.Modification C (TwoCategory.toBicategory C) D
      (TwoCategory.toBicategory D) F.toOplaxFunctor G.toOplaxFunctor
      α.toMathlib β.toMathlib) :
    (ofMathlib Γ).toMathlib = Γ := rfl

end MathlibBridge

end TwoModification

namespace OplaxTwoTrans

/-- Canonical oplax interchanger modification for composable oplax $2$-natural transformations:
`(interchange α β).app A = β.nat (α.app A)` definitionally (`rfl`). -/
def interchange {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : OplaxTwoTrans F F') (β : OplaxTwoTrans G G') :
    (OplaxTwoTrans.whiskerRight α G).vcomp (OplaxTwoTrans.whiskerLeft F' β) ⟶
      (OplaxTwoTrans.whiskerLeft F β).vcomp (OplaxTwoTrans.whiskerRight α G') where
  app A := β.nat (α.app A)
  nat {A B} f := by
    have h :
        (G.map (F.map f) ◁₂ β.nat (α.app B)) ≫
            (eqToHom (Category.assoc (G.map (F.map f)) (β.app (F.obj B))
                (G'.map (α.app B))).symm ≫
              (β.nat (F.map f) ▷₂ G'.map (α.app B)) ≫
              eqToHom (Category.assoc (β.app (F.obj A)) (G'.map (F.map f))
                (G'.map (α.app B))) ≫
              (β.app (F.obj A) ◁₂ (eqToHom (G'.map_comp (F.map f) (α.app B)).symm ≫
                G'.map₂ (α.nat f) ≫ eqToHom (G'.map_comp (α.app A) (F'.map f)))) ≫
              eqToHom (Category.assoc (β.app (F.obj A)) (G'.map (α.app A))
                (G'.map (F'.map f))).symm) =
          (eqToHom (Category.assoc (G.map (F.map f)) (G.map (α.app B))
                (β.app (F'.obj B))).symm ≫
              ((eqToHom (G.map_comp (F.map f) (α.app B)).symm ≫ G.map₂ (α.nat f) ≫
                eqToHom (G.map_comp (α.app A) (F'.map f))) ▷₂ β.app (F'.obj B)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (G.map (F'.map f))
                (β.app (F'.obj B))) ≫
              (G.map (α.app A) ◁₂ β.nat (F'.map f)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (β.app (F'.obj A))
                (G'.map (F'.map f))).symm) ≫
            (β.nat (α.app A) ▷₂ G'.map (F'.map f)) := by
      simp only [Sesquicategory.whiskerLeft_comp, Sesquicategory.comp_whiskerRight,
        Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom, Category.assoc,
        eqToHom_trans_assoc]
      have hL :
          (G.map (F.map f) ◁₂ β.nat (α.app B)) ≫
              eqToHom (Category.assoc (G.map (F.map f)) (β.app (F.obj B))
                (G'.map (α.app B))).symm ≫
              (β.nat (F.map f) ▷₂ G'.map (α.app B)) =
            eqToHom (Eq.symm (by rw [G.map_comp, Category.assoc])) ≫
              β.nat (F.map f ≫ α.app B) ≫
              eqToHom (Eq.symm (by rw [Category.assoc, G'.map_comp])) := by
        rw [β.nat_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      have hL' : ∀ {Z : G.obj (F.obj A) ⟶ G'.obj (F'.obj B)}
          (k : (β.app (F.obj A) ≫ G'.map (F.map f)) ≫ G'.map (α.app B) ⟶ Z),
          (G.map (F.map f) ◁₂ β.nat (α.app B)) ≫
              eqToHom (Category.assoc (G.map (F.map f)) (β.app (F.obj B))
                (G'.map (α.app B))).symm ≫
              (β.nat (F.map f) ▷₂ G'.map (α.app B)) ≫ k =
            eqToHom (Eq.symm (by rw [G.map_comp, Category.assoc])) ≫
              β.nat (F.map f ≫ α.app B) ≫
              eqToHom (Eq.symm (by rw [G'.map_comp, ← Category.assoc])) ≫ k := by
        intro Z k
        rw [← Category.assoc (eqToHom _) (β.nat (F.map f) ▷₂ G'.map (α.app B)) k,
          ← Category.assoc (G.map (F.map f) ◁₂ β.nat (α.app B)) _ k, hL]
        simp only [Category.assoc]
      have hR :
          (G.map (α.app A) ◁₂ β.nat (F'.map f)) ≫
              eqToHom (Category.assoc (G.map (α.app A)) (β.app (F'.obj A))
                (G'.map (F'.map f))).symm ≫
              (β.nat (α.app A) ▷₂ G'.map (F'.map f)) =
            eqToHom (Eq.symm (by rw [G.map_comp, Category.assoc])) ≫
              β.nat (α.app A ≫ F'.map f) ≫
              eqToHom (Eq.symm (by rw [Category.assoc, G'.map_comp])) := by
        rw [β.nat_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      rw [hL']
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (β.nat (F.map f ≫ α.app B)), ← β.nat_naturality (α.nat f)]
      simp only [Category.assoc]
      rw [hR]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    exact h

@[simp] lemma interchange_app {F F' : TwoFunctor C D} {G G' : TwoFunctor D E}
    (α : OplaxTwoTrans F F') (β : OplaxTwoTrans G G') (A : C) :
    (interchange α β).app A = β.nat (α.app A) := rfl

end OplaxTwoTrans

end Transformations

end CategoryTheory
