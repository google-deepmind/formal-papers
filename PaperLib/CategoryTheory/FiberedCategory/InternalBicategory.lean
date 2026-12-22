module

public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Strict 2-Categories of Internal Categories and Internal Groupoids

This module builds the strict 2-categorical infrastructure for internal categories and internal
groupoids in an ambient category `S`: internal natural transformations with vertical composition,
whiskering, and interchange; the strict `Bicategory` instances on `InternalCategory S` and
`InternalGroupoid S` together with `LocallySmall`/`EssentiallySmall` hom-categories when `S` is
locally small; invertibility of all 2-morphisms between internal groupoids; strict pullbacks in
`InternalCategory S` and `InternalGroupoid S` preserving representable full faithfulness; singleton
pretopologies on `S` and the induced cover classes; and concrete nontrivial witnesses in `Type`.

## Main declarations

- `CategoryTheory.InternalNatTrans`, `CategoryTheory.InternalNatTrans.id`,
  `CategoryTheory.InternalNatTrans.vcomp`, `CategoryTheory.InternalNatTrans.whiskerLeft`,
  `CategoryTheory.InternalNatTrans.whiskerRight`: internal natural transformations between internal
  functors, vertical composition, left/right whiskering, and interchange laws.
- `CategoryTheory.instBicategoryInternalCategory`,
  `CategoryTheory.instStrictBicategoryInternalCategory`,
  `CategoryTheory.small_internalFunctor`, `CategoryTheory.small_internalNatTrans`,
  `CategoryTheory.locallySmall_hom_internalCategory`,
  `CategoryTheory.essentiallySmall_hom_internalCategory`: the strict 2-category of internal
  categories and smallness of its hom-categories when the ambient category is locally small.
- `CategoryTheory.InternalGroupoid`, `CategoryTheory.instBicategoryInternalGroupoid`,
  `CategoryTheory.instStrictBicategoryInternalGroupoid`,
  `CategoryTheory.isIso_internalNatTrans_groupoid`,
  `CategoryTheory.locallySmall_hom_internalGroupoid`,
  `CategoryTheory.essentiallySmall_hom_internalGroupoid`: internal groupoids, their strict
  (2,1)-category structure, and smallness of hom-categories.
- `CategoryTheory.InternalCategory.pullback`, `CategoryTheory.InternalCategory.pullbackFst`,
  `CategoryTheory.InternalCategory.pullbackSnd`,
  `CategoryTheory.InternalCategory.pullback_condition`,
  `CategoryTheory.InternalCategory.pullbackSnd_postcomp_fullyFaithful`, and the corresponding
  `CategoryTheory.InternalGroupoid.pullback*` declarations: strict pullbacks of internal categories
  and internal groupoids and pullback stability of representably fully faithful 1-morphisms.
- `CategoryTheory.IsSingletonPretopology`, `CategoryTheory.internalCover`,
  `CategoryTheory.internalGroupoidCover`: singleton pretopologies on a 1-category and closure of
  the induced internal cover classes under identities, composition, and strict pullbacks.

## References

* David Michael Roberts, *On certain 2-categories admitting localisation by bicategories of
  fractions*, arXiv:1402.7108 (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace CategoryTheory

open Limits Bicategory ConcreteCategory

section GeneralizedCompHelpers

universe v u

variable {S : Type u} [Category.{v} S]

/-- Precomposition of a generalized internal composite with `k : W' ⟶ W` distributes into both
factors. -/
lemma InternalCategory.comp_compGeneralized (E : InternalCategory S) {W' W : S} (k : W' ⟶ W)
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    k ≫ E.compGeneralized f g hfg =
      E.compGeneralized (k ≫ f) (k ≫ g) (by rw [Category.assoc, hfg, Category.assoc]) := by
  rw [InternalCategory.compGeneralized_def, InternalCategory.compGeneralized_def, ← Category.assoc]
  exact congrArg (· ≫ E.compMor) (E.isPullback.hom_ext (by simp) (by simp))

/-- Congruence for `InternalCategory.compGeneralized` in its two morphism arguments. -/
lemma InternalCategory.compGeneralized_congr (E : InternalCategory S) {W : S}
    {f₁ f₂ g₁ g₂ : W ⟶ E.mor} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : f₁ ≫ E.tgt = g₁ ≫ E.src) (h₂ : f₂ ≫ E.tgt = g₂ ≫ E.src) :
    E.compGeneralized f₁ g₁ h₁ = E.compGeneralized f₂ g₂ h₂ := by
  subst hf hg; rfl

/-- An internal functor preserves generalized internal composition. -/
lemma InternalFunctor.compGeneralized_map {E B : InternalCategory S} (F : InternalFunctor E B)
    {W : S} (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    E.compGeneralized f g hfg ≫ F.map =
      B.compGeneralized (f ≫ F.map) (g ≫ F.map)
        (by rw [Category.assoc, F.map_tgt, ← Category.assoc, hfg,
          Category.assoc, ← F.map_src, ← Category.assoc]) := by
  rw [InternalCategory.compGeneralized_def, Category.assoc, F.compMor_map, ← Category.assoc,
    InternalCategory.compGeneralized_def]
  exact congrArg (· ≫ B.compMor) (B.isPullback.hom_ext (by simp) (by simp))

end GeneralizedCompHelpers

section InternalNatTransSection

universe v u

variable {S : Type u} [Category.{v} S]

/-- An *internal natural transformation* `α : InternalNatTrans F G` between parallel internal
functors `F, G : InternalFunctor E B` consists of a component morphism `app : E.obj ⟶ B.mor`
assigning to each internal object of `E` an internal arrow of `B` from `F` to `G`, satisfying the
internal naturality square. -/
@[ext]
structure InternalNatTrans {E B : InternalCategory S} (F G : InternalFunctor E B) where
  /-- Component morphism $\alpha : E_0 \to B_1$. -/
  app : E.obj ⟶ B.mor
  /-- Source of each component is given by $F_0$. -/
  app_src : app ≫ B.src = F.obj
  /-- Target of each component is given by $G_0$. -/
  app_tgt : app ≫ B.tgt = G.obj
  /-- Internal naturality $F_1 \mathbin{;} (t_E \gg \alpha) = (s_E \gg \alpha) \mathbin{;} G_1$. -/
  naturality :
    B.compGeneralized F.map (E.tgt ≫ app) (by simp [app_src]) =
      B.compGeneralized (E.src ≫ app) G.map (by simp [app_tgt])

attribute [reassoc (attr := simp)] InternalNatTrans.app_src InternalNatTrans.app_tgt

namespace InternalNatTrans

/-- The identity internal natural transformation on an internal functor `F`. -/
@[simps]
def id {E B : InternalCategory S} (F : InternalFunctor E B) : InternalNatTrans F F where
  app := F.obj ≫ B.idMor
  app_src := by simp
  app_tgt := by simp
  naturality :=
    (B.compGeneralized_congr rfl (by rw [← F.map_tgt_assoc]) _ _).trans
      ((B.compGeneralized_id F.map).trans
        ((B.id_compGeneralized F.map).symm.trans
          (B.compGeneralized_congr (by rw [F.map_src_assoc]) rfl _ _)))

/-- Explicit unfolding of `InternalNatTrans.id`. -/
lemma id_def {E B : InternalCategory S} (F : InternalFunctor E B) :
    InternalNatTrans.id F =
      { app := F.obj ≫ B.idMor, app_src := by simp, app_tgt := by simp,
        naturality := (InternalNatTrans.id F).naturality } := rfl

/-- Vertical composition of internal natural transformations. -/
@[simps]
noncomputable def vcomp {E B : InternalCategory S} {F G H : InternalFunctor E B}
    (α : InternalNatTrans F G) (β : InternalNatTrans G H) : InternalNatTrans F H where
  app := B.compGeneralized α.app β.app (by rw [α.app_tgt, β.app_src])
  app_src := by simp
  app_tgt := by simp
  naturality := by
    have h_tgt := B.comp_compGeneralized E.tgt α.app β.app (by rw [α.app_tgt, β.app_src])
    have h_src := B.comp_compGeneralized E.src α.app β.app (by rw [α.app_tgt, β.app_src])
    exact (B.compGeneralized_congr rfl h_tgt _ _).trans <|
      (B.compGeneralized_assoc _ _ _ (by simp) (by simp)).symm.trans <|
      (B.compGeneralized_congr α.naturality rfl _ _).trans <|
      (B.compGeneralized_assoc _ _ _ (by simp) (by simp)).trans <|
      (B.compGeneralized_congr rfl β.naturality _ _).trans <|
      (B.compGeneralized_assoc _ _ _ (by simp) (by simp)).symm.trans <|
      B.compGeneralized_congr h_src.symm rfl _ _

/-- Explicit unfolding of `InternalNatTrans.vcomp`. -/
lemma vcomp_def {E B : InternalCategory S} {F G H : InternalFunctor E B}
    (α : InternalNatTrans F G) (β : InternalNatTrans G H) :
    α.vcomp β =
      { app := B.compGeneralized α.app β.app (by rw [α.app_tgt, β.app_src]),
        app_src := by simp, app_tgt := by simp, naturality := (α.vcomp β).naturality } := rfl

/-- Left identity law for vertical composition of internal natural transformations. -/
@[simp]
lemma id_vcomp {E B : InternalCategory S} {F G : InternalFunctor E B}
    (α : InternalNatTrans F G) : (InternalNatTrans.id F).vcomp α = α := by
  apply InternalNatTrans.ext
  exact (B.compGeneralized_congr (by rw [id_app, ← α.app_src_assoc]) rfl _ _).trans
    (B.id_compGeneralized α.app)

/-- Right identity law for vertical composition of internal natural transformations. -/
@[simp]
lemma vcomp_id {E B : InternalCategory S} {F G : InternalFunctor E B}
    (α : InternalNatTrans F G) : α.vcomp (InternalNatTrans.id G) = α := by
  apply InternalNatTrans.ext
  exact (B.compGeneralized_congr rfl (by rw [id_app, ← α.app_tgt_assoc]) _ _).trans
    (B.compGeneralized_id α.app)

/-- Associativity of vertical composition of internal natural transformations. -/
lemma vcomp_assoc {E B : InternalCategory S} {F G H I : InternalFunctor E B}
    (α : InternalNatTrans F G) (β : InternalNatTrans G H) (γ : InternalNatTrans H I) :
    (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) := by
  apply InternalNatTrans.ext
  exact B.compGeneralized_assoc α.app β.app γ.app
    (by rw [α.app_tgt, β.app_src]) (by rw [β.app_tgt, γ.app_src])

/-- Left whiskering of an internal natural transformation by an internal functor. -/
@[simps]
def whiskerLeft {E B D : InternalCategory S} (F : InternalFunctor E B)
    {G H : InternalFunctor B D} (η : InternalNatTrans G H) :
    InternalNatTrans (F.comp G) (F.comp H) where
  app := F.obj ≫ η.app
  app_src := by simp
  app_tgt := by simp
  naturality :=
    (D.compGeneralized_congr rfl (by rw [← F.map_tgt_assoc]) _ _).trans <|
      (D.comp_compGeneralized F.map G.map (B.tgt ≫ η.app) (by simp)).symm.trans <|
      (congrArg (F.map ≫ ·) η.naturality).trans <|
      (D.comp_compGeneralized F.map (B.src ≫ η.app) H.map (by simp)).trans <|
      D.compGeneralized_congr (by rw [F.map_src_assoc]) rfl _ _

/-- Explicit unfolding of `InternalNatTrans.whiskerLeft`. -/
lemma whiskerLeft_def {E B D : InternalCategory S} (F : InternalFunctor E B)
    {G H : InternalFunctor B D} (η : InternalNatTrans G H) :
    whiskerLeft F η =
      { app := F.obj ≫ η.app, app_src := by simp, app_tgt := by simp,
        naturality := (whiskerLeft F η).naturality } := rfl

/-- Right whiskering of an internal natural transformation by an internal functor. -/
@[simps]
def whiskerRight {E B D : InternalCategory S} {F G : InternalFunctor E B}
    (η : InternalNatTrans F G) (H : InternalFunctor B D) :
    InternalNatTrans (F.comp H) (G.comp H) where
  app := η.app ≫ H.map
  app_src := by simp
  app_tgt := by simp
  naturality :=
    (D.compGeneralized_congr rfl (Category.assoc _ _ _).symm _ _).trans <|
      (H.compGeneralized_map F.map (E.tgt ≫ η.app) (by simp)).symm.trans <|
      (congrArg (· ≫ H.map) η.naturality).trans <|
      (H.compGeneralized_map (E.src ≫ η.app) G.map (by simp)).trans <|
      D.compGeneralized_congr (Category.assoc _ _ _) rfl _ _

/-- Explicit unfolding of `InternalNatTrans.whiskerRight`. -/
lemma whiskerRight_def {E B D : InternalCategory S} {F G : InternalFunctor E B}
    (η : InternalNatTrans F G) (H : InternalFunctor B D) :
    whiskerRight η H =
      { app := η.app ≫ H.map, app_src := by simp, app_tgt := by simp,
        naturality := (whiskerRight η H).naturality } := rfl

/-- Left whiskering preserves identity internal natural transformations. -/
@[simp]
lemma whiskerLeft_id {E B D : InternalCategory S} (F : InternalFunctor E B)
    (G : InternalFunctor B D) :
    whiskerLeft F (InternalNatTrans.id G) = InternalNatTrans.id (F.comp G) := by
  apply InternalNatTrans.ext
  rw [whiskerLeft_app, id_app, id_app, InternalFunctor.comp_obj, Category.assoc]

/-- Left whiskering preserves vertical composition. -/
lemma whiskerLeft_vcomp {E B D : InternalCategory S} (F : InternalFunctor E B)
    {G H I : InternalFunctor B D} (η : InternalNatTrans G H) (θ : InternalNatTrans H I) :
    whiskerLeft F (η.vcomp θ) = (whiskerLeft F η).vcomp (whiskerLeft F θ) := by
  apply InternalNatTrans.ext
  exact D.comp_compGeneralized F.obj η.app θ.app (by rw [η.app_tgt, θ.app_src])

/-- Right whiskering preserves identity internal natural transformations. -/
@[simp]
lemma id_whiskerRight {E B D : InternalCategory S} (F : InternalFunctor E B)
    (H : InternalFunctor B D) :
    whiskerRight (InternalNatTrans.id F) H = InternalNatTrans.id (F.comp H) := by
  apply InternalNatTrans.ext
  simp only [whiskerRight_app, id_app, InternalFunctor.comp_obj, Category.assoc, H.idMor_map]

/-- Right whiskering preserves vertical composition. -/
lemma vcomp_whiskerRight {E B D : InternalCategory S} {F G H : InternalFunctor E B}
    (η : InternalNatTrans F G) (θ : InternalNatTrans G H) (I : InternalFunctor B D) :
    whiskerRight (η.vcomp θ) I = (whiskerRight η I).vcomp (whiskerRight θ I) := by
  apply InternalNatTrans.ext
  exact I.compGeneralized_map η.app θ.app (by rw [η.app_tgt, θ.app_src])

/-- Interchange law between left and right whiskering of internal natural transformations. -/
lemma whisker_exchange {E B D : InternalCategory S}
    {F G : InternalFunctor E B} {H I : InternalFunctor B D}
    (η : InternalNatTrans F G) (θ : InternalNatTrans H I) :
    (whiskerLeft F θ).vcomp (whiskerRight η I) =
      (whiskerRight η H).vcomp (whiskerLeft G θ) := by
  apply InternalNatTrans.ext
  exact (D.compGeneralized_congr
      (by rw [whiskerLeft_app, ← η.app_src_assoc])
      (whiskerRight_app η I) _ _).trans <|
    (D.comp_compGeneralized η.app (B.src ≫ θ.app) I.map (by simp)).symm.trans <|
    (congrArg (η.app ≫ ·) θ.naturality.symm).trans <|
    (D.comp_compGeneralized η.app H.map (B.tgt ≫ θ.app) (by simp)).trans <|
    D.compGeneralized_congr (whiskerRight_app η H).symm
      (by rw [whiskerLeft_app, η.app_tgt_assoc]) _ _

end InternalNatTrans

end InternalNatTransSection

section InternalCategoryBicategory

universe w v u

variable {S : Type u} [Category.{v} S]

/-- Category structure on internal functors `InternalFunctor E B`, with internal natural
transformations as morphisms. -/
noncomputable instance instCategoryInternalFunctor (E B : InternalCategory S) :
    Category.{v} (InternalFunctor E B) where
  Hom := InternalNatTrans
  id := InternalNatTrans.id
  comp := InternalNatTrans.vcomp
  id_comp := InternalNatTrans.id_vcomp
  comp_id := InternalNatTrans.vcomp_id
  assoc := InternalNatTrans.vcomp_assoc

/-- Evaluating a 2-morphism conjugated by `eqToHom` on components leaves `.app` unchanged. -/
lemma InternalNatTrans.eqToHom_comp_comp_eqToHom_app {E B : InternalCategory S}
    {F₁ F₂ G₁ G₂ : InternalFunctor E B} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (α : InternalNatTrans F₂ G₁) :
    ((eqToHom hF : F₁ ⟶ F₂) ≫ (α : F₂ ⟶ G₁) ≫ (eqToHom hG : G₁ ⟶ G₂)).app = α.app := by
  subst hF hG; simp

/-- Left whiskering an `eqToHom` 2-morphism yields an `eqToHom` 2-morphism. -/
lemma InternalNatTrans.whiskerLeft_eqToHom_eq {E B D : InternalCategory S}
    (F : InternalFunctor E B) {G H : InternalFunctor B D} (h : G = H) :
    InternalNatTrans.whiskerLeft F (eqToHom h : G ⟶ H) =
      (eqToHom (congrArg F.comp h) : F.comp G ⟶ F.comp H) := by
  subst h; exact InternalNatTrans.whiskerLeft_id F G

/-- Right whiskering an `eqToHom` 2-morphism yields an `eqToHom` 2-morphism. -/
lemma InternalNatTrans.eqToHom_whiskerRight_eq {E B D : InternalCategory S}
    {F G : InternalFunctor E B} (h : F = G) (H : InternalFunctor B D) :
    InternalNatTrans.whiskerRight (eqToHom h : F ⟶ G) H =
      (eqToHom (congrArg (fun k ↦ k.comp H) h) : F.comp H ⟶ G.comp H) := by
  subst h; exact InternalNatTrans.id_whiskerRight F H

/-- The bicategory structure on `InternalCategory S`, with internal functors as 1-morphisms and
internal natural transformations as 2-morphisms. -/
noncomputable instance instBicategoryInternalCategory :
    Bicategory.{v, v} (InternalCategory S) where
  Hom := InternalFunctor
  id := InternalFunctor.id
  comp := InternalFunctor.comp
  homCategory := instCategoryInternalFunctor
  whiskerLeft {_ _ _} F {_ _} η := InternalNatTrans.whiskerLeft F η
  whiskerRight {_ _ _ _ _} η H := InternalNatTrans.whiskerRight η H
  associator F G H := eqToIso (InternalFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (InternalFunctor.id_comp F)
  rightUnitor F := eqToIso (InternalFunctor.comp_id F)
  whiskerLeft_id := InternalNatTrans.whiskerLeft_id
  whiskerLeft_comp := InternalNatTrans.whiskerLeft_vcomp
  id_whiskerLeft {a b f g} η :=
    InternalNatTrans.ext <| (Category.id_comp η.app).trans
      (InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := a) (B := b)
        (InternalFunctor.id_comp f) (InternalFunctor.id_comp g).symm η).symm
  comp_whiskerLeft {a _ _ d} F G {h h'} η :=
    InternalNatTrans.ext <| (Category.assoc F.obj G.obj η.app).trans
      (InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := a) (B := d)
        (InternalFunctor.comp_assoc F G h) (InternalFunctor.comp_assoc F G h').symm
        (InternalNatTrans.whiskerLeft F (InternalNatTrans.whiskerLeft G η))).symm
  id_whiskerRight := InternalNatTrans.id_whiskerRight
  comp_whiskerRight := InternalNatTrans.vcomp_whiskerRight
  whiskerRight_id {a b f g} η :=
    InternalNatTrans.ext <| (Category.comp_id η.app).trans
      (InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := a) (B := b)
        (InternalFunctor.comp_id f) (InternalFunctor.comp_id g).symm η).symm
  whiskerRight_comp {a _ _ d f f'} η G H :=
    InternalNatTrans.ext <| (Category.assoc η.app G.map H.map).symm.trans
      (InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := a) (B := d)
        (InternalFunctor.comp_assoc f G H).symm (InternalFunctor.comp_assoc f' G H)
        (InternalNatTrans.whiskerRight (InternalNatTrans.whiskerRight η G) H)).symm
  whisker_assoc {a _ _ d} F {g g'} η H :=
    InternalNatTrans.ext <| (Category.assoc F.obj η.app H.map).trans
      (InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := a) (B := d)
        (InternalFunctor.comp_assoc F g H) (InternalFunctor.comp_assoc F g' H).symm
        (InternalNatTrans.whiskerLeft F (InternalNatTrans.whiskerRight η H))).symm
  whisker_exchange := InternalNatTrans.whisker_exchange
  pentagon {a _ _ _ e} F G H I := by
    let h₁ := InternalFunctor.comp_assoc F G H
    let h₂ := InternalFunctor.comp_assoc F (G.comp H) I
    let h₃ := InternalFunctor.comp_assoc G H I
    let h₄ := InternalFunctor.comp_assoc (F.comp G) H I
    let h₅ := InternalFunctor.comp_assoc F G (H.comp I)
    have hr : InternalNatTrans.whiskerRight (eqToHom h₁ : (F.comp G).comp H ⟶ F.comp (G.comp H)) I =
        (eqToHom (congrArg (fun k ↦ k.comp I) h₁) :
          ((F.comp G).comp H).comp I ⟶ (F.comp (G.comp H)).comp I) :=
      InternalNatTrans.eqToHom_whiskerRight_eq h₁ I
    have hl : InternalNatTrans.whiskerLeft F (eqToHom h₃ : (G.comp H).comp I ⟶ G.comp (H.comp I)) =
        (eqToHom (congrArg F.comp h₃) :
          F.comp ((G.comp H).comp I) ⟶ F.comp (G.comp (H.comp I))) :=
      InternalNatTrans.whiskerLeft_eqToHom_eq F h₃
    change InternalNatTrans.vcomp
        (InternalNatTrans.whiskerRight (eqToHom h₁) I)
        (InternalNatTrans.vcomp (eqToHom h₂) (InternalNatTrans.whiskerLeft F (eqToHom h₃))) =
      InternalNatTrans.vcomp (eqToHom h₄) (eqToHom h₅)
    rw [hr, hl]
    change eqToHom _ ≫ eqToHom h₂ ≫ eqToHom _ = eqToHom h₄ ≫ eqToHom h₅
    simp only [eqToHom_trans]
  triangle {a b c} F G := by
    let h₁ := InternalFunctor.comp_assoc F (InternalFunctor.id b) G
    let h₂ := InternalFunctor.id_comp G
    let h₃ := InternalFunctor.comp_id F
    have hl : InternalNatTrans.whiskerLeft F (eqToHom h₂ : (InternalFunctor.id b).comp G ⟶ G) =
        (eqToHom (congrArg F.comp h₂) : F.comp ((InternalFunctor.id b).comp G) ⟶ F.comp G) :=
      InternalNatTrans.whiskerLeft_eqToHom_eq F h₂
    have hr : InternalNatTrans.whiskerRight (eqToHom h₃ : F.comp (InternalFunctor.id b) ⟶ F) G =
        (eqToHom (congrArg (fun k ↦ k.comp G) h₃) :
          (F.comp (InternalFunctor.id b)).comp G ⟶ F.comp G) :=
      InternalNatTrans.eqToHom_whiskerRight_eq h₃ G
    change InternalNatTrans.vcomp (eqToHom h₁) (InternalNatTrans.whiskerLeft F (eqToHom h₂)) =
      InternalNatTrans.whiskerRight (eqToHom h₃) G
    rw [hl, hr]
    change eqToHom h₁ ≫ eqToHom _ = eqToHom _
    simp only [eqToHom_trans]

@[simp]
lemma InternalFunctor.hom_id_app {E B : InternalCategory S} (F : E ⟶ B) :
    (𝟙 F : F ⟶ F).app = F.obj ≫ B.idMor := rfl

@[simp]
lemma InternalFunctor.hom_comp_app {E B : InternalCategory S} {F G H : E ⟶ B}
    (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).app = B.compGeneralized α.app β.app (by rw [α.app_tgt, β.app_src]) := rfl

/-- `InternalCategory S` is a strict 2-category (its unitors and associators are equalities). -/
instance instStrictBicategoryInternalCategory : Bicategory.Strict (InternalCategory S) where
  id_comp {_ _} F := InternalFunctor.id_comp F
  comp_id {_ _} F := InternalFunctor.comp_id F
  assoc {_ _ _ _} F G H := InternalFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
lemma InternalCategory.bicategory_id_obj (E : InternalCategory S) :
    (𝟙 E : E ⟶ E).obj = 𝟙 E.obj := rfl

@[simp]
lemma InternalCategory.bicategory_id_map (E : InternalCategory S) :
    (𝟙 E : E ⟶ E).map = 𝟙 E.mor := rfl

@[simp]
lemma InternalCategory.bicategory_comp_obj {E B D : InternalCategory S} (F : E ⟶ B) (G : B ⟶ D) :
    (F ≫ G).obj = F.obj ≫ G.obj := rfl

@[simp]
lemma InternalCategory.bicategory_comp_map {E B D : InternalCategory S} (F : E ⟶ B) (G : B ⟶ D) :
    (F ≫ G).map = F.map ≫ G.map := rfl

@[simp]
lemma InternalCategory.whiskerLeft_app {E B D : InternalCategory S} (F : E ⟶ B)
    {G H : B ⟶ D} (η : G ⟶ H) : (F ◁ η).app = F.obj ≫ η.app := rfl

@[simp]
lemma InternalCategory.whiskerRight_app {E B D : InternalCategory S} {F G : E ⟶ B}
    (η : F ⟶ G) (H : B ⟶ D) : (η ▷ H).app = η.app ≫ H.map := rfl

/-- When `S` is `w`-locally small, the type of internal functors `InternalFunctor E B` is
`w`-small. -/
instance small_internalFunctor [LocallySmall.{w} S] (E B : InternalCategory S) :
    Small.{w} (InternalFunctor E B) :=
  small_of_injective (f := fun F : InternalFunctor E B ↦ (F.obj, F.map)) fun _ _ h ↦
    InternalFunctor.ext (congrArg _root_.Prod.fst h) (congrArg _root_.Prod.snd h)

/-- When `S` is `w`-locally small, the type of internal natural transformations between two
parallel internal functors is `w`-small. -/
instance small_internalNatTrans [LocallySmall.{w} S] {E B : InternalCategory S}
    (F G : InternalFunctor E B) : Small.{w} (InternalNatTrans F G) :=
  small_of_injective (f := InternalNatTrans.app) fun _ _ h ↦ InternalNatTrans.ext h

/-- When `S` is `w`-locally small, every hom-category `E ⟶ B` in `InternalCategory S` is
`w`-locally small. -/
instance locallySmall_hom_internalCategory [LocallySmall.{w} S] (E B : InternalCategory S) :
    LocallySmall.{w} (E ⟶ B) where
  hom_small F G := small_internalNatTrans F G

/-- When `S` is `w`-locally small, every hom-category `E ⟶ B` in `InternalCategory S` is
`w`-essentially small. -/
instance essentiallySmall_hom_internalCategory [LocallySmall.{w} S] (E B : InternalCategory S) :
    EssentiallySmall.{w} (E ⟶ B) :=
  have : Small.{w} (E ⟶ B) := small_internalFunctor E B
  essentiallySmall_of_small_of_locallySmall (E ⟶ B)

end InternalCategoryBicategory

section InternalGroupoidSection

universe w v u

variable {S : Type u} [Category.{v} S]

/-- An *internal groupoid* in an ambient category `S` is an internal category equipped with an
inversion morphism `invMor : mor ⟶ mor` swapping source and target and satisfying the left and
right inverse laws for internal composition. -/
structure InternalGroupoid (S : Type u) [Category.{v} S] extends InternalCategory S where
  /-- Inversion morphism $i : G_1 \to G_1$. -/
  invMor : mor ⟶ mor
  /-- Source of an inverse morphism is the target of the original morphism. -/
  inv_src : invMor ≫ src = tgt
  /-- Target of an inverse morphism is the source of the original morphism. -/
  inv_tgt : invMor ≫ tgt = src
  /-- Left inverse law $f^{-1} \mathbin{;} f = e(t(f))$. -/
  inv_comp_mor :
    toInternalCategory.compGeneralized invMor (𝟙 mor) (by rw [inv_tgt, Category.id_comp]) =
      tgt ≫ idMor
  /-- Right inverse law $f \mathbin{;} f^{-1} = e(s(f))$. -/
  comp_inv_mor :
    toInternalCategory.compGeneralized (𝟙 mor) invMor (by rw [Category.id_comp, inv_src]) =
      src ≫ idMor

attribute [reassoc (attr := simp)] InternalGroupoid.inv_src InternalGroupoid.inv_tgt

namespace InternalGroupoid

/-- Generalized left inverse law for internal composition in an internal groupoid. -/
@[simp]
lemma inv_compGeneralized (G : InternalGroupoid S) {W : S} (f : W ⟶ G.mor) :
    G.compGeneralized (f ≫ G.invMor) f (by simp) = f ≫ G.tgt ≫ G.idMor := by
  simpa only [InternalCategory.comp_compGeneralized, Category.comp_id, Category.assoc] using
    congrArg (f ≫ ·) G.inv_comp_mor

/-- Generalized right inverse law for internal composition in an internal groupoid. -/
@[simp]
lemma compGeneralized_inv (G : InternalGroupoid S) {W : S} (f : W ⟶ G.mor) :
    G.compGeneralized f (f ≫ G.invMor) (by simp) = f ≫ G.src ≫ G.idMor := by
  simpa only [InternalCategory.comp_compGeneralized, Category.comp_id, Category.assoc] using
    congrArg (f ≫ ·) G.comp_inv_mor

/-- Every internal functor between internal groupoids automatically commutes with inversion. -/
@[reassoc]
lemma map_invMor {G H : InternalGroupoid S}
    (F : InternalFunctor G.toInternalCategory H.toInternalCategory) :
    G.invMor ≫ F.map = F.map ≫ H.invMor := by
  have h_right : (G.invMor ≫ F.map) ≫ H.tgt ≫ H.idMor =
      H.compGeneralized F.map (F.map ≫ H.invMor) (by simp) := by
    rw [H.compGeneralized_inv, Category.assoc, F.map_tgt_assoc, G.inv_tgt_assoc, F.map_src_assoc]
  have h_left : H.compGeneralized (G.invMor ≫ F.map) F.map (by simp) =
      (F.map ≫ H.invMor) ≫ H.src ≫ H.idMor :=
    (H.compGeneralized_congr rfl (Category.id_comp _).symm _ _).trans <|
      (F.compGeneralized_map G.invMor (𝟙 G.mor) (by simp)).symm.trans <|
      (congrArg (· ≫ F.map) G.inv_comp_mor).trans (by simp [Category.assoc])
  exact (H.compGeneralized_id (G.invMor ≫ F.map)).symm.trans <|
    (H.compGeneralized_congr rfl h_right _ _).trans <|
    (H.compGeneralized_assoc _ _ _ (by simp) (by simp)).symm.trans <|
    (H.compGeneralized_congr h_left rfl _ _).trans <|
    H.id_compGeneralized (F.map ≫ H.invMor)

/-- The inverse of an internal natural transformation into an internal groupoid. -/
@[simps]
def invNatTrans {E : InternalCategory S} {H : InternalGroupoid S}
    {F G : InternalFunctor E H.toInternalCategory}
    (α : InternalNatTrans F G) : InternalNatTrans G F where
  app := α.app ≫ H.invMor
  app_src := by simp
  app_tgt := by simp
  naturality := by
    have h₁ : F.map ≫ H.tgt ≫ H.idMor =
        H.compGeneralized (E.tgt ≫ α.app) (E.tgt ≫ α.app ≫ H.invMor) (by simp) := by
      have h₁' : F.map ≫ H.tgt ≫ H.idMor =
          H.compGeneralized (E.tgt ≫ α.app) ((E.tgt ≫ α.app) ≫ H.invMor) (by simp) := by
        rw [H.compGeneralized_inv (E.tgt ≫ α.app), Category.assoc, α.app_src_assoc,
          ← F.map_tgt_assoc]
      exact h₁'.trans (H.compGeneralized_congr rfl (Category.assoc _ _ _) _ _)
    have h₂ : H.compGeneralized (E.src ≫ α.app ≫ H.invMor) (E.src ≫ α.app) (by simp) =
        G.map ≫ H.src ≫ H.idMor := by
      have h₂' : H.compGeneralized ((E.src ≫ α.app) ≫ H.invMor) (E.src ≫ α.app) (by simp) =
          G.map ≫ H.src ≫ H.idMor := by
        rw [H.inv_compGeneralized (E.src ≫ α.app), Category.assoc, α.app_tgt_assoc,
          ← G.map_src_assoc]
      exact (H.compGeneralized_congr (Category.assoc _ _ _).symm rfl _ _).trans h₂'
    calc
      H.compGeneralized G.map (E.tgt ≫ α.app ≫ H.invMor) (by simp)
          = H.compGeneralized
              (H.compGeneralized (G.map ≫ H.src ≫ H.idMor) G.map (by simp))
              (E.tgt ≫ α.app ≫ H.invMor) (by simp) :=
            H.compGeneralized_congr (H.id_compGeneralized G.map).symm rfl _ _
      _ = H.compGeneralized
              (H.compGeneralized
                (H.compGeneralized (E.src ≫ α.app ≫ H.invMor) (E.src ≫ α.app) (by simp))
                G.map (by simp))
              (E.tgt ≫ α.app ≫ H.invMor) (by simp) :=
            H.compGeneralized_congr (H.compGeneralized_congr h₂.symm rfl _ _) rfl _ _
      _ = H.compGeneralized
              (H.compGeneralized (E.src ≫ α.app ≫ H.invMor)
                (H.compGeneralized (E.src ≫ α.app) G.map (by simp)) (by simp))
              (E.tgt ≫ α.app ≫ H.invMor) (by simp) :=
            H.compGeneralized_congr
              (H.compGeneralized_assoc (E.src ≫ α.app ≫ H.invMor) (E.src ≫ α.app) G.map
                (by simp) (by simp)) rfl _ _
      _ = H.compGeneralized
              (H.compGeneralized (E.src ≫ α.app ≫ H.invMor)
                (H.compGeneralized F.map (E.tgt ≫ α.app) (by simp)) (by simp))
              (E.tgt ≫ α.app ≫ H.invMor) (by simp) :=
            H.compGeneralized_congr (H.compGeneralized_congr rfl α.naturality.symm _ _) rfl _ _
      _ = H.compGeneralized (E.src ≫ α.app ≫ H.invMor)
              (H.compGeneralized
                (H.compGeneralized F.map (E.tgt ≫ α.app) (by simp))
                (E.tgt ≫ α.app ≫ H.invMor) (by simp)) (by simp) :=
            H.compGeneralized_assoc (E.src ≫ α.app ≫ H.invMor)
              (H.compGeneralized F.map (E.tgt ≫ α.app) (by simp))
              (E.tgt ≫ α.app ≫ H.invMor) (by simp) (by simp)
      _ = H.compGeneralized (E.src ≫ α.app ≫ H.invMor)
              (H.compGeneralized F.map
                (H.compGeneralized (E.tgt ≫ α.app) (E.tgt ≫ α.app ≫ H.invMor) (by simp))
                (by simp)) (by simp) :=
            H.compGeneralized_congr rfl
              (H.compGeneralized_assoc F.map (E.tgt ≫ α.app) (E.tgt ≫ α.app ≫ H.invMor)
                (by simp) (by simp)) _ _
      _ = H.compGeneralized (E.src ≫ α.app ≫ H.invMor)
              (H.compGeneralized F.map (F.map ≫ H.tgt ≫ H.idMor) (by simp)) (by simp) :=
            H.compGeneralized_congr rfl (H.compGeneralized_congr rfl h₁.symm _ _) _ _
      _ = H.compGeneralized (E.src ≫ α.app ≫ H.invMor) F.map (by simp) :=
            H.compGeneralized_congr rfl (H.compGeneralized_id F.map) _ _

/-- Explicit unfolding of `InternalGroupoid.invNatTrans`. -/
lemma invNatTrans_def {E : InternalCategory S} {H : InternalGroupoid S}
    {F G : InternalFunctor E H.toInternalCategory} (α : InternalNatTrans F G) :
    invNatTrans α =
      { app := α.app ≫ H.invMor, app_src := by simp, app_tgt := by simp,
        naturality := (invNatTrans α).naturality } := rfl

/-- Right inverse law for `InternalGroupoid.invNatTrans`. -/
@[simp]
lemma comp_invNatTrans {E : InternalCategory S} {H : InternalGroupoid S}
    {F G : InternalFunctor E H.toInternalCategory} (α : InternalNatTrans F G) :
    α.vcomp (invNatTrans α) = InternalNatTrans.id F := by
  ext; simp [InternalNatTrans.vcomp_app, invNatTrans_app, InternalNatTrans.id_app]

/-- Left inverse law for `InternalGroupoid.invNatTrans`. -/
@[simp]
lemma invNatTrans_comp {E : InternalCategory S} {H : InternalGroupoid S}
    {F G : InternalFunctor E H.toInternalCategory} (α : InternalNatTrans F G) :
    (invNatTrans α).vcomp α = InternalNatTrans.id G := by
  ext; simp [InternalNatTrans.vcomp_app, invNatTrans_app, InternalNatTrans.id_app]

end InternalGroupoid

/-- The bicategory structure on `InternalGroupoid S`, induced from `InternalCategory S`. -/
noncomputable instance instBicategoryInternalGroupoid :
    Bicategory.{v, v} (InternalGroupoid S) where
  Hom X Y := InternalFunctor X.toInternalCategory Y.toInternalCategory
  id X := InternalFunctor.id X.toInternalCategory
  comp F G := InternalFunctor.comp F G
  homCategory X Y := instCategoryInternalFunctor X.toInternalCategory Y.toInternalCategory
  whiskerLeft {_ _ _} F {_ _} η := InternalNatTrans.whiskerLeft F η
  whiskerRight {_ _ _ _ _} η H := InternalNatTrans.whiskerRight η H
  associator F G H := eqToIso (InternalFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (InternalFunctor.id_comp F)
  rightUnitor F := eqToIso (InternalFunctor.comp_id F)
  whiskerLeft_id := InternalNatTrans.whiskerLeft_id
  whiskerLeft_comp := InternalNatTrans.whiskerLeft_vcomp
  id_whiskerLeft {a b _ _} η :=
    Bicategory.id_whiskerLeft (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) η
  comp_whiskerLeft {a b c d} F G {_ _} η :=
    Bicategory.comp_whiskerLeft (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) (c := c.toInternalCategory) (d := d.toInternalCategory) F G η
  id_whiskerRight := InternalNatTrans.id_whiskerRight
  comp_whiskerRight := InternalNatTrans.vcomp_whiskerRight
  whiskerRight_id {a b _ _} η :=
    Bicategory.whiskerRight_id (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) η
  whiskerRight_comp {a b c d _ _} η G H :=
    Bicategory.whiskerRight_comp (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) (c := c.toInternalCategory) (d := d.toInternalCategory) η G H
  whisker_assoc {a b c d} F {_ _} η H :=
    Bicategory.whisker_assoc (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) (c := c.toInternalCategory) (d := d.toInternalCategory) F η H
  whisker_exchange := InternalNatTrans.whisker_exchange
  pentagon {a b c d e} F G H I :=
    Bicategory.pentagon (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) (c := c.toInternalCategory) (d := d.toInternalCategory)
      (e := e.toInternalCategory) F G H I
  triangle {a b c} F G :=
    Bicategory.triangle (B := InternalCategory S) (a := a.toInternalCategory)
      (b := b.toInternalCategory) (c := c.toInternalCategory) F G

/-- `InternalGroupoid S` is a strict 2-category. -/
instance instStrictBicategoryInternalGroupoid : Bicategory.Strict (InternalGroupoid S) where
  id_comp {_ _} F := InternalFunctor.id_comp F
  comp_id {_ _} F := InternalFunctor.comp_id F
  assoc {_ _ _ _} F G H := InternalFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Every 2-morphism in `InternalGroupoid S` is an isomorphism, making `InternalGroupoid S` a
strict (2,1)-category. -/
instance isIso_internalNatTrans_groupoid {X Y : InternalGroupoid S} {F G : X ⟶ Y}
    (α : F ⟶ G) : IsIso α :=
  ⟨⟨InternalGroupoid.invNatTrans α,
    InternalGroupoid.comp_invNatTrans α,
    InternalGroupoid.invNatTrans_comp α⟩⟩

/-- When `S` is `w`-locally small, the type of 1-morphisms `X ⟶ Y` in `InternalGroupoid S` is
`w`-small. -/
instance small_internalGroupoidHom [LocallySmall.{w} S] (X Y : InternalGroupoid S) :
    Small.{w} (X ⟶ Y) :=
  small_internalFunctor X.toInternalCategory Y.toInternalCategory

/-- When `S` is `w`-locally small, every hom-category `X ⟶ Y` in `InternalGroupoid S` is
`w`-locally small. -/
instance locallySmall_hom_internalGroupoid [LocallySmall.{w} S] (X Y : InternalGroupoid S) :
    LocallySmall.{w} (X ⟶ Y) where
  hom_small F G := small_internalNatTrans F G

/-- When `S` is `w`-locally small, every hom-category `X ⟶ Y` in `InternalGroupoid S` is
`w`-essentially small. -/
instance essentiallySmall_hom_internalGroupoid [LocallySmall.{w} S] (X Y : InternalGroupoid S) :
    EssentiallySmall.{w} (X ⟶ Y) :=
  essentiallySmall_of_small_of_locallySmall (X ⟶ Y)

end InternalGroupoidSection

section InternalPullbacks

universe v u

variable {S : Type u} [Category.{v} S] [HasPullbacks S]

namespace InternalCategory

section Construction

variable {U Y Z : InternalCategory S} (w : U ⟶ Z) (f : Y ⟶ Z)

/-- Source morphism of `InternalCategory.pullback w f`. -/
noncomputable abbrev pullbackSrc : Limits.pullback w.map f.map ⟶ Limits.pullback w.obj f.obj :=
  Limits.pullback.lift
    (Limits.pullback.fst w.map f.map ≫ U.src) (Limits.pullback.snd w.map f.map ≫ Y.src)
    (by rw [Category.assoc, ← w.map_src, ← Category.assoc, Limits.pullback.condition,
      Category.assoc, f.map_src, Category.assoc])

/-- Target morphism of `InternalCategory.pullback w f`. -/
noncomputable abbrev pullbackTgt : Limits.pullback w.map f.map ⟶ Limits.pullback w.obj f.obj :=
  Limits.pullback.lift
    (Limits.pullback.fst w.map f.map ≫ U.tgt) (Limits.pullback.snd w.map f.map ≫ Y.tgt)
    (by rw [Category.assoc, ← w.map_tgt, ← Category.assoc, Limits.pullback.condition,
      Category.assoc, f.map_tgt, Category.assoc])

/-- Identity-assigning morphism of `InternalCategory.pullback w f`. -/
noncomputable abbrev pullbackIdMor :
    Limits.pullback w.obj f.obj ⟶ Limits.pullback w.map f.map :=
  Limits.pullback.lift
    (Limits.pullback.fst w.obj f.obj ≫ U.idMor) (Limits.pullback.snd w.obj f.obj ≫ Y.idMor)
    (by rw [Category.assoc, w.idMor_map, ← Category.assoc, Limits.pullback.condition,
      Category.assoc, ← f.idMor_map, Category.assoc])

/-- First projection compatibility for composable pairs in `InternalCategory.pullback w f`. -/
lemma pullback_fst_tgt_eq_snd_src :
    (Limits.pullback.fst (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.fst w.map f.map) ≫
        U.tgt =
      (Limits.pullback.snd (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.fst w.map f.map) ≫
        U.src := by
  simpa only [Category.assoc, Limits.pullback.lift_fst] using
    congrArg (· ≫ Limits.pullback.fst w.obj f.obj)
      (Limits.pullback.condition (f := pullbackTgt w f) (g := pullbackSrc w f))

/-- Second projection compatibility for composable pairs in `InternalCategory.pullback w f`. -/
lemma pullback_snd_tgt_eq_snd_src :
    (Limits.pullback.fst (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.snd w.map f.map) ≫
        Y.tgt =
      (Limits.pullback.snd (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.snd w.map f.map) ≫
        Y.src := by
  simpa only [Category.assoc, Limits.pullback.lift_snd] using
    congrArg (· ≫ Limits.pullback.snd w.obj f.obj)
      (Limits.pullback.condition (f := pullbackTgt w f) (g := pullbackSrc w f))

/-- Composition morphism of `InternalCategory.pullback w f`. -/
noncomputable abbrev pullbackCompMor :
    Limits.pullback (pullbackTgt w f) (pullbackSrc w f) ⟶ Limits.pullback w.map f.map :=
  Limits.pullback.lift
    (U.compGeneralized
      (Limits.pullback.fst (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.fst w.map f.map)
      (Limits.pullback.snd (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.fst w.map f.map)
      (pullback_fst_tgt_eq_snd_src w f))
    (Y.compGeneralized
      (Limits.pullback.fst (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.snd w.map f.map)
      (Limits.pullback.snd (pullbackTgt w f) (pullbackSrc w f) ≫ Limits.pullback.snd w.map f.map)
      (pullback_snd_tgt_eq_snd_src w f))
    (by
      rw [w.compGeneralized_map, f.compGeneralized_map]
      exact Z.compGeneralized_congr
        (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc])
        (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]) _ _)

private lemma pb_lift_compMor_fst {W : S}
    (a b : W ⟶ Limits.pullback w.map f.map)
    (hab : a ≫ pullbackTgt w f = b ≫ pullbackSrc w f) :
    ((IsPullback.of_hasPullback (pullbackTgt w f) (pullbackSrc w f)).lift a b hab ≫
        pullbackCompMor w f) ≫ Limits.pullback.fst w.map f.map =
      U.compGeneralized (a ≫ Limits.pullback.fst w.map f.map)
        (b ≫ Limits.pullback.fst w.map f.map)
        (by
          simpa only [Category.assoc, Limits.pullback.lift_fst] using
            congrArg (· ≫ Limits.pullback.fst w.obj f.obj) hab) := by
  rw [Category.assoc, Limits.pullback.lift_fst, U.comp_compGeneralized]
  exact U.compGeneralized_congr (by simp) (by simp) _ _

private lemma pb_lift_compMor_snd {W : S}
    (a b : W ⟶ Limits.pullback w.map f.map)
    (hab : a ≫ pullbackTgt w f = b ≫ pullbackSrc w f) :
    ((IsPullback.of_hasPullback (pullbackTgt w f) (pullbackSrc w f)).lift a b hab ≫
        pullbackCompMor w f) ≫ Limits.pullback.snd w.map f.map =
      Y.compGeneralized (a ≫ Limits.pullback.snd w.map f.map)
        (b ≫ Limits.pullback.snd w.map f.map)
        (by
          simpa only [Category.assoc, Limits.pullback.lift_snd] using
            congrArg (· ≫ Limits.pullback.snd w.obj f.obj) hab) := by
  rw [Category.assoc, Limits.pullback.lift_snd, Y.comp_compGeneralized]
  exact Y.compGeneralized_congr (by simp) (by simp) _ _

/-- The strict pullback of two internal functors `w : U ⟶ Z` and `f : Y ⟶ Z` in
`InternalCategory S`, computed levelwise via pullbacks in `S`. -/
@[simps, implicit_reducible]
noncomputable def pullback : InternalCategory S where
  obj := Limits.pullback w.obj f.obj
  mor := Limits.pullback w.map f.map
  compDom := Limits.pullback (pullbackTgt w f) (pullbackSrc w f)
  src := pullbackSrc w f
  tgt := pullbackTgt w f
  idMor := pullbackIdMor w f
  fst := Limits.pullback.fst (pullbackTgt w f) (pullbackSrc w f)
  snd := Limits.pullback.snd (pullbackTgt w f) (pullbackSrc w f)
  isPullback := IsPullback.of_hasPullback (pullbackTgt w f) (pullbackSrc w f)
  compMor := pullbackCompMor w f
  id_src := Limits.pullback.hom_ext (by simp) (by simp)
  id_tgt := Limits.pullback.hom_ext (by simp) (by simp)
  comp_src := Limits.pullback.hom_ext (by simp) (by simp)
  comp_tgt := Limits.pullback.hom_ext (by simp) (by simp)
  id_comp_mor := Limits.pullback.hom_ext
    (by
      rw [pb_lift_compMor_fst]
      have hsrc : (pullbackSrc w f ≫ pullbackIdMor w f) ≫ Limits.pullback.fst w.map f.map =
          Limits.pullback.fst w.map f.map ≫ U.src ≫ U.idMor := by simp
      exact (U.compGeneralized_congr hsrc (Category.id_comp _) _ _).trans
        (by rw [U.id_compGeneralized, Category.id_comp]))
    (by
      rw [pb_lift_compMor_snd]
      have hsrc : (pullbackSrc w f ≫ pullbackIdMor w f) ≫ Limits.pullback.snd w.map f.map =
          Limits.pullback.snd w.map f.map ≫ Y.src ≫ Y.idMor := by simp
      exact (Y.compGeneralized_congr hsrc (Category.id_comp _) _ _).trans
        (by rw [Y.id_compGeneralized, Category.id_comp]))
  comp_id_mor := Limits.pullback.hom_ext
    (by
      rw [pb_lift_compMor_fst]
      have htgt : (pullbackTgt w f ≫ pullbackIdMor w f) ≫ Limits.pullback.fst w.map f.map =
          Limits.pullback.fst w.map f.map ≫ U.tgt ≫ U.idMor := by simp
      exact (U.compGeneralized_congr (Category.id_comp _) htgt _ _).trans
        (by rw [U.compGeneralized_id, Category.id_comp]))
    (by
      rw [pb_lift_compMor_snd]
      have htgt : (pullbackTgt w f ≫ pullbackIdMor w f) ≫ Limits.pullback.snd w.map f.map =
          Limits.pullback.snd w.map f.map ≫ Y.tgt ≫ Y.idMor := by simp
      exact (Y.compGeneralized_congr (Category.id_comp _) htgt _ _).trans
        (by rw [Y.compGeneralized_id, Category.id_comp]))
  assoc_mor := fun {W} a b c hab hbc ↦ Limits.pullback.hom_ext
    (by
      have hab₁ : (a ≫ Limits.pullback.fst w.map f.map) ≫ U.tgt =
          (b ≫ Limits.pullback.fst w.map f.map) ≫ U.src := by
        simpa only [Category.assoc, Limits.pullback.lift_fst] using
          congrArg (· ≫ Limits.pullback.fst w.obj f.obj) hab
      have hbc₁ : (b ≫ Limits.pullback.fst w.map f.map) ≫ U.tgt =
          (c ≫ Limits.pullback.fst w.map f.map) ≫ U.src := by
        simpa only [Category.assoc, Limits.pullback.lift_fst] using
          congrArg (· ≫ Limits.pullback.fst w.obj f.obj) hbc
      exact (pb_lift_compMor_fst w f _ c _).trans <|
        (U.compGeneralized_congr (pb_lift_compMor_fst w f a b hab) rfl _ _).trans <|
        (U.compGeneralized_assoc _ _ _ hab₁ hbc₁).trans <|
        (U.compGeneralized_congr rfl (pb_lift_compMor_fst w f b c hbc).symm _ _).trans <|
        (pb_lift_compMor_fst w f a _ _).symm)
    (by
      have hab₂ : (a ≫ Limits.pullback.snd w.map f.map) ≫ Y.tgt =
          (b ≫ Limits.pullback.snd w.map f.map) ≫ Y.src := by
        simpa only [Category.assoc, Limits.pullback.lift_snd] using
          congrArg (· ≫ Limits.pullback.snd w.obj f.obj) hab
      have hbc₂ : (b ≫ Limits.pullback.snd w.map f.map) ≫ Y.tgt =
          (c ≫ Limits.pullback.snd w.map f.map) ≫ Y.src := by
        simpa only [Category.assoc, Limits.pullback.lift_snd] using
          congrArg (· ≫ Limits.pullback.snd w.obj f.obj) hbc
      exact (pb_lift_compMor_snd w f _ c _).trans <|
        (Y.compGeneralized_congr (pb_lift_compMor_snd w f a b hab) rfl _ _).trans <|
        (Y.compGeneralized_assoc _ _ _ hab₂ hbc₂).trans <|
        (Y.compGeneralized_congr rfl (pb_lift_compMor_snd w f b c hbc).symm _ _).trans <|
        (pb_lift_compMor_snd w f a _ _).symm)

/-- First projection out of the strict pullback `InternalCategory.pullback w f`. -/
@[simps!]
noncomputable def pullbackFst : pullback w f ⟶ U :=
  { obj := Limits.pullback.fst w.obj f.obj
    map := Limits.pullback.fst w.map f.map
    map_src := (Limits.pullback.lift_fst _ _ _).symm
    map_tgt := (Limits.pullback.lift_fst _ _ _).symm
    idMor_map := Limits.pullback.lift_fst _ _ _
    compMor_map := Limits.pullback.lift_fst _ _ _ }

/-- Explicit unfolding of `InternalCategory.pullbackFst`. -/
lemma pullbackFst_def :
    pullbackFst w f =
      { obj := Limits.pullback.fst w.obj f.obj
        map := Limits.pullback.fst w.map f.map
        map_src := (pullbackFst w f).map_src
        map_tgt := (pullbackFst w f).map_tgt
        idMor_map := (pullbackFst w f).idMor_map
        compMor_map := (pullbackFst w f).compMor_map } := rfl

/-- Second projection out of the strict pullback `InternalCategory.pullback w f`. -/
@[simps!]
noncomputable def pullbackSnd : pullback w f ⟶ Y :=
  { obj := Limits.pullback.snd w.obj f.obj
    map := Limits.pullback.snd w.map f.map
    map_src := (Limits.pullback.lift_snd _ _ _).symm
    map_tgt := (Limits.pullback.lift_snd _ _ _).symm
    idMor_map := Limits.pullback.lift_snd _ _ _
    compMor_map := Limits.pullback.lift_snd _ _ _ }

/-- Explicit unfolding of `InternalCategory.pullbackSnd`. -/
lemma pullbackSnd_def :
    pullbackSnd w f =
      { obj := Limits.pullback.snd w.obj f.obj
        map := Limits.pullback.snd w.map f.map
        map_src := (pullbackSnd w f).map_src
        map_tgt := (pullbackSnd w f).map_tgt
        idMor_map := (pullbackSnd w f).idMor_map
        compMor_map := (pullbackSnd w f).compMor_map } := rfl

/-- Strict commutativity of the pullback square in `InternalCategory S`. -/
lemma pullback_condition : pullbackFst w f ≫ w = pullbackSnd w f ≫ f :=
  InternalFunctor.ext Limits.pullback.condition Limits.pullback.condition

/-- Lifting a compatible pair of 2-morphisms into `InternalCategory.pullback w f`. -/
noncomputable def pullbackLiftNatTrans {A : InternalCategory S}
    {g₁ g₂ : A ⟶ pullback w f}
    (γ : g₁ ≫ pullbackFst w f ⟶ g₂ ≫ pullbackFst w f)
    (β : g₁ ≫ pullbackSnd w f ⟶ g₂ ≫ pullbackSnd w f)
    (hγβ : γ.app ≫ w.map = β.app ≫ f.map) : g₁ ⟶ g₂ :=
  { app := Limits.pullback.lift γ.app β.app hγβ
    app_src := Limits.pullback.hom_ext
      (by
        rw [Category.assoc, pullback_src, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
        exact γ.app_src)
      (by
        rw [Category.assoc, pullback_src, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
        exact β.app_src)
    app_tgt := Limits.pullback.hom_ext
      (by
        rw [Category.assoc, pullback_tgt, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
        exact γ.app_tgt)
      (by
        rw [Category.assoc, pullback_tgt, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
        exact β.app_tgt)
    naturality := Limits.pullback.hom_ext
      (by
        change (pullback w f).compGeneralized g₁.map _ _ ≫ (pullbackFst w f).map =
          (pullback w f).compGeneralized _ g₂.map _ ≫ (pullbackFst w f).map
        rw [(pullbackFst w f).compGeneralized_map, (pullbackFst w f).compGeneralized_map]
        have h₁ : (A.tgt ≫ Limits.pullback.lift γ.app β.app hγβ) ≫ (pullbackFst w f).map =
            A.tgt ≫ γ.app := by simp
        have h₂ : A.src ≫ γ.app =
            (A.src ≫ Limits.pullback.lift γ.app β.app hγβ) ≫ (pullbackFst w f).map := by simp
        exact (U.compGeneralized_congr rfl h₁ _ _).trans
          (γ.naturality.trans (U.compGeneralized_congr h₂ rfl _ _)))
      (by
        change (pullback w f).compGeneralized g₁.map _ _ ≫ (pullbackSnd w f).map =
          (pullback w f).compGeneralized _ g₂.map _ ≫ (pullbackSnd w f).map
        rw [(pullbackSnd w f).compGeneralized_map, (pullbackSnd w f).compGeneralized_map]
        have h₁ : (A.tgt ≫ Limits.pullback.lift γ.app β.app hγβ) ≫ (pullbackSnd w f).map =
            A.tgt ≫ β.app := by simp
        have h₂ : A.src ≫ β.app =
            (A.src ≫ Limits.pullback.lift γ.app β.app hγβ) ≫ (pullbackSnd w f).map := by simp
        exact (Y.compGeneralized_congr rfl h₁ _ _).trans
          (β.naturality.trans (Y.compGeneralized_congr h₂ rfl _ _))) }

@[simp]
lemma pullbackLiftNatTrans_app {A : InternalCategory S} {g₁ g₂ : A ⟶ pullback w f}
    (γ : g₁ ≫ pullbackFst w f ⟶ g₂ ≫ pullbackFst w f)
    (β : g₁ ≫ pullbackSnd w f ⟶ g₂ ≫ pullbackSnd w f)
    (hγβ : γ.app ≫ w.map = β.app ≫ f.map) :
    (pullbackLiftNatTrans w f γ β hγβ).app = Limits.pullback.lift γ.app β.app hγβ := rfl

@[simp]
lemma pullbackLiftNatTrans_whiskerRight_fst {A : InternalCategory S} {g₁ g₂ : A ⟶ pullback w f}
    (γ : g₁ ≫ pullbackFst w f ⟶ g₂ ≫ pullbackFst w f)
    (β : g₁ ≫ pullbackSnd w f ⟶ g₂ ≫ pullbackSnd w f)
    (hγβ : γ.app ≫ w.map = β.app ≫ f.map) :
    pullbackLiftNatTrans w f γ β hγβ ▷ pullbackFst w f = γ :=
  InternalNatTrans.ext (Limits.pullback.lift_fst γ.app β.app hγβ)

@[simp]
lemma pullbackLiftNatTrans_whiskerRight_snd {A : InternalCategory S} {g₁ g₂ : A ⟶ pullback w f}
    (γ : g₁ ≫ pullbackFst w f ⟶ g₂ ≫ pullbackFst w f)
    (β : g₁ ≫ pullbackSnd w f ⟶ g₂ ≫ pullbackSnd w f)
    (hγβ : γ.app ≫ w.map = β.app ≫ f.map) :
    pullbackLiftNatTrans w f γ β hγβ ▷ pullbackSnd w f = β :=
  InternalNatTrans.ext (Limits.pullback.lift_snd γ.app β.app hγβ)

/-- Pointwise pullback stability of full faithfulness of `Bicategory.postcomp A`: if postcomposition
with `w` is full and faithful on hom-categories from `A`, then so is postcomposition with
`pullbackSnd w f`. -/
lemma pullbackSnd_postcomp_fullyFaithful_at (A : InternalCategory S)
    (hFull : (Bicategory.postcomp A w).Full)
    (hFaith : (Bicategory.postcomp A w).Faithful) :
    (Bicategory.postcomp A (pullbackSnd w f)).Full ∧
      (Bicategory.postcomp A (pullbackSnd w f)).Faithful := by
  constructor
  · refine ⟨fun {g₁ g₂} β ↦ ?_⟩
    have h₁ : (g₁ ≫ pullbackFst w f) ≫ w = (g₁ ≫ pullbackSnd w f) ≫ f := by
      rw [Category.assoc, pullback_condition, ← Category.assoc]
    have h₂ : (g₂ ≫ pullbackFst w f) ≫ w = (g₂ ≫ pullbackSnd w f) ≫ f := by
      rw [Category.assoc, pullback_condition, ← Category.assoc]
    let α : (g₁ ≫ pullbackFst w f) ≫ w ⟶ (g₂ ≫ pullbackFst w f) ≫ w :=
      eqToHom h₁ ≫ (β ▷ f) ≫ eqToHom h₂.symm
    obtain ⟨γ, hγ⟩ := hFull.map_surjective α
    have hγβ : γ.app ≫ w.map = β.app ≫ f.map :=
      (congrArg InternalNatTrans.app hγ).trans
        (InternalNatTrans.eqToHom_comp_comp_eqToHom_app h₁ h₂.symm (β ▷ f))
    exact ⟨pullbackLiftNatTrans w f γ β hγβ, pullbackLiftNatTrans_whiskerRight_snd w f γ β hγβ⟩
  · refine ⟨fun {g₁ g₂} δ₁ δ₂ hδ ↦ ?_⟩
    have h_snd : δ₁.app ≫ Limits.pullback.snd w.map f.map =
        δ₂.app ≫ Limits.pullback.snd w.map f.map :=
      congrArg InternalNatTrans.app hδ
    have h_w : (Bicategory.postcomp A w).map (δ₁ ▷ pullbackFst w f) =
        (Bicategory.postcomp A w).map (δ₂ ▷ pullbackFst w f) := by
      apply InternalNatTrans.ext
      simp only [Bicategory.postcomp_map, InternalCategory.whiskerRight_app, pullbackFst_map]
      rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc,
        ← Category.assoc, h_snd]
    exact InternalNatTrans.ext (Limits.pullback.hom_ext
      (congrArg InternalNatTrans.app (hFaith.map_injective h_w)) h_snd)

/-- Pullback stability of representable full faithfulness in `InternalCategory S`. -/
theorem pullbackSnd_postcomp_fullyFaithful
    (hw : ∀ A : InternalCategory S,
      (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) :
    ∀ A : InternalCategory S,
      (Bicategory.postcomp A (pullbackSnd w f)).Full ∧
        (Bicategory.postcomp A (pullbackSnd w f)).Faithful :=
  fun A ↦ pullbackSnd_postcomp_fullyFaithful_at w f A (hw A).1 (hw A).2

end Construction

end InternalCategory

namespace InternalGroupoid

section Construction

variable {U Y Z : InternalGroupoid S} (w : U ⟶ Z) (f : Y ⟶ Z)

/-- The strict pullback of two internal functors `w : U ⟶ Z` and `f : Y ⟶ Z` in
`InternalGroupoid S`. -/
@[simps!, implicit_reducible]
noncomputable def pullback : InternalGroupoid S where
  toInternalCategory :=
    InternalCategory.pullback (w : U.toInternalCategory ⟶ Z.toInternalCategory)
      (f : Y.toInternalCategory ⟶ Z.toInternalCategory)
  invMor :=
    Limits.pullback.lift
      (Limits.pullback.fst w.map f.map ≫ U.invMor)
      (Limits.pullback.snd w.map f.map ≫ Y.invMor)
      (by rw [Category.assoc, map_invMor w, ← Category.assoc, Limits.pullback.condition,
        Category.assoc, ← map_invMor f, Category.assoc])
  inv_src := Limits.pullback.hom_ext
    (by
      rw [Category.assoc, InternalCategory.pullback_src, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst_assoc, Category.assoc, U.inv_src,
        InternalCategory.pullback_tgt, Limits.pullback.lift_fst])
    (by
      rw [Category.assoc, InternalCategory.pullback_src, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd_assoc, Category.assoc, Y.inv_src,
        InternalCategory.pullback_tgt, Limits.pullback.lift_snd])
  inv_tgt := Limits.pullback.hom_ext
    (by
      rw [Category.assoc, InternalCategory.pullback_tgt, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst_assoc, Category.assoc, U.inv_tgt,
        InternalCategory.pullback_src, Limits.pullback.lift_fst])
    (by
      rw [Category.assoc, InternalCategory.pullback_tgt, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd_assoc, Category.assoc, Y.inv_tgt,
        InternalCategory.pullback_src, Limits.pullback.lift_snd])
  inv_comp_mor := by
    let w' : U.toInternalCategory ⟶ Z.toInternalCategory := w
    let f' : Y.toInternalCategory ⟶ Z.toInternalCategory := f
    refine Limits.pullback.hom_ext ?_ ?_
    · change (InternalCategory.pullback w' f').compGeneralized _ _ _ ≫
          (InternalCategory.pullbackFst w' f').map =
        ((InternalCategory.pullback w' f').tgt ≫ (InternalCategory.pullback w' f').idMor) ≫
          Limits.pullback.fst w'.map f'.map
      rw [(InternalCategory.pullbackFst w' f').compGeneralized_map]
      exact (U.compGeneralized_congr
          (Limits.pullback.lift_fst _ _ _) (Category.id_comp _) _ _).trans
        ((U.inv_compGeneralized _).trans (by simp [w', f']))
    · change (InternalCategory.pullback w' f').compGeneralized _ _ _ ≫
          (InternalCategory.pullbackSnd w' f').map =
        ((InternalCategory.pullback w' f').tgt ≫ (InternalCategory.pullback w' f').idMor) ≫
          Limits.pullback.snd w'.map f'.map
      rw [(InternalCategory.pullbackSnd w' f').compGeneralized_map]
      exact (Y.compGeneralized_congr
          (Limits.pullback.lift_snd _ _ _) (Category.id_comp _) _ _).trans
        ((Y.inv_compGeneralized _).trans (by simp [w', f']))
  comp_inv_mor := by
    let w' : U.toInternalCategory ⟶ Z.toInternalCategory := w
    let f' : Y.toInternalCategory ⟶ Z.toInternalCategory := f
    refine Limits.pullback.hom_ext ?_ ?_
    · change (InternalCategory.pullback w' f').compGeneralized _ _ _ ≫
          (InternalCategory.pullbackFst w' f').map =
        ((InternalCategory.pullback w' f').src ≫ (InternalCategory.pullback w' f').idMor) ≫
          Limits.pullback.fst w'.map f'.map
      rw [(InternalCategory.pullbackFst w' f').compGeneralized_map]
      exact (U.compGeneralized_congr
          (Category.id_comp _) (Limits.pullback.lift_fst _ _ _) _ _).trans
        ((U.compGeneralized_inv _).trans (by simp [w', f']))
    · change (InternalCategory.pullback w' f').compGeneralized _ _ _ ≫
          (InternalCategory.pullbackSnd w' f').map =
        ((InternalCategory.pullback w' f').src ≫ (InternalCategory.pullback w' f').idMor) ≫
          Limits.pullback.snd w'.map f'.map
      rw [(InternalCategory.pullbackSnd w' f').compGeneralized_map]
      exact (Y.compGeneralized_congr
          (Category.id_comp _) (Limits.pullback.lift_snd _ _ _) _ _).trans
        ((Y.compGeneralized_inv _).trans (by simp [w', f']))

/-- First projection out of the strict pullback `InternalGroupoid.pullback w f`. -/
noncomputable def pullbackFst : InternalGroupoid.pullback w f ⟶ U :=
  InternalCategory.pullbackFst w f

/-- Explicit unfolding of `InternalGroupoid.pullbackFst`. -/
lemma pullbackFst_def :
    pullbackFst w f = InternalCategory.pullbackFst w f := rfl

/-- Second projection out of the strict pullback `InternalGroupoid.pullback w f`. -/
noncomputable def pullbackSnd : InternalGroupoid.pullback w f ⟶ Y :=
  InternalCategory.pullbackSnd w f

/-- Explicit unfolding of `InternalGroupoid.pullbackSnd`. -/
lemma pullbackSnd_def :
    pullbackSnd w f = InternalCategory.pullbackSnd w f := rfl

/-- Strict commutativity of the pullback square in `InternalGroupoid S`. -/
lemma pullback_condition : pullbackFst w f ≫ w = pullbackSnd w f ≫ f :=
  InternalCategory.pullback_condition w f

/-- Pullback stability of representable full faithfulness in `InternalGroupoid S`. -/
theorem pullbackSnd_postcomp_fullyFaithful
    (hw : ∀ A : InternalGroupoid S,
      (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) :
    ∀ A : InternalGroupoid S,
      (Bicategory.postcomp A (pullbackSnd w f)).Full ∧
        (Bicategory.postcomp A (pullbackSnd w f)).Faithful :=
  fun A ↦
    InternalCategory.pullbackSnd_postcomp_fullyFaithful_at w f A.toInternalCategory
      (hw A).1 (hw A).2

end Construction

end InternalGroupoid

end InternalPullbacks

section SingletonPretopologySection

universe v u

variable {S : Type u} [Category.{v} S]

/-- A *singleton pretopology* on a 1-category `S` is a class of morphisms `T` containing all
identities, closed under composition, admitting pullbacks along arbitrary morphisms, and stable
under pullback. -/
class IsSingletonPretopology (T : MorphismProperty S) : Prop where
  /-- Every identity morphism belongs to `T`. -/
  id_mem : ∀ x : S, T (𝟙 x)
  /-- `T` is closed under composition. -/
  comp_mem : ∀ ⦃x y z : S⦄ {f : x ⟶ y} {g : y ⟶ z}, T f → T g → T (f ≫ g)
  /-- Pullbacks of morphisms in `T` along arbitrary morphisms exist in `S`. -/
  hasPullback : ∀ ⦃u x y : S⦄ (t : u ⟶ x) (f : y ⟶ x), T t → HasPullback t f
  /-- `T` is stable under arbitrary pullback squares. -/
  pullback_mem : ∀ ⦃p u y x : S⦄ {fst : p ⟶ u} {snd : p ⟶ y} {t : u ⟶ x} {f : y ⟶ x},
    IsPullback fst snd t f → T t → T snd

/-- The class of internal covers in `InternalCategory S` induced by a morphism property `T` on `S`:
1-morphisms `w : U ⟶ Z` that are representably fully faithful (`postcomp A w` is full and faithful
for every internal category `A`) and whose object component `w.obj` lies in `T`. -/
def internalCover (T : MorphismProperty S) : MorphismProperty (InternalCategory S) :=
  fun _ _ w ↦
    (∀ A : InternalCategory S,
      (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) ∧
      T w.obj

/-- Explicit characterization of `internalCover`. -/
@[grind =]
lemma internalCover_iff (T : MorphismProperty S) {U Z : InternalCategory S} (w : U ⟶ Z) :
    internalCover T w ↔
      (∀ A : InternalCategory S,
        (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) ∧
        T w.obj :=
  Iff.rfl

/-- The class of internal groupoid covers in `InternalGroupoid S` induced by a morphism property `T`
on `S`: 1-morphisms `w : U ⟶ Z` that are representably fully faithful (`postcomp A w` is full and
faithful for every internal groupoid `A`) and whose object component `w.obj` lies in `T`. -/
def internalGroupoidCover (T : MorphismProperty S) : MorphismProperty (InternalGroupoid S) :=
  fun _ _ w ↦
    (∀ A : InternalGroupoid S,
      (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) ∧
      T w.obj

/-- Explicit characterization of `internalGroupoidCover`. -/
@[grind =]
lemma internalGroupoidCover_iff (T : MorphismProperty S) {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    internalGroupoidCover T w ↔
      (∀ A : InternalGroupoid S,
        (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful) ∧
        T w.obj :=
  Iff.rfl

private lemma postcomp_id_full_faithful {B : Type*} [Bicategory B] (A X : B) :
    (Bicategory.postcomp A (𝟙 X)).Full ∧ (Bicategory.postcomp A (𝟙 X)).Faithful := by
  constructor
  · refine ⟨fun {F G} (α : F ≫ 𝟙 X ⟶ G ≫ 𝟙 X) ↦ ⟨(ρ_ F).inv ≫ α ≫ (ρ_ G).hom, ?_⟩⟩
    change ((ρ_ F).inv ≫ α ≫ (ρ_ G).hom) ▷ 𝟙 X = α
    rw [Bicategory.whiskerRight_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  · refine ⟨fun {F G} η θ h ↦ ?_⟩
    change η ▷ 𝟙 X = θ ▷ 𝟙 X at h
    rw [Bicategory.whiskerRight_id, Bicategory.whiskerRight_id] at h
    have h₁ := congrArg (fun k ↦ (ρ_ F).inv ≫ k ≫ (ρ_ G).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h₁

private lemma postcomp_comp_full_faithful {B : Type*} [Bicategory B]
    {U V Z : B} (A : B) (w₁ : U ⟶ V) (w₂ : V ⟶ Z)
    (hw₁ : (Bicategory.postcomp A w₁).Full ∧ (Bicategory.postcomp A w₁).Faithful)
    (hw₂ : (Bicategory.postcomp A w₂).Full ∧ (Bicategory.postcomp A w₂).Faithful) :
    (Bicategory.postcomp A (w₁ ≫ w₂)).Full ∧ (Bicategory.postcomp A (w₁ ≫ w₂)).Faithful := by
  constructor
  · refine ⟨fun {F G} (γ : F ≫ (w₁ ≫ w₂) ⟶ G ≫ (w₁ ≫ w₂)) ↦ ?_⟩
    let γ' : (F ≫ w₁) ≫ w₂ ⟶ (G ≫ w₁) ≫ w₂ := (α_ F w₁ w₂).hom ≫ γ ≫ (α_ G w₁ w₂).inv
    obtain ⟨β, hβ⟩ := hw₂.1.map_surjective γ'
    obtain ⟨η, hη⟩ := hw₁.1.map_surjective β
    refine ⟨η, ?_⟩
    change η ▷ (w₁ ≫ w₂) = γ
    have hη' : η ▷ w₁ = β := hη
    have hβ' : β ▷ w₂ = γ' := hβ
    rw [Bicategory.whiskerRight_comp, hη', hβ']
    dsimp only [γ']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · refine ⟨fun {F G} η θ h ↦ ?_⟩
    change η ▷ (w₁ ≫ w₂) = θ ▷ (w₁ ≫ w₂) at h
    rw [Bicategory.whiskerRight_comp, Bicategory.whiskerRight_comp] at h
    have h' := congrArg (fun k ↦ (α_ F w₁ w₂).hom ≫ k ≫ (α_ G w₁ w₂).inv) h
    have h₁ : (η ▷ w₁) ▷ w₂ = (θ ▷ w₁) ▷ w₂ := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'
    exact hw₁.2.map_injective (hw₂.2.map_injective h₁)

/-- Every identity 1-morphism belongs to `internalCover T` when `T` is a singleton pretopology. -/
theorem internalCover_id (T : MorphismProperty S) [IsSingletonPretopology T]
    (E : InternalCategory S) : internalCover T (𝟙 E) :=
  ⟨fun A ↦ postcomp_id_full_faithful A E, IsSingletonPretopology.id_mem E.obj⟩

/-- `internalCover T` is closed under composition when `T` is a singleton pretopology. -/
theorem internalCover_comp (T : MorphismProperty S) [IsSingletonPretopology T]
    {U V Z : InternalCategory S} {w₁ : U ⟶ V} {w₂ : V ⟶ Z}
    (hw₁ : internalCover T w₁) (hw₂ : internalCover T w₂) :
    internalCover T (w₁ ≫ w₂) :=
  ⟨fun A ↦ postcomp_comp_full_faithful A w₁ w₂ (hw₁.1 A) (hw₂.1 A),
    IsSingletonPretopology.comp_mem hw₁.2 hw₂.2⟩

/-- `internalCover T` is stable under strict pullbacks in `InternalCategory S`. -/
theorem internalCover_pullbackSnd (T : MorphismProperty S) [IsSingletonPretopology T]
    [HasPullbacks S] {U Y Z : InternalCategory S} {w : U ⟶ Z} (f : Y ⟶ Z)
    (hw : internalCover T w) :
    internalCover T (InternalCategory.pullbackSnd w f) :=
  ⟨InternalCategory.pullbackSnd_postcomp_fullyFaithful w f hw.1,
    IsSingletonPretopology.pullback_mem (IsPullback.of_hasPullback w.obj f.obj) hw.2⟩

/-- Every identity 1-morphism belongs to `internalGroupoidCover T` when `T` is a singleton
pretopology. -/
theorem internalGroupoidCover_id (T : MorphismProperty S) [IsSingletonPretopology T]
    (E : InternalGroupoid S) : internalGroupoidCover T (𝟙 E) :=
  ⟨fun A ↦ postcomp_id_full_faithful A E, IsSingletonPretopology.id_mem E.obj⟩

/-- `internalGroupoidCover T` is closed under composition when `T` is a singleton pretopology. -/
theorem internalGroupoidCover_comp (T : MorphismProperty S) [IsSingletonPretopology T]
    {U V Z : InternalGroupoid S} {w₁ : U ⟶ V} {w₂ : V ⟶ Z}
    (hw₁ : internalGroupoidCover T w₁) (hw₂ : internalGroupoidCover T w₂) :
    internalGroupoidCover T (w₁ ≫ w₂) :=
  ⟨fun A ↦ postcomp_comp_full_faithful A w₁ w₂ (hw₁.1 A) (hw₂.1 A),
    IsSingletonPretopology.comp_mem hw₁.2 hw₂.2⟩

/-- `internalGroupoidCover T` is stable under strict pullbacks in `InternalGroupoid S`. -/
theorem internalGroupoidCover_pullbackSnd (T : MorphismProperty S) [IsSingletonPretopology T]
    [HasPullbacks S] {U Y Z : InternalGroupoid S} {w : U ⟶ Z} (f : Y ⟶ Z)
    (hw : internalGroupoidCover T w) :
    internalGroupoidCover T (InternalGroupoid.pullbackSnd w f) :=
  ⟨InternalGroupoid.pullbackSnd_postcomp_fullyFaithful w f hw.1,
    IsSingletonPretopology.pullback_mem (IsPullback.of_hasPullback w.obj f.obj) hw.2⟩

end SingletonPretopologySection

section ConcreteWitnesses

private lemma pairBoolPullbackIsPullback :
    IsPullback
      (↾fun q : Types.PullbackObj (↾_root_.Prod.snd : Bool × Bool ⟶ Bool)
          (↾_root_.Prod.fst : Bool × Bool ⟶ Bool) ↦ q.val.1)
      (↾fun q ↦ q.val.2)
      (↾_root_.Prod.snd : Bool × Bool ⟶ Bool) (↾_root_.Prod.fst : Bool × Bool ⟶ Bool) where
  w := (Types.pullbackCone _ _).condition
  isLimit' := ⟨(Types.pullbackLimitCone _ _).isLimit⟩

private lemma pairBool_lift_fst {W : Type} (a b : W ⟶ Bool × Bool)
    (hab : a ≫ (↾_root_.Prod.snd : Bool × Bool ⟶ Bool) =
      b ≫ (↾_root_.Prod.fst : Bool × Bool ⟶ Bool)) (w : W) :
    (pairBoolPullbackIsPullback.lift a b hab w).val.1 = a w := by
  have h := congr_hom (pairBoolPullbackIsPullback.lift_fst a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma pairBool_lift_snd {W : Type} (a b : W ⟶ Bool × Bool)
    (hab : a ≫ (↾_root_.Prod.snd : Bool × Bool ⟶ Bool) =
      b ≫ (↾_root_.Prod.fst : Bool × Bool ⟶ Bool)) (w : W) :
    (pairBoolPullbackIsPullback.lift a b hab w).val.2 = b w := by
  have h := congr_hom (pairBoolPullbackIsPullback.lift_snd a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

/-- Surjective maps form a nontrivial singleton pretopology on `Type`. -/
lemma isSingletonPretopology_surjective_type :
    IsSingletonPretopology (fun _ _ f ↦ Function.Surjective f : MorphismProperty Type) where
  id_mem _ := Function.surjective_id
  comp_mem {_ _ _ _ _} hf hg y := by
    obtain ⟨z, rfl⟩ := hg y
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨x, rfl⟩
  hasPullback _ _ _ := inferInstance
  pullback_mem {p u y x fst snd t f} hpb ht y₀ := by
    obtain ⟨u₀, hu₀⟩ := ht (f y₀)
    let c : PullbackCone t f := PullbackCone.mk fst snd hpb.w
    have hbij : Function.Bijective c.toPullbackObj :=
      PullbackCone.isLimitEquivBijective c hpb.isLimit
    obtain ⟨p₀, hp₀⟩ := hbij.surjective ⟨(u₀, y₀), hu₀⟩
    exact ⟨p₀, congrArg (fun z ↦ z.val.2) hp₀⟩

/-- Concrete nontrivial witness jointly inhabiting `InternalGroupoid Type`, its strict
(2,1)-category structure, `isIso_internalNatTrans_groupoid`, `IsSingletonPretopology`, and
`internalGroupoidCover`: on the pair groupoid on `Bool`, the swap automorphism differs from the
identity, admits an invertible internal natural transformation from the identity, and lies in the
surjective-map internal groupoid cover class. -/
lemma exists_nontrivial_internalGroupoid_witness :
    ∃ (G : InternalGroupoid Type) (_ : Nontrivial G.obj) (_ : Nontrivial G.mor)
      (F : G ⟶ G) (α : (𝟙 G : G ⟶ G) ⟶ F),
      F ≠ 𝟙 G ∧ IsIso α ∧
        internalGroupoidCover (fun _ _ f ↦ Function.Surjective f : MorphismProperty Type) F := by
  let G : InternalGroupoid Type :=
    { obj := Bool
      mor := Bool × Bool
      compDom := Types.PullbackObj
        (↾_root_.Prod.snd : Bool × Bool ⟶ Bool) (↾_root_.Prod.fst : Bool × Bool ⟶ Bool)
      src := ↾_root_.Prod.fst
      tgt := ↾_root_.Prod.snd
      idMor := ↾fun b : Bool ↦ (b, b)
      fst := ↾fun q ↦ q.val.1
      snd := ↾fun q ↦ q.val.2
      isPullback := pairBoolPullbackIsPullback
      compMor := ↾fun q ↦ (q.val.1.1, q.val.2.2)
      id_src := rfl
      id_tgt := rfl
      comp_src := rfl
      comp_tgt := rfl
      id_comp_mor := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply,
          pairBool_lift_fst, pairBool_lift_snd]
      comp_id_mor := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply,
          pairBool_lift_fst, pairBool_lift_snd]
      assoc_mor := fun {W} a b c hab hbc ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        simp only [types_comp_apply, TypeCat.ofHom_apply, pairBool_lift_fst, pairBool_lift_snd]
      invMor := ↾fun p : Bool × Bool ↦ (p.2, p.1)
      inv_src := rfl
      inv_tgt := rfl
      inv_comp_mor := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        simp only [InternalCategory.compGeneralized_def, types_comp_apply, types_id_apply,
          TypeCat.ofHom_apply, pairBool_lift_fst, pairBool_lift_snd]
      comp_inv_mor := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        simp only [InternalCategory.compGeneralized_def, types_comp_apply, types_id_apply,
          TypeCat.ofHom_apply, pairBool_lift_fst, pairBool_lift_snd] }
  let F : G ⟶ G :=
    { obj := ↾Bool.not
      map := ↾fun p : Bool × Bool ↦ (!p.1, !p.2)
      map_src := rfl
      map_tgt := rfl
      idMor_map := rfl
      compMor_map := ConcreteCategory.hom_ext _ _ fun q ↦ by
        change (!q.val.1.1, !q.val.2.2) =
          ((pairBoolPullbackIsPullback.lift _ _ _ q).val.1.1,
            (pairBoolPullbackIsPullback.lift _ _ _ q).val.2.2)
        rw [pairBool_lift_fst, pairBool_lift_snd]
        rfl }
  have hFF : F ≫ F = 𝟙 G := InternalFunctor.ext
    (ConcreteCategory.hom_ext _ _ fun x ↦ by cases x <;> rfl)
    (ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl)
  let α : (𝟙 G : G ⟶ G) ⟶ F :=
    { app := ↾fun b : Bool ↦ (b, !b)
      app_src := rfl
      app_tgt := rfl
      naturality := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        change ((pairBoolPullbackIsPullback.lift _ _ _ (a, b)).val.1.1,
          (pairBoolPullbackIsPullback.lift _ _ _ (a, b)).val.2.2) =
          ((pairBoolPullbackIsPullback.lift _ _ _ (a, b)).val.1.1,
          (pairBoolPullbackIsPullback.lift _ _ _ (a, b)).val.2.2)
        rw [pairBool_lift_fst, pairBool_lift_snd, pairBool_lift_fst, pairBool_lift_snd]
        rfl }
  refine ⟨G, ⟨false, true, Bool.false_ne_true⟩,
    ⟨(false, false), (false, true), fun h ↦ Bool.false_ne_true (congrArg _root_.Prod.snd h)⟩,
    F, α, ?_, inferInstance, ?_, ?_⟩
  · intro h
    have hfalse := congr_hom (congrArg InternalFunctor.obj h) false
    cases hfalse
  · intro A
    have h_iso : ∀ {g₁ g₂ : A ⟶ G} (η : g₁ ⟶ g₂),
        ((η ▷ F) ▷ F) =
          eqToHom (by rw [Category.assoc, hFF, Category.comp_id]) ≫ η ≫
          eqToHom (by rw [Category.assoc, hFF, Category.comp_id]) := by
      intro g₁ g₂ η
      apply InternalNatTrans.ext
      rw [InternalNatTrans.eqToHom_comp_comp_eqToHom_app
        (E := A.toInternalCategory) (B := G.toInternalCategory)]
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      change (!(!(η.app x).1), !(!(η.app x).2)) = η.app x
      rcases η.app x with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    constructor
    · refine ⟨fun {g₁ g₂} (β : g₁ ≫ F ⟶ g₂ ≫ F) ↦ ?_⟩
      have hg₁ : (g₁ ≫ F) ≫ F = g₁ := by rw [Category.assoc, hFF, Category.comp_id]
      have hg₂ : (g₂ ≫ F) ≫ F = g₂ := by rw [Category.assoc, hFF, Category.comp_id]
      let η : g₁ ⟶ g₂ := eqToHom hg₁.symm ≫ (β ▷ F) ≫ eqToHom hg₂
      refine ⟨η, InternalNatTrans.ext ?_⟩
      change (eqToHom hg₁.symm ≫ (β ▷ F) ≫ eqToHom hg₂).app ≫ F.map = β.app
      rw [InternalNatTrans.eqToHom_comp_comp_eqToHom_app
        (E := A.toInternalCategory) (B := G.toInternalCategory)]
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      change (!(!(β.app x).1), !(!(β.app x).2)) = β.app x
      rcases β.app x with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    · refine ⟨fun {g₁ g₂} η₁ η₂ h ↦ ?_⟩
      have h'' : η₁ ▷ F = η₂ ▷ F := h
      have h' : (η₁ ▷ F) ▷ F = (η₂ ▷ F) ▷ F := congrArg (· ▷ F) h''
      rw [h_iso η₁, h_iso η₂] at h'
      apply InternalNatTrans.ext
      simpa only [InternalNatTrans.eqToHom_comp_comp_eqToHom_app (E := A.toInternalCategory)
        (B := G.toInternalCategory)] using congrArg InternalNatTrans.app h'
  · intro b
    exact ⟨!b, Bool.not_not b⟩

end ConcreteWitnesses

end CategoryTheory
