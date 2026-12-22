module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict 2-Monads and Strict 2-Natural Transformations

This module develops strict composition laws for `StrictPseudofunctor`s across arbitrary universes,
strict $2$-natural transformations (`CategoryTheory.StrictTwoNatTrans`) with their vertical
composition, functorial whiskerings, horizontal composition, and middle-four interchange, and
strict $2$-monads (`CategoryTheory.TwoMonad`) on strict bicategories (`Bicategory.Strict`) together
with the identity strict $2$-monad (`CategoryTheory.TwoMonad.id`), proved under standard Lean
axioms.

## Main declarations

* `CategoryTheory.strictPseudofunctor_id_comp`, `CategoryTheory.strictPseudofunctor_comp_id`,
  `CategoryTheory.strictPseudofunctor_comp_assoc`: strict unitality and associativity for
  composition of `StrictPseudofunctor`s across arbitrary universes.
* `CategoryTheory.StrictTwoNatTrans`, `CategoryTheory.StrictTwoNatTrans.ext`,
  `CategoryTheory.StrictTwoNatTrans.id`, `CategoryTheory.StrictTwoNatTrans.vcomp`,
  `CategoryTheory.StrictTwoNatTrans.whiskerLeft`,
  `CategoryTheory.StrictTwoNatTrans.whiskerRight`, `CategoryTheory.StrictTwoNatTrans.hcomp`,
  `CategoryTheory.StrictTwoNatTrans.hcomp_eq`, `CategoryTheory.StrictTwoNatTrans.hcomp_vcomp`:
  strict $2$-natural transformations between `StrictPseudofunctor`s, vertical composition,
  whiskerings, and horizontal composition with Godement interchange.
* `CategoryTheory.TwoMonad`, `CategoryTheory.TwoMonad.obj`, `CategoryTheory.TwoMonad.map`,
  `CategoryTheory.TwoMonad.map₂`, `CategoryTheory.TwoMonad.id`: strict $2$-monads on a strict
  bicategory, functorial API lemmas, and the identity $2$-monad.

## References

* Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories*,
  arXiv:2511.17544 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### Private Strict Bicategory Helpers -/

section StrictHelpers

private theorem heq_eqToHom_left {C : Type u₁} [Category.{v₁} C]
    {a b c d e : C} {f : b ⟶ c} {g : d ⟶ e} (p : a = b) (h : HEq f g) :
    HEq (eqToHom p ≫ f) g :=
  (eqToHom_comp_heq f p).trans h

private theorem heq_eqToHom_right {C : Type u₁} [Category.{v₁} C]
    {a b c d e : C} {f : a ⟶ b} {g : d ⟶ e} (p : b = c) (h : HEq f g) :
    HEq (f ≫ eqToHom p) g :=
  (comp_eqToHom_heq f p).trans h

private theorem heq_eqToHom_left_target {C : Type u₁} [Category.{v₁} C]
    {a b c d e : C} {f : a ⟶ b} {g : d ⟶ e} (p : c = d) (h : HEq f g) :
    HEq f (eqToHom p ≫ g) :=
  h.trans (eqToHom_comp_heq g p).symm

private theorem heq_eqToHom_right_target {C : Type u₁} [Category.{v₁} C]
    {a b c d e : C} {f : a ⟶ b} {g : c ⟶ d} (p : d = e) (h : HEq f g) :
    HEq f (g ≫ eqToHom p) :=
  h.trans (comp_eqToHom_heq g p).symm

private theorem heq_eqToHom_id {C : Type u₁} [Category.{v₁} C]
    {a b c : C} (p : a = b) (hc : a = c) :
    HEq (eqToHom p) (𝟙 c) := by
  subst p hc
  rfl

private theorem heq_comp_eqToHom_comp {C : Type u₁} [Category.{v₁} C]
    {a b c d : C} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    {a' b' c' : C} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hd : d = c')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) (f' ≫ g') := by
  subst p ha hb hd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg]

private theorem heq_comp_eqToHom_target {C : Type u₁} [Category.{v₁} C]
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    {a' b' c' d' : C} {f' : a' ⟶ b'} (p : b' = c') {g' : c' ⟶ d'}
    (ha : a = a') (hb : b = b') (hc : c = d')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ eqToHom p ≫ g') :=
  (heq_comp_eqToHom_comp p ha.symm hb.symm hc.symm hf.symm hg.symm).symm

private theorem heq_comp_eqToHom_both {C : Type u₁} [Category.{v₁} C]
    {a b c d : C} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    {a' b' c' d' : C} {f' : a' ⟶ b'} (q : b' = c') {g' : c' ⟶ d'}
    (ha : a = a') (hb : b = b') (hd : d = d')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) (f' ≫ eqToHom q ≫ g') := by
  subst p q ha hb hd
  rw [eqToHom_refl, Category.id_comp, Category.id_comp, eq_of_heq hf, eq_of_heq hg]

private theorem heq_comp_eqToHom_id_left {C : Type u₁} [Category.{v₁} C]
    {a b c d : C} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    {x y : C} {g' : x ⟶ y}
    (hab : a = b) (hx : a = x) (hd : d = y)
    (hf : HEq f (𝟙 a)) (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) g' := by
  subst p hab hx hd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, Category.id_comp, eq_of_heq hg]

private theorem heq_comp_eqToHom_id_right {C : Type u₁} [Category.{v₁} C]
    {a b c d : C} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    {x y : C} {f' : x ⟶ y}
    (ha : a = x) (hb : b = y) (hcd : c = d)
    (hf : HEq f f') (hg : HEq g (𝟙 c)) :
    HEq (f ≫ eqToHom p ≫ g) f' := by
  subst p ha hb hcd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hg, Category.comp_id, eq_of_heq hf]

private theorem heq_comp_eqToHom_ids {C : Type u₁} [Category.{v₁} C]
    {a b c d x : C} {f : a ⟶ b} (p : b = c) {g : c ⟶ d}
    (hx : a = x) (hab : a = b) (hcd : c = d)
    (hf : HEq f (𝟙 a)) (hg : HEq g (𝟙 c)) :
    HEq (f ≫ eqToHom p ≫ g) (𝟙 x) := by
  subst hx hab p hcd
  rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg, Category.id_comp]

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

private theorem heq_whiskerLeft {a b c : B} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂)
    {g₁ g₂ g₁' g₂' : b ⟶ c} {η : g₁ ⟶ g₂} {θ : g₁' ⟶ g₂'}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (h : HEq η θ) :
    HEq (f₁ ◁ η) (f₂ ◁ θ) := by
  subst hf hg₁ hg₂
  cases h
  rfl

private theorem heq_whiskerRight {a b c : B} {f₁ f₂ f₁' f₂' : a ⟶ b}
    {η : f₁ ⟶ f₂} {θ : f₁' ⟶ f₂'} (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (h : HEq η θ)
    {g₁ g₂ : b ⟶ c} (hg : g₁ = g₂) :
    HEq (η ▷ g₁) (θ ▷ g₂) := by
  subst hf₁ hf₂ hg
  cases h
  rfl

private theorem heq_whiskerLeft_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (p : g = h) : HEq (f ◁ eqToHom p) (𝟙 (f ≫ g)) := by
  subst p
  rw [eqToHom_refl, Bicategory.whiskerLeft_id]

private theorem heq_whiskerLeft_eqToIso {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (p : g = h) : HEq (f ◁ (eqToIso p).hom) (𝟙 (f ≫ g)) :=
  heq_whiskerLeft_eqToHom f p

variable [Bicategory.Strict B]

private theorem strict_id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    𝟙 a ◁ η = eqToHom (Bicategory.Strict.id_comp f) ≫ η ≫
      eqToHom (Bicategory.Strict.id_comp g).symm := by
  simp [Bicategory.Strict.leftUnitor_eqToIso]

private theorem strict_whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ 𝟙 b = eqToHom (Bicategory.Strict.comp_id f) ≫ η ≫
      eqToHom (Bicategory.Strict.comp_id g).symm := by
  simp [Bicategory.Strict.rightUnitor_eqToIso]

private theorem strict_comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (f ≫ g) ◁ η = eqToHom (Bicategory.Strict.assoc f g h) ≫ f ◁ (g ◁ η) ≫
      eqToHom (Bicategory.Strict.assoc f g h').symm := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem strict_whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) = eqToHom (Bicategory.Strict.assoc f g h).symm ≫ (η ▷ g) ▷ h ≫
      eqToHom (Bicategory.Strict.assoc f' g h) := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem strict_whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g')
    (h : c ⟶ d) :
    (f ◁ η) ▷ h = eqToHom (Bicategory.Strict.assoc f g h) ≫ f ◁ (η ▷ h) ≫
      eqToHom (Bicategory.Strict.assoc f g' h).symm := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem heq_id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (𝟙 a ◁ η) η := by
  rw [strict_id_whiskerLeft]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (η ▷ 𝟙 b) η := by
  rw [strict_whiskerRight_id]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    HEq ((f ≫ g) ◁ η) (f ◁ (g ◁ η)) := by
  rw [strict_comp_whiskerLeft]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ d) :
    HEq (η ▷ (g ≫ h)) ((η ▷ g) ▷ h) := by
  rw [strict_whiskerRight_comp]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g')
    (h : c ⟶ d) :
    HEq ((f ◁ η) ▷ h) (f ◁ (η ▷ h)) := by
  rw [strict_whisker_assoc]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

end StrictHelpers

/-! ### Strict Pseudofunctor Composition Laws -/

section StrictPseudofunctorLaws

private theorem strictPseudofunctor_ext {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {F G : StrictPseudofunctor B C}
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

/-- Left unitality for composition of `StrictPseudofunctor`s across arbitrary universes. -/
theorem strictPseudofunctor_id_comp {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : StrictPseudofunctor B C) :
    (StrictPseudofunctor.id B).comp F = F :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Right unitality for composition of `StrictPseudofunctor`s across arbitrary universes. -/
theorem strictPseudofunctor_comp_id {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : StrictPseudofunctor B C) :
    F.comp (StrictPseudofunctor.id C) = F :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Associativity for composition of `StrictPseudofunctor`s across arbitrary universes. -/
theorem strictPseudofunctor_comp_assoc {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {E : Type u₄} [Bicategory.{w₄, v₄} E]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D)
    (H : StrictPseudofunctor D E) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end StrictPseudofunctorLaws

/-! ### Strict 2-Natural Transformations -/

/-- A strict $2$-natural transformation between strict pseudofunctors `F` and `G` consists of
component $1$-morphisms `app a : F.obj a ⟶ G.obj a` strictly commuting with $1$-morphisms and
$2$-morphisms. -/
structure StrictTwoNatTrans {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] (F G : StrictPseudofunctor B C) where
  /-- Component $1$-morphism at each object of `B`. -/
  app (a : B) : F.obj a ⟶ G.obj a
  /-- Strict naturality on $1$-morphisms. -/
  naturality {a b : B} (f : a ⟶ b) : F.map f ≫ app b = app a ≫ G.map f
  /-- Strict naturality on $2$-morphisms. -/
  naturality₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ app b ≫ eqToHom (naturality g) = eqToHom (naturality f) ≫ app a ◁ G.map₂ η

namespace StrictTwoNatTrans

section Operations

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

private theorem naturality₂_heq {F G : StrictPseudofunctor B C} (α : StrictTwoNatTrans F G)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (F.map₂ η ▷ α.app b) (α.app a ◁ G.map₂ η) :=
  (comp_eqToHom_heq _ (α.naturality g)).symm.trans
    ((heq_of_eq (α.naturality₂ η)).trans (eqToHom_comp_heq _ (α.naturality f)))

/-- Extensionality for strict $2$-natural transformations: equality reduces to pointwise equality of
component $1$-morphisms. -/
@[ext]
theorem ext {F G : StrictPseudofunctor B C} {α β : StrictTwoNatTrans F G}
    (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α with | mk a₁ n₁ n₂₁ =>
  cases β with | mk a₂ n₂ n₂₂ =>
  have ha : a₁ = a₂ := funext h
  subst ha
  rfl

/-- The identity strict $2$-natural transformation on a strict pseudofunctor `F`. -/
@[expose]
def id (F : StrictPseudofunctor B C) [Bicategory.Strict C] : StrictTwoNatTrans F F where
  app a := 𝟙 (F.obj a)
  naturality f := by simp
  naturality₂ {a b f g} η := by
    apply eq_of_heq
    exact heq_eqToHom_right _ ((heq_whiskerRight_id (F.map₂ η)).trans
      (heq_eqToHom_left_target _ (heq_id_whiskerLeft (F.map₂ η)).symm))

/-- Evaluation of `StrictTwoNatTrans.id` at an object. -/
@[simp, grind =]
theorem id_app (F : StrictPseudofunctor B C) [Bicategory.Strict C] (a : B) :
    (id F).app a = 𝟙 (F.obj a) := rfl

/-- Unfolding equation for `StrictTwoNatTrans.id`. -/
theorem id_def (F : StrictPseudofunctor B C) [Bicategory.Strict C] :
    (id F).app = fun a ↦ 𝟙 (F.obj a) := rfl

/-- Vertical composition of strict $2$-natural transformations. -/
@[expose]
def vcomp [Bicategory.Strict C] {F G H : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans G H) : StrictTwoNatTrans F H where
  app a := α.app a ≫ β.app a
  naturality {a b} f := by
    rw [← Bicategory.Strict.assoc, α.naturality f, Bicategory.Strict.assoc, β.naturality f,
      ← Bicategory.Strict.assoc]
  naturality₂ {a b f g} η := by
    apply eq_of_heq
    refine heq_eqToHom_right _ (heq_eqToHom_left_target _ ?_)
    exact (heq_whiskerRight_comp (F.map₂ η) (α.app b) (β.app b)).trans <|
      (heq_whiskerRight (α.naturality f) (α.naturality g)
        (α.naturality₂_heq η) rfl).trans <|
      (heq_whisker_assoc (α.app a) (G.map₂ η) (β.app b)).trans <|
      (heq_whiskerLeft rfl (β.naturality f) (β.naturality g)
        (β.naturality₂_heq η)).trans <|
      (heq_comp_whiskerLeft (α.app a) (β.app a) (H.map₂ η)).symm

/-- Evaluation of `StrictTwoNatTrans.vcomp` at an object. -/
@[simp, grind =]
theorem vcomp_app [Bicategory.Strict C] {F G H : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans G H) (a : B) :
    (vcomp α β).app a = α.app a ≫ β.app a := rfl

/-- Left whiskering of a strict $2$-natural transformation by a strict pseudofunctor. -/
@[expose]
def whiskerLeft (H : StrictPseudofunctor B C) {L M : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans L M) : StrictTwoNatTrans (H.comp L) (H.comp M) where
  app a := α.app (H.obj a)
  naturality f := α.naturality (H.map f)
  naturality₂ η := α.naturality₂ (H.map₂ η)

/-- Evaluation of `StrictTwoNatTrans.whiskerLeft` at an object. -/
@[simp, grind =]
theorem whiskerLeft_app (H : StrictPseudofunctor B C) {L M : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans L M) (a : B) :
    (whiskerLeft H α).app a = α.app (H.obj a) := rfl

/-- Right whiskering of a strict $2$-natural transformation by a strict pseudofunctor. -/
@[expose]
def whiskerRight {F G : StrictPseudofunctor B C} (α : StrictTwoNatTrans F G)
    (H : StrictPseudofunctor C D) : StrictTwoNatTrans (F.comp H) (G.comp H) where
  app a := H.map (α.app a)
  naturality {a b} f := by
    change H.map (F.map f) ≫ H.map (α.app b) = H.map (α.app a) ≫ H.map (G.map f)
    rw [← H.map_comp, α.naturality f, H.map_comp]
  naturality₂ {a b f g} η := by
    apply eq_of_heq
    refine heq_eqToHom_right _ (heq_eqToHom_left_target _ ?_)
    have h₁ := H.map₂_whisker_right (F.map₂ η) (α.app b)
    have h₂ := H.map₂_whisker_left (α.app a) (G.map₂ η)
    simp only [H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h₁ h₂
    have hL :
        HEq (H.map₂ (F.map₂ η ▷ α.app b)) (H.map₂ (F.map₂ η) ▷ H.map (α.app b)) := by
      rw [h₁]
      exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)
    have hR :
        HEq (H.map₂ (α.app a ◁ G.map₂ η)) (H.map (α.app a) ◁ H.map₂ (G.map₂ η)) := by
      rw [h₂]
      exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)
    have hnat : HEq (H.map₂ (F.map₂ η ▷ α.app b)) (H.map₂ (α.app a ◁ G.map₂ η)) := by
      have hn := congrArg H.map₂ (α.naturality₂ η)
      simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom] at hn
      exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq hn).trans (eqToHom_comp_heq _ _))
    exact hL.symm.trans (hnat.trans hR)

/-- Evaluation of `StrictTwoNatTrans.whiskerRight` at an object. -/
@[simp, grind =]
theorem whiskerRight_app {F G : StrictPseudofunctor B C} (α : StrictTwoNatTrans F G)
    (H : StrictPseudofunctor C D) (a : B) :
    (whiskerRight α H).app a = H.map (α.app a) := rfl

/-- Horizontal composition of strict $2$-natural transformations. -/
@[expose]
def hcomp [Bicategory.Strict D] {F G : StrictPseudofunctor B C}
    {L M : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans L M) :
    StrictTwoNatTrans (F.comp L) (G.comp M) :=
  (whiskerRight α L).vcomp (whiskerLeft G β)

/-- Evaluation of `StrictTwoNatTrans.hcomp` at an object. -/
@[simp, grind =]
theorem hcomp_app [Bicategory.Strict D] {F G : StrictPseudofunctor B C}
    {L M : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans L M) (a : B) :
    (hcomp α β).app a = L.map (α.app a) ≫ β.app (G.obj a) := rfl

/-- Alternative factorization of horizontal composition via naturality of `β`. -/
theorem hcomp_eq [Bicategory.Strict D] {F G : StrictPseudofunctor B C}
    {L M : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans L M) :
    hcomp α β = (whiskerLeft F β).vcomp (whiskerRight α M) := by
  ext a
  exact β.naturality (α.app a)

/-- Left unitality of vertical composition for `StrictTwoNatTrans`. -/
@[simp]
theorem vcomp_id_left [Bicategory.Strict C] {F G : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) : vcomp (id F) α = α := by
  ext a; simp

/-- Right unitality of vertical composition for `StrictTwoNatTrans`. -/
@[simp]
theorem vcomp_id_right [Bicategory.Strict C] {F G : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) : vcomp α (id G) = α := by
  ext a; simp

/-- Associativity of vertical composition for `StrictTwoNatTrans`. -/
theorem vcomp_assoc [Bicategory.Strict C] {F G H K : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans G H)
    (γ : StrictTwoNatTrans H K) :
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ) := by
  ext a; simp

/-- Left whiskering preserves the identity strict $2$-natural transformation. -/
@[simp]
theorem whiskerLeft_id [Bicategory.Strict D] (H : StrictPseudofunctor B C)
    (L : StrictPseudofunctor C D) :
    whiskerLeft H (id L) = id (H.comp L) := by
  ext a; rfl

/-- Left whiskering preserves vertical composition of strict $2$-natural transformations. -/
@[simp]
theorem whiskerLeft_vcomp [Bicategory.Strict D] (H : StrictPseudofunctor B C)
    {L M N : StrictPseudofunctor C D}
    (α : StrictTwoNatTrans L M) (β : StrictTwoNatTrans M N) :
    whiskerLeft H (vcomp α β) = vcomp (whiskerLeft H α) (whiskerLeft H β) := by
  ext a; rfl

/-- Right whiskering preserves the identity strict $2$-natural transformation. -/
@[simp]
theorem whiskerRight_id [Bicategory.Strict C] [Bicategory.Strict D]
    (F : StrictPseudofunctor B C) (H : StrictPseudofunctor C D) :
    whiskerRight (id F) H = id (F.comp H) := by
  ext a
  change H.map (𝟙 (F.obj a)) = 𝟙 (H.obj (F.obj a))
  exact H.map_id (F.obj a)

/-- Right whiskering preserves vertical composition of strict $2$-natural transformations. -/
@[simp]
theorem whiskerRight_vcomp [Bicategory.Strict C] [Bicategory.Strict D]
    {F G H : StrictPseudofunctor B C}
    (α : StrictTwoNatTrans F G) (β : StrictTwoNatTrans G H)
    (K : StrictPseudofunctor C D) :
    whiskerRight (vcomp α β) K = vcomp (whiskerRight α K) (whiskerRight β K) := by
  ext a
  change K.map (α.app a ≫ β.app a) = K.map (α.app a) ≫ K.map (β.app a)
  exact K.map_comp (α.app a) (β.app a)

/-- Horizontal composition of identity transformations is the identity transformation. -/
@[simp]
theorem hcomp_id_id [Bicategory.Strict C] [Bicategory.Strict D]
    (F : StrictPseudofunctor B C) (L : StrictPseudofunctor C D) :
    hcomp (id F) (id L) = id (F.comp L) := by
  ext a
  change L.map (𝟙 (F.obj a)) ≫ 𝟙 (L.obj (F.obj a)) = 𝟙 (L.obj (F.obj a))
  rw [L.map_id, Category.id_comp]

/-- Middle-four interchange law for horizontal and vertical composition of strict $2$-natural
transformations. -/
theorem hcomp_vcomp [Bicategory.Strict C] [Bicategory.Strict D]
    {F G H : StrictPseudofunctor B C} {L M N : StrictPseudofunctor C D}
    (α₁ : StrictTwoNatTrans F G) (α₂ : StrictTwoNatTrans G H)
    (β₁ : StrictTwoNatTrans L M) (β₂ : StrictTwoNatTrans M N) :
    hcomp (vcomp α₁ α₂) (vcomp β₁ β₂) = vcomp (hcomp α₁ β₁) (hcomp α₂ β₂) := by
  ext a
  change L.map (α₁.app a ≫ α₂.app a) ≫ (β₁.app (H.obj a) ≫ β₂.app (H.obj a)) =
    (L.map (α₁.app a) ≫ β₁.app (G.obj a)) ≫ (M.map (α₂.app a) ≫ β₂.app (H.obj a))
  rw [L.map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc (L.map (α₂.app a)), β₁.naturality (α₂.app a), Category.assoc]

end Operations

end StrictTwoNatTrans

/-! ### Strict 2-Monads -/

/-- A strict $2$-monad `T` on a strict bicategory `B` consists of a strict endo-pseudofunctor
`toFunctor : StrictPseudofunctor B B`, unit `η : id ⟹ T`, and multiplication `μ : T ∘ T ⟹ T`
satisfying the strict monad laws. -/
structure TwoMonad (B : Type u₁) [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] where
  /-- Underlying strict endo-pseudofunctor on `B`. -/
  toFunctor : StrictPseudofunctor B B
  /-- Unit strict $2$-natural transformation. -/
  η : StrictTwoNatTrans (StrictPseudofunctor.id B) toFunctor
  /-- Multiplication strict $2$-natural transformation. -/
  μ : StrictTwoNatTrans (toFunctor.comp toFunctor) toFunctor
  /-- Left unit law `η_{T X} ≫ μ_X = 𝟙_{T X}`. -/
  unit_left : ∀ X : B, η.app (toFunctor.obj X) ≫ μ.app X = 𝟙 (toFunctor.obj X)
  /-- Right unit law `T(η_X) ≫ μ_X = 𝟙_{T X}`. -/
  unit_right : ∀ X : B, toFunctor.map (η.app X) ≫ μ.app X = 𝟙 (toFunctor.obj X)
  /-- Associativity law `T(μ_X) ≫ μ_X = μ_{T X} ≫ μ_X`. -/
  mul_assoc : ∀ X : B, toFunctor.map (μ.app X) ≫ μ.app X = μ.app (toFunctor.obj X) ≫ μ.app X

attribute [simp, reassoc] TwoMonad.unit_left TwoMonad.unit_right
attribute [reassoc] TwoMonad.mul_assoc

namespace TwoMonad

section Basic

/-- Object action of a strict $2$-monad `T`. -/
abbrev obj {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    (T : TwoMonad B) (X : B) : B :=
  T.toFunctor.obj X

/-- $1$-morphism action of a strict $2$-monad `T`. -/
abbrev map {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    (T : TwoMonad B) {X Y : B} (f : X ⟶ Y) : T.obj X ⟶ T.obj Y :=
  T.toFunctor.map f

/-- $2$-morphism action of a strict $2$-monad `T`. -/
abbrev map₂ {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    (T : TwoMonad B) {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) : T.map f ⟶ T.map g :=
  T.toFunctor.map₂ η

section API

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] (T : TwoMonad B)

/-- Preservation of identity $1$-morphisms by a strict $2$-monad `T`. -/
theorem map_id (X : B) : T.map (𝟙 X) = 𝟙 (T.obj X) :=
  T.toFunctor.map_id X

/-- Strict preservation of $1$-morphism composition by a strict $2$-monad `T`. -/
theorem map_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.map (f ≫ g) = T.map f ≫ T.map g :=
  T.toFunctor.map_comp f g

/-- Preservation of identity $2$-morphisms by a strict $2$-monad `T`. -/
theorem map₂_id {X Y : B} (f : X ⟶ Y) : T.map₂ (𝟙 f) = 𝟙 (T.map f) :=
  T.toFunctor.map₂_id f

/-- Preservation of vertical $2$-morphism composition by a strict $2$-monad `T`. -/
theorem map₂_comp {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    T.map₂ (η ≫ θ) = T.map₂ η ≫ T.map₂ θ :=
  T.toFunctor.map₂_comp η θ

/-- Strict $1$-morphism naturality of the unit `T.η` on `f : X ⟶ Y`. -/
theorem eta_naturality {X Y : B} (f : X ⟶ Y) :
    f ≫ T.η.app Y = T.η.app X ≫ T.map f :=
  T.η.naturality f

/-- Strict $1$-morphism naturality of the multiplication `T.μ` on `f : X ⟶ Y`. -/
theorem mu_naturality {X Y : B} (f : X ⟶ Y) :
    T.map (T.map f) ≫ T.μ.app Y = T.μ.app X ≫ T.map f :=
  T.μ.naturality f

/-- Compatibility of `T.map₂` with left whiskering up to `eqToHom (T.map_comp ...)`. -/
theorem map₂_whiskerLeft {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    T.map₂ (f ◁ η) = eqToHom (T.map_comp f g) ≫ T.map f ◁ T.map₂ η ≫
      eqToHom (T.map_comp f h).symm := by
  change T.toFunctor.map₂ (f ◁ η) = _
  rw [T.toFunctor.map₂_whisker_left f η, T.toFunctor.mapComp_eq_eqToIso,
    T.toFunctor.mapComp_eq_eqToIso]
  rfl

/-- Compatibility of `T.map₂` with right whiskering up to `eqToHom (T.map_comp ...)`. -/
theorem map₂_whiskerRight {X Y Z : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    T.map₂ (η ▷ h) = eqToHom (T.map_comp f h) ≫ T.map₂ η ▷ T.map h ≫
      eqToHom (T.map_comp g h).symm := by
  change T.toFunctor.map₂ (η ▷ h) = _
  rw [T.toFunctor.map₂_whisker_right η h, T.toFunctor.mapComp_eq_eqToIso,
    T.toFunctor.mapComp_eq_eqToIso]
  rfl

/-- Preservation of `eqToHom` $2$-morphisms by `T.map₂`. -/
theorem map₂_eqToHom {X Y : B} {f g : X ⟶ Y} (h : f = g) :
    T.map₂ (eqToHom h) = eqToHom (congrArg T.map h) :=
  PrelaxFunctor.map₂_eqToHom T.toFunctor.toPrelaxFunctor f g h

private theorem heq_map₂_whiskerLeft {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    HEq (T.map₂ (f ◁ η)) (T.map f ◁ T.map₂ η) := by
  rw [T.map₂_whiskerLeft]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_map₂_whiskerRight {X Y Z : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    HEq (T.map₂ (η ▷ h)) (T.map₂ η ▷ T.map h) := by
  rw [T.map₂_whiskerRight]
  exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_map₂_eqToHom_whiskerRight {X Y : B} {Z : B} {f g : X ⟶ Y}
    (p : f = g) (k : T.obj Y ⟶ Z) :
    HEq (T.map₂ (eqToHom p) ▷ k) (𝟙 (T.map f ≫ k)) := by
  subst p
  change HEq (T.map₂ (𝟙 f) ▷ k) (𝟙 (T.map f ≫ k))
  rw [T.map₂_id, Bicategory.id_whiskerRight]

private theorem heq_map₂_eqToIso_whiskerRight {X Y Z : B} {f g : X ⟶ Y}
    (p : f = g) (k : T.obj Y ⟶ Z) :
    HEq (T.map₂ (eqToIso p).hom ▷ k) (𝟙 (T.map f ≫ k)) :=
  heq_map₂_eqToHom_whiskerRight T p k

end API

/-- The identity strict $2$-monad on a strict bicategory `B`. -/
@[expose]
def id (B : Type u₁) [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] : TwoMonad B where
  toFunctor := StrictPseudofunctor.id B
  η := StrictTwoNatTrans.id (StrictPseudofunctor.id B)
  μ :=
    { app := fun X ↦ 𝟙 X
      naturality := fun f ↦ by
        change f ≫ 𝟙 _ = 𝟙 _ ≫ f
        simp
      naturality₂ := fun {a b f g} η ↦ by
        apply eq_of_heq
        exact heq_eqToHom_right _ ((heq_whiskerRight_id η).trans
          (heq_eqToHom_left_target _ (heq_id_whiskerLeft η).symm)) }
  unit_left X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X
    simp
  unit_right X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X
    simp
  mul_assoc _ := rfl

section IdAPI

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]

/-- Object action of the identity strict $2$-monad. -/
@[simp, grind =]
theorem id_toFunctor_obj (X : B) : (TwoMonad.id B).toFunctor.obj X = X := rfl

/-- $1$-morphism action of the identity strict $2$-monad. -/
@[simp, grind =]
theorem id_toFunctor_map {X Y : B} (f : X ⟶ Y) : (TwoMonad.id B).toFunctor.map f = f := rfl

/-- $2$-morphism action of the identity strict $2$-monad. -/
@[simp, grind =]
theorem id_toFunctor_map₂ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    (TwoMonad.id B).toFunctor.map₂ η = η := rfl

/-- Unit component of the identity strict $2$-monad. -/
@[simp, grind =]
theorem id_η_app (X : B) : (TwoMonad.id B).η.app X = 𝟙 X := rfl

/-- Multiplication component of the identity strict $2$-monad. -/
@[simp, grind =]
theorem id_μ_app (X : B) : (TwoMonad.id B).μ.app X = 𝟙 X := rfl

end IdAPI

end Basic

end TwoMonad

end CategoryTheory
