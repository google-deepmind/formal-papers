module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax

/-!
# Pseudonatural Transformations and the Pseudo Gray-Category of Small $2$-Categories

Formalizes pseudonatural transformations (`CategoryTheory.PseudoTwoTrans`) between strict
$2$-functors and the canonical `PseudoGrayCategory` structure on small strict $2$-categories
(`CategoryTheory.TwoCatPseudo`):

1. **Pseudonatural transformations (`PseudoTwoTrans`)**: oplax $2$-natural transformations whose
   arrow-component $2$-cells `nat f` are vertically invertible, equipped with vertical composition
   (`vcomp`), strict $2$-functor whiskerings (`whiskerLeft`, `whiskerRight`), and round-trip
   bridges (`toMathlib`, `ofMathlib`) to Mathlib's `Oplax.StrongTrans`.
2. **The pseudo Gray-category `TwoCatPseudo.{u}`**: wrapper around `TwoCat.{u}` (with wrapped
   $1$-cells `TwoCatPseudo.Hom` avoiding hom-category instance diamonds with `OplaxTwoTrans`)
   carrying canonical `Sesquicategory`, `BoxCategory`, `OplaxGrayCategory`, and
   `PseudoGrayCategory` instances with invertible interchangers
   `(OplaxGrayCategory.interchange α β).app A = β.nat (α.app A)`.
3. **Non-strictness separation (`not_strict_whisker_exchange_twoCatPseudo`,
   `not_strictThreeCategory_twoCatPseudo`)**: an explicit universe-polymorphic $2$-category with
   distinct isomorphic $1$-cells witnessing that `TwoCatPseudo.{u}` violates strict $2$-cell
   interchange and is not a `StrictThreeCategory`.

## Main declarations

- `CategoryTheory.PseudoTwoTrans`, `CategoryTheory.PseudoTwoTrans.id`,
  `CategoryTheory.PseudoTwoTrans.vcomp`, `CategoryTheory.PseudoTwoTrans.whiskerLeft`,
  `CategoryTheory.PseudoTwoTrans.whiskerRight`, `CategoryTheory.PseudoTwoTrans.toMathlib`,
  `CategoryTheory.PseudoTwoTrans.ofMathlib`.
- `CategoryTheory.PseudoTwoTrans.instCategoryPseudoTwoTrans`,
  `CategoryTheory.instCategoryTwoFunctorPseudo`.
- `CategoryTheory.TwoCatPseudo`, `CategoryTheory.TwoCatPseudo.Hom`,
  `CategoryTheory.TwoCatPseudo.instSesquicategoryTwoCatPseudo`,
  `CategoryTheory.TwoCatPseudo.instBoxCategoryTwoCatPseudo`,
  `CategoryTheory.TwoCatPseudo.instOplaxGrayCategoryTwoCatPseudo`,
  `CategoryTheory.TwoCatPseudo.instPseudoGrayCategoryTwoCatPseudo`.
- `CategoryTheory.TwoCatPseudo.not_strict_whisker_exchange_twoCatPseudo`,
  `CategoryTheory.TwoCatPseudo.not_twoCategory_twoCatPseudo`,
  `CategoryTheory.TwoCatPseudo.not_strictThreeCategory_twoCatPseudo`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory BoxCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

section WhiskerIsIsoHelpers

private lemma isIso_eqToHom_aux {C : Type u₁} [Category.{v₁} C]
    {X Y : C} (h : X = Y) : IsIso (eqToHom h) :=
  inferInstance

private lemma isIso_whiskerLeft_aux {C : Type u₁} [Sesquicategory.{w₁, v₁} C]
    {A B E : C} (f : A ⟶ B) {g g' : B ⟶ E} (β : g ⟶ g') [IsIso β] :
    IsIso (f ◁₂ β) :=
  (Sesquicategory.whiskerLeftFunctor f).map_isIso β

private lemma isIso_whiskerRight_aux {C : Type u₁} [Sesquicategory.{w₁, v₁} C]
    {A B E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ E) [IsIso α] :
    IsIso (α ▷₂ g) :=
  (Sesquicategory.whiskerRightFunctor g).map_isIso α

end WhiskerIsIsoHelpers

/-! ## Pseudonatural transformations -/

section PseudoSection

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]

/-- A **pseudonatural transformation** between strict $2$-functors is an oplax $2$-natural
transformation whose arrow-component $2$-cells `nat f` are vertically invertible. -/
structure PseudoTwoTrans (F G : TwoFunctor C D) extends OplaxTwoTrans F G where
  /-- Vertical invertibility of each naturality $2$-cell `nat f`. -/
  isIso_nat : ∀ {A B : C} (f : A ⟶ B), IsIso (nat f)

attribute [instance] PseudoTwoTrans.isIso_nat

namespace PseudoTwoTrans

/-- Forgetting invertibility to `OplaxTwoTrans` is injective. -/
lemma toOplax_injective {F G : TwoFunctor C D} :
    Function.Injective (@PseudoTwoTrans.toOplaxTwoTrans _ _ _ _ F G) := by
  intro ⟨α, _⟩ ⟨β, _⟩ h
  cases h
  rfl

/-- Extensionality for `PseudoTwoTrans` modulo `eqToHom` along pointwise equality of `app`. -/
@[ext (iff := false)]
lemma ext {F G : TwoFunctor C D} {α β : PseudoTwoTrans F G}
    (happ : ∀ A : C, α.app A = β.app A)
    (hnat : ∀ {A B : C} (f : A ⟶ B),
      α.nat f = eqToHom (congrArg (F.map f ≫ ·) (happ B)) ≫ β.nat f ≫
        eqToHom (congrArg (· ≫ G.map f) (happ A)).symm) : α = β :=
  toOplax_injective (OplaxTwoTrans.ext happ hnat)

variable (F : TwoFunctor C D) in
/-- Identity pseudonatural transformation on `F`. -/
def id : PseudoTwoTrans F F where
  toOplaxTwoTrans := OplaxTwoTrans.id F
  isIso_nat f := by
    rw [OplaxTwoTrans.id_nat_apply]
    exact isIso_eqToHom_aux _

@[simp] lemma id_toOplaxTwoTrans (F : TwoFunctor C D) :
    (id F).toOplaxTwoTrans = OplaxTwoTrans.id F := rfl

@[simp] lemma id_app_apply (F : TwoFunctor C D) (A : C) :
    (id F).app A = 𝟙 (F.obj A) := rfl

@[simp] lemma id_nat_apply (F : TwoFunctor C D) {A B : C} (f : A ⟶ B) :
    (id F).nat f =
      eqToHom ((Category.comp_id (F.map f)).trans (Category.id_comp (F.map f)).symm) := rfl

/-- Vertical composition of pseudonatural transformations. -/
def vcomp {F G H : TwoFunctor C D} (α : PseudoTwoTrans F G) (β : PseudoTwoTrans G H) :
    PseudoTwoTrans F H where
  toOplaxTwoTrans := α.toOplaxTwoTrans.vcomp β.toOplaxTwoTrans
  isIso_nat f := by
    rw [OplaxTwoTrans.vcomp_nat]
    have h₁ : IsIso (α.nat f ▷₂ β.app _) := isIso_whiskerRight_aux (α.nat f) (β.app _)
    have h₂ : IsIso (α.app _ ◁₂ β.nat f) := isIso_whiskerLeft_aux (α.app _) (β.nat f)
    exact IsIso.comp_isIso' (isIso_eqToHom_aux _)
      (IsIso.comp_isIso' h₁
        (IsIso.comp_isIso' (isIso_eqToHom_aux _)
          (IsIso.comp_isIso' h₂ (isIso_eqToHom_aux _))))

@[simp] lemma vcomp_toOplaxTwoTrans {F G H : TwoFunctor C D}
    (α : PseudoTwoTrans F G) (β : PseudoTwoTrans G H) :
    (α.vcomp β).toOplaxTwoTrans = α.toOplaxTwoTrans.vcomp β.toOplaxTwoTrans := rfl

@[simp] lemma vcomp_app {F G H : TwoFunctor C D}
    (α : PseudoTwoTrans F G) (β : PseudoTwoTrans G H) (A : C) :
    (α.vcomp β).app A = α.app A ≫ β.app A := rfl

@[simp] lemma vcomp_nat {F G H : TwoFunctor C D}
    (α : PseudoTwoTrans F G) (β : PseudoTwoTrans G H) {A B : C} (f : A ⟶ B) :
    (α.vcomp β).nat f =
      eqToHom (Category.assoc (F.map f) (α.app B) (β.app B)).symm ≫ (α.nat f ▷₂ β.app B) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (β.app B)) ≫ (α.app A ◁₂ β.nat f) ≫
        eqToHom (Category.assoc (α.app A) (β.app A) (H.map f)).symm := rfl

lemma vcomp_id_left {F G : TwoFunctor C D} (α : PseudoTwoTrans F G) : (id F).vcomp α = α :=
  toOplax_injective (OplaxTwoTrans.vcomp_id_left α.toOplaxTwoTrans)

lemma vcomp_id_right {F G : TwoFunctor C D} (α : PseudoTwoTrans F G) : α.vcomp (id G) = α :=
  toOplax_injective (OplaxTwoTrans.vcomp_id_right α.toOplaxTwoTrans)

lemma vcomp_assoc {F G H K : TwoFunctor C D}
    (α : PseudoTwoTrans F G) (β : PseudoTwoTrans G H) (γ : PseudoTwoTrans H K) :
    (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) :=
  toOplax_injective
    (OplaxTwoTrans.vcomp_assoc α.toOplaxTwoTrans β.toOplaxTwoTrans γ.toOplaxTwoTrans)

/-- Left whiskering of a pseudonatural transformation by a strict $2$-functor. -/
def whiskerLeft (F : TwoFunctor C D) {G G' : TwoFunctor D E} (β : PseudoTwoTrans G G') :
    PseudoTwoTrans (F.comp G) (F.comp G') where
  toOplaxTwoTrans := OplaxTwoTrans.whiskerLeft F β.toOplaxTwoTrans
  isIso_nat f := by
    rw [OplaxTwoTrans.whiskerLeft_nat]
    exact β.isIso_nat (F.map f)

@[simp] lemma whiskerLeft_toOplaxTwoTrans (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : PseudoTwoTrans G G') :
    (whiskerLeft F β).toOplaxTwoTrans = OplaxTwoTrans.whiskerLeft F β.toOplaxTwoTrans := rfl

@[simp] lemma whiskerLeft_app (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : PseudoTwoTrans G G') (A : C) :
    (whiskerLeft F β).app A = β.app (F.obj A) := rfl

@[simp] lemma whiskerLeft_nat (F : TwoFunctor C D) {G G' : TwoFunctor D E}
    (β : PseudoTwoTrans G G') {A B : C} (f : A ⟶ B) :
    (whiskerLeft F β).nat f = β.nat (F.map f) := rfl

/-- Right whiskering of a pseudonatural transformation by a strict $2$-functor. -/
def whiskerRight {F F' : TwoFunctor C D} (α : PseudoTwoTrans F F') (H : TwoFunctor D E) :
    PseudoTwoTrans (F.comp H) (F'.comp H) where
  toOplaxTwoTrans := OplaxTwoTrans.whiskerRight α.toOplaxTwoTrans H
  isIso_nat f := by
    rw [OplaxTwoTrans.whiskerRight_nat]
    have hmap : IsIso (H.map₂ (α.nat f)) := (H.mapFunctor _ _).map_isIso (α.nat f)
    exact IsIso.comp_isIso' (isIso_eqToHom_aux _)
      (IsIso.comp_isIso' hmap (isIso_eqToHom_aux _))

@[simp] lemma whiskerRight_toOplaxTwoTrans {F F' : TwoFunctor C D}
    (α : PseudoTwoTrans F F') (H : TwoFunctor D E) :
    (whiskerRight α H).toOplaxTwoTrans = OplaxTwoTrans.whiskerRight α.toOplaxTwoTrans H := rfl

@[simp] lemma whiskerRight_app {F F' : TwoFunctor C D}
    (α : PseudoTwoTrans F F') (H : TwoFunctor D E) (A : C) :
    (whiskerRight α H).app A = H.map (α.app A) := rfl

@[simp] lemma whiskerRight_nat {F F' : TwoFunctor C D}
    (α : PseudoTwoTrans F F') (H : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    (whiskerRight α H).nat f =
      eqToHom (H.map_comp (F.map f) (α.app B)).symm ≫ H.map₂ (α.nat f) ≫
        eqToHom (H.map_comp (α.app A) (F'.map f)) := rfl

/-- Vertical `Category` instance on `PseudoTwoTrans F G` with `TwoModification` as $3$-cells. -/
@[instance_reducible]
instance instCategoryPseudoTwoTrans {F G : TwoFunctor C D} : Category (PseudoTwoTrans F G) where
  Hom α β := TwoModification α.toOplaxTwoTrans β.toOplaxTwoTrans
  id α := TwoModification.id α.toOplaxTwoTrans
  comp Γ Δ := TwoModification.vcomp Γ Δ
  id_comp _ := TwoModification.hom_ext (fun _ => Category.id_comp _)
  comp_id _ := TwoModification.hom_ext (fun _ => Category.comp_id _)
  assoc _ _ _ := TwoModification.hom_ext (fun _ => Category.assoc _ _ _)

@[simp] lemma id_hom_app {F G : TwoFunctor C D} (α : PseudoTwoTrans F G) (A : C) :
    (𝟙 α : α ⟶ α).app A = 𝟙 (α.app A) := rfl

@[simp] lemma comp_hom_app {F G : TwoFunctor C D} {α β γ : PseudoTwoTrans F G}
    (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C) :
    (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

@[simp] lemma eqToHom_hom_app {F G : TwoFunctor C D} {α β : PseudoTwoTrans F G}
    (h : α = β) (A : C) :
    (eqToHom h : α ⟶ β).app A = eqToHom (congrArg (fun τ : PseudoTwoTrans F G => τ.app A) h) := by
  cases h
  rfl

section MathlibBridge

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert a `PseudoTwoTrans` into Mathlib's `Oplax.StrongTrans` on `TwoCategory.toBicategory`. -/
noncomputable def toMathlib {F G : TwoFunctor C D} (α : PseudoTwoTrans F G) :
    @Oplax.StrongTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor :=
  @Oplax.StrongTrans.mkOfOplax' C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
    F.toOplaxFunctor G.toOplaxFunctor α.toOplaxTwoTrans.toMathlib (fun _ _ f => α.isIso_nat f)

/-- Convert Mathlib's `Oplax.StrongTrans` on `TwoCategory.toBicategory` into a `PseudoTwoTrans`. -/
def ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.StrongTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : PseudoTwoTrans F G where
  toOplaxTwoTrans := OplaxTwoTrans.ofMathlib η.toOplax
  isIso_nat f := by
    change IsIso (η.naturality f).hom
    infer_instance

@[simp] lemma ofMathlib_toMathlib {F G : TwoFunctor C D} (α : PseudoTwoTrans F G) :
    ofMathlib α.toMathlib = α :=
  toOplax_injective rfl

@[simp] lemma toMathlib_ofMathlib {F G : TwoFunctor C D}
    (η : @Oplax.StrongTrans C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)
      F.toOplaxFunctor G.toOplaxFunctor) : (ofMathlib η).toMathlib = η := by
  cases η with
  | mk app nat _ _ _ =>
    dsimp [toMathlib, ofMathlib, Oplax.StrongTrans.mkOfOplax', Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    exact Iso.ext rfl

end MathlibBridge

end PseudoTwoTrans

/-- Non-global `Category` on `TwoFunctor C D` with pseudonatural transformations as $2$-cells. -/
@[instance_reducible]
def instCategoryTwoFunctorPseudo : Category (TwoFunctor C D) where
  Hom F G := PseudoTwoTrans F G
  id F := PseudoTwoTrans.id F
  comp α β := α.vcomp β
  id_comp := PseudoTwoTrans.vcomp_id_left
  comp_id := PseudoTwoTrans.vcomp_id_right
  assoc := PseudoTwoTrans.vcomp_assoc

end PseudoSection

/-! ## The pseudo Gray-category TwoCatPseudo -/

/-- Wrapper around `TwoCat.{u}` carrying the canonical `PseudoGrayCategory` structure with
pseudonatural transformations as $2$-cells and modifications as $3$-cells. -/
structure TwoCatPseudo : Type (u + 1) where
  /-- Underlying small strict $2$-category. -/
  toTwoCat : TwoCat.{u}

namespace TwoCatPseudo

/-- Construct a bundled `TwoCatPseudo` from a type equipped with `TwoCategory.{u, u}`. -/
def of (C : Type u) [TwoCategory.{u, u} C] : TwoCatPseudo.{u} := ⟨TwoCat.of C⟩

@[simp] lemma of_toTwoCat (C : Type u) [TwoCategory.{u, u} C] :
    (of C).toTwoCat = TwoCat.of C := rfl

/-- $1$-cells of `TwoCatPseudo`: strict $2$-functors between the underlying small $2$-categories,
wrapped so `Category (C ⟶ D)` does not collide with `instCategoryTwoFunctor` (`OplaxTwoTrans`). -/
@[ext]
structure Hom (C D : TwoCatPseudo.{u}) : Type u where
  /-- Underlying strict $2$-functor. -/
  toTwoFunctor : C.toTwoCat ⟶ D.toTwoCat

/-- Underlying `Category` on `TwoCatPseudo.{u}` with strict $2$-functors as $1$-cells. -/
@[instance_reducible]
instance instCategoryTwoCatPseudo : Category.{u} TwoCatPseudo.{u} where
  Hom := Hom
  id C := ⟨𝟙 C.toTwoCat⟩
  comp F G := ⟨F.toTwoFunctor ≫ G.toTwoFunctor⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_toTwoFunctor (C : TwoCatPseudo.{u}) :
    (𝟙 C : C ⟶ C).toTwoFunctor = 𝟙 C.toTwoCat := rfl

@[simp] lemma comp_toTwoFunctor {C D E : TwoCatPseudo.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toTwoFunctor = F.toTwoFunctor ≫ G.toTwoFunctor := rfl

/-- Universe-polymorphic nontriviality of `TwoCatPseudo.{u}`. -/
instance instNontrivial : Nontrivial TwoCatPseudo.{u} :=
  ⟨⟨⟨TwoCat.terminal⟩, ⟨TwoCat.walkArrowTwoCat⟩, fun h => by
    have hT := congrArg (fun X : TwoCatPseudo.{u} => X.toTwoCat) h
    have hc : ULift.{u} PUnit.{1} = TwoCat.WalkArrow.{u} := congrArg TwoCat.Carrier hT
    let _ : Subsingleton TwoCat.WalkArrow.{u} :=
      hc ▸ (inferInstance : Subsingleton (ULift.{u} PUnit.{1}))
    have heq : (⟨⟨true⟩⟩ : TwoCat.WalkArrow.{u}) = ⟨⟨false⟩⟩ := Subsingleton.elim _ _
    exact Bool.noConfusion (congrArg (fun x => x.toBool.down) heq)⟩⟩

/-- Hom-category on `C ⟶ D` in `TwoCatPseudo.{u}` with `PseudoTwoTrans` as $2$-cells. -/
@[instance_reducible]
instance instCategoryHom (C D : TwoCatPseudo.{u}) : Category.{u} (C ⟶ D) where
  Hom F G := PseudoTwoTrans F.toTwoFunctor G.toTwoFunctor
  id F := PseudoTwoTrans.id F.toTwoFunctor
  comp α β := α.vcomp β
  id_comp := PseudoTwoTrans.vcomp_id_left
  comp_id := PseudoTwoTrans.vcomp_id_right
  assoc := PseudoTwoTrans.vcomp_assoc

/-- Vertical $3$-cell category on `F ⟶ G` in `TwoCatPseudo.{u}` with `TwoModification` as
$3$-cells. -/
@[instance_reducible]
instance instCategoryCell {C D : TwoCatPseudo.{u}} (F G : C ⟶ D) : Category.{u} (F ⟶ G) :=
  PseudoTwoTrans.instCategoryPseudoTwoTrans

@[simp] lemma id₂_toOplax {C D : TwoCatPseudo.{u}} (F : C ⟶ D) :
    (𝟙 F : F ⟶ F).toOplaxTwoTrans = 𝟙 F.toTwoFunctor := rfl

@[simp] lemma comp₂_toOplax {C D : TwoCatPseudo.{u}} {F G H : C ⟶ D}
    (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).toOplaxTwoTrans = α.toOplaxTwoTrans.vcomp β.toOplaxTwoTrans := rfl

@[simp] lemma eqToHom₂_toOplax {C D : TwoCatPseudo.{u}} {F G : C ⟶ D} (h : F = G) :
    (eqToHom h : F ⟶ G).toOplaxTwoTrans = eqToHom (congrArg Hom.toTwoFunctor h) := by
  cases h
  rfl

/-- Canonical `Sesquicategory` instance on `TwoCatPseudo.{u}` with pseudonatural transformations
as $2$-cells. -/
@[instance_reducible]
instance instSesquicategoryTwoCatPseudo :
    Sesquicategory.{u, u} TwoCatPseudo.{u} where
  toCategory := instCategoryTwoCatPseudo
  homCategory := instCategoryHom
  whiskerLeft := @fun _ _ _ F _ _ β => PseudoTwoTrans.whiskerLeft F.toTwoFunctor β
  whiskerRight := @fun _ _ _ _ _ α H => PseudoTwoTrans.whiskerRight α H.toTwoFunctor
  whiskerLeft_id := @fun _ _ _ F G => PseudoTwoTrans.toOplax_injective
    (Sesquicategory.whiskerLeft_id (C := TwoCat.{u}) F.toTwoFunctor G.toTwoFunctor)
  whiskerLeft_comp := @fun _ _ _ _ _ _ _ _ _ => PseudoTwoTrans.toOplax_injective rfl
  id_whiskerRight := @fun _ _ _ F H => PseudoTwoTrans.toOplax_injective
    (Sesquicategory.id_whiskerRight (C := TwoCat.{u}) F.toTwoFunctor H.toTwoFunctor)
  comp_whiskerRight := @fun _ _ _ _ _ _ α β H => PseudoTwoTrans.toOplax_injective
    (Sesquicategory.comp_whiskerRight (C := TwoCat.{u})
      α.toOplaxTwoTrans β.toOplaxTwoTrans H.toTwoFunctor)
  id_whiskerLeft := @fun _ _ _ _ α => by
    apply PseudoTwoTrans.toOplax_injective
    simp only [comp₂_toOplax, eqToHom₂_toOplax]
    exact Sesquicategory.id_whiskerLeft (C := TwoCat.{u}) α.toOplaxTwoTrans
  whiskerRight_id := @fun _ _ _ _ α => by
    apply PseudoTwoTrans.toOplax_injective
    simp only [comp₂_toOplax, eqToHom₂_toOplax]
    exact Sesquicategory.whiskerRight_id (C := TwoCat.{u}) α.toOplaxTwoTrans
  comp_whiskerLeft := @fun _ _ _ _ F G _ _ γ => by
    apply PseudoTwoTrans.toOplax_injective
    simp only [comp₂_toOplax, eqToHom₂_toOplax]
    exact Sesquicategory.comp_whiskerLeft (C := TwoCat.{u})
      F.toTwoFunctor G.toTwoFunctor γ.toOplaxTwoTrans
  whiskerRight_comp := @fun _ _ _ _ _ _ α G H => by
    apply PseudoTwoTrans.toOplax_injective
    simp only [comp₂_toOplax, eqToHom₂_toOplax]
    exact Sesquicategory.whiskerRight_comp (C := TwoCat.{u})
      α.toOplaxTwoTrans G.toTwoFunctor H.toTwoFunctor
  whisker_assoc := @fun _ _ _ _ F _ _ β H => by
    apply PseudoTwoTrans.toOplax_injective
    simp only [comp₂_toOplax, eqToHom₂_toOplax]
    exact Sesquicategory.whisker_assoc (C := TwoCat.{u})
      F.toTwoFunctor β.toOplaxTwoTrans H.toTwoFunctor

@[simp] lemma whiskerLeft_twoCatPseudo_app {C D E : TwoCatPseudo.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    (β : G ⟶ G') (A : C.toTwoCat) : (F ◁₂ β).app A = β.app (F.toTwoFunctor.obj A) := rfl

@[simp] lemma whiskerRight_twoCatPseudo_app {C D E : TwoCatPseudo.{u}} {F F' : C ⟶ D}
    (α : F ⟶ F') (H : D ⟶ E) (A : C.toTwoCat) :
    (α ▷₂ H).app A = H.toTwoFunctor.map (α.app A) := rfl

/-- Canonical `BoxCategory` instance on `TwoCatPseudo.{u}` with `TwoModification` as $3$-cells. -/
@[instance_reducible]
instance instBoxCategoryTwoCatPseudo : BoxCategory.{u, u, u} TwoCatPseudo.{u} where
  toSesquicategory := instSesquicategoryTwoCatPseudo
  cellHomCategory := instCategoryCell
  hComp₃ := @fun _ _ _ _ _ _ _ _ _ Γ Δ => TwoModification.hComp₃ Γ Δ
  whiskerLeft₃ := @fun _ _ _ F _ _ _ _ Φ => TwoModification.whiskerLeft F.toTwoFunctor Φ
  whiskerRight₃ := @fun _ _ _ _ _ _ _ Γ H => TwoModification.whiskerRight Γ H.toTwoFunctor
  hComp₃_id := @fun _ _ _ _ _ α β => by
    exact BoxCategory.hComp₃_id (C := TwoCat.{u}) α.toOplaxTwoTrans β.toOplaxTwoTrans
  hComp₃_id_left := @fun _ _ _ _ _ _ Γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A) (BoxCategory.hComp₃_id_left (C := TwoCat.{u}) Γ)
  hComp₃_id_right := @fun _ _ _ _ _ _ Γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A) (BoxCategory.hComp₃_id_right (C := TwoCat.{u}) Γ)
  hComp₃_assoc := @fun _ _ _ _ _ _ _ _ _ _ _ _ Γ Δ Λ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A) (BoxCategory.hComp₃_assoc (C := TwoCat.{u}) Γ Δ Λ)
  middle_four_exchange₃ := @fun _ _ _ _ _ _ _ _ _ _ _ Γ Φ Δ Ψ => by
    apply TwoModification.hom_ext; intro A
    exact TwoCategory.middle_four_exchange (Γ.app A) (Φ.app A) (Δ.app A) (Ψ.app A)
  id_whiskerRight₃ := @fun _ _ _ _ _ α H => by
    exact BoxCategory.id_whiskerRight₃ (C := TwoCat.{u}) α.toOplaxTwoTrans H.toTwoFunctor
  whiskerLeft₃_id := @fun _ _ _ F _ _ β => by
    exact BoxCategory.whiskerLeft₃_id (C := TwoCat.{u}) F.toTwoFunctor β.toOplaxTwoTrans
  comp_whiskerRight₃ := @fun _ _ _ _ _ _ _ _ Γ Γ' H => by
    exact BoxCategory.comp_whiskerRight₃ (C := TwoCat.{u}) Γ Γ' H.toTwoFunctor
  whiskerLeft₃_comp := @fun _ _ _ _ _ _ _ _ _ _ _ => by
    exact TwoModification.hom_ext (fun _ => rfl)
  whiskerRight₃_hComp₃ := @fun _ _ _ _ _ _ _ _ _ _ Γ Δ H => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (BoxCategory.whiskerRight₃_hComp₃ (C := TwoCat.{u}) Γ Δ H.toTwoFunctor)
  whiskerLeft₃_hComp₃ := @fun _ _ _ F _ _ _ _ _ _ _ Φ Ψ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (BoxCategory.whiskerLeft₃_hComp₃ (C := TwoCat.{u}) F.toTwoFunctor Φ Ψ)
  whiskerRight₃_id := @fun _ _ _ _ _ _ Γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A) (BoxCategory.whiskerRight₃_id (C := TwoCat.{u}) Γ)
  id_whiskerLeft₃ := @fun _ _ _ _ _ _ Γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A) (BoxCategory.id_whiskerLeft₃ (C := TwoCat.{u}) Γ)
  whiskerRight₃_comp := @fun _ _ _ _ _ _ _ _ Γ G H => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (BoxCategory.whiskerRight₃_comp (C := TwoCat.{u}) Γ G.toTwoFunctor H.toTwoFunctor)
  comp_whiskerLeft₃ := @fun C D E K F G H₁ H₂ γ γ' Γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (@BoxCategory.comp_whiskerLeft₃ TwoCat.{u} _
        C.toTwoCat D.toTwoCat E.toTwoCat K.toTwoCat
        F.toTwoFunctor G.toTwoFunctor H₁.toTwoFunctor H₂.toTwoFunctor
        γ.toOplaxTwoTrans γ'.toOplaxTwoTrans Γ)
  whisker_assoc₃ := @fun _ _ _ _ F _ _ _ _ Φ H => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (BoxCategory.whisker_assoc₃ (C := TwoCat.{u}) F.toTwoFunctor Φ H.toTwoFunctor)

@[simp] lemma hComp₃_twoCatPseudo_app {C D : TwoCatPseudo.{u}} {F G H : C ⟶ D}
    {α α' : F ⟶ G} {β β' : G ⟶ H} (Γ : α ⟶ α') (Δ : β ⟶ β') (A : C.toTwoCat) :
    (Γ ·₃ Δ).app A = Γ.app A ·₂ Δ.app A := rfl

@[simp] lemma whiskerLeft₃_twoCatPseudo_app {C D E : TwoCatPseudo.{u}} (F : C ⟶ D) {G G' : D ⟶ E}
    {β β' : G ⟶ G'} (Φ : β ⟶ β') (A : C.toTwoCat) :
    (F ◁₃ Φ).app A = Φ.app (F.toTwoFunctor.obj A) := rfl

@[simp] lemma whiskerRight₃_twoCatPseudo_app {C D E : TwoCatPseudo.{u}} {F F' : C ⟶ D}
    {α α' : F ⟶ F'} (Γ : α ⟶ α') (H : D ⟶ E) (A : C.toTwoCat) :
    (Γ ▷₃ H).app A = H.toTwoFunctor.map₂ (Γ.app A) := rfl

/-- Canonical `OplaxGrayCategory` instance on `TwoCatPseudo.{u}`. -/
@[instance_reducible]
instance instOplaxGrayCategoryTwoCatPseudo :
    OplaxGrayCategory.{u, u, u} TwoCatPseudo.{u} where
  toBoxCategory := instBoxCategoryTwoCatPseudo
  interchange := @fun _ _ _ _ _ _ _ α β =>
    OplaxTwoTrans.interchange α.toOplaxTwoTrans β.toOplaxTwoTrans
  interchange_id_left := @fun _ _ _ F _ _ β => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_id_left (C := TwoCat.{u}) F.toTwoFunctor β.toOplaxTwoTrans)
  interchange_id_right := @fun _ _ _ _ _ α G => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_id_right (C := TwoCat.{u}) α.toOplaxTwoTrans G.toTwoFunctor)
  interchange_comp_left := @fun _ _ _ _ _ _ _ _ α α' β => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_comp_left (C := TwoCat.{u})
        α.toOplaxTwoTrans α'.toOplaxTwoTrans β.toOplaxTwoTrans)
  interchange_comp_right := @fun _ _ _ _ _ _ _ _ α β β' => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_comp_right (C := TwoCat.{u})
        α.toOplaxTwoTrans β.toOplaxTwoTrans β'.toOplaxTwoTrans)
  interchange_whiskerLeft := @fun _ _ _ _ f _ _ _ _ β γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_whiskerLeft (C := TwoCat.{u})
        f.toTwoFunctor β.toOplaxTwoTrans γ.toOplaxTwoTrans)
  interchange_whiskerRight := @fun _ _ _ _ _ _ _ _ α β h => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_whiskerRight (C := TwoCat.{u})
        α.toOplaxTwoTrans β.toOplaxTwoTrans h.toTwoFunctor)
  interchange_medial := @fun _ _ _ _ _ _ α g _ _ γ => by
    apply TwoModification.hom_ext; intro A
    exact congrArg (fun M => M.app A)
      (OplaxGrayCategory.interchange_medial (C := TwoCat.{u})
        α.toOplaxTwoTrans g.toTwoFunctor γ.toOplaxTwoTrans)
  interchange_natural_left := @fun _ _ _ _ _ _ _ _ _ Γ β => by
    exact OplaxGrayCategory.interchange_natural_left (C := TwoCat.{u}) Γ β.toOplaxTwoTrans
  interchange_natural_right := @fun _ _ _ _ _ _ _ α _ _ Δ => by
    exact OplaxGrayCategory.interchange_natural_right (C := TwoCat.{u}) α.toOplaxTwoTrans Δ

@[simp] lemma interchange_twoCatPseudo_app {C D E : TwoCatPseudo.{u}}
    {F F' : C ⟶ D} {G G' : D ⟶ E} (α : F ⟶ F') (β : G ⟶ G') (A : C.toTwoCat) :
    (OplaxGrayCategory.interchange α β).app A = β.nat (α.app A) := rfl

/-- Canonical `PseudoGrayCategory` instance on `TwoCatPseudo.{u}`: every interchanger has
vertically invertible components `β.nat (α.app A)`. -/
@[instance_reducible]
instance instPseudoGrayCategoryTwoCatPseudo :
    PseudoGrayCategory.{u, u, u} TwoCatPseudo.{u} where
  toOplaxGrayCategory := instOplaxGrayCategoryTwoCatPseudo
  isIso_interchange := @fun _ _ _ _ _ _ _ α β => by
    rcases TwoModification.isIso_of_isIso_app
      (OplaxTwoTrans.interchange α.toOplaxTwoTrans β.toOplaxTwoTrans)
      (fun A => β.isIso_nat (α.app A)) with ⟨inv, h₁, h₂⟩
    exact ⟨inv, h₁, h₂⟩

/-! ## Separation of TwoCatPseudo from StrictThreeCategory -/

section SeparationWitness

/-- $0$-cell carrier for the walking-$2$-isomorphism $2$-category `walkIsoTwoCat`, whose two
parallel $1$-cells `p, q : false ⟶ true` are uniquely $2$-isomorphic yet distinct (`p ≠ q`). -/
structure WalkIso : Type u where
  /-- Underlying boolean index (`false` = source, `true` = target). -/
  toBool : ULift.{u} Bool

/-- Canonical `TwoCategory` structure on `WalkIso.{u}` with $1$-cells `TwoCat.WalkCell1`
(`p, q : false ⟶ true` distinct) and chaotic singleton $2$-cell hom-types `ULift PUnit`,
making `p` and `q` isomorphic via invertible $2$-cells. -/
@[instance_reducible]
instance instTwoCategoryWalkIso : TwoCategory.{u, u} WalkIso.{u} where
  Hom a b := ULift.{u} (TwoCat.WalkCell1 a.toBool.down b.toBool.down)
  id a := ⟨.id a.toBool.down⟩
  comp f g := ⟨TwoCat.walkCellComp f.down g.down⟩
  id_comp f := congrArg ULift.up (TwoCat.walkCellComp_id_left f.down)
  comp_id f := congrArg ULift.up (TwoCat.walkCellComp_id_right f.down)
  assoc f g h := congrArg ULift.up (TwoCat.walkCellComp_assoc f.down g.down h.down)
  homCategory _ _ :=
    { Hom := fun _ _ => ULift.{u} PUnit.{1}
      id := fun _ => ⟨⟨⟩⟩
      comp := fun _ _ => ⟨⟨⟩⟩ }
  whiskerLeft := @fun _ _ _ _ _ _ _ => ⟨⟨⟩⟩
  whiskerRight := @fun _ _ _ _ _ _ _ => ⟨⟨⟩⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  id_whiskerLeft := by intros; rfl
  whiskerRight_id := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl

/-- The walking-$2$-isomorphism $2$-category in `TwoCat.{u}`. -/
def walkIsoTwoCat : TwoCat.{u} :=
  TwoCat.of WalkIso.{u}

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` in `TwoCatPseudo.{u}` picking `false`. -/
def sepPseudoF : (⟨TwoCat.terminal.{u}⟩ : TwoCatPseudo.{u}) ⟶ ⟨TwoCat.walkArrowTwoCat.{u}⟩ :=
  ⟨TwoCat.sepF.{u}⟩

/-- Strict $2$-functor `𝟏 ⟶ 𝟐` in `TwoCatPseudo.{u}` picking `true`. -/
def sepPseudoF' : (⟨TwoCat.terminal.{u}⟩ : TwoCatPseudo.{u}) ⟶ ⟨TwoCat.walkArrowTwoCat.{u}⟩ :=
  ⟨TwoCat.sepF'.{u}⟩

/-- Strict $2$-functor `𝟐 ⟶ walkIsoTwoCat` in `TwoCatPseudo.{u}` sending `step ↦ p`. -/
def sepPseudoG : (⟨TwoCat.walkArrowTwoCat.{u}⟩ : TwoCatPseudo.{u}) ⟶ ⟨walkIsoTwoCat.{u}⟩ :=
  ⟨@TwoFunctor.mk TwoCat.WalkArrow.{u} TwoCat.instTwoCategoryWalkArrow.{u}
    WalkIso.{u} instTwoCategoryWalkIso.{u}
    (fun b => ⟨b.toBool⟩)
    (fun f => ⟨TwoCat.sepGMap f.down⟩)
    (fun _ => ⟨⟨⟩⟩)
    (fun _ => rfl)
    (fun f g => congrArg ULift.up (TwoCat.sepGMap_comp f.down g.down))
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)⟩

/-- Strict $2$-functor `𝟐 ⟶ walkIsoTwoCat` in `TwoCatPseudo.{u}` sending `step ↦ q`. -/
def sepPseudoG' : (⟨TwoCat.walkArrowTwoCat.{u}⟩ : TwoCatPseudo.{u}) ⟶ ⟨walkIsoTwoCat.{u}⟩ :=
  ⟨@TwoFunctor.mk TwoCat.WalkArrow.{u} TwoCat.instTwoCategoryWalkArrow.{u}
    WalkIso.{u} instTwoCategoryWalkIso.{u}
    (fun b => ⟨b.toBool⟩)
    (fun f => ⟨TwoCat.sepG'Map f.down⟩)
    (fun _ => ⟨⟨⟩⟩)
    (fun _ => rfl)
    (fun f g => congrArg ULift.up (TwoCat.sepG'Map_comp f.down g.down))
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)⟩

/-- Pseudonatural transformation `sepPseudoF ⟶ sepPseudoF'` in `TwoCatPseudo.{u}` picking `step`. -/
def sepPseudoAlpha : (sepPseudoF.{u}) ⟶ (sepPseudoF'.{u}) where
  toOplaxTwoTrans := TwoCat.sepAlpha.{u}
  isIso_nat _ := ⟨⟨⟨⟨rfl⟩⟩, rfl, rfl⟩⟩

/-- Pseudonatural transformation `sepPseudoG ⟶ sepPseudoG'` in `TwoCatPseudo.{u}` whose
arrow-component at `step` is the unique $2$-isomorphism `p ≅ q`. -/
def sepPseudoBeta : (sepPseudoG.{u}) ⟶ (sepPseudoG'.{u}) where
  app b := ⟨.id b.toBool.down⟩
  nat _ := ⟨⟨⟩⟩
  nat_id _ := rfl
  nat_comp _ _ := rfl
  nat_naturality _ := rfl
  isIso_nat _ := ⟨⟨⟨⟨⟩⟩, rfl, rfl⟩⟩

/-- In `TwoCatPseudo.{u}`, the two horizontal whiskering orders of `sepPseudoAlpha` and
`sepPseudoBeta` fail to coincide strictly because `p ≠ q` in `walkIsoTwoCat`. -/
theorem not_strict_whisker_exchange_twoCatPseudo :
    ((sepPseudoAlpha.{u} ▷₂ sepPseudoG.{u}) ≫ (sepPseudoF'.{u} ◁₂ sepPseudoBeta.{u})) ≠
      ((sepPseudoF.{u} ◁₂ sepPseudoBeta.{u}) ≫ (sepPseudoAlpha.{u} ▷₂ sepPseudoG'.{u})) := by
  intro h
  have happ := congrArg (fun γ : (sepPseudoF.{u} ≫ sepPseudoG.{u}) ⟶
    (sepPseudoF'.{u} ≫ sepPseudoG'.{u}) => (γ.app ⟨⟨⟩⟩).down) h
  change TwoCat.WalkCell1.p = TwoCat.WalkCell1.q at happ
  cases happ

/-- `TwoCatPseudo.{u}` equipped with `instSesquicategoryTwoCatPseudo` admits no `TwoCategory`
structure extending its sesquicategory structure. -/
theorem not_twoCategory_twoCatPseudo :
    ¬ ∃ (h : TwoCategory.{u, u} TwoCatPseudo.{u}),
      h.toSesquicategory = instSesquicategoryTwoCatPseudo.{u} := by
  rintro ⟨h, hh⟩
  have hex := @TwoCategory.whisker_exchange TwoCatPseudo.{u} h
  let P : Sesquicategory.{u, u} TwoCatPseudo.{u} → Prop := fun s =>
    ∀ {A B D : TwoCatPseudo.{u}}
      {f f' : @Quiver.Hom TwoCatPseudo.{u} s.toQuiver A B}
      {g g' : @Quiver.Hom TwoCatPseudo.{u} s.toQuiver B D}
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
  exact not_strict_whisker_exchange_twoCatPseudo
    (hP (sepPseudoAlpha.{u}) (sepPseudoBeta.{u}))

/-- `TwoCatPseudo.{u}` equipped with `instOplaxGrayCategoryTwoCatPseudo` is not a
`StrictThreeCategory`: although every interchanger is vertically invertible, horizontal
whiskering of pseudonatural transformations fails to commute on the nose. -/
theorem not_strictThreeCategory_twoCatPseudo :
    ¬ ∃ (h : StrictThreeCategory.{u, u, u} TwoCatPseudo.{u}),
      h.toOplaxGrayCategory = instOplaxGrayCategoryTwoCatPseudo.{u} := by
  rintro ⟨h, hh⟩
  refine not_twoCategory_twoCatPseudo ⟨@StrictThreeCategory.toTwoCategory _ h, ?_⟩
  change h.toOplaxGrayCategory.toSesquicategory = instSesquicategoryTwoCatPseudo.{u}
  rw [hh]
  rfl

end SeparationWitness

end TwoCatPseudo

end CategoryTheory
