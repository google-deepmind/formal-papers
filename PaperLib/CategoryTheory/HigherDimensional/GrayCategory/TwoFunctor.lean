module

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory
public import PaperLib.CategoryTheory.OmegaCategory.StrictBicat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Strict $2$-Functors and the Category of Small $2$-Categories

Formalizes strict $2$-functors (`CategoryTheory.TwoFunctor`) and the bundled category of small
strict $2$-categories (`CategoryTheory.TwoCat`):

1. **Strict $2$-functors (`TwoFunctor`)**: strict homomorphisms between `TwoCategory` types
   preserving $1$-cell identities and compositions on the nose, with extensionality (`ext`),
   horizontal composition/unit preservation (`map_hComp₂`, `map_hId₂`), and round-trip bridges to
   Mathlib's `StrictPseudofunctor` and `OplaxFunctor`.
2. **Bundled `TwoCat.{u}` and universe-lifted `TwoCategory.ULiftHom₂`**: small $2$-categories in
   `Type u` with strict $2$-functors as morphisms (`instCategoryTwoCat` with `rfl` unit and
   associativity laws), terminal $2$-category `TwoCat.terminal`, `StrictBicat` bridges,
   `TwoCat.cat0`, and `[Nontrivial TwoCat.{u}]`.

## Main declarations

- `CategoryTheory.TwoFunctor`, `CategoryTheory.TwoFunctor.id`, `CategoryTheory.TwoFunctor.comp`,
  `CategoryTheory.TwoFunctor.ext`, `CategoryTheory.TwoFunctor.map_hComp₂`,
  `CategoryTheory.TwoFunctor.map_hId₂`, `CategoryTheory.TwoFunctor.toStrictPseudofunctor`,
  `CategoryTheory.TwoFunctor.ofStrictPseudofunctor`.
- `CategoryTheory.TwoCat`, `CategoryTheory.TwoCat.of`, `CategoryTheory.TwoCat.terminal`,
  `CategoryTheory.TwoCat.terminalFunctor`, `CategoryTheory.TwoCat.toStrictBicat`,
  `CategoryTheory.TwoCat.ofStrictBicat`, `CategoryTheory.TwoCat.cat0`.

## References

* Edward Morehouse, *$2$-Categories from a Gray Perspective*, arXiv:2203.08783 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory TwoCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

/-! ## Strict 2-functors -/

/-- A **strict $2$-functor** between $2$-categories `C` and `D` maps $0$-cells, $1$-cells, and
$2$-cells while preserving $1$-cell identities and compositions strictly (`=`) and preserving
vertical $2$-cell structure and $1$-cell whiskerings modulo `eqToHom` along `map_comp`. -/
structure TwoFunctor (C : Type u₁) [TwoCategory.{w₁, v₁} C]
    (D : Type u₂) [TwoCategory.{w₂, v₂} D] where
  /-- Action on $0$-cells. -/
  obj : C → D
  /-- Action on $1$-cells. -/
  map {A B : C} : (A ⟶ B) → (obj A ⟶ obj B)
  /-- Action on $2$-cells. -/
  map₂ {A B : C} {f g : A ⟶ B} : (f ⟶ g) → (map f ⟶ map g)
  /-- Strict preservation of identity $1$-cells. -/
  map_id (A : C) : map (𝟙 A) = 𝟙 (obj A) := by cat_disch
  /-- Strict preservation of $1$-cell composition. -/
  map_comp {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    map (f ≫ g) = map f ≫ map g := by cat_disch
  /-- Preservation of vertical identity $2$-cells. -/
  map₂_id {A B : C} (f : A ⟶ B) : map₂ (𝟙 f) = 𝟙 (map f) := by cat_disch
  /-- Preservation of vertical $2$-cell composition. -/
  map₂_comp {A B : C} {f g h : A ⟶ B} (α : f ⟶ g) (β : g ⟶ h) :
    map₂ (α ≫ β) = map₂ α ≫ map₂ β := by cat_disch
  /-- Compatibility with left whiskering modulo `map_comp`. -/
  map₂_whiskerLeft {A B E : C} (f : A ⟶ B) {g g' : B ⟶ E} (β : g ⟶ g') :
    map₂ (f ◁₂ β) =
      eqToHom (map_comp f g) ≫ (map f ◁₂ map₂ β) ≫ eqToHom (map_comp f g').symm := by cat_disch
  /-- Compatibility with right whiskering modulo `map_comp`. -/
  map₂_whiskerRight {A B E : C} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ E) :
    map₂ (α ▷₂ g) =
      eqToHom (map_comp f g) ≫ (map₂ α ▷₂ map g) ≫ eqToHom (map_comp f' g).symm := by cat_disch

namespace TwoFunctor

attribute [simp] map₂_id map₂_comp
attribute [reassoc] map₂_comp

section BasicAPI

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]

/-- Extensionality for `TwoFunctor`s from object equality and heterogeneous equality on $1$- and
$2$-cells. -/
lemma ext {F G : TwoFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {A B : C} (f : A ⟶ B), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {A B : C} {f g : A ⟶ B} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  cases F with | mk Fobj Fmap Fmap₂ _ _ _ _ _ _ =>
  cases G with | mk Gobj Gmap Gmap₂ _ _ _ _ _ _ =>
  dsimp at hobj hmap hmap₂; subst hobj
  have hm : @Fmap = @Gmap := by funext A B f; exact eq_of_heq (hmap f)
  subst hm
  have hm₂ : @Fmap₂ = @Gmap₂ := by funext A B f g α; exact eq_of_heq (hmap₂ α)
  subst hm₂; rfl

/-- Strict $2$-functors preserve `eqToHom` $2$-cells. -/
@[simp]
lemma map₂_eqToHom (F : TwoFunctor C D) {A B : C} {f g : A ⟶ B} (h : f = g) :
    F.map₂ (eqToHom h) = eqToHom (congrArg F.map h) := by cases h; simp

/-- Induced functor on hom-categories `(A ⟶ B) ⥤ (F.obj A ⟶ F.obj B)`. -/
@[simps]
def mapFunctor (F : TwoFunctor C D) (A B : C) : (A ⟶ B) ⥤ (F.obj A ⟶ F.obj B) where
  obj := F.map
  map := F.map₂

/-- Strict $2$-functors preserve horizontal composition `·₂` of $2$-cells modulo `map_comp`. -/
lemma map_hComp₂ (F : TwoFunctor C D) {A B E' : C} {f f' : A ⟶ B} {g g' : B ⟶ E'}
    (α : f ⟶ f') (β : g ⟶ g') :
    F.map₂ (α ·₂ β) =
      eqToHom (F.map_comp f g) ≫ (F.map₂ α ·₂ F.map₂ β) ≫
        eqToHom (F.map_comp f' g').symm := by
  rw [TwoCategory.hComp₂_def, F.map₂_comp, F.map₂_whiskerRight, F.map₂_whiskerLeft]
  simp only [TwoCategory.hComp₂_def, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Strict $2$-functors preserve horizontal unit $2$-cells `TwoCategory.hId₂` modulo
`map_comp` and `map_id`. -/
lemma map_hId₂ (F : TwoFunctor C D) (A : C) :
    F.map₂ (TwoCategory.hId₂ A) =
      eqToHom (by rw [F.map_comp, F.map_id]) ≫ TwoCategory.hId₂ (F.obj A) ≫
        eqToHom (by rw [F.map_comp, F.map_id]) := by
  change F.map₂ (𝟙 (𝟙 A ≫ 𝟙 A)) = _
  simp

variable (C) in
/-- Identity strict $2$-functor, defined directly so composition is definitionally unital. -/
def id : TwoFunctor C C where
  obj := fun A => A
  map := fun f => f
  map₂ := fun α => α

@[simp, grind =] lemma id_obj (A : C) : (id C).obj A = A := rfl

@[simp, grind =] lemma id_map {A B : C} (f : A ⟶ B) : (id C).map f = f := rfl

@[simp, grind =] lemma id_map₂ {A B : C} {f g : A ⟶ B} (α : f ⟶ g) : (id C).map₂ α = α := rfl

/-- Composition of strict $2$-functors, defined directly by function composition so identity and
associativity laws hold definitionally (`rfl`). -/
def comp (F : TwoFunctor C D) (G : TwoFunctor D E) : TwoFunctor C E where
  obj := fun A => G.obj (F.obj A)
  map := fun f => G.map (F.map f)
  map₂ := fun α => G.map₂ (F.map₂ α)
  map_id := fun A => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]
  map₂_id := fun f => by rw [F.map₂_id, G.map₂_id]
  map₂_comp := fun α β => by rw [F.map₂_comp, G.map₂_comp]
  map₂_whiskerLeft := @fun A B E' f g g' β => by
    rw [F.map₂_whiskerLeft, G.map₂_comp, G.map₂_comp, G.map₂_whiskerLeft,
      map₂_eqToHom, map₂_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  map₂_whiskerRight := @fun A B E' f f' α g => by
    rw [F.map₂_whiskerRight, G.map₂_comp, G.map₂_comp, G.map₂_whiskerRight,
      map₂_eqToHom, map₂_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

@[simp, grind =] lemma comp_obj (F : TwoFunctor C D) (G : TwoFunctor D E) (A : C) :
    (F.comp G).obj A = G.obj (F.obj A) := rfl

@[simp, grind =] lemma comp_map (F : TwoFunctor C D) (G : TwoFunctor D E) {A B : C} (f : A ⟶ B) :
    (F.comp G).map f = G.map (F.map f) := rfl

@[simp, grind =] lemma comp_map₂ (F : TwoFunctor C D) (G : TwoFunctor D E)
    {A B : C} {f g : A ⟶ B} (α : f ⟶ g) : (F.comp G).map₂ α = G.map₂ (F.map₂ α) := rfl

lemma id_comp (F : TwoFunctor C D) : (id C).comp F = F := rfl

lemma comp_id (F : TwoFunctor C D) : F.comp (id D) = F := rfl

lemma comp_assoc {K : Type*} [TwoCategory K]
    (F : TwoFunctor C D) (G : TwoFunctor D E) (H : TwoFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end BasicAPI

section StrictPseudofunctorBridge

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Convert a `TwoFunctor` into a Mathlib `StrictPseudofunctor` on `TwoCategory.toBicategory`. -/
def toStrictPseudofunctor (F : TwoFunctor C D) :
    @StrictPseudofunctor C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D) :=
  StrictPseudofunctor.mk''
    { obj := F.obj, map := F.map, map₂ := F.map₂, map_id := F.map_id, map_comp := F.map_comp,
      map₂_id := F.map₂_id, map₂_comp := F.map₂_comp,
      map₂_whisker_left := @fun _ _ _ f _ _ η => F.map₂_whiskerLeft f η,
      map₂_whisker_right := @fun _ _ _ _ _ η g => F.map₂_whiskerRight η g }

/-- Convert a Mathlib `StrictPseudofunctor` on `TwoCategory.toBicategory` into a `TwoFunctor`. -/
def ofStrictPseudofunctor
    (G : @StrictPseudofunctor C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)) :
    TwoFunctor C D where
  obj := G.obj
  map := G.map
  map₂ := G.map₂
  map_id := G.map_id
  map_comp := G.map_comp
  map₂_id := G.map₂_id
  map₂_comp := G.map₂_comp
  map₂_whiskerLeft := @fun _ _ _ f _ _ β => by
    have h := G.map₂_whisker_left f β
    rw [G.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso] at h
    exact h
  map₂_whiskerRight := @fun _ _ _ _ _ α g => by
    have h := G.map₂_whisker_right α g
    rw [G.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso] at h
    exact h

@[simp] lemma ofStrictPseudofunctor_toStrictPseudofunctor (F : TwoFunctor C D) :
    ofStrictPseudofunctor F.toStrictPseudofunctor = F := rfl

@[simp]
lemma toStrictPseudofunctor_ofStrictPseudofunctor
    (G : @StrictPseudofunctor C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D)) :
    (ofStrictPseudofunctor G).toStrictPseudofunctor = G := by
  cases G with | mk Gsu Gmc Gmceq =>
  cases Gsu with | mk Gps Gmid Gmideq =>
  cases Gps with | mk Gpl Gmid' Gmc' _ _ _ _ _ =>
  cases Gpl with | mk Gps' _ _ =>
  cases Gps' with | mk Gpf Gmap₂ =>
  cases Gpf with | mk Gobj Gmap =>
  dsimp [ofStrictPseudofunctor, toStrictPseudofunctor, StrictPseudofunctor.mk'']
  congr 3
  · funext x; exact (Gmideq x).symm
  · funext x y z f g; exact (Gmceq f g).symm

/-- Underlying `OplaxFunctor` on `TwoCategory.toBicategory` associated with a strict $2$-functor. -/
def toOplaxFunctor (F : TwoFunctor C D) :
    @OplaxFunctor C (TwoCategory.toBicategory C) D (TwoCategory.toBicategory D) :=
  F.toStrictPseudofunctor.toPseudofunctor.toOplax

@[simp] lemma toOplaxFunctor_obj (F : TwoFunctor C D) (A : C) :
    F.toOplaxFunctor.obj A = F.obj A := rfl

@[simp] lemma toOplaxFunctor_map (F : TwoFunctor C D) {A B : C} (f : A ⟶ B) :
    F.toOplaxFunctor.map f = F.map f := rfl

@[simp] lemma toOplaxFunctor_map₂ (F : TwoFunctor C D) {A B : C} {f g : A ⟶ B} (α : f ⟶ g) :
    F.toOplaxFunctor.map₂ α = F.map₂ α := rfl

@[simp] lemma toOplaxFunctor_mapId (F : TwoFunctor C D) (A : C) :
    F.toOplaxFunctor.mapId A = eqToHom (F.map_id A) := rfl

@[simp] lemma toOplaxFunctor_mapComp (F : TwoFunctor C D) {A B E' : C} (f : A ⟶ B) (g : B ⟶ E') :
    F.toOplaxFunctor.mapComp f g = eqToHom (F.map_comp f g) := rfl

end StrictPseudofunctorBridge

end TwoFunctor

/-! ## Bundled small 2-categories -/

/-- Bundled small strict $2$-category whose $0$-cells, $1$-cells, and $2$-cells live in `Type u`. -/
structure TwoCat : Type (u + 1) where
  /-- Underlying $0$-cell carrier type. -/
  Carrier : Type u
  /-- Underlying `TwoCategory` structure on `Carrier`. -/
  [instTwoCategory : TwoCategory.{u, u} Carrier]

namespace TwoCat

attribute [instance] instTwoCategory

@[simp] lemma mk_carrier (C : Type u) [hc : TwoCategory.{u, u} C] :
    (@TwoCat.mk C hc).Carrier = C := rfl

instance instCoeSort : CoeSort TwoCat.{u} (Type u) := ⟨TwoCat.Carrier⟩

/-- Construct a bundled `TwoCat` from a type equipped with a `TwoCategory.{u, u}` instance. -/
def of (C : Type u) [TwoCategory.{u, u} C] : TwoCat.{u} := ⟨C⟩

lemma of_def (C : Type u) [TwoCategory.{u, u} C] : of C = ⟨C⟩ := rfl

@[simp, grind =] lemma of_carrier (C : Type u) [TwoCategory.{u, u} C] : (of C).Carrier = C := rfl

/-- Non-global `TwoCategory` instance on `ULift.{u} PUnit.{1}` used by `TwoCat.terminal`. -/
@[instance_reducible]
def terminalTwoCategory : TwoCategory.{u, u} (ULift.{u} PUnit.{1}) where
  Hom _ _ := ULift.{u} PUnit.{1}
  id _ := ⟨⟨⟩⟩
  comp _ _ := ⟨⟨⟩⟩
  homCategory _ _ :=
    { Hom := fun _ _ => ULift.{u} PUnit.{1}, id := fun _ => ⟨⟨⟩⟩, comp := fun _ _ => ⟨⟨⟩⟩ }
  whiskerLeft := @fun _ _ _ _ _ _ _ => ⟨⟨⟩⟩
  whiskerRight := @fun _ _ _ _ _ _ _ => ⟨⟨⟩⟩
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _

/-- Terminal small $2$-category on `ULift.{u} PUnit.{1}`. -/
def terminal : TwoCat.{u} := @TwoCat.mk (ULift.{u} PUnit.{1}) terminalTwoCategory

@[simp] lemma terminal_carrier : (terminal.{u}).Carrier = ULift.{u} PUnit.{1} := rfl

/-- Convert a `TwoCat` into a bundled `StrictBicat` via `TwoCategory.toBicategory`. -/
@[instance_reducible]
def toStrictBicat (C : TwoCat.{u}) : StrictBicat.{u} :=
  @StrictBicat.of C.Carrier (@TwoCategory.toBicategory C.Carrier C.instTwoCategory)
    (@TwoCategory.instStrictToBicategory C.Carrier C.instTwoCategory)

/-- Convert a bundled `StrictBicat` into a `TwoCat` via `TwoCategory.ofStrictBicategory`. -/
def ofStrictBicat (B : StrictBicat.{u}) : TwoCat.{u} :=
  @TwoCat.of B.Carrier (@TwoCategory.ofStrictBicategory B.Carrier B.instBicategory B.instStrict)

@[simp] lemma toStrictBicat_carrier (C : TwoCat.{u}) :
    (toStrictBicat C).Carrier = C.Carrier := rfl

@[simp] lemma ofStrictBicat_carrier (B : StrictBicat.{u}) :
    (ofStrictBicat B).Carrier = B.Carrier := rfl

end TwoCat

namespace TwoCategory

/-- Thin universe-lifting alias for a `TwoCategory` lifting $1$- and $2$-cells without
colliding with `C`'s instances. -/
def ULiftHom₂.{w', v', u'} (C : Type u') : Type u' :=
  let _ := ULift.{w'} C; let _ := ULift.{v'} C; C

namespace ULiftHom₂

/-- Forget `ULiftHom₂`. -/
def down {C : Type u₁} (A : ULiftHom₂.{w₁, v₁} C) : C := A

/-- Lift into `ULiftHom₂`. -/
def up {C : Type u₁} (A : C) : ULiftHom₂.{w₁, v₁} C := A

/-- Universe-lifted $1$-cell category structure on `ULiftHom₂ C`. -/
@[instance_reducible]
def instCategory.{w', v', v, u'} (C : Type u') [Category.{v} C] :
    Category.{max v' v} (ULiftHom₂.{w', v'} C) where
  Hom A B := ULift.{v'} (A.down ⟶ B.down)
  id A := ⟨𝟙 A.down⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := congrArg ULift.up (Category.id_comp f.down)
  comp_id f := congrArg ULift.up (Category.comp_id f.down)
  assoc f g h := congrArg ULift.up (Category.assoc f.down g.down h.down)

/-- Universe-lifted vertical $2$-cell hom-category structure on `ULiftHom₂ C`. -/
@[instance_reducible]
def instHomCategory.{w', v', w, v, u'} (C : Type u') [TwoCategory.{w, v} C]
    (A B : ULiftHom₂.{w', v'} C) :
    Category.{max w' w} (@Quiver.Hom _ (@CategoryStruct.toQuiver _
      (@Category.toCategoryStruct _ (instCategory.{w', v', v, u'} C))) A B) where
  Hom f g := ULift.{w'} (f.down ⟶ g.down)
  id f := ⟨𝟙 f.down⟩
  comp α β := ⟨α.down ≫ β.down⟩
  id_comp α := congrArg ULift.up (Category.id_comp α.down)
  comp_id α := congrArg ULift.up (Category.comp_id α.down)
  assoc α β γ := congrArg ULift.up (Category.assoc α.down β.down γ.down)

attribute [local instance] instCategory instHomCategory

private lemma id_hom_down {C : Type u₁} [Category.{v₁} C]
    {A : ULiftHom₂.{w₂, v₂} C} : ULift.down (𝟙 A) = 𝟙 A.down := rfl

private lemma comp_hom_down₁ {C : Type u₁} [Category.{v₁} C]
    {A B E : ULiftHom₂.{w₂, v₂} C} (f : A ⟶ B) (g : B ⟶ E) :
    ULift.down (f ≫ g) = f.down ≫ g.down := rfl

private lemma eqToHom_hom_down {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {A B : ULiftHom₂.{w₂, v₂} C} {f g : A ⟶ B} (h : f = g) :
    (eqToHom h).down = eqToHom (congrArg ULift.down h) := by cases h; rfl

private lemma comp_hom_down {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {A B : ULiftHom₂.{w₂, v₂} C} {f g k : A ⟶ B} (α : f ⟶ g) (β : g ⟶ k) :
    (α ≫ β).down = α.down ≫ β.down := rfl

/-- Lifted `TwoCategory` structure on `ULiftHom₂.{w', v'} C`. -/
@[instance_reducible]
def instTwoCategory.{w', v', w, v, u'} (C : Type u') [TwoCategory.{w, v} C] :
    TwoCategory.{max w' w, max v' v} (ULiftHom₂.{w', v'} C) where
  toCategory := instCategory C
  homCategory A B := instHomCategory C A B
  whiskerLeft := @fun _ _ _ f _ _ β => ⟨f.down ◁₂ β.down⟩
  whiskerRight := @fun _ _ _ _ _ α g => ⟨α.down ▷₂ g.down⟩
  whiskerLeft_id := @fun _ _ _ f g =>
    congrArg ULift.up (Sesquicategory.whiskerLeft_id f.down g.down)
  whiskerLeft_comp := @fun _ _ _ f _ _ _ β γ =>
    congrArg ULift.up (Sesquicategory.whiskerLeft_comp f.down β.down γ.down)
  id_whiskerRight := @fun _ _ _ f g =>
    congrArg ULift.up (Sesquicategory.id_whiskerRight f.down g.down)
  comp_whiskerRight := @fun _ _ _ _ _ _ α β g =>
    congrArg ULift.up (Sesquicategory.comp_whiskerRight α.down β.down g.down)
  id_whiskerLeft := @fun _ _ _ _ α => by
    apply ULift.ext; simp [comp_hom_down, eqToHom_hom_down, id_hom_down]
  whiskerRight_id := @fun _ _ _ _ α => by
    apply ULift.ext; simp [comp_hom_down, eqToHom_hom_down, id_hom_down]
  comp_whiskerLeft := @fun _ _ _ _ f g _ _ γ => by
    apply ULift.ext; simp [comp_hom_down, eqToHom_hom_down, comp_hom_down₁]
  whiskerRight_comp := @fun _ _ _ _ _ _ α g h => by
    apply ULift.ext; simp [comp_hom_down, eqToHom_hom_down, comp_hom_down₁]
  whisker_assoc := @fun _ _ _ _ f _ _ β h => by
    apply ULift.ext; simp [comp_hom_down, eqToHom_hom_down]
  whisker_exchange := @fun _ _ _ _ _ _ _ α β =>
    congrArg ULift.up (TwoCategory.whisker_exchange α.down β.down)

attribute [instance] instTwoCategory

end ULiftHom₂

end TwoCategory

namespace TwoCat

/-- The small $2$-category `Cat.{0, 0}` as an object of `TwoCat.{1}` via `TwoCategory.cat`. -/
def cat0 : TwoCat.{1} :=
  @TwoCat.of (TwoCategory.ULiftHom₂.{1, 1} Cat.{0, 0})
    (@TwoCategory.ULiftHom₂.instTwoCategory.{1, 1, 0, 0, 1} Cat.{0, 0} TwoCategory.cat.{0, 0})

/-- Category structure on `TwoCat.{u}` with strict $2$-functors `TwoFunctor` as morphisms.
Identity and associativity laws hold definitionally (`rfl`). -/
instance instCategoryTwoCat : Category.{u} TwoCat.{u} where
  Hom C D := TwoFunctor C D
  id C := TwoFunctor.id C
  comp F G := TwoFunctor.comp F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp, grind =] lemma id_obj (C : TwoCat.{u}) (A : C) : (𝟙 C : C ⟶ C).obj A = A := rfl

@[simp, grind =] lemma id_map (C : TwoCat.{u}) {A B : C} (f : A ⟶ B) :
    (𝟙 C : C ⟶ C).map f = f := rfl

@[simp, grind =] lemma id_map₂ (C : TwoCat.{u}) {A B : C} {f g : A ⟶ B} (α : f ⟶ g) :
    (𝟙 C : C ⟶ C).map₂ α = α := rfl

@[simp, grind =] lemma comp_obj {C D E : TwoCat.{u}} (F : C ⟶ D) (G : D ⟶ E) (A : C) :
    (F ≫ G).obj A = G.obj (F.obj A) := rfl

@[simp, grind =] lemma comp_map {C D E : TwoCat.{u}} (F : C ⟶ D) (G : D ⟶ E) {A B : C}
    (f : A ⟶ B) : (F ≫ G).map f = G.map (F.map f) := rfl

@[simp, grind =] lemma comp_map₂ {C D E : TwoCat.{u}} (F : C ⟶ D) (G : D ⟶ E)
    {A B : C} {f g : A ⟶ B} (α : f ⟶ g) : (F ≫ G).map₂ α = G.map₂ (F.map₂ α) := rfl

/-- Unique strict $2$-functor from any `C : TwoCat.{u}` to `TwoCat.terminal`. -/
def terminalFunctor (C : TwoCat.{u}) : C ⟶ TwoCat.terminal where
  obj _ := ⟨⟨⟩⟩
  map _ := ⟨⟨⟩⟩
  map₂ _ := ⟨⟨⟩⟩

/-- Any strict $2$-functor into `TwoCat.terminal` equals `terminalFunctor`. -/
lemma hom_terminal_unique {C : TwoCat.{u}} (F : C ⟶ TwoCat.terminal) :
    F = terminalFunctor C :=
  TwoFunctor.ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Universe-polymorphic nontriviality of `TwoCat.{u}`. -/
instance instNontrivial : Nontrivial TwoCat.{u} := by
  let twoObj : TwoCat.{u} :=
    ofStrictBicat (StrictBicat.of (LocallyDiscrete (Discrete (ULift.{u} Bool))))
  refine ⟨terminal.{u}, twoObj, fun h => ?_⟩
  have hT : ULift.{u} PUnit.{1} = LocallyDiscrete (Discrete (ULift.{u} Bool)) :=
    congrArg TwoCat.Carrier h
  let _ : Subsingleton (LocallyDiscrete (Discrete (ULift.{u} Bool))) :=
    hT ▸ (inferInstance : Subsingleton (ULift.{u} PUnit.{1}))
  have heq : (⟨⟨⟨true⟩⟩⟩ : LocallyDiscrete (Discrete (ULift.{u} Bool))) = ⟨⟨⟨false⟩⟩⟩ :=
    Subsingleton.elim _ _
  exact Bool.noConfusion (congrArg (fun x => x.as.as.down) heq)

end TwoCat

end CategoryTheory
