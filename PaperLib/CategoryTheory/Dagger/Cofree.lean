module

public import PaperLib.CategoryTheory.Dagger.DaggerCat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Cofree Dagger Categories and the Forgetful–Cofree Adjunction

This module constructs the cofree dagger category `CategoryTheory.CofreeDagger B` over an
arbitrary category `B`, equips its hom-sets with the canonical rectangular-band operation
`CofreeDagger.homMul`, establishes the universal property of `CofreeDagger.lift` with respect to
the forgetful projection `CofreeDagger.proj`, lifts the construction to a functor
`Cat.cofreeDagger : Cat.{v, u} ⥤ DaggerCat.{v, u}`, proves the adjunction
`DaggerCat.forgetToCatAdjCofree : DaggerCat.forgetToCat.{v, u} ⊣ Cat.cofreeDagger.{v, u}` and
its induced monad `DaggerCat.cofreeMonad`, and records concrete separating witnesses over `Fin 2`
and `SingleObj (Multiplicative ℤ)`.

## Main declarations

- `CategoryTheory.CofreeDagger`, `CategoryTheory.CofreeDagger.equiv`,
  `CategoryTheory.CofreeDagger.Hom`, `CategoryTheory.CofreeDagger.category`,
  `CategoryTheory.CofreeDagger.daggerCategory`, `CategoryTheory.CofreeDagger.homEquiv`,
  `CategoryTheory.CofreeDagger.homMul`.
- `CategoryTheory.CofreeDagger.proj`, `CategoryTheory.CofreeDagger.lift`,
  `CategoryTheory.CofreeDagger.lift_spec`, `CategoryTheory.CofreeDagger.lift_unique`,
  `CategoryTheory.CofreeDagger.map`, `CategoryTheory.CofreeDagger.map_comp_proj`,
  `CategoryTheory.CofreeDagger.map_eq_lift`, `CategoryTheory.CofreeDagger.lift_comp_map`.
- `CategoryTheory.Cat.cofreeDagger`, `CategoryTheory.DaggerCat.forgetToCatAdjCofree`,
  `CategoryTheory.DaggerCat.cofreeMonad`.
- `CategoryTheory.CofreeDagger.finTwo_hom_isEmpty`,
  `CategoryTheory.CofreeDagger.not_full_proj_finTwo`,
  `CategoryTheory.CofreeDagger.homMul_not_comm_singleObjInt`,
  `CategoryTheory.CofreeDagger.homMul_no_leftZero_singleObjInt`,
  `CategoryTheory.CofreeDagger.homMul_no_rightZero_singleObjInt`.

## References

* Jean-Simon Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, arXiv:2609.14285 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open scoped CategoryTheory.DaggerCategory

/-! ### 1. The Cofree Dagger Category Carrier -/

/-- The cofree dagger category on a category `B`: objects are objects of `B`, and morphisms from
`X` to `Y` are pairs `(f : X.as ⟶ Y.as, g : Y.as ⟶ X.as)` of forward and backward morphisms in `B`.
-/
@[ext]
structure CofreeDagger (B : Type u) : Type u where
  mk ::
  /-- The underlying object in `B`. -/
  as : B

namespace CofreeDagger

instance instInhabited {B : Type u} [Inhabited B] : Inhabited (CofreeDagger B) :=
  ⟨⟨default⟩⟩

instance instNonempty {B : Type u} [Nonempty B] : Nonempty (CofreeDagger B) :=
  ‹Nonempty B›.map mk

/-- Canonical bijection between `CofreeDagger B` and its underlying type `B`. -/
def equiv (B : Type u) : CofreeDagger B ≃ B where
  toFun := CofreeDagger.as
  invFun := CofreeDagger.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `CofreeDagger.equiv`. -/
theorem equiv_def (B : Type u) :
    equiv B = ⟨CofreeDagger.as, CofreeDagger.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Forward evaluation of `CofreeDagger.equiv`. -/
@[simp, grind =]
theorem equiv_apply {B : Type u} (X : CofreeDagger B) : equiv B X = X.as := by rfl

/-- Inverse evaluation of `CofreeDagger.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply {B : Type u} (x : B) : (equiv B).symm x = ⟨x⟩ := by rfl

/-! ### 2. Morphisms, Category and Dagger Structure, and Rectangular-Band Product -/

/-- Morphisms from `X` to `Y` in `CofreeDagger B` consist of a forward morphism `fst : X.as ⟶ Y.as`
and a backward morphism `snd : Y.as ⟶ X.as` in `B`. -/
@[ext]
structure Hom {B : Type u} [Category.{v} B] (X Y : CofreeDagger B) : Type v where
  /-- The forward component in `B`. -/
  fst : X.as ⟶ Y.as
  /-- The backward component in `B`. -/
  snd : Y.as ⟶ X.as

section CategoryStructure

variable {B : Type u} [Category.{v} B]

/-- Category structure on `CofreeDagger B` with identity `(𝟙 X.as, 𝟙 X.as)` and composition
`(p.fst ≫ q.fst, q.snd ≫ p.snd)`. -/
instance category : Category.{v} (CofreeDagger B) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.as, 𝟙 X.as⟩
  comp p q := ⟨p.fst ≫ q.fst, q.snd ≫ p.snd⟩
  id_comp p := by cases p; simp
  comp_id p := by cases p; simp
  assoc p q r := by cases p; cases q; cases r; simp

/-- Dagger category structure on `CofreeDagger B` given by component swap `⟨p.snd, p.fst⟩`. -/
instance daggerCategory : DaggerCategory.{v} (CofreeDagger B) where
  dagger p := ⟨p.snd, p.fst⟩
  dagger_id _ := rfl
  dagger_comp _ _ := rfl
  dagger_dagger _ := rfl

/-- Two morphisms in `CofreeDagger B` are equal if their forward and backward components agree. -/
@[ext]
theorem hom_ext {X Y : CofreeDagger B} {p q : X ⟶ Y}
    (hfst : p.fst = q.fst) (hsnd : p.snd = q.snd) : p = q :=
  Hom.ext hfst hsnd

/-- Forward component of the identity morphism in `CofreeDagger B`. -/
@[simp, grind =]
theorem id_fst (X : CofreeDagger B) : (𝟙 X : X ⟶ X).fst = 𝟙 X.as := by rfl

/-- Backward component of the identity morphism in `CofreeDagger B`. -/
@[simp, grind =]
theorem id_snd (X : CofreeDagger B) : (𝟙 X : X ⟶ X).snd = 𝟙 X.as := by rfl

/-- Forward component of morphism composition in `CofreeDagger B`. -/
@[simp, grind =]
theorem comp_fst {X Y Z : CofreeDagger B} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (p ≫ q).fst = p.fst ≫ q.fst := by rfl

/-- Backward component of morphism composition in `CofreeDagger B`. -/
@[simp, grind =]
theorem comp_snd {X Y Z : CofreeDagger B} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (p ≫ q).snd = q.snd ≫ p.snd := by rfl

/-- Forward component of `p†` in `CofreeDagger B`. -/
@[simp, grind =]
theorem dagger_fst {X Y : CofreeDagger B} (p : X ⟶ Y) : (p†).fst = p.snd := by rfl

/-- Backward component of `p†` in `CofreeDagger B`. -/
@[simp, grind =]
theorem dagger_snd {X Y : CofreeDagger B} (p : X ⟶ Y) : (p†).snd = p.fst := by rfl

/-- Forward component of `eqToHom h` in `CofreeDagger B`. -/
@[simp, grind =]
theorem eqToHom_fst {X Y : CofreeDagger B} (h : X = Y) :
    (eqToHom h).fst = eqToHom (congrArg as h) := by
  cases h
  rfl

/-- Backward component of `eqToHom h` in `CofreeDagger B`. -/
@[simp, grind =]
theorem eqToHom_snd {X Y : CofreeDagger B} (h : X = Y) :
    (eqToHom h).snd = eqToHom (congrArg as h).symm := by
  cases h
  rfl

/-- Canonical bijection between `X ⟶ Y` in `CofreeDagger B` and `(X.as ⟶ Y.as) × (Y.as ⟶ X.as)`.
-/
def homEquiv {X Y : CofreeDagger B} : (X ⟶ Y) ≃ (X.as ⟶ Y.as) × (Y.as ⟶ X.as) where
  toFun p := (p.fst, p.snd)
  invFun fg := ⟨fg.1, fg.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `CofreeDagger.homEquiv`. -/
theorem homEquiv_def {X Y : CofreeDagger B} :
    (homEquiv (X := X) (Y := Y)) =
      ⟨fun p ↦ (p.fst, p.snd), fun fg ↦ ⟨fg.1, fg.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Forward evaluation of `CofreeDagger.homEquiv`. -/
@[simp, grind =]
theorem homEquiv_apply {X Y : CofreeDagger B} (p : X ⟶ Y) :
    homEquiv p = (p.fst, p.snd) := by rfl

/-- Inverse evaluation of `CofreeDagger.homEquiv`. -/
@[simp, grind =]
theorem homEquiv_symm_apply {X Y : CofreeDagger B} (fg : (X.as ⟶ Y.as) × (Y.as ⟶ X.as)) :
    (homEquiv (X := X) (Y := Y)).symm fg = ⟨fg.1, fg.2⟩ := by rfl

/-- Rectangular-band pairing on hom-sets of `CofreeDagger B`, keeping the forward component of `p`
and the backward component of `q`. -/
@[expose]
def homMul {X Y : CofreeDagger B} (p q : X ⟶ Y) : X ⟶ Y :=
  ⟨p.fst, q.snd⟩

/-- Definitional formula for `CofreeDagger.homMul`. -/
theorem homMul_def {X Y : CofreeDagger B} (p q : X ⟶ Y) :
    homMul p q = ⟨p.fst, q.snd⟩ := by rfl

/-- Forward component of `homMul p q`. -/
@[simp, grind =]
theorem homMul_fst {X Y : CofreeDagger B} (p q : X ⟶ Y) :
    (homMul p q).fst = p.fst := by rfl

/-- Backward component of `homMul p q`. -/
@[simp, grind =]
theorem homMul_snd {X Y : CofreeDagger B} (p q : X ⟶ Y) :
    (homMul p q).snd = q.snd := by rfl

/-- Associativity of `homMul`. -/
@[simp, grind =]
theorem homMul_assoc {X Y : CofreeDagger B} (p q r : X ⟶ Y) :
    homMul (homMul p q) r = homMul p (homMul q r) := by
  ext <;> rfl

/-- Idempotency of `homMul`. -/
@[simp, grind =]
theorem homMul_idem {X Y : CofreeDagger B} (p : X ⟶ Y) :
    homMul p p = p := by
  ext <;> rfl

/-- Middle-term absorption for `homMul`. -/
@[simp, grind =]
theorem homMul_middle {X Y : CofreeDagger B} (p q r : X ⟶ Y) :
    homMul p (homMul q r) = homMul p r := by
  ext <;> rfl

/-- Interchange law between categorical composition and `homMul`. -/
@[simp, grind =]
theorem comp_homMul {X Y Z : CofreeDagger B}
    (p₁ p₂ : X ⟶ Y) (q₁ q₂ : Y ⟶ Z) :
    homMul p₁ p₂ ≫ homMul q₁ q₂ = homMul (p₁ ≫ q₁) (p₂ ≫ q₂) := by
  ext <;> rfl

/-- Left-hand distributivity of composition over `homMul`. -/
theorem homMul_comp_left {X Y Z : CofreeDagger B} (p₁ p₂ : X ⟶ Y) (q : Y ⟶ Z) :
    homMul p₁ p₂ ≫ q = homMul (p₁ ≫ q) (p₂ ≫ q) := by
  ext <;> rfl

/-- Right-hand distributivity of composition over `homMul`. -/
theorem comp_homMul_right {X Y Z : CofreeDagger B} (p : X ⟶ Y) (q₁ q₂ : Y ⟶ Z) :
    p ≫ homMul q₁ q₂ = homMul (p ≫ q₁) (p ≫ q₂) := by
  ext <;> rfl

/-- `dagger` anti-distributes over `homMul`. -/
@[simp, grind =]
theorem dagger_homMul {X Y : CofreeDagger B} (p q : X ⟶ Y) :
    (homMul p q)† = homMul q† p† := by
  ext <;> rfl

end CategoryStructure

/-! ### 3. Projection, Universal Lifting, and Functoriality -/

/-- The canonical projection functor `CofreeDagger B ⥤ B`, forgetting the backward morphism. -/
@[expose]
def proj (B : Type u) [Category.{v} B] : CofreeDagger B ⥤ B where
  obj := CofreeDagger.as
  map p := p.fst

/-- Definitional formula for `CofreeDagger.proj`. -/
theorem proj_def (B : Type u) [Category.{v} B] :
    proj B = { obj := CofreeDagger.as, map := fun p ↦ p.fst } := by rfl

/-- Object action of `CofreeDagger.proj`. -/
@[simp, grind =]
theorem proj_obj {B : Type u} [Category.{v} B] (X : CofreeDagger B) :
    (proj B).obj X = X.as := by rfl

/-- Morphism action of `CofreeDagger.proj`. -/
@[simp, grind =]
theorem proj_map {B : Type u} [Category.{v} B] {X Y : CofreeDagger B} (p : X ⟶ Y) :
    (proj B).map p = p.fst := by rfl

section UniversalProperty

variable {C : Type u₁} [DaggerCategory.{v₁} C] {B : Type u₂} [Category.{v₂} B]

/-- Lift a functor `F : C ⥤ B` from a dagger category `C` to a dagger functor
`C ⥤ CofreeDagger B` sending `f` to `(F.map f, F.map f†)`. -/
@[expose]
def lift (F : C ⥤ B) : C ⥤ CofreeDagger B where
  obj X := ⟨F.obj X⟩
  map f := ⟨F.map f, F.map f†⟩
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- Definitional formula for `CofreeDagger.lift`. -/
theorem lift_def (F : C ⥤ B) :
    lift F =
      { obj := fun X ↦ ⟨F.obj X⟩
        map := fun f ↦ ⟨F.map f, F.map f†⟩
        map_id := fun X ↦ by ext <;> simp
        map_comp := fun f g ↦ by ext <;> simp } := by rfl

/-- `CofreeDagger.lift F` is a dagger functor. -/
instance lift_isDagger (F : C ⥤ B) : (lift F).IsDagger where
  map_dagger _ := hom_ext rfl (by simp [lift])

/-- Object action of `CofreeDagger.lift`. -/
@[simp, grind =]
theorem lift_obj (F : C ⥤ B) (X : C) : (lift F).obj X = ⟨F.obj X⟩ := by rfl

/-- Underlying object of `(CofreeDagger.lift F).obj X`. -/
@[grind =]
theorem lift_obj_as (F : C ⥤ B) (X : C) : ((lift F).obj X).as = F.obj X := by rfl

/-- Forward component of `(CofreeDagger.lift F).map f`. -/
@[simp, grind =]
theorem lift_map_fst (F : C ⥤ B) {X Y : C} (f : X ⟶ Y) :
    ((lift F).map f).fst = F.map f := by rfl

/-- Backward component of `(CofreeDagger.lift F).map f`. -/
@[simp, grind =]
theorem lift_map_snd (F : C ⥤ B) {X Y : C} (f : X ⟶ Y) :
    ((lift F).map f).snd = F.map f† := by rfl

/-- Lifting `F : C ⥤ B` and projecting recovers `F` strictly. -/
@[simp]
theorem lift_spec (F : C ⥤ B) : lift F ⋙ proj B = F := by rfl

/-- Universal property of `CofreeDagger.lift`: any dagger functor `G : C ⥤ CofreeDagger B`
satisfying `G ⋙ proj B = F` coincides strictly with `lift F`. -/
theorem lift_unique {F : C ⥤ B} (G : C ⥤ CofreeDagger B) [G.IsDagger]
    (hG : G ⋙ proj B = F) : G = lift F := by
  have hobj : ∀ X : C, G.obj X = (lift F).obj X :=
    fun X ↦ CofreeDagger.ext (Functor.congr_obj hG X)
  refine Functor.hext hobj fun X Y f ↦ ?_
  refine (conj_eqToHom_iff_heq (G.map f) ((lift F).map f) (hobj X) (hobj Y)).1 ?_
  have hfst : (G.map f).fst =
      eqToHom (congrArg as (hobj X)) ≫ F.map f ≫ eqToHom (congrArg as (hobj Y).symm) :=
    Functor.congr_hom hG f
  have hsnd : (G.map f†).fst =
      eqToHom (congrArg as (hobj Y)) ≫ F.map f† ≫ eqToHom (congrArg as (hobj X).symm) :=
    Functor.congr_hom hG f†
  refine hom_ext ?_ ?_
  · rw [hfst, comp_fst, comp_fst, eqToHom_fst, eqToHom_fst, lift_map_fst]
    rfl
  · have hgsnd : (G.map f).snd = (G.map f†).fst := by
      have hdag : (G.map f)† = G.map f† := (Functor.IsDagger.map_dagger (F := G) f).symm
      rw [← dagger_fst (G.map f), hdag]
    rw [hgsnd, hsnd, comp_snd, comp_snd, eqToHom_snd, eqToHom_snd, lift_map_snd]
    exact (Category.assoc _ _ _).symm

end UniversalProperty

section Functoriality

/-- Functorial action of `CofreeDagger` on a functor `F : B₁ ⥤ B₂`. -/
@[expose]
def map {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) : CofreeDagger B₁ ⥤ CofreeDagger B₂ where
  obj X := ⟨F.obj X.as⟩
  map p := ⟨F.map p.fst, F.map p.snd⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- Definitional formula for `CofreeDagger.map`. -/
theorem map_def {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) :
    map F =
      { obj := fun X ↦ ⟨F.obj X.as⟩
        map := fun p ↦ ⟨F.map p.fst, F.map p.snd⟩
        map_id := fun _ ↦ by ext <;> simp
        map_comp := fun _ _ ↦ by ext <;> simp } := by rfl

/-- `CofreeDagger.map F` is always a dagger functor. -/
instance map_isDagger {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) : (map F).IsDagger where
  map_dagger _ := rfl

/-- Object action of `CofreeDagger.map`. -/
@[simp, grind =]
theorem map_obj {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) (X : CofreeDagger B₁) :
    (map F).obj X = ⟨F.obj X.as⟩ := by rfl

/-- Underlying object of `(CofreeDagger.map F).obj X`. -/
@[grind =]
theorem map_obj_as {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) (X : CofreeDagger B₁) :
    ((map F).obj X).as = F.obj X.as := by rfl

/-- Forward component of `(CofreeDagger.map F).map p`. -/
@[simp, grind =]
theorem map_map_fst {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y : CofreeDagger B₁} (p : X ⟶ Y) :
    ((map F).map p).fst = F.map p.fst := by rfl

/-- Backward component of `(CofreeDagger.map F).map p`. -/
@[simp, grind =]
theorem map_map_snd {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y : CofreeDagger B₁} (p : X ⟶ Y) :
    ((map F).map p).snd = F.map p.snd := by rfl

/-- `CofreeDagger.map` sends the identity functor to the identity functor. -/
@[simp]
theorem map_id (B : Type u) [Category.{v} B] :
    map (𝟭 B) = 𝟭 (CofreeDagger B) := by rfl

/-- `CofreeDagger.map` preserves functor composition strictly. -/
@[simp]
theorem map_comp {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    {B₃ : Type u₃} [Category.{v₃} B₃] (F : B₁ ⥤ B₂) (G : B₂ ⥤ B₃) :
    map (F ⋙ G) = map F ⋙ map G := by rfl

/-- Naturality of the projection `proj` with respect to `CofreeDagger.map`. -/
@[simp]
theorem map_comp_proj {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) :
    map F ⋙ proj B₂ = proj B₁ ⋙ F := by rfl

/-- `CofreeDagger.map F` coincides with the universal lift of `proj B₁ ⋙ F`. -/
theorem map_eq_lift {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) :
    map F = lift (proj B₁ ⋙ F) :=
  lift_unique (map F) (map_comp_proj F)

/-- Composition of a universal lift with `CofreeDagger.map` equals lifting the composite functor.
-/
@[simp]
theorem lift_comp_map {C : Type u₁} [DaggerCategory.{v₁} C]
    {B₁ : Type u₂} [Category.{v₂} B₁] {B₂ : Type u₃} [Category.{v₃} B₂]
    (F : C ⥤ B₁) (G : B₁ ⥤ B₂) :
    lift F ⋙ map G = lift (F ⋙ G) := by rfl

end Functoriality

end CofreeDagger

/-! ### 4. The Forgetful–Cofree Adjunction and Induced Monad -/

namespace Cat

/-- The cofree dagger category functor `Cat.{v, u} ⥤ DaggerCat.{v, u}`. -/
@[expose]
def cofreeDagger : Cat.{v, u} ⥤ DaggerCat.{v, u} where
  obj B := DaggerCat.of (CofreeDagger B)
  map F := DaggerCat.homOfFunctor (CofreeDagger.map F.toFunctor)
  map_id B := DaggerCat.ext (CofreeDagger.map_id B)
  map_comp F G := DaggerCat.ext (CofreeDagger.map_comp F.toFunctor G.toFunctor)

/-- Definitional formula for `Cat.cofreeDagger`. -/
theorem cofreeDagger_def :
    cofreeDagger.{v, u} =
      { obj := fun B ↦ DaggerCat.of (CofreeDagger B)
        map := fun F ↦ DaggerCat.homOfFunctor (CofreeDagger.map F.toFunctor)
        map_id := fun B ↦ DaggerCat.ext (CofreeDagger.map_id B)
        map_comp := fun F G ↦ DaggerCat.ext (CofreeDagger.map_comp F.toFunctor G.toFunctor) } := by
  rfl

/-- Object action of `Cat.cofreeDagger`. -/
@[simp, grind =]
theorem cofreeDagger_obj (B : Cat.{v, u}) :
    cofreeDagger.obj B = DaggerCat.of (CofreeDagger B) := by rfl

/-- Underlying functor of `Cat.cofreeDagger.map F`. -/
@[simp, grind =]
theorem cofreeDagger_map_toFunctor {B₁ B₂ : Cat.{v, u}} (F : B₁ ⟶ B₂) :
    (cofreeDagger.map F).toFunctor = CofreeDagger.map F.toFunctor := by rfl

end Cat

namespace DaggerCat

/-- The adjunction `DaggerCat.forgetToCat ⊣ Cat.cofreeDagger` exhibiting `CofreeDagger` as the
cofree dagger category construction. -/
@[expose]
def forgetToCatAdjCofree : DaggerCat.forgetToCat.{v, u} ⊣ Cat.cofreeDagger.{v, u} where
  unit :=
    { app := fun D ↦
        { toFunctor := CofreeDagger.lift (𝟭 D)
          isDagger := CofreeDagger.lift_isDagger (𝟭 D) }
      naturality := fun {C D} F ↦ by
        apply DaggerCat.ext
        have hlhs : F.toFunctor ⋙ CofreeDagger.lift (𝟭 D) =
            CofreeDagger.lift F.toFunctor := by
          refine (CofreeDagger.lift_unique (F.toFunctor ⋙ CofreeDagger.lift (𝟭 D)) ?_)
          calc
            (F.toFunctor ⋙ CofreeDagger.lift (𝟭 D)) ⋙ CofreeDagger.proj D
                = F.toFunctor ⋙ (CofreeDagger.lift (𝟭 D) ⋙ CofreeDagger.proj D) := rfl
            _ = F.toFunctor := by rw [CofreeDagger.lift_spec]; rfl
        have hrhs : CofreeDagger.lift (𝟭 C) ⋙ CofreeDagger.map F.toFunctor =
            CofreeDagger.lift F.toFunctor :=
          CofreeDagger.lift_comp_map (𝟭 C) F.toFunctor
        exact hlhs.trans hrhs.symm }
  counit :=
    { app := fun B ↦ (CofreeDagger.proj B).toCatHom
      naturality := fun {B₁ B₂} F ↦ by
        apply Cat.ext
        exact CofreeDagger.map_comp_proj F.toFunctor }
  left_triangle_components D := by
    apply Cat.ext
    exact CofreeDagger.lift_spec (𝟭 D)
  right_triangle_components B := by
    apply DaggerCat.ext
    change CofreeDagger.lift (𝟭 (CofreeDagger B)) ⋙ CofreeDagger.map (CofreeDagger.proj B) =
      𝟭 (CofreeDagger B)
    rw [CofreeDagger.lift_comp_map]
    exact (CofreeDagger.lift_unique (𝟭 (CofreeDagger B)) rfl).symm

/-- Underlying functor of the unit component `forgetToCatAdjCofree.unit.app D`. -/
@[simp]
theorem forgetToCatAdjCofree_unit_app_toFunctor (D : DaggerCat.{v, u}) :
    (forgetToCatAdjCofree.unit.app D).toFunctor = CofreeDagger.lift (𝟭 D) := by rfl

/-- Underlying functor of the counit component `forgetToCatAdjCofree.counit.app B`. -/
@[simp]
theorem forgetToCatAdjCofree_counit_app_toFunctor (B : Cat.{v, u}) :
    (forgetToCatAdjCofree.counit.app B).toFunctor = CofreeDagger.proj B := by rfl

/-- The monad on `DaggerCat` induced by `forgetToCatAdjCofree`. -/
@[expose]
def cofreeMonad : Monad DaggerCat.{v, u} :=
  forgetToCatAdjCofree.toMonad

/-- Definitional formula for `DaggerCat.cofreeMonad`. -/
theorem cofreeMonad_def :
    cofreeMonad.{v, u} = forgetToCatAdjCofree.{v, u}.toMonad := by rfl

/-- Object action of `DaggerCat.cofreeMonad`. -/
@[simp, grind =]
theorem cofreeMonad_obj (D : DaggerCat.{v, u}) :
    cofreeMonad.obj D = DaggerCat.of (CofreeDagger D) := by rfl

/-- Underlying functor of `cofreeMonad.map F`. -/
@[simp, grind =]
theorem cofreeMonad_map_toFunctor {C D : DaggerCat.{v, u}} (F : C ⟶ D) :
    (cofreeMonad.map F).toFunctor = CofreeDagger.map F.toFunctor := by rfl

/-- Underlying functor of the monad unit component `cofreeMonad.η.app D`. -/
@[simp, grind =]
theorem cofreeMonad_η_app_toFunctor (D : DaggerCat.{v, u}) :
    (cofreeMonad.η.app D).toFunctor = CofreeDagger.lift (𝟭 D) := by rfl

/-- Underlying functor of the monad multiplication component `cofreeMonad.μ.app D`. -/
@[simp, grind =]
theorem cofreeMonad_μ_app_toFunctor (D : DaggerCat.{v, u}) :
    (cofreeMonad.μ.app D).toFunctor = CofreeDagger.map (CofreeDagger.proj D) := by rfl

/-- Forward component of `(cofreeMonad.η.app D).toFunctor.map f`. -/
@[simp, grind =]
theorem cofreeMonad_η_app_map_fst (D : DaggerCat.{v, u}) {X Y : D} (f : X ⟶ Y) :
    ((cofreeMonad.η.app D).toFunctor.map f).fst = f := by rfl

/-- Backward component of `(cofreeMonad.η.app D).toFunctor.map f`. -/
@[simp, grind =]
theorem cofreeMonad_η_app_map_snd (D : DaggerCat.{v, u}) {X Y : D} (f : X ⟶ Y) :
    ((cofreeMonad.η.app D).toFunctor.map f).snd = f† := by rfl

/-- Forward component of `(cofreeMonad.μ.app D).toFunctor.map p`. -/
@[simp, grind =]
theorem cofreeMonad_μ_app_map_fst (D : DaggerCat.{v, u})
    {X Y : CofreeDagger (CofreeDagger D)} (p : X ⟶ Y) :
    ((cofreeMonad.μ.app D).toFunctor.map p).fst = p.fst.fst := by rfl

/-- Backward component of `(cofreeMonad.μ.app D).toFunctor.map p`. -/
@[simp, grind =]
theorem cofreeMonad_μ_app_map_snd (D : DaggerCat.{v, u})
    {X Y : CofreeDagger (CofreeDagger D)} (p : X ⟶ Y) :
    ((cofreeMonad.μ.app D).toFunctor.map p).snd = p.snd.fst := by rfl

end DaggerCat

/-! ### 5. Concrete Separating Witnesses -/

namespace CofreeDagger

/-- In `CofreeDagger (Fin 2)` over the preorder category `Fin 2`, there are no morphisms from
`⟨0⟩` to `⟨1⟩` (since `1 ≤ 0` fails), even though `(0 : Fin 2) ⟶ (1 : Fin 2)` is inhabited. -/
theorem finTwo_hom_isEmpty :
    IsEmpty ((⟨(0 : Fin 2)⟩ : CofreeDagger (Fin 2)) ⟶ ⟨(1 : Fin 2)⟩) :=
  ⟨fun p ↦ absurd p.snd.le (by decide)⟩

/-- The underlying morphism type `(0 : Fin 2) ⟶ (1 : Fin 2)` in the preorder category `Fin 2`
is inhabited. -/
theorem finTwo_base_hom_nonempty : Nonempty ((0 : Fin 2) ⟶ (1 : Fin 2)) :=
  ⟨homOfLE (by decide)⟩

/-- Because `⟨0⟩ ⟶ ⟨1⟩` is empty while `0 ⟶ 1` is nonempty, `CofreeDagger.proj (Fin 2)` is not
full. -/
theorem not_full_proj_finTwo : ¬ (proj (Fin 2)).Full := by
  intro hfull
  obtain ⟨p, _⟩ := hfull.map_surjective (X := ⟨(0 : Fin 2)⟩) (Y := ⟨(1 : Fin 2)⟩)
    (homOfLE (by decide))
  exact finTwo_hom_isEmpty.false p

/-- On `CofreeDagger (SingleObj (Multiplicative ℤ))`, `CofreeDagger.homMul` is not commutative.
-/
theorem homMul_not_comm_singleObjInt :
    ∃ p q : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
      ⟨SingleObj.star (Multiplicative ℤ)⟩,
      homMul p q ≠ homMul q p := by
  refine ⟨⟨Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)⟩,
    ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)⟩, fun h ↦ ?_⟩
  have hfst := congrArg Hom.fst h
  change Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (0 : ℤ) at hfst
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hfst
  omega

/-- On `CofreeDagger (SingleObj (Multiplicative ℤ))`, `CofreeDagger.homMul` has no left zero. -/
theorem homMul_no_leftZero_singleObjInt :
    ¬ ∃ z : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
      ⟨SingleObj.star (Multiplicative ℤ)⟩,
      ∀ y, homMul z y = z := by
  rintro ⟨z, hz⟩
  let y : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
      CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
      ⟨SingleObj.star (Multiplicative ℤ)⟩ :=
    ⟨Multiplicative.ofAdd (0 : ℤ),
      Multiplicative.ofAdd (Multiplicative.toAdd z.snd + 1)⟩
  have hsnd := congrArg Hom.snd (hz y)
  change Multiplicative.ofAdd (Multiplicative.toAdd z.snd + 1) = z.snd at hsnd
  have hval := congrArg Multiplicative.toAdd hsnd
  change Multiplicative.toAdd z.snd + 1 = Multiplicative.toAdd z.snd at hval
  omega

/-- On `CofreeDagger (SingleObj (Multiplicative ℤ))`, `CofreeDagger.homMul` has no right zero. -/
theorem homMul_no_rightZero_singleObjInt :
    ¬ ∃ z : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
      ⟨SingleObj.star (Multiplicative ℤ)⟩,
      ∀ x, homMul x z = z := by
  rintro ⟨z, hz⟩
  let x : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
      CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
      ⟨SingleObj.star (Multiplicative ℤ)⟩ :=
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd z.fst + 1),
      Multiplicative.ofAdd (0 : ℤ)⟩
  have hfst := congrArg Hom.fst (hz x)
  change Multiplicative.ofAdd (Multiplicative.toAdd z.fst + 1) = z.fst at hfst
  have hval := congrArg Multiplicative.toAdd hfst
  change Multiplicative.toAdd z.fst + 1 = Multiplicative.toAdd z.fst at hval
  omega

end CofreeDagger

end CategoryTheory
