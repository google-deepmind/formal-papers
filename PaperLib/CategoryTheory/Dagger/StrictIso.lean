module

public import PaperLib.CategoryTheory.Dagger.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Strict Dagger Isomorphisms, Opposite Twists, and Image Subcategories

This module develops foundational infrastructure extending `CategoryTheory.DaggerCategory` and
`CategoryTheory.Functor.IsDagger`:

1. Elementary `DaggerCategory` calculus bridges (`dagger_eqToHom`, strict self-duality functor
   identities `daggerFunctor_comp_daggerOppositeFunctor` and
   `daggerOppositeFunctor_comp_daggerFunctor`, and the involutive-monoid instance
   `DaggerCategory.ofStarMonoid` on `SingleObj M`).
2. `Functor.IsDagger` closure under unopposite and strict categorical inverses, together with the
   dagger-twisted opposite-base functors `Functor.daggerToOp` and `Functor.daggerFromOp`.
3. Universe-flexible strict category isomorphisms (`CategoryTheory.StrictCatIso`) and strict dagger
   isomorphisms (`CategoryTheory.StrictDaggerIso`), including construction from full, faithful,
   object-bijective functors.
4. Wide image subcategories (`CategoryTheory.Functor.ImageCategory`) of object-bijective functors
   (`CategoryTheory.Functor.BijectiveObj`), with canonical factorization and strict isomorphism when
   the functor is faithful.

## Main declarations

- `CategoryTheory.DaggerCategory.dagger_eqToHom`,
  `CategoryTheory.DaggerCategory.daggerFunctor_comp_daggerOppositeFunctor`,
  `CategoryTheory.DaggerCategory.daggerOppositeFunctor_comp_daggerFunctor`,
  `CategoryTheory.DaggerCategory.ofStarMonoid`.
- `CategoryTheory.Functor.IsDagger.unop`, `CategoryTheory.Functor.IsDagger.of_inverse`,
  `CategoryTheory.Functor.daggerToOp`, `CategoryTheory.Functor.daggerFromOp`,
  `CategoryTheory.Functor.comp_daggerToOp_leftOp`,
  `CategoryTheory.Functor.comp_daggerFromOp_rightOp`.
- `CategoryTheory.StrictCatIso`, `CategoryTheory.StrictCatIso.ofBijective`,
  `CategoryTheory.StrictDaggerIso`, `CategoryTheory.StrictDaggerIso.ofBijective`.
- `CategoryTheory.Functor.BijectiveObj`, `CategoryTheory.Functor.imageMorphism`,
  `CategoryTheory.Functor.ImageCategory`, `CategoryTheory.Functor.imageFactor`,
  `CategoryTheory.Functor.imageIncl`, `CategoryTheory.Functor.imageStrictIso`.

## References

* Jean-Simon Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, arXiv:2609.14285 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open Opposite

namespace CategoryTheory

open scoped CategoryTheory.DaggerCategory

/-! ### 1. Dagger Calculus Bridges and Single-Object Star Monoids -/

namespace DaggerCategory

section

variable {C : Type u} [DaggerCategory.{v} C]

/-- Applying `(·†)` to `eqToHom h` yields `eqToHom h.symm`. -/
@[simp, grind =]
theorem dagger_eqToHom {X Y : C} (h : X = Y) : (eqToHom h)† = eqToHom h.symm := by
  cases h
  simp

/-- Composing `daggerFunctor C` with `daggerOppositeFunctor C` equals `𝟭 C` strictly. -/
@[simp]
theorem daggerFunctor_comp_daggerOppositeFunctor (C : Type u) [DaggerCategory.{v} C] :
    daggerFunctor C ⋙ daggerOppositeFunctor C = 𝟭 C :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <| by change f†† = f; simp

/-- Composing `daggerOppositeFunctor C` with `daggerFunctor C` equals `𝟭 Cᵒᵖ` strictly. -/
@[simp]
theorem daggerOppositeFunctor_comp_daggerFunctor (C : Type u) [DaggerCategory.{v} C] :
    daggerOppositeFunctor C ⋙ daggerFunctor C = 𝟭 Cᵒᵖ :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <| by
    change ((f.unop†)†).op = f; simp

end

/-- Every involutive monoid `M` yields a single-object dagger category `SingleObj M` with
`f† := star f`. -/
@[expose, instance_reducible]
def ofStarMonoid (M : Type u) [Monoid M] [StarMul M] : DaggerCategory.{u} (SingleObj M) where
  dagger {X Y} (f : X ⟶ Y) := (star (f : M) : Y ⟶ X)
  dagger_id _ := star_one M
  dagger_comp f g := star_mul (g : M) (f : M)
  dagger_dagger f := star_star (f : M)

/-- Evaluation of the star-monoid dagger on `SingleObj M`. -/
@[simp, grind =]
theorem ofStarMonoid_dagger (M : Type u) [Monoid M] [StarMul M]
    {X Y : SingleObj M} (f : X ⟶ Y) :
    (ofStarMonoid M).dagger f = star (f : M) := by rfl

end DaggerCategory

/-! ### 2. Dagger Functor Closure and Opposite-Base Twists -/

namespace Functor

section IsDaggerExtras

variable {C : Type u₁} {D : Type u₂}
variable [DaggerCategory.{v₁} C] [DaggerCategory.{v₂} D]

/-- The unopposite functor `F.unop` of a dagger functor `F : Cᵒᵖ ⥤ Dᵒᵖ` is a dagger functor. -/
instance IsDagger.unop (F : Cᵒᵖ ⥤ Dᵒᵖ) [F.IsDagger] : F.unop.IsDagger where
  map_dagger f := Quiver.Hom.op_inj <| by
    change F.map (f.op)† = (F.map f.op)†
    exact Functor.IsDagger.map_dagger f.op

/-- The two-sided inverse of a dagger functor that is a strict isomorphism of categories is
automatically a dagger functor. -/
theorem IsDagger.of_inverse {F : C ⥤ D} {G : D ⥤ C}
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) [F.IsDagger] :
    G.IsDagger where
  map_dagger {X Y} f := by
    have _ : F.Faithful := Functor.Faithful.of_comp_iso (G := G) (H := 𝟭 C) (eqToIso hFG)
    apply F.map_injective
    have h₁ : F.map (G.map f†) =
        eqToHom (Functor.congr_obj hGF Y) ≫ f† ≫ eqToHom (Functor.congr_obj hGF X).symm := by
      simpa using Functor.congr_hom hGF f†
    have h₂ : F.map (G.map f) =
        eqToHom (Functor.congr_obj hGF X) ≫ f ≫ eqToHom (Functor.congr_obj hGF Y).symm := by
      simpa using Functor.congr_hom hGF f
    rw [Functor.IsDagger.map_dagger (F := F) (G.map f), h₁, h₂]
    simp [Category.assoc]

end IsDaggerExtras

section DaggerOppositeBase

/-- Given a functor `F : C ⥤ B` from a dagger category `C`, `F.daggerToOp : C ⥤ Bᵒᵖ` sends `X` to
`op (F.obj X)` and `f : X ⟶ Y` to `(F.map f†).op`. -/
@[expose]
def daggerToOp {C : Type u₁} [DaggerCategory.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] (F : C ⥤ B) : C ⥤ Bᵒᵖ :=
  DaggerCategory.daggerFunctor C ⋙ F.op

/-- Definitional formula for `Functor.daggerToOp`. -/
theorem daggerToOp_def {C : Type u₁} [DaggerCategory.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] (F : C ⥤ B) :
    F.daggerToOp = DaggerCategory.daggerFunctor C ⋙ F.op := by rfl

@[simp, grind =]
theorem daggerToOp_obj {C : Type u₁} [DaggerCategory.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] (F : C ⥤ B) (X : C) :
    F.daggerToOp.obj X = op (F.obj X) := by rfl

@[simp, grind =]
theorem daggerToOp_map {C : Type u₁} [DaggerCategory.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] (F : C ⥤ B) {X Y : C} (f : X ⟶ Y) :
    F.daggerToOp.map f = (F.map f†).op := by rfl

/-- Given a functor `F : B ⥤ D` into a dagger category `D`, `F.daggerFromOp : Bᵒᵖ ⥤ D` sends
`op X` to `F.obj X` and `f.op` to `(F.map f)†`. -/
@[expose]
def daggerFromOp {B : Type u₁} [Category.{v₁} B]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : B ⥤ D) : Bᵒᵖ ⥤ D :=
  F.op ⋙ DaggerCategory.daggerOppositeFunctor D

/-- Definitional formula for `Functor.daggerFromOp`. -/
theorem daggerFromOp_def {B : Type u₁} [Category.{v₁} B]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : B ⥤ D) :
    F.daggerFromOp = F.op ⋙ DaggerCategory.daggerOppositeFunctor D := by rfl

@[simp, grind =]
theorem daggerFromOp_obj {B : Type u₁} [Category.{v₁} B]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : B ⥤ D) (X : Bᵒᵖ) :
    F.daggerFromOp.obj X = F.obj X.unop := by rfl

@[simp, grind =]
theorem daggerFromOp_map {B : Type u₁} [Category.{v₁} B]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : B ⥤ D) {X Y : Bᵒᵖ} (f : X ⟶ Y) :
    F.daggerFromOp.map f = (F.map f.unop)† := by rfl

/-- Twisting by `(·†)` conjugates functor composition cleanly across `daggerToOp`. -/
@[simp]
theorem comp_daggerToOp {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {B : Type u₃} [Category.{v₃} B]
    (H : C ⥤ D) [H.IsDagger] (F : D ⥤ B) :
    H ⋙ F.daggerToOp = (H ⋙ F).daggerToOp :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <| by
    change (F.map (H.map f)†).op = (F.map (H.map f†)).op
    rw [Functor.IsDagger.map_dagger]

/-- Twisting by `(·†)` conjugates functor composition cleanly across `daggerFromOp`. -/
@[simp]
theorem daggerFromOp_comp {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] {D : Type u₃} [DaggerCategory.{v₃} D]
    (F : B ⥤ C) (H : C ⥤ D) [H.IsDagger] :
    F.daggerFromOp ⋙ H = (F ⋙ H).daggerFromOp :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq <| by
    change H.map (F.map f.unop)† = (H.map (F.map f.unop))†
    rw [Functor.IsDagger.map_dagger]

/-- Recovering a functor `G : C ⥤ Bᵒᵖ` by composing `DaggerCategory.daggerFunctor C` with a
dagger functor `H : Cᵒᵖ ⥤ D` lifting `G.leftOp : Cᵒᵖ ⥤ B` along `E : D ⥤ B`. -/
theorem comp_daggerToOp_leftOp {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {B : Type u₃} [Category.{v₃} B]
    {E : D ⥤ B} {G : C ⥤ Bᵒᵖ} {H : Cᵒᵖ ⥤ D} [H.IsDagger]
    (hH : H ⋙ E = G.leftOp) :
    (DaggerCategory.daggerFunctor C ⋙ H) ⋙ E.daggerToOp = G := by
  refine Functor.ext (fun X ↦ Opposite.unop_injective ?_) fun X Y f ↦ ?_
  · have hobj := Functor.congr_obj hH (op X)
    simpa only [Functor.comp_obj, Functor.leftOp_obj, DaggerCategory.daggerFunctor_obj,
      Functor.daggerToOp_obj, Opposite.unop_op] using hobj
  · have hlhs : ((DaggerCategory.daggerFunctor C ⋙ H) ⋙ E.daggerToOp).map f =
        (E.map (H.map f.op)).op := by
      change (E.map (H.map (f.op)†)†).op = (E.map (H.map f.op)).op
      rw [Functor.IsDagger.map_dagger (F := H), DaggerCategory.dagger_dagger]
    have hmap := congrArg Quiver.Hom.op (Functor.congr_hom hH f.op)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.leftOp_obj, Functor.leftOp_map,
      Opposite.unop_op, Quiver.Hom.unop_op, op_comp, Quiver.Hom.op_unop, eqToHom_op,
      Category.assoc] at hmap
    exact hlhs.trans hmap

/-- Recovering a functor `G : Bᵒᵖ ⥤ C` from a dagger functor `H : D ⥤ Cᵒᵖ` extending
`G.rightOp : B ⥤ Cᵒᵖ` along `N : B ⥤ D`. -/
theorem comp_daggerFromOp_rightOp {B : Type u₁} [Category.{v₁} B]
    {D : Type u₂} [DaggerCategory.{v₂} D] {C : Type u₃} [DaggerCategory.{v₃} C]
    {N : B ⥤ D} {G : Bᵒᵖ ⥤ C} {H : D ⥤ Cᵒᵖ} [H.IsDagger]
    (hH : N ⋙ H = G.rightOp) :
    N.daggerFromOp ⋙ (H ⋙ DaggerCategory.daggerOppositeFunctor C) = G := by
  have hobj : ∀ X : Bᵒᵖ,
      (N.daggerFromOp ⋙ (H ⋙ DaggerCategory.daggerOppositeFunctor C)).obj X = G.obj X := by
    intro X
    have h := congrArg Opposite.unop (Functor.congr_obj hH X.unop)
    simpa only [Functor.comp_obj, Functor.rightOp_obj, Opposite.unop_op,
      Functor.daggerFromOp_obj, DaggerCategory.daggerOppositeFunctor_obj] using h
  refine Functor.hext hobj fun X Y f ↦ ?_
  refine (conj_eqToHom_iff_heq _ _ (hobj X) (hobj Y)).1 ?_
  have hlhs : (N.daggerFromOp ⋙ (H ⋙ DaggerCategory.daggerOppositeFunctor C)).map f =
      (H.map (N.map f.unop)).unop := by
    change (H.map (N.map f.unop)†).unop† = (H.map (N.map f.unop)).unop
    rw [Functor.IsDagger.map_dagger (F := H), Opposite.unop_dagger,
      DaggerCategory.dagger_dagger]
  have hmap := congrArg Quiver.Hom.unop (Functor.congr_hom hH f.unop)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.rightOp_obj, Functor.rightOp_map,
    Opposite.op_unop, Quiver.Hom.op_unop, unop_comp, eqToHom_unop, Category.assoc] at hmap
  exact hlhs.trans hmap

end DaggerOppositeBase

end Functor

/-! ### 3. Strict Category and Dagger Isomorphisms -/

/-- A universe-flexible strict isomorphism between categories `C` and `D`. -/
@[ext]
structure StrictCatIso (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  /-- The forward functor. -/
  hom : C ⥤ D
  /-- The inverse functor. -/
  inv : D ⥤ C
  /-- Left inverse identity `hom ⋙ inv = 𝟭 C`. -/
  hom_inv_id : hom ⋙ inv = 𝟭 C
  /-- Right inverse identity `inv ⋙ hom = 𝟭 D`. -/
  inv_hom_id : inv ⋙ hom = 𝟭 D

namespace StrictCatIso

/-- Identity strict isomorphism on a category `C`. -/
def refl (C : Type u) [Category.{v} C] : StrictCatIso C C where
  hom := 𝟭 C
  inv := 𝟭 C
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
theorem refl_hom (C : Type u) [Category.{v} C] : (refl C).hom = 𝟭 C := by rfl

@[simp]
theorem refl_inv (C : Type u) [Category.{v} C] : (refl C).inv = 𝟭 C := by rfl

/-- Symmetry of strict category isomorphisms. -/
def symm {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : StrictCatIso C D) : StrictCatIso D C where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

@[simp]
theorem symm_hom {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : StrictCatIso C D) : e.symm.hom = e.inv := by rfl

@[simp]
theorem symm_inv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : StrictCatIso C D) : e.symm.inv = e.hom := by rfl

/-- Transitivity (composition) of strict category isomorphisms. -/
def trans {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (e₁ : StrictCatIso C D) (e₂ : StrictCatIso D E) : StrictCatIso C E where
  hom := e₁.hom ⋙ e₂.hom
  inv := e₂.inv ⋙ e₁.inv
  hom_inv_id := by
    rw [Functor.assoc, ← Functor.assoc e₂.hom, e₂.hom_inv_id, Functor.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [Functor.assoc, ← Functor.assoc e₁.inv, e₁.inv_hom_id, Functor.id_comp, e₂.inv_hom_id]

@[simp]
theorem trans_hom {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (e₁ : StrictCatIso C D) (e₂ : StrictCatIso D E) :
    (e₁.trans e₂).hom = e₁.hom ⋙ e₂.hom := by rfl

@[simp]
theorem trans_inv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (e₁ : StrictCatIso C D) (e₂ : StrictCatIso D E) :
    (e₁.trans e₂).inv = e₂.inv ⋙ e₁.inv := by rfl

section Lemmas

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (e : StrictCatIso C D)

/-- Object-level bijection induced by a strict category isomorphism. -/
def objEquiv : C ≃ D where
  toFun := e.hom.obj
  invFun := e.inv.obj
  left_inv X := Functor.congr_obj e.hom_inv_id X
  right_inv Y := Functor.congr_obj e.inv_hom_id Y

@[simp]
theorem objEquiv_apply (X : C) : e.objEquiv X = e.hom.obj X := by rfl

@[simp]
theorem objEquiv_symm_apply (Y : D) : e.objEquiv.symm Y = e.inv.obj Y := by rfl

@[simp]
theorem inv_hom_obj (X : C) : e.inv.obj (e.hom.obj X) = X :=
  Functor.congr_obj e.hom_inv_id X

@[simp]
theorem hom_inv_obj (Y : D) : e.hom.obj (e.inv.obj Y) = Y :=
  Functor.congr_obj e.inv_hom_id Y

/-- Converting a strict isomorphism in a common universe to an isomorphism in `Cat`. -/
def toCatIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    (e : StrictCatIso C D) : Cat.of C ≅ Cat.of D where
  hom := Cat.Hom.ofFunctor e.hom
  inv := Cat.Hom.ofFunctor e.inv
  hom_inv_id := Cat.Hom.ext <| e.hom_inv_id
  inv_hom_id := Cat.Hom.ext <| e.inv_hom_id

/-- Reversing `toCatIso` on `Cat`. -/
def ofCatIso {C D : Cat.{v, u}} (e : C ≅ D) : StrictCatIso C D where
  hom := e.hom.toFunctor
  inv := e.inv.toFunctor
  hom_inv_id := congrArg Cat.Hom.toFunctor e.hom_inv_id
  inv_hom_id := congrArg Cat.Hom.toFunctor e.inv_hom_id

/-- Equivalence induced by a strict category isomorphism. -/
def toEquivalence : C ≌ D where
  functor := e.hom
  inverse := e.inv
  unitIso := NatIso.ofComponents (fun X ↦ eqToIso (e.inv_hom_obj X).symm) fun f ↦ by
    have hf := Functor.congr_hom e.hom_inv_id f
    dsimp at hf ⊢
    rw [hf, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun Y ↦ eqToIso (e.hom_inv_obj Y)) fun f ↦ by
    have hf := Functor.congr_hom e.inv_hom_id f
    dsimp at hf ⊢
    rw [hf, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp X := by
    simp only [NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Constructing a `StrictCatIso` from a full, faithful, object-bijective functor. -/
noncomputable def ofBijective (F : C ⥤ D) [F.Full] [F.Faithful]
    (hobj : Function.Bijective F.obj) : StrictCatIso C D :=
  let invObj : D → C := fun Y ↦ Classical.choose (hobj.surjective Y)
  have invObj_right : ∀ Y : D, F.obj (invObj Y) = Y :=
    fun Y ↦ Classical.choose_spec (hobj.surjective Y)
  have invObj_left : ∀ X : C, invObj (F.obj X) = X :=
    fun X ↦ hobj.injective (invObj_right (F.obj X))
  let G : D ⥤ C :=
    { obj := invObj
      map := fun {X Y} f ↦
        F.preimage (eqToHom (invObj_right X) ≫ f ≫ eqToHom (invObj_right Y).symm)
      map_id := fun X ↦ F.map_injective <| by
        rw [Functor.map_preimage, Category.id_comp, eqToHom_trans, eqToHom_refl, Functor.map_id]
      map_comp := fun {X Y Z} f g ↦ F.map_injective <| by
        rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
        simp only [Category.assoc]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  { hom := F
    inv := G
    hom_inv_id := Functor.hext invObj_left fun X Y f ↦
      (conj_eqToHom_iff_heq (G.map (F.map f)) f (invObj_left X) (invObj_left Y)).1 <|
        F.map_injective <| by
          dsimp [G]
          rw [Functor.map_preimage, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    inv_hom_id := Functor.ext invObj_right fun X Y f ↦ by
      dsimp [G]
      rw [Functor.map_preimage] }

@[simp]
theorem ofBijective_hom (F : C ⥤ D) [F.Full] [F.Faithful] (hobj : Function.Bijective F.obj) :
    (ofBijective F hobj).hom = F := by rfl

end Lemmas

end StrictCatIso

/-- A strict isomorphism of dagger categories: a strict isomorphism of categories whose forward
(and hence inverse) functor preserves `(·†)`. -/
@[ext]
structure StrictDaggerIso (C : Type u₁) [DaggerCategory.{v₁} C]
    (D : Type u₂) [DaggerCategory.{v₂} D] where
  /-- The forward functor. -/
  hom : C ⥤ D
  /-- The inverse functor. -/
  inv : D ⥤ C
  /-- Left inverse identity `hom ⋙ inv = 𝟭 C`. -/
  hom_inv_id : hom ⋙ inv = 𝟭 C
  /-- Right inverse identity `inv ⋙ hom = 𝟭 D`. -/
  inv_hom_id : inv ⋙ hom = 𝟭 D
  /-- The forward functor preserves `(·†)`. -/
  isDagger_hom : hom.IsDagger

namespace StrictDaggerIso

/-- Identity strict dagger isomorphism on `(C, †)`. -/
def refl (C : Type u) [DaggerCategory.{v} C] : StrictDaggerIso C C where
  hom := 𝟭 C
  inv := 𝟭 C
  hom_inv_id := rfl
  inv_hom_id := rfl
  isDagger_hom := inferInstance

@[simp]
theorem refl_hom (C : Type u) [DaggerCategory.{v} C] : (refl C).hom = 𝟭 C := by rfl

@[simp]
theorem refl_inv (C : Type u) [DaggerCategory.{v} C] : (refl C).inv = 𝟭 C := by rfl

section

variable {C : Type u₁} [DaggerCategory.{v₁} C]
variable {D : Type u₂} [DaggerCategory.{v₂} D]

/-- The inverse functor of a strict dagger isomorphism is automatically a dagger functor. -/
theorem inv_isDagger (e : StrictDaggerIso C D) : e.inv.IsDagger :=
  have _ := e.isDagger_hom
  Functor.IsDagger.of_inverse e.hom_inv_id e.inv_hom_id

/-- Underlying `StrictCatIso` of a `StrictDaggerIso`. -/
def toStrictCatIso (e : StrictDaggerIso C D) : StrictCatIso C D where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

@[simp]
theorem toStrictCatIso_hom (e : StrictDaggerIso C D) : e.toStrictCatIso.hom = e.hom := by rfl

@[simp]
theorem toStrictCatIso_inv (e : StrictDaggerIso C D) : e.toStrictCatIso.inv = e.inv := by rfl

/-- Symmetry of strict dagger isomorphisms. -/
def symm (e : StrictDaggerIso C D) : StrictDaggerIso D C where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id
  isDagger_hom := e.inv_isDagger

@[simp]
theorem symm_hom (e : StrictDaggerIso C D) : e.symm.hom = e.inv := by rfl

@[simp]
theorem symm_inv (e : StrictDaggerIso C D) : e.symm.inv = e.hom := by rfl

/-- Transitivity of strict dagger isomorphisms. -/
def trans {E : Type u₃} [DaggerCategory.{v₃} E]
    (e₁ : StrictDaggerIso C D) (e₂ : StrictDaggerIso D E) : StrictDaggerIso C E where
  hom := e₁.hom ⋙ e₂.hom
  inv := e₂.inv ⋙ e₁.inv
  hom_inv_id := (e₁.toStrictCatIso.trans e₂.toStrictCatIso).hom_inv_id
  inv_hom_id := (e₁.toStrictCatIso.trans e₂.toStrictCatIso).inv_hom_id
  isDagger_hom :=
    let _ := e₁.isDagger_hom
    let _ := e₂.isDagger_hom
    Functor.IsDagger.comp e₁.hom e₂.hom

@[simp]
theorem trans_hom {E : Type u₃} [DaggerCategory.{v₃} E]
    (e₁ : StrictDaggerIso C D) (e₂ : StrictDaggerIso D E) :
    (e₁.trans e₂).hom = e₁.hom ⋙ e₂.hom := by rfl

@[simp]
theorem trans_inv {E : Type u₃} [DaggerCategory.{v₃} E]
    (e₁ : StrictDaggerIso C D) (e₂ : StrictDaggerIso D E) :
    (e₁.trans e₂).inv = e₂.inv ⋙ e₁.inv := by rfl

/-- Object-level bijection induced by a strict dagger isomorphism. -/
def objEquiv (e : StrictDaggerIso C D) : C ≃ D :=
  e.toStrictCatIso.objEquiv

@[simp]
theorem objEquiv_apply (e : StrictDaggerIso C D) (X : C) : e.objEquiv X = e.hom.obj X := by rfl

@[simp]
theorem objEquiv_symm_apply (e : StrictDaggerIso C D) (Y : D) :
    e.objEquiv.symm Y = e.inv.obj Y := by rfl

@[simp]
theorem inv_hom_obj (e : StrictDaggerIso C D) (X : C) : e.inv.obj (e.hom.obj X) = X :=
  e.toStrictCatIso.inv_hom_obj X

@[simp]
theorem hom_inv_obj (e : StrictDaggerIso C D) (Y : D) : e.hom.obj (e.inv.obj Y) = Y :=
  e.toStrictCatIso.hom_inv_obj Y

/-- Construct a `StrictDaggerIso` from a full, faithful, object-bijective dagger functor. -/
noncomputable def ofBijective (F : C ⥤ D) [hF : F.IsDagger] [F.Full] [F.Faithful]
    (hobj : Function.Bijective F.obj) : StrictDaggerIso C D :=
  let e := StrictCatIso.ofBijective F hobj
  { hom := e.hom
    inv := e.inv
    hom_inv_id := e.hom_inv_id
    inv_hom_id := e.inv_hom_id
    isDagger_hom := hF }

@[simp]
theorem ofBijective_hom (F : C ⥤ D) [F.IsDagger] [F.Full] [F.Faithful]
    (hobj : Function.Bijective F.obj) :
    (ofBijective F hobj).hom = F := by rfl

end

end StrictDaggerIso

/-! ### 4. Image Subcategory of an Object-Bijective Functor -/

namespace Functor

/-- Typeclass asserting that a functor `F : C ⥤ D` is bijective on objects. -/
class BijectiveObj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop where
  /-- Object bijection proof. -/
  bijective_obj : Function.Bijective F.obj

section ImageCategory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D)

/-- Morphism property of `D` consisting of morphisms in the image of `F` (up to object equality
along `eqToHom`). -/
def imageMorphism : MorphismProperty D :=
  fun X Y g ↦ ∃ (X' Y' : C) (hX : F.obj X' = X) (hY : F.obj Y' = Y) (f : X' ⟶ Y'),
    g = eqToHom hX.symm ≫ F.map f ≫ eqToHom hY

/-- Membership in `F.imageMorphism` holds directly for any `F.map f`. -/
lemma imageMorphism_map {X' Y' : C} (f : X' ⟶ Y') : F.imageMorphism (F.map f) :=
  ⟨X', Y', rfl, rfl, f, by simp⟩

/-- Characterization of `F.imageMorphism` when `F` is bijective on objects and an equality witness
`F.obj X' = X`, `F.obj Y' = Y` is supplied. -/
lemma imageMorphism_iff_of_bijective [hF : F.BijectiveObj] {X' Y' : C}
    {g : F.obj X' ⟶ F.obj Y'} :
    F.imageMorphism g ↔ ∃ f : X' ⟶ Y', g = F.map f := by
  constructor
  · rintro ⟨X'', Y'', hX, hY, f, rfl⟩
    obtain rfl := hF.bijective_obj.injective hX
    obtain rfl := hF.bijective_obj.injective hY
    exact ⟨f, by simp⟩
  · rintro ⟨f, rfl⟩
    exact imageMorphism_map F f

/-- When `F` is bijective on objects, `F.imageMorphism` is a multiplicative morphism property. -/
instance instIsMultiplicativeImageMorphism [hF : F.BijectiveObj] :
    F.imageMorphism.IsMultiplicative where
  id_mem X := by
    obtain ⟨X', rfl⟩ := hF.bijective_obj.surjective X
    refine ⟨X', X', rfl, rfl, 𝟙 X', ?_⟩
    simp
  comp_mem {X Y Z} g₁ g₂ hg₁ hg₂ := by
    rcases hg₁ with ⟨X₁, Y₁, hX₁, hY₁, f₁, rfl⟩
    rcases hg₂ with ⟨X₂, Y₂, hX₂, hY₂, f₂, rfl⟩
    obtain rfl : Y₁ = X₂ := hF.bijective_obj.injective (hY₁.trans hX₂.symm)
    refine ⟨X₁, Y₂, hX₁, hY₂, f₁ ≫ f₂, ?_⟩
    simp [Category.assoc]

variable [F.BijectiveObj]

/-- The image subcategory `Im[F]` of an object-bijective functor `F : C ⥤ D`, realized as a wide
subcategory of `D`. -/
abbrev ImageCategory : Type u₂ :=
  WideSubcategory F.imageMorphism

/-- Factoring functor `F̄ : C ⥤ Im[F]` mapping `X` to `⟨F.obj X⟩` and `f` to `⟨F.map f, ...⟩`. -/
@[expose]
def imageFactor : C ⥤ ImageCategory F where
  obj X := ⟨F.obj X⟩
  map f := ⟨F.map f, imageMorphism_map F f⟩
  map_id X := WideSubcategory.hom_ext F.imageMorphism <| by simp
  map_comp f g := WideSubcategory.hom_ext F.imageMorphism <| by simp

/-- Inclusion functor `I_F : Im[F] ⥤ D`. -/
@[expose]
def imageIncl : ImageCategory F ⥤ D :=
  wideSubcategoryInclusion F.imageMorphism

@[simp, grind =]
theorem imageFactor_obj (X : C) : (F.imageFactor.obj X).obj = F.obj X := by rfl

@[simp, grind =]
theorem imageFactor_map_hom {X Y : C} (f : X ⟶ Y) :
    (F.imageFactor.map f).hom = F.map f := by rfl

@[simp, grind =]
theorem imageIncl_obj (X : ImageCategory F) : F.imageIncl.obj X = X.obj := by rfl

@[simp, grind =]
theorem imageIncl_map {X Y : ImageCategory F} (f : X ⟶ Y) : F.imageIncl.map f = f.hom := by rfl

/-- Factorization identity `F.imageFactor ⋙ F.imageIncl = F`. -/
@[simp]
theorem imageFactor_comp_imageIncl : F.imageFactor ⋙ F.imageIncl = F := by rfl

/-- `F.imageFactor` is full by construction of `Im[F]`. -/
instance instFullImageFactor : F.imageFactor.Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := (imageMorphism_iff_of_bijective F).1 g.property
    exact ⟨f, WideSubcategory.hom_ext F.imageMorphism hf.symm⟩

/-- `F.imageFactor` is bijective on objects when `F` is bijective on objects. -/
theorem imageFactor_bijective_obj : Function.Bijective F.imageFactor.obj := by
  refine ⟨fun X Y h ↦ ?_, fun Y ↦ ?_⟩
  · exact BijectiveObj.bijective_obj (F := F) |>.injective (congrArg WideSubcategory.obj h)
  · obtain ⟨X, hX⟩ := BijectiveObj.bijective_obj (F := F) |>.surjective Y.obj
    exact ⟨X, WideSubcategory.ext hX⟩

/-- `F.imageFactor` is faithful whenever `F` is faithful. -/
instance imageFactor_faithful [F.Faithful] : F.imageFactor.Faithful :=
  Functor.Faithful.of_comp_iso (F := F.imageFactor) (G := F.imageIncl) (H := F) (Iso.refl F)

/-- A faithful, object-bijective functor `F : C ⥤ D` induces a strict isomorphism `C ≅ Im[F]`. -/
noncomputable def imageStrictIso [F.Faithful] : StrictCatIso C (ImageCategory F) :=
  StrictCatIso.ofBijective F.imageFactor (imageFactor_bijective_obj F)

@[simp]
theorem imageStrictIso_hom [F.Faithful] : (imageStrictIso F).hom = F.imageFactor := by rfl

end ImageCategory

end Functor

end CategoryTheory
