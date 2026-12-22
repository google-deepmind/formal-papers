module

public import PaperLib.CategoryTheory.Adjunction.Codiscrete
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import Mathlib.CategoryTheory.Elements
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Contravariant Categories of Elements and the Discrete Fibration–Presheaf Equivalence

This module develops the contravariant category of elements (`Functor.CoElements`) of a presheaf
`W : Cᵒᵖ ⥤ Type w`, the contravariant fiber presheaf (`Functor.fiberPresheaf`) of a discrete
fibration `p : E ⥤ C`, strict mutual inverses between any discrete fibration and the contravariant
category of elements of its fiber presheaf, the equivalence `DiscreteFibrationOver C ≌
(Cᵒᵖ ⥤ Type u)` with the Grothendieck slice embedding `(Cᵒᵖ ⥤ Type u) ⥤ Over (Cat.of C)`, and
strict trivialization of discrete fibrations over codiscrete groupoids.

## Main declarations

- `CategoryTheory.Functor.CoElements`, `CategoryTheory.Functor.CoElements.π`,
  `CategoryTheory.NatTrans.mapCoElements`: contravariant category of elements `∫_C W`, projection
  `π W : W.CoElements ⥤ C`, and strict slice functoriality in `W`.
- `CategoryTheory.Functor.fiberPresheaf`, `CategoryTheory.Functor.fiberEquivFiberPresheafObj`,
  `CategoryTheory.Functor.fiberPresheafEquiv`, `CategoryTheory.Functor.fiberPresheafMap`:
  contravariant fiber presheaf `∇ p : Cᵒᵖ ⥤ Type u₂`, fiber bijections, and slice functoriality.
- `CategoryTheory.Functor.CoElements.instIsDiscreteFibrationπ`,
  `CategoryTheory.Functor.CoElements.equivElementsOp`,
  `CategoryTheory.Functor.CoElements.fiberPresheafπIso`,
  `CategoryTheory.Functor.toCoElementsFiberPresheaf`,
  `CategoryTheory.Functor.fromCoElementsFiberPresheaf`,
  `CategoryTheory.Functor.isDiscreteFibration_iff_exists_iso_coElements`: discrete fibration
  property of `π W`, equivalence with `W.Elementsᵒᵖ`, natural isomorphism `(π W).fiberPresheaf ≅ W`,
  strict mutual inverses over `C`, and discrete-fibration criterion.
- `CategoryTheory.DiscreteFibrationOver`, `CategoryTheory.DiscreteFibrationOver.toOver`,
  `CategoryTheory.discreteFibrationOverEquivalence`, `CategoryTheory.coElementsOverFunctor`,
  `CategoryTheory.essImage_coElementsOverFunctor_iff`: full subcategory `DFib/C` of
  `Over (Cat.of C)`, equivalence `DiscreteFibrationOver C ≌ (Cᵒᵖ ⥤ Type u)`, and full/faithful
  slice embedding with essential image equal to discrete fibrations.
- `CategoryTheory.instIsDiscreteFibrationProdSndDiscrete`, `CategoryTheory.codiscreteFiberEquiv`,
  `CategoryTheory.cardinal_mk_codiscrete_fiber_eq`,
  `CategoryTheory.exists_strict_iso_discrete_prod_codiscrete`: discrete fibration structure of
  `Prod.snd (Discrete X) C`, fiber transport, equicardinality, and strict trivialization over
  `Codiscrete A` and `ULiftHom.{w} (Codiscrete A)`, with `[Nontrivial]` witnesses.

## References

* Fabrizio Genovese, Fosco Loregian, Caterina Puca, *Fibrational linguistics: First concepts*,
  arXiv:2201.01136 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ w

/-! ### 1. Contravariant Category of Elements -/

section CoElements
variable {C : Type u₁} [Category.{v₁} C]

/-- The *contravariant category of elements* `∫_C W` of `W : Cᵒᵖ ⥤ Type w`, with objects `(pt, val)`
where `pt : C` and `val : W.obj (Opposite.op pt)`. -/
@[ext]
structure Functor.CoElements (W : Cᵒᵖ ⥤ Type w) : Type (max u₁ w) where
  /-- Base object in `C`. -/
  pt : C
  /-- Fiber element in `W.obj (Opposite.op pt)`. -/
  val : W.obj (Opposite.op pt)

namespace Functor.CoElements
variable {W : Cᵒᵖ ⥤ Type w}

lemma ext_of_eq {x y : W.CoElements} (h₁ : x.pt = y.pt)
    (h₂ : W.map (eqToHom h₁).op y.val = x.val) : x = y := by
  cases x; cases y; cases h₁; simp_all

/-- Morphisms `x ⟶ y` in `W.CoElements`: base morphisms `hom : x.pt ⟶ y.pt` satisfying
`W.map hom.op y.val = x.val`. -/
@[ext]
structure Hom (x y : W.CoElements) where
  /-- Underlying morphism in the base category `C`. -/
  hom : x.pt ⟶ y.pt
  /-- Contravariant fiber compatibility `W.map hom.op y.val = x.val`. -/
  map_val : W.map hom.op y.val = x.val := by cat_disch

attribute [simp, grind =] Hom.map_val

/-- Category structure on `W.CoElements` inherited from `C`. -/
@[simps! id_hom comp_hom] instance instCategory : Category.{v₁} W.CoElements where
  Hom := Hom
  id x := { hom := 𝟙 x.pt }
  comp f g := { hom := f.hom ≫ g.hom, map_val := by simp [op_comp] }
attribute [grind =] id_hom comp_hom

/-- Constructor for morphisms in `W.CoElements`. -/
@[simps] def homMk {x y : W.CoElements} (f : x.pt ⟶ y.pt)
    (hf : W.map f.op y.val = x.val := by cat_disch) : x ⟶ y := ⟨f, hf⟩

lemma homMk_def {x y : W.CoElements} (f : x.pt ⟶ y.pt) (hf : W.map f.op y.val = x.val) :
    homMk f hf = ⟨f, hf⟩ := rfl

@[ext] lemma hom_ext {x y : W.CoElements} {f g : x ⟶ y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp, grind =] lemma eqToHom_hom {x y : W.CoElements} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg CoElements.pt h) := by subst h; rfl

variable (W) in
/-- Base projection functor `π W : W.CoElements ⥤ C` forgetting the fiber element. -/
@[simps, implicit_reducible]
def π : W.CoElements ⥤ C := { obj := fun x ↦ x.pt, map := fun f ↦ f.hom }
attribute [grind =] π_obj π_map

variable (W) in
lemma π_def : π W = { obj := fun x ↦ x.pt, map := fun f ↦ f.hom } := rfl

variable (W) in
/-- Faithfulness of the base projection `CoElements.π W`. -/
instance instFaithfulπ : (π W).Faithful where

end Functor.CoElements

/-- Functor `W.CoElements ⥤ W'.CoElements` induced by `η : W ⟶ W'`, commuting strictly with `π`. -/
@[simps, implicit_reducible]
def NatTrans.mapCoElements {W W' : Cᵒᵖ ⥤ Type w} (η : W ⟶ W') : W.CoElements ⥤ W'.CoElements where
  obj x := ⟨x.pt, η.app (Opposite.op x.pt) x.val⟩
  map {_ y} f := ⟨f.hom, by simpa [f.map_val] using (η.naturality_apply f.hom.op y.val).symm⟩
attribute [grind =] NatTrans.mapCoElements_obj_pt NatTrans.mapCoElements_obj_val
  NatTrans.mapCoElements_map_hom

lemma NatTrans.mapCoElements_def {W W' : Cᵒᵖ ⥤ Type w} (η : W ⟶ W') :
    η.mapCoElements = { obj := fun x ↦ ⟨x.pt, η.app (Opposite.op x.pt) x.val⟩, map := fun {_ y} f ↦
      ⟨f.hom, by simpa [f.map_val] using (η.naturality_apply f.hom.op y.val).symm⟩ } := rfl

/-- `NatTrans.mapCoElements η` commutes strictly with the base projections `CoElements.π`. -/
@[simp, grind =] theorem NatTrans.mapCoElements_comp_π {W W' : Cᵒᵖ ⥤ Type w} (η : W ⟶ W') :
    η.mapCoElements ⋙ Functor.CoElements.π W' = Functor.CoElements.π W := rfl

/-- Mapping `𝟙 W` yields `𝟭 W.CoElements`. -/
@[simp, grind =] theorem NatTrans.mapCoElements_id (W : Cᵒᵖ ⥤ Type w) :
    (𝟙 W : W ⟶ W).mapCoElements = 𝟭 W.CoElements :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Functor.CoElements.hom_ext (by simp))

/-- `NatTrans.mapCoElements` preserves composition of natural transformations strictly. -/
theorem NatTrans.mapCoElements_comp {W W' W'' : Cᵒᵖ ⥤ Type w} (η : W ⟶ W') (θ : W' ⟶ W'') :
    (η ≫ θ).mapCoElements = η.mapCoElements ⋙ θ.mapCoElements :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Functor.CoElements.hom_ext (by simp))

end CoElements

/-! ### 2. The Contravariant Fiber Presheaf -/

namespace Functor
section FiberPresheaf
variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

section SingleFibration
variable (p : E ⥤ C) [p.IsDiscreteFibration]

/-- The contravariant *fiber presheaf* `∇ p : Cᵒᵖ ⥤ Type u₂` of a discrete fibration `p : E ⥤ C`,
sending `X` to `{ e : E // p.obj e = X.unop }` and `u : X ⟶ Y` to unique-lift domain reindexing. -/
@[implicit_reducible]
noncomputable def fiberPresheaf : Cᵒᵖ ⥤ Type u₂ where
  obj X := { e : E // p.obj e = X.unop }
  map u := ↾fun s ↦
    ⟨IsDiscreteFibration.liftObj p s.val (u.unop ≫ eqToHom s.property.symm),
     IsDiscreteFibration.liftObj_proj p s.val (u.unop ≫ eqToHom s.property.symm)⟩
  map_id X := by rcases X with ⟨c⟩; ext ⟨e, he⟩; change p.obj e = c at he; subst he; simp
  map_comp {X _ _} u v := by
    rcases X with ⟨c⟩; ext ⟨e, he⟩; change p.obj e = c at he; subst he
    simpa using IsDiscreteFibration.liftObj_comp p e v.unop u.unop

lemma fiberPresheaf_def :
    p.fiberPresheaf =
      { obj := fun X ↦ { e : E // p.obj e = X.unop }
        map := fun u ↦ ↾fun s ↦
          ⟨IsDiscreteFibration.liftObj p s.val (u.unop ≫ eqToHom s.property.symm),
           IsDiscreteFibration.liftObj_proj p s.val (u.unop ≫ eqToHom s.property.symm)⟩
        map_id := p.fiberPresheaf.map_id, map_comp := p.fiberPresheaf.map_comp } := rfl

@[simp, grind =] lemma fiberPresheaf_obj (X : Cᵒᵖ) :
    p.fiberPresheaf.obj X = { e : E // p.obj e = X.unop } := rfl

@[simp, grind =] lemma fiberPresheaf_map_apply_val {X Y : Cᵒᵖ} (u : X ⟶ Y)
    (s : { e : E // p.obj e = X.unop }) :
    (dsimp% p.fiberPresheaf.map u s).val =
      IsDiscreteFibration.liftObj p s.val (u.unop ≫ eqToHom s.property.symm) := rfl

/-- Canonical bijection between `p.Fiber c` and `p.fiberPresheaf.obj (Opposite.op c)`. -/
def fiberEquivFiberPresheafObj (c : C) : p.Fiber c ≃ p.fiberPresheaf.obj (Opposite.op c) :=
  ⟨fun s ↦ ⟨s.val, s.property⟩, fun s ↦ ⟨s.val, s.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma fiberEquivFiberPresheafObj_def (c : C) :
    p.fiberEquivFiberPresheafObj c =
      ⟨fun s ↦ ⟨s.val, s.property⟩, fun s ↦ ⟨s.val, s.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma fiberEquivFiberPresheafObj_apply_val (c : C) (s : p.Fiber c) :
    (dsimp% p.fiberEquivFiberPresheafObj c s).val = s.val := rfl

@[simp, grind =] lemma fiberEquivFiberPresheafObj_symm_apply_val (c : C)
    (s : { e : E // p.obj e = c }) :
    (dsimp% (p.fiberEquivFiberPresheafObj c).symm s).val = s.val := rfl

lemma fiberPresheaf_map_id_apply (X : Cᵒᵖ) (s : { e : E // p.obj e = X.unop }) :
    p.fiberPresheaf.map (𝟙 X) s = s := ConcreteCategory.congr_hom (p.fiberPresheaf.map_id X) s

lemma fiberPresheaf_map_comp_apply {X Y Z : Cᵒᵖ} (u : X ⟶ Y) (v : Y ⟶ Z)
    (s : { e : E // p.obj e = X.unop }) :
    p.fiberPresheaf.map (u ≫ v) s = p.fiberPresheaf.map v (p.fiberPresheaf.map u s) :=
  ConcreteCategory.congr_hom (p.fiberPresheaf.map_comp u v) s

/-- Fiber transport equivalence `{ x : E // p.obj x = b } ≃ { x : E // p.obj x = a }` induced by a
base isomorphism `e : a ≅ b` along a discrete fibration `p : E ⥤ C`. -/
@[simps] noncomputable def fiberPresheafEquiv {a b : C} (e : a ≅ b) :
    { x : E // p.obj x = b } ≃ { x : E // p.obj x = a } where
  toFun := p.fiberPresheaf.map e.hom.op
  invFun := p.fiberPresheaf.map e.inv.op
  left_inv s := by
    rw [← p.fiberPresheaf_map_comp_apply, ← op_comp, e.inv_hom_id, op_id,
      p.fiberPresheaf_map_id_apply]
  right_inv t := by
    rw [← p.fiberPresheaf_map_comp_apply, ← op_comp, e.hom_inv_id, op_id,
      p.fiberPresheaf_map_id_apply]

lemma eq_fiberPresheaf_map_of_isHomLift {c c' : C} {e e' : E} (he : p.obj e = c)
    (he' : p.obj e' = c') (f : c ⟶ c') (φ : e ⟶ e') [p.IsHomLift f φ] :
    p.fiberPresheaf.map f.op ⟨e', he'⟩ = ⟨e, he⟩ := by
  have hlift : p.IsHomLift (f ≫ eqToHom he'.symm) φ :=
    IsHomLift.of_fac' p (f ≫ eqToHom he'.symm) φ he rfl (by simpa using IsHomLift.fac' p f φ)
  exact Subtype.ext (@IsDiscreteFibration.eq_liftObj_of_isHomLift _ _ _ _ p _ _ _ _
    (f ≫ eqToHom he'.symm) φ hlift).symm

@[simp, grind =] lemma fiberPresheaf_map_map_self {e e' : E} (φ : e ⟶ e') :
    (dsimp% p.fiberPresheaf.map (p.map φ).op ⟨e', rfl⟩) = ⟨e, rfl⟩ :=
  eq_fiberPresheaf_map_of_isHomLift p rfl rfl (p.map φ) φ
end SingleFibration

/-- Natural transformation `p.fiberPresheaf ⟶ q.fiberPresheaf` induced by `H : E ⥤ F` (`H ⋙ q =
p`). -/
noncomputable def fiberPresheafMap {F : Type u₂} [Category.{v₃} F] {p : E ⥤ C} {q : F ⥤ C}
    [p.IsDiscreteFibration] [q.IsDiscreteFibration]
    (H : E ⥤ F) (hH : H ⋙ q = p) : p.fiberPresheaf ⟶ q.fiberPresheaf where
  app _ := ↾fun s ↦ ⟨H.obj s.val, (Functor.congr_obj hH s.val).trans s.property⟩
  naturality {X Y} u := by
    rcases X with ⟨c'⟩; ext ⟨e', he'⟩; change p.obj e' = c' at he'; subst he'
    let f : Y.unop ⟶ p.obj e' := u.unop
    let φ : IsDiscreteFibration.liftObj p e' (f ≫ 𝟙 (p.obj e')) ⟶ e' :=
      IsDiscreteFibration.liftHom p e' (f ≫ 𝟙 (p.obj e'))
    have hφ_p : p.IsHomLift f φ := by
      simpa using (inferInstance : p.IsHomLift (f ≫ 𝟙 (p.obj e')) φ)
    have hφ_q : q.IsHomLift f (H.map φ) := by
      have hdom : q.obj (H.obj (IsDiscreteFibration.liftObj p e' (f ≫ 𝟙 (p.obj e')))) = Y.unop :=
        (Functor.congr_obj hH _).trans (@IsHomLift.domain_eq _ _ _ _ p _ _ _ _ f φ hφ_p)
      refine IsHomLift.of_fac' q f (H.map φ) hdom (Functor.congr_obj hH e') ?_
      have hmap := Functor.congr_hom hH φ; simp only [Functor.comp_map] at hmap
      rw [hmap, @IsHomLift.fac' _ _ _ _ p _ _ _ _ f φ hφ_p]; simp
    exact Subtype.ext (congrArg Subtype.val (@eq_fiberPresheaf_map_of_isHomLift _ _ _ _ q _
      Y.unop (p.obj e') _ _ _ (Functor.congr_obj hH e') f (H.map φ) hφ_q).symm)

lemma fiberPresheafMap_def {F : Type u₂} [Category.{v₃} F] {p : E ⥤ C} {q : F ⥤ C}
    [p.IsDiscreteFibration] [q.IsDiscreteFibration] (H : E ⥤ F) (hH : H ⋙ q = p) :
    fiberPresheafMap H hH =
      { app := fun _ ↦ ↾fun s ↦ ⟨H.obj s.val, (Functor.congr_obj hH s.val).trans s.property⟩
        naturality := (fiberPresheafMap H hH).naturality } := rfl

@[simp, grind =] lemma fiberPresheafMap_app_apply_val {F : Type u₂} [Category.{v₃} F]
    {p : E ⥤ C} {q : F ⥤ C} [p.IsDiscreteFibration] [q.IsDiscreteFibration]
    (H : E ⥤ F) (hH : H ⋙ q = p) (X : Cᵒᵖ) (s : { e : E // p.obj e = X.unop }) :
    (dsimp% (fiberPresheafMap H hH).app X s).val = H.obj s.val := rfl

/-- Applying `Functor.fiberPresheafMap` to `𝟭 E` yields `𝟙 p.fiberPresheaf`. -/
@[simp, grind =] theorem fiberPresheafMap_id (p : E ⥤ C) [p.IsDiscreteFibration]
    (hp : 𝟭 E ⋙ p = p := rfl) : fiberPresheafMap (𝟭 E) hp = 𝟙 p.fiberPresheaf := by ext X s; rfl

/-- `Functor.fiberPresheafMap` preserves composition of functors strictly over `C`. -/
theorem fiberPresheafMap_comp {F G : Type u₂} [Category.{v₃} F] [Category.{v} G]
    {p : E ⥤ C} {q : F ⥤ C} {r : G ⥤ C}
    [p.IsDiscreteFibration] [q.IsDiscreteFibration] [r.IsDiscreteFibration]
    (H₁ : E ⥤ F) (H₂ : F ⥤ G) (hH₁ : H₁ ⋙ q = p) (hH₂ : H₂ ⋙ r = q)
    (hH₁₂ : (H₁ ⋙ H₂) ⋙ r = p := by rw [Functor.assoc, hH₂, hH₁]) :
    fiberPresheafMap (H₁ ⋙ H₂) hH₁₂ = fiberPresheafMap H₁ hH₁ ≫ fiberPresheafMap H₂ hH₂ := by
  ext X s; rfl
end FiberPresheaf
end Functor

/-! ### 3. Discrete Fibration Equivalence and Grothendieck Embedding -/

namespace Functor.CoElements
section GeneralUniverses
variable {C : Type u₁} [Category.{v₁} C] (W : Cᵒᵖ ⥤ Type w)

/-- For every presheaf `W : Cᵒᵖ ⥤ Type w`, `CoElements.π W : W.CoElements ⥤ C` is a discrete
fibration. -/
instance instIsDiscreteFibrationπ : (π W).IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro y c f
    let φ : (⟨c, W.map f.op y.val⟩ : W.CoElements) ⟶ y := homMk f rfl
    exact ⟨⟨c, W.map f.op y.val⟩, φ, IsHomLift.map (p := π W) φ⟩
  · rintro y ⟨pt₁, val₁⟩ ⟨pt₂, val₂⟩ c f φ₁ φ₂ h₁ h₂
    have hx₁ : pt₁ = c := @IsHomLift.domain_eq _ _ _ _ (π W) _ _ _ _ f φ₁ h₁
    have hx₂ : pt₂ = c := @IsHomLift.domain_eq _ _ _ _ (π W) _ _ _ _ f φ₂ h₂
    subst hx₁ hx₂
    have hφ₁ : φ₁.hom = f := by simpa using @IsHomLift.fac' _ _ _ _ (π W) _ _ _ _ f φ₁ h₁
    have hφ₂ : φ₂.hom = f := by simpa using @IsHomLift.fac' _ _ _ _ (π W) _ _ _ _ f φ₂ h₂
    have hv : val₁ = val₂ := (φ₁.map_val).symm.trans (by rw [hφ₁, ← hφ₂]; exact φ₂.map_val)
    subst hv; exact ⟨rfl, hom_ext (by simpa using hφ₁.trans hφ₂.symm)⟩

/-- Canonical equivalence `W.CoElements ≌ W.Elementsᵒᵖ` over `C`. -/
@[simps, implicit_reducible]
def equivElementsOp : W.CoElements ≌ W.Elementsᵒᵖ where
  functor.obj x := Opposite.op (W.elementsMk (Opposite.op x.pt) x.val)
  functor.map f := (Functor.Elements.homMk f.hom.op f.map_val).op
  inverse.obj z := ⟨z.unop.obj.unop, z.unop.val⟩
  inverse.map f := ⟨f.unop.hom.unop, f.unop.map_val⟩
  unitIso := Iso.refl _
  counitIso := Iso.refl _

lemma equivElementsOp_def :
    (equivElementsOp W).functor =
      { obj := fun x ↦ Opposite.op (W.elementsMk (Opposite.op x.pt) x.val)
        map := fun f ↦ (Functor.Elements.homMk f.hom.op f.map_val).op } := rfl

/-- `equivElementsOp W` commutes strictly with the base projections to `C`. -/
@[simp, grind =] theorem equivElementsOp_functor_comp_leftOp_π :
    (equivElementsOp W).functor ⋙ (Functor.Elements.π W).leftOp = π W := rfl

/-- `(equivElementsOp W).inverse` commutes strictly with the base projections to `C`. -/
@[simp, grind =] theorem equivElementsOp_inverse_comp_π :
    (equivElementsOp W).inverse ⋙ π W = (Functor.Elements.π W).leftOp := rfl

private lemma eval_fiberPresheaf_π_map {X Y : Cᵒᵖ} (u : X ⟶ Y)
    (s : { z : W.CoElements // z.pt = X.unop }) :
    W.map (eqToHom ((π W).fiberPresheaf.map u s).property.symm).op
        ((π W).fiberPresheaf.map u s).val.val =
      W.map u (W.map (eqToHom s.property.symm).op s.val.val) := by
  rcases X with ⟨c'⟩; rcases s with ⟨z, hz⟩; change z.pt = c' at hz; subst hz
  let f : Y.unop ⟶ z.pt := u.unop
  let φ : (⟨Y.unop, W.map f.op z.val⟩ : W.CoElements) ⟶ z := homMk f rfl
  have : (π W).IsHomLift f φ := IsHomLift.map (p := π W) φ
  have heq := Functor.eq_fiberPresheaf_map_of_isHomLift (π W)
    (e := ⟨Y.unop, W.map f.op z.val⟩) (e' := z) rfl rfl f φ
  change (π W).fiberPresheaf.map u ⟨z, rfl⟩ = ⟨⟨Y.unop, W.map u z.val⟩, rfl⟩ at heq
  rw [heq]; simp

/-- Natural isomorphism `(π W).fiberPresheaf ≅ W ⋙ uliftFunctor.{u₁}` in arbitrary universes. -/
noncomputable def fiberPresheafπIsoULift : (π W).fiberPresheaf ≅ W ⋙ uliftFunctor.{u₁} :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso ⟨fun s ↦ ULift.up (W.map (eqToHom s.property.symm).op s.val.val),
      fun v ↦ ⟨⟨X.unop, v.down⟩, rfl⟩,
      fun ⟨⟨c', v⟩, hX⟩ ↦ by rcases X with ⟨c⟩; change c' = c at hX; subst hX; simp,
      fun ⟨v⟩ ↦ by simp⟩)
    (fun u ↦ by ext s; exact congrArg ULift.up (eval_fiberPresheaf_π_map W u s))

@[simp, grind =] lemma fiberPresheafπIsoULift_hom_app_apply (X : Cᵒᵖ)
    (s : { z : W.CoElements // z.pt = X.unop }) :
    (dsimp% (fiberPresheafπIsoULift W).hom.app X s) =
      ULift.up (W.map (eqToHom s.property.symm).op s.val.val) := rfl

@[simp, grind =] lemma fiberPresheafπIsoULift_inv_app_apply (X : Cᵒᵖ) (v : ULift.{u₁} (W.obj X)) :
    (dsimp% (fiberPresheafπIsoULift W).inv.app X v) = ⟨⟨X.unop, v.down⟩, rfl⟩ := rfl
end GeneralUniverses

section MatchingUniverse
variable {C : Type u} [Category.{v} C] (W : Cᵒᵖ ⥤ Type u)

/-- Natural isomorphism `(π W).fiberPresheaf ≅ W` for `W : Cᵒᵖ ⥤ Type u`, given by fiberwise
evaluation along `(eqToHom s.2.symm).op`. -/
@[simps! hom_app inv_app]
noncomputable def fiberPresheafπIso : (π W).fiberPresheaf ≅ W :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso ⟨fun s ↦ W.map
        (eqToHom s.property.symm).op s.val.val, fun v ↦ ⟨⟨X.unop, v⟩, rfl⟩,
      fun ⟨⟨c', v⟩, hX⟩ ↦ by rcases X with ⟨c⟩; change c' = c at hX; subst hX; simp,
      fun _ ↦ by simp⟩)
    (fun u ↦ by ext s; exact eval_fiberPresheaf_π_map W u s)

lemma fiberPresheafπIso_def (X : Cᵒᵖ) (s : { z : W.CoElements // z.pt = X.unop }) :
    (dsimp% (fiberPresheafπIso W).hom.app X s) = W.map (eqToHom s.property.symm).op s.val.val := rfl

@[grind =] lemma fiberPresheafπIso_hom_app_mk (X : Cᵒᵖ) (v : W.obj X) :
    (fiberPresheafπIso W).hom.app X ⟨⟨X.unop, v⟩, rfl⟩ = v := by simp

/-- Naturality of `fiberPresheafπIso` with respect to presheaf morphisms `η : W ⟶ W'`. -/
theorem fiberPresheafMap_mapCoElements_comp_fiberPresheafπIso_hom
    {W' : Cᵒᵖ ⥤ Type u} (η : W ⟶ W') :
    Functor.fiberPresheafMap η.mapCoElements (NatTrans.mapCoElements_comp_π η) ≫
        (fiberPresheafπIso W').hom = (fiberPresheafπIso W).hom ≫ η := by
  ext X ⟨⟨c', v⟩, hX⟩; rcases X with ⟨c⟩; change c' = c at hX; subst hX
  dsimp [Functor.fiberPresheafMap]; simp
end MatchingUniverse
end Functor.CoElements

namespace Functor
section StrictComparison
variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

section SingleFibration
variable (p : E ⥤ C) [p.IsDiscreteFibration]

/-- Canonical comparison functor `Ψ_p : E ⥤ p.fiberPresheaf.CoElements` over `C` for a discrete
fibration `p : E ⥤ C`, sending `e` to `(p.obj e, ⟨e, rfl⟩)` and `φ` to `p.map φ`. -/
@[simps!, implicit_reducible]
noncomputable def toCoElementsFiberPresheaf : E ⥤ p.fiberPresheaf.CoElements :=
  { obj := fun e ↦ ⟨p.obj e, ⟨e, rfl⟩⟩
    map := fun φ ↦ CoElements.homMk (p.map φ) (p.fiberPresheaf_map_map_self φ) }

lemma toCoElementsFiberPresheaf_def : p.toCoElementsFiberPresheaf =
    { obj := fun e ↦ ⟨p.obj e, ⟨e, rfl⟩⟩
      map := fun φ ↦ CoElements.homMk (p.map φ) (p.fiberPresheaf_map_map_self φ) } := rfl

private lemma map_liftHom_fromCoElements {z₁ z₂ : p.fiberPresheaf.CoElements} (f : z₁ ⟶ z₂) :
    p.map (eqToHom ((congrArg Subtype.val f.map_val).symm.trans
        (fiberPresheaf_map_apply_val p f.hom.op z₂.val)) ≫
      IsDiscreteFibration.liftHom p z₂.val.val (f.hom ≫ eqToHom z₂.val.property.symm)) =
      eqToHom z₁.val.property ≫ f.hom ≫ eqToHom z₂.val.property.symm := by
  rw [p.map_comp, eqToHom_map, IsDiscreteFibration.map_liftHom]; simp

/-- Strict inverse functor `Φ_p : p.fiberPresheaf.CoElements ⥤ E` over `C` for a discrete
fibration `p : E ⥤ C`, sending `(c, ⟨e, he⟩)` to `e` and morphisms to unique `p`-lifts. -/
@[simps, implicit_reducible]
noncomputable def fromCoElementsFiberPresheaf : p.fiberPresheaf.CoElements ⥤ E where
  obj z := z.val.val
  map {_ z₂} f := eqToHom ((congrArg Subtype.val f.map_val).symm.trans
    (fiberPresheaf_map_apply_val p f.hom.op z₂.val)) ≫
    IsDiscreteFibration.liftHom p z₂.val.val (f.hom ≫ eqToHom z₂.val.property.symm)
  map_id z := (IsDiscreteFibration.faithful p).map_injective <| by
    rw [map_liftHom_fromCoElements p (𝟙 z), p.map_id]; simp
  map_comp f g := (IsDiscreteFibration.faithful p).map_injective <| by
    rw [map_liftHom_fromCoElements p (f ≫ g), p.map_comp, map_liftHom_fromCoElements p f,
      map_liftHom_fromCoElements p g]; simp

lemma fromCoElementsFiberPresheaf_def : p.fromCoElementsFiberPresheaf =
    { obj := fun z ↦ z.val.val
      map := fun {_ z₂} f ↦ eqToHom ((congrArg Subtype.val f.map_val).symm.trans
        (fiberPresheaf_map_apply_val p f.hom.op z₂.val)) ≫
        IsDiscreteFibration.liftHom p z₂.val.val (f.hom ≫ eqToHom z₂.val.property.symm)
      map_id := p.fromCoElementsFiberPresheaf.map_id
      map_comp := p.fromCoElementsFiberPresheaf.map_comp } := rfl

/-- `toCoElementsFiberPresheaf p` commutes strictly with the base projections (`π ∘ Ψ_p = p`). -/
@[simp, grind =] theorem toCoElementsFiberPresheaf_comp_π :
    p.toCoElementsFiberPresheaf ⋙ CoElements.π p.fiberPresheaf = p := rfl

/-- `fromCoElementsFiberPresheaf p` commutes strictly with the base projections (`p ∘ Φ_p = π`). -/
@[simp, grind =] theorem fromCoElementsFiberPresheaf_comp :
    p.fromCoElementsFiberPresheaf ⋙ p = CoElements.π p.fiberPresheaf :=
  Functor.ext (fun z ↦ z.val.property) (fun _ _ f ↦ map_liftHom_fromCoElements p f)

/-- `toCoElementsFiberPresheaf p` followed by `fromCoElementsFiberPresheaf p` equals `𝟭 E`. -/
@[simp, grind =] theorem toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf :
    p.toCoElementsFiberPresheaf ⋙ p.fromCoElementsFiberPresheaf = 𝟭 E := by
  refine Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ (IsDiscreteFibration.faithful p).map_injective ?_)
  exact (map_liftHom_fromCoElements p (p.toCoElementsFiberPresheaf.map φ)).trans (by simp)

/-- `fromCoElementsFiberPresheaf p` followed by `toCoElementsFiberPresheaf p` equals
`𝟭 p.fiberPresheaf.CoElements`. -/
@[simp, grind =] theorem fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf :
    p.fromCoElementsFiberPresheaf ⋙ p.toCoElementsFiberPresheaf =
      𝟭 p.fiberPresheaf.CoElements := by
  have hobj : ∀ z : p.fiberPresheaf.CoElements,
      (p.fromCoElementsFiberPresheaf ⋙ p.toCoElementsFiberPresheaf).obj z =
        (𝟭 p.fiberPresheaf.CoElements).obj z := by
    rintro ⟨c, ⟨e, he⟩⟩; change p.obj e = c at he; subst he; rfl
  exact Functor.ext hobj (fun _ _ _ ↦ CoElements.hom_ext (by simp [eqToHom_map]))

/-- Categorical equivalence `E ≌ p.fiberPresheaf.CoElements` induced by `Ψ_p` and `Φ_p`. -/
@[simps functor inverse]
noncomputable def coElementsFiberPresheafEquivalence : E ≌ p.fiberPresheaf.CoElements where
  functor := p.toCoElementsFiberPresheaf
  inverse := p.fromCoElementsFiberPresheaf
  unitIso := eqToIso p.toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf.symm
  counitIso := eqToIso p.fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf
  functor_unitIso_comp _ := by apply CoElements.hom_ext; simp
end SingleFibration

/-- Naturality of `toCoElementsFiberPresheaf` on functors `H : E ⥤ F` satisfying `H ⋙ q = p`. -/
theorem comp_toCoElementsFiberPresheaf {F : Type u₂} [Category.{v₃} F] {p : E ⥤ C} {q : F ⥤ C}
    [p.IsDiscreteFibration] [q.IsDiscreteFibration] (H : E ⥤ F) (hH : H ⋙ q = p) :
    H ⋙ q.toCoElementsFiberPresheaf =
      p.toCoElementsFiberPresheaf ⋙ (fiberPresheafMap H hH).mapCoElements := by
  refine Functor.ext (fun e ↦ ?_) (fun _ _ φ ↦ CoElements.hom_ext ?_)
  · let hc : q.obj (H.obj e) = p.obj e := Functor.congr_obj hH e
    have hlift : q.IsHomLift (eqToHom hc) (𝟙 (H.obj e)) :=
      IsHomLift.of_fac q (eqToHom hc) (𝟙 (H.obj e)) rfl hc (by simp)
    exact CoElements.ext_of_eq hc (@eq_fiberPresheaf_map_of_isHomLift _ _ _ _ q _ _ _ _ _ rfl hc
      (eqToHom hc) (𝟙 (H.obj e)) hlift)
  · simpa [CoElements.eqToHom_hom] using Functor.congr_hom hH φ

/-- Any functor admitting a strict two-sided inverse is a discrete fibration. -/
theorem IsDiscreteFibration.of_comp_eq_id {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (Ψ : D₁ ⥤ D₂) (Φ : D₂ ⥤ D₁) (hΨΦ : Ψ ⋙ Φ = 𝟭 D₁) (hΦΨ : Φ ⋙ Ψ = 𝟭 D₂) :
    Ψ.IsDiscreteFibration := by
  have hΨ_faith : Ψ.Faithful := ⟨fun {_ _} {f₁ f₂} h ↦ by
    have h₁ := Functor.congr_hom hΨΦ f₁
    have h₂ := Functor.congr_hom hΨΦ f₂
    rw [Functor.comp_map, congrArg Φ.map h] at h₁
    exact (cancel_epi _).mp ((cancel_mono _).mp (by simpa using h₁.symm.trans h₂))⟩
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x z f
    let φ : Φ.obj z ⟶ x := Φ.map f ≫ eqToHom (Functor.congr_obj hΨΦ x)
    refine ⟨Φ.obj z, φ, IsHomLift.of_fac' Ψ f φ (Functor.congr_obj hΦΨ z) rfl ?_⟩
    have hnat := Functor.congr_hom hΦΨ f; simp only [Functor.comp_map, Functor.id_map] at hnat
    dsimp [φ]; rw [Ψ.map_comp, eqToHom_map, hnat]; simp
  · intro x y₁ y₂ z f φ₁ φ₂ h₁ h₂
    have hy₁ : y₁ = Φ.obj z := (Functor.congr_obj hΨΦ y₁).symm.trans
      (congrArg Φ.obj (@IsHomLift.domain_eq _ _ _ _ Ψ _ _ _ _ f φ₁ h₁))
    have hy₂ : y₂ = Φ.obj z := (Functor.congr_obj hΨΦ y₂).symm.trans
      (congrArg Φ.obj (@IsHomLift.domain_eq _ _ _ _ Ψ _ _ _ _ f φ₂ h₂))
    cases hy₁.trans hy₂.symm
    exact ⟨rfl, by
      rw [eqToHom_refl, Category.id_comp]
      exact hΨ_faith.map_injective ((@IsHomLift.fac' _ _ _ _ Ψ _ _ _ _ f φ₁ h₁).trans
        (@IsHomLift.fac' _ _ _ _ Ψ _ _ _ _ f φ₂ h₂).symm)⟩

/-- Discrete fibrations are invariant under strict category isomorphisms over the base `B`. -/
theorem IsDiscreteFibration.of_strict_iso_over {D₁ D₂ B : Type*}
    [Category* D₁] [Category* D₂] [Category* B] {p : D₁ ⥤ B} {q : D₂ ⥤ B} [q.IsDiscreteFibration]
    (Ψ : D₁ ⥤ D₂) (Φ : D₂ ⥤ D₁) (hΨΦ : Ψ ⋙ Φ = 𝟭 D₁) (hΦΨ : Φ ⋙ Ψ = 𝟭 D₂)
    (hΨ : Ψ ⋙ q = p) : p.IsDiscreteFibration := by
  have : Ψ.IsDiscreteFibration := IsDiscreteFibration.of_comp_eq_id Ψ Φ hΨΦ hΦΨ
  exact hΨ ▸ IsDiscreteFibration.comp Ψ q

/-- A functor `p : E ⥤ C` (`E, C : Type u`) is a discrete fibration if and only if it is strictly
isomorphic over `C` to `CoElements.π W : W.CoElements ⥤ C` for some presheaf `W : Cᵒᵖ ⥤ Type u`. -/
theorem isDiscreteFibration_iff_exists_iso_coElements
    {C : Type u} [Category.{v₁} C] {E : Type u} [Category.{v₂} E] (p : E ⥤ C) :
    p.IsDiscreteFibration ↔
      ∃ (W : Cᵒᵖ ⥤ Type u) (Ψ : E ⥤ W.CoElements) (Φ : W.CoElements ⥤ E),
        Ψ ⋙ Φ = 𝟭 E ∧ Φ ⋙ Ψ = 𝟭 W.CoElements ∧
          Ψ ⋙ CoElements.π W = p ∧ Φ ⋙ p = CoElements.π W where
  mp _ :=
    ⟨p.fiberPresheaf, p.toCoElementsFiberPresheaf, p.fromCoElementsFiberPresheaf,
     p.toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf,
     p.fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf,
     p.toCoElementsFiberPresheaf_comp_π, p.fromCoElementsFiberPresheaf_comp⟩
  mpr := by
    rintro ⟨W, Ψ, Φ, hΨΦ, hΦΨ, hΨ, -⟩
    exact IsDiscreteFibration.of_strict_iso_over (q := CoElements.π W) Ψ Φ hΨΦ hΦΨ hΨ

end StrictComparison
end Functor

/-! ### 4. The Slice Subcategory `DiscreteFibrationOver C` and Presheaf Equivalence -/

section SliceEquivalence

/-- The object property on `Over (Cat.of C)` singling out discrete fibrations `p : E ⥤ C`. -/
def isDiscreteFibrationOver (C : Type u) [Category.{v} C] : ObjectProperty (Over (Cat.of C)) :=
  fun X ↦ X.hom.toFunctor.IsDiscreteFibration

lemma isDiscreteFibrationOver_def (C : Type u) [Category.{v} C] :
    isDiscreteFibrationOver C = fun X ↦ X.hom.toFunctor.IsDiscreteFibration := rfl

@[simp, grind =] lemma isDiscreteFibrationOver_iff {C : Type u} [Category.{v} C]
    (X : Over (Cat.of C)) : isDiscreteFibrationOver C X ↔ X.hom.toFunctor.IsDiscreteFibration :=
  Iff.rfl

/-- Discrete fibrations in `Over (Cat.of C)` are closed under slice isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsDiscreteFibrationOver (C : Type u) [Category.{v} C] :
    (isDiscreteFibrationOver C).IsClosedUnderIsomorphisms where
  of_iso {X _} e hX := by
    have : X.hom.toFunctor.IsDiscreteFibration := hX
    exact Functor.IsDiscreteFibration.of_strict_iso_over e.inv.left.toFunctor e.hom.left.toFunctor
      (congrArg Cat.Hom.toFunctor (Over.inv_left_hom_left e))
      (congrArg Cat.Hom.toFunctor (Over.hom_left_inv_left e))
      (congrArg Cat.Hom.toFunctor (Over.w e.inv))

/-- The full subcategory `DFib/C` of `Over (Cat.of C)` spanned by discrete fibrations over `C`
whose total category lies in `Cat.{v, u}`. -/
abbrev DiscreteFibrationOver (C : Type u) [Category.{v} C] :=
  (isDiscreteFibrationOver C).FullSubcategory

namespace DiscreteFibrationOver
/-- Every object of `DiscreteFibrationOver C` has a discrete-fibration projection to `C`. -/
instance instIsDiscreteFibration {C : Type u} [Category.{v} C] (X : DiscreteFibrationOver C) :
    X.obj.hom.toFunctor.IsDiscreteFibration := X.property

/-- Bundle a discrete fibration `p : E ⥤ C` as an object of `DiscreteFibrationOver C`. -/
@[simps] def mk {C : Type u} [Category.{v} C] {E : Type u} [Category.{v} E]
    (p : E ⥤ C) [hp : p.IsDiscreteFibration] : DiscreteFibrationOver C := ⟨Over.mk p.toCatHom, hp⟩

lemma mk_def {C : Type u} [Category.{v} C] {E : Type u} [Category.{v} E]
    (p : E ⥤ C) [hp : p.IsDiscreteFibration] : mk p = ⟨Over.mk p.toCatHom, hp⟩ := rfl

section
variable (C : Type u) [Category.{v} C]
/-- Full and faithful forgetful inclusion functor `DiscreteFibrationOver C ⥤ Over (Cat.of C)`. -/
@[simps!, implicit_reducible]
def toOver : DiscreteFibrationOver C ⥤ Over (Cat.of C) := (isDiscreteFibrationOver C).ι

lemma toOver_def : toOver C = (isDiscreteFibrationOver C).ι := rfl

/-- Fullness of `DiscreteFibrationOver.toOver C`. -/
instance instFullToOver : (toOver C).Full := ObjectProperty.full_ι _

/-- Faithfulness of `DiscreteFibrationOver.toOver C`. -/
instance instFaithfulToOver : (toOver C).Faithful := ObjectProperty.faithful_ι _

/-- Fiber-presheaf functor `∇ : DiscreteFibrationOver C ⥤ (Cᵒᵖ ⥤ Type u)`. -/
@[simps] noncomputable def fiberPresheafFunctor : DiscreteFibrationOver C ⥤ (Cᵒᵖ ⥤ Type u) where
  obj X := X.obj.hom.toFunctor.fiberPresheaf
  map f := Functor.fiberPresheafMap f.hom.left.toFunctor
    (congrArg Cat.Hom.toFunctor (Over.w f.hom))
  map_id X := Functor.fiberPresheafMap_id X.obj.hom.toFunctor
  map_comp f g := Functor.fiberPresheafMap_comp f.hom.left.toFunctor g.hom.left.toFunctor
    (congrArg Cat.Hom.toFunctor (Over.w f.hom)) (congrArg Cat.Hom.toFunctor (Over.w g.hom)) _

/-- Contravariant Grothendieck functor `∫_C : (Cᵒᵖ ⥤ Type u) ⥤ DiscreteFibrationOver C`. -/
@[simps, implicit_reducible]
def coElementsFunctor : (Cᵒᵖ ⥤ Type u) ⥤ DiscreteFibrationOver C where
  obj W := mk (Functor.CoElements.π W)
  map η := ObjectProperty.homMk
    (Over.homMk η.mapCoElements.toCatHom (Cat.Hom.ext (NatTrans.mapCoElements_comp_π η)))
  map_id W := by ext : 2; exact Cat.Hom.ext (NatTrans.mapCoElements_id W)
  map_comp η θ := by ext : 2; exact Cat.Hom.ext (NatTrans.mapCoElements_comp η θ)
end
end DiscreteFibrationOver

/-- Canonical slice isomorphism `X ≅ Over.mk (CoElements.π X.hom.toFunctor.fiberPresheaf).toCatHom`
in `Over (Cat.of C)` when `X.hom.toFunctor` is a discrete fibration. -/
@[simps!] noncomputable def overIsoCoElementsFiberPresheaf {C : Type u} [Category.{v} C]
    (X : Over (Cat.of C)) [X.hom.toFunctor.IsDiscreteFibration] :
    X ≅ Over.mk (Functor.CoElements.π X.hom.toFunctor.fiberPresheaf).toCatHom :=
  Over.isoMk
    ⟨X.hom.toFunctor.toCoElementsFiberPresheaf.toCatHom,
     X.hom.toFunctor.fromCoElementsFiberPresheaf.toCatHom,
     Cat.Hom.ext X.hom.toFunctor.toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf,
     Cat.Hom.ext X.hom.toFunctor.fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf⟩
    (Cat.Hom.ext X.hom.toFunctor.toCoElementsFiberPresheaf_comp_π)

section
variable (C : Type u) [Category.{v} C]
/-- Categorical equivalence `DiscreteFibrationOver C ≌ (Cᵒᵖ ⥤ Type u)` between discrete fibrations
over `C` (in `Cat.{v, u}`) and contravariant `Type u`-valued presheaves on `C`. -/
@[simps] noncomputable def discreteFibrationOverEquivalence :
    DiscreteFibrationOver C ≌ (Cᵒᵖ ⥤ Type u) where
  functor := DiscreteFibrationOver.fiberPresheafFunctor C
  inverse := DiscreteFibrationOver.coElementsFunctor C
  unitIso := NatIso.ofComponents
    (fun X ↦ (isDiscreteFibrationOver C).isoMk (overIsoCoElementsFiberPresheaf X.obj))
    (fun f ↦ by
      ext : 2; exact Cat.Hom.ext (Functor.comp_toCoElementsFiberPresheaf f.hom.left.toFunctor
        (congrArg Cat.Hom.toFunctor (Over.w f.hom))))
  counitIso := NatIso.ofComponents (fun W ↦ Functor.CoElements.fiberPresheafπIso W)
    (fun η ↦ Functor.CoElements.fiberPresheafMap_mapCoElements_comp_fiberPresheafπIso_hom _ η)
  functor_unitIso_comp X := by
    ext U ⟨e, he⟩; rcases U with ⟨c⟩; change X.obj.hom.toFunctor.obj e = c at he; subst he
    exact X.obj.hom.toFunctor.fiberPresheaf_map_id_apply _ ⟨e, rfl⟩

lemma discreteFibrationOverEquivalence_def :
    (discreteFibrationOverEquivalence C).functor = DiscreteFibrationOver.fiberPresheafFunctor C :=
  rfl

/-- The Grothendieck category-of-elements slice embedding `(Cᵒᵖ ⥤ Type u) ⥤ Over (Cat.of C)`,
equal to `(discreteFibrationOverEquivalence C).inverse ⋙ DiscreteFibrationOver.toOver C`. -/
@[simps!, implicit_reducible]
def coElementsOverFunctor : (Cᵒᵖ ⥤ Type u) ⥤ Over (Cat.of C) :=
  DiscreteFibrationOver.coElementsFunctor C ⋙ DiscreteFibrationOver.toOver C

lemma coElementsOverFunctor_def :
    coElementsOverFunctor C =
      (discreteFibrationOverEquivalence C).inverse ⋙ DiscreteFibrationOver.toOver C := rfl

/-- Fullness of `coElementsOverFunctor C`. -/
instance instFullCoElementsOverFunctor : (coElementsOverFunctor C).Full := by
  rw [coElementsOverFunctor_def]; infer_instance

/-- Faithfulness of `coElementsOverFunctor C`. -/
instance instFaithfulCoElementsOverFunctor : (coElementsOverFunctor C).Faithful := by
  rw [coElementsOverFunctor_def]; infer_instance
end

/-- An object `X : Over (Cat.of C)` lies in `(coElementsOverFunctor C).essImage` if and only if
`X.hom.toFunctor : X.left ⥤ C` is a discrete fibration. -/
@[simp, grind =]
theorem essImage_coElementsOverFunctor_iff {C : Type u} [Category.{v} C] (X : Over (Cat.of C)) :
    (coElementsOverFunctor C).essImage X ↔ X.hom.toFunctor.IsDiscreteFibration where
  mp := fun ⟨W, ⟨e⟩⟩ ↦ (isDiscreteFibrationOver C).prop_of_iso e
    (Functor.CoElements.instIsDiscreteFibrationπ W)
  mpr _ := ⟨X.hom.toFunctor.fiberPresheaf, ⟨(overIsoCoElementsFiberPresheaf X).symm⟩⟩
end SliceEquivalence

/-! ### 5. Trivialization Over Codiscrete Groupoids -/

section CodiscreteTrivialization

open scoped PaperLib.CategoryTheory.Codiscrete

/-- For any type `X` and any category `C`, `Prod.snd (Discrete X) C : Discrete X × C ⥤ C` is a
discrete fibration. -/
instance instIsDiscreteFibrationProdSndDiscrete (X : Type*) (C : Type*) [Category* C] :
    (CategoryTheory.Prod.snd (Discrete X) C).IsDiscreteFibration where
  existsUnique_lift xc' R f := by
    rcases xc' with ⟨⟨x⟩, c'⟩
    let φ₀ : (Discrete.mk x, R) ⟶ (Discrete.mk x, c') := (𝟙 (Discrete.mk x), f)
    refine ⟨⟨(Discrete.mk x, R), φ₀⟩,
      IsHomLift.map (p := CategoryTheory.Prod.snd (Discrete X) C) φ₀, ?_⟩
    rintro ⟨⟨⟨x'⟩, R'⟩, ⟨ψ, g⟩⟩ hg
    cases Discrete.eq_of_hom ψ; cases Subsingleton.elim ψ (𝟙 (Discrete.mk x))
    have : (CategoryTheory.Prod.snd (Discrete X) C).IsHomLift f (𝟙 (Discrete.mk x), g) := hg
    cases IsHomLift.domain_eq (CategoryTheory.Prod.snd (Discrete X) C) f (𝟙 (Discrete.mk x), g)
    have hg_eq : g = f := by
      simpa using IsHomLift.fac' (CategoryTheory.Prod.snd (Discrete X) C) f (𝟙 (Discrete.mk x), g)
    subst hg_eq; rfl

private theorem exists_strict_iso_discrete_prod_of_unique_hom {G : Type*} [Category* G]
    (hG : ∀ x y : G, Unique (x ⟶ y)) {E : Type u} [Category.{v} E]
    (p : E ⥤ G) [p.IsDiscreteFibration] :
    ∃ (X : Type u) (H : E ⥤ Discrete X × G) (K : Discrete X × G ⥤ E),
      K ⋙ H = 𝟭 (Discrete X × G) ∧ H ⋙ K = 𝟭 E ∧
      H ⋙ CategoryTheory.Prod.snd (Discrete X) G = p ∧
      K ⋙ p = CategoryTheory.Prod.snd (Discrete X) G := by
  by_cases hne : Nonempty G
  · obtain ⟨a₀⟩ := hne
    let W := p.fiberPresheaf
    let X : Type u := W.obj (Opposite.op a₀)
    let H₀ : W.CoElements ⥤ Discrete X × G :=
      { obj := fun z ↦ (Discrete.mk (W.map (hG a₀ z.pt).default.op z.val), z.pt)
        map := fun {z₁ z₂} f ↦ (eqToHom (congrArg Discrete.mk (by
          rw [← f.map_val, ← ConcreteCategory.comp_apply, ← W.map_comp, ← op_comp,
            (hG a₀ z₂.pt).uniq ((hG a₀ z₁.pt).default ≫ f.hom)])), f.hom)
        map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
        map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
    let K₀ : Discrete X × G ⥤ W.CoElements :=
      { obj := fun xa ↦ ⟨xa.2, W.map (hG xa.2 a₀).default.op xa.1.as⟩
        map := fun {xa₁ xa₂} g ↦ ⟨g.2, by
          rw [← (Discrete.eq_of_hom g.1 : xa₁.1.as = xa₂.1.as), ← ConcreteCategory.comp_apply,
            ← W.map_comp, ← op_comp, (hG xa₁.2 a₀).uniq (g.2 ≫ (hG xa₂.2 a₀).default)]⟩
        map_id := fun _ ↦ Functor.CoElements.hom_ext rfl
        map_comp := fun _ _ ↦ Functor.CoElements.hom_ext rfl }
    have hK₀H₀ : K₀ ⋙ H₀ = 𝟭 (Discrete X × G) := Functor.ext
      (fun ⟨⟨x⟩, a⟩ ↦ Prod.ext (Discrete.ext (by
        dsimp [H₀, K₀]; rw [← ConcreteCategory.comp_apply, ← W.map_comp, ← op_comp,
          (hG a₀ a₀).instSubsingleton.elim ((hG a₀ a).default ≫ (hG a a₀).default) (𝟙 a₀),
          op_id, W.map_id]; rfl)) rfl)
      (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) ((hG _ _).instSubsingleton.elim _ _))
    have hH₀K₀ : H₀ ⋙ K₀ = 𝟭 W.CoElements := Functor.ext
      (fun ⟨a, y⟩ ↦ congrArg (Functor.CoElements.mk a) (by
        dsimp [H₀, K₀]; rw [← ConcreteCategory.comp_apply, ← W.map_comp, ← op_comp,
          (hG a a).instSubsingleton.elim ((hG a a₀).default ≫ (hG a₀ a).default) (𝟙 a),
          op_id, W.map_id]; rfl))
      (fun _ _ _ ↦ Functor.CoElements.hom_ext ((hG _ _).instSubsingleton.elim _ _))
    refine ⟨X, p.toCoElementsFiberPresheaf ⋙ H₀, K₀ ⋙ p.fromCoElementsFiberPresheaf, ?_, ?_,
      p.toCoElementsFiberPresheaf_comp_π, ?_⟩
    · rw [Functor.assoc, ← Functor.assoc p.fromCoElementsFiberPresheaf,
        p.fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf, Functor.id_comp, hK₀H₀]
    · rw [Functor.assoc, ← Functor.assoc H₀, hH₀K₀, Functor.id_comp,
        p.toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf]
    · rw [Functor.assoc, p.fromCoElementsFiberPresheaf_comp]; rfl
  · have he : ∀ z : G, False := fun z ↦ hne ⟨z⟩
    let H : E ⥤ Discrete PEmpty.{u + 1} × G :=
      { obj := fun e ↦ (he (p.obj e)).elim, map := fun {e₁ _} _ ↦ (he (p.obj e₁)).elim
        map_id := fun e ↦ (he (p.obj e)).elim, map_comp := fun {e₁ _ _} _ _ ↦ (he (p.obj e₁)).elim }
    let K : Discrete PEmpty.{u + 1} × G ⥤ E :=
      { obj := fun xa ↦ (he xa.2).elim, map := fun {xa₁ _} _ ↦ (he xa₁.2).elim
        map_id := fun xa ↦ (he xa.2).elim, map_comp := fun {xa₁ _ _} _ _ ↦ (he xa₁.2).elim }
    exact ⟨PEmpty.{u + 1}, H, K,
      Functor.ext (fun xa ↦ (he xa.2).elim) (fun xa₁ _ _ ↦ (he xa₁.2).elim),
      Functor.ext (fun e ↦ (he (p.obj e)).elim) (fun e₁ _ _ ↦ (he (p.obj e₁)).elim),
      Functor.ext (fun e ↦ (he (p.obj e)).elim) (fun e₁ _ _ ↦ (he (p.obj e₁)).elim),
      Functor.ext (fun xa ↦ (he xa.2).elim) (fun xa₁ _ _ ↦ (he xa₁.2).elim)⟩

section CodiscreteBase
variable {A : Type*} {E : Type u} [Category.{v} E] (p : E ⥤ Codiscrete A) [p.IsDiscreteFibration]
/-- Reindexing transport bijection `{ e : E // p.obj e = b } ≃ { e : E // p.obj e = a }` between
fibers of a discrete fibration `p : E ⥤ Codiscrete A`. -/
@[simps! apply_coe] noncomputable def codiscreteFiberEquiv (a b : Codiscrete A) :
    { e : E // p.obj e = b } ≃ { e : E // p.obj e = a } :=
  p.fiberPresheafEquiv (Codiscrete.iso a b)

lemma codiscreteFiberEquiv_def (a b : Codiscrete A) :
    codiscreteFiberEquiv p a b = p.fiberPresheafEquiv (Codiscrete.iso a b) := rfl

@[simp, grind =] lemma codiscreteFiberEquiv_symm (a b : Codiscrete A) :
    (codiscreteFiberEquiv p a b).symm = codiscreteFiberEquiv p b a := rfl

@[simp, grind =] lemma codiscreteFiberEquiv_refl (a : Codiscrete A) :
    codiscreteFiberEquiv p a a = Equiv.refl _ := by
  ext s; exact congrArg Subtype.val (p.fiberPresheaf_map_id_apply (Opposite.op a) s)

@[simp, grind =] lemma codiscreteFiberEquiv_trans (a b c : Codiscrete A) :
    (codiscreteFiberEquiv p b c).trans (codiscreteFiberEquiv p a b) =
      codiscreteFiberEquiv p a c := by
  ext s; exact congrArg Subtype.val
    (p.fiberPresheaf_map_comp_apply (default : b ⟶ c).op (default : a ⟶ b).op s).symm

/-- All fibers of a discrete fibration `p : E ⥤ Codiscrete A` have equal `Cardinal.mk`. -/
theorem cardinal_mk_codiscrete_fiber_eq (a b : Codiscrete A) :
    Cardinal.mk { e : E // p.obj e = a } = Cardinal.mk { e : E // p.obj e = b } :=
  Cardinal.mk_congr (codiscreteFiberEquiv p b a)

/-- Every discrete fibration `p : E ⥤ Codiscrete A` (`E : Type u`) is strictly isomorphic over
`Codiscrete A` to `Prod.snd (Discrete X) (Codiscrete A)` for some fiber type `X : Type u`. -/
theorem exists_strict_iso_discrete_prod_codiscrete :
    ∃ (X : Type u) (H : E ⥤ Discrete X × Codiscrete A) (K : Discrete X × Codiscrete A ⥤ E),
      K ⋙ H = 𝟭 (Discrete X × Codiscrete A) ∧ H ⋙ K = 𝟭 E ∧
      H ⋙ CategoryTheory.Prod.snd (Discrete X) (Codiscrete A) = p ∧
      K ⋙ p = CategoryTheory.Prod.snd (Discrete X) (Codiscrete A) :=
  exists_strict_iso_discrete_prod_of_unique_hom Codiscrete.uniqueHom p
end CodiscreteBase

section ULiftHomCodiscreteBase
variable {A : Type*} {E : Type u} [Category.{v} E]
  (p : E ⥤ ULiftHom.{w} (Codiscrete A)) [p.IsDiscreteFibration]
/-- Reindexing transport bijection `{ e : E // p.obj e = b } ≃ { e : E // p.obj e = a }` between
fibers of a discrete fibration `p : E ⥤ ULiftHom.{w} (Codiscrete A)`. -/
@[simps!] noncomputable def uliftHomCodiscreteFiberEquiv (a b : ULiftHom.{w} (Codiscrete A)) :
    { e : E // p.obj e = b } ≃ { e : E // p.obj e = a } :=
  p.fiberPresheafEquiv (PaperLib.CategoryTheory.Codiscrete.uliftHomIso a b)

/-- All fibers of a discrete fibration `p : E ⥤ ULiftHom.{w} (Codiscrete A)` have equal
`Cardinal.mk`. -/
theorem cardinal_mk_uliftHom_codiscrete_fiber_eq (a b : ULiftHom.{w} (Codiscrete A)) :
    Cardinal.mk { e : E // p.obj e = a } = Cardinal.mk { e : E // p.obj e = b } :=
  Cardinal.mk_congr (uliftHomCodiscreteFiberEquiv p b a)

/-- Every discrete fibration `p : E ⥤ ULiftHom.{w} (Codiscrete A)` (`E : Type u`) is strictly
isomorphic over `ULiftHom.{w} (Codiscrete A)` to
`Prod.snd (Discrete X) (ULiftHom.{w} (Codiscrete A))` for some `X : Type u`. -/
theorem exists_strict_iso_discrete_prod_uliftHom_codiscrete :
    ∃ (X : Type u) (H : E ⥤ Discrete X × ULiftHom.{w} (Codiscrete A))
        (K : Discrete X × ULiftHom.{w} (Codiscrete A) ⥤ E),
      K ⋙ H = 𝟭 (Discrete X × ULiftHom.{w} (Codiscrete A)) ∧ H ⋙ K = 𝟭 E ∧
      H ⋙ CategoryTheory.Prod.snd (Discrete X) (ULiftHom.{w} (Codiscrete A)) = p ∧
      K ⋙ p = CategoryTheory.Prod.snd (Discrete X) (ULiftHom.{w} (Codiscrete A)) :=
  exists_strict_iso_discrete_prod_of_unique_hom
    PaperLib.CategoryTheory.Codiscrete.instUniqueHomULiftHom p
end ULiftHomCodiscreteBase
end CodiscreteTrivialization

/-! ### 6. Nontrivial Benchmark Witnesses -/

section BenchmarkWitnesses
/-- Non-vacuity witness for `CoElements` and `DiscreteFibrationOver` over the poset `Bool`. -/
theorem exists_nontrivial_coElements_and_discreteFibrationOver :
    ∃ (C : Type 0) (_ : SmallCategory C) (_ : Nontrivial C)
      (_ : Nontrivial (DiscreteFibrationOver C)) (W : Cᵒᵖ ⥤ Type 0),
      Nontrivial W.CoElements ∧ (Functor.CoElements.π W).IsDiscreteFibration ∧
      ¬ Function.Injective (Functor.CoElements.π W).obj := by
  let W₁ : Boolᵒᵖ ⥤ Type 0 := (Functor.const Boolᵒᵖ).obj PUnit
  let W₂ : Boolᵒᵖ ⥤ Type 0 := (Functor.const Boolᵒᵖ).obj Bool
  have hDFib : Nontrivial (DiscreteFibrationOver Bool) := by
    refine ⟨(DiscreteFibrationOver.coElementsFunctor Bool).obj W₁,
      (DiscreteFibrationOver.coElementsFunctor Bool).obj W₂, fun h ↦ ?_⟩
    have hiso : W₁ ≅ W₂ :=
      ((discreteFibrationOverEquivalence Bool).counitIso.app W₁).symm ≪≫
        (discreteFibrationOverEquivalence Bool).functor.mapIso (eqToIso h) ≪≫
        (discreteFibrationOverEquivalence Bool).counitIso.app W₂
    let e : PUnit ≃ Bool := (hiso.app (Opposite.op false)).toEquiv
    exact Bool.false_ne_true (e.symm.injective (Subsingleton.elim (e.symm false) (e.symm true)))
  have hCoEl : Nontrivial W₂.CoElements := ⟨⟨false, false⟩, ⟨false, true⟩, fun h ↦ by cases h⟩
  refine ⟨Bool, inferInstance, inferInstance, hDFib, W₂, hCoEl, inferInstance, fun hinj ↦ ?_⟩
  have h : (⟨false, false⟩ : W₂.CoElements) = ⟨false, true⟩ := hinj rfl; cases h

/-- Negative slice witness: the constant functor `Codiscrete Bool ⥤ Bool` at `false` lies outside
`(coElementsOverFunctor Bool).essImage`. -/
theorem exists_nontrivial_over_not_essImage_coElementsOverFunctor :
    ∃ (C : Type 0) (_ : SmallCategory C) (_ : Nontrivial C) (X : Over (Cat.of C)),
      Nontrivial X.left ∧ ¬ (coElementsOverFunctor C).essImage X := by
  let p : Codiscrete Bool ⥤ Bool := (Functor.const (Codiscrete Bool)).obj false
  let X : Over (Cat.of Bool) := Over.mk p.toCatHom
  have hX : Nontrivial X.left := ⟨Codiscrete.mk false, Codiscrete.mk true,
    fun h ↦ Bool.false_ne_true (congrArg Codiscrete.as h)⟩
  refine ⟨Bool, inferInstance, inferInstance, X, hX, fun hess ↦ ?_⟩
  rw [essImage_coElementsOverFunctor_iff] at hess
  let u : Codiscrete.mk false ⟶ Codiscrete.mk true := ()
  obtain ⟨heq, _⟩ := @Functor.IsDiscreteFibration.vertical_eq_eqToHom _ _ _ _ p hess false _ _ u
    (IsHomLift.of_fac p (𝟙 false) u rfl rfl (Subsingleton.elim _ _))
  exact Bool.false_ne_true (congrArg Codiscrete.as heq)

/-- Non-constant twisted presheaf `(Codiscrete Bool)ᵒᵖ ⥤ Type 0` flipping fibers via `Bool.not`. -/
def twistedCodiscretePresheaf : (Codiscrete Bool)ᵒᵖ ⥤ Type 0 where
  obj _ := Bool
  map {x y} _ := ↾fun b : Bool ↦ if x.unop.as == y.unop.as then b else !b
  map_id x := by ext b; cases x.unop.as <;> simp
  map_comp {x y z} _ _ := by
    ext b; cases x.unop.as <;> cases y.unop.as <;> cases z.unop.as <;> cases b <;> simp

/-- Non-vacuity benchmark for `exists_strict_iso_discrete_prod_codiscrete` on
`twistedCodiscretePresheaf.CoElements` over `Codiscrete Bool`. -/
theorem exists_nontrivial_codiscrete_trivialization :
    ∃ (A E : Type 0) (_ : SmallCategory E) (_ : Nontrivial A) (_ : Nontrivial E)
      (p : E ⥤ Codiscrete A) (_ : p.IsDiscreteFibration) (X : Type 0) (_ : Nontrivial X)
      (H : E ⥤ Discrete X × Codiscrete A) (K : Discrete X × Codiscrete A ⥤ E),
      K ⋙ H = 𝟭 (Discrete X × Codiscrete A) ∧ H ⋙ K = 𝟭 E ∧
      H ⋙ CategoryTheory.Prod.snd (Discrete X) (Codiscrete A) = p ∧
      K ⋙ p = CategoryTheory.Prod.snd (Discrete X) (Codiscrete A) := by
  let p := Functor.CoElements.π twistedCodiscretePresheaf
  obtain ⟨X, H, K, hKH, hHK, hHp, hKp⟩ := exists_strict_iso_discrete_prod_codiscrete p
  have hE : Nontrivial twistedCodiscretePresheaf.CoElements :=
    ⟨⟨Codiscrete.mk false, false⟩, ⟨Codiscrete.mk false, true⟩, fun h ↦ by cases h⟩
  have hX : Nontrivial X := by
    let e₁ : twistedCodiscretePresheaf.CoElements := ⟨Codiscrete.mk false, false⟩
    let e₂ : twistedCodiscretePresheaf.CoElements := ⟨Codiscrete.mk false, true⟩
    refine ⟨(H.obj e₁).1.as, (H.obj e₂).1.as, fun h ↦ ?_⟩
    have hHeq : H.obj e₁ = H.obj e₂ := Prod.ext (Discrete.ext h)
      ((Functor.congr_obj hHp e₁).trans (Functor.congr_obj hHp e₂).symm)
    have he₁₂ : e₁ = e₂ := (Functor.congr_obj hHK e₁).symm.trans
      ((congrArg K.obj hHeq).trans (Functor.congr_obj hHK e₂))
    dsimp [e₁, e₂] at he₁₂; cases he₁₂
  exact ⟨Bool, twistedCodiscretePresheaf.CoElements, inferInstance, inferInstance, hE, p,
    inferInstance, X, hX, H, K, hKH, hHK, hHp, hKp⟩
end BenchmarkWitnesses
end CategoryTheory
