/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.CopyDiscardUniform.FreeCDU

/-!
# Uniqueness and Coupon-Avoidance for Free CDU Categories

This module establishes uniqueness of CDU functors out of `CategoryTheory.FreeCDU S` up to
monoidal natural isomorphism, together with a coupon-avoidance predicate
`PaperLib.CategoryTheory.FreeCDU.AvoidsCoupon` for morphisms of `FreeCDU S`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given two strong monoidal functors `F, G : FreeCDU S ⥤ D`, any family of object isomorphisms
`e : ∀ a, F.obj (of a) ≅ G.obj (of a)` induces word isomorphisms `wordIso F G e`. When `F` and
`G` are CDU functors and `e` commutes with copy, discard, and uniform maps on generators as well as
with original coupons satisfying `P`, `wordIso F G e` is natural on every morphism satisfying
`AvoidsCoupon P`. Taking `P := fun _ ↦ True` yields `monoidalNatIso` and `monoidalNatIsoOfEq`.
Specializing to an endofunctor `FreeCDU.lift of fc` and `𝟭` yields preservation of morphisms
avoiding modified coupons (`lift_map_eq_of_avoids` and `lift_map_eq_of_avoids_unit`).

## Main definitions

- `PaperLib.CategoryTheory.FreeCDU.wordIso`, `PaperLib.CategoryTheory.FreeCDU.wordHom`:
  word isomorphisms and word morphisms induced by generator maps on `FreeCDU S`.
- `PaperLib.CategoryTheory.FreeCDU.AvoidsCoupon`: predicate that a morphism in `FreeCDU S` has a
  syntactic representative using only original coupons satisfying `P`.
- `PaperLib.CategoryTheory.FreeCDU.monoidalNatIso`,
  `PaperLib.CategoryTheory.FreeCDU.monoidalNatIsoOfEq`: canonical monoidal natural isomorphisms
  between CDU functors out of `FreeCDU S` agreeing on generators.

## Main results

- `PaperLib.CategoryTheory.FreeCDU.natTrans_ext`: uniqueness of monoidal natural transformations
  out of `FreeCDU S` from their components on generating objects `of a`.
- `PaperLib.CategoryTheory.FreeCDU.wordIso_of`,
  `PaperLib.CategoryTheory.FreeCDU.wordIso_tensorUnit_hom`,
  `PaperLib.CategoryTheory.FreeCDU.wordIso_tensor_hom`,
  `PaperLib.CategoryTheory.FreeCDU.wordHom_of`,
  `PaperLib.CategoryTheory.FreeCDU.wordHom_tensorUnit`,
  `PaperLib.CategoryTheory.FreeCDU.wordHom_tensor`,
  `PaperLib.CategoryTheory.FreeCDU.wordIso_hom_eq_wordHom`: structural computation laws for word
  isomorphisms and word morphisms.
- `PaperLib.CategoryTheory.FreeCDU.avoidsCoupon_id`,
  `PaperLib.CategoryTheory.FreeCDU.avoidsCoupon_comp`,
  `PaperLib.CategoryTheory.FreeCDU.avoidsCoupon_tensorHom`,
  `PaperLib.CategoryTheory.FreeCDU.avoidsCoupon_mono`,
  `PaperLib.CategoryTheory.FreeCDU.avoidsCoupon_true`: structural closure lemmas for `AvoidsCoupon`.
- `PaperLib.CategoryTheory.FreeCDU.map_comp_wordHom_of_avoids`,
  `PaperLib.CategoryTheory.FreeCDU.map_comp_wordIso_hom_of_avoids`,
  `PaperLib.CategoryTheory.FreeCDU.monoidalNatIso_hom_app`,
  `PaperLib.CategoryTheory.FreeCDU.monoidalNatIso_hom_app_of`,
  `PaperLib.CategoryTheory.FreeCDU.instIsMonoidalMonoidalNatIso`,
  `PaperLib.CategoryTheory.FreeCDU.instIsMonoidalMonoidalNatIsoOfEq`: naturality on
  `AvoidsCoupon` morphisms and monoidal natural isomorphism theorems for CDU functors.
- `PaperLib.CategoryTheory.FreeCDU.projectObj_of`,
  `PaperLib.CategoryTheory.FreeCDU.lift_obj_self`,
  `PaperLib.CategoryTheory.FreeCDU.lift_map_eq_of_avoids`,
  `PaperLib.CategoryTheory.FreeCDU.lift_map_eq_of_avoids_unit`: preservation of `AvoidsCoupon`
  morphisms under `FreeCDU.lift of fc`.

## References

- B. Jacobs, A. Kissinger, and F. Zanasi, *Causal Inference by String Diagram Surgery*, FoSSaCS
  2019, doi:10.1007/978-3-030-17127-8_18.
- R. Lorenz and S. Tull, *Causal models in string diagrams*, arXiv:2304.07638,
  doi:10.48550/arXiv.2304.07638 (2023).
- P. Selinger, *A Survey of Graphical Languages for Monoidal Categories*, Lecture Notes in Physics,
  Springer, 2010, doi:10.1007/978-3-642-12821-9_4.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Springer-Verlag, 1971, doi:10.1007/978-1-4612-9839-7.

## Tags

copy-discard-uniform category, free monoidal category, monoidal natural isomorphism, string diagram
-/

public section

universe u v u' v'

open CategoryTheory CategoryTheory.FreeCDU
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open TauCeti.TensorSignature Functor.LaxMonoidal Functor.OplaxMonoidal

namespace PaperLib.CategoryTheory.FreeCDU

section WordIso

variable {S : TauCeti.TensorSignature.{u, v}}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]

/-- A monoidal natural transformation from a strong monoidal functor out of `FreeCDU S` to a
lax monoidal one is uniquely determined by its components at the generating objects `of a`. -/
theorem natTrans_ext {F G : FreeCDU S ⥤ D} [F.Monoidal] [G.LaxMonoidal] {α β : F ⟶ G}
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : ∀ a : S.Obj, α.app (of a) = β.app (of a)) : α = β :=
  Presented.natTrans_ext (R := CDURel S) h

variable (F G : FreeCDU S ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a : S.Obj, F.obj (of a) ≅ G.obj (of a))

/-- Word isomorphism between `F.obj ((quotientFunctor S).obj ⟨X⟩)` and
`G.obj ((quotientFunctor S).obj ⟨X⟩)` induced by isomorphisms `e` at generating objects. -/
@[expose] def wordIso (X : FreeMonoidalCategory (cduSig S).Obj) :
    F.obj ((quotientFunctor S).obj ⟨X⟩) ≅ G.obj ((quotientFunctor S).obj ⟨X⟩) :=
  FreeMonoidal.wordIso (S := cduSig S) (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) e X

@[simp]
theorem wordIso_of (a : S.Obj) :
    wordIso F G e (FreeMonoidal.of (S := cduSig S) a).as = e a :=
  FreeMonoidal.wordIso_of (S := cduSig S) (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) e a

@[simp]
theorem wordIso_tensorUnit_hom :
    (wordIso F G e (𝟙_ (cduSig S).FreeMonoidal).as).hom =
      Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G := by
  refine (FreeMonoidal.wordIso_tensorUnit_hom (S := cduSig S)
    (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) e).trans ?_
  simp only [Functor.OplaxMonoidal.comp_η, Functor.LaxMonoidal.comp_ε, Quotient.functor_η,
    Quotient.functor_ε, CategoryTheory.Functor.map_id, Category.comp_id]
  change (𝟙 (F.obj (𝟙_ (FreeCDU S))) ≫ Functor.OplaxMonoidal.η F) ≫
      Functor.LaxMonoidal.ε G = _
  rw [Category.id_comp]

@[simp]
theorem wordIso_tensor_hom (X Y : (cduSig S).FreeMonoidal) :
    (wordIso F G e (X ⊗ Y).as).hom =
      Functor.OplaxMonoidal.δ F ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y) ≫
        ((wordIso F G e X.as).hom ⊗ₘ (wordIso F G e Y.as).hom) ≫
        Functor.LaxMonoidal.μ G ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y) := by
  refine (FreeMonoidal.wordIso_tensor_hom (S := cduSig S)
    (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) e X Y).trans ?_
  simp only [Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_μ, Quotient.functor_δ,
    Quotient.functor_μ, CategoryTheory.Functor.map_id, Category.comp_id]
  change (𝟙 (F.obj ((quotientFunctor S).obj X ⊗ (quotientFunctor S).obj Y)) ≫
      Functor.OplaxMonoidal.δ F ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y)) ≫
      ((wordIso F G e X.as).hom ⊗ₘ (wordIso F G e Y.as).hom) ≫
      Functor.LaxMonoidal.μ G ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y) = _
  rw [Category.id_comp]

/-- Word morphism between `F.obj ((quotientFunctor S).obj ⟨X⟩)` and
`G.obj ((quotientFunctor S).obj ⟨X⟩)` induced by generator morphisms `α` (not necessarily
isomorphisms). -/
@[expose] def wordHom (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)) :
    ∀ X : FreeMonoidalCategory (cduSig S).Obj,
      F.obj ((quotientFunctor S).obj ⟨X⟩) ⟶ G.obj ((quotientFunctor S).obj ⟨X⟩)
  | .of a => α a
  | .unit => Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G
  | .tensor X Y =>
      Functor.OplaxMonoidal.δ F ((quotientFunctor S).obj ⟨X⟩) ((quotientFunctor S).obj ⟨Y⟩) ≫
        (wordHom α X ⊗ₘ wordHom α Y) ≫
        Functor.LaxMonoidal.μ G ((quotientFunctor S).obj ⟨X⟩) ((quotientFunctor S).obj ⟨Y⟩)

@[simp]
theorem wordHom_of (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)) (a : S.Obj) :
    wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as = α a := rfl

@[simp]
theorem wordHom_tensorUnit (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)) :
    wordHom F G α (𝟙_ (cduSig S).FreeMonoidal).as =
      Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G := rfl

@[simp]
theorem wordHom_tensor (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a))
    (X Y : (cduSig S).FreeMonoidal) :
    wordHom F G α (X ⊗ Y).as =
      Functor.OplaxMonoidal.δ F ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y) ≫
        (wordHom F G α X.as ⊗ₘ wordHom F G α Y.as) ≫
        Functor.LaxMonoidal.μ G ((quotientFunctor S).obj X) ((quotientFunctor S).obj Y) := rfl

/-- The underlying morphism of `wordIso F G e X` agrees with `wordHom` applied to `(e a).hom`. -/
theorem wordIso_hom_eq_wordHom (X : FreeMonoidalCategory (cduSig S).Obj) :
    (wordIso F G e X).hom = wordHom F G (fun a ↦ (e a).hom) X := by
  induction X with
  | of a => exact congrArg Iso.hom (wordIso_of F G e a)
  | unit => exact wordIso_tensorUnit_hom F G e
  | tensor X₁ X₂ ih₁ ih₂ =>
    refine (wordIso_tensor_hom F G e ⟨X₁⟩ ⟨X₂⟩).trans ?_
    rw [ih₁, ih₂]; rfl

private def fmWordHom {S' : TauCeti.TensorSignature.{u, max u v}}
    (F' G' : S'.FreeMonoidal ⥤ D) [F'.Monoidal] [G'.Monoidal]
    (α : ∀ a : S'.Obj, F'.obj (FreeMonoidal.of a) ⟶ G'.obj (FreeMonoidal.of a)) :
    ∀ X : FreeMonoidalCategory S'.Obj, F'.obj ⟨X⟩ ⟶ G'.obj ⟨X⟩
  | .of a => α a
  | .unit => Functor.OplaxMonoidal.η F' ≫ Functor.LaxMonoidal.ε G'
  | .tensor X Y =>
      Functor.OplaxMonoidal.δ F' ⟨X⟩ ⟨Y⟩ ≫
        (fmWordHom F' G' α X ⊗ₘ fmWordHom F' G' α Y) ≫
        Functor.LaxMonoidal.μ G' ⟨X⟩ ⟨Y⟩

@[simp]
private lemma fmWordHom_tensorUnit {S' : TauCeti.TensorSignature.{u, max u v}}
    (F' G' : S'.FreeMonoidal ⥤ D) [F'.Monoidal] [G'.Monoidal]
    (α : ∀ a : S'.Obj, F'.obj (FreeMonoidal.of a) ⟶ G'.obj (FreeMonoidal.of a)) :
    fmWordHom F' G' α (𝟙_ S'.FreeMonoidal).as =
      Functor.OplaxMonoidal.η F' ≫ Functor.LaxMonoidal.ε G' := rfl

@[simp]
private lemma fmWordHom_tensor {S' : TauCeti.TensorSignature.{u, max u v}}
    (F' G' : S'.FreeMonoidal ⥤ D) [F'.Monoidal] [G'.Monoidal]
    (α : ∀ a : S'.Obj, F'.obj (FreeMonoidal.of a) ⟶ G'.obj (FreeMonoidal.of a))
    (X Y : S'.FreeMonoidal) :
    fmWordHom F' G' α (X ⊗ Y).as =
      Functor.OplaxMonoidal.δ F' X Y ≫
        (fmWordHom F' G' α X.as ⊗ₘ fmWordHom F' G' α Y.as) ≫
        Functor.LaxMonoidal.μ G' X Y := rfl

private lemma fmWordHom_eq_wordHom
    (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a))
    (X : FreeMonoidalCategory (cduSig S).Obj) :
    fmWordHom (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) α X = wordHom F G α X := by
  induction X with
  | of a => rfl
  | unit =>
    change Functor.OplaxMonoidal.η (quotientFunctor S ⋙ F) ≫
        Functor.LaxMonoidal.ε (quotientFunctor S ⋙ G) = _
    simp only [Functor.OplaxMonoidal.comp_η, Functor.LaxMonoidal.comp_ε, Quotient.functor_η,
      Quotient.functor_ε, CategoryTheory.Functor.map_id, Category.comp_id]
    change (𝟙 (F.obj (𝟙_ (FreeCDU S))) ≫ Functor.OplaxMonoidal.η F) ≫
        Functor.LaxMonoidal.ε G = _
    rw [Category.id_comp]; rfl
  | tensor X₁ X₂ ih₁ ih₂ =>
    change Functor.OplaxMonoidal.δ (quotientFunctor S ⋙ F) ⟨X₁⟩ ⟨X₂⟩ ≫
        (fmWordHom (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) α X₁ ⊗ₘ
          fmWordHom (quotientFunctor S ⋙ F) (quotientFunctor S ⋙ G) α X₂) ≫
        Functor.LaxMonoidal.μ (quotientFunctor S ⋙ G) ⟨X₁⟩ ⟨X₂⟩ = _
    rw [ih₁, ih₂]
    simp only [Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_μ, Quotient.functor_δ,
      Quotient.functor_μ, CategoryTheory.Functor.map_id, Category.comp_id]
    change (𝟙 (F.obj ((quotientFunctor S).obj ⟨X₁⟩ ⊗ (quotientFunctor S).obj ⟨X₂⟩)) ≫
        Functor.OplaxMonoidal.δ F ((quotientFunctor S).obj ⟨X₁⟩) ((quotientFunctor S).obj ⟨X₂⟩)) ≫
        (wordHom F G α X₁ ⊗ₘ wordHom F G α X₂) ≫
        Functor.LaxMonoidal.μ G ((quotientFunctor S).obj ⟨X₁⟩) ((quotientFunctor S).obj ⟨X₂⟩) = _
    rw [Category.id_comp]; rfl

end WordIso

section Avoids

variable {S : TauCeti.TensorSignature.{u, v}}

private def RawHomAvoids (P : S.Coupon → Prop) :
    ∀ {X Y : FreeMonoidalCategory (cduSig S).Obj}, FreeMonoidal.Hom (S := cduSig S) X Y → Prop
  | _, _, .id _ | _, _, .α_hom _ _ _ | _, _, .α_inv _ _ _ | _, _, .l_hom _
  | _, _, .l_inv _ | _, _, .ρ_hom _ | _, _, .ρ_inv _ => True
  | _, _, .coupon (CDUCoupon.orig g) => P g
  | _, _, .coupon (CDUCoupon.braid _ _) | _, _, .coupon (CDUCoupon.comul _)
  | _, _, .coupon (CDUCoupon.counit _) | _, _, .coupon (CDUCoupon.uniform _) => True
  | _, _, .comp f g | _, _, .tensor f g => RawHomAvoids P f ∧ RawHomAvoids P g
  | _, _, .whiskerLeft _ f | _, _, .whiskerRight f _ => RawHomAvoids P f

private lemma rawHomAvoids_mono {P Q : S.Coupon → Prop} (hPQ : ∀ g, P g → Q g)
    {X Y : FreeMonoidalCategory (cduSig S).Obj} {r : FreeMonoidal.Hom (S := cduSig S) X Y}
    (hr : RawHomAvoids P r) : RawHomAvoids Q r := by
  induction r with
  | id | α_hom | α_inv | l_hom | l_inv | ρ_hom | ρ_inv => simp [RawHomAvoids]
  | coupon c =>
    cases c with
    | orig g => simp only [RawHomAvoids] at hr ⊢; exact hPQ g hr
    | _ => simp [RawHomAvoids]
  | comp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [RawHomAvoids] at hr ⊢; exact ⟨ih₁ hr.1, ih₂ hr.2⟩
  | whiskerLeft _ _ ih | whiskerRight _ _ ih =>
    simp only [RawHomAvoids] at hr ⊢; exact ih hr

private def braidRaw : ∀ X Y : FreeMonoidalCategory (cduSig S).Obj,
    FreeMonoidal.Hom (S := cduSig S) (X.tensor Y) (Y.tensor X)
  | .unit, Y => (FreeMonoidal.Hom.l_hom Y).comp (FreeMonoidal.Hom.ρ_inv Y)
  | .tensor X₁ X₂, Y =>
      (FreeMonoidal.Hom.α_hom X₁ X₂ Y).comp (((braidRaw X₂ Y).whiskerLeft X₁).comp
        ((FreeMonoidal.Hom.α_inv X₁ Y X₂).comp (((braidRaw X₁ Y).whiskerRight X₂).comp
          (FreeMonoidal.Hom.α_hom Y X₁ X₂))))
  | .of a, .unit => (FreeMonoidal.Hom.ρ_hom (.of a)).comp (FreeMonoidal.Hom.l_inv (.of a))
  | .of a, .of b => FreeMonoidal.Hom.coupon (S := cduSig S) (CDUCoupon.braid a b)
  | .of a, .tensor Y₁ Y₂ =>
      (FreeMonoidal.Hom.α_inv (.of a) Y₁ Y₂).comp (((braidRaw (.of a) Y₁).whiskerRight Y₂).comp
        ((FreeMonoidal.Hom.α_hom Y₁ (.of a) Y₂).comp (((braidRaw (.of a) Y₂).whiskerLeft Y₁).comp
          (FreeMonoidal.Hom.α_inv Y₁ Y₂ (.of a)))))
termination_by X Y => (sizeOf X, sizeOf Y)
decreasing_by
  · exact Prod.Lex.left _ _ (by change sizeOf X₂ < 1 + sizeOf X₁ + sizeOf X₂; omega)
  · exact Prod.Lex.left _ _ (by change sizeOf X₁ < 1 + sizeOf X₁ + sizeOf X₂; omega)
  · exact Prod.Lex.right _ (by change sizeOf Y₁ < 1 + sizeOf Y₁ + sizeOf Y₂; omega)
  · exact Prod.Lex.right _ (by change sizeOf Y₂ < 1 + sizeOf Y₁ + sizeOf Y₂; omega)

private lemma rawHomAvoids_braidRaw (P : S.Coupon → Prop)
    (X Y : FreeMonoidalCategory (cduSig S).Obj) : RawHomAvoids P (braidRaw X Y) := by
  induction X generalizing Y with
  | unit => rw [braidRaw]; simp [RawHomAvoids]
  | tensor X₁ X₂ ih₁ ih₂ => rw [braidRaw]; simp [RawHomAvoids, ih₁ Y, ih₂ Y]
  | of a =>
    induction Y with
    | unit | of _ => rw [braidRaw]; simp [RawHomAvoids]
    | tensor Y₁ Y₂ ih₁ ih₂ => rw [braidRaw]; simp [RawHomAvoids, ih₁, ih₂]

private lemma braidRaw_sound (X Y : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.homMk (X := (⟨X⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y⟩) (Y := ⟨Y⟩ ⊗ ⟨X⟩)
      (braidRaw X Y) = braidWord ⟨X⟩ ⟨Y⟩ := by
  induction X generalizing Y with
  | unit =>
    rw [braidRaw, FreeMonoidal.homMk_comp, FreeMonoidal.homMk_l_hom, FreeMonoidal.homMk_ρ_inv]
    exact (braidWord_tensorUnit_left (S := S) ⟨Y⟩).symm
  | tensor X₁ X₂ ih₁ ih₂ =>
    rw [braidRaw]
    refine (FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ (⟨X₂⟩ ⊗ ⟨Y⟩)) _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_α_hom ⟨X₁⟩ ⟨X₂⟩ ⟨Y⟩)
      ((FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ (⟨Y⟩ ⊗ ⟨X₂⟩)) _ _).trans
        (congrArg₂ (· ≫ ·)
          ((FreeMonoidal.homMk_whiskerLeft ⟨X₁⟩ (Y₁ := ⟨X₂⟩ ⊗ ⟨Y⟩) (Y₂ := ⟨Y⟩ ⊗ ⟨X₂⟩)
            (braidRaw X₂ Y)).trans (congrArg (⟨X₁⟩ ◁ ·) (ih₂ Y)))
          ((FreeMonoidal.homMk_comp (Y := (⟨X₁⟩ ⊗ ⟨Y⟩) ⊗ ⟨X₂⟩) _ _).trans
            (congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_α_inv ⟨X₁⟩ ⟨Y⟩ ⟨X₂⟩)
              ((FreeMonoidal.homMk_comp (Y := (⟨Y⟩ ⊗ ⟨X₁⟩) ⊗ ⟨X₂⟩) _ _).trans
                (congrArg₂ (· ≫ ·)
                  ((FreeMonoidal.homMk_whiskerRight (X₁ := ⟨X₁⟩ ⊗ ⟨Y⟩) (X₂ := ⟨Y⟩ ⊗ ⟨X₁⟩)
                    (braidRaw X₁ Y) ⟨X₂⟩).trans (congrArg (· ▷ ⟨X₂⟩) (ih₁ Y)))
                  (FreeMonoidal.homMk_α_hom ⟨Y⟩ ⟨X₁⟩ ⟨X₂⟩)))))))).trans
      (braidWord_tensor_left (S := S) ⟨X₁⟩ ⟨X₂⟩ ⟨Y⟩).symm
  | of a =>
    induction Y with
    | unit =>
      rw [braidRaw, FreeMonoidal.homMk_comp, FreeMonoidal.homMk_ρ_hom, FreeMonoidal.homMk_l_inv]
      exact (braidWord_of_tensorUnit (S := S) a).symm
    | of b =>
      rw [braidRaw, FreeMonoidal.homMk_coupon]; exact (braidWord_of_of (S := S) a b).symm
    | tensor Y₁ Y₂ ih₁ ih₂ =>
      rw [braidRaw]
      refine (FreeMonoidal.homMk_comp (Y := (⟨.of a⟩ ⊗ ⟨Y₁⟩) ⊗ ⟨Y₂⟩) _ _).trans ?_
      refine (congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_α_inv ⟨.of a⟩ ⟨Y₁⟩ ⟨Y₂⟩)
        ((FreeMonoidal.homMk_comp (Y := (⟨Y₁⟩ ⊗ ⟨.of a⟩) ⊗ ⟨Y₂⟩) _ _).trans
          (congrArg₂ (· ≫ ·)
            ((FreeMonoidal.homMk_whiskerRight (X₁ := ⟨.of a⟩ ⊗ ⟨Y₁⟩) (X₂ := ⟨Y₁⟩ ⊗ ⟨.of a⟩)
              (braidRaw (.of a) Y₁) ⟨Y₂⟩).trans (congrArg (· ▷ ⟨Y₂⟩) ih₁))
            ((FreeMonoidal.homMk_comp (Y := ⟨Y₁⟩ ⊗ (⟨.of a⟩ ⊗ ⟨Y₂⟩)) _ _).trans
              (congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_α_hom ⟨Y₁⟩ ⟨.of a⟩ ⟨Y₂⟩)
                ((FreeMonoidal.homMk_comp (Y := ⟨Y₁⟩ ⊗ (⟨Y₂⟩ ⊗ ⟨.of a⟩)) _ _).trans
                  (congrArg₂ (· ≫ ·)
                    ((FreeMonoidal.homMk_whiskerLeft ⟨Y₁⟩ (Y₁ := ⟨.of a⟩ ⊗ ⟨Y₂⟩)
                      (Y₂ := ⟨Y₂⟩ ⊗ ⟨.of a⟩) (braidRaw (.of a) Y₂)).trans
                      (congrArg (⟨Y₁⟩ ◁ ·) ih₂))
                    (FreeMonoidal.homMk_α_inv ⟨Y₁⟩ ⟨Y₂⟩ ⟨.of a⟩)))))))).trans
        (braidWord_of_tensor (S := S) a ⟨Y₁⟩ ⟨Y₂⟩).symm

private def tensorμRaw (X₁ X₂ Y₁ Y₂ : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.Hom (S := cduSig S) ((X₁.tensor X₂).tensor (Y₁.tensor Y₂))
      ((X₁.tensor Y₁).tensor (X₂.tensor Y₂)) :=
  (FreeMonoidal.Hom.α_hom X₁ X₂ (Y₁.tensor Y₂)).comp
    (((FreeMonoidal.Hom.α_inv X₂ Y₁ Y₂).whiskerLeft X₁).comp
      ((((braidRaw X₂ Y₁).whiskerRight Y₂).whiskerLeft X₁).comp
        (((FreeMonoidal.Hom.α_hom Y₁ X₂ Y₂).whiskerLeft X₁).comp
          (FreeMonoidal.Hom.α_inv X₁ Y₁ (X₂.tensor Y₂)))))

private lemma rawHomAvoids_tensorμRaw (P : S.Coupon → Prop)
    (X₁ X₂ Y₁ Y₂ : FreeMonoidalCategory (cduSig S).Obj) :
    RawHomAvoids P (tensorμRaw X₁ X₂ Y₁ Y₂) := by
  simp [tensorμRaw, RawHomAvoids, rawHomAvoids_braidRaw]

private lemma tensorμRaw_sound (X₁ X₂ Y₁ Y₂ : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.homMk (X := (⟨X₁⟩ ⊗ ⟨X₂⟩) ⊗ (⟨Y₁⟩ ⊗ ⟨Y₂⟩))
      (Y := (⟨X₁⟩ ⊗ ⟨Y₁⟩) ⊗ (⟨X₂⟩ ⊗ ⟨Y₂⟩)) (tensorμRaw X₁ X₂ Y₁ Y₂) =
      tensorμWord ⟨X₁⟩ ⟨X₂⟩ ⟨Y₁⟩ ⟨Y₂⟩ := by
  rw [tensorμRaw]
  refine (FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ (⟨X₂⟩ ⊗ (⟨Y₁⟩ ⊗ ⟨Y₂⟩))) _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_α_hom ⟨X₁⟩ ⟨X₂⟩ (⟨Y₁⟩ ⊗ ⟨Y₂⟩))
    ((FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ ((⟨X₂⟩ ⊗ ⟨Y₁⟩) ⊗ ⟨Y₂⟩)) _ _).trans
      (congrArg₂ (· ≫ ·)
        ((FreeMonoidal.homMk_whiskerLeft ⟨X₁⟩ (Y₁ := ⟨X₂⟩ ⊗ (⟨Y₁⟩ ⊗ ⟨Y₂⟩))
          (Y₂ := (⟨X₂⟩ ⊗ ⟨Y₁⟩) ⊗ ⟨Y₂⟩) _).trans
          (congrArg (⟨X₁⟩ ◁ ·) (FreeMonoidal.homMk_α_inv ⟨X₂⟩ ⟨Y₁⟩ ⟨Y₂⟩)))
        ((FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ ((⟨Y₁⟩ ⊗ ⟨X₂⟩) ⊗ ⟨Y₂⟩)) _ _).trans
          (congrArg₂ (· ≫ ·)
            ((FreeMonoidal.homMk_whiskerLeft ⟨X₁⟩ (Y₁ := (⟨X₂⟩ ⊗ ⟨Y₁⟩) ⊗ ⟨Y₂⟩)
              (Y₂ := (⟨Y₁⟩ ⊗ ⟨X₂⟩) ⊗ ⟨Y₂⟩) _).trans
              (congrArg (⟨X₁⟩ ◁ ·)
                ((FreeMonoidal.homMk_whiskerRight (X₁ := ⟨X₂⟩ ⊗ ⟨Y₁⟩) (X₂ := ⟨Y₁⟩ ⊗ ⟨X₂⟩)
                  (braidRaw X₂ Y₁) ⟨Y₂⟩).trans
                  (congrArg (· ▷ ⟨Y₂⟩) (braidRaw_sound X₂ Y₁)))))
            ((FreeMonoidal.homMk_comp (Y := ⟨X₁⟩ ⊗ (⟨Y₁⟩ ⊗ (⟨X₂⟩ ⊗ ⟨Y₂⟩))) _ _).trans
              (congrArg₂ (· ≫ ·)
                ((FreeMonoidal.homMk_whiskerLeft ⟨X₁⟩ (Y₁ := (⟨Y₁⟩ ⊗ ⟨X₂⟩) ⊗ ⟨Y₂⟩)
                  (Y₂ := ⟨Y₁⟩ ⊗ (⟨X₂⟩ ⊗ ⟨Y₂⟩)) _).trans
                  (congrArg (⟨X₁⟩ ◁ ·) (FreeMonoidal.homMk_α_hom ⟨Y₁⟩ ⟨X₂⟩ ⟨Y₂⟩)))
                (FreeMonoidal.homMk_α_inv ⟨X₁⟩ ⟨Y₁⟩ (⟨X₂⟩ ⊗ ⟨Y₂⟩))))))))).trans
    (tensorμWord_def (S := S) ⟨X₁⟩ ⟨X₂⟩ ⟨Y₁⟩ ⟨Y₂⟩).symm

private def comulRaw : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    FreeMonoidal.Hom (S := cduSig S) X (X.tensor X)
  | .of a => FreeMonoidal.Hom.coupon (S := cduSig S) (CDUCoupon.comul a)
  | .unit => FreeMonoidal.Hom.l_inv .unit
  | .tensor X₁ X₂ => ((comulRaw X₁).tensor (comulRaw X₂)).comp (tensorμRaw X₁ X₁ X₂ X₂)

private lemma rawHomAvoids_comulRaw (P : S.Coupon → Prop)
    (X : FreeMonoidalCategory (cduSig S).Obj) : RawHomAvoids P (comulRaw X) := by
  induction X with
  | of _ | unit => simp [comulRaw, RawHomAvoids]
  | tensor _ _ ih₁ ih₂ => simp [comulRaw, RawHomAvoids, ih₁, ih₂, rawHomAvoids_tensorμRaw]

private lemma comulRaw_sound (X : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.homMk (X := ⟨X⟩) (Y := ⟨X⟩ ⊗ ⟨X⟩) (comulRaw X) = comulWord ⟨X⟩ := by
  induction X with
  | of a => rw [comulRaw, FreeMonoidal.homMk_coupon]; exact (comulWord_of (S := S) a).symm
  | unit =>
    exact (FreeMonoidal.homMk_l_inv (𝟙_ (cduSig S).FreeMonoidal)).trans
      (comulWord_tensorUnit (S := S)).symm
  | tensor X₁ X₂ ih₁ ih₂ =>
    rw [comulRaw]
    refine ((FreeMonoidal.homMk_comp (Y := (⟨X₁⟩ ⊗ ⟨X₁⟩) ⊗ (⟨X₂⟩ ⊗ ⟨X₂⟩)) _ _).trans ?_).trans
      (comulWord_tensor (S := S) ⟨X₁⟩ ⟨X₂⟩).symm
    exact congrArg₂ (· ≫ ·)
      ((FreeMonoidal.homMk_tensor (X₁ := ⟨X₁⟩) (X₂ := ⟨X₂⟩) (Y₁ := ⟨X₁⟩ ⊗ ⟨X₁⟩)
        (Y₂ := ⟨X₂⟩ ⊗ ⟨X₂⟩) (comulRaw X₁) (comulRaw X₂)).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂))
      (tensorμRaw_sound X₁ X₁ X₂ X₂)

private def counitRaw : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    FreeMonoidal.Hom (S := cduSig S) X .unit
  | .of a => FreeMonoidal.Hom.coupon (S := cduSig S) (CDUCoupon.counit a)
  | .unit => FreeMonoidal.Hom.id .unit
  | .tensor X₁ X₂ => ((counitRaw X₁).tensor (counitRaw X₂)).comp (FreeMonoidal.Hom.l_hom .unit)

private lemma rawHomAvoids_counitRaw (P : S.Coupon → Prop)
    (X : FreeMonoidalCategory (cduSig S).Obj) : RawHomAvoids P (counitRaw X) := by
  induction X with
  | of _ | unit => simp [counitRaw, RawHomAvoids]
  | tensor _ _ ih₁ ih₂ => simp [counitRaw, RawHomAvoids, ih₁, ih₂]

private lemma counitRaw_sound (X : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.homMk (X := ⟨X⟩) (Y := 𝟙_ _) (counitRaw X) = counitWord ⟨X⟩ := by
  induction X with
  | of a => rw [counitRaw, FreeMonoidal.homMk_coupon]; exact (counitWord_of (S := S) a).symm
  | unit =>
    exact (FreeMonoidal.homMk_id (𝟙_ (cduSig S).FreeMonoidal)).trans
      (counitWord_tensorUnit (S := S)).symm
  | tensor X₁ X₂ ih₁ ih₂ =>
    rw [counitRaw]
    refine ((FreeMonoidal.homMk_comp (Y := 𝟙_ _ ⊗ 𝟙_ _) _ _).trans ?_).trans
      (counitWord_tensor (S := S) ⟨X₁⟩ ⟨X₂⟩).symm
    exact congrArg₂ (· ≫ ·)
      ((FreeMonoidal.homMk_tensor (X₁ := ⟨X₁⟩) (X₂ := ⟨X₂⟩) (Y₁ := 𝟙_ _) (Y₂ := 𝟙_ _)
        (counitRaw X₁) (counitRaw X₂)).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂))
      (FreeMonoidal.homMk_l_hom (𝟙_ _))

private def uniformRaw : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    FreeMonoidal.Hom (S := cduSig S) .unit X
  | .of a => FreeMonoidal.Hom.coupon (S := cduSig S) (CDUCoupon.uniform a)
  | .unit => FreeMonoidal.Hom.id .unit
  | .tensor X₁ X₂ => (FreeMonoidal.Hom.l_inv .unit).comp ((uniformRaw X₁).tensor (uniformRaw X₂))

private lemma rawHomAvoids_uniformRaw (P : S.Coupon → Prop)
    (X : FreeMonoidalCategory (cduSig S).Obj) : RawHomAvoids P (uniformRaw X) := by
  induction X with
  | of _ | unit => simp [uniformRaw, RawHomAvoids]
  | tensor _ _ ih₁ ih₂ => simp [uniformRaw, RawHomAvoids, ih₁, ih₂]

private lemma uniformRaw_sound (X : FreeMonoidalCategory (cduSig S).Obj) :
    FreeMonoidal.homMk (X := 𝟙_ _) (Y := ⟨X⟩) (uniformRaw X) = uniformWord ⟨X⟩ := by
  induction X with
  | of a => rw [uniformRaw, FreeMonoidal.homMk_coupon]; exact (uniformWord_of (S := S) a).symm
  | unit =>
    exact (FreeMonoidal.homMk_id (𝟙_ (cduSig S).FreeMonoidal)).trans
      (uniformWord_tensorUnit (S := S)).symm
  | tensor X₁ X₂ ih₁ ih₂ =>
    rw [uniformRaw]
    refine ((FreeMonoidal.homMk_comp (Y := 𝟙_ _ ⊗ 𝟙_ _) _ _).trans ?_).trans
      (uniformWord_tensor (S := S) ⟨X₁⟩ ⟨X₂⟩).symm
    exact congrArg₂ (· ≫ ·) (FreeMonoidal.homMk_l_inv (𝟙_ _))
      ((FreeMonoidal.homMk_tensor (X₁ := 𝟙_ _) (X₂ := 𝟙_ _) (Y₁ := ⟨X₁⟩) (Y₂ := ⟨X₂⟩)
        (uniformRaw X₁) (uniformRaw X₂)).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂))

/-- A morphism `f : X ⟶ Y` in `FreeCDU S` satisfies `AvoidsCoupon P f` if it is represented by
a formal morphism whose original coupons all satisfy `P` (equivalently, it avoids every coupon
failing `P`). -/
def AvoidsCoupon (P : S.Coupon → Prop) {X Y : FreeCDU S} (f : X ⟶ Y) : Prop :=
  ∃ r : FreeMonoidal.Hom (S := cduSig S) X.as.as Y.as.as,
    (quotientFunctor S).map (FreeMonoidal.homMk r) = f ∧ RawHomAvoids P r

@[simp] theorem avoidsCoupon_id (P : S.Coupon → Prop) (X : FreeCDU S) : AvoidsCoupon P (𝟙 X) :=
  ⟨FreeMonoidal.Hom.id X.as.as, by rw [FreeMonoidal.homMk_id, CategoryTheory.Functor.map_id]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_α_hom (P : S.Coupon → Prop) (X Y Z : FreeCDU S) :
    AvoidsCoupon P (α_ X Y Z).hom :=
  ⟨FreeMonoidal.Hom.α_hom X.as.as Y.as.as Z.as.as, by rw [FreeMonoidal.homMk_α_hom]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_α_inv (P : S.Coupon → Prop) (X Y Z : FreeCDU S) :
    AvoidsCoupon P (α_ X Y Z).inv :=
  ⟨FreeMonoidal.Hom.α_inv X.as.as Y.as.as Z.as.as, by rw [FreeMonoidal.homMk_α_inv]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_l_hom (P : S.Coupon → Prop) (X : FreeCDU S) :
    AvoidsCoupon P (λ_ X).hom :=
  ⟨FreeMonoidal.Hom.l_hom X.as.as, by rw [FreeMonoidal.homMk_l_hom]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_l_inv (P : S.Coupon → Prop) (X : FreeCDU S) :
    AvoidsCoupon P (λ_ X).inv :=
  ⟨FreeMonoidal.Hom.l_inv X.as.as, by rw [FreeMonoidal.homMk_l_inv]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_ρ_hom (P : S.Coupon → Prop) (X : FreeCDU S) :
    AvoidsCoupon P (ρ_ X).hom :=
  ⟨FreeMonoidal.Hom.ρ_hom X.as.as, by rw [FreeMonoidal.homMk_ρ_hom]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_ρ_inv (P : S.Coupon → Prop) (X : FreeCDU S) :
    AvoidsCoupon P (ρ_ X).inv :=
  ⟨FreeMonoidal.Hom.ρ_inv X.as.as, by rw [FreeMonoidal.homMk_ρ_inv]; rfl,
    by simp [RawHomAvoids]⟩

@[simp] theorem avoidsCoupon_braid (P : S.Coupon → Prop) (X Y : FreeCDU S) :
    AvoidsCoupon P (β_ X Y).hom :=
  ⟨braidRaw X.as.as Y.as.as, by rw [braidRaw_sound, braiding_hom_eq], rawHomAvoids_braidRaw P _ _⟩

@[simp] theorem avoidsCoupon_braid_inv (P : S.Coupon → Prop) (X Y : FreeCDU S) :
    AvoidsCoupon P (β_ X Y).inv :=
  ⟨braidRaw Y.as.as X.as.as, by rw [braidRaw_sound, braiding_inv_eq], rawHomAvoids_braidRaw P _ _⟩

@[simp] theorem avoidsCoupon_comul (P : S.Coupon → Prop) (X : FreeCDU S) : AvoidsCoupon P Δ[X] :=
  ⟨comulRaw X.as.as, by rw [comulRaw_sound, comul_eq], rawHomAvoids_comulRaw P _⟩

@[simp] theorem avoidsCoupon_counit (P : S.Coupon → Prop) (X : FreeCDU S) : AvoidsCoupon P ε[X] :=
  ⟨counitRaw X.as.as, by rw [counitRaw_sound, counit_eq], rawHomAvoids_counitRaw P _⟩

@[simp] theorem avoidsCoupon_uniform (P : S.Coupon → Prop) (X : FreeCDU S) :
    AvoidsCoupon P (CDUCategory.uniform X) :=
  ⟨uniformRaw X.as.as, by rw [uniformRaw_sound, uniform_eq], rawHomAvoids_uniformRaw P _⟩

@[simp] theorem avoidsCoupon_coupon {P : S.Coupon → Prop} {g : S.Coupon} (hg : P g) :
    AvoidsCoupon P (coupon g) :=
  ⟨FreeMonoidal.Hom.coupon (S := cduSig S) (CDUCoupon.orig g),
    by rw [FreeMonoidal.homMk_coupon, coupon_def], by simp [RawHomAvoids, hg]⟩

theorem avoidsCoupon_comp {P : S.Coupon → Prop} {X Y Z : FreeCDU S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : AvoidsCoupon P f) (hg : AvoidsCoupon P g) : AvoidsCoupon P (f ≫ g) := by
  rcases hf with ⟨r₁, rfl, hr₁⟩; rcases hg with ⟨r₂, rfl, hr₂⟩
  exact ⟨r₁.comp r₂, by rw [FreeMonoidal.homMk_comp, Functor.map_comp], ⟨hr₁, hr₂⟩⟩

theorem avoidsCoupon_whiskerLeft {P : S.Coupon → Prop} (X : FreeCDU S) {Y Z : FreeCDU S}
    {f : Y ⟶ Z} (hf : AvoidsCoupon P f) : AvoidsCoupon P (X ◁ f) := by
  rcases hf with ⟨r, rfl, hr⟩
  exact ⟨r.whiskerLeft X.as.as,
    by rw [FreeMonoidal.homMk_whiskerLeft, ← Quotient.whiskerLeft_map]; rfl, hr⟩

theorem avoidsCoupon_whiskerRight {P : S.Coupon → Prop} {X Y : FreeCDU S} {f : X ⟶ Y}
    (Z : FreeCDU S) (hf : AvoidsCoupon P f) : AvoidsCoupon P (f ▷ Z) := by
  rcases hf with ⟨r, rfl, hr⟩
  exact ⟨r.whiskerRight Z.as.as,
    by rw [FreeMonoidal.homMk_whiskerRight, ← Quotient.map_whiskerRight]; rfl, hr⟩

theorem avoidsCoupon_tensorHom {P : S.Coupon → Prop} {X₁ Y₁ X₂ Y₂ : FreeCDU S}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hf : AvoidsCoupon P f) (hg : AvoidsCoupon P g) :
    AvoidsCoupon P (f ⊗ₘ g) := by
  rcases hf with ⟨r₁, rfl, hr₁⟩; rcases hg with ⟨r₂, rfl, hr₂⟩
  exact ⟨r₁.tensor r₂, by rw [FreeMonoidal.homMk_tensor, Quotient.map_tensorHom_map], ⟨hr₁, hr₂⟩⟩

theorem avoidsCoupon_mono {P Q : S.Coupon → Prop} (hPQ : ∀ g, P g → Q g)
    {X Y : FreeCDU S} {f : X ⟶ Y} (hf : AvoidsCoupon P f) : AvoidsCoupon Q f := by
  rcases hf with ⟨r, rfl, hr⟩; exact ⟨r, rfl, rawHomAvoids_mono hPQ hr⟩

theorem avoidsCoupon_true {X Y : FreeCDU S} (f : X ⟶ Y) : AvoidsCoupon (fun _ ↦ True) f := by
  induction f using Hom.inductionOn with
  | id X => exact avoidsCoupon_id _ X
  | α_hom X Y Z => exact avoidsCoupon_α_hom _ X Y Z
  | α_inv X Y Z => exact avoidsCoupon_α_inv _ X Y Z
  | l_hom X => exact avoidsCoupon_l_hom _ X
  | l_inv X => exact avoidsCoupon_l_inv _ X
  | ρ_hom X => exact avoidsCoupon_ρ_hom _ X
  | ρ_inv X => exact avoidsCoupon_ρ_inv _ X
  | braid X Y => exact avoidsCoupon_braid _ X Y
  | comul X => exact avoidsCoupon_comul _ X
  | counit X => exact avoidsCoupon_counit _ X
  | uniform X => exact avoidsCoupon_uniform _ X
  | coupon g => exact avoidsCoupon_coupon trivial
  | comp _ _ hf hg => exact avoidsCoupon_comp hf hg
  | whiskerLeft X _ hf => exact avoidsCoupon_whiskerLeft X hf
  | whiskerRight _ Z hf => exact avoidsCoupon_whiskerRight Z hf

end Avoids

section Uniqueness

variable {S : TauCeti.TensorSignature.{u, v}}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D] [CDUCategory.{v'} D]

section WordIsoNat

attribute [local simp] whiskerLeft_comp_tensorHom whiskerLeft_comp_tensorHom_assoc
  whiskerRight_comp_tensorHom whiskerRight_comp_tensorHom_assoc tensorHom_comp_whiskerLeft
  tensorHom_comp_whiskerLeft_assoc tensorHom_comp_whiskerRight tensorHom_comp_whiskerRight_assoc

private lemma map_comp_wordHom_braid {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)) (a b : S.Obj) :
    F.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.braid a b))) ≫
        wordHom F G α
          (FreeMonoidal.of (S := cduSig S) b ⊗ FreeMonoidal.of (S := cduSig S) a).as =
      wordHom F G α
          (FreeMonoidal.of (S := cduSig S) a ⊗ FreeMonoidal.of (S := cduSig S) b).as ≫
        G.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.braid a b))) := by
  have hw₁ : wordHom F G α (FreeMonoidal.of (S := cduSig S) b ⊗
        FreeMonoidal.of (S := cduSig S) a).as =
      δ F (of b) (of a) ≫ (α b ⊗ₘ α a) ≫ μ G (of b) (of a) := by
    rw [wordHom_tensor, wordHom_of, wordHom_of]; rfl
  have hw₂ : wordHom F G α (FreeMonoidal.of (S := cduSig S) a ⊗
        FreeMonoidal.of (S := cduSig S) b).as =
      δ F (of a) (of b) ≫ (α a ⊗ₘ α b) ≫ μ G (of a) (of b) := by
    rw [wordHom_tensor, wordHom_of, wordHom_of]; rfl
  have h : F.map (β_ (of a) (of b)).hom ≫
        (δ F (of b) (of a) ≫ (α b ⊗ₘ α a) ≫ μ G (of b) (of a)) =
      (δ F (of a) (of b) ≫ (α a ⊗ₘ α b) ≫ μ G (of a) (of b)) ≫
        G.map (β_ (of a) (of b)).hom := by
    rw [← cancel_epi (μ F (of a) (of b))]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_δ_assoc, ← Category.assoc (μ F _ _), Functor.Braided.braided,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, ← Category.assoc ((β_ _ _).hom),
      ← BraidedCategory.braiding_naturality, Category.assoc, ← Functor.Braided.braided]
  refine (congrArg₂ (· ≫ ·) (congrArg F.map (braiding_of a b).symm) hw₁).trans
    (h.trans (congrArg₂ (· ≫ ·) hw₂.symm (congrArg G.map (braiding_of a b))))

private lemma map_comp_wordHom_comul {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a))
    (hα_comul : ∀ a : S.Obj, Δ[F.obj (of a)] ≫ (α a ⊗ₘ α a) = α a ≫ Δ[G.obj (of a)])
    (a : S.Obj) :
    F.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.comul a))) ≫
        wordHom F G α
          (FreeMonoidal.of (S := cduSig S) a ⊗ FreeMonoidal.of (S := cduSig S) a).as =
      wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as ≫
        G.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.comul a))) := by
  have hw₁ : wordHom F G α (FreeMonoidal.of (S := cduSig S) a ⊗
        FreeMonoidal.of (S := cduSig S) a).as =
      δ F (of a) (of a) ≫ (α a ⊗ₘ α a) ≫ μ G (of a) (of a) := by
    rw [wordHom_tensor, wordHom_of]; rfl
  have hw₂ : wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as = α a :=
    wordHom_of F G α a
  have h : F.map Δ[of a] ≫
        (δ F (of a) (of a) ≫ (α a ⊗ₘ α a) ≫ μ G (of a) (of a)) =
      α a ≫ G.map Δ[of a] := by
    rw [CDUFunctor.map_comul, CDUFunctor.map_comul, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc _ (α a ⊗ₘ α a),
      hα_comul a, Category.assoc]
  refine (congrArg₂ (· ≫ ·) (congrArg F.map (comul_of a).symm) hw₁).trans
    (h.trans (congrArg₂ (· ≫ ·) hw₂.symm (congrArg G.map (comul_of a))))

private lemma map_comp_wordHom_counit {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a))
    (hα_counit : ∀ a : S.Obj, ε[F.obj (of a)] = α a ≫ ε[G.obj (of a)]) (a : S.Obj) :
    F.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.counit a))) ≫
        wordHom F G α (𝟙_ (cduSig S).FreeMonoidal).as =
      wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as ≫
        G.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.counit a))) := by
  have hw₁ : wordHom F G α (𝟙_ (cduSig S).FreeMonoidal).as =
      Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G :=
    wordHom_tensorUnit F G α
  have hw₂ : wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as = α a :=
    wordHom_of F G α a
  have h : F.map ε[of a] ≫ (Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G) =
      α a ≫ G.map ε[of a] := by
    rw [CDUFunctor.map_counit, CDUFunctor.map_counit, Category.assoc,
      ← Category.assoc _ (η F), Functor.Monoidal.ε_η, Category.id_comp, hα_counit a,
      Category.assoc]
  refine (congrArg₂ (· ≫ ·) (congrArg F.map (counit_of a).symm) hw₁).trans
    (h.trans (congrArg₂ (· ≫ ·) hw₂.symm (congrArg G.map (counit_of a))))

private lemma map_comp_wordHom_uniform {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a))
    (hα_uniform : ∀ a : S.Obj,
      CDUCategory.uniform (F.obj (of a)) ≫ α a = CDUCategory.uniform (G.obj (of a)))
    (a : S.Obj) :
    F.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.uniform a))) ≫
        wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as =
      wordHom F G α (𝟙_ (cduSig S).FreeMonoidal).as ≫
        G.map ((quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (.uniform a))) := by
  have hw₁ : wordHom F G α (FreeMonoidal.of (S := cduSig S) a).as = α a :=
    wordHom_of F G α a
  have hw₂ : wordHom F G α (𝟙_ (cduSig S).FreeMonoidal).as =
      Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G :=
    wordHom_tensorUnit F G α
  have h : F.map (CDUCategory.uniform (of a)) ≫ α a =
      (Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G) ≫
        G.map (CDUCategory.uniform (of a)) := by
    rw [CDUFunctor.map_uniform, CDUFunctor.map_uniform, Category.assoc, hα_uniform a,
      Category.assoc, Functor.Monoidal.ε_η_assoc]
  refine (congrArg₂ (· ≫ ·) (congrArg F.map (uniform_of a).symm) hw₁).trans
    (h.trans (congrArg₂ (· ≫ ·) hw₂.symm (congrArg G.map (uniform_of a))))

private theorem map_comp_wordHom_raw {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    {α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)} {P : S.Coupon → Prop}
    (hα : ∀ g : S.Coupon, P g →
      F.map (coupon g) ≫ wordHom F G α (S.tgt g) =
        wordHom F G α (S.src g) ≫ G.map (coupon g))
    (hα_comul : ∀ a : S.Obj,
      Δ[F.obj (of a)] ≫ (α a ⊗ₘ α a) = α a ≫ Δ[G.obj (of a)])
    (hα_counit : ∀ a : S.Obj, ε[F.obj (of a)] = α a ≫ ε[G.obj (of a)])
    (hα_uniform : ∀ a : S.Obj,
      CDUCategory.uniform (F.obj (of a)) ≫ α a = CDUCategory.uniform (G.obj (of a)))
    {X Y : FreeMonoidalCategory (cduSig S).Obj} (r : FreeMonoidal.Hom (S := cduSig S) X Y)
    (hr : RawHomAvoids P r) :
    F.map ((quotientFunctor S).map (FreeMonoidal.homMk r)) ≫ wordHom F G α Y =
      wordHom F G α X ≫ G.map ((quotientFunctor S).map (FreeMonoidal.homMk r)) := by
  let F' := quotientFunctor S ⋙ F
  let G' := quotientFunctor S ⋙ G
  let α' : ∀ a : (cduSig S).Obj,
      F'.obj (FreeMonoidal.of a) ⟶ G'.obj (FreeMonoidal.of a) := α
  revert hr
  induction r with
  | id Z => intro _; rw [FreeMonoidal.homMk_id ⟨Z⟩, CategoryTheory.Functor.map_id]; simp
  | α_hom X₁ X₂ X₃ =>
    intro _; rw [FreeMonoidal.homMk_α_hom, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A₁ : (cduSig S).FreeMonoidal := ⟨X₁⟩
    let A₂ : (cduSig S).FreeMonoidal := ⟨X₂⟩
    let A₃ : (cduSig S).FreeMonoidal := ⟨X₃⟩
    change F'.map (α_ A₁ A₂ A₃).hom ≫ fmWordHom F' G' α' (A₁ ⊗ (A₂ ⊗ A₃)).as =
      fmWordHom F' G' α' ((A₁ ⊗ A₂) ⊗ A₃).as ≫ G'.map (α_ A₁ A₂ A₃).hom
    rw [← cancel_epi (μ F' A₁ A₂ ▷ F'.obj A₃ ≫ μ F' (A₁ ⊗ A₂) A₃),
      ← cancel_mono (δ G' A₁ (A₂ ⊗ A₃) ≫ G'.obj A₁ ◁ δ G' A₂ A₃)]
    simp [← Functor.OplaxMonoidal.associativity]
  | α_inv X₁ X₂ X₃ =>
    intro _; rw [FreeMonoidal.homMk_α_inv, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A₁ : (cduSig S).FreeMonoidal := ⟨X₁⟩
    let A₂ : (cduSig S).FreeMonoidal := ⟨X₂⟩
    let A₃ : (cduSig S).FreeMonoidal := ⟨X₃⟩
    change F'.map (α_ A₁ A₂ A₃).inv ≫ fmWordHom F' G' α' ((A₁ ⊗ A₂) ⊗ A₃).as =
      fmWordHom F' G' α' (A₁ ⊗ (A₂ ⊗ A₃)).as ≫ G'.map (α_ A₁ A₂ A₃).inv
    rw [← cancel_epi (F'.obj A₁ ◁ μ F' A₂ A₃ ≫ μ F' A₁ (A₂ ⊗ A₃)),
      ← cancel_mono (δ G' (A₁ ⊗ A₂) A₃ ≫ δ G' A₁ A₂ ▷ G'.obj A₃)]
    simp [← Functor.OplaxMonoidal.associativity_inv]
  | l_hom Z =>
    intro _; rw [FreeMonoidal.homMk_l_hom, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A : (cduSig S).FreeMonoidal := ⟨Z⟩
    change F'.map (λ_ A).hom ≫ fmWordHom F' G' α' A.as =
      fmWordHom F' G' α' (𝟙_ (cduSig S).FreeMonoidal ⊗ A).as ≫ G'.map (λ_ A).hom
    rw [← cancel_epi (Functor.LaxMonoidal.ε F' ▷ F'.obj A ≫ μ F' (𝟙_ _) A)]
    simp; simp [tensorHom_def']
  | l_inv Z =>
    intro _; rw [FreeMonoidal.homMk_l_inv, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A : (cduSig S).FreeMonoidal := ⟨Z⟩
    change F'.map (λ_ A).inv ≫ fmWordHom F' G' α' (𝟙_ (cduSig S).FreeMonoidal ⊗ A).as =
      fmWordHom F' G' α' A.as ≫ G'.map (λ_ A).inv
    rw [← cancel_mono (δ G' (𝟙_ _) A ≫ Functor.OplaxMonoidal.η G' ▷ G'.obj A)]
    simp; simp [MonoidalCategory.tensorHom_def, ← Functor.OplaxMonoidal.left_unitality]
  | ρ_hom Z =>
    intro _; rw [FreeMonoidal.homMk_ρ_hom, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A : (cduSig S).FreeMonoidal := ⟨Z⟩
    change F'.map (ρ_ A).hom ≫ fmWordHom F' G' α' A.as =
      fmWordHom F' G' α' (A ⊗ 𝟙_ (cduSig S).FreeMonoidal).as ≫ G'.map (ρ_ A).hom
    rw [← cancel_epi (F'.obj A ◁ Functor.LaxMonoidal.ε F' ≫ μ F' A (𝟙_ _))]
    simp; simp [MonoidalCategory.tensorHom_def]
  | ρ_inv Z =>
    intro _; rw [FreeMonoidal.homMk_ρ_inv, ← fmWordHom_eq_wordHom, ← fmWordHom_eq_wordHom]
    let A : (cduSig S).FreeMonoidal := ⟨Z⟩
    change F'.map (ρ_ A).inv ≫ fmWordHom F' G' α' (A ⊗ 𝟙_ (cduSig S).FreeMonoidal).as =
      fmWordHom F' G' α' A.as ≫ G'.map (ρ_ A).inv
    rw [← cancel_mono (δ G' A (𝟙_ _) ≫ G'.obj A ◁ Functor.OplaxMonoidal.η G')]
    simp; simp [tensorHom_def', ← Functor.OplaxMonoidal.right_unitality]
  | coupon c =>
    intro hc; rw [FreeMonoidal.homMk_coupon]
    cases c with
    | orig g =>
      simp only [RawHomAvoids] at hc
      have h := hα g hc
      rw [coupon_def] at h
      exact h
    | braid a b => exact map_comp_wordHom_braid α a b
    | comul a => exact map_comp_wordHom_comul α hα_comul a
    | counit a => exact map_comp_wordHom_counit α hα_counit a
    | uniform a => exact map_comp_wordHom_uniform α hα_uniform a
  | comp f₁ f₂ ih₁ ih₂ =>
    intro h12
    simp only [RawHomAvoids] at h12
    simp only [FreeMonoidal.homMk_comp, Functor.map_comp, Category.assoc]
    rw [ih₂ h12.2, reassoc_of% (ih₁ h12.1)]
  | @whiskerLeft X₁ Y₁ Y₂ f₁ ih =>
    intro hf₁
    simp only [RawHomAvoids] at hf₁
    have hm : (quotientFunctor S).map (FreeMonoidal.homMk (f₁.whiskerLeft X₁)) =
        (quotientFunctor S).obj ⟨X₁⟩ ◁
          (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨Y₁⟩) (Y := ⟨Y₂⟩) f₁) := by
      rw [FreeMonoidal.homMk_whiskerLeft, ← Quotient.whiskerLeft_map]
    rw [hm]
    let f' := (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨Y₁⟩) (Y := ⟨Y₂⟩) f₁)
    have hF := Functor.Monoidal.map_whiskerLeft (F := F) ((quotientFunctor S).obj ⟨X₁⟩) f'
    have hG := Functor.Monoidal.map_whiskerLeft (F := G) ((quotientFunctor S).obj ⟨X₁⟩) f'
    change F.map ((quotientFunctor S).obj ⟨X₁⟩ ◁ f') ≫
        wordHom F G α ((⟨X₁⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y₂⟩).as =
      wordHom F G α ((⟨X₁⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y₁⟩).as ≫
        G.map ((quotientFunctor S).obj ⟨X₁⟩ ◁ f')
    rw [hF, hG, wordHom_tensor F G α ⟨X₁⟩ ⟨Y₂⟩, wordHom_tensor F G α ⟨X₁⟩ ⟨Y₁⟩]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, ih hf₁]
  | @whiskerRight X₁ X₂ f₁ Y₂ ih =>
    intro hf₁
    simp only [RawHomAvoids] at hf₁
    have hm : (quotientFunctor S).map (FreeMonoidal.homMk (f₁.whiskerRight Y₂)) =
        (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨X₁⟩) (Y := ⟨X₂⟩) f₁) ▷
          (quotientFunctor S).obj ⟨Y₂⟩ := by
      rw [FreeMonoidal.homMk_whiskerRight, ← Quotient.map_whiskerRight]
    rw [hm]
    let f' := (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨X₁⟩) (Y := ⟨X₂⟩) f₁)
    have hF := Functor.Monoidal.map_whiskerRight (F := F) f' ((quotientFunctor S).obj ⟨Y₂⟩)
    have hG := Functor.Monoidal.map_whiskerRight (F := G) f' ((quotientFunctor S).obj ⟨Y₂⟩)
    change F.map (f' ▷ (quotientFunctor S).obj ⟨Y₂⟩) ≫
        wordHom F G α ((⟨X₂⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y₂⟩).as =
      wordHom F G α ((⟨X₁⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y₂⟩).as ≫
        G.map (f' ▷ (quotientFunctor S).obj ⟨Y₂⟩)
    rw [hF, hG, wordHom_tensor F G α ⟨X₂⟩ ⟨Y₂⟩, wordHom_tensor F G α ⟨X₁⟩ ⟨Y₂⟩]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc, ih hf₁]
  | @tensor W₁ X₁ Y₁ Z₁ f₁ f₂ ih₁ ih₂ =>
    intro h12
    simp only [RawHomAvoids] at h12
    have hm : (quotientFunctor S).map (FreeMonoidal.homMk (f₁.tensor f₂)) =
        (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨W₁⟩) (Y := ⟨Y₁⟩) f₁) ⊗ₘ
          (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨X₁⟩) (Y := ⟨Z₁⟩) f₂) := by
      rw [FreeMonoidal.homMk_tensor, ← Quotient.map_tensorHom_map]
    rw [hm]
    let f₁' := (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨W₁⟩) (Y := ⟨Y₁⟩) f₁)
    let f₂' := (quotientFunctor S).map (FreeMonoidal.homMk (X := ⟨X₁⟩) (Y := ⟨Z₁⟩) f₂)
    have hF := Functor.Monoidal.map_tensor (F := F) f₁' f₂'
    have hG := Functor.Monoidal.map_tensor (F := G) f₁' f₂'
    change F.map (f₁' ⊗ₘ f₂') ≫
        wordHom F G α ((⟨Y₁⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Z₁⟩).as =
      wordHom F G α ((⟨W₁⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨X₁⟩).as ≫
        G.map (f₁' ⊗ₘ f₂')
    rw [hF, hG, wordHom_tensor F G α ⟨Y₁⟩ ⟨Z₁⟩, wordHom_tensor F G α ⟨W₁⟩ ⟨X₁⟩]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [tensorHom_comp_tensorHom_assoc, ih₁ h12.1, ih₂ h12.2, ← tensorHom_comp_tensorHom_assoc]

end WordIsoNat

/-- Word morphisms `wordHom F G α` are natural on every morphism `f` satisfying `AvoidsCoupon P f`,
provided `α` commutes with `P`-coupons, copy, discard, and uniform maps (without requiring `α` to be
an isomorphism). -/
theorem map_comp_wordHom_of_avoids {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    {α : ∀ a : S.Obj, F.obj (of a) ⟶ G.obj (of a)} {P : S.Coupon → Prop}
    (hα : ∀ g : S.Coupon, P g →
      F.map (coupon g) ≫ wordHom F G α (S.tgt g) =
        wordHom F G α (S.src g) ≫ G.map (coupon g))
    (hα_comul : ∀ a : S.Obj,
      Δ[F.obj (of a)] ≫ (α a ⊗ₘ α a) = α a ≫ Δ[G.obj (of a)])
    (hα_counit : ∀ a : S.Obj, ε[F.obj (of a)] = α a ≫ ε[G.obj (of a)])
    (hα_uniform : ∀ a : S.Obj,
      CDUCategory.uniform (F.obj (of a)) ≫ α a = CDUCategory.uniform (G.obj (of a)))
    {X Y : FreeCDU S} {f : X ⟶ Y} (hf : AvoidsCoupon P f) :
    F.map f ≫ wordHom F G α Y.as.as = wordHom F G α X.as.as ≫ G.map f := by
  rcases hf with ⟨r, rfl, hr⟩
  exact map_comp_wordHom_raw hα hα_comul hα_counit hα_uniform r hr

/-- Word isomorphisms `wordIso F G e` are natural on every morphism `f` satisfying
`AvoidsCoupon P f`, provided `e` commutes with `P`-coupons, copy, discard, and uniform maps. -/
theorem map_comp_wordIso_hom_of_avoids {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    {e : ∀ a : S.Obj, F.obj (of a) ≅ G.obj (of a)} {P : S.Coupon → Prop}
    (he : ∀ g : S.Coupon, P g →
      F.map (coupon g) ≫ (wordIso F G e (S.tgt g)).hom =
        (wordIso F G e (S.src g)).hom ≫ G.map (coupon g))
    (he_comul : ∀ a : S.Obj,
      Δ[F.obj (of a)] ≫ ((e a).hom ⊗ₘ (e a).hom) = (e a).hom ≫ Δ[G.obj (of a)])
    (he_counit : ∀ a : S.Obj, ε[F.obj (of a)] = (e a).hom ≫ ε[G.obj (of a)])
    (he_uniform : ∀ a : S.Obj,
      CDUCategory.uniform (F.obj (of a)) ≫ (e a).hom = CDUCategory.uniform (G.obj (of a)))
    {X Y : FreeCDU S} {f : X ⟶ Y} (hf : AvoidsCoupon P f) :
    F.map f ≫ (wordIso F G e Y.as.as).hom = (wordIso F G e X.as.as).hom ≫ G.map f := by
  simp only [wordIso_hom_eq_wordHom] at he ⊢
  exact map_comp_wordHom_of_avoids he he_comul he_counit he_uniform hf

/-- Two CDU functors `F, G : FreeCDU S ⥤ D` with object isomorphisms `e` compatible with all
original coupons, copy, discard, and uniform maps are monoidally naturally isomorphic. -/
def monoidalNatIso (F G : FreeCDU S ⥤ D) [CDUFunctor F] [CDUFunctor G]
    (e : ∀ a : S.Obj, F.obj (of a) ≅ G.obj (of a))
    (he : ∀ g : S.Coupon,
      F.map (coupon g) ≫ (wordIso F G e (S.tgt g)).hom =
        (wordIso F G e (S.src g)).hom ≫ G.map (coupon g))
    (he_comul : ∀ a : S.Obj,
      Δ[F.obj (of a)] ≫ ((e a).hom ⊗ₘ (e a).hom) = (e a).hom ≫ Δ[G.obj (of a)])
    (he_counit : ∀ a : S.Obj, ε[F.obj (of a)] = (e a).hom ≫ ε[G.obj (of a)])
    (he_uniform : ∀ a : S.Obj,
      CDUCategory.uniform (F.obj (of a)) ≫ (e a).hom = CDUCategory.uniform (G.obj (of a))) :
    F ≅ G :=
  NatIso.ofComponents (fun X ↦ wordIso F G e X.as.as) fun f ↦
    map_comp_wordIso_hom_of_avoids (fun g _ ↦ he g) he_comul he_counit he_uniform
      (avoidsCoupon_true f)

section

variable (F G : FreeCDU S ⥤ D) [CDUFunctor F] [CDUFunctor G]
  (e : ∀ a : S.Obj, F.obj (of a) ≅ G.obj (of a))
  (he : ∀ g : S.Coupon,
    F.map (coupon g) ≫ (wordIso F G e (S.tgt g)).hom =
      (wordIso F G e (S.src g)).hom ≫ G.map (coupon g))
  (he_comul : ∀ a : S.Obj,
    Δ[F.obj (of a)] ≫ ((e a).hom ⊗ₘ (e a).hom) = (e a).hom ≫ Δ[G.obj (of a)])
  (he_counit : ∀ a : S.Obj, ε[F.obj (of a)] = (e a).hom ≫ ε[G.obj (of a)])
  (he_uniform : ∀ a : S.Obj,
    CDUCategory.uniform (F.obj (of a)) ≫ (e a).hom = CDUCategory.uniform (G.obj (of a)))

@[simp] theorem monoidalNatIso_hom_app (X : FreeCDU S) :
    (monoidalNatIso F G e he he_comul he_counit he_uniform).hom.app X =
      (wordIso F G e X.as.as).hom := by
  rw [monoidalNatIso]; rfl

theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he he_comul he_counit he_uniform).hom.app (of a) = (e a).hom := by
  rw [monoidalNatIso_hom_app]
  exact congrArg Iso.hom (wordIso_of F G e a)

instance instIsMonoidalMonoidalNatIso :
    NatTrans.IsMonoidal (monoidalNatIso F G e he he_comul he_counit he_uniform).hom where
  unit := by
    rw [monoidalNatIso_hom_app]
    change Functor.LaxMonoidal.ε F ≫ (wordIso F G e (𝟙_ (cduSig S).FreeMonoidal).as).hom =
      Functor.LaxMonoidal.ε G
    rw [wordIso_tensorUnit_hom, Functor.Monoidal.ε_η_assoc]
  tensor X Y := by
    rw [monoidalNatIso_hom_app, monoidalNatIso_hom_app, monoidalNatIso_hom_app]
    change Functor.LaxMonoidal.μ F ((quotientFunctor S).obj X.as) ((quotientFunctor S).obj Y.as) ≫
        (wordIso F G e (X.as ⊗ Y.as).as).hom =
      ((wordIso F G e X.as.as).hom ⊗ₘ (wordIso F G e Y.as.as).hom) ≫
        Functor.LaxMonoidal.μ G ((quotientFunctor S).obj X.as) ((quotientFunctor S).obj Y.as)
    rw [wordIso_tensor_hom F G e X.as Y.as, Functor.Monoidal.μ_δ_assoc]

end

end Uniqueness

section OfEq

variable {S : TauCeti.TensorSignature.{u, v}}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D] [CDUCategory.{v'} D]

private lemma eqToHom_comul {A B : D} (h : A = B) :
    Δ[A] ≫ (eqToHom h ⊗ₘ eqToHom h) = eqToHom h ≫ Δ[B] := by subst h; simp

private lemma eqToHom_counit {A B : D} (h : A = B) : ε[A] = eqToHom h ≫ ε[B] := by subst h; simp

private lemma eqToHom_uniform {A B : D} (h : A = B) :
    CDUCategory.uniform A ≫ eqToHom h = CDUCategory.uniform B := by subst h; simp

/-- Two CDU functors `F, G : FreeCDU S ⥤ D` agreeing on generating objects (`F.obj (of a) =
G.obj (of a)`) and compatibly on original coupons are monoidally naturally isomorphic. -/
def monoidalNatIsoOfEq {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (hobj : ∀ a : S.Obj, F.obj (of a) = G.obj (of a))
    (he : ∀ g : S.Coupon,
      F.map (coupon g) ≫ (wordIso F G (fun a ↦ eqToIso (hobj a)) (S.tgt g)).hom =
        (wordIso F G (fun a ↦ eqToIso (hobj a)) (S.src g)).hom ≫ G.map (coupon g)) :
    F ≅ G :=
  monoidalNatIso F G (fun a ↦ eqToIso (hobj a)) he
    (fun a ↦ eqToHom_comul (hobj a)) (fun a ↦ eqToHom_counit (hobj a))
    (fun a ↦ eqToHom_uniform (hobj a))

instance instIsMonoidalMonoidalNatIsoOfEq {F G : FreeCDU S ⥤ D} [CDUFunctor F] [CDUFunctor G]
    (hobj : ∀ a : S.Obj, F.obj (of a) = G.obj (of a))
    (he : ∀ g : S.Coupon,
      F.map (coupon g) ≫ (wordIso F G (fun a ↦ eqToIso (hobj a)) (S.tgt g)).hom =
        (wordIso F G (fun a ↦ eqToIso (hobj a)) (S.src g)).hom ≫ G.map (coupon g)) :
    NatTrans.IsMonoidal (monoidalNatIsoOfEq hobj he).hom :=
  instIsMonoidalMonoidalNatIso F G (fun a ↦ eqToIso (hobj a)) he
    (fun a ↦ eqToHom_comul (hobj a)) (fun a ↦ eqToHom_counit (hobj a))
    (fun a ↦ eqToHom_uniform (hobj a))

end OfEq

section LiftAvoids

variable {S : TauCeti.TensorSignature.{u, v}}

/-- Projecting a formal tensor word along `FreeCDU.of` agrees with the quotient object. -/
theorem projectObj_of (X : FreeMonoidalCategory S.Obj) :
    FreeMonoidalCategory.projectObj (of (S := S)) X = (quotientFunctor S).obj ⟨X⟩ := by
  induction X with
  | unit => exact Quotient.tensorUnit_eq.symm
  | of _ => rfl
  | tensor X₁ X₂ ih₁ ih₂ =>
    change FreeMonoidalCategory.projectObj (of (S := S)) X₁ ⊗
        FreeMonoidalCategory.projectObj (of (S := S)) X₂ =
      (quotientFunctor S).obj (⟨X₁⟩ ⊗ ⟨X₂⟩)
    rw [ih₁, ih₂, Quotient.obj_tensorObj_obj]

/-- Any endofunctor `FreeCDU.lift of fc` fixes every object of `FreeCDU S`. -/
theorem lift_obj_self
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj (of (S := S)) (S.src g) ⟶
        FreeMonoidalCategory.projectObj (of (S := S)) (S.tgt g))
    (X : FreeCDU S) : (lift (of (S := S)) fc).obj X = X := by
  change FreeMonoidalCategory.projectObj (of (S := S)) X.as.as = X
  exact projectObj_of (S := S) X.as.as

private lemma eqToHom_tensorHom_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ Y₁ X₂ Y₂ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

private lemma wordIso_lift_id_hom
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj (of (S := S)) (S.src g) ⟶
        FreeMonoidalCategory.projectObj (of (S := S)) (S.tgt g))
    (X : FreeMonoidalCategory (cduSig S).Obj) :
    (wordIso (lift (of (S := S)) fc) (𝟭 (FreeCDU S))
        (fun a ↦ eqToIso (lift_obj_of (of (S := S)) fc a)) X).hom =
      eqToHom (lift_obj_self fc ((quotientFunctor S).obj ⟨X⟩)) := by
  induction X with
  | of a =>
    refine (congrArg Iso.hom (wordIso_of (lift (of (S := S)) fc) (𝟭 (FreeCDU S))
      (fun a ↦ eqToIso (lift_obj_of (of (S := S)) fc a)) a)).trans ?_
    change eqToHom (lift_obj_of (of (S := S)) fc a) = _
    exact congrArg (eqToHom (C := FreeCDU S)) (Subsingleton.elim _ _)
  | unit =>
    have hη := lift_η (of (S := S)) fc
    have hε := Functor.LaxMonoidal.id_ε (C := FreeCDU S)
    refine (wordIso_tensorUnit_hom _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) hη hε).trans ?_
    refine (Category.id_comp _).trans ?_
    exact (eqToHom_refl _ rfl).symm
  | tensor X₁ X₂ ih₁ ih₂ =>
    have hδ := lift_δ (of (S := S)) fc ((quotientFunctor S).obj ⟨X₁⟩)
      ((quotientFunctor S).obj ⟨X₂⟩)
    have hμ := Functor.LaxMonoidal.id_μ ((quotientFunctor S).obj ⟨X₁⟩)
      ((quotientFunctor S).obj ⟨X₂⟩)
    have ht : (wordIso (lift (of (S := S)) fc) (𝟭 (FreeCDU S))
          (fun a ↦ eqToIso (lift_obj_of (of (S := S)) fc a)) X₁).hom ⊗ₘ
        (wordIso (lift (of (S := S)) fc) (𝟭 (FreeCDU S))
          (fun a ↦ eqToIso (lift_obj_of (of (S := S)) fc a)) X₂).hom =
        eqToHom (congrArg₂ (· ⊗ ·)
          (lift_obj_self fc ((quotientFunctor S).obj ⟨X₁⟩))
          (lift_obj_self fc ((quotientFunctor S).obj ⟨X₂⟩))) := by
      rw [ih₁, ih₂, eqToHom_tensorHom_eqToHom]
    refine (wordIso_tensor_hom _ _ _ ⟨X₁⟩ ⟨X₂⟩).trans ?_
    refine (congrArg₂ (· ≫ ·) hδ (congrArg₂ (· ≫ ·) ht hμ)).trans ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact congrArg (eqToHom (C := FreeCDU S)) (Subsingleton.elim _ _)

/-- An endofunctor `FreeCDU.lift of fc` whose coupon images agree with `coupon g` on `P`
preserves every morphism satisfying `AvoidsCoupon P` up to object-equality `eqToHom`. -/
theorem lift_map_eq_of_avoids {P : S.Coupon → Prop}
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj (of (S := S)) (S.src g) ⟶
        FreeMonoidalCategory.projectObj (of (S := S)) (S.tgt g))
    (hfc : ∀ g : S.Coupon, P g →
      fc g ≫ eqToHom (projectObj_of (S.tgt g)) = eqToHom (projectObj_of (S.src g)) ≫ coupon g)
    {X Y : FreeCDU S} {f : X ⟶ Y} (hf : AvoidsCoupon P f) :
    (lift (of (S := S)) fc).map f ≫ eqToHom (lift_obj_self fc Y) =
      eqToHom (lift_obj_self fc X) ≫ f := by
  have h := map_comp_wordIso_hom_of_avoids (F := lift (of (S := S)) fc) (G := 𝟭 (FreeCDU S))
    (e := fun a ↦ eqToIso (lift_obj_of (of (S := S)) fc a)) (P := P)
    (fun g hg ↦ by
      rw [lift_map_coupon, Functor.id_map, wordIso_lift_id_hom, wordIso_lift_id_hom]
      exact hfc g hg)
    (fun a ↦ eqToHom_comul (lift_obj_of (of (S := S)) fc a))
    (fun a ↦ eqToHom_counit (lift_obj_of (of (S := S)) fc a))
    (fun a ↦ eqToHom_uniform (lift_obj_of (of (S := S)) fc a))
    hf
  rw [wordIso_lift_id_hom, wordIso_lift_id_hom, Functor.id_map] at h
  exact h

/-- A scalar morphism `f : 𝟙_ (FreeCDU S) ⟶ 𝟙_ (FreeCDU S)` avoiding modified coupons is fixed
strictly by `FreeCDU.lift of fc`. -/
theorem lift_map_eq_of_avoids_unit {P : S.Coupon → Prop}
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj (of (S := S)) (S.src g) ⟶
        FreeMonoidalCategory.projectObj (of (S := S)) (S.tgt g))
    (hfc : ∀ g : S.Coupon, P g →
      fc g ≫ eqToHom (projectObj_of (S.tgt g)) = eqToHom (projectObj_of (S.src g)) ≫ coupon g)
    {f : 𝟙_ (FreeCDU S) ⟶ 𝟙_ (FreeCDU S)} (hf : AvoidsCoupon P f) :
    (lift (of (S := S)) fc).map f = f := by
  have h := lift_map_eq_of_avoids fc hfc hf
  rw [Subsingleton.elim (lift_obj_self fc (𝟙_ (FreeCDU S))) rfl] at h
  change (lift (of (S := S)) fc).map f ≫ 𝟙 _ = 𝟙 _ ≫ f at h
  rw [Category.comp_id, Category.id_comp] at h
  exact h

end LiftAvoids

end PaperLib.CategoryTheory.FreeCDU
