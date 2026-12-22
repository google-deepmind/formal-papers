/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DisplayDifferentialBundle

/-!
# Reverse Tangent Categories, Dual Functor Involution, and Discrete Instances

This module formalizes **reverse tangent categories** following Cruttwell–Lemay (2024):
the contravariant/dual involution equivalence between display differential bundles
`DisplayDifferentialBundle C D` and the dual bundle category `DualDifferentialBundle C D`,
its canonical reverse tangent bundle functor `C ⥤ DualDifferentialBundle C D`, forced
preservation of fiber zero objects, and the discrete reverse tangent category instance.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.zeroHom`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.projHom`: zero-section and
  projection bundle morphisms between trivial display bundles and `E`.
* `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dualFunOp`: the induced
  dual-direction fibration functor `DualDifferentialBundle C D ⥤ DisplayDifferentialBundle C D`.
* `PaperLib.CategoryTheory.TangentCategory.ReverseTangentCategory`,
  `PaperLib.CategoryTheory.TangentCategory.reverseTangentBundleFunctor`: reverse tangent category
  typeclass and canonical reverse tangent bundle functor `C ⥤ DualDifferentialBundle C D`.
* `PaperLib.CategoryTheory.TangentCategory.ReverseTangentCategory.discrete`: canonical reverse
  tangent category structure on any discrete tangent category with pullbacks.

## Main results

* `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.hom_trivial_eq_zeroHom`,
  `PaperLib.CategoryTheory.TangentCategory.DisplayDifferentialBundle.hom_to_trivial_eq_projHom`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dual_hom_from_trivial_unique`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dual_hom_to_trivial_unique`:
  initiality and terminality of trivial display bundles in fibers over a fixed base.
* `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.isIso_liftPullback_of_isIso`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.isIso_compLift_of_isIso`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.isIso_back_of_isIso`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dualFunOp_obj`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.isIso_dualBack_baseMap`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.pullbackMap_comp_dualFunOp_map`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dualFunOp_map_baseHom`,
  `PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle.dualFunOp_comp_baseFunctor`:
  isomorphism invariance, pullback relation, and base-functor compatibility of `dualFunOp`.
* `PaperLib.CategoryTheory.TangentCategory.reverseTangentBundleFunctor_comp_baseFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.isIso_dualFun_trivial_proj`,
  `PaperLib.CategoryTheory.TangentCategory.instIsIsoDualFunTrivialProj`,
  `PaperLib.CategoryTheory.TangentCategory.dualFun_map_zeroHom`: base sectioning and forced
  preservation of fiber zero objects.
* `PaperLib.CategoryTheory.TangentCategory.isIso_proj_of_discrete`: invertibility of bundle
  projections in a discrete tangent category.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* G. S. H. Cruttwell and J.-S. P. Lemay, *Reverse Tangent Categories*, 32nd EACSL Annual
  Conference on Computer Science Logic (CSL 2024), LIPIcs, Vol. 288, pp. 21:1–21:21, 2024,
  doi:10.4230/LIPIcs.CSL.2024.21.
* Davide Barbarossa, *An excursion into Dialectica and Differentiation*, arXiv:2410.22494 (2024)
  (source licensed under CC BY 4.0).

## Tags

tangent category, reverse tangent category, display differential bundle, dual bundle category
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.TangentCategory

namespace PaperLib.CategoryTheory.TangentCategory

noncomputable section

section FiberZeroObjectsAndDualHelpers

variable {C : Type u} [Category.{v} C] [TangentCategory C] {D : MorphismProperty C}

namespace DisplayDifferentialBundle

/-- The zero-section bundle morphism `trivialDisplayDifferentialBundle C D E.base ⟶ E` over
`𝟙 E.base`. -/
@[expose] def zeroHom (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    trivialDisplayDifferentialBundle C D E.base ⟶ E where
  f := E.zero
  lift_comm := by
    change zero.app E.base ≫ T.map E.zero = E.zero ≫ E.liftMap
    have hz := (zero.naturality E.zero).symm
    dsimp at hz
    rw [hz, E.zero_liftMap]

@[simp] theorem zeroHom_f (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    E.zeroHom.f = E.zero := rfl

@[simp] theorem zeroHom_baseHom (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    E.zeroHom.baseHom = 𝟙 E.base := by
  symm
  apply E.zeroHom.eq_baseHom_of_proj
  simp

/-- The projection bundle morphism `E ⟶ trivialDisplayDifferentialBundle C D E.base` over
`𝟙 E.base`. -/
@[expose] def projHom (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    E ⟶ trivialDisplayDifferentialBundle C D E.base where
  f := E.proj
  lift_comm := E.liftMap_map_proj

@[simp] theorem projHom_f (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    E.projHom.f = E.proj := rfl

@[simp] theorem projHom_baseHom (E : DisplayDifferentialBundle C D) [D.ContainsIdentities] :
    E.projHom.baseHom = 𝟙 E.base := by
  symm
  apply E.projHom.eq_baseHom_of_proj
  simp

/-- Any bundle morphism `trivialDisplayDifferentialBundle C D E.base ⟶ E` over `𝟙 E.base`
coincides with `E.zeroHom`. -/
theorem hom_trivial_eq_zeroHom {E : DisplayDifferentialBundle C D} [D.ContainsIdentities]
    (φ : trivialDisplayDifferentialBundle C D E.base ⟶ E) (h : φ.baseHom = 𝟙 E.base) :
    φ = E.zeroHom := by
  apply hom_ext
  have hz : (trivialDisplayDifferentialBundle C D E.base).zero ≫ φ.f = φ.baseHom ≫ E.zero :=
    φ.zero_comm
  rw [trivialDisplayDifferentialBundle_zero, h] at hz
  exact (Category.id_comp φ.f).symm.trans (hz.trans (Category.id_comp E.zero))

/-- Any bundle morphism `E ⟶ trivialDisplayDifferentialBundle C D E.base` over `𝟙 E.base`
coincides with `E.projHom`. -/
theorem hom_to_trivial_eq_projHom {E : DisplayDifferentialBundle C D} [D.ContainsIdentities]
    (ψ : E ⟶ trivialDisplayDifferentialBundle C D E.base) (h : ψ.baseHom = 𝟙 E.base) :
    ψ = E.projHom := by
  apply hom_ext
  have hp : ψ.f ≫ (trivialDisplayDifferentialBundle C D E.base).proj = E.proj ≫ ψ.baseHom :=
    ψ.proj_comm
  rw [trivialDisplayDifferentialBundle_proj, h] at hp
  exact (Category.comp_id ψ.f).symm.trans (hp.trans (Category.comp_id E.proj))

end DisplayDifferentialBundle

namespace DualDifferentialBundle

private theorem isPullback_pullback [IsTangentDisplayClass D]
    (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base) :
    IsPullback (E.pullback f).proj (E.pullbackMap f).f f E.proj := by
  rw [DisplayDifferentialBundle.pullback_proj, DisplayDifferentialBundle.pullbackMap_f]
  exact E.isPullback_pb f

private lemma pullback_hom_ext [IsTangentDisplayClass D]
    {E : DisplayDifferentialBundle C D} {A : C} (f : A ⟶ E.base)
    {G : DisplayDifferentialBundle C D} {φ ψ : G ⟶ E.pullback f}
    (h1 : φ.baseHom = ψ.baseHom)
    (h2 : φ ≫ E.pullbackMap f = ψ ≫ E.pullbackMap f) : φ = ψ := by
  apply DisplayDifferentialBundle.hom_ext
  apply (isPullback_pullback E f).hom_ext
  · rw [φ.proj_comm, ψ.proj_comm, h1]
  · simpa only [DisplayDifferentialBundle.comp_f] using congrArg PreDifferentialBundle.Hom.f h2

private lemma eqToHom_pullback_comp_baseHom [IsTangentDisplayClass D]
    {A : C} {E : DisplayDifferentialBundle C D} {f g : A ⟶ E.base} (h : f = g)
    {F : DisplayDifferentialBundle C D} (α : E.pullback f ⟶ F) :
    (eqToHom (pullback_eq h).symm ≫ α).baseHom = α.baseHom := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private lemma inv_back_baseHom [IsTangentDisplayClass D] {F G : DualDifferentialBundle C D}
    (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    (inv back).baseHom = 𝟙 F.base := by
  have h1 := congrArg PreDifferentialBundle.Hom.baseHom (IsIso.hom_inv_id back)
  rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.id_baseHom,
    hback] at h1
  exact (Category.id_comp _).symm.trans h1

private lemma pullbackZero_eqToHom [IsTangentDisplayClass D]
    {A : C} (E : DisplayDifferentialBundle C D) {f g : A ⟶ E.base} (h : f = g) :
    E.pullbackZero g ≫ (eqToHom (pullback_eq h).symm).f = E.pullbackZero f := by
  subst h
  simp only [eqToHom_refl, DisplayDifferentialBundle.id_f]
  change E.pullbackZero f ≫ 𝟙 (E.pbObj f) = E.pullbackZero f
  exact Category.comp_id _

variable [IsTangentDisplayClass D]

/-- In `DualDifferentialBundle C D`, any two morphisms out of the trivial bundle over `A` with
equal base maps coincide (so `⟨trivialDisplayDifferentialBundle C D A⟩` is initial over `𝟙 A` in
the fiber). -/
theorem dual_hom_from_trivial_unique {A : C} {X : DualDifferentialBundle C D}
    [D.ContainsIdentities]
    {φ₁ φ₂ : (⟨trivialDisplayDifferentialBundle C D A⟩ : DualDifferentialBundle C D) ⟶ X}
    (h : φ₁.baseMap = φ₂.baseMap) : φ₁ = φ₂ := by
  refine Hom.ext h ?_
  have hb1 : (eqToHom (pullback_eq h).symm ≫ φ₁.back).baseHom =
      𝟙 (trivialDisplayDifferentialBundle C D A).base :=
    (eqToHom_pullback_comp_baseHom h φ₁.back).trans φ₁.back_baseHom
  have h1 := DisplayDifferentialBundle.hom_to_trivial_eq_projHom
    (eqToHom (pullback_eq h).symm ≫ φ₁.back) hb1
  have h2 := DisplayDifferentialBundle.hom_to_trivial_eq_projHom φ₂.back φ₂.back_baseHom
  exact h1.trans h2.symm

/-- In `DualDifferentialBundle C D`, any two morphisms into the trivial bundle over `A` with
equal base maps coincide (so `⟨trivialDisplayDifferentialBundle C D A⟩` is terminal over `𝟙 A` in
the fiber). -/
theorem dual_hom_to_trivial_unique {A : C} {X : DualDifferentialBundle C D}
    [D.ContainsIdentities]
    {ψ₁ ψ₂ : X ⟶ (⟨trivialDisplayDifferentialBundle C D A⟩ : DualDifferentialBundle C D)}
    (h : ψ₁.baseMap = ψ₂.baseMap) : ψ₁ = ψ₂ := by
  refine Hom.ext h ?_
  let Z := trivialDisplayDifferentialBundle C D A
  have hisoZ : IsIso Z.proj := by
    change IsIso (𝟙 A); infer_instance
  have hiso : IsIso (Z.pbFst ψ₂.baseMap) :=
    (Z.isPullback_pb ψ₂.baseMap).isIso_fst_of_isIso
  have hze : Epi (Z.pullbackZero ψ₂.baseMap) := by
    have hinv : Z.pullbackZero ψ₂.baseMap = inv (Z.pbFst ψ₂.baseMap) := by
      rw [← cancel_mono (Z.pbFst ψ₂.baseMap), Z.pullbackZero_fst, IsIso.inv_hom_id]
    rw [hinv]
    infer_instance
  apply DisplayDifferentialBundle.hom_ext
  apply (cancel_epi (Z.pullbackZero ψ₂.baseMap : X.base ⟶ (Z.pullback ψ₂.baseMap).total)).mp
  have hz2 : (Z.pullbackZero ψ₂.baseMap : X.base ⟶ (Z.pullback ψ₂.baseMap).total) ≫ ψ₂.back.f =
      X.zero := ψ₂.back_zero
  have hz1 : Z.pullbackZero ψ₁.baseMap ≫ ψ₁.back.f = X.zero := ψ₁.back_zero
  have hcomp_f :
      (Z.pullbackZero ψ₂.baseMap : X.base ⟶ (Z.pullback ψ₂.baseMap).total) ≫
        (eqToHom (pullback_eq h).symm ≫ ψ₁.back).f =
      (Z.pullbackZero ψ₂.baseMap ≫ (eqToHom (pullback_eq h).symm).f) ≫ ψ₁.back.f := by
    rw [DisplayDifferentialBundle.comp_f]
    exact (Category.assoc _ _ _).symm
  exact hcomp_f.trans ((congrArg (· ≫ ψ₁.back.f) (pullbackZero_eqToHom Z h)).trans
    (hz1.trans hz2.symm))

/-- If `f : A ⟶ B` is an isomorphism, then `liftPullback f g` is an isomorphism. -/
theorem isIso_liftPullback_of_isIso {A B : C} (f : A ⟶ B) [hf : IsIso f]
    {E : DisplayDifferentialBundle C D} (g : B ⟶ E.base) :
    IsIso (liftPullback (E := E) f g) := by
  have hs : IsPullback ((liftPullback (E := E) f g).f ≫ (E.pullbackMap g).f)
      (E.pullback (f ≫ g)).proj E.proj (f ≫ g) := by
    rw [liftPullback_f_snd]
    exact (isPullback_pullback E (f ≫ g)).flip
  have h1 : IsPullback (liftPullback (E := E) f g).f (E.pullback (f ≫ g)).proj
      (E.pullback g).proj f :=
    IsPullback.of_right hs (liftPullback_f_fst f g) (isPullback_pullback E g).flip
  have hiso_f : IsIso (liftPullback (E := E) f g).f := h1.isIso_fst_of_isIso hf
  have : IsIso ((DisplayDifferentialBundle.totalFunctor C D).map (liftPullback (E := E) f g)) :=
    hiso_f
  exact isIso_of_reflects_iso (liftPullback (E := E) f g)
    (DisplayDifferentialBundle.totalFunctor C D)

private lemma liftPullback_comp_pullbackMap {A B : C} (f : A ⟶ B)
    {E : DisplayDifferentialBundle C D} (g : B ⟶ E.base) :
    liftPullback (E := E) f g ≫ E.pullbackMap g = E.pullbackMap (f ≫ g) :=
  DisplayDifferentialBundle.hom_ext (liftPullback_f_snd f g)

private lemma compLift_comp_pullbackMap {E F G : DualDifferentialBundle C D} (f : E.base ⟶ F.base)
    (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) :
    compLift f g back hback ≫ F.toBundle.pullbackMap f =
      liftPullback (E := G.toBundle) f g ≫ back :=
  DisplayDifferentialBundle.hom_ext (compLift_f_snd f g back hback)

private def compLiftInv {E F G : DualDifferentialBundle C D} (f : E.base ⟶ F.base)
    (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    F.toBundle.pullback f ⟶ G.toBundle.pullback (f ≫ g) :=
  G.toBundle.pullbackLiftHom (f ≫ g)
    (F.toBundle.pullbackMap f ≫ inv back ≫ G.toBundle.pullbackMap g) (𝟙 E.base) (by
      have hinv := inv_back_baseHom g back hback
      simp [DisplayDifferentialBundle.comp_baseHom, hinv])

private lemma compLiftInv_comp_pullbackMap {E F G : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    compLiftInv f g back hback ≫ G.toBundle.pullbackMap (f ≫ g) =
      F.toBundle.pullbackMap f ≫ inv back ≫ G.toBundle.pullbackMap g := by
  have hinv := inv_back_baseHom g back hback
  exact G.toBundle.pullbackLiftHom_comp_pullbackMap (f ≫ g)
    (F.toBundle.pullbackMap f ≫ inv back ≫ G.toBundle.pullbackMap g) (𝟙 E.base) (by
      simp [DisplayDifferentialBundle.comp_baseHom, hinv])

private lemma compLiftInv_baseHom {E F G : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    (compLiftInv f g back hback).baseHom = 𝟙 E.base :=
  G.toBundle.pullbackLiftHom_baseHom _ _ _ _

private lemma compLiftInv_comp_liftPullback {E F G : DualDifferentialBundle C D}
    (f : E.base ⟶ F.base) (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    compLiftInv f g back hback ≫ liftPullback (E := G.toBundle) f g =
      F.toBundle.pullbackMap f ≫ inv back := by
  have hinv := inv_back_baseHom g back hback
  refine pullback_hom_ext g ?_ ?_
  · rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.comp_baseHom,
      compLiftInv_baseHom, liftPullback_baseHom, DisplayDifferentialBundle.pullbackMap_baseHom,
      hinv]
    exact (Category.id_comp f).trans (Category.comp_id f).symm
  · rw [Category.assoc, liftPullback_comp_pullbackMap, compLiftInv_comp_pullbackMap,
      Category.assoc]

/-- If `back` is an isomorphism, then `compLift f g back hback` is an isomorphism. -/
theorem isIso_compLift_of_isIso {E F G : DualDifferentialBundle C D} (f : E.base ⟶ F.base)
    (g : F.base ⟶ G.base) (back : G.toBundle.pullback g ⟶ F.toBundle)
    (hback : back.baseHom = 𝟙 F.base) [IsIso back] :
    IsIso (compLift f g back hback) := by
  refine ⟨⟨compLiftInv f g back hback, ?_, ?_⟩⟩
  · refine pullback_hom_ext (f ≫ g) ?_ ?_
    · rw [DisplayDifferentialBundle.comp_baseHom, compLift_baseHom, compLiftInv_baseHom,
        DisplayDifferentialBundle.id_baseHom]
      exact Category.id_comp _
    · rw [Category.assoc, compLiftInv_comp_pullbackMap, ← Category.assoc,
        compLift_comp_pullbackMap, Category.assoc, IsIso.hom_inv_id_assoc back,
        liftPullback_comp_pullbackMap, Category.id_comp]
  · refine pullback_hom_ext f ?_ ?_
    · rw [DisplayDifferentialBundle.comp_baseHom, compLiftInv_baseHom, compLift_baseHom,
        DisplayDifferentialBundle.id_baseHom]
      exact Category.id_comp _
    · rw [Category.assoc, compLift_comp_pullbackMap, ← Category.assoc,
        compLiftInv_comp_liftPullback, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]

private lemma back_comp_cancel {E F : DualDifferentialBundle C D} {α β : E ⟶ F}
    (h : α = β) :
    α.back = eqToHom (pullback_eq (congrArg Hom.baseMap h)) ≫ β.back := by
  subst h; simp

/-- If `α : E ⟶ F` is an isomorphism in `DualDifferentialBundle C D`, then `α.back` is an
isomorphism in `DisplayDifferentialBundle C D`. -/
theorem isIso_back_of_isIso {E F : DualDifferentialBundle C D} (α : E ⟶ F) [IsIso α] :
    IsIso α.back := by
  have hα : IsIso α.baseMap := (baseFunctor C D).map_isIso α
  have hinvα : IsIso (inv α).baseMap := (baseFunctor C D).map_isIso (inv α)
  let iso₁ : E.toBundle.pullback (α.baseMap ≫ (inv α).baseMap) ⟶ E.toBundle :=
    eqToHom (pullback_eq (congrArg Hom.baseMap (IsIso.hom_inv_id α))) ≫
      E.toBundle.pullbackMap (𝟙 E.base)
  let iso₂ : F.toBundle.pullback ((inv α).baseMap ≫ α.baseMap) ⟶ F.toBundle :=
    eqToHom (pullback_eq (congrArg Hom.baseMap (IsIso.inv_hom_id α))) ≫
      F.toBundle.pullbackMap (𝟙 F.base)
  have h1 : compLift α.baseMap (inv α).baseMap (inv α).back (inv α).back_baseHom ≫ α.back =
      iso₁ := by
    simpa [comp_back, id_back, iso₁] using back_comp_cancel (IsIso.hom_inv_id α)
  have h2 : compLift (inv α).baseMap α.baseMap α.back α.back_baseHom ≫ (inv α).back =
      iso₂ := by
    simpa [comp_back, id_back, iso₂] using back_comp_cancel (IsIso.inv_hom_id α)
  let s : E.toBundle ⟶ F.toBundle.pullback α.baseMap :=
    inv iso₁ ≫ compLift α.baseMap (inv α).baseMap (inv α).back (inv α).back_baseHom
  have hs : s ≫ α.back = 𝟙 E.toBundle := by
    rw [← cancel_mono (inv iso₁)]
    dsimp only [s]
    have h1' : (compLift α.baseMap (inv α).baseMap (inv α).back (inv α).back_baseHom ≫
        α.back) ≫ inv iso₁ = 𝟙 _ := by
      rw [h1, IsIso.hom_inv_id iso₁]
    rw [Category.assoc, Category.assoc,
      ← Category.assoc (compLift α.baseMap (inv α).baseMap (inv α).back (inv α).back_baseHom)
        α.back (inv iso₁),
      h1', Category.comp_id, Category.id_comp]
  have hiso_lift : IsIso (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) :=
    isIso_liftPullback_of_isIso (inv α).baseMap α.baseMap
  have hiso_pb : IsIso (E.toBundle.pullbackMap (inv α).baseMap) := inferInstance
  have hr_eq : α.back =
      inv (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) ≫
        compLift (inv α).baseMap α.baseMap α.back α.back_baseHom ≫
        E.toBundle.pullbackMap (inv α).baseMap := by
    rw [compLift_comp_pullbackMap, IsIso.inv_hom_id_assoc]
  let l : E.toBundle ⟶ F.toBundle.pullback α.baseMap :=
    inv (E.toBundle.pullbackMap (inv α).baseMap) ≫ (inv α).back ≫ inv iso₂ ≫
      liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap
  have hl : α.back ≫ l = 𝟙 (F.toBundle.pullback α.baseMap) := by
    dsimp only [l]
    calc α.back ≫ inv (E.toBundle.pullbackMap (inv α).baseMap) ≫ (inv α).back ≫ inv iso₂ ≫
          liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap
      _ = (inv (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) ≫
            compLift (inv α).baseMap α.baseMap α.back α.back_baseHom ≫
            E.toBundle.pullbackMap (inv α).baseMap) ≫
          inv (E.toBundle.pullbackMap (inv α).baseMap) ≫ (inv α).back ≫ inv iso₂ ≫
          liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap := by
            conv_lhs => rw [hr_eq]
      _ = inv (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) ≫
          (compLift (inv α).baseMap α.baseMap α.back α.back_baseHom ≫ (inv α).back) ≫
          inv iso₂ ≫ liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap := by
            simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = inv (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) ≫
          (iso₂ ≫ inv iso₂) ≫ liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap := by
            rw [h2]
            exact congrArg (inv (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap) ≫ ·)
              (Category.assoc iso₂ (inv iso₂)
                (liftPullback (E := F.toBundle) (inv α).baseMap α.baseMap)).symm
      _ = 𝟙 (F.toBundle.pullback α.baseMap) := by
            rw [IsIso.hom_inv_id iso₂, Category.id_comp, IsIso.inv_hom_id]
  have hsl : s = l := by
    calc s = s ≫ (α.back ≫ l) := by rw [hl, Category.comp_id]
      _ = (s ≫ α.back) ≫ l := (Category.assoc s α.back l).symm
      _ = l := by rw [hs, Category.id_comp]
  exact ⟨⟨s, by rw [hsl]; exact hl, hs⟩⟩

private lemma dualFun_baseEq
    {dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D}
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D) (E : DisplayDifferentialBundle C D) :
    (dualFun.obj E).base = E.base :=
  Functor.congr_obj hcomp E

private lemma dualFun_map_baseMap
    {dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D}
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D) {E F : DisplayDifferentialBundle C D}
    (α : E ⟶ F) :
    (dualFun.map α).baseMap =
      eqToHom (dualFun_baseEq hcomp E) ≫ α.baseHom ≫ eqToHom (dualFun_baseEq hcomp F).symm :=
  Functor.congr_hom hcomp α

omit [TangentCategory C] in
private lemma eqToHom_base_comp_eqToHom {A B B' C' : C} (m : B ⟶ B')
    (h₁ : A = B) (h₂ : B' = C') (hb : B = B') (hm : m = eqToHom hb) :
    eqToHom h₁ ≫ m ≫ eqToHom h₂ = eqToHom (h₁.trans (hb.trans h₂)) := by
  subst h₁ h₂ hb hm; simp

private lemma dualBack_baseMap_eq
    {dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D}
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D) {X Y : DualDifferentialBundle C D}
    (φ : X ⟶ Y) :
    (dualFun.map φ.back).baseMap =
      eqToHom ((dualFun_baseEq hcomp (Y.toBundle.pullback φ.baseMap)).trans
        ((DisplayDifferentialBundle.pullback_base Y.toBundle φ.baseMap).trans
          (dualFun_baseEq hcomp X.toBundle).symm)) := by
  rw [dualFun_map_baseMap hcomp φ.back]
  exact eqToHom_base_comp_eqToHom φ.back.baseHom _ _
    (DisplayDifferentialBundle.pullback_base Y.toBundle φ.baseMap)
    (φ.back_baseHom.trans (eqToHom_refl _ rfl).symm)

private lemma dualFun_map_comp_back
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    {E₁ E₂ E₃ : DisplayDifferentialBundle C D} (u : E₁ ⟶ E₂) (v : E₂ ⟶ E₃) :
    (dualFun.map (u ≫ v)).back =
      eqToHom (pullback_eq (congrArg Hom.baseMap (dualFun.map_comp u v))) ≫
        compLift (dualFun.map u).baseMap (dualFun.map v).baseMap
          (dualFun.map v).back (dualFun.map v).back_baseHom ≫ (dualFun.map u).back := by
  simpa [comp_back] using back_comp_cancel (dualFun.map_comp u v)

private lemma eqToHom_pullbackMap_eq
    {E : DisplayDifferentialBundle C D} {A : C} {f g : A ⟶ E.base} (h : f = g) :
    eqToHom (pullback_eq h) ≫ E.pullbackMap g = E.pullbackMap f :=
  DisplayDifferentialBundle.hom_ext (eqToHom_pullback_snd h (pullback_eq h))

private lemma pullbackLiftHom_id_eq_inv {E : DisplayDifferentialBundle C D} {A : C}
    (f : A ⟶ E.base) [IsIso f] (g : E.base ⟶ A) (hg : g ≫ f = 𝟙 E.base) :
    E.pullbackLiftHom f (𝟙 E) g (hg.trans (DisplayDifferentialBundle.id_baseHom E).symm) =
      inv (E.pullbackMap f) := by
  rw [← cancel_mono (E.pullbackMap f), E.pullbackLiftHom_comp_pullbackMap, IsIso.inv_hom_id]

omit [TangentCategory C] in
private lemma eqToHom_cancel_left {A B : C} (h₁ : A = B) (h₂ : B = A) {m : B ⟶ A}
    (hm : eqToHom h₁ ≫ m = 𝟙 A) : m = eqToHom h₂ := by
  subst h₁; simpa using hm

omit [TangentCategory C] in
private lemma eqToHom_id_chain {A B C₀ D₀ E₀ : C} (m : C₀ ⟶ D₀)
    (h1 : A = B) (h2 : B = C₀) (h3 : D₀ = E₀) (h4 : A = C₀) (h5 : D₀ = E₀) :
    eqToHom h1 ≫ 𝟙 B ≫ 𝟙 B ≫ eqToHom h2 ≫ m ≫ eqToHom h3 =
      eqToHom h4 ≫ m ≫ eqToHom h5 := by
  subst h1 h2 h3; simp

omit [TangentCategory C] in
private lemma eqToHom_trans_id {A B : C} (h₁ : A = B) (h₂ : B = A) :
    eqToHom h₁ ≫ eqToHom h₂ = 𝟙 A := by
  subst h₁; simp

private lemma dualFunOp_pullbackLiftHom_eq
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back)
    {X Y : DualDifferentialBundle C D} (φ : X ⟶ Y) :
    let _ : IsIso (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back := hiso Y.toBundle φ.baseMap
    let _ : IsIso (dualFun.map φ.back).baseMap := by
      rw [dualBack_baseMap_eq hcomp φ]; infer_instance
    let g₁ : (dualFun.obj X.toBundle).base ⟶ (dualFun.obj (Y.toBundle.pullback φ.baseMap)).base :=
      eqToHom ((Functor.congr_obj hcomp X.toBundle).trans
        ((DisplayDifferentialBundle.pullback_base Y.toBundle φ.baseMap).symm.trans
          (Functor.congr_obj hcomp (Y.toBundle.pullback φ.baseMap)).symm))
    let hg₁ : g₁ ≫ (dualFun.map φ.back).baseMap =
        PreDifferentialBundle.Hom.baseHom (𝟙 (dualFun.obj X.toBundle).toBundle) := by
      rw [DisplayDifferentialBundle.id_baseHom, dualBack_baseMap_eq hcomp φ]
      exact eqToHom_trans_id _ _
    (dualFun.obj X.toBundle).toBundle.pullbackLiftHom (dualFun.map φ.back).baseMap
        (𝟙 _) g₁ hg₁ ≫
      (dualFun.map φ.back).back ≫ inv (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back ≫
        (dualFun.obj Y.toBundle).toBundle.pullbackMap
          (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap =
      inv ((dualFun.obj X.toBundle).toBundle.pullbackMap (dualFun.map φ.back).baseMap) ≫
        (dualFun.map φ.back).back ≫ inv (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back ≫
          (dualFun.obj Y.toBundle).toBundle.pullbackMap
            (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap := by
  intro _ _ g₁ hg₁
  have hp := pullbackLiftHom_id_eq_inv (E := (dualFun.obj X.toBundle).toBundle)
    (dualFun.map φ.back).baseMap g₁ (by
      rw [dualBack_baseMap_eq hcomp φ]; exact eqToHom_trans_id _ _)
  exact congrArg (· ≫ _) hp

private lemma dualFunOp_comp_aux
    (df : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : df ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (df.map (E.pullbackMap f)).back)
    {X Y Z : DualDifferentialBundle C D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    let X' := (df.obj X.toBundle).toBundle
    let Y' := (df.obj Y.toBundle).toBundle
    let Z' := (df.obj Z.toBundle).toBundle
    let _ : IsIso (df.map (Y.toBundle.pullbackMap φ.baseMap)).back := hiso Y.toBundle φ.baseMap
    let _ : IsIso (df.map (Z.toBundle.pullbackMap ψ.baseMap)).back := hiso Z.toBundle ψ.baseMap
    let _ : IsIso (df.map (Z.toBundle.pullbackMap (φ ≫ ψ).baseMap)).back :=
      hiso Z.toBundle (φ ≫ ψ).baseMap
    let _ : IsIso (df.map φ.back).baseMap := by rw [dualBack_baseMap_eq hcomp φ]; infer_instance
    let _ : IsIso (df.map ψ.back).baseMap := by rw [dualBack_baseMap_eq hcomp ψ]; infer_instance
    let _ : IsIso (df.map (φ ≫ ψ).back).baseMap := by
      rw [dualBack_baseMap_eq hcomp (φ ≫ ψ)]; infer_instance
    inv (X'.pullbackMap (df.map (φ ≫ ψ).back).baseMap) ≫ (df.map (φ ≫ ψ).back).back ≫
        inv (df.map (Z.toBundle.pullbackMap (φ ≫ ψ).baseMap)).back ≫
          Z'.pullbackMap (df.map (Z.toBundle.pullbackMap (φ ≫ ψ).baseMap)).baseMap =
      (inv (X'.pullbackMap (df.map φ.back).baseMap) ≫ (df.map φ.back).back ≫
          inv (df.map (Y.toBundle.pullbackMap φ.baseMap)).back ≫
            Y'.pullbackMap (df.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap) ≫
        (inv (Y'.pullbackMap (df.map ψ.back).baseMap) ≫ (df.map ψ.back).back ≫
          inv (df.map (Z.toBundle.pullbackMap ψ.baseMap)).back ≫
            Z'.pullbackMap (df.map (Z.toBundle.pullbackMap ψ.baseMap)).baseMap) := by
  intro X' Y' Z' _ _ _ _ _ _
  let P₁ := (df.obj (Y.toBundle.pullback φ.baseMap)).toBundle
  let P₂ := (df.obj (Z.toBundle.pullback ψ.baseMap)).toBundle
  let p₁ := Y.toBundle.pullbackMap φ.baseMap
  let p₂ := Z.toBundle.pullbackMap ψ.baseMap
  let p₁₂ := Z.toBundle.pullbackMap (φ ≫ ψ).baseMap
  let c := compLift φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom
  let l := liftPullback (E := Z.toBundle) φ.baseMap ψ.baseMap
  have hc_back : (φ ≫ ψ).back = c ≫ φ.back := rfl
  have hcp₁ : c ≫ p₁ = l ≫ ψ.back :=
    compLift_comp_pullbackMap φ.baseMap ψ.baseMap ψ.back ψ.back_baseHom
  have hlp₂ : l ≫ p₂ = p₁₂ := liftPullback_comp_pullbackMap φ.baseMap ψ.baseMap
  have hb_c : IsIso (df.map c).baseMap := by
    have hc_eq : (df.map c).baseMap = eqToHom ((dualFun_baseEq hcomp _).trans
        ((DisplayDifferentialBundle.pullback_base Z.toBundle (φ.baseMap ≫ ψ.baseMap)).trans
          ((DisplayDifferentialBundle.pullback_base Y.toBundle φ.baseMap).symm.trans
            (dualFun_baseEq hcomp _).symm))) := by
      rw [dualFun_map_baseMap hcomp c]
      exact eqToHom_base_comp_eqToHom c.baseHom _ _
        ((DisplayDifferentialBundle.pullback_base _ _).trans
          (DisplayDifferentialBundle.pullback_base _ _).symm)
        (compLift_baseHom _ _ _ _ |>.trans (eqToHom_refl _ rfl).symm)
    rw [hc_eq]; infer_instance
  let _ := isIso_compLift_of_isIso (df.map l).baseMap (df.map p₂).baseMap
    (df.map p₂).back (df.map p₂).back_baseHom
  let _ := isIso_compLift_of_isIso (df.map c).baseMap (df.map p₁).baseMap
    (df.map p₁).back (df.map p₁).back_baseHom
  have hlp₂_base : (df.map l ≫ df.map p₂).baseMap = (df.map p₁₂).baseMap :=
    (congrArg Hom.baseMap (df.map_comp l p₂)).symm.trans
      (congrArg (fun k ↦ (df.map k).baseMap) hlp₂)
  have h3 : (df.map p₁₂).back = eqToHom (pullback_eq hlp₂_base.symm) ≫
      compLift (df.map l).baseMap (df.map p₂).baseMap (df.map p₂).back
        (df.map p₂).back_baseHom ≫ (df.map l).back := by
    rw [back_comp_cancel (congrArg df.map hlp₂.symm), dualFun_map_comp_back, ← Category.assoc,
      ← Category.assoc, eqToHom_trans, Category.assoc]
  have h_mid : (df.map l).back ≫ inv (df.map p₁₂).back ≫ Z'.pullbackMap (df.map p₁₂).baseMap =
      P₂.pullbackMap (df.map l).baseMap ≫ inv (df.map p₂).back ≫
        Z'.pullbackMap (df.map p₂).baseMap := by
    let e3 := eqToHom (pullback_eq hlp₂_base.symm)
    let clp₂ := compLift (df.map l).baseMap (df.map p₂).baseMap (df.map p₂).back
      (df.map p₂).back_baseHom
    rw [← cancel_epi (e3 ≫ clp₂)]
    calc (e3 ≫ clp₂) ≫ (df.map l).back ≫ inv (df.map p₁₂).back ≫
          Z'.pullbackMap (df.map p₁₂).baseMap
      _ = (e3 ≫ clp₂ ≫ (df.map l).back) ≫ inv (df.map p₁₂).back ≫
            Z'.pullbackMap (df.map p₁₂).baseMap := by simp only [Category.assoc]
      _ = Z'.pullbackMap (df.map p₁₂).baseMap := by rw [← h3, IsIso.hom_inv_id_assoc]
      _ = e3 ≫ Z'.pullbackMap (df.map l ≫ df.map p₂).baseMap :=
            (eqToHom_pullbackMap_eq hlp₂_base.symm).symm
      _ = e3 ≫ (liftPullback (df.map l).baseMap (df.map p₂).baseMap ≫ (df.map p₂).back) ≫
            inv (df.map p₂).back ≫ Z'.pullbackMap (df.map p₂).baseMap := by
              rw [Category.assoc (liftPullback _ _), IsIso.hom_inv_id_assoc,
                liftPullback_comp_pullbackMap]; rfl
      _ = (e3 ≫ clp₂) ≫ P₂.pullbackMap (df.map l).baseMap ≫ inv (df.map p₂).back ≫
            Z'.pullbackMap (df.map p₂).baseMap := by
              rw [← compLift_comp_pullbackMap, Category.assoc, Category.assoc]
  have hcp₁_base : (df.map c ≫ df.map p₁).baseMap = (df.map l ≫ df.map ψ.back).baseMap :=
    (congrArg Hom.baseMap (df.map_comp c p₁)).symm.trans
      ((congrArg (fun k ↦ (df.map k).baseMap) hcp₁).trans
        (congrArg Hom.baseMap (df.map_comp l ψ.back)))
  have h2 : eqToHom (pullback_eq hcp₁_base) ≫
      compLift (df.map l).baseMap (df.map ψ.back).baseMap (df.map ψ.back).back
        (df.map ψ.back).back_baseHom ≫ (df.map l).back =
      compLift (df.map c).baseMap (df.map p₁).baseMap (df.map p₁).back
        (df.map p₁).back_baseHom ≫ (df.map c).back := by
    have hAB := back_comp_cancel (congrArg df.map hcp₁)
    rw [dualFun_map_comp_back df c p₁, dualFun_map_comp_back df l ψ.back] at hAB
    have hAB' := congrArg (eqToHom (pullback_eq (congrArg Hom.baseMap
      (df.map_comp c p₁))).symm ≫ ·) hAB
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hAB'
    simpa only [Category.assoc] using hAB'.symm
  have h_core : inv (P₁.pullbackMap (df.map c).baseMap) ≫ (df.map c).back ≫
        inv (df.map p₁₂).back ≫ Z'.pullbackMap (df.map p₁₂).baseMap =
      inv (df.map p₁).back ≫ Y'.pullbackMap (df.map p₁).baseMap ≫
        inv (Y'.pullbackMap (df.map ψ.back).baseMap) ≫ (df.map ψ.back).back ≫
        inv (df.map p₂).back ≫ Z'.pullbackMap (df.map p₂).baseMap := by
    let e2 := eqToHom (pullback_eq hcp₁_base)
    let clp₁ := compLift (df.map c).baseMap (df.map p₁).baseMap (df.map p₁).back
      (df.map p₁).back_baseHom
    rw [← cancel_epi (clp₁ ≫ P₁.pullbackMap (df.map c).baseMap), Category.assoc clp₁,
      IsIso.hom_inv_id_assoc, ← Category.assoc clp₁, ← h2, Category.assoc e2,
      Category.assoc (compLift _ _ _ _), h_mid, ← Category.assoc (compLift _ _ _ _),
      compLift_comp_pullbackMap]
    have hR1 : (clp₁ ≫ P₁.pullbackMap (df.map c).baseMap) ≫ inv (df.map p₁).back ≫
          Y'.pullbackMap (df.map p₁).baseMap ≫ inv (Y'.pullbackMap (df.map ψ.back).baseMap) =
        e2 ≫ liftPullback (df.map l).baseMap (df.map ψ.back).baseMap := by
      rw [Category.assoc clp₁, ← Category.assoc clp₁, compLift_comp_pullbackMap,
        Category.assoc (liftPullback _ _), IsIso.hom_inv_id_assoc,
        ← Category.assoc (liftPullback _ _), liftPullback_comp_pullbackMap,
        ← cancel_mono (Y'.pullbackMap (df.map ψ.back).baseMap), Category.assoc, Category.assoc e2,
        IsIso.inv_hom_id, Category.comp_id, liftPullback_comp_pullbackMap]
      exact (eqToHom_pullbackMap_eq hcp₁_base).symm
    have hR1' : ((clp₁ ≫ P₁.pullbackMap (df.map c).baseMap) ≫ inv (df.map p₁).back ≫
          Y'.pullbackMap (df.map p₁).baseMap ≫ inv (Y'.pullbackMap (df.map ψ.back).baseMap)) ≫
          (df.map ψ.back).back ≫ inv (df.map p₂).back ≫ Z'.pullbackMap (df.map p₂).baseMap =
        e2 ≫ liftPullback (df.map l).baseMap (df.map ψ.back).baseMap ≫
          (df.map ψ.back).back ≫ inv (df.map p₂).back ≫ Z'.pullbackMap (df.map p₂).baseMap := by
      rw [hR1, Category.assoc]
    simpa only [Category.assoc] using hR1'.symm
  have hc_base : (df.map c ≫ df.map φ.back).baseMap = (df.map (φ ≫ ψ).back).baseMap :=
    (congrArg Hom.baseMap (df.map_comp c φ.back)).symm.trans
      (congrArg (fun k ↦ (df.map k).baseMap) hc_back.symm)
  have h1 : (df.map (φ ≫ ψ).back).back = eqToHom (pullback_eq hc_base.symm) ≫
      compLift (df.map c).baseMap (df.map φ.back).baseMap (df.map φ.back).back
        (df.map φ.back).back_baseHom ≫ (df.map c).back := by
    rw [back_comp_cancel (congrArg df.map hc_back), dualFun_map_comp_back]
    simp only [← Category.assoc, eqToHom_trans]
  have h_front : inv (X'.pullbackMap (df.map (φ ≫ ψ).back).baseMap) ≫ (df.map (φ ≫ ψ).back).back =
      inv (X'.pullbackMap (df.map φ.back).baseMap) ≫ (df.map φ.back).back ≫
        inv (P₁.pullbackMap (df.map c).baseMap) ≫ (df.map c).back := by
    rw [← cancel_epi (X'.pullbackMap (df.map (φ ≫ ψ).back).baseMap), IsIso.hom_inv_id_assoc, h1]
    calc eqToHom (pullback_eq hc_base.symm) ≫ compLift (df.map c).baseMap (df.map φ.back).baseMap
          (df.map φ.back).back (df.map φ.back).back_baseHom ≫ (df.map c).back
      _ = eqToHom (pullback_eq hc_base.symm) ≫ (compLift (df.map c).baseMap (df.map φ.back).baseMap
            (df.map φ.back).back (df.map φ.back).back_baseHom ≫
            P₁.pullbackMap (df.map c).baseMap) ≫
            inv (P₁.pullbackMap (df.map c).baseMap) ≫ (df.map c).back := by
            simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = (eqToHom (pullback_eq hc_base.symm) ≫
            liftPullback (df.map c).baseMap (df.map φ.back).baseMap ≫
            X'.pullbackMap (df.map φ.back).baseMap) ≫
            inv (X'.pullbackMap (df.map φ.back).baseMap) ≫ (df.map φ.back).back ≫
            inv (P₁.pullbackMap (df.map c).baseMap) ≫ (df.map c).back := by
            rw [compLift_comp_pullbackMap, Category.assoc]; symm
            simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = X'.pullbackMap (df.map (φ ≫ ψ).back).baseMap ≫
            inv (X'.pullbackMap (df.map φ.back).baseMap) ≫ (df.map φ.back).back ≫
            inv (P₁.pullbackMap (df.map c).baseMap) ≫ (df.map c).back := by
            rw [liftPullback_comp_pullbackMap]
            change (eqToHom (pullback_eq hc_base.symm) ≫
              X'.pullbackMap (df.map c ≫ df.map φ.back).baseMap) ≫ _ = _
            rw [eqToHom_pullbackMap_eq hc_base.symm]
  change inv (X'.pullbackMap (df.map (φ ≫ ψ).back).baseMap) ≫ (df.map (φ ≫ ψ).back).back ≫
      inv (df.map p₁₂).back ≫ Z'.pullbackMap (df.map p₁₂).baseMap = _
  rw [← Category.assoc _ (df.map (φ ≫ ψ).back).back, h_front, Category.assoc, Category.assoc,
    Category.assoc, h_core]
  simp only [Category.assoc, p₁, p₂]

/-- Given a functor `dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D`
preserving bases and sending Cartesian pullback maps to morphisms with invertible backward
components, `dualFunOp` is the induced dual-direction functor
`DualDifferentialBundle C D ⥤ DisplayDifferentialBundle C D` ([ReverseTC24, Prop. 22]). -/
@[expose] def dualFunOp
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back) :
    DualDifferentialBundle C D ⥤ DisplayDifferentialBundle C D where
  obj X := (dualFun.obj X.toBundle).toBundle
  map {X Y} φ :=
    let _ : IsIso (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back := hiso Y.toBundle φ.baseMap
    let g₁ : (dualFun.obj X.toBundle).base ⟶ (dualFun.obj (Y.toBundle.pullback φ.baseMap)).base :=
      eqToHom ((Functor.congr_obj hcomp X.toBundle).trans
        ((DisplayDifferentialBundle.pullback_base Y.toBundle φ.baseMap).symm.trans
          (Functor.congr_obj hcomp (Y.toBundle.pullback φ.baseMap)).symm))
    let hg₁ : g₁ ≫ (dualFun.map φ.back).baseMap =
        PreDifferentialBundle.Hom.baseHom (𝟙 (dualFun.obj X.toBundle).toBundle) := by
      rw [DisplayDifferentialBundle.id_baseHom, dualBack_baseMap_eq hcomp φ]
      exact eqToHom_trans_id _ _
    (dualFun.obj X.toBundle).toBundle.pullbackLiftHom (dualFun.map φ.back).baseMap
      (𝟙 _) g₁ hg₁ ≫
      (dualFun.map φ.back).back ≫ inv (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back ≫
        (dualFun.obj Y.toBundle).toBundle.pullbackMap
          (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap
  map_id X := by
    let _ : IsIso (dualFun.map (X.toBundle.pullbackMap (𝟙 X.base))).back :=
      hiso X.toBundle (𝟙 X.base)
    change _ ≫ (dualFun.map (X.toBundle.pullbackMap (𝟙 X.base))).back ≫
      inv (dualFun.map (X.toBundle.pullbackMap (𝟙 X.base))).back ≫ _ = _
    rw [IsIso.hom_inv_id_assoc]
    exact (dualFun.obj X.toBundle).toBundle.pullbackLiftHom_comp_pullbackMap _ _ _ _
  map_comp {X Y Z} φ ψ := by
    let _ := hiso Y.toBundle φ.baseMap
    let _ := hiso Z.toBundle ψ.baseMap
    let _ := hiso Z.toBundle (φ ≫ ψ).baseMap
    have _ : IsIso (dualFun.map φ.back).baseMap := by
      rw [dualBack_baseMap_eq hcomp φ]; infer_instance
    have _ : IsIso (dualFun.map ψ.back).baseMap := by
      rw [dualBack_baseMap_eq hcomp ψ]; infer_instance
    have _ : IsIso (dualFun.map (φ ≫ ψ).back).baseMap := by
      rw [dualBack_baseMap_eq hcomp (φ ≫ ψ)]; infer_instance
    dsimp only
    rw [dualFunOp_pullbackLiftHom_eq dualFun hcomp hiso (φ ≫ ψ),
      dualFunOp_pullbackLiftHom_eq dualFun hcomp hiso φ,
      dualFunOp_pullbackLiftHom_eq dualFun hcomp hiso ψ]
    exact dualFunOp_comp_aux dualFun hcomp hiso φ ψ

@[simp] theorem dualFunOp_obj
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back)
    (X : DualDifferentialBundle C D) :
    (dualFunOp dualFun hcomp hiso).obj X = (dualFun.obj X.toBundle).toBundle := rfl

/-- For a base-preserving functor
`dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D`, the backward map
`dualFun.map φ.back` has an invertible base morphism. -/
theorem isIso_dualBack_baseMap
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    {X Y : DualDifferentialBundle C D} (φ : X ⟶ Y) :
    IsIso (dualFun.map φ.back).baseMap := by
  rw [dualBack_baseMap_eq hcomp φ]; infer_instance

/-- Precomposing `(dualFunOp dualFun hcomp hiso).map φ` with the pullback projection along
`(dualFun.map φ.back).baseMap` cancels the initial vertical lift, leaving the three-arrow
composite of `(dualFun.map φ.back).back`,
`inv (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back`, and the pullback projection along
`(dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap`. -/
theorem pullbackMap_comp_dualFunOp_map
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back)
    {X Y : DualDifferentialBundle C D} (φ : X ⟶ Y) :
    let _ : IsIso (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back :=
      hiso Y.toBundle φ.baseMap
    (dualFun.obj X.toBundle).toBundle.pullbackMap (dualFun.map φ.back).baseMap ≫
        (dualFunOp dualFun hcomp hiso).map φ =
      (dualFun.map φ.back).back ≫
        inv (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back ≫
          (dualFun.obj Y.toBundle).toBundle.pullbackMap
            (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).baseMap := by
  intro _
  have _ : IsIso (dualFun.map φ.back).baseMap := isIso_dualBack_baseMap dualFun hcomp φ
  dsimp only [dualFunOp]
  rw [dualFunOp_pullbackLiftHom_eq dualFun hcomp hiso φ, IsIso.hom_inv_id_assoc]

@[simp] theorem dualFunOp_map_baseHom
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back)
    {X Y : DualDifferentialBundle C D} (φ : X ⟶ Y) :
    ((dualFunOp dualFun hcomp hiso).map φ).baseHom =
      eqToHom (dualFunOp_obj dualFun hcomp hiso X ▸ Functor.congr_obj hcomp X.toBundle) ≫
        φ.baseMap ≫
        eqToHom (dualFunOp_obj dualFun hcomp hiso Y ▸
          (Functor.congr_obj hcomp Y.toBundle).symm) := by
  let _ : IsIso (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back := hiso Y.toBundle φ.baseMap
  dsimp only [dualFunOp]
  rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.comp_baseHom,
    DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.pullbackLiftHom_baseHom,
    (dualFun.map φ.back).back_baseHom,
    inv_back_baseHom _ (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back
      (dualFun.map (Y.toBundle.pullbackMap φ.baseMap)).back_baseHom,
    DisplayDifferentialBundle.pullbackMap_baseHom,
    dualFun_map_baseMap hcomp (Y.toBundle.pullbackMap φ.baseMap),
    DisplayDifferentialBundle.pullbackMap_baseHom]
  exact eqToHom_id_chain φ.baseMap _ _ _ _ _

/-- `dualFunOp` commutes with the base forgetful functors. -/
theorem dualFunOp_comp_baseFunctor
    (dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D)
    (hcomp : dualFun ⋙ DualDifferentialBundle.baseFunctor C D =
      DisplayDifferentialBundle.baseFunctor C D)
    (hiso : ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back) :
    dualFunOp dualFun hcomp hiso ⋙ DisplayDifferentialBundle.baseFunctor C D =
      DualDifferentialBundle.baseFunctor C D :=
  CategoryTheory.Functor.ext (fun X ↦ (congrArg PreDifferentialBundle.base
      (congrArg DisplayDifferentialBundle.toPreDifferentialBundle
        (dualFunOp_obj dualFun hcomp hiso X))).trans (Functor.congr_obj hcomp X.toBundle))
    fun {X Y} φ ↦ by
      change ((dualFunOp dualFun hcomp hiso).map φ).baseHom = _
      exact dualFunOp_map_baseHom dualFun hcomp hiso φ

end DualDifferentialBundle

end FiberZeroObjectsAndDualHelpers

section ReverseTangentCategoryClass

/-- A *reverse tangent category* relative to a proper tangent display system `D` on `C`
equips `DisplayDifferentialBundle C D` with a base-preserving equivalence
`dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D` whose induced dual
functor `dualFunOp` is a vertical quasi-inverse ([ReverseTC24, Def. 23]). -/
class ReverseTangentCategory (C : Type u) [Category.{v} C] [TangentCategory C]
    (D : MorphismProperty C) [IsTangentDisplayClass D] [IsTangentDisplayClass.IsProper D] where
  /-- The dual bundle functor `DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D`. -/
  dualFun : DisplayDifferentialBundle C D ⥤ DualDifferentialBundle C D
  /-- Compatibility of `dualFun` with the base forgetful functors. -/
  dualFun_comp_baseFunctor :
    dualFun ⋙ DualDifferentialBundle.baseFunctor C D = DisplayDifferentialBundle.baseFunctor C D
  /-- `dualFun` sends Cartesian pullback morphisms to dual morphisms with invertible backward
  bundle components. -/
  isIso_dualFun_pullbackMap_back :
    ∀ (E : DisplayDifferentialBundle C D) {A : C} (f : A ⟶ E.base),
      IsIso (dualFun.map (E.pullbackMap f)).back
  /-- Unit natural isomorphism `𝟭 ≅ dualFun ⋙ dualFunOp`. -/
  unitIso :
    𝟭 (DisplayDifferentialBundle C D) ≅
      dualFun ⋙ DualDifferentialBundle.dualFunOp dualFun dualFun_comp_baseFunctor
        isIso_dualFun_pullbackMap_back
  /-- Counit natural isomorphism `dualFunOp ⋙ dualFun ≅ 𝟭`. -/
  counitIso :
    DualDifferentialBundle.dualFunOp dualFun dualFun_comp_baseFunctor
        isIso_dualFun_pullbackMap_back ⋙ dualFun ≅
      𝟭 (DualDifferentialBundle C D)
  /-- Verticality of `unitIso` over `C`. -/
  unitIso_hom_baseHom :
    ∀ E : DisplayDifferentialBundle C D,
      (unitIso.hom.app E).baseHom =
        eqToHom ((Functor.congr_obj (DualDifferentialBundle.dualFunOp_comp_baseFunctor dualFun
            dualFun_comp_baseFunctor isIso_dualFun_pullbackMap_back) (dualFun.obj E)).trans
          (Functor.congr_obj dualFun_comp_baseFunctor E)).symm
  /-- Verticality of `counitIso` over `C`. -/
  counitIso_hom_baseMap :
    ∀ X : DualDifferentialBundle C D,
      (counitIso.hom.app X).baseMap =
        eqToHom ((Functor.congr_obj dualFun_comp_baseFunctor _).trans
          (Functor.congr_obj (DualDifferentialBundle.dualFunOp_comp_baseFunctor dualFun
            dualFun_comp_baseFunctor isIso_dualFun_pullbackMap_back) X))

section CanonicalConsequences

variable (C : Type u) [Category.{v} C] [TangentCategory C]
variable (D : MorphismProperty C) [IsTangentDisplayClass D] [IsTangentDisplayClass.IsProper D]
variable [ReverseTangentCategory C D]

/-- The canonical *reverse tangent bundle functor* `C ⥤ DualDifferentialBundle C D` sending each
object `X` to the dual of `(T X, p_X, zero_X, ℓ_X)`. -/
@[expose] def reverseTangentBundleFunctor : C ⥤ DualDifferentialBundle C D :=
  tangentDisplayDifferentialBundleFunctor C D ⋙ ReverseTangentCategory.dualFun

/-- `reverseTangentBundleFunctor C D` is a section of `DualDifferentialBundle.baseFunctor C D`. -/
theorem reverseTangentBundleFunctor_comp_baseFunctor :
    reverseTangentBundleFunctor C D ⋙ DualDifferentialBundle.baseFunctor C D = 𝟭 C := by
  rw [reverseTangentBundleFunctor, Functor.assoc,
    ReverseTangentCategory.dualFun_comp_baseFunctor,
    tangentDisplayDifferentialBundleFunctor_comp_baseFunctor]

variable {C D}

private lemma unitIso_inv_baseHom (E : DisplayDifferentialBundle C D) :
    ((ReverseTangentCategory.unitIso (C := C) (D := D)).inv.app E).baseHom =
      eqToHom (((Functor.congr_obj (DualDifferentialBundle.dualFunOp_comp_baseFunctor
          ReverseTangentCategory.dualFun ReverseTangentCategory.dualFun_comp_baseFunctor
          ReverseTangentCategory.isIso_dualFun_pullbackMap_back)
          (ReverseTangentCategory.dualFun.obj E)).trans
        (Functor.congr_obj ReverseTangentCategory.dualFun_comp_baseFunctor E))) := by
  have hi := congrArg PreDifferentialBundle.Hom.baseHom
    ((ReverseTangentCategory.unitIso (C := C) (D := D)).hom_inv_id_app E)
  dsimp only [Functor.id_obj] at hi
  rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.id_baseHom,
    ReverseTangentCategory.unitIso_hom_baseHom E] at hi
  exact DualDifferentialBundle.eqToHom_cancel_left _ _ hi

omit [TangentCategory C] in
private lemma eqToHom4_id {A B C' D' : C} (h1 : A = B) (h2 : B = C') (h3 : C' = D')
    (h4 : D' = A) : eqToHom h1 ≫ (eqToHom h2 ≫ eqToHom h3) ≫ eqToHom h4 = 𝟙 A := by
  subst h1 h2 h3; simp

/-- In any reverse tangent category with `D.ContainsIdentities`, the dual of the trivial bundle
`trivialDisplayDifferentialBundle C D A` has an invertible bundle projection (so it is a fiber
zero object). -/
theorem isIso_dualFun_trivial_proj [D.ContainsIdentities] (A : C) :
    IsIso (ReverseTangentCategory.dualFun.obj (trivialDisplayDifferentialBundle C D A)).proj := by
  let Z := trivialDisplayDifferentialBundle C D A
  let dF := ReverseTangentCategory.dualFun (C := C) (D := D)
  let dOp := DualDifferentialBundle.dualFunOp dF ReverseTangentCategory.dualFun_comp_baseFunctor
    ReverseTangentCategory.isIso_dualFun_pullbackMap_back
  let W := dF.obj Z
  have h_vert_end : ∀ α : W ⟶ W, α.baseMap = 𝟙 W.base → α = 𝟙 W := by
    intro α hα
    let u := (ReverseTangentCategory.unitIso (C := C) (D := D)).hom.app Z
    let ui := (ReverseTangentCategory.unitIso (C := C) (D := D)).inv.app Z
    let β : Z ⟶ Z := u ≫ dOp.map α ≫ ui
    have hβ_base : β.baseHom = 𝟙 Z.base := by
      dsimp only [β, u, ui]
      rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.comp_baseHom,
        ReverseTangentCategory.unitIso_hom_baseHom Z, unitIso_inv_baseHom Z,
        DualDifferentialBundle.dualFunOp_map_baseHom, hα, Category.id_comp]
      exact eqToHom4_id _ _ _ _
    have hβ : β = 𝟙 Z :=
      (DisplayDifferentialBundle.hom_trivial_eq_zeroHom (E := Z) β hβ_base).trans
        (DisplayDifferentialBundle.hom_trivial_eq_zeroHom (E := Z) (𝟙 Z)
          (DisplayDifferentialBundle.id_baseHom Z)).symm
    have hui : ui ≫ u = 𝟙 (dOp.obj W) :=
      (ReverseTangentCategory.unitIso (C := C) (D := D)).inv_hom_id_app Z
    have hdOp : dOp.map α = 𝟙 (dOp.obj W) := by
      have h1 : (ui ≫ u) ≫ dOp.map α ≫ (ui ≫ u) = dOp.map α := by
        rw [hui]; exact (Category.id_comp _).trans (Category.comp_id _)
      have h2 : (ui ≫ u) ≫ dOp.map α ≫ (ui ≫ u) = ui ≫ β ≫ u := by
        simp only [β, Category.assoc]
      have h3 : ui ≫ β ≫ u = 𝟙 (dOp.obj W) := by
        rw [hβ]; exact (congrArg (ui ≫ ·) (Category.id_comp _)).trans hui
      exact h1.symm.trans (h2.trans h3)
    let c := (ReverseTangentCategory.counitIso (C := C) (D := D)).hom.app W
    let ci := (ReverseTangentCategory.counitIso (C := C) (D := D)).inv.app W
    have hci : ci ≫ c = 𝟙 W :=
      (ReverseTangentCategory.counitIso (C := C) (D := D)).inv_hom_id_app W
    have hn : dF.map (dOp.map α) ≫ c = c ≫ α :=
      (ReverseTangentCategory.counitIso (C := C) (D := D)).hom.naturality α
    have h1 : (ci ≫ c) ≫ α = α := by rw [hci]; exact Category.id_comp _
    have h2 : (ci ≫ c) ≫ α = ci ≫ dF.map (dOp.map α) ≫ c := by rw [Category.assoc, hn]
    have h3 : ci ≫ dF.map (dOp.map α) ≫ c = 𝟙 W := by
      rw [hdOp, dF.map_id]; exact (congrArg (ci ≫ ·) (Category.id_comp _)).trans hci
    exact h1.symm.trans (h2.trans h3)
  let α : W ⟶ W := DualDifferentialBundle.Hom.ofProjComm (𝟙 W.base)
    (W.toBundle.pbFst (𝟙 W.base) ≫ W.zero)
    (by rw [Category.assoc, W.toBundle.zero_proj, Category.comp_id])
    (by
      have hz := (zero.naturality W.zero).symm; dsimp at hz
      rw [T.map_comp, DisplayDifferentialBundle.pullbackLift_map_fst_assoc, Category.assoc, hz,
        ← W.toBundle.zero_liftMap])
  have hα_id : α = 𝟙 W := h_vert_end α rfl
  have hpb : W.toBundle.pbFst (𝟙 W.base) ≫ W.zero = W.toBundle.pbSnd (𝟙 W.base) := by
    have hsnd : (eqToHom (DualDifferentialBundle.pullback_eq
          (congrArg DualDifferentialBundle.Hom.baseMap hα_id)) ≫
        DualDifferentialBundle.Hom.back (𝟙 W)).f = W.toBundle.pbSnd (𝟙 W.base) := by
      rw [DisplayDifferentialBundle.comp_f, DualDifferentialBundle.id_back]
      exact (DualDifferentialBundle.eqToHom_pullback_snd
        (congrArg DualDifferentialBundle.Hom.baseMap hα_id) _).trans
        (DisplayDifferentialBundle.pullbackMap_f W.toBundle (𝟙 W.base))
    exact (congrArg PreDifferentialBundle.Hom.f
      (DualDifferentialBundle.back_comp_cancel hα_id)).trans hsnd
  have hiso_snd : IsIso (W.toBundle.pbSnd (𝟙 W.base)) := by
    rw [← DisplayDifferentialBundle.pullbackMap_f]
    exact (DisplayDifferentialBundle.totalFunctor C D).map_isIso
      (W.toBundle.pullbackMap (𝟙 W.base))
  have hproj_eq : W.toBundle.pbSnd (𝟙 W.base) ≫ W.proj = W.toBundle.pbFst (𝟙 W.base) :=
    (W.toBundle.isPullback_pb (𝟙 W.base)).w.symm.trans (Category.comp_id _)
  have hinv_eq : W.proj ≫ W.zero = 𝟙 W.total := by
    rw [← cancel_epi (W.toBundle.pbSnd (𝟙 W.base)), Category.comp_id, ← Category.assoc,
      hproj_eq, hpb]
  exact ⟨⟨W.zero, hinv_eq, W.toBundle.zero_proj⟩⟩

instance instIsIsoDualFunTrivialProj [D.ContainsIdentities] (A : C) :
    IsIso (ReverseTangentCategory.dualFun.obj (trivialDisplayDifferentialBundle C D A)).proj :=
  isIso_dualFun_trivial_proj A

/-- In any reverse tangent category with `D.ContainsIdentities`, `dualFun` sends every fiber zero
morphism `E.zeroHom` to the terminal projection into the invertible dual trivial bundle
(zero-preservation is forced, never an axiom). -/
theorem dualFun_map_zeroHom [D.ContainsIdentities] (E : DisplayDifferentialBundle C D) :
    (ReverseTangentCategory.dualFun.map E.zeroHom).back.f =
      (ReverseTangentCategory.dualFun.obj E).toBundle.pbFst
          (ReverseTangentCategory.dualFun.map E.zeroHom).baseMap ≫
        inv (ReverseTangentCategory.dualFun.obj
          (trivialDisplayDifferentialBundle C D E.base)).proj := by
  have h1 := congrArg (· ≫ inv (ReverseTangentCategory.dualFun.obj
      (trivialDisplayDifferentialBundle C D E.base)).proj)
    (ReverseTangentCategory.dualFun.map E.zeroHom).back_proj
  have h2 : ((ReverseTangentCategory.dualFun.map E.zeroHom).back.f ≫
      (ReverseTangentCategory.dualFun.obj
        (trivialDisplayDifferentialBundle C D E.base)).proj) ≫
        inv (ReverseTangentCategory.dualFun.obj
          (trivialDisplayDifferentialBundle C D E.base)).proj =
      (ReverseTangentCategory.dualFun.map E.zeroHom).back.f :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id _)).trans
      (Category.comp_id _))
  exact h2.symm.trans h1

end CanonicalConsequences

end ReverseTangentCategoryClass

section DiscreteReverseTangentCategory

private lemma eqToHom_unit_base {C : Type u} [Category.{v} C] {A A' B B' : C}
    (m : A ⟶ B) (eF : B = B') (eE : A = A') (h1 : A' = A) (h2 : B = B') :
    m ≫ eqToHom eF = eqToHom eE ≫ eqToHom h1 ≫ m ≫ eqToHom h2 := by
  subst eF eE; simp

private lemma eqToHom_counit_base {C : Type u} [Category.{v} C] {A A' B B' : C}
    (m : A ⟶ B) (h1 : A' = A) (h2 : B = B') (eY : B' = B) (eX : A' = A) :
    (eqToHom h1 ≫ m ≫ eqToHom h2) ≫ eqToHom eY = eqToHom eX ≫ m := by
  subst h1 h2; simp

private lemma baseHom_eqToHom {C : Type u} [Category.{v} C] [TangentCategory C]
    {D : MorphismProperty C}
    {E₁ E₂ : DisplayDifferentialBundle C D} (h : E₁ = E₂) (hb : E₁.base = E₂.base) :
    (eqToHom h).baseHom = eqToHom hb := by
  subst h; simp [DisplayDifferentialBundle.id_baseHom]

private lemma baseMap_eqToHom {C : Type u} [Category.{v} C] [TangentCategory C]
    {D : MorphismProperty C} [IsTangentDisplayClass D]
    {X₁ X₂ : DualDifferentialBundle C D} (h : X₁ = X₂) (hb : X₁.base = X₂.base) :
    (eqToHom h).baseMap = eqToHom hb := by
  subst h; simp [DualDifferentialBundle.id_baseMap]

/-- In the discrete tangent category `TangentCategory.discrete C`, the bundle projection of any
display differential bundle is an isomorphism. -/
theorem isIso_proj_of_discrete {C : Type u} [Category.{v} C] {D : MorphismProperty C}
    (E : @DisplayDifferentialBundle C _ (TangentCategory.discrete C) D) :
    IsIso (@PreDifferentialBundle.proj C _ (TangentCategory.discrete C)
      (@DisplayDifferentialBundle.toPreDifferentialBundle C _
        (TangentCategory.discrete C) D E)) := by
  let _ := TangentCategory.discrete C
  have hmono : Mono E.liftMap :=
    @Lift.isMono_lift_of_isNonSingular C _ (TangentCategory.discrete C) E.toLift E.isNonSingular
  have hl : E.liftMap = E.proj ≫ E.zero :=
    (E.proj_zero.trans (Category.comp_id (E.liftMap : E.total ⟶ E.total))).symm
  have hcancel : (E.proj ≫ E.zero) ≫ E.liftMap = 𝟙 E.total ≫ E.liftMap := by
    rw [hl, ← Category.assoc, Category.assoc E.proj, E.zero_proj,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨E.zero, (cancel_mono E.liftMap).mp hcancel, E.zero_proj⟩⟩

private lemma liftMap_eq_id_of_discrete {C : Type u} [Category.{v} C] {D : MorphismProperty C}
    (E : @DisplayDifferentialBundle C _ (TangentCategory.discrete C) D) :
    @PreDifferentialBundle.liftMap C _ (TangentCategory.discrete C)
        (@DisplayDifferentialBundle.toPreDifferentialBundle C _
          (TangentCategory.discrete C) D E) =
      𝟙 (@PreDifferentialBundle.total C _ (TangentCategory.discrete C)
        (@DisplayDifferentialBundle.toPreDifferentialBundle C _
          (TangentCategory.discrete C) D E)) := by
  let _ := TangentCategory.discrete C
  have : IsIso E.proj := isIso_proj_of_discrete E
  have hp : E.proj ≫ E.zero = E.liftMap :=
    E.proj_zero.trans (Category.comp_id (E.liftMap : E.total ⟶ E.total))
  have hz : E.zero = inv E.proj := by rw [← cancel_mono E.proj, E.zero_proj, IsIso.inv_hom_id]
  rw [← hp, hz, IsIso.hom_inv_id]

private def discreteDualFunMap {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E F : @DisplayDifferentialBundle C _ (TangentCategory.discrete C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C))}
    (φ : @DisplayDifferentialBundle.Hom C _ (TangentCategory.discrete C) _ E F) :
    @DualDifferentialBundle.Hom C _ (TangentCategory.discrete C) _
      (IsTangentDisplayClass.ofDiscrete C)
      (@DualDifferentialBundle.mk C _ (TangentCategory.discrete C) _ E)
      (@DualDifferentialBundle.mk C _ (TangentCategory.discrete C) _ F) :=
  let _ := TangentCategory.discrete C
  let _ := IsTangentDisplayClass.ofDiscrete C
  let _ : IsIso E.proj := isIso_proj_of_discrete E
  DualDifferentialBundle.Hom.ofProjComm φ.baseHom (F.pbFst φ.baseHom ≫ inv E.proj)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    (by
      have hpb1 : IsPullback (T.map (F.pbFst φ.baseHom)) (T.map (F.pbSnd φ.baseHom))
          (T.map φ.baseHom) (T.map F.proj) := F.preserves_pb φ.baseHom 1
      have hlpb : F.pullbackLift φ.baseHom = 𝟙 (F.pbObj φ.baseHom) := by
        apply hpb1.hom_ext
        · rw [DisplayDifferentialBundle.pullbackLift_map_fst]
          simp only [TangentCategory.discrete_T, TangentCategory.discrete_zero,
            NatTrans.id_app, Functor.id_map, Functor.id_obj, Category.id_comp, Category.comp_id]
        · rw [DisplayDifferentialBundle.pullbackLift_map_snd, liftMap_eq_id_of_discrete F]
          simp only [TangentCategory.discrete_T, Functor.id_map, Category.id_comp, Category.comp_id]
      change F.pullbackLift φ.baseHom ≫ (F.pbFst φ.baseHom ≫ inv E.proj) =
        (F.pbFst φ.baseHom ≫ inv E.proj) ≫ E.liftMap
      rw [hlpb, liftMap_eq_id_of_discrete E, Category.id_comp, Category.comp_id])

private def discreteDualFun (C : Type u) [Category.{v} C] [HasPullbacks C] :
    @Functor
      (@DisplayDifferentialBundle C _ (TangentCategory.discrete C)
        (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C)))
      (@DisplayDifferentialBundle.instCategory C _ (TangentCategory.discrete C) _)
      (@DualDifferentialBundle C _ (TangentCategory.discrete C)
        (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C)))
      (@DualDifferentialBundle.instCategory C _ (TangentCategory.discrete C) _
        (IsTangentDisplayClass.ofDiscrete C)) :=
  let _ := TangentCategory.discrete C
  let _ := IsTangentDisplayClass.ofDiscrete C
  { obj := fun E ↦ ⟨E⟩
    map := fun φ ↦ discreteDualFunMap φ
    map_id := fun E ↦ by
      have hbase : (discreteDualFunMap (𝟙 E)).baseMap =
          DualDifferentialBundle.Hom.baseMap (𝟙 (⟨E⟩ : DualDifferentialBundle C _)) :=
        DisplayDifferentialBundle.id_baseHom E
      apply DualDifferentialBundle.Hom.ext hbase
      apply DisplayDifferentialBundle.hom_ext
      let _ : IsIso E.proj := isIso_proj_of_discrete E
      rw [← cancel_mono E.proj, DisplayDifferentialBundle.comp_f, Category.assoc,
        (discreteDualFunMap (𝟙 E)).back_proj,
        DualDifferentialBundle.Hom.back_proj (𝟙 (⟨E⟩ : DualDifferentialBundle C _))]
      exact DualDifferentialBundle.eqToHom_pullback_fst hbase.symm _
    map_comp := fun {E F G} φ ψ ↦ by
      let φ' : (⟨E⟩ : DualDifferentialBundle C _) ⟶ ⟨F⟩ := discreteDualFunMap φ
      let ψ' : (⟨F⟩ : DualDifferentialBundle C _) ⟶ ⟨G⟩ := discreteDualFunMap ψ
      have hbase : (discreteDualFunMap (φ ≫ ψ)).baseMap = (φ' ≫ ψ').baseMap :=
        DisplayDifferentialBundle.comp_baseHom φ ψ
      apply DualDifferentialBundle.Hom.ext hbase
      apply DisplayDifferentialBundle.hom_ext
      let _ : IsIso E.proj := isIso_proj_of_discrete E
      rw [← cancel_mono E.proj, DisplayDifferentialBundle.comp_f, Category.assoc,
        (discreteDualFunMap (φ ≫ ψ)).back_proj, (φ' ≫ ψ').back_proj]
      exact DualDifferentialBundle.eqToHom_pullback_fst hbase.symm _ }

/-- Every discrete tangent category on a category with pullbacks is canonically a reverse
tangent category with respect to tangent submersions (= all morphisms). -/
@[instance_reducible]
def ReverseTangentCategory.discrete (C : Type u) [Category.{v} C] [HasPullbacks C] :
    @ReverseTangentCategory C _ (TangentCategory.discrete C)
      (@IsTangentSubmersion.morphismProperty C _ (TangentCategory.discrete C))
      (IsTangentDisplayClass.ofDiscrete C) (IsTangentDisplayClass.isProper_ofDiscrete C) :=
  let _ := TangentCategory.discrete C
  let _ := IsTangentDisplayClass.ofDiscrete C
  let _ := IsTangentDisplayClass.isProper_ofDiscrete C
  have hcomp : discreteDualFun C ⋙ DualDifferentialBundle.baseFunctor C _ =
      DisplayDifferentialBundle.baseFunctor C _ :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {E F} φ ↦ by
      change ((discreteDualFun C).map φ).baseMap =
        eqToHom (rfl : E.base = E.base) ≫ φ.baseHom ≫ eqToHom (rfl : F.base = F.base)
      have hmap : ((discreteDualFun C).map φ).baseMap = φ.baseHom := rfl
      rw [hmap, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hiso : ∀ (E : DisplayDifferentialBundle C _) {A : C} (f : A ⟶ E.base),
      IsIso ((discreteDualFun C).map (E.pullbackMap f)).back := fun E A f ↦ by
    let _ : IsIso (E.pullback f).proj := isIso_proj_of_discrete _
    have hpb_iso : IsIso (E.pbFst (E.pullbackMap f).baseHom) := by
      rw [← DisplayDifferentialBundle.pullback_proj]
      exact isIso_proj_of_discrete _
    have hiso_f : IsIso ((discreteDualFun C).map (E.pullbackMap f)).back.f := by
      change IsIso (E.pbFst (E.pullbackMap f).baseHom ≫ inv (E.pullback f).proj)
      exact IsIso.comp_isIso
    have : IsIso ((DisplayDifferentialBundle.totalFunctor C _).map
        ((discreteDualFun C).map (E.pullbackMap f)).back) := hiso_f
    exact isIso_of_reflects_iso _ (DisplayDifferentialBundle.totalFunctor C _)
  let dOp := DualDifferentialBundle.dualFunOp (discreteDualFun C) hcomp hiso
  have hUnitObj : ∀ E, (discreteDualFun C ⋙ dOp).obj E = E := fun _ ↦ rfl
  have hCounitObj : ∀ X, (dOp ⋙ discreteDualFun C).obj X = X :=
    fun X ↦ DualDifferentialBundle.ext rfl
  { dualFun := discreteDualFun C
    dualFun_comp_baseFunctor := hcomp
    isIso_dualFun_pullbackMap_back := hiso
    unitIso := NatIso.ofComponents (fun E ↦ eqToIso (hUnitObj E).symm) fun {E F} φ ↦ by
      change φ ≫ eqToHom (hUnitObj F).symm =
        eqToHom (hUnitObj E).symm ≫ (discreteDualFun C ⋙ dOp).map φ
      apply DisplayDifferentialBundle.hom_ext
      let _ : IsIso ((discreteDualFun C ⋙ dOp).obj F).proj := isIso_proj_of_discrete _
      rw [← cancel_mono ((discreteDualFun C ⋙ dOp).obj F).proj,
        (φ ≫ eqToHom (hUnitObj F).symm).proj_comm,
        (eqToHom (hUnitObj E).symm ≫ (discreteDualFun C ⋙ dOp).map φ).proj_comm]
      congr 1
      dsimp only [Functor.id_map, Functor.comp_map]
      rw [DisplayDifferentialBundle.comp_baseHom, DisplayDifferentialBundle.comp_baseHom,
        baseHom_eqToHom (hUnitObj F).symm rfl, baseHom_eqToHom (hUnitObj E).symm rfl,
        DualDifferentialBundle.dualFunOp_map_baseHom]
      have hm : ((discreteDualFun C).map φ).baseMap = φ.baseHom := rfl
      rw [hm]
      exact eqToHom_unit_base φ.baseHom _ _ _ _
    counitIso := NatIso.ofComponents (fun X ↦ eqToIso (hCounitObj X)) fun {X Y} φ ↦ by
      change (dOp ⋙ discreteDualFun C).map φ ≫ eqToHom (hCounitObj Y) =
        eqToHom (hCounitObj X) ≫ φ
      have hbase : ((dOp ⋙ discreteDualFun C).map φ ≫ eqToHom (hCounitObj Y)).baseMap =
          (eqToHom (hCounitObj X) ≫ φ).baseMap := by
        rw [DualDifferentialBundle.comp_baseMap, DualDifferentialBundle.comp_baseMap]
        change ((discreteDualFun C).map (dOp.map φ)).baseMap ≫ (eqToHom (hCounitObj Y)).baseMap =
          (eqToHom (hCounitObj X)).baseMap ≫ φ.baseMap
        rw [baseMap_eqToHom (hCounitObj Y) (congrArg DualDifferentialBundle.base (hCounitObj Y)),
          baseMap_eqToHom (hCounitObj X) (congrArg DualDifferentialBundle.base (hCounitObj X))]
        have hm : ((discreteDualFun C).map (dOp.map φ)).baseMap = (dOp.map φ).baseHom := rfl
        rw [hm, DualDifferentialBundle.dualFunOp_map_baseHom]
        exact eqToHom_counit_base φ.baseMap _ _ _ _
      apply DualDifferentialBundle.Hom.ext hbase
      apply DisplayDifferentialBundle.hom_ext
      let _ : IsIso ((dOp ⋙ discreteDualFun C).obj X).proj := isIso_proj_of_discrete _
      rw [← cancel_mono ((dOp ⋙ discreteDualFun C).obj X).proj]
      have hL : (eqToHom (DualDifferentialBundle.pullback_eq hbase).symm ≫
          ((dOp ⋙ discreteDualFun C).map φ ≫ eqToHom (hCounitObj Y)).back).f ≫
            ((dOp ⋙ discreteDualFun C).obj X).proj =
          Y.toBundle.pbFst (eqToHom (hCounitObj X) ≫ φ).baseMap := by
        rw [DisplayDifferentialBundle.comp_f, Category.assoc,
          ((dOp ⋙ discreteDualFun C).map φ ≫ eqToHom (hCounitObj Y)).back_proj]
        exact DualDifferentialBundle.eqToHom_pullback_fst hbase.symm _
      have hR : (eqToHom (hCounitObj X) ≫ φ).back.f ≫
            ((dOp ⋙ discreteDualFun C).obj X).proj =
          Y.toBundle.pbFst (eqToHom (hCounitObj X) ≫ φ).baseMap :=
        (eqToHom (hCounitObj X) ≫ φ).back_proj
      exact hL.trans hR.symm
    unitIso_hom_baseHom := fun E ↦ baseHom_eqToHom (hUnitObj E).symm rfl
    counitIso_hom_baseMap := fun X ↦
      baseMap_eqToHom (hCounitObj X) (congrArg DualDifferentialBundle.base (hCounitObj X)) }

end DiscreteReverseTangentCategory

end

end PaperLib.CategoryTheory.TangentCategory
