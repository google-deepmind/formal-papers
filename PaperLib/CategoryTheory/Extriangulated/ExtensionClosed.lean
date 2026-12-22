module

public import PaperLib.CategoryTheory.Extriangulated.Defs
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

import Mathlib.Data.ZMod.Basic

/-!
# Extension-Closed Subcategories of Extriangulated Categories

This module develops extension-closed full subcategories of an extriangulated category `(C, S)`:

1. **Extension-closed object properties**: `IsExtensionClosed S P` asserts that whenever a
   three-term sequence `T : ThreeTermSeq C A C₀` realizes an $\mathbb{E}$-extension `δ` with
   `P A` and `P C₀`, one also has `P T.mid`. Ambient `⊤`, the zero-object property `IsZero`, and
   binary intersections `P ⊓ Q` are extension-closed, and extension closure passes to opposite
   structures (`isExtensionClosed_op_iff`). Any extension-closed subcategory is automatically
   closed under binary biproducts (`prop_biprod_of_isExtensionClosed`), binary products and
   coproducts (`IsExtensionClosed.isClosedUnderBinaryProducts`,
   `IsExtensionClosed.isClosedUnderBinaryCoproducts`), and—whenever `[P.ContainsZero]` holds—under
   isomorphisms (`IsExtensionClosed.isClosedUnderIsomorphisms`).
2. **Restricted extriangulated structure**: Whenever `S.IsExtensionClosed P` holds,
   `P.FullSubcategory` admits binary biproducts (`hasBinaryBiproducts_fullSubcategory`) compatible
   with those of `C` via `fullSubcatBiprodIso`. When `[P.ContainsZero]` also holds,
   `P.FullSubcategory` inherits a canonical restricted extriangulated structure
   `S.restrictToExtensionClosed P` (or `S.restrictToExtensionClosedOfBiproducts P` relative to any
   pre-existing `HasBinaryBiproducts P.FullSubcategory` instance) with extension bifunctor
   `restrictExt S.E P`.

## Main declarations

- `CategoryTheory.ExtriangulatedStructure.IsExtensionClosed`,
  `CategoryTheory.ExtriangulatedStructure.prop_mid_of_realizes`,
  `CategoryTheory.ExtriangulatedStructure.prop_mid_of_isConflation`,
  `CategoryTheory.ExtriangulatedStructure.isExtensionClosed_op_iff`,
  `CategoryTheory.ExtriangulatedStructure.prop_biprod_of_isExtensionClosed`,
  `CategoryTheory.ExtriangulatedStructure.IsExtensionClosed.isClosedUnderBinaryProducts`,
  `CategoryTheory.ExtriangulatedStructure.IsExtensionClosed.isClosedUnderBinaryCoproducts`,
  `CategoryTheory.ExtriangulatedStructure.IsExtensionClosed.isClosedUnderIsomorphisms`.
- `CategoryTheory.ExtriangulatedStructure.hasBinaryBiproducts_fullSubcategory`,
  `CategoryTheory.ExtriangulatedStructure.fullSubcatBiprodIso`,
  `CategoryTheory.ExtriangulatedStructure.fullSubcatBiprodMap_comm`.
- `CategoryTheory.ExtriangulatedStructure.restrictExt`,
  `CategoryTheory.ExtriangulatedStructure.restrictToExtensionClosedOfBiproducts`,
  `CategoryTheory.ExtriangulatedStructure.restrictToExtensionClosed`,
  `CategoryTheory.ExtriangulatedStructure.restrictToExtensionClosed_realizes_iff`,
  `CategoryTheory.ExtriangulatedStructure.restrictToExtensionClosed_isConflation_iff`,
  `CategoryTheory.ExtriangulatedStructure.isInflation_ι_of_restrictToExtensionClosed`,
  `CategoryTheory.ExtriangulatedStructure.isDeflation_ι_of_restrictToExtensionClosed`,
  `CategoryTheory.ExtriangulatedStructure.restrictToExtensionClosed_isLinear`,
  `CategoryTheory.ExtriangulatedStructure.exists_nontrivial_restrictToExtensionClosed`.

## References

* Jing He, Chenbei Xie, Panyue Zhou, *Homotopy cartesian squares in extriangulated categories*,
  arXiv:2206.11429 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.ExtriangulatedStructure

open CategoryTheory.Limits ZeroObject

universe w v u

section ExtensionClosed

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An object property `P : ObjectProperty C` is **extension-closed** in an extriangulated
category `(C, S)` if whenever `T : ThreeTermSeq C A C₀` realizes some `δ ∈ S.E(C₀, A)` with
`P A` and `P C₀`, one also has `P T.mid`. -/
class IsExtensionClosed (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) : Prop where
  /-- Closure under middle terms of realized three-term sequences. -/
  prop_mid_of_realizes :
    ∀ {A C₀ : C} {δ : (S.E.obj (Opposite.op C₀)).obj A} {T : ThreeTermSeq C A C₀},
      S.Realizes δ T → P A → P C₀ → P T.mid

/-- Middle-term closure for `IsExtensionClosed`. -/
theorem prop_mid_of_realizes (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
    [S.IsExtensionClosed P] {A C₀ : C} {δ : (S.E.obj (Opposite.op C₀)).obj A}
    {T : ThreeTermSeq C A C₀} (h : S.Realizes δ T) (hA : P A) (hC₀ : P C₀) : P T.mid :=
  IsExtensionClosed.prop_mid_of_realizes h hA hC₀

/-- Middle-term closure under $\mathbb{E}$-conflations for `IsExtensionClosed`. -/
theorem prop_mid_of_isConflation (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
    [S.IsExtensionClosed P] {A B C₀ : C} {x : A ⟶ B} {y : B ⟶ C₀}
    (h : S.IsConflation x y) (hA : P A) (hC₀ : P C₀) : P B := by
  obtain ⟨_, hδ⟩ := h
  exact S.prop_mid_of_realizes P hδ hA hC₀

/-- Constructor for `IsExtensionClosed` from closure under $\mathbb{E}$-conflations. -/
theorem IsExtensionClosed.of_isConflation {S : ExtriangulatedStructure.{w} C}
    {P : ObjectProperty C}
    (h : ∀ {A B C₀ : C} {x : A ⟶ B} {y : B ⟶ C₀}, S.IsConflation x y → P A → P C₀ → P B) :
    S.IsExtensionClosed P where
  prop_mid_of_realizes hδ hA hC₀ := h hδ.isConflation hA hC₀

/-- Any three-term sequence realizing `0` is middle-term equivalent to the split sequence. -/
theorem rel_split_of_realizes_zero (S : ExtriangulatedStructure.{w} C) {A C₀ : C}
    {T : ThreeTermSeq C A C₀} (h : S.Realizes (0 : (S.E.obj (Opposite.op C₀)).obj A) T) :
    T.Rel (ThreeTermSeq.split A C₀) :=
  (ThreeTermSeqClass.mk_eq_mk_iff T (ThreeTermSeq.split A C₀)).mp
    (h.symm.trans (S.split_realizes A C₀))

/-- The ambient category `⊤ : ObjectProperty C` is extension-closed. -/
instance instIsExtensionClosedTop (S : ExtriangulatedStructure.{w} C) :
    S.IsExtensionClosed (⊤ : ObjectProperty C) where
  prop_mid_of_realizes _ _ _ := trivial

/-- The zero-object property `IsZero : ObjectProperty C` is extension-closed in any extriangulated
category `(C, S)`. -/
instance instIsExtensionClosedIsZero (S : ExtriangulatedStructure.{w} C) :
    S.IsExtensionClosed (IsZero (C := C)) where
  prop_mid_of_realizes {A C₀ δ T} h hA hC₀ := by
    have hδ : δ = 0 := by
      have hid : (𝟙 C₀ : C₀ ⟶ C₀) = 0 := hC₀.eq_of_src _ _
      rw [← extPullback_id S.E δ, hid, extPullback_zero]
    rw [hδ] at h
    obtain ⟨e, _, _⟩ := S.rel_split_of_realizes_zero h
    have hprod : IsZero (A ⊞ C₀) := by
      rw [IsZero.iff_id_eq_zero]
      apply biprod.hom_ext'
      · rw [Category.comp_id, Limits.comp_zero]; exact hA.eq_of_src _ _
      · rw [Category.comp_id, Limits.comp_zero]; exact hC₀.eq_of_src _ _
    exact hprod.of_iso e

/-- Binary intersections of extension-closed subcategories are extension-closed. -/
instance instIsExtensionClosedInf (S : ExtriangulatedStructure.{w} C)
    (P Q : ObjectProperty C) [S.IsExtensionClosed P] [S.IsExtensionClosed Q] :
    S.IsExtensionClosed (P ⊓ Q) where
  prop_mid_of_realizes h hA hC₀ :=
    ⟨S.prop_mid_of_realizes P h hA.1 hC₀.1, S.prop_mid_of_realizes Q h hA.2 hC₀.2⟩

/-- Extension closure for `P.op` in `S.op` is equivalent to extension closure for `P` in `S`. -/
theorem isExtensionClosed_op_iff (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) :
    S.op.IsExtensionClosed P.op ↔ S.IsExtensionClosed P := by
  refine ⟨fun _ ↦ ⟨fun {A C₀ δ T} h hA hC₀ ↦ ?_⟩, fun _ ↦ ⟨fun {A C₀ δ T} h hA hC₀ ↦ ?_⟩⟩
  · have hop : S.op.Realizes (C₀ := Opposite.op A) (A := Opposite.op C₀) δ T.op :=
      (S.op_realizes_op_iff δ T).mpr h
    exact S.op.prop_mid_of_realizes P.op hop hC₀ hA
  · rw [S.op_realizes_iff] at h
    exact S.prop_mid_of_realizes P h hC₀ hA

/-- Any extension-closed subcategory `P` is closed under binary biproducts `X ⊞ Y`. -/
theorem prop_biprod_of_isExtensionClosed (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [S.IsExtensionClosed P] {X Y : C} (hX : P X) (hY : P Y) :
    P (X ⊞ Y) :=
  S.prop_mid_of_realizes P (S.split_realizes X Y) hX hY

/-- Any extension-closed subcategory `P` is closed under binary products. -/
theorem IsExtensionClosed.isClosedUnderBinaryProducts (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [S.IsExtensionClosed P] : P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro B ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    have hX : P X := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hY : P Y := p.prop_diag_obj ⟨WalkingPair.right⟩
    let c : Cone p.diag :=
      { pt := X ⊞ Y
        π :=
          { app := fun j ↦ match j with
              | ⟨WalkingPair.left⟩ => biprod.fst
              | ⟨WalkingPair.right⟩ => biprod.snd
            naturality := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨⟨rfl⟩⟩ <;> simp } }
    let e : X ⊞ Y ≅ B :=
      { hom := p.isLimit.lift c
        inv := biprod.lift (p.π.app ⟨WalkingPair.left⟩) (p.π.app ⟨WalkingPair.right⟩)
        hom_inv_id := by
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst, Category.id_comp]
            simpa [c] using p.isLimit.fac c ⟨WalkingPair.left⟩
          · simp only [Category.assoc, biprod.lift_snd, Category.id_comp]
            simpa [c] using p.isLimit.fac c ⟨WalkingPair.right⟩
        inv_hom_id := p.isLimit.hom_ext fun j ↦ by
          rcases j with ⟨_ | _⟩
          · rw [Category.assoc, p.isLimit.fac c ⟨WalkingPair.left⟩]; simp [X, Y, c]
          · rw [Category.assoc, p.isLimit.fac c ⟨WalkingPair.right⟩]; simp [X, Y, c] }
    have hrel : (ThreeTermSeq.split X Y).Rel ⟨B, biprod.inl ≫ e.hom, e.inv ≫ biprod.snd⟩ :=
      ⟨e, rfl, by simp⟩
    exact S.prop_mid_of_realizes P (S.realizes_of_rel (S.split_realizes X Y) hrel) hX hY

/-- Any extension-closed subcategory `P` is closed under binary coproducts. -/
theorem IsExtensionClosed.isClosedUnderBinaryCoproducts (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [S.IsExtensionClosed P] : P.IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro B ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    have hX : P X := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hY : P Y := p.prop_diag_obj ⟨WalkingPair.right⟩
    let c : Cocone p.diag :=
      { pt := X ⊞ Y
        ι :=
          { app := fun j ↦ match j with
              | ⟨WalkingPair.left⟩ => biprod.inl
              | ⟨WalkingPair.right⟩ => biprod.inr
            naturality := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨⟨rfl⟩⟩ <;> simp } }
    let e : X ⊞ Y ≅ B :=
      { hom := biprod.desc (p.ι.app ⟨WalkingPair.left⟩) (p.ι.app ⟨WalkingPair.right⟩)
        inv := p.isColimit.desc c
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp only [biprod.inl_desc_assoc, Category.comp_id]
            simpa [c] using p.isColimit.fac c ⟨WalkingPair.left⟩
          · simp only [biprod.inr_desc_assoc, Category.comp_id]
            simpa [c] using p.isColimit.fac c ⟨WalkingPair.right⟩
        inv_hom_id := p.isColimit.hom_ext fun j ↦ by
          rcases j with ⟨_ | _⟩
          · rw [← Category.assoc, p.isColimit.fac c ⟨WalkingPair.left⟩]; simp [X, Y, c]
          · rw [← Category.assoc, p.isColimit.fac c ⟨WalkingPair.right⟩]; simp [X, Y, c] }
    have hrel : (ThreeTermSeq.split X Y).Rel ⟨B, biprod.inl ≫ e.hom, e.inv ≫ biprod.snd⟩ :=
      ⟨e, rfl, by simp⟩
    exact S.prop_mid_of_realizes P (S.realizes_of_rel (S.split_realizes X Y) hrel) hX hY

/-- Any extension-closed subcategory `P` containing a zero object is closed under isomorphisms. -/
theorem IsExtensionClosed.isClosedUnderIsomorphisms (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [P.ContainsZero] [S.IsExtensionClosed P] :
    P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    let b : X ⊞ Z ≅ Y :=
      { hom := biprod.fst ≫ e.hom
        inv := e.inv ≫ biprod.inl
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · exact hZ.eq_of_src _ _
        inv_hom_id := by simp }
    have hrel : (ThreeTermSeq.split X Z).Rel ⟨Y, e.hom, 0⟩ :=
      ⟨b, by simp [b], hZ.eq_of_tgt _ _⟩
    exact S.prop_mid_of_realizes P (S.realizes_of_rel (S.split_realizes X Z) hrel) hX hPZ

/-- Binary biproduct structure on `P.FullSubcategory` for any extension-closed object property `P`
in `(C, S)`. -/
theorem hasBinaryBiproducts_fullSubcategory (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [S.IsExtensionClosed P] :
    HasBinaryBiproducts P.FullSubcategory :=
  ⟨fun X Y ↦ ⟨⟨{
    bicone :=
      { pt := ⟨X.obj ⊞ Y.obj, S.prop_biprod_of_isExtensionClosed P X.property Y.property⟩
        fst := ObjectProperty.homMk biprod.fst
        snd := ObjectProperty.homMk biprod.snd
        inl := ObjectProperty.homMk biprod.inl
        inr := ObjectProperty.homMk biprod.inr
        inl_fst := P.hom_ext biprod.inl_fst
        inl_snd := P.hom_ext biprod.inl_snd
        inr_fst := P.hom_ext biprod.inr_fst
        inr_snd := P.hom_ext biprod.inr_snd }
    isBilimit := isBinaryBilimitOfTotal _ (P.hom_ext biprod.total) }⟩⟩⟩

end ExtensionClosed

section FullSubcatBiprod

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- Canonical isomorphism `(X ⊞ Y).obj ≅ X.obj ⊞ Y.obj` in `C` for objects `X, Y` of
`P.FullSubcategory`. -/
noncomputable def fullSubcatBiprodIso {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    (X ⊞ Y).obj ≅ X.obj ⊞ Y.obj where
  hom := biprod.lift (biprod.fst : X ⊞ Y ⟶ X).hom (biprod.snd : X ⊞ Y ⟶ Y).hom
  inv := biprod.desc (biprod.inl : X ⟶ X ⊞ Y).hom (biprod.inr : Y ⟶ X ⊞ Y).hom
  hom_inv_id := by
    have htot := congrArg P.ι.map (biprod.total (X := X) (Y := Y))
    simp only [Functor.map_add, Functor.map_comp, Functor.map_id] at htot
    change (biprod.fst : X ⊞ Y ⟶ X).hom ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
      (biprod.snd : X ⊞ Y ⟶ Y).hom ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom = 𝟙 (X ⊞ Y).obj at htot
    simp [htot]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · have h := congrArg P.ι.map (biprod.inl_fst (X := X) (Y := Y))
      simp only [Functor.map_comp, Functor.map_id] at h
      simpa [ObjectProperty.ι_map] using h
    · have h := congrArg P.ι.map (biprod.inl_snd (X := X) (Y := Y))
      simp only [Functor.map_comp, Functor.map_zero] at h
      simpa [ObjectProperty.ι_map] using h
    · have h := congrArg P.ι.map (biprod.inr_fst (X := X) (Y := Y))
      simp only [Functor.map_comp, Functor.map_zero] at h
      simpa [ObjectProperty.ι_map] using h
    · have h := congrArg P.ι.map (biprod.inr_snd (X := X) (Y := Y))
      simp only [Functor.map_comp, Functor.map_id] at h
      simpa [ObjectProperty.ι_map] using h

@[reassoc (attr := simp)]
lemma fullSubcatBiprodIso_hom_fst {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    (fullSubcatBiprodIso X Y).hom ≫ biprod.fst = (biprod.fst : X ⊞ Y ⟶ X).hom := by
  simp [fullSubcatBiprodIso]

@[reassoc (attr := simp)]
lemma fullSubcatBiprodIso_hom_snd {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    (fullSubcatBiprodIso X Y).hom ≫ biprod.snd = (biprod.snd : X ⊞ Y ⟶ Y).hom := by
  simp [fullSubcatBiprodIso]

@[reassoc (attr := simp)]
lemma inl_fullSubcatBiprodIso_inv {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    biprod.inl ≫ (fullSubcatBiprodIso X Y).inv = (biprod.inl : X ⟶ X ⊞ Y).hom := by
  simp [fullSubcatBiprodIso]

@[reassoc (attr := simp)]
lemma inr_fullSubcatBiprodIso_inv {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    biprod.inr ≫ (fullSubcatBiprodIso X Y).inv = (biprod.inr : Y ⟶ X ⊞ Y).hom := by
  simp [fullSubcatBiprodIso]

@[reassoc (attr := simp)]
lemma fullSubcatBiprodIso_inv_fst {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    (fullSubcatBiprodIso X Y).inv ≫ (biprod.fst : X ⊞ Y ⟶ X).hom = biprod.fst := by
  rw [← fullSubcatBiprodIso_hom_fst X Y, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
lemma fullSubcatBiprodIso_inv_snd {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] (X Y : P.FullSubcategory) :
    (fullSubcatBiprodIso X Y).inv ≫ (biprod.snd : X ⊞ Y ⟶ Y).hom = biprod.snd := by
  rw [← fullSubcatBiprodIso_hom_snd X Y, Iso.inv_hom_id_assoc]

/-- Naturality of `fullSubcatBiprodIso` with respect to `biprod.map`. -/
lemma fullSubcatBiprodMap_comm {P : ObjectProperty C}
    [HasBinaryBiproducts P.FullSubcategory] {A B A' B' : P.FullSubcategory}
    (x : A ⟶ B) (x' : A' ⟶ B') :
    biprod.map x.hom x'.hom ≫ (fullSubcatBiprodIso B B').inv =
      (fullSubcatBiprodIso A A').inv ≫ (biprod.map x x').hom := by
  rw [← cancel_mono (fullSubcatBiprodIso B B').hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply biprod.hom_ext <;> apply biprod.hom_ext'
  · rw [Category.assoc, Category.assoc, fullSubcatBiprodIso_hom_fst,
      inl_fullSubcatBiprodIso_inv_assoc, biprod.inl_map_assoc, biprod.inl_fst, Category.comp_id]
    have h := congrArg P.ι.map (biprod.inl_map_assoc x x' biprod.fst)
    simp only [Functor.map_comp, biprod.inl_fst, Category.comp_id] at h
    simpa [ObjectProperty.ι_map] using h.symm
  · rw [Category.assoc, Category.assoc, fullSubcatBiprodIso_hom_fst,
      inr_fullSubcatBiprodIso_inv_assoc, biprod.inr_map_assoc, biprod.inr_fst, Limits.comp_zero]
    have h := congrArg P.ι.map (biprod.inr_map_assoc x x' biprod.fst)
    simp only [Functor.map_comp, biprod.inr_fst, Limits.comp_zero, Functor.map_zero] at h
    simpa [ObjectProperty.ι_map] using h.symm
  · rw [Category.assoc, Category.assoc, fullSubcatBiprodIso_hom_snd,
      inl_fullSubcatBiprodIso_inv_assoc, biprod.inl_map_assoc, biprod.inl_snd, Limits.comp_zero]
    have h := congrArg P.ι.map (biprod.inl_map_assoc x x' biprod.snd)
    simp only [Functor.map_comp, biprod.inl_snd, Limits.comp_zero, Functor.map_zero] at h
    simpa [ObjectProperty.ι_map] using h.symm
  · rw [Category.assoc, Category.assoc, fullSubcatBiprodIso_hom_snd,
      inr_fullSubcatBiprodIso_inv_assoc, biprod.inr_map_assoc, biprod.inr_snd, Category.comp_id]
    have h := congrArg P.ι.map (biprod.inr_map_assoc x x' biprod.snd)
    simp only [Functor.map_comp, biprod.inr_snd, Category.comp_id] at h
    simpa [ObjectProperty.ι_map] using h.symm

end FullSubcatBiprod

section RestrictExtensionClosed

variable {C : Type u} [Category.{v} C]

/-- Restriction of an extension bifunctor `E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}` to the full
subcategory `P.FullSubcategory`. -/
@[expose] def restrictExt (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (P : ObjectProperty C) :
    P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory ⥤ AddCommGrpCat.{w} where
  obj Z :=
    { obj := fun A ↦ (E.obj (Opposite.op Z.unop.obj)).obj A.obj
      map := fun a ↦ (E.obj (Opposite.op Z.unop.obj)).map a.hom
      map_id := fun _ ↦ by simp
      map_comp := fun _ _ ↦ by simp }
  map c :=
    { app := fun A ↦ (E.map c.unop.hom.op).app A.obj
      naturality := fun {_ _} a ↦ (E.map c.unop.hom.op).naturality a.hom }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

lemma restrictExt_obj_obj (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (P : ObjectProperty C)
    (Z : P.FullSubcategoryᵒᵖ) (A : P.FullSubcategory) :
    ((restrictExt E P).obj Z).obj A = (E.obj (Opposite.op Z.unop.obj)).obj A.obj := rfl

@[simp, grind =]
lemma restrictExt_pushforward_apply (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (P : ObjectProperty C)
    {Z A A' : P.FullSubcategory} (a : A ⟶ A')
    (δ : ((restrictExt E P).obj (Opposite.op Z)).obj A) :
    extPushforward (restrictExt E P) a δ = extPushforward E a.hom δ := rfl

@[simp, grind =]
lemma restrictExt_pullback_apply (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (P : ObjectProperty C)
    {Z Z' A : P.FullSubcategory} (c : Z' ⟶ Z)
    (δ : ((restrictExt E P).obj (Opposite.op Z)).obj A) :
    extPullback (restrictExt E P) c δ = extPullback E c.hom δ := rfl

lemma restrictExt_isExtMorphism_iff (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}) (P : ObjectProperty C)
    {Z A Z' A' : P.FullSubcategory}
    (δ : ((restrictExt E P).obj (Opposite.op Z)).obj A)
    (δ' : ((restrictExt E P).obj (Opposite.op Z')).obj A')
    (a : A ⟶ A') (c : Z ⟶ Z') :
    CategoryTheory.IsExtMorphism (restrictExt E P) δ δ' a c ↔
      CategoryTheory.IsExtMorphism E δ δ' a.hom c.hom := Iff.rfl

/-- Contravariant additivity instance for the restricted extension bifunctor `restrictExt E P`. -/
instance instAdditiveRestrictExt [Preadditive C] (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
    [E.Additive] (P : ObjectProperty C) : (restrictExt E P).Additive where
  map_add {Z₁ Z₂ f g} := by
    ext A x
    change ((E.map (f.unop.hom + g.unop.hom).op).app A.obj) x =
      ((E.map f.unop.hom.op).app A.obj) x + ((E.map g.unop.hom.op).app A.obj) x
    rw [op_add, E.map_add, NatTrans.app_add]
    rfl

/-- Covariant additivity instance for `(restrictExt E P).obj X`. -/
instance instAdditiveRestrictExtObj [Preadditive C] (E : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w})
    [∀ X : Cᵒᵖ, (E.obj X).Additive] (P : ObjectProperty C) (X : P.FullSubcategoryᵒᵖ) :
    ((restrictExt E P).obj X).Additive where
  map_add {A₁ A₂ a₁ a₂} := by
    change (E.obj (Opposite.op X.unop.obj)).map (a₁.hom + a₂.hom) =
      (E.obj (Opposite.op X.unop.obj)).map a₁.hom +
        (E.obj (Opposite.op X.unop.obj)).map a₂.hom
    rw [Functor.map_add]

variable [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma mk_restrictSeq_eq_iff_aux (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [S.IsExtensionClosed P] {Z A : P.FullSubcategory}
    (δ : (S.E.obj (Opposite.op Z.obj)).obj A.obj)
    (T' : ThreeTermSeq P.FullSubcategory A Z) :
    ThreeTermSeqClass.mk
        (⟨⟨(Classical.choose (S.exists_realizes δ)).mid,
            S.prop_mid_of_realizes P (Classical.choose_spec (S.exists_realizes δ))
              A.property Z.property⟩,
          ObjectProperty.homMk (Classical.choose (S.exists_realizes δ)).hom₁,
          ObjectProperty.homMk (Classical.choose (S.exists_realizes δ)).hom₂⟩ :
          ThreeTermSeq P.FullSubcategory A Z) =
      ThreeTermSeqClass.mk T' ↔
      S.Realizes δ ⟨T'.mid.obj, T'.hom₁.hom, T'.hom₂.hom⟩ := by
  rw [ThreeTermSeqClass.mk_eq_mk_iff]
  let T := Classical.choose (S.exists_realizes δ)
  have hT : S.Realizes δ T := Classical.choose_spec (S.exists_realizes δ)
  have hrel : ThreeTermSeq.Rel
      (⟨⟨T.mid, S.prop_mid_of_realizes P hT A.property Z.property⟩,
        ObjectProperty.homMk T.hom₁, ObjectProperty.homMk T.hom₂⟩ :
        ThreeTermSeq P.FullSubcategory A Z) T' ↔
      T.Rel ⟨T'.mid.obj, T'.hom₁.hom, T'.hom₂.hom⟩ := by
    refine ⟨fun ⟨b, hb₁, hb₂⟩ ↦ ?_, fun ⟨b, hb₁, hb₂⟩ ↦ ?_⟩
    · exact ⟨P.ι.mapIso b, congrArg InducedCategory.Hom.hom hb₁,
        congrArg InducedCategory.Hom.hom hb₂⟩
    · exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
  rw [hrel, ← ThreeTermSeqClass.mk_eq_mk_iff, eq_comm]
  rw [S.realizes_iff] at hT ⊢
  rw [← hT, eq_comm]

/-- Canonical **restricted extriangulated structure** on an extension-closed full subcategory
`P.FullSubcategory` of `(C, S)` containing a zero object, relative to any `HasBinaryBiproducts`
instance on `P.FullSubcategory`. -/
@[expose] noncomputable def restrictToExtensionClosedOfBiproducts
    (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
    [P.ContainsZero] [S.IsExtensionClosed P] [HasBinaryBiproducts P.FullSubcategory] :
    ExtriangulatedStructure.{w} P.FullSubcategory where
  E := restrictExt S.E P
  additive_E := inferInstance
  additive_obj := inferInstance
  realization {Z A} δ :=
    ThreeTermSeqClass.mk
      ⟨⟨(Classical.choose (S.exists_realizes δ)).mid,
          S.prop_mid_of_realizes P (Classical.choose_spec (S.exists_realizes δ))
            A.property Z.property⟩,
        ObjectProperty.homMk (Classical.choose (S.exists_realizes δ)).hom₁,
        ObjectProperty.homMk (Classical.choose (S.exists_realizes δ)).hom₂⟩
  isAdditiveRealization :=
    { isRealization := by
        intro C₀ A C' A' δ δ' a c hac T T' hT hT'
        let δ₀ : (S.E.obj (Opposite.op C₀.obj)).obj A.obj := δ
        let δ₀' : (S.E.obj (Opposite.op C'.obj)).obj A'.obj := δ'
        let W := Classical.choose (S.exists_realizes δ₀)
        have hW : S.Realizes δ₀ W := Classical.choose_spec (S.exists_realizes δ₀)
        obtain ⟨e, he₁, he₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT
        have hTC : S.Realizes δ₀ ⟨T.mid.obj, T.hom₁.hom, T.hom₂.hom⟩ :=
          S.realizes_of_rel hW ⟨P.ι.mapIso e, congrArg InducedCategory.Hom.hom he₁,
            congrArg InducedCategory.Hom.hom he₂⟩
        let W' := Classical.choose (S.exists_realizes δ₀')
        have hW' : S.Realizes δ₀' W' := Classical.choose_spec (S.exists_realizes δ₀')
        obtain ⟨e', he'₁, he'₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT'
        have hT'C : S.Realizes δ₀' ⟨T'.mid.obj, T'.hom₁.hom, T'.hom₂.hom⟩ :=
          S.realizes_of_rel hW' ⟨P.ι.mapIso e', congrArg InducedCategory.Hom.hom he'₁,
            congrArg InducedCategory.Hom.hom he'₂⟩
        obtain ⟨b, hb₁, hb₂⟩ := S.realizes_lift hac hTC hT'C
        exact ⟨ObjectProperty.homMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
      map_zero := fun Z A ↦ by
        rw [ThreeTermSeqClass.split_def, ThreeTermSeqClass.mk_eq_mk_iff]
        let W := Classical.choose
          (S.exists_realizes (0 : (S.E.obj (Opposite.op Z.obj)).obj A.obj))
        have hW : S.Realizes (0 : (S.E.obj (Opposite.op Z.obj)).obj A.obj) W :=
          Classical.choose_spec _
        have hC : S.Realizes (0 : (S.E.obj (Opposite.op Z.obj)).obj A.obj)
            ⟨(A ⊞ Z).obj, (biprod.inl : A ⟶ A ⊞ Z).hom, (biprod.snd : A ⊞ Z ⟶ Z).hom⟩ :=
          S.realizes_of_rel (S.split_realizes A.obj Z.obj)
            ⟨(fullSubcatBiprodIso A Z).symm,
              inl_fullSubcatBiprodIso_inv A Z, fullSubcatBiprodIso_inv_snd A Z⟩
        have hrel : W.Rel
            ⟨(A ⊞ Z).obj, (biprod.inl : A ⟶ A ⊞ Z).hom, (biprod.snd : A ⊞ Z ⟶ Z).hom⟩ :=
          (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp (hW.symm.trans hC)
        obtain ⟨b, hb₁, hb₂⟩ := hrel
        exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
      map_biprod := fun {C₁ A₁ C₂ A₂} δ₁ δ₂ ↦ by
        let δ₁' : (S.E.obj (Opposite.op C₁.obj)).obj A₁.obj := δ₁
        let δ₂' : (S.E.obj (Opposite.op C₂.obj)).obj A₂.obj := δ₂
        let W₁ := Classical.choose (S.exists_realizes δ₁')
        have hW₁ : S.Realizes δ₁' W₁ := Classical.choose_spec (S.exists_realizes δ₁')
        let W₂ := Classical.choose (S.exists_realizes δ₂')
        have hW₂ : S.Realizes δ₂' W₂ := Classical.choose_spec (S.exists_realizes δ₂')
        let R₁ : ThreeTermSeq P.FullSubcategory A₁ C₁ :=
          ⟨⟨W₁.mid, S.prop_mid_of_realizes P hW₁ A₁.property C₁.property⟩,
            ObjectProperty.homMk W₁.hom₁, ObjectProperty.homMk W₁.hom₂⟩
        let R₂ : ThreeTermSeq P.FullSubcategory A₂ C₂ :=
          ⟨⟨W₂.mid, S.prop_mid_of_realizes P hW₂ A₂.property C₂.property⟩,
            ObjectProperty.homMk W₂.hom₁, ObjectProperty.homMk W₂.hom₂⟩
        let W₁₂ := Classical.choose
          (S.exists_realizes (CategoryTheory.biprodExt (restrictExt S.E P) δ₁ δ₂))
        have hW₁₂ : S.Realizes (CategoryTheory.biprodExt (restrictExt S.E P) δ₁ δ₂) W₁₂ :=
          Classical.choose_spec _
        have hbip : S.Realizes (S.biprodExt δ₁' δ₂') (W₁.biprod W₂) :=
          S.realizes_biprod hW₁ hW₂
        have hiso : S.Realizes (CategoryTheory.biprodExt (restrictExt S.E P) δ₁ δ₂)
            ⟨(R₁.mid ⊞ R₂.mid).obj, (biprod.map R₁.hom₁ R₂.hom₁).hom,
              (biprod.map R₁.hom₂ R₂.hom₂).hom⟩ := by
          refine S.realizes_of_iso (fullSubcatBiprodIso A₁ A₂).symm
            (fullSubcatBiprodIso R₁.mid R₂.mid).symm
            (fullSubcatBiprodIso C₁ C₂).symm ?_ ?_ ?_ hbip
          · exact fullSubcatBiprodMap_comm R₁.hom₁ R₂.hom₁
          · exact (fullSubcatBiprodMap_comm R₁.hom₂ R₂.hom₂).symm
          · change extPushforward S.E (fullSubcatBiprodIso A₁ A₂).inv
                (CategoryTheory.biprodExt S.E δ₁' δ₂') =
              extPullback S.E (fullSubcatBiprodIso C₁ C₂).inv
                (extPushforward S.E (biprod.inl : A₁ ⟶ A₁ ⊞ A₂).hom
                    (extPullback S.E (biprod.fst : C₁ ⊞ C₂ ⟶ C₁).hom δ₁') +
                  extPushforward S.E (biprod.inr : A₂ ⟶ A₁ ⊞ A₂).hom
                    (extPullback S.E (biprod.snd : C₁ ⊞ C₂ ⟶ C₂).hom δ₂'))
            rw [CategoryTheory.biprodExt_def, map_add, ← extPushforward_comp,
              ← extPushforward_comp, inl_fullSubcatBiprodIso_inv, inr_fullSubcatBiprodIso_inv]
            simp only [map_add, extPullback_extPushforward, ← extPullback_comp,
              fullSubcatBiprodIso_inv_fst, fullSubcatBiprodIso_inv_snd]
        have hrel : W₁₂.Rel
            ⟨(R₁.mid ⊞ R₂.mid).obj, (biprod.map R₁.hom₁ R₂.hom₁).hom,
              (biprod.map R₁.hom₂ R₂.hom₂).hom⟩ :=
          (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp (hW₁₂.symm.trans hiso)
        obtain ⟨b, hb₁, hb₂⟩ := hrel
        rw [ThreeTermSeqClass.biprod_mk, ThreeTermSeqClass.mk_eq_mk_iff]
        exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩ }
  et3 {C₀ A C' A' δ δ' T T'} hT hT' a b hab := by
    obtain ⟨e, he₁, he₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT
    have hTC : S.Realizes δ ⟨T.mid.obj, T.hom₁.hom, T.hom₂.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ))
        ⟨P.ι.mapIso e, congrArg InducedCategory.Hom.hom he₁,
          congrArg InducedCategory.Hom.hom he₂⟩
    obtain ⟨e', he'₁, he'₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT'
    have hT'C : S.Realizes δ' ⟨T'.mid.obj, T'.hom₁.hom, T'.hom₂.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ'))
        ⟨P.ι.mapIso e', congrArg InducedCategory.Hom.hom he'₁,
          congrArg InducedCategory.Hom.hom he'₂⟩
    obtain ⟨c, hc, hbc⟩ := S.realizes_et3 hTC hT'C (congrArg InducedCategory.Hom.hom hab)
    exact ⟨ObjectProperty.homMk c, hc, P.hom_ext hbc⟩
  et3Op {C₀ A C' A' δ δ' T T'} hT hT' b c hbc := by
    obtain ⟨e, he₁, he₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT
    have hTC : S.Realizes δ ⟨T.mid.obj, T.hom₁.hom, T.hom₂.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ))
        ⟨P.ι.mapIso e, congrArg InducedCategory.Hom.hom he₁,
          congrArg InducedCategory.Hom.hom he₂⟩
    obtain ⟨e', he'₁, he'₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp hT'
    have hT'C : S.Realizes δ' ⟨T'.mid.obj, T'.hom₁.hom, T'.hom₂.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ'))
        ⟨P.ι.mapIso e', congrArg InducedCategory.Hom.hom he'₁,
          congrArg InducedCategory.Hom.hom he'₂⟩
    obtain ⟨a, ha, hab⟩ := S.realizes_et3Op hTC hT'C (congrArg InducedCategory.Hom.hom hbc)
    exact ⟨ObjectProperty.homMk a, ha, P.hom_ext hab⟩
  et4 {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨e₁, he₁₁, he₁₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp h₁
    have h₁C : S.Realizes δ ⟨B.obj, f.hom, f'.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ))
        ⟨P.ι.mapIso e₁, congrArg InducedCategory.Hom.hom he₁₁,
          congrArg InducedCategory.Hom.hom he₁₂⟩
    obtain ⟨e₂, he₂₁, he₂₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp h₂
    have h₂C : S.Realizes δ' ⟨C₀.obj, g.hom, g'.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ'))
        ⟨P.ι.mapIso e₂, congrArg InducedCategory.Hom.hom he₂₁,
          congrArg InducedCategory.Hom.hom he₂₂⟩
    obtain ⟨E₀, h', d, e, δ'', hδ'', hfd, hhe, hde, hpull, hpush⟩ := S.et4 h₁C h₂C
    have hPE : P E₀ := S.prop_mid_of_realizes P hde D.property F.property
    refine ⟨⟨E₀, hPE⟩, ObjectProperty.homMk h', ObjectProperty.homMk d, ObjectProperty.homMk e,
      δ'', ?_, P.hom_ext hfd, P.hom_ext hhe, ?_, hpull, hpush⟩
    · rw [ThreeTermSeqClass.mk_eq_mk_iff]
      obtain ⟨b, hb₁, hb₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp
        ((Classical.choose_spec (S.exists_realizes δ'')).symm.trans hδ'')
      exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
    · rw [ThreeTermSeqClass.mk_eq_mk_iff]
      obtain ⟨b, hb₁, hb₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp
        ((Classical.choose_spec
          (S.exists_realizes (extPushforward S.E f'.hom δ'))).symm.trans hde)
      exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
  et4Op {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨e₁, he₁₁, he₁₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp h₁
    have h₁C : S.Realizes δ ⟨B.obj, f.hom, f'.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ))
        ⟨P.ι.mapIso e₁, congrArg InducedCategory.Hom.hom he₁₁,
          congrArg InducedCategory.Hom.hom he₁₂⟩
    obtain ⟨e₂, he₂₁, he₂₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp h₂
    have h₂C : S.Realizes δ' ⟨C₀.obj, g.hom, g'.hom⟩ :=
      S.realizes_of_rel (Classical.choose_spec (S.exists_realizes δ'))
        ⟨P.ι.mapIso e₂, congrArg InducedCategory.Hom.hom he₂₁,
          congrArg InducedCategory.Hom.hom he₂₂⟩
    obtain ⟨E₀, h, d, e, δ'', hδ'', hef, hdh, hde, hpush, hpull⟩ := S.et4Op h₁C h₂C
    have hPE : P E₀ := S.prop_mid_of_realizes P hde F.property D.property
    refine ⟨⟨E₀, hPE⟩, ObjectProperty.homMk h, ObjectProperty.homMk d, ObjectProperty.homMk e,
      δ'', ?_, P.hom_ext hef, P.hom_ext hdh, ?_, hpush, hpull⟩
    · rw [ThreeTermSeqClass.mk_eq_mk_iff]
      obtain ⟨b, hb₁, hb₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp
        ((Classical.choose_spec (S.exists_realizes δ'')).symm.trans hδ'')
      exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩
    · rw [ThreeTermSeqClass.mk_eq_mk_iff]
      obtain ⟨b, hb₁, hb₂⟩ := (ThreeTermSeqClass.mk_eq_mk_iff _ _).mp
        ((Classical.choose_spec (S.exists_realizes (extPullback S.E f.hom δ'))).symm.trans hde)
      exact ⟨P.isoMk b, P.hom_ext hb₁, P.hom_ext hb₂⟩

section OfBiproductsAPI

variable (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
  [P.ContainsZero] [S.IsExtensionClosed P] [HasBinaryBiproducts P.FullSubcategory]

theorem restrictToExtensionClosedOfBiproducts_E :
    (S.restrictToExtensionClosedOfBiproducts P).E = restrictExt S.E P := rfl

theorem restrictToExtensionClosedOfBiproducts_E_obj_obj
    (Z : P.FullSubcategoryᵒᵖ) (A : P.FullSubcategory) :
    ((S.restrictToExtensionClosedOfBiproducts P).E.obj Z).obj A =
      (S.E.obj (Opposite.op Z.unop.obj)).obj A.obj := rfl

@[simp, grind =]
theorem restrictToExtensionClosedOfBiproducts_pushforward_apply
    {Z A A' : P.FullSubcategory} (a : A ⟶ A')
    (δ : ((S.restrictToExtensionClosedOfBiproducts P).E.obj (Opposite.op Z)).obj A) :
    (S.restrictToExtensionClosedOfBiproducts P).pushforward a δ = S.pushforward a.hom δ := rfl

@[simp, grind =]
theorem restrictToExtensionClosedOfBiproducts_pullback_apply
    {Z Z' A : P.FullSubcategory} (c : Z' ⟶ Z)
    (δ : ((S.restrictToExtensionClosedOfBiproducts P).E.obj (Opposite.op Z)).obj A) :
    (S.restrictToExtensionClosedOfBiproducts P).pullback c δ = S.pullback c.hom δ := rfl

theorem restrictToExtensionClosedOfBiproducts_isExtMorphism_iff
    {Z A Z' A' : P.FullSubcategory}
    (δ : ((S.restrictToExtensionClosedOfBiproducts P).E.obj (Opposite.op Z)).obj A)
    (δ' : ((S.restrictToExtensionClosedOfBiproducts P).E.obj (Opposite.op Z')).obj A')
    (a : A ⟶ A') (c : Z ⟶ Z') :
    (S.restrictToExtensionClosedOfBiproducts P).IsExtMorphism δ δ' a c ↔
      S.IsExtMorphism δ δ' a.hom c.hom := Iff.rfl

@[simp, grind =]
theorem restrictToExtensionClosedOfBiproducts_realizes_iff
    {Z A : P.FullSubcategory}
    (δ : ((S.restrictToExtensionClosedOfBiproducts P).E.obj (Opposite.op Z)).obj A)
    (T : ThreeTermSeq P.FullSubcategory A Z) :
    (S.restrictToExtensionClosedOfBiproducts P).Realizes δ T ↔
      S.Realizes δ ⟨T.mid.obj, T.hom₁.hom, T.hom₂.hom⟩ :=
  mk_restrictSeq_eq_iff_aux S P δ T

@[simp]
theorem restrictToExtensionClosedOfBiproducts_isConflation_iff
    {A B Z : P.FullSubcategory} (f : A ⟶ B) (g : B ⟶ Z) :
    (S.restrictToExtensionClosedOfBiproducts P).IsConflation f g ↔
      S.IsConflation f.hom g.hom :=
  exists_congr fun δ ↦ restrictToExtensionClosedOfBiproducts_realizes_iff S P δ ⟨B, f, g⟩

end OfBiproductsAPI

/-- Canonical **restricted extriangulated structure** on an extension-closed full subcategory
`P.FullSubcategory` of `(C, S)` containing a zero object, equipped with
`S.hasBinaryBiproducts_fullSubcategory P`. -/
@[expose] noncomputable def restrictToExtensionClosed (S : ExtriangulatedStructure.{w} C)
    (P : ObjectProperty C) [P.ContainsZero] [S.IsExtensionClosed P] :
    @ExtriangulatedStructure P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) :=
  @restrictToExtensionClosedOfBiproducts C _ _ _ _ S P _ _
    (S.hasBinaryBiproducts_fullSubcategory P)

section RestrictAPI

variable (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
  [P.ContainsZero] [S.IsExtensionClosed P]

theorem restrictToExtensionClosed_def :
    S.restrictToExtensionClosed P =
      @restrictToExtensionClosedOfBiproducts C _ _ _ _ S P _ _
        (S.hasBinaryBiproducts_fullSubcategory P) := rfl

theorem restrictToExtensionClosed_E :
    @ExtriangulatedStructure.E P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) =
      restrictExt S.E P := rfl

theorem restrictToExtensionClosed_E_obj_obj (Z : P.FullSubcategoryᵒᵖ) (A : P.FullSubcategory) :
    ((@ExtriangulatedStructure.E P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)).obj Z).obj A =
      (S.E.obj (Opposite.op Z.unop.obj)).obj A.obj := rfl

@[simp, grind =]
theorem restrictToExtensionClosed_pushforward_apply {Z A A' : P.FullSubcategory} (a : A ⟶ A')
    (δ : (S.E.obj (Opposite.op Z.obj)).obj A.obj) :
    @ExtriangulatedStructure.pushforward P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) Z A A' a δ =
      S.pushforward a.hom δ := rfl

@[simp, grind =]
theorem restrictToExtensionClosed_pullback_apply {Z Z' A : P.FullSubcategory} (c : Z' ⟶ Z)
    (δ : (S.E.obj (Opposite.op Z.obj)).obj A.obj) :
    @ExtriangulatedStructure.pullback P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) Z Z' A c δ =
      S.pullback c.hom δ := rfl

theorem restrictToExtensionClosed_isExtMorphism_iff {Z A Z' A' : P.FullSubcategory}
    (δ : (S.E.obj (Opposite.op Z.obj)).obj A.obj)
    (δ' : (S.E.obj (Opposite.op Z'.obj)).obj A'.obj)
    (a : A ⟶ A') (c : Z ⟶ Z') :
    @ExtriangulatedStructure.IsExtMorphism P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) Z A Z' A'
      δ δ' a c ↔ S.IsExtMorphism δ δ' a.hom c.hom := Iff.rfl

/-- A three-term sequence in `P.FullSubcategory` realizes `δ` in `S.restrictToExtensionClosed P`
if and only if its underlying sequence in `C` realizes `δ` in `S`. -/
@[simp, grind =]
theorem restrictToExtensionClosed_realizes_iff {Z A : P.FullSubcategory}
    (δ : (S.E.obj (Opposite.op Z.obj)).obj A.obj)
    (T : ThreeTermSeq P.FullSubcategory A Z) :
    @ExtriangulatedStructure.Realizes P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) Z A δ T ↔
      S.Realizes δ ⟨T.mid.obj, T.hom₁.hom, T.hom₂.hom⟩ :=
  @restrictToExtensionClosedOfBiproducts_realizes_iff C _ _ _ _ S P _ _
    (S.hasBinaryBiproducts_fullSubcategory P) Z A δ T

/-- A three-term sequence in `P.FullSubcategory` is a restricted conflation if and only if its
underlying sequence is a conflation in `S`. -/
@[simp]
theorem restrictToExtensionClosed_isConflation_iff {A B Z : P.FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ Z) :
    @ExtriangulatedStructure.IsConflation P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P) A B Z f g ↔
      S.IsConflation f.hom g.hom :=
  @restrictToExtensionClosedOfBiproducts_isConflation_iff C _ _ _ _ S P _ _
    (S.hasBinaryBiproducts_fullSubcategory P) A B Z f g

/-- A morphism `f` in `P.FullSubcategory` is a restricted inflation iff it extends to a conflation
whose cokernel term lies in `P`. -/
theorem restrictToExtensionClosed_isInflation_iff {A B : P.FullSubcategory} (f : A ⟶ B) :
    @IsInflation P.FullSubcategory _ _ _ (S.hasBinaryBiproducts_fullSubcategory P)
      (S.restrictToExtensionClosed P) A B f ↔
      ∃ (C₀ : C) (_ : P C₀) (g : B.obj ⟶ C₀), S.IsConflation f.hom g := by
  refine ⟨fun ⟨C₀, g, h⟩ ↦ ⟨C₀.obj, C₀.property, g.hom, ?_⟩,
    fun ⟨C₀, hC₀, g, h⟩ ↦ ⟨⟨C₀, hC₀⟩, ObjectProperty.homMk (Y := ⟨C₀, hC₀⟩) g, ?_⟩⟩
  · exact (restrictToExtensionClosed_isConflation_iff S P f g).mp h
  · exact (restrictToExtensionClosed_isConflation_iff S P f
      (ObjectProperty.homMk (Y := ⟨C₀, hC₀⟩) g)).mpr h

/-- A morphism `g` in `P.FullSubcategory` is a restricted deflation iff it extends to a conflation
whose kernel term lies in `P`. -/
theorem restrictToExtensionClosed_isDeflation_iff {B Z : P.FullSubcategory} (g : B ⟶ Z) :
    @IsDeflation P.FullSubcategory _ _ _ (S.hasBinaryBiproducts_fullSubcategory P)
      (S.restrictToExtensionClosed P) B Z g ↔
      ∃ (A : C) (_ : P A) (f : A ⟶ B.obj), S.IsConflation f g.hom := by
  refine ⟨fun ⟨A, f, h⟩ ↦ ⟨A.obj, A.property, f.hom, ?_⟩,
    fun ⟨A, hA, f, h⟩ ↦ ⟨⟨A, hA⟩, ObjectProperty.homMk (X := ⟨A, hA⟩) f, ?_⟩⟩
  · exact (restrictToExtensionClosed_isConflation_iff S P f g).mp h
  · exact (restrictToExtensionClosed_isConflation_iff S P
      (ObjectProperty.homMk (X := ⟨A, hA⟩) f) g).mpr h

/-- Every restricted inflation in `P.FullSubcategory` is an inflation in the ambient
extriangulated category `(C, S)`. -/
theorem isInflation_ι_of_restrictToExtensionClosed {A B : P.FullSubcategory} {f : A ⟶ B}
    (hf : @IsInflation P.FullSubcategory _ _ _ (S.hasBinaryBiproducts_fullSubcategory P)
      (S.restrictToExtensionClosed P) A B f) : S.IsInflation f.hom := by
  obtain ⟨C₀, _, g, h⟩ := (restrictToExtensionClosed_isInflation_iff S P f).mp hf
  exact ⟨C₀, g, h⟩

/-- Every restricted deflation in `P.FullSubcategory` is a deflation in the ambient
extriangulated category `(C, S)`. -/
theorem isDeflation_ι_of_restrictToExtensionClosed {B Z : P.FullSubcategory} {g : B ⟶ Z}
    (hg : @IsDeflation P.FullSubcategory _ _ _ (S.hasBinaryBiproducts_fullSubcategory P)
      (S.restrictToExtensionClosed P) B Z g) : S.IsDeflation g.hom := by
  obtain ⟨A, _, f, h⟩ := (restrictToExtensionClosed_isDeflation_iff S P g).mp hg
  exact ⟨A, f, h⟩

/-- If `(C, S)` is `R`-linear, then the restricted extriangulated structure on `P.FullSubcategory`
is `R`-linear. -/
theorem restrictToExtensionClosed_isLinear (R : Type*) [CommRing R] [Linear R C]
    (hR : IsLinear R S) :
    @IsLinear P.FullSubcategory _ _ _ (S.hasBinaryBiproducts_fullSubcategory P) R _
      (Linear.fullSubcategory P) (S.restrictToExtensionClosed P) := by
  intro r A Z δ
  exact hR r A.obj Z.obj δ

end RestrictAPI

end RestrictExtensionClosed

section Witnesses

private def finiteAddCommGrp : ObjectProperty AddCommGrpCat.{0} :=
  fun X ↦ Finite X

private instance instContainsZeroFiniteAddCommGrp : finiteAddCommGrp.ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero AddCommGrpCat.{0}, ?_⟩
    have : Subsingleton (0 : AddCommGrpCat.{0}) := ⟨fun x y ↦ by
      have hz : ∀ z : (0 : AddCommGrpCat.{0}), z = 0 := fun z ↦ by
        let φ : AddCommGrpCat.of ℤ ⟶ (0 : AddCommGrpCat.{0}) :=
          AddCommGrpCat.ofHom
            { toFun := fun n : ℤ ↦ n • z
              map_zero' := zero_zsmul z
              map_add' := fun m n ↦ add_zsmul z m n }
        have hhom := (isZero_zero AddCommGrpCat.{0}).eq_of_tgt φ 0
        have h1 := congrArg (fun ψ : AddCommGrpCat.of ℤ ⟶ 0 ↦ ψ 1) hhom
        change (1 : ℤ) • z = 0 at h1
        rwa [one_zsmul] at h1
      rw [hz x, hz y]⟩
    exact Finite.of_subsingleton

private instance instIsExtensionClosedSplitFiniteAddCommGrp :
    (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsExtensionClosed
      finiteAddCommGrp where
  prop_mid_of_realizes {A C₀ δ T} h hA hC₀ := by
    obtain ⟨e, _, _⟩ :=
      (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).rel_split_of_realizes_zero h
    have hA' : Finite A := hA
    have hC₀' : Finite C₀ := hC₀
    have hprod : Finite (A ⊞ C₀ : AddCommGrpCat.{0}) := by
      refine Finite.of_injective
        (fun x : (A ⊞ C₀ : AddCommGrpCat.{0}) ↦
          ((biprod.fst : A ⊞ C₀ ⟶ A) x, (biprod.snd : A ⊞ C₀ ⟶ C₀) x))
        fun x y hxy ↦ ?_
      have hsplit : ∀ z : (A ⊞ C₀ : AddCommGrpCat.{0}),
          z = (biprod.inl : A ⟶ A ⊞ C₀) ((biprod.fst : A ⊞ C₀ ⟶ A) z) +
            (biprod.inr : C₀ ⟶ A ⊞ C₀) ((biprod.snd : A ⊞ C₀ ⟶ C₀) z) := fun z ↦ by
        have ht := congrArg (fun φ : A ⊞ C₀ ⟶ A ⊞ C₀ ↦ φ z) (biprod.total (X := A) (Y := C₀))
        simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id,
          AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.id_apply] at ht
        exact ht.symm
      obtain ⟨hxy1, hxy2⟩ := Prod.ext_iff.mp hxy
      dsimp at hxy1 hxy2
      rw [hsplit x, hsplit y, hxy1, hxy2]
    have hmid_prod : Finite (ThreeTermSeq.split A C₀).mid := hprod
    exact Finite.of_injective (fun x : T.mid ↦ e.hom x) fun x y hxy ↦ by
      have hx := congrArg (fun φ : T.mid ⟶ T.mid ↦ φ x) e.hom_inv_id
      have hy := congrArg (fun φ : T.mid ⟶ T.mid ↦ φ y) e.hom_inv_id
      simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id] at hx hy
      have hxy' : e.hom x = e.hom y := hxy
      change e.inv (e.hom x) = x at hx
      change e.inv (e.hom y) = y at hy
      rw [← hx, ← hy, hxy']

/-- Non-vacuity witness: the full subcategory of finite abelian groups in `AddCommGrpCat.{0}` is
proper and extension-closed for the split extriangulated structure, and its restricted
extriangulated structure has a nontrivial conflation. -/
theorem exists_nontrivial_restrictToExtensionClosed :
    ∃ (P : ObjectProperty AddCommGrpCat.{0}) (_ : P.ContainsZero)
      (_ : (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).IsExtensionClosed P)
      (X : AddCommGrpCat.{0}), ¬ P X ∧
      ∃ (A B : P.FullSubcategory) (_ : Nontrivial A.obj) (f : A ⟶ B),
        f ≠ 0 ∧
        @IsInflation P.FullSubcategory _ _ _
          ((ExtriangulatedStructure.split.{0}
            AddCommGrpCat.{0}).hasBinaryBiproducts_fullSubcategory P)
          ((ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).restrictToExtensionClosed P)
          A B f := by
  let Z₂ : finiteAddCommGrp.FullSubcategory :=
    ⟨AddCommGrpCat.of (ZMod 2), (inferInstance : Finite (ZMod 2))⟩
  let hbip : HasBinaryBiproducts finiteAddCommGrp.FullSubcategory :=
    (ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).hasBinaryBiproducts_fullSubcategory
      finiteAddCommGrp
  refine ⟨finiteAddCommGrp, inferInstance, inferInstance, AddCommGrpCat.of ℤ,
    Infinite.not_finite, Z₂, Z₂ ⊞ Z₂, inferInstance, biprod.inl, ?_, ?_⟩
  · intro hz
    have h1 := congrArg (fun φ : Z₂ ⟶ Z₂ ⊞ Z₂ ↦ (φ ≫ biprod.fst).hom (1 : ZMod 2)) hz
    simp [Z₂] at h1
  · exact @isInflation_biprod_inl finiteAddCommGrp.FullSubcategory _ _ _ hbip
      ((ExtriangulatedStructure.split.{0} AddCommGrpCat.{0}).restrictToExtensionClosed
        finiteAddCommGrp) Z₂ Z₂

end Witnesses

end CategoryTheory.ExtriangulatedStructure
