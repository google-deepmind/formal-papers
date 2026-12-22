/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import PaperLib.CategoryTheory.Limits.Filtered.WellCofiltered

import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Localizing Classes, Calculi of Fractions, and Constructed Roof Categories

This module serves as the canonical localization hub for two-sided localizing classes
(`CategoryTheory.MorphismProperty.IsLocalizingClass`) and one-sided Gabriel–Zisman calculi of
fractions (`HasLeftCalculusOfFractions`, `HasRightCalculusOfFractions`) in the sense of
Gabriel–Zisman, Verdier, and Krause:

1. **Localizing classes and axiom characterizations**: four-axiom Gabriel–Zisman characterizations
   of left and right calculi of fractions, equivalence of `IsLocalizingClass` with simultaneous
   left and right calculi of fractions, opposite-category permanence, invariance along categorical
   equivalences, and canonical instances across isomorphism, triangulated, Serre-quotient, and
   homotopy-category localizations.
2. **Roof composition, right-fraction localization, and universal properties**: unit, congruence,
   and associativity laws for `LeftFraction.comp₀` and `RightFraction.comp₀`, the explicit
   right-fraction localized category `CategoryTheory.MorphismProperty.RightFraction.Localization`,
   groupoid and faithfulness criteria for localization at `⊤`, and full strict 1-universal and
   2-universal properties for both `LeftFraction.Localization.Q` and
   `RightFraction.Localization.Q`.
3. **Two-out-of-six saturation criteria**: exact characterization of morphisms inverted in any
   localization along a left or right calculus of fractions, together with left and right
   two-out-of-six saturation predicates.
4. **Well-(co)filtered criteria and sharpness witnesses**: canonical left and right calculi of
   fractions on `⊤ : MorphismProperty C` for well-filtered and well-cofiltered categories,
   positive non-isomorphism witnesses on $(\mathbb{N}, \le)$, and dual one-sided sharpness
   witnesses on `PaperLib.CategoryTheory.CospanPoset` and `CospanPosetᵒᵖ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CategoryTheory.MorphismProperty.IsLocalizingClass`: typeclass for two-sided localizing classes
  (multiplicative systems satisfying both left and right Ore square-completion and two-sided
  cancellation).
* `CategoryTheory.MorphismProperty.RightFraction.comp₀`,
  `CategoryTheory.MorphismProperty.RightFraction.comp`: explicit composition of right fractions
  along a completing roof.
* `CategoryTheory.MorphismProperty.RightFraction.Localization`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.Hom`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.instCategory`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.Q`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.Qinv`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.Qiso`: constructed right-fraction
  localized category $\mathcal{C}_{\mathrm{rf}}[W^{-1}]$, canonical localization functor, and
  formal inverses.
* `CategoryTheory.MorphismProperty.IsLeftTwoOutOfSixSaturated`,
  `CategoryTheory.MorphismProperty.IsRightTwoOutOfSixSaturated`: one-sided two-out-of-six
  saturation predicates.

## Main results

* `CategoryTheory.MorphismProperty.isLocalizingClass_iff`,
  `CategoryTheory.MorphismProperty.hasLeftCalculusOfFractions_iff`,
  `CategoryTheory.MorphismProperty.hasRightCalculusOfFractions_iff`,
  `CategoryTheory.MorphismProperty.isLocalizingClass_iff_hasCalculusOfFractions`,
  `CategoryTheory.MorphismProperty.IsLocalizingClass.exists_precomp_iff_exists_postcomp`:
  fieldwise and four-axiom characterizations, equivalence with simultaneous left and right
  Gabriel–Zisman calculi of fractions, and two-sided equalizer/coequalizer cancellation.
* `CategoryTheory.MorphismProperty.isLocalizingClass_op_iff`,
  `CategoryTheory.MorphismProperty.isLocalizingClass_unop_iff`,
  `CategoryTheory.MorphismProperty.hasLeftCalculusOfFractions_inverseImage_iff_of_equivalence`,
  `CategoryTheory.MorphismProperty.hasRightCalculusOfFractions_inverseImage_iff_of_equivalence`,
  `CategoryTheory.MorphismProperty.isLocalizingClass_inverseImage_iff_of_equivalence`,
  `CategoryTheory.MorphismProperty.instIsLocalizingClassIsomorphisms`,
  `CategoryTheory.MorphismProperty.instIsLocalizingClassTrW`,
  `CategoryTheory.MorphismProperty.instIsLocalizingClassIsoModSerre`,
  `CategoryTheory.MorphismProperty.instIsLocalizingClassHomotopyCategoryQuasiIso`:
  opposite-category permanence, invariance under categorical equivalences, and canonical instances
  for isomorphisms, Verdier cones in triangulated subcategories, Serre classes in abelian
  categories, and quasi-isomorphisms in the homotopy category of cochain complexes.
* `CategoryTheory.MorphismProperty.LeftFraction.comp₀_ofHom_id_left`,
  `CategoryTheory.MorphismProperty.LeftFraction.comp₀_rel_congr`,
  `CategoryTheory.MorphismProperty.LeftFraction.comp₀_assoc`,
  `CategoryTheory.MorphismProperty.LeftFraction.Localization.universalProperty`,
  `CategoryTheory.MorphismProperty.RightFraction.rightFractionRel_iff_exists_roof`,
  `CategoryTheory.MorphismProperty.RightFraction.comp₀_rel`,
  `CategoryTheory.MorphismProperty.RightFraction.comp₀_rel_congr`,
  `CategoryTheory.MorphismProperty.RightFraction.comp₀_assoc`,
  `CategoryTheory.MorphismProperty.RightFraction.map_comp_map_eq_map`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.strictUniversalPropertyFixedTarget`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.existsUnique_lift`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.universalProperty`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.instIsLocalizationQ`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.instIsGroupoidTop`,
  `CategoryTheory.MorphismProperty.RightFraction.Localization.instFaithfulQTop`:
  roof composition laws, strict 1-universal and full 2-universal properties, and groupoid and
  faithfulness criteria at `⊤`.
* `CategoryTheory.MorphismProperty.isIso_map_iff_exists_comp_mem_of_hasLeftCalculusOfFractions`,
  `CategoryTheory.MorphismProperty.isIso_map_iff_mem_of_isLeftTwoOutOfSixSaturated`,
  `CategoryTheory.MorphismProperty.isIso_map_iff_exists_comp_mem_of_hasRightCalculusOfFractions`,
  `CategoryTheory.MorphismProperty.isIso_map_iff_mem_of_isRightTwoOutOfSixSaturated`:
  two-out-of-six saturation characterizations of morphisms inverted under localization.
* `CategoryTheory.MorphismProperty.instHasLeftCalculusOfFractionsTop`,
  `CategoryTheory.MorphismProperty.instHasRightCalculusOfFractionsTop`,
  `CategoryTheory.MorphismProperty.isLocalizingClass_top_of_isWellCofiltered_of_isWellFiltered`,
  `CategoryTheory.MorphismProperty.isLocalizingClass_top_nat`,
  `CategoryTheory.MorphismProperty.not_isIso_homOfLE_nat_zero_one`,
  `CategoryTheory.MorphismProperty.hasLeftCalculusOfFractions_top_cospanPoset`,
  `CategoryTheory.MorphismProperty.not_hasRightCalculusOfFractions_top_cospanPoset`,
  `CategoryTheory.MorphismProperty.not_isLocalizingClass_top_cospanPoset`,
  `CategoryTheory.MorphismProperty.hasRightCalculusOfFractions_top_cospanPoset_op`,
  `CategoryTheory.MorphismProperty.not_hasLeftCalculusOfFractions_top_cospanPoset_op`:
  well-(co)filtered criteria, positive non-isomorphism witness on $(\mathbb{N}, \le)$, and
  dual one-sided sharpness witnesses on `CospanPoset` and `CospanPosetᵒᵖ`.

## References

* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete, Springer-Verlag, Berlin, 1967, `doi:10.1007/978-3-642-85844-4`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der Mathematischen
  Wissenschaften 332, Springer-Verlag, Berlin, 2006, `doi:10.1007/3-540-27950-4`.
* H. Krause, *Homological Theory of Representations*, Cambridge Studies in Advanced Mathematics
  195, Cambridge University Press, Cambridge, 2022, `doi:10.1017/9781108979108`.
* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239** (1996).
* Selcan Aksoy, *Composition of Roofs in Derived Category*, arXiv:1507.04685 (2015) (source
  licensed under CC0 1.0).

## Tags

category theory, localization, localizing class, calculus of fractions, left fractions,
right fractions, saturation
-/

public section

namespace CategoryTheory

open Category Limits PaperLib.CategoryTheory

universe v₁ u₁ v₂ u₂

namespace MorphismProperty

section LocalizingClass

variable {C : Type u₁} [Category.{v₁} C]

/-- A class of morphisms `W` in a category `C` is a **localizing class** (two-sided multiplicative
system in the sense of Krause and Verdier) if `W` is multiplicative (contains all identities and is
closed under composition), satisfies both the right and left Ore square-completion conditions, and
satisfies two-sided equalizer/coequalizer cancellation. -/
class IsLocalizingClass (W : MorphismProperty C) : Prop extends W.IsMultiplicative where
  /-- Right Ore condition: every cospan `B' ⟶ B ⟵ A` with `A ⟶ B` in `W` completes to a
  commutative square with `A' ⟶ B'` in `W`. -/
  ore_right : ∀ ⦃A B B' : C⦄ {f : A ⟶ B}, W f → ∀ (u : B' ⟶ B),
    ∃ (A' : C) (u' : A' ⟶ A) (f' : A' ⟶ B'), W f' ∧ f' ≫ u = u' ≫ f
  /-- Left Ore condition: every span `B ⟵ A ⟶ A''` with `A ⟶ B` in `W` completes to a
  commutative square with `A'' ⟶ B''` in `W`. -/
  ore_left : ∀ ⦃A B A'' : C⦄ {f : A ⟶ B}, W f → ∀ (v : A ⟶ A''),
    ∃ (B'' : C) (v'' : B ⟶ B'') (f'' : A'' ⟶ B''), W f'' ∧ v ≫ f'' = f ≫ v''
  /-- Left-to-right cancellation: parallel arrows equalized by precomposition with a morphism in
  `W` are equalized by postcomposition with a morphism in `W`. -/
  cancel_left : ∀ ⦃A' A B : C⦄ (f₁ f₂ : A ⟶ B) (h : A' ⟶ A),
    W h → h ≫ f₁ = h ≫ f₂ → ∃ (B'' : C) (k : B ⟶ B''), W k ∧ f₁ ≫ k = f₂ ≫ k
  /-- Right-to-left cancellation: parallel arrows equalized by postcomposition with a morphism in
  `W` are equalized by precomposition with a morphism in `W`. -/
  cancel_right : ∀ ⦃A B B'' : C⦄ (f₁ f₂ : A ⟶ B) (k : B ⟶ B''),
    W k → f₁ ≫ k = f₂ ≫ k → ∃ (A' : C) (h : A' ⟶ A), W h ∧ h ≫ f₁ = h ≫ f₂

/-- Fieldwise characterization of `CategoryTheory.MorphismProperty.IsLocalizingClass`. -/
theorem isLocalizingClass_iff (W : MorphismProperty C) :
    W.IsLocalizingClass ↔
      W.IsMultiplicative ∧
      (∀ ⦃A B B' : C⦄ {f : A ⟶ B}, W f → ∀ (u : B' ⟶ B),
        ∃ (A' : C) (u' : A' ⟶ A) (f' : A' ⟶ B'), W f' ∧ f' ≫ u = u' ≫ f) ∧
      (∀ ⦃A B A'' : C⦄ {f : A ⟶ B}, W f → ∀ (v : A ⟶ A''),
        ∃ (B'' : C) (v'' : B ⟶ B'') (f'' : A'' ⟶ B''), W f'' ∧ v ≫ f'' = f ≫ v'') ∧
      (∀ ⦃A' A B : C⦄ (f₁ f₂ : A ⟶ B) (h : A' ⟶ A),
        W h → h ≫ f₁ = h ≫ f₂ → ∃ (B'' : C) (k : B ⟶ B''), W k ∧ f₁ ≫ k = f₂ ≫ k) ∧
      (∀ ⦃A B B'' : C⦄ (f₁ f₂ : A ⟶ B) (k : B ⟶ B''),
        W k → f₁ ≫ k = f₂ ≫ k → ∃ (A' : C) (h : A' ⟶ A), W h ∧ h ≫ f₁ = h ≫ f₂) :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.ore_right, h.ore_left, h.cancel_left, h.cancel_right⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦
      { toIsMultiplicative := h₁
        ore_right := h₂
        ore_left := h₃
        cancel_left := h₄
        cancel_right := h₅ }⟩

/-- Every localizing class admits a Gabriel–Zisman left calculus of fractions. -/
instance instHasLeftCalculusOfFractionsOfIsLocalizingClass (W : MorphismProperty C)
    [hW : W.IsLocalizingClass] : W.HasLeftCalculusOfFractions where
  exists_leftFraction _ _ φ := by
    obtain ⟨B'', v'', f'', hf'', hfac⟩ := hW.ore_left φ.hs φ.f
    exact ⟨LeftFraction.mk v'' f'' hf'', hfac⟩
  ext _ _ _ f₁ f₂ s hs heq := by
    obtain ⟨Y', t, ht, heq'⟩ := hW.cancel_left f₁ f₂ s hs heq
    exact ⟨Y', t, ht, heq'⟩

/-- Every localizing class admits a Gabriel–Zisman right calculus of fractions. -/
instance instHasRightCalculusOfFractionsOfIsLocalizingClass (W : MorphismProperty C)
    [hW : W.IsLocalizingClass] : W.HasRightCalculusOfFractions where
  exists_rightFraction _ _ φ := by
    obtain ⟨A', u', f', hf', hfac⟩ := hW.ore_right φ.hs φ.f
    exact ⟨RightFraction.mk f' hf' u', hfac⟩
  ext _ _ _ f₁ f₂ s hs heq := by
    obtain ⟨X', t, ht, heq'⟩ := hW.cancel_right f₁ f₂ s hs heq
    exact ⟨X', t, ht, heq'⟩

/-- A morphism property admitting both a left calculus of fractions and a right calculus of
fractions is a localizing class. Declared as a `theorem` rather than an `instance` to avoid
typeclass search cycles with the projection instances. -/
theorem IsLocalizingClass.of_hasCalculusOfFractions {W : MorphismProperty C}
    [hL : W.HasLeftCalculusOfFractions] [hR : W.HasRightCalculusOfFractions] :
    W.IsLocalizingClass where
  ore_right {_ _ _ f} hf u := by
    obtain ⟨ψ, hfac⟩ := hR.exists_rightFraction (LeftFraction.mk u f hf)
    exact ⟨ψ.X', ψ.f, ψ.s, ψ.hs, hfac⟩
  ore_left {_ _ _ f} hf v := by
    obtain ⟨ψ, hfac⟩ := hL.exists_leftFraction (RightFraction.mk f hf v)
    exact ⟨ψ.Y', ψ.f, ψ.s, ψ.hs, hfac⟩
  cancel_left {_ _ _} f₁ f₂ h hh heq := by
    obtain ⟨B'', k, hk, heq'⟩ := hL.ext f₁ f₂ h hh heq
    exact ⟨B'', k, hk, heq'⟩
  cancel_right {_ _ _} f₁ f₂ k hk heq := by
    obtain ⟨A', h, hh, heq'⟩ := hR.ext f₁ f₂ k hk heq
    exact ⟨A', h, hh, heq'⟩

/-- A morphism property `W` is a localizing class if and only if it admits both a left calculus of
fractions and a right calculus of fractions. -/
@[grind =]
theorem isLocalizingClass_iff_hasCalculusOfFractions (W : MorphismProperty C) :
    W.IsLocalizingClass ↔ W.HasLeftCalculusOfFractions ∧ W.HasRightCalculusOfFractions :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsLocalizingClass.of_hasCalculusOfFractions⟩

/-- Two-sided cancellation equivalence in a localizing class: parallel morphisms `f₁, f₂ : A ⟶ B`
are equalized by precomposition with an arrow of `W` if and only if they are equalized by
postcomposition with an arrow of `W`. -/
theorem IsLocalizingClass.exists_precomp_iff_exists_postcomp {W : MorphismProperty C}
    [hW : W.IsLocalizingClass] {A B : C} (f₁ f₂ : A ⟶ B) :
    (∃ (A' : C) (h : A' ⟶ A), W h ∧ h ≫ f₁ = h ≫ f₂) ↔
      (∃ (B'' : C) (k : B ⟶ B''), W k ∧ f₁ ≫ k = f₂ ≫ k) :=
  ⟨fun ⟨_, h, hh, heq⟩ ↦ hW.cancel_left f₁ f₂ h hh heq,
    fun ⟨_, k, hk, heq⟩ ↦ hW.cancel_right f₁ f₂ k hk heq⟩

/-- Opposite permanence: if `W` is a localizing class on `C`, then `W.op` is a localizing class on
`Cᵒᵖ`. -/
instance instIsLocalizingClassOp (W : MorphismProperty C) [W.IsLocalizingClass] :
    W.op.IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- Unopposite permanence: if `W` is a localizing class on `Cᵒᵖ`, then `W.unop` is a localizing
class on `C`. -/
instance instIsLocalizingClassUnop (W : MorphismProperty Cᵒᵖ) [W.IsLocalizingClass] :
    W.unop.IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- `W.op` is a localizing class on `Cᵒᵖ` if and only if `W` is a localizing class on `C`. -/
theorem isLocalizingClass_op_iff (W : MorphismProperty C) :
    W.op.IsLocalizingClass ↔ W.IsLocalizingClass :=
  ⟨fun _ ↦ inferInstanceAs W.op.unop.IsLocalizingClass, fun _ ↦ inferInstance⟩

/-- `W.unop` is a localizing class on `C` if and only if `W` is a localizing class on `Cᵒᵖ`. -/
theorem isLocalizingClass_unop_iff (W : MorphismProperty Cᵒᵖ) :
    W.unop.IsLocalizingClass ↔ W.IsLocalizingClass :=
  ⟨fun _ ↦ inferInstanceAs W.unop.op.IsLocalizingClass, fun _ ↦ inferInstance⟩

/-- In any category `C`, the class of isomorphisms admits a left calculus of fractions. -/
instance instHasLeftCalculusOfFractionsIsomorphisms :
    (isomorphisms C).HasLeftCalculusOfFractions where
  exists_leftFraction _ _ φ :=
    have : IsIso φ.s := φ.hs
    ⟨LeftFraction.mk (inv φ.s ≫ φ.f) (𝟙 _) (isomorphisms.infer_property _), by simp⟩
  ext _ _ _ f₁ f₂ s hs heq :=
    have : IsIso s := hs
    ⟨_, 𝟙 _, isomorphisms.infer_property _, by simpa using (cancel_epi s).mp heq⟩

/-- In any category `C`, the class of isomorphisms admits a right calculus of fractions. -/
instance instHasRightCalculusOfFractionsIsomorphisms :
    (isomorphisms C).HasRightCalculusOfFractions where
  exists_rightFraction _ _ φ :=
    have : IsIso φ.s := φ.hs
    ⟨RightFraction.mk (𝟙 _) (isomorphisms.infer_property _) (φ.f ≫ inv φ.s), by simp⟩
  ext _ _ _ f₁ f₂ s hs heq :=
    have : IsIso s := hs
    ⟨_, 𝟙 _, isomorphisms.infer_property _, by simpa using (cancel_mono s).mp heq⟩

/-- In any category `C`, the class `MorphismProperty.isomorphisms C` of isomorphisms is a
localizing class. -/
instance instIsLocalizingClassIsomorphisms : (isomorphisms C).IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- Four-axiom Gabriel–Zisman characterization of a left calculus of fractions:
identities, closure under composition, left Ore square completion, and left coequalizing
cancellation. -/
theorem hasLeftCalculusOfFractions_iff (W : MorphismProperty C) :
    W.HasLeftCalculusOfFractions ↔
      (∀ X : C, W (𝟙 X)) ∧
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) ∧
      (∀ ⦃X' X Y : C⦄ (s : X' ⟶ X) (f : X' ⟶ Y), W s →
        ∃ (Y' : C) (f' : X ⟶ Y') (s' : Y ⟶ Y'), W s' ∧ s ≫ f' = f ≫ s') ∧
      (∀ ⦃X' X Y : C⦄ (f₁ f₂ : X ⟶ Y) (s : X' ⟶ X), W s → s ≫ f₁ = s ≫ f₂ →
        ∃ (Y' : C) (t : Y ⟶ Y'), W t ∧ f₁ ≫ t = f₂ ≫ t) := by
  constructor
  · intro h
    refine ⟨fun X ↦ h.id_mem X, fun _ _ _ f g hf hg ↦ h.comp_mem f g hf hg, ?_, ?_⟩
    · intro X' X Y s f hs
      obtain ⟨ψ, hψ⟩ := h.exists_leftFraction (RightFraction.mk s hs f)
      exact ⟨ψ.Y', ψ.f, ψ.s, ψ.hs, hψ.symm⟩
    · intro X' X Y f₁ f₂ s hs hcomm
      obtain ⟨Y', t, ht, heq⟩ := h.ext f₁ f₂ s hs hcomm
      exact ⟨Y', t, ht, heq⟩
  · rintro ⟨hid, hcomp, hore, hcancel⟩
    have : W.ContainsIdentities := ⟨hid⟩
    have : W.IsStableUnderComposition := ⟨fun f g hf hg ↦ hcomp f g hf hg⟩
    have : W.IsMultiplicative := ⟨⟩
    refine ⟨?_, ?_⟩
    · intro X Y φ
      obtain ⟨Y', f', s', hs', hcomm⟩ := hore φ.s φ.f φ.hs
      exact ⟨LeftFraction.mk f' s' hs', hcomm.symm⟩
    · intro X' X Y f₁ f₂ s hs hcomm
      obtain ⟨Y', t, ht, heq⟩ := hcancel f₁ f₂ s hs hcomm
      exact ⟨Y', t, ht, heq⟩

/-- Four-axiom Gabriel–Zisman characterization of a right calculus of fractions:
identities, closure under composition, right Ore square completion, and right equalizing
cancellation. -/
theorem hasRightCalculusOfFractions_iff (W : MorphismProperty C) :
    W.HasRightCalculusOfFractions ↔
      (∀ X : C, W (𝟙 X)) ∧
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) ∧
      (∀ ⦃X Y Y' : C⦄ (f : X ⟶ Y') (s : Y ⟶ Y'), W s →
        ∃ (X' : C) (s' : X' ⟶ X) (f' : X' ⟶ Y), W s' ∧ s' ≫ f = f' ≫ s) ∧
      (∀ ⦃X Y Y' : C⦄ (f₁ f₂ : X ⟶ Y) (s : Y ⟶ Y'), W s → f₁ ≫ s = f₂ ≫ s →
        ∃ (X' : C) (t : X' ⟶ X), W t ∧ t ≫ f₁ = t ≫ f₂) := by
  constructor
  · intro h
    refine ⟨fun X ↦ h.id_mem X, fun _ _ _ f g hf hg ↦ h.comp_mem f g hf hg, ?_, ?_⟩
    · intro X Y Y' f s hs
      obtain ⟨ψ, hψ⟩ := h.exists_rightFraction (LeftFraction.mk f s hs)
      exact ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hψ⟩
    · intro X Y Y' f₁ f₂ s hs hcomm
      obtain ⟨X', t, ht, heq⟩ := h.ext f₁ f₂ s hs hcomm
      exact ⟨X', t, ht, heq⟩
  · rintro ⟨hid, hcomp, hore, hcancel⟩
    have : W.ContainsIdentities := ⟨hid⟩
    have : W.IsStableUnderComposition := ⟨fun f g hf hg ↦ hcomp f g hf hg⟩
    have : W.IsMultiplicative := ⟨⟩
    refine ⟨?_, ?_⟩
    · intro X Y φ
      obtain ⟨X', s', f', hs', hcomm⟩ := hore φ.f φ.s φ.hs
      exact ⟨RightFraction.mk s' hs' f', hcomm⟩
    · intro X Y Y' f₁ f₂ s hs hcomm
      obtain ⟨X', t, ht, heq⟩ := hcancel f₁ f₂ s hs hcomm
      exact ⟨X', t, ht, heq⟩

private theorem hasLeftCalculusOfFractions_inverseImage_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso]
    (hW : W.HasLeftCalculusOfFractions) :
    (W.inverseImage e.functor).HasLeftCalculusOfFractions := by
  rw [hasLeftCalculusOfFractions_iff] at hW ⊢
  obtain ⟨hid, hcomp, hore, hcancel⟩ := hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    change W (e.functor.map (𝟙 X))
    rw [Functor.map_id]
    exact hid (e.functor.obj X)
  · intro X Y Z f g hf hg
    change W (e.functor.map (f ≫ g))
    rw [Functor.map_comp]
    exact hcomp _ _ hf hg
  · intro X' X Y s f hs
    obtain ⟨Z, f', s', hs', hcomm⟩ := hore (e.functor.map s) (e.functor.map f) hs
    let Y' : C := e.inverse.obj Z
    let f'' : X ⟶ Y' := e.functor.preimage (f' ≫ e.counitInv.app Z)
    let s'' : Y ⟶ Y' := e.functor.preimage (s' ≫ e.counitInv.app Z)
    refine ⟨Y', f'', s'', ?_, ?_⟩
    · change W (e.functor.map s'')
      rw [Functor.map_preimage]
      exact (W.cancel_right_of_respectsIso s' (e.counitInv.app Z)).2 hs'
    · apply e.functor.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
        ← Category.assoc, hcomm, Category.assoc]
  · intro X' X Y f₁ f₂ s hs hcomm
    have hcomm' : e.functor.map s ≫ e.functor.map f₁ = e.functor.map s ≫ e.functor.map f₂ := by
      rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
    obtain ⟨Z, t', ht', heq⟩ :=
      hcancel (e.functor.map f₁) (e.functor.map f₂) (e.functor.map s) hs hcomm'
    let Y' : C := e.inverse.obj Z
    let t : Y ⟶ Y' := e.functor.preimage (t' ≫ e.counitInv.app Z)
    refine ⟨Y', t, ?_, ?_⟩
    · change W (e.functor.map t)
      rw [Functor.map_preimage]
      exact (W.cancel_right_of_respectsIso t' (e.counitInv.app Z)).2 ht'
    · apply e.functor.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc, heq,
        Category.assoc]

private theorem inverseImage_inverse_functor_eq
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage e.functor).inverseImage e.inverse = W := by
  ext X Y f
  change W (e.functor.map (e.inverse.map f)) ↔ W f
  rw [e.fun_inv_map X Y f]
  rw [W.cancel_left_of_respectsIso (e.counit.app X),
    W.cancel_right_of_respectsIso f (e.counitInv.app Y)]

/-- Invariance of left calculus of fractions under categorical equivalences for
isomorphism-invariant morphism classes. -/
theorem hasLeftCalculusOfFractions_inverseImage_iff_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage e.functor).HasLeftCalculusOfFractions ↔ W.HasLeftCalculusOfFractions := by
  constructor
  · intro h
    have : (W.inverseImage e.functor).RespectsIso := inferInstance
    have hinv := hasLeftCalculusOfFractions_inverseImage_of_equivalence e.symm
      (W.inverseImage e.functor) h
    have heq : (W.inverseImage e.functor).inverseImage e.symm.functor = W :=
      inverseImage_inverse_functor_eq e W
    rwa [heq] at hinv
  · exact hasLeftCalculusOfFractions_inverseImage_of_equivalence e W

/-- Invariance of right calculus of fractions under categorical equivalences for
isomorphism-invariant morphism classes. -/
theorem hasRightCalculusOfFractions_inverseImage_iff_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage e.functor).HasRightCalculusOfFractions ↔ W.HasRightCalculusOfFractions := by
  have hop : (W.inverseImage e.functor).op = W.op.inverseImage e.op.functor := rfl
  constructor
  · intro _
    have hL : (W.op.inverseImage e.op.functor).HasLeftCalculusOfFractions := by
      rw [← hop]; infer_instance
    have : W.op.HasLeftCalculusOfFractions :=
      (hasLeftCalculusOfFractions_inverseImage_iff_of_equivalence e.op W.op).mp hL
    exact inferInstanceAs W.op.unop.HasRightCalculusOfFractions
  · intro _
    have : (W.op.inverseImage e.op.functor).HasLeftCalculusOfFractions :=
      (hasLeftCalculusOfFractions_inverseImage_iff_of_equivalence e.op W.op).mpr inferInstance
    have : (W.inverseImage e.functor).op.HasLeftCalculusOfFractions := by
      rwa [hop]
    exact inferInstanceAs (W.inverseImage e.functor).op.unop.HasRightCalculusOfFractions

/-- Invariance of two-sided localizing classes under categorical equivalences for
isomorphism-invariant morphism classes. -/
theorem isLocalizingClass_inverseImage_iff_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage e.functor).IsLocalizingClass ↔ W.IsLocalizingClass := by
  rw [isLocalizingClass_iff_hasCalculusOfFractions, isLocalizingClass_iff_hasCalculusOfFractions,
    hasLeftCalculusOfFractions_inverseImage_iff_of_equivalence e W,
    hasRightCalculusOfFractions_inverseImage_iff_of_equivalence e W]

end LocalizingClass

section AlgebraicAndHomologicalInstances

/-- Verdier's localizing class: for a triangulated subcategory `P` of a triangulated category `C`,
the class `P.trW` of morphisms whose cone belongs to `P` is a localizing class. -/
instance instIsLocalizingClassTrW {C : Type u₁} [Category.{v₁} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (P : ObjectProperty C) [P.IsTriangulated] :
    P.trW.IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- Gabriel–Serre localizing class: for a Serre class `P` in an abelian category `C`, the class
`P.isoModSerre` of morphisms whose kernel and cokernel belong to `P` is a localizing class. -/
instance instIsLocalizingClassIsoModSerre {C : Type u₁} [Category.{v₁} C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] :
    P.isoModSerre.IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- Quasi-isomorphisms in the homotopy category `HomotopyCategory C (ComplexShape.up ℤ)` of cochain
complexes over an abelian category `C` form a localizing class. -/
instance instIsLocalizingClassHomotopyCategoryQuasiIso {C : Type u₁} [Category.{v₁} C]
    [Abelian C] :
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).IsLocalizingClass := by
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  infer_instance

end AlgebraicAndHomologicalInstances

namespace RightFraction

section RightFractionCategory

variable {C : Type u₁} [Category.{v₁} C] {W : MorphismProperty C}

/-- Four-triangle common-refinement characterization of `RightFractionRel`: two right fractions
`z₁, z₂ : W.RightFraction X Y` are equivalent if and only if they are refined by a common right
fraction `(Z, s'', f'')` (`W s''`) via four commuting triangles `t₁ ≫ z₁.s = s''`,
`t₂ ≫ z₂.s = s''`, `t₁ ≫ z₁.f = f''`, and `t₂ ≫ z₂.f = f''`. -/
theorem rightFractionRel_iff_exists_roof {X Y : C} (z₁ z₂ : W.RightFraction X Y) :
    RightFractionRel z₁ z₂ ↔
      ∃ (Z : C) (t₁ : Z ⟶ z₁.X') (t₂ : Z ⟶ z₂.X') (s'' : Z ⟶ X) (f'' : Z ⟶ Y),
        W s'' ∧ t₁ ≫ z₁.s = s'' ∧ t₂ ≫ z₂.s = s'' ∧ t₁ ≫ z₁.f = f'' ∧ t₂ ≫ z₂.f = f'' where
  mp := fun ⟨Z, t₁, t₂, hs, hf, hw⟩ ↦
    ⟨Z, t₁, t₂, t₁ ≫ z₁.s, t₁ ≫ z₁.f, hw, rfl, hs.symm, rfl, hf.symm⟩
  mpr := fun ⟨Z, t₁, t₂, _, _, hw, hs₁, hs₂, hf₁, hf₂⟩ ↦
    ⟨Z, t₁, t₂, hs₁.trans hs₂.symm, hf₁.trans hf₂.symm, hs₁.symm ▸ hw⟩

/-- Auxiliary composition of right fractions `z₁ : W.RightFraction X Y` and
`z₂ : W.RightFraction Y Z` along a completing right fraction `z₃ : W.RightFraction z₁.X' z₂.X'`. -/
@[expose]
def comp₀ [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') : W.RightFraction X Z :=
  mk (z₃.s ≫ z₁.s) (W.comp_mem _ _ z₃.hs z₁.hs) (z₃.f ≫ z₂.f)

/-- Definitional unfolding of `CategoryTheory.MorphismProperty.RightFraction.comp₀`. -/
lemma comp₀_def [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') :
    z₁.comp₀ z₂ z₃ = mk (z₃.s ≫ z₁.s) (W.comp_mem _ _ z₃.hs z₁.hs) (z₃.f ≫ z₂.f) := rfl

@[simp, grind =]
lemma comp₀_X' [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') :
    (z₁.comp₀ z₂ z₃).X' = z₃.X' := rfl

@[simp, grind =]
lemma comp₀_s [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') :
    (z₁.comp₀ z₂ z₃).s = z₃.s ≫ z₁.s := rfl

@[simp, grind =]
lemma comp₀_f [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') :
    (z₁.comp₀ z₂ z₃).f = z₃.f ≫ z₂.f := rfl

/-- The right-fraction equivalence class of `z₁.comp₀ z₂ z₃` is independent of the choice of
completing right fraction `z₃` satisfying `z₃.s ≫ z₁.f = z₃.f ≫ z₂.s`. -/
theorem comp₀_rel [W.HasRightCalculusOfFractions] {X Y Z : C}
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ z₃' : W.RightFraction z₁.X' z₂.X')
    (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s) (h₃' : z₃'.s ≫ z₁.f = z₃'.f ≫ z₂.s) :
    RightFractionRel (z₁.comp₀ z₂ z₃) (z₁.comp₀ z₂ z₃') :=
  (leftFractionRel_op_iff _ _).mp
    (LeftFraction.comp₀_rel z₂.op z₁.op z₃.op z₃'.op
      (congrArg Quiver.Hom.op h₃) (congrArg Quiver.Hom.op h₃'))

/-- Compatibility of `RightFraction.map` with `RightFraction.comp₀` for any functor `L` inverting
`W`. -/
theorem map_comp_map_eq_map [W.HasRightCalculusOfFractions] {D : Type u₂} [Category.{v₂} D]
    {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s)
    (L : C ⥤ D) (hL : W.IsInvertedBy L) :
    z₁.map L hL ≫ z₂.map L hL = (z₁.comp₀ z₂ z₃).map L hL := by
  have : IsIso (L.map (z₁.comp₀ z₂ z₃).s) := hL _ (z₁.comp₀ z₂ z₃).hs
  rw [← cancel_epi (L.map (z₁.comp₀ z₂ z₃).s), map_s_comp_map]
  dsimp [comp₀]
  rw [L.map_comp, assoc, map_s_comp_map_assoc, ← L.map_comp_assoc, h₃,
    L.map_comp_assoc, map_s_comp_map, ← L.map_comp]

variable (W) in
/-- The morphisms in the constructed localized category for a morphism property `W` admitting a
right calculus of fractions are equivalence classes of right fractions modulo
`RightFractionRel`. -/
@[expose]
def Localization.Hom (X Y : C) :=
  Quot (RightFractionRel : W.RightFraction X Y → W.RightFraction X Y → Prop)

/-- The morphism in the constructed localized category represented by a right fraction `z`. -/
@[expose]
def Localization.Hom.mk {X Y : C} (z : W.RightFraction X Y) : Localization.Hom W X Y :=
  Quot.mk _ z

/-- Every morphism in `RightFraction.Localization.Hom W X Y` is represented by some right
fraction. -/
lemma Localization.Hom.mk_surjective {X Y : C} (f : Localization.Hom W X Y) :
    ∃ (z : W.RightFraction X Y), f = mk z := by
  obtain ⟨z⟩ := f
  exact ⟨z, rfl⟩

/-- Evaluation of a right-fraction morphism class `f : Localization.Hom W X Y` along a functor
`F : C ⥤ E` inverting `W`. -/
@[expose]
noncomputable def Localization.Hom.map {E : Type*} [Category* E] {X Y : C}
    (f : Localization.Hom W X Y) (F : C ⥤ E) (hF : W.IsInvertedBy F) :
    F.obj X ⟶ F.obj Y :=
  Quot.lift (fun z ↦ RightFraction.map z F hF) (by
    intro a₁ a₂ ⟨Z, t₁, t₂, hst, hft, h⟩
    have : IsIso (F.map (t₁ ≫ a₁.s)) := hF _ h
    rw [← cancel_epi (F.map (t₁ ≫ a₁.s))]
    calc F.map (t₁ ≫ a₁.s) ≫ RightFraction.map a₁ F hF
      _ = F.map t₁ ≫ F.map a₁.s ≫ RightFraction.map a₁ F hF := by rw [F.map_comp, assoc]
      _ = F.map (t₁ ≫ a₁.f) := by rw [map_s_comp_map, ← F.map_comp]
      _ = F.map (t₂ ≫ a₂.f) := by rw [hft]
      _ = F.map t₂ ≫ F.map a₂.s ≫ RightFraction.map a₂ F hF := by
            rw [F.map_comp, ← map_s_comp_map]
      _ = F.map (t₁ ≫ a₁.s) ≫ RightFraction.map a₂ F hF := by
            rw [← assoc, ← F.map_comp, ← hst]) f

@[simp]
lemma Localization.Hom.map_mk {E : Type*} [Category* E] {X Y : C}
    (f : W.RightFraction X Y) (F : C ⥤ E) (hF : W.IsInvertedBy F) :
    Localization.Hom.map (Localization.Hom.mk f) F hF = RightFraction.map f F hF := rfl

private def toOpHom {X Y : C} :
    Localization.Hom W X Y →
      LeftFraction.Localization.Hom W.op (Opposite.op Y) (Opposite.op X) :=
  Quot.lift (fun z ↦ LeftFraction.Localization.Hom.mk z.op)
    (fun _ _ h ↦ Quot.sound h.op)

private def ofOpHom {X Y : C} :
    LeftFraction.Localization.Hom W.op (Opposite.op Y) (Opposite.op X) →
      Localization.Hom W X Y :=
  Quot.lift (fun z ↦ Localization.Hom.mk z.unop)
    (fun _ _ h ↦ Quot.sound h.unop)

private lemma ofOpHom_toOpHom {X Y : C} (f : Localization.Hom W X Y) :
    ofOpHom (toOpHom f) = f := by
  obtain ⟨_, rfl⟩ := Localization.Hom.mk_surjective f
  rfl

private lemma toOpHom_injective {X Y : C} {f₁ f₂ : Localization.Hom W X Y}
    (h : toOpHom f₁ = toOpHom f₂) : f₁ = f₂ := by
  rw [← ofOpHom_toOpHom f₁, ← ofOpHom_toOpHom f₂, h]

variable [W.HasRightCalculusOfFractions]

/-- Auxiliary composition of two right fractions `z₁ : W.RightFraction X Y` and
`z₂ : W.RightFraction Y Z` in `RightFraction.Localization.Hom W X Z` via a chosen completing
right fraction. -/
@[expose]
noncomputable def comp {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    Localization.Hom W X Z :=
  Localization.Hom.mk (z₁.comp₀ z₂ (LeftFraction.mk z₁.f z₂.s z₂.hs).rightFraction)

/-- Definitional unfolding of `CategoryTheory.MorphismProperty.RightFraction.comp`. -/
lemma comp_def {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    z₁.comp z₂ =
      Localization.Hom.mk (z₁.comp₀ z₂ (LeftFraction.mk z₁.f z₂.s z₂.hs).rightFraction) := rfl

/-- Characterization of `z₁.comp z₂` via any completing right fraction `z₃` satisfying
`z₃.s ≫ z₁.f = z₃.f ≫ z₂.s`. -/
theorem comp_eq {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s) :
    z₁.comp z₂ = Localization.Hom.mk (z₁.comp₀ z₂ z₃) :=
  Quot.sound (comp₀_rel z₁ z₂ _ z₃ (LeftFraction.rightFraction_fac _) h₃)

private lemma toOpHom_comp {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    toOpHom (z₁.comp z₂) =
      LeftFraction.Localization.Hom.comp
        (LeftFraction.Localization.Hom.mk z₂.op)
        (LeftFraction.Localization.Hom.mk z₁.op) := by
  let z₃ := (LeftFraction.mk z₁.f z₂.s z₂.hs).rightFraction
  have h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s := LeftFraction.rightFraction_fac _
  exact (LeftFraction.comp_eq z₂.op z₁.op z₃.op (congrArg Quiver.Hom.op h₃)).symm

/-- Right-congruence of `RightFraction.comp` with respect to `RightFractionRel`. -/
lemma comp_congr_right {X Y Z : C} (a : W.RightFraction X Y) (b₁ b₂ : W.RightFraction Y Z)
    (h : RightFractionRel b₁ b₂) : a.comp b₁ = a.comp b₂ := by
  apply toOpHom_injective
  have hb : LeftFraction.Localization.Hom.mk b₁.op = LeftFraction.Localization.Hom.mk b₂.op :=
    Quot.sound h.op
  rw [toOpHom_comp, toOpHom_comp, hb]

/-- Left-congruence of `RightFraction.comp` with respect to `RightFractionRel`. -/
lemma comp_congr_left {X Y Z : C} (a₁ a₂ : W.RightFraction X Y) (b : W.RightFraction Y Z)
    (h : RightFractionRel a₁ a₂) : a₁.comp b = a₂.comp b := by
  apply toOpHom_injective
  have ha : LeftFraction.Localization.Hom.mk a₁.op = LeftFraction.Localization.Hom.mk a₂.op :=
    Quot.sound h.op
  rw [toOpHom_comp, toOpHom_comp, ha]

namespace Localization

/-- Composition of morphisms in the constructed localized category for a morphism property admitting
a right calculus of fractions. -/
@[expose]
noncomputable def Hom.comp {X Y Z : C} (z₁ : Hom W X Y) (z₂ : Hom W Y Z) : Hom W X Z :=
  Quot.lift₂ (fun a b ↦ a.comp b) comp_congr_right comp_congr_left z₁ z₂

/-- Evaluation of `Hom.comp` on quotient representatives. -/
lemma Hom.comp_eq {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    Hom.comp (mk z₁) (mk z₂) = z₁.comp z₂ := rfl

private lemma toOpHom_homComp {X Y Z : C} (f₁ : Hom W X Y) (f₂ : Hom W Y Z) :
    toOpHom (Hom.comp f₁ f₂) =
      LeftFraction.Localization.Hom.comp (toOpHom f₂) (toOpHom f₁) := by
  obtain ⟨z₁, rfl⟩ := Hom.mk_surjective f₁
  obtain ⟨z₂, rfl⟩ := Hom.mk_surjective f₂
  exact toOpHom_comp z₁ z₂

/-- Associativity of `Hom.comp` on `RightFraction.Localization.Hom`. -/
lemma Hom.comp_assoc {X₁ X₂ X₃ X₄ : C}
    (f₁ : Hom W X₁ X₂) (f₂ : Hom W X₂ X₃) (f₃ : Hom W X₃ X₄) :
    Hom.comp (Hom.comp f₁ f₂) f₃ = Hom.comp f₁ (Hom.comp f₂ f₃) := by
  apply toOpHom_injective
  rw [toOpHom_homComp, toOpHom_homComp, toOpHom_homComp, toOpHom_homComp]
  let g₃ : (LeftFraction.Localization.Q W.op).obj (Opposite.op X₄) ⟶
    (LeftFraction.Localization.Q W.op).obj (Opposite.op X₃) := toOpHom f₃
  let g₂ : (LeftFraction.Localization.Q W.op).obj (Opposite.op X₃) ⟶
    (LeftFraction.Localization.Q W.op).obj (Opposite.op X₂) := toOpHom f₂
  let g₁ : (LeftFraction.Localization.Q W.op).obj (Opposite.op X₂) ⟶
    (LeftFraction.Localization.Q W.op).obj (Opposite.op X₁) := toOpHom f₁
  exact (Category.assoc g₃ g₂ g₁).symm

end Localization

/-- The constructed localized category $\mathcal{C}_{\mathrm{rf}}[W^{-1}]$ for a morphism property
`W` admitting a right calculus of fractions, with the same objects as `C` and morphisms given by
equivalence classes of right fractions. -/
@[expose]
def Localization (W : MorphismProperty C) : Type u₁ :=
  Function.const (MorphismProperty C) C W

namespace Localization

/-- Category structure on `RightFraction.Localization W` when `W` admits a right calculus of
fractions. -/
noncomputable instance instCategory : Category (Localization W) where
  Hom X Y := Hom W X Y
  id _ := Hom.mk (ofHom W (𝟙 _))
  comp f g := f.comp g
  comp_id := by
    rintro (X Y : C) f
    obtain ⟨z, rfl⟩ := Hom.mk_surjective f
    rw [Hom.comp_eq,
      comp_eq z (ofHom W (𝟙 Y)) (ofHom W z.f) ((id_comp z.f).trans (comp_id z.f).symm)]
    cases z
    simp [comp₀, ofHom]
  id_comp := by
    rintro (X Y : C) f
    obtain ⟨z, rfl⟩ := Hom.mk_surjective f
    rw [Hom.comp_eq, comp_eq (ofHom W (𝟙 X)) z (ofInv z.s z.hs)
      ((comp_id z.s).trans (id_comp z.s).symm)]
    cases z
    simp [comp₀, ofHom, ofInv]
  assoc := fun {_ _ _ _ : C} f₁ f₂ f₃ ↦ Hom.comp_assoc f₁ f₂ f₃

variable (W) in
/-- The canonical localization functor $Q_{\mathrm{rf}} : \mathcal{C} \to
\mathcal{C}_{\mathrm{rf}}[W^{-1}]$ into the constructed right-fraction category, acting as the
identity on objects and sending $f : X \to Y$ to $[(\mathrm{id}_X, f)]$. -/
@[expose, simps obj]
noncomputable def Q : C ⥤ Localization W where
  obj X := X
  map f := Hom.mk (ofHom W f)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    change Hom.mk (ofHom W (f ≫ g)) = Hom.comp (Hom.mk (ofHom W f)) (Hom.mk (ofHom W g))
    rw [Hom.comp_eq,
      comp_eq (ofHom W f) (ofHom W g) (ofHom W f) ((id_comp f).trans (comp_id f).symm)]
    simp [comp₀, ofHom]

/-- The morphism `(Q W).obj X ⟶ (Q W).obj Y` in `RightFraction.Localization W` induced by a right
fraction `f : W.RightFraction X Y`. -/
noncomputable abbrev homMk {X Y : C} (f : W.RightFraction X Y) : (Q W).obj X ⟶ (Q W).obj Y :=
  Hom.mk f

/-- Identification of `homMk` with `Hom.mk`. -/
lemma homMk_eq_hom_mk {X Y : C} (f : W.RightFraction X Y) : homMk f = Hom.mk f := rfl

variable (W) in
/-- Morphism action of `RightFraction.Localization.Q` via `RightFraction.ofHom`. -/
lemma Q_map {X Y : C} (f : X ⟶ Y) : (Q W).map f = homMk (ofHom W f) := rfl

/-- Composition of `homMk z₁` and `homMk z₂` in `RightFraction.Localization W` via any completing
right fraction `z₃` satisfying `z₃.s ≫ z₁.f = z₃.f ≫ z₂.s`. -/
theorem homMk_comp_homMk {X Y Z : C} (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s) :
    homMk z₁ ≫ homMk z₂ = homMk (z₁.comp₀ z₂ z₃) :=
  comp_eq z₁ z₂ z₃ h₃

/-- Equivalent right fractions induce the same morphism in `RightFraction.Localization W`. -/
lemma homMk_eq_of_rightFractionRel {X Y : C} (z₁ z₂ : W.RightFraction X Y)
    (h : RightFractionRel z₁ z₂) :
    homMk z₁ = homMk z₂ :=
  Quot.sound h

/-- Two right fractions induce the same morphism in `RightFraction.Localization W` if and only if
they satisfy `RightFractionRel`. -/
lemma homMk_eq_iff_rightFractionRel {X Y : C} (z₁ z₂ : W.RightFraction X Y) :
    homMk z₁ = homMk z₂ ↔ RightFractionRel z₁ z₂ :=
  @Equivalence.quot_mk_eq_iff _ _ (equivalenceRightFractionRel X Y) _ _

/-- The formal inverse $Q_{\mathrm{rf}}(s)^{-1} = [(s, \mathrm{id}_X)]$ in
`RightFraction.Localization W` of a morphism `s : X ⟶ Y` belonging to `W`. -/
@[expose]
noncomputable def Qinv {X Y : C} (s : X ⟶ Y) (hs : W s) : (Q W).obj Y ⟶ (Q W).obj X :=
  homMk (ofInv s hs)

/-- Definitional unfolding of `CategoryTheory.MorphismProperty.RightFraction.Localization.Qinv`. -/
lemma Qinv_def {X Y : C} (s : X ⟶ Y) (hs : W s) :
    Qinv s hs = homMk (ofInv s hs) := rfl

/-- Decomposition of an arbitrary right fraction `mk s hs f` (`s : X' ⟶ X` in `W`, `f : X' ⟶ Y`) as
`Qinv s hs ≫ (Q W).map f` in `RightFraction.Localization W`. -/
theorem Qinv_comp_Q_map {X' X Y : C} (s : X' ⟶ X) (hs : W s) (f : X' ⟶ Y) :
    Qinv s hs ≫ (Q W).map f = homMk (mk s hs f) :=
  (homMk_comp_homMk (ofInv s hs) (ofHom W f) (ofHom W (𝟙 X')) rfl).trans
    (congrArg homMk (by simp [comp₀, ofInv, ofHom]))

/-- The isomorphism `(Q W).obj X ≅ (Q W).obj Y` in `RightFraction.Localization W` induced by a
morphism `s : X ⟶ Y` in `W`. -/
@[expose, simps]
noncomputable def Qiso {X Y : C} (s : X ⟶ Y) (hs : W s) : (Q W).obj X ≅ (Q W).obj Y where
  hom := (Q W).map s
  inv := Qinv s hs
  hom_inv_id :=
    (homMk_comp_homMk (ofHom W s) (ofInv s hs) (ofHom W (𝟙 X)) rfl).trans <|
      homMk_eq_of_rightFractionRel _ _ ⟨X, 𝟙 X, 𝟙 X,
        by simp [Q, comp₀, ofHom, ofInv],
        by simp [Q, comp₀, ofHom, ofInv],
        by simpa [comp₀, ofHom, ofInv] using W.id_mem X⟩
  inv_hom_id :=
    (Qinv_comp_Q_map s hs s).trans <|
      homMk_eq_of_rightFractionRel _ _ ⟨X, 𝟙 X, s,
        by simp [Q, ofHom],
        by simp [Q, ofHom],
        by simpa using hs⟩

@[reassoc (attr := simp)]
lemma Qiso_hom_inv_id {X Y : C} (s : X ⟶ Y) (hs : W s) :
    (Q W).map s ≫ Qinv s hs = 𝟙 _ :=
  (Qiso s hs).hom_inv_id

@[reassoc (attr := simp)]
lemma Qiso_inv_hom_id {X Y : C} (s : X ⟶ Y) (hs : W s) :
    Qinv s hs ≫ (Q W).map s = 𝟙 _ :=
  (Qiso s hs).inv_hom_id

/-- Every formal inverse `Qinv s hs` is an isomorphism in `RightFraction.Localization W`. -/
instance instIsIsoQinv {X Y : C} (s : X ⟶ Y) (hs : W s) : IsIso (Qinv s hs) :=
  inferInstanceAs <| IsIso (Qiso s hs).inv

section UniversalProperty

variable {E : Type*} [Category* E]

namespace StrictUniversalPropertyFixedTarget

variable (W) in
/-- The localization functor `Q W` inverts every morphism in `W`. -/
lemma inverts : W.IsInvertedBy (Q W) := fun _ _ s hs ↦
  inferInstanceAs <| IsIso (Qiso s hs).hom

/-- The functor `RightFraction.Localization W ⥤ E` induced by a functor `F : C ⥤ E` inverting `W`,
when `W` admits a right calculus of fractions. -/
@[expose]
noncomputable def lift (F : C ⥤ E) (hF : W.IsInvertedBy F) :
    Localization W ⥤ E where
  obj X := F.obj X
  map {_ _ : C} f := f.map F hF
  map_id := fun (X : C) ↦ by
    change (Hom.mk (ofHom W (𝟙 X))).map F hF = 𝟙 (F.obj X)
    rw [Hom.map_mk, map_ofHom, F.map_id]
  map_comp := by
    rintro (X Y Z : C) f g
    obtain ⟨z₁, rfl⟩ := Hom.mk_surjective f
    obtain ⟨z₂, rfl⟩ := Hom.mk_surjective g
    let z₃ := (LeftFraction.mk z₁.f z₂.s z₂.hs).rightFraction
    have h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s := LeftFraction.rightFraction_fac _
    change (z₁.comp z₂).map F hF = (Hom.mk z₁).map F hF ≫ (Hom.mk z₂).map F hF
    rw [comp_eq z₁ z₂ z₃ h₃, Hom.map_mk, Hom.map_mk, Hom.map_mk,
      map_comp_map_eq_map z₁ z₂ z₃ h₃ F hF]

/-- Strict factorization `Q W ⋙ lift F hF = F` of any `W`-inverting functor `F`. -/
lemma fac (F : C ⥤ E) (hF : W.IsInvertedBy F) : Q W ⋙ lift F hF = F :=
  Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ by
    change (Hom.mk (ofHom W f)).map F hF = 𝟙 (F.obj X) ≫ F.map f ≫ 𝟙 (F.obj Y)
    rw [Hom.map_mk, map_ofHom, id_comp, comp_id])

/-- Uniqueness of functors out of `RightFraction.Localization W` after precomposition with `Q W`. -/
lemma uniq (F₁ F₂ : Localization W ⥤ E) (h : Q W ⋙ F₁ = Q W ⋙ F₂) : F₁ = F₂ :=
  Functor.ext (fun (X : C) ↦ Functor.congr_obj h X) (by
    rintro (X Y : C) f
    obtain ⟨z, rfl⟩ := Hom.mk_surjective f
    have hz : (Hom.mk z : (Q W).obj X ⟶ (Q W).obj Y) = Qinv z.s z.hs ≫ (Q W).map z.f :=
      (Qinv_comp_Q_map z.s z.hs z.f).symm
    change F₁.map (Hom.mk z : (Q W).obj X ⟶ (Q W).obj Y) =
      eqToHom (Functor.congr_obj h X) ≫
        F₂.map (Hom.mk z : (Q W).obj X ⟶ (Q W).obj Y) ≫
        eqToHom (Functor.congr_obj h Y).symm
    rw [hz, F₁.map_comp, F₂.map_comp]
    have hf : F₁.map ((Q W).map z.f) =
        eqToHom (Functor.congr_obj h z.X') ≫ F₂.map ((Q W).map z.f) ≫
          eqToHom (Functor.congr_obj h Y).symm :=
      Functor.congr_hom h z.f
    have hinv : F₁.map (Qinv z.s z.hs) =
        eqToHom (Functor.congr_obj h X) ≫ F₂.map (Qinv z.s z.hs) ≫
          eqToHom (Functor.congr_obj h z.X').symm := by
      have : IsIso ((Q W).map z.s) := inverts W _ z.hs
      rw [← cancel_epi (F₁.map ((Q W).map z.s)), ← F₁.map_comp, Qiso_hom_inv_id, F₁.map_id]
      have hs' : F₁.map ((Q W).map z.s) =
          eqToHom (Functor.congr_obj h z.X') ≫ F₂.map ((Q W).map z.s) ≫
            eqToHom (Functor.congr_obj h X).symm :=
        Functor.congr_hom h z.s
      rw [hs', assoc, assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, ← F₂.map_comp_assoc,
        Qiso_hom_inv_id, F₂.map_id, id_comp, eqToHom_trans, eqToHom_refl]
    rw [hinv, hf, assoc, assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, assoc])

end StrictUniversalPropertyFixedTarget

variable (W) in
open StrictUniversalPropertyFixedTarget in
/-- Strict universal property of categorical localization for `RightFraction.Localization.Q W` when
`W` admits a right calculus of fractions. -/
@[expose]
noncomputable def strictUniversalPropertyFixedTarget (E : Type*) [Category* E] :
    CategoryTheory.Localization.StrictUniversalPropertyFixedTarget (Q W) W E where
  inverts := inverts W
  lift := lift
  fac := fac
  uniq := uniq

/-- Every functor `F : C ⥤ E` inverting `W` factors strictly and uniquely through
`RightFraction.Localization.Q W`. -/
theorem existsUnique_lift (F : C ⥤ E) (hF : W.IsInvertedBy F) :
    ∃! (G : Localization W ⥤ E), Q W ⋙ G = F :=
  ⟨StrictUniversalPropertyFixedTarget.lift F hF,
    StrictUniversalPropertyFixedTarget.fac F hF,
    fun G hG ↦ StrictUniversalPropertyFixedTarget.uniq G _
      (hG.trans (StrictUniversalPropertyFixedTarget.fac F hF).symm)⟩

/-- The canonical functor `RightFraction.Localization.Q W` is a categorical localization of `C` at
`W` whenever `W` admits a right calculus of fractions. -/
instance instIsLocalizationQ : (Q W).IsLocalization W :=
  Functor.IsLocalization.mk' _ _
    (strictUniversalPropertyFixedTarget W _)
    (strictUniversalPropertyFixedTarget W _)

end UniversalProperty

/-- Precomposing `homMk f` with `(Q W).map f.s` recovers `(Q W).map f.f`. -/
lemma Q_map_comp_homMk {X Y : C} (f : W.RightFraction X Y) :
    (Q W).map f.s ≫ homMk f = (Q W).map f.f := by
  rw [← Qinv_comp_Q_map f.s f.hs f.f, Qiso_hom_inv_id_assoc]

/-- Agreement of `homMk f` with `RightFraction.map` along `RightFraction.Localization.Q W`. -/
lemma homMk_eq {X Y : C} (f : W.RightFraction X Y) :
    homMk f = RightFraction.map f (Q W) (CategoryTheory.Localization.inverts _ W) := by
  rw [← Qinv_comp_Q_map f.s f.hs f.f, ← cancel_epi ((Q W).map f.s),
    Qiso_hom_inv_id_assoc, map_s_comp_map]

/-- Two right fractions evaluate to the same morphism under `RightFraction.Localization.Q W` if and
only if they satisfy `RightFractionRel`. -/
lemma map_eq_iff {X Y : C} (f g : W.RightFraction X Y) :
    RightFraction.map f (Q W) (CategoryTheory.Localization.inverts _ _) =
        RightFraction.map g (Q W) (CategoryTheory.Localization.inverts _ _) ↔
      RightFractionRel f g := by
  rw [← homMk_eq f, ← homMk_eq g, homMk_eq_iff_rightFractionRel]

private theorem existsUnique_isoWhiskerLeft_of_isLocalization
    {C : Type u₁} [Category.{v₁} C] {D : Type u₁} [Category D]
    {E : Type u₂} [Category.{v₂} E] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (G₁ G₂ : D ⥤ E) (e : L ⋙ G₁ ≅ L ⋙ G₂) :
    ∃! (η : G₁ ≅ G₂), Functor.isoWhiskerLeft L η = e := by
  let ff := CategoryTheory.Localization.fullyFaithfulWhiskeringLeft L W E
  let η : G₁ ≅ G₂ := ff.preimageIso e
  have hη : Functor.isoWhiskerLeft L η = e := by
    ext X
    exact congrArg (fun τ : L ⋙ G₁ ⟶ L ⋙ G₂ ↦ τ.app X) (ff.map_preimage e.hom)
  refine ⟨η, hη, fun η' hη' ↦ ?_⟩
  apply Iso.ext
  apply CategoryTheory.Localization.natTrans_ext L W
  intro X
  exact (congrArg (fun i : L ⋙ G₁ ≅ L ⋙ G₂ ↦ i.hom.app X) hη').trans
    (congrArg (fun i : L ⋙ G₁ ≅ L ⋙ G₂ ↦ i.hom.app X) hη).symm

/-- Full Gabriel–Zisman universal property of the constructed right-fraction category
`RightFraction.Localization W` and its canonical localization functor `Q W`:
inversion of `W`, strict 1-universal factorization, unique lifting of natural isomorphisms, and
the full 2-universal equivalence. -/
theorem universalProperty (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    (E : Type u₂) [Category.{v₂} E] :
    let Q := RightFraction.Localization.Q W
    W.IsInvertedBy Q ∧
      (∀ (F : C ⥤ E), W.IsInvertedBy F →
        ∃! (G : RightFraction.Localization W ⥤ E), Q ⋙ G = F) ∧
      (∀ (G₁ G₂ : RightFraction.Localization W ⥤ E)
        (e : Q ⋙ G₁ ≅ Q ⋙ G₂),
        ∃! (η : G₁ ≅ G₂), Functor.isoWhiskerLeft Q η = e) ∧
      (((Functor.whiskeringLeft C
            (RightFraction.Localization W) E).obj Q).Full ∧
        ((Functor.whiskeringLeft C
            (RightFraction.Localization W) E).obj Q).Faithful ∧
        (CategoryTheory.Localization.whiskeringLeftFunctor Q W E).IsEquivalence) :=
  ⟨StrictUniversalPropertyFixedTarget.inverts W, fun F hF ↦ existsUnique_lift F hF,
    existsUnique_isoWhiskerLeft_of_isLocalization (Q W) W,
    ⟨CategoryTheory.Localization.full_whiskeringLeft (Q W) W E,
      CategoryTheory.Localization.faithful_whiskeringLeft (Q W) W E, inferInstance⟩⟩

end Localization

/-- Left unit law for `RightFraction.comp₀` with `RightFraction.ofHom W (𝟙 X)`. -/
theorem comp₀_ofHom_id_left {X Y : C} (z : W.RightFraction X Y)
    (w : W.RightFraction (ofHom W (𝟙 X)).X' z.X')
    (hw : w.s ≫ (ofHom W (𝟙 X)).f = w.f ≫ z.s) :
    RightFractionRel ((ofHom W (𝟙 X)).comp₀ z w) z := by
  rw [← Localization.homMk_eq_iff_rightFractionRel,
    ← Localization.homMk_comp_homMk (ofHom W (𝟙 X)) z w hw]
  exact Category.id_comp (Localization.homMk z)

/-- Right unit law for `RightFraction.comp₀` with `RightFraction.ofHom W (𝟙 Y)`. -/
theorem comp₀_ofHom_id_right {X Y : C} (z : W.RightFraction X Y)
    (w : W.RightFraction z.X' (ofHom W (𝟙 Y)).X')
    (hw : w.s ≫ z.f = w.f ≫ (ofHom W (𝟙 Y)).s) :
    RightFractionRel (z.comp₀ (ofHom W (𝟙 Y)) w) z := by
  rw [← Localization.homMk_eq_iff_rightFractionRel,
    ← Localization.homMk_comp_homMk z (ofHom W (𝟙 Y)) w hw]
  exact Category.comp_id (Localization.homMk z)

/-- Right-fraction composition `comp₀` respects `RightFractionRel` in both arguments independently
of the choice of completing right Ore squares. -/
theorem comp₀_rel_congr {X Y Z : C}
    {z₁ z₁' : W.RightFraction X Y} {z₂ z₂' : W.RightFraction Y Z}
    (h₁ : RightFractionRel z₁ z₁') (h₂ : RightFractionRel z₂ z₂')
    (z₃ : W.RightFraction z₁.X' z₂.X') (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s)
    (z₃' : W.RightFraction z₁'.X' z₂'.X') (h₃' : z₃'.s ≫ z₁'.f = z₃'.f ≫ z₂'.s) :
    RightFractionRel (z₁.comp₀ z₂ z₃) (z₁'.comp₀ z₂' z₃') := by
  rw [← Localization.homMk_eq_iff_rightFractionRel,
    ← Localization.homMk_comp_homMk z₁ z₂ z₃ h₃,
    ← Localization.homMk_comp_homMk z₁' z₂' z₃' h₃',
    Localization.homMk_eq_of_rightFractionRel z₁ z₁' h₁,
    Localization.homMk_eq_of_rightFractionRel z₂ z₂' h₂]

/-- Associativity of `RightFraction.comp₀` up to `RightFractionRel` for any compatible choices of
right Ore completion squares. -/
theorem comp₀_assoc {X₁ X₂ X₃ X₄ : C}
    (z₁ : W.RightFraction X₁ X₂) (z₂ : W.RightFraction X₂ X₃) (z₃ : W.RightFraction X₃ X₄)
    (z₁₂ : W.RightFraction z₁.X' z₂.X') (h₁₂ : z₁₂.s ≫ z₁.f = z₁₂.f ≫ z₂.s)
    (z₂₃ : W.RightFraction z₂.X' z₃.X') (h₂₃ : z₂₃.s ≫ z₂.f = z₂₃.f ≫ z₃.s)
    (wL : W.RightFraction (z₁.comp₀ z₂ z₁₂).X' z₃.X')
    (hwL : wL.s ≫ (z₁.comp₀ z₂ z₁₂).f = wL.f ≫ z₃.s)
    (wR : W.RightFraction z₁.X' (z₂.comp₀ z₃ z₂₃).X')
    (hwR : wR.s ≫ z₁.f = wR.f ≫ (z₂.comp₀ z₃ z₂₃).s) :
    RightFractionRel ((z₁.comp₀ z₂ z₁₂).comp₀ z₃ wL) (z₁.comp₀ (z₂.comp₀ z₃ z₂₃) wR) := by
  rw [← Localization.homMk_eq_iff_rightFractionRel,
    ← Localization.homMk_comp_homMk _ z₃ wL hwL,
    ← Localization.homMk_comp_homMk z₁ z₂ z₁₂ h₁₂,
    Category.assoc,
    Localization.homMk_comp_homMk z₂ z₃ z₂₃ h₂₃,
    Localization.homMk_comp_homMk z₁ _ wR hwR]

end RightFractionCategory

namespace Localization

/-- Whenever `⊤ : MorphismProperty C` admits a right calculus of fractions, the constructed
right-fraction category `RightFraction.Localization (⊤ : MorphismProperty C)` is a groupoid. -/
instance instIsGroupoidTop {C : Type u₁} [Category.{v₁} C]
    [(⊤ : MorphismProperty C).HasRightCalculusOfFractions] :
    IsGroupoid (Localization (⊤ : MorphismProperty C)) where
  all_isIso := by
    rintro (X Y : C) f
    obtain ⟨z, rfl⟩ := Hom.mk_surjective f
    have : IsIso ((Q (⊤ : MorphismProperty C)).map z.f) :=
      StrictUniversalPropertyFixedTarget.inverts ⊤ z.f trivial
    change IsIso (homMk z)
    rw [← Qinv_comp_Q_map z.s z.hs z.f]
    infer_instance

/-- Whenever `⊤ : MorphismProperty C` admits a right calculus of fractions and every morphism in
`C` is an epimorphism, the localization functor `RightFraction.Localization.Q ⊤` is faithful. -/
instance instFaithfulQTop {C : Type u₁} [Category.{v₁} C]
    [(⊤ : MorphismProperty C).HasRightCalculusOfFractions]
    [∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u] :
    (Q (⊤ : MorphismProperty C)).Faithful where
  map_injective {_ _} f g hfg := by
    obtain ⟨_, s, _, hs⟩ := (map_eq_iff_precomp (Q (⊤ : MorphismProperty C)) ⊤ f g).mp hfg
    exact (cancel_epi s).mp hs

end Localization

end RightFraction

namespace LeftFraction

section LeftFractionLaws

variable {C : Type u₁} [Category.{v₁} C] {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]

/-- Left unit law for `LeftFraction.comp₀` with `LeftFraction.ofHom W (𝟙 X)`. -/
theorem comp₀_ofHom_id_left {X Y : C} (z : W.LeftFraction X Y)
    (w : W.LeftFraction (ofHom W (𝟙 X)).Y' z.Y')
    (hw : z.f ≫ w.s = (ofHom W (𝟙 X)).s ≫ w.f) :
    LeftFractionRel ((ofHom W (𝟙 X)).comp₀ z w) z := by
  rw [← Localization.homMk_eq_iff_leftFractionRel,
    ← Localization.homMk_comp_homMk (ofHom W (𝟙 X)) z w hw]
  exact Category.id_comp (Localization.homMk z)

/-- Right unit law for `LeftFraction.comp₀` with `LeftFraction.ofHom W (𝟙 Y)`. -/
theorem comp₀_ofHom_id_right {X Y : C} (z : W.LeftFraction X Y)
    (w : W.LeftFraction z.Y' (ofHom W (𝟙 Y)).Y')
    (hw : (ofHom W (𝟙 Y)).f ≫ w.s = z.s ≫ w.f) :
    LeftFractionRel (z.comp₀ (ofHom W (𝟙 Y)) w) z := by
  rw [← Localization.homMk_eq_iff_leftFractionRel,
    ← Localization.homMk_comp_homMk z (ofHom W (𝟙 Y)) w hw]
  exact Category.comp_id (Localization.homMk z)

/-- Left-fraction composition `comp₀` respects `LeftFractionRel` in both arguments independently
of the choice of completing left Ore squares. -/
theorem comp₀_rel_congr {X Y Z : C}
    {z₁ z₁' : W.LeftFraction X Y} {z₂ z₂' : W.LeftFraction Y Z}
    (h₁ : LeftFractionRel z₁ z₁') (h₂ : LeftFractionRel z₂ z₂')
    (z₃ : W.LeftFraction z₁.Y' z₂.Y') (h₃ : z₂.f ≫ z₃.s = z₁.s ≫ z₃.f)
    (z₃' : W.LeftFraction z₁'.Y' z₂'.Y') (h₃' : z₂'.f ≫ z₃'.s = z₁'.s ≫ z₃'.f) :
    LeftFractionRel (z₁.comp₀ z₂ z₃) (z₁'.comp₀ z₂' z₃') := by
  rw [← Localization.homMk_eq_iff_leftFractionRel,
    ← Localization.homMk_comp_homMk z₁ z₂ z₃ h₃,
    ← Localization.homMk_comp_homMk z₁' z₂' z₃' h₃',
    Localization.homMk_eq_of_leftFractionRel z₁ z₁' h₁,
    Localization.homMk_eq_of_leftFractionRel z₂ z₂' h₂]

/-- Associativity of `LeftFraction.comp₀` up to `LeftFractionRel` for any compatible choices of
left Ore completion squares. -/
theorem comp₀_assoc {X₁ X₂ X₃ X₄ : C}
    (z₁ : W.LeftFraction X₁ X₂) (z₂ : W.LeftFraction X₂ X₃) (z₃ : W.LeftFraction X₃ X₄)
    (z₁₂ : W.LeftFraction z₁.Y' z₂.Y') (h₁₂ : z₂.f ≫ z₁₂.s = z₁.s ≫ z₁₂.f)
    (z₂₃ : W.LeftFraction z₂.Y' z₃.Y') (h₂₃ : z₃.f ≫ z₂₃.s = z₂.s ≫ z₂₃.f)
    (wL : W.LeftFraction (z₁.comp₀ z₂ z₁₂).Y' z₃.Y')
    (hwL : z₃.f ≫ wL.s = (z₁.comp₀ z₂ z₁₂).s ≫ wL.f)
    (wR : W.LeftFraction z₁.Y' (z₂.comp₀ z₃ z₂₃).Y')
    (hwR : (z₂.comp₀ z₃ z₂₃).f ≫ wR.s = z₁.s ≫ wR.f) :
    LeftFractionRel ((z₁.comp₀ z₂ z₁₂).comp₀ z₃ wL) (z₁.comp₀ (z₂.comp₀ z₃ z₂₃) wR) := by
  rw [← Localization.homMk_eq_iff_leftFractionRel,
    ← Localization.homMk_comp_homMk _ z₃ wL hwL,
    ← Localization.homMk_comp_homMk z₁ z₂ z₁₂ h₁₂,
    Category.assoc,
    Localization.homMk_comp_homMk z₂ z₃ z₂₃ h₂₃,
    Localization.homMk_comp_homMk z₁ _ wR hwR]

/-- Full Gabriel–Zisman universal property of Mathlib's `LeftFraction.Localization W` and its
canonical localization functor `LeftFraction.Localization.Q W`: inversion of `W`, strict
1-universal factorization, unique lifting of natural isomorphisms, and the full 2-universal
equivalence. -/
theorem Localization.universalProperty (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    (E : Type u₂) [Category.{v₂} E] :
    let Q := LeftFraction.Localization.Q W
    W.IsInvertedBy Q ∧
      (∀ (F : C ⥤ E), W.IsInvertedBy F →
        ∃! (G : LeftFraction.Localization W ⥤ E), Q ⋙ G = F) ∧
      (∀ (G₁ G₂ : LeftFraction.Localization W ⥤ E)
        (e : Q ⋙ G₁ ≅ Q ⋙ G₂),
        ∃! (η : G₁ ≅ G₂), Functor.isoWhiskerLeft Q η = e) ∧
      (((Functor.whiskeringLeft C
            (LeftFraction.Localization W) E).obj Q).Full ∧
        ((Functor.whiskeringLeft C
            (LeftFraction.Localization W) E).obj Q).Faithful ∧
        (CategoryTheory.Localization.whiskeringLeftFunctor Q W E).IsEquivalence) :=
  let sup := LeftFraction.Localization.strictUniversalPropertyFixedTarget W E
  ⟨sup.inverts, fun F hF ↦ ⟨sup.lift F hF, sup.fac F hF,
    fun G hG ↦ sup.uniq G (sup.lift F hF) (hG.trans (sup.fac F hF).symm)⟩,
    RightFraction.Localization.existsUnique_isoWhiskerLeft_of_isLocalization
      (LeftFraction.Localization.Q W) W,
    ⟨CategoryTheory.Localization.full_whiskeringLeft (LeftFraction.Localization.Q W) W E,
      CategoryTheory.Localization.faithful_whiskeringLeft (LeftFraction.Localization.Q W) W E,
      inferInstance⟩⟩

/-- Whenever `⊤ : MorphismProperty C` admits a left calculus of fractions, Mathlib's
`LeftFraction.Localization (⊤ : MorphismProperty C)` is a groupoid. -/
instance Localization.instIsGroupoidTop {C : Type u₁} [Category.{v₁} C]
    [(⊤ : MorphismProperty C).HasLeftCalculusOfFractions] :
    IsGroupoid (LeftFraction.Localization (⊤ : MorphismProperty C)) where
  all_isIso := by
    rintro (X Y : C) f
    obtain ⟨z, rfl⟩ := LeftFraction.Localization.Hom.mk_surjective f
    have : IsIso ((LeftFraction.Localization.Q (⊤ : MorphismProperty C)).map z.f) :=
      LeftFraction.Localization.StrictUniversalPropertyFixedTarget.inverts ⊤ z.f trivial
    change IsIso (LeftFraction.Localization.homMk z)
    rw [← LeftFraction.Localization.Q_map_comp_Qinv z.f z.s z.hs]
    infer_instance

end LeftFractionLaws

end LeftFraction

section Saturation

variable {C : Type u₁} [Category.{v₁} C]

private theorem exists_postcomp_mem_of_isIso_map {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions] {A B : C} (u : A ⟶ B) [IsIso (L.map u)] :
    ∃ (Z : C) (v : B ⟶ Z), W (u ≫ v) := by
  obtain ⟨φ, hφ⟩ := CategoryTheory.Localization.exists_leftFraction L W (inv (L.map u))
  have heq : L.map (u ≫ φ.f) = L.map φ.s := by
    rw [Functor.map_comp, ← LeftFraction.map_comp_map_s φ L
      (CategoryTheory.Localization.inverts L W), ← hφ, IsIso.hom_inv_id_assoc]
  obtain ⟨Z, t, ht, hcomm⟩ := (map_eq_iff_postcomp L W (u ≫ φ.f) φ.s).mp heq
  refine ⟨Z, φ.f ≫ t, ?_⟩
  rw [← Category.assoc, hcomm]
  exact W.comp_mem φ.s t φ.hs ht

/-- Two-out-of-six saturation criterion: in any localization along a left calculus of fractions,
`L.map f` is an isomorphism if and only if there exist `g` and `h` with `f ≫ g ∈ W` and
`g ≫ h ∈ W`. -/
theorem isIso_map_iff_exists_comp_mem_of_hasLeftCalculusOfFractions
    {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔
      ∃ (Z Z' : C) (g : Y ⟶ Z) (h : Z ⟶ Z'), W (f ≫ g) ∧ W (g ≫ h) := by
  constructor
  · intro _
    obtain ⟨Z, g, hfg⟩ := exists_postcomp_mem_of_isIso_map L W f
    have : IsIso (L.map (f ≫ g)) := CategoryTheory.Localization.inverts L W (f ≫ g) hfg
    have : IsIso (L.map g) := by
      have hgEq : L.map g = inv (L.map f) ≫ L.map (f ≫ g) := by
        rw [Functor.map_comp, IsIso.inv_hom_id_assoc]
      rw [hgEq]
      infer_instance
    obtain ⟨Z', h, hgh⟩ := exists_postcomp_mem_of_isIso_map L W g
    exact ⟨Z, Z', g, h, hfg, hgh⟩
  · rintro ⟨Z, Z', g, h, hfg, hgh⟩
    have : IsIso (L.map f ≫ L.map g) := by
      rw [← Functor.map_comp]
      exact CategoryTheory.Localization.inverts L W (f ≫ g) hfg
    have : IsIso (L.map g ≫ L.map h) := by
      rw [← Functor.map_comp]
      exact CategoryTheory.Localization.inverts L W (g ≫ h) hgh
    let l : L.obj Z ⟶ L.obj Y := inv (L.map f ≫ L.map g) ≫ L.map f
    let r : L.obj Z ⟶ L.obj Y := L.map h ≫ inv (L.map g ≫ L.map h)
    have hlg : l ≫ L.map g = 𝟙 (L.obj Z) := by
      dsimp [l]; rw [Category.assoc, IsIso.inv_hom_id]
    have hgr : L.map g ≫ r = 𝟙 (L.obj Y) := by
      dsimp [r]; rw [← Category.assoc, IsIso.hom_inv_id]
    have hlr : l = r := by
      calc l = l ≫ 𝟙 (L.obj Y) := (Category.comp_id l).symm
        _ = l ≫ (L.map g ≫ r) := by rw [hgr]
        _ = (l ≫ L.map g) ≫ r := (Category.assoc l (L.map g) r).symm
        _ = r := by rw [hlg, Category.id_comp]
    have : IsIso (L.map g) := ⟨⟨r, hgr, by rw [← hlr]; exact hlg⟩⟩
    have hfEq : L.map f = (L.map f ≫ L.map g) ≫ inv (L.map g) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hfEq]
    infer_instance

/-- A morphism property `W` is left two-out-of-six saturated if `f ≫ g ∈ W` and `g ≫ h ∈ W`
imply `f ∈ W`. -/
@[expose]
def IsLeftTwoOutOfSixSaturated (W : MorphismProperty C) : Prop :=
  ∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
    W (f ≫ g) → W (g ≫ h) → W f

/-- Definitional unfolding of `IsLeftTwoOutOfSixSaturated`. -/
theorem isLeftTwoOutOfSixSaturated_def (W : MorphismProperty C) :
    IsLeftTwoOutOfSixSaturated W =
      (∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
        W (f ≫ g) → W (g ≫ h) → W f) := rfl

/-- Characterization of `IsLeftTwoOutOfSixSaturated`. -/
theorem isLeftTwoOutOfSixSaturated_iff (W : MorphismProperty C) :
    IsLeftTwoOutOfSixSaturated W ↔
      ∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
        W (f ≫ g) → W (g ≫ h) → W f := Iff.rfl

/-- For a left calculus of fractions that is left two-out-of-six saturated, a morphism becomes
invertible in any localization if and only if it belongs to `W`. -/
theorem isIso_map_iff_mem_of_isLeftTwoOutOfSixSaturated {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions] (hSat : IsLeftTwoOutOfSixSaturated W)
    {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ W f := by
  constructor
  · intro hf
    obtain ⟨_, _, g, h, hfg, hgh⟩ :=
      (isIso_map_iff_exists_comp_mem_of_hasLeftCalculusOfFractions L W f).mp hf
    exact hSat f g h hfg hgh
  · exact CategoryTheory.Localization.inverts L W f

/-- Dual two-out-of-six saturation criterion: in any localization along a right calculus of
fractions, `L.map f` is an isomorphism if and only if there exist `g` and `h` with `g ≫ f ∈ W`
and `h ≫ g ∈ W`. -/
theorem isIso_map_iff_exists_comp_mem_of_hasRightCalculusOfFractions
    {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔
      ∃ (Z Z' : C) (g : Z ⟶ X) (h : Z' ⟶ Z), W (g ≫ f) ∧ W (h ≫ g) := by
  rw [← isIso_op_iff (L.map f)]
  change IsIso (L.op.map f.op) ↔ _
  rw [isIso_map_iff_exists_comp_mem_of_hasLeftCalculusOfFractions L.op W.op f.op]
  constructor
  · rintro ⟨Z, Z', g, h, hgf, hhg⟩
    exact ⟨Z.unop, Z'.unop, g.unop, h.unop, hgf, hhg⟩
  · rintro ⟨Z, Z', g, h, hgf, hhg⟩
    exact ⟨Opposite.op Z, Opposite.op Z', g.op, h.op, hgf, hhg⟩

/-- A morphism property `W` is right two-out-of-six saturated if `h ≫ g ∈ W` and `g ≫ f ∈ W`
imply `f ∈ W`. -/
@[expose]
def IsRightTwoOutOfSixSaturated (W : MorphismProperty C) : Prop :=
  ∀ ⦃A B C' D' : C⦄ (h : A ⟶ B) (g : B ⟶ C') (f : C' ⟶ D'),
    W (h ≫ g) → W (g ≫ f) → W f

/-- Definitional unfolding of `IsRightTwoOutOfSixSaturated`. -/
theorem isRightTwoOutOfSixSaturated_def (W : MorphismProperty C) :
    IsRightTwoOutOfSixSaturated W =
      (∀ ⦃A B C' D' : C⦄ (h : A ⟶ B) (g : B ⟶ C') (f : C' ⟶ D'),
        W (h ≫ g) → W (g ≫ f) → W f) := rfl

/-- Characterization of `IsRightTwoOutOfSixSaturated`. -/
theorem isRightTwoOutOfSixSaturated_iff (W : MorphismProperty C) :
    IsRightTwoOutOfSixSaturated W ↔
      ∀ ⦃A B C' D' : C⦄ (h : A ⟶ B) (g : B ⟶ C') (f : C' ⟶ D'),
        W (h ≫ g) → W (g ≫ f) → W f := Iff.rfl

/-- For a right calculus of fractions that is right two-out-of-six saturated, a morphism becomes
invertible in any localization if and only if it belongs to `W`. -/
theorem isIso_map_iff_mem_of_isRightTwoOutOfSixSaturated {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] (hSat : IsRightTwoOutOfSixSaturated W)
    {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ W f := by
  constructor
  · intro hf
    obtain ⟨_, _, g, h, hgf, hhg⟩ :=
      (isIso_map_iff_exists_comp_mem_of_hasRightCalculusOfFractions L W f).mp hf
    exact hSat h g f hhg hgf
  · exact CategoryTheory.Localization.inverts L W f

end Saturation

section PositiveAndSharpnessWitnesses

/-- Dual to `CategoryTheory.MorphismProperty.instHasRightCalculusOfFractionsTop`: in any
well-filtered category `C`, the top morphism property `⊤ : MorphismProperty C` admits a
Gabriel–Zisman left calculus of fractions. -/
instance instHasLeftCalculusOfFractionsTop {C : Type u₁} [Category.{v₁} C]
    [hC : IsWellFiltered C] :
    (⊤ : MorphismProperty C).HasLeftCalculusOfFractions where
  exists_leftFraction _ _ φ := by
    obtain ⟨Z, g₁, g₂, hfs⟩ := hC.hasCommonSpan φ.f φ.s
    exact ⟨⟨g₂, g₁, trivial⟩, hfs⟩
  ext _ _ Y f₁ f₂ s _ hs := by
    have eq' : f₁ = f₂ := hC.isRelativelyCothin.cancel_left s f₁ f₂ hs
    exact ⟨Y, 𝟙 Y, trivial, by simp [eq']⟩

/-- Dual to `CategoryTheory.MorphismProperty.instHasLeftCalculusOfFractionsTop`: in any
well-cofiltered category `C`, the top morphism property `⊤ : MorphismProperty C` admits a
Gabriel–Zisman right calculus of fractions. -/
instance instHasRightCalculusOfFractionsTop {C : Type u₁} [Category.{v₁} C]
    [hC : IsWellCofiltered C] :
    (⊤ : MorphismProperty C).HasRightCalculusOfFractions where
  exists_rightFraction _ _ φ := by
    obtain ⟨W, s', f', hsf⟩ := hC.hasCommonRoof φ.f φ.s
    exact ⟨⟨s', trivial, f'⟩, hsf⟩
  ext := fun ⦃X _ _⦄ f₁ f₂ s _ hs ↦ by
    have eq' : f₁ = f₂ := hC.isRelativelyThin.cancel_right s f₁ f₂ hs
    exact ⟨X, 𝟙 X, trivial, by simp [eq']⟩

/-- In any category `C` that is simultaneously well-cofiltered and well-filtered, the top morphism
property `⊤ : MorphismProperty C` is a localizing class. -/
theorem isLocalizingClass_top_of_isWellCofiltered_of_isWellFiltered
    {C : Type u₁} [Category.{v₁} C] [IsWellCofiltered C] [IsWellFiltered C] :
    (⊤ : MorphismProperty C).IsLocalizingClass :=
  IsLocalizingClass.of_hasCalculusOfFractions

/-- Concrete positive witness: on the linear order category `(ℕ, ≤)`, the total morphism class
`⊤ : MorphismProperty ℕ` is a localizing class. -/
instance instIsLocalizingClassTopNat : (⊤ : MorphismProperty ℕ).IsLocalizingClass :=
  isLocalizingClass_top_of_isWellCofiltered_of_isWellFiltered

/-- Theorem witness that `(⊤ : MorphismProperty ℕ)` is a localizing class. -/
theorem isLocalizingClass_top_nat : (⊤ : MorphismProperty ℕ).IsLocalizingClass := inferInstance

/-- Non-isomorphism witness in `(⊤ : MorphismProperty ℕ)`: the unique morphism `0 ⟶ 1` in `(ℕ, ≤)`
belongs to `⊤` yet is not an isomorphism. -/
theorem not_isIso_homOfLE_nat_zero_one :
    ¬ IsIso (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1) := by
  intro h
  have h10 : 1 ≤ 0 := leOfHom (inv (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1))
  omega

end PositiveAndSharpnessWitnesses

end MorphismProperty

/-- The three-element cospan poset `{0 → 2 ← 1}` is well-filtered, since it is thin and every pair
of objects maps into the top element `⟨2⟩`. -/
instance instIsWellFilteredCospanPoset : IsWellFiltered CospanPoset :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (isRelativelyCothin_of_isThin CospanPoset)
    (fun _ _ _ _ _ ↦
      ⟨⟨2⟩, homOfLE (Or.inr rfl), homOfLE (Or.inr rfl), Subsingleton.elim _ _⟩)

namespace MorphismProperty

/-- On the three-object cospan poset `CospanPoset`, the total morphism class `⊤` admits a left
calculus of fractions. -/
theorem hasLeftCalculusOfFractions_top_cospanPoset :
    (⊤ : MorphismProperty CospanPoset).HasLeftCalculusOfFractions := inferInstance

/-- Sharpness witness: on `CospanPoset`, the total morphism class `⊤` fails the right Ore condition
and therefore does not admit a right calculus of fractions. -/
theorem not_hasRightCalculusOfFractions_top_cospanPoset :
    ¬ (⊤ : MorphismProperty CospanPoset).HasRightCalculusOfFractions := by
  intro h
  let φ : (⊤ : MorphismProperty CospanPoset).LeftFraction ⟨0⟩ ⟨1⟩ :=
    LeftFraction.mk (Y' := ⟨2⟩) (homOfLE (Or.inr rfl)) (homOfLE (Or.inr rfl)) trivial
  obtain ⟨ψ, -⟩ := h.exists_rightFraction φ
  have h₀ : ψ.X' = ⟨0⟩ ∨ (⟨0⟩ : CospanPoset).val = 2 := leOfHom ψ.s
  have h₁ : ψ.X' = ⟨1⟩ ∨ (⟨1⟩ : CospanPoset).val = 2 := leOfHom ψ.f
  rcases h₀ with h₀ | h₀
  · rw [h₀] at h₁
    revert h₁
    decide
  · revert h₀
    decide

/-- Sharpness witness: on `CospanPoset`, the total morphism class `⊤` admits a left calculus of
fractions yet is not a localizing class. -/
theorem not_isLocalizingClass_top_cospanPoset :
    ¬ (⊤ : MorphismProperty CospanPoset).IsLocalizingClass :=
  fun _ ↦ not_hasRightCalculusOfFractions_top_cospanPoset inferInstance

/-- Dual sharpness witness: on `CospanPosetᵒᵖ` (the three-object span poset `{0 ← 2 → 1}`), the
total morphism class `⊤` admits a right calculus of fractions. -/
theorem hasRightCalculusOfFractions_top_cospanPoset_op :
    (⊤ : MorphismProperty CospanPosetᵒᵖ).HasRightCalculusOfFractions := by
  have htop : (⊤ : MorphismProperty CospanPoset).op = ⊤ := by ext; simp
  rw [← htop]
  infer_instance

/-- Dual sharpness witness: on `CospanPosetᵒᵖ`, the total morphism class `⊤` does not admit a left
calculus of fractions. -/
theorem not_hasLeftCalculusOfFractions_top_cospanPoset_op :
    ¬ (⊤ : MorphismProperty CospanPosetᵒᵖ).HasLeftCalculusOfFractions := by
  intro h
  have htop : (⊤ : MorphismProperty CospanPoset).op = ⊤ := by ext; simp
  rw [← htop] at h
  exact not_hasRightCalculusOfFractions_top_cospanPoset
    (inferInstanceAs (⊤ : MorphismProperty CospanPoset).op.unop.HasRightCalculusOfFractions)

end MorphismProperty

end CategoryTheory
