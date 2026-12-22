module

public import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Probability.Kernel.Category.Stoch
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Marginals, Conditionals, Generalised Almost-Sure Equality, and Bayesian Inverses

This module develops marginals, conditionals, causality, positivity from conditionals,
two-argument `p`-almost-sure equality, conditional determinism, and Bayesian inverses in a Markov
category `C`, following Fritz (2020, Definitions 11.5, 11.31, and 13.1; Proposition 11.34),
Cho–Jacobs (2019), Fritz–Gonda–Perrone–Rischel (2023), and Kallenberg (2021), under standard Lean
axioms.

## Main definitions

* `PaperLib.CategoryTheory.MarkovCategory.marginalFst`,
  `PaperLib.CategoryTheory.MarkovCategory.marginalSnd`: first and second marginals of
  `f : A ⟶ X ⊗ Y`.
* `PaperLib.CategoryTheory.MarkovCategory.condSource`,
  `PaperLib.CategoryTheory.MarkovCategory.IsConditional`,
  `PaperLib.CategoryTheory.MarkovCategory.HasConditionals`: conditioning source and conditional
  morphisms.
* `PaperLib.CategoryTheory.MarkovCategory.IsCausal`,
  `PaperLib.CategoryTheory.MarkovCategory.positiveCategoryOfHasConditionals`: causality and
  positivity structures from conditionals.
* `PaperLib.CategoryTheory.MarkovCategory.IsGASEq₂`: two-argument `p`-almost-sure equality.
* `PaperLib.CategoryTheory.MarkovCategory.IsConditionalDeterministic`,
  `PaperLib.CategoryTheory.MarkovCategory.IsDeterministicGiven`: conditional determinism and
  determinism given `X`.
* `PaperLib.CategoryTheory.MarkovCategory.IsBayesianInverse`: Bayesian inverses with respect to a
  prior morphism.
* `PaperLib.CategoryTheory.MarkovCategory.markovCategoryOfCartesian`,
  `PaperLib.CategoryTheory.MarkovCategory.boolStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.fairCoinStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.diracTrueStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.boolProjFst`,
  `PaperLib.CategoryTheory.MarkovCategory.boolConstTrue`,
  `PaperLib.CategoryTheory.MarkovCategory.indepCoinsStoch`: Cartesian and `Stoch.{0}` witnesses.

## Main results

* `PaperLib.CategoryTheory.MarkovCategory.isCausal_of_hasConditionals`,
  `PaperLib.CategoryTheory.MarkovCategory.copy_comp_natural_of_hasConditionals`: Markov
  categories with conditionals are causal and positive.
* `PaperLib.CategoryTheory.MarkovCategory.IsGASEq₂.refl`,
  `PaperLib.CategoryTheory.MarkovCategory.IsGASEq₂.symm`,
  `PaperLib.CategoryTheory.MarkovCategory.IsGASEq₂.trans`,
  `PaperLib.CategoryTheory.MarkovCategory.IsGASEq₂.comp`,
  `PaperLib.CategoryTheory.MarkovCategory.isGASEq₂_equivalence`,
  `PaperLib.CategoryTheory.MarkovCategory.IsConditional.isGASEq₂`: reflexivity, symmetry,
  transitivity, post-composition compatibility, equivalence relation, and uniqueness of conditionals
  up to `(marginalFst f)`-a.s. equality.
* `PaperLib.CategoryTheory.MarkovCategory.IsConditionalDeterministic.of_isConditional`,
  `PaperLib.CategoryTheory.MarkovCategory.isDeterministicGiven_iff_of_isConditional`: conditional
  determinism is independent of the choice of conditional.
* `PaperLib.CategoryTheory.MarkovCategory.IsBayesianInverse.isGASEq₂`,
  `PaperLib.CategoryTheory.MarkovCategory.HasConditionals.exists_isBayesianInverse`: existence and
  g.a.s. uniqueness of Bayesian inverses.
* `PaperLib.CategoryTheory.MarkovCategory.hasConditionals_of_cartesian`,
  `PaperLib.CategoryTheory.MarkovCategory.not_isDeterministicGiven_indepCoinsStoch`: Cartesian
  categories have conditionals, whereas two independent fair coins in `Stoch.{0}` are not
  deterministic given the first coordinate.

## References

* Tobias Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Advances in Mathematics **370** (2020), 107239,
  doi:10.1016/j.aim.2020.107239.
* Kenta Cho and Bart Jacobs, *Disintegration and Bayesian inversion via string diagrams*,
  Mathematical Structures in Computer Science **29** (2019), 938–971,
  doi:10.1017/S0960129518000488.
* Tobias Fritz, Tomáš Gonda, Paolo Perrone, and Eigil Fjeldgren Rischel, *Representable Markov
  categories and comparison of statistical experiments in categorical probability*, Theoretical
  Computer Science **961** (2023), 113896, doi:10.1016/j.tcs.2023.113896.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.
* Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*,
  arXiv:2305.02826 (2023) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace PaperLib.CategoryTheory.MarkovCategory

open _root_.CategoryTheory _root_.CategoryTheory.MarkovCategory
open MonoidalCategory CopyDiscardCategory ComonObj BraidedCategory

section ComonoidHelpers
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

private lemma comonObj_tensor_comul_eq (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]

private lemma comonObj_tensor_counit_eq (X Y : C) :
    @ComonObj.counit C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.counit C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_counit, discard_tensor]

private lemma deterministic_tensor_comul {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [Deterministic f] [Deterministic g] :
    (f ⊗ₘ g) ≫ Δ[Y₁ ⊗ Y₂] = Δ[X₁ ⊗ X₂] ≫ ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc,
    show (f ⊗ₘ g) ≫ (Δ[Y₁] ⊗ₘ Δ[Y₂]) = (Δ[X₁] ⊗ₘ Δ[X₂]) ≫ ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)) by
      rw [tensorHom_comp_tensorHom, Deterministic.copy_natural f, Deterministic.copy_natural g,
        ← tensorHom_comp_tensorHom],
    Category.assoc, tensorμ_natural, Category.assoc]

private lemma deterministic_whiskerLeft_comul (X : C) {Y Z : C} (g : Y ⟶ Z) [Deterministic g] :
    (X ◁ g) ≫ Δ[X ⊗ Z] = Δ[X ⊗ Y] ≫ ((X ◁ g) ⊗ₘ (X ◁ g)) := by
  rw [← id_tensorHom]; exact deterministic_tensor_comul (𝟙 X) g

private lemma deterministic_leftUnitor_inv_comul (X : C) :
    (λ_ X).inv ≫ Δ[𝟙_ C ⊗ X] = Δ[X] ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
  have hhom : (λ_ X).hom ≫ Δ[X] = Δ[𝟙_ C ⊗ X] ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) := by
    rw [Comon.tensorObj_comul, copy_unit]
    have h1 : ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[X]) ≫ tensorμ (𝟙_ C) (𝟙_ C) X X ≫
        ((λ_ X).hom ⊗ₘ (λ_ X).hom) = (𝟙_ C ◁ Δ[X]) ≫ (λ_ (X ⊗ X)).hom := by
      rw [show tensorμ (𝟙_ C) (𝟙_ C) X X ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
          ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (X ⊗ X)) ≫ (λ_ (X ⊗ X)).hom by
        dsimp only [tensorμ]; rw [braiding_tensorUnit_left, tensorHom_def, tensorHom_id]; monoidal]
      slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, id_tensorHom]
    rw [Category.assoc, h1, leftUnitor_naturality]
  simpa [Category.assoc, tensorHom_comp_tensorHom] using
    (congr_arg (fun m ↦ (λ_ X).inv ≫ m ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv)) hhom).symm

private lemma deterministic_of_eq_copy {X Y : C} (f : X ⟶ Y) (h : f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f)) :
    Deterministic f := ⟨by simp, h⟩

private lemma comul_comp_whiskerLeft_copy_swap {Y Z : C} (h : Y ⟶ Z) :
    Δ[Y] ≫ ((Δ[Y] ≫ (Y ◁ h)) ▷ Y) =
      Δ[Y] ≫ (Y ◁ h) ≫ (Δ[Y] ▷ Z) ≫ (α_ Y Y Z).hom ≫ (Y ◁ (β_ Y Z).hom) ≫ (α_ Y Z Y).inv := by
  slice_rhs 1 3 => rw [show Δ[Y] ≫ (Y ◁ h) ≫ (Δ[Y] ▷ Z) =
    Δ[Y] ≫ (Δ[Y] ▷ Y) ≫ ((Y ⊗ Y) ◁ h) by slice_lhs 2 3 => rw [whisker_exchange]]
  slice_rhs 3 6 => rw [show ((Y ⊗ Y) ◁ h) ≫ (α_ Y Y Z).hom ≫ (Y ◁ (β_ Y Z).hom) ≫
      (α_ Y Z Y).inv = (α_ Y Y Y).hom ≫ (Y ◁ (β_ Y Y).hom) ≫ (α_ Y Y Y).inv ≫ ((Y ◁ h) ▷ Y) by
    slice_lhs 1 2 => rw [associator_naturality_right]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, braiding_naturality_right, whiskerLeft_comp]
    simp only [Category.assoc]; congr 2; rw [← associator_inv_naturality_middle]]
  slice_rhs 1 3 => rw [← comul_assoc]
  slice_rhs 2 3 => rw [← whiskerLeft_comp, IsCommComonObj.comul_comm]
  rw [← Category.assoc, ← comul_assoc_flip]; simp only [Category.assoc, comp_whiskerRight]

end ComonoidHelpers

/-! ### 1. Marginals -/

section Marginals
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The first marginal `A ⟶ X` of `f : A ⟶ X ⊗ Y`, obtained by discarding `Y`. -/
def marginalFst {A X Y : C} (f : A ⟶ X ⊗ Y) : A ⟶ X := f ≫ (𝟙 X ⊗ₘ ε[Y]) ≫ (ρ_ X).hom

/-- The second marginal `A ⟶ Y` of `f : A ⟶ X ⊗ Y`, obtained by discarding `X`. -/
def marginalSnd {A X Y : C} (f : A ⟶ X ⊗ Y) : A ⟶ Y := f ≫ (ε[X] ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom

/-- Definitional formula for `marginalFst`. -/
theorem marginalFst_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalFst f = f ≫ (𝟙 X ⊗ₘ ε[Y]) ≫ (ρ_ X).hom := by with_unfolding_all rfl

/-- Definitional formula for `marginalSnd`. -/
theorem marginalSnd_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalSnd f = f ≫ (ε[X] ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom := by with_unfolding_all rfl

/-- Pre-composition commutes with `marginalFst`. -/
theorem marginalFst_comp {B A X Y : C} (k : B ⟶ A) (f : A ⟶ X ⊗ Y) :
    marginalFst (k ≫ f) = k ≫ marginalFst f := by simp [marginalFst_def]

/-- Pre-composition commutes with `marginalSnd`. -/
theorem marginalSnd_comp {B A X Y : C} (k : B ⟶ A) (f : A ⟶ X ⊗ Y) :
    marginalSnd (k ≫ f) = k ≫ marginalSnd f := by simp [marginalSnd_def]

@[simp, grind =] theorem marginalFst_comp_tensorHom {A X Y X' Y' : C} (f : A ⟶ X ⊗ Y)
    (g : X ⟶ X') (h : Y ⟶ Y') : marginalFst (f ≫ (g ⊗ₘ h)) = marginalFst f ≫ g := by
  rw [marginalFst_def, marginalFst_def]
  slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, Category.comp_id, discard_natural]
  have hr : (g ⊗ₘ ε[Y]) ≫ (ρ_ X').hom = (X ◁ ε[Y]) ≫ (ρ_ X).hom ≫ g := by
    rw [tensorHom_def', Category.assoc, rightUnitor_naturality]
  simp only [Category.assoc, id_tensorHom] at hr ⊢; rw [hr]

@[simp, grind =] theorem marginalSnd_comp_tensorHom {A X Y X' Y' : C} (f : A ⟶ X ⊗ Y)
    (g : X ⟶ X') (h : Y ⟶ Y') : marginalSnd (f ≫ (g ⊗ₘ h)) = marginalSnd f ≫ h := by
  rw [marginalSnd_def, marginalSnd_def]
  slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, Category.comp_id, discard_natural]
  have hl : (ε[X] ⊗ₘ h) ≫ (λ_ Y').hom = (ε[X] ▷ Y) ≫ (λ_ Y).hom ≫ h := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality]
  simp only [Category.assoc, tensorHom_id] at hl ⊢; rw [hl]

@[simp, grind =] theorem marginalFst_comp_whiskerLeft {A X Y Z : C} (f : A ⟶ X ⊗ Y)
    (h : Y ⟶ Z) : marginalFst (f ≫ (X ◁ h)) = marginalFst f := by
  simpa using marginalFst_comp_tensorHom f (𝟙 X) h

@[simp, grind =] theorem marginalFst_comp_whiskerRight {A X X' Y : C} (f : A ⟶ X ⊗ Y)
    (g : X ⟶ X') : marginalFst (f ≫ (g ▷ Y)) = marginalFst f ≫ g := by
  simpa using marginalFst_comp_tensorHom f g (𝟙 Y)

@[simp, grind =] theorem marginalSnd_comp_whiskerLeft {A X Y Z : C} (f : A ⟶ X ⊗ Y)
    (h : Y ⟶ Z) : marginalSnd (f ≫ (X ◁ h)) = marginalSnd f ≫ h := by
  simpa using marginalSnd_comp_tensorHom f (𝟙 X) h

@[simp, grind =] theorem marginalSnd_comp_whiskerRight {A X X' Y : C} (f : A ⟶ X ⊗ Y)
    (g : X ⟶ X') : marginalSnd (f ≫ (g ▷ Y)) = marginalSnd f := by
  simpa using marginalSnd_comp_tensorHom f g (𝟙 Y)

@[simp, grind =] theorem marginalFst_copy (X : C) : marginalFst Δ[X] = 𝟙 X := by
  simp [marginalFst_def]

@[simp, grind =] theorem marginalSnd_copy (X : C) : marginalSnd Δ[X] = 𝟙 X := by
  simp [marginalSnd_def]

@[simp, grind =] theorem marginalFst_comp_copy {A X : C} (p : A ⟶ X) :
    marginalFst (p ≫ Δ[X]) = p := by rw [marginalFst_comp, marginalFst_copy, Category.comp_id]

@[simp, grind =] theorem marginalSnd_comp_copy {A X : C} (p : A ⟶ X) :
    marginalSnd (p ≫ Δ[X]) = p := by rw [marginalSnd_comp, marginalSnd_copy, Category.comp_id]

@[simp, grind =] theorem marginalFst_comp_braiding {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalFst (f ≫ (β_ X Y).hom) = marginalSnd f := by
  rw [marginalFst_def, marginalSnd_def]; simp only [Category.assoc, id_tensorHom, tensorHom_id]
  slice_lhs 2 3 => rw [← braiding_naturality_left]
  simp

@[simp, grind =] theorem marginalSnd_comp_braiding {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalSnd (f ≫ (β_ X Y).hom) = marginalFst f := by
  rw [marginalSnd_def, marginalFst_def]; simp only [Category.assoc, id_tensorHom, tensorHom_id]
  slice_lhs 2 3 => rw [← braiding_naturality_right]
  simp

@[simp, grind =] theorem marginalFst_tensorUnit_right {A X : C} (f : A ⟶ X ⊗ 𝟙_ C) :
    marginalFst f = f ≫ (ρ_ X).hom := by simp [marginalFst_def, discard_unit]

@[simp, grind =] theorem marginalSnd_tensorUnit_left {A Y : C} (f : A ⟶ 𝟙_ C ⊗ Y) :
    marginalSnd f = f ≫ (λ_ Y).hom := by simp [marginalSnd_def, discard_unit]

@[simp, grind =] theorem marginalFst_tensorUnit_left {A Y : C} (f : A ⟶ 𝟙_ C ⊗ Y) :
    marginalFst f = ε[A] := eq_discard A _

@[simp, grind =] theorem marginalSnd_tensorUnit_right {A X : C} (f : A ⟶ X ⊗ 𝟙_ C) :
    marginalSnd f = ε[A] := eq_discard A _

end Marginals

/-! ### 2. Conditionals, causality, and positivity -/

section Conditionals
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The conditioning source `A ⟶ X ⊗ (X ⊗ A)` associated to `p : A ⟶ X`. -/
def condSource {A X : C} (p : A ⟶ X) : A ⟶ X ⊗ (X ⊗ A) :=
  Δ[A] ≫ ((p ≫ Δ[X]) ⊗ₘ 𝟙 A) ≫ (α_ X X A).hom

/-- Definitional formula for `condSource`. -/
theorem condSource_def {A X : C} (p : A ⟶ X) :
    condSource p = Δ[A] ≫ ((p ≫ Δ[X]) ⊗ₘ 𝟙 A) ≫ (α_ X X A).hom := by
  with_unfolding_all rfl

/-- Whisker-normalized form of `condSource`. -/
theorem condSource_eq {A X : C} (p : A ⟶ X) :
    condSource p = Δ[A] ≫ ((p ≫ Δ[X]) ▷ A) ≫ (α_ X X A).hom := by simp [condSource_def]

@[reassoc] theorem condSource_comp_whiskerLeft_counit {A X : C} (p : A ⟶ X) :
    condSource p ≫ (X ◁ ε[X ⊗ A]) = p ≫ (ρ_ X).inv := by
  rw [condSource_eq, Category.assoc, Category.assoc,
    show (α_ X X A).hom ≫ (X ◁ ε[X ⊗ A]) = ((X ⊗ X) ◁ ε[A]) ≫ (α_ X X (𝟙_ C)).hom ≫
        (X ◁ (ε[X] ▷ 𝟙_ C)) ≫ (X ◁ (λ_ (𝟙_ C)).hom) by
      rw [Comon.tensorObj_counit, tensorHom_def', whiskerLeft_comp, whiskerLeft_comp,
        ← Category.assoc]
      slice_lhs 1 2 => rw [← associator_naturality_right]
      simp [Category.assoc]]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 1 2 => rw [comul_counit]
  slice_lhs 1 2 => rw [← rightUnitor_inv_naturality]
  simp only [Category.assoc]
  slice_lhs 3 6 => rw [show (ρ_ (X ⊗ X)).inv ≫ (α_ X X (𝟙_ C)).hom ≫ (X ◁ (ε[X] ▷ 𝟙_ C)) ≫
      (X ◁ (λ_ (𝟙_ C)).hom) = (X ◁ ε[X]) by
    have hr : (ε[X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (ρ_ X).hom ≫ ε[X] := by
      rw [unitors_equal]; exact rightUnitor_naturality ε[X]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, hr, whiskerLeft_comp]
    slice_lhs 1 3 => rw [show (ρ_ (X ⊗ X)).inv ≫ (α_ X X (𝟙_ C)).hom ≫ (X ◁ (ρ_ X).hom) =
      𝟙 (X ⊗ X) by monoidal]
    simp]
  simp

@[simp, grind =] theorem marginalFst_condSource {A X : C} (p : A ⟶ X) :
    marginalFst (condSource p) = p := by
  rw [marginalFst_def, id_tensorHom, ← comonObj_tensor_counit_eq,
    condSource_comp_whiskerLeft_counit_assoc]; simp

@[reassoc] theorem condSource_comp_whiskerRight_counit {A X : C} (p : A ⟶ X) :
    condSource p ≫ (ε[X] ▷ (X ⊗ A)) = Δ[A] ≫ (p ▷ A) ≫ (λ_ (X ⊗ A)).inv := by
  rw [condSource_eq, comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
    ← associator_naturality_left,
    show (α_ (𝟙_ C) X A).hom = (λ_ X).hom ▷ A ≫ (λ_ (X ⊗ A)).inv by monoidal]
  slice_lhs 3 5 => rw [← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    counit_comul, Iso.inv_hom_id, id_whiskerRight]
  simp

@[simp, grind =] theorem marginalSnd_condSource {A X : C} (p : A ⟶ X) :
    marginalSnd (condSource p) = Δ[A] ≫ (p ▷ A) := by
  rw [marginalSnd_def, tensorHom_id, condSource_comp_whiskerRight_counit_assoc]; simp

@[reassoc (attr := simp)]
theorem condSource_comp_whiskerLeft_whiskerLeft_counit {A X : C} (p : A ⟶ X) :
    condSource p ≫ (X ◁ (X ◁ ε[A])) = p ≫ Δ[X] ≫ (X ◁ (ρ_ X).inv) := by
  rw [condSource_eq, Category.assoc, Category.assoc, ← associator_naturality_right]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 1 2 => rw [comul_counit]
  slice_lhs 1 2 => rw [← rightUnitor_inv_naturality]
  simp only [Category.assoc]; congr 2; monoidal

@[reassoc] theorem deterministic_comp_condSource {B A X : C} (k : B ⟶ A) [Deterministic k]
    (p : A ⟶ X) : k ≫ condSource p = condSource (k ≫ p) ≫ (X ◁ (X ◁ k)) := by
  rw [condSource_eq, condSource_eq]; slice_lhs 1 2 => rw [Deterministic.copy_natural k]
  slice_lhs 2 3 => rw [tensorHom_def, Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [← comp_whiskerRight]
  simp only [Category.assoc, comp_whiskerRight]; congr 3; rw [associator_naturality_right]

/-- Factorization of `condSource p` when `p` is deterministic. -/
theorem condSource_of_deterministic {A X : C} (p : A ⟶ X) [Deterministic p] :
    condSource p = Δ[A] ≫ (p ⊗ₘ (Δ[A] ≫ (p ▷ A))) := by
  rw [condSource_eq, Deterministic.copy_natural p, comp_whiskerRight, Category.assoc]
  slice_lhs 1 2 => rw [comul_assoc_flip]
  slice_lhs 3 5 => rw [show (α_ A A A).inv ≫ ((p ⊗ₘ p) ▷ A) ≫ (α_ X X A).hom =
      (p ▷ (A ⊗ A)) ≫ (X ◁ (p ▷ A)) by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    slice_lhs 1 2 => rw [← associator_inv_naturality_left]
    slice_lhs 2 4 => rw [whisker_assoc]; simp]
  slice_lhs 2 3 => rw [whisker_exchange]
  rw [Category.assoc, ← whiskerLeft_comp, ← tensorHom_def]

private lemma condSource_counit (A : C) : condSource ε[A] = (λ_ A).inv ≫ (𝟙_ C ◁ (λ_ A).inv) := by
  rw [condSource_eq, comp_whiskerRight]; slice_lhs 1 2 => rw [counit_comul]
  rw [copy_unit, Category.assoc]; congr 1; monoidal

/-- `c : X ⊗ A ⟶ Y` is a **conditional** of `f : A ⟶ X ⊗ Y` if
`condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ c) = f`. -/
def IsConditional {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) : Prop :=
  condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ c) = f

/-- Definitional characterization of `IsConditional`. -/
theorem isConditional_def {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditional f c = (condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ c) = f) := by
  with_unfolding_all rfl

@[simp, grind =] theorem isConditional_iff {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditional f c ↔ condSource (marginalFst f) ≫ (X ◁ c) = f := by simp [isConditional_def]

namespace IsConditional
/-- Defining equation of a conditional. -/
theorem eq {A X Y : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y} (h : IsConditional f c) :
    condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ c) = f := (isConditional_def f c).mp h

/-- Whisker-normalized defining equation of a conditional. -/
@[reassoc] theorem comp_whiskerLeft {A X Y : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (h : IsConditional f c) : condSource (marginalFst f) ≫ (X ◁ c) = f :=
  (isConditional_iff f c).mp h

/-- Any `p` satisfying `condSource p ≫ (𝟙 X ⊗ₘ c) = f` equals `marginalFst f`. -/
theorem marginalFst_eq {A X Y : C} {f : A ⟶ X ⊗ Y} {p : A ⟶ X} {c : X ⊗ A ⟶ Y}
    (h : condSource p ≫ (𝟙 X ⊗ₘ c) = f) : marginalFst f = p := by rw [← h]; simp

/-- Second marginal formula for a conditional `c`. -/
theorem marginalSnd_eq {A X Y : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y} (h : IsConditional f c) :
    marginalSnd f = Δ[A] ≫ (marginalFst f ▷ A) ≫ c := by
  rw [← h.comp_whiskerLeft]; simp [Category.assoc]

/-- Post-composition on the second factor preserves conditionals. -/
theorem comp_id_tensor {A X Y Z : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (h : IsConditional f c) (g : Y ⟶ Z) : IsConditional (f ≫ (𝟙 X ⊗ₘ g)) (c ≫ g) := by
  rw [isConditional_iff, marginalFst_comp_tensorHom, Category.comp_id, ← h.comp_whiskerLeft]; simp

/-- Pre-composition with a deterministic morphism preserves conditionals. -/
theorem deterministic_comp {B A X Y : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (h : IsConditional f c) (k : B ⟶ A) [Deterministic k] :
    IsConditional (k ≫ f) ((𝟙 X ⊗ₘ k) ≫ c) := by
  rw [isConditional_iff, marginalFst_comp, id_tensorHom, whiskerLeft_comp,
    ← deterministic_comp_condSource_assoc, h.comp_whiskerLeft]
end IsConditional

/-- Constructing `IsConditional f c` from `condSource p ≫ (𝟙 X ⊗ₘ c) = f`. -/
theorem isConditional_of_condSource_comp {A X Y : C} {f : A ⟶ X ⊗ Y} {p : A ⟶ X}
    {c : X ⊗ A ⟶ Y} (h : condSource p ≫ (𝟙 X ⊗ₘ c) = f) : IsConditional f c := by
  rw [isConditional_def, IsConditional.marginalFst_eq h, h]

/-- Discarding `X ⊗ A` is a conditional of any `f : A ⟶ X ⊗ 𝟙_ C`. -/
theorem isConditional_counit {A X : C} (f : A ⟶ X ⊗ 𝟙_ C) : IsConditional f ε[X ⊗ A] := by
  rw [isConditional_iff, condSource_comp_whiskerLeft_counit, marginalFst_tensorUnit_right]; simp

/-- When `X = 𝟙_ C`, `f : A ⟶ 𝟙_ C ⊗ Y` has unique conditional `(λ_ A).hom ≫ f ≫ (λ_ Y).hom`. -/
theorem isConditional_tensorUnit_left_iff {A Y : C} (f : A ⟶ 𝟙_ C ⊗ Y) (c : 𝟙_ C ⊗ A ⟶ Y) :
    IsConditional f c ↔ c = (λ_ A).hom ≫ f ≫ (λ_ Y).hom := by
  rw [isConditional_iff, marginalFst_tensorUnit_left, condSource_counit, Category.assoc,
    ← whiskerLeft_comp, ← leftUnitor_inv_naturality]
  refine ⟨fun hc ↦ ?_, fun h ↦ by subst h; simp⟩
  simpa [Category.assoc] using congr_arg (fun m ↦ (λ_ A).hom ≫ m ≫ (λ_ Y).hom) hc

/-- A Markov category **has conditionals** if every `f : A ⟶ X ⊗ Y` admits a conditional. -/
class HasConditionals (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] : Prop where
  /-- Existence of a conditional for every morphism into a tensor product. -/
  exists_isConditional : ∀ {A X Y : C} (f : A ⟶ X ⊗ Y), ∃ c : X ⊗ A ⟶ Y, IsConditional f c

/-- A Markov category is **causal** if postcomposition equality after `f ≫ g` lifts to `f`. -/
class IsCausal (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] : Prop where
  /-- Causality axiom. -/
  causal {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h₁ h₂ : Y ⟶ Z) :
    f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₁) = f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₂) →
      f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₁))) =
        f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₂)))

/-- Characterization of `IsCausal`. -/
theorem isCausal_iff :
    IsCausal C ↔ ∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h₁ h₂ : Y ⟶ Z),
      f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₁) = f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₂) →
        f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₁))) =
          f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h₂))) :=
  ⟨fun h ↦ h.causal, fun h ↦ ⟨h⟩⟩

private lemma causal_factor_eq {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (c : Y ⊗ W ⟶ X)
    (hc : IsConditional (f ≫ Δ[X] ≫ (g ▷ X)) c) (h : Y ⟶ Z) :
    f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h))) =
      Δ[W] ≫ ((f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h)) ▷ W) ≫
        (((Δ[Y] ▷ Z) ≫ (α_ Y Y Z).hom ≫ (Y ◁ (β_ Y Z).hom) ≫ (α_ Y Z Y).inv) ▷ W) ≫
          (α_ (Y ⊗ Z) Y W).hom ≫ ((Y ⊗ Z) ◁ c) ≫ (β_ (Y ⊗ Z) X).hom := by
  have hcond : condSource (f ≫ g) ≫ (Y ◁ c) = f ≫ Δ[X] ≫ (g ▷ X) := by
    have hm : marginalFst (f ≫ Δ[X] ≫ (g ▷ X)) = f ≫ g := by
      rw [marginalFst_comp, marginalFst_comp_whiskerRight, marginalFst_copy, Category.id_comp]
    simpa [hm] using hc.comp_whiskerLeft
  have hswap : f ≫ Δ[X] ≫ (𝟙 X ⊗ₘ (g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h))) =
      (f ≫ Δ[X] ≫ (g ▷ X)) ≫ ((Δ[Y] ≫ (Y ◁ h)) ▷ X) ≫ (β_ (Y ⊗ Z) X).hom := by
    simp only [id_tensorHom, whiskerLeft_comp]
    slice_lhs 2 3 => rw [show Δ[X] ≫ (X ◁ g) = Δ[X] ≫ (g ▷ X) ≫ (β_ Y X).hom by
      nth_rw 1 [← IsCommComonObj.comul_comm X]; rw [Category.assoc, ← braiding_naturality_left]]
    simp only [Category.assoc]; congr 2
    rw [comp_whiskerRight, Category.assoc, ← whiskerLeft_comp, ← braiding_naturality_left,
      comp_whiskerRight, Category.assoc]
  rw [hswap, ← hcond]; slice_lhs 2 3 => rw [whisker_exchange]
  rw [condSource_eq]; simp only [Category.assoc]; congr 1
  rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    show ((f ≫ g ≫ Δ[Y]) ≫ ((Δ[Y] ≫ (Y ◁ h)) ▷ Y)) =
      (f ≫ g ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ h)) ≫ (Δ[Y] ▷ Z) ≫ (α_ Y Y Z).hom ≫
        (Y ◁ (β_ Y Z).hom) ≫ (α_ Y Z Y).inv by
      simp only [Category.assoc]; rw [comul_comp_whiskerLeft_copy_swap h]; simp,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc]

/-- Any Markov category with conditionals is causal. -/
theorem isCausal_of_hasConditionals [HasConditionals C] : IsCausal C where
  causal {W X Y Z} f g h₁ h₂ heq := by
    obtain ⟨c, hc⟩ := HasConditionals.exists_isConditional (f ≫ Δ[X] ≫ (g ▷ X))
    rw [causal_factor_eq f g c hc h₁, causal_factor_eq f g c hc h₂, heq]

/-- In any Markov category with conditionals, copy is natural when `f ≫ g` is deterministic. -/
theorem copy_comp_natural_of_hasConditionals [HasConditionals C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Deterministic (f ≫ g)] :
    f ≫ Δ[Y] ≫ (g ⊗ₘ 𝟙 Y) = Δ[X] ≫ ((f ≫ g) ⊗ₘ f) := by
  let m : X ⟶ Z ⊗ Y := f ≫ Δ[Y] ≫ (g ⊗ₘ 𝟙 Y)
  obtain ⟨c, hc⟩ := HasConditionals.exists_isConditional m
  have hm₁ : marginalFst m = f ≫ g := by
    dsimp [m]; rw [marginalFst_comp, tensorHom_id, marginalFst_comp_whiskerRight, marginalFst_copy,
      Category.id_comp]
  have hm₂ : marginalSnd m = f := by
    dsimp [m]; rw [marginalSnd_comp, tensorHom_id, marginalSnd_comp_whiskerRight, marginalSnd_copy,
      Category.comp_id]
  have hcond : (Δ[X] ≫ ((f ≫ g) ▷ X)) ≫ c = f := by
    simpa [hm₁, hm₂, Category.assoc] using hc.marginalSnd_eq.symm
  have hfg := hc.comp_whiskerLeft
  rw [hm₁, condSource_of_deterministic (f ≫ g), ← id_tensorHom, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, hcond] at hfg
  exact hfg.symm

/-- `PositiveCategory` structure from `HasConditionals` (non-instance to avoid diamonds). -/
@[expose, instance_reducible] def positiveCategoryOfHasConditionals [HasConditionals C] :
    PositiveCategory C where
  copy_comp_natural f g := copy_comp_natural_of_hasConditionals f g

end Conditionals

/-! ### 3. Parameterized almost-sure equality -/

section GASEq
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Two-argument `p`-almost-sure equality of `f g : X ⊗ A ⟶ Y` along `p : A ⟶ X`. -/
def IsGASEq₂ {A X Y : C} (p : A ⟶ X) (f g : X ⊗ A ⟶ Y) : Prop :=
  condSource p ≫ (𝟙 X ⊗ₘ f) = condSource p ≫ (𝟙 X ⊗ₘ g)

/-- Definitional characterization of `IsGASEq₂`. -/
theorem isGASEq₂_def {A X Y : C} (p : A ⟶ X) (f g : X ⊗ A ⟶ Y) :
    IsGASEq₂ p f g = (condSource p ≫ (𝟙 X ⊗ₘ f) = condSource p ≫ (𝟙 X ⊗ₘ g)) := by
  with_unfolding_all rfl

@[simp, grind =] theorem isGASEq₂_iff {A X Y : C} (p : A ⟶ X) (f g : X ⊗ A ⟶ Y) :
    IsGASEq₂ p f g ↔ condSource p ≫ (X ◁ f) = condSource p ≫ (X ◁ g) := by simp [isGASEq₂_def]

namespace IsGASEq₂
@[refl] theorem refl {A X Y : C} (p : A ⟶ X) (f : X ⊗ A ⟶ Y) : IsGASEq₂ p f f := by
  rw [isGASEq₂_def]

@[symm] theorem symm {A X Y : C} {p : A ⟶ X} {f g : X ⊗ A ⟶ Y}
    (h : IsGASEq₂ p f g) : IsGASEq₂ p g f := by rw [isGASEq₂_def] at h ⊢; exact h.symm

@[trans] theorem trans {A X Y : C} {p : A ⟶ X} {f g k : X ⊗ A ⟶ Y}
    (h₁ : IsGASEq₂ p f g) (h₂ : IsGASEq₂ p g k) : IsGASEq₂ p f k := by
  rw [isGASEq₂_def] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- Strict equality implies `IsGASEq₂`. -/
theorem of_eq {A X Y : C} (p : A ⟶ X) {f g : X ⊗ A ⟶ Y} (h : f = g) :
    IsGASEq₂ p f g := h ▸ refl p f

/-- Post-composition preserves `IsGASEq₂`. -/
theorem comp {A X Y Z : C} {p : A ⟶ X} {f g : X ⊗ A ⟶ Y}
    (hfg : IsGASEq₂ p f g) (h : Y ⟶ Z) : IsGASEq₂ p (f ≫ h) (g ≫ h) := by
  rw [isGASEq₂_iff] at hfg ⊢; simp only [whiskerLeft_comp, reassoc_of% hfg]
end IsGASEq₂

/-- `IsGASEq₂ p` is an equivalence relation on `X ⊗ A ⟶ Y`. -/
theorem isGASEq₂_equivalence {A X Y : C} (p : A ⟶ X) : _root_.Equivalence (IsGASEq₂ (Y := Y) p) :=
  ⟨IsGASEq₂.refl p, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Any two conditionals of `f` are `(marginalFst f)`-g.a.s. equal. -/
theorem IsConditional.isGASEq₂ {A X Y : C} {f : A ⟶ X ⊗ Y} {c₁ c₂ : X ⊗ A ⟶ Y}
    (h₁ : IsConditional f c₁) (h₂ : IsConditional f c₂) : IsGASEq₂ (marginalFst f) c₁ c₂ :=
  (isGASEq₂_def _ _ _).mpr (h₁.eq.trans h₂.eq.symm)

/-- A morphism `(marginalFst f)`-g.a.s. equal to a conditional of `f` is also a conditional. -/
theorem IsConditional.of_isGASEq₂ {A X Y : C} {f : A ⟶ X ⊗ Y} {c₁ c₂ : X ⊗ A ⟶ Y}
    (h₁ : IsConditional f c₁) (heq : IsGASEq₂ (marginalFst f) c₁ c₂) : IsConditional f c₂ :=
  (isConditional_def f c₂).mpr (((isGASEq₂_def _ _ _).mp heq).symm.trans h₁.eq)

end GASEq

/-! ### 4. Conditional determinism and determinism given `X` -/

section DeterministicGiven
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- `c : X ⊗ A ⟶ Y` is **conditionally deterministic** for `f : A ⟶ X ⊗ Y` if
`c ≫ Δ[Y]` and `Δ[X ⊗ A] ≫ (c ⊗ₘ c)` are `(marginalFst f)`-g.a.s. equal. -/
def IsConditionalDeterministic {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) : Prop :=
  condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ (c ≫ Δ[Y])) =
    condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ (Δ[X ⊗ A] ≫ (c ⊗ₘ c)))

/-- Definitional characterization of `IsConditionalDeterministic`. -/
theorem isConditionalDeterministic_def {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditionalDeterministic f c = (condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ (c ≫ Δ[Y])) =
      condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ (Δ[X ⊗ A] ≫ (c ⊗ₘ c)))) := by
  with_unfolding_all rfl

@[simp, grind =] theorem isConditionalDeterministic_iff {A X Y : C} (f : A ⟶ X ⊗ Y)
    (c : X ⊗ A ⟶ Y) : IsConditionalDeterministic f c ↔
      condSource (marginalFst f) ≫ (X ◁ (c ≫ Δ[Y])) =
        condSource (marginalFst f) ≫ (X ◁ (Δ[X ⊗ A] ≫ (c ⊗ₘ c))) := by
  simp [isConditionalDeterministic_def]

/-- Characterization of `IsConditionalDeterministic` via `IsGASEq₂`. -/
theorem isConditionalDeterministic_iff_isGASEq₂ {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditionalDeterministic f c ↔
      IsGASEq₂ (marginalFst f) (c ≫ Δ[Y]) (Δ[X ⊗ A] ≫ (c ⊗ₘ c)) := by
  rw [isConditionalDeterministic_def, isGASEq₂_def]

/-- Rewriting the LHS of `IsConditionalDeterministic f c` to `f ≫ (𝟙 X ⊗ₘ Δ[Y])` when
`IsConditional f c`. -/
theorem isConditionalDeterministic_iff_comp_copy {A X Y : C} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (hc : IsConditional f c) : IsConditionalDeterministic f c ↔
      f ≫ (𝟙 X ⊗ₘ Δ[Y]) = condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ (Δ[X ⊗ A] ≫ (c ⊗ₘ c))) := by
  rw [isConditionalDeterministic_def, ← hc.eq]; simp [Category.assoc]

/-- `f : A ⟶ X ⊗ Y` is **deterministic given `X`** if it admits a conditionally deterministic
conditional. -/
@[expose] def IsDeterministicGiven {A X Y : C} (f : A ⟶ X ⊗ Y) : Prop :=
  ∃ c : X ⊗ A ⟶ Y, IsConditional f c ∧ IsConditionalDeterministic f c

/-- Definitional characterization of `IsDeterministicGiven`. -/
theorem isDeterministicGiven_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    IsDeterministicGiven f =
      ∃ c : X ⊗ A ⟶ Y, IsConditional f c ∧ IsConditionalDeterministic f c := rfl

private def condPairShuffle (A X Y : C) : A ⊗ ((X ⊗ X) ⊗ Y) ⟶ X ⊗ (Y ⊗ (X ⊗ A)) :=
  (α_ A (X ⊗ X) Y).inv ≫ ((α_ A X X).inv ▷ Y) ≫ (((β_ A X).hom ▷ X) ▷ Y) ≫
    ((α_ X A X).hom ▷ Y) ≫ (α_ X (A ⊗ X) Y).hom ≫ (X ◁ (β_ (A ⊗ X) Y).hom) ≫
      (X ◁ (Y ◁ (β_ A X).hom))

private lemma condPairShuffle_naturality {A X Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    (A ◁ ((X ⊗ X) ◁ g)) ≫ condPairShuffle A X Y₂ =
      condPairShuffle A X Y₁ ≫ (X ◁ (g ▷ (X ⊗ A))) := by
  dsimp only [condPairShuffle]; simp only [Category.assoc]
  slice_lhs 1 2 => rw [associator_inv_naturality_right]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 4 5 => rw [whisker_exchange]
  slice_lhs 5 6 => rw [associator_naturality_right]
  slice_lhs 6 7 => rw [← whiskerLeft_comp, braiding_naturality_right, whiskerLeft_comp]
  slice_lhs 7 8 => rw [← whiskerLeft_comp, ← whisker_exchange, whiskerLeft_comp]

private noncomputable def condPairLift {A X Y : C} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    A ⟶ X ⊗ (Y ⊗ Y) :=
  Δ[A] ≫ (A ◁ f) ≫ (A ◁ (Δ[X] ▷ Y)) ≫ condPairShuffle A X Y ≫ (X ◁ (Y ◁ c))

private lemma condPairLift_assoc_A {A W : C} (q : A ⟶ W) :
    Δ[A] ≫ (A ◁ Δ[A]) ≫ (A ◁ (q ▷ A)) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ (q ▷ (A ⊗ A)) ≫ (α_ W A A).inv ≫ ((β_ W A).hom ▷ A) ≫
        (α_ A W A).hom := by
  slice_lhs 1 2 => rw [show Δ[A] ≫ (A ◁ Δ[A]) = Δ[A] ≫ (Δ[A] ▷ A) ≫ (β_ (A ⊗ A) A).hom by
    nth_rw 1 [← IsCommComonObj.comul_comm A]; rw [Category.assoc, ← braiding_naturality_left]]
  slice_lhs 3 4 => rw [← braiding_naturality_left]
  rw [show (β_ (W ⊗ A) A).hom = (α_ W A A).hom ≫ (W ◁ (β_ A A).hom) ≫ (α_ W A A).inv ≫
      ((β_ W A).hom ▷ A) ≫ (α_ A W A).hom by simp]
  slice_lhs 3 4 => rw [show ((q ▷ A) ▷ A) ≫ (α_ W A A).hom = (α_ A A A).hom ≫ (q ▷ (A ⊗ A)) by simp]
  slice_lhs 1 3 => rw [← comul_assoc]
  simp only [Category.assoc]; slice_lhs 3 4 => rw [← whisker_exchange]
  slice_lhs 2 3 => rw [← whiskerLeft_comp, IsCommComonObj.comul_comm]
  simp only [Category.assoc]

private lemma condPairLift_four_wire (A X : C) :
    ((β_ X X).hom ⊗ₘ (β_ A A).hom) ≫ (α_ (X ⊗ X) A A).inv ≫ ((β_ (X ⊗ X) A).hom ▷ A) ≫
      (α_ A (X ⊗ X) A).hom ≫ (A ◁ (α_ X X A).hom) ≫ (α_ A X (X ⊗ A)).inv ≫
        (β_ (A ⊗ X) (X ⊗ A)).hom ≫ ((X ⊗ A) ◁ (β_ A X).hom) = tensorμ X X A A := by
  slice_lhs 7 9 => rw [← braiding_naturality_left]
  slice_lhs 2 7 => rw [show (α_ (X ⊗ X) A A).inv ≫ ((β_ (X ⊗ X) A).hom ▷ A) ≫
      (α_ A (X ⊗ X) A).hom ≫ (A ◁ (α_ X X A).hom) ≫ (α_ A X (X ⊗ A)).inv ≫
        ((β_ A X).hom ▷ (X ⊗ A)) = tensorμ X X A A by
    rw [show (β_ (X ⊗ X) A).hom = (α_ X X A).hom ≫ (X ◁ (β_ X A).hom) ≫ (α_ X A X).inv ≫
        ((β_ X A).hom ▷ X) ≫ (α_ A X X).hom by simp]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 6 9 => rw [show ((α_ A X X).hom ▷ A) ≫ (α_ A (X ⊗ X) A).hom ≫
        (A ◁ (α_ X X A).hom) ≫ (α_ A X (X ⊗ A)).inv = (α_ (A ⊗ X) X A).hom by monoidal]
    slice_lhs 6 7 => rw [← associator_naturality_left]
    slice_lhs 5 6 => rw [← comp_whiskerRight, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, id_whiskerRight]
    simp only [Category.id_comp]; dsimp only [tensorμ]; slice_lhs 3 3 => rw [whisker_assoc]
    slice_lhs 1 3 => rw [show (α_ (X ⊗ X) A A).inv ≫ ((α_ X X A).hom ▷ A) ≫
        (α_ X (X ⊗ A) A).hom = (α_ X X (A ⊗ A)).hom ≫ (X ◁ (α_ X A A).inv) by monoidal]
    slice_lhs 4 6 => rw [show (α_ X (A ⊗ X) A).inv ≫ ((α_ X A X).inv ▷ A) ≫
        (α_ (X ⊗ A) X A).hom = (X ◁ (α_ A X A).hom) ≫ (α_ X A (X ⊗ A)).inv by monoidal]]
  slice_lhs 2 3 => rw [SymmetricCategory.tensorμ_braid_swap]
  rw [← Category.assoc, tensorHom_comp_tensorHom, SymmetricCategory.symmetry,
    SymmetricCategory.symmetry, id_tensorHom_id, Category.id_comp]

private lemma condPairLift_braid_coherence (A X : C) :
    ((X ◁ (β_ X X).hom) ▷ (A ⊗ A)) ≫ ((X ⊗ (X ⊗ X)) ◁ (β_ A A).hom) ≫
      (α_ (X ⊗ (X ⊗ X)) A A).inv ≫ ((β_ (X ⊗ (X ⊗ X)) A).hom ▷ A) ≫
        (α_ A (X ⊗ (X ⊗ X)) A).hom ≫ (A ◁ ((α_ X X X).inv ▷ A)) ≫
          (A ◁ (α_ (X ⊗ X) X A).hom) ≫ condPairShuffle A X (X ⊗ A) =
      (α_ X (X ⊗ X) (A ⊗ A)).hom ≫ (X ◁ tensorμ X X A A) := by
  have hL1 : ((X ◁ (β_ X X).hom) ▷ (A ⊗ A)) ≫ ((X ⊗ (X ⊗ X)) ◁ (β_ A A).hom) ≫
      (α_ X (X ⊗ X) (A ⊗ A)).hom =
      (α_ X (X ⊗ X) (A ⊗ A)).hom ≫ (X ◁ ((β_ X X).hom ⊗ₘ (β_ A A).hom)) := by
    rw [tensorHom_def, whiskerLeft_comp]; slice_lhs 2 3 => rw [associator_naturality_right]
    rw [← Category.assoc, associator_naturality_middle, Category.assoc]
  have hmid : (α_ (X ⊗ (X ⊗ X)) A A).inv ≫ ((β_ (X ⊗ (X ⊗ X)) A).hom ▷ A) ≫
      (α_ A (X ⊗ (X ⊗ X)) A).hom ≫ (A ◁ ((α_ X X X).inv ▷ A)) ≫
        (A ◁ (α_ (X ⊗ X) X A).hom) ≫ condPairShuffle A X (X ⊗ A) =
      (α_ X (X ⊗ X) (A ⊗ A)).hom ≫ (X ◁ ((α_ (X ⊗ X) A A).inv ≫ ((β_ (X ⊗ X) A).hom ▷ A) ≫
        (α_ A (X ⊗ X) A).hom ≫ (A ◁ (α_ X X A).hom) ≫ (α_ A X (X ⊗ A)).inv ≫
          (β_ (A ⊗ X) (X ⊗ A)).hom ≫ ((X ⊗ A) ◁ (β_ A X).hom))) := by
    dsimp only [condPairShuffle]
    rw [show (β_ (X ⊗ (X ⊗ X)) A).hom = (α_ X (X ⊗ X) A).hom ≫ (X ◁ (β_ (X ⊗ X) A).hom) ≫
        (α_ X A (X ⊗ X)).inv ≫ ((β_ X A).hom ▷ (X ⊗ X)) ≫ (α_ A X (X ⊗ X)).hom by simp]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 6 11 => rw [show ((α_ A X (X ⊗ X)).hom ▷ A) ≫ (α_ A (X ⊗ (X ⊗ X)) A).hom ≫
        (A ◁ ((α_ X X X).inv ▷ A)) ≫ (A ◁ (α_ (X ⊗ X) X A).hom) ≫ (α_ A (X ⊗ X) (X ⊗ A)).inv ≫
          ((α_ A X X).inv ▷ (X ⊗ A)) = (α_ (A ⊗ X) (X ⊗ X) A).hom ≫
        ((A ⊗ X) ◁ (α_ X X A).hom) ≫ (α_ (A ⊗ X) X (X ⊗ A)).inv by monoidal]
    slice_lhs 5 6 => rw [associator_naturality_left]
    slice_lhs 6 7 => rw [← whisker_exchange]
    slice_lhs 7 8 => rw [associator_inv_naturality_left]
    slice_lhs 8 9 => rw [← comp_whiskerRight, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, id_whiskerRight]
    simp only [Category.id_comp]; slice_lhs 3 3 => rw [whisker_assoc]
    slice_lhs 1 3 => rw [show (α_ (X ⊗ (X ⊗ X)) A A).inv ≫ ((α_ X (X ⊗ X) A).hom ▷ A) ≫
        (α_ X ((X ⊗ X) ⊗ A) A).hom =
        (α_ X (X ⊗ X) (A ⊗ A)).hom ≫ (X ◁ (α_ (X ⊗ X) A A).inv) by monoidal]
    slice_lhs 4 10 => rw [show (α_ X (A ⊗ (X ⊗ X)) A).inv ≫ ((α_ X A (X ⊗ X)).inv ▷ A) ≫
        (α_ (X ⊗ A) (X ⊗ X) A).hom ≫ ((X ⊗ A) ◁ (α_ X X A).hom) ≫
          (α_ (X ⊗ A) X (X ⊗ A)).inv ≫ ((α_ X A X).hom ▷ (X ⊗ A)) ≫
            (α_ X (A ⊗ X) (X ⊗ A)).hom = (X ◁ (α_ A (X ⊗ X) A).hom) ≫
        (X ◁ (A ◁ (α_ X X A).hom)) ≫ (X ◁ (α_ A X (X ⊗ A)).inv) by monoidal]
    simp only [Category.assoc, whiskerLeft_comp]
  rw [hmid, ← Category.assoc ((X ⊗ (X ⊗ X)) ◁ (β_ A A).hom),
    ← Category.assoc ((X ◁ (β_ X X).hom) ▷ (A ⊗ A)), hL1, Category.assoc,
    ← whiskerLeft_comp, condPairLift_four_wire]

private lemma condPairLift_source_eq {A X : C} (p : A ⟶ X) :
    Δ[A] ≫ (A ◁ condSource p) ≫ (A ◁ (Δ[X] ▷ (X ⊗ A))) ≫ condPairShuffle A X (X ⊗ A) =
      condSource p ≫ (X ◁ Δ[X ⊗ A]) := by
  have hL : Δ[A] ≫ (A ◁ condSource p) ≫ (A ◁ (Δ[X] ▷ (X ⊗ A))) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ (A ◁ ((p ≫ Δ[X] ≫ (X ◁ (Δ[X] ≫ (β_ X X).hom))) ▷ A)) ≫
        (A ◁ ((α_ X X X).inv ▷ A)) ≫ (A ◁ (α_ (X ⊗ X) X A).hom) := by
    rw [condSource_eq]; simp only [Category.assoc, ← whiskerLeft_comp]; congr 2
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]; congr 2
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
      show Δ[X] ≫ (Δ[X] ▷ X) = (Δ[X] ≫ (X ◁ (Δ[X] ≫ (β_ X X).hom))) ≫ (α_ X X X).inv by
        rw [IsCommComonObj.comul_comm, Category.assoc, comul_assoc_flip],
      comp_whiskerRight, Category.assoc]
  have hR : condSource p ≫ (X ◁ Δ[X ⊗ A]) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ ((p ≫ Δ[X] ≫ (X ◁ Δ[X])) ▷ (A ⊗ A)) ≫
        (α_ X (X ⊗ X) (A ⊗ A)).hom ≫ (X ◁ tensorμ X X A A) := by
    rw [condSource_eq, Comon.tensorObj_comul, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← Category.assoc _ (X ◁ (Δ[X] ⊗ₘ Δ[A])), show (α_ X X A).hom ≫ (X ◁ (Δ[X] ⊗ₘ Δ[A])) =
        ((X ◁ Δ[X]) ▷ A) ≫ ((X ⊗ (X ⊗ X)) ◁ Δ[A]) ≫ (α_ X (X ⊗ X) (A ⊗ A)).hom by
      rw [tensorHom_def, whiskerLeft_comp, ← Category.assoc, ← associator_naturality_middle,
        Category.assoc, ← associator_naturality_right]]
    simp only [Category.assoc]; rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    simp only [Category.assoc, comp_whiskerRight]
  rw [← Category.assoc _ (A ◁ (Δ[X] ▷ (X ⊗ A))), ← Category.assoc Δ[A], hL, hR]
  simp only [Category.assoc]
  let q := p ≫ Δ[X] ≫ (X ◁ (Δ[X] ≫ (β_ X X).hom))
  have hsymm : Δ[A] ≫ (A ◁ Δ[A]) ≫ (q ▷ (A ⊗ A)) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ ((p ≫ Δ[X] ≫ (X ◁ Δ[X])) ▷ (A ⊗ A)) ≫
        ((X ◁ (β_ X X).hom) ▷ (A ⊗ A)) ≫ ((X ⊗ (X ⊗ X)) ◁ (β_ A A).hom) := by
    rw [← comp_whiskerRight_assoc, ← whisker_exchange]
    simp only [← whiskerLeft_comp_assoc, IsCommComonObj.comul_comm, Category.assoc, q]
    rw [← whiskerLeft_comp, IsCommComonObj.comul_comm]
  rw [← Category.assoc (A ◁ Δ[A]) (A ◁ (q ▷ A)),
    ← Category.assoc Δ[A] (A ◁ Δ[A] ≫ A ◁ (q ▷ A)), condPairLift_assoc_A q,
    ← Category.assoc (A ◁ Δ[A]) (q ▷ (A ⊗ A)),
    ← Category.assoc Δ[A] (A ◁ Δ[A] ≫ q ▷ (A ⊗ A)), hsymm]
  simp only [Category.assoc]; congr 3; exact condPairLift_braid_coherence A X

private lemma condPairLift_of_isConditional {A X Y : C} {f : A ⟶ X ⊗ Y} {c₁ c₂ : X ⊗ A ⟶ Y}
    (hc₁ : IsConditional f c₁) :
    condPairLift f c₂ = condSource (marginalFst f) ≫ (X ◁ (Δ[X ⊗ A] ≫ (c₁ ⊗ₘ c₂))) := by
  dsimp only [condPairLift]; nth_rw 1 [← hc₁.comp_whiskerLeft]
  simp only [whiskerLeft_comp, Category.assoc]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp]
  slice_lhs 4 5 => rw [condPairShuffle_naturality c₁]
  slice_lhs 1 4 => rw [condPairLift_source_eq (marginalFst f)]
  simp only [Category.assoc, ← whiskerLeft_comp, tensorHom_def]

/-- Conditional determinism is independent of the choice of conditional in any Markov category. -/
theorem IsConditionalDeterministic.of_isConditional {A X Y : C} {f : A ⟶ X ⊗ Y}
    {c₁ c₂ : X ⊗ A ⟶ Y} (h₁ : IsConditional f c₁) (h₂ : IsConditional f c₂)
    (hd : IsConditionalDeterministic f c₁) : IsConditionalDeterministic f c₂ := by
  have hL : condSource (marginalFst f) ≫ (X ◁ (c₂ ≫ Δ[Y])) = condPairLift f c₁ := by
    rw [condPairLift_of_isConditional h₁, whiskerLeft_comp, h₂.comp_whiskerLeft_assoc,
      ← h₁.comp_whiskerLeft_assoc, ← whiskerLeft_comp, (isConditionalDeterministic_iff f c₁).mp hd]
  have hswap1 : condPairLift f c₁ ≫ (X ◁ (β_ Y Y).hom) = condPairLift f c₁ := by
    rw [condPairLift_of_isConditional h₁, ← (isConditionalDeterministic_iff f c₁).mp hd,
      whiskerLeft_comp, h₁.comp_whiskerLeft_assoc, Category.assoc, ← whiskerLeft_comp,
      IsCommComonObj.comul_comm, ← h₁.comp_whiskerLeft_assoc, ← whiskerLeft_comp,
      (isConditionalDeterministic_iff f c₁).mp hd, ← condPairLift_of_isConditional h₁]
  have hswap2 : condPairLift f c₁ ≫ (X ◁ (β_ Y Y).hom) = condPairLift f c₂ := by
    rw [condPairLift_of_isConditional h₂, Category.assoc, ← whiskerLeft_comp, Category.assoc,
      braiding_naturality, ← Category.assoc, comonObj_tensor_comul_eq, IsCommComonObj.comul_comm,
      ← comonObj_tensor_comul_eq, ← condPairLift_of_isConditional h₁]
  rw [isConditionalDeterministic_iff]
  exact hL.trans (hswap1.symm.trans (hswap2.trans (condPairLift_of_isConditional h₂)))

/-- Given `IsConditional f c`, `IsDeterministicGiven f` is equivalent to
`IsConditionalDeterministic f c`. -/
theorem isDeterministicGiven_iff_of_isConditional {A X Y : C} {f : A ⟶ X ⊗ Y}
    {c : X ⊗ A ⟶ Y} (hc : IsConditional f c) :
    IsDeterministicGiven f ↔ IsConditionalDeterministic f c :=
  ⟨fun ⟨_, hc', hd'⟩ ↦ hd'.of_isConditional hc' hc, fun hd ↦ ⟨c, hc, hd⟩⟩

/-- Any morphism admitting a deterministic conditional is deterministic given `X`. -/
theorem IsConditional.isDeterministicGiven_of_deterministic {A X Y : C} {f : A ⟶ X ⊗ Y}
    {c : X ⊗ A ⟶ Y} (hc : IsConditional f c) [Deterministic c] : IsDeterministicGiven f :=
  ⟨c, hc, by rw [isConditionalDeterministic_def, Deterministic.copy_natural c,
    comonObj_tensor_comul_eq]⟩

/-- Post-composing on the second factor with a deterministic morphism preserves
`IsDeterministicGiven`. -/
theorem IsDeterministicGiven.comp_id_tensor {A X Y Z : C} {f : A ⟶ X ⊗ Y}
    (hf : IsDeterministicGiven f) (g : Y ⟶ Z) [Deterministic g] :
    IsDeterministicGiven (f ≫ (𝟙 X ⊗ₘ g)) := by
  obtain ⟨c, hc, hd⟩ := hf; refine ⟨c ≫ g, hc.comp_id_tensor g, ?_⟩
  rw [isConditionalDeterministic_iff, marginalFst_comp_tensorHom, Category.comp_id]
  rw [isConditionalDeterministic_iff] at hd
  calc condSource (marginalFst f) ≫ (X ◁ ((c ≫ g) ≫ Δ[Z]))
      = condSource (marginalFst f) ≫ (X ◁ (c ≫ Δ[Y])) ≫ (X ◁ (g ⊗ₘ g)) := by
        simp [Category.assoc, Deterministic.copy_natural g]
    _ = condSource (marginalFst f) ≫ (X ◁ (Δ[X ⊗ A] ≫ (c ⊗ₘ c))) ≫ (X ◁ (g ⊗ₘ g)) := by
        rw [← Category.assoc, hd, Category.assoc]
    _ = condSource (marginalFst f) ≫ (X ◁ (Δ[X ⊗ A] ≫ ((c ≫ g) ⊗ₘ (c ≫ g)))) := by
        congr 1; rw [← whiskerLeft_comp, Category.assoc, tensorHom_comp_tensorHom]

/-- Pre-composing with a deterministic morphism preserves `IsDeterministicGiven`. -/
theorem IsDeterministicGiven.deterministic_comp {B A X Y : C} {f : A ⟶ X ⊗ Y}
    (hf : IsDeterministicGiven f) (k : B ⟶ A) [Deterministic k] :
    IsDeterministicGiven (k ≫ f) := by
  obtain ⟨c, hc, hd⟩ := hf; refine ⟨(𝟙 X ⊗ₘ k) ≫ c, hc.deterministic_comp k, ?_⟩
  rw [isConditionalDeterministic_iff, marginalFst_comp]; rw [isConditionalDeterministic_iff] at hd
  calc condSource (k ≫ marginalFst f) ≫ (X ◁ (((𝟙 X ⊗ₘ k) ≫ c) ≫ Δ[Y]))
      = (condSource (k ≫ marginalFst f) ≫ (X ◁ (X ◁ k))) ≫ (X ◁ (c ≫ Δ[Y])) := by
        simp [Category.assoc]
    _ = k ≫ condSource (marginalFst f) ≫ (X ◁ (c ≫ Δ[Y])) := by
        rw [Category.assoc, ← deterministic_comp_condSource_assoc]
    _ = k ≫ condSource (marginalFst f) ≫ (X ◁ (Δ[X ⊗ A] ≫ (c ⊗ₘ c))) := by rw [hd]
    _ = (condSource (k ≫ marginalFst f) ≫ (X ◁ (X ◁ k))) ≫ (X ◁ (Δ[X ⊗ A] ≫ (c ⊗ₘ c))) := by
        simp only [Category.assoc, deterministic_comp_condSource_assoc]
    _ = condSource (k ≫ marginalFst f) ≫ (X ◁ (((X ◁ k) ≫ Δ[X ⊗ A]) ≫ (c ⊗ₘ c))) := by
        simp [Category.assoc]
    _ = condSource (k ≫ marginalFst f) ≫
          (X ◁ (Δ[X ⊗ B] ≫ (((𝟙 X ⊗ₘ k) ≫ c) ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ c)))) := by
        rw [deterministic_whiskerLeft_comul X k, Category.assoc, tensorHom_comp_tensorHom,
          id_tensorHom]

/-- When `X = 𝟙_ C`, `IsDeterministicGiven f` is equivalent to `Deterministic (f ≫ (λ_ Y).hom)`. -/
theorem isDeterministicGiven_unit_iff {A Y : C} (f : A ⟶ 𝟙_ C ⊗ Y) :
    IsDeterministicGiven f ↔ Deterministic (f ≫ (λ_ Y).hom) := by
  let c : 𝟙_ C ⊗ A ⟶ Y := (λ_ A).hom ≫ f ≫ (λ_ Y).hom
  have hc : IsConditional f c := (isConditional_tensorUnit_left_iff f c).mpr rfl
  rw [isDeterministicGiven_iff_of_isConditional hc, isConditionalDeterministic_iff,
    marginalFst_tensorUnit_left, condSource_counit]
  have hinv : (λ_ A).inv ≫ c = f ≫ (λ_ Y).hom := by simp [c]
  rw [show ((λ_ A).inv ≫ (𝟙_ C ◁ (λ_ A).inv)) ≫ (𝟙_ C ◁ (c ≫ Δ[Y])) =
        ((f ≫ (λ_ Y).hom) ≫ Δ[Y]) ≫ (λ_ (Y ⊗ Y)).inv by
      rw [Category.assoc, ← whiskerLeft_comp, ← Category.assoc, hinv, leftUnitor_inv_naturality],
    show ((λ_ A).inv ≫ (𝟙_ C ◁ (λ_ A).inv)) ≫ (𝟙_ C ◁ (Δ[𝟙_ C ⊗ A] ≫ (c ⊗ₘ c))) =
        (Δ[A] ≫ ((f ≫ (λ_ Y).hom) ⊗ₘ (f ≫ (λ_ Y).hom))) ≫ (λ_ (Y ⊗ Y)).inv by
      rw [Category.assoc, ← whiskerLeft_comp, ← Category.assoc (λ_ A).inv,
        deterministic_leftUnitor_inv_comul, Category.assoc, tensorHom_comp_tensorHom, hinv]
      simp [whiskerLeft_comp]]
  exact ⟨fun h ↦ deterministic_of_eq_copy _ ((cancel_mono (λ_ (Y ⊗ Y)).inv).mp h),
    fun hd ↦ by rw [hd.copy_natural]⟩

/-- Every morphism `f : A ⟶ X ⊗ 𝟙_ C` is deterministic given `X`. -/
theorem isDeterministicGiven_tensorUnit_right {A X : C} (f : A ⟶ X ⊗ 𝟙_ C) :
    IsDeterministicGiven f :=
  ⟨ε[X ⊗ A], isConditional_counit f, by rw [isConditionalDeterministic_iff, copy_unit,
    counit_comul_hom]⟩

end DeterministicGiven

/-! ### 5. Bayesian inverse -/

section BayesianInverse
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- `g : X ⊗ Φ ⟶ Θ` is a **Bayesian inverse** of `f : Θ ⟶ X` with prior `p : Φ ⟶ Θ` if it is a
conditional of `p ≫ Δ[Θ] ≫ (𝟙 Θ ⊗ₘ f) ≫ (β_ Θ X).hom`. -/
def IsBayesianInverse {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X) (g : X ⊗ Φ ⟶ Θ) : Prop :=
  IsConditional (p ≫ Δ[Θ] ≫ (𝟙 Θ ⊗ₘ f) ≫ (β_ Θ X).hom) g

/-- Definitional characterization of `IsBayesianInverse`. -/
theorem isBayesianInverse_def {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X) (g : X ⊗ Φ ⟶ Θ) :
    IsBayesianInverse p f g = IsConditional (p ≫ Δ[Θ] ≫ (𝟙 Θ ⊗ₘ f) ≫ (β_ Θ X).hom) g := by
  with_unfolding_all rfl

private lemma marginalFst_bayesianJoint {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X) :
    marginalFst (p ≫ Δ[Θ] ≫ (𝟙 Θ ⊗ₘ f) ≫ (β_ Θ X).hom) = p ≫ f := by
  rw [marginalFst_comp]; simp

@[simp, grind =] theorem isBayesianInverse_iff {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X)
    (g : X ⊗ Φ ⟶ Θ) : IsBayesianInverse p f g ↔
      condSource (p ≫ f) ≫ (X ◁ g) = p ≫ Δ[Θ] ≫ (Θ ◁ f) ≫ (β_ Θ X).hom := by
  rw [isBayesianInverse_def, isConditional_iff, marginalFst_bayesianJoint]; simp

namespace IsBayesianInverse
/-- Any two Bayesian inverses of `f` with respect to `p` are `(p ≫ f)`-g.a.s. equal. -/
theorem isGASEq₂ {Φ Θ X : C} {p : Φ ⟶ Θ} {f : Θ ⟶ X} {g₁ g₂ : X ⊗ Φ ⟶ Θ}
    (h₁ : IsBayesianInverse p f g₁) (h₂ : IsBayesianInverse p f g₂) :
    IsGASEq₂ (p ≫ f) g₁ g₂ := marginalFst_bayesianJoint p f ▸ IsConditional.isGASEq₂ h₁ h₂

/-- A morphism `(p ≫ f)`-g.a.s. equal to a Bayesian inverse of `f` w.r.t. `p` is one too. -/
theorem of_isGASEq₂ {Φ Θ X : C} {p : Φ ⟶ Θ} {f : Θ ⟶ X} {g₁ g₂ : X ⊗ Φ ⟶ Θ}
    (h₁ : IsBayesianInverse p f g₁) (heq : IsGASEq₂ (p ≫ f) g₁ g₂) :
    IsBayesianInverse p f g₂ := IsConditional.of_isGASEq₂ h₁ (marginalFst_bayesianJoint p f ▸ heq)
end IsBayesianInverse

/-- Every `f : Θ ⟶ X` admits a Bayesian inverse w.r.t. `p : Φ ⟶ Θ` when `[HasConditionals C]`. -/
theorem HasConditionals.exists_isBayesianInverse [HasConditionals C] {Φ Θ X : C}
    (p : Φ ⟶ Θ) (f : Θ ⟶ X) : ∃ g : X ⊗ Φ ⟶ Θ, IsBayesianInverse p f g :=
  HasConditionals.exists_isConditional (p ≫ Δ[Θ] ≫ (𝟙 Θ ⊗ₘ f) ≫ (β_ Θ X).hom)

end BayesianInverse

/-! ### 6. Cartesian and stochastic witnesses -/

section Witnesses

section CartesianWitnesses
open CartesianMonoidalCategory

/-- Braided Cartesian monoidal categories form a Markov category via `CartesianCopyDiscard`
(non-instance to avoid overlapping copy-discard instances). -/
@[expose, instance_reducible] def markovCategoryOfCartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] : MarkovCategory C :=
  { __ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := C)
    discard_natural := fun _ ↦ toUnit_unique _ _ }

/-- Every braided Cartesian monoidal category has conditionals via `markovCategoryOfCartesian`. -/
theorem hasConditionals_of_cartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] :
    @HasConditionals C _ _ (markovCategoryOfCartesian C) := by
  let _ := markovCategoryOfCartesian C
  refine ⟨fun {A X Y} f ↦ ⟨snd X A ≫ marginalSnd f, ?_⟩⟩
  rw [isConditional_iff]; apply CartesianMonoidalCategory.hom_ext
  · have hmf : ∀ {Z : C} (g : Z ⟶ X ⊗ Y), marginalFst g = g ≫ fst X Y := fun g ↦ by
      rw [marginalFst_def, id_tensorHom, toUnit_unique ε[Y] (toUnit Y),
        whiskerLeft_toUnit_comp_rightUnitor_hom]
    rw [← hmf, ← hmf, marginalFst_comp_whiskerLeft, marginalFst_condSource]
  · have hms : ∀ {Z : C} (g : Z ⟶ X ⊗ Y), marginalSnd g = g ≫ snd X Y := fun g ↦ by
      rw [marginalSnd_def, tensorHom_id, toUnit_unique ε[X] (toUnit X),
        whiskerRight_toUnit_comp_leftUnitor_hom]
    have hc : Δ[A] ≫ snd A A = 𝟙 A := by
      rw [← show marginalSnd Δ[A] = Δ[A] ≫ snd A A by
        rw [marginalSnd_def, tensorHom_id, toUnit_unique ε[A] (toUnit A),
          whiskerRight_toUnit_comp_leftUnitor_hom], marginalSnd_copy]
    rw [← hms, ← hms, marginalSnd_comp_whiskerLeft, marginalSnd_condSource, Category.assoc,
      ← Category.assoc (marginalFst f ▷ A), whiskerRight_snd, ← Category.assoc, hc,
      Category.id_comp]

/-- Every braided Cartesian monoidal category is causal via `markovCategoryOfCartesian`. -/
theorem isCausal_of_cartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] :
    @IsCausal C _ _ (markovCategoryOfCartesian C) :=
  let _ := markovCategoryOfCartesian C; let _ := hasConditionals_of_cartesian C
  isCausal_of_hasConditionals

/-- Every morphism in `markovCategoryOfCartesian C` is deterministic given the first factor. -/
theorem isDeterministicGiven_of_cartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] {A X Y : C} (f : A ⟶ X ⊗ Y) :
    let _ := markovCategoryOfCartesian C
    IsDeterministicGiven f := by
  let _ := markovCategoryOfCartesian C
  obtain ⟨c, hc⟩ := (hasConditionals_of_cartesian C).exists_isConditional f
  have hdet : Deterministic c := CartesianCopyDiscard.instDeterministic c
  exact hc.isDeterministicGiven_of_deterministic

/-- In `Type 0`, `b ↦ (b, !b)` admits the explicit conditional `p ↦ !p.1`. -/
theorem isConditional_typesBoolSwap :
    let _ := markovCategoryOfCartesian (Type 0)
    IsConditional (TypeCat.ofHom (fun b : Bool ↦ (b, !b)) : Bool ⟶ Bool ⊗ Bool)
      (TypeCat.ofHom (fun p : Bool ⊗ Bool ↦ !p.1)) := by
  let _ := markovCategoryOfCartesian (Type 0); rw [isConditional_iff]; ext b <;> rfl

/-- In `Type 0`, `b ↦ (b, !b)` is deterministic given the first coordinate. -/
theorem isDeterministicGiven_typesBoolSwap :
    let _ := markovCategoryOfCartesian (Type 0)
    IsDeterministicGiven (TypeCat.ofHom (fun b : Bool ↦ (b, !b)) : Bool ⟶ Bool ⊗ Bool) := by
  let _ := markovCategoryOfCartesian (Type 0); exact isDeterministicGiven_of_cartesian (Type 0) _

/-- In `Type 0`, negation is its own Bayesian inverse for the `true` point prior. -/
theorem isBayesianInverse_typesBoolNot :
    let _ := markovCategoryOfCartesian (Type 0)
    IsBayesianInverse (TypeCat.ofHom (fun _ : PUnit ↦ true) : 𝟙_ (Type 0) ⟶ Bool)
      (TypeCat.ofHom (fun b : Bool ↦ !b))
      (TypeCat.ofHom (fun p : Bool ⊗ PUnit ↦ !p.1)) := by
  let _ := markovCategoryOfCartesian (Type 0); rw [isBayesianInverse_iff]; ext ⟨⟩ <;> rfl

end CartesianWitnesses

section StochWitnesses
open ProbabilityTheory MeasureTheory
open scoped SFinKer

private lemma condSource_state {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {X : C} (p : 𝟙_ C ⟶ X) :
    condSource p = p ≫ Δ[X] ≫ (X ◁ (ρ_ X).inv) := by
  rw [condSource_eq, copy_unit, unitors_inv_equal (C := C),
    ← rightUnitor_inv_naturality_assoc, Category.assoc]; congr 2; monoidal

private lemma condSource_state_comp_counit_state {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) :
    condSource p ≫ (X ◁ (@ComonObj.counit C _ _ (X ⊗ 𝟙_ C)
      (CopyDiscardCategory.comonObj _) ≫ q)) = (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) := by
  rw [whiskerLeft_comp, ← comonObj_tensor_counit_eq,
    condSource_comp_whiskerLeft_counit_assoc, ← Category.assoc p, rightUnitor_inv_naturality,
    Category.assoc, unitors_inv_equal (C := C), ← tensorHom_def]

/-- Two-element measurable space `Bool` in `Stoch.{0}`. -/
noncomputable abbrev boolStoch : Stoch.{0} := ⟨SFinKer.of Bool⟩

/-- Fair Bernoulli coin `𝟙_ Stoch.{0} ⟶ boolStoch`. -/
noncomputable def fairCoinStoch : 𝟙_ Stoch.{0} ⟶ boolStoch :=
  ⟨⟨Kernel.const PUnit.{1} (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩),
    @Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ _
      (@Kernel.const.instIsFiniteKernel _ _ _ _ _ inferInstance)⟩, ⟨fun _ ↦ inferInstance⟩⟩

/-- Mass assigned to `{true}` by `fairCoinStoch`. -/
theorem fairCoinStoch_apply_true (x : PUnit.{1}) :
    fairCoinStoch.hom.hom x {true} = 1 / 2 := by
  with_unfolding_all
    dsimp [fairCoinStoch]
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (.singleton true) (by simp) (by simp),
      show unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (1 / 2 : NNReal) by
        exact NNReal.coe_injective (by norm_num)]
    norm_num

/-- Mass assigned to `{false}` by `fairCoinStoch`. -/
theorem fairCoinStoch_apply_false (x : PUnit.{1}) :
    fairCoinStoch.hom.hom x {false} = 1 / 2 := by
  with_unfolding_all
    dsimp [fairCoinStoch]
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (.singleton false) (by simp) (by simp),
      show unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (1 / 2 : NNReal) by
        exact NNReal.coe_injective (by simp; norm_num)]
    norm_num

/-- Dirac point mass at `true` as a state `𝟙_ Stoch.{0} ⟶ boolStoch`. -/
noncomputable def diracTrueStoch : 𝟙_ Stoch.{0} ⟶ boolStoch :=
  ⟨⟨Kernel.const PUnit.{1} (Measure.dirac true),
    @Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ _
      (@Kernel.const.instIsFiniteKernel _ _ _ _ _ inferInstance)⟩, ⟨fun _ ↦ inferInstance⟩⟩

/-- Mass assigned by `diracTrueStoch` to any set `s`. -/
theorem diracTrueStoch_apply (x : PUnit.{1}) (s : Set Bool) :
    diracTrueStoch.hom.hom x s = s.indicator 1 true := by
  with_unfolding_all
    dsimp [diracTrueStoch]
    simp [Measure.dirac_apply']

/-- First projection `boolStoch ⊗ 𝟙_ Stoch.{0} ⟶ boolStoch` in `Stoch.{0}`. -/
noncomputable def boolProjFst : boolStoch ⊗ 𝟙_ Stoch.{0} ⟶ boolStoch := (ρ_ boolStoch).hom

/-- Definitional formula for `boolProjFst`. -/
theorem boolProjFst_def : boolProjFst = (ρ_ boolStoch).hom := by with_unfolding_all rfl

/-- Constant state returning `true` on `boolStoch ⊗ 𝟙_ Stoch.{0} ⟶ boolStoch`. -/
noncomputable def boolConstTrue : boolStoch ⊗ 𝟙_ Stoch.{0} ⟶ boolStoch :=
  ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ diracTrueStoch

/-- Definitional formula for `boolConstTrue`. -/
theorem boolConstTrue_def :
    boolConstTrue = ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ diracTrueStoch := by
  with_unfolding_all rfl

/-- Two independent fair coin flips `𝟙_ Stoch.{0} ⟶ boolStoch ⊗ boolStoch`. -/
noncomputable def indepCoinsStoch : 𝟙_ Stoch.{0} ⟶ boolStoch ⊗ boolStoch :=
  (λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ fairCoinStoch)

/-- Definitional formula for `indepCoinsStoch`. -/
theorem indepCoinsStoch_def :
    indepCoinsStoch = (λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ fairCoinStoch) := by
  with_unfolding_all rfl

private lemma condSource_state_comp_boolProjFst (p : 𝟙_ Stoch.{0} ⟶ boolStoch) :
    condSource p ≫ (boolStoch ◁ boolProjFst) = p ≫ Δ[boolStoch] := by
  rw [condSource_state, Category.assoc, Category.assoc, ← whiskerLeft_comp,
    boolProjFst, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

private lemma condSource_state_comp_boolConstTrue (p : 𝟙_ Stoch.{0} ⟶ boolStoch) :
    condSource p ≫ (boolStoch ◁ boolConstTrue) =
      (λ_ (𝟙_ Stoch.{0})).inv ≫ (p ⊗ₘ diracTrueStoch) := by
  dsimp only [boolConstTrue]; exact condSource_state_comp_counit_state p diracTrueStoch

private lemma stoch_tensorHom_hom_hom {X₁ Y₁ X₂ Y₂ : Stoch.{0}} (κ : X₁ ⟶ Y₁) (η : X₂ ⟶ Y₂) :
    (κ ⊗ₘ η).hom.hom = κ.hom.hom ∥ₖ η.hom.hom := by
  rw [tensorHom_def, WideSubcategory.comp_def, SFinKer.comp_hom]
  exact Kernel.id_parallelComp_comp_parallelComp_id

private lemma stoch_leftUnitor_inv_tensor_apply {X Y : Stoch.{0}} (κ : 𝟙_ Stoch.{0} ⟶ X)
    (η : 𝟙_ Stoch.{0} ⟶ Y) (s : Set X.obj) (t : Set Y.obj) (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    (((λ_ (𝟙_ Stoch.{0})).inv ≫ (κ ⊗ₘ η)).hom.hom PUnit.unit) (s ×ˢ t) =
      κ.hom.hom PUnit.unit s * η.hom.hom PUnit.unit t := by
  have h2 : ((λ_ (𝟙_ Stoch.{0})).inv).hom.hom =
      Kernel.id.map (fun x : PUnit.{1} ↦ (PUnit.unit, x)) := rfl
  rw [WideSubcategory.comp_def, SFinKer.comp_hom, stoch_tensorHom_hom_hom, h2,
    Kernel.comp_apply' _ _ _ (hs.prod ht), Kernel.id_map (by fun_prop),
    Kernel.deterministic_apply (by fun_prop),
    lintegral_dirac' _ (Kernel.measurable_coe _ (hs.prod ht)), Kernel.parallelComp_apply_prod]

private lemma deterministic_diracTrueStoch : Deterministic diracTrueStoch :=
  ⟨by simp, by
    ext x s hs
    have hL : (diracTrueStoch ≫ Δ[boolStoch]).hom.hom =
        Kernel.copy Bool ∘ₖ diracTrueStoch.hom.hom := rfl
    have hR2 : (Δ[𝟙_ Stoch.{0}]).hom.hom = Kernel.id.map (fun x : PUnit.{1} ↦ (PUnit.unit, x)) := by
      rw [copy_unit]; rfl
    have hsf : IsSFiniteKernel diracTrueStoch.hom.hom := diracTrueStoch.hom.property
    rw [hL, WideSubcategory.comp_def, SFinKer.comp_hom, stoch_tensorHom_hom_hom, hR2,
      Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, Kernel.id_map (by fun_prop),
      Kernel.deterministic_apply (by fun_prop), lintegral_dirac' _ (Kernel.measurable_coe _ hs),
      Kernel.parallelComp_apply]
    dsimp [diracTrueStoch]
    rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs), Measure.dirac_prod_dirac,
      Kernel.copy_apply]⟩

private lemma stoch_fairCoin_copy_apply (b₁ b₂ : Bool) (hne : b₁ ≠ b₂) :
    (fairCoinStoch ≫ Δ[boolStoch]).hom.hom PUnit.unit ({b₁} ×ˢ {b₂}) = 0 := by
  have hc : (fairCoinStoch ≫ Δ[boolStoch]).hom.hom =
      Kernel.copy Bool ∘ₖ fairCoinStoch.hom.hom := rfl
  rw [hc, Kernel.comp_apply' _ _ _ ((MeasurableSet.singleton b₁).prod (.singleton b₂))]
  dsimp [fairCoinStoch]
  rw [show (fun a : Bool ↦ Kernel.copy Bool a ({b₁} ×ˢ {b₂})) = fun _ ↦ 0 by
    ext a; rw [Kernel.copy_apply, Measure.dirac_apply' _ (by measurability)]
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.indicator_apply]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hne
    · rfl, lintegral_zero]

private lemma stoch_fairCoin_true : fairCoinStoch.hom.hom PUnit.unit {true} = 1 / 2 := by
  dsimp [fairCoinStoch]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (.singleton true) (by simp) (by simp),
    show unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (1 / 2 : NNReal) by
      exact NNReal.coe_injective (by norm_num)]
  norm_num

private lemma stoch_fairCoin_false : fairCoinStoch.hom.hom PUnit.unit {false} = 1 / 2 := by
  dsimp [fairCoinStoch]
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (.singleton false) (by simp) (by simp),
    show unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (1 / 2 : NNReal) by
      exact NNReal.coe_injective (by simp; norm_num)]
  norm_num

/-- `boolProjFst` and `boolConstTrue` are distinct morphisms in `Stoch.{0}`. -/
theorem boolProjFst_ne_boolConstTrue : boolProjFst ≠ boolConstTrue := by
  intro h
  have hev := congr_arg (fun κ : boolStoch ⊗ 𝟙_ Stoch.{0} ⟶ boolStoch ↦
    κ.hom.hom (false, PUnit.unit) {true}) h
  have h1 : boolProjFst.hom.hom (false, PUnit.unit) {true} = 0 := by
    have hp : boolProjFst.hom.hom = Kernel.id.map _root_.Prod.fst := rfl
    rw [hp, Kernel.id_map measurable_fst,
      Kernel.deterministic_apply' measurable_fst _ (.singleton true)]; simp
  have h2 : boolConstTrue.hom.hom (false, PUnit.unit) {true} = 1 := by
    have hc : boolConstTrue.hom.hom =
        diracTrueStoch.hom.hom ∘ₖ Kernel.discard (Bool × PUnit.{1}) := rfl
    have hd : Kernel.discard (Bool × PUnit.{1}) (false, PUnit.unit) =
        Measure.dirac PUnit.unit := Kernel.discard_apply _
    rw [hc, Kernel.comp_apply' _ _ _ (.singleton true), hd,
      lintegral_dirac' _ (Kernel.measurable_coe _ (.singleton true))]
    dsimp [diracTrueStoch]; simp [Measure.dirac_apply']
  rw [h1, h2] at hev; norm_num at hev

/-- Despite `boolProjFst ≠ boolConstTrue`, `IsGASEq₂ diracTrueStoch boolProjFst boolConstTrue`. -/
theorem isGASEq₂_diracTrue_boolProjFst_boolConstTrue :
    IsGASEq₂ diracTrueStoch boolProjFst boolConstTrue := by
  rw [isGASEq₂_iff, condSource_state_comp_boolProjFst, condSource_state_comp_boolConstTrue,
    deterministic_diracTrueStoch.copy_natural, copy_unit]

/-- Under `fairCoinStoch`, `boolProjFst` and `boolConstTrue` are **not** g.a.s. equal. -/
theorem not_isGASEq₂_fairCoin_boolProjFst_boolConstTrue :
    ¬ IsGASEq₂ fairCoinStoch boolProjFst boolConstTrue := by
  intro h
  rw [isGASEq₂_iff, condSource_state_comp_boolProjFst, condSource_state_comp_boolConstTrue] at h
  have hev := congr_arg (fun κ : 𝟙_ Stoch.{0} ⟶ boolStoch ⊗ boolStoch ↦
    κ.hom.hom PUnit.unit ({false} ×ˢ {true})) h
  rw [stoch_fairCoin_copy_apply false true (by decide),
    stoch_leftUnitor_inv_tensor_apply fairCoinStoch diracTrueStoch _ _
      (.singleton false) (.singleton true), stoch_fairCoin_false] at hev
  have hd : diracTrueStoch.hom.hom PUnit.unit {true} = 1 := by
    dsimp [diracTrueStoch]; simp [Measure.dirac_apply']
  rw [hd, mul_one, one_div] at hev
  exact absurd hev.symm (ENNReal.inv_ne_zero.mpr (by norm_num))

/-- `fairCoinStoch ≫ Δ[boolStoch]` has conditional `boolProjFst`. -/
theorem isConditional_fairCoin_copy : IsConditional (fairCoinStoch ≫ Δ[boolStoch]) boolProjFst := by
  rw [isConditional_iff, marginalFst_comp_copy, condSource_state_comp_boolProjFst]

/-- `fairCoinStoch ≫ Δ[boolStoch]` is deterministic given the first coordinate. -/
theorem isDeterministicGiven_fairCoin_copy :
    IsDeterministicGiven (fairCoinStoch ≫ Δ[boolStoch]) := by
  have hdet : Deterministic boolProjFst := ⟨by simp, by
    ext : 2
    have hL : (boolProjFst ≫ Δ[boolStoch]).hom.hom = Kernel.copy Bool ∘ₖ boolProjFst.hom.hom := rfl
    have hD : (Δ[boolStoch ⊗ 𝟙_ Stoch.{0}]).hom.hom = Kernel.copy (Bool × PUnit.{1}) := rfl
    have hp : boolProjFst.hom.hom = Kernel.id.map _root_.Prod.fst := rfl
    rw [hL, WideSubcategory.comp_def, SFinKer.comp_hom, stoch_tensorHom_hom_hom, hD, hp,
      Kernel.id_map measurable_fst]
    simp only [Kernel.copy, Kernel.deterministic_comp_deterministic,
      Kernel.deterministic_parallelComp_deterministic]; rfl⟩
  exact isConditional_fairCoin_copy.isDeterministicGiven_of_deterministic

private lemma marginalFst_indepCoinsStoch : marginalFst indepCoinsStoch = fairCoinStoch := by
  change marginalFst ((λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ fairCoinStoch)) = fairCoinStoch
  rw [marginalFst_comp_tensorHom, marginalFst_tensorUnit_left, discard_unit, Category.id_comp]

/-- Two independent fair coins admit conditional `ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch`. -/
theorem isConditional_indepCoinsStoch :
    IsConditional indepCoinsStoch (ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch) := by
  rw [isConditional_iff, marginalFst_indepCoinsStoch]
  exact condSource_state_comp_counit_state fairCoinStoch fairCoinStoch

/-- Two independent fair coins are **not** deterministic given the first coordinate. -/
theorem not_isDeterministicGiven_indepCoinsStoch : ¬ IsDeterministicGiven indepCoinsStoch := by
  rw [isDeterministicGiven_iff_of_isConditional isConditional_indepCoinsStoch,
    isConditionalDeterministic_iff, marginalFst_indepCoinsStoch]
  intro h; rw [comonObj_tensor_comul_eq] at h
  have hL : condSource fairCoinStoch ≫
      (boolStoch ◁ ((ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch) ≫ Δ[boolStoch])) =
      (λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ (fairCoinStoch ≫ Δ[boolStoch])) := by
    rw [Category.assoc]
    exact condSource_state_comp_counit_state fairCoinStoch (fairCoinStoch ≫ Δ[boolStoch])
  have hpair : @ComonObj.comul Stoch.{0} _ _ (boolStoch ⊗ 𝟙_ Stoch.{0})
        (CopyDiscardCategory.comonObj _) ≫
      ((ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch) ⊗ₘ
        (ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch)) =
      ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ indepCoinsStoch := by
    rw [← tensorHom_comp_tensorHom, counit_comul_hom_assoc]; rfl
  have hR : condSource fairCoinStoch ≫
      (boolStoch ◁ (@ComonObj.comul Stoch.{0} _ _ (boolStoch ⊗ 𝟙_ Stoch.{0})
          (CopyDiscardCategory.comonObj _) ≫
        ((ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch) ⊗ₘ
          (ε[boolStoch ⊗ 𝟙_ Stoch.{0}] ≫ fairCoinStoch)))) =
      (λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ indepCoinsStoch) := by
    rw [hpair]; exact condSource_state_comp_counit_state fairCoinStoch indepCoinsStoch
  rw [hL, hR] at h
  have hev := congr_arg
    (fun κ : 𝟙_ Stoch.{0} ⟶ boolStoch ⊗ (boolStoch ⊗ boolStoch) ↦
      κ.hom.hom PUnit.unit ({true} ×ˢ ({true} ×ˢ {false}))) h
  rw [stoch_leftUnitor_inv_tensor_apply fairCoinStoch (fairCoinStoch ≫ Δ[boolStoch]) _ _
      (.singleton true) ((MeasurableSet.singleton true).prod (.singleton false)),
    stoch_leftUnitor_inv_tensor_apply fairCoinStoch indepCoinsStoch _ _
      (.singleton true) ((MeasurableSet.singleton true).prod (.singleton false)),
    stoch_fairCoin_copy_apply true false (by decide), mul_zero] at hev
  dsimp only [indepCoinsStoch] at hev
  rw [stoch_leftUnitor_inv_tensor_apply fairCoinStoch fairCoinStoch _ _
      (.singleton true) (.singleton false), stoch_fairCoin_true, stoch_fairCoin_false] at hev
  norm_num at hev

end StochWitnesses

end Witnesses

end PaperLib.CategoryTheory.MarkovCategory
