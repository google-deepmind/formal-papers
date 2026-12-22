module

public import PaperLib.CategoryTheory.Monoidal.Hopf.ModuleAlgebra
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Dual Hopf Objects and Right-Tensor Adjunctions

This module develops the bridge between exact pairings and left-`C`-linear right-tensor
adjunctions in a monoidal category, together with dual Hopf objects in a symmetric monoidal
category:

1. **Exact pairings and right-tensor adjunctions
   (`CategoryTheory.exactPairingTensorRightAdjunction`,
   `CategoryTheory.exactPairingOfTensorRightAdjunction`)**: an exact pairing `(P, P')` induces a
   right-tensor adjunction `tensorRight P ⊣ tensorRight P'` whose unit and counit are compatible
   with left tensoring by objects of `C`, and conversely any right-tensor adjunction satisfying
   left-tensor compatibility yields an `ExactPairing P P'`. We also provide right-cancellation
   extensionality lemmas (`CategoryTheory.exactPairing_right_ext`,
   `CategoryTheory.exactPairing_tensorRight_ext`).
2. **Dual Hopf objects (`CategoryTheory.dualHopfObj`, `CategoryTheory.dualHopf`)**: given an
   internal Hopf object `H` and an exact pairing `(H, H')` in a symmetric monoidal category `C`,
   `dualHopfObj H H'` equips `H'` with a Hopf object structure via `dualOne`, `dualCounit`,
   `dualMul`, `dualComul`, and `dualAntipode` (as a `def` rather than a global `instance` to avoid
   unit-object diamonds). When `HasRightDual H` holds, `dualHopf H` bundles `Hᘁ` into `Hopf C`.

## Main declarations

* `CategoryTheory.exactPairing_right_ext`, `CategoryTheory.exactPairing_tensorRight_ext`,
  `CategoryTheory.exactPairingTensorRightAdjunction`,
  `CategoryTheory.exactPairingTensorRightAdjunction_unit_app`,
  `CategoryTheory.exactPairingTensorRightAdjunction_counit_app`,
  `CategoryTheory.exactPairingOfTensorRightAdjunction`.
* `CategoryTheory.dualOne`, `CategoryTheory.dualCounit`, `CategoryTheory.dualMul`,
  `CategoryTheory.dualComul`, `CategoryTheory.dualAntipode`,
  `CategoryTheory.dualOne_comp_evaluation`, `CategoryTheory.dualMul_comp_evaluation`,
  `CategoryTheory.dualComul_comp_evaluation`, `CategoryTheory.dualAntipode_comp_evaluation`.
* `CategoryTheory.dualHopfObj`, `CategoryTheory.dualHopfObj_one`,
  `CategoryTheory.dualHopfObj_mul`, `CategoryTheory.dualHopfObj_counit`,
  `CategoryTheory.dualHopfObj_comul`, `CategoryTheory.dualHopfObj_antipode`,
  `CategoryTheory.dualHopf`, `CategoryTheory.dualHopf_X`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj BraidedCategory ExactPairing HasRightDual

/-! ### 1. Exact Pairing Snake Helpers and Right-Tensor Adjunctions -/

section ExactPairingExt

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Morphisms into the right partner `X'` of an exact pairing `(X, X')` are uniquely determined
by pairing with `X` via `ε_ X X'`. -/
lemma exactPairing_right_ext {Z X X' : C} [ExactPairing X X'] {f g : Z ⟶ X'}
    (h : f ▷ X ≫ ε_ X X' = g ▷ X ≫ ε_ X X') : f = g := by
  have hcancel : ∀ (u : Z ⟶ X'),
      tensorRightHomEquiv Z X X' (𝟙_ C) (u ▷ X ≫ ε_ X X') = u ≫ (λ_ X').inv := by
    intro u
    calc
      _ = 𝟙 _ ⊗≫ (Z ◁ η_ X X' ≫ u ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' := by
        dsimp [tensorRightHomEquiv]; monoidal
      _ = u ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = u ≫ (λ_ X').inv := by
        rw [coevaluation_evaluation'']; monoidal
  have h' := congrArg (tensorRightHomEquiv Z X X' (𝟙_ C)) h
  rw [hcancel f, hcancel g] at h'
  exact (cancel_mono (λ_ X').inv).mp h'

/-- Morphisms into `W ⊗ X'` for an exact pairing `(X, X')` are uniquely determined by pairing the
right `X'` tensor factor with `X` via `ε_ X X'`. -/
lemma exactPairing_tensorRight_ext {Z W X X' : C} [ExactPairing X X'] {f g : Z ⟶ W ⊗ X'}
    (h : f ▷ X ≫ (α_ W X' X).hom ≫ W ◁ ε_ X X' =
      g ▷ X ≫ (α_ W X' X).hom ≫ W ◁ ε_ X X') : f = g := by
  have h' : (tensorRightHomEquiv Z X X' W).symm f = (tensorRightHomEquiv Z X X' W).symm g := by
    dsimp [tensorRightHomEquiv]
    simpa only [Category.assoc] using congrArg (· ≫ (ρ_ W).hom) h
  exact (tensorRightHomEquiv Z X X' W).symm.injective h'

/-- The right-tensor adjunction `tensorRight P ⊣ tensorRight P'` (`- ⊗ P ⊣ - ⊗ P'`) induced by an
exact pairing `(P, P')`. -/
noncomputable def exactPairingTensorRightAdjunction (P P' : C) [ExactPairing P P'] :
    tensorRight P ⊣ tensorRight P' :=
  tensorRightAdjunction P P'

/-- `exactPairingTensorRightAdjunction P P'` agrees definitionally with
`CategoryTheory.tensorRightAdjunction P P'`. -/
lemma exactPairingTensorRightAdjunction_def (P P' : C) [ExactPairing P P'] :
    exactPairingTensorRightAdjunction P P' = tensorRightAdjunction P P' := rfl

/-- The unit component `X ⟶ (X ⊗ P) ⊗ P'` of `exactPairingTensorRightAdjunction P P'`. -/
@[simp]
lemma exactPairingTensorRightAdjunction_unit_app (P P' X : C) [ExactPairing P P'] :
    (exactPairingTensorRightAdjunction P P').unit.app X =
      (ρ_ X).inv ≫ (X ◁ η_ P P') ≫ (α_ X P P').inv := by
  simp [exactPairingTensorRightAdjunction, tensorRightAdjunction, tensorRightHomEquiv]

/-- The counit component `(X ⊗ P') ⊗ P ⟶ X` of `exactPairingTensorRightAdjunction P P'`. -/
@[simp]
lemma exactPairingTensorRightAdjunction_counit_app (P P' X : C) [ExactPairing P P'] :
    (exactPairingTensorRightAdjunction P P').counit.app X =
      (α_ X P' P).hom ≫ (X ◁ ε_ P P') ≫ (ρ_ X).hom := by
  simp [exactPairingTensorRightAdjunction, tensorRightAdjunction, tensorRightHomEquiv]

/-- Conversely, a right-tensor adjunction `adj : tensorRight P ⊣ tensorRight P'` whose unit and
counit are compatible with left tensoring by objects of `C` induces an exact pairing `(P, P')`. -/
@[instance_reducible]
def exactPairingOfTensorRightAdjunction {P P' : C} (adj : tensorRight P ⊣ tensorRight P')
    (hunit : ∀ X : C,
      adj.unit.app X =
        (ρ_ X).inv ≫ (X ◁ (adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P'))) ≫ (α_ X P P').inv)
    (hcounit : ∀ X : C,
      adj.counit.app X =
        (α_ X P' P).hom ≫ (X ◁ (((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C))) ≫ (ρ_ X).hom) :
    ExactPairing P P' where
  coevaluation' := adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P')
  evaluation' := ((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C)
  coevaluation_evaluation' := by
    have htri := adj.right_triangle_components (𝟙_ C)
    dsimp [tensorRight] at htri
    rw [hunit (𝟙_ C ⊗ P'), hcounit (𝟙_ C)] at htri
    have h1 := congrArg (fun f ↦ (λ_ P').inv ≫ f ≫ (λ_ P').hom) htri
    simp only [Category.id_comp, Iso.inv_hom_id, comp_whiskerRight, Category.assoc] at h1
    let η₀ : 𝟙_ C ⟶ P ⊗ P' := adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P')
    let ε₀ : P' ⊗ P ⟶ 𝟙_ C := ((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C)
    have hsimp :
        (λ_ P').inv ≫ (ρ_ (𝟙_ C ⊗ P')).inv ≫ ((𝟙_ C ⊗ P') ◁ η₀) ≫
            (α_ (𝟙_ C ⊗ P') P P').inv ≫ ((α_ (𝟙_ C) P' P).hom ▷ P') ≫
            ((𝟙_ C ◁ ε₀) ▷ P') ≫ ((ρ_ (𝟙_ C)).hom ▷ P') ≫ (λ_ P').hom =
          (ρ_ P').inv ≫ (P' ◁ η₀) ≫ (α_ P' P P').inv ≫ (ε₀ ▷ P') ≫ (λ_ P').hom := by
      calc
        _ = 𝟙 _ ⊗≫ (((λ_ P').inv ▷ (𝟙_ C)) ≫ ((𝟙_ C ⊗ P') ◁ η₀)) ⊗≫
              (ε₀ ▷ P') ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ ((P' ◁ η₀) ≫ ((λ_ P').inv ▷ (P ⊗ P'))) ⊗≫ (ε₀ ▷ P') ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
        _ = (ρ_ P').inv ≫ (P' ◁ η₀) ≫ (α_ P' P P').inv ≫ (ε₀ ▷ P') ≫ (λ_ P').hom := by
            monoidal
    rw [hsimp] at h1
    have h2 := congrArg (fun f ↦ (ρ_ P').hom ≫ f ≫ (λ_ P').inv) h1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp] using h2
  evaluation_coevaluation' := by
    have htri := adj.left_triangle_components (𝟙_ C)
    dsimp [tensorRight] at htri
    rw [hunit (𝟙_ C), hcounit (𝟙_ C ⊗ P)] at htri
    have h1 := congrArg (fun f ↦ (λ_ P).inv ≫ f ≫ (λ_ P).hom) htri
    simp only [Category.id_comp, Iso.inv_hom_id, comp_whiskerRight, Category.assoc] at h1
    let η₀ : 𝟙_ C ⟶ P ⊗ P' := adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P')
    let ε₀ : P' ⊗ P ⟶ 𝟙_ C := ((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C)
    have hsimp :
        (λ_ P).inv ≫ ((ρ_ (𝟙_ C)).inv ▷ P) ≫ ((𝟙_ C ◁ η₀) ▷ P) ≫
            ((α_ (𝟙_ C) P P').inv ▷ P) ≫ (α_ (𝟙_ C ⊗ P) P' P).hom ≫
            ((𝟙_ C ⊗ P) ◁ ε₀) ≫ (ρ_ (𝟙_ C ⊗ P)).hom ≫ (λ_ P).hom =
          (λ_ P).inv ≫ (η₀ ▷ P) ≫ (α_ P P' P).hom ≫ (P ◁ ε₀) ≫ (ρ_ P).hom := by
      calc
        _ = 𝟙 _ ⊗≫ (η₀ ▷ P) ⊗≫ (((𝟙_ C ⊗ P) ◁ ε₀) ≫ ((λ_ P).hom ▷ 𝟙_ C)) ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ (η₀ ▷ P) ⊗≫ (((λ_ P).hom ▷ (P' ⊗ P)) ≫ (P ◁ ε₀)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
        _ = (λ_ P).inv ≫ (η₀ ▷ P) ≫ (α_ P P' P).hom ≫ (P ◁ ε₀) ≫ (ρ_ P).hom := by
            monoidal
    rw [hsimp] at h1
    have h2 := congrArg (fun f ↦ (λ_ P).hom ≫ f ≫ (ρ_ P).inv) h1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp] using h2

end ExactPairingExt

section DualHopfData

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- The dual unit morphism `𝟙_ C ⟶ H'` induced by the counit `ε[H]` and an exact pairing
`(H, H')`. -/
def dualOne (H H' : C) [ComonObj H] [ExactPairing H H'] : 𝟙_ C ⟶ H' :=
  η_ H H' ≫ (ε[H] ▷ H') ≫ (λ_ H').hom

/-- Definitional expansion of `dualOne H H'`. -/
lemma dualOne_def (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualOne H H' = η_ H H' ≫ (ε[H] ▷ H') ≫ (λ_ H').hom := rfl

/-- The dual counit morphism `H' ⟶ 𝟙_ C` induced by the unit `η[H]` and an exact pairing
`(H, H')`. -/
def dualCounit (H H' : C) [MonObj H] [ExactPairing H H'] : H' ⟶ 𝟙_ C :=
  (ρ_ H').inv ≫ (H' ◁ η[H]) ≫ ε_ H H'

/-- Definitional expansion of `dualCounit H H'`. -/
lemma dualCounit_def (H H' : C) [MonObj H] [ExactPairing H H'] :
    dualCounit H H' = (ρ_ H').inv ≫ (H' ◁ η[H]) ≫ ε_ H H' := rfl

section Braided

variable [BraidedCategory C]

/-- The dual multiplication `H' ⊗ H' ⟶ H'` dualizing `Δ[H] ≫ (β_ H H).hom` along an exact
pairing `(H, H')`. -/
def dualMul (H H' : C) [ComonObj H] [ExactPairing H H'] : H' ⊗ H' ⟶ H' :=
  (ρ_ (H' ⊗ H')).inv ≫ ((H' ⊗ H') ◁ η_ H H') ≫
    ((H' ⊗ H') ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ H')) ≫
    (α_ (H' ⊗ H') (H ⊗ H) H').inv ≫ (ε_ (H ⊗ H) (H' ⊗ H') ▷ H') ≫ (λ_ H').hom

/-- Definitional expansion of `dualMul H H'`. -/
lemma dualMul_def (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualMul H H' =
      (ρ_ (H' ⊗ H')).inv ≫ ((H' ⊗ H') ◁ η_ H H') ≫
        ((H' ⊗ H') ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ H')) ≫
        (α_ (H' ⊗ H') (H ⊗ H) H').inv ≫ (ε_ (H ⊗ H) (H' ⊗ H') ▷ H') ≫ (λ_ H').hom := rfl

/-- The dual comultiplication `H' ⟶ H' ⊗ H'` dualizing `(β_ H H).hom ≫ μ[H]` along an exact
pairing `(H, H')`. -/
def dualComul (H H' : C) [MonObj H] [ExactPairing H H'] : H' ⟶ H' ⊗ H' :=
  (ρ_ H').inv ≫ (H' ◁ η_ (H ⊗ H) (H' ⊗ H')) ≫
    (H' ◁ (((β_ H H).hom ≫ μ[H]) ▷ (H' ⊗ H'))) ≫
    (α_ H' H (H' ⊗ H')).inv ≫ (ε_ H H' ▷ (H' ⊗ H')) ≫ (λ_ (H' ⊗ H')).hom

/-- Definitional expansion of `dualComul H H'`. -/
lemma dualComul_def (H H' : C) [MonObj H] [ExactPairing H H'] :
    dualComul H H' =
      (ρ_ H').inv ≫ (H' ◁ η_ (H ⊗ H) (H' ⊗ H')) ≫
        (H' ◁ (((β_ H H).hom ≫ μ[H]) ▷ (H' ⊗ H'))) ≫
        (α_ H' H (H' ⊗ H')).inv ≫ (ε_ H H' ▷ (H' ⊗ H')) ≫ (λ_ (H' ⊗ H')).hom := rfl

/-- The dual antipode `H' ⟶ H'` dualizing `𝒮[H]` along an exact pairing `(H, H')`. -/
def dualAntipode (H H' : C) [HopfObj H] [ExactPairing H H'] : H' ⟶ H' :=
  (ρ_ H').inv ≫ (H' ◁ η_ H H') ≫ (α_ H' H H').inv ≫ ((H' ◁ 𝒮[H]) ▷ H') ≫
    (ε_ H H' ▷ H') ≫ (λ_ H').hom

/-- Definitional expansion of `dualAntipode H H'`. -/
lemma dualAntipode_def (H H' : C) [HopfObj H] [ExactPairing H H'] :
    dualAntipode H H' =
      (ρ_ H').inv ≫ (H' ◁ η_ H H') ≫ (α_ H' H H').inv ≫ ((H' ◁ 𝒮[H]) ▷ H') ≫
        (ε_ H H' ▷ H') ≫ (λ_ H').hom := rfl

end Braided

end DualHopfData

section DualHomHelpers

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

private def dualHom {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) : Y' ⟶ X' :=
  (ρ_ Y').inv ≫ (Y' ◁ η_ X X') ≫ (Y' ◁ (f ▷ X')) ≫ (α_ Y' Y X').inv ≫
    (ε_ Y Y' ▷ X') ≫ (λ_ X').hom

private lemma dualHom_comp_evaluation {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) :
    dualHom (X' := X') (Y' := Y') f ▷ X ≫ ε_ X X' = (Y' ◁ f) ≫ ε_ Y Y' := by
  have h1 :
      dualHom (X' := X') (Y' := Y') f ≫ (λ_ X').inv =
        (tensorRightHomEquiv Y' X X' (𝟙_ C)) ((Y' ◁ f) ≫ ε_ Y Y') := by
    dsimp [dualHom, tensorRightHomEquiv]
    rw [comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      associator_inv_naturality_middle_assoc]
  have h2 := congrArg (tensorRightHomEquiv Y' X X' (𝟙_ C)).symm h1
  rw [Equiv.symm_apply_apply] at h2
  calc
    _ = ((dualHom (X' := X') (Y' := Y') f ≫ (λ_ X').inv) ▷ X) ≫
        (α_ (𝟙_ C) X' X).hom ≫ (𝟙_ C ◁ ε_ X X') ≫ (ρ_ (𝟙_ C)).hom := by
      rw [comp_whiskerRight, Category.assoc]
      congr 1
      monoidal
    _ = (Y' ◁ f) ≫ ε_ Y Y' := by
      simpa [tensorRightHomEquiv] using h2

private lemma dualHom_eq_iff {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) (g : Y' ⟶ X') :
    dualHom (X' := X') (Y' := Y') f = g ↔ g ▷ X ≫ ε_ X X' = (Y' ◁ f) ≫ ε_ Y Y' := by
  refine ⟨fun h ↦ h ▸ dualHom_comp_evaluation f, fun h ↦ ?_⟩
  exact exactPairing_right_ext ((dualHom_comp_evaluation f).trans h.symm)

private lemma dualHom_id {X X' : C} [ExactPairing X X'] :
    dualHom (X' := X') (Y' := X') (𝟙 X) = 𝟙 X' := by
  rw [dualHom_eq_iff]
  simp

private lemma dualHom_comp {X X' Y Y' Z Z' : C} [ExactPairing X X'] [ExactPairing Y Y']
    [ExactPairing Z Z'] (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualHom (X' := X') (Y' := Z') (f ≫ g) =
      dualHom (X' := Y') (Y' := Z') g ≫ dualHom (X' := X') (Y' := Y') f := by
  rw [dualHom_eq_iff, comp_whiskerRight, Category.assoc, dualHom_comp_evaluation,
    ← whisker_exchange_assoc, dualHom_comp_evaluation, ← whiskerLeft_comp_assoc]

private lemma dualHom_tensorHom {X₁ X'₁ X₂ X'₂ Y₁ Y'₁ Y₂ Y'₂ : C}
    [ExactPairing X₁ X'₁] [ExactPairing X₂ X'₂] [ExactPairing Y₁ Y'₁] [ExactPairing Y₂ Y'₂]
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    dualHom (X' := X'₂ ⊗ X'₁) (Y' := Y'₂ ⊗ Y'₁) (f ⊗ₘ g) =
      dualHom (X' := X'₂) (Y' := Y'₂) g ⊗ₘ dualHom (X' := X'₁) (Y' := Y'₁) f := by
  rw [dualHom_eq_iff]
  have hL :
      ((dualHom (X' := X'₂) (Y' := Y'₂) g ⊗ₘ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷
          (X₁ ⊗ X₂)) ≫ ε_ (X₁ ⊗ X₂) (X'₂ ⊗ X'₁) =
        ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
          (Y'₂ ◁ (ε_ X₁ X'₁ ▷ X₂)) ⊗≫
          ((dualHom (X' := X'₂) (Y' := Y'₂) g ▷ X₂) ≫ ε_ X₂ X'₂) := by
    calc
      _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
            ((dualHom (X' := X'₂) (Y' := Y'₂) g ▷ ((X'₁ ⊗ X₁) ⊗ X₂)) ≫
              (X'₂ ◁ (ε_ X₁ X'₁ ▷ X₂))) ⊗≫ ε_ X₂ X'₂ := by
          rw [ExactPairing.tensor_evaluation, tensorHom_def']; monoidal
      _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
            (Y'₂ ◁ (ε_ X₁ X'₁ ▷ X₂)) ⊗≫
            ((dualHom (X' := X'₂) (Y' := Y'₂) g ▷ X₂) ≫ ε_ X₂ X'₂) := by
          rw [← whisker_exchange]; monoidal
  rw [hL, dualHom_comp_evaluation g]
  have hmid :
      ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
          (Y'₂ ◁ (ε_ X₁ X'₁ ▷ X₂)) ⊗≫ (Y'₂ ◁ g) ≫ ε_ Y₂ Y'₂ =
        ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
          (Y'₂ ◁ ((X'₁ ⊗ X₁) ◁ g)) ⊗≫ (Y'₂ ◁ (ε_ X₁ X'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by
    calc
      _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
            (Y'₂ ◁ ((ε_ X₁ X'₁ ▷ X₂) ≫ (𝟙_ C ◁ g))) ⊗≫ ε_ Y₂ Y'₂ := by monoidal
      _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
            (Y'₂ ◁ (((X'₁ ⊗ X₁) ◁ g) ≫ (ε_ X₁ X'₁ ▷ Y₂))) ⊗≫ ε_ Y₂ Y'₂ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  calc
    _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
          (Y'₂ ◁ ((X'₁ ⊗ X₁) ◁ g)) ⊗≫ (Y'₂ ◁ (ε_ X₁ X'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := hmid
    _ = 𝟙 _ ⊗≫ (Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ⊗≫
          ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁ ≫ ε_ X₁ X'₁) ▷ Y₂))) ⊗≫
          ε_ Y₂ Y'₂ := by
        have hx :
            ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
                (Y'₂ ◁ ((X'₁ ⊗ X₁) ◁ g)) =
              𝟙 _ ⊗≫ (Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ⊗≫
                ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ Y₂))) ⊗≫ 𝟙 _ := by
          have hx0 :
              ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ X₂) ≫ ((X'₁ ⊗ X₁) ◁ g) =
                ((Y'₁ ⊗ X₁) ◁ g) ≫ ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ Y₂) :=
            (whisker_exchange (dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) g).symm
          calc
            _ = 𝟙 _ ⊗≫ Y'₂ ◁ (((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ X₂) ≫
                  ((X'₁ ⊗ X₁) ◁ g)) ⊗≫ 𝟙 _ := by monoidal
            _ = 𝟙 _ ⊗≫ Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ≫
                  ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ Y₂)) ⊗≫ 𝟙 _ := by
                rw [hx0]
            _ = _ := by monoidal
        calc
          _ = ((Y'₂ ◁ dualHom (X' := X'₁) (Y' := Y'₁) f) ▷ (X₁ ⊗ X₂)) ⊗≫
                (Y'₂ ◁ ((X'₁ ⊗ X₁) ◁ g)) ⊗≫ (Y'₂ ◁ (ε_ X₁ X'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by
              monoidal
          _ = (𝟙 _ ⊗≫ (Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ⊗≫
                ((dualHom (X' := X'₁) (Y' := Y'₁) f ▷ X₁) ▷ Y₂))) ⊗≫ 𝟙 _) ⊗≫
                (Y'₂ ◁ (ε_ X₁ X'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by
              have hx' := congrArg (· ⊗≫ (Y'₂ ◁ (ε_ X₁ X'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂) hx
              simpa only [monoidalComp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
                Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id] using hx'
          _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ⊗≫ (((Y'₁ ◁ f) ≫ ε_ Y₁ Y'₁) ▷ Y₂))) ⊗≫
          ε_ Y₂ Y'₂ := by
        rw [dualHom_comp_evaluation f]
    _ = ((Y'₂ ⊗ Y'₁) ◁ (f ⊗ₘ g)) ≫ ε_ (Y₁ ⊗ Y₂) (Y'₂ ⊗ Y'₁) := by
        rw [ExactPairing.tensor_evaluation, tensorHom_def]
        have hf0 :
            ((Y'₁ ⊗ X₁) ◁ g) ≫ ((Y'₁ ◁ f) ▷ Y₂) =
              ((Y'₁ ◁ f) ▷ X₂) ≫ ((Y'₁ ⊗ Y₁) ◁ g) :=
          whisker_exchange (Y'₁ ◁ f) g
        have hf1 :
            ((Y'₁ ◁ f) ▷ X₂) ≫ ((Y'₁ ⊗ Y₁) ◁ g) =
              (α_ Y'₁ X₁ X₂).hom ≫ (Y'₁ ◁ (f ▷ X₂)) ≫ (Y'₁ ◁ (Y₁ ◁ g)) ≫
                (α_ Y'₁ Y₁ Y₂).inv := by
          calc
            _ = ((Y'₁ ◁ f) ▷ X₂) ≫ (α_ Y'₁ Y₁ X₂).hom ≫ (Y'₁ ◁ (Y₁ ◁ g)) ≫
                  (α_ Y'₁ Y₁ Y₂).inv := by
                rw [associator_inv_naturality_right]; simp
            _ = _ := by rw [associator_naturality_middle_assoc]
        calc
          _ = 𝟙 _ ⊗≫ (Y'₂ ◁ (((Y'₁ ⊗ X₁) ◁ g) ≫ ((Y'₁ ◁ f) ▷ Y₂))) ⊗≫
                (Y'₂ ◁ (ε_ Y₁ Y'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by
              dsimp only [monoidalComp]; monoidal
          _ = 𝟙 _ ⊗≫ (Y'₂ ◁ ((((Y'₁ ◁ f) ▷ X₂) ≫ ((Y'₁ ⊗ Y₁) ◁ g)))) ⊗≫
                (Y'₂ ◁ (ε_ Y₁ Y'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by rw [hf0]
          _ = 𝟙 _ ⊗≫ (Y'₂ ◁ ((α_ Y'₁ X₁ X₂).hom ≫ (Y'₁ ◁ (f ▷ X₂)) ≫
                (Y'₁ ◁ (Y₁ ◁ g)) ≫ (α_ Y'₁ Y₁ Y₂).inv)) ⊗≫
                (Y'₂ ◁ (ε_ Y₁ Y'₁ ▷ Y₂)) ⊗≫ ε_ Y₂ Y'₂ := by rw [hf1]
          _ = _ := by
              rw [← whiskerLeft_comp_assoc]
              monoidal

private lemma dualHom_whiskerLeft {X X' Y₁ Y'₁ Y₂ Y'₂ : C}
    [ExactPairing X X'] [ExactPairing Y₁ Y'₁] [ExactPairing Y₂ Y'₂] (g : Y₁ ⟶ Y₂) :
    dualHom (X' := Y'₁ ⊗ X') (Y' := Y'₂ ⊗ X') (X ◁ g) =
      dualHom (X' := Y'₁) (Y' := Y'₂) g ▷ X' := by
  rw [← id_tensorHom, dualHom_tensorHom, dualHom_id, tensorHom_id]

private lemma dualHom_whiskerRight {X₁ X'₁ X₂ X'₂ Z Z' : C}
    [ExactPairing X₁ X'₁] [ExactPairing X₂ X'₂] [ExactPairing Z Z'] (f : X₁ ⟶ X₂) :
    dualHom (X' := Z' ⊗ X'₁) (Y' := Z' ⊗ X'₂) (f ▷ Z) =
      Z' ◁ dualHom (X' := X'₁) (Y' := X'₂) f := by
  rw [← tensorHom_id, dualHom_tensorHom, dualHom_id, id_tensorHom]

private lemma dualHom_associator_hom {X X' Y Y' Z Z' : C}
    [ExactPairing X X'] [ExactPairing Y Y'] [ExactPairing Z Z'] :
    dualHom (X' := Z' ⊗ (Y' ⊗ X')) (Y' := (Z' ⊗ Y') ⊗ X') (α_ X Y Z).hom =
      (α_ Z' Y' X').hom := by
  rw [dualHom_eq_iff]
  dsimp only [ExactPairing.tensor_evaluation]
  have ha1 :
      ((Y' ◁ (ε_ X X' ▷ Y)) ▷ Z) ≫ (α_ Y' (𝟙_ C ⊗ Y) Z).hom =
        (α_ Y' ((X' ⊗ X) ⊗ Y) Z).hom ≫ (Y' ◁ ((ε_ X X' ▷ Y) ▷ Z)) :=
    associator_naturality_middle _ _ _
  have ha2 :
      ((ε_ X X' ▷ Y) ▷ Z) ≫ (α_ (𝟙_ C) Y Z).hom =
        (α_ (X' ⊗ X) Y Z).hom ≫ (ε_ X X' ▷ (Y ⊗ Z)) :=
    associator_naturality_left _ _ _
  have ha3 :
      (Z' ◁ (Y' ◁ (ε_ X X' ▷ (Y ⊗ Z)))) ≫ (α_ Z' Y' (𝟙_ C ⊗ (Y ⊗ Z))).inv =
        (α_ Z' Y' ((X' ⊗ X) ⊗ (Y ⊗ Z))).inv ≫ ((Z' ⊗ Y') ◁ (ε_ X X' ▷ (Y ⊗ Z))) :=
    associator_inv_naturality_right _ _ _
  calc
    _ = 𝟙 _ ⊗≫ (Z' ◁ (((Y' ◁ (ε_ X X' ▷ Y)) ▷ Z) ≫ (α_ Y' (𝟙_ C ⊗ Y) Z).hom)) ⊗≫
          (Z' ◁ (ε_ Y Y' ▷ Z)) ⊗≫ ε_ Z Z' := by monoidal
    _ = 𝟙 _ ⊗≫ (Z' ◁ ((α_ Y' ((X' ⊗ X) ⊗ Y) Z).hom ≫
          (Y' ◁ (((ε_ X X' ▷ Y) ▷ Z) ≫ (α_ (𝟙_ C) Y Z).hom)))) ⊗≫
          (Z' ◁ (ε_ Y Y' ▷ Z)) ⊗≫ ε_ Z Z' := by
        rw [ha1]; monoidal
    _ = 𝟙 _ ⊗≫ ((Z' ◁ (Y' ◁ (ε_ X X' ▷ (Y ⊗ Z)))) ≫ (α_ Z' Y' (𝟙_ C ⊗ (Y ⊗ Z))).inv) ⊗≫
          (Z' ◁ (ε_ Y Y' ▷ Z)) ⊗≫ ε_ Z Z' := by
        rw [ha2]; monoidal
    _ = 𝟙 _ ⊗≫ (α_ Z' Y' ((X' ⊗ X) ⊗ (Y ⊗ Z))).inv ⊗≫
          ((Z' ⊗ Y') ◁ (ε_ X X' ▷ (Y ⊗ Z))) ⊗≫ (Z' ◁ (ε_ Y Y' ▷ Z)) ⊗≫ ε_ Z Z' := by
        rw [ha3]; monoidal
    _ = _ := by monoidal

private lemma dualHom_associator_inv {X X' Y Y' Z Z' : C}
    [ExactPairing X X'] [ExactPairing Y Y'] [ExactPairing Z Z'] :
    dualHom (X' := (Z' ⊗ Y') ⊗ X') (Y' := Z' ⊗ (Y' ⊗ X')) (α_ X Y Z).inv =
      (α_ Z' Y' X').inv := by
  have h :
      dualHom (X' := (Z' ⊗ Y') ⊗ X') (Y' := Z' ⊗ (Y' ⊗ X')) (α_ X Y Z).inv ≫
          (α_ Z' Y' X').hom = 𝟙 _ := by
    rw [← dualHom_associator_hom (X := X) (Y := Y) (Z := Z), ← dualHom_comp, Iso.hom_inv_id,
      dualHom_id]
  calc
    _ = dualHom (X' := (Z' ⊗ Y') ⊗ X') (Y' := Z' ⊗ (Y' ⊗ X')) (α_ X Y Z).inv ≫
          ((α_ Z' Y' X').hom ≫ (α_ Z' Y' X').inv) := by simp
    _ = (α_ Z' Y' X').inv := by rw [← Category.assoc, h, Category.id_comp]

private lemma dualHom_leftUnitor_hom {X X' : C} [ExactPairing X X'] :
    dualHom (X' := X' ⊗ 𝟙_ C) (Y' := X') (λ_ X).hom = (ρ_ X').inv := by
  rw [dualHom_eq_iff]
  dsimp only [ExactPairing.tensor_evaluation]
  have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [heps]
  monoidal

private lemma dualHom_leftUnitor_inv {X X' : C} [ExactPairing X X'] :
    dualHom (X' := X') (Y' := X' ⊗ 𝟙_ C) (λ_ X).inv = (ρ_ X').hom := by
  have h :
      dualHom (X' := X') (Y' := X' ⊗ 𝟙_ C) (λ_ X).inv ≫ (ρ_ X').inv = 𝟙 _ := by
    rw [← dualHom_leftUnitor_hom (X := X) (X' := X'), ← dualHom_comp, Iso.hom_inv_id,
      dualHom_id]
  calc
    _ = dualHom (X' := X') (Y' := X' ⊗ 𝟙_ C) (λ_ X).inv ≫ ((ρ_ X').inv ≫ (ρ_ X').hom) := by
        simp
    _ = (ρ_ X').hom := by rw [← Category.assoc, h, Category.id_comp]

private lemma dualHom_rightUnitor_hom {X X' : C} [ExactPairing X X'] :
    dualHom (X' := 𝟙_ C ⊗ X') (Y' := X') (ρ_ X).hom = (λ_ X').inv := by
  rw [dualHom_eq_iff]
  dsimp only [ExactPairing.tensor_evaluation]
  have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [heps]
  monoidal

private lemma dualHom_rightUnitor_inv {X X' : C} [ExactPairing X X'] :
    dualHom (X' := X') (Y' := 𝟙_ C ⊗ X') (ρ_ X).inv = (λ_ X').hom := by
  have h :
      dualHom (X' := X') (Y' := 𝟙_ C ⊗ X') (ρ_ X).inv ≫ (λ_ X').inv = 𝟙 _ := by
    rw [← dualHom_rightUnitor_hom (X := X) (X' := X'), ← dualHom_comp, Iso.hom_inv_id,
      dualHom_id]
  calc
    _ = dualHom (X' := X') (Y' := 𝟙_ C ⊗ X') (ρ_ X).inv ≫ ((λ_ X').inv ≫ (λ_ X').hom) := by
        simp
    _ = (λ_ X').hom := by rw [← Category.assoc, h, Category.id_comp]

private lemma dualHom_braiding [SymmetricCategory C] {X X' Y Y' : C}
    [ExactPairing X X'] [ExactPairing Y Y'] :
    dualHom (X' := Y' ⊗ X') (Y' := X' ⊗ Y') (β_ X Y).hom = (β_ X' Y').hom := by
  rw [dualHom_eq_iff]
  have heps : ∀ {A B A' B' : C} [ExactPairing A A'] [ExactPairing B B'],
      ε_ (A ⊗ B) (B' ⊗ A') =
        (α_ B' A' (A ⊗ B)).hom ≫ (B' ◁ (α_ A' A B).inv) ≫ (B' ◁ (ε_ A A' ▷ B)) ≫
          (B' ◁ (λ_ B).hom) ≫ ε_ B B' := by
    intro A B A' B' _ _
    dsimp only [ExactPairing.tensor_evaluation]
    monoidal
  have hL :
      ((β_ X' Y').hom ▷ (X ⊗ Y)) ≫ ε_ (X ⊗ Y) (Y' ⊗ X') =
        tensorμ X' Y' X Y ≫ (ε_ X X' ⊗ₘ ε_ Y Y') ≫ (λ_ (𝟙_ C)).hom := by
    have hnat :
        (Y' ◁ ε_ X X') ≫ (β_ Y' (𝟙_ C)).hom = (β_ Y' (X' ⊗ X)).hom ≫ (ε_ X X' ▷ Y') :=
      braiding_naturality_right Y' (ε_ X X')
    have hnat' :
        ((β_ X' Y').hom ▷ X) ≫ (α_ Y' X' X).hom ≫ (Y' ◁ ε_ X X') ≫ (ρ_ Y').hom =
          (α_ X' Y' X).hom ≫ (X' ◁ (β_ Y' X).hom) ≫ (α_ X' X Y').inv ≫
            (ε_ X X' ▷ Y') ≫ (λ_ Y').hom := by
      have hb1 : (β_ Y' (𝟙_ C)).hom ≫ (λ_ Y').hom = (ρ_ Y').hom := braiding_leftUnitor Y'
      rw [← hb1, ← Category.assoc (Y' ◁ ε_ X X'), hnat, braiding_tensor_right_hom]
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [Iso.hom_inv_id]
      rw [Category.id_comp]
      slice_lhs 1 2 => rw [← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight]
      rw [Category.id_comp]
      simp only [Category.assoc]
    have hnatW := congrArg (· ▷ Y) hnat'
    simp only [comp_whiskerRight] at hnatW
    calc
      ((β_ X' Y').hom ▷ (X ⊗ Y)) ≫ ε_ (X ⊗ Y) (Y' ⊗ X')
        = (α_ (X' ⊗ Y') X Y).inv ≫
            ((((β_ X' Y').hom ▷ X) ≫ (α_ Y' X' X).hom ≫ (Y' ◁ ε_ X X') ≫ (ρ_ Y').hom) ▷ Y) ≫
            ε_ Y Y' := by
          rw [heps (A := X) (B := Y) (A' := X') (B' := Y')]
          simp only [comp_whiskerRight, Category.assoc]
          monoidal
      _ = (α_ (X' ⊗ Y') X Y).inv ≫
            ((α_ X' Y' X).hom ≫ (X' ◁ (β_ Y' X).hom) ≫ (α_ X' X Y').inv ≫
              (ε_ X X' ▷ Y') ≫ (λ_ Y').hom) ▷ Y ≫ ε_ Y Y' := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [reassoc_of% hnatW]
      _ = _ := by
          dsimp only [tensorμ]
          rw [tensorHom_def]
          monoidal
  have hR :
      ((X' ⊗ Y') ◁ (β_ X Y).hom) ≫ ε_ (Y ⊗ X) (X' ⊗ Y') =
        tensorμ X' Y' X Y ≫ (ε_ X X' ⊗ₘ ε_ Y Y') ≫ (λ_ (𝟙_ C)).hom := by
    have hnat :
        (ε_ Y Y' ▷ X) ≫ (β_ (𝟙_ C) X).hom = (β_ (Y' ⊗ Y) X).hom ≫ (X ◁ ε_ Y Y') :=
      braiding_naturality_left (ε_ Y Y') X
    have hnat' :
        (Y' ◁ (β_ X Y).hom) ≫ (α_ Y' Y X).inv ≫ (ε_ Y Y' ▷ X) ≫ (λ_ X).hom =
          (α_ Y' X Y).inv ≫ ((β_ Y' X).hom ▷ Y) ≫ (α_ X Y' Y).hom ≫
            (X ◁ ε_ Y Y') ≫ (ρ_ X).hom := by
      have hb1 : (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom := braiding_rightUnitor X
      rw [← hb1, ← Category.assoc (ε_ Y Y' ▷ X), hnat, braiding_tensor_left_hom]
      have hsym : (Y' ◁ (β_ X Y).hom) ≫ (Y' ◁ (β_ Y X).hom) = 𝟙 _ := by
        rw [← whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id]
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [Iso.inv_hom_id]
      rw [Category.id_comp]
      slice_lhs 1 2 => rw [hsym]
      rw [Category.id_comp]
      simp only [Category.assoc]
    calc
      ((X' ⊗ Y') ◁ (β_ X Y).hom) ≫ ε_ (Y ⊗ X) (X' ⊗ Y')
        = (α_ X' Y' (X ⊗ Y)).hom ≫
            (X' ◁ ((Y' ◁ (β_ X Y).hom) ≫ (α_ Y' Y X).inv ≫ (ε_ Y Y' ▷ X) ≫ (λ_ X).hom)) ≫
            ε_ X X' := by
          rw [heps (A := Y) (B := X) (A' := Y') (B' := X'),
            associator_naturality_right_assoc]
          monoidal
      _ = (α_ X' Y' (X ⊗ Y)).hom ≫
            (X' ◁ ((α_ Y' X Y).inv ≫ ((β_ Y' X).hom ▷ Y) ≫ (α_ X Y' Y).hom ≫
              (X ◁ ε_ Y Y') ≫ (ρ_ X).hom)) ≫ ε_ X X' := by
          rw [hnat']
      _ = _ := by
          dsimp only [tensorμ]
          simp only [whiskerLeft_comp, Category.assoc]
          have hrunit :
              (X' ◁ (ρ_ X).hom) ≫ ε_ X X' =
                (α_ X' X (𝟙_ C)).inv ≫ (ε_ X X' ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
            have htri : (α_ X' X (𝟙_ C)).hom ≫ (X' ◁ (ρ_ X).hom) = (ρ_ (X' ⊗ X)).hom := by
              monoidal
            calc
              _ = (α_ X' X (𝟙_ C)).inv ≫ ((α_ X' X (𝟙_ C)).hom ≫ (X' ◁ (ρ_ X).hom)) ≫
                    ε_ X X' := by monoidal
              _ = (α_ X' X (𝟙_ C)).inv ≫ (ρ_ (X' ⊗ X)).hom ≫ ε_ X X' := by rw [htri]
              _ = _ := by rw [← rightUnitor_naturality]; monoidal
          have hmid :
              (X' ◁ (X ◁ ε_ Y Y')) ≫ (X' ◁ (ρ_ X).hom) ≫ ε_ X X' =
                (α_ X' X (Y' ⊗ Y)).inv ≫ ((X' ⊗ X) ◁ ε_ Y Y') ≫ (ε_ X X' ▷ 𝟙_ C) ≫
                  (λ_ (𝟙_ C)).hom := by
            rw [hrunit, associator_inv_naturality_right_assoc]
          rw [← Category.assoc (X' ◁ (X ◁ ε_ Y Y'))]
          slice_lhs 5 7 => rw [hmid]
          rw [tensorHom_def']
          monoidal
  exact hL.trans hR.symm

private lemma dualHom_tensorμ [SymmetricCategory C] {X₁ X'₁ X₂ X'₂ Y₁ Y'₁ Y₂ Y'₂ : C}
    [ExactPairing X₁ X'₁] [ExactPairing X₂ X'₂] [ExactPairing Y₁ Y'₁] [ExactPairing Y₂ Y'₂] :
    dualHom (X' := (Y'₂ ⊗ Y'₁) ⊗ (X'₂ ⊗ X'₁)) (Y' := (Y'₂ ⊗ X'₂) ⊗ (Y'₁ ⊗ X'₁))
        (tensorμ X₁ X₂ Y₁ Y₂) =
      tensorμ Y'₂ X'₂ Y'₁ X'₁ := by
  dsimp only [tensorμ]
  rw [dualHom_comp (Y' := ((Y'₂ ⊗ Y'₁) ⊗ X'₂) ⊗ X'₁),
    dualHom_comp (Y' := (Y'₂ ⊗ (Y'₁ ⊗ X'₂)) ⊗ X'₁),
    dualHom_comp (Y' := (Y'₂ ⊗ (X'₂ ⊗ Y'₁)) ⊗ X'₁),
    dualHom_comp (Y' := ((Y'₂ ⊗ X'₂) ⊗ Y'₁) ⊗ X'₁),
    dualHom_associator_inv (X := X₁) (Y := Y₁) (Z := X₂ ⊗ Y₂),
    dualHom_whiskerLeft (X := X₁) (Y'₁ := Y'₂ ⊗ (X'₂ ⊗ Y'₁)) (Y'₂ := (Y'₂ ⊗ X'₂) ⊗ Y'₁),
    dualHom_associator_hom (X := Y₁) (Y := X₂) (Z := Y₂),
    dualHom_whiskerLeft (X := X₁) (Y'₁ := Y'₂ ⊗ (Y'₁ ⊗ X'₂)) (Y'₂ := Y'₂ ⊗ (X'₂ ⊗ Y'₁)),
    dualHom_whiskerRight (Z := Y₂) (X'₁ := Y'₁ ⊗ X'₂) (X'₂ := X'₂ ⊗ Y'₁),
    dualHom_braiding (X := X₂) (Y := Y₁),
    dualHom_whiskerLeft (X := X₁) (Y'₁ := (Y'₂ ⊗ Y'₁) ⊗ X'₂) (Y'₂ := Y'₂ ⊗ (Y'₁ ⊗ X'₂)),
    dualHom_associator_inv (X := X₂) (Y := Y₁) (Z := Y₂),
    dualHom_associator_hom (X := X₁) (Y := X₂) (Z := Y₁ ⊗ Y₂)]
  monoidal

end DualHomHelpers

section DualHopfConstruction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

private lemma dualOne_eq_dualHom (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualOne H H' = dualHom (X' := H') (Y' := 𝟙_ C) ε[H] := by
  rw [eq_comm, dualHom_eq_iff]
  have h1 :
      ((ε[H] ▷ H') ▷ H) ≫ ((λ_ H').hom ▷ H) ≫ ε_ H H' =
        (α_ H H' H).hom ≫ (ε[H] ▷ (H' ⊗ H)) ≫ (𝟙_ C ◁ ε_ H H') ≫ (λ_ (𝟙_ C)).hom := by
    calc
      ((ε[H] ▷ H') ▷ H) ≫ ((λ_ H').hom ▷ H) ≫ ε_ H H'
        = (((ε[H] ▷ H') ▷ H) ≫ (α_ (𝟙_ C) H' H).hom) ≫
            ((α_ (𝟙_ C) H' H).inv ≫ ((λ_ H').hom ▷ H)) ≫ ε_ H H' := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ H H' H).hom ≫ (ε[H] ▷ (H' ⊗ H)) ≫ (λ_ (H' ⊗ H)).hom ≫ ε_ H H' := by
          rw [associator_naturality_left]
          have htri : (α_ (𝟙_ C) H' H).inv ≫ ((λ_ H').hom ▷ H) = (λ_ (H' ⊗ H)).hom := by
            monoidal
          rw [htri, Category.assoc]
      _ = _ := by
          have hl := (leftUnitor_naturality (ε_ H H')).symm
          rw [hl]
  have hw := (whisker_exchange ε[H] (ε_ H H')).symm
  calc
    (dualOne H H' ▷ H) ≫ ε_ H H'
      = (η_ H H' ▷ H) ≫ (α_ H H' H).hom ≫ (ε[H] ▷ (H' ⊗ H)) ≫ (𝟙_ C ◁ ε_ H H') ≫
          (λ_ (𝟙_ C)).hom := by
        dsimp only [dualOne]
        simp only [comp_whiskerRight, Category.assoc]
        rw [h1]
    _ = (η_ H H' ▷ H ≫ (α_ H H' H).hom ≫ H ◁ ε_ H H') ≫ (ρ_ H).hom ≫ ε[H] := by
        rw [← Category.assoc (ε[H] ▷ (H' ⊗ H)), hw]
        monoidal
    _ = (𝟙_ C ◁ ε[H]) ≫ ε_ (𝟙_ C) (𝟙_ C) := by
        have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
        rw [evaluation_coevaluation, heps]
        monoidal

private lemma dualCounit_eq_dualHom (H H' : C) [MonObj H] [ExactPairing H H'] :
    dualCounit H H' = dualHom (X' := 𝟙_ C) (Y' := H') η[H] := by
  dsimp only [dualCounit, dualHom]
  have heta : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [heta]
  monoidal

private lemma dualMul_eq_dualHom [BraidedCategory C] (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualMul H H' = dualHom (X' := H') (Y' := H' ⊗ H') (Δ[H] ≫ (β_ H H).hom) := rfl

private lemma dualComul_eq_dualHom [BraidedCategory C] (H H' : C) [MonObj H] [ExactPairing H H'] :
    dualComul H H' = dualHom (X' := H' ⊗ H') (Y' := H') ((β_ H H).hom ≫ μ[H]) := rfl

private lemma dualAntipode_eq_dualHom [BraidedCategory C] (H H' : C) [HopfObj H]
    [ExactPairing H H'] :
    dualAntipode H H' = dualHom (X' := H') (Y' := H') 𝒮[H] := by
  dsimp only [dualAntipode, dualHom]
  rw [associator_inv_naturality_middle_assoc]

/-- Pairing `dualOne H H'` with `H` recovers `ε[H]` up to `(λ_ H).hom`. -/
@[reassoc]
lemma dualOne_comp_evaluation (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualOne H H' ▷ H ≫ ε_ H H' = (λ_ H).hom ≫ ε[H] := by
  rw [dualOne_eq_dualHom, dualHom_comp_evaluation]
  have heps : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [heps]
  monoidal

/-- Pairing `dualMul H H'` with `H` evaluates the two factors of `H' ⊗ H'` against the swapped
coproduct `Δ[H] ≫ (β_ H H).hom`. -/
@[reassoc]
lemma dualMul_comp_evaluation [BraidedCategory C] (H H' : C) [ComonObj H] [ExactPairing H H'] :
    dualMul H H' ▷ H ≫ ε_ H H' =
      ((H' ⊗ H') ◁ (Δ[H] ≫ (β_ H H).hom)) ≫ ε_ (H ⊗ H) (H' ⊗ H') := by
  rw [dualMul_eq_dualHom, dualHom_comp_evaluation]

/-- Pairing `dualComul H H'` with `H ⊗ H` recovers `(β_ H H).hom ≫ μ[H]` paired with `H'`. -/
@[reassoc]
lemma dualComul_comp_evaluation [BraidedCategory C] (H H' : C) [MonObj H] [ExactPairing H H'] :
    dualComul H H' ▷ (H ⊗ H) ≫ ε_ (H ⊗ H) (H' ⊗ H') =
      (H' ◁ ((β_ H H).hom ≫ μ[H])) ≫ ε_ H H' := by
  rw [dualComul_eq_dualHom, dualHom_comp_evaluation]

/-- Pairing `dualAntipode H H'` with `H` applies `𝒮[H]` on the `H` side of `ε_ H H'`. -/
@[reassoc]
lemma dualAntipode_comp_evaluation [BraidedCategory C] (H H' : C) [HopfObj H]
    [ExactPairing H H'] :
    dualAntipode H H' ▷ H ≫ ε_ H H' = (H' ◁ 𝒮[H]) ≫ ε_ H H' := by
  rw [dualAntipode_eq_dualHom, dualHom_comp_evaluation]

section Symmetric

variable [SymmetricCategory C]

/-- The dual Hopf object structure on `H'` induced by a Hopf object `H` and an exact pairing
`(H, H')` in a symmetric monoidal category `C`. Defined as an explicit `def` rather than a global
`instance` to avoid unit-object structure diamonds. -/
@[instance_reducible]
def dualHopfObj (H H' : C) [HopfObj H] [ExactPairing H H'] : HopfObj H' where
  one := dualOne H H'
  mul := dualMul H H'
  one_mul := by
    rw [dualOne_eq_dualHom, dualMul_eq_dualHom,
      ← dualHom_whiskerLeft (X := H) (X' := H') (Y'₁ := H') (Y'₂ := 𝟙_ C),
      ← dualHom_comp (Y' := H' ⊗ H'), Category.assoc]
    have h : Δ[H] ≫ (β_ H H).hom ≫ (H ◁ ε[H]) = (ρ_ H).inv := by
      rw [← BraidedCategory.braiding_naturality_left, ComonObj.counit_comul_assoc,
        leftUnitor_inv_braiding]
    rw [h, dualHom_rightUnitor_inv]
  mul_one := by
    rw [dualOne_eq_dualHom, dualMul_eq_dualHom,
      ← dualHom_whiskerRight (Z := H) (Z' := H') (X'₁ := H') (X'₂ := 𝟙_ C),
      ← dualHom_comp (Y' := H' ⊗ H'), Category.assoc]
    have h : Δ[H] ≫ (β_ H H).hom ≫ (ε[H] ▷ H) = (λ_ H).inv := by
      rw [← BraidedCategory.braiding_naturality_right, ComonObj.comul_counit_assoc,
        rightUnitor_inv_braiding]
    rw [h, dualHom_leftUnitor_inv]
  mul_assoc := by
    rw [dualMul_eq_dualHom,
      ← dualHom_whiskerLeft (X := H) (X' := H') (Y'₁ := H') (Y'₂ := H' ⊗ H'),
      ← dualHom_whiskerRight (Z := H) (Z' := H') (X'₁ := H') (X'₂ := H' ⊗ H'),
      ← dualHom_associator_hom (X := H) (Y := H) (Z := H),
      ← dualHom_comp (Y' := H' ⊗ H'),
      ← dualHom_comp (Y' := H' ⊗ H'),
      ← dualHom_comp (Y' := H' ⊗ (H' ⊗ H'))]
    congr 1
    have hb1 :
        (β_ H H).hom ≫ (H ◁ (Δ[H] ≫ (β_ H H).hom)) =
          (Δ[H] ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (H ◁ (β_ H H).hom) := by
      rw [whiskerLeft_comp, ← BraidedCategory.braiding_naturality_left_assoc]
    have hb2 :
        (β_ H H).hom ≫ ((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom =
          (H ◁ Δ[H]) ≫ (β_ H (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom := by
      rw [comp_whiskerRight, Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc]
    have htail :
        (α_ H H H).inv ≫ (β_ (H ⊗ H) H).hom ≫ (H ◁ (β_ H H).hom) =
          (β_ H (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom := by
      rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, BraidedCategory.yang_baxter]
    calc
      (Δ[H] ≫ (β_ H H).hom) ≫ H ◁ (Δ[H] ≫ (β_ H H).hom)
        = Δ[H] ≫ (Δ[H] ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (H ◁ (β_ H H).hom) := by
          rw [Category.assoc, hb1]
      _ = Δ[H] ≫ (H ◁ Δ[H]) ≫ (α_ H H H).inv ≫ (β_ (H ⊗ H) H).hom ≫ (H ◁ (β_ H H).hom) := by
          rw [ComonObj.comul_assoc_flip_assoc]
      _ = Δ[H] ≫ (H ◁ Δ[H]) ≫ (β_ H (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom := by
          rw [htail]
      _ = ((Δ[H] ≫ (β_ H H).hom) ≫ (Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom := by
          rw [← hb2]; simp only [Category.assoc]
  counit := dualCounit H H'
  comul := dualComul H H'
  counit_comul := by
    rw [dualCounit_eq_dualHom, dualComul_eq_dualHom,
      ← dualHom_whiskerLeft (X := H) (X' := H') (Y'₁ := 𝟙_ C) (Y'₂ := H'),
      ← dualHom_comp (Y' := H' ⊗ H')]
    have h : (H ◁ η[H]) ≫ (β_ H H).hom ≫ μ[H] = (ρ_ H).hom := by
      rw [BraidedCategory.braiding_naturality_right_assoc, MonObj.one_mul,
        braiding_leftUnitor]
    rw [h, dualHom_rightUnitor_hom]
  comul_counit := by
    rw [dualCounit_eq_dualHom, dualComul_eq_dualHom,
      ← dualHom_whiskerRight (Z := H) (Z' := H') (X'₁ := 𝟙_ C) (X'₂ := H'),
      ← dualHom_comp (Y' := H' ⊗ H')]
    have h : (η[H] ▷ H) ≫ (β_ H H).hom ≫ μ[H] = (λ_ H).hom := by
      rw [BraidedCategory.braiding_naturality_left_assoc, MonObj.mul_one,
        braiding_rightUnitor]
    rw [h, dualHom_leftUnitor_hom]
  comul_assoc := by
    rw [dualComul_eq_dualHom,
      ← dualHom_whiskerLeft (X := H) (X' := H') (Y'₁ := H' ⊗ H') (Y'₂ := H'),
      ← dualHom_whiskerRight (Z := H) (Z' := H') (X'₁ := H' ⊗ H') (X'₂ := H'),
      ← dualHom_associator_hom (X := H) (Y := H) (Z := H),
      ← dualHom_comp (Y' := H' ⊗ H'),
      ← dualHom_comp (Y' := (H' ⊗ H') ⊗ H'),
      ← dualHom_comp (Y' := H' ⊗ H')]
    congr 1
    have hb1 : (μ[H] ▷ H) ≫ (β_ H H).hom = (β_ (H ⊗ H) H).hom ≫ (H ◁ μ[H]) :=
      BraidedCategory.braiding_naturality_left μ[H] H
    have hb2 : (H ◁ μ[H]) ≫ (β_ H H).hom = (β_ H (H ⊗ H)).hom ≫ (μ[H] ▷ H) :=
      BraidedCategory.braiding_naturality_right H μ[H]
    have htail :
        ((β_ H H).hom ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (α_ H H H).inv =
          (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (β_ H (H ⊗ H)).hom := by
      rw [← cancel_epi (α_ H H H).inv, ← cancel_mono (α_ H H H).hom,
        BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
        BraidedCategory.yang_baxter]
    calc
      ((β_ H H).hom ≫ μ[H]) ▷ H ≫ (β_ H H).hom ≫ μ[H]
        = ((β_ H H).hom ▷ H) ≫ ((μ[H] ▷ H) ≫ (β_ H H).hom) ≫ μ[H] := by
          rw [comp_whiskerRight]; simp only [Category.assoc]
      _ = ((β_ H H).hom ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (H ◁ μ[H]) ≫ μ[H] := by
          rw [hb1]; simp only [Category.assoc]
      _ = (((β_ H H).hom ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (α_ H H H).inv) ≫
            ((α_ H H H).hom ≫ (H ◁ μ[H]) ≫ μ[H]) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (β_ H (H ⊗ H)).hom ≫ (μ[H] ▷ H) ≫ μ[H] := by
          rw [← MonObj.mul_assoc, htail]; simp only [Category.assoc]
      _ = ((α_ H H H).hom ≫ H ◁ ((β_ H H).hom ≫ μ[H])) ≫ (β_ H H).hom ≫ μ[H] := by
          rw [← reassoc_of% hb2]
          simp only [whiskerLeft_comp, Category.assoc]
  mul_comul := by
    rw [dualMul_eq_dualHom, dualComul_eq_dualHom,
      ← dualHom_tensorHom (X'₁ := H' ⊗ H') (Y'₁ := H') (X'₂ := H' ⊗ H') (Y'₂ := H'),
      ← dualHom_tensorHom (X'₁ := H') (Y'₁ := H' ⊗ H') (X'₂ := H') (Y'₂ := H' ⊗ H'),
      ← dualHom_tensorμ (X₁ := H) (X₂ := H) (Y₁ := H) (Y₂ := H),
      ← dualHom_comp (Y' := H'),
      ← dualHom_comp (Y' := (H' ⊗ H') ⊗ (H' ⊗ H')),
      ← dualHom_comp (Y' := (H' ⊗ H') ⊗ (H' ⊗ H'))]
    congr 1
    have htd : tensorδ H H H H = tensorμ H H H H := by
      dsimp only [tensorδ, tensorμ]
      rw [SymmetricCategory.braiding_swap_eq_inv_braiding H H]
    have hT2 : tensorμ H H H H ≫ tensorμ H H H H = 𝟙 _ := by
      calc
        _ = tensorμ H H H H ≫ tensorδ H H H H := by rw [htd]
        _ = 𝟙 _ := tensorμ_tensorδ H H H H
    have hBT :
        (β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H =
          tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
      have h1 := congrArg (fun f ↦ tensorμ H H H H ≫ f ≫ tensorμ H H H H)
        (SymmetricCategory.tensorμ_braid_swap H H)
      simpa only [Category.assoc, reassoc_of% hT2, hT2, Category.comp_id] using h1
    have hmid :
        (β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).hom =
          ((β_ H H).hom ⊗ₘ (β_ H H).hom) ≫ tensorμ H H H H ≫
            ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
      calc
        _ = tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) ≫
              (β_ (H ⊗ H) (H ⊗ H)).hom := by rw [reassoc_of% hBT]
        _ = tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).hom ≫
              ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
            rw [BraidedCategory.braiding_naturality]
        _ = _ := by rw [← Category.assoc, SymmetricCategory.tensorμ_braid_swap, Category.assoc]
    calc
      ((β_ H H).hom ≫ μ[H]) ≫ Δ[H] ≫ (β_ H H).hom
        = (β_ H H).hom ≫ (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (μ[H] ⊗ₘ μ[H]) ≫
            (β_ H H).hom := by
          rw [Category.assoc, BimonObj.mul_comul_assoc]
      _ = (Δ[H] ⊗ₘ Δ[H]) ≫
            ((β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).hom) ≫
            (μ[H] ⊗ₘ μ[H]) := by
          rw [← BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
          simp only [Category.assoc]
      _ = _ := by
          rw [hmid, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
          simp only [Category.assoc]
  one_comul := by
    change dualOne H H' ≫ dualComul H H' = (λ_ (𝟙_ C)).inv ≫ (dualOne H H' ⊗ₘ dualOne H H')
    rw [dualOne_eq_dualHom, dualComul_eq_dualHom,
      ← dualHom_comp (Y' := H'), ← dualHom_tensorHom,
      ← dualHom_rightUnitor_hom (X := 𝟙_ C) (X' := 𝟙_ C),
      ← dualHom_comp (Y' := 𝟙_ C ⊗ 𝟙_ C)]
    have h :
        ((β_ H H).hom ≫ μ[H] ≫ ε[H]) =
          (ε[H] ⊗ₘ ε[H]) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [Bimon.mul_counit, ← BraidedCategory.braiding_naturality_assoc,
        braiding_tensorUnit_left]
      simp [unitors_equal]
    rw [Category.assoc, h]
  mul_counit := by
    change dualMul H H' ≫ dualCounit H H' =
      (dualCounit H H' ⊗ₘ dualCounit H H') ≫ (λ_ (𝟙_ C)).hom
    rw [dualMul_eq_dualHom, dualCounit_eq_dualHom, ← dualHom_comp (Y' := H'),
      ← dualHom_tensorHom, ← dualHom_rightUnitor_inv (X := 𝟙_ C) (X' := 𝟙_ C),
      ← dualHom_comp (Y' := 𝟙_ C ⊗ 𝟙_ C)]
    have h :
        (η[H] ≫ Δ[H] ≫ (β_ H H).hom) =
          (ρ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H]) := by
      rw [Bimon.one_comul_assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
      simp [unitors_equal, unitors_inv_equal]
    rw [h]
  one_counit := by
    rw [dualOne_eq_dualHom, dualCounit_eq_dualHom, ← dualHom_comp (Y' := H'),
      BimonObj.one_counit, dualHom_id]
  antipode := dualAntipode H H'
  antipode_left := by
    rw [dualComul_eq_dualHom, dualAntipode_eq_dualHom, dualMul_eq_dualHom,
      dualCounit_eq_dualHom, dualOne_eq_dualHom,
      ← dualHom_whiskerLeft (X := H) (X' := H') (Y'₁ := H') (Y'₂ := H'),
      ← dualHom_comp (Y' := H' ⊗ H'),
      ← dualHom_comp (Y' := H' ⊗ H'), ← dualHom_comp (Y' := 𝟙_ C)]
    have h :
        Δ[H] ≫ (β_ H H).hom ≫ (H ◁ 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H] = ε[H] ≫ η[H] := by
      rw [BraidedCategory.braiding_naturality_right_assoc,
        ← Category.assoc (β_ H H).hom (β_ H H).hom, SymmetricCategory.symmetry,
        Category.id_comp, HopfObj.antipode_left]
    rw [Category.assoc, Category.assoc, h]
  antipode_right := by
    rw [dualComul_eq_dualHom, dualAntipode_eq_dualHom, dualMul_eq_dualHom,
      dualCounit_eq_dualHom, dualOne_eq_dualHom,
      ← dualHom_whiskerRight (Z := H) (Z' := H') (X'₁ := H') (X'₂ := H'),
      ← dualHom_comp (Y' := H' ⊗ H'),
      ← dualHom_comp (Y' := H' ⊗ H'), ← dualHom_comp (Y' := 𝟙_ C)]
    have h :
        Δ[H] ≫ (β_ H H).hom ≫ (𝒮[H] ▷ H) ≫ (β_ H H).hom ≫ μ[H] = ε[H] ≫ η[H] := by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        ← Category.assoc (β_ H H).hom (β_ H H).hom, SymmetricCategory.symmetry,
        Category.id_comp, HopfObj.antipode_right]
    rw [Category.assoc, Category.assoc, h]

/-- Unit projection of `dualHopfObj H H'`. -/
@[simp]
lemma dualHopfObj_one (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualHopfObj H H').one = dualOne H H' := rfl

/-- Multiplication projection of `dualHopfObj H H'`. -/
@[simp]
lemma dualHopfObj_mul (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualHopfObj H H').mul = dualMul H H' := rfl

/-- Counit projection of `dualHopfObj H H'`. -/
@[simp]
lemma dualHopfObj_counit (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualHopfObj H H').counit = dualCounit H H' := rfl

/-- Comultiplication projection of `dualHopfObj H H'`. -/
@[simp]
lemma dualHopfObj_comul (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualHopfObj H H').comul = dualComul H H' := rfl

/-- Antipode projection of `dualHopfObj H H'`. -/
@[simp]
lemma dualHopfObj_antipode (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualHopfObj H H').antipode = dualAntipode H H' := rfl

/-- The dual Hopf monoid `Hᘁ` bundled into `Hopf C` when `H` has a right dual. -/
def dualHopf (H : C) [HopfObj H] [HasRightDual H] : Hopf C :=
  let _ := dualHopfObj H Hᘁ
  ⟨Hᘁ⟩

/-- Underlying object of `dualHopf H`. -/
@[simp]
lemma dualHopf_X (H : C) [HopfObj H] [HasRightDual H] : (dualHopf H).X = Hᘁ := rfl

end Symmetric

end DualHopfConstruction

end CategoryTheory
