/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.Hopf.DualHopf

import PaperLib.CategoryTheory.Monoidal.Hopf.AdjointAction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable

/-!
# Module--Comodule Algebra Duality and Doi--Hopf Modules

This module develops the duality between left module algebras over a Hopf object `H` and right
comodule algebras over a dual partner `H'` in a symmetric monoidal category, together with the
category of left-right `(A, B)`-Doi--Hopf modules in a braided monoidal category, proved
unconditionally under standard Lean axioms:

1. **Module-algebra / comodule-algebra duality (`CategoryTheory.dualCoactionOfAction`,
   `CategoryTheory.dualActionOfCoaction`, `CategoryTheory.dualCoactionEquiv`)**: for an exact
   pairing `(H, H')` in a braided monoidal category, `dualCoactionOfAction` and
   `dualActionOfCoaction` relate morphisms `H ⊗ A ⟶ A` and `A ⟶ A ⊗ H'`, forming a bijection in a
   symmetric monoidal category. When `H` is a Hopf object in a symmetric monoidal category, this
   bijection restricts to a correspondence between left `H`-modules and right `H'`-comodules
   (`CategoryTheory.dualRightComodObj`, `CategoryTheory.ofDualRightComodObj`), and further to a
   correspondence between left `H`-module algebras and right `H'`-comodule algebras
   (`CategoryTheory.isRightComodAlgebra_dualRightComodObj`,
   `CategoryTheory.isLeftModAlgebra_ofDualRightComodObj`,
   `CategoryTheory.isLeftModAlgebra_iff_isRightComodAlgebra_dualRightComodObj`).
2. **Left-right Doi--Hopf modules (`CategoryTheory.IsDoiHopfMod`, `CategoryTheory.DoiHopfMod`)**:
   for a bimonoid `B` and right `B`-comodule `A` on a monoid in a braided monoidal category,
   defines left-right `(A, B)`-Doi--Hopf modules, characterizes them via right `B`-colinearity of
   the `A`-action (`CategoryTheory.isDoiHopfMod_iff_isRightComodHom`), constructs the category
   `DoiHopfMod C B A` with its faithful conservative forgetful functor `DoiHopfMod.forget`, and
   exhibits `DoiHopfMod.regular` when `[IsRightComodAlgebra B A]`.
3. **Concrete finite-projective witness**: verifies `HasRightDual`, `dualHopfObj`,
   `dualRightComodObj`, `isRightComodAlgebra_dualRightComodObj`, and `DoiHopfMod.regular` on the
   non-commutative finite-rank Hopf algebra `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` in
   `ModuleCat ℤ`.

## Main definitions

* `CategoryTheory.dualCoactionOfAction`, `CategoryTheory.dualActionOfCoaction`,
  `CategoryTheory.dualCoactionEquiv`: action--coaction transposition along an exact pairing.
* `CategoryTheory.dualRightComodObj`, `CategoryTheory.ofDualRightComodObj`: mutually inverse
  correspondences between left `H`-modules and right `H'`-comodules over `dualHopfObj H H'`.
* `CategoryTheory.IsDoiHopfMod`, `CategoryTheory.DoiHopfMod`, `CategoryTheory.DoiHopfMod.Hom`,
  `CategoryTheory.DoiHopfMod.Hom.mk'`, `CategoryTheory.DoiHopfMod.Hom.mk''`,
  `CategoryTheory.DoiHopfMod.forget`, `CategoryTheory.DoiHopfMod.forgetToMod`,
  `CategoryTheory.DoiHopfMod.forgetToRightComod`, `CategoryTheory.DoiHopfMod.regular`:
  left-right `(A, B)`-Doi--Hopf modules, their category, forgetful functors, and regular object.

## Main results

* `CategoryTheory.dualCoactionOfAction_comp_evaluation`,
  `CategoryTheory.dualActionOfCoaction_dualCoactionOfAction`,
  `CategoryTheory.dualCoactionOfAction_dualActionOfCoaction`: evaluation and inversion laws for
  action--coaction transposition.
* `CategoryTheory.dualRightComodObj_coaction`, `CategoryTheory.ofDualRightComodObj_smul`,
  `CategoryTheory.ofDualRightComodObj_dualRightComodObj`,
  `CategoryTheory.dualRightComodObj_ofDualRightComodObj`: projection and round-trip identities
  for `dualRightComodObj` and `ofDualRightComodObj`.
* `CategoryTheory.isLeftModAlgebra_iff_isRightComodAlgebra_dualRightComodObj`,
  `CategoryTheory.isRightComodAlgebra_dualRightComodObj`,
  `CategoryTheory.isLeftModAlgebra_ofDualRightComodObj`: duality between left `H`-module algebras
  and right `H'`-comodule algebras.
* `CategoryTheory.isDoiHopfMod_iff`, `CategoryTheory.IsDoiHopfMod.isRightComodHom_smul`,
  `CategoryTheory.isDoiHopfMod_iff_isRightComodHom`, `CategoryTheory.IsDoiHopfMod.of_regular`:
  colinearity characterization and regular Doi--Hopf module instance.
* `CategoryTheory.DoiHopfMod.hom_ext`, `CategoryTheory.DoiHopfMod.id_hom'`,
  `CategoryTheory.DoiHopfMod.comp_hom'`, `CategoryTheory.DoiHopfMod.instFaithfulForget`,
  `CategoryTheory.DoiHopfMod.instReflectsIsomorphismsForget`, `CategoryTheory.DoiHopfMod.mkIso'`,
  `CategoryTheory.DoiHopfMod.mkIso`: morphism extensionality, faithfulness, and conservativity.

## References

* Y. Doi, *Unifying Hopf modules*, J. Algebra **153** (1992), 373–385,
  doi:10.1016/0021-8693(92)90160-N.
* M. Koppinen, *Variations on the smash product with applications to group-graded rings*, J. Pure
  Appl. Algebra **104** (1995), 61–80, doi:10.1016/0022-4049(94)00124-2.
* S. Caenepeel, G. Militaru, and S. Zhu, *Doi–Hopf modules, Yetter–Drinfel’d modules and
  Frobenius type properties*, Trans. Amer. Math. Soc. **349** (1997), 4311–4342,
  doi:10.1090/S0002-9947-97-02004-7.
* S. Caenepeel, G. Militaru, and S. Zhu, *Frobenius and Separable Functors for Generalized Module
  Categories and Nonlinear Equations*, Lecture Notes in Mathematics **1787**, Springer-Verlag,
  Berlin, 2002, doi:10.1007/b83849.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society, Providence, RI, 1993, doi:10.1090/cbms/082.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series
  **29**, American Mathematical Society, Providence, RI, 2010, doi:10.1090/crmm/029.
* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).

## Tags

Hopf object, module algebra, comodule algebra, Doi--Hopf module, monoidal category
-/

public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj BraidedCategory ExactPairing HasRightDual
open scoped ModObj MonoidalLeftAction

/-! ### 1. Module--Comodule Algebra Duality -/

section ActionCoactionDuality

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

section Braided

variable [BraidedCategory C]

/-- Dualize a left action-shaped morphism `φ : H ⊗ A ⟶ A` into a right coaction-shaped morphism
`A ⟶ A ⊗ H'` along an exact pairing `(H, H')`. -/
@[expose]
def dualCoactionOfAction (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) : A ⟶ A ⊗ H' :=
  (λ_ A).inv ≫ (η_ H H' ▷ A) ≫ (α_ H H' A).hom ≫ (H ◁ (β_ H' A).hom) ≫
    (α_ H A H').inv ≫ (φ ▷ H')

/-- Definitional expansion of `dualCoactionOfAction H H' A φ`. -/
lemma dualCoactionOfAction_def (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    dualCoactionOfAction H H' A φ =
      (λ_ A).inv ≫ (η_ H H' ▷ A) ≫ (α_ H H' A).hom ≫ (H ◁ (β_ H' A).hom) ≫
        (α_ H A H').inv ≫ (φ ▷ H') := rfl

/-- Dualize a right coaction-shaped morphism `c : A ⟶ A ⊗ H'` into a left action-shaped morphism
`H ⊗ A ⟶ A` along an exact pairing `(H, H')`. -/
@[expose]
def dualActionOfCoaction (H H' A : C) [ExactPairing H H'] (c : A ⟶ A ⊗ H') : H ⊗ A ⟶ A :=
  (β_ H A).hom ≫ (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') ≫ (ρ_ A).hom

/-- Definitional expansion of `dualActionOfCoaction H H' A c`. -/
lemma dualActionOfCoaction_def (H H' A : C) [ExactPairing H H'] (c : A ⟶ A ⊗ H') :
    dualActionOfCoaction H H' A c =
      (β_ H A).hom ≫ (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') ≫ (ρ_ A).hom := rfl

end Braided

private lemma comp_whiskerLeft_dualCounit {Z A H H' : C} [MonObj H] [ExactPairing H H']
    (f : Z ⟶ A ⊗ H') :
    f ≫ (A ◁ dualCounit H H') =
      (ρ_ Z).inv ≫ (Z ◁ η[H]) ≫ (f ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') := by
  rw [dualCounit_def]
  have h1 : A ◁ (ρ_ H').inv = (ρ_ (A ⊗ H')).inv ≫ (α_ A H' (𝟙_ C)).hom := by monoidal
  simp only [whiskerLeft_comp]
  rw [reassoc_of% h1, reassoc_of% (rightUnitor_inv_naturality f),
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc]

private lemma double_coaction_comp_evaluation {Z W V H H' : C} [ExactPairing H H']
    (c₁ : Z ⟶ W ⊗ H') (c₂ : W ⟶ V ⊗ H') :
    ((c₁ ≫ (c₂ ▷ H') ≫ (α_ V H' H').hom) ▷ (H ⊗ H)) ≫
        (α_ V (H' ⊗ H') (H ⊗ H)).hom ≫ (V ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
      (α_ Z H H).inv ≫
        (((c₁ ▷ H) ≫ (α_ W H' H).hom ≫ (W ◁ ε_ H H') ≫ (ρ_ W).hom) ▷ H) ≫
        (c₂ ▷ H) ≫ (α_ V H' H).hom ≫ (V ◁ ε_ H H') := by
  dsimp only [ExactPairing.tensor_evaluation]
  calc
    _ = (c₁ ▷ (H ⊗ H)) ⊗≫
          ((c₂ ▷ ((H' ⊗ H) ⊗ H)) ≫ ((V ⊗ H') ◁ (ε_ H H' ▷ H))) ⊗≫
          (V ◁ ε_ H H') := by
        simp only [comp_whiskerRight, Category.assoc]
        monoidal
    _ = (c₁ ▷ (H ⊗ H)) ⊗≫
          ((W ◁ (ε_ H H' ▷ H)) ≫ (c₂ ▷ (𝟙_ C ⊗ H))) ⊗≫
          (V ◁ ε_ H H') := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [comp_whiskerRight, Category.assoc]
        monoidal

section Symmetric

variable [SymmetricCategory C]

private lemma braid_eps_swap (B H H' : C) [ExactPairing H H'] :
    ((β_ H' B).hom ▷ H) ≫ (α_ B H' H).hom ≫ (B ◁ ε_ H H') =
      (α_ H' B H).hom ≫ (H' ◁ (β_ B H).hom) ≫ (α_ H' H B).inv ≫
        (ε_ H H' ▷ B) ≫ (λ_ B).hom ≫ (ρ_ B).inv := by
  have hnat : (ε_ H H' ▷ B) ≫ (β_ (𝟙_ C) B).hom = (β_ (H' ⊗ H) B).hom ≫ (B ◁ ε_ H H') :=
    braiding_naturality_left (ε_ H H') B
  have hbunit : (β_ (𝟙_ C) B).hom = (λ_ B).hom ≫ (ρ_ B).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hbunit, braiding_tensor_left_hom] at hnat
  have h1 := congrArg ((α_ H' B H).hom ≫ (H' ◁ (β_ B H).hom) ≫ (α_ H' H B).inv ≫ ·) hnat.symm
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id,
    Category.id_comp] using h1

/-- Pairing the right `H'` tensor factor of `dualCoactionOfAction H H' A φ` with `H` recovers
`(β_ A H).hom ≫ φ ≫ (ρ_ A).inv`. -/
@[reassoc]
lemma dualCoactionOfAction_comp_evaluation (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    (dualCoactionOfAction H H' A φ ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
      (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
  have hφ :
      ((φ ▷ H') ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
        (α_ (H ⊗ A) H' H).hom ≫ ((H ⊗ A) ◁ ε_ H H') ≫ (φ ▷ 𝟙_ C) := by
    rw [associator_naturality_left_assoc, whisker_exchange]
  dsimp only [dualCoactionOfAction]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hφ]
  calc
    _ = 𝟙 _ ⊗≫ (η_ H H' ▷ (A ⊗ H)) ⊗≫
          (H ◁ (((β_ H' A).hom ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H'))) ⊗≫
          (φ ▷ 𝟙_ C) := by
        simp only [whiskerLeft_comp]
        monoidal
    _ = 𝟙 _ ⊗≫ ((η_ H H' ▷ (A ⊗ H)) ≫ ((H ⊗ H') ◁ (β_ A H).hom)) ⊗≫
          (H ◁ ε_ H H' ▷ A) ⊗≫ (φ ▷ 𝟙_ C) := by
        rw [braid_eps_swap A H H']
        simp only [whiskerLeft_comp]
        monoidal
    _ = (β_ A H).hom ⊗≫ (η_ H H' ▷ H ⊗≫ H ◁ ε_ H H') ▷ A ⊗≫ (φ ▷ 𝟙_ C) := by
        rw [← whisker_exchange]
        monoidal
    _ = (β_ A H).hom ≫ (ρ_ (H ⊗ A)).inv ≫ (φ ▷ 𝟙_ C) := by
        rw [evaluation_coevaluation'']
        monoidal
    _ = (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
        rw [← rightUnitor_inv_naturality]

/-- `dualActionOfCoaction` is a left inverse to `dualCoactionOfAction` in a symmetric monoidal
category. -/
@[simp]
lemma dualActionOfCoaction_dualCoactionOfAction (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    dualActionOfCoaction H H' A (dualCoactionOfAction H H' A φ) = φ := by
  dsimp only [dualActionOfCoaction]
  rw [dualCoactionOfAction_comp_evaluation_assoc, Iso.inv_hom_id, Category.comp_id,
    SymmetricCategory.symmetry_assoc]

/-- `dualCoactionOfAction` is a left inverse to `dualActionOfCoaction` in a symmetric monoidal
category. -/
@[simp]
lemma dualCoactionOfAction_dualActionOfCoaction (H H' A : C) [ExactPairing H H']
    (c : A ⟶ A ⊗ H') :
    dualCoactionOfAction H H' A (dualActionOfCoaction H H' A c) = c := by
  apply exactPairing_tensorRight_ext (X := H)
  rw [dualCoactionOfAction_comp_evaluation]
  dsimp only [dualActionOfCoaction]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, SymmetricCategory.symmetry_assoc]

/-- Equivalence `(H ⊗ A ⟶ A) ≃ (A ⟶ A ⊗ H')` between left `H`-actions and right `H'`-coactions for
an exact pairing `(H, H')` in a symmetric monoidal category. -/
@[expose]
def dualCoactionEquiv (H H' A : C) [ExactPairing H H'] : (H ⊗ A ⟶ A) ≃ (A ⟶ A ⊗ H') where
  toFun := dualCoactionOfAction H H' A
  invFun := dualActionOfCoaction H H' A
  left_inv := dualActionOfCoaction_dualCoactionOfAction H H' A
  right_inv := dualCoactionOfAction_dualActionOfCoaction H H' A

/-- Forward application of `dualCoactionEquiv H H' A`. -/
@[simp]
lemma dualCoactionEquiv_apply (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    dualCoactionEquiv H H' A φ = dualCoactionOfAction H H' A φ := rfl

/-- Inverse application of `dualCoactionEquiv H H' A`. -/
@[simp]
lemma dualCoactionEquiv_symm_apply (H H' A : C) [ExactPairing H H'] (c : A ⟶ A ⊗ H') :
    (dualCoactionEquiv H H' A).symm c = dualActionOfCoaction H H' A c := rfl

private lemma coaction_counit_dualCoactionOfAction_iff (H H' A : C) [HopfObj H] [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    dualCoactionOfAction H H' A φ ≫ (A ◁ dualCounit H H') = (ρ_ A).inv ↔
      (η[H] ▷ A) ≫ φ = (λ_ A).hom := by
  rw [comp_whiskerLeft_dualCounit, dualCoactionOfAction_comp_evaluation]
  have hL :
      (ρ_ A).inv ≫ (A ◁ η[H]) ≫ (β_ A H).hom ≫ φ ≫ (ρ_ A).inv =
        (ρ_ A).inv ≫ (β_ A (𝟙_ C)).hom ≫ ((η[H] ▷ A) ≫ φ) ≫ (ρ_ A).inv := by
    rw [braiding_naturality_right_assoc]
    simp only [Category.assoc]
  have hR :
      (ρ_ A).inv = (ρ_ A).inv ≫ (β_ A (𝟙_ C)).hom ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
    rw [← Category.assoc (β_ A (𝟙_ C)).hom, braiding_leftUnitor, Iso.inv_hom_id_assoc]
  rw [hL]
  nth_rw 3 [hR]
  rw [cancel_epi (ρ_ A).inv, cancel_epi (β_ A (𝟙_ C)).hom, cancel_mono (ρ_ A).inv]

private lemma coaction_comul_dualCoactionOfAction_iff (H H' A : C) [HopfObj H] [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    dualCoactionOfAction H H' A φ ≫ (A ◁ dualComul H H') =
        dualCoactionOfAction H H' A φ ≫ (dualCoactionOfAction H H' A φ ▷ H') ≫
          (α_ A H' H').hom ↔
      (μ[H] ▷ A) ≫ φ = (α_ H H A).hom ≫ (H ◁ φ) ≫ φ := by
  let cHat := dualCoactionOfAction H H' A φ
  have hLHS :
      ((cHat ≫ (A ◁ dualComul H H')) ▷ (H ⊗ H)) ≫
          (α_ A (H' ⊗ H') (H ⊗ H)).hom ≫ (A ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
        (β_ A (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ A) ≫ ((μ[H] ▷ A) ≫ φ) ≫ (ρ_ A).inv := by
    have h1 :
        ((A ◁ dualComul H H') ▷ (H ⊗ H)) ≫ (α_ A (H' ⊗ H') (H ⊗ H)).hom ≫
            (A ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
          ((A ⊗ H') ◁ ((β_ H H).hom ≫ μ[H])) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') := by
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, dualComul_comp_evaluation,
        whiskerLeft_comp, associator_naturality_right_assoc]
    rw [comp_whiskerRight_assoc, h1, ← whisker_exchange_assoc,
      dualCoactionOfAction_comp_evaluation, braiding_naturality_right_assoc]
    simp only [comp_whiskerRight, Category.assoc]
  have hRHS :
      ((cHat ≫ (cHat ▷ H') ≫ (α_ A H' H').hom) ▷ (H ⊗ H)) ≫
          (α_ A (H' ⊗ H') (H ⊗ H)).hom ≫ (A ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
        (β_ A (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ A) ≫ ((α_ H H A).hom ≫ (H ◁ φ) ≫ φ) ≫
          (ρ_ A).inv := by
    rw [double_coaction_comp_evaluation, dualCoactionOfAction_comp_evaluation_assoc,
      Iso.inv_hom_id, Category.comp_id, dualCoactionOfAction_comp_evaluation]
    simp only [comp_whiskerRight, Category.assoc]
    rw [braiding_naturality_left_assoc φ H]
    have hbr :
        (α_ A H H).inv ≫ ((β_ A H).hom ▷ H) ≫ (β_ (H ⊗ A) H).hom =
          (β_ A (H ⊗ H)).hom ≫ ((β_ H H).hom ▷ A) ≫ (α_ H H A).hom := by
      rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
      simp only [Category.assoc]
    rw [reassoc_of% hbr]
  constructor
  · intro h
    have hev := congrArg
      (fun f ↦ (f ▷ (H ⊗ H)) ≫ (α_ A (H' ⊗ H') (H ⊗ H)).hom ≫ (A ◁ ε_ (H ⊗ H) (H' ⊗ H'))) h
    rw [hLHS, hRHS, cancel_epi (β_ A (H ⊗ H)).hom, cancel_epi ((β_ H H).hom ▷ A),
      cancel_mono (ρ_ A).inv] at hev
    exact hev
  · intro h
    apply exactPairing_tensorRight_ext (X := H ⊗ H)
    rw [hLHS, hRHS, h]

/-- Equip a left `H`-module `A` with its dual right `H'`-comodule structure over
`dualHopfObj H H'` via `dualCoactionOfAction H H' A γ[H, A]`. -/
@[expose, instance_reducible]
def dualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H'] [ModObj H A] :
    @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A :=
  let _ : HopfObj H' := dualHopfObj H H'
  { coaction := dualCoactionOfAction H H' A γ[H, A]
    coaction_counit := by
      exact (coaction_counit_dualCoactionOfAction_iff H H' A γ[H, A]).mpr
        (ModObj.one_smul_self H A)
    coaction_comul := by
      exact (coaction_comul_dualCoactionOfAction_iff H H' A γ[H, A]).mpr
        (ModObj.mul_smul_self H A) }

/-- Coaction projection of `dualRightComodObj H H' A`. -/
@[simp]
lemma dualRightComodObj_coaction (H H' A : C) [HopfObj H] [ExactPairing H H'] [ModObj H A] :
    (dualRightComodObj H H' A).coaction = dualCoactionOfAction H H' A γ[H, A] := rfl

/-- Equip an object `A` carrying a right `H'`-comodule structure over `dualHopfObj H H'` with the
corresponding left `H`-module structure via `dualActionOfCoaction`. -/
@[expose, instance_reducible]
def ofDualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H']
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A] : ModObj H A where
  smul := dualActionOfCoaction H H' A instρ.coaction
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [← coaction_counit_dualCoactionOfAction_iff H H' A,
      dualCoactionOfAction_dualActionOfCoaction]
    exact instρ.coaction_counit
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    rw [← coaction_comul_dualCoactionOfAction_iff H H' A,
      dualCoactionOfAction_dualActionOfCoaction]
    exact instρ.coaction_comul

/-- Scalar-action projection of `ofDualRightComodObj H H' A`. -/
@[simp]
lemma ofDualRightComodObj_smul (H H' A : C) [HopfObj H] [ExactPairing H H']
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A] :
    (ofDualRightComodObj H H' A).smul = dualActionOfCoaction H H' A instρ.coaction := rfl

/-- Round-trip identity: `ofDualRightComodObj` after `dualRightComodObj` recovers the original
`ModObj H A` structure. -/
@[simp]
lemma ofDualRightComodObj_dualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H']
    [instM : ModObj H A] :
    @ofDualRightComodObj C _ _ _ H H' A _ _ (dualRightComodObj H H' A) = instM := by
  cases instM
  dsimp only [ofDualRightComodObj]
  congr
  exact dualActionOfCoaction_dualCoactionOfAction H H' A _

/-- Round-trip identity: `dualRightComodObj` after `ofDualRightComodObj` recovers the original
right `H'`-comodule structure. -/
@[simp]
lemma dualRightComodObj_ofDualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H']
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A] :
    @dualRightComodObj C _ _ _ H H' A _ _ (ofDualRightComodObj H H' A) = instρ := by
  let _ : HopfObj H' := dualHopfObj H H'
  ext
  exact dualCoactionOfAction_dualActionOfCoaction H H' A instρ.coaction

private lemma braid_tensorμ_symm (X₁ X₂ Y₁ Y₂ : C) :
    (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
  dsimp only [tensorμ]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hpent :
      ((α_ Y₁ Y₂ X₁).inv ▷ X₂) ≫ (α_ (Y₁ ⊗ Y₂) X₁ X₂).hom ≫
          (α_ Y₁ Y₂ (X₁ ⊗ X₂)).hom ≫ (Y₁ ◁ (α_ Y₂ X₁ X₂).inv) =
        (α_ Y₁ (Y₂ ⊗ X₁) X₂).hom := by
    monoidal
  have hcancel :
      ((Y₁ ◁ (β_ X₁ Y₂).hom) ▷ X₂) ≫ (α_ Y₁ (Y₂ ⊗ X₁) X₂).hom ≫
          (Y₁ ◁ ((β_ Y₂ X₁).hom ▷ X₂)) =
        (α_ Y₁ (X₁ ⊗ Y₂) X₂).hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
      SymmetricCategory.symmetry, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  slice_lhs 12 15 => rw [hpent]
  slice_lhs 11 13 => rw [hcancel]
  rw [tensorHom_def (β_ X₁ Y₁).hom (β_ X₂ Y₂).hom]
  calc
    _ = 𝟙 _ ⊗≫ ((X₁ ◁ ((β_ X₂ Y₁).hom ▷ Y₂)) ⊗≫
          (((X₁ ⊗ Y₁) ◁ (β_ X₂ Y₂).hom) ≫ ((β_ X₁ Y₁).hom ▷ (Y₂ ⊗ X₂)))) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((X₁ ◁ ((β_ X₂ Y₁).hom ▷ Y₂)) ⊗≫
          (((β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂)) ≫ ((Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        monoidal

private lemma eps_braid_swap_tensor {H H' : C} [ExactPairing H H'] :
    ((H' ⊗ H') ◁ (β_ H H).hom) ≫ ε_ (H ⊗ H) (H' ⊗ H') =
      (α_ H' H' (H ⊗ H)).hom ≫
        (H' ◁ ((α_ H' H H).inv ≫ ((β_ H' H).hom ▷ H) ≫ (α_ H H' H).hom ≫
          (H ◁ ε_ H H') ≫ (ρ_ H).hom)) ≫ ε_ H H' := by
  have heps :
      ε_ (H ⊗ H) (H' ⊗ H') =
        (α_ H' H' (H ⊗ H)).hom ≫ (H' ◁ (α_ H' H H).inv) ≫ (H' ◁ (ε_ H H' ▷ H)) ≫
          (H' ◁ (λ_ H).hom) ≫ ε_ H H' := by
    dsimp only [ExactPairing.tensor_evaluation]
    monoidal
  have hnat' :
      (H' ◁ (β_ H H).hom) ≫ (α_ H' H H).inv ≫ (ε_ H H' ▷ H) ≫ (λ_ H).hom =
        (α_ H' H H).inv ≫ ((β_ H' H).hom ▷ H) ≫ (α_ H H' H).hom ≫
          (H ◁ ε_ H H') ≫ (ρ_ H).hom := by
    have hnat : (ε_ H H' ▷ H) ≫ (β_ (𝟙_ C) H).hom = (β_ (H' ⊗ H) H).hom ≫ (H ◁ ε_ H H') :=
      braiding_naturality_left (ε_ H H') H
    have hb1 : (β_ (𝟙_ C) H).hom ≫ (ρ_ H).hom = (λ_ H).hom := braiding_rightUnitor H
    rw [← hb1, ← Category.assoc (ε_ H H' ▷ H), hnat, braiding_tensor_left_hom]
    have hsym : (H' ◁ (β_ H H).hom) ≫ (H' ◁ (β_ H H).hom) = 𝟙 _ := by
      rw [← whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [Iso.inv_hom_id]
    rw [Category.id_comp]
    slice_lhs 1 2 => rw [hsym]
    rw [Category.id_comp]
    simp only [Category.assoc]
  calc
    ((H' ⊗ H') ◁ (β_ H H).hom) ≫ ε_ (H ⊗ H) (H' ⊗ H')
      = (α_ H' H' (H ⊗ H)).hom ≫
          (H' ◁ ((H' ◁ (β_ H H).hom) ≫ (α_ H' H H).inv ≫ (ε_ H H' ▷ H) ≫ (λ_ H).hom)) ≫
          ε_ H H' := by
        rw [heps, associator_naturality_right_assoc]
        monoidal
    _ = _ := by rw [hnat']

private lemma tensor_coaction_comp_evaluation {A₁ A₂ B₁ B₂ H H' : C} [ExactPairing H H']
    (c₁ : A₁ ⟶ B₁ ⊗ H') (c₂ : A₂ ⟶ B₂ ⊗ H') :
    ((A₁ ⊗ A₂) ◁ (β_ H H).hom) ≫
        (((c₁ ⊗ₘ c₂) ≫ tensorμ B₁ H' B₂ H') ▷ (H ⊗ H)) ≫
        (α_ (B₁ ⊗ B₂) (H' ⊗ H') (H ⊗ H)).hom ≫
        ((B₁ ⊗ B₂) ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
      tensorμ A₁ A₂ H H ≫
        (((c₁ ▷ H) ≫ (α_ B₁ H' H).hom ≫ (B₁ ◁ ε_ H H') ≫ (ρ_ B₁).hom) ⊗ₘ
          ((c₂ ▷ H) ≫ (α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H') ≫ (ρ_ B₂).hom)) ≫
        (ρ_ (B₁ ⊗ B₂)).inv := by
  let fEval : H' ⊗ (H ⊗ H) ⟶ H :=
    (α_ H' H H).inv ≫ ((β_ H' H).hom ▷ H) ≫ (α_ H H' H).hom ≫ (H ◁ ε_ H H') ≫ (ρ_ H).hom
  have hpullL :
      ((A₁ ⊗ A₂) ◁ (β_ H H).hom) ≫ (((c₁ ⊗ₘ c₂) ≫ tensorμ B₁ H' B₂ H') ▷ (H ⊗ H)) ≫
          (α_ (B₁ ⊗ B₂) (H' ⊗ H') (H ⊗ H)).hom ≫ ((B₁ ⊗ B₂) ◁ ε_ (H ⊗ H) (H' ⊗ H')) =
        ((c₁ ⊗ₘ c₂) ▷ (H ⊗ H)) ≫ (tensorμ B₁ H' B₂ H' ▷ (H ⊗ H)) ≫
          (α_ (B₁ ⊗ B₂) (H' ⊗ H') (H ⊗ H)).hom ≫
          ((B₁ ⊗ B₂) ◁ ((α_ H' H' (H ⊗ H)).hom ≫ (H' ◁ fEval) ≫ ε_ H H')) := by
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp, eps_braid_swap_tensor]
  have hpullR :
      tensorμ A₁ A₂ H H ≫
          (((c₁ ▷ H) ≫ (α_ B₁ H' H).hom ≫ (B₁ ◁ ε_ H H') ≫ (ρ_ B₁).hom) ⊗ₘ
            ((c₂ ▷ H) ≫ (α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H') ≫ (ρ_ B₂).hom)) =
        ((c₁ ⊗ₘ c₂) ▷ (H ⊗ H)) ≫ tensorμ (B₁ ⊗ H') (B₂ ⊗ H') H H ≫
          (((α_ B₁ H' H).hom ≫ (B₁ ◁ ε_ H H') ≫ (ρ_ B₁).hom) ⊗ₘ
            ((α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H') ≫ (ρ_ B₂).hom)) := by
    rw [← tensorHom_comp_tensorHom (c₁ ▷ H) (c₂ ▷ H),
      ← tensorμ_natural_left_assoc c₁ c₂ H H]
  rw [hpullL, reassoc_of% hpullR]
  congr 1
  have hLHS :
      (tensorμ B₁ H' B₂ H' ▷ (H ⊗ H)) ≫ (α_ (B₁ ⊗ B₂) (H' ⊗ H') (H ⊗ H)).hom ≫
          ((B₁ ⊗ B₂) ◁ ((α_ H' H' (H ⊗ H)).hom ≫ (H' ◁ fEval) ≫ ε_ H H')) =
        (α_ (B₁ ⊗ H') (B₂ ⊗ H') (H ⊗ H)).hom ≫
          ((B₁ ⊗ H') ◁ ((α_ B₂ H' (H ⊗ H)).hom ≫ (B₂ ◁ fEval))) ≫
          (α_ B₁ H' (B₂ ⊗ H)).hom ≫ (B₁ ◁ (α_ H' B₂ H).inv) ≫
          (B₁ ◁ (((β_ H' B₂).hom ▷ H) ≫ (α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H'))) ≫
          (α_ B₁ B₂ (𝟙_ C)).inv := by
    calc
      _ = 𝟙 _ ⊗≫ (B₁ ◁ (((β_ H' B₂).hom ▷ (H' ⊗ (H ⊗ H))) ≫ ((B₂ ⊗ H') ◁ fEval))) ⊗≫
            ((B₁ ⊗ B₂) ◁ ε_ H H') := by
          dsimp only [tensorμ]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (B₁ ◁ (((H' ⊗ B₂) ◁ fEval) ≫ ((β_ H' B₂).hom ▷ H))) ⊗≫
            ((B₁ ⊗ B₂) ◁ ε_ H H') := by
          rw [← whisker_exchange]
      _ = _ := by
          simp only [whiskerLeft_comp, Category.assoc]
          monoidal
  have hm₂ :
      (α_ (B₂ ⊗ H') H H).inv ≫ ((β_ (B₂ ⊗ H') H).hom ▷ H) ≫ (α_ H (B₂ ⊗ H') H).hom ≫
          (H ◁ ((α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H') ≫ (ρ_ B₂).hom)) =
        (α_ B₂ H' (H ⊗ H)).hom ≫ (B₂ ◁ fEval) ≫ (β_ B₂ H).hom := by
    dsimp only [fEval]
    rw [braiding_tensor_left_hom]
    calc
      _ = 𝟙 _ ⊗≫ (B₂ ◁ ((β_ H' H).hom ▷ H)) ⊗≫
            (((β_ B₂ H).hom ▷ (H' ⊗ H)) ≫ ((H ⊗ B₂) ◁ ε_ H H')) ≫ (ρ_ (H ⊗ B₂)).hom := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (B₂ ◁ ((β_ H' H).hom ▷ H)) ⊗≫
            (((B₂ ⊗ H) ◁ ε_ H H') ≫ ((β_ B₂ H).hom ▷ 𝟙_ C)) ≫ (ρ_ (H ⊗ B₂)).hom := by
          rw [← whisker_exchange]
      _ = _ := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [rightUnitor_naturality (β_ B₂ H).hom]
          monoidal
  have hRHS :
      tensorμ (B₁ ⊗ H') (B₂ ⊗ H') H H ≫
          (((α_ B₁ H' H).hom ≫ (B₁ ◁ ε_ H H') ≫ (ρ_ B₁).hom) ⊗ₘ
            ((α_ B₂ H' H).hom ≫ (B₂ ◁ ε_ H H') ≫ (ρ_ B₂).hom)) ≫
          (ρ_ (B₁ ⊗ B₂)).inv =
        (α_ (B₁ ⊗ H') (B₂ ⊗ H') (H ⊗ H)).hom ≫
          ((B₁ ⊗ H') ◁ ((α_ B₂ H' (H ⊗ H)).hom ≫ (B₂ ◁ fEval) ≫ (β_ B₂ H).hom)) ≫
          (α_ (B₁ ⊗ H') H B₂).inv ≫
          (((α_ B₁ H' H).hom ≫ (B₁ ◁ ε_ H H') ≫ (ρ_ B₁).hom) ▷ B₂) ≫
          (ρ_ (B₁ ⊗ B₂)).inv := by
    dsimp only [tensorμ]
    rw [tensorHom_def']
    simp only [Category.assoc]
    rw [← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [hm₂]
  rw [hLHS, braid_eps_swap B₂ H H', hRHS]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- Equivalence between `[IsLeftModAlgebra H A]` and `[IsRightComodAlgebra H' A]` under
`dualRightComodObj H H' A`. -/
theorem isLeftModAlgebra_iff_isRightComodAlgebra_dualRightComodObj (H H' A : C) [HopfObj H]
    [ExactPairing H H'] [MonObj A] [ModObj H A] :
    IsLeftModAlgebra H A ↔
      @IsRightComodAlgebra C _ _ _ H' A (dualHopfObj H H').toBimonObj _
        (dualRightComodObj H H' A) := by
  let _ : HopfObj H' := dualHopfObj H H'
  let _ : RightComodObj H' A := dualRightComodObj H H' A
  let cHat : A ⟶ A ⊗ H' := dualCoactionOfAction H H' A γ[H, A]
  have hone :
      η[A] ≫ cHat = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ dualOne H H') ↔
        (H ◁ η[A]) ≫ γ[H, A] = (ρ_ H).hom ≫ ε[H] ≫ η[A] := by
    have hL :
        ((η[A] ≫ cHat) ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
          (β_ (𝟙_ C) H).hom ≫ ((H ◁ η[A]) ≫ γ[H, A]) ≫ (ρ_ A).inv := by
      rw [comp_whiskerRight_assoc, dualCoactionOfAction_comp_evaluation,
        braiding_naturality_left_assoc]
      simp only [Category.assoc]
    have hR :
        (((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ dualOne H H')) ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
          (β_ (𝟙_ C) H).hom ≫ ((ρ_ H).hom ≫ ε[H] ≫ η[A]) ≫ (ρ_ A).inv := by
      rw [comp_whiskerRight_assoc, tensorHom_def, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← whiskerLeft_comp, dualOne_comp_evaluation,
        associator_naturality_left_assoc]
      calc
        ((λ_ (𝟙_ C)).inv ▷ H) ≫ (α_ (𝟙_ C) (𝟙_ C) H).hom ≫ (η[A] ▷ (𝟙_ C ⊗ H)) ≫
            (A ◁ ((λ_ H).hom ≫ ε[H]))
          = 𝟙 _ ⊗≫ ((η[A] ▷ H) ≫ (A ◁ ε[H])) ⊗≫ 𝟙 _ := by
            simp only [whiskerLeft_comp]
            monoidal
        _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ ε[H]) ≫ (η[A] ▷ 𝟙_ C)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
        _ = (λ_ H).hom ≫ ε[H] ≫ η[A] ≫ (ρ_ A).inv := by
            rw [rightUnitor_inv_naturality η[A]]
            monoidal
        _ = _ := by simp only [← braiding_rightUnitor_assoc, Category.assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hev := congrArg (fun f ↦ (f ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H')) h
      rw [hL, hR, cancel_epi (β_ (𝟙_ C) H).hom, cancel_mono (ρ_ A).inv] at hev
      exact hev
    · apply exactPairing_tensorRight_ext (X := H)
      rw [hL, hR, h]
  have hmul :
      μ[A] ≫ cHat = (cHat ⊗ₘ cHat) ≫ tensorμ A H' A H' ≫ (μ[A] ⊗ₘ dualMul H H') ↔
        (H ◁ μ[A]) ≫ γ[H, A] =
          (Δ[H] ▷ (A ⊗ A)) ≫ tensorμ H H A A ≫ (γ[H, A] ⊗ₘ γ[H, A]) ≫ μ[A] := by
    have hL :
        ((μ[A] ≫ cHat) ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
          (β_ (A ⊗ A) H).hom ≫ ((H ◁ μ[A]) ≫ γ[H, A]) ≫ (ρ_ A).inv := by
      rw [comp_whiskerRight_assoc, dualCoactionOfAction_comp_evaluation,
        braiding_naturality_left_assoc]
      simp only [Category.assoc]
    have hR :
        (((cHat ⊗ₘ cHat) ≫ tensorμ A H' A H' ≫ (μ[A] ⊗ₘ dualMul H H')) ▷ H) ≫
            (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
          (β_ (A ⊗ A) H).hom ≫
            ((Δ[H] ▷ (A ⊗ A)) ≫ tensorμ H H A A ≫ (γ[H, A] ⊗ₘ γ[H, A]) ≫ μ[A]) ≫
            (ρ_ A).inv := by
      have hdm :
          ((μ[A] ⊗ₘ dualMul H H') ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') =
            (((A ⊗ A) ⊗ (H' ⊗ H')) ◁ Δ[H]) ≫ (((A ⊗ A) ⊗ (H' ⊗ H')) ◁ (β_ H H).hom) ≫
              (α_ (A ⊗ A) (H' ⊗ H') (H ⊗ H)).hom ≫
              ((A ⊗ A) ◁ ε_ (H ⊗ H) (H' ⊗ H')) ≫ (μ[A] ▷ 𝟙_ C) := by
        rw [tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← whiskerLeft_comp, dualMul_comp_evaluation, whiskerLeft_comp,
          associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
          ← associator_naturality_right_assoc, whiskerLeft_comp]
        simp only [Category.assoc]
      simp only [comp_whiskerRight, Category.assoc]
      rw [hdm]
      -- Pull Δ and β past cHat ⊗ₘ cHat and tensorμ:
      rw [← whisker_exchange_assoc (tensorμ A H' A H'),
        ← whisker_exchange_assoc (cHat ⊗ₘ cHat),
        ← whisker_exchange_assoc (tensorμ A H' A H'),
        ← whisker_exchange_assoc (cHat ⊗ₘ cHat)]
      have htc := tensor_coaction_comp_evaluation (H := H) cHat cHat
      simp only [comp_whiskerRight, Category.assoc] at htc
      rw [reassoc_of% htc]
      simp only [cHat, dualCoactionOfAction_comp_evaluation_assoc, Iso.inv_hom_id,
        Category.comp_id]
      rw [← tensorHom_comp_tensorHom_assoc (β_ A H).hom (β_ A H).hom γ[H, A] γ[H, A],
        ← reassoc_of% (braid_tensorμ_symm A A H H), braiding_naturality_right_assoc,
        ← rightUnitor_inv_naturality μ[A]]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hev := congrArg (fun f ↦ (f ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H')) h
      rw [hL, hR, cancel_epi (β_ (A ⊗ A) H).hom, cancel_mono (ρ_ A).inv] at hev
      exact hev
    · apply exactPairing_tensorRight_ext (X := H)
      rw [hL, hR, h]
  refine ⟨fun h ↦ ⟨hone.mpr h.smul_one, hmul.mpr h.smul_mul⟩,
    fun h ↦ ⟨hone.mp h.coaction_one, hmul.mp h.coaction_mul⟩⟩

/-- If `A` is a left `H`-module algebra, then `dualRightComodObj H H' A` makes `A` a right
`H'`-comodule algebra over `dualHopfObj H H'`. -/
theorem isRightComodAlgebra_dualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H']
    [MonObj A] [ModObj H A] [IsLeftModAlgebra H A] :
    @IsRightComodAlgebra C _ _ _ H' A (dualHopfObj H H').toBimonObj _
      (dualRightComodObj H H' A) :=
  (isLeftModAlgebra_iff_isRightComodAlgebra_dualRightComodObj H H' A).mp inferInstance

/-- Conversely, if `A` is a right `H'`-comodule algebra over `dualHopfObj H H'`, then
`ofDualRightComodObj H H' A` makes `A` a left `H`-module algebra. -/
theorem isLeftModAlgebra_ofDualRightComodObj (H H' A : C) [HopfObj H] [ExactPairing H H']
    [MonObj A] [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A]
    [hA : @IsRightComodAlgebra C _ _ _ H' A (dualHopfObj H H').toBimonObj _ instρ] :
    @IsLeftModAlgebra C _ _ _ H A _ _ (ofDualRightComodObj H H' A) := by
  let _ : ModObj H A := ofDualRightComodObj H H' A
  rw [isLeftModAlgebra_iff_isRightComodAlgebra_dualRightComodObj H H' A,
    dualRightComodObj_ofDualRightComodObj H H' A]
  exact hA

end Symmetric

end ActionCoactionDuality

/-! ### 2. Left-Right Doi--Hopf Modules -/

section DoiHopfModules

open scoped ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- A left-right `(A, B)`-Doi--Hopf module in a braided monoidal category `C` is an object `M : C`
equipped with a left `A`-module structure and a right `B`-comodule structure satisfying the
Doi--Hopf compatibility identity. -/
class IsDoiHopfMod (B A M : C) [BimonObj B] [MonObj A] [RightComodObj B A] [ModObj A M]
    [RightComodObj B M] : Prop where
  /-- Compatibility of the left `A`-action `γ[A, M]` with the right `B`-coaction `ρ[B, M]`. -/
  smul_coaction (B A M) :
      γ[A, M] ≫ ρ[B, M] =
        (ρ[B, A] ⊗ₘ ρ[B, M]) ≫ tensorμ A B M B ≫ (γ[A, M] ⊗ₘ μ[B]) := by cat_disch

attribute [reassoc] IsDoiHopfMod.smul_coaction

/-- Unfolding characterization of `IsDoiHopfMod B A M`. -/
theorem isDoiHopfMod_iff (B A M : C) [BimonObj B] [MonObj A] [RightComodObj B A] [ModObj A M]
    [RightComodObj B M] :
    IsDoiHopfMod B A M ↔
      γ[A, M] ≫ ρ[B, M] =
        (ρ[B, A] ⊗ₘ ρ[B, M]) ≫ tensorμ A B M B ≫ (γ[A, M] ⊗ₘ μ[B]) :=
  ⟨fun h ↦ h.smul_coaction, fun h ↦ ⟨h⟩⟩

/-- In a Doi--Hopf module `M`, the scalar multiplication `γ[A, M] : A ⊗ M ⟶ M` is right
`B`-colinear with respect to `RightComodObj.tensorObj B A M`. -/
lemma IsDoiHopfMod.isRightComodHom_smul (B A M : C) [BimonObj B] [MonObj A] [RightComodObj B A]
    [ModObj A M] [RightComodObj B M] [IsDoiHopfMod B A M] :
    @IsRightComodHom C _ _ B _ (A ⊗ M) M (RightComodObj.tensorObj B A M) _ γ[A, M] :=
  @IsRightComodHom.mk C _ _ B _ (A ⊗ M) M (RightComodObj.tensorObj B A M) _ γ[A, M] <| by
    change γ[A, M] ≫ ρ[B, M] =
      ((ρ[B, A] ⊗ₘ ρ[B, M]) ≫ tensorμ A B M B ≫ ((A ⊗ M) ◁ μ[B])) ≫ (γ[A, M] ▷ B)
    rw [Category.assoc, Category.assoc, ← tensorHom_def', IsDoiHopfMod.smul_coaction]

/-- `IsDoiHopfMod B A M` holds if and only if `γ[A, M] : A ⊗ M ⟶ M` is a morphism of right
`B`-comodules from `RightComodObj.tensorObj B A M` to `M`. -/
theorem isDoiHopfMod_iff_isRightComodHom (B A M : C) [BimonObj B] [MonObj A] [RightComodObj B A]
    [ModObj A M] [RightComodObj B M] :
    IsDoiHopfMod B A M ↔
      @IsRightComodHom C _ _ B _ (A ⊗ M) M (RightComodObj.tensorObj B A M) _ γ[A, M] := by
  refine ⟨fun _ ↦ IsDoiHopfMod.isRightComodHom_smul B A M, fun h ↦ ⟨?_⟩⟩
  have hc := @IsRightComodHom.coaction_hom C _ _ B _ (A ⊗ M) M
    (RightComodObj.tensorObj B A M) _ γ[A, M] h
  change γ[A, M] ≫ ρ[B, M] =
    ((ρ[B, A] ⊗ₘ ρ[B, M]) ≫ tensorμ A B M B ≫ ((A ⊗ M) ◁ μ[B])) ≫ (γ[A, M] ▷ B) at hc
  rwa [Category.assoc, Category.assoc, ← tensorHom_def'] at hc

/-- Any right `B`-comodule algebra `A` equipped with its regular left `A`-action `ModObj.regular A`
is a left-right `(A, B)`-Doi--Hopf module. -/
theorem IsDoiHopfMod.of_regular (B A : C) [BimonObj B] [MonObj A] [RightComodObj B A]
    [IsRightComodAlgebra B A] :
    let _ := ModObj.regular A
    IsDoiHopfMod B A A := by
  let _ := ModObj.regular A
  exact ⟨IsRightComodAlgebra.coaction_mul B A⟩

variable (C) in
/-- Bundled category of left-right `(A, B)`-Doi--Hopf modules in a braided monoidal category
`C`. -/
structure DoiHopfMod (B A : C) [BimonObj B] [MonObj A] [RightComodObj B A] where
  /-- The underlying object in `C`. -/
  X : C
  [mod : ModObj A X]
  [comod : RightComodObj B X]
  [isDoiHopf : IsDoiHopfMod B A X]

attribute [instance] DoiHopfMod.mod DoiHopfMod.comod DoiHopfMod.isDoiHopf

namespace DoiHopfMod

variable {B A : C} [BimonObj B] [MonObj A] [RightComodObj B A]

/-- A morphism of `(A, B)`-Doi--Hopf modules is a morphism in `C` that is both left `A`-linear
and right `B`-colinear. -/
@[ext]
structure Hom (M N : DoiHopfMod C B A) where
  /-- The underlying morphism in `C`. -/
  hom : M.X ⟶ N.X
  [isModHom : IsModHom A hom]
  [isRightComodHom : IsRightComodHom B hom]

attribute [instance] Hom.isModHom Hom.isRightComodHom

/-- Construct a morphism in `DoiHopfMod C B A` from `f : M.X ⟶ N.X` and explicit linearity and
colinearity proofs. -/
@[expose, simps!]
def Hom.mk' {M N : DoiHopfMod C B A} (f : M.X ⟶ N.X)
    (smul_hom : γ[A,M.X] ≫ f = (A ◁ f) ≫ γ[A,N.X] := by cat_disch)
    (coaction_hom : f ≫ ρ[B, N.X] = ρ[B, M.X] ≫ (f ▷ B) := by cat_disch) : Hom M N :=
  let _ : IsModHom A f := ⟨smul_hom⟩
  let _ : IsRightComodHom B f := ⟨coaction_hom⟩
  ⟨f⟩

/-- Construct a morphism in `DoiHopfMod C B A` between unbundled Doi--Hopf modules. -/
@[expose, simps!]
def Hom.mk'' {M N : C} [ModObj A M] [RightComodObj B M] [IsDoiHopfMod B A M]
    [ModObj A N] [RightComodObj B N] [IsDoiHopfMod B A N] (f : M ⟶ N)
    (smul_hom : γ[A,M] ≫ f = (A ◁ f) ≫ γ[A,N] := by cat_disch)
    (coaction_hom : f ≫ ρ[B, N] = ρ[B, M] ≫ (f ▷ B) := by cat_disch) :
    Hom (.mk (B := B) (A := A) M) (.mk (B := B) (A := A) N) :=
  let _ : IsModHom A f := ⟨smul_hom⟩
  let _ : IsRightComodHom B f := ⟨coaction_hom⟩
  ⟨f⟩

/-- The identity morphism on a Doi--Hopf module. -/
@[expose, simps]
def id (M : DoiHopfMod C B A) : Hom M M where
  hom := 𝟙 M.X

instance homInhabited (M : DoiHopfMod C B A) : Inhabited (Hom M M) := ⟨id M⟩

/-- Composition of Doi--Hopf module morphisms. -/
@[expose, simps]
def comp {M N O : DoiHopfMod C B A} (f : Hom M N) (g : Hom N O) : Hom M O where
  hom := f.hom ≫ g.hom

instance : Category (DoiHopfMod C B A) where
  Hom M N := Hom M N
  id := id
  comp f g := comp f g

/-- Extensionality for morphisms in `DoiHopfMod C B A`. -/
@[ext]
lemma hom_ext {M N : DoiHopfMod C B A} (f₁ f₂ : M ⟶ N) (h : f₁.hom = f₂.hom) : f₁ = f₂ :=
  Hom.ext h

/-- Underlying morphism of the identity in `DoiHopfMod C B A`. -/
@[simp]
theorem id_hom' (M : DoiHopfMod C B A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X := rfl

/-- Underlying morphism of composition in `DoiHopfMod C B A`. -/
@[simp]
theorem comp_hom' {M N K : DoiHopfMod C B A} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (B A) in
/-- The regular `(A, B)`-Doi--Hopf module `A` when `A` is a right `B`-comodule algebra. -/
@[expose, simps]
def regular [IsRightComodAlgebra B A] : DoiHopfMod C B A :=
  let _ : ModObj A A := ModObj.regular A
  let _ : IsDoiHopfMod B A A := IsDoiHopfMod.of_regular B A
  ⟨A⟩

instance [IsRightComodAlgebra B A] : Inhabited (DoiHopfMod C B A) := ⟨regular B A⟩

variable (B A) in
/-- The forgetful functor from `DoiHopfMod C B A` to the ambient category `C`. -/
@[expose, simps]
def forget : DoiHopfMod C B A ⥤ C where
  obj M := M.X
  map f := f.hom

variable (B A) in
/-- The forgetful functor from `DoiHopfMod C B A` to left `A`-modules `Mod C A`. -/
@[expose, simps]
def forgetToMod : DoiHopfMod C B A ⥤ Mod C A where
  obj M := ⟨M.X⟩
  map f := ⟨f.hom⟩

variable (B A) in
/-- The forgetful functor from `DoiHopfMod C B A` to right `B`-comodules `RightComod C B`. -/
@[expose, simps]
def forgetToRightComod : DoiHopfMod C B A ⥤ RightComod C B where
  obj M := ⟨M.X⟩
  map f := ⟨f.hom⟩

instance instFaithfulForget : (forget (C := C) B A).Faithful where
  map_injective h := Hom.ext h

instance instReflectsIsomorphismsForget :
    (forget (C := C) B A).ReflectsIsomorphisms where
  reflects f e :=
    have _ : IsIso f.hom := e
    let e' : _ ≅ _ := asIso f.hom
    have : IsModHom A e'.hom := f.isModHom
    have : IsRightComodHom B e'.hom := f.isRightComodHom
    ⟨⟨⟨e'.inv⟩, by ext; simp [e'], by ext; simp [e']⟩⟩

/-- Construct an isomorphism in `DoiHopfMod C B A` from a left `A`-linear and right `B`-colinear
isomorphism in `C`. -/
@[expose, simps, implicit_reducible]
def mkIso' {M N : C} [ModObj A M] [RightComodObj B M] [IsDoiHopfMod B A M]
    [ModObj A N] [RightComodObj B N] [IsDoiHopfMod B A N] (e : M ≅ N)
    [IsModHom A e.hom] [IsRightComodHom B e.hom] :
    mk (B := B) (A := A) M ≅ mk (B := B) (A := A) N where
  hom := Hom.mk e.hom
  inv := Hom.mk e.inv

/-- Construct an isomorphism in `DoiHopfMod C B A` from `e : M.X ≅ N.X` and forward linearity and
colinearity proofs. -/
abbrev mkIso {M N : DoiHopfMod C B A} (e : M.X ≅ N.X)
    (smul_f : γ[A,M.X] ≫ e.hom = (A ◁ e.hom) ≫ γ[A,N.X] := by cat_disch)
    (coaction_f : e.hom ≫ ρ[B, N.X] = ρ[B, M.X] ≫ (e.hom ▷ B) := by cat_disch) : M ≅ N :=
  have : IsModHom A e.hom := ⟨smul_f⟩
  have : IsRightComodHom B e.hom := ⟨coaction_f⟩
  ⟨⟨e.hom⟩, ⟨e.inv⟩, by cat_disch, by cat_disch⟩

end DoiHopfMod

end DoiHopfModules

/-! ### 3. Concrete Finite-Projective Witness -/

section Examples

private lemma dualActionOfCoaction_trivial {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [SymmetricCategory C] (H H' A : C) [HopfObj H] [ExactPairing H H'] :
    dualActionOfCoaction H H' A ((ρ_ A).inv ≫ (A ◁ dualOne H H')) =
      (ε[H] ▷ A) ≫ (λ_ A).hom := by
  dsimp only [dualActionOfCoaction]
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    dualOne_comp_evaluation]
  have htri :
      ((ρ_ A).inv ▷ H) ≫ (α_ A (𝟙_ C) H).hom ≫ (A ◁ ((λ_ H).hom ≫ ε[H])) = A ◁ ε[H] := by
    rw [whiskerLeft_comp]
    monoidal
  rw [reassoc_of% htri, ← braiding_naturality_left_assoc, braiding_rightUnitor]

private theorem example_perm3_doiHopfMod_nonvacuous :
    let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
    let _ : ModObj H H := HopfObj.adjointModObj H
    let _ : RightComodObj (Hᘁ) H := dualRightComodObj H (Hᘁ) H
    have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
    have _ : IsRightComodAlgebra (Hᘁ) H := isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
    Nonempty (DoiHopfMod (ModuleCat ℤ) (Hᘁ) H) ∧
      (dualRightComodObj H (Hᘁ) H).coaction ≠ (RightComodObj.trivial (Hᘁ) H).coaction := by
  let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
  let _ : ModObj H H := HopfObj.adjointModObj H
  let _ : RightComodObj (Hᘁ) H := dualRightComodObj H (Hᘁ) H
  have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
  have _ : IsRightComodAlgebra (Hᘁ) H := isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
  refine ⟨⟨DoiHopfMod.regular (Hᘁ) H⟩, ?_⟩
  intro hcoact
  have hact := congrArg (dualActionOfCoaction H (Hᘁ) H) hcoact
  rw [dualRightComodObj_coaction, HopfObj.adjointModObj_smul,
    dualActionOfCoaction_dualCoactionOfAction, RightComodObj.trivial_coaction,
    dualHopfObj_one, dualActionOfCoaction_trivial] at hact
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hval := congrArg (fun f : H ⊗ H ⟶ H ↦
    f (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ))) hact
  have hL :
      (HopfObj.adjointAction H)
          (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
        MonoidAlgebra.single (s₁ * s₂ * s₁) (1 : ℤ) := by
    have htmul :
        (HopfObj.adjointAction H)
            (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
          (LinearMap.mul' ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))))
            ((TensorProduct.map (LinearMap.mul' ℤ _) (HopfAlgebra.antipode ℤ))
              ((TensorProduct.assoc ℤ _ _ _).symm
                ((LinearMap.lTensor _ (TensorProduct.comm ℤ _ _).toLinearMap)
                  ((TensorProduct.assoc ℤ _ _ _)
                    ((Coalgebra.comul (R := ℤ) (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
                      MonoidAlgebra.single s₂ (1 : ℤ)))))) := by
      rw [HopfObj.adjointAction_def]
      rfl
    rw [htmul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
    simp only [MonoidAlgebra.lsingle_apply, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
    have hs1 : s₁⁻¹ = s₁ := by decide
    rw [hs1, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      _root_.one_mul, _root_.one_mul]
  have hR :
      (ε[H] ▷ H ≫ (λ_ H).hom)
          (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
        MonoidAlgebra.single s₂ (1 : ℤ) := by
    change (λ_ H).hom ((ε[H] (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
      MonoidAlgebra.single s₂ (1 : ℤ)) = _
    rw [HopfAlgebra.toHopfObj_counit]
    change (λ_ H).hom ((Coalgebra.counit (R := ℤ) (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
      MonoidAlgebra.single s₂ (1 : ℤ)) = _
    rw [MonoidAlgebra.counit_single, Bialgebra.counit_one,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul]
  rw [hL, hR] at hval
  have hne : s₁ * s₂ * s₁ ≠ s₂ := by decide
  exact hne ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hval)

end Examples

end CategoryTheory
