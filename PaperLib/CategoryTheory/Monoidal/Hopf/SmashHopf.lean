/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.Hopf.SmashProduct
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Smash Product Bimonoid and Hopf Objects and Semidirect Products of Groups

This module constructs internal bimonoid and Hopf structures on the smash product `A ⊗ H` in any
symmetric monoidal category when `A` is a left `H`-module algebra and left `H`-module coalgebra
belonging to the cocommutativity class of `H`, and specializes the construction to `Type u` to
recover semidirect products of groups. All results in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Smash product bimonoid (`CategoryTheory.isComonHom_smashDistLaw`,
   `CategoryTheory.smashBimonObj`, `CategoryTheory.smashBimon`)**: in a symmetric monoidal
   category, when `B` and `A` are bimonoid objects and `A` is a left `B`-module algebra and left
   `B`-module coalgebra with `γ[B, A]` in the cocommutativity class of `B`, the smash distributive
   law `smashDistLaw B A : B ⊗ A ⟶ A ⊗ B` is a comonoid morphism and `smashMonObj B A` together
   with the tensor comonoid `ComonObj (A ⊗ B)` forms a bimonoid object `smashBimonObj B A`.
2. **Smash product Hopf object (`CategoryTheory.smashAntipode`, `CategoryTheory.smashHopfObj`,
   `CategoryTheory.smashHopf`)**: when `H` and `A` are Hopf objects satisfying the above
   compatibilities, `smashAntipode H A := (β_ A H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[A]) ≫ smashDistLaw H A`
   is a two-sided convolution inverse of `𝟙 (A ⊗ H)`, making `A ⊗ H` into a Hopf object.
3. **Semidirect product of groups in `Type u` (`CategoryTheory.mulAutModObj`,
   `CategoryTheory.smashTypesHopf`, `CategoryTheory.smashTypesMulEquiv`)**: for groups `A, H` in
   `Type u` and a group action `φ : H →* MulAut A`, equipping `A` and `H` with their Cartesian
   Hopf structures yields a smash product Hopf object whose induced group is canonically
   mul-isomorphic to the semidirect product `A ⋊[φ] H`.

## Main definitions

* `CategoryTheory.smashBimonObj`, `CategoryTheory.smashBimon`: smash product bimonoid object
  structure on `A ⊗ H` and bundled object in `Bimon C`.
* `CategoryTheory.smashAntipode`, `CategoryTheory.smashHopfObj`, `CategoryTheory.smashHopf`:
  antipode on `A ⊗ H`, smash product Hopf object structure, and bundled object in `Hopf C`.
* `CategoryTheory.groupGrpObj`, `CategoryTheory.groupHopfObj`, `CategoryTheory.mulAutModObj`:
  Cartesian internal group and Hopf object structures for groups in `Type u` and the internal
  left module structure induced by `φ : H →* MulAut A`.
* `CategoryTheory.smashTypesHopf`, `CategoryTheory.smashTypesGrpCat`,
  `CategoryTheory.smashTypesMulEquiv`: Cartesian smash product Hopf object in `Type u`,
  extracted group in `GrpCat.{u}`, and multiplicative equivalence with `A ⋊[φ] H`.

## Main results

* `CategoryTheory.isComonHom_smashDistLaw`: the smash distributive law is a comonoid morphism in
  any symmetric monoidal category under the cocommutativity-class hypothesis.
* `CategoryTheory.smashBimonObj_one`, `CategoryTheory.smashBimonObj_mul`,
  `CategoryTheory.smashBimonObj_counit`, `CategoryTheory.smashBimonObj_comul`,
  `CategoryTheory.smashBimon_X`: structural evaluation lemmas for `smashBimonObj` and `smashBimon`.
* `CategoryTheory.smashAntipode_def`, `CategoryTheory.smashHopfObj_one`,
  `CategoryTheory.smashHopfObj_mul`, `CategoryTheory.smashHopfObj_counit`,
  `CategoryTheory.smashHopfObj_comul`, `CategoryTheory.smashHopfObj_antipode`,
  `CategoryTheory.smashHopf_X`: unfolding and evaluation lemmas for `smashAntipode`,
  `smashHopfObj`, and `smashHopf`.
* `CategoryTheory.mulAutModObj_smul_apply`, `CategoryTheory.isLeftModAlgebra_mulAutModObj`,
  `CategoryTheory.isLeftModCoalgebra_mulAutModObj`, `CategoryTheory.isInCocommClass_mulAutModObj`,
  `CategoryTheory.smashTypesGrpCat_mul`, `CategoryTheory.smashTypesMulEquiv_apply`,
  `CategoryTheory.smashTypesMulEquiv_symm_apply`: verification of the smash Hopf hypotheses and
  semidirect product multiplication in `Type u`.

## References

* R. K. Molnar, *Semi-direct products of Hopf algebras*, J. Algebra **47** (1977), 29–51,
  `doi:10.1016/0021-8693(77)90208-3`.
* D. E. Radford, *The structure of Hopf algebras with a projection*, J. Algebra **92** (1985),
  322–347, `doi:10.1016/0021-8693(85)90124-3`.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society, Providence, RI, 1993,
  `doi:10.1090/cbms/082`.
* S. Majid, *Foundations of Quantum Group Theory*, Cambridge University Press, Cambridge, 1995,
  `doi:10.1017/CBO9780511613104`.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series
  **29**, American Mathematical Society, Providence, RI, 2010, `doi:10.1090/crmm/029`.
* D. E. Radford, *Hopf Algebras*, Series on Knots and Everything **49**, World Scientific,
  Singapore, 2011, `doi:10.1142/8055`.
* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).

## Tags

Hopf object, bimonoid object, smash product, distributive law, semidirect product, monoidal category
-/

public section

universe v₁ u₁ u

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 1. Smash Product Bimonoid Object -/

section SmashBimon

section BraidedHelpers

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

private lemma isComonHom_tensorHom {X₁ Y₁ X₂ Y₂ : C} [ComonObj X₁] [ComonObj Y₁] [ComonObj X₂]
    [ComonObj Y₂] (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsComonHom f] [IsComonHom g] :
    IsComonHom (f ⊗ₘ g) where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, tensorHom_comp_tensorHom_assoc,
      IsComonHom.hom_counit, IsComonHom.hom_counit]
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, tensorHom_comp_tensorHom_assoc,
      IsComonHom.hom_comul, IsComonHom.hom_comul, Category.assoc,
      ← tensorHom_comp_tensorHom_assoc, ← tensorμ_natural]

private lemma isComonHom_whiskerLeft (X : C) [ComonObj X] {Y Z : C} [ComonObj Y] [ComonObj Z]
    (f : Y ⟶ Z) [IsComonHom f] : IsComonHom (X ◁ f) :=
  id_tensorHom X f ▸ isComonHom_tensorHom (𝟙 X) f

private lemma isComonHom_whiskerRight {X Y : C} [ComonObj X] [ComonObj Y] (f : X ⟶ Y)
    [IsComonHom f] (Z : C) [ComonObj Z] : IsComonHom (f ▷ Z) :=
  tensorHom_id f Z ▸ isComonHom_tensorHom f (𝟙 Z)

private lemma isComonHom_associator_hom (X Y Z : C) [ComonObj X] [ComonObj Y] [ComonObj Z] :
    IsComonHom (α_ X Y Z).hom where
  hom_counit := by
    simp only [Comon.tensorObj_counit]
    have hR :
        (((ε[X] ⊗ₘ ε[Y]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ε[Z]) =
          ((ε[X] ⊗ₘ ε[Y]) ⊗ₘ ε[Z]) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) := by
      rw [← Category.comp_id ε[Z], ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    have hL :
        (ε[X] ⊗ₘ ((ε[Y] ⊗ₘ ε[Z]) ≫ (λ_ (𝟙_ C)).hom)) =
          (ε[X] ⊗ₘ (ε[Y] ⊗ₘ ε[Z])) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
      rw [← Category.comp_id ε[X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
    rw [reassoc_of% hR, reassoc_of% hL, ← associator_naturality_assoc]
    monoidal
  hom_comul := by
    have hsplitL :
        (((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z]) =
          ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (tensorμ X X Y Y ▷ (Z ⊗ Z)) := by
      rw [← Category.comp_id Δ[Z], ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    have hsplitR :
        (Δ[X] ⊗ₘ ((Δ[Y] ⊗ₘ Δ[Z]) ≫ tensorμ Y Y Z Z)) =
          (Δ[X] ⊗ₘ (Δ[Y] ⊗ₘ Δ[Z])) ≫ ((X ⊗ X) ◁ tensorμ Y Y Z Z) := by
      rw [← Category.comp_id Δ[X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
    have hcoh :
        (α_ (X ⊗ X) (Y ⊗ Y) (Z ⊗ Z)).hom ≫ ((X ⊗ X) ◁ tensorμ Y Y Z Z) ≫
            tensorμ X X (Y ⊗ Z) (Y ⊗ Z) =
          (tensorμ X X Y Y ▷ (Z ⊗ Z)) ≫ tensorμ (X ⊗ Y) (X ⊗ Y) Z Z ≫
            ((α_ X Y Z).hom ⊗ₘ (α_ X Y Z).hom) := by
      dsimp only [tensorμ]
      simp only [BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom, tensorHom_def, whiskerLeft_comp,
        comp_whiskerRight, Category.assoc]
      have hex := congrArg (fun k ↦ (X ◁ k) ▷ Z) (whisker_exchange (β_ X Y).hom (β_ Y Z).hom)
      calc
        _ = 𝟙 _ ⊗≫
            ((X ◁ (((X ⊗ Y) ◁ (β_ Y Z).hom) ≫ ((β_ X Y).hom ▷ (Z ⊗ Y)))) ▷ Z) ⊗≫
            (((X ⊗ Y) ◁ ((β_ X Z).hom ▷ Y)) ▷ Z) ⊗≫ 𝟙 _ := by
          monoidal
        _ = 𝟙 _ ⊗≫
            ((X ◁ (((β_ X Y).hom ▷ (Y ⊗ Z)) ≫ ((Y ⊗ X) ◁ (β_ Y Z).hom))) ▷ Z) ⊗≫
            (((X ⊗ Y) ◁ ((β_ X Z).hom ▷ Y)) ▷ Z) ⊗≫ 𝟙 _ := by
          rw [← hex]
        _ = _ := by monoidal
    simp only [Comon.tensorObj_comul]
    rw [reassoc_of% hsplitR, reassoc_of% hsplitL, ← associator_naturality_assoc, hcoh]
    simp only [Category.assoc]

private lemma isComonHom_associator_inv (X Y Z : C) [ComonObj X] [ComonObj Y] [ComonObj Z] :
    IsComonHom (α_ X Y Z).inv := by
  have _ : IsComonHom (α_ X Y Z).hom := isComonHom_associator_hom X Y Z
  infer_instance

private lemma isComonHom_leftUnitor_inv :
    @IsComonHom C _ _ (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)
      (ComonObj.instTensorUnit C)
      (let _ := ComonObj.instTensorUnit C; inferInstance)
      (λ_ (𝟙_ C)).inv := by
  let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
  refine ⟨?_, ?_⟩
  · simp only [Comon.tensorObj_counit, ComonObj.instTensorUnit_counit, id_tensorHom_id,
      Category.id_comp, Iso.inv_hom_id]
  · simp only [Comon.tensorObj_comul, ComonObj.instTensorUnit_comul, tensorμ,
      braiding_tensorUnit_left]
    monoidal

private lemma isComonHom_bimon_one (M : C) [BimonObj M] :
    @IsComonHom C _ _ (𝟙_ C) M (ComonObj.instTensorUnit C) _ η[M] :=
  @IsComonHom.mk C _ _ (𝟙_ C) M (ComonObj.instTensorUnit C) _ η[M]
    (BimonObj.one_counit M) (Bimon.one_comul M)

private lemma isComonHom_bimon_mul (M : C) [BimonObj M] : IsComonHom μ[M] where
  hom_counit := Bimon.mul_counit M
  hom_comul := by simp

private lemma unbraidedSmash_coh (B₁ B₂ B₃ B₄ A₁ A₂ : C) :
    ((α_ B₁ (B₂ ⊗ B₃) B₄).inv ▷ (A₁ ⊗ A₂)) ≫
        (((α_ B₁ B₂ B₃).inv ▷ B₄) ▷ (A₁ ⊗ A₂)) ≫
        ((α_ (B₁ ⊗ B₂) B₃ B₄).hom ▷ (A₁ ⊗ A₂)) ≫
        (α_ (B₁ ⊗ B₂) (B₃ ⊗ B₄) (A₁ ⊗ A₂)).hom ≫
        ((B₁ ⊗ B₂) ◁ tensorμ B₃ B₄ A₁ A₂) ≫
        tensorμ B₁ B₂ (B₃ ⊗ A₁) (B₄ ⊗ A₂) =
      ((B₁ ◁ ((β_ B₂ B₃).hom ▷ B₄)) ▷ (A₁ ⊗ A₂)) ≫
        ((α_ B₁ (B₃ ⊗ B₂) B₄).inv ▷ (A₁ ⊗ A₂)) ≫
        (((α_ B₁ B₃ B₂).inv ▷ B₄) ▷ (A₁ ⊗ A₂)) ≫
        ((α_ (B₁ ⊗ B₃) B₂ B₄).hom ▷ (A₁ ⊗ A₂)) ≫
        tensorμ (B₁ ⊗ B₃) (B₂ ⊗ B₄) A₁ A₂ ≫
        ((α_ B₁ B₃ A₁).hom ⊗ₘ (α_ B₂ B₄ A₂).hom) := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    whiskerLeft_comp, comp_whiskerRight, tensorHom_def, Category.assoc]
  have hex :=
    congrArg (· ▷ A₂) (whisker_exchange (B₁ ◁ (β_ B₂ B₃).hom) (β_ B₄ A₁).hom)
  calc
    _ = 𝟙 _ ⊗≫
        ((((B₁ ⊗ (B₂ ⊗ B₃)) ◁ (β_ B₄ A₁).hom) ≫
          ((B₁ ◁ (β_ B₂ B₃).hom) ▷ (A₁ ⊗ B₄))) ▷ A₂) ⊗≫
        ((B₁ ⊗ B₃) ◁ (((β_ B₂ A₁).hom ▷ B₄) ▷ A₂)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫
        ((((B₁ ◁ (β_ B₂ B₃).hom) ▷ (B₄ ⊗ A₁)) ≫
          ((B₁ ⊗ (B₃ ⊗ B₂)) ◁ (β_ B₄ A₁).hom)) ▷ A₂) ⊗≫
        ((B₁ ⊗ B₃) ◁ (((β_ B₂ A₁).hom ▷ B₄) ▷ A₂)) ⊗≫ 𝟙 _ := by
      rw [hex]
    _ = _ := by monoidal

omit [BraidedCategory C] in
private lemma comul_four_mid (B : C) [ComonObj B] :
    Δ[B] ≫ (Δ[B] ⊗ₘ Δ[B]) =
      Δ[B] ≫ (B ◁ Δ[B]) ≫ (B ◁ (Δ[B] ▷ B)) ≫ (α_ B (B ⊗ B) B).inv ≫
        ((α_ B B B).inv ▷ B) ≫ (α_ (B ⊗ B) B B).hom := by
  rw [tensorHom_def, ComonObj.comul_assoc_flip_assoc, ← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc, ComonObj.comul_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  have hcoh :
      (B ◁ (α_ B B B).hom) ≫ (α_ B B (B ⊗ B)).inv =
        (α_ B (B ⊗ B) B).inv ≫ ((α_ B B B).inv ▷ B) ≫ (α_ (B ⊗ B) B B).hom := by
    monoidal
  rw [hcoh]

private lemma mid_factor_ψ (B A : C) (φ : B ⊗ A ⟶ A) (ψ : B ⟶ B ⊗ B) :
    ((B ◁ (ψ ▷ B)) ▷ (A ⊗ A)) ≫
        ((α_ B (B ⊗ B) B).inv ▷ (A ⊗ A)) ≫
        (((α_ B B B).inv ▷ B) ▷ (A ⊗ A)) ≫
        ((α_ (B ⊗ B) B B).hom ▷ (A ⊗ A)) ≫
        tensorμ (B ⊗ B) (B ⊗ B) A A ≫
        ((α_ B B A).hom ⊗ₘ (α_ B B A).hom) ≫
        ((B ◁ φ) ⊗ₘ (B ◁ φ)) =
      (α_ B (B ⊗ B) (A ⊗ A)).hom ≫
        (B ◁ tensorμ B B A A) ≫
        (B ◁ ((((ψ ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫
          (α_ B A B).inv ≫ (φ ▷ B)) ⊗ₘ φ))) ≫
        (B ◁ (α_ A B A).hom) ≫
        (α_ B A (B ⊗ A)).inv := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_left_hom, tensorHom_def, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  -- Step 1: Slide `ψ` past `β_ B A` to move `ψ ▷ A` before the first `β_ B A`.
  have hex1 := congrArg (fun k ↦ (B ◁ k) ▷ A) (whisker_exchange ψ (β_ B A).hom)
  have hcoh1 :
      ((B ◁ (ψ ▷ B)) ▷ (A ⊗ A)) ≫
          ((α_ B (B ⊗ B) B).inv ▷ (A ⊗ A)) ≫
          (((α_ B B B).inv ▷ B) ▷ (A ⊗ A)) ≫
          ((α_ (B ⊗ B) B B).hom ▷ (A ⊗ A)) ≫
          (α_ (B ⊗ B) (B ⊗ B) (A ⊗ A)).hom ≫
          ((B ⊗ B) ◁ (α_ (B ⊗ B) A A).inv) ≫
          ((B ⊗ B) ◁ ((α_ B B A).hom ▷ A)) ≫
          ((B ⊗ B) ◁ ((B ◁ (β_ B A).hom) ▷ A)) =
        (α_ B (B ⊗ B) (A ⊗ A)).hom ≫
          (B ◁ (α_ B B (A ⊗ A)).hom) ≫
          (B ◁ (B ◁ (α_ B A A).inv)) ≫
          (B ◁ (B ◁ ((β_ B A).hom ▷ A))) ≫
          (B ◁ (ψ ▷ ((A ⊗ B) ⊗ A))) ≫
          (B ◁ (α_ B B ((A ⊗ B) ⊗ A)).hom) ≫
          (α_ B B (B ⊗ ((A ⊗ B) ⊗ A))).inv ≫
          ((B ⊗ B) ◁ (α_ B (A ⊗ B) A).inv) := by
    calc
      _ = 𝟙 _ ⊗≫
          ((B ◁ ((ψ ▷ (B ⊗ A)) ≫ ((B ⊗ B) ◁ (β_ B A).hom))) ▷ A) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫
          ((B ◁ ((B ◁ (β_ B A).hom) ≫ (ψ ▷ (A ⊗ B)))) ▷ A) ⊗≫ 𝟙 _ := by
        rw [← hex1]
      _ = _ := by monoidal
  rw [reassoc_of% hcoh1]
  -- Step 2: Reassociate the two `φ` factors inside `B ◁ (⋯ ⊗ₘ φ)`.
  have hcoh2 :
      ((B ⊗ B) ◁ (α_ B (A ⊗ B) A).inv) ≫
          ((B ⊗ B) ◁ ((α_ B A B).inv ▷ A)) ≫
          ((B ⊗ B) ◁ (((β_ B A).hom ▷ B) ▷ A)) ≫
          ((B ⊗ B) ◁ ((α_ A B B).hom ▷ A)) ≫
          ((B ⊗ B) ◁ (α_ A (B ⊗ B) A).hom) ≫
          (α_ (B ⊗ B) A ((B ⊗ B) ⊗ A)).inv ≫
          ((α_ B B A).hom ▷ ((B ⊗ B) ⊗ A)) ≫
          ((B ⊗ (B ⊗ A)) ◁ (α_ B B A).hom) ≫
          ((B ◁ φ) ▷ (B ⊗ (B ⊗ A))) ≫
          ((B ⊗ A) ◁ (B ◁ φ)) =
        (α_ B B (B ⊗ ((A ⊗ B) ⊗ A))).hom ≫
          (B ◁ (α_ B B ((A ⊗ B) ⊗ A)).inv) ≫
          (B ◁ (α_ (B ⊗ B) (A ⊗ B) A).inv) ≫
          (B ◁ ((α_ B B (A ⊗ B)).hom ▷ A)) ≫
          (B ◁ ((B ◁ (α_ B A B).inv) ▷ A)) ≫
          (B ◁ ((B ◁ ((β_ B A).hom ▷ B)) ▷ A)) ≫
          (B ◁ ((α_ B (A ⊗ B) B).inv ▷ A)) ≫
          (B ◁ (((α_ B A B).inv ▷ B) ▷ A)) ≫
          (B ◁ (((φ ▷ B) ▷ B) ▷ A)) ≫
          (B ◁ (α_ (A ⊗ B) B A).hom) ≫
          (B ◁ ((A ⊗ B) ◁ φ)) ≫
          (B ◁ (α_ A B A).hom) ≫
          (α_ B A (B ⊗ A)).inv := by
    calc
      _ = 𝟙 _ ⊗≫
          ((B ⊗ B) ◁ (((β_ B A).hom ▷ B) ▷ A)) ⊗≫
          ((((B ◁ φ) ▷ B) ▷ (B ⊗ A)) ≫ (((B ⊗ A) ⊗ B) ◁ φ)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫
          ((B ⊗ B) ◁ (((β_ B A).hom ▷ B) ▷ A)) ⊗≫
          ((((B ⊗ (B ⊗ A)) ⊗ B) ◁ φ) ≫ (((B ◁ φ) ▷ B) ▷ A)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫
          ((B ⊗ B) ◁ (((β_ B A).hom ▷ B) ▷ A)) ⊗≫
          (B ◁ ((((φ ▷ B) ▷ B) ▷ A) ≫ (α_ (A ⊗ B) B A).hom ≫ ((A ⊗ B) ◁ φ))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by monoidal
  rw [hcoh2]
  -- Step 3: Close remaining associators and unitors by monoidal coherence.
  calc
    _ = 𝟙 _ ⊗≫
        (B ◁ (B ◁ ((β_ B A).hom ▷ A))) ⊗≫
        (B ◁ ((ψ ▷ A) ▷ (B ⊗ A))) ⊗≫
        (B ◁ ((B ◁ ((β_ B A).hom ▷ B)) ▷ A)) ⊗≫
        (B ◁ ((((φ ▷ B) ▷ B) ▷ A) ≫ (α_ (A ⊗ B) B A).hom ≫ ((A ⊗ B) ◁ φ))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by monoidal

private lemma isComonHom_unbraidedSmash (B A : C) [BimonObj B] [ComonObj A] [ModObj B A]
    [IsLeftModCoalgebra B A] [IsInCocommClass γ[B,A]] :
    IsComonHom ((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A])) where
  hom_counit := by
    simp only [Comon.tensorObj_counit, Category.assoc]
    rw [← id_tensorHom B γ[B, A], tensorHom_comp_tensorHom_assoc, Category.id_comp,
      IsLeftModCoalgebra.smul_counit]
    have hsplit :
        (ε[B] ⊗ₘ ((ε[B] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom)) =
          (ε[B] ⊗ₘ (ε[B] ⊗ₘ ε[A])) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
      rw [← id_tensorHom (𝟙_ C), tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% hsplit, ← associator_naturality_assoc]
    have hfront :
        (Δ[B] ▷ A) ≫ ((ε[B] ⊗ₘ ε[B]) ⊗ₘ ε[A]) =
          (ε[B] ⊗ₘ ε[A]) ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) := by
      rw [← tensorHom_id Δ[B] A, tensorHom_comp_tensorHom, Category.id_comp,
        ComonObj.counit_comul_hom, ← Category.comp_id ε[A], ← tensorHom_comp_tensorHom,
        Category.comp_id, tensorHom_id]
    rw [reassoc_of% hfront]
    monoidal
  hom_comul := by
    simp only [Comon.tensorObj_comul, Category.assoc]
    have hpush : ∀ {Z : C} (f : B ⊗ (B ⊗ B) ⟶ Z),
        ((Δ[B] ≫ (B ◁ Δ[B]) ≫ f) ⊗ₘ Δ[A]) =
          ((Δ[B] ≫ (B ◁ Δ[B])) ⊗ₘ Δ[A]) ≫ (f ▷ (A ⊗ A)) := by
      intro Z f
      rw [← Category.assoc Δ[B] (B ◁ Δ[B]) f, ← Category.comp_id Δ[A],
        ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    -- Step 1: Expand LHS using module-coalgebra compatibility and four-fold coassociativity.
    have hLHS :
        (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A]) ≫ (Δ[B] ⊗ₘ Δ[A]) ≫ tensorμ B B A A =
          ((Δ[B] ≫ (B ◁ Δ[B])) ⊗ₘ Δ[A]) ≫
            ((B ◁ ((Δ[B] ≫ (β_ B B).hom) ▷ B)) ▷ (A ⊗ A)) ≫
            ((α_ B (B ⊗ B) B).inv ▷ (A ⊗ A)) ≫
            (((α_ B B B).inv ▷ B) ▷ (A ⊗ A)) ≫
            ((α_ (B ⊗ B) B B).hom ▷ (A ⊗ A)) ≫
            tensorμ (B ⊗ B) (B ⊗ B) A A ≫
            ((α_ B B A).hom ⊗ₘ (α_ B B A).hom) ≫
            ((B ◁ γ[B, A]) ⊗ₘ (B ◁ γ[B, A])) := by
      rw [← id_tensorHom B γ[B, A], tensorHom_comp_tensorHom_assoc, Category.id_comp,
        IsLeftModCoalgebra.smul_comul]
      have hsplit :
          (Δ[B] ⊗ₘ ((Δ[B] ⊗ₘ Δ[A]) ≫ tensorμ B B A A ≫ (γ[B, A] ⊗ₘ γ[B, A]))) =
            (Δ[B] ⊗ₘ (Δ[B] ⊗ₘ Δ[A])) ≫ ((B ⊗ B) ◁ tensorμ B B A A) ≫
              ((B ⊗ B) ◁ (γ[B, A] ⊗ₘ γ[B, A])) := by
        rw [← id_tensorHom (B ⊗ B), ← id_tensorHom (B ⊗ B), tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
      rw [reassoc_of% hsplit, tensorμ_natural_right]
      have hfront :
          (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (Δ[B] ⊗ₘ (Δ[B] ⊗ₘ Δ[A])) =
            ((Δ[B] ≫ (B ◁ Δ[B])) ⊗ₘ Δ[A]) ≫ ((B ◁ (Δ[B] ▷ B)) ▷ (A ⊗ A)) ≫
              ((α_ B (B ⊗ B) B).inv ▷ (A ⊗ A)) ≫ (((α_ B B B).inv ▷ B) ▷ (A ⊗ A)) ≫
              ((α_ (B ⊗ B) B B).hom ▷ (A ⊗ A)) ≫ (α_ (B ⊗ B) (B ⊗ B) (A ⊗ A)).hom := by
        have h1 :
            (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (Δ[B] ⊗ₘ (Δ[B] ⊗ₘ Δ[A])) =
              ((Δ[B] ≫ (Δ[B] ⊗ₘ Δ[B])) ⊗ₘ Δ[A]) ≫ (α_ (B ⊗ B) (B ⊗ B) (A ⊗ A)).hom := by
          rw [tensorHom_def Δ[B] (Δ[B] ⊗ₘ Δ[A]), tensorHom_def Δ[B] Δ[A]]
          simp only [whiskerLeft_comp]
          rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
            ← comp_whiskerRight_assoc (Δ[B] ▷ B) ((B ⊗ B) ◁ Δ[B]),
            ← tensorHom_def Δ[B] Δ[B], ← associator_naturality_right,
            ← comp_whiskerRight_assoc, ← tensorHom_def_assoc]
        rw [h1, comul_four_mid, reassoc_of% (hpush _)]
        simp only [comp_whiskerRight, Category.assoc]
      rw [reassoc_of% hfront, reassoc_of% (unbraidedSmash_coh B B B B A A)]
      simp only [comp_whiskerRight, whiskerLeft_comp, id_tensorHom, Category.assoc]
    -- Step 2: Expand RHS into the matching four-fold form without the inner braiding.
    have hRHS :
        (Δ[B] ⊗ₘ Δ[A]) ≫ tensorμ B B A A ≫
            (((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A])) ⊗ₘ
              ((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A]))) =
          ((Δ[B] ≫ (B ◁ Δ[B])) ⊗ₘ Δ[A]) ≫
            ((B ◁ (Δ[B] ▷ B)) ▷ (A ⊗ A)) ≫
            ((α_ B (B ⊗ B) B).inv ▷ (A ⊗ A)) ≫
            (((α_ B B B).inv ▷ B) ▷ (A ⊗ A)) ≫
            ((α_ (B ⊗ B) B B).hom ▷ (A ⊗ A)) ≫
            tensorμ (B ⊗ B) (B ⊗ B) A A ≫
            ((α_ B B A).hom ⊗ₘ (α_ B B A).hom) ≫
            ((B ◁ γ[B, A]) ⊗ₘ (B ◁ γ[B, A])) := by
      have hsplit :
          (((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A])) ⊗ₘ
              ((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A]))) =
            ((Δ[B] ▷ A) ⊗ₘ (Δ[B] ▷ A)) ≫ ((α_ B B A).hom ⊗ₘ (α_ B B A).hom) ≫
              ((B ◁ γ[B, A]) ⊗ₘ (B ◁ γ[B, A])) := by
        rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
      rw [hsplit, ← tensorμ_natural_left_assoc,
        ← tensorHom_id (Δ[B] ⊗ₘ Δ[B]) (A ⊗ A), tensorHom_comp_tensorHom_assoc,
        Category.comp_id, comul_four_mid, reassoc_of% (hpush _)]
      simp only [comp_whiskerRight, Category.assoc]
    -- Step 3: Factor out the inner `(Δ[B] ≫ (β_ B B).hom)` vs `Δ[B]` and apply cocomm-class.
    rw [hLHS, hRHS]
    rw [mid_factor_ψ B A γ[B, A] (Δ[B] ≫ (β_ B B).hom), mid_factor_ψ B A γ[B, A] Δ[B],
      ← IsInCocommClass.cocomm_smul (φ := γ[B, A])]

end BraidedHelpers

section SymmetricBimon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

private lemma braiding_tensorμ_symm (X₁ X₂ Y₁ Y₂ : C) :
    (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
  dsimp only [tensorμ]
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  have hmid :
      (Y₁ ◁ (β_ (X₁ ⊗ X₂) Y₂).hom) ≫ (Y₁ ◁ (α_ Y₂ X₁ X₂).inv) ≫
          (Y₁ ◁ ((β_ Y₂ X₁).hom ▷ X₂)) ≫ (Y₁ ◁ (α_ X₁ Y₂ X₂).hom) =
        (Y₁ ◁ (α_ X₁ X₂ Y₂).hom) ≫ (Y₁ ◁ (X₁ ◁ (β_ X₂ Y₂).hom)) := by
    simp only [← whiskerLeft_comp]
    congr 1
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hmid, BraidedCategory.braiding_tensor_left_hom, tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫
        (X₁ ◁ ((β_ X₂ Y₁).hom ▷ Y₂)) ⊗≫
        (((β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂)) ≫ ((Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by monoidal

private lemma isComonHom_braiding (X Y : C) [ComonObj X] [ComonObj Y] :
    IsComonHom (β_ X Y).hom where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit,
      ← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
    monoidal
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul,
      ← BraidedCategory.braiding_naturality_assoc, braiding_tensorμ_symm, Category.assoc]

private lemma smashDistLaw_eq_unbraided_comp_braiding (B A : C) [BimonObj B]
    [ModObj B A] [IsInCocommClass γ[B,A]] :
    smashDistLaw B A = ((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A])) ≫ (β_ B A).hom := by
  have hcomp :
      smashDistLaw B A ≫ (β_ A B).hom =
        ((Δ[B] ≫ (β_ B B).hom) ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A]) := by
    rw [smashDistLaw_def]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_left (X := B ⊗ A) γ[B, A] B,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
  rw [← IsInCocommClass.cocomm_smul_left γ[B, A]] at hcomp
  have h2 := congrArg (· ≫ (β_ B A).hom) hcomp
  simpa only [Category.assoc, SymmetricCategory.symmetry, Category.comp_id] using h2

/-- In a symmetric monoidal category, when `A` is a left `B`-module coalgebra whose action
`γ[B, A]` lies in the cocommutativity class of `B`, the smash distributive law
`smashDistLaw B A : B ⊗ A ⟶ A ⊗ B` is a comonoid morphism. -/
theorem isComonHom_smashDistLaw (B A : C) [BimonObj B] [ComonObj A] [ModObj B A]
    [IsLeftModCoalgebra B A] [IsInCocommClass γ[B,A]] :
    IsComonHom (smashDistLaw B A) := by
  have _ : IsComonHom ((Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ γ[B, A])) :=
    isComonHom_unbraidedSmash B A
  have _ : IsComonHom (β_ B A).hom := isComonHom_braiding B A
  rw [smashDistLaw_eq_unbraided_comp_braiding B A]
  infer_instance

private lemma isComonHom_smashMonObj_one (B A : C) [BimonObj B] [BimonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    @IsComonHom C _ _ (𝟙_ C) (A ⊗ B) (ComonObj.instTensorUnit C) _ (smashMonObj B A).one := by
  let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
  have _ : IsComonHom (λ_ (𝟙_ C)).inv := isComonHom_leftUnitor_inv
  have _ : IsComonHom η[A] := isComonHom_bimon_one A
  have _ : IsComonHom η[B] := isComonHom_bimon_one B
  have _ : IsComonHom (η[A] ⊗ₘ η[B]) := isComonHom_tensorHom η[A] η[B]
  rw [smashMonObj_one]
  infer_instance

private lemma isComonHom_smashMonObj_mul (B A : C) [BimonObj B] [BimonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [IsLeftModCoalgebra B A] [IsInCocommClass γ[B,A]] :
    IsComonHom (smashMonObj B A).mul := by
  have _ : IsComonHom (α_ A B (A ⊗ B)).hom := isComonHom_associator_hom A B (A ⊗ B)
  have _ : IsComonHom (α_ B A B).inv := isComonHom_associator_inv B A B
  have _ : IsComonHom (A ◁ (α_ B A B).inv) := isComonHom_whiskerLeft A (α_ B A B).inv
  have _ : IsComonHom (smashDistLaw B A) := isComonHom_smashDistLaw B A
  have _ : IsComonHom (smashDistLaw B A ▷ B) := isComonHom_whiskerRight (smashDistLaw B A) B
  have _ : IsComonHom (A ◁ (smashDistLaw B A ▷ B)) :=
    isComonHom_whiskerLeft A (smashDistLaw B A ▷ B)
  have _ : IsComonHom (α_ A B B).hom := isComonHom_associator_hom A B B
  have _ : IsComonHom (A ◁ (α_ A B B).hom) := isComonHom_whiskerLeft A (α_ A B B).hom
  have _ : IsComonHom (α_ A A (B ⊗ B)).inv := isComonHom_associator_inv A A (B ⊗ B)
  have _ : IsComonHom μ[A] := isComonHom_bimon_mul A
  have _ : IsComonHom μ[B] := isComonHom_bimon_mul B
  have _ : IsComonHom (μ[A] ⊗ₘ μ[B]) := isComonHom_tensorHom μ[A] μ[B]
  rw [smashMonObj_mul]
  infer_instance

/-- The smash product bimonoid structure `BimonObj (A ⊗ H)` in a symmetric monoidal category for
bimonoids `H, A` when `A` is a left `H`-module algebra and left `H`-module coalgebra with
`γ[H, A]` in the cocommutativity class of `H`. -/
@[expose, instance_reducible]
def smashBimonObj (H A : C) [BimonObj H] [BimonObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] : BimonObj (A ⊗ H) :=
  @BimonObj.mk C _ _ _ (A ⊗ H) (smashMonObj H A) inferInstance
    (by
      have hc := (isComonHom_smashMonObj_mul H A).hom_comul
      rw [Comon.tensorObj_comul (A ⊗ H) (A ⊗ H), Category.assoc] at hc
      exact hc)
    (by
      let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
      have hc := (isComonHom_smashMonObj_one H A).hom_comul
      rw [ComonObj.instTensorUnit_comul] at hc
      exact hc)
    (by exact (isComonHom_smashMonObj_mul H A).hom_counit)
    (by
      let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
      exact (isComonHom_smashMonObj_one H A).hom_counit)

/-- Evaluating the unit of `CategoryTheory.smashBimonObj H A`. -/
@[simp]
lemma smashBimonObj_one (H A : C) [BimonObj H] [BimonObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashBimonObj H A).one = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[H]) := rfl

/-- Evaluating the multiplication of `CategoryTheory.smashBimonObj H A`. -/
@[simp]
lemma smashBimonObj_mul (H A : C) [BimonObj H] [BimonObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashBimonObj H A).mul = (smashMonObj H A).mul := rfl

/-- Evaluating the counit of `CategoryTheory.smashBimonObj H A`. -/
@[simp]
lemma smashBimonObj_counit (H A : C) [BimonObj H] [BimonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashBimonObj H A).counit = (ε[A] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom := rfl

/-- Evaluating the comultiplication of `CategoryTheory.smashBimonObj H A`. -/
@[simp]
lemma smashBimonObj_comul (H A : C) [BimonObj H] [BimonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashBimonObj H A).comul = Δ[A ⊗ H] := rfl

/-- The bundled smash product bimonoid `A ♯ H` in `Bimon C`. -/
@[expose]
def smashBimon (H A : C) [BimonObj H] [BimonObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] : Bimon C :=
  let _ : BimonObj (A ⊗ H) := smashBimonObj H A
  Bimon.mk' (A ⊗ H)

/-- Underlying object of `CategoryTheory.smashBimon H A` is `A ⊗ H`. -/
@[simp]
lemma smashBimon_X (H A : C) [BimonObj H] [BimonObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashBimon H A).X.X = A ⊗ H := rfl

end SymmetricBimon

end SmashBimon

/-! ### 2. Smash Product Antipode and Hopf Object -/

section SmashHopf

section ConvolutionAntipode

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- The antipode morphism `(β_ A H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[A]) ≫ smashDistLaw H A` on a smash product
`A ⊗ H`. -/
@[expose]
def smashAntipode (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] : A ⊗ H ⟶ A ⊗ H :=
  (β_ A H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[A]) ≫ smashDistLaw H A

/-- Definitional unfolding of `CategoryTheory.smashAntipode`. -/
lemma smashAntipode_def (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] :
    smashAntipode H A = (β_ A H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[A]) ≫ smashDistLaw H A := rfl

private def smashInl (H A : C) [MonObj H] : A ⟶ A ⊗ H :=
  (ρ_ A).inv ≫ (A ◁ η[H])

private def smashInr (H A : C) [MonObj A] : H ⟶ A ⊗ H :=
  (λ_ H).inv ≫ (η[A] ▷ H)

private def smashFst (A H : C) [ComonObj H] : A ⊗ H ⟶ A :=
  (A ◁ ε[H]) ≫ (ρ_ A).hom

private def smashSnd (A H : C) [ComonObj A] : A ⊗ H ⟶ H :=
  (ε[A] ▷ H) ≫ (λ_ H).hom

private lemma isComonHom_smashFst (A H : C) [ComonObj A] [ComonObj H] :
    IsComonHom (smashFst A H) where
  hom_counit := by
    dsimp only [smashFst]
    rw [Category.assoc, ← rightUnitor_naturality, ← Category.assoc, ← tensorHom_def',
      Comon.tensorObj_counit, unitors_equal]
  hom_comul := by
    dsimp only [smashFst]
    rw [Comon.tensorObj_comul, Category.assoc, ← rightUnitor_naturality]
    have hsplit :
        ((A ◁ ε[H] ≫ (ρ_ A).hom) ⊗ₘ (A ◁ ε[H] ≫ (ρ_ A).hom)) =
          ((A ◁ ε[H]) ⊗ₘ (A ◁ ε[H])) ≫ ((ρ_ A).hom ⊗ₘ (ρ_ A).hom) := by
      rw [tensorHom_comp_tensorHom]
    rw [Category.assoc, hsplit, ← tensorμ_natural_right_assoc]
    have h1 :
        (Δ[A] ⊗ₘ Δ[H]) ≫ ((A ⊗ A) ◁ (ε[H] ⊗ₘ ε[H])) =
          (Δ[A] ⊗ₘ ε[H]) ≫ ((A ⊗ A) ◁ (λ_ (𝟙_ C)).inv) := by
      rw [← id_tensorHom (A ⊗ A), tensorHom_comp_tensorHom, ComonObj.counit_comul_hom,
        ← tensorHom_comp_tensorHom, id_tensorHom]
    rw [reassoc_of% h1, tensorHom_def' Δ[A] ε[H]]
    simp only [tensorμ, braiding_tensorUnit_right, Category.assoc]
    monoidal

private lemma isComonHom_smashSnd (A H : C) [ComonObj A] [ComonObj H] :
    IsComonHom (smashSnd A H) where
  hom_counit := by
    dsimp only [smashSnd]
    rw [Category.assoc, ← leftUnitor_naturality, ← tensorHom_def_assoc, Comon.tensorObj_counit]
  hom_comul := by
    dsimp only [smashSnd]
    rw [Comon.tensorObj_comul, Category.assoc, ← leftUnitor_naturality]
    have hsplit :
        ((ε[A] ▷ H ≫ (λ_ H).hom) ⊗ₘ (ε[A] ▷ H ≫ (λ_ H).hom)) =
          ((ε[A] ▷ H) ⊗ₘ (ε[A] ▷ H)) ≫ ((λ_ H).hom ⊗ₘ (λ_ H).hom) := by
      rw [tensorHom_comp_tensorHom]
    rw [Category.assoc, hsplit, ← tensorμ_natural_left_assoc]
    have h1 :
        (Δ[A] ⊗ₘ Δ[H]) ≫ ((ε[A] ⊗ₘ ε[A]) ▷ (H ⊗ H)) =
          (ε[A] ⊗ₘ Δ[H]) ≫ ((λ_ (𝟙_ C)).inv ▷ (H ⊗ H)) := by
      rw [← tensorHom_id (ε[A] ⊗ₘ ε[A]), tensorHom_comp_tensorHom, ComonObj.counit_comul_hom,
        ← tensorHom_comp_tensorHom, tensorHom_id]
    rw [reassoc_of% h1, tensorHom_def ε[A] Δ[H]]
    simp only [tensorμ, braiding_tensorUnit_left, Category.assoc]
    monoidal

private lemma smashMul_push_etaH_right (H A : C) [BimonObj H] [MonObj A] [ModObj H A] :
    ((A ⊗ H) ◁ (A ◁ η[H])) ≫ (α_ A H (A ⊗ H)).hom ≫ (A ◁ (α_ H A H).inv) ≫
        (A ◁ (smashDistLaw H A ▷ H)) ≫ (A ◁ (α_ A H H).hom) ≫
        (α_ A A (H ⊗ H)).inv ≫ (μ[A] ⊗ₘ μ[H]) =
      (α_ A H (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ H A (𝟙_ C)).inv) ≫
        (A ◁ (smashDistLaw H A ▷ 𝟙_ C)) ≫ (A ◁ (α_ A H (𝟙_ C)).hom) ≫
        (α_ A A (H ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ H).hom) := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    associator_inv_naturality_right, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc A ((H ⊗ A) ◁ η[H]) (smashDistLaw H A ▷ H),
    whisker_exchange, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc A ((A ⊗ H) ◁ η[H]), associator_naturality_right,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    ← id_tensorHom (A ⊗ A) (H ◁ η[H]), tensorHom_comp_tensorHom, Category.id_comp,
    MonObj.mul_one]

private lemma isMonHom_smashInl (H A : C) [BimonObj H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    @IsMonHom C _ _ A (A ⊗ H) _ (smashMonObj H A) (smashInl H A) :=
  @IsMonHom.mk C _ _ A (A ⊗ H) _ (smashMonObj H A) (smashInl H A)
    (by
      dsimp only [smashInl]
      rw [smashMonObj_one, ← Category.assoc, rightUnitor_inv_naturality, unitors_inv_equal,
        Category.assoc, ← tensorHom_def])
    (by
      symm
      dsimp only [smashInl]
      rw [smashMonObj_mul]
      have hsplit :
          (((ρ_ A).inv ≫ (A ◁ η[H])) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ η[H]))) =
            ((ρ_ A).inv ⊗ₘ (ρ_ A).inv) ≫ ((A ◁ η[H]) ▷ (A ⊗ 𝟙_ C)) ≫
              ((A ⊗ H) ◁ (A ◁ η[H])) := by
        rw [← tensorHom_comp_tensorHom, tensorHom_def (A ◁ η[H]) (A ◁ η[H])]
      rw [reassoc_of% hsplit, smashMul_push_etaH_right]
      have hpushL :
          ((A ◁ η[H]) ▷ (A ⊗ 𝟙_ C)) ≫ (α_ A H (A ⊗ 𝟙_ C)).hom ≫
              (A ◁ (α_ H A (𝟙_ C)).inv) ≫
              (A ◁ (smashDistLaw H A ▷ 𝟙_ C)) ≫ (A ◁ (α_ A H (𝟙_ C)).hom) ≫
              (α_ A A (H ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ H).hom) =
            (α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ (𝟙_ C) A (𝟙_ C)).inv) ≫
              (A ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ C)) ≫ (A ◁ (α_ A (𝟙_ C) (𝟙_ C)).hom) ≫
              (α_ A A (𝟙_ C ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ ((ρ_ (𝟙_ C)).hom ≫ η[H])) := by
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
          associator_inv_naturality_left, whiskerLeft_comp_assoc,
          ← whiskerLeft_comp_assoc A ((η[H] ▷ A) ▷ 𝟙_ C), ← comp_whiskerRight,
          smashDistLaw_one_left, comp_whiskerRight, comp_whiskerRight,
          whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
          ← whiskerLeft_comp_assoc A ((A ◁ η[H]) ▷ 𝟙_ C), associator_naturality_middle,
          whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          ← id_tensorHom (A ⊗ A) (η[H] ▷ 𝟙_ C), tensorHom_comp_tensorHom, Category.id_comp,
          ← rightUnitor_naturality, ← whiskerLeft_comp_assoc A ((λ_ A).hom ▷ 𝟙_ C),
          ← comp_whiskerRight]
      rw [hpushL]
      have htail :
          (μ[A] ⊗ₘ ((ρ_ (𝟙_ C)).hom ≫ η[H])) =
            (μ[A] ▷ (𝟙_ C ⊗ 𝟙_ C)) ≫ (A ◁ ((ρ_ (𝟙_ C)).hom ≫ η[H])) := by
        rw [tensorHom_def]
      rw [htail, whiskerLeft_comp, rightUnitor_inv_naturality_assoc]
      calc
        _ = 𝟙 _ ⊗≫ (μ[A] ▷ 𝟙_ C) ⊗≫ (A ◁ η[H]) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by monoidal)

private lemma isMonHom_smashInr (H A : C) [BimonObj H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    @IsMonHom C _ _ H (A ⊗ H) _ (smashMonObj H A) (smashInr H A) :=
  @IsMonHom.mk C _ _ H (A ⊗ H) _ (smashMonObj H A) (smashInr H A)
    (by
      dsimp only [smashInr]
      rw [smashMonObj_one, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
        ← tensorHom_def'])
    (by
      symm
      dsimp only [smashInr]
      rw [smashMonObj_mul]
      have hsplit :
          (((λ_ H).inv ≫ (η[A] ▷ H)) ⊗ₘ ((λ_ H).inv ≫ (η[A] ▷ H))) =
            ((λ_ H).inv ⊗ₘ (λ_ H).inv) ≫ ((𝟙_ C ⊗ H) ◁ (η[A] ▷ H)) ≫
              ((η[A] ▷ H) ▷ (A ⊗ H)) := by
        rw [← tensorHom_comp_tensorHom, tensorHom_def' (η[A] ▷ H) (η[A] ▷ H)]
      rw [reassoc_of% hsplit]
      have hpushL :
          ((η[A] ▷ H) ▷ (A ⊗ H)) ≫ (α_ A H (A ⊗ H)).hom ≫ (A ◁ (α_ H A H).inv) ≫
              (A ◁ (smashDistLaw H A ▷ H)) ≫ (A ◁ (α_ A H H).hom) ≫
              (α_ A A (H ⊗ H)).inv ≫ (μ[A] ⊗ₘ μ[H]) =
            (α_ (𝟙_ C) H (A ⊗ H)).hom ≫ (𝟙_ C ◁ (α_ H A H).inv) ≫
              (𝟙_ C ◁ (smashDistLaw H A ▷ H)) ≫ (𝟙_ C ◁ (α_ A H H).hom) ≫
              (α_ (𝟙_ C) A (H ⊗ H)).inv ≫ ((λ_ A).hom ⊗ₘ μ[H]) := by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← tensorHom_id (η[A] ▷ A) (H ⊗ H),
          tensorHom_comp_tensorHom, Category.id_comp, MonObj.one_mul]
      rw [hpushL]
      have hpushR :
          ((𝟙_ C ⊗ H) ◁ (η[A] ▷ H)) ≫ (α_ (𝟙_ C) H (A ⊗ H)).hom ≫
              (𝟙_ C ◁ (α_ H A H).inv) ≫ (𝟙_ C ◁ (smashDistLaw H A ▷ H)) ≫
              (𝟙_ C ◁ (α_ A H H).hom) ≫ (α_ (𝟙_ C) A (H ⊗ H)).inv ≫ ((λ_ A).hom ⊗ₘ μ[H]) =
            (α_ (𝟙_ C) H (𝟙_ C ⊗ H)).hom ≫ (𝟙_ C ◁ (α_ H (𝟙_ C) H).inv) ≫
              (𝟙_ C ◁ (((ρ_ H).hom ≫ (λ_ H).inv) ▷ H)) ≫ (𝟙_ C ◁ (α_ (𝟙_ C) H H).hom) ≫
              (α_ (𝟙_ C) (𝟙_ C) (H ⊗ H)).inv ≫ (((λ_ (𝟙_ C)).hom ≫ η[A]) ⊗ₘ μ[H]) := by
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          associator_inv_naturality_middle, whiskerLeft_comp_assoc,
          ← whiskerLeft_comp_assoc (𝟙_ C) ((H ◁ η[A]) ▷ H), ← comp_whiskerRight,
          smashDistLaw_one_right, comp_whiskerRight, comp_whiskerRight,
          whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
          ← whiskerLeft_comp_assoc (𝟙_ C) ((η[A] ▷ H) ▷ H), associator_naturality_left,
          whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← tensorHom_id (𝟙_ C ◁ η[A]) (H ⊗ H), tensorHom_comp_tensorHom, Category.id_comp,
          ← leftUnitor_naturality, ← whiskerLeft_comp_assoc (𝟙_ C) ((ρ_ H).hom ▷ H),
          ← comp_whiskerRight]
      rw [hpushR]
      have htail :
          (((λ_ (𝟙_ C)).hom ≫ η[A]) ⊗ₘ μ[H]) =
            ((𝟙_ C ⊗ 𝟙_ C) ◁ μ[H]) ≫ (((λ_ (𝟙_ C)).hom ≫ η[A]) ▷ H) := by
        rw [tensorHom_def']
      rw [htail, comp_whiskerRight, leftUnitor_inv_naturality_assoc]
      calc
        _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[H]) ⊗≫ (η[A] ▷ H) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by monoidal)

private lemma smashInl_smashInr_mul (H A : C) [BimonObj H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    (smashInl H A ⊗ₘ smashInr H A) ≫ (smashMonObj H A).mul = 𝟙 (A ⊗ H) := by
  dsimp only [smashInl, smashInr]
  rw [smashMonObj_mul]
  have hsplit :
      (((ρ_ A).inv ≫ (A ◁ η[H])) ⊗ₘ ((λ_ H).inv ≫ (η[A] ▷ H))) =
        ((ρ_ A).inv ⊗ₘ (λ_ H).inv) ≫ ((A ⊗ 𝟙_ C) ◁ (η[A] ▷ H)) ≫
          ((A ◁ η[H]) ▷ (A ⊗ H)) := by
    rw [← tensorHom_comp_tensorHom, tensorHom_def' (A ◁ η[H]) (η[A] ▷ H)]
  rw [reassoc_of% hsplit]
  have hpush1 :
      ((A ◁ η[H]) ▷ (A ⊗ H)) ≫ (α_ A H (A ⊗ H)).hom ≫ (A ◁ (α_ H A H).inv) ≫
          (A ◁ (smashDistLaw H A ▷ H)) ≫ (A ◁ (α_ A H H).hom) ≫
          (α_ A A (H ⊗ H)).inv ≫ (μ[A] ⊗ₘ μ[H]) =
        (α_ A (𝟙_ C) (A ⊗ H)).hom ≫ (A ◁ (α_ (𝟙_ C) A H).inv) ≫
          (A ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ H)) ≫ (A ◁ (α_ A (𝟙_ C) H).hom) ≫
          (α_ A A (𝟙_ C ⊗ H)).inv ≫ (μ[A] ⊗ₘ (λ_ H).hom) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      associator_inv_naturality_left, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((η[H] ▷ A) ▷ H), ← comp_whiskerRight,
      smashDistLaw_one_left, comp_whiskerRight, comp_whiskerRight,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← whiskerLeft_comp_assoc A ((A ◁ η[H]) ▷ H), associator_naturality_middle,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      ← id_tensorHom (A ⊗ A) (η[H] ▷ H), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.one_mul, ← whiskerLeft_comp_assoc A ((λ_ A).hom ▷ H), ← comp_whiskerRight]
  rw [hpush1]
  have hcoh :
      (α_ A (𝟙_ C) (A ⊗ H)).hom ≫ (A ◁ (α_ (𝟙_ C) A H).inv) ≫
          (A ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ H)) ≫ (A ◁ (α_ A (𝟙_ C) H).hom) ≫
          (α_ A A (𝟙_ C ⊗ H)).inv =
        ((ρ_ A).hom ▷ (A ⊗ H)) ≫ (α_ A A H).inv ≫ ((A ⊗ A) ◁ (λ_ H).inv) := by
    monoidal
  rw [reassoc_of% hcoh, whisker_exchange_assoc, associator_inv_naturality_middle_assoc]
  have hcancel :
      ((A ◁ η[A]) ▷ H) ≫ ((A ⊗ A) ◁ (λ_ H).inv) ≫ (μ[A] ⊗ₘ (λ_ H).hom) =
        (ρ_ A).hom ▷ H := by
    rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom, MonObj.mul_one, Iso.inv_hom_id,
      tensorHom_id]
  rw [hcancel]
  monoidal

private lemma smashInr_smashInl_mul (H A : C) [BimonObj H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    (smashInr H A ⊗ₘ smashInl H A) ≫ (smashMonObj H A).mul = smashDistLaw H A := by
  dsimp only [smashInr, smashInl]
  rw [smashMonObj_mul]
  have hsplit :
      (((λ_ H).inv ≫ (η[A] ▷ H)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ η[H]))) =
        ((λ_ H).inv ⊗ₘ (ρ_ A).inv) ≫ ((η[A] ▷ H) ▷ (A ⊗ 𝟙_ C)) ≫
          ((A ⊗ H) ◁ (A ◁ η[H])) := by
    rw [← tensorHom_comp_tensorHom, tensorHom_def (η[A] ▷ H) (A ◁ η[H])]
  rw [reassoc_of% hsplit, smashMul_push_etaH_right]
  have hpushL :
      ((η[A] ▷ H) ▷ (A ⊗ 𝟙_ C)) ≫ (α_ A H (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ H A (𝟙_ C)).inv) ≫
          (A ◁ (smashDistLaw H A ▷ 𝟙_ C)) ≫ (A ◁ (α_ A H (𝟙_ C)).hom) ≫
          (α_ A A (H ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ H).hom) =
        (α_ (𝟙_ C) H (A ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ H A (𝟙_ C)).inv) ≫
          (𝟙_ C ◁ (smashDistLaw H A ▷ 𝟙_ C)) ≫ (𝟙_ C ◁ (α_ A H (𝟙_ C)).hom) ≫
          (α_ (𝟙_ C) A (H ⊗ 𝟙_ C)).inv ≫ ((λ_ A).hom ⊗ₘ (ρ_ H).hom) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← tensorHom_id (η[A] ▷ A) (H ⊗ 𝟙_ C),
      tensorHom_comp_tensorHom, Category.id_comp, MonObj.one_mul]
  rw [hpushL]
  calc
    _ = 𝟙 _ ⊗≫ smashDistLaw H A ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

private lemma comul_smashFst_smashSnd (A H : C) [ComonObj A] [ComonObj H] :
    Δ[A ⊗ H] ≫ (smashFst A H ⊗ₘ smashSnd A H) = 𝟙 (A ⊗ H) := by
  dsimp only [smashFst, smashSnd]
  rw [Comon.tensorObj_comul]
  have hsplit :
      (((A ◁ ε[H]) ≫ (ρ_ A).hom) ⊗ₘ ((ε[A] ▷ H) ≫ (λ_ H).hom)) =
        ((𝟙 A ⊗ₘ ε[H]) ⊗ₘ (ε[A] ⊗ₘ 𝟙 H)) ≫ ((ρ_ A).hom ⊗ₘ (λ_ H).hom) := by
    rw [id_tensorHom, tensorHom_id, tensorHom_comp_tensorHom]
  rw [Category.assoc, hsplit, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [id_tensorHom, tensorHom_id, ComonObj.comul_counit, ComonObj.counit_comul,
    tensorμ, braiding_tensorUnit_left, Category.assoc]
  monoidal

private lemma comul_smashSnd_smashFst (A H : C) [ComonObj A] [ComonObj H] :
    Δ[A ⊗ H] ≫ (smashSnd A H ⊗ₘ smashFst A H) = (β_ A H).hom := by
  dsimp only [smashFst, smashSnd]
  rw [Comon.tensorObj_comul]
  have hsplit :
      (((ε[A] ▷ H) ≫ (λ_ H).hom) ⊗ₘ ((A ◁ ε[H]) ≫ (ρ_ A).hom)) =
        ((ε[A] ⊗ₘ 𝟙 H) ⊗ₘ (𝟙 A ⊗ₘ ε[H])) ≫ ((λ_ H).hom ⊗ₘ (ρ_ A).hom) := by
    rw [id_tensorHom, tensorHom_id, tensorHom_comp_tensorHom]
  rw [Category.assoc, hsplit, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [id_tensorHom, tensorHom_id, ComonObj.comul_counit, ComonObj.counit_comul,
    tensorμ, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (β_ A H).hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

attribute [-instance] Mon.instMonObjTensorObj in
private lemma smashAntipode_left_and_right (H A : C) [HopfObj H] [HopfObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    (Δ[A ⊗ H] ≫ (smashAntipode H A ▷ (A ⊗ H)) ≫ (smashMonObj H A).mul =
        ε[A ⊗ H] ≫ (smashMonObj H A).one) ∧
      (Δ[A ⊗ H] ≫ ((A ⊗ H) ◁ smashAntipode H A) ≫ (smashMonObj H A).mul =
        ε[A ⊗ H] ≫ (smashMonObj H A).one) := by
  -- Step 1: Lift component morphisms and antipodes into `Conv (A ⊗ H) (A ⊗ H)` via `Conv.bimap`.
  let _ : IsComonHom (smashFst A H) := isComonHom_smashFst A H
  let _ : IsComonHom (smashSnd A H) := isComonHom_smashSnd A H
  let _ : MonObj (A ⊗ H) := smashMonObj H A
  let _ : IsMonHom (smashInl H A) := isMonHom_smashInl H A
  let _ : IsMonHom (smashInr H A) := isMonHom_smashInr H A
  let ΦA : Conv A A →* Conv (A ⊗ H) (A ⊗ H) := Conv.bimap (smashFst A H) (smashInl H A)
  let ΦH : Conv H H →* Conv (A ⊗ H) (A ⊗ H) := Conv.bimap (smashSnd A H) (smashInr H A)
  let uA := ΦA (Conv.ofHom (𝟙 A))
  let vA := ΦA (Conv.ofHom 𝒮[A])
  let uH := ΦH (Conv.ofHom (𝟙 H))
  let vH := ΦH (Conv.ofHom 𝒮[H])
  have hSA_left : (Conv.ofHom 𝒮[A] : Conv A A) * Conv.ofHom (𝟙 A) = 1 := by
    apply Conv.ext
    rw [Conv.mul_hom_eq_tensorHom, Conv.one_hom, Conv.ofHom_hom, Conv.ofHom_hom,
      tensorHom_id, HopfObj.antipode_left]
  have hSA_right : (Conv.ofHom (𝟙 A) : Conv A A) * Conv.ofHom 𝒮[A] = 1 := by
    apply Conv.ext
    rw [Conv.mul_hom_eq_tensorHom, Conv.one_hom, Conv.ofHom_hom, Conv.ofHom_hom,
      id_tensorHom, HopfObj.antipode_right]
  have hSH_left : (Conv.ofHom 𝒮[H] : Conv H H) * Conv.ofHom (𝟙 H) = 1 := by
    apply Conv.ext
    rw [Conv.mul_hom_eq_tensorHom, Conv.one_hom, Conv.ofHom_hom, Conv.ofHom_hom,
      tensorHom_id, HopfObj.antipode_left]
  have hSH_right : (Conv.ofHom (𝟙 H) : Conv H H) * Conv.ofHom 𝒮[H] = 1 := by
    apply Conv.ext
    rw [Conv.mul_hom_eq_tensorHom, Conv.one_hom, Conv.ofHom_hom, Conv.ofHom_hom,
      id_tensorHom, HopfObj.antipode_right]
  have hvAuA : vA * uA = 1 := by
    dsimp only [uA, vA]
    rw [← map_mul, hSA_left, map_one]
  have huAvA : uA * vA = 1 := by
    dsimp only [uA, vA]
    rw [← map_mul, hSA_right, map_one]
  have hvHuH : vH * uH = 1 := by
    dsimp only [uH, vH]
    rw [← map_mul, hSH_left, map_one]
  have huHvH : uH * vH = 1 := by
    dsimp only [uH, vH]
    rw [← map_mul, hSH_right, map_one]
  -- Step 2: Factor `𝟙 (A ⊗ H)` and `smashAntipode H A` as `uA * uH` and `vH * vA`.
  let eId : Conv (A ⊗ H) (A ⊗ H) := Conv.ofHom (𝟙 (A ⊗ H))
  let eS : Conv (A ⊗ H) (A ⊗ H) := Conv.ofHom (smashAntipode H A)
  have huAuH : uA * uH = eId := by
    apply Conv.ext
    dsimp only [uA, uH, ΦA, ΦH, eId]
    rw [Conv.mul_hom_eq_tensorHom, Conv.bimap_hom, Conv.bimap_hom, Conv.ofHom_hom,
      Conv.ofHom_hom, Conv.ofHom_hom, Category.comp_id, Category.comp_id,
      ← tensorHom_comp_tensorHom_assoc, reassoc_of% (comul_smashFst_smashSnd A H)]
    exact smashInl_smashInr_mul H A
  have hvHvA : vH * vA = eS := by
    apply Conv.ext
    dsimp only [vH, vA, ΦH, ΦA, eS]
    rw [Conv.mul_hom_eq_tensorHom, Conv.bimap_hom, Conv.bimap_hom, Conv.ofHom_hom,
      Conv.ofHom_hom, Conv.ofHom_hom, Category.assoc, Category.assoc,
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      reassoc_of% (comul_smashSnd_smashFst A H)]
    exact (congrArg ((β_ A H).hom ≫ (𝒮[H] ⊗ₘ 𝒮[A]) ≫ ·) (smashInr_smashInl_mul H A)).trans
      (smashAntipode_def H A).symm
  -- Step 3: Cancel nested inverses to conclude both left and right antipode equations.
  have hL : eS * eId = 1 := by
    rw [← huAuH, ← hvHvA, _root_.mul_assoc vH vA (uA * uH), ← _root_.mul_assoc vA uA uH,
      hvAuA, _root_.one_mul, hvHuH]
  have hR : eId * eS = 1 := by
    rw [← huAuH, ← hvHvA, _root_.mul_assoc uA uH (vH * vA), ← _root_.mul_assoc uH vH vA,
      huHvH, _root_.one_mul, huAvA]
  have hL' : Conv.asHom (eS * eId) = Conv.asHom (1 : Conv (A ⊗ H) (A ⊗ H)) :=
    congrArg Conv.asHom hL
  have hR' : Conv.asHom (eId * eS) = Conv.asHom (1 : Conv (A ⊗ H) (A ⊗ H)) :=
    congrArg Conv.asHom hR
  dsimp only [eS, eId] at hL' hR'
  rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_one, Conv.asHom_ofHom, Conv.asHom_ofHom,
    tensorHom_id] at hL'
  rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_one, Conv.asHom_ofHom, Conv.asHom_ofHom,
    id_tensorHom] at hR'
  exact ⟨hL', hR'⟩

end ConvolutionAntipode

section SymmetricHopf

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

/-- The smash product Hopf structure `HopfObj (A ⊗ H)` in a symmetric monoidal category for Hopf
objects `H, A` when `A` is a left `H`-module algebra and left `H`-module coalgebra with `γ[H, A]`
in the cocommutativity class of `H`. -/
@[expose, instance_reducible]
def smashHopfObj (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] : HopfObj (A ⊗ H) :=
  @HopfObj.mk C _ _ _ (A ⊗ H) (smashBimonObj H A) (smashAntipode H A)
    (by exact (smashAntipode_left_and_right H A).1)
    (by exact (smashAntipode_left_and_right H A).2)

/-- Evaluating the unit of `CategoryTheory.smashHopfObj H A`. -/
@[simp]
lemma smashHopfObj_one (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopfObj H A).one = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[H]) := rfl

/-- Evaluating the multiplication of `CategoryTheory.smashHopfObj H A`. -/
@[simp]
lemma smashHopfObj_mul (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopfObj H A).mul = (smashMonObj H A).mul := rfl

/-- Evaluating the counit of `CategoryTheory.smashHopfObj H A`. -/
@[simp]
lemma smashHopfObj_counit (H A : C) [HopfObj H] [HopfObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopfObj H A).counit = (ε[A] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom := rfl

/-- Evaluating the comultiplication of `CategoryTheory.smashHopfObj H A`. -/
@[simp]
lemma smashHopfObj_comul (H A : C) [HopfObj H] [HopfObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopfObj H A).comul = Δ[A ⊗ H] := rfl

/-- Evaluating the antipode of `CategoryTheory.smashHopfObj H A`. -/
@[simp]
lemma smashHopfObj_antipode (H A : C) [HopfObj H] [HopfObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopfObj H A).antipode = smashAntipode H A := rfl

/-- The bundled smash product Hopf object `A ♯ H` in `Hopf C`. -/
@[expose]
def smashHopf (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] : Hopf C :=
  let _ : HopfObj (A ⊗ H) := smashHopfObj H A
  ⟨A ⊗ H⟩

/-- Underlying object of `CategoryTheory.smashHopf H A` is `A ⊗ H`. -/
@[simp]
lemma smashHopf_X (H A : C) [HopfObj H] [HopfObj A] [ModObj H A] [IsLeftModAlgebra H A]
    [IsLeftModCoalgebra H A] [IsInCocommClass γ[H,A]] :
    (smashHopf H A).X = A ⊗ H := rfl

end SymmetricHopf

end SmashHopf

/-! ### 3. Semidirect Product of Groups in `Type u` -/

section SemidirectProduct

open CartesianMonoidalCategory

/-- Canonical internal group object structure `GrpObj G` in `Type u` induced by `[Group G]`. -/
@[expose, instance_reducible]
def groupGrpObj (G : Type u) [Group G] : GrpObj G where
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := by ext ⟨⟨⟩, x⟩; exact _root_.one_mul x
  mul_one := by ext ⟨x, ⟨⟩⟩; exact _root_.mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.mul_assoc x y z
  inv := ↾fun x ↦ x⁻¹
  left_inv := by ext x; exact inv_mul_cancel x
  right_inv := by ext x; exact mul_inv_cancel x

/-- Canonical Cartesian `HopfObj G` structure in `Type u` induced by `[Group G]`. -/
@[expose, instance_reducible]
noncomputable def groupHopfObj (G : Type u) [Group G] : HopfObj G :=
  let _ : GrpObj G := groupGrpObj G
  GrpObj.cartesianHopfObj G

/-- Left `H`-module object structure on `A` in `Type u` induced by a group action by
automorphisms `φ : H →* MulAut A`. -/
@[expose, instance_reducible]
def mulAutModObj {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    let _ : MonObj H := (groupGrpObj H).toMonObj
    ModObj H A :=
  let _ : MonObj H := (groupGrpObj H).toMonObj
  { smul := ↾fun (p : H × A) ↦ φ p.1 p.2
    one_smul := by
      ext ⟨⟨⟩, a⟩
      change φ 1 a = a
      rw [map_one, MulAut.one_apply]
    mul_smul := by
      ext ⟨⟨h₁, h₂⟩, a⟩
      change φ (h₁ * h₂) a = φ h₁ (φ h₂ a)
      rw [map_mul, MulAut.mul_apply] }

/-- Pointwise action formula for `CategoryTheory.mulAutModObj φ`. -/
lemma mulAutModObj_smul_apply {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A)
    (p : H × A) :
    (mulAutModObj φ).smul p = φ p.1 p.2 := rfl

/-- For groups `A, H` in `Type u` and `φ : H →* MulAut A`, `A` is a left `H`-module algebra
with respect to `mulAutModObj φ`. -/
theorem isLeftModAlgebra_mulAutModObj {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    let _ : HopfObj H := groupHopfObj H
    let _ : HopfObj A := groupHopfObj A
    let _ : ModObj H A := mulAutModObj φ
    IsLeftModAlgebra H A := by
  let _ : HopfObj H := groupHopfObj H
  let _ : HopfObj A := groupHopfObj A
  let _ : ModObj H A := mulAutModObj φ
  refine ⟨?_, ?_⟩
  · ext ⟨h, ⟨⟩⟩
    exact map_one (φ h)
  · ext ⟨h, ⟨a₁, a₂⟩⟩
    exact map_mul (φ h) a₁ a₂

/-- For groups `A, H` in `Type u` and `φ : H →* MulAut A`, `A` is a left `H`-module coalgebra
with respect to `mulAutModObj φ`. -/
theorem isLeftModCoalgebra_mulAutModObj {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    let _ : HopfObj H := groupHopfObj H
    let _ : HopfObj A := groupHopfObj A
    let _ : ModObj H A := mulAutModObj φ
    IsLeftModCoalgebra H A := by
  let _ : HopfObj H := groupHopfObj H
  let _ : HopfObj A := groupHopfObj A
  let _ : ModObj H A := mulAutModObj φ
  rw [isLeftModCoalgebra_iff_isComonHom]
  refine ⟨toUnit_unique _ _, ?_⟩
  ext p <;> rfl

/-- For groups `A, H` in `Type u` and `φ : H →* MulAut A`, the action of `mulAutModObj φ` belongs
to the cocommutativity class of `H` because every Cartesian comonoid in `Type u` is
cocommutative. -/
theorem isInCocommClass_mulAutModObj {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    let _ : HopfObj H := groupHopfObj H
    let _ : ModObj H A := mulAutModObj φ
    IsInCocommClass γ[H, A] := by
  let _ : HopfObj H := groupHopfObj H
  let _ : ModObj H A := mulAutModObj φ
  have _ : IsCommComonObj H := ⟨by ext h <;> rfl⟩
  exact isInCocommClass_of_isCommComonObj γ[H, A]

/-- The bundled smash product Hopf object in `Hopf (Type u)` associated to a group action
`φ : H →* MulAut A`. -/
@[expose]
noncomputable def smashTypesHopf {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    Hopf (Type u) :=
  let _ : HopfObj H := groupHopfObj H
  let _ : HopfObj A := groupHopfObj A
  let _ : ModObj H A := mulAutModObj φ
  have _ : IsLeftModAlgebra H A := isLeftModAlgebra_mulAutModObj φ
  have _ : IsLeftModCoalgebra H A := isLeftModCoalgebra_mulAutModObj φ
  have _ : IsInCocommClass γ[H, A] := isInCocommClass_mulAutModObj φ
  smashHopf H A

/-- The bundled group in `GrpCat.{u}` extracted from `CategoryTheory.smashTypesHopf φ` via the
Cartesian equivalence `Hopf (Type u) ≌ Grp (Type u) ≌ GrpCat.{u}`. -/
@[expose]
noncomputable def smashTypesGrpCat {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    GrpCat.{u} :=
  (Hopf.toGrp (Type u) ⋙ GrpTypeEquivalenceGrp.functor).obj (smashTypesHopf φ)

/-- Multiplication in `CategoryTheory.smashTypesGrpCat φ` agrees with semidirect product
multiplication `(a₁, h₁) * (a₂, h₂) = (a₁ * φ h₁ a₂, h₁ * h₂)`. -/
lemma smashTypesGrpCat_mul {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A)
    (p q : smashTypesGrpCat φ) :
    p * q = (p.1 * φ p.2 q.1, p.2 * q.2) := by
  let _ : HopfObj H := groupHopfObj H
  let _ : HopfObj A := groupHopfObj A
  let _ : ModObj H A := mulAutModObj φ
  have _ : IsLeftModAlgebra H A := isLeftModAlgebra_mulAutModObj φ
  change ((smashMonObj H A).mul : (A ⊗ H) ⊗ (A ⊗ H) ⟶ A ⊗ H) (p, q) =
    (p.1 * φ p.2 q.1, p.2 * q.2)
  rw [smashMonObj_mul, smashDistLaw_def]
  rfl

/-- Multiplicative isomorphism between the Cartesian smash product group
`CategoryTheory.smashTypesGrpCat φ` in `Type u` and the group-theoretic semidirect product
`A ⋊[φ] H`. -/
@[expose]
noncomputable def smashTypesMulEquiv {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A) :
    smashTypesGrpCat φ ≃* A ⋊[φ] H where
  toFun p := ⟨(p : A × H).1, (p : A × H).2⟩
  invFun x := ((x.left, x.right) : A × H)
  left_inv p := Prod.ext rfl rfl
  right_inv x := SemidirectProduct.ext rfl rfl
  map_mul' p q := by
    have hm := smashTypesGrpCat_mul φ p q
    exact SemidirectProduct.ext (congrArg (fun r : A × H ↦ r.1) hm)
      (congrArg (fun r : A × H ↦ r.2) hm)

/-- Evaluating `CategoryTheory.smashTypesMulEquiv φ` on a pair `(a, h)`. -/
@[simp]
lemma smashTypesMulEquiv_apply {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A)
    (p : smashTypesGrpCat φ) :
    smashTypesMulEquiv φ p = ⟨(p : A × H).1, (p : A × H).2⟩ := rfl

/-- Evaluating the inverse of `CategoryTheory.smashTypesMulEquiv φ` on `x : A ⋊[φ] H`. -/
@[simp]
lemma smashTypesMulEquiv_symm_apply {A H : Type u} [Group A] [Group H] (φ : H →* MulAut A)
    (x : A ⋊[φ] H) :
    ((smashTypesMulEquiv φ).symm x : A × H) = (x.left, x.right) := rfl

end SemidirectProduct

section NonVacuity

private theorem noncomm_smashTypes_witness :
    ∃ p q : smashTypesGrpCat (MulAut.conj (G := Equiv.Perm (Fin 3))), p * q ≠ q * p := by
  let e := smashTypesMulEquiv (MulAut.conj (G := Equiv.Perm (Fin 3)))
  let x : Equiv.Perm (Fin 3) ⋊[MulAut.conj] Equiv.Perm (Fin 3) := ⟨Equiv.swap 0 1, 1⟩
  let y : Equiv.Perm (Fin 3) ⋊[MulAut.conj] Equiv.Perm (Fin 3) := ⟨1, Equiv.swap 1 2⟩
  refine ⟨e.symm x, e.symm y, fun h ↦ ?_⟩
  have h1 : (e (e.symm x * e.symm y)).left 0 = (e (e.symm y * e.symm x)).left 0 :=
    congrArg (fun z ↦ (e z).left 0) h
  rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, SemidirectProduct.mul_left,
    SemidirectProduct.mul_left] at h1
  dsimp only [x, y] at h1
  rw [MulAut.conj_apply, MulAut.conj_apply] at h1
  revert h1
  decide

end NonVacuity

end CategoryTheory
