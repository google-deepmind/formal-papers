module

public import PaperLib.CategoryTheory.Monoidal.Hopf.ModuleAlgebra

/-!
# Smash Product Distributive Laws and Smash Product Monoid Objects

This module develops smash distributive laws and smash product monoid objects in braided monoidal
categories:

1. **Distributive law (`CategoryTheory.smashDistLawOf`, `CategoryTheory.smashDistLaw`)**: the
   twist morphism `B ⊗ A ⟶ A ⊗ B` associated to an action `φ : B ⊗ A ⟶ A`, and its four
   distributive-law compatibilities (`smashDistLaw_one_left`, `smashDistLaw_one_right`,
   `smashDistLaw_mul_right`, `smashDistLaw_mul_left`) for a left `B`-module algebra `A`.
2. **Smash product monoid (`CategoryTheory.smashMonObj`, `CategoryTheory.smashMon`)**: the
   internal monoid structure on `A ⊗ B` in any braided monoidal category for a bimonoid `B` and
   left `B`-module algebra `A`.

## Main declarations

* `CategoryTheory.smashDistLawOf`, `CategoryTheory.smashDistLawOf_def`,
  `CategoryTheory.smashDistLaw`, `CategoryTheory.smashDistLaw_def`,
  `CategoryTheory.smashDistLaw_one_left`, `CategoryTheory.smashDistLaw_one_right`,
  `CategoryTheory.smashDistLaw_mul_right`, `CategoryTheory.smashDistLaw_mul_left`.
* `CategoryTheory.smashMonObj`, `CategoryTheory.smashMonObj_one`,
  `CategoryTheory.smashMonObj_mul`, `CategoryTheory.smashMon`, `CategoryTheory.smashMon_X`,
  `CategoryTheory.smashMon_one`, `CategoryTheory.smashMon_mul`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj
open scoped ModObj MonoidalLeftAction

/-! ### 1. Distributive Law for a Left Module Algebra -/

section SmashDistLaw

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- The distributive (smash twist) morphism `B ⊗ A ⟶ A ⊗ B` induced by a comonoid `B` and a
morphism `φ : B ⊗ A ⟶ A`, given in Sweedler notation by `b ⊗ a ↦ φ(b_{(1)} ⊗ a) ⊗ b_{(2)}`. -/
def smashDistLawOf (B A : C) [ComonObj B] (φ : B ⊗ A ⟶ A) : B ⊗ A ⟶ A ⊗ B :=
  (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv ≫ (φ ▷ B)

/-- Definitional unfolding of `CategoryTheory.smashDistLawOf`. -/
lemma smashDistLawOf_def (B A : C) [ComonObj B] (φ : B ⊗ A ⟶ A) :
    smashDistLawOf B A φ =
      (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv ≫ (φ ▷ B) := rfl

/-- The smash distributive law `smashDistLaw B A : B ⊗ A ⟶ A ⊗ B` associated to a left
`B`-module `A`. -/
abbrev smashDistLaw (B A : C) [BimonObj B] [ModObj B A] : B ⊗ A ⟶ A ⊗ B :=
  smashDistLawOf B A γ[B, A]

/-- Definitional unfolding of `CategoryTheory.smashDistLaw`. -/
lemma smashDistLaw_def (B A : C) [BimonObj B] [ModObj B A] :
    smashDistLaw B A =
      (Δ[B] ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv ≫ (γ[B, A] ▷ B) :=
  rfl

/-- Left unit law for the smash distributive law: `(η[B] ▷ A) ≫ smashDistLaw B A` moves `η[B]`
past `A` via `(λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ η[B])`. -/
@[reassoc]
theorem smashDistLaw_one_left (B A : C) [BimonObj B] [ModObj B A] :
    (η[B] ▷ A) ≫ smashDistLaw B A = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ η[B]) := by
  rw [smashDistLaw_def, ← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc]
  have h1 :
      ((η[B] ⊗ₘ η[B]) ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv =
        (α_ (𝟙_ C) (𝟙_ C) A).hom ≫ (𝟙_ C ◁ (β_ (𝟙_ C) A).hom) ≫ (α_ (𝟙_ C) A (𝟙_ C)).inv ≫
          ((η[B] ▷ A) ⊗ₘ η[B]) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BraidedCategory.braiding_naturality_left, ← Category.id_comp η[B],
      ← tensorHom_comp_tensorHom_assoc, Category.id_comp, ← id_tensorHom A η[B],
      associator_inv_naturality, tensorHom_id, id_tensorHom]
  rw [reassoc_of% h1, ← tensorHom_id γ[B, A] B, tensorHom_comp_tensorHom, Category.comp_id,
    ModObj.one_smul_self, tensorHom_def (λ_ A).hom η[B]]
  simp only [braiding_tensorUnit_left]
  monoidal

/-- Right unit law for the smash distributive law in a left `B`-module algebra `A`:
`(B ◁ η[A]) ≫ smashDistLaw B A = (ρ_ B).hom ≫ (λ_ B).inv ≫ (η[A] ▷ B)`. -/
@[reassoc]
theorem smashDistLaw_one_right (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    (B ◁ η[A]) ≫ smashDistLaw B A = (ρ_ B).hom ≫ (λ_ B).inv ≫ (η[A] ▷ B) := by
  rw [smashDistLaw_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, IsLeftModAlgebra.smul_one,
    braiding_tensorUnit_right, comp_whiskerRight, comp_whiskerRight]
  have h1 :
      (α_ B B (𝟙_ C)).hom ≫ (B ◁ ((ρ_ B).hom ≫ (λ_ B).inv)) ≫ (α_ B (𝟙_ C) B).inv ≫
          ((ρ_ B).hom ▷ B) =
        (ρ_ (B ⊗ B)).hom := by monoidal
  slice_lhs 2 5 => rw [h1]
  simp only [Category.assoc]
  rw [rightUnitor_naturality_assoc, ComonObj.counit_comul_assoc]

private lemma smashDistLaw_mul_right_coh (B A : C) :
    ((α_ B B B).inv ▷ (A ⊗ A)) ≫ (α_ (B ⊗ B) B (A ⊗ A)).hom ≫
        ((B ⊗ B) ◁ (β_ B (A ⊗ A)).hom) ≫ (α_ (B ⊗ B) (A ⊗ A) B).inv ≫
        (tensorμ B B A A ▷ B) =
      (α_ (B ⊗ (B ⊗ B)) A A).inv ≫ ((α_ B (B ⊗ B) A).hom ▷ A) ≫
        ((B ◁ (β_ (B ⊗ B) A).hom) ▷ A) ≫ ((α_ B A (B ⊗ B)).inv ▷ A) ≫
        (α_ (B ⊗ A) (B ⊗ B) A).hom ≫ ((B ⊗ A) ◁ (α_ B B A).hom) ≫
        ((B ⊗ A) ◁ (B ◁ (β_ B A).hom)) ≫ ((B ⊗ A) ◁ (α_ B A B).inv) ≫
        (α_ (B ⊗ A) (B ⊗ A) B).inv := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hex :
      ((B ⊗ (B ⊗ A)) ◁ (β_ B A).hom) ≫ (α_ B (B ⊗ A) (A ⊗ B)).hom ≫
          (B ◁ ((β_ B A).hom ▷ (A ⊗ B))) =
        (α_ B (B ⊗ A) (B ⊗ A)).hom ≫ (B ◁ ((β_ B A).hom ▷ (B ⊗ A))) ≫
          (α_ B (A ⊗ B) (B ⊗ A)).inv ≫ ((B ⊗ (A ⊗ B)) ◁ (β_ B A).hom) ≫
          (α_ B (A ⊗ B) (A ⊗ B)).hom := by
    calc
      _ = 𝟙 _ ⊗≫
          (((B ⊗ (B ⊗ A)) ◁ (β_ B A).hom) ≫ ((B ◁ (β_ B A).hom) ▷ (A ⊗ B))) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫
          (((B ◁ (β_ B A).hom) ▷ (B ⊗ A)) ≫ ((B ⊗ (A ⊗ B)) ◁ (β_ B A).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
      _ = _ := by monoidal
  calc
    _ = 𝟙 _ ⊗≫
        (B ◁ (B ◁ ((β_ B A).hom ▷ A))) ⊗≫
        (((B ⊗ (B ⊗ A)) ◁ (β_ B A).hom) ≫ (α_ B (B ⊗ A) (A ⊗ B)).hom ≫
          (B ◁ ((β_ B A).hom ▷ (A ⊗ B)))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫
        (B ◁ (B ◁ ((β_ B A).hom ▷ A))) ⊗≫
        ((α_ B (B ⊗ A) (B ⊗ A)).hom ≫ (B ◁ ((β_ B A).hom ▷ (B ⊗ A))) ≫
          (α_ B (A ⊗ B) (B ⊗ A)).inv ≫ ((B ⊗ (A ⊗ B)) ◁ (β_ B A).hom) ≫
          (α_ B (A ⊗ B) (A ⊗ B)).hom) ⊗≫ 𝟙 _ := by
      rw [hex]
    _ = _ := by monoidal

/-- Right multiplication compatibility for the smash distributive law in a left `B`-module algebra
`A`. -/
@[reassoc]
theorem smashDistLaw_mul_right (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    (B ◁ μ[A]) ≫ smashDistLaw B A =
      (α_ B A A).inv ≫ (smashDistLaw B A ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ smashDistLaw B A) ≫
        (α_ A A B).inv ≫ (μ[A] ▷ B) := by
  have hL :
      (B ◁ μ[A]) ≫ smashDistLaw B A =
        ((Δ[B] ≫ (B ◁ Δ[B])) ▷ (A ⊗ A)) ≫ ((α_ B B B).inv ▷ (A ⊗ A)) ≫
          (α_ (B ⊗ B) B (A ⊗ A)).hom ≫ ((B ⊗ B) ◁ (β_ B (A ⊗ A)).hom) ≫
          (α_ (B ⊗ B) (A ⊗ A) B).inv ≫ (tensorμ B B A A ▷ B) ≫
          ((γ[B, A] ⊗ₘ γ[B, A]) ▷ B) ≫ (μ[A] ▷ B) := by
    rw [smashDistLaw_def, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, IsLeftModAlgebra.smul_mul]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, ComonObj.comul_assoc_flip]
    simp only [comp_whiskerRight, Category.assoc]
  have hR :
      (α_ B A A).inv ≫ (smashDistLaw B A ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ smashDistLaw B A) ≫
          (α_ A A B).inv ≫ (μ[A] ▷ B) =
        ((Δ[B] ≫ (B ◁ Δ[B])) ▷ (A ⊗ A)) ≫ (α_ (B ⊗ (B ⊗ B)) A A).inv ≫
          ((α_ B (B ⊗ B) A).hom ▷ A) ≫ ((B ◁ (β_ (B ⊗ B) A).hom) ▷ A) ≫
          ((α_ B A (B ⊗ B)).inv ▷ A) ≫ (α_ (B ⊗ A) (B ⊗ B) A).hom ≫
          ((B ⊗ A) ◁ (α_ B B A).hom) ≫ ((B ⊗ A) ◁ (B ◁ (β_ B A).hom)) ≫
          ((B ⊗ A) ◁ (α_ B A B).inv) ≫ (α_ (B ⊗ A) (B ⊗ A) B).inv ≫
          ((γ[B, A] ⊗ₘ γ[B, A]) ▷ B) ≫ (μ[A] ▷ B) := by
    nth_rw 1 [smashDistLaw_def]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    nth_rw 1 [smashDistLaw_def]
    simp only [whiskerLeft_comp, Category.assoc]
    have hγtail :
        ((B ⊗ A) ◁ (γ[B, A] ▷ B)) ≫ (γ[B, A] ▷ (A ⊗ B)) ≫ (α_ A A B).inv =
          (α_ (B ⊗ A) (B ⊗ A) B).inv ≫ ((γ[B, A] ⊗ₘ γ[B, A]) ▷ B) := by
      rw [associator_inv_naturality_left]
      simp only [selfLeftAction_actionObj]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← tensorHom_def']
    simp only [selfLeftAction_actionObj]
    rw [reassoc_of% hγtail]
    have hΔpull :
        ((α_ B B A).hom ▷ A) ≫ ((B ◁ (β_ B A).hom) ▷ A) ≫ ((α_ B A B).inv ▷ A) ≫
            (α_ (B ⊗ A) B A).hom ≫ ((B ⊗ A) ◁ (Δ[B] ▷ A)) =
          ((B ◁ Δ[B]) ▷ A ▷ A) ≫ (α_ B (B ⊗ B) A).hom ▷ A ≫
            (B ◁ (β_ (B ⊗ B) A).hom) ▷ A ≫ (α_ B A (B ⊗ B)).inv ▷ A ≫
            (α_ (B ⊗ A) (B ⊗ B) A).hom := by
      rw [← associator_naturality_middle, ← Category.assoc _ (((B ⊗ A) ◁ Δ[B]) ▷ A)]
      have h1 :
          ((α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv) ≫ ((B ⊗ A) ◁ Δ[B]) =
            ((B ◁ Δ[B]) ▷ A) ≫ (α_ B (B ⊗ B) A).hom ≫ (B ◁ (β_ (B ⊗ B) A).hom) ≫
              (α_ B A (B ⊗ B)).inv := by
        rw [Category.assoc, Category.assoc, ← associator_inv_naturality_right,
          ← whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_left,
          whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc]
      have h1' := congrArg (· ▷ A) h1
      simp only [comp_whiskerRight, Category.assoc] at h1'
      simp only [Category.assoc]
      rw [reassoc_of% h1']
    rw [reassoc_of% hΔpull, ← comp_whiskerRight_assoc (Δ[B] ▷ A) ((B ◁ Δ[B]) ▷ A),
      ← comp_whiskerRight Δ[B] (B ◁ Δ[B]), ← associator_inv_naturality_left_assoc,
      comp_whiskerRight_assoc]
  rw [hL, hR, reassoc_of% (smashDistLaw_mul_right_coh B A)]

private lemma smashDistLaw_mul_left_coh (B A : C) :
    (tensorμ B B B B ▷ A) ≫ (α_ (B ⊗ B) (B ⊗ B) A).hom ≫ ((B ⊗ B) ◁ (β_ (B ⊗ B) A).hom) ≫
        (α_ (B ⊗ B) A (B ⊗ B)).inv ≫ ((α_ B B A).hom ▷ (B ⊗ B)) =
      (α_ (B ⊗ B) (B ⊗ B) A).hom ≫ ((B ⊗ B) ◁ (α_ B B A).hom) ≫
        ((B ⊗ B) ◁ (B ◁ (β_ B A).hom)) ≫ ((B ⊗ B) ◁ (α_ B A B).inv) ≫
        (α_ (B ⊗ B) (B ⊗ A) B).inv ≫ ((α_ B B (B ⊗ A)).hom ▷ B) ≫
        ((B ◁ (β_ B (B ⊗ A)).hom) ▷ B) ≫ ((α_ B (B ⊗ A) B).inv ▷ B) ≫
        (α_ (B ⊗ (B ⊗ A)) B B).hom := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hex :
      ((B ◁ (β_ B B).hom) ▷ (B ⊗ A)) ≫ ((B ⊗ (B ⊗ B)) ◁ (β_ B A).hom) =
        ((B ⊗ (B ⊗ B)) ◁ (β_ B A).hom) ≫ ((B ◁ (β_ B B).hom) ▷ (A ⊗ B)) := by
    rw [whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫
        (((B ◁ (β_ B B).hom) ▷ (B ⊗ A)) ≫ ((B ⊗ (B ⊗ B)) ◁ (β_ B A).hom)) ⊗≫
        (B ◁ (B ◁ ((β_ B A).hom ▷ B))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫
        (((B ⊗ (B ⊗ B)) ◁ (β_ B A).hom) ≫ ((B ◁ (β_ B B).hom) ▷ (A ⊗ B))) ⊗≫
        (B ◁ (B ◁ ((β_ B A).hom ▷ B))) ⊗≫ 𝟙 _ := by
      rw [hex]
    _ = _ := by monoidal

/-- Left multiplication compatibility for the smash distributive law:
`(μ[B] ▷ A) ≫ smashDistLaw B A` distributes across `B ⊗ B`. -/
@[reassoc]
theorem smashDistLaw_mul_left (B A : C) [BimonObj B] [ModObj B A] :
    (μ[B] ▷ A) ≫ smashDistLaw B A =
      (α_ B B A).hom ≫ (B ◁ smashDistLaw B A) ≫ (α_ B A B).inv ≫ (smashDistLaw B A ▷ B) ≫
        (α_ A B B).hom ≫ (A ◁ μ[B]) := by
  have hL :
      (μ[B] ▷ A) ≫ smashDistLaw B A =
        ((Δ[B] ⊗ₘ Δ[B]) ▷ A) ≫ (tensorμ B B B B ▷ A) ≫ (α_ (B ⊗ B) (B ⊗ B) A).hom ≫
          ((B ⊗ B) ◁ (β_ (B ⊗ B) A).hom) ≫ (α_ (B ⊗ B) A (B ⊗ B)).inv ≫
          ((α_ B B A).hom ▷ (B ⊗ B)) ≫ ((B ◁ γ[B, A]) ▷ (B ⊗ B)) ≫
          (γ[B, A] ▷ (B ⊗ B)) ≫ (A ◁ μ[B]) := by
    rw [smashDistLaw_def, ← comp_whiskerRight_assoc, BimonObj.mul_comul, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc]
    have hpush :
        ((μ[B] ⊗ₘ μ[B]) ▷ A) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv ≫
            (γ[B, A] ▷ B) =
          (α_ (B ⊗ B) (B ⊗ B) A).hom ≫ ((B ⊗ B) ◁ (β_ (B ⊗ B) A).hom) ≫
            (α_ (B ⊗ B) A (B ⊗ B)).inv ≫ ((α_ B B A).hom ▷ (B ⊗ B)) ≫
            ((B ◁ γ[B, A]) ▷ (B ⊗ B)) ≫ (γ[B, A] ▷ (B ⊗ B)) ≫ (A ◁ μ[B]) := by
      rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id,
        BraidedCategory.braiding_naturality_left, ← Category.id_comp μ[B],
        ← tensorHom_comp_tensorHom_assoc, Category.id_comp, ← id_tensorHom A μ[B],
        associator_inv_naturality_assoc, tensorHom_id, ← tensorHom_id γ[B, A] B,
        tensorHom_comp_tensorHom, Category.comp_id, ModObj.mul_smul_self,
        tensorHom_def ((α_ B B A).hom ≫ (B ◁ γ[B, A]) ≫ γ[B, A]) μ[B], id_tensorHom]
      simp only [comp_whiskerRight, Category.assoc, id_tensorHom]
    rw [hpush]
  have hR :
      (α_ B B A).hom ≫ (B ◁ smashDistLaw B A) ≫ (α_ B A B).inv ≫ (smashDistLaw B A ▷ B) ≫
          (α_ A B B).hom ≫ (A ◁ μ[B]) =
        ((Δ[B] ⊗ₘ Δ[B]) ▷ A) ≫ (α_ (B ⊗ B) (B ⊗ B) A).hom ≫ ((B ⊗ B) ◁ (α_ B B A).hom) ≫
          ((B ⊗ B) ◁ (B ◁ (β_ B A).hom)) ≫ ((B ⊗ B) ◁ (α_ B A B).inv) ≫
          (α_ (B ⊗ B) (B ⊗ A) B).inv ≫ ((α_ B B (B ⊗ A)).hom ▷ B) ≫
          ((B ◁ (β_ B (B ⊗ A)).hom) ▷ B) ≫ ((α_ B (B ⊗ A) B).inv ▷ B) ≫
          (α_ (B ⊗ (B ⊗ A)) B B).hom ≫ ((B ◁ γ[B, A]) ▷ (B ⊗ B)) ≫
          (γ[B, A] ▷ (B ⊗ B)) ≫ (A ◁ μ[B]) := by
    nth_rw 2 [smashDistLaw_def]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc]
    slice_lhs 2 3 =>
      rw [whisker_exchange]
    rw [smashDistLaw_def]
    simp only [whiskerLeft_comp, Category.assoc]
    have hΔpull :
        (α_ B B A).hom ≫ (Δ[B] ▷ (B ⊗ A)) ≫ ((B ⊗ B) ◁ (Δ[B] ▷ A)) =
          ((Δ[B] ⊗ₘ Δ[B]) ▷ A) ≫ (α_ (B ⊗ B) (B ⊗ B) A).hom := by
      rw [← associator_naturality_left_assoc, ← associator_naturality_middle,
        ← comp_whiskerRight_assoc, ← tensorHom_def]
    rw [reassoc_of% hΔpull]
    have hγpush :
        ((B ⊗ B) ◁ (γ[B, A] ▷ B)) ≫ (α_ (B ⊗ B) A B).inv ≫ ((α_ B B A).hom ▷ B) ≫
            ((B ◁ (β_ B A).hom) ▷ B) ≫ ((α_ B A B).inv ▷ B) ≫ ((γ[B, A] ▷ B) ▷ B) ≫
            (α_ A B B).hom =
          (α_ (B ⊗ B) (B ⊗ A) B).inv ≫ ((α_ B B (B ⊗ A)).hom ▷ B) ≫
            ((B ◁ (β_ B (B ⊗ A)).hom) ▷ B) ≫ ((α_ B (B ⊗ A) B).inv ▷ B) ≫
            (α_ (B ⊗ (B ⊗ A)) B B).hom ≫ ((B ◁ γ[B, A]) ▷ (B ⊗ B)) ≫
            (γ[B, A] ▷ (B ⊗ B)) := by
      rw [associator_inv_naturality_middle_assoc]
      simp only [selfLeftAction_actionObj]
      have h1 :
          (((B ⊗ B) ◁ γ[B, A]) ≫ (α_ B B A).hom ≫ (B ◁ (β_ B A).hom) ≫ (α_ B A B).inv) =
            (α_ B B (B ⊗ A)).hom ≫ (B ◁ (β_ B (B ⊗ A)).hom) ≫ (α_ B (B ⊗ A) B).inv ≫
              ((B ◁ γ[B, A]) ▷ B) := by
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc]
        simp only [selfLeftAction_actionObj]
        rw [← associator_inv_naturality_middle]
      have h1' := congrArg (· ▷ B) h1
      simp only [comp_whiskerRight] at h1'
      rw [reassoc_of% h1', ← comp_whiskerRight_assoc ((B ◁ γ[B, A]) ▷ B) (γ[B, A] ▷ B),
        ← comp_whiskerRight (B ◁ γ[B, A]) γ[B, A] B, associator_naturality_left,
        comp_whiskerRight]
      rfl
    rw [reassoc_of% hγpush]
  rw [hL, hR, reassoc_of% (smashDistLaw_mul_left_coh B A)]

end SmashDistLaw

/-! ### 2. Smash Product Monoid Object -/

section SmashMon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

private lemma smashMonObj_one_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A] :
    (((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ (A ⊗ B)) ≫
        ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
          (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
      (λ_ (A ⊗ B)).hom := by
  rw [comp_whiskerRight_assoc, tensorHom_def η[A] η[B], comp_whiskerRight_assoc]
  have h1 :
      ((A ◁ η[B]) ▷ (A ⊗ B)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
        (α_ A (𝟙_ C) (A ⊗ B)).hom ≫ (A ◁ (α_ (𝟙_ C) A B).inv) ≫
          (A ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B)) ≫ (A ◁ (α_ A (𝟙_ C) B).hom) ≫
          (α_ A A (𝟙_ C ⊗ B)).inv ≫ (μ[A] ⊗ₘ (λ_ B).hom) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      associator_inv_naturality_left, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((η[B] ▷ A) ▷ B), ← comp_whiskerRight,
      smashDistLaw_one_left, comp_whiskerRight, comp_whiskerRight,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← whiskerLeft_comp_assoc A ((A ◁ η[B]) ▷ B), associator_naturality_middle,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      ← id_tensorHom (A ⊗ A) (η[B] ▷ B), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.one_mul, ← whiskerLeft_comp_assoc A ((λ_ A).hom ▷ B), ← comp_whiskerRight]
  rw [h1]
  have h2 :
      ((η[A] ▷ 𝟙_ C) ▷ (A ⊗ B)) ≫ (α_ A (𝟙_ C) (A ⊗ B)).hom ≫
          (A ◁ (α_ (𝟙_ C) A B).inv) ≫ (A ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B)) ≫
          (A ◁ (α_ A (𝟙_ C) B).hom) ≫ (α_ A A (𝟙_ C ⊗ B)).inv ≫ (μ[A] ⊗ₘ (λ_ B).hom) =
        (α_ (𝟙_ C) (𝟙_ C) (A ⊗ B)).hom ≫ (𝟙_ C ◁ (α_ (𝟙_ C) A B).inv) ≫
          (𝟙_ C ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B)) ≫ (𝟙_ C ◁ (α_ A (𝟙_ C) B).hom) ≫
          (α_ (𝟙_ C) A (𝟙_ C ⊗ B)).inv ≫ ((λ_ A).hom ⊗ₘ (λ_ B).hom) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← tensorHom_id (η[A] ▷ A) (𝟙_ C ⊗ B),
      tensorHom_comp_tensorHom, Category.id_comp, MonObj.one_mul]
  rw [h2]
  monoidal

private lemma smashMonObj_mul_one (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    ((A ⊗ B) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]))) ≫
        ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
          (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
      (ρ_ (A ⊗ B)).hom := by
  rw [whiskerLeft_comp_assoc, tensorHom_def η[A] η[B], whiskerLeft_comp_assoc]
  have h1 :
      ((A ⊗ B) ◁ (A ◁ η[B])) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
        (α_ A B (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B A (𝟙_ C)).inv) ≫
          (A ◁ (smashDistLaw B A ▷ 𝟙_ C)) ≫ (A ◁ (α_ A B (𝟙_ C)).hom) ≫
          (α_ A A (B ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ B).hom) := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      associator_inv_naturality_right, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((B ⊗ A) ◁ η[B]) (smashDistLaw B A ▷ B),
      whisker_exchange, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((A ⊗ B) ◁ η[B]), associator_naturality_right,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      ← id_tensorHom (A ⊗ A) (B ◁ η[B]), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.mul_one]
  rw [h1]
  have h2 :
      ((A ⊗ B) ◁ (η[A] ▷ 𝟙_ C)) ≫ (α_ A B (A ⊗ 𝟙_ C)).hom ≫
          (A ◁ (α_ B A (𝟙_ C)).inv) ≫ (A ◁ (smashDistLaw B A ▷ 𝟙_ C)) ≫
          (A ◁ (α_ A B (𝟙_ C)).hom) ≫ (α_ A A (B ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ B).hom) =
        (α_ A B (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B (𝟙_ C) (𝟙_ C)).inv) ≫
          (A ◁ (((ρ_ B).hom ≫ (λ_ B).inv) ▷ 𝟙_ C)) ≫ (A ◁ (α_ (𝟙_ C) B (𝟙_ C)).hom) ≫
          (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).inv ≫ ((ρ_ A).hom ⊗ₘ (ρ_ B).hom) := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      associator_inv_naturality_middle, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((B ◁ η[A]) ▷ 𝟙_ C), ← comp_whiskerRight,
      smashDistLaw_one_right, comp_whiskerRight, comp_whiskerRight,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← whiskerLeft_comp_assoc A ((η[A] ▷ B) ▷ 𝟙_ C), associator_naturality_left,
      whiskerLeft_comp_assoc]
    have hmid :
        (A ◁ (η[A] ▷ (B ⊗ 𝟙_ C))) ≫ (α_ A A (B ⊗ 𝟙_ C)).inv ≫ (μ[A] ⊗ₘ (ρ_ B).hom) =
          (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).inv ≫ ((ρ_ A).hom ⊗ₘ (ρ_ B).hom) := by
      rw [associator_inv_naturality_middle_assoc, ← tensorHom_id (A ◁ η[A]) (B ⊗ 𝟙_ C),
        tensorHom_comp_tensorHom, Category.id_comp, MonObj.mul_one]
    rw [hmid, ← whiskerLeft_comp_assoc A ((ρ_ B).hom ▷ 𝟙_ C), ← comp_whiskerRight]
  rw [h2]
  monoidal

private lemma smashMonObj_assoc_coh (B A : C) [BimonObj B] [ModObj B A] :
    ((α_ A B (A ⊗ B)).hom ▷ (A ⊗ B)) ≫ ((A ◁ (α_ B A B).inv) ▷ (A ⊗ B)) ≫
        ((A ◁ (smashDistLaw B A ▷ B)) ▷ (A ⊗ B)) ≫ ((A ◁ (α_ A B B).hom) ▷ (A ⊗ B)) ≫
        ((α_ A A (B ⊗ B)).inv ▷ (A ⊗ B)) ≫ (α_ (A ⊗ A) (B ⊗ B) (A ⊗ B)).hom ≫
        ((A ⊗ A) ◁ (α_ (B ⊗ B) A B).inv) ≫ ((A ⊗ A) ◁ ((α_ B B A).hom ▷ B)) ≫
        ((A ⊗ A) ◁ ((B ◁ smashDistLaw B A) ▷ B)) ≫ ((A ⊗ A) ◁ ((α_ B A B).inv ▷ B)) ≫
        ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ≫ ((A ⊗ A) ◁ ((α_ A B B).hom ▷ B)) ≫
        ((A ⊗ A) ◁ (α_ A (B ⊗ B) B).hom) ≫
        (α_ (A ⊗ A) A ((B ⊗ B) ⊗ B)).inv =
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ ((A ⊗ B) ◁ (α_ A B (A ⊗ B)).hom) ≫
        ((A ⊗ B) ◁ (A ◁ (α_ B A B).inv)) ≫ ((A ⊗ B) ◁ (A ◁ (smashDistLaw B A ▷ B))) ≫
        ((A ⊗ B) ◁ (A ◁ (α_ A B B).hom)) ≫ ((A ⊗ B) ◁ (α_ A A (B ⊗ B)).inv) ≫
        (α_ A B ((A ⊗ A) ⊗ (B ⊗ B))).hom ≫ (A ◁ (α_ B (A ⊗ A) (B ⊗ B)).inv) ≫
        (A ◁ ((α_ B A A).inv ▷ (B ⊗ B))) ≫ (A ◁ ((smashDistLaw B A ▷ A) ▷ (B ⊗ B))) ≫
        (A ◁ ((α_ A B A).hom ▷ (B ⊗ B))) ≫ (A ◁ ((A ◁ smashDistLaw B A) ▷ (B ⊗ B))) ≫
        (A ◁ ((α_ A A B).inv ▷ (B ⊗ B))) ≫ (A ◁ (α_ (A ⊗ A) B (B ⊗ B)).hom) ≫
        (α_ A (A ⊗ A) (B ⊗ (B ⊗ B))).inv ≫ ((α_ A A A).inv ⊗ₘ (α_ B B B).inv) := by
  have hex :
      ((A ⊗ (B ⊗ A)) ◁ (smashDistLaw B A ▷ B)) ≫
          ((A ◁ smashDistLaw B A) ▷ ((A ⊗ B) ⊗ B)) =
        ((A ◁ smashDistLaw B A) ▷ ((B ⊗ A) ⊗ B)) ≫
          ((A ⊗ (A ⊗ B)) ◁ (smashDistLaw B A ▷ B)) := by
    rw [whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫
        ((A ◁ smashDistLaw B A) ▷ ((B ⊗ A) ⊗ B)) ⊗≫
        ((A ⊗ (A ⊗ B)) ◁ (smashDistLaw B A ▷ B)) ⊗≫
        ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫
        (((A ◁ smashDistLaw B A) ▷ ((B ⊗ A) ⊗ B)) ≫
          ((A ⊗ (A ⊗ B)) ◁ (smashDistLaw B A ▷ B))) ⊗≫
        ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫
        (((A ⊗ (B ⊗ A)) ◁ (smashDistLaw B A ▷ B)) ≫
          ((A ◁ smashDistLaw B A) ▷ ((A ⊗ B) ⊗ B))) ⊗≫
        ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ⊗≫ 𝟙 _ := by
      rw [← hex]
    _ = _ := by monoidal

private lemma smashMonObj_assoc (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    (((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
        (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) ▷ (A ⊗ B)) ≫
        ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
          (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫
        ((A ⊗ B) ◁ ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]))) ≫
        ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
          (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) := by
  have hL :
      (((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
          (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) ▷ (A ⊗ B)) ≫
          ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
            (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
        ((α_ A B (A ⊗ B)).hom ▷ (A ⊗ B)) ≫ ((A ◁ (α_ B A B).inv) ▷ (A ⊗ B)) ≫
          ((A ◁ (smashDistLaw B A ▷ B)) ▷ (A ⊗ B)) ≫ ((A ◁ (α_ A B B).hom) ▷ (A ⊗ B)) ≫
          ((α_ A A (B ⊗ B)).inv ▷ (A ⊗ B)) ≫ (α_ (A ⊗ A) (B ⊗ B) (A ⊗ B)).hom ≫
          ((A ⊗ A) ◁ (α_ (B ⊗ B) A B).inv) ≫ ((A ⊗ A) ◁ ((α_ B B A).hom ▷ B)) ≫
          ((A ⊗ A) ◁ ((B ◁ smashDistLaw B A) ▷ B)) ≫ ((A ⊗ A) ◁ ((α_ B A B).inv ▷ B)) ≫
          ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ≫ ((A ⊗ A) ◁ ((α_ A B B).hom ▷ B)) ≫
          ((A ⊗ A) ◁ (α_ A (B ⊗ B) B).hom) ≫
          (α_ (A ⊗ A) A ((B ⊗ B) ⊗ B)).inv ≫
          (((μ[A] ▷ A) ≫ μ[A]) ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) := by
    simp only [comp_whiskerRight, Category.assoc]
    nth_rw 1 [tensorHom_def μ[A] μ[B]]
    rw [comp_whiskerRight_assoc]
    have hμB :
        ((A ◁ μ[B]) ▷ (A ⊗ B)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
            (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
            (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
          (α_ A (B ⊗ B) (A ⊗ B)).hom ≫ (A ◁ (α_ (B ⊗ B) A B).inv) ≫
            (A ◁ ((α_ B B A).hom ▷ B)) ≫ (A ◁ ((B ◁ smashDistLaw B A) ▷ B)) ≫
            (A ◁ ((α_ B A B).inv ▷ B)) ≫ (A ◁ ((smashDistLaw B A ▷ B) ▷ B)) ≫
            (A ◁ ((α_ A B B).hom ▷ B)) ≫ (A ◁ (α_ A (B ⊗ B) B).hom) ≫
            (α_ A A ((B ⊗ B) ⊗ B)).inv ≫
            (μ[A] ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) := by
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        associator_inv_naturality_left, whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc A ((μ[B] ▷ A) ▷ B), ← comp_whiskerRight,
        smashDistLaw_mul_left, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_comp,
        whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc,
        ← whiskerLeft_comp_assoc A ((A ◁ μ[B]) ▷ B), associator_naturality_middle,
        whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
        ← id_tensorHom (A ⊗ A) (μ[B] ▷ B), tensorHom_comp_tensorHom, Category.id_comp]
    rw [hμB]
    have hμA :
        ((μ[A] ▷ (B ⊗ B)) ▷ (A ⊗ B)) ≫ (α_ A (B ⊗ B) (A ⊗ B)).hom ≫
            (A ◁ (α_ (B ⊗ B) A B).inv) ≫ (A ◁ ((α_ B B A).hom ▷ B)) ≫
            (A ◁ ((B ◁ smashDistLaw B A) ▷ B)) ≫ (A ◁ ((α_ B A B).inv ▷ B)) ≫
            (A ◁ ((smashDistLaw B A ▷ B) ▷ B)) ≫ (A ◁ ((α_ A B B).hom ▷ B)) ≫
            (A ◁ (α_ A (B ⊗ B) B).hom) ≫
            (α_ A A ((B ⊗ B) ⊗ B)).inv ≫ (μ[A] ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) =
          (α_ (A ⊗ A) (B ⊗ B) (A ⊗ B)).hom ≫ ((A ⊗ A) ◁ (α_ (B ⊗ B) A B).inv) ≫
            ((A ⊗ A) ◁ ((α_ B B A).hom ▷ B)) ≫
            ((A ⊗ A) ◁ ((B ◁ smashDistLaw B A) ▷ B)) ≫
            ((A ⊗ A) ◁ ((α_ B A B).inv ▷ B)) ≫
            ((A ⊗ A) ◁ ((smashDistLaw B A ▷ B) ▷ B)) ≫
            ((A ⊗ A) ◁ ((α_ A B B).hom ▷ B)) ≫
            ((A ⊗ A) ◁ (α_ A (B ⊗ B) B).hom) ≫
            (α_ (A ⊗ A) A ((B ⊗ B) ⊗ B)).inv ≫
            (((μ[A] ▷ A) ≫ μ[A]) ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc,
        ← tensorHom_id (μ[A] ▷ A) ((B ⊗ B) ⊗ B), tensorHom_comp_tensorHom, Category.id_comp]
    rw [hμA]
  have hR :
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫
          ((A ⊗ B) ◁ ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
            (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
            (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]))) ≫
          ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
            (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
        (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ ((A ⊗ B) ◁ (α_ A B (A ⊗ B)).hom) ≫
          ((A ⊗ B) ◁ (A ◁ (α_ B A B).inv)) ≫ ((A ⊗ B) ◁ (A ◁ (smashDistLaw B A ▷ B))) ≫
          ((A ⊗ B) ◁ (A ◁ (α_ A B B).hom)) ≫ ((A ⊗ B) ◁ (α_ A A (B ⊗ B)).inv) ≫
          (α_ A B ((A ⊗ A) ⊗ (B ⊗ B))).hom ≫ (A ◁ (α_ B (A ⊗ A) (B ⊗ B)).inv) ≫
          (A ◁ ((α_ B A A).inv ▷ (B ⊗ B))) ≫ (A ◁ ((smashDistLaw B A ▷ A) ▷ (B ⊗ B))) ≫
          (A ◁ ((α_ A B A).hom ▷ (B ⊗ B))) ≫ (A ◁ ((A ◁ smashDistLaw B A) ▷ (B ⊗ B))) ≫
          (A ◁ ((α_ A A B).inv ▷ (B ⊗ B))) ≫ (A ◁ (α_ (A ⊗ A) B (B ⊗ B)).hom) ≫
          (α_ A (A ⊗ A) (B ⊗ (B ⊗ B))).inv ≫ ((α_ A A A).inv ⊗ₘ (α_ B B B).inv) ≫
          (((μ[A] ▷ A) ≫ μ[A]) ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) := by
    simp only [whiskerLeft_comp, Category.assoc]
    nth_rw 1 [tensorHom_def μ[A] μ[B]]
    rw [whiskerLeft_comp_assoc]
    have hμB :
        ((A ⊗ B) ◁ (A ◁ μ[B])) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
            (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
            (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
          (α_ A B (A ⊗ (B ⊗ B))).hom ≫ (A ◁ (α_ B A (B ⊗ B)).inv) ≫
            (A ◁ (smashDistLaw B A ▷ (B ⊗ B))) ≫ (A ◁ (α_ A B (B ⊗ B)).hom) ≫
            (α_ A A (B ⊗ (B ⊗ B))).inv ≫ (μ[A] ⊗ₘ ((B ◁ μ[B]) ≫ μ[B])) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        associator_inv_naturality_right, whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc A ((B ⊗ A) ◁ μ[B]) (smashDistLaw B A ▷ B),
        whisker_exchange, whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc A ((A ⊗ B) ◁ μ[B]), associator_naturality_right,
        whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
        ← id_tensorHom (A ⊗ A) (B ◁ μ[B]), tensorHom_comp_tensorHom, Category.id_comp]
    rw [hμB]
    have hμA :
        ((A ⊗ B) ◁ (μ[A] ▷ (B ⊗ B))) ≫ (α_ A B (A ⊗ (B ⊗ B))).hom ≫
            (A ◁ (α_ B A (B ⊗ B)).inv) ≫ (A ◁ (smashDistLaw B A ▷ (B ⊗ B))) ≫
            (A ◁ (α_ A B (B ⊗ B)).hom) ≫ (α_ A A (B ⊗ (B ⊗ B))).inv ≫
            (μ[A] ⊗ₘ ((B ◁ μ[B]) ≫ μ[B])) =
          (α_ A B ((A ⊗ A) ⊗ (B ⊗ B))).hom ≫ (A ◁ (α_ B (A ⊗ A) (B ⊗ B)).inv) ≫
            (A ◁ ((α_ B A A).inv ▷ (B ⊗ B))) ≫ (A ◁ ((smashDistLaw B A ▷ A) ▷ (B ⊗ B))) ≫
            (A ◁ ((α_ A B A).hom ▷ (B ⊗ B))) ≫ (A ◁ ((A ◁ smashDistLaw B A) ▷ (B ⊗ B))) ≫
            (A ◁ ((α_ A A B).inv ▷ (B ⊗ B))) ≫ (A ◁ (α_ (A ⊗ A) B (B ⊗ B)).hom) ≫
            (α_ A (A ⊗ A) (B ⊗ (B ⊗ B))).inv ≫ ((α_ A A A).inv ⊗ₘ (α_ B B B).inv) ≫
            (((μ[A] ▷ A) ≫ μ[A]) ⊗ₘ ((μ[B] ▷ B) ≫ μ[B])) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        associator_inv_naturality_middle, whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc A ((B ◁ μ[A]) ▷ (B ⊗ B)), ← comp_whiskerRight,
        smashDistLaw_mul_right, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_comp,
        whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc,
        ← whiskerLeft_comp_assoc A ((μ[A] ▷ B) ▷ (B ⊗ B)), associator_naturality_left,
        whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
        ← tensorHom_id (A ◁ μ[A]) (B ⊗ (B ⊗ B)), tensorHom_comp_tensorHom,
        Category.id_comp, MonObj.mul_assoc_flip, MonObj.mul_assoc_flip,
        ← tensorHom_comp_tensorHom]
    rw [hμA]
  rw [hL, hR, reassoc_of% (smashMonObj_assoc_coh B A)]

/-- The smash product monoid structure `MonObj (A ⊗ B)` for a bimonoid `B` and a left
`B`-module algebra `A` in a braided monoidal category. -/
@[instance_reducible]
def smashMonObj (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    MonObj (A ⊗ B) where
  one := (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])
  mul :=
    (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
      (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])
  one_mul := by exact smashMonObj_one_mul B A
  mul_one := by exact smashMonObj_mul_one B A
  mul_assoc := by exact smashMonObj_assoc B A

/-- Evaluating the unit of `CategoryTheory.smashMonObj B A`. -/
@[simp]
lemma smashMonObj_one (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    (smashMonObj B A).one = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := rfl

/-- Evaluating the multiplication of `CategoryTheory.smashMonObj B A`. -/
@[reassoc]
lemma smashMonObj_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    (smashMonObj B A).mul =
      (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
        (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) := rfl

/-- The bundled smash product monoid `A ♯ B` in `Mon C`. -/
def smashMon (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] : Mon C :=
  let _ := smashMonObj B A
  ⟨A ⊗ B⟩

/-- Underlying object of `CategoryTheory.smashMon B A` is `A ⊗ B`. -/
lemma smashMon_X (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    (smashMon B A).X = A ⊗ B := rfl

/-- Evaluating the unit of `CategoryTheory.smashMon B A`. -/
@[simp]
lemma smashMon_one (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    η[(smashMon B A).X] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := rfl

/-- Evaluating the multiplication of `CategoryTheory.smashMon B A`. -/
@[reassoc]
lemma smashMon_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    μ[(smashMon B A).X] =
      (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (smashDistLaw B A ▷ B)) ≫
        (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) := rfl

end SmashMon

end CategoryTheory
