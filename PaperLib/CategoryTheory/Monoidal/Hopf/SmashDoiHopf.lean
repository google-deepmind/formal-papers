module

public import PaperLib.CategoryTheory.Monoidal.Hopf.DoiHopf
public import PaperLib.CategoryTheory.Monoidal.Hopf.SmashProduct
public import Mathlib.CategoryTheory.Category.Cat

import PaperLib.CategoryTheory.Monoidal.Hopf.AdjointAction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable

/-!
# Isomorphism Between Smash Product Modules and Doi--Hopf Modules

This module establishes the strict isomorphism of categories between left modules over the smash
product monoid `A ♯ H` (`(smashMon H A).X`) and left-right `(A, H')`-Doi--Hopf modules for an
internal Hopf object `H`, an exact pairing `(H, H')`, and a left `H`-module algebra `A` in a
symmetric monoidal category `C`:

1. **Smash monoid inclusions and braided smash-module decomposition (`smashInl`, `smashInr`,
   `smashRestrictModA`, `smashRestrictModB`, `smashCombineModObj`)**: in any braided monoidal
   category, for a bimonoid `B` and a left `B`-module algebra `A`, the canonical inclusions
   `smashInl B A : A ⟶ (smashMon B A).X` and `smashInr B A : B ⟶ (smashMon B A).X` preserve units
   and products and satisfy `(smashInl B A ⊗ₘ smashInr B A) ≫ μ[(smashMon B A).X] = 𝟙 _` and
   `(smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X] = smashDistLaw B A`. Restricting along
   them decomposes any left `(smashMon B A).X`-module `M` into a left `A`-module and a left
   `B`-module satisfying the braided module-algebra action law, and `smashCombineModObj`
   reconstructs the `(smashMon B A).X`-module structure from any such compatible pair.
2. **Monoidal compatibility of action--coaction duality (`isModHom_iff_isRightComodHom_dual`,
   `dualRightComodObj_tensorObj`)**: for a Hopf object `H` and exact pairing `(H, H')` in a
   symmetric monoidal category, `dualRightComodObj` commutes with diagonal tensor products and
   identifies left `H`-linear morphisms with right `H'`-colinear morphisms.
3. **Smash--Doi--Hopf category isomorphism (`smashToDoiHopfFunctor`, `doiHopfToSmashFunctor`,
   `smashModIsoDoiHopfMod`, `smashModIsoDoiHopfModRightDual`, `smashModEquivDoiHopfMod`)**:
   mutually inverse functors acting as the identity on underlying objects and morphisms in `C`,
   assembling into a strict isomorphism in `Cat` and a categorical equivalence.
4. **Concrete finite-projective witness**: verifies non-vacuity and non-triviality on the finite
   non-commutative Hopf algebra `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` in `ModuleCat ℤ`.

## Main declarations

* `CategoryTheory.smashInl`, `CategoryTheory.smashInr`,
  `CategoryTheory.smashInl_tensor_smashInr_mul`, `CategoryTheory.smashInr_tensor_smashInl_mul`.
* `CategoryTheory.smashRestrictActionA`, `CategoryTheory.smashRestrictModA`,
  `CategoryTheory.smashRestrictActionB`, `CategoryTheory.smashRestrictModB`,
  `CategoryTheory.smashCombineAction`, `CategoryTheory.smashCombineModObj`.
* `CategoryTheory.isModHom_iff_isRightComodHom_dual`,
  `CategoryTheory.dualRightComodObj_tensorObj`.
* `CategoryTheory.smashToDoiHopfCoaction`, `CategoryTheory.smashToDoiHopfComodObj`,
  `CategoryTheory.isDoiHopfMod_smashToDoiHopf`, `CategoryTheory.smashToDoiHopfFunctor`.
* `CategoryTheory.doiHopfToSmashAction`, `CategoryTheory.doiHopfToSmashModObj`,
  `CategoryTheory.doiHopfToSmashFunctor`.
* `CategoryTheory.smashToDoiHopfFunctor_comp_doiHopfToSmashFunctor`,
  `CategoryTheory.doiHopfToSmashFunctor_comp_smashToDoiHopfFunctor`,
  `CategoryTheory.smashModIsoDoiHopfMod`, `CategoryTheory.smashModIsoDoiHopfModRightDual`,
  `CategoryTheory.smashModEquivDoiHopfMod`, `CategoryTheory.smashModEquivDoiHopfModRightDual`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj BraidedCategory ExactPairing HasRightDual
open scoped ModObj MonoidalLeftAction

/-! ### 1. Smash Monoid Inclusions and Braided Smash-Module Decomposition -/

section MonoidalCombine

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Assemble a left `A`-action `φ : A ⊗ M ⟶ M` and a left `B`-action `τ : B ⊗ M ⟶ M` into a
smash-shaped action `(A ⊗ B) ⊗ M ⟶ M`. -/
def smashCombineAction (B A M : C) (φ : A ⊗ M ⟶ M) (τ : B ⊗ M ⟶ M) : (A ⊗ B) ⊗ M ⟶ M :=
  (α_ A B M).hom ≫ (A ◁ τ) ≫ φ

/-- Definitional expansion of `smashCombineAction B A M φ τ`. -/
lemma smashCombineAction_def (B A M : C) (φ : A ⊗ M ⟶ M) (τ : B ⊗ M ⟶ M) :
    smashCombineAction B A M φ τ = (α_ A B M).hom ≫ (A ◁ τ) ≫ φ := rfl

end MonoidalCombine

section BraidedSmashDecomposition

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- Left factor inclusion `A ⟶ (smashMon B A).X` (`a ↦ a ⊗ 1_B`) into the smash product monoid. -/
def smashInl (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    A ⟶ (smashMon B A).X :=
  (ρ_ A).inv ≫ (A ◁ η[B])

/-- Definitional expansion of `smashInl B A`. -/
lemma smashInl_def (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    smashInl B A = (ρ_ A).inv ≫ (A ◁ η[B]) := rfl

/-- Right factor inclusion `B ⟶ (smashMon B A).X` (`b ↦ 1_A ⊗ b`) into the smash product monoid. -/
def smashInr (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    B ⟶ (smashMon B A).X :=
  (λ_ B).inv ≫ (η[A] ▷ B)

/-- Definitional expansion of `smashInr B A`. -/
lemma smashInr_def (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    smashInr B A = (λ_ B).inv ≫ (η[A] ▷ B) := rfl

/-- `smashInl B A` preserves the monoid unit. -/
@[reassoc]
lemma one_smashInl (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    η[A] ≫ smashInl B A = η[(smashMon B A).X] := by
  change η[A] ≫ ((ρ_ A).inv ≫ (A ◁ η[B])) = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, tensorHom_def]
  monoidal

/-- `smashInr B A` preserves the monoid unit. -/
@[reassoc]
lemma one_smashInr (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    η[B] ≫ smashInr B A = η[(smashMon B A).X] := by
  change η[B] ≫ ((λ_ B).inv ≫ (η[A] ▷ B)) = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← tensorHom_def']

/-- `smashInl B A` preserves multiplication. -/
@[reassoc]
lemma smashInl_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    (smashInl B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X] = μ[A] ≫ smashInl B A := by
  change (((ρ_ A).inv ≫ (A ◁ η[B])) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ η[B]))) ≫ (smashMonObj B A).mul =
    μ[A] ≫ (ρ_ A).inv ≫ (A ◁ η[B])
  rw [smashMonObj_mul, ← tensorHom_comp_tensorHom]
  have hmid :
      (((A ◁ η[B]) ⊗ₘ (A ◁ η[B])) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
        ((ρ_ A).hom ⊗ₘ (ρ_ A).hom) ≫ μ[A] ≫ (ρ_ A).inv ≫ (A ◁ η[B]) := by
    have hpull :
        ((A ◁ η[B]) ⊗ₘ (A ◁ η[B])) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) =
          (α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ (𝟙_ C) A (𝟙_ C)).inv) ≫
            (A ◁ ((η[B] ▷ A) ▷ 𝟙_ C)) ≫ (A ◁ ((B ⊗ A) ◁ η[B])) := by
      rw [tensorHom_def, Category.assoc, associator_naturality_right_assoc,
        associator_naturality_middle_assoc, ← whiskerLeft_comp A (B ◁ (A ◁ η[B])),
        associator_inv_naturality_right, whiskerLeft_comp,
        ← whiskerLeft_comp_assoc A (η[B] ▷ (A ⊗ 𝟙_ C)), associator_inv_naturality_left,
        whiskerLeft_comp_assoc]
    rw [reassoc_of% hpull, ← whiskerLeft_comp_assoc A ((B ⊗ A) ◁ η[B]) (smashDistLaw B A ▷ B),
      whisker_exchange, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((η[B] ▷ A) ▷ 𝟙_ C), ← comp_whiskerRight,
      smashDistLaw_one_left, comp_whiskerRight, comp_whiskerRight]
    have htail :
        (A ◁ (((A ⊗ B) ◁ η[B]) ≫ (α_ A B B).hom)) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
          (A ◁ (α_ A B (𝟙_ C)).hom) ≫ (α_ A A (B ⊗ 𝟙_ C)).inv ≫
            (μ[A] ⊗ₘ ((B ◁ η[B]) ≫ μ[B])) := by
      rw [associator_naturality_right, whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, ← id_tensorHom (A ⊗ A) (B ◁ η[B]),
        tensorHom_comp_tensorHom, Category.id_comp]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc A ((A ⊗ B) ◁ η[B]) (α_ A B B).hom, htail, MonObj.mul_one,
      tensorHom_def' μ[A] (ρ_ B).hom]
    have hη :
        (A ◁ ((A ◁ η[B]) ▷ 𝟙_ C)) ≫ (A ◁ (α_ A B (𝟙_ C)).hom) ≫ (α_ A A (B ⊗ 𝟙_ C)).inv ≫
            ((A ⊗ A) ◁ (ρ_ B).hom) ≫ (μ[A] ▷ B) =
          (A ◁ (α_ A (𝟙_ C) (𝟙_ C)).hom) ≫ (α_ A A (𝟙_ C ⊗ 𝟙_ C)).inv ≫
            ((A ⊗ A) ◁ (ρ_ (𝟙_ C)).hom) ≫ (μ[A] ▷ 𝟙_ C) ≫ (A ◁ η[B]) := by
      rw [← whiskerLeft_comp_assoc A ((A ◁ η[B]) ▷ 𝟙_ C), associator_naturality_middle,
        whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
        ← whiskerLeft_comp_assoc (A ⊗ A), rightUnitor_naturality, whiskerLeft_comp_assoc,
        whisker_exchange]
    rw [hη, rightUnitor_inv_naturality_assoc μ[A], tensorHom_def ((ρ_ A).hom) ((ρ_ A).hom)]
    monoidal
  rw [Category.assoc, hmid, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
    id_whiskerRight, Category.id_comp]

/-- `smashInr B A` preserves multiplication. -/
@[reassoc]
lemma smashInr_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A] :
    (smashInr B A ⊗ₘ smashInr B A) ≫ μ[(smashMon B A).X] = μ[B] ≫ smashInr B A := by
  change (((λ_ B).inv ≫ (η[A] ▷ B)) ⊗ₘ ((λ_ B).inv ≫ (η[A] ▷ B))) ≫ (smashMonObj B A).mul =
    μ[B] ≫ (λ_ B).inv ≫ (η[A] ▷ B)
  rw [smashMonObj_mul, ← tensorHom_comp_tensorHom]
  have hmid :
      (((η[A] ▷ B) ⊗ₘ (η[A] ▷ B)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
        ((λ_ B).hom ⊗ₘ (λ_ B).hom) ≫ μ[B] ≫ (λ_ B).inv ≫ (η[A] ▷ B) := by
    have hpull :
        ((η[A] ▷ B) ⊗ₘ (η[A] ▷ B)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) =
          (α_ (𝟙_ C) B (𝟙_ C ⊗ B)).hom ≫ (𝟙_ C ◁ (α_ B (𝟙_ C) B).inv) ≫
            (𝟙_ C ◁ ((B ◁ η[A]) ▷ B)) ≫ (η[A] ▷ ((B ⊗ A) ⊗ B)) := by
      rw [tensorHom_def, Category.assoc, associator_naturality_right_assoc,
        associator_naturality_left_assoc, ← whiskerLeft_comp A (B ◁ (η[A] ▷ B)),
        associator_inv_naturality_middle, ← whisker_exchange, whiskerLeft_comp_assoc]
    rw [reassoc_of% hpull, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
    rw [← whiskerLeft_comp_assoc (𝟙_ C) ((B ◁ η[A]) ▷ B), ← comp_whiskerRight,
      smashDistLaw_one_right, comp_whiskerRight, comp_whiskerRight]
    have htail :
        ((η[A] ▷ A) ▷ (B ⊗ B)) ≫ (μ[A] ⊗ₘ μ[B]) = ((λ_ A).hom ⊗ₘ μ[B]) := by
      rw [← tensorHom_id (η[A] ▷ A) (B ⊗ B), tensorHom_comp_tensorHom, Category.id_comp,
        MonObj.one_mul]
    rw [htail, tensorHom_def (λ_ A).hom μ[B]]
    simp only [whiskerLeft_comp, Category.assoc]
    have hη :
        (𝟙_ C ◁ ((η[A] ▷ B) ▷ B)) ≫ (𝟙_ C ◁ (α_ A B B).hom) ≫
            (α_ (𝟙_ C) A (B ⊗ B)).inv ≫ ((λ_ A).hom ▷ (B ⊗ B)) ≫ (A ◁ μ[B]) =
          (𝟙_ C ◁ (α_ (𝟙_ C) B B).hom) ≫ (α_ (𝟙_ C) (𝟙_ C) (B ⊗ B)).inv ≫
            ((λ_ (𝟙_ C)).hom ▷ (B ⊗ B)) ≫ (𝟙_ C ◁ μ[B]) ≫ (η[A] ▷ B) := by
      rw [← whiskerLeft_comp_assoc (𝟙_ C) ((η[A] ▷ B) ▷ B), associator_naturality_left,
        whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, leftUnitor_naturality, comp_whiskerRight_assoc,
        ← whisker_exchange]
    have hcoh :
        (α_ (𝟙_ C) B (𝟙_ C ⊗ B)).hom ≫ (𝟙_ C ◁ (α_ B (𝟙_ C) B).inv) ≫
            (𝟙_ C ◁ ((ρ_ B).hom ▷ B)) ≫ (𝟙_ C ◁ ((λ_ B).inv ▷ B)) ≫
            (𝟙_ C ◁ (α_ (𝟙_ C) B B).hom) ≫ (α_ (𝟙_ C) (𝟙_ C) (B ⊗ B)).inv ≫
            ((λ_ (𝟙_ C)).hom ▷ (B ⊗ B)) =
          ((λ_ B).hom ⊗ₘ (λ_ B).hom) ≫ (λ_ (B ⊗ B)).inv := by
      rw [tensorHom_def]
      monoidal
    rw [hη, reassoc_of% hcoh, ← leftUnitor_inv_naturality_assoc μ[B]]
  rw [Category.assoc, hmid, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
    id_whiskerRight, Category.id_comp]

/-- Multiplying `smashInl B A` on the left and `smashInr B A` on the right recovers the identity on
`(smashMon B A).X`. -/
@[reassoc]
theorem smashInl_tensor_smashInr_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    (smashInl B A ⊗ₘ smashInr B A) ≫ μ[(smashMon B A).X] = 𝟙 (smashMon B A).X := by
  change (((ρ_ A).inv ≫ (A ◁ η[B])) ⊗ₘ ((λ_ B).inv ≫ (η[A] ▷ B))) ≫ (smashMonObj B A).mul =
    𝟙 (A ⊗ B)
  rw [smashMonObj_mul, ← tensorHom_comp_tensorHom]
  have hpull :
      (((A ◁ η[B]) ⊗ₘ (η[A] ▷ B)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv)) =
        (α_ A (𝟙_ C) (𝟙_ C ⊗ B)).hom ≫ (A ◁ (α_ (𝟙_ C) (𝟙_ C) B).inv) ≫
          (A ◁ ((η[B] ▷ 𝟙_ C) ▷ B)) ≫ (A ◁ ((B ◁ η[A]) ▷ B)) := by
    rw [tensorHom_def, Category.assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp A (B ◁ (η[A] ▷ B)),
      associator_inv_naturality_middle, whiskerLeft_comp,
      ← whiskerLeft_comp_assoc A (η[B] ▷ (𝟙_ C ⊗ B)), associator_inv_naturality_left,
      whiskerLeft_comp_assoc]
  rw [Category.assoc ((ρ_ A).inv ⊗ₘ (λ_ B).inv), reassoc_of% hpull,
    ← whiskerLeft_comp_assoc A ((B ◁ η[A]) ▷ B), ← comp_whiskerRight,
    smashDistLaw_one_right, comp_whiskerRight, comp_whiskerRight]
  simp only [whiskerLeft_comp, Category.assoc]
  have hmid :
      (A ◁ ((η[B] ▷ 𝟙_ C) ▷ B)) ≫ (A ◁ ((ρ_ B).hom ▷ B)) =
        (A ◁ ((ρ_ (𝟙_ C)).hom ▷ B)) ≫ (A ◁ (η[B] ▷ B)) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, rightUnitor_naturality, comp_whiskerRight,
      whiskerLeft_comp]
  rw [reassoc_of% hmid]
  have htail :
      (A ◁ ((η[A] ▷ B) ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) =
        (A ◁ (α_ (𝟙_ C) B B).hom) ≫ (α_ A (𝟙_ C) (B ⊗ B)).inv ≫ ((ρ_ A).hom ⊗ₘ μ[B]) := by
    rw [← whiskerLeft_comp_assoc A ((η[A] ▷ B) ▷ B), associator_naturality_left,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← tensorHom_id (A ◁ η[A]) (B ⊗ B), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.mul_one]
  rw [htail]
  have htailB :
      (A ◁ (η[B] ▷ B)) ≫ (A ◁ ((λ_ B).inv ▷ B)) ≫ (A ◁ (α_ (𝟙_ C) B B).hom) ≫
          (α_ A (𝟙_ C) (B ⊗ B)).inv ≫ ((ρ_ A).hom ⊗ₘ μ[B]) =
        (A ◁ (𝟙_ C ◁ (λ_ B).inv)) ≫ (α_ A (𝟙_ C) (𝟙_ C ⊗ B)).inv ≫ ((ρ_ A).hom ⊗ₘ (λ_ B).hom) := by
    have hB :
        (η[B] ▷ B) ≫ ((λ_ B).inv ▷ B) ≫ (α_ (𝟙_ C) B B).hom =
          (𝟙_ C ◁ (λ_ B).inv) ≫ (𝟙_ C ◁ (η[B] ▷ B)) := by
      have hcoh : ((λ_ (𝟙_ C)).inv ▷ B) ≫ (α_ (𝟙_ C) (𝟙_ C) B).hom = 𝟙_ C ◁ (λ_ B).inv := by
        monoidal
      rw [← comp_whiskerRight_assoc, leftUnitor_inv_naturality, comp_whiskerRight_assoc,
        associator_naturality_middle, ← Category.assoc ((λ_ (𝟙_ C)).inv ▷ B), hcoh]
    rw [← whiskerLeft_comp_assoc A (η[B] ▷ B),
      ← whiskerLeft_comp_assoc A ((η[B] ▷ B) ≫ ((λ_ B).inv ▷ B)) (α_ (𝟙_ C) B B).hom,
      Category.assoc (η[B] ▷ B), hB,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      ← id_tensorHom (A ⊗ 𝟙_ C) (η[B] ▷ B), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.one_mul]
  rw [htailB]
  rw [tensorHom_def ((ρ_ A).inv) ((λ_ B).inv), tensorHom_def ((ρ_ A).hom) ((λ_ B).hom)]
  monoidal

/-- Multiplying `smashInr B A` on the left and `smashInl B A` on the right recovers
`smashDistLaw B A`. -/
@[reassoc]
theorem smashInr_tensor_smashInl_mul (B A : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] :
    (smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X] =
      (smashDistLaw B A : B ⊗ A ⟶ (smashMon B A).X) := by
  change (((λ_ B).inv ≫ (η[A] ▷ B)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ η[B]))) ≫ (smashMonObj B A).mul =
    smashDistLaw B A
  rw [smashMonObj_mul, ← tensorHom_comp_tensorHom]
  have hpull :
      (((η[A] ▷ B) ⊗ₘ (A ◁ η[B])) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫
          (A ◁ (smashDistLaw B A ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B])) =
        (α_ (𝟙_ C) B (A ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ B A (𝟙_ C)).inv) ≫
          (𝟙_ C ◁ (smashDistLaw B A ▷ 𝟙_ C)) ≫ (𝟙_ C ◁ (α_ A B (𝟙_ C)).hom) ≫
          (α_ (𝟙_ C) A (B ⊗ 𝟙_ C)).inv ≫ ((λ_ A).hom ⊗ₘ (ρ_ B).hom) := by
    rw [tensorHom_def, Category.assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc A (B ◁ (A ◁ η[B])) (α_ B A B).inv,
      associator_inv_naturality_right, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((B ⊗ A) ◁ η[B]) (smashDistLaw B A ▷ B),
      whisker_exchange, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc A ((A ⊗ B) ◁ η[B]) (α_ A B B).hom,
      associator_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, ← id_tensorHom (A ⊗ A) (B ◁ η[B]),
      tensorHom_comp_tensorHom, Category.id_comp, MonObj.mul_one,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← tensorHom_id (η[A] ▷ A) (B ⊗ 𝟙_ C), tensorHom_comp_tensorHom, Category.id_comp,
      MonObj.one_mul]
  rw [Category.assoc ((λ_ B).inv ⊗ₘ (ρ_ A).inv), hpull]
  monoidal

/-- Restrict a left `(smashMon B A).X`-action on `M` to a left `A`-action `A ⊗ M ⟶ M`. -/
def smashRestrictActionA (B A M : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A]
    [ModObj (smashMon B A).X M] : A ⊗ M ⟶ M :=
  (smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M]

/-- Definitional expansion of `smashRestrictActionA B A M`. -/
lemma smashRestrictActionA_def (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    smashRestrictActionA B A M = (smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M] := rfl

/-- Restrict a left `(smashMon B A).X`-action on `M` to a left `B`-action `B ⊗ M ⟶ M`. -/
def smashRestrictActionB (B A M : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A]
    [ModObj (smashMon B A).X M] : B ⊗ M ⟶ M :=
  (smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M]

/-- Definitional expansion of `smashRestrictActionB B A M`. -/
lemma smashRestrictActionB_def (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    smashRestrictActionB B A M = (smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M] := rfl

/-- Restricted left `A`-module structure on a left `(smashMon B A).X`-module `M`. -/
@[instance_reducible]
def smashRestrictModA (B A M : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A]
    [ModObj (smashMon B A).X M] : ModObj A M where
  smul := smashRestrictActionA B A M
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    change (η[A] ▷ M) ≫ (smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M] = (λ_ M).hom
    rw [← comp_whiskerRight_assoc, one_smashInl, ModObj.one_smul_self]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    change (μ[A] ▷ M) ≫ (smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M] =
      (α_ A A M).hom ≫ (A ◁ ((smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M])) ≫
        (smashInl B A ▷ M) ≫ γ[(smashMon B A).X, M]
    rw [← comp_whiskerRight_assoc, ← smashInl_mul, comp_whiskerRight_assoc,
      ModObj.mul_smul_self, tensorHom_def, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whisker_exchange_assoc, whiskerLeft_comp_assoc]

/-- Underlying action of `smashRestrictModA B A M`. -/
@[simp]
lemma smashRestrictModA_smul (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    (smashRestrictModA B A M).smul = smashRestrictActionA B A M := rfl

/-- Restricted left `B`-module structure on a left `(smashMon B A).X`-module `M`. -/
@[instance_reducible]
def smashRestrictModB (B A M : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A]
    [ModObj (smashMon B A).X M] : ModObj B M where
  smul := smashRestrictActionB B A M
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    change (η[B] ▷ M) ≫ (smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M] = (λ_ M).hom
    rw [← comp_whiskerRight_assoc, one_smashInr, ModObj.one_smul_self]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    change (μ[B] ▷ M) ≫ (smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M] =
      (α_ B B M).hom ≫ (B ◁ ((smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M])) ≫
        (smashInr B A ▷ M) ≫ γ[(smashMon B A).X, M]
    rw [← comp_whiskerRight_assoc, ← smashInr_mul, comp_whiskerRight_assoc,
      ModObj.mul_smul_self, tensorHom_def, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whisker_exchange_assoc, whiskerLeft_comp_assoc]

/-- Underlying action of `smashRestrictModB B A M`. -/
@[simp]
lemma smashRestrictModB_smul (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    (smashRestrictModB B A M).smul = smashRestrictActionB B A M := rfl

/-- Any left `(smashMon B A).X`-action is reconstructed from its restricted `A`- and `B`-actions via
`smashCombineAction`. -/
@[simp]
lemma smashCombineAction_smashRestrict (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    smashCombineAction B A M (smashRestrictActionA B A M) (smashRestrictActionB B A M) =
      (γ[(smashMon B A).X,M] : (A ⊗ B) ⊗ M ⟶ M) := by
  have h1 : (((smashInl B A ⊗ₘ smashInr B A) ≫ μ[(smashMon B A).X]) ▷ M) ≫
      γ[(smashMon B A).X,M] =
      smashCombineAction B A M (smashRestrictActionA B A M) (smashRestrictActionB B A M) := by
    rw [comp_whiskerRight_assoc, ModObj.mul_smul_self, tensorHom_def', comp_whiskerRight_assoc,
      associator_naturality_left_assoc, associator_naturality_middle_assoc,
      ← whisker_exchange_assoc]
    dsimp only [smashCombineAction, smashRestrictActionA, smashRestrictActionB]
    simp only [whiskerLeft_comp, Category.assoc]
  have h2 :
      (((smashInl B A ⊗ₘ smashInr B A) ≫ μ[(smashMon B A).X]) ▷ M) ≫
        γ[(smashMon B A).X,M] = γ[(smashMon B A).X,M] :=
    (congrArg (fun k : (smashMon B A).X ⟶ (smashMon B A).X ↦ (k ▷ M) ≫ γ[(smashMon B A).X,M])
      (smashInl_tensor_smashInr_mul B A :
        ((smashInl B A ⊗ₘ smashInr B A : (smashMon B A).X ⟶ _) ≫ μ[(smashMon B A).X]) =
          𝟙 (smashMon B A).X)).trans (by rw [id_whiskerRight, Category.id_comp])
  exact h1.symm.trans h2

private lemma smashDistLaw_whiskerRight_comp (B A M : C) [BimonObj B] [ModObj B A]
    (τ : B ⊗ M ⟶ M) :
    (α_ B A M).inv ≫ (smashDistLaw B A ▷ M) ≫ (α_ A B M).hom ≫ (A ◁ τ) =
      (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫ (γ[B,A] ⊗ₘ τ) := by
  rw [smashDistLaw_def, tensorHom_def]
  dsimp only [tensorμ]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- The restricted `A`- and `B`-actions of any left `(smashMon B A).X`-module satisfy the braided
module-algebra action compatibility (`IsModHom B` on `A ⊗ M ⟶ M`). -/
theorem smashRestrict_smul_compat (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj (smashMon B A).X M] :
    (B ◁ smashRestrictActionA B A M) ≫ smashRestrictActionB B A M =
      (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫
        (γ[B,A] ⊗ₘ smashRestrictActionB B A M) ≫ smashRestrictActionA B A M := by
  have h1 : (α_ B A M).inv ≫
      (((smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X]) ▷ M) ≫ γ[(smashMon B A).X,M] =
      (B ◁ smashRestrictActionA B A M) ≫ smashRestrictActionB B A M := by
    rw [comp_whiskerRight_assoc, ModObj.mul_smul_self, tensorHom_def', comp_whiskerRight_assoc,
      associator_naturality_left_assoc, associator_naturality_middle_assoc,
      whisker_exchange_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc]
    dsimp only [smashRestrictActionA, smashRestrictActionB]
    rw [whiskerLeft_comp_assoc]
  have h2 : (α_ B A M).inv ≫
      (((smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X]) ▷ M) ≫ γ[(smashMon B A).X,M] =
      (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫
        (γ[B,A] ⊗ₘ smashRestrictActionB B A M) ≫ smashRestrictActionA B A M := by
    have heq :
        ((smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X] : B ⊗ A ⟶ A ⊗ B) =
          smashDistLaw B A := smashInr_tensor_smashInl_mul B A
    change (α_ B A M).inv ≫
      ((((smashInr B A ⊗ₘ smashInl B A) ≫ μ[(smashMon B A).X] : B ⊗ A ⟶ A ⊗ B)) ▷ M) ≫
      (γ[(smashMon B A).X,M] : (A ⊗ B) ⊗ M ⟶ M) = _
    rw [heq, ← smashCombineAction_smashRestrict B A M, smashCombineAction_def,
      reassoc_of% (smashDistLaw_whiskerRight_comp B A M (smashRestrictActionB B A M))]
  exact h1.symm.trans h2

/-- Construct a left `(smashMon B A).X`-module structure on `M` from a left `A`-module structure and
a left `B`-module structure satisfying the braided module-algebra action compatibility. -/
@[instance_reducible]
def smashCombineModObj (B A M : C) [BimonObj B] [MonObj A] [ModObj B A] [IsLeftModAlgebra B A]
    [ModObj A M] [ModObj B M]
    (hcompat :
      (B ◁ γ[A,M]) ≫ γ[B,M] =
        (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫ (γ[B,A] ⊗ₘ γ[B,M]) ≫ γ[A,M]) :
    ModObj (smashMon B A).X M where
  smul := smashCombineAction B A M γ[A,M] γ[B,M]
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    change (((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ M) ≫
      (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] = (λ_ M).hom
    rw [comp_whiskerRight_assoc, tensorHom_def, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ModObj.one_smul_self]
    have hu :
        ((λ_ (𝟙_ C)).inv ▷ M) ≫ ((η[A] ▷ 𝟙_ C) ▷ M) ≫
            (α_ A (𝟙_ C) M).hom ≫ (A ◁ (λ_ M).hom) =
          η[A] ▷ M := by
      monoidal
    rw [reassoc_of% hu, ModObj.one_smul_self]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso]
    change ((smashMonObj B A).mul ▷ M) ≫ (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] =
      (α_ (A ⊗ B) (A ⊗ B) M).hom ≫
        ((A ⊗ B) ◁ ((α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M])) ≫
        (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M]
    have hcompat' :
        (B ◁ γ[A,M]) ≫ γ[B,M] =
          (α_ B A M).inv ≫ (smashDistLaw B A ▷ M) ≫ (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] := by
      rw [hcompat, reassoc_of% (smashDistLaw_whiskerRight_comp B A M γ[B,M])]
    have hA : (A ◁ γ[A,M]) ≫ γ[A,M] = (α_ A A M).inv ≫ (μ[A] ▷ M) ≫ γ[A,M] := by
      rw [ModObj.mul_smul_self, Iso.inv_hom_id_assoc]
    rw [smashMonObj_mul, tensorHom_def' μ[A] μ[B]]
    have hRHS1 :
        (α_ (A ⊗ B) (A ⊗ B) M).hom ≫
            ((A ⊗ B) ◁ ((α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M])) ≫
            (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] =
          (α_ (A ⊗ B) (A ⊗ B) M).hom ≫ ((A ⊗ B) ◁ (α_ A B M).hom) ≫
            ((A ⊗ B) ◁ (A ◁ γ[B,M])) ≫ (α_ A B (A ⊗ M)).hom ≫
            (A ◁ ((B ◁ γ[A,M]) ≫ γ[B,M])) ≫ γ[A,M] := by
      simp only [whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_right_assoc]
    rw [hRHS1, hcompat']
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [hA, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc (A ⊗ A) (μ[B] ▷ M) γ[B,M],
      ModObj.mul_smul_self]
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ ((smashDistLaw B A ▷ (B ⊗ M)) ≫ ((A ⊗ B) ◁ γ[B,M]))) ⊗≫
            (A ◁ (A ◁ γ[B,M])) ⊗≫ ((μ[A] ▷ M) ≫ γ[A,M]) := by
          simp only [whiskerLeft_comp, Category.assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (((B ⊗ A) ◁ γ[B,M]) ≫ (smashDistLaw B A ▷ M))) ⊗≫
            (A ◁ (A ◁ γ[B,M])) ⊗≫ ((μ[A] ▷ M) ≫ γ[A,M]) := by
          rw [← whisker_exchange]
      _ = _ := by
          simp only [whiskerLeft_comp]
          monoidal

/-- Underlying action of `smashCombineModObj B A M hcompat`. -/
@[simp]
lemma smashCombineModObj_smul (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj A M] [ModObj B M]
    (hcompat :
      (B ◁ γ[A,M]) ≫ γ[B,M] =
        (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫ (γ[B,A] ⊗ₘ γ[B,M]) ≫ γ[A,M]) :
    (smashCombineModObj B A M hcompat).smul = smashCombineAction B A M γ[A,M] γ[B,M] := rfl

/-- Restricting `smashCombineModObj` along `smashInl B A` recovers `γ[A,M]`. -/
@[simp]
lemma smashRestrictActionA_smashCombineModObj (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj A M] [ModObj B M]
    (hcompat :
      (B ◁ γ[A,M]) ≫ γ[B,M] =
        (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫ (γ[B,A] ⊗ₘ γ[B,M]) ≫ γ[A,M]) :
    @smashRestrictActionA C _ _ _ B A M _ _ _ _ (smashCombineModObj B A M hcompat) = γ[A,M] := by
  dsimp only [smashRestrictActionA, smashCombineModObj, smashCombineAction]
  change (((ρ_ A).inv ≫ (A ◁ η[B])) ▷ M) ≫ (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] = γ[A,M]
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ModObj.one_smul_self]
  have htri : ((ρ_ A).inv ▷ M) ≫ (α_ A (𝟙_ C) M).hom ≫ (A ◁ (λ_ M).hom) = 𝟙 (A ⊗ M) := by monoidal
  rw [reassoc_of% htri]

/-- Restricting `smashCombineModObj` along `smashInr B A` recovers `γ[B,M]`. -/
@[simp]
lemma smashRestrictActionB_smashCombineModObj (B A M : C) [BimonObj B] [MonObj A] [ModObj B A]
    [IsLeftModAlgebra B A] [ModObj A M] [ModObj B M]
    (hcompat :
      (B ◁ γ[A,M]) ≫ γ[B,M] =
        (Δ[B] ▷ (A ⊗ M)) ≫ tensorμ B B A M ≫ (γ[B,A] ⊗ₘ γ[B,M]) ≫ γ[A,M]) :
    @smashRestrictActionB C _ _ _ B A M _ _ _ _ (smashCombineModObj B A M hcompat) = γ[B,M] := by
  dsimp only [smashRestrictActionB, smashCombineModObj, smashCombineAction]
  change (((λ_ B).inv ≫ (η[A] ▷ B)) ▷ M) ≫ (α_ A B M).hom ≫ (A ◁ γ[B,M]) ≫ γ[A,M] = γ[B,M]
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ModObj.one_smul_self]
  calc
    ((λ_ B).inv ▷ M) ≫ (α_ (𝟙_ C) B M).hom ≫ (𝟙_ C ◁ γ[B,M]) ≫ (λ_ M).hom
      = ((λ_ B).inv ▷ M) ≫ (α_ (𝟙_ C) B M).hom ≫ (λ_ (B ⊗ M)).hom ≫ γ[B,M] := by
        rw [leftUnitor_naturality]
    _ = γ[B,M] := by monoidal

end BraidedSmashDecomposition

/-! ### 2. Monoidal Compatibility of Action--Coaction Duality -/

section SymmetricDuality

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

/-- For an exact pairing `(H, H')` in a symmetric monoidal category, a morphism `f : M ⟶ N` between
left `H`-modules is left `H`-linear if and only if it is right `H'`-colinear with respect to
`dualRightComodObj`. -/
theorem isModHom_iff_isRightComodHom_dual (H H' : C) [HopfObj H] [ExactPairing H H']
    {M N : C} [ModObj H M] [ModObj H N] (f : M ⟶ N) :
    IsModHom H f ↔
      @IsRightComodHom C _ _ H' (dualHopfObj H H').toComonObj M N
        (dualRightComodObj H H' M) (dualRightComodObj H H' N) f := by
  let _ : HopfObj H' := dualHopfObj H H'
  let _ : RightComodObj H' M := dualRightComodObj H H' M
  let _ : RightComodObj H' N := dualRightComodObj H H' N
  let cM : M ⟶ M ⊗ H' := dualCoactionOfAction H H' M γ[H, M]
  let cN : N ⟶ N ⊗ H' := dualCoactionOfAction H H' N γ[H, N]
  have hL :
      ((f ≫ cN) ▷ H) ≫ (α_ N H' H).hom ≫ (N ◁ ε_ H H') =
        (β_ M H).hom ≫ ((H ◁ f) ≫ γ[H, N]) ≫ (ρ_ N).inv := by
    rw [comp_whiskerRight_assoc, dualCoactionOfAction_comp_evaluation,
      braiding_naturality_left_assoc]
    simp only [Category.assoc]
  have hR :
      ((cM ≫ (f ▷ H')) ▷ H) ≫ (α_ N H' H).hom ≫ (N ◁ ε_ H H') =
        (β_ M H).hom ≫ (γ[H, M] ≫ f) ≫ (ρ_ N).inv := by
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
      dualCoactionOfAction_comp_evaluation_assoc, ← rightUnitor_inv_naturality]
    simp only [Category.assoc]
  refine ⟨fun hf ↦ ⟨?_⟩, fun hf ↦ ⟨?_⟩⟩
  · apply exactPairing_tensorRight_ext (X := H)
    have hsmul := hf.smul_hom
    simp only [selfLeftAction_actionHomRight] at hsmul
    change ((f ≫ cN) ▷ H) ≫ (α_ N H' H).hom ≫ (N ◁ ε_ H H') =
      ((cM ≫ (f ▷ H')) ▷ H) ≫ (α_ N H' H).hom ≫ (N ◁ ε_ H H')
    rw [hL, hR, hsmul]
  · have hc : f ≫ cN = cM ≫ (f ▷ H') := hf.coaction_hom
    have hev := congrArg (fun g ↦ (g ▷ H) ≫ (α_ N H' H).hom ≫ (N ◁ ε_ H H')) hc
    rw [hL, hR, cancel_epi (β_ M H).hom, cancel_mono (ρ_ N).inv] at hev
    simpa only [selfLeftAction_actionHomRight] using hev.symm

private lemma braid_eps_swap' (B H H' : C) [ExactPairing H H'] :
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

private lemma braid_tensorμ_symm' (X₁ X₂ Y₁ Y₂ : C) :
    (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
  dsimp only [tensorμ]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hpent :
      ((α_ Y₁ Y₂ X₁).inv ▷ X₂) ≫ (α_ (Y₁ ⊗ Y₂) X₁ X₂).hom ≫
          (α_ Y₁ Y₂ (X₁ ⊗ X₂)).hom ≫ (Y₁ ◁ (α_ Y₂ X₁ X₂).inv) =
        (α_ Y₁ (Y₂ ⊗ X₁) X₂).hom := by monoidal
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
    _ = _ := by monoidal

private lemma eps_braid_swap_tensor' {H H' : C} [ExactPairing H H'] :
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

private lemma tensor_coaction_comp_evaluation' {A₁ A₂ B₁ B₂ H H' : C} [ExactPairing H H']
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
      ← whiskerLeft_comp, eps_braid_swap_tensor']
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
  rw [hLHS, braid_eps_swap' B₂ H H', hRHS]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- Action--coaction duality commutes strictly with diagonal tensor products of modules and
comodules. -/
theorem dualRightComodObj_tensorObj (H H' M N : C) [HopfObj H] [ExactPairing H H']
    [ModObj H M] [ModObj H N] :
    @dualRightComodObj C _ _ _ H H' (M ⊗ N) _ _ (ModObj.tensorObj H M N) =
      @RightComodObj.tensorObj C _ _ _ H' (dualHopfObj H H').toBimonObj M N
        (dualRightComodObj H H' M) (dualRightComodObj H H' N) := by
  let _ : HopfObj H' := dualHopfObj H H'
  let _ : RightComodObj H' M := dualRightComodObj H H' M
  let _ : RightComodObj H' N := dualRightComodObj H H' N
  ext
  rw [dualRightComodObj_coaction, ModObj.tensorObj_smul, RightComodObj.tensorObj_coaction,
    dualRightComodObj_coaction, dualRightComodObj_coaction, dualHopfObj_mul]
  let cM := dualCoactionOfAction H H' M γ[H, M]
  let cN := dualCoactionOfAction H H' N γ[H, N]
  apply exactPairing_tensorRight_ext (X := H)
  rw [dualCoactionOfAction_comp_evaluation]
  symm
  have hdm :
      (((M ⊗ N) ◁ dualMul H H') ▷ H) ≫ (α_ (M ⊗ N) H' H).hom ≫ ((M ⊗ N) ◁ ε_ H H') =
        (((M ⊗ N) ⊗ (H' ⊗ H')) ◁ Δ[H]) ≫ (((M ⊗ N) ⊗ (H' ⊗ H')) ◁ (β_ H H).hom) ≫
          (α_ (M ⊗ N) (H' ⊗ H') (H ⊗ H)).hom ≫ ((M ⊗ N) ◁ ε_ (H ⊗ H) (H' ⊗ H')) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, dualMul_comp_evaluation,
      whiskerLeft_comp, ← associator_naturality_right_assoc, whiskerLeft_comp]
    simp only [Category.assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hdm, ← whisker_exchange_assoc (tensorμ M H' N H'),
    ← whisker_exchange_assoc (cM ⊗ₘ cN),
    ← whisker_exchange_assoc (tensorμ M H' N H'),
    ← whisker_exchange_assoc (cM ⊗ₘ cN)]
  have htc := tensor_coaction_comp_evaluation' (H := H) cM cN
  simp only [comp_whiskerRight, Category.assoc] at htc
  rw [htc]
  simp only [cM, cN, dualCoactionOfAction_comp_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc (β_ M H).hom (β_ N H).hom γ[H, M] γ[H, N],
    ← reassoc_of% (braid_tensorμ_symm' M N H H), braiding_naturality_right_assoc]

/-- Equivalence between the braided module-algebra action law on `(γ[A,M], γ[H,M])` and the
Doi--Hopf compatibility `IsDoiHopfMod H' A M` under `dualRightComodObj`. -/
theorem smashMod_compat_iff_isDoiHopfMod (H H' A M : C) [HopfObj H] [ExactPairing H H']
    [MonObj A] [ModObj H A] [ModObj A M] [ModObj H M] :
    ((H ◁ γ[A,M]) ≫ γ[H,M] =
        (Δ[H] ▷ (A ⊗ M)) ≫ tensorμ H H A M ≫ (γ[H,A] ⊗ₘ γ[H,M]) ≫ γ[A,M]) ↔
      @IsDoiHopfMod C _ _ _ H' A M (dualHopfObj H H').toBimonObj _
        (dualRightComodObj H H' A) _ (dualRightComodObj H H' M) := by
  let _ : HopfObj H' := dualHopfObj H H'
  let _ : RightComodObj H' A := dualRightComodObj H H' A
  let _ : RightComodObj H' M := dualRightComodObj H H' M
  rw [isDoiHopfMod_iff_isRightComodHom H' A M, ← dualRightComodObj_tensorObj H H' A M,
    ← @isModHom_iff_isRightComodHom_dual C _ _ _ H H' _ _ (A ⊗ M) M (ModObj.tensorObj H A M) _
      γ[A,M]]
  refine ⟨fun h ↦ @IsModHom.mk C _ _ C _ _ H _ (A ⊗ M) M (ModObj.tensorObj H A M) _ γ[A,M] ?_,
    fun h ↦ ?_⟩
  · change ((Δ[H] ▷ (A ⊗ M)) ≫ tensorμ H H A M ≫ (γ[H,A] ⊗ₘ γ[H,M])) ≫ γ[A,M] =
      (H ◁ γ[A,M]) ≫ γ[H,M]
    simpa only [Category.assoc] using h.symm
  · have hs := @IsModHom.smul_hom C _ _ C _ _ H _ (A ⊗ M) M (ModObj.tensorObj H A M) _ γ[A,M] h
    change ((Δ[H] ▷ (A ⊗ M)) ≫ tensorμ H H A M ≫ (γ[H,A] ⊗ₘ γ[H,M])) ≫ γ[A,M] =
      (H ◁ γ[A,M]) ≫ γ[H,M] at hs
    simpa only [Category.assoc] using hs.symm

end SymmetricDuality

/-! ### 3. Smash--Doi--Hopf Category Isomorphism -/

section SmashDoiHopfIso

open scoped ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

/-- Right `H'`-coaction on a left `(smashMon H A).X`-module `M`, obtained by dualizing its
restricted `H`-action `smashRestrictActionB H A M`. -/
def smashToDoiHopfCoaction (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj (smashMon H A).X M] : M ⟶ M ⊗ H' :=
  dualCoactionOfAction H H' M (smashRestrictActionB H A M)

/-- Definitional expansion of `smashToDoiHopfCoaction H H' A M`. -/
lemma smashToDoiHopfCoaction_def (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj (smashMon H A).X M] :
    smashToDoiHopfCoaction H H' A M =
      dualCoactionOfAction H H' M (smashRestrictActionB H A M) := rfl

/-- Right `H'`-comodule structure on a left `(smashMon H A).X`-module `M`. -/
@[instance_reducible]
def smashToDoiHopfComodObj (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj (smashMon H A).X M] :
    @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M :=
  @dualRightComodObj C _ _ _ H H' M _ _ (smashRestrictModB H A M)

/-- Underlying coaction of `smashToDoiHopfComodObj H H' A M`. -/
lemma smashToDoiHopfComodObj_coaction (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj (smashMon H A).X M] :
    (smashToDoiHopfComodObj H H' A M).coaction = smashToDoiHopfCoaction H H' A M := rfl

/-- Any left `(smashMon H A).X`-module `M` satisfies `IsDoiHopfMod H' A M` under
`smashRestrictModA H A M` and `smashToDoiHopfComodObj H H' A M`. -/
theorem isDoiHopfMod_smashToDoiHopf (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj (smashMon H A).X M] :
    @IsDoiHopfMod C _ _ _ H' A M (dualHopfObj H H').toBimonObj _
      (dualRightComodObj H H' A) (smashRestrictModA H A M) (smashToDoiHopfComodObj H H' A M) :=
  (@smashMod_compat_iff_isDoiHopfMod C _ _ _ H H' A M _ _ _ _
    (smashRestrictModA H A M) (smashRestrictModB H A M)).mp (smashRestrict_smul_compat H A M)

/-- Functor `S` from left `(smashMon H A).X`-modules to left-right `(A, H')`-Doi--Hopf modules,
acting as the identity on underlying objects and morphisms in `C`. -/
def smashToDoiHopfFunctor (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    Mod C (smashMon H A).X ⥤
      @DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A) where
  obj M :=
    @DoiHopfMod.mk C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A) M.X
      (smashRestrictModA H A M.X) (smashToDoiHopfComodObj H H' A M.X)
      (isDoiHopfMod_smashToDoiHopf H H' A M.X)
  map {M N} f :=
    let _ : HopfObj H' := dualHopfObj H H'
    let _ : RightComodObj H' A := dualRightComodObj H H' A
    let _ : ModObj A M.X := smashRestrictModA H A M.X
    let _ : ModObj A N.X := smashRestrictModA H A N.X
    let _ : ModObj H M.X := smashRestrictModB H A M.X
    let _ : ModObj H N.X := smashRestrictModB H A N.X
    let _ : RightComodObj H' M.X := smashToDoiHopfComodObj H H' A M.X
    let _ : RightComodObj H' N.X := smashToDoiHopfComodObj H H' A N.X
    let _ : IsDoiHopfMod H' A M.X := isDoiHopfMod_smashToDoiHopf H H' A M.X
    let _ : IsDoiHopfMod H' A N.X := isDoiHopfMod_smashToDoiHopf H H' A N.X
    have _ : IsModHom A f.hom := ⟨by
      have hf := IsModHom.smul_hom (A := (smashMon H A).X) (f := f.hom)
      simp only [selfLeftAction_actionHomRight] at hf ⊢
      change ((smashInl H A ▷ M.X) ≫ γ[(smashMon H A).X,M.X]) ≫ f.hom =
        (A ◁ f.hom) ≫ (smashInl H A ▷ N.X) ≫ γ[(smashMon H A).X,N.X]
      rw [Category.assoc, hf, whisker_exchange_assoc]⟩
    have _ : IsModHom H f.hom := ⟨by
      have hf := IsModHom.smul_hom (A := (smashMon H A).X) (f := f.hom)
      simp only [selfLeftAction_actionHomRight] at hf ⊢
      change ((smashInr H A ▷ M.X) ≫ γ[(smashMon H A).X,M.X]) ≫ f.hom =
        (H ◁ f.hom) ≫ (smashInr H A ▷ N.X) ≫ γ[(smashMon H A).X,N.X]
      rw [Category.assoc, hf, whisker_exchange_assoc]⟩
    have _ : IsRightComodHom H' f.hom :=
      (isModHom_iff_isRightComodHom_dual H H' f.hom).mp inferInstance
    ⟨f.hom⟩

/-- Underlying object of `(smashToDoiHopfFunctor H H' A).obj M`. -/
@[simp]
lemma smashToDoiHopfFunctor_obj_X (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] (M : Mod C (smashMon H A).X) :
    @DoiHopfMod.X C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A)
      ((smashToDoiHopfFunctor H H' A).obj M) = M.X := rfl

/-- Underlying morphism of `(smashToDoiHopfFunctor H H' A).map f`. -/
@[simp]
lemma smashToDoiHopfFunctor_map_hom (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] {M N : Mod C (smashMon H A).X} (f : M ⟶ N) :
    @DoiHopfMod.Hom.hom C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A)
      ((smashToDoiHopfFunctor H H' A).obj M) ((smashToDoiHopfFunctor H H' A).obj N)
      ((smashToDoiHopfFunctor H H' A).map f) = f.hom := rfl

/-- Smash action `(smashMon H A).X ⊗ M ⟶ M` induced by a left `A`-action and a right `H'`-coaction
on `M`. -/
def doiHopfToSmashAction (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [ModObj A M]
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M] :
    (smashMon H A).X ⊗ M ⟶ M :=
  smashCombineAction H A M γ[A,M] (dualActionOfCoaction H H' M instρ.coaction)

/-- Definitional expansion of `doiHopfToSmashAction H H' A M`. -/
lemma doiHopfToSmashAction_def (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj A M]
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M] :
    (doiHopfToSmashAction H H' A M : (A ⊗ H) ⊗ M ⟶ M) =
      (α_ A H M).hom ≫ (A ◁ dualActionOfCoaction H H' M instρ.coaction) ≫ γ[A,M] := rfl

private lemma doiHopfToSmash_compat (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [ModObj A M]
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M]
    [hd : @IsDoiHopfMod C _ _ _ H' A M (dualHopfObj H H').toBimonObj _
      (dualRightComodObj H H' A) _ instρ] :
    let _ : ModObj H M := ofDualRightComodObj H H' M
    (H ◁ γ[A,M]) ≫ γ[H,M] =
      (Δ[H] ▷ (A ⊗ M)) ≫ tensorμ H H A M ≫ (γ[H,A] ⊗ₘ γ[H,M]) ≫ γ[A,M] := by
  let _ : ModObj H M := ofDualRightComodObj H H' M
  rw [smashMod_compat_iff_isDoiHopfMod H H' A M, dualRightComodObj_ofDualRightComodObj H H' M]
  exact hd

/-- Left `(smashMon H A).X`-module structure induced on a left-right `(A, H')`-Doi--Hopf module
`M`. -/
@[instance_reducible]
def doiHopfToSmashModObj (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] [ModObj A M]
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M]
    [hd : @IsDoiHopfMod C _ _ _ H' A M (dualHopfObj H H').toBimonObj _
      (dualRightComodObj H H' A) _ instρ] :
    ModObj (smashMon H A).X M :=
  let _ : ModObj H M := ofDualRightComodObj H H' M
  smashCombineModObj H A M <| by
    rw [smashMod_compat_iff_isDoiHopfMod H H' A M, dualRightComodObj_ofDualRightComodObj H H' M]
    exact hd

/-- Underlying action of `doiHopfToSmashModObj H H' A M`. -/
@[simp]
lemma doiHopfToSmashModObj_smul (H H' A M : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] [ModObj A M]
    [instρ : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj M]
    [hd : @IsDoiHopfMod C _ _ _ H' A M (dualHopfObj H H').toBimonObj _
      (dualRightComodObj H H' A) _ instρ] :
    (doiHopfToSmashModObj H H' A M).smul = doiHopfToSmashAction H H' A M := rfl

/-- Functor `R` from left-right `(A, H')`-Doi--Hopf modules to left `(smashMon H A).X`-modules,
acting as the identity on underlying objects and morphisms in `C`. -/
def doiHopfToSmashFunctor (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    @DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A) ⥤
      Mod C (smashMon H A).X where
  obj M :=
    let _ : HopfObj H' := dualHopfObj H H'
    let _ : RightComodObj H' A := dualRightComodObj H H' A
    @Mod.mk C _ _ C _ _ (smashMon H A).X _ M.X (doiHopfToSmashModObj H H' A M.X)
  map {M N} f :=
    let _ : HopfObj H' := dualHopfObj H H'
    let _ : RightComodObj H' A := dualRightComodObj H H' A
    let _ : ModObj H M.X := ofDualRightComodObj H H' M.X
    let _ : ModObj H N.X := ofDualRightComodObj H H' N.X
    let _ : ModObj (smashMon H A).X M.X := doiHopfToSmashModObj H H' A M.X
    let _ : ModObj (smashMon H A).X N.X := doiHopfToSmashModObj H H' A N.X
    have _ : IsModHom H f.hom := by
      rw [isModHom_iff_isRightComodHom_dual H H' f.hom,
        dualRightComodObj_ofDualRightComodObj H H' M.X,
        dualRightComodObj_ofDualRightComodObj H H' N.X]
      exact f.isRightComodHom
    have _ : IsModHom (smashMon H A).X f.hom := ⟨by
      have hfA := IsModHom.smul_hom (A := A) (f := f.hom)
      have hfB := IsModHom.smul_hom (A := H) (f := f.hom)
      simp only [selfLeftAction_actionHomRight] at hfA hfB ⊢
      change ((α_ A H M.X).hom ≫ (A ◁ γ[H,M.X]) ≫ γ[A,M.X]) ≫ f.hom =
        ((A ⊗ H) ◁ f.hom) ≫ (α_ A H N.X).hom ≫ (A ◁ γ[H,N.X]) ≫ γ[A,N.X]
      rw [Category.assoc, Category.assoc, hfA, ← whiskerLeft_comp_assoc, hfB,
        whiskerLeft_comp_assoc, associator_naturality_right_assoc]⟩
    ⟨f.hom⟩

/-- Underlying object of `(doiHopfToSmashFunctor H H' A).obj M`. -/
@[simp]
lemma doiHopfToSmashFunctor_obj_X (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A]
    (M : @DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A)) :
    ((doiHopfToSmashFunctor H H' A).obj M).X =
      @DoiHopfMod.X C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A) M := rfl

/-- Underlying morphism of `(doiHopfToSmashFunctor H H' A).map f`. -/
@[simp]
lemma doiHopfToSmashFunctor_map_hom (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A]
    {M N : @DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A)}
    (f : M ⟶ N) :
    ((doiHopfToSmashFunctor H H' A).map f).hom =
      @DoiHopfMod.Hom.hom C _ _ _ H' A (dualHopfObj H H').toBimonObj _
        (dualRightComodObj H H' A) M N f := rfl

omit [SymmetricCategory C] in
private lemma mod_eq_of_mod_eq {R : C} [MonObj R] {M₁ M₂ : Mod C R}
    (hX : M₁.X = M₂.X) (hmod : hX ▸ M₁.mod = M₂.mod) : M₁ = M₂ := by
  rcases M₁ with ⟨X₁, m₁⟩
  rcases M₂ with ⟨X₂, m₂⟩
  cases hX
  cases hmod
  rfl

omit [SymmetricCategory C] in
private lemma mod_eqToHom_hom {R : C} [MonObj R] {M₁ M₂ : Mod C R} (h : M₁ = M₂) :
    (eqToHom h).hom = eqToHom (congrArg Mod.X h) := by
  cases h; simp

omit [SymmetricCategory C] in
private lemma doiHopfMod_eq_of_eq {B A : C} [BraidedCategory C] [BimonObj B] [MonObj A]
    [RightComodObj B A] {M₁ M₂ : DoiHopfMod C B A} (hX : M₁.X = M₂.X)
    (hmod : hX ▸ M₁.mod = M₂.mod) (hcomod : hX ▸ M₁.comod = M₂.comod) : M₁ = M₂ := by
  rcases M₁ with ⟨X₁, m₁, c₁, d₁⟩
  rcases M₂ with ⟨X₂, m₂, c₂, d₂⟩
  cases hX
  cases hmod
  cases hcomod
  rfl

omit [SymmetricCategory C] in
private lemma doiHopfMod_eqToHom_hom {B A : C} [BraidedCategory C] [BimonObj B] [MonObj A]
    [RightComodObj B A] {M₁ M₂ : DoiHopfMod C B A} (h : M₁ = M₂) :
    (eqToHom h).hom = eqToHom (congrArg DoiHopfMod.X h) := by
  cases h; simp

/-- `smashToDoiHopfFunctor` followed by `doiHopfToSmashFunctor` is strictly equal to the identity
functor on `Mod C (smashMon H A).X`. -/
theorem smashToDoiHopfFunctor_comp_doiHopfToSmashFunctor (H H' A : C) [HopfObj H]
    [ExactPairing H H'] [MonObj A] [ModObj H A] [IsLeftModAlgebra H A] :
    smashToDoiHopfFunctor H H' A ⋙ doiHopfToSmashFunctor H H' A =
      𝟭 (Mod C (smashMon H A).X) := by
  have hmod : ∀ M : Mod C (smashMon H A).X,
      ((smashToDoiHopfFunctor H H' A ⋙ doiHopfToSmashFunctor H H' A).obj M).mod = M.mod := by
    intro M
    ext
    dsimp [smashToDoiHopfFunctor, doiHopfToSmashFunctor, doiHopfToSmashAction]
    change smashCombineAction H A M.X (smashRestrictActionA H A M.X)
      (dualActionOfCoaction H H' M.X (smashToDoiHopfComodObj H H' A M.X).coaction) =
      γ[(smashMon H A).X,M.X]
    rw [smashToDoiHopfComodObj_coaction, smashToDoiHopfCoaction_def,
      dualActionOfCoaction_dualCoactionOfAction]
    exact smashCombineAction_smashRestrict H A M.X
  let hobj : ∀ M : Mod C (smashMon H A).X,
      (smashToDoiHopfFunctor H H' A ⋙ doiHopfToSmashFunctor H H' A).obj M = M :=
    fun M ↦ mod_eq_of_mod_eq rfl (hmod M)
  refine Functor.ext hobj (fun M N f ↦ ?_)
  ext
  rw [Mod.comp_hom', Mod.comp_hom', mod_eqToHom_hom, mod_eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X)
  simp

/-- `doiHopfToSmashFunctor` followed by `smashToDoiHopfFunctor` is strictly equal to the identity
functor on `DoiHopfMod C H' A`. -/
theorem doiHopfToSmashFunctor_comp_smashToDoiHopfFunctor (H H' A : C) [HopfObj H]
    [ExactPairing H H'] [MonObj A] [ModObj H A] [IsLeftModAlgebra H A] :
    doiHopfToSmashFunctor H H' A ⋙ smashToDoiHopfFunctor H H' A =
      𝟭 (@DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _
        (dualRightComodObj H H' A)) := by
  let _ : HopfObj H' := dualHopfObj H H'
  let _ : RightComodObj H' A := dualRightComodObj H H' A
  have hmod : ∀ M : DoiHopfMod C H' A,
      ((doiHopfToSmashFunctor H H' A ⋙ smashToDoiHopfFunctor H H' A).obj M).mod = M.mod := by
    intro M
    ext
    change @smashRestrictActionA C _ _ _ H A M.X _ _ _ _
      (@smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod (ofDualRightComodObj H H' M.X)
        (doiHopfToSmash_compat H H' A M.X)) = γ[A,M.X]
    exact @smashRestrictActionA_smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod
      (ofDualRightComodObj H H' M.X) (doiHopfToSmash_compat H H' A M.X)
  have hcomod : ∀ M : DoiHopfMod C H' A,
      ((doiHopfToSmashFunctor H H' A ⋙ smashToDoiHopfFunctor H H' A).obj M).comod = M.comod := by
    intro M
    ext
    change (@smashToDoiHopfComodObj C _ _ _ H H' A M.X _ _ _ _ _
      (@smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod (ofDualRightComodObj H H' M.X)
        (doiHopfToSmash_compat H H' A M.X))).coaction = M.comod.coaction
    rw [@smashToDoiHopfComodObj_coaction C _ _ _ H H' A M.X _ _ _ _ _
        (@smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod (ofDualRightComodObj H H' M.X)
          (doiHopfToSmash_compat H H' A M.X)),
      @smashToDoiHopfCoaction_def C _ _ _ H H' A M.X _ _ _ _ _
        (@smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod (ofDualRightComodObj H H' M.X)
          (doiHopfToSmash_compat H H' A M.X)),
      @smashRestrictActionB_smashCombineModObj C _ _ _ H A M.X _ _ _ _ M.mod
        (ofDualRightComodObj H H' M.X) (doiHopfToSmash_compat H H' A M.X),
      ofDualRightComodObj_smul, dualCoactionOfAction_dualActionOfCoaction]
  let hobj : ∀ M : DoiHopfMod C H' A,
      (doiHopfToSmashFunctor H H' A ⋙ smashToDoiHopfFunctor H H' A).obj M = M :=
    fun M ↦ doiHopfMod_eq_of_eq rfl (hmod M) (hcomod M)
  refine Functor.ext hobj (fun M N f ↦ ?_)
  ext
  rw [DoiHopfMod.comp_hom', DoiHopfMod.comp_hom', doiHopfMod_eqToHom_hom, doiHopfMod_eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X)
  simp

/-- Strict isomorphism in `Cat` between `Mod C (smashMon H A).X` and `DoiHopfMod C H' A` for a Hopf
object `H`, an exact pairing `(H, H')`, and a left `H`-module algebra `A` in a symmetric monoidal
category `C`. -/
@[simps]
def smashModIsoDoiHopfMod (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    Cat.of (Mod C (smashMon H A).X) ≅
      Cat.of (@DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _
        (dualRightComodObj H H' A)) where
  hom := (smashToDoiHopfFunctor H H' A).toCatHom
  inv := (doiHopfToSmashFunctor H H' A).toCatHom
  hom_inv_id := Cat.ext (smashToDoiHopfFunctor_comp_doiHopfToSmashFunctor H H' A)
  inv_hom_id := Cat.ext (doiHopfToSmashFunctor_comp_smashToDoiHopfFunctor H H' A)

/-- Specialization of `smashModIsoDoiHopfMod` to a Hopf object `H` admitting a chosen right dual
`Hᘁ`. -/
def smashModIsoDoiHopfModRightDual (H A : C) [HopfObj H] [HasRightDual H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    Cat.of (Mod C (smashMon H A).X) ≅
      Cat.of (@DoiHopfMod C _ _ _ (Hᘁ) A (dualHopfObj H (Hᘁ)).toBimonObj _
        (dualRightComodObj H (Hᘁ) A)) :=
  smashModIsoDoiHopfMod H (Hᘁ) A

/-- Forward morphism of `smashModIsoDoiHopfModRightDual H A`. -/
@[simp]
lemma smashModIsoDoiHopfModRightDual_hom (H A : C) [HopfObj H] [HasRightDual H] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModIsoDoiHopfModRightDual H A).hom = (smashToDoiHopfFunctor H (Hᘁ) A).toCatHom := rfl

/-- Inverse morphism of `smashModIsoDoiHopfModRightDual H A`. -/
@[simp]
lemma smashModIsoDoiHopfModRightDual_inv (H A : C) [HopfObj H] [HasRightDual H] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModIsoDoiHopfModRightDual H A).inv = (doiHopfToSmashFunctor H (Hᘁ) A).toCatHom := rfl

/-- Categorical equivalence between `Mod C (smashMon H A).X` and `DoiHopfMod C H' A`. -/
def smashModEquivDoiHopfMod (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    Mod C (smashMon H A).X ≌
      @DoiHopfMod C _ _ _ H' A (dualHopfObj H H').toBimonObj _ (dualRightComodObj H H' A) :=
  Cat.equivOfIso (smashModIsoDoiHopfMod H H' A)

/-- Forward functor of `smashModEquivDoiHopfMod H H' A`. -/
@[simp]
lemma smashModEquivDoiHopfMod_functor (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModEquivDoiHopfMod H H' A).functor = smashToDoiHopfFunctor H H' A := rfl

/-- Inverse functor of `smashModEquivDoiHopfMod H H' A`. -/
@[simp]
lemma smashModEquivDoiHopfMod_inverse (H H' A : C) [HopfObj H] [ExactPairing H H'] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModEquivDoiHopfMod H H' A).inverse = doiHopfToSmashFunctor H H' A := rfl

/-- Specialization of `smashModEquivDoiHopfMod` to a Hopf object `H` admitting a chosen right dual
`Hᘁ`. -/
def smashModEquivDoiHopfModRightDual (H A : C) [HopfObj H] [HasRightDual H] [MonObj A] [ModObj H A]
    [IsLeftModAlgebra H A] :
    Mod C (smashMon H A).X ≌
      @DoiHopfMod C _ _ _ (Hᘁ) A (dualHopfObj H (Hᘁ)).toBimonObj _
        (dualRightComodObj H (Hᘁ) A) :=
  smashModEquivDoiHopfMod H (Hᘁ) A

/-- Forward functor of `smashModEquivDoiHopfModRightDual H A`. -/
@[simp]
lemma smashModEquivDoiHopfModRightDual_functor (H A : C) [HopfObj H] [HasRightDual H] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModEquivDoiHopfModRightDual H A).functor = smashToDoiHopfFunctor H (Hᘁ) A := rfl

/-- Inverse functor of `smashModEquivDoiHopfModRightDual H A`. -/
@[simp]
lemma smashModEquivDoiHopfModRightDual_inverse (H A : C) [HopfObj H] [HasRightDual H] [MonObj A]
    [ModObj H A] [IsLeftModAlgebra H A] :
    (smashModEquivDoiHopfModRightDual H A).inverse = doiHopfToSmashFunctor H (Hᘁ) A := rfl

end SmashDoiHopfIso

/-! ### 4. Concrete Finite-Projective Witness -/

section Examples

private theorem example_perm3_smashModIsoDoiHopfMod_nonvacuous :
    let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : ModObj H H := HopfObj.adjointModObj H
    have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
    let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
    let _ : RightComodObj (Hᘁ) H := dualRightComodObj H (Hᘁ) H
    have _ : IsRightComodAlgebra (Hᘁ) H := isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
    let M : Mod (ModuleCat ℤ) (smashMon H H).X :=
      (doiHopfToSmashFunctor H (Hᘁ) H).obj (DoiHopfMod.regular (Hᘁ) H)
    ((smashModIsoDoiHopfModRightDual H H).inv ≫ (smashModIsoDoiHopfModRightDual H H).hom) = 𝟙 _ ∧
      @smashRestrictActionB (ModuleCat ℤ) _ _ _ H H M.X _ _ _ _ M.mod ≠
        (ε[H] ▷ M.X) ≫ (λ_ M.X).hom := by
  let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : ModObj H H := HopfObj.adjointModObj H
  have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
  let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
  let _ : RightComodObj (Hᘁ) H := dualRightComodObj H (Hᘁ) H
  have _ : IsRightComodAlgebra (Hᘁ) H := isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
  let M : Mod (ModuleCat ℤ) (smashMon H H).X :=
    (doiHopfToSmashFunctor H (Hᘁ) H).obj (DoiHopfMod.regular (Hᘁ) H)
  refine ⟨(smashModIsoDoiHopfModRightDual H H).inv_hom_id, ?_⟩
  intro htriv
  change @smashRestrictActionB (ModuleCat ℤ) _ _ _ H H H _ _ _ _
    (@smashCombineModObj (ModuleCat ℤ) _ _ _ H H H _ _ _ _
      (ModObj.regular H) (ofDualRightComodObj H (Hᘁ) H)
      (@doiHopfToSmash_compat (ModuleCat ℤ) _ _ _ H (Hᘁ) H H _ _ _ _
        (ModObj.regular H) (dualRightComodObj H (Hᘁ) H) (IsDoiHopfMod.of_regular (Hᘁ) H))) =
      (ε[H] ▷ H) ≫ (λ_ H).hom at htriv
  rw [@smashRestrictActionB_smashCombineModObj (ModuleCat ℤ) _ _ _ H H H _ _ _ _
    (ModObj.regular H) (ofDualRightComodObj H (Hᘁ) H)
    (@doiHopfToSmash_compat (ModuleCat ℤ) _ _ _ H (Hᘁ) H H _ _ _ _
      (ModObj.regular H) (dualRightComodObj H (Hᘁ) H) (IsDoiHopfMod.of_regular (Hᘁ) H)),
    ofDualRightComodObj_smul, dualRightComodObj_coaction,
    dualActionOfCoaction_dualCoactionOfAction, HopfObj.adjointModObj_smul] at htriv
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hval := congrArg (fun f : H ⊗ H ⟶ H ↦
    f (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ))) htriv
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
