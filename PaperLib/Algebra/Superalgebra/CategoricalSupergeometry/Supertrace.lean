module

public import PaperLib.Algebra.Superalgebra.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical

/-!
# Categorical and Linear Supertraces and Superdimensions

This module formalizes parity twists, supertraces, and superdimensions in both preadditive pivotal
monoidal categories and internally `ZMod 2`-graded `R`-modules (superspaces), proved under standard
Lean axioms.

1. **Categorical biproduct and `ZMod 2`-graded pivotal supertraces (`PaperLib.CategoryTheory`)**:
   binary biproduct parity involution `PaperLib.CategoryTheory.biprodParityInvolution`, pivotal and
   spherical categorical supertraces (`PaperLib.CategoryTheory.biprodLeftSupertrace`,
   `PaperLib.CategoryTheory.biprodRightSupertrace`, `PaperLib.CategoryTheory.biprodSupertrace`) and
   superdimensions (`PaperLib.CategoryTheory.biprodLeftSuperdim`,
   `PaperLib.CategoryTheory.biprodRightSuperdim`, `PaperLib.CategoryTheory.biprodSuperdim`),
   diagonal trace expansion, odd vanishing, Koszul supercyclicity, and `GradedObject (ZMod 2) C`
   supertraces (`PaperLib.CategoryTheory.gradedLeftSupertrace`,
   `PaperLib.CategoryTheory.gradedRightSupertrace`).
2. **Module endomorphism supertrace and superdimension (`PaperLib.Superalgebra`)**:
   `R`-linear functional `PaperLib.Superalgebra.supertrace`, diagonal restrictions
   `PaperLib.Superalgebra.diagEnd`, direct-sum product equivalence
   `PaperLib.Superalgebra.toProdLinearEquiv`, integer superdimension
   `PaperLib.Superalgebra.superdim`, finite-free inheritance, diagonal trace expansion, odd
   vanishing, unconditional Koszul supercyclicity and supercommutator vanishing across all
   parities, mixed-parity composition vanishing, conjugation invariance under parity-preserving
   linear equivalences, and `[Nontrivial]` separation witnesses on `R × R` and `ℤ × ℤ`.

## Main definitions

- `PaperLib.CategoryTheory.biprodParityInvolution`,
  `PaperLib.CategoryTheory.biprodParityInvolutionIso`: parity involution on a binary biproduct
  `X₀ ⊞ X₁`.
- `PaperLib.CategoryTheory.biprodLeftSupertrace`,
  `PaperLib.CategoryTheory.biprodRightSupertrace`, `PaperLib.CategoryTheory.biprodSupertrace`,
  `PaperLib.CategoryTheory.biprodLeftSuperdim`, `PaperLib.CategoryTheory.biprodRightSuperdim`,
  `PaperLib.CategoryTheory.biprodSuperdim`: pivotal and spherical biproduct supertraces and
  superdimensions.
- `PaperLib.CategoryTheory.gradedLeftSupertrace`,
  `PaperLib.CategoryTheory.gradedRightSupertrace`, `PaperLib.CategoryTheory.gradedLeftSuperdim`,
  `PaperLib.CategoryTheory.gradedRightSuperdim`: `ZMod 2`-graded pivotal supertraces and
  superdimensions.
- `PaperLib.Superalgebra.toProdLinearEquiv`, `PaperLib.Superalgebra.diagEnd`,
  `PaperLib.Superalgebra.prodGradingZeroEquiv`, `PaperLib.Superalgebra.prodGradingOneEquiv`,
  `PaperLib.Superalgebra.supertrace`, `PaperLib.Superalgebra.superdim`: superspace decomposition,
  diagonal endomorphisms, linear supertrace functional, and integer superdimension.

## Main results

- `PaperLib.CategoryTheory.biprodLeftSupertrace_eq_sub`,
  `PaperLib.CategoryTheory.biprodRightSupertrace_eq_sub`,
  `PaperLib.CategoryTheory.biprodSupertrace_eq_sub`,
  `PaperLib.CategoryTheory.biprodLeftSupertrace_eq_zero_of_diag_eq_zero`,
  `PaperLib.CategoryTheory.biprodLeftSupertrace_comp_of_even`,
  `PaperLib.CategoryTheory.biprodLeftSupertrace_comp_of_odd`: diagonal expansion, odd vanishing,
  and Koszul supercyclicity in pivotal and spherical categories.
- `PaperLib.Superalgebra.supertrace_eq_sub_trace_diagEnd`, `PaperLib.Superalgebra.supertrace_id`,
  `PaperLib.Superalgebra.supertrace_prodGrading_prodMap`,
  `PaperLib.Superalgebra.superdim_prodGrading`: diagonal trace expansion and direct-product
  splitting.
- `PaperLib.Superalgebra.supertrace_eq_zero_of_isHomogeneous_one`,
  `PaperLib.Superalgebra.supertrace_eq_zero_of_isHomogeneous_one_of_invertible_two`,
  `PaperLib.Superalgebra.supertrace_comp_of_isHomogeneous`,
  `PaperLib.Superalgebra.supertrace_supercommutator`,
  `PaperLib.Superalgebra.supertrace_comp_eq_zero_of_ne`,
  `PaperLib.Superalgebra.supertrace_conj_of_map_mem`: odd vanishing, unconditional Koszul
  supercyclicity and supercommutator vanishing, and parity-preserving conjugation invariance.
- `PaperLib.Superalgebra.id_prod_ne_zero_and_supertrace_eq_zero`,
  `PaperLib.Superalgebra.supertrace_supercommutator_prodComm_int`,
  `PaperLib.Superalgebra.supertrace_proj_zero_prodGrading_int`: `[Nontrivial]` and `ℤ × ℤ`
  separation witnesses.

## Implementation notes

- Notice that `PaperLib.Superalgebra.superdim` needs no `[Module.Free]` or `[Module.Finite]`
  assumptions in its signature because `Module.finrank` is defined unconditionally, agreeing with
  the rank difference whenever both pieces are finite free.

## References

- F. A. Berezin (1987), *Introduction to Superanalysis*, Mathematical Physics and Applied
  Mathematics 9, D. Reidel Publishing Co., Dordrecht, `doi:10.1007/978-94-017-1963-6`.
- P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik (2015), *Tensor Categories*, Mathematical
  Surveys and Monographs 205, American Mathematical Society, `doi:10.1090/surv/205`,
  `ISBN 978-1-4704-3441-0`.
- D. A. Leites (1980), *Introduction to the theory of supermanifolds*, Russian Mathematical Surveys
  35, 1–64, `doi:10.1070/rm1980v035n01abeh001545`.
- V. S. Varadarajan (2004), *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture
  Notes in Mathematics 11, American Mathematical Society, `doi:10.1090/cln/011`.

## Tags

supertrace, superdimension, parity involution, pivotal category, spherical category, graded module,
supercommutator
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Superalgebra TauCeti

universe v u

namespace PaperLib

namespace CategoryTheory

/-! ### Binary biproduct parity involution and block homogeneity -/

section BiprodParityInvolution
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The parity involution `𝟙 X₀ ⊞ (-𝟙 X₁)` on a binary biproduct `X₀ ⊞ X₁`. -/
@[expose] noncomputable def biprodParityInvolution (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁ := biprod.map (𝟙 X₀) (-𝟙 X₁)

/-- Definitional unfolding of `biprodParityInvolution X₀ X₁`. -/
theorem biprodParityInvolution_def (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodParityInvolution X₀ X₁ = biprod.map (𝟙 X₀) (-𝟙 X₁) := rfl

/-- `biprodParityInvolution` fixes the even summand inclusion `biprod.inl`. -/
@[reassoc (attr := simp), grind =]
theorem inl_biprodParityInvolution (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprod.inl ≫ biprodParityInvolution X₀ X₁ = biprod.inl := by simp [biprodParityInvolution_def]

/-- `biprodParityInvolution` negates the odd summand inclusion `biprod.inr`. -/
@[reassoc (attr := simp), grind =]
theorem inr_biprodParityInvolution (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprod.inr ≫ biprodParityInvolution X₀ X₁ = -biprod.inr := by simp [biprodParityInvolution_def]

/-- `biprodParityInvolution` fixes the even summand projection `biprod.fst`. -/
@[reassoc (attr := simp), grind =]
theorem biprodParityInvolution_fst (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodParityInvolution X₀ X₁ ≫ biprod.fst = biprod.fst := by simp [biprodParityInvolution_def]

/-- `biprodParityInvolution` negates the odd summand projection `biprod.snd`. -/
@[reassoc (attr := simp), grind =]
theorem biprodParityInvolution_snd (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodParityInvolution X₀ X₁ ≫ biprod.snd = -biprod.snd := by simp [biprodParityInvolution_def]

/-- The binary biproduct parity involution squares to the identity morphism. -/
@[reassoc (attr := simp), grind =]
theorem biprodParityInvolution_comp_self (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodParityInvolution X₀ X₁ ≫ biprodParityInvolution X₀ X₁ = 𝟙 (X₀ ⊞ X₁) := by ext <;> simp

/-- The binary biproduct parity involution bundled as an involutive isomorphism. -/
@[expose, simps]
noncomputable def biprodParityInvolutionIso (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    X₀ ⊞ X₁ ≅ X₀ ⊞ X₁ where
  hom := biprodParityInvolution X₀ X₁
  inv := biprodParityInvolution X₀ X₁
  hom_inv_id := biprodParityInvolution_comp_self X₀ X₁
  inv_hom_id := biprodParityInvolution_comp_self X₀ X₁

/-- `biprodParityInvolutionIso` is self-inverse. -/
@[simp, grind =] theorem biprodParityInvolutionIso_symm (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    (biprodParityInvolutionIso X₀ X₁).symm = biprodParityInvolutionIso X₀ X₁ := rfl

/-- A morphism with vanishing off-diagonal blocks commutes with `biprodParityInvolution`. -/
theorem biprodParityInvolution_comp_of_offDiag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (h₀₁ : biprod.inl ≫ f ≫ biprod.snd = 0) (h₁₀ : biprod.inr ≫ f ≫ biprod.fst = 0) :
    biprodParityInvolution X₀ X₁ ≫ f = f ≫ biprodParityInvolution Y₀ Y₁ := by
  ext <;> simp [h₀₁, h₁₀]

/-- A morphism with vanishing diagonal blocks anticommutes with `biprodParityInvolution`. -/
theorem biprodParityInvolution_comp_of_diag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (h₀₀ : biprod.inl ≫ f ≫ biprod.fst = 0) (h₁₁ : biprod.inr ≫ f ≫ biprod.snd = 0) :
    biprodParityInvolution X₀ X₁ ≫ f = -(f ≫ biprodParityInvolution Y₀ Y₁) := by
  ext <;> simp [h₀₀, h₁₁]

end BiprodParityInvolution

/-! ### Categorical pivotal and spherical supertraces on binary biproducts -/

section BiprodSupertraceDefs
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C]

/-- The categorical left supertrace `leftTrace (biprodParityInvolution X₀ X₁ ≫ f)`. -/
@[expose] noncomputable def biprodLeftSupertrace {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : 𝟙_ C ⟶ 𝟙_ C := leftTrace (biprodParityInvolution X₀ X₁ ≫ f)

/-- Definitional unfolding of `biprodLeftSupertrace f`. -/
theorem biprodLeftSupertrace_def {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodLeftSupertrace f = leftTrace (biprodParityInvolution X₀ X₁ ≫ f) := rfl

/-- Cyclicity of `leftTrace` moves `biprodParityInvolution` to the right. -/
theorem biprodLeftSupertrace_eq_leftTrace_comp {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodLeftSupertrace f = leftTrace (f ≫ biprodParityInvolution X₀ X₁) :=
  leftTrace_comm (biprodParityInvolution X₀ X₁) f

/-- The categorical right supertrace `rightTrace (f ≫ biprodParityInvolution X₀ X₁)`. -/
@[expose] noncomputable def biprodRightSupertrace {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : 𝟙_ C ⟶ 𝟙_ C := rightTrace (f ≫ biprodParityInvolution X₀ X₁)

/-- Definitional unfolding of `biprodRightSupertrace f`. -/
theorem biprodRightSupertrace_def {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodRightSupertrace f = rightTrace (f ≫ biprodParityInvolution X₀ X₁) := rfl

/-- Cyclicity of `rightTrace` moves `biprodParityInvolution` to the left. -/
theorem biprodRightSupertrace_eq_rightTrace_comp {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodRightSupertrace f = rightTrace (biprodParityInvolution X₀ X₁ ≫ f) :=
  rightTrace_comm f (biprodParityInvolution X₀ X₁)

/-- The categorical left superdimension `biprodLeftSupertrace (𝟙 (X₀ ⊞ X₁))` of `(X₀, X₁)`. -/
@[expose] noncomputable def biprodLeftSuperdim (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    𝟙_ C ⟶ 𝟙_ C :=
  biprodLeftSupertrace (𝟙 (X₀ ⊞ X₁))

/-- Definitional unfolding of `biprodLeftSuperdim X₀ X₁`. -/
theorem biprodLeftSuperdim_def (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodLeftSuperdim X₀ X₁ = biprodLeftSupertrace (𝟙 (X₀ ⊞ X₁)) := rfl

/-- The categorical left supertrace of `𝟙 (X₀ ⊞ X₁)` equals `biprodLeftSuperdim X₀ X₁`. -/
@[simp, grind =] theorem biprodLeftSupertrace_id (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodLeftSupertrace (𝟙 (X₀ ⊞ X₁)) = biprodLeftSuperdim X₀ X₁ := rfl

/-- The categorical right superdimension `biprodRightSupertrace (𝟙 (X₀ ⊞ X₁))` of `(X₀, X₁)`. -/
@[expose] noncomputable def biprodRightSuperdim (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    𝟙_ C ⟶ 𝟙_ C :=
  biprodRightSupertrace (𝟙 (X₀ ⊞ X₁))

/-- Definitional unfolding of `biprodRightSuperdim X₀ X₁`. -/
theorem biprodRightSuperdim_def (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodRightSuperdim X₀ X₁ = biprodRightSupertrace (𝟙 (X₀ ⊞ X₁)) := rfl

/-- The categorical right supertrace of `𝟙 (X₀ ⊞ X₁)` equals `biprodRightSuperdim X₀ X₁`. -/
@[simp, grind =] theorem biprodRightSupertrace_id (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodRightSupertrace (𝟙 (X₀ ⊞ X₁)) = biprodRightSuperdim X₀ X₁ := rfl

/-- Categorical left supercyclicity for a parity-commuting morphism `f` between binary
biproducts. -/
theorem biprodLeftSupertrace_comp_of_even {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁)
    (hf : biprodParityInvolution X₀ X₁ ≫ f = f ≫ biprodParityInvolution Y₀ Y₁) :
    biprodLeftSupertrace (f ≫ g) = biprodLeftSupertrace (g ≫ f) := by
  rw [biprodLeftSupertrace_def, biprodLeftSupertrace_def, ← Category.assoc, hf, Category.assoc,
    leftTrace_comm, Category.assoc]

/-- Categorical right supercyclicity for a parity-commuting morphism `f` between binary
biproducts. -/
theorem biprodRightSupertrace_comp_of_even {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁)
    (hf : biprodParityInvolution X₀ X₁ ≫ f = f ≫ biprodParityInvolution Y₀ Y₁) :
    biprodRightSupertrace (f ≫ g) = biprodRightSupertrace (g ≫ f) := by
  rw [biprodRightSupertrace_eq_rightTrace_comp, biprodRightSupertrace_eq_rightTrace_comp,
    ← Category.assoc, hf, Category.assoc, rightTrace_comm, Category.assoc]

/-- Block-even left Koszul supercyclicity on binary biproducts. -/
theorem biprodLeftSupertrace_comp_of_offDiag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁) (h₀₁ : biprod.inl ≫ f ≫ biprod.snd = 0)
    (h₁₀ : biprod.inr ≫ f ≫ biprod.fst = 0) :
    biprodLeftSupertrace (f ≫ g) = biprodLeftSupertrace (g ≫ f) :=
  biprodLeftSupertrace_comp_of_even g (biprodParityInvolution_comp_of_offDiag_eq_zero h₀₁ h₁₀)

/-- Block-even right Koszul supercyclicity on binary biproducts. -/
theorem biprodRightSupertrace_comp_of_offDiag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁) (h₀₁ : biprod.inl ≫ f ≫ biprod.snd = 0)
    (h₁₀ : biprod.inr ≫ f ≫ biprod.fst = 0) :
    biprodRightSupertrace (f ≫ g) = biprodRightSupertrace (g ≫ f) :=
  biprodRightSupertrace_comp_of_even g (biprodParityInvolution_comp_of_offDiag_eq_zero h₀₁ h₁₀)

end BiprodSupertraceDefs

section BiprodSupertraceLinear
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C]

/-- The categorical left supertrace of the zero endomorphism vanishes. -/
@[simp, grind =] theorem biprodLeftSupertrace_zero (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodLeftSupertrace (0 : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) = 0 := by simp [biprodLeftSupertrace_def]

/-- The categorical right supertrace of the zero endomorphism vanishes. -/
@[simp, grind =] theorem biprodRightSupertrace_zero (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodRightSupertrace (0 : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) = 0 := by simp [biprodRightSupertrace_def]

variable [MonoidalPreadditive C]
/-- Additivity of `biprodLeftSupertrace`. -/
@[simp, grind =] theorem biprodLeftSupertrace_add {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f g : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodLeftSupertrace (f + g) = biprodLeftSupertrace f + biprodLeftSupertrace g := by
  rw [biprodLeftSupertrace_def, Preadditive.comp_add, leftTrace_add]; rfl

/-- Additivity of `biprodRightSupertrace`. -/
@[simp, grind =] theorem biprodRightSupertrace_add {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f g : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodRightSupertrace (f + g) = biprodRightSupertrace f + biprodRightSupertrace g := by
  rw [biprodRightSupertrace_def, Preadditive.add_comp, rightTrace_add]; rfl

/-- `biprodLeftSupertrace` commutes with negation. -/
@[simp, grind =] theorem biprodLeftSupertrace_neg {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodLeftSupertrace (-f) = -biprodLeftSupertrace f := by
  rw [biprodLeftSupertrace_def, Preadditive.comp_neg, leftTrace_neg]; rfl

/-- `biprodRightSupertrace` commutes with negation. -/
@[simp, grind =] theorem biprodRightSupertrace_neg {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodRightSupertrace (-f) = -biprodRightSupertrace f := by
  rw [biprodRightSupertrace_def, Preadditive.neg_comp, rightTrace_neg]; rfl

/-- `biprodLeftSupertrace` preserves subtraction. -/
@[simp, grind =] theorem biprodLeftSupertrace_sub {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f g : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodLeftSupertrace (f - g) = biprodLeftSupertrace f - biprodLeftSupertrace g := by
  rw [sub_eq_add_neg, biprodLeftSupertrace_add, biprodLeftSupertrace_neg, ← sub_eq_add_neg]

/-- `biprodRightSupertrace` preserves subtraction. -/
@[simp, grind =] theorem biprodRightSupertrace_sub {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f g : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodRightSupertrace (f - g) = biprodRightSupertrace f - biprodRightSupertrace g := by
  rw [sub_eq_add_neg, biprodRightSupertrace_add, biprodRightSupertrace_neg, ← sub_eq_add_neg]

/-- `R`-linearity of `biprodLeftSupertrace` in an `R`-linear monoidal category. -/
@[simp, grind =] theorem biprodLeftSupertrace_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (r : R) (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodLeftSupertrace (r • f) = r • biprodLeftSupertrace f := by
  rw [biprodLeftSupertrace_def, Linear.comp_smul, leftTrace_smul]; rfl

/-- `R`-linearity of `biprodRightSupertrace` in an `R`-linear monoidal category. -/
@[simp, grind =] theorem biprodRightSupertrace_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (r : R) (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodRightSupertrace (r • f) = r • biprodRightSupertrace f := by
  rw [biprodRightSupertrace_def, Linear.smul_comp, rightTrace_smul]; rfl

/-- Diagonal expansion of the categorical left supertrace on `X₀ ⊞ X₁`. -/
theorem biprodLeftSupertrace_eq_sub {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodLeftSupertrace f =
      leftTrace (biprod.inl ≫ f ≫ biprod.fst) - leftTrace (biprod.inr ≫ f ≫ biprod.snd) := by
  rw [biprodLeftSupertrace_def, leftTrace_biprod]; simp [sub_eq_add_neg]

/-- Diagonal expansion of the categorical right supertrace on `X₀ ⊞ X₁`. -/
theorem biprodRightSupertrace_eq_sub {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodRightSupertrace f =
      rightTrace (biprod.inl ≫ f ≫ biprod.fst) - rightTrace (biprod.inr ≫ f ≫ biprod.snd) := by
  rw [biprodRightSupertrace_def, rightTrace_biprod]; simp [sub_eq_add_neg]

/-- `biprodLeftSupertrace` of a diagonal biproduct map `biprod.map f₀ f₁` is
`leftTrace f₀ - leftTrace f₁`. -/
@[simp, grind =] theorem biprodLeftSupertrace_map {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f₀ : X₀ ⟶ X₀) (f₁ : X₁ ⟶ X₁) :
    biprodLeftSupertrace (biprod.map f₀ f₁) = leftTrace f₀ - leftTrace f₁ := by
  rw [biprodLeftSupertrace_eq_sub]; simp

/-- `biprodRightSupertrace` of a diagonal biproduct map `biprod.map f₀ f₁` is
`rightTrace f₀ - rightTrace f₁`. -/
@[simp, grind =] theorem biprodRightSupertrace_map {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f₀ : X₀ ⟶ X₀) (f₁ : X₁ ⟶ X₁) :
    biprodRightSupertrace (biprod.map f₀ f₁) = rightTrace f₀ - rightTrace f₁ := by
  rw [biprodRightSupertrace_eq_sub]; simp

/-- The categorical left superdimension of `(X₀, X₁)` equals `leftDim X₀ - leftDim X₁`. -/
@[simp, grind =] theorem biprodLeftSuperdim_eq_sub (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodLeftSuperdim X₀ X₁ = leftDim X₀ - leftDim X₁ := by
  rw [biprodLeftSuperdim_def, biprodLeftSupertrace_eq_sub]; simp

/-- The categorical right superdimension of `(X₀, X₁)` equals `rightDim X₀ - rightDim X₁`. -/
@[simp, grind =] theorem biprodRightSuperdim_eq_sub (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodRightSuperdim X₀ X₁ = rightDim X₀ - rightDim X₁ := by
  rw [biprodRightSuperdim_def, biprodRightSupertrace_eq_sub]; simp

/-- Off-diagonal (odd) endomorphisms of `X₀ ⊞ X₁` have vanishing categorical left supertrace. -/
theorem biprodLeftSupertrace_eq_zero_of_diag_eq_zero {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    {f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁} (h₀ : biprod.inl ≫ f ≫ biprod.fst = 0)
    (h₁ : biprod.inr ≫ f ≫ biprod.snd = 0) : biprodLeftSupertrace f = 0 := by
  rw [biprodLeftSupertrace_eq_sub, h₀, h₁, leftTrace_zero, leftTrace_zero, sub_self]

/-- Off-diagonal (odd) endomorphisms of `X₀ ⊞ X₁` have vanishing categorical right supertrace. -/
theorem biprodRightSupertrace_eq_zero_of_diag_eq_zero {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    {f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁} (h₀ : biprod.inl ≫ f ≫ biprod.fst = 0)
    (h₁ : biprod.inr ≫ f ≫ biprod.snd = 0) : biprodRightSupertrace f = 0 := by
  rw [biprodRightSupertrace_eq_sub, h₀, h₁, rightTrace_zero, rightTrace_zero, sub_self]

/-- Categorical left Koszul supercyclicity for a parity-anticommuting morphism `f`. -/
theorem biprodLeftSupertrace_comp_of_odd {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁)
    (hf : biprodParityInvolution X₀ X₁ ≫ f = -(f ≫ biprodParityInvolution Y₀ Y₁)) :
    biprodLeftSupertrace (f ≫ g) = -biprodLeftSupertrace (g ≫ f) := by
  rw [biprodLeftSupertrace_def, biprodLeftSupertrace_def, ← Category.assoc, hf,
    Preadditive.neg_comp, leftTrace_neg, Category.assoc, leftTrace_comm, Category.assoc]

/-- Categorical right Koszul supercyclicity for a parity-anticommuting morphism `f`. -/
theorem biprodRightSupertrace_comp_of_odd {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁)
    (hf : biprodParityInvolution X₀ X₁ ≫ f = -(f ≫ biprodParityInvolution Y₀ Y₁)) :
    biprodRightSupertrace (f ≫ g) = -biprodRightSupertrace (g ≫ f) := by
  rw [biprodRightSupertrace_eq_rightTrace_comp, biprodRightSupertrace_eq_rightTrace_comp,
    ← Category.assoc, hf, Preadditive.neg_comp, rightTrace_neg, Category.assoc, rightTrace_comm,
    Category.assoc]

/-- Block-odd left Koszul supercyclicity on binary biproducts. -/
theorem biprodLeftSupertrace_comp_of_diag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁) (h₀₀ : biprod.inl ≫ f ≫ biprod.fst = 0)
    (h₁₁ : biprod.inr ≫ f ≫ biprod.snd = 0) :
    biprodLeftSupertrace (f ≫ g) = -biprodLeftSupertrace (g ≫ f) :=
  biprodLeftSupertrace_comp_of_odd g (biprodParityInvolution_comp_of_diag_eq_zero h₀₀ h₁₁)

/-- Block-odd right Koszul supercyclicity on binary biproducts. -/
theorem biprodRightSupertrace_comp_of_diag_eq_zero {X₀ X₁ Y₀ Y₁ : C}
    [HasBinaryBiproduct X₀ X₁] [HasBinaryBiproduct Y₀ Y₁] {f : X₀ ⊞ X₁ ⟶ Y₀ ⊞ Y₁}
    (g : Y₀ ⊞ Y₁ ⟶ X₀ ⊞ X₁) (h₀₀ : biprod.inl ≫ f ≫ biprod.fst = 0)
    (h₁₁ : biprod.inr ≫ f ≫ biprod.snd = 0) :
    biprodRightSupertrace (f ≫ g) = -biprodRightSupertrace (g ≫ f) :=
  biprodRightSupertrace_comp_of_odd g (biprodParityInvolution_comp_of_diag_eq_zero h₀₀ h₁₁)

end BiprodSupertraceLinear

section BiprodSphericalSupertrace
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [Preadditive C]

/-- In a spherical preadditive monoidal category, the categorical supertrace of
`f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁` is the common value of its left and right supertraces. -/
@[expose] noncomputable def biprodSupertrace {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : 𝟙_ C ⟶ 𝟙_ C := trace (biprodParityInvolution X₀ X₁ ≫ f)

/-- Definitional unfolding of `biprodSupertrace f`. -/
theorem biprodSupertrace_def {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodSupertrace f = trace (biprodParityInvolution X₀ X₁ ≫ f) := rfl

/-- `biprodSupertrace` agrees with `biprodLeftSupertrace`. -/
theorem biprodSupertrace_eq_biprodLeftSupertrace {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodSupertrace f = biprodLeftSupertrace f := by
  rw [biprodSupertrace_def, trace_eq_leftTrace, biprodLeftSupertrace_def]

/-- `biprodSupertrace` agrees with `biprodRightSupertrace`. -/
theorem biprodSupertrace_eq_biprodRightSupertrace {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) : biprodSupertrace f = biprodRightSupertrace f := by
  rw [biprodSupertrace_def, trace_eq_rightTrace, biprodRightSupertrace_eq_rightTrace_comp]

/-- The spherical superdimension of `(X₀, X₁)` in a spherical preadditive monoidal category. -/
@[expose] noncomputable def biprodSuperdim (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    𝟙_ C ⟶ 𝟙_ C :=
  biprodSupertrace (𝟙 (X₀ ⊞ X₁))

/-- Definitional unfolding of `biprodSuperdim X₀ X₁`. -/
theorem biprodSuperdim_def (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodSuperdim X₀ X₁ = biprodSupertrace (𝟙 (X₀ ⊞ X₁)) := rfl

/-- The spherical supertrace of `𝟙 (X₀ ⊞ X₁)` equals `biprodSuperdim X₀ X₁`. -/
@[simp, grind =] theorem biprodSupertrace_id (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodSupertrace (𝟙 (X₀ ⊞ X₁)) = biprodSuperdim X₀ X₁ := rfl

section MonoidalPreadditive
variable [MonoidalPreadditive C]

/-- Diagonal expansion of the spherical supertrace on `X₀ ⊞ X₁`. -/
theorem biprodSupertrace_eq_sub {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁] (f : X₀ ⊞ X₁ ⟶ X₀ ⊞ X₁) :
    biprodSupertrace f =
      trace (biprod.inl ≫ f ≫ biprod.fst) - trace (biprod.inr ≫ f ≫ biprod.snd) := by
  rw [biprodSupertrace_eq_biprodLeftSupertrace, biprodLeftSupertrace_eq_sub,
    trace_eq_leftTrace, trace_eq_leftTrace]

/-- The spherical supertrace of `biprod.map f₀ f₁` equals `trace f₀ - trace f₁`. -/
@[simp, grind =] theorem biprodSupertrace_map {X₀ X₁ : C} [HasBinaryBiproduct X₀ X₁]
    (f₀ : X₀ ⟶ X₀) (f₁ : X₁ ⟶ X₁) :
    biprodSupertrace (biprod.map f₀ f₁) = trace f₀ - trace f₁ := by
  rw [biprodSupertrace_eq_sub]; simp

/-- The spherical superdimension of `(X₀, X₁)` equals `quantumDim X₀ - quantumDim X₁`. -/
@[simp, grind =] theorem biprodSuperdim_eq_sub (X₀ X₁ : C) [HasBinaryBiproduct X₀ X₁] :
    biprodSuperdim X₀ X₁ = quantumDim X₀ - quantumDim X₁ := by
  rw [biprodSuperdim_def, biprodSupertrace_eq_sub]; simp

end MonoidalPreadditive

end BiprodSphericalSupertrace

/-! ### Graded pivotal and spherical supertraces on `GradedObject (ZMod 2) C` -/

section GradedSupertrace
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] [Preadditive C]

/-- The graded left supertrace `leftTrace (f 0) - leftTrace (f 1)` on `GradedObject (ZMod 2) C`. -/
@[expose] noncomputable def gradedLeftSupertrace {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  leftTrace (f 0) - leftTrace (f 1)

/-- Definitional unfolding of `gradedLeftSupertrace f`. -/
theorem gradedLeftSupertrace_def {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    gradedLeftSupertrace f = leftTrace (f 0) - leftTrace (f 1) := rfl

/-- The graded right supertrace `rightTrace (f 0) - rightTrace (f 1)` on `GradedObject (ZMod 2)
C`. -/
@[expose] noncomputable def gradedRightSupertrace {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  rightTrace (f 0) - rightTrace (f 1)

/-- Definitional unfolding of `gradedRightSupertrace f`. -/
theorem gradedRightSupertrace_def {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    gradedRightSupertrace f = rightTrace (f 0) - rightTrace (f 1) := rfl

/-- Graded left superdimension `leftDim (X 0) - leftDim (X 1)` of `X : GradedObject (ZMod 2) C`. -/
@[expose] noncomputable def gradedLeftSuperdim (X : GradedObject (ZMod 2) C) : 𝟙_ C ⟶ 𝟙_ C :=
  leftDim (X 0) - leftDim (X 1)

/-- Definitional unfolding of `gradedLeftSuperdim X`. -/
theorem gradedLeftSuperdim_def (X : GradedObject (ZMod 2) C) :
    gradedLeftSuperdim X = leftDim (X 0) - leftDim (X 1) := rfl

/-- The graded left supertrace of `𝟙 X` equals `gradedLeftSuperdim X`. -/
@[simp, grind =] theorem gradedLeftSupertrace_id (X : GradedObject (ZMod 2) C) :
    gradedLeftSupertrace (𝟙 X) = gradedLeftSuperdim X := by
  simp [gradedLeftSupertrace_def, gradedLeftSuperdim_def]

/-- Graded right superdimension `rightDim (X 0) - rightDim (X 1)` of
`X : GradedObject (ZMod 2) C`. -/
@[expose] noncomputable def gradedRightSuperdim (X : GradedObject (ZMod 2) C) : 𝟙_ C ⟶ 𝟙_ C :=
  rightDim (X 0) - rightDim (X 1)

/-- Definitional unfolding of `gradedRightSuperdim X`. -/
theorem gradedRightSuperdim_def (X : GradedObject (ZMod 2) C) :
    gradedRightSuperdim X = rightDim (X 0) - rightDim (X 1) := rfl

/-- The graded right supertrace of `𝟙 X` equals `gradedRightSuperdim X`. -/
@[simp, grind =] theorem gradedRightSupertrace_id (X : GradedObject (ZMod 2) C) :
    gradedRightSupertrace (𝟙 X) = gradedRightSuperdim X := by
  simp [gradedRightSupertrace_def, gradedRightSuperdim_def]

/-- Cyclicity of `gradedLeftSupertrace` for degree-preserving morphisms. -/
theorem gradedLeftSupertrace_comm {X Y : GradedObject (ZMod 2) C} (f : X ⟶ Y) (g : Y ⟶ X) :
    gradedLeftSupertrace (f ≫ g) = gradedLeftSupertrace (g ≫ f) := by
  simp only [gradedLeftSupertrace_def, GradedObject.categoryOfGradedObjects_comp, leftTrace_comm]

/-- Cyclicity of `gradedRightSupertrace` for degree-preserving morphisms. -/
theorem gradedRightSupertrace_comm {X Y : GradedObject (ZMod 2) C} (f : X ⟶ Y) (g : Y ⟶ X) :
    gradedRightSupertrace (f ≫ g) = gradedRightSupertrace (g ≫ f) := by
  simp only [gradedRightSupertrace_def, GradedObject.categoryOfGradedObjects_comp, rightTrace_comm]

section GradedLinear

/-- The graded left supertrace of the zero morphism vanishes. -/
@[simp, grind =] theorem gradedLeftSupertrace_zero (X : GradedObject (ZMod 2) C) :
    gradedLeftSupertrace (0 : X ⟶ X) = 0 := by simp [gradedLeftSupertrace_def]

/-- The graded right supertrace of the zero morphism vanishes. -/
@[simp, grind =] theorem gradedRightSupertrace_zero (X : GradedObject (ZMod 2) C) :
    gradedRightSupertrace (0 : X ⟶ X) = 0 := by simp [gradedRightSupertrace_def]

variable [MonoidalPreadditive C]
/-- Additivity of `gradedLeftSupertrace`. -/
@[simp, grind =] theorem gradedLeftSupertrace_add {X : GradedObject (ZMod 2) C} (f g : X ⟶ X) :
    gradedLeftSupertrace (f + g) = gradedLeftSupertrace f + gradedLeftSupertrace g := by
  simp only [gradedLeftSupertrace_def, GradedObject.add_apply, leftTrace_add]; abel

/-- Additivity of `gradedRightSupertrace`. -/
@[simp, grind =] theorem gradedRightSupertrace_add {X : GradedObject (ZMod 2) C} (f g : X ⟶ X) :
    gradedRightSupertrace (f + g) = gradedRightSupertrace f + gradedRightSupertrace g := by
  simp only [gradedRightSupertrace_def, GradedObject.add_apply, rightTrace_add]; abel

/-- `gradedLeftSupertrace` commutes with negation. -/
@[simp, grind =] theorem gradedLeftSupertrace_neg {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    gradedLeftSupertrace (-f) = -gradedLeftSupertrace f := by
  simp only [gradedLeftSupertrace_def, GradedObject.neg_apply, leftTrace_neg]; abel

/-- `gradedRightSupertrace` commutes with negation. -/
@[simp, grind =] theorem gradedRightSupertrace_neg {X : GradedObject (ZMod 2) C} (f : X ⟶ X) :
    gradedRightSupertrace (-f) = -gradedRightSupertrace f := by
  simp only [gradedRightSupertrace_def, GradedObject.neg_apply, rightTrace_neg]; abel

/-- `gradedLeftSupertrace` preserves subtraction. -/
@[simp, grind =] theorem gradedLeftSupertrace_sub {X : GradedObject (ZMod 2) C} (f g : X ⟶ X) :
    gradedLeftSupertrace (f - g) = gradedLeftSupertrace f - gradedLeftSupertrace g := by
  simp only [gradedLeftSupertrace_def, GradedObject.sub_apply, leftTrace_sub]; abel

/-- `gradedRightSupertrace` preserves subtraction. -/
@[simp, grind =] theorem gradedRightSupertrace_sub {X : GradedObject (ZMod 2) C} (f g : X ⟶ X) :
    gradedRightSupertrace (f - g) = gradedRightSupertrace f - gradedRightSupertrace g := by
  simp only [gradedRightSupertrace_def, GradedObject.sub_apply, rightTrace_sub]; abel

/-- `R`-linearity of `gradedLeftSupertrace` in an `R`-linear monoidal category. -/
@[simp, grind =] theorem gradedLeftSupertrace_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] {X : GradedObject (ZMod 2) C} (r : R) (f : X ⟶ X) :
    gradedLeftSupertrace (r • f) = r • gradedLeftSupertrace f := by
  simp only [gradedLeftSupertrace_def, GradedObject.smul_apply, leftTrace_smul, smul_sub]

/-- `R`-linearity of `gradedRightSupertrace` in an `R`-linear monoidal category. -/
@[simp, grind =] theorem gradedRightSupertrace_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] {X : GradedObject (ZMod 2) C} (r : R) (f : X ⟶ X) :
    gradedRightSupertrace (r • f) = r • gradedRightSupertrace f := by
  simp only [gradedRightSupertrace_def, GradedObject.smul_apply, rightTrace_smul, smul_sub]

/-- Compatibility of `biprodLeftSupertrace` and `gradedLeftSupertrace` on
`biprod.map (f 0) (f 1)`. -/
theorem biprodLeftSupertrace_map_eq_gradedLeftSupertrace {X : GradedObject (ZMod 2) C}
    [HasBinaryBiproduct (X 0) (X 1)] (f : X ⟶ X) :
    biprodLeftSupertrace (biprod.map (f 0) (f 1)) = gradedLeftSupertrace f :=
  biprodLeftSupertrace_map (f 0) (f 1)

/-- Compatibility of `biprodRightSupertrace` and `gradedRightSupertrace` on
`biprod.map (f 0) (f 1)`. -/
theorem biprodRightSupertrace_map_eq_gradedRightSupertrace {X : GradedObject (ZMod 2) C}
    [HasBinaryBiproduct (X 0) (X 1)] (f : X ⟶ X) :
    biprodRightSupertrace (biprod.map (f 0) (f 1)) = gradedRightSupertrace f :=
  biprodRightSupertrace_map (f 0) (f 1)

/-- Compatibility of `biprodLeftSuperdim` and `gradedLeftSuperdim` on
`X : GradedObject (ZMod 2) C`. -/
theorem biprodLeftSuperdim_eq_gradedLeftSuperdim (X : GradedObject (ZMod 2) C)
    [HasBinaryBiproduct (X 0) (X 1)] : biprodLeftSuperdim (X 0) (X 1) = gradedLeftSuperdim X :=
  biprodLeftSuperdim_eq_sub (X 0) (X 1)

/-- Compatibility of `biprodRightSuperdim` and `gradedRightSuperdim` on
`X : GradedObject (ZMod 2) C`. -/
theorem biprodRightSuperdim_eq_gradedRightSuperdim (X : GradedObject (ZMod 2) C)
    [HasBinaryBiproduct (X 0) (X 1)] : biprodRightSuperdim (X 0) (X 1) = gradedRightSuperdim X :=
  biprodRightSuperdim_eq_sub (X 0) (X 1)

end GradedLinear

end GradedSupertrace

end CategoryTheory

/-! ### Module endomorphism supertrace, diagonal decomposition, and Koszul supercyclicity -/

namespace Superalgebra

section DecompositionEquiv
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Canonical `R`-linear equivalence `M ≃ₗ[R] ↥(ℳ 0) × ↥(ℳ 1)` decomposing an `R`-superspace. -/
@[expose] def toProdLinearEquiv : M ≃ₗ[R] ↥(ℳ 0) × ↥(ℳ 1) :=
  LinearEquiv.ofLinearMap
    (((proj ℳ 0).codRestrict (ℳ 0) (proj_mem ℳ 0)).prod
      ((proj ℳ 1).codRestrict (ℳ 1) (proj_mem ℳ 1)))
    ((ℳ 0).subtype.coprod (ℳ 1).subtype)
    (LinearMap.ext fun ⟨x₀, x₁⟩ ↦ Prod.ext
      (Subtype.ext <| by
        change proj ℳ 0 ((x₀ : M) + (x₁ : M)) = x₀
        rw [map_add, proj_of_mem_same ℳ x₀.property, proj_of_mem_ne ℳ x₁.property
            (by decide), add_zero])
      (Subtype.ext <| by
        change proj ℳ 1 ((x₀ : M) + (x₁ : M)) = x₁
        rw [map_add, proj_of_mem_ne ℳ x₀.property
            (by decide), proj_of_mem_same ℳ x₁.property, zero_add]))
    (LinearMap.ext fun x ↦ proj_zero_add_proj_one ℳ x)

/-- The first coordinate of `toProdLinearEquiv ℳ x` coerces to `proj ℳ 0 x`. -/
@[simp, grind =] theorem coe_toProdLinearEquiv_fst (x : M) :
    ((toProdLinearEquiv ℳ x).1 : M) = proj ℳ 0 x := rfl

/-- The second coordinate of `toProdLinearEquiv ℳ x` coerces to `proj ℳ 1 x`. -/
@[simp, grind =] theorem coe_toProdLinearEquiv_snd (x : M) :
    ((toProdLinearEquiv ℳ x).2 : M) = proj ℳ 1 x := rfl

/-- Inverse evaluation `(toProdLinearEquiv ℳ).symm p = (p.1 : M) + (p.2 : M)`. -/
@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : ↥(ℳ 0) × ↥(ℳ 1)) :
    (toProdLinearEquiv ℳ).symm p = (p.1 : M) + (p.2 : M) := rfl

/-- If both homogeneous pieces `↥(ℳ 0)` and `↥(ℳ 1)` are free over `R`, then `M` is free over
`R`. -/
theorem moduleFree_of_decomposition [Module.Free R ↥(ℳ 0)] [Module.Free R ↥(ℳ 1)] :
    Module.Free R M := Module.Free.of_equiv (toProdLinearEquiv ℳ).symm

/-- If both homogeneous pieces `↥(ℳ 0)` and `↥(ℳ 1)` are finitely generated over `R`, then `M` is
finitely generated over `R`. -/
theorem moduleFinite_of_decomposition [Module.Finite R ↥(ℳ 0)] [Module.Finite R ↥(ℳ 1)] :
    Module.Finite R M := Module.Finite.equiv (toProdLinearEquiv ℳ).symm

/-- The `i`-th diagonal restriction `x ↦ ⟨proj ℳ i (f x), proj_mem ℳ i (f x)⟩` of `f : M →ₗ[R]
M`. -/
@[expose] def diagEnd (i : ZMod 2) (f : M →ₗ[R] M) : ↥(ℳ i) →ₗ[R] ↥(ℳ i) :=
  (proj ℳ i).codRestrict (ℳ i) (proj_mem ℳ i) ∘ₗ f ∘ₗ (ℳ i).subtype

/-- Definitional unfolding of `diagEnd ℳ i f`. -/
theorem diagEnd_def (i : ZMod 2) (f : M →ₗ[R] M) :
    diagEnd ℳ i f = (proj ℳ i).codRestrict (ℳ i) (proj_mem ℳ i) ∘ₗ f ∘ₗ (ℳ i).subtype := rfl

/-- Pointwise evaluation of `diagEnd ℳ i f` on `x : ↥(ℳ i)`. -/
theorem diagEnd_apply (i : ZMod 2) (f : M →ₗ[R] M) (x : ↥(ℳ i)) :
    diagEnd ℳ i f x = ⟨proj ℳ i (f x), proj_mem ℳ i (f x)⟩ := rfl

/-- Ambient coercion of `diagEnd ℳ i f x` to `M` equals `proj ℳ i (f x)`. -/
@[simp, grind =] theorem coe_diagEnd_apply (i : ZMod 2) (f : M →ₗ[R] M) (x : ↥(ℳ i)) :
    (diagEnd ℳ i f x : M) = proj ℳ i (f x) := rfl

/-- The diagonal restriction of the zero endomorphism is zero. -/
@[simp, grind =] theorem diagEnd_zero (i : ZMod 2) : diagEnd ℳ i (0 : M →ₗ[R] M) = 0 := by ext; simp

/-- The diagonal restriction of `LinearMap.id` is `LinearMap.id` on `↥(ℳ i)`. -/
@[simp, grind =] theorem diagEnd_id (i : ZMod 2) :
    diagEnd ℳ i (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
        ext x; exact proj_of_mem_same ℳ x.property

/-- Additivity of `diagEnd ℳ i`. -/
@[simp, grind =] theorem diagEnd_add (i : ZMod 2) (f g : M →ₗ[R] M) :
    diagEnd ℳ i (f + g) = diagEnd ℳ i f + diagEnd ℳ i g := by ext; simp

/-- For an odd homogeneous endomorphism `f` of degree `1`, its even diagonal component vanishes. -/
theorem diagEnd_zero_eq_zero_of_isHomogeneous_one {f : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) : diagEnd ℳ 0 f = 0 := by
  ext x; exact proj_of_mem_ne ℳ (by simpa using hf.map_mem x.property) (by decide)

/-- For an odd homogeneous endomorphism `f` of degree `1`, its odd diagonal component vanishes. -/
theorem diagEnd_one_eq_zero_of_isHomogeneous_one {f : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) : diagEnd ℳ 1 f = 0 := by
  ext x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  exact proj_of_mem_ne ℳ (by simpa [h11] using hf.map_mem x.property) (by decide)

end DecompositionEquiv

section DiagEndGroupAndSMul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- `diagEnd ℳ i` commutes with negation. -/
@[simp, grind =] theorem diagEnd_neg (i : ZMod 2) (f : M →ₗ[R] M) :
    diagEnd ℳ i (-f) = -diagEnd ℳ i f := by ext; simp

/-- `diagEnd ℳ i` preserves subtraction. -/
@[simp, grind =] theorem diagEnd_sub (i : ZMod 2) (f g : M →ₗ[R] M) :
    diagEnd ℳ i (f - g) = diagEnd ℳ i f - diagEnd ℳ i g := by ext; simp

/-- `diagEnd ℳ i` commutes with scalar multiplication by `R`. -/
@[simp, grind =] theorem diagEnd_smul (i : ZMod 2) (r : R) (f : M →ₗ[R] M) :
    diagEnd ℳ i (r • f) = r • diagEnd ℳ i f := by ext; simp

end DiagEndGroupAndSMul

section ProdGradingEquiv
variable (R M₀ M₁ : Type*) [Semiring R] [AddCommMonoid M₀] [Module R M₀]
  [AddCommMonoid M₁] [Module R M₁]

/-- Canonical `R`-linear equivalence `M₀ ≃ₗ[R] ↥(prodGrading R M₀ M₁ 0)`. -/
@[expose] def prodGradingZeroEquiv : M₀ ≃ₗ[R] ↥(prodGrading R M₀ M₁ 0) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.inl R M₀ M₁).codRestrict (prodGrading R M₀ M₁ 0) fun x ↦ by simp)
    ((LinearMap.fst R M₀ M₁).comp (prodGrading R M₀ M₁ 0).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext <| Prod.ext rfl
      ((mem_prodGrading_zero_iff R M₀ M₁).mp y.property).symm)
    (LinearMap.ext fun _ ↦ rfl)

/-- Coercion of `prodGradingZeroEquiv R M₀ M₁ x` to `M₀ × M₁` equals `(x, 0)`. -/
@[simp, grind =] theorem coe_prodGradingZeroEquiv_apply (x : M₀) :
    (prodGradingZeroEquiv R M₀ M₁ x : M₀ × M₁) = (x, 0) := rfl

/-- Inverse of `prodGradingZeroEquiv R M₀ M₁` projects to the first coordinate. -/
@[simp, grind =] theorem prodGradingZeroEquiv_symm_apply (y : ↥(prodGrading R M₀ M₁ 0)) :
    (prodGradingZeroEquiv R M₀ M₁).symm y = (y : M₀ × M₁).1 := rfl

/-- Canonical `R`-linear equivalence `M₁ ≃ₗ[R] ↥(prodGrading R M₀ M₁ 1)`. -/
@[expose] def prodGradingOneEquiv : M₁ ≃ₗ[R] ↥(prodGrading R M₀ M₁ 1) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.inr R M₀ M₁).codRestrict (prodGrading R M₀ M₁ 1) fun x ↦ by simp)
    ((LinearMap.snd R M₀ M₁).comp (prodGrading R M₀ M₁ 1).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext <| Prod.ext
      ((mem_prodGrading_one_iff R M₀ M₁).mp y.property).symm rfl)
    (LinearMap.ext fun _ ↦ rfl)

/-- Coercion of `prodGradingOneEquiv R M₀ M₁ x` to `M₀ × M₁` equals `(0, x)`. -/
@[simp, grind =] theorem coe_prodGradingOneEquiv_apply (x : M₁) :
    (prodGradingOneEquiv R M₀ M₁ x : M₀ × M₁) = (0, x) := rfl

/-- Inverse of `prodGradingOneEquiv R M₀ M₁` projects to the second coordinate. -/
@[simp, grind =] theorem prodGradingOneEquiv_symm_apply (y : ↥(prodGrading R M₀ M₁ 1)) :
    (prodGradingOneEquiv R M₀ M₁).symm y = (y : M₀ × M₁).2 := rfl

/-- When `M₀` is free over `R`, `↥(prodGrading R M₀ M₁ 0)` is free over `R`. -/
instance instModuleFreeProdGradingZero [Module.Free R M₀] :
    Module.Free R ↥(prodGrading R M₀ M₁ 0) := Module.Free.of_equiv (prodGradingZeroEquiv R M₀ M₁)

/-- When `M₀` is finitely generated over `R`, `↥(prodGrading R M₀ M₁ 0)` is finitely generated. -/
instance instModuleFiniteProdGradingZero [Module.Finite R M₀] :
    Module.Finite R ↥(prodGrading R M₀ M₁ 0) := Module.Finite.equiv (prodGradingZeroEquiv R M₀ M₁)

/-- When `M₁` is free over `R`, `↥(prodGrading R M₀ M₁ 1)` is free over `R`. -/
instance instModuleFreeProdGradingOne [Module.Free R M₁] :
    Module.Free R ↥(prodGrading R M₀ M₁ 1) := Module.Free.of_equiv (prodGradingOneEquiv R M₀ M₁)

/-- When `M₁` is finitely generated over `R`, `↥(prodGrading R M₀ M₁ 1)` is finitely generated. -/
instance instModuleFiniteProdGradingOne [Module.Finite R M₁] :
    Module.Finite R ↥(prodGrading R M₀ M₁ 1) := Module.Finite.equiv (prodGradingOneEquiv R M₀ M₁)

end ProdGradingEquiv

section SupertraceAndSuperdim
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The `R`-linear supertrace functional `f ↦ LinearMap.trace R M (parityInvolution ℳ ∘ₗ f)` on
endomorphisms of an `R`-superspace `(M, ℳ)`. -/
@[expose] noncomputable def supertrace : Module.End R M →ₗ[R] R :=
  (LinearMap.trace R M).comp (LinearMap.mulLeft R (parityInvolution ℳ))

/-- Definitional unfolding of `supertrace ℳ`. -/
theorem supertrace_def :
    supertrace ℳ = (LinearMap.trace R M).comp (LinearMap.mulLeft R (parityInvolution ℳ)) := rfl

/-- Evaluation formula `supertrace ℳ f = LinearMap.trace R M ((parityInvolution ℳ).comp f)`. -/
@[simp, grind =] theorem supertrace_apply (f : M →ₗ[R] M) :
    supertrace ℳ f = LinearMap.trace R M ((parityInvolution ℳ).comp f) := rfl

/-- Cyclicity of module trace allows placing `parityInvolution ℳ` on the right: `supertrace ℳ f =
LinearMap.trace R M (f.comp (parityInvolution ℳ))`. -/
theorem supertrace_eq_trace_comp_parityInvolution (f : M →ₗ[R] M) :
    supertrace ℳ f = LinearMap.trace R M (f.comp (parityInvolution ℳ)) :=
  LinearMap.trace_mul_comm R (parityInvolution ℳ) f

end SupertraceAndSuperdim

/-- The integer superdimension `finrank R ↥(ℳ 0) - finrank R ↥(ℳ 1) ∈ ℤ` of an `R`-superspace. -/
@[expose] noncomputable def superdim (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) : ℤ :=
  (Module.finrank R ↥(ℳ 0) : ℤ) - (Module.finrank R ↥(ℳ 1) : ℤ)

/-- Definitional unfolding of `superdim R ℳ`. -/
theorem superdim_def (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) :
    superdim R ℳ = (Module.finrank R ↥(ℳ 0) : ℤ) - (Module.finrank R ↥(ℳ 1) : ℤ) := rfl

section SupertraceDecomposition
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- When `↥(ℳ 0)` and `↥(ℳ 1)` are finitely generated and free over `R`, the supertrace of `f`
equals `LinearMap.trace R ↥(ℳ 0) (diagEnd ℳ 0 f) - LinearMap.trace R ↥(ℳ 1) (diagEnd ℳ 1 f)`. -/
theorem supertrace_eq_sub_trace_diagEnd [Module.Free R ↥(ℳ 0)] [Module.Finite R ↥(ℳ 0)]
    [Module.Free R ↥(ℳ 1)] [Module.Finite R ↥(ℳ 1)] (f : M →ₗ[R] M) :
    supertrace ℳ f =
      LinearMap.trace R ↥(ℳ 0) (diagEnd ℳ 0 f) - LinearMap.trace R ↥(ℳ 1) (diagEnd ℳ 1 f) := by
  let g := (toProdLinearEquiv ℳ).conj ((parityInvolution ℳ).comp f)
  have hg : supertrace ℳ f = LinearMap.trace R (↥(ℳ 0) × ↥(ℳ 1)) g := by
    rw [supertrace_apply, ← LinearMap.trace_conj' _ (toProdLinearEquiv ℳ)]
  let b₀ := Module.Free.chooseBasis R ↥(ℳ 0)
  let b₁ := Module.Free.chooseBasis R ↥(ℳ 1)
  classical
  let b := b₀.prod b₁
  rw [hg, LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace R b₀,
    LinearMap.trace_eq_matrix_trace R b₁]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have h0 : ∑ i, LinearMap.toMatrix b b g (Sum.inl i) (Sum.inl i) =
      ∑ i, LinearMap.toMatrix b₀ b₀ (diagEnd ℳ 0 f) i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (g (b (Sum.inl i))).1 = diagEnd ℳ 0 f (b₀ i) := Subtype.ext <| by
      simp [b, g, parityInvolution_apply, proj_proj_self,
        proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_repr_inl]; rw [hgi]
  have h1 : ∑ j, LinearMap.toMatrix b b g (Sum.inr j) (Sum.inr j) =
      -(∑ j, LinearMap.toMatrix b₁ b₁ (diagEnd ℳ 1 f) j j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : (g (b (Sum.inr j))).2 = -diagEnd ℳ 1 f (b₁ j) := Subtype.ext <| by
      simp [b, g, parityInvolution_apply, proj_proj_self,
        proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0)]
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_repr_inr]
    rw [hgj, map_neg, FunLike.coe_neg, Pi.neg_apply]
  rw [h0, h1, sub_eq_add_neg]

/-- When `↥(ℳ 0)` and `↥(ℳ 1)` are finitely generated and free over `R`, the supertrace of the
identity endomorphism on `M` equals `(superdim R ℳ : R)`. -/
@[grind =] theorem supertrace_id [Module.Free R ↥(ℳ 0)] [Module.Finite R ↥(ℳ 0)]
    [Module.Free R ↥(ℳ 1)] [Module.Finite R ↥(ℳ 1)] :
    supertrace ℳ (LinearMap.id : M →ₗ[R] M) = (superdim R ℳ : R) := by
  rw [supertrace_eq_sub_trace_diagEnd, diagEnd_id, diagEnd_id, LinearMap.trace_id,
    LinearMap.trace_id, superdim_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- On the purely even grading `M ⊕ {0}`, `supertrace` coincides unconditionally with
`LinearMap.trace R M`. -/
@[grind =] theorem supertrace_purelyEvenGrading (f : M →ₗ[R] M) :
    supertrace (purelyEvenGrading R M) f = LinearMap.trace R M f := by
  have hpar : parityInvolution (purelyEvenGrading R M) = LinearMap.id := by ext; simp
  rw [supertrace_apply, hpar, LinearMap.id_comp]

end SupertraceDecomposition

section ProdGradingSupertrace
variable {R M₀ M₁ : Type*} [CommRing R]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]

/-- On `M₀ × M₁`, the even diagonal piece of `LinearMap.prodMap f₀ f₁` is conjugate to `f₀`. -/
theorem diagEnd_zero_prodGrading_prodMap (f₀ : M₀ →ₗ[R] M₀) (f₁ : M₁ →ₗ[R] M₁) :
    diagEnd (prodGrading R M₀ M₁) 0 (LinearMap.prodMap f₀ f₁) =
      (prodGradingZeroEquiv R M₀ M₁).conj f₀ := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  ext <;> simp

/-- On `M₀ × M₁`, the odd diagonal piece of `LinearMap.prodMap f₀ f₁` is conjugate to `f₁`. -/
theorem diagEnd_one_prodGrading_prodMap (f₀ : M₀ →ₗ[R] M₀) (f₁ : M₁ →ₗ[R] M₁) :
    diagEnd (prodGrading R M₀ M₁) 1 (LinearMap.prodMap f₀ f₁) =
      (prodGradingOneEquiv R M₀ M₁).conj f₁ := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  ext <;> simp

/-- On `M₀ × M₁` equipped with `prodGrading R M₀ M₁` over finite-free summands `M₀` and `M₁`,
`supertrace (prodGrading R M₀ M₁) (LinearMap.prodMap f₀ f₁) = trace f₀ - trace f₁`. -/
@[grind =] theorem supertrace_prodGrading_prodMap [Module.Free R M₀] [Module.Finite R M₀]
    [Module.Free R M₁] [Module.Finite R M₁] (f₀ : M₀ →ₗ[R] M₀) (f₁ : M₁ →ₗ[R] M₁) :
    supertrace (prodGrading R M₀ M₁) (LinearMap.prodMap f₀ f₁) =
      LinearMap.trace R M₀ f₀ - LinearMap.trace R M₁ f₁ := by
  rw [supertrace_eq_sub_trace_diagEnd, diagEnd_zero_prodGrading_prodMap,
    diagEnd_one_prodGrading_prodMap, LinearMap.trace_conj', LinearMap.trace_conj']

/-- The integer superdimension of `prodGrading R M₀ M₁` equals `finrank R M₀ - finrank R M₁`. -/
@[simp, grind =] theorem superdim_prodGrading :
    superdim R (prodGrading R M₀ M₁) =
      (Module.finrank R M₀ : ℤ) - (Module.finrank R M₁ : ℤ) := by
  rw [superdim_def, (prodGradingZeroEquiv R M₀ M₁).symm.finrank_eq,
    (prodGradingOneEquiv R M₀ M₁).symm.finrank_eq]

end ProdGradingSupertrace

section OddVanishingAndSupercyclicity
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- **Odd vanishing (finite-free pieces)**: when `↥(ℳ 0)` and `↥(ℳ 1)` are finitely generated and
free over `R`, every odd homogeneous endomorphism `f` of degree `1` has `supertrace ℳ f = 0`. -/
theorem supertrace_eq_zero_of_isHomogeneous_one [Module.Free R ↥(ℳ 0)] [Module.Finite R ↥(ℳ 0)]
    [Module.Free R ↥(ℳ 1)] [Module.Finite R ↥(ℳ 1)]
    {f : M →ₗ[R] M} (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) : supertrace ℳ f = 0 := by
  rw [supertrace_eq_sub_trace_diagEnd, diagEnd_zero_eq_zero_of_isHomogeneous_one ℳ hf,
    diagEnd_one_eq_zero_of_isHomogeneous_one ℳ hf, map_zero, map_zero, sub_self]

/-- **Odd vanishing (`2` invertible, freeness-free)**: when `2` is invertible in `R`, every odd
homogeneous endomorphism `f` of degree `1` satisfies `supertrace ℳ f = 0` without freeness or
finiteness assumptions. -/
theorem supertrace_eq_zero_of_isHomogeneous_one_of_invertible_two [Invertible (2 : R)]
    {f : M →ₗ[R] M} (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) : supertrace ℳ f = 0 := by
  have h1 : supertrace ℳ f = -supertrace ℳ f :=
    calc supertrace ℳ f
        = LinearMap.trace R M ((parityInvolution ℳ).comp f) := rfl
      _ = LinearMap.trace R M (-(f.comp (parityInvolution ℳ))) := by
        rw [parityInvolution_comp_of_isHomogeneous ℳ ℳ hf, koszulSign_one_one, Units.neg_smul,
          one_smul]
      _ = -LinearMap.trace R M (f.comp (parityInvolution ℳ)) := map_neg _ _
      _ = -supertrace ℳ f := by rw [← supertrace_eq_trace_comp_parityInvolution]
  have h2 : (2 : R) * supertrace ℳ f = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h1
  calc supertrace ℳ f = 1 * supertrace ℳ f := (one_mul _).symm
    _ = (⅟(2 : R) * (2 : R)) * supertrace ℳ f := by rw [invOf_mul_self]
    _ = ⅟(2 : R) * ((2 : R) * supertrace ℳ f) := mul_assoc _ _ _
    _ = 0 := by rw [h2, mul_zero]

/-- **Unconditional even supercyclicity**: if `f : M →ₗ[R] M` is homogeneous of degree `0`, then
`supertrace ℳ (f.comp g) = supertrace ℳ (g.comp f)` for every `g : M →ₗ[R] M`. -/
theorem supertrace_comp_of_isHomogeneous_zero {f : M →ₗ[R] M} (g : M →ₗ[R] M)
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 0) :
    supertrace ℳ (f.comp g) = supertrace ℳ (g.comp f) := by
  have hcomm : (parityInvolution ℳ).comp f = f.comp (parityInvolution ℳ) := by
    simpa using parityInvolution_comp_of_isHomogeneous ℳ ℳ hf
  calc supertrace ℳ (f.comp g)
      = LinearMap.trace R M (((parityInvolution ℳ).comp f).comp g) := by
        rw [supertrace_apply, LinearMap.comp_assoc]
    _ = LinearMap.trace R M (f.comp ((parityInvolution ℳ).comp g)) := by
        rw [hcomm, LinearMap.comp_assoc]
    _ = LinearMap.trace R M (((parityInvolution ℳ).comp g).comp f) :=
        LinearMap.trace_mul_comm R f ((parityInvolution ℳ).comp g)
    _ = supertrace ℳ (g.comp f) := by rw [supertrace_apply, LinearMap.comp_assoc]

/-- **Unconditional even-even supercommutator vanishing**: for `f : M →ₗ[R] M` homogeneous of
degree `0` and any `g : M →ₗ[R] M`, `supertrace ℳ (supercommutator 0 0 f g) = 0`. -/
theorem supertrace_supercommutator_zero_zero {f : M →ₗ[R] M} (g : M →ₗ[R] M)
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 0) :
    supertrace ℳ (supercommutator 0 0 f g) = 0 := by
  rw [supercommutator_zero_left, map_sub]
  exact sub_eq_zero.mpr (supertrace_comp_of_isHomogeneous_zero ℳ g hf)

/-- **Unconditional odd-odd Koszul supercyclicity**: if `f : M →ₗ[R] M` is homogeneous of degree
`1`, then `supertrace ℳ (f.comp g) = -supertrace ℳ (g.comp f)` for every `g : M →ₗ[R] M`. -/
theorem supertrace_comp_of_isHomogeneous_one {f : M →ₗ[R] M} (g : M →ₗ[R] M)
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) :
    supertrace ℳ (f.comp g) = -supertrace ℳ (g.comp f) := by
  have hanti : (parityInvolution ℳ).comp f = -(f.comp (parityInvolution ℳ)) := by
    simpa using parityInvolution_comp_of_isHomogeneous ℳ ℳ hf
  calc supertrace ℳ (f.comp g)
      = LinearMap.trace R M (((parityInvolution ℳ).comp f).comp g) := by
        rw [supertrace_apply, LinearMap.comp_assoc]
    _ = -LinearMap.trace R M (f.comp ((parityInvolution ℳ).comp g)) := by
        rw [hanti, LinearMap.neg_comp, LinearMap.comp_assoc, map_neg]
    _ = -LinearMap.trace R M (((parityInvolution ℳ).comp g).comp f) :=
        congrArg Neg.neg (LinearMap.trace_mul_comm R f ((parityInvolution ℳ).comp g))
    _ = -supertrace ℳ (g.comp f) := by rw [supertrace_apply, LinearMap.comp_assoc]

/-- **Unconditional odd-odd supercommutator vanishing**: for `f : M →ₗ[R] M` homogeneous of
degree `1` and any `g : M →ₗ[R] M`, `supertrace ℳ (supercommutator 1 1 f g) = 0`. -/
theorem supertrace_supercommutator_one_one {f : M →ₗ[R] M} (g : M →ₗ[R] M)
    (hf : LinearMap.IsHomogeneous f ℳ ℳ 1) :
    supertrace ℳ (supercommutator 1 1 f g) = 0 := by
  rw [supercommutator_one_one, map_add]
  change supertrace ℳ (f.comp g) + supertrace ℳ (g.comp f) = 0
  rw [supertrace_comp_of_isHomogeneous_one ℳ g hf, neg_add_cancel]

/-- **Unconditional full Koszul supercyclicity**: for all parities `i, j : ZMod 2` and all
homogeneous endomorphisms `f` of degree `i` and `g` of degree `j`, `supertrace ℳ (f.comp g) =
koszulSign i j • supertrace ℳ (g.comp f)`. -/
theorem supertrace_comp_of_isHomogeneous {i j : ZMod 2} {f g : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ i)
    (hg : LinearMap.IsHomogeneous g ℳ ℳ j) :
    supertrace ℳ (f.comp g) = koszulSign i j • supertrace ℳ (g.comp f) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [koszulSign_zero_left, one_smul]; exact supertrace_comp_of_isHomogeneous_zero ℳ g hf
  · rw [koszulSign_zero_left, one_smul]; exact supertrace_comp_of_isHomogeneous_zero ℳ g hf
  · rw [koszulSign_zero_right, one_smul]; exact (supertrace_comp_of_isHomogeneous_zero ℳ f hg).symm
  · rw [koszulSign_one_one, Units.neg_smul, one_smul]
    exact supertrace_comp_of_isHomogeneous_one ℳ g hf

/-- **Unconditional full supercommutator vanishing**: for all parities `i, j : ZMod 2` and all
homogeneous endomorphisms `f` of degree `i` and `g` of degree `j`, `supertrace ℳ (supercommutator
i j f g) = 0`. -/
theorem supertrace_supercommutator {i j : ZMod 2} {f g : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ i)
    (hg : LinearMap.IsHomogeneous g ℳ ℳ j) :
    supertrace ℳ (supercommutator i j f g) = 0 := by
  rw [supercommutator_def, map_sub]
  rcases Int.units_eq_one_or (koszulSign i j) with hsign | hsign
  · rw [hsign, one_smul]
    change supertrace ℳ (f.comp g) - supertrace ℳ (g.comp f) = 0
    rw [supertrace_comp_of_isHomogeneous ℳ hf hg, hsign, one_smul, sub_self]
  · rw [hsign, Units.neg_smul, one_smul, map_neg, sub_neg_eq_add]
    change supertrace ℳ (f.comp g) + supertrace ℳ (g.comp f) = 0
    rw [supertrace_comp_of_isHomogeneous ℳ hf hg, hsign, Units.neg_smul, one_smul, neg_add_cancel]

private lemma odd_of_ne_zmod2 {i j : ZMod 2} (hij : i ≠ j) : j + i = 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact absurd rfl hij
  · rfl
  · rfl
  · exact absurd rfl hij

/-- **Mixed-parity composition vanishing (finite-free pieces)**: when `↥(ℳ 0)` and `↥(ℳ 1)` are
finitely generated and free over `R` and `i ≠ j`, both `f.comp g` and `g.comp f` have vanishing
supertrace. -/
theorem supertrace_comp_eq_zero_of_ne [Module.Free R ↥(ℳ 0)] [Module.Finite R ↥(ℳ 0)]
    [Module.Free R ↥(ℳ 1)] [Module.Finite R ↥(ℳ 1)] {i j : ZMod 2} {f g : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ i)
    (hg : LinearMap.IsHomogeneous g ℳ ℳ j) (hij : i ≠ j) :
    supertrace ℳ (f.comp g) = 0 ∧ supertrace ℳ (g.comp f) = 0 := by
  have hji := odd_of_ne_zmod2 hij
  exact ⟨supertrace_eq_zero_of_isHomogeneous_one ℳ (hji ▸ hf.comp hg),
    supertrace_eq_zero_of_isHomogeneous_one ℳ ((add_comm i j ▸ hji) ▸ hg.comp hf)⟩

/-- **Mixed-parity composition vanishing (`2` invertible, freeness-free)**: when `2` is
invertible in `R` and `i ≠ j`, both `f.comp g` and `g.comp f` have vanishing supertrace. -/
theorem supertrace_comp_eq_zero_of_ne_of_invertible_two [Invertible (2 : R)]
    {i j : ZMod 2} {f g : M →ₗ[R] M}
    (hf : LinearMap.IsHomogeneous f ℳ ℳ i)
    (hg : LinearMap.IsHomogeneous g ℳ ℳ j) (hij : i ≠ j) :
    supertrace ℳ (f.comp g) = 0 ∧ supertrace ℳ (g.comp f) = 0 := by
  have hji := odd_of_ne_zmod2 hij
  exact ⟨supertrace_eq_zero_of_isHomogeneous_one_of_invertible_two ℳ (hji ▸ hf.comp hg),
    supertrace_eq_zero_of_isHomogeneous_one_of_invertible_two ℳ ((add_comm i j ▸ hji) ▸ hg.comp hf)⟩

/-- **Even linear-equivalence conjugation invariance**: if `e : M ≃ₗ[R] N` preserves parity (`∀ i
x, x ∈ ℳ i → e x ∈ 𝒩 i`), then `supertrace 𝒩 (e.conj f) = supertrace ℳ f`. -/
theorem supertrace_conj_of_map_mem {N : Type*} [AddCommGroup N] [Module R N]
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition 𝒩]
    (e : M ≃ₗ[R] N) (he : ∀ (i : ZMod 2) {x : M}, x ∈ ℳ i → e x ∈ 𝒩 i) (f : M →ₗ[R] M) :
    supertrace 𝒩 (e.conj f) = supertrace ℳ f := by
  have he0 : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0 :=
    LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by rw [add_zero]; exact he i hx
  have hpar : (parityInvolution 𝒩).comp e.toLinearMap =
      e.toLinearMap.comp (parityInvolution ℳ) := by
    simpa using parityInvolution_comp_of_isHomogeneous ℳ 𝒩 he0
  have hconj : (parityInvolution 𝒩).comp (e.conj f) = e.conj ((parityInvolution ℳ).comp f) := by
    ext y; simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun hpar (f (e.symm y))
  rw [supertrace_apply, hconj, LinearMap.trace_conj', ← supertrace_apply]

end OddVanishingAndSupercyclicity

/-! ### Balanced superdimension cancellation and odd supercommutator separation witnesses -/

section Witnesses

/-- Over any commutative ring `R`, `(R × R, prodGrading R R R)` has integer superdimension `0`. -/
@[grind =] theorem superdim_prodGrading_self (R : Type*) [CommRing R] :
    superdim R (prodGrading R R R) = 0 := by rw [superdim_prodGrading, sub_self]

/-- Over any commutative ring `R`, `LinearMap.id` on `(R × R, prodGrading R R R)` has vanishing
supertrace. -/
@[grind =] theorem supertrace_id_prodGrading_self (R : Type*) [CommRing R] :
    supertrace (prodGrading R R R) (LinearMap.id : (R × R) →ₗ[R] (R × R)) = 0 := by
  have hid : (LinearMap.id : (R × R) →ₗ[R] (R × R)) = LinearMap.prodMap .id .id := by ext <;> rfl
  rw [hid, supertrace_prodGrading_prodMap, sub_self]

/-- Over any nontrivial commutative ring `R`, `LinearMap.id` on `R × R` is nonzero while both
`superdim R (prodGrading R R R)` and `supertrace (prodGrading R R R) LinearMap.id` vanish. -/
theorem id_prod_ne_zero_and_supertrace_eq_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (LinearMap.id : (R × R) →ₗ[R] (R × R)) ≠ 0 ∧
      superdim R (prodGrading R R R) = 0 ∧
      supertrace (prodGrading R R R) (LinearMap.id : (R × R) →ₗ[R] (R × R)) = 0 := by
  refine ⟨?_, superdim_prodGrading_self R, supertrace_id_prodGrading_self R⟩
  intro h; exact one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun h (1, 0)))

/-- On `R × R`, the odd self-supercommutator `[swap, swap]_s` of `LinearEquiv.prodComm R R R`
equals `(2 : R) • LinearMap.id`. -/
theorem supercommutator_prodComm_self (R : Type*) [CommRing R] :
    supercommutator 1 1 (LinearEquiv.prodComm R R R).toLinearMap
      (LinearEquiv.prodComm R R R).toLinearMap =
      (2 : R) • (LinearMap.id : (R × R) →ₗ[R] (R × R)) := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_; ext <;> simp [two_smul]

/-- Over `ℤ`, `[swap, swap]_s` on `ℤ × ℤ` has ordinary module trace `4`. -/
theorem trace_supercommutator_prodComm_int :
    LinearMap.trace ℤ (ℤ × ℤ)
      (supercommutator 1 1 (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
        (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) = 4 := by
  have hid : (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) = LinearMap.prodMap .id .id := by ext <;> rfl
  rw [supercommutator_prodComm_self, map_smul, hid, LinearMap.trace_prodMap',
    LinearMap.trace_id, Module.finrank_self]
  norm_num

/-- Over `ℤ`, the ordinary module trace of `[swap, swap]_s` on `ℤ × ℤ` is nonzero (`4 ≠ 0`),
whereas its supertrace with respect to `prodGrading ℤ ℤ ℤ` vanishes. -/
theorem supertrace_supercommutator_prodComm_int :
    supertrace (prodGrading ℤ ℤ ℤ)
      (supercommutator 1 1 (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
        (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) = 0 ∧
    LinearMap.trace ℤ (ℤ × ℤ)
      (supercommutator 1 1 (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
        (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) ≠ 0 := by
  refine ⟨supertrace_supercommutator_one_one (prodGrading ℤ ℤ ℤ) _
    (isHomogeneous_one_prodComm ℤ), ?_⟩
  rw [trace_supercommutator_prodComm_int]; decide

/-- On `(ℤ × ℤ, prodGrading ℤ ℤ ℤ)`, the even projection `(x, y) ↦ (x, 0)` has supertrace `1 ≠
0`. -/
theorem supertrace_proj_zero_prodGrading_int :
    supertrace (prodGrading ℤ ℤ ℤ) (proj (prodGrading ℤ ℤ ℤ) 0) = 1 ∧
      supertrace (prodGrading ℤ ℤ ℤ) (proj (prodGrading ℤ ℤ ℤ) 0) ≠ 0 := by
  have hproj : proj (prodGrading ℤ ℤ ℤ) 0 =
      LinearMap.prodMap (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_; simp
  have hval : supertrace (prodGrading ℤ ℤ ℤ) (proj (prodGrading ℤ ℤ ℤ) 0) = 1 := by
    rw [hproj, supertrace_prodGrading_prodMap, LinearMap.trace_id, map_zero,
      Module.finrank_self, Nat.cast_one, sub_zero]
  exact ⟨hval, hval ▸ one_ne_zero⟩

end Witnesses

end Superalgebra

end PaperLib
