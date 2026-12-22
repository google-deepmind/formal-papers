module

public import PaperLib.CategoryTheory.Monoidal.Hopf.Comodule

/-!
# Module Algebras, Module Coalgebras, Comodule Algebras, and the Cocommutativity Class

This module develops internal module algebras, module coalgebras, comodule algebras, and the
cocommutativity class of a left action in braided and symmetric monoidal categories:

1. **Left `B`-module algebras (`CategoryTheory.IsLeftModAlgebra`)**: compatibility of a left
   `B`-action on a monoid `A` with `η[A]` and `μ[A]`, characterization as `B`-linearity of `η[A]`
   and `μ[A]` (`CategoryTheory.isLeftModAlgebra_iff_isModHom`), and trivial-action instance
   (`CategoryTheory.IsLeftModAlgebra.of_trivial`).
2. **Left `B`-module coalgebras (`CategoryTheory.IsLeftModCoalgebra`)**: compatibility of a left
   `B`-action on a comonoid `D` with `ε[D]` and `Δ[D]`, equivalences with `IsComonHom γ[B, D]`
   (`CategoryTheory.isLeftModCoalgebra_iff_isComonHom`) and `B`-linearity of `ε[D]` and `Δ[D]`
   (`CategoryTheory.isLeftModCoalgebra_iff_isModHom`), regular and trivial instances.
3. **Right `B`-comodule algebras (`CategoryTheory.IsRightComodAlgebra`)**: compatibility of a right
   `B`-coaction on a monoid `A` with `η[A]` and `μ[A]`, equivalence with `IsMonHom ρ[B, A]`
   (`CategoryTheory.isRightComodAlgebra_iff_isMonHom`), regular and trivial instances.
4. **Cocommutativity class (`CategoryTheory.IsInCocommClass`)**: braided and symmetric
   formulations (`CategoryTheory.IsInCocommClass.cocomm_smul_left`,
   `CategoryTheory.isInCocommClass_iff_left`), automatic membership for cocommutative comonoids
   (`CategoryTheory.isInCocommClass_of_isCommComonObj`), and closure under the diagonal tensor
   action (`CategoryTheory.IsInCocommClass.tensorObj`).

## Main declarations

* `CategoryTheory.IsLeftModAlgebra`, `CategoryTheory.IsLeftModAlgebra.isModHom_one`,
  `CategoryTheory.IsLeftModAlgebra.isModHom_mul`, `CategoryTheory.isLeftModAlgebra_iff_isModHom`,
  `CategoryTheory.IsLeftModAlgebra.of_trivial`.
* `CategoryTheory.IsLeftModCoalgebra`, `CategoryTheory.IsLeftModCoalgebra.isComonHom`,
  `CategoryTheory.isLeftModCoalgebra_iff_isComonHom`,
  `CategoryTheory.IsLeftModCoalgebra.isModHom_counit`,
  `CategoryTheory.IsLeftModCoalgebra.isModHom_comul`,
  `CategoryTheory.isLeftModCoalgebra_iff_isModHom`, `CategoryTheory.IsLeftModCoalgebra.of_trivial`,
  `CategoryTheory.IsLeftModCoalgebra.of_regular`.
* `CategoryTheory.IsRightComodAlgebra`, `CategoryTheory.IsRightComodAlgebra.isMonHom`,
  `CategoryTheory.isRightComodAlgebra_iff_isMonHom`,
  `CategoryTheory.IsRightComodAlgebra.of_trivial`,
  `CategoryTheory.IsRightComodAlgebra.of_regular`.
* `CategoryTheory.IsInCocommClass`, `CategoryTheory.isInCocommClass_iff`,
  `CategoryTheory.isInCocommClass_of_isCommComonObj`,
  `CategoryTheory.IsInCocommClass.cocomm_smul_left`, `CategoryTheory.isInCocommClass_iff_left`,
  `CategoryTheory.IsInCocommClass.tensorObj`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj
open scoped ModObj MonoidalLeftAction


section LeftModAlgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- A left `B`-module `(A, γ[B, A])` on a monoid object `A` is a left `B`-module algebra if the
unit `η[A]` and multiplication `μ[A]` are `B`-equivariant with respect to the unit and tensor
actions of `B`. -/
class IsLeftModAlgebra (B A : C) [BimonObj B] [MonObj A] [ModObj B A] : Prop where
  /-- Compatibility of the left action with the monoid unit `η[A]`. -/
  smul_one (B A) : (B ◁ η[A]) ≫ γ[B, A] = (ρ_ B).hom ≫ ε[B] ≫ η[A] := by cat_disch
  /-- Compatibility of the left action with the monoid multiplication `μ[A]`. -/
  smul_mul (B A) :
      (B ◁ μ[A]) ≫ γ[B, A] =
        (Δ[B] ▷ (A ⊗ A)) ≫ tensorμ B B A A ≫ (γ[B, A] ⊗ₘ γ[B, A]) ≫ μ[A] := by cat_disch

attribute [reassoc (attr := simp)] IsLeftModAlgebra.smul_one
attribute [reassoc] IsLeftModAlgebra.smul_mul

namespace IsLeftModAlgebra

variable (B A : C) [BimonObj B] [MonObj A] [ModObj B A]

/-- In a left `B`-module algebra `A`, the unit `η[A] : 𝟙_ C ⟶ A` is left `B`-linear with respect
to `ModObj.tensorUnit B`. -/
lemma isModHom_one [IsLeftModAlgebra B A] :
    @IsModHom C _ _ C _ _ B _ (𝟙_ C) A (ModObj.tensorUnit B) _ η[A] :=
  @IsModHom.mk C _ _ C _ _ B _ (𝟙_ C) A (ModObj.tensorUnit B) _ η[A] <| by
    change (ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ η[A] = (B ◁ η[A]) ≫ γ[B, A]
    rw [Category.assoc, unitors_equal, rightUnitor_naturality_assoc, IsLeftModAlgebra.smul_one]

/-- In a left `B`-module algebra `A`, the multiplication `μ[A] : A ⊗ A ⟶ A` is left `B`-linear
with respect to `ModObj.tensorObj B A A`. -/
lemma isModHom_mul [IsLeftModAlgebra B A] :
    @IsModHom C _ _ C _ _ B _ (A ⊗ A) A (ModObj.tensorObj B A A) _ μ[A] :=
  @IsModHom.mk C _ _ C _ _ B _ (A ⊗ A) A (ModObj.tensorObj B A A) _ μ[A] <| by
    change ((Δ[B] ▷ (A ⊗ A)) ≫ tensorμ B B A A ≫ (γ[B, A] ⊗ₘ γ[B, A])) ≫ μ[A] =
      (B ◁ μ[A]) ≫ γ[B, A]
    rw [Category.assoc, Category.assoc, IsLeftModAlgebra.smul_mul]

end IsLeftModAlgebra

/-- A left `B`-module structure on a monoid `A` makes `A` a left `B`-module algebra if and only if
both `η[A]` and `μ[A]` are left `B`-linear. -/
theorem isLeftModAlgebra_iff_isModHom (B A : C) [BimonObj B] [MonObj A] [ModObj B A] :
    IsLeftModAlgebra B A ↔
      @IsModHom C _ _ C _ _ B _ (𝟙_ C) A (ModObj.tensorUnit B) _ η[A] ∧
        @IsModHom C _ _ C _ _ B _ (A ⊗ A) A (ModObj.tensorObj B A A) _ μ[A] := by
  refine ⟨fun _ ↦ ⟨IsLeftModAlgebra.isModHom_one B A, IsLeftModAlgebra.isModHom_mul B A⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have hs := @IsModHom.smul_hom C _ _ C _ _ B _ (𝟙_ C) A (ModObj.tensorUnit B) _ η[A] h1
    change (ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ η[A] = (B ◁ η[A]) ≫ γ[B, A] at hs
    rw [Category.assoc, unitors_equal, rightUnitor_naturality_assoc] at hs
    exact hs.symm
  · have hs := @IsModHom.smul_hom C _ _ C _ _ B _ (A ⊗ A) A (ModObj.tensorObj B A A) _ μ[A] h2
    change ((Δ[B] ▷ (A ⊗ A)) ≫ tensorμ B B A A ≫ (γ[B, A] ⊗ₘ γ[B, A])) ≫ μ[A] =
      (B ◁ μ[A]) ≫ γ[B, A] at hs
    rw [Category.assoc, Category.assoc] at hs
    exact hs.symm

/-- Every monoid object `A` equipped with the trivial left `B`-action `ModObj.trivial B A` is a
left `B`-module algebra. -/
theorem IsLeftModAlgebra.of_trivial (B A : C) [BimonObj B] [MonObj A] :
    let _ := ModObj.trivial B A
    IsLeftModAlgebra B A := by
  let _ := ModObj.trivial B A
  refine ⟨?_, ?_⟩
  · change (B ◁ η[A]) ≫ ε[B] ▷ A ≫ (λ_ A).hom = (ρ_ B).hom ≫ ε[B] ≫ η[A]
    rw [whisker_exchange_assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc]
  · change (B ◁ μ[A]) ≫ ε[B] ▷ A ≫ (λ_ A).hom =
      (Δ[B] ▷ (A ⊗ A)) ≫ tensorμ B B A A ≫
        ((ε[B] ▷ A ≫ (λ_ A).hom) ⊗ₘ (ε[B] ▷ A ≫ (λ_ A).hom)) ≫ μ[A]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    have hsplit :
        ((ε[B] ▷ A ≫ (λ_ A).hom) ⊗ₘ (ε[B] ▷ A ≫ (λ_ A).hom)) =
          (ε[B] ▷ A ⊗ₘ ε[B] ▷ A) ≫ ((λ_ A).hom ⊗ₘ (λ_ A).hom) := by
      rw [tensorHom_comp_tensorHom]
    rw [hsplit, ← Category.assoc (tensorμ B B A A), ← tensorμ_natural_left_assoc]
    slice_rhs 1 2 => rw [← comp_whiskerRight, ComonObj.counit_comul_hom, comp_whiskerRight]
    simp only [Category.assoc, ← tensor_left_unitality_assoc]

end LeftModAlgebra

/-! ### 2. Left Module Coalgebras -/

section LeftModCoalgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- A left `B`-module `(D, γ[B, D])` on a comonoid object `D` is a left `B`-module coalgebra if
`γ[B, D] : B ⊗ D ⟶ D` is a comonoid morphism (equivalently, `ε[D]` and `Δ[D]` are left
`B`-linear). -/
class IsLeftModCoalgebra (B D : C) [BimonObj B] [ComonObj D] [ModObj B D] : Prop where
  /-- Compatibility of the left action with the comonoid counit `ε[D]`. -/
  smul_counit (B D) :
      γ[B, D] ≫ ε[D] = (ε[B] ⊗ₘ ε[D]) ≫ (λ_ (𝟙_ C)).hom := by cat_disch
  /-- Compatibility of the left action with the comonoid comultiplication `Δ[D]`. -/
  smul_comul (B D) :
      γ[B, D] ≫ Δ[D] =
        (Δ[B] ⊗ₘ Δ[D]) ≫ tensorμ B B D D ≫ (γ[B, D] ⊗ₘ γ[B, D]) := by cat_disch

attribute [reassoc (attr := simp)] IsLeftModCoalgebra.smul_counit
attribute [reassoc] IsLeftModCoalgebra.smul_comul

namespace IsLeftModCoalgebra

variable (B D : C) [BimonObj B] [ComonObj D] [ModObj B D]

/-- The action morphism `γ[B, D] : B ⊗ D ⟶ D` of a left `B`-module coalgebra is a comonoid
morphism. -/
lemma isComonHom [IsLeftModCoalgebra B D] : IsComonHom (M := B ⊗ D) γ[B, D] where
  hom_counit := IsLeftModCoalgebra.smul_counit B D
  hom_comul := by simp [IsLeftModCoalgebra.smul_comul]

/-- In a left `B`-module coalgebra `D`, the counit `ε[D] : D ⟶ 𝟙_ C` is left `B`-linear with
respect to `ModObj.tensorUnit B`. -/
lemma isModHom_counit [IsLeftModCoalgebra B D] :
    @IsModHom C _ _ C _ _ B _ D (𝟙_ C) _ (ModObj.tensorUnit B) ε[D] :=
  @IsModHom.mk C _ _ C _ _ B _ D (𝟙_ C) _ (ModObj.tensorUnit B) ε[D] <| by
    change γ[B, D] ≫ ε[D] = (B ◁ ε[D]) ≫ ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom
    rw [← Category.assoc (B ◁ ε[D]), ← tensorHom_def', IsLeftModCoalgebra.smul_counit]

/-- In a left `B`-module coalgebra `D`, the comultiplication `Δ[D] : D ⟶ D ⊗ D` is left
`B`-linear with respect to `ModObj.tensorObj B D D`. -/
lemma isModHom_comul [IsLeftModCoalgebra B D] :
    @IsModHom C _ _ C _ _ B _ D (D ⊗ D) _ (ModObj.tensorObj B D D) Δ[D] :=
  @IsModHom.mk C _ _ C _ _ B _ D (D ⊗ D) _ (ModObj.tensorObj B D D) Δ[D] <| by
    change γ[B, D] ≫ Δ[D] =
      (B ◁ Δ[D]) ≫ (Δ[B] ▷ (D ⊗ D)) ≫ tensorμ B B D D ≫ (γ[B, D] ⊗ₘ γ[B, D])
    rw [← Category.assoc (B ◁ Δ[D]), ← tensorHom_def', IsLeftModCoalgebra.smul_comul]

end IsLeftModCoalgebra

/-- A left `B`-module structure on a comonoid `D` makes `D` a left `B`-module coalgebra if and
only if `γ[B, D] : B ⊗ D ⟶ D` is a comonoid morphism. -/
theorem isLeftModCoalgebra_iff_isComonHom (B D : C) [BimonObj B] [ComonObj D] [ModObj B D] :
    IsLeftModCoalgebra B D ↔ IsComonHom (M := B ⊗ D) γ[B, D] where
  mp _ := IsLeftModCoalgebra.isComonHom B D
  mpr h := ⟨h.hom_counit, by simp [h.hom_comul]⟩

/-- A left `B`-module structure on a comonoid `D` makes `D` a left `B`-module coalgebra if and
only if `ε[D]` and `Δ[D]` are left `B`-linear. -/
theorem isLeftModCoalgebra_iff_isModHom (B D : C) [BimonObj B] [ComonObj D] [ModObj B D] :
    IsLeftModCoalgebra B D ↔
      @IsModHom C _ _ C _ _ B _ D (𝟙_ C) _ (ModObj.tensorUnit B) ε[D] ∧
        @IsModHom C _ _ C _ _ B _ D (D ⊗ D) _ (ModObj.tensorObj B D D) Δ[D] := by
  refine ⟨fun _ ↦ ⟨IsLeftModCoalgebra.isModHom_counit B D,
    IsLeftModCoalgebra.isModHom_comul B D⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have hs := @IsModHom.smul_hom C _ _ C _ _ B _ D (𝟙_ C) _ (ModObj.tensorUnit B) ε[D] h1
    change γ[B, D] ≫ ε[D] = (B ◁ ε[D]) ≫ ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom at hs
    rw [← Category.assoc (B ◁ ε[D]), ← tensorHom_def'] at hs
    exact hs
  · have hs := @IsModHom.smul_hom C _ _ C _ _ B _ D (D ⊗ D) _ (ModObj.tensorObj B D D) Δ[D] h2
    change γ[B, D] ≫ Δ[D] =
      (B ◁ Δ[D]) ≫ (Δ[B] ▷ (D ⊗ D)) ≫ tensorμ B B D D ≫ (γ[B, D] ⊗ₘ γ[B, D]) at hs
    rw [← Category.assoc (B ◁ Δ[D]), ← tensorHom_def'] at hs
    exact hs

/-- Every comonoid object `D` equipped with the trivial left `B`-action `ModObj.trivial B D` is a
left `B`-module coalgebra. -/
theorem IsLeftModCoalgebra.of_trivial (B D : C) [BimonObj B] [ComonObj D] :
    let _ := ModObj.trivial B D
    IsLeftModCoalgebra B D := by
  let _ := ModObj.trivial B D
  refine ⟨?_, ?_⟩
  · change (ε[B] ▷ D ≫ (λ_ D).hom) ≫ ε[D] = (ε[B] ⊗ₘ ε[D]) ≫ (λ_ (𝟙_ C)).hom
    rw [Category.assoc, ← leftUnitor_naturality, tensorHom_def_assoc]
  · change (ε[B] ▷ D ≫ (λ_ D).hom) ≫ Δ[D] =
      (Δ[B] ⊗ₘ Δ[D]) ≫ tensorμ B B D D ≫
        ((ε[B] ▷ D ≫ (λ_ D).hom) ⊗ₘ (ε[B] ▷ D ≫ (λ_ D).hom))
    rw [Category.assoc, ← leftUnitor_naturality, tensorHom_def_assoc]
    have hsplit :
        ((ε[B] ▷ D ≫ (λ_ D).hom) ⊗ₘ (ε[B] ▷ D ≫ (λ_ D).hom)) =
          (ε[B] ▷ D ⊗ₘ ε[B] ▷ D) ≫ ((λ_ D).hom ⊗ₘ (λ_ D).hom) := by
      rw [tensorHom_comp_tensorHom]
    rw [hsplit]
    slice_rhs 3 4 => rw [← tensorμ_natural_left]
    have h1 : (Δ[B] ⊗ₘ Δ[D]) ≫ ((ε[B] ⊗ₘ ε[B]) ▷ (D ⊗ D)) =
        (ε[B] ⊗ₘ Δ[D]) ≫ ((λ_ (𝟙_ C)).inv ▷ (D ⊗ D)) := by
      rw [← tensorHom_id (ε[B] ⊗ₘ ε[B]), tensorHom_comp_tensorHom, ComonObj.counit_comul_hom,
        ← Category.id_comp Δ[D], ← tensorHom_comp_tensorHom, tensorHom_id]
    rw [← tensorHom_def_assoc]
    slice_rhs 1 2 => rw [← tensorHom_def]
    slice_rhs 1 2 => rw [h1]
    rw [Category.assoc, Category.assoc, ← tensor_left_unitality]

/-- A bimonoid object `B` with its regular left action `ModObj.regular B` is a left `B`-module
coalgebra. -/
theorem IsLeftModCoalgebra.of_regular (B : C) [BimonObj B] :
    let _ := ModObj.regular B
    IsLeftModCoalgebra B B := by
  let _ := ModObj.regular B
  exact ⟨Bimon.mul_counit B, BimonObj.mul_comul B⟩

end LeftModCoalgebra

/-! ### 3. Right Comodule Algebras -/

section RightComodAlgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- A right `B`-comodule `(A, ρ[B, A])` on a monoid object `A` is a right `B`-comodule algebra
if the coaction morphism `ρ[B, A] : A ⟶ A ⊗ B` is a monoid morphism. -/
class IsRightComodAlgebra (B A : C) [BimonObj B] [MonObj A] [RightComodObj B A] : Prop where
  /-- Compatibility of the right coaction with the monoid unit `η[A]`. -/
  coaction_one (B A) :
      η[A] ≫ ρ[B, A] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := by cat_disch
  /-- Compatibility of the right coaction with the monoid multiplication `μ[A]`. -/
  coaction_mul (B A) :
      μ[A] ≫ ρ[B, A] =
        (ρ[B, A] ⊗ₘ ρ[B, A]) ≫ tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) := by cat_disch

attribute [reassoc (attr := simp)] IsRightComodAlgebra.coaction_one
attribute [reassoc] IsRightComodAlgebra.coaction_mul

namespace IsRightComodAlgebra

variable (B A : C) [BimonObj B] [MonObj A] [RightComodObj B A]

/-- The coaction morphism `ρ[B, A] : A ⟶ A ⊗ B` of a right `B`-comodule algebra is a monoid
morphism. -/
lemma isMonHom [IsRightComodAlgebra B A] : IsMonHom ρ[B, A] where
  one_hom := IsRightComodAlgebra.coaction_one B A
  mul_hom := IsRightComodAlgebra.coaction_mul B A

end IsRightComodAlgebra

/-- A right `B`-comodule structure on a monoid `A` makes `A` a right `B`-comodule algebra if and
only if `ρ[B, A] : A ⟶ A ⊗ B` is a monoid morphism. -/
theorem isRightComodAlgebra_iff_isMonHom (B A : C) [BimonObj B] [MonObj A] [RightComodObj B A] :
    IsRightComodAlgebra B A ↔ IsMonHom ρ[B, A] where
  mp _ := IsRightComodAlgebra.isMonHom B A
  mpr h := ⟨h.one_hom, h.mul_hom⟩

/-- Every monoid object `A` equipped with the trivial right `B`-coaction `RightComodObj.trivial B A`
is a right `B`-comodule algebra. -/
theorem IsRightComodAlgebra.of_trivial (B A : C) [BimonObj B] [MonObj A] :
    let _ := RightComodObj.trivial B A
    IsRightComodAlgebra B A := by
  let _ := RightComodObj.trivial B A
  refine ⟨?_, ?_⟩
  · change η[A] ≫ (ρ_ A).inv ≫ A ◁ η[B] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])
    rw [← Category.assoc, rightUnitor_inv_naturality, unitors_inv_equal, Category.assoc,
      ← tensorHom_def]
  · change μ[A] ≫ (ρ_ A).inv ≫ A ◁ η[B] =
      ((ρ_ A).inv ≫ A ◁ η[B] ⊗ₘ (ρ_ A).inv ≫ A ◁ η[B]) ≫ tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])
    rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← tensorHom_def,
      ← tensorHom_comp_tensorHom_assoc]
    have h1 : ((A ◁ η[B]) ⊗ₘ (A ◁ η[B])) ≫ tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) =
        tensorμ A (𝟙_ C) A (𝟙_ C) ≫ (μ[A] ⊗ₘ ((η[B] ⊗ₘ η[B]) ≫ μ[B])) := by
      rw [← id_tensorHom A η[B], tensorμ_natural_assoc, tensorHom_comp_tensorHom, id_tensorHom_id,
        Category.id_comp]
    have hright :
        ((ρ_ A).inv ⊗ₘ (ρ_ A).inv) ≫ tensorμ A (𝟙_ C) A (𝟙_ C) ≫ ((A ⊗ A) ◁ (λ_ (𝟙_ C)).hom) =
          (ρ_ (A ⊗ A)).inv := by
      have hr : ((ρ_ A).hom ⊗ₘ (ρ_ A).hom) ≫ (ρ_ (A ⊗ A)).inv =
          tensorμ A (𝟙_ C) A (𝟙_ C) ≫ ((A ⊗ A) ◁ (λ_ (𝟙_ C)).hom) := by
        rw [rightUnitor_monoidal, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← hr, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    slice_rhs 2 4 => rw [h1, MonObj.one_mul_hom]
    rw [← Category.id_comp μ[A], ← tensorHom_comp_tensorHom (𝟙 (A ⊗ A)), Category.id_comp,
      id_tensorHom]
    slice_rhs 1 3 => rw [hright]

/-- A bimonoid object `B` with its regular right coaction `RightComodObj.regular B` is a right
`B`-comodule algebra. -/
theorem IsRightComodAlgebra.of_regular (B : C) [BimonObj B] :
    let _ := RightComodObj.regular B
    IsRightComodAlgebra B B := by
  let _ := RightComodObj.regular B
  exact ⟨Bimon.one_comul B, BimonObj.mul_comul B⟩

end RightComodAlgebra

/-! ### 4. The Cocommutativity Class -/

section CocommClass

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- A morphism `φ : H ⊗ M ⟶ M` out of a comonoid `H` belongs to the cocommutativity class of
`H` if `((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ ... ≫ (φ ▷ H)` equals the unswapped composition
`(Δ[H] ▷ M) ≫ ... ≫ (φ ▷ H)`. -/
class IsInCocommClass [BraidedCategory C] {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M) : Prop where
  /-- Braided cocommutativity-class equation for `φ : H ⊗ M ⟶ M`. -/
  cocomm_smul :
    (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (φ ▷ H) =
      ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫
        (α_ H M H).inv ≫ (φ ▷ H)

attribute [reassoc] IsInCocommClass.cocomm_smul

/-- Characterization of `CategoryTheory.IsInCocommClass φ` unfolding its defining equation. -/
theorem isInCocommClass_iff [BraidedCategory C] {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M) :
    IsInCocommClass φ ↔
      (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (φ ▷ H) =
        ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫
          (α_ H M H).inv ≫ (φ ▷ H) :=
  ⟨fun h ↦ h.cocomm_smul, fun h ↦ ⟨h⟩⟩

/-- When `H` is a cocommutative comonoid (`[IsCommComonObj H]`), every morphism `φ : H ⊗ M ⟶ M`
belongs to the cocommutativity class of `H`. -/
theorem isInCocommClass_of_isCommComonObj [BraidedCategory C] {H M : C} [ComonObj H]
    [IsCommComonObj H] (φ : H ⊗ M ⟶ M) : IsInCocommClass φ where
  cocomm_smul := by rw [IsCommComonObj.comul_comm]

section Symmetric

variable [SymmetricCategory C]

private lemma cocomm_smul_comp_braiding {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M) :
    ((Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (φ ▷ H)) ≫
        (β_ M H).hom =
      ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) := by
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]

private lemma cocomm_smul_swap_comp_braiding {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M) :
    (((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫
        (α_ H M H).inv ≫ (φ ▷ H)) ≫ (β_ M H).hom =
      (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) := by
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Category.assoc Δ[H],
    SymmetricCategory.symmetry, Category.comp_id]

/-- In a symmetric monoidal category, membership of `φ : H ⊗ M ⟶ M` in the cocommutativity
class of `H` implies the left-whiskered cocommutativity identity
`(Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ)` equals
`((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ)`. -/
@[reassoc]
theorem IsInCocommClass.cocomm_smul_left {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M)
    [IsInCocommClass φ] :
    (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) =
      ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) := by
  have h := congrArg (· ≫ (β_ M H).hom) (IsInCocommClass.cocomm_smul (φ := φ))
  rw [cocomm_smul_comp_braiding, cocomm_smul_swap_comp_braiding] at h
  exact h.symm

/-- In a symmetric monoidal category, `φ : H ⊗ M ⟶ M` lies in the cocommutativity class of `H`
if and only if `(Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ)` equals
`((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ)`. -/
theorem isInCocommClass_iff_left {H M : C} [ComonObj H] (φ : H ⊗ M ⟶ M) :
    IsInCocommClass φ ↔
      (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) =
        ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ φ) := by
  refine ⟨fun _ ↦ IsInCocommClass.cocomm_smul_left φ, fun h ↦ ⟨?_⟩⟩
  rw [← cancel_mono (β_ M H).hom, cocomm_smul_comp_braiding, cocomm_smul_swap_comp_braiding]
  exact h.symm

/-- The trivial action `ε[H] ▷ M ≫ (λ_ M).hom` lies in the cocommutativity class of `H`. -/
theorem IsInCocommClass.of_trivial {H M : C} [ComonObj H] :
    IsInCocommClass (ε[H] ▷ M ≫ (λ_ M).hom) := by
  rw [isInCocommClass_iff_left]
  simp only [whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc]
  slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_counit]
  slice_rhs 1 2 =>
    rw [← comp_whiskerRight, Category.assoc, ← BraidedCategory.braiding_naturality_left,
      ComonObj.counit_comul_assoc, leftUnitor_inv_braiding]

private lemma comul_braid_swap_assoc (H : C) [ComonObj H] :
    Δ[H] ≫ (β_ H H).hom ≫ (H ◁ Δ[H]) =
      (Δ[H] ≫ (H ◁ (Δ[H] ≫ (β_ H H).hom))) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫
        (α_ H H H).hom := by
  have h : (Δ[H] ≫ (β_ H H).hom ≫ (H ◁ Δ[H])) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫
        (α_ H H H).hom =
      Δ[H] ≫ (H ◁ (Δ[H] ≫ (β_ H H).hom)) := by
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, ← comp_whiskerRight_assoc,
      SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc,
      ← ComonObj.comul_assoc_assoc, whiskerLeft_comp, Iso.inv_hom_id, Category.comp_id]
  have h2 := congrArg (· ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id] using h2

private lemma cocomm_tensor_coh₁ (H M N : C) :
    ((α_ H H H).hom ▷ (M ⊗ N)) ≫ (α_ H (H ⊗ H) (M ⊗ N)).hom ≫
        (H ◁ tensorμ H H M N) ≫ (α_ H (H ⊗ M) (H ⊗ N)).inv ≫
        ((β_ H (H ⊗ M)).hom ▷ (H ⊗ N)) =
      tensorμ (H ⊗ H) H M N ≫
        (((β_ H H).hom ▷ M ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷
          (H ⊗ N)) := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_right_hom]
  monoidal

private lemma cocomm_tensor_coh₂ (H M N : C) :
    tensorμ (H ⊗ H) H M N ≫
        (((α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷ (H ⊗ N)) ≫
        (α_ (H ⊗ M) H (H ⊗ N)).hom =
      ((α_ H H H).hom ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N ≫
        ((H ⊗ M) ◁ (α_ H H N).hom) := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_left_hom]
  monoidal

private lemma cocomm_tensor_coh₃ (H M N : C) :
    (((α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom) ▷ (M ⊗ N)) ≫
        (α_ H (H ⊗ H) (M ⊗ N)).hom ≫ (H ◁ tensorμ H H M N) ≫
        (α_ H (H ⊗ M) (H ⊗ N)).inv ≫ ((β_ H (H ⊗ M)).hom ▷ (H ⊗ N)) ≫
        (α_ (H ⊗ M) H (H ⊗ N)).hom =
      tensorμ H (H ⊗ H) M N ≫ ((H ⊗ M) ◁ (α_ H H N).hom) := by
  have hnat :
      (((β_ H H).hom ▷ H) ▷ (M ⊗ N)) ≫ tensorμ (H ⊗ H) H M N ≫
          (((β_ H H).hom ▷ M) ▷ (H ⊗ N)) =
        tensorμ (H ⊗ H) H M N := by
    rw [← tensorHom_id ((β_ H H).hom ▷ M), ← id_whiskerRight H N,
      ← tensorμ_natural_left, tensorHom_id, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
      SymmetricCategory.symmetry, id_whiskerRight, id_whiskerRight, Category.id_comp]
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  slice_lhs 3 7 => rw [cocomm_tensor_coh₁]
  have hsplit :
      (((β_ H H).hom ▷ M ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷
          (H ⊗ N)) =
        (((β_ H H).hom ▷ M) ▷ (H ⊗ N)) ≫
          (((α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷ (H ⊗ N)) := by
    rw [comp_whiskerRight]
  rw [hsplit]
  simp only [Category.assoc, reassoc_of% hnat]
  have h2 := congrArg (((α_ H H H).inv ▷ (M ⊗ N)) ≫ ·) (cocomm_tensor_coh₂ H M N)
  rw [h2, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- If `φ₁ : H ⊗ M ⟶ M` and `φ₂ : H ⊗ N ⟶ N` both belong to the cocommutativity class of `H`,
then so does their diagonal tensor product action
`(Δ[H] ▷ (M ⊗ N)) ≫ tensorμ H H M N ≫ (φ₁ ⊗ₘ φ₂)`. -/
theorem IsInCocommClass.tensorObj {H M N : C} [ComonObj H] (φ₁ : H ⊗ M ⟶ M)
    (φ₂ : H ⊗ N ⟶ N) [IsInCocommClass φ₁] [IsInCocommClass φ₂] :
    IsInCocommClass ((Δ[H] ▷ (M ⊗ N)) ≫ tensorμ H H M N ≫ (φ₁ ⊗ₘ φ₂)) := by
  rw [isInCocommClass_iff_left]
  let e : H ⊗ (M ⊗ N) ⟶ M ⊗ (H ⊗ N) :=
    (α_ H M N).inv ≫ ((β_ H M).hom ▷ N) ≫ (α_ M H N).hom
  rw [← cancel_mono e]
  have hpe : ∀ (ψ : H ⊗ (M ⊗ N) ⟶ H ⊗ (H ⊗ (M ⊗ N))),
      ψ ≫ (H ◁ ((Δ[H] ▷ (M ⊗ N)) ≫ tensorμ H H M N ≫ (φ₁ ⊗ₘ φ₂))) ≫ e =
        ψ ≫ (H ◁ (Δ[H] ▷ (M ⊗ N))) ≫ (H ◁ tensorμ H H M N) ≫
          (α_ H (H ⊗ M) (H ⊗ N)).inv ≫ ((β_ H (H ⊗ M)).hom ▷ (H ⊗ N)) ≫
          ((φ₁ ▷ H) ▷ (H ⊗ N)) ≫ (α_ M H (H ⊗ N)).hom ≫ (M ◁ (H ◁ φ₂)) := by
    intro ψ
    simp only [e, whiskerLeft_comp, Category.assoc]
    congr 3
    rw [tensorHom_def, whiskerLeft_comp, Category.assoc]
    have hmid :
        (H ◁ (φ₁ ▷ (H ⊗ N))) ≫ (α_ H M (H ⊗ N)).inv ≫ ((β_ H M).hom ▷ (H ⊗ N)) =
          (α_ H (H ⊗ M) (H ⊗ N)).inv ≫ ((β_ H (H ⊗ M)).hom ▷ (H ⊗ N)) ≫
            ((φ₁ ▷ H) ▷ (H ⊗ N)) := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
        BraidedCategory.braiding_naturality_right, comp_whiskerRight]
    have htail :
        (H ◁ (M ◁ φ₂)) ≫ (α_ H M N).inv ≫ ((β_ H M).hom ▷ N) ≫ (α_ M H N).hom =
          (α_ H M (H ⊗ N)).inv ≫ ((β_ H M).hom ▷ (H ⊗ N)) ≫ (α_ M H (H ⊗ N)).hom ≫
            (M ◁ (H ◁ φ₂)) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
    rw [htail, reassoc_of% hmid]
  simp only [Category.assoc]
  rw [← Category.assoc (Δ[H] ▷ (M ⊗ N)), hpe, ← Category.assoc ((Δ[H] ≫ (β_ H H).hom) ▷ (M ⊗ N)),
    hpe]
  simp only [Category.assoc]
  have hL1 : (Δ[H] ▷ (M ⊗ N)) ≫ (α_ H H (M ⊗ N)).hom ≫ (H ◁ (Δ[H] ▷ (M ⊗ N))) =
      ((Δ[H] ≫ Δ[H] ▷ H) ▷ (M ⊗ N)) ≫ ((α_ H H H).hom ▷ (M ⊗ N)) ≫
        (α_ H (H ⊗ H) (M ⊗ N)).hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
      comp_whiskerRight, comp_whiskerRight, ← comp_whiskerRight_assoc, Category.assoc]
  have hR1 : ((Δ[H] ≫ (β_ H H).hom) ▷ (M ⊗ N)) ≫ (α_ H H (M ⊗ N)).hom ≫
        (H ◁ (Δ[H] ▷ (M ⊗ N))) =
      ((Δ[H] ≫ (H ◁ (Δ[H] ≫ (β_ H H).hom))) ▷ (M ⊗ N)) ≫
        (((α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom) ▷ (M ⊗ N)) ≫
        (α_ H (H ⊗ H) (M ⊗ N)).hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, Category.assoc Δ[H],
      comul_braid_swap_assoc, comp_whiskerRight, Category.assoc]
  have hswap1 :
      ((Δ[H] ▷ H) ▷ (M ⊗ N)) ≫ tensorμ (H ⊗ H) H M N ≫
          (((β_ H H).hom ▷ M ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷
            (H ⊗ N)) ≫ ((φ₁ ▷ H) ▷ (H ⊗ N)) =
        ((Δ[H] ▷ H) ▷ (M ⊗ N)) ≫ tensorμ (H ⊗ H) H M N ≫
          (((α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷ (H ⊗ N)) ≫
          ((φ₁ ▷ H) ▷ (H ⊗ N)) := by
    rw [← tensorHom_id Δ[H] H]
    have hnat : ((Δ[H] ⊗ₘ 𝟙 H) ▷ (M ⊗ N)) ≫ tensorμ (H ⊗ H) H M N =
        tensorμ H H M N ≫ ((Δ[H] ▷ M) ⊗ₘ 𝟙 (H ⊗ N)) := by
      rw [tensorμ_natural_left, id_whiskerRight]
    rw [reassoc_of% hnat]
    have hl :
        ((Δ[H] ▷ M) ⊗ₘ 𝟙 (H ⊗ N)) ≫
            (((β_ H H).hom ▷ M ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫
              (α_ H M H).inv) ▷ (H ⊗ N)) ≫ ((φ₁ ▷ H) ▷ (H ⊗ N)) =
          ((Δ[H] ▷ M) ⊗ₘ 𝟙 (H ⊗ N)) ≫
            (((α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷ (H ⊗ N)) ≫
            ((φ₁ ▷ H) ▷ (H ⊗ N)) := by
      simp only [← tensorHom_id _ (H ⊗ N), tensorHom_comp_tensorHom, Category.comp_id,
        Category.assoc]
      rw [← comp_whiskerRight_assoc Δ[H], ← IsInCocommClass.cocomm_smul (φ := φ₁)]
    rw [hl, ← reassoc_of% hnat, tensorHom_id]
  have hmidL :
      ((Δ[H] ≫ Δ[H] ▷ H) ▷ (M ⊗ N)) ≫ tensorμ (H ⊗ H) H M N ≫
          (((α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv) ▷ (H ⊗ N)) ≫
          ((φ₁ ▷ H) ▷ (H ⊗ N)) ≫ (α_ M H (H ⊗ N)).hom ≫ (M ◁ (H ◁ φ₂)) =
        (Δ[H] ▷ (M ⊗ N)) ≫ ((H ◁ Δ[H]) ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N ≫
          ((H ⊗ M) ◁ (α_ H H N).hom) ≫ ((H ⊗ M) ◁ (H ◁ φ₂)) ≫ (φ₁ ▷ (H ⊗ N)) := by
    rw [associator_naturality_left_assoc, reassoc_of% (cocomm_tensor_coh₂ H M N),
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc Δ[H],
      ← ComonObj.comul_assoc, comp_whiskerRight, ← whisker_exchange]
  have hswap2 :
      ((H ◁ Δ[H]) ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N ≫ ((H ⊗ M) ◁ (α_ H H N).hom) ≫
          ((H ⊗ M) ◁ (H ◁ φ₂)) =
        ((H ◁ (Δ[H] ≫ (β_ H H).hom)) ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N ≫
          ((H ⊗ M) ◁ (α_ H H N).hom) ≫ ((H ⊗ M) ◁ (H ◁ φ₂)) := by
    have hnat : ((𝟙 H ⊗ₘ Δ[H]) ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N =
        tensorμ H H M N ≫ ((H ⊗ M) ◁ (Δ[H] ▷ N)) := by
      rw [tensorμ_natural_left, id_whiskerRight, ← id_tensorHom]
    have hnat' : ((𝟙 H ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) ▷ (M ⊗ N)) ≫ tensorμ H (H ⊗ H) M N =
        tensorμ H H M N ≫ ((H ⊗ M) ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ N)) := by
      rw [tensorμ_natural_left, id_whiskerRight, ← id_tensorHom]
    rw [id_tensorHom] at hnat hnat'
    rw [reassoc_of% hnat, reassoc_of% hnat', ← whiskerLeft_comp, ← whiskerLeft_comp,
      IsInCocommClass.cocomm_smul_left φ₂, whiskerLeft_comp, whiskerLeft_comp]
  rw [reassoc_of% hL1, reassoc_of% (cocomm_tensor_coh₁ H M N), comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hswap1, ← comp_whiskerRight_assoc, hmidL]
  rw [reassoc_of% hR1, associator_naturality_left_assoc, ← whisker_exchange,
    reassoc_of% (cocomm_tensor_coh₃ H M N)]
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% hswap2]

end Symmetric

end CocommClass

end CategoryTheory
