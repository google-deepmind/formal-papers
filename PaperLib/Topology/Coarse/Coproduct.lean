/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Coarse.Hyperballean

/-!
# Coproduct Coarse Structures and Product/Coproduct Map Functoriality

This module develops the binary coproduct (disjoint union) coarse structure on `X ⊕ Y` (in the
sense of Zava) together with functoriality of `Sum.map`, `Equiv.sumCongr`, and `Equiv.prodCongr`,
distributivity asymorphisms between binary products and coproducts, and concrete disconnection and
integer-translation witnesses.

1. **Disjoint-union entourages (`CoarseSpace.sumEntourage`)**: block-diagonal binary relations
   `(Prod.map Sum.inl Sum.inl '' E₁) ∪ (Prod.map Sum.inr Sum.inr '' E₂)` on `X ⊕ Y`, membership
   characterizations, monotonicity, compatibility with diagonal, union, inversion, and relational
   composition, and exact reconstruction of subrelations via `Sum.inl`/`Sum.inr` pullbacks.
2. **Coproduct coarse space (`CoarseSpace.sum`, `CoarseSpace.instCoarseSpaceSum`)**: the
   categorical coproduct coarse structure on `X ⊕ Y` whose controlled relations are exactly the
   block-diagonal entourages `sumEntourage E₁ E₂`, base transfer, identity
   `CoarseSpace.sum cX cY = map Sum.inl cX ⊔ map Sum.inr cY`, coarse embeddings `Sum.inl` and
   `Sum.inr`, and the universal property for `Sum.elim`.
3. **Coproduct map functoriality**: transfer (including biconditional characterizations) of
   `IsBornologous`, `IsCoarseEmbedding`, `IsAsymorphism`, `IsAsymorphic`, `IsCoarselyClose`,
   `IsCoarseEquiv`, and `IsCoarselyEquivalent` along `Sum.map` and `Equiv.sumCongr`.
4. **Product asymorphisms and structural equivalences**: `CoarseSpace.IsCoarselyClose.prodMap`,
   `CoarseSpace.IsAsymorphism.prodCongr`, and `CoarseSpace.IsAsymorphic.prod` complementing
   `CoarseSpace.IsBornologous.prodMap`, `CoarseSpace.IsCoarseEmbedding.prodMap`, and
   `CoarseSpace.IsCoarseEquiv.prodMap` from `PaperLib.Topology.Coarse.Maps`, together with
   commutativity, associativity, and distributivity asymorphisms for products and coproducts.
5. **Disconnection and concrete witnesses**: absence of coarse connectivity between summands
   (`CoarseSpace.not_coarselyConnectedRel_inl_inr`, `CoarseSpace.not_isConnected_sum`), and
   concrete integer translation asymorphisms on `ℤ ⊕ ℤ` and `ℤ × ℤ`.

All theorems in this module are proved under standard Lean axioms.

## Main definitions

- `CoarseSpace.sumEntourage`: block-diagonal entourage on `X ⊕ Y` induced by relations on `X` and
  `Y`.
- `CoarseSpace.sum`, `CoarseSpace.instCoarseSpaceSum`: the binary coproduct coarse structure on
  `X ⊕ Y`.

## Main results

- `CoarseSpace.mem_sumEntourage_iff`, `CoarseSpace.sumEntourage_mono`,
  `CoarseSpace.sumEntourage_id`, `CoarseSpace.sumEntourage_empty`,
  `CoarseSpace.sumEntourage_union`, `CoarseSpace.sumEntourage_inv`,
  `CoarseSpace.sumEntourage_comp`, `CoarseSpace.preimage_inl_sumEntourage`,
  `CoarseSpace.preimage_inr_sumEntourage`, `CoarseSpace.eq_sumEntourage_preimage_of_subset`.
- `CoarseSpace.isControlled_sum_iff`, `CoarseSpace.isControlled_sum_iff_subset`,
  `CoarseSpace.isControlled_sumEntourage`, `CoarseSpace.IsBase.sumEntourage_image2`,
  `CoarseSpace.sum_eq_map_sup_map`, `CoarseSpace.isBornologous_inl`,
  `CoarseSpace.isBornologous_inr`, `CoarseSpace.isCoarseEmbedding_inl`,
  `CoarseSpace.isCoarseEmbedding_inr`, `CoarseSpace.isBornologous_sumElim_iff`,
  `CoarseSpace.IsBornologous.sumElim`.
- `CoarseSpace.IsBornologous.sumMap`, `CoarseSpace.isBornologous_sumMap_iff`,
  `CoarseSpace.IsCoarseEmbedding.sumMap`, `CoarseSpace.isCoarseEmbedding_sumMap_iff`,
  `CoarseSpace.IsAsymorphism.sumCongr`, `CoarseSpace.isAsymorphism_sumCongr_iff`,
  `CoarseSpace.IsAsymorphic.sum`, `CoarseSpace.IsCoarselyClose.sumMap`,
  `CoarseSpace.IsCoarseEquiv.sumMap`, `CoarseSpace.IsCoarselyEquivalent.sum`.
- `CoarseSpace.IsCoarselyClose.prodMap`, `CoarseSpace.IsAsymorphism.prodCongr`,
  `CoarseSpace.IsAsymorphic.prod`, `CoarseSpace.isAsymorphism_prodComm`,
  `CoarseSpace.isAsymorphism_prodAssoc`, `CoarseSpace.isAsymorphism_sumComm`,
  `CoarseSpace.isAsymorphism_sumAssoc`, `CoarseSpace.isAsymorphism_prodSumDistrib`,
  `CoarseSpace.isAsymorphism_sumProdDistrib`.
- `CoarseSpace.not_coarselyConnectedRel_inl_inr`, `CoarseSpace.not_coarselyConnectedRel_inr_inl`,
  `CoarseSpace.not_isConnected_sum`, `CoarseSpace.isAsymorphism_addRight_int`,
  `CoarseSpace.isAsymorphism_sumCongr_addRight_int`,
  `CoarseSpace.isAsymorphism_prodCongr_addRight_int`, `CoarseSpace.not_isConnected_sum_int`.

## References

- D. Dikranjan, I. V. Protasov, K. D. Protasova, and N. Zava, *Balleans, hyperballeans and ideals*,
  Applied General Topology 20 (2019), no. 2, 431–447, `doi:10.4995/agt.2019.11645`.
- I. V. Protasov and T. O. Banakh, *Ball structures and colorings of graphs and groups*,
  VNTL Publishers, Lviv, 2003.
- J. Roe, *Lectures on Coarse Geometry*, University Lecture Series 31,
  American Mathematical Society, Providence, RI, 2003, `doi:10.1090/ulect/031`.
- N. Zava, *Cowellpoweredness and closure operators in categories of coarse spaces*,
  Topology and its Applications 267 (2019), 106899, `doi:10.1016/j.topol.2019.106899`.
* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).

## Tags

coarse space, coproduct coarse structure, disjoint union, asymorphism, distributivity
-/

public section

open Function Set
open scoped SetRel

namespace CoarseSpace

/-! ### 1. Disjoint-Union Entourages -/

section SumEntourage

variable {X Y : Type*}

/-- The block-diagonal entourage on `X ⊕ Y` induced by relations `E₁` on `X` and `E₂` on `Y`,
relating only pairs within the same summand. -/
@[expose] def sumEntourage (E₁ : SetRel X X) (E₂ : SetRel Y Y) : SetRel (X ⊕ Y) (X ⊕ Y) :=
  (Prod.map Sum.inl Sum.inl '' E₁) ∪ (Prod.map Sum.inr Sum.inr '' E₂)

/-- Definitional unfolding of `CoarseSpace.sumEntourage`. -/
theorem sumEntourage_def (E₁ : SetRel X X) (E₂ : SetRel Y Y) :
    sumEntourage E₁ E₂ =
      (Prod.map Sum.inl Sum.inl '' E₁) ∪ (Prod.map Sum.inr Sum.inr '' E₂) := by
  rfl

/-- Membership characterization for `CoarseSpace.sumEntourage`. -/
@[simp, grind =] theorem mem_sumEntourage_iff {E₁ : SetRel X X} {E₂ : SetRel Y Y}
    {p : (X ⊕ Y) × (X ⊕ Y)} :
    p ∈ sumEntourage E₁ E₂ ↔
      (∃ x₁ x₂, (x₁, x₂) ∈ E₁ ∧ p = (Sum.inl x₁, Sum.inl x₂)) ∨
        (∃ y₁ y₂, (y₁, y₂) ∈ E₂ ∧ p = (Sum.inr y₁, Sum.inr y₂)) := by
  rw [sumEntourage_def, Set.mem_union, Set.mem_image, Set.mem_image]
  constructor
  · rintro (⟨⟨x₁, x₂⟩, hx, rfl⟩ | ⟨⟨y₁, y₂⟩, hy, rfl⟩)
    · exact Or.inl ⟨x₁, x₂, hx, rfl⟩
    · exact Or.inr ⟨y₁, y₂, hy, rfl⟩
  · rintro (⟨x₁, x₂, hx, rfl⟩ | ⟨y₁, y₂, hy, rfl⟩)
    · exact Or.inl ⟨(x₁, x₂), hx, rfl⟩
    · exact Or.inr ⟨(y₁, y₂), hy, rfl⟩

/-- Left-summand pairs belong to `sumEntourage E₁ E₂` iff they belong to `E₁`. -/
theorem mem_sumEntourage_inl_inl {E₁ : SetRel X X} {E₂ : SetRel Y Y} {x₁ x₂ : X} :
    (Sum.inl x₁, Sum.inl x₂) ∈ sumEntourage E₁ E₂ ↔ (x₁, x₂) ∈ E₁ := by
  simp

/-- Right-summand pairs belong to `sumEntourage E₁ E₂` iff they belong to `E₂`. -/
theorem mem_sumEntourage_inr_inr {E₁ : SetRel X X} {E₂ : SetRel Y Y} {y₁ y₂ : Y} :
    (Sum.inr y₁, Sum.inr y₂) ∈ sumEntourage E₁ E₂ ↔ (y₁, y₂) ∈ E₂ := by
  simp

/-- Cross-summand pairs `(Sum.inl x, Sum.inr y)` never belong to `sumEntourage E₁ E₂`. -/
theorem not_mem_sumEntourage_inl_inr {E₁ : SetRel X X} {E₂ : SetRel Y Y} {x : X} {y : Y} :
    (Sum.inl x, Sum.inr y) ∉ sumEntourage E₁ E₂ := by
  simp

/-- Cross-summand pairs `(Sum.inr y, Sum.inl x)` never belong to `sumEntourage E₁ E₂`. -/
theorem not_mem_sumEntourage_inr_inl {E₁ : SetRel X X} {E₂ : SetRel Y Y} {y : Y} {x : X} :
    (Sum.inr y, Sum.inl x) ∉ sumEntourage E₁ E₂ := by
  simp

/-- `CoarseSpace.sumEntourage` is monotone in both arguments. -/
@[gcongr] theorem sumEntourage_mono {E₁ F₁ : SetRel X X} {E₂ F₂ : SetRel Y Y}
    (h₁ : E₁ ⊆ F₁) (h₂ : E₂ ⊆ F₂) :
    sumEntourage E₁ E₂ ⊆ sumEntourage F₁ F₂ :=
  Set.union_subset_union (Set.image_mono h₁) (Set.image_mono h₂)

/-- The block-diagonal entourage of diagonals is the diagonal on `X ⊕ Y`. -/
theorem sumEntourage_id :
    sumEntourage (SetRel.id : SetRel X X) (SetRel.id : SetRel Y Y) = SetRel.id := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [eq_comm]

/-- The block-diagonal entourage of empty relations is empty. -/
theorem sumEntourage_empty :
    sumEntourage (∅ : SetRel X X) (∅ : SetRel Y Y) = ∅ := by
  simp [sumEntourage_def]

/-- `CoarseSpace.sumEntourage` distributes over binary unions. -/
theorem sumEntourage_union (E₁ F₁ : SetRel X X) (E₂ F₂ : SetRel Y Y) :
    sumEntourage (E₁ ∪ F₁) (E₂ ∪ F₂) = sumEntourage E₁ E₂ ∪ sumEntourage F₁ F₂ := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- Relational inversion commutes with `CoarseSpace.sumEntourage`. -/
theorem sumEntourage_inv (E₁ : SetRel X X) (E₂ : SetRel Y Y) :
    (sumEntourage E₁ E₂).inv = sumEntourage E₁.inv E₂.inv := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- Relational composition commutes with `CoarseSpace.sumEntourage`. -/
theorem sumEntourage_comp (E₁ F₁ : SetRel X X) (E₂ F₂ : SetRel Y Y) :
    sumEntourage E₁ E₂ ○ sumEntourage F₁ F₂ = sumEntourage (E₁ ○ F₁) (E₂ ○ F₂) := by
  ext ⟨a, c⟩
  constructor
  · rintro ⟨b, hab, hbc⟩
    cases a <;> cases b <;> cases c
    · exact mem_sumEntourage_inl_inl.mpr
        ⟨_, mem_sumEntourage_inl_inl.mp hab, mem_sumEntourage_inl_inl.mp hbc⟩
    · exact False.elim (not_mem_sumEntourage_inl_inr hbc)
    · exact False.elim (not_mem_sumEntourage_inl_inr hab)
    · exact False.elim (not_mem_sumEntourage_inl_inr hab)
    · exact False.elim (not_mem_sumEntourage_inr_inl hab)
    · exact False.elim (not_mem_sumEntourage_inr_inl hab)
    · exact False.elim (not_mem_sumEntourage_inr_inl hbc)
    · exact mem_sumEntourage_inr_inr.mpr
        ⟨_, mem_sumEntourage_inr_inr.mp hab, mem_sumEntourage_inr_inr.mp hbc⟩
  · intro hac
    cases a <;> cases c
    · obtain ⟨x, h₁, h₂⟩ := mem_sumEntourage_inl_inl.mp hac
      exact ⟨Sum.inl x, mem_sumEntourage_inl_inl.mpr h₁, mem_sumEntourage_inl_inl.mpr h₂⟩
    · exact False.elim (not_mem_sumEntourage_inl_inr hac)
    · exact False.elim (not_mem_sumEntourage_inr_inl hac)
    · obtain ⟨y, h₁, h₂⟩ := mem_sumEntourage_inr_inr.mp hac
      exact ⟨Sum.inr y, mem_sumEntourage_inr_inr.mpr h₁, mem_sumEntourage_inr_inr.mpr h₂⟩

/-- Pulling back `sumEntourage E₁ E₂` along `Sum.inl × Sum.inl` recovers `E₁`. -/
@[simp] theorem preimage_inl_sumEntourage (E₁ : SetRel X X) (E₂ : SetRel Y Y) :
    Prod.map Sum.inl Sum.inl ⁻¹' sumEntourage E₁ E₂ = E₁ := by
  ext ⟨x₁, x₂⟩
  simp

/-- Pulling back `sumEntourage E₁ E₂` along `Sum.inr × Sum.inr` recovers `E₂`. -/
@[simp] theorem preimage_inr_sumEntourage (E₁ : SetRel X X) (E₂ : SetRel Y Y) :
    Prod.map Sum.inr Sum.inr ⁻¹' sumEntourage E₁ E₂ = E₂ := by
  ext ⟨y₁, y₂⟩
  simp

/-- Any subrelation `E ⊆ sumEntourage E₁ E₂` contains no cross-summand pairs and equals the
`sumEntourage` of its `Sum.inl` and `Sum.inr` pullbacks. -/
theorem eq_sumEntourage_preimage_of_subset {E : SetRel (X ⊕ Y) (X ⊕ Y)}
    {E₁ : SetRel X X} {E₂ : SetRel Y Y} (hE : E ⊆ sumEntourage E₁ E₂) :
    E = sumEntourage (Prod.map Sum.inl Sum.inl ⁻¹' E) (Prod.map Sum.inr Sum.inr ⁻¹' E) := by
  ext ⟨a, b⟩
  constructor
  · intro hab
    have hmem := hE hab
    cases a <;> cases b
    · exact mem_sumEntourage_inl_inl.mpr hab
    · exact False.elim (not_mem_sumEntourage_inl_inr hmem)
    · exact False.elim (not_mem_sumEntourage_inr_inl hmem)
    · exact mem_sumEntourage_inr_inr.mpr hab
  · cases a <;> cases b <;> simp

end SumEntourage

/-! ### 2. The Coproduct Coarse Space -/

section CoproductStructure

variable {X Y Z : Type*}

/-- The **binary coproduct coarse structure** on `X ⊕ Y`, whose controlled relations are the
block-diagonal entourages `sumEntourage E₁ E₂` for `E₁` controlled on `X` and `E₂` controlled on
`Y`. -/
@[expose, instance_reducible]
def sum (cX : CoarseSpace X) (cY : CoarseSpace Y) : CoarseSpace (X ⊕ Y) :=
  ofIsControlled
    {E : SetRel (X ⊕ Y) (X ⊕ Y) |
      ∃ E₁ E₂, @IsControlled X cX E₁ ∧ @IsControlled Y cY E₂ ∧ E = sumEntourage E₁ E₂}
    ⟨SetRel.id, SetRel.id, @isControlled_id X cX, @isControlled_id Y cY, sumEntourage_id.symm⟩
    (by
      rintro E F ⟨E₁, E₂, h₁, h₂, rfl⟩ hFE
      refine ⟨Prod.map Sum.inl Sum.inl ⁻¹' F, Prod.map Sum.inr Sum.inr ⁻¹' F, ?_, ?_,
        eq_sumEntourage_preimage_of_subset hFE⟩
      · exact @IsControlled.mono X cX _ _ h₁
          ((Set.preimage_mono hFE).trans (preimage_inl_sumEntourage E₁ E₂).subset)
      · exact @IsControlled.mono Y cY _ _ h₂
          ((Set.preimage_mono hFE).trans (preimage_inr_sumEntourage E₁ E₂).subset))
    (by
      rintro E F ⟨E₁, E₂, hE₁, hE₂, rfl⟩ ⟨F₁, F₂, hF₁, hF₂, rfl⟩
      exact ⟨E₁ ∪ F₁, E₂ ∪ F₂, @IsControlled.union X cX _ _ hE₁ hF₁,
        @IsControlled.union Y cY _ _ hE₂ hF₂, (sumEntourage_union E₁ F₁ E₂ F₂).symm⟩)
    (by
      rintro E ⟨E₁, E₂, h₁, h₂, rfl⟩
      exact ⟨E₁.inv, E₂.inv, @IsControlled.inv X cX _ h₁, @IsControlled.inv Y cY _ h₂,
        sumEntourage_inv E₁ E₂⟩)
    (by
      rintro E F ⟨E₁, E₂, hE₁, hE₂, rfl⟩ ⟨F₁, F₂, hF₁, hF₂, rfl⟩
      exact ⟨E₁ ○ F₁, E₂ ○ F₂, @IsControlled.comp X cX _ _ hE₁ hF₁,
        @IsControlled.comp Y cY _ _ hE₂ hF₂, sumEntourage_comp E₁ F₁ E₂ F₂⟩)

/-- Canonical binary coproduct `CoarseSpace` instance on `X ⊕ Y`. -/
instance instCoarseSpaceSum [cX : CoarseSpace X] [cY : CoarseSpace Y] :
    CoarseSpace (X ⊕ Y) :=
  sum cX cY

/-- Exact characterization of controlled relations in `CoarseSpace.sum cX cY`. -/
theorem isControlled_sum_iff {cX : CoarseSpace X} {cY : CoarseSpace Y}
    {E : SetRel (X ⊕ Y) (X ⊕ Y)} :
    @IsControlled (X ⊕ Y) (CoarseSpace.sum cX cY) E ↔
      ∃ E₁ E₂, @IsControlled X cX E₁ ∧ @IsControlled Y cY E₂ ∧ E = sumEntourage E₁ E₂ :=
  Iff.rfl

/-- Inclusion characterization of controlled relations in `CoarseSpace.sum cX cY`. -/
theorem isControlled_sum_iff_subset {cX : CoarseSpace X} {cY : CoarseSpace Y}
    {E : SetRel (X ⊕ Y) (X ⊕ Y)} :
    @IsControlled (X ⊕ Y) (CoarseSpace.sum cX cY) E ↔
      ∃ E₁ E₂, @IsControlled X cX E₁ ∧ @IsControlled Y cY E₂ ∧ E ⊆ sumEntourage E₁ E₂ := by
  constructor
  · rintro ⟨E₁, E₂, h₁, h₂, rfl⟩
    exact ⟨E₁, E₂, h₁, h₂, Subset.rfl⟩
  · rintro ⟨E₁, E₂, h₁, h₂, hsub⟩
    exact @IsControlled.mono (X ⊕ Y) (sum cX cY) _ _ ⟨E₁, E₂, h₁, h₂, rfl⟩ hsub

/-- If `E₁` and `E₂` are controlled, then `sumEntourage E₁ E₂` is controlled in `X ⊕ Y`. -/
theorem isControlled_sumEntourage [CoarseSpace X] [CoarseSpace Y]
    {E₁ : SetRel X X} {E₂ : SetRel Y Y} (h₁ : IsControlled E₁) (h₂ : IsControlled E₂) :
    IsControlled (sumEntourage E₁ E₂) :=
  ⟨E₁, E₂, h₁, h₂, rfl⟩

/-- Binary bases on `X` and `Y` combine via `CoarseSpace.sumEntourage` to form a coarse base on
`X ⊕ Y`. -/
theorem IsBase.sumEntourage_image2 [CoarseSpace X] [CoarseSpace Y]
    {ℬ₁ : Set (SetRel X X)} {ℬ₂ : Set (SetRel Y Y)} (hℬ₁ : IsBase ℬ₁) (hℬ₂ : IsBase ℬ₂) :
    IsBase (Set.image2 sumEntourage ℬ₁ ℬ₂) := by
  refine ⟨?_, fun E hE ↦ ?_⟩
  · rintro _ ⟨E₁, hE₁, E₂, hE₂, rfl⟩
    exact isControlled_sumEntourage (hℬ₁.isControlled hE₁) (hℬ₂.isControlled hE₂)
  · rcases isControlled_sum_iff.mp hE with ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    obtain ⟨F₁, hF₁, hsub₁⟩ := hℬ₁.exists_subset hE₁
    obtain ⟨F₂, hF₂, hsub₂⟩ := hℬ₂.exists_subset hE₂
    exact ⟨sumEntourage F₁ F₂, Set.mem_image2_of_mem hF₁ hF₂, sumEntourage_mono hsub₁ hsub₂⟩

/-- The canonical left inclusion `Sum.inl : X → X ⊕ Y` is bornologous. -/
theorem isBornologous_inl [CoarseSpace X] [CoarseSpace Y] :
    IsBornologous (Sum.inl : X → X ⊕ Y) := fun E hE ↦
  isControlled_sum_iff_subset.mpr ⟨E, ∅, hE, isControlled_empty, Set.subset_union_left⟩

/-- The canonical right inclusion `Sum.inr : Y → X ⊕ Y` is bornologous. -/
theorem isBornologous_inr [CoarseSpace X] [CoarseSpace Y] :
    IsBornologous (Sum.inr : Y → X ⊕ Y) := fun E hE ↦
  isControlled_sum_iff_subset.mpr ⟨∅, E, isControlled_empty, hE, Set.subset_union_right⟩

/-- The canonical left inclusion `Sum.inl : X → X ⊕ Y` is a coarse embedding. -/
theorem isCoarseEmbedding_inl [CoarseSpace X] [CoarseSpace Y] :
    IsCoarseEmbedding (Sum.inl : X → X ⊕ Y) := by
  refine ⟨isBornologous_inl, fun F hF ↦ ?_⟩
  rcases isControlled_sum_iff.mp hF with ⟨F₁, F₂, hF₁, _, rfl⟩
  simpa using hF₁

/-- The canonical right inclusion `Sum.inr : Y → X ⊕ Y` is a coarse embedding. -/
theorem isCoarseEmbedding_inr [CoarseSpace X] [CoarseSpace Y] :
    IsCoarseEmbedding (Sum.inr : Y → X ⊕ Y) := by
  refine ⟨isBornologous_inr, fun F hF ↦ ?_⟩
  rcases isControlled_sum_iff.mp hF with ⟨F₁, F₂, _, hF₂, rfl⟩
  simpa using hF₂

/-- Universal property of `CoarseSpace.sum`: `Sum.elim f g` is bornologous iff both `f` and `g`
are bornologous. -/
theorem isBornologous_sumElim_iff [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]
    {f : X → Z} {g : Y → Z} :
    IsBornologous (Sum.elim f g) ↔ IsBornologous f ∧ IsBornologous g := by
  constructor
  · intro hfg
    exact ⟨hfg.comp isBornologous_inl, hfg.comp isBornologous_inr⟩
  · rintro ⟨hf, hg⟩ E hE
    rcases isControlled_sum_iff.mp hE with ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    have himg :
        Prod.map (Sum.elim f g) (Sum.elim f g) '' sumEntourage E₁ E₂ =
          (Prod.map f f '' E₁) ∪ (Prod.map g g '' E₂) := by
      rw [sumEntourage_def, Set.image_union, ← Set.image_comp, ← Set.image_comp]
      rfl
    rw [himg]
    exact (hf hE₁).union (hg hE₂)

/-- Copairing `Sum.elim f g` of two bornologous maps is bornologous on `X ⊕ Y`. -/
theorem IsBornologous.sumElim [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]
    {f : X → Z} {g : Y → Z} (hf : IsBornologous f) (hg : IsBornologous g) :
    IsBornologous (Sum.elim f g) :=
  isBornologous_sumElim_iff.mpr ⟨hf, hg⟩

/-- `CoarseSpace.sum cX cY` is the lattice supremum of the pushforward coarse structures along
`Sum.inl` and `Sum.inr`. -/
theorem sum_eq_map_sup_map (cX : CoarseSpace X) (cY : CoarseSpace Y) :
    CoarseSpace.sum cX cY = map Sum.inl cX ⊔ map Sum.inr cY := by
  apply le_antisymm
  · intro E hE
    rcases isControlled_sum_iff.mp hE with ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    have h₁ : @IsControlled (X ⊕ Y) (map Sum.inl cX ⊔ map Sum.inr cY)
        (Prod.map Sum.inl Sum.inl '' E₁) :=
      (le_sup_left : map Sum.inl cX ≤ map Sum.inl cX ⊔ map Sum.inr cY)
        (isControlled_map_image hE₁)
    have h₂ : @IsControlled (X ⊕ Y) (map Sum.inl cX ⊔ map Sum.inr cY)
        (Prod.map Sum.inr Sum.inr '' E₂) :=
      (le_sup_right : map Sum.inr cY ≤ map Sum.inl cX ⊔ map Sum.inr cY)
        (isControlled_map_image hE₂)
    exact @IsControlled.union (X ⊕ Y) (map Sum.inl cX ⊔ map Sum.inr cY) _ _ h₁ h₂
  · refine sup_le ?_ ?_
    · exact (@isBornologous_iff_map_le X (X ⊕ Y) cX (sum cX cY) Sum.inl).mp
        (@isBornologous_inl X Y cX cY)
    · exact (@isBornologous_iff_map_le Y (X ⊕ Y) cY (sum cX cY) Sum.inr).mp
        (@isBornologous_inr X Y cX cY)

end CoproductStructure

/-! ### 3. Coproduct Map Functoriality -/

section CoproductFunctoriality

variable {S₁ S₂ X₁ X₂ Y₁ Y₂ : Type*}

/-- Direct image of a block-diagonal entourage under `Sum.map f₁ f₂`. -/
theorem image_sumMap_sumEntourage (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂)
    (E₁ : SetRel X₁ X₁) (E₂ : SetRel X₂ X₂) :
    Prod.map (Sum.map f₁ f₂) (Sum.map f₁ f₂) '' sumEntourage E₁ E₂ =
      sumEntourage (Prod.map f₁ f₁ '' E₁) (Prod.map f₂ f₂ '' E₂) := by
  rw [sumEntourage_def, sumEntourage_def, Set.image_union, ← Set.image_comp, ← Set.image_comp,
    ← Set.image_comp, ← Set.image_comp]
  rfl

/-- Preimage of a block-diagonal entourage under `Sum.map f₁ f₂`. -/
theorem preimage_sumMap_sumEntourage (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂)
    (F₁ : SetRel Y₁ Y₁) (F₂ : SetRel Y₂ Y₂) :
    Prod.map (Sum.map f₁ f₂) (Sum.map f₁ f₂) ⁻¹' sumEntourage F₁ F₂ =
      sumEntourage (Prod.map f₁ f₁ ⁻¹' F₁) (Prod.map f₂ f₂ ⁻¹' F₂) := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- Coproduct map `Sum.map f₁ f₂` of two bornologous maps is bornologous. -/
theorem IsBornologous.sumMap [CoarseSpace X₁] [CoarseSpace X₂] [CoarseSpace Y₁] [CoarseSpace Y₂]
    {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} (hf₁ : IsBornologous f₁) (hf₂ : IsBornologous f₂) :
    IsBornologous (Sum.map f₁ f₂) := by
  intro E hE
  rcases isControlled_sum_iff.mp hE with ⟨E₁, E₂, hE₁, hE₂, rfl⟩
  rw [image_sumMap_sumEntourage]
  exact isControlled_sumEntourage (hf₁ hE₁) (hf₂ hE₂)

/-- `Sum.map f₁ f₂` is bornologous iff both `f₁` and `f₂` are bornologous. -/
theorem isBornologous_sumMap_iff [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} :
    IsBornologous (Sum.map f₁ f₂) ↔ IsBornologous f₁ ∧ IsBornologous f₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf₁, hf₂⟩ ↦ hf₁.sumMap hf₂⟩
  · intro E hE
    have hcomp : IsBornologous (Sum.inl ∘ f₁ : X₁ → Y₁ ⊕ Y₂) := h.comp isBornologous_inl
    have hctrl :
        IsControlled (Prod.map (Sum.inl : Y₁ → Y₁ ⊕ Y₂) Sum.inl '' (Prod.map f₁ f₁ '' E)) := by
      rw [← Set.image_comp]
      exact hcomp hE
    exact (isCoarseEmbedding_inl (Y := Y₂)).isControlled_image_iff.mp hctrl
  · intro E hE
    have hcomp : IsBornologous (Sum.inr ∘ f₂ : X₂ → Y₁ ⊕ Y₂) := h.comp isBornologous_inr
    have hctrl :
        IsControlled (Prod.map (Sum.inr : Y₂ → Y₁ ⊕ Y₂) Sum.inr '' (Prod.map f₂ f₂ '' E)) := by
      rw [← Set.image_comp]
      exact hcomp hE
    exact (isCoarseEmbedding_inr (X := Y₁)).isControlled_image_iff.mp hctrl

/-- Coproduct map `Sum.map f₁ f₂` of two coarse embeddings is a coarse embedding. -/
theorem IsCoarseEmbedding.sumMap [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (hf₁ : IsCoarseEmbedding f₁) (hf₂ : IsCoarseEmbedding f₂) :
    IsCoarseEmbedding (Sum.map f₁ f₂) := by
  refine ⟨hf₁.isBornologous.sumMap hf₂.isBornologous, fun F hF ↦ ?_⟩
  rcases isControlled_sum_iff.mp hF with ⟨F₁, F₂, hF₁, hF₂, rfl⟩
  rw [preimage_sumMap_sumEntourage]
  exact isControlled_sumEntourage (hf₁.preimage_isControlled hF₁) (hf₂.preimage_isControlled hF₂)

/-- `Sum.map f₁ f₂` is a coarse embedding iff both `f₁` and `f₂` are coarse embeddings. -/
theorem isCoarseEmbedding_sumMap_iff [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} :
    IsCoarseEmbedding (Sum.map f₁ f₂) ↔ IsCoarseEmbedding f₁ ∧ IsCoarseEmbedding f₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hf₁, hf₂⟩ ↦ hf₁.sumMap hf₂⟩
  have ⟨hb₁, hb₂⟩ := isBornologous_sumMap_iff.mp h.isBornologous
  exact ⟨IsCoarseEmbedding.of_comp hb₁ (isBornologous_inl (Y := Y₂)) (h.comp isCoarseEmbedding_inl),
    IsCoarseEmbedding.of_comp hb₂ (isBornologous_inr (X := Y₁)) (h.comp isCoarseEmbedding_inr)⟩

/-- Coproduct equivalence `Equiv.sumCongr e₁ e₂` of two asymorphisms is an asymorphism. -/
theorem IsAsymorphism.sumCongr [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {e₁ : X₁ ≃ Y₁} {e₂ : X₂ ≃ Y₂}
    (he₁ : IsAsymorphism e₁) (he₂ : IsAsymorphism e₂) :
    IsAsymorphism (Equiv.sumCongr e₁ e₂) :=
  ⟨he₁.isBornologous.sumMap he₂.isBornologous,
    he₁.isBornologous_symm.sumMap he₂.isBornologous_symm⟩

/-- `Equiv.sumCongr e₁ e₂` is an asymorphism iff both `e₁` and `e₂` are asymorphisms. -/
theorem isAsymorphism_sumCongr_iff [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {e₁ : X₁ ≃ Y₁} {e₂ : X₂ ≃ Y₂} :
    IsAsymorphism (Equiv.sumCongr e₁ e₂) ↔ IsAsymorphism e₁ ∧ IsAsymorphism e₂ := by
  rw [isAsymorphism_iff, isAsymorphism_iff, isAsymorphism_iff]
  change IsBornologous (Sum.map e₁ e₂) ∧ IsBornologous (Sum.map e₁.symm e₂.symm) ↔ _
  rw [isBornologous_sumMap_iff, isBornologous_sumMap_iff]
  tauto

/-- Coproducts preserve coarse asymorphism. -/
theorem IsAsymorphic.sum [CoarseSpace X₁] [CoarseSpace X₂] [CoarseSpace Y₁] [CoarseSpace Y₂]
    (h₁ : IsAsymorphic X₁ Y₁) (h₂ : IsAsymorphic X₂ Y₂) :
    IsAsymorphic (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) :=
  let ⟨e₁, he₁⟩ := h₁
  let ⟨e₂, he₂⟩ := h₂
  ⟨Equiv.sumCongr e₁ e₂, he₁.sumCongr he₂⟩

/-- Coarse closeness is preserved by `Sum.map`. -/
theorem IsCoarselyClose.sumMap [CoarseSpace Y₁] [CoarseSpace Y₂]
    {f₁ g₁ : S₁ → Y₁} {f₂ g₂ : S₂ → Y₂}
    (h₁ : IsCoarselyClose f₁ g₁) (h₂ : IsCoarselyClose f₂ g₂) :
    IsCoarselyClose (Sum.map f₁ f₂) (Sum.map g₁ g₂) := by
  refine isControlled_sum_iff_subset.mpr ⟨_, _, h₁, h₂, ?_⟩
  rintro _ ⟨s | s, rfl⟩
  · exact Or.inl ⟨(f₁ s, g₁ s), ⟨s, rfl⟩, rfl⟩
  · exact Or.inr ⟨(f₂ s, g₂ s), ⟨s, rfl⟩, rfl⟩

/-- Coproduct map `Sum.map f₁ f₂` of two coarse equivalences is a coarse equivalence. -/
theorem IsCoarseEquiv.sumMap [CoarseSpace X₁] [CoarseSpace X₂] [CoarseSpace Y₁] [CoarseSpace Y₂]
    {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} (hf₁ : IsCoarseEquiv f₁) (hf₂ : IsCoarseEquiv f₂) :
    IsCoarseEquiv (Sum.map f₁ f₂) := by
  rcases hf₁ with ⟨hfb₁, g₁, hgb₁, hgf₁, hfg₁⟩
  rcases hf₂ with ⟨hfb₂, g₂, hgb₂, hgf₂, hfg₂⟩
  refine ⟨hfb₁.sumMap hfb₂, Sum.map g₁ g₂, hgb₁.sumMap hgb₂, ?_, ?_⟩
  · have hcomp : Sum.map g₁ g₂ ∘ Sum.map f₁ f₂ = Sum.map (g₁ ∘ f₁) (g₂ ∘ f₂) := by
      funext x; cases x <;> rfl
    have hid : (id : X₁ ⊕ X₂ → X₁ ⊕ X₂) = Sum.map id id := by
      funext x; cases x <;> rfl
    rw [hcomp, hid]
    exact hgf₁.sumMap hgf₂
  · have hcomp : Sum.map f₁ f₂ ∘ Sum.map g₁ g₂ = Sum.map (f₁ ∘ g₁) (f₂ ∘ g₂) := by
      funext y; cases y <;> rfl
    have hid : (id : Y₁ ⊕ Y₂ → Y₁ ⊕ Y₂) = Sum.map id id := by
      funext y; cases y <;> rfl
    rw [hcomp, hid]
    exact hfg₁.sumMap hfg₂

/-- Coproducts preserve coarse equivalence. -/
theorem IsCoarselyEquivalent.sum [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂]
    (h₁ : IsCoarselyEquivalent X₁ Y₁) (h₂ : IsCoarselyEquivalent X₂ Y₂) :
    IsCoarselyEquivalent (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) :=
  let ⟨f₁, hf₁⟩ := h₁
  let ⟨f₂, hf₂⟩ := h₂
  ⟨Sum.map f₁ f₂, hf₁.sumMap hf₂⟩

end CoproductFunctoriality

/-! ### 4. Product Asymorphisms and Structural Equivalences -/

section ProductAndStructuralEquivs

variable {S₁ S₂ X Y Z X₁ X₂ Y₁ Y₂ : Type*}

/-- Coarse closeness is preserved by `Prod.map`. -/
theorem IsCoarselyClose.prodMap [CoarseSpace Y₁] [CoarseSpace Y₂]
    {f₁ g₁ : S₁ → Y₁} {f₂ g₂ : S₂ → Y₂}
    (h₁ : IsCoarselyClose f₁ g₁) (h₂ : IsCoarselyClose f₂ g₂) :
    IsCoarselyClose (Prod.map f₁ f₂) (Prod.map g₁ g₂) := by
  refine isControlled_prod_iff.mpr ⟨h₁.mono ?_, h₂.mono ?_⟩
  · rintro _ ⟨_, ⟨⟨s₁, _⟩, rfl⟩, rfl⟩
    exact ⟨s₁, rfl⟩
  · rintro _ ⟨_, ⟨⟨_, s₂⟩, rfl⟩, rfl⟩
    exact ⟨s₂, rfl⟩

/-- Product equivalence `Equiv.prodCongr e₁ e₂` of two asymorphisms is an asymorphism. -/
theorem IsAsymorphism.prodCongr [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {e₁ : X₁ ≃ Y₁} {e₂ : X₂ ≃ Y₂}
    (he₁ : IsAsymorphism e₁) (he₂ : IsAsymorphism e₂) :
    IsAsymorphism (Equiv.prodCongr e₁ e₂) :=
  ⟨he₁.isBornologous.prodMap he₂.isBornologous,
    he₁.isBornologous_symm.prodMap he₂.isBornologous_symm⟩

/-- Binary products preserve coarse asymorphism. -/
theorem IsAsymorphic.prod [CoarseSpace X₁] [CoarseSpace X₂] [CoarseSpace Y₁] [CoarseSpace Y₂]
    (h₁ : IsAsymorphic X₁ Y₁) (h₂ : IsAsymorphic X₂ Y₂) :
    IsAsymorphic (X₁ × X₂) (Y₁ × Y₂) :=
  let ⟨e₁, he₁⟩ := h₁
  let ⟨e₂, he₂⟩ := h₂
  ⟨Equiv.prodCongr e₁ e₂, he₁.prodCongr he₂⟩

/-- Swapping factors `Equiv.prodComm X Y : X × Y ≃ Y × X` is an asymorphism. -/
theorem isAsymorphism_prodComm (X Y : Type*) [CoarseSpace X] [CoarseSpace Y] :
    IsAsymorphism (Equiv.prodComm X Y) :=
  ⟨isBornologous_snd.prodMk isBornologous_fst, isBornologous_snd.prodMk isBornologous_fst⟩

/-- Reassociating binary products `Equiv.prodAssoc X Y Z` is an asymorphism. -/
theorem isAsymorphism_prodAssoc (X Y Z : Type*) [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z] :
    IsAsymorphism (Equiv.prodAssoc X Y Z) :=
  ⟨(isBornologous_fst.comp isBornologous_fst).prodMk
      ((isBornologous_snd.comp isBornologous_fst).prodMk isBornologous_snd),
    (isBornologous_fst.prodMk (isBornologous_fst.comp isBornologous_snd)).prodMk
      (isBornologous_snd.comp isBornologous_snd)⟩

/-- Swapping summands `Equiv.sumComm X Y : X ⊕ Y ≃ Y ⊕ X` is an asymorphism. -/
theorem isAsymorphism_sumComm (X Y : Type*) [CoarseSpace X] [CoarseSpace Y] :
    IsAsymorphism (Equiv.sumComm X Y) := by
  refine ⟨?_, ?_⟩
  · change IsBornologous (Sum.elim Sum.inr Sum.inl)
    exact isBornologous_inr.sumElim isBornologous_inl
  · change IsBornologous (Sum.elim Sum.inr Sum.inl)
    exact isBornologous_inr.sumElim isBornologous_inl

/-- Reassociating binary coproducts `Equiv.sumAssoc X Y Z` is an asymorphism. -/
theorem isAsymorphism_sumAssoc (X Y Z : Type*) [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z] :
    IsAsymorphism (Equiv.sumAssoc X Y Z) := by
  refine ⟨?_, ?_⟩
  · have hf : ⇑(Equiv.sumAssoc X Y Z) =
        Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr) := by
      funext x; rcases x with (x | y) | z <;> rfl
    rw [hf]
    exact (isBornologous_inl.sumElim (isBornologous_inr.comp isBornologous_inl)).sumElim
      (isBornologous_inr.comp isBornologous_inr)
  · have hg : ⇑(Equiv.sumAssoc X Y Z).symm =
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) := by
      funext x; rcases x with x | (y | z) <;> rfl
    rw [hg]
    exact (isBornologous_inl.comp isBornologous_inl).sumElim
      ((isBornologous_inl.comp isBornologous_inr).sumElim isBornologous_inr)

/-- Right distributivity `(X ⊕ Y) × Z ≃ (X × Z) ⊕ (Y × Z)` is an asymorphism. -/
theorem isAsymorphism_sumProdDistrib (X Y Z : Type*)
    [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z] :
    IsAsymorphism (Equiv.sumProdDistrib X Y Z) := by
  refine ⟨?_, ?_⟩
  · intro E hE
    rcases isControlled_prod_iff.mp hE with ⟨hEsum, hEZ⟩
    rcases isControlled_sum_iff.mp hEsum with ⟨E₁, E₂, hE₁, hE₂, hsumEq⟩
    let F₁ : SetRel (X × Z) (X × Z) :=
      {p | (p.1.1, p.2.1) ∈ E₁ ∧ (p.1.2, p.2.2) ∈ Prod.map Prod.snd Prod.snd '' E}
    let F₂ : SetRel (Y × Z) (Y × Z) :=
      {p | (p.1.1, p.2.1) ∈ E₂ ∧ (p.1.2, p.2.2) ∈ Prod.map Prod.snd Prod.snd '' E}
    have hF₁ : IsControlled F₁ := by
      refine isControlled_prod_iff.mpr ⟨hE₁.mono ?_, hEZ.mono ?_⟩
      · rintro _ ⟨⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩, hp, rfl⟩; exact hp.1
      · rintro _ ⟨⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩, hp, rfl⟩; exact hp.2
    have hF₂ : IsControlled F₂ := by
      refine isControlled_prod_iff.mpr ⟨hE₂.mono ?_, hEZ.mono ?_⟩
      · rintro _ ⟨⟨⟨y₁, z₁⟩, ⟨y₂, z₂⟩⟩, hp, rfl⟩; exact hp.1
      · rintro _ ⟨⟨⟨y₁, z₁⟩, ⟨y₂, z₂⟩⟩, hp, rfl⟩; exact hp.2
    refine isControlled_sum_iff_subset.mpr ⟨F₁, F₂, hF₁, hF₂, ?_⟩
    rintro _ ⟨⟨⟨a, z₁⟩, ⟨b, z₂⟩⟩, hab, rfl⟩
    have hab_sum : (a, b) ∈ sumEntourage E₁ E₂ := hsumEq ▸ ⟨((a, z₁), (b, z₂)), hab, rfl⟩
    have hz : (z₁, z₂) ∈ Prod.map Prod.snd Prod.snd '' E := ⟨((a, z₁), (b, z₂)), hab, rfl⟩
    cases a with
    | inl x₁ =>
      cases b with
      | inl x₂ =>
        exact Or.inl ⟨((x₁, z₁), (x₂, z₂)), ⟨mem_sumEntourage_inl_inl.mp hab_sum, hz⟩, rfl⟩
      | inr y₂ =>
        exact False.elim (not_mem_sumEntourage_inl_inr hab_sum)
    | inr y₁ =>
      cases b with
      | inl x₂ =>
        exact False.elim (not_mem_sumEntourage_inr_inl hab_sum)
      | inr y₂ =>
        exact Or.inr ⟨((y₁, z₁), (y₂, z₂)), ⟨mem_sumEntourage_inr_inr.mp hab_sum, hz⟩, rfl⟩
  · have hsymm : ⇑(Equiv.sumProdDistrib X Y Z).symm =
        Sum.elim (Prod.map Sum.inl id) (Prod.map Sum.inr id) := by
      funext p; rcases p with ⟨x, z⟩ | ⟨y, z⟩ <;> rfl
    rw [hsymm]
    exact (isBornologous_inl.prodMap IsBornologous.id).sumElim
      (isBornologous_inr.prodMap IsBornologous.id)

/-- Left distributivity `X × (Y ⊕ Z) ≃ (X × Y) ⊕ (X × Z)` is an asymorphism. -/
theorem isAsymorphism_prodSumDistrib (X Y Z : Type*)
    [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z] :
    IsAsymorphism (Equiv.prodSumDistrib X Y Z) := by
  have heq : Equiv.prodSumDistrib X Y Z =
      ((Equiv.prodComm X (Y ⊕ Z)).trans (Equiv.sumProdDistrib Y Z X)).trans
        (Equiv.sumCongr (Equiv.prodComm Y X) (Equiv.prodComm Z X)) := by
    ext p
    rcases p with ⟨x, y | z⟩ <;> rfl
  rw [heq]
  exact ((isAsymorphism_prodComm X (Y ⊕ Z)).trans (isAsymorphism_sumProdDistrib Y Z X)).trans
    ((isAsymorphism_prodComm Y X).sumCongr (isAsymorphism_prodComm Z X))

end ProductAndStructuralEquivs

/-! ### 5. Disconnection and Concrete Witnesses -/

section Witnesses

variable {X Y : Type*}

/-- Points in distinct summands of `X ⊕ Y` are never coarsely connected in `CoarseSpace.sum`. -/
theorem not_coarselyConnectedRel_inl_inr [CoarseSpace X] [CoarseSpace Y] (x : X) (y : Y) :
    ¬ CoarselyConnectedRel (Sum.inl x : X ⊕ Y) (Sum.inr y) := by
  intro h
  rcases isControlled_sum_iff.mp h with ⟨E₁, E₂, _, _, hEq⟩
  have hmem : (Sum.inl x, Sum.inr y) ∈ sumEntourage E₁ E₂ := hEq ▸ Set.mem_singleton _
  exact not_mem_sumEntourage_inl_inr hmem

/-- Points in distinct summands of `X ⊕ Y` are never coarsely connected in `CoarseSpace.sum`. -/
theorem not_coarselyConnectedRel_inr_inl [CoarseSpace X] [CoarseSpace Y] (y : Y) (x : X) :
    ¬ CoarselyConnectedRel (Sum.inr y : X ⊕ Y) (Sum.inl x) :=
  fun h ↦ not_coarselyConnectedRel_inl_inr x y (coarselyConnectedRel_symm h)

/-- The coproduct of two nonempty coarse spaces is never coarsely connected. -/
theorem not_isConnected_sum (X Y : Type*) [CoarseSpace X] [CoarseSpace Y]
    [Nonempty X] [Nonempty Y] :
    ¬ IsConnected (X ⊕ Y) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact not_coarselyConnectedRel_inl_inr x y (isConnected_iff_coarselyConnectedRel.mp h _ _)

private theorem isBornologous_addRight_int (a : ℤ) :
    @IsBornologous ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) (fun x ↦ x + a) := by
  intro E hE
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
  refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  simpa [dist_add_right] using hR (x, y) hxy

/-- Right translation `x ↦ x + a` is an asymorphism of `(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem isAsymorphism_addRight_int (a : ℤ) :
    @IsAsymorphism ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) (Equiv.addRight a) :=
  ⟨isBornologous_addRight_int a, isBornologous_addRight_int (-a)⟩

/-- Independent integer translations on the two summands form an asymorphism of `ℤ ⊕ ℤ`. -/
theorem isAsymorphism_sumCongr_addRight_int (a b : ℤ) :
    @IsAsymorphism (ℤ ⊕ ℤ) (ℤ ⊕ ℤ)
      (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ))
      (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ))
      (Equiv.sumCongr (Equiv.addRight a) (Equiv.addRight b)) :=
  @IsAsymorphism.sumCongr ℤ ℤ ℤ ℤ
    (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ)
    (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ)
    (Equiv.addRight a) (Equiv.addRight b)
    (isAsymorphism_addRight_int a) (isAsymorphism_addRight_int b)

/-- Independent integer translations on the two factors form an asymorphism of `ℤ × ℤ`. -/
theorem isAsymorphism_prodCongr_addRight_int (a b : ℤ) :
    @IsAsymorphism (ℤ × ℤ) (ℤ × ℤ)
      (@Prod.instCoarseSpace ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ))
      (@Prod.instCoarseSpace ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ))
      (Equiv.prodCongr (Equiv.addRight a) (Equiv.addRight b)) :=
  @IsAsymorphism.prodCongr ℤ ℤ ℤ ℤ
    (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ)
    (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ)
    (Equiv.addRight a) (Equiv.addRight b)
    (isAsymorphism_addRight_int a) (isAsymorphism_addRight_int b)

/-- The disjoint union of two copies of the metric coarse space `ℤ` is not coarsely connected. -/
theorem not_isConnected_sum_int :
    ¬ @IsConnected (ℤ ⊕ ℤ) (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ)) :=
  @not_isConnected_sum ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) _ _

end Witnesses

end CoarseSpace
