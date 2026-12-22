/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.KatonaCircle
public import Mathlib.Data.Finset.Slice

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Lubell Weights, Prefix Chains, and Conditional Prefix Counting

This module develops the general probabilistic chain calculus on finite Boolean lattices via
bijective numberings `f : Numbering α` (`Mathlib.Combinatorics.KatonaCircle`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lubell set weights and prefix subfamilies along numberings**: `PaperLib.Finset.lubellWeight A`
   evaluates `(Fintype.card α).choose #A`, `PaperLib.Finset.lubellWeightSum ℱ` sums
   `lubellWeight` over `ℱ`, and `PaperLib.Finset.prefixSubfamily f ℱ` selects the chain of members
   of `ℱ` that are prefixes of a bijection `f : Numbering α`. Double counting over `Numbering α`
   proves both the exact Lubell weight sum
   `∑ f, ∑ A ∈ prefixSubfamily f ℱ, lubellWeight A = (Fintype.card α)! * #ℱ` (and its `ℚ`
   expectation form) and the unweighted LYM slice identity.
2. **Chain-maximal members and conditional prefix factorization**: `PaperLib.Finset.IsChainMaximal`
   and the canonical prefix maximum `PaperLib.Finset.chainMax? ℱ f : Option (Finset α)` partition
   `Numbering α` into fibers over `A ∈ ℱ` (plus the empty-prefix fiber `none`). Decomposing
   `Numbering.prefixed A` via `Numbering.prefixedEquiv A : Numbering.prefixed A ≃ Numbering A ×
   Numbering ↑(Aᶜ)` separates the subset-prefix condition `f.IsPrefix B` (`B ⊆ A`, depending solely
   on `Numbering A`) from the proper-superset avoidance condition (`A ⊂ D`, depending solely on
   `Numbering ↑(Aᶜ)`), yielding the exact conditional counting identity
   `#{f | chainMax? ℱ f = some A ∧ f.IsPrefix B} * (#A).choose #B = #{f | chainMax? ℱ f = some A}`.
3. **Chain-maximality separation witnesses**: concrete `[Nontrivial]` witnesses on `Fin 3`
   exhibiting a non-inclusion-maximal member that is chain-maximal and a member that is not
   chain-maximal.

## Main definitions

* `PaperLib.Finset.lubellWeight`: the Lubell binomial weight `(Fintype.card α).choose #A`.
* `PaperLib.Finset.lubellWeightSum`: total Lubell weight `∑ A ∈ ℱ, lubellWeight A` of a finite
  set family `ℱ`.
* `PaperLib.Finset.prefixSubfamily`: the chain `{A ∈ ℱ | f.IsPrefix A}` of members of `ℱ` that
  are prefixes of a numbering `f : Numbering α`.
* `PaperLib.Finset.IsChainMaximal`: chain-maximality predicate for `A ∈ ℱ` witnessing that some
  numbering has `A` as a prefix without any strict superset `D ∈ ℱ` as a prefix.
* `PaperLib.Finset.chainMax?`: canonical `Option (Finset α)` prefix maximum along `f`.

## Main results

* `PaperLib.Finset.lubellWeight_pos`, `PaperLib.Finset.lubellWeight_compl`,
  `PaperLib.Finset.lubellWeightSum_empty`, `PaperLib.Finset.lubellWeightSum_singleton`,
  `PaperLib.Finset.lubellWeightSum_union_of_disjoint`,
  `PaperLib.Finset.lubellWeightSum_insert_of_notMem`: basic algebraic API for Lubell weights.
* `PaperLib.Numbering.IsPrefix.subset_iff_card_le`, `PaperLib.Numbering.IsPrefix.eq_iff_card_eq`,
  `PaperLib.Finset.isChain_prefixSubfamily`, `PaperLib.Finset.card_injOn_prefixSubfamily`: chain
  structure and cardinality injectivity on prefix subfamilies.
* `PaperLib.Finset.sum_numbering_lubellWeight`,
  `PaperLib.Finset.sum_numbering_lubellWeight_div_factorial`,
  `PaperLib.Finset.sum_numbering_lubellWeightSum_div_factorial`,
  `PaperLib.Finset.sum_numbering_card_prefixSubfamily_div_factorial`,
  `PaperLib.Finset.sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice`: Lubell
  double-counting and unweighted LYM expectation identities.
* `PaperLib.Finset.IsChainMaximal.mem`, `PaperLib.Finset.IsChainMaximal.of_maximal`,
  `PaperLib.Finset.chainMax?_eq_none_iff`, `PaperLib.Finset.chainMax?_eq_some_iff_subset`,
  `PaperLib.Finset.chainMax?_eq_some_iff`, `PaperLib.Finset.subset_of_chainMax?_eq_some`,
  `PaperLib.Finset.prefixSubfamily_eq_filter_subset_of_chainMax?_eq_some`,
  `PaperLib.Finset.isChainMaximal_iff_exists_chainMax?`,
  `PaperLib.Finset.isChainMaximal_iff_card_chainMax?_pos`,
  `PaperLib.Finset.sum_numbering_eq_sum_filter_chainMax?`: structural API and partition of unity
  for `chainMax?` and `IsChainMaximal`.
* `PaperLib.Finset.card_prefixed_filter_isPrefix_of_subset`,
  `PaperLib.Finset.card_filter_chainMax?_and_isPrefix_mul_choose`,
  `PaperLib.Finset.card_filter_chainMax?_and_isPrefix_div`: exact conditional prefix counting
  identities via `Numbering.prefixedEquiv`.
* `PaperLib.Finset.exists_nontrivial_isChainMaximal_witnesses_fin_three`: concrete `[Nontrivial]`
  separation witnesses on `Fin 3`.

## References

* D. Lubell, *A short proof of Sperner's lemma*, J. Combinatorial Theory **1** (1966), no. 2, 299,
  `doi:10.1016/s0021-9800(66)80035-2`.
* G. O. H. Katona, *A simple proof of the Erdős–Chao Ko–Rado theorem*, J. Combin. Theory Ser. B
  **13** (1972), no. 2, 183–184, `doi:10.1016/0095-8956(72)90054-8`.
* E. Sperner, *Ein Satz über Untermengen einer endlichen Menge*, Math. Z. **27** (1928), no. 1,
  544–548, `doi:10.1007/bf01171114`.
* K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications **65**, Cambridge
  University Press, 1997, `doi:10.1017/cbo9780511574719`.
* P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, Student Mathematical Library
  **86**, American Mathematical Society, 2018, `doi:10.1090/stml/086`.
* Jan Petr, Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*,
  arXiv:2406.18437 (2024) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, Lubell weight, LYM inequality, prefix chain, Katona numbering
-/

public section

open Fintype Nat Finset

namespace PaperLib

namespace Finset

/-! ### 1. Lubell set weights and prefix subfamilies along `Numbering α` -/

section LubellAndPrefixes

variable {α : Type*} [Fintype α]

/-- The *Lubell weight* `(Fintype.card α).choose #A` of a finite subset `A : Finset α`. -/
@[expose] def lubellWeight (A : Finset α) : ℕ :=
  (Fintype.card α).choose #A

/-- Definitional unfolding of `PaperLib.Finset.lubellWeight`. -/
theorem lubellWeight_def (A : Finset α) :
    lubellWeight A = (Fintype.card α).choose #A :=
  rfl

/-- Every subset `A : Finset α` has strictly positive Lubell weight. -/
theorem lubellWeight_pos (A : Finset α) : 0 < lubellWeight A :=
  Nat.choose_pos A.card_le_univ

/-- Complementation preserves `PaperLib.Finset.lubellWeight`. -/
@[simp]
theorem lubellWeight_compl [DecidableEq α] (A : Finset α) :
    lubellWeight Aᶜ = lubellWeight A := by
  rw [lubellWeight_def, lubellWeight_def, card_compl, Nat.choose_symm A.card_le_univ]

/-- Total Lubell weight `w(ℱ) := ∑ A ∈ ℱ, lubellWeight A` of a finite set family `ℱ`. -/
@[expose] def lubellWeightSum (ℱ : Finset (Finset α)) : ℕ :=
  ∑ A ∈ ℱ, lubellWeight A

/-- Definitional unfolding of `PaperLib.Finset.lubellWeightSum`. -/
theorem lubellWeightSum_def (ℱ : Finset (Finset α)) :
    lubellWeightSum ℱ = ∑ A ∈ ℱ, lubellWeight A :=
  rfl

/-- The total Lubell weight of the empty family is `0`. -/
@[simp]
theorem lubellWeightSum_empty :
    lubellWeightSum (∅ : Finset (Finset α)) = 0 := by
  simp [lubellWeightSum_def]

/-- The total Lubell weight of a singleton family `{A}` is `lubellWeight A`. -/
@[simp]
theorem lubellWeightSum_singleton (A : Finset α) :
    lubellWeightSum ({A} : Finset (Finset α)) = lubellWeight A := by
  simp [lubellWeightSum_def]

/-- Additivity of `PaperLib.Finset.lubellWeightSum` over disjoint unions of families. -/
@[simp]
theorem lubellWeightSum_union_of_disjoint [DecidableEq α]
    {ℱ 𝒢 : Finset (Finset α)} (h : Disjoint ℱ 𝒢) :
    lubellWeightSum (ℱ ∪ 𝒢) = lubellWeightSum ℱ + lubellWeightSum 𝒢 := by
  rw [lubellWeightSum_def, lubellWeightSum_def, lubellWeightSum_def, sum_union h]

/-- Insertion formula for `PaperLib.Finset.lubellWeightSum` when `A ∉ ℱ`. -/
@[simp]
theorem lubellWeightSum_insert_of_notMem [DecidableEq α]
    {ℱ : Finset (Finset α)} {A : Finset α} (hA : A ∉ ℱ) :
    lubellWeightSum (insert A ℱ) = lubellWeight A + lubellWeightSum ℱ := by
  rw [lubellWeightSum_def, lubellWeightSum_def, sum_insert hA]

end LubellAndPrefixes

end Finset

namespace Numbering.IsPrefix

/-- Two prefixes of the same numbering `f : Numbering α` satisfy `A ⊆ B` iff `#A ≤ #B`. -/
theorem subset_iff_card_le {α : Type*} [Fintype α] {f : _root_.Numbering α} {A B : Finset α}
    (hA : f.IsPrefix A) (hB : f.IsPrefix B) : A ⊆ B ↔ #A ≤ #B :=
  ⟨card_le_card, hA.subset_of_card_le_card hB⟩

/-- Two prefixes of the same numbering `f : Numbering α` are equal iff they have equal
cardinality. -/
theorem eq_iff_card_eq {α : Type*} [Fintype α] {f : _root_.Numbering α} {A B : Finset α}
    (hA : f.IsPrefix A) (hB : f.IsPrefix B) : A = B ↔ #A = #B :=
  ⟨congrArg card, fun h ↦ Subset.antisymm (hA.subset_of_card_le_card hB h.le)
    (hB.subset_of_card_le_card hA h.ge)⟩

end Numbering.IsPrefix

namespace Finset

section LubellAndPrefixes

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The *prefix subfamily* `prefixSubfamily f ℱ` consisting of all members of `ℱ` that appear as
prefixes of the numbering `f : Numbering α`. -/
@[expose] def prefixSubfamily (f : Numbering α) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.filter (f.IsPrefix ·)

/-- Definitional unfolding of `PaperLib.Finset.prefixSubfamily`. -/
theorem prefixSubfamily_def (f : Numbering α) (ℱ : Finset (Finset α)) :
    prefixSubfamily f ℱ = ℱ.filter (f.IsPrefix ·) :=
  rfl

/-- Membership characterization for `PaperLib.Finset.prefixSubfamily`. -/
@[simp, grind =]
theorem mem_prefixSubfamily {f : Numbering α} {ℱ : Finset (Finset α)} {A : Finset α} :
    A ∈ prefixSubfamily f ℱ ↔ A ∈ ℱ ∧ f.IsPrefix A :=
  mem_filter

/-- The prefix subfamily of the empty family is empty. -/
@[simp]
theorem prefixSubfamily_empty (f : Numbering α) :
    prefixSubfamily f (∅ : Finset (Finset α)) = ∅ := by
  simp [prefixSubfamily_def]

/-- Every `prefixSubfamily f ℱ` is a subset of `ℱ`. -/
theorem prefixSubfamily_subset (f : Numbering α) (ℱ : Finset (Finset α)) :
    prefixSubfamily f ℱ ⊆ ℱ :=
  filter_subset _ _

/-- For every numbering `f`, `prefixSubfamily f ℱ` is a chain under `⊆`. -/
theorem isChain_prefixSubfamily (f : Numbering α) (ℱ : Finset (Finset α)) :
    IsChain (· ⊆ ·) (prefixSubfamily f ℱ : Set (Finset α)) := by
  intro A hA B hB _
  rw [mem_coe, mem_prefixSubfamily] at hA hB
  rcases Nat.le_total #A #B with hle | hle
  · exact Or.inl (hA.2.subset_of_card_le_card hB.2 hle)
  · exact Or.inr (hB.2.subset_of_card_le_card hA.2 hle)

/-- Cardinality is injective on `prefixSubfamily f ℱ`. -/
theorem card_injOn_prefixSubfamily (f : Numbering α) (ℱ : Finset (Finset α)) :
    Set.InjOn Finset.card (prefixSubfamily f ℱ : Set (Finset α)) := by
  intro A hA B hB heq
  rw [mem_coe, mem_prefixSubfamily] at hA hB
  exact (PaperLib.Numbering.IsPrefix.eq_iff_card_eq hA.2 hB.2).mpr heq

private lemma choose_mul_card_prefixed (A : Finset α) :
    (Fintype.card α).choose #A * #(Numbering.prefixed A) = (Fintype.card α)! := by
  rw [Numbering.card_prefixed, ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial A.card_le_univ]

private lemma sum_numbering_prefixSubfamily {M : Type*} [AddCommMonoid M]
    (ℱ : Finset (Finset α)) (g : Finset α → M) :
    (∑ f : Numbering α, ∑ A ∈ prefixSubfamily f ℱ, g A) =
      ∑ A ∈ ℱ, ∑ _f ∈ Numbering.prefixed A, g A := by
  simp only [prefixSubfamily_def, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← sum_filter]
  rfl

/-- **Lubell weight double-counting identity**: summing `∑ A ∈ prefixSubfamily f ℱ, lubellWeight A`
over all bijective numberings `f : Numbering α` equals `(Fintype.card α)! * #ℱ`. -/
theorem sum_numbering_lubellWeight (ℱ : Finset (Finset α)) :
    (∑ f : Numbering α, ∑ A ∈ prefixSubfamily f ℱ, lubellWeight A) =
      (Fintype.card α)! * #ℱ := by
  -- Step 1: Interchange summation to sum over pairs `(A, f)` with `f ∈ Numbering.prefixed A`.
  rw [sum_numbering_prefixSubfamily]
  -- Step 2: Evaluate each inner sum via `choose #A * #(Numbering.prefixed A) = (Fintype.card α)!`.
  have hconst : ∀ A ∈ ℱ, (∑ _f ∈ Numbering.prefixed A, lubellWeight A) = (Fintype.card α)! := by
    intro A _
    rw [sum_const_nat (fun _ _ ↦ rfl), mul_comm, lubellWeight_def, choose_mul_card_prefixed]
  rw [sum_const_nat hconst, mul_comm]

/-- Rational expectation form of the Lubell weight identity:
`((Fintype.card α)! : ℚ)⁻¹ * ∑ f, ∑ A ∈ prefixSubfamily f ℱ, lubellWeight A = #ℱ`. -/
theorem sum_numbering_lubellWeight_div_factorial (ℱ : Finset (Finset α)) :
    (∑ f : Numbering α, ∑ A ∈ prefixSubfamily f ℱ, (lubellWeight A : ℚ)) /
        ((Fintype.card α)! : ℚ) = #ℱ := by
  have hpos : (((Fintype.card α)! : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat :
      (∑ f : Numbering α, ∑ A ∈ prefixSubfamily f ℱ, (lubellWeight A : ℚ)) =
        ((Fintype.card α)! : ℚ) * (#ℱ : ℚ) := by
    exact_mod_cast sum_numbering_lubellWeight ℱ
  rw [hnat, mul_div_cancel_left₀ _ hpos]

/-- Rational expectation of `lubellWeightSum (prefixSubfamily f ℱ)` over a uniformly random
numbering `f : Numbering α`: `(∑ f, lubellWeightSum (prefixSubfamily f ℱ) : ℚ) / (|α|! : ℚ) = #ℱ`.
-/
theorem sum_numbering_lubellWeightSum_div_factorial (ℱ : Finset (Finset α)) :
    (∑ f : Numbering α, (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)) /
        ((Fintype.card α)! : ℚ) = #ℱ := by
  simp only [lubellWeightSum_def, Nat.cast_sum]
  exact sum_numbering_lubellWeight_div_factorial ℱ

/-- Unweighted LYM expectation identity: averaging `#(prefixSubfamily f ℱ)` over all numberings
`f : Numbering α` yields `∑ A ∈ ℱ, ((Fintype.card α).choose #A : ℚ)⁻¹`. -/
theorem sum_numbering_card_prefixSubfamily_div_factorial (ℱ : Finset (Finset α)) :
    (∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ)) / ((Fintype.card α)! : ℚ) =
      ∑ A ∈ ℱ, (((Fintype.card α).choose #A : ℚ))⁻¹ := by
  -- Step 1: Double-count `#(prefixSubfamily f ℱ)` over `Numbering α` as `∑ A ∈ ℱ, #(prefixed A)`.
  have hfact_ne : (((Fintype.card α)! : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hswap : (∑ f : Numbering α, #(prefixSubfamily f ℱ)) =
      ∑ A ∈ ℱ, #(Numbering.prefixed A) := by
    have h := sum_numbering_prefixSubfamily ℱ (fun _ ↦ 1)
    simp only [sum_const_nat (fun _ _ ↦ rfl), mul_one] at h
    exact h
  have hcast : (∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ)) =
      ∑ A ∈ ℱ, (#(Numbering.prefixed A) : ℚ) := by
    exact_mod_cast hswap
  -- Step 2: Divide each summand by `(Fintype.card α)! = choose #A * #(prefixed A)`.
  rw [hcast, sum_div]
  refine sum_congr rfl fun A _ ↦ ?_
  have hch_ne : (((Fintype.card α).choose #A : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos A.card_le_univ).ne'
  have hid : (((Fintype.card α).choose #A : ℚ)) * (#(Numbering.prefixed A) : ℚ) =
      ((Fintype.card α)! : ℚ) := by
    exact_mod_cast choose_mul_card_prefixed A
  rw [div_eq_iff hfact_ne, ← hid, inv_mul_cancel_left₀ hch_ne]

/-- Slice form of the unweighted LYM expectation identity:
`(∑ f, #(prefixSubfamily f ℱ)) / (Fintype.card α)! = ∑ i ∈ range (Fintype.card α + 1), #(ℱ # i) /
(Fintype.card α).choose i`. -/
theorem sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice (ℱ : Finset (Finset α)) :
    (∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ)) / ((Fintype.card α)! : ℚ) =
      ∑ i ∈ range (Fintype.card α + 1), (#(ℱ # i) : ℚ) / ((Fintype.card α).choose i : ℚ) := by
  rw [sum_numbering_card_prefixSubfamily_div_factorial]
  calc ∑ A ∈ ℱ, (((Fintype.card α).choose #A : ℚ))⁻¹
      = ∑ i ∈ range (Fintype.card α + 1),
          ∑ A ∈ ℱ with #A = i, (((Fintype.card α).choose i : ℚ))⁻¹ := by
        rw [sum_fiberwise_of_maps_to']
        intro A _
        exact mem_range_succ_iff.mpr A.card_le_univ
    _ = ∑ i ∈ range (Fintype.card α + 1),
          (#(ℱ # i) : ℚ) / ((Fintype.card α).choose i : ℚ) := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp [slice, div_eq_mul_inv]

end LubellAndPrefixes

/-! ### 2. Chain-maximal members and conditional prefix counting -/

section IsChainMaximalDefs

variable {α : Type*} [Fintype α]

/-- A set `A` is *chain-maximal* in `ℱ` if `A ∈ ℱ` and there exists a numbering `f : Numbering α`
having `A` as a prefix such that no strict superset `D ∈ ℱ` (`A ⊂ D`) is a prefix of `f`. -/
@[expose] def IsChainMaximal (ℱ : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ ℱ ∧ ∃ f : Numbering α, f.IsPrefix A ∧ ∀ D ∈ ℱ, A ⊂ D → ¬ f.IsPrefix D

/-- Definitional unfolding of `PaperLib.Finset.IsChainMaximal`. -/
theorem isChainMaximal_def (ℱ : Finset (Finset α)) (A : Finset α) :
    IsChainMaximal ℱ A =
      (A ∈ ℱ ∧ ∃ f : Numbering α, f.IsPrefix A ∧ ∀ D ∈ ℱ, A ⊂ D → ¬ f.IsPrefix D) :=
  rfl

/-- Equivalence unfolding of `PaperLib.Finset.IsChainMaximal`. -/
@[grind =]
theorem isChainMaximal_iff {ℱ : Finset (Finset α)} {A : Finset α} :
    IsChainMaximal ℱ A ↔
      A ∈ ℱ ∧ ∃ f : Numbering α, f.IsPrefix A ∧ ∀ D ∈ ℱ, A ⊂ D → ¬ f.IsPrefix D :=
  Iff.rfl

/-- Every chain-maximal set of `ℱ` belongs to `ℱ`. -/
theorem IsChainMaximal.mem {ℱ : Finset (Finset α)} {A : Finset α} (h : IsChainMaximal ℱ A) :
    A ∈ ℱ :=
  h.1

/-- Every inclusion-maximal member of `ℱ` is chain-maximal in `ℱ`. -/
theorem IsChainMaximal.of_maximal {ℱ : Finset (Finset α)} {A : Finset α}
    (hmax : Maximal (· ∈ ℱ) A) : IsChainMaximal ℱ A := by
  classical
  have hne : (Numbering.prefixed A).Nonempty := by
    rw [← card_pos, Numbering.card_prefixed]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  obtain ⟨f, hf⟩ := hne
  refine ⟨hmax.prop, f, Numbering.mem_prefixed.mp hf, fun D hD hAD _ ↦ ?_⟩
  exact hAD.ne (hmax.eq_of_le hD hAD.subset)

end IsChainMaximalDefs

section ChainMaxOption

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The canonical *prefix maximum* `chainMax? ℱ f : Option (Finset α)`: the unique
inclusion-maximal (equivalently largest-cardinality) member of `prefixSubfamily f ℱ` when
`prefixSubfamily f ℱ` is nonempty, and `none` otherwise. -/
@[expose] def chainMax? (ℱ : Finset (Finset α)) (f : Numbering α) : Option (Finset α) :=
  if h : (prefixSubfamily f ℱ).Nonempty then
    some (sup' (prefixSubfamily f ℱ) h id)
  else
    none

/-- Definitional unfolding of `PaperLib.Finset.chainMax?`. -/
theorem chainMax?_def (ℱ : Finset (Finset α)) (f : Numbering α) :
    chainMax? ℱ f =
      if h : (prefixSubfamily f ℱ).Nonempty then
        some (sup' (prefixSubfamily f ℱ) h id)
      else
        none :=
  rfl

/-- `chainMax? ℱ f = none` holds if and only if `prefixSubfamily f ℱ = ∅`. -/
@[simp, grind =]
theorem chainMax?_eq_none_iff {ℱ : Finset (Finset α)} {f : Numbering α} :
    chainMax? ℱ f = none ↔ prefixSubfamily f ℱ = ∅ := by
  rw [chainMax?_def]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma sup'_prefixSubfamily_mem {ℱ : Finset (Finset α)} {f : Numbering α}
    (h : (prefixSubfamily f ℱ).Nonempty) :
    sup' (prefixSubfamily f ℱ) h id ∈ prefixSubfamily f ℱ := by
  obtain ⟨B, hB, hmax⟩ := (prefixSubfamily f ℱ).exists_max_image Finset.card h
  have hsub : sup' (prefixSubfamily f ℱ) h id ⊆ B := by
    refine sup'_le h id fun D hD ↦ ?_
    have hBp := (mem_prefixSubfamily.mp hB).2
    have hDp := (mem_prefixSubfamily.mp hD).2
    exact hDp.subset_of_card_le_card hBp (hmax D hD)
  have hsup : B ⊆ sup' (prefixSubfamily f ℱ) h id := le_sup' id hB
  rwa [Subset.antisymm hsub hsup]

/-- Subset-maximality characterization of `chainMax? ℱ f = some A`: `A ∈ prefixSubfamily f ℱ` and
every `D ∈ prefixSubfamily f ℱ` satisfies `D ⊆ A`. -/
theorem chainMax?_eq_some_iff_subset (ℱ : Finset (Finset α)) (f : Numbering α) (A : Finset α) :
    chainMax? ℱ f = some A ↔
      A ∈ ℱ ∧ f.IsPrefix A ∧ ∀ D ∈ ℱ, f.IsPrefix D → D ⊆ A := by
  rw [chainMax?_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := sup'_prefixSubfamily_mem h
      obtain ⟨hAℱ, hAp⟩ := mem_prefixSubfamily.mp hmem
      refine ⟨hAℱ, hAp, fun D hDℱ hDp ↦ ?_⟩
      exact le_sup' id (mem_prefixSubfamily.mpr ⟨hDℱ, hDp⟩)
    · rintro ⟨hAℱ, hAp, hall⟩
      have hmem : A ∈ prefixSubfamily f ℱ := mem_prefixSubfamily.mpr ⟨hAℱ, hAp⟩
      refine Subset.antisymm ?_ (le_sup' id hmem)
      exact sup'_le h id fun D hD ↦
        hall D (mem_prefixSubfamily.mp hD).1 (mem_prefixSubfamily.mp hD).2
  · simp only [false_iff, not_and]
    intro hAℱ hAp _
    exact h ⟨A, mem_prefixSubfamily.mpr ⟨hAℱ, hAp⟩⟩

/-- Strict-superset characterization of `chainMax? ℱ f = some A`: `A ∈ ℱ`, `f.IsPrefix A`, and no
strict superset `D ∈ ℱ` (`A ⊂ D`) satisfies `f.IsPrefix D`. -/
@[grind =]
theorem chainMax?_eq_some_iff (ℱ : Finset (Finset α)) (f : Numbering α) (A : Finset α) :
    chainMax? ℱ f = some A ↔
      A ∈ ℱ ∧ f.IsPrefix A ∧ ∀ D ∈ ℱ, A ⊂ D → ¬ f.IsPrefix D := by
  rw [chainMax?_eq_some_iff_subset]
  refine and_congr_right fun _ ↦ and_congr_right fun hAp ↦ ⟨fun hall D hDℱ hAD hDp ↦
    hAD.not_subset (hall D hDℱ hDp), fun hno D hDℱ hDp ↦ ?_⟩
  rcases Nat.le_total #D #A with hle | hle
  · exact hDp.subset_of_card_le_card hAp hle
  · rcases eq_or_ssubset_of_subset (hAp.subset_of_card_le_card hDp hle) with rfl | hss
    · exact Subset.rfl
    · exact (hno D hDℱ hss hDp).elim

/-- Any member `B ∈ prefixSubfamily f ℱ` is a subset of `A` whenever `chainMax? ℱ f = some A`. -/
theorem subset_of_chainMax?_eq_some {ℱ : Finset (Finset α)} {f : Numbering α} {A B : Finset α}
    (hmax : chainMax? ℱ f = some A) (hB : B ∈ prefixSubfamily f ℱ) : B ⊆ A :=
  ((chainMax?_eq_some_iff_subset ℱ f A).mp hmax).2.2 B (mem_prefixSubfamily.mp hB).1
    (mem_prefixSubfamily.mp hB).2

/-- When `chainMax? ℱ f = some A`, `prefixSubfamily f ℱ` equals `(ℱ.filter (· ⊆ A)).filter
(f.IsPrefix ·)`. -/
theorem prefixSubfamily_eq_filter_subset_of_chainMax?_eq_some {ℱ : Finset (Finset α)}
    {f : Numbering α} {A : Finset α} (hmax : chainMax? ℱ f = some A) :
    prefixSubfamily f ℱ = (ℱ.filter (· ⊆ A)).filter (f.IsPrefix ·) := by
  ext B
  simp only [mem_prefixSubfamily, mem_filter]
  exact ⟨fun ⟨hBℱ, hBp⟩ ↦
    ⟨⟨hBℱ, ((chainMax?_eq_some_iff_subset ℱ f A).mp hmax).2.2 B hBℱ hBp⟩, hBp⟩,
    fun ⟨⟨hBℱ, _⟩, hBp⟩ ↦ ⟨hBℱ, hBp⟩⟩

/-- `A` is chain-maximal in `ℱ` iff `chainMax? ℱ f = some A` for some `f : Numbering α`. -/
theorem isChainMaximal_iff_exists_chainMax? (ℱ : Finset (Finset α)) (A : Finset α) :
    IsChainMaximal ℱ A ↔ ∃ f : Numbering α, chainMax? ℱ f = some A := by
  simp only [isChainMaximal_iff, chainMax?_eq_some_iff]
  exact ⟨fun ⟨hA, f, hf⟩ ↦ ⟨f, hA, hf⟩, fun ⟨f, hA, hf⟩ ↦ ⟨hA, f, hf⟩⟩

/-- `A` is chain-maximal in `ℱ` iff the fiber `{f | chainMax? ℱ f = some A}` has positive
cardinality. -/
theorem isChainMaximal_iff_card_chainMax?_pos {ℱ : Finset (Finset α)} {A : Finset α} :
    IsChainMaximal ℱ A ↔
      0 < ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card := by
  rw [isChainMaximal_iff_exists_chainMax?, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]

/-- Partition of unity over `chainMax? ℱ f`: for any additive-monoid-valued function `Φ` vanishing
whenever `prefixSubfamily f ℱ = ∅`, summing `Φ f` over all `f : Numbering α` splits across the
fibers `chainMax? ℱ f = some A` for `A ∈ ℱ`. -/
theorem sum_numbering_eq_sum_filter_chainMax? {M : Type*} [AddCommMonoid M]
    (ℱ : Finset (Finset α)) (Φ : Numbering α → M)
    (hzero : ∀ f : Numbering α, prefixSubfamily f ℱ = ∅ → Φ f = 0) :
    (∑ f : Numbering α, Φ f) =
      ∑ A ∈ ℱ, ∑ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
        Φ f := by
  let target : Finset (Option (Finset α)) := insert none (ℱ.image some)
  have hmaps : ∀ f ∈ (univ : Finset (Numbering α)), chainMax? ℱ f ∈ target := by
    intro f _
    cases h : chainMax? ℱ f with
    | none => exact mem_insert_self _ _
    | some A =>
      exact mem_insert_of_mem
        (mem_image.mpr ⟨A, ((chainMax?_eq_some_iff ℱ f A).mp h).1, rfl⟩)
  rw [← sum_fiberwise_of_maps_to hmaps, sum_insert (by simp)]
  have hnone_zero :
      (∑ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = none), Φ f) = 0 :=
    sum_eq_zero fun f hf ↦ hzero f (chainMax?_eq_none_iff.mp (mem_filter.mp hf).2)
  rw [hnone_zero, zero_add, sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]

/-! #### Product factorization of `Numbering.prefixed A` -/

private lemma card_subtype_eq_card {γ : Type*} [DecidableEq γ] {A B : Finset γ}
    (hBA : B ⊆ A) : #(B.subtype (· ∈ A)) = #B := by
  rw [card_subtype, filter_eq_self.mpr hBA]

private lemma isPrefix_iff_fst_isPrefix_of_subset {A B : Finset α} (hBA : B ⊆ A)
    (f : Numbering.prefixed A) :
    f.val.IsPrefix B ↔ (Numbering.prefixedEquiv A f).1.IsPrefix (B.subtype (· ∈ A)) := by
  have hcardB : #(B.subtype (· ∈ A)) = #B := card_subtype_eq_card hBA
  have hBS : #B ≤ #A := card_le_card hBA
  have hfA : f.val.IsPrefix A := Numbering.mem_prefixed.mp f.property
  have hfst_val : ∀ x : A, ((Numbering.prefixedEquiv A f).1 x : ℕ) = (f.val x : ℕ) := fun _ ↦ rfl
  constructor
  · intro hfB x
    rw [mem_subtype, hcardB, hfst_val]
    exact hfB x.val
  · intro hgB z
    by_cases hzA : z ∈ A
    · have hg := hgB ⟨z, hzA⟩
      rwa [mem_subtype, hcardB, hfst_val] at hg
    · have hge : #A ≤ (f.val z : ℕ) := not_lt.mp (mt (hfA z).mpr hzA)
      have hzB : z ∉ B := fun h ↦ hzA (hBA h)
      exact ⟨fun h ↦ (hzB h).elim, fun hlt ↦ (not_lt_of_ge (hBS.trans hge) hlt).elim⟩

private lemma isPrefix_iff_snd_isPrefix_of_subset {A D : Finset α} (hAD : A ⊆ D)
    (f : Numbering.prefixed A) :
    f.val.IsPrefix D ↔ (Numbering.prefixedEquiv A f).2.IsPrefix ((D \ A).subtype (· ∈ Aᶜ)) := by
  have hsub_compl : D \ A ⊆ Aᶜ := fun z hz ↦ mem_compl.mpr (mem_sdiff.mp hz).2
  have hcardD : #((D \ A).subtype (· ∈ Aᶜ)) = #D - #A := by
    rw [card_subtype_eq_card hsub_compl, card_sdiff_of_subset hAD]
  have hAS : #A ≤ #D := card_le_card hAD
  have hfA : f.val.IsPrefix A := Numbering.mem_prefixed.mp f.property
  have hsnd_val : ∀ y : ↑(Aᶜ), ((Numbering.prefixedEquiv A f).2 y : ℕ) = (f.val y : ℕ) - #A :=
    fun _ ↦ rfl
  constructor
  · intro hfD y
    have hy_notA : (y : α) ∉ A := mem_compl.mp y.property
    have hge : #A ≤ (f.val y : ℕ) := not_lt.mp (mt (hfA y).mpr hy_notA)
    rw [mem_subtype, mem_sdiff, and_iff_left hy_notA, hcardD, hsnd_val, hfD y]
    omega
  · intro hgD z
    by_cases hzA : z ∈ A
    · exact ⟨fun _ ↦ ((hfA z).mp hzA).trans_le hAS, fun _ ↦ hAD hzA⟩
    · have hg := hgD ⟨z, mem_compl.mpr hzA⟩
      have hge : #A ≤ (f.val z : ℕ) := not_lt.mp (mt (hfA z).mpr hzA)
      have hsnd_z :
          ((Numbering.prefixedEquiv A f).2 ⟨z, mem_compl.mpr hzA⟩ : ℕ) = (f.val z : ℕ) - #A := rfl
      rw [mem_subtype, mem_sdiff, and_iff_left hzA, hcardD, hsnd_z] at hg
      rw [hg]
      omega

/-- Exact count of numberings having both `A` and `B` (`B ⊆ A`) as prefixes:
`#{f ∈ Numbering.prefixed A | f.IsPrefix B} = (#B)! * (#A - #B)! * (Fintype.card α - #A)!`. -/
theorem card_prefixed_filter_isPrefix_of_subset {A B : Finset α} (hBA : B ⊆ A) :
    ((Numbering.prefixed A).filter (·.IsPrefix B)).card =
      (#B)! * (#A - #B)! * (Fintype.card α - #A)! := by
  let B' : Finset A := B.subtype (· ∈ A)
  let target : Finset (Numbering A × Numbering ↑(Aᶜ)) :=
    Numbering.prefixed B' ×ˢ (univ : Finset (Numbering ↑(Aᶜ)))
  -- Step 1: Identify `{f ∈ prefixed A | f.IsPrefix B}` with `prefixed B' ×ˢ univ`.
  have hbij : ((Numbering.prefixed A).filter (·.IsPrefix B)).card = #target := by
    refine card_bij (fun f hf ↦ Numbering.prefixedEquiv A ⟨f, (mem_filter.mp hf).1⟩) ?_ ?_ ?_
    · intro f hf
      rw [mem_filter] at hf
      exact mem_product.mpr ⟨Numbering.mem_prefixed.mpr
        ((isPrefix_iff_fst_isPrefix_of_subset hBA ⟨f, hf.1⟩).mp hf.2), mem_univ _⟩
    · intro f₁ _ f₂ _ heq
      exact congrArg Subtype.val ((Numbering.prefixedEquiv A).injective heq)
    · intro p hp
      rw [mem_product] at hp
      let f_sub := (Numbering.prefixedEquiv A).symm p
      refine ⟨f_sub.val, mem_filter.mpr ⟨f_sub.property, ?_⟩, Equiv.apply_symm_apply _ _⟩
      refine (isPrefix_iff_fst_isPrefix_of_subset hBA f_sub).mpr ?_
      rw [Equiv.apply_symm_apply]
      exact Numbering.mem_prefixed.mp hp.1
  -- Step 2: Evaluate `#target` using `Numbering.card_prefixed` and `Fintype.card_numbering`.
  rw [hbij, card_product, Numbering.card_prefixed, card_univ, Fintype.card_numbering,
    Fintype.card_coe, Fintype.card_coe, card_compl, card_subtype_eq_card hBA]

private lemma card_filter_chainMax?_and_pred {ℱ : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ ℱ) (P : Numbering A → Prop) (P₀ : Numbering α → Prop)
    [DecidablePred P₀]
    (hP : ∀ f : Numbering.prefixed A, P₀ f.val ↔ P (Numbering.prefixedEquiv A f).1)
    (S : Finset (Numbering A)) (hS : ∀ g : Numbering A, g ∈ S ↔ P g) :
    ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A ∧ P₀ f).card =
      #S * ((univ : Finset (Numbering ↑(Aᶜ))).filter fun g' ↦
        ∀ D ∈ ℱ, A ⊂ D → ¬ g'.IsPrefix ((D \ A).subtype (· ∈ Aᶜ))).card := by
  let Q : Finset (Numbering ↑(Aᶜ)) :=
    (univ : Finset (Numbering ↑(Aᶜ))).filter fun g' ↦
      ∀ D ∈ ℱ, A ⊂ D → ¬ g'.IsPrefix ((D \ A).subtype (· ∈ Aᶜ))
  -- Step 1: Express proper-superset avoidance in terms of the second coordinate.
  have hQ_iff : ∀ f : Numbering.prefixed A,
      (∀ D ∈ ℱ, A ⊂ D → ¬ f.val.IsPrefix D) ↔ (Numbering.prefixedEquiv A f).2 ∈ Q := by
    intro f
    simp only [Q, mem_filter, mem_univ, true_and]
    refine forall₂_congr fun D _ ↦ imp_congr_right fun hAD ↦ not_congr ?_
    exact isPrefix_iff_snd_isPrefix_of_subset hAD.subset f
  -- Step 2: Build a bijection onto `S ×ˢ Q` via `Numbering.prefixedEquiv A`.
  have hbij :
      ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A ∧ P₀ f).card =
        #(S ×ˢ Q) := by
    refine card_bij (fun f hf ↦ Numbering.prefixedEquiv A ⟨f, Numbering.mem_prefixed.mpr
      ((chainMax?_eq_some_iff ℱ f A).mp (mem_filter.mp hf).2.1).2.1⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hsome, hP₀⟩ := (mem_filter.mp hf).2
      have hsome' := (chainMax?_eq_some_iff ℱ f A).mp hsome
      let f_sub : Numbering.prefixed A := ⟨f, Numbering.mem_prefixed.mpr hsome'.2.1⟩
      exact mem_product.mpr ⟨(hS _).mpr ((hP f_sub).mp hP₀), (hQ_iff f_sub).mp hsome'.2.2⟩
    · intro f₁ _ f₂ _ heq
      exact congrArg Subtype.val ((Numbering.prefixedEquiv A).injective heq)
    · intro p hp
      rw [mem_product] at hp
      let f_sub := (Numbering.prefixedEquiv A).symm p
      refine ⟨f_sub.val, mem_filter.mpr ⟨mem_univ _, ⟨(chainMax?_eq_some_iff ℱ f_sub.val A).mpr
        ⟨hA, Numbering.mem_prefixed.mp f_sub.property, ?_⟩, ?_⟩⟩, Equiv.apply_symm_apply _ _⟩
      · refine (hQ_iff f_sub).mpr ?_
        rw [Equiv.apply_symm_apply]
        exact hp.2
      · refine (hP f_sub).mpr ?_
        rw [Equiv.apply_symm_apply]
        exact (hS p.1).mp hp.1
  rw [hbij, card_product]

/-- **Exact conditional prefix factorization identity**: for any `A ∈ ℱ` and any `B ⊆ A`,
`#{f | chainMax? ℱ f = some A ∧ f.IsPrefix B} * (#A).choose #B = #{f | chainMax? ℱ f = some A}`. -/
theorem card_filter_chainMax?_and_isPrefix_mul_choose {ℱ : Finset (Finset α)} {A B : Finset α}
    (hA : A ∈ ℱ) (hBA : B ⊆ A) :
    ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A ∧ f.IsPrefix B).card *
        (#A).choose #B =
      ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card := by
  let B' : Finset A := B.subtype (· ∈ A)
  let Q : Finset (Numbering ↑(Aᶜ)) :=
    (univ : Finset (Numbering ↑(Aᶜ))).filter fun g' ↦
      ∀ D ∈ ℱ, A ⊂ D → ¬ g'.IsPrefix ((D \ A).subtype (· ∈ Aᶜ))
  -- Step 1: Factor both fiber cardinalities as `#S * #Q` via `card_filter_chainMax?_and_pred`.
  have hlhs := card_filter_chainMax?_and_pred hA (fun g : Numbering A ↦ g.IsPrefix B')
    (fun f : Numbering α ↦ f.IsPrefix B) (isPrefix_iff_fst_isPrefix_of_subset hBA)
    (Numbering.prefixed B') (fun _ ↦ Numbering.mem_prefixed)
  have hrhs := card_filter_chainMax?_and_pred hA (fun _ : Numbering A ↦ True)
    (fun _ : Numbering α ↦ True) (fun _ ↦ Iff.rfl) (univ : Finset (Numbering A))
    (fun _ ↦ by simp)
  have hfilter_eq :
      ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A ∧ True) =
        ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A) := by
    ext f; simp
  -- Step 2: Combine `(#A).choose #B * (#B)! * (#A - #B)! = (#A)!` with the factored formulas.
  rw [hfilter_eq, card_univ, Fintype.card_numbering, Fintype.card_coe] at hrhs
  rw [Numbering.card_prefixed, Fintype.card_coe, card_subtype_eq_card hBA] at hlhs
  change _ * (#A).choose #B = _
  rw [hlhs, hrhs]
  have hchoose : (#A).choose #B * (#B)! * (#A - #B)! = (#A)! :=
    Nat.choose_mul_factorial_mul_factorial (card_le_card hBA)
  calc (#B)! * (#A - #B)! * #Q * (#A).choose #B
      = (#A).choose #B * (#B)! * (#A - #B)! * #Q := by ring
    _ = (#A)! * #Q := by rw [hchoose]

/-- Rational conditional-probability form of
`PaperLib.Finset.card_filter_chainMax?_and_isPrefix_mul_choose`: when `IsChainMaximal ℱ A` and
`B ⊆ A`, the fraction of numberings in `{f | chainMax? ℱ f = some A}` that also have `B` as a
prefix equals `((#A).choose #B : ℚ)⁻¹`. -/
theorem card_filter_chainMax?_and_isPrefix_div {ℱ : Finset (Finset α)} {A B : Finset α}
    (hA : IsChainMaximal ℱ A) (hBA : B ⊆ A) :
    (((univ : Finset (Numbering α)).filter
          fun f ↦ chainMax? ℱ f = some A ∧ f.IsPrefix B).card : ℚ) /
        (((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card : ℚ) =
      (((#A).choose #B : ℚ))⁻¹ := by
  have hrhs_pos :
      0 < ((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card :=
    isChainMaximal_iff_card_chainMax?_pos.mp hA
  have hrhs_ne :
      ((((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr hrhs_pos.ne'
  have hch_ne : (((#A).choose #B : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (card_le_card hBA)).ne'
  have hid :
      ((((univ : Finset (Numbering α)).filter
          fun f ↦ chainMax? ℱ f = some A ∧ f.IsPrefix B).card : ℚ)) * ((#A).choose #B : ℚ) =
        (((univ : Finset (Numbering α)).filter fun f ↦ chainMax? ℱ f = some A).card : ℚ) := by
    exact_mod_cast card_filter_chainMax?_and_isPrefix_mul_choose hA.mem hBA
  rw [div_eq_iff hrhs_ne, ← hid, mul_comm _ (((#A).choose #B : ℚ)), inv_mul_cancel_left₀ hch_ne]

end ChainMaxOption

/-! ### 3. Concrete `[Nontrivial]` chain-maximality witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `Fin 3` for `PaperLib.Finset.IsChainMaximal`:
1. In `ℱ = {∅, {0}, {0, 1}}`, `{0} ∈ ℱ` is strictly contained in `{0, 1} ∈ ℱ` (hence not
   inclusion-maximal in `ℱ`), yet `IsChainMaximal ℱ {0}` holds.
2. In `𝒢 = {∅, {0}, {1}, {2}}`, `∅ ∈ 𝒢` is *not* chain-maximal (`¬ IsChainMaximal 𝒢 ∅`). -/
theorem exists_nontrivial_isChainMaximal_witnesses_fin_three :
    Nontrivial (Fin 3) ∧
      (∃ (ℱ : Finset (Finset (Fin 3))) (B A : Finset (Fin 3)),
        B ∈ ℱ ∧ A ∈ ℱ ∧ B ⊂ A ∧ ¬ Maximal (· ∈ ℱ) B ∧ IsChainMaximal ℱ B) ∧
      (∃ (𝒢 : Finset (Finset (Fin 3))) (C : Finset (Fin 3)),
        C ∈ 𝒢 ∧ ¬ IsChainMaximal 𝒢 C) := by
  refine ⟨inferInstance, ?_, ?_⟩
  -- Step 1: Exhibit non-inclusion-maximal yet chain-maximal `{0} ∈ {∅, {0}, {0, 1}}`.
  · let ℱ : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}}
    refine ⟨ℱ, {0}, {0, 1}, by decide, by decide, by decide, ?_, ?_⟩
    · intro hmax
      exact absurd (hmax.eq_of_le (by decide : ({0, 1} : Finset (Fin 3)) ∈ ℱ) (by decide)).symm
        (by decide)
    · let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
        (Equiv.swap (1 : Fin 3) (2 : Fin 3)).trans (finCongr (Fintype.card_fin 3).symm)
      have he_val : ∀ x : Fin 3, (e x : ℕ) = (Equiv.swap (1 : Fin 3) (2 : Fin 3) x : ℕ) :=
        fun _ ↦ rfl
      refine ⟨by decide, e, ?_, ?_⟩
      · intro x
        have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx3 with rfl | rfl | rfl <;> (rw [he_val]; decide)
      · intro D hD hBD hfD
        have hD_cases : D = ∅ ∨ D = {0} ∨ D = {0, 1} := by
          simp only [ℱ, mem_insert, mem_singleton] at hD
          exact hD
        rcases hD_cases with rfl | rfl | rfl
        · exact absurd hBD (by decide)
        · exact absurd hBD (by decide)
        · have h1 := (hfD 1).mp (by decide)
          rw [he_val] at h1
          exact absurd h1 (by decide)
  -- Step 2: Show `∅ ∈ {∅, {0}, {1}, {2}}` is not chain-maximal.
  · let 𝒢 : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}}
    refine ⟨𝒢, ∅, by decide, ?_⟩
    rintro ⟨_, f, _, hno⟩
    let i0 : Fin (Fintype.card (Fin 3)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
    let x : Fin 3 := f.symm i0
    have hx𝒢 : ({x} : Finset (Fin 3)) ∈ 𝒢 := by
      have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx3 with hx0 | hx1 | hx2 <;> [rw [hx0]; rw [hx1]; rw [hx2]] <;> decide
    refine hno {x} hx𝒢 (empty_ssubset.mpr (singleton_nonempty x)) fun y ↦ ?_
    rw [mem_singleton, card_singleton]
    constructor
    · rintro rfl; rw [f.apply_symm_apply i0]; exact Nat.zero_lt_one
    · exact fun hy ↦ f.eq_symm_apply.mpr (Fin.ext (Nat.lt_one_iff.mp hy))

end Witnesses

end Finset

end PaperLib
