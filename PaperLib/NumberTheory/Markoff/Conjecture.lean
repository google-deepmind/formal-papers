/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Markoff.Coprime

/-!
# Markoff Numbers and Frobenius's Uniqueness Conjecture

This module re-exports the canonical Markoff number definitions, characterizations, and Frobenius
uniqueness conjecture from `PaperLib.NumberTheory.Markoff.Coprime` under the `Markoff` namespace,
preserving all public theorem and definition signatures.

## Main declarations

* `Markoff.IsMarkovNumber`, `Markoff.isMarkovNumber_def`, `Markoff.isMarkovNumber_iff`,
  `Markoff.markovNumbers`, `Markoff.markovNumbers_def`, `Markoff.mem_markovNumbers_iff`:
  predicate and set of Markoff numbers (coordinates of `TauCeti.positiveMarkoffTriples`).
* `Markoff.IsMarkovNumber.pos`, `Markoff.IsMarkovNumber.exists_positiveMarkoffTriple_forall_le`,
  `Markoff.isMarkovNumber_iff_exists_sup'`, `Markoff.isMarkovNumber_iff_exists_ordered`,
  `Markoff.isMarkovNumber_iff_exists_ordered_nat`, `Markoff.infinite_markovNumbers`:
  positivity, descent to a maximal coordinate, ordered characterizations, and infinitude.
* `Markoff.IsMarkovUniqueAt`, `Markoff.isMarkovUniqueAt_def`, `Markoff.isMarkovUniqueAt_iff`,
  `Markoff.isMarkovUniqueAt_iff_ordered`, `Markoff.isMarkovUniqueAt_iff_subsingleton`,
  `Markoff.IsMarkovNumber.isMarkovUniqueAt_iff_existsUnique`,
  `Markoff.isMarkovUniqueAt_of_not_isMarkovNumber`,
  `Markoff.MarkovUniquenessConjecture`, `Markoff.markovUniquenessConjecture_def`,
  `Markoff.markovUniquenessConjecture_iff`,
  `Markoff.markovUniquenessConjecture_iff_existsUnique`,
  `Markoff.markovUniquenessConjecture_iff_exists_perm`,
  `Markoff.MarkovUniquenessConjecture.existsUnique`,
  `Markoff.MarkovUniquenessConjecture.exists_perm`:
  canonical open-conjecture `Prop` statements, equivalences, and conditional corollaries.
* `Markoff.one_mem_markovNumbers`, `Markoff.two_mem_markovNumbers`,
  `Markoff.five_mem_markovNumbers`, `Markoff.thirteen_mem_markovNumbers`,
  `Markoff.twentyNine_mem_markovNumbers`, `Markoff.thirtyFour_mem_markovNumbers`,
  `Markoff.not_mem_markovNumbers_of_nonpos`, `Markoff.three_not_mem_markovNumbers`,
  `Markoff.four_not_mem_markovNumbers`, `Markoff.six_not_mem_markovNumbers`,
  `Markoff.ordered_markoff_eq_of_le_six`, `Markoff.isMarkovUniqueAt_of_le_five`,
  `Markoff.exists_markoffSet_distinct_same_max`,
  `Markoff.exists_positiveMarkoffTriples_mem_not_perm`:
  positive and negative witnesses, small-`c` classification and base-case uniqueness, and
  positivity/maximality sharpness witnesses.

## References

* David Fisac, *Markov's conjecture on integral necklaces*, arXiv:2501.15550 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Markoff

open Finset TauCeti

/-! ### 1. Markoff numbers and descent to maximal coordinates -/

/-- An integer `c` is a **Markoff number** if it occurs as a coordinate of some positive Markoff
triple `x ∈ positiveMarkoffTriples`. -/
abbrev IsMarkovNumber : ℤ → Prop :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber

/-- Definitional equality for `Markoff.IsMarkovNumber`. -/
lemma isMarkovNumber_def (c : ℤ) :
    IsMarkovNumber c = (∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c) :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_def c

/-- Unfolding characterization for `Markoff.IsMarkovNumber`. -/
theorem isMarkovNumber_iff {c : ℤ} :
    IsMarkovNumber c ↔ ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_iff

/-- The set `Markoff.markovNumbers` of all Markoff numbers. -/
abbrev markovNumbers : Set ℤ :=
  PaperLib.NumberTheory.Markoff.markoffNumbers

/-- Definitional equality for `Markoff.markovNumbers`. -/
lemma markovNumbers_def : markovNumbers = {c | IsMarkovNumber c} :=
  PaperLib.NumberTheory.Markoff.markoffNumbers_def

/-- Membership characterization for `Markoff.markovNumbers`. -/
theorem mem_markovNumbers_iff {c : ℤ} : c ∈ markovNumbers ↔ IsMarkovNumber c :=
  PaperLib.NumberTheory.Markoff.mem_markoffNumbers_iff

/-- Every Markoff number is strictly positive. -/
theorem IsMarkovNumber.pos {c : ℤ} (hc : IsMarkovNumber c) : 0 < c :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.pos hc

/-- Every Markoff number `c` appears as a largest coordinate of some positive Markoff triple. -/
theorem IsMarkovNumber.exists_positiveMarkoffTriple_forall_le {c : ℤ} (hc : IsMarkovNumber c) :
    ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c ∧ ∀ j, x j ≤ c :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_positiveMarkoffTriple_forall_le hc

/-- A positive integer `c` is a Markoff number if and only if it is the largest coordinate of some
positive Markoff triple. -/
theorem isMarkovNumber_iff_exists_sup' {c : ℤ} :
    IsMarkovNumber c ↔ ∃ x ∈ positiveMarkoffTriples, univ.sup' univ_nonempty x = c :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_iff_exists_sup'

/-- An integer `c` is a Markoff number if and only if there exist integers `0 < a ≤ b ≤ c` solving
`a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovNumber_iff_exists_ordered {c : ℤ} :
    IsMarkovNumber c ↔
      ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_iff_exists_ordered

/-- A natural number `c` is a Markoff number if and only if there exist natural numbers
`0 < a ≤ b ≤ c` solving `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovNumber_iff_exists_ordered_nat {c : ℕ} :
    IsMarkovNumber (c : ℤ) ↔
      ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_iff_exists_ordered_nat

/-- The set of Markoff numbers is infinite. -/
theorem infinite_markovNumbers : markovNumbers.Infinite :=
  PaperLib.NumberTheory.Markoff.infinite_markoffNumbers

/-! ### 2. Frobenius's Markoff Uniqueness Conjecture -/

/-- **Markoff uniqueness at `c`**: canonical compatibility alias for
`PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt`. -/
abbrev IsMarkovUniqueAt : ℤ → Prop :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt

/-- Definitional equality for `Markoff.IsMarkovUniqueAt`. -/
lemma isMarkovUniqueAt_def (c : ℤ) :
    IsMarkovUniqueAt c =
      (∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y) :=
  propext PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff_perm

/-- Unfolding characterization for `Markoff.IsMarkovUniqueAt`. -/
theorem isMarkovUniqueAt_iff {c : ℤ} :
    IsMarkovUniqueAt c ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff_perm

/-- Equivalence between `Markoff.IsMarkovUniqueAt c` and uniqueness of ordered pairs `(a, b)`
with `0 < a ≤ b ≤ c` and `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovUniqueAt_iff_ordered {c : ℤ} :
    IsMarkovUniqueAt c ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ,
        0 < a₁ → a₁ ≤ b₁ → b₁ ≤ c → a₁ ^ 2 + b₁ ^ 2 + c ^ 2 = 3 * a₁ * b₁ * c →
        0 < a₂ → a₂ ≤ b₂ → b₂ ≤ c → a₂ ^ 2 + b₂ ^ 2 + c ^ 2 = 3 * a₂ * b₂ * c →
        a₁ = a₂ ∧ b₁ = b₂ := by
  dsimp only [IsMarkovUniqueAt]
  rw [PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff_ordered]
  exact ⟨fun h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂ ↦
    h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂,
    fun h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂ ↦
    h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂⟩

/-- Set-subsingleton reformulation of `Markoff.IsMarkovUniqueAt c`. -/
theorem isMarkovUniqueAt_iff_subsingleton {c : ℤ} :
    IsMarkovUniqueAt c ↔
      {p : ℤ × ℤ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c}.Subsingleton :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff_subsingleton

/-- If `c` is not a Markoff number, then `Markoff.IsMarkovUniqueAt c` holds vacuously. -/
theorem isMarkovUniqueAt_of_not_isMarkovNumber {c : ℤ} (hc : ¬ IsMarkovNumber c) :
    IsMarkovUniqueAt c :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_of_not_isMarkoffNumber hc

/-- For a Markoff number `c`, `Markoff.IsMarkovUniqueAt c` is equivalent to the unique existence
of an ordered pair `(a, b)` with `0 < a ≤ b ≤ c` and `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem IsMarkovNumber.isMarkovUniqueAt_iff_existsUnique {c : ℤ} (hc : IsMarkovNumber c) :
    IsMarkovUniqueAt c ↔
      ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.markoffUniquenessAt_iff_existsUnique hc

/-- **Frobenius's Markoff Uniqueness Conjecture (1913)**: compatibility alias for
`PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture`. -/
abbrev MarkovUniquenessConjecture : Prop :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture

/-- Definitional equality for `Markoff.MarkovUniquenessConjecture`. -/
lemma markovUniquenessConjecture_def :
    MarkovUniquenessConjecture = (∀ c : ℤ, IsMarkovUniqueAt c) :=
  rfl

/-- Unfolding characterization for `Markoff.MarkovUniquenessConjecture`. -/
theorem markovUniquenessConjecture_iff :
    MarkovUniquenessConjecture ↔ ∀ c : ℤ, IsMarkovUniqueAt c :=
  Iff.rfl

/-- Equivalent unique-existence formulation of `Markoff.MarkovUniquenessConjecture`. -/
theorem markovUniquenessConjecture_iff_existsUnique :
    MarkovUniquenessConjecture ↔
      ∀ c, IsMarkovNumber c →
        ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
          p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessConjecture_iff_existsUnique

/-- Equivalent permutation formulation of `Markoff.MarkovUniquenessConjecture`. -/
theorem markovUniquenessConjecture_iff_exists_perm :
    MarkovUniquenessConjecture ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = univ.sup' univ_nonempty y →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessConjecture_iff_exists_perm

/-- Conditional consequence: under `Markoff.MarkovUniquenessConjecture`, every Markoff number `c`
admits a unique ordered pair `(p.1, p.2)` with `0 < p.1 ≤ p.2 ≤ c` and
`p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c`. -/
theorem MarkovUniquenessConjecture.existsUnique (h : MarkovUniquenessConjecture) {c : ℤ}
    (hc : IsMarkovNumber c) :
    ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
      p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture.existsUnique h hc

/-- Conditional consequence: under `Markoff.MarkovUniquenessConjecture`, any two positive Markoff
triples with equal largest coordinate are coordinate permutations of each other. -/
theorem MarkovUniquenessConjecture.exists_perm (h : MarkovUniquenessConjecture)
    {x y : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) (hy : y ∈ positiveMarkoffTriples)
    (hmax : univ.sup' univ_nonempty x = univ.sup' univ_nonempty y) :
    ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture.exists_perm h hx hy hmax

/-! ### 3. Unconditional Witnesses, Small-`c` Classification, and Sharpness -/

/-- Positive witness: `1` is a Markoff number, via `(1, 1, 1)`. -/
theorem one_mem_markovNumbers : (1 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_one

/-- Positive witness: `2` is a Markoff number, via `(1, 1, 2)`. -/
theorem two_mem_markovNumbers : (2 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_two

/-- Positive witness: `5` is a Markoff number, via `(1, 2, 5)`. -/
theorem five_mem_markovNumbers : (5 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_five

/-- Positive witness: `13` is a Markoff number, via `(1, 5, 13)`. -/
theorem thirteen_mem_markovNumbers : (13 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_thirteen

/-- Positive witness: `29` is a Markoff number, via `(2, 5, 29)`. -/
theorem twentyNine_mem_markovNumbers : (29 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_twenty_nine

/-- Positive witness: `34` is a Markoff number, via `(1, 13, 34)`. -/
theorem thirtyFour_mem_markovNumbers : (34 : ℤ) ∈ markovNumbers :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_thirty_four

/-- Negative witness: no nonpositive integer `c ≤ 0` is a Markoff number. -/
theorem not_mem_markovNumbers_of_nonpos {c : ℤ} (hc : c ≤ 0) : c ∉ markovNumbers :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_of_nonpos hc

/-- Complete classification of ordered positive Markoff triples `(a, b, c)` with `c ≤ 6`:
the only solutions are `(1, 1, 1)`, `(1, 1, 2)`, and `(1, 2, 5)`. -/
theorem ordered_markoff_eq_of_le_six {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 6) (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 5) :=
  PaperLib.NumberTheory.Markoff.ordered_markoff_eq_of_le_six ha hab hbc hc heq

/-- Negative witness: `3` is not a Markoff number. -/
theorem three_not_mem_markovNumbers : (3 : ℤ) ∉ markovNumbers :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_three

/-- Negative witness: `4` is not a Markoff number. -/
theorem four_not_mem_markovNumbers : (4 : ℤ) ∉ markovNumbers :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_four

/-- Negative witness: `6` is not a Markoff number. -/
theorem six_not_mem_markovNumbers : (6 : ℤ) ∉ markovNumbers :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_six

/-- Base-case uniqueness: `Markoff.IsMarkovUniqueAt c` holds unconditionally for every `c ≤ 5`. -/
theorem isMarkovUniqueAt_of_le_five {c : ℤ} (hc : c ≤ 5) : IsMarkovUniqueAt c :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_of_le_five hc

/-- Sharpness witness for the positivity hypothesis in `Markoff.MarkovUniquenessConjecture`. -/
theorem exists_markoffSet_distinct_same_max :
    ∃ x ∈ markoffSet ℤ, ∃ y ∈ markoffSet ℤ,
      univ.sup' univ_nonempty x = 1 ∧ univ.sup' univ_nonempty y = 1 ∧
      ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y :=
  PaperLib.NumberTheory.Markoff.exists_markoffSet_distinct_same_max

/-- Sharpness witness for the maximal-coordinate hypothesis in `Markoff.IsMarkovUniqueAt`. -/
theorem exists_positiveMarkoffTriples_mem_not_perm :
    ∃ x ∈ positiveMarkoffTriples, ∃ y ∈ positiveMarkoffTriples,
      x 0 = 1 ∧ y 0 = 1 ∧ ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y :=
  PaperLib.NumberTheory.Markoff.exists_positiveMarkoffTriples_mem_not_perm

end Markoff
