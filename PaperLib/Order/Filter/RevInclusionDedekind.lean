/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.TukeyTop

/-!
# Dedekind Completeness and Monotone Tukey Criteria for Filter Reverse-Inclusion Posets

This module proves that the reverse-inclusion poset `Filter.RevInclusionPoset F` of any filter
$F$ on $\alpha$ is Dedekind complete (every bounded subset $A \subseteq F$ admits the least upper
bound $\bigcap_{B \in A} B \in F$) and deduces the Gartside–Mamatelashvili monotone-map and
antitone-filter-base characterizations of $P \ge_T (F, \supseteq)$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Filter.RevInclusionPoset.isDedekindCompletePoset`: Dedekind completeness of
  `Filter.RevInclusionPoset F`.
- `Filter.tukeyGe_revInclusionPoset_iff_exists_monotone`: $P \ge_T (F, \supseteq)$ holds if and
  only if there exists a monotone map $\varphi : P \to (F, \supseteq)$ with cofinal range.
- `Filter.tukeyGe_revInclusionPoset_iff_exists_antitone_sets`: $P \ge_T (F, \supseteq)$ holds if
  and only if there exists an antitone family $B : P \to \mathcal{P}(\alpha)$ of members of $F$
  forming a filter base for $F$.

## References

* P. Gartside and A. Mamatelashvili, *The Tukey order on compact subsets of separable metric
  spaces* (2016), J. Symb. Logic 81(1), 181--200.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Chapters 2 & 3, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* Xuan Gong, Dekui Peng, *Cofinal types of topological groups*, arXiv:2605.25445 (2026) (source
  licensed under CC BY 4.0).

## Tags

filter, reverse inclusion, Dedekind complete, Tukey order, monotone quotient
-/

public section

open Order PaperLib.Order

namespace Filter

/-- Dedekind completeness of `Filter.RevInclusionPoset F`: every subset $A$ bounded above by
$U \in F$ admits the least upper bound $\bigcap_{B \in A} B \in F$. -/
theorem RevInclusionPoset.isDedekindCompletePoset {α : Type*} (F : Filter α) :
    PaperLib.Order.IsDedekindCompletePoset F.RevInclusionPoset where
  exists_isLUB_of_bddAbove := fun ⦃A⦄ ⟨U, hU⟩ ↦
    ⟨RevInclusionPoset.ofMem (⋂ B ∈ A, B.elem.val)
        (Filter.mem_of_superset U.elem.property (Set.subset_iInter₂ fun _ hB ↦ hU hB)),
      fun _ hB ↦ Set.biInter_subset_of_mem hB,
      fun _ hW ↦ Set.subset_iInter₂ fun _ hB ↦ hW hB⟩

/-- Gartside–Mamatelashvili monotone-quotient characterization of $P \ge_T (F, \supseteq)$: for any
preorder $P$ and filter $F$ on $\alpha$, $P \ge_T (F, \supseteq)$ holds if and only if there exists
a monotone map $\varphi : P \to (F, \supseteq)$ with cofinal range. -/
theorem tukeyGe_revInclusionPoset_iff_exists_monotone {P α : Type*} [Preorder P] {F : Filter α} :
    TukeyGe P F.RevInclusionPoset ↔
      ∃ φ : P → F.RevInclusionPoset, Monotone φ ∧ IsCofinal (Set.range φ) :=
  tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset
    (RevInclusionPoset.isDedekindCompletePoset F)

/-- Antitone-filter-base characterization of $P \ge_T (F, \supseteq)$: for any preorder $P$ and
filter $F$ on $\alpha$, $P \ge_T (F, \supseteq)$ holds if and only if there exists an antitone
family $B : P \to \mathcal{P}(\alpha)$ of members of $F$ forming a filter base of $F$. -/
theorem tukeyGe_revInclusionPoset_iff_exists_antitone_sets {P α : Type*} [Preorder P]
    {F : Filter α} :
    TukeyGe P F.RevInclusionPoset ↔
      ∃ B : P → Set α, (∀ p, B p ∈ F) ∧ Antitone B ∧ ∀ U ∈ F, ∃ p : P, B p ⊆ U := by
  rw [tukeyGe_revInclusionPoset_iff_exists_monotone]
  refine ⟨fun ⟨φ, hmono, hcof⟩ ↦ ⟨fun p ↦ (φ p).elem.val, fun p ↦ (φ p).elem.property,
      fun _ _ hp ↦ RevInclusionPoset.le_iff.mp (hmono hp), fun U hU ↦ ?_⟩,
    fun ⟨B, hBF, hanti, hcof⟩ ↦ ⟨fun p ↦ RevInclusionPoset.ofMem (B p) (hBF p),
      fun _ _ hp ↦ hanti hp, fun A ↦ ?_⟩⟩
  · rcases hcof (RevInclusionPoset.ofMem U hU) with ⟨_, ⟨p, rfl⟩, hle⟩
    exact ⟨p, hle⟩
  · rcases hcof A.elem.val A.elem.property with ⟨p, hp⟩
    exact ⟨RevInclusionPoset.ofMem (B p) (hBF p), Set.mem_range_self p, hp⟩

end Filter
