/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar

/-!
# The clique number over a union of components

A clique meets at most one component of a set, since there are no edges between components. So if
`ω(R ∪ f P) ≤ k` for every component `P` of `A`, where `f P ⊆ P`, then `ω` of `R` together with all
the sets `f P` is still at most `k`. This file proves that bound, which is used in the proof that a
minimum imperfect graph has no balanced skew partition.

## Main results

* `cliqueNum_union_iUnion_le`: the bound over all components

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If, for every component `P` of the nonempty set `A`, the set `f P` is contained
in `P` and `ω(R ∪ f P) ≤ k`, then `ω` of `R` together with **all** the `f P` at once
is still at most `k`. -/
theorem cliqueNum_union_iUnion_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {A R : Set V} {f : Set V → Set V} {k : ℕ}
    (hA : A.Nonempty)
    (hsub : ∀ P : Set V, IsComponent G A P → f P ⊆ P)
    (hbound : ∀ P : Set V, IsComponent G A P → (G.induce (R ∪ f P)).cliqueNum ≤ k) :
    (G.induce (R ∪ ⋃ P ∈ {Q : Set V | IsComponent G A Q}, f P)).cliqueNum ≤ k := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨K, hKU, hK, hcard⟩ :=
    exists_clique_card_eq_cliqueNum G
      (R ∪ ⋃ P ∈ {Q : Set V | IsComponent G A Q}, f P)
  -- a single component `P₀` absorbs every vertex of `K` that is not in `R`
  obtain ⟨P₀, hP₀, hKsub⟩ : ∃ P₀ : Set V, IsComponent G A P₀ ∧ (↑K : Set V) ⊆ R ∪ f P₀ := by
    by_cases hall : (↑K : Set V) ⊆ R
    · -- no such vertex: any component will do, and `A ≠ ∅` supplies one
      obtain ⟨v, hv⟩ := hA
      obtain ⟨P₀, hP₀, -⟩ := exists_isComponent_mem G A hv
      exact ⟨P₀, hP₀, hall.trans Set.subset_union_left⟩
    · obtain ⟨x, hxK, hxR⟩ : ∃ x ∈ (↑K : Set V), x ∉ R := by
        by_contra hc
        push Not at hc
        exact hall hc
      obtain ⟨P₀, hP₀, hxP₀⟩ : ∃ P₀ : Set V, IsComponent G A P₀ ∧ x ∈ f P₀ := by
        rcases hKU hxK with h | h
        · exact absurd h hxR
        · simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using h
      refine ⟨P₀, hP₀, ?_⟩
      intro y hyK
      rcases hKU hyK with hyR | hyU
      · exact Set.mem_union_left _ hyR
      · obtain ⟨P₁, hP₁, hyP₁⟩ : ∃ P₁ : Set V, IsComponent G A P₁ ∧ y ∈ f P₁ := by
          simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hyU
        rcases eq_or_ne P₀ P₁ with rfl | hne
        · exact Set.mem_union_right _ hyP₁
        · -- there are no edges between distinct components, but `K` is a clique
          rcases eq_or_ne x y with rfl | hxy
          · exact Set.mem_union_right _ hxP₀
          · exact absurd (hK hxK hyK hxy)
              (anticomplete_of_isComponent G hP₀ hP₁ hne
                (hsub P₀ hP₀ hxP₀) (hsub P₁ hP₁ hyP₁))
  calc (G.induce (R ∪ ⋃ P ∈ {Q : Set V | IsComponent G A Q}, f P)).cliqueNum
      = K.card := hcard.symm
    _ ≤ (G.induce (R ∪ f P₀)).cliqueNum :=
        card_le_cliqueNum_induce G hKsub hK
    _ ≤ k := hbound P₀ hP₀

end PaperLib.PerfectGraph
