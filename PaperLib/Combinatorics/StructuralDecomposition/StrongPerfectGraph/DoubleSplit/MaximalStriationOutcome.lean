/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.PartitionCases
import Mathlib.Tactic.TypeStar

/-!
# The outcome of a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement and no overshadowed appearance of `K₄`, in
`G` or its complement. Take a maximal striation and split the remaining vertices into those whose
neighbourhood in the striation is local and those whose neighbourhood resolves it. This file shows
that `G` is then a double split graph, or has a balanced skew partition or a proper 2-join in `G` or
its complement, or `K₄` appears in neither.

## Main results

* `outcome_of_maximalStriation`: the four outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement and no overshadowed appearance of `K₄`
in `G` or `Gᶜ`. Let `(S, T)` be a maximal striation, and split the other vertices into disjoint sets
`M` and `N`, where vertices of `M` have local neighbourhoods in the striation and vertices of `N`
resolve it. Then `G` is a double split graph, or admits a balanced skew partition, or `G` or `Gᶜ`
admits a proper 2-join, or `K₄` appears in neither `G` nor `Gᶜ`. -/
theorem outcome_of_maximalStriation
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hG : IsBerge G)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧
        (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance Gᶜ H K' φ)
    (hcard : 8 ≤ Nat.card V)
    (m n : ℕ)
    (S : Fin m → Set V × Set V × Set V)
    (T : Fin n → Set V × Set V × Set V)
    (hmax : MaximalStriation G S T)
    (M N : Set V)
    (hpartition : M ∪ N = (striationVertices S T)ᶜ)
    (hdisjoint : Disjoint M N)
    (hMlocal : ∀ v ∈ M,
      LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T))
    (hNresolves : ∀ v ∈ N,
      ResolvesStriation G S T (G.neighborSet v ∩ striationVertices S T)) :
    IsDoubleSplitGraph G ∨
      AdmitsBalancedSkewPartition G ∨
      (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
      (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧
        ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have hsetup : MaximalStriationPartition G S T M N :=
    ⟨hG, hnoenl, hnoover, hnoovercompl, hcard, hmax, hpartition, hdisjoint,
      hMlocal, hNresolves⟩
  by_cases hc1 : ∃ f ∈ N, ∃ u ∈ (⋃ i : Fin m, stripVertices (S i)), ¬ G.Adj f u
  · exact doubleSplitOutcome_of_nonneighbour_in_strips hsetup hc1
  · by_cases hc1' : ∃ f ∈ M, ∃ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ Gᶜ.Adj f u
    · exact doubleSplitOutcome_of_compl
        (doubleSplitOutcome_of_nonneighbour_in_strips (MaximalStriationPartition.compl hsetup) hc1')
    · -- Every vertex in `N` is complete to the strips and every vertex in `M` is anticomplete to
      -- the antistrips.
      have hbal : BalancedOutsidePartition G S T M N := by
        push Not at hc1 hc1'
        refine ⟨hc1, fun f hf u hu hadj => ?_⟩
        exact ((SimpleGraph.compl_adj G f u).mp (hc1' f hf u hu)).2 hadj
      rcases Set.eq_empty_or_nonempty M with hM | hM
      · rcases Set.eq_empty_or_nonempty N with hN | hN
        · exact doubleSplitOutcome_of_no_outside_vertices hsetup hM hN
        · exact doubleSplitOutcome_of_compl
            (doubleSplitOutcome_of_no_resolving_vertices (MaximalStriationPartition.compl hsetup)
              (BalancedOutsidePartition.compl hsetup hbal) hM hN)
      · rcases Set.eq_empty_or_nonempty N with hN | hN
        · exact doubleSplitOutcome_of_no_resolving_vertices hsetup hbal hN hM
        · exact doubleSplitOutcome_of_both_kinds hsetup hbal hM hN

end PaperLib.PerfectGraph
