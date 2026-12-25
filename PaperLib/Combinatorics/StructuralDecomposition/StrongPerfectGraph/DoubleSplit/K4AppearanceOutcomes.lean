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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.Outcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RetainedEdges
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs with an appearance of `K₄`

Let `G` be Berge with an appearance of `K₄`. This file states that `G` or its complement is the line
graph of a bipartite graph, or `G` is a double split graph, or `G` or its complement admits a proper
2-join, or `G` admits a balanced skew partition. If some appearance of `K₄` in `G` or its complement
is nondegenerate, the result on nondegenerate appearances gives this. If `G` contains `L(K₃,₃)` as
an induced subgraph, the result on `L(K₃,₃)` gives a line graph, a nondegenerate appearance or a
balanced skew partition. Otherwise the result on degenerate appearances applies, and its last
outcome contradicts the hypothesis.

## Main results

* `lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance`: the combined outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.7)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with an appearance of `K₄`. Then `G` or its complement is the line graph of a
bipartite graph, or `G` is a double split graph, or `G` or its complement admits a proper 2-join, or
`G` admits a balanced skew partition. This is statement 9.7 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (happ : Appears G (⊤ : SimpleGraph (Fin 4))) :
    (IsLineGraphOfBipartite G ∨ IsLineGraphOfBipartite Gᶜ) ∨
    IsDoubleSplitGraph G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    AdmitsBalancedSkewPartition G := by
  by_cases hndG : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
  · obtain ⟨n, H, K, hap, hnd⟩ := hndG
    rcases lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance G hG n H K hap hnd
      with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hndGc : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
  · obtain ⟨n, H, K, hap, hnd⟩ := hndGc
    rcases lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance Gᶜ hG.compl n H K hap
      hnd with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (admitsBalancedSkewPartition_compl.mp h)))
  -- from here on every appearance of `K₄` in `G` and in `Gᶜ` is degenerate
  by_cases hL33 : ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)
  · obtain ⟨K, hK⟩ := hL33
    rcases k33_lineGraph_or_k4_appearance_or_balancedSkewPartition G hG K hK with
      h | ⟨n, H, K', hap | hap, hnd⟩ | h
    · exact Or.inl (Or.inl (h.elim fun e => isLineGraphOfBipartite_of_embedding
        (SimpleGraph.IsBipartite.completeBipartiteGraph _ _) e.toEmbedding))
    · exact (hndG ⟨n, H, K', hap, hnd⟩).elim
    · exact (hndGc ⟨n, H, K', hap, hnd⟩).elim
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases doubleSplit_or_decomposition_of_degenerate_k4 G hG
      (fun n H K hap => by_contra fun hnd => hndG ⟨n, H, K, hap, hnd⟩)
      (fun n H K hap => by_contra fun hnd => hndGc ⟨n, H, K, hap, hnd⟩) hL33 with
      h | h | h | ⟨hno, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd happ hno

end PaperLib.PerfectGraph
