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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.LineGraphOrDecomposition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Appearances of `K₄`

If a Berge graph contains a nondegenerate appearance of `K₄`, then it is the line graph of a
bipartite graph, or it admits a proper 2-join, or it admits a balanced skew partition.

## Main results

* `lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance`: the three outcomes for a
  nondegenerate appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with a nondegenerate appearance of `K₄`. Then `G` is the line graph of a
bipartite graph, or `G` admits a proper 2-join, or `G` admits a balanced skew partition. This is
statement 5.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (hnd : NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H) :
    IsLineGraphOfBipartite G ∨ AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G := by
  -- take a 3-connected `J` with a nondegenerate appearance in `G` and as many edges as possible
  obtain ⟨⟨m, J⟩, ⟨hJ3, n₁, H₁, K₁, happ₁, hnd₁⟩, hmax⟩ :=
    exists_max_nat
      (fun x : (m : ℕ) × SimpleGraph (Fin m) =>
        x.2.IsVertexConnected 3 ∧
          ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
            IsAppearance G x.2 H' K' ∧ NondegenerateAppearance x.2 H')
      (fun x => x.2.edgeSet.ncard) (Nat.card V)
      (by
        rintro ⟨m', J'⟩ ⟨-, n', H', K', ⟨hsub', ⟨φ'⟩⟩, -⟩
        exact hsub'.1.edgeSet_ncard_le.trans
          ((Set.ncard_congr' φ'.toEquiv).trans_le (Set.ncard_le_card K')))
      ⟨⟨4, (⊤ : SimpleGraph (Fin 4))⟩, (by norm_num), n, H, K, happ, hnd⟩
  have hnoenl : ¬ HasNondegenerateEnlargement G J := fun ⟨m', J', henl, h'⟩ =>
    henl.ncard_edgeSet_lt.not_ge (hmax ⟨m', J'⟩ ⟨henl.1, h'⟩)
  rcases lineGraph_or_proper2Join_or_balancedSkewPartition G hG J hJ3 hnoenl n₁ H₁ K₁ happ₁
    (fun hd => absurd hd hnd₁) with hiso | ⟨-, h2join⟩ | hskew
  · exact Or.inl ⟨n₁, H₁, happ₁.isBipartiteSubdivision.2, hiso⟩
  · exact Or.inr (Or.inl h2join)
  · exact Or.inr (Or.inr hskew)

end PaperLib.PerfectGraph
