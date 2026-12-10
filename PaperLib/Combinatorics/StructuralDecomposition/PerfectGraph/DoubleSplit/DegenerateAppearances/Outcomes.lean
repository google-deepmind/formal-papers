/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.Reduction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.MaximalStriationOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationFromDegenerate
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.K4AppearanceSize
import Mathlib.Tactic.TypeStar

/-!
# Graphs whose appearances of `K₄` are degenerate

Let `G` be Berge with no induced subgraph isomorphic to `L(K₃,₃)`, such that every appearance of
`K₄` in `G` or its complement is degenerate. This file states that `G` is a double split graph, or
`G` admits a balanced skew partition, or `G` or its complement admits a proper 2-join, or `K₄`
appears in neither `G` nor its complement. The proof first shows that no `K₄`-enlargement appears,
and that an overshadowed appearance of `K₄` would give a balanced skew partition. A degenerate
appearance gives a striation, and a maximal striation with the vertices off it split into local and
resolving ones gives the outcome.

## Main results

* `doubleSplit_or_decomposition_of_degenerate_k4`: the outcome for degenerate appearances

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no induced subgraph isomorphic to the line graph of `K₃,₃`, and suppose
every appearance of `K₄` in `G` or in its complement is degenerate. Then `G` is a double split
graph, or `G` admits a balanced skew partition, or `G` or its complement admits a proper 2-join, or
`K₄` appears in neither `G` nor its complement. This is statement 9.6 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem doubleSplit_or_decomposition_of_degenerate_k4 [Finite V] (G : SimpleGraph V) (hG :
    IsBerge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    IsDoubleSplitGraph G ∨
    AdmitsBalancedSkewPartition G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have := Fintype.ofFinite V
  exact doubleSplitOutcome_of_steps G hG hdegG hdegGc hnoL33
    (fun Gx =>
      exists_striation_of_degenerate_k4 Gx)
    (fun Gx =>
      eight_le_card_of_appears_k4 Gx)
    (fun Gx =>
      outcome_of_maximalStriation Gx)

end PaperLib.PerfectGraph
