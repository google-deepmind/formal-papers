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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.HyperprismLocalReduction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.LocalAttachments
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs with an even prism

Assume there is no nondegenerate appearance of `K₄`. A Berge graph with an even prism is an even
prism on nine vertices, or admits a proper 2-join, or admits a balanced skew partition.

## Main results

* `evenPrism_or_proper2Join_or_balancedSkewPartition`: the three outcomes for a graph with an even
  prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `G` be Berge such that there is no nondegenerate appearance of `K₄` in `G`. If `G` has an
even prism, then `G` is an even prism on nine vertices, or `G` admits a proper 2-join, or `G` admits
a balanced skew partition. This is statement 10.6 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem evenPrism_or_proper2Join_or_balancedSkewPartition [Finite V] (G : SimpleGraph V) (hG :
    IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (heven : ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) :
    ((∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃ ∧
        {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} ∪ {v : V | v ∈ R₃} = Set.univ) ∧
      Nat.card V = 9) ∨
    AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  apply evenPrismOutcome_of_hyperprismLocalOrSkew G hG hK4
  · intro hG' hK4' A B C hH hmax
    exact
      balancedSkewPartition_or_local_of_maximal_hyperprism G hG' hK4' A B C hH hmax
  · exact heven

end PaperLib.PerfectGraph
