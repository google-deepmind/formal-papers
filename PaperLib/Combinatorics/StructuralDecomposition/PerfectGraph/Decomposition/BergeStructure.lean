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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# The decomposition theorem for Berge graphs

Every Berge graph is basic, or it or its complement admits a proper 2-join, or it admits a proper
homogeneous pair or a balanced skew partition. This is the main structure theorem for Berge graphs.
Basic graphs are perfect, and a minimum imperfect graph admits none of these decompositions, so the
theorem gives the strong perfect graph theorem.

## Main results

* `isBasic_or_decomposition_of_isBerge`: the decomposition theorem

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 1.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Every Berge graph `G` is basic, or `G` or its complement admits a proper 2-join, or `G` admits a
proper homogeneous pair, or `G` admits a balanced skew partition. This is statement 1.3 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem isBasic_or_decomposition_of_isBerge [Finite V] (G : SimpleGraph V) (hG : IsBerge G) :
    IsBasic G ∨
      (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
      AdmitsProperHomogeneousPair G ∨
      AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  obtain ⟨hbasic, ⟨h2j, h2jc⟩, hhp, hskew⟩ := hcon
  -- The failure of the first alternative unpacks into the six negations of `IsBasic`.
  rw [IsBasic] at hbasic
  push Not at hbasic
  obtain ⟨⟨hbip, hlg, hds⟩, ⟨hbipc, hlgc, _hdsc⟩⟩ := hbasic
  have hrec : Recalcitrant G :=
    ⟨hG, ⟨hlg, hlgc, hds⟩, ⟨h2j, h2jc⟩, ⟨hhp, hskew⟩⟩
  rcases isBipartite_or_compl_of_recalcitrant G hrec with h | h
  · exact hbip h
  · exact hbipc h

end PaperLib.PerfectGraph
