/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompleteOrBipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs

If a graph is recalcitrant, then it or its complement is bipartite.

## Main results

* `Recalcitrant.isBipartite_or_compl`: a recalcitrant graph or its complement is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If `G` is recalcitrant, then `G` or its complement is bipartite. This is statement 13.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.isBipartite_or_compl [Finite V] {G : SimpleGraph V} (hG : Recalcitrant G) :
    G.IsBipartite ∨ Gᶜ.IsBipartite := by
  have hbsp := hG.not_admitsBalancedSkewPartition
  rcases hG.inF11_or_compl with h11 | h11
  · rcases eq_top_or_isBipartite_or_admitsBalancedSkewPartition h11 with rfl | hbip | hskew
    · exact Or.inr (compl_top (α := SimpleGraph V) ▸ SimpleGraph.IsBipartite.bot _)
    · exact Or.inl hbip
    · exact absurd hskew hbsp
  · rcases eq_top_or_isBipartite_or_admitsBalancedSkewPartition h11 with htop | hbip | hskew
    · exact Or.inl (compl_eq_top.mp htop ▸ SimpleGraph.IsBipartite.bot _)
    · exact Or.inr hbip
    · exact absurd (admitsBalancedSkewPartition_compl.mp hskew) hbsp

end PaperLib.PerfectGraph
