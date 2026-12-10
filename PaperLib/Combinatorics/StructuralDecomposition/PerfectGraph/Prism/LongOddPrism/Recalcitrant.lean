/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.NoLongAntihole.CompleteOrBipartite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.LongHoleAntihole.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs

If a graph is recalcitrant, then it or its complement is bipartite.

## Main results

* `isBipartite_or_compl_of_recalcitrant`: a recalcitrant graph or its complement is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.5)
-/

public section

namespace PaperLib.PerfectGraph

/-- A graph with no edges at all is 2-colourable, hence bipartite.  (Used twice below:
`G` complete makes `Ḡ` edgeless, and `Ḡ` complete makes `G` edgeless.) -/
private theorem bipartite_of_no_adj {W : Type*} {H : SimpleGraph W}
    (h : ∀ u v : W, ¬ H.Adj u v) : H.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {u v} hadj => absurd hadj (h u v)⟩

variable {V : Type*}

/-- If `G` is recalcitrant, then `G` or its complement is bipartite. This is statement 13.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem isBipartite_or_compl_of_recalcitrant [Finite V] (G : SimpleGraph V) (hG : Recalcitrant G) :
    G.IsBipartite ∨ Gᶜ.IsBipartite := by
  classical
  have := Fintype.ofFinite V
  -- the last condition in `Recalcitrant`: `G` admits no balanced skew partition
  have hbsp : ¬ AdmitsBalancedSkewPartition G := by
    obtain ⟨-, -, -, -, h⟩ := hG
    exact h
  rcases inF11_or_compl_of_recalcitrant G hG with h11 | h11
  · rcases complete_or_isBipartite_or_admitsBalancedSkewPartition G h11 with hcomp | hbip | hskew
    · -- `G` complete, so `Ḡ` has no edges and is therefore bipartite.
      refine Or.inr (bipartite_of_no_adj ?_)
      intro u v huv
      rw [SimpleGraph.compl_adj] at huv
      exact huv.2 (hcomp u v huv.1)
    · exact Or.inl hbip
    · exact absurd hskew hbsp
  · rcases complete_or_isBipartite_or_admitsBalancedSkewPartition Gᶜ h11
        with hcomp | hbip | hskew
    · -- `Ḡ` complete, so `G` has no edges and is therefore bipartite.
      refine Or.inl (bipartite_of_no_adj ?_)
      intro u v huv
      have hcv : Gᶜ.Adj u v := hcomp u v (G.ne_of_adj huv)
      rw [SimpleGraph.compl_adj] at hcv
      exact hcv.2 huv
    · exact Or.inr hbip
    · exact absurd (admitsBalancedSkewPartition_compl.mp hskew) hbsp

end PaperLib.PerfectGraph
