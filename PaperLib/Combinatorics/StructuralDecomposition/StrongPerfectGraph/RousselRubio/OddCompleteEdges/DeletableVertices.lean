/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.LineParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.MarkedPairs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.TailParity
import Mathlib.Tactic.TypeStar

/-!
# Two deletable vertices of `X`

Let `x₁, x₂` be distinct vertices of `X` such that `X \ {xᵢ}` and `(X \ {xᵢ}) ∪ Y` are
anticonnected. Both deleted sets give odd counts of complete edges. The antihole argument rules out
lines with one edge, optimality rules out longer odd lines, and the parity rules for intervals give
a contradiction with the odd length of the path.

## Main results

* `false_of_two_deletable_vertices`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Let `x₁, x₂ ∈ X` be distinct with `X \ {xᵢ}` and `(X \ {xᵢ}) ∪ Y`
anticonnected for `i = 1, 2`. If both `X \ {x₁}` and `X \ {x₂}` have an odd number of complete edges
on `P`, we get a contradiction. -/
theorem false_of_two_deletable_vertices [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁))
    (x₁ x₂ : V) (hx₁ : x₁ ∈ c.X) (hx₂ : x₂ ∈ c.X) (hne : x₁ ≠ x₂)
    (hdel₁ : AnticonnectedSet G (c.X \ {x₁}))
    (hdel₂ : AnticonnectedSet G (c.X \ {x₂}))
    (hunion₁ : AnticonnectedSet G ((c.X \ {x₁}) ∪ c.Y))
    (hunion₂ : AnticonnectedSet G ((c.X \ {x₂}) ∪ c.Y))
    (hodd₁ : Odd {e : Sym2 V | ∃ u ∈ c.core.p, ∃ v ∈ c.core.p,
      e = s(u, v) ∧ EdgeComplete G (c.X \ {x₁}) u v}.ncard)
    (hodd₂ : Odd {e : Sym2 V | ∃ u ∈ c.core.p, ∃ v ∈ c.core.p,
      e = s(u, v) ∧ EdgeComplete G (c.X \ {x₂}) u v}.ncard) : False := by
  classical
  let A := c.X \ {x₁}
  let B := c.X \ {x₂}
  let W₁ := CompleteAtIndex G A c.core.p
  let W₂ := CompleteAtIndex G B c.core.p
  have hBerge : IsBerge G := hG.isBerge
  have hpos := path_length_pos c.core.isPathFrom.isPathList
  have h0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq hpos
  have hW₁0 : W₁ 0 := by
    refine ⟨hpos, ?_⟩
    rw [h0]
    exact fun w hw => c.core.vertexComplete_p₁ w hw.1
  have hW₂0 : W₂ 0 := by
    refine ⟨hpos, ?_⟩
    rw [h0]
    exact fun w hw => c.core.vertexComplete_p₁ w hw.1
  have hsep : ∀ i, W₁ i → W₂ i → i = 0 :=
    marks_disjoint G c hfirst x₁ x₂ hne
  have hnonadj := cross_nonadjacent G hBerge z c hfirst
    x₁ x₂ hx₁ hx₂ hne hodd₁ hodd₂
  have hABeq : A ∪ B = c.X := by
    apply Set.Subset.antisymm
    · rintro w (h | h) <;> exact h.1
    · intro w hw
      by_cases he : w = x₁
      · exact Or.inr ⟨hw, fun he₂ => hne (he.symm.trans he₂)⟩
      · exact Or.inl ⟨hw, he⟩
  have hAB : AnticonnectedSet G (A ∪ B) := by rw [hABeq]; exact c.anticonnectedSet_X
  have hBA : AnticonnectedSet G (B ∪ A) := by simpa [Set.union_comm] using hAB
  have hAsub : A ⊆ c.X ∪ c.Y := fun _ hw => Or.inl hw.1
  have hBsub : B ⊆ c.X ∪ c.Y := fun _ hw => Or.inl hw.1
  have hlines : ∀ a b, IsMixedLine W₁ W₂ a b → Even (b - a) := by
    intro a b hl
    have hl' := hl
    obtain ⟨ha, hab, hmix, -⟩ := hl'
    rcases hmix with h | h
    · exact oriented_line_even G z c hopt A B hdel₁ hdel₂
        hAB hAsub hBsub hsep a b hl h.1 h.2
        (hnonadj a b ha (by omega) h.1.1 h.2.1 h.1 h.2)
    · exact oriented_line_even G z c hopt B A hdel₂ hdel₁
        hBA hBsub hAsub (fun i hiB hiA => hsep i hiA hiB) a b
        (IsMixedLine.symm hl) h.1 h.2
        (fun hadj => hnonadj b a (by omega) ha h.2.1 h.1.1 h.2 h.1 hadj.symm)
  obtain ⟨i, _, hi⟩ := exists_edge_index G A c.core.p c.core.isPathFrom.isPathList hodd₁
  obtain ⟨j, _, hj⟩ := exists_edge_index G B c.core.p c.core.isPathFrom.isPathList hodd₂
  apply even_lines_absurd W₁ W₂ (pathLength c.core.p)
    c.core.odd_pathLength hW₁0 hW₂0
    (fun k hk => by
      have hkl : k < c.core.p.length := hk.elim (fun h => h.1) (fun h => h.1)
      simp only [pathLength]
      omega)
    hsep ⟨i + 1, by omega, hi⟩ ⟨j + 1, by omega, hj⟩
  · intro a b hab ha hb hclean
    exact clean_interval_even G hBerge A hdel₁ c.core.p c.core.isPathFrom.isPathList
      (fun w hw hA => c.core.notMem_X w hw hA.1) z
      (fun w hw => c.vertexComplete_z w (Or.inl hw.1)) c.core.vertexAnticomplete_z
      a b hab hb.1 ha hb hclean
  · intro a b hab ha hb hclean
    exact clean_interval_even G hBerge B hdel₂ c.core.p c.core.isPathFrom.isPathList
      (fun w hw hB => c.core.notMem_X w hw hB.1) z
      (fun w hw => c.vertexComplete_z w (Or.inl hw.1)) c.core.vertexAnticomplete_z
      a b hab hb.1 ha hb hclean
  · exact even_tail_of_last_complete G z c hopt A hdel₁ hunion₁ (fun _ h => h.1)
  · exact even_tail_of_last_complete G z c hopt B hdel₂ hunion₂ (fun _ h => h.1)
  · exact hlines

end PaperLib.PerfectGraph
