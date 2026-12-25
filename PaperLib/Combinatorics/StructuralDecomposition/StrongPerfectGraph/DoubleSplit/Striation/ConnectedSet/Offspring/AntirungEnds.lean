/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.MissedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# The ends of an antirung see different ends of the path

Let `R` be an odd path from `r` to `s` off a striation of a Berge graph, with no neighbours on the
strips, whose ends share the antistrips. This file shows that every antirung `Q` has one end
adjacent to `r` and the other adjacent to `s`. Suppose `r` is adjacent to both ends of `Q`. Then `s`
is adjacent to neither. If `Q` has length at least three, then in the complement `s` is adjacent to
both ends of `Q` and to none of its interior, so it closes `Q` into an odd hole of the complement.
If `Q` has length one, then `r` is adjacent to all of `Q` and has no neighbour on any rung, which
was ruled out before.

## Main results

* `IsPathOffStrips.adj_ends_of_antirung`: the ends of an antirung see different ends of the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {R : List V} {r s : V}
  {j : κ} {Q : List V} {x y : V}

/-- Let `R` be a path from `r` to `s` off the strips that shares the antistrips. Then `r` is not
adjacent to both ends of an antirung. -/
private theorem false_of_adj_both_ends (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (hQ : IsSRung Gᶜ (T j) Q) (hxy : IsPathFrom Gᶜ Q x y)
    (hrx : G.Adj r x) (hry : G.Adj r y) : False := by
  obtain ⟨hr, hs⟩ := hR.isPathFrom.ends_mem
  obtain ⟨hxQ, hyQ⟩ := hxy.ends_mem
  obtain ⟨hx, hy⟩ := hQ.ends_mem hxy
  by_cases hone : pathLength Q = 1
  · have ⟨i, _⟩ := hL.nontrivial_strips
    obtain ⟨p, hp⟩ := (hL.isStrip i).exists_isSRung
    refine false_of_short_antirung hG hL hp hQ hone (f := r)
      (fun v hv => hR.not_adj_strip r hr i v (hp.mem_vertices hv)) fun v hv => ?_
    rw [hxy.eq_pair_of_length_one hone, List.mem_pair] at hv
    rcases hv with hv | hv <;> rw [hv]
    · exact hrx
    · exact hry
  · have hodd := hL.odd_of_isSRung_compl j hQ
    have hne : ∀ v ∈ Q, s ≠ v := fun v hv h => hR.notMem s hs
      (by rw [h]; exact antistrip_subset_striationVertices S T j (hQ.mem_vertices hv))
    refine Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_common_neighbour hG.compl hxy
      (hxy.not_adj_of_two_le_pathLength (by obtain ⟨k, hk⟩ := hodd; omega))
      ⟨hne x hxQ, fun h => hR.not_adj_both j x (Or.inl hx) ⟨hrx, h⟩⟩
      ⟨hne y hyQ, fun h => hR.not_adj_both j y (Or.inr hy) ⟨hry, h⟩⟩ fun v hv hadj => ?_)
    exact hadj.2 (hR.adj_middle j v (hQ.mem_middle_of_mem_interior v hv)).2

/-- Let `G` be Berge with a striation, and let `R` be a path from `r` to `s` off the strips that
shares the antistrips. Then every antirung has one end adjacent to `r` and the other adjacent to
`s`. -/
theorem IsPathOffStrips.adj_ends_of_antirung (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (hQ : IsSRung Gᶜ (T j) Q) (hxy : IsPathFrom Gᶜ Q x y) :
    (G.Adj r x ∧ G.Adj s y) ∨ (G.Adj s x ∧ G.Adj r y) := by
  obtain ⟨hxQ, hyQ⟩ := hxy.ends_mem
  rcases hR.adj_or_adj j x (hQ.mem_vertices hxQ) with hx | hx <;>
    rcases hR.adj_or_adj j y (hQ.mem_vertices hyQ) with hy | hy
  · exact (false_of_adj_both_ends hG hL hR hQ hxy hx hy).elim
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact (false_of_adj_both_ends hG hL hR.reverse hQ hxy hx hy).elim

end PaperLib.PerfectGraph
