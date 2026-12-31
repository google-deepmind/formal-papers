/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# Common neighbours and common nonneighbours in `F₁₀` and `F₁₁`

This file proves two short facts. The first is about common nonneighbours in a graph in `F₁₁`. Let
`Y` and `Z` be anticonnected sets that are complete to each other, and let `s` and `t` be adjacent
vertices that are neither `Y`-complete nor `Z`-complete. Two antipaths join `s` and `t`, one through
`Y` and one through `Z`. Together they form an antihole, which has length four. So the antipath
through `Y` has one internal vertex, and this vertex misses `s` and `t`.

The second fact holds for graphs in `F₁₀`. Let two adjacent vertices `s` and `t` close a path to a
long hole. If a vertex sees `s` and `t`, then it does not see the next vertex of the hole on either
side, since no vertex sees three consecutive vertices of a long hole.

## Main results

* `exists_common_nonneighbour`: a vertex of `Y` nonadjacent to `s` and `t`
* `not_adj_ends_of_two_attachments`: a vertex that sees two adjacent vertices of a long hole does
  not see the next vertices of the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁`, and let `Y` and `Z` be anticonnected sets that are complete to each other.
If `s` and `t` are adjacent and neither of them is `Y`-complete or `Z`-complete, then some vertex of
`Y` is nonadjacent to both. -/
theorem exists_common_nonneighbour (hG : InF11 G) {Y Z : Set V} (hY : AnticonnectedSet G Y)
    (hZ : AnticonnectedSet G Z) (hYZ : G.IsCompleteBetween Y Z) {s t : V} (hst : G.Adj s t)
    (hsY : ¬ VertexComplete G s Y) (htY : ¬ VertexComplete G t Y)
    (hsZ : ¬ VertexComplete G s Z) (htZ : ¬ VertexComplete G t Z) :
    ∃ y ∈ Y, ¬ G.Adj s y ∧ ¬ G.Adj t y := by
  obtain ⟨Q, hQ, hQY⟩ := hY.exists_antipath_interior_in hsY htY
  obtain ⟨R, hR, hRZ⟩ := hZ.exists_antipath_interior_in hsZ htZ
  have hQ3 := hQ.three_le_length_of_adj hst
  have hR3 := hR.three_le_length_of_adj hst
  obtain ⟨hhole, hlen⟩ := isAntiholeList_of_two_antipaths hYZ.symm hst hQ hQY hR hRZ
  have hQ2 : pathLength Q = 2 := by
    rw [hG.length_eq_four hhole] at hlen
    simp only [pathLength.eq_1] at hlen ⊢
    omega
  obtain ⟨y, rfl, hsy, hyt⟩ := hQ.isPathFrom.exists_eq_triple_of_length_two hQ2
  exact ⟨y, hQY y (by simp [interior]), hsy.2, fun h => hyt.2 h.symm⟩

/-- Let `G` be in `F₁₀`. Let `p` be a path from `u` to `v` with at least three vertices, and let `s`
and `t` be adjacent vertices whose only neighbours on `p` are `u` and `v`. If a vertex is adjacent
to `s` and `t`, then it is adjacent to neither `u` nor `v`, since `u`, `s`, `t` and `v` are
consecutive vertices of a hole of length at least six. -/
theorem not_adj_ends_of_two_attachments (hG : InF10 G) {p : List V} {u v s t z : V}
    (hp : IsPathFrom G p u v) (hlen : 3 ≤ p.length) (hst : G.Adj s t)
    (hsp : ∀ x ∈ p, (G.Adj s x ↔ x = u)) (htp : ∀ x ∈ p, (G.Adj t x ↔ x = v)) (hzs : G.Adj z s)
    (hzt : G.Adj z t) : ¬ G.Adj z u ∧ ¬ G.Adj z v := by
  obtain ⟨hu, hv⟩ := hp.ends_mem
  have huv : ¬ G.Adj u v := hp.not_adj_of_two_le_pathLength (by rw [pathLength.eq_1]; omega)
  -- the vertices `s` and `t` are off `p`, since otherwise `s = v` or `t = u`, and `u` sees `v`
  have hs : s ∉ p := fun h => huv ((htp s h).mp hst.symm ▸ (hsp u hu).mpr rfl).symm
  have ht : t ∉ p := fun h => huv ((hsp t h).mp hst ▸ (htp v hv).mpr rfl)
  have hhole := hp.isHoleList_of_two_attachments (by rw [pathLength.eq_1]; omega) hst
    ⟨hs, hsp⟩ ⟨ht, htp⟩
  have h6 : 6 ≤ (t :: s :: p).length := by
    obtain ⟨k, hk⟩ := hG.isBerge.even_of_isHoleList hhole
    simp only [List.length_cons] at hk ⊢
    omega
  exact ⟨fun hzu => hG.not_exists_adj_consecutive hhole h6 ⟨z, t, s, u, hhole.isRimNeighbours_of_adj
      (by simp) (by simp) (by simp [hu]) (fun h => ht (h ▸ hu)) hst ((hsp u hu).mpr rfl), hzt, hzs,
      hzu⟩,
    fun hzv => hG.not_exists_adj_consecutive hhole h6 ⟨z, s, t, v, hhole.isRimNeighbours_of_adj
      (by simp) (by simp) (by simp [hv]) (fun h => hs (h ▸ hv)) hst.symm ((htp v hv).mpr rfl), hzs,
      hzt, hzv⟩⟩

end PaperLib.PerfectGraph
