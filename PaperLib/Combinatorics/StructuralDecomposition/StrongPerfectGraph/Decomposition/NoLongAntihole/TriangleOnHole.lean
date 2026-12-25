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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CommonNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath
import Mathlib.Tactic.TypeStar

/-!
# Triangles on holes and short antipaths

Let `G` be in `F₁₁` with no balanced skew partition. This file shows two facts. First, if a vertex
`z` is adjacent to two adjacent vertices `a, b` of a hole `C`, then `C` has length four and `z` has
a third neighbour on `C`. Second, every antipath of `G` has at most four vertices. For the first
fact, delete `a` and `b` from `C`. This leaves a path whose ends are the only neighbours of `a` and
of `b` on it. The result on vertices complete to a pair, applied to the sets `{a}` and `{b}`, shows
that `z` sees an end of this path. So `z` sees three consecutive vertices of `C`, which is
impossible in `F₁₁` unless `C` has length four. For the second fact, an antipath `r₀-r₁-r₂-r₃-r₄`
gives the hole `r₃-r₁-r₄-r₀` of length four. The vertex `r₂` is adjacent to `r₀` and `r₄` but to no
other vertex of this hole, against the first fact.

## Main results

* `length_eq_four_of_adj_adj`: a vertex that sees both ends of an edge of a hole
* `length_le_four_of_isAntipathList`: antipaths have at most four vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁` with no balanced skew partition. If a vertex `z` is adjacent to two adjacent
vertices `a, b` of a hole `C`, then `C` has length four and `z` is adjacent to a third vertex of
`C`. This is the first part of statement 24.6 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem length_eq_four_of_adj_adj [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} (hC : IsHoleList G C) {z a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (hza : G.Adj z a) (hzb : G.Adj z b) (hab : G.Adj a b) :
    C.length = 4 ∧ ∃ c ∈ C, c ≠ a ∧ c ≠ b ∧ G.Adj z c := by
  obtain ⟨p, u, v, hp, hlen, hmem, hap, hbp⟩ := hC.exists_path_minus_edge ha hb hab
  have hC4 := hC.four_le_length
  -- the vertex `z` sees an end of the path
  have hz : G.Adj z u ∨ G.Adj z v :=
    adj_end_of_vertexComplete_pair hG hbsp (anticonnectedSet_singleton a)
      (anticonnectedSet_singleton b) (by rintro _ rfl _ rfl; exact hab) hp
      (hp.ends_ne (by rw [pathLength.eq_1]; omega))
      (fun w hw => vertexComplete_singleton.trans ((G.adj_comm w a).trans (hap w hw)))
      (fun w hw => vertexComplete_singleton.trans ((G.adj_comm w b).trans (hbp w hw)))
      (vertexComplete_singleton.mpr hza) (vertexComplete_singleton.mpr hzb)
  have hp3 : ¬ 3 ≤ p.length := by
    intro hp3
    have hno := not_adj_ends_of_two_attachments hG.toInF10 hp hp3 hab hap hbp hza hzb
    exact hz.elim hno.1 hno.2
  refine ⟨by omega, ?_⟩
  obtain ⟨hu, hv⟩ := hp.ends_mem
  rw [hmem] at hu hv
  exact hz.elim (fun h => ⟨u, hu.1, hu.2.1, hu.2.2, h⟩) fun h => ⟨v, hv.1, hv.2.1, hv.2.2, h⟩

/-- If `G` is in `F₁₁` with no balanced skew partition, then every antipath of `G` has at most four
vertices. This is the second part of statement 24.6 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem length_le_four_of_isAntipathList [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {q : List V} (hq : IsAntipathList G q) :
    q.length ≤ 4 := by
  by_contra! hq5
  have hadj : ∀ i j (hij : i + 1 < j) (hj : j < q.length), G.Adj q[i] q[j] := fun i j hij hj =>
    by_contra fun h => hq.not_adj_of_gap _ hj (by omega) (by omega)
      ⟨hq.ne_of_ne_index _ _ (by omega), h⟩
  have hnadj : ∀ i (hi : i + 1 < q.length), ¬ G.Adj q[i] q[i + 1] := fun i hi =>
    (hq.adj_succ hi).2
  have hhole : IsHoleList G [q[3], q[1], q[4], q[0]] :=
    isHoleList_four (hadj 1 3 (by omega) _).symm (hadj 1 4 (by omega) _)
      (hadj 0 4 (by omega) _).symm (hadj 0 3 (by omega) _) (hq.ne_of_ne_index _ _ (by omega))
      (hq.ne_of_ne_index _ _ (by omega)) (hnadj 3 hq5) fun h => hnadj 0 (by omega) h.symm
  obtain ⟨-, c, hc, hc₄, hc₀, h⟩ := length_eq_four_of_adj_adj hG hbsp hhole (a := q[4])
    (b := q[0]) (by simp) (by simp) (hadj 2 4 (by omega) _) (hadj 0 2 (by omega) _).symm
    (hadj 0 4 (by omega) _).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false, hc₄, hc₀] at hc
  rcases hc with rfl | rfl
  exacts [hnadj 2 (by omega) h, hnadj 1 (by omega) h.symm]

end PaperLib.PerfectGraph
