/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.AntipathLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.EvenPrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.MissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.SecondNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip
import Mathlib.Tactic.TypeStar

/-!
# Paths whose ends are complete to different sets

This file proves statement 17.5. In a graph in `F₇`, let `P` be an odd path of length at least three
from an `X`-complete vertex to the only `Y`-complete vertex of `P`, where `X`, `Y` and `X ∪ Y` are
anticonnected, and let `z` be an `X ∪ Y`-complete vertex without neighbours on `P`. Then `P` has an
odd number of `X`-complete edges.

In an optimal counterexample, let `p_k` be the last neighbour of `x₁`. By the earlier steps, the
number of `W`-complete edges is odd on the whole path and even up to `p_k`, so there is a
`W`-complete edge after `p_k`. Moreover `k > 0`. So `p_k` is not adjacent to `x₂`, and statement
17.3 for the end of the path gives the contradiction.

## Main results

* `IsMixedEndsPath.odd_ncard_completeEdges`: statement 17.5

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}
  {x₁ x₂ y : V} {l m r : List V}

namespace OptimalEvenEdgePath

/-- Let `p_k` be the last neighbour of `x₁` on the path, with `k > 0`, and let `p_j` with
`j > k + 1` be `W`-complete. Then `p_k` is not adjacent to `x₂`. Let `w` be the first vertex of the
antipath not adjacent to `p_k`. The antipath from `x₁` to `w` and `p_k` is even because of `p_j`,
and the end of the path after `p_k` shows that it has only one interior vertex. -/
private theorem not_adj_second (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {k j : ℕ} (hk0 : 0 < k) (hkj : k + 1 < j)
    (hj : j < P.length) (hk : IsGreatest (positions P (G.Adj x₁)) k)
    (hjW : VertexComplete G P[j] {v | v ∈ x₂ :: (l ++ m)}) : ¬ G.Adj P[k] x₂ := by
  obtain ⟨_, hxk⟩ := hk.1
  have hP := h.isPathFrom.isPathList
  have hkP : P[k] ∈ P := List.getElem_mem _
  have hzW := h.hub_vertexComplete.mono L.subset_union
  obtain ⟨u, hu⟩ := L.exists_isAntipathFrom_before
  have hne : ∀ v ∈ x₁ :: x₂ :: (l ++ m), P[k] ≠ v := fun v hv =>
    h.ne_of_mem hkP (L.before_subset hv)
  obtain ⟨w, hwW, hw⟩ := not_vertexComplete_iff.mp fun hc =>
    hk0.ne' (h.eq_zero_of_first_adj L _ hc hxk)
  obtain ⟨t, htmin⟩ := exists_isLeast_positions (p := (Gᶜ.Adj P[k] ·))
    ⟨w, List.mem_cons_of_mem _ hwW, hne w (List.mem_cons_of_mem _ hwW), hw⟩
  obtain ⟨hq, hqonly⟩ := hu.take_of_isLeast htmin
  obtain ⟨ht, hmiss⟩ := htmin.1
  have hqsub := fun v (hv : v ∈ (x₁ :: x₂ :: (l ++ m)).take (t + 1)) => List.mem_of_mem_take hv
  obtain ⟨hQ, -, -⟩ := IsAntipathFrom.concat_of_vertexComplete hq (X := {v | G.Adj P[k] v})
    (fun v hv => by
      obtain ⟨hv, -, hvt⟩ := hq.mem_interior_iff.mp hv
      by_contra hc
      exact hvt ((hqonly v hv).mp ⟨hne v (hqsub v hv), hc⟩))
    hxk.symm (fun _ hv => hv) hmiss.1 hmiss.2
  have hQW : ∀ v ∈ interior ((x₁ :: x₂ :: (l ++ m)).take (t + 1) ++ [P[k]]),
      v ∈ {v | v ∈ x₂ :: (l ++ m)} := fun v hv => by
    obtain ⟨hv, hvx, hvk⟩ := hQ.mem_interior_iff.mp hv
    exact (List.mem_cons.mp (hqsub v ((List.mem_append.mp hv).resolve_right
      (hvk ∘ List.mem_singleton.mp)))).resolve_left hvx
  have heven := even_pathLength_of_witness h.inF7.isBerge hxk hjW
    (fun hadj => absurd (hk.2 ⟨hj, hadj.symm⟩) (by omega))
    (hP.not_adj_of_gap hj _ (by omega) (by omega)) hQ hQW
  obtain ⟨_, -, hc, -⟩ := exists_middle_vertex_of_even_antipath h.inF7.toInF5
    (IsPathList.connectedSet_setOf_mem (hP.drop (by omega : k + 1 < P.length))) hQ hQW
    heven (h.hub_vertexComplete_left x₁ L.first_mem) hzW (h.hub_not_adj _ hkP)
    (fun v hv hadj => by
      obtain ⟨i, hi, hki, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hv
      exact absurd (hk.2 ⟨hi, hadj⟩) (by omega))
    (fun v hv => h.hub_not_adj v (List.mem_of_mem_drop hv))
    ⟨_, mem_drop_iff_exists_le_getElem.mpr ⟨k + 1, by omega, le_rfl, rfl⟩,
      hP.adj_succ (by omega)⟩
    fun v hv => ⟨_, mem_drop_iff_exists_le_getElem.mpr ⟨j, hj, by omega, rfl⟩, (hjW v hv).symm⟩
  have hlen := congrArg List.length hc
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] at hlen ht
  obtain rfl : t = 1 := by omega
  exact hmiss.2

/-- There is no optimal counterexample to statement 17.5. Let `p_k` be the last neighbour of `x₁`.
Then `x₂` and `p_k` are not complete to the set of the vertices of the antipath after `x₂`, but `z`
and `x₁` are. By statement 17.3 some vertex of this set has no neighbour in `{p_k, …, pₙ}`. But the
vertices of `X` in this set have a `W`-complete neighbour there, and those of `Y` have the neighbour
`pₙ`. -/
private theorem false (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) : False := by
  obtain ⟨x₁, x₂, y, l, m, r, L⟩ := h.exists_isAntipathLayout
  have hP := h.isPathFrom.isPathList
  obtain ⟨k', hk', hk0', hxk'⟩ := h.exists_second_adj_first L
  obtain ⟨k, hkmax⟩ := exists_isGreatest_positions (p := (G.Adj x₁ ·))
    ⟨_, List.getElem_mem hk', hxk'⟩
  obtain ⟨hk, hxk⟩ := hkmax.1
  have hk0 : 0 < k := hk0'.trans_le (hkmax.2 ⟨hk', hxk'⟩)
  obtain ⟨i, hi, hki, hc, hjW⟩ := h.exists_completeEdge_after L hk hxk
  have hik : k ≠ i := by
    rintro rfl
    exact hk0.ne' (h.eq_zero_of_first_adj L hk hc hxk)
  have hx₂k := h.not_adj_second L hk0 (by omega) hi hkmax hjW
  have hmem : ∀ (t : ℕ) (ht : t < P.length), k ≤ t → P[t] ∈ P.drop k := fun t ht hkt =>
    mem_drop_iff_exists_le_getElem.mpr ⟨t, ht, hkt, rfl⟩
  have hn : pₙ ∈ P.drop k := h.isPathFrom.getElem_last ▸ hmem _ (by omega) (by omega)
  have hTX : ∀ v ∈ l, v ∈ X := fun v hv => (L.mem_left_iff v).mpr (by simp [hv])
  have hx₂ : ¬ VertexComplete G x₂ {v | v ∈ l ++ (m ++ y :: r)} := fun hc' => by
    have h2 : 2 < (x₁ :: x₂ :: (l ++ (m ++ y :: r))).length := by simp
    refine (L.isAntipathList.isPathList.adj_succ (i := 1) h2).2 (hc' _ ?_)
    exact List.getElem_mem (l := l ++ (m ++ y :: r)) (n := 0) (by simp)
  obtain ⟨v, hv, hvA⟩ := exists_vertex_anticomplete_of_attached h.inF7
    (hP.drop hk).connectedSet_setOf_mem
    (Y := {v | v ∈ l ++ (m ++ y :: r)}) (IsPathList.connectedSet_setOf_mem
      (L.isAntipathList.isPathList.drop (k := 2) (by simp)))
    (h.hub_vertexComplete_left x₂ L.second_mem).symm (h.hub_vertexComplete_left x₁ L.first_mem)
    (fun hadj => L.first_not_adj hadj.symm)
    ⟨_, hmem _ hi (by omega), (hjW x₂ List.mem_cons_self).symm⟩
    (fun hz => h.hub_notMem (List.mem_of_mem_drop hz))
    (fun v hv => h.hub_not_adj v (List.mem_of_mem_drop hv)) (hmem k hk le_rfl) hxk
    (fun v hv hadj => by
      obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hv
      exact getElem_congr_idx (le_antisymm (hkmax.2 ⟨ht, hadj⟩) hkt))
    (fun hadj => hx₂k hadj.symm)
    (fun v hv => h.hub_vertexComplete v
      ((List.mem_append.mp hv).imp (hTX v) (L.mem_right_iff v).mpr))
    (fun v hv => L.first_adj hv) hx₂ fun hc' => by
      have := (h.vertexComplete_right_getElem_iff hk).mp fun v hv =>
        hc' v (List.mem_append_right _ ((L.mem_right_iff v).mp hv))
      omega
  rcases List.mem_append.mp hv with hv | hv
  · exact hvA _ (hmem _ hi (by omega))
      (hjW v (List.mem_cons_of_mem _ (List.mem_append_left _ hv))).symm
  · exact hvA pₙ hn (h.vertexComplete_last v ((L.mem_right_iff v).mpr hv)).symm

end OptimalEvenEdgePath

/-- Let `G` be in `F₇`, and let `X` and `Y` be anticonnected sets with `X ∪ Y` anticonnected. Let
`P` be a path of odd length at least three from `p₁` to `pₙ` such that `p₁` is `X`-complete and `pₙ`
is the only `Y`-complete vertex of `P`. Let `z` be an `X ∪ Y`-complete vertex without neighbours on
`P`. Then `P` has an odd number of `X`-complete edges. This is statement 17.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem IsMixedEndsPath.odd_ncard_completeEdges (h : IsMixedEndsPath G z X Y P p₁ pₙ)
    (hG : InF7 G) (hodd : Odd (pathLength P)) (hX : AnticonnectedSet G X)
    (hXY : AnticonnectedSet G (X ∪ Y)) : Odd (listCompleteEdges G X P).ncard := by
  by_contra heven
  obtain ⟨X', Y', P', p₁', pₙ', h'⟩ := IsEvenEdgePath.exists_optimal
    { h with
      odd_pathLength := hodd
      left_anticonnected := hX
      union_anticonnected := hXY
      even_ncard := Nat.not_odd_iff_even.mp heven } hG
  exact h'.false

end PaperLib.PerfectGraph
