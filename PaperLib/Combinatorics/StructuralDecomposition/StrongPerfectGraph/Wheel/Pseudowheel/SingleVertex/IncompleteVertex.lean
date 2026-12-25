/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Uncovered
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.OddCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Penultimate
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Shortcut
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.CompleteVertex
import Mathlib.Tactic.TypeStar

/-!
# Every vertex has a covering subpath

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, where `P = p₁-⋯-pₙ`, and let `v` be a
vertex outside it that is not `Y`-complete. This file shows that the neighbours of `v` on `P` have a
covering subpath. Suppose they do not. Then `v` is not `X`-complete. Positions on `P` are counted
from zero, so the position of `pₙ` is even. Let `a` and `b` be the positions of the first and the
last neighbour of `v`, and let `i` and `j` be the positions of the first and the last `Y`-complete
vertex besides `p₁`.

If `a < i` and `j < b`, there are three paths. Let `Q` be the path from `v` to a `Y`-complete vertex
`q` between the positions `i` and `j`.

* The path `p₁-⋯-pₐ-Q` has `Y`-complete ends and no other complete vertices. If it is odd, then
  it has length three and every complete vertex is adjacent to an internal vertex. For `pₙ` this can
  only be `v`.
* The path `p₁-⋯-pₐ-v-p_b-⋯-pₙ` has `X`-complete ends and no other complete vertices. If it is odd,
  then it has length three and the same argument applies to the `Y`-complete vertices of `P`.
* The path `q-Q-v-p_b-⋯-pₙ` has only one `Y`-complete vertex, the first one, and only one
  `X`-complete vertex, the last one.

If `v` is not adjacent to `p₁`, then `a < i` and `j < b` hold by optimality. The third path is odd,
since `p₁` has no neighbour on it. So one of the first two is odd, and both cases are impossible.

If `v` is adjacent to `p₁`, then `v` is not adjacent to `pₙ`, by counting `Y`-complete edges at the
end of `P`. Again `j < b`. Now the first two paths are even, so the third one is even as well. An
even path of this type has length two, so `v` is adjacent to `pₙ`, a contradiction.

## Main results

* `OptimalPseudowheel.hasCoveringSubpath_singleton`: every vertex outside an optimal pseudowheel
  that is not `Y`-complete has a covering subpath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
  {i j a b : ℕ}

namespace IsUncoveredVertex

/-! ### The three paths -/

/-- If `v` is not `X`-complete, then no vertex of `Q` is `X`-complete. -/
private theorem not_vertexComplete_left_of_mem (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hQ : IsPathToComplete G Y P i j Q v q) {u : V} (hu : u ∈ Q) : ¬ VertexComplete G u X := by
  have hn := h.succ_lt_length
  by_cases huv : u = v
  · exact huv ▸ h.not_vertexComplete_left
  · obtain ⟨t, ht, h1, h2, rfl⟩ := hQ.exists_getElem u hu huv
    exact (h.vertexComplete_left_getElem_iff ht).not.mpr (by omega)

/-- Suppose the first neighbour of `v` on `P` is at position `a < i`. If the path `p₁-⋯-pₐ-Q` is
odd, then it has length three and `v` is adjacent to `pₙ`. -/
private theorem adj_last_of_odd (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (ha : IsLeast (positions P (G.Adj v)) a) (hai : a < i) (hQ : IsPathToComplete G Y P i j Q v q)
    (hodd : Odd (a + 1 + pathLength Q)) : a + pathLength Q = 2 ∧ G.Adj v pₙ := by
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hpos := hQ.isPathFrom.one_le_pathLength_of_ends_ne (h.ne_of_isPathToComplete hQ)
  obtain ⟨hpath, hlen, hint⟩ := h.isPathFrom_take_append_of_isPathToComplete ha hai hQ
  obtain ⟨h3, hadj⟩ := length_three_of_odd_path_of_complete_pair h.inF7.toInF5
    h.right_anticonnected h.left_anticonnected h.isCompleteBetween.symm hpath (hlen ▸ hodd)
    (by omega) h.vertexComplete_first
    ((hQ.vertexComplete_iff q hQ.isPathFrom.ends_mem.2).mpr rfl) fun u hu => by
      refine ⟨(hint u hu).1, ?_⟩
      rcases (hint u hu).2 with ⟨t, ht, ht0, hta, rfl⟩ | ⟨hu, -⟩
      · exact (h.vertexComplete_left_getElem_iff ht).not.mpr (by omega)
      · exact h.not_vertexComplete_left_of_mem hQ hu
  refine ⟨by omega, ?_⟩
  -- The only neighbour of `pₙ` on `P` is not on this path.
  obtain ⟨w, hw, hnw⟩ := hadj pₙ (Or.inr h.vertexComplete_left_last)
  rcases (hint w hw).2 with ⟨t, ht, -, hta, rfl⟩ | ⟨hw, -⟩
  · rw [h.isPathFrom.adj_last_iff ht] at hnw
    omega
  · by_cases hwv : w = v
    · exact hwv ▸ hnw.symm
    · obtain ⟨t, ht, -, h2, rfl⟩ := hQ.exists_getElem w hw hwv
      rw [h.isPathFrom.adj_last_iff ht] at hnw
      omega

/-- If `b > j`, then no vertex of `v-p_b-⋯-pₙ` is `Y`-complete, and only `pₙ` is `X`-complete. -/
private theorem vertexComplete_iff_of_mem_cons_drop (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hjb : j < b) {u : V} (hu : u ∈ v :: P.drop b) :
    ¬ VertexComplete G u Y ∧ (VertexComplete G u X ↔ u = pₙ) := by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨h.not_vertexComplete, iff_of_false h.not_vertexComplete_left
      fun he => h.vertex_notMem_path (he ▸ h.last_mem)⟩
  · refine ⟨fun hY => ?_, h.vertexComplete_left_iff_of_mem_drop (Nat.zero_lt_of_lt hjb) hu⟩
    obtain ⟨t, ht, hbt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hu
    have := h.eq_zero_or_mem t ⟨ht, hY⟩
    omega

/-- Suppose the first and the last neighbour of `v` on `P` are at positions `a < i` and `b > j`. If
the path `p₁-⋯-pₐ-v-p_b-⋯-pₙ` is odd, then it has length three, and `v` is adjacent to every
`Y`-complete vertex of `P` that has no neighbour on `p₁-⋯-pₐ` and `p_b-⋯-pₙ`. -/
private theorem adj_of_odd (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (ha : IsLeast (positions P (G.Adj v)) a) (hai : a < i)
    (hb : IsGreatest (positions P (G.Adj v)) b) (hjb : j < b)
    (hodd : Odd (a + 1 + (P.length - b))) :
    a + P.length = b + 2 ∧ ∀ (r : ℕ) (hr : r < P.length), a + 1 < r → r + 1 < b →
      VertexComplete G P[r] Y → G.Adj v P[r] := by
  have hP := h.isPathFrom
  have hij := h.add_three_le
  have hbl := lt_length_of_mem_positions hb.1
  have hS : IsPathFrom G (v :: P.drop b) v pₙ := hP.append_drop_of_isGreatest
    h.vertex_notMem_path hb (isPathFrom_singleton G v) fun _ hu => Or.inl (List.mem_singleton.mp hu)
  have hpath := hP.take_append_of_isLeast h.vertex_notMem_path ha hS fun u hu =>
    (List.mem_cons.mp hu).imp_right fun hu => by
      obtain ⟨t, ht, hbt, he⟩ := mem_drop_iff_exists_le_getElem.mp hu
      exact ⟨t, ht, by omega, he⟩
  have hlen : pathLength (P.take (a + 1) ++ v :: P.drop b) = a + 1 + (P.length - b) := by
    rw [pathLength_take_append (lt_length_of_mem_positions ha.1) (List.cons_ne_nil _ _), pathLength,
      List.length_cons, List.length_drop, Nat.add_sub_cancel]
  obtain ⟨h3, hadj⟩ := length_three_of_odd_path_of_complete_pair h.inF7.toInF5
    h.left_anticonnected h.right_anticonnected h.isCompleteBetween hpath (hlen ▸ hodd)
    (by omega) h.vertexComplete_left_first h.vertexComplete_left_last fun u hu => by
      rcases hP.mem_interior_take_append hpath hu with ⟨t, ht, ht0, hta, rfl⟩ | ⟨hu, hne⟩
      · refine ⟨(h.vertexComplete_left_getElem_iff ht).not.mpr (by omega), fun hY => ?_⟩
        have := h.eq_zero_or_mem t ⟨ht, hY⟩
        omega
      · obtain ⟨hY, hX⟩ := h.vertexComplete_iff_of_mem_cons_drop hjb hu
        exact ⟨hX.not.mpr hne, hY⟩
  refine ⟨by omega, fun r hr har hrb hrY => ?_⟩
  obtain ⟨w, hw, hrw⟩ := hadj P[r] (Or.inr hrY)
  rcases hP.mem_interior_take_append hpath hw with ⟨t, ht, -, hta, rfl⟩ | ⟨hw, -⟩
  · exact absurd hrw (hP.isPathList.not_adj_of_gap hr ht (by omega) (by omega))
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hrw.symm
    · obtain ⟨t, ht, hbt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
      exact absurd hrw (hP.isPathList.not_adj_of_gap hr ht (by omega) (by omega))

/-- Suppose the last neighbour of `v` on `P` is at position `b > j`. Then `q-Q-v-p_b-⋯-pₙ` is a
path. Its only `Y`-complete vertex is `q`, and its only `X`-complete vertex is `pₙ`. Each of its
vertices is `v` or a vertex of `P` after position `i`. -/
private theorem isPathFrom_reverse_append (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hb : IsGreatest (positions P (G.Adj v)) b) (hjb : j < b)
    (hQ : IsPathToComplete G Y P i j Q v q) :
    IsPathFrom G (Q.reverse ++ P.drop b) q pₙ ∧
      pathLength (Q.reverse ++ P.drop b) = pathLength Q + (P.length - b) ∧
      ∀ u ∈ Q.reverse ++ P.drop b, (VertexComplete G u Y ↔ u = q) ∧
        (VertexComplete G u X ↔ u = pₙ) ∧
        (u = v ∨ ∃ (t : ℕ) (ht : t < P.length), i < t ∧ P[t] = u) := by
  have hij := h.add_three_le
  have hqY := (hQ.vertexComplete_iff q hQ.isPathFrom.ends_mem.2).mpr rfl
  refine ⟨h.isPathFrom.append_drop_of_isGreatest h.vertex_notMem_path hb
    hQ.isPathFrom.reverse fun u hu => or_iff_not_imp_left.mpr fun huv => ?_, ?_,
    fun u hu => ?_⟩
  · obtain ⟨t, ht, -, htj, he⟩ := hQ.exists_getElem u (List.mem_reverse.mp hu) huv
    exact ⟨t, ht, by omega, he⟩
  · have := hQ.isPathFrom.isPathList.length_pos
    have := lt_length_of_mem_positions hb.1
    simp only [pathLength, List.length_append, List.length_reverse, List.length_drop]
    omega
  · rcases List.mem_append.mp hu with hu | hu
    · rw [List.mem_reverse] at hu
      have huX := h.not_vertexComplete_left_of_mem hQ hu
      refine ⟨hQ.vertexComplete_iff u hu, iff_of_false huX
        fun he => huX (he ▸ h.vertexComplete_left_last), or_iff_not_imp_left.mpr fun huv => ?_⟩
      obtain ⟨t, ht, hit, -, he⟩ := hQ.exists_getElem u hu huv
      exact ⟨t, ht, hit, he⟩
    · obtain ⟨huY, hX⟩ := h.vertexComplete_iff_of_mem_cons_drop hjb (List.mem_cons_of_mem v hu)
      obtain ⟨t, ht, hbt, he⟩ := mem_drop_iff_exists_le_getElem.mp hu
      exact ⟨iff_of_false huY fun he => huY (he ▸ hqY), hX, Or.inr ⟨t, ht, by omega, he⟩⟩

/-! ### The first and the last neighbour -/

/-- The vertex `v` has a first neighbour on `P`, at a position `a`, and a last neighbour, at a
position `b`, and some `Y`-complete vertex is strictly between them. -/
private theorem exists_first_last (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) :
    ∃ a b s : ℕ, IsLeast (positions P (G.Adj v)) a ∧ IsGreatest (positions P (G.Adj v)) b ∧
      s ∈ positions P (VertexComplete G · Y) ∧ a < s ∧ s < b := by
  obtain ⟨m, hm, s, hs, hms, hcase⟩ := h.exists_adj
  obtain ⟨k, hk, hsk⟩ := hcase.resolve_right fun hX => h.not_vertexComplete_left hX.1
  have hex : ∃ x ∈ P, G.Adj v x := ⟨_, List.getElem_mem hk.fst, hk.snd⟩
  obtain ⟨a, ha⟩ := exists_isLeast_positions hex
  obtain ⟨b, hb⟩ := exists_isGreatest_positions hex
  exact ⟨a, b, s, ha, hb, hs, (ha.2 hm).trans_lt hms, hsk.trans_le (hb.2 hk)⟩

/-- Let `a` and `b` be the positions of the first and the last neighbour of `v`. If the path
`p₁-⋯-pₐ-v-p_b-⋯-pₙ` has at least five vertices, then `a < i` and `j < b`. -/
private theorem lt_and_lt (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (ha : IsLeast (positions P (G.Adj v)) a) (hb : IsGreatest (positions P (G.Adj v)) b) {s : ℕ}
    (hs : s ∈ positions P (VertexComplete G · Y)) (has : a < s) (hsb : s < b)
    (h5 : b + 3 ≤ a + P.length) : a < i ∧ j < b := by
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  have key := fun {t : ℕ} (ht : t < P.length) => h.lt_and_lt_of_shortcut (t := t)
    (isAttachingSet_singleton h.vertex_notMem_left h.vertex_notMem_right h.vertex_notMem_path
      h.not_vertexComplete) (isPathFrom_singleton G v) (fun _ => List.mem_singleton.mp)
    (fun u hu => List.mem_singleton.mp hu ▸ h.not_vertexComplete_left) hb.1.fst
    (fun u hu t ht hta => by
      rw [List.mem_singleton.mp hu, getElem_iff_eq_of_isLeast ha ht hta, and_iff_right rfl])
    (fun u hu t ht hbt => by
      rw [List.mem_singleton.mp hu, getElem_iff_eq_of_isGreatest hb ht hbt, and_iff_right rfl])
    (by rw [List.length_singleton]; omega) hs.fst has hsb hs.snd ht
  exact ⟨(key (by omega) h.vertexComplete_left (by omega)).1,
    (key (by omega) h.vertexComplete_right (by omega)).2⟩

/-- The vertex `v` is adjacent to `p₁`. -/
private theorem adj_first (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) : G.Adj v p₁ := by
  by_contra hv1
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  obtain ⟨a, b, s, ha, hb, hs, has, hsb⟩ := h.exists_first_last
  have hbl := lt_length_of_mem_positions hb.1
  have ha0 : a ≠ 0 := fun he => hv1 (h.isPathFrom.zero_mem_positions_iff.mp (he ▸ ha.1))
  obtain ⟨hai, hjb⟩ : a < i ∧ j < b := by
    by_cases h5 : b + 3 ≤ a + P.length
    · exact h.lt_and_lt ha hb hs has hsb h5
    · omega
  obtain ⟨Q, q, hQ⟩ := h.exists_isPathToComplete
  have hvq := h.ne_of_isPathToComplete hQ
  have hqQ := hQ.isPathFrom.ends_mem.2
  have hqY := (hQ.vertexComplete_iff q hqQ).mpr rfl
  have hpos := hQ.isPathFrom.one_le_pathLength_of_ends_ne hvq
  -- The path from `q` through `v` to `pₙ` is odd, since `p₁` has no neighbour on it.
  obtain ⟨hR, hRlen, hRmem⟩ := h.isPathFrom_reverse_append hb hjb hQ
  have hRodd := h.odd_pathLength h.inF7.isBerge hR.reverse
    (fun he => h.not_vertexComplete_last (he ▸ hqY))
    (fun u hu => (hRmem u (List.mem_reverse.mp hu)).2.1)
    (fun u hu => (hRmem u (List.mem_reverse.mp hu)).1) fun u hu => by
      rcases (hRmem u (List.mem_reverse.mp hu)).2.2 with rfl | ⟨t, ht, hit, rfl⟩
      · exact fun hadj => hv1 hadj.symm
      · rw [h.isPathFrom.adj_first_iff ht]
        omega
  have heven := h.even_pathLength h.inF7.toInF5
  rw [pathLength_reverse, hRlen, Nat.odd_iff] at hRodd
  rw [pathLength, Nat.even_iff] at heven
  by_cases hA : Odd (a + 1 + pathLength Q)
  · obtain ⟨h2, hvn⟩ := h.adj_last_of_odd ha hai hQ hA
    have := hb.2 (h.isPathFrom.last_mem_positions_iff.mpr hvn)
    omega
  · rw [Nat.odd_iff] at hA
    obtain ⟨h2, hadj⟩ := h.adj_of_odd ha hai hb hjb (by rw [Nat.odd_iff]; omega)
    -- Now `v` is adjacent to `q`, so `Q` is a single edge.
    obtain ⟨r, hr, h1, h2', rfl⟩ := hQ.exists_getElem q hqQ hvq.symm
    have := hQ.isPathFrom.adj_ends_iff.mp (hadj r hr (by omega) (by omega) hqY)
    omega

/-! ### A vertex adjacent to the first vertex of the path -/

/-- The vertex `v` is not adjacent to `pₙ`. -/
private theorem not_adj_last (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) : ¬ G.Adj v pₙ := by
  intro hvn
  have hv1 := h.adj_first
  have hP := h.isPathFrom
  have hn := h.succ_lt_length
  have hi2 := h.two_le
  have heven := h.even_pathLength h.inF7.toInF5
  have hjodd := h.odd_right
  obtain ⟨r, hr, hir, hrj, hrodd, hrY⟩ := h.exists_odd_between
  rw [Nat.odd_iff] at hrodd hjodd
  rw [pathLength, Nat.even_iff] at heven
  have hS := hP.drop hr
  have hSlen : pathLength (P.drop r) = P.length - 1 - r := by
    rw [pathLength, List.length_drop, Nat.sub_right_comm]
  have hmem : ∀ u ∈ P.drop r, ∃ (t : ℕ) (ht : t < P.length), r ≤ t ∧ P[t] = u := fun u =>
    mem_drop_iff_exists_le_getElem.mp
  have hXv := h.left_anticonnected.union_singleton h.not_vertexComplete_left
  obtain ⟨y, hyY, hvy⟩ := not_vertexComplete_iff.mp h.not_vertexComplete
  -- The path from position `r` to `pₙ` has an odd number of `Y`-complete edges.
  have hodd := IsMixedEndsPath.odd_ncard_completeEdges (z := p₁) (Y := X ∪ {v})
    { isPathFrom := hS
      one_lt_pathLength := by rw [hSlen]; omega
      right_anticonnected := hXv
      vertexComplete_first := hrY
      vertexComplete_right_iff := fun u hu => by
        obtain ⟨t, ht, hrt, rfl⟩ := hmem u hu
        rw [vertexComplete_union_singleton, h.vertexComplete_left_getElem_iff,
          h.isPathFrom.getElem_eq_last_iff]
        refine ⟨fun hX => by omega, fun he => ⟨Or.inr he, ?_⟩⟩
        subst he
        rw [h.isPathFrom.getElem_last]
        exact hvn.symm
      hub_vertexComplete := vertexComplete_union.mpr ⟨h.vertexComplete_first,
        vertexComplete_union_singleton.mpr ⟨h.vertexComplete_left_first, hv1.symm⟩⟩
      hub_not_adj := fun u hu => by
        obtain ⟨t, ht, hrt, rfl⟩ := hmem u hu
        rw [h.isPathFrom.adj_first_iff ht]
        omega }
    h.inF7 (by rw [hSlen, Nat.odd_iff]; omega) h.right_anticonnected
    (h.right_anticonnected.union hXv (Or.inr ⟨y, hyY, v, Or.inr rfl,
      fun he => h.vertex_notMem_right (he ▸ hyY), fun hadj => hvy hadj.symm⟩))
  -- All of them are between the positions `r` and `j`, so their number is even.
  have hslice := hP.isPathList.isPathFrom_slice hrj.le (by omega)
  have hedges : listCompleteEdges G Y (P.drop r) =
      listCompleteEdges G Y ((P.drop r).take (j - r + 1)) := by
    refine listCompleteEdges_congr fun u huY => ⟨fun hu => ?_, List.mem_of_mem_take⟩
    obtain ⟨t, ht, hrt, rfl⟩ := hmem u hu
    have := h.eq_zero_or_mem t ⟨ht, huY⟩
    exact (mem_slice_iff P hrj.le (by omega)).mpr ⟨t, ht, hrt, by omega, rfl⟩
  refine Nat.not_even_iff_odd.mpr hodd (hedges ▸ even_ncard_listCompleteEdges_of_even
    h.inF7.isBerge h.right_anticonnected hslice ?_ hrY h.vertexComplete_right)
  rw [pathLength, length_slice P hrj.le (by omega), Nat.even_iff]
  omega

/-- If `v` is adjacent to a `Y`-complete vertex of `P` at a position `r` with `2 ≤ r`, before the
last two vertices, then it is not adjacent to the vertex before `pₙ`. -/
private theorem not_adj_penultimate_of_adj (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) {r : ℕ}
    (hr : r + 2 < P.length) (h2 : 2 ≤ r) (hrY : VertexComplete G P[r] Y) (hvr : G.Adj v P[r]) :
    P.length - 2 ∉ positions P (G.Adj v) := by
  have hP := h.isPathFrom
  have hr' : r < P.length := by omega
  have hS := hP.drop hr'
  have hmem : ∀ u ∈ P.drop r, ∃ (t : ℕ) (ht : t < P.length), r ≤ t ∧ P[t] = u := fun u =>
    mem_drop_iff_exists_le_getElem.mp
  have hc : IsMixedEndsPath G p₁ (Y ∪ {v}) X (P.drop r) P[r] pₙ :=
    { isPathFrom := hS
      one_lt_pathLength := by rw [pathLength, List.length_drop]; omega
      right_anticonnected := h.left_anticonnected
      vertexComplete_first := vertexComplete_union_singleton.mpr ⟨hrY, hvr.symm⟩
      vertexComplete_right_iff := fun u hu => by
        obtain ⟨t, ht, hrt, rfl⟩ := hmem u hu
        rw [h.vertexComplete_left_getElem_iff, h.isPathFrom.getElem_eq_last_iff]
        omega
      hub_vertexComplete := vertexComplete_union.mpr ⟨vertexComplete_union_singleton.mpr
        ⟨h.vertexComplete_first, h.adj_first.symm⟩, h.vertexComplete_left_first⟩
      hub_not_adj := fun u hu => by
        obtain ⟨t, ht, hrt, rfl⟩ := hmem u hu
        rw [h.isPathFrom.adj_first_iff ht]
        omega }
  have key := hc.not_adj_penultimate h.inF7 (A := X ∪ {v})
    (h.left_anticonnected.union_singleton h.not_vertexComplete_left)
    Set.subset_union_left (Set.union_subset Set.subset_union_right
      ((Set.singleton_subset_iff.mpr (Or.inr rfl)).trans Set.subset_union_left)) (Or.inr rfl)
    (Or.inr rfl) (fun hadj => h.not_adj_last hadj.symm)
    fun u hu hpu => hu.resolve_left fun hu => hpu (h.vertexComplete_left_last u hu)
  refine fun ⟨_, hadj⟩ => key ?_
  simpa only [List.getElem_drop, List.length_drop,
    show r + (P.length - r - 2) = P.length - 2 by omega] using hadj.symm

/-- If the vertex before `pₙ` is `Y`-complete, then it is not adjacent to `v`. -/
private theorem not_adj_penultimate (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hY : P.length - 2 ∈ positions P (VertexComplete G · Y)) :
    P.length - 2 ∉ positions P (G.Adj v) := by
  obtain ⟨hn, hY⟩ := hY
  rintro ⟨_, hadj⟩
  have hP := h.isPathFrom
  have hj := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  have heven := h.even_pathLength h.inF7.toInF5
  have hlen : pathLength (P.take (P.length - 2 + 1)) = P.length - 2 := by
    rw [pathLength, List.length_take_of_le hn, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [pathLength, Nat.even_iff] at heven
  -- Without its last vertex `P` is an odd path, so another internal vertex is complete to
  -- `Y ∪ {v}`.
  have hpath := hP.take_succ hn
  obtain ⟨w, hw, hwY⟩ := exists_vertexComplete_interior_of_odd_path h.inF7.toInF5 hpath
    (by rw [hlen, Nat.odd_iff]; omega) (by omega)
    (h.right_anticonnected.union_singleton h.not_vertexComplete)
    (vertexComplete_union_singleton.mpr ⟨h.vertexComplete_first, h.adj_first.symm⟩)
    (vertexComplete_union_singleton.mpr ⟨hY, hadj.symm⟩)
  obtain ⟨hw, hne₁, hne⟩ := hpath.mem_interior_iff.mp hw
  obtain ⟨t, ht, htn, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hw
  rw [vertexComplete_union_singleton] at hwY
  rw [ne_eq, h.isPathFrom.getElem_eq_first_iff] at hne₁
  rw [ne_eq, hP.nodup.getElem_inj_iff] at hne
  have := h.eq_zero_or_of_vertexComplete ht hwY.1
  exact h.not_adj_penultimate_of_adj (by omega) (by omega) hwY.1 hwY.2.symm ⟨hn, hadj⟩

/-- There is no vertex without a covering subpath. -/
theorem false (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) : False := by
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  have hjodd := h.odd_right
  have heven := h.even_pathLength h.inF7.toInF5
  have hvn := h.not_adj_last
  rw [pathLength, Nat.even_iff] at heven
  rw [Nat.odd_iff] at hjodd
  obtain ⟨a, b, s, ha, hb, hs, has, hsb⟩ := h.exists_first_last
  have hbl := lt_length_of_mem_positions hb.1
  obtain rfl : a = 0 := Nat.le_zero.mp (ha.2 (h.isPathFrom.zero_mem_positions_iff.mpr h.adj_first))
  have hbn : b ≠ P.length - 1 := fun he =>
    hvn (h.isPathFrom.last_mem_positions_iff.mp (he ▸ hb.1))
  have hjb : j < b := by
    by_cases h5 : b + 3 ≤ P.length
    · exact (h.lt_and_lt ha hb hs has hsb (by omega)).2
    · by_contra hlt
      obtain rfl : b = P.length - 2 := by omega
      obtain rfl : j = P.length - 2 := by omega
      exact h.not_adj_penultimate ⟨hbl, h.vertexComplete_right⟩ hb.1
  obtain ⟨Q, q, hQ⟩ := h.exists_isPathToComplete
  have hQodd : ¬ Odd (0 + 1 + pathLength Q) := fun hodd =>
    hvn (h.adj_last_of_odd ha (by omega) hQ hodd).2
  have hbeven : ¬ Odd (0 + 1 + (P.length - b)) := fun hodd => by
    obtain ⟨h2, hadj⟩ := h.adj_of_odd ha (by omega) hb hjb hodd
    obtain rfl : b = P.length - 2 := by omega
    exact h.not_adj_penultimate_of_adj (by omega) (by omega) h.vertexComplete_right
      (hadj j (by omega) (by omega) (by omega) h.vertexComplete_right) hb.1
  -- So the path from `q` through `v` to `pₙ` is even, and it has length two.
  obtain ⟨hR, hRlen, hRmem⟩ := h.isPathFrom_reverse_append hb hjb hQ
  have hpos := hQ.isPathFrom.one_le_pathLength_of_ends_ne (h.ne_of_isPathToComplete hQ)
  rw [Nat.odd_iff] at hQodd hbeven
  have := (length_two_and_antipaths_of_even_path h.inF7.toInF5 h.right_anticonnected
    h.left_anticonnected h.isCompleteBetween.symm hR (by rw [hRlen, Nat.even_iff]; omega) (by omega)
    (fun u hu => (hRmem u hu).1) fun u hu => (hRmem u hu).2.1).1
  omega

end IsUncoveredVertex

/-- Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, and let `v` be a vertex outside it
that is not `Y`-complete. Then `v` has a covering subpath. This is statement 18.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem OptimalPseudowheel.hasCoveringSubpath_singleton (h : OptimalPseudowheel G X Y P p₁ pₙ)
    (hG : InF7 G) (hvX : v ∉ X) (hvY : v ∉ Y) (hvP : v ∉ P) (hv : ¬ VertexComplete G v Y) :
    HasCoveringSubpath G X Y P {v} := by
  by_contra hno
  obtain ⟨i, j, hr⟩ := h.exists_isCompleteRange hG
  exact IsUncoveredVertex.false (v := v)
    { h, hr with
      inF7 := hG
      vertex_notMem_left := hvX
      vertex_notMem_right := hvY
      vertex_notMem_path := hvP
      not_vertexComplete := hv
      not_hasCoveringSubpath := hno }

end PaperLib.PerfectGraph
