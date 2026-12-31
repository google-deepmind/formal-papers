/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.AntipathLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.ConsecutiveNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.MissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Optimal
import Mathlib.Tactic.TypeStar

/-!
# Complete edges before a neighbour of the first vertex

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5, with the antipath
`x₁-⋯-xₛ-y₁-⋯-yₜ`, and let `W` be the set of the vertices of the antipath strictly between `x₁` and
the first vertex `y` not adjacent to `p₁`. Let `p_d` be a neighbour of `x₁` on the path. Then the
path from `p₁` to `p_d` has an even number of `W`-complete edges.

It is enough to look at two consecutive neighbours of `x₁`. If there is an odd number of
`W`-complete edges between them, then the second vertex of the path is `W`-complete, and all
`W`-complete vertices are at positions `0`, `1` and `3`. Then `y = y₁`, and the vertices complete to
`X \ {xₛ}` lead to two even antipaths whose lengths differ by one.

## Main results

* `OptimalEvenEdgePath.exists_completeEdge_after`: a `W`-complete edge after a neighbour of `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}
  {x₁ x₂ y : V} {l m r : List V}

namespace OptimalEvenEdgePath

/-- Let `B ⊆ X` be anticonnected, and let `y` be `B`-complete. Then some vertex of the path other
than `p₁` is `B`-complete. Let `p_d` be the first neighbour of `y` on the path. The path
`p₁-⋯-p_d-y-z` is even by statement 13.6, since only its ends are complete to the set of the
vertices of the antipath before `y`. So `p₁-⋯-p_d-y` is odd, with `B`-complete ends, and `z` has no
neighbour in its interior. -/
private theorem exists_pos_vertexComplete (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {B : Set V} (hB : AnticonnectedSet G B)
    (hBX : B ⊆ X) (hyB : VertexComplete G y B) :
    ∃ (k : ℕ) (hk : k < P.length), 0 < k ∧ VertexComplete G P[k] B := by
  obtain ⟨d, hd, hd2, hR⟩ := h.exists_path_to_missed L
  have hzy := h.hub_vertexComplete_right y L.missed_mem
  have hRP : ∀ v ∈ P.take (d + 1) ++ [y], v ≠ y → v ∈ P := fun v hv hne =>
    List.mem_of_mem_take ((List.mem_append.mp hv).resolve_right (hne ∘ List.mem_singleton.mp))
  have hQ : IsPathFrom G (P.take (d + 1) ++ [y] ++ [z]) p₁ z :=
    hR.concat hzy (fun hz => h.hub_notMem (hRP z hz hzy.ne))
      fun v hv hne => h.hub_not_adj v (hRP v hv hne)
  have hRlen : pathLength (P.take (d + 1) ++ [y]) = d + 1 := by
    simp only [pathLength, List.length_append, List.length_take, List.length_singleton]
    omega
  have hQlen : pathLength (P.take (d + 1) ++ [y] ++ [z]) = d + 2 := by
    simp only [pathLength, List.length_append, List.length_take, List.length_singleton]
    omega
  have hRodd : Odd (d + 1) := by
    by_contra heven
    rw [Nat.not_odd_iff_even, Nat.even_iff] at heven
    obtain ⟨v, hv, hc⟩ := exists_vertexComplete_interior_of_odd_path h.inF7.toInF5 hQ
      (by rw [hQlen, Nat.odd_iff]; omega) (by omega) L.anticonnected_before
      (h.first_vertexComplete_before L) (h.hub_vertexComplete.mono L.before_subset)
    obtain ⟨hv, hv₁, hvz⟩ := hQ.mem_interior_iff.mp hv
    have hv := (List.mem_append.mp hv).resolve_right (hvz ∘ List.mem_singleton.mp)
    by_cases hvy : v = y
    · exact L.missed_not_vertexComplete (hvy ▸ hc)
    · exact hv₁ ((h.vertexComplete_left_iff (hRP v hv hvy)).mp
        fun x hx => hc x (L.mem_before_iff.mpr (Or.inl hx)))
  by_contra hn
  refine Nat.not_even_iff_odd.mpr hRodd (hRlen ▸ even_pathLength_of_no_interior_adj h.inF7.isBerge
    hR (by omega) hB (fun v hv hc => ?_) (h.vertexComplete_first.mono hBX) hyB
    (h.hub_vertexComplete_left.mono hBX) fun v hv => ?_)
  · obtain ⟨hv, hv₁, hvy⟩ := hR.mem_interior_iff.mp hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hRP v hv hvy)
    exact hn ⟨k, hk, Nat.pos_of_ne_zero (mt (h.isPathFrom.getElem_eq_first_iff hk).mpr hv₁), hc⟩
  · obtain ⟨hv, -, hvy⟩ := hR.mem_interior_iff.mp hv
    exact h.hub_not_adj v (hRP v hv hvy)

/-- Let `X` be the union of two anticonnected sets `W` and `U`. Suppose that the second vertex of
the path is `W`-complete, that all `W`-complete vertices are at positions `0`, `1` and `3`, and that
some vertex other than `p₁` is `U`-complete. Then there are two consecutive vertices after `p₁` such
that the first is `W`-complete and the second is `U`-complete. The first `U`-complete vertex after
`p₁` is at an even position `k`, and the last `W`-complete vertex before it is at position `1` or
`3`. By optimality these two positions are consecutive. -/
private theorem exists_succ_vertexComplete (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {W U : Set V}
    (hW : AnticonnectedSet G W) (hU : AnticonnectedSet G U) (hWU : W ∪ U = X)
    (hW₁ : VertexComplete G (P[1]'(by have := h.two_lt_length; omega)) W)
    (hbound : ∀ (k : ℕ) (hk : k < P.length), VertexComplete G P[k] W → k = 0 ∨ k = 1 ∨ k = 3)
    (hex : ∃ (k : ℕ) (hk : k < P.length), 0 < k ∧ VertexComplete G P[k] U) :
    ∃ (b : ℕ) (hb : b + 1 < P.length), 0 < b ∧ VertexComplete G P[b] W ∧
      VertexComplete G P[b + 1] U := by
  have hUX : U ⊆ X := hWU ▸ Set.subset_union_right
  obtain ⟨k, ⟨hk, hk0, hkU⟩, hkmin⟩ := exists_min_nat _ id hex
  replace hkmin : ∀ j (hj : j < P.length), 0 < j → j < k → ¬ VertexComplete G P[j] U :=
    fun j hj h0 h1 hc => h1.not_ge (hkmin j ⟨hj, h0, hc⟩)
  have hnot : ∀ j (hj : j < P.length), 0 < j → VertexComplete G P[j] W →
      ¬ VertexComplete G P[j] U := fun j hj h0 hc hc' =>
    h0.ne' ((h.vertexComplete_left_getElem_iff hj).mp (hWU ▸ vertexComplete_union.mpr ⟨hc, hc'⟩))
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnot 1 hk one_pos hW₁ hkU
  have hkeven : Even k := (h.eq_add_one_or_even_sub h.inF7 hU (hUX.trans Set.subset_union_left) hk0
    hk (h.isPathFrom.getElem_zero.symm ▸ h.vertexComplete_first.mono hUX) hkU
    hkmin).resolve_left hk1
  -- The last `W`-complete vertex `p_b` before `p_k`.
  obtain ⟨b, hbk, hb0, hbodd, hbW, hbmax⟩ : ∃ (b : ℕ) (hbk : b < k), 0 < b ∧ Odd b ∧
      VertexComplete G P[b] W ∧ ∀ (j : ℕ) (hj : j < P.length), b < j → j ≤ k →
        ¬ VertexComplete G P[j] W := by
    by_cases h₃ : ∃ h₃ : 3 < k, VertexComplete G P[3] W
    · exact ⟨3, h₃.1, by omega, by decide, h₃.2, fun j hj h1 h2 hc => by
        have := hbound j hj hc
        omega⟩
    · refine ⟨1, by omega, one_pos, odd_one, hW₁, fun j hj h1 h2 hc => ?_⟩
      obtain rfl : j = 3 := by
        have := hbound j hj hc
        omega
      rcases h2.lt_or_eq with h2 | rfl
      exacts [h₃ ⟨h2, hc⟩, hnot _ hj hk0 hc hkU]
  obtain rfl : k = b + 1 := by
    refine (h.eq_add_one_or_even_sub_of_ends hW hU (hWU.symm ▸ h.left_anticonnected)
      (hWU.symm ▸ Set.subset_union_left) hbk hk (Or.inl hb0) hbW hkU hbmax
      fun j hj h1 h2 => hkmin j hj (by omega) h2).resolve_right ?_
    rw [Nat.even_iff] at hkeven ⊢
    rw [Nat.odd_iff] at hbodd
    omega
  exact ⟨b, hk, hb0, hbW, hkU⟩

/-- The second vertex of the path is not `W`-complete if all `W`-complete vertices are at positions
`0`, `1` and `3`. If it is, then `y` is not `X`-complete, so it is the first vertex of `Y`. The
vertex `y` is complete to `X \ {xₛ}`, so there are two consecutive vertices after `p₁` such that the
first is `W`-complete and the second is complete to `X \ {xₛ}`. These two vertices and `z` show that
the antipath from `x₁` to `xₛ` is even. But `p₂` shows that the antipath from `x₁` to `y` is even.
-/
private theorem false_of_second_vertexComplete (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r)
    (hW₁ : VertexComplete G (P[1]'(by have := h.two_lt_length; omega)) {v | v ∈ x₂ :: (l ++ m)})
    (hbound : ∀ (k : ℕ) (hk : k < P.length), VertexComplete G P[k] {v | v ∈ x₂ :: (l ++ m)} →
      k = 0 ∨ k = 1 ∨ k = 3) : False := by
  have h3 := h.two_lt_length
  obtain rfl : m = [] := by
    by_contra hm
    obtain ⟨k, hk, hk0, hc⟩ := h.exists_pos_vertexComplete L h.left_anticonnected subset_rfl
      (L.missed_vertexComplete hm)
    exact hk0.ne' ((h.vertexComplete_left_getElem_iff hk).mp hc)
  obtain ⟨u, D, hD, hDX, hDlen, hyU⟩ := L.exists_last_left
  have huX : u ∈ X := (hDX u).mp hD.ends_mem.2
  have hU : AnticonnectedSet G (X \ {u}) := by
    rw [← show {v | v ∈ D} = X from Set.ext hDX]
    exact hD.connectedSet_sdiff_last
  have hWU : {v | v ∈ x₂ :: (l ++ [])} ∪ X \ {u} = X := by
    refine Set.Subset.antisymm (Set.union_subset (fun v hv => (L.mem_left_iff v).mpr ?_)
      Set.sdiff_subset) fun v hv => ?_
    · exact List.mem_cons_of_mem _ (by rwa [List.append_nil] at hv)
    · rcases L.mem_of_mem_left hv with rfl | hv'
      exacts [Or.inr ⟨hv, hD.ends_ne (by omega)⟩, Or.inl hv']
  obtain ⟨b, hb, hb0, hbW, hbU⟩ := h.exists_succ_vertexComplete L.anticonnected_between hU hWU hW₁
    hbound (h.exists_pos_vertexComplete L hU Set.sdiff_subset hyU)
  have hmem : ∀ j (hj : j < P.length), P[j] ∈ P := fun j hj => List.getElem_mem hj
  have hWx : ∀ j (hj : j < P.length), 0 < j → VertexComplete G P[j] {v | v ∈ x₂ :: (l ++ [])} →
      ¬ G.Adj P[j] x₁ := fun j hj h0 hc hadj => h0.ne' (h.eq_zero_of_first_adj L hj hc hadj.symm)
  have hDeven := even_pathLength_of_adjacent_missing_ends h.inF7.isBerge hD
    (fun v => (hDX v).mp)
    (fun v hv => hbW v ((L.mem_of_mem_left hv.1).resolve_left hv.2)) hbU (hWx b _ hb0 hbW)
    (fun hadj => (Nat.succ_ne_zero b) ((h.vertexComplete_left_getElem_iff hb).mp
      (hbU.of_diff_singleton hadj)))
    (h.isPathFrom.isPathList.adj_succ hb) h.hub_vertexComplete_left
    (h.hub_not_adj _ (hmem _ _)) (h.hub_not_adj _ (hmem _ _))
  have hReven := even_pathLength_of_common_neighbour h.inF7.isBerge.compl (w := P[1])
    L.isAntipathFrom (fun hc => hc.2 (L.first_adj (by simp)))
    ⟨h.ne_of_mem (hmem _ _) (Or.inl L.first_mem), hWx 1 _ one_pos hW₁⟩
    ⟨h.ne_of_mem (hmem _ _) (Or.inr L.missed_mem), h.second_not_adj_missed L⟩
    fun v hv hc => hc.2 (hW₁ v (by rwa [IsAntipathLayout.interior_eq] at hv))
  rw [hDlen, Nat.even_iff] at hDeven
  simp only [pathLength, List.length_cons, List.length_append, List.length_nil,
    Nat.even_iff] at hReven
  omega

/-- In an optimal counterexample, let `W` be the set of the vertices of the antipath strictly
between `x₁` and the first vertex `y` not adjacent to `p₁`. If `x₁` is adjacent to the vertex at
position `d`, then the path up to this vertex has an even number of `W`-complete edges. This is step
(4) in the proof of statement 17.5. -/
private theorem even_ncard_take (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {d : ℕ} (hd : d < P.length)
    (hxd : G.Adj x₁ P[d]) :
    Even (listCompleteEdges G {v | v ∈ x₂ :: (l ++ m)} (P.take (d + 1))).ncard := by
  have hP := h.isPathFrom.isPathList
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [listCompleteEdges_eq_empty_of_unique (a := P[0]) fun v hv _ => ?_, Set.ncard_empty]
      · exact Even.zero
      · obtain ⟨k, hk, hk0, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hv
        exact getElem_congr_idx (Nat.le_zero.mp hk0)
    -- The last neighbour of `x₁` before position `d`.
    have hx0 : ∃ v ∈ P.take d, G.Adj x₁ v := ⟨P[0], mem_take_iff_exists_getElem.mpr
      ⟨0, by omega, hd0, rfl⟩,
      h.isPathFrom.getElem_zero.symm ▸ (h.vertexComplete_first x₁ L.first_mem).symm⟩
    obtain ⟨c, ⟨hc, hxc⟩, hmax⟩ := exists_isGreatest_positions (p := (G.Adj x₁ ·)) hx0
    rw [List.length_take] at hc
    rw [List.getElem_take] at hxc
    have hslice : Even (listCompleteEdges G {v | v ∈ x₂ :: (l ++ m)}
        ((P.drop c).take (d - c + 1))).ncard := by
      by_contra hodd
      obtain ⟨h1, h2⟩ := h.second_vertexComplete_of_odd L (a := c) (by omega) hd hxc hxd
        (fun k hk h1 h2 hadj => h1.not_ge (hmax ⟨by rw [List.length_take]; omega,
          by rwa [List.getElem_take]⟩)) (Nat.not_even_iff_odd.mp hodd)
      exact h.false_of_second_vertexComplete L h1 h2
    have hsplit := (hP.take (Nat.succ_pos d)).ncard_listCompleteEdges_split (G := G)
      (X := {v | v ∈ x₂ :: (l ++ m)}) (j := c) (by rw [List.length_take]; omega)
    rw [List.take_take, List.drop_take, Nat.min_eq_left (by omega),
      show d + 1 - c = d - c + 1 by omega] at hsplit
    rw [hsplit]
    exact (ih c (by omega) (by omega) hxc).add hslice

/-- In an optimal counterexample, let `W` be the set of the vertices of the antipath strictly
between `x₁` and the first vertex `y` not adjacent to `p₁`. Let `p_k` be a neighbour of `x₁` on the
path. Then there are two consecutive `W`-complete vertices that are not before `p_k`. By optimality
the whole path has an odd number of `W`-complete edges, and the path up to `p_k` has an even number
of them. -/
theorem exists_completeEdge_after (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {k : ℕ} (hk : k < P.length)
    (hxk : G.Adj x₁ P[k]) :
    ∃ (i : ℕ) (hi : i + 1 < P.length), k ≤ i ∧ VertexComplete G P[i] {v | v ∈ x₂ :: (l ++ m)} ∧
      VertexComplete G P[i + 1] {v | v ∈ x₂ :: (l ++ m)} := by
  have hP := h.isPathFrom.isPathList
  have hx₁ : x₁ ∉ {v | v ∈ x₂ :: (l ++ m)} ∪ Y := fun hx => hx.elim
    (fun hx => (List.nodup_cons.mp L.isAntipathFrom.nodup).1 (List.mem_append_left _ hx))
    L.first_notMem
  have hodd := h.odd_ncard_of_smaller L.anticonnected_between L.anticonnected_between_union
    (Set.union_subset L.subset_union Set.subset_union_right)
    ((h.first_vertexComplete_before L).mono fun _ => List.mem_cons_of_mem _)
    fun he => (hx₁ (he ▸ Or.inl L.first_mem)).elim
  rw [hP.ncard_listCompleteEdges_split hk, Nat.odd_add',
    iff_true_right (h.even_ncard_take L hk hxk),
    ← (hP.drop hk).ncard_edgeCompleteIndices] at hodd
  obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero hodd.pos.ne'
  have ht' := edgeCompleteIndices_lt ht
  have hc := ((hP.drop hk).mem_edgeCompleteIndices_iff ht').mp ht
  rw [List.length_drop] at ht'
  simp only [List.getElem_drop] at hc
  exact ⟨k + t, by omega, by omega, hc.1, hc.2⟩

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
