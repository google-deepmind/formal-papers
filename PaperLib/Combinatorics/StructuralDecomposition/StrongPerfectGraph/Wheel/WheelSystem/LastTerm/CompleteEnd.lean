/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.ExtendedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.OddLeapPath
import Mathlib.Tactic.TypeStar

/-!
# The last vertex of an extended path

In the situation of the last-term theorem, let `d-f-⋯-e` be an extended path. The hole
`z-d-f-⋯-e-s-z` shows that the path from `f` to `e` has an odd number of vertices. Suppose every
member of `Y` sees the attaching path. This file shows that every member of `Y` then has a neighbour
on `d-f-⋯-e`, and that `e` is `Y`-complete. If `e` were not `Y`-complete, then `Y` would have a hat
or a leap for this hole. A hat has no neighbour on `d-f-⋯-e`, and a leap is impossible since the
members of `Y` are complete to the terms before `d`.

## Main results

* `IsExtendedPath.isPathFrom_term`: the vertices `d, f, …, e, s` form a path
* `IsExtendedPath.odd_length`: the path from `f` to `e` has an odd number of vertices
* `IsExtendedPath.vertexComplete_last`: the vertex `e` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l e s y : V} {p q : List V}

/-- For an extended path `d-f-⋯-e`, the vertices `d, f, …, e, s` form a path. -/
theorem IsExtendedPath.isPathFrom_term (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) :
    IsPathFrom G (d :: (q ++ [s])) d s := by
  refine IsPathFrom.concat (p := d :: q) (h.isPathFrom_cons h.adj_last hq.isPathFrom
    (fun _ => hq.mem_right hp h) hq.adj_iff) hq.adj_last (fun hm => ?_) fun w hw hwe => ?_
  · exact (List.mem_cons.mp hm).elim (h.last_ne hq.term_mem).symm fun hm =>
      h.term_notMem hq.term_mem (hq.mem_right hp h hm)
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hq.not_adj_last
    · exact fun hsw => hwe ((hq.term_adj_iff w hw).mp hsw)

/-- For an extended path `d-f-⋯-e`, the path from `f` to `e` has an odd number of vertices, because
`z-d-f-⋯-e-s-z` is a hole. -/
theorem IsExtendedPath.odd_length (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) : Odd q.length := by
  have heven := even_pathLength_of_common_neighbour h.inF7.isBerge (hq.isPathFrom_term hp h)
    (fun hds => hq.not_adj_last hds.symm) h.adj_last (h.adj_term s hq.term_mem) (by
      rw [interior_cons_append_singleton]
      exact fun v hv => h.not_adj v (hq.mem_right hp h hv))
  rw [pathLength_cons_append_singleton] at heven
  exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)

/-- For an extended path `d-f-⋯-e`, the path from `f` to `e` has at least three vertices. -/
theorem IsExtendedPath.three_le_length (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) : 3 ≤ q.length := by
  obtain ⟨k, hk⟩ := hq.odd_length hp h
  have := hq.isPathFrom.two_le_length_of_ends_ne hq.ne
  omega

/-- Let `L` be a path from `d` to a member `y` of `Y` whose internal vertices are in `B`, such that
`c` has no neighbour on `L` except possibly `y`. Then no connected set `S ⊆ B` contains the second
vertex `f` of `L` and a neighbour of `c`, but no neighbour of `y`. Suppose there is such a set.
Together with the internal vertices of `L` it is a connected set with neighbours of `z`, `y` and
`c`, and it is attached to the triangle `{z, y, c}` and the vertex `d` in a way that is impossible.
-/
private theorem LastTermSetup.false_of_path_to_hub [Finite V] (h : LastTermSetup G Y X A B z c d)
    (hy : y ∈ Y) (hyd : ¬ G.Adj y d) {L : List V} (hL : IsPathFrom G L d y)
    (hLB : ∀ v ∈ interior L, v ∈ B) (hcL : ∀ v ∈ L, v ≠ y → ¬ G.Adj c v) {S : Set V}
    (hS : ConnectedSet G S) (hSB : S ⊆ B) (hfS : f ∈ S) (hfL : f ∈ interior L) (hdf : G.Adj d f)
    (hyS : ∀ v ∈ S, ¬ G.Adj y v) (hcS : ∃ v ∈ S, G.Adj c v) : False := by
  have hdy : d ≠ y := fun hdy => h.last_notMem_hub (hdy ▸ hy)
  have hFB : S ∪ {v | v ∈ interior L} ⊆ B := Set.union_subset hSB hLB
  obtain ⟨b, hb, hyb⟩ := hL.exists_interior_adj_last
    (hL.three_le_length_of_not_adj hdy fun hadj => hyd hadj.symm)
  rcases cases_of_attached_neighbour h.inF7 (h.center_hub y hy) h.adj_center
      (h.term_hub c (Or.inr rfl) y hy).symm h.adj_last
      (hS.union hL.isPathList.connectedSet_interior (Or.inl ⟨f, hfS, hfL⟩))
      (fun hz => h.center_notMem (hFB hz)) (fun g hg => h.not_adj g (hFB hg))
      ⟨f, Or.inl hfS, hdf⟩ ⟨b, Or.inr hb, hyb⟩ (hcS.imp fun v hv => ⟨Or.inl hv.1, hv.2⟩) with
    hc | hc | ⟨g, hg | hg, hyg, hcg⟩ | ⟨v, hv, _, -, hr⟩
  · exact hyd hc
  · exact hcL d hL.ends_mem.1 hdy hc
  · exact hyS g hg hyg
  · exact hcL g (interior_subset hg) (ne_of_mem_of_not_mem (hLB g hg) (h.hub_notMem hy)) hcg
  · refine hyS v (hv.resolve_right fun hv => ?_) hr.adj₂
    rw [hL.eq_of_adj_head (interior_subset hv) hr.reflection_adj₁₂ (interior_subset hfL) hdf] at hr
    exact hyS f hfS hr.adj₂

/-- Let `d-f-⋯-e` be an extended path, and suppose every member of `Y` sees the attaching path
`d-f-⋯-l`. Then every `y ∈ Y` has a neighbour on `d-f-⋯-e`. Suppose `y` has none. A path from `d` to
`y` through `A` and the attaching path runs along the shorter one of the two paths first. Some term
`v` misses this path. So the extended path is the longer one, and `v` misses `l`. As `l` is
`X`-complete, `v = c`. Now the extended path is a connected set that cannot exist. -/
private theorem IsExtendedPath.exists_adj_hub [Finite V] (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hpY : HubHasNeighbours G Y A d p) (hy : y ∈ Y) : G.Adj y d ∨ ∃ w ∈ q, G.Adj y w := by
  by_contra! hno
  obtain ⟨hyd, hyq⟩ := hno
  have hyB := h.hub_notMem hy
  have hdy : d ≠ y := fun hdy => h.last_notMem_hub (hdy ▸ hy)
  obtain ⟨L, hL, hLD⟩ := (hp.connectedSet h).exists_path_interior_in
    ⟨f, Or.inr hp.first_mem, hp.adj_first⟩ ((hpY y hy).resolve_left hyd)
  have hLB : ∀ v ∈ interior L, v ∈ B := fun v hv => hp.union_subset h (hLD v hv)
  -- The path `L` starts with `d` and the shorter one of the two paths.
  have hpre : ∀ {r t}, r <+: p → IsPathFrom G r f t → (∀ w ∈ r, ¬ G.Adj y w) → d :: r <+: L := by
    refine fun {r t} hrp hr hyr => hp.cons_isPrefix h hrp hr hL hdy.symm
      (fun hyr' => (hyB (hp.mem y (hrp.subset hyr'))).elim) fun v hv hvd => ?_
    rcases hL.mem_ends_or_mem_of_interior_subset hLD hv with hv | rfl | hv | hv
    · exact (hvd hv).elim
    · exact Or.inr (Or.inr fun u hu _ => (List.mem_cons.mp hu).elim (· ▸ hyd) (hyr u))
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
  have hqL : d :: q <+: L ∨ d :: p <+: L := hq.isPrefix.imp (fun hqp => hpre hqp hq.isPathFrom hyq)
    fun hpq => hpre List.prefix_rfl hp.isPathFrom fun w hw => hyq w (hpq.subset hw)
  have hfL : f ∈ interior L := hL.mem_interior_iff.mpr
    ⟨hqL.elim (fun hL => hL.subset (List.mem_cons_of_mem d hq.first_mem))
      fun hL => hL.subset (List.mem_cons_of_mem d hp.first_mem), hp.adj_first.ne',
      ne_of_mem_of_not_mem (hp.mem f hp.first_mem) hyB⟩
  have hL4 : 4 ≤ L.length := by
    have hL3 := hL.three_le_length_of_not_adj hdy fun hadj => hyd hadj.symm
    by_contra hlt
    obtain ⟨g, rfl, -, hgy⟩ := hL.exists_eq_triple_of_length_two (by unfold pathLength; omega)
    obtain rfl : f = g := by simpa [interior] using hfL
    exact hyq f hq.first_mem hgy.symm
  obtain ⟨v, hv, hvL⟩ := h.exists_not_adj_of_path_to_hub hy hL hLB hL4
  obtain ⟨w, hwq, hvw⟩ :=
    (hq.exists_adj v hv).resolve_left (hvL d hL.ends_mem.1 hdy)
  rcases hqL with hqL | hpL
  · exact hvL w (hqL.subset (List.mem_cons_of_mem d hwq))
      (ne_of_mem_of_not_mem (hq.mem_right hp h hwq) hyB) hvw
  obtain rfl : v = c := hv.resolve_left fun hvX => hvL l
    (hpL.subset (List.mem_cons_of_mem d hp.last_mem))
    (ne_of_mem_of_not_mem (hp.mem l hp.last_mem) hyB) (hp.vertexComplete_last h v hvX).symm
  exact h.false_of_path_to_hub hy hyd hL hLB hvL
    hq.isPathFrom.isPathList.connectedSet_setOf_mem (fun v => hq.mem_right hp h)
    hq.first_mem hfL hp.adj_first hyq ⟨w, hwq, hvw⟩

/-- Let `d-f-⋯-e` be an extended path, and suppose every member of `Y` sees the attaching path. Then
`e` is `Y`-complete. -/
theorem IsExtendedPath.vertexComplete_last [Finite V] (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hpY : HubHasNeighbours G Y A d p) : VertexComplete G e Y := by
  by_contra heY
  have hs := hq.term_mem
  have hqB : ∀ v ∈ q, v ∈ B := fun v => hq.mem_right hp h
  have hlen := hq.three_le_length hp h
  have hC6 : 6 ≤ (z :: d :: (q ++ [s])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hC : IsHoleList G (z :: d :: (q ++ [s])) :=
    h.isHoleList_cons (hq.isPathFrom_term hp h)
      (by rw [pathLength_cons_append_singleton]; omega) h.adj_last (h.adj_term s hs)
      (by rwa [interior_cons_append_singleton])
  have hmem : ∀ w ∈ z :: d :: (q ++ [s]), w = z ∨ w = d ∨ w ∈ q ∨ w = s := fun w hw =>
    (List.mem_cons.mp hw).imp_right mem_cons_append_singleton.mp
  have hCY : ∀ w ∈ z :: d :: (q ++ [s]), w ∉ Y := fun w hw hwY => by
    rcases hmem w hw with rfl | rfl | hw | rfl
    exacts [h.center_notMem_hub hwY, h.last_notMem_hub hwY, h.hub_notMem hwY (hqB w hw),
      h.term_notMem_hub hs hwY]
  -- The vertices `z` and `s` are the only `Y`-complete vertices of the hole.
  have honly := only_two_complete h.inF7.isBerge h.inF7.not_isOddWheel hC hC6
    h.hub_anticonnected hCY (u := z) (v := s) (by simp) (by simp) (h.adj_term s hs) h.center_hub
    (h.term_hub s hs) fun w hw hadj hwY => by
      rcases hmem w hw with hw | rfl | hw | hw
      · exact Or.inl hw
      · exact (h.not_last_hub hwY).elim
      · have hsw := (hadj.resolve_left fun hwz => h.not_adj w (hqB w hw) hwz.symm).symm
        exact (heY ((hq.term_adj_iff w hw).mp hsw ▸ hwY)).elim
      · exact Or.inr hw
  rcases hat_or_leap_of_complete_edge G h.inF7.isBerge Y h.hub_anticonnected _ hC hCY (by omega)
      z s (by simp) (by simp) (h.adj_term s hs) h.center_hub (h.term_hub s hs) honly with
    ⟨y, hy, hhat⟩ | ⟨a, ha, b, hb, hleap⟩
  · obtain ⟨-, -, -, -, -, -, hno⟩ := hhat
    rcases hq.exists_adj_hub hp h hpY hy with hyd | ⟨w, hw, hyw⟩
    · exact hno d (by simp) h.adj_last.ne' (h.last_ne hs) hyd
    · exact hno w (by simp [hw]) (ne_of_mem_of_not_mem (hqB w hw) h.center_notMem)
        (ne_of_mem_of_not_mem (hqB w hw) (h.term_notMem hs)) hyw
  · refine not_isLeapForHole_of_complete h.inF7.toInF5 hC6 h.anticonnected_union
      (fun w hw hwz hws => ?_) (h.vertexComplete_of_mem_hub ha) (h.vertexComplete_of_mem_hub hb)
      hleap
    rcases hmem w hw with hw | rfl | hw | hw
    exacts [(hwz hw).elim, h.not_vertexComplete_last, h.not_vertexComplete_right w (hqB w hw),
      (hws hw).elim]

end PaperLib.PerfectGraph
