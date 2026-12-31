/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungPath
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.MajorAnticonnectedSaturates
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Even prisms and paths beside a rung of even length

Let the lists `R u v` form a rung system of a 3-connected graph `J` in a Berge graph `G`, and let
`uv` be an edge of `J` whose rung has positive even length. This file shows that any two vertices in
the set at `u` lie in a triangle of an even prism whose other triangle lies in the set at `v`. The
prism comes from three tracks of `J` from `u` to `v`, where one of them is the edge `uv`. This file
also gives even paths between the two sets that avoid the rung of `uv`.

It follows that a dominant vertex for the two sets is not in the rung system, and that an
anticonnected set `Y` of dominant vertices is complete to all but at most one vertex of the set at
`u`.

## Main results

* `IsDominantFor.majorForPrism`: a dominant vertex is major for a prism between the two sets
* `IsEvenRung.exists_two_isPrism_of_tracks`: two prisms that differ in one path
* `IsEvenRung.exists_isPathFrom_beside_rung`: an even path beside the rung
* `IsRungSystem.notMem_of_isDominantFor`: dominant vertices are not in the rung system
* `IsEvenRung.subsingleton_diff_vertexComplete`: an anticonnected set of dominant vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If the two triangles of a prism lie in `N₁` and `N₂`, then a dominant vertex for `N₁` and `N₂`
is major for the prism. -/
theorem IsDominantFor.majorForPrism {V : Type*} {G : SimpleGraph V} {N₁ N₂ : Set V}
    {a b : Fin 3 → V} {P : Fin 3 → List V} {y : V} (hy : IsDominantFor G N₁ N₂ y)
    (h : IsPrism G a b P) (ha : ∀ i, a i ∈ N₁) (hb : ∀ i, b i ∈ N₂) :
    MajorForPrism G a b y := by
  have key : ∀ {c : Fin 3 → V} {N : Set V}, (∀ {i j}, i ≠ j → G.Adj (c i) (c j)) →
      (∀ i, c i ∈ N) → (N \ G.neighborSet y).Subsingleton →
      {i | c i ∈ G.neighborSet y}.Nontrivial := by
    intro c N hc hcN hN
    have hor : ∀ i j, i ≠ j → c i ∈ G.neighborSet y ∨ c j ∈ G.neighborSet y := fun i j hij =>
      by_contra fun h => (hc hij).ne (hN ⟨hcN i, fun h' => h (Or.inl h')⟩
        ⟨hcN j, fun h' => h (Or.inr h')⟩)
    rcases hor 0 1 (by decide) with h₀ | h₁
    · exact (hor 1 2 (by decide)).elim (fun h => ⟨0, h₀, 1, h, by decide⟩)
        fun h => ⟨0, h₀, 2, h, by decide⟩
    · exact (hor 0 2 (by decide)).elim (fun h => ⟨0, h, 1, h₁, by decide⟩)
        fun h => ⟨1, h₁, 2, h, by decide⟩
  exact ⟨key h.adj_a ha hy.1, key h.adj_b hb hy.2⟩

/-- If the rung `R u v` has positive length, then a vertex of the rung system is not dominant for
the sets at `u` and `v`. A vertex with two neighbours in the set at `u` is in this set, so it would
be in both sets. -/
theorem IsRungSystem.notMem_of_isDominantFor {V U : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} {R : U → U → List V} (hR : IsRungSystem G J R)
    (hG : IsBerge G) (hJ : J.IsVertexConnected 3) {u v : U} (huv : J.Adj u v)
    (hpos : 1 ≤ pathLength (R u v)) {y : V}
    (hy : IsDominantFor G (rungHeads J R u) (rungHeads J R v) y) : y ∉ rungUnion J R := by
  intro hyR
  have key : ∀ w, (rungHeads J R w \ G.neighborSet y).Subsingleton → y ∈ rungHeads J R w := by
    intro w hw
    obtain ⟨x, hx, z, hz, hxz⟩ :=
      (Set.one_lt_ncard).mp (two_le_ncard_inter (hR.three_le_ncard_rungHeads hJ w) hw)
    exact hR.mem_rungHeads_of_two_adj hG hJ hyR hx.1 hz.1 hxz hx.2 hz.2
  exact Set.disjoint_left.mp (hR.disjoint_rungHeads huv hpos) (key u hy.1) (key v hy.2)

namespace IsEvenRung

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R : U → U → List V} {u v : U}
  (hR : IsEvenRung G J R u v)

include hR

/-- Let three tracks of `J` from `u` to `v` have pairwise no common edge and meet only at their
ends, where one of them is the edge `uv`. If the rung `R u v` has positive even length, then the
paths of rungs along the three tracks form an even prism, whose triangles lie in the set at `u` and
in the set at `v`. -/
private theorem exists_isPrism_of_tracks (hG : IsBerge G) {p : Fin 3 → List U}
    (hp : ∀ i, IsTrackFrom J (p i) u v)
    (hedges : ∀ i j, i ≠ j → Disjoint (trackEdges (p i)) (trackEdges (p j)))
    (hmeet : ∀ i j, i ≠ j → ∀ z ∈ p i, z ∈ p j → z = u ∨ z = v) (hedge : ∃ i, p i = [u, v]) :
    ∃ a b : Fin 3 → V, IsPrism G a b (fun i => rungPath R (p i)) ∧
      (∀ i, Even (pathLength (rungPath R (p i)))) ∧
      (∀ i, a i ∈ rungHeads J R u) ∧ ∀ i, b i ∈ rungHeads J R v := by
  obtain ⟨a, b, h, ha, hb⟩ :=
    hR.exists_isPrism_rungPath hp hR.adj.ne hedges hmeet (hR.disjoint_rungHeads hR.adj hR.one_le)
  obtain ⟨k, hk⟩ := hedge
  refine ⟨a, b, h, fun i => ?_, ha, hb⟩
  refine (h.even_pathLength_iff hG i k).mpr ?_
  rw [hk]
  simpa [rungPath] using hR.even

/-- Let `R` and `R'` be rung systems of `J` in a Berge graph that differ only in the rung of `ij`,
and let the rung of `uv` have positive length in both and even length in `R`. Let three tracks of
`J` from `u` to `v` have pairwise no common edge and meet only at their ends, where one of them is
the edge `uv` and the first one contains the edge `ij`. Then the paths of rungs along the three
tracks form an even prism for `R` and a prism for `R'`. These two prisms have the same second path
and the same third path. -/
theorem exists_two_isPrism_of_tracks {R' : U → U → List V} (hR' : IsRungSystem G J R')
    (hG : IsBerge G) (hpos' : 1 ≤ pathLength (R' u v)) {i j : U}
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) {p : Fin 3 → List U}
    (hp : ∀ k, IsTrackFrom J (p k) u v)
    (hedges : ∀ k l, k ≠ l → Disjoint (trackEdges (p k)) (trackEdges (p l)))
    (hmeet : ∀ k l, k ≠ l → ∀ z ∈ p k, z ∈ p l → z = u ∨ z = v) (hedge : ∃ k, p k = [u, v])
    (hij : s(i, j) ∈ trackEdges (p 0)) :
    ∃ a b a' b' : Fin 3 → V, IsPrism G a b (fun k => rungPath R (p k)) ∧
      (∀ k, Even (pathLength (rungPath R (p k)))) ∧ IsPrism G a' b' (fun k => rungPath R' (p k)) ∧
      (∀ k, a k ∈ rungHeads J R u) ∧ (∀ k, b k ∈ rungHeads J R v) ∧
      (∀ k, a' k ∈ rungHeads J R' u) ∧ (∀ k, b' k ∈ rungHeads J R' v) ∧
      ∀ k, k ≠ 0 → a' k = a k ∧ b' k = b k ∧ rungPath R' (p k) = rungPath R (p k) := by
  obtain ⟨a, b, h, hpar, ha, hb⟩ := hR.exists_isPrism_of_tracks hG hp hedges hmeet hedge
  obtain ⟨a', b', h', ha', hb'⟩ :=
    hR'.exists_isPrism_rungPath hp hR.adj.ne hedges hmeet (hR'.disjoint_rungHeads hR.adj hpos')
  have hpath : ∀ k, k ≠ 0 → rungPath R' (p k) = rungPath R (p k) := fun k hk =>
    rungPath_congr fun e f hef => hsame e f ((hp k).isTrackList.trackEdges_subset_edgeSet hef)
      fun h => Set.disjoint_left.mp (hedges k 0 hk) hef (h ▸ hij)
  refine ⟨a, b, a', b', h, hpar, h', ha, hb, ha', hb', fun k hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := (hpath k hk ▸ h'.isPathFrom k).ends_unique (h.isPathFrom k)
  exact ⟨h₁, h₂, hpath k hk⟩

/-- Let `J` be 3-connected, and let the rung `R u v` have positive even length. Then any two
different vertices `x` and `z` in the set at `u` lie in a triangle of an even prism of the rung
system. The other triangle of this prism lies in the set at `v`. -/
private theorem exists_isPrism_of_mem [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    {x z : V} (hx : x ∈ rungHeads J R u) (hz : z ∈ rungHeads J R u) (hxz : x ≠ z) :
    ∃ (a b : Fin 3 → V) (P : Fin 3 → List V), IsPrism G a b P ∧ (∀ i, Even (pathLength (P i))) ∧
      a 0 = x ∧ a 1 = z ∧ (∀ i, a i ∈ rungHeads J R u) ∧ (∀ i, b i ∈ rungHeads J R v) ∧
      ∀ i, ∀ w ∈ P i, w ∈ rungUnion J R := by
  obtain ⟨x', hux, hxR⟩ := exists_mem_of_mem_rungHeads hx
  obtain ⟨z', huz, hzR⟩ := exists_mem_of_mem_rungHeads hz
  obtain ⟨p, hp, hedges, hmeet, hpx, hpz, hedge⟩ :=
    exists_three_tracks_of_two_edges hJ hR.adj hux huz
      (hR.ne_of_mem_rungHeads hux hx hz hxz hxR hzR)
  obtain ⟨a, b, h, hpar, ha, hb⟩ := hR.exists_isPrism_of_tracks hG hp hedges hmeet hedge
  have heq : ∀ {i y y'}, s(u, y') ∈ trackEdges (p i) → y ∈ rungHeads J R u → y ∈ R u y' →
      a i = y := fun {i y y'} hy' hy hyR =>
    hR.eq_of_mem_rungPath (hp i) hR.adj.ne (Or.inl rfl) (h.a_mem i)
      ((hR.mem_rungPath_iff (hp i).isTrackList).mpr ⟨u, y', hy', hyR⟩) (ha i) hy
  refine ⟨a, b, fun i => rungPath R (p i), h, hpar, heq hpx hx hxR, heq hpz hz hzR, ha, hb,
    fun i w hw => ?_⟩
  obtain ⟨c, d, hcd, hw⟩ := (hR.mem_rungPath_iff (hp i).isTrackList).mp hw
  exact mem_rungUnion.mpr ⟨c, d, (hp i).isTrackList.trackEdges_subset_edgeSet hcd, hw⟩

/-- Let `G` be Berge and `J` 3-connected, and let the rung `R u v` have positive even length. Let
`n₁` be a vertex in the set at `u` and `n₂` a vertex in the set at `v`, both off this rung. Then the
rung system has a path of even length from `n₁` to `n₂` with only one vertex in each of the two
sets. The path avoids the rung, and all edges between them join two vertices of one of the two
sets. -/
theorem exists_isPathFrom_beside_rung [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    {n₁ n₂ : V} (h₁ : n₁ ∈ rungHeads J R u) (h₁R : n₁ ∉ R u v) (h₂ : n₂ ∈ rungHeads J R v)
    (h₂R : n₂ ∉ R u v) :
    ∃ p, IsPathFrom G p n₁ n₂ ∧ Even (pathLength p) ∧ (∀ x ∈ p, x ∈ rungUnion J R) ∧
      (∀ x ∈ p, (x ∈ rungHeads J R u ↔ x = n₁)) ∧ (∀ x ∈ p, (x ∈ rungHeads J R v ↔ x = n₂)) ∧
      ∀ x ∈ p, ∀ y ∈ R u v, x ≠ y ∧ (G.Adj x y ↔ x ∈ rungHeads J R u ∧ y ∈ rungHeads J R u ∨
        x ∈ rungHeads J R v ∧ y ∈ rungHeads J R v) := by
  have huv := hR.adj
  obtain ⟨x, hux, hx⟩ := exists_mem_of_mem_rungHeads h₁
  obtain ⟨y, hvy, hy⟩ := exists_mem_of_mem_rungHeads h₂
  obtain ⟨q, hq, hqx, hqy, hquv⟩ := exists_track_of_first_and_last_edge hJ huv hux hvy
    (fun h => h₁R (h ▸ hx)) fun h => h₂R ((hR.mem_symm huv).mp (h ▸ hy))
  have hpair := isTrackFrom_pair huv
  have hdisj : Disjoint (trackEdges q) (trackEdges [u, v]) := by
    rwa [trackEdges_pair, Set.disjoint_singleton_right]
  have hRp : ∀ {z}, z ∈ R u v ↔ z ∈ rungPath R [u, v] := by simp [rungPath]
  have hcross : ∀ x ∈ rungPath R q, ∀ y ∈ R u v, x ≠ y ∧
      (G.Adj x y ↔ x ∈ rungHeads J R u ∧ y ∈ rungHeads J R u ∨
        x ∈ rungHeads J R v ∧ y ∈ rungHeads J R v) := fun x hx y hy =>
    ⟨(hR.adj_iff_of_mem_rungPath hq.isTrackList hpair.isTrackList hdisj hx (hRp.mp hy)).1,
      hR.adj_iff_of_common_ends hq hpair hdisj (fun z _ hz => List.mem_pair.mp hz) hx (hRp.mp hy)⟩
  obtain ⟨s, t, hp, hs, ht⟩ := hR.exists_isPathFrom_rungPath hq huv.ne
  obtain ⟨s', t', hp', hs', ht'⟩ := hR.exists_isPathFrom huv
  obtain rfl : n₁ = s := (hs n₁ ((hR.mem_rungPath_iff hq.isTrackList).mpr ⟨u, x, hqx, hx⟩)).mp h₁
  obtain rfl : n₂ = t := (ht n₂ ((hR.mem_rungPath_iff hq.isTrackList).mpr ⟨v, y, hqy, hy⟩)).mp h₂
  refine ⟨_, hp, ?_, fun x hx => ?_, hs, ht, hcross⟩
  · refine (even_pathLength_iff_of_ends_joined hG hp hp' (fun x hx hx' => (hcross x hx x hx').1 rfl)
      (fun x hx y hy => ?_) ?_).mpr hR.even
    · rw [(hcross x hx y hy).2, hs x hx, ht x hx, hs' y hy, ht' y hy]
    · have := hp.isPathList.length_pos
      have hpos := hR.one_le
      have heven := hR.even
      rw [pathLength, Nat.even_iff] at heven
      rw [pathLength] at hpos
      omega
  · obtain ⟨a, b, hab, hx⟩ := (hR.mem_rungPath_iff hq.isTrackList).mp hx
    exact mem_rungUnion.mpr ⟨a, b, hq.isTrackList.trackEdges_subset_edgeSet hab, hx⟩

/-- Let `G` be Berge and `J` 3-connected, and let the rung `R u v` have positive even length. If an
anticonnected set `Y` consists of dominant vertices for the sets at `u` and `v`, then at most one
vertex in the set at `u` is not complete to `Y`. -/
theorem subsingleton_diff_vertexComplete [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) {Y : Set V} (hY : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (rungHeads J R u) (rungHeads J R v) y) :
    (rungHeads J R u \ {x | VertexComplete G x Y}).Subsingleton := by
  rintro x ⟨hx, hxY⟩ z ⟨hz, hzY⟩
  by_contra hxz
  obtain ⟨a, b, P, h, hpar, rfl, rfl, ha, hb, hPR⟩ := hR.exists_isPrism_of_mem hG hJ hx hz hxz
  have hsat := h.saturatesPrism hG (fun i => h.one_lt_pathLength_of_even (hpar i)) hY
    (fun y hy i hyP => hR.notMem_of_isDominantFor hG hJ hR.adj hR.one_le (hYdom y hy) (hPR i y hyP))
    fun y hy => (hYdom y hy).majorForPrism h ha hb
  exact (mem_or_mem_of_nontrivial hsat.1 (show (0 : Fin 3) ≠ 1 by decide)).elim hxY hzY

end IsEvenRung

end PaperLib.PerfectGraph
