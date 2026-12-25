/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdgeAt
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# The rung of a track

Under an isomorphism `φ` from the line graph of `H` to `G` restricted to `K`, the edges of a track
of `H` become the vertices of a path of `G`. The reason is that two edges of a track share an end
exactly when they are consecutive. This file defines this list of vertices, the rung, and proves
that it is a path with as many vertices as the track has edges.

## Main definitions

* `trackRung`: the rung of a track
* `firstRungVertex`, `lastRungVertex`: the vertices of the first and the last edge

## Main results

* `mem_trackRung_iff`: the vertices of the rung
* `trackRung_isPathFrom_ends`: the rung is a path
* `trackRung_pathLength`: its length
* `rung_length_eq_pathLength`: every path with the same vertices has as many vertices
* `mem_star_iff_eq_firstRungVertex`, `mem_star_iff_eq_lastRungVertex`: the clique at an end of a
  track meets the rung only in its end
* `adj_trackRung_iff`: the edges between the rungs of two tracks with common ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-- The `i`-th edge of a track is an edge of `H`. -/
theorem IsTrackList.trackEdge_mem_edgeSet {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q)
    (i : ℕ) (hi : i + 1 < q.length) :
    s(q[i]'(by omega), q[i + 1]'hi) ∈ H.edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (hq.adj i hi)

/-- The rung of a track `q` under `φ`: the vertices of `G` corresponding to the consecutive edges
`q[0]q[1], q[1]q[2], …` of `q`, in order. -/
@[expose] def trackRung {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) : List V :=
  List.ofFn fun i : Fin (q.length - 1) =>
    (φ ⟨trackEdgeAt q i, hq.trackEdge_mem_edgeSet i.val (by have := i.isLt; omega)⟩ : V)

/-- The rung of a track has as many vertices as the track has edges. -/
@[simp] theorem trackRung_length {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) :
    (trackRung φ q hq).length = pathLength q := by
  simp [trackRung, pathLength]

/-- The rung of a track of length `n` has length `n - 1`. -/
theorem trackRung_pathLength {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) :
    pathLength (trackRung φ q hq) = pathLength q - 1 := by
  simp [pathLength, trackRung_length]

/-- The rung of a track of odd length has even length. -/
theorem even_pathLength_trackRung {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {q : List W} (hq : IsTrackList H q)
    (hodd : Odd (pathLength q)) : Even (pathLength (trackRung φ q hq)) := by
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by rw [trackRung_pathLength]; omega⟩

/-- The `i`-th vertex of the rung corresponds to the edge `q[i]q[i + 1]`. -/
private theorem trackRung_getElem {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q)
    (i : ℕ) (hi : i < (trackRung φ q hq).length) (hi' : i + 1 < q.length)
    (he : s(q[i]'(by omega), q[i + 1]'hi') ∈ H.edgeSet) :
    (trackRung φ q hq)[i]'hi = (φ ⟨s(q[i]'(by omega), q[i + 1]'hi'), he⟩ : V) :=
  List.getElem_ofFn _

/-- The vertices of the rung of a track are the vertices of `G` given to the edges of the track. -/
theorem mem_trackRung_iff {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {q : List W} (hq : IsTrackList H q) {x : V} :
    x ∈ trackRung φ q hq ↔ x ∈ edgeImage φ (trackEdges q) := by
  rw [trackRung, List.mem_ofFn, trackEdges_eq_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, _, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- Every vertex of the rung lies in the vertex set `K` of the appearance. -/
theorem trackRung_subset_K {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) :
    ∀ x ∈ trackRung φ q hq, x ∈ K :=
  fun _ hx => edgeImage_subset ((mem_trackRung_iff φ hq).mp hx)

/-- The rung of a track has no repeated vertex. -/
private theorem trackRung_nodup {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) :
    (trackRung φ q hq).Nodup := by
  rw [trackRung, List.nodup_ofFn]
  exact fun i j hij => trackEdgeAt_injective q hq.nodup (edge_eq_of_apply_eq φ _ _ hij)

/-- The rung of a track with at least one edge is a path of `G`, since two edges of a track meet
exactly when they are consecutive. -/
private theorem trackRung_isPathList {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q)
    (hlen : 1 ≤ pathLength q) :
    IsPathList G (trackRung φ q hq) := by
  refine ⟨List.ne_nil_of_length_pos (by rwa [trackRung_length]), trackRung_nodup φ q hq, ?_⟩
  intro i j hi hj
  rw [trackRung_length, pathLength] at hi hj
  simp only [trackRung, List.getElem_ofFn]
  exact φ.map_adj_iff.trans (lineGraph_trackEdgeAt_adj_iff H q hq.nodup _ ⟨i, hi⟩ ⟨j, hj⟩)

/-- A path of `G` whose vertices are the vertices given to the edges of a track `q` has exactly
`pathLength q` vertices. -/
theorem rung_length_eq_pathLength {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q)
    (R : List V) (hR : IsPathList G R) (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q)) :
    R.length = pathLength q := by
  rw [← trackRung_length φ q hq]
  exact ((List.perm_ext_iff_of_nodup hR.nodup (trackRung_nodup φ q hq)).mpr fun x =>
    (Set.ext_iff.mp hRset x).trans (mem_trackRung_iff φ hq).symm).length_eq

/-- Two tracks with no common edge have disjoint rungs. -/
theorem trackRung_disjoint {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {q q' : List W} (hq : IsTrackList H q) (hq' : IsTrackList H q')
    (hdisj : Disjoint (trackEdges q) (trackEdges q')) :
    ∀ w ∈ trackRung φ q hq, w ∉ trackRung φ q' hq' := by
  intro w hw hw'
  obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hq).mp hw
  exact Set.disjoint_left.mp hdisj heq
    ((apply_mem_edgeImage_iff he).mp ((mem_trackRung_iff φ hq').mp hw'))

/-! ### The ends of the rung -/

section Ends

variable {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}

/-- The vertex of `G` corresponding under `φ` to the first edge of the track `q`. -/
@[expose] def firstRungVertex (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q)
    (h : 2 ≤ q.length) : V :=
  (φ ⟨firstTrackEdge q h, hq.firstTrackEdge_mem h⟩ : V)

/-- The vertex of `G` corresponding under `φ` to the last edge of the track `q`. -/
@[expose] def lastRungVertex (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q)
    (h : 2 ≤ q.length) : V :=
  (φ ⟨lastTrackEdge q h, hq.lastTrackEdge_mem h⟩ : V)

/-- The vertex of the first edge lies on the rung of the track. -/
theorem firstRungVertex_mem (φ : H.lineGraph ≃g G.induce K) {q : List W} (hq : IsTrackList H q)
    (h : 2 ≤ q.length) : firstRungVertex φ q hq h ∈ trackRung φ q hq :=
  (mem_trackRung_iff φ hq).mpr ⟨_, _, firstTrackEdge_mem_trackEdges h, rfl⟩

/-- The vertex of the last edge lies on the rung of the track. -/
theorem lastRungVertex_mem (φ : H.lineGraph ≃g G.induce K) {q : List W} (hq : IsTrackList H q)
    (h : 2 ≤ q.length) : lastRungVertex φ q hq h ∈ trackRung φ q hq :=
  (mem_trackRung_iff φ hq).mpr ⟨_, _, lastTrackEdge_mem_trackEdges h, rfl⟩

variable {φ : H.lineGraph ≃g G.induce K} {q : List W} {a b : W}

/-- The vertex given to an edge of a track from `a` is the first vertex of the rung exactly when the
edge contains `a`. -/
theorem apply_eq_firstRungVertex_iff (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) {e : Sym2 W}
    (he : e ∈ H.edgeSet) (heq : e ∈ trackEdges q) :
    (φ ⟨e, he⟩ : V) = firstRungVertex φ q hq.isTrackList h ↔ a ∈ e :=
  ⟨fun hv => edge_eq_of_apply_eq φ he _ hv ▸ hq.mem_firstTrackEdge h,
    fun ha => apply_eq_of_edge_eq φ he _ (hq.edge_eq_firstTrackEdge h heq ha)⟩

/-- The vertex given to an edge of a track to `b` is the last vertex of the rung exactly when the
edge contains `b`. -/
theorem apply_eq_lastRungVertex_iff (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) {e : Sym2 W}
    (he : e ∈ H.edgeSet) (heq : e ∈ trackEdges q) :
    (φ ⟨e, he⟩ : V) = lastRungVertex φ q hq.isTrackList h ↔ b ∈ e :=
  ⟨fun hv => edge_eq_of_apply_eq φ he _ hv ▸ hq.mem_lastTrackEdge h,
    fun hb => apply_eq_of_edge_eq φ he _ (hq.edge_eq_lastTrackEdge h heq hb)⟩

/-- A vertex of the rung of a track from `a` lies in the clique at `a` exactly when it is the first
vertex of the rung. -/
theorem mem_star_iff_eq_firstRungVertex (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) {x : V}
    (hx : x ∈ trackRung φ q hq.isTrackList) :
    x ∈ vertexStar φ a ↔ x = firstRungVertex φ q hq.isTrackList h := by
  obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hx
  rw [apply_mem_vertexStar_iff he, apply_eq_firstRungVertex_iff hq h he heq]

/-- A vertex of the rung of a track to `b` lies in the clique at `b` exactly when it is the last
vertex of the rung. -/
theorem mem_star_iff_eq_lastRungVertex (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) {x : V}
    (hx : x ∈ trackRung φ q hq.isTrackList) :
    x ∈ vertexStar φ b ↔ x = lastRungVertex φ q hq.isTrackList h := by
  obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hx
  rw [apply_mem_vertexStar_iff he, apply_eq_lastRungVertex_iff hq h he heq]

/-- The clique at a vertex off a list `q` misses the vertices given to the edges of `q`. -/
theorem disjoint_vertexStar_edgeImage (φ : H.lineGraph ≃g G.induce K) (ha : a ∉ q) :
    Disjoint (vertexStar φ a) (edgeImage φ (trackEdges q)) :=
  disjoint_edgeImage φ (Set.disjoint_left.mpr fun _ he heq =>
    ha (ends_mem_of_mem_trackEdges heq he.2))

/-- The clique at the first end of a track meets the rung in the first vertex of the rung only. -/
theorem star_inter_trackRung_first (φ : H.lineGraph ≃g G.induce K)
    (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) :
    vertexStar φ a ∩ {x : V | x ∈ trackRung φ q hq.isTrackList} =
      {firstRungVertex φ q hq.isTrackList h} := by
  have hmem := firstRungVertex_mem φ hq.isTrackList h
  exact Set.Subset.antisymm (fun x hx => (mem_star_iff_eq_firstRungVertex hq h hx.2).mp hx.1)
    (Set.singleton_subset_iff.mpr ⟨(mem_star_iff_eq_firstRungVertex hq h hmem).mpr rfl, hmem⟩)

/-- The clique at the last end of a track meets the rung in the last vertex of the rung only. -/
theorem star_inter_trackRung_last (φ : H.lineGraph ≃g G.induce K)
    (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) :
    vertexStar φ b ∩ {x : V | x ∈ trackRung φ q hq.isTrackList} =
      {lastRungVertex φ q hq.isTrackList h} := by
  have hmem := lastRungVertex_mem φ hq.isTrackList h
  exact Set.Subset.antisymm (fun x hx => (mem_star_iff_eq_lastRungVertex hq h hx.2).mp hx.1)
    (Set.singleton_subset_iff.mpr ⟨(mem_star_iff_eq_lastRungVertex hq h hmem).mpr rfl, hmem⟩)

/-- The rung of a track with at least two vertices is a path from the vertex of its first edge to
the vertex of its last edge. -/
theorem trackRung_isPathFrom_ends (φ : H.lineGraph ≃g G.induce K) (hq : IsTrackFrom H q a b)
    (h : 2 ≤ q.length) :
    IsPathFrom G (trackRung φ q hq.isTrackList)
      (firstRungVertex φ q hq.isTrackList h) (lastRungVertex φ q hq.isTrackList h) := by
  have hlen : (trackRung φ q hq.isTrackList).length = q.length - 1 := trackRung_length ..
  convert IsPathList.isPathFrom (trackRung_isPathList φ q hq.isTrackList
    (by rw [pathLength]; omega))
  using 1
  · exact (trackRung_getElem φ q hq.isTrackList 0 _ (by omega)
      (hq.isTrackList.firstTrackEdge_mem h)).symm
  symm
  rw [trackRung_getElem φ q hq.isTrackList _ _ (by omega)
    (hq.isTrackList.trackEdge_mem_edgeSet _ (by omega)),
    apply_eq_lastRungVertex_iff hq h _ ⟨_, by omega, rfl⟩]
  exact Sym2.mem_iff.mpr
    (Or.inr ((hq.getElem_last (by omega)).symm.trans (getElem_congr_idx (by omega))))

/-- Let `p` and `q` be tracks from `a` to `b` with no common edge that meet only at `a` and `b`.
Then the only edges between their rungs join the two first vertices and the two last vertices. -/
theorem adj_trackRung_iff {p : List W} (hp : IsTrackFrom H p a b) (hq : IsTrackFrom H q a b)
    (hp2 : 2 ≤ p.length) (hq2 : 2 ≤ q.length) (hdisj : Disjoint (trackEdges p) (trackEdges q))
    (hmeet : ∀ z ∈ p, z ∈ q → z = a ∨ z = b) :
    JoinedAtEnds G (trackRung φ p hp.isTrackList) (firstRungVertex φ p hp.isTrackList hp2)
      (lastRungVertex φ p hp.isTrackList hp2) (trackRung φ q hq.isTrackList)
      (firstRungVertex φ q hq.isTrackList hq2) (lastRungVertex φ q hq.isTrackList hq2) := by
  intro x hx y hy
  obtain ⟨e, he, hep, rfl⟩ := (mem_trackRung_iff φ hp.isTrackList).mp hx
  obtain ⟨f, hf, hfq, rfl⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hy
  rw [adj_iff_edges_meet φ, apply_eq_firstRungVertex_iff hp hp2 he hep,
    apply_eq_firstRungVertex_iff hq hq2 hf hfq, apply_eq_lastRungVertex_iff hp hp2 he hep,
    apply_eq_lastRungVertex_iff hq hq2 hf hfq]
  constructor
  · rintro ⟨-, z, hze, hzf⟩
    rcases hmeet z (ends_mem_of_mem_trackEdges hep hze) (ends_mem_of_mem_trackEdges hfq hzf)
      with rfl | rfl
    exacts [Or.inl ⟨hze, hzf⟩, Or.inr ⟨hze, hzf⟩]
  · intro h
    refine ⟨fun hef : e = f => Set.disjoint_left.mp hdisj hep (hef ▸ hfq), ?_⟩
    rcases h with h | h
    exacts [⟨a, h⟩, ⟨b, h⟩]

end Ends

end PaperLib.PerfectGraph
