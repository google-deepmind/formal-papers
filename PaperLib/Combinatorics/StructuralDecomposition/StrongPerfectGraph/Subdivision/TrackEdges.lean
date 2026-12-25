/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# The edges of a track

The edges of a track are the pairs of consecutive entries. This file describes the edges of a list
that is built from smaller ones, relates the vertices of a track to its edges, and collects facts
about the first and the last edge.

## Main definitions

* `firstTrackEdge`, `lastTrackEdge`: the first and the last edge of a track

## Main results

* `trackEdges_cons_cons`, `trackEdges_append_cons`, `trackEdges_reverse`, `trackEdges_map`: the
  edges of a list
* `IsTrackFrom.eq_or_eq_or_mem_interior`: a vertex of a track is an end or an internal vertex
* `exists_two_neighbours_of_mem_interior`: an internal vertex of a track lies in exactly two edges
* `IsTrackList.disjoint_trackEdges_of_meet`: two tracks that meet in one vertex have no common edge
* `disjoint_trackEdges_of_common_ends`: two tracks that meet only in their ends have no common edge
* `IsTrackFrom.edge_eq_firstTrackEdge`, `IsTrackFrom.edge_eq_lastTrackEdge`: the only edge of a
  track that contains an end is the first or the last edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {q : List W} {a b w : W}

/-! ### The edges of a list -/

/-- Both ends of an edge of a list are entries of the list. -/
theorem ends_mem_of_mem_trackEdges {e : Sym2 W} (he : e ∈ trackEdges q) {z : W} (hz : z ∈ e) :
    z ∈ q := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact List.getElem_mem _

/-- If `ab` is an edge of a list, then `a` and `b` are entries of the list. -/
theorem mem_of_mem_trackEdges (h : s(a, b) ∈ trackEdges q) : a ∈ q ∧ b ∈ q :=
  ⟨ends_mem_of_mem_trackEdges h (Sym2.mem_mk_left a b),
    ends_mem_of_mem_trackEdges h (Sym2.mem_mk_right a b)⟩

/-- Every edge of a track of `H` is an edge of `H`. -/
theorem IsTrackList.trackEdges_subset_edgeSet (hq : IsTrackList H q) :
    trackEdges q ⊆ H.edgeSet := by
  rintro e ⟨i, hi, rfl⟩
  exact hq.adj i hi

/-- A list with one entry has no edges. -/
theorem trackEdges_singleton (a : W) : trackEdges [a] = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, hi, _⟩ => by simp at hi

/-- The edges of a list that starts with `a, b` are the edge `ab` and the edges of the list without
`a`. -/
theorem trackEdges_cons_cons (a b : W) (l : List W) :
    trackEdges (a :: b :: l) = insert s(a, b) (trackEdges (b :: l)) := by
  ext e
  constructor
  · rintro ⟨_ | i, hi, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩

/-- If a list starts with `w`, then `uw` is an edge of the list with `u` put in front. -/
theorem mem_trackEdges_cons_of_head? {u : W} (h : q.head? = some w) :
    s(u, w) ∈ trackEdges (u :: q) := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp h
  exact trackEdges_cons_cons u w l ▸ Or.inl rfl

/-- The only edge of the list `[a, b]` is `ab`. -/
theorem trackEdges_pair (a b : W) : trackEdges [a, b] = {s(a, b)} := by
  rw [trackEdges_cons_cons, trackEdges_singleton, insert_empty_eq]

/-- The edges of the list `[a, b, c]` are `ab` and `bc`. -/
theorem trackEdges_triple (a b c : W) : trackEdges [a, b, c] = {s(a, b), s(b, c)} := by
  rw [trackEdges_cons_cons, trackEdges_pair]

/-- An entry `z` cuts a list into two parts that both contain `z`. The edges of the list are the
edges of the two parts. -/
theorem trackEdges_append_cons (l t : List W) (z : W) :
    trackEdges (l ++ z :: t) = trackEdges (l ++ [z]) ∪ trackEdges (z :: t) := by
  induction l with
  | nil => simp [trackEdges_singleton]
  | cons x l ih =>
    cases l with
    | nil => simp [trackEdges_cons_cons, trackEdges_singleton]
    | cons y l =>
      simp only [List.cons_append, trackEdges_cons_cons] at ih ⊢
      rw [ih, Set.insert_union]

/-- Putting `u` in front of a list from `a` to `b` and `v` behind it adds the edges `ua` and `bv`.
-/
theorem trackEdges_cons_concat {u v : W} (ha : q.head? = some a) (hb : q.getLast? = some b) :
    trackEdges (u :: (q ++ [v])) = insert s(u, a) (insert s(b, v) (trackEdges q)) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hb
  rw [List.cons_append, trackEdges_cons_cons, ← List.cons_append, hl, List.append_assoc,
    List.singleton_append, trackEdges_append_cons, trackEdges_pair, Set.union_singleton]

/-- A list and its reverse have the same edges. -/
theorem trackEdges_reverse (q : List W) : trackEdges q.reverse = trackEdges q := by
  induction q with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [trackEdges_cons_cons, ← ih, List.reverse_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, trackEdges_append_cons, trackEdges_pair, Set.union_singleton,
        Sym2.eq_swap]

/-- The edges of the image of a list are the images of its edges. -/
theorem trackEdges_map {W' : Type*} (f : W → W') (q : List W) :
    trackEdges (q.map f) = Sym2.map f '' trackEdges q := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i + 1 < q.length := by simpa using hi
    exact ⟨s(q[i]'(by omega), q[i + 1]'hi'), ⟨i, hi', rfl⟩, by simp [List.getElem_map]⟩
  · rintro ⟨g, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, by simpa using hi, by simp [List.getElem_map]⟩

/-- The edges of a piece of a list are edges of the list. -/
theorem trackEdges_slice_subset (q : List W) {i j : ℕ} (hj : j < q.length) (hij : i ≤ j) :
    trackEdges ((q.drop i).take (j - i + 1)) ⊆ trackEdges q := by
  rintro e ⟨k, hk, rfl⟩
  have hlen := length_slice q hij hj
  refine ⟨i + k, by omega, ?_⟩
  rw [getElem_slice q (by omega), getElem_slice q hk]
  congr 2

/-! ### The vertices of a track -/

/-- A single edge is a track. -/
theorem isTrackFrom_pair (hab : H.Adj a b) : IsTrackFrom H [a, b] a b :=
  ⟨isTrackList_iff_isChain.mpr ⟨by simp, by simp [hab.ne], by simp [hab]⟩, rfl, rfl⟩

/-- Two edges with a common vertex and distinct other ends form a track. -/
theorem isTrackFrom_triple {c : W} (h1 : H.Adj a b) (h2 : H.Adj b c) (hac : a ≠ c) :
    IsTrackFrom H [a, b, c] a c :=
  ⟨isTrackList_iff_isChain.mpr ⟨by simp, by simp [h1.ne, h2.ne, hac], by simp [h1, h2]⟩, rfl, rfl⟩

/-- The first vertex of a track from `a` is `a`. -/
theorem IsTrackFrom.getElem_zero (h : IsTrackFrom H q a b) (hlen : 0 < q.length) : q[0]'hlen = a :=
  getElem_zero_of_head? h.head?_eq hlen

/-- The last vertex of a track to `b` is `b`. -/
theorem IsTrackFrom.getElem_last (h : IsTrackFrom H q a b) (hlen : 0 < q.length) :
    q[q.length - 1]'(by omega) = b :=
  getElem_last_of_getLast? h.getLast?_eq hlen

/-- The second vertex of a track to `b` with two vertices is `b`. -/
theorem IsTrackFrom.getElem_one_of_length_two (h : IsTrackFrom H q a b) (hlen : q.length = 2) :
    q[1]'(by omega) = b :=
  (getElem_congr_idx (by omega)).trans (h.getElem_last (by omega))

/-- Every vertex of a track is one of its two ends or an internal vertex. -/
theorem IsTrackFrom.eq_or_eq_or_mem_interior (hq : IsTrackFrom H q a b) (hw : w ∈ q) :
    w = a ∨ w = b ∨ w ∈ interior q :=
  eq_or_eq_or_mem_interior_of_ends hq.head?_eq hq.getLast?_eq hw

/-- A vertex of a track that is not an internal vertex is one of the two ends. -/
theorem IsTrackFrom.eq_or_eq_of_notMem_interior (hq : IsTrackFrom H q a b) (hw : w ∈ q)
    (hint : w ∉ interior q) : w = a ∨ w = b :=
  (hq.eq_or_eq_or_mem_interior hw).imp_right (·.resolve_right hint)

/-- If neither end of an edge of a track is an internal vertex of that track, then the track
has exactly two vertices. -/
theorem track_edge_len_two (q : List W) (i : ℕ) (hi : i + 1 < q.length)
    (h1 : q[i]'(by omega) ∉ interior q) (h2 : q[i + 1]'hi ∉ interior q) : q.length = 2 := by
  by_contra hne
  rcases i with _ | j
  · exact h2 (getElem_mem_interior (k := 0 + 1) (by omega) (by omega))
  · exact h1 (getElem_mem_interior (k := j + 1) (by omega) (by omega))

/-- A track has at least two vertices exactly when its two ends are distinct. -/
theorem IsTrackFrom.two_le_length_iff (h : IsTrackFrom H q a b) : 2 ≤ q.length ↔ a ≠ b := by
  have h0 : 0 < q.length := List.length_pos_of_ne_nil h.ne_nil
  rw [← h.getElem_zero h0, ← h.getElem_last h0, Ne, h.nodup.getElem_inj_iff]
  omega

/-- A track has at least one edge exactly when its two ends are distinct. -/
theorem IsTrackFrom.one_le_pathLength_iff (h : IsTrackFrom H q a b) :
    1 ≤ pathLength q ↔ a ≠ b := by
  rw [← h.two_le_length_iff, pathLength]
  omega

/-- The only edge of a track from `a` to `b` of length one is `ab`. -/
theorem IsTrackFrom.trackEdges_eq_singleton_of_length_one (h : IsTrackFrom H q a b)
    (hlen : pathLength q = 1) : trackEdges q = {s(a, b)} := by
  obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp
    (show q.length = 2 by simp only [pathLength] at hlen; omega)
  obtain rfl : u = a := by simpa using h.head?_eq
  obtain rfl : v = b := by simpa using h.getLast?_eq
  exact trackEdges_pair u v

/-- A track with distinct ends that does not use the edge between them has at least three vertices.
-/
theorem IsTrackFrom.three_le_length_of_notMem (h : IsTrackFrom H q a b) (hab : a ≠ b)
    (he : s(a, b) ∉ trackEdges q) : 3 ≤ q.length := by
  have h2 := h.two_le_length_iff.mpr hab
  by_contra hc
  rw [h.trackEdges_eq_singleton_of_length_one (by simp only [pathLength]; omega)] at he
  exact he (Set.mem_singleton _)

/-- A track with at least three vertices has no edge that joins its two ends. -/
theorem IsTrackFrom.ends_edge_notMem (h : IsTrackFrom H q a b) (h3 : 3 ≤ q.length) :
    s(a, b) ∉ trackEdges q := by
  rintro ⟨i, hi, he⟩
  rw [← h.getElem_zero (by omega), ← h.getElem_last (by omega), Sym2.eq_iff] at he
  simp only [h.nodup.getElem_inj_iff] at he
  omega

/-! ### The edges of a track at a vertex -/

/-- Every vertex of a track with at least two vertices is an end of one of its edges. -/
theorem exists_mem_trackEdges_of_mem (h2 : 2 ≤ q.length) (hw : w ∈ q) :
    ∃ e ∈ trackEdges q, w ∈ e := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
  rcases k with _ | k
  · exact ⟨_, ⟨0, h2, rfl⟩, Sym2.mem_mk_left _ _⟩
  · exact ⟨_, ⟨k, hk, rfl⟩, Sym2.mem_mk_right _ _⟩

/-- If every edge of a track with at least two vertices is an edge of a second track, then every
vertex of the first track lies on the second. -/
theorem mem_of_trackEdges_subset {q' : List W} (h2 : 2 ≤ q.length)
    (hsub : trackEdges q ⊆ trackEdges q') (hw : w ∈ q) : w ∈ q' :=
  have ⟨_, he, hwe⟩ := exists_mem_trackEdges_of_mem h2 hw
  ends_mem_of_mem_trackEdges (hsub he) hwe

/-- An internal vertex `w` of a track has two neighbours `x` and `y` on it. The edges of the track
at `w` are `wx` and `wy`. -/
theorem exists_two_neighbours_of_mem_interior (hnd : q.Nodup) (hw : w ∈ interior q) :
    ∃ x y, x ≠ y ∧ ∀ z, s(w, z) ∈ trackEdges q ↔ z = x ∨ z = y := by
  obtain ⟨i, _, h1, hj, rfl⟩ := mem_interior_iff_exists_getElem.mp hw
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine ⟨q[j], q[j + 2], hnd.getElem_inj_iff.not.mpr (by omega), fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · obtain rfl := hnd.getElem_inj_iff.mp h
      exact Or.inr rfl
    · obtain rfl : j = i := Nat.succ_injective (hnd.getElem_inj_iff.mp h)
      exact Or.inl rfl
  · rintro (rfl | rfl)
    exacts [⟨j, by omega, Sym2.eq_swap⟩, ⟨j + 1, hj, rfl⟩]

/-- An internal vertex of a track lies in two edges of the track. -/
theorem exists_two_edges_of_mem_interior (hnd : q.Nodup) (hw : w ∈ interior q) :
    ∃ e ∈ trackEdges q, ∃ f ∈ trackEdges q, e ≠ f ∧ w ∈ e ∧ w ∈ f := by
  obtain ⟨x, y, hxy, h⟩ := exists_two_neighbours_of_mem_interior hnd hw
  exact ⟨_, (h x).mpr (Or.inl rfl), _, (h y).mpr (Or.inr rfl),
    fun he => hxy (Sym2.congr_right.mp he), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- A vertex that lies in two different edges of a track is an internal vertex of the track. -/
theorem mem_interior_of_two_edges (hnd : q.Nodup) {e f : Sym2 W} (he : e ∈ trackEdges q)
    (hf : f ∈ trackEdges q) (hef : e ≠ f) (hwe : w ∈ e) (hwf : w ∈ f) : w ∈ interior q := by
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := hf
  rw [mem_interior_iff_exists_getElem]
  grind [List.Nodup.getElem_inj_iff]

/-! ### Comparing two tracks -/

/-- Every edge of a graph has an end other than a given vertex. -/
theorem exists_mem_ne_of_mem_edgeSet {e : Sym2 W} (he : e ∈ H.edgeSet) (w : W) :
    ∃ z ∈ e, z ≠ w := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x = w
    · exact ⟨y, Sym2.mem_mk_right x y, fun hy => he.ne (hx.trans hy.symm)⟩
    · exact ⟨x, Sym2.mem_mk_left x y, hx⟩

/-- Two tracks that meet in at most the vertex `w` have no common edge. -/
theorem IsTrackList.disjoint_trackEdges_of_meet {p : List W} (hp : IsTrackList H p)
    (hmeet : ∀ z ∈ p, z ∈ q → z = w) : Disjoint (trackEdges p) (trackEdges q) := by
  rw [Set.disjoint_left]
  intro e hep heq
  obtain ⟨z, hz, hzw⟩ := exists_mem_ne_of_mem_edgeSet (hp.trackEdges_subset_edgeSet hep) w
  exact hzw (hmeet z (ends_mem_of_mem_trackEdges hep hz) (ends_mem_of_mem_trackEdges heq hz))

/-- If two tracks meet only in `a` and `b`, and the first one does not use the edge `ab`, then they
have no common edge. -/
theorem disjoint_trackEdges_of_common_ends {p : List W} (hp : p.Nodup)
    (hab : s(a, b) ∉ trackEdges p) (hmeet : ∀ z ∈ p, z ∈ q → z = a ∨ z = b) :
    Disjoint (trackEdges p) (trackEdges q) := by
  refine Set.disjoint_left.mpr ?_
  rintro e hep heq
  have hends : ∀ z ∈ e, z ∈ s(a, b) := fun z hz => Sym2.mem_iff.mpr
    (hmeet z (ends_mem_of_mem_trackEdges hep hz) (ends_mem_of_mem_trackEdges heq hz))
  obtain ⟨i, hi, rfl⟩ := id hep
  exact hab ((Sym2.mem_and_mem_iff (hp.getElem_inj_iff.not.mpr (by omega : i ≠ i + 1))).mp
    ⟨hends _ (Sym2.mem_mk_left _ _), hends _ (Sym2.mem_mk_right _ _)⟩ ▸ hep)

/-! ### The first and the last edge of a track -/

/-- The first edge of a track `q` with at least two vertices, joining `q[0]` and `q[1]`. -/
@[expose] def firstTrackEdge (q : List W) (h : 2 ≤ q.length) : Sym2 W :=
  s(q[0]'(by omega), q[1]'(by omega))

/-- The last edge of a track `q` with at least two vertices, joining its final two vertices. -/
@[expose] def lastTrackEdge (q : List W) (h : 2 ≤ q.length) : Sym2 W :=
  s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega))

/-- The first edge of a track is one of its edges. -/
theorem firstTrackEdge_mem_trackEdges (h : 2 ≤ q.length) : firstTrackEdge q h ∈ trackEdges q :=
  ⟨0, by omega, rfl⟩

/-- The last edge of a track is one of its edges. -/
theorem lastTrackEdge_mem_trackEdges (h : 2 ≤ q.length) : lastTrackEdge q h ∈ trackEdges q :=
  ⟨q.length - 2, by omega, congrArg (fun x => s(_, x)) (getElem_congr_idx (by omega))⟩

/-- The first edge of a track is an edge of the graph. -/
theorem IsTrackList.firstTrackEdge_mem (hq : IsTrackList H q) (h : 2 ≤ q.length) :
    firstTrackEdge q h ∈ H.edgeSet :=
  hq.trackEdges_subset_edgeSet (firstTrackEdge_mem_trackEdges h)

/-- The last edge of a track is an edge of the graph. -/
theorem IsTrackList.lastTrackEdge_mem (hq : IsTrackList H q) (h : 2 ≤ q.length) :
    lastTrackEdge q h ∈ H.edgeSet :=
  hq.trackEdges_subset_edgeSet (lastTrackEdge_mem_trackEdges h)

/-- The first edge of a track from `a` contains `a`. -/
theorem IsTrackFrom.mem_firstTrackEdge (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) :
    a ∈ firstTrackEdge q h :=
  Sym2.mem_iff.mpr (Or.inl (hq.getElem_zero (by omega)).symm)

/-- The last edge of a track to `b` contains `b`. -/
theorem IsTrackFrom.mem_lastTrackEdge (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) :
    b ∈ lastTrackEdge q h :=
  Sym2.mem_iff.mpr (Or.inr (hq.getElem_last (by omega)).symm)

/-- The only edge of a track from `a` that contains `a` is its first edge. -/
theorem IsTrackFrom.edge_eq_firstTrackEdge (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length)
    {e : Sym2 W} (he : e ∈ trackEdges q) (ha : a ∈ e) : e = firstTrackEdge q h := by
  obtain ⟨k, hk, rfl⟩ := he
  obtain rfl : k = 0 := by
    rw [← hq.getElem_zero (by omega), Sym2.mem_iff, hq.nodup.getElem_inj_iff,
      hq.nodup.getElem_inj_iff] at ha
    omega
  rfl

/-- The only edge of a track to `b` that contains `b` is its last edge. -/
theorem IsTrackFrom.edge_eq_lastTrackEdge (hq : IsTrackFrom H q a b) (h : 2 ≤ q.length) {e : Sym2 W}
    (he : e ∈ trackEdges q) (hb : b ∈ e) : e = lastTrackEdge q h := by
  obtain ⟨k, hk, rfl⟩ := he
  obtain rfl : k = q.length - 2 := by
    rw [← hq.getElem_last (by omega), Sym2.mem_iff, hq.nodup.getElem_inj_iff,
      hq.nodup.getElem_inj_iff] at hb
    omega
  exact congrArg (fun x => s(_, x)) (getElem_congr_idx (by omega))

/-- Two edges of a track that contain its first vertex are equal. -/
theorem IsTrackFrom.edge_eq_of_first_mem (hq : IsTrackFrom H q a b) {e f : Sym2 W}
    (he : e ∈ trackEdges q) (hf : f ∈ trackEdges q) (hae : a ∈ e) (haf : a ∈ f) : e = f :=
  have h2 : 2 ≤ q.length := by
    obtain ⟨i, hi, -⟩ := he
    omega
  (hq.edge_eq_firstTrackEdge h2 he hae).trans (hq.edge_eq_firstTrackEdge h2 hf haf).symm

/-- Two edges of a track that contain its last vertex are equal. -/
theorem IsTrackFrom.edge_eq_of_last_mem (hq : IsTrackFrom H q a b) {e f : Sym2 W}
    (he : e ∈ trackEdges q) (hf : f ∈ trackEdges q) (hbe : b ∈ e) (hbf : b ∈ f) : e = f :=
  have h2 : 2 ≤ q.length := by
    obtain ⟨i, hi, -⟩ := he
    omega
  (hq.edge_eq_lastTrackEdge h2 he hbe).trans (hq.edge_eq_lastTrackEdge h2 hf hbf).symm

/-- The first edge of `u :: (q ++ [v])` joins `u` to the first vertex of `q`. -/
theorem firstTrackEdge_cons_concat {u v : W} (hq : q.head? = some a) :
    firstTrackEdge (u :: (q ++ [v])) (by simp) = s(u, a) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hq
  rfl

/-- The last edge of `u :: (q ++ [v])` joins the last vertex of `q` to `v`. -/
theorem lastTrackEdge_cons_concat {u v : W} (hq : q.getLast? = some b) :
    lastTrackEdge (u :: (q ++ [v])) (by simp) = s(b, v) := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hq
  simp [lastTrackEdge, List.getElem_cons]

end PaperLib.PerfectGraph
