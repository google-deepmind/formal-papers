/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Tactic.TypeStar

/-!
# Rungs from the tracks of a subdivision

This file proves the facts behind the natural strip system of an appearance. Tracks meet only at
common branch-vertices, the first and last edges of a track are the only ones at its ends, and the
edges of one track, read in the appearance, form a rung of the strip for that track.

## Main results

* `trackRung_isUVRung`: a track gives a rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*}

/-- Both ends of an edge belonging to a track occur on the track. -/
theorem endpoints_mem_of_mem_trackEdges {q : List W} {e : Sym2 W}
    (he : e ∈ trackEdges q) {z : W} (hz : z ∈ e) : z ∈ q := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hz with h | h
  · rw [h]
    exact List.getElem_mem _
  · rw [h]
    exact List.getElem_mem _

/-- An edge at position `i` of a track is incident with the named first end exactly at
position zero. -/
theorem left_endpoint_mem_edge_iff {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b)
    (i : ℕ) (hi : i + 1 < q.length) :
    a ∈ s(q[i]'(by omega), q[i + 1]'hi) ↔ i = 0 := by
  have hpos : 0 < q.length := by
    simpa only [trackLength] using (show 0 < q.length from by omega)
  have hzero : q[0]'hpos = a := track_head hq hpos
  constructor
  · intro hmem
    rcases Sym2.mem_iff.mp hmem with h | h
    · have heq : q[i]'(by omega) = q[0]'hpos := h.symm.trans hzero.symm
      exact (hq.nodup.getElem_inj_iff).mp heq
    · have heq : q[i + 1]'hi = q[0]'hpos := h.symm.trans hzero.symm
      have : i + 1 = 0 := (hq.nodup.getElem_inj_iff).mp heq
      omega
  · rintro rfl
    rw [← hzero]
    exact Sym2.mem_mk_left _ _

/-- An edge at position `i` of a track is incident with the named last end exactly when it is
the final edge. -/
theorem right_endpoint_mem_edge_iff {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b)
    (i : ℕ) (hi : i + 1 < q.length) :
    b ∈ s(q[i]'(by omega), q[i + 1]'hi) ↔ i + 2 = q.length := by
  have hpos : 0 < q.length := by omega
  have hlast : q[q.length - 1]'(by omega) = b :=
    track_getLast hq hpos
  constructor
  · intro hmem
    rcases Sym2.mem_iff.mp hmem with h | h
    · have heq : q[i]'(by omega) = q[q.length - 1]'(by omega) := h.symm.trans hlast.symm
      have hind : i = q.length - 1 := (hq.nodup.getElem_inj_iff).mp heq
      omega
    · have heq : q[i + 1]'hi = q[q.length - 1]'(by omega) := h.symm.trans hlast.symm
      have hind : i + 1 = q.length - 1 := (hq.nodup.getElem_inj_iff).mp heq
      omega
  · intro hind
    have heq : q[i + 1]'hi = q[q.length - 1]'(by omega) :=
      getElem_eq_of_index_eq q (by omega) _ _
    rw [← hlast, ← heq]
    exact Sym2.mem_mk_right _ _

/-- A branch vertex `ι u` which lies on one subdivision track is one of that track's named
ends. -/
theorem range_mem_track_iff_end
    {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
    (hι : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hnew : ∀ u v : U, J.Adj u v → ∀ z ∈ trackInterior (T u v), z ∉ Set.range ι)
    {u p q : U} (hpq : J.Adj p q) (hmem : ι u ∈ T p q) : u = p ∨ u = q := by
  have hpos : 0 < (T p q).length := (htrack p q hpq).1.1 |> List.length_pos_of_ne_nil
  have hnint : ι u ∉ trackInterior (T p q) := fun hint =>
    hnew p q hpq (ι u) hint ⟨u, rfl⟩
  rcases mem_ends_of_notMem_interior
      hmem hnint hpos with hleft | hright
  · left
    apply hι
    rw [hleft, track_head (htrack p q hpq) hpos]
  · right
    apply hι
    rw [hright, track_getLast
      (htrack p q hpq) hpos]

/-- Two tracks for different edges of `J` can share a vertex only at the image of a common end of
those edges. -/
theorem common_vertex_of_distinct_tracks
    {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
    (hι : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hdisj : ∀ u v p q : U, J.Adj u v → J.Adj p q → s(u, v) ≠ s(p, q) →
      ∀ z ∈ trackInterior (T u v), z ∉ T p q)
    {u v p q : U} (huv : J.Adj u v) (hpq : J.Adj p q)
    (hne : s(u, v) ≠ s(p, q)) {z : W} (hzuv : z ∈ T u v) (hzpq : z ∈ T p q) :
    (u = p ∧ z = ι u) ∨ (u = q ∧ z = ι u) ∨
      (v = p ∧ z = ι v) ∨ (v = q ∧ z = ι v) := by
  have hposuv : 0 < (T u v).length :=
    List.length_pos_of_ne_nil (htrack u v huv).1.1
  have hpospq : 0 < (T p q).length :=
    List.length_pos_of_ne_nil (htrack p q hpq).1.1
  have hnintuv : z ∉ trackInterior (T u v) := fun hz =>
    hdisj u v p q huv hpq hne z hz hzpq
  have hnintpq : z ∉ trackInterior (T p q) := fun hz =>
    hdisj p q u v hpq huv (Ne.symm hne) z hz hzuv
  rcases mem_ends_of_notMem_interior
      hzuv hnintuv hposuv with hzU | hzV <;>
    rcases mem_ends_of_notMem_interior
      hzpq hnintpq hpospq with hzP | hzQ
  · left
    have hzu : z = ι u := hzU.trans (track_head (htrack u v huv) hposuv)
    have hzp : z = ι p := hzP.trans (track_head (htrack p q hpq) hpospq)
    exact ⟨hι (hzu.symm.trans hzp), hzu⟩
  · right; left
    have hzu : z = ι u := hzU.trans (track_head (htrack u v huv) hposuv)
    have hzq : z = ι q := hzQ.trans
      (track_getLast (htrack p q hpq) hpospq)
    exact ⟨hι (hzu.symm.trans hzq), hzu⟩
  · right; right; left
    have hzv : z = ι v := hzV.trans
      (track_getLast (htrack u v huv) hposuv)
    have hzp : z = ι p := hzP.trans (track_head (htrack p q hpq) hpospq)
    exact ⟨hι (hzv.symm.trans hzp), hzv⟩
  · right; right; right
    have hzv : z = ι v := hzV.trans
      (track_getLast (htrack u v huv) hposuv)
    have hzq : z = ι q := hzQ.trans
      (track_getLast (htrack p q hpq) hpospq)
    exact ⟨hι (hzv.symm.trans hzq), hzv⟩

/-- A vertex on a track rung lies in the end set of `w` if and only if it equals the vertex at the
unique track-edge index `k` incident to `w`. -/
private theorem trackRung_mem_end_iff
    {V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (L : List W) (hL : IsTrackList H L)
    (E : Set V) (w : W)
    (hE : ∀ z : V, z ∈ E ↔ ∃ e : H.edgeSet, w ∈ e.1 ∧ z = (phi e : V))
    {k : ℕ} (hk : k < (trackRung phi L hL).length)
    (hinc : ∀ j (hjT : j + 1 < L.length), w ∈ s(L[j]'(by omega), L[j + 1]'hjT) ↔ j = k)
    {y : V} (hy : (trackRung phi L hL)[k]'hk = y)
    (hnodup : (trackRung phi L hL).Nodup) :
    ∀ x ∈ trackRung phi L hL, x ∈ E ↔ x = y := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjT : j + 1 < L.length := by
    rw [trackRung_length] at hj
    simp only [trackLength] at hj
    omega
  have hedge : s(L[j]'(by omega), L[j + 1]'hjT) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hL j hjT
  have hvalue :
      (trackRung phi L hL)[j]'hj =
        (phi ⟨s(L[j]'(by omega), L[j + 1]'hjT), hedge⟩ : V) :=
    trackRung_getElem phi L hL j hj hjT hedge
  constructor
  · intro hxE
    obtain ⟨e, hew, heval⟩ := (hE _).mp hxE
    have heq : e = (⟨s(L[j]'(by omega), L[j + 1]'hjT), hedge⟩ : H.edgeSet) :=
      phi.injective (Subtype.ext (heval.symm.trans hvalue))
    have hjk : j = k := (hinc j hjT).mp (by rw [heq] at hew; exact hew)
    exact (getElem_eq_of_index_eq _ hjk _ _).trans hy
  · intro hxy
    have hjk : j = k := hnodup.getElem_inj_iff.mp (hxy.trans hy.symm)
    exact (hE _).mpr ⟨⟨s(L[j]'(by omega), L[j + 1]'hjT), hedge⟩, (hinc j hjT).mpr hjk, hvalue⟩

/-- Let `φ` be an isomorphism from `L(H)` to `G|K`, and let the tracks `T` subdivide `J`. If `S u v`
is the set of edges of the track for `uv` and `N r` is the set of edges at `ι r`, read through `φ`,
then the edges of the track for `uv`, in order, form a `uv`-rung. -/
theorem trackRung_isUVRung
    {V : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (iota : U → W) (T : U → U → List W)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (iota u) (iota v))
    (hlen : ∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v))
    (S : U → U → Set V) (N : U → Set V) {u v : U} (huv : J.Adj u v)
    (hS : ∀ z : V,
      z ∈ S u v ↔ z ∈ trackRung phi (T u v) (htrack u v huv).1)
    (hN : ∀ (r : U) (z : V),
      z ∈ N r ↔ ∃ e : H.edgeSet, iota r ∈ e.1 ∧ z = (phi e : V)) :
    IsUVRung G J S N u v (trackRung phi (T u v) (htrack u v huv).1) := by
  obtain ⟨s, t, hpath⟩ :=
    trackRung_exists_isPathFrom phi (T u v) (htrack u v huv).1 (hlen u v huv)
  have hRpos : 0 < (trackRung phi (T u v) (htrack u v huv).1).length := by
    rw [trackRung_length]
    exact hlen u v huv
  refine ⟨huv, s, t, hpath, fun x hx => (hS x).2 hx, ?_, ?_⟩
  · exact trackRung_mem_end_iff phi (T u v) (htrack u v huv).1 (N u) (iota u) (hN u) hRpos
      (left_endpoint_mem_edge_iff (htrack u v huv))
      (getElem_zero_of_head? hpath.head?_eq hRpos) hpath.nodup
  · exact trackRung_mem_end_iff phi (T u v) (htrack u v huv).1 (N v) (iota v) (hN v)
      (by omega)
      (fun j hjT => (right_endpoint_mem_edge_iff (htrack u v huv) j hjT).trans
        (by rw [trackRung_length, trackLength]; omega))
      (getElem_last_of_getLast? hpath.getLast?_eq hRpos) hpath.nodup

end PaperLib.PerfectGraph
