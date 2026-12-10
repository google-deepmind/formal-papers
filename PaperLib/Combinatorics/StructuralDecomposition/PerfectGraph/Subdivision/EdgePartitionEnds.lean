/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Ends of partitioned edges

This file turns a partition of the edges at a vertex into a partition of its neighbours. It also
defines the kind of track sought by the theorem on partitioned edge stars, and builds one from a
middle track and three end edges.

## Main definitions

* `endsAt`: the far ends of a set of edges at a vertex
* `PartitionedEndTrack`: a track that leaves and enters through prescribed edge sets

## Main results

* `partitionedEndTrack_of_middle_track`: a middle track with three end edges gives such a track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The ends different from the named center of edges in `A`.  Loops cannot occur in a simple
graph, so membership in an incident-edge part later implies that these ends are different from
the center. -/
@[expose] def endsAt (c : W) (A : Set (Sym2 W)) : Set W := {x | s(c, x) ∈ A}

/-- A track of `H` whose first edge is in `A`, whose second edge is in `B`, and which ends at `d`
with last edge in `C`. -/
@[expose] def PartitionedEndTrack (H : SimpleGraph W) (d : W) (A B C : Set (Sym2 W)) : Prop :=
  ∃ (q : List W) (_hq : 3 ≤ q.length),
    IsTrackList H q ∧
    s(q[0], q[1]) ∈ A ∧ s(q[1], q[2]) ∈ B ∧
    q.getLast? = some d ∧ s(q[q.length - 2], q[q.length - 1]) ∈ C

omit [Fintype W] [DecidableEq W] in
/-- A part of a partition of the edges at `c` consists of edges at `c`. -/
theorem part_subset_incident {H : SimpleGraph W} {c : W} {A B : Set (Sym2 W)}
    (hpart : A ∪ B = incidentEdges H c) : A ⊆ incidentEdges H c := by
  intro e he
  rw [← hpart]
  exact Or.inl he

omit [DecidableEq W] [Fintype W] in
/-- A nonempty part has a nonempty set of far ends. -/
theorem endpoints_nonempty [Finite W] {H : SimpleGraph W} {c : W} {A B : Set (Sym2 W)}
    (hpart : A ∪ B = incidentEdges H c) (hA : A.Nonempty) : (endsAt c A).Nonempty := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨e, heA⟩ := hA
  have heI := part_subset_incident hpart heA
  obtain ⟨x, hex⟩ := Sym2.mem_iff_exists.mp heI.2
  exact ⟨x, by simpa [endsAt] using hex.symm ▸ heA⟩

omit [DecidableEq W] [Fintype W] in
/-- A far end of a part is adjacent to `c`. -/
theorem adj_of_mem_endpoints [Finite W] {H : SimpleGraph W} {c : W} {A B : Set (Sym2 W)}
    (hpart : A ∪ B = incidentEdges H c) {x : W} (hx : x ∈ endsAt c A) : H.Adj c x := by
  classical
  have := Fintype.ofFinite W
  rw [← SimpleGraph.mem_edgeSet]
  exact (part_subset_incident hpart hx).1

omit [DecidableEq W] [Fintype W] in
/-- A far end of a part is different from `c`. -/
theorem ne_center_of_mem_endpoints [Finite W] {H : SimpleGraph W} {c : W} {A B : Set (Sym2 W)}
    (hpart : A ∪ B = incidentEdges H c) {x : W} (hx : x ∈ endsAt c A) : x ≠ c := by
  classical
  have := Fintype.ofFinite W
  exact (adj_of_mem_endpoints hpart hx).ne'

omit [DecidableEq W] [Fintype W] in
/-- Every edge of a part is the center joined to a member of its endpoint set. -/
theorem exists_endpoint_of_mem [Finite W] {H : SimpleGraph W} {c : W} {A B : Set (Sym2 W)}
    (hpart : A ∪ B = incidentEdges H c) {e : Sym2 W} (he : e ∈ A) :
    ∃ x ∈ endsAt c A, e = s(c, x) := by
  classical
  have := Fintype.ofFinite W
  have heI := part_subset_incident hpart he
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp heI.2
  exact ⟨x, by simpa [endsAt, hx] using he, hx⟩

omit [Fintype W] [DecidableEq W] in
/-- Adding `x-c` at the front and `y-d` at the back of a track from `p` to `y` gives a track as in
`PartitionedEndTrack`. -/
theorem partitionedEndTrack_of_middle_track {H : SimpleGraph W} {c d x p y : W}
    {A B C : Set (Sym2 W)} {P : List W}
    (hP : IsTrackFrom H P p y) (hcP : c ∉ P) (hdP : d ∉ P) (hxP : x ∉ P)
    (hcne : c ≠ d) (hncd : ¬ H.Adj c d)
    (hxc : H.Adj x c) (hcp : H.Adj c p) (hyd : H.Adj y d)
    (hxA : s(x, c) ∈ A) (hpB : s(c, p) ∈ B) (hyC : s(y, d) ∈ C) :
    PartitionedEndTrack H d A B C := by
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  have hxd : x ≠ d := by
    intro h
    apply hncd
    rw [← h]
    exact hxc.symm
  have hP' : IsTrackFrom H (P ++ [d]) p d :=
    isTrackFrom_concat hP hyd hdP
  have hcP' : c ∉ P ++ [d] := by
    intro hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcP hc
    · exact hcne (List.eq_of_mem_singleton hc)
  have hR : IsTrackFrom H (c :: (P ++ [d])) c d :=
    isTrackFrom_cons hP' hcp hcP'
  have hxR : x ∉ c :: (P ++ [d]) := by
    intro hx
    rcases List.mem_cons.mp hx with hx | hx
    · exact hxc.ne hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hxP hx
      · exact hxd (List.eq_of_mem_singleton hx)
  let q : List W := x :: c :: (P ++ [d])
  have hq : IsTrackFrom H q x d :=
    isTrackFrom_cons hR hxc hxR
  have hqlen : q.length = P.length + 3 := by simp [q]
  have hq3 : 3 ≤ q.length := by omega
  have hp0 : P[0]'hPpos = p :=
    head_getElem hP.2.1 hPpos
  have hyLast : P[P.length - 1]'(by omega) = y :=
    last_getElem hP.2.2 hPpos
  refine ⟨q, hq3, hq.1, ?_, ?_, hq.2.2, ?_⟩
  · simpa [q] using hxA
  · have hsecond : q[2]'(by omega) = p := by
      simp only [q, List.getElem_cons_succ]
      rw [List.getElem_append_left hPpos, hp0]
    have hmiddle : q[1]'(by omega) = c := by rfl
    rw [hmiddle]
    convert hpB using 1
    exact congrArg (fun z => s(c, z)) hsecond
  · have hpen : q[q.length - 2]'(by omega) = y := by
      rw [geq q (by omega : q.length - 2 = (P.length - 1) + 2) (by omega) (by omega)]
      simp only [q, List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega : P.length - 1 < P.length), hyLast]
    have hlast : q[q.length - 1]'(by omega) = d := by
      rw [geq q (by omega : q.length - 1 = P.length + 2) (by omega) (by omega)]
      simp only [q, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega : P.length ≤ P.length)]
      simp
    simpa [hpen, hlast] using hyC

end PaperLib.PerfectGraph
