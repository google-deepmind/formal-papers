/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Joining a track to a track with no edge in `X`

This file shows that gluing a track whose only edge in `X` is its first edge, a track with no edge
in `X`, and one more edge in `X` gives a track of odd length. An even length would give a forbidden
even track.

## Main results

* `clean_join_odd`: gluing a marked track, a clean track and a marked edge gives an odd track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- The final vertex, with a bound proof suitable for calculations on track edges. -/
theorem last_vertex {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) : q[q.length -
        1]'(by have := List.length_pos_of_ne_nil hq.1.1; omega) = b := by
  have h := hq.2.2
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
      (by have := List.length_pos_of_ne_nil hq.1.1; omega)] at h
  exact Option.some_injective _ h

omit [Fintype W] [DecidableEq W] in
/-- Appending a new end creates the edge from the old end to the new one. -/
private theorem concat_last_edge {q : List W} {b : W} (hq : q ≠ [])
    (hb : q.getLast? = some b) (z : W) :
    s((q ++ [z])[(q ++ [z]).length - 2]'(by
        have := List.length_pos_of_ne_nil hq
        simp only [List.length_append, List.length_singleton]; omega),
      (q ++ [z])[(q ++ [z]).length - 1]'(by simp)) = s(b, z) := by
  have hpos := List.length_pos_of_ne_nil hq
  have hl : q[q.length - 1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
    exact Option.some_injective _ hb
  simp only [List.length_append, List.length_singleton]
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
    getElem_eq_of_index_eq q (by omega : q.length + 1 - 2 = q.length - 1) (by omega) (by omega),
    hl]
  simp

omit [Fintype W] [DecidableEq W] in
/-- The first edge is unchanged when a vertex is appended to a nontrivial track. -/
private theorem concat_first_edge {q : List W} (hq : 2 ≤ q.length) (z : W) :
    s((q ++ [z])[0]'(by simp only [List.length_append, List.length_singleton]; omega),
        (q ++ [z])[1]'(by simp only [List.length_append, List.length_singleton]; omega)) =
        s(q[0], q[1]) := by
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

omit [DecidableEq W] [Fintype W] in
/-- Every edge after appending one vertex is old or is the new last edge. -/
private theorem concat_edges {q : List W} {b : W} (hq : q ≠ [])
    (hb : q.getLast? = some b) (z : W) :
    trackEdges (q ++ [z]) ⊆ trackEdges q ∪ {s(b, z)} := by
  rintro e ⟨k, hk, rfl⟩
  have hlen : (q ++ [z]).length = q.length + 1 := by simp
  by_cases hkq : k + 1 < q.length
  · left
    refine ⟨k, hkq, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left hkq]
  · right
    rw [Set.mem_singleton_iff]
    rw [getElem_eq_of_index_eq (q ++ [z]) (by omega : k = (q ++ [z]).length - 2),
      getElem_eq_of_index_eq (q ++ [z]) (by omega : k + 1 = (q ++ [z]).length - 1)]
    exact concat_last_edge hq hb z

omit [DecidableEq W] [Fintype W] in
/-- Gluing at a common end uses only edges of the two tracks. -/
private theorem glue_edges {H : SimpleGraph W} {P R : List W} {a r b : W}
    (hP : IsTrackFrom H P a r) (hR : IsTrackFrom H R r b) :
    trackEdges (P ++ R.tail) ⊆ trackEdges P ∪ trackEdges R := by
  have hPpos := List.length_pos_of_ne_nil hP.1.1
  have hRpos := List.length_pos_of_ne_nil hR.1.1
  rintro e ⟨k, hk, rfl⟩
  have hlen : (P ++ R.tail).length = P.length + (R.length - 1) := by simp
  by_cases hkP : k + 1 < P.length
  · left
    refine ⟨k, hkP, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left hkP]
  · right
    by_cases hkP' : k < P.length
    · refine ⟨0, by omega, ?_⟩
      rw [List.getElem_append_left hkP', List.getElem_append_right (by omega),
        List.getElem_tail, getElem_eq_of_index_eq P (by omega : k = P.length - 1),
        last_vertex hP, track_head hR,
        getElem_eq_of_index_eq R (by omega : k + 1 - P.length + 1 = 0 + 1)]
      omega
    · refine ⟨k - P.length + 1, by omega, ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_tail, List.getElem_tail,
        getElem_eq_of_index_eq R
          (by omega : k + 1 - P.length + 1 = k - P.length + 1 + 1)]

omit [DecidableEq W] [Fintype W] in
/-- Let `P` be a track from `a` to `r` whose only edge in `X` is its first edge, let `R` be a track
from `r` to `b` with no edge in `X`, and let `bz` be an edge in `X` with `z` off both tracks. If `P`
and `R` meet only at `r` and there is no even track between edges of `X`, then the total length of
`P`, `R` and `bz` is odd. Both tracks have an edge, so an even total would be at least four. -/
theorem clean_join_odd [Finite W] {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hnotrack : NoEvenTrackBetweenEdges H X) {P R : List W} {a r b z : W}
    (hP : IsTrackFrom H P a r) (hR : IsTrackFrom H R r b)
    (hPlen : 2 ≤ P.length) (hRlen : 2 ≤ R.length)
    (hcommon : ∀ w ∈ P, w ∈ R → w = r)
    (hzP : z ∉ P) (hzR : z ∉ R) (hclose : H.Adj b z)
    (hfirst : s(P[0], P[1]) ∈ X) (hlast : s(b, z) ∈ X)
    (hPclean : ∀ e ∈ trackEdges P, e ∈ X → e = s(P[0], P[1]))
    (hRclean : ∀ e ∈ trackEdges R, e ∉ X) :
    Odd (trackLength P + trackLength R + 1) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨hglue, hmem⟩ := isTrackFrom_append_tail
    H P R a r b hP hR hcommon
  have hz : z ∉ P ++ R.tail := by
    intro h
    rcases hmem z h with h | h
    · exact hzP h
    · exact hzR h
  have hq := isTrackFrom_concat hglue hclose hz
  have hlen : (P ++ R.tail ++ [z]).length = P.length + R.length := by
    simp only [List.length_append, List.length_tail, List.length_singleton]
    omega
  have hlength : trackLength (P ++ R.tail ++ [z]) = trackLength P + trackLength R + 1 := by
    unfold trackLength
    rw [hlen]
    omega
  have hfirsteq :
      s((P ++ R.tail ++ [z])[0]'(by rw [hlen]; omega),
        (P ++ R.tail ++ [z])[1]'(by rw [hlen]; omega)) = s(P[0], P[1]) := by
    rw [concat_first_edge (by simp only [List.length_append, List.length_tail]; omega),
        List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
  have hlasteq := concat_last_edge hglue.1.1 hglue.2.2 z
  apply Nat.not_even_iff_odd.mp
  intro heven
  have hlong : 5 ≤ (P ++ R.tail ++ [z]).length := by
    rw [Nat.even_iff, ← hlength, trackLength, hlen] at heven
    rw [hlen]
    omega
  apply hnotrack
  refine ⟨P ++ R.tail ++ [z], hlong, hq.1, hlength.symm ▸ heven,
    hfirsteq.symm ▸ hfirst, hlasteq.symm ▸ hlast, ?_⟩
  intro e he hnef hnel heX
  rcases concat_edges hglue.1.1 hglue.2.2 z he with he | he
  · rcases glue_edges hP hR he with he | he
    · exact hnef ((hPclean e he heX).trans hfirsteq.symm)
    · exact hRclean e he heX
  · exact hnel ((Set.mem_singleton_iff.mp he).trans hlasteq.symm)

end PaperLib.PerfectGraph
