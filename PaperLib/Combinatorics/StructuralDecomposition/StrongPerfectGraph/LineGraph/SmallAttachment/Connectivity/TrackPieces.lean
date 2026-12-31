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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Pieces of tracks and their edges

The case analysis for a path attached to an appearance builds new tracks from pieces of old ones.
This file finds tracks that stop at the first edge in a given set of edges, so that the last edge is
the only one in the set.

## Main results

* `IsTrackFrom.exists_prefix_to_edge_set`: the piece of a track up to the first edge in a set
* `ConnectedSet.exists_track_to_edge_set`: a track from a set of vertices to a set of edges
* `IsBranch.exists_from_end`: a branch read from a given end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- If some edge of a track from `w` lies in the set `E`, then a first piece of the track has its
last edge in `E` and no other edge in `E`. -/
theorem IsTrackFrom.exists_prefix_to_edge_set {T : List W} {w c' : W} (hT : IsTrackFrom H T w c')
    {E : Set (Sym2 W)} (hE : ∃ e ∈ trackEdges T, e ∈ E) :
    ∃ (c : W) (P : List W), IsTrackFrom H P w c ∧ w ≠ c ∧ (∀ z ∈ P, z ∈ T) ∧
      trackEdges P ⊆ trackEdges T ∧ ∀ e ∈ trackEdges P, (e ∈ E ↔ c ∈ e) := by
  obtain ⟨l, x, y, r, rfl, hxy, hl⟩ := exists_first_trackEdge hE
  have hP : IsTrackFrom H (l ++ [x, y]) w y := by
    simpa using (IsTrackFrom.split (l := l ++ [x]) (by simpa using hT)).1
  have hPE : trackEdges (l ++ [x, y]) = trackEdges (l ++ [x]) ∪ {s(x, y)} := by
    rw [trackEdges_append_cons, trackEdges_pair]
  have hy : y ∉ l ++ [x] := fun h =>
    List.disjoint_of_nodup_append (l₂ := [y]) (by simpa using hP.nodup) h (by simp)
  refine ⟨y, l ++ [x, y], hP, hP.two_le_length_iff.mp (by simp), fun z hz => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto
  · rw [hPE, trackEdges_append_cons l (y :: r), trackEdges_cons_cons]
    exact Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · rw [hPE]
    rintro e (he | rfl)
    · exact iff_of_false (hl e he) fun h => hy (ends_mem_of_mem_trackEdges he h)
    · exact iff_of_true hxy (Sym2.mem_mk_right _ _)

/-- Let `S` be a connected set of vertices that meets the set `D`. Let `xy` be an edge in the set
`E` with both ends in `S` and with `x` outside `D`. Then there is a track inside `S` that meets `D`
only in its first vertex, and whose last edge is its only edge in `E`. -/
theorem ConnectedSet.exists_track_to_edge_set {S D : Set W} {E : Set (Sym2 W)}
    (hS : ConnectedSet H S) (hDS : (D ∩ S).Nonempty) {x y : W} (hxy : H.Adj x y) (hx : x ∈ S)
    (hy : y ∈ S) (hxD : x ∉ D) (hE : s(x, y) ∈ E) :
    ∃ (w c : W) (T : List W), w ∈ D ∧ IsTrackFrom H T w c ∧ w ≠ c ∧ (∀ z ∈ T, z ∈ S) ∧
      (∀ z ∈ T, z ∈ D → z = w) ∧ ∀ e ∈ trackEdges T, (e ∈ E ↔ c ∈ e) := by
  obtain ⟨w, c', T, hwD, hT, hTS, hTD, hTE⟩ : ∃ (w c' : W) (T : List W), w ∈ D ∧
      IsTrackFrom H T w c' ∧ (∀ z ∈ T, z ∈ S) ∧ (∀ z ∈ T, z ∈ D → z = w) ∧
      ∃ e ∈ trackEdges T, e ∈ E := by
    by_cases hyD : y ∈ D
    · exact ⟨y, x, [y, x], hyD, isTrackFrom_pair hxy.symm, by simp [hx, hy], by simp [hxD], s(y, x),
        (trackEdges_pair y x).ge rfl, Sym2.eq_swap ▸ hE⟩
    · obtain ⟨w, ⟨hwD, -⟩, b, hb, P, hP, hPS, hPD, hPb⟩ :=
        hS.exists_track_meeting_sets_only_at_ends (D ∩ S) {z | z = x ∨ z = y} hDS
          ⟨x, Or.inl rfl⟩ Set.inter_subset_right (by rintro z (rfl | rfl) <;> assumption)
      -- the other end `d` of the edge `xy` extends this track
      obtain ⟨d, hbd, hd, hdS, hdD, hbdE⟩ : ∃ d, H.Adj b d ∧ (d = x ∨ d = y) ∧ d ∈ S ∧ d ∉ D ∧
          s(b, d) ∈ E := by
        rcases hb with rfl | rfl
        exacts [⟨y, hxy, Or.inr rfl, hy, hyD, hE⟩,
          ⟨x, hxy.symm, Or.inl rfl, hx, hxD, Sym2.eq_swap ▸ hE⟩]
      exact ⟨w, d, P ++ [d], hwD, hP.concat hbd fun hc => hbd.ne' (hPb d hc hd),
        List.forall_mem_append.mpr ⟨hPS, by simp [hdS]⟩,
        List.forall_mem_append.mpr ⟨fun z hz hzD => hPD z hz ⟨hzD, hPS z hz⟩, by simp [hdD]⟩,
        s(b, d), (hP.trackEdges_append_tail (isTrackFrom_pair hbd)).ge
          (Or.inr ((trackEdges_pair b d).ge rfl)), hbdE⟩
  obtain ⟨c, P, hP, hwc, hPT, -, hPE⟩ := hT.exists_prefix_to_edge_set hTE
  exact ⟨w, c, P, hwD, hP, hwc, fun z hz => hTS z (hPT z hz), fun z hz => hTD z (hPT z hz), hPE⟩

/-- A branch through a vertex `c` that is not internal to it can be read so that it starts at `c`.
-/
theorem IsBranch.exists_from_end {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length) {c : W}
    (hcq : c ∈ q) (hc : c ∉ interior q) :
    ∃ (b : W) (Q : List W), IsBranch H Q ∧ IsTrackFrom H Q c b ∧ trackEdges Q = trackEdges q := by
  have hfrom := hq.isTrackList.isTrackFrom (by omega)
  rcases hfrom.eq_or_eq_of_notMem_interior hcq hc with rfl | rfl
  · exact ⟨_, q, hq, hfrom, rfl⟩
  · exact ⟨_, q.reverse, hq.reverse, hfrom.reverse, trackEdges_reverse q⟩

end PaperLib.PerfectGraph
