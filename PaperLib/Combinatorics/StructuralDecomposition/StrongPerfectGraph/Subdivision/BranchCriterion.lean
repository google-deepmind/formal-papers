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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# When a track is a branch

A branch is a maximal track whose interior vertices are not branch-vertices. Maximality refers to
all other tracks, so it is the hard clause to check. This file proves the criterion that is used in
practice: a track with at least one edge, both ends branch-vertices and no interior branch-vertex is
a branch. It rests on the fact that two tracks with the same ends, one using a subset of the edges
of the other, are equal.

## Main results

* `isBranch_of_ends`: the criterion

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {Z : Type*} {D : SimpleGraph Z}

/-- A track whose edges are all edges of a second track, and which starts at the same vertex,
agrees with it position by position. -/
private theorem getElem_eq_of_trackEdges_subset {t t' : List Z} (hnd : t.Nodup) (hnd' : t'.Nodup)
    (hpos : 0 < t.length) (hpos' : 0 < t'.length)
    (h0 : t[0]'hpos = t'[0]'hpos')
    (hsub : trackEdges t ⊆ trackEdges t') :
    ∀ (i : ℕ) (hi : i < t.length), ∃ hi' : i < t'.length, t[i]'hi = t'[i]'hi' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i with
    | 0 => exact ⟨hpos', h0⟩
    | (k + 1) =>
      obtain ⟨hk', hk⟩ := ih k (by omega) (by omega)
      obtain ⟨m, hm, hme⟩ := hsub ⟨k, hi, rfl⟩
      rcases Sym2.eq_iff.mp hme with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hkm : k = m := hnd'.getElem_inj_iff.mp (by rw [← hk, h1])
        subst hkm
        exact ⟨hm, h2⟩
      · exfalso
        have hkm : k = m + 1 := hnd'.getElem_inj_iff.mp (by rw [← hk, h1])
        have hmpos : 0 < k := by omega
        obtain ⟨hm', hmv⟩ := ih (k - 1) (by omega) (by omega)
        have hme' : t[k - 1]'(by omega) = t[k + 1]'hi := by
          rw [hmv, h2]
          exact getElem_eq_of_index_eq t' (by omega) hm' (by omega)
        have := hnd.getElem_inj_iff.mp hme'
        omega

/-- Two tracks with the same ends, one of whose edge sets contains the other's, are equal. -/
theorem eq_of_trackEdges_subset {t t' : List Z} {u v : Z}
    (ht : IsTrackFrom D t u v) (ht' : IsTrackFrom D t' u v)
    (hsub : trackEdges t ⊆ trackEdges t') : t = t' := by
  obtain ⟨⟨hne, hnd, -⟩, -, hlt⟩ := id ht
  obtain ⟨⟨hne', hnd', -⟩, -, hlt'⟩ := id ht'
  have hpos : 0 < t.length := List.length_pos_of_ne_nil hne
  have hpos' : 0 < t'.length := List.length_pos_of_ne_nil hne'
  have h0 : t[0]'hpos = t'[0]'hpos' := by
    rw [track_head ht hpos, track_head ht' hpos']
  have hL : t[t.length - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt
    exact Option.some_injective _ hlt
  have hL' : t'[t'.length - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt'
    exact Option.some_injective _ hlt'
  have hkey := getElem_eq_of_trackEdges_subset hnd hnd' hpos hpos' h0 hsub
  obtain ⟨hltidx, hval⟩ := hkey (t.length - 1) (by omega)
  have hlen : t.length = t'.length := by
    have : t'[t.length - 1]'hltidx = t'[t'.length - 1]'(by omega) := by rw [← hval, hL, hL']
    have := hnd'.getElem_inj_iff.mp this
    omega
  refine List.ext_getElem hlen ?_
  intro i hi hi'
  obtain ⟨hh, h⟩ := hkey i hi
  exact h

/-- **A track with branch-vertex ends and no branch-vertex inside is a branch.** -/
theorem isBranch_of_ends {t : List Z} {u v : Z} (ht : IsTrackFrom D t u v)
    (h2 : 2 ≤ t.length) (hint : ∀ x ∈ interior t, x ∉ branchVertices D)
    (hu : u ∈ branchVertices D) (hv : v ∈ branchVertices D) : IsBranch D t := by
  obtain ⟨⟨-, hnd, -⟩, hhd, hlt⟩ := id ht
  refine ⟨ht.1, hint, ?_⟩
  intro t' ht' hint' hsub hmem
  have hpos' : 0 < t'.length := List.length_pos_of_ne_nil ht'.1
  have hu' : u ∈ t' := hmem u (List.mem_of_mem_head? hhd)
  have hv' : v ∈ t' := hmem v (List.mem_of_mem_getLast? hlt)
  have huv : u ≠ v := by
    intro hcon
    have hpos : 0 < t.length := by omega
    have h0 : t[0]'hpos = u := track_head ht hpos
    have hL : t[t.length - 1]'(by omega) = v := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt
      exact Option.some_injective _ hlt
    have heq : t[0]'hpos = t[t.length - 1]'(by omega) := by rw [h0, hL, hcon]
    have := hnd.getElem_inj_iff.mp heq
    omega
  -- `t'` has at least two vertices, since it contains the two distinct vertices `u` and `v`
  have h2' : 2 ≤ t'.length := by
    by_contra hcon
    have hlen1 : t'.length = 1 := by omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen1
    simp only [List.mem_singleton] at hu' hv'
    exact huv (hu'.trans hv'.symm)
  have hb0 : ∀ w : Z, w ∈ t' → w ∈ branchVertices D →
      w = t'[0]'hpos' ∨ w = t'[t'.length - 1]'(by omega) := by
    intro w hw hwb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact Or.inl rfl
    · rcases Nat.lt_or_ge j (t'.length - 1) with hlt | hge
      · exfalso
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact hint' _ (getElem_succ_mem_interior t' k (by omega)) hwb
      · exact Or.inr (getElem_eq_of_index_eq t' (by omega) hj (by omega))
  have h0' : t'[0]'hpos' = u ∨ t'[0]'hpos' = v := by
    rcases hb0 u hu' hu with h | h
    · exact Or.inl h.symm
    · rcases hb0 v hv' hv with h' | h'
      · exact Or.inr h'.symm
      · exact absurd (h.trans h'.symm) huv
  rcases h0' with hstart | hstart
  · have hlast' : t'[t'.length - 1]'(by omega) = v :=
      (hb0 v hv' hv).resolve_left (fun hc => huv (hstart.symm.trans hc.symm)) |>.symm
    have ht'f : IsTrackFrom D t' u v := by
      refine ⟨ht', ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos', hstart]
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hlast']
    rw [eq_of_trackEdges_subset ht ht'f hsub]
  · -- `t'` runs the other way; compare with its reverse
    have hrevpos : 0 < t'.reverse.length := by simpa using hpos'
    have hrev0 : t'.reverse[0]'hrevpos = t'[t'.length - 1]'(by omega) := by
      rw [List.getElem_reverse]
      exact getElem_eq_of_index_eq t' (by omega) (by omega) (by omega)
    have hrevL : t'.reverse[t'.reverse.length - 1]'(by omega) = t'[0]'hpos' := by
      rw [List.getElem_reverse]
      exact getElem_eq_of_index_eq t' (by simp) (by omega) (by omega)
    have hrevu : t'[t'.length - 1]'(by omega) = u :=
      (hb0 u hu' hu).resolve_left (fun hc => huv (hc.trans hstart)) |>.symm
    have htrev : IsTrackList D t'.reverse := by
      refine ⟨by simpa using ht'.1, by simpa using ht'.2.1, ?_⟩
      intro i hi
      have hi2 : i + 1 < t'.length := by simpa using hi
      rw [List.getElem_reverse, List.getElem_reverse]
      have hadj := ht'.2.2 (t'.length - 1 - (i + 1)) (by omega)
      rw [getElem_eq_of_index_eq t'
        (by omega : t'.length - 1 - i = t'.length - 1 - (i + 1) + 1)
        (by omega) (by omega)]
      exact D.adj_symm hadj
    have ht'f : IsTrackFrom D t'.reverse u v := by
      refine ⟨htrev, ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hrevpos, hrev0, hrevu]
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hrevL, hstart]
    have hsubrev : trackEdges t ⊆ trackEdges t'.reverse := by
      rw [trackEdges_reverse]; exact hsub
    rw [← trackEdges_reverse t', eq_of_trackEdges_subset ht ht'f hsubrev]

end PaperLib.PerfectGraph
