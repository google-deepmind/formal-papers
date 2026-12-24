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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.DeletePairConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Degree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A long track between two vertices on no common branch

Let `a` and `b` be nonadjacent vertices of a cyclically 3-connected graph that lie on no common
branch. This file finds a track from `a` to `b` of length at least three. It is compared with the
new track to fix the parity of the new track.

## Main results

* `exists_long_track`: the track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Let `H` be cyclically 3-connected, and let `a ≠ b` be nonadjacent and on no common branch. Then
there is a track from `a` to `b` of length at least three. -/
theorem exists_long_track [Finite W] {H : SimpleGraph W} (hc : CyclicallyThreeConnected H)
    (a b : W) (hab : a ≠ b) (hnadj : ¬ H.Adj a b)
    (hnb : ¬ ∃ q, IsBranch H q ∧ a ∈ q ∧ b ∈ q) :
    ∃ q, IsTrackFrom H q a b ∧ 3 ≤ pathLength q := by
  classical
  have hdeg : ∀ w, 2 ≤ (H.neighborSet w).ncard := by
    obtain ⟨n, J, hJ, hs⟩ := hc
    exact two_le_degree_of_isSubdivision hJ hs
  obtain ⟨y, hy⟩ : (H.neighborSet b).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by have := hdeg b; omega)
  obtain ⟨x, hx, hxy⟩ := Set.exists_ne_of_one_lt_ncard
    (s := H.neighborSet a) (by have := hdeg a; omega) y
  have hxs : x ∈ ({a, b} : Set W)ᶜ := by
    rintro (h | h)
    · exact hx.ne h.symm
    · exact hnadj (h ▸ hx)
  have hys : y ∈ ({a, b} : Set W)ᶜ := by
    rintro (h | h)
    · exact hnadj (h ▸ hy.symm)
    · exact hy.ne h.symm
  have hr : ReachableIn H ({a, b} : Set W)ᶜ x y :=
    ⟨hxs, hys, connected_compl_pair_of_no_common_branch _ hc a b hnb ⟨x, hxs⟩ ⟨y, hys⟩⟩
  obtain ⟨w, hw⟩ := walk_of_reachableIn hr
  obtain ⟨q, hq, hqw, _⟩ := exists_track_of_walk w
  have hqs : ∀ t ∈ q, t ∈ ({a, b} : Set W)ᶜ := fun t ht => hw t (hqw t ht)
  have ha : a ∉ q := fun h => hqs a h (Or.inl rfl)
  have hb : b ∉ q := fun h => hqs b h (Or.inr rfl)
  have hq2 : 2 ≤ q.length := by
    have hpos : 0 < q.length := List.length_pos_iff.mpr hq.1.1
    by_contra hh
    obtain ⟨t, he⟩ := List.length_eq_one_iff.mp (show q.length = 1 by omega)
    rw [he] at hq
    have hx' : t = x := Option.some.inj hq.2.1
    have hy' : t = y := Option.some.inj hq.2.2
    exact hxy (hx'.symm.trans hy')
  have hqa := isTrackFrom_concat (isTrackFrom_reverse hq)
    hx.symm (by simpa using ha)
  have hqab := isTrackFrom_concat (isTrackFrom_reverse hqa) hy.symm
    (by simp [hb, hab.symm])
  refine ⟨_, hqab, ?_⟩
  simp only [pathLength, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil]
  omega

end PaperLib.PerfectGraph
