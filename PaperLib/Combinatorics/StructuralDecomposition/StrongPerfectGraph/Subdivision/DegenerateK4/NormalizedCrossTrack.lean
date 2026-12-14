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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Shortening a cross track

A track from a vertex of `P` to a vertex of `Q` contains a sub-track that meets `P` and `Q` only at
its ends. This file proves this and gives the two ends as positions `i` and `j` in `P` and `Q`,
using only edges of the original track. It is the first step in turning a cross track into a copy of
`K₃,₃`.

## Main results

* `exists_normalized_cross_track`: the shortened cross track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- A sub-track uses only edges of the original track. -/
private theorem trackEdges_slice_subset (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) :
    trackEdges (trackSlice R i j) ⊆ trackEdges R := by
  rintro e ⟨k, hk, rfl⟩
  have hlen := length_trackSlice R hj hij
  have hk' : k < (trackSlice R i j).length := by omega
  refine ⟨i + k, by omega, ?_⟩
  rw [getElem_trackSlice R hk' (by omega : i + k < R.length),
    getElem_trackSlice R hk (by omega : i + (k + 1) < R.length),
    getElem_eq_of_index_eq R (by omega : i + (k + 1) = i + k + 1)
      (by omega : i + (k + 1) < R.length) (by omega : i + k + 1 < R.length)]

/-- Let `R` be a track from a vertex of `P` to a vertex of `Q`, where `P` and `Q` are disjoint. Then
there is a track with ends `P[i]` and `Q[j]`, with at least two vertices and interior disjoint from
`P` and `Q`, whose edges are edges of `R`. -/
theorem exists_normalized_cross_track {H : SimpleGraph W} {P Q R : List W} {a b : W}
    (hR : IsTrackFrom H R a b) (haP : a ∈ P) (hbQ : b ∈ Q)
    (hPQ : ∀ x ∈ P, x ∉ Q) :
    ∃ (R' : List W) (i j : ℕ) (hiP : i < P.length) (hjQ : j < Q.length),
      IsTrackFrom H R' (P[i]'hiP) (Q[j]'hjQ) ∧ 2 ≤ R'.length ∧
      (∀ w ∈ trackInterior R', w ∉ P ∧ w ∉ Q) ∧
      trackEdges R' ⊆ trackEdges R := by
  classical
  have hRne : R ≠ [] := hR.1.1
  have hR0 : 0 < R.length := by
    cases R with
    | nil => exact absurd rfl hRne
    | cons _ _ => simp
  have hab : a ≠ b := fun h => hPQ a haP (h ▸ hbQ)
  have ha : (R[0]'hR0) = a := track_head hR hR0
  have hb : (R[R.length - 1]'(by omega)) = b := track_getLast hR hR0
  have hR2 : 2 ≤ R.length := by
    by_contra hc
    exact hab (by rw [← ha, ← hb]; exact getElem_eq_of_index_eq R (by omega) hR0 (by omega))
  have hR0P : (R[0]'(by omega)) ∈ {x : W | x ∈ P} := by rw [ha]; exact haP
  have hRLQ : (R[R.length - 1]'(by omega)) ∈ {x : W | x ∈ Q} := by rw [hb]; exact hbQ
  obtain ⟨i', j', -, hlt, hle, hi', hj', hiP', hjQ', hclean⟩ :=
    exists_clean_indices (R := R) (A := {x : W | x ∈ P}) (B := {x : W | x ∈ Q})
      (R.length - 1) 0 (R.length - 1) (by omega) (by omega) (by omega) hR0P hRLQ
  obtain ⟨ip, hip, hipe⟩ := List.mem_iff_getElem.mp hiP'
  obtain ⟨jq, hjq, hjqe⟩ := List.mem_iff_getElem.mp hjQ'
  refine ⟨trackSlice R i' j', ip, jq, hip, hjq, ?_, ?_, ?_,
    trackEdges_slice_subset R hj' (by omega)⟩
  · rw [hipe, hjqe]
    exact isTrackFrom_trackSlice hR.1 hj' (by omega)
  · rw [length_trackSlice R hj' (by omega)]
    omega
  · intro w hw
    obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_trackInterior_trackSlice_iff hj' (by omega)).mp hw
    exact hclean k hk hik hkj

end PaperLib.PerfectGraph
