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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The tracks of the second subdivision

This file builds the five tracks, besides the cross track `R`, of the second subdivision of `K₄`
obtained from a cross track. Each is a piece of `P` or `Q`, possibly with one of the edges between
their ends. It records their ends and lengths and which vertices lie on them.

## Main results

* `exists_tracks_of_cross_track`: the five tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- A two-vertex track has empty interior. -/
private theorem interior_pair (a b : W) : interior [a, b] = [] := rfl

/-- Let `P` and `Q` be disjoint tracks with at least three vertices, with edges from the first
vertex of `P` to the last of `Q`, from the last of `P` to the first of `Q`, and between their last
vertices. For `i ≤ |P| - 2` and `j ≤ |Q| - 2`, there are five tracks joining `P[i]`, `Q[j]` and the
last vertices of `P` and `Q` in the pattern of `K₄` without the pair `P[i]`, `Q[j]`, with known ends
and lengths. -/
theorem exists_tracks_of_cross_track {H : SimpleGraph W} {P Q : List W} {i j : ℕ}
    (hP : IsTrackList H P) (hQ : IsTrackList H Q)
    (hm : 3 ≤ P.length) (hn : 3 ≤ Q.length)
    (hi : i ≤ P.length - 2) (hj : j ≤ Q.length - 2)
    (hPQ : ∀ x ∈ P, x ∉ Q)
    (e1n : H.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega)))
    (em1 : H.Adj (P[P.length - 1]'(by omega)) (Q[0]'(by omega)))
    (emn : H.Adj (P[P.length - 1]'(by omega)) (Q[Q.length - 1]'(by omega))) :
    ∃ A02 A03 A12 A13 A23 : List W,
      IsTrackFrom H A02 (P[i]'(by omega)) (P[P.length - 1]'(by omega)) ∧
      IsTrackFrom H A03 (P[i]'(by omega)) (Q[Q.length - 1]'(by omega)) ∧
      IsTrackFrom H A12 (Q[j]'(by omega)) (P[P.length - 1]'(by omega)) ∧
      IsTrackFrom H A13 (Q[j]'(by omega)) (Q[Q.length - 1]'(by omega)) ∧
      IsTrackFrom H A23 (P[P.length - 1]'(by omega)) (Q[Q.length - 1]'(by omega)) ∧
      A02.length = P.length - i ∧ A03.length = i + 2 ∧
      A12.length = j + 2 ∧ A13.length = Q.length - j ∧ A23.length = 2 ∧
      (∀ x, x ∈ A02 ↔ ∃ (k : ℕ) (h : k < P.length), i ≤ k ∧ P[k]'h = x) ∧
      (∀ x, x ∈ A03 ↔ (∃ (k : ℕ) (h : k < P.length), k ≤ i ∧ P[k]'h = x) ∨
        x = Q[Q.length - 1]'(by omega)) ∧
      (∀ x, x ∈ A12 ↔ (∃ (k : ℕ) (h : k < Q.length), k ≤ j ∧ Q[k]'h = x) ∨
        x = P[P.length - 1]'(by omega)) ∧
      (∀ x, x ∈ A13 ↔ ∃ (k : ℕ) (h : k < Q.length), j ≤ k ∧ Q[k]'h = x) ∧
      (∀ x, x ∈ A23 ↔ x = P[P.length - 1]'(by omega) ∨ x = Q[Q.length - 1]'(by omega)) ∧
      (∀ x, x ∈ interior A02 ↔
        ∃ (k : ℕ) (h : k < P.length), i < k ∧ k < P.length - 1 ∧ P[k]'h = x) ∧
      (∀ x, x ∈ interior A03 ↔ ∃ (k : ℕ) (h : k < P.length), k < i ∧ P[k]'h = x) ∧
      (∀ x, x ∈ interior A12 ↔ ∃ (k : ℕ) (h : k < Q.length), k < j ∧ Q[k]'h = x) ∧
      (∀ x, x ∈ interior A13 ↔
        ∃ (k : ℕ) (h : k < Q.length), j < k ∧ k < Q.length - 1 ∧ Q[k]'h = x) ∧
      interior A23 = [] := by
  have hPlen : P.length - 1 < P.length := by omega
  have hQlen : Q.length - 1 < Q.length := by omega
  have hiP : i < P.length := by omega
  have hjQ : j < Q.length := by omega
  -- `Q[n-1]` is not on `P`, and `P[m-1]` is not on `Q`
  have hqnP : (Q[Q.length - 1]'hQlen) ∉ ((P.drop 0).take (i - 0 + 1)).reverse := by
    intro hc
    rw [List.mem_reverse] at hc
    exact hPQ _ (mem_of_mem_slice hc) (List.getElem_mem hQlen)
  have hpmQ : (P[P.length - 1]'hPlen) ∉ ((Q.drop 0).take (j - 0 + 1)).reverse := by
    intro hc
    rw [List.mem_reverse] at hc
    exact hPQ _ (List.getElem_mem hPlen) (mem_of_mem_slice hc)
  refine ⟨(P.drop i).take (P.length - 1 - i + 1), ((P.drop 0).take (i - 0 + 1)).reverse ++
      [Q[Q.length - 1]'hQlen],
    ((Q.drop 0).take (j - 0 + 1)).reverse ++ [P[P.length - 1]'hPlen], (Q.drop j).take (Q.length - 1
        - j + 1),
    [P[P.length - 1]'hPlen, Q[Q.length - 1]'hQlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- endpoints
  · exact isTrackFrom_slice hP hPlen (by omega)
  · exact isTrackFrom_concat (isTrackFrom_reverse (isTrackFrom_slice hP hiP (by omega)))
      e1n hqnP
  · exact isTrackFrom_concat (isTrackFrom_reverse (isTrackFrom_slice hQ hjQ (by omega)))
      em1.symm hpmQ
  · exact isTrackFrom_slice hQ hQlen (by omega)
  · exact isTrackFrom_pair emn
  -- lengths
  · rw [length_slice P (by omega) hPlen]; omega
  · rw [List.length_append, List.length_reverse, length_slice P (by omega) hiP]; simp
  · rw [List.length_append, List.length_reverse, length_slice Q (by omega) hjQ]; simp
  · rw [length_slice Q (by omega) hQlen]; omega
  · simp
  -- membership decoders
  · intro x
    rw [mem_slice_iff _ (by omega : i ≤ P.length - 1) hPlen]
    constructor
    · rintro ⟨k, hk, h1, -, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, h1, by omega, h2⟩
  · intro x
    rw [mem_reverse_slice_concat_iff P hiP (by omega)]
    constructor
    · rintro (⟨k, hk, -, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, h1, h2⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, by omega, h1, h2⟩
      · exact Or.inr h
  · intro x
    rw [mem_reverse_slice_concat_iff Q hjQ (by omega)]
    constructor
    · rintro (⟨k, hk, -, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, h1, h2⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, by omega, h1, h2⟩
      · exact Or.inr h
  · intro x
    rw [mem_slice_iff _ (by omega : j ≤ Q.length - 1) hQlen]
    constructor
    · rintro ⟨k, hk, h1, -, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, h1, by omega, h2⟩
  · intro x; simp
  -- interior decoders
  · intro x
    rw [mem_interior_slice_iff _ (by omega : i ≤ P.length - 1) hPlen]
  · intro x
    rw [mem_interior_reverse_concat_iff P hiP (by omega)]
    constructor
    · rintro ⟨k, hk, -, h1, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, by omega, h1, h2⟩
  · intro x
    rw [mem_interior_reverse_concat_iff Q hjQ (by omega)]
    constructor
    · rintro ⟨k, hk, -, h1, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, by omega, h1, h2⟩
  · intro x
    rw [mem_interior_slice_iff _ (by omega : j ≤ Q.length - 1) hQlen]
  · exact interior_pair _ _

end PaperLib.PerfectGraph
