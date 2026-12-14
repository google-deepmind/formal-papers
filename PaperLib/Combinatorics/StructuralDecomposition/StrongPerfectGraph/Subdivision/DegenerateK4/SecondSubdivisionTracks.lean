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

/-- A single edge is a track. -/
theorem isTrackFrom_pair {H : SimpleGraph W} {a b : W} (hab : H.Adj a b) :
    IsTrackFrom H [a, b] a b := by
  refine ⟨⟨by simp, by simp [hab.ne], ?_⟩, rfl, rfl⟩
  intro k hk
  have hk2 : k + 1 < 2 := hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact hab

/-- A two-vertex track has empty interior. -/
private theorem trackInterior_pair (a b : W) : trackInterior [a, b] = [] := rfl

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
      (∀ x, x ∈ trackInterior A02 ↔
        ∃ (k : ℕ) (h : k < P.length), i < k ∧ k < P.length - 1 ∧ P[k]'h = x) ∧
      (∀ x, x ∈ trackInterior A03 ↔ ∃ (k : ℕ) (h : k < P.length), k < i ∧ P[k]'h = x) ∧
      (∀ x, x ∈ trackInterior A12 ↔ ∃ (k : ℕ) (h : k < Q.length), k < j ∧ Q[k]'h = x) ∧
      (∀ x, x ∈ trackInterior A13 ↔
        ∃ (k : ℕ) (h : k < Q.length), j < k ∧ k < Q.length - 1 ∧ Q[k]'h = x) ∧
      trackInterior A23 = [] := by
  have hPlen : P.length - 1 < P.length := by omega
  have hQlen : Q.length - 1 < Q.length := by omega
  have hiP : i < P.length := by omega
  have hjQ : j < Q.length := by omega
  -- `Q[n-1]` is not on `P`, and `P[m-1]` is not on `Q`
  have hqnP : (Q[Q.length - 1]'hQlen) ∉ (trackSlice P 0 i).reverse := by
    intro hc
    rw [List.mem_reverse] at hc
    exact hPQ _ (mem_of_mem_trackSlice hc) (List.getElem_mem hQlen)
  have hpmQ : (P[P.length - 1]'hPlen) ∉ (trackSlice Q 0 j).reverse := by
    intro hc
    rw [List.mem_reverse] at hc
    exact hPQ _ (List.getElem_mem hPlen) (mem_of_mem_trackSlice hc)
  refine ⟨trackSlice P i (P.length - 1), (trackSlice P 0 i).reverse ++ [Q[Q.length - 1]'hQlen],
    (trackSlice Q 0 j).reverse ++ [P[P.length - 1]'hPlen], trackSlice Q j (Q.length - 1),
    [P[P.length - 1]'hPlen, Q[Q.length - 1]'hQlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- endpoints
  · exact isTrackFrom_trackSlice hP hPlen (by omega)
  · exact isTrackFrom_concat (isTrackFrom_reverse (isTrackFrom_trackSlice hP hiP (by omega)))
      e1n hqnP
  · exact isTrackFrom_concat (isTrackFrom_reverse (isTrackFrom_trackSlice hQ hjQ (by omega)))
      em1.symm hpmQ
  · exact isTrackFrom_trackSlice hQ hQlen (by omega)
  · exact isTrackFrom_pair emn
  -- lengths
  · rw [length_trackSlice P hPlen (by omega)]; omega
  · rw [List.length_append, List.length_reverse, length_trackSlice P hiP (by omega)]; simp
  · rw [List.length_append, List.length_reverse, length_trackSlice Q hjQ (by omega)]; simp
  · rw [length_trackSlice Q hQlen (by omega)]; omega
  · simp
  -- membership decoders
  · intro x
    rw [mem_trackSlice_iff hPlen (by omega : i ≤ P.length - 1)]
    constructor
    · rintro ⟨k, hk, h1, -, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, h1, by omega, h2⟩
  · intro x
    rw [mem_reverse_trackSlice_concat_iff P hiP (by omega)]
    constructor
    · rintro (⟨k, hk, -, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, h1, h2⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, by omega, h1, h2⟩
      · exact Or.inr h
  · intro x
    rw [mem_reverse_trackSlice_concat_iff Q hjQ (by omega)]
    constructor
    · rintro (⟨k, hk, -, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, h1, h2⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · exact Or.inl ⟨k, hk, by omega, h1, h2⟩
      · exact Or.inr h
  · intro x
    rw [mem_trackSlice_iff hQlen (by omega : j ≤ Q.length - 1)]
    constructor
    · rintro ⟨k, hk, h1, -, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, h1, by omega, h2⟩
  · intro x; simp
  -- interior decoders
  · intro x
    rw [mem_trackInterior_trackSlice_iff hPlen (by omega : i ≤ P.length - 1)]
  · intro x
    rw [mem_trackInterior_reverse_concat_iff P hiP (by omega)]
    constructor
    · rintro ⟨k, hk, -, h1, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, by omega, h1, h2⟩
  · intro x
    rw [mem_trackInterior_reverse_concat_iff Q hjQ (by omega)]
    constructor
    · rintro ⟨k, hk, -, h1, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, by omega, h1, h2⟩
  · intro x
    rw [mem_trackInterior_trackSlice_iff hQlen (by omega : j ≤ Q.length - 1)]
  · exact trackInterior_pair _ _

end PaperLib.PerfectGraph
