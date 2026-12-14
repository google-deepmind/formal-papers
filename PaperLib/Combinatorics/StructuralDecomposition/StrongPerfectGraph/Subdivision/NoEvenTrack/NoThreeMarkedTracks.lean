/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import Mathlib.Tactic.TypeStar

/-!
# No three tracks at a vertex with edges in `X`

This file shows that when there is no even track between edges of `X`, there are no three tracks
from a common end `b`, otherwise disjoint, each with an edge in `X`, such that at least two of their
edges at `b` are not in `X`. Two of the three tracks have lengths of the same parity, and their
union would give a forbidden even track.

## Main results

* `no_three_marked_tracks_at_vertex`: no three tracks at a vertex carry edges of `X` as forbidden

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- A track containing an edge of `X` has an earliest edge in `X`. -/
private theorem exists_first_marked_edge {X : Set (Sym2 W)} {P : List W}
    (hXP : ∃ e ∈ trackEdges P, e ∈ X) :
    ∃ (n : ℕ) (hn : n + 1 < P.length),
      s(P[n], P[n + 1]) ∈ X ∧
      ∀ (j : ℕ), j < n → ∀ hj : j + 1 < P.length, s(P[j], P[j + 1]) ∉ X := by
  classical
  obtain ⟨e, ⟨i, hi, rfl⟩, heX⟩ := hXP
  let p : ℕ → Prop := fun j => ∃ hj : j + 1 < P.length, s(P[j], P[j + 1]) ∈ X
  have hex : ∃ j, p j := ⟨i, hi, heX⟩
  obtain ⟨hn, hnX⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hn, hnX, ?_⟩
  intro j hjn hjlen hjX
  exact (Nat.find_min hex hjn) ⟨hjlen, hjX⟩

/-- Gluing the reversed prefix of `P` to the tail of a prefix of `Q` at their unique common start
vertex `b` produces a track list with known indexing. -/
private theorem isTrackList_glued_prefix {H : SimpleGraph W} {b : W} {P Q : List W} {n m : ℕ}
    (hPt : IsTrackList H P) (hQt : IsTrackList H Q)
    (hPhead : P.head? = some b) (hQhead : Q.head? = some b)
    (hcommon : ∀ v : W, v ∈ P → v ∈ Q → v = b)
    (hn : n + 1 < P.length) (hm : m + 1 < Q.length) :
    ∃ R : List W, IsTrackList H R ∧ R.length = n + m + 3 ∧
      (∀ (k : ℕ) (hkR : k < R.length), k < n + 2 → R[k]'hkR = P[n + 1 - k]'(by omega)) ∧
      (∀ (k : ℕ) (hkR : k < R.length) (_hk₁ : n + 1 ≤ k) (_hk₂ : k < n + m + 3),
        R[k]'hkR = Q[k - (n + 1)]'(by omega)) := by
  let A := P.take (n + 2)
  let B := Q.take (m + 2)
  let R := A.reverse ++ B.tail
  have hAlen : A.length = n + 2 := by simp only [A, List.length_take]; omega
  have hBlen : B.length = m + 2 := by simp only [B, List.length_take]; omega
  have hRlen : R.length = n + m + 3 := by
    simp only [R, List.length_append, List.length_reverse, List.length_tail, hAlen, hBlen]
    omega
  have hAget : ∀ (k : ℕ) (hkR : k < R.length), k < n + 2 → R[k]'hkR = P[n + 1 - k]'(by omega) := by
    intro k hkR hk
    simp only [R]
    rw [List.getElem_append_left (by simpa [hAlen] using hk), List.getElem_reverse]
    simp only [hAlen]
    rw [List.getElem_take]
    congr 1
  have hBget : ∀ (k : ℕ) (hkR : k < R.length) (_hk₁ : n + 1 ≤ k) (_hk₂ : k < n + m + 3),
      R[k]'hkR = Q[k - (n + 1)]'(by omega) := by
    intro k hkR hk _
    by_cases heq : k = n + 1
    · subst k
      simp only [R]
      rw [List.getElem_append_left (by simp [hAlen]), List.getElem_reverse]
      simp only [hAlen]
      rw [List.getElem_take]
      have hP0 : P[0]'(by omega) = b := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hPhead
        exact Option.some_injective _ hPhead
      have hQ0 : Q[0]'(by omega) = b := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hQhead
        exact Option.some_injective _ hQhead
      have hi : n + 2 - 1 - (n + 1) = 0 := by omega
      simpa only [hi, Nat.sub_self] using hP0.trans hQ0.symm
    · have hkA : A.length ≤ k := by rw [hAlen]; omega
      have hkAr : A.reverse.length ≤ k := by simpa using hkA
      have hArlen : A.reverse.length = n + 2 := by simpa using hAlen
      simp only [R]
      rw [List.getElem_append_right hkAr, List.getElem_tail]
      simp only [B]
      rw [List.getElem_take]
      congr 1
      omega
  have hBhead : B.head? = some b := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take]
    rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hQhead
  have hBnd : B.Nodup := hQt.2.1.sublist (List.take_sublist _ _)
  have hbnotBtail : b ∉ B.tail := by
    rcases hB : B with _ | ⟨z, zs⟩
    · simp
    · have hzb : z = b := by rw [hB] at hBhead; simpa using hBhead
      rw [hB, hzb] at hBnd
      exact (List.nodup_cons.mp hBnd).1
  refine ⟨R, ⟨?_, ?_, ?_⟩, hRlen, hAget, hBget⟩
  · intro hnil; rw [hnil] at hRlen; simp at hRlen
  · simp only [R]
    rw [List.nodup_append]
    refine ⟨by simpa using hPt.2.1.sublist (List.take_sublist (n + 2) P), hBnd.tail, ?_⟩
    intro x hx y hy hxy
    have hxP : x ∈ P := (List.take_sublist (n + 2) P).subset (by simpa using hx)
    have hyQ : y ∈ Q := (List.take_sublist (m + 2) Q).subset (List.mem_of_mem_tail hy)
    have hxb : x = b := hcommon x hxP (by simpa [hxy] using hyQ)
    exact hbnotBtail ((hxy.symm.trans hxb) ▸ hy)
  · intro k hk
    rw [hRlen] at hk
    by_cases hleft : k < n + 1
    · rw [hAget k (by omega) (by omega), hAget (k + 1) (by omega) (by omega)]
      simpa only [(by omega : n - k + 1 = n + 1 - k),
        (by omega : n + 1 - (k + 1) = n - k)] using (hPt.2.2 (n - k) (by omega)).symm
    · rw [hBget k (by omega) (by omega) (by omega), hBget (k + 1) (by omega) (by omega) (by omega)]
      simpa only [(by omega : k - (n + 1) + 1 = k + 1 - (n + 1))] using
        hQt.2.2 (k - (n + 1)) (by omega)

/-- If two tracks meeting only at `b` have first marked edges at positions `n` and `m` with
`(n + 1) + (m + 1)` even, then both first edges lie in `X`. -/
private theorem eq_zero_of_even_first_marked {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hnotrack : NoEvenTrackBetweenEdges H X) {b : W} {P Q : List W} {n m : ℕ}
    (hPt : IsTrackList H P) (hQt : IsTrackList H Q)
    (hPhead : P.head? = some b) (hQhead : Q.head? = some b)
    (hcommon : ∀ v : W, v ∈ P → v ∈ Q → v = b)
    (hn : n + 1 < P.length) (hnX : s(P[n], P[n + 1]) ∈ X)
    (hm : m + 1 < Q.length) (hmX : s(Q[m], Q[m + 1]) ∈ X)
    (hminP : ∀ (j : ℕ), j < n → ∀ hj : j + 1 < P.length, s(P[j], P[j + 1]) ∉ X)
    (hminQ : ∀ (j : ℕ), j < m → ∀ hj : j + 1 < Q.length, s(Q[j], Q[j + 1]) ∉ X)
    (heven : Even ((n + 1) + (m + 1))) : n = 0 ∧ m = 0 := by
  obtain ⟨R, hRt, hRlen, hAget, hBget⟩ :=
    isTrackList_glued_prefix hPt hQt hPhead hQhead hcommon hn hm
  have hfirstX : s(R[0]'(by omega), R[1]'(by omega)) ∈ X := by
    rw [hAget 0 (by omega) (by omega), hAget 1 (by omega) (by omega), Sym2.eq_swap]
    exact hnX
  have hlastX : s(R[R.length - 2]'(by omega), R[R.length - 1]'(by omega)) ∈ X := by
    rw [hBget (R.length - 2) (by omega) (by omega) (by omega),
      hBget (R.length - 1) (by omega) (by omega) (by omega)]
    have hi0 : R.length - 2 - (n + 1) = m := by omega
    have hi1 : R.length - 1 - (n + 1) = m + 1 := by omega
    simpa only [hi0, hi1] using hmX
  have hother : ∀ e ∈ trackEdges R,
      e ≠ s(R[0], R[1]) → e ≠ s(R[R.length - 2], R[R.length - 1]) → e ∉ X := by
    intro e ⟨k, hk, hkEq⟩ hneFirst hneLast
    subst hkEq
    by_cases hleft : k < n + 1
    · have hk0 : k ≠ 0 := fun h => hneFirst (by subst h; rfl)
      rw [hAget k (by omega) (by omega), hAget (k + 1) (by omega) (by omega), Sym2.eq_swap]
      simpa only [(by omega : n + 1 - k = n - k + 1),
        (by omega : n + 1 - (k + 1) = n - k)] using hminP (n - k) (by omega) (by omega)
    · have hklast : k ≠ R.length - 2 := by
        intro hkeq
        subst k
        have helem : R[R.length - 2 + 1]'(by omega) = R[R.length - 1]'(by omega) :=
          hRt.2.1.getElem_inj_iff.mpr (by omega)
        exact hneLast (by rw [helem])
      rw [hBget k (by omega) (by omega) (by omega), hBget (k + 1) (by omega) (by omega) (by omega)]
      simpa only [(by omega : k + 1 - (n + 1) = k - (n + 1) + 1)] using
        hminQ (k - (n + 1)) (by omega) (by omega)
  have hevenR : Even (trackLength R) := by
    have hlen : trackLength R = (n + 1) + (m + 1) := by rw [trackLength, hRlen]; omega
    rwa [hlen]
  by_contra hzero
  have hlarge : 5 ≤ R.length := by
    rcases heven with ⟨t, ht⟩
    omega
  exact hnotrack ⟨R, hlarge, hRt, hevenR, hfirstX, hlastX, hother⟩

/-- If there is no even track between edges of `X`, then there are no three tracks from a common end
`b`, pairwise meeting only at `b`, each with at least one edge and an edge in `X`, such that at
least two of the three edges at `b` are not in `X`. -/
theorem no_three_marked_tracks_at_vertex (H : SimpleGraph W) (X : Set (Sym2 W))
    (hnotrack : NoEvenTrackBetweenEdges H X) :
    ¬ ∃ (b a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
        (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
      IsTrackFrom H P₁ b a₁ ∧ IsTrackFrom H P₂ b a₂ ∧ IsTrackFrom H P₃ b a₃ ∧
      (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = b) ∧
      (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = b) ∧
      (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = b) ∧
      (∃ e ∈ trackEdges P₁, e ∈ X) ∧
      (∃ e ∈ trackEdges P₂, e ∈ X) ∧
      (∃ e ∈ trackEdges P₃, e ∈ X) ∧
      ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
       (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
       (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)) := by
  classical
  rintro ⟨b, a₁, a₂, a₃, P₁, P₂, P₃, h₁, h₂, h₃,
    hP₁, hP₂, hP₃, hcommon₁₂, hcommon₁₃, hcommon₂₃,
    hX₁, hX₂, hX₃, hout⟩
  obtain ⟨n₁, hn₁, hnX₁, hmin₁⟩ := exists_first_marked_edge hX₁
  obtain ⟨n₂, hn₂, hnX₂, hmin₂⟩ := exists_first_marked_edge hX₂
  obtain ⟨n₃, hn₃, hnX₃, hmin₃⟩ := exists_first_marked_edge hX₃
  have hshort₁₂ := eq_zero_of_even_first_marked hnotrack hP₁.1 hP₂.1 hP₁.2.1 hP₂.2.1
    hcommon₁₂ hn₁ hnX₁ hn₂ hnX₂ hmin₁ hmin₂
  have hshort₁₃ := eq_zero_of_even_first_marked hnotrack hP₁.1 hP₃.1 hP₁.2.1 hP₃.2.1
    hcommon₁₃ hn₁ hnX₁ hn₃ hnX₃ hmin₁ hmin₃
  have hshort₂₃ := eq_zero_of_even_first_marked hnotrack hP₂.1 hP₃.1 hP₂.2.1 hP₃.2.1
    hcommon₂₃ hn₂ hnX₂ hn₃ hnX₃ hmin₂ hmin₃
  have hone₁ : n₁ = 0 → s(P₁[0], P₁[1]) ∈ X := fun h => by subst h; exact hnX₁
  have hone₂ : n₂ = 0 → s(P₂[0], P₂[1]) ∈ X := fun h => by subst h; exact hnX₂
  have hone₃ : n₃ = 0 → s(P₃[0], P₃[1]) ∈ X := fun h => by subst h; exact hnX₃
  have finish₁₂ (hz₁ : n₁ = 0) (hz₂ : n₂ = 0) : False := by
    have hx₁ := hone₁ hz₁
    have hx₂ := hone₂ hz₂
    rcases hout with h | h | h
    · exact h.1 hx₁
    · exact h.1 hx₁
    · exact h.1 hx₂
  have finish₁₃ (hz₁ : n₁ = 0) (hz₃ : n₃ = 0) : False := by
    have hx₁ := hone₁ hz₁
    have hx₃ := hone₃ hz₃
    rcases hout with h | h | h
    · exact h.1 hx₁
    · exact h.1 hx₁
    · exact h.2 hx₃
  have finish₂₃ (hz₂ : n₂ = 0) (hz₃ : n₃ = 0) : False := by
    have hx₂ := hone₂ hz₂
    have hx₃ := hone₃ hz₃
    rcases hout with h | h | h
    · exact h.2 hx₂
    · exact h.2 hx₃
    · exact h.1 hx₂
  rcases Nat.even_or_odd (n₁ + 1) with he₁ | ho₁
  · rcases Nat.even_or_odd (n₂ + 1) with he₂ | ho₂
    · exact (hshort₁₂ (he₁.add he₂)).elim finish₁₂
    · rcases Nat.even_or_odd (n₃ + 1) with he₃ | ho₃
      · exact (hshort₁₃ (he₁.add he₃)).elim finish₁₃
      · exact (hshort₂₃ (ho₂.add_odd ho₃)).elim finish₂₃
  · rcases Nat.even_or_odd (n₂ + 1) with he₂ | ho₂
    · rcases Nat.even_or_odd (n₃ + 1) with he₃ | ho₃
      · exact (hshort₂₃ (he₂.add he₃)).elim finish₂₃
      · exact (hshort₁₃ (ho₁.add_odd ho₃)).elim finish₁₃
    · exact (hshort₁₂ (ho₁.add_odd ho₂)).elim finish₁₂

end PaperLib.PerfectGraph
