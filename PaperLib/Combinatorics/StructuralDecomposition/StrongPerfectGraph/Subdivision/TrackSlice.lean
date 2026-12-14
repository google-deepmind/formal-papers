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
import Mathlib.Tactic.TypeStar

/-!
# Pieces of tracks

Arguments about subdivisions often cut a track between two positions. This file defines the piece of
a track from position `i` to position `j`, shows that it is a track, and describes its vertices and
interior by position. It also shows how to choose a shortest piece from a set `A` to a set `B`,
whose interior avoids both sets, and collects facts about reversing and extending tracks.

## Main definitions

* `trackSlice`: the piece between two positions

## Main results

* `isTrackFrom_trackSlice`: pieces are tracks
* `exists_clean_subtrack`: a shortest piece from `A` to `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The piece of `R` from position `i` to position `j`, both included. -/
@[expose] def trackSlice (R : List W) (i j : ℕ) : List W := (R.drop i).take (j - i + 1)

/-- For `i ≤ j < |R|`, the piece from `i` to `j` has `j - i + 1` vertices. -/
theorem length_trackSlice (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) :
    (trackSlice R i j).length = j - i + 1 := by
  simp only [trackSlice, List.length_take, List.length_drop]
  omega

/-- The `k`-th vertex of the piece starting at position `i` is `R[i + k]`. -/
theorem getElem_trackSlice (R : List W) {i j k : ℕ} (hk : k < (trackSlice R i j).length)
    (hk' : i + k < R.length) : (trackSlice R i j)[k]'hk = R[i + k]'hk' := by
  simp only [trackSlice, List.getElem_take, List.getElem_drop]

/-- A slice of a list is a sublist of it. -/
private theorem slice_sublist (R : List W) (i j : ℕ) : List.Sublist (trackSlice R i j) R :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- Every vertex of a piece of `R` lies on `R`. -/
theorem mem_of_mem_trackSlice {R : List W} {i j : ℕ} {x : W} (h : x ∈ trackSlice R i j) : x ∈ R :=
  (slice_sublist R i j).subset h

/-- A piece of a track is a track. -/
theorem isTrackList_trackSlice {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R)
    {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) : IsTrackList H (trackSlice R i j) := by
  have hlen := length_trackSlice R hj hij
  refine ⟨?_, List.Nodup.sublist (slice_sublist R i j) hR.2.1, ?_⟩
  · intro hc
    rw [hc] at hlen
    simp at hlen
  · intro k hk
    have hkb : k + 1 < j - i + 1 := by rw [hlen] at hk; exact hk
    have h1 : i + k < R.length := by omega
    have h2 : i + (k + 1) < R.length := by omega
    rw [getElem_trackSlice R (by omega) h1, getElem_trackSlice R hk h2]
    exact hR.2.2 (i + k) (by omega)

/-- For `i ≤ j < |R|`, the piece of the track `R` from `i` to `j` is a track from `R[i]` to `R[j]`.
-/
theorem isTrackFrom_trackSlice {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R)
    {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) :
    IsTrackFrom H (trackSlice R i j) (R[i]'(by omega)) (R[j]'hj) := by
  have hlen := length_trackSlice R hj hij
  refine ⟨isTrackList_trackSlice hR hj hij, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (getElem_trackSlice R (by omega) (by omega))
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    refine congrArg some ?_
    rw [getElem_trackSlice R (by omega) (by omega)]
    exact getElem_eq_of_index_eq R (by omega) _ _

/-- For `i ≤ j < |R|`, the vertices of the piece from `i` to `j` are the `R[k]` with `i ≤ k ≤ j`. -/
theorem mem_trackSlice_iff {R : List W} {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) {x : W} :
    x ∈ trackSlice R i j ↔ ∃ (k : ℕ) (h : k < R.length), i ≤ k ∧ k ≤ j ∧ R[k]'h = x := by
  have hlen := length_trackSlice R hj hij
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i + k, by omega, by omega, by omega, (getElem_trackSlice R hk (by omega)).symm⟩
  · rintro ⟨k, hk, hik, hkj, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨k - i, by omega, ?_⟩
    rw [getElem_trackSlice R (by omega) (by omega)]
    exact getElem_eq_of_index_eq R (by omega) _ _

/-- For `i ≤ j < |R|`, the interior vertices of the piece from `i` to `j` are the `R[k]` with `i < k
< j`. -/
theorem mem_trackInterior_trackSlice_iff {R : List W} {i j : ℕ} (hj : j < R.length) (hij : i ≤ j)
    {x : W} :
    x ∈ trackInterior (trackSlice R i j) ↔ ∃ (k : ℕ) (h : k < R.length), i < k ∧ k < j ∧ R[k]'h =
        x := by
  have hlen := length_trackSlice R hj hij
  rw [mem_trackInterior_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨i + (m + 1), by omega, by omega, by omega,
      (getElem_trackSlice R (by omega) (by omega)).symm⟩
  · rintro ⟨k, hk, hik, hkj, rfl⟩
    refine ⟨k - i - 1, by omega, ?_⟩
    rw [getElem_trackSlice R (by omega) (by omega)]
    exact getElem_eq_of_index_eq R (by omega) _ _

/-- If `R[i₀] ∈ A` and `R[j₀] ∈ B` with `i₀ < j₀`, then there are positions `i₀ ≤ i < j ≤ j₀` with
`R[i] ∈ A`, `R[j] ∈ B`, and no position strictly between them in `A` or in `B`. -/
theorem exists_clean_indices {R : List W} {A B : Set W} :
    ∀ (d i₀ j₀ : ℕ) (_hd : j₀ - i₀ ≤ d) (hj₀ : j₀ < R.length) (hlt : i₀ < j₀)
      (_hA : R[i₀]'(by omega) ∈ A) (_hB : R[j₀]'hj₀ ∈ B),
      ∃ i j, i₀ ≤ i ∧ i < j ∧ j ≤ j₀ ∧ ∃ (hi : i < R.length) (hj : j < R.length),
        R[i]'hi ∈ A ∧ R[j]'hj ∈ B ∧
        ∀ (k : ℕ) (hk : k < R.length), i < k → k < j → R[k]'hk ∉ A ∧ R[k]'hk ∉ B := by
  classical
  intro d
  induction d with
  | zero => intro i₀ j₀ hd hj₀ hlt _ _; exact absurd hlt (by omega)
  | succ n ih =>
      intro i₀ j₀ hd hj₀ hlt hA hB
      by_cases hbad : ∃ (k : ℕ) (hk : k < R.length),
          i₀ < k ∧ k < j₀ ∧ (R[k]'hk ∈ A ∨ R[k]'hk ∈ B)
      · obtain ⟨k, hk, hik, hkj, hor⟩ := hbad
        rcases hor with hkA | hkB
        · obtain ⟨i, j, h1, h2, h3, hi, hj, h4, h5, h6⟩ :=
            ih k j₀ (by omega) hj₀ (by omega) hkA hB
          exact ⟨i, j, by omega, h2, h3, hi, hj, h4, h5, h6⟩
        · obtain ⟨i, j, h1, h2, h3, hi, hj, h4, h5, h6⟩ :=
            ih i₀ k (by omega) hk hik hA hkB
          exact ⟨i, j, h1, h2, by omega, hi, hj, h4, h5, h6⟩
      · refine ⟨i₀, j₀, le_refl _, hlt, le_refl _, by omega, hj₀, hA, hB, ?_⟩
        intro k hk hik hkj
        exact ⟨fun hc => hbad ⟨k, hk, hik, hkj, Or.inl hc⟩,
          fun hc => hbad ⟨k, hk, hik, hkj, Or.inr hc⟩⟩

/-- If a track `R` has a vertex in `A` at an earlier position than a vertex in `B`, then it contains
a track from a vertex of `A` to a vertex of `B`, with at least two vertices, whose interior avoids
both `A` and `B`. -/
theorem exists_clean_subtrack {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R)
    {A B : Set W} {i₀ j₀ : ℕ} (hj₀ : j₀ < R.length) (hlt : i₀ < j₀)
    (hA : R[i₀]'(by omega) ∈ A) (hB : R[j₀]'hj₀ ∈ B) :
    ∃ (R' : List W) (a b : W), IsTrackFrom H R' a b ∧ a ∈ A ∧ b ∈ B ∧
      2 ≤ R'.length ∧
      (∀ w ∈ trackInterior R', w ∉ A ∧ w ∉ B) ∧
      (∀ w ∈ R', w ∈ R) := by
  obtain ⟨i, j, h1, h2, h3, hi, hj, hiA, hjB, hclean⟩ :=
    exists_clean_indices (R := R) (A := A) (B := B) (j₀ - i₀) i₀ j₀ le_rfl hj₀ hlt hA hB
  refine ⟨trackSlice R i j, R[i]'hi, R[j]'hj, isTrackFrom_trackSlice hR hj (by omega), hiA, hjB,
      ?_, ?_,
    fun w hw => mem_of_mem_trackSlice hw⟩
  · rw [length_trackSlice R hj (by omega)]
    omega
  · intro w hw
    obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_trackInterior_trackSlice_iff hj (by omega)).mp hw
    exact hclean k hk hik hkj

/-! ### Reversing a track, and hanging one more vertex on the end

Tracks built from `trackSlice` also use reversal and appending a single adjacent vertex at the far
end. The lemmas below give the corresponding track constructors and interior descriptions. -/

/-- The reverse of a track is a track. -/
theorem isTrackList_reverse {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q) :
    IsTrackList H q.reverse := by
  refine ⟨by simp [hq.1], by simpa using hq.2.1, ?_⟩
  intro i hi
  have hi' : i + 1 < q.length := by simpa using hi
  have hadj := hq.2.2 (q.length - 2 - i) (by omega)
  have h1 : q.length - 1 - i = q.length - 2 - i + 1 := by omega
  have h2 : q.length - 1 - (i + 1) = q.length - 2 - i := by omega
  simp only [List.getElem_reverse]
  rw [getElem_eq_of_index_eq q h1 (by omega) (by omega),
    getElem_eq_of_index_eq q h2 (by omega) (by omega)]
  exact hadj.symm

/-- The reverse of a track from `a` to `b` is a track from `b` to `a`. -/
theorem isTrackFrom_reverse {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) : IsTrackFrom H q.reverse b a := by
  refine ⟨isTrackList_reverse hq.1, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hq.2.2
  · rw [List.getLast?_reverse]; exact hq.2.1

/-- The interior of the reverse of a list is the reverse of its interior. -/
theorem trackInterior_reverse (q : List W) :
    trackInterior q.reverse = (trackInterior q).reverse := by
  simp only [trackInterior, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

/-- A vertex is interior to the reverse of `q` exactly when it is interior to `q`. -/
theorem mem_trackInterior_reverse {q : List W} {w : W} :
    w ∈ trackInterior q.reverse ↔ w ∈ trackInterior q := by
  rw [trackInterior_reverse, List.mem_reverse]

/-- Hanging one further vertex on the far end of a track. -/
private theorem isTrackList_concat {H : SimpleGraph W} {q : List W} {b x : W}
    (hq : IsTrackList H q) (hlast : q.getLast? = some b) (hadj : H.Adj b x) (hx : x ∉ q) :
    IsTrackList H (q ++ [x]) := by
  have hqne : 0 < q.length := by
    cases q with
    | nil => exact absurd rfl hq.1
    | cons _ _ => simp
  have hb : q[q.length - 1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some_injective _ hlast
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hq.2.1, List.nodup_singleton x, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact fun hcon => hx (hcon ▸ ha)
  · intro i hi
    have hlen : (q ++ [x]).length = q.length + 1 := by simp
    by_cases hc : i + 1 < q.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hc]
      exact hq.2.2 i hc
    · have hieq : i = q.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      rw [getElem_eq_of_index_eq q hieq (by omega) (by omega), hb]
      have hidx : i + 1 - q.length = 0 := by omega
      have hlen1 : i + 1 - q.length < ([x] : List W).length := by
        simp only [List.length_singleton]; omega
      have : ([x] : List W)[i + 1 - q.length]'hlen1 = x := by
        rw [getElem_eq_of_index_eq [x] hidx hlen1 (by simp)]
        rfl
      rw [this]
      exact hadj

/-- Adding a new vertex adjacent to the last vertex of a track gives a longer track. -/
theorem isTrackFrom_concat {H : SimpleGraph W} {q : List W} {a b x : W}
    (hq : IsTrackFrom H q a b) (hadj : H.Adj b x) (hx : x ∉ q) :
    IsTrackFrom H (q ++ [x]) a x := by
  refine ⟨isTrackList_concat hq.1 hq.2.2 hadj hx, ?_, by simp⟩
  rw [List.head?_append, hq.2.1]
  rfl

/-- The interior of `q ++ [x]` is `q` minus its head: the vertex `x` is new, and the old last
vertex of `q` has become internal. -/
private theorem trackInterior_concat {q : List W} (hq : q ≠ []) (x : W) :
    trackInterior (q ++ [x]) = q.tail := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a t => simp [trackInterior]

/-! ### `tail` and `dropLast` of a slice are slices

Taking `tail` or `dropLast` of a slice yields another slice, so the interior of a slice, a reversed
slice, or a reversed slice with one vertex appended is again a slice or its reverse. -/

/-- Dropping the first vertex of a nontrivial slice advances the start index by one. -/
private theorem tail_slice (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i < j) :
    (trackSlice R i j).tail = trackSlice R (i + 1) j := by
  have h1 := length_trackSlice R hj (le_of_lt hij)
  have h2 := length_trackSlice R hj (Nat.succ_le_of_lt hij)
  refine List.ext_getElem ?_ ?_
  · rw [List.length_tail, h1, h2]
    omega
  · intro k hk1 hk2
    have hb1 : k + 1 < (trackSlice R i j).length := by
      rw [List.length_tail, h1] at hk1; rw [h1]; omega
    have e1 : (trackSlice R i j).tail[k]'hk1 = R[i + (k + 1)]'(by rw [h1] at hb1; omega) := by
      rw [List.getElem_tail]
      exact getElem_trackSlice R hb1 _
    have e2 : (trackSlice R (i + 1) j)[k]'hk2 = R[i + 1 + k]'(by rw [h2] at hk2; omega) :=
      getElem_trackSlice R hk2 _
    rw [e1, e2]
    exact getElem_eq_of_index_eq R (by omega) _ _

/-- Dropping the last vertex of a nontrivial slice decreases the end index by one. -/
private theorem dropLast_slice (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i < j) :
    (trackSlice R i j).dropLast = trackSlice R i (j - 1) := by
  have h1 := length_trackSlice R hj (le_of_lt hij)
  have h2 := length_trackSlice R (by omega) (Nat.le_sub_one_of_lt hij)
  refine List.ext_getElem ?_ ?_
  · rw [List.length_dropLast, h1, h2]
    omega
  · intro k hk1 hk2
    have hb1 : k < (trackSlice R i j).length := by
      rw [List.length_dropLast, h1] at hk1; rw [h1]; omega
    have e1 : (trackSlice R i j).dropLast[k]'hk1 = R[i + k]'(by rw [h1] at hb1; omega) := by
      rw [List.getElem_dropLast]
      exact getElem_trackSlice R hb1 _
    have e2 : (trackSlice R i (j - 1))[k]'hk2 = R[i + k]'(by rw [h2] at hk2; omega) :=
      getElem_trackSlice R hk2 _
    rw [e1, e2]

/-- The interior of a slice is a slice. -/
private theorem trackInterior_slice (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i + 1 < j) :
    trackInterior (trackSlice R i j) = trackSlice R (i + 1) (j - 1) := by
  rw [trackInterior, tail_slice R hj (by omega), dropLast_slice R hj (by omega)]

/-- The interior of a reversed slice followed by one vertex is the reverse of a shorter slice. -/
private theorem trackInterior_reverse_slice_concat (R : List W) {i j : ℕ} (hj : j < R.length)
    (hij : i < j) (y : W) :
    trackInterior ((trackSlice R i j).reverse ++ [y]) = (trackSlice R i (j - 1)).reverse := by
  have hlen := length_trackSlice R hj (le_of_lt hij)
  have hne : (trackSlice R i j).reverse ≠ [] := by
    intro hc
    rw [← List.length_eq_zero_iff, List.length_reverse, hlen] at hc
    omega
  rw [trackInterior_concat hne, List.tail_reverse, dropLast_slice R hj hij]

/-! ### Unconditional membership decoders

The equality lemmas above require strict index inequalities (`i + 1 < j` or `i < j`). The
membership characterizations below hold for all `i ≤ j`, covering single-vertex slices as well. -/

/-- The vertices of `(trackSlice R i j).dropLast` are the `R[k]` with `i ≤ k < j`. -/
private theorem mem_dropLast_slice_iff (R : List W) {i j : ℕ} (hj : j < R.length) (hij : i ≤ j)
    {x : W} :
    x ∈ (trackSlice R i j).dropLast ↔ ∃ (k : ℕ) (h : k < R.length), i ≤ k ∧ k < j ∧ R[k]'h = x := by
  have hlen := length_trackSlice R hj hij
  constructor
  · intro hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < (trackSlice R i j).length := by
      rw [List.length_dropLast, hlen] at hk; rw [hlen]; omega
    have hkb : k < j - i := by rw [List.length_dropLast, hlen] at hk; omega
    refine ⟨i + k, by omega, by omega, by omega, ?_⟩
    rw [← hkx, List.getElem_dropLast]
    exact (getElem_trackSlice R hk' (by omega)).symm
  · rintro ⟨k, hk, hik, hkj, rfl⟩
    have hk' : k - i < (trackSlice R i j).length := by rw [hlen]; omega
    refine List.mem_iff_getElem.mpr ⟨k - i, by rw [List.length_dropLast, hlen]; omega, ?_⟩
    rw [List.getElem_dropLast, getElem_trackSlice R hk' (by omega)]
    exact getElem_eq_of_index_eq R (by omega) _ _

/-- For `i ≤ j < |R|`, the interior vertices of the reversed piece from `i` to `j` followed by `y`
are the `R[k]` with `i ≤ k < j`. -/
theorem mem_trackInterior_reverse_concat_iff (R : List W) {i j : ℕ} (hj : j < R.length)
    (hij : i ≤ j) (y : W) {x : W} :
    x ∈ trackInterior ((trackSlice R i j).reverse ++ [y]) ↔
      ∃ (k : ℕ) (h : k < R.length), i ≤ k ∧ k < j ∧ R[k]'h = x := by
  have hlen := length_trackSlice R hj hij
  have hne : (trackSlice R i j).reverse ≠ [] := by
    intro hc
    rw [← List.length_eq_zero_iff, List.length_reverse, hlen] at hc
    omega
  rw [trackInterior_concat hne, List.tail_reverse, List.mem_reverse,
    mem_dropLast_slice_iff R hj hij]

/-- A vertex lies on the reverse of the piece from `i` to `j` followed by `y` exactly when it is
some `R[k]` with `i ≤ k ≤ j` or it is `y`. -/
theorem mem_reverse_trackSlice_concat_iff (R : List W) {i j : ℕ} (hj : j < R.length)
    (hij : i ≤ j) (y : W) {x : W} :
    x ∈ (trackSlice R i j).reverse ++ [y] ↔
      (∃ (k : ℕ) (h : k < R.length), i ≤ k ∧ k ≤ j ∧ R[k]'h = x) ∨ x = y := by
  rw [List.mem_append, List.mem_reverse, mem_trackSlice_iff hj hij, List.mem_singleton]

end PaperLib.PerfectGraph
