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
public import Aesop.BuiltinRules
import Mathlib.Tactic.TypeStar

/-!
# A cycle with two crossing chords

Let `twoChordCycle n P R Q` be the cycle `w₀ - ⋯ - w_{n-1}` with the two chords `w₀ w_P` and `w_R
w_Q`, where `0 < R < P < Q < n`. This graph is a subdivision of `K₄` with branch-vertices `w₀, w_R,
w_P, w_Q`. This file builds the four branch-vertices, the six tracks and the arcs of the cycle, and
proves the facts needed to check the subdivision.

## Main definitions

* `twoChordCycle`: the cycle with two crossing chords
* `twoChordVertex`: the vertex `w_{m mod n}`
* `twoChordArc`: an arc of the cycle
* `twoChordPos`: the positions of the branch-vertices
* `twoChordBranch`: the branch-vertices
* `twoChordTrack`: the six tracks
* `InTwoChordArc`: the open arcs between branch-vertices
* `twoChordArcEdge`: the edge of `K₄` whose track carries a position

## Main results

* `twoChordTrack_isTrackFrom`: each track is a track of the chorded cycle
* `inTwoChordArc_of_mem_trackInterior`: where interior vertices lie

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## The host graph: an `n`-cycle with two chords -/

/-- The cycle `w₀ - w₁ - ⋯ - w_{n-1} - w₀` together with the two chords `w₀ w_P` and `w_R w_Q`. -/
@[expose] def twoChordCycle (n P R Q : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) ∨
      (((i.val = 0 ∧ j.val = P) ∨ (j.val = 0 ∧ i.val = P)) ∨
       ((i.val = R ∧ j.val = Q) ∨ (j.val = R ∧ i.val = Q))))
  symm := by
    refine ⟨?_⟩
    intro i j h
    exact ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem Hg_adj {n P R Q : ℕ} {i j : Fin n} :
    (twoChordCycle n P R Q).Adj i j ↔ i ≠ j ∧ ((j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) ∨
      (((i.val = 0 ∧ j.val = P) ∨ (j.val = 0 ∧ i.val = P)) ∨
       ((i.val = R ∧ j.val = Q) ∨ (j.val = R ∧ i.val = Q)))) := Iff.rfl

/-! ## Cyclic indexing -/

/-- The vertex `w_{m mod n}` of the cycle. -/
@[expose] def twoChordVertex (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The index of `w_{m mod n}` is `m % n`. -/
@[simp] theorem twoChordVertex_val (n : ℕ) [NeZero n] (m : ℕ) : (twoChordVertex n m).val = m %
    n := rfl

private theorem cyc_eq_iff (n : ℕ) [NeZero n] (j k : ℕ) : twoChordVertex n j = twoChordVertex n k ↔
    j % n = k % n :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.val_injective h⟩

private theorem cyc_of_lt (n : ℕ) [NeZero n] {m : ℕ} (h : m < n) : (twoChordVertex n m).val = m :=
  Nat.mod_eq_of_lt h

/-- Every vertex `x` of the cycle is `w` at its own index. -/
theorem twoChordVertex_val_self (n : ℕ) [NeZero n] (x : Fin n) : twoChordVertex n x.val = x :=
  Fin.val_injective (Nat.mod_eq_of_lt x.isLt)

/-- Below `n`, different indices give different vertices. -/
theorem twoChordVertex_inj_of_lt (n : ℕ) [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : twoChordVertex n a = twoChordVertex n b) : a = b := by
  have := congrArg Fin.val h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- Consecutive vertices of the cycle are adjacent in the chorded cycle. -/
theorem twoChordCycle_adj_succ {n P R Q : ℕ} [NeZero n] (hn : 2 ≤ n) (m : ℕ) :
    (twoChordCycle n P R Q).Adj (twoChordVertex n m) (twoChordVertex n (m + 1)) := by
  have hmod : (m + 1) % n = (m % n + 1) % n := (Nat.mod_add_mod m n 1).symm
  have hlt : m % n < n := Nat.mod_lt _ (by omega)
  refine ⟨?_, Or.inl (Or.inl ?_)⟩
  · intro hc
    have h3 : m % n = (m + 1) % n := (cyc_eq_iff n m (m + 1)).mp hc
    rw [hmod] at h3
    by_cases hc2 : m % n + 1 = n
    · rw [hc2, Nat.mod_self] at h3; omega
    · have h4 : (m % n + 1) % n = m % n + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h4] at h3; omega
  · simp only [twoChordVertex_val]
    exact hmod

/-! ## Arcs of the cycle -/

/-- The arc `[w_s, w_{s+1}, …, w_{s+len}]`, with `len + 1` vertices. -/
@[expose] def twoChordArc (n : ℕ) [NeZero n] (s len : ℕ) : List (Fin n) :=
  (List.range (len + 1)).map (fun t => twoChordVertex n (s + t))

/-- An arc of length `len` has `len + 1` vertices. -/
@[simp] theorem twoChordArc_length (n : ℕ) [NeZero n] (s len : ℕ) :
    (twoChordArc n s len).length = len + 1 := by simp [twoChordArc]

/-- The `i`-th vertex of the arc from `w_s` is `w_{s+i}`. -/
theorem twoChordArc_getElem (n : ℕ) [NeZero n] (s len : ℕ) {i : ℕ} (h : i < (twoChordArc n s
    len).length) :
    (twoChordArc n s len)[i] = twoChordVertex n (s + i) := by
  simp only [twoChordArc, List.getElem_map, List.getElem_range]

private theorem arc_ne_nil (n : ℕ) [NeZero n] (s len : ℕ) : twoChordArc n s len ≠ [] := by
  intro h
  have := twoChordArc_length n s len
  rw [h] at this
  simp at this

/-- A vertex lies on the arc from `w_s` of length `len` exactly when it is `w_{s+t}` for some `t ≤
len`. -/
private theorem mem_twoChordArc_iff (n : ℕ) [NeZero n] (s len : ℕ) (x : Fin n) :
    x ∈ twoChordArc n s len ↔ ∃ t, t ≤ len ∧ x = twoChordVertex n (s + t) := by
  simp only [twoChordArc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩

private theorem arc_nodup (n : ℕ) [NeZero n] (s len : ℕ) (h : len < n) : (twoChordArc n s
    len).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  have h1 : (s + x) % n = (s + y) % n := congrArg Fin.val hxy
  have h2 : x % n = y % n := Nat.ModEq.add_left_cancel' s h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

private theorem arc_head (n : ℕ) [NeZero n] (s len : ℕ) :
    (twoChordArc n s len).head? = some (twoChordVertex n s) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [twoChordArc_length]; omega),
    twoChordArc_getElem]
  rfl

private theorem arc_last (n : ℕ) [NeZero n] (s len : ℕ) :
    (twoChordArc n s len).getLast? = some (twoChordVertex n (s + len)) := by
  have hl : (twoChordArc n s len).length - 1 = len := by simp
  rw [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem (by rw [twoChordArc_length]; omega),
    twoChordArc_getElem]

/-- A vertex lies in the interior of the arc exactly when it is `w_{s+t}` for some `t` with `1 ≤ t <
len`. -/
theorem mem_trackInterior_twoChordArc_iff (n : ℕ) [NeZero n] (s len : ℕ) (x : Fin n) :
    x ∈ trackInterior (twoChordArc n s len) ↔ ∃ t, 1 ≤ t ∧ t < len ∧ x = twoChordVertex n (s +
        t) := by
  have hlen : (trackInterior (twoChordArc n s len)).length = len - 1 := by
    simp [trackInterior]
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hi2 : i < len - 1 := hlen ▸ hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← hix]
    simp only [trackInterior, List.getElem_dropLast, List.getElem_tail, twoChordArc_getElem]
  · rintro ⟨t, ht1, ht2, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨t - 1, by rw [hlen]; omega, ?_⟩
    simp only [trackInterior, List.getElem_dropLast, List.getElem_tail, twoChordArc_getElem]
    congr 1
    omega

private theorem arc_chain {n P R Q : ℕ} [NeZero n] (hn : 2 ≤ n) (s len : ℕ) :
    List.IsChain (twoChordCycle n P R Q).Adj (twoChordArc n s len) := by
  refine List.isChain_iff_getElem.mpr ?_
  intro i hi
  rw [twoChordArc_getElem, twoChordArc_getElem]
  exact twoChordCycle_adj_succ hn (s + i)

/-! ## Reversal of tracks -/

/-- Reversing a list reverses its interior. This repeats `trackInterior_reverse`. -/
theorem trackInterior_reverse_eq_reverse_trackInterior {W : Type*} (q : List W) :
    trackInterior q.reverse = (trackInterior q).reverse := by
  simp only [trackInterior]
  rw [List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

/-- The reverse of a track is a track. This repeats `isTrackList_reverse`. -/
private theorem isTrackList_reverse_of_isTrackList {W : Type*} {D : SimpleGraph W} {q : List W}
    (h : IsTrackList D q) : IsTrackList D q.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, List.nodup_reverse.mpr hnd, ?_⟩
  · intro hc
    apply hne
    have : q.reverse.length = 0 := by rw [hc]; rfl
    simpa using this
  · intro i hi
    have hlen : q.reverse.length = q.length := List.length_reverse
    have hi' : i + 1 < q.length := by rw [← hlen]; exact hi
    have gidx : ∀ (a b : ℕ) (ha : a < q.length) (hb : b < q.length), a = b →
        q[a]'ha = q[b]'hb := by rintro a b ha hb rfl; rfl
    have e1 : q.reverse[i]'(by omega) = q[q.length - 1 - i]'(by omega) :=
      List.getElem_reverse _
    have e2 : q.reverse[i + 1]'hi = q[q.length - 1 - (i + 1)]'(by omega) :=
      List.getElem_reverse _
    rw [e1, e2, gidx (q.length - 1 - i) ((q.length - 1 - (i + 1)) + 1) (by omega) (by omega)
      (by omega)]
    exact (hadj (q.length - 1 - (i + 1)) (by omega)).symm

/-- The reverse of a track from `x` to `y` is a track from `y` to `x`. This repeats
`isTrackFrom_reverse`. -/
private theorem isTrackFrom_reverse_of_isTrackFrom {W : Type*} {D : SimpleGraph W} {q : List W}
    {x y : W}
    (h : IsTrackFrom D q x y) : IsTrackFrom D q.reverse y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨isTrackList_reverse_of_isTrackList h1, ?_, ?_⟩
  · rw [List.head?_reverse]; exact h3
  · rw [List.getLast?_reverse]; exact h2

/-! ## The four branch vertices, the six tracks -/

section Tracks

variable {n P R Q : ℕ} [NeZero n]

/-- The positions `0, R, P, Q` of the four branch-vertices on the cycle. -/
@[expose] def twoChordPos (P R Q : ℕ) (u : Fin 4) : ℕ :=
  if u = 0 then 0 else if u = 1 then R else if u = 2 then P else Q

/-- The branch-vertex `0` sits at position `0`. -/
@[simp] theorem twoChordPos_zero (P R Q : ℕ) : twoChordPos P R Q 0 = 0 := rfl
/-- The branch-vertex `1` sits at position `R`. -/
@[simp] theorem twoChordPos_one (P R Q : ℕ) : twoChordPos P R Q 1 = R := rfl
/-- The branch-vertex `2` sits at position `P`. -/
@[simp] theorem twoChordPos_two (P R Q : ℕ) : twoChordPos P R Q 2 = P := rfl
/-- The branch-vertex `3` sits at position `Q`. -/
@[simp] theorem twoChordPos_three (P R Q : ℕ) : twoChordPos P R Q 3 = Q := rfl

/-- Every element of `Fin 4` is `0`, `1`, `2` or `3`. -/
theorem fin4_cases : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide

omit [NeZero n] in
private theorem bp_lt (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n) (u : Fin 4) :
    twoChordPos P R Q u < n := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    simp only [twoChordPos_zero, twoChordPos_one, twoChordPos_two, twoChordPos_three] <;> omega

/-- The four branch-vertices `w₀, w_R, w_P, w_Q`, indexed by the vertices of `K₄`. -/
@[expose] def twoChordBranch (n P R Q : ℕ) [NeZero n] (u : Fin 4) : Fin n :=
    twoChordVertex n (twoChordPos P R Q u)

/-- The branch-vertex `0` is `w₀`. -/
@[simp] theorem twoChordBranch_zero : twoChordBranch n P R Q 0 = twoChordVertex n 0 := rfl
/-- The branch-vertex `1` is `w_R`. -/
@[simp] theorem twoChordBranch_one : twoChordBranch n P R Q 1 = twoChordVertex n R := rfl
/-- The branch-vertex `2` is `w_P`. -/
@[simp] theorem twoChordBranch_two : twoChordBranch n P R Q 2 = twoChordVertex n P := rfl
/-- The branch-vertex `3` is `w_Q`. -/
@[simp] theorem twoChordBranch_three : twoChordBranch n P R Q 3 = twoChordVertex n Q := rfl

/-- The six tracks of the subdivision, in both directions: four arcs of the cycle and the two
chords. -/
@[expose] def twoChordTrack (n P R Q : ℕ) [NeZero n] (u v : Fin 4) : List (Fin n) :=
  if u = 0 ∧ v = 1 then twoChordArc n 0 R
  else if u = 1 ∧ v = 0 then (twoChordArc n 0 R).reverse
  else if u = 1 ∧ v = 2 then twoChordArc n R (P - R)
  else if u = 2 ∧ v = 1 then (twoChordArc n R (P - R)).reverse
  else if u = 2 ∧ v = 3 then twoChordArc n P (Q - P)
  else if u = 3 ∧ v = 2 then (twoChordArc n P (Q - P)).reverse
  else if u = 3 ∧ v = 0 then twoChordArc n Q (n - Q)
  else if u = 0 ∧ v = 3 then (twoChordArc n Q (n - Q)).reverse
  else if u = 0 ∧ v = 2 then [twoChordVertex n 0, twoChordVertex n P]
  else if u = 2 ∧ v = 0 then [twoChordVertex n P, twoChordVertex n 0]
  else if u = 1 ∧ v = 3 then [twoChordVertex n R, twoChordVertex n Q]
  else if u = 3 ∧ v = 1 then [twoChordVertex n Q, twoChordVertex n R]
  else []

/-- The track from `0` to `1` is the arc from `w₀` to `w_R`. -/
@[simp] theorem twoChordTrack_zero_one : twoChordTrack n P R Q 0 1 = twoChordArc n 0 R := rfl
/-- The track from `1` to `0` is the reversed arc from `w₀` to `w_R`. -/
@[simp] theorem twoChordTrack_one_zero : twoChordTrack n P R Q 1 0 = (twoChordArc n 0
    R).reverse := rfl
/-- The track from `1` to `2` is the arc from `w_R` to `w_P`. -/
@[simp] theorem twoChordTrack_one_two : twoChordTrack n P R Q 1 2 = twoChordArc n R (P - R) := rfl
/-- The track from `2` to `1` is the reversed arc from `w_R` to `w_P`. -/
@[simp] theorem twoChordTrack_two_one : twoChordTrack n P R Q 2 1 = (twoChordArc n R (P -
    R)).reverse := rfl
/-- The track from `2` to `3` is the arc from `w_P` to `w_Q`. -/
@[simp] theorem twoChordTrack_two_three : twoChordTrack n P R Q 2 3 = twoChordArc n P (Q - P) := rfl
/-- The track from `3` to `2` is the reversed arc from `w_P` to `w_Q`. -/
@[simp] theorem twoChordTrack_three_two : twoChordTrack n P R Q 3 2 = (twoChordArc n P (Q -
    P)).reverse := rfl
/-- The track from `3` to `0` is the arc from `w_Q` around to `w₀`. -/
@[simp] theorem twoChordTrack_three_zero : twoChordTrack n P R Q 3 0 = twoChordArc n Q (n -
    Q) := rfl
/-- The track from `0` to `3` is the reversed arc from `w_Q` around to `w₀`. -/
@[simp] theorem twoChordTrack_zero_three : twoChordTrack n P R Q 0 3 = (twoChordArc n Q (n -
    Q)).reverse := rfl
/-- The track from `0` to `2` is the chord `w₀ w_P`. -/
@[simp] theorem twoChordTrack_zero_two : twoChordTrack n P R Q 0 2 = [twoChordVertex n 0,
    twoChordVertex n P] := rfl
/-- The track from `2` to `0` is the chord `w_P w₀`. -/
@[simp] theorem twoChordTrack_two_zero : twoChordTrack n P R Q 2 0 = [twoChordVertex n P,
    twoChordVertex n 0] := rfl
/-- The track from `1` to `3` is the chord `w_R w_Q`. -/
@[simp] theorem twoChordTrack_one_three : twoChordTrack n P R Q 1 3 = [twoChordVertex n R,
    twoChordVertex n Q] := rfl
/-- The track from `3` to `1` is the chord `w_Q w_R`. -/
@[simp] theorem twoChordTrack_three_one : twoChordTrack n P R Q 3 1 = [twoChordVertex n Q,
    twoChordVertex n R] := rfl

/-- The position `k` lies strictly inside the arc of the cycle that forms the track for `uv`. -/
@[expose] def InTwoChordArc (n P R Q : ℕ) (u v : Fin 4) (k : ℕ) : Prop :=
  (((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ 0 < k ∧ k < R) ∨
  (((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧ R < k ∧ k < P) ∨
  (((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) ∧ P < k ∧ k < Q) ∨
  (((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)) ∧ Q < k ∧ k < n)

omit [NeZero n] in
private theorem IntV_symm {u v : Fin 4} {k : ℕ} (h : InTwoChordArc n P R Q u v k) : InTwoChordArc n
    P R Q v u k := by
  rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hk⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hk⟩ |
    ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hk⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hk⟩
  · exact Or.inl ⟨Or.inr ⟨h2, h1⟩, hk⟩
  · exact Or.inl ⟨Or.inl ⟨h2, h1⟩, hk⟩
  · exact Or.inr (Or.inl ⟨Or.inr ⟨h2, h1⟩, hk⟩)
  · exact Or.inr (Or.inl ⟨Or.inl ⟨h2, h1⟩, hk⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨h2, h1⟩, hk⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨h2, h1⟩, hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨h2, h1⟩, hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨h2, h1⟩, hk⟩))

/-- The edge of `K₄` whose track contains the cycle position `k` in its interior. -/
def twoChordArcEdge (P R Q : ℕ) (k : ℕ) : Sym2 (Fin 4) :=
  if k < R then s(0, 1) else if k < P then s(1, 2) else if k < Q then s(2, 3) else s(3, 0)

omit [NeZero n] in
/-- A position strictly inside the arc for `uv` belongs to the edge `uv` of `K₄`. -/
theorem twoChordArcEdge_eq_of_inTwoChordArc (hRP : R < P) (hPQ : P < Q)
    {u v : Fin 4} {k : ℕ} (h : InTwoChordArc n P R Q u v k) : s(u, v) = twoChordArcEdge P R Q
        k := by
  unfold InTwoChordArc at h
  unfold twoChordArcEdge
  rcases h with ⟨hp, hk⟩ | ⟨hp, hk⟩ | ⟨hp, hk⟩ | ⟨hp, hk⟩
  · rw [ite_eq_left (by omega : k < R)]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rw [ite_eq_right (by omega : ¬ k < R), ite_eq_left (by omega : k < P)]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rw [ite_eq_right (by omega : ¬ k < R), ite_eq_right (by omega : ¬ k < P),
        ite_eq_left (by omega : k < Q)]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rw [ite_eq_right (by omega : ¬ k < R), ite_eq_right (by omega : ¬ k < P),
        ite_eq_right (by omega : ¬ k < Q)]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

omit [NeZero n] in
private theorem IntV_avoid (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q)
    {u v : Fin 4} {k : ℕ} (h : InTwoChordArc n P R Q u v k) :
    k ≠ 0 ∧ k ≠ R ∧ k ≠ P ∧ k ≠ Q := by
  unfold InTwoChordArc at h
  rcases h with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩ <;> omega

omit [NeZero n] in
/-- A position strictly inside an arc is not the position of a branch-vertex. -/
theorem ne_twoChordPos_of_inTwoChordArc (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q)
    {u v : Fin 4} {k : ℕ} (h : InTwoChordArc n P R Q u v k) (x : Fin 4) : k ≠ twoChordPos P R Q
        x := by
  obtain ⟨e0, e1, e2, e3⟩ := IntV_avoid h0R hRP hPQ h
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    simp only [twoChordPos_zero, twoChordPos_one, twoChordPos_two, twoChordPos_three] <;> assumption

/-! ### The enumeration of ordered pairs of distinct `K₄`-vertices -/

private theorem fin4_pairs (u v : Fin 4) (huv : u ≠ v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  revert huv
  revert u v
  decide

end Tracks

/-! ## Per-pair verification of the track axioms -/

section TrackFacts

variable {n P R Q : ℕ} [NeZero n]

private theorem isTrackFrom_arc (hn2 : 2 ≤ n) (s len e : ℕ) (hlen : len < n)
    (he : e % n = (s + len) % n) :
    IsTrackFrom (twoChordCycle n P R Q) (twoChordArc n s len) (twoChordVertex n s) (twoChordVertex
        n e) := by
  refine ⟨⟨arc_ne_nil n s len, arc_nodup n s len hlen, ?_⟩, arc_head n s len, ?_⟩
  · intro i hi
    rw [twoChordArc_getElem, twoChordArc_getElem]
    exact twoChordCycle_adj_succ hn2 (s + i)
  · rw [arc_last]
    exact congrArg some ((cyc_eq_iff n (s + len) e).mpr he.symm)

/-- An edge of the chorded cycle between two cycle vertices is a track of length one. -/
private theorem isTrackFrom_twoChordVertex_pair {a b : ℕ} (hab : (twoChordCycle n P R Q).Adj
    (twoChordVertex n a) (twoChordVertex n b)) :
    IsTrackFrom (twoChordCycle n P R Q) [twoChordVertex n a, twoChordVertex n b] (twoChordVertex n
        a) (twoChordVertex n b) := by
  refine ⟨⟨by simp, by simp [hab.ne], ?_⟩, rfl, by simp⟩
  intro i hi
  have hlen : ([twoChordVertex n a, twoChordVertex n b] : List (Fin n)).length = 2 := rfl
  have hi0 : i = 0 := by omega
  subst hi0
  exact hab

private theorem arc_val_mem (s len e : ℕ) (hs : s < n) (hsl : s + len ≤ n) (he : e = (s + len) % n)
    {w : Fin n} (hw : w ∈ twoChordArc n s len) :
    w.val = s ∨ w.val = e ∨ (s < w.val ∧ w.val < s + len) := by
  rw [mem_twoChordArc_iff] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  simp only [twoChordVertex_val]
  rcases (by omega : t = 0 ∨ t = len ∨ (0 < t ∧ t < len)) with h | h | ⟨h1, h2⟩
  · left; rw [h, Nat.add_zero]; exact Nat.mod_eq_of_lt hs
  · right; left; rw [h, he]
  · right; right
    have hm : (s + t) % n = s + t := Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega

/-! ### Small facts about interiors of `Nodup` lists -/

/-- An interior vertex of a list lies on the list. -/
theorem mem_of_mem_trackInterior {W : Type*} {l : List W} {w : W} (h : w ∈ trackInterior l) :
    w ∈ l := List.tail_subset _ (List.dropLast_subset _ h)

private theorem ne_head_of_mem_trackInterior {W : Type*} {l : List W} {u w : W} (hnd : l.Nodup)
    (hh : l.head? = some u) (hw : w ∈ trackInterior l) : w ≠ u := by
  intro hwu
  have hcons : u :: l.tail = l := List.cons_head?_tail hh
  have hnd' : (u :: l.tail).Nodup := by rw [hcons]; exact hnd
  refine (List.nodup_cons.mp hnd').1 ?_
  rw [← hwu]
  exact List.dropLast_subset _ hw

private theorem ne_getLast_of_mem_trackInterior {W : Type*} {l : List W} {v w : W} (hnd : l.Nodup)
    (hl : l.getLast? = some v) (hw : w ∈ trackInterior l) : w ≠ v := by
  intro hwv
  have hcons : l.dropLast ++ [v] = l := List.dropLast_append_getLast? v hl
  have hnd' : (l.dropLast ++ [v]).Nodup := by rw [hcons]; exact hnd
  refine (List.nodup_append.mp hnd').2.2 v ?_ v (List.mem_singleton_self v) rfl
  rw [← hwv]
  have hw' : w ∈ l.dropLast.tail := by
    rw [List.tail_dropLast]
    exact hw
  exact List.tail_subset _ hw'

/-! ### The twelve tracks -/

variable (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)

include h0R hRP hPQ hQn

/-- `w₀` and `w_P` are adjacent in the chorded cycle. -/
theorem twoChordCycle_adj_first_chord : (twoChordCycle n P R Q).Adj (twoChordVertex n 0)
    (twoChordVertex n P) := by
  refine ⟨?_, Or.inr (Or.inl (Or.inl ⟨?_, ?_⟩))⟩
  · intro hc
    have := twoChordVertex_inj_of_lt n (show 0 < n by omega) (show P < n by omega) hc
    omega
  · rw [twoChordVertex_val, Nat.zero_mod]
  · rw [twoChordVertex_val, Nat.mod_eq_of_lt (show P < n by omega)]

omit h0R in
/-- `w_R` and `w_Q` are adjacent in the chorded cycle. -/
theorem twoChordCycle_adj_second_chord : (twoChordCycle n P R Q).Adj (twoChordVertex n R)
    (twoChordVertex n Q) := by
  refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
  · intro hc
    have := twoChordVertex_inj_of_lt n (show R < n by omega) (show Q < n by omega) hc
    omega
  · rw [twoChordVertex_val, Nat.mod_eq_of_lt (show R < n by omega)]
  · rw [twoChordVertex_val, Nat.mod_eq_of_lt (show Q < n by omega)]

/-- For `u ≠ v`, the track for `uv` is a track of the chorded cycle between the branch-vertices `u`
and `v`. -/
theorem twoChordTrack_isTrackFrom (u v : Fin 4) (huv : u ≠ v) :
    IsTrackFrom (twoChordCycle n P R Q) (twoChordTrack n P R Q u v) (twoChordBranch n P R Q u)
        (twoChordBranch n P R Q v) := by
  have hn2 : 2 ≤ n := by omega
  have hA1 : IsTrackFrom (twoChordCycle n P R Q) (twoChordArc n 0 R) (twoChordVertex n 0)
      (twoChordVertex n R) :=
    isTrackFrom_arc hn2 0 R R (by omega) (by rw [Nat.zero_add])
  have hA2 : IsTrackFrom (twoChordCycle n P R Q) (twoChordArc n R (P - R)) (twoChordVertex n R)
      (twoChordVertex n P) :=
    isTrackFrom_arc hn2 R (P - R) P (by omega) (by rw [show R + (P - R) = P from by omega])
  have hA3 : IsTrackFrom (twoChordCycle n P R Q) (twoChordArc n P (Q - P)) (twoChordVertex n P)
      (twoChordVertex n Q) :=
    isTrackFrom_arc hn2 P (Q - P) Q (by omega) (by rw [show P + (Q - P) = Q from by omega])
  have hA4 : IsTrackFrom (twoChordCycle n P R Q) (twoChordArc n Q (n - Q)) (twoChordVertex n Q)
      (twoChordVertex n 0) :=
    isTrackFrom_arc hn2 Q (n - Q) 0
      (by omega) (by rw [show Q + (n - Q) = n from by omega, Nat.mod_self, Nat.zero_mod])
  rcases fin4_pairs u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hA1
  · exact isTrackFrom_reverse_of_isTrackFrom hA1
  · exact hA2
  · exact isTrackFrom_reverse_of_isTrackFrom hA2
  · exact hA3
  · exact isTrackFrom_reverse_of_isTrackFrom hA3
  · exact hA4
  · exact isTrackFrom_reverse_of_isTrackFrom hA4
  · exact isTrackFrom_twoChordVertex_pair (twoChordCycle_adj_first_chord h0R hRP hPQ hQn)
  · exact isTrackFrom_twoChordVertex_pair (twoChordCycle_adj_first_chord h0R hRP hPQ hQn).symm
  · exact isTrackFrom_twoChordVertex_pair (twoChordCycle_adj_second_chord hRP hPQ hQn)
  · exact isTrackFrom_twoChordVertex_pair (twoChordCycle_adj_second_chord hRP hPQ hQn).symm

/-- Every track has at least two vertices. -/
theorem two_le_twoChordTrack_length (u v : Fin 4) (huv : u ≠ v) : 2 ≤ (twoChordTrack n P R Q u
    v).length := by
  rcases fin4_pairs u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [twoChordTrack_zero_one, twoChordTrack_one_zero, twoChordTrack_one_two,
      twoChordTrack_two_one, twoChordTrack_two_three, twoChordTrack_three_two,
      twoChordTrack_three_zero, twoChordTrack_zero_three, twoChordTrack_zero_two,
      twoChordTrack_two_zero, twoChordTrack_one_three, twoChordTrack_three_one,
      List.length_reverse, twoChordArc_length, List.length_cons, List.length_nil] <;> omega

omit h0R hRP hPQ hQn in
/-- The track from `v` to `u` is the reverse of the track from `u` to `v`. -/
theorem twoChordTrack_reverse (u v : Fin 4) (huv : u ≠ v) : twoChordTrack n P R Q v u =
    (twoChordTrack n P R Q u v).reverse := by
  rcases fin4_pairs u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

omit h0R in
/-- Every vertex of the track for `uv` is at the position of `u` or `v`, or strictly inside the arc
for `uv`. -/
theorem mem_twoChordTrack_cases (u v : Fin 4) (huv : u ≠ v) (w : Fin n) (hw : w ∈ twoChordTrack n P
    R Q u v) :
    w.val = twoChordPos P R Q u ∨ w.val = twoChordPos P R Q v ∨ InTwoChordArc n P R Q u v
        w.val := by
  have e1 : R = (0 + R) % n := by rw [Nat.zero_add, Nat.mod_eq_of_lt (show R < n by omega)]
  have e2 : P = (R + (P - R)) % n := by
    rw [show R + (P - R) = P from by omega, Nat.mod_eq_of_lt (show P < n by omega)]
  have e3 : Q = (P + (Q - P)) % n := by
    rw [show P + (Q - P) = Q from by omega, Nat.mod_eq_of_lt (show Q < n by omega)]
  have e4 : 0 = (Q + (n - Q)) % n := by
    rw [show Q + (n - Q) = n from by omega, Nat.mod_self]
  rcases fin4_pairs u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [twoChordTrack_zero_one, twoChordTrack_one_zero, twoChordTrack_one_two,
        twoChordTrack_two_one, twoChordTrack_two_three, twoChordTrack_three_two,
        twoChordTrack_three_zero, twoChordTrack_zero_three, twoChordTrack_zero_two,
        twoChordTrack_two_zero, twoChordTrack_one_three,
      twoChordTrack_three_one, List.mem_reverse, twoChordPos_zero, twoChordPos_one,
          twoChordPos_two, twoChordPos_three] at hw ⊢
  · rcases arc_val_mem 0 R R (by omega) (by omega) e1 hw with h | h | ⟨ha, hb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩))
  · rcases arc_val_mem 0 R R (by omega) (by omega) e1 hw with h | h | ⟨ha, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩))
  · rcases arc_val_mem R (P - R) P (by omega) (by omega) e2 hw with h | h | ⟨ha, hb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩)))
  · rcases arc_val_mem R (P - R) P (by omega) (by omega) e2 hw with h | h | ⟨ha, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩)))
  · rcases arc_val_mem P (Q - P) Q (by omega) (by omega) e3 hw with h | h | ⟨ha, hb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩))))
  · rcases arc_val_mem P (Q - P) Q (by omega) (by omega) e3 hw with h | h | ⟨ha, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩))))
  · rcases arc_val_mem Q (n - Q) 0 (by omega) (by omega) e4 hw with h | h | ⟨ha, hb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩))))
  · rcases arc_val_mem Q (n - Q) 0 (by omega) (by omega) e4 hw with h | h | ⟨ha, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩))))
  · rcases List.mem_cons.mp hw with rfl | hw2
    · exact Or.inl (by rw [twoChordVertex_val, Nat.zero_mod])
    · rw [List.mem_singleton] at hw2
      subst hw2
      exact Or.inr (Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show P < n by omega)]))
  · rcases List.mem_cons.mp hw with rfl | hw2
    · exact Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show P < n by omega)])
    · rw [List.mem_singleton] at hw2
      subst hw2
      exact Or.inr (Or.inl (by rw [twoChordVertex_val, Nat.zero_mod]))
  · rcases List.mem_cons.mp hw with rfl | hw2
    · exact Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show R < n by omega)])
    · rw [List.mem_singleton] at hw2
      subst hw2
      exact Or.inr (Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show Q < n by omega)]))
  · rcases List.mem_cons.mp hw with rfl | hw2
    · exact Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show Q < n by omega)])
    · rw [List.mem_singleton] at hw2
      subst hw2
      exact Or.inr (Or.inl (by rw [twoChordVertex_val, Nat.mod_eq_of_lt (show R < n by omega)]))

/-- The index of the branch-vertex `u` is its position. -/
theorem twoChordBranch_val (u : Fin 4) : (twoChordBranch n P R Q u).val = twoChordPos P R Q u := by
  simp only [twoChordBranch, twoChordVertex_val]
  exact Nat.mod_eq_of_lt (bp_lt h0R hRP hPQ hQn u)

/-- Every interior vertex of the track for `uv` lies strictly inside the arc for `uv`. -/
theorem inTwoChordArc_of_mem_trackInterior (u v : Fin 4) (huv : u ≠ v) (w : Fin n)
    (hw : w ∈ trackInterior (twoChordTrack n P R Q u v)) : InTwoChordArc n P R Q u v w.val := by
  obtain ⟨⟨-, hnd, -⟩, hh, hl⟩ := twoChordTrack_isTrackFrom h0R hRP hPQ hQn u v huv
  have hwu : w ≠ twoChordBranch n P R Q u := ne_head_of_mem_trackInterior hnd hh hw
  have hwv : w ≠ twoChordBranch n P R Q v := ne_getLast_of_mem_trackInterior hnd hl hw
  rcases mem_twoChordTrack_cases hRP hPQ hQn u v huv w (mem_of_mem_trackInterior hw) with h | h | h
  · exact absurd (Fin.val_injective (h.trans (twoChordBranch_val h0R hRP hPQ hQn u).symm)) hwu
  · exact absurd (Fin.val_injective (h.trans (twoChordBranch_val h0R hRP hPQ hQn v).symm)) hwv
  · exact h

end TrackFacts

end PaperLib.PerfectGraph
