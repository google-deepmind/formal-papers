/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
import Batteries.Data.List.Basic
import Mathlib.Tactic.TypeStar

/-!
# Facts about the entries of a list

This file relates the entries of a list to their positions, for the whole list, for an initial or a
final piece, and for the piece `(l.drop i).take (j - i + 1)` between the positions `i` and `j`. It
also describes the list without its first or its last entry when no entry is repeated.

## Main results

* `mem_take_succ_iff_exists_getElem`, `mem_drop_iff_exists_le_getElem`: the entries of an initial
  and of a final piece
* `mem_slice_iff`: the entries of the piece between two positions
* `mem_tail_iff_of_nodup`, `mem_dropLast_iff_of_nodup`: the list without its first or last entry

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {l : List V} {u v : V}

/-! ### Lists by their entries -/

/-- A list with two different entries has at least two entries. -/
theorem two_le_length_of_mem_ne {x y : V} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    2 ≤ l.length := by
  match l, hx, hy with
  | [], hx, _ => exact absurd hx List.not_mem_nil
  | [z], hx, hy =>
    exact absurd ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm) hxy
  | _ :: _ :: _, _, _ => exact Nat.le_add_left 2 _

/-- The set of entries of a list without repeated entries has as many elements as the list. -/
theorem ncard_setOf_mem (h : l.Nodup) : {x : V | x ∈ l}.ncard = l.length := by
  classical
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]

/-! ### The first and the last entry -/

/-- If the first entry of `l` is `u`, then `l[0] = u`. -/
theorem getElem_zero_of_head? (h : l.head? = some u) (hlen : 0 < l.length) :
    l[0]'hlen = u := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at h
  exact Option.some_injective _ h

/-- If the last entry of `l` is `v`, then `l[l.length - 1] = v`. -/
theorem getElem_last_of_getLast? (h : l.getLast? = some v) (hlen : 0 < l.length) :
    l[l.length - 1]'(by omega) = v := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)]
    at h
  exact Option.some_injective _ h

/-- In a list without repeated entries that starts with `x`, the tail holds every entry except `x`.
-/
theorem mem_tail_iff_of_nodup (hnd : l.Nodup) {x : V} (hx : l.head? = some x) {z : V} :
    z ∈ l.tail ↔ (z ∈ l ∧ z ≠ x) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hx
  have := (List.nodup_cons.mp hnd).1
  simp only [List.tail_cons, List.mem_cons]
  grind

/-- In a list without repeated entries that ends with `y`, the list without its last entry holds
every entry except `y`. -/
theorem mem_dropLast_iff_of_nodup (hnd : l.Nodup) {y : V} (hy : l.getLast? = some y) {x : V} :
    x ∈ l.dropLast ↔ (x ∈ l ∧ x ≠ y) := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have := List.disjoint_of_nodup_append hnd
  simp only [List.dropLast_concat, List.mem_append, List.mem_singleton]
  grind

/-! ### Pieces of a list -/

/-- An entry lies in `l.take k` exactly when it is `l[t]` for some `t < k`. -/
theorem mem_take_iff_exists_getElem {k : ℕ} {y : V} :
    y ∈ l.take k ↔ ∃ (t : ℕ) (ht : t < l.length), t < k ∧ l[t]'ht = y := by
  rw [List.mem_take_iff_getElem]
  exact exists_congr fun t => ⟨fun ⟨h, e⟩ => ⟨by omega, by omega, e⟩,
    fun ⟨h, hk, e⟩ => ⟨by omega, e⟩⟩

/-- An entry lies in `l.take (k + 1)` exactly when it is `l[t]` for some `t ≤ k`. -/
theorem mem_take_succ_iff_exists_getElem {k : ℕ} {y : V} :
    y ∈ l.take (k + 1) ↔ ∃ (t : ℕ) (ht : t < l.length), t ≤ k ∧ l[t]'ht = y := by
  simpa only [Nat.lt_add_one_iff] using mem_take_iff_exists_getElem (l := l) (k := k + 1) (y := y)

/-- An entry lies in `l.drop k` exactly when it is `l[i]` for some `i ≥ k`. -/
theorem mem_drop_iff_exists_le_getElem {k : ℕ} {v : V} :
    v ∈ l.drop k ↔ ∃ i, ∃ hi : i < l.length, k ≤ i ∧ l[i]'hi = v := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨k + j, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, hki, rfl⟩
    exact ⟨i - k, by omega, getElem_congr_idx (by omega)⟩

/-- The piece of `l` from position `i` to position `j` has `j - i + 1` entries. -/
theorem length_slice (l : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    ((l.drop i).take (j - i + 1)).length = j - i + 1 := by
  simp only [List.length_take, List.length_drop]
  omega

/-- The `k`-th entry of the piece of `l` starting at position `i` is the entry of `l` at position
`i + k`. -/
theorem getElem_slice (l : List V) {i j k : ℕ}
    (h : k < ((l.drop i).take (j - i + 1)).length) :
    ((l.drop i).take (j - i + 1))[k] =
      l[i + k]'(by simp only [List.length_take, List.length_drop] at h; omega) := by
  simp only [List.getElem_take, List.getElem_drop]

/-- The entries of the piece of `l` from position `i` to position `j` are the `l[k]` with
`i ≤ k ≤ j`. -/
theorem mem_slice_iff (l : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) {x : V} :
    x ∈ (l.drop i).take (j - i + 1) ↔
      ∃ (k : ℕ) (hk : k < l.length), i ≤ k ∧ k ≤ j ∧ l[k]'hk = x := by
  have hlen := length_slice l hij hj
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨i + n, by omega, by omega, by omega, (getElem_slice l hn).symm⟩
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact ⟨k - i, by omega, (getElem_slice l _).trans (getElem_congr_idx (by omega))⟩

end PaperLib.PerfectGraph
