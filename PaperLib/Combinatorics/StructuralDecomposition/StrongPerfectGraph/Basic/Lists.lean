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
public import Mathlib.Data.Set.Defs
public import Batteries.Data.List.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path

/-!
# Small facts about lists

This file collects facts about entries of lists that are used in many places: the first and last
entries, membership in the tail or in an initial piece, and rotations of a list without repeated
entries.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In a list without repeated entries that starts with `x`, the tail holds every entry except `x`.
-/
theorem mem_tail_iff_of_nodup {V : Type*} {l : List V} (hnd : l.Nodup) {x : V} (hx : l.head? =
    some x)
    {z : V} : z ∈ l.tail ↔ (z ∈ l ∧ z ≠ x) := by
  cases l with
  | nil => simp at hx
  | cons y t =>
      have hyx : y = x := by simpa using hx
      subst hyx
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.tail_cons]
      constructor
      · intro h
        refine ⟨List.mem_cons_of_mem _ h, ?_⟩
        rintro rfl
        exact hnd'.1 h
      · rintro ⟨h, hne⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hne
        · exact h

/-- A vertex lies in `l.tail` exactly when it is `l[i]` for some `i ≥ 1`. -/
theorem mem_tail_iff_exists_getElem {V : Type*} {l : List V} {x : V} :
    x ∈ l.tail ↔ ∃ (i : ℕ) (h : i < l.length), 1 ≤ i ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hl : l.tail.length = l.length - 1 := by simp
    rw [hl] at hi
    exact ⟨i + 1, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hi1, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ⟨j, by simp only [List.length_tail]; omega, by simp⟩

/-- If `l'` is `l` or its reverse, then a vertex lies on `l'` exactly when it lies on `l`. -/
theorem mem_iff_mem_of_eq_or_reverse {V : Type*} {l l' : List V} (h : l' = l ∨ l' = l.reverse) (v
    : V) :
    v ∈ l' ↔ v ∈ l := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact List.mem_reverse

/-- The last entry of a nonempty list is its entry at position `l.length - 1`. -/
theorem getLast?_eq_getElem_pred {W : Type*} {l : List W} (h : 0 < l.length) :
    l.getLast? = some (l[l.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

/-- Indexing into a list tail shifts the index by one. -/
theorem getElem_tail_eq_succ {α : Type*} (l : List α) {i : ℕ} (h : i < l.tail.length)
    (h' : i + 1 < l.length) : l.tail[i]'h = l[i + 1]'h' := by
  simp [List.getElem_tail]

/-- Indexing into a reversed list reverses the index. -/
theorem getElem_reverse_eq {α : Type*} (l : List α) {i : ℕ} (h : i < l.reverse.length)
    (h' : l.length - 1 - i < l.length) : l.reverse[i]'h = l[l.length - 1 - i]'h' := by
  simp [List.getElem_reverse]

/-- In a list without repeated entries, the last entry does not occur before the end. -/
theorem getLast_notMem_dropLast {α : Type*} {l : List α} (hnd : l.Nodup) {x : α}
    (hh : l.getLast? = some x) : x ∉ l.dropLast := by
  have hne : l ≠ [] := by rintro rfl; simp at hh
  have hx : l.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at hh
    exact Option.some_injective _ hh
  have heq : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
  rw [hx] at heq
  intro hmem
  rw [← heq, List.nodup_append] at hnd
  exact hnd.2.2 x hmem x (by simp) rfl

/-- In a list without repeated entries, the first entry does not occur again. -/
theorem head_notMem_tail_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) {x : α}
    (hh : l.head? = some x) : x ∉ l.tail := by
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some_inj] at hh
    subst hh
    simpa using (List.nodup_cons.mp hnd).1

/-- An entry of a list that differs from the first entry lies in the tail. -/
theorem mem_tail_of_ne_head {α : Type*} {l : List α} {x y : α} (hx : x ∈ l)
    (hh : l.head? = some y) (hne : x ≠ y) : x ∈ l.tail := by
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some_inj] at hh
    rcases List.mem_cons.mp hx with h | h
    · exact absurd (h.trans hh) hne
    · exact h

/-- The first entry of a nonempty list is its entry at position `0`. -/
theorem head?_eq_getElem_zero {V : Type*} (l : List V) (h : 0 < l.length) : l.head? = some
    (l[0]'h) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]

/-- If rotating a nodup list puts `l[k]` at the head, then the rotation equals `l.rotate k`. -/
theorem rotate_index {α : Type*} {l : List α} (hnd : l.Nodup) {i k : ℕ}
    (hk : k < l.length) (h : (l.rotate i).head? = some (l[k]'hk)) :
    l.rotate i = l.rotate k := by
  have hpos : 0 < l.length := by omega
  have hposr : 0 < (l.rotate i).length := by rw [List.length_rotate]; omega
  have h0 : ((l.rotate i)[0]'hposr) = (l[k]'hk) := getElem_zero_of_head? h hposr
  have hmodlt : i % l.length < l.length := Nat.mod_lt _ hpos
  have hget : ((l.rotate i)[0]'hposr) = (l[i % l.length]'hmodlt) := by
    simp only [List.getElem_rotate, Nat.zero_add]
  rw [hget] at h0
  have hik : i % l.length = k := hnd.getElem_inj_iff.mp h0
  rw [← List.rotate_mod l i, hik]

/-- Rotating `L` to the cyclic successor `b` of `a` puts `L[b]` at the head and `L[a]` at the
end. -/
theorem head?_getLast?_rotate_succ {α : Type*} (L : List α) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) (h : b = (a + 1) % L.length) :
    (L.rotate b).head? = some ((L)[b]'hb) ∧ (L.rotate b).getLast? = some ((L)[a]'ha) := by
  have hlen : (L.rotate b).length = L.length := List.length_rotate ..
  have hpos : 0 < (L.rotate b).length := by omega
  have hlastlt : (L.rotate b).length - 1 < (L.rotate b).length := by omega
  constructor
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    congr 1; rw [List.getElem_rotate]
    exact getElem_eq_of_index_eq L (by rw [Nat.zero_add, Nat.mod_eq_of_lt hb]) (Nat.mod_lt _ (by
        omega)) hb
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlastlt]
    congr 1; simp only [List.getElem_rotate, List.length_rotate]
    exact getElem_eq_of_index_eq L (pred_add_succ_mod_eq ha h) (Nat.mod_lt _ (by omega)) ha

/-- An element of `l.take k` occurs in `l` at an index strictly less than `k`. -/
theorem mem_take_index {V : Type*} {l : List V} {k : ℕ} {x : V}
    (hx : x ∈ l.take k) :
    ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i]'hi = x := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_take] at hi
  refine ⟨i, by omega, by omega, by simpa only [List.getElem_take] using hix⟩

/-- If `R[i₀] ∈ A` and `R[j₀] ∈ B` with `i₀ < j₀`, then there are positions `i₀ ≤ i < j ≤ j₀` with
`R[i] ∈ A`, `R[j] ∈ B`, and no position strictly between them in `A` or in `B`. -/
theorem exists_clean_indices {W : Type*} {R : List W} {A B : Set W} :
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

/-- The second entry of a list, read off its tail. -/
theorem tail_head?_getElem {W : Type*} {l : List W} (h : 1 < l.length) :
    l.tail.head? = some (l[1]'h) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)]
  simp

/-- The last vertex of `p.dropLast` is `p[p.length - 2]`. -/
theorem dropLast_getLast?_eq {V : Type*} (p : List V) (h : 2 ≤ p.length) :
    p.dropLast.getLast? = some (p[p.length - 2]'(by omega)) := by
  have hlen : p.dropLast.length = p.length - 1 := by simp
  have hlt : p.dropLast.length - 1 < p.dropLast.length := by omega
  have hidx : p.dropLast.length - 1 = p.length - 2 := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt, List.getElem_dropLast]
  simp only [hidx]

/-- Every contiguous sublist of `P` is a slice `(P.drop a).take r.length`. -/
theorem infix_eq_slice {V : Type*} (r P : List V) (h : r <:+: P) :
    ∃ a : ℕ, a + r.length ≤ P.length ∧ r = (P.drop a).take r.length := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨s.length, ?_, ?_⟩
  · have : P.length = s.length + r.length + t.length := by
      rw [← hst, List.length_append, List.length_append]
    omega
  · rw [← hst, List.append_assoc, List.drop_left, List.take_left]

/-- Every slice `(P.drop a).take m` is a contiguous sublist of `P`. -/
theorem slice_infix {V : Type*} (P : List V) (a m : ℕ) : (P.drop a).take m <:+: P := by
  exact ⟨P.take a, (P.drop a).drop m, by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩

/-- Every vertex of `P.drop i` is `P[k]` for some `k ≥ i`. -/
theorem mem_drop_index {V : Type*} {P : List V} {i : ℕ} {w : V} (hw : w ∈ P.drop i) :
    ∃ k, ∃ hk : k < P.length, i ≤ k ∧ (P[k]'hk) = w := by
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
  have hik : i + k < P.length := by
    simp only [List.length_drop] at hk; omega
  exact ⟨i + k, hik, by omega, by simpa only [List.getElem_drop] using hkw⟩

/-- A rotation of a list with no repeated entry is determined by its first entry. -/
theorem rotate_eq_rotate_of_head {V : Type*} {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have heq : H[i % H.length]'hmod = w := Option.some.inj hhead
  have hij : i % H.length = j := hnd.getElem_inj_iff.mp (heq.trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

/-- The last vertex of `p.dropLast.dropLast` is `p[p.length - 3]`. -/
theorem dropLast_dropLast_getLast?_eq {V : Type*} (p : List V) (h : 3 ≤ p.length) :
    p.dropLast.dropLast.getLast? = some (p[p.length - 3]'(by omega)) := by
  have hlen : p.dropLast.length = p.length - 1 := by simp
  have h2 : 2 ≤ p.dropLast.length := by omega
  have hstep := dropLast_getLast?_eq p.dropLast h2
  have hidx : p.dropLast.length - 2 = p.length - 3 := by omega
  rw [hstep, List.getElem_dropLast]
  simp only [hidx]

end PaperLib.PerfectGraph
