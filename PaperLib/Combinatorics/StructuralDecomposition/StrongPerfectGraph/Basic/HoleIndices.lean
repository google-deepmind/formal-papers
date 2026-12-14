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
public import Mathlib.Tactic.ToDual
public import Batteries.Data.List.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Index arithmetic for holes

Many steps about long holes reduce to arithmetic on positions modulo the length. This file proves
that on a cycle of length at least five two distinct vertices have at most one common neighbour, and
that any vertex of a list can be rotated to the front. It also gives a tool for rewriting the index
of a list entry.

## Main results

* `two_common_nbrs`: at most one common neighbour on a long cycle
* `exists_rotate_head`: rotating a vertex to the front

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

-- `List.length_rotate` is kept in the `simp only` sets on purpose: without it, `rw`ing the
-- length after `getElem_rotate` is a motive error.

namespace PaperLib.PerfectGraph

/-- Entries of a list at equal positions are equal. This avoids rewriting inside the index of
`l[i]`. -/
theorem getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by
  subst h; rfl

/-! ## Two distance facts on a cycle -/

/-- On a cycle of length `≥ 6` with `ab` a
cyclically consecutive pair, a cyclic neighbour `e` of `a` other than `b` and a cyclic neighbour
`f` of `b` other than `a` are at cyclic distance `3`, hence not cyclically consecutive. -/
private theorem hole_no_short_chord {n a b e f : ℕ} (hn6 : 6 ≤ n) (ha : a < n) (hb : b < n)
    (he : e < n) (hf : f < n)
    (hst : b = (a + 1) % n ∨ a = (b + 1) % n)
    (hsz : e = (a + 1) % n ∨ a = (e + 1) % n) (heb : e ≠ b)
    (htz : f = (b + 1) % n ∨ b = (f + 1) % n) (hfa : f ≠ a) :
    ¬ (f = (e + 1) % n ∨ e = (f + 1) % n) := by
  simp only [succ_mod_eq ha, succ_mod_eq hb, succ_mod_eq he,
    succ_mod_eq hf] at hst hsz htz ⊢
  split_ifs at hst hsz htz ⊢ <;> omega

/-- On a cycle of length at least five, two distinct positions cannot have two distinct common
neighbouring positions. -/
theorem two_common_nbrs {m a b e f : ℕ} (h5 : 5 ≤ m) (ha : a < m) (hb : b < m)
    (he : e < m) (hf : f < m) (hab : a ≠ b) (hef : e ≠ f)
    (h1 : e = (a + 1) % m ∨ a = (e + 1) % m) (h2 : e = (b + 1) % m ∨ b = (e + 1) % m)
    (h3 : f = (a + 1) % m ∨ a = (f + 1) % m) (h4 : f = (b + 1) % m ∨ b = (f + 1) % m) :
    False := by
  simp only [succ_mod_eq ha, succ_mod_eq hb, succ_mod_eq he,
    succ_mod_eq hf] at h1 h2 h3 h4
  split_ifs at h1 h2 h3 h4 <;> omega

/-! ## Cutting a cycle at a named edge -/

/-- `(m - 1 + b) % m = a` when `b` is the cyclic successor of `a`. -/
private theorem rot_last {m a b : ℕ} (ha : a < m) (h : b = (a + 1) % m) : (m - 1 + b) % m = a := by
  rcases (by omega : a + 1 < m ∨ a + 1 = m) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    subst h
    rw [show m - 1 + (a + 1) = m + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.mod_self] at h
    subst h
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Cutting a cycle at a named edge.**  If `b` is the cyclic successor of `a` in `L`, then the
rotation `L.rotate b` runs from `L[b]` round to `L[a]`.  This is the rotation in terms of which
`IsLeapForHole` (and the path `C \ e`) is stated. -/
private theorem rot_head_last {α : Type*} (L : List α) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) (h : b = (a + 1) % L.length) :
    (L.rotate b).head? = some ((L)[b]'hb) ∧ (L.rotate b).getLast? = some ((L)[a]'ha) := by
  have hlen : (L.rotate b).length = L.length := List.length_rotate ..
  have hpos : 0 < (L.rotate b).length := by omega
  constructor
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    congr 1
    have hlt : (0 + b) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hg : ((L.rotate b)[0]'hpos) = ((L)[(0 + b) % L.length]'hlt) := by
      simp only [List.getElem_rotate]
    rw [hg]
    exact getElem_congr_idx L hlt hb (by rw [Nat.zero_add, Nat.mod_eq_of_lt hb])
  · rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (L.rotate b).length - 1 < (L.rotate b).length by omega)]
    congr 1
    have hlt : (L.length - 1 + b) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hg : ((L.rotate b)[(L.rotate b).length - 1]'(by omega))
        = ((L)[(L.length - 1 + b) % L.length]'hlt) := by
      simp only [List.getElem_rotate, List.length_rotate]
    rw [hg]
    exact getElem_congr_idx L hlt ha (rot_last ha h)

/-- Every member `z` of a list `L` is the first entry of some rotation of `L`. -/
theorem exists_rotate_head {α : Type*} {L : List α} {z : α} (hz : z ∈ L) :
    ∃ r : ℕ, ∀ (h : 0 < (L.rotate r).length), ((L.rotate r)[0]'h) = z := by
  obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
  refine ⟨j, ?_⟩
  intro h
  have hjlt : (0 + j) % L.length < L.length := Nat.mod_lt _ (by omega)
  have hg : ((L.rotate j)[0]'h) = ((L)[(0 + j) % L.length]'hjlt) := by
    simp only [List.getElem_rotate]
  rw [hg]
  exact (getElem_congr_idx L hjlt hj (by rw [Nat.zero_add, Nat.mod_eq_of_lt hj])).trans hjz

end PaperLib.PerfectGraph
