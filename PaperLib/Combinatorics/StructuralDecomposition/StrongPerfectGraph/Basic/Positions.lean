/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.TypeStar

/-!
# Positions in a list

This file defines the set of the positions of the entries of a list that have a given property. A
position is a natural number below the length of the list, and positions are counted from zero. The
first entry with the property `p` in the list `l` is at position `i` exactly when `IsLeast
(positions l p) i`, and the last one is at position `i` exactly when `IsGreatest (positions l p) i`.

## Main definitions

* `positions`: the positions of the entries of a list with a given property

## Main results

* `exists_isLeast_positions`, `exists_isGreatest_positions`: the first and the last position
* `getElem_iff_eq_of_isLeast`, `getElem_iff_eq_of_isGreatest`: the entries up to the first position
  and from the last position on
* `isGreatest_positions_reverse`, `isLeast_positions_reverse`: positions in the reversed list

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {l : List V} {p : V → Prop} {i : ℕ}

/-- The set of the positions in the list `l` of the entries with the property `p`. -/
@[expose] def positions (l : List V) (p : V → Prop) : Set ℕ :=
  {i | ∃ hi : i < l.length, p l[i]}

/-- A position is smaller than the length of the list. -/
theorem lt_length_of_mem_positions (h : i ∈ positions l p) : i < l.length :=
  h.fst

/-- If some entry of a list has a property, then there is a first one. -/
theorem exists_isLeast_positions (h : ∃ x ∈ l, p x) : ∃ i, IsLeast (positions l p) i := by
  obtain ⟨x, hx, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨_, isLeast_csInf ⟨i, hi, hp⟩⟩

/-- If some entry of a list has a property, then there is a last one. -/
theorem exists_isGreatest_positions (h : ∃ x ∈ l, p x) : ∃ i, IsGreatest (positions l p) i := by
  obtain ⟨x, hx, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hbdd : BddAbove (positions l p) :=
    ⟨l.length, fun _ hj => (lt_length_of_mem_positions hj).le⟩
  exact ⟨_, Nat.sSup_mem ⟨i, hi, hp⟩ hbdd, fun _ => le_csSup hbdd⟩

/-- Up to the first position of an entry with the property `p`, no other entry has the property. -/
theorem getElem_iff_eq_of_isLeast (h : IsLeast (positions l p) i) {t : ℕ} (ht : t < l.length)
    (hti : t ≤ i) : p l[t] ↔ t = i :=
  ⟨fun hp => le_antisymm hti (h.2 ⟨ht, hp⟩), fun he => by subst he; exact h.1.snd⟩

/-- From the last position of an entry with the property `p` on, no other entry has the property. -/
theorem getElem_iff_eq_of_isGreatest (h : IsGreatest (positions l p) i) {t : ℕ}
    (ht : t < l.length) (hit : i ≤ t) : p l[t] ↔ t = i :=
  ⟨fun hp => le_antisymm (h.2 ⟨ht, hp⟩) hit, fun he => by subst he; exact h.1.snd⟩

/-- An entry at position `i` of the reversed list is at position `l.length - 1 - i` of the list. -/
private theorem mem_positions_reverse_iff :
    i ∈ positions l.reverse p ↔ i < l.length ∧ l.length - 1 - i ∈ positions l p := by
  simp only [positions, Set.mem_ofPred_eq, List.getElem_reverse, List.length_reverse]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, by omega, h⟩, fun ⟨hi, _, h⟩ => ⟨hi, h⟩⟩

/-- Reversing a list turns the first position of an entry with a property into the last one. -/
theorem isGreatest_positions_reverse (h : IsLeast (positions l p) i) :
    IsGreatest (positions l.reverse p) (l.length - 1 - i) := by
  have hi := lt_length_of_mem_positions h.1
  refine ⟨mem_positions_reverse_iff.mpr ⟨by omega, ?_⟩, fun t ht => ?_⟩
  · rw [Nat.sub_sub_self (by omega)]
    exact h.1
  · obtain ⟨htl, ht⟩ := mem_positions_reverse_iff.mp ht
    have := h.2 ht
    omega

/-- Reversing a list turns the last position of an entry with a property into the first one. -/
theorem isLeast_positions_reverse (h : IsGreatest (positions l p) i) :
    IsLeast (positions l.reverse p) (l.length - 1 - i) := by
  obtain ⟨j, hj⟩ := exists_isLeast_positions
    ⟨l[i]'h.1.fst, List.mem_reverse.mpr (List.getElem_mem _), h.1.snd⟩
  have hij := h.unique (by simpa using isGreatest_positions_reverse hj)
  have hjl := lt_length_of_mem_positions hj.1
  rw [List.length_reverse] at hjl
  rwa [show l.length - 1 - i = j by omega]

end PaperLib.PerfectGraph
