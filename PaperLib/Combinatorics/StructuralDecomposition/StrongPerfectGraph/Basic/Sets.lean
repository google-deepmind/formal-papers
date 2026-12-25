/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Set.Card

/-!
# Small facts about sets

This file collects facts about choosing elements of a set with at least three or four elements,
about sets that contain all but at most one element of another set, and about elements that lie
among three given ones.

## Main results

* `exists_mem_ne_pair`, `exists_mem_ne_triple`: an element that avoids two or three given ones
* `two_le_ncard_inter`: two sets that share at least two elements

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A set `{a, b}` has at most two elements. -/
theorem encard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).encard ≤ 2 := by
  have h := Set.encard_insert_le ({b} : Set α) a
  rwa [Set.encard_singleton, one_add_one_eq_two] at h

/-- A set `{a, b}` has at most two elements. This is the version for `Set.ncard`. -/
theorem ncard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 := by
  have h := Set.ncard_insert_le a ({b} : Set α)
  rwa [Set.ncard_singleton] at h

/-- A set with at least three elements has an element other than two given ones. -/
theorem exists_mem_ne_pair {α : Type*} {t : Set α} (ht : 3 ≤ t.ncard) (a b : α) :
    ∃ x ∈ t, x ≠ a ∧ x ≠ b := by
  obtain ⟨x, hx, hn⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard ((ncard_pair_le_two a b).trans_lt ht)
  exact ⟨x, hx, fun he => hn (Or.inl he), fun he => hn (Or.inr he)⟩

/-- A set with at least four elements contains an element distinct from three given ones. -/
theorem exists_mem_ne_triple {α : Type*} {t : Set α} (ht : 4 ≤ t.ncard) (a b c : α) :
    ∃ x ∈ t, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have h : ({a, b, c} : Set α).ncard < t.ncard := by
    have h₁ := Set.ncard_insert_le a ({b, c} : Set α)
    have h₂ := Set.ncard_insert_le b ({c} : Set α)
    rw [Set.ncard_singleton] at h₂
    omega
  obtain ⟨x, hx, hn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h
  exact ⟨x, hx, fun he => hn (Or.inl he), fun he => hn (Or.inr (Or.inl he)),
    fun he => hn (Or.inr (Or.inr he))⟩

/-- If `s` has at least three elements and at most one of them is not in `t`, then at least two
elements of `s` are in `t`. -/
theorem two_le_ncard_inter {α : Type*} {s t : Set α} (hs : 3 ≤ s.ncard)
    (h : (s \ t).Subsingleton) : 2 ≤ (s ∩ t).ncard := by
  have hcard := Set.ncard_inter_add_ncard_sdiff_eq_ncard s t (Set.finite_of_ncard_pos (by omega))
  have := h.finite.to_subtype
  have hle := Set.ncard_le_one_iff_subsingleton.mpr h
  omega

/-- A finite set that contains four distinct elements has at least four elements. -/
theorem four_le_ncard {α : Type*} {s : Set α} (hs : s.Finite) {a b c d : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ s.ncard :=
  (Set.three_lt_ncard_iff hs).mpr ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩

/-- If `{a, b, c}` has three elements, then `a`, `b` and `c` are distinct. -/
theorem ne_of_ncard_triple_eq_three {V : Type*} {a b c : V} (h : ({a, b, c} : Set V).ncard = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have key : ∀ x y : V, ({x, y} : Set V).ncard ≠ 3 := fun x y => by
    have := ncard_pair_le_two x y
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact key _ _ (by simpa using h)

/-- Four distinct elements cannot all be among three given ones. -/
theorem false_of_four_distinct_in_three {α : Type*} {a b c d u v w : α}
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w)
    (hc : c = u ∨ c = v ∨ c = w) (hd : d = u ∨ d = v ∨ d = w)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

end PaperLib.PerfectGraph
