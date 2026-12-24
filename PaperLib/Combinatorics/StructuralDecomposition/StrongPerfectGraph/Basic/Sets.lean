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

This file collects facts about unions of three sets and about choosing elements of a set with at
least three elements.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A set with at least three elements has an element other than two given ones. -/
theorem exists_mem_ne_pair {α : Type*} {t : Set α} (ht : 3 ≤ t.ncard) (a b : α) :
    ∃ x ∈ t, x ≠ a ∧ x ≠ b := by
  by_contra h
  push Not at h
  have hsub : t ⊆ ({a, b} : Set α) := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (h x hx hxa)
  have hcard : t.ncard ≤ ({a, b} : Set α).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hp : ({a, b} : Set α).ncard ≤ 2 := by
    simpa using Set.ncard_insert_le a ({b} : Set α)
  omega

/-- The union `A ∪ B ∪ C` does not depend on the order of `A` and `B`. -/
theorem union3_comm {V : Type*} (A B C : Set V) : A ∪ B ∪ C = B ∪ A ∪ C := by
  rw [Set.union_comm A B]

/-- If `{a, b, c}` has three elements, then `a`, `b` and `c` are distinct. -/
theorem ne_of_ncard_triple_eq_three {V : Type*} {a b c : V} (h : ({a, b, c} : Set V).ncard = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have pair_le : ∀ p q : V, ({p, q} : Set V).ncard ≤ 2 := by
    intro p q
    have hh := Set.ncard_insert_le p ({q} : Set V)
    simpa using hh
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have he : ({a, a, c} : Set V) = {a, c} := by ext; simp
    rw [he] at h
    exact (by have := pair_le a c; omega)
  · have he : ({a, b, a} : Set V) = {a, b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h
    exact (by have := pair_le a b; omega)
  · have he : ({a, b, b} : Set V) = {a, b} := by ext; simp
    rw [he] at h
    exact (by have := pair_le a b; omega)

end PaperLib.PerfectGraph
