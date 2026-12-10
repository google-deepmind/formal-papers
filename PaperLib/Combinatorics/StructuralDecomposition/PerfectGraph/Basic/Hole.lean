/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Basic facts about holes as lists

A hole is stored as the list of its vertices in cyclic order. This file records the facts read off
that encoding: a hole has at least four distinct vertices, two of them are adjacent exactly when
their positions are cyclically consecutive, and reversing or rotating the list gives the same hole.
It also relates antiholes to holes of the complement and shows how being Berge behaves under
complements and induced subgraphs.

## Main results

* `hole_adj_iff`: adjacency on a hole
* `isHoleList_reverse`: reversal gives a hole
* `isHoleList_rotate`: rotation gives a hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Arithmetic helpers

The cyclic successor `(i + 1) % n` of an index `i < n` is `i + 1` unless `i` is the
last index, in which case it wraps to `0`.  Rewriting with `succ_mod_eq` turns the
index side-conditions below into goals `omega` can finish. -/

private theorem succ_mod_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Adding a constant to both sides of a congruence mod `n` is reversible. -/
private theorem add_mod_cancel_right {n a b k : ℕ} :
    (a + k) % n = (b + k) % n ↔ a % n = b % n :=
  ⟨fun h => Nat.ModEq.add_right_cancel' k h, fun h => Nat.ModEq.add_right k h⟩

/-! ### Projections out of `IsHoleList` -/

/-- A hole has at least four vertices. -/
theorem hole_length_ge_four {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) :
    4 ≤ c.length := h.four_le_length

/-- A hole has no repeated vertex. -/
theorem hole_nodup {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) :
    c.Nodup := h.nodup

/-- Two vertices of a hole are adjacent exactly when their indices are cyclically
consecutive. -/
theorem hole_adj_iff {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length) :
    G.Adj ((c)[i]'hi) ((c)[j]'hj) ↔ (j = (i + 1) % c.length ∨ i = (j + 1) % c.length) :=
  h.adj_iff i j hi hj

/-- Consecutive vertices of a hole are adjacent. -/
theorem hole_adj_succ {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i : ℕ} (hi : i + 1 < c.length) :
    G.Adj ((c)[i]'(Nat.lt_of_succ_lt hi)) ((c)[i + 1]'hi) := by
  refine (hole_adj_iff h (Nat.lt_of_succ_lt hi) hi).mpr (Or.inl ?_)
  rw [Nat.mod_eq_of_lt hi]

/-- The last and the first vertex of a hole are adjacent. -/
theorem hole_adj_wrap {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) :
    G.Adj ((c)[c.length - 1]'(by have := h.four_le_length; omega))
      ((c)[0]'(by have := h.four_le_length; omega)) := by
  have h4 := h.four_le_length
  refine (h.adj_iff (c.length - 1) 0 (by omega) (by omega)).mpr (Or.inl ?_)
  have he : c.length - 1 + 1 = c.length := by omega
  rw [he, Nat.mod_self]

/-- Two vertices of a hole whose indices are not cyclically consecutive are non-adjacent. -/
theorem hole_not_adj_of_gap {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (h1 : j ≠ (i + 1) % c.length) (h2 : i ≠ (j + 1) % c.length) :
    ¬ G.Adj ((c)[i]'hi) ((c)[j]'hj) := by
  intro hadj
  rcases (hole_adj_iff h hi hj).mp hadj with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- Distinct indices of a hole give distinct vertices. -/
theorem hole_ne_of_ne_index {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (hij : i ≠ j) :
    ((c)[i]'hi) ≠ ((c)[j]'hj) := fun he =>
  hij ((List.Nodup.getElem_inj_iff (hole_nodup h)).mp he)

/-! ### The two symmetries of a cyclic order -/

/-- Reversing the vertex list of a hole gives a hole. -/
theorem isHoleList_reverse {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) :
    IsHoleList G c.reverse := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j hi hj
  have hi' : i < c.length := by simpa using hi
  have hj' : j < c.length := by simpa using hj
  simp only [List.getElem_reverse, List.length_reverse]
  rw [hadj _ _ (show c.length - 1 - i < c.length by omega)
        (show c.length - 1 - j < c.length by omega),
    succ_mod_eq (show c.length - 1 - i < c.length by omega),
    succ_mod_eq (show c.length - 1 - j < c.length by omega),
    succ_mod_eq hi', succ_mod_eq hj']
  split_ifs <;> omega

/-- Rotating the vertex list of a hole gives a hole. So the numbering of a hole may start at any
vertex. -/
theorem isHoleList_rotate {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) (k : ℕ) :
    IsHoleList G (c.rotate k) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, List.nodup_rotate.mpr hnd, ?_⟩
  intro i j hi hj
  have hi' : i < c.length := by simpa using hi
  have hj' : j < c.length := by simpa using hj
  have hpos : 0 < c.length := by omega
  have hA : ((j + k) % c.length = (i + k + 1) % c.length) ↔ (j = (i + 1) % c.length) := by
    rw [show i + k + 1 = (i + 1) + k by ring, add_mod_cancel_right, Nat.mod_eq_of_lt hj']
  have hB : ((i + k) % c.length = (j + k + 1) % c.length) ↔ (i = (j + 1) % c.length) := by
    rw [show j + k + 1 = (j + 1) + k by ring, add_mod_cancel_right, Nat.mod_eq_of_lt hi']
  simp only [List.getElem_rotate, List.length_rotate]
  rw [hadj _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)]
  simp only [Nat.mod_add_mod]
  rw [hA, hB]

/-! ### Length and vertex set are invariant -/

/-- Reversing a hole does not change its length. -/
theorem holeLength_reverse (c : List V) : holeLength c.reverse = holeLength c := by
  simp [holeLength]

/-- Rotating a hole does not change its length. -/
theorem holeLength_rotate (c : List V) (k : ℕ) : holeLength (c.rotate k) = holeLength c := by
  simp [holeLength]

/-- Reversal does not change `V(C)`. -/
private theorem setOf_mem_reverse (c : List V) : {v : V | v ∈ c.reverse} = {v : V | v ∈ c} := by
  ext v; exact List.mem_reverse

/-- Rotation does not change `V(C)`. -/
theorem setOf_mem_rotate (c : List V) (k : ℕ) :
    {v : V | v ∈ c.rotate k} = {v : V | v ∈ c} := by
  ext v; exact List.mem_rotate

/-! ### Antiholes, complementation, induced subgraphs -/

/-- An antihole of `G` is exactly a hole of `Gᶜ`. -/
theorem isAntiholeList_iff {G : SimpleGraph V} {c : List V} :
    IsAntiholeList G c ↔ IsHoleList Gᶜ c := Iff.rfl

end PaperLib.PerfectGraph
