/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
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

/-- Adding a constant to both sides of a congruence mod `n` is reversible. -/
private theorem add_mod_cancel_right {n a b k : ℕ} :
    (a + k) % n = (b + k) % n ↔ a % n = b % n :=
  ⟨fun h => Nat.ModEq.add_right_cancel' k h, fun h => Nat.ModEq.add_right k h⟩

/-! ### Projections out of `IsHoleList` -/

/-- Consecutive vertices of a hole are adjacent. -/
theorem hole_adj_succ {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i : ℕ} (hi : i + 1 < c.length) :
    G.Adj ((c)[i]'(Nat.lt_of_succ_lt hi)) ((c)[i + 1]'hi) := by
  refine (h.adj_iff (Nat.lt_of_succ_lt hi) hi).mpr (Or.inl ?_)
  rw [Nat.mod_eq_of_lt hi]

/-- The last and the first vertex of a hole are adjacent. -/
theorem hole_adj_wrap {G : SimpleGraph V} {c : List V} (h : IsHoleList G c) :
    G.Adj ((c)[c.length - 1]'(by have := h.four_le_length; omega))
      ((c)[0]'(by have := h.four_le_length; omega)) := by
  have h4 := h.four_le_length
  refine (h.adj_iff (i := c.length - 1) (j := 0) (by omega) (by omega)).mpr (Or.inl ?_)
  have he : c.length - 1 + 1 = c.length := by omega
  rw [he, Nat.mod_self]

/-- Two vertices of a hole whose indices are not cyclically consecutive are non-adjacent. -/
theorem hole_not_adj_of_gap {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (h1 : j ≠ (i + 1) % c.length) (h2 : i ≠ (j + 1) % c.length) :
    ¬ G.Adj ((c)[i]'hi) ((c)[j]'hj) := by
  intro hadj
  rcases (h.adj_iff hi hj).mp hadj with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- Distinct indices of a hole give distinct vertices. -/
theorem hole_ne_of_ne_index {G : SimpleGraph V} {c : List V} (h : IsHoleList G c)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (hij : i ≠ j) :
    ((c)[i]'hi) ≠ ((c)[j]'hj) := fun he =>
  hij ((List.Nodup.getElem_inj_iff h.nodup).mp he)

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

/-- A list of at least four distinct vertices is a hole if, for `i ≤ j`, its `i`-th and `j`-th
vertices are adjacent exactly when they are cyclically consecutive. -/
theorem isHoleList_of_le {V : Type*} {G : SimpleGraph V} {l : List V}
    (h4 : 4 ≤ l.length) (hnd : l.Nodup)
    (hadj : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≤ j →
      (G.Adj (l[i]'hi) (l[j]'hj) ↔ (j = (i + 1) % l.length ∨ i = (j + 1) % l.length))) :
    IsHoleList G l := by
  refine ⟨h4, hnd, ?_⟩
  intro i j hi hj
  rcases le_total i j with h | h
  · exact hadj i j hi hj h
  · rw [SimpleGraph.adj_comm, hadj j i hj hi h]
    tauto

/-- Two cyclically consecutive positions of a hole carry adjacent vertices. -/
theorem adj_of_succ_pos {V : Type*} {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C) (hn : 0
    < C.length) (m : ℕ) :
    G.Adj (C[m % C.length]'(Nat.mod_lt _ hn)) (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  refine (hC.adj_iff (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)).mpr (Or.inl ?_)
  rw [Nat.mod_add_mod]

/-- Three vertices of a hole are never pairwise adjacent. -/
theorem hole_no_triangle {V : Type*} {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {x y z : V} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz
  subst hix; subst hjy; subst hkz
  exact no_three_cyclically_adjacent hC.1 hi hj hk
    ((hC.adj_iff hi hj).mp hxy)
    ((hC.adj_iff hj hk).mp hyz)
    ((hC.adj_iff hi hk).mp hxz)

/-- Index reading of hole-adjacency, with the modular arithmetic already discharged. -/
theorem hole_adj_index {V : Type*} {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C) {i j : ℕ}
    (hi : i < C.length) (hj : j < C.length)
    (h : G.Adj (C[i]'hi) (C[j]'hj)) :
    j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = C.length - 1) ∨ (j = 0 ∧ i = C.length - 1) := by
  have hres := (hC.adj_iff hi hj).mp h
  have e1 : (i + 1) % C.length = if i + 1 = C.length then 0 else i + 1 := by
    by_cases h' : i + 1 = C.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  have e2 : (j + 1) % C.length = if j + 1 = C.length then 0 else j + 1 := by
    by_cases h' : j + 1 = C.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at hres
  split_ifs at hres <;> omega

/-- Removing the first and last vertices from a hole leaves the long arc between their
neighbours. -/
theorem isPathList_hole_interior {V : Type*} {G : SimpleGraph V} {q : List V}
    (hq : IsHoleList G q) :
    IsPathList G ((q.drop 1).take (q.length - 2)) := by
  have hn : 4 ≤ q.length := hq.1
  have hMlen : ((q.drop 1).take (q.length - 2)).length = q.length - 2 := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rw [hnil] at hMlen
    simp at hMlen
    omega
  · exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hq.2.1
  · intro s t hs ht
    have hs2 : s < q.length - 2 := by omega
    have ht2 : t < q.length - 2 := by omega
    have es : ((q.drop 1).take (q.length - 2))[s]'hs = q[1 + s]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    have et : ((q.drop 1).take (q.length - 2))[t]'ht = q[1 + t]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    rw [es, et, hq.2.2 (1 + s) (1 + t) (by omega) (by omega),
      Nat.mod_eq_of_lt (show 1 + s + 1 < q.length by omega),
      Nat.mod_eq_of_lt (show 1 + t + 1 < q.length by omega)]
    omega

end PaperLib.PerfectGraph
