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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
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

/-! ## Two distance facts on a cycle -/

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
  exact (getElem_eq_of_index_eq L (by rw [Nat.zero_add, Nat.mod_eq_of_lt hj]) hjlt hj).trans hjz

end PaperLib.PerfectGraph
