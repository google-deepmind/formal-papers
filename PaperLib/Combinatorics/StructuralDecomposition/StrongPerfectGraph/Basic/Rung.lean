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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Rungs

Let `A` and `B` be two sets of vertices. A rung is a path in a set `S` from a vertex of `A` to a
vertex of `B` that has no other vertex in `A` or `B`. These paths appear in hyperprisms, and also in
2-joins.

## Main definitions

* `IsRung`: a path in a given set from `A` to `B` with no other vertices in `A` and `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V} {p : List V} {x y : V}

/-- The path `p` from `x` to `y` is a rung of the strip `S`: it lies in `S`, its only vertex in `A`
is `x`, and its only vertex in `B` is `y`. -/
structure IsRung (G : SimpleGraph V) (S A B : Set V) (p : List V) (x y : V) : Prop where
  /-- The list `p` is a path from `x` to `y`. -/
  isPathFrom : IsPathFrom G p x y
  /-- The path lies in the strip. -/
  subset {z : V} (hz : z ∈ p) : z ∈ S
  /-- The only vertex of the path in `A` is `x`. -/
  mem_a_iff {z : V} (hz : z ∈ p) : z ∈ A ↔ z = x
  /-- The only vertex of the path in `B` is `y`. -/
  mem_b_iff {z : V} (hz : z ∈ p) : z ∈ B ↔ z = y

namespace IsRung

variable {S : Set V}

/-- The first vertex of a rung is in `A`. -/
theorem a_mem (h : IsRung G S A B p x y) : x ∈ A :=
  (h.mem_a_iff h.isPathFrom.ends_mem.1).mpr rfl

/-- The last vertex of a rung is in `B`. -/
theorem b_mem (h : IsRung G S A B p x y) : y ∈ B :=
  (h.mem_b_iff h.isPathFrom.ends_mem.2).mpr rfl

/-- The first vertex of a rung is in the strip. -/
theorem left_mem (h : IsRung G S A B p x y) : x ∈ S := h.subset h.isPathFrom.ends_mem.1

/-- The last vertex of a rung is in the strip. -/
theorem right_mem (h : IsRung G S A B p x y) : y ∈ S :=
  h.subset h.isPathFrom.ends_mem.2

/-- The reversed path is a rung when `A` and `B` are exchanged. -/
theorem swap (h : IsRung G S A B p x y) : IsRung G S B A p.reverse y x where
  isPathFrom := h.isPathFrom.reverse
  subset hz := h.subset (List.mem_reverse.mp hz)
  mem_a_iff hz := h.mem_b_iff (List.mem_reverse.mp hz)
  mem_b_iff hz := h.mem_a_iff (List.mem_reverse.mp hz)

end IsRung

/-- In the cycle on five vertices, the edge `01` is a rung from `{0}` to `{1}`. -/
example : IsRung (SimpleGraph.cycleGraph 5) {0, 1} {0} {1} [0, 1] 0 1 where
  isPathFrom := isPathFrom_pair (by decide)
  subset := by simp
  mem_a_iff := by simp
  mem_b_iff := by simp

end PaperLib.PerfectGraph
