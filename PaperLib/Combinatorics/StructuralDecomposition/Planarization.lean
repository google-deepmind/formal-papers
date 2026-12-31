/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Planarizations of graph drawings

Given a drawing of a graph, put a vertex at each crossing and subdivide the edges accordingly.
We call the resulting map the *planarization* of the drawing. We also allow extra subdivision
points of degree two. We refer to the new vertices as *cuts* and to the chain of segments
making up one original edge as a *strand*.

A dart is an oriented segment of a subdivided edge. There are two ways to continue a dart at
a crossing. To follow the boundary of a face, reverse the dart and take the next dart in the
cyclic order. To follow the original edge, reverse the dart and take the other dart on the
same edge. These give the permutations `rot * rev` and `strand * rev`, respectively.
In particular, we can still follow an edge when the two edges through a crossing are tangent.

## Main definitions

* `PaperLib.SimpleGraph.Planarization` describes the subdivision in terms of its darts.
* `PaperLib.SimpleGraph.Planarization.HasEulerBound` is the inequality $m + c + 2 ≤ n + f$
  for a drawing with $n$ vertices, $m$ edges, $c$ crossings and $f$ face boundary walks.

## References

* E. Ackerman, *On topological graphs with at most four crossings per edge*,
  [§2, the plane map $M(G)$](https://arxiv.org/abs/1509.01932).
-/

public section

open Equiv TauCeti

namespace PaperLib.SimpleGraph

/-- A planarization with original vertices in `V` and darts in `D`.

The cycles of `rot` are the vertices of the subdivision incident to a segment. At an original
vertex `strand` fixes every dart. At a subdivision point it pairs the outgoing darts belonging
to the same original edge. At a crossing the four values of `tail` are distinct,
since edges with a common endpoint do not cross. -/
structure Planarization (V D : Type*) where
  /-- The involution interchanging the two orientations of each segment. -/
  rev : Perm D
  /-- The cyclic order of the darts leaving each vertex. -/
  rot : Perm D
  /-- The involution pairing the two darts of each strand at a cut and fixing all other darts. -/
  strand : Perm D
  /-- `tail d` is the initial vertex of the original edge oriented as `d`. -/
  tail : D → V
  /-- A rank which strictly decreases as we follow the edge backwards. -/
  rank : D → ℕ
  /-- An upper bound on the number of crossings up to and including the start of the dart. -/
  depth : D → ℕ
  rev_rev : Function.Involutive rev
  strand_strand : Function.Involutive strand
  tail_ne : ∀ d, tail d ≠ tail (rev d)
  original_rot : ∀ d, strand d = d → strand (rot d) = rot d
  tail_rot : ∀ d, strand d = d → tail (rot d) = tail d
  simple : ∀ d e, strand d = d → strand e = e → tail d = tail e →
    tail (rev d) = tail (rev e) → d = e
  tail_strand : ∀ d, strand d ≠ d → tail (strand d) = tail (rev d)
  rank_lt : ∀ d, strand d ≠ d → rank (rev (strand d)) < rank d
  depth_le : ∀ d, strand d ≠ d → depth (rev (strand d)) ≤ depth d
  depth_lt : ∀ d, strand d ≠ d → rot (rot d) ≠ d → depth (rev (strand d)) < depth d
  rot_four : ∀ d, strand d ≠ d → rot (rot (rot (rot d))) = d
  strand_cycle : ∀ d, rot.SameCycle d (strand d)
  distinct_tails : ∀ ⦃d e⦄, strand d ≠ d → rot.SameCycle d e → d ≠ e → tail d ≠ tail e

namespace Planarization

variable {V D : Type*} (P : Planarization V D)

/-- `P.Original d` means that `d` starts at a vertex of the original graph. -/
abbrev Original (d : D) : Prop := P.strand d = d

/-- `P.Crossing d` means that `d` starts at a crossing, possibly a tangency. -/
abbrev Crossing (d : D) : Prop := P.strand d ≠ d ∧ P.rot (P.rot d) ≠ d

/-- The permutation of the darts whose cycles are the boundary walks of the faces. -/
abbrev face : Perm D := P.rot * P.rev

/-- Euler's inequality $m + c + 2 ≤ n + f$ for the planarization of a drawing on `n` vertices.

We multiply by four to count darts. Each of the $m$ original edges gives two darts starting at
original vertices, and each of the $c$ crossings gives four darts. We take `n` as a parameter
so that we can also apply the inequality after discarding isolated vertices. -/
abbrev HasEulerBound (n : ℕ) : Prop :=
  2 * Nat.card {d // P.Original d} + Nat.card {d // P.Crossing d} + 8 ≤
    4 * (n + orbitCount P.face)

/-- The unoriented edge of the original graph to which `d` belongs. -/
abbrev edge (d : D) : Sym2 V := s(P.tail d, P.tail (P.rev d))

/-- The two orientations of a segment belong to the same edge. -/
@[simp] theorem edge_rev (d : D) : P.edge (P.rev d) = P.edge d := by
  rw [edge, edge, P.rev_rev, Sym2.eq_swap]

/-- `P.Crosses e f` means that the distinct edges `e` and `f` meet at a crossing of `P`. -/
abbrev Crosses (e f : Sym2 V) : Prop :=
  ∃ d b, P.Crossing d ∧ P.rot.SameCycle d b ∧ P.edge d = e ∧ P.edge b = f ∧ e ≠ f

/-- At a cut the other dart of the same strand is one of the next three darts in cyclic order. -/
theorem strand_rot (d : D) (h : ¬ P.Original d) :
    P.strand d = P.rot d ∨ P.strand d = P.rot (P.rot d) ∨
      P.strand d = P.rot (P.rot (P.rot d)) := by
  have hp : Function.IsPeriodicPt P.rot 4 d := P.rot_four d h
  obtain ⟨n, -, hn⟩ := (P.strand_cycle d).exists_pos_pow_eq_of_mem_periodicPts ⟨4, by decide, hp⟩
  rw [Perm.coe_pow, ← hp.iterate_mod_apply n] at hn
  obtain he | he | he | he : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  · rw [he] at hn; exact (h hn.symm).elim
  · rw [he] at hn; exact .inl hn.symm
  · rw [he] at hn; exact .inr (.inl hn.symm)
  · rw [he] at hn; exact .inr (.inr hn.symm)

/-- A cut has degree at least two. -/
theorem rot_ne (d : D) (h : ¬ P.Original d) : P.rot d ≠ d :=
  fun he ↦ h ((P.strand_cycle d).eq_of_left he).symm

/-- At a cut, consecutive darts in the cyclic order have distinct tails. -/
theorem tail_ne_rot (d : D) (h : ¬ P.Original d) : P.tail d ≠ P.tail (P.rot d) :=
  P.distinct_tails h Perm.SameCycle.rfl.apply_right (P.rot_ne d h).symm

/-- In the absence of bivalent cuts, counting darts amounts to counting the darts at the
original vertices and those at the crossings. -/
theorem card_darts [Finite D] (h : ∀ d, ¬ P.Original d → P.Crossing d) :
    Nat.card D = Nat.card {d // P.Original d} + Nat.card {d // P.Crossing d} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl P.Original), Nat.card_sum]
  exact congrArg (_ + ·) (Nat.card_congr
    (Equiv.subtypeEquivRight fun d ↦ ⟨h d, fun hd ↦ hd.1⟩))

end Planarization

end PaperLib.SimpleGraph
