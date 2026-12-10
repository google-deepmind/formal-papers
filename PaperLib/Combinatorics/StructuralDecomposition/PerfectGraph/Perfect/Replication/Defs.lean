/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import Mathlib.Tactic.TypeStar

/-!
# Replicating a vertex

Replicating a vertex `v` adds a new vertex that is adjacent to `v` and to every neighbour of `v`. A
theorem of Lovász says that replicating a vertex of a perfect graph gives a perfect graph. This file
defines the operation, with vertex type `V ⊕ Unit`.

## Main definitions

* `replicateVertex`: the graph with a new adjacent twin of a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph obtained from `G` by adding a new vertex `Sum.inr ()` that is adjacent to `v` and to
every neighbour of `v`. The old vertices keep their adjacencies. -/
@[expose] def replicateVertex (G : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Unit) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr _ => a = v ∨ G.Adj a v
    | Sum.inr _, Sum.inl b => b = v ∨ G.Adj b v
    | Sum.inr _, Sum.inr _ => False
  symm := by
    refine ⟨?_⟩
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    refine ⟨?_⟩
    rintro (a | ⟨⟩) h
    · exact G.irrefl h
    · exact h

omit [Fintype V] [DecidableEq V] in
/-- Two old vertices are adjacent in `replicateVertex G v` exactly when they are adjacent in `G`. -/
@[simp] theorem replicateVertex_adj_inl_inl {G : SimpleGraph V} {v a b : V} :
    (replicateVertex G v).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- An old vertex `a` is adjacent to the new vertex exactly when `a = v` or `a` is a neighbour of
`v`. -/
@[simp] theorem replicateVertex_adj_inl_inr {G : SimpleGraph V} {v a : V} {u : Unit} :
    (replicateVertex G v).Adj (Sum.inl a) (Sum.inr u) ↔ a = v ∨ G.Adj a v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- The new vertex is adjacent to an old vertex `b` exactly when `b = v` or `b` is a neighbour of
`v`. -/
@[simp] theorem replicateVertex_adj_inr_inl {G : SimpleGraph V} {v b : V} {u : Unit} :
    (replicateVertex G v).Adj (Sum.inr u) (Sum.inl b) ↔ b = v ∨ G.Adj b v := Iff.rfl

/-- `replicateVertex G v` is `G.addTrueTwin v` with the vertex set `V ⊕ Unit` in place of
`Option V`: send `Sum.inl a` to `some a` and the new vertex to `none`. -/
private def replicateVertexIso (G : SimpleGraph V) (v : V) :
    replicateVertex G v ≃g G.addTrueTwin v where
  toEquiv := (Equiv.optionEquivSumPUnit V).symm
  map_rel_iff' {x y} := by
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact Iff.rfl
    · exact or_congr Iff.rfl (G.adj_comm _ _)
    · exact or_congr Iff.rfl (G.adj_comm _ _)
    · exact Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Replicating a vertex of a perfect graph gives a perfect graph (Lovász, 1972). -/
theorem isPerfect_replicateVertex {G : SimpleGraph V} (hG : G.IsPerfect) (v : V) :
    (replicateVertex G v).IsPerfect :=
  (replicateVertexIso G v).isPerfect_iff.mpr (hG.addTrueTwin v)

end PaperLib.PerfectGraph
