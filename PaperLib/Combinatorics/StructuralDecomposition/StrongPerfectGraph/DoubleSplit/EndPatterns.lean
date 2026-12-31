/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# How the ends of a rung see an antistrip

Let `p` be a rung of a strip from `a` to `b`, and let the strip be parallel or co-parallel to an
antistrip. This file describes how `a` and `b` see the antistrip. Both see every vertex of the
middle set, no vertex of the end sets sees both, and every vertex of the antistrip sees one of them.
On each antirung there is a vertex whose only neighbour on the rung is `a`, and one whose only
neighbour is `b`. The co-parallel case is the parallel case for the reversed antistrip.

## Main results

* `ParallelStripAntistrip.adj_iff`, `CoParallel.adj_iff`: the neighbours of the ends of a strip
* `AgreeOn.adj_iff`: the ends of two strips that agree on an antistrip have the same neighbours
* `adj_pattern_of_parallel_or_coParallel`: how rung ends see an antistrip
* `ParallelStripAntistrip.adj_iff_eq_end`, `ParallelStripAntistrip.not_adj_iff_eq_end`: how a rung
  and an antirung see the ends of each other
* `exists_rung_end_private_neighbours_on_antirung`: private neighbours on an antirung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {S T : StripTriple V} {p q : List V} {a b : V}

/-! ### The neighbours of the ends in an antistrip -/

/-- Let the strip `(A, C, B)` be parallel to the antistrip `(X, Z, Y)`, and let `a ∈ A` and `b ∈ B`.
In the antistrip, the neighbours of `a` are the vertices of `X ∪ Z`, and those of `b` are the
vertices of `Y ∪ Z`. -/
theorem ParallelStripAntistrip.adj_iff (h : ParallelStripAntistrip G S T) (ha : a ∈ S.left)
    (hb : b ∈ S.right) {w : V} (hw : w ∈ T.vertices) :
    (G.Adj a w ↔ w ∈ T.left ∪ T.middle) ∧ (G.Adj b w ↔ w ∈ T.right ∪ T.middle) := by
  have hY : w ∈ T.right → ¬ G.Adj a w := fun hw h' => h.anticomplete_right hw (Or.inl ha) h'.symm
  have hX : w ∈ T.left → ¬ G.Adj b w := fun hw h' => h.anticomplete_left hw (Or.inl hb) h'.symm
  refine ⟨⟨fun hadj => ?_, fun hw => h.complete_left ha hw⟩,
    ⟨fun hadj => ?_, fun hw => h.complete_right hb hw⟩⟩
  · exact hw.imp_left fun hw => hw.resolve_right fun hw => hY hw hadj
  · exact hw.imp_left fun hw => hw.resolve_left fun hw => hX hw hadj

/-- Let the strip `(A, C, B)` be co-parallel to the antistrip `(X, Z, Y)`, and let `a ∈ A` and
`b ∈ B`. In the antistrip, the neighbours of `a` are the vertices of `Y ∪ Z`, and those of `b` are
the vertices of `X ∪ Z`. -/
theorem CoParallel.adj_iff (h : CoParallel G S T) (ha : a ∈ S.left) (hb : b ∈ S.right) {w : V}
    (hw : w ∈ T.vertices) :
    (G.Adj a w ↔ w ∈ T.right ∪ T.middle) ∧ (G.Adj b w ↔ w ∈ T.left ∪ T.middle) :=
  ParallelStripAntistrip.adj_iff (T := T.reverse) h ha hb (hw.imp_left Or.symm)

/-- If two strips agree on the antistrip `T`, then their first ends have the same neighbours in `T`,
and so do their last ends. -/
theorem AgreeOn.adj_iff {S' : StripTriple V} {a' b' : V} (h : AgreeOn G S S' T) (ha : a ∈ S.left)
    (hb : b ∈ S.right) (ha' : a' ∈ S'.left) (hb' : b' ∈ S'.right) {w : V} (hw : w ∈ T.vertices) :
    (G.Adj a w ↔ G.Adj a' w) ∧ (G.Adj b w ↔ G.Adj b' w) := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨(h.adj_iff ha hb hw).1.trans (h'.adj_iff ha' hb' hw).1.symm,
      (h.adj_iff ha hb hw).2.trans (h'.adj_iff ha' hb' hw).2.symm⟩
  · exact ⟨(h.adj_iff ha hb hw).1.trans (h'.adj_iff ha' hb' hw).1.symm,
      (h.adj_iff ha hb hw).2.trans (h'.adj_iff ha' hb' hw).2.symm⟩

/-- Let the strip `(A, C, B)` be parallel or co-parallel to the antistrip `T`, and let `a ∈ A` and
`b ∈ B`. Then every vertex of `T` is adjacent to `a` or to `b`. -/
theorem adj_or_adj_of_parallel_or_coParallel
    (hpar : ParallelStripAntistrip G S T ∨ CoParallel G S T) (ha : a ∈ S.left) (hb : b ∈ S.right) :
    ∀ w ∈ T.vertices, G.Adj a w ∨ G.Adj b w := by
  intro w hw
  rcases hpar with h | h <;> rw [(h.adj_iff ha hb hw).1, (h.adj_iff ha hb hw).2] <;>
    rcases hw with (hw | hw) | hw <;> simp [hw]

/-- Let the strip `(A, C, B)` be parallel or co-parallel to the antistrip `(X, Z, Y)`, and let `a ∈
A` and `b ∈ B`. Then `a` and `b` are both adjacent to every vertex of `Z`, and no vertex of `X ∪ Y`
is adjacent to both. -/
theorem adj_pattern_of_parallel_or_coParallel
    (hpar : ParallelStripAntistrip G S T ∨ CoParallel G S T) (ha : a ∈ S.left) (hb : b ∈ S.right) :
    (∀ z ∈ T.middle, G.Adj a z ∧ G.Adj b z) ∧
    (∀ z ∈ T.left ∪ T.right, ¬ (G.Adj a z ∧ G.Adj b z)) := by
  have key : ∀ {T}, ParallelStripAntistrip G S T → (∀ z ∈ T.middle, G.Adj a z ∧ G.Adj b z) ∧
      (∀ z ∈ T.left ∪ T.right, ¬ (G.Adj a z ∧ G.Adj b z)) := fun h =>
    ⟨fun z hz => ⟨h.complete_left ha (Or.inr hz), h.complete_right hb (Or.inr hz)⟩,
      fun z hz ⟨h₁, h₂⟩ => hz.elim (fun hz => h.anticomplete_left hz (Or.inl hb) h₂.symm)
        fun hz => h.anticomplete_right hz (Or.inl ha) h₁.symm⟩
  exact hpar.elim key fun h => ⟨(key h).1, fun z hz => (key h).2 z hz.symm⟩

/-- Let the strip `(A, C, B)` be parallel to the antistrip `(X, Z, Y)`, and let `p` be a rung from
`a` to `b`. On `p`, the only neighbour of a vertex of `X` is `a`, and the only neighbour of a vertex
of `Y` is `b`. -/
theorem ParallelStripAntistrip.adj_iff_eq_end (h : ParallelStripAntistrip G S T)
    (hp : IsSRung G S p) (hab : IsPathFrom G p a b) {x y : V} (hx : x ∈ T.left)
    (hy : y ∈ T.right) :
    (∀ v ∈ p, (G.Adj v x ↔ v = a)) ∧ ∀ v ∈ p, (G.Adj v y ↔ v = b) := by
  obtain ⟨ha, hb⟩ := hp.ends_mem hab
  have hv : ∀ v ∈ p, v = a ∨ v = b ∨ v ∈ S.middle := fun v hv =>
    hab.mem_ends_or_mem_of_interior_subset hp.mem_middle_of_mem_interior hv
  refine ⟨fun v hvp => ⟨fun hadj => ?_, ?_⟩, fun v hvp => ⟨fun hadj => ?_, ?_⟩⟩
  · exact (hv v hvp).resolve_right fun h' =>
      h.anticomplete_left hx (h'.imp_left fun h' => h' ▸ hb) hadj.symm
  · rintro rfl
    exact h.complete_left ha (Or.inl hx)
  · by_contra hvb
    exact h.anticomplete_right hy ((hv v hvp).imp (fun h' => h' ▸ ha)
      fun h' => h'.resolve_left hvb) hadj.symm
  · rintro rfl
    exact h.complete_right hb (Or.inl hy)

/-- Let the strip `(A, C, B)` be parallel to the antistrip `(X, Z, Y)`, and let `q` be an antirung
from `x` to `y`. On `q`, the only nonneighbour of a vertex of `A` is `y`, and the only nonneighbour
of a vertex of `B` is `x`. -/
theorem ParallelStripAntistrip.not_adj_iff_eq_end (h : ParallelStripAntistrip G S T)
    (ha : a ∈ S.left) (hb : b ∈ S.right) (hq : IsSRung Gᶜ T q) {x y : V}
    (hxy : IsPathFrom Gᶜ q x y) :
    (∀ w ∈ q, (¬ G.Adj a w ↔ w = y)) ∧ ∀ w ∈ q, (¬ G.Adj b w ↔ w = x) := by
  obtain ⟨hx, hy⟩ := hq.ends_mem hxy
  obtain ⟨hx', hy'⟩ := hq.eq_ends hxy
  have hw : ∀ w ∈ q, w ∈ T.vertices := fun w hw => hq.mem_vertices hw
  refine ⟨fun w hwq => ⟨fun hn => hy' w hwq ?_, ?_⟩, fun w hwq => ⟨fun hn => hx' w hwq ?_, ?_⟩⟩
  · rw [(h.adj_iff ha hb (hw w hwq)).1] at hn
    exact ((hw w hwq).resolve_right fun h' => hn (Or.inr h')).resolve_left fun h' => hn (Or.inl h')
  · rintro rfl hadj
    exact h.anticomplete_right hy (Or.inl ha) hadj.symm
  · rw [(h.adj_iff ha hb (hw w hwq)).2] at hn
    exact ((hw w hwq).resolve_right fun h' => hn (Or.inr h')).resolve_right fun h' => hn (Or.inl h')
  · rintro rfl hadj
    exact h.anticomplete_left hx (Or.inl hb) hadj.symm

/-- Let the strip `S` be parallel or co-parallel to the antistrip `T`, let `p` be a rung of `S` from
`a` to `b`, and let `q` be an antirung of `T`. Then `q` has a vertex whose only neighbour on `p` is
`a`, and a vertex whose only neighbour on `p` is `b`. -/
theorem exists_rung_end_private_neighbours_on_antirung
    (hpar : ParallelStripAntistrip G S T ∨ CoParallel G S T)
    (hp : IsSRung G S p) (hab : IsPathFrom G p a b) (hq : IsSRung Gᶜ T q) :
    ∃ z ∈ q, ∃ z' ∈ q, (∀ v ∈ p, (G.Adj z v ↔ v = a)) ∧ ∀ v ∈ p, (G.Adj z' v ↔ v = b) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hq.exists_ends
  obtain ⟨hxq, hyq⟩ := hxy.ends_mem
  rcases hpar with h | h
  · obtain ⟨hx, hy⟩ := h.adj_iff_eq_end hp hab hx hy
    exact ⟨x, hxq, y, hyq, fun v hv => (G.adj_comm x v).trans (hx v hv),
      fun v hv => (G.adj_comm y v).trans (hy v hv)⟩
  · obtain ⟨hy, hx⟩ := ParallelStripAntistrip.adj_iff_eq_end (T := T.reverse) h hp hab hy hx
    exact ⟨y, hyq, x, hxq, fun v hv => (G.adj_comm y v).trans (hy v hv),
      fun v hv => (G.adj_comm x v).trans (hx v hv)⟩

/-- Let the strip `S` be parallel or co-parallel to the antistrip `T`, let `c` be the first or the
last vertex of a rung `p` of `S`, and let `q` be an antirung of `T`. Then `q` has a vertex whose
only neighbour on `p` is `c`. -/
theorem exists_private_neighbour_on_antirung
    (hpar : ParallelStripAntistrip G S T ∨ CoParallel G S T) (hp : IsSRung G S p) {c d : V}
    (hcd : IsPathFrom G p c d ∨ IsPathFrom G p d c) (hq : IsSRung Gᶜ T q) :
    ∃ z ∈ q, ∀ v ∈ p, (G.Adj z v ↔ v = c) := by
  rcases hcd with h | h
  · obtain ⟨z, hz, -, -, hc, -⟩ := exists_rung_end_private_neighbours_on_antirung hpar hp h hq
    exact ⟨z, hz, hc⟩
  · obtain ⟨-, -, z, hz, -, hc⟩ := exists_rung_end_private_neighbours_on_antirung hpar hp h hq
    exact ⟨z, hz, hc⟩

end PaperLib.PerfectGraph
