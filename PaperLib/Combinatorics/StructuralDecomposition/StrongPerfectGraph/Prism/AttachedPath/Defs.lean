/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Subsingleton
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Paths attached to a prism

Let `R 0, R 1, R 2` form a prism with triangles `a` and `b`, and let `f` be a path from `s` to `t`
outside the prism. This file names this setting and the three ways in which `f` can be attached to
the prism in the theorem on nonlocal attachments.

## Main definitions

* `IsPathOutsidePrism`: the path `f` avoids the prism
* `JoinsTwoEdges`: `s` and `t` see one edge each, on two different paths of the prism
* `JoinsTriangles`: `s` sees the triangle `a` and `t` sees the triangle `b`, up to one missing path
* `JoinsTriangleToRung`: `s` sees two vertices of the triangle `a` and `t` sees the third path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V}

/-- The paths `R 0, R 1, R 2` form a prism, and `f` is a path from `s` to `t` that contains no
vertex of the prism. -/
structure IsPathOutsidePrism (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (f : List V) (s t : V) : Prop where
  /-- The three paths form a prism. -/
  prism : IsPrism G a b R
  /-- The list `f` is a path from `s` to `t`. -/
  isPathFrom : IsPathFrom G f s t
  /-- The path avoids the prism. -/
  notMem ⦃z : V⦄ (hz : z ∈ f) (l : Fin 3) : z ∉ R l

/-- The setting does not change when the two triangles are exchanged. -/
theorem IsPathOutsidePrism.swap (h : IsPathOutsidePrism G a b R f s t) :
    IsPathOutsidePrism G b a (fun l => (R l).reverse) f s t where
  prism := h.prism.swap
  isPathFrom := h.isPathFrom
  notMem _ hz l hzl := h.notMem hz l (List.mem_reverse.mp hzl)

/-- The setting does not change when the path is reversed. -/
theorem IsPathOutsidePrism.reverse (h : IsPathOutsidePrism G a b R f s t) :
    IsPathOutsidePrism G a b R f.reverse t s where
  prism := h.prism
  isPathFrom := h.isPathFrom.reverse
  notMem _ hz := h.notMem (List.mem_reverse.mp hz)

/-- The neighbours of `s` in the prism are two adjacent vertices of one path, the neighbours of `t`
are two adjacent vertices of another path, and there are no other edges between the path `f` from
`s` to `t` and the prism. -/
@[expose] def JoinsTwoEdges (G : SimpleGraph V) (R : Fin 3 → List V) (f : List V) (s t : V) :
    Prop :=
  ∃ i j, i ≠ j ∧ ∃ u ∈ R i, ∃ u' ∈ R i, ∃ w ∈ R j, ∃ w' ∈ R j, G.Adj u u' ∧ G.Adj w w' ∧
    ∀ x ∈ f, ∀ l, ∀ y ∈ R l,
      G.Adj x y ↔ (x = s ∧ (y = u ∨ y = u')) ∨ (x = t ∧ (y = w ∨ y = w'))

/-- For a set `I` of at least two indices, the edges between the path `f` from `s` to `t` and the
prism are the edges from `s` to `a i` and from `t` to `b i` for `i ∈ I`. The path has at least two
vertices. -/
structure JoinsTriangles (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) (f : List V)
    (s t : V) : Prop where
  /-- The path has two different ends. -/
  ne : s ≠ t
  /-- The edges between the path and the prism are those at `a i` and `b i` for `i ∈ I`. -/
  exists_adj_iff : ∃ I : Set (Fin 3), I.Nontrivial ∧ ∀ x ∈ f, ∀ l, ∀ y ∈ R l,
    G.Adj x y ↔ l ∈ I ∧ ((x = s ∧ y = a l) ∨ (x = t ∧ y = b l))

/-- The vertex `s` is adjacent to `a l` for the two indices `l ≠ m`, and `t` has a neighbour on the
path `R m` other than `a m`. Apart from edges that end in `a m`, all other edges between the path
`f` from `s` to `t` and the prism join `t` to `R m`. -/
structure JoinsTriangleToRung (G : SimpleGraph V) (a : Fin 3 → V) (R : Fin 3 → List V) (m : Fin 3)
    (f : List V) (s t : V) : Prop where
  /-- The vertex `s` is adjacent to the two vertices `a l` with `l ≠ m`. -/
  adj {l : Fin 3} (hl : l ≠ m) : G.Adj s (a l)
  /-- The vertex `t` has a neighbour on `R m` other than `a m`. -/
  exists_adj : ∃ y ∈ R m, y ≠ a m ∧ G.Adj t y
  /-- There are no other edges, except edges that end in `a m`. -/
  eq_of_adj {x : V} (hx : x ∈ f) {l : Fin 3} {y : V} (hy : y ∈ R l) (hne : y ≠ a m)
    (hxy : G.Adj x y) : (x = s ∧ l ≠ m ∧ y = a l) ∨ (x = t ∧ l = m)

/-- Reversing the paths of the prism does not change the condition. -/
theorem JoinsTriangleToRung.of_reverse {m : Fin 3}
    (h : JoinsTriangleToRung G a (fun i => (R i).reverse) m f s t) :
    JoinsTriangleToRung G a R m f s t where
  adj := h.adj
  exists_adj := by
    obtain ⟨y, hy, h'⟩ := h.exists_adj
    exact ⟨y, List.mem_reverse.mp hy, h'⟩
  eq_of_adj hx _ _ hy := h.eq_of_adj hx (List.mem_reverse.mpr hy)

section Examples

/-- The graph of the examples below. The triangles `0 1 2` and `3 4 5` are joined by the edges `03`,
`14` and `25`. The vertex `6` sees `0`, `3`, `1` and `4`. The adjacent vertices `7` and `8` see `0`
and `1`, and `3` and `4`. The vertex `9` sees `0`, `1` and `5`. -/
private def attachedWitness : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5), (6, 0), (6, 3), (6, 1),
      (6, 4), (7, 8), (7, 0), (7, 1), (8, 3), (8, 4), (9, 0), (9, 1), (9, 5)]

private instance : DecidableRel attachedWitness.Adj := fun x y => by
  unfold attachedWitness; infer_instance

/-- The path `7 8` avoids the prism on the vertices `0` to `5`. -/
example : IsPathOutsidePrism attachedWitness ![0, 1, 2] ![3, 4, 5] ![[0, 3], [1, 4], [2, 5]]
    [7, 8] 7 8 where
  prism := {
    isPathFrom := by
      intro i
      fin_cases i <;> exact isPathFrom_pair (by decide)
    ne := by decide
    adj_iff := by
      intro i j hij u v
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide +revert }
  isPathFrom := isPathFrom_pair (by decide)
  notMem := by decide

/-- The vertex `6` sees one edge on each of the paths `0 3` and `1 4`. -/
example : JoinsTwoEdges attachedWitness ![[0, 3], [1, 4], [2, 5]] [6] 6 6 :=
  ⟨0, 1, by decide, 0, by decide, 3, by decide, 1, by decide, 4, by decide, by decide, by decide,
    by decide⟩

/-- The path `7 8` sees two vertices of the first triangle at `7`, and at `8` the two vertices of
the second triangle on the same paths. -/
example : JoinsTriangles attachedWitness ![0, 1, 2] ![3, 4, 5] ![[0, 3], [1, 4], [2, 5]]
    [7, 8] 7 8 :=
  ⟨by decide, {0, 1}, ⟨0, by simp, 1, by simp, by decide⟩, by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩

/-- The vertex `9` sees two vertices of the first triangle and the other end of the third path. -/
example : JoinsTriangleToRung attachedWitness ![0, 1, 2] ![[0, 3], [1, 4], [2, 5]] 2 [9] 9 9 where
  adj {l} := by decide +revert
  exists_adj := by decide
  eq_of_adj {x} hx {l y} := by decide +revert

end Examples

end PaperLib.PerfectGraph
