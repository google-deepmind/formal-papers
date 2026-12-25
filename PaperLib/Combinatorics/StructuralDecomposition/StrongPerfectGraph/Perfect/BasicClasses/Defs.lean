/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.TypeStar

/-!
# Basic graphs

A graph is basic if it or its complement is bipartite, or is the line graph of a bipartite graph, or
is a double split graph. Basic graphs are perfect, and the decomposition theorem for Berge graphs
says that every Berge graph is basic or has one of a few kinds of decomposition. This file defines
line graphs of bipartite graphs, double split graphs and basic graphs.

## Main definitions

* `IsLineGraphOfBipartite`: the graph is the line graph of a bipartite graph
* `IsDoubleSplitPairing`: the pairs of vertices of a double split graph
* `IsDoubleSplitGraph`: double split graphs
* `IsBasic`: basic graphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The graph `G` is isomorphic to the line graph of some bipartite graph on a finite vertex type.
-/
@[expose] def IsLineGraphOfBipartite (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph)

/-- The vertices `a i, b i` for `i < m` and `c j, d j` for `j < n` show that `G` is a double split
graph. Here `m, n ≥ 2`, and the listed vertices are distinct and are all vertices of `G`. Each `a i`
is adjacent to `b i`, and each `c j` is nonadjacent to `d j`. There are no edges between different
pairs `{a i, b i}`, and all four edges are present between different pairs `{c j, d j}`. Between
`{a i, b i}` and `{c j, d j}` there are exactly two edges, and they have no common end. -/
structure IsDoubleSplitPairing (G : SimpleGraph V) {m n : ℕ} (a b : Fin m → V) (c d : Fin n → V) :
    Prop where
  /-- There are at least two pairs `{a i, b i}`. -/
  two_le_m : 2 ≤ m
  /-- There are at least two pairs `{c j, d j}`. -/
  two_le_n : 2 ≤ n
  /-- Every vertex is listed exactly once. -/
  bijective : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d))
  /-- The vertices `a i` and `b i` are adjacent. -/
  adj_a_b (i : Fin m) : G.Adj (a i) (b i)
  /-- The vertices `c j` and `d j` are not adjacent. -/
  not_adj_c_d (j : Fin n) : ¬ G.Adj (c j) (d j)
  /-- There are no edges between different pairs `{a i, b i}`. -/
  not_adj_of_ne (i i' : Fin m) : i ≠ i' →
    ¬ G.Adj (a i) (a i') ∧ ¬ G.Adj (a i) (b i') ∧ ¬ G.Adj (b i) (a i') ∧ ¬ G.Adj (b i) (b i')
  /-- All edges are present between different pairs `{c j, d j}`. -/
  adj_of_ne (j j' : Fin n) : j ≠ j' →
    G.Adj (c j) (c j') ∧ G.Adj (c j) (d j') ∧ G.Adj (d j) (c j') ∧ G.Adj (d j) (d j')
  /-- The edges between `{a i, b i}` and `{c j, d j}` are `a i c j` and `b i d j`, or they are
  `a i d j` and `b i c j`. -/
  adj_or_adj (i : Fin m) (j : Fin n) :
    (G.Adj (a i) (c j) ∧ G.Adj (b i) (d j) ∧ ¬ G.Adj (a i) (d j) ∧ ¬ G.Adj (b i) (c j)) ∨
    (¬ G.Adj (a i) (c j) ∧ ¬ G.Adj (b i) (d j) ∧ G.Adj (a i) (d j) ∧ G.Adj (b i) (c j))

/-- The graph `G` is a double split graph: its vertices can be listed in pairs as in
`IsDoubleSplitPairing`. -/
@[expose] def IsDoubleSplitGraph (G : SimpleGraph V) : Prop :=
  ∃ (m n : ℕ) (a b : Fin m → V) (c d : Fin n → V), IsDoubleSplitPairing G a b c d

/-- The graph `G` is basic: `G` or its complement is bipartite, or is the line graph of a bipartite
graph, or is a double split graph. -/
@[expose] def IsBasic (G : SimpleGraph V) : Prop :=
  (G.IsBipartite ∨ IsLineGraphOfBipartite G ∨ IsDoubleSplitGraph G) ∨
  (Gᶜ.IsBipartite ∨ IsLineGraphOfBipartite Gᶜ ∨ IsDoubleSplitGraph Gᶜ)

/-! ### Examples -/

/-- The line graph of the path `0-1-2` is a line graph of a bipartite graph. -/
example : IsLineGraphOfBipartite (SimpleGraph.pathGraph 3).lineGraph :=
  ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.IsBipartite.pathGraph 3, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The edges of the double split graph below, with `a = (0, 1)`, `b = (2, 3)`, `c = (4, 5)` and
`d = (6, 7)`. -/
private def doubleSplitEdges : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 3), (4, 5), (4, 7), (6, 5), (6, 7),
    (0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)]

/-- A double split graph on eight vertices, with `m = n = 2`. Each `a i` is adjacent to every
`c j`, and each `b i` to every `d j`. -/
private def doubleSplitWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ doubleSplitEdges

private instance : DecidableRel doubleSplitWitness.Adj := fun x y => by
  unfold doubleSplitWitness; infer_instance

private theorem isDoubleSplitGraph_doubleSplitWitness : IsDoubleSplitGraph doubleSplitWitness :=
  ⟨2, 2, ![0, 1], ![2, 3], ![4, 5], ![6, 7], le_rfl, le_rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- The double split graph `doubleSplitWitness` is basic. -/
example : IsBasic doubleSplitWitness :=
  Or.inl (Or.inr (Or.inr isDoubleSplitGraph_doubleSplitWitness))

end PaperLib.PerfectGraph
