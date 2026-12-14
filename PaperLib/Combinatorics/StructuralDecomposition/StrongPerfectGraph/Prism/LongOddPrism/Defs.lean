/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import Mathlib.Tactic.TypeStar

/-!
# Right-sequences and recalcitrant graphs

Fix a staircase in a Berge graph, with strip `(A, C, B)` and banister `a₀-R₀-b₀`. A right-sequence
is a sequence of distinct vertices complete to `B`, in which each term complete to `A` has an
earlier nonneighbour, and each term anticomplete to `A` is the right end of a banister whose left
end is nonadjacent to some earlier term. The predecessor of a term is its earliest earlier
nonneighbour, and following predecessors gives trajectories. This file defines right-sequences,
predecessors, trajectories, births, optimal banisters, 3-breakers and recalcitrant graphs.

## Main definitions

* `IsRightSequence`: right-sequences
* `Earlier`: one vertex comes before another in a list
* `Predecessor`: the earliest earlier nonneighbour of a term
* `IsTrajectoryOfIndex`: the trajectory of a term of a right-sequence
* `IsTrajectoryOfVertex`: the trajectory of a vertex outside a right-sequence
* `IsBirth`: the earliest term nonadjacent to a left-star
* `BOptimalBanister`: banisters whose left end has the earliest birth
* `IsThreeBreaker`: 3-breakers
* `Recalcitrant`: Berge graphs that are not line graphs of bipartite graphs, complements of
  such, or double split graphs, and admit none of the four decompositions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The list `x` is a right-sequence for the strip `(A, C, B)`. Its terms are distinct and complete
to `B`. Each term complete to `A` has an earlier nonneighbour in `x`. Each term anticomplete to `A`
is the right end of a banister whose left end is nonadjacent to some earlier term of `x`. -/
@[expose] def IsRightSequence (G : SimpleGraph V) (A C B : Set V) (x : List V) : Prop :=
  (x.Nodup ∧ ∀ v ∈ x, VertexComplete G v B) ∧
  (∀ (i : ℕ) (_hi : i < x.length), VertexComplete G x[i] A →
      ∃ y ∈ x.take i, ¬ G.Adj y x[i]) ∧
  (∀ (i : ℕ) (_hi : i < x.length), VertexAnticomplete G x[i] A →
      ∃ (r : V) (R : List V), IsBanister G A C B r R x[i] ∧
        ∃ y ∈ x.take i, ¬ G.Adj r y)

/-- The vertex `u` occurs in `x` at an earlier position than `v`. -/
@[expose] def Earlier (x : List V) (u v : V) : Prop :=
  ∃ (i j : ℕ) (_hi : i < x.length) (_hj : j < x.length), x[i] = u ∧ x[j] = v ∧ i < j

/-- The vertex `p` is the predecessor of `u` in `x`: `p` occurs before `u` and is nonadjacent to
`u`, and every term before `p` is adjacent to `u`. -/
@[expose] def Predecessor (G : SimpleGraph V) (x : List V) (u p : V) : Prop :=
  ∃ (i : ℕ) (_hi : i < x.length), x[i] = u ∧
    ∃ (h : ℕ) (_hh : h < i), x[h] = p ∧ ¬ G.Adj x[h] x[i] ∧
      ∀ (k : ℕ) (_hk : k < h), G.Adj x[k] x[i]

/-- The list `w` is the trajectory of the term at position `i` of `x`. It starts at that term, each
of its vertices except the last is complete to `A` and is followed by its predecessor, and its last
vertex has a nonneighbour in `A`. -/
@[expose] def IsTrajectoryOfIndex (G : SimpleGraph V) (A : Set V) (x : List V) (i : ℕ)
    (w : List V) : Prop :=
  (1 ≤ w.length ∧ w.head? = x[i]?) ∧
  (∃ u : V, w.getLast? = some u ∧ ∃ a ∈ A, ¬ G.Adj u a) ∧
  (∀ (j : ℕ) (_hj : j + 1 < w.length),
      VertexComplete G w[j] A ∧ Predecessor G x w[j] w[j + 1])

/-- The list `q` is the trajectory of the vertex `v`. Here `v` is complete to `A`, is not a term of
`x`, and is not complete to the terms of `x`. The list `q` is `v` followed by the trajectory of the
earliest term of `x` nonadjacent to `v`. -/
@[expose] def IsTrajectoryOfVertex (G : SimpleGraph V) (A : Set V) (x : List V) (v : V)
    (q : List V) : Prop :=
  (VertexComplete G v A ∧ v ∉ x ∧ ¬ VertexComplete G v {y : V | y ∈ x}) ∧
  ∃ (i : ℕ) (_hi : i < x.length) (w : List V),
      (¬ G.Adj v x[i] ∧ ∀ (k : ℕ) (_hk : k < i), G.Adj v x[k]) ∧
      IsTrajectoryOfIndex G A x i w ∧ q = v :: w

/-- The vertex `u` is the birth of the left-star `a`: `a` is not complete to the terms of `x`, and
`u` is the earliest term of `x` nonadjacent to `a`. -/
@[expose] def IsBirth (G : SimpleGraph V) (A C B : Set V) (x : List V) (a u : V) : Prop :=
  IsLeftStar G A C B a ∧ ¬ VertexComplete G a {y : V | y ∈ x} ∧
    ∃ (i : ℕ) (_hi : i < x.length),
      x[i] = u ∧ ¬ G.Adj a x[i] ∧ ∀ (k : ℕ) (_hk : k < i), G.Adj a x[k]

/-- The banister `a-R-b` is `b`-optimal: `a` is not complete to the terms of `x`, and no banister
`a'-R'-b` with `a'` not complete to the terms of `x` has a birth of `a'` earlier than the birth of
`a`. -/
@[expose] def BOptimalBanister (G : SimpleGraph V) (A C B : Set V) (x : List V) (a : V)
    (R : List V) (b : V) : Prop :=
  IsBanister G A C B a R b ∧
  ¬ VertexComplete G a {y : V | y ∈ x} ∧
  ¬ ∃ (a' : V) (R' : List V), IsBanister G A C B a' R' b ∧
      ¬ VertexComplete G a' {y : V | y ∈ x} ∧
      ∃ u' u : V, IsBirth G A C B x a' u' ∧ IsBirth G A C B x a u ∧ Earlier x u' u

/-- The staircase and the vertex `x` form a 3-breaker: the staircase is strongly maximal, and `x`
lies outside it, is complete to `B`, and is neither complete nor anticomplete to `A`. -/
@[expose] def IsThreeBreaker (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) (x : V) : Prop :=
  StronglyMaximalStaircase G A C B a₀ R₀ b₀ ∧
  x ∉ staircaseVertices A C B R₀ ∧
  VertexComplete G x B ∧
  ¬ VertexComplete G x A ∧
  ¬ VertexAnticomplete G x A

/-- The graph `G` is recalcitrant: it is Berge, neither `G` nor its complement is the line graph of
a bipartite graph, `G` is not a double split graph, neither `G` nor its complement admits a proper
2-join, and `G` admits neither a proper homogeneous pair nor a balanced skew partition. -/
@[expose] def Recalcitrant (G : SimpleGraph V) : Prop :=
  IsBerge G ∧
  (¬ IsLineGraphOfBipartite G ∧ ¬ IsLineGraphOfBipartite Gᶜ ∧
    ¬ IsDoubleSplitGraph G) ∧
  (¬ AdmitsProper2Join G ∧ ¬ AdmitsProper2Join Gᶜ) ∧
  (¬ AdmitsProperHomogeneousPair G ∧ ¬ AdmitsBalancedSkewPartition G)

end PaperLib.PerfectGraph
