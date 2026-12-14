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
import Mathlib.Tactic.TypeStar

/-!
# Loose skew partitions, path pairs and kernels

Let `(A, B)` be a skew partition. It is loose if some vertex of `B` has no neighbour in some
component of `A`, or some vertex of `A` is complete to some anticomponent of `B`. For a component
`A'` of `A` and an anticomponent `B'` of `B`, the pair `(A', B')` is a path pair if an odd path with
interior in `A'` joins two nonadjacent vertices of `B'`. It is an antipath pair if an odd antipath
with interior in `B'` joins two adjacent vertices of `A'`. A kernel is an anticonnected subset of
`B` such that some component of `A` has no vertex complete to it. This file defines these notions.

## Main definitions

* `IsLooseSkewPartition`: loose skew partitions
* `AdmitsLooseSkewPartition`: the graph has a loose skew partition
* `IsPathPair`: path pairs
* `IsAntipathPair`: antipath pairs
* `IsKernel`: kernels

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The skew partition `(A, B)` is loose: some vertex of `B` has no neighbour in some component of
`A`, or some vertex of `A` is complete to some anticomponent of `B`. -/
@[expose] def IsLooseSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  IsSkewPartition G A B ∧
    ((∃ b ∈ B, ∃ A' : Set V, IsComponent G A A' ∧ VertexAnticomplete G b A') ∨
      (∃ a ∈ A, ∃ B' : Set V, IsAnticomponent G B B' ∧ VertexComplete G a B'))

/-- The graph `G` admits a loose skew partition. -/
@[expose] def AdmitsLooseSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsLooseSkewPartition G A B

/-- For a skew partition `(A, B)`, a component `A'` of `A` and an anticomponent `B'` of `B`, the
pair `(A', B')` is a path pair: some odd path joins two nonadjacent vertices of `B'` and has
interior in `A'`. -/
@[expose] def IsPathPair (G : SimpleGraph V) (A B A' B' : Set V) : Prop :=
  IsSkewPartition G A B ∧ IsComponent G A A' ∧ IsAnticomponent G B B' ∧
    ∃ (p : List V) (u v : V),
      u ∈ B' ∧ v ∈ B' ∧ ¬ G.Adj u v ∧ IsPathFrom G p u v ∧
        (∀ x ∈ interior p, x ∈ A') ∧ Odd (pathLength p)

/-- For a skew partition `(A, B)`, a component `A'` of `A` and an anticomponent `B'` of `B`, the
pair `(A', B')` is an antipath pair: some odd antipath joins two adjacent vertices of `A'` and has
interior in `B'`. -/
@[expose] def IsAntipathPair (G : SimpleGraph V) (A B A' B' : Set V) : Prop :=
  IsSkewPartition G A B ∧ IsComponent G A A' ∧ IsAnticomponent G B B' ∧
    ∃ (p : List V) (u v : V),
      u ∈ A' ∧ v ∈ A' ∧ G.Adj u v ∧ IsAntipathFrom G p u v ∧
        (∀ x ∈ interior p, x ∈ B') ∧ Odd (pathLength p)

/-- For a skew partition `(A, B)`, the set `W` is a kernel: it is an anticonnected subset of `B`,
and some component of `A` contains no `W`-complete vertex. -/
@[expose] def IsKernel (G : SimpleGraph V) (A B W : Set V) : Prop :=
  IsSkewPartition G A B ∧ AnticonnectedSet G W ∧ W ⊆ B ∧
    ∃ A' : Set V, IsComponent G A A' ∧ ∀ v ∈ A', ¬ VertexComplete G v W

end PaperLib.PerfectGraph
