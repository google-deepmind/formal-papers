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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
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
* `IsPathPair`: path pairs
* `IsAntipathPair`: antipath pairs
* `IsKernel`: kernels

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The skew partition `(A, B)` is loose: some vertex of `B` has no neighbour in some component of
`A`, or some vertex of `A` is complete to some anticomponent of `B`. -/
structure IsLooseSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop
    extends IsSkewPartition G A B where
  /-- Some vertex of one side has no neighbour in a component of `A`, or is complete to an
  anticomponent of `B`. -/
  exists_anticomplete_or_complete :
    (∃ b ∈ B, ∃ A' : Set V, IsComponent G A A' ∧ VertexAnticomplete G b A') ∨
      ∃ a ∈ A, ∃ B' : Set V, IsAnticomponent G B B' ∧ VertexComplete G a B'

/-- For a skew partition `(A, B)`, a component `A'` of `A` and an anticomponent `B'` of `B`, the
pair `(A', B')` is a path pair: some odd path joins two nonadjacent vertices of `B'` and has
interior in `A'`. -/
structure IsPathPair (G : SimpleGraph V) (A B A' B' : Set V) : Prop
    extends IsSkewPartition G A B where
  /-- The set `A'` is a component of `A`. -/
  isComponent : IsComponent G A A'
  /-- The set `B'` is an anticomponent of `B`. -/
  isAnticomponent : IsAnticomponent G B B'
  /-- Some odd path joins two nonadjacent vertices of `B'` and has interior in `A'`. -/
  exists_odd_path : ∃ (p : List V) (u v : V), u ∈ B' ∧ v ∈ B' ∧ ¬ G.Adj u v ∧
    IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A') ∧ Odd (pathLength p)

/-- For a skew partition `(A, B)`, a component `A'` of `A` and an anticomponent `B'` of `B`, the
pair `(A', B')` is an antipath pair: some odd antipath joins two adjacent vertices of `A'` and has
interior in `B'`. -/
structure IsAntipathPair (G : SimpleGraph V) (A B A' B' : Set V) : Prop
    extends IsSkewPartition G A B where
  /-- The set `A'` is a component of `A`. -/
  isComponent : IsComponent G A A'
  /-- The set `B'` is an anticomponent of `B`. -/
  isAnticomponent : IsAnticomponent G B B'
  /-- Some odd antipath joins two adjacent vertices of `A'` and has interior in `B'`. -/
  exists_odd_antipath : ∃ (p : List V) (u v : V), u ∈ A' ∧ v ∈ A' ∧ G.Adj u v ∧
    IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B') ∧ Odd (pathLength p)

/-- For a skew partition `(A, B)`, the set `W` is a kernel: it is an anticonnected subset of `B`,
and some component of `A` contains no `W`-complete vertex. -/
structure IsKernel (G : SimpleGraph V) (A B W : Set V) : Prop extends IsSkewPartition G A B where
  /-- The set `W` is anticonnected. -/
  anticonnectedSet : AnticonnectedSet G W
  /-- The set `W` lies in `B`. -/
  subset : W ⊆ B
  /-- Some component of `A` contains no `W`-complete vertex. -/
  exists_component : ∃ A' : Set V, IsComponent G A A' ∧ ∀ v ∈ A', ¬ VertexComplete G v W

/-! ### Examples -/

section Examples

/-- The graph used in the witnesses below: the path `0-1-2-3`, a vertex `5` adjacent to `0` and
`3`, and an isolated vertex `4`. -/
private def pathPairWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2), (2, 3), (0, 5), (3, 5)]

private instance : DecidableRel pathPairWitness.Adj := fun x y => by
  unfold pathPairWitness; infer_instance

/-- The set `{1, 2}` is a component of `{1, 2, 4}`, since `4` is isolated. -/
private theorem isComponent_pathPairWitness : IsComponent pathPairWitness {1, 2, 4} {1, 2} :=
  IsComponent.of_split (T := {4})
    (ConnectedSet.isComponent_self (SimpleGraph.induce_pair_connected_of_adj
    (by decide)).preconnected) ⟨1, by simp⟩ (by ext x; revert x; decide)
    (by rintro x hx _ rfl; revert x; decide)

/-- The set `{0, 3}` is an anticomponent of `{0, 3, 5}`, since `5` is adjacent to `0` and `3`. -/
private theorem isAnticomponent_pathPairWitness :
    IsAnticomponent pathPairWitness {0, 3, 5} {0, 3} :=
  IsComponent.of_split (T := {5}) (ConnectedSet.isComponent_self (anticonnectedSet_pair
    (by decide))) ⟨0, by simp⟩ (by ext x; revert x; decide) (by rintro x hx _ rfl; revert x; decide)

/-- The pair `({1, 2, 4}, {0, 3, 5})` is a skew partition, by the two lemmas above. -/
private theorem isSkewPartition_pathPairWitness :
    IsSkewPartition pathPairWitness {1, 2, 4} {0, 3, 5} where
  isCompl := ⟨Set.disjoint_left.2 (by decide), codisjoint_iff.2
    (Set.eq_univ_of_forall (by decide))⟩
  not_connectedSet := isComponent_pathPairWitness.not_connectedSet fun h =>
    absurd (h.superset (Or.inr (Or.inr rfl) : (4 : Fin 6) ∈ _)) (by decide)
  not_anticonnectedSet := isAnticomponent_pathPairWitness.not_connectedSet fun h =>
    absurd (h.superset (Or.inr (Or.inr rfl) : (5 : Fin 6) ∈ _)) (by decide)

/-- The skew partition is loose: `5` has no neighbour in the component `{1, 2}`. -/
example : IsLooseSkewPartition pathPairWitness {1, 2, 4} {0, 3, 5} :=
  ⟨isSkewPartition_pathPairWitness, Or.inl ⟨5, by simp, _, isComponent_pathPairWitness, by
    simp only [VertexAnticomplete]; decide⟩⟩

/-- The sets `{1, 2}` and `{0, 3}` form a path pair, by the path `0-1-2-3`. -/
example : IsPathPair pathPairWitness {1, 2, 4} {0, 3, 5} {1, 2} {0, 3} :=
  ⟨isSkewPartition_pathPairWitness, isComponent_pathPairWitness, isAnticomponent_pathPairWitness,
    [0, 1, 2, 3], 0, 3, by simp, by simp, by decide,
    ⟨isPathList_four_iff.mpr (by decide),
      rfl, rfl⟩, by simp [interior], 1, rfl⟩

/-- The sets `{1, 2}` and `{0, 3}` form an antipath pair, by the antipath `1-3-0-2`. -/
example : IsAntipathPair pathPairWitness {1, 2, 4} {0, 3, 5} {1, 2} {0, 3} :=
  ⟨isSkewPartition_pathPairWitness, isComponent_pathPairWitness, isAnticomponent_pathPairWitness,
    [1, 3, 0, 2], 1, 2, by simp, by simp, by decide,
    ⟨isPathList_four_iff.mpr (by decide),
      rfl, rfl⟩, by simp [interior], 1, rfl⟩

/-- The set `{0, 3}` is a kernel, since no vertex of the component `{1, 2}` is adjacent to both `0`
and `3`. -/
example : IsKernel pathPairWitness {1, 2, 4} {0, 3, 5} {0, 3} :=
  ⟨isSkewPartition_pathPairWitness, anticonnectedSet_pair (by decide),
    by simp [Set.insert_subset_iff], _, isComponent_pathPairWitness, by
      simp only [VertexComplete]; decide⟩

end Examples

end PaperLib.PerfectGraph
