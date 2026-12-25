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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Right-sequences and recalcitrant graphs

Fix a staircase in a Berge graph, with strip `(A, C, B)` and banister `a₀-R₀-b₀`. A right-sequence
is a sequence of distinct vertices complete to `B`, in which each term complete to `A` has an
earlier nonneighbour, and each term anticomplete to `A` is the right end of a banister whose left
end is nonadjacent to some earlier term. The birth of a left-star is the first term nonadjacent to
it. Going from a vertex to the first term nonadjacent to it, and so on until a term is not complete
to `A`, gives a trajectory. This file defines right-sequences, births, trajectories, optimal
banisters and recalcitrant graphs.

## Main definitions

* `IsRightSequence`: right-sequences
* `IsBirth`: the first term nonadjacent to a vertex
* `IsTrajectory`: the trajectory of a vertex
* `BOptimalBanister`: banisters whose left end has the earliest birth
* `Recalcitrant`: Berge graphs that are not line graphs of bipartite graphs, complements of
  such, or double split graphs, and admit none of the four decompositions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The list `x` is a right-sequence for the strip `(A, C, B)`. -/
structure IsRightSequence (G : SimpleGraph V) (A C B : Set V) (x : List V) : Prop where
  /-- The terms are distinct. -/
  nodup : x.Nodup
  /-- Every term is complete to `B`. -/
  complete : ∀ v ∈ x, VertexComplete G v B
  /-- Every term that is complete to `A` has an earlier nonneighbour in `x`. -/
  exists_not_adj : ∀ (i : ℕ) (_hi : i < x.length), VertexComplete G x[i] A →
    ∃ y ∈ x.take i, ¬ G.Adj x[i] y
  /-- Every term that is anticomplete to `A` is the right end of a banister whose left end is
  nonadjacent to some earlier term of `x`. -/
  exists_isBanister : ∀ (i : ℕ) (_hi : i < x.length), VertexAnticomplete G x[i] A →
    ∃ (r : V) (R : List V), IsBanister G A C B r R x[i] ∧ ∃ y ∈ x.take i, ¬ G.Adj r y

/-- The term `x[i]` is the first term of `x` that is nonadjacent to `a`. If `a` is a left-star, then
`x[i]` is the birth of `a`. If `a` is a later term of `x`, then `x[i]` is the predecessor of `a`. -/
structure IsBirth (G : SimpleGraph V) (x : List V) (a : V) (i : ℕ) : Prop where
  /-- The index is a position of the list. -/
  lt_length : i < x.length
  /-- The vertex misses the term at this position. -/
  not_adj : ¬ G.Adj a x[i]
  /-- The vertex sees every earlier term. -/
  adj_of_mem_take : ∀ y ∈ x.take i, G.Adj a y

/-- The list `w` is the trajectory of its first vertex along `x`, for the property `P`. Each of its
vertices except the last one has the property and is followed by the first term of `x` that is
nonadjacent to it. The last vertex does not have the property. For a right-sequence of the strip
`(A, C, B)`, the property is to be complete to `A`. -/
structure IsTrajectory (G : SimpleGraph V) (P : V → Prop) (x w : List V) : Prop where
  /-- A vertex that is not the last one has the property and is followed by its birth. -/
  isChain : w.IsChain (fun u v => P u ∧ ∃ i, IsBirth G x u i ∧ x[i]? = some v)
  /-- The last vertex does not have the property. -/
  exists_last : ∃ z, w.getLast? = some z ∧ ¬ P z

/-- The banister `a-R-b` is `b`-optimal for `x`, and the birth of `a` is `x[i]`. -/
structure BOptimalBanister (G : SimpleGraph V) (A C B : Set V) (x : List V) (a : V) (R : List V)
    (b : V) (i : ℕ) : Prop where
  /-- The path `a-R-b` is a banister. -/
  isBanister : IsBanister G A C B a R b
  /-- The birth of `a` is `x[i]`. -/
  isBirth : IsBirth G x a i
  /-- No banister that ends in `b` has a left end that is born earlier. -/
  le_birth : ∀ (a' : V) (R' : List V) (j : ℕ), IsBanister G A C B a' R' b → IsBirth G x a' j → i ≤ j

/-- The graph `G` is recalcitrant: it is Berge, neither `G` nor its complement is the line graph of
a bipartite graph, `G` is not a double split graph, neither `G` nor its complement admits a proper
2-join, and `G` admits neither a proper homogeneous pair nor a balanced skew partition. This class
contains the recalcitrant graphs of Chudnovsky, Robertson, Seymour and Thomas (2006), where neither
`G` nor its complement is a line graph. -/
structure Recalcitrant (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The graph is not the line graph of a bipartite graph. -/
  not_isLineGraphOfBipartite : ¬ IsLineGraphOfBipartite G
  /-- The complement is not the line graph of a bipartite graph. -/
  not_isLineGraphOfBipartite_compl : ¬ IsLineGraphOfBipartite Gᶜ
  /-- The graph is not a double split graph. -/
  not_isDoubleSplitGraph : ¬ IsDoubleSplitGraph G
  /-- The graph admits no proper 2-join. -/
  not_admitsProper2Join : ¬ AdmitsProper2Join G
  /-- The complement admits no proper 2-join. -/
  not_admitsProper2Join_compl : ¬ AdmitsProper2Join Gᶜ
  /-- The graph admits no proper homogeneous pair. -/
  not_admitsProperHomogeneousPair : ¬ AdmitsProperHomogeneousPair G
  /-- The graph admits no balanced skew partition. -/
  not_admitsBalancedSkewPartition : ¬ AdmitsBalancedSkewPartition G

/-! ### Examples -/

/-- The edges of a graph with a banister and a right-sequence. The strip has `A = {0, 1}`, `B = {2}`
and `C = ∅`, the banister is the edge `4-5`, and the right-sequence is `3, 5`. The vertex `3` sees
`0` and not `1`, and it is the first term that the left end `4` does not see. -/
private def rightSequenceEdges : List (Fin 6 × Fin 6) :=
  [(0, 2), (1, 2), (3, 2), (3, 0), (4, 0), (4, 1), (4, 5), (5, 2)]

/-- The graph on six vertices given by `rightSequenceEdges`. -/
private def rightSequenceWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ rightSequenceEdges

private instance : DecidableRel rightSequenceWitness.Adj := fun x y => by
  unfold rightSequenceWitness; infer_instance

/-- The edge `4-5` is a banister in `rightSequenceWitness`. -/
private theorem isBanister_rightSequenceWitness :
    IsBanister rightSequenceWitness {0, 1} ∅ {2} 4 [4, 5] 5 :=
  ⟨⟨isPathList_pair (by decide), rfl, rfl⟩, by decide,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩,
    fun _ hu => absurd hu List.not_mem_nil⟩

/-- The term `3` is the birth of `4` in the list `3, 5`. -/
private theorem isBirth_rightSequenceWitness : IsBirth rightSequenceWitness [3, 5] 4 0 :=
  ⟨by simp, by decide, by simp⟩

/-- The list `3, 5` is a right-sequence. The term `5` is anticomplete to `A`, and it is the right
end of the banister `4-5`, whose left end `4` is not adjacent to the earlier term `3`. -/
example : IsRightSequence rightSequenceWitness {0, 1} ∅ {2} [3, 5] := by
  refine ⟨by decide, by unfold VertexComplete; decide, fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    exacts [absurd (h 1 (by simp)) (by decide : ¬ rightSequenceWitness.Adj 3 1),
      absurd (h 0 (by simp)) (by decide : ¬ rightSequenceWitness.Adj 5 0)]
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    exacts [absurd (by decide : rightSequenceWitness.Adj 3 0) (h 0 (by simp)),
      ⟨4, [4, 5], isBanister_rightSequenceWitness, 3, by simp, by decide⟩]

/-- The banister `4-5` is `5`-optimal for the list `3, 5`, since the birth of `4` is the first
term. -/
example : BOptimalBanister rightSequenceWitness {0, 1} ∅ {2} [3, 5] 4 [4, 5] 5 0 :=
  ⟨isBanister_rightSequenceWitness, isBirth_rightSequenceWitness, fun _ _ _ _ _ => Nat.zero_le _⟩

/-- The term `3` is the birth of `4`, and `4, 3` is a trajectory. The vertex `4` is complete to `A`,
and `3` is not. -/
example : IsBirth rightSequenceWitness [3, 5] 4 0 ∧
    IsTrajectory rightSequenceWitness (VertexComplete rightSequenceWitness · {0, 1}) [3, 5]
      [4, 3] :=
  ⟨isBirth_rightSequenceWitness, .cons_cons ⟨by unfold VertexComplete; decide, 0,
    isBirth_rightSequenceWitness, rfl⟩ (.singleton _), 3, rfl, by unfold VertexComplete; decide⟩

/-- The line graph of a path is not recalcitrant. By the main theorem there is no recalcitrant graph
at all, because every Berge graph is basic or has one of the four decompositions. -/
example : ¬ Recalcitrant (SimpleGraph.pathGraph 3).lineGraph := fun h =>
  h.not_isLineGraphOfBipartite ⟨3, _, SimpleGraph.IsBipartite.pathGraph 3, ⟨.refl⟩⟩

end PaperLib.PerfectGraph
