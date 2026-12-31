/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33Model
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ExplicitSubdivision

/-!
# `K₃,₃` without one or two edges

In the model of `K₃,₃` on `Fin 6`, the vertices `2` and `5` have degree two once the edge between
them is removed. So `K₃,₃` without this edge is a subdivision of `K₄` with branch-vertices
`0, 3, 1, 4`. Here the edge between `0` and `3` is not subdivided, so it can be removed on both
sides.

## Main definitions

* `k33MinusEdgeTrack`: the tracks of these subdivisions
* `k33ModelMinusTwo`: the model without the edges `03` and `25`
* `k4MinusEdge`: the graph `K₄` without the edge `01`

## Main results

* `isSubdivisionWith_k33ModelMinus`: `K₃,₃` without an edge is a subdivision of `K₄`
* `isSubdivisionWith_k33ModelMinusTwo`: `K₃,₃` without two disjoint edges is a subdivision of `K₄`
  without an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The six tracks between the vertices `0, 3, 1, 4` of `k33Model`. Four of them are single edges,
and the other two pass through `5` and `2`. -/
@[expose] def k33MinusEdgeTrack : Fin 4 → Fin 4 → List (Fin 6)
  | 0, 1 => [0, 3]
  | 1, 0 => [3, 0]
  | 0, 2 => [0, 5, 1]
  | 2, 0 => [1, 5, 0]
  | 0, 3 => [0, 4]
  | 3, 0 => [4, 0]
  | 1, 2 => [3, 1]
  | 2, 1 => [1, 3]
  | 1, 3 => [3, 2, 4]
  | 3, 1 => [4, 2, 3]
  | 2, 3 => [1, 4]
  | 3, 2 => [4, 1]
  | _, _ => []

/-- `K₃,₃` without the edge between `2` and `5` is a subdivision of `K₄`. -/
theorem isSubdivisionWith_k33ModelMinus : IsSubdivisionWith (⊤ : SimpleGraph (Fin 4))
    (k33ModelMinus (2, 2)) ![0, 3, 1, 4] k33MinusEdgeTrack := by
  refine isSubdivisionWith_of_lists ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- `K₃,₃` without the edges `03` and `25`. -/
@[expose] def k33ModelMinusTwo : SimpleGraph (Fin 6) := k33ModelMinus (0, 0) ⊓ k33ModelMinus (2, 2)

/-- The adjacency of `k33ModelMinusTwo` is decidable. -/
instance : DecidableRel k33ModelMinusTwo.Adj := fun u v => inferInstanceAs (Decidable
  ((k33ModelMinus (0, 0)).Adj u v ∧ (k33ModelMinus (2, 2)).Adj u v))

/-- `K₄` without the edge between `0` and `1`. -/
@[expose] def k4MinusEdge : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- The adjacency of `k4MinusEdge` is decidable. -/
instance : DecidableRel k4MinusEdge.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ s(u, v) ≠ s(0, 1)) (by simp [k4MinusEdge])

/-- `K₃,₃` without the edges `03` and `25` is a subdivision of `K₄` without an edge. -/
theorem isSubdivisionWith_k33ModelMinusTwo : IsSubdivisionWith k4MinusEdge k33ModelMinusTwo
    ![0, 3, 1, 4] k33MinusEdgeTrack := by
  refine isSubdivisionWith_of_lists ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Adding back the removed edge gives `K₄`. -/
theorem k4MinusEdge_sup_edge : k4MinusEdge ⊔ SimpleGraph.edge 0 1 = ⊤ := by
  ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.top_adj]
  revert u v
  decide

end PaperLib.PerfectGraph
