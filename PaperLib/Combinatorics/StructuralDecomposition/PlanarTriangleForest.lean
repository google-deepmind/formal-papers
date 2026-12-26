module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Core
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Induction
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Reduction

/-!
# Planar Triangle-Forest Vertex Partitions

This module proves the **planar triangle-forest vertex-partition theorem** of Thomassen (1995,
Theorem 4.1): the vertex set of every finite Wagner-planar simple graph partitions into two sets,
each inducing a triangle-forest (every simple cycle has length `3`). It also derives the infinite,
topologically planar, and graph-minor consequences. The triangle-forest predicate
`SimpleGraph.IsTriangleForest` and its permanence, compactness, base-case, and sharpness API are in
`PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Basic`.

The proof follows Thomassen and is split over the modules
`PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.*`:

1. `Reduction`: a finite Wagner-planar graph on at least four vertices is a spanning subgraph of a
   maximal planar graph (`SimpleGraph.exists_isMaximalPlanarGraph_le_of_isWagnerPlanar`).
2. `Gluing` and `Induction`: graphs on at most four vertices are colored directly, and colorings
   glue along separating triangles, so it suffices to extend every precoloring of a triangle in a
   maximal planar graph on at least five vertices without separating triangles
   (`SimpleGraph.tfExtends_of_isMaximalPlanarGraph`).
3. `ConvexFaces`, `Dual`, `DualDrawing`, `ThreeTerminalCycle`, `DualColoring`, and `Core`: for such
   a graph, take a convex drawing, a Tutte cycle in its cubic planar dual (from Thomassen's 1983
   Tutte paths; a Tutte cycle through three prescribed outer vertices replaces
   Thomas–Yu 1994 in the monochromatic case), and color the vertices by the side of the cycle on
   which their faces lie (`SimpleGraph.tfExtends_of_forall_not_isSeparatingTriangle`).

## Main declarations

* `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest`
* `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_general`,
  `SimpleGraph.IsTopologicallyPlanar.exists_partition_isTriangleForest`,
  `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_of_isMinor`

## References

* C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B
  **65** (1995), no. 2, 305–314, Theorem 4.1.
  [doi:10.1006/jctb.1995.1057](https://doi.org/10.1006/jctb.1995.1057).
* K. Knauer, C. Rambaud, and T. Ueckerdt, *Partitioning a planar graph into two triangle-forests*,
  arXiv:2401.15394 (2024).
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory **7** (1983), no. 2,
  169–176. [doi:10.1002/jgt.3190070205](https://doi.org/10.1002/jgt.3190070205).
* Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, *Treewidth 2 in the
  Planar Graph Product Structure Theorem*, arXiv:2411.00343 (2024) (source licensed under CC BY
  4.0).
-/


public section

namespace SimpleGraph

section PlanarTriangleForestPartition

/-- **Planar triangle-forest vertex-partition theorem** (Thomassen 1995, Theorem 4.1): the vertex
set of every finite Wagner-planar simple graph (excluding $K_5$ and $K_{3,3}$ as connected
branch-set minors) partitions into two disjoint subsets whose induced subgraphs are
triangle-forests (every simple cycle has length `3`, equivalently every biconnected block has
order at most `3`).

Graphs on at most three vertices are triangle-forests. A graph on at least four vertices is
completed to a maximal planar graph on the same vertices and colored by Thomassen's
separating-triangle induction: maximal planar graphs on at most four vertices are colored
directly, and those on at least five vertices without separating triangles by the Tutte-cycle
argument in the cubic planar dual; see the module docstring. -/
theorem IsWagnerPlanar.exists_partition_isTriangleForest {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest := by
  classical
  by_cases h4 : 4 ≤ Nat.card V
  · obtain ⟨T, hGT, hT, a, b, c, hab, hbc, hac⟩ :=
      exists_isMaximalPlanarGraph_le_of_isWagnerPlanar hG h4
    have hext : T.TFExtends a b c :=
      tfExtends_of_isMaximalPlanarGraph tfExtends_of_forall_not_isSeparatingTriangle T hT hab hbc
        hac
    obtain ⟨col, -, -, -, hcol, -⟩ := tfExtends_iff.mp hext (fun _ ↦ true)
    have hGcol : G.IsTFColoring col := hcol.mono hGT
    refine ⟨{v | col v = true}, {v | col v = false}, ?_, ?_,
      isTFColoring_iff.mp hGcol true, isTFColoring_iff.mp hGcol false⟩
    · refine Set.disjoint_left.mpr fun v h₁ h₂ ↦ ?_
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      rw [h₁] at h₂
      exact Bool.noConfusion h₂
    · ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      cases col v <;> simp
  · push Not at h4
    refine ⟨Set.univ, ∅, Set.disjoint_empty _, Set.union_empty _, ?_, ?_⟩
    · refine isTriangleForest_of_card_le_three _ ?_
      rw [Nat.card_univ]
      omega
    · refine isTriangleForest_of_card_le_three _ ?_
      simp

/-- Every Wagner-planar simple graph on an arbitrary (possibly infinite) vertex type `V` admits a
binary vertex partition into two induced triangle-forests, combining the finite planar
triangle-forest vertex-partition theorem with Rado-selection compactness. -/
theorem IsWagnerPlanar.exists_partition_isTriangleForest_general {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest :=
  exists_partition_isTriangleForest_of_forall_finite_induce fun S ↦
    (hG.of_isMinor (isMinor_induce G (S : Set V))).exists_partition_isTriangleForest

/-- Every topologically planar simple graph on an arbitrary (possibly infinite) vertex type `V`
admits a binary vertex partition into two induced triangle-forests. -/
theorem IsTopologicallyPlanar.exists_partition_isTriangleForest {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest :=
  hG.isWagnerPlanar.exists_partition_isTriangleForest_general

/-- Every minor of a Wagner-planar simple graph on an arbitrary vertex type admits a binary vertex
partition into two induced triangle-forests. -/
theorem IsWagnerPlanar.exists_partition_isTriangleForest_of_isMinor {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsWagnerPlanar) (hHG : IsMinor H G) :
    ∃ V₁ V₂ : Set W, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (H.induce V₁).IsTriangleForest ∧ (H.induce V₂).IsTriangleForest :=
  (hG.of_isMinor hHG).exists_partition_isTriangleForest_general

end PlanarTriangleForestPartition

end SimpleGraph
