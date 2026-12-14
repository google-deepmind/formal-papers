/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVerticesReachable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TwoSeparationReduction
import Mathlib.Tactic.TypeStar

/-!
# Separations of order two

In a cyclically 3-connected graph, if two subgraphs cover the graph, share at most two vertices, and
neither contains every vertex, then one of them lies in a branch.

## Main results

* `subgraph_le_branch_of_small_separation`: one side of the separation lies in a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Let `H` be cyclically 3-connected, and let `C, D` be subgraphs with `C ⊔ D = ⊤`, at most two
common vertices, and neither containing every vertex. Then the vertices and edges of `C` or of `D`
lie in a branch of `H`. This is statement 5.5 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem subgraph_le_branch_of_small_separation {W : Type*} [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) (C D : H.Subgraph)
    (hunion : C ⊔ D = ⊤) (hcap : (C ⊓ D).verts.ncard ≤ 2)
    (hCne : C.verts ≠ Set.univ) (hDne : D.verts ≠ Set.univ) :
    (∃ q : List W, IsBranch H q ∧ C.verts ⊆ {v : W | v ∈ q} ∧ C.edgeSet ⊆ trackEdges q) ∨
    (∃ q : List W, IsBranch H q ∧ D.verts ⊆ {v : W | v ∈ q} ∧ D.edgeSet ⊆ trackEdges q) := by
  classical
  apply side_in_branch_of_separation H C D hunion hCne hDne
  · intro x y hxb hyb hx hy
    exact branch_reachableIn_compl_of_ncard_le_two
      hc3 (C.verts ∩ D.verts) hcap hxb hyb hx hy
  · intro E hEne hES hEcl hEnb
    exact branchless_side_contained
      H hc3 (C.verts ∩ D.verts) E hcap hEne hES hEcl hEnb

end PaperLib.PerfectGraph
