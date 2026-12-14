/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import Mathlib.Tactic.TypeStar

/-!
# Outcomes for edge sets with no even track

This file names the hypothesis and the outcomes of the theorem on edge sets with no even track. Here
`X` is a set of edges of `H`, and the hypothesis says that no track of even length at least four has
its two end edges in `X` and no other edge in `X`.

## Main definitions

* `NoEvenTrackBetweenEdges`: no even track of length at least four has only its end edges in `X`
* `EdgesAtBranchVertex`: `X` lies at one branch-vertex
* `EdgesInBranch`: `X` lies in one branch
* `EdgesAtBranchEnd`: outside a branch, `X` is the set of edges at one end
* `EdgesAtOddBranchEnds`: outside an odd branch, `X` is the set of edges at its ends
* `EdgesAtTwoVertices`: `X` is the set of edges at two vertices
* `NoEvenTrackOutcome`: the six outcomes
* `bigBranchVertices`: branch-vertices meeting more than one edge of `X`
* `NoEvenTrackFinalOutcome`: the bound on branch-vertices meeting two edges of `X`
* `TwoDisjointEdges`: `X` has two disjoint edges
* `SomeBranchMeetsAll`: some branch meets every edge of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- No track of `H` of even length at least four has both end edges in `X` and no other edge in `X`.
-/
@[expose] def NoEvenTrackBetweenEdges (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ¬ ∃ (q : List W) (_hq : 5 ≤ q.length),
    IsTrackList H q ∧ Even (trackLength q) ∧
    s(q[0], q[1]) ∈ X ∧ s(q[q.length - 2], q[q.length - 1]) ∈ X ∧
    ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
      e ≠ s(q[q.length - 2], q[q.length - 1]) → e ∉ X

/-- Some branch-vertex `b` of `H` meets every edge of `X`, so `X` is a set of edges at `b`. -/
@[expose] def EdgesAtBranchVertex (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ b ∈ branchVertices H, X ⊆ incidentEdges H b

/-- Some branch of `H` contains every edge of `X`. -/
@[expose] def EdgesInBranch (H : SimpleGraph W) (X : Set (Sym2 W)) :
    Prop :=
  ∃ q : List W, IsBranch H q ∧ X ⊆ trackEdges q

/-- Some branch `B` of `H` from `b₁` to `b₂` is such that the edges of `X` outside `B` are exactly
the edges at `b₁` outside `B`. -/
@[expose] def EdgesAtBranchEnd (H : SimpleGraph W) (X : Set (Sym2 W)) :
    Prop :=
  ∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
    X \ trackEdges q = incidentEdges H b₁ \ trackEdges q

/-- Some branch `B` of `H` of odd length from `b₁` to `b₂` is such that the edges of `X` outside `B`
are exactly the edges at `b₁` or `b₂` outside `B`. -/
@[expose] def EdgesAtOddBranchEnds (H : SimpleGraph W) (X : Set (Sym2
    W)) : Prop :=
  ∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
    Odd (trackLength q) ∧
    X \ trackEdges q = (incidentEdges H b₁ ∪ incidentEdges H b₂) \ trackEdges q

/-- There are two vertices `c₁, c₂` on different sides of the bipartition, not in a common branch,
such that `X` is the set of edges at `c₁` or `c₂`. -/
@[expose] def EdgesAtTwoVertices (H : SimpleGraph W) (X : Set (Sym2 W))
    : Prop :=
  ∃ c₁ c₂ : W, DifferentBiparity H c₁ c₂ ∧
    (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
    X = incidentEdges H c₁ ∪ incidentEdges H c₂

/-- The six outcomes for an edge set with no even track: `X` saturates `H`, or one of
`EdgesAtBranchVertex`, `EdgesInBranch`, `EdgesAtBranchEnd`, `EdgesAtOddBranchEnds` and
`EdgesAtTwoVertices` holds. -/
@[expose] def NoEvenTrackOutcome (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  SaturatesLineGraph H X ∨ EdgesAtBranchVertex H X ∨ EdgesInBranch H X ∨
    EdgesAtBranchEnd H X ∨ EdgesAtOddBranchEnds H X ∨ EdgesAtTwoVertices H X

/-- The branch-vertices of `H` incident with more than one edge in `X`. -/
@[expose] def bigBranchVertices (H : SimpleGraph W) (X : Set (Sym2 W)) : Set W :=
  {b ∈ branchVertices H | (incidentEdges H b ∩ X).Nontrivial}

/-- Either `X` saturates `H` or `EdgesAtTwoVertices` holds, or at most two branch-vertices meet more
than one edge of `X`, with exactly two only if `EdgesAtOddBranchEnds` holds. -/
@[expose] def NoEvenTrackFinalOutcome (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  (SaturatesLineGraph H X ∨ EdgesAtTwoVertices H X) ∨
    ((bigBranchVertices H X).ncard ≤ 2 ∧
      ((bigBranchVertices H X).ncard = 2 → EdgesAtOddBranchEnds H X))

/-- There are two disjoint edges in `X`. -/
@[expose] def TwoDisjointEdges (X : Set (Sym2 W)) : Prop :=
  ∃ e ∈ X, ∃ f ∈ X, DisjointEdges e f

/-- Some branch of `H` meets every edge of `X`, that is, every edge of `X` has an end on the branch.
-/
@[expose] def SomeBranchMeetsAll (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ q : List W, IsBranch H q ∧ ∀ e ∈ X, ∃ v : W, v ∈ q ∧ v ∈ e

end PaperLib.PerfectGraph
