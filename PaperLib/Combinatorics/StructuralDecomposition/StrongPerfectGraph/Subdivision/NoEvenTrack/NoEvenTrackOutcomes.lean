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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Outcomes for edge sets with no even track

This file names the hypothesis and the outcomes of the theorem on edge sets with no even track. Here
`X` is a set of edges of `H`, and the hypothesis says that no track of even length at least four has
its two end edges in `X` and no other edge in `X`.

## Main definitions

* `NoEvenTrackBetweenEdges`: no even track of length at least four has only its end edges in `X`
* `EdgesAtBranchEnd`: outside a branch, `X` is the set of edges at one end
* `EdgesAtOddBranchEnds`: outside an odd branch, `X` is the set of edges at its ends
* `EdgesAtTwoVertices`: `X` is the set of edges at two vertices
* `NoEvenTrackOutcome`: the six outcomes
* `bigBranchVertices`: branch-vertices meeting more than one edge of `X`
* `NoEvenTrackFinalOutcome`: the bound on branch-vertices meeting two edges of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Every track of `H` of even length at least four whose first and last edges lie in `X` has
another edge in `X`. So no such track meets `X` only in its end edges. -/
@[expose] def NoEvenTrackBetweenEdges (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∀ (q : List W) (hq : 2 ≤ q.length), IsTrackList H q → Even (pathLength q) → 4 ≤ pathLength q →
    firstTrackEdge q hq ∈ X → lastTrackEdge q hq ∈ X →
    ∃ e ∈ trackEdges q, e ∈ X ∧ e ≠ firstTrackEdge q hq ∧ e ≠ lastTrackEdge q hq

/-- Some branch `B` of `H` from `b₁` to `b₂` is such that the edges of `X` outside `B` are exactly
the edges at `b₁` outside `B`. -/
@[expose] def EdgesAtBranchEnd (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
    X \ trackEdges q = H.incidenceSet b₁ \ trackEdges q

/-- Some branch `B` of `H` of odd length from `b₁` to `b₂` is such that the edges of `X` outside `B`
are exactly the edges at `b₁` or `b₂` outside `B`. -/
@[expose] def EdgesAtOddBranchEnds (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
    Odd (pathLength q) ∧
    X \ trackEdges q = (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q

/-- There are two vertices `c₁, c₂` of different biparity, not in a common branch, such that `X` is
the set of edges at `c₁` or `c₂`. -/
@[expose] def EdgesAtTwoVertices (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ c₁ c₂ : W, DifferentBiparity H c₁ c₂ ∧
    (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
    X = H.incidenceSet c₁ ∪ H.incidenceSet c₂

/-- The six outcomes for an edge set with no even track: `X` saturates `H`, or one of
`EdgesAtBranchVertex`, `EdgesInBranch`, `EdgesAtBranchEnd`, `EdgesAtOddBranchEnds` and
`EdgesAtTwoVertices` holds. -/
@[expose] def NoEvenTrackOutcome (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  SaturatesLineGraph H X ∨ EdgesAtBranchVertex H X ∨ EdgesInBranch H X ∨
    EdgesAtBranchEnd H X ∨ EdgesAtOddBranchEnds H X ∨ EdgesAtTwoVertices H X

/-- The branch-vertices of `H` incident with more than one edge in `X`. -/
@[expose] def bigBranchVertices (H : SimpleGraph W) (X : Set (Sym2 W)) : Set W :=
  {b ∈ branchVertices H | (H.incidenceSet b ∩ X).Nontrivial}

/-- Either `X` saturates `H` or `EdgesAtTwoVertices` holds, or at most two branch-vertices meet more
than one edge of `X`, with exactly two only if `EdgesAtOddBranchEnds` holds. -/
@[expose] def NoEvenTrackFinalOutcome (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  (SaturatesLineGraph H X ∨ EdgesAtTwoVertices H X) ∨
    ((bigBranchVertices H X).encard ≤ 2 ∧
      ((bigBranchVertices H X).encard = 2 → EdgesAtOddBranchEnds H X))

/-! ### Examples -/

/-- Every vertex of the complete graph on four vertices has degree three, so an edge is a branch. -/
private theorem isBranch_top_four : IsBranch (⊤ : SimpleGraph (Fin 4)) [0, 1] := by
  have h : ∀ v, v ∈ branchVertices (⊤ : SimpleGraph (Fin 4)) := fun v =>
    have ⟨h₁, h₂, h₃⟩ := (by decide : ∀ i : Fin 4, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3) v
    mem_branchVertices_of_three_adj h₁ h₂ h₃ (by simp) (by simp) (by simp)
  exact isBranch_pair (by decide) (h 0) (h 1)

/-- The complete graph on four vertices has no track of length four, so every set of edges satisfies
the hypothesis. -/
example (X : Set (Sym2 (Fin 4))) : NoEvenTrackBetweenEdges (⊤ : SimpleGraph (Fin 4)) X :=
  fun q _ hq _ h4 => absurd hq.nodup.length_le_card (by
    simp only [pathLength] at h4
    simp only [Fintype.card_fin]
    omega)

/-- In the complete graph on four vertices, take the edges at `0`. Outside the branch `01`, they are
the edges at one end of this branch. -/
example : EdgesAtBranchEnd (⊤ : SimpleGraph (Fin 4)) (SimpleGraph.incidenceSet ⊤ 0) :=
  ⟨[0, 1], 0, 1, isBranch_top_four, isTrackFrom_pair (by decide), rfl⟩

/-- In the complete graph on four vertices, take the edges at `0` or `1`. Outside the branch `01`,
which has length one, they are the edges at the two ends of this branch. -/
example : EdgesAtOddBranchEnds (⊤ : SimpleGraph (Fin 4))
    (SimpleGraph.incidenceSet ⊤ 0 ∪ SimpleGraph.incidenceSet ⊤ 1) :=
  ⟨[0, 1], 0, 1, isBranch_top_four, isTrackFrom_pair (by decide), odd_one, rfl⟩

/-- The set of all edges saturates every graph. -/
example (H : SimpleGraph W) :
    NoEvenTrackOutcome H H.edgeSet ∧ NoEvenTrackFinalOutcome H H.edgeSet :=
  have h : SaturatesLineGraph H H.edgeSet := fun _ _ _ ⟨⟨he, _⟩, hne⟩ => absurd he hne
  ⟨Or.inl h, Or.inl (Or.inl h)⟩

/-- The graph of the cube. Its vertices are two copies of `Fin 4`, and vertices of different copies
are adjacent when they have different second parts. -/
private def cubeWitness : SimpleGraph (Bool × Fin 4) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In the cube, take the edges at two opposite vertices. The two vertices have different colours,
and since every vertex of the cube has degree three, no branch contains both. -/
example : EdgesAtTwoVertices cubeWitness
    (cubeWitness.incidenceSet (false, 0) ∪ cubeWitness.incidenceSet (true, 0)) := by
  have h : ∀ v, v ∈ branchVertices cubeWitness := fun v =>
    have ⟨h₁, h₂, h₃⟩ := (by decide : ∀ i : Fin 4, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3) v.2
    have hb : v.1 ≠ !v.1 := by simp
    mem_branchVertices_of_three_adj (a := (!v.1, v.2 + 1)) (b := (!v.1, v.2 + 2))
      (c := (!v.1, v.2 + 3)) ⟨hb, h₁⟩ ⟨hb, h₂⟩ ⟨hb, h₃⟩ (by simp) (by simp) (by simp)
  let col : cubeWitness.Coloring Bool := SimpleGraph.Coloring.mk Prod.fst fun h => h.1
  refine ⟨(false, 0), (true, 0), fun q hq => Nat.not_even_iff_odd.mp fun he =>
    Bool.false_ne_true ((hq.even_pathLength_iff col).mp he), ?_, rfl⟩
  rintro ⟨q, hq, h₁, h₂⟩
  match q, hq, h₁, h₂ with
  | [x], _, h₁, h₂ =>
    cases (List.mem_singleton.mp h₁).trans (List.mem_singleton.mp h₂).symm
  | [x, y], hq, h₁, h₂ =>
    have hadj := hq.isTrackList.adj 0 (by simp)
    obtain rfl | rfl := List.mem_pair.mp h₁ <;> obtain h | h := List.mem_pair.mp h₂ <;> cases h
    exacts [(hadj.2 rfl).elim, (hadj.2 rfl).elim]
  | x :: y :: z :: l, hq, _, _ => exact hq.notMem_branchVertices y (by simp [interior]) (h y)

end PaperLib.PerfectGraph
