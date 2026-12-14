/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedAppearanceData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# Reversing the distinguished branch

This file reverses the distinguished branch of a `BranchAppearance` and exchanges the names of its
two end cliques. It lets one case of the rung replacement argument cover its mirror image.

## Main definitions

* `BranchAppearance.rev`: the same appearance with the distinguished branch reversed

## Main results

* `oneCliqueReplacement_swap`: a one-clique replacement is symmetric in the two ends
* `IsSameBranchReplacement.rev`: a same-branch replacement for the reversed appearance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- The same appearance, with its distinguished branch traversed in the other direction. -/
@[expose] def BranchAppearance.rev (a : BranchAppearance G J) : BranchAppearance G J where
  m := a.m
  H := a.H
  K := a.K
  φ := a.φ
  isAppearance := a.isAppearance
  B := a.B.reverse
  c₁ := a.c₂
  c₂ := a.c₁
  isBranch := isBranch_list_reverse a.isBranch
  isTrackFrom := isTrackFrom_reverse a.isTrackFrom
  odd_trackLength := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.odd_trackLength
  three_le_trackLength := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.three_le_trackLength

/-- Reversing the distinguished branch keeps the vertex set of the appearance. -/
@[simp] theorem rev_K (a : BranchAppearance G J) : (BranchAppearance.rev a).K = a.K := rfl

/-- After reversal, the first end clique is the old second end clique. -/
@[simp] theorem rev_leftClique (a : BranchAppearance G J) :
    (BranchAppearance.rev a).leftClique = a.rightClique := rfl

/-- After reversal, the second end clique is the old first end clique. -/
@[simp] theorem rev_rightClique (a : BranchAppearance G J) :
    (BranchAppearance.rev a).rightClique = a.leftClique := rfl

/-- Reversing the distinguished branch keeps its rung as a set. -/
@[simp] theorem rev_rung (a : BranchAppearance G J) : (BranchAppearance.rev a).rung = a.rung := by
  -- unfold the goal: the steps below need this form
  change {x : V | ∃ (e : Sym2 (Fin a.m)) (he : e ∈ a.H.edgeSet),
      e ∈ trackEdges a.B.reverse ∧ x = (↑(a.φ ⟨e, he⟩) : V)} = _
  rw [trackEdges_reverse]
  rfl

/-- `OneCliqueReplacement` is symmetric under exchanging the two distinguished ends on both
sides: its first alternative is preserved, and the two nontrivial alternatives swap. -/
theorem oneCliqueReplacement_swap {N₁ N₂ N₁' N₂' : Set V}
    (h : OneCliqueReplacement G N₁ N₂ N₁' N₂') : OneCliqueReplacement G N₂ N₁ N₂' N₁' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- A rung replacement of the distinguished branch is also one for the reversed appearance, with the
names of the two ends exchanged and the replacement path reversed. -/
theorem IsSameBranchReplacement.rev {N₁ N₂ K Rset T F : Set V} {a : BranchAppearance G J}
    {r₁ r₂ p₁ p₂ : V} {P : List V}
    (d : IsSameBranchReplacement G N₁ N₂ K Rset T F a r₁ r₂ p₁ p₂ P) :
    IsSameBranchReplacement G N₂ N₁ K Rset T F (BranchAppearance.rev a) r₂ r₁ p₂ p₁ P.reverse where
  isPathFrom := isPathFrom_reverse d.isPathFrom
  mem_F := fun x hx => d.mem_F x (List.mem_reverse.mp hx)
  N₁_inter_Rset := d.N₂_inter_Rset
  N₂_inter_Rset := d.N₁_inter_Rset
  p₁_adj := d.p₂_adj
  p₂_adj := d.p₁_adj
  adj_K_cases := by
    intro x hx y hy hadj
    rcases d.adj_K_cases x (List.mem_reverse.mp hx) y hy hadj with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  not_adj_T := d.not_adj_T.symm
  leftClique_eq := d.rightClique_eq
  rightClique_eq := d.leftClique_eq
  rung_eq := by
    rw [rev_rung, d.rung_eq]
    ext x
    simp

end PaperLib.PerfectGraph
