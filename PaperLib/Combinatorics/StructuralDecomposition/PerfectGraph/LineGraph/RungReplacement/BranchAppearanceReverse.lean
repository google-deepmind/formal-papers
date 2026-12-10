/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.ReplacedAppearanceData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# Reversing the distinguished branch

This file reverses the distinguished branch of a `BranchAppearance` and exchanges the names of its
two end cliques. It lets one case of the rung replacement argument cover its mirror image.

## Main definitions

* `BranchAppearance.rev`: the same appearance with the distinguished branch reversed
* `sameBranchReplacementDataRev`: replacement data for the reversed appearance

## Main results

* `oneCliqueReplacement_swap`: a one-clique replacement is symmetric in the two ends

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
  happ := a.happ
  B := a.B.reverse
  c₁ := a.c₂
  c₂ := a.c₁
  hbranch := isBranch_list_reverse a.hbranch
  hfrom := isTrackFrom_reverse a.hfrom
  hodd := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.hodd
  hlen := by
    have h : trackLength a.B.reverse = trackLength a.B := by simp [trackLength]
    rw [h]; exact a.hlen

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

/-- The same-branch witness for the reversed names. -/
def sameBranchReplacementDataRev {N₁ N₂ K Rset T F : Set V} {a : BranchAppearance G J}
    (d : SameBranchReplacementData G N₁ N₂ K Rset T F a) :
    SameBranchReplacementData G N₂ N₁ K Rset T F (BranchAppearance.rev a) where
  r₁ := d.r₂
  r₂ := d.r₁
  p₁ := d.p₂
  p₂ := d.p₁
  P := d.P.reverse
  hP := isPathFrom_reverse d.hP
  hPF := fun x hx => d.hPF x (List.mem_reverse.mp hx)
  hr₁ := d.hr₂
  hr₂ := d.hr₁
  h₁ := d.h₂
  h₂ := d.h₁
  hno := by
    intro x hx y hy hadj
    rcases d.hno x (List.mem_reverse.mp hx) y hy hadj with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  hno_T := d.hno_T.symm
  hleft := d.hright
  hright := d.hleft
  hrung := by
    rw [rev_rung, d.hrung]
    ext x
    simp

end PaperLib.PerfectGraph
