/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# The outcomes of the attachment theorem for knots

Let `F` be a connected set off a knot, whose attachments in the knot are not local. The attachment
theorem for knots says that `F` contains a vertex or a path that sees the knot in one of four ways.
This file states the four outcomes. It also treats the third outcome for two adjacent vertices,
which is the form in which it appears when the paths of the knot have length one.

## Main definitions

* `Knot.AttachmentOutcome`: the four outcomes

## Main results

* `Knot.attachmentOutcome_of_adj`: two adjacent vertices that copy the two ends of a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G)

/-- The four outcomes of the attachment theorem for knots. Up to symmetry between the two
paths, between the two antipaths, and between the ends, they are as follows.

1. The neighbours of some vertex of `F` resolve the knot.
2. There is a path `R` in `F` from `r₁` to `r₂` such that `r₁` has the same neighbours as `a₁` in
   `P₂ ∪ Q₁ ∪ Q₂` and the rest of `R` has none there, while `r₂` has a neighbour on `P₁` other than
   `a₁` and the rest of `R` has none.
3. There is an odd path `R` in `F` from `r₁` to `r₂` such that `r₁` and `r₂` have the same
   neighbours as `a₁` and `b₁` in `P₂ ∪ Q₁ ∪ Q₂`, the interior of `R` has no neighbours there, and
   the only edges between `R` and `P₁` are `r₁a₁` and `r₂b₁`, if present.
4. Some vertex of `F` has the same neighbours as `x₁` in `P₁ ∪ P₂ ∪ Q₂`, and it has a nonneighbour
   on `Q₁` other than `x₁`.

Here the path is `P i` with `a₁ = p i s` and `b₁ = p i (s + 1)`, and the antipath is `Q j` with
`x₁ = q j t`. -/
@[expose] def AttachmentOutcome (F : Set V) : Prop :=
  (∃ f ∈ F, k.Resolves (G.neighborSet f)) ∨
  (∃ i s R r₁ r₂, (∀ v ∈ R, v ∈ F) ∧
    IsPathCopyingEnd G {v | v ∈ R} (k.P i) (k.p i s) (k.offP i) R r₁ r₂) ∨
  (∃ i s R r₁ r₂, (∀ v ∈ R, v ∈ F) ∧
    IsPathCopyingEnds G {v | v ∈ R} (k.p i s) (k.p i (s + 1)) (k.offP i) R r₁ r₂ ∧
    ∀ u ∈ R, ∀ w ∈ k.P i, G.Adj u w → (u = r₁ ∧ w = k.p i s) ∨ (u = r₂ ∧ w = k.p i (s + 1))) ∨
  ∃ j t, ∃ f ∈ F, (∀ w ∈ k.offQ j, (G.Adj f w ↔ G.Adj (k.q j t) w)) ∧
    ∃ w ∈ k.Q j, w ≠ k.q j t ∧ ¬ G.Adj f w

/-- Let `f₁` and `f₂` be adjacent vertices of `F` that have the same neighbours as the two ends of
`P i` off `P i`. If on `P i` each of them sees at most the end that it copies, then the edge `f₁f₂`
is the path of the third outcome. -/
theorem attachmentOutcome_of_adj {F : Set V} {f₁ f₂ : V} (h₁ : f₁ ∈ F) (h₂ : f₂ ∈ F)
    (hadj : G.Adj f₁ f₂) (i s : Fin 2)
    (hoff₁ : ∀ w ∈ k.offP i, (G.Adj f₁ w ↔ G.Adj (k.p i s) w))
    (hoff₂ : ∀ w ∈ k.offP i, (G.Adj f₂ w ↔ G.Adj (k.p i (s + 1)) w))
    (hP₁ : ∀ w ∈ k.P i, G.Adj f₁ w → w = k.p i s)
    (hP₂ : ∀ w ∈ k.P i, G.Adj f₂ w → w = k.p i (s + 1)) : k.AttachmentOutcome F := by
  have hmem : ∀ v ∈ [f₁, f₂], v = f₁ ∨ v = f₂ := by simp
  refine Or.inr (Or.inr (Or.inl ⟨i, s, [f₁, f₂], f₁, f₂, fun v hv => ?_,
    ⟨isPathFrom_pair hadj, rfl, ⟨0, rfl⟩, hoff₁, hoff₂, fun v hv hv₁ hv₂ => ?_⟩,
    fun v hv w hw hvw => ?_⟩))
  · rcases hmem v hv with rfl | rfl
    exacts [h₁, h₂]
  · exact ((hmem v hv).elim hv₁ hv₂).elim
  · rcases hmem v hv with rfl | rfl
    exacts [Or.inl ⟨rfl, hP₁ w hw hvw⟩, Or.inr ⟨rfl, hP₂ w hw hvw⟩]

end Knot

end PaperLib.PerfectGraph
