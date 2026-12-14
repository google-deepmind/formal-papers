/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.FirstEndParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.IndexedReduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NotBothMixed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.Outcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SingleFirstAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SingleNeighbourEnd
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a connected set

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `F` be a connected set off the wheel
with no `Y`-complete vertex. Suppose the attachments of `F` on the rim include two vertices of
opposite wheel parity and two nonadjacent vertices. Then some vertex of `F` extends the hub, or some
vertex of `F` is complete to three consecutive `Y`-complete rim vertices, or there is a path through
`F` that joins the ends of three such vertices.

## Main results

* `wheel_or_triple_of_opposite_attachments`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`, let `(C, Y)` be a wheel, and let `F` be a connected set off `C` and `Y` with
no `Y`-complete vertex. Let `X` be the set of attachments of `F` on the rim. Suppose `X` contains
two vertices of opposite wheel parity and two distinct nonadjacent vertices. Then one of the
following holds. Some `v ∈ F` makes `(C, Y ∪ {v})` a wheel. Or some `v ∈ F` has at least four rim
neighbours, and there are three consecutive rim vertices `p₁, p₂, p₃`, all `(Y ∪ {v})`-complete,
such that every other rim neighbour of `v` has the same wheel parity as `p₁`. Or there are three
consecutive `Y`-complete rim vertices `p₁, p₂, p₃` and a path from `p₁` to `p₃` with interior in
`F`, whose interior has no rim neighbours other than `p₁, p₂, p₃`. This is statement 16.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem wheel_or_triple_of_opposite_attachments [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (Y : Set V) (hwheel : IsWheel G C Y)
    (F : Set V) (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (X : Set V) (hX : X = attachments G F {u : V | u ∈ C})
    (hopp : ∃ a ∈ X, ∃ b ∈ X, OppositeWheelParity G C Y a b)
    (hnonadj : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ G.Adj a b) :
    (∃ v ∈ F, IsWheel G C (Y ∪ {v})) ∨
    (∃ v ∈ F, 4 ≤ (G.neighborSet v ∩ {u : V | u ∈ C}).ncard ∧
      ∃ p₁ p₂ p₃ : V, IsPathList G [p₁, p₂, p₃] ∧
        (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
        VertexComplete G p₁ (Y ∪ {v}) ∧ VertexComplete G p₂ (Y ∪ {v}) ∧
        VertexComplete G p₃ (Y ∪ {v}) ∧
        ∀ u ∈ C, G.Adj v u → u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → SameWheelParity G C Y u p₁) ∨
    (∃ p₁ p₂ p₃ : V,
      (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
      VertexComplete G p₁ Y ∧ VertexComplete G p₂ Y ∧ VertexComplete G p₃ Y ∧
      ∃ P : List V, IsPathFrom G P p₁ p₃ ∧ (∀ x ∈ interior P, x ∈ F) ∧
        ∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) := by
  classical
  subst hX
  exact outcome_of_attachment_facts hG hwheel
    (attachment_sets_not_both_mixed G)
    (first_attachments_same_parity G)
    (single_neighbour_end_of_odd_wheel G)
    (noSingleRimNeighbourEnd_of_impossible
      (single_first_attachment_impossible G))
    ⟨hFconn, hFC, hFY, hFnc, hopp, hnonadj⟩

end PaperLib.PerfectGraph
