/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.MinimalSet
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathConfiguration
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem from its steps

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. The case where `F` has one vertex and
the reduction to a minimal `F` are already done. This file shows that the remaining steps give the
theorem. These are the facts that the two attachment sets are not both of mixed parity, that the
first is not, that some end of the path has one rim neighbour, and that the final configuration
cannot occur.

## Main results

* `outcome_of_attachment_facts`: the theorem from its steps

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- `MixedAttachments` is `IsMixedAttachmentSet` with its conjuncts permuted. -/
private theorem attachmentHyp_iff_goodF {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V} :
    MixedAttachments G C Y F ↔ IsMixedAttachmentSet G C Y F := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h3, h1, h2, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h2, h3, h1, h4, h5, h6⟩

/-- Under the four attachment hypotheses, no minimal mixed attachment set has at least two
vertices. -/
private theorem bigCaseFalse_of_claims [Finite V] {G : SimpleGraph V} (hG : InF6 G) {C : List V}
    {Y : Set V}
    (hw : IsWheel G C Y)
    (hc2 : AttachmentSetsNotBothMixed G) (hc3 : FirstAttachmentsSameParity G)
    (hc4 : SingleNeighbourEnd G) (hend : NoSingleRimNeighbourEnd G) :
    NoLargeMinimalMixedSet G C Y := by
  rintro F hF hmin hcard ⟨x₁, hx₁, x₂, hx₂, hne, hnadj, hopp⟩
  obtain ⟨hconn, hFC, hFY, hFnc, -, -⟩ := hF
  have hmin' : ∀ F' : Set V, F' ⊆ F → F' ≠ F →
      ¬ MixedAttachments G C Y F' := by
    intro F' hsub hne' hAH
    have hgood : IsMixedAttachmentSet G C Y F' := attachmentHyp_iff_goodF.mp hAH
    have hlt : F'.ncard < F.ncard :=
      Set.ncard_lt_ncard (LE.le.ssubset_of_ne hsub hne') (Set.toFinite _)
    have := hmin F' hsub hgood
    omega
  exact false_of_minimal_mixed_attachments hG hc2 hc3 hc4 hend hw hFC hFY hconn
    hFnc hcard hmin' hx₁ hx₂ hopp hnadj

/-- Let `G` be in `F₆` and `(C, Y)` a wheel. Suppose `AttachmentSetsNotBothMixed G`,
`FirstAttachmentsSameParity G`, `SingleNeighbourEnd G` and `NoSingleRimNeighbourEnd G` hold. Then
every set `F` satisfying the hypotheses of the attachment theorem satisfies one of its outcomes. -/
theorem outcome_of_attachment_facts [Finite V] {G : SimpleGraph V} (hG : InF6 G) {C : List V} {Y :
    Set V}
    (hw : IsWheel G C Y)
    (hc2 : AttachmentSetsNotBothMixed G) (hc3 : FirstAttachmentsSameParity G)
    (hc4 : SingleNeighbourEnd G) (hend : NoSingleRimNeighbourEnd G)
    {F : Set V} (hF : IsMixedAttachmentSet G C Y F) :
    OddWheelAttachmentOutcome G C Y F :=
  outcome_of_noLargeMinimalMixedSet hG hw
    (bigCaseFalse_of_claims hG hw hc2 hc3 hc4 hend) hF

end PaperLib.PerfectGraph
