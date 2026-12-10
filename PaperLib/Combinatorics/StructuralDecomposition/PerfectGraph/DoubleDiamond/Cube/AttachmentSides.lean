/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.AttachmentsInAB
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.AttachmentsInCD
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorAttachments.TwoSides
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a connected set of minor vertices

Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of minor
vertices outside it with attachments `X` in the cube. This file shows that `X` lies in one of `A ∪
B`, `C ∪ D`, `A ∪ C`, `B ∪ D`, and that `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. The first part
is the result that minor vertices attach to two sides. For the second part, we may assume that `X`
meets both `A ∪ C` and `B ∪ D`, so `X` lies in `A ∪ B` or in `C ∪ D`. The results on attachments
inside these sets finish the proof.

## Main results

* `attachments_two_sides_and_complete_of_minor`: the attachments lie on two sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 14.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of
minor vertices outside it. Then the set `X` of attachments of `F` in the cube lies in one of `A ∪
B`, `C ∪ D`, `A ∪ C`, `B ∪ D`, and `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. This is statement
14.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem attachments_two_sides_and_complete_of_minor [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) :
    (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) ∧
      G.IsCompleteBetween (X ∩ (A ∪ C)) (X ∩ (B ∪ D)) := by
  classical
  have := Fintype.ofFinite V
  -- First show `X` lies in one of the four two-side unions.
  have hfirst :=
    attachments_subset_of_connected_minor
      G hG A B C D hcube F hF hFconn hFminor X hX
  refine ⟨hfirst, ?_⟩
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube.1
  -- The cases `X ⊆ A ∪ C` and `X ⊆ B ∪ D` are vacuous for cross-completeness.
  rcases hfirst with h | h | h | h
  · -- Case `X ⊆ A ∪ B`.
    have key := complete_attachments_of_subset_ab
      G hG A B C D hcube F hF hFconn hFminor X hX h
    intro p hp q hq
    have hpA : p ∈ A := by
      rcases hp.2 with hp' | hp'
      · exact hp'
      · exact absurd hp' (by
          rcases h hp.1 with hA | hB
          · exact Set.disjoint_left.mp dAC hA
          · exact Set.disjoint_left.mp dBC hB)
    have hqB : q ∈ B := by
      rcases hq.2 with hq' | hq'
      · exact hq'
      · exact absurd hq' (by
          rcases h hq.1 with hA | hB
          · exact Set.disjoint_left.mp dAD hA
          · exact Set.disjoint_left.mp dBD hB)
    exact key ⟨hp.1, hpA⟩ ⟨hq.1, hqB⟩
  · -- Case `X ⊆ C ∪ D`.
    have key := complete_attachments_of_subset_cd
      G hG A B C D hcube.1 F hF hFconn X hX h
    intro p hp q hq
    have hpC : p ∈ C := by
      rcases hp.2 with hp' | hp'
      · exact absurd hp' (by
          rcases h hp.1 with hC | hD
          · exact fun hA => Set.disjoint_left.mp dAC hA hC
          · exact fun hA => Set.disjoint_left.mp dAD hA hD)
      · exact hp'
    have hqD : q ∈ D := by
      rcases hq.2 with hq' | hq'
      · exact absurd hq' (by
          rcases h hq.1 with hC | hD
          · exact fun hB => Set.disjoint_left.mp dBC hB hC
          · exact fun hB => Set.disjoint_left.mp dBD hB hD)
      · exact hq'
    exact key ⟨hp.1, hpC⟩ ⟨hq.1, hqD⟩
  · -- `X ⊆ A ∪ C`: `X ∩ (B ∪ D)` is empty
    intro p hp q hq
    exact absurd (h hq.1) (by
      rcases hq.2 with hq' | hq'
      · rintro (hA | hC)
        · exact Set.disjoint_left.mp dAB hA hq'
        · exact Set.disjoint_left.mp dBC hq' hC
      · rintro (hA | hC)
        · exact Set.disjoint_left.mp dAD hA hq'
        · exact Set.disjoint_left.mp dCD hC hq')
  · -- `X ⊆ B ∪ D`: `X ∩ (A ∪ C)` is empty
    intro p hp q hq
    exact absurd (h hp.1) (by
      rcases hp.2 with hp' | hp'
      · rintro (hB | hD)
        · exact Set.disjoint_left.mp dAB hp' hB
        · exact Set.disjoint_left.mp dAD hp' hD
      · rintro (hB | hD)
        · exact Set.disjoint_left.mp dBC hB hp'
        · exact Set.disjoint_left.mp dCD hp' hD)

end PaperLib.PerfectGraph
