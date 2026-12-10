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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorAttachments.Containment
import Mathlib.Tactic.TypeStar

/-!
# Minor vertices attach to two sides of a cube

Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `F` be a connected set of minor
vertices outside it. This file states that the attachments of `F` in the cube lie in one of `A ∪ B`,
`C ∪ D`, `A ∪ C` and `B ∪ D`. The proof is in the other files of this directory.

## Main results

* `attachments_subset_of_connected_minor`: the attachments lie in two sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of
minor vertices outside the cube. Then the attachments of `F` in the cube lie in one of `A ∪ B`, `C ∪
D`, `A ∪ C` and `B ∪ D`. -/
theorem attachments_subset_of_connected_minor
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) :
    X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D := by
  classical
  have := Fintype.ofFinite V
  exact
    minor_attachments_subset_of_maximalCube
      G hG A B C D hcube F hF hFconn hFminor X hX

end PaperLib.PerfectGraph
