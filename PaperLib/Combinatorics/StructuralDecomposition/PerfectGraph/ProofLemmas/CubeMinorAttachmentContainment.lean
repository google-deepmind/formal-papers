/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainment

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.DoubleDiamond PaperLib.PerfectGraph.Types.DoubleDiamond.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT

theorem cubeMinorAttachmentContainment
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
    CubeMinorAttachmentContainmentCore.cubeMinorAttachmentContainment
      G hG A B C D hcube F hF hFconn hFminor X hX

end PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainment
