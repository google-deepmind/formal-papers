/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar

/-!
# A track through a component

Let `H` be cyclically 3-connected and `S` a set of at least two vertices. A vertex `v` outside `S`
lies in a component of the rest of the graph, and that component has at least two attachments in
`S`. This file shows that some track joins two distinct vertices of `S`, has at least one interior
vertex, and has its interior outside `S`. It walks inside the component between neighbours of two
attachments.

## Main results

* `CyclicallyThreeConnected.exists_two_attachments_track`: the track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Two vertices outside a connected set `F` that both have a neighbour in `F` are joined by a track
with interior in `F`. -/
private theorem exists_track_through_connected {H : SimpleGraph W} {F : Set W}
    (hF : ConnectedSet H F) {u₁ u₂ f₁ f₂ : W}
    (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (hu₁ : u₁ ∉ F) (hu₂ : u₂ ∉ F) (hne : u₁ ≠ u₂)
    (ha₁ : H.Adj u₁ f₁) (ha₂ : H.Adj u₂ f₂) :
    ∃ P : List W, IsTrackFrom H P u₁ u₂ ∧ 2 ≤ pathLength P ∧
      (∀ w ∈ interior P, w ∈ F) := by
  obtain ⟨L, hL, hLF⟩ := hF.exists_isTrackFrom hf₁ hf₂
  refine ⟨u₁ :: (L ++ [u₂]), hL.cons_concat ha₁ ha₂.symm (fun h => hu₁ (hLF u₁ h))
    (fun h => hu₂ (hLF u₂ h)) hne, ?_, fun w hw => hLF w (by simpa [interior] using hw)⟩
  have := List.length_pos_of_ne_nil hL.ne_nil
  simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
  omega

/-- Let `H` be cyclically 3-connected, `S` a set of at least two vertices, and `v ∉ S`. Then there
are distinct `u₁, u₂ ∈ S` and a track from `u₁` to `u₂` of length at least two whose interior avoids
`S`. -/
theorem CyclicallyThreeConnected.exists_two_attachments_track [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) (S : Set W) (hS : 2 ≤ S.ncard) {v : W} (hv : v ∉ S) :
    ∃ (u₁ u₂ : W) (P : List W), u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧
      IsTrackFrom H P u₁ u₂ ∧ 2 ≤ pathLength P ∧ (∀ w ∈ interior P, w ∉ S) := by
  obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem H Sᶜ hv
  have hFS : ∀ w ∈ F, w ∉ S := fun w hw => hF.subset hw
  have hcard : 2 ≤ {w ∈ S | ∃ f ∈ F, H.Adj f w}.ncard :=
    hc3.two_attachments_of_component S F hF ⟨v, hvF⟩ hS
  obtain ⟨u₁, hu₁Att, u₂, hu₂Att, hne⟩ :=
    (Set.one_lt_ncard (s := {w ∈ S | ∃ f ∈ F, H.Adj f w}) (Set.toFinite _)).mp (by omega)
  obtain ⟨hu₁S, f₁, hf₁F, hadj₁⟩ := hu₁Att
  obtain ⟨hu₂S, f₂, hf₂F, hadj₂⟩ := hu₂Att
  obtain ⟨P, hP, hPlen, hPint⟩ :=
    exists_track_through_connected hF.connectedSet hf₁F hf₂F (fun h => hFS u₁ h hu₁S)
      (fun h => hFS u₂ h hu₂S) hne hadj₁.symm hadj₂.symm
  exact ⟨u₁, u₂, P, hu₁S, hu₂S, hne, hP, hPlen, fun w hw => hFS w (hPint w hw)⟩

end PaperLib.PerfectGraph
