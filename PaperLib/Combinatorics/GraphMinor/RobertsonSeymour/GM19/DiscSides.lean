/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S8f
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Collar
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Topology.Connected.Basic

/-!
# The two sides of a closed disc

In a closed connected surface, the complement of a closed disc is connected
(`isPreconnected_compl_disc`). So the complement of an `O`-arc that bounds a closed disc has exactly
two components, and a second closed disc with the same boundary is the closure of the complement of
the first (`discInt_eq_compl`).
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM19

open Set Topology Metric PaperLib.GraphMinor.Surface

variable {T : Type} [TopologicalSpace T] [T2Space T] [ConnectedSpace T]

omit [ConnectedSpace T] in
/-- **Removing a closed disc from a connected open set leaves a connected set.** Take a larger
closed disc around the disc, inside the open set `G`. The open annulus between the two discs is
preconnected, so deleting the closed disc from `G` preserves preconnectedness. -/
theorem isPreconnected_sdiff_disc (hT : IsClosedSurface T) {G Δ : Set T} (hG : IsOpen G)
    (hGc : IsPreconnected G) (hΔ : IsClosedDisc Δ) (hΔG : Δ ⊆ G) : IsPreconnected (G \ Δ) := by
  have hman : ∀ x : T, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  obtain ⟨Δ', hΔ', hin, hΔ'G⟩ := Surface.exists_disc_around hman hΔ (fun x _ ↦ hT.2.2 x) hG
    ((Surface.discBd_subset _).trans hΔG)
  obtain ⟨p⟩ := hΔ.isOArc_discBd
  obtain ⟨c, c', hc, -, hmap₀, hmap', hinv, hrinv, hball, hsph, -⟩ :=
    exists_disc_collar hΔ hΔ' hin p
  have hsubA : ball (0 : ℂ) 2 \ closedBall 0 1 ⊆ closedBall 0 2 :=
    sdiff_subset.trans ball_subset_closedBall
  have hV : discInt Δ' \ Δ = c '' (ball (0 : ℂ) 2 \ closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨hy, hyΔ⟩
      refine ⟨c' y, ⟨?_, ?_⟩, hrinv hy.1⟩
      · have h₂ : c' y ∈ closedBall (0 : ℂ) 2 := hmap' hy.1
        exact lt_of_le_of_ne (mem_closedBall.mp h₂) fun h ↦
          hy.2 (hsph ▸ ⟨c' y, mem_sphere.mpr h, hrinv hy.1⟩)
      · intro h₁
        exact hyΔ (hball ▸ ⟨c' y, h₁, hrinv hy.1⟩)
    · rintro ⟨z, ⟨hz₂, hz₁⟩, rfl⟩
      refine ⟨⟨hmap₀ (ball_subset_closedBall hz₂), fun hbd ↦ ?_⟩, fun hzΔ ↦ ?_⟩
      · rw [← hsph] at hbd
        obtain ⟨w, hw, hwz⟩ := hbd
        have hwb : w ∈ closedBall (0 : ℂ) 2 := sphere_subset_closedBall hw
        have : w = z := by
          have := congrArg c' hwz
          rwa [hinv hwb, hinv (ball_subset_closedBall hz₂)] at this
        exact (mem_ball.mp hz₂).ne (this ▸ mem_sphere.mp hw)
      · rw [← hball] at hzΔ
        obtain ⟨w, hw, hwz⟩ := hzΔ
        have hwb : w ∈ closedBall (0 : ℂ) 2 := closedBall_subset_closedBall (by norm_num) hw
        have : w = z := by
          have := congrArg c' hwz
          rwa [hinv hwb, hinv (ball_subset_closedBall hz₂)] at this
        exact hz₁ (this ▸ hw)
  refine hGc.sdiff_of_isPreconnected_sdiff hΔ.isClosed (hΔ'.isOpen_discInt hman) hin
    (fun x hx ↦ (hΔ'G hx.1).elim (fun h ↦ hΔG h) id) ?_
  rw [hV]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall zero_le_one 2).image _
    (hc.mono hsubA)

/-- **The complement of a closed disc in a closed connected surface is connected.** -/
theorem isPreconnected_compl_disc (hT : IsClosedSurface T) {Δ : Set T} (hΔ : IsClosedDisc Δ) :
    IsPreconnected Δᶜ := by
  have h := isPreconnected_sdiff_disc hT isOpen_univ isPreconnected_univ hΔ (subset_univ _)
  rwa [← compl_eq_univ_sdiff] at h

/-- A second closed disc with the same boundary fills the complement of the first. -/
theorem discInt_eq_compl (hT : IsClosedSurface T) {Δ Δ₂ : Set T} (hΔ : IsClosedDisc Δ)
    (hΔ₂ : IsClosedDisc Δ₂) (hbd : discBd Δ = discBd Δ₂) (hne : Δ ≠ Δ₂) :
    discInt Δ₂ = Δᶜ := by
  have hman : ∀ x : T, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hdis := discInt_disjoint hT hΔ hΔ₂ hbd hne
  have hsub : discInt Δ₂ ⊆ Δᶜ := by
    intro x hx hxΔ
    by_cases hxb : x ∈ discBd Δ
    · exact hx.2 (hbd ▸ hxb)
    · exact disjoint_left.mp hdis ⟨hxΔ, hxb⟩ hx
  refine Subset.antisymm hsub ?_
  obtain ⟨y, hy⟩ := hΔ₂.nonempty_discInt
  refine (isPreconnected_compl_disc hT hΔ).subset_left_of_subset_union (hΔ₂.isOpen_discInt hman)
    hΔ₂.isClosed.isOpen_compl (disjoint_left.mpr fun w hw hn ↦ hn hw.1) (fun x hx ↦ ?_)
    ⟨y, hsub hy, hy⟩
  by_cases hxΔ : x ∈ Δ₂
  · exact Or.inl ⟨hxΔ, fun hb ↦ hx (Surface.discBd_subset _ (hbd.symm ▸ hb))⟩
  · exact Or.inr hxΔ

end PaperLib.GraphMinor.GM19
