/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SideGeometry
public import PaperLib.Analysis.PlanarBiLipschitz.Basic

/-!
# Side extension from conformal increment bounds

Translate the conformal increment estimates into the quantitative bounds on both
derivatives.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The derivatives of the composed extensions obey the desired metric bounds. -/
private lemma composed_side_derivative_bounds
    {Ω : Set ℂ} {f g : ℂ → ℂ} {ψ : ℝ → ℝ} {L : ℝ}
    (hL : 1 ≤ L)
    (hψ : Continuous ψ) (hm : StrictMono ψ)
    (e : ℂ ≃ₜ ℂ) (he : ∀ w, e w = scaledBA ψ w)
    (hΩ : IsOpen Ω) (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hInc : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      let x := z.re; let y := z.im; let D := ‖deriv f z‖
      0 < D ∧ ψ (x + y) - ψ (x - y) ≤ 400 * L * y * D ∧
        y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x + y) - ψ (x + y / 4) ∧
        y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x - y / 4) - ψ (x - y))
    (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (f ∘ e.symm) A (e z) ∧ ‖A‖ ≤ 2000 * L) ∧
      (∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (e ∘ g) B (f z) ∧ ‖B‖ ≤ 2000 * L) := by
  let x := z.re; let y := z.im
  let D := ‖deriv f z‖
  let a := ψ (x + y) - ψ x; let b := ψ x - ψ (x - y)
  let γ := ψ (x + y) - baAverage ψ x y; let δ := baAverage ψ x (-y) - ψ (x - y)
  obtain ⟨hD, ⟨df, hdf, hdfN⟩, dg, hdg, hdgN⟩ :=
    pair_conformal_derivatives hΩ hfD hgD hfB hgl hz
  obtain ⟨de, des, hde, hdes, hdeN, hdesN, hγ, hδ, hmn⟩ :=
    scaledBA_derivative_pair hψ hm e he hz
  obtain ⟨_, hLong, hShortR, hShortL⟩ := hInc z hz
  have hAB : a + b ≤ 400 * L * y * D := by dsimp [a, b]; linarith
  have hmin : y * D * (17 / 100) ^ 2 / (32 * L) ≤ min γ δ := by
    apply le_min
    · have h := div_le_div_of_nonneg_right hShortR (by norm_num : (0 : ℝ) ≤ 4)
      convert h.trans hγ using 1
      field_simp [show L ≠ 0 by linarith]
      ring
    · have h := div_le_div_of_nonneg_right hShortL (by norm_num : (0 : ℝ) ≤ 4)
      convert h.trans hδ using 1
      field_simp [show L ≠ 0 by linarith]
      ring
  obtain ⟨hBack, hFor⟩ := ba_optimized_constants hz hD hmn hL hAB hmin
  have hdf' : HasFDerivAt f df (e.symm (e z)) := by simpa using hdf
  have hde' : HasFDerivAt e de (g (f z)) := by
    rwa [hgl (Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane hz)]
  refine ⟨⟨df.comp des, hdf'.comp (e z) hdes, ?_⟩,
    de.comp dg, hde'.comp (f z) hdg, ?_⟩
  · calc
      ‖df.comp des‖ ≤ ‖df‖ * ‖des‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ D * (3 * y / (2 * min γ δ)) := mul_le_mul hdfN hdesN (norm_nonneg _) hD.le
      _ = 3 * y * D / (2 * min γ δ) := by ring
      _ ≤ 2000 * L := hFor
  · calc
      ‖de.comp dg‖ ≤ ‖de‖ * ‖dg‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (4 * (a + b) / y) * D⁻¹ :=
        mul_le_mul hdeN hdgN (norm_nonneg _) (by
          have hn := norm_nonneg de; linarith)
      _ = 4 * (a + b) / (y * D) := by field_simp [(show 0 < y from hz).ne', hD.ne']
      _ ≤ 2000 * L := hBack

/-- The averaging map takes the original boundary parametrization to the line. -/
private lemma composed_side_boundary {f : ℂ → ℂ} {ξ : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hs : Function.Surjective ψ) (e : ℂ ≃ₜ ℂ) (he : ∀ w, e w = scaledBA ψ w)
    (hparam : ∀ t : ℝ, f (t : ℂ) = ξ (ψ t)) (t : ℝ) :
    (f ∘ e.symm) (t : ℂ) = ξ t := by
  obtain ⟨u, hu⟩ := hs t
  have h := he (u : ℂ)
  rw [scaledBA_real, hu] at h
  change f (e.symm (t : ℂ)) = ξ t
  rw [← h, e.symm_apply_apply, hparam, hu]

theorem side_of_increasing_parameter_of_bounds
    {Ω : Set ℂ} {f g : ℂ → ℂ} {ξ : ℝ → ℂ} {ψ : ℝ → ℝ} {L : ℝ}
    (hL : 1 ≤ L)
    (hψ : Continuous ψ) (hm : StrictMono ψ) (hs : Function.Surjective ψ)
    (hparam : ∀ t : ℝ, f (t : ℂ) = ξ (ψ t))
    (hΩ : IsOpen Ω)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane) (hgC : ContinuousOn g (closure Ω))
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hfcl : BijOn f Complex.closedUpperHalfPlane (closure Ω))
    (hfr : BijOn f realAxis (frontier Ω))
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgR : MapsTo g (frontier Ω) realAxis)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hgr : RightInvOn g f (closure Ω))
    (hInc : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      let x := z.re; let y := z.im; let D := ‖deriv f z‖
      0 < D ∧ ψ (x + y) - ψ (x - y) ≤ 400 * L * y * D ∧
        y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x + y) - ψ (x + y / 4) ∧
        y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x - y / 4) - ψ (x - y)) :
    HasKovalevSide L ξ Ω := by
  obtain ⟨e, he⟩ := exists_scaledBA_homeomorph hψ hm hs
  obtain ⟨heU, heCl, heR⟩ := ba_homeomorph_transport hψ hm e he
  have hesU : MapsTo e.symm UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz ↦ by obtain ⟨w, hw, h⟩:=heU.surjOn hz; rwa [← h, e.symm_apply_apply]
  have hesCl : MapsTo e.symm Complex.closedUpperHalfPlane Complex.closedUpperHalfPlane :=
    fun z hz ↦ by obtain ⟨w, hw, h⟩:=heCl.surjOn hz; rwa [← h, e.symm_apply_apply]
  have hesR : MapsTo e.symm realAxis realAxis :=
    fun z hz ↦ by obtain ⟨w, hw, h⟩:=heR.surjOn hz; rwa [← h, e.symm_apply_apply]
  have hgCl : MapsTo g (closure Ω) Complex.closedUpperHalfPlane := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfcl.surjOn hw
    rwa [hgl hz]
  let F := f ∘ e.symm
  let G := e ∘ g
  have hboundary (t : ℝ) : F (t : ℂ) = ξ t :=
    composed_side_boundary hs e he hparam t
  have hder (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      (∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt F A (e z) ∧ ‖A‖ ≤ 2000 * L) ∧
        (∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt G B (f z) ∧ ‖B‖ ≤ 2000 * L) :=
    composed_side_derivative_bounds hL hψ hm e he hΩ hfD hgD hfB hgl hInc z hz
  refine ⟨F, G, {
    continuousF := hfC.comp e.symm.continuous.continuousOn hesCl
    continuousG := e.continuous.comp_continuousOn hgC
    mapsF := hfB.mapsTo.comp hesU
    mapsG := heU.mapsTo.comp hgU
    mapsFClosed := hfcl.mapsTo.comp hesCl
    mapsGClosed := heCl.mapsTo.comp hgCl
    mapsFBoundary := hfr.mapsTo.comp hesR
    mapsGBoundary := heR.mapsTo.comp hgR
    leftInverse := ?_
    rightInverse := ?_
    boundary := hboundary
    derivativeF := ?_
    derivativeG := ?_ }⟩
  · intro w hw
    change e (g (f (e.symm w))) = w
    rw [hgl (hesCl hw), e.apply_symm_apply]
  · intro w hw
    change f (e.symm (e (g w))) = w
    rw [e.symm_apply_apply, hgr hw]
  · intro w hw
    simpa using (hder (e.symm w) (hesU hw)).1
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hfB.surjOn hw
    exact (hder z hz).2


end PaperLib.EuclideanSpace.KovalevLine
