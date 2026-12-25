/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.BADerivative
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.HalfPlaneGeometry

/-!
# Side coordinates and orientation reversal

The conformal derivative identities, coordinate transport and reflection preserve the side
conditions.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

namespace PaperLib.EuclideanSpace.KovalevLine

/-- A half-plane extension and its inverse, with actual derivatives on the
two open domains and the appropriate finite boundary values. -/
structure KovalevSide (L : ℝ) (ξ : ℝ → ℂ) (Ω : Set ℂ) where
  /-- Forward extension on the closed half-plane. -/
  F : ℂ → ℂ
  /-- Inverse extension on the closure of the side domain. -/
  G : ℂ → ℂ
  /-- Continuity of the forward map up to the real boundary. -/
  continuousF : ContinuousOn F closedHalfPlane
  /-- Continuity of the inverse map up to the side boundary. -/
  continuousG : ContinuousOn G (closure Ω)
  /-- The forward map sends the open upper half-plane into the side. -/
  mapsF : MapsTo F UpperHalfPlane.upperHalfPlaneSet Ω
  /-- The inverse map sends the side into the open upper half-plane. -/
  mapsG : MapsTo G Ω UpperHalfPlane.upperHalfPlaneSet
  /-- The forward map sends the closed half-plane into the closed side. -/
  mapsFClosed : MapsTo F closedHalfPlane (closure Ω)
  /-- The inverse map sends the closed side into the closed half-plane. -/
  mapsGClosed : MapsTo G (closure Ω) closedHalfPlane
  /-- The forward map sends real boundary points to the frontier of the side. -/
  mapsFBoundary : MapsTo F realAxis (frontier Ω)
  /-- The inverse map sends frontier points to the real axis. -/
  mapsGBoundary : MapsTo G (frontier Ω) realAxis
  /-- The inverse is a left inverse on the closed half-plane. -/
  leftInverse : LeftInvOn G F closedHalfPlane
  /-- The forward map is a right inverse on the closed side. -/
  rightInverse : RightInvOn G F (closure Ω)
  /-- The real boundary is parametrized by the original curve. -/
  boundary : ∀ t : ℝ, F (t : ℂ) = ξ t
  /-- The forward derivative on the open upper half-plane has the desired metric bound. -/
  derivativeF : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt F A z ∧ ‖A‖ ≤ 2000 * L
  /-- The inverse derivative on the open side has the desired metric bound. -/
  derivativeG : ∀ w ∈ Ω, ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt G B w ∧ ‖B‖ ≤ 2000 * L

private lemma complex_real_derivative {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt f A z ∧ ‖A‖ ≤ ‖d‖ := by
  let B := (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ
  refine ⟨B, ?_, ?_⟩
  · exact h.hasFDerivAt.restrictScalars ℝ
  · apply ContinuousLinearMap.opNorm_le_bound B (norm_nonneg d)
    intro v
    simp [B, mul_comm]

lemma pair_conformal_derivatives
    {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hΩ : IsOpen Ω)
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hgl : LeftInvOn g f closedHalfPlane)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    let D := ‖deriv f z‖
    0 < D ∧
      (∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt f A z ∧ ‖A‖ ≤ D) ∧
      (∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt g B (f z) ∧ ‖B‖ ≤ D⁻¹) := by
  dsimp only
  have hf := (hfD.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
  have hg := (hgD.differentiableAt (hΩ.mem_nhds (hfB.mapsTo hz))).hasDerivAt
  have hgf := hg.comp z hf
  have he : (g ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact hgl (upperHalfPlane_subset_closed hw)
  have hder : deriv g (f z) * deriv f z = 1 := by
    have hh := (hgf.congr_of_eventuallyEq he.symm).deriv
    simpa using hh.symm
  have hD : 0 < ‖deriv f z‖ := by
    apply norm_pos_iff.mpr
    intro h
    simp [h] at hder
  have hnorm : ‖deriv g (f z)‖ = ‖deriv f z‖⁻¹ := by
    have hh := congrArg norm hder
    rw [norm_mul, norm_one] at hh
    rw [← one_div]
    exact (eq_div_iff hD.ne').mpr hh
  obtain ⟨A, hA, hAn⟩ := complex_real_derivative hf
  obtain ⟨B, hB, hBn⟩ := complex_real_derivative hg
  exact ⟨hD, ⟨A, hA, hAn⟩, B, hB, hBn.trans_eq hnorm⟩

lemma ba_homeomorph_transport {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ)
    (e : ℂ ≃ₜ ℂ) (he : ∀ w, e w = scaledBA ψ w) :
    BijOn e UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet ∧
    BijOn e closedHalfPlane closedHalfPlane ∧ BijOn e realAxis realAxis := by
  have hp (w : ℂ) :
      e w ∈ UpperHalfPlane.upperHalfPlaneSet ↔ w ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (e w).im ↔ 0 < w.im
    rw [he, scaledBA_im_pos_iff hψ hm]
  have h0 (w : ℂ) : e w ∈ realAxis ↔ w ∈ realAxis := by
    change (e w).im = 0 ↔ w.im = 0
    rw [he, scaledBA_im_zero_iff hψ hm]
  have hc (w : ℂ) : e w ∈ closedHalfPlane ↔ w ∈ closedHalfPlane := by
    change 0 ≤ (e w).im ↔ 0 ≤ w.im
    have hp' : 0 < (e w).im ↔ 0 < w.im := hp w
    have h0' : (e w).im = 0 ↔ w.im = 0 := h0 w
    have h0'' : 0 = (e w).im ↔ 0 = w.im :=
      ⟨fun h ↦ (h0'.mp h.symm).symm, fun h ↦ (h0'.mpr h.symm).symm⟩
    simp only [le_iff_lt_or_eq, hp', h0'']
  have hB {S : Set ℂ} (h : ∀ w, e w ∈ S ↔ w ∈ S) : BijOn e S S := by
    refine ⟨fun w hw ↦ (h w).2 hw, e.injective.injOn, ?_⟩
    intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (h (e.symm w)).1 (by simpa using hw)
  exact ⟨hB hp, hB hc, hB h0⟩

private noncomputable def horizontalReflect : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap

private lemma horizontalReflect_norm (w : ℂ) : ‖horizontalReflect w‖ = ‖w‖ := by
  simp [horizontalReflect]

private lemma horizontalReflect_involutive (w : ℂ) :
    horizontalReflect (horizontalReflect w) = w := by apply Complex.ext <;> simp [horizontalReflect]

private lemma horizontalReflect_im (w : ℂ) : (horizontalReflect w).im = w.im := by
  simp [horizontalReflect]

private lemma horizontalReflect_upper : MapsTo horizontalReflect
    UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  change 0 < (horizontalReflect w).im
  rwa [horizontalReflect_im]

private lemma horizontalReflect_closed :
    MapsTo horizontalReflect closedHalfPlane closedHalfPlane := by
  intro w hw
  change 0 ≤ (horizontalReflect w).im
  rwa [horizontalReflect_im]

private lemma horizontalReflect_axis : MapsTo horizontalReflect realAxis realAxis := by
  intro w hw
  change (horizontalReflect w).im = 0
  rwa [horizontalReflect_im]

private lemma horizontalReflect_real (t : ℝ) : horizontalReflect (t : ℂ) = ((-t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [horizontalReflect]

private lemma horizontalReflect_opNorm : ‖horizontalReflect‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound horizontalReflect zero_le_one
  intro v
  rw [horizontalReflect_norm, one_mul]

/-- Reverse the boundary parametrization by horizontal reflection of the upper half-plane. -/
noncomputable def KovalevSide.reverse {L : ℝ} {ξ : ℝ → ℂ} {Ω : Set ℂ}
    (S : KovalevSide L (fun t ↦ ξ (-t)) Ω) :
    KovalevSide L ξ Ω where
  F := S.F ∘ horizontalReflect
  G := horizontalReflect ∘ S.G
  continuousF := S.continuousF.comp horizontalReflect.continuous.continuousOn
    horizontalReflect_closed
  continuousG := horizontalReflect.continuous.comp_continuousOn S.continuousG
  mapsF := S.mapsF.comp horizontalReflect_upper
  mapsG := horizontalReflect_upper.comp S.mapsG
  mapsFClosed := S.mapsFClosed.comp horizontalReflect_closed
  mapsGClosed := horizontalReflect_closed.comp S.mapsGClosed
  mapsFBoundary := S.mapsFBoundary.comp horizontalReflect_axis
  mapsGBoundary := horizontalReflect_axis.comp S.mapsGBoundary
  leftInverse := by
    intro w hw
    change horizontalReflect (S.G (S.F (horizontalReflect w))) = w
    rw [S.leftInverse (by simpa [closedHalfPlane, horizontalReflect_im] using hw),
      horizontalReflect_involutive]
  rightInverse := by
    intro w hw
    change S.F (horizontalReflect (horizontalReflect (S.G w))) = w
    rw [horizontalReflect_involutive, S.rightInverse hw]
  boundary := by
    intro t
    change S.F (horizontalReflect (t : ℂ)) = ξ t
    rw [horizontalReflect_real, S.boundary]
    simp
  derivativeF := by
    intro w hw
    obtain ⟨A, hA, hAn⟩ := S.derivativeF (horizontalReflect w)
      (by simpa [UpperHalfPlane.upperHalfPlaneSet, horizontalReflect_im] using hw)
    refine ⟨A.comp horizontalReflect, hA.comp w horizontalReflect.hasFDerivAt, ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left horizontalReflect_opNorm (norm_nonneg A)).trans
        (by simpa using hAn))
  derivativeG := by
    intro w hw
    obtain ⟨A, hA, hAn⟩ := S.derivativeG w hw
    refine ⟨horizontalReflect.comp A, horizontalReflect.hasFDerivAt.comp w hA, ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right horizontalReflect_opNorm (norm_nonneg A)).trans
        (by simpa using hAn))


/-- The forward map of the reversed side reflects the argument horizontally. -/
lemma KovalevSide.reverse_forward {L : ℝ} {ξ : ℝ → ℂ} {Ω : Set ℂ}
    (S : KovalevSide L (fun t ↦ ξ (-t)) Ω) (w : ℂ) :
    S.reverse.F w = S.F ((-Complex.conjCLE.toContinuousLinearMap) w) := (rfl)

/-- The inverse map of the reversed side reflects the image horizontally. -/
lemma KovalevSide.reverse_inverse {L : ℝ} {ξ : ℝ → ℂ} {Ω : Set ℂ}
    (S : KovalevSide L (fun t ↦ ξ (-t)) Ω) (w : ℂ) :
    S.reverse.G w = (-Complex.conjCLE.toContinuousLinearMap) (S.G w) := (rfl)


end PaperLib.EuclideanSpace.KovalevLine
