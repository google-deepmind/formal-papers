/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley

/-!
# Bounded subharmonic boundary comparison

Use conformal covariance, harmonic mean value and dominated convergence on finite angle
intervals.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter MeasureTheory Metric Complex Topology InnerProductSpace
open scoped Interval Topology Laplacian ContDiff
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

/-- Subharmonic comparison with harmonic boundary data on a strictly smaller disk. -/
private lemma subharmonic_center_le_circleAverage {u : ℂ → ℝ}
    (hu : TauCeti.SubharmonicOn u (ball 0 1)) {r : ℝ} (hr : 0 ≤ r ∧ r < 1) :
    u 0 ≤ Real.circleAverage u 0 r := by
  rcases hr.1.eq_or_lt with he | hpos
  · rw [← he, Real.circleAverage_zero]
  have hball : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  obtain ⟨h, hh, hhc, hhs⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : ℂ)) (r := r)
      (hu.continuousOn.mono (sphere_subset_closedBall.trans hball))
  have hcenter : u 0 ≤ h 0 :=
    (hu.mono (ball_subset_closedBall.trans hball)).le_of_le_sphere
      (hu.continuousOn.mono hball) hh hhc (fun x hx ↦ (hhs hx).ge)
      0 (mem_closedBall_self hpos.le)
  have hmean : Real.circleAverage h 0 r = h 0 := by
    apply InnerProductSpace.HarmonicContOnCl.circleAverage_eq
    rw [abs_of_pos hpos]
    exact HarmonicContOnCl.mk_ball hh hhc
  have hboundary : Real.circleAverage h 0 r = Real.circleAverage u 0 r :=
    Real.circleAverage_congr_sphere fun x hx ↦ hhs (by simpa [abs_of_pos hpos] using hx)
  exact hcenter.trans (hmean.symm.trans hboundary).le

private lemma subharmonic_circleAverage_limit_le
    {u g : ℂ → ℝ} {r : ℕ → ℝ} (hu : TauCeti.SubharmonicOn u (ball 0 1))
    (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z ∧ u z ≤ 1)
    (hlim : ∀ θ ∈ Ioo 0 (2 * Real.pi), Tendsto (fun n ↦ u (circleMap 0 (r n) θ))
      atTop (𝓝 (g (circleMap 0 1 θ)))) :
    u 0 ≤ Real.circleAverage g 0 1 := by
  let T := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let f : ℕ → ℝ → ℝ := fun n θ ↦ u (circleMap 0 (r n) θ)
  let fLim : ℝ → ℝ := fun θ ↦ g (circleMap 0 1 θ)
  have hmem (n : ℕ) (θ : ℝ) : circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg (hr n).1]
    exact (hr n).2
  have hf (n : ℕ) : Continuous (f n) :=
    hu.continuousOn.comp_continuous (continuous_circleMap 0 (r n)) (hmem n)
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) volume
    exact (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ))
      (Icc (0 : ℝ) T) volume).mono_set Ioo_subset_Icc_self
  have hb (n : ℕ) : ∀ᵐ θ ∂μ, ‖f n θ‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro θ
    obtain ⟨hlo, hhi⟩ := hbound _ (hmem n θ)
    simpa only [f, Real.norm_of_nonneg hlo] using hhi
  have haelim : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ f n θ) atTop (𝓝 (fLim θ)) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun θ hθ ↦ hlim θ hθ)
  have hDC := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (hf n).aestronglyMeasurable) h1 hb haelim
  have hCircle (v : ℂ → ℝ) (R : ℝ) : Real.circleAverage v 0 R =
      T⁻¹ * (∫ θ, v (circleMap 0 R θ) ∂μ) := by
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hCA : Tendsto (fun n ↦ Real.circleAverage u 0 (r n)) atTop
      (𝓝 (Real.circleAverage g 0 1)) := by
    simp only [hCircle]
    exact tendsto_const_nhds.mul hDC
  apply ge_of_tendsto' hCA
  intro n
  exact subharmonic_center_le_circleAverage hu (hr n)


/-- Radial convergence to the Cayley boundary value away from the omitted point. -/
private lemma cayley_pullback_radial_tendsto
    {H : ℂ → ℝ} (hHc : ContinuousOn H {z : ℂ | 0 ≤ z.im})
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
    (hrlim : Tendsto r atTop (𝓝 1)) (θ : ℝ) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    Tendsto (fun n ↦ H (I * (1 + circleMap 0 (r n) θ) / (1 - circleMap 0 (r n) θ)))
      atTop (𝓝 (H (inverseCayleyCoord (circleMap 0 1 θ)))) := by
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  have hmaps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  let w := circleMap 0 1 θ
  have hw : ‖w‖ = 1 := by simp [w]
  have hw1 : w ≠ 1 := by
    obtain ⟨x, hx⟩ : θ ∈ range cayleyAngle := by rw [range_cayleyAngle]; exact hθ
    dsimp [w]
    rw [← hx]
    simp only [circleMap_zero, Complex.ofReal_one, one_mul]
    rw [exp_cayleyAngle_mul_I]
    intro heq
    have hden : (x : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
    have h := congrArg Complex.im ((div_eq_one_iff_eq hden).mp heq)
    simp at h
    linarith
  have hwlim : Tendsto (fun n ↦ circleMap 0 (r n) θ) atTop (𝓝 w) := by
    have hc : Continuous (fun R : ℝ ↦ circleMap 0 R θ) := by unfold circleMap; fun_prop
    exact hc.continuousAt.tendsto.comp hrlim
  have hφlim : Tendsto (fun n ↦ φ (circleMap 0 (r n) θ)) atTop (𝓝 (φ w)) :=
    (hasDerivAt_I_mul_one_add_div_one_sub hw1).continuousAt.tendsto.comp hwlim
  have hφw : φ w = (inverseCayleyCoord w : ℂ) := (ofReal_inverseCayleyCoord hw).symm
  have hφwmem : φ w ∈ {z : ℂ | 0 ≤ z.im} := by rw [hφw]; simp
  have hmem (n : ℕ) : φ (circleMap 0 (r n) θ) ∈ {z : ℂ | 0 ≤ z.im} := by
    have hh : circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg (hr n).1]
      exact (hr n).2
    have hIm : 0 < (φ (circleMap 0 (r n) θ)).im := hmaps hh
    exact hIm.le
  have hwithin : Tendsto (fun n ↦ φ (circleMap 0 (r n) θ)) atTop
      (𝓝[{z : ℂ | 0 ≤ z.im}] (φ w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφlim, Eventually.of_forall hmem⟩
  have hc := (hHc (φ w) hφwmem).tendsto.comp hwithin
  rw [hφw] at hc
  exact hc

/-- At the pole i, a bounded nonnegative subharmonic function with continuous
finite boundary values is at most its Poisson boundary average. -/
lemma upperHalfPlane_smooth_poisson_le
    {H : ℂ → ℝ} (hH : ContDiffOn ℝ 2 H UpperHalfPlane.upperHalfPlaneSet)
    (hHLap : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ Δ H z)
    (hHc : ContinuousOn H {z : ℂ | 0 ≤ z.im})
    (hb : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ H z ∧ H z ≤ 1) :
    H I ≤ ∫ t : ℝ, upperHalfPlanePoissonKernel I t * H t := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < 1 := by
    dsimp [r]
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  have hrlim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let u := H ∘ φ
  let g : ℂ → ℝ := fun w ↦ H (inverseCayleyCoord w)
  have hmaps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hφCD (w : ℂ) (hw : w ∈ ball 0 1) : ContDiffAt ℂ 2 φ w := by
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    unfold φ
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr (Ne.symm hw1))
  have huCD : ContDiffOn ℝ 2 u (ball 0 1) := by
    intro w hw
    have hHa := hH.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hmaps hw))
    exact (hHa.comp w ((hφCD w hw).restrict_scalars ℝ)).contDiffWithinAt
  have huLap (w : ℂ) (hw : w ∈ ball 0 1) : 0 ≤ Δ u w := by
    change 0 ≤ Δ (H ∘ φ) w
    have hHa : ContDiffAt ℝ 2 H (φ w) :=
      hH.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hmaps hw))
    rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul (f := H) (m := φ) (z := w) hHa
      (hφCD w hw), smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (hHLap _ (hmaps hw))
  have hu : TauCeti.SubharmonicOn u (ball 0 1) :=
    huCD.subharmonicOn_of_laplacian_nonneg isOpen_ball huLap
  have hlim (θ : ℝ) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
      Tendsto (fun n ↦ u (circleMap 0 (r n) θ)) atTop (𝓝 (g (circleMap 0 1 θ))) :=
    cayley_pullback_radial_tendsto hHc hr hrlim θ hθ
  have h := subharmonic_circleAverage_limit_le hu hr
    (fun w hw ↦ hb (φ w) (hmaps hw)) hlim
  have hφzero : φ 0 = I := by simp [φ]
  change H (φ 0) ≤ Real.circleAverage g 0 1 at h
  rw [hφzero] at h
  change H I ≤ Real.circleAverage (fun w ↦ H (inverseCayleyCoord w)) 0 1 at h
  rw [circleAverage_comp_inverseCayleyCoord (fun t : ℝ ↦ H (t : ℂ))] at h
  simpa only [smul_eq_mul] using h

end PaperLib.EuclideanSpace.KovalevLine
