/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.Complex.PlanarHarmonicCritical
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Planar Subharmonic Circle Means and Holomorphic Pullbacks

Establishes the circle sub-mean-value inequality, conformal/holomorphic pullback invariance, and
standard holomorphic constructions ($\max(\log |f|, 0)$ and $|f|^p$ for $p > 0$) for planar
subharmonic functions (`TauCeti.SubharmonicOn`) on open subsets of `ℂ` under standard Lean axioms.

## Main declarations

* `Complex.subharmonicOn_circleAverage_le`: circle sub-mean-value inequality
  $u(c) \le \frac{1}{2\pi} \int_0^{2\pi} u(c + r e^{i\theta}) \, d\theta$ for subharmonic `u`.
* `Complex.subharmonicOn_comp_differentiableOn`: holomorphic pullback invariance — `u ∘ φ` is
  subharmonic on `U` whenever `φ` is holomorphic on `U` into `V` and `u` is subharmonic on `V`.
* `Complex.subharmonicOn_max_log_norm_zero`: subharmonicity of `z ↦ max (Real.log ‖f z‖) 0` for
  holomorphic `f`.
* `Complex.subharmonicOn_norm_rpow`: subharmonicity of `z ↦ ‖f z‖ ^ p` for holomorphic `f` and
  `p > 0`.

## References

* Greg Markowsky, Clayton McDonald, *Complex analytic proofs of two probabilistic theorems*,
  arXiv:2511.03872 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

private lemma integral_ball_eq_integral_Ioo_circleAverage {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hu : ContinuousOn u (closedBall z₀ r)) :
    ∫ y in ball z₀ r, u y = ∫ ρ in Ioo 0 r, (2 * π * ρ) * Real.circleAverage u z₀ ρ := by
  have hshift : ∫ y in ball z₀ r, u y = ∫ w in ball (0 : ℂ) r, u (z₀ + w) := by
    have hpre : (fun w : ℂ ↦ z₀ + w) ⁻¹' ball z₀ r = ball (0 : ℂ) r := by
      ext w; simp [mem_ball, dist_eq_norm]
    simpa [hpre] using ((measurePreserving_add_left volume z₀).setIntegral_preimage_emb
      (Homeomorph.addLeft z₀).measurableEmbedding u (ball z₀ r)).symm
  have hpol := Complex.integral_comp_polarCoord_symm
    ((ball (0 : ℂ) r).indicator fun w ↦ u (z₀ + w))
  have hind : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π →
      p.1 • (ball (0 : ℂ) r).indicator (fun w ↦ u (z₀ + w)) (Complex.polarCoord.symm p) =
      (Ioo 0 r ×ˢ Ioo (-π) π).indicator (fun q : ℝ × ℝ ↦ q.1 * u (circleMap z₀ q.1 q.2)) p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hcm : (Complex.polarCoord.symm (ρ, θ) : ℂ) = circleMap 0 ρ θ := by
      rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_ofReal_mul_I]
    have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) r ↔ ρ < r := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ]
    by_cases hρr : ρ < r
    · have h1 : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ ball (0 : ℂ) r := hcm ▸ hmem.mpr hρr
      have h2 : (ρ, θ) ∈ Ioo 0 r ×ˢ Ioo (-π) π := ⟨⟨hρ, hρr⟩, hθ⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hcm, smul_eq_mul]
      simp [circleMap, add_comm]
    · have h1 : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ ball (0 : ℂ) r := by rwa [hcm, hmem]
      have h2 : (ρ, θ) ∉ Ioo 0 r ×ˢ Ioo (-π) π := fun h ↦ hρr h.1.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  have hpol2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0 : ℂ) r).indicator (fun w ↦ u (z₀ + w)) (Complex.polarCoord.symm p) =
      ∫ q in Ioo 0 r ×ˢ Ioo (-π) π, q.1 * u (circleMap z₀ q.1 q.2) := by
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 * u (circleMap z₀ q.1 q.2))
      (Ioo 0 r ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 * u (circleMap z₀ q.1 q.2))
        (Icc 0 r ×ˢ Icc (-π) π) := by
      have hmap : Continuous (fun q : ℝ × ℝ ↦ circleMap z₀ q.1 q.2) := by
        have hrew : (fun q : ℝ × ℝ ↦ circleMap z₀ q.1 q.2) =
            fun q ↦ z₀ + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * I) := by
          ext q; rw [← circleMap_zero, ← circleMap_sub_center z₀]; ring
        rw [hrew]; fun_prop
      refine continuousOn_fst.mul (hu.comp hmap.continuousOn ?_)
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      rw [mem_closedBall, dist_eq_norm]
      simp only [circleMap, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg hρ.1, norm_exp_ofReal_mul_I, mul_one]
      exact hρ.2
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [_root_.polarCoord_target] at hpol
  rw [hshift, ← integral_indicator measurableSet_ball, ← hpol, hpol2,
    Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
  dsimp only
  rw [integral_const_mul]
  have hper : Function.Periodic (fun θ : ℝ ↦ u (circleMap z₀ ρ θ)) (2 * π) := fun θ ↦
    congrArg u (periodic_circleMap z₀ ρ θ)
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  have hper_eq : ∫ θ in (-π)..π, u (circleMap z₀ ρ θ) =
      ∫ θ in (0 : ℝ)..(2 * π), u (circleMap z₀ ρ θ) := by
    have h := hper.intervalIntegral_add_eq (-π) 0
    rwa [show -π + 2 * π = π by ring, zero_add] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi_le, hper_eq,
    Real.circleAverage_def, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

private lemma continuousOn_circleAverage_Icc {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hu : ContinuousOn u (closedBall z₀ r)) :
    ContinuousOn (fun ρ : ℝ ↦ Real.circleAverage u z₀ ρ) (Icc 0 r) := by
  have hmap : Continuous (fun q : ℝ × ℝ ↦ circleMap z₀ q.1 q.2) := by
    have hrew : (fun q : ℝ × ℝ ↦ circleMap z₀ q.1 q.2) =
        fun q ↦ z₀ + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * I) := by
      ext q; rw [← circleMap_zero, ← circleMap_sub_center z₀]; ring
    rw [hrew]; fun_prop
  have hF : ContinuousOn (fun q : ℝ × ℝ ↦ u (circleMap z₀ q.1 q.2))
      (Icc 0 r ×ˢ Icc 0 (2 * π)) := by
    refine hu.comp hmap.continuousOn ?_
    rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
    rw [mem_closedBall, dist_eq_norm]
    simp only [circleMap, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hρ.1, norm_exp_ofReal_mul_I, mul_one]
    exact hρ.2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hint_cont : ContinuousOn (fun ρ : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), u (circleMap z₀ ρ θ))
      (Icc 0 r) := fun ρ₀ hρ₀ ↦ by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hρ, hθ⟩).mono
        (by rw [uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hB (ρ, θ) ⟨hρ, Ioc_subset_Icc_self hθ⟩
    · refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact (hF.continuousWithinAt ⟨hρ₀, Ioc_subset_Icc_self hθ⟩).comp
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        fun ρ hρ ↦ ⟨hρ, Ioc_subset_Icc_self hθ⟩
  have hmul : ContinuousOn (fun ρ : ℝ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (circleMap z₀ ρ θ))
      (Icc 0 r) := continuousOn_const.mul hint_cont
  exact hmul.congr fun ρ _ ↦ by simp [Real.circleAverage_def, smul_eq_mul]

private lemma le_setAverage_of_circleAverage_le {u : ℂ → ℝ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (ball z₀ R)) (havg : ∀ r ∈ Ioo 0 R, u z₀ ≤ Real.circleAverage u z₀ r) :
    ∃ᶠ r in 𝓝[>] 0, u z₀ ≤ ⨍ y in ball z₀ r, u y := by
  refine (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hR)) fun r hr ↦ ?_).frequently
  have hr_sub : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (by linarith [hr.2])
  have hu_cb : ContinuousOn u (closedBall z₀ r) := hu.mono hr_sub
  have hi1 : IntegrableOn (fun ρ : ℝ ↦ (2 * π * ρ) * u z₀) (Ioo 0 r) :=
    (((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_Icc)
      |>.mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun ρ : ℝ ↦ (2 * π * ρ) * Real.circleAverage u z₀ ρ) (Ioo 0 r) := by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ (2 * π * ρ) * Real.circleAverage u z₀ ρ) (Icc 0 r) :=
      (continuous_const.mul continuous_id).continuousOn.mul
        (continuousOn_circleAverage_Icc hu_cb)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmono : volume.real (ball z₀ r) * u z₀ ≤ ∫ y in ball z₀ r, u y := by
    rw [← smul_eq_mul, ← setIntegral_const,
      integral_ball_eq_integral_Ioo_circleAverage hu_cb,
      integral_ball_eq_integral_Ioo_circleAverage
        (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ u z₀) (closedBall z₀ r))]
    simp_rw [Real.circleAverage_const]
    refine setIntegral_mono_on hi1 hi2 measurableSet_Ioo fun ρ hρ ↦ ?_
    have hcoeff : 0 ≤ 2 * π * ρ := mul_nonneg Real.two_pi_pos.le hρ.1.le
    exact mul_le_mul_of_nonneg_left (havg ρ ⟨hρ.1, hρ.2.trans (by linarith [hr.2])⟩) hcoeff
  have hvol : 0 < volume.real (ball z₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hr.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hvol]
  simpa only [mul_comm] using hmono

/-- **Circle sub-mean-value inequality**: if `u` is subharmonic on `U ⊆ ℂ` and
`closedBall c r ⊆ U` (`r ≥ 0`), then `u c ≤ Real.circleAverage u c r`. -/
theorem subharmonicOn_circleAverage_le {u : ℂ → ℝ} {U : Set ℂ}
    (hu : TauCeti.SubharmonicOn u U) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall c r ⊆ U) :
    u c ≤ Real.circleAverage u c r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.circleAverage_zero]
  obtain ⟨h, hh, hhc, hhs⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hu.continuousOn.mono (sphere_subset_closedBall.trans hball))
  have hle : u c ≤ h c :=
    (hu.mono (ball_subset_closedBall.trans hball)).le_of_le_sphere (hu.continuousOn.mono hball)
      hh hhc (fun x hx ↦ (hhs hx).ge) c (mem_closedBall_self hr)
  have hhcl : HarmonicContOnCl h (ball c |r|) := by
    rw [abs_of_pos hr_pos]; exact HarmonicContOnCl.mk_ball hh hhc
  have hcongr : Real.circleAverage h c r = Real.circleAverage u c r :=
    Real.circleAverage_congr_sphere fun x hx ↦ hhs (by simpa [abs_of_pos hr_pos] using hx)
  exact hle.trans (hhcl.circleAverage_eq.symm.trans hcongr).le

private lemma subharmonicOn_comp_differentiableOn_of_deriv_ne_zero {u : ℂ → ℝ} {U V : Set ℂ}
    (hU : IsOpen U) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hmaps : Set.MapsTo φ U V) (hu : TauCeti.SubharmonicOn u V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hderiv : deriv φ z₀ ≠ 0) :
    ∃ᶠ r in 𝓝[>] 0, (u ∘ φ) z₀ ≤ ⨍ y in ball z₀ r, (u ∘ φ) y := by
  have hsf := (hφ.analyticAt (hU.mem_nhds hz₀)).hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv
  let e := hsf.toOpenPartialHomeomorph φ
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp (hU.inter e.open_source) z₀
    ⟨hz₀, hsf.mem_toOpenPartialHomeomorph_source⟩
  have hr₀_U : ball z₀ r₀ ⊆ U := hr₀_sub.trans inter_subset_left
  have hr₀_src : ball z₀ r₀ ⊆ e.source := hr₀_sub.trans inter_subset_right
  have hinj : InjOn φ (ball z₀ r₀) := e.injOn.mono hr₀_src
  refine le_setAverage_of_circleAverage_le hr₀
    ((hu.continuousOn.comp hφ.continuousOn hmaps).mono hr₀_U) fun r hr ↦ ?_
  have hcb_sub : closedBall z₀ r ⊆ ball z₀ r₀ := closedBall_subset_ball hr.2
  have hb_sub : ball z₀ r ⊆ ball z₀ r₀ := ball_subset_ball hr.2.le
  let W : Set ℂ := φ '' ball z₀ r
  have hW_open : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hφ.mono (hb_sub.trans hr₀_U)) (hinj.mono hb_sub)
  have hK_comp : IsCompact (φ '' closedBall z₀ r) :=
    (isCompact_closedBall z₀ r).image_of_continuousOn (hφ.continuousOn.mono (hcb_sub.trans hr₀_U))
  have hclW_sub_K : closure W ⊆ φ '' closedBall z₀ r :=
    closure_minimal (image_mono ball_subset_closedBall) hK_comp.isClosed
  obtain ⟨h, hh, hhc, hhs⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    ((hu.continuousOn.comp hφ.continuousOn hmaps).mono
      (sphere_subset_closedBall.trans (hcb_sub.trans hr₀_U)))
  have he_left : ∀ z ∈ e.source, e.symm (φ z) = z := fun z hz ↦ by
    have h1 := e.left_inv hz
    simpa [e] using h1
  have hsymm_cont : ContinuousOn (h ∘ e.symm) (closure W) := by
    refine hhc.comp (e.continuousOn_symm.mono (hclW_sub_K.trans ?_)) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact e.map_source (hr₀_src (hcb_sub hz))
    · intro _ hw
      obtain ⟨z, hz, rfl⟩ := hclW_sub_K hw
      simpa [he_left z (hr₀_src (hcb_sub hz))] using hz
  have hsymm_harm : HarmonicOnNhd (h ∘ e.symm) W := by
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ (ball z₀ r)) W :=
      DifferentiableOn.invFunOn (hφ.mono (hb_sub.trans hr₀_U)) isOpen_ball (hinj.mono hb_sub)
    have hharm_inv := Complex.harmonicOnNhd_comp_differentiableOn hW_open hinv_diff
      (by rintro _ ⟨z, hz, rfl⟩; rwa [(hinj.mono hb_sub).leftInvOn_invFunOn hz]) hh
    intro w hw
    refine (harmonicAt_congr_nhds (eventually_of_mem (hW_open.mem_nhds hw) fun y hy ↦ ?_)).1
      (hharm_inv w hw)
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [Function.comp_apply]
    rw [(hinj.mono hb_sub).leftInvOn_invFunOn hz, he_left z (hr₀_src (hb_sub hz))]
  have hfr_le : ∀ w ∈ frontier W, u w ≤ (h ∘ e.symm) w := fun w hw ↦ by
    rw [hW_open.frontier_eq] at hw
    obtain ⟨z, hz_cb, rfl⟩ := hclW_sub_K hw.1
    have hz_sph : z ∈ sphere z₀ r := by
      rw [← closedBall_sdiff_ball]; exact ⟨hz_cb, fun hz_b ↦ hw.2 ⟨z, hz_b, rfl⟩⟩
    simp only [Function.comp_apply]
    rw [he_left z (hr₀_src (hcb_sub hz_cb))]
    exact (hhs hz_sph).ge
  have hW_sub_V : W ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (hr₀_U (hb_sub hz))
  have hclW_sub_V : closure W ⊆ V := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hclW_sub_K hw
    exact hmaps (hr₀_U (hcb_sub hz))
  have hle_W := (hu.mono hW_sub_V).le_of_le_frontier
    hW_open (hK_comp.isBounded.subset (subset_closure.trans hclW_sub_K))
    (hu.continuousOn.mono hclW_sub_V) hsymm_harm hsymm_cont hfr_le
  have hu_le_h : (u ∘ φ) z₀ ≤ h z₀ := by
    have h1 := hle_W (φ z₀) (subset_closure ⟨z₀, mem_ball_self hr.1, rfl⟩)
    simp only [Function.comp_apply] at h1 ⊢
    rwa [he_left z₀ (hr₀_src (mem_ball_self hr₀))] at h1
  have hhcl : HarmonicContOnCl h (ball z₀ |r|) := by
    rw [abs_of_pos hr.1]; exact HarmonicContOnCl.mk_ball hh hhc
  have hcongr : Real.circleAverage h z₀ r = Real.circleAverage (u ∘ φ) z₀ r :=
    Real.circleAverage_congr_sphere fun x hx ↦ hhs (by simpa [abs_of_pos hr.1] using hx)
  exact hu_le_h.trans (hhcl.circleAverage_eq.symm.trans hcongr).le

private lemma subharmonicOn_comp_differentiableOn_of_isolated_zero {u : ℂ → ℝ} {U V : Set ℂ}
    (hU : IsOpen U) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hmaps : Set.MapsTo φ U V) (hu : TauCeti.SubharmonicOn u V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hiso : ∀ᶠ z in 𝓝[≠] z₀, deriv φ z ≠ 0) :
    ∃ᶠ r in 𝓝[>] 0, (u ∘ φ) z₀ ≤ ⨍ y in ball z₀ r, (u ∘ φ) y := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨R₀, hR₀, hR₀_spec⟩ := hiso
  obtain ⟨R₁, hR₁, hR₁_U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let R : ℝ := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hR_U : ball z₀ R ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hR₁_U
  have hsub_punct : TauCeti.SubharmonicOn (u ∘ φ) (ball z₀ R \ {z₀}) :=
    ⟨(hu.continuousOn.comp hφ.continuousOn hmaps).mono (sdiff_subset.trans hR_U), fun z hz ↦
      subharmonicOn_comp_differentiableOn_of_deriv_ne_zero hU hφ hmaps hu (hR_U hz.1)
        (hR₀_spec (lt_of_lt_of_le (mem_ball.mp hz.1) (min_le_left _ _)) hz.2)⟩
  refine le_setAverage_of_circleAverage_le hR
    ((hu.continuousOn.comp hφ.continuousOn hmaps).mono hR_U) fun r hr ↦ ?_
  have hcb_sub : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball hr.2
  have huc_cb : ContinuousOn (u ∘ φ) (closedBall z₀ r) :=
    (hu.continuousOn.comp hφ.continuousOn hmaps).mono (hcb_sub.trans hR_U)
  obtain ⟨h, hh, hhc, hhs⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (huc_cb.mono sphere_subset_closedBall)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn (huc_cb.sub hhc)
  have hpt : ∀ z ∈ ball z₀ r \ {z₀}, (u ∘ φ) z ≤ h z := fun z hz ↦ by
    have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    have hδ_le : ∀ δ : ℝ, 0 < δ → (u ∘ φ) z ≤ h z - δ * Real.log (‖z - z₀‖ / r) := fun δ hδ ↦ by
      let ε : ℝ := min (‖z - z₀‖ / 2) (min (r / 2) (r * Real.exp (-M / δ)))
      have hε_pos : 0 < ε :=
        lt_min (half_pos hz_pos) (lt_min (half_pos hr.1) (mul_pos hr.1 (Real.exp_pos _)))
      have hε_lt_z : ε < ‖z - z₀‖ := (min_le_left _ _).trans_lt (half_lt_self hz_pos)
      have hε_exp : ε ≤ r * Real.exp (-M / δ) := (min_le_right _ _).trans (min_le_right _ _)
      let A : Set ℂ := ball z₀ r \ closedBall z₀ ε
      have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
      have hA_sub_punct : A ⊆ ball z₀ R \ {z₀} := fun w hw ↦
        ⟨ball_subset_ball hr.2.le hw.1, fun h ↦ hw.2 (h ▸ mem_closedBall_self hε_pos.le)⟩
      have hclA_sub_cb : closure A ⊆ closedBall z₀ r :=
        closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
      have hclA_disj : closure A ⊆ (ball z₀ ε)ᶜ :=
        closure_minimal (fun w hw hwb ↦ hw.2 (ball_subset_closedBall hwb))
          isOpen_ball.isClosed_compl
      let H : ℂ → ℝ := fun w ↦ h w - δ * Real.log (‖w - z₀‖ / r)
      have hlog_harm : HarmonicOnNhd (fun w ↦ Real.log (‖w - z₀‖ / r)) (closure A) := fun w hw ↦ by
        have hw_ne : w ≠ z₀ := fun h ↦ hclA_disj hw (h ▸ mem_ball_self hε_pos)
        have h1 := (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hw_ne)
        exact (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ne.mem_nhds hw_ne) fun y
          (hy : y ≠ z₀) ↦ Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
            hr.1.ne')).mpr (h1.sub (harmonicAt_const _))
      have hfr_le : ∀ w ∈ frontier A, (u ∘ φ) w ≤ H w := fun w hw ↦ by
        rw [hA_open.frontier_eq] at hw
        have hw_cb : w ∈ closedBall z₀ r := hclA_sub_cb hw.1
        by_cases hwb : w ∈ ball z₀ r
        · have hw_sphε : w ∈ sphere z₀ ε := by
            rw [← closedBall_sdiff_ball]
            exact ⟨by by_contra hnot; exact hw.2 ⟨hwb, hnot⟩, hclA_disj hw.1⟩
          have hnorm_w : ‖w - z₀‖ = ε := by simpa [mem_sphere, dist_eq_norm] using hw_sphε
          have hlog_le : Real.log (ε / r) ≤ -M / δ := by
            rw [← Real.log_exp (-M / δ)]
            exact Real.log_le_log (div_pos hε_pos hr.1) ((div_le_iff₀ hr.1).mpr (by linarith))
          have hmul_ge : M ≤ -δ * Real.log (ε / r) := by
            have := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr hδ.le)
            rwa [neg_mul, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hδ.ne'] at this
          have hdiff_le : u (φ w) - h w ≤ M :=
            (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM w hw_cb)
          change u (φ w) ≤ h w - δ * Real.log (‖w - z₀‖ / r)
          rw [hnorm_w]
          linarith [show -δ * Real.log (ε / r) = -(δ * Real.log (ε / r)) by ring]
        · have hw_sphr : w ∈ sphere z₀ r := by rw [← closedBall_sdiff_ball]; exact ⟨hw_cb, hwb⟩
          have hnorm_w : ‖w - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw_sphr
          dsimp [H]; rw [hnorm_w, div_self hr.1.ne', Real.log_one, mul_zero, sub_zero]
          exact (hhs hw_sphr).ge
      have hz_A : z ∈ A := ⟨hz.1, by simpa [mem_closedBall, dist_eq_norm] using hε_lt_z.not_ge⟩
      exact (hsub_punct.mono hA_sub_punct).le_of_le_frontier hA_open
        (isBounded_ball.subset sdiff_subset) (huc_cb.mono hclA_sub_cb)
        ((hh.mono sdiff_subset).sub ((hlog_harm.mono subset_closure).const_smul (c := δ)))
        ((hhc.mono hclA_sub_cb).sub (continuousOn_const.mul hlog_harm.continuousOn))
        hfr_le z (subset_closure hz_A)
    have htend : Tendsto (fun δ : ℝ ↦ h z - δ * Real.log (‖z - z₀‖ / r)) (𝓝[>] 0) (𝓝 (h z)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ δ * Real.log (‖z - z₀‖ / r)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_mul] using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (Real.log (‖z - z₀‖ / r))
      simpa using tendsto_const_nhds.sub h0
    exact ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun δ (hδ : δ ∈ Ioi 0) ↦ hδ_le δ hδ)
  have hz₀_cl : z₀ ∈ closure (ball z₀ r \ {z₀}) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let ρ : ℝ := min (r / 2) (δ / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hr.1) (half_pos hδ)
    refine ⟨z₀ + (ρ : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hρ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr.1)
    · simp [hρ_pos.ne']
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_of_nonneg hρ_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hu_le_h : (u ∘ φ) z₀ ≤ h z₀ := le_on_closure hpt
    (huc_cb.mono (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall))
    (hhc.mono (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall))
    hz₀_cl
  have hhcl : HarmonicContOnCl h (ball z₀ |r|) := by
    rw [abs_of_pos hr.1]; exact HarmonicContOnCl.mk_ball hh hhc
  have hcongr : Real.circleAverage h z₀ r = Real.circleAverage (u ∘ φ) z₀ r :=
    Real.circleAverage_congr_sphere fun x hx ↦ hhs (by simpa [abs_of_pos hr.1] using hx)
  exact hu_le_h.trans (hhcl.circleAverage_eq.symm.trans hcongr).le

/-- **Conformal invariance of subharmonicity**: if `φ : ℂ → ℂ` is holomorphic on an open set `U`
and maps `U` into `V`, and `u` is subharmonic on `V`, then `u ∘ φ` is subharmonic on `U`. -/
theorem subharmonicOn_comp_differentiableOn {u : ℂ → ℝ} {U V : Set ℂ} (hU : IsOpen U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hmaps : Set.MapsTo φ U V) (hu : TauCeti.SubharmonicOn u V) :
    TauCeti.SubharmonicOn (u ∘ φ) U := by
  refine ⟨hu.continuousOn.comp hφ.continuousOn hmaps, fun z₀ hz₀ ↦ ?_⟩
  by_cases hderiv : deriv φ z₀ = 0
  · rcases (hφ.analyticAt (hU.mem_nhds hz₀)).deriv.eventually_eq_zero_or_eventually_ne_zero with
      hzero | hiso
    · rw [Metric.eventually_nhds_iff] at hzero
      obtain ⟨R₀, hR₀, hR₀_spec⟩ := hzero
      obtain ⟨R₁, hR₁, hR₁_U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      let R : ℝ := min R₀ R₁
      have hR : 0 < R := lt_min hR₀ hR₁
      have hconst : ∀ z ∈ ball z₀ R, φ z = φ z₀ := fun z hz ↦
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
          (hφ.mono ((ball_subset_ball (min_le_right _ _)).trans hR₁_U))
          (fun w hw ↦ hR₀_spec (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _)))
          hz (mem_ball_self hR)
      refine (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦ ?_).frequently
      have havg_eq : ⨍ y in ball z₀ r, (u ∘ φ) y = u (φ z₀) := by
        have hcongr : ⨍ y in ball z₀ r, (u ∘ φ) y = ⨍ _ in ball z₀ r, u (φ z₀) :=
          setAverage_congr_fun measurableSet_ball
            (ae_of_all _ fun y hy ↦ congrArg u (hconst y (ball_subset_ball hr.2.le hy)))
        rw [hcongr, setAverage_const (Metric.measure_ball_pos volume z₀ hr.1).ne'
          measure_ball_lt_top.ne]
      exact havg_eq.ge
    · exact subharmonicOn_comp_differentiableOn_of_isolated_zero hU hφ hmaps hu hz₀ hiso
  · exact subharmonicOn_comp_differentiableOn_of_deriv_ne_zero hU hφ hmaps hu hz₀ hderiv

/-- **Subharmonicity of $\max(\log |f|, 0)$**: for any holomorphic function `f` on an open set
`U ⊆ ℂ`, `z ↦ max (Real.log ‖f z‖) 0` is subharmonic on `U`. -/
theorem subharmonicOn_max_log_norm_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    TauCeti.SubharmonicOn (fun z ↦ max (Real.log ‖f z‖) 0) U := by
  refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun z₀ hz₀ ↦ ?_
  by_cases hlt : ‖f z₀‖ < 1
  · let V : Set ℂ := U ∩ {z : ℂ | ‖f z‖ < 1}
    have hV_open : IsOpen V := hf.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio
    refine ⟨V, hV_open, ⟨hz₀, hlt⟩,
      (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.congr (hU.inter hV_open) fun z hz ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg (f z)) with h0 | hpos
    · simp [← h0]
    · exact max_eq_right (Real.log_neg hpos hz.2.2).le
  · push Not at hlt
    have hfz₀ : f z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hlt)
    let V : Set ℂ := U ∩ {z : ℂ | f z ≠ 0}
    have hV_open : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU isOpen_ne
    refine ⟨V, hV_open, ⟨hz₀, hfz₀⟩, ?_⟩
    have hharm : HarmonicOnNhd (fun z ↦ Real.log ‖f z‖) (U ∩ V) := fun z hz ↦
      (hf.analyticAt (hU.mem_nhds hz.1)).harmonicAt_log_norm hz.2.2
    exact hharm.subharmonicOn.sup (harmonicOnNhd_const (0 : ℝ)).subharmonicOn (hU.inter hV_open)

private lemma exists_differentiableOn_exp_eq_of_ball_center {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball z₀ r)) (hf_ne : ∀ z ∈ ball z₀ r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball z₀ r) ∧ ∀ z ∈ ball z₀ r, Complex.exp (L z) = f z := by
  obtain ⟨L₀, hL₀⟩ := ((hf.deriv isOpen_ball).div hf hf_ne).isExactOn_ball
  have hQ_deriv : ∀ z ∈ ball z₀ r, HasDerivAt (fun w ↦ f w * Complex.exp (-L₀ w)) 0 z :=
    fun z hz ↦ by
      have hdf := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      refine (hdf.mul (hL₀ z hz).neg.cexp).congr_deriv ?_
      have hfz : f z ≠ 0 := hf_ne z hz
      simp only [Pi.neg_apply, Pi.div_apply]
      field_simp [hfz]
      ring
  have hQ_const : ∀ z ∈ ball z₀ r, f z * Complex.exp (-L₀ z) = f z₀ * Complex.exp (-L₀ z₀) :=
    fun z hz ↦ isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun w hw ↦ (hQ_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hQ_deriv w hw).deriv) hz (mem_ball_self hr)
  refine ⟨fun z ↦ L₀ z - L₀ z₀ + Complex.log (f z₀), fun z hz ↦
    (((hL₀ z hz).sub_const (L₀ z₀)).add_const
      (Complex.log (f z₀))).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have h1 := hQ_const z hz
  have hfz₀ : f z₀ ≠ 0 := hf_ne z₀ (mem_ball_self hr)
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log hfz₀]
  have h2 : f z = f z₀ * Complex.exp (-L₀ z₀) * Complex.exp (L₀ z) := by
    calc f z = f z * Complex.exp (-L₀ z) * Complex.exp (L₀ z) := by
          rw [mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
      _ = f z₀ * Complex.exp (-L₀ z₀) * Complex.exp (L₀ z) := by rw [h1]
  rw [h2, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero (L₀ z₀)]

private lemma circleAverage_norm_sq_le_of_differentiableOn {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hg : DifferentiableOn ℂ g (closedBall z₀ r)) :
    ‖g z₀‖ ^ 2 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) z₀ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.circleAverage_zero]
  have hg_cl : DiffContOnCl ℂ g (ball z₀ |r|) := by
    rw [abs_of_pos hr_pos]
    exact ⟨hg.mono ball_subset_closedBall, hg.continuousOn.mono closure_ball_subset_closedBall⟩
  have hnorm_le : ‖g z₀‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖ := by
    rw [← hg_cl.circleAverage, Real.circleAverage_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
      (inv_nonneg.mpr Real.two_pi_pos.le)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hcont : Continuous (fun θ : ℝ ↦ ‖g (circleMap z₀ r θ)‖) := by
    refine Continuous.norm (hg.continuousOn.comp_continuous (continuous_circleMap z₀ r) fun θ ↦ ?_)
    rw [mem_closedBall, dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hhc
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (memLp_const 1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ)
    (MemLp.of_bound hcont.aestronglyMeasurable B
      ((ae_restrict_iff' measurableSet_Ioc).2
        (ae_of_all _ fun θ hθ ↦ hB θ (Ioc_subset_Icc_self hθ))))
  have h1_int : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = (2 * π) ^ (1 / (2 : ℝ)) := by
    simp [μ, Real.two_pi_pos.le]
  have hle' : ∫ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ∂μ ≤
      (2 * π) ^ (1 / (2 : ℝ)) * (∫ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa only [one_mul, h1_int] using hholder
  have hsq : (∫ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ∂μ) ^ 2 ≤
      (2 * π) * ∫ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ^ 2 ∂μ := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hle' 2
    rw [mul_pow, ← Real.rpow_natCast ((2 * π) ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul Real.two_pi_pos.le,
      ← Real.rpow_natCast ((∫ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at h1
    norm_num at h1
    simpa only [Real.rpow_two] using h1
  have hholder2 : (∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖) ^ 2 ≤
      (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖ ^ 2 := by
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le, μ] using hsq
  have hsq1 : ‖g z₀‖ ^ 2 ≤ ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖) ^ 2 ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖ ^ 2 := by
    rw [mul_pow, sq]
    calc (2 * π)⁻¹ * (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖) ^ 2
        ≤ (2 * π)⁻¹ * (2 * π)⁻¹ *
            ((2 * π) * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hholder2 (by positivity)
      _ = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ r θ)‖ ^ 2 := by
          field_simp [Real.two_pi_pos.ne']
  rw [Real.circleAverage_def, smul_eq_mul]
  exact hsq1.trans hsq2

/-- **Subharmonicity of $|f|^p$**: for any holomorphic function `f` on an open set `U ⊆ ℂ` and
`p > 0`, `z ↦ ‖f z‖ ^ p` is subharmonic on `U`. -/
theorem subharmonicOn_norm_rpow {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {p : ℝ} (hp : 0 < p) :
    TauCeti.SubharmonicOn (fun z ↦ ‖f z‖ ^ p) U := by
  refine ⟨hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le, fun z₀ hz₀ ↦ ?_⟩
  by_cases hfz₀ : f z₀ = 0
  · obtain ⟨R, hR, _⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    refine (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r _ ↦ ?_).frequently
    rw [hfz₀, norm_zero, Real.zero_rpow hp.ne', setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  · have hmem_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z ≠ 0 :=
      (eventually_mem_set.mpr (hU.mem_nhds hz₀)).and
        ((hf.continuousOn.continuousAt (hU.mem_nhds hz₀)).eventually (isOpen_ne.mem_nhds hfz₀))
    obtain ⟨R, hR, hR_spec⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
    have hR_U : ball z₀ R ⊆ U := fun z hz ↦ (hR_spec (mem_ball.mp hz)).1
    obtain ⟨L, hL_diff, hL_exp⟩ := exists_differentiableOn_exp_eq_of_ball_center
      hR (hf.mono hR_U) fun z hz ↦ (hR_spec (mem_ball.mp hz)).2
    let g : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
    have hg_sq : ∀ z ∈ ball z₀ R, ‖g z‖ ^ 2 = ‖f z‖ ^ p := fun z hz ↦ by
      have hre : (((p / 2 : ℝ) : ℂ) * L z).re = (p / 2) * (L z).re := by simp
      have hnorm_f : ‖f z‖ = Real.exp (L z).re := by rw [← hL_exp z hz, Complex.norm_exp]
      rw [Complex.norm_exp, hre, hnorm_f, ← Real.exp_natCast_mul, ← Real.exp_mul]
      congr 1; ring
    refine le_setAverage_of_circleAverage_le hR
      ((hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mono hR_U) fun r hr ↦ ?_
    have hcb : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball hr.2
    have havg_sq : ‖g z₀‖ ^ 2 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) z₀ r :=
      circleAverage_norm_sq_le_of_differentiableOn hr.1.le
        ((hL_diff.const_mul ((p / 2 : ℝ) : ℂ)).cexp.mono hcb)
    have hcongr : Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) z₀ r =
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) z₀ r :=
      Real.circleAverage_congr_sphere fun z hz ↦
        hg_sq z (hcb (sphere_subset_closedBall (by simpa [abs_of_pos hr.1] using hz)))
    rw [hg_sq z₀ (mem_ball_self hR), hcongr] at havg_sq
    exact havg_sq

end Complex
