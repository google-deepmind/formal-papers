/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.InteriorBounds
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convexity and Monotonicity of Tube Hardy Horizontal Slice Integrals

This module establishes the subharmonic convexity and octant monotonicity of horizontal $L^p$
slice integrals for `Complex.TubeHardy p B` ($0 < p < \infty$):

1. `Complex.TubeHardy.convexOn_tubeSliceIntegral`: on any open convex base
   $B \subseteq \mathbb{R}^n$, the slice integral $\varphi(y) = \int_{\mathbb{R}^n} |F(x+iy)|^p\,dx$
   is convex on $B$.
2. `Complex.TubeHardy.tubeSliceIntegral_mono_firstOctant` and
   `Complex.TubeHardy.tubeSliceIntegral_mono_octantCone`: boundedness on an octant cone implies
   coordinatewise monotonicity toward the boundary (`φ y₁ ≤ φ y₂` when `σᵢ y₂ᵢ ≤ σᵢ y₁ᵢ`).

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

namespace TubeHardy

section ConvexityAndMonotonicity

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

private lemma subharmonic_segment_mean_le {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (f : TubeHardy p B) {y₁ y₂ : Fin n → ℝ} (hy₁ : y₁ ∈ B)
    (hy₂ : y₂ ∈ B) :
    ∃ tMax ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tubeSliceIntegral p f ((1 - t) • y₁ + t • y₂) -
          ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂) ≤
        tubeSliceIntegral p f ((1 - tMax) • y₁ + tMax • y₂) -
          ((1 - tMax) * tubeSliceIntegral p f y₁ + tMax * tubeSliceIntegral p f y₂) := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • y₁ + t • y₂
  let ψ : ℝ → ℝ := fun t ↦ tubeSliceIntegral p f (γ t)
  let Δ : ℝ → ℝ := fun t ↦ ψ t - ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
    hB_conv hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_tubeSliceIntegral hB_open f).comp hγ_cont.continuousOn hγ_mem
  have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1) :=
    hψ_cont.sub (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  obtain ⟨tMax, htMax_mem, htMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hΔ_cont
  exact ⟨tMax, htMax_mem, fun t ht ↦ htMax ht⟩

private lemma eq_zero_of_intervalIntegral_eq_zero_of_nonneg_of_continuousOn
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_nn : ∀ θ ∈ Set.Icc a b, 0 ≤ g θ) (hint : ∫ θ in a..b, g θ = 0) :
    ∀ θ ∈ Set.Icc a b, g θ = 0 := by
  intro θ₀ hθ₀
  by_contra hne
  have hpos : 0 < g θ₀ := lt_of_le_of_ne (hg_nn θ₀ hθ₀) (Ne.symm hne)
  have hnhds : g ⁻¹' Set.Ioi (g θ₀ / 2) ∈ 𝓝[Set.Icc a b] θ₀ :=
    (hg_cont θ₀ hθ₀).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε_pos, hε⟩ := hnhds
  let c : ℝ := max a (θ₀ - ε / 2)
  let d : ℝ := min b (θ₀ + ε / 2)
  have hcd_lt : c < d := by
    dsimp [c, d]
    refine max_lt (lt_min hab (by linarith [hθ₀.1])) (lt_min (by linarith [hθ₀.2]) (by linarith))
  have hsub_ab : Set.Icc c d ⊆ Set.Icc a b := fun θ hθ ↦
    ⟨(le_max_left _ _).trans hθ.1, hθ.2.trans (min_le_left _ _)⟩
  have hsub_ball : ∀ θ ∈ Set.Icc c d, θ ∈ Metric.ball θ₀ ε ∩ Set.Icc a b := fun θ hθ ↦ by
    refine ⟨?_, hsub_ab hθ⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have hc1 : θ₀ - ε / 2 ≤ θ := (le_max_right _ _).trans hθ.1
    have hd1 : θ ≤ θ₀ + ε / 2 := hθ.2.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hg_low : ∀ θ ∈ Set.Icc c d, g θ₀ / 2 ≤ g θ := fun θ hθ ↦ le_of_lt (hε (hsub_ball θ hθ))
  have hg_int_ab : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hc_mem : c ∈ Set.uIcc a b :=
    Set.Icc_subset_uIcc ⟨le_max_left _ _, max_le hab.le (by linarith [hθ₀.2])⟩
  have hd_mem : d ∈ Set.uIcc a b :=
    Set.Icc_subset_uIcc ⟨le_min hab.le (by linarith [hθ₀.1]), min_le_left _ _⟩
  have hg_int_ac : IntervalIntegrable g volume a c :=
    hg_int_ab.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hc_mem)
  have hg_int_cd : IntervalIntegrable g volume c d :=
    hg_int_ab.mono_set (uIcc_subset_uIcc hc_mem hd_mem)
  have hg_int_db : IntervalIntegrable g volume d b :=
    hg_int_ab.mono_set (uIcc_subset_uIcc hd_mem Set.right_mem_uIcc)
  have hac_nn : 0 ≤ ∫ θ in a..c, g θ :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun θ hθ ↦
      hg_nn θ ⟨hθ.1, hθ.2.trans (max_le hab.le (by linarith [hθ₀.2]))⟩
  have hdb_nn : 0 ≤ ∫ θ in d..b, g θ :=
    intervalIntegral.integral_nonneg (min_le_left _ _) fun θ hθ ↦
      hg_nn θ ⟨(le_min hab.le (by linarith [hθ₀.1])).trans hθ.1, hθ.2⟩
  have hcd_pos : 0 < ∫ θ in c..d, g θ := by
    have hconst : ∫ _θ in c..d, (g θ₀ / 2) = (d - c) * (g θ₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hle : ∫ _θ in c..d, (g θ₀ / 2) ≤ ∫ θ in c..d, g θ :=
      intervalIntegral.integral_mono_on hcd_lt.le intervalIntegrable_const hg_int_cd hg_low
    rw [hconst] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd_lt) (half_pos hpos)) hle
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hg_int_ac hg_int_cd).symm
  have hsplit2 :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int_ac.trans hg_int_cd) hg_int_db).symm
  linarith

private lemma tubeSliceIntegral_circleAverage_sub_le {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (f : TubeHardy p B) {y₁ y₂ : Fin n → ℝ} (hy₁ : y₁ ∈ B)
    (hy₂ : y₂ ∈ B) {t : ℝ} (ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1)
    {M : ℝ} (hMax : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      tubeSliceIntegral p f ((1 - s) • y₁ + s • y₂) -
        ((1 - s) * tubeSliceIntegral p f y₁ + s * tubeSliceIntegral p f y₂) ≤ M)
    (ht_eq : tubeSliceIntegral p f ((1 - t) • y₁ + t • y₂) -
      ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂) = M) :
    ∃ δ > 0, δ < t ∧ δ < 1 - t ∧ ∀ s ∈ Set.Icc (t - δ) (t + δ),
      tubeSliceIntegral p f ((1 - s) • y₁ + s • y₂) -
        ((1 - s) * tubeSliceIntegral p f y₁ + s * tubeSliceIntegral p f y₂) = M := by
  have hp : 0 < p := Fact.out
  let γ : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • y₁ + s • y₂
  let ψ : ℝ → ℝ := fun s ↦ tubeSliceIntegral p f (γ s)
  let Δ : ℝ → ℝ := fun s ↦ ψ s - ((1 - s) * tubeSliceIntegral p f y₁ + s * tubeSliceIntegral p f y₂)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ B := fun s hs ↦
    hB_conv hy₁ hy₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_tubeSliceIntegral hB_open f).comp hγ_cont.continuousOn hγ_mem
  have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1) :=
    hψ_cont.sub (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  have hK_pos : 0 < ‖y₂ - y₁‖ + 1 := by positivity
  obtain ⟨rB, hrB_pos, hrB⟩ := Metric.isOpen_iff.mp hB_open (γ t)
    (hγ_mem t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
  set δ₀ : ℝ := min (min t (1 - t)) (rB / (2 * (‖y₂ - y₁‖ + 1)))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (lt_min ht_ioo.1 (sub_pos.mpr ht_ioo.2)) ?_
    exact div_pos hrB_pos (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt_t : δ < t := lt_of_lt_of_le (half_lt_self hδ₀_pos)
    ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt_1t : δ < 1 - t := lt_of_lt_of_le (half_lt_self hδ₀_pos)
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_rB : 2 * δ * (‖y₂ - y₁‖ + 1) ≤ rB := by
    have h1 : δ₀ ≤ rB / (2 * (‖y₂ - y₁‖ + 1)) := min_le_right _ _
    have h2 : δ₀ * (‖y₂ - y₁‖ + 1) ≤ rB / 2 := by
      calc
        δ₀ * (‖y₂ - y₁‖ + 1) ≤ (rB / (2 * (‖y₂ - y₁‖ + 1))) * (‖y₂ - y₁‖ + 1) :=
          mul_le_mul_of_nonneg_right h1 hK_pos.le
        _ = rB / 2 := by field_simp [hK_pos.ne']
    dsimp only [δ]; linarith
  have hdisk_sub : ∀ x : Fin n → ℝ, ∀ w ∈ Metric.ball (t : ℂ) (2 * δ),
      (fun i : Fin n ↦ (x i : ℂ) + ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I) ∈
        imagTubeDomain B := fun x w hw ↦ by
    rw [mem_imagTubeDomain_iff]
    refine hrB ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hrB_pos]
    intro i
    have him : ((x i : ℂ) + ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I).im =
        (1 - w.re) * y₁ i + w.re * y₂ i := by
      have h1 : ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)).re = (1 - w.re) * y₁ i + w.re * y₂ i := by
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add]
      exact h1
    have hdiff_y : |y₂ i - y₁ i| ≤ ‖y₂ - y₁‖ := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (y₂ - y₁) i
    have hw_re : |w.re - t| < 2 * δ := by
      have h1 := Complex.abs_re_le_norm (w - (t : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact h1.trans_lt hw
    rw [Real.dist_eq, him]
    have hγi : γ t i = (1 - t) * y₁ i + t * y₂ i := by
      simp [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hγi]
    have hcalc : (1 - w.re) * y₁ i + w.re * y₂ i - ((1 - t) * y₁ i + t * y₂ i) =
        (w.re - t) * (y₂ i - y₁ i) := by ring
    rw [hcalc, abs_mul]
    calc
      |w.re - t| * |y₂ i - y₁ i| < (2 * δ) * (‖y₂ - y₁‖ + 1) := by
        refine mul_lt_mul' hw_re.le (by linarith) (abs_nonneg _) (by positivity)
      _ ≤ rB := hδ_rB
  have hsub_pt : ∀ x : Fin n → ℝ,
      ‖f (tubePoint x (γ t))‖ ^ p ≤
        Real.circleAverage (fun w : ℂ ↦ ‖f (fun i ↦ (x i : ℂ) +
          ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I)‖ ^ p) (t : ℂ) δ := by
    intro x
    let g : ℂ → ℂ := fun w ↦
      f (fun i : Fin n ↦ (x i : ℂ) + ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (t : ℂ) (2 * δ)) := by
      refine f.differentiableOn.comp ?_ (hdisk_sub x)
      refine differentiableOn_pi.mpr fun i ↦ ?_
      refine (differentiableOn_const _).add ?_
      exact (((differentiableOn_const 1).sub differentiableOn_id).mul (differentiableOn_const _)
        |>.add (differentiableOn_id.mul (differentiableOn_const _))).mul (differentiableOn_const _)
    have hval : g (t : ℂ) = f (tubePoint x (γ t)) := by
      dsimp only [g]
      exact congrArg f (funext fun i ↦ by
        simp only [tubePoint_apply, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast; ring)
    rw [← hval]
    exact norm_rpow_le_circleAverage_of_ball hδ_pos hp (by linarith) hg_diff
  let Φ : (Fin n → ℝ) → ℝ → ℝ := fun x θ ↦
    ‖f (fun i : Fin n ↦ (x i : ℂ) +
      ((1 - circleMap (t : ℂ) δ θ) * (y₁ i : ℂ) +
        circleMap (t : ℂ) δ θ * (y₂ i : ℂ)) * Complex.I)‖ ^ p
  have hΦ_nonneg : ∀ x θ, 0 ≤ Φ x θ := fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have hmap : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ fun i : Fin n ↦
        (q.1 i : ℂ) + ((1 - circleMap (t : ℂ) δ q.2) * (y₁ i : ℂ) +
          circleMap (t : ℂ) δ q.2 * (y₂ i : ℂ)) * Complex.I) := by
      refine continuous_pi fun i ↦ ?_
      have hc1 : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ (q.1 i : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
      have hc2 : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ circleMap (t : ℂ) δ q.2) :=
        (continuous_circleMap (t : ℂ) δ).comp continuous_snd
      exact hc1.add ((((continuous_const.sub hc2).mul continuous_const).add
        (hc2.mul continuous_const)).mul continuous_const)
    have hmem_map : ∀ q : (Fin n → ℝ) × ℝ, (fun i : Fin n ↦
        (q.1 i : ℂ) + ((1 - circleMap (t : ℂ) δ q.2) * (y₁ i : ℂ) +
          circleMap (t : ℂ) δ q.2 * (y₂ i : ℂ)) * Complex.I) ∈ imagTubeDomain B := fun q ↦
      hdisk_sub q.1 _ (Metric.closedBall_subset_ball (by linarith)
        (circleMap_mem_closedBall (t : ℂ) hδ_pos.le q.2))
    exact ((f.continuousOn.comp_continuous hmap hmem_map).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hΦ_int_x : ∀ θ : ℝ, Integrable (fun x : Fin n → ℝ ↦ Φ x θ) := fun θ ↦ by
    let w := circleMap (t : ℂ) δ θ
    let xshift : Fin n → ℝ := fun i ↦ (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I).re
    let yslice : Fin n → ℝ := fun i ↦ (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I).im
    have hyslice : yslice ∈ B := by
      have hw : w ∈ Metric.ball (t : ℂ) (2 * δ) :=
        Metric.closedBall_subset_ball (by linarith) (circleMap_mem_closedBall (t : ℂ) hδ_pos.le θ)
      simpa [yslice] using hdisk_sub 0 w hw
    have heq_sl : ∀ x : Fin n → ℝ, Φ x θ = ‖tubeSlice f yslice (x + xshift)‖ ^ p := fun x ↦ by
      dsimp only [Φ, xshift, yslice]
      rw [tubeSlice_apply]
      refine congrArg (fun z : Fin n → ℂ ↦ ‖f z‖ ^ p) (funext fun i ↦ ?_)
      have hcm := Complex.re_add_im (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I)
      simp only [tubePoint_apply, Pi.add_apply, Complex.ofReal_add]
      rw [add_assoc, hcm]
    simp_rw [heq_sl]
    have hint0 := integrable_tubeSlice_norm_rpow hp f.continuousOn hyslice
      ((tubeHardyLIntegral_le_tubeHardyNormPow f hyslice).trans_lt f.tubeHardyNormPow_lt_top)
    exact hint0.comp_add_right xshift
  have hΦ_int_x_eq : ∀ θ : ℝ,
      ∫ x : Fin n → ℝ, Φ x θ = ψ (t + δ * Real.cos θ) := fun θ ↦ by
    let w := circleMap (t : ℂ) δ θ
    let xshift : Fin n → ℝ := fun i ↦ (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I).re
    let yslice : Fin n → ℝ := fun i ↦ (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I).im
    have heq_sl : ∀ x : Fin n → ℝ, Φ x θ = ‖tubeSlice f yslice (x + xshift)‖ ^ p := fun x ↦ by
      dsimp only [Φ, xshift, yslice]
      rw [tubeSlice_apply]
      refine congrArg (fun z : Fin n → ℂ ↦ ‖f z‖ ^ p) (funext fun i ↦ ?_)
      have hcm := Complex.re_add_im (((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I)
      simp only [tubePoint_apply, Pi.add_apply, Complex.ofReal_add]
      rw [add_assoc, hcm]
    have hys_eq : yslice = γ (t + δ * Real.cos θ) := by
      ext i
      dsimp only [yslice, w, γ]
      have hw_re : (circleMap (t : ℂ) δ θ).re = t + δ * Real.cos θ := by
        rw [circleMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      have him : (((1 - circleMap (t : ℂ) δ θ) * (y₁ i : ℂ) +
          circleMap (t : ℂ) δ θ * (y₂ i : ℂ)) * Complex.I).im =
          (1 - (circleMap (t : ℂ) δ θ).re) * y₁ i + (circleMap (t : ℂ) δ θ).re * y₂ i := by
        have h1 : ((1 - circleMap (t : ℂ) δ θ) * (y₁ i : ℂ) +
            circleMap (t : ℂ) δ θ * (y₂ i : ℂ)).re =
            (1 - (circleMap (t : ℂ) δ θ).re) * y₁ i + (circleMap (t : ℂ) δ θ).re * y₂ i := by
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        exact h1
      rw [him, hw_re]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [heq_sl]
    rw [integral_add_right_eq_self (fun x ↦ ‖tubeSlice f yslice x‖ ^ p) xshift, hys_eq]
    rfl
  have hΦ_int_prod : Integrable (Function.uncurry Φ)
      (volume.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    refine (integrable_prod_iff hΦ_cont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Eventually.of_forall fun x ↦ ?_
      exact (hΦ_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
    · have hnorm_eq : (fun x : Fin n → ℝ ↦ ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖Φ x θ‖) =
          fun x ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, Φ x θ := by
        ext x
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
          Real.norm_of_nonneg (hΦ_nonneg x θ)
      change Integrable (fun x : Fin n → ℝ ↦ ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖Φ x θ‖) volume
      rw [hnorm_eq]
      have hint_θ : Integrable (fun θ : ℝ ↦ ∫ x : Fin n → ℝ, Φ x θ)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        have hcont_ψ : ContinuousOn (fun θ : ℝ ↦ ψ (t + δ * Real.cos θ))
            (Set.Icc 0 (2 * Real.pi)) :=
          hψ_cont.comp
            (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
            fun θ _ ↦ by
              have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
              have hc2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
              constructor <;> nlinarith [hδ_lt_t, hδ_lt_1t, hδ_pos]
        have heq_f : Set.EqOn (fun θ ↦ ∫ x : Fin n → ℝ, Φ x θ)
            (fun θ ↦ ψ (t + δ * Real.cos θ)) (Set.Ioc 0 (2 * Real.pi)) := fun θ _ ↦
          hΦ_int_x_eq θ
        exact (hcont_ψ.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).congr_fun heq_f.symm measurableSet_Ioc
      have hswap_meas : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ ENNReal.ofReal (Φ q.1 q.2)) :=
        hΦ_cont.measurable.ennreal_ofReal
      have hfin : (∫⁻ x : Fin n → ℝ, ‖∫ θ in (0 : ℝ)..2 * Real.pi, Φ x θ‖ₑ) < ⊤ := by
        have hle1 : (∫⁻ x : Fin n → ℝ, ‖∫ θ in (0 : ℝ)..2 * Real.pi, Φ x θ‖ₑ) ≤
            ∫⁻ x : Fin n → ℝ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Φ x θ) := by
          refine lintegral_mono fun x ↦ ?_
          have hx_int : IntegrableOn (fun θ : ℝ ↦ Φ x θ) (Set.Ioc 0 (2 * Real.pi)) :=
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
            Real.eNorm_eq_ofReal (setIntegral_nonneg measurableSet_Ioc fun θ _ ↦ hΦ_nonneg x θ),
            ofReal_integral_eq_lintegral_ofReal hx_int (Eventually.of_forall fun θ ↦ hΦ_nonneg x θ)]
        have hton := MeasureTheory.lintegral_prod_symm
          (μ := (volume : Measure (Fin n → ℝ)))
          (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))
          (fun q ↦ ENNReal.ofReal (Φ q.1 q.2)) hswap_meas.aemeasurable
        have hton2 := MeasureTheory.lintegral_prod
          (μ := (volume : Measure (Fin n → ℝ)))
          (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))
          (fun q ↦ ENNReal.ofReal (Φ q.1 q.2)) hswap_meas.aemeasurable
        have heq_l : (∫⁻ x : Fin n → ℝ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Φ x θ)) =
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Φ x θ) := by
          rw [← hton2, hton]
        rw [heq_l] at hle1
        refine hle1.trans_lt ?_
        have hlin_eq : (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Φ x θ)) =
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖∫ x : Fin n → ℝ, Φ x θ‖ₑ := by
          refine lintegral_congr fun θ ↦ ?_
          rw [Real.eNorm_eq_ofReal (integral_nonneg fun x ↦ hΦ_nonneg x θ),
            ofReal_integral_eq_lintegral_ofReal (hΦ_int_x θ)
              (Eventually.of_forall fun x ↦ hΦ_nonneg x θ)]
        rw [hlin_eq]
        exact hint_θ.2
      exact ⟨((continuous_iff_continuousAt.mpr fun _ ↦
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hΦ_cont 0 (2 * Real.pi)).continuousAt)).aestronglyMeasurable, hfin⟩
  have hswap := integral_integral_swap hΦ_int_prod
  have havg_ineq : ψ t ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ψ (t + δ * Real.cos θ) := by
    have hcongr_avg : ∀ x : Fin n → ℝ,
        Real.circleAverage (fun w : ℂ ↦ ‖f (fun i ↦ (x i : ℂ) +
          ((1 - w) * (y₁ i : ℂ) + w * (y₂ i : ℂ)) * Complex.I)‖ ^ p) (t : ℂ) δ =
        (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Φ x θ := fun x ↦ by
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
    have hmono_x : ψ t ≤ ∫ x : Fin n → ℝ,
        (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Φ x θ := by
      refine integral_mono (integrable_tubeSlice_norm_rpow hp f.continuousOn
        (hγ_mem t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
        ((tubeHardyLIntegral_le_tubeHardyNormPow f (hγ_mem t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)).trans_lt
          f.tubeHardyNormPow_lt_top)) ?_ fun x ↦ ?_
      · exact hΦ_int_prod.integral_prod_left.const_mul _
      · rw [← hcongr_avg x]; exact hsub_pt x
    refine hmono_x.trans_eq ?_
    rw [integral_const_mul, hswap, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hΦ_int_x_eq θ
  have hΔ_avg : Δ t ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Δ (t + δ * Real.cos θ) := by
    have hcos_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((1 - (t + δ * Real.cos θ)) * tubeSliceIntegral p f y₁ +
          (t + δ * Real.cos θ) * tubeSliceIntegral p f y₂) =
        2 * Real.pi * ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂) := by
      have hsplit : (fun θ : ℝ ↦
          ((1 - (t + δ * Real.cos θ)) * tubeSliceIntegral p f y₁ +
            (t + δ * Real.cos θ) * tubeSliceIntegral p f y₂)) =
          fun θ ↦ ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂) +
            (δ * (tubeSliceIntegral p f y₂ - tubeSliceIntegral p f y₁)) * Real.cos θ :=
        funext fun θ ↦ by ring
      have hcos_ii : IntervalIntegrable
          (fun θ ↦ (δ * (tubeSliceIntegral p f y₂ - tubeSliceIntegral p f y₁)) * Real.cos θ)
          volume 0 (2 * Real.pi) :=
        (Real.continuous_cos.intervalIntegrable _ _).const_mul _
      rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const hcos_ii,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
        sub_self, mul_zero, add_zero]
    have h_int_ψ : IntervalIntegrable (fun θ ↦ ψ (t + δ * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (hψ_cont.comp (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
        fun θ _ ↦ by
          change t + δ * Real.cos θ ∈ Set.Icc (0 : ℝ) 1
          have hc1 := Real.neg_one_le_cos θ
          have hc2 := Real.cos_le_one θ
          constructor <;> nlinarith [hδ_lt_t, hδ_lt_1t, hδ_pos]).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have h_int_aff : IntervalIntegrable (fun θ : ℝ ↦
        (1 - (t + δ * Real.cos θ)) * tubeSliceIntegral p f y₁ +
          (t + δ * Real.cos θ) * tubeSliceIntegral p f y₂) volume 0 (2 * Real.pi) :=
      (((continuous_const.sub (continuous_const.add (continuous_const.mul Real.continuous_cos))).mul
        continuous_const).add ((continuous_const.add (continuous_const.mul Real.continuous_cos)).mul
        continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    have hsub_int : ∫ θ in (0 : ℝ)..2 * Real.pi, Δ (t + δ * Real.cos θ) =
        (∫ θ in (0 : ℝ)..2 * Real.pi, ψ (t + δ * Real.cos θ)) -
          2 * Real.pi * ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂) := by
      have heq_sub : (fun θ : ℝ ↦ Δ (t + δ * Real.cos θ)) =
          fun θ ↦ ψ (t + δ * Real.cos θ) -
            ((1 - (t + δ * Real.cos θ)) * tubeSliceIntegral p f y₁ +
              (t + δ * Real.cos θ) * tubeSliceIntegral p f y₂) := rfl
      rw [heq_sub, intervalIntegral.integral_sub h_int_ψ h_int_aff, hcos_int]
    rw [hsub_int, mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    dsimp only [Δ]; linarith
  have h_Icc_mem : ∀ θ : ℝ, t + δ * Real.cos θ ∈ Set.Icc (0 : ℝ) 1 := fun θ ↦ by
    have hc1 := Real.neg_one_le_cos θ
    have hc2 := Real.cos_le_one θ
    constructor <;> nlinarith [hδ_lt_t, hδ_lt_1t, hδ_pos]
  have heq_zero : (∫ θ in (0 : ℝ)..2 * Real.pi, (M - Δ (t + δ * Real.cos θ))) ≤ 0 := by
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ M) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Δ (t + δ * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (hΔ_cont.comp (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
        fun θ _ ↦ h_Icc_mem θ).intervalIntegrable_of_Icc Real.two_pi_pos.le
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    have h2 : 2 * Real.pi * Δ t ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, Δ (t + δ * Real.cos θ) := by
      have hmul := mul_le_mul_of_nonneg_left hΔ_avg Real.two_pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
    have hDt : Δ t = M := ht_eq
    rw [hDt] at h2
    linarith
  have hcont_diff : ContinuousOn (fun θ : ℝ ↦ M - Δ (t + δ * Real.cos θ))
      (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_const.sub (hΔ_cont.comp
      (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
      fun θ _ ↦ h_Icc_mem θ)
  have hall_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Δ (t + δ * Real.cos θ) = M := by
    have h0_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, (M - Δ (t + δ * Real.cos θ)) = 0 :=
      le_antisymm heq_zero (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
        sub_nonneg.mpr (hMax _ (h_Icc_mem θ)))
    have hzero := eq_zero_of_intervalIntegral_eq_zero_of_nonneg_of_continuousOn
      Real.two_pi_pos hcont_diff (fun θ _ ↦ sub_nonneg.mpr (hMax _ (h_Icc_mem θ))) h0_eq
    intro θ hθ
    exact (sub_eq_zero.mp (hzero θ hθ)).symm
  refine ⟨δ, hδ_pos, hδ_lt_t, hδ_lt_1t, fun s hs ↦ ?_⟩
  have harg : (s - t) / δ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hδ_pos, div_le_iff₀ hδ_pos]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, Real.cos θ = (s - t) / δ :=
    ⟨Real.arccos ((s - t) / δ),
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Real.cos_arccos harg.1 harg.2⟩
  have hs_eq : t + δ * Real.cos θ = s := by
    rw [hθ_eq, mul_div_cancel₀ _ hδ_pos.ne']; ring
  rw [← hs_eq]
  exact hall_le θ ⟨hθ_mem.1, hθ_mem.2.trans (by linarith [Real.pi_pos])⟩

/-- **Subharmonic convexity of horizontal $L^p$ slices** (`0 < p < ∞`): on any open convex base
`B ⊆ Fin n → ℝ`, `y ↦ tubeSliceIntegral p f y` is convex on `B` for every `f : TubeHardy p B`. -/
theorem convexOn_tubeSliceIntegral {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (f : TubeHardy p B) :
    ConvexOn ℝ B (tubeSliceIntegral p f) := by
  refine ⟨hB_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hab_eq : a = 1 - b := by linarith
  subst hab_eq
  obtain ⟨tMax, htMax_mem, hMax⟩ := subharmonic_segment_mean_le hB_open hB_conv f hy₁ hy₂
  set M : ℝ := tubeSliceIntegral p f ((1 - tMax) • y₁ + tMax • y₂) -
    ((1 - tMax) * tubeSliceIntegral p f y₁ + tMax * tubeSliceIntegral p f y₂)
  have hM_nonpos : M ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • y₁ + t • y₂
    let Δ : ℝ → ℝ := fun t ↦ tubeSliceIntegral p f (γ t) -
      ((1 - t) * tubeSliceIntegral p f y₁ + t * tubeSliceIntegral p f y₂)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
      hB_conv hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_tubeSliceIntegral hB_open f).comp hγ_cont.continuousOn hγ_mem).sub
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).continuousOn
    have hΔ0 : Δ 0 = 0 := by simp [Δ, γ]
    have hΔ1 : Δ 1 = 0 := by simp [Δ, γ]
    have htMax_ne0 : tMax ≠ 0 := by rintro rfl; change Δ 0 > 0 at hpos; linarith [hΔ0]
    have htMax_ne1 : tMax ≠ 1 := by rintro rfl; change Δ 1 > 0 at hpos; linarith [hΔ1]
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | Δ t = M}
    have hS_ne : S.Nonempty := ⟨tMax, htMax_mem, rfl⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S :=
      hΔ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    set tSup : ℝ := sSup S
    have htSup_mem : tSup ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htSup_ge : tMax ≤ tSup := le_csSup hS_bdd ⟨htMax_mem, rfl⟩
    have htSup_pos : 0 < tSup := lt_of_lt_of_le
      (lt_of_le_of_ne htMax_mem.1 htMax_ne0.symm) htSup_ge
    have htSup_ne1 : tSup ≠ 1 := by
      intro h1; have hΔt : Δ tSup = M := htSup_mem.2; rw [h1, hΔ1] at hΔt; linarith
    have htSup_ioo : tSup ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨htSup_pos, lt_of_le_of_ne htSup_mem.1.2 htSup_ne1⟩
    obtain ⟨δ, hδ_pos, hδ_t, hδ_1t, hplat⟩ :=
      tubeSliceIntegral_circleAverage_sub_le hB_open hB_conv f hy₁ hy₂ htSup_ioo hMax htSup_mem.2
    have hmem_add : tSup + δ ∈ S :=
      ⟨⟨by linarith, by linarith⟩, hplat (tSup + δ) ⟨by linarith, le_rfl⟩⟩
    have hle_sup := le_csSup hS_bdd hmem_add
    linarith
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h1 := hMax b hb_mem
  have h2 : M ≤ 0 := hM_nonpos
  simp only [smul_eq_mul]
  linarith

/-- Coordinatewise monotonicity of `tubeSliceIntegral` on `firstOctant n`:
if `y₂ ∈ firstOctant n` and `y₂ ≤ y₁`, then
`tubeSliceIntegral p f y₁ ≤ tubeSliceIntegral p f y₂`. -/
theorem tubeSliceIntegral_mono_firstOctant (f : TubeHardy p (firstOctant n))
    {y₁ y₂ : Fin n → ℝ} (hy₂ : y₂ ∈ firstOctant n)
    (h_le : ∀ i, y₂ i ≤ y₁ i) :
    tubeSliceIntegral p f y₁ ≤ tubeSliceIntegral p f y₂ := by
  have hconv := convexOn_tubeSliceIntegral (isOpen_firstOctant n) (convex_firstOctant n) f
  by_contra hlt
  push Not at hlt
  set D : ℝ := tubeSliceIntegral p f y₁ - tubeSliceIntegral p f y₂
  have hD_pos : 0 < D := sub_pos.mpr hlt
  set v : Fin n → ℝ := y₁ - y₂
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ sub_nonneg.mpr (h_le i)
  have hmem_ray : ∀ t : ℝ, 0 ≤ t → y₂ + t • v ∈ firstOctant n := fun t ht ↦
    mem_firstOctant_iff.mpr fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      have hy₂i : 0 < y₂ i := mem_firstOctant_iff.mp hy₂ i
      nlinarith [hv_nn i]
  obtain ⟨k, hk⟩ := exists_nat_gt (‖f‖ ^ p / D + 1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set yk : Fin n → ℝ := y₂ + ((k : ℝ) + 1) • v
  have hyk_mem : yk ∈ firstOctant n := hmem_ray ((k : ℝ) + 1) hk_pos.le
  have hy₁_comb : y₁ = (1 - 1 / ((k : ℝ) + 1)) • y₂ + (1 / ((k : ℝ) + 1)) • yk := by
    ext i
    simp only [yk, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hk_pos.ne']
    ring
  have h1a : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := sub_nonneg.mpr ((div_le_one hk_pos).mpr hk1)
  have h1b : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hconv_pt := hconv.2 hy₂ hyk_mem h1a h1b (by ring)
  rw [← hy₁_comb] at hconv_pt
  have hle_norm : tubeSliceIntegral p f yk ≤ ‖f‖ ^ p := f.tubeSliceIntegral_le_norm_rpow hyk_mem
  simp only [smul_eq_mul] at hconv_pt
  have hmul : 1 / ((k : ℝ) + 1) * (tubeSliceIntegral p f yk - tubeSliceIntegral p f y₂) ≥ D := by
    dsimp only [D]; linarith
  have hmul3 : D ≤ 1 / ((k : ℝ) + 1) * ‖f‖ ^ p := by
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ h1b)
    linarith [tubeSliceIntegral_nonneg p f y₂]
  have hbound : ((k : ℝ) + 1) * D ≤ ‖f‖ ^ p := by
    calc
      ((k : ℝ) + 1) * D ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) * ‖f‖ ^ p) :=
        mul_le_mul_of_nonneg_left hmul3 hk_pos.le
      _ = ‖f‖ ^ p := by field_simp [hk_pos.ne']
  have hcontra : ‖f‖ ^ p < ((k : ℝ) + 1) * D := (div_lt_iff₀ hD_pos).mp (by linarith)
  linarith

/-- Coordinatewise monotonicity of `tubeSliceIntegral` on `octantCone σ`:
if `y₁ y₂ ∈ octantCone σ` satisfy `octantSign (σ i) * y₂ i ≤ octantSign (σ i) * y₁ i` for
every coordinate `i`, then `tubeSliceIntegral p f y₁ ≤ tubeSliceIntegral p f y₂`. -/
theorem tubeSliceIntegral_mono_octantCone (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    {y₁ y₂ : Fin n → ℝ} (hy₁ : y₁ ∈ octantCone σ) (hy₂ : y₂ ∈ octantCone σ)
    (h_le : ∀ i, octantSign (σ i) * y₂ i ≤ octantSign (σ i) * y₁ i) :
    tubeSliceIntegral p f y₁ ≤ tubeSliceIntegral p f y₂ := by
  have heq_y : ∀ y ∈ octantCone σ, tubeSliceIntegral p f y =
      tubeSliceIntegral p (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i) := fun y hy ↦ by
    have hy' : (fun i ↦ octantSign (σ i) * y i) ∈ firstOctant n := mem_firstOctant_iff.mpr hy
    simp only [tubeSliceIntegral_def]
    have hcongr : (fun x : Fin n → ℝ ↦ ‖tubeSlice f y x‖ ^ p) =
        fun x ↦ ‖tubeSlice (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i)
          (octantRealReflectEquiv σ x)‖ ^ p := by
      ext x
      rw [tubeSlice_apply, tubeSlice_apply,
        octantEquiv_apply_of_mem σ f (mem_imagTubeDomain_tubePoint_iff.mpr hy')]
      refine congrArg (fun z : Fin n → ℂ ↦ ‖f z‖ ^ p) (funext fun i ↦ ?_)
      simp only [octantReflect_apply, tubePoint_apply,
        octantRealReflectEquiv_apply, Complex.ofReal_mul]
      have hsq : (octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← sq, octantSign_sq, Complex.ofReal_one]
      calc
        (x i : ℂ) + (y i : ℂ) * Complex.I
            = ((octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ)) *
                ((x i : ℂ) + (y i : ℂ) * Complex.I) := by rw [hsq, one_mul]
        _ = (octantSign (σ i) : ℂ) * ((octantSign (σ i) : ℂ) * (x i : ℂ) +
              (octantSign (σ i) : ℂ) * (y i : ℂ) * Complex.I) := by ring
    rw [hcongr]
    exact (measurePreserving_octantRealReflect σ).integral_comp'
      (fun x ↦ ‖tubeSlice (octantEquiv σ f) (fun i ↦ octantSign (σ i) * y i) x‖ ^ p)
  rw [heq_y y₁ hy₁, heq_y y₂ hy₂]
  exact tubeSliceIntegral_mono_firstOctant (octantEquiv σ f) (mem_firstOctant_iff.mpr hy₂) h_le

end ConvexityAndMonotonicity

end TubeHardy

end Complex
