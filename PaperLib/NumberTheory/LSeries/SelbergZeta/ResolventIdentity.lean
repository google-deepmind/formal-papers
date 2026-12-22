/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergZeta.GreenTransform
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between

import PaperLib.NumberTheory.LSeries.SelbergZeta.AbelInversion

/-!
# Pointwise Resolvent Identity for the Hyperbolic Green Kernel

This module proves the pointwise hyperbolic convolution / resolvent identity for the free-space
Green kernel `G_s(d(z, w))` on the upper half-plane `ℍ`: for all `s, a > 1` with `s ≠ a` and all
`z, w ∈ ℍ`,
$$
\int_{\mathbb{H}} G_s(d(z, \zeta))\,G_a(d(\zeta, w))\,d\mu(\zeta)
  = \frac{G_s(d(z, w)) - G_a(d(z, w))}{a(a - 1) - s(s - 1)},
$$
where the right-hand side is understood at `z = w` via its continuous diagonal extension
`greenDiff s a 0 = (ψ(a) - ψ(s)) / (2π)`.

## Main Declarations

* `PaperLib.NumberTheory.SelbergZeta.exists_psl_smul_pair_eq`
* `PaperLib.NumberTheory.SelbergZeta.greenConv`
* `PaperLib.NumberTheory.SelbergZeta.integrable_greenKernel_mul_greenKernel`
* `PaperLib.NumberTheory.SelbergZeta.integral_greenKernel_mul_greenKernel_eq_greenConv`
* `PaperLib.NumberTheory.SelbergZeta.continuous_greenConv`
* `PaperLib.NumberTheory.SelbergZeta.integrable_greenConv_dist`
* `PaperLib.NumberTheory.SelbergZeta.integrable_greenConv_dist_mul_im_rpow`
* `PaperLib.NumberTheory.SelbergZeta.integral_greenConv_horocyclicTransform`
* `PaperLib.NumberTheory.SelbergZeta.integral_greenKernel_mul_greenKernel`

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87.
* D. A. Hejhal, *The Selberg Trace Formula for `PSL(2, ℝ)`*, Vol. 1, LNM **548**, Springer (1976),
  Ch. 1–2.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., GSM **53**, AMS (2002), §1.8–1.9.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real Set UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup TauCeti.UpperHalfPlane
open scoped MatrixGroups ENNReal

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Two-Point Transitivity and the Hyperbolic Convolution `greenConv` -/

/-- Two-point transitivity of `PSL(2, ℝ)` on `ℍ`: for any `z, w ∈ ℍ`, there exists `g ∈ PSL(2, ℝ)`
sending `I ↦ z` and `dilation (dist z w) • I ↦ w`. -/
theorem exists_psl_smul_pair_eq (z w : ℍ) :
    ∃ g : PSL(2, ℝ), g • UpperHalfPlane.I = z ∧
      g • (Matrix.SpecialLinearGroup.dilation (dist z w) • UpperHalfPlane.I) = w := by
  refine ⟨geodesicBetween z w, ?_, ?_⟩
  · have h0 := geodesicLine_geodesicBetween_zero z w
    rwa [geodesicLine_zero] at h0
  · have hd := geodesicLine_geodesicBetween_dist z w
    have hsmul := smul_geodesicLine (geodesicBetween z w) 1 (dist z w)
    rw [mul_one, geodesicLine_one_eq_dilation_smul_I] at hsmul
    exact hsmul.trans hd

/-- The radial hyperbolic convolution of `greenKernel s` and `greenKernel a`:
`greenConv s a ρ = ∫ ζ : ℍ, G_s(d(I, ζ)) * G_a(d(ζ, dilation ρ • I))`. -/
def greenConv (s a ρ : ℝ) : ℝ :=
  ∫ ζ : ℍ, greenKernel s (dist UpperHalfPlane.I ζ) *
    greenKernel a (dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I))

/-- `greenConv s a ρ ≥ 0` for `s, a > 0`. -/
theorem greenConv_nonneg {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (ρ : ℝ) :
    0 ≤ greenConv s a ρ :=
  integral_nonneg fun _ ↦ mul_nonneg (greenKernel_nonneg hs) (greenKernel_nonneg ha)

/-- For `s, a > 1` and any `z, w ∈ ℍ`, the product `ζ ↦ G_s(d(z, ζ)) * G_a(d(ζ, w))` is
integrable on `ℍ` (by AM–GM and `L²`-integrability of each Green kernel). -/
theorem integrable_greenKernel_mul_greenKernel {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (z w : ℍ) :
    Integrable (fun ζ : ℍ ↦ greenKernel s (dist z ζ) * greenKernel a (dist ζ w)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have h1 := integrable_greenKernel_dist_sq hs z
  have h2 : Integrable (fun ζ : ℍ ↦ greenKernel a (dist ζ w) ^ 2) := by
    simpa only [dist_comm] using integrable_greenKernel_dist_sq ha w
  have hdom : Integrable (fun ζ : ℍ ↦
      (greenKernel s (dist z ζ) ^ 2 + greenKernel a (dist ζ w) ^ 2) / 2) :=
    (h1.add h2).div_const 2
  have hmeas : Measurable (fun ζ : ℍ ↦ greenKernel s (dist z ζ) * greenKernel a (dist ζ w)) :=
    ((measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable).mul
      ((measurable_greenKernel ha0).comp (continuous_id.dist continuous_const).measurable)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg hs0) (greenKernel_nonneg ha0))]
  nlinarith [sq_nonneg (greenKernel s (dist z ζ) - greenKernel a (dist ζ w))]

/-- Two-point invariance of the Green-kernel convolution:
`∫ ζ, G_s(d(z, ζ)) * G_a(d(ζ, w)) = greenConv s a (dist z w)`. -/
theorem integral_greenKernel_mul_greenKernel_eq_greenConv {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (z w : ℍ) :
    ∫ ζ : ℍ, greenKernel s (dist z ζ) * greenKernel a (dist ζ w) = greenConv s a (dist z w) := by
  obtain ⟨g, hz, hw⟩ := exists_psl_smul_pair_eq z w
  have hmp := MeasureTheory.measurePreserving_smul g (volume : Measure ℍ)
  have hmeas_lhs : Measurable (fun ζ : ℍ ↦ greenKernel s (dist z ζ) * greenKernel a (dist ζ w)) :=
    ((measurable_greenKernel hs).comp (continuous_const.dist continuous_id).measurable).mul
      ((measurable_greenKernel ha).comp (continuous_id.dist continuous_const).measurable)
  have hmeas_rhs : Measurable (fun ζ : ℍ ↦ greenKernel s (dist UpperHalfPlane.I ζ) *
      greenKernel a (dist ζ (Matrix.SpecialLinearGroup.dilation (dist z w) • UpperHalfPlane.I))) :=
    ((measurable_greenKernel hs).comp (continuous_const.dist continuous_id).measurable).mul
      ((measurable_greenKernel ha).comp (continuous_id.dist continuous_const).measurable)
  have hmeas : Measurable (fun ζ : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist z ζ) * greenKernel a (dist ζ w))) :=
    ENNReal.measurable_ofReal.comp hmeas_lhs
  have hlin :
      ∫⁻ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist z ζ) * greenKernel a (dist ζ w)) =
        ∫⁻ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ
            (Matrix.SpecialLinearGroup.dilation (dist z w) • UpperHalfPlane.I))) := by
    rw [← hmp.lintegral_comp hmeas]
    refine lintegral_congr fun ζ ↦ ?_
    congr 1
    have hd1 : dist z (g • ζ) = dist UpperHalfPlane.I ζ := by
      have h := (isometry_smul ℍ g).dist_eq UpperHalfPlane.I ζ
      rwa [hz] at h
    have hd2 : dist (g • ζ) w =
        dist ζ (Matrix.SpecialLinearGroup.dilation (dist z w) • UpperHalfPlane.I) := by
      have h := (isometry_smul ℍ g).dist_eq ζ
        (Matrix.SpecialLinearGroup.dilation (dist z w) • UpperHalfPlane.I)
      rwa [hw] at h
    rw [hd1, hd2]
  rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ mul_nonneg (greenKernel_nonneg hs) (greenKernel_nonneg ha))
        hmeas_lhs.aestronglyMeasurable,
      greenConv,
      integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ mul_nonneg (greenKernel_nonneg hs) (greenKernel_nonneg ha))
        hmeas_rhs.aestronglyMeasurable,
      hlin]

private theorem measure_singleton_upperHalfPlane (z : ℍ) :
    (volume : Measure ℍ) {z} = 0 := by
  have h : (volume : Measure ℍ) {z} = ∫⁻ w : ℍ, Set.indicator {z} (fun _ ↦ (1 : ℝ≥0∞)) w :=
    (lintegral_indicator_one (measurableSet_singleton z)).symm
  rw [h, lintegral_upperHalfPlane (measurable_const.indicator (measurableSet_singleton z))]
  have h0_y : (fun y : ℝ ↦ ∫⁻ x : ℝ,
      Set.indicator {z} (fun _ ↦ (1 : ℝ≥0∞)) (upperHalfPlaneOfProd (x, y)) *
        ENNReal.ofReal (y ^ 2)⁻¹) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦ ?_
    dsimp only [Pi.zero_apply]
    have h0 : (fun x : ℝ ↦ Set.indicator {z} (fun _ ↦ (1 : ℝ≥0∞)) (upperHalfPlaneOfProd (x, y)) *
        ENNReal.ofReal (y ^ 2)⁻¹) =ᵐ[volume] 0 := by
      have hae : ∀ᵐ x : ℝ, x ≠ z.re := by
        rw [ae_iff]
        simp
      filter_upwards [hae] with x hx
      have hne : upperHalfPlaneOfProd (x, y) ≠ z := fun heq ↦
        hx (by simpa [upperHalfPlaneOfProd_re hy] using congrArg UpperHalfPlane.re heq)
      simp [Set.indicator_of_notMem (show upperHalfPlaneOfProd (x, y) ∉ ({z} : Set ℍ) from hne)]
    rw [lintegral_congr_ae h0]
    simp
  rw [lintegral_congr_ae h0_y]
  simp

private theorem ae_ne_upperHalfPlane (z : ℍ) : ∀ᵐ ζ : ℍ, ζ ≠ z := by
  rw [ae_iff]
  change (volume : Measure ℍ) {ζ | ¬ζ ≠ z} = 0
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  exact measure_singleton_upperHalfPlane z

private theorem tendsto_setIntegral_ball_greenKernel_sq {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Tendsto (fun r : ℝ ↦ ∫ ζ in Metric.ball z r, greenKernel s (dist z ζ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hint := integrable_greenKernel_dist_sq hs z
  have hmeas_f : Measurable (fun ζ : ℍ ↦ greenKernel s (dist z ζ) ^ 2) :=
    ((measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable).pow_const 2
  have hconv : Tendsto (fun r : ℝ ↦
      ∫ ζ : ℍ, (Metric.ball z r).indicator (fun ζ ↦ greenKernel s (dist z ζ) ^ 2) ζ)
      (𝓝[>] 0) (𝓝 (∫ _ : ℍ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ζ : ℍ ↦ greenKernel s (dist z ζ) ^ 2) ?_ ?_ hint ?_
    · refine Eventually.of_forall fun r ↦
        (hmeas_f.indicator measurableSet_ball).aestronglyMeasurable
    · refine Eventually.of_forall fun r ↦ Eventually.of_forall fun ζ ↦ ?_
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ζ
    · filter_upwards [ae_ne_upperHalfPlane z] with ζ hζ
      have hd : 0 < dist ζ z := dist_pos.2 hζ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hd] with r hr
      have hnot : ζ ∉ Metric.ball z r := by
        simp only [Metric.mem_ball, not_lt]
        exact hr.2.le
      rw [Set.indicator_of_notMem hnot]
  rw [integral_zero] at hconv
  refine hconv.congr fun r ↦ ?_
  rw [integral_indicator measurableSet_ball]

private theorem integral_ball_greenKernel_sq_eq {s : ℝ} (hs : 0 < s) (z : ℍ) (r : ℝ) :
    ∫ ζ in Metric.ball z r, greenKernel s (dist ζ z) ^ 2 =
      ∫ ζ in Metric.ball UpperHalfPlane.I r, greenKernel s (dist UpperHalfPlane.I ζ) ^ 2 := by
  obtain ⟨g, hg⟩ := exists_psl_smul_I_eq z
  have hmp := MeasureTheory.measurePreserving_smul g (volume : Measure ℍ)
  have hmeas_l : Measurable (fun ζ : ℍ ↦
      (Metric.ball z r).indicator (fun ζ ↦ greenKernel s (dist ζ z) ^ 2) ζ) :=
    (((measurable_greenKernel hs).comp
      (continuous_id.dist continuous_const).measurable).pow_const 2).indicator measurableSet_ball
  have hmeas_r : Measurable (fun ζ : ℍ ↦
      (Metric.ball UpperHalfPlane.I r).indicator
        (fun ζ ↦ greenKernel s (dist UpperHalfPlane.I ζ) ^ 2) ζ) :=
    (((measurable_greenKernel hs).comp
      (continuous_const.dist continuous_id).measurable).pow_const 2).indicator measurableSet_ball
  have hmeas : Measurable (fun ζ : ℍ ↦
      ENNReal.ofReal ((Metric.ball z r).indicator (fun ζ ↦ greenKernel s (dist ζ z) ^ 2) ζ)) :=
    ENNReal.measurable_ofReal.comp hmeas_l
  have hlin :
      ∫⁻ ζ : ℍ, ENNReal.ofReal
          ((Metric.ball z r).indicator (fun ζ ↦ greenKernel s (dist ζ z) ^ 2) ζ) =
        ∫⁻ ζ : ℍ, ENNReal.ofReal
          ((Metric.ball UpperHalfPlane.I r).indicator
            (fun ζ ↦ greenKernel s (dist UpperHalfPlane.I ζ) ^ 2) ζ) := by
    rw [← hmp.lintegral_comp hmeas]
    refine lintegral_congr fun ζ ↦ ?_
    congr 1
    have hmem : g • ζ ∈ Metric.ball z r ↔ ζ ∈ Metric.ball UpperHalfPlane.I r := by
      simp only [Metric.mem_ball, ← hg, (isometry_smul ℍ g).dist_eq]
    by_cases h : ζ ∈ Metric.ball UpperHalfPlane.I r
    · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h, ← hg,
        (isometry_smul ℍ g).dist_eq, dist_comm]
    · rw [Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]
  rw [← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      hmeas_l.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      hmeas_r.aestronglyMeasurable,
    hlin]

/-- `greenConv s a : ℝ → ℝ` is continuous on `ℝ` for `s, a > 1`. -/
theorem continuous_greenConv {s a : ℝ} (hs : 1 < s) (ha : 1 < a) :
    Continuous (greenConv s a) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set w₀ : ℍ := Matrix.SpecialLinearGroup.dilation ρ₀ • UpperHalfPlane.I
  set f : ℍ → ℝ := fun ζ ↦ greenKernel s (dist UpperHalfPlane.I ζ)
  set g : ℝ → ℍ → ℝ := fun ρ ζ ↦
    greenKernel a (dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I))
  have hf_int : Integrable f := integrable_greenKernel_dist hs UpperHalfPlane.I
  have hf2_int : Integrable (fun ζ ↦ f ζ ^ 2) := integrable_greenKernel_dist_sq hs UpperHalfPlane.I
  have hf_meas : Measurable f :=
    (measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable
  have hg_meas : ∀ ρ, Measurable (g ρ) := fun ρ ↦
    (measurable_greenKernel ha0).comp (continuous_id.dist continuous_const).measurable
  -- Step 1: pick `δ > 0` so the local `L²` contribution on `ball w₀ (2δ)` is `< ε / 2`.
  have hmul_tendsto : ∀ c : ℝ, 0 < c → Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    intro c hc
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ mul_pos hc hδ)
    have hcont : ContinuousAt (fun δ : ℝ ↦ c * δ) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun δ : ℝ ↦ ∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hconv : Tendsto (fun r : ℝ ↦
        ∫ ζ : ℍ, (Metric.ball w₀ r).indicator (fun ζ ↦ f ζ ^ 2) ζ)
        (𝓝[>] 0) (𝓝 (∫ _ : ℍ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ζ ↦ f ζ ^ 2) ?_ ?_ hf2_int ?_
      · exact Eventually.of_forall fun r ↦
          ((hf_meas.pow_const 2).indicator measurableSet_ball).aestronglyMeasurable
      · exact Eventually.of_forall fun r ↦ Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ζ
      · filter_upwards [ae_ne_upperHalfPlane w₀] with ζ hζ
        have hd : 0 < dist ζ w₀ := dist_pos.2 hζ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hd] with r hr
        rw [Set.indicator_of_notMem (by simp only [Metric.mem_ball, not_lt]; exact hr.2.le)]
    rw [integral_zero] at hconv
    exact (hconv.comp (hmul_tendsto 2 two_pos)).congr fun δ ↦ integral_indicator measurableSet_ball
  have ht2 : Tendsto (fun δ : ℝ ↦
      (1 / 2 : ℝ) * ∫ ζ in Metric.ball UpperHalfPlane.I (3 * δ),
        greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_setIntegral_ball_greenKernel_sq ha UpperHalfPlane.I).comp
      (hmul_tendsto 3 (by positivity))).const_mul (1 / 2 : ℝ)
  have ht3 : Tendsto (fun δ : ℝ ↦
      (1 / 2 : ℝ) * ∫ ζ in Metric.ball UpperHalfPlane.I (2 * δ),
        greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_setIntegral_ball_greenKernel_sq ha UpperHalfPlane.I).comp
      (hmul_tendsto 2 two_pos)).const_mul (1 / 2 : ℝ)
  have hsum_t : Tendsto (fun δ : ℝ ↦
      (∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) +
        (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (3 * δ),
          greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) +
        (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (2 * δ),
          greenKernel a (dist UpperHalfPlane.I ζ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht1.add ht2).add ht3
  have hδ_ev := hsum_t.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := (hδ_ev.and self_mem_nhdsWithin).exists
  -- Step 2: on `B = (ball w₀ (2δ))ᶜ`, dominated convergence gives `∫_B f |g ρ - g ρ₀| → 0`.
  set B : Set ℍ := (Metric.ball w₀ (2 * δ))ᶜ
  have hB_meas : MeasurableSet B := measurableSet_ball.compl
  obtain ⟨Ca, hCa_pos, hCa⟩ := exists_greenKernel_exp_le ha0 hδ_pos
  have hdist_dil : ∀ ρ : ℝ,
      dist (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) w₀ = |ρ - ρ₀| := by
    intro ρ
    dsimp only [w₀]
    rw [← geodesicLine_one_eq_dilation_smul_I, ← geodesicLine_one_eq_dilation_smul_I,
      dist_geodesicLine]
  have hB_tendsto : Tendsto (fun ρ : ℝ ↦ ∫ ζ in B, f ζ * |g ρ ζ - g ρ₀ ζ|) (𝓝 ρ₀) (𝓝 0) := by
    have hconv : Tendsto (fun ρ : ℝ ↦ ∫ ζ in B, f ζ * |g ρ ζ - g ρ₀ ζ|)
        (𝓝 ρ₀) (𝓝 (∫ _ in B, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ζ ↦ (2 * Ca) * f ζ) ?_ ?_ (hf_int.const_mul (2 * Ca)).integrableOn ?_
      · exact Eventually.of_forall fun ρ ↦
          (hf_meas.mul (continuous_abs.measurable.comp
            ((hg_meas ρ).sub (hg_meas ρ₀)))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds ρ₀ hδ_pos] with ρ (hρ : dist ρ ρ₀ < δ)
        refine (ae_restrict_mem hB_meas).mono fun ζ hζB ↦ ?_
        have hζw0 : 2 * δ ≤ dist ζ w₀ := by
          simpa [B, Metric.mem_ball, not_lt] using hζB
        have hζwρ : δ ≤ dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) := by
          have htri := dist_triangle ζ
            (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) w₀
          rw [hdist_dil ρ] at htri
          rw [Real.dist_eq] at hρ
          linarith
        have hg1 : g ρ ζ ≤ Ca := by
          calc g ρ ζ ≤ Ca * Real.exp (-a *
              dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)) := hCa _ hζwρ
            _ ≤ Ca * 1 := by
              gcongr
              exact Real.exp_le_one_iff.2 (by nlinarith)
            _ = Ca := mul_one Ca
        have hg0 : g ρ₀ ζ ≤ Ca := by
          calc g ρ₀ ζ ≤ Ca * Real.exp (-a * dist ζ w₀) := hCa _ (by linarith)
            _ ≤ Ca * 1 := by
              gcongr
              exact Real.exp_le_one_iff.2 (by nlinarith)
            _ = Ca := mul_one Ca
        have hdiff : |g ρ ζ - g ρ₀ ζ| ≤ 2 * Ca := by
          rw [abs_le]
          constructor
          · linarith [greenKernel_nonneg ha0 (ρ := dist ζ
              (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I))]
          · linarith [greenKernel_nonneg ha0 (ρ := dist ζ w₀)]
        rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg hs0) (abs_nonneg _))]
        calc f ζ * |g ρ ζ - g ρ₀ ζ| ≤ f ζ * (2 * Ca) :=
              mul_le_mul_of_nonneg_left hdiff (greenKernel_nonneg hs0)
          _ = (2 * Ca) * f ζ := mul_comm _ _
      · refine (ae_restrict_mem hB_meas).mono fun ζ hζB ↦ ?_
        have hζw0 : 0 < dist ζ w₀ := by
          have : 2 * δ ≤ dist ζ w₀ := by simpa [B, Metric.mem_ball, not_lt] using hζB
          linarith
        have hdist_cont : Continuous (fun ρ : ℝ ↦
            dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)) := by
          have hdil : Continuous (fun ρ : ℝ ↦
              Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) := by
            have h1 : (fun ρ : ℝ ↦ Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) =
                geodesicLine 1 := funext fun ρ ↦ (geodesicLine_one_eq_dilation_smul_I ρ).symm
            rw [h1]
            exact (isometry_geodesicLine 1).continuous
          exact continuous_const.dist hdil
        have hg_cont : ContinuousAt (fun ρ : ℝ ↦ g ρ ζ) ρ₀ :=
          ContinuousAt.comp (g := greenKernel a)
            (f := fun ρ ↦ dist ζ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I))
            ((continuousOn_greenKernel ha0).continuousAt (Ioi_mem_nhds hζw0))
            (hdist_cont.continuousAt (x := ρ₀))
        have hlim : Tendsto (fun ρ : ℝ ↦ f ζ * |g ρ ζ - g ρ₀ ζ|) (𝓝 ρ₀)
            (𝓝 (f ζ * |g ρ₀ ζ - g ρ₀ ζ|)) :=
          ((hg_cont.sub tendsto_const_nhds).abs).const_mul (f ζ)
        simpa using hlim
    simpa only [integral_zero] using hconv
  have hη_ev := (hB_tendsto.eventually (Iio_mem_nhds (half_pos hε))).and
    (Metric.ball_mem_nhds ρ₀ hδ_pos)
  rw [Metric.eventually_nhds_iff] at hη_ev
  obtain ⟨η, hη_pos, hη⟩ := hη_ev
  refine ⟨η, hη_pos, fun ρ hρ ↦ ?_⟩
  obtain ⟨hB_lt, hρ_lt_δ⟩ := hη hρ
  have hρ_int : Integrable (fun ζ ↦ f ζ * g ρ ζ) :=
    integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I _
  have hρ0_int : Integrable (fun ζ ↦ f ζ * g ρ₀ ζ) :=
    integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I _
  have habs_int : Integrable (fun ζ ↦ f ζ * |g ρ ζ - g ρ₀ ζ|) := by
    refine (hρ_int.add hρ0_int).mono'
      (hf_meas.mul (continuous_abs.measurable.comp
        ((hg_meas ρ).sub (hg_meas ρ₀)))).aestronglyMeasurable
      (.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg hs0) (abs_nonneg _))]
    have h1 : |g ρ ζ - g ρ₀ ζ| ≤ g ρ ζ + g ρ₀ ζ := by
      rw [abs_le]
      constructor <;> linarith [greenKernel_nonneg ha0 (ρ := dist ζ
          (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)),
        greenKernel_nonneg ha0 (ρ := dist ζ w₀)]
    calc f ζ * |g ρ ζ - g ρ₀ ζ| ≤ f ζ * (g ρ ζ + g ρ₀ ζ) :=
          mul_le_mul_of_nonneg_left h1 (greenKernel_nonneg hs0)
      _ = f ζ * g ρ ζ + f ζ * g ρ₀ ζ := mul_add _ _ _
  -- Split `|greenConv s a ρ - greenConv s a ρ₀|` over `ball w₀ (2δ)` and `B`.
  have hstep1 : |greenConv s a ρ - greenConv s a ρ₀| ≤
      ∫ ζ : ℍ, f ζ * |g ρ ζ - g ρ₀ ζ| := by
    rw [greenConv, greenConv, ← integral_sub hρ_int hρ0_int]
    calc |∫ ζ : ℍ, (f ζ * g ρ ζ - f ζ * g ρ₀ ζ)|
        = ‖∫ ζ : ℍ, (f ζ * g ρ ζ - f ζ * g ρ₀ ζ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ζ : ℍ, ‖f ζ * g ρ ζ - f ζ * g ρ₀ ζ‖ := norm_integral_le_integral_norm _
      _ = ∫ ζ : ℍ, f ζ * |g ρ ζ - g ρ₀ ζ| := by
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (greenKernel_nonneg hs0)]
  have hsplit : ∫ ζ : ℍ, f ζ * |g ρ ζ - g ρ₀ ζ| =
      (∫ ζ in Metric.ball w₀ (2 * δ), f ζ * |g ρ ζ - g ρ₀ ζ|) +
      (∫ ζ in B, f ζ * |g ρ ζ - g ρ₀ ζ|) :=
    (integral_add_compl measurableSet_ball habs_int).symm
  -- Bound the `ball w₀ (2δ)` integral by the local `L²` bound `< ε / 2`.
  have hgρ2_int : Integrable (fun ζ ↦ g ρ ζ ^ 2) := by
    simpa only [g, dist_comm] using integrable_greenKernel_dist_sq ha
      (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)
  have hg02_int : Integrable (fun ζ ↦ g ρ₀ ζ ^ 2) := by
    simpa only [g, dist_comm] using integrable_greenKernel_dist_sq ha w₀
  have hA_le : ∫ ζ in Metric.ball w₀ (2 * δ), f ζ * |g ρ ζ - g ρ₀ ζ| ≤
      (∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) +
        (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (3 * δ),
          greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) +
        (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (2 * δ),
          greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) := by
    have hsub : Metric.ball w₀ (2 * δ) ⊆
        Metric.ball (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) (3 * δ) := by
      intro ζ hζ
      simp only [Metric.mem_ball] at hζ ⊢
      have htri := dist_triangle ζ w₀ (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)
      rw [dist_comm w₀, hdist_dil ρ] at htri
      rw [Real.dist_eq] at hρ_lt_δ
      linarith
    have hpw : ∀ ζ : ℍ, f ζ * |g ρ ζ - g ρ₀ ζ| ≤
        f ζ ^ 2 + (1 / 2 : ℝ) * g ρ ζ ^ 2 + (1 / 2 : ℝ) * g ρ₀ ζ ^ 2 := by
      intro ζ
      have h1 : |g ρ ζ - g ρ₀ ζ| ≤ g ρ ζ + g ρ₀ ζ := by
        rw [abs_le]
        constructor <;> linarith [greenKernel_nonneg ha0 (ρ := dist ζ
            (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I)),
          greenKernel_nonneg ha0 (ρ := dist ζ w₀)]
      have h2 : f ζ * |g ρ ζ - g ρ₀ ζ| ≤ f ζ * g ρ ζ + f ζ * g ρ₀ ζ := by
        calc f ζ * |g ρ ζ - g ρ₀ ζ| ≤ f ζ * (g ρ ζ + g ρ₀ ζ) :=
              mul_le_mul_of_nonneg_left h1 (greenKernel_nonneg hs0)
          _ = f ζ * g ρ ζ + f ζ * g ρ₀ ζ := mul_add _ _ _
      nlinarith [sq_nonneg (f ζ - g ρ ζ), sq_nonneg (f ζ - g ρ₀ ζ)]
    have hdom12 : IntegrableOn (fun ζ ↦ f ζ ^ 2 + (1 / 2 : ℝ) * g ρ ζ ^ 2)
        (Metric.ball w₀ (2 * δ)) :=
      hf2_int.integrableOn.add (hgρ2_int.const_mul (1 / 2 : ℝ)).integrableOn
    have hdom_int : IntegrableOn
        (fun ζ ↦ f ζ ^ 2 + (1 / 2 : ℝ) * g ρ ζ ^ 2 + (1 / 2 : ℝ) * g ρ₀ ζ ^ 2)
        (Metric.ball w₀ (2 * δ)) :=
      hdom12.add (hg02_int.const_mul (1 / 2 : ℝ)).integrableOn
    calc ∫ ζ in Metric.ball w₀ (2 * δ), f ζ * |g ρ ζ - g ρ₀ ζ|
        ≤ ∫ ζ in Metric.ball w₀ (2 * δ),
            (f ζ ^ 2 + (1 / 2 : ℝ) * g ρ ζ ^ 2 + (1 / 2 : ℝ) * g ρ₀ ζ ^ 2) :=
          setIntegral_mono_on habs_int.integrableOn hdom_int measurableSet_ball
            (fun ζ _ ↦ hpw ζ)
      _ = (∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball w₀ (2 * δ), g ρ ζ ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball w₀ (2 * δ), g ρ₀ ζ ^ 2) := by
          rw [integral_add hdom12 (hg02_int.const_mul _).integrableOn,
            integral_add hf2_int.integrableOn (hgρ2_int.const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ (∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball
              (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) (3 * δ), g ρ ζ ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball w₀ (2 * δ), g ρ₀ ζ ^ 2) := by
          have hle : ∫ ζ in Metric.ball w₀ (2 * δ), g ρ ζ ^ 2 ≤
              ∫ ζ in Metric.ball
                (Matrix.SpecialLinearGroup.dilation ρ • UpperHalfPlane.I) (3 * δ), g ρ ζ ^ 2 :=
            setIntegral_mono_set hgρ2_int.integrableOn
              (.of_forall fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)
          linarith
      _ = (∫ ζ in Metric.ball w₀ (2 * δ), f ζ ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (3 * δ),
              greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) +
            (1 / 2 : ℝ) * (∫ ζ in Metric.ball UpperHalfPlane.I (2 * δ),
              greenKernel a (dist UpperHalfPlane.I ζ) ^ 2) := by
          rw [integral_ball_greenKernel_sq_eq ha0 _ (3 * δ),
            integral_ball_greenKernel_sq_eq ha0 w₀ (2 * δ)]
  rw [Real.dist_eq]
  linarith

/-! ### 2. Horocyclic Transform of `greenConv` -/

private theorem toPoint_smul_im (ζ u : ℍ) :
    (UpperHalfPlane.toPoint ζ • u : ℍ).im = ζ.im * u.im := by
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_toPoint_smul]
  simp [Complex.mul_im]

/-- Helper: `toPoint ζ` pulls back `(G_a(d(ζ, w)) : ℂ) * (w.im : ℂ)^(1/2 + it)` to
`(ζ.im : ℂ)^(1/2 + it) * (G_a(d(I, u)) : ℂ) * (u.im : ℂ)^(1/2 + it)`. -/
private theorem integral_greenKernel_dist_mul_im_rpow_from {a : ℝ} (ha : 1 < a) (ζ : ℍ) (t : ℝ) :
    ∫ w : ℍ, (greenKernel a (dist ζ w) : ℂ) * (w.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) =
      (ζ.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) *
        ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)⁻¹ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  set c : ℂ := (1 / 2 : ℂ) + t * Complex.I
  -- Use Cartesian `(x, y)` and the affine map `(x, y) ↦ (ζ.im * x + ζ.re, ζ.im * y)`.
  have hint_u : Integrable
      (fun u : ℍ ↦ (greenKernel a (dist UpperHalfPlane.I u) : ℂ) * (u.im : ℂ) ^ c) :=
    integrable_greenKernel_dist_mul_im_rpow ha t
  have hmeas_w : Measurable (fun w : ℍ ↦ (greenKernel a (dist ζ w) : ℂ) * (w.im : ℂ) ^ c) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_greenKernel ha0).comp (continuous_const.dist continuous_id).measurable)).mul
      ((Complex.continuous_ofReal.measurable.comp UpperHalfPlane.continuous_im.measurable).pow_const
        c)
  have hmeas_u : Measurable
      (fun u : ℍ ↦ (greenKernel a (dist UpperHalfPlane.I u) : ℂ) * (u.im : ℂ) ^ c) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_greenKernel ha0).comp (continuous_const.dist continuous_id).measurable)).mul
      ((Complex.continuous_ofReal.measurable.comp UpperHalfPlane.continuous_im.measurable).pow_const
        c)
  have hint_w : Integrable (fun w : ℍ ↦ (greenKernel a (dist ζ w) : ℂ) * (w.im : ℂ) ^ c) := by
    refine ⟨hmeas_w.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hmp := MeasureTheory.measurePreserving_smul (UpperHalfPlane.toPoint ζ) (volume : Measure ℍ)
    have hnorm_m : Measurable (fun w : ℍ ↦
        ENNReal.ofReal ‖(greenKernel a (dist ζ w) : ℂ) * (w.im : ℂ) ^ c‖) :=
      ENNReal.measurable_ofReal.comp hmeas_w.norm
    rw [← hmp.lintegral_comp hnorm_m]
    have hrew : ∀ u : ℍ,
        ENNReal.ofReal ‖(greenKernel a (dist ζ (UpperHalfPlane.toPoint ζ • u)) : ℂ) *
            ((UpperHalfPlane.toPoint ζ • u : ℍ).im : ℂ) ^ c‖ =
          ENNReal.ofReal (ζ.im ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖(greenKernel a (dist UpperHalfPlane.I u) : ℂ) * (u.im : ℂ) ^ c‖ := by
      intro u
      have hdist : dist ζ (UpperHalfPlane.toPoint ζ • u) = dist UpperHalfPlane.I u := by
        have h := (isometry_smul ℍ (UpperHalfPlane.toPoint ζ)).dist_eq UpperHalfPlane.I u
        rwa [UpperHalfPlane.toPoint_smul_I] at h
      rw [hdist, toPoint_smul_im, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow ζ.im_pos.le, ← mul_assoc,
        mul_comm ((greenKernel a (dist UpperHalfPlane.I u) : ℂ)), mul_assoc, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ζ.im_pos,
        ENNReal.ofReal_mul (rpow_nonneg ζ.im_pos.le _)]
      have hcre : c.re = 1 / 2 := by simp [c]
      rw [hcre]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_norm _).1 hint_u.hasFiniteIntegral)
  -- Express both integrals via `integral_upperHalfPlane` and apply affine substitution in `(x, y)`.
  rw [integral_upperHalfPlane hint_w]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      ((y ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
          ((greenKernel a (dist ζ (upperHalfPlaneOfProd (x, y))) : ℂ) *
            ((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ c) =
        (ζ.im : ℂ) ^ c * (ζ.im⁻¹ •
          ((((y / ζ.im) ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
            ((greenKernel a (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y / ζ.im))) : ℂ) *
              ((upperHalfPlaneOfProd (x, y / ζ.im)).im : ℂ) ^ c))) := by
    intro y (hy : 0 < y)
    have hmul := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ (greenKernel a (dist ζ (upperHalfPlaneOfProd (x + ζ.re, y))) : ℂ) *
          ((upperHalfPlaneOfProd (x + ζ.re, y)).im : ℂ) ^ c) ζ.im
    rw [abs_of_pos (inv_pos.2 ζ.im_pos), integral_add_right_eq_self
      (fun x : ℝ ↦ (greenKernel a (dist ζ (upperHalfPlaneOfProd (x, y))) : ℂ) *
          ((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ c) ζ.re] at hmul
    have hmul' :
        ∫ x : ℝ, (greenKernel a (dist ζ (upperHalfPlaneOfProd (x, y))) : ℂ) *
            ((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ c =
          ζ.im • ∫ x : ℝ, (greenKernel a (dist ζ (upperHalfPlaneOfProd (ζ.im * x + ζ.re, y))) : ℂ) *
            ((upperHalfPlaneOfProd (ζ.im * x + ζ.re, y)).im : ℂ) ^ c := by
      rw [hmul, smul_smul, mul_inv_cancel₀ ζ.im_pos.ne', one_smul]
    rw [hmul', ← integral_smul, ← integral_smul, ← integral_smul, ← integral_smul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hy' : 0 < y / ζ.im := div_pos hy ζ.im_pos
    have hpt : upperHalfPlaneOfProd (ζ.im * x + ζ.re, y) =
        UpperHalfPlane.toPoint ζ • upperHalfPlaneOfProd (x, y / ζ.im) := by
      apply UpperHalfPlane.coe_injective
      rw [UpperHalfPlane.coe_toPoint_smul]
      apply Complex.ext
      · simp [upperHalfPlaneOfProd_re hy, upperHalfPlaneOfProd_re hy',
          upperHalfPlaneOfProd_im hy']
      · simp [upperHalfPlaneOfProd_im hy, upperHalfPlaneOfProd_im hy',
          mul_div_cancel₀ _ ζ.im_pos.ne']
    have hdist : dist ζ (upperHalfPlaneOfProd (ζ.im * x + ζ.re, y)) =
        dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y / ζ.im)) := by
      rw [hpt]
      have h := (isometry_smul ℍ (UpperHalfPlane.toPoint ζ)).dist_eq UpperHalfPlane.I
        (upperHalfPlaneOfProd (x, y / ζ.im))
      rwa [UpperHalfPlane.toPoint_smul_I] at h
    dsimp only
    rw [hdist, upperHalfPlaneOfProd_im hy, upperHalfPlaneOfProd_im hy']
    have hy_eq : (y : ℂ) = (ζ.im : ℂ) * ((y / ζ.im : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ζ.im_pos.ne']
    rw [hy_eq, Complex.ofReal_mul_cpow ζ.im_pos.le]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_div]
    have hζne : (ζ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ζ.im_pos.ne'
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    field_simp [hζne, hyne]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, integral_smul]
  have houter' :
      ζ.im⁻¹ • ∫ y in Ioi (0 : ℝ),
          (((y / ζ.im) ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
            ((greenKernel a (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y / ζ.im))) : ℂ) *
              ((upperHalfPlaneOfProd (x, y / ζ.im)).im : ℂ) ^ c) =
        ∫ v in Ioi (0 : ℝ),
          ((v ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
            ((greenKernel a (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, v))) : ℂ) *
              ((upperHalfPlaneOfProd (x, v)).im : ℂ) ^ c) := by
    have hsub := integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (((y / ζ.im) ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
        ((greenKernel a (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y / ζ.im))) : ℂ) *
          ((upperHalfPlaneOfProd (x, y / ζ.im)).im : ℂ) ^ c))
      (0 : ℝ) ζ.im_pos
    simp only [mul_zero, mul_div_cancel_left₀ _ ζ.im_pos.ne'] at hsub
    exact hsub.symm
  rw [houter', ← integral_upperHalfPlane hint_u, integral_greenKernel_horocyclicTransform ha t]

/-- `w ↦ greenConv s a (dist I w)` is integrable on `ℍ` for `s, a > 1`. -/
theorem integrable_greenConv_dist {s a : ℝ} (hs : 1 < s) (ha : 1 < a) :
    Integrable (fun w : ℍ ↦ greenConv s a (dist UpperHalfPlane.I w)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hmeas : Measurable (fun w : ℍ ↦ greenConv s a (dist UpperHalfPlane.I w)) :=
    (continuous_greenConv hs ha).measurable.comp (continuous_const.dist continuous_id).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ greenConv_nonneg hs0 ha0 _)]
  have hmeas2 : Measurable (Function.uncurry fun w ζ : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
        greenKernel a (dist ζ w))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_greenKernel hs0).comp
        (continuous_const.dist continuous_snd).measurable).mul
        ((measurable_greenKernel ha0).comp (continuous_snd.dist continuous_fst).measurable))
  have hrew : ∀ w : ℍ,
      ENNReal.ofReal (greenConv s a (dist UpperHalfPlane.I w)) =
        ∫⁻ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w)) := by
    intro w
    rw [← integral_greenKernel_mul_greenKernel_eq_greenConv hs0 ha0 UpperHalfPlane.I w,
      ofReal_integral_eq_lintegral_ofReal
        (integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I w)
        (.of_forall fun _ ↦ mul_nonneg (greenKernel_nonneg hs0) (greenKernel_nonneg ha0))]
  simp_rw [hrew]
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner : ∀ ζ : ℍ,
      ∫⁻ w : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w)) =
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ)) *
          ENNReal.ofReal (a * (a - 1))⁻¹ := by
    intro ζ
    have h1 : ∀ w : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
        greenKernel a (dist ζ w)) =
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ)) *
          ENNReal.ofReal (greenKernel a (dist ζ w)) := fun w ↦
      ENNReal.ofReal_mul (greenKernel_nonneg hs0)
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_greenKernel_dist ha ζ)
        (.of_forall fun _ ↦ greenKernel_nonneg ha0),
      integral_greenKernel_dist ha ζ]
  simp_rw [hinner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ greenKernel_nonneg hs0)).1
      (integrable_greenKernel_dist hs UpperHalfPlane.I).hasFiniteIntegral)
    ENNReal.ofReal_lt_top

/-- `w ↦ (greenConv s a (dist I w) : ℂ) * (w.im : ℂ)^(1/2 + it)` is integrable on `ℍ`. -/
theorem integrable_greenConv_dist_mul_im_rpow {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (t : ℝ) :
    Integrable (fun w : ℍ ↦ (greenConv s a (dist UpperHalfPlane.I w) : ℂ) *
      (w.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  set c : ℂ := (1 / 2 : ℂ) + t * Complex.I
  have hcre : c.re = 1 / 2 := by simp [c]
  have hmeas : Measurable (fun w : ℍ ↦ (greenConv s a (dist UpperHalfPlane.I w) : ℂ) *
      (w.im : ℂ) ^ c) :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_greenConv hs ha).measurable.comp
        (continuous_const.dist continuous_id).measurable)).mul
      ((Complex.continuous_ofReal.measurable.comp UpperHalfPlane.continuous_im.measurable).pow_const
        c)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : ∀ w : ℍ,
      ENNReal.ofReal ‖(greenConv s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c‖ =
        ∫⁻ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w) * w.im ^ (1 / 2 : ℝ)) := by
    intro w
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenConv_nonneg hs0 ha0 _),
      Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, hcre,
      ← integral_greenKernel_mul_greenKernel_eq_greenConv hs0 ha0 UpperHalfPlane.I w,
      ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I w).mul_const _)
        (.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (greenKernel_nonneg hs0) (greenKernel_nonneg ha0))
            (rpow_nonneg w.im_pos.le _))]
  simp_rw [hnorm]
  have hmeas2 : Measurable (Function.uncurry fun w ζ : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
        greenKernel a (dist ζ w) * w.im ^ (1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_greenKernel hs0).comp
        (continuous_const.dist continuous_snd).measurable).mul
        ((measurable_greenKernel ha0).comp (continuous_snd.dist continuous_fst).measurable)).mul
        ((UpperHalfPlane.continuous_im.comp continuous_fst).measurable.pow_const (1 / 2 : ℝ)))
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  set Ia : ℝ≥0∞ := ∫⁻ u : ℍ, ENNReal.ofReal
    (greenKernel a (dist UpperHalfPlane.I u) * u.im ^ (1 / 2 : ℝ))
  have hIa_lt : Ia < ⊤ := by
    have h0 := integrable_greenKernel_dist_mul_im_rpow ha 0
    have hfin := (hasFiniteIntegral_iff_norm _).1 h0.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun u ↦ ?_
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenKernel_nonneg ha0),
      Complex.norm_cpow_eq_rpow_re_of_pos u.im_pos]
    simp
  have hinner : ∀ ζ : ℍ,
      ∫⁻ w : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w) * w.im ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) * ζ.im ^ (1 / 2 : ℝ)) * Ia := by
    intro ζ
    have hmp := MeasureTheory.measurePreserving_smul (UpperHalfPlane.toPoint ζ) (volume : Measure ℍ)
    have hmw : Measurable (fun w : ℍ ↦
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w) * w.im ^ (1 / 2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_greenKernel ha0).comp
          (continuous_const.dist continuous_id).measurable)).mul
          (UpperHalfPlane.continuous_im.measurable.pow_const (1 / 2 : ℝ)))
    rw [← hmp.lintegral_comp hmw]
    have hrew : ∀ u : ℍ,
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) *
            greenKernel a (dist ζ (UpperHalfPlane.toPoint ζ • u)) *
            (UpperHalfPlane.toPoint ζ • u : ℍ).im ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) * ζ.im ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (greenKernel a (dist UpperHalfPlane.I u) * u.im ^ (1 / 2 : ℝ)) := by
      intro u
      have hdist : dist ζ (UpperHalfPlane.toPoint ζ • u) = dist UpperHalfPlane.I u := by
        have h := (isometry_smul ℍ (UpperHalfPlane.toPoint ζ)).dist_eq UpperHalfPlane.I u
        rwa [UpperHalfPlane.toPoint_smul_I] at h
      rw [hdist, toPoint_smul_im, Real.mul_rpow ζ.im_pos.le u.im_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg (greenKernel_nonneg hs0) (rpow_nonneg ζ.im_pos.le _))]
      congr 1
      ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hinner]
  rw [lintegral_mul_const' _ _ hIa_lt.ne]
  have hIs_lt :
      ∫⁻ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) * ζ.im ^ (1 / 2 : ℝ)) <
        ⊤ := by
    have h0 := integrable_greenKernel_dist_mul_im_rpow hs 0
    have hfin := (hasFiniteIntegral_iff_norm _).1 h0.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun u ↦ ?_
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenKernel_nonneg hs0),
      Complex.norm_cpow_eq_rpow_re_of_pos u.im_pos]
    simp
  exact ENNReal.mul_lt_top hIs_lt hIa_lt

/-- Horocyclic transform of `greenConv s a`:
`∫ w : ℍ, greenConv s a (dist I w) * (w.im)^(1/2 + it)` equals
`((t^2 + (s - 1/2)^2)(t^2 + (a - 1/2)^2))⁻¹`. -/
theorem integral_greenConv_horocyclicTransform {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (t : ℝ) :
    ∫ w : ℍ, (greenConv s a (dist UpperHalfPlane.I w) : ℂ) *
        (w.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) =
      (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
        ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2))⁻¹ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  set c : ℂ := (1 / 2 : ℂ) + t * Complex.I
  have hcre : c.re = 1 / 2 := by simp [c]
  -- Expand `greenConv` and apply Fubini on `ℍ × ℍ`.
  have hprod_int : Integrable (Function.uncurry fun w ζ : ℍ ↦
      ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
        (w.im : ℂ) ^ c) (volume.prod volume) := by
    have hmeas : Measurable (Function.uncurry fun w ζ : ℍ ↦
        ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
          (w.im : ℂ) ^ c) :=
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_greenKernel hs0).comp
          (continuous_const.dist continuous_snd).measurable).mul
          ((measurable_greenKernel ha0).comp
            (continuous_snd.dist continuous_fst).measurable))).mul
        ((Complex.continuous_ofReal.measurable.comp
          (UpperHalfPlane.continuous_im.comp continuous_fst).measurable).pow_const c)
    have hmeas_norm : Measurable (fun p : ℍ × ℍ ↦
        ENNReal.ofReal ‖Function.uncurry (fun w ζ : ℍ ↦
          ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
            (w.im : ℂ) ^ c) p‖) :=
      ENNReal.measurable_ofReal.comp hmeas.norm
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hmeas_norm.aemeasurable]
    have hrew : ∀ w : ℍ,
        ∫⁻ ζ : ℍ, ENNReal.ofReal
            ‖((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
              (w.im : ℂ) ^ c‖ =
          ENNReal.ofReal ‖(greenConv s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c‖ := by
      intro w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenConv_nonneg hs0 ha0 _),
        Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, hcre,
        ← integral_greenKernel_mul_greenKernel_eq_greenConv hs0 ha0 UpperHalfPlane.I w,
        ← integral_mul_const,
        ofReal_integral_eq_lintegral_ofReal
          ((integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I w).mul_const _)
          (.of_forall fun _ ↦ mul_nonneg (mul_nonneg (greenKernel_nonneg hs0)
            (greenKernel_nonneg ha0)) (rpow_nonneg w.im_pos.le _))]
      refine lintegral_congr fun ζ ↦ ?_
      congr 1
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg hs0) (greenKernel_nonneg ha0)),
        Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, hcre]
    simp_rw [Function.uncurry_apply_pair, hrew]
    exact (hasFiniteIntegral_iff_norm _).1
      (integrable_greenConv_dist_mul_im_rpow hs ha t).hasFiniteIntegral
  have h1 :
      ∫ w : ℍ, (greenConv s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c =
        ∫ w : ℍ, ∫ ζ : ℍ,
          ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
            (w.im : ℂ) ^ c := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [← integral_greenKernel_mul_greenKernel_eq_greenConv hs0 ha0 UpperHalfPlane.I w]
    have hof : ((∫ ζ : ℍ, greenKernel s (dist UpperHalfPlane.I ζ) *
        greenKernel a (dist ζ w) : ℝ) : ℂ) =
        ∫ ζ : ℍ, ((greenKernel s (dist UpperHalfPlane.I ζ) *
          greenKernel a (dist ζ w) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm
        (integrable_greenKernel_mul_greenKernel hs ha UpperHalfPlane.I w)).symm
    rw [hof, ← integral_mul_const]
  rw [h1, integral_integral_swap hprod_int]
  have hinner : ∀ ζ : ℍ,
      ∫ w : ℍ, ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
          (w.im : ℂ) ^ c =
        ((greenKernel s (dist UpperHalfPlane.I ζ) : ℂ) * (ζ.im : ℂ) ^ c) *
          ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)⁻¹ := by
    intro ζ
    have hrew : (fun w : ℍ ↦
        ((greenKernel s (dist UpperHalfPlane.I ζ) * greenKernel a (dist ζ w) : ℝ) : ℂ) *
          (w.im : ℂ) ^ c) =
        fun w : ℍ ↦ (greenKernel s (dist UpperHalfPlane.I ζ) : ℂ) *
          ((greenKernel a (dist ζ w) : ℂ) * (w.im : ℂ) ^ c) := by
      ext w; push_cast; ring
    rw [hrew, integral_const_mul, integral_greenKernel_dist_mul_im_rpow_from ha ζ t]
    ring
  simp_rw [hinner]
  rw [integral_mul_const, integral_greenKernel_horocyclicTransform hs t, mul_inv]


/-! ### 5. Main Theorem: Pointwise Resolvent Identity -/

/-- **Pointwise Resolvent Identity for the Hyperbolic Green Kernel** (Selberg 1956; Hejhal Vol. 1
Ch. 1–2; Iwaniec §1.8–1.9): for all `s, a > 1` with `s ≠ a` and all `z, w ∈ ℍ`,
`∫ ζ : ℍ, G_s(d(z, ζ)) * G_a(d(ζ, w)) = greenDiff s a (d(z, w)) / (a(a - 1) - s(s - 1))`. -/
theorem integral_greenKernel_mul_greenKernel {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (hsa : s ≠ a)
    (z w : ℍ) :
    ∫ ζ : ℍ, greenKernel s (dist z ζ) * greenKernel a (dist ζ w) =
      greenDiff s a (dist z w) / (a * (a - 1) - s * (s - 1)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hden : a * (a - 1) - s * (s - 1) ≠ 0 := by
    have hfac : a * (a - 1) - s * (s - 1) = (a - s) * (a + s - 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.2 hsa.symm) (by linarith)
  rw [integral_greenKernel_mul_greenKernel_eq_greenConv hs0 ha0 z w]
  set h : ℝ → ℝ := fun ρ ↦
    greenConv s a ρ - greenDiff s a ρ / (a * (a - 1) - s * (s - 1))
  have hh_cont : ContinuousOn h (Ici (0 : ℝ)) :=
    (continuous_greenConv hs ha).continuousOn.sub
      ((continuousOn_greenDiff hs0 ha0).div_const _)
  have hdiff_ae : (fun w : ℍ ↦ greenDiff s a (dist UpperHalfPlane.I w)) =ᵐ[volume]
      fun w : ℍ ↦ greenKernel s (dist UpperHalfPlane.I w) -
        greenKernel a (dist UpperHalfPlane.I w) := by
    filter_upwards [ae_ne_upperHalfPlane UpperHalfPlane.I] with w hw
    exact greenDiff_of_ne_zero (dist_pos.2 hw.symm).ne'
  have hdiff_int : Integrable (fun w : ℍ ↦ greenDiff s a (dist UpperHalfPlane.I w)) :=
    ((integrable_greenKernel_dist hs UpperHalfPlane.I).sub
      (integrable_greenKernel_dist ha UpperHalfPlane.I)).congr hdiff_ae.symm
  have hh_int : Integrable (fun w : ℍ ↦ h (dist UpperHalfPlane.I w)) :=
    (integrable_greenConv_dist hs ha).sub (hdiff_int.div_const _)
  have hc0 : (1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hdiff_im_int : Integrable
      (fun w : ℍ ↦ greenDiff s a (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) := by
    have hs_im : Integrable (fun w : ℍ ↦
        greenKernel s (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) := by
      have h0 := (integrable_greenKernel_dist_mul_im_rpow hs 0).re
      refine h0.congr (.of_forall fun w ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex, hc0, ← Complex.ofReal_cpow w.im_pos.le, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have ha_im : Integrable (fun w : ℍ ↦
        greenKernel a (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) := by
      have h0 := (integrable_greenKernel_dist_mul_im_rpow ha 0).re
      refine h0.congr (.of_forall fun w ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex, hc0, ← Complex.ofReal_cpow w.im_pos.le, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    refine (hs_im.sub ha_im).congr ?_
    filter_upwards [hdiff_ae] with w hw
    dsimp only [Pi.sub_apply]
    rw [hw, sub_mul]
  have hh_im_int : Integrable (fun w : ℍ ↦ h (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) := by
    have hconv_im : Integrable (fun w : ℍ ↦
        greenConv s a (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) := by
      have h0 := (integrable_greenConv_dist_mul_im_rpow hs ha 0).re
      refine h0.congr (.of_forall fun w ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex, hc0, ← Complex.ofReal_cpow w.im_pos.le, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hrew : (fun w : ℍ ↦ h (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) =
        fun w : ℍ ↦ greenConv s a (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ) -
          (greenDiff s a (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)) /
            (a * (a - 1) - s * (s - 1)) := by
      ext w; dsimp only [h]; ring
    rw [hrew]
    exact hconv_im.sub (hdiff_im_int.div_const _)
  have hHT : ∀ t : ℝ,
      ∫ w : ℍ, (h (dist UpperHalfPlane.I w) : ℂ) *
        (w.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) = 0 := by
    intro t
    set c : ℂ := (1 / 2 : ℂ) + t * Complex.I
    have hdiff_c_ae :
        (fun w : ℍ ↦ (greenDiff s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) =ᵐ[volume]
          fun w : ℍ ↦ (greenKernel s (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c -
            (greenKernel a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c := by
      filter_upwards [hdiff_ae] with w hw
      rw [hw]
      push_cast
      ring
    have hdiff_c_int : Integrable (fun w : ℍ ↦
        (greenDiff s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) :=
      ((integrable_greenKernel_dist_mul_im_rpow hs t).sub
        (integrable_greenKernel_dist_mul_im_rpow ha t)).congr hdiff_c_ae.symm
    have hrew : (fun w : ℍ ↦ (h (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) =
        fun w : ℍ ↦ (greenConv s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c -
          ((greenDiff s a (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) /
            ((a * (a - 1) - s * (s - 1) : ℝ) : ℂ) := by
      ext w; dsimp only [h]; push_cast; ring
    rw [hrew, integral_sub (integrable_greenConv_dist_mul_im_rpow hs ha t)
        (hdiff_c_int.div_const _),
      integral_div, integral_congr_ae hdiff_c_ae,
      integral_sub (integrable_greenKernel_dist_mul_im_rpow hs t)
        (integrable_greenKernel_dist_mul_im_rpow ha t),
      integral_greenConv_horocyclicTransform hs ha t,
      integral_greenKernel_horocyclicTransform hs t,
      integral_greenKernel_horocyclicTransform ha t]
    have hdenC : ((a * (a - 1) - s * (s - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hden
    have hne_s : (t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.one_re,
        Complex.div_ofNat_re, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im] at hre
      nlinarith [mul_self_nonneg t, mul_self_nonneg (s - 1 / 2)]
    have hne_a : (t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.one_re,
        Complex.div_ofNat_re, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im] at hre
      nlinarith [mul_self_nonneg t, mul_self_nonneg (a - 1 / 2)]
    have hne_prod : ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
        ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2) ≠ 0 := mul_ne_zero hne_s hne_a
    rw [sub_eq_zero, eq_div_iff hdenC]
    apply mul_left_cancel₀ hne_prod
    have hs_inv : ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
        ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne_s
    have ha_inv : ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2) *
        ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne_a
    have hmul_inv : (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
        ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)) *
        (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
          ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hne_prod
    have hstep :
        (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) * ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)) *
          (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2)⁻¹ - ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)⁻¹) =
          ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2) - ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) := by
      calc _ = ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2) *
            (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) * ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2)⁻¹) -
            ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) *
              (((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2) * ((t : ℂ) ^ 2 + ((a : ℂ) - 1 / 2) ^ 2)⁻¹) :=
            by ring
        _ = _ := by rw [hs_inv, ha_inv, mul_one, mul_one]
    rw [← mul_assoc, hmul_inv, one_mul, hstep]
    push_cast
    ring
  have h0 := eq_zero_of_horocyclicTransform_eq_zero hh_cont hh_int hh_im_int hHT (dist z w)
    dist_nonneg
  exact sub_eq_zero.1 h0

end PaperLib.NumberTheory.SelbergZeta
