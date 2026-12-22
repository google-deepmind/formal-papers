/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.InformationTheory.Renyi.HellingerMidpoint
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.GradientFlow.GeodesicConvex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Unique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Talagrand's Quadratic Transport-Entropy Inequality for Strongly Log-Concave Measures

This module proves Talagrand's quadratic transportation-entropy inequality `T₂(κ⁻¹)` for
`κ`-strongly log-concave Borel probability measures `MeasureTheory.logConcaveMeasure V`
(`0 < κ`, `StrongConvexOn Set.univ κ V`) on any finite-dimensional real inner product space `E`,
via Otto--Villani displacement-convexity interpolation along unique quadratic Wasserstein
geodesics. It also derives the order-`1 / 2` Rényi--Wasserstein Hellinger-midpoint transport
bound between two `κ`-strongly log-concave measures, and establishes exact quadratic shift
saturation and sharpness of the constant `κ⁻¹`.

## Main declarations

* `MeasureTheory.StrongConvexOn.hasQuadraticTransportEntropy_logConcaveMeasure`: Talagrand's
  inequality `InformationTheory.HasQuadraticTransportEntropy (logConcaveMeasure V) κ⁻¹` for
  every `κ`-strongly convex potential `V : E → ℝ` (`0 < κ`).
* `MeasureTheory.StrongConvexOn.wassersteinEDist_sq_le_renyiDiv_half`,
  `MeasureTheory.StrongConvexOn.wassersteinEDist_toReal_sq_le_renyiDiv_half`: quadratic
  `2`-Wasserstein bound by `(4 / κ) * D_{1/2}(ρ₁ ‖ ρ₂)` for pairs of `κ`-strongly log-concave
  measures via the Hellinger midpoint measure.
* `MeasureTheory.hasQuadraticTransportEntropy_logConcaveMeasure_quadratic`,
  `MeasureTheory.wassersteinEDist_sq_eq_klDiv_logConcaveMeasure_quadratic`,
  `MeasureTheory.not_hasQuadraticTransportEntropy_logConcaveMeasure_quadratic`,
  `MeasureTheory.hasQuadraticTransportEntropy_logConcaveMeasure_quadratic_iff`: exact quadratic
  Gaussian witness, shifted-quadratic equality saturation, and sharpness characterization
  `κ⁻¹ ≤ c` on every nontrivial space `E`.

## References

* Zhuoer Shen, *A statistical theory for blind denoising: minimax estimation of the noise level
  from a single sample*, arXiv:2609.33008 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_rexp_neg_mul_norm_sq_talagrand {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : Integrable (fun x : E ↦
      Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hc.norm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
  simp [Complex.mul_re, ← Complex.ofReal_pow]

private lemma neZero_volume_talagrand : NeZero (volume : Measure E) :=
  ⟨fun h ↦ absurd (Metric.measure_ball_pos (volume : Measure E) 0 one_pos) (by simp [h])⟩

private lemma logConcaveMeasure_eq_tilted (V : E → ℝ) :
    logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
  ext s hs
  rw [logConcaveMeasure_def, withDensity_apply _ hs, tilted_apply' _ _ hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [logConcaveDensity_apply, logConcavePartition_def, div_eq_inv_mul]

private lemma StrongConvexOn.hasFiniteMoment_two_of_klDiv_ne_top {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {μ : Measure E} [IsProbabilityMeasure μ]
    (hkl : klDiv μ (logConcaveMeasure V) ≠ ∞) :
    TauCeti.HasFiniteMoment 2 μ := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hV.exists_gaussian_envelope_logConcaveDensity hκ
  have hρ_prob := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hint_exp : Integrable (fun x : E ↦ Real.exp ((α / 2) * ‖x‖ ^ 2))
      (logConcaveMeasure V) := by
    rw [logConcaveMeasure_def, integrable_withDensity_iff
      hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom : Integrable (fun x : E ↦ C * Real.exp (-(α / 2) * ‖x‖ ^ 2)) volume :=
      (integrable_rexp_neg_mul_norm_sq_talagrand (half_pos hα)).const_mul C
    have hcont : Continuous (fun x : E ↦ Real.exp ((α / 2) * ‖x‖ ^ 2) * logConcaveDensity V x) :=
      (Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : E ↦ α / 2).mul (continuous_norm.pow 2))).mul
          hV.continuous_logConcaveDensity
    have haesm : AEStronglyMeasurable (fun x : E ↦
        Real.exp ((α / 2) * ‖x‖ ^ 2) * (ENNReal.ofReal (logConcaveDensity V x)).toReal) volume :=
      hcont.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ x).le])
    refine hdom.mono' haesm (ae_of_all _ fun x ↦ ?_)
    have hd_pos : 0 < logConcaveDensity V x := hV.logConcaveDensity_pos hκ x
    rw [ENNReal.toReal_ofReal hd_pos.le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hd_pos.le)]
    calc Real.exp ((α / 2) * ‖x‖ ^ 2) * logConcaveDensity V x
        ≤ Real.exp ((α / 2) * ‖x‖ ^ 2) * (C * Real.exp (-α * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound x) (Real.exp_pos _).le
      _ = C * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  let M : ℝ := ∫ x : E, Real.exp ((α / 2) * ‖x‖ ^ 2) ∂(logConcaveMeasure V)
  let f : ℕ → E → ℝ := fun n x ↦ min ((α / 2) * ‖x‖ ^ 2) (n : ℝ)
  have hf_cont : ∀ n : ℕ, Continuous (f n) :=
    fun n ↦ (continuous_const.mul (continuous_norm.pow 2)).min continuous_const
  have hf_nn : ∀ (n : ℕ) (x : E), 0 ≤ f n x :=
    fun n x ↦ le_min (mul_nonneg (half_pos hα).le (sq_nonneg _)) (Nat.cast_nonneg n)
  have hbound_n : ∀ n : ℕ, ∫⁻ x : E, ENNReal.ofReal (f n x) ∂μ ≤
      ENNReal.ofReal ((klDiv μ (logConcaveMeasure V)).toReal + Real.log M) := by
    intro n
    have hf_intμ : Integrable (f n) μ :=
      (integrable_const (n : ℝ)).mono' (hf_cont n).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hf_nn n x)]; exact min_le_right _ _)
    have hf_exp_intρ : Integrable (fun x : E ↦ Real.exp (f n x)) (logConcaveMeasure V) :=
      hint_exp.mono' (Real.continuous_exp.comp (hf_cont n)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (min_le_left _ _))
    have hlog_le : Real.log (∫ x : E, Real.exp (f n x) ∂(logConcaveMeasure V)) ≤ Real.log M :=
      Real.log_le_log (integral_exp_pos hf_exp_intρ)
        (integral_mono hf_exp_intρ hint_exp fun x ↦ Real.exp_le_exp.mpr (min_le_left _ _))
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_intμ hf_exp_intρ
    rw [← ENNReal.ofReal_toReal hkl] at hdv
    have hdv_real :
        ∫ x : E, f n x ∂μ - Real.log (∫ x : E, Real.exp (f n x) ∂(logConcaveMeasure V)) ≤
          (klDiv μ (logConcaveMeasure V)).toReal :=
      (le_total _ 0).elim (fun h ↦ h.trans ENNReal.toReal_nonneg)
        fun _ ↦ (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hdv
    rw [← ofReal_integral_eq_lintegral_ofReal hf_intμ (ae_of_all _ (hf_nn n))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlin_sup : ∫⁻ x : E, ENNReal.ofReal ((α / 2) * ‖x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((klDiv μ (logConcaveMeasure V)).toReal + Real.log M) := by
    have hiSup : (fun x : E ↦ ⨆ n : ℕ, ENNReal.ofReal (f n x)) =
        fun x : E ↦ ENNReal.ofReal ((α / 2) * ‖x‖ ^ 2) := by
      ext x
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ((α / 2) * ‖x‖ ^ 2)
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN))
    rw [← hiSup, lintegral_iSup (fun n ↦ (hf_cont n).measurable.ennreal_ofReal)
      fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hmn))]
    exact iSup_le hbound_n
  have hrew : (fun x : E ↦ ENNReal.ofReal ((α / 2) * ‖x‖ ^ 2)) =
      fun x : E ↦ ENNReal.ofReal (α / 2) * edist (0 : E) x ^ (2 : ℝ≥0∞).toReal := by
    ext x
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_dist, dist_zero_left,
      ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_mul (half_pos hα).le]
  rw [hrew, lintegral_const_mul _ (measurable_edist_right.pow_const _)] at hlin_sup
  have hfin : ∫⁻ x : E, edist (0 : E) x ^ (2 : ℝ≥0∞).toReal ∂μ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hα)).ne'] at hlin_sup
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hlin_sup)
  exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
    ENNReal.ofNat_ne_top 0 μ).mpr hfin

private lemma StrongConvexOn.integrable_potential_of_klDiv_ne_top {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {μ : Measure E} [IsProbabilityMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 2 μ) (hkl : klDiv μ (logConcaveMeasure V) ≠ ∞) :
    Integrable V μ := by
  have hvol_ne0 : NeZero (volume : Measure E) := neZero_volume_talagrand
  obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
  obtain ⟨hμρ, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hμ_vol : μ ≪ volume := hμρ.trans (logConcaveMeasure_absolutelyContinuous_volume V)
  let γ₀ : Measure E := (volume : Measure E).tilted (fun x : E ↦ -‖x‖ ^ 2)
  have hγ₀_exp : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    simpa using integrable_rexp_neg_mul_norm_sq_talagrand (E := E) one_pos
  have hγ₀_prob : IsProbabilityMeasure γ₀ := isProbabilityMeasure_tilted hγ₀_exp
  have hvol_γ₀ : volume ≪ γ₀ := by
    have hγ₀_wd : γ₀ = volume.withDensity fun x : E ↦ ENNReal.ofReal
        (Real.exp (-‖x‖ ^ 2) / ∫ z : E, Real.exp (-‖z‖ ^ 2) ∂volume) := by
      ext s hs; rw [tilted_apply' _ _ hs, withDensity_apply _ hs]
    rw [hγ₀_wd]
    exact withDensity_absolutelyContinuous' ((Real.continuous_exp.comp
      (continuous_norm.pow 2).neg).div_const _).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr
        (div_pos (Real.exp_pos _) (integral_exp_pos hγ₀_exp))).ne')
  have hμγ₀ : μ ≪ γ₀ := hμ_vol.trans hvol_γ₀
  have h1 : llr μ (logConcaveMeasure V) =ᵐ[μ] fun x ↦
      V x + Real.log (∫ z : E, Real.exp (-V z) ∂volume) + llr μ volume x := by
    rw [logConcaveMeasure_eq_tilted V]
    filter_upwards [llr_tilted_right hμ_vol (hV.integrable_exp_neg hκ)] with x hx; simpa using hx
  have h2 : llr μ γ₀ =ᵐ[μ] fun x ↦
      ‖x‖ ^ 2 + Real.log (∫ z : E, Real.exp (-‖z‖ ^ 2) ∂volume) + llr μ volume x := by
    filter_upwards [llr_tilted_right hμ_vol hγ₀_exp] with x hx; simpa using hx
  let C₀ : ℝ := Real.log (∫ z : E, Real.exp (-‖z‖ ^ 2) ∂volume) -
    Real.log (∫ z : E, Real.exp (-V z) ∂volume)
  have hV_le : ∀ᵐ x ∂μ,
      V x ≤ llr μ (logConcaveMeasure V) x + max (-llr μ γ₀ x) 0 + ‖x‖ ^ 2 + C₀ := by
    filter_upwards [h1, h2] with x hx1 hx2; linarith [le_max_left (-llr μ γ₀ x) 0]
  have hneg_llr_lint : ∫⁻ x : E, ENNReal.ofReal (max (-llr μ γ₀ x) 0) ∂μ ≤ 1 := by
    calc ∫⁻ x : E, ENNReal.ofReal (max (-llr μ γ₀ x) 0) ∂μ
        = ∫⁻ x : E, ENNReal.ofReal (max (-llr μ γ₀ x) 0) ∂(γ₀.withDensity (μ.rnDeriv γ₀)) := by
            rw [Measure.withDensity_rnDeriv_eq μ γ₀ hμγ₀]
      _ = ∫⁻ x : E, μ.rnDeriv γ₀ x * ENNReal.ofReal (max (-llr μ γ₀ x) 0) ∂γ₀ :=
            lintegral_withDensity_eq_lintegral_mul γ₀ (Measure.measurable_rnDeriv μ γ₀)
              ((measurable_llr μ γ₀).neg.max measurable_const).ennreal_ofReal
      _ ≤ ∫⁻ _ : E, (1 : ℝ≥0∞) ∂γ₀ := by
            refine lintegral_mono_ae ?_
            filter_upwards [Measure.rnDeriv_lt_top μ γ₀] with x hx_lt
            set u : ℝ := (μ.rnDeriv γ₀ x).toReal
            have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
            rw [(ENNReal.ofReal_toReal hx_lt.ne).symm, llr_def, ← ENNReal.ofReal_mul hu_nn,
              ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
            · simp [← hu0]
            · rcases le_or_gt 1 u with hu1 | hu1
              · rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg hu1)), mul_zero]
                exact zero_le_one
              · rw [max_eq_left (neg_nonneg.mpr (Real.log_nonpos hu_nn hu1.le))]
                have hinv : Real.log u⁻¹ ≤ u⁻¹ - 1 :=
                  Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
                rw [Real.log_inv] at hinv
                have hmul := mul_le_mul_of_nonneg_left hinv hu_nn
                rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul; linarith
      _ = 1 := by simp
  have hneg_llr_int : Integrable (fun x : E ↦ max (-llr μ γ₀ x) 0) μ :=
    ⟨((measurable_llr μ γ₀).neg.max measurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr
        (hneg_llr_lint.trans_lt ENNReal.one_lt_top)⟩
  have hsq_int : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hmom.memLp_id
  let G : E → ℝ := fun x ↦ llr μ (logConcaveMeasure V) x + max (-llr μ γ₀ x) 0 + ‖x‖ ^ 2 + C₀
  have hG_int : Integrable G μ :=
    ((hllr_int.add hneg_llr_int).add hsq_int).add (integrable_const C₀)
  refine ((integrable_const |V x₀|).add hG_int.norm).mono'
    hV.continuous_of_univ.aestronglyMeasurable ?_
  filter_upwards [hV_le] with x hx
  have hmin : V x₀ ≤ V x := hx₀ (mem_univ x)
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hmin, neg_abs_le (V x₀), abs_nonneg (G x)],
    by linarith [le_abs_self (G x), abs_nonneg (V x₀)]⟩

private lemma StrongConvexOn.integrable_potential_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    Integrable V (logConcaveMeasure V) := by
  obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
  have hρ_prob : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hsub_int : Integrable (fun x : E ↦ V x - V x₀) (logConcaveMeasure V) := by
    rw [logConcaveMeasure_def, integrable_withDensity_iff
      hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let K : ℝ := (logConcavePartition V)⁻¹ * Real.exp (-V x₀) * 2
    have hdom : Integrable (fun x : E ↦ K * Real.exp (-(κ / 4) * ‖x - x₀‖ ^ 2)) volume :=
      ((integrable_rexp_neg_mul_norm_sq_talagrand (by positivity)).comp_sub_right x₀).const_mul K
    have hcont : Continuous (fun x : E ↦ (V x - V x₀) * logConcaveDensity V x) :=
      (hV.continuous_of_univ.sub continuous_const).mul hV.continuous_logConcaveDensity
    have haesm : AEStronglyMeasurable (fun x : E ↦
        (V x - V x₀) * (ENNReal.ofReal (logConcaveDensity V x)).toReal) volume :=
      hcont.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ x).le])
    refine hdom.mono' haesm (ae_of_all _ fun x ↦ ?_)
    have hZ_pos : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ
    have hd_pos : 0 < logConcaveDensity V x := hV.logConcaveDensity_pos hκ x
    have hV_ge : V x₀ + (κ / 2) * ‖x - x₀‖ ^ 2 ≤ V x := hV.le_of_isMinOn_univ hx₀ x
    rw [ENNReal.toReal_ofReal hd_pos.le,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hx₀ (mem_univ x))) hd_pos.le)]
    have hexp_half : V x - V x₀ ≤ 2 * Real.exp ((V x - V x₀) / 2) := by
      linarith [Real.add_one_le_exp ((V x - V x₀) / 2)]
    have hmul_exp :
        (V x - V x₀) * Real.exp (-(V x - V x₀)) ≤ 2 * Real.exp (-(κ / 4) * ‖x - x₀‖ ^ 2) :=
      calc (V x - V x₀) * Real.exp (-(V x - V x₀))
          ≤ 2 * Real.exp ((V x - V x₀) / 2) * Real.exp (-(V x - V x₀)) :=
            mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
        _ = 2 * Real.exp (-((V x - V x₀) / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-(κ / 4) * ‖x - x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hV_ge])) zero_le_two
    calc (V x - V x₀) * logConcaveDensity V x
        = (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
            ((V x - V x₀) * Real.exp (-(V x - V x₀))) := by
          rw [logConcaveDensity_apply, show -V x = -V x₀ + -(V x - V x₀) by ring, Real.exp_add]
          ring
      _ ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
            (2 * Real.exp (-(κ / 4) * ‖x - x₀‖ ^ 2)) := mul_le_mul_of_nonneg_left hmul_exp
          (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le)
      _ = K * Real.exp (-(κ / 4) * ‖x - x₀‖ ^ 2) := by ring
  exact (hsub_int.add (integrable_const (V x₀))).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)

private lemma convexOn_mccann_mul_log (d : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun s : ℝ ↦ s ^ d * ((s ^ d)⁻¹ * Real.log (s ^ d)⁻¹)) ∧
      AntitoneOn (fun s : ℝ ↦ s ^ d * ((s ^ d)⁻¹ * Real.log (s ^ d)⁻¹)) (Ioi 0) := by
  have heq : EqOn (fun s : ℝ ↦ s ^ d * ((s ^ d)⁻¹ * Real.log (s ^ d)⁻¹))
      (fun s : ℝ ↦ -(d : ℝ) * Real.log s) (Ioi 0) := fun s hs ↦ by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hs d).ne', one_mul, Real.log_inv, Real.log_pow]
    ring
  have hconv_g : ConvexOn ℝ (Ioi 0) (fun s : ℝ ↦ -(d : ℝ) * Real.log s) :=
    (strictConcaveOn_log_Ioi.concaveOn.neg.smul (Nat.cast_nonneg d)).congr fun s _ ↦ by
      simp only [Pi.neg_apply, smul_eq_mul, mul_neg, neg_mul]
  refine ⟨hconv_g.congr heq.symm, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
  rw [heq hs₁, heq hs₂]
  have hlog : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs₁ h12
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma klDiv_logConcaveMeasure_eq_add_potentialEnergy {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {μ : Measure E}
    [IsProbabilityMeasure μ] (hVμ : Integrable V μ) :
    (klDiv μ (logConcaveMeasure V) : EReal) = TauCeti.boltzmannEntropy volume μ +
      TauCeti.potentialEnergy V μ + ((Real.log (logConcavePartition V) : ℝ) : EReal) := by
  have hvol_ne0 : NeZero (volume : Measure E) := neZero_volume_talagrand
  rw [logConcaveMeasure_eq_tilted V,
    TauCeti.klDiv_tilted_eq_boltzmannEntropy (hV.integrable_exp_neg hκ) hVμ.neg,
    TauCeti.potentialEnergy_of_integrable hVμ, probReal_univ, one_mul, integral_neg,
    ← logConcavePartition_def]
  induction TauCeti.boltzmannEntropy volume μ using EReal.rec with
  | bot => simp
  | top => simp [← EReal.coe_one]
  | coe r => norm_cast; ring

private lemma add_ereal_ne_top_ne_bot {a b : EReal}
    (ha1 : a ≠ ⊤) (ha2 : a ≠ ⊥) (hb1 : b ≠ ⊤) (hb2 : b ≠ ⊥) :
    a + b ≠ ⊤ ∧ a + b ≠ ⊥ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_add, EReal.coe_ne_top, EReal.coe_ne_bot]

private lemma le_of_add_coe_le_add_coe {a b : EReal} {c : ℝ}
    (ha1 : a ≠ ⊤) (ha2 : a ≠ ⊥) (hb1 : b ≠ ⊤) (hb2 : b ≠ ⊥)
    (h : a + (c : EReal) ≤ b + (c : EReal)) : a ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_add, EReal.coe_le_coe_iff]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma wassersteinSpace_mk_coe {p : ℝ≥0∞} {μ : Measure E} [IsProbabilityMeasure μ]
    (hm : TauCeti.HasFiniteMoment p μ) :
    ((TauCeti.WassersteinSpace.mk ⟨μ, inferInstance⟩ hm : ProbabilityMeasure E) : Measure E) =
      μ :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- **Talagrand's quadratic transportation–entropy inequality (`T₂`) for strongly log-concave
measures**: if `V : E → ℝ` is `κ`-strongly convex on `Set.univ` (`0 < κ`) on a finite-dimensional
real inner product space `E`, then `logConcaveMeasure V` satisfies
`InformationTheory.HasQuadraticTransportEntropy (logConcaveMeasure V) (NNReal.mk κ⁻¹ _)`, i.e.,
`W₂(μ, logConcaveMeasure V)² ≤ 2 * κ⁻¹ * klDiv μ (logConcaveMeasure V)` for every Borel
probability measure `μ` on `E` with `klDiv μ (logConcaveMeasure V) ≠ ∞`. -/
theorem StrongConvexOn.hasQuadraticTransportEntropy_logConcaveMeasure
    {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    InformationTheory.HasQuadraticTransportEntropy
      (logConcaveMeasure V) (NNReal.mk κ⁻¹ (inv_pos.mpr hκ).le) := by
  rw [InformationTheory.hasQuadraticTransportEntropy_iff]
  intro μ hμ_prob hkl
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hρ_prob := hV.isProbabilityMeasure_logConcaveMeasure hκ
    have hμ_eq : μ = logConcaveMeasure V := by
      ext s _
      by_cases hs0 : (0 : E) ∈ s
      · rw [show s = univ from eq_univ_of_forall fun x : E ↦ Subsingleton.elim x 0 ▸ hs0,
          measure_univ, measure_univ]
      · rw [show s = ∅ from eq_empty_of_forall_notMem fun x hx ↦ hs0 (Subsingleton.elim 0 x ▸ hx),
          measure_empty, measure_empty]
    rw [hμ_eq, TauCeti.wassersteinEDist_self 2 (logConcaveMeasure V)]; simp
  · have hvol_ne0 : NeZero (volume : Measure E) := neZero_volume_talagrand
    have hmomμ := hV.hasFiniteMoment_two_of_klDiv_ne_top hκ hkl
    have hV_intμ := hV.integrable_potential_of_klDiv_ne_top hκ hmomμ hkl
    have hV_intρ := hV.integrable_potential_logConcaveMeasure hκ
    have hρ_prob := hV.isProbabilityMeasure_logConcaveMeasure hκ
    have hmomρ : TauCeti.HasFiniteMoment 2 (logConcaveMeasure V) :=
      hV.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top
    let μW : TauCeti.WassersteinSpace 2 E := TauCeti.WassersteinSpace.mk ⟨μ, hμ_prob⟩ hmomμ
    let ρW : TauCeti.WassersteinSpace 2 E :=
      TauCeti.WassersteinSpace.mk ⟨logConcaveMeasure V, hρ_prob⟩ hmomρ
    have hμW_coe : ((μW : ProbabilityMeasure E) : Measure E) = μ := wassersteinSpace_mk_coe hmomμ
    have hρW_coe : ((ρW : ProbabilityMeasure E) : Measure E) = logConcaveMeasure V :=
      wassersteinSpace_mk_coe hmomρ
    have hμ_vol : ((μW : ProbabilityMeasure E) : Measure E) ≪ volume :=
      hμW_coe ▸ (klDiv_ne_top_iff.mp hkl).1.trans
        (logConcaveMeasure_absolutelyContinuous_volume V)
    have hgauss_int : Integrable (fun x : E ↦ Real.exp (-(1 * dist x 0 ^ (2 : ℝ≥0∞).toReal)))
        volume := by simpa using integrable_rexp_neg_mul_norm_sq_talagrand (E := E) one_pos
    have hEntμ_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥ := by
      simpa [hμW_coe] using TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hgauss_int μW
    have hEntρ_bot : TauCeti.boltzmannEntropy volume (logConcaveMeasure V) ≠ ⊥ := by
      simpa [hρW_coe] using TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hgauss_int ρW
    have hmcc := convexOn_mccann_mul_log (Module.finrank ℝ E)
    obtain ⟨γ_ent, hγ_ent_seg, hγ_ent_conv⟩ :=
      TauCeti.WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy
        (ρ := (volume : Measure E)) (U := fun r : ℝ ↦ r * Real.log r) (μ := μW) (ν := ρW)
        (by simp) hmcc.1 hmcc.2 hμ_vol
        (by simpa [TauCeti.boltzmannEntropy_def, hμW_coe] using hEntμ_bot)
        (by simpa [TauCeti.boltzmannEntropy_def, hρW_coe] using hEntρ_bot)
    simp_rw [← TauCeti.boltzmannEntropy_def] at hγ_ent_conv
    obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
    have hV_low : ∀ x : E, -((-V x₀) + 0 * ‖x‖ ^ 2) ≤ V x := fun x ↦ by
      simpa using hx₀ (mem_univ x)
    have hPotμ_top : TauCeti.potentialEnergy V ((μW : ProbabilityMeasure E) : Measure E) ≠ ⊤ := by
      rw [hμW_coe, TauCeti.potentialEnergy_of_integrable hV_intμ]; exact EReal.coe_ne_top _
    have hPotρ_top : TauCeti.potentialEnergy V ((ρW : ProbabilityMeasure E) : Measure E) ≠ ⊤ := by
      rw [hρW_coe, TauCeti.potentialEnergy_of_integrable hV_intρ]; exact EReal.coe_ne_top _
    obtain ⟨γ_pot, hγ_pot_seg, hγ_pot_conv⟩ :=
      (TauCeti.geodesicallyConvex_def.mp
        (hV.geodesicallyConvex_potentialEnergy hV.continuous_of_univ.measurable hV_low))
        hPotμ_top hPotρ_top
    have heq_geod := TauCeti.WassersteinSpace.eqOn_of_isGeodesicSegment_of_absolutelyContinuous
      hμ_vol hγ_ent_seg hγ_pot_seg
    have hγ_ent_pot : TauCeti.ConvexAlong κ
        (fun ξ : TauCeti.WassersteinSpace 2 E ↦
          TauCeti.potentialEnergy V ((ξ : ProbabilityMeasure E) : Measure E)) γ_ent := by
      rw [TauCeti.convexAlong_def] at hγ_pot_conv ⊢
      intro t ht
      have hpt := hγ_pot_conv t ht
      rwa [← heq_geod ht, ← heq_geod (left_mem_Icc.2 zero_le_one),
        ← heq_geod (right_mem_Icc.2 zero_le_one)] at hpt
    let F_ent : TauCeti.WassersteinSpace 2 E → EReal :=
      fun ξ ↦ TauCeti.boltzmannEntropy volume ((ξ : ProbabilityMeasure E) : Measure E)
    let F_pot : TauCeti.WassersteinSpace 2 E → EReal :=
      fun ξ ↦ TauCeti.potentialEnergy V ((ξ : ProbabilityMeasure E) : Measure E)
    let γ_rev : ℝ → TauCeti.WassersteinSpace 2 E := fun t ↦ γ_ent (1 - t)
    have hcomb_rev : TauCeti.ConvexAlong κ (F_ent + F_pot) γ_rev := by
      simpa using (hγ_ent_conv.add hγ_ent_pot).reverse
    have hkl_id_μ := klDiv_logConcaveMeasure_eq_add_potentialEnergy hκ hV hV_intμ
    have hkl_id_ρ := klDiv_logConcaveMeasure_eq_add_potentialEnergy hκ hV hV_intρ
    have hEntμ_top : F_ent μW ≠ ⊤ := by
      dsimp only [F_ent]; rw [hμW_coe]; intro htop
      rw [htop, TauCeti.potentialEnergy_of_integrable hV_intμ, EReal.top_add_coe,
        EReal.top_add_coe, ← EReal.coe_ennreal_toReal hkl] at hkl_id_μ
      exact EReal.coe_ne_top _ hkl_id_μ
    have hEntρ_top : F_ent ρW ≠ ⊤ := by
      dsimp only [F_ent]; rw [hρW_coe]; intro htop
      rw [htop, TauCeti.potentialEnergy_of_integrable hV_intρ, EReal.top_add_coe,
        EReal.top_add_coe, klDiv_self, EReal.coe_ennreal_zero] at hkl_id_ρ
      exact EReal.zero_ne_top hkl_id_ρ
    have hPotρ_bot : F_pot ρW ≠ ⊥ := by
      dsimp only [F_pot]; rw [hρW_coe, TauCeti.potentialEnergy_of_integrable hV_intρ]
      exact EReal.coe_ne_bot _
    have hrev0 : γ_rev 0 = ρW := by simp [γ_rev, hγ_ent_seg.target]
    have hrev1 : γ_rev 1 = μW := by simp [γ_rev, hγ_ent_seg.source]
    let logZ : ℝ := Real.log (logConcavePartition V)
    have h0_sum : (F_ent + F_pot) ρW + (logZ : EReal) = 0 := by
      change F_ent ρW + F_pot ρW + (logZ : EReal) = 0; dsimp only [F_ent, F_pot]
      rw [hρW_coe, ← hkl_id_ρ, klDiv_self, EReal.coe_ennreal_zero]
    have h0_fin := add_ereal_ne_top_ne_bot hEntρ_top
      (by simpa [F_ent, hρW_coe] using hEntρ_bot) hPotρ_top hPotρ_bot
    have hmin_rev :
        ∀ t ∈ Icc (0 : ℝ) 1, (F_ent + F_pot) (γ_rev 0) ≤ (F_ent + F_pot) (γ_rev t) := by
      intro t ht
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      have hEnt_t_top : F_ent (γ_rev t) ≠ ⊤ :=
        hγ_ent_conv.apply_ne_top (by simpa [F_ent, hγ_ent_seg.source] using hEntμ_top)
          (by simpa [F_ent, hγ_ent_seg.target] using hEntρ_top) ht'
      have hPot_t_top : F_pot (γ_rev t) ≠ ⊤ :=
        hγ_ent_pot.apply_ne_top (by simpa [F_pot, hγ_ent_seg.source] using hPotμ_top)
          (by simpa [F_pot, hγ_ent_seg.target] using hPotρ_top) ht'
      have hPot_t_bot :=
        TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment (γ_rev t).hasFiniteMoment hV_low
      have hVt_int : Integrable V ((γ_rev t : ProbabilityMeasure E) : Measure E) :=
        (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
          hV.continuous_of_univ.aestronglyMeasurable).mpr ⟨hPot_t_top, hPot_t_bot⟩
      have ht_fin := add_ereal_ne_top_ne_bot hEnt_t_top
        (TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hgauss_int (γ_rev t))
        hPot_t_top hPot_t_bot
      have hle_sum : (F_ent + F_pot) ρW + (logZ : EReal) ≤
          (F_ent + F_pot) (γ_rev t) + (logZ : EReal) := by
        rw [h0_sum]; change 0 ≤ F_ent (γ_rev t) + F_pot (γ_rev t) + (logZ : EReal)
        rw [← klDiv_logConcaveMeasure_eq_add_potentialEnergy hκ hV hVt_int]
        exact EReal.coe_ennreal_nonneg _
      rw [hrev0]
      exact le_of_add_coe_le_add_coe h0_fin.1 h0_fin.2 ht_fin.1 ht_fin.2 hle_sum
    have hgrad := hcomb_rev.apply_add_le_of_forall_le hmin_rev
    rw [hrev0, hrev1] at hgrad
    have hgrad_z : ((κ / 2 * dist ρW μW ^ 2 : ℝ) : EReal) ≤
        ((klDiv μ (logConcaveMeasure V)).toReal : EReal) := by
      have h := add_le_add hgrad (le_refl (logZ : EReal))
      rw [show (F_ent + F_pot) ρW + ((κ / 2 * dist ρW μW ^ 2 : ℝ) : EReal) + (logZ : EReal) =
        (F_ent + F_pot) ρW + (logZ : EReal) + ((κ / 2 * dist ρW μW ^ 2 : ℝ) : EReal) by ac_rfl,
        h0_sum, zero_add] at h
      change _ ≤ F_ent μW + F_pot μW + (logZ : EReal) at h; dsimp only [F_ent, F_pot] at h
      rwa [hμW_coe, ← hkl_id_μ, ← EReal.coe_ennreal_toReal hkl] at h
    rw [EReal.coe_le_coe_iff, TauCeti.WassersteinSpace.dist_def, hρW_coe, hμW_coe,
      TauCeti.wassersteinEDist_comm measurable_edist] at hgrad_z
    have hw_ne_top : TauCeti.wassersteinEDist 2 μ (logConcaveMeasure V) ≠ ∞ :=
      hμW_coe ▸ hρW_coe ▸ TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μW ρW
    have hw_real : (TauCeti.wassersteinEDist 2 μ (logConcaveMeasure V)).toReal ^ 2 ≤
        2 * κ⁻¹ * (klDiv μ (logConcaveMeasure V)).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hgrad_z (by positivity : 0 ≤ 2 * κ⁻¹)
      rw [← mul_assoc, show 2 * κ⁻¹ * (κ / 2) = 1 by field_simp [hκ.ne'], one_mul] at hmul
      exact hmul
    have henn := ENNReal.ofReal_le_ofReal hw_real
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw_ne_top,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hkl] at henn
    simpa [← ENNReal.ofReal_coe_nnreal] using henn

private lemma not_mutuallySingular_logConcaveMeasure {κ : ℝ} {V₁ V₂ : E → ℝ}
    (hκ : 0 < κ) (hV₁ : StrongConvexOn Set.univ κ V₁) (hV₂ : StrongConvexOn Set.univ κ V₂) :
    ¬ logConcaveMeasure V₁ ⟂ₘ logConcaveMeasure V₂ := by
  rintro ⟨s, _, hs1, hs2⟩
  have hv_univ : (volume : Measure E) univ = 0 := by
    rw [← nonpos_iff_eq_zero, ← union_compl_self s]
    exact (measure_union_le s sᶜ).trans_eq (by
      rw [hV₁.volume_absolutelyContinuous_logConcaveMeasure hκ hs1,
        hV₂.volume_absolutelyContinuous_logConcaveMeasure hκ hs2, add_zero])
  exact (neZero_volume_talagrand (E := E)).out (Measure.measure_univ_eq_zero.mp hv_univ)

private lemma two_mul_inv_nnreal_eq_ofReal {κ : ℝ} (hκ : 0 < κ) :
    2 * ((NNReal.mk κ⁻¹ (inv_pos.mpr hκ).le : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * κ⁻¹) := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]

/-- **Order-one-half Rényi–Wasserstein transport bound for strongly log-concave measures**
(`ℝ≥0∞` form): if `V₁, V₂ : E → ℝ` are both `κ`-strongly convex (`0 < κ`), then
`W₂(logConcaveMeasure V₁, logConcaveMeasure V₂) ^ 2 ≤ (4 / κ) * D_{1/2}(ρ₁ ‖ ρ₂)`. -/
theorem StrongConvexOn.wassersteinEDist_sq_le_renyiDiv_half {κ : ℝ} {V₁ V₂ : E → ℝ}
    (hκ : 0 < κ) (hV₁ : StrongConvexOn Set.univ κ V₁) (hV₂ : StrongConvexOn Set.univ κ V₂) :
    TauCeti.wassersteinEDist 2 (logConcaveMeasure V₁) (logConcaveMeasure V₂) ^ 2 ≤
      ENNReal.ofReal (4 / κ) *
        InformationTheory.renyiDiv (1 / 2) (logConcaveMeasure V₁) (logConcaveMeasure V₂) := by
  let ρ₁ : Measure E := logConcaveMeasure V₁
  let ρ₂ : Measure E := logConcaveMeasure V₂
  have hρ₁ := hV₁.isProbabilityMeasure_logConcaveMeasure hκ
  have hρ₂ := hV₂.isProbabilityMeasure_logConcaveMeasure hκ
  have hnsing := not_mutuallySingular_logConcaveMeasure hκ hV₁ hV₂
  let γ : Measure E := InformationTheory.hellingerMidpoint ρ₁ ρ₂
  have hγ_prob :=
    InformationTheory.isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular hnsing
  have hcoeff :
      2 * ((NNReal.mk κ⁻¹ (inv_pos.mpr hκ).le : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 / κ) := by
    rw [two_mul_inv_nnreal_eq_ofReal hκ, div_eq_mul_inv]
  have ht1 : TauCeti.wassersteinEDist 2 γ ρ₁ ^ 2 ≤ ENNReal.ofReal (2 / κ) * klDiv γ ρ₁ := by
    simpa [ρ₁, hcoeff] using
      (hV₁.hasQuadraticTransportEntropy_logConcaveMeasure hκ).wassersteinEDist_sq_le γ
        (InformationTheory.klDiv_hellingerMidpoint_left_ne_top hnsing)
  have ht2 : TauCeti.wassersteinEDist 2 γ ρ₂ ^ 2 ≤ ENNReal.ofReal (2 / κ) * klDiv γ ρ₂ := by
    simpa [ρ₂, hcoeff] using
      (hV₂.hasQuadraticTransportEntropy_logConcaveMeasure hκ).wassersteinEDist_sq_le γ
        (InformationTheory.klDiv_hellingerMidpoint_right_ne_top hnsing)
  have htri : TauCeti.wassersteinEDist 2 ρ₁ ρ₂ ≤
      TauCeti.wassersteinEDist 2 γ ρ₁ + TauCeti.wassersteinEDist 2 γ ρ₂ :=
    (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two ρ₁ γ ρ₂).trans_eq
      (by rw [TauCeti.wassersteinEDist_comm measurable_edist])
  have hsq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rcases eq_or_ne a ∞ with rfl | ha; · simp
    rcases eq_or_ne b ∞ with rfl | hb; · simp
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - b.toReal)])
  calc TauCeti.wassersteinEDist 2 ρ₁ ρ₂ ^ 2
      ≤ (TauCeti.wassersteinEDist 2 γ ρ₁ + TauCeti.wassersteinEDist 2 γ ρ₂) ^ 2 :=
        pow_le_pow_left htri 2
    _ ≤ 2 * (TauCeti.wassersteinEDist 2 γ ρ₁ ^ 2 + TauCeti.wassersteinEDist 2 γ ρ₂ ^ 2) :=
        hsq_add _ _
    _ ≤ 2 * (ENNReal.ofReal (2 / κ) * klDiv γ ρ₁ + ENNReal.ofReal (2 / κ) * klDiv γ ρ₂) := by
        gcongr
    _ = ENNReal.ofReal (4 / κ) * (klDiv γ ρ₁ + klDiv γ ρ₂) := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        congr 2; ring
    _ = ENNReal.ofReal (4 / κ) * InformationTheory.renyiDiv (1 / 2) ρ₁ ρ₂ := by
        rw [InformationTheory.renyiDiv_half_eq_add_klDiv hnsing]

/-- **Order-one-half Rényi–Wasserstein transport bound for strongly log-concave measures**
(real-valued form): if `V₁, V₂ : E → ℝ` are both `κ`-strongly convex (`0 < κ`), then
`W₂(logConcaveMeasure V₁, logConcaveMeasure V₂).toReal ^ 2 ≤ (4 / κ) * (D_{1/2}(ρ₁ ‖ ρ₂)).toReal`.
-/
theorem StrongConvexOn.wassersteinEDist_toReal_sq_le_renyiDiv_half {κ : ℝ} {V₁ V₂ : E → ℝ}
    (hκ : 0 < κ) (hV₁ : StrongConvexOn Set.univ κ V₁) (hV₂ : StrongConvexOn Set.univ κ V₂) :
    (TauCeti.wassersteinEDist 2 (logConcaveMeasure V₁) (logConcaveMeasure V₂)).toReal ^ 2 ≤
      (4 / κ) *
        (InformationTheory.renyiDiv (1 / 2) (logConcaveMeasure V₁)
          (logConcaveMeasure V₂)).toReal := by
  let ρ₁ : Measure E := logConcaveMeasure V₁
  let ρ₂ : Measure E := logConcaveMeasure V₂
  have hρ₁ := hV₁.isProbabilityMeasure_logConcaveMeasure hκ
  have hρ₂ := hV₂.isProbabilityMeasure_logConcaveMeasure hκ
  have hw_ne_top : TauCeti.wassersteinEDist 2 ρ₁ ρ₂ ≠ ∞ := by
    have hm₁ : TauCeti.HasFiniteMoment 2 ρ₁ :=
      hV₁.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top
    have hm₂ : TauCeti.HasFiniteMoment 2 ρ₂ :=
      hV₂.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top
    rw [← wassersteinSpace_mk_coe hm₁, ← wassersteinSpace_mk_coe hm₂]
    exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (TauCeti.WassersteinSpace.mk ⟨ρ₁, hρ₁⟩ hm₁) (TauCeti.WassersteinSpace.mk ⟨ρ₂, hρ₂⟩ hm₂)
  have hnsing := not_mutuallySingular_logConcaveMeasure hκ hV₁ hV₂
  have hr_ne_top : InformationTheory.renyiDiv (1 / 2) ρ₁ ρ₂ ≠ ∞ := by
    rw [InformationTheory.renyiDiv_half_eq_add_klDiv hnsing]
    exact ENNReal.add_ne_top.mpr ⟨InformationTheory.klDiv_hellingerMidpoint_left_ne_top hnsing,
      InformationTheory.klDiv_hellingerMidpoint_right_ne_top hnsing⟩
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hw_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr_ne_top)).mpr
      (hV₁.wassersteinEDist_sq_le_renyiDiv_half hκ hV₂)
  simpa [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 / κ)] using hreal

section QuadraticWitnessAndSharpness

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strongConvexOn_shifted_quadratic (κ : ℝ) (m : E) :
    StrongConvexOn Set.univ κ (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq, show (fun x : E ↦
      (κ / 2) * ‖x - m‖ ^ 2 - (κ / 2) * ‖x‖ ^ 2) = fun x : E ↦ (-κ) * ⟪x, m⟫ + (κ / 2) * ‖m‖ ^ 2
    from funext fun x ↦ by rw [norm_sub_sq_real]; ring]
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (-κ) * ⟪x, m⟫
      map_add' := fun x y ↦ by rw [inner_add_left]; ring
      map_smul' := fun c x ↦ by simp [inner_smul_left]; ring }
  exact (L.convexOn convex_univ).add (convexOn_const ((κ / 2) * ‖m‖ ^ 2) convex_univ)

private lemma logConcavePartition_shifted_quadratic (κ : ℝ) (m : E) :
    logConcavePartition (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2) =
      logConcavePartition (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  rw [logConcavePartition_def, logConcavePartition_def]
  exact integral_sub_right_eq_self (fun x ↦ Real.exp (-((κ / 2) * ‖x‖ ^ 2))) (μ := volume) m

private lemma logConcaveMeasure_shifted_quadratic (κ : ℝ) (m : E) :
    logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2) =
      (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)).map (· + m) := by
  let V₁ : E → ℝ := fun x ↦ (κ / 2) * ‖x - m‖ ^ 2
  have hZ := logConcavePartition_shifted_quadratic κ m
  ext s hs
  rw [Measure.map_apply (continuous_add_const m).measurable hs, logConcaveMeasure_def,
    withDensity_apply _ hs, logConcaveMeasure_def,
    withDensity_apply _ ((continuous_add_const m).measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator ((continuous_add_const m).measurable hs), ← lintegral_add_right_eq_self
      (fun x : E ↦ s.indicator (fun y ↦ ENNReal.ofReal (logConcaveDensity V₁ y)) x)
      (μ := volume) m]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y + m ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ (· + m) ⁻¹' s from hy),
      logConcaveDensity_apply, logConcaveDensity_apply, hZ]; simp [V₁]
  · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ (· + m) ⁻¹' s from hy)]

private lemma logConcaveMeasure_quadratic_neg_map (κ : ℝ) :
    (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)).map Neg.neg =
      logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  let V : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  ext s hs
  rw [Measure.map_apply measurable_neg hs, logConcaveMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs, ← lintegral_neg_eq_self
      (fun y : E ↦ s.indicator (fun z ↦ ENNReal.ofReal (logConcaveDensity V z)) y) (μ := volume)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : -x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Neg.neg ⁻¹' s from hx),
      logConcaveDensity_apply, logConcaveDensity_apply]; simp [V]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Neg.neg ⁻¹' s from hx)]

private lemma integral_inner_logConcaveMeasure_quadratic (κ : ℝ) (m : E) :
    ∫ x : E, ⟪x, m⟫ ∂logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) = 0 := by
  let ρ := logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)
  have hneg : ∫ x : E, ⟪x, m⟫ ∂ρ = -∫ x : E, ⟪x, m⟫ ∂ρ := by
    calc ∫ x : E, ⟪x, m⟫ ∂ρ
        = ∫ x : E, ⟪x, m⟫ ∂(ρ.map Neg.neg) := by rw [logConcaveMeasure_quadratic_neg_map]
      _ = ∫ x : E, ⟪-x, m⟫ ∂ρ := integral_map measurable_neg.aemeasurable
          (continuous_id.inner continuous_const).aestronglyMeasurable
      _ = -∫ x : E, ⟪x, m⟫ ∂ρ := by simp_rw [inner_neg_left, integral_neg]
  linarith

private lemma integrable_inner_logConcaveMeasure_quadratic {κ : ℝ} (hκ : 0 < κ) (m : E) :
    Integrable (fun y : E ↦ ⟪y, m⟫) (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) := by
  have hV₂ : StrongConvexOn Set.univ κ (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
    simpa using strongConvexOn_shifted_quadratic κ (0 : E)
  have hρ₂_prob := hV₂.isProbabilityMeasure_logConcaveMeasure hκ
  have hmom₂ : TauCeti.HasFiniteMoment 2 (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) :=
    hV₂.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top
  have hsq₂ : Integrable (fun y : E ↦ ‖y‖ ^ 2)
      (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hmom₂.memLp_id
  refine (((integrable_const 1).add hsq₂).const_mul ‖m‖).mono'
    (continuous_id.inner continuous_const).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  calc ‖⟪y, m⟫‖ ≤ ‖m‖ * ‖y‖ := by rw [mul_comm]; exact norm_inner_le_norm y m
    _ ≤ ‖m‖ * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (norm_nonneg m)

private lemma klDiv_logConcaveMeasure_shifted_quadratic {κ : ℝ} (hκ : 0 < κ) (m : E) :
    InformationTheory.klDiv
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2))
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) =
      ENNReal.ofReal ((κ / 2) * ‖m‖ ^ 2) := by
  let V₁ : E → ℝ := fun x ↦ (κ / 2) * ‖x - m‖ ^ 2
  let V₂ : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  let ρ₁ : Measure E := logConcaveMeasure V₁
  let ρ₂ : Measure E := logConcaveMeasure V₂
  have hV₁ := strongConvexOn_shifted_quadratic κ m
  have hV₂ : StrongConvexOn Set.univ κ V₂ := by
    simpa [V₂] using strongConvexOn_shifted_quadratic κ (0 : E)
  have hρ₁_prob := hV₁.isProbabilityMeasure_logConcaveMeasure hκ
  have hρ₂_prob := hV₂.isProbabilityMeasure_logConcaveMeasure hκ
  have hvol_ne0 : NeZero (volume : Measure E) := neZero_volume_talagrand
  have hρ₁_vol : ρ₁ ≪ volume := logConcaveMeasure_absolutelyContinuous_volume V₁
  have hρ₁_ρ₂ : ρ₁ ≪ ρ₂ := hρ₁_vol.trans (hV₂.volume_absolutelyContinuous_logConcaveMeasure hκ)
  have hllr_left : llr ρ₁ volume =ᵐ[ρ₁] fun x ↦ -V₁ x - Real.log (logConcavePartition V₁) := by
    have h := hρ₁_vol.ae_le (llr_tilted_left (Measure.AbsolutelyContinuous.rfl (μ := volume))
      (hV₁.integrable_exp_neg hκ) hV₁.continuous_of_univ.neg.aemeasurable)
    rw [← logConcaveMeasure_eq_tilted V₁] at h
    filter_upwards [h, hρ₁_vol.ae_le (llr_self (volume : Measure E))] with x hx hself
    rw [Pi.zero_apply] at hself; rw [hx, ← logConcavePartition_def, hself, add_zero]
  have hllr_right : llr ρ₁ ρ₂ =ᵐ[ρ₁] fun x ↦ V₂ x - V₁ x := by
    have h := llr_tilted_right hρ₁_vol (hV₂.integrable_exp_neg hκ)
    rw [← logConcaveMeasure_eq_tilted V₂] at h
    filter_upwards [h, hllr_left] with x hx hleft
    rw [hx, hleft, ← logConcavePartition_def, ← logConcavePartition_shifted_quadratic κ m]; ring
  have hV₂_int : Integrable V₂ ρ₁ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
      (hV₁.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top).memLp_id).const_mul (κ / 2)
  have hllr_int := (integrable_congr hllr_right).mpr
    (hV₂_int.sub (hV₁.integrable_potential_logConcaveMeasure hκ))
  rw [klDiv_of_ac_of_integrable hρ₁_ρ₂ hllr_int, integral_congr_ae hllr_right]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [show ρ₁ = ρ₂.map (· + m) from logConcaveMeasure_shifted_quadratic κ m,
    integral_map (continuous_add_const m).measurable.aemeasurable
      (by fun_prop : Continuous fun x : E ↦ V₂ x - V₁ x).aestronglyMeasurable]
  have hexp : (fun y : E ↦ V₂ (y + m) - V₁ (y + m)) =
      fun y : E ↦ κ * ⟪y, m⟫ + (κ / 2) * ‖m‖ ^ 2 := by
    ext y; simp only [V₁, V₂, add_sub_cancel_right, norm_add_sq_real]; ring
  rw [hexp, integral_add ((integrable_inner_logConcaveMeasure_quadratic hκ m).const_mul κ)
    (integrable_const _), integral_const_mul, integral_inner_logConcaveMeasure_quadratic κ m,
    mul_zero, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Exact quadratic Talagrand witness**: for any `κ > 0`, the centered quadratic potential
`V x = (κ / 2) * ‖x‖ ^ 2` satisfies
`HasQuadraticTransportEntropy (logConcaveMeasure V) (NNReal.mk κ⁻¹ _)`. -/
theorem hasQuadraticTransportEntropy_logConcaveMeasure_quadratic {κ : ℝ} (hκ : 0 < κ) :
    InformationTheory.HasQuadraticTransportEntropy
      (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2))
      (NNReal.mk κ⁻¹ (inv_pos.mpr hκ).le) :=
  (by simpa using strongConvexOn_shifted_quadratic (E := E) κ 0 :
    StrongConvexOn Set.univ κ (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)
  ).hasQuadraticTransportEntropy_logConcaveMeasure hκ

/-- **Exact saturation equality for shifted quadratic potentials**: for `κ > 0` and any shift
`m : E`, the measures `logConcaveMeasure (fun x ↦ (κ / 2) * ‖x - m‖ ^ 2)` and
`logConcaveMeasure (fun x ↦ (κ / 2) * ‖x‖ ^ 2)` attain equality in Talagrand's inequality
`T₂(κ⁻¹)`:
`W₂(ρ₁, ρ₂) ^ 2 = ENNReal.ofReal (2 * κ⁻¹) * klDiv ρ₁ ρ₂ = ENNReal.ofReal (‖m‖ ^ 2)`. -/
theorem wassersteinEDist_sq_eq_klDiv_logConcaveMeasure_quadratic {κ : ℝ} (hκ : 0 < κ) (m : E) :
    TauCeti.wassersteinEDist 2
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2))
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) ^ 2 =
      ENNReal.ofReal (2 * κ⁻¹) *
        InformationTheory.klDiv
          (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2))
          (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) := by
  let V₁ : E → ℝ := fun x ↦ (κ / 2) * ‖x - m‖ ^ 2
  let V₂ : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  let ρ₁ : Measure E := logConcaveMeasure V₁
  let ρ₂ : Measure E := logConcaveMeasure V₂
  have hV₁ := strongConvexOn_shifted_quadratic κ m
  have hV₂ : StrongConvexOn Set.univ κ V₂ := by
    simpa [V₂] using strongConvexOn_shifted_quadratic κ (0 : E)
  have hρ₁_prob := hV₁.isProbabilityMeasure_logConcaveMeasure hκ
  have hρ₂_prob := hV₂.isProbabilityMeasure_logConcaveMeasure hκ
  have hkl : klDiv ρ₁ ρ₂ = ENNReal.ofReal ((κ / 2) * ‖m‖ ^ 2) :=
    klDiv_logConcaveMeasure_shifted_quadratic hκ m
  have hrhs_eq : ENNReal.ofReal (2 * κ⁻¹) * klDiv ρ₁ ρ₂ = ENNReal.ofReal (‖m‖ ^ 2) := by
    rw [hkl, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hκ.ne']
  have hupper : TauCeti.wassersteinEDist 2 ρ₁ ρ₂ ^ 2 ≤ ENNReal.ofReal (‖m‖ ^ 2) := by
    have hT := (hasQuadraticTransportEntropy_logConcaveMeasure_quadratic
      (E := E) hκ).wassersteinEDist_sq_le ρ₁ (hkl ▸ ENNReal.ofReal_ne_top)
    rw [← hrhs_eq]; simpa [two_mul_inv_nnreal_eq_ofReal hκ] using hT
  have hlower : ENNReal.ofReal ‖m‖ ≤ TauCeti.wassersteinEDist 2 ρ₁ ρ₂ := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    by_cases htop : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π = ∞
    · rw [htop]; exact le_top
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hmem : MemLp (fun z : E × E ↦ edist z.1 z.2) 2 π :=
      (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr (lt_top_iff_ne_top.mpr htop)
    have hnorm_mem : MemLp (fun z : E × E ↦ ‖z.1 - z.2‖) 2 π :=
      hmem.congr_eNorm (by fun_prop) (ae_of_all _ fun z ↦ by
        simp [edist_dist, dist_eq_norm, Real.eNorm_of_nonneg (norm_nonneg _)])
    have hsq_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π := hnorm_mem.integrable_sq
    have hdiff_int : Integrable (fun z : E × E ↦ ⟪z.1 - z.2, m⟫) π :=
      ((hnorm_mem.integrable one_le_two).const_mul ‖m‖).mono' (by fun_prop) (ae_of_all _ fun z ↦
        by rw [Real.norm_eq_abs, mul_comm ‖m‖]; exact abs_real_inner_le_norm (z.1 - z.2) m)
    have hinner_int₂ := integrable_inner_logConcaveMeasure_quadratic hκ m
    have hmap : ρ₁ = ρ₂.map (· + m) := logConcaveMeasure_shifted_quadratic κ m
    have hinner_eq : (fun x : E ↦ ⟪x, m⟫) ∘ (· + m) = fun y : E ↦ ⟪y, m⟫ + ‖m‖ ^ 2 := by
      ext y; simp [inner_add_left]
    have hinner_cont : Continuous fun x : E ↦ ⟪x, m⟫ := by fun_prop
    have hinner_int₁ : Integrable (fun x : E ↦ ⟪x, m⟫) ρ₁ := by
      rw [hmap, integrable_map_measure hinner_cont.aestronglyMeasurable
        (continuous_add_const m).measurable.aemeasurable, hinner_eq]
      exact hinner_int₂.add (integrable_const _)
    have hfst_int : Integrable (fun z : E × E ↦ ⟪z.1, m⟫) π :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable hinner_int₁
    have hsnd_int : Integrable (fun z : E × E ↦ ⟪z.2, m⟫) π :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable hinner_int₂
    have hinner_pi : ∫ z : E × E, ⟪z.1 - z.2, m⟫ ∂π = ‖m‖ ^ 2 := by
      have heq : (fun z : E × E ↦ ⟪z.1 - z.2, m⟫) = fun z ↦ ⟪z.1, m⟫ - ⟪z.2, m⟫ :=
        funext fun z ↦ inner_sub_left _ _ _
      have hfst_eq : ∫ z : E × E, ⟪z.1, m⟫ ∂π = ∫ x : E, ⟪x, m⟫ ∂ρ₁ :=
        (integral_map measurable_fst.aemeasurable hinner_cont.aestronglyMeasurable).symm.trans
          (by rw [hπ.measurePreserving_fst.map_eq])
      have hsnd_eq : ∫ z : E × E, ⟪z.2, m⟫ ∂π = ∫ y : E, ⟪y, m⟫ ∂ρ₂ :=
        (integral_map measurable_snd.aemeasurable hinner_cont.aestronglyMeasurable).symm.trans
          (by rw [hπ.measurePreserving_snd.map_eq])
      have h1 : ∫ x : E, ⟪x, m⟫ ∂ρ₁ = ∫ y : E, ⟪y, m⟫ ∂ρ₂ + ‖m‖ ^ 2 := by
        rw [hmap, integral_map (continuous_add_const m).measurable.aemeasurable
          hinner_cont.aestronglyMeasurable]
        change ∫ y : E, ((fun x : E ↦ ⟪x, m⟫) ∘ (· + m)) y ∂ρ₂ = _
        rw [hinner_eq, integral_add hinner_int₂ (integrable_const _), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      rw [heq, integral_sub hfst_int hsnd_int, hfst_eq, hsnd_eq]; linarith
    have hnonneg : 0 ≤ ∫ z : E × E, (‖z.1 - z.2‖ ^ 2 - 2 * ⟪z.1 - z.2, m⟫ + ‖m‖ ^ 2) ∂π :=
      integral_nonneg fun z ↦ by
        dsimp only [Pi.zero_apply]
        linarith [norm_sub_sq_real (z.1 - z.2) m, sq_nonneg ‖(z.1 - z.2) - m‖]
    have hint_exp : ∫ z : E × E, (‖z.1 - z.2‖ ^ 2 - 2 * ⟪z.1 - z.2, m⟫ + ‖m‖ ^ 2) ∂π =
        (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π) - ‖m‖ ^ 2 := by
      have hsub := integral_sub hsq_int (hdiff_int.const_mul 2)
      have hadd := integral_add (hsq_int.sub (hdiff_int.const_mul 2)) (integrable_const (‖m‖ ^ 2))
      simp only [Pi.sub_apply] at hadd
      rw [hadd, hsub, integral_const_mul, hinner_pi, integral_const, probReal_univ,
        smul_eq_mul, one_mul]; ring
    have heLp : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ 2 =
        ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π) := by
      have h1 := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := π) two_ne_zero
        ENNReal.ofNat_ne_top (measurable_edist (α := E)).aemeasurable
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
      rw [h1, ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_; simp [edist_dist, dist_eq_norm]
    have hpow_le : ENNReal.ofReal ‖m‖ ^ 2 ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ 2 := by
      rw [heLp, ← ENNReal.ofReal_pow (norm_nonneg m)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simp_rw [← ENNReal.rpow_two] at hpow_le
    exact (ENNReal.rpow_le_rpow_iff zero_lt_two).mp hpow_le
  have hlower_sq : ENNReal.ofReal (‖m‖ ^ 2) ≤ TauCeti.wassersteinEDist 2 ρ₁ ρ₂ ^ 2 :=
    (ENNReal.ofReal_pow (norm_nonneg m) 2).symm ▸ pow_le_pow_left hlower 2
  rw [hrhs_eq]; exact le_antisymm hupper hlower_sq

/-- **Sharpness of the Talagrand constant `κ⁻¹`**: on any nontrivial finite-dimensional real inner
product space `E`, the quadratic strongly log-concave measure
`logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)` (`κ > 0`) does NOT satisfy `T₂(c)` for any
`c < κ⁻¹`. -/
theorem not_hasQuadraticTransportEntropy_logConcaveMeasure_quadratic [Nontrivial E]
    {κ : ℝ} (hκ : 0 < κ) {c : ℝ≥0} (hc : (c : ℝ) < κ⁻¹) :
    ¬ InformationTheory.HasQuadraticTransportEntropy
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) c := by
  intro hT
  obtain ⟨m, hm⟩ := exists_ne (0 : E)
  have hm_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hρ₁_prob :=
    (strongConvexOn_shifted_quadratic κ m).isProbabilityMeasure_logConcaveMeasure hκ
  have hkl := klDiv_logConcaveMeasure_shifted_quadratic hκ m
  have hineq := hT.wassersteinEDist_sq_le
    (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x - m‖ ^ 2)) (hkl ▸ ENNReal.ofReal_ne_top)
  rw [wassersteinEDist_sq_eq_klDiv_logConcaveMeasure_quadratic hκ m, hkl] at hineq
  have hlhs : ENNReal.ofReal (2 * κ⁻¹) * ENNReal.ofReal ((κ / 2) * ‖m‖ ^ 2) =
      ENNReal.ofReal (‖m‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hκ.ne']
  have hrhs : 2 * (c : ℝ≥0∞) * ENNReal.ofReal ((κ / 2) * ‖m‖ ^ 2) =
      ENNReal.ofReal ((c : ℝ) * κ * ‖m‖ ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  have hle : 1 ≤ (c : ℝ) * κ := by nlinarith
  have hinv : κ⁻¹ ≤ (c : ℝ) := (inv_le_iff_one_le_mul₀ hκ).mpr hle
  linarith

/-- **Exact `T₂(c)` threshold for isotropic quadratic potentials**: on any nontrivial
finite-dimensional real inner product space `E`,
`logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)` (`0 < κ`) satisfies
`HasQuadraticTransportEntropy · c` if and only if `κ⁻¹ ≤ c`. -/
theorem hasQuadraticTransportEntropy_logConcaveMeasure_quadratic_iff [Nontrivial E]
    {κ : ℝ} (hκ : 0 < κ) (c : ℝ≥0) :
    InformationTheory.HasQuadraticTransportEntropy
        (logConcaveMeasure (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)) c ↔
      κ⁻¹ ≤ (c : ℝ) := by
  refine ⟨fun h ↦ ?_, fun hle ↦
    (hasQuadraticTransportEntropy_logConcaveMeasure_quadratic (E := E) hκ).mono
      (by exact_mod_cast hle)⟩
  by_contra hlt
  exact not_hasQuadraticTransportEntropy_logConcaveMeasure_quadratic hκ (not_le.mp hlt) h

end QuadraticWitnessAndSharpness

end MeasureTheory
