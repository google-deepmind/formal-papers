/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.CondDensity

import PaperLib.Probability.Concentration.KmtCondDev
import PaperLib.Probability.Concentration.KmtQuantileCoupling
import PaperLib.Probability.SakhanenkoQuantile.SmoothSumDensity
import TauCeti.Analysis.Bochner.CharFun.Inversion

/-!
# Scaling Invariance and Center CDF Deviation Bounds for Conditional Kernels

This module establishes positive scale invariance of `Measure.charFunDensity`,
`ProbabilityTheory.smoothJointDensity`, `ProbabilityTheory.smoothMargDensity`, and
`ProbabilityTheory.smoothCondKernel`, together with central-window CDF comparison and
quantile-deviation inversion bounds needed for the Sakhanenko conditional quantile inequality.

## Main declarations

* `ProbabilityTheory.charFunDensity_map_mul`, `ProbabilityTheory.smoothJointDensity_map_mul`,
  `ProbabilityTheory.smoothMargDensity_map_mul`, `ProbabilityTheory.cdf_smoothCondKernel_map_mul`:
  scaling invariance of Fourier-inversion conditional densities and CDFs under `x ↦ c * x`.
* `ProbabilityTheory.cdf_gaussianReal_toNNReal_eq`, `ProbabilityTheory.cdf_gaussianReal_sub_ge`:
  Gaussian CDF tail identity and lower increment bound on `[-3, 3]`.
* `ProbabilityTheory.condCdf_center_error`: global CDF discrepancy bound from a local Gaussian
  exponential sandwich on `[-c₂ * B * B₀, c₂ * B * B₀]` and outer tail decay.
* `ProbabilityTheory.condDev_center_of_cdf_err`: central-window quantile deviation bound from a
  CDF approximation bound on `|t - t₀| ≤ 2 * √vs`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Positive Scale Invariance of `charFunDensity` and `smoothCondKernel` -/

section Scaling

private lemma integral_comp_mul_left_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, f (c * x) = c⁻¹ • ∫ y : ℝ, f y := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have he : (e : ℝ → ℝ) = fun x : ℝ ↦ c * x := rfl
  have hmap : Measure.map (e : ℝ → ℝ) volume = ENNReal.ofReal c⁻¹ • volume := by
    rw [he, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
  have h1 := MeasureTheory.integral_map_equiv (μ := volume) e f
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hc).le] at h1
  exact h1.symm

/-- Scaling transformation of `Measure.charFunDensity` under positive dilation `y ↦ c * y`. -/
theorem charFunDensity_map_mul (ν : Measure ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (ν.map (fun y : ℝ ↦ c * y)).charFunDensity (c * x) = c⁻¹ * ν.charFunDensity x := by
  rw [Measure.charFunDensity_def, Measure.charFunDensity_def]
  have hfn : (fun t : ℝ ↦
      Complex.exp (-(↑t * ↑(c * x) * Complex.I)) * charFun (ν.map fun y ↦ c * y) t) =
      fun t : ℝ ↦ Complex.exp (-(↑(c * t) * ↑x * Complex.I)) * charFun ν (c * t) := by
    ext t
    rw [IsSmoothSakhanenkoSum.charFun_map_mul]
    congr 2; push_cast; ring
  have hcov := integral_comp_mul_left_real
    (fun u : ℝ ↦ Complex.exp (-(↑u * ↑x * Complex.I)) * charFun ν u) hc
  rw [hfn, hcov, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- Scaling transformation of `smoothJointDensity` under positive dilation `y ↦ c * y`. -/
theorem smoothJointDensity_map_mul (ν₁ ν₂ : Measure ℝ) {α₁ α₂ c : ℝ} (hc : 0 < c)
    (s t : ℝ) :
    smoothJointDensity (ν₁.map (fun y : ℝ ↦ c * y)) (ν₂.map (fun y : ℝ ↦ c * y))
        α₁ α₂ (c * s) (c * t) =
      c⁻¹ ^ 2 * smoothJointDensity ν₁ ν₂ α₁ α₂ s t := by
  rw [smoothJointDensity_def, smoothJointDensity_def]
  have h1 : (c * t + α₁ * (c * s)) / (α₁ + α₂) = c * ((t + α₁ * s) / (α₁ + α₂)) := by ring
  have h2 : (α₂ * (c * s) - c * t) / (α₁ + α₂) = c * ((α₂ * s - t) / (α₁ + α₂)) := by ring
  rw [h1, h2, charFunDensity_map_mul ν₁ hc, charFunDensity_map_mul ν₂ hc]
  ring

/-- Scaling transformation of `smoothMargDensity` under positive dilation `y ↦ c * y`. -/
theorem smoothMargDensity_map_mul (ν₁ ν₂ : Measure ℝ) {α₁ α₂ c : ℝ} (hc : 0 < c) (s : ℝ) :
    smoothMargDensity (ν₁.map (fun y : ℝ ↦ c * y)) (ν₂.map (fun y : ℝ ↦ c * y)) α₁ α₂ (c * s) =
      c⁻¹ * smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
  rw [smoothMargDensity_def, smoothMargDensity_def]
  set g := smoothJointDensity (ν₁.map (fun y : ℝ ↦ c * y)) (ν₂.map (fun y : ℝ ↦ c * y))
    α₁ α₂ (c * s)
  have hcov := integral_comp_mul_left_real g hc
  rw [smul_eq_mul] at hcov
  have hmul : ∫ u : ℝ, g u = c * ∫ t : ℝ, g (c * t) := by
    rw [hcov, mul_inv_cancel_left₀ hc.ne']
  rw [hmul]
  simp_rw [g, smoothJointDensity_map_mul ν₁ ν₂ hc s, integral_const_mul]
  field_simp [hc.ne']

/-- Scaling invariance of the CDF of `smoothCondKernel` under positive dilation `y ↦ c * y`. -/
theorem cdf_smoothCondKernel_map_mul {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {α₁ α₂ c s d : ℝ}
    (hα : 0 < α₁ + α₂) (hc : 0 < c) (hmarg : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s) :
    cdf (smoothCondKernel (ν₁.map (fun y : ℝ ↦ c * y)) (ν₂.map (fun y : ℝ ↦ c * y))
        α₁ α₂ (c * s)) (c * d) =
      cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) d := by
  have _ : IsFiniteMeasure (ν₁.map (fun y : ℝ ↦ c * y)) := Measure.isFiniteMeasure_map ν₁ _
  have _ : IsFiniteMeasure (ν₂.map (fun y : ℝ ↦ c * y)) := Measure.isFiniteMeasure_map ν₂ _
  have hmarg' : 0 < smoothMargDensity (ν₁.map (fun y : ℝ ↦ c * y))
      (ν₂.map (fun y : ℝ ↦ c * y)) α₁ α₂ (c * s) := by
    rw [smoothMargDensity_map_mul ν₁ ν₂ hc s]; positivity
  rw [cdf_smoothCondKernel_of_pos _ _ hα hmarg', cdf_smoothCondKernel_of_pos ν₁ ν₂ hα hmarg,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  set F := (Iic (c * d)).indicator fun y : ℝ ↦
    smoothJointDensity (ν₁.map (fun z : ℝ ↦ c * z)) (ν₂.map (fun z : ℝ ↦ c * z))
      α₁ α₂ (c * s) y /
      smoothMargDensity (ν₁.map (fun z : ℝ ↦ c * z)) (ν₂.map (fun z : ℝ ↦ c * z))
        α₁ α₂ (c * s)
  have hcov := integral_comp_mul_left_real F hc
  rw [smul_eq_mul] at hcov
  have hmul : ∫ y : ℝ, F y = c * ∫ t : ℝ, F (c * t) := by
    rw [hcov, mul_inv_cancel_left₀ hc.ne']
  rw [hmul]
  have hcongr : (fun t : ℝ ↦ F (c * t)) = fun t : ℝ ↦
      c⁻¹ * (Iic d).indicator
        (fun y : ℝ ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ s y / smoothMargDensity ν₁ ν₂ α₁ α₂ s) t := by
    ext t; dsimp only [F]
    by_cases ht : t ≤ d
    · have hct : c * t ∈ Iic (c * d) := mem_Iic.mpr (mul_le_mul_of_nonneg_left ht hc.le)
      rw [Set.indicator_of_mem hct, Set.indicator_of_mem (mem_Iic.mpr ht),
        smoothJointDensity_map_mul ν₁ ν₂ hc s t, smoothMargDensity_map_mul ν₁ ν₂ hc s]
      field_simp [hc.ne']
    · have hct : c * t ∉ Iic (c * d) := fun h ↦ ht (le_of_mul_le_mul_left (mem_Iic.mp h) hc)
      rw [Set.indicator_of_notMem hct, Set.indicator_of_notMem (by simpa [mem_Iic] using ht),
        mul_zero]
  rw [hcongr, integral_const_mul]
  field_simp [hc.ne']

end Scaling

/-! ### Center CDF Comparison and Deviation Inversion -/

section CenterBounds

/-- Expresses `cdf (gaussianReal 0 v.toNNReal) d` in terms of `gaussianQ (d / √v)` for `0 < v`. -/
theorem cdf_gaussianReal_toNNReal_eq {v : ℝ} (hv : 0 < v) (d : ℝ) :
    cdf (gaussianReal 0 v.toNNReal) d = 1 - gaussianQ (d / Real.sqrt v) := by
  have hint := integrable_gaussian_scaled hv
  have hsplit : (∫ t in Iic d, (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(t ^ 2 / (2 * v)))) +
      (∫ t in Ioi d, (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * v)))) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    exact integral_gaussian_scaled_eq_one hv
  rw [integral_gaussian_scaled_Iic hv d, integral_gaussian_scaled_Ioi hv d] at hsplit
  linarith

/-- Lower bound on centered Gaussian CDF increments inside the window `[-3 * √v, 3 * √v]`. -/
theorem cdf_gaussianReal_sub_ge {v x₁ x₂ : ℝ} (hv : 0 < v) (hx : x₁ ≤ x₂)
    (h1 : |x₁ / Real.sqrt v| ≤ 3) (h2 : |x₂ / Real.sqrt v| ≤ 3) :
    (x₂ - x₁) / (1000 * Real.sqrt v) ≤
      cdf (gaussianReal 0 v.toNNReal) x₂ - cdf (gaussianReal 0 v.toNNReal) x₁ := by
  have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [← integral_gaussian_scaled_Iic hv x₂, ← integral_gaussian_scaled_Iic hv x₁]
  set φ : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v)))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hv
  have hsplit : (∫ t in Iic x₁, φ t) + ∫ t in Ioc x₁ x₂, φ t = ∫ t in Iic x₂, φ t := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hφ_int.integrableOn hφ_int.integrableOn, Iic_union_Ioc_eq_Iic hx]
  have hsub_eq : (∫ t in Iic x₂, φ t) - ∫ t in Iic x₁, φ t = ∫ t in Ioc x₁ x₂, φ t := by
    linarith
  rw [hsub_eq]
  have hpt : ∀ t ∈ Ioc x₁ x₂, (1000 * Real.sqrt v)⁻¹ ≤ φ t := fun t ht ↦ by
    have ht_abs : |t / Real.sqrt v| ≤ 3 := by
      have hle1 : x₁ / Real.sqrt v ≤ t / Real.sqrt v :=
        div_le_div_of_nonneg_right ht.1.le hsq_pos.le
      have hle2 : t / Real.sqrt v ≤ x₂ / Real.sqrt v :=
        div_le_div_of_nonneg_right ht.2 hsq_pos.le
      exact abs_le.mpr ⟨(abs_le.mp h1).1.trans hle1, hle2.trans (abs_le.mp h2).2⟩
    have hpdf := inv_thousand_le_gaussianPDFReal_of_abs_le_three ht_abs
    rw [gaussianPDFReal_def] at hpdf
    simp only [NNReal.coe_one, mul_one, sub_zero] at hpdf
    have hφ_eq : φ t = (Real.sqrt v)⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t / Real.sqrt v) ^ 2 / 2)) := by
      dsimp only [φ]
      have hsq : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
        Real.sqrt_mul (by positivity) v
      have hexp : -(t ^ 2 / (2 * v)) = -(t / Real.sqrt v) ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt hv.le]; ring
      rw [hsq, mul_inv, hexp]; ring
    rw [hφ_eq]
    calc (1000 * Real.sqrt v)⁻¹ = (Real.sqrt v)⁻¹ * (1 / 1000) := by ring
      _ ≤ (Real.sqrt v)⁻¹ *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t / Real.sqrt v) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hpdf (by positivity)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1000 * Real.sqrt v)⁻¹) (Ioc x₁ x₂) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono := setIntegral_mono_on hconst_int hφ_int.integrableOn measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx)] at hmono
  simpa only [div_eq_mul_inv] using hmono

/-- Global CDF approximation error for any nonnegative density `g` satisfying a two-sided local
Gaussian sandwich on `|r| ≤ c₂ * √Bsq * √B₀sq` and outer tail bounds `≤ Cout / √Bsq`. -/
theorem condCdf_center_error {B₀sq Bsq vs CF CE Cout c₂ : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq) (h1B : 1 ≤ Real.sqrt Bsq)
    (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs) (hvs_hi : vs ≤ 2 * B₀sq)
    (hc₂ : 0 < c₂) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE)
    (hCE_c2 : 16 * CE * c₂ ≤ 1) (hCF_B : CF ≤ Real.sqrt Bsq)
    {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : ∀ r : ℝ, 0 ≤ g r)
    (hsand : ∀ r : ℝ, |r| ≤ c₂ * Real.sqrt Bsq * Real.sqrt B₀sq →
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
          Real.exp (-(CF / Real.sqrt Bsq +
            CE * |r| ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3))) ≤ g r ∧
      g r ≤ ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))) *
          Real.exp (CF / Real.sqrt Bsq +
            CE * |r| ^ 3 / (Real.sqrt Bsq * (Real.sqrt B₀sq) ^ 3)))
    (hout_hi : ∫ r in Ioi (c₂ * Real.sqrt Bsq * Real.sqrt B₀sq), g r ≤ Cout / Real.sqrt Bsq)
    (hout_lo : ∫ r in Iio (-(c₂ * Real.sqrt Bsq * Real.sqrt B₀sq)), g r ≤ Cout / Real.sqrt Bsq)
    (u : ℝ) :
    |(∫ r in Iic u, g r) - cdf (gaussianReal 0 vs.toNNReal) u| ≤
      (8 * CF + 792 * CE + 2 * Cout + 16 / c₂ ^ 2) / Real.sqrt Bsq := by
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  set R := c₂ * B * B₀
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq.le
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq.le
  have hvs_pos : 0 < vs := by linarith
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  set φ : ℝ → ℝ := fun r ↦ (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs)))
  set g38 : ℝ → ℝ := fun r ↦
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * r ^ 2 / (8 * vs)))
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r ↦ by dsimp only [φ]; positivity
  have hg38_nn : ∀ r : ℝ, 0 ≤ g38 r := fun r ↦ by dsimp only [g38]; positivity
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  have hg38_int : Integrable g38 volume := by
    have h4v : 0 < 4 * vs := by positivity
    refine ((integrable_gaussian_scaled h4v).const_mul 2).mono' (by fun_prop)
      (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (hg38_nn r)]
    have hsqrt : Real.sqrt (2 * Real.pi * (4 * vs)) = 2 * Real.sqrt (2 * Real.pi * vs) := by
      rw [show 2 * Real.pi * (4 * vs) = 2 ^ 2 * (2 * Real.pi * vs) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hexp : -(3 * r ^ 2 / (8 * vs)) ≤ -(r ^ 2 / (2 * (4 * vs))) := by
      have h1 : 0 ≤ r ^ 2 / (4 * vs) := by positivity
      have h2 : 3 * r ^ 2 / (8 * vs) - r ^ 2 / (2 * (4 * vs)) = r ^ 2 / (4 * vs) := by
        field_simp [hvs_pos.ne']; ring
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * vs))⁻¹ = 2 * (Real.sqrt (2 * Real.pi * (4 * vs)))⁻¹ := by
      rw [hsqrt, mul_inv]; ring
    dsimp only [g38]; rw [hinv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (by positivity)) (by norm_num)
  have hr3_le : ∀ r : ℝ, |r| ^ 3 ≤ vs * Real.sqrt vs + (Real.sqrt vs)⁻¹ * r ^ 4 := fun r ↦ by
    rcases le_total |r| (Real.sqrt vs) with hle | hge
    · have h1 : |r| ^ 3 ≤ (Real.sqrt vs) ^ 3 := pow_le_pow_left₀ (abs_nonneg r) hle 3
      have h2 : (Real.sqrt vs) ^ 3 = vs * Real.sqrt vs := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt hvs_pos.le]
      linarith [show 0 ≤ (Real.sqrt vs)⁻¹ * r ^ 4 by positivity]
    · have hmul : |r| ^ 3 * Real.sqrt vs ≤ r ^ 4 := by
        calc |r| ^ 3 * Real.sqrt vs ≤ |r| ^ 3 * |r| :=
              mul_le_mul_of_nonneg_left hge (by positivity)
          _ = |r| ^ 4 := by ring
          _ = r ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      have hle' : |r| ^ 3 ≤ (Real.sqrt vs)⁻¹ * r ^ 4 := by
        rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hvs_pos)]; exact hmul
      linarith [show 0 ≤ vs * Real.sqrt vs by positivity]
  have hpow3_int : Integrable (fun r : ℝ ↦ |r| ^ 3 * g38 r) volume := by
    have hdom := (hg38_int.const_mul (vs * Real.sqrt vs)).add
      ((integrable_pow4_exp_neg_sq hvs_pos).const_mul (Real.sqrt vs)⁻¹)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg r) 3) (hg38_nn r))]
    calc |r| ^ 3 * g38 r ≤ (vs * Real.sqrt vs + (Real.sqrt vs)⁻¹ * r ^ 4) * g38 r :=
          mul_le_mul_of_nonneg_right (hr3_le r) (hg38_nn r)
      _ = vs * Real.sqrt vs * g38 r + (Real.sqrt vs)⁻¹ * (r ^ 4 * g38 r) := by ring
  have hdom_all : Integrable (fun r : ℝ ↦
      (Iio (-R)).indicator (fun x ↦ g x + φ x) r + (Ioi R).indicator (fun x ↦ g x + φ x) r +
        (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r)) volume :=
    ((((hg_int.add hφ_int).indicator measurableSet_Iio).add
      ((hg_int.add hφ_int).indicator measurableSet_Ioi)).add
      (hg38_int.const_mul _)).add (hpow3_int.const_mul _)
  have he1_le_4 : Real.exp 1 ≤ 4 := by
    have he12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have he12_pos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hpt : ∀ r : ℝ, |g r - φ r| ≤
      (Iio (-R)).indicator (fun x ↦ g x + φ x) r + (Ioi R).indicator (fun x ↦ g x + φ x) r +
        (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) := fun r ↦ by
    have h_tri : |g r - φ r| ≤ g r + φ r :=
      (abs_sub_le (g r) 0 (φ r)).trans_eq (by
        rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hg_nn r), abs_of_nonneg (hφ_nn r)])
    by_cases hlo : r < -R
    · rw [Set.indicator_of_mem (mem_Iio.mpr hlo)]
      have hnn1 : 0 ≤ (Ioi R).indicator (fun x ↦ g x + φ x) r :=
        Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _
      have hnn2 : 0 ≤ (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) :=
        add_nonneg (mul_nonneg (by positivity) (hg38_nn r))
          (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (abs_nonneg r) 3) (hg38_nn r)))
      linarith
    · by_cases hhi : R < r
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hhi)]
        have hnn1 : 0 ≤ (Iio (-R)).indicator (fun x ↦ g x + φ x) r :=
          Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _
        have hnn2 : 0 ≤ (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) :=
          add_nonneg (mul_nonneg (by positivity) (hg38_nn r))
            (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (abs_nonneg r) 3) (hg38_nn r)))
        linarith
      · have hr_abs : |r| ≤ R := abs_le.mpr ⟨not_lt.mp hlo, not_lt.mp hhi⟩
        have hst := hsand r hr_abs
        set e : ℝ := CF / B + CE * |r| ^ 3 / (B * B₀ ^ 3)
        have he_nn : 0 ≤ e := by dsimp only [e]; positivity
        have hsub := abs_sub_le_of_exp_sandwich (hφ_nn r) he_nn hst.1 hst.2
        have he_up : e ≤ 1 + r ^ 2 / (8 * vs) := by
          have hcf1 : CF / B ≤ 1 := (div_le_one hB_pos).mpr hCF_B
          have hqt : CE * |r| ^ 3 / (B * B₀ ^ 3) ≤ r ^ 2 / (8 * vs) := by
            have h3r : |r| ^ 3 = |r| * r ^ 2 := by rw [← sq_abs r]; ring
            have hid : CE * |r| ^ 3 / (B * B₀ ^ 3) = (CE * c₂) * (|r| / R) * (r ^ 2 / B₀sq) := by
              rw [h3r, ← hB₀_sq]; dsimp only [R]; field_simp [hc₂.ne', hB_pos.ne', hB₀_pos.ne']
            have hce1 : CE * c₂ ≤ 1 / 16 := by linarith
            have hr1 : |r| / R ≤ 1 := by
              rw [div_le_one (by dsimp only [R]; positivity)]; exact hr_abs
            have hr_nn : 0 ≤ |r| / R := by positivity
            have h2 : (CE * c₂) * (|r| / R) ≤ (1 / 16 : ℝ) := by
              nlinarith [show 0 ≤ CE * c₂ by positivity]
            have h3 : (1 / 16 : ℝ) * (r ^ 2 / B₀sq) ≤ r ^ 2 / (8 * vs) := by
              rw [show (1 / 16 : ℝ) * (r ^ 2 / B₀sq) = r ^ 2 / (16 * B₀sq) by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have h4 : r ^ 2 * (8 * vs) ≤ r ^ 2 * (16 * B₀sq) :=
                mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
              linarith
            rw [hid]
            exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h3
          dsimp only [e]; linarith
        have hexp_φ : φ r * Real.exp e ≤ 4 * g38 r := by
          have hprod : Real.exp (-(r ^ 2 / (2 * vs))) * Real.exp (1 + r ^ 2 / (8 * vs)) =
              Real.exp 1 * Real.exp (-(3 * r ^ 2 / (8 * vs))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hvs_pos.ne']; ring
          dsimp only [φ, g38]
          calc (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs))) * Real.exp e
              ≤ (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(r ^ 2 / (2 * vs))) *
                  Real.exp (1 + r ^ 2 / (8 * vs)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he_up) (by positivity)
            _ = (Real.sqrt (2 * Real.pi * vs))⁻¹ *
                  (Real.exp (-(r ^ 2 / (2 * vs))) * Real.exp (1 + r ^ 2 / (8 * vs))) := by ring
            _ = Real.exp 1 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
                  Real.exp (-(3 * r ^ 2 / (8 * vs)))) := by rw [hprod]; ring
            _ ≤ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
                  Real.exp (-(3 * r ^ 2 / (8 * vs)))) :=
                mul_le_mul_of_nonneg_right he1_le_4 (by positivity)
        have hcore : |g r - φ r| ≤
            (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) := calc
          |g r - φ r| ≤ φ r * (e * Real.exp e) := hsub
          _ = e * (φ r * Real.exp e) := by ring
          _ ≤ e * (4 * g38 r) := mul_le_mul_of_nonneg_left hexp_φ he_nn
          _ = (4 * CF / B) * g38 r + (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) := by
              dsimp only [e]; ring
        have hnn_ind : 0 ≤ (Iio (-R)).indicator (fun x ↦ g x + φ x) r +
            (Ioi R).indicator (fun x ↦ g x + φ x) r :=
          add_nonneg (Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _)
            (Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _)
        linarith
  have hgauss_tail : gaussianQ (R / Real.sqrt vs) ≤ (8 / c₂ ^ 2) / B := by
    have hq := gaussianQ_le_two_mul_exp (by positivity : 0 ≤ R / Real.sqrt vs)
    have harg : (c₂ ^ 2 / 4) * Bsq ≤ (R / Real.sqrt vs) ^ 2 / 2 := by
      dsimp only [R]; rw [div_pow, Real.sq_sqrt hvs_pos.le, mul_pow, mul_pow, hB_sq, hB₀_sq,
        div_div, le_div_iff₀ (by positivity)]
      calc (c₂ ^ 2 / 4) * Bsq * (vs * 2) ≤ (c₂ ^ 2 / 4) * Bsq * ((2 * B₀sq) * 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = c₂ ^ 2 * Bsq * B₀sq := by ring
    have hinv := exp_neg_le_inv_of_pos (by positivity : 0 < (c₂ ^ 2 / 4) * Bsq)
    have hB_le_Bsq : B ≤ Bsq := by rw [← hB_sq]; nlinarith
    calc gaussianQ (R / Real.sqrt vs)
        ≤ 2 * Real.exp (-((R / Real.sqrt vs) ^ 2 / 2)) := hq
      _ ≤ 2 * Real.exp (-((c₂ ^ 2 / 4) * Bsq)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ 2 * (1 / ((c₂ ^ 2 / 4) * Bsq)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (8 / c₂ ^ 2) / Bsq := by ring
      _ ≤ (8 / c₂ ^ 2) / B := div_le_div_of_nonneg_left (by positivity) hB_pos hB_le_Bsq
  have hout_φ_hi : ∫ r in Ioi R, φ r ≤ (8 / c₂ ^ 2) / B := by
    rw [integral_gaussian_scaled_Ioi hvs_pos R]; exact hgauss_tail
  have hout_φ_lo : ∫ r in Iio (-R), φ r ≤ (8 / c₂ ^ 2) / B := by
    have hsub : ∫ r in Iio (-R), φ r ≤ ∫ r in Iic (-R), φ r :=
      setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
        (Eventually.of_forall fun r hr ↦ le_of_lt hr)
    have hvs_ne : vs.toNNReal ≠ 0 := by intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
    have hcdf : ∫ r in Iic (-R), φ r = gaussianQ (R / Real.sqrt vs) := by
      rw [integral_gaussian_scaled_Iic hvs_pos (-R), cdf_gaussianReal_zero_neg hvs_ne R,
        cdf_gaussianReal_toNNReal_eq hvs_pos R]; ring
    exact hsub.trans (hcdf ▸ hgauss_tail)
  have hvs3 : vs * Real.sqrt vs ≤ 3 * B₀ ^ 3 := by
    have hsq : Real.sqrt vs ≤ 3 / 2 * B₀ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc vs * Real.sqrt vs ≤ (2 * B₀sq) * (3 / 2 * B₀) :=
          mul_le_mul hvs_hi hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 3 * (B₀sq * B₀) := by ring
      _ = 3 * B₀ ^ 3 := by rw [← hB₀_sq]; ring
  have hpow3_bd : ∫ r : ℝ, |r| ^ 3 * g38 r ≤ 198 * B₀ ^ 3 := by
    have hr3_int : Integrable (fun r : ℝ ↦
        vs * Real.sqrt vs * g38 r + (Real.sqrt vs)⁻¹ * (r ^ 4 * g38 r)) volume :=
      (hg38_int.const_mul _).add ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _)
    have hm := integral_mono hpow3_int hr3_int fun r ↦ by
      calc |r| ^ 3 * g38 r ≤ (vs * Real.sqrt vs + (Real.sqrt vs)⁻¹ * r ^ 4) * g38 r :=
            mul_le_mul_of_nonneg_right (hr3_le r) (hg38_nn r)
        _ = vs * Real.sqrt vs * g38 r + (Real.sqrt vs)⁻¹ * (r ^ 4 * g38 r) := by ring
    rw [integral_add (hg38_int.const_mul _) ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _),
      integral_const_mul (vs * Real.sqrt vs) g38,
      integral_const_mul (Real.sqrt vs)⁻¹ (fun r ↦ r ^ 4 * g38 r)] at hm
    have h1 : ∫ r : ℝ, g38 r ≤ 2 := integral_gaussian_three_eighths_le hvs_pos
    have h2 : ∫ r : ℝ, r ^ 4 * g38 r ≤ 64 * vs ^ 2 :=
      integral_pow4_mul_gaussian_three_eighths_le hvs_pos
    have h3 : (Real.sqrt vs)⁻¹ * (64 * vs ^ 2) = 64 * (vs * Real.sqrt vs) := by
      have hsq : Real.sqrt vs * Real.sqrt vs = vs := Real.mul_self_sqrt hvs_pos.le
      calc (Real.sqrt vs)⁻¹ * (64 * vs ^ 2)
          = (Real.sqrt vs)⁻¹ * (64 * vs * (Real.sqrt vs * Real.sqrt vs)) := by rw [hsq]; ring
        _ = 64 * (vs * Real.sqrt vs) := by field_simp [(Real.sqrt_pos.mpr hvs_pos).ne']
    calc ∫ r : ℝ, |r| ^ 3 * g38 r
        ≤ vs * Real.sqrt vs * 2 + (Real.sqrt vs)⁻¹ * (64 * vs ^ 2) :=
          hm.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = 66 * (vs * Real.sqrt vs) := by rw [h3]; ring
      _ ≤ 66 * (3 * B₀ ^ 3) := by linarith
      _ = 198 * B₀ ^ 3 := by ring
  have hnorm := norm_integral_le_integral_norm
    (f := fun r ↦ g r - φ r) (μ := volume.restrict (Iic u))
  rw [Real.norm_eq_abs, integral_sub hg_int.integrableOn hφ_int.integrableOn,
    integral_gaussian_scaled_Iic hvs_pos u] at hnorm
  have hmono := setIntegral_mono_on (s := Iic u) (hg_int.sub hφ_int).norm.integrableOn
    hdom_all.integrableOn measurableSet_Iic fun r _ ↦ (Real.norm_eq_abs _).trans_le (hpt r)
  have hsub_all := setIntegral_le_integral (s := Iic u) hdom_all (ae_of_all _ fun r ↦ by
    have hnn1 : 0 ≤ (Iio (-R)).indicator (fun x ↦ g x + φ x) r :=
      Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _
    have hnn2 : 0 ≤ (Ioi R).indicator (fun x ↦ g x + φ x) r :=
      Set.indicator_nonneg (fun x _ ↦ add_nonneg (hg_nn x) (hφ_nn x)) _
    have hnn3 : 0 ≤ (4 * CF / B) * g38 r := mul_nonneg (by positivity) (hg38_nn r)
    have hnn4 : 0 ≤ (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r) :=
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (abs_nonneg r) 3) (hg38_nn r))
    exact add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4)
  have hsum_int : ∫ r : ℝ, ((Iio (-R)).indicator (fun x ↦ g x + φ x) r +
      (Ioi R).indicator (fun x ↦ g x + φ x) r + (4 * CF / B) * g38 r +
      (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r)) =
      ((∫ r in Iio (-R), g r) + (∫ r in Iio (-R), φ r)) +
      ((∫ r in Ioi R, g r) + (∫ r in Ioi R, φ r)) +
      (4 * CF / B) * (∫ r : ℝ, g38 r) +
      (4 * CE / (B * B₀ ^ 3)) * (∫ r : ℝ, |r| ^ 3 * g38 r) := by
    let t₁ : ℝ → ℝ := (Iio (-R)).indicator (fun x ↦ g x + φ x)
    let t₂ : ℝ → ℝ := (Ioi R).indicator (fun x ↦ g x + φ x)
    let t₃ : ℝ → ℝ := fun r ↦ (4 * CF / B) * g38 r
    let t₄ : ℝ → ℝ := fun r ↦ (4 * CE / (B * B₀ ^ 3)) * (|r| ^ 3 * g38 r)
    have hgf : Integrable (fun x ↦ g x + φ x) volume := hg_int.add hφ_int
    have ht₁ : Integrable t₁ volume := hgf.indicator measurableSet_Iio
    have ht₂ : Integrable t₂ volume := hgf.indicator measurableSet_Ioi
    have ht₃ : Integrable t₃ volume := hg38_int.const_mul _
    have ht₄ : Integrable t₄ volume := hpow3_int.const_mul _
    change ∫ r : ℝ, t₁ r + t₂ r + t₃ r + t₄ r = _
    rw [integral_add (f := fun r ↦ t₁ r + t₂ r + t₃ r) (g := t₄)
        ((ht₁.add ht₂).add ht₃) ht₄,
      integral_add (f := fun r ↦ t₁ r + t₂ r) (g := t₃) (ht₁.add ht₂) ht₃,
      integral_add (f := t₁) (g := t₂) ht₁ ht₂]
    dsimp only [t₁, t₂, t₃, t₄]
    rw [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
      integral_add (f := g) (g := φ) hg_int.integrableOn hφ_int.integrableOn,
      integral_add (f := g) (g := φ) hg_int.integrableOn hφ_int.integrableOn,
      integral_const_mul (4 * CF / B) g38,
      integral_const_mul (4 * CE / (B * B₀ ^ 3)) (fun r ↦ |r| ^ 3 * g38 r)]
  refine hnorm.trans (hmono.trans (hsub_all.trans ?_))
  rw [hsum_int]
  have hg38_le : ∫ r : ℝ, g38 r ≤ 2 := integral_gaussian_three_eighths_le hvs_pos
  have h4CE : (4 * CE / (B * B₀ ^ 3)) * (∫ r : ℝ, |r| ^ 3 * g38 r) ≤ 792 * CE / B := by
    calc (4 * CE / (B * B₀ ^ 3)) * (∫ r : ℝ, |r| ^ 3 * g38 r)
        ≤ (4 * CE / (B * B₀ ^ 3)) * (198 * B₀ ^ 3) :=
          mul_le_mul_of_nonneg_left hpow3_bd (by positivity)
      _ = 792 * CE / B := by field_simp [hB_pos.ne', hB₀_pos.ne']; ring
  calc ((∫ r in Iio (-R), g r) + (∫ r in Iio (-R), φ r)) +
        ((∫ r in Ioi R, g r) + (∫ r in Ioi R, φ r)) +
        (4 * CF / B) * (∫ r : ℝ, g38 r) +
        (4 * CE / (B * B₀ ^ 3)) * (∫ r : ℝ, |r| ^ 3 * g38 r)
      ≤ (Cout / B + (8 / c₂ ^ 2) / B) + (Cout / B + (8 / c₂ ^ 2) / B) +
          (4 * CF / B) * 2 + 792 * CE / B := by
        refine add_le_add (add_le_add (add_le_add (add_le_add hout_lo hout_φ_lo)
          (add_le_add hout_hi hout_φ_hi)) (mul_le_mul_of_nonneg_left hg38_le (by positivity))) h4CE
    _ = (8 * CF + 792 * CE + 2 * Cout + 16 / c₂ ^ 2) / B := by ring

/-- Central-window conditional quantile deviation bound on `|t - t₀| ≤ 2 * √vs` from a CDF error
bound `≤ Cctr / √Bsq`. -/
theorem condDev_center_of_cdf_err {B₀sq Bsq vs Cctr t₀ t v₀ : ℝ}
    (hB₀sq : 0 < B₀sq) (hBsq : 0 < Bsq) (hvs_lo : (1 / 2 : ℝ) * B₀sq ≤ vs)
    (hCctr : 0 < Cctr) (hB_ctr : 2000 * Cctr ≤ Real.sqrt Bsq)
    (herr : |cdf (gaussianReal 0 vs.toNNReal) (t - t₀) - cdf (gaussianReal 0 B₀sq.toNNReal) v₀| ≤
      Cctr / Real.sqrt Bsq)
    (hctr : |t - t₀| ≤ 2 * Real.sqrt vs) :
    |(t - t₀) / Real.sqrt (vs / B₀sq) - v₀| ≤ 2000 * Cctr * (Real.sqrt B₀sq / Real.sqrt Bsq) := by
  set B := Real.sqrt Bsq
  set B₀ := Real.sqrt B₀sq
  set a := vs / B₀sq
  set y := (t - t₀) / Real.sqrt a
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq
  have hvs_pos : 0 < vs := by linarith
  have ha_pos : 0 < a := by positivity
  have hy_div : y / B₀ = (t - t₀) / Real.sqrt vs := by
    dsimp only [y, a, B₀]
    rw [Real.sqrt_div hvs_pos.le B₀sq, div_div_eq_mul_div, mul_comm, div_div]
    field_simp [hB₀_pos.ne', (Real.sqrt_pos.mpr hvs_pos).ne']
  have hcdf_eq : cdf (gaussianReal 0 B₀sq.toNNReal) y =
      cdf (gaussianReal 0 vs.toNNReal) (t - t₀) := by
    rw [cdf_gaussianReal_toNNReal_eq hB₀sq y, cdf_gaussianReal_toNNReal_eq hvs_pos (t - t₀), hy_div]
  rw [← hcdf_eq] at herr
  set δ := 2000 * Cctr * (B₀ / B)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_div : δ / B₀ ≤ 1 := by
    dsimp only [δ]; rw [show 2000 * Cctr * (B₀ / B) / B₀ = 2000 * Cctr / B by
      field_simp [hB₀_pos.ne', hB_pos.ne'], div_le_one hB_pos]
    exact hB_ctr
  have habs_y : |y / B₀| ≤ 2 := by
    rw [hy_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvs_pos),
      div_le_iff₀ (Real.sqrt_pos.mpr hvs_pos)]
    exact hctr
  have habs_y3 : |y / B₀| ≤ 3 := habs_y.trans (by norm_num)
  have hδB₀_nn : 0 ≤ δ / B₀ := div_nonneg hδ_pos.le hB₀_pos.le
  have habs_lo : |(y - δ) / B₀| ≤ 3 := by
    rw [sub_div]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hδB₀_nn]; linarith)
  have habs_hi : |(y + δ) / B₀| ≤ 3 := by
    rw [add_div]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hδB₀_nn]; linarith)
  have hlo_inc : δ / (1000 * B₀) ≤
      cdf (gaussianReal 0 B₀sq.toNNReal) y - cdf (gaussianReal 0 B₀sq.toNNReal) (y - δ) := by
    simpa only [show Real.sqrt B₀sq = B₀ from rfl, show y - (y - δ) = δ by ring] using
      cdf_gaussianReal_sub_ge hB₀sq (by linarith : y - δ ≤ y) habs_lo habs_y3
  have hhi_inc : δ / (1000 * B₀) ≤
      cdf (gaussianReal 0 B₀sq.toNNReal) (y + δ) - cdf (gaussianReal 0 B₀sq.toNNReal) y := by
    simpa only [show Real.sqrt B₀sq = B₀ from rfl, show y + δ - y = δ by ring] using
      cdf_gaussianReal_sub_ge hB₀sq (by linarith : y ≤ y + δ) habs_y3 habs_hi
  have hgap : δ / (1000 * B₀) = 2 * (Cctr / B) := by
    dsimp only [δ]; field_simp [hB₀_pos.ne', hB_pos.ne']; ring
  have hgap_gt : Cctr / B < δ / (1000 * B₀) := by
    rw [hgap]; linarith [div_pos hCctr hB_pos]
  have hlo_lt : cdf (gaussianReal 0 B₀sq.toNNReal) (y - δ) <
      cdf (gaussianReal 0 B₀sq.toNNReal) v₀ := by
    linarith [(abs_le.mp herr).2, hlo_inc, hgap_gt]
  have hhi_lt : cdf (gaussianReal 0 B₀sq.toNNReal) v₀ <
      cdf (gaussianReal 0 B₀sq.toNNReal) (y + δ) := by
    linarith [(abs_le.mp herr).1, hhi_inc, hgap_gt]
  have hmono := (cdf (gaussianReal 0 B₀sq.toNNReal)).mono
  have hv_lo : y - δ < v₀ := by
    by_contra hle; exact absurd (hmono (not_lt.mp hle)) hlo_lt.not_ge
  have hv_hi : v₀ < y + δ := by
    by_contra hle; exact absurd (hmono (not_lt.mp hle)) hhi_lt.not_ge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CenterBounds

end ProbabilityTheory
