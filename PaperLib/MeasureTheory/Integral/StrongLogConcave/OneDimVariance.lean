/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.OneDimSmooth
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# One-Dimensional Strongly Log-Concave Variance Bound

This file proves the one-dimensional Brascamp--Lieb variance bound for arbitrary measurable
strongly log-concave probability densities on `ℝ` via convex mollification and compact exhaustion
on top of `MeasureTheory.variance_id_logConcaveMeasure_le_of_contDiff_three`.

## Main declarations

* `MeasureTheory.variance_le_inv_of_logConcave_mul_exp`: if `p : ℝ → ℝ` is a measurable
  probability density (`0 ≤ p`, `∫ p = 1`) such that
  `t ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)` is `TauCeti.LogConcave` with `0 < κ`,
  then `variance id (volume.withDensity (ENNReal.ofReal ∘ p)) ≤ κ⁻¹`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ContDiff Convolution NNReal ENNReal

namespace MeasureTheory

/-! ### General 1D Strongly Log-Concave Variance Bound via Convex Smoothing -/

section OneDimGeneral

/-- Symmetric convolution of a convex function on `ℝ` with a centered normalized bump is `C^∞`,
convex, and dominates the original function pointwise. -/
private theorem contDiff_convex_ge_normed_convolution {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (ρ : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ (∞ : ℕ∞ω) (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ∧
      ConvexOn ℝ Set.univ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ∧
      ∀ t : ℝ, g t ≤ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t := by
  have hg_cont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hg_cont.locallyIntegrable
  have hconv_ex : ∀ x : ℝ, Integrable (fun s : ℝ ↦ ρ.normed volume s * g (x - s)) volume := by
    intro x
    have h1 := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable hg_cont x
    simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h1
  have hconv : ConvexOn ℝ Set.univ
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hconv_ex x).const_mul a) ((hconv_ex y).const_mul b)]
    refine integral_mono (hconv_ex (a * x + b * y))
      (((hconv_ex x).const_mul a).add ((hconv_ex y).const_mul b)) fun s ↦ ?_
    have hpt : g (a * x + b * y - s) ≤ a * g (x - s) + b * g (y - s) := by
      have hb' : b = 1 - a := by linarith
      have harg : a * x + b * y - s = a • (x - s) + b • (y - s) := by
        simp only [smul_eq_mul, hb']; ring
      rw [harg]
      simpa only [smul_eq_mul] using hg.2 trivial trivial ha hb hab
    have hρnn : 0 ≤ ρ.normed volume s := ρ.nonneg_normed s
    nlinarith
  have hge : ∀ t : ℝ, g t ≤ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t := by
    intro t
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hneg : ∫ s, ρ.normed volume s * g (t - s) = ∫ s, ρ.normed volume s * g (t + s) := by
      rw [← integral_neg_eq_self (fun s : ℝ ↦ ρ.normed volume s * g (t + s)) volume]
      congr 1; ext s
      rw [ρ.normed_neg s, sub_eq_add_neg]
    have hcomp_int : Integrable (fun s : ℝ ↦ ρ.normed volume s * g (t + s)) volume := by
      refine (hconv_ex t).comp_neg.congr (.of_forall fun s ↦ ?_)
      simp only [ρ.normed_neg s, sub_neg_eq_add]
    have h2 : 2 * ∫ s, ρ.normed volume s * g (t - s) =
        ∫ s, ρ.normed volume s * (g (t - s) + g (t + s)) := by
      calc 2 * ∫ s, ρ.normed volume s * g (t - s)
          = (∫ s, ρ.normed volume s * g (t - s)) + ∫ s, ρ.normed volume s * g (t + s) := by
            rw [two_mul, ← hneg]
        _ = ∫ s, (ρ.normed volume s * g (t - s) + ρ.normed volume s * g (t + s)) :=
            (integral_add (hconv_ex t) hcomp_int).symm
        _ = ∫ s, ρ.normed volume s * (g (t - s) + g (t + s)) := by
            congr 1; ext s; ring
    have hle : 2 * g t ≤ ∫ s, ρ.normed volume s * (g (t - s) + g (t + s)) := by
      have hconst : 2 * g t = ∫ s, ρ.normed volume s * (2 * g t) := by
        rw [integral_mul_const, ρ.integral_normed, one_mul]
      rw [hconst]
      have hsum_int : Integrable (fun s : ℝ ↦ ρ.normed volume s * (g (t - s) + g (t + s))) volume :=
        ((hconv_ex t).add hcomp_int).congr (.of_forall fun s ↦ by simp only [Pi.add_apply]; ring)
      refine integral_mono (ρ.integrable_normed.mul_const (2 * g t)) hsum_int fun s ↦ ?_
      have hmid : g t ≤ (2 : ℝ)⁻¹ * g (t - s) + (2 : ℝ)⁻¹ * g (t + s) := by
        have harg : t = (2 : ℝ)⁻¹ • (t - s) + (2 : ℝ)⁻¹ • (t + s) := by
          simp only [smul_eq_mul]; ring
        conv_lhs => rw [harg]
        simpa only [smul_eq_mul] using
          hg.2 trivial trivial (by norm_num) (by norm_num) (by norm_num)
      have hρnn : 0 ≤ ρ.normed volume s := ρ.nonneg_normed s
      nlinarith
    linarith
  exact ⟨hcd, hconv, hge⟩

/-- Moment-ratio expression for the variance of `id` under `logConcaveMeasure W`. -/
private theorem variance_id_logConcaveMeasure_eq_moments {κ : ℝ} {W : ℝ → ℝ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) :
    variance (id : ℝ → ℝ) (logConcaveMeasure W) =
      (logConcavePartition W)⁻¹ * (∫ t : ℝ, t ^ 2 * Real.exp (-W t)) -
      ((logConcavePartition W)⁻¹ * (∫ t : ℝ, t * Real.exp (-W t))) ^ 2 := by
  have : IsProbabilityMeasure (logConcaveMeasure W) :=
    hW.isProbabilityMeasure_logConcaveMeasure hκ
  rw [variance_eq_sub (hW.memLp_id_two_logConcaveMeasure hκ)]
  have hint1 : ∫ t : ℝ, id t ∂(logConcaveMeasure W) =
      (logConcavePartition W)⁻¹ * ∫ t : ℝ, t * Real.exp (-W t) := by
    rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hW.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hW.logConcaveDensity_pos hκ _).le, logConcaveDensity_def,
      smul_eq_mul, id_eq, ← integral_const_mul]
    congr 1; ext t; ring
  have hint2 : ∫ t : ℝ, (id ^ 2 : ℝ → ℝ) t ∂(logConcaveMeasure W) =
      (logConcavePartition W)⁻¹ * ∫ t : ℝ, t ^ 2 * Real.exp (-W t) := by
    rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hW.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hW.logConcaveDensity_pos hκ _).le, logConcaveDensity_def,
      smul_eq_mul, Pi.pow_apply, id_eq, ← integral_const_mul]
    congr 1; ext t; ring
  rw [hint1, hint2]

/-- Integrability of `|t| ^ k * exp (-W t)` for any `κ`-strongly convex potential `W : ℝ → ℝ`. -/
private theorem integrable_abs_pow_mul_exp_neg_of_strongConvexOn {κ : ℝ} {W : ℝ → ℝ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-W t)) volume := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hW.exists_gaussian_envelope_logConcaveDensity hκ
  have hZ : 0 < logConcavePartition W := hW.logConcavePartition_pos hκ
  have hpow : Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-α * t ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (half_pos hα)).const_mul
      (1 + (2 / α) ^ k * (k.factorial : ℝ))).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases ht1 : |t| ≤ 1
    · have h1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
      have h2 : Real.exp (-α * t ^ 2) ≤ Real.exp (-(α / 2) * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      have h3 : (0 : ℝ) ≤ (2 / α) ^ k * (k.factorial : ℝ) := by positivity
      calc |t| ^ k * Real.exp (-α * t ^ 2)
          ≤ 1 * Real.exp (-(α / 2) * t ^ 2) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ ≤ (1 + (2 / α) ^ k * (k.factorial : ℝ)) * Real.exp (-(α / 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · push Not at ht1
      have ht_le : |t| ^ k ≤ (t ^ 2) ^ k :=
        pow_le_pow_left₀ (abs_nonneg t) (by rw [← sq_abs]; nlinarith) k
      have hfac : (α / 2 * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (α / 2 * t ^ 2) :=
        Real.pow_div_factorial_le_exp _ (by positivity) k
      have hfac' : (t ^ 2) ^ k ≤
          (2 / α) ^ k * (k.factorial : ℝ) * Real.exp (α / 2 * t ^ 2) := by
        rw [mul_pow] at hfac
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hfac
        have h2 : (α / 2) ^ k * (2 / α) ^ k = 1 := by
          rw [← mul_pow]; field_simp [hα.ne']; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / α) k)
        have h4 : (2 / α) ^ k * ((α / 2) ^ k * (t ^ 2) ^ k) = (t ^ 2) ^ k := by
          rw [← mul_assoc, mul_comm ((2 / α) ^ k), h2, one_mul]
        linarith
      have hmul := mul_le_mul_of_nonneg_right (ht_le.trans hfac') (Real.exp_pos (-α * t ^ 2)).le
      have hexp_eq : Real.exp (α / 2 * t ^ 2) * Real.exp (-α * t ^ 2) =
          Real.exp (-(α / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcomb : |t| ^ k * Real.exp (-α * t ^ 2) ≤
          (2 / α) ^ k * (k.factorial : ℝ) * Real.exp (-(α / 2) * t ^ 2) := by
        linarith [hmul, show (2 / α) ^ k * (k.factorial : ℝ) * Real.exp (α / 2 * t ^ 2) *
            Real.exp (-α * t ^ 2) =
            (2 / α) ^ k * (k.factorial : ℝ) * Real.exp (-(α / 2) * t ^ 2) by
          rw [mul_assoc, hexp_eq]]
      nlinarith [Real.exp_pos (-(α / 2) * t ^ 2)]
  refine (hpow.const_mul (logConcavePartition W * C)).mono'
    ((continuous_abs.pow k).mul
      (Real.continuous_exp.comp hW.continuous_of_univ.neg)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb := hbound t
  rw [logConcaveDensity_def, Real.norm_eq_abs, sq_abs] at hb
  have h1 : Real.exp (-W t) ≤ logConcavePartition W * C * Real.exp (-α * t ^ 2) := by
    have := mul_le_mul_of_nonneg_left hb hZ.le
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul] at this
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg t) k)
  linarith

/-- For any convex function `g : ℝ → ℝ` on `Set.univ` and `0 < κ`, the strongly log-concave
measure with potential `t ↦ g t + (κ / 2) * t ^ 2` satisfies `variance id ≤ κ⁻¹`. -/
private theorem variance_id_logConcaveMeasure_add_quad_le {κ : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hg : ConvexOn ℝ Set.univ g) :
    variance (id : ℝ → ℝ) (logConcaveMeasure (fun t : ℝ ↦ g t + (κ / 2) * t ^ 2)) ≤ κ⁻¹ := by
  set V : ℝ → ℝ := fun t ↦ g t + (κ / 2) * t ^ 2
  have hV : StrongConvexOn Set.univ κ V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    simpa only [V, Real.norm_eq_abs, sq_abs, add_sub_cancel_right] using hg
  have : IsProbabilityMeasure (logConcaveMeasure V) := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hg_cont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  set ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  set g_n : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  set V_n : ℕ → ℝ → ℝ := fun n t ↦ g_n n t + (κ / 2) * t ^ 2
  have hprop (n : ℕ) := contDiff_convex_ge_normed_convolution hg (ρ n)
  have hV_n_var (n : ℕ) : variance (id : ℝ → ℝ) (logConcaveMeasure (V_n n)) ≤ κ⁻¹ := by
    have hcd3 : ContDiff ℝ 3 (V_n n) :=
      ((hprop n).1.of_le (by simp)).add (contDiff_const.mul (contDiff_id.pow 2))
    refine variance_id_logConcaveMeasure_le_of_contDiff_three hκ hcd3 fun t ↦ ?_
    have hgn_cd2 : ContDiff ℝ 2 (g_n n) := (hprop n).1.of_le (by simp)
    have hgn_d2_nn : 0 ≤ deriv (deriv (g_n n)) t := by
      have hmono : Monotone (deriv (g_n n)) := fun x y hxy ↦
        (hprop n).2.1.monotoneOn_deriv (fun s _ ↦ hgn_cd2.differentiable (by decide) s)
          trivial trivial hxy
      exact hmono.deriv_nonneg
    have hd1 : deriv (V_n n) = fun s ↦ deriv (g_n n) s + κ * s := by
      ext s
      have h1 : HasDerivAt (g_n n) (deriv (g_n n) s) s :=
        (hgn_cd2.differentiable (by decide) s).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ ↦ (κ / 2) * u ^ 2) (κ * s) s := by
        convert ((hasDerivAt_pow 2 s).const_mul (κ / 2)) using 1; ring
      exact (h1.add h2).deriv
    rw [hd1]
    have h1 : HasDerivAt (deriv (g_n n)) (deriv (deriv (g_n n)) t) t :=
      ((hgn_cd2.deriv' (n := 1)).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have hsum : HasDerivAt (fun s : ℝ ↦ deriv (g_n n) s + κ * s)
        (deriv (deriv (g_n n)) t + κ) t := h1.add h2
    rw [hsum.deriv]
    linarith
  have hdom_exp : ∀ n t, Real.exp (-V_n n t) ≤ Real.exp (-V t) := fun n t ↦
    Real.exp_le_exp.mpr (by simp only [V_n, V]; linarith [(hprop n).2.2 t])
  have htend_pt : ∀ t, Tendsto (fun n ↦ Real.exp (-V_n n t)) atTop (𝓝 (Real.exp (-V t))) := by
    intro t
    have hgt : Tendsto (fun n ↦ g_n n t) atTop (𝓝 (g t)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hg_cont t
    exact Real.continuous_exp.continuousAt.tendsto.comp ((hgt.add tendsto_const_nhds).neg)
  have hV_n_cont (n : ℕ) : Continuous (V_n n) :=
    (hprop n).1.continuous.add (continuous_const.mul (continuous_id.pow 2))
  have hZ_tend : Tendsto (fun n ↦ logConcavePartition (V_n n)) atTop
      (𝓝 (logConcavePartition V)) := by
    simp_rw [logConcavePartition_def]
    exact tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-V t))
      (fun n ↦ (Real.continuous_exp.comp (hV_n_cont n).neg).aestronglyMeasurable)
      (hV.integrable_exp_neg hκ) (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom_exp n t)
      (.of_forall htend_pt)
  have hM1_tend : Tendsto (fun n ↦ ∫ t : ℝ, t * Real.exp (-V_n n t)) atTop
      (𝓝 (∫ t : ℝ, t * Real.exp (-V t))) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ |t| ^ 1 * Real.exp (-V t))
      (fun n ↦ (continuous_id.mul
        (Real.continuous_exp.comp (hV_n_cont n).neg)).aestronglyMeasurable)
      (integrable_abs_pow_mul_exp_neg_of_strongConvexOn hκ hV 1)
      (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
        exact mul_le_mul_of_nonneg_left (hdom_exp n t) (abs_nonneg t))
      (.of_forall fun t ↦ (htend_pt t).const_mul t)
  have hM2_tend : Tendsto (fun n ↦ ∫ t : ℝ, t ^ 2 * Real.exp (-V_n n t)) atTop
      (𝓝 (∫ t : ℝ, t ^ 2 * Real.exp (-V t))) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ |t| ^ 2 * Real.exp (-V t))
      (fun n ↦ ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp (hV_n_cont n).neg)).aestronglyMeasurable)
      (integrable_abs_pow_mul_exp_neg_of_strongConvexOn hκ hV 2)
      (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (Real.exp_pos _),
          sq_abs]
        exact mul_le_mul_of_nonneg_left (hdom_exp n t) (sq_nonneg t))
      (.of_forall fun t ↦ (htend_pt t).const_mul (t ^ 2))
  have hV_n_sc (n : ℕ) : StrongConvexOn Set.univ κ (V_n n) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    simpa only [V_n, Real.norm_eq_abs, sq_abs, add_sub_cancel_right] using (hprop n).2.1
  have hvar_tend : Tendsto (fun n ↦ variance (id : ℝ → ℝ) (logConcaveMeasure (V_n n))) atTop
      (𝓝 (variance (id : ℝ → ℝ) (logConcaveMeasure V))) := by
    simp_rw [variance_id_logConcaveMeasure_eq_moments hκ (hV_n_sc _),
      variance_id_logConcaveMeasure_eq_moments hκ hV]
    exact ((hZ_tend.inv₀ (hV.logConcavePartition_pos hκ).ne').mul hM2_tend).sub
      (((hZ_tend.inv₀ (hV.logConcavePartition_pos hκ).ne').mul hM1_tend).pow 2)
  exact le_of_tendsto hvar_tend (.of_forall hV_n_var)

/-- Piecewise affine extension of a convex function on `[a, b]` (`a < b`) with supporting slopes
`mL` at `a` and `mR` at `b` is convex on `Set.univ`. -/
private theorem convexOn_affineExtension_Icc {u : ℝ → ℝ} {a b mL mR : ℝ} (hab : a < b)
    (hu : ConvexOn ℝ (Icc a b) u)
    (hL : ∀ t ∈ Icc a b, u a + mL * (t - a) ≤ u t)
    (hR : ∀ t ∈ Icc a b, u b + mR * (t - b) ≤ u t) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦
      if t < a then u a + mL * (t - a)
      else if b < t then u b + mR * (t - b)
      else u t) := by
  set f : ℝ → ℝ := fun t ↦
    if t < a then u a + mL * (t - a)
    else if b < t then u b + mR * (t - b)
    else u t
  have hfa : ∀ t : ℝ, u a + mL * (t - a) ≤ f t := by
    intro t; simp only [f]
    split_ifs with h1 h2
    · exact le_rfl
    · have h1' := hL b ⟨hab.le, le_rfl⟩
      have h2' := hR a ⟨le_rfl, hab.le⟩
      nlinarith
    · exact hL t ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hfb : ∀ t : ℝ, u b + mR * (t - b) ≤ f t := by
    intro t; simp only [f]
    split_ifs with h1 h2
    · have h1' := hL b ⟨hab.le, le_rfl⟩
      have h2' := hR a ⟨le_rfl, hab.le⟩
      nlinarith
    · exact le_rfl
    · exact hR t ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hfeq : ∀ t ∈ Icc a b, f t = u t := fun t ht ↦ by
    simp only [f, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]
  -- Helper: if `x ≤ z ≤ y` with `z = α * x + β * y` (`α + β = 1`), and `u z ≤ (1 - t) u p + t u q`
  -- for `p < q` with `t = (z - p) / (q - p)`, then for `s = (u q - u p) / (q - p)`,
  -- `(1 - t) u p + t u q = α (u p + s (x - p)) + β (u p + s (y - p))`.
  have hsecant : ∀ (p q α β x y : ℝ), p < q → α + β = 1 →
      (1 - (α * x + β * y - p) / (q - p)) * u p + ((α * x + β * y - p) / (q - p)) * u q =
        α * (u p + ((u q - u p) / (q - p)) * (x - p)) +
        β * (u p + ((u q - u p) / (q - p)) * (y - p)) := by
    intro p q α β x y hpq hαβ
    have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
    have hβ : β = 1 - α := by linarith
    subst hβ
    field_simp [hqp]
    ring
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := α * x + β * y
  by_cases hza : z < a
  · simp only [f, hza, ↓reduceIte]
    have hβ' : β = 1 - α := by linarith
    have hlin : u a + mL * (z - a) = α * (u a + mL * (x - a)) + β * (u a + mL * (y - a)) := by
      simp only [z, hβ']; ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hfa x) hα) (mul_le_mul_of_nonneg_left (hfa y) hβ)
  · by_cases hzb : b < z
    · simp only [f, hza, hzb, ↓reduceIte]
      have hβ' : β = 1 - α := by linarith
      have hlin : u b + mR * (z - b) = α * (u b + mR * (x - b)) + β * (u b + mR * (y - b)) := by
        simp only [z, hβ']; ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (hfb x) hα) (mul_le_mul_of_nonneg_left (hfb y) hβ)
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp [z]
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have hα1 : α = 1 := by linarith
        subst hα1; simp [z]
      wlog hxy : x ≤ y generalizing x y α β
      · have hcomm : β * y + α * x = z := by simp only [z]; ring
        have := this y trivial x trivial β α hβ hα (by linarith) (by rwa [hcomm]) (by rwa [hcomm])
          hβ_pos hα_pos (le_of_not_ge hxy)
        rw [hcomm] at this; linarith
      have hβ' : β = 1 - α := by linarith
      have hxz : x ≤ z := by simp only [z, hβ']; nlinarith
      have hzy : z ≤ y := by simp only [z, hβ']; nlinarith
      have hx_le_b : x ≤ b := hxz.trans (not_lt.mp hzb)
      have ha_le_y : a ≤ y := (not_lt.mp hza).trans hzy
      have hz_mem : z ∈ Icc a b := ⟨not_lt.mp hza, not_lt.mp hzb⟩
      rw [hfeq z hz_mem]
      by_cases hxa : x < a
      · by_cases hyb : b < y
        · set t := (z - a) / (b - a)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz_mem.1) (sub_pos.mpr hab).le
          have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hz_mem.2 a)
          have hz_ab : z = (1 - t) • a + t • b := by
            simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hab).ne']; ring
          have huz : u z ≤ (1 - t) * u a + t * u b := by
            conv_lhs => rw [hz_ab]
            simpa only [smul_eq_mul] using hu.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
              (by linarith) ht0 (by ring)
          set s := (u b - u a) / (b - a)
          have hmL_le_s : mL ≤ s :=
            (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hL b ⟨hab.le, le_rfl⟩])
          have hs_le_mR : s ≤ mR :=
            (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hR a ⟨le_rfl, hab.le⟩])
          have hfx_eq : f x = u a + mL * (x - a) := by simp [f, hxa]
          have hfy_eq : f y = u b + mR * (y - b) := by simp [f, not_lt.mpr ha_le_y, hyb]
          have hx_ineq : u a + s * (x - a) ≤ f x := by rw [hfx_eq]; nlinarith
          have hy_ineq : u a + s * (y - a) ≤ f y := by
            rw [hfy_eq]
            have : u a + s * (y - a) = u b + s * (y - b) := by
              simp only [s]; field_simp [(sub_pos.mpr hab).ne']; ring
            rw [this]; nlinarith
          have hcomb := hsecant a b α β x y hab hαβ
          linarith [huz, mul_le_mul_of_nonneg_left hx_ineq hα,
            mul_le_mul_of_nonneg_left hy_ineq hβ]
        · have hy_mem : y ∈ Icc a b := ⟨ha_le_y, not_lt.mp hyb⟩
          rw [hfeq y hy_mem]
          have hlt : a < y := by
            by_contra hle; push Not at hle
            have hya : y = a := le_antisymm hle ha_le_y
            have hza' : z < a := by simp only [z, hya, hβ']; nlinarith
            exact hza hza'
          set t := (z - a) / (y - a)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz_mem.1) (sub_pos.mpr hlt).le
          have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hzy a)
          have hz_ay : z = (1 - t) • a + t • y := by
            simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hlt).ne']; ring
          have huz : u z ≤ (1 - t) * u a + t * u y := by
            conv_lhs => rw [hz_ay]
            simpa only [smul_eq_mul] using hu.2 ⟨le_rfl, hab.le⟩ hy_mem (by linarith) ht0 (by ring)
          set s := (u y - u a) / (y - a)
          have hmL_le_s : mL ≤ s :=
            (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [hL y hy_mem])
          have hfx_eq : f x = u a + mL * (x - a) := by simp [f, hxa]
          have hx_ineq : u a + s * (x - a) ≤ f x := by rw [hfx_eq]; nlinarith
          have hy_eq : u a + s * (y - a) = u y := by
            simp only [s]; field_simp [(sub_pos.mpr hlt).ne']; ring
          have hcomb := hsecant a y α β x y hlt hαβ
          rw [hy_eq] at hcomb
          linarith [huz, mul_le_mul_of_nonneg_left hx_ineq hα]
      · by_cases hyb : b < y
        · have hx_mem : x ∈ Icc a b := ⟨not_lt.mp hxa, hx_le_b⟩
          rw [hfeq x hx_mem]
          have hlt : x < b := by
            by_contra hge; push Not at hge
            have hxb : x = b := le_antisymm hx_le_b hge
            have hzb' : b < z := by simp only [z, hxb, hβ']; nlinarith
            exact hzb hzb'
          set t := (z - x) / (b - x)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxz) (sub_pos.mpr hlt).le
          have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hz_mem.2 x)
          have hz_xb : z = (1 - t) • x + t • b := by
            simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hlt).ne']; ring
          have huz : u z ≤ (1 - t) * u x + t * u b := by
            conv_lhs => rw [hz_xb]
            simpa only [smul_eq_mul] using hu.2 hx_mem ⟨hab.le, le_rfl⟩ (by linarith) ht0 (by ring)
          set s := (u b - u x) / (b - x)
          have hs_le_mR : s ≤ mR :=
            (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [hR x hx_mem])
          have hfy_eq : f y = u b + mR * (y - b) := by simp [f, not_lt.mpr ha_le_y, hyb]
          have hy_ineq : u x + s * (y - x) ≤ f y := by
            rw [hfy_eq]
            have : u x + s * (y - x) = u b + s * (y - b) := by
              simp only [s]; field_simp [(sub_pos.mpr hlt).ne']; ring
            rw [this]; nlinarith
          have hcomb := hsecant x b α β x y hlt hαβ
          simp only [sub_self, mul_zero, add_zero] at hcomb
          linarith [huz, mul_le_mul_of_nonneg_left hy_ineq hβ]
        · have hx_mem : x ∈ Icc a b := ⟨not_lt.mp hxa, hx_le_b⟩
          have hy_mem : y ∈ Icc a b := ⟨ha_le_y, not_lt.mp hyb⟩
          rw [hfeq x hx_mem, hfeq y hy_mem]
          simpa only [smul_eq_mul, z] using hu.2 hx_mem hy_mem hα hβ hαβ

/-- **1D strongly log-concave variance bound**: if `p : ℝ → ℝ` is a measurable probability density
(`0 ≤ p`, `∫ p = 1`) such that `t ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)` is
log-concave with `0 < κ`, then `variance id (volume.withDensity (ENNReal.ofReal ∘ p)) ≤ κ⁻¹`. -/
theorem variance_le_inv_of_logConcave_mul_exp {κ : ℝ} {p : ℝ → ℝ}
    (hκ : 0 < κ) (hp_meas : Measurable p) (hp_nn : ∀ t, 0 ≤ p t)
    (hp_int : ∫ t : ℝ, p t = 1)
    (hlc : TauCeti.LogConcave (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t))) :
    variance (id : ℝ → ℝ) (volume.withDensity (fun t ↦ ENNReal.ofReal (p t))) ≤ κ⁻¹ := by
  set μ := volume.withDensity (fun t ↦ ENNReal.ofReal (p t))
  set q : ℝ → ℝ := fun t ↦ Real.exp ((κ / 2) * t ^ 2) * p t
  have hS_conv : Convex ℝ {t : ℝ | 0 < p t} := by
    have heq : {t : ℝ | 0 < p t} = {t : ℝ | 0 < ENNReal.ofReal (q t)} := by
      ext t
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_pos, q]
      exact ⟨fun h ↦ mul_pos (Real.exp_pos _) h,
        fun h ↦ pos_of_mul_pos_right h (Real.exp_pos _).le⟩
    rw [heq]; exact hlc.convex_gt 0
  set S : Set ℝ := {t : ℝ | 0 < p t}
  have hS_pos : 0 < volume S := by
    by_contra hzero; push Not at hzero
    have hzero' : volume S = 0 := le_antisymm hzero bot_le
    have hae : p =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hzero'] with t ht
      exact le_antisymm (not_lt.mp ht) (hp_nn t)
    have : ∫ t : ℝ, p t = 0 := by rw [integral_congr_ae hae]; simp
    linarith
  have hS_nontriv : ∃ c₁ c₂, c₁ ∈ S ∧ c₂ ∈ S ∧ c₁ < c₂ := by
    by_contra h; push Not at h
    have hsub : S.Subsingleton := fun x hx y hy ↦ le_antisymm (h y x hy hx) (h x y hx hy)
    exact hS_pos.ne' (hsub.countable.measure_zero volume)
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ := hS_nontriv
  set I : Set ℝ := interior S
  have hI_open : IsOpen I := isOpen_interior
  have hI_conv : Convex ℝ I := hS_conv.interior
  have hI_sub : I ⊆ S := interior_subset
  set c₀ := (c₁ + c₂) / 2
  have hc_mid : c₀ ∈ I := by
    have hsub : Ioo c₁ c₂ ⊆ S := fun x hx ↦
      (convex_iff_ordConnected.mp hS_conv).out hc₁ hc₂ ⟨hx.1.le, hx.2.le⟩
    exact interior_maximal hsub isOpen_Ioo
      ⟨by simp only [c₀]; linarith, by simp only [c₀]; linarith⟩
  have hS_diff_ae : ∀ᵐ t : ℝ, t ∈ S → t ∈ I := by
    have hsub_fin : (S \ I).Countable := by
      have h1 : S \ I ⊆ {x ∈ S | ∀ y ∈ S, x ≤ y} ∪ {x ∈ S | ∀ y ∈ S, y ≤ x} := by
        intro x ⟨hxS, hxI⟩
        by_contra hnot
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
        obtain ⟨y₁, hy₁S, hy₁x⟩ := hnot.1 hxS
        obtain ⟨y₂, hy₂S, hxy₂⟩ := hnot.2 hxS
        have hIoo : Ioo y₁ y₂ ⊆ S := fun t ht ↦
          (convex_iff_ordConnected.mp hS_conv).out hy₁S hy₂S ⟨ht.1.le, ht.2.le⟩
        exact hxI (interior_maximal hIoo isOpen_Ioo ⟨hy₁x, hxy₂⟩)
      have hmin : {x ∈ S | ∀ y ∈ S, x ≤ y}.Subsingleton :=
        fun x hx y hy ↦ le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
      have hmax : {x ∈ S | ∀ y ∈ S, y ≤ x}.Subsingleton :=
        fun x hx y hy ↦ le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
      exact (hmin.countable.union hmax.countable).mono h1
    filter_upwards [compl_mem_ae_iff.mpr (hsub_fin.measure_zero volume)] with t ht htS
    by_contra htI; exact ht ⟨htS, htI⟩
  set u : ℝ → ℝ := fun t ↦ -Real.log (q t)
  have hu_conv : ConvexOn ℝ I u := by
    refine ⟨hI_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hqx : 0 < q x := mul_pos (Real.exp_pos _) (hI_sub hx)
    have hqy : 0 < q y := mul_pos (Real.exp_pos _) (hI_sub hy)
    have hqz : 0 < q (a • x + b • y) :=
      mul_pos (Real.exp_pos _) (hI_sub (hI_conv hx hy ha hb hab))
    have hlc_pt := hlc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
    rw [ENNReal.ofReal_rpow_of_pos hqx, ENNReal.ofReal_rpow_of_pos hqy,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hqx.le a)] at hlc_pt
    have hreal : q x ^ a * q y ^ b ≤ q (a • x + b • y) :=
      (ENNReal.ofReal_le_ofReal_iff hqz.le).mp hlc_pt
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hqx a) (Real.rpow_pos_of_pos hqy b)) hreal
    rw [Real.log_mul (Real.rpow_pos_of_pos hqx a).ne' (Real.rpow_pos_of_pos hqy b).ne',
      Real.log_rpow hqx, Real.log_rpow hqy] at hlog
    simp only [u, smul_eq_mul] at hlog ⊢; linarith
  set m₀ : ℝ := derivWithin u (Ioi c₀) c₀
  have hℓ_le : ∀ t ∈ I, u c₀ + m₀ * (t - c₀) ≤ u t := by
    intro t ht
    have hc₀_int : c₀ ∈ interior I := by rwa [hI_open.interior_eq]
    rcases lt_trichotomy c₀ t with hlt | rfl | hgt
    · have h1 := hu_conv.rightDeriv_le_slope_of_mem_interior hc₀_int ht hlt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
    · simp
    · have h1 := (hu_conv.slope_le_leftDeriv_of_mem_interior ht hc₀_int hgt).trans
        (hu_conv.leftDeriv_le_rightDeriv_of_mem_interior hc₀_int)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h1
      linarith
  -- Exhaust `I` by increasing compact intervals `[a n, b n] ⊂ I` with `a n < c₀ < b n`.
  have hexh : ∃ a b : ℕ → ℝ, (∀ n, a n < c₀ ∧ c₀ < b n) ∧
      (∀ n, Icc (a n) (b n) ⊆ I) ∧ (∀ n, a (n + 1) ≤ a n ∧ b n ≤ b (n + 1)) ∧
      (⋃ n : ℕ, Icc (a n) (b n)) = I := by
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hI_open c₀ hc_mid
    have h_left : ∃ a : ℕ → ℝ, (∀ n, a n < c₀) ∧ (∀ n, Icc (a n) c₀ ⊆ I) ∧
        (∀ n, a (n + 1) ≤ a n) ∧ ∀ t ∈ I, t < c₀ → ∃ n, a n ≤ t := by
      by_cases hbdd : BddBelow I
      · set L := sInf I
        have hL_lt : L < c₀ := by
          have : c₀ - δ₀ / 2 ∈ I := hball₀ (by
            rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
              abs_of_pos (half_pos hδ₀)]; linarith)
          exact (csInf_le hbdd this).trans_lt (by linarith)
        refine ⟨fun n ↦ L + (c₀ - L) / ((n : ℝ) + 2), fun n ↦ ?_, fun n t ht ↦ ?_,
          fun n ↦ ?_, fun t ht htc ↦ ?_⟩
        · have h1 : (c₀ - L) / ((n : ℝ) + 2) < c₀ - L :=
            div_lt_self (sub_pos.mpr hL_lt) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        · have ha_gt_L : L < L + (c₀ - L) / ((n : ℝ) + 2) := by
            have : 0 < (c₀ - L) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hL_lt) (by positivity)
            linarith
          obtain ⟨w, hwI, hw_lt⟩ := exists_lt_of_csInf_lt ⟨c₀, hc_mid⟩ ha_gt_L
          exact (convex_iff_ordConnected.mp hI_conv).out hwI hc_mid ⟨hw_lt.le.trans ht.1, ht.2⟩
        · have hle : ((n : ℝ) + 2) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
          have := div_le_div_of_nonneg_left (sub_pos.mpr hL_lt).le (by positivity) hle
          linarith
        · have hLt : L < t := by
            obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hI_open t ht
            have ht' : t - r / 2 ∈ I := hbr (by
              rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
                abs_of_pos (half_pos hr)]; linarith)
            exact (csInf_le hbdd ht').trans_lt (by linarith)
          obtain ⟨n, hn⟩ := exists_nat_gt ((c₀ - L) / (t - L))
          refine ⟨n, ?_⟩
          have h1 : (c₀ - L) / ((n : ℝ) + 2) ≤ t - L := by
            rw [div_le_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ (sub_pos.mpr hLt)).mp hn
            nlinarith [sub_pos.mpr hLt]
          linarith
      · refine ⟨fun n ↦ c₀ - ((n : ℝ) + 1), fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n],
          fun n t ht ↦ ?_, fun n ↦ by push_cast; linarith, fun t _ htc ↦ ?_⟩
        · have hnot : ¬ ∀ w ∈ I, c₀ - ((n : ℝ) + 1) ≤ w := fun h ↦ hbdd ⟨_, h⟩
          push Not at hnot
          obtain ⟨w, hwI, hw_lt⟩ := hnot
          exact (convex_iff_ordConnected.mp hI_conv).out hwI hc_mid ⟨hw_lt.le.trans ht.1, ht.2⟩
        · obtain ⟨n, hn⟩ := exists_nat_ge (c₀ - t)
          exact ⟨n, by linarith⟩
    have h_right : ∃ b : ℕ → ℝ, (∀ n, c₀ < b n) ∧ (∀ n, Icc c₀ (b n) ⊆ I) ∧
        (∀ n, b n ≤ b (n + 1)) ∧ ∀ t ∈ I, c₀ < t → ∃ n, t ≤ b n := by
      by_cases hbdd : BddAbove I
      · set R := sSup I
        have hR_gt : c₀ < R := by
          have : c₀ + δ₀ / 2 ∈ I := hball₀ (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
              abs_of_pos (half_pos hδ₀)]; linarith)
          exact lt_of_lt_of_le (by linarith) (le_csSup hbdd this)
        refine ⟨fun n ↦ R - (R - c₀) / ((n : ℝ) + 2), fun n ↦ ?_, fun n t ht ↦ ?_,
          fun n ↦ ?_, fun t ht hct ↦ ?_⟩
        · have h1 : (R - c₀) / ((n : ℝ) + 2) < R - c₀ :=
            div_lt_self (sub_pos.mpr hR_gt) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        · have hb_lt_R : R - (R - c₀) / ((n : ℝ) + 2) < R := by
            have : 0 < (R - c₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hR_gt) (by positivity)
            linarith
          obtain ⟨w, hwI, hw_gt⟩ := exists_lt_of_lt_csSup ⟨c₀, hc_mid⟩ hb_lt_R
          exact (convex_iff_ordConnected.mp hI_conv).out hc_mid hwI ⟨ht.1, ht.2.trans hw_gt.le⟩
        · have hle : ((n : ℝ) + 2) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
          have := div_le_div_of_nonneg_left (sub_pos.mpr hR_gt).le (by positivity) hle
          linarith
        · have htR : t < R := by
            obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hI_open t ht
            have ht' : t + r / 2 ∈ I := hbr (by
              rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
                abs_of_pos (half_pos hr)]; linarith)
            exact lt_of_lt_of_le (by linarith) (le_csSup hbdd ht')
          obtain ⟨n, hn⟩ := exists_nat_gt ((R - c₀) / (R - t))
          refine ⟨n, ?_⟩
          have h1 : (R - c₀) / ((n : ℝ) + 2) ≤ R - t := by
            rw [div_le_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ (sub_pos.mpr htR)).mp hn
            nlinarith [sub_pos.mpr htR]
          linarith
      · refine ⟨fun n ↦ c₀ + ((n : ℝ) + 1), fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n],
          fun n t ht ↦ ?_, fun n ↦ by push_cast; linarith, fun t _ hct ↦ ?_⟩
        · have hnot : ¬ ∀ w ∈ I, w ≤ c₀ + ((n : ℝ) + 1) := fun h ↦ hbdd ⟨_, h⟩
          push Not at hnot
          obtain ⟨w, hwI, hw_gt⟩ := hnot
          exact (convex_iff_ordConnected.mp hI_conv).out hc_mid hwI ⟨ht.1, ht.2.trans hw_gt.le⟩
        · obtain ⟨n, hn⟩ := exists_nat_ge (t - c₀)
          exact ⟨n, by linarith⟩
    obtain ⟨a, ha_lt, ha_sub, ha_anti, ha_cov⟩ := h_left
    obtain ⟨b, hb_gt, hb_sub, hb_mono, hb_cov⟩ := h_right
    refine ⟨a, b, fun n ↦ ⟨ha_lt n, hb_gt n⟩, fun n t ht ↦ ?_,
      fun n ↦ ⟨ha_anti n, hb_mono n⟩, ?_⟩
    · rcases le_total t c₀ with hle | hge
      · exact ha_sub n ⟨ht.1, hle⟩
      · exact hb_sub n ⟨hge, ht.2⟩
    · ext t; simp only [mem_iUnion, mem_Icc]
      refine ⟨fun ⟨n, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rcases le_total t c₀ with hle | hge
        · exact ha_sub n ⟨ht.1, hle⟩
        · exact hb_sub n ⟨hge, ht.2⟩
      · rcases lt_trichotomy t c₀ with hlt | rfl | hgt
        · obtain ⟨n, hn⟩ := ha_cov t ht hlt
          exact ⟨n, hn, hlt.le.trans (hb_gt n).le⟩
        · exact ⟨0, (ha_lt 0).le, (hb_gt 0).le⟩
        · obtain ⟨n, hn⟩ := hb_cov t ht hgt
          exact ⟨n, (ha_lt n).le.trans hgt.le, hn⟩
  obtain ⟨a, b, hab_c0, hab_sub, hab_mono, hab_union⟩ := hexh
  set mL : ℕ → ℝ := fun n ↦ derivWithin u (Iio (a n)) (a n)
  set mR : ℕ → ℝ := fun n ↦ derivWithin u (Ioi (b n)) (b n)
  set u_n : ℕ → ℝ → ℝ := fun n t ↦
    if t < a n then u (a n) + mL n * (t - a n)
    else if b n < t then u (b n) + mR n * (t - b n)
    else u t
  set pen : ℕ → ℝ → ℝ := fun n t ↦
    (n : ℝ) * ((max 0 (a n - t)) ^ 2 + (max 0 (t - b n)) ^ 2)
  set g_n : ℕ → ℝ → ℝ := fun n t ↦ u_n n t + pen n t
  have hu_n_conv : ∀ n, ConvexOn ℝ Set.univ (u_n n) := by
    intro n
    have ha_int : a n ∈ interior I := by
      rw [hI_open.interior_eq]; exact hab_sub n ⟨le_rfl, (hab_c0 n).1.le.trans (hab_c0 n).2.le⟩
    have hb_int : b n ∈ interior I := by
      rw [hI_open.interior_eq]; exact hab_sub n ⟨(hab_c0 n).1.le.trans (hab_c0 n).2.le, le_rfl⟩
    refine convexOn_affineExtension_Icc ((hab_c0 n).1.trans (hab_c0 n).2)
      (hu_conv.subset (hab_sub n) (convex_Icc _ _)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp
      · have h1 := (hu_conv.leftDeriv_le_rightDeriv_of_mem_interior ha_int).trans
          (hu_conv.rightDeriv_le_slope_of_mem_interior ha_int (hab_sub n ht) hlt)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp
      · have h1 := (hu_conv.slope_le_leftDeriv_of_mem_interior (hab_sub n ht) hb_int hlt).trans
          (hu_conv.leftDeriv_le_rightDeriv_of_mem_interior hb_int)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h1; linarith
  have hpen_conv : ∀ n, ConvexOn ℝ Set.univ (pen n) := by
    intro n
    have hsq_pos : ∀ {h : ℝ → ℝ}, ConvexOn ℝ Set.univ h → (∀ t, 0 ≤ h t) →
        ConvexOn ℝ Set.univ (fun t ↦ (h t) ^ 2) := by
      intro h hh hnn
      refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
      have h1 : h (α • x + β • y) ≤ α * h x + β * h y := by
        simpa only [smul_eq_mul] using hh.2 trivial trivial hα hβ hαβ
      have h2 : (h (α • x + β • y)) ^ 2 ≤ (α * h x + β * h y) ^ 2 :=
        sq_le_sq' (by linarith [hnn (α • x + β • y), hnn x, hnn y]) h1
      have h3 : (α * h x + β * h y) ^ 2 ≤ α * (h x) ^ 2 + β * (h y) ^ 2 := by
        have hβ' : β = 1 - α := by linarith
        have hid : α * (h x) ^ 2 + β * (h y) ^ 2 - (α * h x + β * h y) ^ 2 =
            α * β * (h x - h y) ^ 2 := by rw [hβ']; ring
        have hprod_nn : 0 ≤ α * β * (h x - h y) ^ 2 := by positivity
        linarith
      simpa only [smul_eq_mul] using h2.trans h3
    have h1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max 0 (a n - t)) :=
      (convexOn_const 0 convex_univ).sup
        ((convexOn_const (a n) convex_univ).sub (concaveOn_id convex_univ))
    have h2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max 0 (t - b n)) :=
      (convexOn_const 0 convex_univ).sup
        ((convexOn_id convex_univ).sub (concaveOn_const (b n) convex_univ))
    exact ((hsq_pos h1 fun _ ↦ le_max_left _ _).add
      (hsq_pos h2 fun _ ↦ le_max_left _ _)).smul (Nat.cast_nonneg n)
  have hg_n_conv : ∀ n, ConvexOn ℝ Set.univ (g_n n) := fun n ↦ (hu_n_conv n).add (hpen_conv n)
  have hℓ_le_un : ∀ (n : ℕ) (t : ℝ), u c₀ + m₀ * (t - c₀) ≤ u_n n t := by
    intro n t
    have ha_int : a n ∈ interior I := by
      rw [hI_open.interior_eq]; exact hab_sub n ⟨le_rfl, (hab_c0 n).1.le.trans (hab_c0 n).2.le⟩
    have hb_int : b n ∈ interior I := by
      rw [hI_open.interior_eq]; exact hab_sub n ⟨(hab_c0 n).1.le.trans (hab_c0 n).2.le, le_rfl⟩
    have hc₀_int : c₀ ∈ interior I := by rwa [hI_open.interior_eq]
    simp only [u_n]
    split_ifs with h1 h2
    · have hmL_le : mL n ≤ m₀ :=
        (hu_conv.leftDeriv_le_rightDeriv_of_mem_interior ha_int).trans
          (hu_conv.monotoneOn_rightDeriv ha_int hc₀_int (hab_c0 n).1.le)
      have h_at_a := hℓ_le (a n) (interior_subset ha_int)
      nlinarith
    · have hm0_le : m₀ ≤ mR n :=
        hu_conv.monotoneOn_rightDeriv hc₀_int hb_int (hab_c0 n).2.le
      have h_at_b := hℓ_le (b n) (interior_subset hb_int)
      nlinarith
    · exact hℓ_le t (hab_sub n ⟨not_lt.mp h1, not_lt.mp h2⟩)
  have hℓ_le_gn : ∀ (n : ℕ) (t : ℝ), u c₀ + m₀ * (t - c₀) ≤ g_n n t := fun n t ↦ by
    have hpen_nn : 0 ≤ pen n t := by simp only [pen]; positivity
    linarith [hℓ_le_un n t]
  set V_n : ℕ → ℝ → ℝ := fun n t ↦ g_n n t + (κ / 2) * t ^ 2
  have hvar_n : ∀ n, variance (id : ℝ → ℝ) (logConcaveMeasure (V_n n)) ≤ κ⁻¹ := fun n ↦
    variance_id_logConcaveMeasure_add_quad_le hκ (hg_n_conv n)
  have hcl_diff_zero : volume (closure I \ I) = 0 := by
    have hsub : (closure I \ I).Countable := by
      have h1 : closure I \ I ⊆
          {x ∈ closure I | ∀ y ∈ closure I, x ≤ y} ∪
          {x ∈ closure I | ∀ y ∈ closure I, y ≤ x} := by
        intro x ⟨hxC, hxI⟩
        by_contra hnot
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
        obtain ⟨y₁, hy₁C, hy₁x⟩ := hnot.1 hxC
        obtain ⟨y₂, hy₂C, hxy₂⟩ := hnot.2 hxC
        obtain ⟨w₁, hw₁I, hw₁x⟩ : ∃ w₁ ∈ I, w₁ < x :=
          (mem_closure_iff.mp hy₁C (Iio x) isOpen_Iio hy₁x).imp fun w hw ↦ ⟨hw.2, hw.1⟩
        obtain ⟨w₂, hw₂I, hxw₂⟩ : ∃ w₂ ∈ I, x < w₂ :=
          (mem_closure_iff.mp hy₂C (Ioi x) isOpen_Ioi hxy₂).imp fun w hw ↦ ⟨hw.2, hw.1⟩
        exact hxI ((convex_iff_ordConnected.mp hI_conv).out hw₁I hw₂I ⟨hw₁x.le, hxw₂.le⟩)
      have hmin : {x ∈ closure I | ∀ y ∈ closure I, x ≤ y}.Subsingleton :=
        fun x hx y hy ↦ le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
      have hmax : {x ∈ closure I | ∀ y ∈ closure I, y ≤ x}.Subsingleton :=
        fun x hx y hy ↦ le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
      exact (hmin.countable.union hmax.countable).mono h1
    exact hsub.measure_zero volume
  have hae_tend : ∀ᵐ t : ℝ, Tendsto (fun n ↦ Real.exp (-V_n n t)) atTop (𝓝 (p t)) := by
    filter_upwards [hS_diff_ae, compl_mem_ae_iff.mpr hcl_diff_zero] with t htSI htCl
    by_cases htI : t ∈ I
    · rw [← hab_union, mem_iUnion] at htI
      obtain ⟨N, hN⟩ := htI
      have hev : ∀ᶠ n in atTop, Real.exp (-V_n n t) = p t := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have ha_le : a n ≤ a N := by
          clear hN; induction hn with
          | refl => exact le_rfl
          | step _ ih => exact (hab_mono _).1.trans ih
        have hb_ge : b N ≤ b n := by
          clear hN ha_le; induction hn with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (hab_mono _).2
        have hmem : a n ≤ t ∧ t ≤ b n := ⟨ha_le.trans hN.1, hN.2.trans hb_ge⟩
        have hpen0 : pen n t = 0 := by
          simp only [pen, max_eq_left (sub_nonpos.mpr hmem.1), max_eq_left (sub_nonpos.mpr hmem.2),
            sq, mul_zero, add_zero]
        have hun : u_n n t = u t := by
          simp only [u_n, not_lt.mpr hmem.1, not_lt.mpr hmem.2, ↓reduceIte]
        have hqt : 0 < q t := mul_pos (Real.exp_pos _) (hI_sub (hab_sub n hmem))
        simp only [V_n, g_n, hun, hpen0, add_zero, u]
        rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hqt]
        simp only [q]
        calc Real.exp (κ / 2 * t ^ 2) * p t * Real.exp (-(κ / 2 * t ^ 2))
            = p t * (Real.exp (κ / 2 * t ^ 2) * Real.exp (-(κ / 2 * t ^ 2))) := by ring
          _ = p t := by rw [← Real.exp_add]; simp
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have ht_not_cl : t ∉ closure I := fun hc ↦ htCl ⟨hc, htI⟩
      have hpt0 : p t = 0 := by
        by_contra hne
        exact htI (htSI (lt_of_le_of_ne (hp_nn t) (Ne.symm hne)))
      rw [hpt0]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl t ht_not_cl
      have hpen_lb : ∀ n : ℕ, (n : ℝ) * δ ^ 2 ≤ pen n t := by
        intro n
        have ha_I : a n ∈ I := hab_sub n ⟨le_rfl, (hab_c0 n).1.le.trans (hab_c0 n).2.le⟩
        have hb_I : b n ∈ I := hab_sub n ⟨(hab_c0 n).1.le.trans (hab_c0 n).2.le, le_rfl⟩
        have ha_dist : δ ≤ |a n - t| := by
          by_contra hlt; push Not at hlt
          exact hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hlt) (subset_closure ha_I)
        have hb_dist : δ ≤ |b n - t| := by
          by_contra hlt; push Not at hlt
          exact hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hlt) (subset_closure hb_I)
        have hnot_in : t < a n ∨ b n < t := by
          by_contra h; push Not at h
          exact htI (hab_sub n ⟨h.1, h.2⟩)
        rcases hnot_in with hta | hbt
        · have h1 : δ ≤ a n - t := by rwa [abs_of_pos (sub_pos.mpr hta)] at ha_dist
          have h2 : δ ^ 2 ≤ (max 0 (a n - t)) ^ 2 := by
            rw [max_eq_right (sub_pos.mpr hta).le]; exact sq_le_sq' (by linarith) h1
          have h3 : 0 ≤ (max 0 (t - b n)) ^ 2 := sq_nonneg _
          simp only [pen]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        · have h1 : δ ≤ t - b n := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hbt)] at hb_dist; exact hb_dist
          have h2 : δ ^ 2 ≤ (max 0 (t - b n)) ^ 2 := by
            rw [max_eq_right (sub_pos.mpr hbt).le]; exact sq_le_sq' (by linarith) h1
          have h3 : 0 ≤ (max 0 (a n - t)) ^ 2 := sq_nonneg _
          simp only [pen]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hVn_top : Tendsto (fun n : ℕ ↦ V_n n t) atTop atTop := by
        have hlb : ∀ n : ℕ, u c₀ + m₀ * (t - c₀) + (κ / 2) * t ^ 2 + (n : ℝ) * δ ^ 2 ≤ V_n n t :=
          fun n ↦ by simp only [V_n, g_n]; linarith [hℓ_le_un n t, hpen_lb n]
        refine tendsto_atTop_mono hlb ?_
        exact tendsto_const_nhds.add_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ))
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hVn_top)
  set V_dom : ℝ → ℝ := fun t ↦ (u c₀ + m₀ * (t - c₀)) + (κ / 2) * t ^ 2
  have hV_dom : StrongConvexOn Set.univ κ V_dom := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have heq : (fun t : ℝ ↦ V_dom t - κ / 2 * ‖t‖ ^ 2) = fun t ↦ u c₀ + m₀ * (t - c₀) := by
      ext t; simp only [V_dom, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    refine ⟨convex_univ, fun x _ y _ α β _ _ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hβ' : β = 1 - α := by linarith
    rw [hβ']; ring_nf; exact le_rfl
  have hdom_exp : ∀ n t, Real.exp (-V_n n t) ≤ Real.exp (-V_dom t) := fun n t ↦
    Real.exp_le_exp.mpr (by simp only [V_n, V_dom]; linarith [hℓ_le_gn n t])
  have hV_n_sc (n : ℕ) : StrongConvexOn Set.univ κ (V_n n) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    simpa only [V_n, Real.norm_eq_abs, sq_abs, add_sub_cancel_right] using hg_n_conv n
  have hZ_tend : Tendsto (fun n ↦ logConcavePartition (V_n n)) atTop (𝓝 1) := by
    simp_rw [logConcavePartition_def]
    rw [← hp_int]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-V_dom t))
      (fun n ↦ (Real.continuous_exp.comp (hV_n_sc n).continuous_of_univ.neg).aestronglyMeasurable)
      (hV_dom.integrable_exp_neg hκ) (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom_exp n t)
      hae_tend
  have hM1_tend : Tendsto (fun n ↦ ∫ t : ℝ, t * Real.exp (-V_n n t)) atTop
      (𝓝 (∫ t : ℝ, t * p t)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ |t| ^ 1 * Real.exp (-V_dom t))
      (fun n ↦ (continuous_id.mul
        (Real.continuous_exp.comp (hV_n_sc n).continuous_of_univ.neg)).aestronglyMeasurable)
      (integrable_abs_pow_mul_exp_neg_of_strongConvexOn hκ hV_dom 1)
      (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
        exact mul_le_mul_of_nonneg_left (hdom_exp n t) (abs_nonneg t))
      (hae_tend.mono fun t ht ↦ ht.const_mul t)
  have hM2_tend : Tendsto (fun n ↦ ∫ t : ℝ, t ^ 2 * Real.exp (-V_n n t)) atTop
      (𝓝 (∫ t : ℝ, t ^ 2 * p t)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ |t| ^ 2 * Real.exp (-V_dom t))
      (fun n ↦ ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp (hV_n_sc n).continuous_of_univ.neg)).aestronglyMeasurable)
      (integrable_abs_pow_mul_exp_neg_of_strongConvexOn hκ hV_dom 2)
      (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (Real.exp_pos _),
          sq_abs]
        exact mul_le_mul_of_nonneg_left (hdom_exp n t) (sq_nonneg t))
      (hae_tend.mono fun t ht ↦ ht.const_mul (t ^ 2))
  have hp_le_dom_ae : ∀ᵐ t : ℝ, p t ≤ Real.exp (-V_dom t) :=
    hae_tend.mono fun t ht ↦ le_of_tendsto' ht fun n ↦ hdom_exp n t
  have hp_integrable : Integrable p volume :=
    (hV_dom.integrable_exp_neg hκ).mono' hp_meas.aestronglyMeasurable
      (hp_le_dom_ae.mono fun t ht ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn t)]; exact ht)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hp_integrable (ae_of_all _ hp_nn), hp_int,
      ENNReal.ofReal_one]
  have hμ_Lp2 : MemLp (id : ℝ → ℝ) 2 μ := by
    have hmeas : AEStronglyMeasurable (id : ℝ → ℝ) μ := continuous_id.aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    simp only [μ, ENNReal.toReal_ofNat, id_eq]
    rw [lintegral_withDensity_eq_lintegral_mul _ hp_meas.ennreal_ofReal
      (continuous_id'.measurable.eNorm.pow_const 2)]
    have hdom_e : ∀ᵐ t : ℝ, ENNReal.ofReal (p t) * ‖t‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (|t| ^ 2 * Real.exp (-V_dom t)) := by
      filter_upwards [hp_le_dom_ae] with t ht
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) (by norm_num),
        ← ENNReal.ofReal_mul (hp_nn t), Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg |t|])
    refine (lintegral_mono_ae hdom_e).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_pow_mul_exp_neg_of_strongConvexOn hκ hV_dom 2)
      (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hvar_μ : variance (id : ℝ → ℝ) μ = (∫ t : ℝ, t ^ 2 * p t) - (∫ t : ℝ, t * p t) ^ 2 := by
    rw [variance_eq_sub hμ_Lp2]
    have h1 : ∫ t : ℝ, id t ∂μ = ∫ t : ℝ, t * p t := by
      simp only [μ, id_eq]
      rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; ext t; rw [ENNReal.toReal_ofReal (hp_nn t), smul_eq_mul, mul_comm]
    have h2 : ∫ t : ℝ, (id ^ 2 : ℝ → ℝ) t ∂μ = ∫ t : ℝ, t ^ 2 * p t := by
      simp only [μ, Pi.pow_apply, id_eq]
      rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; ext t; rw [ENNReal.toReal_ofReal (hp_nn t), smul_eq_mul, mul_comm]
    rw [h1, h2]
  have hvar_tend : Tendsto (fun n ↦ variance (id : ℝ → ℝ) (logConcaveMeasure (V_n n))) atTop
      (𝓝 (variance (id : ℝ → ℝ) μ)) := by
    simp_rw [variance_id_logConcaveMeasure_eq_moments hκ (hV_n_sc _), hvar_μ]
    have hinv : Tendsto (fun n ↦ (logConcavePartition (V_n n))⁻¹) atTop (𝓝 1) := by
      simpa using hZ_tend.inv₀ one_ne_zero
    simpa using (hinv.mul hM2_tend).sub ((hinv.mul hM1_tend).pow 2)
  exact le_of_tendsto hvar_tend (.of_forall hvar_n)

end OneDimGeneral

end MeasureTheory
