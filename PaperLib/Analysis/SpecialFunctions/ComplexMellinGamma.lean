/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complex Mellin–Gamma Identities, Exponential Fourier–Mellin Limits, and Gaussian Delta Kernel

Extension of the complex Laplace–Gamma integral identity `∫ u in Ioi 0, exp (-(z * u)) * u^(s - 1)
= exp (-s * log z) * Γ(s)` to complex exponents `s` with `0 < s.re` and right half-plane
frequencies `0 < z.re`, boundary limits along `(δ, ε) → (0⁺, 0⁺)` at `z = ε + w`
(`w ∈ slitPlane`, `0 ≤ w.re`, including `w = ∓ I`) and `s = δ + i b` (`b ≠ 0`),
exponential Fourier–Mellin transforms over `ℝ` for `u = c * exp (∓ a x)` together with their
boundary limits, Gaussian-regularized oscillatory Fourier vanishing and approximate-identity
Dirac limits, and non-vanishing and reflection modulus properties on the imaginary axis.

## Main declarations

* `Complex.integrableOn_exp_neg_mul_cpow`, `Complex.integral_exp_neg_mul_cpow_eq`: complex
  Mellin–Gamma integrability and identity for `0 < s.re` and `0 < z.re`.
* `Complex.tendsto_integral_exp_neg_mul_cpow_slit`,
  `Complex.tendsto_integral_exp_neg_mul_cpow_sub_I`,
  `Complex.tendsto_integral_exp_neg_mul_cpow_add_I`: joint boundary limits as
  `(δ, ε) → (0⁺, 0⁺)` at `z = ε + w` (`w ∈ slitPlane`, `0 ≤ w.re`, in particular `w = ∓ I`)
  and `s = δ + i b` (`b ≠ 0`).
* `Complex.integrable_exp_fourier_mellin_neg_exp`,
  `Complex.integral_exp_fourier_mellin_neg_exp`,
  `Complex.tendsto_integral_exp_fourier_mellin_neg_exp_sub_I`,
  `Complex.tendsto_integral_exp_fourier_mellin_neg_exp_add_I`,
  `Complex.integrable_exp_fourier_mellin_pos_exp`,
  `Complex.integral_exp_fourier_mellin_pos_exp`,
  `Complex.tendsto_integral_exp_fourier_mellin_pos_exp_sub_I`,
  `Complex.tendsto_integral_exp_fourier_mellin_pos_exp_add_I`: exponential Fourier–Mellin
  transforms over `ℝ` for `c * exp (∓ a x)` and their boundary limits.
* `Complex.tendsto_fourier_gaussian_ne_zero`,
  `Complex.tendsto_fourier_gaussian_of_integrable`,
  `Complex.tendsto_fourier_gaussian_testFun`: Gaussian-regularized oscillatory Fourier vanishing
  for `ξ ≠ 0` and approximate-identity recovery of `f ν`.
* `Complex.Gamma_I_mul_ne_zero`, `Complex.norm_Gamma_I_mul_sq`,
  `Complex.Gamma_I_ne_Gamma_neg_I`, `Complex.not_forall_pos_Gamma_I_mul_cpow_eq`: non-vanishing and
  Euler reflection modulus formula on `i (ℝ \ {0})`, and sharpness witnesses separating `Γ(i)`
  from `Γ(-i)`.

## References

* Rakesh K Jha, Akhil U Nair, Prasant Samantray, Sashideep Gutti, *Generation and purification
  of excited spacetimes using Schwarzian derivative*, arXiv:2607.26693 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Complex Mellin–Gamma Identity on the Open Right Half-Plane -/

private lemma aestronglyMeasurable_exp_mul_cpow {S : Set ℝ} (hS : ∀ u ∈ S, (0 : ℝ) < u)
    (hm : MeasurableSet S) (z s : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1))
      (volume.restrict S) := by
  refine ContinuousOn.aestronglyMeasurable ?_ hm
  refine (by fun_prop : Continuous fun u : ℝ ↦ exp (-(z * (u : ℂ)))).continuousOn.mul ?_
  refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
  exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 (hS u hu))).comp
    continuous_ofReal.continuousAt

private lemma norm_exp_neg_mul_re_le {z : ℂ} {r u : ℝ} (hz : r ≤ z.re) (hu : 0 ≤ u) :
    Real.exp (-(z * (u : ℂ))).re ≤ Real.exp (-(r * u)) := by
  apply Real.exp_le_exp.mpr
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  nlinarith

private lemma integrableOn_real_exp_neg_mul_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) * u ^ (α - 1)) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun u : ℝ ↦ ‖exp (-((t : ℂ) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)‖)
      (Ioi (0 : ℝ)) := (integrableOn_exp_neg_mul_rpow hα (z := (t : ℂ)) ht).norm
  refine hint.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  simp [neg_re, mul_re]

/-- Integrability of the complex Mellin–Gamma integrand `u ↦ exp (-(z * u)) * u ^ (s - 1)` on
`(0, ∞)` for every `s, z : ℂ` with `0 < s.re` and `0 < z.re`. -/
theorem integrableOn_exp_neg_mul_cpow {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_real_exp_neg_mul_rpow hs hz).mono'
    (aestronglyMeasurable_exp_mul_cpow (fun _ hu ↦ hu) measurableSet_Ioi z s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
  exact mul_le_mul_of_nonneg_right (norm_exp_neg_mul_re_le le_rfl hu.le)
    (Real.rpow_nonneg hu.le _)

private lemma integral_exp_neg_mul_cpow_ofReal {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), exp (-((t : ℂ) * (u : ℂ))) * (u : ℂ) ^ (s - 1) =
      exp (-s * log (t : ℂ)) * Gamma s := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi hs ht
  have hcongr : (∫ u in Ioi (0 : ℝ), exp (-((t : ℂ) * (u : ℂ))) * (u : ℂ) ^ (s - 1)) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * exp (-((t : ℝ) * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_comm]
  rw [hcongr, h]
  congr 1
  have hne : (1 / (t : ℂ)) ≠ 0 := one_div_ne_zero (ofReal_ne_zero.mpr ht.ne')
  rw [cpow_def_of_ne_zero hne, one_div, ← ofReal_inv, ← ofReal_log (inv_pos.mpr ht).le,
    Real.log_inv, ofReal_neg, ofReal_log ht.le]
  ring_nf

private lemma differentiableOn_integral_exp_neg_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hre : 0 < z₀.re)
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hre
  have hs_nhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hball_re : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
    have hdist : |z.re - z₀.re| < r := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
      _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
      _ < r := by simpa [dist_eq_norm] using hz
    have h1 := (abs_lt.mp hdist).1
    dsimp only [r] at h1 ⊢
    linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1))
        (volume.restrict (Ioi (0 : ℝ))) := eventually_of_mem hs_nhds fun z hz ↦
    (integrableOn_exp_neg_mul_cpow hs (lt_trans hr (hball_re z hz))).aestronglyMeasurable
  have hF'_meas :
      AEStronglyMeasurable (fun u : ℝ ↦ (-(u : ℂ) * exp (-(z₀ * (u : ℂ)))) * (u : ℂ) ^ (s - 1))
        (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (by fun_prop : Continuous fun u : ℝ ↦
      -(u : ℂ) * exp (-(z₀ * (u : ℂ)))).continuousOn.mul ?_
    exact continuousOn_of_forall_continuousAt fun u (hu : 0 < u) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hu)).comp continuous_ofReal.continuousAt
  have hbound : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖(-(u : ℂ) * exp (-(z * (u : ℂ)))) * (u : ℂ) ^ (s - 1)‖ ≤
        Real.exp (-(r * u)) * u ^ ((s.re + 1) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
    rw [norm_mul, norm_mul, norm_neg, norm_real, norm_exp, norm_cpow_eq_rpow_re_of_pos hu,
      sub_re, one_re, Real.norm_of_nonneg hu.le]
    have hpow : u * u ^ (s.re - 1) = u ^ ((s.re + 1) - 1) := by
      have hadd := Real.rpow_add hu 1 (s.re - 1)
      rw [Real.rpow_one] at hadd
      rw [← hadd, show 1 + (s.re - 1) = (s.re + 1) - 1 by ring]
    calc u * Real.exp (-(z * (u : ℂ))).re * u ^ (s.re - 1)
        = Real.exp (-(z * (u : ℂ))).re * (u * u ^ (s.re - 1)) := by ring
      _ ≤ Real.exp (-(r * u)) * u ^ ((s.re + 1) - 1) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right
          (norm_exp_neg_mul_re_le (hball_re z hz).le hu.le) (Real.rpow_nonneg hu.le _)
  have hdiff : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ exp (-(w * (u : ℂ))) * (u : ℂ) ^ (s - 1))
        ((-(u : ℂ) * exp (-(z * (u : ℂ)))) * (u : ℂ) ^ (s - 1)) z :=
    Eventually.of_forall fun u z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ))) (-(u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (u : ℂ)).fun_neg
      simpa [mul_comm] using h1.cexp.mul_const ((u : ℂ) ^ (s - 1))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (integrableOn_exp_neg_mul_cpow hs hre) hF'_meas hbound
    (integrableOn_real_exp_neg_mul_rpow (by linarith) hr) hdiff).2.differentiableAt
    |>.differentiableWithinAt

/-- Complex Mellin–Gamma identity on the open right half-plane: for `0 < s.re` and `0 < z.re`,
`∫ u in Ioi 0, exp (-(z * u)) * u ^ (s - 1) = exp (-s * log z) * Gamma s`. -/
theorem integral_exp_neg_mul_cpow_eq {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1) =
      exp (-s * log z) * Gamma s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ ∫ u in Ioi (0 : ℝ), exp (-(w * (u : ℂ))) * (u : ℂ) ^ (s - 1)
  let g : ℂ → ℂ := fun w ↦ exp (-s * log w) * Gamma s
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUpreconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ f U :=
    (differentiableOn_integral_exp_neg_mul_cpow hs).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ g U := DifferentiableOn.analyticOnNhd (fun w hw ↦
    (((differentiableAt_const _).mul (differentiableAt_log (Or.inl hw))).cexp.mul_const
      _).differentiableWithinAt) hUopen
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact integral_exp_neg_mul_cpow_ofReal hs (by positivity)
    · intro heq
      have hre := congr_arg re heq
      simp only [ofReal_re, one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1 : ℝ)).comp ht
  exact hf.eqOn_of_preconnected_of_mem_closure hg hUpreconn (by simp [U]) hclos hz

/-! ### Joint Boundary Passage to `s = i b` and `z = w ∈ slitPlane` -/

private lemma Gamma_I_mul_ne_neg_nat {b : ℝ} (hb : b ≠ 0) (m : ℕ) :
    I * (b : ℂ) ≠ -(m : ℂ) := by
  intro heq
  have him := congr_arg im heq
  simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
    neg_im, natCast_im, neg_zero] at him
  exact hb him

private lemma tendsto_exp_neg_mul_cpow_slit {b : ℝ} (hb : b ≠ 0) {w : ℂ} (hw : w ∈ slitPlane) :
    Tendsto
      (fun p : ℝ × ℝ ↦ exp (-((p.1 : ℂ) + I * (b : ℂ)) * log ((p.2 : ℂ) + w)) *
        Gamma ((p.1 : ℂ) + I * (b : ℂ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (exp (-(I * (b : ℂ)) * log w) * Gamma (I * (b : ℂ)))) := by
  have hp1 : Tendsto (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + I * (b : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (b : ℂ))) := by
    have ht1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa using ((continuous_ofReal.tendsto 0).comp ht1).add tendsto_const_nhds
  have hp2 : Tendsto (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + w)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w) := by
    have ht2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa using ((continuous_ofReal.tendsto 0).comp ht2).add tendsto_const_nhds
  have hlog : Tendsto (fun p : ℝ × ℝ ↦ log ((p.2 : ℂ) + w))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (log w)) :=
    (differentiableAt_log hw).continuousAt.tendsto.comp hp2
  have hgam : Tendsto (fun p : ℝ × ℝ ↦ Gamma ((p.1 : ℂ) + I * (b : ℂ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Gamma (I * (b : ℂ)))) :=
    (continuousAt_Gamma (I * (b : ℂ)) (Gamma_I_mul_ne_neg_nat hb)).tendsto.comp hp1
  exact ((continuous_exp.tendsto _).comp (hp1.neg.mul hlog)).mul hgam

private lemma eventually_pos_fst_snd :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), 0 < p.1 ∧ 0 < p.2 :=
  (tendsto_fst.eventually self_mem_nhdsWithin).and
    (tendsto_snd.eventually self_mem_nhdsWithin)

/-- Joint boundary limit of the complex Mellin–Gamma integral at any `w ∈ slitPlane` with
`0 ≤ w.re` and `s = i b` (`b ≠ 0`): as `(δ, ε) → (0⁺, 0⁺)`,
`∫ u in Ioi 0, exp (-((ε + w) * u)) * u ^ (δ + i b - 1) → exp (-i b * log w) * Γ(i b)`. -/
theorem tendsto_integral_exp_neg_mul_cpow_slit {b : ℝ} (hb : b ≠ 0) {w : ℂ}
    (hwre : 0 ≤ w.re) (hw : w ∈ slitPlane) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ u in Ioi (0 : ℝ),
        exp (-(((p.2 : ℂ) + w) * (u : ℂ))) * (u : ℂ) ^ ((p.1 : ℂ) + I * (b : ℂ) - 1))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (exp (-(I * (b : ℂ)) * log w) * Gamma (I * (b : ℂ)))) := by
  refine (tendsto_exp_neg_mul_cpow_slit hb hw).congr' ?_
  filter_upwards [eventually_pos_fst_snd] with p ⟨h1, h2⟩
  have hsre : 0 < ((p.1 : ℂ) + I * (b : ℂ)).re := by simpa using h1
  have hzre : 0 < ((p.2 : ℂ) + w).re := by
    rw [add_re, ofReal_re]
    exact add_pos_of_pos_of_nonneg h2 hwre
  exact (integral_exp_neg_mul_cpow_eq hsre hzre).symm

/-- Joint boundary limit of the complex Mellin–Gamma integral at `z = -i` and `s = i b` (`b ≠ 0`):
as `(δ, ε) → (0⁺, 0⁺)`,
`∫ u in Ioi 0, exp (-((ε - i) * u)) * u ^ (δ + i b - 1) → exp (-π b / 2) * Γ(i b)`. -/
theorem tendsto_integral_exp_neg_mul_cpow_sub_I {b : ℝ} (hb : b ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ u in Ioi (0 : ℝ),
        exp (-(((p.2 : ℂ) - I) * (u : ℂ))) * (u : ℂ) ^ ((p.1 : ℂ) + I * (b : ℂ) - 1))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (exp (((-(Real.pi * b / 2) : ℝ) : ℂ)) * Gamma (I * (b : ℂ)))) := by
  have h := tendsto_integral_exp_neg_mul_cpow_slit hb (w := -I) (by simp) (Or.inr (by simp))
  have harg : -(I * (b : ℂ)) * log (-I) = ((-(Real.pi * b / 2) : ℝ) : ℂ) := by
    rw [log_neg_I]
    calc -(I * (b : ℂ)) * (-(↑Real.pi / 2) * I)
        = (I * I) * (↑Real.pi * (b : ℂ) / 2) := by ring
      _ = ((-(Real.pi * b / 2) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  rw [harg] at h
  simpa [sub_eq_add_neg] using h

/-- Joint boundary limit of the complex Mellin–Gamma integral at `z = +i` and `s = i b` (`b ≠ 0`):
as `(δ, ε) → (0⁺, 0⁺)`,
`∫ u in Ioi 0, exp (-((ε + i) * u)) * u ^ (δ + i b - 1) → exp (π b / 2) * Γ(i b)`. -/
theorem tendsto_integral_exp_neg_mul_cpow_add_I {b : ℝ} (hb : b ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ u in Ioi (0 : ℝ),
        exp (-(((p.2 : ℂ) + I) * (u : ℂ))) * (u : ℂ) ^ ((p.1 : ℂ) + I * (b : ℂ) - 1))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (exp (((Real.pi * b / 2 : ℝ) : ℂ)) * Gamma (I * (b : ℂ)))) := by
  have h := tendsto_integral_exp_neg_mul_cpow_slit hb (w := I) (by simp) (Or.inr (by simp))
  have harg : -(I * (b : ℂ)) * log I = ((Real.pi * b / 2 : ℝ) : ℂ) := by
    rw [log_I]
    calc -(I * (b : ℂ)) * (↑Real.pi / 2 * I)
        = -(I * I) * (↑Real.pi * (b : ℂ) / 2) := by ring
      _ = ((Real.pi * b / 2 : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  rw [harg] at h
  exact h

/-! ### Exponential Fourier–Mellin Transforms over `ℝ` -/

private lemma exp_fourier_mellin_exp_subst (a ω δ : ℝ) (z : ℂ) (t : ℝ) :
    (Real.exp t : ℂ) * (exp (-(z * (Real.exp t : ℂ))) *
        (Real.exp t : ℂ) ^ ((δ : ℂ) - I * ((ω / a : ℝ) : ℂ) - 1)) =
      exp (-(I * ((ω / a * t : ℝ) : ℂ)) - z * (Real.exp t : ℂ)) * (Real.exp t : ℂ) ^ (δ : ℂ) := by
  have htpos : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have htne : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr htpos.ne'
  rw [cpow_def_of_ne_zero htne, cpow_def_of_ne_zero htne, ← ofReal_log htpos.le, Real.log_exp,
    ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

private lemma exp_fourier_mellin_shift_log {a c ω δ : ℝ} {z : ℂ} (hc : 0 < c) (y : ℝ) :
    exp (-(I * ((ω / a * (y + Real.log c) : ℝ) : ℂ)) - z * (Real.exp (y + Real.log c) : ℂ)) *
        (Real.exp (y + Real.log c) : ℂ) ^ (δ : ℂ) =
      (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
        (exp (-(I * ((ω / a * y : ℝ) : ℂ)) - z * ((c * Real.exp y : ℝ) : ℂ)) *
          ((c * Real.exp y : ℝ) : ℂ) ^ (δ : ℂ)) := by
  have hexp_eq : Real.exp (y + Real.log c) = c * Real.exp y := by
    rw [Real.exp_add, Real.exp_log hc, mul_comm]
  have hc_pow : (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) =
      exp (-(I * ((ω / a * Real.log c : ℝ) : ℂ))) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne'), ← ofReal_log hc.le]
    congr 1
    push_cast
    ring
  rw [hexp_eq, hc_pow, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Integrability of the negative-exponential Fourier–Mellin integrand
`x ↦ exp (i ω x - z c exp(-a x)) * (c exp(-a x)) ^ δ` over `ℝ` for `a, c, δ > 0` and
`0 < z.re`. -/
theorem integrable_exp_fourier_mellin_neg_exp {a c ω δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.re) :
    Integrable fun x : ℝ ↦
      exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
        ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
  let s : ℂ := (δ : ℂ) - I * ((ω / a : ℝ) : ℂ)
  have hsre : 0 < s.re := by simpa [s] using hδ
  let g : ℝ → ℂ := fun u ↦ exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1)
  have hg : Integrable (fun t : ℝ ↦ Real.exp t • g (Real.exp t)) :=
    (integrable_comp_exp g).mpr (integrableOn_exp_neg_mul_cpow hsre hz)
  have h1 : Integrable fun t : ℝ ↦
      exp (-(I * ((ω / a * t : ℝ) : ℂ)) - z * (Real.exp t : ℂ)) * (Real.exp t : ℂ) ^ (δ : ℂ) := by
    refine hg.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [RCLike.real_smul_eq_coe_mul]
    exact exp_fourier_mellin_exp_subst a ω δ z t
  have h2 : Integrable fun y : ℝ ↦
      (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
        (exp (-(I * ((ω / a * y : ℝ) : ℂ)) - z * ((c * Real.exp y : ℝ) : ℂ)) *
          ((c * Real.exp y : ℝ) : ℂ) ^ (δ : ℂ)) := by
    refine (h1.comp_add_right (Real.log c)).congr (Eventually.of_forall fun y ↦ ?_)
    exact exp_fourier_mellin_shift_log hc y
  have h3 : Integrable fun y : ℝ ↦
      exp (-(I * ((ω / a * y : ℝ) : ℂ)) - z * ((c * Real.exp y : ℝ) : ℂ)) *
        ((c * Real.exp y : ℝ) : ℂ) ^ (δ : ℂ) := by
    have hc_ne : (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) ≠ 0 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne')]
      exact exp_ne_zero _
    refine (h2.const_mul ((c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))))⁻¹).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have h4 := (h3.comp_mul_left' ha.ne').comp_neg
  refine h4.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show a * -x = -a * x by ring, show ω / a * (-a * x) = -(ω * x) by field_simp [ha.ne']]
  push_cast
  ring_nf

/-- Exact exponential Fourier–Mellin transform over `ℝ` with `u = c * exp (-a x)`:
for `a, c, δ > 0` and `0 < z.re`,
`∫ x : ℝ, exp (i ω x - z c exp(-a x)) * (c exp(-a x)) ^ δ`
`= a⁻¹ * c ^ (i ω / a) * exp (-(δ - i ω / a) * log z) * Γ(δ - i ω / a)`. -/
theorem integral_exp_fourier_mellin_neg_exp {a c ω δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
        ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) =
      (a : ℂ)⁻¹ * (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
        exp (-((δ : ℂ) - I * ((ω / a : ℝ) : ℂ)) * log z) *
        Gamma ((δ : ℂ) - I * ((ω / a : ℝ) : ℂ)) := by
  let s : ℂ := (δ : ℂ) - I * ((ω / a : ℝ) : ℂ)
  have hsre : 0 < s.re := by simpa [s] using hδ
  let g : ℝ → ℂ := fun u ↦ exp (-(z * (u : ℂ))) * (u : ℂ) ^ (s - 1)
  have h_comp :
      ∫ t : ℝ, exp (-(I * ((ω / a * t : ℝ) : ℂ)) - z * (Real.exp t : ℂ)) *
          (Real.exp t : ℂ) ^ (δ : ℂ) =
        ∫ u in Ioi (0 : ℝ), g u := by
    calc ∫ t : ℝ, exp (-(I * ((ω / a * t : ℝ) : ℂ)) - z * (Real.exp t : ℂ)) *
            (Real.exp t : ℂ) ^ (δ : ℂ)
        = ∫ t : ℝ, Real.exp t • g (Real.exp t) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only [g]
          rw [RCLike.real_smul_eq_coe_mul]
          exact (exp_fourier_mellin_exp_subst a ω δ z t).symm
      _ = ∫ u in Ioi (0 : ℝ), g u := integral_comp_exp g
  let h₂ : ℝ → ℂ := fun y ↦
    exp (-(I * ((ω / a * y : ℝ) : ℂ)) - z * ((c * Real.exp y : ℝ) : ℂ)) *
      ((c * Real.exp y : ℝ) : ℂ) ^ (δ : ℂ)
  have hc_pow : (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) * (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne'), add_neg_cancel, cpow_zero]
  have h_shift : ∫ y : ℝ, h₂ y = (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) * ∫ u in Ioi (0 : ℝ), g u := by
    calc ∫ y : ℝ, h₂ y
        = ∫ y : ℝ, (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
            ((c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) * h₂ y) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          conv_lhs => rw [← one_mul (h₂ y), ← hc_pow, mul_assoc]
      _ = (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
            ∫ y : ℝ, exp (-(I * ((ω / a * (y + Real.log c) : ℝ) : ℂ)) -
              z * (Real.exp (y + Real.log c) : ℂ)) * (Real.exp (y + Real.log c) : ℂ) ^ (δ : ℂ) := by
          rw [integral_const_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          exact (exp_fourier_mellin_shift_log hc y).symm
      _ = (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) * ∫ u in Ioi (0 : ℝ), g u := by
          rw [integral_add_right_eq_self (fun t : ℝ ↦
            exp (-(I * ((ω / a * t : ℝ) : ℂ)) - z * (Real.exp t : ℂ)) *
              (Real.exp t : ℂ) ^ (δ : ℂ)) (Real.log c), h_comp]
  have h_subst :
      ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) =
        (a : ℂ)⁻¹ * ∫ y : ℝ, h₂ y := by
    calc ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
            ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ)
        = ∫ x : ℝ, h₂ (a * (-x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [h₂]
          rw [show a * (-x) = -a * x by ring,
            show ω / a * (-a * x) = -(ω * x) by field_simp [ha.ne']]
          push_cast
          ring_nf
      _ = ∫ x : ℝ, h₂ (a * x) := integral_neg_eq_self (fun x ↦ h₂ (a * x)) volume
      _ = (a : ℂ)⁻¹ * ∫ y : ℝ, h₂ y := by
          rw [Measure.integral_comp_mul_left h₂ a, real_smul, abs_inv, abs_of_pos ha, ofReal_inv]
  rw [h_subst, h_shift, integral_exp_neg_mul_cpow_eq hsre hz]
  dsimp only [s]
  ring

/-- Integrability of the positive-exponential Fourier–Mellin integrand
`x ↦ exp (i ω x - z c exp(a x)) * (c exp(a x)) ^ δ` over `ℝ` for `a, c, δ > 0` and
`0 < z.re`. -/
theorem integrable_exp_fourier_mellin_pos_exp {a c ω δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.re) :
    Integrable fun x : ℝ ↦
      exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (a * x) : ℝ) : ℂ)) *
        ((c * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
  have h := (integrable_exp_fourier_mellin_neg_exp (ω := -ω) ha hc hδ hz).comp_neg
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show -ω * -x = ω * x by ring, show -a * -x = a * x by ring]

/-- Exact exponential Fourier–Mellin transform over `ℝ` with `u = c * exp (a x)`:
for `a, c, δ > 0` and `0 < z.re`,
`∫ x : ℝ, exp (i ω x - z c exp(a x)) * (c exp(a x)) ^ δ`
`= a⁻¹ * c ^ (-i ω / a) * exp (-(δ + i ω / a) * log z) * Γ(δ + i ω / a)`. -/
theorem integral_exp_fourier_mellin_pos_exp {a c ω δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (a * x) : ℝ) : ℂ)) *
        ((c * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) =
      (a : ℂ)⁻¹ * (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
        exp (-((δ : ℂ) + I * ((ω / a : ℝ) : ℂ)) * log z) *
        Gamma ((δ : ℂ) + I * ((ω / a : ℝ) : ℂ)) := by
  have h := integral_exp_fourier_mellin_neg_exp (ω := -ω) ha hc hδ hz
  have hcongr :
      (∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) - z * ((c * Real.exp (a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ)) =
        ∫ x : ℝ, exp (I * ((-ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
    rw [← integral_neg_eq_self (fun x : ℝ ↦
      exp (I * ((-ω * x : ℝ) : ℂ) - z * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
        ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ)) volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [neg_mul, mul_neg, neg_neg]
  rw [hcongr, h, show ((-ω / a : ℝ) : ℂ) = -((ω / a : ℝ) : ℂ) by push_cast; ring]
  simp only [mul_neg, sub_neg_eq_add]

/-- Boundary limit of the negative-exponential Fourier–Mellin transform at `z = ε - i` for `ω ≠ 0`:
as `(δ, ε) → (0⁺, 0⁺)`, the transform converges to
`a⁻¹ * c ^ (i ω / a) * exp (π ω / (2 a)) * Γ(-i ω / a)`. -/
theorem tendsto_integral_exp_fourier_mellin_neg_exp_sub_I {a c ω : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hω : ω ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) -
            ((p.2 : ℂ) - I) * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (p.1 : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 ((a : ℂ)⁻¹ * (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
        exp (((Real.pi * ω / (2 * a) : ℝ) : ℂ)) * Gamma (-(I * ((ω / a : ℝ) : ℂ))))) := by
  let b : ℝ := -(ω / a)
  have hb : b ≠ 0 := neg_ne_zero.mpr (div_ne_zero hω ha.ne')
  have ht := (tendsto_exp_neg_mul_cpow_slit hb (w := -I) (Or.inr (by simp))).const_mul
    ((a : ℂ)⁻¹ * (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)))
  have harg : -(I * (b : ℂ)) * log (-I) = ((Real.pi * ω / (2 * a) : ℝ) : ℂ) := by
    rw [log_neg_I]
    calc -(I * ((-(ω / a) : ℝ) : ℂ)) * (-(↑Real.pi / 2) * I)
        = -(I * I) * (↑Real.pi * (ω : ℂ) / (2 * (a : ℂ))) := by push_cast; ring
      _ = ((Real.pi * ω / (2 * a) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  have hgam : I * (b : ℂ) = -(I * ((ω / a : ℝ) : ℂ)) := by
    dsimp only [b]; push_cast; ring
  rw [harg, hgam, ← mul_assoc] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_pos_fst_snd] with p ⟨h1, h2⟩
  have hz : 0 < ((p.2 : ℂ) - I).re := by simpa using h2
  rw [integral_exp_fourier_mellin_neg_exp ha hc h1 hz]
  simp only [← sub_eq_add_neg, mul_assoc]

/-- Boundary limit of the negative-exponential Fourier–Mellin transform at `z = ε + i` for `ω ≠ 0`:
as `(δ, ε) → (0⁺, 0⁺)`, the transform converges to
`a⁻¹ * c ^ (i ω / a) * exp (-π ω / (2 a)) * Γ(-i ω / a)`. -/
theorem tendsto_integral_exp_fourier_mellin_neg_exp_add_I {a c ω : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hω : ω ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) -
            ((p.2 : ℂ) + I) * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (p.1 : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 ((a : ℂ)⁻¹ * (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
        exp (((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ)) * Gamma (-(I * ((ω / a : ℝ) : ℂ))))) := by
  let b : ℝ := -(ω / a)
  have hb : b ≠ 0 := neg_ne_zero.mpr (div_ne_zero hω ha.ne')
  have ht := (tendsto_exp_neg_mul_cpow_slit hb (w := I) (Or.inr (by simp))).const_mul
    ((a : ℂ)⁻¹ * (c : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)))
  have harg : -(I * (b : ℂ)) * log I = ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) := by
    rw [log_I]
    calc -(I * ((-(ω / a) : ℝ) : ℂ)) * (↑Real.pi / 2 * I)
        = (I * I) * (↑Real.pi * (ω : ℂ) / (2 * (a : ℂ))) := by push_cast; ring
      _ = ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  have hgam : I * (b : ℂ) = -(I * ((ω / a : ℝ) : ℂ)) := by
    dsimp only [b]; push_cast; ring
  rw [harg, hgam, ← mul_assoc] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_pos_fst_snd] with p ⟨h1, h2⟩
  have hz : 0 < ((p.2 : ℂ) + I).re := by simpa using h2
  rw [integral_exp_fourier_mellin_neg_exp ha hc h1 hz]
  simp only [← sub_eq_add_neg, mul_assoc]

/-- Boundary limit of the positive-exponential Fourier–Mellin transform at `z = ε - i` for `ω ≠ 0`:
as `(δ, ε) → (0⁺, 0⁺)`, the transform converges to
`a⁻¹ * c ^ (-i ω / a) * exp (-π ω / (2 a)) * Γ(i ω / a)`. -/
theorem tendsto_integral_exp_fourier_mellin_pos_exp_sub_I {a c ω : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hω : ω ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) -
            ((p.2 : ℂ) - I) * ((c * Real.exp (a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (a * x) : ℝ) : ℂ) ^ (p.1 : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 ((a : ℂ)⁻¹ * (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
        exp (((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ)) * Gamma (I * ((ω / a : ℝ) : ℂ)))) := by
  have ht := tendsto_integral_exp_fourier_mellin_neg_exp_sub_I (ω := -ω) ha hc (neg_ne_zero.mpr hω)
  rw [show ((-ω / a : ℝ) : ℂ) = -((ω / a : ℝ) : ℂ) by push_cast; ring,
    show Real.pi * -ω / (2 * a) = -(Real.pi * ω / (2 * a)) by ring] at ht
  simp only [mul_neg, neg_neg] at ht
  refine ht.congr (fun p ↦ ?_)
  rw [← integral_neg_eq_self (fun x : ℝ ↦
    exp (I * ((-ω * x : ℝ) : ℂ) - ((p.2 : ℂ) - I) * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (p.1 : ℂ)) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [neg_mul, mul_neg, neg_neg]

/-- Boundary limit of the positive-exponential Fourier–Mellin transform at `z = ε + i` for `ω ≠ 0`:
as `(δ, ε) → (0⁺, 0⁺)`, the transform converges to
`a⁻¹ * c ^ (-i ω / a) * exp (π ω / (2 a)) * Γ(i ω / a)`. -/
theorem tendsto_integral_exp_fourier_mellin_pos_exp_add_I {a c ω : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hω : ω ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ x : ℝ, exp (I * ((ω * x : ℝ) : ℂ) -
            ((p.2 : ℂ) + I) * ((c * Real.exp (a * x) : ℝ) : ℂ)) *
          ((c * Real.exp (a * x) : ℝ) : ℂ) ^ (p.1 : ℂ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 ((a : ℂ)⁻¹ * (c : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
        exp (((Real.pi * ω / (2 * a) : ℝ) : ℂ)) * Gamma (I * ((ω / a : ℝ) : ℂ)))) := by
  have ht := tendsto_integral_exp_fourier_mellin_neg_exp_add_I (ω := -ω) ha hc (neg_ne_zero.mpr hω)
  rw [show ((-ω / a : ℝ) : ℂ) = -((ω / a : ℝ) : ℂ) by push_cast; ring,
    show -(Real.pi * -ω / (2 * a)) = Real.pi * ω / (2 * a) by ring] at ht
  simp only [mul_neg, neg_neg] at ht
  refine ht.congr (fun p ↦ ?_)
  rw [← integral_neg_eq_self (fun x : ℝ ↦
    exp (I * ((-ω * x : ℝ) : ℂ) - ((p.2 : ℂ) + I) * ((c * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((c * Real.exp (-a * x) : ℝ) : ℂ) ^ (p.1 : ℂ)) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [neg_mul, mul_neg, neg_neg]

/-! ### Gaussian-Regularized Oscillatory Fourier Kernel and Dirac Delta Limit -/

private noncomputable def gaussKernel (ε ξ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-(ξ ^ 2 / (4 * ε)))

private lemma gaussKernel_nonneg {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) : 0 ≤ gaussKernel ε ξ := by
  unfold gaussKernel
  positivity

private lemma fourier_gaussian_kernel_eq {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, exp (I * ((ξ * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ))) =
      (gaussKernel ε ξ : ℂ) := by
  have hcongr :
      (∫ x : ℝ, exp (I * ((ξ * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) =
        ∫ x : ℝ, exp (I * (ξ : ℂ) * (x : ℂ)) * exp (-(ε : ℂ) * (x : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring_nf
  rw [hcongr, fourierIntegral_gaussian (by simpa using hε : 0 < (ε : ℂ).re) (ξ : ℂ)]
  have hsqrt : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / ε) : ℂ) := by
    rw [← ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (div_nonneg Real.pi_pos.le hε.le), Real.sqrt_eq_rpow]
  have hexp : exp (-((ξ : ℂ) ^ 2) / (4 * (ε : ℂ))) = (Real.exp (-(ξ ^ 2 / (4 * ε))) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hsqrt, hexp]
  dsimp only [gaussKernel]
  push_cast
  ring

private lemma tendsto_real_gaussKernel_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ gaussKernel ε ξ) (𝓝[>] 0) (𝓝 0) := by
  have hdecay : Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-(ξ ^ 2 / 4) * ε⁻¹))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (ξ ^ 2 / 4)
      (div_pos (sq_pos_of_ne_zero hξ) (by norm_num))).comp tendsto_inv_nhdsGT_zero
  have hmul := hdecay.const_mul ((2 * Real.pi)⁻¹ * Real.sqrt Real.pi)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [gaussKernel, Function.comp_apply]
  rw [div_eq_mul_inv Real.pi ε, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow ε⁻¹,
    show -(ξ ^ 2 / (4 * ε)) = -(ξ ^ 2 / 4) * ε⁻¹ by ring]
  ring

/-- Oscillatory Fourier vanishing with Gaussian regularization: for every `ξ ≠ 0`,
`(2 π)⁻¹ * ∫ x : ℝ, exp (i ξ x) * exp (-ε x²) → 0` as `ε → 0⁺`. -/
theorem tendsto_fourier_gaussian_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, exp (I * ((ξ * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Tendsto (fun ε : ℝ ↦ (gaussKernel ε ξ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_ofReal.tendsto 0).comp (tendsto_real_gaussKernel_ne_zero hξ)
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (fourier_gaussian_kernel_eq hε ξ).symm

private lemma integrable_gaussKernel_shift {ε : ℝ} (hε : 0 < ε) (ν : ℝ) :
    Integrable (fun ω : ℝ ↦ gaussKernel ε (ν - ω)) := by
  have hb : (0 : ℝ) < (4 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(4 * ε)⁻¹ * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun ξ : ℝ ↦ gaussKernel ε ξ) := by
    refine (hg.const_mul ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε))).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [gaussKernel]
    ring_nf
  exact h1.comp_sub_left ν

private lemma integral_gaussKernel_shift_eq_one {ε : ℝ} (hε : 0 < ε) (ν : ℝ) :
    ∫ ω : ℝ, gaussKernel ε (ν - ω) = 1 := by
  rw [integral_sub_left_eq_self (fun ξ ↦ gaussKernel ε ξ) volume ν]
  have heq : (fun ξ : ℝ ↦ gaussKernel ε ξ) =
      fun ξ : ℝ ↦ ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε)) * Real.exp (-(4 * ε)⁻¹ * ξ ^ 2) := by
    ext ξ
    dsimp only [gaussKernel]
    ring_nf
  rw [heq, integral_const_mul, integral_gaussian (4 * ε)⁻¹, div_inv_eq_mul, mul_assoc,
    ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hε.le),
    show (Real.pi / ε) * (Real.pi * (4 * ε)) = (2 * Real.pi) ^ 2 by field_simp [hε.ne']; ring,
    Real.sqrt_sq (by positivity)]
  field_simp [Real.pi_pos.ne']

private lemma integral_gaussKernel_tail_helper {ε : ℝ} (hε : 0 < ε) (ν : ℝ) :
    Integrable (fun ω : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) *
        Real.exp (-((ν - ω) ^ 2 / (8 * ε)))) ∧
      ∫ ω : ℝ, (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) *
          Real.exp (-((ν - ω) ^ 2 / (8 * ε))) = Real.sqrt 2 := by
  have hb : (0 : ℝ) < (8 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(8 * ε)⁻¹ * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-(ξ ^ 2 / (8 * ε)))) := by
    refine (hg.const_mul ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε))).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    ring_nf
  refine ⟨h1.comp_sub_left ν, ?_⟩
  rw [integral_sub_left_eq_self
    (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-(ξ ^ 2 / (8 * ε))))
    volume ν]
  have heq :
      (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-(ξ ^ 2 / (8 * ε)))) =
        fun ξ : ℝ ↦ ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε)) *
          Real.exp (-(8 * ε)⁻¹ * ξ ^ 2) := by
    ext ξ
    ring_nf
  rw [heq, integral_const_mul, integral_gaussian (8 * ε)⁻¹, div_inv_eq_mul, mul_assoc,
    ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hε.le),
    show (Real.pi / ε) * (Real.pi * (8 * ε)) = 2 * (2 * Real.pi) ^ 2 by
      field_simp [hε.ne']; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  field_simp [Real.pi_pos.ne']

/-- Gaussian approximate-identity (Dirac delta) limit for every integrable function `f : ℝ → ℂ`
that is continuous at `ν`:
`∫ ω : ℝ, ((2 π)⁻¹ * ∫ x : ℝ, exp (i (ν - ω) x) * exp (-ε x²)) * f ω → f ν` as `ε → 0⁺`. -/
theorem tendsto_fourier_gaussian_of_integrable {f : ℝ → ℂ} (hf_int : Integrable f)
    {ν : ℝ} (hf_cont : ContinuousAt f ν) :
    Tendsto
      (fun ε : ℝ ↦ ∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, exp (I * (((ν - ω) * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (f ν)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hf_cont (η / 2) (half_pos hη)
  have htail1 : Tendsto (fun ε : ℝ ↦ gaussKernel ε δ * ∫ ω : ℝ, ‖f ω‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_real_gaussKernel_ne_zero hδ.ne').mul_const (∫ ω : ℝ, ‖f ω‖)
  have htail2 : Tendsto (fun ε : ℝ ↦ ‖f ν‖ * Real.sqrt 2 * Real.exp (-(δ ^ 2 / (8 * ε))))
      (𝓝[>] 0) (𝓝 0) := by
    have hc_neg : -(δ ^ 2 / 8) < 0 :=
      neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hδ.ne') (by norm_num))
    have hpow : Tendsto (fun ε : ℝ ↦ Real.exp (-(δ ^ 2 / 8) * ε⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc_neg)
    have hmul : Tendsto (fun ε : ℝ ↦ (‖f ν‖ * Real.sqrt 2) * Real.exp (-(δ ^ 2 / 8) * ε⁻¹))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using hpow.const_mul (‖f ν‖ * Real.sqrt 2)
    refine hmul.congr fun ε ↦ ?_
    rw [show -(δ ^ 2 / 8) * ε⁻¹ = -(δ ^ 2 / (8 * ε)) by ring, mul_assoc]
  have htail : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gaussKernel ε δ * (∫ ω : ℝ, ‖f ω‖) +
        ‖f ν‖ * Real.sqrt 2 * Real.exp (-(δ ^ 2 / (8 * ε))) < η / 2 :=
    (htail1.add htail2).eventually (gt_mem_nhds (by simpa using half_pos hη))
  filter_upwards [self_mem_nhdsWithin, htail] with ε (hε : 0 < ε) hε_tail
  have hrew :
      (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹ *
          ∫ x : ℝ, exp (I * (((ν - ω) * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f ω) =
        ∫ ω : ℝ, (gaussKernel ε (ν - ω) : ℂ) * f ω := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [fourier_gaussian_kernel_eq hε (ν - ω)]
  rw [dist_eq_norm, hrew]
  have hk_int := integrable_gaussKernel_shift hε ν
  have hk_one := integral_gaussKernel_shift_eq_one hε ν
  have hkC_int : Integrable (fun ω : ℝ ↦ (gaussKernel ε (ν - ω) : ℂ) * f ν) :=
    (hk_int.ofReal).mul_const (f ν)
  have hkf_int : Integrable (fun ω : ℝ ↦ (gaussKernel ε (ν - ω) : ℂ) * f ω) := by
    refine hf_int.bdd_mul (c := (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε)) ?_
      (Eventually.of_forall fun ω ↦ ?_)
    · have hc : Continuous fun ω ↦ gaussKernel ε (ν - ω) := by
        unfold gaussKernel
        fun_prop
      exact (continuous_ofReal.comp hc).aestronglyMeasurable
    · rw [norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hε _)]
      dsimp only [gaussKernel]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
  have hsub : (∫ ω : ℝ, (gaussKernel ε (ν - ω) : ℂ) * f ω) - f ν =
      ∫ ω : ℝ, (gaussKernel ε (ν - ω) : ℂ) * (f ω - f ν) := by
    have hfv : f ν = ∫ ω : ℝ, (gaussKernel ε (ν - ω) : ℂ) * f ν := by
      rw [integral_mul_const]
      change f ν = (∫ ω : ℝ, Complex.ofRealCLM (gaussKernel ε (ν - ω))) * f ν
      rw [Complex.ofRealCLM.integral_comp_comm hk_int, Complex.ofRealCLM_apply, hk_one,
        ofReal_one, one_mul]
    conv_lhs => arg 2; rw [hfv]
    rw [← integral_sub hkf_int hkC_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [hsub]
  obtain ⟨htail_int, htail_eq⟩ := integral_gaussKernel_tail_helper hε ν
  let g₁ : ℝ → ℝ := fun ω ↦ (η / 2) * gaussKernel ε (ν - ω)
  let g₂ : ℝ → ℝ := fun ω ↦ gaussKernel ε δ * ‖f ω‖
  let g₃ : ℝ → ℝ := fun ω ↦ ‖f ν‖ * Real.exp (-(δ ^ 2 / (8 * ε))) *
    ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-((ν - ω) ^ 2 / (8 * ε))))
  have hg₁ : Integrable g₁ := hk_int.const_mul (η / 2)
  have hg₂ : Integrable g₂ := hf_int.norm.const_mul (gaussKernel ε δ)
  have hg₃ : Integrable g₃ := htail_int.const_mul _
  have hmono :
      ∫ ω : ℝ, ‖(gaussKernel ε (ν - ω) : ℂ) * (f ω - f ν)‖ ≤
        ∫ ω : ℝ, (g₁ ω + g₂ ω + g₃ ω) := by
    refine integral_mono ((hkf_int.sub hkC_int).congr (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]; ring)).norm ((hg₁.add hg₂).add hg₃) fun ω ↦ ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hε _)]
    have hg1_nn : 0 ≤ g₁ ω := mul_nonneg (half_pos hη).le (gaussKernel_nonneg hε _)
    have hg2_nn : 0 ≤ g₂ ω := mul_nonneg (gaussKernel_nonneg hε δ) (norm_nonneg _)
    have hg3_nn : 0 ≤ g₃ ω := by dsimp only [g₃]; positivity
    rcases lt_or_ge |ω - ν| δ with hlt | hle
    · have hfn : ‖f ω - f ν‖ ≤ η / 2 := by
        rw [← Complex.dist_eq]
        exact (hδ_cont (by simpa [Real.dist_eq] using hlt)).le
      have hle1 : gaussKernel ε (ν - ω) * ‖f ω - f ν‖ ≤ g₁ ω := by
        dsimp only [g₁]
        rw [mul_comm (η / 2)]
        exact mul_le_mul_of_nonneg_left hfn (gaussKernel_nonneg hε _)
      linarith
    · have hsq : δ ^ 2 ≤ (ν - ω) ^ 2 := by
        have h1 : δ ≤ |ν - ω| := by simpa [abs_sub_comm] using hle
        simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_pos hδ] using h1)
      have hk_le : gaussKernel ε (ν - ω) ≤ gaussKernel ε δ := by
        dsimp only [gaussKernel]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
      have hk_split : gaussKernel ε (ν - ω) ≤
          Real.exp (-(δ ^ 2 / (8 * ε))) *
            ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-((ν - ω) ^ 2 / (8 * ε)))) := by
        dsimp only [gaussKernel]
        have hsum : -((ν - ω) ^ 2 / (4 * ε)) ≤ -(δ ^ 2 / (8 * ε)) + -((ν - ω) ^ 2 / (8 * ε)) := by
          have : δ ^ 2 / (8 * ε) ≤ (ν - ω) ^ 2 / (8 * ε) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          linarith [show (ν - ω) ^ 2 / (4 * ε) =
            (ν - ω) ^ 2 / (8 * ε) + (ν - ω) ^ 2 / (8 * ε) by ring]
        calc (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) * Real.exp (-((ν - ω) ^ 2 / (4 * ε)))
            ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) *
                (Real.exp (-(δ ^ 2 / (8 * ε))) * Real.exp (-((ν - ω) ^ 2 / (8 * ε)))) := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity)
          _ = Real.exp (-(δ ^ 2 / (8 * ε))) *
                ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) *
                  Real.exp (-((ν - ω) ^ 2 / (8 * ε)))) := by
              ring
      have hfn : ‖f ω - f ν‖ ≤ ‖f ω‖ + ‖f ν‖ := norm_sub_le _ _
      calc gaussKernel ε (ν - ω) * ‖f ω - f ν‖
          ≤ gaussKernel ε (ν - ω) * ‖f ω‖ + gaussKernel ε (ν - ω) * ‖f ν‖ := by
            nlinarith [gaussKernel_nonneg hε (ν - ω)]
        _ ≤ g₂ ω + g₃ ω := add_le_add
            (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _))
            (by dsimp only [g₃]
                calc gaussKernel ε (ν - ω) * ‖f ν‖
                    = ‖f ν‖ * gaussKernel ε (ν - ω) := mul_comm _ _
                  _ ≤ ‖f ν‖ * (Real.exp (-(δ ^ 2 / (8 * ε))) *
                        ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) *
                          Real.exp (-((ν - ω) ^ 2 / (8 * ε))))) :=
                      mul_le_mul_of_nonneg_left hk_split (norm_nonneg _)
                  _ = _ := by ring)
        _ ≤ g₁ ω + g₂ ω + g₃ ω := by linarith
  have hint_rhs : ∫ ω : ℝ, (g₁ ω + g₂ ω + g₃ ω) =
      η / 2 + (gaussKernel ε δ * ∫ ω : ℝ, ‖f ω‖) +
        ‖f ν‖ * Real.sqrt 2 * Real.exp (-(δ ^ 2 / (8 * ε))) := by
    have hg₁₂ : Integrable (fun ω ↦ g₁ ω + g₂ ω) := hg₁.add hg₂
    rw [integral_add hg₁₂ hg₃, integral_add hg₁ hg₂]
    simp only [g₁, g₂, g₃, integral_const_mul, hk_one, htail_eq]
    ring
  calc ‖∫ ω : ℝ, (gaussKernel ε (ν - ω) : ℂ) * (f ω - f ν)‖
      ≤ ∫ ω : ℝ, ‖(gaussKernel ε (ν - ω) : ℂ) * (f ω - f ν)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω : ℝ, (g₁ ω + g₂ ω + g₃ ω) := hmono
    _ = η / 2 + (gaussKernel ε δ * (∫ ω : ℝ, ‖f ω‖) +
          ‖f ν‖ * Real.sqrt 2 * Real.exp (-(δ ^ 2 / (8 * ε)))) := by rw [hint_rhs]; ring
    _ < η / 2 + η / 2 := by linarith [hε_tail]
    _ = η := add_halves η

/-- Gaussian approximate-identity (Dirac delta) limit for a continuous compactly supported test
function `f : ℝ → ℂ` at any point `ν : ℝ`. -/
theorem tendsto_fourier_gaussian_testFun {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (ν : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹ *
        ∫ x : ℝ, exp (I * (((ν - ω) * x : ℝ) : ℂ)) * exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (f ν)) :=
  tendsto_fourier_gaussian_of_integrable (hf_cont.integrable_of_hasCompactSupport hf_supp)
    hf_cont.continuousAt

/-! ### Imaginary-Axis Properties of the Gamma Function -/

/-- Non-vanishing of `Gamma` along the punctured imaginary axis: `Gamma (i * b) ≠ 0` for all
nonzero `b : ℝ`. -/
theorem Gamma_I_mul_ne_zero {b : ℝ} (hb : b ≠ 0) : Gamma (I * (b : ℂ)) ≠ 0 :=
  Gamma_ne_zero (Gamma_I_mul_ne_neg_nat hb)

/-- Euler's reflection modulus formula along the punctured imaginary axis: for every nonzero
`b : ℝ`, `‖Gamma (i * b)‖ ^ 2 = π / (b * sinh (π * b))`. -/
theorem norm_Gamma_I_mul_sq {b : ℝ} (hb : b ≠ 0) :
    ‖Gamma (I * (b : ℂ))‖ ^ 2 = Real.pi / (b * Real.sinh (Real.pi * b)) := by
  let z : ℂ := I * (b : ℂ)
  have hz : z ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hb)
  have hconj : Gamma (-z) = starRingEnd ℂ (Gamma z) := by
    have hcz : starRingEnd ℂ z = -z := by simp [z]
    rw [← hcz, Gamma_conj]
  have hsub : Gamma (1 - z) = (-z) * starRingEnd ℂ (Gamma z) := by
    rw [sub_eq_neg_add, Gamma_add_one (-z) (neg_ne_zero.mpr hz), hconj]
  have href := Gamma_mul_Gamma_one_sub z
  rw [hsub] at href
  have hlhs : Gamma z * ((-z) * starRingEnd ℂ (Gamma z)) =
      (-z) * ((‖Gamma z‖ ^ 2 : ℝ) : ℂ) := by
    calc Gamma z * ((-z) * starRingEnd ℂ (Gamma z))
        = (-z) * (Gamma z * starRingEnd ℂ (Gamma z)) := by ring
      _ = (-z) * ((normSq (Gamma z) : ℝ) : ℂ) := by rw [mul_conj]
      _ = (-z) * ((‖Gamma z‖ ^ 2 : ℝ) : ℂ) := by rw [normSq_eq_norm_sq]
  have hrhs : sin ((Real.pi : ℂ) * z) = ((Real.sinh (Real.pi * b) : ℝ) : ℂ) * I := by
    have hp : (Real.pi : ℂ) * z = (((Real.pi * b : ℝ) : ℂ) * I) := by
      dsimp only [z]
      push_cast
      ring
    rw [hp, sin_mul_I, ofReal_sinh]
  rw [hlhs, hrhs] at href
  have hsinh : Real.sinh (Real.pi * b) ≠ 0 := by
    intro h0
    rw [Real.sinh_eq] at h0
    have hexp : Real.exp (Real.pi * b) = Real.exp (-(Real.pi * b)) := by linarith
    have hmul0 : Real.pi * b = 0 := by linarith [Real.exp_injective hexp]
    exact mul_ne_zero Real.pi_ne_zero hb hmul0
  have hmulI := congrArg (fun w : ℂ ↦ I * w) href
  have hL : I * ((-z) * ((‖Gamma z‖ ^ 2 : ℝ) : ℂ)) =
      ((b * ‖Gamma z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    calc I * (-(I * (b : ℂ)) * ((‖Gamma z‖ ^ 2 : ℝ) : ℂ))
        = -(I * I) * (b : ℂ) * ((‖Gamma z‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = ((b * ‖Gamma z‖ ^ 2 : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  have hR : I * ((Real.pi : ℂ) / (((Real.sinh (Real.pi * b) : ℝ) : ℂ) * I)) =
      ((Real.pi / Real.sinh (Real.pi * b) : ℝ) : ℂ) := by
    have hsi : ((Real.sinh (Real.pi * b) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsinh
    push_cast
    field_simp [hsi, I_ne_zero]
  rw [hL, hR] at hmulI
  have hreal : b * ‖Gamma z‖ ^ 2 = Real.pi / Real.sinh (Real.pi * b) :=
    Complex.ofReal_inj.mp hmulI
  calc ‖Gamma z‖ ^ 2 = (Real.pi / Real.sinh (Real.pi * b)) / b := (eq_div_iff hb).mpr (by linarith)
    _ = Real.pi / (b * Real.sinh (Real.pi * b)) := by rw [div_div, mul_comm]

private lemma im_Gamma_I_eq_neg_integral :
    (Gamma I).im = -∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (Real.log t) := by
  have hrec : Gamma (1 + I) = I * Gamma I := by
    rw [add_comm]
    exact Gamma_add_one I I_ne_zero
  have hgamma : Gamma I = -I * Gamma (1 + I) := by
    rw [hrec, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hint_pos : (0 : ℝ) < (1 + I).re := by simp
  have heval : Gamma (1 + I) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ I := by
    rw [Gamma_eq_integral hint_pos, GammaIntegral]
    simp only [add_sub_cancel_left]
  have him_comm : (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ I).re =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (Real.log t) := by
    have hi : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ I) (Ioi (0 : ℝ)) := by
      simpa only [add_sub_cancel_left] using GammaIntegral_convergent hint_pos
    have hre_comm : (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ I).re =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) : ℂ) * (t : ℂ) ^ I).re :=
      (Complex.reCLM.integral_comp_comm hi).symm
    rw [hre_comm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le, mul_comm, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_zero,
      mul_one]
    ring
  rw [hgamma, neg_mul, neg_im, I_mul_im]
  congr 1
  rw [heval, him_comm]

/-- Sharpness witness separating the conjugate boundary values: `Gamma I ≠ Gamma (-I)`. -/
theorem Gamma_I_ne_Gamma_neg_I : Gamma I ≠ Gamma (-I) := by
  have hconj : Gamma (-I) = starRingEnd ℂ (Gamma I) := by
    simpa [conj_I] using Gamma_conj I
  intro heq
  have him_zero : (Gamma I).im = 0 := by
    have him := congr_arg im heq
    rw [hconj, conj_im] at him
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpi_half_gt : 3 / 2 < Real.pi / 2 := by linarith
  have hexp_pi_gt : 16 < Real.exp Real.pi := by
    have h3 : (16 : ℝ) < Real.exp 3 := by
      have h27 : (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
      have hpow : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith
    exact h3.trans (Real.exp_lt_exp.mpr hpi)
  have hexp_pi_half_gt : 4 < Real.exp (Real.pi / 2) := by
    have hsq : (4 : ℝ) ^ 2 < (Real.exp (Real.pi / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show 2 * (Real.pi / 2) = Real.pi by ring]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq
  have hexp_neg_pi_half_lt : Real.exp (-(Real.pi / 2)) < 1 / 4 := by
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hexp_exp_pi_half_lt : Real.exp (-Real.exp (Real.pi / 2)) < 1 / 50 := by
    have h4 : (50 : ℝ) < Real.exp 4 := by
      have h27 : (50 : ℝ) < (2.71 : ℝ) ^ 4 := by norm_num
      have hpow : (2.71 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
      (by nlinarith [Real.exp_lt_exp.mpr hexp_pi_half_gt])
  have hlog2_lt : Real.log 2 < Real.pi / 4 := by
    have h2 : (2 : ℝ) < Real.exp (3 / 4) := by
      have hpow : (2 : ℝ) ^ 4 < (Real.exp (3 / 4)) ^ 4 := by
        rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show 4 * (3 / 4 : ℝ) = 3 by norm_num]
        have h27 : (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
        have h3 : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h3
        linarith
      exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow
    have hlog := Real.log_lt_log (by norm_num) h2
    rw [Real.log_exp] at hlog
    linarith
  have hexp_half_gt : 3 / 5 < Real.exp (-(1 / 2 : ℝ)) := by
    have h1 : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
        rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show 2 * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  have hexp_two_lt : Real.exp (-2 : ℝ) < 1 / 7 := by
    have hsq : (7 : ℝ) < Real.exp 2 := by
      have hpow : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
  let a₁ : ℝ := Real.exp (-(Real.pi / 2))
  let a₂ : ℝ := Real.exp (Real.pi / 2)
  have ha₁_pos : 0 < a₁ := Real.exp_pos _
  have ha₁_lt : a₁ < 1 / 2 := hexp_neg_pi_half_lt.trans (by norm_num)
  have ha₂_gt : 2 < a₂ := (by norm_num : (2 : ℝ) < 4).trans hexp_pi_half_gt
  have hint_all : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Real.cos (Real.log t)) (Ioi 0) := by
    refine (integrableOn_real_exp_neg_mul_rpow one_pos one_pos).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine Continuous.continuousOn (Real.continuous_exp.comp continuous_neg) |>.mul ?_
      exact continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
        Real.continuous_cos.continuousAt.comp (Real.continuousAt_log ht.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), sub_self, Real.rpow_zero,
        mul_one, one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit₁ :
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (Real.log t) =
        (∫ t in Ioc 0 a₁, Real.exp (-t) * Real.cos (Real.log t)) +
          ∫ t in Ioi a₁, Real.exp (-t) * Real.cos (Real.log t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi ha₁_pos.le)),
      Ioc_union_Ioi_eq_Ioi ha₁_pos.le]
  have hsplit₂ :
      ∫ t in Ioi a₁, Real.exp (-t) * Real.cos (Real.log t) =
        (∫ t in Ioc a₁ a₂, Real.exp (-t) * Real.cos (Real.log t)) +
          ∫ t in Ioi a₂, Real.exp (-t) * Real.cos (Real.log t) := by
    have ha₁₂ : a₁ ≤ a₂ := le_of_lt (ha₁_lt.trans (by linarith))
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set ((Ioc_subset_Ioc_left ha₁_pos.le).trans Ioc_subset_Ioi_self))
      (hint_all.mono_set (Ioi_subset_Ioi (ha₁_pos.trans_le ha₁₂).le)),
      Ioc_union_Ioi_eq_Ioi ha₁₂]
  have h1_bound : -a₁ ≤ ∫ t in Ioc 0 a₁, Real.exp (-t) * Real.cos (Real.log t) := by
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Real.cos (Real.log t)) (Ioc 0 a₁) :=
      hint_all.mono_set Ioc_subset_Ioi_self
    have hconst : IntegrableOn (fun _ : ℝ ↦ (-1 : ℝ)) (Ioc 0 a₁) :=
      integrableOn_const (hs := by simp)
    have hle := setIntegral_mono_on hconst hint1 measurableSet_Ioc fun t _ ↦ by
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioc.mp ‹_› |>.1])
      nlinarith [Real.exp_pos (-t), Real.neg_one_le_cos (Real.log t)]
    simpa [Real.volume_Ioc, sub_zero, ha₁_pos.le] using hle
  have h3_bound : -Real.exp (-a₂) ≤ ∫ t in Ioi a₂, Real.exp (-t) * Real.cos (Real.log t) := by
    have hint3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Real.cos (Real.log t)) (Ioi a₂) :=
      hint_all.mono_set (Ioi_subset_Ioi (by linarith))
    have hexp_int : IntegrableOn (fun t : ℝ ↦ -Real.exp (-t)) (Ioi a₂) :=
      (integrableOn_real_exp_neg_mul_rpow one_pos one_pos).mono_set
        (Ioi_subset_Ioi (by linarith)) |>.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi |>.neg
    have hle := setIntegral_mono_on hexp_int hint3 measurableSet_Ioi fun t _ ↦ by
      nlinarith [Real.exp_pos (-t), Real.neg_one_le_cos (Real.log t)]
    have hval : ∫ t in Ioi a₂, -Real.exp (-t) = -Real.exp (-a₂) := by
      rw [integral_neg, integral_exp_neg_Ioi a₂]
    linarith
  have h2_bound : (7 / 10 : ℝ) * (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-2 : ℝ)) ≤
      ∫ t in Ioc a₁ a₂, Real.exp (-t) * Real.cos (Real.log t) := by
    have hsub_set : Ioc (1 / 2 : ℝ) 2 ⊆ Ioc a₁ a₂ := Ioc_subset_Ioc ha₁_lt.le ha₂_gt.le
    have hnonneg : ∀ t ∈ Ioc a₁ a₂, 0 ≤ Real.exp (-t) * Real.cos (Real.log t) := by
      intro t ht
      have htpos : 0 < t := ha₁_pos.trans ht.1
      have hlog_ge : -(Real.pi / 2) ≤ Real.log t := by
        simpa [a₁, Real.log_exp] using Real.log_le_log ha₁_pos ht.1.le
      have hlog_le : Real.log t ≤ Real.pi / 2 := by
        simpa [a₂, Real.log_exp] using Real.log_le_log htpos ht.2
      exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨hlog_ge, hlog_le⟩)
    have hmono1 :
        ∫ t in Ioc (1 / 2 : ℝ) 2, Real.exp (-t) * Real.cos (Real.log t) ≤
          ∫ t in Ioc a₁ a₂, Real.exp (-t) * Real.cos (Real.log t) :=
      setIntegral_mono_set
        (hint_all.mono_set ((Ioc_subset_Ioc_left ha₁_pos.le).trans Ioc_subset_Ioi_self))
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg) hsub_set.eventuallySubset
    have hcos_lb : ∀ t ∈ Ioc (1 / 2 : ℝ) 2, (7 / 10 : ℝ) ≤ Real.cos (Real.log t) := by
      intro t ht
      have hle_pi4 : |Real.log t| ≤ Real.pi / 4 := by
        rw [abs_le]
        constructor
        · have hlog := Real.log_le_log (by norm_num) ht.1.le
          rw [one_div, Real.log_inv] at hlog
          linarith
        · exact (Real.log_le_log (by linarith [ht.1]) ht.2).trans hlog2_lt.le
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.log t) := by
        rw [← Real.cos_abs (Real.log t)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hle_pi4.trans (by linarith)⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ hle_pi4
      rw [Real.cos_pi_div_four] at hcos_ge
      have hsq2 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      exact hsq2.trans hcos_ge
    have hmono2 :
        ∫ t in Ioc (1 / 2 : ℝ) 2, (7 / 10 : ℝ) * Real.exp (-t) ≤
          ∫ t in Ioc (1 / 2 : ℝ) 2, Real.exp (-t) * Real.cos (Real.log t) := by
      refine setIntegral_mono_on (((continuous_const.mul (Real.continuous_exp.comp
          continuous_neg)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (hint_all.mono_set ((Ioc_subset_Ioc_left (by norm_num)).trans Ioc_subset_Ioi_self))
        measurableSet_Ioc fun t ht ↦ ?_
      rw [mul_comm (7 / 10 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hcos_lb t ht) (Real.exp_pos _).le
    have hexp_eval :
        ∫ t in Ioc (1 / 2 : ℝ) 2, (7 / 10 : ℝ) * Real.exp (-t) =
          (7 / 10 : ℝ) * (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-2 : ℝ)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
      have hderiv : ∀ x ∈ uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t))
          (Real.exp (-x)) x := fun x _ ↦
        ((hasDerivAt_neg x).exp).fun_neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
      ring
    linarith
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (Real.log t) := by
    rw [hsplit₁, hsplit₂]
    linarith [hexp_neg_pi_half_lt, hexp_exp_pi_half_lt, hexp_half_gt, hexp_two_lt]
  linarith [im_Gamma_I_eq_neg_integral]

/-- Two-point sharpness witness: the equality `Γ(i) * ω^(-i) = Γ(-i) * ω^i` fails across `ω > 0`
(even at `ω = 1` and `ω = exp (π / 2)`). -/
theorem not_forall_pos_Gamma_I_mul_cpow_eq :
    ¬ ∀ ω : ℝ, 0 < ω → Gamma I * (ω : ℂ) ^ (-I) = Gamma (-I) * (ω : ℂ) ^ I := by
  intro hall
  have h1 := hall 1 zero_lt_one
  simp only [ofReal_one, one_cpow, mul_one] at h1
  exact Gamma_I_ne_Gamma_neg_I h1

end Complex
