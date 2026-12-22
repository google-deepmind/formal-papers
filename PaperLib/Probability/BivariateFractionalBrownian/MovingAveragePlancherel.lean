module

public import PaperLib.Probability.BivariateFractionalBrownian.MovingAverageKernels
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Probability.BivariateFractionalBrownian.FractionalIntegrals
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Plancherel Representation for Moving-Average Fractional Kernels

This module computes the `L²(ℝ)` Fourier transforms of the causal and well-balanced moving-average
fractional Brownian motion (fBm) kernels via exponentially damped `L¹ ∩ L²` approximations and
derives the Plancherel equivalence between their time-domain `L²(ℝ)` inner products and the
harmonizable spectral integrals on `(0, ∞)` for all Hurst parameters `H₁, H₂ ∈ (0, 1)`.

## Main declarations

* `ProbabilityTheory.integral_causalFbmKernel_mul_eq_harmonic`: Plancherel equivalence between the
  causal moving-average kernel inner product and the harmonizable cross-spectral integral.
* `ProbabilityTheory.integral_wellBalancedFbmKernel_mul_eq_harmonic`: Plancherel equivalence
  between the well-balanced moving-average kernel inner product and the harmonizable
  cross-spectral integral.

## References

* Hubert Woszczek, Agnieszka Wylomanska, *Cyclic fractional Gaussian noise: time and frequency
  domain properties*, arXiv:2604.22813 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. `L²(ℝ)` Fourier Transform Limit and Explicit Damped Transforms -/

private lemma memLp_ofReal {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.comp_memLp' hf

private lemma ae_fourier_toLp_seq {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {Φ : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg_int : ∀ n : ℕ, Integrable (g n) volume)
    (hg_mem : ∀ n : ℕ, MemLp (g n) 2 volume)
    (hg_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, (g n x - f x) ^ 2) atTop (𝓝 0))
    (hΦ_lim : ∀ ξ : ℝ, ξ ≠ 0 →
      Tendsto (fun n : ℕ ↦ 𝓕 (fun x ↦ (g n x : ℂ)) ξ) atTop (𝓝 (Φ ξ))) :
    ⇑(𝓕 ((memLp_ofReal hf).toLp (fun x ↦ (f x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume] Φ := by
  let F : Lp ℂ 2 volume := (memLp_ofReal hf).toLp (fun x ↦ (f x : ℂ))
  let G : ℕ → Lp ℂ 2 volume := fun n ↦ (memLp_ofReal (hg_mem n)).toLp (fun x ↦ (g n x : ℂ))
  have hG_tendsto : Tendsto G atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n : ℕ, ‖G n - F‖ = Real.sqrt (∫ x : ℝ, (g n x - f x) ^ 2) := fun n ↦ by
      have hdiff : MemLp (fun x : ℝ ↦ (g n x : ℂ) - (f x : ℂ)) 2 volume :=
        (memLp_ofReal (hg_mem n)).sub (memLp_ofReal hf)
      have htoLp : G n - F = hdiff.toLp (fun x : ℝ ↦ (g n x : ℂ) - (f x : ℂ)) := by
        refine Lp.ext ?_
        filter_upwards [(memLp_ofReal (hg_mem n)).coeFn_toLp, (memLp_ofReal hf).coeFn_toLp,
          hdiff.coeFn_toLp, Lp.coeFn_sub (G n) F] with y h1 h2 h3 h4
        rw [h4, Pi.sub_apply, h1, h2, h3]
      have hsq : ‖G n - F‖ ^ 2 = ∫ x : ℝ, (g n x - f x) ^ 2 := by
        have hnorm_c : ((‖G n - F‖ ^ 2 : ℝ) : ℂ) =
            ⟪hdiff.toLp (fun x : ℝ ↦ (g n x : ℂ) - (f x : ℂ)),
              hdiff.toLp (fun x : ℝ ↦ (g n x : ℂ) - (f x : ℂ))⟫_ℂ := by
          rw [← htoLp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          simp
        rw [← Complex.ofReal_inj, hnorm_c, L2.inner_toLp _ hdiff]
        have hcongr :
            (fun x : ℝ ↦ ⟪(hdiff.toLp (fun x : ℝ ↦ (g n x : ℂ) - (f x : ℂ))) x,
              (g n x : ℂ) - (f x : ℂ)⟫_ℂ) =ᵐ[volume]
            fun x : ℝ ↦ (((g n x - f x) ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hdiff.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, ← Complex.ofReal_sub, Complex.conj_ofReal,
            ← Complex.ofReal_mul, sq]
        rw [integral_congr_ae hcongr, integral_complex_ofReal]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hg_lim
  have hFG_tendsto : Tendsto (fun n ↦ (𝓕 (G n) : Lp ℂ 2 volume)) atTop
      (𝓝 (𝓕 F : Lp ℂ 2 volume)) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto.comp hG_tendsto
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hFG_tendsto).exists_seq_tendsto_ae
  have hae_fourier : ∀ n : ℕ,
      ⇑(𝓕 (G n) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 (fun x ↦ (g n x : ℂ)) :=
    fun n ↦ (hg_int n).ofReal.coeFn_fourier_toLp (memLp_ofReal (hg_mem n))
  have hae_all : ∀ᵐ ξ ∂volume, ∀ n : ℕ,
      ⇑(𝓕 (G n) : Lp ℂ 2 volume) ξ = 𝓕 (fun x ↦ (g n x : ℂ)) ξ :=
    ae_all_iff.mpr hae_fourier
  have hae_ne_zero : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hφ_ae, hae_all, hae_ne_zero] with ξ hξ_lim hξ_eq hξ0
  have hξ_lim' :
      Tendsto (fun n ↦ 𝓕 (fun x ↦ (g (φ n) x : ℂ)) ξ) atTop
        (𝓝 (⇑(𝓕 F : Lp ℂ 2 volume) ξ)) :=
    hξ_lim.congr' (Eventually.of_forall fun n ↦ hξ_eq (φ n))
  exact tendsto_nhds_unique hξ_lim' ((hΦ_lim ξ hξ0).comp hφ_mono.tendsto_atTop)

private lemma fourier_dampedPosRpow_sub (c : ℝ) {ε β : ℝ} (hε : 0 < ε) (hβ : -1 < β) (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (c - x) : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * c * ξ) *
        (Complex.Gamma (β + 1) * ((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) ^ (-(β + 1) : ℂ)) := by
  have hsub :
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (c - x) : ℂ) =
      ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
        (dampedPosRpow ε β u : ℂ) := by
    rw [← integral_sub_left_eq_self
      (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
        (dampedPosRpow ε β u : ℂ)) volume c]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast
    ring_nf
  rw [hsub, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (fun u hu ↦ by simp [dampedPosRpow_apply, mem_Ioi.not.mp hu])]
  have hz : 0 < ((ε : ℂ) - 2 * Real.pi * Complex.I * ξ).re := by simpa using hε
  have hcongr :
      ∫ u in Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
        (dampedPosRpow ε β u : ℂ) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * c * ξ) *
        ((u : ℂ) ^ (β : ℂ) * Complex.exp (-((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [dampedPosRpow_apply]
    split_ifs
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hu.le β]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
        Complex.exp (((-ε * u : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * c * ξ) *
          Complex.exp (-((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
          (Complex.exp (((-ε * u : ℝ) : ℂ)) * (u : ℂ) ^ (β : ℂ))
        = (Complex.exp (-2 * Real.pi * Complex.I * (c - u) * ξ) *
            Complex.exp (((-ε * u : ℝ) : ℂ))) * (u : ℂ) ^ (β : ℂ) := by ring
      _ = (Complex.exp (-2 * Real.pi * Complex.I * c * ξ) *
            Complex.exp (-((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) * u)) * (u : ℂ) ^ (β : ℂ) := by
          rw [hexp]
      _ = Complex.exp (-2 * Real.pi * Complex.I * c * ξ) *
            ((u : ℂ) ^ (β : ℂ) * Complex.exp (-((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) * u)) := by
          ring
  have hlap :
      ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (β : ℂ) * Complex.exp (-((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) * u) =
      Complex.Gamma (β + 1) * ((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) ^ (-(β + 1) : ℂ) := by
    simpa only [add_sub_cancel_right, neg_mul] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := (β : ℂ) + 1)
        (by simp; linarith) hz
  rw [hcongr, integral_const_mul, hlap]

private lemma fourier_dampedFbmPlus (t : ℝ) {ε β : ℝ} (hε : 0 < ε) (hβ : -1 < β) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (dampedFbmPlus ε t β x : ℂ)) ξ =
      Complex.Gamma (β + 1) * (Complex.exp (-2 * Real.pi * Complex.I * t * ξ) - 1) *
        ((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) ^ (-(β + 1) : ℂ) := by
  rw [Real.fourier_eq']
  have hmeas_exp : Measurable (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp.measurable
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ = 1 := fun x ↦ by
    rw [Complex.norm_exp]
    simp
  have hint1 : Integrable (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * x * ξ) *
        (dampedPosRpow ε β (t - x) : ℂ)) volume := by
    have hmeas1 : Measurable (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) *
        (dampedPosRpow ε β (t - x) : ℂ)) :=
      hmeas_exp.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_dampedPosRpow ε β).comp (measurable_const.sub measurable_id)))
    refine ((integrable_dampedPosRpow hε hβ).comp_sub_left t).mono' hmeas1.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (dampedPosRpow_nonneg ε β (t - x))]
  have hint2 : Integrable (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (-x) : ℂ)) volume := by
    have hmeas2 : Measurable (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * x * ξ) *
        (dampedPosRpow ε β (-x) : ℂ)) :=
      hmeas_exp.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_dampedPosRpow ε β).comp measurable_neg))
    refine ((integrable_dampedPosRpow hε hβ).comp_neg).mono' hmeas2.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (dampedPosRpow_nonneg ε β (-x))]
  have hcongr :
      (fun x : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * (inner ℝ x ξ : ℝ)) * Complex.I)) •
        (dampedFbmPlus ε t β x : ℂ)) =
      fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (t - x) : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (-x) : ℂ) := by
    ext x
    rw [smul_eq_mul, dampedFbmPlus_apply, Complex.ofReal_sub, mul_sub]
    congr 2 <;> · push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  rw [hcongr, integral_sub hint1 hint2, fourier_dampedPosRpow_sub t hε hβ ξ]
  have h0 :
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ξ) * (dampedPosRpow ε β (-x) : ℂ) =
      Complex.Gamma (β + 1) * ((ε : ℂ) - 2 * Real.pi * Complex.I * ξ) ^ (-(β + 1) : ℂ) := by
    have h := fourier_dampedPosRpow_sub 0 hε hβ ξ
    simpa [sub_eq_add_neg] using h
  rw [h0]
  ring

private lemma cpow_neg_two_pi_I_mul_of_pos {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) :
    ((-2 * Real.pi * Complex.I * ξ : ℂ)) ^ (-(β + 1) : ℂ) =
      (((2 * Real.pi * ξ) ^ (-(β + 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 2 * (β + 1))) := by
  set y : ℝ := 2 * Real.pi * ξ
  have hy : 0 < y := by positivity
  have heq : (-2 * Real.pi * Complex.I * (ξ : ℂ)) = (y : ℂ) * (-Complex.I) := by
    push_cast [y]
    ring
  have hne : (y : ℂ) * (-Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [heq, Complex.cpow_def_of_ne_zero hne,
    Complex.log_ofReal_mul hy (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
  have hexp_eq :
      ((Real.log y : ℂ) + -(Real.pi / 2) * Complex.I) * (-(β + 1 : ℂ)) =
      ((Real.log y * -(β + 1) : ℝ) : ℂ) +
        Complex.I * (((Real.pi / 2 * (β + 1) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hy (-(β + 1))]
  congr 2
  push_cast
  ring

private noncomputable def fbmPlusFourierLimit (t β ξ : ℝ) : ℂ :=
  if 0 < ξ then
    Complex.Gamma (β + 1) * (Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) - 1) *
      (((2 * Real.pi * ξ) ^ (-(β + 1)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2 * (β + 1)))
  else
    starRingEnd ℂ (Complex.Gamma (β + 1) *
      (Complex.exp (-Complex.I * t * (2 * Real.pi * (-ξ))) - 1) *
      (((2 * Real.pi * (-ξ)) ^ (-(β + 1)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi / 2 * (β + 1))))

private lemma fbmPlusFourierLimit_neg (t β : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    fbmPlusFourierLimit t β (-ξ) = starRingEnd ℂ (fbmPlusFourierLimit t β ξ) := by
  rw [fbmPlusFourierLimit, fbmPlusFourierLimit]
  split_ifs with h1
  · exfalso; linarith
  · simp

private lemma fbmPlusFourierLimit_eq_of_ne_zero (t β : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    fbmPlusFourierLimit t β ξ =
      Complex.Gamma (β + 1) * (Complex.exp (-2 * Real.pi * Complex.I * t * ξ) - 1) *
        ((-2 * Real.pi * Complex.I * ξ : ℂ)) ^ (-(β + 1) : ℂ) := by
  rcases hξ.lt_or_gt with hξ_neg | hξ_pos
  · have hpos : 0 < -ξ := neg_pos.mpr hξ_neg
    have hneg_eq : fbmPlusFourierLimit t β ξ =
        starRingEnd ℂ (fbmPlusFourierLimit t β (-ξ)) := by
      simpa only [neg_neg] using fbmPlusFourierLimit_neg t β hpos
    rw [hneg_eq, fbmPlusFourierLimit]
    split_ifs
    have hconj :
        starRingEnd ℂ ((-2 * Real.pi * Complex.I * (-ξ : ℝ) : ℂ)) =
        (-2 * Real.pi * Complex.I * (ξ : ℂ)) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      ring
    have harg : ((-2 * Real.pi * Complex.I * (-ξ : ℝ) : ℂ)).arg ≠ Real.pi := by
      have heq : (-2 * Real.pi * Complex.I * (-ξ : ℝ) : ℂ) =
          ((2 * Real.pi * (-ξ) : ℝ) : ℂ) * (-Complex.I) := by
        push_cast
        ring
      rw [heq, Complex.arg_ofReal_mul (by positivity), Complex.arg_neg_I]
      linarith [Real.pi_pos]
    have hcpow :
        starRingEnd ℂ (((-2 * Real.pi * Complex.I * (-ξ : ℝ) : ℂ)) ^ (-(β + 1) : ℂ)) =
        ((-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ (-(β + 1) : ℂ)) := by
      have h := Complex.conj_cpow ((-2 * Real.pi * Complex.I * (-ξ : ℝ) : ℂ))
        (-(β + 1) : ℂ) harg
      have hconj_exp : starRingEnd ℂ (-(β + 1 : ℂ)) = -(β + 1 : ℂ) := by simp
      rw [hconj, hconj_exp] at h
      exact h.symm
    rw [← hcpow, cpow_neg_two_pi_I_mul_of_pos hpos β]
    simp only [map_mul, map_sub, map_one, map_neg, map_ofNat, neg_neg, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    have hG : starRingEnd ℂ (Complex.Gamma (β + 1)) = Complex.Gamma (β + 1) := by
      rw [show (β + 1 : ℂ) = ((β + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        Complex.conj_ofReal]
    have hexp : Complex.exp (Complex.I * t * (2 * Real.pi * -(ξ : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * t * ξ) := by
      congr 1; ring
    rw [hG, hexp]
    ring
  · rw [fbmPlusFourierLimit]
    split_ifs with h
    · rw [cpow_neg_two_pi_I_mul_of_pos hξ_pos β]
      have hexp : Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) =
          Complex.exp (-2 * Real.pi * Complex.I * t * ξ) := by
        congr 1; ring
      rw [hexp]
      ring
    · exfalso; exact h hξ_pos

private lemma tendsto_fourier_dampedFbmPlus (t : ℝ) {β : ℝ} (hβ0 : -1 / 2 < β) (hβ1 : β < 1 / 2) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ (|t| + 1)⁻¹) ∧
      Tendsto (fun n ↦ ∫ x : ℝ, (dampedFbmPlus (ε n) t β x - fbmPlusKernel t β x) ^ 2)
        atTop (𝓝 0) ∧
      (∀ ξ : ℝ, ξ ≠ 0 →
        Tendsto (fun n ↦ 𝓕 (fun x ↦ (dampedFbmPlus (ε n) t β x : ℂ)) ξ)
          atTop (𝓝 (fbmPlusFourierLimit t β ξ))) := by
  have hβ_gt : -1 < β := by linarith
  set ε : ℕ → ℝ := fun n ↦ ((|t| + 1) * ((n : ℝ) + 1))⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_le : ∀ n, ε n ≤ (|t| + 1)⁻¹ := fun n ↦ by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [show (0 : ℝ) < |t| + 1 from by positivity]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h : ε = fun n : ℕ ↦ (|t| + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      ext n; simp only [ε, mul_inv]
    rw [h]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul hinv
  have hsq_lim : Tendsto (fun n ↦ ∫ x : ℝ, (dampedFbmPlus (ε n) t β x - fbmPlusKernel t β x) ^ 2)
      atTop (𝓝 0) :=
    (tendsto_sq_dampedFbmPlus t hβ0 hβ1).comp (tendsto_nhdsWithin_iff.mpr ⟨hε_lim,
      Eventually.of_forall hε_pos⟩)
  refine ⟨ε, hε_pos, hε_le, hsq_lim, fun ξ hξ0 ↦ ?_⟩
  simp_rw [fourier_dampedFbmPlus t (hε_pos _) hβ_gt ξ]
  rw [fbmPlusFourierLimit_eq_of_ne_zero t β hξ0]
  have hslit : (-2 * Real.pi * Complex.I * ξ : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [Real.pi_ne_zero, hξ0]
  have hz_lim : Tendsto (fun n ↦ ((ε n : ℂ) - 2 * Real.pi * Complex.I * ξ)) atTop
      (𝓝 (-2 * Real.pi * Complex.I * ξ)) := by
    simpa using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).sub tendsto_const_nhds
  exact tendsto_const_nhds.mul ((continuousAt_cpow_const hslit).tendsto.comp hz_lim)

private lemma ae_fourier_toLp_fbmPlusKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    ⇑(𝓕 ((memLp_ofReal (memLp_fbmPlusKernel hH0 hH1 t)).toLp
      (fun x : ℝ ↦ (fbmPlusKernel t (H - 1 / 2) x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      fbmPlusFourierLimit t (H - 1 / 2) := by
  set β : ℝ := H - 1 / 2
  have hβ_def : β = H - 1 / 2 := rfl
  have hβ0 : -1 / 2 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hβ_gt : -1 < β := by linarith
  obtain ⟨ε, hε_pos, hε_le, hsq_lim, hpt_lim⟩ := tendsto_fourier_dampedFbmPlus t hβ0 hβ1
  exact ae_fourier_toLp_seq (memLp_fbmPlusKernel hH0 hH1 t)
    (fun n ↦ integrable_dampedFbmPlus (hε_pos n) hβ_gt)
    (fun n ↦ memLp_dampedFbmPlus (hε_pos n).le (hε_le n) hβ0 hβ1)
    hsq_lim hpt_lim

private lemma ae_fourier_toLp_fbmMinusKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    ⇑(𝓕 ((memLp_ofReal (memLp_fbmMinusKernel hH0 hH1 t)).toLp
      (fun x : ℝ ↦ (fbmMinusKernel t (H - 1 / 2) x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ fbmPlusFourierLimit (-t) (H - 1 / 2) (-ξ) := by
  set β : ℝ := H - 1 / 2
  have hβ_def : β = H - 1 / 2 := rfl
  have hβ0 : -1 / 2 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hβ_gt : -1 < β := by linarith
  obtain ⟨ε, hε_pos, hε_le, hsq_lim, hpt_lim⟩ := tendsto_fourier_dampedFbmPlus (-t) hβ0 hβ1
  let g : ℕ → ℝ → ℝ := fun n x ↦ dampedFbmPlus (ε n) (-t) β (-x)
  have hg_sq : Tendsto (fun n ↦ ∫ x : ℝ, (g n x - fbmMinusKernel t β x) ^ 2) atTop (𝓝 0) := by
    refine hsq_lim.congr' (Eventually.of_forall fun n ↦ ?_)
    simp_rw [g, fbmMinusKernel_eq_fbmPlusKernel_neg t β]
    exact (integral_neg_eq_self (fun x ↦ (dampedFbmPlus (ε n) (-t) β x -
      fbmPlusKernel (-t) β x) ^ 2) volume).symm
  have hfourier_neg : ∀ (n : ℕ) (ξ : ℝ),
      𝓕 (fun x : ℝ ↦ (g n x : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (dampedFbmPlus (ε n) (-t) β x : ℂ)) (-ξ) := fun n ξ ↦ by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, g, neg_neg]
    congr 2
    push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  exact ae_fourier_toLp_seq (g := g) (memLp_fbmMinusKernel hH0 hH1 t)
    (fun n ↦ (integrable_dampedFbmPlus (hε_pos n) hβ_gt).comp_neg)
    (fun n ↦ (memLp_dampedFbmPlus (hε_pos n).le (hε_le n) hβ0 hβ1).comp_measurePreserving
      (Measure.measurePreserving_neg volume))
    hg_sq (fun ξ hξ0 ↦ by
      simp_rw [hfourier_neg]
      exact hpt_lim (-ξ) (neg_ne_zero.mpr hξ0))

/-! ### 2. Plancherel Equivalence with the Harmonic Representation -/

private lemma integral_real_mul_eq_two_mul_re_Ioi_of_ae_fourier {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) {Φ₁ Φ₂ : ℝ → ℂ}
    (hΦ₁ : ⇑(𝓕 ((memLp_ofReal hf₁).toLp (fun x ↦ (f₁ x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume] Φ₁)
    (hΦ₂ : ⇑(𝓕 ((memLp_ofReal hf₂).toLp (fun x ↦ (f₂ x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume] Φ₂)
    (hsym₁ : ∀ ξ : ℝ, 0 < ξ → Φ₁ (-ξ) = starRingEnd ℂ (Φ₁ ξ))
    (hsym₂ : ∀ ξ : ℝ, 0 < ξ → Φ₂ (-ξ) = starRingEnd ℂ (Φ₂ ξ)) :
    ∫ x : ℝ, f₁ x * f₂ x = 2 * ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ).re := by
  have hfc₁ := memLp_ofReal hf₁
  have hfc₂ := memLp_ofReal hf₂
  let F₁ : Lp ℂ 2 volume := hfc₁.toLp (fun x ↦ (f₁ x : ℂ))
  let F₂ : Lp ℂ 2 volume := hfc₂.toLp (fun x ↦ (f₂ x : ℂ))
  have hint_prod : Integrable (fun ξ : ℝ ↦ starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ) volume := by
    refine (L2.integrable_inner (𝓕 F₁ : Lp ℂ 2 volume) (𝓕 F₂ : Lp ℂ 2 volume)).congr ?_
    filter_upwards [hΦ₁, hΦ₂] with ξ h1 h2
    rw [RCLike.inner_apply, h1, h2, mul_comm]
  have hinner_time : ⟪F₁, F₂⟫_ℂ = ((∫ x : ℝ, f₁ x * f₂ x : ℝ) : ℂ) := by
    rw [L2.inner_toLp _ hfc₂]
    have hcongr : (fun x : ℝ ↦ ⟪F₁ x, (f₂ x : ℂ)⟫_ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ((f₁ x * f₂ x : ℝ) : ℂ) := by
      filter_upwards [hfc₁.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rw [integral_congr_ae hcongr, integral_complex_ofReal]
  have hinner_freq : ⟪(𝓕 F₁ : Lp ℂ 2 volume), (𝓕 F₂ : Lp ℂ 2 volume)⟫_ℂ =
      ((2 * ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ).re : ℝ) : ℂ) := by
    have h1 : ⟪(𝓕 F₁ : Lp ℂ 2 volume), (𝓕 F₂ : Lp ℂ 2 volume)⟫_ℂ =
        ∫ ξ : ℝ, starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ₁, hΦ₂] with ξ h1 h2
      rw [RCLike.inner_apply, h1, h2, mul_comm]
    rw [h1, ← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint_prod.integrableOn hint_prod.integrableOn]
    have hIic : ∫ ξ in Iic (0 : ℝ), starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ =
        starRingEnd ℂ (∫ ξ in Ioi (0 : ℝ), starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ) := by
      have hneg : ∫ ξ in Iic (0 : ℝ), starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ =
          ∫ ξ in Ioi (0 : ℝ), starRingEnd ℂ (Φ₁ (-ξ)) * Φ₂ (-ξ) := by
        simpa only [neg_neg, neg_zero] using
          integral_comp_neg_Iic (0 : ℝ) (fun ξ ↦ starRingEnd ℂ (Φ₁ (-ξ)) * Φ₂ (-ξ))
      rw [hneg, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
      rw [hsym₁ ξ hξ, hsym₂ ξ hξ, map_mul]
    have hre : (∫ x in Ioi (0 : ℝ), starRingEnd ℂ (Φ₁ x) * Φ₂ x).re =
        ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ (Φ₁ ξ) * Φ₂ ξ).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_prod.integrableOn).symm
    rw [hIic, add_comm, Complex.add_conj, hre]
  have hplanch : ⟪F₁, F₂⟫_ℂ = ⟪(𝓕 F₁ : Lp ℂ 2 volume), (𝓕 F₂ : Lp ℂ 2 volume)⟫_ℂ :=
    (Lp.inner_fourier_eq F₁ F₂).symm
  rw [hinner_time, hinner_freq] at hplanch
  exact Complex.ofReal_injective hplanch

private lemma two_mul_integral_Ioi_mul_two_pi (g : ℝ → ℝ) :
    2 * ∫ ξ in Ioi (0 : ℝ), g (2 * Real.pi * ξ) = (1 / Real.pi) * ∫ y in Ioi (0 : ℝ), g y := by
  rw [MeasureTheory.integral_comp_mul_left_Ioi g 0 Real.two_pi_pos, mul_zero, smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

private noncomputable def causalFourierTarget (σ H t ξ : ℝ) : ℂ :=
  (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
    (fbmPlusFourierLimit t (H - 1 / 2) ξ / Complex.Gamma (H + 1 / 2))

private lemma causalFourierTarget_neg (σ H t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    causalFourierTarget σ H t (-ξ) = starRingEnd ℂ (causalFourierTarget σ H t ξ) := by
  have hG : starRingEnd ℂ (Complex.Gamma (H + 1 / 2)) = Complex.Gamma (H + 1 / 2) := by
    rw [show (H + 1 / 2 : ℂ) = ((H + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Complex.conj_ofReal]
  simp only [causalFourierTarget, map_mul, map_div₀, Complex.conj_ofReal,
    fbmPlusFourierLimit_neg t (H - 1 / 2) hξ, hG]

private lemma causalFourierTarget_of_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (σ t : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    causalFourierTarget σ H t ξ =
      (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
        (Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) - 1) *
        (((2 * Real.pi * ξ) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 * (H + 1 / 2) : ℝ) : ℂ)) := by
  have hΓ : (Complex.Gamma (H + 1 / 2) : ℂ) ≠ 0 := by
    rw [show (H + 1 / 2 : ℂ) = ((H + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [causalFourierTarget, fbmPlusFourierLimit]
  split_ifs
  have hG_eq : Complex.Gamma (((H - 1 / 2 : ℝ) : ℂ) + 1) = Complex.Gamma ((H : ℂ) + 1 / 2) := by
    congr 1; push_cast; ring
  have hexp : -(H - 1 / 2 + 1) = -(H + 1 / 2) := by ring
  have harg : (Real.pi / 2 * (((H - 1 / 2 : ℝ) : ℂ) + 1)) =
      ((Real.pi / 2 * (H + 1 / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hG_eq, hexp, harg]
  calc
    (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
        (Complex.Gamma ((H : ℂ) + 1 / 2) *
          (Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) - 1) *
          (((2 * Real.pi * ξ) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 * (H + 1 / 2) : ℝ) : ℂ)) /
          Complex.Gamma ((H : ℂ) + 1 / 2))
      = (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
          (Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) - 1) *
          (((2 * Real.pi * ξ) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 * (H + 1 / 2) : ℝ) : ℂ)) *
          (Complex.Gamma ((H : ℂ) + 1 / 2) / Complex.Gamma ((H : ℂ) + 1 / 2)) := by ring
    _ = _ := by rw [div_self hΓ, mul_one]

private lemma ae_fourier_toLp_causalFbmKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (σ t : ℝ) :
    ⇑(𝓕 ((memLp_ofReal (memLp_causalFbmKernel hH0 hH1 σ t)).toLp
      (fun x : ℝ ↦ (causalFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      causalFourierTarget σ H t := by
  have hf := memLp_ofReal (memLp_causalFbmKernel hH0 hH1 σ t)
  have hfp := memLp_ofReal (memLp_fbmPlusKernel hH0 hH1 t)
  set c : ℂ := ((σ * causalFbmConst H : ℝ) : ℂ)
  let Fp : Lp ℂ 2 volume := hfp.toLp (fun x : ℝ ↦ (fbmPlusKernel t (H - 1 / 2) x : ℂ))
  have htoLp : hf.toLp (fun x : ℝ ↦ (causalFbmKernel σ H t x : ℂ)) = c • Fp := by
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, hfp.coeFn_toLp, Lp.coeFn_smul c Fp] with y h1 h2 h3
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, causalFbmKernel_apply, Complex.ofReal_mul]
  have hsmul :
      ⇑(𝓕 (hf.toLp (fun x : ℝ ↦ (causalFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ c * ⇑(𝓕 Fp : Lp ℂ 2 volume) ξ := by
    have h1 : ⇑(𝓕 (hf.toLp (fun x : ℝ ↦ (causalFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =
        ⇑(c • (𝓕 Fp : Lp ℂ 2 volume)) := by
      rw [htoLp]
      exact congrArg (fun x : Lp ℂ 2 volume ↦ ⇑x) (map_smul (Lp.fourierTransformₗᵢ ℝ ℂ) c Fp)
    rw [h1]
    exact Lp.coeFn_smul c (𝓕 Fp : Lp ℂ 2 volume)
  filter_upwards [hsmul, ae_fourier_toLp_fbmPlusKernel hH0 hH1 t] with ξ h1 h2
  rw [h1, h2, causalFourierTarget]
  have hconst : σ * causalFbmConst H =
      (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) /
        Real.Gamma (H + 1 / 2) := by
    rw [← causalFbmConst_mul_gamma hH0 hH1]
    have hΓ : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ]
  have hc_eq : c =
      (((σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) /
        Real.Gamma (H + 1 / 2) : ℝ) : ℂ) := by
    simp only [c, hconst]
  rw [hc_eq, Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    show ((H + 1 / 2 : ℝ) : ℂ) = (H : ℂ) + 1 / 2 by push_cast; ring]
  ring

private noncomputable def wellBalancedFourierTarget (σ H t ξ : ℝ) : ℂ :=
  if 0 < ξ then
    Complex.I * (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
      (Complex.exp (-Complex.I * t * (2 * Real.pi * ξ)) - 1) *
      (((2 * Real.pi * ξ) ^ (-(H + 1 / 2)) : ℝ) : ℂ)
  else
    starRingEnd ℂ (Complex.I *
      (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
      (Complex.exp (-Complex.I * t * (2 * Real.pi * (-ξ))) - 1) *
      (((2 * Real.pi * (-ξ)) ^ (-(H + 1 / 2)) : ℝ) : ℂ))

private lemma wellBalancedFourierTarget_neg (σ H t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    wellBalancedFourierTarget σ H t (-ξ) = starRingEnd ℂ (wellBalancedFourierTarget σ H t ξ) := by
  rw [wellBalancedFourierTarget, wellBalancedFourierTarget]
  split_ifs with h1
  · exfalso; linarith
  · simp

private lemma ae_fourier_toLp_wellBalancedFbmKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (σ t : ℝ) :
    ⇑(𝓕 ((memLp_ofReal (memLp_wellBalancedFbmKernel hH0 hH1 σ t)).toLp
      (fun x : ℝ ↦ (wellBalancedFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      wellBalancedFourierTarget σ H t := by
  have hf := memLp_ofReal (memLp_wellBalancedFbmKernel hH0 hH1 σ t)
  have hfp := memLp_ofReal (memLp_fbmPlusKernel hH0 hH1 t)
  have hfm := memLp_ofReal (memLp_fbmMinusKernel hH0 hH1 t)
  set c : ℂ := ((σ * wellBalancedFbmConst H : ℝ) : ℂ)
  let Fp : Lp ℂ 2 volume := hfp.toLp (fun x : ℝ ↦ (fbmPlusKernel t (H - 1 / 2) x : ℂ))
  let Fm : Lp ℂ 2 volume := hfm.toLp (fun x : ℝ ↦ (fbmMinusKernel t (H - 1 / 2) x : ℂ))
  have htoLp : hf.toLp (fun x : ℝ ↦ (wellBalancedFbmKernel σ H t x : ℂ)) = c • (Fp - Fm) := by
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, hfp.coeFn_toLp, hfm.coeFn_toLp,
      Lp.coeFn_smul c (Fp - Fm), Lp.coeFn_sub Fp Fm] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.smul_apply, smul_eq_mul, h5, Pi.sub_apply]
    simp only [Fp, Fm, h2, h3, wellBalancedFbmKernel_apply, Complex.ofReal_mul,
      Complex.ofReal_sub, c]
  have hsmul :
      ⇑(𝓕 (hf.toLp (fun x : ℝ ↦ (wellBalancedFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ c * (⇑(𝓕 Fp : Lp ℂ 2 volume) ξ - ⇑(𝓕 Fm : Lp ℂ 2 volume) ξ) := by
    have h1 :
        ⇑(𝓕 (hf.toLp (fun x : ℝ ↦ (wellBalancedFbmKernel σ H t x : ℂ))) : Lp ℂ 2 volume) =
        ⇑(c • ((𝓕 Fp : Lp ℂ 2 volume) - (𝓕 Fm : Lp ℂ 2 volume))) := by
      rw [htoLp]
      refine congrArg (fun x : Lp ℂ 2 volume ↦ ⇑x) ?_
      change Lp.fourierTransformₗᵢ ℝ ℂ (c • (Fp - Fm)) =
        c • (Lp.fourierTransformₗᵢ ℝ ℂ Fp - Lp.fourierTransformₗᵢ ℝ ℂ Fm)
      rw [map_smul, map_sub]
    rw [h1]
    filter_upwards [Lp.coeFn_smul c ((𝓕 Fp : Lp ℂ 2 volume) - (𝓕 Fm : Lp ℂ 2 volume)),
      Lp.coeFn_sub (𝓕 Fp : Lp ℂ 2 volume) (𝓕 Fm : Lp ℂ 2 volume)] with ξ ha hb
    rw [ha, Pi.smul_apply, smul_eq_mul, hb, Pi.sub_apply]
  have hae_ne_zero : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hsmul, ae_fourier_toLp_fbmPlusKernel hH0 hH1 t,
    ae_fourier_toLp_fbmMinusKernel hH0 hH1 t, hae_ne_zero] with ξ h1 h2 h3 hξ0
  rw [h1, h2, h3]
  have hcalc : ∀ {η : ℝ}, 0 < η →
      c * (fbmPlusFourierLimit t (H - 1 / 2) η - fbmPlusFourierLimit (-t) (H - 1 / 2) (-η)) =
      Complex.I * (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
        (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
        (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) := by
    intro η hη
    rw [fbmPlusFourierLimit_neg (-t) (H - 1 / 2) hη, fbmPlusFourierLimit, fbmPlusFourierLimit]
    split_ifs
    have hH_c : ((H - 1 / 2 : ℝ) : ℂ) + 1 = ((H + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hH_r : -(H - 1 / 2 + 1) = -(H + 1 / 2) := by ring
    have harg_c : (Real.pi : ℂ) / 2 * ((H + 1 / 2 : ℝ) : ℂ) =
        ((Real.pi * (H - 1 / 2) / 2 + Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hH_c, hH_r, harg_c, Complex.Gamma_ofReal]
    simp only [map_mul, map_sub, map_one, map_neg, map_ofNat, neg_neg, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    have hexp_t : Complex.I * -(t : ℂ) * (2 * Real.pi * η) =
        -Complex.I * t * (2 * Real.pi * η) := by ring
    rw [hexp_t]
    set θ : ℝ := Real.pi * (H - 1 / 2) / 2 + Real.pi / 2
    have hsin_eq :
        Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
        2 * Complex.I * Real.cos (Real.pi * (H - 1 / 2) / 2) := by
      rw [show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin_θ : Real.sin θ = Real.cos (Real.pi * (H - 1 / 2) / 2) := by
        simp only [θ, Real.sin_add_pi_div_two]
      rw [hsin_θ]
      push_cast; ring
    have hsub_eq :
        (Real.Gamma (H + 1 / 2) : ℂ) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ)) -
          (Real.Gamma (H + 1 / 2) : ℂ) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (θ : ℂ)) =
        (Real.Gamma (H + 1 / 2) : ℂ) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
      ring
    rw [hsub_eq, hsin_eq]
    have hconst :
        (c * (Real.Gamma (H + 1 / 2) : ℂ) *
          (2 * Real.cos (Real.pi * (H - 1 / 2) / 2) : ℝ)) =
        ((σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℝ) : ℂ) := by
      simp only [c, ← Complex.ofReal_mul]
      congr 1
      calc σ * wellBalancedFbmConst H * Real.Gamma (H + 1 / 2) *
            (2 * Real.cos (Real.pi * (H - 1 / 2) / 2))
          = σ * (2 * wellBalancedFbmConst H * Real.Gamma (H + 1 / 2) *
              Real.cos (Real.pi * (H - 1 / 2) / 2)) := by ring
        _ = σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) := by
            rw [two_mul_wellBalancedFbmConst_mul_gamma_cos hH0 hH1]
    calc c * ((Real.Gamma (H + 1 / 2) : ℂ) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) *
            (2 * Complex.I * Real.cos (Real.pi * (H - 1 / 2) / 2)))
        = Complex.I *
            (c * (Real.Gamma (H + 1 / 2) : ℂ) *
              (2 * Real.cos (Real.pi * (H - 1 / 2) / 2) : ℝ)) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * (σ * Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) : ℂ) *
            (Complex.exp (-Complex.I * t * (2 * Real.pi * η)) - 1) *
            (((2 * Real.pi * η) ^ (-(H + 1 / 2)) : ℝ) : ℂ) := by
          rw [hconst]; push_cast; ring
  rcases hξ0.lt_or_gt with hξ_neg | hξ_pos
  · have hpos : 0 < -ξ := neg_pos.mpr hξ_neg
    have hneg_eq : wellBalancedFourierTarget σ H t ξ =
        starRingEnd ℂ (wellBalancedFourierTarget σ H t (-ξ)) := by
      simpa only [neg_neg] using wellBalancedFourierTarget_neg σ H t hpos
    rw [hneg_eq, wellBalancedFourierTarget]
    split_ifs
    rw [← hcalc hpos]
    have hc_conj : starRingEnd ℂ c = c := by simp [c]
    rw [map_mul, map_sub, hc_conj, ← fbmPlusFourierLimit_neg t (H - 1 / 2) hpos,
      fbmPlusFourierLimit_neg (-t) (H - 1 / 2) hpos, Complex.conj_conj, neg_neg]
  · rw [wellBalancedFourierTarget]
    split_ifs with h
    · exact hcalc hξ_pos
    · exfalso; exact h hξ_pos

/-- Plancherel equivalence for the causal moving-average fBm kernels: for `0 < H₁, H₂ < 1`,
`∫ x, causalFbmKernel σ₁ H₁ t x * causalFbmKernel σ₂ H₂ s x` equals the harmonizable
cross-spectral integral over `(0, ∞)`. -/
theorem integral_causalFbmKernel_mul_eq_harmonic {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (σ₁ σ₂ t s : ℝ) :
    (∫ x : ℝ, causalFbmKernel σ₁ H₁ t x * causalFbmKernel σ₂ H₂ s x) =
      (1 / Real.pi) * (∫ y in Set.Ioi (0 : ℝ),
        ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
          Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
        (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
          (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
          y ^ (-(H₁ + H₂ + 1)))) := by
  have hplanch := integral_real_mul_eq_two_mul_re_Ioi_of_ae_fourier
    (memLp_causalFbmKernel hH₁0 hH₁1 σ₁ t) (memLp_causalFbmKernel hH₂0 hH₂1 σ₂ s)
    (ae_fourier_toLp_causalFbmKernel hH₁0 hH₁1 σ₁ t)
    (ae_fourier_toLp_causalFbmKernel hH₂0 hH₂1 σ₂ s)
    (fun ξ hξ ↦ causalFourierTarget_neg σ₁ H₁ t hξ)
    (fun ξ hξ ↦ causalFourierTarget_neg σ₂ H₂ s hξ)
  rw [hplanch]
  set A₁ : ℝ := σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁))
  set A₂ : ℝ := σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))
  have hA₁ : (σ₁ : ℂ) * (Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) : ℂ) =
      (A₁ : ℂ) := by simp [A₁]
  have hA₂ : (σ₂ : ℂ) * (Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℂ) =
      (A₂ : ℂ) := by simp [A₂]
  have hcongr :
      ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ (causalFourierTarget σ₁ H₁ t ξ) *
        causalFourierTarget σ₂ H₂ s ξ).re =
      ∫ ξ in Ioi (0 : ℝ),
        ((Complex.exp (Complex.I * t * ↑(2 * Real.pi * ξ)) - 1) *
          (Complex.exp (-Complex.I * s * ↑(2 * Real.pi * ξ)) - 1) *
          Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
        (A₁ * A₂ * (2 * Real.pi * ξ) ^ (-(H₁ + H₂ + 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    set y : ℝ := 2 * Real.pi * ξ
    have hy : 0 < y := by positivity
    rw [causalFourierTarget_of_pos hH₁0 hH₁1 σ₁ t hξ,
      causalFourierTarget_of_pos hH₂0 hH₂1 σ₂ s hξ]
    have hyc : (2 * Real.pi * (ξ : ℂ)) = (y : ℂ) := by push_cast [y]; ring
    have hyr : 2 * Real.pi * ξ = y := rfl
    rw [hyc, hyr, hA₁, hA₂]
    have hconj₁ :
        starRingEnd ℂ ((A₁ : ℂ) * (Complex.exp (-Complex.I * t * y) - 1) *
          (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ))) =
        (A₁ : ℂ) * (Complex.exp (Complex.I * t * y) - 1) *
          (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ)) := by
      simp only [map_mul, map_sub, map_one, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I]
      congr 1; congr 1; congr 1; congr 1; ring
    have hy_rpow : y ^ (-(H₁ + 1 / 2)) * y ^ (-(H₂ + 1 / 2)) = y ^ (-(H₁ + H₂ + 1)) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    have hexp_phase :
        Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 2 * (H₂ + 1 / 2) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hprod :
        starRingEnd ℂ ((A₁ : ℂ) * (Complex.exp (-Complex.I * t * y) - 1) *
            (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ))) *
          ((A₂ : ℂ) * (Complex.exp (-Complex.I * s * y) - 1) *
            (((y ^ (-(H₂ + 1 / 2)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi / 2 * (H₂ + 1 / 2) : ℝ) : ℂ))) =
        ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
          Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))) *
          ((A₁ * A₂ * y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
      rw [hconj₁]
      calc (A₁ : ℂ) * (Complex.exp (Complex.I * t * y) - 1) *
            (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ)) *
            ((A₂ : ℂ) * (Complex.exp (-Complex.I * s * y) - 1) *
              (((y ^ (-(H₂ + 1 / 2)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi / 2 * (H₂ + 1 / 2) : ℝ) : ℂ)))
          = ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
              (Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ + 1 / 2) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Real.pi / 2 * (H₂ + 1 / 2) : ℝ) : ℂ)))) *
              (((A₁ * A₂ * (y ^ (-(H₁ + 1 / 2)) * y ^ (-(H₂ + 1 / 2))) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
              Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))) *
              ((A₁ * A₂ * y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
            rw [hexp_phase, hy_rpow]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hcongr]
  exact two_mul_integral_Ioi_mul_two_pi (fun y : ℝ ↦
    ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
      Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
    (A₁ * A₂ * y ^ (-(H₁ + H₂ + 1))))

/-- Plancherel equivalence for the well-balanced moving-average fBm kernels: for `0 < H₁, H₂ < 1`,
`∫ x, wellBalancedFbmKernel σ₁ H₁ t x * wellBalancedFbmKernel σ₂ H₂ s x` equals the harmonizable
cross-spectral integral over `(0, ∞)`. -/
theorem integral_wellBalancedFbmKernel_mul_eq_harmonic {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (σ₁ σ₂ t s : ℝ) :
    (∫ x : ℝ, wellBalancedFbmKernel σ₁ H₁ t x * wellBalancedFbmKernel σ₂ H₂ s x) =
      (1 / Real.pi) * (∫ y in Set.Ioi (0 : ℝ),
        ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re *
        (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
          (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
          y ^ (-(H₁ + H₂ + 1)))) := by
  have hplanch := integral_real_mul_eq_two_mul_re_Ioi_of_ae_fourier
    (memLp_wellBalancedFbmKernel hH₁0 hH₁1 σ₁ t) (memLp_wellBalancedFbmKernel hH₂0 hH₂1 σ₂ s)
    (ae_fourier_toLp_wellBalancedFbmKernel hH₁0 hH₁1 σ₁ t)
    (ae_fourier_toLp_wellBalancedFbmKernel hH₂0 hH₂1 σ₂ s)
    (fun ξ hξ ↦ wellBalancedFourierTarget_neg σ₁ H₁ t hξ)
    (fun ξ hξ ↦ wellBalancedFourierTarget_neg σ₂ H₂ s hξ)
  rw [hplanch]
  set A₁ : ℝ := σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁))
  set A₂ : ℝ := σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))
  have hA₁ : (σ₁ : ℂ) * (Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) : ℂ) =
      (A₁ : ℂ) := by simp [A₁]
  have hA₂ : (σ₂ : ℂ) * (Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℂ) =
      (A₂ : ℂ) := by simp [A₂]
  have hcongr :
      ∫ ξ in Ioi (0 : ℝ), (starRingEnd ℂ (wellBalancedFourierTarget σ₁ H₁ t ξ) *
        wellBalancedFourierTarget σ₂ H₂ s ξ).re =
      ∫ ξ in Ioi (0 : ℝ),
        ((Complex.exp (Complex.I * t * ↑(2 * Real.pi * ξ)) - 1) *
          (Complex.exp (-Complex.I * s * ↑(2 * Real.pi * ξ)) - 1)).re *
        (A₁ * A₂ * (2 * Real.pi * ξ) ^ (-(H₁ + H₂ + 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    set y : ℝ := 2 * Real.pi * ξ
    have hy : 0 < y := by positivity
    rw [wellBalancedFourierTarget, wellBalancedFourierTarget]
    split_ifs
    have hyc : (2 * Real.pi * (ξ : ℂ)) = (y : ℂ) := by push_cast [y]; ring
    have hyr : 2 * Real.pi * ξ = y := rfl
    rw [hyc, hyr, hA₁, hA₂]
    have hconj₁ :
        starRingEnd ℂ (Complex.I * (A₁ : ℂ) * (Complex.exp (-Complex.I * t * y) - 1) *
          (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ))) =
        (-Complex.I) * (A₁ : ℂ) * (Complex.exp (Complex.I * t * y) - 1) *
          (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) := by
      simp only [map_mul, map_sub, map_one, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I]
      congr 1; congr 1; congr 1; congr 1; ring
    have hy_rpow : y ^ (-(H₁ + 1 / 2)) * y ^ (-(H₂ + 1 / 2)) = y ^ (-(H₁ + H₂ + 1)) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    have hprod :
        starRingEnd ℂ (Complex.I * (A₁ : ℂ) * (Complex.exp (-Complex.I * t * y) - 1) *
            (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ))) *
          (Complex.I * (A₂ : ℂ) * (Complex.exp (-Complex.I * s * y) - 1) *
            (((y ^ (-(H₂ + 1 / 2)) : ℝ) : ℂ))) =
        ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)) *
          ((A₁ * A₂ * y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
      rw [hconj₁]
      calc (-Complex.I) * (A₁ : ℂ) * (Complex.exp (Complex.I * t * y) - 1) *
            (((y ^ (-(H₁ + 1 / 2)) : ℝ) : ℂ)) *
            (Complex.I * (A₂ : ℂ) * (Complex.exp (-Complex.I * s * y) - 1) *
              (((y ^ (-(H₂ + 1 / 2)) : ℝ) : ℂ)))
          = ((-Complex.I * Complex.I) *
              ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1))) *
              (((A₁ * A₂ * (y ^ (-(H₁ + 1 / 2)) * y ^ (-(H₂ + 1 / 2))) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)) *
              ((A₁ * A₂ * y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
            rw [hy_rpow]; simp
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hcongr]
  exact two_mul_integral_Ioi_mul_two_pi (fun y : ℝ ↦
    ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re *
    (A₁ * A₂ * y ^ (-(H₁ + H₂ + 1))))

end ProbabilityTheory
