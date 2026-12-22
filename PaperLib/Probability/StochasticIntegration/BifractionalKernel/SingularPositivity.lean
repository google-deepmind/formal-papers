module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Positivity of the Pure Singular Fractional Quadratic Form

For `1 / 2 < α < 1`, this module establishes global `ℝ × ℝ` integrability and strict positive
definiteness of the singular Riesz-type quadratic form
$$\iint_{\mathbb{R}^2} G(u) G(v) |u - v|^{2 \alpha - 2}\,du\,dv$$
for every nontrivial `G ∈ L¹(ℝ) ∩ L²(ℝ)` (and compactly supported `G ∈ L²(ℝ)` with
`0 < ∫ u, G u`), via Euler's Gamma representation of `|u - v| ^ (2 * α - 2)` as a Gaussian
mixture and Plancherel's theorem.

## Main declarations

* `ProbabilityTheory.integrable_prod_mul_abs_sub_rpow`
* `ProbabilityTheory.integral_prod_mul_abs_sub_rpow_nonneg`
* `ProbabilityTheory.integral_prod_mul_abs_sub_rpow_pos`
* `ProbabilityTheory.integral_prod_mul_abs_sub_rpow_pos_of_hasCompactSupport`

## References

* F. Russo and C. A. Tudor, *On bifractional Brownian motion*, Stochastic Process. Appl. **116**
  (2006), no. 5, 830–856.
* B. L. S. Prakasa Rao, *Nonparametric estimation of linear multiplier for processes driven by a
  bifractional Brownian motion*, arXiv:2406.07889 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped FourierTransform

namespace ProbabilityTheory

section SingularPositivity

private lemma intervalIntegrable_abs_sub_rpow' {r : ℝ} (hr : -1 < r) (u a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ r) volume a b := by
  have hi1 : IntervalIntegrable (fun v : ℝ ↦ (u - v) ^ r) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow' hr (a := u - a) (b := u - b)).comp_sub_left u
  have hi2 : IntervalIntegrable (fun v : ℝ ↦ (v - u) ^ r) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow' hr (a := a - u) (b := b - u)).comp_sub_right u
  have hm : Measurable (fun v : ℝ ↦ |u - v| ^ r) := by fun_prop
  have hi_sum : IntervalIntegrable (fun v : ℝ ↦ ‖(u - v) ^ r‖ + ‖(v - u) ^ r‖) volume a b :=
    hi1.norm.add hi2.norm
  refine hi_sum.mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hvu) _)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [abs_of_neg (sub_neg.mpr huv), neg_sub,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr huv).le _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Global `ℝ × ℝ` integrability of `G u * G v * |u - v| ^ (2 * α - 2)` for `1 / 2 < α < 1` and
`G ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integrable_prod_mul_abs_sub_rpow {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) {G : ℝ → ℝ}
    (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2)) volume := by
  set γ : ℝ := 2 * α - 2
  have hγ_gt : -1 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 0 := by dsimp [γ]; linarith
  let k : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun x ↦ |x| ^ γ
  have hk_int : Integrable k volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (intervalIntegrable_abs_sub_rpow' hγ_gt 0 (-1) 1)
    have hicc : IntegrableOn (fun v : ℝ ↦ |0 - v| ^ γ) (Icc (-1) 1) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).2 hi
    exact hicc.congr_fun (fun x _ ↦ by simp) measurableSet_Icc
  have hG_sq : Integrable (fun u : ℝ ↦ G u ^ 2) volume :=
    (memLp_two_iff_integrable_sq hG2.aestronglyMeasurable).1 hG2
  have hkG2 : Integrable (fun p : ℝ × ℝ ↦ k (p.1 - p.2) * G p.2 ^ 2) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hconv := hG_sq.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk_int
    have hconv' : Integrable (fun p : ℝ × ℝ ↦ G p.2 ^ 2 * k (p.1 - p.2)) (volume.prod volume) :=
      hconv.congr (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ rfl)
    exact hconv'.congr (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ mul_comm _ _)
  have hkG1 : Integrable (fun p : ℝ × ℝ ↦ G p.1 ^ 2 * k (p.1 - p.2)) volume := by
    have hsw : Integrable (fun p : ℝ × ℝ ↦ k (p.2 - p.1) * G p.1 ^ 2) volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact hkG2.swap
    refine hsw.congr (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    have heven : k (v - u) = k (u - v) := by
      dsimp only [k]
      have hmem : (v - u ∈ Icc (-1 : ℝ) 1) ↔ (u - v ∈ Icc (-1 : ℝ) 1) := by
        simp only [mem_Icc, neg_le_sub_iff_le_add, tsub_le_iff_right]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : u - v ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, abs_sub_comm]
      · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
    change k (v - u) * G u ^ 2 = G u ^ 2 * k (u - v)
    rw [heven, mul_comm]
  have hmaj : Integrable (fun p : ℝ × ℝ ↦
      (G p.1 ^ 2 * k (p.1 - p.2) + k (p.1 - p.2) * G p.2 ^ 2) / 2 + |G p.1| * |G p.2|)
      volume := by
    refine ((hkG1.add hkG2).div_const 2).add ?_
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact hG1.norm.mul_prod hG1.norm
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.1 * G p.2 * |p.1 - p.2| ^ γ) volume := by
    have hGm : AEStronglyMeasurable G volume := hG1.aestronglyMeasurable
    have hp1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.1) volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact hGm.comp_fst
    have hp2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.2) volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact hGm.comp_snd
    exact (hp1.mul hp2).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ).aestronglyMeasurable
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hquad_nonneg : 0 ≤ (G u ^ 2 * k (u - v) + k (u - v) * G v ^ 2) / 2 := by
    have hk0 : 0 ≤ k (u - v) := Set.indicator_nonneg (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hk0) (mul_nonneg hk0 (sq_nonneg _)))
      (by norm_num)
  rcases eq_or_ne (u - v) 0 with huv0 | huv_ne
  · rw [huv0, abs_zero, Real.zero_rpow hγ_lt.ne, mul_zero]
    exact add_nonneg (by simpa [huv0] using hquad_nonneg)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rcases le_or_gt |u - v| 1 with hle1 | hgt1
    · have hmem : u - v ∈ Icc (-1 : ℝ) 1 := abs_le.mp hle1
      have hkeq : k (u - v) = |u - v| ^ γ := Set.indicator_of_mem hmem _
      have ham : |G u| * |G v| ≤ (G u ^ 2 + G v ^ 2) / 2 := by
        nlinarith [sq_nonneg (|G u| - |G v|), sq_abs (G u), sq_abs (G v)]
      calc |G u| * |G v| * |u - v| ^ γ
          ≤ ((G u ^ 2 + G v ^ 2) / 2) * |u - v| ^ γ :=
            mul_le_mul_of_nonneg_right ham (Real.rpow_nonneg (abs_nonneg _) _)
        _ = (G u ^ 2 * k (u - v) + k (u - v) * G v ^ 2) / 2 := by rw [hkeq]; ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · have hrpow_le : |u - v| ^ γ ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt1.le hγ_lt.le
      calc |G u| * |G v| * |u - v| ^ γ
          ≤ |G u| * |G v| * 1 := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = |G u| * |G v| := mul_one _
        _ ≤ _ := le_add_of_nonneg_left hquad_nonneg

private lemma integral_exp_neg_mul_sq_prod_eq {t : ℝ} (ht : 0 < t) {G : ℝ → ℝ}
    (hG1 : Integrable G volume) :
    ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) =
      Real.sqrt (Real.pi / t) *
        ∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) *
          ‖𝓕 (fun u : ℝ ↦ (G u : ℂ)) ξ‖ ^ 2 := by
  let Gc : ℝ → ℂ := fun u ↦ (G u : ℂ)
  have hGc_int : Integrable Gc volume := hG1.ofReal
  have hb : 0 < ((Real.pi / t : ℝ) : ℂ).re := by
    simpa using div_pos Real.pi_pos ht
  have hgauss (u v : ℝ) :
      ∫ ξ : ℝ, Complex.exp (-(2 * Real.pi * (u - v) * ξ) * Complex.I) *
          Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2) =
        ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
          ((Real.exp (-t * (u - v) ^ 2) : ℝ) : ℂ) := by
    have hfg := congrFun (fourier_gaussian_pi hb) (u - v)
    rw [fourier_real_eq_integral_exp_smul] at hfg
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub] at hfg ⊢
    convert hfg using 1
    · congr 1; ext ξ; ring_nf
    · have hsqrt : (1 : ℂ) / ((Real.pi / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) := by
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        have hr_pos : 0 < Real.pi / t := div_pos Real.pi_pos ht
        have hsq_inv : (Real.sqrt (Real.pi / t))⁻¹ = Real.sqrt (t / Real.pi) := by
          rw [← Real.sqrt_inv, inv_div]
        rw [hhalf, ← Complex.ofReal_cpow hr_pos.le, ← Real.sqrt_eq_rpow,
          one_div, ← Complex.ofReal_inv, hsq_inv]
      have hexp : (-Real.pi : ℂ) / ((Real.pi / t : ℝ) : ℂ) * ((u : ℂ) - v) ^ 2 =
          ((-t * (u - v) ^ 2 : ℝ) : ℂ) := by
        push_cast
        field_simp [Real.pi_ne_zero, ht.ne']
      rw [← hsqrt, Complex.ofReal_exp, ← hexp]
  have htriple_int : Integrable (Function.uncurry fun (ξ : ℝ) (p : ℝ × ℝ) ↦
      (Gc p.1 * Gc p.2 *
        Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
      Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2))
      (volume.prod volume) := by
    have hG2_int : Integrable (fun p : ℝ × ℝ ↦ ‖Gc p.1‖ * ‖Gc p.2‖) volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact hGc_int.norm.mul_prod hGc_int.norm
    have hexp_int : Integrable (fun ξ : ℝ ↦ Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos) ht)
    have hmaj : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (-(Real.pi ^ 2 / t) * q.1 ^ 2) * (‖Gc q.2.1‖ * ‖Gc q.2.2‖))
        (volume.prod volume) := hexp_int.mul_prod hG2_int
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (ξ : ℝ) (p : ℝ × ℝ) ↦
        (Gc p.1 * Gc p.2 *
          Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
        Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) (volume.prod volume) := by
      have hGcm : AEStronglyMeasurable Gc volume := hGc_int.aestronglyMeasurable
      have hp1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ Gc q.2.1) (volume.prod volume) :=
        ((Measure.volume_eq_prod ℝ ℝ ▸ hGcm.comp_fst) :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Gc p.1) volume).comp_snd
      have hp2 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ Gc q.2.2) (volume.prod volume) :=
        ((Measure.volume_eq_prod ℝ ℝ ▸ hGcm.comp_snd) :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Gc p.2) volume).comp_snd
      exact ((hp1.mul hp2).mul (by fun_prop)).mul (by fun_prop)
    refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun ⟨ξ, u, v⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_mul]
    have hI : ‖Complex.exp (-(2 * ↑Real.pi * (↑u - ↑v) * ↑ξ) * Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (u - v) * ξ))
    have hre : (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * (ξ : ℂ) ^ 2).re =
        -(Real.pi ^ 2 / t) * ξ ^ 2 := by
      norm_cast; ring
    rw [hI, mul_one, Complex.norm_exp, hre]
    change ‖Gc u‖ * ‖Gc v‖ * Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) ≤
      Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * (‖Gc u‖ * ‖Gc v‖)
    exact (mul_comm _ _).le
  have hswap := integral_integral_swap htriple_int
  have hLHS : (∫ p : ℝ × ℝ, ∫ ξ : ℝ,
      (Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
      Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) =
      ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
        ((∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) : ℝ) : ℂ) := by
    have hinner : ∀ p : ℝ × ℝ,
        (∫ ξ : ℝ,
          (Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
          Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) =
        ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
          ((G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) : ℝ) : ℂ) := by
      intro ⟨u, v⟩
      calc (∫ ξ : ℝ,
              Gc u * Gc v * Complex.exp (-(2 * Real.pi * (u - v) * ξ) * Complex.I) *
                Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2))
          = (∫ ξ : ℝ,
              (Gc u * Gc v) * (Complex.exp (-(2 * Real.pi * (u - v) * ξ) * Complex.I) *
                Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2))) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
              ring
        _ = (Gc u * Gc v) * (∫ ξ : ℝ,
              Complex.exp (-(2 * Real.pi * (u - v) * ξ) * Complex.I) *
                Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) :=
              integral_const_mul _ _
        _ = ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
              ((G u * G v * Real.exp (-t * (u - v) ^ 2) : ℝ) : ℂ) := by
              rw [hgauss u v]
              dsimp only [Gc]
              push_cast
              ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_complex_ofReal]
  have hRHS : (∫ ξ : ℝ, ∫ p : ℝ × ℝ,
      (Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
      Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) =
      ∫ ξ : ℝ, ((Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hmul_out :
        (∫ p : ℝ × ℝ,
          Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I) *
            Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) =
        (∫ p : ℝ × ℝ,
          Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) *
          Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2) :=
      integral_mul_const _ _
    change (∫ p : ℝ × ℝ,
          Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I) *
            Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * ξ ^ 2)) = _
    rw [hmul_out]
    have hsplit : (∫ p : ℝ × ℝ,
        Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) =
        (∫ u : ℝ, Complex.exp (-(2 * Real.pi * u * ξ) * Complex.I) * Gc u) *
        (∫ v : ℝ, star (Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v)) := by
      have hsub (u v : ℝ) :
          Gc u * Gc v * Complex.exp (-(2 * Real.pi * (u - v) * ξ) * Complex.I) =
          (Complex.exp (-(2 * Real.pi * u * ξ) * Complex.I) * Gc u) *
          star (Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v) := by
        simp only [Gc, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (-(2 * Real.pi * v * ξ : ℂ) * Complex.I) =
            (2 * Real.pi * v * ξ : ℂ) * Complex.I := by
          simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
            show starRingEnd ℂ (2 : ℂ) = 2 from map_ofNat _ 2, neg_mul, mul_neg, neg_neg]
        rw [hconj]
        calc (G u : ℂ) * (G v : ℂ) *
              Complex.exp (-(2 * Real.pi * (u - v) * ξ : ℂ) * Complex.I)
            = (Complex.exp (-(2 * Real.pi * u * ξ : ℂ) * Complex.I) *
                Complex.exp ((2 * Real.pi * v * ξ : ℂ) * Complex.I)) *
                ((G u : ℂ) * (G v : ℂ)) := by
              rw [← Complex.exp_add]
              have hexp_arg : -(2 * Real.pi * ((u : ℂ) - v) * ξ) * Complex.I =
                  -(2 * Real.pi * u * ξ : ℂ) * Complex.I +
                    (2 * Real.pi * v * ξ : ℂ) * Complex.I := by
                ring
              rw [hexp_arg]; ring
          _ = (Complex.exp (-(2 * Real.pi * u * ξ : ℂ) * Complex.I) * (G u : ℂ)) *
                (Complex.exp ((2 * Real.pi * v * ξ : ℂ) * Complex.I) * (G v : ℂ)) := by ring
      have hsub' : (fun p : ℝ × ℝ ↦
            Gc p.1 * Gc p.2 * Complex.exp (-(2 * Real.pi * (p.1 - p.2) * ξ) * Complex.I)) =
          fun p : ℝ × ℝ ↦
            (Complex.exp (-(2 * Real.pi * p.1 * ξ) * Complex.I) * Gc p.1) *
              star (Complex.exp (-(2 * Real.pi * p.2 * ξ) * Complex.I) * Gc p.2) := by
        funext p
        exact hsub p.1 p.2
      rw [hsub', Measure.volume_eq_prod ℝ ℝ]
      exact integral_prod_mul (μ := volume) (ν := volume)
        (fun u : ℝ ↦ Complex.exp (-(2 * Real.pi * u * ξ) * Complex.I) * Gc u)
        (fun v : ℝ ↦ star (Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v))
    have hnorm2 :
        (∫ u : ℝ, Complex.exp (-(2 * Real.pi * u * ξ) * Complex.I) * Gc u) *
        (∫ v : ℝ, star (Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v)) =
        ((‖𝓕 Gc ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hfour : (∫ u : ℝ, Complex.exp (-(2 * Real.pi * u * ξ) * Complex.I) * Gc u) =
          𝓕 Gc ξ := by
        rw [fourier_real_eq_integral_exp_smul]
        congr 1; ext u
        simp [smul_eq_mul, mul_assoc]
      have hstar_eq :
          (∫ v : ℝ, star (Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v)) =
          starRingEnd ℂ (∫ v : ℝ, Complex.exp (-(2 * Real.pi * v * ξ) * Complex.I) * Gc v) := by
        simp_rw [RCLike.star_def]
        exact integral_conj
      rw [hstar_eq, hfour, Complex.mul_conj']
      norm_cast
    rw [hsplit, hnorm2]
    have hexp_eq : Complex.exp (-Real.pi * ((Real.pi / t : ℝ) : ℂ) * (ξ : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hexp_eq, ← Complex.ofReal_mul]
    congr 1; ring
  have hmain : ((Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
      ((∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) : ℝ) : ℂ) =
      ((∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hLHS, ← hswap, hRHS, integral_complex_ofReal]
  have hreal := congrArg Complex.re hmain
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hreal
  have hsq_pos : 0 < Real.sqrt (t / Real.pi) := Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)
  calc ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)
      = (Real.sqrt (t / Real.pi))⁻¹ *
          ∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2 := by
        rw [← hreal, inv_mul_cancel_left₀ hsq_pos.ne']
    _ = Real.sqrt (Real.pi / t) *
          ∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2 := by
        rw [← Real.sqrt_inv, inv_div]

private lemma gamma_mul_integral_prod_mul_abs_sub_rpow_eq {α : ℝ} (hα1 : 1 / 2 < α)
    (hα2 : α < 1) {G : ℝ → ℝ} (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α) *
        ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)) (Ioi 0) ∧
      Real.Gamma (1 - α) *
          ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2) =
        ∫ t in Ioi (0 : ℝ), t ^ (-α) *
          ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) := by
  set β : ℝ := 1 - α
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ_sub : β - 1 = -α := by dsimp [β]; ring
  have hgamma_x {x : ℝ} (hx : x ≠ 0) :
      ∫ t in Ioi (0 : ℝ), t ^ (-α) * Real.exp (-t * x ^ 2) =
        Real.Gamma β * |x| ^ (2 * α - 2) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ (sq_pos_of_ne_zero hx)
    have hpow : (1 / x ^ 2) ^ β = |x| ^ (2 * α - 2) := by
      rw [one_div, ← sq_abs x, Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _),
        ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp [β]; ring
    rw [hpow] at h
    convert h using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [hβ_sub, mul_comm (x ^ 2) t]
      ring_nf
    · ring
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ae_ne_prod_volume volume volume
  have hjoint_meas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) ↦
      t ^ (-α) * (G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hGm : AEStronglyMeasurable G volume := hG1.aestronglyMeasurable
    have hp1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.1)
        ((volume.restrict (Ioi 0)).prod volume) :=
      ((Measure.volume_eq_prod ℝ ℝ ▸ hGm.comp_fst) :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.1) volume).comp_snd
    have hp2 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.2)
        ((volume.restrict (Ioi 0)).prod volume) :=
      ((Measure.volume_eq_prod ℝ ℝ ▸ hGm.comp_snd) :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G p.2) volume).comp_snd
    exact (measurable_fst.pow_const (-α)).aestronglyMeasurable.mul
      ((hp1.mul hp2).mul (by fun_prop))
  have hjoint : Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) ↦
      t ^ (-α) * (G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have habs_int := integrable_prod_mul_abs_sub_rpow hα1 hα2 hG1.abs hG2.abs
    have hlt : (∫⁻ p : ℝ × ℝ, ‖Real.Gamma β * (|G p.1| * |G p.2| * |p.1 - p.2| ^ (2 * α - 2))‖ₑ) <
        ⊤ := (habs_int.const_mul (Real.Gamma β)).hasFiniteIntegral
    have hl_eq :
        (∫⁻ q : ℝ × (ℝ × ℝ),
          ‖q.1 ^ (-α) * (G q.2.1 * G q.2.2 * Real.exp (-q.1 * (q.2.1 - q.2.2) ^ 2))‖ₑ
            ∂((volume.restrict (Ioi 0)).prod volume)) =
        ∫⁻ p : ℝ × ℝ, ‖Real.Gamma β * (|G p.1| * |G p.2| * |p.1 - p.2| ^ (2 * α - 2))‖ₑ := by
      have hg_aem : AEMeasurable (fun q : ℝ × (ℝ × ℝ) ↦
          ‖q.1 ^ (-α) * (G q.2.1 * G q.2.2 * Real.exp (-q.1 * (q.2.1 - q.2.2) ^ 2))‖ₑ)
          ((volume.restrict (Ioi 0)).prod volume) := hjoint_meas.eNorm
      rw [lintegral_prod_symm _ hg_aem]
      refine lintegral_congr_ae ?_
      filter_upwards [hdiag] with ⟨u, v⟩ huv
      have hpos_t : ∀ t ∈ Ioi (0 : ℝ),
          ‖t ^ (-α) * (G u * G v * Real.exp (-t * (u - v) ^ 2))‖ₑ =
            ENNReal.ofReal (|G u| * |G v|) *
              ENNReal.ofReal (t ^ (-α) * Real.exp (-t * (u - v) ^ 2)) := by
        intro t ht
        have ht0 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg ht0, abs_of_nonneg (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hpos_t, lintegral_const_mul _ (by fun_prop)]
      have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-t * (u - v) ^ 2)) (Ioi 0) :=
        Integrable.of_integral_ne_zero (by
          rw [hgamma_x (sub_ne_zero.mpr huv)]
          exact mul_ne_zero (Real.Gamma_pos_of_pos hβ).ne'
            (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv)) _).ne')
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_restrict_of_forall_mem
          measurableSet_Ioi fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
            (Real.exp_pos _).le),
        hgamma_x (sub_ne_zero.mpr huv),
        ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hβ).le
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.rpow_nonneg (abs_nonneg _) _)))]
      congr 1; dsimp only; ring
    refine ⟨hjoint_meas, ?_⟩
    change (∫⁻ q : ℝ × (ℝ × ℝ), ‖q.1 ^ (-α) *
        (G q.2.1 * G q.2.2 * Real.exp (-q.1 * (q.2.1 - q.2.2) ^ 2))‖ₑ
        ∂((volume.restrict (Ioi 0)).prod volume)) < ⊤
    rw [hl_eq]
    exact hlt
  refine ⟨?_, ?_⟩
  · refine hjoint.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_const_mul (t ^ (-α)) _
  · calc Real.Gamma β * ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2)
        = ∫ p : ℝ × ℝ, Real.Gamma β * (G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2)) :=
          (integral_const_mul _ _).symm
      _ = ∫ p : ℝ × ℝ, ∫ t in Ioi (0 : ℝ),
            t ^ (-α) * (G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hdiag] with ⟨u, v⟩ huv
          have h_in : (∫ t in Ioi (0 : ℝ),
              t ^ (-α) * (G u * G v * Real.exp (-t * (u - v) ^ 2))) =
              (G u * G v) * ∫ t in Ioi (0 : ℝ), t ^ (-α) * Real.exp (-t * (u - v) ^ 2) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
          rw [h_in, hgamma_x (sub_ne_zero.mpr huv)]
          ring
      _ = ∫ t in Ioi (0 : ℝ), ∫ p : ℝ × ℝ,
            t ^ (-α) * (G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)) :=
          (integral_integral_swap hjoint).symm
      _ = ∫ t in Ioi (0 : ℝ), t ^ (-α) *
            ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          exact integral_const_mul (t ^ (-α)) _

/-- Positive semidefiniteness of the pure singular quadratic form `∫ G(u) G(v) |u - v| ^ (2α - 2)`
for `1 / 2 < α < 1` and `G ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integral_prod_mul_abs_sub_rpow_nonneg {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    {G : ℝ → ℝ} (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume) :
    0 ≤ ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2) := by
  have hβ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have heq := (gamma_mul_integral_prod_mul_abs_sub_rpow_eq hα1 hα2 hG1 hG2).2
  have hrhs : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-α) *
      ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    rw [integral_exp_neg_mul_sq_prod_eq ht hG1]
    refine mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (Real.sqrt_nonneg _) ?_)
    exact integral_nonneg fun ξ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [← heq] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs hβ

/-- Strict positivity of the pure singular quadratic form `∫ G(u) G(v) |u - v| ^ (2α - 2)` for
every nontrivial `G ∈ L¹(ℝ) ∩ L²(ℝ)` when `1 / 2 < α < 1`. -/
theorem integral_prod_mul_abs_sub_rpow_pos {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    {G : ℝ → ℝ} (hG1 : Integrable G volume) (hG2 : MemLp G 2 volume)
    (hG_ne : ¬ G =ᵐ[volume] 0) :
    0 < ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2) := by
  let Gc : ℝ → ℂ := fun u ↦ (G u : ℂ)
  have hGc_int : Integrable Gc volume := hG1.ofReal
  have hGc_lp2 : MemLp Gc 2 volume := hG2.ofReal
  have hGc_ne : ¬ Gc =ᵐ[volume] 0 := fun h ↦ hG_ne (h.mono fun u hu ↦ by simpa [Gc] using hu)
  have hnorm_ne : eLpNorm Gc 2 volume ≠ 0 := by
    intro h0
    exact hGc_ne ((eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).1 h0)
  have hfour_ne : eLpNorm (𝓕 Gc) 2 volume ≠ 0 := by
    rw [hGc_int.eLpNorm_fourier_two_eq hGc_lp2]
    exact hnorm_ne
  have hfour_nontriv : ∃ ξ₀ : ℝ, 𝓕 Gc ξ₀ ≠ 0 := by
    by_contra! h0
    have hfun : 𝓕 Gc = 0 := funext h0
    rw [hfun, eLpNorm_zero] at hfour_ne
    exact hfour_ne rfl
  obtain ⟨ξ₀, hξ₀⟩ := hfour_nontriv
  have hfour_cont : Continuous (𝓕 Gc) := hGc_int.continuous_fourier
  have hfour_bdd : ∃ C, ∀ ξ, ‖𝓕 Gc ξ‖ ≤ C := by
    refine ⟨∫ u, ‖Gc u‖, fun ξ ↦ ?_⟩
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  obtain ⟨C, hC⟩ := hfour_bdd
  have hβ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpos_t : ∀ t ∈ Ioi (0 : ℝ),
      0 < t ^ (-α) * ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) := by
    intro t ht
    rw [integral_exp_neg_mul_sq_prod_eq ht hG1]
    have hξ_int : Integrable (fun ξ : ℝ ↦ Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2)
        volume := by
      have hexp := (integrable_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos) ht)).mul_const
        (C ^ 2)
      refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2)
        (Real.exp_pos _).le
    have hξ_pos : 0 < ∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 / t) * ξ ^ 2) * ‖𝓕 Gc ξ‖ ^ 2 := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := ξ₀) (by fun_prop) hξ_int
        (fun ξ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
      exact mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ₀))
    exact mul_pos (Real.rpow_pos_of_pos ht _)
      (mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos ht)) hξ_pos)
  obtain ⟨hout_int, heq⟩ := gamma_mul_integral_prod_mul_abs_sub_rpow_eq hα1 hα2 hG1 hG2
  have hsupp : Function.support (fun t : ℝ ↦
      t ^ (-α) * ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2)) ∩ Ioi 0 =
      Ioi 0 := by
    rw [inter_eq_right]
    intro t ht
    exact (hpos_t t ht).ne'
  have hrhs_pos : 0 < ∫ t in Ioi (0 : ℝ),
      t ^ (-α) * ∫ p : ℝ × ℝ, G p.1 * G p.2 * Real.exp (-t * (p.1 - p.2) ^ 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hout_int]
    · rw [hsupp]
      simp
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos_t t ht).le
  rw [← heq] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hβ.le

/-- Strict positivity of the pure singular quadratic form for any compactly supported
`G ∈ L²(ℝ)` with `0 < ∫ u, G u` when `1 / 2 < α < 1`. -/
theorem integral_prod_mul_abs_sub_rpow_pos_of_hasCompactSupport {α : ℝ} (hα1 : 1 / 2 < α)
    (hα2 : α < 1) {G : ℝ → ℝ} (hG_supp : HasCompactSupport G) (hG2 : MemLp G 2 volume)
    (hG_int_pos : 0 < ∫ u, G u) :
    0 < ∫ p : ℝ × ℝ, G p.1 * G p.2 * |p.1 - p.2| ^ (2 * α - 2) := by
  have hG1 : Integrable G volume := by
    have hfin : IsFiniteMeasure (volume.restrict (tsupport G)) :=
      ⟨by simpa using hG_supp.measure_lt_top⟩
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport G)).mp
      ((hG2.restrict (tsupport G)).integrable one_le_two)
  have hG_ne : ¬ G =ᵐ[volume] 0 := by
    intro h0
    have hzero : ∫ u, G u = 0 := by simpa using integral_congr_ae h0
    rw [hzero] at hG_int_pos
    exact lt_irrefl 0 hG_int_pos
  exact integral_prod_mul_abs_sub_rpow_pos hα1 hα2 hG1 hG2 hG_ne

end SingularPositivity

end ProbabilityTheory
