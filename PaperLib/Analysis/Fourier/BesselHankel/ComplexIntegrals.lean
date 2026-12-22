module

public import PaperLib.Analysis.Fourier.KontorovichLebedev.GegenbauerSonine
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.Fourier.BesselHankel.Kernel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Complex-Parameter Gaussian and Exponential Hankel Integrals

Complex-order Poisson integral representation and locally uniform polynomial growth bounds for
`Complex.besselJ`, plus the complex-parameter Gaussian and exponential Hankel integrals on `(0, ∞)`
for `-1 < ν.re`, `0 < a.re`, and `0 < r`.

## Main declarations
* `Complex.intervalIntegrable_poissonBesselJ`, `Complex.besselJ_eq_poisson_integral`,
  `Complex.norm_besselJ_le_of_re_gt_neg_half`,
  `Complex.exists_norm_besselJ_le_of_isCompact_re_gt_neg_half`,
  `Complex.exists_norm_cpow_mul_besselJ_le_of_isCompact`, `Complex.exists_norm_cpow_mul_besselJ_le`.
* `Complex.integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul_sq`,
  `Complex.integral_cpow_mul_besselJ_mul_cexp_neg_mul_sq`.
* `Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul`,
  `Real.integral_rpow_mul_besselJ_mul_exp_neg_mul`,
  `Real.integrableOn_rpow_add_two_mul_besselJ_mul_exp_neg_mul`,
  `Real.integral_rpow_add_two_mul_besselJ_mul_exp_neg_mul`,
  `Complex.integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul`,
  `Complex.integral_cpow_mul_besselJ_mul_cexp_neg_mul`.
* `Real.integral_cos_mul_exp_neg_mul_sq_of_hankel`, `Real.integral_cos_mul_exp_neg_mul_of_hankel`,
  `Real.integral_mul_sin_mul_exp_neg_mul_of_hankel`,
  `Real.integral_mul_sq_sin_mul_exp_neg_mul_of_hankel`,
  `Complex.not_integrableOn_cpow_mul_besselJ_cexp_zero`,
  `Complex.not_integrableOn_cpow_mul_besselJ_neg_one_add_I_cexp_neg_sq`,
  `Complex.not_integrableOn_cpow_mul_besselJ_neg_one_add_I_cexp_neg`,
  `Complex.integral_cpow_mul_besselJ_mul_cexp_neg_mul_sq_neg_one_ne`.

## References

* Dionissios T. Hristopulos, *Non-Separable Covariance Kernels for Spatiotemporal Gaussian
  Processes Based on a Hybrid Spectral Method and the Harmonic Oscillator*, arXiv:2302.09580
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Nat Real Topology

namespace Complex

/-! ### 1. Complex Poisson Integral Representation and Polynomial Growth Bounds -/

private lemma integrableOn_one_sub_sq_cpow {ν : ℂ} (hν : -1 / 2 < ν.re) :
    IntegrableOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have hr : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν.re - 1 / 2)) (Ioo (-1) 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν.re + 1 / 2) (by linarith)
    rwa [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring] at h
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t : ContinuousAt (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
    exact (h1t.cpow continuousAt_const (Or.inl (by rwa [ofReal_re]))).continuousWithinAt
  refine hr.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_cpow_eq_rpow_re_of_pos (by nlinarith [ht.1, ht.2])]; simp

private lemma integral_pow_even_mul_one_sub_sq_cpow (j : ℕ) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) =
      Gamma ((j : ℂ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma ((j : ℂ) + ν + 1) := by
  have ha : 0 < ((j : ℂ) + 1 / 2).re := by
    simp only [add_re, natCast_re, div_ofNat_re, one_re]; positivity
  have hb : 0 < (ν + 1 / 2).re := by simp; linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun _ hu _ hv huv ↦ (sq_eq_sq₀ hu.1.le hv.1.le).mp huv)
    (fun u : ℝ ↦ (u : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - (u : ℂ)) ^ (ν + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        (((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) *
          (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) - 1 / 2) = (t : ℂ) ^ (2 * j) := by
      rw [ofReal_pow, TauCeti.ofReal_pow_cpow ht0.le 2 ((j : ℂ) - 1 / 2)]
      nth_rw 1 [← cpow_one (t : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne'),
        show (1 : ℂ) + (2 : ℕ) * ((j : ℂ) - 1 / 2) = ((2 * j : ℕ) : ℂ) by push_cast; ring,
        cpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_of_pos (mul_pos two_pos ht0), real_smul,
      ofReal_mul, ofReal_ofNat, show (j : ℂ) + 1 / 2 - 1 = (j : ℂ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, ofReal_sub, ofReal_one, ofReal_pow]
    rw [ofReal_pow] at hpow
    linear_combination 2 * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * hpow
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) *
        (1 - (u : ℂ)) ^ (ν + 1 / 2 - 1) = betaIntegral ((j : ℂ) + 1 / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      betaIntegral]
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)
  have hw : IntegrableOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1 : ℝ) 1) :=
    integrableOn_one_sub_sq_cpow hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 (hw.norm.mono'
      (((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ (2 * j)).aestronglyMeasurable).restrict.mul
        hw.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
    rw [neg_zero] at h
    refine h.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    dsimp [g]; rw [ofReal_neg, neg_sq, pow_mul, neg_pow_two, ← pow_mul]
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    show (j : ℂ) + 1 / 2 + (ν + 1 / 2) = (j : ℂ) + ν + 1 by ring]

/-- Interval integrability of the complex-order Poisson integrand on `[-1, 1]` for
`-1 / 2 < ν.re`. -/
theorem intervalIntegrable_poissonBesselJ {ν : ℂ} (hν : -1 / 2 < ν.re) (x : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (x * t))
      volume (-1) 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (integrableOn_one_sub_sq_cpow hν)).mul_continuousOn (by fun_prop)

/-- **Complex-order Poisson integral representation**: for `-1 / 2 < ν.re` and `0 < x`,
`J_ν(x) = (x / 2)^ν / (√π Γ(ν + 1/2)) ∫_{-1}^1 (1 - t^2)^{ν - 1/2} cos(x t) dt`. -/
theorem besselJ_eq_poisson_integral {ν : ℂ} {x : ℝ} (hν : -1 / 2 < ν.re) (hx : 0 < x) :
    besselJ ν x = ((x / 2 : ℝ) : ℂ) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (x * t) := by
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_cpow hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((-1 : ℂ) ^ j * ((x : ℂ) * t) ^ (2 * j) / ((2 * j).factorial : ℂ)) *
      ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (x ^ (2 * j) / ((2 * j).factorial : ℝ)) * (1 - t ^ 2) ^ (ν.re - 1 / 2)
  have hsum_x : Summable (fun j : ℕ ↦ x ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial x).comp_injective (mul_right_injective₀ two_ne_zero)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      ((-1 : ℂ) ^ j * ((x : ℂ) * t) ^ (2 * j) / ((2 * j).factorial : ℂ))).aestronglyMeasurable).mul
      hw_ioc.aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F j t‖ ≤ bound j t := by
    have hIoo_sub : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), t ∈ Ioo (-1 : ℝ) 1 := by
      rw [ae_restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hIoo_sub] with t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hxt : (x * |t|) ^ (2 * j) ≤ x ^ (2 * j) := by
      rw [mul_pow]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
    simp only [F, bound]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show ‖((x : ℂ) * (t : ℂ)) ^ (2 * j)‖ = (x * |t|) ^ (2 * j) by
        rw [norm_pow, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hx],
      Complex.norm_natCast, show ‖((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)‖ =
        (1 - t ^ 2) ^ (ν.re - 1 / 2) by rw [norm_cpow_eq_rpow_re_of_pos h1t]; simp]
    gcongr
  have hbound_int : Integrable (fun t ↦ ∑' j, bound j t) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have hw_r := (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν.re + 1 / 2) (by linarith))
      |>.congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring] at hw_r
    rw [show (fun t ↦ ∑' j, bound j t) =
      fun t ↦ (∑' j : ℕ, x ^ (2 * j) / ((2 * j).factorial : ℝ)) * (1 - t ^ 2) ^ (ν.re - 1 / 2) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_r.const_mul _
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun j ↦ F j t) (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (x * t)) :=
    Eventually.of_forall fun t ↦ by
      convert (Complex.hasSum_cos ((x : ℂ) * t)).mul_left (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))
        using 2 with j
      dsimp [F]; ring
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun t ↦ hsum_x.mul_right _) hbound_int hlim).mul_left
    (((x / 2 : ℝ) : ℂ) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  refine (hasSum_besselJ ν x).unique (hdom.congr_fun fun j ↦ ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    show F j = fun t : ℝ ↦ ((-1 : ℂ) ^ j * (x : ℂ) ^ (2 * j) / ((2 * j).factorial : ℂ)) *
      ((t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) from
      funext fun t ↦ by dsimp [F]; rw [mul_pow]; ring,
    intervalIntegral.integral_const_mul, integral_pow_even_mul_one_sub_sq_cpow j hν,
    show ((x : ℂ) / 2) ^ (2 * (j : ℂ) + ν) =
      ((x / 2 : ℝ) : ℂ) ^ ν * ((x : ℂ) ^ (2 * j) / (4 : ℂ) ^ j) by
      rw [show 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero), cpow_natCast,
        ofReal_div, ofReal_ofNat, div_pow, pow_mul (2 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num],
    show Gamma ((j : ℂ) + 1 / 2) = (((2 * j).factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((4 : ℂ) ^ j * (j.factorial : ℂ))) by
      have hC := congrArg (ofReal : ℝ → ℂ) (Real.Gamma_nat_add_half_eq_factorial j)
      rw [← Gamma_ofReal, ofReal_add, ofReal_natCast, ofReal_div, ofReal_one, ofReal_ofNat] at hC
      push_cast at hC; exact hC]
  set Gν := Gamma (ν + 1 / 2)
  set Gjν := Gamma ((j : ℂ) + ν + 1)
  have hGν : Gν ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGjν : Gjν ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith [j.cast_nonneg (α := ℝ)])
  field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne', hGν, hGjν,
    Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero,
    pow_ne_zero j (by norm_num : (4 : ℂ) ≠ 0)]

/-- Pointwise polynomial bound for `Complex.besselJ ν x` from Poisson's integral representation
when `-1 / 2 < ν.re` and `0 < x`. -/
theorem norm_besselJ_le_of_re_gt_neg_half {ν : ℂ} {x : ℝ} (hν : -1 / 2 < ν.re) (hx : 0 < x) :
    ‖besselJ ν x‖ ≤
      (2 : ℝ) ^ (-ν.re) * Real.Gamma (ν.re + 1 / 2) /
        (‖Gamma (ν + 1 / 2)‖ * Real.Gamma (ν.re + 1)) * x ^ ν.re := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν.re - 1 / 2)) volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν.re + 1 / 2) (by linarith)
    rwa [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring] at h
  have hint_le : ‖∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (x * t)‖ ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν.re - 1 / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_poissonBesselJ hν x).norm hw fun t ht ↦ ?_)
    have hcos : ‖cos ((x : ℂ) * (t : ℂ))‖ ≤ 1 := by
      rw [← ofReal_mul, ← ofReal_cos, norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hcpow_le : ‖((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)‖ ≤ (1 - t ^ 2) ^ (ν.re - 1 / 2) := by
      have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rcases hnonneg.eq_or_lt with h0 | hpos
      · rw [← h0, ofReal_zero]
        by_cases hν0 : ν - 1 / 2 = 0
        · have hre0 : ν.re - 1 / 2 = 0 := by have := congrArg re hν0; simpa using this
          rw [hν0, hre0]; simp
        · rw [zero_cpow hν0, norm_zero]; exact Real.rpow_nonneg le_rfl _
      · rw [norm_cpow_eq_rpow_re_of_pos hpos]; simp
    rw [norm_mul]
    exact (mul_le_mul hcpow_le hcos (norm_nonneg _)
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)).trans_eq (mul_one _)
  have hval : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν.re - 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (ν.re + 1 / 2) / Real.Gamma (ν.re + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    have h := TauCeti.integral_Ioo_one_sub_sq_rpow (a := ν.re + 1 / 2) (by linarith)
    rwa [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring, ProbabilityTheory.beta,
      Real.Gamma_one_half_eq, show 1 / 2 + (ν.re + 1 / 2) = ν.re + 1 by ring] at h
  have hpref_norm : ‖((x / 2 : ℝ) : ℂ) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2))‖ =
      (2 : ℝ) ^ (-ν.re) * x ^ ν.re / (Real.sqrt Real.pi * ‖Gamma (ν + 1 / 2)‖) := by
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos (half_pos hx), norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv x 2,
      Real.mul_rpow hx.le (by positivity), Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le, mul_comm (x ^ ν.re)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : ‖Gamma (ν + 1 / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hG' : Real.Gamma (ν.re + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [besselJ_eq_poisson_integral hν hx, norm_mul, hpref_norm]
  calc (2 : ℝ) ^ (-ν.re) * x ^ ν.re / (Real.sqrt Real.pi * ‖Gamma (ν + 1 / 2)‖) *
        ‖∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (x * t)‖
      ≤ (2 : ℝ) ^ (-ν.re) * x ^ ν.re / (Real.sqrt Real.pi * ‖Gamma (ν + 1 / 2)‖) *
          (Real.sqrt Real.pi * Real.Gamma (ν.re + 1 / 2) / Real.Gamma (ν.re + 1)) := by
        rw [← hval]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = _ := by field_simp [hpi, hG, hG']

/-- Uniform bound on compact subsets of `{ν : ℂ | -1 / 2 < ν.re}`:
`‖Complex.besselJ ν x‖ ≤ C * x ^ ν.re` for all `ν ∈ K` and `0 < x`. -/
theorem exists_norm_besselJ_le_of_isCompact_re_gt_neg_half {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ {ν : ℂ | -1 / 2 < ν.re}) :
    ∃ C > 0, ∀ ν ∈ K, ∀ x : ℝ, 0 < x → ‖besselJ ν x‖ ≤ C * x ^ ν.re := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  let bnd : ℂ → ℝ := fun ν ↦
    (2 : ℝ) ^ (-ν.re) * Real.Gamma (ν.re + 1 / 2) * ‖(Gamma (ν + 1 / 2))⁻¹‖ / Real.Gamma (ν.re + 1)
  have hbnd_cont : ContinuousOn bnd K := by
    have hpow : Continuous fun ν : ℂ ↦ (2 : ℝ) ^ (-ν.re) :=
      continuous_const.rpow continuous_re.neg fun _ ↦ Or.inl two_ne_zero
    refine ((hpow.continuousOn.mul ?_).mul ?_).div ?_ ?_
    · intro ν hν
      exact (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [show -1 / 2 < ν.re from hK_sub hν,
          show ν.re + 1 / 2 = -m from hm, Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (continuous_re.add continuous_const).continuousAt |>.continuousWithinAt
    · exact ((differentiable_one_div_Gamma.continuous.comp
        (continuous_id.add continuous_const)).norm).continuousOn
    · intro ν hν
      exact (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [show -1 / 2 < ν.re from hK_sub hν,
          show ν.re + 1 = -m from hm, Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (continuous_re.add continuous_const).continuousAt |>.continuousWithinAt
    · intro ν hν
      exact (Real.Gamma_pos_of_pos (by linarith [show -1 / 2 < ν.re from hK_sub hν])).ne'
  obtain ⟨ν₀, _, hmax⟩ := hK.exists_isMaxOn hKne hbnd_cont
  refine ⟨max (bnd ν₀) 1, lt_max_of_lt_right zero_lt_one, fun ν hν x hx ↦ ?_⟩
  have hbnd_eq : bnd ν = (2 : ℝ) ^ (-ν.re) * Real.Gamma (ν.re + 1 / 2) /
      (‖Gamma (ν + 1 / 2)‖ * Real.Gamma (ν.re + 1)) := by
    dsimp [bnd]; rw [norm_inv]; field_simp
  calc ‖besselJ ν x‖ ≤ bnd ν * x ^ ν.re :=
        hbnd_eq ▸ norm_besselJ_le_of_re_gt_neg_half (hK_sub hν) hx
    _ ≤ max (bnd ν₀) 1 * x ^ ν.re :=
        mul_le_mul_of_nonneg_right ((hmax hν).trans (le_max_left _ _)) (Real.rpow_nonneg hx.le _)

/-- Locally uniform polynomial bound on `{ν : ℂ | -1 < ν.re}` via the contiguous recurrence
`Complex.two_mul_self_mul_besselJ`: for compact `K ⊆ {ν | -1 < ν.re}` and `0 < r`,
`‖(k : ℂ)^(ν+1) * besselJ ν (r * k)‖ ≤ C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3))`. -/
theorem exists_norm_cpow_mul_besselJ_le_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ {ν : ℂ | -1 < ν.re}) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ ν ∈ K, ∀ k : ℝ, 0 < k →
      ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖ ≤
        C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_norm_besselJ_le_of_isCompact_re_gt_neg_half
    (hK.image (continuous_id.add continuous_const)) (by
      rintro _ ⟨ν, hν, rfl⟩; change -1 / 2 < (ν + 1).re
      simp; linarith [show -1 < ν.re from hK_sub hν])
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_norm_besselJ_le_of_isCompact_re_gt_neg_half
    (hK.image (continuous_id.add continuous_const)) (by
      rintro _ ⟨ν, hν, rfl⟩; change -1 / 2 < (ν + 2).re
      simp; linarith [show -1 < ν.re from hK_sub hν])
  obtain ⟨ν_a, _, hmax_a⟩ := hK.exists_isMaxOn hKne
    ((continuous_const.mul (continuous_id.add continuous_const).norm).mul
      (continuous_const.rpow continuous_re fun _ ↦ Or.inl hr.ne')).continuousOn
  obtain ⟨ν_b, _, hmax_b⟩ := hK.exists_isMaxOn hKne
    (continuous_const.rpow (continuous_re.add continuous_const) fun _ ↦ Or.inl hr.ne').continuousOn
  let C : ℝ := max (max (C₁ * (2 * ‖ν_a + 1‖ * r ^ ν_a.re)) 1) (max (C₂ * r ^ (ν_b.re + 2)) 1)
  refine ⟨C, lt_max_of_lt_left (lt_max_of_lt_right zero_lt_one), fun ν hν k hk ↦ ?_⟩
  have hrk : 0 < r * k := mul_pos hr hk
  set z : ℂ := ((r * k : ℝ) : ℂ)
  have hz : z ≠ 0 := ofReal_ne_zero.mpr hrk.ne'
  have hrec := two_mul_self_mul_besselJ (ν + 1) z
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  have hJ : besselJ ν z = 2 * (ν + 1) / z * besselJ (ν + 1) z - besselJ (ν + 2) z := by
    field_simp [hz]; linear_combination -hrec
  have hJ1 := hbd1 (ν + 1) (mem_image_of_mem _ hν) (r * k) hrk
  have hJ2 := hbd2 (ν + 2) (mem_image_of_mem _ hν) (r * k) hrk
  rw [add_re, one_re] at hJ1; rw [add_re, re_ofNat] at hJ2
  have hJ_norm : ‖besselJ ν z‖ ≤
      C₁ * (2 * ‖ν + 1‖ * r ^ ν.re) * k ^ ν.re + C₂ * r ^ (ν.re + 2) * k ^ (ν.re + 2) := by
    have hnorm_div : ‖2 * (ν + 1) / z‖ = 2 * ‖ν + 1‖ / (r * k) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hrk]
    have h1_simp : 2 * ‖ν + 1‖ / (r * k) * (C₁ * (r * k) ^ (ν.re + 1)) =
        C₁ * (2 * ‖ν + 1‖ * r ^ ν.re) * k ^ ν.re := by
      rw [Real.mul_rpow hr.le hk.le, Real.rpow_add_one hr.ne', Real.rpow_add_one hk.ne']
      field_simp [hr.ne', hk.ne']
    have h2_simp : C₂ * (r * k) ^ (ν.re + 2) = C₂ * r ^ (ν.re + 2) * k ^ (ν.re + 2) := by
      rw [Real.mul_rpow hr.le hk.le]; ring
    calc ‖besselJ ν z‖
        = ‖2 * (ν + 1) / z * besselJ (ν + 1) z - besselJ (ν + 2) z‖ := by rw [hJ]
      _ ≤ ‖2 * (ν + 1) / z * besselJ (ν + 1) z‖ + ‖besselJ (ν + 2) z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖ν + 1‖ / (r * k) * (C₁ * (r * k) ^ (ν.re + 1)) + C₂ * (r * k) ^ (ν.re + 2) := by
          rw [norm_mul, hnorm_div]
          exact add_le_add (mul_le_mul_of_nonneg_left hJ1 (by positivity)) hJ2
      _ = _ := by rw [h1_simp, h2_simp]
  have hk_pow : ‖(k : ℂ) ^ (ν + 1)‖ = k ^ (ν.re + 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos hk, add_re, one_re]
  have hk1 : k ^ (ν.re + 1) * k ^ ν.re = k ^ (2 * ν.re + 1) := by
    rw [← Real.rpow_add hk]; congr 1; ring
  have hk2 : k ^ (ν.re + 1) * k ^ (ν.re + 2) = k ^ (2 * ν.re + 3) := by
    rw [← Real.rpow_add hk]; congr 1; ring
  have hA : C₁ * (2 * ‖ν + 1‖ * r ^ ν.re) ≤ C := (mul_le_mul_of_nonneg_left (hmax_a hν)
    hC₁.le).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB : C₂ * r ^ (ν.re + 2) ≤ C := (mul_le_mul_of_nonneg_left (hmax_b hν)
    hC₂.le).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [norm_mul, hk_pow, ← ofReal_mul]
  calc k ^ (ν.re + 1) * ‖besselJ ν z‖
      ≤ k ^ (ν.re + 1) *
          (C₁ * (2 * ‖ν + 1‖ * r ^ ν.re) * k ^ ν.re + C₂ * r ^ (ν.re + 2) * k ^ (ν.re + 2)) :=
        mul_le_mul_of_nonneg_left hJ_norm (Real.rpow_nonneg hk.le _)
    _ = C₁ * (2 * ‖ν + 1‖ * r ^ ν.re) * k ^ (2 * ν.re + 1) +
          C₂ * r ^ (ν.re + 2) * k ^ (2 * ν.re + 3) := by rw [mul_add, ← hk1, ← hk2]; ring
    _ ≤ C * k ^ (2 * ν.re + 1) + C * k ^ (2 * ν.re + 3) :=
        add_le_add (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hk.le _))
          (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hk.le _))
    _ = C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3)) := by ring

/-- Pointwise polynomial bound for `(k : ℂ) ^ (ν + 1) * Complex.besselJ ν (r * k)` when
`-1 < ν.re` and `0 < r`. -/
theorem exists_norm_cpow_mul_besselJ_le {ν : ℂ} (hν : -1 < ν.re) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ k : ℝ, 0 < k →
      ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖ ≤
        C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_cpow_mul_besselJ_le_of_isCompact (K := {ν})
    isCompact_singleton (singleton_subset_iff.mpr hν) hr
  exact ⟨C, hC, fun k hk ↦ hbd ν (mem_singleton ν) k hk⟩

/-! ### 2. Analytic Continuation and Unified Hankel Integrability/Holomorphy Helpers -/

private lemma eqOn_halfSpace_re_gt_of_eqOn_real {c : ℝ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | c < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | c < z.re})
    (heq : ∀ x : ℝ, c < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | c < z.re} := by
  have hopen : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const continuous_re
  set z₀ : ℂ := ((c + 1 : ℝ) : ℂ)
  have hre : Tendsto (fun n : ℕ ↦ c + 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (c + 1)) := by
    simpa using (tendsto_const_nhds (x := c + 1)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((c + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto (c + 1)).comp hre) (Eventually.of_forall fun n hne ↦ ?_)
    have hre_eq := congrArg re hne; simp only [ofReal_re, z₀] at hre_eq
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hopen)
    (convex_halfSpace_re_gt c).isPreconnected (by simp [z₀])
    (htend.frequently (Frequently.of_forall fun n ↦
      heq _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))

private lemma differentiableOn_integral_Ioi_of_locally_dominated
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ → ℂ}
    (hf_holo : ∀ k : ℝ, 0 < k → DifferentiableOn ℂ (f · k) U)
    (hf_cont : ∀ ν ∈ U, ContinuousOn (f ν) (Ioi 0))
    (hf_dom : ∀ ν₀ ∈ U, ∃ R > 0, closedBall ν₀ (2 * R) ⊆ U ∧
      ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
        ∀ ν ∈ closedBall ν₀ (2 * R), ∀ k : ℝ, 0 < k → ‖f ν k‖ ≤ bound k) :
    DifferentiableOn ℂ (fun ν ↦ ∫ k in Ioi (0 : ℝ), f ν k) U := by
  intro ν₀ hν₀
  obtain ⟨R, hR, hsub, bound, hbound_int, hbound⟩ := hf_dom ν₀ hν₀
  have hball_sub : ball ν₀ R ⊆ U := fun _ hw ↦
    hsub (mem_closedBall.mpr ((mem_ball.mp hw).le.trans (by linarith)))
  have hF_meas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (f ν) (volume.restrict (Ioi 0)) := by
    filter_upwards [hU.mem_nhds hν₀] with ν hν
    exact (hf_cont ν hν).aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (f ν₀) (Ioi 0) :=
    hbound_int.mono' ((hf_cont ν₀ hν₀).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
          exact hbound ν₀ (mem_closedBall_self (by positivity)) k hk)
  have hF'_meas : AEStronglyMeasurable (fun k : ℝ ↦ deriv (f · k) ν₀)
      (volume.restrict (Ioi 0)) := by
    let tseq : ℕ → ℝ := fun n ↦ R / (2 * ((n : ℝ) + 1))
    let q : ℕ → ℝ → ℂ := fun n k ↦ ((tseq n : ℂ))⁻¹ * (f (ν₀ + (tseq n : ℂ)) k - f ν₀ k)
    have ht_pos (n : ℕ) : 0 < tseq n := by dsimp [tseq]; positivity
    have hq_meas (n : ℕ) : AEStronglyMeasurable (q n) (volume.restrict (Ioi 0)) := by
      have hmem : ν₀ + (tseq n : ℂ) ∈ U := hball_sub (by
        rw [mem_ball, dist_self_add_left, norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
        exact div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      exact (((hf_cont _ hmem).sub (hf_cont ν₀ hν₀)).const_smul
        ((tseq n : ℂ)⁻¹)).aestronglyMeasurable measurableSet_Ioi
    have ht_tend : Tendsto (fun n : ℕ ↦ ν₀ + (tseq n : ℂ)) atTop (𝓝[≠] ν₀) := by
      have ht0 : Tendsto tseq atTop (𝓝 0) := by
        simpa [tseq, div_eq_mul_inv, mul_comm] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 2)).congr fun n ↦ by ring
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add (continuous_ofReal.tendsto 0 |>.comp ht0))
        (Eventually.of_forall fun n heq ↦ absurd
          (ofReal_injective (by simpa using sub_eq_zero.mpr heq)) (ht_pos n).ne')
    have hlim : ∀ᵐ k ∂volume.restrict (Ioi 0),
        Tendsto (fun n ↦ q n k) atTop (𝓝 (deriv (f · k) ν₀)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hd := ((hf_holo k hk ν₀ hν₀).differentiableAt (hU.mem_nhds hν₀)).hasDerivAt
      refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp ht_tend).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, q]
      rw [slope_def_field, add_sub_cancel_left, div_eq_inv_mul]
    exact aestronglyMeasurable_of_tendsto_ae atTop hq_meas hlim
  have h_bound : ∀ᵐ k ∂volume.restrict (Ioi 0),
      ∀ w ∈ ball ν₀ R, ‖deriv (f · k) w‖ ≤ bound k / R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk w hw
    have hw_sub : closedBall w R ⊆ closedBall ν₀ (2 * R) := fun z hz ↦
      mem_closedBall.mpr ((dist_triangle z w ν₀).trans
        (by linarith [mem_closedBall.mp hz, mem_ball.mp hw]))
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (((hf_holo k hk).mono (hw_sub.trans hsub)).mono closure_ball_subset_closedBall).diffContOnCl
      fun z hz ↦ hbound z (hw_sub (sphere_subset_closedBall hz)) k hk
  have h_diff : ∀ᵐ k ∂volume.restrict (Ioi 0),
      ∀ w ∈ ball ν₀ R, HasDerivAt (f · k) (deriv (f · k) w) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk w hw
    exact ((hf_holo k hk w (hball_sub hw)).differentiableAt
      (hU.mem_nhds (hball_sub hw))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds ν₀ hR) hF_meas hF_int
    hF'_meas h_bound (hbound_int.div_const R) h_diff).2.differentiableAt.differentiableWithinAt

private lemma cpow_mul_besselJ_continuousOn_Ioi (ν : ℂ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun k : ℝ ↦ (k : ℂ) ^ (ν + 1) * besselJ ν (r * k)) (Ioi 0) := by
  intro k hk
  have hk0 : 0 < k := mem_Ioi.mp hk
  have hrk_slit : (r : ℂ) * (k : ℂ) ∈ slitPlane := by
    rw [← ofReal_mul]; exact ofReal_mem_slitPlane.mpr (mul_pos hr hk0)
  have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (ν + 1)) k :=
    continuousAt_ofReal_cpow_const k (ν + 1) (Or.inr hk0.ne')
  have h2 : ContinuousAt (fun t : ℝ ↦ besselJ ν ((r : ℂ) * (t : ℂ))) k :=
    ContinuousAt.comp (g := besselJ ν) (analyticAt_besselJ ν hrk_slit).continuousAt (by fun_prop)
  exact (h1.mul h2).continuousWithinAt

private lemma re_sub_le_of_mem_closedBall {z₀ z : ℂ} {R : ℝ} (hz : z ∈ closedBall z₀ R) :
    z₀.re - R ≤ z.re := by
  have hdist : ‖z - z₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  linarith [neg_le_of_abs_le ((abs_re_le_norm (z - z₀)).trans hdist),
    show (z - z₀).re = z.re - z₀.re by rfl]

private lemma re_le_add_of_mem_closedBall {z₀ z : ℂ} {R : ℝ} (hz : z ∈ closedBall z₀ R) :
    z.re ≤ z₀.re + R := by
  have hdist : ‖z - z₀‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  linarith [le_trans (re_le_norm (z - z₀)) hdist, show (z - z₀).re = z.re - z₀.re by rfl]

private lemma exists_norm_cpow_mul_besselJ_uniform_ball {ν₀ : ℂ} (hν₀ : -1 < ν₀.re)
    {r : ℝ} (hr : 0 < r) :
    ∃ R > 0, closedBall ν₀ (2 * R) ⊆ {ν : ℂ | -1 < ν.re} ∧
      ∃ C > 0, ∃ p > (-1 : ℝ), ∃ q > (-1 : ℝ),
        ∀ ν ∈ closedBall ν₀ (2 * R), ∀ k : ℝ, 0 < k →
          ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖ ≤ C * (k ^ p + k ^ q) := by
  let R : ℝ := (ν₀.re + 1) / 4
  have hR : 0 < R := by dsimp [R]; linarith
  have hsub : closedBall ν₀ (2 * R) ⊆ {ν : ℂ | -1 < ν.re} := fun ν hν ↦ by
    change -1 < ν.re; have := re_sub_le_of_mem_closedBall hν; dsimp [R] at this; linarith
  obtain ⟨C, hC, hbd⟩ := exists_norm_cpow_mul_besselJ_le_of_isCompact
    (isCompact_closedBall ν₀ (2 * R)) hsub hr
  refine ⟨R, hR, hsub, 2 * C, by positivity, 2 * (ν₀.re - 2 * R) + 1, by dsimp [R]; linarith,
    2 * (ν₀.re + 2 * R) + 3, by dsimp [R]; linarith, fun ν hν k hk ↦ ?_⟩
  have hmin := re_sub_le_of_mem_closedBall hν
  have hmax := re_le_add_of_mem_closedBall hν
  have hpair : k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3) ≤
      2 * (k ^ (2 * (ν₀.re - 2 * R) + 1) + k ^ (2 * (ν₀.re + 2 * R) + 3)) := by
    rcases le_or_gt k 1 with hk1 | hk1
    · linarith [Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith : 2 * (ν₀.re - 2 * R) + 1 ≤
          2 * ν.re + 1),
        Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith : 2 * (ν₀.re - 2 * R) + 1 ≤
          2 * ν.re + 3),
        Real.rpow_nonneg hk.le (2 * (ν₀.re + 2 * R) + 3)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith : 2 * ν.re + 1 ≤
          2 * (ν₀.re + 2 * R) + 3),
        Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith : 2 * ν.re + 3 ≤
          2 * (ν₀.re + 2 * R) + 3),
        Real.rpow_nonneg hk.le (2 * (ν₀.re - 2 * R) + 1)]
  calc ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖
      ≤ C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3)) := hbd ν hν k hk
    _ ≤ C * (2 * (k ^ (2 * (ν₀.re - 2 * R) + 1) + k ^ (2 * (ν₀.re + 2 * R) + 3))) :=
        mul_le_mul_of_nonneg_left hpair hC.le
    _ = 2 * C * (k ^ (2 * (ν₀.re - 2 * R) + 1) + k ^ (2 * (ν₀.re + 2 * R) + 3)) := by ring

private lemma norm_cexp_neg_mul_pow (a : ℂ) (m : ℕ) (k : ℝ) :
    ‖exp (-a * (k : ℂ) ^ m)‖ = Real.exp (-a.re * k ^ (m : ℝ)) := by
  rw [norm_exp, ← ofReal_pow, re_mul_ofReal, neg_re, Real.rpow_natCast]

private lemma integrableOn_rpow_pair_mul_exp_neg_rpow (C p q c : ℝ) (m : ℕ)
    (hp : -1 < p) (hq : -1 < q) (hc : 0 < c) (hm : 0 < m) :
    IntegrableOn (fun k : ℝ ↦
      C * (k ^ p * Real.exp (-c * k ^ (m : ℝ)) + k ^ q * Real.exp (-c * k ^ (m : ℝ)))) (Ioi 0) :=
  ((integrableOn_rpow_mul_exp_neg_mul_rpow hp (by positivity) hc).add
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq (by positivity) hc)).const_mul C

private lemma integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul_pow {ν a : ℂ} {r : ℝ} {m : ℕ}
    (hν : -1 < ν.re) (ha : 0 < a.re) (hr : 0 < r) (hm : 0 < m) :
    IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ) ^ m))
      (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_cpow_mul_besselJ_le hν hr
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ) ^ m))
      (volume.restrict (Ioi 0)) :=
    ((cpow_mul_besselJ_continuousOn_Ioi ν hr).mul (by fun_prop)).aestronglyMeasurable
      measurableSet_Ioi
  refine (integrableOn_rpow_pair_mul_exp_neg_rpow C (2 * ν.re + 1) (2 * ν.re + 3) a.re m
    (by linarith) (by linarith) ha hm).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [norm_mul, norm_cexp_neg_mul_pow]
  calc ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖ * Real.exp (-a.re * k ^ (m : ℝ))
      ≤ C * (k ^ (2 * ν.re + 1) + k ^ (2 * ν.re + 3)) * Real.exp (-a.re * k ^ (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (hbd k hk) (Real.exp_pos _).le
    _ = _ := by ring

private lemma continue_besselJ_integral_pow {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    {rhs : ℂ → ℂ → ℂ}
    (hrhs_a : ∀ ν : ℝ, -1 < ν → DifferentiableOn ℂ (rhs (ν : ℂ)) {z : ℂ | 0 < z.re})
    (hrhs_nu : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (fun ν : ℂ ↦ rhs ν a) {z : ℂ | -1 < z.re})
    (hreal : ∀ ν : ℝ, -1 < ν → ∀ x : ℝ, 0 < x →
      ((∫ k in Ioi (0 : ℝ), k ^ (ν + 1) * Real.besselJ ν (r * k) *
        Real.exp (-x * k ^ m) : ℝ) : ℂ) = rhs (ν : ℂ) (x : ℂ)) :
    ∀ {ν a : ℂ}, -1 < ν.re → 0 < a.re →
      ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ) ^ m) =
        rhs ν a := by
  have hreal_ord : ∀ (ν : ℝ) (hν : -1 < ν) (a : ℂ) (ha : 0 < a.re),
      ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ ((ν : ℂ) + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ) ^ m) =
        rhs (ν : ℂ) a := fun ν hν a ha ↦ by
    have hlhs_diff : DifferentiableOn ℂ (fun z : ℂ ↦
        ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ ((ν : ℂ) + 1) * besselJ ν (r * k) * exp (-z * (k : ℂ) ^ m))
        {z : ℂ | 0 < z.re} := by
      refine differentiableOn_integral_Ioi_of_locally_dominated
        (isOpen_lt continuous_const continuous_re)
        (fun k _ z _ ↦ (((differentiable_id.neg.mul_const _).cexp).const_mul _
          z).differentiableWithinAt)
        (fun _ _ ↦ (cpow_mul_besselJ_continuousOn_Ioi ν hr).mul (by fun_prop)) fun a₀ ha₀ ↦ ?_
      let R : ℝ := a₀.re / 4
      have hR : 0 < R := by dsimp [R]; linarith [show 0 < a₀.re from ha₀]
      have hsub : closedBall a₀ (2 * R) ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
        change 0 < z.re; have := re_sub_le_of_mem_closedBall hz; dsimp [R] at this
        linarith [show 0 < a₀.re from ha₀]
      obtain ⟨C, _, hbd⟩ := exists_norm_cpow_mul_besselJ_le (ν := (ν : ℂ)) (by simpa using hν) hr
      refine ⟨R, hR, hsub, _, integrableOn_rpow_pair_mul_exp_neg_rpow C (2 * ν + 1) (2 * ν + 3)
        (a₀.re / 2) m (by linarith) (by linarith) (half_pos ha₀) hm, fun z hz k hk ↦ ?_⟩
      have hz_re : a₀.re / 2 ≤ z.re := by
        have := re_sub_le_of_mem_closedBall hz; dsimp [R] at this; linarith
      have hexp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hz_re) (Real.rpow_nonneg hk.le (m : ℝ)))
      have hbd' := hbd k hk; rw [ofReal_re] at hbd'
      rw [norm_mul, norm_cexp_neg_mul_pow]
      calc ‖(k : ℂ) ^ ((ν : ℂ) + 1) * besselJ ν (r * k)‖ * Real.exp (-z.re * k ^ (m : ℝ))
          ≤ C * (k ^ (2 * ν + 1) + k ^ (2 * ν + 3)) * Real.exp (-(a₀.re / 2) * k ^ (m : ℝ)) :=
            mul_le_mul hbd' hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    refine eqOn_halfSpace_re_gt_of_eqOn_real hlhs_diff (hrhs_a ν hν) (fun x hx ↦ ?_) ha
    have hint_eq : (∫ k in Ioi (0 : ℝ), ((k ^ (ν + 1) * Real.besselJ ν (r * k) *
          Real.exp (-x * k ^ m) : ℝ) : ℂ)) =
        ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ ((ν : ℂ) + 1) * besselJ ν (r * k) *
          exp (-(x : ℂ) * (k : ℂ) ^ m) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [ofReal_mul, ofReal_mul, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
        ofReal_cpow hk0.le, Real.ofReal_besselJ_of_pos ν (mul_pos hr hk0), ofReal_exp]
      push_cast; rfl
    have hI := integral_ofReal (𝕜 := ℂ) (f := fun k ↦ k ^ (ν + 1) * Real.besselJ ν (r * k) *
      Real.exp (-x * k ^ m)) (μ := volume.restrict (Ioi 0))
    rw [← hint_eq]
    exact hI.trans (hreal ν hν x hx)
  intro ν a hν ha
  have hlhs_diff : DifferentiableOn ℂ (fun ν : ℂ ↦
      ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ) ^ m))
      {z : ℂ | -1 < z.re} := by
    refine differentiableOn_integral_Ioi_of_locally_dominated
      (isOpen_lt continuous_const continuous_re) (fun k hk ν _ ↦ ?_)
      (fun ν _ ↦ (cpow_mul_besselJ_continuousOn_Ioi ν hr).mul (by fun_prop)) fun ν₀ hν₀ ↦ ?_
    · have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (k : ℂ) ^ (w + 1)) ν :=
        (differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hk.ne'))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ besselJ w ((r : ℂ) * (k : ℂ))) ν :=
        (differentiable_besselJ_order
          (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (ofReal_ne_zero.mpr hk.ne'))) ν
      exact ((hd1.mul hd2).mul_const _).differentiableWithinAt
    · obtain ⟨R, hR, hsub, C, _, p, hp, q, hq, hbd⟩ :=
        exists_norm_cpow_mul_besselJ_uniform_ball hν₀ hr
      refine ⟨R, hR, hsub, _, integrableOn_rpow_pair_mul_exp_neg_rpow C p q a.re m hp hq ha hm,
        fun ν hν k hk ↦ ?_⟩
      rw [norm_mul, norm_cexp_neg_mul_pow]
      calc ‖(k : ℂ) ^ (ν + 1) * besselJ ν (r * k)‖ * Real.exp (-a.re * k ^ (m : ℝ))
          ≤ C * (k ^ p + k ^ q) * Real.exp (-a.re * k ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (hbd ν hν k hk) (Real.exp_pos _).le
        _ = _ := by ring
  exact eqOn_halfSpace_re_gt_of_eqOn_real hlhs_diff (hrhs_nu a ha)
    (fun ν' hν' ↦ hreal_ord ν' hν' a ha) hν

/-! ### 3. Complex-Parameter Gaussian Hankel Integral (`Gradshteyn–Ryzhik 6.631.4`) -/

/-- Integrability of `(k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k ^ 2 : ℂ))` on
`(0, ∞)` for `-1 < ν.re`, `0 < a.re`, and `0 < r`. -/
theorem integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul_sq {ν a : ℂ} {r : ℝ}
    (hν : -1 < ν.re) (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k ^ 2 : ℂ)))
      (Set.Ioi 0) := by
  simpa [ofReal_pow] using
    integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul_pow (m := 2) hν ha hr (by norm_num)

end Complex

namespace Complex

/-- **Complex-parameter Gaussian Hankel integral (`Gradshteyn–Ryzhik 6.631.4`)**:
for `-1 < ν.re`, `0 < a.re`, and `0 < r`,
`∫ k in Ioi 0, k^{ν+1} J_ν(r k) exp(-a k^2) = r^ν / (2 a)^{ν+1} exp(-r^2 / (4 a))`. -/
theorem integral_cpow_mul_besselJ_mul_cexp_neg_mul_sq {ν a : ℂ} {r : ℝ}
    (hν : -1 < ν.re) (ha : 0 < a.re) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k ^ 2 : ℂ)) =
      (r : ℂ) ^ ν / (2 * a) ^ (ν + 1) * exp (-((r ^ 2 : ℂ) / (4 * a))) := by
  let rhs : ℂ → ℂ → ℂ := fun ν a ↦ (r : ℂ) ^ ν / (2 * a) ^ (ν + 1) * exp (-((r ^ 2 : ℂ) / (4 * a)))
  have h := continue_besselJ_integral_pow (m := 2) (by norm_num) hr (rhs := rhs)
    (fun ν _ z hz ↦ by
      have hz_pos : 0 < z.re := hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
      have h2z_slit : 2 * z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by
        simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; positivity))
      have hpow_ne : (2 * z) ^ ((ν : ℂ) + 1) ≠ 0 := by
        rw [cpow_def_of_ne_zero (slitPlane_ne_zero h2z_slit)]; exact exp_ne_zero _
      exact (((differentiableAt_const _).div
        ((differentiableAt_id.const_mul 2).cpow (differentiableAt_const _) h2z_slit) hpow_ne).mul
        ((DifferentiableAt.div (differentiableAt_const _) (differentiableAt_id.const_mul 4)
          (mul_ne_zero (by norm_num) hz_ne)).neg.cexp)).differentiableWithinAt)
    (fun a ha ν _ ↦ by
      have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero (fun h0 ↦ by simp [h0] at ha)
      have hpow_ne : (2 * a) ^ (ν + 1) ≠ 0 := by
        rw [cpow_def_of_ne_zero h2a_ne]; exact exp_ne_zero _
      exact (((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hr.ne'))).div
        ((differentiableAt_id.add_const 1).const_cpow (Or.inl h2a_ne))
        hpow_ne).mul_const _).differentiableWithinAt)
    (fun ν hν x hx ↦ by
      rw [PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq hr hx hν]
      dsimp [rhs]; rw [ofReal_mul, ofReal_div, ofReal_cpow hr.le,
        ofReal_cpow (by positivity : 0 ≤ 2 * x), ofReal_exp, neg_div]
      push_cast; rfl) hν ha
  simpa [rhs, ofReal_pow] using h

end Complex

/-! ### 4. Real- and Complex-Parameter Exponential Hankel Integral (`Gradshteyn–Ryzhik 6.623.2`) -/

namespace Real

private lemma exp_neg_mul_eq_integral_levyPDFReal {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    exp (-a * k) = ∫ s in Set.Ioi (0 : ℝ),
      exp (-s * k ^ 2) * TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s := by
  have hc : 0 < a ^ 2 / 2 := by positivity
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure hc 0 (neg_nonpos.mpr (sq_nonneg k))
  have hrhs : exp (0 * -(k ^ 2) - √(-2 * (a ^ 2 / 2) * -(k ^ 2))) = exp (-a * k) := by
    rw [zero_mul, zero_sub, show -2 * (a ^ 2 / 2) * -(k ^ 2) = (a * k) ^ 2 by ring,
      sqrt_sq (mul_nonneg ha.le hk), neg_mul]
  rw [hrhs, ProbabilityTheory.mgf, TauCeti.Probability.levyMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_levyPDF 0 (a ^ 2 / 2))
      (ae_of_all _ fun s ↦ by
        rw [TauCeti.Probability.levyPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hmgf
  simp only [TauCeti.Probability.toReal_levyPDF, id_eq, smul_eq_mul, neg_mul] at hmgf
  rw [← neg_mul a k] at hmgf
  rw [← hmgf, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [mul_comm, show -(k ^ 2 * s) = -s * k ^ 2 by ring]
  · intro s hs
    simp [TauCeti.Probability.levyPDFReal_of_le (not_lt.mp (by simpa [mem_Ioi] using hs))]

private lemma rpow_mul_abs_besselJ_le {ν r : ℝ} (hν : -1 < ν) (hr : 0 < r) :
    ∃ C > 0, ∀ k : ℝ, 0 < k →
      k ^ (ν + 1) * |besselJ ν (r * k)| ≤ C * (k ^ (2 * ν + 1) + k ^ (ν + 1 / 2)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le hν
  let M : ℝ := max 1 ((2 : ℝ) ^ (-ν - 1 / 2))
  let R : ℝ := max (r ^ ν) (r ^ (-1 / 2 : ℝ))
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  refine ⟨C₀ * M * R, mul_pos (mul_pos hC₀ hM) (lt_max_of_lt_left (rpow_pos_of_pos hr ν)),
    fun k hk ↦ ?_⟩
  have hrk : 0 < r * k := mul_pos hr hk
  have hJ_abs : |besselJ ν (r * k)| ≤ C₀ * (r * k) ^ ν * (1 + r * k) ^ (-ν - 1 / 2) := by
    have hJ0 := hbd (r * k) hrk
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hrk (-ν)), rpow_neg hrk.le] at hJ0
    have hmul := mul_le_mul_of_nonneg_left hJ0 (rpow_nonneg hrk.le ν)
    rw [← mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hrk ν).ne', one_mul] at hmul
    exact hmul.trans_eq (by ring)
  have h1rk : (1 + r * k) ^ (-ν - 1 / 2) ≤ M * (1 + (r * k) ^ (-ν - 1 / 2)) := by
    rcases le_or_gt (-ν - 1 / 2) 0 with hp | hp
    · exact (rpow_le_one_of_one_le_of_nonpos (by linarith) hp).trans (by
        nlinarith [le_max_left (1 : ℝ) ((2 : ℝ) ^ (-ν - 1 / 2)), rpow_nonneg hrk.le (-ν - 1 / 2)])
    · rcases le_or_gt (r * k) 1 with hrk1 | hrk1
      · exact (rpow_le_rpow (y := (2 : ℝ)) (by linarith) (by linarith) hp.le).trans (by
          nlinarith [le_max_right (1 : ℝ) ((2 : ℝ) ^ (-ν - 1 / 2)),
            rpow_nonneg hrk.le (-ν - 1 / 2)])
      · have hle2 : (1 + r * k) ^ (-ν - 1 / 2) ≤
            (2 : ℝ) ^ (-ν - 1 / 2) * (r * k) ^ (-ν - 1 / 2) := by
          rw [← mul_rpow two_pos.le hrk.le]; exact rpow_le_rpow (by linarith) (by linarith) hp.le
        exact hle2.trans (mul_le_mul (le_max_right _ _) (by linarith) (rpow_nonneg hrk.le _) hM.le)
  have hp1 : k ^ (ν + 1) * (r * k) ^ ν = r ^ ν * k ^ (2 * ν + 1) := by
    rw [mul_rpow hr.le hk.le, ← mul_assoc, mul_comm (k ^ (ν + 1)) (r ^ ν),
      mul_assoc, ← rpow_add hk]; congr 2; ring
  have hp2 : k ^ (ν + 1) * (r * k) ^ ν * (r * k) ^ (-ν - 1 / 2) =
      r ^ (-1 / 2 : ℝ) * k ^ (ν + 1 / 2) := by
    rw [mul_assoc, ← rpow_add hrk, show ν + (-ν - 1 / 2) = -1 / 2 by ring, mul_rpow hr.le hk.le,
      ← mul_assoc, mul_comm (k ^ (ν + 1)), mul_assoc, ← rpow_add hk]; congr 2; ring
  calc k ^ (ν + 1) * |besselJ ν (r * k)|
      ≤ k ^ (ν + 1) * (C₀ * (r * k) ^ ν * (M * (1 + (r * k) ^ (-ν - 1 / 2)))) :=
        mul_le_mul_of_nonneg_left (hJ_abs.trans (mul_le_mul_of_nonneg_left h1rk (by positivity)))
          (rpow_nonneg hk.le _)
    _ = C₀ * M * (r ^ ν * k ^ (2 * ν + 1) + r ^ (-1 / 2 : ℝ) * k ^ (ν + 1 / 2)) := by
        rw [← hp1, ← hp2]; ring
    _ ≤ C₀ * M * (R * k ^ (2 * ν + 1) + R * k ^ (ν + 1 / 2)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = C₀ * M * R * (k ^ (2 * ν + 1) + k ^ (ν + 1 / 2)) := by ring

/-- Integrability of `k ^ (ν + 1) * Real.besselJ ν (r * k) * Real.exp (-a * k)` on `(0, ∞)` for
`-1 < ν`, `0 < a`, and `0 < r`. -/
theorem integrableOn_rpow_mul_besselJ_mul_exp_neg_mul {ν a r : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ k ^ (ν + 1) * besselJ ν (r * k) * exp (-a * k)) (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := rpow_mul_abs_besselJ_le hν hr
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ k ^ (ν + 1) * besselJ ν (r * k) * exp (-a * k)) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun k hk ↦ by
      have hk0 : 0 < k := mem_Ioi.mp hk
      exact (((continuousAt_rpow_const k (ν + 1) (Or.inl hk0.ne')).mul
        ((hasDerivAt_besselJ ν (mul_pos hr hk0)).continuousAt.comp
          ((hasDerivAt_id' k).const_mul r).continuousAt)).mul (by fun_prop)).continuousWithinAt)
      measurableSet_Ioi
  have hdom := Complex.integrableOn_rpow_pair_mul_exp_neg_rpow C (2 * ν + 1) (ν + 1 / 2) a 1
    (by linarith) (by linarith) ha one_pos
  simp only [Nat.cast_one, rpow_one] at hdom
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hk _), abs_of_pos (exp_pos _)]
  calc k ^ (ν + 1) * |besselJ ν (r * k)| * exp (-a * k)
      ≤ C * (k ^ (2 * ν + 1) + k ^ (ν + 1 / 2)) * exp (-a * k) :=
        mul_le_mul_of_nonneg_right (hbd k hk) (exp_pos _).le
    _ = _ := by ring

/-- **Real-parameter exponential Hankel integral**: for `-1 < ν`, `0 < a`, and `0 < r`,
`∫ k in Ioi 0, k^(ν+1) J_ν(r k) exp(-a k) = 2 a (2 r)^ν / (a^2+r^2)^(ν+3/2) * (Γ(ν+3/2) / √π)`. -/
theorem integral_rpow_mul_besselJ_mul_exp_neg_mul {ν a r : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-a * k) =
      2 * a * (2 * r) ^ ν / (a ^ 2 + r ^ 2) ^ (ν + 3 / 2) *
        (Gamma (ν + 3 / 2) / sqrt π) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun k s ↦
    k ^ (ν + 1) * besselJ ν (r * k) * (exp (-s * k ^ 2) *
      TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun k : ℝ ↦ k ^ (ν + 1) * besselJ ν (r * k)) μ :=
      ContinuousOn.aestronglyMeasurable (fun k hk ↦ by
        have hk0 : 0 < k := mem_Ioi.mp hk
        exact ((continuousAt_rpow_const k (ν + 1) (Or.inl hk0.ne')).mul
          ((hasDerivAt_besselJ ν (mul_pos hr hk0)).continuousAt.comp
            ((hasDerivAt_id' k).const_mul r).continuousAt)).continuousWithinAt) measurableSet_Ioi
    exact (h1.comp_fst).mul (((((measurable_snd.neg.mul (measurable_fst.pow_const 2)).exp).mul
      ((TauCeti.Probability.measurable_levyPDFReal 0 (a ^ 2 / 2)).comp
        measurable_snd))).aestronglyMeasurable)
  have hs_int (k : ℝ) : Integrable
      (fun s : ℝ ↦ exp (-s * k ^ 2) * TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s) μ := by
    have hlevy_int : Integrable (TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2)) volume :=
      Integrable.of_integral_ne_zero (by
        rw [TauCeti.Probability.integral_levyPDFReal_eq_one (by positivity) 0]; exact one_ne_zero)
    refine hlevy_int.restrict.mono'
      (((by fun_prop : Continuous fun s : ℝ ↦ exp (-s * k ^ 2)).aestronglyMeasurable).mul
        (TauCeti.Probability.measurable_levyPDFReal 0 (a ^ 2 / 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hpdf := TauCeti.Probability.levyPDFReal_nonneg 0 (a ^ 2 / 2) s
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hpdf]
    exact mul_le_of_le_one_left hpdf (exp_le_one_iff.mpr (by nlinarith [sq_nonneg k, hs0]))
  have hF_prod : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
      simpa [F] using (hs_int k).const_mul (k ^ (ν + 1) * besselJ ν (r * k))
    · have hnorm_int : Integrable (fun k : ℝ ↦ |k ^ (ν + 1) * besselJ ν (r * k)| * exp (-a * k))
          μ := (integrableOn_rpow_mul_besselJ_mul_exp_neg_mul hν ha hr).norm.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun k _ ↦ by
          dsimp only; rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)])
      refine hnorm_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hcongr_s : ∫ s in Ioi (0 : ℝ), ‖F k s‖ =
          |k ^ (ν + 1) * besselJ ν (r * k)| * ∫ s in Ioi (0 : ℝ),
            exp (-s * k ^ 2) * TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (exp_pos _).le (TauCeti.Probability.levyPDFReal_nonneg _ _ _))]
      simp_rw [Function.uncurry_apply_pair]
      change |k ^ (ν + 1) * besselJ ν (r * k)| * exp (-a * k) = ∫ s in Ioi (0 : ℝ), ‖F k s‖
      rw [hcongr_s, exp_neg_mul_eq_integral_levyPDFReal ha (mem_Ioi.mp hk).le]
  have hlhs_eq : ∫ k in Set.Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-a * k) =
      ∫ k, (∫ s, F k s ∂μ) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ by
      dsimp only [F]
      rw [integral_const_mul, ← exp_neg_mul_eq_integral_levyPDFReal ha (mem_Ioi.mp hk).le]
  have hswap : (∫ s, (∫ k, F k s ∂μ) ∂μ) =
      ∫ s in Set.Ioi (0 : ℝ), TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s *
        ∫ k in Set.Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-s * k ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by dsimp only [F]; ring
  have houter : ∫ s in Set.Ioi (0 : ℝ), TauCeti.Probability.levyPDFReal 0 (a ^ 2 / 2) s *
      ∫ k in Set.Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-s * k ^ 2) =
      (a * r ^ ν / (2 ^ (ν + 2) * sqrt π)) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-((ν + 3 / 2) + 1)) * exp (-((a ^ 2 + r ^ 2) / 4) / s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq hr hs0 hν,
      TauCeti.Probability.levyPDFReal_of_lt hs0, sub_zero,
      show √(a ^ 2 / 2 / (2 * π)) = a / (2 * sqrt π) by
        rw [show a ^ 2 / 2 / (2 * π) = (a / 2) ^ 2 / π by ring, sqrt_div (sq_nonneg _),
          sqrt_sq (by positivity), div_div],
      mul_rpow zero_le_two hs0.le, div_eq_mul_inv (r ^ ν), mul_inv]
    have hs_pow : s ^ (-(3 / 2 : ℝ)) * (s ^ (ν + 1))⁻¹ = s ^ (-((ν + 3 / 2) + 1)) := by
      rw [← rpow_neg hs0.le, ← rpow_add hs0]; congr 1; ring
    have hexp_mul : exp (-(a ^ 2 / 2) / (2 * s)) * exp (-r ^ 2 / (4 * s)) =
        exp (-((a ^ 2 + r ^ 2) / 4) / s) := by rw [← exp_add]; congr 1; ring
    have h2_pow : (2 : ℝ) * 2 ^ (ν + 1) = 2 ^ (ν + 2) := by
      nth_rw 1 [← rpow_one (2 : ℝ)]; rw [← rpow_add two_pos]; congr 1; ring
    calc a / (2 * sqrt π) * s ^ (-(3 / 2 : ℝ)) * exp (-(a ^ 2 / 2) / (2 * s)) *
          (r ^ ν * ((2 ^ (ν + 1))⁻¹ * (s ^ (ν + 1))⁻¹) * exp (-r ^ 2 / (4 * s)))
        = (a * r ^ ν / ((2 * 2 ^ (ν + 1)) * sqrt π)) * (s ^ (-(3 / 2 : ℝ)) * (s ^ (ν + 1))⁻¹) *
            (exp (-(a ^ 2 / 2) / (2 * s)) * exp (-r ^ 2 / (4 * s))) := by ring
      _ = _ := by rw [h2_pow, hs_pow, hexp_mul]; ring
  rw [hlhs_eq, integral_integral_swap hF_prod, hswap, houter]
  have heul := TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := ν + 3 / 2)
    (r := (a ^ 2 + r ^ 2) / 4) (by linarith) (by positivity)
  rw [show (1 / ((a ^ 2 + r ^ 2) / 4)) = 4 / (a ^ 2 + r ^ 2) by field_simp] at heul
  rw [show ∫ s in Set.Ioi (0 : ℝ), s ^ (-((ν + 3 / 2) + 1)) * exp (-((a ^ 2 + r ^ 2) / 4) / s) =
      (4 / (a ^ 2 + r ^ 2)) ^ (ν + 3 / 2) * Gamma (ν + 3 / 2) from
    (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [neg_div]).trans heul,
    div_rpow zero_le_four (by positivity),
    show (4 : ℝ) ^ (ν + 3 / 2) = 2 ^ (ν + 2) * 2 ^ (ν + 1) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul two_pos.le, ← rpow_add two_pos]
      congr 1; ring,
    show (2 : ℝ) ^ (ν + 1) = 2 * 2 ^ ν by rw [rpow_add two_pos, rpow_one, mul_comm],
    mul_rpow zero_le_two hr.le]
  field_simp [(rpow_pos_of_pos two_pos (ν + 2)).ne']

private lemma hasDerivAt_bessel_exp_integral {ν a r : ℝ} (hν : -1 < ν) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ -(k ^ (ν + 2) * besselJ ν (r * k) * exp (-a * k))) (Ioi 0) ∧
    HasDerivAt (fun b : ℝ ↦ ∫ k in Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-b * k))
      (∫ k in Ioi (0 : ℝ), -(k ^ (ν + 2) * besselJ ν (r * k) * exp (-a * k))) a := by
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hca : c < a := by dsimp [c]; linarith
  obtain ⟨C, _, hbd⟩ := rpow_mul_abs_besselJ_le hν hr
  let F : ℝ → ℝ → ℝ := fun b k ↦ k ^ (ν + 1) * besselJ ν (r * k) * exp (-b * k)
  let F' : ℝ → ℝ → ℝ := fun b k ↦ -(k ^ (ν + 2) * besselJ ν (r * k) * exp (-b * k))
  have hF_meas : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (F b) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_nhds hca] with b hb
    exact (integrableOn_rpow_mul_besselJ_mul_exp_neg_mul hν (hc.trans hb) hr).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun k hk ↦ by
      have hk0 : 0 < k := mem_Ioi.mp hk
      exact ((((continuousAt_rpow_const k (ν + 2) (Or.inl hk0.ne')).mul
        ((hasDerivAt_besselJ ν (mul_pos hr hk0)).continuousAt.comp
          ((hasDerivAt_id' k).const_mul r).continuousAt)).mul
        (by fun_prop)).neg).continuousWithinAt) measurableSet_Ioi
  have hbound_int := Complex.integrableOn_rpow_pair_mul_exp_neg_rpow C (2 * ν + 2) (ν + 3 / 2) c 1
    (by linarith) (by linarith) hc one_pos
  simp only [Nat.cast_one, rpow_one] at hbound_int
  have h_bound : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ b ∈ Ioi c,
      ‖F' b k‖ ≤ C * (k ^ (2 * ν + 2) * exp (-c * k) + k ^ (ν + 3 / 2) * exp (-c * k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk b hb
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hexp : exp (-b * k) ≤ exp (-c * k) := exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hb])
    have hpow : k ^ (ν + 2) = k * k ^ (ν + 1) := by
      rw [show ν + 2 = (ν + 1) + 1 by ring, rpow_add_one hk0.ne', mul_comm]
    rw [norm_eq_abs, show F' b k = -(k * (k ^ (ν + 1) * besselJ ν (r * k) * exp (-b * k))) by
        dsimp [F']; rw [hpow]; ring, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hk0,
      abs_of_pos (rpow_pos_of_pos hk0 _), abs_of_pos (exp_pos _)]
    calc k * (k ^ (ν + 1) * |besselJ ν (r * k)| * exp (-b * k))
        ≤ k * (C * (k ^ (2 * ν + 1) + k ^ (ν + 1 / 2)) * exp (-c * k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hbd k hk0) hexp (exp_pos _).le (by positivity))
            hk0.le
      _ = C * ((k * k ^ (2 * ν + 1)) * exp (-c * k) + (k * k ^ (ν + 1 / 2)) * exp (-c * k)) := by
          ring
      _ = C * (k ^ (2 * ν + 2) * exp (-c * k) + k ^ (ν + 3 / 2) * exp (-c * k)) := by
          congr 2
          · rw [show k * k ^ (2 * ν + 1) = k ^ (2 * ν + 2) by
              nth_rw 1 [← rpow_one k]; rw [← rpow_add hk0]; congr 1; ring]
          · rw [show k * k ^ (ν + 1 / 2) = k ^ (ν + 3 / 2) by
              nth_rw 1 [← rpow_one k]; rw [← rpow_add hk0]; congr 1; ring]
  have h_diff : ∀ᵐ k ∂volume.restrict (Ioi 0), ∀ b ∈ Ioi c, HasDerivAt (F · k) (F' b k) b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk b _
    have hk0 : 0 < k := mem_Ioi.mp hk
    refine (((hasDerivAt_id' b).neg.mul_const k).exp.const_mul
      (k ^ (ν + 1) * besselJ ν (r * k))).congr_deriv ?_
    dsimp [F']; rw [show k ^ (ν + 2) = k * k ^ (ν + 1) by
      rw [show ν + 2 = (ν + 1) + 1 by ring, rpow_add_one hk0.ne', mul_comm]]; ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hca) hF_meas
    (integrableOn_rpow_mul_besselJ_mul_exp_neg_mul hν ha hr) hF'_meas h_bound hbound_int h_diff

/-- Integrability of `k ^ (ν + 2) * Real.besselJ ν (r * k) * Real.exp (-a * k)` on `(0, ∞)` for
`-1 < ν`, `0 < a`, and `0 < r`. -/
theorem integrableOn_rpow_add_two_mul_besselJ_mul_exp_neg_mul {ν a r : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ k ^ (ν + 2) * besselJ ν (r * k) * exp (-a * k)) (Set.Ioi 0) := by
  simpa using (hasDerivAt_bessel_exp_integral hν ha hr).1.neg

/-- **Derivative exponential Hankel integral**: for `-1 < ν`, `0 < a`, and `0 < r`,
`∫ k in Ioi 0, k^(ν+2) J_ν(r k) exp(-a k) =
2 ((2 ν + 2) a^2 - r^2) (2 r)^ν / (a^2 + r^2)^(ν + 5/2) * (Γ(ν + 3/2) / √π)`. -/
theorem integral_rpow_add_two_mul_besselJ_mul_exp_neg_mul {ν a r : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ (ν + 2) * besselJ ν (r * k) * exp (-a * k) =
      2 * ((2 * ν + 2) * a ^ 2 - r ^ 2) * (2 * r) ^ ν / (a ^ 2 + r ^ 2) ^ (ν + 5 / 2) *
        (Gamma (ν + 3 / 2) / sqrt π) := by
  have hdL := (hasDerivAt_bessel_exp_integral hν ha hr).2
  let K : ℝ := 2 * (2 * r) ^ ν * (Gamma (ν + 3 / 2) / sqrt π)
  let g : ℝ → ℝ := fun b ↦ K * (b * (b ^ 2 + r ^ 2) ^ (-(ν + 3 / 2)))
  have hev : g =ᶠ[𝓝 a]
      fun b : ℝ ↦ ∫ k in Ioi (0 : ℝ), k ^ (ν + 1) * besselJ ν (r * k) * exp (-b * k) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with b hb
    have hb0 : 0 < b := mem_Ioi.mp hb
    rw [integral_rpow_mul_besselJ_mul_exp_neg_mul hν hb0 hr, div_eq_mul_inv,
      ← rpow_neg (by positivity)]
    dsimp [g, K]; ring
  have har : 0 < a ^ 2 + r ^ 2 := by positivity
  have hd_g : HasDerivAt g (K * ((a ^ 2 + r ^ 2) ^ (-(ν + 3 / 2)) +
      a * (-(ν + 3 / 2) * (a ^ 2 + r ^ 2) ^ (-(ν + 3 / 2) - 1) * (2 * a)))) a :=
    ((hasDerivAt_id' a).mul (((hasDerivAt_pow 2 a).add_const (r ^ 2)).rpow_const
      (Or.inl har.ne'))).const_mul K |>.congr_deriv (by ring)
  have heq := (hdL.congr_of_eventuallyEq hev).unique hd_g
  rw [integral_neg, show -(ν + 3 / 2) - 1 = -(ν + 5 / 2) by ring,
    show (a ^ 2 + r ^ 2) ^ (-(ν + 3 / 2)) =
      (a ^ 2 + r ^ 2) * (a ^ 2 + r ^ 2) ^ (-(ν + 5 / 2)) by
      rw [show -(ν + 3 / 2) = 1 + (-(ν + 5 / 2)) by ring, rpow_add har, rpow_one]] at heq
  have hrhs_eq : -(K * ((a ^ 2 + r ^ 2) * (a ^ 2 + r ^ 2) ^ (-(ν + 5 / 2)) +
        a * (-(ν + 3 / 2) * (a ^ 2 + r ^ 2) ^ (-(ν + 5 / 2)) * (2 * a)))) =
      2 * ((2 * ν + 2) * a ^ 2 - r ^ 2) * (2 * r) ^ ν / (a ^ 2 + r ^ 2) ^ (ν + 5 / 2) *
        (Gamma (ν + 3 / 2) / sqrt π) := by
    rw [rpow_neg har.le, div_eq_mul_inv]; dsimp [K]; ring
  linarith

end Real

namespace Complex

private lemma sq_add_ofReal_sq_mem_slitPlane {a : ℂ} (ha : 0 < a.re) (r : ℝ) :
    a ^ 2 + (r : ℂ) ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : a.im = 0
  · left; have hre : (a ^ 2 + (r : ℂ) ^ 2).re = a.re ^ 2 - a.im ^ 2 + r ^ 2 := by simp [sq, mul_re]
    rw [hre, him]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    positivity
  · right; have him' : (a ^ 2 + (r : ℂ) ^ 2).im = 2 * a.re * a.im := by simp [sq, mul_im]; ring
    rw [him']; exact mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') him

/-- Integrability of `(k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ))` on `(0, ∞)` for
`-1 < ν.re`, `0 < a.re`, and `0 < r`. -/
theorem integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul {ν a : ℂ} {r : ℝ}
    (hν : -1 < ν.re) (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ)))
      (Set.Ioi 0) := by
  simpa [pow_one] using
    integrableOn_cpow_mul_besselJ_mul_cexp_neg_mul_pow (m := 1) hν ha hr one_pos

/-- **Complex-parameter exponential Hankel integral**: for `-1 < ν.re`, `0 < a.re`, and `0 < r`,
`∫ k in Ioi 0, k^(ν+1) J_ν(r k) exp(-a k) =
2 a (2 r)^ν / (a^2 + r^2)^(ν + 3/2) * (Γ(ν + 3/2) / √π)`. -/
theorem integral_cpow_mul_besselJ_mul_cexp_neg_mul {ν a : ℂ} {r : ℝ}
    (hν : -1 < ν.re) (ha : 0 < a.re) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * besselJ ν (r * k) * exp (-a * (k : ℂ)) =
      2 * a * (2 * (r : ℂ)) ^ ν / (a ^ 2 + (r : ℂ) ^ 2) ^ (ν + 3 / 2) *
        (Gamma (ν + 3 / 2) / Real.sqrt Real.pi) := by
  let rhs : ℂ → ℂ → ℂ := fun ν a ↦
    2 * a * (2 * (r : ℂ)) ^ ν / (a ^ 2 + (r : ℂ) ^ 2) ^ (ν + 3 / 2) *
      (Gamma (ν + 3 / 2) / Real.sqrt Real.pi)
  have h := continue_besselJ_integral_pow (m := 1) one_pos hr (rhs := rhs)
    (fun ν _ z hz ↦ by
      have hslit : z ^ 2 + (r : ℂ) ^ 2 ∈ slitPlane := sq_add_ofReal_sq_mem_slitPlane hz r
      have hpow_ne : (z ^ 2 + (r : ℂ) ^ 2) ^ ((ν : ℂ) + 3 / 2) ≠ 0 := by
        rw [cpow_def_of_ne_zero (slitPlane_ne_zero hslit)]; exact exp_ne_zero _
      exact ((((differentiableAt_id.const_mul 2).mul_const _).div
        ((((hasDerivAt_pow 2 z).differentiableAt).add_const _).cpow (differentiableAt_const _)
          hslit) hpow_ne).mul_const _).differentiableWithinAt)
    (fun a ha ν hν_mem ↦ by
      have har_ne : a ^ 2 + (r : ℂ) ^ 2 ≠ 0 :=
        slitPlane_ne_zero (sq_add_ofReal_sq_mem_slitPlane ha r)
      have hpow_ne : (a ^ 2 + (r : ℂ) ^ 2) ^ (ν + 3 / 2) ≠ 0 := by
        rw [cpow_def_of_ne_zero har_ne]; exact exp_ne_zero _
      have hG : DifferentiableAt ℂ (fun w : ℂ ↦ Gamma (w + 3 / 2) / Real.sqrt Real.pi) ν :=
        ((differentiableAt_Gamma (ν + 3 / 2) fun m hm ↦ by
          have hre_eq := congrArg re hm
          simp only [add_re, div_ofNat_re, re_ofNat, neg_re, natCast_re] at hre_eq
          linarith [show -1 < ν.re from hν_mem, Nat.cast_nonneg (α := ℝ) m]).comp ν
          (differentiableAt_id.add_const _)).div_const _
      exact ((((differentiableAt_id.const_cpow
        (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hr.ne')))).const_mul (2 * a)).div
        ((differentiableAt_id.add_const (3 / 2 : ℂ)).const_cpow (Or.inl har_ne))
        hpow_ne).mul hG).differentiableWithinAt)
    (fun ν hν x hx ↦ by
      simpa [pow_one] using congrArg (ofReal : ℝ → ℂ)
        (Real.integral_rpow_mul_besselJ_mul_exp_neg_mul hν hx hr) |>.trans (by
        dsimp [rhs]
        rw [ofReal_mul, ofReal_div, ofReal_div, ofReal_mul, ofReal_mul,
          ofReal_cpow (by positivity : 0 ≤ 2 * r), ofReal_cpow (by positivity : 0 ≤ x ^ 2 + r ^ 2),
          ← Gamma_ofReal]
        push_cast; rfl)) hν ha
  simpa [rhs, pow_one] using h

end Complex

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

namespace Real

private lemma sqrt_mul_besselJ_neg_one_half {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    k ^ ((-1 / 2 : ℝ) + 1) * besselJ (-1 / 2) (r * k) = sqrt (2 / (π * r)) * cos (r * k) := by
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, besselJ_neg_one_half (mul_pos hr hk),
    ← sqrt_eq_rpow, ← mul_assoc, ← sqrt_mul hk.le]
  congr 2; field_simp [hk.ne', hr.ne', pi_ne_zero]

private lemma rpow_mul_besselJ_one_half {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    k ^ ((1 / 2 : ℝ) + 1) * besselJ (1 / 2) (r * k) = sqrt (2 / (π * r)) * (k * sin (r * k)) := by
  rw [rpow_add_one hk.ne', ← sqrt_eq_rpow, besselJ_one_half (mul_pos hr hk)]
  have hsq : sqrt k * sqrt (2 / (π * (r * k))) = sqrt (2 / (π * r)) := by
    rw [← sqrt_mul hk.le]; congr 1; field_simp [hk.ne', hr.ne', pi_ne_zero]
  calc sqrt k * k * (sqrt (2 / (π * (r * k))) * sin (r * k))
      = (sqrt k * sqrt (2 / (π * (r * k)))) * (k * sin (r * k)) := by ring
    _ = sqrt (2 / (π * r)) * (k * sin (r * k)) := by rw [hsq]

private lemma sqrt_two_mul_div_sqrt_pi {r : ℝ} (hr : 0 < r) :
    sqrt (2 * r) / sqrt π = sqrt (2 / (π * r)) * r := by
  rw [← sqrt_div (by positivity), show (2 * r) / π = (2 / (π * r)) * r ^ 2 by
    field_simp [pi_ne_zero, hr.ne'], sqrt_mul (by positivity), sqrt_sq hr.le]

private lemma integral_cos_hankel_lhs {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ ((-1 / 2 : ℝ) + 1) * besselJ (-1 / 2) (r * k) * g k =
      sqrt (2 / (π * r)) * ∫ k in Set.Ioi (0 : ℝ), cos (r * k) * g k := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ by
    rw [sqrt_mul_besselJ_neg_one_half hr hk]; ring

/-- Concrete `ν = -1 / 2` Gaussian witness recovering the Fourier cosine Gaussian integral
`∫_0^∞ cos (r k) exp (-a k^2) dk = √(π / a) / 2 * exp (-r^2 / (4 a))`. -/
theorem integral_cos_mul_exp_neg_mul_sq_of_hankel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), cos (r * k) * exp (-a * k ^ 2) =
      sqrt (π / a) / 2 * exp (-r ^ 2 / (4 * a)) := by
  have h := PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq
    (x := r) (t := a) (ν := -1 / 2) hr ha (by norm_num)
  have hr_pow : r ^ (-1 / 2 : ℝ) / (2 * a) ^ ((-1 / 2 : ℝ) + 1) =
      sqrt (2 / (π * r)) * (sqrt (π / a) / 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hr.le,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
      div_eq_mul_inv, ← sqrt_inv, ← sqrt_inv, ← sqrt_mul (by positivity),
      show r⁻¹ * (2 * a)⁻¹ = 2 / (π * r) * ((π / a) / 4) by
        field_simp [pi_ne_zero, hr.ne', ha.ne']; ring,
      sqrt_mul (by positivity), sqrt_div (by positivity : 0 ≤ π / a),
      show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
  rw [integral_cos_hankel_lhs hr, hr_pow, mul_assoc] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr (by positivity)).ne' h

/-- Concrete `ν = -1 / 2` exponential witness recovering the Laplace transform of cosine
`∫_0^∞ cos (r k) exp (-a k) dk = a / (a^2 + r^2)`. -/
theorem integral_cos_mul_exp_neg_mul_of_hankel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), cos (r * k) * exp (-a * k) = a / (a ^ 2 + r ^ 2) := by
  have h := integral_rpow_mul_besselJ_mul_exp_neg_mul (ν := -1 / 2) (a := a) (r := r)
    (by norm_num) ha hr
  have hr_rhs : 2 * a * (2 * r) ^ (-1 / 2 : ℝ) / (a ^ 2 + r ^ 2) ^ ((-1 / 2 : ℝ) + 3 / 2) *
      (Gamma ((-1 / 2 : ℝ) + 3 / 2) / sqrt π) = sqrt (2 / (π * r)) * (a / (a ^ 2 + r ^ 2)) := by
    rw [show (-1 / 2 : ℝ) + 3 / 2 = 1 by norm_num, rpow_one, Gamma_one,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg (by positivity), ← sqrt_eq_rpow]
    have h4 : (2 : ℝ) = sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    have hsq : 2 / (sqrt (2 * r) * sqrt π) = sqrt (2 / (π * r)) := by
      rw [← sqrt_mul (by positivity)]; nth_rw 1 [h4]; rw [← sqrt_div zero_le_four]
      congr 1; field_simp [pi_ne_zero, hr.ne']; ring
    rw [← hsq]; ring
  rw [integral_cos_hankel_lhs hr, hr_rhs] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr (by positivity)).ne' h

private lemma integral_sin_hankel_lhs {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ ((1 / 2 : ℝ) + 1) * besselJ (1 / 2) (r * k) * g k =
      sqrt (2 / (π * r)) * ∫ k in Set.Ioi (0 : ℝ), k * sin (r * k) * g k := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ by
    rw [rpow_mul_besselJ_one_half hr hk]; ring

/-- Concrete `ν = 1 / 2` exponential witness recovering
`∫_0^∞ k sin (r k) exp (-a k) dk = 2 a r / (a^2 + r^2)^2`. -/
theorem integral_mul_sin_mul_exp_neg_mul_of_hankel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), k * sin (r * k) * exp (-a * k) = 2 * a * r / (a ^ 2 + r ^ 2) ^ 2 := by
  have h := integral_rpow_mul_besselJ_mul_exp_neg_mul (ν := 1 / 2) (a := a) (r := r)
    (by norm_num) ha hr
  have hr_rhs : 2 * a * (2 * r) ^ (1 / 2 : ℝ) / (a ^ 2 + r ^ 2) ^ ((1 / 2 : ℝ) + 3 / 2) *
      (Gamma ((1 / 2 : ℝ) + 3 / 2) / sqrt π) =
      sqrt (2 / (π * r)) * (2 * a * r / (a ^ 2 + r ^ 2) ^ 2) := by
    rw [show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, rpow_two, Gamma_two, ← sqrt_eq_rpow]
    rw [show 2 * a * sqrt (2 * r) / (a ^ 2 + r ^ 2) ^ 2 * (1 / sqrt π) =
      (sqrt (2 * r) / sqrt π) * (2 * a / (a ^ 2 + r ^ 2) ^ 2) by ring,
      sqrt_two_mul_div_sqrt_pi hr]; ring
  rw [integral_sin_hankel_lhs hr, hr_rhs] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr (by positivity)).ne' h

/-- Concrete `ν = 1 / 2` derivative witness recovering
`∫_0^∞ k^2 sin (r k) exp (-a k) dk = 2 r (3 a^2 - r^2) / (a^2 + r^2)^3`. -/
theorem integral_mul_sq_sin_mul_exp_neg_mul_of_hankel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * sin (r * k) * exp (-a * k) =
      2 * r * (3 * a ^ 2 - r ^ 2) / (a ^ 2 + r ^ 2) ^ 3 := by
  have h := integral_rpow_add_two_mul_besselJ_mul_exp_neg_mul (ν := 1 / 2) (a := a) (r := r)
    (by norm_num) ha hr
  have hlhs : ∫ k in Set.Ioi (0 : ℝ), k ^ ((1 / 2 : ℝ) + 2) * besselJ (1 / 2) (r * k) *
        exp (-a * k) =
      sqrt (2 / (π * r)) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * sin (r * k) * exp (-a * k) := by
    have heq : ∫ k in Set.Ioi (0 : ℝ), k ^ ((1 / 2 : ℝ) + 2) * besselJ (1 / 2) (r * k) *
          exp (-a * k) =
        ∫ k in Set.Ioi (0 : ℝ), k ^ ((1 / 2 : ℝ) + 1) * besselJ (1 / 2) (r * k) *
          (k * exp (-a * k)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      rw [show (1 / 2 : ℝ) + 2 = ((1 / 2 : ℝ) + 1) + 1 by ring,
        rpow_add_one (mem_Ioi.mp hk).ne']; ring
    rw [heq, integral_sin_hankel_lhs hr]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hr_rhs : 2 * ((2 * (1 / 2 : ℝ) + 2) * a ^ 2 - r ^ 2) * (2 * r) ^ (1 / 2 : ℝ) /
      (a ^ 2 + r ^ 2) ^ ((1 / 2 : ℝ) + 5 / 2) * (Gamma ((1 / 2 : ℝ) + 3 / 2) / sqrt π) =
      sqrt (2 / (π * r)) * (2 * r * (3 * a ^ 2 - r ^ 2) / (a ^ 2 + r ^ 2) ^ 3) := by
    rw [show (1 / 2 : ℝ) + 5 / 2 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Gamma_two, ← sqrt_eq_rpow]
    rw [show 2 * ((2 * (1 / 2 : ℝ) + 2) * a ^ 2 - r ^ 2) * sqrt (2 * r) / (a ^ 2 + r ^ 2) ^ 3 *
        (1 / sqrt π) = (sqrt (2 * r) / sqrt π) * (2 * (3 * a ^ 2 - r ^ 2) / (a ^ 2 + r ^ 2) ^ 3)
      by ring, sqrt_two_mul_div_sqrt_pi hr]; ring
  rw [hlhs, hr_rhs] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr (by positivity)).ne' h

end Real

namespace Complex

/-- Sharpness witness at `a = 0`: when `a = 0`, `ν = -1 / 2`, `r = 1`, the Hankel integrand
reduces to `√(2 / π) * cos k`, which fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_cpow_mul_besselJ_cexp_zero :
    ¬ IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ ((-1 / 2 : ℂ) + 1) * besselJ (-1 / 2) (1 * k) *
      exp (-(0 : ℂ) * (k : ℂ))) (Set.Ioi 0) := by
  intro h
  have hre : IntegrableOn (fun k : ℝ ↦ Real.sqrt (2 / Real.pi) * Real.cos k) (Ioi 0) := by
    refine h.re.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    dsimp only [RCLike.re_to_complex]
    rw [neg_zero, zero_mul, exp_zero, mul_one,
      show ((-1 / 2 : ℂ) + 1) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← ofReal_cpow hk0.le, show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      show (1 : ℂ) * (k : ℂ) = ((1 * k : ℝ) : ℂ) by push_cast; rfl,
      ← Real.ofReal_besselJ_of_pos (-1 / 2) (by linarith), ← ofReal_mul, ofReal_re,
      show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num,
      Real.sqrt_mul_besselJ_neg_one_half one_pos hk0, one_mul, mul_one]
  have hcos : IntegrableOn Real.cos (Ioi 0) := by
    have hsqrt : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (hre.const_mul (Real.sqrt (2 / Real.pi))⁻¹).congr (Eventually.of_forall fun k ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul])
  let M : ℝ := ∫ k in Ioi (0 : ℝ), ‖Real.cos k‖
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (Real.pi / 6))
  let I : ℕ → Set ℝ := fun m ↦ Ioc (2 * Real.pi * ((m : ℝ) + 1))
    (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 3)
  have hI_disj : ∀ m n : ℕ, m ≠ n → Disjoint (I m) (I n) := fun m n hmn ↦ by
    have hlt {a b : ℕ} (hab : a < b) : Disjoint (I a) (I b) := disjoint_iff_forall_ne.mpr
      fun _ hx _ hy _ ↦ by
        have : (a : ℝ) + 1 + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast (by omega : a + 1 + 1 ≤ b + 1)
        dsimp [I] at hx hy; nlinarith [Real.pi_pos, hx.2, hy.1]
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hI_sub (m : ℕ) : I m ⊆ Ioi 0 := fun _ hx ↦ lt_trans (by positivity) hx.1
  have hcos_norm : IntegrableOn (fun k ↦ ‖Real.cos k‖) (Ioi 0) := hcos.norm
  have hI_le (m : ℕ) : Real.pi / 6 ≤ ∫ k in I m, ‖Real.cos k‖ := by
    have hcos_ge : ∀ k ∈ I m, (1 / 2 : ℝ) ≤ ‖Real.cos k‖ := fun k hk ↦ by
      dsimp [I] at hk; rw [Real.norm_eq_abs, show Real.cos k =
        Real.cos (k - 2 * Real.pi * ((m : ℝ) + 1)) by
        conv_lhs => rw [show k = (k - 2 * Real.pi * ((m : ℝ) + 1)) +
          ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_nat_mul_two_pi],
        ← Real.cos_pi_div_three]
      exact (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hk.1], by linarith [hk.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hk.2])).trans (le_abs_self _)
    have hvol : ∫ _ in I m, (1 / 2 : ℝ) = Real.pi / 6 := by
      simp only [I, one_div, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        subset_univ, inf_of_le_right, smul_eq_mul, Real.volume_real_Ioc, add_sub_cancel_left]
      rw [max_eq_left (by positivity)]; ring
    exact hvol.symm.trans_le (setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (hcos_norm.mono_set (hI_sub m)) measurableSet_Ioc hcos_ge)
  have hsum_le : ∑ m ∈ Finset.range N, ∫ k in I m, ‖Real.cos k‖ ≤ M := by
    rw [← integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
      (fun m _ n _ hmn ↦ hI_disj m n hmn) (fun m _ ↦ hcos_norm.mono_set (hI_sub m))]
    exact setIntegral_mono_set hcos_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Set.iUnion₂_subset fun m _ ↦ hI_sub m).eventuallySubset
  linarith [(div_lt_iff₀ (by positivity)).mp hN, show (N : ℝ) * (Real.pi / 6) ≤
    ∑ m ∈ Finset.range N, ∫ k in I m, ‖Real.cos k‖ from by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum fun m (_ : m ∈ Finset.range N) ↦ hI_le m]

private lemma not_integrableOn_of_norm_ge_inv {f : ℝ → ℂ}
    (hf_lower : ∃ δ > 0, ∃ c > 0, ∀ k ∈ Ioo (0 : ℝ) δ, c * k⁻¹ ≤ ‖f k‖) :
    ¬ IntegrableOn f (Set.Ioi 0) := by
  intro hf
  obtain ⟨δ, hδ, c, hc, hbd⟩ := hf_lower
  have hfn : IntegrableOn (fun k : ℝ ↦ ‖f k‖) (Ioi 0) := hf.norm
  have hinv_int : IntegrableOn (fun k : ℝ ↦ k⁻¹) (Ioo 0 δ) := by
    refine ((hfn.mono_set fun _ (hk : _ ∈ Ioo (0 : ℝ) δ) ↦ hk.1).const_mul c⁻¹).mono'
      ((ContinuousOn.inv₀ (s := Ioo (0 : ℝ) δ) continuousOn_id fun k hk ↦
        (mem_Ioo.mp hk).1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk.1)]
    exact (le_inv_mul_iff₀ hc).mpr (by simpa [mul_comm] using hbd k hk)
  have hpow : IntegrableOn (fun k : ℝ ↦ k ^ (-1 : ℝ)) (Ioo 0 δ) :=
    hinv_int.congr_fun (fun k _ ↦ (Real.rpow_neg_one k).symm) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ] at hpow
  linarith

private lemma exists_neg_one_add_I_lower_bound {g : ℝ → ℂ}
    (hg : ∃ c₀ > 0, ∃ δ > 0, ∀ k ∈ Ioo (0 : ℝ) δ, c₀ ≤ ‖g k‖) :
    ∃ δ > 0, ∃ c > 0, ∀ k ∈ Ioo (0 : ℝ) δ,
      c * k⁻¹ ≤ ‖(k : ℂ) ^ ((-1 + I) + 1) * besselJ (-1 + I) (1 * k) * g k‖ := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, hg_le⟩ := hg
  have hreg_ne : regularizedHGFun 0 {I} 0 ≠ 0 := by
    rw [regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
    exact inv_ne_zero (Gamma_ne_zero (s := I) fun m hm ↦ by
      have him := congrArg im hm; simp at him)
  set γ : ℝ := ‖regularizedHGFun 0 {I} 0‖ / 2 with hγ_def
  have hγ : 0 < γ := half_pos (norm_pos_iff.mpr hreg_ne)
  have hball : ∀ᶠ (k : ℝ) in 𝓝 0,
      ‖regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2) - regularizedHGFun 0 {I} 0‖ < γ :=
    ((((analyticAt_regularizedHGFun_zero _).continuousAt.comp (by fun_prop)).sub
      continuousAt_const).norm).eventually (gt_mem_nhds (by simpa using hγ))
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hball
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, 2 * γ * c₀, by positivity, fun k hk ↦ ?_⟩
  have hk0 : 0 < k := hk.1
  have hk_ball : ‖regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2) - regularizedHGFun 0 {I} 0‖ < γ :=
    hδ₁_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hk0]
                 exact hk.2.trans_le (min_le_right _ _))
  have hreg_ge : γ ≤ ‖regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2)‖ := by
    have htri := norm_add_le (regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2))
      (regularizedHGFun 0 {I} 0 - regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2))
    rw [add_sub_cancel, norm_sub_rev] at htri; linarith [hγ_def]
  rw [norm_mul, norm_mul, show ‖(k : ℂ) ^ ((-1 + I) + 1)‖ = 1 by
      rw [show (-1 + I) + 1 = I by ring, norm_cpow_eq_rpow_re_of_pos hk0]; simp,
    one_mul, show ‖besselJ (-1 + I) (1 * k)‖ =
      (2 * k⁻¹) * ‖regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2)‖ by
      rw [one_mul, besselJ_def, norm_mul, show (k : ℂ) / 2 = ((k / 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (half_pos hk0), show (-1 + I).re = -1 by simp,
        show (-1 + I) + 1 = I by ring, Real.rpow_neg_one, inv_div, div_eq_mul_inv]]
  calc 2 * γ * c₀ * k⁻¹ = 2 * k⁻¹ * γ * c₀ := by ring
    _ ≤ 2 * k⁻¹ * ‖regularizedHGFun 0 {I} (-((k : ℂ) / 2) ^ 2)‖ * ‖g k‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hreg_ge (by positivity))
          (hg_le k ⟨hk0, hk.2.trans_le (min_le_left _ _)⟩) hc₀.le (by positivity)

/-- Boundary sharpness witness (`ν.re = -1`): at `ν = -1 + I`, `a = 1`, `r = 1`, the Gaussian
Hankel integrand blows up like `k⁻¹` near `0` and fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_cpow_mul_besselJ_neg_one_add_I_cexp_neg_sq :
    ¬ IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ ((-1 + I) + 1) * besselJ (-1 + I) (1 * k) *
      exp (-(1 : ℂ) * (k ^ 2 : ℂ))) (Set.Ioi 0) := by
  refine not_integrableOn_of_norm_ge_inv (exists_neg_one_add_I_lower_bound
    ⟨Real.exp (-1), Real.exp_pos _, 1, one_pos, fun k hk ↦ ?_⟩)
  rw [show -(1 : ℂ) * (k ^ 2 : ℂ) = -(1 : ℂ) * (k : ℂ) ^ 2 by rfl,
    norm_cexp_neg_mul_pow (1 : ℂ) 2 k, one_re, Nat.cast_ofNat, Real.rpow_two]
  exact Real.exp_le_exp.mpr (by nlinarith [hk.1, hk.2])

/-- Boundary sharpness witness (`ν.re = -1`): at `ν = -1 + I`, `a = 1`, `r = 1`, the exponential
Hankel integrand blows up like `k⁻¹` near `0` and fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_cpow_mul_besselJ_neg_one_add_I_cexp_neg :
    ¬ IntegrableOn (fun k : ℝ ↦ (k : ℂ) ^ ((-1 + I) + 1) * besselJ (-1 + I) (1 * k) *
      exp (-(1 : ℂ) * (k : ℂ))) (Set.Ioi 0) := by
  refine not_integrableOn_of_norm_ge_inv (exists_neg_one_add_I_lower_bound
    ⟨Real.exp (-1), Real.exp_pos _, 1, one_pos, fun k hk ↦ ?_⟩)
  rw [show -(1 : ℂ) * (k : ℂ) = -(1 : ℂ) * (k : ℂ) ^ 1 by ring,
    norm_cexp_neg_mul_pow (1 : ℂ) 1 k, one_re, Nat.cast_one, Real.rpow_one]
  exact Real.exp_le_exp.mpr (by linarith [hk.1, hk.2])

/-- Boundary formula failure at `ν = -1`: at `ν = -1`, `a = 1`, `r = 1`, the integrand is
integrable (since `J_{-1}(k) = -J_1(k)`), yet the Gaussian Hankel formula fails:
`∫_0^∞ J_{-1}(k) exp (-k^2) dk = exp (-1 / 4) - 1 ≠ exp (-1 / 4)`. -/
theorem integral_cpow_mul_besselJ_mul_cexp_neg_mul_sq_neg_one_ne :
    ∫ k in Set.Ioi (0 : ℝ), (k : ℂ) ^ ((-1 : ℂ) + 1) * besselJ (-1) (1 * k) *
        exp (-(1 : ℂ) * (k ^ 2 : ℂ)) ≠
      (1 : ℂ) ^ (-1 : ℂ) / (2 * (1 : ℂ)) ^ ((-1 : ℂ) + 1) * exp (-((1 ^ 2 : ℂ) / (4 * 1))) := by
  have hJ1_cont : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
  have hJ0_cont : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hint_pos : IntegrableOn (fun k : ℝ ↦ Real.besselJ 1 k * Real.exp (-k ^ 2)) (Ioi 0) := by
    have hc1 : Continuous (fun k : ℝ ↦ Real.besselJ 1 k * Real.exp (-k ^ 2)) :=
      hJ1_cont.mul (Real.continuous_exp.comp (continuous_pow 2).neg)
    have h1inf : IntegrableOn (fun k : ℝ ↦ Real.besselJ 1 k * Real.exp (-k ^ 2)) (Ioi 1) := by
      refine (((PaperLib.Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq
        (x := 1) (t := 1) (ν := 1) one_pos one_pos (by norm_num)).mono_set
        fun _ hx ↦ lt_trans zero_lt_one hx).norm).mono'
        hc1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := zero_lt_one.trans (mem_Ioi.mp hk)
      simp_rw [Real.norm_eq_abs]
      calc |Real.besselJ 1 k * Real.exp (-k ^ 2)|
          = 1 * (|Real.besselJ 1 k| * Real.exp (-k ^ 2)) := by
              rw [one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ k ^ (1 + 1 : ℝ) * (|Real.besselJ 1 k| * Real.exp (-k ^ 2)) :=
              mul_le_mul_of_nonneg_right (Real.one_le_rpow (mem_Ioi.mp hk).le (by norm_num))
                (by positivity)
        _ = |k ^ (1 + 1 : ℝ) * Real.besselJ 1 (1 * k) * Real.exp (-1 * k ^ 2)| := by
              rw [one_mul, neg_one_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _),
                abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ((hc1.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).union h1inf
  have hgauss0 := PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq
    (x := 1) (t := 1) (ν := 0) one_pos one_pos (by norm_num)
  have hint_0 : IntegrableOn (fun k : ℝ ↦ -2 * k * Real.besselJ 0 k * Real.exp (-k ^ 2)) (Ioi 0) :=
    ((PaperLib.Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq (x := 1) (t := 1) (ν := 0)
      one_pos one_pos (by norm_num)).const_mul (-2)).congr (ae_of_all _ fun k ↦ by
        dsimp only; simp only [zero_add, Real.rpow_one, one_mul, neg_one_mul]; ring)
  have hftc (R : ℝ) (hR : 0 ≤ R) :
      ∫ k in (0 : ℝ)..R, (-Real.besselJ 1 k * Real.exp (-k ^ 2) +
          (-2 * k * Real.besselJ 0 k * Real.exp (-k ^ 2))) =
        Real.besselJ 0 R * Real.exp (-R ^ 2) - 1 := by
    have hd : ∀ k ∈ Ioo 0 R, HasDerivAt (fun t : ℝ ↦ Real.besselJ 0 t * Real.exp (-t ^ 2))
        (-Real.besselJ 1 k * Real.exp (-k ^ 2) +
          (-2 * k * Real.besselJ 0 k * Real.exp (-k ^ 2))) k := fun k hk ↦ by
      have hdJ : HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 k) k := by
        simpa using Real.hasDerivAt_besselJ 0 hk.1
      have hdE : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * k * Real.exp (-k ^ 2)) k := by
        convert ((hasDerivAt_pow 2 k).neg).exp using 1; simp only [Pi.neg_apply]; ring
      exact (hdJ.mul hdE).congr_deriv (by ring)
    simpa [Real.besselJ_zero_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      (hJ0_cont.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).continuousOn hd
      (((hJ1_cont.neg.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).add
        (((continuous_const.mul continuous_id).mul hJ0_cont).mul
          (Real.continuous_exp.comp (continuous_pow 2).neg))).intervalIntegrable 0 R)
  have htend_rhs :
      Tendsto (fun R : ℝ ↦ Real.besselJ 0 R * Real.exp (-R ^ 2) - 1) atTop (𝓝 (-1)) := by
    have hprod0 : Tendsto (fun R : ℝ ↦ Real.besselJ 0 R * Real.exp (-R ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (by simpa using Real.abs_besselJ_int_le_one 0 R))
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop two_ne_zero)))
    simpa using hprod0.sub_const 1
  have hneg_pos : IntegrableOn (fun k : ℝ ↦ -Real.besselJ 1 k * Real.exp (-k ^ 2)) (Ioi 0) :=
    hint_pos.neg.congr (ae_of_all _ fun k ↦ by dsimp only [Pi.neg_apply]; ring)
  have hval := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (hneg_pos.add hint_0) tendsto_id)
    (htend_rhs.congr' (eventually_ge_atTop 0 |>.mono fun R hR ↦ (hftc R hR).symm))
  dsimp only [Pi.add_apply] at hval
  have h0_val : ∫ k in Ioi (0 : ℝ), (-2 * k * Real.besselJ 0 k * Real.exp (-k ^ 2)) =
      -Real.exp (-1 / 4) := by
    rw [show (fun k : ℝ ↦ -2 * k * Real.besselJ 0 k * Real.exp (-k ^ 2)) =
        fun k ↦ (-2 : ℝ) * (k * Real.besselJ 0 k * Real.exp (-k ^ 2)) from funext fun _ ↦ by ring,
      integral_const_mul]
    simp only [zero_add, Real.rpow_one, Real.rpow_zero, one_div, one_pow, one_mul, mul_one,
      neg_one_mul] at hgauss0
    rw [hgauss0]; ring
  have hneg1_val : ∫ k in Ioi (0 : ℝ), -Real.besselJ 1 k * Real.exp (-k ^ 2) =
      Real.exp (-1 / 4) - 1 := by
    have hadd := integral_add hneg_pos hint_0; linarith
  have hcongr : ∫ k in Set.Ioi (0 : ℝ), (k : ℂ) ^ ((-1 : ℂ) + 1) * besselJ (-1) (1 * k) *
        exp (-(1 : ℂ) * (k ^ 2 : ℂ)) =
      ∫ k in Set.Ioi (0 : ℝ), ((-Real.besselJ 1 k * Real.exp (-k ^ 2) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    rw [neg_add_cancel, cpow_zero, one_mul, one_mul,
      show (-1 : ℂ) = ((-(1 : ℤ) : ℤ) : ℂ) by norm_num, Int.cast_neg, besselJ_neg_int 1 k,
      zpow_one, Int.cast_one, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ← Real.ofReal_besselJ_of_pos 1 (mem_Ioi.mp hk), ofReal_one,
      show -(1 : ℂ) * (k : ℂ) ^ 2 = ((-k ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp]
    push_cast; ring
  rw [hcongr.trans ((integral_ofReal (𝕜 := ℂ) (f := fun k : ℝ ↦ -Real.besselJ 1 k *
    Real.exp (-k ^ 2)) (μ := volume.restrict (Ioi 0))).trans (congrArg ofReal hneg1_val)),
    show (1 : ℂ) ^ (-1 : ℂ) / (2 * (1 : ℂ)) ^ ((-1 : ℂ) + 1) *
      exp (-((1 ^ 2 : ℂ) / (4 * 1))) = ((Real.exp (-1 / 4) : ℝ) : ℂ) by
      rw [one_cpow, neg_add_cancel, cpow_zero, div_one, one_mul,
        show -((1 ^ 2 : ℂ) / (4 * 1)) = ((-1 / 4 : ℝ) : ℂ) by push_cast; norm_num, ← ofReal_exp]]
  intro heq; have hre := congrArg re heq; simp only [ofReal_re] at hre; linarith
end Complex
