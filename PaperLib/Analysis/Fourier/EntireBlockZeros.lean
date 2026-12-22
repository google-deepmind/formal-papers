module

public import PaperLib.Analysis.Nevanlinna.PoissonJensen

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Vanishing of Exponential-Type Entire Functions on Integer Blocks

This module establishes quantitative Poisson–Jensen and Blaschke-factor estimates on shifted disks
and proves a uniqueness theorem for entire functions of exponential type strictly less than `π`:
if `f : ℂ → ℂ` is entire, satisfies `‖f z‖ ≤ C * Real.exp (σ * |z.im|)` for some `0 ≤ σ < π`,
and vanishes on integer intervals `[A_m, B_m) ∩ ℕ` with `A_m → ∞` and `log A_m / log B_m → 0`,
then `f = 0`.

The argument translates a hypothetical non-zero value `f x₀ ≠ 0` (`x₀ ∈ ℝ`) near the boundary of
a large disk `B(x₀ + a, R)` with `R - a ∈ (1, 2)` avoiding zeros of `f` on the boundary circle,
combines an exact formula for the planar Poisson integral of `|ζ.im|` on `∂B(0, R)` evaluated
at `-a` with a Blaschke lower bound over the real block zeros in `[A_m, B_m)`, and compares the
leading `log R` asymptotics.

## Main declarations

* `ValueDistribution.planarPoissonIntegral_abs_im_eq`,
  `ValueDistribution.planarPoissonIntegral_abs_im_le`: exact evaluation and upper bound for the
  planar Poisson integral of `ζ ↦ |ζ.im|` on `B(0, R)` at `-a` (`0 < a < R`).
* `ValueDistribution.neg_log_norm_blaschkeFactor_real_ge`: lower bound for
  `-Real.log ‖blaschkeFactor R (t - a) (-a)‖` along real zeros `t ∈ (0, δ * R]`.
* `Complex.entire_eq_zero_of_expType_lt_pi_of_block_zeros`: uniqueness for entire functions of
  exponential type `< π` vanishing on super-logarithmically long integer blocks.
* `Complex.exists_entire_expType_pi_vanishing_on_int`,
  `Complex.exists_entire_expType_half_pi_vanishing_on_even`: sharpness witnesses showing that the
  threshold `σ < π` is sharp (`sin (π z)`) and that exponential type `π / 2 < π` admits
  non-zero functions vanishing on `2ℤ` (`sin (π z / 2)`).

## References

* Nir Lev, *Completeness of uniformly discrete translates in $L^p(\mathbb{R})$*,
  arXiv:2401.15588 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace ValueDistribution

/-! ### Section 1: Planar Poisson Integral of `|ζ.im|` and Real Blaschke Lower Bounds -/

private lemma planarPoissonIntegral_abs_im_integrand_eq {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (θ : ℝ) :
    poissonKernel 0 ((-a : ℝ) : ℂ) ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        |((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im| =
      (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ) := by
  rw [poissonKernel_def]
  have hnorm_z : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_w : ‖((-a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ha]
  have hnorm_sub_sq :
      ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((-a : ℝ) : ℂ)‖ ^ 2 =
        R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ := by
    have hre :
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((-a : ℝ) : ℂ)).re =
          R * Real.cos θ + a := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him :
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((-a : ℝ) : ℂ)).im =
          R * Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  have him_eq :
      |((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im| = R * |Real.sin θ| := by
    simp [Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos hR]
  rw [sub_zero, sub_zero, hnorm_z, hnorm_w, hnorm_sub_sq, him_eq]
  ring

private lemma hasDerivAt_poisson_abs_im_antideriv {R a : ℝ} (ha : 0 < a) (haR : a < R)
    (hden : ∀ θ : ℝ, 0 < R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -((R ^ 2 - a ^ 2) / (2 * a)) *
        Real.log (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos t))
      ((R ^ 2 - a ^ 2) * R * Real.sin θ / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) θ := by
  have h1 :
      HasDerivAt (fun t : ℝ ↦ R ^ 2 + a ^ 2 + 2 * R * a * Real.cos t)
        (2 * R * a * (-Real.sin θ)) θ := by
    simpa using ((Real.hasDerivAt_cos θ).const_mul (2 * R * a)).const_add (R ^ 2 + a ^ 2)
  have h2 :
      HasDerivAt (fun t : ℝ ↦ Real.log (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos t))
        ((2 * R * a * (-Real.sin θ)) / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) θ :=
    h1.log (hden θ).ne'
  convert h2.const_mul (-((R ^ 2 - a ^ 2) / (2 * a))) using 1
  have hRa : 0 < R - a := sub_pos.mpr haR
  field_simp [ha.ne', (hden θ).ne']

/-- Exact closed-form evaluation of the planar Poisson integral of `ζ ↦ |ζ.im|` on the disk
`B(0, R)` at `-a` for `0 < a < R`:
`planarPoissonIntegral (fun ζ ↦ |ζ.im|) 0 R (-a) =`
`(1 / π) * ((R ^ 2 - a ^ 2) / a) * log ((R + a) / (R - a))`. -/
theorem planarPoissonIntegral_abs_im_eq {R a : ℝ} (ha : 0 < a) (haR : a < R) :
    TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ |ζ.im|) 0 R ((-a : ℝ) : ℂ) =
      (1 / Real.pi) * ((R ^ 2 - a ^ 2) / a) * Real.log ((R + a) / (R - a)) := by
  have hR : 0 < R := ha.trans haR
  have hd : 0 < R - a := sub_pos.mpr haR
  have hsum : 0 < R + a := add_pos hR ha
  rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def]
  simp only [smul_eq_mul, circleMap, zero_add, Pi.mul_apply]
  have hkern : ∀ θ : ℝ,
      poissonKernel 0 ((-a : ℝ) : ℂ) ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        |((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im| =
      (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ) :=
    planarPoissonIntegral_abs_im_integrand_eq hR ha
  simp_rw [hkern]
  have hden_pos : ∀ θ : ℝ, 0 < R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ := fun θ ↦ by
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hge : (R - a) ^ 2 ≤ R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ := by
      nlinarith [mul_nonneg hR.le ha.le]
    have hsq : 0 < (R - a) ^ 2 := sq_pos_of_pos hd
    linarith
  have hcont_g : Continuous fun θ : ℝ ↦
      (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ) := by
    refine Continuous.div ?_ ?_ fun θ ↦ (hden_pos θ).ne'
    · fun_prop
    · fun_prop
  have hcont_s : Continuous fun θ : ℝ ↦
      (R ^ 2 - a ^ 2) * R * Real.sin θ / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ) := by
    refine Continuous.div ?_ ?_ fun θ ↦ (hden_pos θ).ne'
    · fun_prop
    · fun_prop
  have hsplit :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) =
      (∫ θ in (0 : ℝ)..Real.pi,
        (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) +
      (∫ θ in Real.pi..2 * Real.pi,
        (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 Real.pi)
      (hcont_g.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hbot : R ^ 2 + a ^ 2 + 2 * R * a * (-1) = (R - a) ^ 2 := by ring
  have htop : R ^ 2 + a ^ 2 + 2 * R * a * 1 = (R + a) ^ 2 := by ring
  have hI1 :
      (∫ θ in (0 : ℝ)..Real.pi,
        (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) =
      ((R ^ 2 - a ^ 2) / a) * Real.log ((R + a) / (R - a)) := by
    have hcongr : Set.EqOn
        (fun θ ↦ (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ))
        (fun θ ↦ (R ^ 2 - a ^ 2) * R * Real.sin θ / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ))
        (Set.uIcc 0 Real.pi) := by
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hasDerivAt_poisson_abs_im_antideriv ha haR hden_pos θ)
        (hcont_s.intervalIntegrable 0 Real.pi)]
    rw [Real.cos_pi, Real.cos_zero, hbot, htop, Real.log_pow, Real.log_pow,
      Real.log_div hsum.ne' hd.ne']
    push_cast
    ring
  have hI2 :
      (∫ θ in Real.pi..2 * Real.pi,
        (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)) =
      ((R ^ 2 - a ^ 2) / a) * Real.log ((R + a) / (R - a)) := by
    have hcongr : Set.EqOn
        (fun θ ↦ (R ^ 2 - a ^ 2) * R * |Real.sin θ| / (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ))
        (fun θ ↦ -((R ^ 2 - a ^ 2) * R * Real.sin θ /
          (R ^ 2 + a ^ 2 + 2 * R * a * Real.cos θ)))
        (Set.uIcc Real.pi (2 * Real.pi)) := by
      intro θ hθ
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsin_nonpos : Real.sin θ ≤ 0 := by
        have h1 : θ - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h2 := Real.sin_nonneg_of_mem_Icc h1
        rw [Real.sin_sub_pi] at h2
        linarith
      rw [abs_of_nonpos hsin_nonpos]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hasDerivAt_poisson_abs_im_antideriv ha haR hden_pos θ)
        (hcont_s.intervalIntegrable Real.pi (2 * Real.pi))]
    rw [Real.cos_two_pi, Real.cos_pi, hbot, htop, Real.log_pow, Real.log_pow,
      Real.log_div hsum.ne' hd.ne']
    push_cast
    ring
  rw [hsplit, hI1, hI2]
  field_simp [Real.pi_ne_zero]
  ring

/-- Upper bound for the planar Poisson integral of `ζ ↦ |ζ.im|` on `B(0, R)` at `-a` when
`0 < a < R` and `1 ≤ R - a`. -/
theorem planarPoissonIntegral_abs_im_le {R a : ℝ}
    (ha : 0 < a) (haR : a < R) (hd : 1 ≤ R - a) :
    TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ |ζ.im|) 0 R ((-a : ℝ) : ℂ) ≤
      (R - a) * ((1 / Real.pi) * ((R + a) / a) * Real.log (2 * R)) := by
  rw [planarPoissonIntegral_abs_im_eq ha haR]
  have hd_pos : 0 < R - a := sub_pos.mpr haR
  have hsum_pos : 0 < R + a := by linarith
  have hratio_pos : 0 < (R + a) / (R - a) := div_pos hsum_pos hd_pos
  have hratio_le : (R + a) / (R - a) ≤ 2 * R := by
    calc (R + a) / (R - a) ≤ (R + a) / 1 := div_le_div_of_nonneg_left hsum_pos.le zero_lt_one hd
      _ = R + a := div_one _
      _ ≤ 2 * R := by linarith
  have hlog_le : Real.log ((R + a) / (R - a)) ≤ Real.log (2 * R) :=
    Real.log_le_log hratio_pos hratio_le
  have hpref_nonneg : 0 ≤ (1 / Real.pi) * ((R ^ 2 - a ^ 2) / a) := by
    have hsq : 0 ≤ R ^ 2 - a ^ 2 := by nlinarith
    positivity
  calc (1 / Real.pi) * ((R ^ 2 - a ^ 2) / a) * Real.log ((R + a) / (R - a))
      ≤ (1 / Real.pi) * ((R ^ 2 - a ^ 2) / a) * Real.log (2 * R) :=
        mul_le_mul_of_nonneg_left hlog_le hpref_nonneg
    _ = (R - a) * ((1 / Real.pi) * ((R + a) / a) * Real.log (2 * R)) := by ring

/-- Lower bound for `-Real.log ‖blaschkeFactor R (t - a) (-a)‖` along real zeros `0 < t ≤ δ * R`
when `0 < a < R`, `R - a ≤ 2`, and `0 ≤ 2 - δ - 2 / R`. -/
theorem neg_log_norm_blaschkeFactor_real_ge {R a t δ : ℝ}
    (ha : 0 < a) (haR : a < R) (hd2 : R - a ≤ 2) (ht0 : 0 < t) (ht2 : t ≤ δ * R)
    (hpos : 0 ≤ 2 - δ - 2 / R) :
    (R - a) * (2 - δ - 2 / R) / (t + 4) ≤
      -Real.log ‖blaschkeFactor R ((t - a : ℝ) : ℂ) ((-a : ℝ) : ℂ)‖ := by
  have hR : 0 < R := ha.trans haR
  have hd_pos : 0 < R - a := sub_pos.mpr haR
  set d : ℝ := R - a
  have hnum_eq : (R : ℂ) * (((-a : ℝ) : ℂ) - ((t - a : ℝ) : ℂ)) = ((-(R * t) : ℝ) : ℂ) := by
    push_cast; ring
  have hden_val : R ^ 2 - (t - a) * (-a) = R * t + d * (R + a - t) := by
    dsimp [d]; ring
  have hRa_sub_t : R * (2 - δ - 2 / R) ≤ R + a - t := by
    have h2R : R * (2 / R) = 2 := mul_div_cancel₀ 2 hR.ne'
    have hlin : R * (2 - δ - 2 / R) = 2 * R - δ * R - 2 := by
      calc R * (2 - δ - 2 / R) = 2 * R - δ * R - R * (2 / R) := by ring
        _ = 2 * R - δ * R - 2 := by rw [h2R]
    have ha_ge : R - 2 ≤ a := by linarith
    linarith
  have hRa_sub_t_nonneg : 0 ≤ R + a - t := by
    have hmul : 0 ≤ R * (2 - δ - 2 / R) := mul_nonneg hR.le hpos
    linarith
  have hden_pos : 0 < R ^ 2 - (t - a) * (-a) := by
    rw [hden_val]
    have hRt_pos : 0 < R * t := mul_pos hR ht0
    linarith [mul_nonneg hd_pos.le hRa_sub_t_nonneg]
  have hden_eq :
      (R : ℂ) ^ 2 - starRingEnd ℂ ((t - a : ℝ) : ℂ) * ((-a : ℝ) : ℂ) =
        ((R ^ 2 - (t - a) * (-a) : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  have hbf_norm :
      ‖blaschkeFactor R ((t - a : ℝ) : ℂ) ((-a : ℝ) : ℂ)‖ =
        (R * t) / (R ^ 2 - (t - a) * (-a)) := by
    rw [blaschkeFactor_def, hnum_eq, hden_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos hR ht0),
      abs_of_pos hden_pos]
  rw [hbf_norm, Real.log_div (mul_pos hR ht0).ne' hden_pos.ne', neg_sub,
    ← Real.log_div hden_pos.ne' (mul_pos hR ht0).ne']
  have hlog_ge :
      1 - (R * t) / (R ^ 2 - (t - a) * (-a)) ≤
        Real.log ((R ^ 2 - (t - a) * (-a)) / (R * t)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hden_pos (mul_pos hR ht0))
    simpa [inv_div] using h1
  have hsub_ge :
      d * R * (2 - δ - 2 / R) ≤ (R ^ 2 - (t - a) * (-a)) - R * t := by
    rw [hden_val]
    have hmul := mul_le_mul_of_nonneg_left hRa_sub_t hd_pos.le
    linarith
  have hsub_nonneg : 0 ≤ (R ^ 2 - (t - a) * (-a)) - R * t :=
    (mul_nonneg (mul_nonneg hd_pos.le hR.le) hpos).trans hsub_ge
  have hden_le : R ^ 2 - (t - a) * (-a) ≤ R * (t + 4) := by
    rw [hden_val]
    have hRa_lt : R + a - t ≤ 2 * R := by linarith
    have hd_mul : d * (R + a - t) ≤ 2 * (2 * R) :=
      mul_le_mul hd2 hRa_lt hRa_sub_t_nonneg zero_le_two
    linarith
  have hfrac_ge :
      d * (2 - δ - 2 / R) / (t + 4) ≤ 1 - (R * t) / (R ^ 2 - (t - a) * (-a)) := by
    rw [one_sub_div hden_pos.ne']
    calc d * (2 - δ - 2 / R) / (t + 4)
        = (d * R * (2 - δ - 2 / R)) / (R * (t + 4)) := by
          field_simp [hR.ne', (by linarith : t + 4 ≠ 0)]
      _ ≤ ((R ^ 2 - (t - a) * (-a)) - R * t) / (R * (t + 4)) :=
          div_le_div_of_nonneg_right hsub_ge (by positivity)
      _ ≤ ((R ^ 2 - (t - a) * (-a)) - R * t) / (R ^ 2 - (t - a) * (-a)) :=
          div_le_div_of_nonneg_left hsub_nonneg hden_pos hden_le
  exact hfrac_ge.trans hlog_ge

end ValueDistribution

namespace Complex

/-! ### Section 2: Uniqueness for Exponential-Type Entire Functions Vanishing on Integer Blocks -/

private lemma exists_real_ne_zero_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) : ∃ x₀ : ℝ, f (x₀ : ℂ) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ z : ℂ, f z = 0 := by
    intro z
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVo, h0V, hVU⟩ := hU
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVo 0 h0V
      refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hr_sub ?_, ?_⟩, hall (r / 2)⟩
      · simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos hr_pos]
          using half_lt_self hr_pos
      · exact Complex.ofReal_ne_zero.mpr (half_pos hr_pos).ne'
    have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
    exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ z)
  exact hne (funext hzero)

private lemma sum_Ico_log_telescope (g : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (g (n + 1) - g n) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma sum_inv_add_four_ge_log_sub {x₀ : ℝ} {A B : ℕ} (hAB : A < B)
    (hAx : x₀ + 4 ≤ (A : ℝ)) :
    Real.log ((B : ℝ) - x₀ + 4) - Real.log ((A : ℝ) - x₀ + 4) ≤
      ∑ n ∈ Finset.Ico A B, ((n : ℝ) - x₀ + 4)⁻¹ := by
  have hstep : ∀ n ∈ Finset.Ico A B,
      Real.log (((n + 1 : ℕ) : ℝ) - x₀ + 4) - Real.log ((n : ℝ) - x₀ + 4) ≤
        ((n : ℝ) - x₀ + 4)⁻¹ := by
    intro n hn
    have hnA : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hu_pos : 0 < (n : ℝ) - x₀ + 4 := by linarith
    have hu1_pos : 0 < ((n + 1 : ℕ) : ℝ) - x₀ + 4 := by push_cast; linarith
    rw [← Real.log_div hu1_pos.ne' hu_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hu1_pos hu_pos)
    have hsub : (((n + 1 : ℕ) : ℝ) - x₀ + 4) / ((n : ℝ) - x₀ + 4) - 1 =
        ((n : ℝ) - x₀ + 4)⁻¹ := by
      push_cast
      field_simp [hu_pos.ne']
      ring
    rwa [hsub] at hle
  have hsum_le :
      ∑ n ∈ Finset.Ico A B,
        (Real.log (((n + 1 : ℕ) : ℝ) - x₀ + 4) - Real.log ((n : ℝ) - x₀ + 4)) ≤
      ∑ n ∈ Finset.Ico A B, ((n : ℝ) - x₀ + 4)⁻¹ :=
    Finset.sum_le_sum hstep
  have htele := sum_Ico_log_telescope (fun n : ℕ ↦ Real.log ((n : ℝ) - x₀ + 4)) A B hAB.le
  rwa [htele] at hsum_le

private lemma exists_small_eps_gap {σ δ : ℝ} (hgap : 2 * σ / Real.pi < 2 - δ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
      (σ / Real.pi) * (2 + ε₁) * (1 + ε₁) + ε₁ < (2 - δ - ε₁) * (1 - ε₁) := by
  let g : ℝ → ℝ := fun x ↦
    (2 - δ - x) * (1 - x) - ((σ / Real.pi) * (2 + x) * (1 + x) + x)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : 0 < g 0 := by
    dsimp [g]
    have h2 : 2 * (σ / Real.pi) < 2 - δ := by
      calc 2 * (σ / Real.pi) = 2 * σ / Real.pi := by ring
        _ < 2 - δ := hgap
    linarith
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < g x :=
    (hg_cont.continuousAt.tendsto (isOpen_Ioi.mem_nhds hg0))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨min (r / 2) (1 / 4), lt_min (half_pos hr_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hdist : dist (min (r / 2) (1 / 4)) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr_pos) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hg_pos := hr hdist
  dsimp [g] at hg_pos
  linarith

private lemma eventually_block_asymptotic_bounds
    {x₀ δ ε₁ C fx₀_norm : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hε₁ : 0 < ε₁)
    {A B : ℕ → ℕ}
    (hAB : ∀ m : ℕ, A m < B m)
    (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log (A m : ℝ) / Real.log (B m : ℝ))
      Filter.atTop (𝓝 0)) :
    ∃ m : ℕ,
      x₀ + 10 ≤ (A m : ℝ) ∧
      A m < B m ∧
      let R₀ : ℝ := ((B m : ℝ) - x₀) / δ
      100 ≤ R₀ ∧
      10 * |x₀| + 100 ≤ (B m : ℝ) ∧
      2 / R₀ ≤ ε₁ ∧
      2 / (R₀ - 1) ≤ ε₁ ∧
      Real.log 2 / Real.log R₀ ≤ ε₁ ∧
      (|Real.log C| + |Real.log fx₀_norm|) / Real.log R₀ ≤ ε₁ ∧
      1 - ε₁ ≤
        (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log (R₀ + 1) := by
  let R₀ : ℕ → ℝ := fun m ↦ ((B m : ℝ) - x₀) / δ
  have hB : Filter.Tendsto B Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ (hAB m).le) hA
  have hB_real : Filter.Tendsto (fun m : ℕ ↦ (B m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hB
  have hA_real : Filter.Tendsto (fun m : ℕ ↦ (A m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hR₀_top : Filter.Tendsto R₀ Filter.atTop Filter.atTop := by
    have hsub : Filter.Tendsto (fun m : ℕ ↦ (B m : ℝ) - x₀) Filter.atTop Filter.atTop :=
      hB_real.atTop_add tendsto_const_nhds
    exact hsub.atTop_div_const hδ0
  have hlogR₀_top : Filter.Tendsto (fun m : ℕ ↦ Real.log (R₀ m)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hR₀_top
  have hlogB_top : Filter.Tendsto (fun m : ℕ ↦ Real.log (B m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hB_real
  have hinv_R₀ : Filter.Tendsto (fun m : ℕ ↦ 2 / R₀ m) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR₀_top
  have hinv_R₀1 : Filter.Tendsto (fun m : ℕ ↦ 2 / (R₀ m - 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hR₀_top.atTop_add tendsto_const_nhds)
  have hinv_log2 : Filter.Tendsto (fun m : ℕ ↦ Real.log 2 / Real.log (R₀ m)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogR₀_top
  have hinv_const :
      Filter.Tendsto (fun m : ℕ ↦ (|Real.log C| + |Real.log fx₀_norm|) / Real.log (R₀ m))
        Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogR₀_top
  have hratio_B :
      Filter.Tendsto (fun m : ℕ ↦ Real.log ((B m : ℝ) - x₀ + 4) / Real.log (R₀ m + 1))
        Filter.atTop (𝓝 1) := by
    have hlogB_ne : ∀ᶠ m in Filter.atTop, Real.log (B m : ℝ) ≠ 0 :=
      (hlogB_top.eventually_gt_atTop 1).mono fun m hm ↦ (zero_lt_one.trans hm).ne'
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ Real.log ((B m : ℝ) - x₀ + 4) / Real.log (B m : ℝ))
        Filter.atTop (𝓝 1) := by
      have harg : Filter.Tendsto (fun m : ℕ ↦ ((B m : ℝ) - x₀ + 4) / (B m : ℝ))
          Filter.atTop (𝓝 1) := by
        have hsub : Filter.Tendsto (fun m : ℕ ↦ (-x₀ + 4) / (B m : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hB_real
        have hsum : Filter.Tendsto (fun m : ℕ ↦ 1 + (-x₀ + 4) / (B m : ℝ)) Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hsub
        refine hsum.congr' ((hB_real.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
        have hBne : (B m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < B m).ne'
        field_simp [hBne]
        ring
      have hlog_one : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (((B m : ℝ) - x₀ + 4) / (B m : ℝ))) Filter.atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      have hlog_arg : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (((B m : ℝ) - x₀ + 4) / (B m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 0) :=
        hlog_one.div_atTop hlogB_top
      have hsum : Filter.Tendsto
          (fun m : ℕ ↦ 1 + Real.log (((B m : ℝ) - x₀ + 4) / (B m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hlog_arg
      refine hsum.congr' ((hB_real.eventually_ge_atTop (|x₀| + 10)).mono fun m hm ↦ ?_)
      have hBpos : 0 < (B m : ℝ) := by linarith [abs_nonneg x₀]
      have hBne : Real.log (B m : ℝ) ≠ 0 := (Real.log_pos (by linarith [abs_nonneg x₀])).ne'
      have hnum_pos : 0 < (B m : ℝ) - x₀ + 4 := by linarith [le_abs_self x₀]
      rw [Real.log_div hnum_pos.ne' hBpos.ne']
      field_simp [hBne]
      ring
    have h2 : Filter.Tendsto
        (fun m : ℕ ↦ Real.log (R₀ m + 1) / Real.log (B m : ℝ)) Filter.atTop (𝓝 1) := by
      have harg : Filter.Tendsto (fun m : ℕ ↦ (R₀ m + 1) / (B m : ℝ))
          Filter.atTop (𝓝 (1 / δ)) := by
        have hsub : Filter.Tendsto (fun m : ℕ ↦ (-x₀ / δ + 1) / (B m : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hB_real
        have hsum :
            Filter.Tendsto (fun m : ℕ ↦ 1 / δ + (-x₀ / δ + 1) / (B m : ℝ))
              Filter.atTop (𝓝 (1 / δ)) := by
          simpa using tendsto_const_nhds.add hsub
        refine hsum.congr' ((hB_real.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
        dsimp [R₀]
        have hBne : (B m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < B m).ne'
        field_simp [hBne, hδ0.ne']
        ring
      have hlog_arg : Filter.Tendsto
          (fun m : ℕ ↦ Real.log ((R₀ m + 1) / (B m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 0) :=
        ((Real.continuousAt_log (div_ne_zero one_ne_zero hδ0.ne')).tendsto.comp harg).div_atTop
          hlogB_top
      have hsum : Filter.Tendsto
          (fun m : ℕ ↦ 1 + Real.log ((R₀ m + 1) / (B m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hlog_arg
      refine hsum.congr' ((hB_real.eventually_ge_atTop (|x₀| + 10)).mono fun m hm ↦ ?_)
      have hBpos : 0 < (B m : ℝ) := by linarith [abs_nonneg x₀]
      have hBne : Real.log (B m : ℝ) ≠ 0 := (Real.log_pos (by linarith [abs_nonneg x₀])).ne'
      have hR1_pos : 0 < R₀ m + 1 := by
        dsimp [R₀]
        have : 0 < (B m : ℝ) - x₀ := by linarith [le_abs_self x₀]
        positivity
      rw [Real.log_div hR1_pos.ne' hBpos.ne']
      field_simp [hBne]
      ring
    have hdiv := h1.div h2 one_ne_zero
    simp only [div_one] at hdiv
    refine hdiv.congr' (hlogB_ne.mono fun m hm ↦ ?_)
    exact div_div_div_cancel_right₀ hm _ _
  have hratio_A :
      Filter.Tendsto (fun m : ℕ ↦ Real.log ((A m : ℝ) - x₀ + 4) / Real.log (R₀ m + 1))
        Filter.atTop (𝓝 0) := by
    have h2 : Filter.Tendsto
        (fun m : ℕ ↦ Real.log ((A m : ℝ) - x₀ + 4) / Real.log (B m : ℝ))
        Filter.atTop (𝓝 0) := by
      have harg : Filter.Tendsto (fun m : ℕ ↦ ((A m : ℝ) - x₀ + 4) / (A m : ℝ))
          Filter.atTop (𝓝 1) := by
        have hsub : Filter.Tendsto (fun m : ℕ ↦ (-x₀ + 4) / (A m : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hA_real
        have hsum : Filter.Tendsto (fun m : ℕ ↦ 1 + (-x₀ + 4) / (A m : ℝ)) Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hsub
        refine hsum.congr' ((hA_real.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
        have hAne : (A m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < A m).ne'
        field_simp [hAne]
        ring
      have hlog_one : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (((A m : ℝ) - x₀ + 4) / (A m : ℝ))) Filter.atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      have hlog_arg : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (((A m : ℝ) - x₀ + 4) / (A m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 0) :=
        hlog_one.div_atTop hlogB_top
      have hsum : Filter.Tendsto
          (fun m : ℕ ↦
            Real.log (A m : ℝ) / Real.log (B m : ℝ) +
              Real.log (((A m : ℝ) - x₀ + 4) / (A m : ℝ)) / Real.log (B m : ℝ))
          Filter.atTop (𝓝 0) := by
        simpa using hlog.add hlog_arg
      refine hsum.congr' ((hA_real.eventually_ge_atTop (|x₀| + 10)).mono fun m hm ↦ ?_)
      have hApos : 0 < (A m : ℝ) := by linarith [abs_nonneg x₀]
      have hnum_pos : 0 < (A m : ℝ) - x₀ + 4 := by linarith [le_abs_self x₀]
      rw [Real.log_div hnum_pos.ne' hApos.ne']
      ring
    have hbd_le : ∀ᶠ m in Filter.atTop,
        |Real.log ((A m : ℝ) - x₀ + 4) / Real.log (R₀ m + 1)| ≤
          |Real.log ((A m : ℝ) - x₀ + 4) / Real.log (B m : ℝ)| := by
      filter_upwards [hA_real.eventually_ge_atTop (|x₀| + 10),
        hB_real.eventually_ge_atTop (2 * |x₀| + 10)] with m hmA hmB
      have hA_ge : 1 ≤ (A m : ℝ) - x₀ + 4 := by linarith [le_abs_self x₀]
      have hB_ge : 2 ≤ (B m : ℝ) := by linarith [abs_nonneg x₀]
      have hR1_ge : (B m : ℝ) ≤ R₀ m + 1 := by
        dsimp [R₀]
        have hBx : (B m : ℝ) / 2 ≤ (B m : ℝ) - x₀ := by linarith [le_abs_self x₀]
        have hdiv : 4 * ((B m : ℝ) - x₀) ≤ ((B m : ℝ) - x₀) / δ := by
          calc 4 * ((B m : ℝ) - x₀) = ((B m : ℝ) - x₀) / (1 / 4) := by ring
            _ ≤ ((B m : ℝ) - x₀) / δ :=
              div_le_div_of_nonneg_left (by linarith [le_abs_self x₀]) hδ0 hδ1
        linarith
      have hlogB_pos : 0 < Real.log (B m : ℝ) := Real.log_pos (by linarith)
      have hlogB_le : Real.log (B m : ℝ) ≤ Real.log (R₀ m + 1) :=
        Real.log_le_log (by linarith) hR1_ge
      have hlogA_nonneg : 0 ≤ Real.log ((A m : ℝ) - x₀ + 4) := Real.log_nonneg hA_ge
      rw [abs_of_nonneg (div_nonneg hlogA_nonneg (hlogB_pos.le.trans hlogB_le)),
        abs_of_nonneg (div_nonneg hlogA_nonneg hlogB_pos.le)]
      exact div_le_div_of_nonneg_left hlogA_nonneg hlogB_pos hlogB_le
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
    change Filter.Tendsto (fun m : ℕ ↦ |Real.log ((A m : ℝ) - x₀ + 4) / Real.log (B m : ℝ)|)
      Filter.atTop (𝓝 0) at h2
    change Filter.Tendsto (fun m : ℕ ↦ |Real.log ((A m : ℝ) - x₀ + 4) / Real.log (R₀ m + 1)|)
      Filter.atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun m ↦ abs_nonneg _) hbd_le h2
  have hdiff_lim :
      Filter.Tendsto
        (fun m : ℕ ↦
          (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log (R₀ m + 1))
        Filter.atTop (𝓝 1) := by
    have hsub := hratio_B.sub hratio_A
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    ring
  have hdiff_ev : ∀ᶠ m : ℕ in Filter.atTop,
      1 - ε₁ ≤
        (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) /
          Real.log (R₀ m + 1) :=
    (hdiff_lim.eventually (Ioi_mem_nhds (by linarith : 1 - ε₁ < 1))).mono fun m hm ↦ hm.le
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      x₀ + 10 ≤ (A m : ℝ) ∧
      100 ≤ R₀ m ∧
      10 * |x₀| + 100 ≤ (B m : ℝ) ∧
      2 / R₀ m ≤ ε₁ ∧
      2 / (R₀ m - 1) ≤ ε₁ ∧
      Real.log 2 / Real.log (R₀ m) ≤ ε₁ ∧
      (|Real.log C| + |Real.log fx₀_norm|) / Real.log (R₀ m) ≤ ε₁ ∧
      1 - ε₁ ≤
        (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) /
          Real.log (R₀ m + 1) := by
    refine (((((((hA_real.eventually_ge_atTop (x₀ + 10)).and
      (hR₀_top.eventually_ge_atTop 100)).and
      (hB_real.eventually_ge_atTop (10 * |x₀| + 100))).and
      (hinv_R₀.eventually_le_const hε₁)).and
      (hinv_R₀1.eventually_le_const hε₁)).and
      (hinv_log2.eventually_le_const hε₁)).and
      (hinv_const.eventually_le_const hε₁)).and
      hdiff_ev |>.mono fun m hm ↦ ?_
    rcases hm with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hev.exists
  exact ⟨m, h1, hAB m, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Uniqueness of exponential-type `< π` entire functions with long integer block zeros**:
if `f : ℂ → ℂ` is entire, satisfies `‖f z‖ ≤ C * Real.exp (σ * |z.im|)` for some `0 ≤ σ < π`,
and vanishes on integer intervals `[A m, B m) ∩ ℕ` with `A m → ∞` and `log (A m) / log (B m) → 0`,
then `f = 0`. -/
theorem entire_eq_zero_of_expType_lt_pi_of_block_zeros
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C σ : ℝ} (hσ0 : 0 ≤ σ) (hσpi : σ < Real.pi)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|))
    {A B : ℕ → ℕ}
    (hAB : ∀ m : ℕ, A m < B m)
    (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log (A m : ℝ) / Real.log (B m : ℝ))
      Filter.atTop (𝓝 0))
    (hzero : ∀ m : ℕ, ∀ n : ℕ, A m ≤ n → n < B m → f (n : ℂ) = 0) :
    f = 0 := by
  by_cases hC : C ≤ 0
  · ext z
    have h0 : ‖f z‖ ≤ 0 := (hbound z).trans (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le)
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  push Not at hC
  by_contra hne
  obtain ⟨x₀, hfx₀⟩ := exists_real_ne_zero_of_entire hf hne
  have hfx₀_pos : 0 < ‖f (x₀ : ℂ)‖ := norm_pos_iff.mpr hfx₀
  let δ : ℝ := min (1 / 4) (1 - σ / Real.pi)
  have hσ_div_lt : σ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hσpi
  have hδ0 : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hσ_div_lt)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_gap : 2 * σ / Real.pi < 2 - δ := by
    have h1 : δ ≤ 1 - σ / Real.pi := min_le_right _ _
    have h2 : 2 * σ / Real.pi = 2 * (σ / Real.pi) := by ring
    linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hgap_eps⟩ := exists_small_eps_gap hδ_gap
  obtain ⟨m, hAx, hmAB, hR₀_ge, hB_ge, h2R₀, h2R₀1, hlog2_le, hconst_le, hblock_ge⟩ :=
    eventually_block_asymptotic_bounds (x₀ := x₀) (C := C) (fx₀_norm := ‖f (x₀ : ℂ)‖)
      hδ0 hδ1 hε₁_pos hAB hA hlog
  let R₀ : ℝ := ((B m : ℝ) - x₀) / δ
  change 2 / R₀ ≤ ε₁ at h2R₀
  let a : ℝ := R₀ - 1
  have ha_pos : 0 < a := by
    change 0 < R₀ - 1
    linarith
  let h : ℂ → ℂ := fun w ↦ f (w + ((x₀ + a : ℝ) : ℂ))
  have hh_diff : Differentiable ℂ h := hf.comp (differentiable_id.add_const _)
  have hh_mero : Meromorphic h := fun w ↦ (hh_diff.analyticAt w).meromorphicAt
  obtain ⟨R, hR_Ioo, hR_sph⟩ :=
    ValueDistribution.exists_radius_no_divisor_on_sphere hh_mero (by linarith : 0 < R₀)
      (lt_add_one R₀)
  have hR₀_lt_R : R₀ < R := hR_Ioo.1
  have hR_lt_R₀1 : R < R₀ + 1 := hR_Ioo.2
  have hR_pos : 0 < R := by linarith
  have haR : a < R := by
    change R₀ - 1 < R
    linarith
  have hd_ge1 : 1 ≤ R - a := by
    change 1 ≤ R - (R₀ - 1)
    linarith
  have hd_le2 : R - a ≤ 2 := by
    change R - (R₀ - 1) ≤ 2
    linarith
  let d : ℝ := R - a
  have hd_pos : 0 < d := by linarith
  have hw₀_ball : ((-a : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos ha_pos]
    exact haR
  have hh_neg_a : h ((-a : ℝ) : ℂ) = f (x₀ : ℂ) := by
    dsimp [h]
    congr 1
    push_cast
    ring
  have hh_neg_a_ne : h ((-a : ℝ) : ℂ) ≠ 0 := by rwa [hh_neg_a]
  have hh_mero_cb : MeromorphicOn h (Metric.closedBall (0 : ℂ) R) :=
    fun w _ ↦ (hh_diff.analyticAt w).meromorphicAt
  have hh_an_univ : AnalyticOnNhd ℂ h Set.univ := fun w _ ↦ hh_diff.analyticAt w
  have hh_ntop : ∀ u ∈ Metric.closedBall (0 : ℂ) R, meromorphicOrderAt h u ≠ ⊤ := by
    intro u _ htop
    have hfreq_ne : ∀ᶠ w in 𝓝[≠] u, h w = 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hz_univ : ∀ w : ℂ, h w = 0 := fun w ↦
      hh_an_univ.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ u) hfreq_ne.frequently (Set.mem_univ w)
    exact hh_neg_a_ne (hz_univ ((-a : ℝ) : ℂ))
  have hh_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor h (Metric.closedBall (0 : ℂ) R) ζ = 0 := by
    intro ζ hζ
    rw [MeromorphicOn.divisor_apply hh_mero_cb (Metric.sphere_subset_closedBall hζ)]
    have h0 := hR_sph ζ hζ
    rwa [MeromorphicOn.divisor_apply hh_mero.meromorphicOn (Set.mem_univ ζ)] at h0
  have hh_sph_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, h ζ ≠ 0 := by
    intro ζ hζ hzero_ζ
    have h0 := hh_sph ζ hζ
    rw [MeromorphicOn.divisor_apply hh_mero_cb (Metric.sphere_subset_closedBall hζ),
      WithTop.untop₀_eq_zero] at h0
    have hnf := (hh_diff.analyticAt ζ).meromorphicNFAt
    rcases h0 with hord0 | htop
    · exact ((hnf.meromorphicOrderAt_eq_zero_iff).mp hord0) hzero_ζ
    · exact hh_ntop ζ (Metric.sphere_subset_closedBall hζ) htop
  have hpj := ValueDistribution.poisson_jensen_formula hR_pos hh_mero_cb hh_ntop hh_sph
    hw₀_ball (hh_diff.analyticAt _) hh_neg_a_ne
  -- Upper bound the Poisson integral term on `sphere 0 R`
  have hlog_bound_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      Real.log ‖h ζ‖ ≤ Real.log C + σ * |ζ.im| := by
    intro ζ hζ
    have him : (ζ + ((x₀ + a : ℝ) : ℂ)).im = ζ.im := by simp
    have hbd : ‖h ζ‖ ≤ C * Real.exp (σ * |ζ.im|) := by
      simpa [h, him] using hbound (ζ + ((x₀ + a : ℝ) : ℂ))
    exact (Real.log_le_log (norm_pos_iff.mpr (hh_sph_ne ζ hζ)) hbd).trans_eq (by
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp])
  have hlog_cont_sph : ContinuousOn (fun ζ : ℂ ↦ Real.log ‖h ζ‖) (Metric.sphere (0 : ℂ) |R|) := by
    rw [abs_of_pos hR_pos]
    exact (hh_diff.continuous.continuousOn.norm).log fun ζ hζ ↦
      norm_ne_zero_iff.mpr (hh_sph_ne ζ hζ)
  have hpi_int1 : CircleIntegrable (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R :=
    hlog_cont_sph.circleIntegrable'
  have hpi_int2 : CircleIntegrable (fun ζ : ℂ ↦ Real.log C + σ * |ζ.im|) 0 R :=
    (Continuous.continuousOn (by fun_prop)).circleIntegrable'
  have hpi_mono :
      TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R ((-a : ℝ) : ℂ) ≤
        TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log C + σ * |ζ.im|) 0 R ((-a : ℝ) : ℂ) :=
    TauCeti.planarPoissonIntegral_mono hpi_int1 hpi_int2
      (by rwa [abs_of_pos hR_pos]) (fun ζ hζ ↦ hlog_bound_sph ζ (by rwa [abs_of_pos hR_pos] at hζ))
  have hpi_split :
      TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log C + σ * |ζ.im|) 0 R ((-a : ℝ) : ℂ) =
        Real.log C + σ * TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ |ζ.im|) 0 R ((-a : ℝ) : ℂ) := by
    have hc_int : CircleIntegrable (fun _ : ℂ ↦ Real.log C) 0 R := circleIntegrable_const _ _ _
    have him_int : CircleIntegrable (fun ζ : ℂ ↦ σ * |ζ.im|) 0 R :=
      (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have hnot : ((-a : ℝ) : ℂ) ∉ Metric.sphere (0 : ℂ) |R| := by
      rw [abs_of_pos hR_pos]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hw₀_ball
    change TauCeti.planarPoissonIntegral ((fun _ ↦ Real.log C) + (fun ζ : ℂ ↦ σ * |ζ.im|))
        0 R ((-a : ℝ) : ℂ) = _
    rw [TauCeti.planarPoissonIntegral_add hc_int him_int hnot,
      TauCeti.planarPoissonIntegral_const (by rwa [abs_of_pos hR_pos]) (Real.log C),
      show (fun ζ : ℂ ↦ σ * |ζ.im|) = σ • (fun ζ : ℂ ↦ |ζ.im|) from rfl,
      TauCeti.planarPoissonIntegral_smul σ (fun ζ : ℂ ↦ |ζ.im|) 0 R ((-a : ℝ) : ℂ),
      smul_eq_mul]
  have hpi_abs := ValueDistribution.planarPoissonIntegral_abs_im_le ha_pos haR hd_ge1
  have hRHS_bound :
      TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R ((-a : ℝ) : ℂ) -
          Real.log ‖f (x₀ : ℂ)‖ ≤
        Real.log C - Real.log ‖f (x₀ : ℂ)‖ +
          d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R) := by
    have hmul := mul_le_mul_of_nonneg_left hpi_abs hσ0
    have hring :
        σ * ((R - a) * (1 / Real.pi * ((R + a) / a) * Real.log (2 * R))) =
          d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R) := by
      dsimp [d]
      ring
    linarith [hpi_mono, hpi_split, hmul, hring]
  -- Lower bound the Blaschke sum on the integer block `Finset.Ico (A m) (B m)`
  let D := MeromorphicOn.divisor h (Metric.closedBall (0 : ℂ) R)
  have hpj_rearr :
      ∑ᶠ u ∈ Metric.ball (0 : ℂ) R,
          (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) =
        TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R ((-a : ℝ) : ℂ) -
          Real.log ‖f (x₀ : ℂ)‖ := by
    have hfin_supp : (Metric.ball (0 : ℂ) R ∩ Function.support
        (fun u : ℂ ↦
          (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖)).Finite := by
      refine (D.finiteSupport (isCompact_closedBall 0 R)).subset ?_
      intro u hu
      simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at hu
      exact hu.2.1
    have hfin_supp_neg : (Metric.ball (0 : ℂ) R ∩ Function.support
        (fun u : ℂ ↦ (D u : ℝ) *
          (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖))).Finite := by
      convert hfin_supp using 2
      ext u
      simp [Function.mem_support]
    rw [← hh_neg_a, hpj,
      ← finsum_mem_inter_support
        (fun u : ℂ ↦ (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖)),
      finsum_mem_eq_finite_toFinset_sum
        (fun u : ℂ ↦ (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖))
        hfin_supp_neg,
      ← finsum_mem_inter_support
        (fun u : ℂ ↦ (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖),
      finsum_mem_eq_finite_toFinset_sum
        (fun u : ℂ ↦ (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖)
        hfin_supp]
    have htoFinset : hfin_supp_neg.toFinset = hfin_supp.toFinset := by
      ext u
      simp [Function.mem_support]
    rw [htoFinset]
    simp_rw [mul_neg]
    rw [Finset.sum_neg_distrib]
    ring
  have hD_nonneg : ∀ u : ℂ, 0 ≤ (D u : ℝ) := by
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) R
    · rw [MeromorphicOn.divisor_apply hh_mero_cb hu]
      exact Int.cast_nonneg
        (WithTop.untop₀_nonneg.mpr (hh_diff.analyticAt u).meromorphicOrderAt_nonneg)
    · have h0 : D u = 0 := by
        by_contra hne_u
        exact hu (D.supportWithinDomain hne_u)
      simp [h0]
  have hS_fin : (Metric.ball (0 : ℂ) R ∩ Function.support
      (fun u : ℂ ↦
        (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖))).Finite := by
    refine (D.finiteSupport (isCompact_closedBall 0 R)).subset ?_
    intro u hu
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at hu
    exact hu.2.1
  let S_ball : Finset ℂ := hS_fin.toFinset
  have hsum_eq_finset :
      ∑ᶠ u ∈ Metric.ball (0 : ℂ) R,
          (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) =
        ∑ u ∈ S_ball,
          (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) := by
    rw [← finsum_mem_inter_support
      (fun u : ℂ ↦ (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖))]
    exact finsum_mem_eq_finite_toFinset_sum
      (fun u : ℂ ↦ (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖))
      hS_fin
  have hterm_nonneg : ∀ u ∈ S_ball,
      0 ≤ (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) := by
    intro u hu
    have hu_mem : u ∈ Metric.ball (0 : ℂ) R ∩ Function.support
        (fun w : ℂ ↦
          (D w : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R w ((-a : ℝ) : ℂ)‖)) :=
      hS_fin.mem_toFinset.mp hu
    have hu_ball : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu_mem.1
    have hDu_ne : D u ≠ 0 := by
      have := hu_mem.2
      simp only [Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at this
      exact this.1
    have hu_ne_neg_a : ((-a : ℝ) : ℂ) ≠ u := by
      intro heq
      have hord0 : meromorphicOrderAt h ((-a : ℝ) : ℂ) = 0 :=
        (hh_diff.analyticAt _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hh_neg_a_ne
      apply hDu_ne
      rw [← heq, MeromorphicOn.divisor_apply hh_mero_cb (Metric.ball_subset_closedBall hw₀_ball),
        hord0, WithTop.untop₀_zero]
    have hnorm_neg_a : ‖((-a : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ha_pos]
      exact haR.le
    have hbf_pos : 0 < ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr
        (ValueDistribution.blaschkeFactor_ne_zero hR_pos hu_ball hnorm_neg_a hu_ne_neg_a)
    have hbf_le : ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖ ≤ 1 :=
      ValueDistribution.norm_blaschkeFactor_le_one_of_mem_closedBall hR_pos hu_ball hnorm_neg_a
    have hneg_log_nonneg :
        0 ≤ -Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖ :=
      neg_nonneg.mpr (Real.log_nonpos hbf_pos.le hbf_le)
    exact mul_nonneg (hD_nonneg u) hneg_log_nonneg
  let φ : ℕ → ℂ := fun n ↦ ((n : ℝ) - x₀ - a : ℝ)
  have hφ_inj : Function.Injective φ := by
    intro n₁ n₂ heq
    have heq' := congrArg Complex.re heq
    simp only [φ, Complex.ofReal_re] at heq'
    exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
  have h2R_pos : 0 ≤ 2 - δ - 2 / R := by
    have h2R : 2 / R ≤ 2 / R₀ := div_le_div_of_nonneg_left zero_le_two (by linarith) hR₀_lt_R.le
    linarith
  have hico_facts : ∀ n ∈ Finset.Ico (A m) (B m),
      φ n ∈ Metric.ball (0 : ℂ) R ∧
      1 ≤ D (φ n) ∧
      0 < (n : ℝ) - x₀ ∧
      d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹ ≤
        -Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖ := by
    intro n hn
    have hn_lo : A m ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_hi : n < B m := (Finset.mem_Ico.mp hn).2
    have hn_le : (n : ℝ) ≤ (B m : ℝ) := by exact_mod_cast hn_hi.le
    have hn_ge : (A m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    set t : ℝ := (n : ℝ) - x₀
    have ht_ge : 10 ≤ t := by dsimp [t]; linarith
    have ht_pos : 0 < t := by linarith
    have ht_le : t ≤ δ * R₀ := by
      dsimp [t, R₀]
      have : (n : ℝ) - x₀ ≤ (B m : ℝ) - x₀ := by linarith
      calc (n : ℝ) - x₀ ≤ (B m : ℝ) - x₀ := this
        _ = δ * (((B m : ℝ) - x₀) / δ) := by field_simp [hδ0.ne']
    have ht_lt_R : t ≤ δ * R := ht_le.trans (mul_le_mul_of_nonneg_left hR₀_lt_R.le hδ0.le)
    have hnorm_φ : ‖φ n‖ < R := by
      rw [show φ n = ((t - a : ℝ) : ℂ) from by dsimp [φ, t]]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have ha_ge : R - 2 ≤ a := by linarith
      have hδR : δ * R ≤ (1 / 4 : ℝ) * R := mul_le_mul_of_nonneg_right hδ1 hR_pos.le
      exact ⟨by linarith, by linarith⟩
    have hball_φ : φ n ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_φ
    have hh_zero : h (φ n) = 0 := by
      dsimp [h, φ]
      have harg : (((n : ℝ) - x₀ - a : ℝ) : ℂ) + ((x₀ + a : ℝ) : ℂ) = (n : ℂ) := by
        push_cast; ring
      rw [harg]
      exact hzero m n hn_lo hn_hi
    have hD_ge1 : 1 ≤ D (φ n) := by
      rw [MeromorphicOn.divisor_apply hh_mero_cb (Metric.ball_subset_closedBall hball_φ)]
      have hpos_ord : 0 < meromorphicOrderAt h (φ n) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos (hh_diff.analyticAt _).meromorphicAt).mp
          (by
            rw [← hh_zero]
            exact tendsto_nhdsWithin_of_tendsto_nhds (hh_diff.continuous.continuousAt).tendsto)
      have hne_top := hh_ntop (φ n) (Metric.ball_subset_closedBall hball_φ)
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
      rw [← hk, WithTop.untop₀_coe]
      rw [← hk] at hpos_ord
      exact_mod_cast hpos_ord
    have hbf_ge :
        d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹ ≤
          -Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖ := by
      have h1 := ValueDistribution.neg_log_norm_blaschkeFactor_real_ge ha_pos haR hd_le2 ht_pos
        ht_lt_R h2R_pos
      simpa [φ, t, div_eq_mul_inv, show (n : ℝ) - x₀ - a = t - a from rfl] using h1
    exact ⟨hball_φ, hD_ge1, ht_pos, hbf_ge⟩
  have hφ_sub : Finset.image φ (Finset.Ico (A m) (B m)) ⊆ S_ball := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨n, hn, rfl⟩ := hu
    obtain ⟨hball_φ, hD_ge1, ht_pos, hbf_ge⟩ := hico_facts n hn
    have h2R_pos_strict : 0 < 2 - δ - 2 / R := by
      have h2R : 2 / R ≤ 2 / R₀ := div_le_div_of_nonneg_left zero_le_two (by linarith) hR₀_lt_R.le
      linarith
    have hD_pos : (0 : ℝ) < (D (φ n) : ℝ) := by exact_mod_cast (by omega : 0 < D (φ n))
    have hbf_pos_val : 0 < d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹ := by positivity
    have hterm_pos :
        0 < (D (φ n) : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖) :=
      mul_pos hD_pos (hbf_pos_val.trans_le hbf_ge)
    rw [hS_fin.mem_toFinset]
    exact ⟨hball_φ, Function.mem_support.mpr hterm_pos.ne'⟩
  have hLHS_sum_ge :
      d * (2 - δ - 2 / R) * (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) ≤
        ∑ u ∈ S_ball,
          (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) := by
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun u hu _ ↦ hterm_nonneg u hu)
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hφ_inj hxy)] at hsub_le
    have hterm_ge : ∀ n ∈ Finset.Ico (A m) (B m),
        d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹ ≤
          (D (φ n) : ℝ) *
            (-Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖) := by
      intro n hn
      obtain ⟨_, hD_ge1, ht_pos, hbf_ge⟩ := hico_facts n hn
      have hD_real : (1 : ℝ) ≤ (D (φ n) : ℝ) := by exact_mod_cast hD_ge1
      have hbf_nonneg : 0 ≤ d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹ := by positivity
      calc d * (2 - δ - 2 / R) * ((n : ℝ) - x₀ + 4)⁻¹
          ≤ 1 * (-Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖) := by
            rwa [one_mul]
        _ ≤ (D (φ n) : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R (φ n) ((-a : ℝ) : ℂ)‖) :=
            mul_le_mul_of_nonneg_right hD_real (hbf_nonneg.trans hbf_ge)
    have hsum_ico := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum] at hsum_ico
    have htele := sum_inv_add_four_ge_log_sub hmAB (by linarith : x₀ + 4 ≤ (A m : ℝ))
    have hmul_tele := mul_le_mul_of_nonneg_left htele (by positivity : 0 ≤ d * (2 - δ - 2 / R))
    exact hmul_tele.trans (hsum_ico.trans hsub_le)
  have hcomb :
      d * (2 - δ - 2 / R) * (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) ≤
        Real.log C - Real.log ‖f (x₀ : ℂ)‖ +
          d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R) := by
    calc d * (2 - δ - 2 / R) * (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4))
        ≤ ∑ u ∈ S_ball,
            (D u : ℝ) * (-Real.log ‖ValueDistribution.blaschkeFactor R u ((-a : ℝ) : ℂ)‖) :=
          hLHS_sum_ge
      _ = TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R ((-a : ℝ) : ℂ) -
            Real.log ‖f (x₀ : ℂ)‖ := by rw [← hsum_eq_finset, hpj_rearr]
      _ ≤ Real.log C - Real.log ‖f (x₀ : ℂ)‖ +
            d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R) := hRHS_bound
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogR₀_pos : 0 < Real.log R₀ := Real.log_pos (by linarith)
  have hdlogR_pos : 0 < d * Real.log R := mul_pos hd_pos hlogR_pos
  have hdiv_comb := div_le_div_of_nonneg_right hcomb hdlogR_pos.le
  have hlog_R₀_le : Real.log R₀ ≤ Real.log R := Real.log_le_log (by linarith) hR₀_lt_R.le
  have hlog_R_le : Real.log R ≤ Real.log (R₀ + 1) := Real.log_le_log hR_pos hR_lt_R₀1.le
  have hB_minus_ge : (A m : ℝ) - x₀ + 4 ≤ (B m : ℝ) - x₀ + 4 := by
    have : (A m : ℝ) ≤ (B m : ℝ) := by exact_mod_cast hmAB.le
    linarith
  have hlog_diff_nonneg :
      0 ≤ Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) hB_minus_ge)
  have hfrac_log_ge :
      1 - ε₁ ≤
        (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log R := by
    calc 1 - ε₁
        ≤ (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log (R₀ + 1) :=
          hblock_ge
      _ ≤ (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log R :=
          div_le_div_of_nonneg_left hlog_diff_nonneg hlogR_pos hlog_R_le
  have hcoef_ge : 2 - δ - ε₁ ≤ 2 - δ - 2 / R := by
    have h2R : 2 / R ≤ 2 / R₀ := div_le_div_of_nonneg_left zero_le_two (by linarith) hR₀_lt_R.le
    linarith
  have hLHS_div_ge :
      (2 - δ - ε₁) * (1 - ε₁) ≤
        (d * (2 - δ - 2 / R) *
          (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4))) / (d * Real.log R) := by
    have heq :
        (d * (2 - δ - 2 / R) *
          (Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4))) / (d * Real.log R) =
          (2 - δ - 2 / R) *
            ((Real.log ((B m : ℝ) - x₀ + 4) - Real.log ((A m : ℝ) - x₀ + 4)) / Real.log R) := by
      field_simp [hd_pos.ne', hlogR_pos.ne']
    rw [heq]
    exact mul_le_mul hcoef_ge hfrac_log_ge (by linarith) (by linarith)
  have hRHS_div_le :
      (Real.log C - Real.log ‖f (x₀ : ℂ)‖ +
          d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R)) / (d * Real.log R) ≤
        (σ / Real.pi) * (2 + ε₁) * (1 + ε₁) + ε₁ := by
    have heq :
        (Real.log C - Real.log ‖f (x₀ : ℂ)‖ +
            d * (σ / Real.pi) * ((R + a) / a) * Real.log (2 * R)) / (d * Real.log R) =
          (Real.log C - Real.log ‖f (x₀ : ℂ)‖) / (d * Real.log R) +
            (σ / Real.pi) * ((R + a) / a) * (Real.log (2 * R) / Real.log R) := by
      field_simp [hd_pos.ne', hlogR_pos.ne']
    rw [heq]
    have hterm1 : (Real.log C - Real.log ‖f (x₀ : ℂ)‖) / (d * Real.log R) ≤ ε₁ := by
      have hnum : Real.log C - Real.log ‖f (x₀ : ℂ)‖ ≤ |Real.log C| + |Real.log ‖f (x₀ : ℂ)‖| := by
        linarith [le_abs_self (Real.log C), neg_le_abs (Real.log ‖f (x₀ : ℂ)‖)]
      have hden : Real.log R₀ ≤ d * Real.log R := by
        calc Real.log R₀ = 1 * Real.log R₀ := (one_mul _).symm
          _ ≤ d * Real.log R := mul_le_mul hd_ge1 hlog_R₀_le hlogR₀_pos.le hd_pos.le
      calc (Real.log C - Real.log ‖f (x₀ : ℂ)‖) / (d * Real.log R)
          ≤ (|Real.log C| + |Real.log ‖f (x₀ : ℂ)‖|) / (d * Real.log R) :=
            div_le_div_of_nonneg_right hnum hdlogR_pos.le
        _ ≤ (|Real.log C| + |Real.log ‖f (x₀ : ℂ)‖|) / Real.log R₀ :=
            div_le_div_of_nonneg_left (by positivity) hlogR₀_pos hden
        _ ≤ ε₁ := hconst_le
    have hRa_le : (R + a) / a ≤ 2 + ε₁ := by
      have heq_Ra : (R + a) / a = 2 + d / a := by
        dsimp [d]
        field_simp [ha_pos.ne']
        ring
      have hda_le : d / a ≤ 2 / (R₀ - 1) := by
        calc d / a ≤ 2 / a := div_le_div_of_nonneg_right hd_le2 ha_pos.le
          _ ≤ 2 / (R₀ - 1) :=
            div_le_div_of_nonneg_left zero_le_two ha_pos le_rfl
      linarith
    have hlog2R_le : Real.log (2 * R) / Real.log R ≤ 1 + ε₁ := by
      rw [Real.log_mul two_ne_zero hR_pos.ne', add_div, div_self hlogR_pos.ne']
      have hdiv_le : Real.log 2 / Real.log R ≤ Real.log 2 / Real.log R₀ :=
        div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) hlogR₀_pos hlog_R₀_le
      linarith
    have hprod_le :
        (σ / Real.pi) * ((R + a) / a) * (Real.log (2 * R) / Real.log R) ≤
          (σ / Real.pi) * (2 + ε₁) * (1 + ε₁) := by
      have h1 : 0 ≤ (R + a) / a := by positivity
      have h2 : 0 ≤ Real.log (2 * R) / Real.log R := by
        have : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
        exact div_nonneg this hlogR_pos.le
      have hσpi_nn : 0 ≤ σ / Real.pi := div_nonneg hσ0 Real.pi_pos.le
      have hmul1 : (σ / Real.pi) * ((R + a) / a) ≤ (σ / Real.pi) * (2 + ε₁) :=
        mul_le_mul_of_nonneg_left hRa_le hσpi_nn
      exact mul_le_mul hmul1 hlog2R_le h2 (by positivity)
    linarith
  linarith [hLHS_div_ge, hdiv_comb, hRHS_div_le, hgap_eps]

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have h1 : ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have h2 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hle1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  have hle2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  calc ‖Complex.sin w‖
      = ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖ := rfl
    _ = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ * 1 / 2 := by
        rw [norm_div, norm_mul, hI, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖) * 1 / 2 := by
        gcongr
        exact norm_sub_le _ _
    _ = (Real.exp w.im + Real.exp (-w.im)) / 2 := by rw [h1, h2, mul_one]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

/-- Sharpness witness for `entire_eq_zero_of_expType_lt_pi_of_block_zeros`:
`z ↦ Complex.sin (Real.pi * z)` is entire of exponential type `π` and vanishes at every integer,
yet is non-zero (`f (1 / 2) = 1`). -/
theorem exists_entire_expType_pi_vanishing_on_int :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ‖f z‖ ≤ 1 * Real.exp (Real.pi * |z.im|)) ∧
      (∀ n : ℤ, f (n : ℂ) = 0) ∧
      f (1 / 2 : ℂ) ≠ 0 := by
  refine ⟨fun z ↦ Complex.sin ((Real.pi : ℂ) * z), by fun_prop, fun z ↦ ?_, fun n ↦ ?_, ?_⟩
  · have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    have hbd := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * z)
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at hbd
    simpa only [one_mul] using hbd
  · dsimp only
    rw [mul_comm]
    exact Complex.sin_int_mul_pi n
  · dsimp only
    have harg : (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 := by ring
    rw [harg, Complex.sin_pi_div_two]
    exact one_ne_zero

/-- Sharpness witness for exponential type `< π`: `z ↦ Complex.sin (Real.pi * z / 2)` is entire
of exponential type `π / 2 < π` and vanishes at every even integer `2 * k`, yet is non-zero
(`f 1 = 1`). -/
theorem exists_entire_expType_half_pi_vanishing_on_even :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ‖f z‖ ≤ 1 * Real.exp ((Real.pi / 2) * |z.im|)) ∧
      (∀ k : ℤ, f ((2 * k : ℤ) : ℂ) = 0) ∧
      f 1 ≠ 0 := by
  refine ⟨fun z ↦ Complex.sin ((Real.pi : ℂ) * z / 2), by fun_prop, fun z ↦ ?_, fun k ↦ ?_, ?_⟩
  · have him : ((Real.pi : ℂ) * z / 2).im = (Real.pi / 2) * z.im := by
      simp [mul_div_assoc]
      ring
    have hbd := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * z / 2)
    rw [him, abs_mul, abs_of_pos (half_pos Real.pi_pos)] at hbd
    simpa only [one_mul] using hbd
  · push_cast
    have harg : (Real.pi : ℂ) * (2 * (k : ℂ)) / 2 = (k : ℂ) * Real.pi := by ring
    rw [harg, Complex.sin_int_mul_pi]
  · simp [Complex.sin_pi_div_two]

end Complex

end

end
