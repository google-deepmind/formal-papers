module

public import PaperLib.Analysis.Complex.LogarithmicCarleson.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reproducing-Kernel Characterization of Logarithmic Carleson Measures

This module establishes the Pau–Zhao reproducing-kernel characterizations of
$(\alpha, s)$-logarithmic Carleson measures and vanishing $(\alpha, s)$-logarithmic Carleson
measures on the open unit disc `Metric.ball (0 : ℂ) 1`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.logCarlesonKernelIntegral`, `Complex.logCarlesonKernelIntegral_def`,
  `Complex.logCarlesonKernelIntegral_nonneg`: the $(\alpha, s, t)$-logarithmic Carleson
  reproducing-kernel integral on `Metric.ball (0 : ℂ) 1`.
* `Complex.isLogCarlesonMeasure_iff_kernel`: equivalence between
  `Complex.IsLogCarlesonMeasure α s ν` and uniform boundedness of
  `Complex.logCarlesonKernelIntegral α s t ν` on `Metric.ball (0 : ℂ) 1` for `0 ≤ α`, `0 < s`,
  `0 < t`, and finite Borel measures `ν` concentrated on `Metric.ball (0 : ℂ) 1`.
* `Complex.isVanishingLogCarlesonMeasure_iff_kernel`,
  `Complex.isVanishingLogCarlesonMeasure_iff_kernel_forall`: equivalence between
  `Complex.IsVanishingLogCarlesonMeasure α s ν` and boundary vanishing of
  `Complex.logCarlesonKernelIntegral α s t ν` as `‖a‖ → 1⁻`, in both filter and explicit
  $\varepsilon$–$\delta$ forms.

## References

* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Logarithmic Carleson Reproducing-Kernel Integral -/

section KernelDef

/-- The $(\alpha, s, t)$-logarithmic Carleson reproducing-kernel integral
$(\log(e / (1 - |a|^2)))^\alpha \int_{\mathbb{D}} \frac{(1 - |a|^2)^t}{|1 - \bar{a}z|^{s+t}}
\,\mathrm{d}\nu(z)$ on `Metric.ball (0 : ℂ) 1`. -/
def logCarlesonKernelIntegral (α s t : ℝ) (ν : Measure ℂ) (a : ℂ) : ℝ :=
  (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
    ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν

/-- Definitional expansion of `Complex.logCarlesonKernelIntegral`. -/
theorem logCarlesonKernelIntegral_def (α s t : ℝ) (ν : Measure ℂ) (a : ℂ) :
    logCarlesonKernelIntegral α s t ν a =
      (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
        ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν :=
  rfl

private lemma one_le_log_exp_one_div_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

private lemma one_sub_norm_sq_bounds {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 ∧ 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) ∧
      0 < 1 - ‖a‖ ^ 2 ∧ 1 - ‖a‖ ^ 2 ≤ 1 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Nonnegativity of `Complex.logCarlesonKernelIntegral α s t ν a` for
`a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem logCarlesonKernelIntegral_nonneg {α s t : ℝ} (ν : Measure ℂ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    0 ≤ logCarlesonKernelIntegral α s t ν a := by
  obtain ⟨_, _, hpos, hle1⟩ := one_sub_norm_sq_bounds ha
  have hlog : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hpos hle1)
  rw [logCarlesonKernelIntegral_def]
  refine mul_nonneg (Real.rpow_nonneg hlog α) (setIntegral_nonneg isOpen_ball.measurableSet ?_)
  intro z _
  exact div_nonneg (Real.rpow_nonneg hpos.le t) (Real.rpow_nonneg (norm_nonneg _) _)

end KernelDef

/-! ### Elementary Pointwise and Trigonometric Estimates -/

section Estimates

private lemma one_sub_norm_le_norm_one_sub_star_mul {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ ∧ 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hrev : 1 - ‖a‖ * ‖z‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    calc 1 - ‖a‖ * ‖z‖ = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ := by simp
      _ ≤ ‖(1 : ℂ) - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  refine ⟨le_trans ?_ hrev, le_trans ?_ hrev⟩
  · nlinarith [norm_nonneg a]
  · nlinarith [norm_nonneg z]

private lemma integrableOn_logCarlesonKernel_ball {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun z : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t))
      (ball (0 : ℂ) 1) ν := by
  have ha_sub : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  obtain ⟨_, _, hpos, _⟩ := one_sub_norm_sq_bounds ha
  have hmeas :
      Measurable (fun z : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)) :=
    measurable_const.div <|
      ((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable).pow_const _
  refine IntegrableOn.of_bound (measure_lt_top ν _) hmeas.aestronglyMeasurable
    ((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ (s + t)) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  have hlow : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ :=
    (one_sub_norm_le_norm_one_sub_star_mul ha hz).1
  have hnonneg : 0 ≤ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) :=
    div_nonneg (Real.rpow_nonneg hpos.le t) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.norm_of_nonneg hnonneg]
  gcongr

private lemma norm_exp_sub_exp_eq_two_mul_abs_sin (φ₁ φ₂ : ℝ) :
    ‖Complex.exp ((φ₁ : ℂ) * I) - Complex.exp ((φ₂ : ℂ) * I)‖ =
      2 * |Real.sin ((φ₁ - φ₂) / 2)| := by
  have hfac : Complex.exp ((φ₁ : ℂ) * I) - Complex.exp ((φ₂ : ℂ) * I) =
      Complex.exp ((((φ₁ + φ₂) / 2 : ℝ) : ℂ) * I) *
        (2 * I * (Real.sin ((φ₁ - φ₂) / 2) : ℂ)) := by
    have he1 : ((φ₁ : ℂ) * I) =
        (((φ₁ + φ₂) / 2 : ℝ) : ℂ) * I + (((φ₁ - φ₂) / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    have he2 : ((φ₂ : ℂ) * I) =
        (((φ₁ + φ₂) / 2 : ℝ) : ℂ) * I + (-(((φ₁ - φ₂) / 2 : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    push_cast; ring
  rw [hfac, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_two_pi_sub_le (t₁ t₂ : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * (t₁ : ℂ)) - Complex.exp (2 * Real.pi * I * (t₂ : ℂ))‖ ≤
      2 * Real.pi * |t₁ - t₂| := by
  have h1 : 2 * (Real.pi : ℂ) * I * (t₁ : ℂ) = ((2 * Real.pi * t₁ : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * I * (t₂ : ℂ) = ((2 * Real.pi * t₂ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, h2, norm_exp_sub_exp_eq_two_mul_abs_sin]
  calc 2 * |Real.sin ((2 * Real.pi * t₁ - 2 * Real.pi * t₂) / 2)|
      ≤ 2 * |(2 * Real.pi * t₁ - 2 * Real.pi * t₂) / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) zero_le_two
    _ = 2 * (Real.pi * |t₁ - t₂|) := by
        rw [show (2 * Real.pi * t₁ - 2 * Real.pi * t₂) / 2 = Real.pi * (t₁ - t₂) by ring,
          abs_mul, abs_of_pos Real.pi_pos]
    _ = 2 * Real.pi * |t₁ - t₂| := by ring

private lemma four_mul_abs_le_norm_exp_two_pi_sub {t₁ t₂ : ℝ} (ht : |t₁ - t₂| ≤ 1 / 2) :
    4 * |t₁ - t₂| ≤
      ‖Complex.exp (2 * Real.pi * I * (t₁ : ℂ)) - Complex.exp (2 * Real.pi * I * (t₂ : ℂ))‖ := by
  have h1 : 2 * (Real.pi : ℂ) * I * (t₁ : ℂ) = ((2 * Real.pi * t₁ : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * I * (t₂ : ℂ) = ((2 * Real.pi * t₂ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, h2, norm_exp_sub_exp_eq_two_mul_abs_sin]
  have harg : (2 * Real.pi * t₁ - 2 * Real.pi * t₂) / 2 = Real.pi * (t₁ - t₂) := by ring
  rw [harg]
  have habs_le : |Real.pi * (t₁ - t₂)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_abs_le_abs_sin habs_le
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc 4 * |t₁ - t₂| = 2 * (2 / Real.pi * (Real.pi * |t₁ - t₂|)) := by field_simp [hpi]; ring
    _ ≤ 2 * |Real.sin (Real.pi * (t₁ - t₂))| :=
        mul_le_mul_of_nonneg_left hjordan zero_le_two

private lemma norm_one_sub_r_mul_unit_sq {r : ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(1 : ℂ) - (r : ℂ) * u‖ ^ 2 = (1 - r) ^ 2 + r * ‖(1 : ℂ) - u‖ ^ 2 := by
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_im, one_im,
    mul_im, add_zero, zero_sub]
  linear_combination (r ^ 2 - r) * hu_sq

end Estimates

/-! ### From Kernel Bounds and Vanishing to Carleson Box Conditions -/

section KernelToCarleson

private lemma logCarlesonRatio_le_of_gt_quarter {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (a : ℝ) {len : ℝ} (hlen_gt : 1 / 4 < len)
    (hlen_le : len ≤ 1) :
    logCarlesonRatio α s ν a len ≤
      ENNReal.ofReal (ν.real Set.univ * (Real.log (4 * Real.exp 1)) ^ α * 4 ^ s) := by
  have hlen0 : 0 < len := by linarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 / len) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hlen0 hlen_le)
  have hlog_le : Real.log (Real.exp 1 / len) ≤ Real.log (4 * Real.exp 1) := by
    refine Real.log_le_log (div_pos (Real.exp_pos 1) hlen0) ?_
    rw [div_le_iff₀ hlen0]
    nlinarith [Real.exp_pos 1]
  have hnum : (Real.log (Real.exp 1 / len)) ^ α ≤ (Real.log (4 * Real.exp 1)) ^ α :=
    Real.rpow_le_rpow hlog_nonneg hlog_le hα
  have hden : (1 / 4 : ℝ) ^ s ≤ len ^ s := Real.rpow_le_rpow (by norm_num) hlen_gt.le hs.le
  have hquot : (Real.log (Real.exp 1 / len)) ^ α / len ^ s ≤
      (Real.log (4 * Real.exp 1)) ^ α * 4 ^ s := by
    calc (Real.log (Real.exp 1 / len)) ^ α / len ^ s
        ≤ (Real.log (4 * Real.exp 1)) ^ α / (1 / 4 : ℝ) ^ s :=
          div_le_div₀ (Real.rpow_nonneg (hlog_nonneg.trans hlog_le) α) hnum
            (Real.rpow_pos_of_pos (by norm_num) s) hden
      _ = (Real.log (4 * Real.exp 1)) ^ α * 4 ^ s := by
          rw [one_div, Real.inv_rpow (by norm_num), div_inv_eq_mul]
  rw [logCarlesonRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top ν (openCarlesonBox a len)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmeas : ν.real (openCarlesonBox a len) ≤ ν.real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (subset_univ _))
  calc ν.real (openCarlesonBox a len) * ((Real.log (Real.exp 1 / len)) ^ α / len ^ s)
      ≤ ν.real Set.univ * ((Real.log (4 * Real.exp 1)) ^ α * 4 ^ s) :=
        mul_le_mul hmeas hquot (by positivity) ENNReal.toReal_nonneg
    _ = ν.real Set.univ * (Real.log (4 * Real.exp 1)) ^ α * 4 ^ s := by ring

private lemma norm_one_sub_star_mul_le_of_mem_openCarlesonBox {a len : ℝ} (hlen0 : 0 < len)
    (hlen4 : len ≤ 1 / 4) {z : ℂ} (hz : z ∈ openCarlesonBox a len) :
    ‖1 - starRingEnd ℂ (((1 - len : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ))) * z‖ ≤
        (2 + Real.pi) * len := by
  rw [mem_openCarlesonBox_iff] at hz
  obtain ⟨hz_ball, hz_arc, hz_rad⟩ := hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have hz0 : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ))
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]
    rw [show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hζ₀_conj : starRingEnd ℂ ζ₀ * ζ₀ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ₀_norm]
    norm_num
  have hz_polar : (‖z‖ : ℂ) * argProj z = z := by
    rw [argProj_of_ne_zero hzne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz0.ne')]
  have hsplit : 1 - starRingEnd ℂ (((1 - len : ℝ) : ℂ) * ζ₀) * z =
      ((1 - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (len : ℂ) +
        ((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z)) := by
    have h1 : (‖z‖ : ℂ) * (len : ℂ) = (‖z‖ : ℂ) - ((‖z‖ * (1 - len) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z)) =
        ((‖z‖ * (1 - len) : ℝ) : ℂ) - starRingEnd ℂ (((1 - len : ℝ) : ℂ) * ζ₀) * z := by
      calc ((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z))
          = ((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * ζ₀) -
              ((1 - len : ℝ) : ℂ) * starRingEnd ℂ ζ₀ * ((‖z‖ : ℂ) * argProj z) := by
                push_cast; ring
        _ = ((‖z‖ * (1 - len) : ℝ) : ℂ) - starRingEnd ℂ (((1 - len : ℝ) : ℂ) * ζ₀) * z := by
                rw [hζ₀_conj, mul_one, hz_polar, map_mul, Complex.conj_ofReal]
    rw [h1, h2]
    push_cast; ring
  rcases mem_circleArc_iff.mp hz_arc with ⟨θ, hθ, hθ_eq⟩
  have harc_dist : ‖ζ₀ - argProj z‖ ≤ Real.pi * len := by
    rw [norm_sub_rev, hθ_eq]
    calc ‖Complex.exp (2 * Real.pi * I * (θ : ℂ)) - ζ₀‖
        ≤ 2 * Real.pi * |θ - (a + len / 2)| := norm_exp_two_pi_sub_le θ (a + len / 2)
      _ ≤ 2 * Real.pi * (len / 2) := by
          gcongr
          rw [abs_le]
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      _ = Real.pi * len := by ring
  rw [hsplit]
  have hn1 : ‖((1 - ‖z‖ : ℝ) : ℂ)‖ ≤ len := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hn2 : ‖(‖z‖ : ℂ) * (len : ℂ)‖ ≤ len := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Real.norm_of_nonneg hlen0.le]
    nlinarith
  have hn3 : ‖((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z))‖ ≤
      Real.pi * len := by
    rw [norm_mul, norm_mul, RingHomIsometric.norm_map, hζ₀_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg z])]
    calc ‖z‖ * (1 - len) * ‖ζ₀ - argProj z‖ ≤ 1 * 1 * (Real.pi * len) := by
          gcongr <;> linarith [norm_nonneg z]
      _ = Real.pi * len := by ring
  calc ‖((1 - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (len : ℂ) +
        ((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z))‖
      ≤ ‖((1 - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (len : ℂ)‖ +
          ‖((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z))‖ := norm_add_le _ _
    _ ≤ ‖((1 - ‖z‖ : ℝ) : ℂ)‖ + ‖(‖z‖ : ℂ) * (len : ℂ)‖ +
          ‖((‖z‖ * (1 - len) : ℝ) : ℂ) * (starRingEnd ℂ ζ₀ * (ζ₀ - argProj z))‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ len + len + Real.pi * len := by linarith
    _ = (2 + Real.pi) * len := by ring

private lemma log_exp_one_div_one_sub_norm_sq_ge {len : ℝ} (hlen0 : 0 < len) (hlen4 : len ≤ 1 / 4)
    {w : ℂ} (hw : ‖w‖ = 1 - len) :
    (1 / 2) * Real.log (Real.exp 1 / len) ≤ Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2)) := by
  have hw_sq : 1 - ‖w‖ ^ 2 = len * (2 - len) := by rw [hw]; ring
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by rw [hw_sq]; nlinarith
  have h2 : 1 - ‖w‖ ^ 2 ≤ 2 * len := by rw [hw_sq]; nlinarith
  have hlog_ge4 : 2 * Real.log 2 ≤ Real.log (Real.exp 1 / len) := by
    have h4 : (4 : ℝ) ≤ Real.exp 1 / len := by
      rw [le_div_iff₀ hlen0]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ = Real.log 4 := by norm_num
      _ ≤ Real.log (Real.exp 1 / len) := Real.log_le_log (by norm_num) h4
  have hlog_sub : (1 / 2) * Real.log (Real.exp 1 / len) ≤ Real.log (Real.exp 1 / (2 * len)) := by
    rw [show Real.exp 1 / (2 * len) = (Real.exp 1 / len) / 2 by ring,
      Real.log_div (div_pos (Real.exp_pos 1) hlen0).ne' two_ne_zero]
    linarith
  refine hlog_sub.trans (Real.log_le_log (div_pos (Real.exp_pos 1) (by positivity)) ?_)
  exact div_le_div_of_nonneg_left (Real.exp_pos 1).le h1 h2

private lemma logCarlesonRatio_le_mul_kernel {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen4 : len ≤ 1 / 4) :
    let w : ℂ := ((1 - len : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ))
    w ∈ ball (0 : ℂ) 1 ∧ ‖w‖ = 1 - len ∧
      logCarlesonRatio α s ν a len ≤
        ENNReal.ofReal (2 ^ α * (2 + Real.pi) ^ (s + t) * logCarlesonKernelIntegral α s t ν w) := by
  intro w
  have hw_norm : ‖w‖ = 1 - len := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
        ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]; linarith
  refine ⟨hw_ball, hw_norm, ?_⟩
  have hlog_len : 0 ≤ Real.log (Real.exp 1 / len) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hlen0 (by linarith))
  have hlog_cmp : (1 / 2) * Real.log (Real.exp 1 / len) ≤ Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2)) :=
    log_exp_one_div_one_sub_norm_sq_ge hlen0 hlen4 hw_norm
  have hlog_w_nonneg : 0 ≤ Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2)) :=
    le_trans (by positivity) hlog_cmp
  have hlog_rpow : (Real.log (Real.exp 1 / len)) ^ α ≤
      2 ^ α * (Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2))) ^ α := by
    have hmul : ((1 / 2) * Real.log (Real.exp 1 / len)) ^ α ≤
        (Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2))) ^ α :=
      Real.rpow_le_rpow (by positivity) hlog_cmp hα
    rw [Real.mul_rpow (by norm_num) hlog_len, one_div, Real.inv_rpow zero_le_two] at hmul
    have h2α : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
    calc (Real.log (Real.exp 1 / len)) ^ α
        = (2 : ℝ) ^ α * (((2 : ℝ) ^ α)⁻¹ * (Real.log (Real.exp 1 / len)) ^ α) := by
            field_simp [h2α.ne']
      _ ≤ (2 : ℝ) ^ α * (Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2))) ^ α :=
            mul_le_mul_of_nonneg_left hmul h2α.le
  have hw_sq_ge : len ≤ 1 - ‖w‖ ^ 2 := by
    have : 1 - ‖w‖ ^ 2 = len * (2 - len) := by rw [hw_norm]; ring
    nlinarith
  have h2pi_pos : 0 < 2 + Real.pi := by linarith [Real.pi_pos]
  have hint_pt : ∀ z ∈ openCarlesonBox a len,
      1 / ((2 + Real.pi) ^ (s + t) * len ^ s) ≤
        (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) := by
    intro z hz
    have hbox_ball : z ∈ ball (0 : ℂ) 1 := openCarlesonBox_subset_ball hz
    have hlow : 0 < ‖1 - starRingEnd ℂ w * z‖ :=
      lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp hw_ball))
        (one_sub_norm_le_norm_one_sub_star_mul hw_ball hbox_ball).1
    have hup : ‖1 - starRingEnd ℂ w * z‖ ≤ (2 + Real.pi) * len :=
      norm_one_sub_star_mul_le_of_mem_openCarlesonBox hlen0 hlen4 hz
    have hden_le : ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ≤ ((2 + Real.pi) * len) ^ (s + t) :=
      Real.rpow_le_rpow hlow.le hup (by linarith)
    have hnum_ge : len ^ t ≤ (1 - ‖w‖ ^ 2) ^ t :=
      Real.rpow_le_rpow hlen0.le hw_sq_ge ht.le
    calc 1 / ((2 + Real.pi) ^ (s + t) * len ^ s)
        = len ^ t / ((2 + Real.pi) * len) ^ (s + t) := by
            rw [Real.mul_rpow h2pi_pos.le hlen0.le, Real.rpow_add hlen0]
            have hlt : len ^ t ≠ 0 := (Real.rpow_pos_of_pos hlen0 t).ne'
            have hls : len ^ s ≠ 0 := (Real.rpow_pos_of_pos hlen0 s).ne'
            have h2p : (2 + Real.pi) ^ (s + t) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos (s + t)).ne'
            field_simp [hlt, hls, h2p]
      _ ≤ (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) :=
            div_le_div₀ (Real.rpow_nonneg (hlen0.le.trans hw_sq_ge) t) hnum_ge
              (Real.rpow_pos_of_pos hlow (s + t)) hden_le
  have hint_box : ν.real (openCarlesonBox a len) * (1 / ((2 + Real.pi) ^ (s + t) * len ^ s)) ≤
      ∫ z in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ∂ν := by
    have hint_on : IntegrableOn
        (fun z : ℂ ↦ (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t))
        (ball (0 : ℂ) 1) ν := integrableOn_logCarlesonKernel_ball hs ht hw_ball
    calc ν.real (openCarlesonBox a len) * (1 / ((2 + Real.pi) ^ (s + t) * len ^ s))
        = ∫ _z in openCarlesonBox a len, (1 / ((2 + Real.pi) ^ (s + t) * len ^ s)) ∂ν := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in openCarlesonBox a len,
            (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ∂ν := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
              (hint_on.mono_set openCarlesonBox_subset_ball) measurableSet_openCarlesonBox ?_
            exact hint_pt
      _ ≤ ∫ z in ball (0 : ℂ) 1,
            (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ∂ν := by
            refine setIntegral_mono_set hint_on ?_
              (Eventually.of_forall openCarlesonBox_subset_ball)
            exact Eventually.of_forall fun z ↦
              div_nonneg (Real.rpow_nonneg (hlen0.le.trans hw_sq_ge) t)
                (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_nonneg : 0 ≤
      ∫ z in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ∂ν :=
    setIntegral_nonneg isOpen_ball.measurableSet fun z _ ↦
      div_nonneg (Real.rpow_nonneg (hlen0.le.trans hw_sq_ge) t)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hreal_bound :
      ν.real (openCarlesonBox a len) * ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) ≤
        2 ^ α * (2 + Real.pi) ^ (s + t) * logCarlesonKernelIntegral α s t ν w := by
    have h2pi_st : (2 + Real.pi) ^ (s + t) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos (s + t)).ne'
    have hlen_s : len ^ s ≠ 0 := (Real.rpow_pos_of_pos hlen0 s).ne'
    calc ν.real (openCarlesonBox a len) * ((Real.log (Real.exp 1 / len)) ^ α / len ^ s)
        = (2 + Real.pi) ^ (s + t) * (Real.log (Real.exp 1 / len)) ^ α *
            (ν.real (openCarlesonBox a len) * (1 / ((2 + Real.pi) ^ (s + t) * len ^ s))) := by
            field_simp [h2pi_st, hlen_s]
      _ ≤ (2 + Real.pi) ^ (s + t) * (2 ^ α * (Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2))) ^ α) *
            ∫ z in ball (0 : ℂ) 1,
              (1 - ‖w‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ w * z‖ ^ (s + t) ∂ν :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hlog_rpow (Real.rpow_nonneg h2pi_pos.le _))
              hint_box
              (mul_nonneg ENNReal.toReal_nonneg (by positivity))
              (mul_nonneg (Real.rpow_nonneg h2pi_pos.le _)
                (mul_nonneg (Real.rpow_nonneg zero_le_two α)
                  (Real.rpow_nonneg hlog_w_nonneg α)))
      _ = 2 ^ α * (2 + Real.pi) ^ (s + t) * logCarlesonKernelIntegral α s t ν w := by
            rw [logCarlesonKernelIntegral_def]; ring
  rw [logCarlesonRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top ν (openCarlesonBox a len)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal_bound

private lemma isLogCarlesonMeasure_of_kernel_bdd {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (ht : 0 < t) {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hbdd : ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1, logCarlesonKernelIntegral α s t ν a ≤ C) :
    IsLogCarlesonMeasure α s ν := by
  rcases hbdd with ⟨C, hC⟩
  set C₀ : ℝ := max C 0
  set B₁ : ℝ := 2 ^ α * (2 + Real.pi) ^ (s + t) * C₀
  set B₂ : ℝ := ν.real Set.univ * (Real.log (4 * Real.exp 1)) ^ α * 4 ^ s
  refine ⟨max B₁ B₂, fun a len hlen ↦ ?_⟩
  by_cases h4 : len ≤ 1 / 4
  · obtain ⟨hw_ball, _, hle⟩ := logCarlesonRatio_le_mul_kernel hα hs ht (ν := ν) a hlen.1 h4
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hCw : logCarlesonKernelIntegral α s t ν _ ≤ C₀ :=
      (hC _ hw_ball).trans (le_max_left C 0)
    have hmul : 2 ^ α * (2 + Real.pi) ^ (s + t) * logCarlesonKernelIntegral α s t ν _ ≤ B₁ :=
      mul_le_mul_of_nonneg_left hCw (by positivity)
    exact hmul.trans (le_max_left B₁ B₂)
  · push Not at h4
    exact (logCarlesonRatio_le_of_gt_quarter hα hs a h4 hlen.2).trans
      (ENNReal.ofReal_le_ofReal (le_max_right B₁ B₂))

private lemma isVanishingLogCarlesonMeasure_of_kernel_forall {α s t : ℝ} (hα : 0 ≤ α)
    (hs : 0 < s) (ht : 0 < t) {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hvan : ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ a ∈ ball (0 : ℂ) 1, δ < ‖a‖ → logCarlesonKernelIntegral α s t ν a < ε) :
    IsVanishingLogCarlesonMeasure α s ν := by
  rw [isVanishingLogCarlesonMeasure_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, _, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr0
  set M : ℝ := 2 ^ α * (2 + Real.pi) ^ (s + t)
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_mem, hδ⟩ := hvan (r / (2 * M)) (div_pos hr_pos (by positivity))
  set η : ℝ := min (1 / 4) (1 - δ)
  have hη_pos : 0 < η := lt_min (by norm_num) (sub_pos.mpr hδ_mem.2)
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with len hlen
  have hlen4 : len ≤ 1 / 4 := hlen.2.le.trans (min_le_left _ _)
  have hlen_δ : len < 1 - δ := lt_of_lt_of_le hlen.2 (min_le_right _ _)
  refine (iSup_le fun a ↦ ?_).trans hr_lt.le
  obtain ⟨hw_ball, hw_norm, hle⟩ := logCarlesonRatio_le_mul_kernel hα hs ht (ν := ν) a hlen.1 hlen4
  have hker_lt : logCarlesonKernelIntegral α s t ν _ < r / (2 * M) :=
    hδ _ hw_ball (by linarith)
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  calc M * logCarlesonKernelIntegral α s t ν _
      ≤ M * (r / (2 * M)) := mul_le_mul_of_nonneg_left hker_lt.le hM_pos.le
    _ = r / 2 := by field_simp [hM_pos.ne']
    _ ≤ r := by linarith

end KernelToCarleson

/-! ### Dyadic Annular Decomposition and From Carleson Box Conditions to Kernel Bounds -/

section CarlesonToKernel

private lemma tendsto_rpow_mul_log_exp_one_div_nhdsGT_zero {α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q) :
    Tendsto (fun x : ℝ ↦ x ^ q * (Real.log (Real.exp 1 / x)) ^ α)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have htend : Tendsto (fun x : ℝ ↦ x ^ q) (nhdsWithin 0 (Ioi 0)) (𝓝 ((0 : ℝ) ^ q)) :=
      ((Real.continuous_rpow_const hq.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hq.ne'] using htend
  · set p : ℝ := q / α
    have hp : 0 < p := div_pos hq hα_pos
    have hbase : Tendsto (fun x : ℝ ↦ x ^ p * (1 - Real.log x)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hp_tend : Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa [Real.zero_rpow hp.ne'] using
          ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
      have hlog_tend :
          Tendsto (fun x : ℝ ↦ Real.log x * x ^ p) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero hp
      simpa [mul_sub, mul_comm] using hp_tend.sub hlog_tend
    have hrpow : Tendsto (fun x : ℝ ↦ (x ^ p * (1 - Real.log x)) ^ α)
        (nhdsWithin 0 (Ioi 0)) (𝓝 ((0 : ℝ) ^ α)) :=
      ((Real.continuous_rpow_const hα).continuousAt.tendsto).comp hbase
    rw [Real.zero_rpow hα_pos.ne'] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (a := (1 : ℝ)) (b := (0 : ℝ)) zero_lt_one] with x hx
    obtain ⟨hx0, hx1⟩ := Set.mem_Ioc.mp hx
    have hlog_eq : Real.log (Real.exp 1 / x) = 1 - Real.log x := by
      rw [Real.log_div (Real.exp_ne_zero 1) hx0.ne', Real.log_exp]
    have hlog_nonneg : 0 ≤ 1 - Real.log x := by linarith [Real.log_nonpos hx0.le hx1]
    rw [hlog_eq, Real.mul_rpow (Real.rpow_nonneg hx0.le p) hlog_nonneg,
      ← Real.rpow_mul hx0.le p α]
    congr 2
    dsimp [p]
    field_simp [hα_pos.ne']

private lemma bddAbove_rpow_mul_log_exp_one_div_Ioc {α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc (0 : ℝ) 1, x ^ q * (Real.log (Real.exp 1 / x)) ^ α ≤ M := by
  have hlim := (tendsto_rpow_mul_log_exp_one_div_nhdsGT_zero hα hq).eventually
    (Iio_mem_nhds zero_lt_one)
  rcases Metric.mem_nhdsWithin_iff.mp hlim with ⟨δ, hδ_pos, hδ_sub⟩
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q * (Real.log (Real.exp 1 / x)) ^ α) (Icc δ' 1) := by
    refine (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (lt_of_lt_of_le hδ'_pos (Set.mem_Icc.mp hx).1).ne').mul ?_
    refine ContinuousOn.rpow_const ?_ (fun x hx ↦ Or.inl ?_)
    · exact Real.continuousOn_log.comp
        (continuousOn_const.div continuousOn_id fun x hx ↦
          (lt_of_lt_of_le hδ'_pos (Set.mem_Icc.mp hx).1).ne')
        (fun x hx ↦
          (div_pos (Real.exp_pos 1) (lt_of_lt_of_le hδ'_pos (Set.mem_Icc.mp hx).1)).ne')
    · exact (zero_lt_one.trans_le
        (one_le_log_exp_one_div_Ioc (lt_of_lt_of_le hδ'_pos (Set.mem_Icc.mp hx).1)
          (Set.mem_Icc.mp hx).2)).ne'
  rcases isCompact_Icc.bddAbove_image hcont with ⟨M₀, hM₀⟩
  refine ⟨max 1 M₀, zero_le_one.trans (le_max_left 1 M₀), fun x hx ↦ ?_⟩
  by_cases hsmall : x < δ'
  · have hmem : x ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, hx.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_of_lt_of_le hsmall (min_le_left δ 1)
    exact (hδ_sub hmem).le.trans (le_max_left 1 M₀)
  · push Not at hsmall
    exact (hM₀ (mem_image_of_mem _ ⟨hsmall, hx.2⟩)).trans (le_max_right 1 M₀)

private lemma kernelIntegral_le_of_norm_le_half {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha_half : ‖a‖ ≤ 1 / 2) :
    logCarlesonKernelIntegral α s t ν a ≤
      (Real.log ((4 / 3) * Real.exp 1)) ^ α * 2 ^ (s + t) * ν.real (ball (0 : ℂ) 1) := by
  obtain ⟨_, _, hpos, hle1⟩ := one_sub_norm_sq_bounds ha
  have hsq_ge : 3 / 4 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hpos hle1)
  have hlog_le : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α ≤
      (Real.log ((4 / 3) * Real.exp 1)) ^ α := by
    refine Real.rpow_le_rpow hlog_nonneg (Real.log_le_log (div_pos (Real.exp_pos 1) hpos) ?_) hα
    rw [div_le_iff₀ hpos]
    nlinarith [Real.exp_pos 1]
  have hint_le :
      ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν ≤
        ν.real (ball (0 : ℂ) 1) * 2 ^ (s + t) := by
    calc ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν
        ≤ ∫ _z in ball (0 : ℂ) 1, (2 : ℝ) ^ (s + t) ∂ν := by
            refine setIntegral_mono_on (integrableOn_logCarlesonKernel_ball hs ht ha)
              (integrableOn_const (hs := measure_ne_top ν _)) isOpen_ball.measurableSet ?_
            intro z hz
            have hlow : 1 / 2 ≤ ‖1 - starRingEnd ℂ a * z‖ := by
              linarith [(one_sub_norm_le_norm_one_sub_star_mul ha hz).1]
            have hnum : (1 - ‖a‖ ^ 2) ^ t ≤ 1 := Real.rpow_le_one hpos.le hle1 ht.le
            have hden : (1 / 2 : ℝ) ^ (s + t) ≤ ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) :=
              Real.rpow_le_rpow (by norm_num) hlow (by linarith)
            have h12 : (1 / 2 : ℝ) ^ (s + t) = ((2 : ℝ) ^ (s + t))⁻¹ := by
              rw [one_div, Real.inv_rpow zero_le_two]
            calc (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)
                ≤ 1 / (1 / 2 : ℝ) ^ (s + t) :=
                  div_le_div₀ zero_le_one hnum (Real.rpow_pos_of_pos (by norm_num) (s + t)) hden
              _ = 2 ^ (s + t) := by rw [h12, one_div, inv_inv]
      _ = ν.real (ball (0 : ℂ) 1) * 2 ^ (s + t) := by rw [setIntegral_const, smul_eq_mul]
  have hint_nonneg : 0 ≤
      ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν :=
    setIntegral_nonneg isOpen_ball.measurableSet fun z _ ↦
      div_nonneg (Real.rpow_nonneg hpos.le t) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [logCarlesonKernelIntegral_def]
  calc (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
        ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) ∂ν
      ≤ (Real.log ((4 / 3) * Real.exp 1)) ^ α * (ν.real (ball (0 : ℂ) 1) * 2 ^ (s + t)) :=
        mul_le_mul hlog_le hint_le hint_nonneg
          (Real.rpow_nonneg (hlog_nonneg.trans (Real.log_le_log (div_pos (Real.exp_pos 1) hpos)
            (by rw [div_le_iff₀ hpos]; nlinarith [Real.exp_pos 1]))) α)
    _ = (Real.log ((4 / 3) * Real.exp 1)) ^ α * 2 ^ (s + t) * ν.real (ball (0 : ℂ) 1) := by ring

private lemma sum_two_pow_neg_mul_le_geom {r : ℝ} (hr : 0 < r) (S : Finset ℕ) :
    ∑ k ∈ S, (2 : ℝ) ^ (-(k : ℝ) * r) ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ := by
  have hbase_nonneg : 0 ≤ (2 : ℝ) ^ (-r) := Real.rpow_nonneg zero_le_two _
  have hbase_lt : (2 : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr)
  have heq : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * r) = ((2 : ℝ) ^ (-r)) ^ k := fun k ↦ by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) k, ← Real.rpow_mul zero_le_two]
    ring_nf
  simp_rw [heq]
  exact (Summable.sum_le_tsum S (fun _ _ ↦ pow_nonneg hbase_nonneg _)
    (summable_geometric_of_lt_one hbase_nonneg hbase_lt)).trans_eq
      (tsum_geometric_of_lt_one hbase_nonneg hbase_lt)

private lemma setIntegral_biUnion_finset_le {ν : Measure ℂ}
    {f : ℂ → ℝ} (hf_nonneg : ∀ z : ℂ, 0 ≤ f z) {S : Finset ℕ} {A : ℕ → Set ℂ}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k))
    (hf_int : ∀ k ∈ S, IntegrableOn f (A k) ν) :
    ∫ z in (⋃ k ∈ S, A k), f z ∂ν ≤ ∑ k ∈ S, ∫ z in A k, f z ∂ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    have hU_eq : (⋃ j ∈ insert k S, A j) = A k ∪ (⋃ j ∈ S, A j) := by
      ext z; simp
    have hU_meas : MeasurableSet (⋃ j ∈ S, A j) :=
      Finset.measurableSet_biUnion S fun j _ ↦ hA_meas j
    have hU_int : IntegrableOn f (⋃ j ∈ S, A j) ν :=
      integrableOn_finset_iUnion.mpr fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj)
    have hAk_int : IntegrableOn f (A k) ν := hf_int k (Finset.mem_insert_self k S)
    have hsplit : A k ∪ (⋃ j ∈ S, A j) = A k ∪ ((⋃ j ∈ S, A j) \ A k) := by
      ext z; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hU_eq, hsplit,
      setIntegral_union Set.disjoint_sdiff_right (hU_meas.diff (hA_meas k)) hAk_int
        (hU_int.mono_set sdiff_subset),
      Finset.sum_insert hk]
    have hdiff_le : ∫ z in (⋃ j ∈ S, A j) \ A k, f z ∂ν ≤ ∫ z in (⋃ j ∈ S, A j), f z ∂ν :=
      setIntegral_mono_set hU_int (Eventually.of_forall hf_nonneg)
        (Eventually.of_forall sdiff_subset)
    linarith [ih fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj)]

private lemma norm_one_sub_star_mul_ge_of_annulus_shell {a z : ℂ} (ha_lo : 1 / 2 < ‖a‖)
    (ha_hi : ‖a‖ < 1) (hz_ball : z ∈ ball (0 : ℂ) 1)
    {len_prev len_cur : ℝ} (hlen_prev_pos : 0 < len_prev) (hlen_prev_le1 : len_prev ≤ 1)
    (hlen_cur_le1 : len_cur ≤ 1)
    (hz_in : z ∈ openCarlesonBox (argTurn a - len_cur / 2) len_cur)
    (hz_out : z ∉ openCarlesonBox (argTurn a - len_prev / 2) len_prev) :
    (1 / 2) * len_prev ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_hi
  by_cases hz_half : ‖z‖ ≤ 1 / 2
  · have hlow : 1 / 2 ≤ ‖1 - starRingEnd ℂ a * z‖ := by
      linarith [(one_sub_norm_le_norm_one_sub_star_mul ha_ball hz_ball).2]
    calc (1 / 2) * len_prev ≤ (1 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hlen_prev_le1 (by norm_num)
      _ = 1 / 2 := mul_one _
      _ ≤ ‖1 - starRingEnd ℂ a * z‖ := hlow
  · push Not at hz_half
    by_cases hrad_prev : 1 - len_prev < ‖z‖
    · have harc_not : argProj z ∉ circleArc (argTurn a - len_prev / 2) len_prev :=
        fun harc ↦ hz_out ⟨hz_ball, harc, hrad_prev⟩
      rcases mem_circleArc_iff.mp (mem_openCarlesonBox_iff.mp hz_in).2.1 with
        ⟨t_ang, ht_ang, hzt⟩
      have ht_le_half : |t_ang - argTurn a| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [ht_ang.1], by linarith [ht_ang.2]⟩
      have ht_far : len_prev / 2 ≤ |t_ang - argTurn a| := by
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        exact harc_not (mem_circleArc_iff.mpr
          ⟨t_ang, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, hzt⟩)
      set ζ₀ : ℂ := Complex.exp (2 * Real.pi * I * (argTurn a : ℂ))
      have hζ₀_norm : ‖ζ₀‖ = 1 := by
        dsimp [ζ₀]
        rw [show 2 * (Real.pi : ℂ) * I * (argTurn a : ℂ) =
          ((2 * Real.pi * argTurn a : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
      have hchord : 2 * len_prev ≤ ‖argProj z - ζ₀‖ := by
        rw [hzt]
        linarith [four_mul_abs_le_norm_exp_two_pi_sub ht_le_half]
      set u : ℂ := starRingEnd ℂ ζ₀ * argProj z
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_mul, RingHomIsometric.norm_map, hζ₀_norm, norm_argProj, mul_one]
      have hζ₀_conj : ζ₀ * starRingEnd ℂ ζ₀ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ₀_norm]
        norm_num
      have hu_sub : ‖(1 : ℂ) - u‖ = ‖argProj z - ζ₀‖ := by
        calc ‖(1 : ℂ) - u‖ = ‖ζ₀‖ * ‖(1 : ℂ) - u‖ := by rw [hζ₀_norm, one_mul]
          _ = ‖ζ₀ * ((1 : ℂ) - u)‖ := (norm_mul _ _).symm
          _ = ‖ζ₀ - argProj z‖ := by
              congr 1; dsimp [u]
              rw [mul_sub, mul_one, ← mul_assoc, hζ₀_conj, one_mul]
          _ = ‖argProj z - ζ₀‖ := norm_sub_rev _ _
      have ha_polar : a = (‖a‖ : ℂ) * ζ₀ := by
        have hane : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        dsimp [ζ₀]
        rw [exp_two_pi_I_mul_argTurn, argProj_of_ne_zero hane,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
      have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hz_polar : (‖z‖ : ℂ) * argProj z = z := by
        rw [argProj_of_ne_zero hzne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
      have hker_eq : ‖1 - starRingEnd ℂ a * z‖ = ‖(1 : ℂ) - ((‖a‖ * ‖z‖ : ℝ) : ℂ) * u‖ := by
        congr 1
        conv_lhs => rw [ha_polar, ← hz_polar]
        dsimp [u]
        rw [map_mul, Complex.conj_ofReal]
        push_cast; ring
      have hr_gt : 1 / 4 < ‖a‖ * ‖z‖ := by nlinarith
      have hsq := norm_one_sub_r_mul_unit_sq (r := ‖a‖ * ‖z‖) hu_norm
      rw [← hker_eq, hu_sub] at hsq
      have hchord_sq : (2 * len_prev) ^ 2 ≤ ‖argProj z - ζ₀‖ ^ 2 := by
        nlinarith [hlen_prev_pos]
      have hprod_sq : (1 / 4) * (2 * len_prev) ^ 2 ≤ (‖a‖ * ‖z‖) * ‖argProj z - ζ₀‖ ^ 2 := by
        nlinarith [hlen_prev_pos]
      have hsq_ge : len_prev ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖a‖ * ‖z‖)]
      have hlin : len_prev ≤ ‖1 - starRingEnd ℂ a * z‖ := by
        nlinarith [norm_nonneg (1 - starRingEnd ℂ a * z), hlen_prev_pos]
      linarith
    · push Not at hrad_prev
      have hlow := (one_sub_norm_le_norm_one_sub_star_mul ha_ball hz_ball).2
      linarith [hlow, hrad_prev]

private lemma kernelIntegral_le_of_carleson_bounds {α s t C_small C_glob ℓ₀ : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hC_small : 0 ≤ C_small) (hC_glob : 0 ≤ C_glob)
    (hℓ₀_pos : 0 < ℓ₀)
    {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hbound_small : ∀ b : ℝ, ∀ len ∈ Ioo (0 : ℝ) ℓ₀,
      logCarlesonRatio α s ν b len ≤ ENNReal.ofReal C_small)
    (hbound_glob : ∀ b : ℝ, ∀ len ∈ Ioc (0 : ℝ) 1,
      logCarlesonRatio α s ν b len ≤ ENNReal.ofReal C_glob)
    {a : ℂ} (ha_lo : 1 / 2 < ‖a‖) (ha_hi : ‖a‖ < 1)
    (hδ_lt : 1 - ‖a‖ < ℓ₀ ^ 2 / 2) :
    logCarlesonKernelIntegral α s t ν a ≤
      (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α * (2 * (1 - ‖a‖)) ^ t * ν.real {0} +
        2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ +
        2 ^ t * 4 ^ (s + t) * C_glob * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ *
          ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) := by
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_hi
  obtain ⟨hsq_ge_δ, hsq_le_2δ, hsq_pos, hsq_le1⟩ := one_sub_norm_sq_bounds ha_ball
  set δ : ℝ := 1 - ‖a‖
  have hδ_pos : 0 < δ := sub_pos.mpr ha_hi
  have hδ_half : δ < 1 / 2 := by dsimp [δ]; linarith
  have hex_K : ∃ k : ℕ, 1 ≤ (2 : ℝ) ^ k * δ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
    exact ⟨k, by rw [div_lt_iff₀ hδ_pos] at hk; linarith⟩
  set K : ℕ := Nat.find hex_K
  have hK_spec : 1 ≤ (2 : ℝ) ^ K * δ := Nat.find_spec hex_K
  have hK_ge1 : 1 ≤ K := by
    by_contra hK0
    have h0 : K = 0 := by omega
    rw [h0, pow_zero, one_mul] at hK_spec
    linarith
  have hKm1_lt : (2 : ℝ) ^ (K - 1) * δ < 1 := lt_of_not_ge (Nat.find_min hex_K (by omega))
  have hK_lt2 : (2 : ℝ) ^ K * δ < 2 := by
    have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hK_ge1]
    rw [hpow]; linarith
  set θ₀ : ℝ := argTurn a
  let len : ℕ → ℝ := fun k ↦ min 1 ((2 : ℝ) ^ k * δ)
  let B : ℕ → Set ℂ := fun k ↦ openCarlesonBox (θ₀ - len k / 2) (len k)
  let A : ℕ → Set ℂ := fun k ↦ if k = 1 then B 1 else B k \ B (k - 1)
  have hlen_pos : ∀ k : ℕ, 0 < len k := fun k ↦ lt_min zero_lt_one (by positivity)
  have hlen_le1 : ∀ k : ℕ, len k ≤ 1 := fun k ↦ min_le_left _ _
  have hlen_eq : ∀ {k : ℕ}, k ≤ K - 1 → len k = (2 : ℝ) ^ k * δ := fun {k} hk ↦ by
    dsimp [len]
    refine min_eq_right (le_of_lt (lt_of_le_of_lt ?_ hKm1_lt))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hδ_pos.le
  have hlen_K : len K = 1 := min_eq_left hK_spec
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun _ ↦ measurableSet_openCarlesonBox
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    dsimp [A]; split_ifs
    · exact hB_meas 1
    · exact (hB_meas k).diff (hB_meas (k - 1))
  have hA_sub_B : ∀ k : ℕ, A k ⊆ B k := fun k ↦ by
    dsimp [A]; split_ifs with hk1
    · subst hk1; exact Subset.rfl
    · exact sdiff_subset
  have hB_mono : ∀ {j k : ℕ}, j ≤ k → B j ⊆ B k := by
    intro j k hjk z hz
    have hlen_jk : len j ≤ len k :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hjk) hδ_pos.le)
    rw [mem_openCarlesonBox_iff] at hz ⊢
    refine ⟨hz.1, ?_, by linarith [hz.2.2]⟩
    rcases mem_circleArc_iff.mp hz.2.1 with ⟨t_ang, ht_ang, hzt⟩
    exact mem_circleArc_iff.mpr
      ⟨t_ang, ⟨by linarith [ht_ang.1], by linarith [ht_ang.2]⟩, hzt⟩
  have hBK_eq : B K = ball (0 : ℂ) 1 \ {0} := by
    dsimp [B]; rw [hlen_K, openCarlesonBox_len_one]
  have hBK_cover : B K ⊆ ⋃ k ∈ Finset.Icc 1 K, A k := by
    intro z hz
    classical
    have hex_mem : ∃ k : ℕ, 1 ≤ k ∧ z ∈ B k := ⟨K, hK_ge1, hz⟩
    set m : ℕ := Nat.find hex_mem
    obtain ⟨hm1, hmB⟩ := Nat.find_spec hex_mem
    have hmK : m ≤ K := Nat.find_min' hex_mem ⟨hK_ge1, hz⟩
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmK⟩, ?_⟩
    dsimp [A]; split_ifs with hm_eq1
    · change z ∈ B m at hmB; rwa [hm_eq1] at hmB
    · refine ⟨hmB, fun hm_prev ↦ ?_⟩
      exact (Nat.find_min hex_mem (by omega : m - 1 < m)) ⟨by omega, hm_prev⟩
  have hdist_low : ∀ k ∈ Finset.Icc 1 K, ∀ z ∈ A k,
      (1 / 4) * ((2 : ℝ) ^ k * δ) ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    intro k hk z hzA
    have hk_bounds := Finset.mem_Icc.mp hk
    have hzB : z ∈ B k := hA_sub_B k hzA
    have hz_ball : z ∈ ball (0 : ℂ) 1 := openCarlesonBox_subset_ball hzB
    by_cases hk1 : k = 1
    · subst hk1
      have hlow := (one_sub_norm_le_norm_one_sub_star_mul ha_ball hz_ball).1
      dsimp [δ] at hlow ⊢
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hz_not_prev : z ∉ B (k - 1) := by
        dsimp [A] at hzA
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1] at hzA
        exact hzA.2
      have hlen_prev : len (k - 1) = (2 : ℝ) ^ (k - 1) * δ := hlen_eq (by omega)
      have h2k_eq : (2 : ℝ) ^ k * δ = 2 * len (k - 1) := by
        rw [hlen_prev, show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        ring
      have hshell := norm_one_sub_star_mul_ge_of_annulus_shell ha_lo ha_hi hz_ball
        (hlen_pos (k - 1)) (hlen_le1 (k - 1)) (hlen_le1 k) hzB hz_not_prev
      rw [h2k_eq]; linarith
  let f : ℂ → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)
  have hf_int : IntegrableOn f (ball (0 : ℂ) 1) ν :=
    integrableOn_logCarlesonKernel_ball hs ht ha_ball
  have hf_nonneg : ∀ z : ℂ, 0 ≤ f z := fun z ↦
    div_nonneg (Real.rpow_nonneg hsq_pos.le t) (Real.rpow_nonneg (norm_nonneg _) _)
  have hlog_a_nonneg : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hsq_pos hsq_le1)
  have hlog_δ_nonneg : 0 ≤ Real.log (Real.exp 1 / δ) :=
    zero_le_one.trans (one_le_log_exp_one_div_Ioc hδ_pos (by linarith : δ ≤ 1))
  have hlog_a_le_δ : Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) ≤ Real.log (Real.exp 1 / δ) :=
    Real.log_le_log (div_pos (Real.exp_pos 1) hsq_pos)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ_pos hsq_ge_δ)
  have hball_split : ball (0 : ℂ) 1 = ({0} : Set ℂ) ∪ B K := by
    rw [hBK_eq, Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr (mem_ball_self one_pos))]
  have hBK_sub_ball : B K ⊆ ball (0 : ℂ) 1 := by
    rw [hball_split]; exact Set.subset_union_right
  have hdisj : Disjoint ({0} : Set ℂ) (B K) := by
    rw [hBK_eq]; exact Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
  have hint_split : ∫ z in ball (0 : ℂ) 1, f z ∂ν =
      ν.real {0} * (1 - ‖a‖ ^ 2) ^ t + ∫ z in B K, f z ∂ν := by
    rw [hball_split, setIntegral_union hdisj (hB_meas K)
      (hf_int.mono_set (Set.singleton_subset_iff.mpr (mem_ball_self one_pos)))
      (hf_int.mono_set hBK_sub_ball)]
    congr 1
    rw [setIntegral_congr_fun (g := fun _ : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t) (measurableSet_singleton 0)
        (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; dsimp [f]; simp),
      setIntegral_const, smul_eq_mul]
  have hint_BK_le : ∫ z in B K, f z ∂ν ≤ ∑ k ∈ Finset.Icc 1 K, ∫ z in A k, f z ∂ν := by
    calc ∫ z in B K, f z ∂ν
        ≤ ∫ z in (⋃ k ∈ Finset.Icc 1 K, A k), f z ∂ν :=
          setIntegral_mono_set
            (integrableOn_finset_iUnion.mpr fun k hk ↦ hf_int.mono_set
              ((hA_sub_B k).trans ((hB_mono (Finset.mem_Icc.mp hk).2).trans hBK_sub_ball)))
            (Eventually.of_forall hf_nonneg) (Eventually.of_forall hBK_cover)
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∫ z in A k, f z ∂ν :=
          setIntegral_biUnion_finset_le hf_nonneg hA_meas fun k hk ↦ hf_int.mono_set
            ((hA_sub_B k).trans ((hB_mono (Finset.mem_Icc.mp hk).2).trans hBK_sub_ball))
  have hterm_bound : ∀ k ∈ Finset.Icc 1 K,
      (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in A k, f z ∂ν ≤
        2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(k : ℝ) * t) +
          2 ^ t * 4 ^ (s + t) * C_glob *
            ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) *
            (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hlen_k_pos : 0 < len k := hlen_pos k
    have hlen_k_le1 : len k ≤ 1 := hlen_le1 k
    have hlog_k_ge1 : 1 ≤ Real.log (Real.exp 1 / len k) :=
      one_le_log_exp_one_div_Ioc hlen_k_pos hlen_k_le1
    have hlog_k_pos : 0 < Real.log (Real.exp 1 / len k) := zero_lt_one.trans_le hlog_k_ge1
    have hden_k_pos : 0 < (Real.log (Real.exp 1 / len k)) ^ α := Real.rpow_pos_of_pos hlog_k_pos α
    have hbox_meas_le : ∀ {C : ℝ}, 0 ≤ C →
        logCarlesonRatio α s ν (θ₀ - len k / 2) (len k) ≤ ENNReal.ofReal C →
        ν.real (A k) ≤
          C * ((2 : ℝ) ^ ((k : ℝ) * s) * δ ^ s) / (Real.log (Real.exp 1 / len k)) ^ α := by
      intro C hC hratio
      have hreal_B : ν.real (B k) * ((Real.log (Real.exp 1 / len k)) ^ α / (len k) ^ s) ≤ C := by
        rw [logCarlesonRatio_def,
          ← ENNReal.ofReal_toReal (measure_ne_top ν (B k)),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hratio
        exact (ENNReal.ofReal_le_ofReal_iff hC).mp hratio
      have hA_le_B : ν.real (A k) ≤ ν.real (B k) :=
        ENNReal.toReal_mono (measure_ne_top ν (B k)) (measure_mono (hA_sub_B k))
      have hlen_s : (len k) ^ s ≤ (2 : ℝ) ^ ((k : ℝ) * s) * δ ^ s := by
        calc (len k) ^ s ≤ ((2 : ℝ) ^ k * δ) ^ s :=
              Real.rpow_le_rpow hlen_k_pos.le (min_le_right _ _) hs.le
          _ = ((2 : ℝ) ^ (k : ℝ)) ^ s * δ ^ s := by
              rw [Real.mul_rpow (by positivity) hδ_pos.le, Real.rpow_natCast]
          _ = (2 : ℝ) ^ ((k : ℝ) * s) * δ ^ s := by rw [← Real.rpow_mul zero_le_two]
      have h1 : ν.real (A k) * ((Real.log (Real.exp 1 / len k)) ^ α / (len k) ^ s) ≤ C :=
        (mul_le_mul_of_nonneg_right hA_le_B (by positivity)).trans hreal_B
      rw [le_div_iff₀ hden_k_pos]
      calc ν.real (A k) * (Real.log (Real.exp 1 / len k)) ^ α
          = ν.real (A k) * ((Real.log (Real.exp 1 / len k)) ^ α / (len k) ^ s) * (len k) ^ s := by
              have hls : (len k) ^ s ≠ 0 := (Real.rpow_pos_of_pos hlen_k_pos s).ne'
              field_simp [hls]
        _ ≤ C * ((2 : ℝ) ^ ((k : ℝ) * s) * δ ^ s) :=
              mul_le_mul h1 hlen_s (Real.rpow_nonneg hlen_k_pos.le s) hC
    have hpt_bound : ∫ z in A k, f z ∂ν ≤
        ν.real (A k) * (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s)) := by
      calc ∫ z in A k, f z ∂ν
          ≤ ∫ _z in A k, (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s)) ∂ν := by
              refine setIntegral_mono_on
                (hf_int.mono_set ((hA_sub_B k).trans ((hB_mono hk_bounds.2).trans hBK_sub_ball)))
                (integrableOn_const (hs := measure_ne_top ν _)) (hA_meas k) ?_
              intro z hzA
              have hd := hdist_low k hk z hzA
              have hd_pos : 0 < (1 / 4) * ((2 : ℝ) ^ k * δ) := by positivity
              have hnum : (1 - ‖a‖ ^ 2) ^ t ≤ (2 * δ) ^ t :=
                Real.rpow_le_rpow hsq_pos.le hsq_le_2δ ht.le
              have hden : ((1 / 4) * ((2 : ℝ) ^ k * δ)) ^ (s + t) ≤
                  ‖1 - starRingEnd ℂ a * z‖ ^ (s + t) :=
                Real.rpow_le_rpow hd_pos.le hd (by linarith)
              calc f z ≤ (2 * δ) ^ t / ((1 / 4) * ((2 : ℝ) ^ k * δ)) ^ (s + t) :=
                    div_le_div₀ (Real.rpow_nonneg (by positivity) t) hnum
                      (Real.rpow_pos_of_pos hd_pos (s + t)) hden
                _ = 2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s) := by
                    rw [Real.mul_rpow zero_le_two hδ_pos.le,
                      Real.mul_rpow (by norm_num) (by positivity),
                      Real.mul_rpow (by positivity) hδ_pos.le,
                      one_div, Real.inv_rpow (by norm_num),
                      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                      Real.rpow_add hδ_pos,
                      show -(k : ℝ) * (s + t) = -((k : ℝ) * (s + t)) by ring,
                      Real.rpow_neg zero_le_two, Real.rpow_neg hδ_pos.le]
                    have h2t : (2 : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two t).ne'
                    have h4st : (4 : ℝ) ^ (s + t) ≠ 0 :=
                      (Real.rpow_pos_of_pos (by norm_num) (s + t)).ne'
                    have h2kst : (2 : ℝ) ^ ((k : ℝ) * (s + t)) ≠ 0 :=
                      (Real.rpow_pos_of_pos zero_lt_two _).ne'
                    have hδs : δ ^ s ≠ 0 := (Real.rpow_pos_of_pos hδ_pos s).ne'
                    have hδt : δ ^ t ≠ 0 := (Real.rpow_pos_of_pos hδ_pos t).ne'
                    field_simp [h2t, h4st, h2kst, hδs, hδt]
        _ = ν.real (A k) * (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s)) := by
              rw [setIntegral_const, smul_eq_mul]
    have hcombine : ∀ {C : ℝ}, 0 ≤ C →
        logCarlesonRatio α s ν (θ₀ - len k / 2) (len k) ≤ ENNReal.ofReal C →
        (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in A k, f z ∂ν ≤
          2 ^ t * 4 ^ (s + t) * C * (2 : ℝ) ^ (-(k : ℝ) * t) *
            (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α := by
      intro C hC hratio
      have hA_bd := hbox_meas_le hC hratio
      have hmul1 : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in A k, f z ∂ν ≤
          (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
            (ν.real (A k) * (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s))) :=
        mul_le_mul_of_nonneg_left hpt_bound (Real.rpow_nonneg hlog_a_nonneg α)
      refine hmul1.trans ?_
      have hmul2 : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
          (ν.real (A k) * (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s))) ≤
            (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
              ((C * ((2 : ℝ) ^ ((k : ℝ) * s) * δ ^ s) / (Real.log (Real.exp 1 / len k)) ^ α) *
                (2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ (-(k : ℝ) * (s + t)) * δ ^ (-s))) := by
        gcongr
      refine hmul2.trans_eq ?_
      rw [Real.div_rpow hlog_a_nonneg hlog_k_pos.le, Real.rpow_neg hδ_pos.le,
        show -(k : ℝ) * (s + t) = -((k : ℝ) * s) + (-(k : ℝ) * t) by ring,
        Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two]
      have hδs : δ ^ s ≠ 0 := (Real.rpow_pos_of_pos hδ_pos s).ne'
      have h2ks : (2 : ℝ) ^ ((k : ℝ) * s) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      have hlogk : (Real.log (Real.exp 1 / len k)) ^ α ≠ 0 := hden_k_pos.ne'
      field_simp [hδs, h2ks, hlogk]
    by_cases hk_half : k ≤ K / 2
    · have hk_lt_K : k ≤ K - 1 := by omega
      have hlen_k_eq : len k = (2 : ℝ) ^ k * δ := hlen_eq hk_lt_K
      have hlen_sq_le : (len k) ^ 2 ≤ 2 * δ := by
        calc (len k) ^ 2 = (2 : ℝ) ^ (2 * k) * δ ^ 2 := by
              rw [hlen_k_eq, mul_pow, ← pow_mul, mul_comm k 2]
          _ ≤ (2 : ℝ) ^ K * δ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (sq_nonneg δ)
          _ = ((2 : ℝ) ^ K * δ) * δ := by ring
          _ ≤ 2 * δ := mul_le_mul_of_nonneg_right hK_lt2.le hδ_pos.le
      have hlen_lt_ℓ₀ : len k < ℓ₀ := by
        have hsq_lt : (len k) ^ 2 < ℓ₀ ^ 2 := by linarith
        nlinarith [hlen_k_pos, hℓ₀_pos]
      have hlog_ratio_le :
          (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α ≤
            (2 : ℝ) ^ α := by
        have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have harg_le : Real.exp 1 / (1 - ‖a‖ ^ 2) ≤ (Real.exp 1 / len k) ^ (2 : ℕ) := by
          rw [div_pow, div_le_div_iff₀ hsq_pos (sq_pos_of_pos hlen_k_pos)]
          have h2d : 2 * δ ≤ Real.exp 1 * (1 - ‖a‖ ^ 2) :=
            mul_le_mul hexp2 hsq_ge_δ hδ_pos.le (Real.exp_pos 1).le
          calc Real.exp 1 * (len k) ^ 2 ≤ Real.exp 1 * (2 * δ) :=
                mul_le_mul_of_nonneg_left hlen_sq_le (Real.exp_pos 1).le
            _ ≤ Real.exp 1 * (Real.exp 1 * (1 - ‖a‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left h2d (Real.exp_pos 1).le
            _ = Real.exp 1 ^ 2 * (1 - ‖a‖ ^ 2) := by ring
        have hlog_le :
            Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) ≤ 2 * Real.log (Real.exp 1 / len k) := by
          calc Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))
              ≤ Real.log ((Real.exp 1 / len k) ^ (2 : ℕ)) :=
                Real.log_le_log (div_pos (Real.exp_pos 1) hsq_pos) harg_le
            _ = 2 * Real.log (Real.exp 1 / len k) := by rw [Real.log_pow]; norm_num
        refine Real.rpow_le_rpow (div_nonneg hlog_a_nonneg hlog_k_pos.le) ?_ hα
        rw [div_le_iff₀ hlog_k_pos]
        exact hlog_le
      have hstep := hcombine hC_small (hbound_small _ _ ⟨hlen_k_pos, hlen_lt_ℓ₀⟩)
      have hle1 : 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ (-(k : ℝ) * t) *
          (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α ≤
            2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(k : ℝ) * t) := by
        calc 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ (-(k : ℝ) * t) *
              (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α
            ≤ 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ (-(k : ℝ) * t) * (2 : ℝ) ^ α :=
              mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity)
          _ = 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(k : ℝ) * t) := by ring
      exact hstep.trans (le_add_of_le_of_nonneg hle1 (by positivity))
    · push Not at hk_half
      have hlog_ratio_le :
          (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α ≤
            (Real.log (Real.exp 1 / δ)) ^ α := by
        refine Real.rpow_le_rpow (div_nonneg hlog_a_nonneg hlog_k_pos.le) ?_ hα
        exact (div_le_self hlog_a_nonneg hlog_k_ge1).trans hlog_a_le_δ
      have h2K_neg : (2 : ℝ) ^ (-(K : ℝ)) ≤ δ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_le_iff_one_le_mul₀' (by positivity)]
        exact hK_spec
      have hpow_split : (2 : ℝ) ^ (-(k : ℝ) * t) ≤
          δ ^ (t / 4) * (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) := by
        have hkt : -(k : ℝ) * t = -(k : ℝ) * (t / 2) + -(k : ℝ) * (t / 2) := by ring
        have hK_le_2k : (K : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * k)
        have hhalf_le : (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) ≤ (2 : ℝ) ^ (-(K : ℝ) * (t / 4)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith
        have hK_bound : (2 : ℝ) ^ (-(K : ℝ) * (t / 4)) ≤ δ ^ (t / 4) := by
          rw [show -(K : ℝ) * (t / 4) = (-(K : ℝ)) * (t / 4) by ring, Real.rpow_mul zero_le_two]
          exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2K_neg (by linarith)
        rw [hkt, Real.rpow_add zero_lt_two]
        exact mul_le_mul_of_nonneg_right (hhalf_le.trans hK_bound) (Real.rpow_nonneg zero_le_two _)
      have hstep := hcombine hC_glob (hbound_glob _ _ ⟨hlen_k_pos, hlen_k_le1⟩)
      have hle2 : 2 ^ t * 4 ^ (s + t) * C_glob * (2 : ℝ) ^ (-(k : ℝ) * t) *
          (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α ≤
            2 ^ t * 4 ^ (s + t) * C_glob *
              ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) *
              (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) := by
        calc 2 ^ t * 4 ^ (s + t) * C_glob * (2 : ℝ) ^ (-(k : ℝ) * t) *
              (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) / Real.log (Real.exp 1 / len k)) ^ α
            ≤ 2 ^ t * 4 ^ (s + t) * C_glob * (δ ^ (t / 4) * (2 : ℝ) ^ (-(k : ℝ) * (t / 2))) *
                (Real.log (Real.exp 1 / δ)) ^ α :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_split (by positivity))
                hlog_ratio_le (Real.rpow_nonneg (div_nonneg hlog_a_nonneg hlog_k_pos.le) α)
                (by positivity)
          _ = 2 ^ t * 4 ^ (s + t) * C_glob *
                ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) *
                (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) := by dsimp [δ]; ring
      exact hstep.trans (le_add_of_nonneg_of_le (by positivity) hle2)
  have hlog0_le : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * (ν.real {0} * (1 - ‖a‖ ^ 2) ^ t) ≤
      (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α * (2 * (1 - ‖a‖)) ^ t * ν.real {0} := by
    calc (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * (ν.real {0} * (1 - ‖a‖ ^ 2) ^ t)
        ≤ (Real.log (Real.exp 1 / δ)) ^ α * (ν.real {0} * (2 * δ) ^ t) :=
          mul_le_mul (Real.rpow_le_rpow hlog_a_nonneg hlog_a_le_δ hα)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsq_pos.le hsq_le_2δ ht.le)
              ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hsq_pos.le t))
            (Real.rpow_nonneg hlog_δ_nonneg α)
      _ = (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α * (2 * (1 - ‖a‖)) ^ t * ν.real {0} := by
          dsimp [δ]; ring
  rw [logCarlesonKernelIntegral_def, hint_split, mul_add]
  have hsum_le : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in B K, f z ∂ν ≤
      2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ +
        2 ^ t * 4 ^ (s + t) * C_glob * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ *
          ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) := by
    calc (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in B K, f z ∂ν
        ≤ (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
            ∑ k ∈ Finset.Icc 1 K, ∫ z in A k, f z ∂ν :=
          mul_le_mul_of_nonneg_left hint_BK_le (Real.rpow_nonneg hlog_a_nonneg α)
      _ = ∑ k ∈ Finset.Icc 1 K,
            (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α * ∫ z in A k, f z ∂ν :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(k : ℝ) * t) +
              2 ^ t * 4 ^ (s + t) * C_glob *
                ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) *
                (2 : ℝ) ^ (-(k : ℝ) * (t / 2))) :=
          Finset.sum_le_sum hterm_bound
      _ = (2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α) *
            ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ) * t) +
          (2 ^ t * 4 ^ (s + t) * C_glob *
            ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α)) *
            ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ) * (t / 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α) * (1 - (2 : ℝ) ^ (-t))⁻¹ +
          (2 ^ t * 4 ^ (s + t) * C_glob *
            ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α)) *
            (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_two_pow_neg_mul_le_geom ht _) (by positivity))
            (mul_le_mul_of_nonneg_left
              (sum_two_pow_neg_mul_le_geom (half_pos ht) _) (by positivity))
      _ = 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ +
          2 ^ t * 4 ^ (s + t) * C_glob * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ *
            ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) := by ring
  linarith

private lemma kernel_bdd_of_isLogCarlesonMeasure {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hcarl : IsLogCarlesonMeasure α s ν) :
    ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1, logCarlesonKernelIntegral α s t ν a ≤ C := by
  rcases hcarl with ⟨C, hC⟩
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  obtain ⟨M₁, _, hM₁⟩ := bddAbove_rpow_mul_log_exp_one_div_Ioc hα ht
  obtain ⟨M₂, _, hM₂⟩ := bddAbove_rpow_mul_log_exp_one_div_Ioc hα (by linarith : 0 < t / 4)
  set B_in : ℝ := (Real.log ((4 / 3) * Real.exp 1)) ^ α * 2 ^ (s + t) * ν.real (ball (0 : ℂ) 1)
  set B_out : ℝ := 2 ^ t * M₁ * ν.real {0} +
    2 ^ t * 4 ^ (s + t) * C₀ * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ +
    2 ^ t * 4 ^ (s + t) * C₀ * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ * M₂
  refine ⟨max B_in B_out, fun a ha ↦ ?_⟩
  by_cases ha_half : ‖a‖ ≤ 1 / 2
  · exact (kernelIntegral_le_of_norm_le_half hα hs ht ha ha_half).trans (le_max_left B_in B_out)
  · push Not at ha_half
    have ha_hi : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hδ_mem : 1 - ‖a‖ ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ha_hi, by linarith⟩
    have hmaster := kernelIntegral_le_of_carleson_bounds hα hs ht hC₀ hC₀ zero_lt_one
      (fun b len hlen ↦
        (hC b len ⟨hlen.1, hlen.2.le⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
      (fun b len hlen ↦ (hC b len hlen).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
      ha_half ha_hi (by linarith)
    have h0_bd : (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α * (2 * (1 - ‖a‖)) ^ t * ν.real {0} ≤
        2 ^ t * M₁ * ν.real {0} := by
      rw [Real.mul_rpow zero_le_two hδ_mem.1.le]
      have h1 := hM₁ (1 - ‖a‖) hδ_mem
      calc (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α * (2 ^ t * (1 - ‖a‖) ^ t) * ν.real {0}
          = 2 ^ t * ((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) * ν.real {0} := by
              ring
        _ ≤ 2 ^ t * M₁ * ν.real {0} := by
              gcongr
    have h2_bd :
        2 ^ t * 4 ^ (s + t) * C₀ * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ *
          ((1 - ‖a‖) ^ (t / 4) * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α) ≤
        2 ^ t * 4 ^ (s + t) * C₀ * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ * M₂ := by
      have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(t / 2)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      exact mul_le_mul_of_nonneg_left (hM₂ (1 - ‖a‖) hδ_mem) (by positivity)
    exact (by linarith : logCarlesonKernelIntegral α s t ν a ≤ B_out).trans
      (le_max_right B_in B_out)

private lemma kernel_forall_of_isVanishingLogCarlesonMeasure {α s t : ℝ} (hα : 0 ≤ α)
    (hs : 0 < s) (ht : 0 < t) {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hvan : IsVanishingLogCarlesonMeasure α s ν) :
    ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ a ∈ ball (0 : ℂ) 1, δ < ‖a‖ → logCarlesonKernelIntegral α s t ν a < ε := by
  intro ε hε
  rcases hvan.isLogCarlesonMeasure with ⟨C_raw, hC_raw⟩
  set C_glob : ℝ := max C_raw 1
  have hC_glob : 0 < C_glob := zero_lt_one.trans_le (le_max_right C_raw 1)
  have hpos_t : 0 < 1 - (2 : ℝ) ^ (-t) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr ht))
  have hpos_t2 : 0 < 1 - (2 : ℝ) ^ (-(t / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set K₁ : ℝ := 2 ^ t * 4 ^ (s + t) * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹
  have hK₁_pos : 0 < K₁ := by positivity
  set C_small : ℝ := ε / (3 * K₁)
  have hC_small_pos : 0 < C_small := by positivity
  have hvan_ev := (isVanishingLogCarlesonMeasure_iff.mp hvan).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hC_small_pos))
  rcases Metric.mem_nhdsWithin_iff.mp hvan_ev with ⟨r₀, hr₀_pos, hr₀_sub⟩
  set ℓ₀ : ℝ := min r₀ 1
  have hℓ₀_pos : 0 < ℓ₀ := lt_min hr₀_pos zero_lt_one
  have hbound_small : ∀ b : ℝ, ∀ len ∈ Ioo (0 : ℝ) ℓ₀,
      logCarlesonRatio α s ν b len ≤ ENNReal.ofReal C_small := by
    intro b len hlen
    have hball : len ∈ Metric.ball (0 : ℝ) r₀ ∩ Ioi 0 := by
      refine ⟨?_, hlen.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlen.1]
      exact lt_of_lt_of_le hlen.2 (min_le_left r₀ 1)
    exact (le_iSup (fun b' ↦ logCarlesonRatio α s ν b' len) b).trans (hr₀_sub hball).le
  set K₂ : ℝ := 2 ^ t * 4 ^ (s + t) * C_glob * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹
  have hK₂_pos : 0 < K₂ := by positivity
  have hlim1 := (tendsto_rpow_mul_log_exp_one_div_nhdsGT_zero hα ht).eventually
    (Iio_mem_nhds (by positivity : 0 < ε / (3 * (2 ^ t * (ν.real {0} + 1)))))
  have hlim2 :=
      (tendsto_rpow_mul_log_exp_one_div_nhdsGT_zero hα (by linarith : 0 < t / 4)).eventually
        (Iio_mem_nhds (by positivity : 0 < ε / (3 * K₂)))
  rcases Metric.mem_nhdsWithin_iff.mp hlim1 with ⟨r₁, hr₁_pos, hr₁_sub⟩
  rcases Metric.mem_nhdsWithin_iff.mp hlim2 with ⟨r₂, hr₂_pos, hr₂_sub⟩
  set η : ℝ := min (min (1 / 2) (ℓ₀ ^ 2 / 2)) (min r₁ r₂)
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (lt_min hr₁_pos hr₂_pos)
  have hη_le_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨1 - η, ⟨by linarith, by linarith⟩, fun a ha hnorm_gt ↦ ?_⟩
  have ha_hi : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha_lo : 1 / 2 < ‖a‖ := by linarith
  set x : ℝ := 1 - ‖a‖
  have hx_pos : 0 < x := sub_pos.mpr ha_hi
  have hx_lt_η : x < η := by dsimp [x]; linarith
  have hx_r1 : x ∈ Metric.ball (0 : ℝ) r₁ ∩ Ioi 0 := by
    refine ⟨?_, hx_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact hx_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx_r2 : x ∈ Metric.ball (0 : ℝ) r₂ ∩ Ioi 0 := by
    refine ⟨?_, hx_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact hx_lt_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmaster := kernelIntegral_le_of_carleson_bounds hα hs ht hC_small_pos.le hC_glob.le
    hℓ₀_pos hbound_small
    (fun b len hlen ↦ (hC_raw b len hlen).trans (ENNReal.ofReal_le_ofReal (le_max_left C_raw 1)))
    ha_lo ha_hi (hx_lt_η.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hterm1 : (Real.log (Real.exp 1 / x)) ^ α * (2 * x) ^ t * ν.real {0} < ε / 3 := by
    rw [Real.mul_rpow zero_le_two hx_pos.le]
    have hlt := hr₁_sub hx_r1
    have hM_pos : 0 < 2 ^ t * (ν.real {0} + 1) := by positivity
    have hlog_nonneg : 0 ≤ (Real.log (Real.exp 1 / x)) ^ α :=
      Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_one_div_Ioc hx_pos (by linarith))) α
    have hprod_nonneg : 0 ≤ x ^ t * (Real.log (Real.exp 1 / x)) ^ α :=
      mul_nonneg (Real.rpow_nonneg hx_pos.le t) hlog_nonneg
    have hrew : (Real.log (Real.exp 1 / x)) ^ α * (2 ^ t * x ^ t) * ν.real {0} =
        (2 ^ t * ν.real {0}) * (x ^ t * (Real.log (Real.exp 1 / x)) ^ α) := by ring
    calc (Real.log (Real.exp 1 / x)) ^ α * (2 ^ t * x ^ t) * ν.real {0}
        ≤ (2 ^ t * (ν.real {0} + 1)) * (x ^ t * (Real.log (Real.exp 1 / x)) ^ α) := by
            rw [hrew]; gcongr; linarith
      _ < (2 ^ t * (ν.real {0} + 1)) * (ε / (3 * (2 ^ t * (ν.real {0} + 1)))) :=
            mul_lt_mul_of_pos_left hlt hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have hterm2 : 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ = ε / 3 := by
    have : 2 ^ t * 4 ^ (s + t) * C_small * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-t))⁻¹ = K₁ * C_small := by
      dsimp [K₁]; ring
    rw [this]; dsimp [C_small]; field_simp [hK₁_pos.ne']
  have hterm3 : 2 ^ t * 4 ^ (s + t) * C_glob * (1 - (2 : ℝ) ^ (-(t / 2)))⁻¹ *
      (x ^ (t / 4) * (Real.log (Real.exp 1 / x)) ^ α) < ε / 3 := by
    have hlt := hr₂_sub hx_r2
    calc K₂ * (x ^ (t / 4) * (Real.log (Real.exp 1 / x)) ^ α)
        < K₂ * (ε / (3 * K₂)) := mul_lt_mul_of_pos_left hlt hK₂_pos
      _ = ε / 3 := by field_simp [hK₂_pos.ne']
  linarith

end CarlesonToKernel

/-! ### Pau–Zhao Reproducing-Kernel Characterizations -/

section Characterizations

/-- **Pau–Zhao Reproducing-Kernel Characterization of Logarithmic Carleson Measures**:
For `0 ≤ α`, `0 < s`, `0 < t`, and a finite Borel measure `ν` on `ℂ` concentrated on
`Metric.ball (0 : ℂ) 1`, `ν` is an $(\alpha, s)$-logarithmic Carleson measure if and only if
`Complex.logCarlesonKernelIntegral α s t ν` is uniformly bounded on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogCarlesonMeasure_iff_kernel {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (_hsupp : ν (ball (0 : ℂ) 1)ᶜ = 0) :
    IsLogCarlesonMeasure α s ν ↔
      ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1, logCarlesonKernelIntegral α s t ν a ≤ C :=
  ⟨kernel_bdd_of_isLogCarlesonMeasure hα hs ht, isLogCarlesonMeasure_of_kernel_bdd hα hs ht⟩

/-- **Pau–Zhao Reproducing-Kernel Characterization of Vanishing Logarithmic Carleson Measures
($\varepsilon$–$\delta$ form)**:
For `0 ≤ α`, `0 < s`, `0 < t`, and a finite Borel measure `ν` on `ℂ` concentrated on
`Metric.ball (0 : ℂ) 1`, `ν` is a vanishing $(\alpha, s)$-logarithmic Carleson measure if and only
if `Complex.logCarlesonKernelIntegral α s t ν a → 0` uniformly as `‖a‖ → 1⁻`. -/
theorem isVanishingLogCarlesonMeasure_iff_kernel_forall {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (ht : 0 < t) {ν : Measure ℂ} [IsFiniteMeasure ν] (_hsupp : ν (ball (0 : ℂ) 1)ᶜ = 0) :
    IsVanishingLogCarlesonMeasure α s ν ↔
      ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 1,
        ∀ a ∈ ball (0 : ℂ) 1, δ < ‖a‖ → logCarlesonKernelIntegral α s t ν a < ε :=
  ⟨kernel_forall_of_isVanishingLogCarlesonMeasure hα hs ht,
    isVanishingLogCarlesonMeasure_of_kernel_forall hα hs ht⟩

/-- **Pau–Zhao Reproducing-Kernel Characterization of Vanishing Logarithmic Carleson Measures
(filter form)**:
For `0 ≤ α`, `0 < s`, `0 < t`, and a finite Borel measure `ν` on `ℂ` concentrated on
`Metric.ball (0 : ℂ) 1`, `ν` is a vanishing $(\alpha, s)$-logarithmic Carleson measure if and only
if `Complex.logCarlesonKernelIntegral α s t ν` tends to `0` along
`Filter.comap norm (nhdsWithin 1 (Set.Iio 1))`. -/
theorem isVanishingLogCarlesonMeasure_iff_kernel {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hsupp : ν (ball (0 : ℂ) 1)ᶜ = 0) :
    IsVanishingLogCarlesonMeasure α s ν ↔
      Tendsto (logCarlesonKernelIntegral α s t ν)
        (Filter.comap norm (nhdsWithin 1 (Iio 1))) (𝓝 0) := by
  rw [isVanishingLogCarlesonMeasure_iff_kernel_forall hα hs ht hsupp, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ_mem, hδ⟩ := h ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Ioo_mem_nhdsLT hδ_mem.2] with r hr a hra
    subst hra
    have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (logCarlesonKernelIntegral_nonneg ν ha)]
    exact hδ a ha hr.1
  · intro h ε hε
    rcases Metric.mem_nhdsWithin_iff.mp (Filter.eventually_comap.mp (h ε hε)) with
      ⟨r, hr_pos, hr_sub⟩
    set δ : ℝ := max (1 / 2) (1 - r / 2)
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hδ_lt1 : δ < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, fun a ha hnorm ↦ ?_⟩
    have ha_lt1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hmem : ‖a‖ ∈ Metric.ball (1 : ℝ) r ∩ Iio 1 := by
      refine ⟨?_, ha_lt1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : 1 - r / 2 ≤ δ := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
    have hdist : dist (logCarlesonKernelIntegral α s t ν a) 0 < ε := hr_sub hmem a rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (logCarlesonKernelIntegral_nonneg ν ha)] at hdist

end Characterizations

end Complex
