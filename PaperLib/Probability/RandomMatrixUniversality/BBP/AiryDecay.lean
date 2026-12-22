module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryContour
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponential Decay of the Airy Function and Half-Line Airy Kernel Representation

Using the vertical-line contour integrals from `AiryContour`, this module establishes quantitative
global exponential and super-exponential decay bounds for `Real.airyAi`, `deriv Real.airyAi`,
the tail integral `∫_{u > s} Ai(u) du`, and the real Airy kernel `(airyKernel x y).re`, together
with the exact half-line integral identity
`(airyKernel x y).re = ∫ t in Set.Ioi 0, Real.airyAi (x + t) * Real.airyAi (y + t)`.

## Main declarations

* `ProbabilityTheory.bbp_abs_Ai_le_exp`: global exponential decay for `Real.airyAi`.
* `ProbabilityTheory.abs_airyAi_le_exp_rpow`: super-exponential `exp(-(2/3) x^(3/2))` decay.
* `ProbabilityTheory.bbp_abs_dAi_le_exp`: global exponential decay for `deriv Real.airyAi`.
* `ProbabilityTheory.integrableOn_airyAi_Ioi`, `ProbabilityTheory.abs_integral_airyAi_Ioi_le`:
  half-line integrability and tail bound for `Real.airyAi`.
* `ProbabilityTheory.bbp_re_AiK_eq_int_Ioi`: half-line integral representation of
  `(airyKernel x y).re`.
* `ProbabilityTheory.bbp_re_AiK_le_exp`: global exponential decay for `(airyKernel x y).re`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

private lemma airyPhase_re_aux (c x t : ℝ) :
    (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
      (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)).re =
      c ^ 3 / 3 - c * x - c * t ^ 2 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h3 : ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
      ((c ^ 3 - 3 * c * t ^ 2 : ℝ) : ℂ) + ((3 * c ^ 2 * t - t ^ 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq, hI3]; ring
  rw [h3]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_zero, add_zero, zero_mul]
  ring

private lemma integrable_abs_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ ↦ |t| * Real.exp (-c * t ^ 2) := by
  have hc2 : 0 < c / 2 := by positivity
  have hdom : Integrable fun t : ℝ ↦ (1 + (c / 2)⁻¹) * Real.exp (-(c / 2) * t ^ 2) :=
    (integrable_exp_neg_mul_sq hc2).const_mul _
  refine hdom.mono' (by fun_prop) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |t| ≤ 1 + t ^ 2 := by
    by_cases ht : |t| ≤ 1
    · linarith [sq_nonneg t]
    · push Not at ht; rw [← sq_abs]; nlinarith
  have h2 : (c / 2) * t ^ 2 ≤ Real.exp ((c / 2) * t ^ 2) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have h3 : t ^ 2 ≤ (c / 2)⁻¹ * Real.exp ((c / 2) * t ^ 2) := by
    calc t ^ 2 = (c / 2)⁻¹ * ((c / 2) * t ^ 2) := by field_simp [hc2.ne']
      _ ≤ (c / 2)⁻¹ * Real.exp ((c / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (1 : ℝ) ≤ Real.exp ((c / 2) * t ^ 2) := Real.one_le_exp (by positivity)
  have htot : |t| ≤ (1 + (c / 2)⁻¹) * Real.exp ((c / 2) * t ^ 2) := by linarith
  calc |t| * Real.exp (-c * t ^ 2)
      ≤ ((1 + (c / 2)⁻¹) * Real.exp ((c / 2) * t ^ 2)) * Real.exp (-c * t ^ 2) :=
        mul_le_mul_of_nonneg_right htot (Real.exp_pos _).le
    _ = (1 + (c / 2)⁻¹) * Real.exp (-(c / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Global exponential decay bound for `Real.airyAi`**: for every `c > 0` and every `x : ℝ`,
`|Real.airyAi x| ≤ exp(c³ / 3) / (2 √(π c)) * exp(-c x)`. -/
theorem bbp_abs_Ai_le_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |Real.airyAi x| ≤
      Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c)) * Real.exp (-c * x) := by
  have h := ofReal_airyAi_eq_vertical_integral hc x
  have hnorm : |Real.airyAi x| =
      (1 / (2 * Real.pi)) *
        ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ := by
    have := congrArg norm h
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]] at this
    exact this
  rw [hnorm]
  have hint_le : ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
        (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.exp (c ^ 3 / 3 - c * x) * Real.sqrt (Real.pi / c) := by
    calc ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∫ t : ℝ, ‖Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          rw [Complex.norm_exp, airyPhase_re_aux,
            show c ^ 3 / 3 - c * x - c * t ^ 2 = (c ^ 3 / 3 - c * x) + (-c * t ^ 2) by ring,
            Real.exp_add]
      _ = Real.exp (c ^ 3 / 3 - c * x) * Real.sqrt (Real.pi / c) := by
          rw [integral_const_mul, integral_gaussian c]
  have h1 : (1 / (2 * Real.pi)) * (Real.exp (c ^ 3 / 3 - c * x) * Real.sqrt (Real.pi / c)) =
      Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c)) * Real.exp (-c * x) := by
    rw [show c ^ 3 / 3 - c * x = c ^ 3 / 3 + (-c * x) by ring, Real.exp_add,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsqc : Real.sqrt c ≠ 0 := by positivity
    field_simp [hsqpi, hsqc, Real.pi_ne_zero]
    rw [Real.sq_sqrt Real.pi_pos.le]
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ (1 / (2 * Real.pi)) * (Real.exp (c ^ 3 / 3 - c * x) * Real.sqrt (Real.pi / c)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c)) * Real.exp (-c * x) := h1

/-- **Super-exponential decay of `Real.airyAi` on `(0, ∞)`**: choosing `c = √x` yields
`|Real.airyAi x| ≤ 1 / (2 √π * x^(1/4)) * exp(-(2/3) x^(3/2))` for all `x > 0`. -/
theorem abs_airyAi_le_exp_rpow {x : ℝ} (hx : 0 < x) :
    |Real.airyAi x| ≤
      (1 / (2 * Real.sqrt Real.pi * x ^ (1 / 4 : ℝ))) *
        Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  have h := bbp_abs_Ai_le_exp (Real.sqrt_pos.mpr hx) x
  have hsq3 : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hsq1 : Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx.ne']
    norm_num
  have hsq4 : Real.sqrt (Real.pi * Real.sqrt x) = Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x,
      ← Real.rpow_mul hx.le]
    norm_num
  calc |Real.airyAi x|
      ≤ Real.exp (Real.sqrt x ^ 3 / 3) / (2 * Real.sqrt (Real.pi * Real.sqrt x)) *
          Real.exp (-Real.sqrt x * x) := h
    _ = (1 / (2 * Real.sqrt Real.pi * x ^ (1 / 4 : ℝ))) *
          Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
        rw [hsq3, hsq4, neg_mul, hsq1,
          show Real.exp (x ^ (3 / 2 : ℝ) / 3) / (2 * (Real.sqrt Real.pi * x ^ (1 / 4 : ℝ))) *
              Real.exp (-(x ^ (3 / 2 : ℝ))) =
            (1 / (2 * Real.sqrt Real.pi * x ^ (1 / 4 : ℝ))) *
              (Real.exp (x ^ (3 / 2 : ℝ) / 3) * Real.exp (-(x ^ (3 / 2 : ℝ)))) by ring,
          ← Real.exp_add]
        congr 2; ring

/-- **Global exponential decay bound for `deriv Real.airyAi`**: for every `c > 0` and `x : ℝ`,
`|deriv Real.airyAi x| ≤ exp(c³ / 3) / (2π) * (√(π c) + c⁻¹) * exp(-c x)`. -/
theorem bbp_abs_dAi_le_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |deriv Real.airyAi x| ≤
      Real.exp (c ^ 3 / 3) / (2 * Real.pi) * (Real.sqrt (Real.pi * c) + c⁻¹) *
        Real.exp (-c * x) := by
  have h := ofReal_deriv_airyAi_eq_vertical_integral hc x
  have hnorm : |deriv Real.airyAi x| =
      (1 / (2 * Real.pi)) *
        ‖∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))‖ := by
    have := congrArg norm h
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]] at this
    exact this
  rw [hnorm]
  have hint_abs : ∫ t : ℝ, |t| * Real.exp (-c * t ^ 2) = c⁻¹ := by
    have hpos : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-c * t ^ 2) = (2 * c)⁻¹ := by
      have hd (t : ℝ) (_ : t ∈ Set.Ici (0 : ℝ)) :
          HasDerivAt (fun s : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * s ^ 2))
            (t * Real.exp (-c * t ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-2 * c * t) t := by
          simpa using ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by ring)
        refine (h1.exp.const_mul (-(2 * c)⁻¹)).congr_deriv ?_
        field_simp [hc.ne']
      have htop : Tendsto (fun s : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * s ^ 2)) atTop (nhds 0) := by
        rw [← mul_zero (-(2 * c)⁻¹)]
        refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hint' : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) (Set.Ioi 0) volume :=
        (integrable_abs_mul_exp_neg_sq hc).integrableOn.congr_fun
          (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint' htop
    have hneg : ∫ t in Set.Iio (0 : ℝ), |t| * Real.exp (-c * t ^ 2) = (2 * c)⁻¹ := by
      have hneg_eq := _root_.integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun t : ℝ ↦ |t| * Real.exp (-c * t ^ 2))
      simp only [neg_zero, abs_neg, neg_sq] at hneg_eq
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← hneg_eq,
        setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by rw [abs_of_pos ht])]
      exact hpos
    have hint := integrable_abs_mul_exp_neg_sq hc
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      MeasureTheory.integral_Iic_eq_integral_Iio, hneg,
      setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by rw [abs_of_pos ht]), hpos]
    field_simp [hc.ne']; ring
  have hdom_int : Integrable (fun t : ℝ ↦ Real.exp (c ^ 3 / 3 - c * x) *
      (c * Real.exp (-c * t ^ 2) + |t| * Real.exp (-c * t ^ 2))) :=
    (((integrable_exp_neg_mul_sq hc).const_mul c).add
      (integrable_abs_mul_exp_neg_sq hc)).const_mul _
  have hint_le : ‖∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      Real.exp (c ^ 3 / 3 - c * x) * (Real.sqrt (Real.pi * c) + c⁻¹) := by
    calc ‖∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
              (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))‖
        ≤ ∫ t : ℝ, ‖-(((c : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
              (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, Real.exp (c ^ 3 / 3 - c * x) *
            (c * Real.exp (-c * t ^ 2) + |t| * Real.exp (-c * t ^ 2)) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_int
            (.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_neg, norm_mul, Complex.norm_exp, airyPhase_re_aux,
            show c ^ 3 / 3 - c * x - c * t ^ 2 = (c ^ 3 / 3 - c * x) + (-c * t ^ 2) by ring,
            Real.exp_add]
          have h1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ c + |t| := by
            calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖
                ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = c + |t| := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_mul,
                    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          have he1 : 0 ≤ Real.exp (c ^ 3 / 3 - c * x) := (Real.exp_pos _).le
          have he2 : 0 ≤ Real.exp (-c * t ^ 2) := (Real.exp_pos _).le
          calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ *
                (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2))
              ≤ (c + |t|) * (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg he1 he2)
            _ = Real.exp (c ^ 3 / 3 - c * x) *
                  (c * Real.exp (-c * t ^ 2) + |t| * Real.exp (-c * t ^ 2)) := by ring
      _ = Real.exp (c ^ 3 / 3 - c * x) * (Real.sqrt (Real.pi * c) + c⁻¹) := by
          rw [integral_const_mul,
            integral_add ((integrable_exp_neg_mul_sq hc).const_mul c)
              (integrable_abs_mul_exp_neg_sq hc),
            integral_const_mul, integral_gaussian c, hint_abs]
          congr 1
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          have hsqc : Real.sqrt c ≠ 0 := by positivity
          field_simp [hsqc]
          linear_combination -(c * Real.sqrt Real.pi) * Real.mul_self_sqrt hc.le
  calc (1 / (2 * Real.pi)) *
        ‖∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))‖
      ≤ (1 / (2 * Real.pi)) *
          (Real.exp (c ^ 3 / 3 - c * x) * (Real.sqrt (Real.pi * c) + c⁻¹)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (c ^ 3 / 3) / (2 * Real.pi) * (Real.sqrt (Real.pi * c) + c⁻¹) *
          Real.exp (-c * x) := by
        rw [show c ^ 3 / 3 - c * x = c ^ 3 / 3 + (-c * x) by ring, Real.exp_add]; ring

/-- `Real.airyAi` is integrable on `(s, ∞)` for every `s : ℝ`. -/
theorem integrableOn_airyAi_Ioi (s : ℝ) : IntegrableOn Real.airyAi (Set.Ioi s) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦
      Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) * Real.exp (-(1 : ℝ) * x))
      (Set.Ioi s) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) s).const_mul _
  refine hdom.mono' Real.continuous_airyAi.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs]
  exact bbp_abs_Ai_le_exp zero_lt_one x

/-- Quantitative exponential bound on the Airy tail integral `∫_{u > s} Ai(u) du`. -/
theorem abs_integral_airyAi_Ioi_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    |∫ u in Set.Ioi s, Real.airyAi u| ≤
      Real.exp (c ^ 3 / 3) / (2 * c * Real.sqrt (Real.pi * c)) * Real.exp (-c * s) := by
  have hdom : IntegrableOn (fun u : ℝ ↦
      Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c)) * Real.exp (-c * u))
      (Set.Ioi s) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) s).const_mul _
  calc |∫ u in Set.Ioi s, Real.airyAi u|
      ≤ ∫ u in Set.Ioi s, |Real.airyAi u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Ioi s, Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c)) *
          Real.exp (-c * u) :=
        setIntegral_mono_on (integrableOn_airyAi_Ioi s).abs hdom measurableSet_Ioi
          fun u _ ↦ bbp_abs_Ai_le_exp hc u
    _ = Real.exp (c ^ 3 / 3) / (2 * c * Real.sqrt (Real.pi * c)) * Real.exp (-c * s) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) s]
        have hsq : Real.sqrt (Real.pi * c) ≠ 0 := by positivity
        field_simp [hc.ne', hsq]

private lemma airyAi_mul_exp_bound {c : ℝ} (hc : 0 < c) (x y t : ℝ) :
    |Real.airyAi (x + t)| * |Real.airyAi (y + t)| ≤
      (Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c))) ^ 2 *
        Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * t) := by
  set C : ℝ := Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c))
  calc |Real.airyAi (x + t)| * |Real.airyAi (y + t)|
      ≤ (C * Real.exp (-c * (x + t))) * (C * Real.exp (-c * (y + t))) :=
        mul_le_mul (bbp_abs_Ai_le_exp hc _) (bbp_abs_Ai_le_exp hc _)
          (abs_nonneg _) (by positivity)
    _ = C ^ 2 * (Real.exp (-c * (x + t)) * Real.exp (-c * (y + t))) := by ring
    _ = C ^ 2 * (Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = C ^ 2 * Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * t) := by ring

/-- **Half-line integral representation of the real Airy kernel**: for all `x, y : ℝ`,
`(airyKernel x y).re = ∫ t in Set.Ioi 0, Real.airyAi (x + t) * Real.airyAi (y + t)`. -/
theorem bbp_re_AiK_eq_int_Ioi (x y : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hint : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦
        (C1 ^ 2 * Real.exp (-1 * (x + y))) * Real.exp (-(2 * 1) * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(2 * 1 : ℝ) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul]
    exact airyAi_mul_exp_bound zero_lt_one x y t
  have hshift : Tendsto (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re)
      atTop (nhds 0) := by
    let D1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.pi) * (Real.sqrt (Real.pi * 1) + 1⁻¹)
    by_cases hxy : x = y
    · subst hxy
      have hform : ∀ L : ℝ, (airyKernel ((x + L : ℝ) : ℂ) ((x + L : ℝ) : ℂ)).re =
          deriv Real.airyAi (x + L) ^ 2 - (x + L) * Real.airyAi (x + L) ^ 2 := fun L ↦ by
        rw [airyKernel_ofReal_diag, Complex.ofReal_re]
      simp_rw [hform]
      rw [← sub_zero (0 : ℝ)]
      refine Tendsto.sub ?_ ?_
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero
          (g := fun L : ℝ ↦ (D1 ^ 2 * Real.exp (-2 * x)) * Real.exp (-2 * L))
          (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_pow]
          have h1 := bbp_abs_dAi_le_exp zero_lt_one (x + L)
          calc |deriv Real.airyAi (x + L)| ^ 2
              ≤ (D1 * Real.exp (-1 * (x + L))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = D1 ^ 2 * (Real.exp (-2 * x) * Real.exp (-2 * L)) := by
                rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; push_cast; ring
            _ = D1 ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * L) := by ring
        · rw [← mul_zero (D1 ^ 2 * Real.exp (-2 * x))]
          exact (Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)).const_mul _
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (g := fun L : ℝ ↦ C1 ^ 2 * ((x + L) * Real.exp (-(x + L)))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (max 0 (-x))] with L hL
          have hxL : 0 ≤ x + L := by linarith [le_max_right (0 : ℝ) (-x)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxL, abs_pow]
          have h1 := bbp_abs_Ai_le_exp zero_lt_one (x + L)
          calc (x + L) * |Real.airyAi (x + L)| ^ 2
              ≤ (x + L) * (C1 * Real.exp (-1 * (x + L))) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) hxL
            _ = C1 ^ 2 * ((x + L) * Real.exp (-2 * (x + L))) := by
                rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
            _ ≤ C1 ^ 2 * ((x + L) * Real.exp (-(x + L))) := by
                gcongr; linarith
        · rw [← mul_zero (C1 ^ 2)]
          have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_atTop_add_const_left atTop x tendsto_id)
          simpa using h0.const_mul (C1 ^ 2)
    · have hform : ∀ L : ℝ, (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re =
          (Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
            deriv Real.airyAi (x + L) * Real.airyAi (y + L)) / (x - y) := fun L ↦ by
        rw [airyKernel_ofReal_of_ne (fun h ↦ hxy (add_right_cancel h)), Complex.ofReal_re,
          add_sub_add_right_eq_sub]
      simp_rw [hform]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun L : ℝ ↦ (2 * C1 * D1 * Real.exp (-(x + y)) / |x - y|) * Real.exp (-2 * L))
        (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_div]
        have hnum : |Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
              deriv Real.airyAi (x + L) * Real.airyAi (y + L)| ≤
            2 * C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L) := by
          have ha := abs_sub (Real.airyAi (x + L) * deriv Real.airyAi (y + L))
            (deriv Real.airyAi (x + L) * Real.airyAi (y + L))
          rw [abs_mul, abs_mul] at ha
          have h1 : |Real.airyAi (x + L)| * |deriv Real.airyAi (y + L)| ≤
              C1 * Real.exp (-1 * (x + L)) * (D1 * Real.exp (-1 * (y + L))) :=
            mul_le_mul (bbp_abs_Ai_le_exp zero_lt_one (x + L))
              (bbp_abs_dAi_le_exp zero_lt_one (y + L)) (abs_nonneg _) (by positivity)
          have h2 : |deriv Real.airyAi (x + L)| * |Real.airyAi (y + L)| ≤
              D1 * Real.exp (-1 * (x + L)) * (C1 * Real.exp (-1 * (y + L))) :=
            mul_le_mul (bbp_abs_dAi_le_exp zero_lt_one (x + L))
              (bbp_abs_Ai_le_exp zero_lt_one (y + L)) (abs_nonneg _) (by positivity)
          have heq1 : C1 * Real.exp (-1 * (x + L)) * (D1 * Real.exp (-1 * (y + L))) =
              C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L) := by
            calc C1 * Real.exp (-1 * (x + L)) * (D1 * Real.exp (-1 * (y + L)))
                = C1 * D1 * (Real.exp (-1 * (x + L)) * Real.exp (-1 * (y + L))) := by ring
              _ = C1 * D1 * (Real.exp (-(x + y)) * Real.exp (-2 * L)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
              _ = C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L) := by ring
          have heq2 : D1 * Real.exp (-1 * (x + L)) * (C1 * Real.exp (-1 * (y + L))) =
              C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L) := by
            calc D1 * Real.exp (-1 * (x + L)) * (C1 * Real.exp (-1 * (y + L)))
                = C1 * Real.exp (-1 * (x + L)) * (D1 * Real.exp (-1 * (y + L))) := by ring
              _ = C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L) := heq1
          linarith
        calc |Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
                deriv Real.airyAi (x + L) * Real.airyAi (y + L)| / |x - y|
            ≤ (2 * C1 * D1 * Real.exp (-(x + y)) * Real.exp (-2 * L)) / |x - y| :=
              div_le_div_of_nonneg_right hnum (abs_nonneg _)
          _ = 2 * C1 * D1 * Real.exp (-(x + y)) / |x - y| * Real.exp (-2 * L) := by ring
      · rw [← mul_zero (2 * C1 * D1 * Real.exp (-(x + y)) / |x - y|)]
        exact (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)).const_mul _
  have hlim1 : Tendsto (fun L : ℝ ↦
        ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t))
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 : Tendsto (fun L : ℝ ↦
        ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t))
      atTop (nhds ((airyKernel (x : ℂ) (y : ℂ)).re)) := by
    have hsub := tendsto_const_nhds (x := (airyKernel (x : ℂ) (y : ℂ)).re) |>.sub hshift
    rw [sub_zero] at hsub
    exact hsub.congr fun L ↦ re_airyKernel_ofReal_sub_shift_eq_intervalIntegral x y L
  exact tendsto_nhds_unique hlim2 hlim1

/-- **Global exponential decay bound for `(airyKernel x y).re`**: for every `c > 0` and all
`x, y : ℝ`, `|(airyKernel x y).re| ≤ exp(2 c³ / 3) / (8 π c²) * exp(-c (x + y))`. -/
theorem bbp_re_AiK_le_exp {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    |(airyKernel (x : ℂ) (y : ℂ)).re| ≤
      Real.exp (2 * c ^ 3 / 3) / (8 * Real.pi * c ^ 2) * Real.exp (-c * (x + y)) := by
  rw [bbp_re_AiK_eq_int_Ioi]
  let C : ℝ := Real.exp (c ^ 3 / 3) / (2 * Real.sqrt (Real.pi * c))
  have hdom : IntegrableOn (fun t : ℝ ↦
      (C ^ 2 * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul _
  have hint : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) volume := by
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul]
    exact airyAi_mul_exp_bound hc x y t
  calc |∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t)|
      ≤ ∫ t in Set.Ioi (0 : ℝ), |Real.airyAi (x + t) * Real.airyAi (y + t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), C ^ 2 * Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * t) := by
        refine setIntegral_mono_on hint.abs hdom measurableSet_Ioi fun t _ ↦ ?_
        rw [abs_mul]
        exact airyAi_mul_exp_bound hc x y t
    _ = Real.exp (2 * c ^ 3 / 3) / (8 * Real.pi * c ^ 2) * Real.exp (-c * (x + y)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0,
          mul_zero, Real.exp_zero]
        dsimp only [C]
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤
            Real.pi * c), ← Real.exp_natCast_mul]
        push_cast
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hc.ne']; ring

end ProbabilityTheory
