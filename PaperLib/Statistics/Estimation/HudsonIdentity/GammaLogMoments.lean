module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import PaperLib.InformationTheory.Entropy.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Logarithmic Moments of Gamma Laws, Sharp Polygamma Bounds, and Endpoint Quasiconvexity

This module develops sharp rational inequalities for the digamma and trigamma functions, computes
the logarithmic mean, variance, and second raw moment of `ProbabilityTheory.gammaMeasure`, and
provides a general derivative-monotonicity endpoint-maximum criterion on `(0, ∞)`.

## Main declarations

- **Binet–digamma remainder, rational digamma bounds & convexity (`PaperLib.Real`)**:
  `PaperLib.Real.mul_exp_sub_two_mul_exp_add_add_two_pos`,
  `PaperLib.Real.log_sub_digamma_sub_one_div_two_mul_eq_integral`,
  `PaperLib.Real.log_sub_digamma_sub_one_div_two_mul_eq_integral_exp`,
  `PaperLib.Real.one_div_two_mul_lt_log_sub_digamma`,
  `PaperLib.Real.log_sub_digamma_lt_one_div_two_mul_add_one_div_twelve_mul_sq`,
  `PaperLib.Real.log_sub_digamma_lt_one_div`,
  `PaperLib.Real.strictConvexOn_mul_log_sub_digamma_Ioi`,
  `PaperLib.Real.strictAntiOn_mul_log_sub_digamma_Ioi`.
- **Logarithmic moments of `gammaMeasure` (`PaperLib.ProbabilityTheory`)**:
  `PaperLib.ProbabilityTheory.memLp_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integrable_sq_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_log_gammaMeasure_one`,
  `PaperLib.ProbabilityTheory.variance_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_sq_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_sq_log_gammaMeasure_one`.
- **Endpoint-maximum criterion (`PaperLib.Real`)**:
  `PaperLib.Real.endpoint_max_of_mul_sq_deriv_strictMonoOn`.

## References

* S. B. Kologrivova, E. A. Pchelintsev, *Improved parameter estimation for a family of
  exponential distributions*, arXiv:2308.02641 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal Nat NNReal Topology

/-! ### Section 1: Binet–digamma integral, rational digamma bounds, and Bateman–Alzer convexity -/

namespace PaperLib.Real

open _root_.Real

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * exp (-r * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr).congr_fun
    (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ n * exp (-r * t) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow hr.le,
    show r ^ ((n : ℝ) + 1) = r ^ (n + 1) by exact_mod_cast rpow_natCast r (n + 1)] at he
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    (by rw [rpow_natCast, neg_mul] : t ^ n * exp (-r * t) = t ^ (n : ℝ) * exp (-(r * t))),
    he, div_eq_inv_mul]

private lemma integrableOn_exp_neg_mul_Ioi' {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-r * t)) (Ioi 0) :=
  (integrableOn_pow_mul_exp_neg_mul_Ioi 0 hr).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi' {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), exp (-r * t) = 1 / r := by
  simpa using (setIntegral_congr_fun measurableSet_Ioi
    (fun t _ ↦ (one_mul (exp (-r * t))).symm)).trans (integral_pow_mul_exp_neg_mul_Ioi 0 hr)

private lemma setIntegral_add_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (f t + g t) = (∫ t in Ioi (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), g t :=
  integral_add hf hg

private lemma setIntegral_sub_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (f t - g t) = (∫ t in Ioi (0 : ℝ), f t) - ∫ t in Ioi (0 : ℝ), g t :=
  integral_sub hf hg

private lemma frullani_one_le {y : ℝ} (hy : 1 ≤ y) :
    IntegrableOn (fun t : ℝ ↦ (exp (-t) - exp (-y * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-y * t)) / t = log y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (1 : ℝ) y)
  have hinner_s (t : ℝ) (ht : 0 < t) :
      ∫ s in Ioc (1 : ℝ) y, exp (-(s * t)) = (exp (-t) - exp (-y * t)) / t := by
    have hd : ∀ s ∈ uIcc (1 : ℝ) y,
        HasDerivAt (fun s : ℝ ↦ -exp (-(s * t)) / t) (exp (-(s * t))) s := fun s _ ↦
      ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
    rw [← intervalIntegral.integral_of_le hy1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).intervalIntegrable _ _)]
    simp only [one_mul, neg_div, sub_neg_eq_add]; ring_nf
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t s ↦ ENNReal.ofReal (exp (-(s * t)))) (by fun_prop)
  have hlhs : ∫⁻ t, (∫⁻ s, ENNReal.ofReal (exp (-(s * t))) ∂ν) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-t) - exp (-y * t)) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ exp_nonneg _), hinner_s t ht]
  have hrhs : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν = ENNReal.ofReal (log y) := by
    have h1 : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
        ∫⁻ s in Ioc (1 : ℝ) y, ENNReal.ofReal (s⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_neg_mul_Ioi' hs0).congr_fun (fun _ _ ↦ by simp [neg_mul])
            measurableSet_Ioi) (ae_of_all _ fun _ ↦ exp_nonneg _),
          (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [neg_mul]).trans
            (integral_exp_neg_mul_Ioi' hs0), one_div]
    have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc (1 : ℝ) y) :=
      (ContinuousOn.integrableOn_Icc fun s hs ↦
        (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt).mono_set Ioc_subset_Icc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        inv_nonneg.mpr (zero_lt_one.trans hs.1).le),
      ← intervalIntegral.integral_of_le hy1.le,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans hy1), div_one]
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ (exp (-t) - exp (-y * t)) / t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) ht.le
  refine ⟨⟨Measurable.aestronglyMeasurable (by fun_prop), by
    rw [hasFiniteIntegral_iff_ofReal hnn, ← hlhs, htonelli, hrhs]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
    ← hlhs, htonelli, hrhs, ENNReal.toReal_ofReal (log_nonneg hy)]

private lemma frullani_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (exp (-t) - exp (-x * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-x * t)) / t = log x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact frullani_one_le hx1
  · obtain ⟨hint, hval⟩ := frullani_one_le (one_le_inv₀ hx |>.mpr hx1.le)
    let g : ℝ → ℝ := fun s ↦ (exp (-s) - exp (-x⁻¹ * s)) / s
    have hcomp_int : IntegrableOn (fun t : ℝ ↦ g (x * t)) (Ioi 0) := by
      rwa [integrableOn_Ioi_comp_mul_left_iff g 0 hx, mul_zero]
    have hcomp_val := integral_comp_mul_left_Ioi g 0 hx
    rw [mul_zero, smul_eq_mul, hval, log_inv] at hcomp_val
    have hpt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        (exp (-t) - exp (-x * t)) / t = -(x * g (x * t)) := by
      dsimp only [g]
      rw [show -x⁻¹ * (x * t) = -t by field_simp [hx.ne'], show -(x * t) = -x * t by ring]
      field_simp [hx.ne', ht.out.ne']; ring
    refine ⟨IntegrableOn.congr_fun (hcomp_int.const_mul x).neg
      (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg, integral_const_mul, hcomp_val]
    field_simp [hx.ne']

/-- If `f` has a positive derivative on `(0, ∞)` and `f 0 = 0`, then `0 < f t` for all `t > 0`. -/
private lemma pos_of_hasDerivAt_pos_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ u, HasDerivAt f (f' u) u) (hpos : ∀ u > 0, 0 < f' u) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u hu ↦ by
        rw [interior_Ici] at hu; rw [(hd u).deriv]; exact hpos u hu
  simpa [hf0] using hmono self_mem_Ici ht.le ht

private lemma hasDerivAt_poly_mul_exp (a b c d f0 f1 : ℝ) (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (a * u ^ 2 + b * u + c) * exp u - (d * u ^ 2 + f1 * u + f0))
      ((a * v ^ 2 + (2 * a + b) * v + (b + c)) * exp v - (2 * d * v + f1)) v := by
  have hp1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2 + b * u + c) (2 * a * v + b) v :=
    (((((hasDerivAt_id v).pow 2).const_mul a).add ((hasDerivAt_id v).const_mul b)).add_const
      c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by dsimp only [id_eq]; ring)
  have hp2 : HasDerivAt (fun u : ℝ ↦ d * u ^ 2 + f1 * u + f0) (2 * d * v + f1) v :=
    (((((hasDerivAt_id v).pow 2).const_mul d).add ((hasDerivAt_id v).const_mul f1)).add_const
      f0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by dsimp only [id_eq]; ring)
  exact ((hp1.mul (hasDerivAt_exp v)).sub hp2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

/-- For every `t > 0`, the auxiliary function `t * exp t - 2 * exp t + t + 2` is strictly
positive. -/
theorem mul_exp_sub_two_mul_exp_add_add_two_pos {t : ℝ} (ht : 0 < t) :
    0 < t * exp t - 2 * exp t + t + 2 := by
  have hH' {u : ℝ} (hu : 0 < u) :
      0 < (0 * u ^ 2 + 1 * u + -1) * exp u - (0 * u ^ 2 + 0 * u + -1) :=
    pos_of_hasDerivAt_pos_Ici (by norm_num) (hasDerivAt_poly_mul_exp 0 1 (-1) 0 (-1) 0)
      (fun v hv ↦ by simpa using mul_pos hv (exp_pos v)) hu
  have hH := pos_of_hasDerivAt_pos_Ici (by norm_num) (hasDerivAt_poly_mul_exp 0 1 (-2) 0 (-2) (-1))
    (fun u hu ↦ by linarith [hH' hu]) ht
  linarith

private lemma one_div_one_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) = exp t / (exp t - 1) := by
  have het1 : exp t - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
  have hden : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  rw [div_eq_div_iff hden het1]
  calc
    1 * (exp t - 1) = exp t - exp t * exp (-t) := by
      rw [one_mul, ← exp_add, add_neg_cancel, exp_zero]
    _ = exp t * (1 - exp (-t)) := by ring

private lemma binet_kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 < 1 / (1 - exp (-t)) - 1 / t - 1 / 2 ∧
      1 / (1 - exp (-t)) - 1 / t - 1 / 2 < t / 12 := by
  have het1 : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [show 1 / (1 - exp (-t)) - 1 / t - 1 / 2 =
      (t * exp t - 2 * exp t + t + 2) / (2 * t * (exp t - 1)) by
    rw [one_div_one_sub_exp_neg ht]; field_simp [ht.ne', het1.ne']; ring]
  refine ⟨div_pos (mul_exp_sub_two_mul_exp_add_add_two_pos ht) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
  have hG2 {u : ℝ} (hu : 0 < u) :
      0 < (1 * u ^ 2 + -2 * u + 2) * exp u - (0 * u ^ 2 + 0 * u + 2) :=
    pos_of_hasDerivAt_pos_Ici (by norm_num) (hasDerivAt_poly_mul_exp 1 (-2) 2 0 2 0)
      (fun v hv ↦ by simpa using mul_pos (sq_pos_of_pos hv) (exp_pos v)) hu
  have hG1 {u : ℝ} (hu : 0 < u) :
      0 < (1 * u ^ 2 + -4 * u + 6) * exp u - (0 * u ^ 2 + 2 * u + 6) :=
    pos_of_hasDerivAt_pos_Ici (by norm_num) (hasDerivAt_poly_mul_exp 1 (-4) 6 0 6 2)
      (fun v hv ↦ by linarith [hG2 hv]) hu
  have hG0 := pos_of_hasDerivAt_pos_Ici (by norm_num) (hasDerivAt_poly_mul_exp 1 (-6) 12 1 12 6)
    (fun v hv ↦ by linarith [hG1 hv]) ht
  linarith

private lemma integrableOn_binet_kernel_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t - 1 / 2)) (Ioi 0) := by
  have hmaj : IntegrableOn (fun t : ℝ ↦ (1 / 12 : ℝ) * (t * exp (-x * t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 hx).const_mul (1 / 12 : ℝ))
      (fun _ _ ↦ by simp) measurableSet_Ioi
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨hpos, hlt⟩ := binet_kernel_bounds ht
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) hpos)]; nlinarith [exp_pos (-x * t)]

/-- **Binet's integral representation of the digamma remainder** (`0 < x`):
`log x - digamma x - 1 / (2 * x) = ∫_{t > 0} e^{-x t} (1 / (1 - e^{-t}) - 1 / t - 1 / 2) dt`. -/
theorem log_sub_digamma_sub_one_div_two_mul_eq_integral {x : ℝ} (hx : 0 < x) :
    log x - digamma x - 1 / (2 * x) =
      ∫ t in Set.Ioi 0, exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t - 1 / 2) := by
  obtain ⟨hfrul_int, hfrul_val⟩ := frullani_Ioi hx
  have hdig_int := integrableOn_gauss_digamma_Ioi hx
  have hexp_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi' hx).const_mul (1 / 2)
  have hdiff_int : IntegrableOn
      (fun t : ℝ ↦ (exp (-t) - exp (-x * t)) / t - (exp (-t) / t - exp (-x * t) / (1 - exp (-t))))
      (Ioi 0) := hfrul_int.sub hdig_int
  rw [← hfrul_val, digamma_eq_integral_Ioi hx,
    show 1 / (2 * x) = ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi' hx]; ring,
    ← setIntegral_sub_Ioi hfrul_int hdig_int, ← setIntegral_sub_Ioi hdiff_int hexp_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Exponential-numerator form of Binet's digamma remainder integral for `0 < x`:
`log x - digamma x - 1 / (2 * x) = ∫_{t > 0} e^{-x t} (e^t / (e^t - 1) - 1 / t - 1 / 2) dt`. -/
theorem log_sub_digamma_sub_one_div_two_mul_eq_integral_exp {x : ℝ} (hx : 0 < x) :
    log x - digamma x - 1 / (2 * x) =
      ∫ t in Set.Ioi 0, exp (-x * t) * (exp t / (exp t - 1) - 1 / t - 1 / 2) := by
  rw [log_sub_digamma_sub_one_div_two_mul_eq_integral hx]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    rw [one_div_one_sub_exp_neg ht]

private lemma setIntegral_lt_of_lt_on_Ioi' {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ t ∈ Ioi (0 : ℝ), f t < g t) :
    ∫ t in Ioi (0 : ℝ), f t < ∫ t in Ioi (0 : ℝ), g t := by
  rw [← sub_pos, ← setIntegral_sub_Ioi hg hf]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ sub_nonneg.mpr (hlt t ht).le)
    (hg.sub hf)).mpr ?_
  have hsupp : Function.support (fun t ↦ g t - f t) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; exact ⟨fun h ↦ h.2, fun ht ↦ ⟨sub_ne_zero.mpr (hlt t ht).ne', ht⟩⟩
  rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Sharp lower rational bound on `log x - digamma x` for `0 < x`:
`1 / (2 * x) < log x - digamma x`. -/
theorem one_div_two_mul_lt_log_sub_digamma {x : ℝ} (hx : 0 < x) :
    1 / (2 * x) < log x - digamma x := by
  suffices 0 < log x - digamma x - 1 / (2 * x) by linarith
  rw [log_sub_digamma_sub_one_div_two_mul_eq_integral hx]
  simpa using setIntegral_lt_of_lt_on_Ioi' integrableOn_zero (integrableOn_binet_kernel_Ioi hx)
    fun t (ht : 0 < t) ↦ mul_pos (exp_pos _) (binet_kernel_bounds ht).1

/-- Sharp two-term upper rational bound on `log x - digamma x` for `0 < x`:
`log x - digamma x < 1 / (2 * x) + 1 / (12 * x ^ 2)`. -/
theorem log_sub_digamma_lt_one_div_two_mul_add_one_div_twelve_mul_sq {x : ℝ} (hx : 0 < x) :
    log x - digamma x < 1 / (2 * x) + 1 / (12 * x ^ 2) := by
  suffices log x - digamma x - 1 / (2 * x) < 1 / (12 * x ^ 2) by linarith
  rw [log_sub_digamma_sub_one_div_two_mul_eq_integral hx]
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ exp (-x * t) * (t / 12)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 hx).const_mul (1 / 12 : ℝ))
      (fun _ _ ↦ by ring) measurableSet_Ioi
  have hmaj_val : ∫ t in Ioi (0 : ℝ), exp (-x * t) * (t / 12) = 1 / (12 * x ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (by ring : exp (-x * t) * (t / 12) = (1 / 12 : ℝ) * (t ^ 1 * exp (-x * t))),
      integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi 1 hx]; norm_num; ring
  rw [← hmaj_val]
  exact setIntegral_lt_of_lt_on_Ioi' (integrableOn_binet_kernel_Ioi hx) hmaj_int
    fun t (ht : 0 < t) ↦ mul_lt_mul_of_pos_left (binet_kernel_bounds ht).2 (exp_pos _)

/-- Sharp one-term upper bound `log x - digamma x < 1 / x` valid on all of `(0, ∞)`. -/
theorem log_sub_digamma_lt_one_div {x : ℝ} (hx : 0 < x) :
    log x - digamma x < 1 / x := by
  have h1 := log_sub_digamma_sub_one_div_two_mul_eq_integral hx
  have hhalf_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi' hx).const_mul (1 / 2)
  have hhalf_val : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) = 1 / (2 * x) := by
    rw [integral_const_mul, integral_exp_neg_mul_Ioi' hx]; ring
  have hint_tot : IntegrableOn (fun t : ℝ ↦ exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_binet_kernel_Ioi hx).add hhalf_int)
      (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hrep : ∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t) =
      (∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t - 1 / 2)) +
        ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) := by
    rw [← setIntegral_add_Ioi (integrableOn_binet_kernel_Ioi hx) hhalf_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [show log x - digamma x = ∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 / (1 - exp (-t)) - 1 / t) by
    linarith, ← integral_exp_neg_mul_Ioi' hx]
  refine setIntegral_lt_of_lt_on_Ioi' hint_tot (integrableOn_exp_neg_mul_Ioi' hx)
    fun t (ht : 0 < t) ↦ ?_
  suffices 1 / (1 - exp (-t)) - 1 / t < 1 by
    simpa using mul_lt_mul_of_pos_left this (exp_pos (-x * t))
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [div_sub_div _ _ hden.ne' ht.ne', div_lt_one (mul_pos hden ht)]
  have hmul := mul_lt_mul_of_pos_right (by simpa [add_comm] using add_one_lt_exp ht.ne')
    (exp_pos (-t))
  rw [add_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero] at hmul; nlinarith

private lemma trigamma_eq_integral_and_integrable {x : ℝ} (hx : 0 < x) :
    (polygamma 1 x = ∫ t in Ioi (0 : ℝ), t * exp (-x * t) / (1 - exp (-t))) ∧
      IntegrableOn (fun t : ℝ ↦ t * exp (-x * t) / (1 - exp (-t))) (Ioi 0) := by
  have h := neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hx
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at h
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ 1 * exp (-x * t) / (1 - exp (-t)) =
      ∫ t in Ioi (0 : ℝ), t * exp (-x * t) / (1 - exp (-t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [pow_one]
  exact ⟨h.trans hcongr, (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hx).congr_fun
    (fun t _ ↦ by dsimp only; rw [pow_one]) measurableSet_Ioi⟩

private lemma one_sub_exp_neg_sq_sub_sq_mul_exp_neg_pos {t : ℝ} (ht : 0 < t) :
    0 < (1 - exp (-t)) ^ 2 - t ^ 2 * exp (-t) := by
  have hsinh : 0 < exp (t / 2) - exp (-(t / 2)) - t := by
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ ↦ exp (v / 2) - exp (-(v / 2)) - v)
        ((exp (u / 2) + exp (-(u / 2))) / 2 - 1) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ exp (v / 2)) (exp (u / 2) * (1 / 2)) u :=
        (hasDerivAt_id u).div_const 2 |>.exp
      have h2 : HasDerivAt (fun v : ℝ ↦ exp (-(v / 2))) (-exp (-(u / 2)) * (1 / 2)) u :=
        ((((hasDerivAt_id u).div_const 2).neg).exp.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by dsimp only [id_eq, Pi.neg_apply]; ring)
      exact ((h1.sub h2).sub (hasDerivAt_id u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    refine pos_of_hasDerivAt_pos_Ici (by simp) hd (fun u hu ↦ ?_) ht
    have hprod : exp (u / 2) * exp (-(u / 2)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hsq : 0 < (exp (u / 2) - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (one_lt_exp_iff.mpr (half_pos hu)).ne')
    have hgt : 2 * exp (u / 2) < (exp (u / 2) + exp (-(u / 2))) * exp (u / 2) := by
      calc
        2 * exp (u / 2) < exp (u / 2) ^ 2 + 1 := by nlinarith [hsq]
        _ = (exp (u / 2) + exp (-(u / 2))) * exp (u / 2) := by linear_combination -hprod
    linarith [lt_of_mul_lt_mul_right hgt (exp_pos _).le]
  have h1 : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hfact : (exp (t / 2) - exp (-(t / 2))) * exp (-(t / 2)) = 1 - exp (-t) := by
    rw [sub_mul, ← exp_add, ← exp_add, add_neg_cancel, exp_zero]; congr 2; ring
  have hlt : t * exp (-(t / 2)) < 1 - exp (-t) := by
    rw [← hfact]; exact mul_lt_mul_of_pos_right (by linarith) (exp_pos _)
  have hsq_lt := sq_lt_sq' (by nlinarith [exp_pos (-(t / 2)), h1]) hlt
  have hexp_sq : (t * exp (-(t / 2))) ^ 2 = t ^ 2 * exp (-t) := by
    rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
  linarith

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  have hd := (differentiableAt_polygamma 0 fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
  rw [← polygamma_succ] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (polygamma_zero y).symm)

private lemma hasDerivAt_mul_log_sub_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y * (log y - digamma y))
      (log x - digamma x + 1 - x * polygamma 1 x) x := by
  have hprod := (hasDerivAt_id x).mul ((hasDerivAt_log hx.ne').sub (hasDerivAt_digamma_of_pos hx))
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [id_eq, Pi.sub_apply]; field_simp [hx.ne']; ring

private lemma hasDerivAt_deriv_mul_log_sub_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ log y - digamma y + 1 - y * polygamma 1 y)
      (1 / x - 2 * polygamma 1 x - x * polygamma 2 x) x := by
  have htri : HasDerivAt (polygamma 1) (polygamma 2 x) x := by
    have hd := (differentiableAt_polygamma 1 fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    rwa [← polygamma_succ] at hd
  have h := (((hasDerivAt_log hx.ne').sub (hasDerivAt_digamma_of_pos hx)).add_const 1).sub
    ((hasDerivAt_id x).mul htri)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [id_eq, Pi.sub_apply]; ring

private lemma second_deriv_mul_log_sub_digamma_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 / x - 2 * polygamma 1 x - x * polygamma 2 x := by
  let g : ℝ → ℝ := fun t ↦ -exp (-x * t) * (t ^ 2 / (1 - exp (-t)))
  let F : ℝ → ℝ := Function.update g 0 0
  let F' : ℝ → ℝ := fun t ↦
    x * (t ^ 2 * exp (-x * t) / (1 - exp (-t))) -
      2 * (t * exp (-x * t) / (1 - exp (-t))) +
      t ^ 2 * exp (-(x + 1) * t) / (1 - exp (-t)) ^ 2
  have hdF (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F (F' t) t := by
    have ht0 : 0 < t := ht
    have hden : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))).ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ -x * u) (-x) t := by
      simpa [mul_comm] using hasDerivAt_mul_const (-x) (x := t)
    have hexp1 : HasDerivAt (fun u : ℝ ↦ -exp (-x * u)) (x * exp (-x * t)) t :=
      (hlin.exp.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hquot : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 - exp (-u)))
        ((2 * t * (1 - exp (-t)) - t ^ 2 * exp (-t)) / (1 - exp (-t)) ^ 2) t :=
      ((((hasDerivAt_id t).pow 2).congr_deriv (by dsimp only [id_eq]; ring)).div
        (((hasDerivAt_neg t).exp.const_sub 1).congr_deriv (by ring)) hden).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hprod : HasDerivAt g (F' t) t := by
      refine (hexp1.mul hquot).congr_deriv ?_
      dsimp only [F', Pi.neg_apply]
      rw [show -(x + 1) * t = -x * t + -t by ring, exp_add]
      field_simp [hden]; ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht0.ne'] with u hu; exact Function.update_of_ne hu 0 g
  have hcontF_zero : ContinuousWithinAt F (Ici 0) 0 := by
    rw [continuousWithinAt_update_same, Ici_sdiff_left]
    have hev : g =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (-exp (-x * t) * t) * (t / (1 - exp (-t))) := by
      filter_upwards [self_mem_nhdsWithin] with t _; dsimp only [g]; ring
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun t : ℝ ↦ -exp (-x * t) * t) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ -exp (-x * t) * t).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (1 - exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) 1 0 := by
        simpa using ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1)
      refine hd.tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [smul_eq_mul, inv_mul_eq_div]
    simpa using h1.mul ((h2.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _)
  have hlimF_top : Tendsto F atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ (2 : ℝ) * (t ^ 2 * exp (-(x * t)))) atTop (𝓝 0) := by
      simpa [rpow_two] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 x hx).const_mul 2
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hden_ge : 1 / 2 ≤ 1 - exp (-t) := by
      linarith [exp_le_exp.mpr (by linarith : -t ≤ -1), exp_neg_one_lt_half]
    have hden_pos : 0 < 1 - exp (-t) := by linarith
    rw [show F t = g t from Function.update_of_ne ht0.ne' 0 g]
    simp only [g, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _),
      abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos hden_pos, neg_mul]
    have hdiv : t ^ 2 / (1 - exp (-t)) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg t]
    nlinarith [exp_pos (-(x * t))]
  have hint_t2 := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (by omega : 1 ≤ 2) hx
  obtain ⟨hp1, hint_t1⟩ := trigamma_eq_integral_and_integrable hx
  have hint_sq : IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * exp (-(x + 1) * t) / (1 - exp (-t)) ^ 2) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi' hx).add
      (integrableOn_pow_mul_exp_neg_mul_Ioi 2 hx)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show exp (-(x + 1) * t) = exp (-x * t) * exp (-t) by rw [← exp_add]; congr 1; ring]
    have hquot_le1 : t ^ 2 * exp (-t) / (1 - exp (-t)) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hden)]; linarith [one_sub_exp_neg_sq_sub_sq_mul_exp_neg_pos ht]
    calc
      t ^ 2 * (exp (-x * t) * exp (-t)) / (1 - exp (-t)) ^ 2
        = exp (-x * t) * (t ^ 2 * exp (-t) / (1 - exp (-t)) ^ 2) := by ring
      _ ≤ exp (-x * t) * 1 := mul_le_mul_of_nonneg_left hquot_le1 (exp_pos _).le
      _ ≤ ((fun t ↦ exp (-x * t)) + (fun t ↦ t ^ 2 * exp (-x * t))) t := by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg t, exp_pos (-x * t)]
  have hint_12 : IntegrableOn (fun t : ℝ ↦
      x * (t ^ 2 * exp (-x * t) / (1 - exp (-t))) -
        2 * (t * exp (-x * t) / (1 - exp (-t)))) (Ioi 0) :=
    (hint_t2.const_mul x).sub (hint_t1.const_mul 2)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcontF_zero hdF (hint_12.add hint_sq) hlimF_top
  simp only [F, Function.update_self, sub_zero] at hftc
  have hsplit_int : ∫ t in Ioi (0 : ℝ), F' t =
      x * (∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-x * t) / (1 - exp (-t))) -
        2 * (∫ t in Ioi (0 : ℝ), t * exp (-x * t) / (1 - exp (-t))) +
        ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-(x + 1) * t) / (1 - exp (-t)) ^ 2 := by
    rw [setIntegral_add_Ioi hint_12 hint_sq,
      setIntegral_sub_Ioi (hint_t2.const_mul x) (hint_t1.const_mul 2),
      integral_const_mul, integral_const_mul]
  have hp2 : -polygamma 2 x = ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-x * t) / (1 - exp (-t)) := by
    have h := neg_one_pow_mul_polygamma_eq_integral (by omega : 1 ≤ 2) hx
    rwa [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul] at h
  rw [hftc, ← hp2, ← hp1] at hsplit_int
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ exp (-x * t) - t ^ 2 * exp (-(x + 1) * t) / (1 - exp (-t)) ^ 2) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi' hx).sub hint_sq
  rw [show 1 / x - 2 * polygamma 1 x - x * polygamma 2 x =
      ∫ t in Ioi (0 : ℝ), (exp (-x * t) - t ^ 2 * exp (-(x + 1) * t) / (1 - exp (-t)) ^ 2) by
    rw [setIntegral_sub_Ioi (integrableOn_exp_neg_mul_Ioi' hx) hint_sq,
      integral_exp_neg_mul_Ioi' hx]; linarith]
  simpa using setIntegral_lt_of_lt_on_Ioi' integrableOn_zero hint_diff fun t (ht : 0 < t) ↦ by
    have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    rw [show exp (-(x + 1) * t) = exp (-x * t) * exp (-t) by rw [← exp_add]; congr 1; ring,
      show exp (-x * t) - t ^ 2 * (exp (-x * t) * exp (-t)) / (1 - exp (-t)) ^ 2 =
        exp (-x * t) * ((1 - exp (-t)) ^ 2 - t ^ 2 * exp (-t)) / (1 - exp (-t)) ^ 2 by
        field_simp [hden.ne']]
    exact div_pos (mul_pos (exp_pos _) (one_sub_exp_neg_sq_sub_sq_mul_exp_neg_pos ht))
      (sq_pos_of_pos hden)

/-- **Bateman–Alzer strict convexity**: the function `x ↦ x * (log x - digamma x)` is strictly
convex on `(0, ∞)`. -/
theorem strictConvexOn_mul_log_sub_digamma_Ioi :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x * (log x - digamma x)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_mul_log_sub_digamma hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  change 0 < deriv (deriv fun y : ℝ ↦ y * (log y - digamma y)) x
  have hev : deriv (fun y : ℝ ↦ y * (log y - digamma y)) =ᶠ[𝓝 x]
      fun y ↦ log y - digamma y + 1 - y * polygamma 1 y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_mul_log_sub_digamma hy).deriv
  rw [hev.deriv_eq, (hasDerivAt_deriv_mul_log_sub_digamma hx).deriv]
  exact second_deriv_mul_log_sub_digamma_pos hx

/-- **Bateman–Alzer strict antitonicity**: the function `x ↦ x * (log x - digamma x)` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mul_log_sub_digamma_Ioi :
    StrictAntiOn (fun x : ℝ ↦ x * (log x - digamma x)) (Set.Ioi 0) := by
  let f' : ℝ → ℝ := fun x ↦ log x - digamma x + 1 - x * polygamma 1 x
  have hf'_mono : StrictMonoOn f' (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_deriv_mul_log_sub_digamma hx).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioi] at hx; rw [(hasDerivAt_deriv_mul_log_sub_digamma hx).deriv]
        exact second_deriv_mul_log_sub_digamma_pos hx
  have hf'_upper {y : ℝ} (hy : 0 < y) : f' y < 1 / (12 * y ^ 2) := by
    have h1 := log_sub_digamma_lt_one_div_two_mul_add_one_div_twelve_mul_sq hy
    have h2 := mul_lt_mul_of_pos_left (inv_add_inv_two_mul_sq_lt_polygamma_one hy) hy
    have h3 : y * (1 / y + 1 / (2 * y ^ 2)) = 1 + 1 / (2 * y) := by field_simp [hy.ne']
    dsimp only [f']; linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_mul_log_sub_digamma hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_mul_log_sub_digamma hx).deriv]
  have hx0 : 0 < x := hx
  by_contra hge; push Not at hge
  have hx1_pos : 0 < x + 1 := by linarith
  have hε_pos : 0 < f' (x + 1) := lt_of_le_of_lt hge (hf'_mono hx0 hx1_pos (by linarith))
  let y : ℝ := max (x + 2) (1 / f' (x + 1) + 1)
  have hy_gt : x + 1 < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy_pos : 0 < y := hx1_pos.trans hy_gt
  have hy_ge_one : 1 ≤ y := by linarith [le_max_left (x + 2) (1 / f' (x + 1) + 1)]
  have hlt1 : 1 < y * f' (x + 1) :=
    (div_lt_iff₀ hε_pos).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hlt2 : f' (x + 1) * (12 * y ^ 2) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 12 * y ^ 2)).mp
      ((hf'_mono hx1_pos hy_pos hy_gt).trans (hf'_upper hy_pos))
  nlinarith [hy_ge_one]

end PaperLib.Real

/-! ### Section 2: Logarithmic moments of `ProbabilityTheory.gammaMeasure` -/

namespace PaperLib.ProbabilityTheory

private lemma zero_mem_interior_integrableExpSet_log_gammaMeasure {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    (0 : ℝ) ∈ interior (integrableExpSet Real.log (gammaMeasure a r)) := by
  refine interior_mono (s := Ioi (-a)) (fun q hq ↦ ?_)
    (by simpa [isOpen_Ioi.interior_eq] using neg_lt_zero.mpr ha)
  rw [integrableExpSet, Set.mem_ofPred_eq]
  refine ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr q).mpr hq).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  rw [Real.rpow_def_of_pos hx]; congr 1; ring

/-- For `0 < a` and `0 < r`, `Real.log` belongs to `L²(gammaMeasure a r)`. -/
theorem memLp_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp Real.log 2 (gammaMeasure a r) :=
  memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_log_gammaMeasure ha hr) 2

/-- For `0 < a` and `0 < r`, `x ↦ (Real.log x) ^ 2` is integrable with respect to
`gammaMeasure a r`. -/
theorem integrable_sq_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.log x ^ 2) (gammaMeasure a r) :=
  (memLp_log_gammaMeasure ha hr).integrable_sq

private lemma cgf_log_gammaMeasure_eventuallyEq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    cgf Real.log (gammaMeasure a r) =ᶠ[𝓝 0]
      fun q : ℝ ↦ -q * Real.log r + Real.log (Real.Gamma (a + q)) - Real.log (Real.Gamma a) := by
  filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr ha)] with q (hq : -a < q)
  have haq : 0 < a + q := by linarith
  have hmgf : mgf Real.log (gammaMeasure a r) q =
      r ^ (-q) * Real.Gamma (a + q) / Real.Gamma a := by
    rw [mgf, ← TauCeti.Probability.integral_rpow_gammaMeasure ha hr hq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
    rw [Real.rpow_def_of_pos hx]; congr 1; ring
  rw [cgf, hmgf,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos haq)).ne'
      (Real.Gamma_pos_of_pos ha).ne',
    Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (Real.Gamma_pos_of_pos haq).ne',
    Real.log_rpow hr]

private lemma hasDerivAt_cgf_rhs {a r q : ℝ} (haq : 0 < a + q) :
    HasDerivAt
      (fun u : ℝ ↦ -u * Real.log r + Real.log (Real.Gamma (a + u)) - Real.log (Real.Gamma a))
      (Real.digamma (a + q) - Real.log r) q := by
  have haq_reg : ∀ m : ℕ, a + q ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : HasDerivAt (fun u : ℝ ↦ -u * Real.log r) (-Real.log r) q :=
    (((hasDerivAt_id q).neg).mul_const (Real.log r)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (a + u))) (Real.digamma (a + q)) q := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log_Gamma haq_reg).comp q ((hasDerivAt_id q).const_add a)
  exact ((h1.add h2).sub_const (Real.log (Real.Gamma a))).congr_deriv (by ring)

/-- Unit-rate logarithmic mean of `gammaMeasure a 1` for `0 < a`:
`∫ x, log x ∂(gammaMeasure a 1) = digamma a`. -/
theorem integral_log_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log x ∂gammaMeasure a 1 = Real.digamma a := by
  rw [integral_log_gammaMeasure ha zero_lt_one, Real.log_one, sub_zero]

/-- Logarithmic variance of `gammaMeasure a r` for `0 < a` and `0 < r`:
`variance log (gammaMeasure a r) = polygamma 1 a`. -/
theorem variance_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    variance Real.log (gammaMeasure a r) = Real.polygamma 1 a := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h0 := zero_mem_interior_integrableExpSet_log_gammaMeasure ha hr
  have h2_cgf := iteratedDeriv_two_cgf_eq_integral h0
  simp only [mgf_zero, probReal_univ, div_one, deriv_cgf_zero h0, zero_mul, Real.exp_zero,
    mul_one] at h2_cgf
  rw [variance_eq_integral (memLp_log_gammaMeasure ha hr).aemeasurable, ← h2_cgf,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hev_d : deriv (cgf Real.log (gammaMeasure a r)) =ᶠ[𝓝 0]
      fun q : ℝ ↦ Real.digamma (a + q) - Real.log r := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr ha),
      eventually_eventuallyEq_nhds.mpr (cgf_log_gammaMeasure_eventuallyEq ha hr)]
      with q (hq : -a < q) hq_eq
    rw [hq_eq.deriv_eq, (hasDerivAt_cgf_rhs (by linarith : 0 < a + q)).deriv]
  rw [hev_d.deriv_eq]
  have hd0 : HasDerivAt Real.digamma (Real.polygamma 1 a) (a + 0) := by
    rw [add_zero]; exact Real.hasDerivAt_digamma_of_pos ha
  exact (((hd0.comp (0 : ℝ) ((hasDerivAt_id 0).const_add a)).sub_const (Real.log r)).congr_deriv
    (by simp)).deriv

/-- Second raw logarithmic moment of `gammaMeasure a r` for `0 < a` and `0 < r`:
`∫ x, (log x) ^ 2 ∂(gammaMeasure a r) = polygamma 1 a + (digamma a - log r) ^ 2`. -/
theorem integral_sq_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, Real.log x ^ 2 ∂gammaMeasure a r =
      Real.polygamma 1 a + (Real.digamma a - Real.log r) ^ 2 := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hv := variance_eq_sub (memLp_log_gammaMeasure ha hr)
  simp only [Pi.pow_apply] at hv
  rw [variance_log_gammaMeasure ha hr, integral_log_gammaMeasure ha hr] at hv; linarith

/-- Unit-rate second raw logarithmic moment of `gammaMeasure a 1` for `0 < a`:
`∫ x, (log x) ^ 2 ∂(gammaMeasure a 1) = polygamma 1 a + digamma a ^ 2`. -/
theorem integral_sq_log_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log x ^ 2 ∂gammaMeasure a 1 = Real.polygamma 1 a + Real.digamma a ^ 2 := by
  rw [integral_sq_log_gammaMeasure ha zero_lt_one, Real.log_one, sub_zero]

end PaperLib.ProbabilityTheory

/-! ### Section 3: Endpoint-Maximum Criterion for Quasiconvexity -/

namespace PaperLib.Real

open _root_.Real

/-- **Endpoint maximum from monotone `x^2 f'(x)`**: if `f` has derivative `f'` on `(0, ∞)` and
`x ↦ x^2 * f'(x)` is strictly increasing on `(0, ∞)`, then `f` attains its maximum on any compact
interval `[a, b] ⊆ (0, ∞)` at `a` or `b`. -/
theorem endpoint_max_of_mul_sq_deriv_strictMonoOn {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2 * f' x) (Ioi 0))
    {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hμ : μ ∈ Icc a b) :
    f μ ≤ max (f a) (f b) := by
  have hcont : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hderiv x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  refine (hc_max hμ).trans ?_
  rcases eq_or_lt_of_le hc_mem.1 with rfl | hac
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hc_mem.2 with rfl | hcb
  · exact le_max_right _ _
  have hc_pos : 0 < c := ha.trans hac
  have hfc0 : f' c = 0 := (hc_max.isLocalMax (Icc_mem_nhds hac hcb)).hasDerivAt_eq_zero
    (hderiv c hc_pos)
  have hf_inc : StrictMonoOn f (Icc c b) :=
    strictMonoOn_of_deriv_pos (convex_Icc c b)
      (fun x hx ↦ (hderiv x (hc_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx_pos : 0 < x := hc_pos.trans hx.1
        rw [(hderiv x hx_pos).deriv]
        exact pos_of_mul_pos_right
          (by simpa [hfc0] using hmono hc_pos hx_pos hx.1) (sq_nonneg x)
  exact absurd (hc_max ⟨hab, le_rfl⟩) (not_le_of_gt (hf_inc ⟨le_rfl, hcb.le⟩ ⟨hcb.le, le_rfl⟩ hcb))

end PaperLib.Real
