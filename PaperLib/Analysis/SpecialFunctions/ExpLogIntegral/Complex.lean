module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Complex Exponential Integral $E_1(z)$

This module develops the complex analytic theory of the principal-branch exponential integral
$$E_1(z) \coloneqq -\gamma - \log z - \sum_{n=0}^{\infty} \frac{(-z)^{n+1}}{(n + 1)(n + 1)!}
  \qquad (z \in \mathbb{C} \setminus (-\infty, 0]),$$
complementing the real exponential integral `Real.expIntegralE1` in
`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic` and the generalized integral
`Complex.expIntegralTail` in `PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized`:

- **Definition and power-series representation**: `Complex.expIntegralE1`,
  `Complex.expIntegralE1_def`, `Complex.expIntegralE1_apply`, and `Complex.expIntegralE1_eq_tsum`.
- **Real specialization and branch-cut behavior**: agreement with `Real.expIntegralE1` on
  $(0, \infty)$, boundary evaluation $E_1(-x) = -E_1(x) - i\pi$ along the upper edge of the
  branch cut $(-\infty, 0)$ for $x > 0$, and continuous extension of $\exp(E_1(-x)) =
  -\exp(-E_1(x))$ across $(-\infty, 0)$.
- **Holomorphicity on the slit plane**: complex differentiability and derivative
  $E_1'(z) = -e^{-z} / z$ on `Complex.slitPlane`.
- **Right half-plane integral representation and exponential tail bound**: analytic continuation
  identity $E_1(z) = \int_1^\infty t^{-1} e^{-zt}\,dt$ for $\mathrm{Re}(z) > 0$ and the bound
  $\|E_1(z)\| \le E_1(\mathrm{Re}(z)) \le e^{-\mathrm{Re}(z)} / \mathrm{Re}(z)$.
- **Logarithmic singularity at the origin**: $E_1(z) + \gamma + \log z \to 0$ as $z \to 0$,
  yielding the pole-cancellation limit $(s - 1)\exp(E_1(c(s - 1))) \to e^{-\gamma} / c$ as
  $s \to 1^+$ ($c > 0$).

## Main declarations

- `Complex.expIntegralE1`, `Complex.expIntegralE1_def`, `Complex.expIntegralE1_apply`,
  `Complex.expIntegralE1_eq_tsum`: definition and alternating power-series expansion of $E_1(z)$.
- `Complex.expIntegralE1_ofReal_pos`, `Complex.expIntegralE1_ofReal_re`,
  `Complex.expIntegralE1_ofReal_im`: real specialization on $(0, \infty)$.
- `Complex.expIntegralE1_ofReal_neg`, `Complex.exp_expIntegralE1_ofReal_neg`: evaluation on
  $(-\infty, 0)$ and branch-cut sign flip under $\exp$.
- `Complex.hasDerivAt_expIntegralE1`, `Complex.differentiableOn_expIntegralE1`: holomorphicity
  and derivative on `Complex.slitPlane`.
- `Complex.expIntegralE1_eq_integral_Ioi`, `Complex.norm_expIntegralE1_le_re`,
  `Complex.norm_expIntegralE1_le_exp_neg_div`: improper integral representation and tail bound
  on $\mathrm{Re}(z) > 0$.
- `Complex.tendsto_expIntegralE1_add_eulerMascheroni_add_log`,
  `Complex.tendsto_real_sub_mul_exp_expIntegralE1`: logarithmic singularity at $0$ and
  pole-cancellation limit as $s \to 1^+$.

## References

* Artur Kawalec, *Analytical continuation of Euler prime product for $\Re(s)>\tfrac{1}{2}$
  assuming (RH)*, arXiv:2603.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

section ComplexExpIntegralE1

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The principal-branch complex exponential integral
$$E_1(z) = -\gamma - \log z - \sum_{n=0}^{\infty} \frac{(-z)^{n+1}}{(n + 1)(n + 1)!},$$
analytic on the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
noncomputable def expIntegralE1 (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) - Complex.log z -
    SiegelShidlovsky.complexExpIntegralSeries (-z)

/-- Definitional unfolding lemma for `Complex.expIntegralE1`. -/
lemma expIntegralE1_def :
    expIntegralE1 = fun z : ℂ ↦
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z -
        SiegelShidlovsky.complexExpIntegralSeries (-z) :=
  rfl

/-- Pointwise evaluation of `Complex.expIntegralE1`. -/
@[simp, grind =]
lemma expIntegralE1_apply (z : ℂ) :
    expIntegralE1 z =
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z -
        SiegelShidlovsky.complexExpIntegralSeries (-z) :=
  rfl

/-- Alternating power-series representation
$$E_1(z) = -\gamma - \log z + \sum_{n=0}^{\infty}
  \frac{(-1)^n z^{n+1}}{(n + 1)(n + 1)!}$$
for every $z \in \mathbb{C}$. -/
theorem expIntegralE1_eq_tsum (z : ℂ) :
    expIntegralE1 z =
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z +
        ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := by
  rw [expIntegralE1_apply, SiegelShidlovsky.complexExpIntegralSeries_apply, sub_eq_add_neg,
    ← tsum_neg]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow, pow_succ, show (-1 : ℂ) ^ n * (-1 : ℂ) = -((-1 : ℂ) ^ n) by ring]
  ring

/-! ### Real Specialization and Branch-Cut Behavior -/

/-- Agreement of `Complex.expIntegralE1` with `Real.expIntegralE1` on $(0, \infty)$. -/
theorem expIntegralE1_ofReal_pos {x : ℝ} (hx : 0 < x) :
    expIntegralE1 (x : ℂ) = (Real.expIntegralE1 x : ℂ) := by
  rw [expIntegralE1_apply, Real.expIntegralE1_eq_series hx, ← Complex.ofReal_log hx.le,
    show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; rfl,
    SiegelShidlovsky.complexExpIntegralSeries_ofReal]
  push_cast
  ring

/-- The real part of `Complex.expIntegralE1 (x : ℂ)` equals `Real.expIntegralE1 x` for $x > 0$. -/
theorem expIntegralE1_ofReal_re {x : ℝ} (hx : 0 < x) :
    (expIntegralE1 (x : ℂ)).re = Real.expIntegralE1 x := by
  rw [expIntegralE1_ofReal_pos hx, ofReal_re]

/-- The imaginary part of `Complex.expIntegralE1 (x : ℂ)` vanishes for $x > 0$. -/
theorem expIntegralE1_ofReal_im {x : ℝ} (hx : 0 < x) :
    (expIntegralE1 (x : ℂ)).im = 0 := by
  rw [expIntegralE1_ofReal_pos hx, ofReal_im]

private lemma log_neg_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.log (-(x : ℂ)) = (Real.log x : ℂ) + (Real.pi : ℂ) * I := by
  have hcast : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  apply Complex.ext
  · rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx]; simp
  · rw [Complex.log_im, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hx)]; simp

/-- Boundary evaluation along the upper edge of the branch cut $(-\infty, 0)$:
$$E_1(-x) = -\mathrm{Ei}(x) - i\pi \qquad (x > 0),$$
where $\mathrm{Ei}(x)$ denotes `Real.cauchyExpIntegral`. -/
theorem expIntegralE1_ofReal_neg {x : ℝ} (hx : 0 < x) :
    expIntegralE1 (-(x : ℂ)) = -(Real.cauchyExpIntegral x : ℂ) - Real.pi * I := by
  rw [expIntegralE1_apply, neg_neg, log_neg_ofReal_of_pos hx,
    Real.cauchyExpIntegral_of_ne_zero hx.ne', abs_of_pos hx,
    SiegelShidlovsky.complexExpIntegralSeries_ofReal]
  push_cast
  ring

/-- Exponentiating `Complex.expIntegralE1` across the negative real axis $(-\infty, 0)$ yields
$$\exp(E_1(-x)) = -\exp(-\mathrm{Ei}(x)) \qquad (x > 0).$$ -/
theorem exp_expIntegralE1_ofReal_neg {x : ℝ} (hx : 0 < x) :
    Complex.exp (expIntegralE1 (-(x : ℂ))) =
      -((Real.exp (-Real.cauchyExpIntegral x) : ℝ) : ℂ) := by
  rw [expIntegralE1_ofReal_neg hx, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg,
    Complex.ofReal_exp, Complex.exp_neg_pi_mul_I]
  ring

/-! ### Holomorphicity on the Slit Plane -/

/-- Complex derivative $E_1'(z) = -e^{-z} / z$ at every point $z \in \mathbb{C} \setminus
(-\infty, 0]$. -/
theorem hasDerivAt_expIntegralE1 {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt expIntegralE1 (-Complex.exp (-z) / z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hlog : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hz
  have hser_diff : DifferentiableAt ℂ SiegelShidlovsky.complexExpIntegralSeries (-z) :=
    SiegelShidlovsky.differentiable_complexExpIntegralSeries (-z)
  have hser : HasDerivAt (fun w : ℂ ↦ SiegelShidlovsky.complexExpIntegralSeries (-w))
      (deriv SiegelShidlovsky.complexExpIntegralSeries (-z) * (-1)) z :=
    (hser_diff.hasDerivAt).comp z (hasDerivAt_neg z)
  have hmul := SiegelShidlovsky.mul_deriv_complexExpIntegralSeries (-z)
  have hcomb : HasDerivAt expIntegralE1
      (0 - z⁻¹ - deriv SiegelShidlovsky.complexExpIntegralSeries (-z) * (-1)) z :=
    ((hasDerivAt_const z (-(Real.eulerMascheroniConstant : ℂ))).sub hlog).sub hser
  refine hcomb.congr_deriv ?_
  calc 0 - z⁻¹ - deriv SiegelShidlovsky.complexExpIntegralSeries (-z) * (-1)
    _ = -((-z) * deriv SiegelShidlovsky.complexExpIntegralSeries (-z) + 1) / z := by
        field_simp [hz0]
        ring
    _ = -((Complex.exp (-z) - 1) + 1) / z := by rw [hmul]
    _ = -Complex.exp (-z) / z := by ring

/-- `Complex.expIntegralE1` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_expIntegralE1 : DifferentiableOn ℂ expIntegralE1 slitPlane :=
  fun _ hz ↦ (hasDerivAt_expIntegralE1 hz).differentiableAt.differentiableWithinAt

/-! ### Right Half-Plane Integral Representation and Exponential Tail Bound -/

private noncomputable def rightHalfPlaneExpInt (z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ)⁻¹ * Complex.exp (-(z * (t : ℂ)))

private lemma aestronglyMeasurable_rightHalfPlaneExpInt (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ)⁻¹ * Complex.exp (-(w * (t : ℂ))))
      (volume.restrict (Ioi (1 : ℝ))) := by
  refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
    (continuousAt_inv₀ (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')).comp
      continuous_ofReal.continuousAt).mul ?_
  exact (continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).continuousOn

private lemma integrableOn_rightHalfPlaneExpInt {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ)⁻¹ * Complex.exp (-(z * (t : ℂ)))) (Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-(z.re * t))) (Ioi (1 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) (1 : ℝ)
  refine hdom.mono' (aestronglyMeasurable_rightHalfPlaneExpInt z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, norm_exp, neg_re, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
  calc t⁻¹ * Real.exp (-(z.re * t))
    _ ≤ 1 * Real.exp (-(z.re * t)) :=
        mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)
    _ = Real.exp (-(z.re * t)) := one_mul _

private lemma hasDerivAt_rightHalfPlaneExpInt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt rightHalfPlaneExpInt
      (∫ t in Ioi (1 : ℝ), -Complex.exp (-(z * (t : ℂ)))) z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ)⁻¹ * Complex.exp (-(w * (t : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -Complex.exp (-(w * (t : ℂ)))
  let ε : ℝ := z.re / 2
  have hε : 0 < ε := half_pos hz
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (1 : ℝ))) :=
    (continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).neg.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, ‖F' w t‖ ≤ Real.exp (-(ε * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hdist : ‖w - z‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have habs : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [sub_re] using Complex.abs_re_le_norm (w - z)
    have hw_re : ε ≤ w.re := by
      have h1 := (abs_le.mp (habs.trans hdist.le)).1
      dsimp only [ε] at h1 ⊢
      linarith
    dsimp only [F']
    rw [norm_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw_re ht0.le))
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (t : ℂ))) (-(1 * (t : ℂ))) w :=
      ((hasDerivAt_id w).mul_const (t : ℂ)).neg
    have h2 : HasDerivAt (F · t)
        ((t : ℂ)⁻¹ * (Complex.exp (-(w * (t : ℂ))) * (-(1 * (t : ℂ))))) w :=
      (h1.cexp).const_mul (t : ℂ)⁻¹
    refine h2.congr_deriv ?_
    dsimp only [F']
    field_simp [ht0]
  have hdom_int :
      Integrable (fun t : ℝ ↦ Real.exp (-(ε * t))) (volume.restrict (Ioi (1 : ℝ))) := by
    simpa [IntegrableOn, neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) (1 : ℝ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall aestronglyMeasurable_rightHalfPlaneExpInt)
    (integrableOn_rightHalfPlaneExpInt hz) hmeas' hbound hdom_int hdiff).2

private lemma rightHalfPlaneExpInt_ofReal_pos {x : ℝ} (hx : 0 < x) :
    rightHalfPlaneExpInt (x : ℂ) = (Real.expIntegralE1 x : ℂ) := by
  rw [← Complex.expIntegralTail_one_eq_expIntegralE1 hx, Complex.expIntegralTail_def]
  dsimp only [rightHalfPlaneExpInt]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cpow_neg_one]

/-- Improper integral representation on the open right half-plane $\mathrm{Re}(z) > 0$:
$$E_1(z) = \int_1^{\infty} t^{-1} e^{-z t}\,dt \qquad (\mathrm{Re}(z) > 0).$$ -/
theorem expIntegralE1_eq_integral_Ioi {z : ℂ} (hz : 0 < z.re) :
    expIntegralE1 z = ∫ t in Ioi (1 : ℝ), (t : ℂ)⁻¹ * Complex.exp (-(z * (t : ℂ))) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf_diff : DifferentiableOn ℂ expIntegralE1 U :=
    differentiableOn_expIntegralE1.mono fun w (hw : 0 < w.re) ↦
      mem_slitPlane_iff.mpr (Or.inl hw)
  have hg_diff : DifferentiableOn ℂ rightHalfPlaneExpInt U :=
    fun w (hw : 0 < w.re) ↦
      (hasDerivAt_rightHalfPlaneExpInt hw).differentiableAt.differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ expIntegralE1 U := hf_diff.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ rightHalfPlaneExpInt U := hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), expIntegralE1 w = rightHalfPlaneExpInt w := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro V h1V hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let r : ℝ := 1 + ε / 2
    have hr1 : 1 < r := by dsimp only [r]; linarith
    refine ⟨(r : ℂ), hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (r : ℂ) - 1 = (((r - 1 : ℝ) : ℂ)) by push_cast; rfl,
        norm_real, Real.norm_of_nonneg (by linarith)]
      dsimp only [r]
      linarith
    · rw [expIntegralE1_ofReal_pos (zero_lt_one.trans hr1),
        rightHalfPlaneExpInt_ofReal_pos (zero_lt_one.trans hr1)]
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn h1_mem hfreq hz

/-- Domination bound $\|E_1(z)\| \le E_1(\mathrm{Re}(z))$ on the open right half-plane
$\mathrm{Re}(z) > 0$. -/
theorem norm_expIntegralE1_le_re {z : ℂ} (hz : 0 < z.re) :
    ‖expIntegralE1 z‖ ≤ Real.expIntegralE1 z.re := by
  rw [expIntegralE1_eq_integral_Ioi hz, ← expIntegralE1_ofReal_re hz,
    expIntegralE1_eq_integral_Ioi (by simpa using hz)]
  have hreal : (∫ t in Ioi (1 : ℝ), (t : ℂ)⁻¹ * Complex.exp (-((z.re : ℂ) * (t : ℂ)))).re =
      ∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-(z.re * t)) := by
    have hfun : (fun t : ℝ ↦ (t : ℂ)⁻¹ * Complex.exp (-((z.re : ℂ) * (t : ℂ)))) =
        fun t : ℝ ↦ ((t⁻¹ * Real.exp (-(z.re * t)) : ℝ) : ℂ) := by
      ext t; push_cast; rfl
    have hint : (∫ t in Ioi (1 : ℝ), ((t⁻¹ * Real.exp (-(z.re * t)) : ℝ) : ℂ)) =
        ((∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-(z.re * t)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfun, hint, ofReal_re]
  rw [hreal]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (integrableOn_rightHalfPlaneExpInt hz).norm ?_ measurableSet_Ioi ?_
  · have hpos := (integrableOn_rightHalfPlaneExpInt (z := (z.re : ℂ)) (by simpa using hz)).norm
    refine hpos.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, norm_exp]
    simp
  · intro t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero]

/-- Exponential tail bound $\|E_1(z)\| \le e^{-\mathrm{Re}(z)} / \mathrm{Re}(z)$ for
$\mathrm{Re}(z) > 0$. -/
theorem norm_expIntegralE1_le_exp_neg_div {z : ℂ} (hz : 0 < z.re) :
    ‖expIntegralE1 z‖ ≤ Real.exp (-z.re) / z.re :=
  (norm_expIntegralE1_le_re hz).trans (Real.expIntegralE1_le_exp_neg_div hz)

/-! ### Logarithmic Singularity at the Origin -/

/-- Logarithmic singularity at $z = 0$: $E_1(z) + \gamma + \log z \to 0$ as $z \to 0$. -/
theorem tendsto_expIntegralE1_add_eulerMascheroni_add_log :
    Tendsto (fun z : ℂ ↦ expIntegralE1 z + (Real.eulerMascheroniConstant : ℂ) + Complex.log z)
      (𝓝 0) (𝓝 0) := by
  have hfun : (fun z : ℂ ↦ expIntegralE1 z + (Real.eulerMascheroniConstant : ℂ) + Complex.log z) =
      fun z : ℂ ↦ -SiegelShidlovsky.complexExpIntegralSeries (-z) := by
    ext z
    rw [expIntegralE1_apply]
    ring
  rw [hfun]
  have hcont : Continuous fun z : ℂ ↦ -SiegelShidlovsky.complexExpIntegralSeries (-z) :=
    (SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp continuous_neg).neg
  simpa [SiegelShidlovsky.complexExpIntegralSeries_zero] using hcont.tendsto 0

/-- Pole-cancellation limit along the real axis as $s \to 1^+$: for every $c > 0$,
$$\lim_{s \to 1^+} (s - 1)\exp\bigl(E_1(c(s - 1))\bigr) = \frac{e^{-\gamma}}{c}.$$ -/
theorem tendsto_real_sub_mul_exp_expIntegralE1 {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun s : ℝ ↦ ((s - 1 : ℝ) : ℂ) * Complex.exp (expIntegralE1 (((s - 1) * c : ℝ) : ℂ)))
      (𝓝[>] 1)
      (𝓝 ((Real.exp (-Real.eulerMascheroniConstant) / c : ℝ) : ℂ)) := by
  have h_ev : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ((s - 1 : ℝ) : ℂ) * Complex.exp (expIntegralE1 (((s - 1) * c : ℝ) : ℂ)) =
        (((Real.exp (-Real.eulerMascheroniConstant) / c) *
          Real.exp (-Real.expIntegralSeries (-((s - 1) * c))) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hsc : 0 < (s - 1) * c := mul_pos hs1 hc
    rw [expIntegralE1_ofReal_pos hsc, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Real.expIntegralE1_eq_series hsc,
      show -Real.eulerMascheroniConstant - Real.log ((s - 1) * c) -
        (-((s - 1) * c)).expIntegralSeries =
        -Real.eulerMascheroniConstant + (-Real.log ((s - 1) * c) +
          -(-((s - 1) * c)).expIntegralSeries) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hsc]
    field_simp [hs1.ne', hc.ne']
  refine Tendsto.congr' (Filter.EventuallyEq.symm h_ev) ?_
  have hcont_inner : Continuous fun s : ℝ ↦
      ((Real.exp (-Real.eulerMascheroniConstant) / c) *
        Real.exp (-Real.expIntegralSeries (-((s - 1) * c))) : ℝ) :=
    continuous_const.mul
      (Real.continuous_exp.comp
        (Real.differentiable_expIntegralSeries.continuous.comp
          ((continuous_sub_right 1).mul continuous_const).neg).neg)
  have htend_real : Tendsto (fun s : ℝ ↦
      ((Real.exp (-Real.eulerMascheroniConstant) / c) *
        Real.exp (-Real.expIntegralSeries (-((s - 1) * c))) : ℝ))
      (𝓝[>] 1) (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / c)) := by
    have h0 := (hcont_inner.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa [Real.expIntegralSeries_zero] using h0
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp htend_real

end ComplexExpIntegralE1

end Complex
