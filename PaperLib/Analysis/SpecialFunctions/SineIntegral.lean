module

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Real Sine Integral, Frullani Cosine-Difference Integrals, and Dilogarithmic Integrals

This module develops the real sine integral $\mathrm{Si}(x) = \int_0^x \mathrm{sinc}(t)\,dt$,
positivity and asymptotic growth of the modified cosine integral $\mathrm{Cin}(x)$ together with
the Frullani cosine-difference integral, and Euler's classical dilogarithmic logarithmic integrals
bridged to `TauCeti.Polylog.polylog 2`.

## Main declarations

* `Real.sineIntegral`, `Real.sineIntegral_def`, `Real.sineIntegral_zero`, `Real.sineIntegral_neg`,
  `Real.sineIntegral_eq_integral_sin_div`, `Real.sineIntegral_eq_integral_unit`,
  `Real.hasDerivAt_sineIntegral`, `Real.continuous_sineIntegral`,
  `Real.differentiable_sineIntegral`: definition, parity, integral representations, and regularity
  of $\mathrm{Si}(x)$.
* `Real.intervalIntegrable_sin_sq_div`, `Real.intervalIntegrable_sin_mul_cos_div`,
  `Real.intervalIntegrable_one_sub_cos_div`, `Real.intervalIntegrable_cos_mul_sub_cos_mul_div`,
  `Real.integral_sin_mul_cos_div`: integrability of trigonometric quotients and half-angle
  sine-cosine integral identity.
* `Real.tendsto_sineIntegral_atTop`, `Real.tendsto_sineIntegral_atBot`,
  `Real.abs_sineIntegral_sub_pi_div_two_le`, `Real.abs_sineIntegral_le`,
  `Real.sineIntegral_pos_of_pos_of_le_pi`, `Real.sineIntegral_pi_pos`,
  `Real.sineIntegral_neg_pi_neg`: Dirichlet limits, integration-by-parts tail decay
  $|\mathrm{Si}(x) - \pi/2| \le 2/x$, global bound, and positivity on $(0, \pi]$.
* `Real.modifiedCosineIntegral_nonneg`, `Real.modifiedCosineIntegral_pos`,
  `Real.modifiedCosineIntegral_eq_integral_unit`, `Real.integral_sin_sq_div`,
  `Real.integral_cos_mul_sub_cos_mul_div`, `Real.tendsto_modifiedCosineIntegral_sub_log_atTop`,
  `Real.tendsto_modifiedCosineIntegral_atTop`, `Real.tendsto_modifiedCosineIntegral_div_log_atTop`,
  `Real.tendsto_modifiedCosineIntegral_div_id_atTop`,
  `Real.tendsto_integral_cos_mul_sub_cos_mul_div_atTop`: positivity, logarithmic asymptotics of
  $\mathrm{Cin}(x)$, and the Frullani cosine-difference integral
  $\lim_{R \to \infty} \int_0^R \frac{\cos(a u) - \cos(b u)}{u}\,du = \log(b / a)$.
* `Real.intervalIntegrable_log_one_add_div`, `Real.intervalIntegrable_log_one_sub_div_zero_one`,
  `Real.intervalIntegrable_log_abs_one_sub_div_zero_two`,
  `Real.integral_log_one_sub_div_zero_one`, `Real.integral_log_one_add_div_zero_one`,
  `Real.ofReal_integral_log_one_add_div_zero_one_eq_neg_polylog`,
  `Real.integral_log_abs_one_sub_div_zero_two`: integrability and exact evaluations of the
  dilogarithmic logarithmic integrals on $[0, 1]$ and $[0, 2]$, bridged to
  `TauCeti.Polylog.polylog 2 (-1)`.
* `Real.strictAntiOn_log_one_add_div`, `Real.integral_log_one_add_div_zero_two_pos`,
  `Real.half_integral_log_one_add_div_zero_two_pos`,
  `Real.half_integral_log_one_add_div_zero_two_lt`,
  `Real.half_integral_log_one_add_div_zero_two_ne`: strict monotonicity of
  $s \mapsto \frac{\log(1 + s)}{s}$ on $(0, \infty)$ and strict comparison on $[0, 2]$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Real

/-! ### Real sine integral `Si` -/

/-- The real sine integral $\mathrm{Si}(x) = \int_0^x \mathrm{sinc}(t)\,dt$. -/
noncomputable def sineIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, sinc t

/-- Definitional expansion of `Real.sineIntegral`. -/
theorem sineIntegral_def (x : ℝ) : sineIntegral x = ∫ t in (0 : ℝ)..x, sinc t :=
  rfl

/-- `Real.sineIntegral` vanishes at `0`. -/
@[simp, grind =]
theorem sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral_def]

/-- `Real.sineIntegral` is an odd function: $\mathrm{Si}(-x) = -\mathrm{Si}(x)$. -/
@[simp, grind =]
theorem sineIntegral_neg (x : ℝ) : sineIntegral (-x) = -sineIntegral x := by
  rw [sineIntegral_def, sineIntegral_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) sinc
  simp only [sinc_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm, h]

/-- Quotient integral representation of the real sine integral:
$\mathrm{Si}(x) = \int_0^x \frac{\sin t}{t}\,dt$. -/
theorem sineIntegral_eq_integral_sin_div (x : ℝ) :
    sineIntegral x = ∫ t in (0 : ℝ)..x, sin t / t := by
  rw [sineIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
  exact sinc_of_ne_zero (by simpa using ht)

private lemma integral_comp_mul_div {f : ℝ → ℝ} (hf0 : f 0 = 0) (c R : ℝ) :
    ∫ u in (0 : ℝ)..R, f (c * u) / u = ∫ v in (0 : ℝ)..c * R, f v / v := by
  by_cases hc : c = 0
  · subst hc; simp [hf0]
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R)
      (fun v : ℝ ↦ f v / v) hc
    simp only [mul_zero, smul_eq_mul] at h
    have h' : ∫ v in (0 : ℝ)..c * R, f v / v = c * ∫ u in (0 : ℝ)..R, f (c * u) / (c * u) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [h', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp
    · field_simp [hc, hu]

/-- Unit-interval representation of the real sine integral:
$\mathrm{Si}(x) = \int_0^1 \frac{\sin(x t)}{t}\,dt$. -/
theorem sineIntegral_eq_integral_unit (x : ℝ) :
    sineIntegral x = ∫ t in (0 : ℝ)..1, sin (x * t) / t := by
  rw [sineIntegral_eq_integral_sin_div]
  simpa only [mul_one] using (integral_comp_mul_div sin_zero x 1).symm

/-- Derivative of `Real.sineIntegral` at every real point: $\mathrm{Si}'(x) = \mathrm{sinc}(x)$. -/
theorem hasDerivAt_sineIntegral (x : ℝ) : HasDerivAt sineIntegral (sinc x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_sinc.intervalIntegrable 0 x)
    (continuous_sinc.stronglyMeasurableAtFilter volume (𝓝 x)) continuous_sinc.continuousAt

/-- `Real.sineIntegral` is continuous on `ℝ`. -/
theorem continuous_sineIntegral : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sineIntegral x).continuousAt

/-- `Real.sineIntegral` is differentiable everywhere on `ℝ`. -/
theorem differentiable_sineIntegral : Differentiable ℝ sineIntegral :=
  fun x ↦ (hasDerivAt_sineIntegral x).differentiableAt

private lemma one_sub_cos_div_eq_sin_half_mul_sinc_half (t : ℝ) :
    (1 - cos t) / t = sin (t / 2) * sinc (t / 2) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht2 : t / 2 ≠ 0 := by positivity [ht]
    rw [sinc_of_ne_zero ht2]
    have hcos : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
      have h := cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring, cos_sq'] at h
      linarith
    rw [hcos]
    field_simp [ht]
    ring

private lemma one_sub_cos_mul_div_eq (c t : ℝ) :
    (1 - cos (c * t)) / t = c * (sin (c * t / 2) * sinc (c * t / 2)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have h := one_sub_cos_div_eq_sin_half_mul_sinc_half (c * t)
    rw [← h]
    by_cases ht : t = 0
    · subst ht; simp
    · field_simp [hc, ht]

private lemma continuous_one_sub_cos_mul_div (c : ℝ) :
    Continuous fun t : ℝ ↦ (1 - cos (c * t)) / t := by
  have heq : (fun t : ℝ ↦ (1 - cos (c * t)) / t) =
      fun t ↦ c * (sin (c * t / 2) * sinc (c * t / 2)) :=
    funext (one_sub_cos_mul_div_eq c)
  rw [heq]
  exact continuous_const.mul ((continuous_sin.comp (by fun_prop)).mul
    (continuous_sinc.comp (by fun_prop)))

/-- `t ↦ sin t ^ 2 / t` is interval-integrable on every real interval. -/
theorem intervalIntegrable_sin_sq_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ sin t ^ 2 / t) volume a b := by
  refine ((continuous_sinc.mul continuous_sin).intervalIntegrable a b).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  change sinc t * sin t = sin t ^ 2 / t
  rw [sinc_of_ne_zero ht0, sq, mul_div_right_comm]

/-- `t ↦ sin t * cos t / t` is interval-integrable on every real interval. -/
theorem intervalIntegrable_sin_mul_cos_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ sin t * cos t / t) volume a b := by
  refine ((continuous_sinc.mul continuous_cos).intervalIntegrable a b).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  change sinc t * cos t = sin t * cos t / t
  rw [sinc_of_ne_zero ht0, div_mul_eq_mul_div]

/-- `t ↦ (1 - cos t) / t` is interval-integrable on every real interval. -/
theorem intervalIntegrable_one_sub_cos_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - cos t) / t) volume a b := by
  simpa using (continuous_one_sub_cos_mul_div 1).intervalIntegrable a b

/-- `t ↦ (cos (a * t) - cos (b * t)) / t` is interval-integrable on every real interval. -/
theorem intervalIntegrable_cos_mul_sub_cos_mul_div (a b c d : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (cos (a * t) - cos (b * t)) / t) volume c d := by
  have heq : (fun t : ℝ ↦ (cos (a * t) - cos (b * t)) / t) =
      fun t ↦ (1 - cos (b * t)) / t - (1 - cos (a * t)) / t := by
    funext t; ring
  rw [heq]
  exact ((continuous_one_sub_cos_mul_div b).sub
    (continuous_one_sub_cos_mul_div a)).intervalIntegrable c d

/-- Double-angle sine-cosine integral identity:
$\int_0^u \frac{\sin v \cos v}{v}\,dv = \frac{1}{2}\mathrm{Si}(2u)$. -/
theorem integral_sin_mul_cos_div (u : ℝ) :
    ∫ v in (0 : ℝ)..u, sin v * cos v / v = (1 / 2) * sineIntegral (2 * u) := by
  rw [sineIntegral_eq_integral_sin_div, ← integral_comp_mul_div sin_zero 2 u,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun v _ ↦ by rw [sin_two_mul]; ring

/-- Dirichlet limit of `Real.sineIntegral` at $+\infty$:
$\lim_{x \to +\infty} \mathrm{Si}(x) = \frac{\pi}{2}$. -/
theorem tendsto_sineIntegral_atTop : Tendsto sineIntegral atTop (𝓝 (π / 2)) :=
  TauCeti.Contour.tendsto_integral_sinc_atTop

/-- Dirichlet limit of `Real.sineIntegral` at $-\infty$:
$\lim_{x \to -\infty} \mathrm{Si}(x) = -\frac{\pi}{2}$. -/
theorem tendsto_sineIntegral_atBot : Tendsto sineIntegral atBot (𝓝 (-(π / 2))) := by
  have h : Tendsto (fun x : ℝ ↦ -sineIntegral (-x)) atBot (𝓝 (-(π / 2))) :=
    (tendsto_sineIntegral_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x ↦ ?_
  rw [sineIntegral_neg, neg_neg]

private lemma integrableOn_inv_sq_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Ioi x) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp
  rw [rpow_neg (hx.trans hu).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]

private lemma integral_inv_sq_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi x, (1 : ℝ) / u ^ 2 = 1 / x := by
  have hcongr : ∫ u in Ioi x, (1 : ℝ) / u ^ 2 = ∫ u in Ioi x, u ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [rpow_neg (hx.trans hu).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        rpow_natCast, one_div]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx]
  norm_num
  rw [rpow_neg_one]

private lemma integrableOn_cos_div_sq_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ cos u / u ^ 2) (Ioi x) := by
  refine (integrableOn_inv_sq_Ioi hx).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) 2)]
  exact div_le_div_of_nonneg_right (abs_cos_le_one u) (pow_nonneg (hx.trans hu).le 2)

private lemma sineIntegral_sub_eq_ibp {x R : ℝ} (hx : 0 < x) (hR : x ≤ R) :
    sineIntegral R - sineIntegral x =
      cos x / x - cos R / R - ∫ u in x..R, cos u / u ^ 2 := by
  have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦
    (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
  have hdiff : sineIntegral R - sineIntegral x = ∫ u in x..R, sin u / u := by
    rw [sineIntegral_def, sineIntegral_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_sinc.intervalIntegrable 0 x) (continuous_sinc.intervalIntegrable x R),
      add_sub_cancel_left]
    refine intervalIntegral.integral_congr fun u hu ↦ sinc_of_ne_zero (hpos u hu)
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ sin u / u) volume x R :=
    (continuous_sin.continuousOn.div continuousOn_id hpos).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ cos u / u ^ 2) volume x R :=
    (continuous_cos.continuousOn.div (continuous_pow 2).continuousOn
      (fun u hu ↦ pow_ne_zero 2 (hpos u hu))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -cos u / u)
    (fun u hu ↦ by
      have hu0 := hpos u hu
      exact ((hasDerivAt_cos u).fun_neg.fun_div (hasDerivAt_id u) hu0).congr_deriv (by
        simp only [id_eq]; field_simp [hu0]; ring))
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, neg_div, neg_div] at hftc
  rw [hdiff]
  linarith

/-- Integration-by-parts tail decay estimate for `Real.sineIntegral`:
for every $x > 0$, $|\mathrm{Si}(x) - \frac{\pi}{2}| \le \frac{2}{x}$. -/
theorem abs_sineIntegral_sub_pi_div_two_le {x : ℝ} (hx : 0 < x) :
    |sineIntegral x - π / 2| ≤ 2 / x := by
  have hcos : Tendsto (fun R : ℝ ↦ cos R / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_cos_le_one R) hR.le
  have hint := intervalIntegral_tendsto_integral_Ioi x (integrableOn_cos_div_sq_Ioi hx) tendsto_id
  have hL : Tendsto (fun R : ℝ ↦ sineIntegral R - sineIntegral x) atTop
      (𝓝 (π / 2 - sineIntegral x)) :=
    tendsto_sineIntegral_atTop.sub_const (sineIntegral x)
  have hR : Tendsto (fun R : ℝ ↦ cos x / x - cos R / R - ∫ u in x..R, cos u / u ^ 2) atTop
      (𝓝 (cos x / x - 0 - ∫ u in Ioi x, cos u / u ^ 2)) :=
    ((tendsto_const_nhds.sub hcos).sub hint)
  have heq : π / 2 - sineIntegral x = cos x / x - ∫ u in Ioi x, cos u / u ^ 2 := by
    have h := tendsto_nhds_unique hL (hR.congr' (by
      filter_upwards [eventually_ge_atTop x] with R hR'
      exact (sineIntegral_sub_eq_ibp hx hR').symm))
    simpa only [sub_zero] using h
  have h1 : |cos x / x| ≤ 1 / x := by
    rw [abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) hx.le
  have h2 : |∫ u in Ioi x, cos u / u ^ 2| ≤ 1 / x := by
    calc |∫ u in Ioi x, cos u / u ^ 2|
        = ‖∫ u in Ioi x, cos u / u ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Ioi x, ‖cos u / u ^ 2‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi x, (1 : ℝ) / u ^ 2 := by
          refine setIntegral_mono_on (integrableOn_cos_div_sq_Ioi hx).norm
            (integrableOn_inv_sq_Ioi hx) measurableSet_Ioi fun u hu ↦ ?_
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) 2)]
          exact div_le_div_of_nonneg_right (abs_cos_le_one u) (pow_nonneg (hx.trans hu).le 2)
      _ = 1 / x := integral_inv_sq_Ioi hx
  rw [abs_sub_comm, heq]
  calc |cos x / x - ∫ u in Ioi x, cos u / u ^ 2|
      ≤ |cos x / x| + |∫ u in Ioi x, cos u / u ^ 2| := abs_sub _ _
    _ ≤ 1 / x + 1 / x := add_le_add h1 h2
    _ = 2 / x := by ring

/-- Global uniform bound for `Real.sineIntegral`: for all $x \in \mathbb{R}$,
$|\mathrm{Si}(x)| \le \frac{\pi}{2} + 2$. -/
theorem abs_sineIntegral_le (x : ℝ) : |sineIntegral x| ≤ π / 2 + 2 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |sineIntegral y| ≤ π / 2 + 2 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · rw [← abs_neg, ← sineIntegral_neg]
      exact h (-x) (neg_nonneg.mpr hx)
  intro y hy
  rcases le_or_gt y 1 with hy1 | hy1
  · have hbound : |sineIntegral y| ≤ y := by
      rw [sineIntegral_def, ← Real.norm_eq_abs]
      calc ‖∫ t in (0 : ℝ)..y, sinc t‖
          ≤ ∫ t in (0 : ℝ)..y, ‖sinc t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy
        _ ≤ ∫ t in (0 : ℝ)..y, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hy
              (continuous_sinc.norm.intervalIntegrable 0 y) intervalIntegrable_const
              fun t _ ↦ by simpa [Real.norm_eq_abs] using abs_sinc_le_one t
        _ = y := by simp
    linarith [pi_pos]
  · have htail := abs_sineIntegral_sub_pi_div_two_le (zero_lt_one.trans hy1)
    have hdiv : 2 / y ≤ 2 := by
      rw [div_le_iff₀ (zero_lt_one.trans hy1)]
      linarith
    calc |sineIntegral y|
        = |(sineIntegral y - π / 2) + π / 2| := by ring_nf
      _ ≤ |sineIntegral y - π / 2| + |π / 2| := abs_add_le _ _
      _ ≤ 2 / y + π / 2 := by rw [abs_of_pos pi_div_two_pos]; linarith
      _ ≤ π / 2 + 2 := by linarith

/-- Positivity of `Real.sineIntegral` on $(0, \pi]$: for $0 < x \le \pi$, $0 < \mathrm{Si}(x)$. -/
theorem sineIntegral_pos_of_pos_of_le_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π) :
    0 < sineIntegral x := by
  rw [sineIntegral_def]
  refine intervalIntegral.integral_pos hx0 continuous_sinc.continuousOn
    (fun t ht ↦ sinc_nonneg (by
      rw [abs_of_nonneg ht.1.le]
      exact ht.2.trans hxpi))
    ⟨0, left_mem_Icc.mpr hx0.le, by simp⟩

/-- Non-vacuity witness: $0 < \mathrm{Si}(\pi)$. -/
theorem sineIntegral_pi_pos : 0 < sineIntegral π :=
  sineIntegral_pos_of_pos_of_le_pi pi_pos le_rfl

/-- Sign-reversal witness: $\mathrm{Si}(-\pi) < 0$. -/
theorem sineIntegral_neg_pi_neg : sineIntegral (-π) < 0 := by
  rw [sineIntegral_neg]
  linarith [sineIntegral_pi_pos]

/-! ### Modified cosine integral `Cin` and Frullani cosine-difference integrals -/

/-- `Real.modifiedCosineIntegral` is everywhere nonnegative on `ℝ`. -/
theorem modifiedCosineIntegral_nonneg (x : ℝ) : 0 ≤ modifiedCosineIntegral x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 0 ≤ modifiedCosineIntegral y by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · rw [← modifiedCosineIntegral_neg]
      exact h (-x) (neg_nonneg.mpr hx)
  intro y hy
  rw [modifiedCosineIntegral_eq_integral]
  exact intervalIntegral.integral_nonneg hy fun t ht ↦
    div_nonneg (sub_nonneg.mpr (cos_le_one t)) ht.1

/-- `Real.modifiedCosineIntegral` is strictly positive away from `0`. -/
theorem modifiedCosineIntegral_pos {x : ℝ} (hx : x ≠ 0) : 0 < modifiedCosineIntegral x := by
  suffices h : ∀ y : ℝ, 0 < y → 0 < modifiedCosineIntegral y by
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [← modifiedCosineIntegral_neg]
      exact h (-x) (neg_pos.mpr hx')
    · exact h x hx'
  intro y hy
  rw [modifiedCosineIntegral_eq_integral]
  have hcont : Continuous fun t : ℝ ↦ (1 - cos t) / t := by
    simpa using continuous_one_sub_cos_mul_div 1
  refine intervalIntegral.integral_pos hy hcont.continuousOn
    (fun t ht ↦ div_nonneg (sub_nonneg.mpr (cos_le_one t)) ht.1.le) ?_
  refine ⟨min (y / 2) 1, ⟨le_min (by linarith) zero_le_one, (min_le_left _ _).trans (by linarith)⟩,
    ?_⟩
  have hm_pos : 0 < min (y / 2) 1 := lt_min (half_pos hy) zero_lt_one
  have hm_lt : min (y / 2) 1 < π := (min_le_right _ _).trans_lt (by linarith [two_le_pi])
  have hcos_lt : cos (min (y / 2) 1) < 1 := by
    have h := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hm_pos.le, hm_lt.le⟩ hm_pos
    simpa only [cos_zero] using h
  exact div_pos (sub_pos.mpr hcos_lt) hm_pos

private lemma integral_one_sub_cos_mul_div (c R : ℝ) :
    ∫ u in (0 : ℝ)..R, (1 - cos (c * u)) / u = modifiedCosineIntegral (c * R) := by
  rw [modifiedCosineIntegral_eq_integral]
  exact integral_comp_mul_div (f := fun v : ℝ ↦ 1 - cos v) (by simp) c R

/-- Unit-interval representation of the modified cosine integral:
$\mathrm{Cin}(x) = \int_0^1 \frac{1 - \cos(x t)}{t}\,dt$. -/
theorem modifiedCosineIntegral_eq_integral_unit (x : ℝ) :
    modifiedCosineIntegral x = ∫ t in (0 : ℝ)..1, (1 - cos (x * t)) / t := by
  simpa using (integral_one_sub_cos_mul_div x 1).symm

/-- Half-angle sine-squared integral identity:
$\int_0^u \frac{\sin^2 v}{v}\,dv = \frac{1}{2}\mathrm{Cin}(2u)$. -/
theorem integral_sin_sq_div (u : ℝ) :
    ∫ v in (0 : ℝ)..u, sin v ^ 2 / v = (1 / 2) * modifiedCosineIntegral (2 * u) := by
  rw [← integral_one_sub_cos_mul_div 2 u, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hcos : cos (2 * v) = 1 - 2 * sin v ^ 2 := by
    rw [cos_two_mul', cos_sq']; ring
  rw [hcos]; ring

/-- Exact evaluation of the truncated cosine-difference integral in terms of $\mathrm{Cin}$:
$\int_0^R \frac{\cos(a u) - \cos(b u)}{u}\,du = \mathrm{Cin}(b R) - \mathrm{Cin}(a R)$. -/
theorem integral_cos_mul_sub_cos_mul_div (a b R : ℝ) :
    ∫ u in (0 : ℝ)..R, (cos (a * u) - cos (b * u)) / u =
      modifiedCosineIntegral (b * R) - modifiedCosineIntegral (a * R) := by
  have heq : (fun u : ℝ ↦ (cos (a * u) - cos (b * u)) / u) =
      fun u ↦ (1 - cos (b * u)) / u - (1 - cos (a * u)) / u := by
    funext u; ring
  rw [heq, intervalIntegral.integral_sub
    ((continuous_one_sub_cos_mul_div b).intervalIntegrable 0 R)
    ((continuous_one_sub_cos_mul_div a).intervalIntegrable 0 R),
    integral_one_sub_cos_mul_div b R, integral_one_sub_cos_mul_div a R]

/-- Logarithmic asymptotic of `Real.modifiedCosineIntegral`:
$\lim_{x \to +\infty} (\mathrm{Cin}(x) - \log x) = \gamma$. -/
theorem tendsto_modifiedCosineIntegral_sub_log_atTop :
    Tendsto (fun x : ℝ ↦ modifiedCosineIntegral x - log x) atTop (𝓝 eulerMascheroniConstant) := by
  have h : Tendsto (fun x : ℝ ↦ eulerMascheroniConstant - cosineIntegral x) atTop
      (𝓝 eulerMascheroniConstant) := by
    simpa only [sub_zero] using tendsto_cosineIntegral_atTop.const_sub eulerMascheroniConstant
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [cosineIntegral_of_pos hx]; ring

/-- `Real.modifiedCosineIntegral` diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_modifiedCosineIntegral_atTop :
    Tendsto modifiedCosineIntegral atTop atTop := by
  have h := tendsto_modifiedCosineIntegral_sub_log_atTop.add_atTop tendsto_log_atTop
  exact h.congr fun x ↦ by ring

/-- Leading logarithmic equivalence for `Real.modifiedCosineIntegral`:
$\lim_{x \to +\infty} \frac{\mathrm{Cin}(x)}{\log x} = 1$. -/
theorem tendsto_modifiedCosineIntegral_div_log_atTop :
    Tendsto (fun x : ℝ ↦ modifiedCosineIntegral x / log x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ ↦ (modifiedCosineIntegral x - log x) / log x + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_modifiedCosineIntegral_sub_log_atTop.div_atTop tendsto_log_atTop).add_const 1
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : log x ≠ 0 := (log_pos hx).ne'
  field_simp [hlog]
  ring

/-- Sublinear growth of `Real.modifiedCosineIntegral`:
$\lim_{x \to +\infty} \frac{\mathrm{Cin}(x)}{x} = 0$. -/
theorem tendsto_modifiedCosineIntegral_div_id_atTop :
    Tendsto (fun x : ℝ ↦ modifiedCosineIntegral x / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (modifiedCosineIntegral x - log x) / x) atTop (𝓝 0) :=
    tendsto_modifiedCosineIntegral_sub_log_atTop.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦ (modifiedCosineIntegral x - log x) / x + log x / x)
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact hsum.congr fun x ↦ by ring

/-- Frullani cosine-difference integral: for $a > 0$ and $b > 0$,
$\lim_{R \to +\infty} \int_0^R \frac{\cos(a u) - \cos(b u)}{u}\,du = \log(b / a)$. -/
theorem tendsto_integral_cos_mul_sub_cos_mul_div_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, (cos (a * u) - cos (b * u)) / u)
      atTop (𝓝 (log (b / a))) := by
  have htb : Tendsto (fun R : ℝ ↦ modifiedCosineIntegral (b * R) - log (b * R))
      atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_modifiedCosineIntegral_sub_log_atTop.comp (tendsto_id.const_mul_atTop hb)
  have hta : Tendsto (fun R : ℝ ↦ modifiedCosineIntegral (a * R) - log (a * R))
      atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_modifiedCosineIntegral_sub_log_atTop.comp (tendsto_id.const_mul_atTop ha)
  have hlim : Tendsto (fun R : ℝ ↦
      (modifiedCosineIntegral (b * R) - log (b * R)) -
        (modifiedCosineIntegral (a * R) - log (a * R)) + log (b / a))
      atTop (𝓝 (log (b / a))) := by
    simpa only [sub_self, zero_add] using (htb.sub hta).add_const (log (b / a))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [integral_cos_mul_sub_cos_mul_div, log_mul hb.ne' hR.ne', log_mul ha.ne' hR.ne',
    log_div hb.ne' ha.ne']
  ring

/-! ### Dilogarithmic logarithmic integrals and polylogarithm bridge -/

private lemma hasDerivAt_log_one_add {s : ℝ} (hs : 0 < 1 + s) :
    HasDerivAt (fun t : ℝ ↦ log (1 + t)) (1 / (1 + s)) s := by
  simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hs.ne'

private noncomputable def logOneAddDivExt (s : ℝ) : ℝ :=
  if s = 0 then 1 else log (1 + s) / s

private lemma continuousOn_logOneAddDivExt : ContinuousOn logOneAddDivExt (Ioi (-1 : ℝ)) := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    have hd : HasDerivAt (fun t : ℝ ↦ log (1 + t)) 1 0 := by
      simpa using hasDerivAt_log_one_add (s := 0) (by norm_num)
    have hlim : Tendsto (fun t : ℝ ↦ log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
      rw [hasDerivAt_iff_tendsto_slope] at hd
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hlim' : Tendsto logOneAddDivExt (𝓝[≠] 0) (𝓝 (logOneAddDivExt 0)) := by
      simp only [logOneAddDivExt, ite_true]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [logOneAddDivExt, Set.mem_compl_singleton_iff.mp ht]
    exact (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_iff_punctured_nhds.mpr hlim').tendsto)
  · have hpos : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have hc : ContinuousAt (fun t : ℝ ↦ log (1 + t) / t) s := by
      refine (ContinuousAt.log (by fun_prop) hpos.ne').div continuousAt_id hs0
    have hev : logOneAddDivExt =ᶠ[𝓝 s] fun t : ℝ ↦ log (1 + t) / t := by
      filter_upwards [eventually_ne_nhds hs0] with t ht
      simp [logOneAddDivExt, ht]
    exact (hc.congr hev.symm).continuousWithinAt

/-- For every `a, b > -1`, `s ↦ log (1 + s) / s` is interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_log_one_add_div {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun s : ℝ ↦ log (1 + s) / s) volume a b := by
  have hsub : uIcc a b ⊆ Ioi (-1 : ℝ) := fun s hs ↦
    lt_of_lt_of_le (lt_min ha hb) (mem_uIcc.mp hs |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))
  have hint : IntervalIntegrable logOneAddDivExt volume a b :=
    (continuousOn_logOneAddDivExt.mono hsub).intervalIntegrable
  refine hint.congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
  have hs0 : s ≠ 0 := by simpa using hs
  simp [logOneAddDivExt, hs0]

private lemma intervalIntegrable_log_sub_div {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ log (s - c) / s) volume a b := by
  have hlog : IntervalIntegrable (fun s : ℝ ↦ log (s - c)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c
  have hinv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (uIcc a b) :=
    continuousOn_inv₀.mono fun s hs ↦ (ha.trans_le ((uIcc_of_le hab ▸ hs).1)).ne'
  simpa only [div_eq_mul_inv] using hlog.mul_continuousOn hinv

/-- `s ↦ log (1 - s) / s` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_log_one_sub_div_zero_one :
    IntervalIntegrable (fun s : ℝ ↦ log (1 - s) / s) volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ log (1 - s) / s) volume 0 (1 / 2) := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ log (1 + s) / s) volume (-(1 / 2)) 0 :=
      intervalIntegrable_log_one_add_div (by norm_num) (by norm_num)
    have hbase : IntervalIntegrable (fun s : ℝ ↦ -(log (1 + (0 - s)) / (0 - s)))
        volume (0 - -(1 / 2)) (0 - 0) := (h0.comp_sub_left (0 : ℝ)).neg
    have hfun : (fun s : ℝ ↦ -(log (1 + (0 - s)) / (0 - s))) = fun s ↦ log (1 - s) / s := by
      funext s; rw [zero_sub, sub_eq_add_neg, div_neg, neg_neg]
    rw [hfun] at hbase
    norm_num at hbase
    exact hbase.symm
  have h2 : IntervalIntegrable (fun s : ℝ ↦ log (1 - s) / s) volume (1 / 2) 1 := by
    have hlog : IntervalIntegrable (fun s : ℝ ↦ log (1 - s)) volume (1 / 2) 1 := by
      have h :=
        (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1 / 2)).comp_sub_left 1
      have h' := h.symm
      norm_num at h'
      exact h'
    have hinv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (uIcc (1 / 2) 1) :=
      continuousOn_inv₀.mono fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
        exact ne_of_gt (by linarith [hs.1])
    simpa only [div_eq_mul_inv] using hlog.mul_continuousOn hinv
  exact h1.trans h2

/-- `s ↦ log |1 - s| / s` is interval-integrable on `[0, 2]`. -/
theorem intervalIntegrable_log_abs_one_sub_div_zero_two :
    IntervalIntegrable (fun s : ℝ ↦ log |1 - s| / s) volume 0 2 := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ log |1 - s| / s) volume 0 1 := by
    refine intervalIntegrable_log_one_sub_div_zero_one.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have h2 : IntervalIntegrable (fun s : ℝ ↦ log |1 - s| / s) volume 1 2 := by
    refine (intervalIntegrable_log_sub_div (by norm_num : (1 : ℝ) ≤ 2) zero_lt_one 1).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
  exact h1.trans h2

/-- Euler's dilogarithmic integral on `[0, 1]`:
$\int_0^1 \frac{\log(1 - s)}{s}\,ds = -\frac{\pi^2}{6}$. -/
theorem integral_log_one_sub_div_zero_one :
    ∫ s in (0 : ℝ)..1, log (1 - s) / s = -(π ^ 2 / 6) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun n s ↦ s ^ n / ((n : ℝ) + 1)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    ((continuous_pow n).div_const _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF_eval : ∀ n : ℕ, ∫ s, F n s ∂μ = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    change ∫ s in Ioo (0 : ℝ) 1, s ^ n / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) ^ 2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hF_norm : ∀ n : ℕ, ∫ s, ‖F n s‖ ∂μ = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [← hF_eval n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact abs_of_nonneg (div_nonneg (pow_nonneg hs.1.le n) (by positivity))
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero,
      sub_zero, Nat.cast_add, Nat.cast_one] using h
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂μ := by
    simp only [hF_norm]
    exact hzeta.summable
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, (∑' n : ℕ, F n s) = -log (1 - s) / s := by
    intro s hs
    have habs : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    have hlog := (hasSum_pow_div_log_of_abs_lt_one habs).div_const s
    have hcongr : (fun n : ℕ ↦ s ^ (n + 1) / ((n : ℝ) + 1) / s) = fun n ↦ F n s := by
      funext n
      dsimp [F]
      rw [pow_succ]
      field_simp [hs.1.ne']
    rw [hcongr] at hlog
    exact hlog.tsum_eq
  have hneg : ∫ s in Ioo (0 : ℝ) 1, (-log (1 - s) / s) = π ^ 2 / 6 := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hpt]
    change ∫ s, (∑' n, F n s) ∂μ = π ^ 2 / 6
    rw [← htsum]
    simp only [hF_eval]
    exact hzeta.tsum_eq
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hrew : (fun s : ℝ ↦ log (1 - s) / s) = fun s ↦ -(-log (1 - s) / s) := by
    funext s; ring
  rw [hrew, MeasureTheory.integral_neg, hneg]

/-- Euler's alternating dilogarithmic integral on `[0, 1]`:
$\int_0^1 \frac{\log(1 + s)}{s}\,ds = \frac{\pi^2}{12}$. -/
theorem integral_log_one_add_div_zero_one :
    ∫ s in (0 : ℝ)..1, log (1 + s) / s = π ^ 2 / 12 := by
  have himg : (fun s : ℝ ↦ s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨√u, ⟨sqrt_pos.mpr hu0, ?_⟩, sq_sqrt hu0.le⟩
      have h1 : √u < √1 := sqrt_lt_sqrt hu0.le hu1
      simpa using h1
  have hinj : InjOn (fun s : ℝ ↦ s ^ 2) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have h := congrArg (fun r ↦ √r) hxy
    simpa only [sqrt_sq hx.1.le, sqrt_sq hy.1.le] using h
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
    (g := fun u : ℝ ↦ log (1 - u) / u) measurableSet_Ioo
    (fun s _ ↦ (hasDerivAt_pow 2 s).hasDerivWithinAt.congr_deriv (by ring)) hinj
  rw [himg] at hjac
  have hint_sub : IntegrableOn (fun s : ℝ ↦ log (1 - s) / s) (Ioo 0 1) :=
    (intervalIntegrable_log_one_sub_div_zero_one.1).mono_set Ioo_subset_Ioc_self
  have hint_add : IntegrableOn (fun s : ℝ ↦ log (1 + s) / s) (Ioo 0 1) :=
    ((intervalIntegrable_log_one_add_div (a := 0) (b := 1)
      (by norm_num) (by norm_num)).1).mono_set Ioo_subset_Ioc_self
  have hsplit : ∫ s in Ioo (0 : ℝ) 1, |(2 : ℝ) * s| • (log (1 - s ^ 2) / s ^ 2) =
      2 * ((∫ s in Ioo (0 : ℝ) 1, log (1 - s) / s) +
        ∫ s in Ioo (0 : ℝ) 1, log (1 + s) / s) := by
    rw [← integral_add hint_sub hint_add, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1 : 0 < 1 - s := sub_pos.mpr hs.2
    have h2 : 0 < 1 + s := by linarith [hs.1]
    have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hs.1), hfac, log_mul h1.ne' h2.ne']
    field_simp [hs.1.ne']
  have hlhs : ∫ u in Ioo (0 : ℝ) 1, log (1 - u) / u = -(π ^ 2 / 6) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_log_one_sub_div_zero_one]
  rw [hlhs, hsplit, hlhs] at hjac
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  linarith

/-- Bridge between the real integral $\int_0^1 \frac{\log(1 + s)}{s}\,ds$ and the
principal dilogarithm `TauCeti.Polylog.polylog 2 (-1)`. -/
theorem ofReal_integral_log_one_add_div_zero_one_eq_neg_polylog :
    ((∫ s in (0 : ℝ)..1, log (1 + s) / s : ℝ) : ℂ) = -TauCeti.Polylog.polylog 2 (-1) := by
  have hpl := TauCeti.Polylog.polylog_nat_add_two 0 (-1)
  have h2 : ((0 + 2 : ℕ) : ℤ) = (2 : ℤ) := rfl
  rw [h2, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at hpl
  rw [hpl, ← intervalIntegral.integral_ofReal]
  have hcongr : ∫ t : ℝ in (0 : ℝ)..1,
      ((-log t : ℝ) : ℂ) ^ 0 * (-Complex.log (1 - (t : ℂ) * (-1))) / (t : ℂ) =
      ∫ t : ℝ in (0 : ℝ)..1, -((log (1 + t) / t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1t : (1 : ℂ) - (t : ℂ) * (-1) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
    rw [pow_zero, one_mul, h1t, ← Complex.ofReal_log (by linarith [ht.1]),
      neg_div, Complex.ofReal_div]
  rw [hcongr, intervalIntegral.integral_neg, neg_neg]

/-- Logarithmic integral with interior singularity at $s = 1$:
$\int_0^2 \frac{\log|1 - s|}{s}\,ds = -\frac{\pi^2}{4}$. -/
theorem integral_log_abs_one_sub_div_zero_two :
    ∫ s in (0 : ℝ)..2, log |1 - s| / s = -(π ^ 2 / 4) := by
  have hint01 : IntervalIntegrable (fun s : ℝ ↦ log |1 - s| / s) volume 0 1 :=
    intervalIntegrable_log_abs_one_sub_div_zero_two.mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; norm_num))
  have hint12 : IntervalIntegrable (fun s : ℝ ↦ log |1 - s| / s) volume 1 2 :=
    intervalIntegrable_log_abs_one_sub_div_zero_two.mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hpart1 : ∫ s in (0 : ℝ)..1, log |1 - s| / s = -(π ^ 2 / 6) := by
    rw [← integral_log_one_sub_div_zero_one]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hpart2_shift : ∫ s in (1 : ℝ)..2, log |1 - s| / s =
      ∫ t in (0 : ℝ)..1, log t / (1 + t) := by
    have h1 : ∫ s in (1 : ℝ)..2, log |1 - s| / s = ∫ s in (1 : ℝ)..2, log (s - 1) / s := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
    rw [h1]
    have hsub := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ log (s - 1) / s) (1 : ℝ)
    simp only [zero_add, show (1 : ℝ) + 1 = 2 by norm_num, add_sub_cancel_right] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm]
  have hpart2 : ∫ t in (0 : ℝ)..1, log t / (1 + t) = -(π ^ 2 / 12) := by
    have hint_a : IntervalIntegrable (fun t : ℝ ↦ log (1 + t) / t) volume 0 1 :=
      intervalIntegrable_log_one_add_div (by norm_num) (by norm_num)
    have hint_b : IntervalIntegrable (fun t : ℝ ↦ log t / (1 + t)) volume 0 1 := by
      have hinv : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (uIcc (0 : ℝ) 1) :=
        continuousOn_inv₀.comp (by fun_prop) fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          exact ne_of_gt (by linarith [ht.1])
      simpa only [div_eq_mul_inv] using
        intervalIntegral.intervalIntegrable_log'.mul_continuousOn hinv
    have hbdry0 : Tendsto (fun t : ℝ ↦ log t * log (1 + t)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |log t * t ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [abs_zero] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hlog_nn : 0 ≤ log (1 + t) := log_nonneg (by linarith [ht.1])
      have hlog_le : log (1 + t) ≤ t := by
        linarith [log_le_sub_one_of_pos (by linarith [ht.1] : 0 < 1 + t)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nn, rpow_one, abs_mul, abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
    have hbdry1 : Tendsto (fun t : ℝ ↦ log t * log (1 + t)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ log t * log (1 + t)) 1 := by
        fun_prop (disch := norm_num)
      simpa only [log_one, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (f := fun t : ℝ ↦ log t * log (1 + t))
      (f' := fun t : ℝ ↦ log (1 + t) / t + log t / (1 + t))
      (fun t ht ↦ ((hasDerivAt_log ht.1.ne').mul
        (hasDerivAt_log_one_add (by linarith [ht.1]))).congr_deriv (by ring))
      (hint_a.add hint_b) hbdry0 hbdry1
    rw [sub_self, intervalIntegral.integral_add hint_a hint_b,
      integral_log_one_add_div_zero_one] at hftc
    linarith
  rw [hpart1, hpart2_shift, hpart2]
  ring

/-! ### Strict monotonicity and comparison on `[0, 2]` -/

/-- The quotient $s \mapsto \frac{\log(1 + s)}{s}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_log_one_add_div :
    StrictAntiOn (fun s : ℝ ↦ log (1 + s) / s) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro s hs
    exact ((ContinuousAt.log (by fun_prop) (by linarith [mem_Ioi.mp hs] : 1 + s ≠ 0)).div
      continuousAt_id (mem_Ioi.mp hs).ne').continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have hs0 : 0 < s := hs
    have h1s : 0 < 1 + s := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ log (1 + t) / t)
        ((s / (1 + s) - log (1 + s)) / s ^ 2) s := by
      refine ((hasDerivAt_log_one_add h1s).div (hasDerivAt_id s) hs0.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp [hs0.ne', h1s.ne']
    rw [hd.deriv]
    have hlt : s / (1 + s) < log (1 + s) := by
      have hne : (1 + s)⁻¹ ≠ 1 := by
        intro heq
        have : 1 + s = 1 := by simpa using congrArg Inv.inv heq
        linarith
      have h := log_lt_sub_one_of_pos (inv_pos.mpr h1s) hne
      rw [log_inv] at h
      have hrew : (1 + s)⁻¹ - 1 = -(s / (1 + s)) := by field_simp [h1s.ne']; ring
      linarith
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_pos hs0)

/-- Strict positivity: $0 < \int_0^2 \frac{\log(1 + s)}{s}\,ds$. -/
theorem integral_log_one_add_div_zero_two_pos :
    0 < ∫ s in (0 : ℝ)..2, log (1 + s) / s := by
  have heq : ∫ s in (0 : ℝ)..2, log (1 + s) / s = ∫ s in (0 : ℝ)..2, logOneAddDivExt s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs _
    simp [logOneAddDivExt, show s ≠ 0 by simpa using hs]
  rw [heq]
  have hsub : Icc (0 : ℝ) 2 ⊆ Ioi (-1 : ℝ) := fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 2)
    (continuousOn_logOneAddDivExt.mono hsub) ?_
    ⟨0, left_mem_Icc.mpr (by norm_num), by simp [logOneAddDivExt]⟩
  intro s hs
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [logOneAddDivExt, hs0, ite_false]
  exact div_nonneg (log_nonneg (by linarith [hs.1])) hs.1.le

/-- Strict positivity of the half-integral:
$0 < \frac{1}{2} \int_0^2 \frac{\log(1 + s)}{s}\,ds$. -/
theorem half_integral_log_one_add_div_zero_two_pos :
    0 < (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..2, log (1 + s) / s :=
  mul_pos (by norm_num) integral_log_one_add_div_zero_two_pos

/-- Strict comparison inequality:
$\frac{1}{2} \int_0^2 \frac{\log(1 + s)}{s}\,ds < \frac{\pi^2}{12}$. -/
theorem half_integral_log_one_add_div_zero_two_lt :
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..2, log (1 + s) / s < π ^ 2 / 12 := by
  have hint01 : IntervalIntegrable (fun s : ℝ ↦ log (1 + s) / s) volume 0 1 :=
    intervalIntegrable_log_one_add_div (by norm_num) (by norm_num)
  have hint12 : IntervalIntegrable (fun s : ℝ ↦ log (1 + s) / s) volume 1 2 :=
    intervalIntegrable_log_one_add_div (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12,
    integral_log_one_add_div_zero_one]
  suffices hlt : ∫ s in (1 : ℝ)..2, log (1 + s) / s < π ^ 2 / 12 by linarith
  rw [← integral_log_one_add_div_zero_one]
  have hshift : ∫ s in (1 : ℝ)..2, log (1 + s) / s =
      ∫ t in (0 : ℝ)..1, log (1 + (t + 1)) / (t + 1) := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ log (1 + s) / s) (1 : ℝ)
    simpa only [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] using h.symm
  rw [hshift]
  have hdiff_eq :
      (∫ t in (0 : ℝ)..1, log (1 + t) / t) - ∫ t in (0 : ℝ)..1, log (1 + (t + 1)) / (t + 1) =
        ∫ t in (0 : ℝ)..1, (logOneAddDivExt t - logOneAddDivExt (t + 1)) := by
    have hint_s : IntervalIntegrable (fun t : ℝ ↦ log (1 + (t + 1)) / (t + 1)) volume 0 1 := by
      have h := hint12.comp_add_right (1 : ℝ)
      norm_num at h
      exact h
    rw [← intervalIntegral.integral_sub hint01 hint_s]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht hmem
    have ht0 : t ≠ 0 := by simpa using ht
    rw [uIoc_of_le zero_le_one] at hmem
    have ht1 : t + 1 ≠ 0 := by linarith [hmem.1]
    simp [logOneAddDivExt, ht0, ht1]
  have hcont : ContinuousOn (fun t : ℝ ↦ logOneAddDivExt t - logOneAddDivExt (t + 1))
      (Icc 0 1) := by
    have h1 : ContinuousOn logOneAddDivExt (Icc (0 : ℝ) 1) :=
      continuousOn_logOneAddDivExt.mono fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1])
    have h2 : ContinuousOn (fun t : ℝ ↦ logOneAddDivExt (t + 1)) (Icc (0 : ℝ) 1) :=
      continuousOn_logOneAddDivExt.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1])
    exact h1.sub h2
  have hdiff_pos : 0 < ∫ t in (0 : ℝ)..1, (logOneAddDivExt t - logOneAddDivExt (t + 1)) := by
    refine intervalIntegral.integral_pos zero_lt_one hcont ?_ ⟨1 / 2, by norm_num, ?_⟩
    · intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
      simp only [logOneAddDivExt, ht0, ht1, ite_false, sub_nonneg]
      exact (strictAntiOn_log_one_add_div ht.1 (by linarith [ht.1] : (0 : ℝ) < t + 1)
        (by linarith)).le
    · simp only [logOneAddDivExt, show (1 / 2 : ℝ) ≠ 0 by norm_num,
        show (1 / 2 : ℝ) + 1 ≠ 0 by norm_num, ite_false, sub_pos]
      exact strictAntiOn_log_one_add_div (by norm_num) (by norm_num) (by norm_num)
  linarith [hdiff_eq, hdiff_pos]

/-- Non-equality witness:
$\frac{1}{2} \int_0^2 \frac{\log(1 + s)}{s}\,ds \neq \frac{\pi^2}{12}$. -/
theorem half_integral_log_one_add_div_zero_two_ne :
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..2, log (1 + s) / s ≠ π ^ 2 / 12 :=
  half_integral_log_one_add_div_zero_two_lt.ne

end Real
