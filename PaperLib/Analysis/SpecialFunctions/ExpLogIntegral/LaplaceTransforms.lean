module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stieltjes–Laplace and Logarithmic–Laplace Integral Representations

This module establishes classical Laplace and Stieltjes–Laplace integral identities connecting the
exponential integral `Real.expIntegralE1` ($E_1$), the Cauchy principal-value exponential integral
`Real.cauchyExpIntegral` ($\mathrm{Ei}$), and the upper incomplete Gamma function
`Real.upperIncompleteGamma` ($\Gamma(s, x)$):

- **Upper incomplete Gamma at nonpositive integer orders $0$ and $-1$**:
  $\Gamma(0, x) = E_1(x)$ and $\Gamma(-1, x) = e^{-x}/x - E_1(x)$ for $x > 0$.
- **Laplace transform of $(x + \beta)^{-1}$** (Gradshteyn & Ryzhik, *Table of Integrals, Series,
  and Products*, 3.352.4): for $\mu > 0$ and $\beta > 0$,
  \[
    \int_0^\infty \frac{e^{-\mu x}}{x + \beta}\,dx
      = e^{\beta \mu} E_1(\beta \mu)
      = -e^{\beta \mu}\,\mathrm{Ei}(-\beta \mu).
  \]
- **Laplace transform of $x^{\nu - 1} / (x + \beta)$** (Gradshteyn & Ryzhik 3.383.10): for
  $\nu > 0$, $\mu > 0$, and $\beta > 0$,
  \[
    \int_0^\infty \frac{x^{\nu - 1} e^{-\mu x}}{x + \beta}\,dx
      = \beta^{\nu - 1} e^{\beta \mu} \Gamma(\nu)\,\Gamma(1 - \nu, \beta \mu),
  \]
  together with the linear specialization $\nu = 2$:
  \[
    \int_0^\infty \frac{x e^{-\mu x}}{x + \beta}\,dx
      = \beta e^{\beta \mu}\,\Gamma(-1, \beta \mu).
  \]
- **Laplace transform of $\log(a + b x)$** (Gradshteyn & Ryzhik 4.337.2): integrability on
  $(0, \infty)$ for $a > 0$, $b \ge 0$, $\mu > 0$, and for $a > 0$, $b > 0$, $\mu > 0$,
  \[
    \int_0^\infty \log(a + b x)\,e^{-\mu x}\,dx
      = \frac{\log a + e^{a \mu / b} E_1(a \mu / b)}{\mu}
      = \frac{\log a - e^{a \mu / b}\,\mathrm{Ei}(-a \mu / b)}{\mu}.
  \]

## Main declarations

- `Real.upperIncompleteGamma_zero_eq_expIntegralE1`, `Real.upperIncompleteGamma_neg_one`:
  identifications of $\Gamma(0, x)$ and $\Gamma(-1, x)$ with $E_1(x)$.
- `Real.integrableOn_exp_neg_mul_div_add_Ioi`, `Real.integral_Ioi_exp_neg_mul_div_add`,
  `Real.integral_Ioi_exp_neg_mul_div_add_eq_cauchyExpIntegral`: Laplace transform of
  $(x + \beta)^{-1}$ in terms of $E_1$ and $\mathrm{Ei}$.
- `Real.integrableOn_rpow_mul_exp_neg_mul_div_add_Ioi`,
  `Real.integral_Ioi_rpow_mul_exp_neg_mul_div_add`,
  `Real.integral_Ioi_mul_exp_neg_mul_div_add`: weighted Stieltjes–Laplace transform of
  $x^{\nu - 1} / (x + \beta)$ and its $\nu = 2$ specialization.
- `Real.integrableOn_log_add_mul_exp_neg_mul_Ioi`,
  `Real.integral_Ioi_log_add_mul_exp_neg_mul`,
  `Real.integral_Ioi_log_add_mul_exp_neg_mul_eq_cauchyExpIntegral`: Laplace transform of
  $\log(a + b x)$ in terms of $E_1$ and $\mathrm{Ei}$.

## References

* Wilson de Souza Junior, Taufik Abrao, *RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance
  in Nakagami-m Channels*, arXiv:2204.01900 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open Filter MeasureTheory Set
open scoped Topology

/-! ### Upper incomplete Gamma at orders `0` and `-1` -/

section UpperIncompleteGammaOrders

/-- At shape parameter $s = 0$ and argument $x > 0$, the upper incomplete Gamma function
$\Gamma(0, x)$ coincides with the exponential integral $E_1(x) = \int_x^\infty e^{-t}/t\,dt$. -/
theorem upperIncompleteGamma_zero_eq_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma 0 x = expIntegralE1 x := by
  rw [upperIncompleteGamma_eq_integral hx.le, expIntegralE1_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [zero_sub, rpow_neg_one, inv_mul_eq_div]

/-- Closed form of the upper incomplete Gamma function at shape parameter $s = -1$ for $x > 0$:
$\Gamma(-1, x) = e^{-x}/x - E_1(x)$. -/
theorem upperIncompleteGamma_neg_one {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (-1) x = exp (-x) / x - expIntegralE1 x := by
  have hrec := upperIncompleteGamma_add_one_of_pos_right (-1) hx
  rw [neg_add_cancel, upperIncompleteGamma_zero_eq_expIntegralE1 hx, rpow_neg_one,
    inv_mul_eq_div] at hrec
  linarith

end UpperIncompleteGammaOrders

/-! ### Translation helpers on `(0, ∞)` -/

section ShiftHelpers

private lemma indicator_Ioi_zero_comp_add_right (g : ℝ → ℝ) (β : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ g (x + β)) =
      fun x : ℝ ↦ (Ioi β).indicator g (x + β) := by
  ext x
  by_cases hx : (0 : ℝ) < x
  · have hxβ : β < x + β := by linarith
    rw [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Ioi.mpr hxβ)]
  · have hxβ : ¬ β < x + β := by linarith
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show x + β ∉ Ioi β from hxβ)]

private lemma integrableOn_Ioi_zero_comp_add_right_iff (g : ℝ → ℝ) (β : ℝ) :
    IntegrableOn (fun x : ℝ ↦ g (x + β)) (Ioi 0) ↔ IntegrableOn g (Ioi β) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_right]
  exact (measurePreserving_add_right volume β).integrable_comp_emb
    (MeasurableEquiv.addRight β).measurableEmbedding
    (g := (Ioi β).indicator g)

private lemma integral_Ioi_zero_comp_add_right (g : ℝ → ℝ) (β : ℝ) :
    ∫ x in Ioi (0 : ℝ), g (x + β) = ∫ u in Ioi β, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_right]
  exact integral_add_right_eq_self ((Ioi β).indicator g) β

end ShiftHelpers

/-! ### Laplace transform of `(x + β)⁻¹` -/

section InvAddLaplace

private lemma exp_neg_mul_div_add_eq {μ β x : ℝ} (hμ : μ ≠ 0) (hxβ : x + β ≠ 0) :
    exp (-(μ * x)) / (x + β) =
      (exp (β * μ) * μ) * (exp (-(μ * (x + β))) / (μ * (x + β))) := by
  have hexp : exp (β * μ) * exp (-(μ * (x + β))) = exp (-(μ * x)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← hexp]
  field_simp [hμ, hxβ]

/-- For $\mu > 0$ and $\beta > 0$, the Stieltjes–Laplace integrand
$x \mapsto e^{-\mu x}/(x + \beta)$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_div_add_Ioi {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ exp (-(μ * x)) / (x + β)) (Ioi 0) := by
  have hmul : IntegrableOn (fun u : ℝ ↦ exp (-(μ * u)) / (μ * u)) (Ioi β) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ exp (-t) / t) β hμ).mpr
      (integrableOn_exp_neg_div_Ioi (mul_pos hμ hβ))
  have hshift : IntegrableOn (fun x : ℝ ↦ exp (-(μ * (x + β))) / (μ * (x + β))) (Ioi 0) :=
    (integrableOn_Ioi_zero_comp_add_right_iff
      (fun u : ℝ ↦ exp (-(μ * u)) / (μ * u)) β).mpr hmul
  exact IntegrableOn.congr_fun (hshift.const_mul (exp (β * μ) * μ))
    (fun x (hx : 0 < x) ↦ (exp_neg_mul_div_add_eq hμ.ne' (add_pos hx hβ).ne').symm)
    measurableSet_Ioi

/-- Laplace transform of $(x + \beta)^{-1}$ in terms of $E_1$ (Gradshteyn & Ryzhik 3.352.4):
for $\mu > 0$ and $\beta > 0$,
$\int_0^\infty \frac{e^{-\mu x}}{x + \beta}\,dx = e^{\beta \mu} E_1(\beta \mu)$. -/
theorem integral_Ioi_exp_neg_mul_div_add {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), exp (-(μ * x)) / (x + β) = exp (β * μ) * expIntegralE1 (β * μ) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), exp (-(μ * x)) / (x + β) =
      ∫ x in Ioi (0 : ℝ), (exp (β * μ) * μ) * (exp (-(μ * (x + β))) / (μ * (x + β))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
      exp_neg_mul_div_add_eq hμ.ne' (add_pos hx hβ).ne'
  rw [hcongr, integral_const_mul,
    integral_Ioi_zero_comp_add_right (fun u : ℝ ↦ exp (-(μ * u)) / (μ * u)) β,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ exp (-t) / t) β hμ,
    smul_eq_mul, mul_comm μ β, ← expIntegralE1_apply]
  field_simp [hμ.ne']

/-- Laplace transform of $(x + \beta)^{-1}$ in terms of the Cauchy principal-value exponential
integral $\mathrm{Ei}$ (Gradshteyn & Ryzhik 3.352.4): for $\mu > 0$ and $\beta > 0$,
$\int_0^\infty \frac{e^{-\mu x}}{x + \beta}\,dx = -e^{\beta \mu}\,\mathrm{Ei}(-\beta \mu)$. -/
theorem integral_Ioi_exp_neg_mul_div_add_eq_cauchyExpIntegral {μ β : ℝ} (hμ : 0 < μ)
    (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), exp (-(μ * x)) / (x + β) =
      -exp (β * μ) * cauchyExpIntegral (-(β * μ)) := by
  rw [integral_Ioi_exp_neg_mul_div_add hμ hβ,
    cauchyExpIntegral_neg_eq_neg_expIntegralE1 (mul_pos hβ hμ)]
  ring

end InvAddLaplace

/-! ### Laplace transform of `x ^ (ν - 1) / (x + β)` -/

section RpowDivAddLaplace

/-- For $\nu > 0$, $\mu > 0$, and $\beta > 0$, the weighted Stieltjes–Laplace integrand
$x \mapsto x^{\nu - 1} e^{-\mu x} / (x + \beta)$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_mul_exp_neg_mul_div_add_Ioi {ν μ β : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x ^ (ν - 1) * exp (-(μ * x)) / (x + β)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (ν - 1) * exp (-(μ * x)) / β) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hν hμ le_rfl).div_const β
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (ν - 1) * exp (-(μ * x)) / (x + β)) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hx_ne : x ≠ 0 := hx.ne'
    have hxβ_ne : x + β ≠ 0 := (add_pos hx hβ).ne'
    exact (((continuousAt_rpow_const x (ν - 1) (Or.inl hx_ne)).mul
      (by fun_prop)).div (by fun_prop) hxβ_ne).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hnum : 0 ≤ x ^ (ν - 1) * exp (-(μ * x)) :=
    mul_nonneg (rpow_nonneg hx.le _) (exp_nonneg _)
  rw [Real.norm_of_nonneg (div_nonneg hnum (add_pos hx hβ).le)]
  exact div_le_div_of_nonneg_left hnum hβ (by linarith)

private lemma rpow_div_add_kernel_eq {ν μ β x s : ℝ} :
    x ^ (ν - 1) * exp (-((μ + s) * x)) * exp (-(β * s)) =
      (x ^ (ν - 1) * exp (-(μ * x))) * exp (-((x + β) * s)) := by
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  congr 2
  ring

private lemma integral_Ioi_exp_neg_mul_eq_inv {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), exp (-(c * s)) = c⁻¹ := by
  have h := integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hc
  simpa [Gamma_one, rpow_neg_one] using h

/-- Weighted Stieltjes–Laplace transform (Gradshteyn & Ryzhik 3.383.10): for $\nu > 0$,
$\mu > 0$, and $\beta > 0$,
$\int_0^\infty \frac{x^{\nu - 1} e^{-\mu x}}{x + \beta}\,dx =
\beta^{\nu - 1} e^{\beta \mu} \Gamma(\nu)\,\Gamma(1 - \nu, \beta \mu)$. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_div_add {ν μ β : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * exp (-(μ * x)) / (x + β) =
      β ^ (ν - 1) * exp (β * μ) * Gamma ν * upperIncompleteGamma (1 - ν) (β * μ) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x s ↦ x ^ (ν - 1) * exp (-((μ + s) * x)) * exp (-(β * s))
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (ν - 1) :=
      measurable_fst.pow measurable_const
    have hm2 : Measurable fun p : ℝ × ℝ ↦ exp (-((μ + p.2) * p.1)) := by fun_prop
    have hm3 : Measurable fun p : ℝ × ℝ ↦ exp (-(β * p.2)) := by fun_prop
    exact (hm1.mul hm2).mul hm3
  have hF_inner_s : ∀ x : ℝ, 0 < x →
      Integrable (fun s : ℝ ↦ F x s) μ₀ ∧
        ∫ s, F x s ∂μ₀ = x ^ (ν - 1) * exp (-(μ * x)) / (x + β) := by
    intro x hx
    have hxβ : 0 < x + β := add_pos hx hβ
    have heq : (fun s : ℝ ↦ F x s) =
        fun s : ℝ ↦ (x ^ (ν - 1) * exp (-(μ * x))) * exp (-((x + β) * s)) :=
      funext fun s ↦ rpow_div_add_kernel_eq
    rw [heq]
    have hexp_int : IntegrableOn (fun s : ℝ ↦ exp (-((x + β) * s))) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hxβ le_rfl
    refine ⟨hexp_int.const_mul _, ?_⟩
    rw [integral_const_mul, integral_Ioi_exp_neg_mul_eq_inv hxβ, div_eq_mul_inv]
  have hF_prod_int : Integrable (Function.uncurry F) (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hF_inner_s x hx).1
    · refine (integrableOn_rpow_mul_exp_neg_mul_div_add_Ioi hν hμ hβ).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hnorm : ∫ s, ‖F x s‖ ∂μ₀ = ∫ s, F x s ∂μ₀ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        exact Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_nonneg _)) (exp_nonneg _))
      simp only [Function.uncurry_apply_pair]
      rw [hnorm, (hF_inner_s x hx).2]
  have hswap := integral_integral_swap hF_prod_int
  have hlhs : ∫ x, (∫ s, F x s ∂μ₀) ∂μ₀ =
      ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * exp (-(μ * x)) / (x + β) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hF_inner_s x hx).2
  have hrhs_inner : ∀ s ∈ Ioi (0 : ℝ),
      ∫ x, F x s ∂μ₀ =
        (Gamma ν * exp (β * μ)) * ((s + μ) ^ ((1 - ν) - 1) * exp (-(β * (s + μ)))) := by
    intro s (hs : 0 < s)
    have hμs : 0 < μ + s := add_pos hμ hs
    have hcongr : ∫ x, F x s ∂μ₀ =
        ∫ x in Ioi (0 : ℝ), exp (-(β * s)) * (x ^ (ν - 1) * exp (-((μ + s) * x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [F]; ring
    rw [hcongr, integral_const_mul, integral_Ioi_zero_rpow_mul_exp_neg_mul hν hμs]
    have hexp : exp (-(β * s)) = exp (β * μ) * exp (-(β * (s + μ))) := by
      rw [← exp_add]; congr 1; ring
    have hrpow : (μ + s) ^ (-ν) = (s + μ) ^ ((1 - ν) - 1) := by
      rw [add_comm μ s]; congr 1; ring
    rw [hexp, hrpow]
    ring
  rw [hlhs, setIntegral_congr_fun measurableSet_Ioi hrhs_inner, integral_const_mul,
    integral_Ioi_zero_comp_add_right
      (fun u : ℝ ↦ u ^ ((1 - ν) - 1) * exp (-(β * u))) μ,
    integral_Ioi_rpow_mul_exp_neg_mul (1 - ν) hβ hμ.le,
    show -(1 - ν) = ν - 1 by ring] at hswap
  linarith

/-- Linear specialization ($\nu = 2$) of the weighted Stieltjes–Laplace transform: for $\mu > 0$
and $\beta > 0$,
$\int_0^\infty \frac{x e^{-\mu x}}{x + \beta}\,dx = \beta e^{\beta \mu}\,\Gamma(-1, \beta \mu)$. -/
theorem integral_Ioi_mul_exp_neg_mul_div_add {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x * exp (-(μ * x)) / (x + β) =
      β * exp (β * μ) * upperIncompleteGamma (-1) (β * μ) := by
  have h := integral_Ioi_rpow_mul_exp_neg_mul_div_add zero_lt_two hμ hβ
  have h1 : ((2 : ℝ) - 1) = 1 := by norm_num
  have h2 : (1 : ℝ) - 2 = -1 := by norm_num
  rw [h1, h2, Gamma_two, rpow_one] at h
  simpa [rpow_one] using h

end RpowDivAddLaplace

/-! ### Laplace transform of `log (a + b * x)` -/

section LogAddLaplace

private lemma abs_log_add_mul_le {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    |log (a + b * x)| ≤ |log a| + b / a * x := by
  let u : ℝ := b / a * x
  have hu : 0 ≤ u := mul_nonneg (div_nonneg hb ha.le) hx
  have hfac : a + b * x = a * (1 + u) := by
    dsimp [u]
    field_simp [ha.ne']
  have h1u_pos : 0 < 1 + u := by linarith
  have hlog_nonneg : 0 ≤ log (1 + u) := log_nonneg (by linarith)
  have hlog_le : log (1 + u) ≤ u := by
    linarith [log_le_sub_one_of_pos h1u_pos]
  rw [hfac, log_mul ha.ne' h1u_pos.ne']
  calc |log a + log (1 + u)|
    _ ≤ |log a| + |log (1 + u)| := abs_add_le _ _
    _ = |log a| + log (1 + u) := by rw [abs_of_nonneg hlog_nonneg]
    _ ≤ |log a| + u := add_le_add_right hlog_le _

/-- For $a > 0$, $b \ge 0$, and $\mu > 0$, the logarithmic–Laplace integrand
$x \mapsto \log(a + b x)\,e^{-\mu x}$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_log_add_mul_exp_neg_mul_Ioi {a b μ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ ↦ log (a + b * x) * exp (-(μ * x))) (Ioi 0) := by
  have hint0 : IntegrableOn (fun x : ℝ ↦ exp (-(μ * x))) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hμ le_rfl
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * exp (-(μ * x))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_two hμ le_rfl
    have h2 : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [h2] at h
    simpa [rpow_one] using h
  have hdom : IntegrableOn
      (fun x : ℝ ↦ |log a| * exp (-(μ * x)) + b / a * (x * exp (-(μ * x)))) (Ioi 0) :=
    (hint0.const_mul |log a|).add (hint1.const_mul (b / a))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc |log (a + b * x)| * exp (-(μ * x))
    _ ≤ (|log a| + b / a * x) * exp (-(μ * x)) :=
      mul_le_mul_of_nonneg_right (abs_log_add_mul_le ha hb hx.le) (exp_nonneg _)
    _ = |log a| * exp (-(μ * x)) + b / a * (x * exp (-(μ * x))) := by ring

private lemma tendsto_log_add_mul_exp_neg_mul_atTop {a b μ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hμ : 0 < μ) :
    Tendsto (fun x : ℝ ↦ -(log (a + b * x) * exp (-(μ * x))) / μ) atTop (𝓝 0) := by
  have ht0 : Tendsto (fun x : ℝ ↦ exp (-(μ * x))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 μ hμ
  have ht1 : Tendsto (fun x : ℝ ↦ x * exp (-(μ * x))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 μ hμ
  have hmaj : Tendsto
      (fun x : ℝ ↦ (|log a| * exp (-(μ * x)) + b / a * (x * exp (-(μ * x)))) / μ)
      atTop (𝓝 0) := by
    simpa using ((ht0.const_mul |log a|).add (ht1.const_mul (b / a))).div_const μ
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hμ]
  refine div_le_div_of_nonneg_right ?_ hμ.le
  calc |log (a + b * x)| * exp (-(μ * x))
    _ ≤ (|log a| + b / a * x) * exp (-(μ * x)) :=
      mul_le_mul_of_nonneg_right (abs_log_add_mul_le ha hb hx) (exp_nonneg _)
    _ = |log a| * exp (-(μ * x)) + b / a * (x * exp (-(μ * x))) := by ring

/-- Laplace transform of $\log(a + b x)$ in terms of $E_1$ (Gradshteyn & Ryzhik 4.337.2):
for $a > 0$, $b > 0$, and $\mu > 0$,
$\int_0^\infty \log(a + b x)\,e^{-\mu x}\,dx =
\frac{\log a + e^{a \mu / b} E_1(a \mu / b)}{\mu}$. -/
theorem integral_Ioi_log_add_mul_exp_neg_mul {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∫ x in Ioi (0 : ℝ), log (a + b * x) * exp (-(μ * x)) =
      (log a + exp (a * μ / b) * expIntegralE1 (a * μ / b)) / μ := by
  let F : ℝ → ℝ := fun u ↦ -(log (a + b * u) * exp (-(μ * u))) / μ
  let g : ℝ → ℝ := fun x ↦
    log (a + b * x) * exp (-(μ * x)) - μ⁻¹ * (exp (-(μ * x)) / (x + a / b))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (g x) x := by
    intro x (hx : 0 ≤ x)
    have habx : 0 < a + b * x := add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hx)
    have hxab : 0 < x + a / b := add_pos_of_nonneg_of_pos hx (div_pos ha hb)
    have hd_lin : HasDerivAt (fun u : ℝ ↦ a + b * u) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have hd_log : HasDerivAt (fun u : ℝ ↦ log (a + b * u)) (b / (a + b * x)) x :=
      hd_lin.log habx.ne'
    have hd_exp : HasDerivAt (fun u : ℝ ↦ exp (-(μ * u))) (-μ * exp (-(μ * x))) x :=
      ((((hasDerivAt_id x).const_mul μ).neg).exp).congr_deriv (by dsimp; ring)
    refine (((hd_log.mul hd_exp).neg).div_const μ).congr_deriv ?_
    dsimp [g]
    field_simp [hμ.ne', hb.ne', habx.ne', hxab.ne']
    ring
  have hint_log : IntegrableOn (fun x : ℝ ↦ log (a + b * x) * exp (-(μ * x))) (Ioi 0) :=
    integrableOn_log_add_mul_exp_neg_mul_Ioi ha hb.le hμ
  have hint_div : IntegrableOn (fun x : ℝ ↦ exp (-(μ * x)) / (x + a / b)) (Ioi 0) :=
    integrableOn_exp_neg_mul_div_add_Ioi hμ (div_pos ha hb)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_log.sub (hint_div.const_mul μ⁻¹))
    (tendsto_log_add_mul_exp_neg_mul_atTop ha hb.le hμ)
  have hF0 : (0 : ℝ) - F 0 = log a / μ := by
    dsimp [F]
    simp [neg_div]
  rw [integral_sub hint_log (hint_div.const_mul μ⁻¹), integral_const_mul,
    integral_Ioi_exp_neg_mul_div_add hμ (div_pos ha hb), div_mul_eq_mul_div, hF0] at hftc
  have hsol : ∫ x in Ioi (0 : ℝ), log (a + b * x) * exp (-(μ * x)) =
      log a / μ + μ⁻¹ * (exp (a * μ / b) * expIntegralE1 (a * μ / b)) := by
    linarith
  rw [hsol]
  field_simp [hμ.ne']

/-- Laplace transform of $\log(a + b x)$ in terms of the Cauchy principal-value exponential
integral $\mathrm{Ei}$ (Gradshteyn & Ryzhik 4.337.2): for $a > 0$, $b > 0$, and $\mu > 0$,
$\int_0^\infty \log(a + b x)\,e^{-\mu x}\,dx =
\frac{\log a - e^{a \mu / b}\,\mathrm{Ei}(-a \mu / b)}{\mu}$. -/
theorem integral_Ioi_log_add_mul_exp_neg_mul_eq_cauchyExpIntegral {a b μ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hμ : 0 < μ) :
    ∫ x in Ioi (0 : ℝ), log (a + b * x) * exp (-(μ * x)) =
      (log a - exp (a * μ / b) * cauchyExpIntegral (-(a * μ / b))) / μ := by
  rw [integral_Ioi_log_add_mul_exp_neg_mul ha hb hμ,
    cauchyExpIntegral_neg_eq_neg_expIntegralE1 (div_pos (mul_pos ha hμ) hb)]
  ring

end LogAddLaplace

end Real
