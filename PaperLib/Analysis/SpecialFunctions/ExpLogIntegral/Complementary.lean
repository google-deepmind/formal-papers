module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# The Complementary Exponential Integral $\mathrm{Ein}$ and the Euler–Gompertz Constant

This module develops the real analytic theory of the entire complementary exponential integral
$\mathrm{Ein}(x) = \int_0^x \frac{1 - e^{-t}}{t}\,dt = -S(-x)$ and the Euler–Gompertz
constant $\delta = e\,E_1(1) = \int_0^{\infty} \frac{e^{-t}}{1 + t}\,dt$:

- **Definition, series, and calculus of $\mathrm{Ein}$**: `Real.complementaryExpIntegral`,
  vanishing at the origin $\mathrm{Ein}(0) = 0$, alternating factorial power series
  $\mathrm{Ein}(x) = \sum_{n=0}^{\infty} \frac{(-1)^n x^{n+1}}{(n + 1)(n + 1)!}$, entire
  differentiability on $\mathbb{R}$ with $\mathrm{Ein}'(x) = \frac{1 - e^{-x}}{x}$ ($x \ne 0$)
  and $\mathrm{Ein}'(0) = 1$, integral representation
  $\mathrm{Ein}(x) = \int_0^x \frac{1 - e^{-t}}{t}\,dt$ for all $x \in \mathbb{R}$, and strict
  monotonicity on $\mathbb{R}$.
- **DLMF 6.2.7 bridges**: relations connecting $\mathrm{Ein}$ to `Real.expIntegralE1` and
  `Real.cauchyExpIntegral`, namely $E_1(x) = -\gamma - \log x + \mathrm{Ein}(x)$ for $x > 0$,
  $\mathrm{Ei}(x) = -\mathrm{Ein}(-x) + \log|x| + \gamma$ for $x \ne 0$, and
  $\mathrm{Ei}(-x) = -\mathrm{Ein}(x) + \log x + \gamma$ for $x > 0$.
- **The Euler–Gompertz constant $\delta$**: `Real.eulerGompertzConstant`, positivity and upper
  bound $0 < \delta < 1$, relations $\delta = -e\,\mathrm{Ei}(-1)$ and
  $\delta = e(\mathrm{Ein}(1) - \gamma)$, and the improper integral representation
  $\delta = \int_0^{\infty} \frac{e^{-t}}{1 + t}\,dt$.

## Main declarations

- `Real.complementaryExpIntegral`, `Real.complementaryExpIntegral_zero`,
  `Real.summable_complementaryExpIntegral_term`, `Real.complementaryExpIntegral_eq_tsum`,
  `Real.differentiable_complementaryExpIntegral`, `Real.hasDerivAt_complementaryExpIntegral`,
  `Real.hasDerivAt_complementaryExpIntegral_zero`, `Real.complementaryExpIntegral_eq_integral`,
  `Real.strictMono_complementaryExpIntegral`, `Real.complementaryExpIntegral_pos_iff`:
  entire complementary exponential integral $\mathrm{Ein}$ and its basic calculus.
- `Real.expIntegralE1_eq_neg_eulerMascheroni_sub_log_add_complementaryExpIntegral`,
  `Real.cauchyExpIntegral_eq_neg_complementaryExpIntegral_add_log_add_eulerMascheroni`,
  `Real.cauchyExpIntegral_neg_eq_neg_complementaryExpIntegral_add`: DLMF 6.2.7 bridges to $E_1$
  and $\mathrm{Ei}$.
- `Real.eulerGompertzConstant`, `Real.eulerGompertzConstant_pos`,
  `Real.eulerGompertzConstant_lt_one`,
  `Real.eulerGompertzConstant_eq_neg_exp_mul_cauchyExpIntegral`,
  `Real.eulerGompertzConstant_eq_exp_mul_complementaryExpIntegral`,
  `Real.eulerGompertzConstant_eq_integral`: the Euler–Gompertz constant $\delta$, bounds, and
  representations.

## References

* Vincent Nguyen, *On Some Series Involving Harmonic and Skew-Harmonic Numbers*,
  arXiv:2304.11614 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

section ComplementaryExpIntegral

open Filter MeasureTheory Set
open scoped Topology

/-- The complementary exponential integral $\mathrm{Ein}(x) = -S(-x) =
\sum_{n=0}^{\infty} \frac{(-1)^n x^{n+1}}{(n + 1)(n + 1)!}$, equal to
$\int_0^x \frac{1 - e^{-t}}{t}\,dt$ for all $x \in \mathbb{R}$. -/
noncomputable def complementaryExpIntegral (x : ℝ) : ℝ :=
  -expIntegralSeries (-x)

/-- Definitional unfolding lemma for `Real.complementaryExpIntegral`. -/
lemma complementaryExpIntegral_def :
    complementaryExpIntegral = fun x : ℝ ↦ -expIntegralSeries (-x) := rfl

/-- Pointwise evaluation of `Real.complementaryExpIntegral` in terms of `Real.expIntegralSeries`. -/
lemma complementaryExpIntegral_apply (x : ℝ) :
    complementaryExpIntegral x = -expIntegralSeries (-x) := rfl

/-- Vanishing of `Real.complementaryExpIntegral` at the origin: $\mathrm{Ein}(0) = 0$. -/
@[simp, grind =]
theorem complementaryExpIntegral_zero : complementaryExpIntegral 0 = 0 := by
  rw [complementaryExpIntegral_apply, neg_zero, expIntegralSeries_zero, neg_zero]

private lemma neg_pow_succ_eq (x : ℝ) (n : ℕ) :
    (-x) ^ (n + 1) = -((-1 : ℝ) ^ n * x ^ (n + 1)) := by
  rw [neg_pow, pow_succ]
  ring

/-- Unconditional summability of the alternating power series defining
`Real.complementaryExpIntegral` for every $x \in \mathbb{R}$. -/
theorem summable_complementaryExpIntegral_term (x : ℝ) :
    Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
  have hterm :
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) =
        fun n : ℕ ↦ -((-x) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
    ext n
    rw [neg_pow_succ_eq]
    ring
  rw [hterm]
  exact (summable_expIntegralSeries_term (-x)).neg

/-- Alternating factorial power series expansion of `Real.complementaryExpIntegral` for every
$x \in \mathbb{R}$:
$\mathrm{Ein}(x) = \sum_{n=0}^{\infty} \frac{(-1)^n x^{n+1}}{(n + 1)(n + 1)!}$. -/
theorem complementaryExpIntegral_eq_tsum (x : ℝ) :
    complementaryExpIntegral x =
      ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  rw [complementaryExpIntegral_apply, expIntegralSeries_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow_succ_eq]
  ring

/-- The complementary exponential integral `Real.complementaryExpIntegral` is differentiable on
all of $\mathbb{R}$. -/
theorem differentiable_complementaryExpIntegral : Differentiable ℝ complementaryExpIntegral := by
  rw [complementaryExpIntegral_def]
  exact (differentiable_expIntegralSeries.comp differentiable_neg).neg

/-- Derivative of `Real.complementaryExpIntegral` at every $x \ne 0$:
$\mathrm{Ein}'(x) = \frac{1 - e^{-x}}{x}$. -/
theorem hasDerivAt_complementaryExpIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt complementaryExpIntegral ((1 - Real.exp (-x)) / x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ -expIntegralSeries (-t))
      (-(deriv expIntegralSeries (-x) * (-1))) x :=
    ((differentiable_expIntegralSeries (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
  rw [← complementaryExpIntegral_def] at hc
  refine hc.congr_deriv ?_
  have hd : (-x) * deriv expIntegralSeries (-x) = Real.exp (-x) - 1 :=
    mul_deriv_expIntegralSeries (-x)
  have hdx : deriv expIntegralSeries (-x) = (Real.exp (-x) - 1) / (-x) :=
    eq_div_of_mul_eq (neg_ne_zero.mpr hx) ((mul_comm (deriv expIntegralSeries (-x)) (-x)).trans hd)
  rw [hdx]
  field_simp [hx]
  ring

/-- Derivative of `Real.complementaryExpIntegral` at the origin $x = 0$: $\mathrm{Ein}'(0) = 1$. -/
theorem hasDerivAt_complementaryExpIntegral_zero :
    HasDerivAt complementaryExpIntegral 1 0 := by
  have h0 : HasDerivAt expIntegralSeries 1 (-0) := by
    rw [neg_zero]
    refine (hasDerivAt_expIntegralSeries_tsum 0).congr_deriv ?_
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have hc : HasDerivAt (fun t : ℝ ↦ -expIntegralSeries (-t)) (-(1 * (-1))) 0 :=
    (h0.comp 0 (hasDerivAt_neg (0 : ℝ))).neg
  rw [← complementaryExpIntegral_def] at hc
  exact hc.congr_deriv (by norm_num)

private lemma one_sub_exp_neg_div_nonneg (t : ℝ) : 0 ≤ (1 - Real.exp (-t)) / t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hexp : 1 < Real.exp (-t) := Real.one_lt_exp_iff.mpr (neg_pos.mpr ht)
    exact div_nonneg_of_nonpos (by linarith) ht.le
  · simp
  · have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact div_nonneg (by linarith) ht.le

private lemma one_sub_exp_neg_div_le_exp_max (t : ℝ) :
    (1 - Real.exp (-t)) / t ≤ Real.exp (max 0 (-t)) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hadd : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hmul : (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hadd hexp_pos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hbound : Real.exp (-t) - 1 ≤ (-t) * Real.exp (-t) := by linarith
    have hdiv : (Real.exp (-t) - 1) / (-t) ≤ Real.exp (-t) :=
      (div_le_iff₀ (neg_pos.mpr ht)).mpr (by linarith)
    have hmax : max 0 (-t) = -t := max_eq_right (neg_pos.mpr ht).le
    have heq : (1 - Real.exp (-t)) / t = (Real.exp (-t) - 1) / (-t) := by
      field_simp [ht.ne]
      ring
    rw [hmax, heq]
    exact hdiv
  · simp
  · have hadd : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hdiv : (1 - Real.exp (-t)) / t ≤ 1 := (div_le_one ht).mpr (by linarith)
    have hmax : max 0 (-t) = 0 := max_eq_left (neg_nonpos.mpr ht.le)
    rw [hmax, Real.exp_zero]
    exact hdiv

private lemma intervalIntegrable_one_sub_exp_neg_div (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume 0 x := by
  have hle : ∀ t ∈ uIcc (0 : ℝ) x, ‖(1 - Real.exp (-t)) / t‖ ≤ Real.exp |x| := by
    intro t ht
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg t)]
    have hneg_le : -t ≤ |x| := by
      rcases mem_uIcc.mp ht with h | h
      · linarith [abs_nonneg x]
      · linarith [neg_abs_le x]
    exact (one_sub_exp_neg_div_le_exp_max t).trans
      (Real.exp_le_exp.mpr (max_le (abs_nonneg x) hneg_le))
  have hsm : AEStronglyMeasurable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
      (volume.restrict (uIoc 0 x)) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).restrict
  exact intervalIntegrable_const.mono_fun hsm
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle t (uIoc_subset_uIcc ht))

/-- Integral representation of `Real.complementaryExpIntegral` for every $x \in \mathbb{R}$:
$\mathrm{Ein}(x) = \int_0^x \frac{1 - e^{-t}}{t}\,dt$. -/
theorem complementaryExpIntegral_eq_integral (x : ℝ) :
    complementaryExpIntegral x = ∫ t in (0 : ℝ)..x, (1 - Real.exp (-t)) / t := by
  have hint := intervalIntegrable_one_sub_exp_neg_div x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      differentiable_complementaryExpIntegral.continuous.continuousOn
      (fun t ht ↦ hasDerivAt_complementaryExpIntegral ht.2.ne) hint.symm
    rw [intervalIntegral.integral_symm, complementaryExpIntegral_zero, zero_sub] at hftc
    linarith
  · simp
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      differentiable_complementaryExpIntegral.continuous.continuousOn
      (fun t ht ↦ hasDerivAt_complementaryExpIntegral ht.1.ne') hint
    rw [complementaryExpIntegral_zero, sub_zero] at hftc
    exact hftc.symm

/-- Strict monotonicity of `Real.complementaryExpIntegral` on all of $\mathbb{R}$. -/
theorem strictMono_complementaryExpIntegral : StrictMono complementaryExpIntegral := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [(hasDerivAt_complementaryExpIntegral hx.ne).deriv]
    have hexp : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hx)
    exact div_pos_of_neg_of_neg (by linarith) hx
  · rw [hasDerivAt_complementaryExpIntegral_zero.deriv]
    exact zero_lt_one
  · rw [(hasDerivAt_complementaryExpIntegral hx.ne').deriv]
    have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    exact div_pos (by linarith) hx

/-- Sign equivalence for `Real.complementaryExpIntegral`: $\mathrm{Ein}(x) > 0 \iff x > 0$. -/
theorem complementaryExpIntegral_pos_iff {x : ℝ} :
    0 < complementaryExpIntegral x ↔ 0 < x := by
  conv_lhs => rw [← complementaryExpIntegral_zero]
  exact strictMono_complementaryExpIntegral.lt_iff_lt

/-- DLMF 6.2.7 relation between `Real.expIntegralE1` and `Real.complementaryExpIntegral` for
$x > 0$: $E_1(x) = -\gamma - \log x + \mathrm{Ein}(x)$. -/
theorem expIntegralE1_eq_neg_eulerMascheroni_sub_log_add_complementaryExpIntegral
    {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x = -eulerMascheroniConstant - Real.log x + complementaryExpIntegral x := by
  rw [expIntegralE1_eq_series hx, complementaryExpIntegral_apply]
  ring

/-- DLMF 6.2.7 relation between `Real.cauchyExpIntegral` and `Real.complementaryExpIntegral` for
$x \ne 0$: $\mathrm{Ei}(x) = -\mathrm{Ein}(-x) + \log|x| + \gamma$. -/
theorem cauchyExpIntegral_eq_neg_complementaryExpIntegral_add_log_add_eulerMascheroni
    {x : ℝ} (hx : x ≠ 0) :
    cauchyExpIntegral x =
      -complementaryExpIntegral (-x) + Real.log |x| + eulerMascheroniConstant := by
  rw [cauchyExpIntegral_of_ne_zero hx, complementaryExpIntegral_apply, neg_neg, neg_neg]
  ring

/-- Negative-argument DLMF 6.2.7 relation between `Real.cauchyExpIntegral` and
`Real.complementaryExpIntegral` for $x > 0$:
$\mathrm{Ei}(-x) = -\mathrm{Ein}(x) + \log x + \gamma$. -/
theorem cauchyExpIntegral_neg_eq_neg_complementaryExpIntegral_add
    {x : ℝ} (hx : 0 < x) :
    cauchyExpIntegral (-x) =
      -complementaryExpIntegral x + Real.log x + eulerMascheroniConstant := by
  rw [cauchyExpIntegral_eq_neg_complementaryExpIntegral_add_log_add_eulerMascheroni
    (neg_ne_zero.mpr hx.ne'), neg_neg, abs_neg, abs_of_pos hx]

end ComplementaryExpIntegral

section EulerGompertzConstant

open MeasureTheory Set

/-- The **Euler–Gompertz constant** $\delta = e\, E_1(1) = \int_0^{\infty} \frac{e^{-t}}{1 + t}\,dt
\approx 0.596347\dots$. -/
noncomputable def eulerGompertzConstant : ℝ :=
  Real.exp 1 * expIntegralE1 1

/-- Definitional unfolding lemma for `Real.eulerGompertzConstant`. -/
lemma eulerGompertzConstant_def :
    eulerGompertzConstant = Real.exp 1 * expIntegralE1 1 := rfl

/-- Strict positivity of the Euler–Gompertz constant: $\delta > 0$. -/
theorem eulerGompertzConstant_pos : 0 < eulerGompertzConstant :=
  mul_pos (Real.exp_pos 1) (expIntegralE1_pos zero_lt_one)

/-- Strict upper bound on the Euler–Gompertz constant: $\delta < 1$. -/
theorem eulerGompertzConstant_lt_one : eulerGompertzConstant < 1 := by
  have hint_exp12 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioc 1 2) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hexp_int12 : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) = Real.exp (-1) - Real.exp (-2) := by
    have hint_iv : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 1 2 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_exp12
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) 2,
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := fun t _ ↦
      ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
    rw [intervalIntegral.integral_of_le (by norm_num)] at hftc
    linarith
  have he1_split : expIntegralE1 1 =
      (∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) / t) + expIntegralE1 2 := by
    have hint1 := integrableOn_exp_neg_div_Ioi zero_lt_one
    have hint2 := integrableOn_exp_neg_div_Ioi zero_lt_two
    rw [expIntegralE1_apply, expIntegralE1_apply,
      ← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint1.mono_set Ioc_subset_Ioi_self) hint2]
  have h12_le : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) / t ≤ ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) := by
    refine setIntegral_mono_on
      ((integrableOn_exp_neg_div_Ioi zero_lt_one).mono_set Ioc_subset_Ioi_self)
      hint_exp12 measurableSet_Ioc fun t ht ↦ ?_
    exact div_le_self (Real.exp_nonneg _) ht.1.le
  have he2_le := expIntegralE1_le_exp_neg_div zero_lt_two
  have he1_lt : expIntegralE1 1 < Real.exp (-1) := by
    have hexp2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    linarith
  calc eulerGompertzConstant
    _ = Real.exp 1 * expIntegralE1 1 := eulerGompertzConstant_def
    _ < Real.exp 1 * Real.exp (-1) := mul_lt_mul_of_pos_left he1_lt (Real.exp_pos 1)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Relation between the Euler–Gompertz constant and `Real.cauchyExpIntegral`:
$\delta = -e\,\mathrm{Ei}(-1)$. -/
theorem eulerGompertzConstant_eq_neg_exp_mul_cauchyExpIntegral :
    eulerGompertzConstant = -Real.exp 1 * cauchyExpIntegral (-1) := by
  rw [eulerGompertzConstant_def, cauchyExpIntegral_neg_eq_neg_expIntegralE1 zero_lt_one]
  ring

/-- Relation between the Euler–Gompertz constant, `Real.complementaryExpIntegral`, and
`Real.eulerMascheroniConstant`: $\delta = e(\mathrm{Ein}(1) - \gamma)$. -/
theorem eulerGompertzConstant_eq_exp_mul_complementaryExpIntegral :
    eulerGompertzConstant =
      Real.exp 1 * (complementaryExpIntegral 1 - eulerMascheroniConstant) := by
  rw [eulerGompertzConstant_def,
    expIntegralE1_eq_neg_eulerMascheroni_sub_log_add_complementaryExpIntegral zero_lt_one,
    Real.log_one]
  ring

/-- Improper integral representation of the Euler–Gompertz constant:
$\delta = \int_0^{\infty} \frac{e^{-t}}{1 + t}\,dt$. -/
theorem eulerGompertzConstant_eq_integral :
    eulerGompertzConstant = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) / (1 + t) := by
  have hpre : ((fun t : ℝ ↦ 1 + t) ⁻¹' Set.Ioi (1 : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext t
    simp
  have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ))
    (g := fun t : ℝ ↦ 1 + t) (f := fun u : ℝ ↦ Real.exp (-u) / u)
    (s := Set.Ioi (1 : ℝ)) measurableSet_Ioi
    (Measurable.aestronglyMeasurable (by fun_prop))
    (measurable_const.add measurable_id).aemeasurable
  have hvol : Measure.map (fun t : ℝ ↦ 1 + t) (volume : Measure ℝ) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := volume) 1
  rw [hvol, hpre] at hmap
  rw [eulerGompertzConstant_def, expIntegralE1_apply, hmap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

end EulerGompertzConstant

end Real
