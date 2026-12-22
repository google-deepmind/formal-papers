module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Chaudhry–Zubair Extended Incomplete Gamma Function and Shifted Power–Exponential Integrals

This module develops Chaudhry and Zubair's extended incomplete Gamma function
$$\Gamma(\alpha, x, b, \beta) = \int_{\max(x, 0)}^{\infty} t^{\alpha - 1}
  \exp\!\left(-t - b t^{-\beta}\right) \mathrm{d}t$$
on top of `Real.upperIncompleteGamma`, together with its integrability, positivity, monotonicity,
fundamental-theorem-of-calculus derivative, tail limit, scaling change of variables, and shifted
binomial power–exponential integrals.

## Main declarations

* `Real.extendedIncompleteGamma`, `Real.extendedIncompleteGamma_def`,
  `Real.extendedIncompleteGamma_eq_integral`:
  core integral definition of $\Gamma(\alpha, x, b, \beta)$ on $(\max(x, 0), \infty)$ and
  unclamped integral form for $x \ge 0$.
* `Real.integrableOn_extendedIncompleteGamma_integrand`, `Real.extendedIncompleteGamma_zero_reg`,
  `Real.extendedIncompleteGamma_nonneg`, `Real.extendedIncompleteGamma_pos`,
  `Real.extendedIncompleteGamma_le_upperIncompleteGamma`:
  integrability for arbitrary $\alpha, \beta \in \mathbb{R}$ when $x > 0$ and $b \ge 0$, reduction
  to `Real.upperIncompleteGamma` at $b = 0$, positivity, and domination by $\Gamma(\alpha, x)$.
* `Real.extendedIncompleteGamma_le_of_reg_le`, `Real.extendedIncompleteGamma_antitoneOn_reg`,
  `Real.extendedIncompleteGamma_le_of_lower_le`, `Real.extendedIncompleteGamma_antitoneOn_lower`,
  `Real.hasDerivAt_extendedIncompleteGamma`, `Real.deriv_extendedIncompleteGamma`,
  `Real.continuousOn_extendedIncompleteGamma_Ioi`,
  `Real.strictAntiOn_extendedIncompleteGamma_lower`,
  `Real.tendsto_extendedIncompleteGamma_atTop`:
  monotonicity in the regularization parameter $b$ and lower limit $x$, derivative with respect to
  $x$, continuity, strict antitonicity, and tail limit at $+\infty$.
* `Real.integrableOn_rpow_mul_exp_neg_div_sub_div`,
  `Real.integral_Ioi_rpow_mul_exp_neg_div_sub_div`,
  `Real.integrableOn_zpow_mul_exp_neg_div_sub_div`,
  `Real.integral_Ioi_zpow_mul_exp_neg_div_sub_div`:
  the scaling change of variables $z = y / s$ evaluating
  $\int_c^{\infty} y^p \exp(-A / y - y / s)\,\mathrm{d}y
  = s^{p + 1} \Gamma(p + 1, c / s, A / s, 1)$.
* `Real.integrableOn_inv_pow_mul_sub_pow_exp`,
  `Real.integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_integral`,
  `Real.integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_extendedIncompleteGamma`,
  `Real.integral_Ioi_inv_pow_mul_exp_eq_extendedIncompleteGamma`:
  binomial expansion of $(y - c)^{k - 1}$ inside the shifted kernel
  $y^{-n} (y - c)^{k - 1} \exp(-(y - c) / s - A / y)$ and closed-form evaluation in terms of
  `Real.extendedIncompleteGamma`.
* `Real.extendedIncompleteGamma_one_one_zero_one`,
  `Real.extendedIncompleteGamma_one_one_one_one_lt_zero_reg`:
  concrete evaluation and strict regularization-monotonicity witnesses.

## References

* M. A. Chaudhry and S. M. Zubair, *On a Class of Incomplete Gamma Functions with Applications*,
  CRC Press, Boca Raton, FL, 2001, Chapter 6, Equation (6.2).
* Alexandros-Apostolos A. Boulogeorgos, Nestor D. Chatzidiamantis, George K. Karagiannidis,
  *Spectrum Sensing with Multiple Primary Users over Fading Channels*, arXiv:1803.09085 (2018)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Core definition and integrability -/

/-- Chaudhry and Zubair's extended incomplete Gamma function
`Γ(α, x, b, β) = ∫ t in Set.Ioi (max x 0), t ^ (α - 1) * Real.exp (-t - b * t ^ (-β))`.
For `0 < x` and `0 ≤ b`, the integral converges for all real parameters `α, β : ℝ`, and at `b = 0`
it reduces to `Real.upperIncompleteGamma α x`. -/
def extendedIncompleteGamma (α x b β : ℝ) : ℝ :=
  ∫ t in Ioi (max x 0), t ^ (α - 1) * exp (-t - b * t ^ (-β))

/-- Unfolding lemma for `Real.extendedIncompleteGamma`. -/
theorem extendedIncompleteGamma_def (α x b β : ℝ) :
    extendedIncompleteGamma α x b β =
      ∫ t in Ioi (max x 0), t ^ (α - 1) * exp (-t - b * t ^ (-β)) := by
  rfl

/-- For `0 ≤ x`, `extendedIncompleteGamma α x b β` equals the integral over `Set.Ioi x`. -/
theorem extendedIncompleteGamma_eq_integral (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (b β : ℝ) :
    extendedIncompleteGamma α x b β =
      ∫ t in Ioi x, t ^ (α - 1) * exp (-t - b * t ^ (-β)) := by
  rw [extendedIncompleteGamma_def, max_eq_left hx]

private lemma continuousOn_extendedIncompleteGamma_integrand (α b β : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (α - 1) * exp (-t - b * t ^ (-β))) (Ioi 0) := by
  intro t ht
  have h1 : ContinuousAt (fun u : ℝ ↦ u ^ (α - 1)) t :=
    continuousAt_rpow_const t (α - 1) (Or.inl ht.ne')
  have h2 : ContinuousAt (fun u : ℝ ↦ u ^ (-β)) t :=
    continuousAt_rpow_const t (-β) (Or.inl ht.ne')
  have h3 : ContinuousAt (fun u : ℝ ↦ -u - b * u ^ (-β)) t :=
    continuous_neg.continuousAt.sub (continuousAt_const.mul h2)
  exact (h1.mul (continuous_exp.continuousAt.comp h3)).continuousWithinAt

private lemma extendedIncompleteGamma_integrand_nonneg (α b β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t ^ (α - 1) * exp (-t - b * t ^ (-β)) :=
  mul_nonneg (rpow_nonneg ht _) (exp_nonneg _)

private lemma extendedIncompleteGamma_integrand_pos (α b β : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < t ^ (α - 1) * exp (-t - b * t ^ (-β)) :=
  mul_pos (rpow_pos_of_pos ht _) (exp_pos _)

private lemma extendedIncompleteGamma_integrand_le_of_reg_le (α β : ℝ) {b₁ b₂ t : ℝ}
    (hb : b₁ ≤ b₂) (ht : 0 ≤ t) :
    t ^ (α - 1) * exp (-t - b₂ * t ^ (-β)) ≤
      t ^ (α - 1) * exp (-t - b₁ * t ^ (-β)) := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (rpow_nonneg ht _)
  have hpow : 0 ≤ t ^ (-β) := rpow_nonneg ht _
  linarith [mul_le_mul_of_nonneg_right hb hpow]

private lemma extendedIncompleteGamma_integrand_le_upper (α : ℝ) {b : ℝ} (hb : 0 ≤ b) (β : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ (α - 1) * exp (-t - b * t ^ (-β)) ≤ t ^ (α - 1) * exp (-t) := by
  simpa only [zero_mul, sub_zero] using
    extendedIncompleteGamma_integrand_le_of_reg_le α β hb ht

/-- For every `α, β : ℝ`, `0 < x`, and `0 ≤ b`, the integrand
`t ↦ t ^ (α - 1) * Real.exp (-t - b * t ^ (-β))` is integrable on `Set.Ioi x`. -/
theorem integrableOn_extendedIncompleteGamma_integrand (α : ℝ) {x b : ℝ} (hx : 0 < x)
    (hb : 0 ≤ b) (β : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * exp (-t - b * t ^ (-β))) (Ioi x) := by
  refine (integrableOn_rpow_mul_exp_neg_Ioi (s := α) hx).mono'
    (((continuousOn_extendedIncompleteGamma_integrand α b β).mono
      (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht0 : 0 ≤ t := (hx.trans ht).le
  rw [norm_of_nonneg (extendedIncompleteGamma_integrand_nonneg α b β ht0)]
  exact extendedIncompleteGamma_integrand_le_upper α hb β ht0

/-! ### Reduction to `Real.upperIncompleteGamma`, positivity, and bounds -/

/-- When the regularization parameter `b` vanishes, `extendedIncompleteGamma α x 0 β` reduces to
`Real.upperIncompleteGamma α x`. -/
@[simp, grind =]
theorem extendedIncompleteGamma_zero_reg (α x β : ℝ) :
    extendedIncompleteGamma α x 0 β = upperIncompleteGamma α x := by
  simp only [extendedIncompleteGamma_def, upperIncompleteGamma_def, zero_mul, sub_zero]

/-- `extendedIncompleteGamma α x b β` is nonnegative for all `α, x, b, β : ℝ`. -/
theorem extendedIncompleteGamma_nonneg (α x b β : ℝ) :
    0 ≤ extendedIncompleteGamma α x b β := by
  rw [extendedIncompleteGamma_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    extendedIncompleteGamma_integrand_nonneg α b β (lt_of_le_of_lt (le_max_right x 0) ht).le

/-- For every `α, β : ℝ`, `0 < x`, and `0 ≤ b`, `extendedIncompleteGamma α x b β` is strictly
positive. -/
theorem extendedIncompleteGamma_pos (α : ℝ) {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (β : ℝ) :
    0 < extendedIncompleteGamma α x b β := by
  rw [extendedIncompleteGamma_eq_integral α hx.le b β]
  have hf : ∀ t ∈ Ioi x, 0 < t ^ (α - 1) * exp (-t - b * t ^ (-β)) :=
    fun _ ht ↦ extendedIncompleteGamma_integrand_pos α b β (hx.trans ht)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_extendedIncompleteGamma_integrand α hx hb β)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf t ht).le
  · have hsup :
        Function.support (fun t : ℝ ↦ t ^ (α - 1) * exp (-t - b * t ^ (-β))) ∩ Ioi x =
          Ioi x :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf t h).ne', h⟩⟩
    rw [hsup, volume_Ioi]
    exact ENNReal.zero_lt_top

/-- For every `α, β : ℝ`, `0 < x`, and `0 ≤ b`, `extendedIncompleteGamma α x b β` is bounded above
by `Real.upperIncompleteGamma α x`. -/
theorem extendedIncompleteGamma_le_upperIncompleteGamma (α : ℝ) {x b : ℝ} (hx : 0 < x)
    (hb : 0 ≤ b) (β : ℝ) :
    extendedIncompleteGamma α x b β ≤ upperIncompleteGamma α x := by
  rw [extendedIncompleteGamma_eq_integral α hx.le b β,
    upperIncompleteGamma_eq_integral hx.le]
  exact setIntegral_mono_on (integrableOn_extendedIncompleteGamma_integrand α hx hb β)
    (integrableOn_rpow_mul_exp_neg_Ioi hx) measurableSet_Ioi
    fun t (ht : x < t) ↦ extendedIncompleteGamma_integrand_le_upper α hb β (hx.trans ht).le

/-! ### Monotonicity, differentiation, and tail limit -/

/-- For `0 < x` and `0 ≤ b₁ ≤ b₂`, `extendedIncompleteGamma α x b₂ β ≤
extendedIncompleteGamma α x b₁ β`. -/
theorem extendedIncompleteGamma_le_of_reg_le (α : ℝ) {x b₁ b₂ : ℝ} (hx : 0 < x) (hb₁ : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) (β : ℝ) :
    extendedIncompleteGamma α x b₂ β ≤ extendedIncompleteGamma α x b₁ β := by
  rw [extendedIncompleteGamma_eq_integral α hx.le b₂ β,
    extendedIncompleteGamma_eq_integral α hx.le b₁ β]
  exact setIntegral_mono_on
    (integrableOn_extendedIncompleteGamma_integrand α hx (hb₁.trans hb) β)
    (integrableOn_extendedIncompleteGamma_integrand α hx hb₁ β) measurableSet_Ioi
    fun t (ht : x < t) ↦ extendedIncompleteGamma_integrand_le_of_reg_le α β hb (hx.trans ht).le

/-- For `0 < x`, `b ↦ extendedIncompleteGamma α x b β` is antitone on `Set.Ici 0`. -/
theorem extendedIncompleteGamma_antitoneOn_reg (α : ℝ) {x : ℝ} (hx : 0 < x) (β : ℝ) :
    AntitoneOn (fun b : ℝ ↦ extendedIncompleteGamma α x b β) (Ici 0) :=
  fun _ hb₁ _ _ hb ↦ extendedIncompleteGamma_le_of_reg_le α hx hb₁ hb β

/-- For `0 < x₁ ≤ x₂` and `0 ≤ b`, `extendedIncompleteGamma α x₂ b β ≤
extendedIncompleteGamma α x₁ b β`. -/
theorem extendedIncompleteGamma_le_of_lower_le (α : ℝ) {x₁ x₂ b : ℝ} (hx₁ : 0 < x₁)
    (hx : x₁ ≤ x₂) (hb : 0 ≤ b) (β : ℝ) :
    extendedIncompleteGamma α x₂ b β ≤ extendedIncompleteGamma α x₁ b β := by
  rw [extendedIncompleteGamma_eq_integral α (hx₁.le.trans hx) b β,
    extendedIncompleteGamma_eq_integral α hx₁.le b β]
  refine setIntegral_mono_set
    (integrableOn_extendedIncompleteGamma_integrand α hx₁ hb β) ?_
    (Eventually.of_forall (Ioi_subset_Ioi hx))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
  exact extendedIncompleteGamma_integrand_nonneg α b β (hx₁.trans ht).le

/-- For `0 ≤ b`, `x ↦ extendedIncompleteGamma α x b β` is antitone on `Set.Ioi 0`. -/
theorem extendedIncompleteGamma_antitoneOn_lower (α : ℝ) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) :
    AntitoneOn (fun x : ℝ ↦ extendedIncompleteGamma α x b β) (Ioi 0) :=
  fun _ hx₁ _ _ hx ↦ extendedIncompleteGamma_le_of_lower_le α hx₁ hx hb β

private lemma extendedIncompleteGamma_sub_of_pos (α : ℝ) {a y b : ℝ} (ha : 0 < a) (hay : a ≤ y)
    (hb : 0 ≤ b) (β : ℝ) :
    extendedIncompleteGamma α y b β =
      extendedIncompleteGamma α a b β -
        ∫ t in a..y, t ^ (α - 1) * exp (-t - b * t ^ (-β)) := by
  rw [extendedIncompleteGamma_eq_integral α (ha.le.trans hay) b β,
    extendedIncompleteGamma_eq_integral α ha.le b β,
    intervalIntegral.integral_of_le hay]
  have hint := integrableOn_extendedIncompleteGamma_integrand α ha hb β
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hay))
  rw [Ioc_union_Ioi_eq_Ioi hay] at hu
  linarith

/-- For every `α, β : ℝ`, `0 < x`, and `0 ≤ b`, `y ↦ extendedIncompleteGamma α y b β` has
derivative `-(x ^ (α - 1) * Real.exp (-x - b * x ^ (-β)))` at `x`. -/
theorem hasDerivAt_extendedIncompleteGamma (α : ℝ) {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (β : ℝ) :
    HasDerivAt (fun y : ℝ ↦ extendedIncompleteGamma α y b β)
      (-(x ^ (α - 1) * exp (-x - b * x ^ (-β)))) x := by
  let a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  have hcont := continuousOn_extendedIncompleteGamma_integrand α b β
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1) * exp (-t - b * t ^ (-β))) volume a x :=
    (hcont.mono (by rw [uIcc_of_le hax.le]; exact fun t ht ↦ ha.trans_le ht.1)).intervalIntegrable
  have hcontAt : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1) * exp (-t - b * t ^ (-β))) x := by
    have h1 : ContinuousAt (fun u : ℝ ↦ u ^ (α - 1)) x :=
      continuousAt_rpow_const x (α - 1) (Or.inl hx.ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ u ^ (-β)) x :=
      continuousAt_rpow_const x (-β) (Or.inl hx.ne')
    have h3 : ContinuousAt (fun u : ℝ ↦ -u - b * u ^ (-β)) x :=
      continuous_neg.continuousAt.sub (continuousAt_const.mul h2)
    exact h1.mul (continuous_exp.continuousAt.comp h3)
  have hderiv :
      HasDerivAt (fun y : ℝ ↦ ∫ t in a..y, t ^ (α - 1) * exp (-t - b * t ^ (-β)))
        (x ^ (α - 1) * exp (-x - b * x ^ (-β))) x :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) hcontAt
  refine (hderiv.const_sub (extendedIncompleteGamma α a b β)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hax] with y hy
  exact extendedIncompleteGamma_sub_of_pos α ha hy.le hb β

/-- Derivative of `y ↦ extendedIncompleteGamma α y b β` at `0 < x` for `0 ≤ b`. -/
theorem deriv_extendedIncompleteGamma (α : ℝ) {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (β : ℝ) :
    deriv (fun y : ℝ ↦ extendedIncompleteGamma α y b β) x =
      -(x ^ (α - 1) * exp (-x - b * x ^ (-β))) :=
  (hasDerivAt_extendedIncompleteGamma α hx hb β).deriv

/-- For `0 ≤ b`, `y ↦ extendedIncompleteGamma α y b β` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_extendedIncompleteGamma_Ioi (α : ℝ) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) :
    ContinuousOn (fun y : ℝ ↦ extendedIncompleteGamma α y b β) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_extendedIncompleteGamma α hx hb β).continuousAt.continuousWithinAt

/-- For `0 ≤ b`, `y ↦ extendedIncompleteGamma α y b β` is strictly antitone on `Set.Ioi 0`. -/
theorem strictAntiOn_extendedIncompleteGamma_lower (α : ℝ) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) :
    StrictAntiOn (fun y : ℝ ↦ extendedIncompleteGamma α y b β) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_extendedIncompleteGamma_Ioi α hb β) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_extendedIncompleteGamma α hx hb β]
  exact neg_lt_zero.2 (extendedIncompleteGamma_integrand_pos α b β hx)

/-- Tail limit at `+∞`: for every `α, β : ℝ` and `0 ≤ b`,
`extendedIncompleteGamma α x b β → 0` as `x → ∞`. -/
theorem tendsto_extendedIncompleteGamma_atTop (α : ℝ) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) :
    Tendsto (fun x : ℝ ↦ extendedIncompleteGamma α x b β) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_upperIncompleteGamma_atTop α) ?_ ?_
  · exact Eventually.of_forall fun x ↦ extendedIncompleteGamma_nonneg α x b β
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact extendedIncompleteGamma_le_upperIncompleteGamma α hx hb β

/-! ### Scaling change of variables $z = y / s$ -/

private lemma scaled_extended_integrand_eq (p : ℝ) {s A y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    s ^ p * (((1 / s) * y) ^ (p + 1 - 1) *
        exp (-((1 / s) * y) - (A / s) * ((1 / s) * y) ^ (-(1 : ℝ)))) =
      y ^ p * exp (-A / y - y / s) := by
  have hsinv : 0 < 1 / s := one_div_pos.2 hs
  rw [add_sub_cancel_right, mul_rpow hsinv.le hy.le, ← mul_assoc, ← mul_assoc,
    one_div, inv_rpow hs.le, mul_inv_cancel₀ (rpow_pos_of_pos hs p).ne', one_mul]
  congr 2
  rw [rpow_neg_one]
  field_simp [hs.ne', hy.ne']
  ring

/-- For every `p : ℝ`, `0 < c`, `0 < s`, and `0 ≤ A`,
`y ↦ y ^ p * Real.exp (-A / y - y / s)` is integrable on `Set.Ioi c`. -/
theorem integrableOn_rpow_mul_exp_neg_div_sub_div (p : ℝ) {c s A : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hA : 0 ≤ A) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * exp (-A / y - y / s)) (Ioi c) := by
  have hsinv : 0 < 1 / s := one_div_pos.2 hs
  have hc_div : (1 / s) * c = c / s := one_div_mul_eq_div s c
  have hint :
      IntegrableOn
        (fun z : ℝ ↦ z ^ (p + 1 - 1) * exp (-z - (A / s) * z ^ (-(1 : ℝ))))
        (Ioi ((1 / s) * c)) := by
    rw [hc_div]
    exact integrableOn_extendedIncompleteGamma_integrand (p + 1) (div_pos hc hs)
      (div_nonneg hA hs.le) 1
  have hcomp :
      IntegrableOn
        (fun y : ℝ ↦ ((1 / s) * y) ^ (p + 1 - 1) *
          exp (-((1 / s) * y) - (A / s) * ((1 / s) * y) ^ (-(1 : ℝ))))
        (Ioi c) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun z : ℝ ↦ z ^ (p + 1 - 1) * exp (-z - (A / s) * z ^ (-(1 : ℝ)))) c hsinv).2 hint
  exact IntegrableOn.congr_fun (Integrable.const_mul hcomp (s ^ p))
    (fun y (hy : c < y) ↦ scaled_extended_integrand_eq p hs (hc.trans hy)) measurableSet_Ioi

/-- Change of variables $z = y / s$: for every `p : ℝ`, `0 < c`, `0 < s`, and `0 ≤ A`,
`∫ y in Set.Ioi c, y ^ p * Real.exp (-A / y - y / s) =
s ^ (p + 1) * extendedIncompleteGamma (p + 1) (c / s) (A / s) 1`. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_sub_div (p : ℝ) {c s A : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hA : 0 ≤ A) :
    (∫ y in Ioi c, y ^ p * exp (-A / y - y / s)) =
      s ^ (p + 1) * extendedIncompleteGamma (p + 1) (c / s) (A / s) 1 := by
  let g : ℝ → ℝ := fun z ↦ z ^ (p + 1 - 1) * exp (-z - (A / s) * z ^ (-(1 : ℝ)))
  have hsinv : 0 < 1 / s := one_div_pos.2 hs
  have hc_div : (1 / s) * c = c / s := one_div_mul_eq_div s c
  have hint : IntegrableOn g (Ioi ((1 / s) * c)) := by
    rw [hc_div]
    exact integrableOn_extendedIncompleteGamma_integrand (p + 1) (div_pos hc hs)
      (div_nonneg hA hs.le) 1
  have hcomp : IntegrableOn (fun y : ℝ ↦ g ((1 / s) * y)) (Ioi c) :=
    (integrableOn_Ioi_comp_mul_left_iff g c hsinv).2 hint
  have htend_lhs :
      Tendsto (fun R : ℝ ↦ ∫ y in c..R, g ((1 / s) * y)) atTop
        (𝓝 (∫ y in Ioi c, g ((1 / s) * y))) :=
    intervalIntegral_tendsto_integral_Ioi c hcomp tendsto_id
  have htend_rhs :
      Tendsto (fun R : ℝ ↦ (1 / s)⁻¹ • ∫ z in (1 / s) * c..(1 / s) * R, g z) atTop
        (𝓝 ((1 / s)⁻¹ • ∫ z in Ioi ((1 / s) * c), g z)) :=
    (intervalIntegral_tendsto_integral_Ioi ((1 / s) * c) hint
      (Tendsto.const_mul_atTop hsinv tendsto_id)).const_smul (1 / s)⁻¹
  have hcomp_eq :
      (∫ y in Ioi c, g ((1 / s) * y)) =
        s * extendedIncompleteGamma (p + 1) (c / s) (A / s) 1 := by
    have heq := tendsto_nhds_unique htend_lhs
      (htend_rhs.congr fun R ↦ (intervalIntegral.integral_comp_mul_left g hsinv.ne').symm)
    rw [heq, hc_div, smul_eq_mul, one_div, inv_inv,
      ← extendedIncompleteGamma_eq_integral (p + 1) (div_nonneg hc.le hs.le) (A / s) 1]
  have hcongr :
      (∫ y in Ioi c, y ^ p * exp (-A / y - y / s)) =
        ∫ y in Ioi c, s ^ p * g ((1 / s) * y) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦
      (scaled_extended_integrand_eq p hs (hc.trans hy)).symm
  rw [hcongr, integral_const_mul, hcomp_eq, ← mul_assoc, rpow_add_one hs.ne']

private lemma rpow_neg_nat_add_nat_eq_zpow (n j : ℕ) (y : ℝ) :
    y ^ (-(n : ℝ) + (j : ℝ)) = y ^ (-(n : ℤ) + (j : ℤ)) := by
  have hcast : -(n : ℝ) + (j : ℝ) = ((-(n : ℤ) + (j : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, rpow_intCast]

private lemma rpow_neg_nat_add_nat_add_one_eq_zpow (n j : ℕ) (y : ℝ) :
    y ^ (-(n : ℝ) + (j : ℝ) + 1) = y ^ (-(n : ℤ) + (j : ℤ) + 1) := by
  have hcast : -(n : ℝ) + (j : ℝ) + 1 = ((-(n : ℤ) + (j : ℤ) + 1 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, rpow_intCast]

/-- Integrability of `y ↦ y ^ (-(n : ℤ) + (j : ℤ)) * Real.exp (-A / y - y / s)` on `Set.Ioi c`
for `n j : ℕ`, `0 < c`, `0 < s`, and `0 ≤ A`. -/
theorem integrableOn_zpow_mul_exp_neg_div_sub_div (n j : ℕ) {c s A : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hA : 0 ≤ A) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)) (Ioi c) :=
  (integrableOn_rpow_mul_exp_neg_div_sub_div (-(n : ℝ) + (j : ℝ)) hc hs hA).congr_fun
    (fun y _ ↦ by dsimp only; rw [rpow_neg_nat_add_nat_eq_zpow]) measurableSet_Ioi

/-- Integer-exponent specialization of the scaling change of variables $z = y / s$:
for `n j : ℕ`, `0 < c`, `0 < s`, and `0 ≤ A`,
`∫ y in Set.Ioi c, y ^ (-n + j) * Real.exp (-A / y - y / s) =
s ^ (-n + j + 1) * extendedIncompleteGamma (-n + j + 1) (c / s) (A / s) 1`. -/
theorem integral_Ioi_zpow_mul_exp_neg_div_sub_div (n j : ℕ) {c s A : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hA : 0 ≤ A) :
    (∫ y in Ioi c, y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)) =
      s ^ (-(n : ℤ) + (j : ℤ) + 1) *
        extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1) (c / s) (A / s) 1 := by
  have hcongr :
      (∫ y in Ioi c, y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)) =
        ∫ y in Ioi c, y ^ (-(n : ℝ) + (j : ℝ)) * exp (-A / y - y / s) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [rpow_neg_nat_add_nat_eq_zpow]
  rw [hcongr, integral_Ioi_rpow_mul_exp_neg_div_sub_div (-(n : ℝ) + (j : ℝ)) hc hs hA,
    rpow_neg_nat_add_nat_add_one_eq_zpow]

/-! ### Shifted binomial expansion inside power–exponential integrals -/

private lemma inv_pow_mul_sub_pow_exp_eq_sum (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (c s A : ℝ)
    {y : ℝ} (hy : 0 < y) :
    (y ^ n)⁻¹ * (y - c) ^ (k - 1) * exp (-(y - c) / s - A / y) =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) * exp (c / s) *
          (y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hbinom :
      (y - c) ^ (k - 1) =
        ∑ j ∈ Finset.range k, y ^ j * (-c) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) := by
    simpa only [sub_eq_add_neg, hk1] using add_pow y (-c) (k - 1)
  have hexp :
      exp (-(y - c) / s - A / y) = exp (c / s) * exp (-A / y - y / s) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hbinom, hexp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzpow : y ^ (-(n : ℤ) + (j : ℤ)) = (y ^ n)⁻¹ * y ^ j := by
    rw [zpow_add₀ hy.ne', zpow_neg, zpow_natCast, zpow_natCast]
  rw [hzpow]
  ring

/-- For `n : ℕ`, `1 ≤ k`, `0 < c`, `0 < s`, and `0 ≤ A`, the shifted power–exponential kernel
`y ↦ (y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)` is integrable on
`Set.Ioi c`. -/
theorem integrableOn_inv_pow_mul_sub_pow_exp (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {c s A : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hA : 0 ≤ A) :
    IntegrableOn
      (fun y : ℝ ↦ (y ^ n)⁻¹ * (y - c) ^ (k - 1) * exp (-(y - c) / s - A / y))
      (Ioi c) := by
  have hsum :
      IntegrableOn
        (fun y : ℝ ↦ ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) * exp (c / s) *
            (y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)))
        (Ioi c) :=
    integrable_finsetSum _ fun j _ ↦
      (integrableOn_zpow_mul_exp_neg_div_sub_div n j hc hs hA).const_mul _
  exact IntegrableOn.congr_fun hsum
    (fun y (hy : c < y) ↦ (inv_pow_mul_sub_pow_exp_eq_sum n hk c s A (hc.trans hy)).symm)
    measurableSet_Ioi

/-- Binomial expansion of `(y - c) ^ (k - 1)` inside the shifted power–exponential integral:
for `n : ℕ`, `1 ≤ k`, `0 < c`, `0 < s`, and `0 ≤ A`,
`∫ y in Set.Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)` expands into
a finite sum of power–exponential integrals over `Set.Ioi c`. -/
theorem integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_integral (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {c s A : ℝ} (hc : 0 < c) (hs : 0 < s) (hA : 0 ≤ A) :
    (∫ y in Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * exp (-(y - c) / s - A / y)) =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) * exp (c / s) *
          ∫ y in Ioi c, y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s) := by
  have hcongr :
      (∫ y in Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * exp (-(y - c) / s - A / y)) =
        ∫ y in Ioi c, ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) * exp (c / s) *
            (y ^ (-(n : ℤ) + (j : ℤ)) * exp (-A / y - y / s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦
      inv_pow_mul_sub_pow_exp_eq_sum n hk c s A (hc.trans hy)
  rw [hcongr, integral_finsetSum (Finset.range k)
    (fun j _ ↦ (integrableOn_zpow_mul_exp_neg_div_sub_div n j hc hs hA).const_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]

/-- Closed-form evaluation of the shifted power–exponential integral in terms of
`Real.extendedIncompleteGamma`: for `n : ℕ`, `1 ≤ k`, `0 < c`, `0 < s`, and `0 ≤ A`,
`∫ y in Set.Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)` equals the
binomial sum of `extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1) (c / s) (A / s) 1` terms. -/
theorem integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_extendedIncompleteGamma (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {c s A : ℝ} (hc : 0 < c) (hs : 0 < s) (hA : 0 ≤ A) :
    (∫ y in Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * exp (-(y - c) / s - A / y)) =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) * s ^ (-(n : ℤ) + (j : ℤ) + 1) *
          exp (c / s) *
          extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1) (c / s) (A / s) 1 := by
  rw [integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_integral n hk hc hs hA]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_Ioi_zpow_mul_exp_neg_div_sub_div n j hc hs hA]
  ring

/-- Unit-order ($k = 1$) specialization of
`Real.integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_extendedIncompleteGamma`:
for `n : ℕ`, `0 < c`, `0 < s`, and `0 ≤ A`,
`∫ y in Set.Ioi c, (y ^ n)⁻¹ * Real.exp (-(y - c) / s - A / y) =
s ^ (-(n : ℤ) + 1) * Real.exp (c / s) *
extendedIncompleteGamma (-(n : ℝ) + 1) (c / s) (A / s) 1`. -/
theorem integral_Ioi_inv_pow_mul_exp_eq_extendedIncompleteGamma (n : ℕ) {c s A : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hA : 0 ≤ A) :
    (∫ y in Ioi c, (y ^ n)⁻¹ * exp (-(y - c) / s - A / y)) =
      s ^ (-(n : ℤ) + 1) * exp (c / s) *
        extendedIncompleteGamma (-(n : ℝ) + 1) (c / s) (A / s) 1 := by
  have h1 := integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_extendedIncompleteGamma n le_rfl hc hs hA
  simpa only [tsub_self, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, one_mul, CharP.cast_eq_zero, add_zero] using h1

/-! ### Concrete evaluation and strict regularization-monotonicity witnesses -/

/-- At `α = 1`, `x = 1`, and `b = 0`, `extendedIncompleteGamma 1 1 0 1 = Real.exp (-1)`. -/
theorem extendedIncompleteGamma_one_one_zero_one :
    extendedIncompleteGamma 1 1 0 1 = exp (-1) := by
  rw [extendedIncompleteGamma_zero_reg, upperIncompleteGamma_one_one]

/-- Non-degeneracy witness: positive regularization `b = 1` strictly decreases
`extendedIncompleteGamma 1 1 b 1` below its unregularized value `exp (-1)` while keeping it
strictly positive. -/
theorem extendedIncompleteGamma_one_one_one_one_lt_zero_reg :
    0 < extendedIncompleteGamma 1 1 1 1 ∧
      extendedIncompleteGamma 1 1 1 1 < extendedIncompleteGamma 1 1 0 1 := by
  refine ⟨extendedIncompleteGamma_pos 1 zero_lt_one zero_le_one 1, ?_⟩
  have hsub :
      extendedIncompleteGamma 1 1 0 1 - extendedIncompleteGamma 1 1 1 1 =
        ∫ t in Ioi (1 : ℝ),
          (t ^ ((1 : ℝ) - 1) * exp (-t) -
            t ^ ((1 : ℝ) - 1) * exp (-t - 1 * t ^ (-(1 : ℝ)))) := by
    rw [extendedIncompleteGamma_zero_reg,
      upperIncompleteGamma_eq_integral zero_le_one,
      extendedIncompleteGamma_eq_integral 1 zero_le_one 1 1,
      ← integral_sub (integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one)
        (integrableOn_extendedIncompleteGamma_integrand 1 zero_lt_one zero_le_one 1)]
  have hdiff_pos :
      0 < ∫ t in Ioi (1 : ℝ),
        (t ^ ((1 : ℝ) - 1) * exp (-t) -
          t ^ ((1 : ℝ) - 1) * exp (-t - 1 * t ^ (-(1 : ℝ)))) := by
    have hf : ∀ t ∈ Ioi (1 : ℝ),
        0 < t ^ ((1 : ℝ) - 1) * exp (-t) -
          t ^ ((1 : ℝ) - 1) * exp (-t - 1 * t ^ (-(1 : ℝ))) := by
      intro t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hpow : 0 < t ^ (-(1 : ℝ)) := rpow_pos_of_pos ht0 _
      have hexp_lt : exp (-t - 1 * t ^ (-(1 : ℝ))) < exp (-t) :=
        exp_lt_exp.2 (by linarith)
      exact sub_pos.2 (mul_lt_mul_of_pos_left hexp_lt (rpow_pos_of_pos ht0 _))
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one).fun_sub
        (integrableOn_extendedIncompleteGamma_integrand 1 zero_lt_one zero_le_one 1))).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf t ht).le
    · have hsup :
          Function.support (fun t : ℝ ↦
            t ^ ((1 : ℝ) - 1) * exp (-t) -
              t ^ ((1 : ℝ) - 1) * exp (-t - 1 * t ^ (-(1 : ℝ)))) ∩ Ioi (1 : ℝ) =
            Ioi (1 : ℝ) :=
        Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf t h).ne', h⟩⟩
      rw [hsup, volume_Ioi]
      exact ENNReal.zero_lt_top
  linarith

end Real

end
