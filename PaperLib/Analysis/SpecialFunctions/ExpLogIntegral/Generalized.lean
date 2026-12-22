module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import Mathlib.Analysis.PSeries

/-!
# Generalized Complex-Order Exponential Integral $E_z(a)$

This module develops the complex analytic theory of the generalized exponential integral
\[
  E_z(a) \coloneqq \int_1^{\infty} t^{-z} e^{-a t}\,dt
  \qquad (z \in \mathbb{C},\ a > 0),
\]
complementing the classical real exponential integral $E_1(a)$ in
`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic` and Kummer's confluent hypergeometric
function $M(a, b, z)$ in `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer`:

- **Definition and integrability**: `Complex.expIntegralTail`, `Complex.expIntegralTail_def`, and
  absolute integrability on $(1, \infty)$ for every $z \in \mathbb{C}$ and $a > 0$.
- **Change-of-variable representations**: inversion $t = u^{-1}$ onto $(0, 1)$, squaring $t = u^2$
  on $(1, \infty)$, and $t = u^{-2}$ onto $(0, 1)$ evaluating
  $\int_0^1 u^{\rho - 2} e^{-a / u^2}\,du = \tfrac{1}{2} E_{(1 + \rho)/2}(a)$.
- **Bridge to $E_1$**: $E_1(a)$ agrees with `(Real.expIntegralE1 a : ℂ)` for every $a > 0$.
- **Recurrence**: integration by parts gives $z E_{z+1}(a) + a E_z(a) = e^{-a}$ for all
  $z \in \mathbb{C}$ and $a > 0$.
- **Schwarz reflection and real-parameter structure**: $\overline{E_z(a)} = E_{\bar z}(a)$,
  real-valuedness, strict positivity, strict antitonicity on $\mathbb{R}$, and the domination
  bound $|E_z(a)| \le E_{\mathrm{Re}\,z}(a)$.
- **Quantitative exponential decay and summability**: $|E_z(a)| \le e^{-a} / a$ for
  $\mathrm{Re}\,z \ge 0$, uniform half-rate exponential decay on right half-planes
  $\mathrm{Re}\,z \ge \sigma$ and $a \ge a_0 > 0$, and absolute summability of
  $\sum_{n=0}^{\infty} (n + 1)^k E_z(c (n + 1)^2)$ for $c > 0$.
- **Entireness, argument derivative, and vertical decay**: $z \mapsto E_z(a)$ is entire on
  $\mathbb{C}$, $\frac{\partial}{\partial a} E_z(a) = -E_{z - 1}(a)$ for $a > 0$, and
  $|E_{\sigma + i \tau}(a)| \le C / (1 + |\tau|)$ along vertical lines.
- **Kummer--Gamma representation**: for $a > 0$ and $z \notin \{1, 2, 3, \dots\}$,
  $E_z(a) = \Gamma(1 - z) a^{z - 1} - \frac{1}{1 - z} M(1 - z, 2 - z, -a)
  = \Gamma(1 - z) a^{z - 1} - \frac{e^{-a}}{1 - z} M(1, 2 - z, a)$.

## Main declarations

- `Complex.expIntegralTail`, `Complex.expIntegralTail_def`,
  `Complex.integrableOn_expIntegralTail_integrand`.
- `Complex.expIntegralTail_eq_integral_Ioo_zero_one`,
  `Complex.expIntegralTail_eq_two_mul_integral_Ioi_one`,
  `Complex.integral_Ioo_zero_one_cpow_mul_exp_neg_div_sq`.
- `Complex.expIntegralTail_one_eq_expIntegralE1`.
- `Complex.expIntegralTail_recurrence`, `Complex.expIntegralTail_add_one`,
  `Complex.mul_expIntegralTail_sub_one`.
- `Complex.expIntegralTail_conj`, `Complex.expIntegralTail_ofReal_re`,
  `Complex.expIntegralTail_ofReal_im`, `Complex.expIntegralTail_ofReal_re_pos`,
  `Complex.strictAnti_expIntegralTail_ofReal_re`, `Complex.norm_expIntegralTail_le_re`.
- `Complex.norm_expIntegralTail_le_of_nonneg`, `Complex.norm_expIntegralTail_le_mul_exp_neg_half`,
  `Complex.exists_norm_expIntegralTail_le`, `Complex.summable_pow_mul_expIntegralTail_sq`.
- `Complex.hasDerivAt_expIntegralTail`, `Complex.differentiable_expIntegralTail`,
  `Complex.continuous_expIntegralTail`, `Complex.hasDerivAt_expIntegralTail_arg`,
  `Complex.norm_mul_expIntegralTail_add_one_le`, `Complex.exists_norm_expIntegralTail_vertical_le`.
- `Complex.expIntegralTail_eq_Gamma_sub_kummerM`,
  `Complex.expIntegralTail_eq_Gamma_sub_exp_mul_kummerM`.
-/

@[expose] public section

noncomputable section

namespace Complex

open Filter MeasureTheory Polynomial Set
open scoped Interval Nat Topology

/-! ### Definition and Integrability -/

/-- The generalized exponential integral of complex order $z$ and real parameter $a$:
$E_z(a) = \int_1^\infty t^{-z} e^{-a t}\,dt$. -/
def expIntegralTail (z : ℂ) (a : ℝ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))

/-- Definitional unfolding lemma for `Complex.expIntegralTail`. -/
lemma expIntegralTail_def (z : ℂ) (a : ℝ) :
    expIntegralTail z a = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ))) :=
  rfl

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi (r : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-(a * t))) (Ioi (1 : ℝ)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r * Real.exp (-(a * t))) (Ici (1 : ℝ)) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (zero_lt_one.trans_le ht).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hlittleO : (fun t : ℝ ↦ t ^ r * Real.exp (-(a * t))) =o[atTop]
      fun t : ℝ ↦ Real.exp (-(a / 2) * t) := by
    refine Asymptotics.isLittleO_of_tendsto (fun _ h ↦ absurd h (Real.exp_pos _).ne') ?_
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (a / 2) (half_pos ha)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2; ring
  exact integrable_of_isBigO_exp_neg (half_pos ha) hcont hlittleO.isBigO

private lemma aestronglyMeasurable_expIntegralTail_integrand (z : ℂ) (a : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ))))
      (volume.restrict (Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦ ?_).mul
    (continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).continuousOn
  exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
    continuous_ofReal.continuousAt

private lemma norm_expIntegralTail_integrand {z : ℂ} {a t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))‖ = t ^ (-z.re) * Real.exp (-(a * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, neg_re, norm_exp]
  congr 1; simp

/-- For every $z \in \mathbb{C}$ and $a > 0$, the defining integrand $t \mapsto t^{-z} e^{-a t}$
of `Complex.expIntegralTail` is Lebesgue integrable on $(1, \infty)$. -/
theorem integrableOn_expIntegralTail_integrand {z : ℂ} {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))) (Ioi (1 : ℝ)) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi (-z.re) ha).mono'
    (aestronglyMeasurable_expIntegralTail_integrand z a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  rw [norm_expIntegralTail_integrand (zero_lt_one.trans ht)]

/-! ### Change-of-Variable Representations -/

private lemma integral_Ioi_one_eq_integral_Ioo_zero_one (g : ℝ → ℂ) :
    ∫ t in Ioi (1 : ℝ), g t = ∫ u in Ioo (0 : ℝ) 1, ((u ^ 2)⁻¹ : ℝ) • g u⁻¹ := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ (one_lt_inv₀ hu0).mpr hu1,
      fun ht ↦ ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩⟩
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioo 0 1) u :=
    fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    inv_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu.1))]

/-- Inversion change of variables ($t = u^{-1}$) expressing $E_z(a)$ as an integral on $(0, 1)$:
$E_z(a) = \int_0^1 u^{z - 2} e^{-a / u}\,du$. -/
theorem expIntegralTail_eq_integral_Ioo_zero_one (z : ℂ) (a : ℝ) :
    expIntegralTail z a =
      ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (z - 2) * exp (-((a : ℂ) / (u : ℂ))) := by
  rw [expIntegralTail_def, integral_Ioi_one_eq_integral_Ioo_zero_one]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  rw [Complex.real_smul]; push_cast
  have hinv_pow : ((u : ℂ)⁻¹) ^ (-z) = (u : ℂ) ^ z := by
    have h1 : (u : ℂ)⁻¹ = ((u ^ (-1 : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_neg_one, ofReal_inv]
    rw [h1, ← cpow_mul_ofReal_nonneg hu0.le]; simp
  have hsub_pow : (u : ℂ) ^ (z - 2) = (u : ℂ) ^ z * ((u : ℂ) ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, cpow_add _ _ huC, cpow_neg, cpow_ofNat]
  rw [hinv_pow, hsub_pow, div_eq_mul_inv]; ring

/-- Quadratic change of variables ($t = u^2$) expressing $E_z(a)$ as a Gaussian-tail integral:
$E_z(a) = 2 \int_1^\infty u^{1 - 2 z} e^{-a u^2}\,du$. -/
theorem expIntegralTail_eq_two_mul_integral_Ioi_one (z : ℂ) (a : ℝ) :
    expIntegralTail z a =
      2 * ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (1 - 2 * z) * exp (-((a : ℂ) * (u : ℂ) ^ 2)) := by
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (1 : ℝ) = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by nlinarith, fun ht ↦ ⟨Real.sqrt t, ?_,
      Real.sq_sqrt (zero_lt_one.trans ht).le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (zero_le_one (α := ℝ)) ht
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Ioi 1) u :=
    fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi (1 : ℝ)) := fun x hx y hy hxy ↦ by
    have hx0 : 0 ≤ x := (zero_lt_one.trans hx).le
    have hy0 : 0 ≤ y := (zero_lt_one.trans hy).le
    nlinarith [sq_nonneg (x - y)]
  rw [expIntegralTail_def]
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  rw [abs_of_pos (mul_pos two_pos hu0), Complex.real_smul]; push_cast
  have hsq_pow : ((u : ℂ) ^ 2) ^ (-z) = (u : ℂ) ^ (-2 * z) := by
    have h1 : (u : ℂ) ^ 2 = ((u ^ (2 : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_two, ofReal_pow]
    rw [h1, ← cpow_mul_ofReal_nonneg hu0.le]; push_cast; congr 1; ring
  have hpow : (u : ℂ) * (u : ℂ) ^ (-2 * z) = (u : ℂ) ^ (1 - 2 * z) := by
    rw [show 1 - 2 * z = 1 + (-2 * z) by ring, cpow_add 1 _ huC, cpow_one]
  rw [hsq_pow, ← hpow]; ring

/-- Inverse-square change of variables ($t = u^{-2}$) evaluating the $(0, 1)$ Gaussian-inversion
integral in terms of `Complex.expIntegralTail`:
$\int_0^1 u^{\rho - 2} e^{-a / u^2}\,du = \frac{1}{2} E_{(1 + \rho)/2}(a)$. -/
theorem integral_Ioo_zero_one_cpow_mul_exp_neg_div_sq (ρ : ℂ) (a : ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (ρ - 2) * exp (-((a : ℂ) / (u : ℂ) ^ 2)) =
      (1 / 2 : ℂ) * expIntegralTail ((1 + ρ) / 2) a := by
  rw [expIntegralTail_eq_two_mul_integral_Ioi_one, ← mul_assoc,
    show (1 / 2 : ℂ) * 2 = 1 by ring, one_mul, integral_Ioi_one_eq_integral_Ioo_zero_one]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  rw [Complex.real_smul]; push_cast
  have hinv_pow : ((u : ℂ)⁻¹) ^ (1 - 2 * ((1 + ρ) / 2)) = (u : ℂ) ^ ρ := by
    have h1 : (u : ℂ)⁻¹ = ((u ^ (-1 : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_neg_one, ofReal_inv]
    rw [h1, ← cpow_mul_ofReal_nonneg hu0.le]; push_cast; congr 1; ring
  have hsub_pow : ((u : ℂ) ^ 2)⁻¹ * (u : ℂ) ^ ρ = (u : ℂ) ^ (ρ - 2) := by
    rw [sub_eq_add_neg, cpow_add _ _ huC, cpow_neg, cpow_ofNat, mul_comm]
  rw [hinv_pow, inv_pow, div_eq_mul_inv, ← mul_assoc, hsub_pow]

/-! ### Bridge to `Real.expIntegralE1` -/

/-- At order $z = 1$ and $a > 0$, `Complex.expIntegralTail 1 a` agrees with the classical real
exponential integral `Real.expIntegralE1 a`. -/
theorem expIntegralTail_one_eq_expIntegralE1 {a : ℝ} (ha : 0 < a) :
    expIntegralTail 1 a = (Real.expIntegralE1 a : ℂ) := by
  have himg : (fun t : ℝ ↦ a * t) '' Ioi (1 : ℝ) = Ioi a := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by nlinarith,
      fun hx ↦ ⟨x / a, (one_lt_div ha).mpr hx, mul_div_cancel₀ x ha.ne'⟩⟩
  have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Ioi 1) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ a * t) (Ioi (1 : ℝ)) := (mul_right_injective₀ ha.ne').injOn
  have hreal : Real.expIntegralE1 a = ∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-(a * t)) := by
    rw [Real.expIntegralE1_apply, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_of_pos ha, smul_eq_mul]; field_simp [ha.ne', (zero_lt_one.trans ht).ne']
  rw [hreal, expIntegralTail_def]
  have hint_real : IntegrableOn (fun t : ℝ ↦ t⁻¹ * Real.exp (-(a * t))) (Ioi (1 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (-1) ha).congr_fun
      (fun t _ ↦ by dsimp only; rw [Real.rpow_neg_one]) measurableSet_Ioi
  have hcomm := ofRealCLM.integral_comp_comm hint_real
  change _ = ofRealCLM (∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-(a * t)))
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change (t : ℂ) ^ (-(1 : ℂ)) * exp (-((a : ℂ) * (t : ℂ))) = ((t⁻¹ * Real.exp (-(a * t)) : ℝ) : ℂ)
  rw [cpow_neg_one, ofReal_mul, ofReal_inv, ofReal_exp, ofReal_neg, ofReal_mul]

/-! ### Integration-by-Parts Recurrence -/

/-- **Recurrence for the generalized exponential integral**: for every $z \in \mathbb{C}$ and
$a > 0$, $z E_{z + 1}(a) + a E_z(a) = e^{-a}$. -/
theorem expIntegralTail_recurrence (z : ℂ) {a : ℝ} (ha : 0 < a) :
    z * expIntegralTail (z + 1) a + (a : ℂ) * expIntegralTail z a = exp (-(a : ℂ)) := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))
  let g : ℝ → ℂ := fun t ↦
    z * ((t : ℂ) ^ (-(z + 1)) * exp (-((a : ℂ) * (t : ℂ)))) +
      (a : ℂ) * ((t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ))))
  have hint_g : IntegrableOn g (Ioi (1 : ℝ)) :=
    ((integrableOn_expIntegralTail_integrand ha).const_mul z).add
      ((integrableOn_expIntegralTail_integrand ha).const_mul (a : ℂ))
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, g t) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), g t)) :=
    intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_g tendsto_id
  have hlim_f : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-z.re) a ha)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [neg_mul]; exact (norm_expIntegralTail_integrand hR).le
  have hf1 : f 1 = exp (-(a : ℂ)) := by simp [f]
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, g t) atTop (𝓝 (exp (-(a : ℂ)))) := by
    have hsub : Tendsto (fun R : ℝ ↦ f 1 - f R) atTop (𝓝 (f 1 - 0)) :=
      tendsto_const_nhds.sub hlim_f
    rw [hf1, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ -f x) (g t) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hd1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-z)) ((-z) * (t : ℂ) ^ (-z - 1)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := -z)
          (ofReal_mem_slitPlane.mpr ht0)).comp_ofReal
      have hd2 : HasDerivAt (fun x : ℝ ↦ exp (-((a : ℂ) * (x : ℂ))))
          ((-(a : ℂ)) * exp (-((a : ℂ) * (t : ℂ)))) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -((a : ℂ) * (x : ℂ))) (-(a : ℂ)) t := by
          simpa [neg_mul] using ((hasDerivAt_id t).ofReal_comp.const_mul (-(a : ℂ)))
        simpa [mul_comm] using hlin.cexp
      have hd_neg : HasDerivAt (fun x : ℝ ↦ -f x)
          (-(((-z) * (t : ℂ) ^ (-z - 1)) * exp (-((a : ℂ) * (t : ℂ))) +
            (t : ℂ) ^ (-z) * ((-(a : ℂ)) * exp (-((a : ℂ) * (t : ℂ)))))) t := by
        simpa [f, Pi.neg_def] using (hd1.mul hd2).neg
      refine hd_neg.congr_deriv ?_
      dsimp only [g]; rw [show -(z + 1) = -z - 1 by ring]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hint_g.mono_set Ioc_subset_Ioi_self))
    rw [← hf1]; linear_combination -hftc
  rw [← tendsto_nhds_unique hlim1 hlim2]
  dsimp only [g]
  rw [integral_add ((integrableOn_expIntegralTail_integrand ha).const_mul z)
      ((integrableOn_expIntegralTail_integrand ha).const_mul (a : ℂ)),
    integral_const_mul, integral_const_mul, expIntegralTail_def, expIntegralTail_def]

/-- Rearranged recurrence expressing $E_{z + 1}(a)$ in terms of $E_z(a)$ for $z \ne 0$ and
$a > 0$. -/
theorem expIntegralTail_add_one {z : ℂ} (hz : z ≠ 0) {a : ℝ} (ha : 0 < a) :
    expIntegralTail (z + 1) a = (exp (-(a : ℂ)) - (a : ℂ) * expIntegralTail z a) / z :=
  eq_div_of_mul_eq hz (by linear_combination expIntegralTail_recurrence z ha)

/-- Rearranged recurrence expressing $a E_{z - 1}(a)$ in terms of $E_z(a)$ for all
$z \in \mathbb{C}$ and $a > 0$. -/
theorem mul_expIntegralTail_sub_one (z : ℂ) {a : ℝ} (ha : 0 < a) :
    (a : ℂ) * expIntegralTail (z - 1) a = exp (-(a : ℂ)) - (z - 1) * expIntegralTail z a := by
  have h := expIntegralTail_recurrence (z - 1) ha
  rw [sub_add_cancel] at h
  linear_combination h

/-! ### Schwarz Reflection and Real-Parameter Properties -/

/-- Schwarz reflection symmetry $\overline{E_z(a)} = E_{\bar z}(a)$ for all $z \in \mathbb{C}$
and $a > 0$. -/
theorem expIntegralTail_conj (z : ℂ) {a : ℝ} (ha : 0 < a) :
    starRingEnd ℂ (expIntegralTail z a) = expIntegralTail (starRingEnd ℂ z) a := by
  rw [expIntegralTail_def, expIntegralTail_def]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrableOn_expIntegralTail_integrand (z := z) ha)
  change Complex.conjCLE.toContinuousLinearMap
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))) = _
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  change starRingEnd ℂ ((t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ)))) = _
  rw [map_mul, ← exp_conj, cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht0.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht0.ne'), ← exp_conj]
  simp only [map_neg, map_mul, conj_ofReal, ← ofReal_log ht0.le]

/-- Real integral evaluation of the real part of $E_r(a)$ for $r \in \mathbb{R}$ and $a > 0$. -/
theorem expIntegralTail_ofReal_re (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (expIntegralTail (r : ℂ) a).re = ∫ t in Ioi (1 : ℝ), t ^ (-r) * Real.exp (-(a * t)) := by
  rw [expIntegralTail_def]
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrableOn_expIntegralTail_integrand (z := (r : ℂ)) ha)
  change Complex.reCLM (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(r : ℂ)) * exp (-((a : ℂ) * (t : ℂ)))) = _
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  change ((t : ℂ) ^ (-(r : ℂ)) * exp (-((a : ℂ) * (t : ℂ)))).re = _
  rw [← ofReal_neg, ← ofReal_cpow ht0.le, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul,
    ofReal_re]

/-- For real order $r \in \mathbb{R}$ and $a > 0$, $E_r(a)$ has vanishing imaginary part. -/
theorem expIntegralTail_ofReal_im (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (expIntegralTail (r : ℂ) a).im = 0 := by
  have h := expIntegralTail_conj (r : ℂ) ha
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

private lemma setIntegral_Ioi_one_pos_of_lower_bound {f : ℝ → ℝ} {p q c : ℝ} (hp : 1 ≤ p)
    (hpq : p < q) (hc : 0 < c) (hf : IntegrableOn f (Ioi (1 : ℝ)))
    (hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f t) (hlb : ∀ t ∈ Ioo p q, c ≤ f t) :
    0 < ∫ t in Ioi (1 : ℝ), f t := by
  have hsub : Ioo p q ⊆ Ioi (1 : ℝ) := fun _ ht ↦ hp.trans_lt ht.1
  have hle : ∫ t in Ioo p q, f t ≤ ∫ t in Ioi (1 : ℝ), f t :=
    setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Eventually.of_forall hsub)
  have hconst : ∫ _ in Ioo p q, c ≤ ∫ t in Ioo p q, f t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hf.mono_set hsub) measurableSet_Ioo hlb
  have hval : ∫ _ in Ioo p q, c = (q - p) * c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hpq.le), smul_eq_mul]
  have hpos : 0 < (q - p) * c := mul_pos (sub_pos.mpr hpq) hc
  linarith

/-- Strict positivity $\mathrm{Re}\,E_r(a) > 0$ for every $r \in \mathbb{R}$ and $a > 0$. -/
theorem expIntegralTail_ofReal_re_pos (r : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < (expIntegralTail (r : ℂ) a).re := by
  rw [expIntegralTail_ofReal_re r ha]
  refine setIntegral_Ioi_one_pos_of_lower_bound (p := 1) (q := 2)
    (c := min (1 : ℝ) ((2 : ℝ) ^ (-r)) * Real.exp (-(a * 2))) le_rfl one_lt_two
    (mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)) (Real.exp_pos _))
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (-r) ha)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_nonneg _))
    fun t ht ↦ ?_
  have hrpow : min (1 : ℝ) ((2 : ℝ) ^ (-r)) ≤ t ^ (-r) := by
    by_cases hr : 0 ≤ -r
    · exact (min_le_left _ _).trans (Real.one_le_rpow ht.1.le hr)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans ht.1) ht.2.le (le_of_not_ge hr))
  exact mul_le_mul hrpow (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.exp_nonneg _)
    (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)

/-- Strict antitonicity of $r \mapsto \mathrm{Re}\,E_r(a)$ on $\mathbb{R}$ for every $a > 0$. -/
theorem strictAnti_expIntegralTail_ofReal_re {a : ℝ} (ha : 0 < a) :
    StrictAnti (fun r : ℝ ↦ (expIntegralTail (r : ℂ) a).re) := by
  intro r₁ r₂ hr
  dsimp only
  rw [expIntegralTail_ofReal_re r₁ ha, expIntegralTail_ofReal_re r₂ ha]
  have hint₁ := integrableOn_rpow_mul_exp_neg_mul_Ioi (-r₁) ha
  have hint₂ := integrableOn_rpow_mul_exp_neg_mul_Ioi (-r₂) ha
  have hdiff_eq : (∫ t in Ioi (1 : ℝ), t ^ (-r₁) * Real.exp (-(a * t))) -
      (∫ t in Ioi (1 : ℝ), t ^ (-r₂) * Real.exp (-(a * t))) =
      ∫ t in Ioi (1 : ℝ), (t ^ (-r₁) - t ^ (-r₂)) * Real.exp (-(a * t)) := by
    rw [← integral_sub hint₁ hint₂]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  suffices hpos : 0 < ∫ t in Ioi (1 : ℝ), (t ^ (-r₁) - t ^ (-r₂)) * Real.exp (-(a * t)) by linarith
  have h2lt : (2 : ℝ) ^ (r₁ - r₂) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine setIntegral_Ioi_one_pos_of_lower_bound (p := 2) (q := 3)
    (c := min ((2 : ℝ) ^ (-r₁)) ((3 : ℝ) ^ (-r₁)) * (1 - (2 : ℝ) ^ (r₁ - r₂)) * Real.exp (-(a * 3)))
    one_le_two (by norm_num)
    (mul_pos (mul_pos (lt_min (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos (by norm_num) _)) (sub_pos.mpr h2lt)) (Real.exp_pos _))
    ((hint₁.sub hint₂).congr_fun (fun _ _ ↦ by dsimp [Pi.sub_apply]; ring) measurableSet_Ioi)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)))
      (Real.exp_nonneg _))
    fun t ht ↦ ?_
  have ht0 : 0 < t := two_pos.trans ht.1
  have hfac : t ^ (-r₁) - t ^ (-r₂) = t ^ (-r₁) * (1 - t ^ (r₁ - r₂)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add ht0]; congr 2; ring
  have hrpow1 : min ((2 : ℝ) ^ (-r₁)) ((3 : ℝ) ^ (-r₁)) ≤ t ^ (-r₁) := by
    by_cases h1 : 0 ≤ -r₁
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow two_pos.le ht.1.le h1)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht0 ht.2.le (le_of_not_ge h1))
  have hrpow2 : 1 - (2 : ℝ) ^ (r₁ - r₂) ≤ 1 - t ^ (r₁ - r₂) :=
    sub_le_sub_left (Real.rpow_le_rpow_of_nonpos two_pos ht.1.le (by linarith)) 1
  have hleft : min ((2 : ℝ) ^ (-r₁)) ((3 : ℝ) ^ (-r₁)) * (1 - (2 : ℝ) ^ (r₁ - r₂)) ≤
      t ^ (-r₁) - t ^ (-r₂) := by
    rw [hfac]
    exact mul_le_mul hrpow1 hrpow2 (sub_nonneg.mpr h2lt.le) (Real.rpow_nonneg ht0.le _)
  exact mul_le_mul hleft (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.exp_nonneg _)
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (one_lt_two.trans ht.1).le (by linarith)))

/-- Modulus domination by the real-order value: $\|E_z(a)\| \le \mathrm{Re}\,E_{\mathrm{Re}\,z}(a)$
for every $z \in \mathbb{C}$ and $a > 0$. -/
theorem norm_expIntegralTail_le_re (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖expIntegralTail z a‖ ≤ (expIntegralTail (z.re : ℂ) a).re := by
  rw [expIntegralTail_def, expIntegralTail_ofReal_re z.re ha]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦
    norm_expIntegralTail_integrand (zero_lt_one.trans ht)

/-! ### Quantitative Exponential Decay and Summability -/

/-- Explicit exponential upper bound $\|E_z(a)\| \le e^{-a} / a$ whenever
$\mathrm{Re}\,z \ge 0$ and $a > 0$. -/
theorem norm_expIntegralTail_le_of_nonneg {z : ℂ} (hz : 0 ≤ z.re) {a : ℝ} (ha : 0 < a) :
    ‖expIntegralTail z a‖ ≤ Real.exp (-a) / a := by
  refine (norm_expIntegralTail_le_re z ha).trans ?_
  rw [expIntegralTail_ofReal_re z.re ha]
  calc ∫ t in Ioi (1 : ℝ), t ^ (-z.re) * Real.exp (-(a * t))
    _ ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-a * t) := by
      refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_mul_Ioi (-z.re) ha)
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1) measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      rw [neg_mul]
      exact mul_le_of_le_one_left (Real.exp_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht.le (neg_nonpos.mpr hz))
    _ = -Real.exp (-a * 1) / (-a) := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
    _ = Real.exp (-a) / a := by rw [mul_one, neg_div_neg_eq]

/-- Explicit uniform half-rate exponential decay on every right half-plane
$\mathrm{Re}\,z \ge \sigma$ and parameter range $a \ge a_0 > 0$:
$\|E_z(a)\| \le \mathrm{Re}\,E_\sigma(a_0 / 2) \cdot e^{-a / 2}$. -/
theorem norm_expIntegralTail_le_mul_exp_neg_half {σ : ℝ} {z : ℂ} (hz : σ ≤ z.re) {a₀ a : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    ‖expIntegralTail z a‖ ≤ (expIntegralTail (σ : ℂ) (a₀ / 2)).re * Real.exp (-a / 2) := by
  have ha_pos : 0 < a := ha₀.trans_le ha
  refine (norm_expIntegralTail_le_re z ha_pos).trans ?_
  rw [expIntegralTail_ofReal_re z.re ha_pos, expIntegralTail_ofReal_re σ (half_pos ha₀),
    ← integral_mul_const]
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_mul_Ioi (-z.re) ha_pos)
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi (-σ) (half_pos ha₀)).mul_const _)
    measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have hrpow : t ^ (-z.re) ≤ t ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le ht.le (neg_le_neg hz)
  have hexp : Real.exp (-(a * t)) ≤ Real.exp (-(a₀ / 2 * t)) * Real.exp (-a / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc t ^ (-z.re) * Real.exp (-(a * t))
    _ ≤ t ^ (-σ) * (Real.exp (-(a₀ / 2 * t)) * Real.exp (-a / 2)) :=
      mul_le_mul hrpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = t ^ (-σ) * Real.exp (-(a₀ / 2 * t)) * Real.exp (-a / 2) := by ring

/-- Uniform exponential decay bound on every right half-plane $\mathrm{Re}\,z \ge \sigma$ and
$a \ge a_0 > 0$: there exists $C > 0$ with $\|E_z(a)\| \le C e^{-a / 2}$. -/
theorem exists_norm_expIntegralTail_le (σ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ z : ℂ, σ ≤ z.re → ∀ a : ℝ, a₀ ≤ a →
      ‖expIntegralTail z a‖ ≤ C * Real.exp (-a / 2) :=
  ⟨(expIntegralTail (σ : ℂ) (a₀ / 2)).re, expIntegralTail_ofReal_re_pos σ (half_pos ha₀),
    fun _ hz _ ha ↦ norm_expIntegralTail_le_mul_exp_neg_half hz ha₀ ha⟩

/-- Rapid summability of polynomial-weighted quadratic exponential-integral series
$\sum_{n=0}^{\infty} (n + 1)^k E_z(c (n + 1)^2)$ for every $z \in \mathbb{C}$, $k \in \mathbb{N}$,
and $c > 0$. -/
theorem summable_pow_mul_expIntegralTail_sq (z : ℂ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ k) * expIntegralTail z (c * ((n + 1 : ℝ) ^ 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_expIntegralTail_le z.re hc
  have hc2 : 0 < c / 2 := half_pos hc
  let M : ℝ := C * ((k + 2).factorial : ℝ) / (c / 2) ^ (k + 2)
  have hsum_maj : Summable (fun n : ℕ ↦ M * ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two)
    exact (hshift.congr fun n ↦ by push_cast; rfl).mul_left M
  refine Summable.of_norm_bounded hsum_maj fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le hn1
  have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have htail := hC z le_rfl (c * ((n + 1 : ℝ) ^ 2)) (le_mul_of_one_le_right hc.le hsq1)
  have hpow_le : (c / 2 * ((n : ℝ) + 1)) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
      Real.exp (c / 2 * ((n : ℝ) + 1)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) (k + 2)
  have hexp_le : Real.exp (-(c * ((n + 1 : ℝ) ^ 2)) / 2) ≤
      ((k + 2).factorial : ℝ) / ((c / 2) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2)) := by
    have hle_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : Real.exp (-(c * ((n + 1 : ℝ) ^ 2)) / 2) ≤ Real.exp (-(c / 2 * ((n : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : (Real.exp (c / 2 * ((n : ℝ) + 1)))⁻¹ ≤
        ((c / 2 * ((n : ℝ) + 1)) ^ (k + 2) / ((k + 2).factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hpow_le
    rw [inv_div, mul_pow] at h3
    exact h1.trans (Real.exp_neg _ ▸ h3)
  have hnorm_pow : ‖((n + 1 : ℂ) ^ k)‖ = ((n : ℝ) + 1) ^ k := by
    rw [norm_pow, show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg hn_pos.le]
  rw [norm_mul, hnorm_pow]
  calc ((n : ℝ) + 1) ^ k * ‖expIntegralTail z (c * ((n + 1 : ℝ) ^ 2))‖
    _ ≤ ((n : ℝ) + 1) ^ k * (C * Real.exp (-(c * ((n + 1 : ℝ) ^ 2)) / 2)) :=
      mul_le_mul_of_nonneg_left htail (pow_nonneg hn_pos.le k)
    _ ≤ ((n : ℝ) + 1) ^ k *
        (C * (((k + 2).factorial : ℝ) / ((c / 2) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_pos.le)
        (pow_nonneg hn_pos.le k)
    _ = M * ((n + 1 : ℝ) ^ 2)⁻¹ := by
      dsimp only [M]; rw [pow_add]; field_simp [hn_pos.ne', hc2.ne']; ring

/-! ### Entireness, Argument Derivative, and Vertical Decay -/

/-- Complex differentiability and integral formula for the order derivative
$\frac{\partial}{\partial z} E_z(a) = -\int_1^\infty (\log t)\, t^{-z} e^{-a t}\,dt$
for every $z \in \mathbb{C}$ and $a > 0$. -/
theorem hasDerivAt_expIntegralTail (z : ℂ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun w : ℂ ↦ expIntegralTail w a)
      (∫ t in Ioi (1 : ℝ), -(Complex.log (t : ℂ)) * (t : ℂ) ^ (-z) * exp (-((a : ℂ) * (t : ℂ))))
      z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (-w) * exp (-((a : ℂ) * (t : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    -(Complex.log (t : ℂ)) * (t : ℂ) ^ (-w) * exp (-((a : ℂ) * (t : ℂ)))
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (1 : ℝ))) := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    refine ((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_clog (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).neg.mul
      (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
        (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
          continuous_ofReal.continuousAt)).mul
      (continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).continuousOn
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z 1, ‖F' w t‖ ≤ t ^ (2 - z.re) * Real.exp (-(a * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hw_re : z.re - 1 ≤ w.re := by
      have hdist : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have habs : |w.re - z.re| ≤ ‖w - z‖ := by simpa [sub_re] using Complex.abs_re_le_norm (w - z)
      linarith [(abs_le.mp (habs.trans hdist.le)).1]
    have hlog_norm : ‖-(Complex.log (t : ℂ))‖ = Real.log t := by
      rw [norm_neg, ← ofReal_log ht0.le, norm_real, Real.norm_of_nonneg (Real.log_nonneg ht.le)]
    have hlog_le : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
    dsimp only [F']
    rw [mul_assoc, norm_mul, hlog_norm, norm_expIntegralTail_integrand ht0, ← mul_assoc]
    calc Real.log t * t ^ (-w.re) * Real.exp (-(a * t))
      _ ≤ t * t ^ (1 - z.re) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hlog_le
          (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
          (Real.rpow_nonneg ht0.le _) ht0.le) (Real.exp_nonneg _)
      _ = t ^ (2 - z.re) * Real.exp (-(a * t)) := by
        rw [show t * t ^ (1 - z.re) = t ^ (2 - z.re) by
          calc t * t ^ (1 - z.re) = t ^ (1 : ℝ) * t ^ (1 - z.re) := by rw [Real.rpow_one]
            _ = t ^ (2 - z.re) := by rw [← Real.rpow_add ht0]; congr 1; ring]
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z 1, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have h1 := (hasStrictDerivAt_const_cpow (y := -w)
      (Or.inl (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'))).hasDerivAt
    exact ((h1.comp w (hasDerivAt_neg w)).congr_deriv (by ring)).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w ↦ aestronglyMeasurable_expIntegralTail_integrand w a)
    (integrableOn_expIntegralTail_integrand ha) hmeas' hbound
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (2 - z.re) ha) hdiff).2

/-- Entireness of $z \mapsto E_z(a)$ on $\mathbb{C}$ for every $a > 0$. -/
theorem differentiable_expIntegralTail {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z : ℂ ↦ expIntegralTail z a) :=
  fun z ↦ (hasDerivAt_expIntegralTail z ha).differentiableAt

/-- Continuity of $z \mapsto E_z(a)$ on $\mathbb{C}$ for every $a > 0$. -/
theorem continuous_expIntegralTail {a : ℝ} (ha : 0 < a) :
    Continuous (fun z : ℂ ↦ expIntegralTail z a) :=
  (differentiable_expIntegralTail ha).continuous

/-- Derivative of $E_z(a)$ with respect to the positive real argument $a > 0$:
$\frac{\partial}{\partial a} E_z(a) = -E_{z - 1}(a)$. -/
theorem hasDerivAt_expIntegralTail_arg (z : ℂ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ expIntegralTail z x) (-expIntegralTail (z - 1) a) a := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ (t : ℂ) ^ (-z) * exp (-((x : ℂ) * (t : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun x t ↦ -((t : ℂ) ^ (-(z - 1)) * exp (-((x : ℂ) * (t : ℂ))))
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ x ∈ Metric.ball a (a / 2), ‖F' x t‖ ≤ t ^ (1 - z.re) * Real.exp (-((a / 2) * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) x hx
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hx_gt : a / 2 < x := by
      have hdist : |x - a| < a / 2 := Real.dist_eq x a ▸ Metric.mem_ball.mp hx
      linarith [(abs_lt.mp hdist).1]
    dsimp only [F']
    rw [norm_neg, norm_expIntegralTail_integrand ht0, show -(z - 1).re = 1 - z.re by simp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg ht0.le _)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ x ∈ Metric.ball a (a / 2), HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) x _
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlin : HasDerivAt (fun u : ℝ ↦ -((u : ℂ) * (t : ℂ))) (-(t : ℂ)) x := by
      simpa [mul_neg] using ((hasDerivAt_id x).ofReal_comp.mul_const (-(t : ℂ)))
    refine ((hlin.cexp).const_mul ((t : ℂ) ^ (-z))).congr_deriv ?_
    have hpow : (t : ℂ) ^ (-z) * (t : ℂ) = (t : ℂ) ^ (-(z - 1)) := by
      rw [show -(z - 1) = -z + 1 by ring, cpow_add _ 1 (ofReal_ne_zero.mpr ht0.ne'), cpow_one]
    dsimp only [F']; rw [← hpow]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a (half_pos ha))
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_expIntegralTail_integrand z x)
    (integrableOn_expIntegralTail_integrand ha)
    (aestronglyMeasurable_expIntegralTail_integrand (z - 1) a).neg hbound
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (1 - z.re) (half_pos ha)) hdiff).2
  simpa only [F, F', integral_neg, ← expIntegralTail_def] using hres

/-- Recurrence modulus bound $\|z E_{z + 1}(a)\| \le e^{-a} + a \|E_z(a)\|$ for every
$z \in \mathbb{C}$ and $a > 0$. -/
theorem norm_mul_expIntegralTail_add_one_le (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖z * expIntegralTail (z + 1) a‖ ≤ Real.exp (-a) + a * ‖expIntegralTail z a‖ := by
  have h : z * expIntegralTail (z + 1) a = exp (-(a : ℂ)) - (a : ℂ) * expIntegralTail z a := by
    linear_combination expIntegralTail_recurrence z ha
  rw [h]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_exp, neg_re, ofReal_re, norm_mul, norm_real, Real.norm_of_nonneg ha.le]

/-- Vertical-line $O((1 + |\tau|)^{-1})$ decay of $E_{\sigma + i \tau}(a)$ for every
$\sigma \in \mathbb{R}$ and $a > 0$. -/
theorem exists_norm_expIntegralTail_vertical_le (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ τ : ℝ,
      ‖expIntegralTail ((σ : ℂ) + (τ : ℂ) * I) a‖ ≤ C / (1 + |τ|) := by
  let M₀ : ℝ := (expIntegralTail (σ : ℂ) a).re
  let M₁ : ℝ := Real.exp (-a) + a * (expIntegralTail ((σ - 1 : ℝ) : ℂ) a).re
  refine ⟨M₀ + M₁, add_pos (expIntegralTail_ofReal_re_pos σ ha)
    (add_pos (Real.exp_pos _) (mul_pos ha (expIntegralTail_ofReal_re_pos (σ - 1) ha))), fun τ ↦ ?_⟩
  let z : ℂ := (σ : ℂ) + (τ : ℂ) * I
  let w : ℂ := ((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I
  have h1 : ‖expIntegralTail z a‖ ≤ M₀ := by simpa [z, M₀] using norm_expIntegralTail_le_re z ha
  have h2 : |τ| * ‖expIntegralTail z a‖ ≤ M₁ := by
    have him : |τ| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
    have hrec := norm_mul_expIntegralTail_add_one_le w ha
    rw [show w + 1 = z by dsimp only [z, w]; push_cast; ring, norm_mul] at hrec
    have hw_bound : ‖expIntegralTail w a‖ ≤ (expIntegralTail ((σ - 1 : ℝ) : ℂ) a).re := by
      have hw_re : w.re = σ - 1 := by simp [w]
      simpa [hw_re] using norm_expIntegralTail_le_re w ha
    have hmul := mul_le_mul_of_nonneg_left hw_bound ha.le
    calc |τ| * ‖expIntegralTail z a‖
      _ ≤ ‖w‖ * ‖expIntegralTail z a‖ := mul_le_mul_of_nonneg_right him (norm_nonneg _)
      _ ≤ Real.exp (-a) + a * ‖expIntegralTail w a‖ := hrec
      _ ≤ M₁ := by dsimp only [M₁]; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |τ|)]; linarith

/-! ### Kummer--Gamma Representation -/

private lemma ascPochhammer_div_succ (u : ℂ) (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval u / (ascPochhammer ℂ n).eval (u + 1) = u / (u + (n : ℂ)) := by
  induction n with
  | zero => simp [div_self (show u ≠ 0 by simpa using hu 0)]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih,
      show u + 1 + (m : ℂ) = u + ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    field_simp [hu m, hu (m + 1)]

private lemma hasSum_expIntegralTail_kummer_series {z : ℂ} (hz : ∀ k : ℕ, 1 - z ≠ -(k : ℂ))
    (a : ℝ) :
    HasSum (fun n : ℕ ↦ (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - z)))
      ((1 / (1 - z)) * kummerM (1 - z) (2 - z) (-(a : ℂ))) := by
  have hu : ∀ k : ℕ, (1 - z) + (k : ℂ) ≠ 0 := fun k h ↦ hz k (by linear_combination h)
  have hu0 : 1 - z ≠ 0 := by simpa using hu 0
  have hb : ∀ n : ℕ, (2 - z) + (n : ℂ) ≠ 0 := fun n h ↦
    hz (n + 1) (by push_cast; linear_combination h)
  refine ((hasSum_kummerM (1 - z) hb (-(a : ℂ))).mul_left (1 / (1 - z))).congr_fun fun n ↦ ?_
  have hratio := ascPochhammer_div_succ (1 - z) hu n
  rw [show (1 - z) + 1 = 2 - z by ring] at hratio
  have hdiv : (ascPochhammer ℂ n).eval (1 - z) / ((ascPochhammer ℂ n).eval (2 - z) * (n ! : ℂ)) =
      (1 - z) / (((n : ℂ) + 1 - z) * (n ! : ℂ)) := by
    rw [← div_div, hratio, div_div, show (1 - z) + (n : ℂ) = (n : ℂ) + 1 - z by ring]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden : (n : ℂ) + 1 - z ≠ 0 := by
    simpa [show (n : ℂ) + 1 - z = (1 - z) + (n : ℂ) by ring] using hu n
  rw [hdiv]; field_simp [hu0, hn_ne, hden]

private lemma integral_Ioc_zero_one_eq_kummer_series {z : ℂ} (hz : z.re < 1) (a : ℝ) :
    ∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ))) =
      ∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - z)) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let F : ℕ → ℝ → ℂ := fun n u ↦ ((-(a : ℂ)) ^ n / (n ! : ℂ)) * (u : ℂ) ^ ((n : ℂ) - z)
  let B : ℕ → ℝ → ℝ := fun n u ↦ (|a| ^ n / (n ! : ℝ)) * u ^ (-z.re)
  have h_ae : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 1} = 0 by simp)] with u hu1 hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) := fun n ↦ by
    have hint_n : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ ((n : ℂ) - z)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [uIoc_of_le zero_le_one]; exact hint_n.1.aestronglyMeasurable.const_mul _
  have h_bound : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F n u‖ ≤ B n u := fun n ↦ by
    filter_upwards [h_ae] with u hu hmem
    obtain ⟨hu0, hu1⟩ := hu hmem
    dsimp only [F, B]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_real, Real.norm_eq_abs, norm_natCast,
      norm_cpow_eq_rpow_re_of_pos hu0, sub_re, natCast_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (by positivity)
  have h_int_B : IntervalIntegrable (fun u : ℝ ↦ ∑' n : ℕ, B n u) volume 0 1 := by
    have heq : (fun u : ℝ ↦ ∑' n : ℕ, B n u) =
        fun u ↦ (∑' n : ℕ, |a| ^ n / (n ! : ℝ)) * u ^ (-z.re) := funext fun _ ↦ tsum_mul_right
    rw [heq]; exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n : ℕ ↦ F n u) ((u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ)))) := by
    filter_upwards [h_ae] with u hu hmem
    obtain ⟨hu0, _⟩ := hu hmem
    have hexp : HasSum (fun n : ℕ ↦ (-((a : ℂ) * (u : ℂ))) ^ n / (n ! : ℂ))
        (exp (-((a : ℂ) * (u : ℂ)))) := by
      rw [exp_eq_exp_ℂ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-((a : ℂ) * (u : ℂ)))
    refine (hexp.mul_left ((u : ℂ) ^ (-z))).congr_fun fun n ↦ ?_
    dsimp only [F]
    have hpow : (u : ℂ) ^ (-z) * (u : ℂ) ^ n = (u : ℂ) ^ ((n : ℂ) - z) := by
      rw [← cpow_natCast (u : ℂ) n, ← cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
    rw [← neg_mul, mul_pow, ← hpow]; ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound
    (Eventually.of_forall fun u _ ↦ (Real.summable_pow_div_factorial |a|).mul_right (u ^ (-z.re)))
    h_int_B h_lim
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq.symm
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]))]
  have hne : ((n : ℂ) - z) + 1 ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp only [add_re, sub_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [ofReal_one, ofReal_zero, one_cpow, zero_cpow hne, sub_zero,
    show (n : ℂ) - z + 1 = (n : ℂ) + 1 - z by ring, div_mul_div_comm, mul_one]

private lemma expIntegralTail_eq_Gamma_sub_series_of_re_lt_one {z : ℂ} (hz : z.re < 1) {a : ℝ}
    (ha : 0 < a) :
    expIntegralTail z a = Gamma (1 - z) * (a : ℂ) ^ (z - 1) -
      ∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - z)) := by
  have hre : 0 < (1 - z).re := by simp; linarith
  have himg : (fun u : ℝ ↦ a * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos ha hu,
      fun hx ↦ ⟨x / a, div_pos hx ha, mul_div_cancel₀ x ha.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Ioi 0) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul a).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ a * u) (Ioi (0 : ℝ)) := (mul_right_injective₀ ha.ne').injOn
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      |a| • (((Real.exp (-(a * u)) : ℝ) : ℂ) * ((a * u : ℝ) : ℂ) ^ (1 - z - 1) *
        (a : ℂ) ^ (z - 1)) = (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ))) := fun u _ ↦ by
    have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have ha_pow : (a : ℂ) * (a : ℂ) ^ (-z) * (a : ℂ) ^ (z - 1) = 1 := by
      rw [mul_assoc, ← cpow_add _ _ haC, show -z + (z - 1) = -1 by ring, cpow_neg_one,
        mul_inv_cancel₀ haC]
    rw [abs_of_pos ha, Complex.real_smul, show 1 - z - 1 = -z by ring, ofReal_mul,
      ofReal_mul_cpow ha.le, ofReal_exp, ofReal_neg, ofReal_mul]
    linear_combination ((u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ)))) * ha_pow
  have hgamma : Gamma (1 - z) * (a : ℂ) ^ (z - 1) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ))) := by
    rw [Gamma_eq_integral hre, GammaIntegral, ← integral_mul_const]
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hint_full : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ))))
      (Ioi (0 : ℝ)) := by
    have hconv : IntegrableOn (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (1 - z - 1) *
        (a : ℂ) ^ (z - 1)) ((fun u : ℝ ↦ a * u) '' Ioi (0 : ℝ)) := by
      rw [himg]; exact (GammaIntegral_convergent hre).mul_const _
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj] at hconv
    exact hconv.congr_fun hpt measurableSet_Ioi
  have hsplit : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ))) =
      (∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (-z) * exp (-((a : ℂ) * (u : ℂ)))) +
        expIntegralTail z a := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi zero_le_one)), expIntegralTail_def]
  rw [hgamma, hsplit, integral_Ioc_zero_one_eq_kummer_series hz a]; ring

private lemma kummer_series_recurrence {z : ℂ} (hz : ∀ k : ℕ, 1 - z ≠ -(k : ℂ)) (a : ℝ) :
    (z - 1) * (∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - z))) +
      (a : ℂ) * (∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - (z - 1)))) =
      -exp (-(a : ℂ)) := by
  have hz_sub : ∀ k : ℕ, 1 - (z - 1) ≠ -(k : ℂ) := fun k h ↦
    hz (k + 1) (by push_cast; linear_combination h)
  have hsum1 := (hasSum_expIntegralTail_kummer_series hz a).summable.mul_left (z - 1)
  have hsum2 := (hasSum_expIntegralTail_kummer_series hz_sub a).summable.mul_left (a : ℂ)
  rw [← tsum_mul_left, ← tsum_mul_left, hsum1.tsum_eq_zero_add]
  have hz1 : z - 1 ≠ 0 := fun h ↦ hz 0 (by simpa using congr_arg Neg.neg h)
  have h0 : (z - 1) * ((-(a : ℂ)) ^ 0 / ((0 ! : ℂ) * ((0 : ℕ) + 1 - z))) = -1 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul]
    rw [show 1 - z = -(z - 1) by ring]; field_simp [hz1]
  rw [h0, add_assoc, ← Summable.tsum_add ((summable_nat_add_iff 1).mpr hsum1) hsum2]
  have hterm : ∀ n : ℕ,
      (z - 1) * ((-(a : ℂ)) ^ (n + 1) / (((n + 1).factorial : ℂ) * (((n + 1 : ℕ) : ℂ) + 1 - z))) +
        (a : ℂ) * ((-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - (z - 1)))) =
      -((-(a : ℂ)) ^ (n + 1) / (((n + 1).factorial : ℂ))) := fun n ↦ by
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by norm_cast
    have hden : (n : ℂ) + 2 - z ≠ 0 := fun h ↦ hz (n + 1) (by push_cast; linear_combination h)
    rw [Nat.factorial_succ, pow_succ]; push_cast
    rw [show (n : ℂ) + 1 + 1 - z = (n : ℂ) + 2 - z by ring,
      show (n : ℂ) + 1 - (z - 1) = (n : ℂ) + 2 - z by ring]
    field_simp [hn_ne, hn1_ne, hden]; ring
  simp_rw [hterm]
  have hexp : HasSum (fun n : ℕ ↦ (-(a : ℂ)) ^ n / (n ! : ℂ)) (exp (-(a : ℂ))) := by
    rw [exp_eq_exp_ℂ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (-(a : ℂ))
  have hsplit := hexp.summable.tsum_eq_zero_add
  rw [hexp.tsum_eq] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  rw [tsum_neg]; linear_combination hsplit

/-- **Kummer--Gamma representation of $E_z(a)$**: for every $a > 0$ and every $z \in \mathbb{C}$
with $z \notin \{1, 2, 3, \dots\}$ (i.e. $1 - z \ne -k$ for all $k \in \mathbb{N}$),
$E_z(a) = \Gamma(1 - z) a^{z - 1} - \frac{1}{1 - z} M(1 - z, 2 - z, -a)$. -/
theorem expIntegralTail_eq_Gamma_sub_kummerM {z : ℂ} (hz : ∀ k : ℕ, 1 - z ≠ -(k : ℂ))
    {a : ℝ} (ha : 0 < a) :
    expIntegralTail z a =
      Gamma (1 - z) * (a : ℂ) ^ (z - 1) - (1 / (1 - z)) * kummerM (1 - z) (2 - z) (-(a : ℂ)) := by
  rw [← (hasSum_expIntegralTail_kummer_series hz a).tsum_eq]
  suffices h : ∀ N : ℕ, ∀ w : ℂ, w.re < 1 + (N : ℝ) → (∀ k : ℕ, 1 - w ≠ -(k : ℂ)) →
      expIntegralTail w a = Gamma (1 - w) * (a : ℂ) ^ (w - 1) -
        ∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - w)) by
    exact h (Nat.ceil (max z.re 0)) z
      (by linarith [(le_max_left z.re 0).trans (Nat.le_ceil _)]) hz
  intro N
  induction N with
  | zero =>
    intro w hw _
    exact expIntegralTail_eq_Gamma_sub_series_of_re_lt_one (by simpa using hw) ha
  | succ N ih =>
    intro w hw hwn
    have hih := ih (w - 1) (by simp only [sub_re, one_re]; push_cast at hw; linarith)
      fun k h ↦ hwn (k + 1) (by push_cast; linear_combination h)
    have hrec := expIntegralTail_recurrence (w - 1) ha
    rw [sub_add_cancel] at hrec
    have hw1 : w - 1 ≠ 0 := fun h ↦ hwn 0 (by simpa using congr_arg Neg.neg h)
    have h1w : 1 - w ≠ 0 := fun h ↦ hwn 0 (by simpa using h)
    have hgamma_rel : Gamma (1 - (w - 1)) = -(w - 1) * Gamma (1 - w) := by
      rw [show 1 - (w - 1) = (1 - w) + 1 by ring, Gamma_add_one (1 - w) h1w]; ring
    have ha_pow : (a : ℂ) * (a : ℂ) ^ (w - 1 - 1) = (a : ℂ) ^ (w - 1) := by
      conv_rhs => rw [show w - 1 = 1 + (w - 1 - 1) by ring]
      rw [cpow_add 1 _ (ofReal_ne_zero.mpr ha.ne'), cpow_one]
    have hmul : (w - 1) * expIntegralTail w a =
        (w - 1) * (Gamma (1 - w) * (a : ℂ) ^ (w - 1) -
          ∑' n : ℕ, (-(a : ℂ)) ^ n / ((n ! : ℂ) * ((n : ℂ) + 1 - w))) := by
      rw [hih, hgamma_rel] at hrec
      linear_combination hrec + kummer_series_recurrence hwn a + (w - 1) * Gamma (1 - w) * ha_pow
    exact mul_left_cancel₀ hw1 hmul

/-- **Kummer-transformed Gamma representation of $E_z(a)$**: for every $a > 0$ and every
$z \in \mathbb{C}$ with $z \notin \{1, 2, 3, \dots\}$,
$E_z(a) = \Gamma(1 - z) a^{z - 1} - \frac{e^{-a}}{1 - z} M(1, 2 - z, a)$. -/
theorem expIntegralTail_eq_Gamma_sub_exp_mul_kummerM {z : ℂ} (hz : ∀ k : ℕ, 1 - z ≠ -(k : ℂ))
    {a : ℝ} (ha : 0 < a) :
    expIntegralTail z a =
      Gamma (1 - z) * (a : ℂ) ^ (z - 1) -
        (exp (-(a : ℂ)) / (1 - z)) * kummerM 1 (2 - z) (a : ℂ) := by
  have hb : ∀ n : ℕ, (2 - z) + (n : ℂ) ≠ 0 := fun n h ↦
    hz (n + 1) (by push_cast; linear_combination h)
  rw [expIntegralTail_eq_Gamma_sub_kummerM hz ha, kummerM_kummer_transform (1 - z) hb (-(a : ℂ)),
    show (2 - z) - (1 - z) = 1 by ring, neg_neg]
  ring

end Complex

end
