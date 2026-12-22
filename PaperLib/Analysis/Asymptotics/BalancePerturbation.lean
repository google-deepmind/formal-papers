module

public import PaperLib.Analysis.Asymptotics.BalanceLaplace
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Large-Parameter Balancing Perturbation Expansions and Full-Line Divergence

Second-order perturbation asymptotics and full-line non-integrability for two-component Gaussian
perturbation integrals:

1. **Full-line divergence**: for any $k_1 > 0$, $k_2 \neq 0$, and $t \in \mathbb{R}$, the
   un-truncated Gaussian perturbation integrand
   $(\mathrm{e}^{-u^2/2 - t u} + \mathrm{e}^{t u / k_1 - (u/k_2)^2/2})^{-1}$ is bounded below by
   $1/2$ on a positive half-line and is not Lebesgue integrable on $\mathbb{R}$, so its Bochner
   difference against the exponential integral fails to be $O(t^{-4})$ as $t \to \infty$.
2. **Truncated $O(t^{-5})$ perturbation expansion**: on the natural balancing interval
   $[-t, (k_2^2 / k_1) t]$ and any interior subinterval $[-a t, b t]$, the perturbation difference
   against $\int_{\mathbb{R}} (\mathrm{e}^{-u t} + \mathrm{e}^{t u / k_1})^{-1}\,\mathrm{d}u +
   C(k_1, k_2) t^{-3}$ is $O(t^{-5})$ (and hence $O(t^{-4})$) as $t \to \infty$, both for fixed
   $(k_1, k_2)$ and for drifting $k_1(t) = 1 + c t^{-2} + O(t^{-4})$ with $k_2 = 1$.

## Main declarations

- `Asymptotics.not_integrable_balancePerturb_integrand`,
  `Asymptotics.not_isBigO_balancePerturb_univ`.
- `Asymptotics.isBigO_balancePerturb_of_le`, `Asymptotics.isBigO_balancePerturb`,
  `Asymptotics.isBigO_balancePerturb_Icc`, `Asymptotics.isBigO_balancePerturb_rpow_neg_five`.
- `Asymptotics.isBigO_balancePerturb_drifting`,
  `Asymptotics.isBigO_balancePerturb_drifting_Icc`,
  `Asymptotics.isBigO_balancePerturb_drifting_rpow_neg_five`.

## References

* Wuchen Li, Jiaxi Zhao, *Scaling Limits of the Wasserstein information matrix on Gaussian
  Mixture Models*, arXiv:2309.12997 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

private lemma not_integrable_of_half_le_on_Ici {f : ℝ → ℝ} (M : ℝ)
    (hf : ∀ u ∈ Set.Ici M, (2 : ℝ)⁻¹ ≤ f u) : ¬ Integrable f volume := by
  have hconst : ¬ IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹) (Set.Ici M) := by
    rw [integrableOn_const_iff]; norm_num
  refine fun h ↦ hconst (h.integrableOn.mono' measurable_const.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [Real.norm_of_nonneg (by positivity)]; exact hf u hu

private lemma sum_exp_inv_le_exp_neg_mul_abs {k M : ℝ} (hk : 0 < k) (hkM : k ≤ M) (hM : 1 ≤ M)
    (w : ℝ) : (Real.exp (-w) + Real.exp (w / k))⁻¹ ≤ Real.exp (-((1 / (2 * M)) * |w|)) := by
  let c : ℝ := 1 / (2 * M)
  have hc_inv : c = (2 * M)⁻¹ := one_div (2 * M)
  have hden : Real.exp (c * |w|) ≤ Real.exp (-w) + Real.exp (w / k) := by
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]
      have h1 : c * w ≤ w / k := by
        rw [hc_inv, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (inv_anti₀ hk (by linarith : k ≤ 2 * M)) hw).trans_eq
          (mul_comm _ _)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (-w)]
    · rw [abs_of_nonpos hw]
      have h1 : c * (-w) ≤ -w :=
        mul_le_of_le_one_left (neg_nonneg.mpr hw) (by rw [div_le_one (by positivity)]; linarith)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (w / k)]
  rw [Real.exp_neg (c * |w|)]; exact inv_anti₀ (Real.exp_pos _) hden

private lemma integrable_abs_pow_mul_exp_neg_mul_abs (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) volume := by
  have hIoi : IntegrableOn (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hc)
      (fun w (hw : 0 < w) ↦ by rw [abs_of_pos hw]) measurableSet_Ioi
  have hIio : IntegrableOn (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) (Set.Iio 0) := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
      (f := fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|)))).mpr hIoi
    have hpre : ((- · : ℝ → ℝ) ⁻¹' Set.Ioi 0) = Set.Iio 0 := by ext x; simp
    simpa only [Function.comp_def, MeasurableEquiv.neg_apply, abs_neg, hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

private lemma integrableOn_rpow_div_one_add_sq_of_eq {p s : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hp : p = s - 1) : IntegrableOn (fun y : ℝ ↦ y ^ p / (1 + y ^ 2)) (Set.Ioi 0) := by
  subst hp; simpa only [add_comm (1 : ℝ), one_pow] using
    TauCeti.integrableOn_rpow_div_sq_add_sq hs hs2 one_ne_zero

private lemma abs_log_le_eight_rpow {y : ℝ} (hy : 0 < y) :
    |Real.log y| ≤ 8 * (y ^ (-1 / 8 : ℝ) + y ^ (1 / 8 : ℝ)) := by
  have hge1 : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ 8 * z ^ (1 / 8 : ℝ) := fun z hz ↦ by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < z ^ (1 / 8 : ℝ))
    rw [Real.log_rpow (by linarith)] at hlog; linarith
  rcases le_total 1 y with hy1 | hy1
  · rw [abs_of_nonneg (Real.log_nonneg hy1)]
    linarith [hge1 y hy1, (by positivity : 0 ≤ y ^ (-1 / 8 : ℝ))]
  · have hlog := hge1 y⁻¹ ((one_le_inv₀ hy).mpr hy1)
    rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hlog
    rw [abs_of_nonpos (Real.log_nonpos hy.le hy1)]
    linarith [(by positivity : 0 ≤ y ^ (1 / 8 : ℝ))]

private lemma integrableOn_balanceLogSqIntegral_aux {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun y : ℝ ↦ Real.log y ^ 2 / (1 + y ^ ((k + 1) / k))) (Set.Ioi 0) := by
  rw [← MeasureTheory.integrable_comp_exp]
  let M : ℝ := max 1 k
  have hc : 0 < (1 : ℝ) / (2 * M) := by positivity
  have hdom : Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-((1 / (2 * M)) * |w|))) volume :=
    (integrable_abs_pow_mul_exp_neg_mul_abs 2 hc).congr (ae_of_all _ fun w ↦ by
      simp only [sq_abs])
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hexp : Real.exp w * (Real.log (Real.exp w) ^ 2 / (1 + (Real.exp w) ^ ((k + 1) / k))) =
      w ^ 2 * (Real.exp (-w) + Real.exp (w / k))⁻¹ := by
    rw [Real.log_exp, ← Real.exp_mul, show w * ((k + 1) / k) = w + w / k by field_simp,
      Real.exp_add, Real.exp_neg]
    have hw : Real.exp w ≠ 0 := Real.exp_ne_zero w
    field_simp
  rw [smul_eq_mul, hexp, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (sum_exp_inv_le_exp_neg_mul_abs hk (le_max_right 1 k) (le_max_left 1 k) w) (sq_nonneg w)

/-- For any $k_1 > 0$, $k_2 \neq 0$, and $t \in \mathbb{R}$, the un-truncated Gaussian
perturbation integrand $(\mathrm{e}^{-u^2/2 - tu} + \mathrm{e}^{tu/k_1 - (u/k_2)^2/2})^{-1}$
is at least $1/2$ for all $u \ge \max(0, 2|t|, 2|t| k_2^2 / k_1)$ and is therefore not
Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_balancePerturb_integrand {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0)
    (t : ℝ) :
    ¬ Integrable (fun u : ℝ ↦
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹)
      volume := by
  refine not_integrable_of_half_le_on_Ici (max 0 (max (2 * |t|) (2 * |t| * k₂ ^ 2 / k₁)))
    fun u hu ↦ ?_
  have hu0 : 0 ≤ u := (le_max_left _ _).trans hu
  have hut1 : 2 * |t| ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hut2 : 2 * |t| * k₂ ^ 2 / k₁ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hneg1 : -u ^ 2 / 2 - t * u ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs t) hu0]
  have hneg2 : t * u / k₁ - (u / k₂) ^ 2 / 2 ≤ 0 := by
    have hk2 : 0 < k₂ ^ 2 := sq_pos_of_ne_zero hk₂
    have h1 : t * u / k₁ ≤ |t| * u / k₁ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self t) hu0) hk₁.le
    have h2 : |t| * u / k₁ ≤ (u / k₂) ^ 2 / 2 := by
      rw [div_le_div_iff₀ hk₁ (two_pos : (0 : ℝ) < 2)]
      have hmul : 2 * |t| * k₂ ^ 2 ≤ u * k₁ := (div_le_iff₀ hk₁).mp hut2
      calc
        |t| * u * 2 = u * (2 * |t| * k₂ ^ 2) / k₂ ^ 2 := by field_simp
        _ ≤ u * (u * k₁) / k₂ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hu0) hk2.le
        _ = (u / k₂) ^ 2 * k₁ := by ring
    linarith
  exact inv_anti₀ (by positivity)
    (by linarith [Real.exp_le_one_iff.mpr hneg1, Real.exp_le_one_iff.mpr hneg2])

/-- Because the un-truncated Gaussian perturbation integrand is not integrable on $\mathbb{R}$,
its Bochner integral over $\mathbb{R}$ vanishes identically, so the full-line difference
against the unperturbed integral behaves as $-\frac{I(k_1)}{t}$ and is not $O(t^{-4})$ as
$t \to \infty$. -/
theorem not_isBigO_balancePerturb_univ {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    ¬ ((fun t : ℝ ↦
      (∫ u : ℝ, (Real.exp (-u ^ 2 / 2 - t * u) +
        Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hC
  have hIpos : 0 < balanceIntegral k₁ := balanceIntegral_pos hk₁
  let t : ℝ := max (max T 1)
    (2 * (|C| + |balancePerturbCoeff k₁ k₂| + 1) / balanceIntegral k₁)
  have htT : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht0 : 0 < t := by linarith
  have h1 : (∫ u : ℝ, (Real.exp (-u ^ 2 / 2 - t * u) +
      Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) = 0 :=
    integral_undef (not_integrable_balancePerturb_integrand hk₁ hk₂ t)
  have h2 : (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) =
      balanceIntegral k₁ / t := by
    rw [balanceIntegral_eq_integral_exp]
    have hcomp := Measure.integral_comp_div
      (fun w : ℝ ↦ (Real.exp (-w) + Real.exp (w / k₁))⁻¹) t⁻¹
    rw [abs_of_pos (inv_pos.mpr ht0), smul_eq_mul] at hcomp
    have heq : (∫ x : ℝ, (Real.exp (-(x / t⁻¹)) + Real.exp ((x / t⁻¹) / k₁))⁻¹) =
        ∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹ :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only
        rw [show -(u / t⁻¹) = -u * t by field_simp,
          show u / t⁻¹ / k₁ = t * u / k₁ by field_simp])
    rw [← heq, hcomp]; field_simp
  have hbound := hT t htT
  rw [h1, h2, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show t ^ (-4 : ℝ) = (t ^ 4)⁻¹ by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
    at hbound
  have hmul : |balanceIntegral k₁ * t ^ 3 + balancePerturbCoeff k₁ k₂ * t| ≤ C := by
    have hle := (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ t ^ 4)).trans_eq
      (by field_simp)
    rw [← abs_of_pos (by positivity : 0 < t ^ 4), ← abs_mul] at hle
    simpa only [show (0 - balanceIntegral k₁ / t - balancePerturbCoeff k₁ k₂ / t ^ 3) * t ^ 4 =
      -(balanceIntegral k₁ * t ^ 3 + balancePerturbCoeff k₁ k₂ * t) by field_simp; ring,
      abs_neg] using hle
  have htri : balanceIntegral k₁ * t ^ 3 - |balancePerturbCoeff k₁ k₂| * t ≤
      |balanceIntegral k₁ * t ^ 3 + balancePerturbCoeff k₁ k₂ * t| := by
    have h2' := abs_add_le (balanceIntegral k₁ * t ^ 3 + balancePerturbCoeff k₁ k₂ * t)
      (-(balancePerturbCoeff k₁ k₂ * t))
    rw [add_neg_cancel_right, abs_neg, abs_of_pos (by positivity), abs_mul,
      abs_of_pos ht0] at h2'
    linarith
  have ht_mul : 2 * (|C| + |balancePerturbCoeff k₁ k₂| + 1) ≤ balanceIntegral k₁ * t := by
    have hmax := le_max_right (max T 1)
      (2 * (|C| + |balancePerturbCoeff k₁ k₂| + 1) / balanceIntegral k₁)
    rw [div_le_iff₀ hIpos] at hmax
    change 2 * (|C| + |balancePerturbCoeff k₁ k₂| + 1) ≤ t * balanceIntegral k₁ at hmax
    linarith
  have ht3 : 2 * (|C| * t) + 2 * (|balancePerturbCoeff k₁ k₂| * t) + 2 * t ≤
      balanceIntegral k₁ * t ^ 3 := by
    calc
      2 * (|C| * t) + 2 * (|balancePerturbCoeff k₁ k₂| * t) + 2 * t
        = 2 * (|C| + |balancePerturbCoeff k₁ k₂| + 1) * t := by ring
      _ ≤ (balanceIntegral k₁ * t) * t := mul_le_mul_of_nonneg_right ht_mul ht0.le
      _ = balanceIntegral k₁ * t * t * 1 := (mul_one _).symm
      _ ≤ balanceIntegral k₁ * t * t * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = balanceIntegral k₁ * t ^ 3 := by ring
  have hCt : C ≤ |C| * t := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) ht1)
  linarith [mul_nonneg (abs_nonneg C) ht0.le,
    mul_nonneg (abs_nonneg (balancePerturbCoeff k₁ k₂)) ht0.le]

private lemma exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (t - (1 - Real.exp (-t))) (interior (Set.Ici (0 : ℝ))) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).div_const 2).sub
      (((hasDerivAt_id t).neg.exp.sub_const 1).add (hasDerivAt_id t))).congr_deriv
      (by simp only [id_eq, Pi.neg_apply]; ring) |>.hasDerivWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hderiv fun t _ ↦ by
      linarith [Real.add_one_le_exp (-t)]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0)] at hle
  linarith

private lemma abs_inv_exp_perturb_sub_le {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |(a * Real.exp (-α) + b * Real.exp (-β))⁻¹ - (a + b)⁻¹ -
        (a * α + b * β) / (a + b) ^ 2| ≤
      (1 / (2 * (a + b)) + 2 / (a * Real.exp (-α) + b * Real.exp (-β))) *
        (α ^ 2 + β ^ 2) := by
  set D0 : ℝ := a + b
  set D1 : ℝ := a * Real.exp (-α) + b * Real.exp (-β)
  have hD0 : 0 < D0 := by positivity
  have hD1 : 0 < D1 := by positivity
  have halg : D1⁻¹ - D0⁻¹ - (a * α + b * β) / D0 ^ 2 =
      (a * (1 - Real.exp (-α) - α) + b * (1 - Real.exp (-β) - β)) / D0 ^ 2 +
        (a * (1 - Real.exp (-α)) + b * (1 - Real.exp (-β))) ^ 2 / (D1 * D0 ^ 2) := by
    simp only [D0, D1]; field_simp; ring
  have h1α : |1 - Real.exp (-α) - α| ≤ α ^ 2 / 2 := by
    rw [show 1 - Real.exp (-α) - α = -(Real.exp (-α) - (1 - α)) by ring, abs_neg,
      abs_of_nonneg (by linarith [Real.add_one_le_exp (-α)])]
    exact exp_neg_sub_one_add_le hα
  have h1β : |1 - Real.exp (-β) - β| ≤ β ^ 2 / 2 := by
    rw [show 1 - Real.exp (-β) - β = -(Real.exp (-β) - (1 - β)) by ring, abs_neg,
      abs_of_nonneg (by linarith [Real.add_one_le_exp (-β)])]
    exact exp_neg_sub_one_add_le hβ
  have haD : a ≤ D0 := le_add_of_nonneg_right hb.le
  have hbD : b ≤ D0 := le_add_of_nonneg_left ha.le
  have hterm1 : |(a * (1 - Real.exp (-α) - α) + b * (1 - Real.exp (-β) - β)) / D0 ^ 2| ≤
      (α ^ 2 + β ^ 2) / (2 * D0) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hD0)]
    have hnum : |a * (1 - Real.exp (-α) - α) + b * (1 - Real.exp (-β) - β)| ≤
        D0 * (α ^ 2 + β ^ 2) / 2 := by
      calc
        |a * (1 - Real.exp (-α) - α) + b * (1 - Real.exp (-β) - β)|
          ≤ a * |1 - Real.exp (-α) - α| + b * |1 - Real.exp (-β) - β| := by
            simpa [abs_mul, abs_of_pos ha, abs_of_pos hb] using
              abs_add_le (a * (1 - Real.exp (-α) - α)) (b * (1 - Real.exp (-β) - β))
        _ ≤ D0 * (α ^ 2 / 2) + D0 * (β ^ 2 / 2) := by gcongr
        _ = D0 * (α ^ 2 + β ^ 2) / 2 := by ring
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg D0)).trans_eq (by field_simp)
  have hterm2 : |(a * (1 - Real.exp (-α)) + b * (1 - Real.exp (-β))) ^ 2 / (D1 * D0 ^ 2)| ≤
      2 * (α ^ 2 + β ^ 2) / D1 := by
    have h1a0 : 0 ≤ 1 - Real.exp (-α) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα)]
    have h1b0 : 0 ≤ 1 - Real.exp (-β) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)]
    have h1a1 : 1 - Real.exp (-α) ≤ α := by linarith [Real.add_one_le_exp (-α)]
    have h1b1 : 1 - Real.exp (-β) ≤ β := by linarith [Real.add_one_le_exp (-β)]
    have hsum1 : a * (1 - Real.exp (-α)) + b * (1 - Real.exp (-β)) ≤ D0 * (α + β) := by
      linarith [mul_le_mul haD h1a1 h1a0 hD0.le, mul_le_mul hbD h1b1 h1b0 hD0.le]
    have hsq : (a * (1 - Real.exp (-α)) + b * (1 - Real.exp (-β))) ^ 2 ≤
        2 * D0 ^ 2 * (α ^ 2 + β ^ 2) := by
      have hsq1 := pow_le_pow_left₀ (by positivity) hsum1 2
      have hsq2 : (α + β) ^ 2 ≤ 2 * (α ^ 2 + β ^ 2) := by nlinarith [sq_nonneg (α - β)]
      rw [mul_pow] at hsq1; nlinarith [sq_nonneg D0]
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by field_simp)
  rw [halg]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma perturb_rem_on_Ioc {k₁ k₂ a₀ b₀ M t w : ℝ}
    (hk₁ : 0 < k₁) (hk₁M : k₁ ≤ M) (hM : 1 ≤ M) (hk₂ : k₂ ≠ 0)
    (ha₁ : a₀ ≤ 1) (hb₁ : b₀ ≤ k₂ ^ 2 / k₁) (ht : 0 < t)
    (hw : w ∈ Set.Ioc (-a₀ * t ^ 2) (b₀ * t ^ 2)) :
    |(Real.exp (-w - w ^ 2 / (2 * t ^ 2)) +
        Real.exp (w / k₁ - w ^ 2 / (2 * k₂ ^ 2 * t ^ 2)))⁻¹ -
      (Real.exp (-w) + Real.exp (w / k₁))⁻¹ -
      (1 / (2 * t ^ 2)) * (w ^ 2 * (Real.exp (-w) + k₂⁻¹ ^ 2 * Real.exp (w / k₁)) /
        (Real.exp (-w) + Real.exp (w / k₁)) ^ 2)| ≤
      (5 * (1 + k₂⁻¹ ^ 4) / 8) * (|w| ^ 4 * Real.exp (-((1 / (2 * M)) * |w|))) / t ^ 4 := by
  have hk2_pos : 0 < k₂ ^ 2 := sq_pos_of_ne_zero hk₂
  let α : ℝ := w ^ 2 / (2 * t ^ 2)
  let β : ℝ := w ^ 2 / (2 * k₂ ^ 2 * t ^ 2)
  let c : ℝ := 1 / (2 * M)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hpert := abs_inv_exp_perturb_sub_le (Real.exp_pos (-w)) (Real.exp_pos (w / k₁)) hα hβ
  have hD1_ge : Real.exp (c * |w|) ≤
      Real.exp (-w) * Real.exp (-α) + Real.exp (w / k₁) * Real.exp (-β) := by
    rw [← Real.exp_add, ← Real.exp_add]
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
      have hw_ub : w ≤ k₂ ^ 2 * t ^ 2 / k₁ :=
        (hw.2.trans (mul_le_mul_of_nonneg_right hb₁ (sq_nonneg t))).trans_eq (by ring)
      have hwk : w * k₁ ≤ k₂ ^ 2 * t ^ 2 := (le_div_iff₀ hk₁).mp hw_ub
      have hβ_le : β ≤ w / (2 * k₁) := by
        simp only [β]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          w ^ 2 * (2 * k₁) = 2 * w * (w * k₁) := by ring
          _ ≤ 2 * w * (k₂ ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hwk (by linarith)
          _ = w * (2 * k₂ ^ 2 * t ^ 2) := by ring
      have hc1 : c * w ≤ w / (2 * k₁) := by
        rw [show c * w = w / (2 * M) by simp only [c]; ring]
        exact div_le_div_of_nonneg_left hw0 (by positivity) (by linarith)
      have hhalf : w / (2 * k₁) ≤ w / k₁ + -β := by
        rw [show w / k₁ + -β = w / (2 * k₁) + (w / (2 * k₁) - β) by ring]
        linarith
      have hexp_pos : (0 : ℝ) < Real.exp (-w + -α) := Real.exp_pos _
      linarith [Real.exp_le_exp.mpr (hc1.trans hhalf)]
    · rw [abs_of_nonpos hw0]
      have hw_lb : -t ^ 2 ≤ w := by
        have h1 := mul_le_mul_of_nonneg_right (neg_le_neg ha₁) (sq_nonneg t)
        linarith [hw.1]
      have hα_le : α ≤ -w / 2 := by
        simp only [α]; rw [div_le_div_iff₀ (by positivity) (two_pos : (0 : ℝ) < 2)]; nlinarith
      have hc1 : c * (-w) ≤ -w / 2 := by
        rw [show c * (-w) = (-w) / (2 * M) by simp only [c]; ring]
        exact div_le_div_of_nonneg_left (neg_nonneg.mpr hw0) (two_pos : (0 : ℝ) < 2) (by linarith)
      have hexp2 : c * (-w) ≤ -w + -α := by linarith
      have hexp_pos : (0 : ℝ) < Real.exp (w / k₁ + -β : ℝ) := Real.exp_pos _
      linarith [Real.exp_le_exp.mpr hexp2]
  have hD0_ge : Real.exp (c * |w|) ≤ Real.exp (-w) + Real.exp (w / k₁) := by
    have h1 := mul_le_of_le_one_right (Real.exp_pos (-w)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα))
    have h2 := mul_le_of_le_one_right (Real.exp_pos (w / k₁)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ))
    linarith
  have hinv1 : (Real.exp (-w) * Real.exp (-α) + Real.exp (w / k₁) * Real.exp (-β))⁻¹ ≤
      Real.exp (-(c * |w|)) := by
    rw [Real.exp_neg (c * |w|)]
    exact inv_anti₀ (Real.exp_pos _) hD1_ge
  have hinv0 : (Real.exp (-w) + Real.exp (w / k₁))⁻¹ ≤ Real.exp (-(c * |w|)) := by
    rw [Real.exp_neg (c * |w|)]; exact inv_anti₀ (Real.exp_pos _) hD0_ge
  have hpref : 1 / (2 * (Real.exp (-w) + Real.exp (w / k₁))) +
      2 / (Real.exp (-w) * Real.exp (-α) + Real.exp (w / k₁) * Real.exp (-β)) ≤
      (5 / 2) * Real.exp (-(c * |w|)) := by
    rw [one_div, mul_inv, div_eq_mul_inv 2]; linarith
  have hsq_sum : α ^ 2 + β ^ 2 = ((1 + k₂⁻¹ ^ 4) / 4) * |w| ^ 4 / t ^ 4 := by
    simp only [α, β]; rw [show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]; field_simp; ring
  have hFt_eq : Real.exp (-w - w ^ 2 / (2 * t ^ 2)) +
      Real.exp (w / k₁ - w ^ 2 / (2 * k₂ ^ 2 * t ^ 2)) =
      Real.exp (-w) * Real.exp (-α) + Real.exp (w / k₁) * Real.exp (-β) := by
    simp only [α, β, ← Real.exp_add]; ring_nf
  have hP_eq : (1 / (2 * t ^ 2)) * (w ^ 2 * (Real.exp (-w) + k₂⁻¹ ^ 2 * Real.exp (w / k₁)) /
      (Real.exp (-w) + Real.exp (w / k₁)) ^ 2) =
      (Real.exp (-w) * α + Real.exp (w / k₁) * β) / (Real.exp (-w) + Real.exp (w / k₁)) ^ 2 := by
    simp only [α, β]; ring
  rw [hFt_eq, hP_eq]
  exact hpert.trans ((mul_le_mul hpref hsq_sum.le (by positivity) (by positivity)).trans_eq
    (by ring))

private lemma norm_integral_compl_Ioc_le {f : ℝ → ℝ} {a b C c : ℝ} {n k : ℕ}
    (hf : Integrable f volume) (hc : 0 < c) (hC : 0 ≤ C)
    (hf_le : ∀ w, ‖f w‖ ≤ C * |w| ^ n * Real.exp (-(c * |w|)))
    {M : ℝ} (hM : 0 < M) (hcompl : ∀ w ∈ (Set.Ioc a b)ᶜ, M ≤ |w|) :
    ‖∫ w in (Set.Ioc a b)ᶜ, f w‖ ≤
      C * (∫ w : ℝ, |w| ^ (n + k) * Real.exp (-(c * |w|))) / M ^ k := by
  have hint : Integrable
      (fun w : ℝ ↦ C * |w| ^ (n + k) * Real.exp (-(c * |w|)) / M ^ k) volume :=
    (((integrable_abs_pow_mul_exp_neg_mul_abs (n + k) hc).const_mul C).congr
      (ae_of_all _ fun w ↦ by ring)).div_const (M ^ k)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hf.integrableOn.norm
    hint.integrableOn measurableSet_Ioc.compl fun w hw ↦ ?_).trans
    ((setIntegral_le_integral hint (ae_of_all _ fun w ↦ by positivity)).trans_eq ?_))
  · have h1 : 1 ≤ |w| ^ k / M ^ k :=
      (one_le_div (pow_pos hM k)).mpr (pow_le_pow_left₀ hM.le (hcompl w hw) k)
    calc
      ‖f w‖ ≤ C * |w| ^ n * Real.exp (-(c * |w|)) * 1 := by rw [mul_one]; exact hf_le w
      _ ≤ C * |w| ^ n * Real.exp (-(c * |w|)) * (|w| ^ k / M ^ k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * |w| ^ (n + k) * Real.exp (-(c * |w|)) / M ^ k := by rw [pow_add]; ring
  · rw [integral_div]; congr 1; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)

private lemma abs_balancePerturb_sub_le {k₁ k₂ a₀ b₀ M m t : ℝ}
    (hk₁ : 0 < k₁) (hk₁M : k₁ ≤ M) (hM : 1 ≤ M) (hk₂ : k₂ ≠ 0)
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ k₂ ^ 2 / k₁)
    (hm : 0 < m) (hma : m ≤ a₀) (hmb : m ≤ b₀) (ht : 1 ≤ t) :
    |(∫ u in (-a₀ * t)..(b₀ * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3| ≤
      ((5 * (1 + k₂⁻¹ ^ 4) / 8) *
          (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * M)) * |w|))) +
        (∫ w : ℝ, |w| ^ 3 * Real.exp (-((1 / (2 * M)) * |w|))) / m ^ 3 +
        (1 + k₂⁻¹ ^ 2) *
          (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * M)) * |w|))) / (2 * m ^ 2)) / t ^ 5 := by
  have ht0 : 0 < t := by linarith
  let Ft : ℝ → ℝ := fun w ↦
    (Real.exp (-w - w ^ 2 / (2 * t ^ 2)) + Real.exp (w / k₁ - w ^ 2 / (2 * k₂ ^ 2 * t ^ 2)))⁻¹
  let F0 : ℝ → ℝ := fun w ↦ (Real.exp (-w) + Real.exp (w / k₁))⁻¹
  let P : ℝ → ℝ := fun w ↦
    w ^ 2 * (Real.exp (-w) + k₂⁻¹ ^ 2 * Real.exp (w / k₁)) /
      (Real.exp (-w) + Real.exp (w / k₁)) ^ 2
  let c : ℝ := 1 / (2 * M)
  have hc : 0 < c := by positivity
  let s : Set ℝ := Set.Ioc (-a₀ * t ^ 2) (b₀ * t ^ 2)
  have hs_le : -a₀ * t ^ 2 ≤ b₀ * t ^ 2 :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha₀.le) (sq_nonneg t)).trans
      (mul_nonneg hb₀.le (sq_nonneg t))
  have hF0_exp : ∀ w : ℝ, F0 w ≤ Real.exp (-(c * |w|)) :=
    sum_exp_inv_le_exp_neg_mul_abs hk₁ hk₁M hM
  have hF0_int : Integrable F0 volume :=
    (integrable_abs_pow_mul_exp_neg_mul_abs 0 hc).mono' (by fun_prop) (ae_of_all _ fun w ↦ by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ F0 w)] using hF0_exp w)
  have hP_le : ∀ w : ℝ, P w ≤ (1 + k₂⁻¹ ^ 2) * |w| ^ 2 * Real.exp (-(c * |w|)) := fun w ↦ by
    have hden_pos : 0 < Real.exp (-w) + Real.exp (w / k₁) := by positivity
    have hnum : Real.exp (-w) + k₂⁻¹ ^ 2 * Real.exp (w / k₁) ≤
        (1 + k₂⁻¹ ^ 2) * (Real.exp (-w) + Real.exp (w / k₁)) := by
      linarith [le_mul_of_one_le_left (Real.exp_pos (-w)).le
        (by linarith [sq_nonneg k₂⁻¹] : 1 ≤ 1 + k₂⁻¹ ^ 2),
        mul_le_mul_of_nonneg_right (by linarith : k₂⁻¹ ^ 2 ≤ 1 + k₂⁻¹ ^ 2)
          (Real.exp_pos (w / k₁)).le]
    have hfrac : P w ≤ (1 + k₂⁻¹ ^ 2) * w ^ 2 * F0 w := by
      simp only [P, F0]; rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      exact (mul_le_mul_of_nonneg_left hnum (sq_nonneg w)).trans_eq (by field_simp)
    rw [← sq_abs w] at hfrac
    exact hfrac.trans (mul_le_mul_of_nonneg_left (hF0_exp w) (by positivity))
  have hP_int : Integrable P volume :=
    ((integrable_abs_pow_mul_exp_neg_mul_abs 2 hc).const_mul (1 + k₂⁻¹ ^ 2)).mono'
      (by fun_prop) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; simpa [mul_assoc] using hP_le w)
  have hFt_int : IntegrableOn Ft s :=
    (Continuous.inv₀ (by fun_prop) fun w ↦ by positivity).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsub1 : (∫ u in (-a₀ * t)..(b₀ * t),
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) =
      t⁻¹ * ∫ w in s, Ft w := by
    have hdiv := intervalIntegral.integral_comp_div
      (fun u : ℝ ↦ (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹)
      ht0.ne' (a := -a₀ * t ^ 2) (b := b₀ * t ^ 2)
    rw [show -a₀ * t ^ 2 / t = -a₀ * t by field_simp,
      show b₀ * t ^ 2 / t = b₀ * t by field_simp, smul_eq_mul] at hdiv
    have hcongr : (∫ w in (-a₀ * t ^ 2)..(b₀ * t ^ 2),
        (Real.exp (-(w / t) ^ 2 / 2 - t * (w / t)) +
          Real.exp (t * (w / t) / k₁ - ((w / t) / k₂) ^ 2 / 2))⁻¹) =
        ∫ w in s, Ft w := by
      rw [intervalIntegral.integral_of_le hs_le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ ?_
      simp only [Ft]
      rw [show -(w / t) ^ 2 / 2 - t * (w / t) = -w - w ^ 2 / (2 * t ^ 2) by field_simp; ring,
        show t * (w / t) / k₁ - (w / t / k₂) ^ 2 / 2 =
          w / k₁ - w ^ 2 / (2 * k₂ ^ 2 * t ^ 2) by field_simp]
    have h1 : t * (∫ u in (-a₀ * t)..(b₀ * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) =
        ∫ w in s, Ft w := hdiv.symm.trans hcongr
    rw [← h1, inv_mul_cancel_left₀ ht0.ne']
  have hsub2 : (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) =
      t⁻¹ * ∫ w : ℝ, F0 w := by
    have hcomp := Measure.integral_comp_div F0 t⁻¹
    rw [abs_of_pos (inv_pos.mpr ht0), smul_eq_mul] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [F0]
    rw [show -(u / t⁻¹) = -u * t by field_simp,
      show u / t⁻¹ / k₁ = t * u / k₁ by field_simp]
  have hsub3 : balancePerturbCoeff k₁ k₂ / t ^ 3 =
      t⁻¹ * ((1 / (2 * t ^ 2)) * ∫ w : ℝ, P w) := by
    rw [balancePerturbCoeff_eq_integral_exp hk₁]; simp only [P]; ring
  have hdecomp : (∫ w in s, Ft w) - (∫ w : ℝ, F0 w) - (1 / (2 * t ^ 2)) * (∫ w : ℝ, P w) =
      (∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)) -
        (∫ w in sᶜ, F0 w) - (1 / (2 * t ^ 2)) * (∫ w in sᶜ, P w) := by
    have hF0_s : (∫ w : ℝ, F0 w) = (∫ w in s, F0 w) + ∫ w in sᶜ, F0 w :=
      (MeasureTheory.integral_add_compl measurableSet_Ioc hF0_int).symm
    have hP_s : (∫ w : ℝ, P w) = (∫ w in s, P w) + ∫ w in sᶜ, P w :=
      (MeasureTheory.integral_add_compl measurableSet_Ioc hP_int).symm
    have h1 : (∫ w in s, (Ft w - F0 w) - (1 / (2 * t ^ 2)) * P w) =
        (∫ w in s, Ft w - F0 w) - ∫ w in s, (1 / (2 * t ^ 2)) * P w :=
      integral_sub (hFt_int.sub hF0_int.integrableOn) (hP_int.integrableOn.const_mul _)
    have h2 : (∫ w in s, Ft w - F0 w) = (∫ w in s, Ft w) - ∫ w in s, F0 w :=
      integral_sub hFt_int hF0_int.integrableOn
    rw [h1, h2, integral_const_mul, hF0_s, hP_s]; ring
  have hsc_lb : ∀ w ∈ sᶜ, m * t ^ 2 ≤ |w| := fun w hw ↦ by
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le] at hw
    rcases le_or_gt w (-a₀ * t ^ 2) with h1 | h1
    · have h2 : -a₀ * t ^ 2 ≤ -m * t ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg hma) (sq_nonneg t)
      exact (by linarith : m * t ^ 2 ≤ -w).trans (neg_le_abs w)
    · exact ((mul_le_mul_of_nonneg_right hmb (sq_nonneg t)).trans (hw h1).le).trans (le_abs_self w)
  have hI4 : ‖∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)‖ ≤
      ((5 * (1 + k₂⁻¹ ^ 4) / 8) *
        (∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|)))) / t ^ 4 := by
    have hint1 : IntegrableOn (fun w ↦ Ft w - F0 w - (1 / (2 * t ^ 2)) * P w) s :=
      (hFt_int.sub hF0_int.integrableOn).sub (hP_int.integrableOn.const_mul _)
    have hint2 : Integrable
        (fun w : ℝ ↦ (5 * (1 + k₂⁻¹ ^ 4) / 8) * (|w| ^ 4 * Real.exp (-(c * |w|))) / t ^ 4)
        volume := ((integrable_abs_pow_mul_exp_neg_mul_abs 4 hc).const_mul _).div_const _
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint1.norm
      hint2.integrableOn measurableSet_Ioc fun w hw ↦ by
        rw [Real.norm_eq_abs]; exact perturb_rem_on_Ioc hk₁ hk₁M hM hk₂ ha₁ hb₁ ht0 hw).trans
      ((setIntegral_le_integral hint2 (ae_of_all _ fun w ↦ by positivity)).trans_eq
        (by rw [integral_div, integral_const_mul])))
  have hI2 : ‖∫ w in sᶜ, F0 w‖ ≤
      (∫ w : ℝ, |w| ^ 3 * Real.exp (-(c * |w|))) / m ^ 3 / t ^ 4 := by
    have h1 := norm_integral_compl_Ioc_le hF0_int hc zero_le_one (n := 0) (k := 3)
      (fun w ↦ by simpa [Real.norm_of_nonneg (by positivity : 0 ≤ F0 w)] using hF0_exp w)
      (by positivity : 0 < m * t ^ 2) hsc_lb
    have ht46 : t ^ 4 ≤ t ^ 6 := by
      calc t ^ 4 = t ^ 4 * 1 := (mul_one _).symm
        _ ≤ t ^ 4 * (t * t) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = t ^ 6 := by ring
    refine h1.trans ?_
    rw [one_mul, zero_add, mul_pow, show (t ^ 2) ^ 3 = t ^ 6 by ring, div_div]
    exact div_le_div_of_nonneg_left (integral_nonneg fun w ↦ by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ht46 (by positivity))
  have hI3 : ‖(1 / (2 * t ^ 2)) * ∫ w in sᶜ, P w‖ ≤
      ((1 + k₂⁻¹ ^ 2) * (∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|))) / (2 * m ^ 2)) / t ^ 4 := by
    have hP_sc := norm_integral_compl_Ioc_le hP_int hc (by positivity : 0 ≤ 1 + k₂⁻¹ ^ 2)
      (n := 2) (k := 2) (fun w ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hP_le w)
      (by positivity : 0 < m * t ^ 2) hsc_lb
    have ht46 : t ^ 4 ≤ t ^ 6 := by
      calc t ^ 4 = t ^ 4 * 1 := (mul_one _).symm
        _ ≤ t ^ 4 * (t * t) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = t ^ 6 := by ring
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hP_sc (by positivity)).trans ?_
    rw [mul_pow, show (t ^ 2) ^ 2 = t ^ 4 by ring]
    have hnum : 0 ≤ (1 + k₂⁻¹ ^ 2) * ∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|)) :=
      mul_nonneg (by positivity) (integral_nonneg fun w ↦ by positivity)
    calc
      1 / (2 * t ^ 2) *
          ((1 + k₂⁻¹ ^ 2) * (∫ w : ℝ, |w| ^ (2 + 2) * Real.exp (-(c * |w|))) /
            (m ^ 2 * t ^ 4))
        = (1 + k₂⁻¹ ^ 2) * (∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|))) / (2 * m ^ 2 * t ^ 6) := by
          ring
      _ ≤ (1 + k₂⁻¹ ^ 2) * (∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|))) / (2 * m ^ 2 * t ^ 4) :=
          div_le_div_of_nonneg_left hnum (by positivity)
            (mul_le_mul_of_nonneg_left ht46 (by positivity))
      _ = ((1 + k₂⁻¹ ^ 2) * (∫ w : ℝ, |w| ^ 4 * Real.exp (-(c * |w|))) / (2 * m ^ 2)) /
            t ^ 4 := by ring
  rw [hsub1, hsub2, hsub3, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht0), hdecomp]
  have htri : ‖(∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)) -
      (∫ w in sᶜ, F0 w) - (1 / (2 * t ^ 2)) * (∫ w in sᶜ, P w)‖ ≤
      ‖∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)‖ +
        ‖∫ w in sᶜ, F0 w‖ + ‖(1 / (2 * t ^ 2)) * ∫ w in sᶜ, P w‖ := by
    linarith [norm_sub_le ((∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)) -
      (∫ w in sᶜ, F0 w)) ((1 / (2 * t ^ 2)) * (∫ w in sᶜ, P w)),
      norm_sub_le (∫ w in s, (Ft w - F0 w - (1 / (2 * t ^ 2)) * P w)) (∫ w in sᶜ, F0 w)]
  rw [Real.norm_eq_abs] at htri
  have hsum := add_le_add (add_le_add hI4 hI2) hI3
  have hmul := mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr ht0.le)
  exact hmul.trans_eq (by simp only [c]; ring)

/-- Second-order perturbation expansion with $O(t^{-5})$ remainder as $t \to \infty$ on any
interior subinterval $[-a t, b t] \subseteq [-t, (k_2^2 / k_1) t]$ ($0 < a \le 1$,
$0 < b \le k_2^2 / k_1$). -/
theorem isBigO_balancePerturb_of_le {k₁ k₂ a b : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hb₀ : 0 < b) (hb₁ : b ≤ k₂ ^ 2 / k₁) :
    (fun t : ℝ ↦
      (∫ u in (-a * t)..(b * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-5 : ℝ) := by
  let M : ℝ := max 1 k₁
  let m : ℝ := min a b
  let C : ℝ := (5 * (1 + k₂⁻¹ ^ 4) / 8) *
      (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * M)) * |w|))) +
    (∫ w : ℝ, |w| ^ 3 * Real.exp (-((1 / (2 * M)) * |w|))) / m ^ 3 +
    (1 + k₂⁻¹ ^ 2) *
      (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * M)) * |w|))) / (2 * m ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have ht0 : 0 < t := by linarith
  have hle := abs_balancePerturb_sub_le hk₁ (le_max_right 1 k₁) (le_max_left 1 k₁) hk₂
    ha₀ ha₁ hb₀ hb₁ (lt_min ha₀ hb₀) (min_le_left a b) (min_le_right a b) ht
  have ht5 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ht5, ← div_eq_mul_inv]
  exact hle

/-- Second-order perturbation expansion with $O(t^{-5})$ remainder as $t \to \infty$ on the
natural balancing interval $[-t, (k_2^2 / k_1) t]$ for fixed $k_1 > 0$ and $k_2 \neq 0$. -/
theorem isBigO_balancePerturb_rpow_neg_five {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    (fun t : ℝ ↦
      (∫ u in (-t)..(t * k₂ ^ 2 / k₁),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-5 : ℝ) := by
  simpa only [neg_one_mul, mul_div_assoc, mul_comm (k₂ ^ 2 / k₁)] using
    isBigO_balancePerturb_of_le hk₁ hk₂ zero_lt_one le_rfl (div_pos (sq_pos_of_ne_zero hk₂) hk₁)
      le_rfl

/-- Second-order perturbation expansion with $O(t^{-4})$ remainder as $t \to \infty$ on the
natural balancing interval $[-t, (k_2^2 / k_1) t]$ for fixed $k_1 > 0$ and $k_2 \neq 0$. -/
theorem isBigO_balancePerturb {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    (fun t : ℝ ↦
      (∫ u in (-t)..(t * k₂ ^ 2 / k₁),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ) := by
  refine (isBigO_balancePerturb_rpow_neg_five hk₁ hk₂).trans ?_
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

/-- Set-integral form on `Set.Icc (-t) (t * k₂ ^ 2 / k₁)` of
`Asymptotics.isBigO_balancePerturb`. -/
theorem isBigO_balancePerturb_Icc {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    (fun t : ℝ ↦
      (∫ u in Set.Icc (-t) (t * k₂ ^ 2 / k₁),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
      balancePerturbCoeff k₁ k₂ / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ) := by
  refine (isBigO_balancePerturb hk₁ hk₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr ht).trans (by positivity)),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
  rcases le_total v u with hvu | huv
  · have h2 : 1 - Real.exp (-(u - v)) ≤ u - v := by linarith [Real.add_one_le_exp (-(u - v))]
    have h3 : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (-(u - v))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), h3, mul_comm (Real.exp u)]
    exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (sub_nonneg.mpr hvu))
  · have h2 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have h3 : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [abs_sub_comm (Real.exp u), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonneg (sub_nonneg.mpr huv), h3, mul_comm (Real.exp v)]
    exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (sub_nonneg.mpr huv))

private lemma rpow_two_add_rpow_div_le {y p : ℝ} (hy : 0 < y) (hp : 3 / 2 ≤ p) :
    (y ^ 2 + y ^ p) / ((1 + y ^ p) * (1 + y ^ 2)) ≤
      6 * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2) := by
  have hden1 : 0 < 1 + y ^ p := by positivity
  have hden2 : 0 < 1 + y ^ 2 := by positivity
  rcases le_total 1 y with hy1 | hy1
  · have h32 : y ^ (3 / 2 : ℝ) ≤ y ^ p := Real.rpow_le_rpow_of_exponent_le hy1 hp
    have h1 : y ^ 2 / ((1 + y ^ p) * (1 + y ^ 2)) ≤ 1 / (1 + y ^ p) := by
      rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden1]; nlinarith
    have h2 : 1 / (1 + y ^ p) ≤ y ^ (1 / 2 : ℝ) / y ^ 2 := by
      rw [div_le_div_iff₀ hden1 (sq_pos_of_pos hy)]
      have hmul : y ^ 2 = y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hy]; norm_num
      calc
        1 * y ^ 2 = y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by rw [one_mul, hmul]
        _ ≤ y ^ (1 / 2 : ℝ) * y ^ p := mul_le_mul_of_nonneg_left h32 (by positivity)
        _ ≤ y ^ (1 / 2 : ℝ) * (1 + y ^ p) := by linarith [Real.rpow_pos_of_pos hy (1 / 2)]
    have h3 : y ^ (1 / 2 : ℝ) / y ^ 2 ≤ 2 * y ^ (1 / 2 : ℝ) / (1 + y ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hy) hden2]
      nlinarith [one_le_pow₀ hy1 (n := 2), Real.rpow_pos_of_pos hy (1 / 2)]
    have h4 : y ^ p / ((1 + y ^ p) * (1 + y ^ 2)) ≤ y ^ (1 / 2 : ℝ) / (1 + y ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden2]
      have h5 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
      have hle : y ^ p ≤ y ^ (1 / 2 : ℝ) * (1 + y ^ p) := by
        nlinarith [le_add_of_nonneg_left zero_le_one (a := y ^ p), Real.rpow_pos_of_pos hy p]
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle hden2.le
    have h5 : 3 * y ^ (1 / 2 : ℝ) / (1 + y ^ 2) ≤ 6 * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2) :=
      div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hy (1 / 2)]) hden2.le
    calc
      (y ^ 2 + y ^ p) / ((1 + y ^ p) * (1 + y ^ 2))
        = y ^ 2 / ((1 + y ^ p) * (1 + y ^ 2)) + y ^ p / ((1 + y ^ p) * (1 + y ^ 2)) :=
          add_div _ _ _
      _ ≤ 2 * y ^ (1 / 2 : ℝ) / (1 + y ^ 2) + y ^ (1 / 2 : ℝ) / (1 + y ^ 2) :=
          add_le_add (h1.trans (h2.trans h3)) h4
      _ = 3 * y ^ (1 / 2 : ℝ) / (1 + y ^ 2) := by ring
      _ ≤ 6 * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2) := h5
  · have h1 : y ^ 2 ≤ 1 := pow_le_one₀ hy.le hy1
    have h2 : y ^ p ≤ 1 := Real.rpow_le_one hy.le hy1 (by linarith)
    have h4 : 1 ≤ (1 + y ^ p) * (1 + y ^ 2) := by
      nlinarith [Real.rpow_pos_of_pos hy p, sq_nonneg y]
    have h5 : (y ^ 2 + y ^ p) / ((1 + y ^ p) * (1 + y ^ 2)) ≤ 2 :=
      div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
    have h6 : 2 ≤ 6 * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2) := by
      rw [le_div_iff₀ hden2]; linarith [Real.rpow_pos_of_pos hy (1 / 2)]
    linarith

private lemma abs_balanceLogSqIntegral_sub_one_le {k₁ : ℝ} (hk_lo : 1 / 2 ≤ k₁)
    (hk_hi : k₁ ≤ 2) :
    |balanceLogSqIntegral k₁ - Real.pi ^ 3 / 8| ≤
      24576 * (∫ y in Set.Ioi (0 : ℝ),
        (y ^ (-3 / 8 : ℝ) + y ^ (1 / 8 : ℝ) + y ^ (3 / 8 : ℝ) + y ^ (7 / 8 : ℝ)) /
          (1 + y ^ 2)) * |k₁ - 1| := by
  have hk₁ : 0 < k₁ := by linarith
  rw [← balanceLogSqIntegral_one, balanceLogSqIntegral_def, balanceLogSqIntegral_def]
  have hint1 : IntegrableOn (fun y : ℝ ↦ Real.log y ^ 2 / (1 + y ^ ((k₁ + 1) / k₁))) (Set.Ioi 0) :=
    integrableOn_balanceLogSqIntegral_aux hk₁
  have hint2 : IntegrableOn (fun y : ℝ ↦ Real.log y ^ 2 / (1 + y ^ (((1 : ℝ) + 1) / 1)))
      (Set.Ioi 0) := integrableOn_balanceLogSqIntegral_aux zero_lt_one
  have hdom_int : IntegrableOn (fun y : ℝ ↦
      (y ^ (-3 / 8 : ℝ) + y ^ (1 / 8 : ℝ) + y ^ (3 / 8 : ℝ) + y ^ (7 / 8 : ℝ)) /
        (1 + y ^ 2)) (Set.Ioi 0) :=
    ((((integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num)
        (by norm_num : (-3 / 8 : ℝ) = 5 / 8 - 1)).add
      (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 9 / 8) (by norm_num)
        (by norm_num : (1 / 8 : ℝ) = 9 / 8 - 1))).add
      (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 11 / 8) (by norm_num)
        (by norm_num : (3 / 8 : ℝ) = 11 / 8 - 1))).add
      (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 15 / 8) (by norm_num)
        (by norm_num : (7 / 8 : ℝ) = 15 / 8 - 1))).congr_fun
      (fun y _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [← integral_sub hint1 hint2]
  calc
    ‖∫ y in Set.Ioi (0 : ℝ),
        (Real.log y ^ 2 / (1 + y ^ ((k₁ + 1) / k₁)) -
          Real.log y ^ 2 / (1 + y ^ (((1 : ℝ) + 1) / 1)))‖
      ≤ ∫ y in Set.Ioi (0 : ℝ),
          ‖Real.log y ^ 2 / (1 + y ^ ((k₁ + 1) / k₁)) -
            Real.log y ^ 2 / (1 + y ^ (((1 : ℝ) + 1) / 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioi (0 : ℝ),
          24576 * |k₁ - 1| *
            ((y ^ (-3 / 8 : ℝ) + y ^ (1 / 8 : ℝ) + y ^ (3 / 8 : ℝ) + y ^ (7 / 8 : ℝ)) /
              (1 + y ^ 2)) := by
        refine setIntegral_mono_on (hint1.sub hint2).norm
          (hdom_int.const_mul (24576 * |k₁ - 1|)) measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rw [Real.norm_eq_abs]
        set p : ℝ := (k₁ + 1) / k₁
        have hp_lo : 3 / 2 ≤ p := by
          rw [show p = 1 + 1 / k₁ by simp only [p]; field_simp]
          linarith [one_div_le_one_div_of_le hk₁ hk_hi]
        have hp_diff : |p - 2| ≤ 2 * |k₁ - 1| := by
          rw [show p - 2 = (1 - k₁) / k₁ by simp only [p]; field_simp; ring,
            abs_div, abs_of_pos hk₁, abs_sub_comm 1 k₁, div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ (by norm_num) (by linarith))
            (abs_nonneg _)).trans_eq (mul_comm _ _)
        rw [show y ^ (((1 : ℝ) + 1) / 1) = y ^ 2 by
          rw [show ((1 : ℝ) + 1) / 1 = (2 : ℝ) by norm_num, Real.rpow_two]]
        have hden1 : 0 < 1 + y ^ p := by positivity
        have hden2 : 0 < 1 + y ^ 2 := by positivity
        rw [show Real.log y ^ 2 / (1 + y ^ p) - Real.log y ^ 2 / (1 + y ^ 2) =
          Real.log y ^ 2 * (y ^ 2 - y ^ p) / ((1 + y ^ p) * (1 + y ^ 2)) by field_simp; ring,
          abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos hden1 hden2)]
        have hyp_diff : |y ^ 2 - y ^ p| ≤ |p - 2| * |Real.log y| * (y ^ 2 + y ^ p) := by
          rw [show y ^ 2 = Real.exp (2 * Real.log y) by
            rw [← Real.rpow_two, Real.rpow_def_of_pos hy, mul_comm],
            show y ^ p = Real.exp (p * Real.log y) by rw [Real.rpow_def_of_pos hy, mul_comm]]
          have hexp := abs_exp_sub_exp_le (2 * Real.log y) (p * Real.log y)
          rwa [show 2 * Real.log y - p * Real.log y = -(p - 2) * Real.log y by ring,
            abs_mul, abs_neg] at hexp
        have hrat := rpow_two_add_rpow_div_le hy hp_lo
        have hlog3 : |Real.log y| ^ 3 ≤ 2048 * (y ^ (-3 / 8 : ℝ) + y ^ (3 / 8 : ℝ)) := by
          have h2 : |Real.log y| ^ 3 ≤ (8 * (y ^ (-1 / 8 : ℝ) + y ^ (1 / 8 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_eight_rpow hy) 3
          have h3 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) :=
            fun u v hu hv ↦ by nlinarith [sq_nonneg (u - v), add_nonneg hu hv]
          have h4 := h3 (y ^ (-1 / 8 : ℝ)) (y ^ (1 / 8 : ℝ)) (by positivity) (by positivity)
          have ha : (y ^ (-1 / 8 : ℝ)) ^ 3 = y ^ (-3 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
          have hb : (y ^ (1 / 8 : ℝ)) ^ 3 = y ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
          rw [ha, hb] at h4; linarith
        have hprod : (y ^ (-3 / 8 : ℝ) + y ^ (3 / 8 : ℝ)) * (1 + y ^ (1 / 2 : ℝ)) =
            y ^ (-3 / 8 : ℝ) + y ^ (1 / 8 : ℝ) + y ^ (3 / 8 : ℝ) + y ^ (7 / 8 : ℝ) := by
          have e1 : y ^ (-3 / 8 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add hy]; norm_num
          have e2 : y ^ (3 / 8 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hy]; norm_num
          ring_nf; rw [e1, e2]; ring
        calc
          |Real.log y| ^ 2 * |y ^ 2 - y ^ p| / ((1 + y ^ p) * (1 + y ^ 2))
            ≤ |Real.log y| ^ 2 * (|p - 2| * |Real.log y| * (y ^ 2 + y ^ p)) /
                ((1 + y ^ p) * (1 + y ^ 2)) := by gcongr
          _ = |p - 2| * |Real.log y| ^ 3 * ((y ^ 2 + y ^ p) / ((1 + y ^ p) * (1 + y ^ 2))) := by
              ring
          _ ≤ (2 * |k₁ - 1|) * (2048 * (y ^ (-3 / 8 : ℝ) + y ^ (3 / 8 : ℝ))) *
                (6 * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2)) := by gcongr
          _ = 24576 * |k₁ - 1| *
                ((y ^ (-3 / 8 : ℝ) + y ^ (3 / 8 : ℝ)) * (1 + y ^ (1 / 2 : ℝ)) / (1 + y ^ 2)) := by
              ring
          _ = _ := by rw [hprod]
    _ = _ := by rw [integral_const_mul]; ring

private lemma tendsto_drifting_one {c : ℝ} {k₁ r : ℝ → ℝ}
    (hk₁ : ∀ᶠ t in Filter.atTop, k₁ t = 1 + c / t ^ 2 + r t)
    (hr : r =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) :
    Tendsto k₁ Filter.atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + c / t ^ 2) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have h2 : Tendsto r Filter.atTop (𝓝 0) :=
    hr.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4))
  simpa using (h1.add h2).congr' (hk₁.mono fun t ht ↦ ht.symm)

/-- Second-order perturbation expansion with $O(t^{-5})$ remainder as $t \to \infty$ on
$[-t, t / k_1(t)]$ when $k_1(t) = 1 + c / t^2 + r(t)$ with $r(t) = O(t^{-4})$ and $k_2 = 1$. -/
theorem isBigO_balancePerturb_drifting_rpow_neg_five {c : ℝ} {k₁ r : ℝ → ℝ}
    (hk₁ : ∀ᶠ t in Filter.atTop, k₁ t = 1 + c / t ^ 2 + r t)
    (hr : r =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) :
    (fun t : ℝ ↦
      (∫ u in (-t)..(t / k₁ t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹) -
      (Real.pi ^ 3 / 16) / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-5 : ℝ) := by
  obtain ⟨Cr, hCr⟩ := Asymptotics.isBigO_iff.mp hr
  have hk₁_lim := tendsto_drifting_one hk₁ hr
  let K0 : ℝ := (5 * (1 + (1 : ℝ)⁻¹ ^ 4) / 8) *
      (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * (2 : ℝ))) * |w|))) +
    (∫ w : ℝ, |w| ^ 3 * Real.exp (-((1 / (2 * (2 : ℝ))) * |w|))) / (1 / 2 : ℝ) ^ 3 +
    (1 + (1 : ℝ)⁻¹ ^ 2) *
      (∫ w : ℝ, |w| ^ 4 * Real.exp (-((1 / (2 * (2 : ℝ))) * |w|))) / (2 * (1 / 2 : ℝ) ^ 2)
  let L0 : ℝ := 12288 * (∫ y in Set.Ioi (0 : ℝ),
    (y ^ (-3 / 8 : ℝ) + y ^ (1 / 8 : ℝ) + y ^ (3 / 8 : ℝ) + y ^ (7 / 8 : ℝ)) / (1 + y ^ 2))
  have hL0 : 0 ≤ L0 :=
    mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ by positivity)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K0 + L0 * (|c| + max Cr 0), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hk₁, hCr,
    hk₁_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hk₁_lim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with t ht1 hkt hrt hk_lo hk_hi
  have ht0 : 0 < t := by linarith
  have hk_pos : 0 < k₁ t := by linarith
  have hinv : 1 / (2 : ℝ) ≤ 1 / k₁ t := one_div_le_one_div_of_le hk_pos hk_hi
  have hmain := abs_balancePerturb_sub_le hk_pos hk_hi (by norm_num : (1 : ℝ) ≤ 2) one_ne_zero
    zero_lt_one le_rfl (one_div_pos.mpr hk_pos) (by rw [one_pow])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by simpa only [one_div] using hinv) ht1
  have hint_eq : (∫ u in (-t)..(t / k₁ t),
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) =
      ∫ u in (-1 * t)..((1 / k₁ t) * t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - (u / 1) ^ 2 / 2))⁻¹ := by
    rw [show -1 * t = -t by ring, show (1 / k₁ t) * t = t / k₁ t by ring]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ by simp)
  have hmain' : |(∫ u in (-t)..(t / k₁ t),
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹) -
      balancePerturbCoeff (k₁ t) 1 / t ^ 3| ≤ K0 / t ^ 5 := by
    rw [hint_eq]; simpa only [K0] using hmain
  have hcoeff : |balancePerturbCoeff (k₁ t) 1 - Real.pi ^ 3 / 16| ≤ L0 * |k₁ t - 1| := by
    rw [balancePerturbCoeff_one_right hk_pos,
      show (1 / 2 : ℝ) * balanceLogSqIntegral (k₁ t) - Real.pi ^ 3 / 16 =
        (1 / 2) * (balanceLogSqIntegral (k₁ t) - Real.pi ^ 3 / 8) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlog := abs_balanceLogSqIntegral_sub_one_le hk_lo hk_hi
    have hL2 : |balanceLogSqIntegral (k₁ t) - Real.pi ^ 3 / 8| ≤ 2 * L0 * |k₁ t - 1| := by
      simp only [L0]; linarith
    linarith
  have ht4 : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  have ht5 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hk_diff : |k₁ t - 1| ≤ (|c| + max Cr 0) / t ^ 2 := by
    rw [hkt, show 1 + c / t ^ 2 + r t - 1 = c / t ^ 2 + r t by ring]
    have hr_bound : |r t| ≤ max Cr 0 / t ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ht4] at hrt
      have h24 : t ^ 2 ≤ t ^ 4 := by
        calc
          t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
          _ ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
          _ = t ^ 4 := by ring
      have hle2 : (t ^ 4)⁻¹ ≤ (t ^ 2)⁻¹ := inv_anti₀ (by positivity) h24
      exact (hrt.trans (mul_le_mul_of_nonneg_right (le_max_left Cr 0) (by positivity))).trans
        ((mul_le_mul_of_nonneg_left hle2 (le_max_right Cr 0)).trans_eq (div_eq_mul_inv _ _))
    calc
      |c / t ^ 2 + r t| ≤ |c / t ^ 2| + |r t| := abs_add_le _ _
      _ ≤ |c| / t ^ 2 + max Cr 0 / t ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos ht0)]; exact add_le_add le_rfl hr_bound
      _ = (|c| + max Cr 0) / t ^ 2 := by ring
  have hcoeff_div : |balancePerturbCoeff (k₁ t) 1 / t ^ 3 - (Real.pi ^ 3 / 16) / t ^ 3| ≤
      L0 * (|c| + max Cr 0) / t ^ 5 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 3)]
    calc
      |balancePerturbCoeff (k₁ t) 1 - Real.pi ^ 3 / 16| / t ^ 3
        ≤ (L0 * |k₁ t - 1|) / t ^ 3 := div_le_div_of_nonneg_right hcoeff (by positivity)
      _ ≤ (L0 * ((|c| + max Cr 0) / t ^ 2)) / t ^ 3 := by gcongr
      _ = L0 * (|c| + max Cr 0) / t ^ 5 := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ht5, ← div_eq_mul_inv]
  have htri := abs_sub_le
    ((∫ u in (-t)..(t / k₁ t),
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹))
    (balancePerturbCoeff (k₁ t) 1 / t ^ 3) ((Real.pi ^ 3 / 16) / t ^ 3)
  exact (htri.trans (add_le_add hmain' hcoeff_div)).trans_eq (by ring)

/-- Second-order perturbation expansion with $O(t^{-4})$ remainder as $t \to \infty$ on
$[-t, t / k_1(t)]$ when $k_1(t) = 1 + c / t^2 + r(t)$ with $r(t) = O(t^{-4})$ and $k_2 = 1$. -/
theorem isBigO_balancePerturb_drifting {c : ℝ} {k₁ r : ℝ → ℝ}
    (hk₁ : ∀ᶠ t in Filter.atTop, k₁ t = 1 + c / t ^ 2 + r t)
    (hr : r =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) :
    (fun t : ℝ ↦
      (∫ u in (-t)..(t / k₁ t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹) -
      (Real.pi ^ 3 / 16) / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ) := by
  refine (isBigO_balancePerturb_drifting_rpow_neg_five hk₁ hr).trans ?_
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

/-- Set-integral form on `Set.Icc (-t) (t / k₁ t)` of
`Asymptotics.isBigO_balancePerturb_drifting`. -/
theorem isBigO_balancePerturb_drifting_Icc {c : ℝ} {k₁ r : ℝ → ℝ}
    (hk₁ : ∀ᶠ t in Filter.atTop, k₁ t = 1 + c / t ^ 2 + r t)
    (hr : r =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) :
    (fun t : ℝ ↦
      (∫ u in Set.Icc (-t) (t / k₁ t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹) -
      (Real.pi ^ 3 / 16) / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ) := by
  have hk₁_lim := tendsto_drifting_one hk₁ hr
  refine (isBigO_balancePerturb_drifting hk₁ hr).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    hk₁_lim.eventually (lt_mem_nhds zero_lt_one)] with t ht hkpos
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr ht).trans (div_nonneg ht hkpos.le)),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Set-integral form on `Set.Icc (-t) (t / k₁ t)` of
`Asymptotics.isBigO_balancePerturb_drifting_rpow_neg_five`. -/
theorem isBigO_balancePerturb_drifting_Icc_rpow_neg_five {c : ℝ} {k₁ r : ℝ → ℝ}
    (hk₁ : ∀ᶠ t in Filter.atTop, k₁ t = 1 + c / t ^ 2 + r t)
    (hr : r =O[Filter.atTop] fun t : ℝ ↦ t ^ (-4 : ℝ)) :
    (fun t : ℝ ↦
      (∫ u in Set.Icc (-t) (t / k₁ t),
        (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ t - u ^ 2 / 2))⁻¹) -
      (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁ t))⁻¹) -
      (Real.pi ^ 3 / 16) / t ^ 3) =O[Filter.atTop] fun t : ℝ ↦ t ^ (-5 : ℝ) := by
  have hk₁_lim := tendsto_drifting_one hk₁ hr
  refine (isBigO_balancePerturb_drifting_rpow_neg_five hk₁ hr).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    hk₁_lim.eventually (lt_mem_nhds zero_lt_one)] with t ht hkpos
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr ht).trans (div_nonneg ht hkpos.le)),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

end Asymptotics

end
