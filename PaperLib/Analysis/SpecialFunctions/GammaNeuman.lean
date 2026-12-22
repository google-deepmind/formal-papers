module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neuman's Two-Sided Exponential Inequalities for the Lower Incomplete Gamma Function

This module establishes Neuman's (2013, Theorem 4.1) sharp two-sided exponential inequalities for
Euler's lower incomplete Gamma function `TauCeti.lowerIncompleteGamma` ($\gamma(a, x)$) for all
shape parameters $a > 0$ and all arguments $x \ge 0$, together with strict inequalities for $x > 0$,
the small-argument asymptotic limit $\gamma(a, x) \sim x^a / a$ as $x \to 0^+$, and boundary
evaluations and counterexample witnesses outside $a > 0, x \ge 0$.

## Main declarations

* `Real.neuman_le_lowerIncompleteGamma`, `Real.neuman_lt_lowerIncompleteGamma`:
  Neuman's lower bound $\frac{x^a}{a}\exp\bigl(-\frac{a x}{a + 1}\bigr) \le \gamma(a, x)$ (strict
  for $x > 0$).
* `Real.lowerIncompleteGamma_le_neuman`, `Real.lowerIncompleteGamma_lt_neuman`:
  Neuman's upper bound $\gamma(a, x) \le \frac{x^a}{a(a + 1)}(1 + a e^{-x})$ (strict for $x > 0$).
* `Real.lowerIncompleteGamma_two_sided_neuman`: combined two-sided Neuman inequality.
* `Real.tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero`: small-argument asymptotic limit
  $\lim_{x \to 0^+} \gamma(a, x) / (x^a / a) = 1$.
* `Real.neuman_bound_witness_one`, `Real.not_neuman_le_lowerIncompleteGamma_neg_right`:
  concrete evaluation and negative-argument failure witnesses.

## References

* Hans Kersting, Antonio Orvieto, Frank Proske, Aurelien Lucchi, *Mean first exit times of
  Ornstein-Uhlenbeck processes in high-dimensional spaces*, arXiv:2208.04029 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology Interval

namespace Real

section NeumanInequalities

private lemma integral_rpow_sub_one_unit {a : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) = 1 / a := by
  have hi : (-1 : ℝ) < a - 1 := by linarith
  rw [integral_rpow (Or.inl hi), sub_add_cancel, Real.one_rpow, Real.zero_rpow ha.ne', sub_zero]

private lemma integral_rpow_unit {a : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..1, u ^ a = 1 / (a + 1) := by
  have hi : (-1 : ℝ) < a := by linarith
  have hne : a + 1 ≠ 0 := by linarith [ha]
  rw [integral_rpow (Or.inl hi), Real.one_rpow, Real.zero_rpow hne, sub_zero]

private lemma lowerIncompleteGamma_eq_rpow_mul_unit_integral {a x : ℝ} (_ha : 0 < a) (hx : 0 < x) :
    lowerIncompleteGamma a x = x ^ a * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * Real.exp (-x * u) := by
  rw [lowerIncompleteGamma_eq_integral hx.le]
  have hscale :
      ∫ u in (0 : ℝ)..1, (x * u) ^ (a - 1) * Real.exp (-(x * u)) =
        x⁻¹ * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t) := by
    simpa only [mul_zero, mul_one, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (fun t ↦ t ^ (a - 1) * Real.exp (-t)) hx.ne'
        (a := 0) (b := 1))
  have hint_eq :
      ∫ u in (0 : ℝ)..1, (x * u) ^ (a - 1) * Real.exp (-(x * u)) =
        x ^ (a - 1) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * Real.exp (-x * u) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [Real.mul_rpow hx.le hu.1.le, neg_mul, mul_assoc]
  rw [hint_eq] at hscale
  have hI : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t) =
      x * (x ^ (a - 1) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * Real.exp (-x * u)) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  rw [hI, ← mul_assoc, mul_comm x (x ^ (a - 1)), ← Real.rpow_add_one hx.ne', sub_add_cancel]

private noncomputable def neumanLowerKernel (a x u : ℝ) : ℝ :=
  Real.exp (-x * (a / (a + 1))) * (u ^ (a - 1) * (1 - x * (u - a / (a + 1))))

private lemma intervalIntegrable_neumanLowerKernel {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntervalIntegrable (neumanLowerKernel a x) volume 0 1 := by
  let μ : ℝ := a / (a + 1)
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 + x * μ) * u ^ (a - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ x * u ^ a) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((h1.sub h2).const_mul (Real.exp (-x * μ)))).congr_fun ?_ measurableSet_Ioc
  intro u hu
  dsimp only [neumanLowerKernel, μ]
  have hpow : u ^ a = u * u ^ (a - 1) := by
    have h := Real.rpow_one_add' hu.1.le (by linarith : 1 + (a - 1) ≠ 0)
    rwa [add_sub_cancel] at h
  rw [hpow]; ring

private lemma integral_neumanLowerKernel {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ u in (0 : ℝ)..1, neumanLowerKernel a x u = Real.exp (-x * (a / (a + 1))) * (1 / a) := by
  let μ : ℝ := a / (a + 1)
  have heq : EqOn (neumanLowerKernel a x)
      (fun u ↦ Real.exp (-x * μ) * ((1 + x * μ) * u ^ (a - 1) - x * u ^ a)) (Ioc 0 1) := by
    intro u hu
    dsimp only [neumanLowerKernel, μ]
    have hpow : u ^ a = u * u ^ (a - 1) := by
      have h := Real.rpow_one_add' hu.1.le (by linarith : 1 + (a - 1) ≠ 0)
      rwa [add_sub_cancel] at h
    rw [hpow]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_sub_one_unit ha, integral_rpow_unit ha]
  have ha0 : a ≠ 0 := ha.ne'
  have ha1 : a + 1 ≠ 0 := by linarith
  dsimp only [μ]
  field_simp
  ring

private lemma neumanLowerKernel_le {a x u : ℝ} (hu : 0 ≤ u) :
    neumanLowerKernel a x u ≤ u ^ (a - 1) * Real.exp (-x * u) := by
  dsimp only [neumanLowerKernel]
  have hexp :
      Real.exp (-x * (a / (a + 1))) * (1 - x * (u - a / (a + 1))) ≤ Real.exp (-x * u) := by
    have h1 := Real.add_one_le_exp (-x * (u - a / (a + 1)))
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : 1 - x * (u - a / (a + 1)) ≤ Real.exp (-x * (u - a / (a + 1))))
      (Real.exp_pos (-x * (a / (a + 1)))).le
    rwa [← Real.exp_add, show -x * (a / (a + 1)) + -x * (u - a / (a + 1)) = -x * u by ring] at h2
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu (a - 1))
  linarith

/-- **Neuman's lower bound for the lower incomplete Gamma function**: for all $a > 0$ and
$x \ge 0$, $\frac{x^a}{a} \exp\bigl(-\frac{a x}{a + 1}\bigr) \le \gamma(a, x)$. -/
theorem neuman_le_lowerIncompleteGamma {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (x ^ a / a) * Real.exp (-a * x / (a + 1)) ≤ lowerIncompleteGamma a x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow ha.ne']
  rw [lowerIncompleteGamma_eq_rpow_mul_unit_integral ha hx_pos]
  have hg_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-x * u)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).mul_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_le : ∫ u in (0 : ℝ)..1, neumanLowerKernel a x u ≤
      ∫ u in (0 : ℝ)..1, u ^ (a - 1) * Real.exp (-x * u) :=
    intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegrable_neumanLowerKernel ha x) hg_int
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ neumanLowerKernel_le hu.1)
  rw [integral_neumanLowerKernel ha x] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hx_pos.le a)
  refine le_trans ?_ hmul
  rw [show -a * x / (a + 1) = -x * (a / (a + 1)) by ring]
  ring_nf
  exact le_rfl

/-- **Strict Neuman lower bound** for $a > 0$ and $x > 0$:
$\frac{x^a}{a} \exp\bigl(-\frac{a x}{a + 1}\bigr) < \gamma(a, x)$. -/
theorem neuman_lt_lowerIncompleteGamma {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (x ^ a / a) * Real.exp (-a * x / (a + 1)) < lowerIncompleteGamma a x := by
  rw [lowerIncompleteGamma_eq_rpow_mul_unit_integral ha hx]
  let μ : ℝ := a / (a + 1)
  have hμ0 : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ < 1 := by dsimp [μ]; rw [div_lt_one (by linarith)]; linarith
  have hg_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-x * u)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).mul_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hlt_meas : volume.restrict (Ioc (0 : ℝ) 1)
      {u | neumanLowerKernel a x u < u ^ (a - 1) * Real.exp (-x * u)} ≠ 0 := by
    refine mt (measure_mono_null (s := Ioo 0 μ) fun u hu ↦ ?_) ?_
    · have hne : -x * (u - μ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx.ne') (by linarith [hu.2])
      have hexp := mul_lt_mul_of_pos_left
        (by linarith [Real.add_one_lt_exp hne] : 1 - x * (u - μ) < Real.exp (-x * (u - μ)))
        (Real.exp_pos (-x * μ))
      rw [← Real.exp_add, show -x * μ + -x * (u - μ) = -x * u by ring] at hexp
      have hmul := mul_lt_mul_of_pos_left hexp (Real.rpow_pos_of_pos hu.1 (a - 1))
      rw [Set.mem_ofPred_eq]
      dsimp only [neumanLowerKernel, μ]
      simpa only [mul_left_comm] using hmul
    · rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hμ1.le)),
        Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hμ0).ne'
  have hint_lt : ∫ u in (0 : ℝ)..1, neumanLowerKernel a x u <
      ∫ u in (0 : ℝ)..1, u ^ (a - 1) * Real.exp (-x * u) :=
    intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero zero_le_one
      (intervalIntegrable_neumanLowerKernel ha x) hg_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ neumanLowerKernel_le hu.1.le)
      hlt_meas
  rw [integral_neumanLowerKernel ha x] at hint_lt
  have hmul := mul_lt_mul_of_pos_left hint_lt (Real.rpow_pos_of_pos hx a)
  convert hmul using 1
  rw [show -a * x / (a + 1) = -x * (a / (a + 1)) by ring]
  ring

private noncomputable def neumanUpperGap (a x : ℝ) : ℝ :=
  (x ^ a / (a * (a + 1))) * (1 + a * Real.exp (-x)) - lowerIncompleteGamma a x

private lemma continuousOn_neumanUpperGap {a : ℝ} (ha : 0 < a) :
    ContinuousOn (neumanUpperGap a) (Ici 0) := by
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ a) (Ici 0) := fun x _ ↦
    (Real.continuousAt_rpow_const x a (Or.inr ha.le)).continuousWithinAt
  have h1 : ContinuousOn (fun x : ℝ ↦ (x ^ a / (a * (a + 1))) * (1 + a * Real.exp (-x))) (Ici 0) :=
    (hrpow.div_const _).mul
      (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn
  exact h1.sub (continuous_lowerIncompleteGamma a).continuousOn

private lemma hasDerivAt_neumanUpperGap {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (neumanUpperGap a)
      ((x ^ (a - 1) / (a + 1)) * (1 - (1 + x) * Real.exp (-x))) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x := by
    simpa only [mul_one] using Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := a)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + a * Real.exp (-t)) (-a * Real.exp (-x)) x := by
    have h1 := ((hasDerivAt_id x).neg.exp.const_mul a).const_add 1
    exact h1.congr_deriv (by simp)
  have hprod := (hrpow.div_const (a * (a + 1))).mul hexp
  have hdiff := hprod.sub (hasDerivAt_lowerIncompleteGamma ha hx)
  refine hdiff.congr_deriv ?_
  have ha0 : a ≠ 0 := ha.ne'
  have ha1 : a + 1 ≠ 0 := by linarith
  have hxa : x ^ a = x * x ^ (a - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [hxa]
  field_simp
  ring

/-- **Neuman's upper bound for the lower incomplete Gamma function**: for all $a > 0$ and
$x \ge 0$, $\gamma(a, x) \le \frac{x^a}{a(a + 1)} (1 + a e^{-x})$. -/
theorem lowerIncompleteGamma_le_neuman {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    lowerIncompleteGamma a x ≤ (x ^ a / (a * (a + 1))) * (1 + a * Real.exp (-x)) := by
  have hmono : MonotoneOn (neumanUpperGap a) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_neumanUpperGap ha) ?_ ?_
    · rw [interior_Ici]
      intro y hy
      exact (hasDerivAt_neumanUpperGap ha hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hasDerivAt_neumanUpperGap ha hy).deriv]
      have hexp : (1 + y) * Real.exp (-y) ≤ 1 := by
        have h1 := Real.add_one_le_exp y
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : 1 + y ≤ Real.exp y) (Real.exp_pos (-y)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (by linarith))
        (sub_nonneg.mpr hexp)
  have h0 : neumanUpperGap a 0 = 0 := by
    simp [neumanUpperGap, Real.zero_rpow ha.ne']
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [h0] at hle
  exact sub_nonneg.mp hle

/-- **Strict Neuman upper bound** for $a > 0$ and $x > 0$:
$\gamma(a, x) < \frac{x^a}{a(a + 1)} (1 + a e^{-x})$. -/
theorem lowerIncompleteGamma_lt_neuman {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    lowerIncompleteGamma a x < (x ^ a / (a * (a + 1))) * (1 + a * Real.exp (-x)) := by
  have hstrict : StrictMonoOn (neumanUpperGap a) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_neumanUpperGap ha) ?_
    rw [interior_Ici]
    intro y hy
    rw [(hasDerivAt_neumanUpperGap ha hy).deriv]
    have hexp : (1 + y) * Real.exp (-y) < 1 := by
      have h1 := Real.add_one_lt_exp hy.ne'
      have h2 := mul_lt_mul_of_pos_right (by linarith : 1 + y < Real.exp y) (Real.exp_pos (-y))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hy _) (by linarith)) (sub_pos.mpr hexp)
  have h0 : neumanUpperGap a 0 = 0 := by
    simp [neumanUpperGap, Real.zero_rpow ha.ne']
  have hlt := hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  rw [h0] at hlt
  exact sub_pos.mp hlt

/-- **Combined two-sided Neuman inequality** for $a > 0$ and $x \ge 0$:
$\frac{x^a}{a}\exp\bigl(-\frac{a x}{a + 1}\bigr) \le \gamma(a, x) \le
\frac{x^a}{a(a + 1)}(1 + a e^{-x})$. -/
theorem lowerIncompleteGamma_two_sided_neuman {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (x ^ a / a) * Real.exp (-a * x / (a + 1)) ≤ lowerIncompleteGamma a x ∧
      lowerIncompleteGamma a x ≤ (x ^ a / (a * (a + 1))) * (1 + a * Real.exp (-x)) :=
  ⟨neuman_le_lowerIncompleteGamma ha hx, lowerIncompleteGamma_le_neuman ha hx⟩

/-- **Small-argument asymptotic equivalence** for $\gamma(a, x)$ via Neuman's two-sided bounds:
for every $a > 0$, $\lim_{x \to 0^+} \frac{\gamma(a, x)}{x^a / a} = 1$. -/
theorem tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ lowerIncompleteGamma a x / (x ^ a / a)) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ Real.exp (-a * x / (a + 1))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun x : ℝ ↦ Real.exp (-a * x / (a + 1)) := by fun_prop
    have h0 := (hcont.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h0
  have hhi : Tendsto (fun x : ℝ ↦ (1 + a * Real.exp (-x)) / (a + 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun x : ℝ ↦ (1 + a * Real.exp (-x)) / (a + 1) := by fun_prop
    have h0 := (hcont.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hval : ((fun x : ℝ ↦ (1 + a * Real.exp (-x)) / (a + 1)) 0) = 1 := by
      simp only [neg_zero, Real.exp_zero, mul_one]
      rw [add_comm, div_self (by linarith)]
    rwa [hval] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hden : 0 < x ^ a / a := div_pos (Real.rpow_pos_of_pos hx a) ha
    rw [le_div_iff₀ hden]
    exact (neuman_le_lowerIncompleteGamma ha hx.le).trans_eq' (mul_comm _ _)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hden : 0 < x ^ a / a := div_pos (Real.rpow_pos_of_pos hx a) ha
    rw [div_le_iff₀ hden]
    refine (lowerIncompleteGamma_le_neuman ha hx.le).trans_eq ?_
    have ha0 : a ≠ 0 := ha.ne'
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp

/-! ### Concrete witnesses and boundary sharpness -/

/-- Concrete evaluation witness at $a = 1, x = 1$ verifying strict Neuman inequalities:
$e^{-1/2} < \gamma(1, 1) = 1 - e^{-1} < \frac{1 + e^{-1}}{2}$. -/
theorem neuman_bound_witness_one :
    ((1 : ℝ) ^ (1 : ℝ) / 1) * Real.exp (-1 * 1 / (1 + 1)) < lowerIncompleteGamma 1 1 ∧
      lowerIncompleteGamma 1 1 <
        ((1 : ℝ) ^ (1 : ℝ) / (1 * (1 + 1))) * (1 + 1 * Real.exp (-1)) :=
  ⟨neuman_lt_lowerIncompleteGamma zero_lt_one zero_lt_one,
    lowerIncompleteGamma_lt_neuman zero_lt_one zero_lt_one⟩

/-- Negative-argument sharpness witness: for $a = 2$ and $x = -1$, Neuman's lower-bound formula
is strictly positive whereas `TauCeti.lowerIncompleteGamma 2 (-1) = 0`. -/
theorem not_neuman_le_lowerIncompleteGamma_neg_right :
    ¬ ((((-1 : ℝ) ^ (2 : ℝ)) / 2) * Real.exp (-2 * (-1) / (2 + 1)) ≤
        lowerIncompleteGamma 2 (-1)) := by
  rw [lowerIncompleteGamma_eq_zero_of_nonpos_right 2 (by norm_num)]
  have hsq : (-1 : ℝ) ^ (2 : ℝ) = 1 := by
    simpa only [Real.rpow_two] using (by norm_num : (-1 : ℝ) ^ 2 = 1)
  rw [hsq]
  have hpos : 0 < ((1 : ℝ) / 2) * Real.exp (-2 * (-1) / (2 + 1)) := by positivity
  linarith

end NeumanInequalities

end Real

end
