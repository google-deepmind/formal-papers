module

public import PaperLib.Analysis.Complex.ExpPoly.SteinmetzCircle
public import PaperLib.Analysis.Complex.ExpPoly.Classes
public import Mathlib.Analysis.Calculus.LogDeriv

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.RationalFunction
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Complex Exponential Polynomials: Steinmetz Value Distribution Theory

This module specializes Steinmetz's $L^1$ circle asymptotic to complex exponential polynomials on
`ℂ`, deriving asymptotic formulas for Nevanlinna proximity, characteristic, quotient proximity, and
zero-counting functions in terms of the convex-hull circumference of conjugate frequency sets,
together with exact Nevanlinna order equality, the little-$o$ logarithmic derivative bound, product
support-function additivity, and Steinmetz's duality criterion.

## Main declarations

* `Complex.isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe`:
  specialization of Steinmetz's $L^1$ circle asymptotic to nonzero `f ∈ Exp_q` using
  `Complex.conjExpFreqSet q f`.
* `Complex.isLittleO_proximity_sub_convexHullCircumference_mul_pow`,
  `Complex.isLittleO_characteristic_sub_convexHullCircumference_mul_pow`,
  `Complex.proximity_div_sub_convexHullCircumference_isLittleO_pow`,
  `Complex.logCounting_zero_sub_convexHullCircumference_isLittleO_pow`: Steinmetz asymptotic
  formulas for `proximity`, `characteristic`, quotients `f / g`, and `logCounting f 0`.
* `Complex.nevanlinnaOrder_eq_exactExpOrder`, `Complex.isLittleO_log_characteristic_iff`,
  `Complex.isLittleO_proximity_logDeriv_characteristic`: exact equality of Nevanlinna order and
  exact exponential order, logarithmic-growth equivalence, and the little-$o$ logarithmic
  derivative asymptotic `m(r, f' / f) = o(T(r, f))`.
* `Complex.expSupportFun_conjExpFreqSet_mul`,
  `Complex.areDualExpPoly_of_proximity_mul_logDeriv_isLittleO`: support-function additivity for
  products and Steinmetz duality extraction from `m(r, A * (f' / f)) = o(r ^ q)`.
* `Complex.nevanlinnaOrder_cexp_add_cexp_neg`,
  `Complex.not_isLittleO_log_characteristic_polynomial_eval`: concrete order and growth witnesses.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Complex

/-! ### Private Analytic and Integral Helpers -/

private lemma mul_ne_zero_of_differentiable {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : (fun z ↦ f z * g z) ≠ 0 := by
  intro hprod
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  exact hg0 (funext fun z ↦
    (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) ((hf.continuous.continuousAt.eventually_ne hz₀).mono
        fun w hw ↦ (mul_eq_zero.mp (congr_fun hprod w)).resolve_left hw) (Set.mem_univ z))

private lemma rpow_isLittleO_pow {τ : ℝ} {q : ℕ} (hτq : τ < q) :
    (fun r : ℝ ↦ r ^ τ) =o[atTop] fun r : ℝ ↦ r ^ q := by
  refine isLittleO_of_tendsto'
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact absurd h0 (pow_pos hr q).ne')
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hτq)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← Real.rpow_natCast r q, ← Real.rpow_sub hr, neg_sub]

private lemma isLittleO_const_rpow {q : ℕ} (hq : 1 ≤ q) (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun r : ℝ ↦ r ^ q :=
  isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop (by omega))))

private lemma norm_mul_cexp_neg_arg_mul_I (v : ℂ) :
    v * Complex.exp ((-v.arg : ℝ) * Complex.I) = (‖v‖ : ℂ) := by
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
  rw [mul_assoc, ← Complex.exp_add]
  have h0 : (v.arg : ℂ) * Complex.I + (-v.arg : ℝ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, mul_one]

private lemma countable_setOf_re_mul_cexp_eq_zero_one {v : ℂ} (hv : v ≠ 0) :
    ({θ : ℝ | (v * Complex.exp ((θ : ℂ) * Complex.I)).re = 0}).Countable := by
  refine (Set.countable_range fun k : ℤ ↦ (2 * (k : ℝ) + 1) * Real.pi / 2 - v.arg).mono ?_
  intro θ hθ
  simp only [Set.mem_ofPred_eq] at hθ
  have hprod : v * Complex.exp ((θ : ℂ) * Complex.I) =
      (‖v‖ : ℂ) * Complex.exp (((v.arg + θ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_eq_zero] at hθ
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (hθ.resolve_left (norm_ne_zero_iff.mpr hv))
  exact ⟨k, by dsimp only; linarith⟩

/-! ### Steinmetz Value Distribution Formulas for Exponential Polynomials -/

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma max_eq_half_add_abs (a b : ℝ) : max a b = (1 / 2 : ℝ) * (a + b + |a - b|) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma intervalIntegrable_expSupportFun_mul (W : Finset ℂ) (q : ℕ) (r : ℝ) :
    IntervalIntegrable (fun θ ↦ r ^ q * expSupportFun W ((q : ℝ) * θ)) volume 0 (2 * Real.pi) :=
  (continuous_const.mul ((continuous_expSupportFun W).comp
    (continuous_const.mul continuous_id))).intervalIntegrable _ _

private lemma convexHullCircumference_div_two_pi_mul_pow {q : ℕ} (hq : 1 ≤ q)
    (W : Finset ℂ) (r : ℝ) :
    convexHullCircumference W / (2 * Real.pi) * r ^ q =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, r ^ q * expSupportFun W ((q : ℝ) * θ) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral_expSupportFun_mul _ hq]
  ring

private lemma intervalIntegrable_abs_log_sub_expSupportFun {g : ℂ → ℂ} (hg : Meromorphic g)
    (W : Finset ℂ) (q : ℕ) (r : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      |Real.log ‖g (circleMap 0 r θ)‖ - r ^ q * expSupportFun W ((q : ℝ) * θ)|)
      volume 0 (2 * Real.pi) :=
  (((circleIntegrable_def _ 0 r).mp hg.meromorphicOn.circleIntegrable_log_norm).sub
    (intervalIntegrable_expSupportFun_mul W q r)).abs

private lemma sum_image_star_conjExpFreqSet {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (z : ℂ) :
    ∑ w ∈ (conjExpFreqSet q f).image star,
      expMultiplier q f w z * Complex.exp (w * z ^ q) = f z := by
  classical
  have hW_eq : (conjExpFreqSet q f).image star = if expMultiplier q f 0 = 0 then expFreqSet q f
      else insert 0 (expFreqSet q f) := by
    rw [conjExpFreqSet_def]
    split_ifs <;> ext w <;> simp [Finset.mem_image, Finset.mem_insert]
  rw [hW_eq]
  split_ifs with h0
  · simpa [h0] using sum_expMultiplier_mul_cexp q hf.isExpPoly z
  · rw [Finset.sum_insert (zero_notMem_expFreqSet q f)]
    simpa using sum_expMultiplier_mul_cexp q hf.isExpPoly z

private lemma intervalIntegral_sub_le_of_abs_le {F₁ F₂ G : ℝ → ℝ}
    (hF₁ : IntervalIntegrable F₁ volume 0 (2 * Real.pi))
    (hF₂ : IntervalIntegrable F₂ volume 0 (2 * Real.pi))
    (hG : IntervalIntegrable G volume 0 (2 * Real.pi))
    (hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |F₁ θ - F₂ θ| ≤ G θ) :
    |(2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, F₁ θ) -
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, F₂ θ)| ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G θ := by
  rw [← mul_sub, ← intervalIntegral.integral_sub hF₁ hF₂, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  exact mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
    Real.two_pi_pos.le).trans (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hF₁.sub hF₂).abs hG hpt)) (inv_nonneg.mpr Real.two_pi_pos.le)

/-- **Steinmetz's $L^1$ circle asymptotic for exponential polynomials**: for `1 ≤ q` and a nonzero
exponential polynomial `f ∈ Exp_q`,
`(2 * π)⁻¹ * ∫ θ in 0..2π, |log ‖f (r e^{iθ})‖ - r ^ q * h_{W_q(f)}(q θ)| = o(r ^ q)`. -/
theorem isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe
    {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hne : f ≠ 0) :
    (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      |Real.log ‖f (circleMap 0 r θ)‖ -
        r ^ q * expSupportFun (conjExpFreqSet q f) ((q : ℝ) * θ)|) =o[atTop]
      fun r : ℝ ↦ r ^ q := by
  let W : Finset ℂ := (conjExpFreqSet q f).image star
  have hW_img : W.image star = conjExpFreqSet q f := by ext w; simp [W, Finset.mem_image]
  have hne_w : ∀ w ∈ W, expMultiplier q f w ≠ 0 := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rcases (mem_conjExpFreqSet_iff q f u).mp hu with ⟨rfl, h0⟩ | hmem
    · simpa using h0
    · exact ((mem_expFreqSet_iff hq).mp hmem).2
  have hmain := isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun hq
    ((conjExpFreqSet_nonempty_of_ne_zero q hf hne).image star)
    (fun w _ ↦ (isExpPolyOfOrderLe_expMultiplier hq hf w).differentiable) hne_w
    (Nat.cast_lt.mpr (by omega : q - 1 < q))
    (fun w _ ↦ (isExpPolyOfOrderLe_expMultiplier hq hf w).hasOrderLE)
  have hmain_eq : (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      |Real.log ‖∑ w ∈ W, expMultiplier q f w (circleMap 0 r θ) *
        Complex.exp (w * (circleMap 0 r θ) ^ q)‖ -
        r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)|) =
      fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        |Real.log ‖f (circleMap 0 r θ)‖ -
          r ^ q * expSupportFun (conjExpFreqSet q f) ((q : ℝ) * θ)| :=
    funext fun r ↦ by
      simp only [hW_img]
      dsimp only [W]
      simp only [sum_image_star_conjExpFreqSet hf]
  exact hmain_eq ▸ hmain

/-- **Steinmetz proximity asymptotic**: for `1 ≤ q` and a nonzero exponential polynomial
`f ∈ Exp_q`, `proximity f ⊤ r = C(co(W_q^0(f))) / (2 * π) * r ^ q + o(r ^ q)`. -/
theorem isLittleO_proximity_sub_convexHullCircumference_mul_pow
    {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hne : f ≠ 0) :
    (fun r : ℝ ↦ ValueDistribution.proximity f ⊤ r -
      convexHullCircumference (conjExpFreqSetZero q f) / (2 * Real.pi) * r ^ q) =o[atTop]
      fun r : ℝ ↦ r ^ q := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
    (isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe hq hf hne)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hbd := intervalIntegral_sub_le_of_abs_le
    ((circleIntegrable_def _ 0 r).mp hf.meromorphic.meromorphicOn.circleIntegrable_posLog_norm)
    (intervalIntegrable_expSupportFun_mul (conjExpFreqSetZero q f) q r)
    (intervalIntegrable_abs_log_sub_expSupportFun hf.meromorphic (conjExpFreqSet q f) q r)
    fun θ _ ↦ by
      rw [Real.posLog_apply, conjExpFreqSetZero_def,
        expSupportFun_insert_zero (conjExpFreqSet_nonempty_of_ne_zero q hf hne),
        mul_max_of_nonneg _ _ (pow_nonneg hr.le q), mul_zero]
      exact abs_max_zero_sub_max_zero_le _ _
  rw [Real.norm_eq_abs, ValueDistribution.proximity_top, Real.circleAverage_def, smul_eq_mul,
    convexHullCircumference_div_two_pi_mul_pow hq]
  exact hbd

/-- **Steinmetz characteristic asymptotic**: for `1 ≤ q` and a nonzero exponential polynomial
`f ∈ Exp_q`, `characteristic f ⊤ r = C(co(W_q^0(f))) / (2 * π) * r ^ q + o(r ^ q)`. -/
theorem isLittleO_characteristic_sub_convexHullCircumference_mul_pow
    {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hne : f ≠ 0) :
    (fun r : ℝ ↦ ValueDistribution.characteristic f ⊤ r -
      convexHullCircumference (conjExpFreqSetZero q f) / (2 * Real.pi) * r ^ q) =o[atTop]
      fun r : ℝ ↦ r ^ q := by
  simpa only [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hf.differentiable]
    using isLittleO_proximity_sub_convexHullCircumference_mul_pow hq hf hne

/-- **Steinmetz quotient proximity asymptotic**: for `1 ≤ q` and nonzero exponential polynomials
`f, g ∈ Exp_q`, `proximity (f / g) ⊤ r =
(C(co(W_q(f) ∪ W_q(g))) - C(co(W_q(g)))) / (2 * π) * r ^ q + o(r ^ q)`. -/
theorem proximity_div_sub_convexHullCircumference_isLittleO_pow {q : ℕ} (hq : 1 ≤ q)
    {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (fun r : ℝ ↦ ValueDistribution.proximity (fun z ↦ f z / g z) ⊤ r -
      (convexHullCircumference (conjExpFreqSet q f ∪ conjExpFreqSet q g) -
        convexHullCircumference (conjExpFreqSet q g)) / (2 * Real.pi) * r ^ q) =o[atTop]
      fun r : ℝ ↦ r ^ q := by
  have hcod_f : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    (hf.analyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left fun h ↦ hf0 (funext fun z ↦ h (Set.mem_univ z))
  have hcod_g : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    (hg.analyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left fun h ↦ hg0 (funext fun z ↦ h (Set.mem_univ z))
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
    ((isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe hq hf hf0).add
      ((isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe
        hq hg hg0).const_mul_left 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hf_ne := conjExpFreqSet_nonempty_of_ne_zero q hf hf0
  have hg_ne := conjExpFreqSet_nonempty_of_ne_zero q hg hg0
  have havg_eq : ValueDistribution.proximity (fun z ↦ f z / g z) ⊤ r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (max (Real.log ‖f (circleMap 0 r θ)‖) (Real.log ‖g (circleMap 0 r θ)‖) -
          Real.log ‖g (circleMap 0 r θ)‖) := by
    rw [ValueDistribution.proximity_top,
      Real.circleAverage_congr_codiscreteWithin (f₂ := fun z ↦
        max (Real.log ‖f z‖) (Real.log ‖g z‖) - Real.log ‖g z‖) ?_ hr.ne',
      Real.circleAverage_def, smul_eq_mul]
    filter_upwards [hcod_f.filter_mono (codiscreteWithin_mono (Set.subset_univ _)),
      hcod_g.filter_mono (codiscreteWithin_mono (Set.subset_univ _))] with z hfz hgz
    rw [Real.posLog_apply, norm_div, Real.log_div (norm_ne_zero_iff.mpr hfz)
      (norm_ne_zero_iff.mpr hgz), max_comm (Real.log ‖f z‖), ← max_sub_sub_right, sub_self]
  have hlf : IntervalIntegrable (fun θ ↦ Real.log ‖f (circleMap 0 r θ)‖) volume 0 (2 * Real.pi) :=
    (circleIntegrable_def _ 0 r).mp hf.meromorphic.meromorphicOn.circleIntegrable_log_norm
  have hlg : IntervalIntegrable (fun θ ↦ Real.log ‖g (circleMap 0 r θ)‖) volume 0 (2 * Real.pi) :=
    (circleIntegrable_def _ 0 r).mp hg.meromorphic.meromorphicOn.circleIntegrable_log_norm
  have hGf_int :=
    intervalIntegrable_abs_log_sub_expSupportFun hf.meromorphic (conjExpFreqSet q f) q r
  have hGg_int :=
    intervalIntegrable_abs_log_sub_expSupportFun hg.meromorphic (conjExpFreqSet q g) q r
  have hcirc_eq : (convexHullCircumference (conjExpFreqSet q f ∪ conjExpFreqSet q g) -
      convexHullCircumference (conjExpFreqSet q g)) / (2 * Real.pi) * r ^ q =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (r ^ q * expSupportFun (conjExpFreqSet q f ∪ conjExpFreqSet q g) ((q : ℝ) * θ) -
          r ^ q * expSupportFun (conjExpFreqSet q g) ((q : ℝ) * θ)) := by
    rw [sub_div, sub_mul, convexHullCircumference_div_two_pi_mul_pow hq,
      convexHullCircumference_div_two_pi_mul_pow hq, ← mul_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_expSupportFun_mul (conjExpFreqSet q f ∪ conjExpFreqSet q g) q r)
        (intervalIntegrable_expSupportFun_mul (conjExpFreqSet q g) q r)]
  have hbd := intervalIntegral_sub_le_of_abs_le
    (((((hlf.add hlg).add (hlf.sub hlg).abs).const_mul (1 / 2 : ℝ)).congr fun θ _ ↦
      (max_eq_half_add_abs _ _).symm).sub hlg)
    ((intervalIntegrable_expSupportFun_mul (conjExpFreqSet q f ∪ conjExpFreqSet q g) q r).sub
      (intervalIntegrable_expSupportFun_mul (conjExpFreqSet q g) q r))
    (hGf_int.add (hGg_int.const_mul 2)) fun θ _ ↦ by
      rw [expSupportFun_union hf_ne hg_ne, mul_max_of_nonneg _ _ (pow_nonneg hr.le q)]
      set a₁ := Real.log ‖f (circleMap 0 r θ)‖
      set b₁ := Real.log ‖g (circleMap 0 r θ)‖
      set a₂ := r ^ q * expSupportFun (conjExpFreqSet q f) ((q : ℝ) * θ)
      set b₂ := r ^ q * expSupportFun (conjExpFreqSet q g) ((q : ℝ) * θ)
      have hsub_abs : |(|a₁ - b₁| - |a₂ - b₂|)| ≤ |a₁ - a₂| + |b₁ - b₂| :=
        (abs_abs_sub_abs_le_abs_sub (a₁ - b₁) (a₂ - b₂)).trans
          (by
            rw [show (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) by ring]
            exact abs_sub _ _)
      have hmax_le : |max a₁ b₁ - max a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
        rw [max_eq_half_add_abs a₁ b₁, max_eq_half_add_abs a₂ b₂, ← mul_sub, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hsum_abs : |(a₁ + b₁) - (a₂ + b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
          rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]
          exact abs_add_le _ _
        have htot : |(a₁ + b₁ + |a₁ - b₁|) - (a₂ + b₂ + |a₂ - b₂|)| ≤
            |(a₁ + b₁) - (a₂ + b₂)| + |(|a₁ - b₁| - |a₂ - b₂|)| := by
          rw [show (a₁ + b₁ + |a₁ - b₁|) - (a₂ + b₂ + |a₂ - b₂|) =
            ((a₁ + b₁) - (a₂ + b₂)) + (|a₁ - b₁| - |a₂ - b₂|) by ring]
          exact abs_add_le _ _
        linarith
      have htri : |(max a₁ b₁ - b₁) - (max a₂ b₂ - b₂)| ≤
          |max a₁ b₁ - max a₂ b₂| + |b₁ - b₂| := by
        rw [show (max a₁ b₁ - b₁) - (max a₂ b₂ - b₂) =
          (max a₁ b₁ - max a₂ b₂) - (b₁ - b₂) by ring]
        exact abs_sub _ _
      linarith
  rw [intervalIntegral.integral_add hGf_int (hGg_int.const_mul 2),
    intervalIntegral.integral_const_mul, mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ 2,
    mul_assoc] at hbd
  rw [Real.norm_eq_abs, havg_eq, hcirc_eq]
  exact hbd

/-- **Steinmetz zero-counting asymptotic**: for `1 ≤ q` and a nonzero exponential polynomial
`f ∈ Exp_q`, `logCounting f 0 r = C(co(W_q(f))) / (2 * π) * r ^ q + o(r ^ q)`. -/
theorem logCounting_zero_sub_convexHullCircumference_isLittleO_pow {q : ℕ} (hq : 1 ≤ q)
    {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hne : f ≠ 0) :
    (fun r : ℝ ↦ ValueDistribution.logCounting f 0 r -
      convexHullCircumference (conjExpFreqSet q f) / (2 * Real.pi) * r ^ q) =o[atTop]
      fun r : ℝ ↦ r ^ q := by
  let c₀ : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
    ((isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun_of_isExpPolyOfOrderLe hq hf hne).add
      (isLittleO_const_rpow hq c₀))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hjensen :=
    ValueDistribution.logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const
      hf.meromorphic hr.ne'
  rw [Pi.sub_apply, ValueDistribution.logCounting_top_of_differentiable hf.differentiable,
    sub_zero] at hjensen
  have hbd := intervalIntegral_sub_le_of_abs_le
    ((circleIntegrable_def _ 0 r).mp hf.meromorphic.meromorphicOn.circleIntegrable_log_norm)
    (intervalIntegrable_expSupportFun_mul (conjExpFreqSet q f) q r)
    (intervalIntegrable_abs_log_sub_expSupportFun hf.meromorphic (conjExpFreqSet q f) q r)
    fun _ _ ↦ le_rfl
  rw [Real.norm_eq_abs, hjensen, Real.circleAverage_def, smul_eq_mul,
    convexHullCircumference_div_two_pi_mul_pow hq, sub_right_comm]
  exact (abs_sub _ _).trans (by linarith)

private lemma convexHullCircumference_conjExpFreqSetZero_pos {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) :
    0 < convexHullCircumference (conjExpFreqSetZero (exactExpOrder f) f) := by
  obtain ⟨w, hw⟩ := expFreqSet_nonempty_of_exactExpOrder hf hq
  exact convexHullCircumference_insert_zero_pos
    ((mem_conjExpFreqSet_iff _ _ _).mpr (Or.inr (by simpa using hw)))
    (star_ne_zero.mpr (Finset.ne_of_mem_erase hw))

private lemma ne_zero_of_one_le_exactExpOrder {f : ℂ → ℂ} (hq : 1 ≤ exactExpOrder f) :
    f ≠ 0 := fun h0 ↦ by simp [h0] at hq

private lemma coeff_eq_zero_of_mul_pow_isLittleO {q : ℕ} {C : ℝ}
    (h : (fun r : ℝ ↦ C * r ^ q) =o[atTop] fun r : ℝ ↦ r ^ q) : C = 0 := by
  by_contra hC0
  obtain ⟨r, hr_bd, hr_pos⟩ :=
    ((h.bound (by positivity : 0 < |C| / 2)).and (eventually_gt_atTop (0 : ℝ))).exists
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr_pos.le q)] at hr_bd
  have hpow : 0 < r ^ q := pow_pos hr_pos q
  linarith [mul_pos (abs_pos.mpr hC0) hpow]

/-- **Exact equality of Nevanlinna order and exact exponential order**: for every exponential
polynomial `f`, `ValueDistribution.nevanlinnaOrder f = exactExpOrder f`. -/
theorem nevanlinnaOrder_eq_exactExpOrder {f : ℂ → ℂ} (hf : IsExpPoly f) :
    ValueDistribution.nevanlinnaOrder f = exactExpOrder f := by
  have hle : ValueDistribution.nevanlinnaOrder f ≤ exactExpOrder f :=
    (isExpPolyOfOrderLe_exactExpOrder hf).nevanlinnaOrder_le
  rcases Nat.eq_zero_or_pos (exactExpOrder f) with h0 | hq
  · rw [h0] at hle ⊢
    exact le_antisymm hle (by simp)
  · refine le_antisymm hle ?_
    by_contra! hlt
    lift ValueDistribution.nevanlinnaOrder f to ℝ≥0 using (hlt.trans_le le_top).ne with ρ hρ
    have hρ_lt : (ρ : ℝ) < (exactExpOrder f : ℝ) := by exact_mod_cast hlt
    let σ' : ℝ := ((ρ : ℝ) + (exactExpOrder f : ℝ)) / 2
    have hT_o : ValueDistribution.characteristic f ⊤ =o[atTop] fun r : ℝ ↦ r ^ exactExpOrder f :=
      ((ValueDistribution.nevanlinnaOrder_le_coe_iff.mp hρ.ge) σ'
        (by dsimp only [σ']; linarith)).trans_isLittleO
        (rpow_isLittleO_pow (by dsimp only [σ']; linarith))
    have hst := isLittleO_characteristic_sub_convexHullCircumference_mul_pow hq
      (isExpPolyOfOrderLe_exactExpOrder hf) (ne_zero_of_one_le_exactExpOrder hq)
    let C := convexHullCircumference (conjExpFreqSetZero (exactExpOrder f) f) / (2 * Real.pi)
    have hC0 : C = 0 := coeff_eq_zero_of_mul_pow_isLittleO
      ((hT_o.sub hst).congr_left fun r ↦ by dsimp only [C]; ring)
    have hC_pos : 0 < C :=
      div_pos (convexHullCircumference_conjExpFreqSetZero_pos hf hq) Real.two_pi_pos
    linarith

private lemma characteristic_polynomial_eval_isBigO_log (P : ℂ[X]) :
    ValueDistribution.characteristic P.eval ⊤ =O[atTop] Real.log := by
  have heq : P.eval = ValueDistribution.evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) :=
    funext fun z ↦ (ValueDistribution.evalRatFunc_algebraMap P z).symm
  rw [heq]
  exact ValueDistribution.isBigO_characteristic_evalRatFunc_log _

/-- **Logarithmic growth characterization**: an exponential polynomial `f` satisfies
`Real.log =o[atTop] characteristic f ⊤` if and only if `1 ≤ exactExpOrder f`. -/
theorem isLittleO_log_characteristic_iff {f : ℂ → ℂ} (hf : IsExpPoly f) :
    Real.log =o[atTop] ValueDistribution.characteristic f ⊤ ↔ 1 ≤ exactExpOrder f := by
  constructor
  · intro ho
    by_contra! hlt
    obtain ⟨P, rfl⟩ := (exactExpOrder_eq_zero_iff hf).mp (Nat.lt_one_iff.mp hlt)
    obtain ⟨r, hr_bd, hr_exp⟩ :=
      (((ho.trans_isBigO (characteristic_polynomial_eval_isBigO_log P)).bound
        (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (Real.exp 1))).exists
    have hr1 : 1 ≤ Real.log r := by simpa using Real.log_le_log (Real.exp_pos 1) hr_exp
    rw [Real.norm_of_nonneg (zero_le_one.trans hr1)] at hr_bd
    linarith
  · intro hq
    let q := exactExpOrder f
    let C := convexHullCircumference (conjExpFreqSetZero q f) / (2 * Real.pi)
    have hC_pos : 0 < C :=
      div_pos (convexHullCircumference_conjExpFreqSetZero_pos hf hq) Real.two_pi_pos
    have hst := isLittleO_characteristic_sub_convexHullCircumference_mul_pow hq
      (isExpPolyOfOrderLe_exactExpOrder hf) (ne_zero_of_one_le_exactExpOrder hq)
    refine (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < q)).congr_right
      (fun r ↦ Real.rpow_natCast r q) |>.trans_isBigO (IsBigO.of_bound (2 / C) ?_)
    filter_upwards [hst.bound (half_pos hC_pos), eventually_ge_atTop (1 : ℝ)] with r hb hr1
    have hrq_nn : 0 ≤ r ^ q := pow_nonneg (zero_le_one.trans hr1) q
    have hq_eq : exactExpOrder f = q := rfl
    rw [hq_eq] at hb
    have h1 : |ValueDistribution.characteristic f ⊤ r - C * r ^ q| ≤ (C / 2) * r ^ q := by
      simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hrq_nn] using hb
    have h2 : (C / 2) * r ^ q ≤ ValueDistribution.characteristic f ⊤ r := by
      linarith [(abs_le.mp h1).1]
    rw [Real.norm_of_nonneg hrq_nn,
      Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1)]
    calc r ^ q = (2 / C) * ((C / 2) * r ^ q) := by field_simp [hC_pos.ne']
      _ ≤ (2 / C) * ValueDistribution.characteristic f ⊤ r :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Little-o logarithmic derivative asymptotic**: for every exponential polynomial `f` with
`1 ≤ exactExpOrder f`, `proximity (logDeriv f) ⊤ =o[atTop] characteristic f ⊤`. -/
theorem isLittleO_proximity_logDeriv_characteristic {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) :
    ValueDistribution.proximity (logDeriv f) ⊤ =o[atTop] ValueDistribution.characteristic f ⊤ :=
  (ValueDistribution.isBigO_proximity_logDeriv_log hf.meromorphic
    hf.isFiniteNevanlinnaOrder).trans_isLittleO ((isLittleO_log_characteristic_iff hf).mpr hq)

private lemma countable_tieSet_conj (W : Finset ℂ) :
    ({θ : ℝ | ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ ≠ w₂ ∧
      (star (w₁ - w₂) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0}).Countable := by
  classical
  let T_conj : ℂ → ℂ → Set ℝ := fun w₁ w₂ ↦
    {θ : ℝ | (star (w₁ - w₂) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0}
  have hcnt : (⋃ w₁ ∈ W, ⋃ w₂ ∈ W.erase w₁, T_conj w₁ w₂).Countable :=
    Set.Countable.biUnion W.countable_toSet fun w₁ _ ↦
      Set.Countable.biUnion (W.erase w₁).countable_toSet fun w₂ hw₂ ↦
        countable_setOf_re_mul_cexp_eq_zero_one
          (star_ne_zero.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw₂).symm))
  exact hcnt.mono fun θ ⟨w₁, hw₁, w₂, hw₂, hne, h0⟩ ↦
    Set.mem_iUnion₂.mpr ⟨w₁, hw₁,
      Set.mem_iUnion₂.mpr ⟨w₂, Finset.mem_erase.mpr ⟨hne.symm, hw₂⟩, h0⟩⟩

private lemma exists_product_expMultiplier_decomp {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g) :
    let U : Finset ℂ := (conjExpFreqSet q f).image star
    let V : Finset ℂ := (conjExpFreqSet q g).image star
    let S : Finset ℂ := (U ×ˢ V).image fun p ↦ p.1 + p.2
    let H : ℂ → ℂ → ℂ := fun w z ↦ ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = w),
      expMultiplier q f p.1 z * expMultiplier q g p.2 z
    expMultiplier q (fun z ↦ f z * g z) 0 = H 0 ∧
      expFreqSet q (fun z ↦ f z * g z) ⊆ S ∧
      ∀ w ∈ S, w ≠ 0 → H w ≠ 0 → w ∈ expFreqSet q (fun z ↦ f z * g z) := by
  classical
  intro U V S H
  let S' : Finset ℂ := S.filter (fun w ↦ w ≠ 0 ∧ H w ≠ 0)
  have hH_ep : ∀ w : ℂ, IsExpPolyOfOrderLe (q - 1) (H w) := fun w ↦
    IsExpPolyOfOrderLe.sum fun p _ ↦
      (isExpPolyOfOrderLe_expMultiplier hq hf p.1).mul (isExpPolyOfOrderLe_expMultiplier hq hg p.2)
  have hfg_sum : ∀ z : ℂ, (fun x ↦ f x * g x) z =
      H 0 z + ∑ w ∈ S', H w z * Complex.exp (w * z ^ q) := fun z ↦ by
    have hmul : ∑ p ∈ U ×ˢ V, (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
        Complex.exp ((p.1 + p.2) * z ^ q) = f z * g z := by
      rw [← sum_image_star_conjExpFreqSet hf z, ← sum_image_star_conjExpFreqSet hg z,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [add_mul, Complex.exp_add]; ring
    have hfib := Finset.sum_fiberwise_of_maps_to (s := U ×ˢ V) (t := S)
      (g := fun p : ℂ × ℂ ↦ p.1 + p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
        Complex.exp ((p.1 + p.2) * z ^ q))
    rw [hmul] at hfib
    have hterm : ∀ w : ℂ, H w z * Complex.exp (w * z ^ q) =
        ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = w),
          (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
            Complex.exp ((p.1 + p.2) * z ^ q) := fun w ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    have hS'0 : ∑ w ∈ S', H w z * Complex.exp (w * z ^ q) =
        ∑ w ∈ S.erase 0, H w z * Complex.exp (w * z ^ q) :=
      Finset.sum_subset (fun w hw ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩) fun w hw hnot ↦ by
          have hHw0 : H w = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, hne⟩)
          simp [hHw0]
    change f z * g z = H 0 z + ∑ w ∈ S', H w z * Complex.exp (w * z ^ q)
    symm
    rw [← hfib, hS'0]
    by_cases h0 : (0 : ℂ) ∈ S
    · rw [← Finset.add_sum_erase S _ h0]
      exact congrArg₂ (· + ·) (by simpa using hterm 0) (Finset.sum_congr rfl fun w _ ↦ hterm w)
    · have hfilt0 : (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        exact h0 (Finset.mem_image.mpr
          ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
      have hH0 : H 0 z = 0 := by simp [H, hfilt0]
      rw [hH0, zero_add, Finset.erase_eq_of_notMem h0]
      exact Finset.sum_congr rfl fun w _ ↦ hterm w
  obtain ⟨_, hfreq_eq, hm0_eq, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq
    (fun h ↦ (Finset.mem_filter.mp h).2.1 rfl) (hH_ep 0)
    (fun w _ ↦ hH_ep w) (fun w hw ↦ (Finset.mem_filter.mp hw).2.2) hfg_sum
  exact ⟨hm0_eq, hfreq_eq ▸ Finset.filter_subset _ _, fun w hwS hw0 hHw ↦
    hfreq_eq ▸ Finset.mem_filter.mpr ⟨hwS, hw0, hHw⟩⟩

/-- **Product support-function additivity**: for nonzero `f, g ∈ Exp_q`,
`expSupportFun (conjExpFreqSet q (fun z ↦ f z * g z)) θ =
expSupportFun (conjExpFreqSet q f) θ + expSupportFun (conjExpFreqSet q g) θ` for all `θ : ℝ`. -/
theorem expSupportFun_conjExpFreqSet_mul {q : ℕ} {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (θ : ℝ) :
    expSupportFun (conjExpFreqSet q (fun z ↦ f z * g z)) θ =
      expSupportFun (conjExpFreqSet q f) θ + expSupportFun (conjExpFreqSet q g) θ := by
  classical
  have hfg0 : (fun z ↦ f z * g z) ≠ 0 :=
    mul_ne_zero_of_differentiable hf.differentiable hg.differentiable hf0 hg0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hW0 : ∀ {h : ℂ → ℂ}, IsExpPolyOfOrderLe 0 h → h ≠ 0 → conjExpFreqSet 0 h = {0} := by
      intro h hh hne
      have hfreq : expFreqSet 0 h = ∅ := expFreqSet_zero_of_isExpPolyOfOrderLe hh
      have hm0 : expMultiplier 0 h 0 ≠ 0 := fun hm ↦ hne (funext fun z ↦ by
        have hs := sum_expMultiplier_mul_cexp 0 hh.isExpPoly z
        rw [hm, hfreq, Finset.sum_empty, Pi.zero_apply, add_zero] at hs
        exact hs.symm)
      rw [conjExpFreqSet_def, ite_eq_right hm0, hfreq, Finset.image_empty, insert_empty_eq]
    rw [hW0 (hf.mul hg) hfg0, hW0 hf hf0, hW0 hg hg0]
    simp
  · let Wf := conjExpFreqSet q f
    let Wg := conjExpFreqSet q g
    let U : Finset ℂ := Wf.image star
    let V : Finset ℂ := Wg.image star
    let S : Finset ℂ := (U ×ˢ V).image fun p ↦ p.1 + p.2
    let H : ℂ → ℂ → ℂ := fun w z ↦ ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = w),
      expMultiplier q f p.1 z * expMultiplier q g p.2 z
    obtain ⟨hm0_eq, hfreq_sub, hfreq_mem⟩ := exists_product_expMultiplier_decomp hq hf hg
    have hdense : Dense (({θ : ℝ | ∃ w₁ ∈ Wf, ∃ w₂ ∈ Wf, w₁ ≠ w₂ ∧
        (star (w₁ - w₂) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0} ∪
      {θ : ℝ | ∃ w₁ ∈ Wg, ∃ w₂ ∈ Wg, w₁ ≠ w₂ ∧
        (star (w₁ - w₂) * Complex.exp ((θ : ℂ) * Complex.I)).re = 0})ᶜ) :=
      ((countable_tieSet_conj Wf).union (countable_tieSet_conj Wg)).dense_compl ℝ
    refine congrFun ((continuous_expSupportFun _).ext_on hdense
      ((continuous_expSupportFun Wf).add (continuous_expSupportFun Wg)) fun φ hφ ↦ ?_) θ
    dsimp only [Pi.add_apply]
    refine le_antisymm ?_ ?_
    · rw [expSupportFun_le_iff (conjExpFreqSet_nonempty_of_ne_zero q (hf.mul hg) hfg0)]
      intro w hw
      have hmemS : star w ∈ S := by
        rcases (mem_conjExpFreqSet_iff q (fun z ↦ f z * g z) w).mp hw with ⟨rfl, hm_ne⟩ | hmem
        · rw [star_zero]
          by_contra hnot
          apply hm_ne
          rw [hm0_eq]
          ext z
          dsimp only
          exact Finset.sum_eq_zero fun p hp ↦
            absurd (Finset.mem_image.mpr
              ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩) hnot
        · exact hfreq_sub hmem
      obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hmemS
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp huv).1
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp huv).2
      rw [(by simpa [← star_add] using congrArg star heq.symm : w = u' + v'), star_add, add_mul,
        Complex.add_re]
      exact add_le_add (re_star_mul_cexp_le_expSupportFun hu' φ)
        (re_star_mul_cexp_le_expSupportFun hv' φ)
    · obtain ⟨u₀, hu₀, hu₀_max⟩ := exists_mem_expSupportFun_eq
        (conjExpFreqSet_nonempty_of_ne_zero q hf hf0) φ
      obtain ⟨v₀, hv₀, hv₀_max⟩ := exists_mem_expSupportFun_eq
        (conjExpFreqSet_nonempty_of_ne_zero q hg hg0) φ
      have hfilt_eq : (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = star u₀ + star v₀) =
          {(star u₀, star v₀)} := by
        ext ⟨u', v'⟩
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hp', heq⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hu₀, Finset.mem_image_of_mem _ hv₀⟩, rfl⟩⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp').1
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp').2
        dsimp only at heq
        have hsum_re : (star u * Complex.exp ((φ : ℂ) * Complex.I)).re +
            (star v * Complex.exp ((φ : ℂ) * Complex.I)).re =
            (star u₀ * Complex.exp ((φ : ℂ) * Complex.I)).re +
              (star v₀ * Complex.exp ((φ : ℂ) * Complex.I)).re := by
          rw [← Complex.add_re, ← add_mul, heq, add_mul, Complex.add_re]
        have hu_le := re_star_mul_cexp_le_expSupportFun hu φ
        have hv_le := re_star_mul_cexp_le_expSupportFun hv φ
        have hu_eq : u = u₀ := by
          by_contra hne
          exact hφ (Or.inl ⟨u, hu, u₀, hu₀, hne,
            by rw [star_sub, sub_mul, Complex.sub_re]; linarith⟩)
        have hv_eq : v = v₀ := by
          by_contra hne
          exact hφ (Or.inr ⟨v, hv, v₀, hv₀, hne,
            by rw [star_sub, sub_mul, Complex.sub_re]; linarith⟩)
        simp [hu_eq, hv_eq]
      have hFu₀_ne : expMultiplier q f (star u₀) ≠ 0 := by
        rcases (mem_conjExpFreqSet_iff q f u₀).mp hu₀ with ⟨rfl, h0⟩ | hm
        · simpa using h0
        · exact ((mem_expFreqSet_iff hq).mp hm).2
      have hGv₀_ne : expMultiplier q g (star v₀) ≠ 0 := by
        rcases (mem_conjExpFreqSet_iff q g v₀).mp hv₀ with ⟨rfl, h0⟩ | hm
        · simpa using h0
        · exact ((mem_expFreqSet_iff hq).mp hm).2
      have hH_ne : H (star u₀ + star v₀) ≠ 0 := by
        rw [(funext fun z ↦ by dsimp only [H]; rw [hfilt_eq, Finset.sum_singleton] :
          H (star u₀ + star v₀) =
            fun z ↦ expMultiplier q f (star u₀) z * expMultiplier q g (star v₀) z)]
        exact mul_ne_zero_of_differentiable
          (isExpPolyOfOrderLe_expMultiplier hq hf _).differentiable
          (isExpPolyOfOrderLe_expMultiplier hq hg _).differentiable hFu₀_ne hGv₀_ne
      have huv_mem : u₀ + v₀ ∈ conjExpFreqSet q (fun z ↦ f z * g z) := by
        rw [mem_conjExpFreqSet_iff]
        by_cases h0 : u₀ + v₀ = 0
        · refine Or.inl ⟨h0, ?_⟩
          rwa [hm0_eq, ← (by rw [← star_add, h0, star_zero] : star u₀ + star v₀ = 0)]
        · refine Or.inr ?_
          rw [star_add]
          exact hfreq_mem _ (Finset.mem_image.mpr ⟨(star u₀, star v₀), Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hu₀, Finset.mem_image_of_mem _ hv₀⟩, rfl⟩)
            (star_add u₀ v₀ ▸ star_ne_zero.mpr h0) hH_ne
      rw [hu₀_max, hv₀_max, ← Complex.add_re, ← add_mul, ← star_add]
      exact re_star_mul_cexp_le_expSupportFun huv_mem φ

private lemma exists_neg_pos_smul_of_re_nonpos {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (himp : ∀ θ : ℝ, 0 ≤ (w * Complex.exp ((θ : ℂ) * Complex.I)).re →
      (v * Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 0) :
    ∃ s : ℝ, 0 < s ∧ v = -(s : ℂ) * w := by
  let φ : ℝ := -w.arg
  let u : ℂ := v * Complex.exp ((φ : ℂ) * Complex.I)
  have hrot : w * Complex.exp ((φ : ℂ) * Complex.I) = (‖w‖ : ℂ) := norm_mul_cexp_neg_arg_mul_I w
  have h1 : 0 ≤ u.im := by
    have hle := himp (φ + Real.pi / 2) (by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, hrot, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
      simp)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at hle
    change (u * Complex.I).re ≤ 0 at hle
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at hle
    linarith
  have h2 : u.im ≤ 0 := by
    have hle := himp (φ - Real.pi / 2) (by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I, ← mul_assoc, hrot]
      simp)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I, ← mul_assoc] at hle
    change (u * -Complex.I).re ≤ 0 at hle
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
      mul_zero, mul_neg, mul_one, zero_sub, neg_neg] at hle
    linarith
  have hu_im : u.im = 0 := le_antisymm h2 h1
  have hu_re_lt : u.re < 0 :=
    lt_of_le_of_ne (himp φ (by rw [hrot, Complex.ofReal_re]; exact norm_nonneg w)) fun h0 ↦
      mul_ne_zero hv (Complex.exp_ne_zero _) (Complex.ext h0 hu_im)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨-u.re / ‖w‖, div_pos (neg_pos.mpr hu_re_lt) hw_pos, ?_⟩
  have hu_eq : v * Complex.exp ((φ : ℂ) * Complex.I) =
      (-(-u.re / ‖w‖) : ℝ) * (w * Complex.exp ((φ : ℂ) * Complex.I)) := by
    change u = _
    rw [hrot]
    apply Complex.ext <;> simp [hu_im, hw_pos.ne']
  rw [← mul_assoc] at hu_eq
  exact (mul_right_cancel₀ (Complex.exp_ne_zero _) hu_eq).trans (by push_cast; ring)

/-- **Steinmetz duality extraction**: if `1 ≤ q`, `f, A ∈ Exp_q` have exact order `q`, and
`proximity (fun z ↦ A z * logDeriv f z) ⊤ =o[atTop] (· ^ q)`, then `f` and `A` are dual
(`AreDualExpPoly f A`) and the degree-`0` multiplier `expMultiplier q f 0` is a nonzero
constant. -/
theorem areDualExpPoly_of_proximity_mul_logDeriv_isLittleO {q : ℕ} (hq : 1 ≤ q)
    {f A : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hA : IsExpPolyOfOrderLe q A)
    (hf_ord : exactExpOrder f = q) (hA_ord : exactExpOrder A = q)
    (hprox : ValueDistribution.proximity (fun z ↦ A z * logDeriv f z) ⊤ =o[atTop]
      fun r : ℝ ↦ r ^ q) :
    AreDualExpPoly f A ∧ ∃ c : ℂ, c ≠ 0 ∧ expMultiplier q f 0 = fun _ ↦ c := by
  have hf0 : f ≠ 0 := ne_zero_of_one_le_exactExpOrder (hf_ord.symm ▸ hq)
  have hA0 : A ≠ 0 := ne_zero_of_one_le_exactExpOrder (hA_ord.symm ▸ hq)
  have hfd_ord : exactExpOrder (deriv f) = q := (exactExpOrder_deriv_eq hf.isExpPoly).trans hf_ord
  have hfd0 : deriv f ≠ 0 := ne_zero_of_one_le_exactExpOrder (hfd_ord.symm ▸ hq)
  let g : ℂ → ℂ := fun z ↦ A z * deriv f z
  have hg_ep : IsExpPolyOfOrderLe q g := hA.mul hf.deriv
  have hg0 : g ≠ 0 :=
    mul_ne_zero_of_differentiable hA.differentiable hf.deriv.differentiable hA0 hfd0
  have hdiv_o := proximity_div_sub_convexHullCircumference_isLittleO_pow hq hg_ep hf hg0 hf0
  rw [← (funext fun z ↦ by dsimp only [g]; rw [logDeriv_apply, mul_div_assoc] :
    (fun z ↦ A z * logDeriv f z) = fun z ↦ g z / f z)] at hdiv_o
  have hsub_hull : (conjExpFreqSet q g : Set ℂ) ⊆ convexHull ℝ (conjExpFreqSet q f : Set ℂ) :=
    (convexHullCircumference_union_eq_iff (conjExpFreqSet_nonempty_of_ne_zero q hf hf0) _).mp
      (by
        rw [Finset.union_comm]
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp
          (coeff_eq_zero_of_mul_pow_isLittleO
            ((hprox.sub hdiv_o).congr_left fun r ↦ by ring))).resolve_right
              Real.two_pi_pos.ne'))
  have hsup_le : ∀ φ : ℝ, expSupportFun (conjExpFreqSet q A) φ +
      expSupportFun (conjExpFreqSet q (deriv f)) φ ≤
      expSupportFun (conjExpFreqSet q f) φ := fun φ ↦ by
    rw [← expSupportFun_conjExpFreqSet_mul hA hf.deriv hA0 hfd0 φ]
    exact expSupportFun_mono_of_subset_convexHull (conjExpFreqSet_nonempty_of_ne_zero q hg_ep hg0)
      (convexHull_min hsub_hull (convex_convexHull ℝ _)) φ
  have hF₀_ne : expMultiplier q f 0 ≠ 0 ∧ deriv (expMultiplier q f 0) = 0 := by
    by_contra hnot
    have hcond : expMultiplier q f 0 = 0 ∨ deriv (expMultiplier q f 0) ≠ 0 := by tauto
    obtain ⟨v, hv⟩ := expFreqSet_nonempty_of_exactExpOrder hA.isExpPoly (hA_ord.symm ▸ hq)
    rw [hA_ord] at hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (Finset.ne_of_mem_erase hv)
    have hA_le0 : expSupportFun (conjExpFreqSet q A) (-v.arg) ≤ 0 := by
      have := hsup_le (-v.arg)
      rw [(conjExpFreqSet_deriv_eq_iff hq hf).mpr hcond] at this
      linarith
    have hle := (re_star_mul_cexp_le_expSupportFun
      ((mem_conjExpFreqSet_iff q A (star v)).mpr (Or.inr (by simpa using hv))) (-v.arg)).trans
      hA_le0
    rw [star_star, norm_mul_cexp_neg_arg_mul_I, Complex.ofReal_re] at hle
    linarith
  have hc_eq : ∀ z : ℂ, expMultiplier q f 0 z = expMultiplier q f 0 0 := fun z ↦
    is_const_of_deriv_eq_zero (isExpPolyOfOrderLe_expMultiplier hq hf 0).differentiable
      (fun x ↦ congr_fun hF₀_ne.2 x) z 0
  have hWfd_eq : conjExpFreqSet q (deriv f) = (expFreqSet q f).image star := by
    rw [conjExpFreqSet_def, expMultiplier_deriv_zero hq hf, ite_eq_left hF₀_ne.2,
      expFreqSet_deriv hq hf]
  have hmax_le : ∀ φ : ℝ, expSupportFun (conjExpFreqSet q A) φ +
      expSupportFun (conjExpFreqSet q (deriv f)) φ ≤
      max 0 (expSupportFun (conjExpFreqSet q (deriv f)) φ) := fun φ ↦ by
    have := hsup_le φ
    rwa [conjExpFreqSet_def q f, ite_eq_right hF₀_ne.1, ← hWfd_eq,
      expSupportFun_insert_zero (conjExpFreqSet_nonempty_of_ne_zero q hf.deriv hfd0)] at this
  have hpair : ∀ w ∈ expFreqSet q f, ∀ v ∈ expFreqSet q A,
      ∃ s : ℝ, 0 < s ∧ v = -(s : ℂ) * w := fun w hw v hv ↦ by
    refine exists_neg_pos_smul_of_re_nonpos (Finset.ne_of_mem_erase hw)
      (Finset.ne_of_mem_erase hv) fun φ hre ↦ ?_
    have hre' := re_star_mul_cexp_le_expSupportFun (hWfd_eq ▸ Finset.mem_image_of_mem star hw) φ
    rw [star_star] at hre'
    have hfd_nn : 0 ≤ expSupportFun (conjExpFreqSet q (deriv f)) φ := hre.trans hre'
    have hle := hmax_le φ
    rw [max_eq_right hfd_nn] at hle
    have hv_le : (v * Complex.exp ((φ : ℂ) * Complex.I)).re ≤
        expSupportFun (conjExpFreqSet q A) φ := by
      have hv' := re_star_mul_cexp_le_expSupportFun
        ((mem_conjExpFreqSet_iff q A (star v)).mpr (Or.inr (by simpa using hv))) φ
      rwa [star_star] at hv'
    linarith
  obtain ⟨v₀, hv₀⟩ := expFreqSet_nonempty_of_exactExpOrder hA.isExpPoly (hA_ord.symm ▸ hq)
  rw [hA_ord] at hv₀
  obtain ⟨w₀, hw₀⟩ := expFreqSet_nonempty_of_exactExpOrder hf.isExpPoly (hf_ord.symm ▸ hq)
  rw [hf_ord] at hw₀
  let θ : ℝ := (-v₀).arg
  have hv₀_neg : -v₀ = (‖-v₀‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (-v₀)).symm
  have hw_ray : ∀ w ∈ expFreqSet q f,
      ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun w hw ↦ by
    obtain ⟨s, hs, hvs⟩ := hpair w hw v₀ hv₀
    refine ⟨s⁻¹ * ‖-v₀‖, mul_pos (inv_pos.mpr hs) (norm_pos_iff.mpr (neg_ne_zero.mpr
      (Finset.ne_of_mem_erase hv₀))), ?_⟩
    have hw_eq : w = (s⁻¹ : ℂ) * (-v₀) := by
      rw [hvs, neg_mul, neg_neg, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
    rw [hw_eq]
    nth_rw 1 [hv₀_neg]
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  obtain ⟨r₀, hr₀, hw₀_eq⟩ := hw_ray w₀ hw₀
  have hv_ray : ∀ v ∈ expFreqSet q A,
      ∃ r : ℝ, 0 < r ∧ v = (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) :=
    fun v hv ↦ by
      obtain ⟨t, ht, hvt⟩ := hpair w₀ hw₀ v hv
      refine ⟨t * r₀, mul_pos ht hr₀, ?_⟩
      rw [hvt, hw₀_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        mul_neg_one, Complex.ofReal_mul]
      ring
  refine ⟨(areDualExpPoly_def f A).mpr ⟨hf.isExpPoly, hA.isExpPoly, hf_ord.symm ▸ hq,
    hf_ord.trans hA_ord.symm, θ, ?_, ?_⟩,
    ⟨expMultiplier q f 0 0, fun h0 ↦ hF₀_ne.1 (funext fun z ↦ (hc_eq z).trans h0), funext hc_eq⟩⟩
  · simpa [hf_ord] using hw_ray
  · simpa [hA_ord] using hv_ray

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness: `fun z ↦ Complex.exp z + Complex.exp (-z)` has Nevanlinna order `1`. -/
theorem nevanlinnaOrder_cexp_add_cexp_neg :
    ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ Complex.exp z + Complex.exp (-z)) = 1 := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp z + Complex.exp (-z)
  have hf_ep : IsExpPolyOfOrderLe 1 f :=
    ((isExpPolyOfOrderLe_cexp_mul_pow (q := 1) 1 le_rfl).add
      (isExpPolyOfOrderLe_cexp_mul_pow (q := 1) (-1) le_rfl)).congr fun z ↦ by simp [f]
  have huniq := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (W := {1, -1})
    (by simp) (isExpPolyOfOrderLe_zero_fun 0) (fun _ _ ↦ isExpPolyOfOrderLe_one_fun 0)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0)) fun z ↦ by
      rw [Finset.sum_pair (by norm_num : (1 : ℂ) ≠ -1)]
      simp [f]
  have hord : exactExpOrder f = 1 :=
    (exactExpOrder_eq_iff hf_ep).mpr (Or.inr ⟨1, huniq.2.1 ▸ by simp⟩)
  simpa [hord] using nevanlinnaOrder_eq_exactExpOrder hf_ep.isExpPoly

/-- Sharpness negative witness: no complex polynomial satisfies
`Real.log =o[atTop] ValueDistribution.characteristic P.eval ⊤`. -/
theorem not_isLittleO_log_characteristic_polynomial_eval (P : ℂ[X]) :
    ¬ (Real.log =o[atTop] ValueDistribution.characteristic P.eval ⊤) :=
  (isLittleO_log_characteristic_iff (IsExpPoly.polynomial_eval P)).not.mpr (by simp)

end Complex
