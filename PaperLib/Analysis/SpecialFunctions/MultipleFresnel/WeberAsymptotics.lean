module

public import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.SpinorPropagator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weber Parabolic-Cylinder Integral Asymptotics for the Cornu--Bloch Propagator

This module develops the elementary Weber parabolic-cylinder integral representation
$$h_\pm(\alpha, s) = \int_0^\infty t^{-i\alpha} e^{-t^2 / 2 \pm (1 - i) s t}\,dt$$
for the Cornu--Bloch spinor ODE and evaluates the exact half-line and symmetric propagator limits
for all real parameters $\mu = \lambda^2 \ge 0$:
$\lim_{R \to \infty} Z_\lambda(0, R) = e^{-\pi \lambda^2 / 8}$ and
$\lim_{R \to \infty} Z_\lambda(-R, R) = 2 e^{-\pi \lambda^2 / 4} - 1$.

## Main declarations

- `Complex.integral_Ioi_cpow_mul_exp_neg_mul`: complex Laplace--Gamma identity
  $\int_0^\infty t^{z - 1} e^{-c t}\,dt = c^{-z} \Gamma(z)$ for $\mathrm{Re}(z) > 0$,
  $\mathrm{Re}(c) > 0$.
- `Complex.weberH`, `Complex.weberU`, `Complex.weberV`: Weber parabolic-cylinder spinor
  solutions on $\mathbb{R}$ and their asymptotic/bilinear identities.
- `Complex.tendsto_cornuSphereZ_zero_of_nonneg`: pointwise half-line limit
  $Z(\mu; 0, R) \to e^{-\pi \mu / 8}$ for every $\mu \ge 0$.
- `Real.tendsto_cornuSphereZ_neg_zero`, `Real.tendsto_cornuSphereZ_symm`: real half-line and
  symmetric propagator limits for all $\lambda \in \mathbb{R}$.

## References

* Robert Reynolds, Allan Stauffer, *Double integral of logarithm and exponential function
  expressed in terms of the Lerch function*, arXiv:2106.03551 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

/-! ### Complex Laplace--Gamma identity and Gamma reflection ratio -/

private lemma integrableOn_rpow_mul_exp_neg_mul {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-r * t)) (Ioi 0) volume := by
  have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hG' : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u)) (Ioi 0) volume :=
    hG.congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦ (r * t) ^ p * Real.exp (-(r * t))) (Ioi 0) volume := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ u ^ p * Real.exp (-u))
      (c := 0) hr).mpr (by simpa using hG')
    exact h
  have hscale : IntegrableOn (fun t : ℝ ↦ r ^ (-p) * ((r * t) ^ p * Real.exp (-(r * t))))
      (Ioi 0) volume := hcomp.const_mul (r ^ (-p))
  refine hscale.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at ht
  dsimp only
  rw [Real.mul_rpow hr.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul, neg_mul]

/-- **Complex Laplace--Gamma identity**: for `z, c ∈ ℂ` with `0 < z.re` and `0 < c.re`,
`∫ t in Ioi 0, (t : ℂ) ^ (z - 1) * exp (-c * t) = c ^ (-z) * Gamma z`. -/
theorem integral_Ioi_cpow_mul_exp_neg_mul {z c : ℂ} (hz : 0 < z.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * Complex.exp (-c * (t : ℂ)) =
      c ^ (-z) * Complex.Gamma z := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ w ^ (-z) * Complex.Gamma z
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy'
    · have h1 : 0 < a * x.re := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy'.le
      linarith
  have hF_diff : DifferentiableOn ℂ F Ω := by
    intro w₀ hw₀
    have hw₀' : 0 < w₀.re := hw₀
    set δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := half_pos hw₀'
    have hball : Metric.ball w₀ δ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ))) (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
        have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) t :=
          (Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht)))
        exact (hcp.mul (by fun_prop)).continuousWithinAt
    have hF_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-w₀ * (t : ℂ)))
        (volume.restrict (Ioi 0)) := by
      refine (integrableOn_rpow_mul_exp_neg_mul (p := z.re - 1) (r := w₀.re)
        (by linarith) hw₀').mono' (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [mem_Ioi] at ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, show (-w₀ * (t : ℂ)).re = -w₀.re * t by simp]
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w₀ * (t : ℂ))))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) t :=
        (Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht)))
      exact (((by fun_prop : Continuous fun x : ℝ ↦ -(x : ℂ)).continuousAt).mul
        (hcp.mul (by fun_prop))).continuousWithinAt
    have hbound_int : Integrable (fun t : ℝ ↦ t ^ z.re * Real.exp (-δ * t))
        (volume.restrict (Ioi 0)) :=
      integrableOn_rpow_mul_exp_neg_mul (by linarith) hδ
    have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        ‖-(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ)))‖ ≤
          t ^ z.re * Real.exp (-δ * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      rw [mem_Ioi] at ht
      have hw_re : δ ≤ w.re := by
        have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hre : |w.re - w₀.re| < δ :=
          (Complex.abs_re_le_norm (w - w₀)).trans_lt hdist
        have hlo : -δ < w.re - w₀.re := (abs_lt.mp hre).1
        dsimp only [δ] at hlo ⊢
        linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, show (-w * (t : ℂ)).re = -w.re * t by simp, ← mul_assoc,
        show t * t ^ (z.re - 1) = t ^ z.re by
          rw [show z.re = 1 + (z.re - 1) by ring, Real.rpow_add ht, Real.rpow_one]; ring_nf]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg ht.le _)
    have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-u * (t : ℂ)))
          (-(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ)))) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ)
      exact ((Complex.hasDerivAt_exp _).comp w h1 |>.const_mul ((t : ℂ) ^ (z - 1))).congr_deriv
        (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w t ↦ -(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ))))
      hball hF_meas hF_int hF'_meas hbound hbound_int hderiv).2.differentiableAt
      |>.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G Ω := fun w hw ↦
    (((hasDerivAt_id w).cpow_const (Or.inl hw)).mul_const (Complex.Gamma z)).differentiableAt
      |>.differentiableWithinAt
  have hEq_pos : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    dsimp only [F, G]
    have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hr
    have hrew : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) := by
      ext t; ring_nf
    rw [hrew, h1]
    congr 1
    rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero hr.ne')), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log (inv_nonneg.mpr hr.le), ← Complex.ofReal_log hr.le, Real.log_inv]
    push_cast; ring_nf
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h1V, hVU⟩ := hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hEq_pos _ (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro hEq
      have := congrArg Complex.re hEq
      simp at this
      linarith
  have h1mem : (1 : ℂ) ∈ Ω := by change (0 : ℝ) < (1 : ℂ).re; simp
  exact (hF_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hΩ_open) hΩ_conv.isPreconnected h1mem hfreq hc

private lemma one_sub_I_mul_one_add_I_cpow (α : ℂ) :
    (1 - Complex.I) ^ (-(1 - Complex.I * α)) * (1 + Complex.I) ^ (-(1 + Complex.I * α)) =
      (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * α / 2) := by
  have h1m_ne : (1 - Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h1p_ne : (1 + Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hnorm_m : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hnorm_p : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have harg_p : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrew : (1 + Complex.I : ℂ) =
        (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          (Real.sqrt 2 : ℂ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp <;> nlinarith [hsq2]
    rw [hrew, Complex.arg_mul_ofReal _ hs2]
    have hmem : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact Complex.arg_cos_add_sin_mul_I hmem
  have harg_m : Complex.arg (1 - Complex.I) = -(Real.pi / 4) := by
    have hconj : (1 - Complex.I : ℂ) = starRingEnd ℂ (1 + Complex.I) := by
      apply Complex.ext <;> simp
    rw [hconj, Complex.arg_conj, harg_p]
    have hne : Real.pi / 4 ≠ Real.pi := by linarith [Real.pi_pos]
    simp [hne]
  rw [Complex.cpow_def_of_ne_zero h1m_ne, Complex.cpow_def_of_ne_zero h1p_ne, ← Complex.exp_add]
  have hlog_m : Complex.log (1 - Complex.I) =
      (Real.log (Real.sqrt 2) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hnorm_m, harg_m]
  have hlog_p : Complex.log (1 + Complex.I) =
      (Real.log (Real.sqrt 2) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hnorm_p, harg_p]
  rw [hlog_m, hlog_p]
  have hexp_eq :
      ((Real.log (Real.sqrt 2) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        -(1 - Complex.I * α) +
      ((Real.log (Real.sqrt 2) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        -(1 + Complex.I * α) =
      (-(Real.log 2 : ℂ)) + (Real.pi : ℂ) * α / 2 := by
    have hlog2 : (2 : ℂ) * (Real.log (Real.sqrt 2) : ℂ) = (Real.log 2 : ℂ) := by
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
    push_cast
    linear_combination -hlog2 - (Real.pi : ℂ) * α / 2 * Complex.I_sq
  rw [hexp_eq, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast; ring

/-- Gamma reflection ratio identity used to evaluate the Weber spinor limit:
`2 * Γ(1 - i α / 2) * Γ(1 + i α / 2) / denom = (1 + exp (-π α)) / 2`. -/
theorem gamma_ratio_identity {α : ℂ} (hα : |α.im| < 1 / 2) :
    let denom : ℂ := 4 * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) *
        Complex.Gamma (1 - Complex.I * α)) *
      ((1 + Complex.I) ^ (-(1 + Complex.I * α)) * Complex.Gamma (1 + Complex.I * α))
    denom ≠ 0 ∧
      (2 * Complex.Gamma (1 - Complex.I * α / 2) * Complex.Gamma (1 + Complex.I * α / 2)) /
        denom = (1 + Complex.exp (-(Real.pi : ℂ) * α)) / 2 := by
  intro denom
  have hre1 : 0 < (1 - Complex.I * α).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, sub_neg_eq_add]
    linarith [(abs_lt.mp hα).1]
  have hre2 : 0 < (1 + Complex.I * α).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    linarith [(abs_lt.mp hα).2]
  have hcpow := one_sub_I_mul_one_add_I_cpow α
  have hdenom_eq : denom = 2 * Complex.exp ((Real.pi : ℂ) * α / 2) *
      (Complex.Gamma (1 - Complex.I * α) * Complex.Gamma (1 + Complex.I * α)) := by
    dsimp only [denom]
    linear_combination 4 * Complex.Gamma (1 - Complex.I * α) * Complex.Gamma (1 + Complex.I * α) *
      hcpow
  have hdenom_ne : denom ≠ 0 := by
    rw [hdenom_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hre1) (Complex.Gamma_ne_zero_of_re_pos hre2))
  refine ⟨hdenom_ne, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    rw [hdenom_eq]
    simp [Complex.Gamma_one]
  · have hsin_ne : ∀ c : ℝ, 0 < c → c ≤ 1 →
        Complex.sin ((Real.pi : ℂ) * ((c : ℂ) * (Complex.I * α))) ≠ 0 := by
      intro c hc0 hc1 hzero
      rw [Complex.sin_eq_zero_iff] at hzero
      obtain ⟨k, hk⟩ := hzero
      have hre := congrArg Complex.re hk
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero,
        sub_zero, zero_sub] at hre
      have hk_abs : |(k : ℝ)| < 1 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have h1 : |-(Real.pi * (c * α.im))| = Real.pi * c * |α.im| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hc0]; ring
        have h2 : |((k : ℝ) * Real.pi)| = |(k : ℝ)| * Real.pi := by
          rw [abs_mul, abs_of_pos hpi]
        have h3 : |(k : ℝ)| * Real.pi = Real.pi * c * |α.im| := by
          rw [← h2, ← hre, ← h1]; ring_nf
        have h4 : c * |α.im| < 1 / 2 := by nlinarith [abs_nonneg α.im]
        have h5 : |(k : ℝ)| * Real.pi < Real.pi * (1 / 2) := by nlinarith
        nlinarith
      have hk0 : k = 0 := by
        have hk_lt : (k : ℝ) < 1 := (abs_lt.mp hk_abs).2
        have hk_gt : -1 < (k : ℝ) := (abs_lt.mp hk_abs).1
        have hk1 : k < 1 := by exact_mod_cast hk_lt
        have hk2 : -1 < k := by exact_mod_cast hk_gt
        omega
      subst hk0
      simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hk
      rcases hk with hpi | hrest
      · exact (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hpi
      · rcases hrest with hc' | hia
        · exact (Complex.ofReal_ne_zero.mpr hc0.ne') hc'
        · rcases hia with hI | hα'
          · exact Complex.I_ne_zero hI
          · exact hα0 hα'
    have hrefl : ∀ w : ℂ, w ≠ 0 → Complex.Gamma (1 - w) * Complex.Gamma (1 + w) =
        (Real.pi : ℂ) * w / Complex.sin ((Real.pi : ℂ) * w) := fun w hw ↦ by
      rw [add_comm 1 w, Complex.Gamma_add_one w hw]
      have hmul : Complex.Gamma (1 - w) * (w * Complex.Gamma w) =
          w * (Complex.Gamma w * Complex.Gamma (1 - w)) := by ring
      rw [hmul, Complex.Gamma_mul_Gamma_one_sub w]
      ring
    have h1 : Complex.Gamma (1 - Complex.I * α) * Complex.Gamma (1 + Complex.I * α) =
        (Real.pi : ℂ) * (Complex.I * α) / Complex.sin ((Real.pi : ℂ) * (Complex.I * α)) :=
      hrefl (Complex.I * α) (mul_ne_zero Complex.I_ne_zero hα0)
    have h2 : Complex.Gamma (1 - Complex.I * α / 2) * Complex.Gamma (1 + Complex.I * α / 2) =
        (Real.pi : ℂ) * (Complex.I * α / 2) /
          Complex.sin ((Real.pi : ℂ) * (Complex.I * α / 2)) :=
      hrefl (Complex.I * α / 2) (div_ne_zero (mul_ne_zero Complex.I_ne_zero hα0) (by norm_num))
    have hsin2 : Complex.sin ((Real.pi : ℂ) * (Complex.I * α / 2)) ≠ 0 := by
      have h := hsin_ne (1 / 2) (by norm_num) (by norm_num)
      convert h using 2; push_cast; ring
    have hdouble : Complex.sin ((Real.pi : ℂ) * (Complex.I * α)) =
        2 * Complex.sin ((Real.pi : ℂ) * (Complex.I * α / 2)) *
          Complex.cos ((Real.pi : ℂ) * (Complex.I * α / 2)) := by
      rw [show (Real.pi : ℂ) * (Complex.I * α) =
        2 * ((Real.pi : ℂ) * (Complex.I * α / 2)) by ring]
      exact Complex.sin_two_mul _
    have hcos : Complex.cos ((Real.pi : ℂ) * (Complex.I * α / 2)) =
        (Complex.exp (-(Real.pi : ℂ) * α / 2) + Complex.exp ((Real.pi : ℂ) * α / 2)) / 2 := by
      rw [Complex.cos]
      have ha1 : (Real.pi : ℂ) * (Complex.I * α / 2) * Complex.I =
          -(Real.pi : ℂ) * α / 2 := by linear_combination (Real.pi : ℂ) * α / 2 * Complex.I_sq
      have ha2 : -((Real.pi : ℂ) * (Complex.I * α / 2)) * Complex.I =
          (Real.pi : ℂ) * α / 2 := by linear_combination -ha1
      rw [ha1, ha2]
    rw [hdenom_eq, mul_assoc 2, h2, h1, hdouble]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hexp_ne : Complex.exp ((Real.pi : ℂ) * α / 2) ≠ 0 := Complex.exp_ne_zero _
    have hexp_prod : Complex.exp (-(Real.pi : ℂ) * α / 2) =
        Complex.exp ((Real.pi : ℂ) * α / 2) * Complex.exp (-(Real.pi : ℂ) * α) := by
      rw [← Complex.exp_add]; congr 1; ring
    have harg_rew : (Real.pi : ℂ) * Complex.I * α / 2 = (Real.pi : ℂ) * (Complex.I * α / 2) := by
      ring
    have hsin2' : Complex.sin ((Real.pi : ℂ) * Complex.I * α / 2) ≠ 0 := by
      rwa [harg_rew]
    field_simp [hsin2, hsin2', hexp_ne, hpi_ne, Complex.I_ne_zero, hα0]
    rw [harg_rew, hcos, hexp_prod]
    field_simp [hsin2]
    ring

/-! ### Weber parabolic-cylinder integral representation and ODE -/

private lemma integrableOn_rpow_mul_exp_neg_half_sq {p : ℝ} (hp : -1 < p) (b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-(t ^ 2 / 2) + b * t)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using integrableOn_rpow_mul_exp_neg_mul hp zero_lt_one
  set C : ℝ := Real.exp ((b + 1) ^ 2 / 2)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * Real.exp (-(t ^ 2 / 2) + b * t)) (Ioi 0) :=
    fun t ht ↦ ((Real.continuousAt_rpow_const t p (Or.inl (ne_of_gt ht))).mul
      (by fun_prop)).continuousWithinAt
  refine (h1.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  have hexp : -(t ^ 2 / 2) + b * t ≤ (b + 1) ^ 2 / 2 - t := by
    nlinarith [sq_nonneg (t - (b + 1))]
  calc
    t ^ p * Real.exp (-(t ^ 2 / 2) + b * t)
        ≤ t ^ p * Real.exp ((b + 1) ^ 2 / 2 - t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le _)
    _ = C * (t ^ p * Real.exp (-t)) := by
          dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]; ring

/-- Weber parabolic-cylinder integral
`weberH σ α s = ∫ t in Ioi 0, t ^ (-i α) * exp (-t^2 / 2 + σ (1 - i) s t)`. -/
def weberH (σ : ℝ) (α : ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0,
    (t : ℂ) ^ (-Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))

/-- Defining integral formula for `Complex.weberH`. -/
theorem weberH_def (σ : ℝ) (α : ℂ) (s : ℝ) :
    weberH σ α s = ∫ t : ℝ in Ioi 0,
      (t : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ)) := by
  change (∫ t : ℝ in Ioi 0,
      (t : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))) = _
  rfl

private def weberH1 (σ : ℝ) (α : ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0,
    (t : ℂ) ^ (1 - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))

private def weberH2 (σ : ℝ) (α : ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0,
    (t : ℂ) ^ (2 - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))

/-- First spinor component of the Weber parabolic-cylinder solution to the Cornu--Bloch ODE. -/
def weberU (σ : ℝ) (α : ℂ) (s : ℝ) : ℂ :=
  (σ : ℂ) * (1 - Complex.I) * weberH1 σ α s + 2 * Complex.I * (s : ℂ) * weberH σ α s

/-- Second spinor component of the Weber parabolic-cylinder solution to the Cornu--Bloch ODE. -/
def weberV (σ : ℝ) (α : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) ^ 2) * weberH σ α s

/-- Defining formula for `Complex.weberV`. -/
theorem weberV_def (σ : ℝ) (α : ℂ) (s : ℝ) :
    weberV σ α s = Complex.exp (Complex.I * (s : ℂ) ^ 2) * weberH σ α s := by
  change Complex.exp (Complex.I * (s : ℂ) ^ 2) * weberH σ α s = _
  rfl

/-- Evaluation of `Complex.weberV` at `s = 0`. -/
@[simp] theorem weberV_zero (σ : ℝ) (α : ℂ) : weberV σ α 0 = weberH σ α 0 := by
  simp [weberV_def]

private lemma weber_integrand_re (σ s t : ℝ) :
    (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ)).re =
      -(t ^ 2 / 2) + (σ * s) * t := by
  simp [sq, Complex.mul_re]

private lemma weber_integrand_norm {k : ℕ} {α : ℂ} {σ s t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))‖ =
      t ^ ((k : ℝ) + α.im) * Real.exp (-(t ^ 2 / 2) + (σ * s) * t) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, weber_integrand_re]
  have hre : ((k : ℂ) - Complex.I * α).re = (k : ℝ) + α.im := by
    simp [Complex.mul_re]
  rw [hre]

private lemma integrableOn_weber_integrand (k : ℕ) {α : ℂ} (hα : -1 < (k : ℝ) + α.im) (σ s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ)))
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ)))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact ((Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).mul
      (by fun_prop)).continuousWithinAt
  refine (integrableOn_rpow_mul_exp_neg_half_sq hα (σ * s)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [weber_integrand_norm ht]

private lemma hasDerivAt_weber_family (k : ℕ) {α : ℂ} (hα : -1 < (k : ℝ) + α.im) (σ s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((k : ℂ) - Complex.I * α) *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (x : ℂ) * (t : ℂ)))
      ((σ : ℂ) * (1 - Complex.I) * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((k + 1 : ℕ) : ℂ) - Complex.I * α) *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))) s := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ (t : ℂ) ^ ((k : ℂ) - Complex.I * α) *
    Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (x : ℂ) * (t : ℂ))
  let F' : ℝ → ℝ → ℂ := fun x t ↦ (σ : ℂ) * (1 - Complex.I) *
    ((t : ℂ) ^ (((k + 1 : ℕ) : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (x : ℂ) * (t : ℂ)))
  set b : ℝ := |σ| * (|s| + 1)
  have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun x ↦ (integrableOn_weber_integrand k hα σ x).aestronglyMeasurable
  have hF_int : Integrable (F s) (volume.restrict (Ioi 0)) := integrableOn_weber_integrand k hα σ s
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) :=
    ((integrableOn_weber_integrand (k + 1)
      (by push_cast; linarith) σ s).const_mul _).aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ ↦ ‖(σ : ℂ) * (1 - Complex.I)‖ *
      (t ^ (((k + 1 : ℕ) : ℝ) + α.im) * Real.exp (-(t ^ 2 / 2) + b * t)))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_half_sq (by push_cast; linarith) b).const_mul _
  have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball s 1,
      ‖F' x t‖ ≤ ‖(σ : ℂ) * (1 - Complex.I)‖ *
        (t ^ (((k + 1 : ℕ) : ℝ) + α.im) * Real.exp (-(t ^ 2 / 2) + b * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    rw [mem_Ioi] at ht
    have hx_abs : |x| ≤ |s| + 1 := by
      have hxs : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have htri : |x| ≤ |x - s| + |s| := by
        simpa [sub_add_cancel] using abs_add_le (x - s) s
      linarith
    have hσx : σ * x ≤ b := by
      have h1 : σ * x ≤ |σ * x| := le_abs_self _
      rw [abs_mul] at h1
      have h2 : |σ| * |x| ≤ |σ| * (|s| + 1) := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _)
      exact h1.trans h2
    dsimp only [F']
    rw [norm_mul, weber_integrand_norm ht]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg ht.le _)) (norm_nonneg _)
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball s 1,
      HasDerivAt (fun u : ℝ ↦ F u t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    rw [mem_Ioi] at ht
    dsimp only [F, F']
    have hlin : HasDerivAt (fun u : ℝ ↦ -((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) *
        (u : ℂ) * (t : ℂ)) ((σ : ℂ) * (1 - Complex.I) * (t : ℂ)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      exact (((h1.const_mul ((σ : ℂ) * (1 - Complex.I))).mul_const (t : ℂ)).const_add _).congr_deriv
        (by ring)
    refine (((Complex.hasDerivAt_exp _).comp x hlin).const_mul _).congr_deriv ?_
    have hcpow : (t : ℂ) ^ (((k + 1 : ℕ) : ℂ) - Complex.I * α) =
        (t : ℂ) ^ ((k : ℂ) - Complex.I * α) * (t : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one, show (k : ℂ) + 1 - Complex.I * α =
        ((k : ℂ) - Complex.I * α) + 1 by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)), Complex.cpow_one]
    rw [hcpow]; ring
  have hMain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2
  simpa only [F', integral_const_mul] using hMain

private lemma hasDerivAt_weberH {α : ℂ} (hα : -1 < α.im) (σ s : ℝ) :
    HasDerivAt (weberH σ α) ((σ : ℂ) * (1 - Complex.I) * weberH1 σ α s) s := by
  have h := hasDerivAt_weber_family 0 (by simpa using hα) σ s
  have heq : (fun x : ℝ ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((0 : ℕ) : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (x : ℂ) * (t : ℂ))) =
      weberH σ α := by
    ext x; dsimp only [weberH]; congr 1; ext t; congr 2; simp
  rw [heq] at h
  refine h.congr_deriv ?_
  dsimp only [weberH1]; norm_num

private lemma hasDerivAt_weberH1 {α : ℂ} (hα : -1 < α.im) (σ s : ℝ) :
    HasDerivAt (weberH1 σ α) ((σ : ℂ) * (1 - Complex.I) * weberH2 σ α s) s := by
  have h := hasDerivAt_weber_family 1 (by push_cast; linarith) σ s
  have heq : (fun x : ℝ ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((1 : ℕ) : ℂ) - Complex.I * α) *
      Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (x : ℂ) * (t : ℂ))) =
      weberH1 σ α := by
    ext x; dsimp only [weberH1]; congr 1; ext t; congr 2; simp
  rw [heq] at h
  refine h.congr_deriv ?_
  dsimp only [weberH2]; norm_num

private lemma weber_ibp_identity {α : ℂ} (hα : -1 < α.im) (σ s : ℝ) :
    (1 - Complex.I * α) * weberH σ α s - weberH2 σ α s +
      (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * weberH1 σ α s = 0 := by
  let f0 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-Complex.I * α) *
    Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))
  let f1 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (1 - Complex.I * α) *
    Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))
  let f2 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (2 - Complex.I * α) *
    Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))
  let g : ℝ → ℂ := f1
  let g' : ℝ → ℂ := fun t ↦
    ((1 - Complex.I * α) * f0 t - f2 t) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * f1 t
  have hre_pos : 0 < (1 - Complex.I * α).re := by simp [Complex.mul_re]; linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    rw [mem_Ioi] at ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - Complex.I * α))
        ((1 - Complex.I * α) * (t : ℂ) ^ (-Complex.I * α)) t := by
      have hcp := ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 - Complex.I * α)
        (Or.inl (by simpa using ht))).comp_ofReal
      refine hcp.congr_deriv ?_
      simp only [id_eq, mul_one]; congr 2; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2 / 2) +
        (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (x : ℂ)))
        ((-(t : ℂ) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ)) *
          Complex.exp (-((t : ℂ) ^ 2 / 2) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ))) t := by
      have hpoly : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 2 / 2) +
          (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * (x : ℂ))
          (-(t : ℂ) + (σ : ℂ) * (1 - Complex.I) * (s : ℂ)) t := by
        have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        refine ((((hx.fun_pow 2).div_const 2).neg).fun_add
          (hx.const_mul ((σ : ℂ) * (1 - Complex.I) * (s : ℂ)))).congr_deriv ?_
        ring
      exact ((Complex.hasDerivAt_exp _).comp t hpoly).congr_deriv (by ring)
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [g', f0, f1, f2]
    have hcp2 : (t : ℂ) ^ (2 - Complex.I * α) = (t : ℂ) ^ (1 - Complex.I * α) * (t : ℂ) := by
      rw [show (2 : ℂ) - Complex.I * α = (1 - Complex.I * α) + 1 by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
    rw [hcp2]; ring
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ t ^ (1 + α.im) * Real.exp (-(t ^ 2 / 2) + (σ * s) * t)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      have h := weber_integrand_norm (k := 1) (α := α) (σ := σ) (s := s) ht
      simpa [g, f1] using le_of_eq h
    · have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 + α.im)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < 1 + α.im := by linarith
        have := (Real.continuousAt_rpow_const 0 (1 + α.im) (Or.inr hpos.le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Real.zero_rpow hpos.ne'] using this
      have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2) + (σ * s) * t)) (𝓝[>] 0) (𝓝 1) := by
        have := ((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-(t ^ 2 / 2) + (σ * s) * t)).continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      simpa using h1.mul h2
  have hg_top : Tendsto g atTop (𝓝 0) := by
    set C : ℝ := Real.exp ((σ * s + 1) ^ 2 / 2)
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * (t ^ (1 + α.im) * Real.exp (-t))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h := weber_integrand_norm (k := 1) (α := α) (σ := σ) (s := s) ht
      simp only [Nat.cast_one] at h
      rw [show ‖g t‖ = t ^ (1 + α.im) * Real.exp (-(t ^ 2 / 2) + (σ * s) * t) from h]
      have hexp : -(t ^ 2 / 2) + (σ * s) * t ≤ (σ * s + 1) ^ 2 / 2 - t := by
        nlinarith [sq_nonneg (t - (σ * s + 1))]
      calc
        t ^ (1 + α.im) * Real.exp (-(t ^ 2 / 2) + (σ * s) * t)
            ≤ t ^ (1 + α.im) * Real.exp ((σ * s + 1) ^ 2 / 2 - t) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le _)
        _ = C * (t ^ (1 + α.im) * Real.exp (-t)) := by
              dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]; ring
    · have h0 : Tendsto (fun t : ℝ ↦ t ^ (1 + α.im) * Real.exp (-t)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + α.im) 1 zero_lt_one
      simpa using h0.const_mul C
  have hg0 : g 0 = 0 := by
    dsimp only [g, f1]
    rw [Complex.ofReal_zero,
      Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith),
      zero_mul]
  have hcont0 : ContinuousWithinAt g (Ici 0) 0 := by
    change Tendsto g (𝓝[Ici 0] 0) (𝓝 (g 0))
    have hIci : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
      ext x; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]; exact le_iff_eq_or_lt.trans
        (or_congr eq_comm Iff.rfl)
    rw [hg0, hIci, nhdsWithin_union, nhdsWithin_singleton]
    exact Filter.Tendsto.sup (by rw [← hg0]; exact tendsto_pure_nhds g 0) hg_zero
  have hint0 : IntegrableOn f0 (Ioi 0) volume := by
    have h := integrableOn_weber_integrand 0 (by simpa using hα) σ s
    exact h.congr_fun (fun t _ ↦ by dsimp only [f0]; congr 2; simp) measurableSet_Ioi
  have hint1 : IntegrableOn f1 (Ioi 0) volume := by
    simpa [f1] using integrableOn_weber_integrand 1 (by push_cast; linarith) σ s
  have hint2 : IntegrableOn f2 (Ioi 0) volume := by
    simpa [f2] using integrableOn_weber_integrand 2 (by push_cast; linarith) σ s
  have hg'_int : IntegrableOn g' (Ioi 0) volume :=
    ((hint0.const_mul _).sub hint2).add (hint1.const_mul _)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hg'_int hg_top
  rw [hg0, sub_self] at hFTC
  have hsplit : ∫ t : ℝ in Ioi 0, g' t =
      (1 - Complex.I * α) * weberH σ α s - weberH2 σ α s +
        (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * weberH1 σ α s := by
    have hA : Integrable (fun t ↦ (1 - Complex.I * α) * f0 t - f2 t) (volume.restrict (Ioi 0)) :=
      (hint0.const_mul _).sub hint2
    have hB : Integrable (fun t ↦ (σ : ℂ) * (1 - Complex.I) * (s : ℂ) * f1 t)
        (volume.restrict (Ioi 0)) := hint1.const_mul _
    dsimp only [g']
    rw [integral_add hA hB, integral_sub (hint0.const_mul _) hint2,
      integral_const_mul, integral_const_mul]
    rfl
  rw [← hsplit, hFTC]

/-- The Weber function `weberU σ α` satisfies the first Cornu--Bloch spinor ODE
`U'(s) = -(2 α) exp (-i s^2) V(s)` whenever `σ^2 = 1` and `-1 < α.im`. -/
theorem hasDerivAt_weberU {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ^ 2 = 1) (s : ℝ) :
    HasDerivAt (weberU σ α)
      (-(2 * α) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * weberV σ α s) s := by
  have h1 := (hasDerivAt_weberH1 hα σ s).const_mul ((σ : ℂ) * (1 - Complex.I))
  have hs : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have h2 := (hs.const_mul (2 * Complex.I)).fun_mul (hasDerivAt_weberH hα σ s)
  refine (h1.fun_add h2).congr_deriv ?_
  have hibp := weber_ibp_identity hα σ s
  have hσc : ((σ : ℂ)) ^ 2 = 1 := by exact_mod_cast hσ
  have hexp :
      Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Complex.exp (Complex.I * (s : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  dsimp only [weberV]
  linear_combination (2 * Complex.I) * hibp +
    (1 - Complex.I) ^ 2 * weberH2 σ α s * hσc +
    (weberH2 σ α s + 2 * α * weberH σ α s) * Complex.I_sq +
    (2 * α) * weberH σ α s * hexp

/-- The Weber function `weberV σ α` satisfies the second Cornu--Bloch spinor ODE
`V'(s) = exp (i s^2) U(s)` whenever `-1 < α.im`. -/
theorem hasDerivAt_weberV {α : ℂ} (hα : -1 < α.im) (σ s : ℝ) :
    HasDerivAt (weberV σ α) (Complex.exp (Complex.I * (s : ℂ) ^ 2) * weberU σ α s) s := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) ^ 2))
      (2 * Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) ^ 2)) s := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) ^ 2) (2 * Complex.I * (s : ℂ)) s := by
      have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      exact ((hx.fun_pow 2).const_mul Complex.I).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp _).comp s hpoly).congr_deriv (by ring)
  refine (hexp.fun_mul (hasDerivAt_weberH hα σ s)).congr_deriv ?_
  dsimp only [weberU]; ring

/-- Closed-form initial value of `weberU σ α` at `s = 0`. -/
theorem weberU_zero_eq {α : ℂ} (hα : -1 < α.im) (σ : ℝ) :
    weberU σ α 0 =
      (σ : ℂ) * (1 - Complex.I) * (2 : ℂ) ^ (-Complex.I * α / 2) *
        Complex.Gamma (1 - Complex.I * α / 2) := by
  have hre : 0 < (1 - Complex.I * α / 2).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    linarith
  have hsubst : weberH1 σ α 0 =
      (2 : ℂ) ^ (-Complex.I * α / 2) * Complex.Gamma (1 - Complex.I * α / 2) := by
    dsimp only [weberH1]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    have hG := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := 1 - Complex.I * α / 2)
      (r := 1 / 2) hre (by norm_num)
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ (u : ℂ) ^ (-(Complex.I * α / 2)) *
        Complex.exp (-((1 / 2 : ℝ) * (u : ℂ)))) (p := 2) (by norm_num)
    have hlhs : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - Complex.I * α) *
          Complex.exp (-((t : ℂ) ^ 2 / 2))) =
        (1 / 2 : ℂ) * ∫ t : ℝ in Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * α / 2)) *
            Complex.exp (-((1 / 2 : ℝ) * ((t ^ (2 : ℝ) : ℝ) : ℂ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [mem_Ioi] at ht
      have hsq : (t ^ (2 : ℝ) : ℝ) = t ^ 2 := Real.rpow_two t
      have ht2 : ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 := by push_cast; ring
      have hcpow : ((t ^ 2 : ℝ) : ℂ) ^ (-(Complex.I * α / 2)) = (t : ℂ) ^ (-Complex.I * α) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ht.ne')),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
          ← Complex.ofReal_log (sq_nonneg t), ← Complex.ofReal_log ht.le, Real.log_pow]
        push_cast; congr 1; ring
      have ht1 : (t : ℂ) ^ (1 - Complex.I * α) = (t : ℂ) * (t : ℂ) ^ (-Complex.I * α) := by
        rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
      rw [hsq, hcpow, ht1, ht2]
      simp only [Complex.real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      push_cast; ring_nf
    rw [hlhs, show (∫ t : ℝ in Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * α / 2)) *
            Complex.exp (-((1 / 2 : ℝ) * ((t ^ (2 : ℝ) : ℝ) : ℂ)))) =
        ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-(Complex.I * α / 2)) *
          Complex.exp (-((1 / 2 : ℝ) * (u : ℂ))) from by
      simpa only [smul_mul_assoc] using hcomp]
    have hG' : ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-(Complex.I * α / 2)) *
          Complex.exp (-((1 / 2 : ℝ) * (u : ℂ))) =
        (2 : ℂ) ^ (1 - Complex.I * α / 2) * Complex.Gamma (1 - Complex.I * α / 2) := by
      have hrew : (fun u : ℝ ↦ (u : ℂ) ^ (1 - Complex.I * α / 2 - 1) *
            Complex.exp (-((1 / 2 : ℝ) * (u : ℂ)))) =
          fun u : ℝ ↦ (u : ℂ) ^ (-(Complex.I * α / 2)) *
            Complex.exp (-((1 / 2 : ℝ) * (u : ℂ))) := by
        ext u; congr 2; ring
      rw [← hrew, hG]
      congr 1
      norm_num
    rw [hG', ← mul_assoc, show (1 - Complex.I * α / 2 : ℂ) = 1 + (-Complex.I * α / 2) by ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    ring
  simp only [weberU, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, hsubst]
  ring

/-- The two Weber branches share the same initial value `weberV σ α 0` at `s = 0`. -/
theorem weberV_zero_eq (σ₁ σ₂ : ℝ) (α : ℂ) : weberV σ₁ α 0 = weberV σ₂ α 0 := by
  simp [weberH_def]

/-- The product `weberU (-1) α 0 * star (weberU (-1) (star α) 0)` equals
`2 * Γ(1 - i α / 2) * Γ(1 + i α / 2)`. -/
theorem weberU_zero_mul_star {α : ℂ} (hα : |α.im| < 1 / 2) :
    weberU (-1) α 0 * star (weberU (-1) (star α) 0) =
      2 * Complex.Gamma (1 - Complex.I * α / 2) * Complex.Gamma (1 + Complex.I * α / 2) := by
  have hα_lo : -1 < α.im := by linarith [(abs_lt.mp hα).1]
  have hαs_lo : -1 < (star α).im := by simp; linarith [(abs_lt.mp hα).2]
  rw [weberU_zero_eq hα_lo (-1), weberU_zero_eq hαs_lo (-1)]
  have h2conj : star ((2 : ℂ) ^ (-Complex.I * star α / 2)) = (2 : ℂ) ^ (Complex.I * α / 2) := by
    have h := Complex.cpow_conj (2 : ℂ) (-Complex.I * star α / 2)
      (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne)
    rw [map_ofNat] at h
    change (starRingEnd ℂ) ((2 : ℂ) ^ (-Complex.I * star α / 2)) = _
    rw [← h]
    congr 1
    simp [map_div₀, map_mul, map_neg, Complex.conj_I, map_ofNat]
  have hGconj : star (Complex.Gamma (1 - Complex.I * star α / 2)) =
      Complex.Gamma (1 + Complex.I * α / 2) := by
    rw [Complex.star_def, ← Complex.Gamma_conj]
    congr 1
    simp [map_sub, map_div₀, map_mul, Complex.conj_I, map_ofNat]
    ring
  have h2prod : (2 : ℂ) ^ (-Complex.I * α / 2) * (2 : ℂ) ^ (Complex.I * α / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    have : -Complex.I * α / 2 + Complex.I * α / 2 = 0 := by ring
    rw [this, Complex.cpow_zero]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, star_mul', star_neg, star_one, star_sub]
  rw [h2conj, hGconj, show star Complex.I = -Complex.I by simp [Complex.conj_I], sub_neg_eq_add]
  linear_combination
    (1 - Complex.I) * (1 + Complex.I) * Complex.Gamma (1 - Complex.I * α / 2) *
      Complex.Gamma (1 + Complex.I * α / 2) * h2prod +
    (-Complex.Gamma (1 - Complex.I * α / 2) * Complex.Gamma (1 + Complex.I * α / 2)) *
      Complex.I_sq

/-! ### Asymptotics as `s → +∞` and propagator limits -/

private lemma norm_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-(x : ℂ)) - 1‖ ≤ x := by
  have h1 : Complex.exp (-(x : ℂ)) - 1 = ((Real.exp (-x) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
  have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  linarith [Real.add_one_le_exp (-x)]

private lemma rescaled_exp_re (s u : ℝ) :
    (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)).re =
      -(u ^ 2 / (2 * s ^ 2)) - u := by
  have h : -((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ) =
      ((-(u ^ 2 / (2 * s ^ 2)) - u : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma norm_rescaled_integrand_le {k : ℕ} {α : ℂ} {s u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ))‖ ≤
      u ^ ((k : ℝ) + α.im) * Real.exp (-u) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp, rescaled_exp_re]
  have hre : ((k : ℂ) - Complex.I * α).re = (k : ℝ) + α.im := by simp [Complex.mul_re]
  rw [hre]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hu.le _)
  have : 0 ≤ u ^ 2 / (2 * s ^ 2) := by positivity
  linarith

private lemma integrableOn_rescaled_weber (k : ℕ) {α : ℂ} (hα : -1 < (k : ℝ) + α.im) (s : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((k : ℂ) - Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    exact ((Complex.continuousAt_ofReal_cpow_const u _ (Or.inr (ne_of_gt hu))).mul
      (by fun_prop)).continuousWithinAt
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) + α.im) * Real.exp (-u)) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul hα zero_lt_one).congr_fun (fun u _ ↦ by simp)
      measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_rescaled_integrand_le hu

private lemma weber_neg_rescaled {α : ℂ} {s : ℝ} (hs : 0 < s) :
    (s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s =
      ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) := by
  dsimp only [weberH]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (g := fun u : ℝ ↦ (u : ℂ) ^ (-Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
    0 hs
  rw [mul_zero] at hcomp
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hrhs : ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) =
      (s : ℂ) * ∫ t : ℝ in Ioi 0, ((s * t : ℝ) : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-(((s * t : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) -
          (1 - Complex.I) * ((s * t : ℝ) : ℂ)) := by
    rw [hcomp, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  rw [hrhs, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [mem_Ioi] at ht
  have hpow : ((s * t : ℝ) : ℂ) ^ (-Complex.I * α) =
      (s : ℂ) ^ (-Complex.I * α) * (t : ℂ) ^ (-Complex.I * α) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hs.le]
  have hs1 : (s : ℂ) ^ (1 - Complex.I * α) = (s : ℂ) * (s : ℂ) ^ (-Complex.I * α) := by
    rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
      Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
  have hexp : -(((s * t : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * ((s * t : ℝ) : ℂ) =
      -((t : ℂ) ^ 2 / 2) + ((-1 : ℝ) : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ) := by
    push_cast; field_simp [hs_ne]; ring
  rw [hpow, hs1, hexp]; ring

private lemma norm_weberH_neg_sub_limit {α : ℂ} (hα : -1 < α.im) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s -
        (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α)‖ ≤
      (1 / (2 * s ^ 2)) * Real.Gamma (3 + α.im) := by
  have hre : 0 < (1 - Complex.I * α).re := by simp [Complex.mul_re]; linarith
  have hlim : (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α) =
      ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-Complex.I * α) * Complex.exp (-(1 - Complex.I) * (u : ℂ)) := by
    have h := integral_Ioi_cpow_mul_exp_neg_mul (z := 1 - Complex.I * α) (c := 1 - Complex.I)
      hre (by norm_num)
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    congr 2; ring
  rw [weber_neg_rescaled hs, hlim]
  have hint1 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
      (Ioi 0) volume := by
    have h := integrableOn_rescaled_weber 0 (by simpa using hα) s
    exact h.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
  have hint2 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-Complex.I * α) *
      Complex.exp (-(1 - Complex.I) * (u : ℂ))) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-(1 - Complex.I) * (u : ℂ))) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const u _ (Or.inr (ne_of_gt hu))).mul
        (by fun_prop)).continuousWithinAt
    refine (integrableOn_rpow_mul_exp_neg_mul hα zero_lt_one).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre1 : (-Complex.I * α).re = α.im := by simp [Complex.mul_re]
    have hre2 : (-(1 - Complex.I) * (u : ℂ)).re = -1 * u := by simp [Complex.mul_re]
    rw [hre1, hre2]
  rw [← integral_sub hint1 hint2]
  have hG_int : IntegrableOn (fun u : ℝ ↦ (1 / (2 * s ^ 2)) * (u ^ (2 + α.im) * Real.exp (-u)))
      (Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul (p := 2 + α.im) (r := 1) (by linarith) zero_lt_one
    exact (h.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi).const_mul _
  have hle : ‖∫ u : ℝ in Ioi 0,
      ((u : ℂ) ^ (-Complex.I * α) *
        Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) -
       (u : ℂ) ^ (-Complex.I * α) * Complex.exp (-(1 - Complex.I) * (u : ℂ)))‖ ≤
      ∫ u : ℝ in Ioi 0, (1 / (2 * s ^ 2)) * (u ^ (2 + α.im) * Real.exp (-u)) := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint1.sub hint2).norm hG_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hfac : (u : ℂ) ^ (-Complex.I * α) *
          Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) -
        (u : ℂ) ^ (-Complex.I * α) * Complex.exp (-(1 - Complex.I) * (u : ℂ)) =
        (u : ℂ) ^ (-Complex.I * α) * Complex.exp (-(1 - Complex.I) * (u : ℂ)) *
          (Complex.exp (-(((u ^ 2 / (2 * s ^ 2) : ℝ) : ℂ))) - 1) := by
      have hexp : Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) =
          Complex.exp (-(1 - Complex.I) * (u : ℂ)) *
            Complex.exp (-(((u ^ 2 / (2 * s ^ 2) : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; push_cast; congr 1; ring
      rw [hexp]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre1 : (-Complex.I * α).re = α.im := by simp [Complex.mul_re]
    have hre2 : (-(1 - Complex.I) * (u : ℂ)).re = -u := by simp [Complex.mul_re]
    rw [hre1, hre2]
    have hbound := norm_exp_neg_sub_one_le (x := u ^ 2 / (2 * s ^ 2)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    have hu2 : u ^ α.im * u ^ 2 = u ^ (2 + α.im) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; push_cast; ring_nf
    calc
      u ^ α.im * Real.exp (-u) * (u ^ 2 / (2 * s ^ 2))
          = (1 / (2 * s ^ 2)) * ((u ^ α.im * u ^ 2) * Real.exp (-u)) := by ring
      _ = (1 / (2 * s ^ 2)) * (u ^ (2 + α.im) * Real.exp (-u)) := by rw [hu2]
  refine hle.trans_eq ?_
  rw [integral_const_mul, Real.Gamma_eq_integral (by linarith)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show (3 + α.im - 1 : ℝ) = 2 + α.im by ring, mul_comm]

private lemma norm_weberH1_neg_le {α : ℂ} (hα : -1 < α.im) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s‖ ≤
      (1 / s ^ 2) * Real.Gamma (2 + α.im) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (g := fun u : ℝ ↦ (u : ℂ) ^ (1 - Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
    0 hs
  rw [mul_zero] at hcomp
  have hrew : (s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s =
      (1 / (s : ℂ) ^ 2) * ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (1 - Complex.I * α) *
        Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) := by
    dsimp only [weberH1]
    have hrhs : (1 / (s : ℂ) ^ 2) * ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (1 - Complex.I * α) *
          Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)) =
        (1 / (s : ℂ)) * ∫ t : ℝ in Ioi 0, ((s * t : ℝ) : ℂ) ^ (1 - Complex.I * α) *
          Complex.exp (-(((s * t : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) -
            (1 - Complex.I) * ((s * t : ℝ) : ℂ)) := by
      rw [hcomp, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
      congr 1; field_simp [hs_ne]
    rw [hrhs, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    have hpow : ((s * t : ℝ) : ℂ) ^ (1 - Complex.I * α) =
        (s : ℂ) * (s : ℂ) ^ (-Complex.I * α) * (t : ℂ) ^ (1 - Complex.I * α) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hs.le,
        show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
        Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
    have hexp : -(((s * t : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * ((s * t : ℝ) : ℂ) =
        -((t : ℂ) ^ 2 / 2) + ((-1 : ℝ) : ℂ) * (1 - Complex.I) * (s : ℂ) * (t : ℂ) := by
      push_cast; field_simp [hs_ne]; ring
    rw [hpow, hexp]; field_simp [hs_ne]
  rw [hrew, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  gcongr
  have hint : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (1 - Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
      (Ioi 0) volume := by
    simpa using integrableOn_rescaled_weber 1 (by push_cast; linarith) s
  have hG_int : IntegrableOn (fun u : ℝ ↦ u ^ (1 + α.im) * Real.exp (-u)) (Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul (p := 1 + α.im) (r := 1) (by linarith) zero_lt_one
    exact h.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm hG_int ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa using norm_rescaled_integrand_le (k := 1) (α := α) (s := s) hu
  · rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (2 + α.im - 1 : ℝ) = 1 + α.im by ring, mul_comm]

/-- Quantitative large-`s` asymptotic bound for the decaying Weber spinor `weberU (-1)`. -/
theorem norm_weberU_neg_sub_limit {α : ℂ} (hα : -1 < α.im) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ (-Complex.I * α) * weberU (-1) α s -
        2 * Complex.I * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) *
          Complex.Gamma (1 - Complex.I * α))‖ ≤
      (1 / s ^ 2) * (Real.Gamma (3 + α.im) + 2 * Real.Gamma (2 + α.im)) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hs1 : (s : ℂ) ^ (1 - Complex.I * α) = (s : ℂ) * (s : ℂ) ^ (-Complex.I * α) := by
    rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
      Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
  have hsplit : (s : ℂ) ^ (-Complex.I * α) * weberU (-1) α s -
      2 * Complex.I * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) *
        Complex.Gamma (1 - Complex.I * α)) =
      2 * Complex.I * ((s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s -
        (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α)) -
      (1 - Complex.I) * ((s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s) := by
    dsimp only [weberU]; rw [hs1]; push_cast; ring
  rw [hsplit]
  have hnorm1m : ‖(1 - Complex.I : ℂ)‖ ≤ 2 := by
    have hsq : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (1 - Complex.I : ℂ)]
  have h1 := norm_weberH_neg_sub_limit hα hs
  have h2 := norm_weberH1_neg_le hα hs
  calc
    ‖2 * Complex.I * ((s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s -
          (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α)) -
        (1 - Complex.I) * ((s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s)‖
        ≤ ‖2 * Complex.I * ((s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s -
            (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α))‖ +
          ‖(1 - Complex.I) * ((s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s)‖ := norm_sub_le _ _
    _ = 2 * ‖(s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s -
            (1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α)‖ +
          ‖(1 - Complex.I : ℂ)‖ * ‖(s : ℂ) ^ (-Complex.I * α) * weberH1 (-1) α s‖ := by
          simp only [norm_mul, norm_ofNat, Complex.norm_I, mul_one]
    _ ≤ 2 * ((1 / (2 * s ^ 2)) * Real.Gamma (3 + α.im)) +
          2 * ((1 / s ^ 2) * Real.Gamma (2 + α.im)) := by
          have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
          have hm2 := mul_le_mul hnorm1m h2 (norm_nonneg _) (by norm_num)
          linarith
    _ = (1 / s ^ 2) * (Real.Gamma (3 + α.im) + 2 * Real.Gamma (2 + α.im)) := by ring

/-- Quantitative decay bound for the decaying Weber integral `weberH (-1)` for `s > 0`. -/
theorem norm_weberH_neg_le {α : ℂ} (hα : -1 < α.im) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s‖ ≤ Real.Gamma (1 + α.im) := by
  rw [weber_neg_rescaled hs]
  have hint : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-Complex.I * α) *
      Complex.exp (-((u : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) - (1 - Complex.I) * (u : ℂ)))
      (Ioi 0) volume := by
    have h := integrableOn_rescaled_weber 0 (by simpa using hα) s
    exact h.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
  have hG_int : IntegrableOn (fun u : ℝ ↦ u ^ α.im * Real.exp (-u)) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul hα zero_lt_one).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm hG_int ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa using norm_rescaled_integrand_le (k := 0) (α := α) (s := s) hu
  · rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (1 + α.im - 1 : ℝ) = α.im by ring, mul_comm]

/-- Quantitative `O(1/s)` decay bound for the rescaled Weber spinor component `weberV (-1)`. -/
theorem norm_weberV_neg_le {α : ℂ} (hα : -1 < α.im) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ (-Complex.I * α) * weberV (-1) α s‖ ≤ Real.Gamma (1 + α.im) / s := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 : (s : ℂ) ^ (-Complex.I * α) * weberV (-1) α s =
      Complex.exp (Complex.I * (s : ℂ) ^ 2) *
        (((s : ℂ) ^ (1 - Complex.I * α) * weberH (-1) α s) / (s : ℂ)) := by
    dsimp only [weberV]
    rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
      Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
    field_simp [hs_ne]
  rw [h1, norm_mul, show Complex.I * (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  exact div_le_div_of_nonneg_right (norm_weberH_neg_le hα hs) hs.le

/-- Bilinear conservation pairing `weberU (-1) α` with the adjoint propagator. -/
theorem weber_bilinear_relation {α : ℂ} (hα : |α.im| < 1 / 2) (R : ℝ) :
    weberU (-1) α 0 =
      star (cornuSpinorU (star (8 * α)) 0 R) * weberU (-1) α R +
        (2 * α) * star (cornuSpinorV (star (8 * α)) 0 R) * weberV (-1) α R := by
  have hα_lo : -1 < α.im := by linarith [(abs_lt.mp hα).1]
  have h1 := cornuSpinor_bilinear_const (μ := 8 * α)
    (U := weberU (-1) α) (V := weberV (-1) α)
    (Ua := fun t ↦ star (cornuSpinorU (star (8 * α)) 0 t))
    (Va := fun t ↦ star (cornuSpinorV (star (8 * α)) 0 t))
    (fun s ↦ (hasDerivAt_weberU hα_lo (by norm_num) s).congr_deriv (by ring))
    (fun s ↦ hasDerivAt_weberV hα_lo (-1) s)
    (hasDerivAt_cornuSpinorU_adj (8 * α) 0)
    (hasDerivAt_cornuSpinorV_adj (8 * α) 0)
    0 R
  simp only [cornuSpinorU_self, cornuSpinorV_self, star_one, star_zero, mul_one, mul_zero,
    add_zero] at h1
  rw [h1]; ring

/-- Conjugate bilinear conservation pairing `star (weberU (-1) (star α))` with the propagator. -/
theorem weber_bilinear_relation_adj {α : ℂ} (hα : |α.im| < 1 / 2) (R : ℝ) :
    star (weberU (-1) (star α) 0) =
      cornuSpinorU (8 * α) 0 R * star (weberU (-1) (star α) R) +
        (2 * α) * cornuSpinorV (8 * α) 0 R * star (weberV (-1) (star α) R) := by
  have hαs : |(star α).im| < 1 / 2 := by simpa using hα
  have h := congrArg star (weber_bilinear_relation hαs R)
  simp only [star_add, star_mul', star_star, star_ofNat] at h
  exact h

/-- Conjugate of `(1 - i) ^ (-(1 - i * star α))` equals `(1 + i) ^ (-(1 + i * α))`. -/
theorem star_one_sub_I_cpow (α : ℂ) :
    star ((1 - Complex.I : ℂ) ^ (-(1 - Complex.I * star α))) =
      (1 + Complex.I) ^ (-(1 + Complex.I * α)) := by
  have harg : (1 + Complex.I : ℂ).arg ≠ Real.pi := by
    intro hpi
    have hre := Complex.arg_eq_pi_iff.mp hpi
    norm_num at hre
  have h := Complex.cpow_conj (1 + Complex.I : ℂ) (-(1 - Complex.I * star α)) harg
  rw [show (starRingEnd ℂ) (1 + Complex.I) = 1 - Complex.I by
    simp [Complex.conj_I, sub_eq_add_neg]] at h
  change (starRingEnd ℂ) ((1 - Complex.I : ℂ) ^ (-(1 - Complex.I * star α))) = _
  rw [← h]
  congr 1
  simp [Complex.conj_I]
  ring

/-- **Half-line Cornu--Bloch limit for all nonneg real parameters `μ ≥ 0`**:
`Z(μ; 0, R) → exp (-π * μ / 8)` as `R → +∞`. -/
theorem tendsto_cornuSphereZ_zero_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun R : ℝ ↦ cornuSphereZ (μ : ℂ) 0 R) atTop
      (𝓝 (Complex.exp (-((Real.pi : ℂ) * (μ : ℂ) / 8)))) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp
  set α : ℂ := ((μ / 8 : ℝ) : ℂ)
  have hα_eq : 8 * α = (μ : ℂ) := by dsimp only [α]; push_cast; ring
  have hα_im : |α.im| < 1 / 2 := by simp [α]
  have hα_lo : -1 < α.im := by simp [α]
  have hα_star : star α = α := by simp [α]
  set L : ℂ := 2 * Complex.I * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) *
    Complex.Gamma (1 - Complex.I * α))
  set La : ℂ := star L
  have hU_tend : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R)
      atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := Real.Gamma (3 + α.im) + 2 * Real.Gamma (2 + α.im)
    have hM_pos : 0 < M := by
      dsimp only [M]
      have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 + α.im)
      have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 + α.im)
      linarith
    refine ⟨max 1 (Real.sqrt (M / ε) + 1), fun R hR ↦ ?_⟩
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hR2 : Real.sqrt (M / ε) < R :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
    have hR_pos : 0 < R := by linarith
    rw [dist_eq_norm]
    refine (norm_weberU_neg_sub_limit hα_lo hR_pos).trans_lt ?_
    have hsq : M / ε < R ^ 2 := by
      have h1 := Real.sq_sqrt (div_nonneg hM_pos.le hε.le)
      nlinarith [Real.sqrt_nonneg (M / ε)]
    rw [one_div_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    exact (div_lt_iff₀ hε).mp hsq |>.trans_eq (mul_comm _ _)
  have hRcpow_conj : ∀ {R : ℝ}, 0 < R →
      star ((R : ℂ) ^ (-Complex.I * α)) = (R : ℂ) ^ (Complex.I * α) := fun {R} hR ↦ by
    have h := Complex.cpow_conj (R : ℂ) (-Complex.I * α)
      (by rw [Complex.arg_ofReal_of_nonneg hR.le]; exact Real.pi_pos.ne)
    rw [Complex.conj_ofReal] at h
    rw [Complex.star_def, ← h]
    congr 1
    simp [Complex.conj_I, α, map_ofNat]
  have hUa_tend : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R))
      atTop (𝓝 La) := by
    have hconj := (Complex.continuous_conj.tendsto L).comp hU_tend
    refine hconj.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_apply, ← Complex.star_def, star_mul', hRcpow_conj hR, mul_comm]
  have hV_tend : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ Real.Gamma (1 + α.im) / R) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact norm_weberV_neg_le hα_lo hR
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hVa_tend : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))
      atTop (𝓝 0) := by
    have hconj := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hV_tend
    rw [map_zero] at hconj
    refine hconj.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_apply, ← Complex.star_def, star_mul', hRcpow_conj hR, mul_comm]
  have hV0_bound : ∀ R : ℝ, ‖cornuSpinorV (μ : ℂ) 0 R‖ ≤ 2 / Real.sqrt μ := fun R ↦ by
    have hbi := congrArg Complex.re (cornuSpinor_bilinear_eq_one (μ : ℂ) 0 R)
    have hconj : star (μ : ℂ) = (μ : ℂ) := by simp
    rw [hconj, Complex.star_def,
      show cornuSpinorU (μ : ℂ) 0 R * starRingEnd ℂ (cornuSpinorU (μ : ℂ) 0 R) =
        ((‖cornuSpinorU (μ : ℂ) 0 R‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
      mul_assoc ((μ : ℂ) / 4),
      show cornuSpinorV (μ : ℂ) 0 R * starRingEnd ℂ (cornuSpinorV (μ : ℂ) 0 R) =
        ((‖cornuSpinorV (μ : ℂ) 0 R‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]] at hbi
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.ofReal_im, zero_div, zero_mul, sub_zero, Complex.one_re] at hbi
    have hV2 : ‖cornuSpinorV (μ : ℂ) 0 R‖ ^ 2 ≤ (2 / Real.sqrt μ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hμ, le_div_iff₀ hμ_pos]
      linarith [sq_nonneg ‖cornuSpinorU (μ : ℂ) 0 R‖]
    have hpos_rhs : 0 ≤ 2 / Real.sqrt μ := by positivity
    nlinarith [norm_nonneg (cornuSpinorV (μ : ℂ) 0 R)]
  have hRpow_norm : ∀ {R : ℝ}, 0 < R →
      ‖(R : ℂ) ^ (-Complex.I * α)‖ = 1 ∧ ‖(R : ℂ) ^ (Complex.I * α)‖ = 1 := fun {R} hR ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, Complex.norm_cpow_eq_rpow_re_of_pos hR]
    simp [α]
  have hE1 : Tendsto (fun R : ℝ ↦ (2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
      ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun R : ℝ ↦ ‖2 * α‖ * (2 / Real.sqrt μ) *
        ‖(R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R‖) ?_ ?_
    · filter_upwards with R
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV0_bound R) (norm_nonneg _)) (norm_nonneg _)
    · simpa using (hV_tend.norm).const_mul (‖2 * α‖ * (2 / Real.sqrt μ))
  have hE2 : Tendsto (fun R : ℝ ↦ (2 * α) * cornuSpinorV (μ : ℂ) 0 R *
      ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun R : ℝ ↦ ‖2 * α‖ * (2 / Real.sqrt μ) *
        ‖(R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R)‖) ?_ ?_
    · filter_upwards with R
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV0_bound R) (norm_nonneg _)) (norm_nonneg _)
    · simpa using (hVa_tend.norm).const_mul (‖2 * α‖ * (2 / Real.sqrt μ))
  have hR_E2 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 *
      ((2 * α) * cornuSpinorV (μ : ℂ) 0 R *
        ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun R : ℝ ↦ ‖weberU (-1) α 0‖ * ‖(2 * α) * cornuSpinorV (μ : ℂ) 0 R *
        ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))‖) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul, norm_mul, (hRpow_norm hR).1, one_mul]
    · simpa using (hE2.norm).const_mul ‖weberU (-1) α 0‖
  have hR_E1 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α 0) *
      ((2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
        ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun R : ℝ ↦ ‖star (weberU (-1) α 0)‖ * ‖(2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
        ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)‖) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul, norm_mul, (hRpow_norm hR).2, one_mul]
    · simpa using (hE1.norm).const_mul ‖star (weberU (-1) α 0)‖
  have hprod_id : ∀ R : ℝ, 0 < R →
      cornuSpinorU (μ : ℂ) 0 R * star (cornuSpinorU (μ : ℂ) 0 R) *
          (((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R) *
            ((R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R))) =
        weberU (-1) α 0 * star (weberU (-1) α 0) -
          (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 *
            ((2 * α) * cornuSpinorV (μ : ℂ) 0 R *
              ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))) -
          (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α 0) *
            ((2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
              ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) +
          ((2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
              ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) *
            ((2 * α) * cornuSpinorV (μ : ℂ) 0 R *
              ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))) := fun R hR ↦ by
    have h1 := weber_bilinear_relation hα_im R
    have h2 := weber_bilinear_relation_adj hα_im R
    rw [hα_eq, show star (μ : ℂ) = (μ : ℂ) by simp] at h1
    rw [hα_eq, hα_star] at h2
    have hRpow : (R : ℂ) ^ (-Complex.I * α) * (R : ℂ) ^ (Complex.I * α) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hR.ne'), neg_mul, neg_add_cancel,
        Complex.cpow_zero]
    have h1' : star (cornuSpinorU (μ : ℂ) 0 R) * ((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R) =
        (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 -
          (2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
            ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R) := by
      linear_combination -(R : ℂ) ^ (-Complex.I * α) * h1
    have h2' : cornuSpinorU (μ : ℂ) 0 R * ((R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R)) =
        (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α 0) -
          (2 * α) * cornuSpinorV (μ : ℂ) 0 R *
            ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R)) := by
      linear_combination -(R : ℂ) ^ (Complex.I * α) * h2
    linear_combination
      (cornuSpinorU (μ : ℂ) 0 R * ((R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R))) * h1' +
      ((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 -
        (2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
          ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) * h2' +
      weberU (-1) α 0 * star (weberU (-1) α 0) * hRpow
  have hnum_tend : Tendsto (fun R : ℝ ↦
      cornuSpinorU (μ : ℂ) 0 R * star (cornuSpinorU (μ : ℂ) 0 R) *
        (((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R) *
          ((R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R))))
      atTop (𝓝 (weberU (-1) α 0 * star (weberU (-1) α 0))) := by
    have hrhs : Tendsto (fun R : ℝ ↦
        weberU (-1) α 0 * star (weberU (-1) α 0) -
          (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 *
            ((2 * α) * cornuSpinorV (μ : ℂ) 0 R *
              ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))) -
          (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α 0) *
            ((2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
              ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) +
          ((2 * α) * star (cornuSpinorV (μ : ℂ) 0 R) *
              ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)) *
            ((2 * α) * cornuSpinorV (μ : ℂ) 0 R *
              ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) α R))))
        atTop (𝓝 (weberU (-1) α 0 * star (weberU (-1) α 0))) := by
      simpa using (((tendsto_const_nhds.sub hR_E2).sub hR_E1).add (hE1.mul hE2))
    refine hrhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hprod_id R hR).symm
  have hLLa : L * La =
      4 * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) * Complex.Gamma (1 - Complex.I * α)) *
        ((1 + Complex.I) ^ (-(1 + Complex.I * α)) * Complex.Gamma (1 + Complex.I * α)) := by
    have hconj1m : star ((1 - Complex.I : ℂ) ^ (-(1 - Complex.I * α))) =
        (1 + Complex.I) ^ (-(1 + Complex.I * α)) := by
      have h := star_one_sub_I_cpow α
      rwa [hα_star] at h
    have hconjG : star (Complex.Gamma (1 - Complex.I * α)) = Complex.Gamma (1 + Complex.I * α) := by
      rw [Complex.star_def, ← Complex.Gamma_conj]
      congr 1; simp [Complex.conj_I, α, map_ofNat]
    dsimp only [La, L]
    simp only [star_mul', star_ofNat]
    rw [show star Complex.I = -Complex.I by simp [Complex.conj_I], hconj1m, hconjG]
    linear_combination -4 * (1 - Complex.I) ^ (-(1 - Complex.I * α)) *
      Complex.Gamma (1 - Complex.I * α) * (1 + Complex.I) ^ (-(1 + Complex.I * α)) *
      Complex.Gamma (1 + Complex.I * α) * Complex.I_sq
  obtain ⟨hdenom_ne, hratio⟩ := gamma_ratio_identity hα_im
  have hLLa_ne : L * La ≠ 0 := by rwa [hLLa]
  have hden_tend : Tendsto (fun R : ℝ ↦
      ((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R) *
        ((R : ℂ) ^ (Complex.I * α) * star (weberU (-1) α R))) atTop (𝓝 (L * La)) :=
    hU_tend.mul hUa_tend
  have hU2_tend : Tendsto (fun R : ℝ ↦
      cornuSpinorU (μ : ℂ) 0 R * star (cornuSpinorU (μ : ℂ) 0 R))
      atTop (𝓝 ((weberU (-1) α 0 * star (weberU (-1) α 0)) / (L * La))) := by
    have hdiv := hnum_tend.div hden_tend hLLa_ne
    refine hdiv.congr' ?_
    filter_upwards [hden_tend.eventually_ne hLLa_ne] with R hRne
    exact mul_div_cancel_right₀ _ hRne
  have hlim_eq : (weberU (-1) α 0 * star (weberU (-1) α 0)) / (L * La) =
      (1 + Complex.exp (-((Real.pi : ℂ) * (μ : ℂ) / 8))) / 2 := by
    have hnum_eq := weberU_zero_mul_star hα_im
    rw [hα_star] at hnum_eq
    rw [hnum_eq, hLLa, hratio]
    have harg : -(Real.pi : ℂ) * α = -((Real.pi : ℂ) * (μ : ℂ) / 8) := by
      dsimp only [α]; push_cast; ring
    rw [harg]
  have hZ_tend : Tendsto (fun R : ℝ ↦
      2 * (cornuSpinorU (μ : ℂ) 0 R * star (cornuSpinorU (μ : ℂ) 0 R)) - 1)
      atTop (𝓝 (Complex.exp (-((Real.pi : ℂ) * (μ : ℂ) / 8)))) := by
    have h := (hU2_tend.const_mul (2 : ℂ)).sub (tendsto_const_nhds (x := (1 : ℂ)))
    rw [hlim_eq] at h
    convert h using 2
    ring
  refine hZ_tend.congr fun R ↦ ?_
  rw [cornuSphereZ_def, show star (μ : ℂ) = (μ : ℂ) by simp, mul_assoc]

end Complex

namespace Real

/-- **Half-line Cornu--Bloch propagator limit** for all real `lam : ℝ`:
`cornuSphereZ lam (-R) 0 → exp (-π * lam ^ 2 / 8)` as `R → +∞`. -/
theorem tendsto_cornuSphereZ_neg_zero (lam : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.cornuSphereZ lam (-R) 0) atTop
      (𝓝 (Real.exp (-(Real.pi * lam ^ 2 / 8)))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (Complex.tendsto_cornuSphereZ_zero_of_nonneg (sq_nonneg lam))
  have hlim : (Complex.exp (-((Real.pi : ℂ) * ((lam ^ 2 : ℝ) : ℂ) / 8))).re =
      Real.exp (-(Real.pi * lam ^ 2 / 8)) := by
    rw [show -((Real.pi : ℂ) * ((lam ^ 2 : ℝ) : ℂ) / 8) =
      ((-(Real.pi * lam ^ 2 / 8) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [hlim] at h
  refine h.congr fun R ↦ ?_
  change (Complex.cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) 0 R).re = Real.cornuSphereZ lam (-R) 0
  rw [Real.cornuSphereZ_neg_zero, Real.cornuSphereZ_def]

/-- **Symmetric Cornu--Bloch propagator limit** for all real `lam : ℝ`:
`cornuSphereZ lam (-R) R → 2 * exp (-π * lam ^ 2 / 4) - 1` as `R → +∞`. -/
theorem tendsto_cornuSphereZ_symm (lam : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.cornuSphereZ lam (-R) R) atTop
      (𝓝 (2 * Real.exp (-(Real.pi * lam ^ 2 / 4)) - 1)) := by
  have h0 := Real.tendsto_cornuSphereZ_neg_zero lam
  have hsq : Tendsto (fun R : ℝ ↦ 2 * Real.cornuSphereZ lam (-R) 0 ^ 2 - 1) atTop
      (𝓝 (2 * Real.exp (-(Real.pi * lam ^ 2 / 8)) ^ 2 - 1)) :=
    ((h0.pow 2).const_mul 2).sub tendsto_const_nhds
  have hexp : Real.exp (-(Real.pi * lam ^ 2 / 8)) ^ 2 = Real.exp (-(Real.pi * lam ^ 2 / 4)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  refine hsq.congr fun R ↦ ?_
  rw [Real.cornuSphereZ_neg_self, Real.cornuSphereZ_neg_zero]

end Real
