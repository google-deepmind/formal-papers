module

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExtra
public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Smoothed Incomplete-Gamma Representations of $\zeta(s)$ and $Z(t)$ (Paris–Cang 1997)

Formalizes the exponentially smoothed upper incomplete Gamma expansion of the completed Riemann
zeta function $\Lambda(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$ (Paris–Cang 1997)
for $\mathrm{Re}(\alpha) > 0$, its boundary limit $\alpha \to i$ via dominated convergence, and
its specialization to Hardy's critical-line function $Z(t)$, together with concrete evaluations and
sharpness witnesses.

## Main declarations

- `Complex.integral_Ioi_one_cpow_mul_exp_neg`, `Complex.hasSum_integral_Ioi_one_jacobiTheta`:
  tail Mellin integrals on $(1, \infty)$ evaluated via `Complex.slitUpperIncompleteGamma` and
  termwise integration of `jacobiTheta`.
- `Complex.completedRiemannZeta_eq_parisCang_slitUpperIncompleteGamma`,
  `Complex.completedRiemannZeta_eq_parisCang_regularizedUpperGamma`,
  `Complex.completedRiemannZeta_eq_parisCang_regularizedUpperGamma_of_mem_strip`,
  `Complex.riemannZeta_eq_parisCang_regularizedUpperGamma`:
  Paris–Cang smoothed representations for $\mathrm{Re}(\alpha) > 0$.
- `Complex.summable_norm_parisCang_term`, `Complex.summable_norm_parisCang_term_at_I`,
  `Complex.summable_norm_parisCang_regularizedUpperGamma_term`,
  `Complex.not_summable_cpow_criticalLine`, `Complex.completedRiemannZeta_eq_parisCang_at_I`,
  `Complex.completedRiemannZeta_eq_parisCang_at_I_regularizedUpperGamma`,
  `Complex.completedRiemannZeta_eq_parisCang_at_I_of_mem_strip`:
  quadratic-exponential-phase summability on $\mathrm{Re}(\alpha) \ge 0$, boundary continuation
  $\alpha = \varepsilon + i \to i$, and divergence of the unsmoothed Dirichlet series on the
  critical line.
- `RiemannSiegel.Gammaℝ_criticalLine_div_norm`,
  `RiemannSiegel.ofReal_hardyZ_eq_exp_I_theta_mul_completedRiemannZeta`,
  `RiemannSiegel.hardyZ_eq_parisCang`, `RiemannSiegel.hardyZ_eq_parisCang_real`,
  `RiemannSiegel.re_I_cpow_div_criticalLine`, `RiemannSiegel.hardyZ_eq_parisCang_explicit`:
  real symmetric representation of `_root_.hardyZ t` with explicit trigonometric polar term.
- `Complex.parisCang_two_one_witness`,
  `Complex.parisCang_two_at_I_witness`, `Complex.not_summable_parisCang_at_zero`,
  `RiemannSiegel.hardyZ_zero_eq_parisCang_explicit`:
  concrete special-value evaluations and sharpness witnesses.

## References

* R B Paris, *An asymptotic approximation for the Riemann zeta function revisited*,
  arXiv:2203.07863 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### 1. Tail Mellin integrals and termwise Jacobi theta expansion -/

private lemma eqOn_re_pos_of_ofReal_pos_eq {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ x : ℝ, 0 < x → f x = g x) : EqOn f g {z : ℂ | 0 < z.re} := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (1 : ℂ)) (by simp) ?_
  have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h0
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact htend.frequently
    (Frequently.of_forall fun n ↦ h ((1 : ℝ) + 1 / ((n : ℝ) + 1)) (by positivity))

private lemma pi_nat_sq_mul_mem_slitPlane {α : ℂ} (hα : 0 < α.re) (n : ℕ) :
    (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α ∈ slitPlane := by
  have h1 : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α =
      ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * α := by push_cast; ring
  rw [h1]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
    rw [re_ofReal_mul]; exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos (by positivity))) hα))

private lemma pi_nat_sq_mul_I_mem_slitPlane (n : ℕ) :
    (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I ∈ slitPlane := by
  have h1 : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I =
      ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1]
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [Complex.mul_I_im, Complex.ofReal_re]
  exact mul_ne_zero Real.pi_pos.ne' (sq_pos_of_pos (by positivity)).ne'

private lemma pi_nat_sq_div_I_mem_slitPlane (n : ℕ) :
    (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I ∈ slitPlane := by
  have h1 : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I =
      -(((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * I) := by
    rw [div_eq_mul_inv, inv_I]; push_cast; ring
  rw [h1]
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re, neg_ne_zero]
  exact mul_ne_zero Real.pi_pos.ne' (sq_pos_of_pos (by positivity)).ne'

private lemma integrableOn_Ioi_one_cpow_mul_exp_neg (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))) (Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)))
      (Ioi 1) :=
    ContinuousOn.mul (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t (a - 1)
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt)
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * t)).continuousOn
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re) (c := z.re) (a := 1) hz
    zero_lt_one).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), sub_re, one_re,
    Complex.norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

/-- Tail Mellin integral of `exp (-z t)` on `(1, ∞)` in terms of `Complex.slitUpperIncompleteGamma`,
valid for every `a : ℂ` and every `z : ℂ` with `0 < z.re`. -/
theorem integral_Ioi_one_cpow_mul_exp_neg (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)) =
      z ^ (-a) * slitUpperIncompleteGamma a z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t : ℂ) ^ a * Complex.exp (-w * (t : ℂ)))
  have hdiff_L : DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t in Ioi (1 : ℝ), F w t)
      {w : ℂ | 0 < w.re} := by
    intro w₀ (hw₀ : 0 < w₀.re)
    have hr : 0 < w₀.re / 2 := half_pos hw₀
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 1)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw₀] with w hw
      exact (integrableOn_Ioi_one_cpow_mul_exp_neg a hw).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 1)) :=
      (integrableOn_Ioi_one_cpow_mul_exp_neg (a + 1) hw₀).neg.aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; simp [F'])
    have hbound_int : Integrable (fun t : ℝ ↦ t ^ ((a.re + 1) - 1) * Real.exp (-(w₀.re / 2 * t)))
        (volume.restrict (Ioi 1)) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 1) (c := w₀.re / 2) (a := 1)
        hr zero_lt_one
    have hbound_le : ∀ᵐ t ∂(volume.restrict (Ioi 1)),
        ∀ w ∈ Metric.ball w₀ (w₀.re / 2), ‖F' w t‖ ≤
          t ^ ((a.re + 1) - 1) * Real.exp (-(w₀.re / 2 * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hdw : ‖w - w₀‖ < w₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre : w₀.re / 2 ≤ w.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (w - w₀)).trans hdw.le)).1
        rw [sub_re] at h1; linarith
      dsimp only [F']
      rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
        neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg ht0.le _)
    have hderiv_at : ∀ᵐ t ∂(volume.restrict (Ioi 1)),
        ∀ w ∈ Metric.ball w₀ (w₀.re / 2), HasDerivAt (fun u ↦ F u t) (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hhexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
          (Complex.exp (-w * (t : ℂ)) * (-(t : ℂ))) w := by
        simpa using ((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp
      refine (hhexp.const_mul ((t : ℂ) ^ (a - 1))).congr_deriv ?_
      have hpow : (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ a := by
        calc (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ (a - 1) * (t : ℂ) ^ (1 : ℂ) := by
              rw [Complex.cpow_one]
          _ = (t : ℂ) ^ ((a - 1) + 1) := (Complex.cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ a := by rw [sub_add_cancel]
      dsimp only [F']
      linear_combination -(Complex.exp (-w * (t : ℂ)) * hpow)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
      hF_meas (integrableOn_Ioi_one_cpow_mul_exp_neg a hw₀) hF'_meas hbound_le hbound_int
      hderiv_at).2.differentiableAt.differentiableWithinAt
  have hdiff_R : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-a) * slitUpperIncompleteGamma a w)
      {w : ℂ | 0 < w.re} := by
    intro w (hw : 0 < w.re)
    have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact (((hasDerivAt_id w).cpow_const (c := -a) hw_slit).differentiableAt.mul
      (hasDerivAt_slitUpperIncompleteGamma a hw_slit).differentiableAt).differentiableWithinAt
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine eqOn_re_pos_of_ofReal_pos_eq (hdiff_L.analyticOnNhd hopen) (hdiff_R.analyticOnNhd hopen)
    (fun x hx ↦ ?_) hz
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let g : ℝ → ℂ := fun u ↦ ((x : ℂ) + (u : ℂ)) ^ (a - 1) * Complex.exp (-((x : ℂ) + (u : ℂ)))
  have hscale : slitUpperIncompleteGamma a (x : ℂ) = (x : ℂ) * ∫ v in Ioi (0 : ℝ), g (x * v) := by
    rw [slitUpperIncompleteGamma_def]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 hx
    rw [mul_zero, Complex.real_smul] at hcomp
    calc ∫ u in Ioi (0 : ℝ), g u
        = (x : ℂ) * (((x⁻¹ : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), g u) := by
          rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hxne, one_mul]
      _ = (x : ℂ) * ∫ v in Ioi (0 : ℝ), g (x * v) := by rw [← hcomp]
  have hshift : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-(x : ℂ) * (t : ℂ)) =
      ∫ v in Ioi (0 : ℝ), ((v + 1 : ℝ) : ℂ) ^ (a - 1) *
        Complex.exp (-(x : ℂ) * ((v + 1 : ℝ) : ℂ)) := by
    let φ : ℝ → ℂ := (Ioi (1 : ℝ)).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-(x : ℂ) * (t : ℂ)))
    have heq : ∫ t : ℝ, φ (t + 1) = ∫ t : ℝ, φ t :=
      MeasureTheory.integral_add_right_eq_self (μ := volume) φ 1
    rw [← integral_indicator measurableSet_Ioi]
    change ∫ t : ℝ, φ t = _
    rw [← heq, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : 0 < v <;>
      simp [φ, hv, show 1 < v + 1 ↔ 0 < v by constructor <;> intro h <;> linarith]
  rw [hscale, ← mul_assoc, hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  have hx_mul : (x : ℂ) + ((x * v : ℝ) : ℂ) = (x : ℂ) * ((v + 1 : ℝ) : ℂ) := by push_cast; ring
  have hcpow_mul : ((x : ℂ) * ((v + 1 : ℝ) : ℂ)) ^ (a - 1) =
      (x : ℂ) ^ (a - 1) * ((v + 1 : ℝ) : ℂ) ^ (a - 1) :=
    Complex.ofReal_mul_cpow hx.le _ (a - 1)
  have hpow_cancel : (x : ℂ) ^ (-a) * (x : ℂ) * (x : ℂ) ^ (a - 1) = 1 := by
    calc (x : ℂ) ^ (-a) * (x : ℂ) * (x : ℂ) ^ (a - 1)
        = (x : ℂ) ^ (-a) * (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (a - 1) := by rw [Complex.cpow_one]
      _ = (x : ℂ) ^ (-a + 1 + (a - 1)) := by
          rw [Complex.cpow_add _ _ hxne, Complex.cpow_add _ _ hxne]
      _ = 1 := by ring_nf; exact Complex.cpow_zero _
  dsimp only [g]
  rw [hx_mul, hcpow_mul]
  calc ((v + 1 : ℝ) : ℂ) ^ (a - 1) * Complex.exp (-(x : ℂ) * ((v + 1 : ℝ) : ℂ))
      = ((x : ℂ) ^ (-a) * (x : ℂ) * (x : ℂ) ^ (a - 1)) *
          (((v + 1 : ℝ) : ℂ) ^ (a - 1) * Complex.exp (-((x : ℂ) * ((v + 1 : ℝ) : ℂ)))) := by
        rw [hpow_cancel, one_mul, neg_mul]
    _ = _ := by ring

private lemma jacobiTheta_sub_one_div_two_bound {α : ℂ} (hα : 0 < α.re) {t : ℝ} (ht : 1 ≤ t) :
    ‖(jacobiTheta (I * α * (t : ℂ)) - 1) / 2‖ ≤
      (1 - Real.exp (-Real.pi * α.re))⁻¹ * Real.exp (-(Real.pi * α.re * t)) := by
  have him : (I * α * (t : ℂ)).im = α.re * t := by
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, mul_re, ofReal_re, ofReal_im,
      mul_zero]
  have htheta := norm_jacobiTheta_sub_one_le
    (by rw [him]; exact mul_pos hα (zero_lt_one.trans_le ht))
  rw [him] at htheta
  have hlt1 : Real.exp (-Real.pi * α.re) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hα)
  have hden_pos : 0 < 1 - Real.exp (-Real.pi * α.re) := sub_pos.mpr hlt1
  have hpa : 0 < Real.pi * α.re := mul_pos Real.pi_pos hα
  have hden_le : 1 - Real.exp (-Real.pi * α.re) ≤ 1 - Real.exp (-Real.pi * (α.re * t)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  rw [norm_div, Complex.norm_two]
  calc ‖jacobiTheta (I * α * (t : ℂ)) - 1‖ / 2
      ≤ (2 / (1 - Real.exp (-Real.pi * (α.re * t))) * Real.exp (-Real.pi * (α.re * t))) / 2 :=
        div_le_div_of_nonneg_right htheta zero_le_two
    _ = (1 - Real.exp (-Real.pi * (α.re * t)))⁻¹ * Real.exp (-(Real.pi * α.re * t)) := by ring_nf
    _ ≤ (1 - Real.exp (-Real.pi * α.re))⁻¹ * Real.exp (-(Real.pi * α.re * t)) := by gcongr

private lemma integrableOn_Ioi_one_cpow_mul_jacobiTheta (a : ℂ) {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * α * (t : ℂ)) - 1) / 2)) (Ioi 1) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * α * (t : ℂ)) - 1) / 2)) (Ioi 1) := by
    refine ContinuousOn.mul (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t (a - 1)
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) fun t ht ↦ ?_
    have him : 0 < (I * α * (t : ℂ)).im := by
      simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, mul_re, ofReal_re, ofReal_im,
        mul_zero]
      exact mul_pos hα (zero_lt_one.trans ht)
    exact (((continuousAt_jacobiTheta him).comp (f := fun u : ℝ ↦ I * α * (u : ℂ))
      (by fun_prop : Continuous fun u : ℝ ↦ I * α * (u : ℂ)).continuousAt).sub
      continuousAt_const).div_const 2 |>.continuousWithinAt
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (1 - Real.exp (-Real.pi * α.re))⁻¹ *
        (t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re * t)))) (Ioi 1) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re) (c := Real.pi * α.re) (a := 1)
      (mul_pos Real.pi_pos hα) zero_lt_one).const_mul (1 - Real.exp (-Real.pi * α.re))⁻¹
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (jacobiTheta_sub_one_div_two_bound hα ht.le)
    (Real.rpow_nonneg ht0.le _)

private lemma differentiable_integral_Ioi_one_jacobiTheta {α : ℂ} (hα : 0 < α.re) :
    Differentiable ℂ
      (fun a : ℂ ↦ ∫ t in Ioi (1 : ℝ),
        (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * α * (t : ℂ)) - 1) / 2)) := by
  intro a₀
  let θ : ℝ → ℂ := fun t ↦ (jacobiTheta (I * α * (t : ℂ)) - 1) / 2
  let F : ℂ → ℝ → ℂ := fun a t ↦ (t : ℂ) ^ (a - 1) * θ t
  let F' : ℂ → ℝ → ℂ := fun a t ↦ (t : ℂ) ^ (a - 1) * Complex.log (t : ℂ) * θ t
  let C : ℝ := (1 - Real.exp (-Real.pi * α.re))⁻¹
  have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (F a) (volume.restrict (Ioi 1)) :=
    Eventually.of_forall fun a ↦
      (integrableOn_Ioi_one_cpow_mul_jacobiTheta a hα).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi 1)) := by
    have hθ_meas : AEStronglyMeasurable θ (volume.restrict (Ioi 1)) := by
      simpa [θ] using (integrableOn_Ioi_one_cpow_mul_jacobiTheta 1 hα).aestronglyMeasurable
    have hlog : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (a₀ - 1) * Complex.log (t : ℂ)) (Ioi 1) :=
      fun t ht ↦ ((Complex.continuousAt_ofReal_cpow_const t (a₀ - 1)
        (Or.inr (zero_lt_one.trans ht).ne')).mul (Complex.continuous_ofReal.continuousAt.clog
          (Complex.ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht)))).continuousWithinAt
    exact (hlog.aestronglyMeasurable measurableSet_Ioi).mul hθ_meas
  have hbound_int : Integrable
      (fun t : ℝ ↦ C * (t ^ ((a₀.re + 2) - 1) * Real.exp (-(Real.pi * α.re * t))))
      (volume.restrict (Ioi 1)) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a₀.re + 2) (c := Real.pi * α.re) (a := 1)
      (mul_pos Real.pi_pos hα) zero_lt_one).const_mul C
  have hbound_le : ∀ᵐ t ∂(volume.restrict (Ioi 1)),
      ∀ a ∈ Metric.ball a₀ 1, ‖F' a t‖ ≤
        C * (t ^ ((a₀.re + 2) - 1) * Real.exp (-(Real.pi * α.re * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) a ha
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hda : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have hare : a.re - 1 ≤ a₀.re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (a - a₀)).trans hda.le)).2
      rw [sub_re] at h1; linarith
    have hpow : ‖(t : ℂ) ^ (a - 1)‖ ≤ t ^ a₀.re := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.le hare
    have hlog : ‖Complex.log (t : ℂ)‖ ≤ t := by
      rw [← Complex.ofReal_log ht0.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg ht.le)]
      linarith [Real.log_le_sub_one_of_pos ht0]
    have hθ : ‖θ t‖ ≤ C * Real.exp (-(Real.pi * α.re * t)) :=
      jacobiTheta_sub_one_div_two_bound hα ht.le
    have hmul_pow : t ^ a₀.re * t = t ^ ((a₀.re + 2) - 1) := by
      rw [show (a₀.re + 2) - 1 = a₀.re + 1 by ring, Real.rpow_add_one ht0.ne']
    dsimp only [F']; rw [norm_mul, norm_mul]
    calc ‖(t : ℂ) ^ (a - 1)‖ * ‖Complex.log (t : ℂ)‖ * ‖θ t‖
        ≤ t ^ a₀.re * t * (C * Real.exp (-(Real.pi * α.re * t))) := by gcongr
      _ = C * (t ^ ((a₀.re + 2) - 1) * Real.exp (-(Real.pi * α.re * t))) := by rw [hmul_pow]; ring
  have hderiv_at : ∀ᵐ t ∂(volume.restrict (Ioi 1)),
      ∀ a ∈ Metric.ball a₀ 1, HasDerivAt (fun w ↦ F w t) (F' a t) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) a _
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    refine (((((hasDerivAt_id' a).sub_const 1).const_cpow (Or.inl ht0)).mul_const
      (θ t))).congr_deriv ?_
    dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a₀ zero_lt_one)
    hF_meas (integrableOn_Ioi_one_cpow_mul_jacobiTheta a₀ hα) hF'_meas hbound_le hbound_int
    hderiv_at).2.differentiableAt

/-- Termwise Mellin expansion on `(1, ∞)` of `(jacobiTheta (I * α * t) - 1) / 2` into
`Complex.slitUpperIncompleteGamma`, valid for every `a : ℂ` and every `α : ℂ` with `0 < α.re`. -/
theorem hasSum_integral_Ioi_one_jacobiTheta (a : ℂ) {α : ℂ} (hα : 0 < α.re) :
    HasSum
      (fun n : ℕ ↦ (Real.pi : ℂ) ^ (-a) * α ^ (-a) *
        ((n + 1 : ℂ) ^ (-2 * a) *
          slitUpperIncompleteGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)))
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * α * (t : ℂ)) - 1) / 2)) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (a - 1) * Complex.exp (-((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) * (t : ℂ))
  have hc_re (n : ℕ) : 0 < ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α).re := by
    have h1 : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α =
        ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * α := by push_cast; ring
    rw [h1, re_ofReal_mul]
    exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos (by positivity))) hα
  have hF_int (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 1)) :=
    integrableOn_Ioi_one_cpow_mul_exp_neg a (hc_re n)
  let r : ℝ := Real.exp (-(Real.pi * α.re / 2))
  have hr_lt : r < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos Real.pi_pos hα) zero_lt_two))
  let I₀ : ℝ := ∫ t in Ioi (1 : ℝ), t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re / 2 * t))
  have hI₀_int : IntegrableOn (fun t : ℝ ↦ t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re / 2 * t)))
      (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re) (c := Real.pi * α.re / 2) (a := 1)
      (div_pos (mul_pos Real.pi_pos hα) zero_lt_two) zero_lt_one
  have hnorm_le (n : ℕ) : ∫ t in Ioi (1 : ℝ), ‖F n t‖ ≤ I₀ * r ^ (n + 1) := by
    have hest : ∀ᵐ t ∂(volume.restrict (Ioi 1)),
        ‖F n t‖ ≤ r ^ (n + 1) * (t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re / 2 * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hre : ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α).re =
          Real.pi * ((n : ℝ) + 1) ^ 2 * α.re := by
        have h1 : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α =
            ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * α := by push_cast; ring
        rw [h1, re_ofReal_mul]
      have hnorm_F : ‖F n t‖ =
          t ^ (a.re - 1) * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * α.re * t)) := by
        dsimp only [F]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Complex.norm_exp,
          neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hre]
      have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hpa : 0 < Real.pi * α.re := mul_pos Real.pi_pos hα
      have h1 : (Real.pi * α.re / 2) * ((n : ℝ) + 1) ≤
          (Real.pi * α.re / 2) * (((n : ℝ) + 1) ^ 2 * t) :=
        mul_le_mul_of_nonneg_left (hn1.trans (le_mul_of_one_le_right (by positivity) ht.le))
          (by positivity)
      have h2 : (Real.pi * α.re / 2) * t ≤ (Real.pi * α.re / 2) * (((n : ℝ) + 1) ^ 2 * t) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht0.le (by nlinarith [hn1]))
          (by positivity)
      have hsplit : -(Real.pi * ((n : ℝ) + 1) ^ 2 * α.re * t) ≤
          -(Real.pi * α.re / 2) * ((n + 1 : ℕ) : ℝ) + -(Real.pi * α.re / 2 * t) := by
        push_cast; linarith
      have hexp_le : Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * α.re * t)) ≤
          r ^ (n + 1) * Real.exp (-(Real.pi * α.re / 2 * t)) := by
        rw [show r ^ (n + 1) = Real.exp (-(Real.pi * α.re / 2) * ((n + 1 : ℕ) : ℝ)) by
          dsimp only [r]; rw [← Real.exp_natCast_mul]; ring_nf, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hsplit
      rw [hnorm_F]
      calc t ^ (a.re - 1) * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * α.re * t))
          ≤ t ^ (a.re - 1) * (r ^ (n + 1) * Real.exp (-(Real.pi * α.re / 2 * t))) := by gcongr
        _ = r ^ (n + 1) * (t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re / 2 * t))) := by ring
    calc ∫ t in Ioi (1 : ℝ), ‖F n t‖
        ≤ ∫ t in Ioi (1 : ℝ), r ^ (n + 1) *
            (t ^ (a.re - 1) * Real.exp (-(Real.pi * α.re / 2 * t))) :=
          integral_mono_ae (hF_int n).norm (hI₀_int.const_mul _) hest
      _ = I₀ * r ^ (n + 1) := by rw [integral_const_mul, mul_comm]
  have hgeom : Summable (fun n : ℕ ↦ I₀ * r ^ (n + 1)) := by
    simpa [pow_succ'] using
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r).mul_left I₀
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖F n t‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
  have hmain := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hrhs : ∫ t in Ioi (1 : ℝ), (∑' n : ℕ, F n t) =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * α * (t : ℂ)) - 1) / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have him : 0 < (I * α * (t : ℂ)).im := by
      simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, mul_re, ofReal_re, ofReal_im,
        mul_zero]
      exact mul_pos hα (zero_lt_one.trans ht)
    rw [← ((hasSum_nat_jacobiTheta him).mul_left ((t : ℂ) ^ (a - 1))).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]; congr 2
    calc -((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) * (t : ℂ)
        = (Real.pi : ℂ) * (I * I) * ((n : ℂ) + 1) ^ 2 * α * (t : ℂ) := by rw [I_mul_I]; ring
      _ = (Real.pi : ℂ) * I * ((n : ℂ) + 1) ^ 2 * (I * α * (t : ℂ)) := by ring
  rw [hrhs] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_Ioi_one_cpow_mul_exp_neg a (hc_re n)]
  have hfac : ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) ^ (-a) =
      (Real.pi : ℂ) ^ (-a) * α ^ (-a) * (n + 1 : ℂ) ^ (-2 * a) := by
    have hbase : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α =
        ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * α := by push_cast; ring
    have hpi_n : ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-a) =
        (Real.pi : ℂ) ^ (-a) * (n + 1 : ℂ) ^ (-2 * a) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow Real.pi_pos.le,
        Complex.ofReal_pow, TauCeti.ofReal_pow_cpow (by positivity) 2 (-a)]
      push_cast; ring_nf
    rw [hbase, Complex.ofReal_mul_cpow (mul_nonneg Real.pi_pos.le (sq_nonneg _)) α (-a), hpi_n]
    ring
  rw [hfac]; ring

/-! ### 2. Uniform bounds and Paris–Cang representation for `0 < α.re` -/

private lemma exists_norm_parisCang_term_le (a : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    ∃ C > 0, ∀ α : ℂ, 0 ≤ α.re → r₁ ≤ ‖α‖ → ‖α‖ ≤ r₂ → ∀ n : ℕ,
      ‖(n + 1 : ℂ) ^ (-2 * a) *
          slitUpperIncompleteGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)‖ ≤
        C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg_single a
    (mul_pos Real.pi_pos hr₁)
  let M : ℝ := max ((Real.pi * r₁) ^ (a.re - 1)) ((Real.pi * r₂) ^ (a.re - 1))
  have hM : 0 < M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hr₁) _) (le_max_left _ _)
  refine ⟨C₀ * M, mul_pos hC₀ hM, fun α hre hα₁ hα₂ n ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hn_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  let z : ℂ := (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α
  have hz_eq : z = ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * α := by
    dsimp only [z]; push_cast; ring
  have hz_re : 0 ≤ z.re := by
    rw [hz_eq, re_ofReal_mul]; exact mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hre
  have hz_norm : ‖z‖ = Real.pi * ((n : ℝ) + 1) ^ 2 * ‖α‖ := by
    rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_ge : Real.pi * r₁ ≤ ‖z‖ := by
    rw [hz_norm]
    calc Real.pi * r₁ = Real.pi * 1 * r₁ := by ring
      _ ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * ‖α‖ := by gcongr
  have hnorm_cpow : ‖(n + 1 : ℂ) ^ (-2 * a)‖ = ((n : ℝ) + 1) ^ (-2 * a.re) := by
    rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
  have hz_pow : ‖z‖ ^ (a.re - 1) =
      (Real.pi * ‖α‖) ^ (a.re - 1) * ((n : ℝ) + 1) ^ (2 * a.re - 2) := by
    rw [hz_norm, show Real.pi * ((n : ℝ) + 1) ^ 2 * ‖α‖ =
        (Real.pi * ‖α‖) * ((n : ℝ) + 1) ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 2,
      ← Real.rpow_mul (by linarith)]; congr 2; push_cast; ring
  have hM_bd : (Real.pi * ‖α‖) ^ (a.re - 1) ≤ M := by
    rcases le_or_gt 0 (a.re - 1) with he | he
    · exact (Real.rpow_le_rpow (by positivity) (by gcongr) he).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) he.le).trans (le_max_left _ _)
  have hpow_n :
      ((n : ℝ) + 1) ^ (-2 * a.re) * ((n : ℝ) + 1) ^ (2 * a.re - 2) = ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_add (by linarith), show -2 * a.re + (2 * a.re - 2) = -(2 : ℝ) by ring,
      Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [norm_mul, hnorm_cpow]
  calc ((n : ℝ) + 1) ^ (-2 * a.re) * ‖slitUpperIncompleteGamma a z‖
      ≤ ((n : ℝ) + 1) ^ (-2 * a.re) * (C₀ * ‖z‖ ^ (a.re - 1)) := by gcongr; exact hbd z hz_re hz_ge
    _ = C₀ * (Real.pi * ‖α‖) ^ (a.re - 1) *
          (((n : ℝ) + 1) ^ (-2 * a.re) * ((n : ℝ) + 1) ^ (2 * a.re - 2)) := by rw [hz_pow]; ring
    _ ≤ C₀ * M * ((n + 1 : ℝ) ^ 2)⁻¹ := by rw [hpow_n]; gcongr

private lemma summable_inv_nat_add_one_sq : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
  simpa [one_div] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma ball_re_bounds {α₀ α : ℂ} (hα : α ∈ Metric.ball α₀ (α₀.re / 2)) :
    α₀.re / 2 ≤ α.re ∧ α₀.re / 2 ≤ ‖α‖ ∧ ‖α‖ ≤ ‖α₀‖ + α₀.re / 2 := by
  have hd : ‖α - α₀‖ < α₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
  have h1 := (abs_le.mp ((Complex.abs_re_le_norm (α - α₀)).trans hd.le)).1
  rw [sub_re] at h1
  have hre : α₀.re / 2 ≤ α.re := by linarith
  have hnorm_hi : ‖α‖ ≤ ‖α₀‖ + α₀.re / 2 := by
    calc ‖α‖ = ‖(α - α₀) + α₀‖ := by ring_nf
      _ ≤ ‖α - α₀‖ + ‖α₀‖ := norm_add_le _ _
      _ ≤ α₀.re / 2 + ‖α₀‖ := by linarith
      _ = ‖α₀‖ + α₀.re / 2 := by ring
  exact ⟨hre, hre.trans (Complex.re_le_norm α), hnorm_hi⟩

private lemma differentiableOn_tsum_parisCang_left (a : ℂ) :
    DifferentiableOn ℂ
      (fun α : ℂ ↦ ∑' n : ℕ, (n + 1 : ℂ) ^ (-2 * a) *
        slitUpperIncompleteGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α))
      {α : ℂ | 0 < α.re} := by
  intro α₀ (hα₀ : 0 < α₀.re)
  let r : ℝ := α₀.re / 2
  have hr : 0 < r := half_pos hα₀
  obtain ⟨C, -, hC⟩ := exists_norm_parisCang_term_le a hr (r₂ := ‖α₀‖ + r)
  refine ((Complex.differentiableOn_tsum_of_summable_norm
    (u := fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹) (summable_inv_nat_add_one_sq.mul_left C)
    (fun n α hα ↦ ?_) Metric.isOpen_ball (fun n α hα ↦ ?_)).differentiableAt
      (Metric.ball_mem_nhds α₀ hr)).differentiableWithinAt
  · have hre_pos : 0 < α.re := lt_of_lt_of_le hr (ball_re_bounds hα).1
    have hdiff := (differentiableOn_slitUpperIncompleteGamma a).differentiableAt
      (isOpen_slitPlane.mem_nhds (pi_nat_sq_mul_mem_slitPlane hre_pos n))
    exact ((hdiff.comp α (differentiableAt_id.const_mul _)).const_mul _).differentiableWithinAt
  · have hbd := ball_re_bounds hα
    exact hC α (hr.le.trans hbd.1) hbd.2.1 hbd.2.2 n

private lemma differentiableOn_tsum_parisCang_right (a : ℂ) :
    DifferentiableOn ℂ
      (fun α : ℂ ↦ ∑' n : ℕ, (n + 1 : ℂ) ^ (-2 * a) *
        slitUpperIncompleteGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α))
      {α : ℂ | 0 < α.re} := by
  intro α₀ (hα₀ : 0 < α₀.re)
  let r : ℝ := α₀.re / 2
  have hr : 0 < r := half_pos hα₀
  obtain ⟨C, -, hC⟩ := exists_norm_parisCang_term_le a (inv_pos.mpr (by positivity : 0 < ‖α₀‖ + r))
    (r₂ := r⁻¹)
  refine ((Complex.differentiableOn_tsum_of_summable_norm
    (u := fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹) (summable_inv_nat_add_one_sq.mul_left C)
    (fun n α hα ↦ ?_) Metric.isOpen_ball (fun n α hα ↦ ?_)).differentiableAt
      (Metric.ball_mem_nhds α₀ hr)).differentiableWithinAt
  · have hbd := ball_re_bounds hα
    have hre_pos : 0 < α.re := lt_of_lt_of_le hr hbd.1
    have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hinv_re : 0 < (α⁻¹).re := by rw [inv_re]; exact div_pos hre_pos (normSq_pos.mpr hα0)
    have hz_mem : (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α ∈ slitPlane := by
      simpa only [div_eq_mul_inv] using pi_nat_sq_mul_mem_slitPlane hinv_re n
    have hdiff := (differentiableOn_slitUpperIncompleteGamma a).differentiableAt
      (isOpen_slitPlane.mem_nhds hz_mem)
    exact ((hdiff.comp α ((differentiableAt_const _).div differentiableAt_id hα0)).const_mul
      _).differentiableWithinAt
  · have hbd := ball_re_bounds hα
    have hinv_re : 0 ≤ (α⁻¹).re := by
      rw [inv_re]; exact div_nonneg (hr.le.trans hbd.1) (normSq_nonneg _)
    rw [div_eq_mul_inv]
    exact hC α⁻¹ hinv_re (by rw [norm_inv]; exact inv_anti₀ (by linarith) hbd.2.2)
      (by rw [norm_inv]; exact inv_anti₀ hr hbd.2.1) n

private lemma integral_Ioi_one_cpow_sub_one {w : ℂ} (hw : w.re < 0) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1)) (Ioi 1) ∧
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) = -1 / w := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (a := w - 1) (by rw [sub_re, one_re]; linarith) zero_lt_one
  refine ⟨hint, ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ w / w) ((t : ℂ) ^ (w - 1)) t := fun t ht ↦ by
    have hp := (((hasDerivAt_id (t : ℂ)).cpow_const (c := w)
      (Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le zero_lt_one ht))).comp_ofReal).div_const w
    refine hp.congr_deriv ?_; simp only [id, mul_one]; field_simp [hw0]
  have htend : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ w / w) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun u : ℝ ↦ ‖(u : ℂ) ^ w‖) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, neg_neg]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).div_const w
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [Complex.ofReal_one, Complex.one_cpow, zero_sub] at hftc; rw [hftc, neg_div]

private lemma completedRiemannZeta_eq_mellin_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (jacobiTheta (I * (t : ℂ)) - 1) / 2) (s / 2) ∧
      completedRiemannZeta s =
        mellin (fun t : ℝ ↦ (jacobiTheta (I * (t : ℂ)) - 1) / 2) (s / 2) := by
  have hk : (HurwitzZeta.hurwitzEvenFEPair 0).k < (s / 2).re := by
    change (1 / 2 : ℝ) < (s / 2).re; rw [div_ofNat_re]; linarith
  have hm := (HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hk
  have hdiv : (fun t : ℝ ↦ (jacobiTheta (I * (t : ℂ)) - 1) / 2) =
      fun t : ℝ ↦ ((HurwitzZeta.hurwitzEvenFEPair 0).f t -
        (HurwitzZeta.hurwitzEvenFEPair 0).f₀) / 2 := by
    ext t
    have hev : ((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) = jacobiTheta (I * (t : ℂ)) := by
      rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero,
        HurwitzZeta.cosKernel_def, ofReal_zero, jacobiTheta_eq_jacobiTheta₂]
    change _ = (((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) -
      (if (0 : UnitAddCircle) = 0 then 1 else 0)) / 2
    simp [hev]
  rw [hdiv]
  refine ⟨hm.1.div_const 2, ?_⟩
  rw [mellin_div_const, hm.2, ← HurwitzZeta.completedHurwitzZetaEven_zero,
    HurwitzZeta.completedHurwitzZetaEven]

private lemma isPreconnected_compl_zero_one : IsPreconnected {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
  let Hpos : Set ℂ := {s : ℂ | 0 < s.im}
  let Hneg : Set ℂ := {s : ℂ | s.im < 0}
  let L : Set ℂ := {s : ℂ | s.re < 0}
  let M : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  let R : Set ℂ := {s : ℂ | 1 < s.re}
  have hHL : IsPreconnected (Hpos ∪ L) := (convex_halfSpace_im_gt 0).isPreconnected.union'
    ⟨-1 + I, by simp [Hpos], by simp [L]⟩ (convex_halfSpace_re_lt 0).isPreconnected
  have hHLH : IsPreconnected (Hpos ∪ L ∪ Hneg) := hHL.union'
    ⟨-1 - I, Or.inr (by simp [L]), by simp [Hneg]⟩ (convex_halfSpace_im_lt 0).isPreconnected
  have hHLHM : IsPreconnected (Hpos ∪ L ∪ Hneg ∪ M) := hHLH.union'
    ⟨1 / 2 + I, Or.inl (Or.inl (by simp [Hpos])), by norm_num [M]⟩
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAll : IsPreconnected (Hpos ∪ L ∪ Hneg ∪ M ∪ R) := hHLHM.union'
    ⟨2 + I, Or.inl (Or.inl (Or.inl (by simp [Hpos]))), by norm_num [R]⟩
    (convex_halfSpace_re_gt 1).isPreconnected
  have hEq : Hpos ∪ L ∪ Hneg ∪ M ∪ R = {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
    ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, Hpos, Hneg, L, M, R]
    constructor
    · rintro ((((h | h) | h) | ⟨h1, h2⟩) | h) <;> constructor <;> intro hs <;>
        subst hs <;> norm_num at *
    · rintro ⟨hs0, hs1⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inl (Or.inr him))
      · rcases lt_trichotomy s.re 0 with hre | hre | hre
        · exact Or.inl (Or.inl (Or.inl (Or.inr hre)))
        · exact absurd (Complex.ext hre him) hs0
        · rcases lt_trichotomy s.re 1 with hre1 | hre1 | hre1
          · exact Or.inl (Or.inr ⟨hre, hre1⟩)
          · exact absurd (Complex.ext hre1 him) hs1
          · exact Or.inr hre1
      · exact Or.inl (Or.inl (Or.inl (Or.inl him)))
  rwa [← hEq]

private lemma completedRiemannZeta_eq_integral_split_pos {s : ℂ} (hs : 1 < s.re) {α : ℝ}
    (hα : 0 < α) :
    completedRiemannZeta s =
      (α : ℂ) ^ (s / 2) * (∫ t in Ioi (1 : ℝ),
        (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (I * (α : ℂ) * (t : ℂ)) - 1) / 2)) +
      (α : ℂ) ^ ((s - 1) / 2) * (∫ u in Ioi (1 : ℝ),
        (u : ℂ) ^ ((1 - s) / 2 - 1) * ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) +
      (α : ℂ) ^ ((s - 1) / 2) / (s - 1) - (α : ℂ) ^ (s / 2) / s := by
  let f₁ : ℝ → ℂ := fun t ↦ (jacobiTheta (I * (t : ℂ)) - 1) / 2
  let fα : ℝ → ℂ := fun t ↦ (jacobiTheta (I * (α : ℂ) * (t : ℂ)) - 1) / 2
  have hfα_eq : fα = fun t ↦ f₁ (α * t) := by
    ext t; simp only [fα, f₁, Complex.ofReal_mul]; ring_nf
  have hmcα : MellinConvergent fα (s / 2) := hfα_eq ▸
    (MellinConvergent.comp_mul_left hα).mpr (completedRiemannZeta_eq_mellin_jacobiTheta hs).1
  have hzeta_eq : completedRiemannZeta s = (α : ℂ) ^ (s / 2) * mellin fα (s / 2) := by
    rw [(completedRiemannZeta_eq_mellin_jacobiTheta hs).2, hfα_eq,
      mellin_comp_mul_left f₁ (s / 2) hα, smul_eq_mul, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hα.ne'),
      show s / 2 + -(s / 2) = 0 by ring, Complex.cpow_zero, one_mul]
  have hsplit : mellin fα (s / 2) =
      (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * fα t) +
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s / 2 - 1) * fα t) := by
    rw [mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]; simp only [smul_eq_mul]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hmcα.mono_set Ioc_subset_Ioi_self) (hmcα.mono_set (Ioi_subset_Ioi zero_le_one))
  have hIoc_eq : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * fα t =
      ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * fα u⁻¹ := by
    rw [integral_Ioc_eq_integral_Ioo]
    let g := (Ioo (0 : ℝ) 1).indicator fα
    have hL : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * fα t = mellin g (s / 2) := by
      rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp [g, ht, ht.1]
      · by_cases ht0 : t ∈ Ioi (0 : ℝ) <;> simp [g, ht, ht0]
    have hR : ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * fα u⁻¹ =
        mellin (fun u ↦ g u⁻¹) (-(s / 2)) := by
      rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu0 : 0 < u
      · have hiff : u⁻¹ ∈ Ioo (0 : ℝ) 1 ↔ 1 < u := by simp [inv_pos, hu0, inv_lt_one_iff₀]
        by_cases hu1 : 1 < u <;> simp [g, hu0, hu1, hiff, neg_div]
      · simp [g, show ¬ (u ∈ Ioi (1 : ℝ)) from fun h ↦ hu0 (zero_lt_one.trans h), hu0]
    rw [hL, hR, mellin_comp_inv g (-(s / 2)), neg_neg]
  have hfα_inv (u : ℝ) (hu : 0 < u) :
      fα u⁻¹ = ((u / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2) +
        (((u / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) - 1) / 2 := by
    let τ : UpperHalfPlane := ⟨I * (u / α : ℝ), by
      rw [Complex.mul_im, I_re, I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
      exact div_pos hu hα⟩
    have hS : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = I * (α : ℂ) * (u : ℂ)⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
      change (-(τ : ℂ))⁻¹ = _; have hτ : (τ : ℂ) = I * ((u / α : ℝ) : ℂ) := rfl
      rw [inv_neg, hτ, mul_inv, inv_I]; push_cast; field_simp [hα.ne', hu.ne']
    have hnegI : (-I * (τ : ℂ)) = ((u / α : ℝ) : ℂ) := by
      change -I * (I * ((u / α : ℝ) : ℂ)) = _; rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    have hjac := jacobiTheta_S_smul τ
    rw [hS, hnegI, show (τ : ℂ) = I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ) by
      change I * ((u / α : ℝ) : ℂ) = _; push_cast; ring] at hjac
    dsimp only [fα]; rw [Complex.ofReal_inv, hjac]; ring
  have hint_j : IntegrableOn (fun u : ℝ ↦ (α : ℂ) ^ (-(1 / 2 : ℂ)) * ((u : ℂ) ^ ((1 - s) / 2 - 1) *
      ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2))) (Ioi 1) :=
    (integrableOn_Ioi_one_cpow_mul_jacobiTheta ((1 - s) / 2)
      (by simpa using inv_pos.mpr hα)).const_mul _
  have hint_p1 := integral_Ioi_one_cpow_sub_one (w := (1 - s) / 2)
    (by rw [div_ofNat_re, sub_re, one_re]; linarith)
  have hint_p2 := integral_Ioi_one_cpow_sub_one (w := -s / 2)
    (by rw [div_ofNat_re, neg_re]; linarith)
  have hIoc_eval :
      ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * fα u⁻¹ =
        (α : ℂ) ^ (-(1 / 2 : ℂ)) * (∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((1 - s) / 2 - 1) *
            ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) +
          (α : ℂ) ^ (-(1 / 2 : ℂ)) / (s - 1) - 1 / s := by
    have hcongr : ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * fα u⁻¹ =
        ∫ u in Ioi (1 : ℝ), ((α : ℂ) ^ (-(1 / 2 : ℂ)) * ((u : ℂ) ^ ((1 - s) / 2 - 1) *
            ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) +
          ((1 / 2 : ℂ) * (α : ℂ) ^ (-(1 / 2 : ℂ)) * (u : ℂ) ^ ((1 - s) / 2 - 1) -
            (1 / 2 : ℂ) * (u : ℂ) ^ (-s / 2 - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      have hu0 : 0 < u := zero_lt_one.trans hu
      have harg : (α : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hα.le]; exact Real.pi_ne_zero.symm
      have hcpow_ua : ((u / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          (α : ℂ) ^ (-(1 / 2 : ℂ)) * (u : ℂ) ^ (1 / 2 : ℂ) := by
        rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul_cpow hu0.le,
          Complex.ofReal_inv, Complex.inv_cpow _ _ harg,
          ← Complex.cpow_neg, mul_comm]
      have hpow_u : (u : ℂ) ^ (-s / 2 - 1) * (u : ℂ) ^ (1 / 2 : ℂ) =
          (u : ℂ) ^ ((1 - s) / 2 - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
      rw [hfα_inv u hu0, hcpow_ua]
      linear_combination ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2) *
        ((α : ℂ) ^ (-(1 / 2 : ℂ)) * hpow_u) + (1 / 2 : ℂ) * ((α : ℂ) ^ (-(1 / 2 : ℂ)) * hpow_u)
    have hint_p : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℂ) * (α : ℂ) ^ (-(1 / 2 : ℂ)) *
        (u : ℂ) ^ ((1 - s) / 2 - 1) - (1 / 2 : ℂ) * (u : ℂ) ^ (-s / 2 - 1)) (Ioi 1) :=
      (hint_p1.1.const_mul _).sub (hint_p2.1.const_mul _)
    rw [hcongr, integral_add hint_j hint_p, integral_const_mul,
      integral_sub (hint_p1.1.const_mul _) (hint_p2.1.const_mul _),
      integral_const_mul, integral_const_mul, hint_p1.2, hint_p2.2]
    have hs1 : s - 1 ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h, one_re] at hs; linarith
    have h1s : 1 - s ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
    have h1 : (1 / 2 : ℂ) * (α : ℂ) ^ (-(1 / 2 : ℂ)) * (-1 / ((1 - s) / 2)) =
        (α : ℂ) ^ (-(1 / 2 : ℂ)) / (s - 1) := by field_simp [hs1, h1s]; ring
    have h2 : (1 / 2 : ℂ) * (-1 / (-s / 2)) = 1 / s := by field_simp [hs0]
    rw [h1, h2]; ring
  have hα_half : (α : ℂ) ^ (s / 2) * (α : ℂ) ^ (-(1 / 2 : ℂ)) = (α : ℂ) ^ ((s - 1) / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hα.ne')]; congr 1; ring
  rw [hzeta_eq, hsplit, hIoc_eq, hIoc_eval]; dsimp only [fα]
  linear_combination ((∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((1 - s) / 2 - 1) *
    ((jacobiTheta (I * ((α⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) + 1 / (s - 1)) * hα_half

private lemma completedRiemannZeta_eq_integral_split_of_ofReal_pos {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    completedRiemannZeta s =
      (α₀ : ℂ) ^ (s / 2) * (∫ t in Ioi (1 : ℝ),
        (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (I * (α₀ : ℂ) * (t : ℂ)) - 1) / 2)) +
      (α₀ : ℂ) ^ ((s - 1) / 2) * (∫ u in Ioi (1 : ℝ),
        (u : ℂ) ^ ((1 - s) / 2 - 1) *
          ((jacobiTheta (I * ((α₀⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) +
      (α₀ : ℂ) ^ ((s - 1) / 2) / (s - 1) - (α₀ : ℂ) ^ (s / 2) / s := by
  let U : Set ℂ := {z : ℂ | z ≠ 0 ∧ z ≠ 1}
  have hU_open : IsOpen U := by
    change IsOpen (({0}ᶜ : Set ℂ) ∩ ({1}ᶜ : Set ℂ))
    exact isOpen_compl_singleton.inter isOpen_compl_singleton
  have hα_re : 0 < (α₀ : ℂ).re := by simpa using hα₀
  have hinv_re : 0 < ((α₀⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hα₀
  have hαne : (α₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  let I₁ : ℂ → ℂ := fun a ↦ ∫ t in Ioi (1 : ℝ),
    (t : ℂ) ^ (a - 1) * ((jacobiTheta (I * (α₀ : ℂ) * (t : ℂ)) - 1) / 2)
  let I₂ : ℂ → ℂ := fun a ↦ ∫ u in Ioi (1 : ℝ),
    (u : ℂ) ^ (a - 1) * ((jacobiTheta (I * ((α₀⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)
  have hdiff_L : DifferentiableOn ℂ completedRiemannZeta U := fun z hz ↦
    (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
  have hdiff_R : DifferentiableOn ℂ (fun z : ℂ ↦
      (α₀ : ℂ) ^ (z / 2) * I₁ (z / 2) + (α₀ : ℂ) ^ ((z - 1) / 2) * I₂ ((1 - z) / 2) +
      (α₀ : ℂ) ^ ((z - 1) / 2) / (z - 1) - (α₀ : ℂ) ^ (z / 2) / z) U := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (α₀ : ℂ) ^ (w / 2)) z :=
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hαne)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ I₁ (w / 2)) z :=
      ((differentiable_integral_Ioi_one_jacobiTheta hα_re) (z / 2)).comp (f := fun w : ℂ ↦ w / 2) z
        (differentiableAt_id.div_const (2 : ℂ))
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ (α₀ : ℂ) ^ ((w - 1) / 2)) z :=
      ((differentiableAt_id.sub_const 1).div_const 2).const_cpow (Or.inl hαne)
    have h4 : DifferentiableAt ℂ (fun w : ℂ ↦ I₂ ((1 - w) / 2)) z :=
      ((differentiable_integral_Ioi_one_jacobiTheta hinv_re) ((1 - z) / 2)).comp
        (f := fun w : ℂ ↦ (1 - w) / 2) z
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div_const (2 : ℂ))
    have h5 := h3.div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz.2)
    have h6 := h1.div differentiableAt_id hz.1
    exact (((h1.mul h2).add (h3.mul h4)).add h5).sub h6 |>.differentiableWithinAt
  have hev : ∀ᶠ z in 𝓝 (2 : ℂ),
      completedRiemannZeta z = (α₀ : ℂ) ^ (z / 2) * I₁ (z / 2) +
        (α₀ : ℂ) ^ ((z - 1) / 2) * I₂ ((1 - z) / 2) +
        (α₀ : ℂ) ^ ((z - 1) / 2) / (z - 1) - (α₀ : ℂ) ^ (z / 2) / z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact completedRiemannZeta_eq_integral_split_pos hz hα₀
  exact (hdiff_L.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_R.analyticOnNhd hU_open) isPreconnected_compl_zero_one
    (show (2 : ℂ) ∈ U by norm_num [U]) hev ⟨hs0, hs1⟩

/-- **Paris–Cang smoothed incomplete-Gamma representation of `completedRiemannZeta`** for
`s ≠ 0, 1` and `0 < α.re`. -/
theorem completedRiemannZeta_eq_parisCang_slitUpperIncompleteGamma
    {s α : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hα : 0 < α.re) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α) +
        α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s := by
  have hdiff_R : DifferentiableOn ℂ (fun w : ℂ ↦
      (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * w) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / w) +
        w ^ ((s - 1) / 2) / (s - 1) - w ^ (s / 2) / s) {w : ℂ | 0 < w.re} := by
    have h1' : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
        slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * w))
        {w : ℂ | 0 < w.re} := by
      simpa only [show -2 * (s / 2) = -s by ring] using
        differentiableOn_tsum_parisCang_left (s / 2)
    have h2' : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
        slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / w))
        {w : ℂ | 0 < w.re} := by
      simpa only [show -2 * ((1 - s) / 2) = s - 1 by ring] using
        differentiableOn_tsum_parisCang_right ((1 - s) / 2)
    have h3 : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ ((s - 1) / 2) / (s - 1)) {w : ℂ | 0 < w.re} :=
      fun w (hw : 0 < w.re) ↦ (((hasDerivAt_id w).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).differentiableAt.div_const
        (s - 1)).differentiableWithinAt
    have h4 : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (s / 2) / s) {w : ℂ | 0 < w.re} :=
      fun w (hw : 0 < w.re) ↦ (((hasDerivAt_id w).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).differentiableAt.div_const
        s).differentiableWithinAt
    exact (((h1'.const_mul _).add (h2'.const_mul _)).add h3).sub h4
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine eqOn_re_pos_of_ofReal_pos_eq ((differentiableOn_const _).analyticOnNhd hopen)
    (hdiff_R.analyticOnNhd hopen) (fun α₀ hα₀ ↦ ?_) hα
  have hsplit := completedRiemannZeta_eq_integral_split_of_ofReal_pos hs0 hs1 hα₀
  have hα_re : 0 < (α₀ : ℂ).re := by simpa using hα₀
  have hinv_re : 0 < ((α₀⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hα₀
  have hsum1 := (hasSum_integral_Ioi_one_jacobiTheta (s / 2) hα_re).tsum_eq
  have hsum2 := (hasSum_integral_Ioi_one_jacobiTheta ((1 - s) / 2) hinv_re).tsum_eq
  have hα_ne : (α₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  have harg : (α₀ : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hα₀.le]; exact Real.pi_ne_zero.symm
  have hp1 : (α₀ : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ (-(s / 2)) * (α₀ : ℂ) ^ (-(s / 2))) =
      (Real.pi : ℂ) ^ (-s / 2) := by
    rw [neg_div, mul_left_comm, ← Complex.cpow_add _ _ hα_ne, add_neg_cancel, Complex.cpow_zero,
      mul_one]
  have hp2 : (α₀ : ℂ) ^ ((s - 1) / 2) *
      ((Real.pi : ℂ) ^ (-((1 - s) / 2)) * (((α₀⁻¹ : ℝ) : ℂ)) ^ (-((1 - s) / 2))) =
      (Real.pi : ℂ) ^ (-(1 - s) / 2) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, neg_neg, neg_div,
      mul_left_comm, ← Complex.cpow_add _ _ hα_ne, show (s - 1) / 2 + (1 - s) / 2 = 0 by ring,
      Complex.cpow_zero, mul_one]
  have hI1 : (α₀ : ℂ) ^ (s / 2) * (∫ t in Ioi (1 : ℝ),
      (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (I * (α₀ : ℂ) * (t : ℂ)) - 1) / 2)) =
      (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
        slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * (α₀ : ℂ)) := by
    rw [← hsum1, tsum_mul_left, ← mul_assoc, hp1]
    congr 1; refine tsum_congr fun n ↦ ?_; rw [show -2 * (s / 2) = -s by ring]
  have hI2 : (α₀ : ℂ) ^ ((s - 1) / 2) * (∫ u in Ioi (1 : ℝ),
      (u : ℂ) ^ ((1 - s) / 2 - 1) *
        ((jacobiTheta (I * ((α₀⁻¹ : ℝ) : ℂ) * (u : ℂ)) - 1) / 2)) =
      (Real.pi : ℂ) ^ (-(1 - s) / 2) * ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
        slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / (α₀ : ℂ)) := by
    rw [← hsum2, tsum_mul_left, ← mul_assoc, hp2]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [show -2 * ((1 - s) / 2) = s - 1 by ring, Complex.ofReal_inv, ← div_eq_mul_inv]
  rw [hsplit, hI1, hI2]

private lemma ne_zero_and_ne_one_of_Gamma_ne_zero {s : ℂ}
    (hΓ₁ : Complex.Gamma (s / 2) ≠ 0) (hΓ₂ : Complex.Gamma ((1 - s) / 2) ≠ 0) :
    s ≠ 0 ∧ s ≠ 1 :=
  ⟨fun h ↦ by subst h; simp at hΓ₁, fun h ↦ by subst h; simp at hΓ₂⟩

private lemma tsum_mul_slitUpperIncompleteGamma_eq {a : ℂ} (hΓ : Complex.Gamma a ≠ 0)
    (c z : ℕ → ℂ) :
    ∑' n : ℕ, c n * slitUpperIncompleteGamma a (z n) =
      Complex.Gamma a * ∑' n : ℕ, c n * regularizedUpperGamma a (z n) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [regularizedUpperGamma_def, mul_left_comm, mul_div_cancel₀ _ hΓ]

/-- **Paris–Cang regularized incomplete-Gamma representation of `completedRiemannZeta`** for
`0 < α.re` whenever neither `Γ(s / 2)` nor `Γ((1 - s) / 2)` vanishes. -/
theorem completedRiemannZeta_eq_parisCang_regularizedUpperGamma
    {s α : ℂ} (hΓ₁ : Complex.Gamma (s / 2) ≠ 0) (hΓ₂ : Complex.Gamma ((1 - s) / 2) ≠ 0)
    (hα : 0 < α.re) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α) +
        α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s := by
  obtain ⟨hs0, hs1⟩ := ne_zero_and_ne_one_of_Gamma_ne_zero hΓ₁ hΓ₂
  rw [completedRiemannZeta_eq_parisCang_slitUpperIncompleteGamma hs0 hs1 hα,
    tsum_mul_slitUpperIncompleteGamma_eq hΓ₁, tsum_mul_slitUpperIncompleteGamma_eq hΓ₂,
    ← mul_assoc, ← mul_assoc]

/-- Critical-strip specialization of `completedRiemannZeta_eq_parisCang_regularizedUpperGamma`
for `0 < s.re < 1` and `0 < α.re`. -/
theorem completedRiemannZeta_eq_parisCang_regularizedUpperGamma_of_mem_strip
    {s α : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hα : 0 < α.re) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α) +
        α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s :=
  completedRiemannZeta_eq_parisCang_regularizedUpperGamma
    (Complex.Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re]; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re, sub_re, one_re]; linarith))
    hα

/-- **Paris–Cang smoothed representation of `riemannZeta s`** for `0 < α.re` whenever
`Complex.Gamma (s / 2) ≠ 0` and `Complex.Gamma ((1 - s) / 2) ≠ 0`. -/
theorem riemannZeta_eq_parisCang_regularizedUpperGamma
    {s α : ℂ} (hΓ₁ : Complex.Gamma (s / 2) ≠ 0) (hΓ₂ : Complex.Gamma ((1 - s) / 2) ≠ 0)
    (hα : 0 < α.re) :
    riemannZeta s =
      (∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
          regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)) +
        (Gammaℝ (1 - s) / Gammaℝ s) *
          (∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α)) +
        (α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s) / Gammaℝ s := by
  obtain ⟨hs0, _⟩ := ne_zero_and_ne_one_of_Gamma_ne_zero hΓ₁ hΓ₂
  have hγ : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) hΓ₁
  set S₁ : ℂ := ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
    regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)
  set S₂ : ℂ := ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
    regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / α)
  rw [riemannZeta_def_of_ne_zero hs0,
    completedRiemannZeta_eq_parisCang_regularizedUpperGamma hΓ₁ hΓ₂ hα,
    ← Gammaℝ_def s, ← Gammaℝ_def (1 - s)]
  change (Gammaℝ s * S₁ + Gammaℝ (1 - s) * S₂ + α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s) /
      Gammaℝ s =
    S₁ + (Gammaℝ (1 - s) / Gammaℝ s) * S₂ +
      (α ^ ((s - 1) / 2) / (s - 1) - α ^ (s / 2) / s) / Gammaℝ s
  field_simp [hγ]
  ring

/-! ### 3. Summability, boundary limit $\alpha \to i$, and critical-line divergence -/

/-- Quadratic-exponential-phase summability of the Paris–Cang series terms on the closed right
half-plane `0 ≤ α.re` (`α ≠ 0`). -/
theorem summable_norm_parisCang_term (s : ℂ) {α : ℂ} (hα_re : 0 ≤ α.re) (hα0 : α ≠ 0) :
    Summable (fun n : ℕ ↦ ‖(n + 1 : ℂ) ^ (-s) *
      slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)‖) := by
  obtain ⟨C, _, hC⟩ := exists_norm_parisCang_term_le (s / 2) (norm_pos_iff.mpr hα0) (r₂ := ‖α‖)
  refine (summable_inv_nat_add_one_sq.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  simpa only [show -2 * (s / 2) = -s by ring] using hC α hα_re le_rfl le_rfl n

/-- Summability of the Paris–Cang series at the imaginary boundary `α = I`. -/
theorem summable_norm_parisCang_term_at_I (s : ℂ) :
    Summable (fun n : ℕ ↦ ‖(n + 1 : ℂ) ^ (-s) *
      slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)‖) :=
  summable_norm_parisCang_term s (by simp) I_ne_zero

/-- Summability of the regularized Paris–Cang series terms on `0 ≤ α.re` (`α ≠ 0`). -/
theorem summable_norm_parisCang_regularizedUpperGamma_term (s : ℂ) {α : ℂ}
    (hα_re : 0 ≤ α.re) (hα0 : α ≠ 0) :
    Summable (fun n : ℕ ↦ ‖(n + 1 : ℂ) ^ (-s) *
      regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * α)‖) := by
  refine ((summable_norm_parisCang_term s hα_re hα0).div_const ‖Complex.Gamma (s / 2)‖).congr
    fun n ↦ ?_
  rw [regularizedUpperGamma_def, mul_div_assoc', norm_div]

/-- Sharpness witness: the unsmoothed Dirichlet series `∑ (n + 1) ^ (-1/2 - it)` fails to be
summable everywhere on the critical line, showing why the `Q(s/2, π(n+1)^2 i)` factor is essential
for unconditional convergence. -/
theorem not_summable_cpow_criticalLine (t : ℝ) :
    ¬ Summable (fun n : ℕ ↦ (n + 1 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))) := by
  intro hsum
  have hnorm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine hsum.norm.congr fun n ↦ ?_
    rw [Nat.cast_add_one, ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have hfull : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) 1).mp hnorm
  rw [Real.summable_nat_rpow] at hfull
  norm_num at hfull

/-- **Boundary Paris–Cang representation at `α = I`** for `completedRiemannZeta s` (`s ≠ 0, 1`),
obtained from `0 < α.re` by taking `α = ε + I` as `ε → 0⁺` via dominated convergence. -/
theorem completedRiemannZeta_eq_parisCang_at_I {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) +
        I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s := by
  let f₁ : ℝ → ℕ → ℂ := fun ε n ↦ (n + 1 : ℂ) ^ (-s) *
    slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * ((ε : ℂ) + I))
  let g₁ : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) ^ (-s) *
    slitUpperIncompleteGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)
  let f₂ : ℝ → ℕ → ℂ := fun ε n ↦ (n + 1 : ℂ) ^ (s - 1) *
    slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / ((ε : ℂ) + I))
  let g₂ : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) ^ (s - 1) *
    slitUpperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I)
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr <|
      (eventually_le_nhds zero_lt_one).mono fun _ h1 h0 ↦ ⟨h0, h1⟩
  have hε_norm {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) : 1 ≤ ‖(ε : ℂ) + I‖ ∧ ‖(ε : ℂ) + I‖ ≤ 2 := by
    refine ⟨by simpa using Complex.abs_im_le_norm ((ε : ℂ) + I), ?_⟩
    calc ‖(ε : ℂ) + I‖ ≤ ‖(ε : ℂ)‖ + ‖I‖ := norm_add_le _ _
      _ = ε + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le, Complex.norm_I]
      _ ≤ 2 := by linarith [hε.2]
  obtain ⟨C₁, -, hC₁⟩ := exists_norm_parisCang_term_le (s / 2) one_pos (r₂ := 2)
  obtain ⟨C₂, -, hC₂⟩ := exists_norm_parisCang_term_le ((1 - s) / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (r₂ := 1)
  have hbd₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, ‖f₁ ε n‖ ≤ C₁ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hmem] with ε hε n
    have h1 := hC₁ ((ε : ℂ) + I) (by simpa using hε.1.le) (hε_norm hε).1 (hε_norm hε).2 n
    rw [show -2 * (s / 2) = -s by ring] at h1; exact h1
  have hbd₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, ‖f₂ ε n‖ ≤ C₂ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hmem] with ε hε n
    have hn := hε_norm hε
    have hinv_re : 0 ≤ (((ε : ℂ) + I)⁻¹).re := by
      rw [inv_re]; exact div_nonneg (by simpa using hε.1.le) (normSq_nonneg _)
    have hinv_lo : 1 / 2 ≤ ‖((ε : ℂ) + I)⁻¹‖ := by
      rw [norm_inv]; exact (by norm_num : (1 / 2 : ℝ) = 2⁻¹) ▸ inv_anti₀ (by linarith [hn.1]) hn.2
    have hinv_hi : ‖((ε : ℂ) + I)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; simpa using inv_anti₀ one_pos hn.1
    have h2 := hC₂ ((ε : ℂ) + I)⁻¹ hinv_re hinv_lo hinv_hi n
    rw [show -2 * ((1 - s) / 2) = s - 1 by ring] at h2
    simpa only [f₂, div_eq_mul_inv] using h2
  have htend_add : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I) (𝓝[>] 0) (𝓝 I) :=
    (by simpa using (Complex.continuous_ofReal.tendsto 0).add tendsto_const_nhds :
      Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I) (𝓝 0) (𝓝 I)).mono_left nhdsWithin_le_nhds
  have hlim₁ (n : ℕ) : Tendsto (fun ε : ℝ ↦ f₁ ε n) (𝓝[>] 0) (𝓝 (g₁ n)) :=
    tendsto_const_nhds.mul
      (((differentiableOn_slitUpperIncompleteGamma (s / 2)).continuousOn.continuousAt
        (isOpen_slitPlane.mem_nhds (pi_nat_sq_mul_I_mem_slitPlane n))).tendsto.comp
        (tendsto_const_nhds.mul htend_add))
  have hlim₂ (n : ℕ) : Tendsto (fun ε : ℝ ↦ f₂ ε n) (𝓝[>] 0) (𝓝 (g₂ n)) :=
    tendsto_const_nhds.mul
      (((differentiableOn_slitUpperIncompleteGamma ((1 - s) / 2)).continuousOn.continuousAt
        (isOpen_slitPlane.mem_nhds (pi_nat_sq_div_I_mem_slitPlane n))).tendsto.comp
        (tendsto_const_nhds.div htend_add I_ne_zero))
  have hI_slit : I ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr one_ne_zero)
  have hR_lim : Tendsto (fun ε : ℝ ↦
      (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, f₁ ε n +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * ∑' n : ℕ, f₂ ε n +
        ((ε : ℂ) + I) ^ ((s - 1) / 2) / (s - 1) - ((ε : ℂ) + I) ^ (s / 2) / s) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, g₁ n +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * ∑' n : ℕ, g₂ n +
        I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s)) :=
    (((tendsto_const_nhds.mul (tendsto_tsum_of_dominated_convergence
      (summable_inv_nat_add_one_sq.mul_left C₁) hlim₁ hbd₁)).add
      (tendsto_const_nhds.mul (tendsto_tsum_of_dominated_convergence
        (summable_inv_nat_add_one_sq.mul_left C₂) hlim₂ hbd₂))).add
      (((continuousAt_cpow_const (b := (s - 1) / 2) hI_slit).tendsto.comp
        htend_add).div_const _)).sub
      (((continuousAt_cpow_const (b := s / 2) hI_slit).tendsto.comp htend_add).div_const _)
  have hL_lim : Tendsto (fun ε : ℝ ↦
      (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, f₁ ε n +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * ∑' n : ℕ, f₂ ε n +
        ((ε : ℂ) + I) ^ ((s - 1) / 2) / (s - 1) - ((ε : ℂ) + I) ^ (s / 2) / s)
      (𝓝[>] 0) (𝓝 (completedRiemannZeta s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε' : 0 < ((ε : ℂ) + I).re := by simpa using hε
    dsimp only [f₁, f₂]
    exact completedRiemannZeta_eq_parisCang_slitUpperIncompleteGamma hs0 hs1 hε'
  exact tendsto_nhds_unique hL_lim hR_lim

/-- Regularized boundary Paris–Cang representation at `α = I` for `completedRiemannZeta s`
whenever neither `Γ(s / 2)` nor `Γ((1 - s) / 2)` vanishes. -/
theorem completedRiemannZeta_eq_parisCang_at_I_regularizedUpperGamma
    {s : ℂ} (hΓ₁ : Complex.Gamma (s / 2) ≠ 0) (hΓ₂ : Complex.Gamma ((1 - s) / 2) ≠ 0) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) +
        I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s := by
  obtain ⟨hs0, hs1⟩ := ne_zero_and_ne_one_of_Gamma_ne_zero hΓ₁ hΓ₂
  rw [completedRiemannZeta_eq_parisCang_at_I hs0 hs1,
    tsum_mul_slitUpperIncompleteGamma_eq hΓ₁, tsum_mul_slitUpperIncompleteGamma_eq hΓ₂,
    ← mul_assoc, ← mul_assoc]

/-- Critical-strip specialization of `completedRiemannZeta_eq_parisCang_at_I_regularizedUpperGamma`
for `0 < s.re < 1`. -/
theorem completedRiemannZeta_eq_parisCang_at_I_of_mem_strip
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
            regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) +
        (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) +
        I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s :=
  completedRiemannZeta_eq_parisCang_at_I_regularizedUpperGamma
    (Complex.Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re]; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re, sub_re, one_re]; linarith))

end Complex

/-! ### 4. Specialization to Hardy's Z-function -/

namespace RiemannSiegel

/-- Polar phase of `Complex.Gammaℝ` on the critical line:
`Gammaℝ (1/2 + it) / ‖Gammaℝ (1/2 + it)‖ = exp (i θ(t))`. -/
theorem Gammaℝ_criticalLine_div_norm (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) / (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ : ℂ) =
      Complex.exp (I * (theta t : ℂ)) := by
  set z : ℂ := 1 / 2 + (t : ℂ) * I
  set w : ℂ := 1 / 4 + (t / 2 : ℂ) * I
  have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w]))
  have hΓ_ne : Complex.Gamma w ≠ 0 := by
    rw [← TauCeti.exp_logGamma hw_slit]; exact Complex.exp_ne_zero _
  have hΓ_norm_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hΓ_ne
  have hsplit : TauCeti.logGamma w =
      ((TauCeti.logGamma w).re : ℂ) + I * (TauCeti.logGamma w).im := by
    simpa [mul_comm] using (Complex.re_add_im (TauCeti.logGamma w)).symm
  have hΓ_exp : Complex.Gamma w =
      (‖Complex.Gamma w‖ : ℂ) * Complex.exp (I * (TauCeti.logGamma w).im) :=
    (TauCeti.exp_logGamma hw_slit).symm.trans <| (congrArg Complex.exp hsplit).trans <| by
      rw [Complex.exp_add, ← Complex.ofReal_exp, TauCeti.logGamma_re hw_slit,
        Real.exp_log hΓ_norm_pos]
  have hΓ_div : Complex.Gamma w / (‖Complex.Gamma w‖ : ℂ) =
      Complex.exp (I * (TauCeti.logGamma w).im) :=
    ((eq_div_iff (ofReal_ne_zero.mpr hΓ_norm_pos.ne')).mpr (by rw [mul_comm, ← hΓ_exp])).symm
  have hπ_norm : ‖(Real.pi : ℂ) ^ (-z / 2)‖ = Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; congr 1; norm_num [z]
  have hπ_pow : (Real.pi : ℂ) ^ (-z / 2) =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (I * (-(t / 2 * Real.log Real.pi) : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; simp only [z, ofReal_neg, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_one]; ring
  rw [Complex.Gammaℝ_def, norm_mul, Complex.ofReal_mul, hπ_norm,
    show z / 2 = w by simp [z, w]; ring, hπ_pow, mul_div_mul_comm,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'),
    hΓ_div, ← Complex.exp_add, theta_def]
  congr 1; push_cast; ring

/-- Expression of `(hardyZ t : ℂ)` in terms of `exp (I * theta t)` and
`completedRiemannZeta (1/2 + it) / Gammaℝ (1/2 + it)` via `exp_I_theta_mul_riemannZeta`. -/
theorem ofReal_hardyZ_eq_exp_I_theta_mul_completedRiemannZeta (t : ℝ) :
    (_root_.hardyZ t : ℂ) =
      Complex.exp (I * (theta t : ℂ)) * completedRiemannZeta (1 / 2 + (t : ℂ) * I) /
        Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) := by
  have hs0 : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  rw [← exp_I_theta_mul_riemannZeta t, riemannZeta_def_of_ne_zero hs0, mul_div_assoc]

private lemma Gammaℝ_one_sub_criticalLine (t : ℝ) :
    Complex.Gammaℝ (1 - (1 / 2 + (t : ℂ) * I)) =
      conj (Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)) := by
  have h1s : 1 - (1 / 2 + (t : ℂ) * I) = conj (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; norm_num
  have hneg : -(conj (1 / 2 + (t : ℂ) * I)) / 2 = conj (-(1 / 2 + (t : ℂ) * I) / 2) := by
    rw [map_div₀, map_neg, map_ofNat]
  have hhalf : conj (1 / 2 + (t : ℂ) * I) / 2 = conj ((1 / 2 + (t : ℂ) * I) / 2) := by
    rw [map_div₀, map_ofNat]
  rw [h1s, Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, hhalf, hneg, Complex.Gamma_conj,
    TauCeti.ofReal_cpow_conj Real.pi_pos.le]

/-- **Complex Paris–Cang representation of Hardy's Z-function** `hardyZ t`. -/
theorem hardyZ_eq_parisCang (t : ℝ) :
    (_root_.hardyZ t : ℂ) =
      Complex.exp (I * (theta t : ℂ)) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) *
            Complex.regularizedUpperGamma ((1 / 2 + (t : ℂ) * I) / 2)
              ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) +
        Complex.exp (-I * (theta t : ℂ)) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ ((1 / 2 + (t : ℂ) * I) - 1) *
            Complex.regularizedUpperGamma ((1 - (1 / 2 + (t : ℂ) * I)) / 2)
              ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) +
        (I ^ (((1 / 2 + (t : ℂ) * I) - 1) / 2) / ((1 / 2 + (t : ℂ) * I) - 1) -
          I ^ ((1 / 2 + (t : ℂ) * I) / 2) / (1 / 2 + (t : ℂ) * I)) /
          (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ : ℂ) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  set S₁ : ℂ := ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
    Complex.regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)
  set S₂ : ℂ := ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
    Complex.regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I)
  have hγ_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hnorm_ne : (‖Complex.Gammaℝ s‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne)
  have hdiv1 : Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) = Complex.exp (I * (theta t : ℂ)) :=
    Gammaℝ_criticalLine_div_norm t
  have hdiv2 : Complex.Gammaℝ (1 - s) / (‖Complex.Gammaℝ s‖ : ℂ) =
      Complex.exp (-I * (theta t : ℂ)) := by
    have hconj_n : (‖Complex.Gammaℝ s‖ : ℂ) = conj (‖Complex.Gammaℝ s‖ : ℂ) :=
      (Complex.conj_ofReal _).symm
    rw [Gammaℝ_one_sub_criticalLine t, div_eq_mul_inv, hconj_n, ← map_inv₀ (starRingEnd ℂ),
      ← map_mul (starRingEnd ℂ), ← div_eq_mul_inv, hdiv1, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hZ : (_root_.hardyZ t : ℂ) = completedRiemannZeta s / (‖Complex.Gammaℝ s‖ : ℂ) := by
    have hbase := ofReal_hardyZ_eq_exp_I_theta_mul_completedRiemannZeta t
    change (_root_.hardyZ t : ℂ) =
      Complex.exp (I * (theta t : ℂ)) * completedRiemannZeta s / Complex.Gammaℝ s at hbase
    rw [hbase, ← hdiv1]
    field_simp [hγ_ne, hnorm_ne]
  have hpc := Complex.completedRiemannZeta_eq_parisCang_at_I_of_mem_strip
    (s := s) (by simp [s]) (by norm_num [s])
  rw [← Complex.Gammaℝ_def s, ← Complex.Gammaℝ_def (1 - s)] at hpc
  rw [hZ, hpc]
  change (Complex.Gammaℝ s * S₁ + Complex.Gammaℝ (1 - s) * S₂ +
      I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ) =
    Complex.exp (I * (theta t : ℂ)) * S₁ + Complex.exp (-I * (theta t : ℂ)) * S₂ +
      (I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ)
  rw [← hdiv1, ← hdiv2]; ring

/-- **Real symmetric Paris–Cang representation of Hardy's Z-function** `hardyZ t`. -/
theorem hardyZ_eq_parisCang_real (t : ℝ) :
    _root_.hardyZ t =
      2 * (Complex.exp (I * (theta t : ℂ)) *
        ∑' n : ℕ, (n + 1 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) *
          Complex.regularizedUpperGamma ((1 / 2 + (t : ℂ) * I) / 2)
            ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)).re +
      (-2 * (I ^ ((1 / 2 + (t : ℂ) * I) / 2) / (1 / 2 + (t : ℂ) * I)).re) /
        ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  set f : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) ^ (-s) *
    Complex.regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)
  have hs_conj : conj s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hconj_term (n : ℕ) :
      conj (f n) = (n + 1 : ℂ) ^ (s - 1) *
        Complex.regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) := by
    have hpow : conj ((n + 1 : ℂ) ^ (-s)) = (n + 1 : ℂ) ^ (s - 1) := by
      have h1 := (TauCeti.ofReal_cpow_conj (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (-s)).symm
      push_cast at h1 ⊢
      rw [h1, map_neg, hs_conj]; congr 1; ring
    have harg : conj ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) =
        (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I := by
      simp only [map_mul, Complex.conj_ofReal, map_pow, map_add, map_natCast, map_one,
        Complex.conj_I, div_eq_mul_inv, Complex.inv_I]
    dsimp only [f]
    rw [map_mul, hpow, ← Complex.regularizedUpperGamma_conj (s / 2)
      (Complex.pi_nat_sq_mul_I_mem_slitPlane n),
      show conj (s / 2) = (1 - s) / 2 by rw [map_div₀, map_ofNat, hs_conj], harg]
  have hconj_tsum : conj (Complex.exp (I * (theta t : ℂ)) * ∑' n : ℕ, f n) =
      Complex.exp (-I * (theta t : ℂ)) *
        ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
          Complex.regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      Complex.conj_tsum]
    congr 1; exact tsum_congr hconj_term
  have hpol_conj : conj (-(I ^ (s / 2) / s)) = I ^ ((s - 1) / 2) / (s - 1) := by
    have hIarg : I.arg ≠ Real.pi := by rw [Complex.arg_I]; linarith [Real.pi_pos]
    have hpow_conj : conj (I ^ (s / 2)) = I ^ ((s - 1) / 2) := by
      have hconj2 : s / 2 = conj ((1 - s) / 2) := by
        rw [map_div₀, map_sub, map_one, map_ofNat, hs_conj, sub_sub_cancel]
      rw [hconj2, Complex.cpow_conj _ _ hIarg, Complex.conj_conj, Complex.conj_I, ← Complex.inv_I,
        Complex.inv_cpow _ _ hIarg, ← Complex.cpow_neg]
      congr 1; ring
    rw [map_neg, map_div₀, hpow_conj, hs_conj, show 1 - s = -(s - 1) by ring, div_neg, neg_neg]
  have hre_pol : (I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s).re =
      -2 * (I ^ (s / 2) / s).re := by
    rw [sub_eq_add_neg, add_re, ← hpol_conj, Complex.conj_re, neg_re]; ring
  have hre_main :
      (Complex.exp (I * (theta t : ℂ)) * ∑' n : ℕ, f n +
        Complex.exp (-I * (theta t : ℂ)) *
          ∑' n : ℕ, (n + 1 : ℂ) ^ (s - 1) *
            Complex.regularizedUpperGamma ((1 - s) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I)).re =
      2 * (Complex.exp (I * (theta t : ℂ)) * ∑' n : ℕ, f n).re := by
    rw [← hconj_tsum, add_re, Complex.conj_re]; ring
  have hZ := congrArg Complex.re (hardyZ_eq_parisCang t)
  rw [Complex.ofReal_re, add_re, hre_main,
    show ((I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s) /
        (‖Complex.Gammaℝ s‖ : ℂ)).re =
      (I ^ ((s - 1) / 2) / (s - 1) - I ^ (s / 2) / s).re / ‖Complex.Gammaℝ s‖ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm,
        ← div_eq_mul_inv],
    hre_pol] at hZ
  exact hZ

/-- Trigonometric evaluation of the real part `(I ^ ((1/2 + it)/2) / (1/2 + it)).re`. -/
theorem re_I_cpow_div_criticalLine (t : ℝ) :
    (I ^ ((1 / 2 + (t : ℂ) * I) / 2) / (1 / 2 + (t : ℂ) * I)).re =
      Real.exp (-Real.pi * t / 4) *
        ((1 / 2) * Real.cos (Real.pi / 8) + t * Real.sin (Real.pi / 8)) / (1 / 4 + t ^ 2) := by
  have hI_pow : I ^ ((1 / 2 + (t : ℂ) * I) / 2) =
      (Real.exp (-Real.pi * t / 4) : ℂ) *
        ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
    have hexp : ((Real.pi / 2 : ℂ) * I) * ((1 / 2 + (t : ℂ) * I) / 2) =
        ((-Real.pi * t / 4 : ℝ) : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * I := by
      push_cast
      calc ((Real.pi : ℂ) / 2 * I) * ((1 / 2 + (t : ℂ) * I) / 2)
          = (Real.pi : ℂ) * (t : ℂ) / 4 * (I * I) + (Real.pi : ℂ) / 8 * I := by ring
        _ = (-(Real.pi : ℂ) * (t : ℂ) / 4) + (Real.pi : ℂ) / 8 * I := by rw [I_mul_I]; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hI_pow, mul_div_assoc, Complex.re_ofReal_mul, Complex.div_re, Complex.normSq_apply,
    show (1 / 2 + (t : ℂ) * I).re * (1 / 2 + (t : ℂ) * I).re +
      (1 / 2 + (t : ℂ) * I).im * (1 / 2 + (t : ℂ) * I).im = 1 / 4 + t ^ 2 by simp; ring]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_im, zero_add, div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, mul_I_im]
  ring

/-- **Explicit Paris–Cang representation of Hardy's Z-function** with elementary trigonometric
polar term (smoothed expansion at $\alpha \to i$). -/
theorem hardyZ_eq_parisCang_explicit (t : ℝ) :
    _root_.hardyZ t =
      2 * (Complex.exp (I * (theta t : ℂ)) *
        ∑' n : ℕ, (n + 1 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) *
          Complex.regularizedUpperGamma ((1 / 2 + (t : ℂ) * I) / 2)
            ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)).re +
      (-(2 : ℝ) * Real.exp (-Real.pi * t / 4) *
        ((1 / 2) * Real.cos (Real.pi / 8) + t * Real.sin (Real.pi / 8)) / (1 / 4 + t ^ 2)) /
        ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ := by
  rw [hardyZ_eq_parisCang_real t, re_I_cpow_div_criticalLine t]; ring

end RiemannSiegel

/-! ### 5. Concrete evaluations and sharpness witnesses -/

namespace Complex

/-- Concrete Paris–Cang identity at `s = 2, α = 1`, relating `π / 6` to the exponentially decaying
series `∑ (n + 1)⁻² exp (-π (n + 1)²)` and the complementary `Γ(-1/2, π(n+1)²)` series. -/
theorem parisCang_two_one_witness :
    (Real.pi : ℂ) / 6 =
      (Real.pi : ℂ)⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℂ) ^ 2)⁻¹ *
            Complex.exp (-(Real.pi : ℂ) * (n + 1 : ℂ) ^ 2) +
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℕ, (n + 1 : ℂ) *
            slitUpperIncompleteGamma (-(1 / 2)) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2) +
        1 / 2 := by
  have h := completedRiemannZeta_eq_parisCang_slitUpperIncompleteGamma
    (s := (2 : ℂ)) (α := (1 : ℂ)) two_ne_zero (by norm_num) (by simp)
  rw [TauCeti.completedRiemannZeta_two] at h
  have hterm1 (n : ℕ) : (n + 1 : ℂ) ^ (-(2 : ℂ)) *
      slitUpperIncompleteGamma ((2 : ℂ) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * 1) =
      ((n + 1 : ℂ) ^ 2)⁻¹ * Complex.exp (-(Real.pi : ℂ) * (n + 1 : ℂ) ^ 2) := by
    rw [show (2 : ℂ) / 2 = 1 by ring,
      slitUpperIncompleteGamma_one_left (pi_nat_sq_mul_mem_slitPlane (α := 1) (by simp) n),
      Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      mul_one, neg_mul]
  have hterm2 (n : ℕ) : (n + 1 : ℂ) ^ ((2 : ℂ) - 1) *
      slitUpperIncompleteGamma ((1 - (2 : ℂ)) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / 1) =
      (n + 1 : ℂ) * slitUpperIncompleteGamma (-(1 / 2)) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2) := by
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one,
      show (1 - (2 : ℂ)) / 2 = -(1 / 2) by ring, div_one]
  rw [h]; simp_rw [hterm1, hterm2]
  rw [show (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ by
      rw [show -(2 : ℂ) / 2 = -1 by ring, Complex.cpow_neg_one],
    show (Real.pi : ℂ) ^ (-(1 - (2 : ℂ)) / 2) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by congr 1; ring]
  norm_num [Complex.one_cpow]; ring

/-- Concrete boundary Paris–Cang identity at `s = 2, α = I`. -/
theorem parisCang_two_at_I_witness :
    (Real.pi : ℂ) / 6 =
      (Real.pi : ℂ)⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℂ) ^ 2)⁻¹ *
            Complex.exp (-(Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) +
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℕ, (n + 1 : ℂ) *
            slitUpperIncompleteGamma (-(1 / 2)) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) +
        I ^ (1 / 2 : ℂ) - I / 2 := by
  have h := completedRiemannZeta_eq_parisCang_at_I (s := (2 : ℂ)) two_ne_zero (by norm_num)
  rw [TauCeti.completedRiemannZeta_two] at h
  have hterm1 (n : ℕ) : (n + 1 : ℂ) ^ (-(2 : ℂ)) *
      slitUpperIncompleteGamma ((2 : ℂ) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) =
      ((n + 1 : ℂ) ^ 2)⁻¹ * Complex.exp (-(Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) := by
    rw [show (2 : ℂ) / 2 = 1 by ring,
      slitUpperIncompleteGamma_one_left (pi_nat_sq_mul_I_mem_slitPlane n), Complex.cpow_neg,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    congr 2; ring
  have hterm2 (n : ℕ) : (n + 1 : ℂ) ^ ((2 : ℂ) - 1) *
      slitUpperIncompleteGamma ((1 - (2 : ℂ)) / 2) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) =
      (n + 1 : ℂ) * slitUpperIncompleteGamma (-(1 / 2)) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 / I) := by
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one,
      show (1 - (2 : ℂ)) / 2 = -(1 / 2) by ring]
  rw [h]; simp_rw [hterm1, hterm2]
  rw [show (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ by
      rw [show -(2 : ℂ) / 2 = -1 by ring, Complex.cpow_neg_one],
    show (Real.pi : ℂ) ^ (-(1 - (2 : ℂ)) / 2) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by congr 1; ring,
    add_sub_assoc, show I ^ (((2 : ℂ) - 1) / 2) / ((2 : ℂ) - 1) - I ^ ((2 : ℂ) / 2) / 2 =
      I ^ (1 / 2 : ℂ) - I / 2 by
      rw [show ((2 : ℂ) - 1) = 1 by ring, div_one, show (2 : ℂ) / 2 = 1 by ring, Complex.cpow_one]]
  ring

/-- Sharpness witness for `α ≠ 0`: at `α = 0` and `s = 1 / 2`, `slitUpperIncompleteGamma (1 / 4) 0`
reduces to the nonzero constant `Complex.Gamma (1 / 4)`, so the Paris–Cang series fails to be
summable. -/
theorem not_summable_parisCang_at_zero :
    ¬ Summable (fun n : ℕ ↦ (n + 1 : ℂ) ^ (-(1 / 2 : ℂ)) *
      slitUpperIncompleteGamma (1 / 4) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * 0)) := by
  intro hsum
  have hgam : slitUpperIncompleteGamma (1 / 4) 0 = Complex.Gamma (1 / 4) := by
    rw [slitUpperIncompleteGamma_def, Complex.Gamma_eq_integral (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp [mul_comm]
  have hgam_ne : Complex.Gamma (1 / 4) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hsum' : Summable (fun n : ℕ ↦ Complex.Gamma (1 / 4) * (n + 1 : ℂ) ^ (-(1 / 2 : ℂ))) :=
    hsum.congr fun n ↦ by rw [mul_zero, hgam, mul_comm]
  exact not_summable_cpow_criticalLine 0 ((hsum'.mul_left (Complex.Gamma (1 / 4))⁻¹).congr
    fun n ↦ by simp only [ofReal_zero, zero_mul, add_zero]; rw [inv_mul_cancel_left₀ hgam_ne])

end Complex

namespace RiemannSiegel

/-- Central evaluation witness at `t = 0`: `_root_.hardyZ 0 = (riemannZeta (1 / 2)).re` agrees with
the explicit Paris–Cang formula. -/
theorem hardyZ_zero_eq_parisCang_explicit :
    _root_.hardyZ 0 =
      2 * (∑' n : ℕ, (n + 1 : ℂ) ^ (-(1 / 2 : ℂ)) *
          Complex.regularizedUpperGamma (1 / 4) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)).re -
        4 * Real.cos (Real.pi / 8) / ‖Complex.Gammaℝ (1 / 2)‖ := by
  have h := hardyZ_eq_parisCang_explicit 0
  simp only [ofReal_zero, zero_mul, add_zero, theta_zero, mul_zero, Complex.exp_zero, one_mul,
    neg_mul, zero_pow two_ne_zero, one_div] at h
  rw [h]
  norm_num [show (1 / 2 : ℂ) / 2 = 1 / 4 by ring, show (1 : ℂ) / 2 = (2 : ℂ)⁻¹ by norm_num]
  ring

end RiemannSiegel
