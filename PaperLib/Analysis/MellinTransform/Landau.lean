module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Landau's Real-Singularity Theorem for Laplace and Mellin Integrals

This module formalizes Landau's real-singularity theorem for Laplace integrals on `(0, ∞)` and
upper-tail Mellin integrals on `(A, ∞)` (`0 < A`) of nonnegative Borel-measurable functions
(Widder, *The Laplace Transform*, Theorem II.5b; Montgomery and Vaughan, *Multiplicative Number
Theory I: Classical Theory*, Lemma 15.1), for arbitrary real abscissae regardless of sign:

1. **Monotonicity, iterated derivatives, and local push-past**: for measurable `w ≥ 0` on `[0, ∞)`,
   real-abscissa integrability of `v ↦ w v * Real.exp (-σ * v)` propagates rightward and controls
   iterated complex derivatives on open right half-planes; agreement along `(σ₀, ∞)` with `F`
   analytic at `σ₀ : ℝ` pushes integrability and analyticity past `σ₀` to some `σ' < σ₀`
   (`MeasureTheory.laplace_integrableOn_lt_of_analyticAt`).
2. **Global real-ray propagation and meromorphic pole-freeness**: analyticity of `F` along
   `(σ_star, ∞) ⊂ ℝ` forces integrability and holomorphicity of the Laplace integral on
   `{z : ℂ | σ_star < z.re}` (`MeasureTheory.laplace_integrableOn_of_analyticOn_Ioi`), and for
   meromorphic `F` yields `F =ᶠ[𝓝[≠] z] L` and `0 ≤ meromorphicOrderAt F z` everywhere in
   `{z : ℂ | σ_star < z.re}` (`MeasureTheory.meromorphicOrderAt_nonneg_of_laplace_nonneg`).
3. **Upper-tail Mellin integrals on `(A, ∞)` (`0 < A`)**: `u = A * Real.exp v` transports `(A, ∞)`
   to `(0, ∞)`, giving `MeasureTheory.mellin_tail_integrableOn_of_analyticOn_Ioi`,
   `MeasureTheory.mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi`, and
   `MeasureTheory.mellin_tail_analyticAt_of_analyticOn_Ioi`.
4. **Explicit positive and oscillatory examples**: `g = 1` on `(1, ∞)` has a simple pole at
   `z = 1`, while `w v = Real.sin v` has continuation `(z ^ 2 + 1)⁻¹` analytic at every real
   `s ∈ ℝ` despite `Real.sin` failing to be integrable on `(0, ∞)`.

## Main declarations

- `MeasureTheory.integrableOn_laplace_of_le`, `MeasureTheory.integrableOn_complex_laplace_of_re_ge`,
  `MeasureTheory.iteratedDeriv_laplace_of_re_gt`, `MeasureTheory.analyticOnNhd_laplace_re_gt`,
  `MeasureTheory.laplace_integrableOn_lt_of_analyticAt`.
- `MeasureTheory.laplace_integrableOn_of_analyticOn_Ioi`,
  `MeasureTheory.eventuallyEq_nhdsNE_of_laplace_nonneg`,
  `MeasureTheory.meromorphicOrderAt_nonneg_of_laplace_nonneg`,
  `MeasureTheory.analyticAt_of_laplace_nonneg`.
- `MeasureTheory.integrableOn_mellin_tail_iff_laplace`,
  `MeasureTheory.integral_mellin_tail_eq_cpow_mul_laplace`,
  `MeasureTheory.mellin_tail_integrableOn_of_analyticOn_Ioi`,
  `MeasureTheory.mellin_tail_eventuallyEq_nhdsNE_of_analyticOn_Ioi`,
  `MeasureTheory.mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi`,
  `MeasureTheory.mellin_tail_analyticAt_of_analyticOn_Ioi`.
- `MeasureTheory.integral_Ioi_one_cpow_neg_eq_sub_one_inv`,
  `MeasureTheory.meromorphicOrderAt_sub_one_inv_eq_neg_one`,
  `MeasureTheory.integral_Ioi_sin_mul_cexp_neg`,
  `MeasureTheory.analyticAt_sq_add_one_inv_ofReal_and_not_integrableOn_sin`.

## References

* Brian Conrey, *Character Sums and the Riemann Hypothesis*, arXiv:2404.19647 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Real Complex
open scoped Topology

namespace MeasureTheory

/-! ### Monotonicity, holomorphicity, and local abscissa push-past for Laplace integrals -/

section LaplaceLocal

private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (v : ℝ) :
    ‖Complex.exp (-z * v)‖ = Real.exp (-z.re * v) := by
  rw [Complex.norm_exp]; simp [neg_re, mul_re, ofReal_re, ofReal_im]

private lemma cexp_neg_ofReal_mul (s v : ℝ) :
    Complex.exp (-(s : ℂ) * v) = (Real.exp (-s * v) : ℂ) := by
  rw [← ofReal_neg, ← ofReal_mul, ofReal_exp]

private lemma convex_re_gt (σ : ℝ) : Convex ℝ {z : ℂ | σ < z.re} := by
  intro z₁ (hz₁ : σ < z₁.re) z₂ (hz₂ : σ < z₂.re) a b ha hb hab
  change σ < (a • z₁ + b • z₂).re
  simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hz₂
  · have h1 : a * σ < a * z₁.re := mul_lt_mul_of_pos_left hz₁ ha_pos
    have h2 : b * σ ≤ b * z₂.re := mul_le_mul_of_nonneg_left hz₂.le hb
    have h3 : a * σ + b * σ = σ := by linear_combination σ * hab
    linarith

private lemma pow_mul_exp_neg_le_factorial {k : ℕ} {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) :
    v ^ k * Real.exp (-ε * v) ≤ (Nat.factorial k : ℝ) / ε ^ k := by
  have hexp := Real.pow_div_factorial_le_exp (ε * v) (mul_nonneg hε.le hv) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at hexp
  rw [show -ε * v = -(ε * v) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _),
    div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε k)]
  nlinarith

/-- Rightward monotonicity in the real abscissa for Laplace integrals of nonnegative measurable
functions on `(0, ∞)`. -/
theorem integrableOn_laplace_of_le {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hint : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ₁ * v)) (Set.Ioi 0)) :
    IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ₂ * v)) (Set.Ioi 0) := by
  refine Integrable.mono' hint
    (hw_meas.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσ) hv.le)) (hw_nonneg v hv.le)

/-- Real-abscissa integrability of a nonnegative measurable kernel `w` at `σ` implies Bochner
integrability of `v ↦ (w v : ℂ) * Complex.exp (-z * v)` on `(0, ∞)` whenever `σ ≤ z.re`. -/
theorem integrableOn_complex_laplace_of_re_ge {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ : ℝ} {z : ℂ} (hz : σ ≤ z.re)
    (hint : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0)) :
    IntegrableOn (fun v : ℝ ↦ (w v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0) := by
  refine Integrable.mono' hint
    ((Complex.continuous_ofReal.measurable.comp hw_meas).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg v hv.le),
    norm_cexp_neg_mul_ofReal]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) hv.le)) (hw_nonneg v hv.le)

private lemma integrableOn_pow_mul_exp_of_integrableOn {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v)
    {σ' σ : ℝ} (hσ' : σ' < σ)
    (hint : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ' * v)) (Set.Ioi 0)) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * w v * Real.exp (-σ * v)) (Set.Ioi 0) := by
  set ε : ℝ := σ - σ'
  have hε : 0 < ε := sub_pos.mpr hσ'
  refine Integrable.mono' (hint.const_mul ((Nat.factorial k : ℝ) / ε ^ k))
    (((continuous_pow k).measurable.mul hw_meas).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
    (Real.exp_pos _).le)]
  calc
    v ^ k * w v * Real.exp (-σ * v)
        = (v ^ k * Real.exp (-ε * v)) * (w v * Real.exp (-σ' * v)) := by
      rw [show -σ * v = -ε * v + -σ' * v by simp [ε]; ring, Real.exp_add]; ring
    _ ≤ ((Nat.factorial k : ℝ) / ε ^ k) * (w v * Real.exp (-σ' * v)) :=
      mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le_factorial hε hv.le)
        (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)

private lemma hasDerivAt_laplace_iter {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    (k : ℕ) {z₀ : ℂ} (hz₀ : σ₀ < z₀.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-z * v))
      (∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ (k + 1) * (w v : ℂ) * Complex.exp (-z₀ * v)) z₀ := by
  set d₀ : ℝ := (z₀.re - σ₀) / 3
  have hd₀ : 0 < d₀ := div_pos (sub_pos.mpr hz₀) (by norm_num)
  set σ : ℝ := σ₀ + d₀
  set σ' : ℝ := (σ₀ + σ) / 2
  have hσ'_gt : σ₀ < σ' := by simp [σ', σ]; linarith [hd₀]
  have hσ'_lt : σ' < σ := by simp [σ', σ]; linarith [hd₀]
  have hσ_le_z₀ : σ ≤ z₀.re := by simp [σ, d₀]; linarith [hd₀]
  set F : ℂ → ℝ → ℂ := fun z v ↦ (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-z * v)
  set F' : ℂ → ℝ → ℂ := fun z v ↦ (-v : ℂ) ^ (k + 1) * (w v : ℂ) * Complex.exp (-z * v)
  have hmeas_m : ∀ (m : ℕ) (z : ℂ), AEStronglyMeasurable
      (fun v : ℝ ↦ (-v : ℂ) ^ m * (w v : ℂ) * Complex.exp (-z * v))
      (volume.restrict (Set.Ioi 0)) := fun m z ↦
    (((Complex.continuous_ofReal.measurable.neg.pow_const m).mul
      (Complex.continuous_ofReal.measurable.comp hw_meas)).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hint_F₀ : IntegrableOn (F z₀) (Set.Ioi 0) := by
    refine Integrable.mono'
      (integrableOn_pow_mul_exp_of_integrableOn hw_meas hw_nonneg hσ'_lt (hint σ' hσ'_gt) k)
      (hmeas_m k z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    simp only [F, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv, abs_of_nonneg (hw_nonneg v hv.le), norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσ_le_z₀) hv.le))
      (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
  have h_bound : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      ∀ z ∈ Metric.ball z₀ d₀, ‖F' z v‖ ≤ v ^ (k + 1) * w v * Real.exp (-σ * v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v) z hz
    have hre_dist : z₀.re - d₀ < z.re := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < d₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    have hσz : σ ≤ z.re := by simp [σ, d₀] at hre_dist ⊢; linarith
    simp only [F', norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv, abs_of_nonneg (hw_nonneg v hv.le), norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσz) hv.le))
      (mul_nonneg (pow_nonneg hv.le (k + 1)) (hw_nonneg v hv.le))
  have h_diff : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      ∀ z ∈ Metric.ball z₀ d₀, HasDerivAt (F · v) (F' z v) z := by
    refine Eventually.of_forall fun v z _ ↦ ?_
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * v))
        ((-v : ℂ) * Complex.exp (-z * v)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (v : ℂ)).cexp
    refine (hexp.const_mul ((-v : ℂ) ^ k * (w v : ℂ))).congr_deriv ?_
    simp only [F', pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hd₀)
    (Eventually.of_forall (hmeas_m k)) hint_F₀ (hmeas_m (k + 1) z₀) h_bound
    (integrableOn_pow_mul_exp_of_integrableOn hw_meas hw_nonneg hσ'_lt (hint σ' hσ'_gt) (k + 1))
    h_diff).2

/-- On the open half-plane `{z : ℂ | σ₀ < z.re}`, the `k`-th complex derivative of the Laplace
integral of a nonnegative measurable kernel `w` is obtained by differentiating under the integral
sign. -/
theorem iteratedDeriv_laplace_of_re_gt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    (k : ℕ) {z : ℂ} (hz : σ₀ < z.re) :
    iteratedDeriv k
      (fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v)) z =
      ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-z * v) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k
          (fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v)) =ᶠ[𝓝 z]
        (fun u : ℂ ↦
          ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-u * v)) :=
      Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz) fun _ hu ↦ ih hu
    rw [heq.deriv_eq]; exact (hasDerivAt_laplace_iter hw_meas hw_nonneg hint k hz).deriv

/-- If `v ↦ w v * Real.exp (-σ * v)` is Lebesgue-integrable on `(0, ∞)` for every real `σ > σ₀`,
where `w ≥ 0` on `[0, ∞)` is measurable, then the Laplace integral is complex-analytic on the open
right half-plane `{z : ℂ | σ₀ < z.re}`. -/
theorem analyticOnNhd_laplace_re_gt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v))
      {z : ℂ | σ₀ < z.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ by
      simpa using (hasDerivAt_laplace_iter hw_meas hw_nonneg hint 0
        hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma differentiableOn_glued_laplace_ball {H F : ℂ → ℂ} {σ₀ r : ℝ} (hr : 0 < r)
    (hH_an : AnalyticOnNhd ℂ H {z : ℂ | σ₀ < z.re})
    (hFr : AnalyticOnNhd ℂ F (Metric.ball (σ₀ : ℂ) r))
    (hHF : ∀ s : ℝ, σ₀ < s → H =ᶠ[𝓝 (s : ℂ)] F) :
    DifferentiableOn ℂ (fun z : ℂ ↦ if σ₀ < z.re then H z else F z)
      (Metric.ball (((σ₀ + 1 : ℝ) : ℂ)) (1 + min (r ^ 2 / 4) 1)) := by
  set d₀ : ℝ := min (r ^ 2 / 4) 1
  have hd₀_pos : 0 < d₀ := lt_min (by positivity) one_pos
  let G : ℂ → ℂ := fun z ↦ if σ₀ < z.re then H z else F z
  have hGU : Set.EqOn G H {z : ℂ | σ₀ < z.re} :=
    fun _ (hz : σ₀ < _) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hHF_ball : Set.EqOn H F (Metric.ball (σ₀ : ℂ) r ∩ {z : ℂ | σ₀ < z.re}) := by
    set s₀ : ℝ := σ₀ + min (r / 2) 1
    have hs₀_gt : σ₀ < s₀ := lt_add_of_pos_right σ₀ (lt_min (by positivity) one_pos)
    have hs₀_mem : (s₀ : ℂ) ∈ Metric.ball (σ₀ : ℂ) r ∩ {z : ℂ | σ₀ < z.re} := by
      refine ⟨?_, by simpa using hs₀_gt⟩
      rw [Metric.mem_ball, Complex.dist_eq_re_im]
      simp only [ofReal_re, ofReal_im, sub_zero, sq, mul_zero, add_zero, s₀, add_sub_cancel_left]
      rw [Real.sqrt_mul_self (le_min (by positivity) zero_le_one)]
      linarith [min_le_left (r / 2) 1]
    exact (hH_an.mono Set.inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
      (hFr.mono Set.inter_subset_left)
      ((convex_ball (σ₀ : ℂ) r).inter (convex_re_gt σ₀)).isPreconnected hs₀_mem (hHF s₀ hs₀_gt)
  have hGF : Set.EqOn G F (Metric.ball (σ₀ : ℂ) r) := fun z hz ↦ by
    by_cases hzs : σ₀ < z.re
    · simpa [G, hzs] using hHF_ball ⟨hz, hzs⟩
    · simp [G, hzs]
  have hd₀_r : 3 * d₀ < r ^ 2 := by have h4 : d₀ ≤ r ^ 2 / 4 := min_le_left _ _; nlinarith
  intro z hz
  by_cases hzU : σ₀ < z.re
  · exact ((Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzU)
      hGU).differentiableAt_iff.mpr (hH_an z hzU).differentiableAt).differentiableWithinAt
  · replace hzU := not_lt.mp hzU
    have hzF : z ∈ Metric.ball (σ₀ : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]
      rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)] at hz
      simp only [ofReal_re, ofReal_im] at hz ⊢
      have hd₀_le_1 : d₀ ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg (z.im - 0), sq_nonneg (z.re - σ₀)]
    exact ((Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzF)
      hGF).differentiableAt_iff.mpr (hFr z hzF).differentiableAt).differentiableWithinAt

/-- Local Taylor--Tonelli push-past for Laplace integrals of nonnegative measurable functions at an
arbitrary real abscissa `σ₀ : ℝ`: if `v ↦ w v * Real.exp (-σ * v)` is integrable on `(0, ∞)` for
every `σ > σ₀` and the complex Laplace integral agrees in a neighborhood of each real `s > σ₀`
with a function `F : ℂ → ℂ` analytic at `σ₀`, then there exists `σ' < σ₀` such that real
integrability holds for all `σ ≥ σ'` and complex analyticity holds on `{z : ℂ | σ' < z.re}`. -/
theorem laplace_integrableOn_lt_of_analyticAt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    {F : ℂ → ℂ} (hF_an : AnalyticAt ℂ F (σ₀ : ℂ))
    (hHF : ∀ s : ℝ, σ₀ < s →
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) =ᶠ[𝓝 (s : ℂ)] F) :
    ∃ σ' : ℝ, σ' < σ₀ ∧
      (∀ σ : ℝ, σ' ≤ σ →
        IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0)) ∧
      ∀ z : ℂ, σ' < z.re →
        AnalyticAt ℂ
          (fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v)) z := by
  let H : ℂ → ℂ := fun u ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v)
  have hH_an : AnalyticOnNhd ℂ H {z : ℂ | σ₀ < z.re} :=
    analyticOnNhd_laplace_re_gt hw_meas hw_nonneg hint
  obtain ⟨r, hr, hFr⟩ := hF_an.exists_ball_analyticOnNhd
  set d₀ : ℝ := min (r ^ 2 / 4) 1
  have hd₀_pos : 0 < d₀ := lt_min (by positivity) one_pos
  let G : ℂ → ℂ := fun z ↦ if σ₀ < z.re then H z else F z
  have hGU : Set.EqOn G H {z : ℂ | σ₀ < z.re} :=
    fun _ (hz : σ₀ < _) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (((σ₀ + 1 : ℝ) : ℂ)) (1 + d₀)) :=
    differentiableOn_glued_laplace_ball hr hH_an hFr hHF
  set c : ℝ := σ₀ + 1
  set y : ℝ := 1 + d₀ / 2
  set σ' : ℝ := c - y
  have hy0 : 0 < y := by simp only [y]; linarith
  have hσ'_lt : σ' < σ₀ := by simp only [σ', c, y]; linarith
  have hxball : (σ' : ℂ) ∈ Metric.ball (c : ℂ) (1 + d₀) := by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      show σ' - c = -y by simp [σ'], abs_neg, abs_of_pos hy0]
    simp only [y]; linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball hG_diff hxball
  have hc_gt : σ₀ < c := by simp [c]
  have hiter_eq : ∀ k : ℕ, iteratedDeriv k G (c : ℂ) = iteratedDeriv k H (c : ℂ) :=
    fun k ↦ hGU.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) k
      (by simpa using hc_gt)
  have hterm_eq : ∀ k : ℕ,
      (Nat.factorial k : ℂ)⁻¹ • ((σ' : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ) =
        ((y ^ k / (Nat.factorial k : ℝ) *
          ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ) := by
    intro k
    rw [hiter_eq k, iteratedDeriv_laplace_of_re_gt hw_meas hw_nonneg hint k (by simpa using hc_gt),
      show (σ' : ℂ) - (c : ℂ) = -((y : ℝ) : ℂ) by exact_mod_cast (by simp [σ'] : σ' - c = -y),
      smul_eq_mul, smul_eq_mul, neg_pow]
    have hcast_int :
        ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-(c : ℂ) * v) =
          (-1 : ℂ) ^ k *
            ((∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ) := by
      have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (f := fun v ↦ v ^ k * w v * Real.exp (-c * v))
      have hcexp :
          ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-(c : ℂ) * v) =
            ∫ v in Set.Ioi (0 : ℝ),
              (-1 : ℂ) ^ k * ((v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
          rw [cexp_neg_ofReal_mul, neg_eq_neg_one_mul (v : ℂ), mul_pow]; push_cast; ring
      rw [hcexp, integral_const_mul]; exact congrArg ((-1 : ℂ) ^ k * ·) hof
    have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
    rw [hcast_int]; push_cast
    rw [show (Nat.factorial k : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (y : ℂ) ^ k * ((-1 : ℂ) ^ k *
          (∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ))) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((y : ℂ) ^ k / (Nat.factorial k : ℂ) *
          (∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ)) by ring,
      hneg1, one_mul]
  have hsumm_k : Summable (fun k : ℕ ↦
      y ^ k / (Nat.factorial k : ℝ) *
        ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v)) :=
    Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ (hterm_eq k).symm).summable
  set f_k : ℕ → ℝ → ENNReal := fun k v ↦
    ENNReal.ofReal (y ^ k / (Nat.factorial k : ℝ) * (v ^ k * w v * Real.exp (-c * v)))
  have hf_meas : ∀ k : ℕ, Measurable (f_k k) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (((continuous_pow k).measurable.mul hw_meas).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))))
  have hlint_eq : ∀ k : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), f_k k v = ENNReal.ofReal (y ^ k /
      (Nat.factorial k : ℝ) * ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v)) :=
    fun k ↦ by
      have hint_k := (integrableOn_pow_mul_exp_of_integrableOn hw_meas hw_nonneg
        (by linarith : (σ₀ + c) / 2 < c) (hint ((σ₀ + c) / 2) (by linarith)) k).const_mul
        (y ^ k / (Nat.factorial k : ℝ))
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun v : ℝ ↦
          y ^ k / (Nat.factorial k : ℝ) * (v ^ k * w v * Real.exp (-c * v)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        exact mul_nonneg (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le)) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn, integral_const_mul]
  have htsum_pt : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∑' k : ℕ, f_k k v) = ENNReal.ofReal (w v * Real.exp (-σ' * v)) :=
    fun v (hv : 0 < v) ↦ by
      have hexp_hasSum :
          HasSum (fun k : ℕ ↦ (y * v) ^ k / (Nat.factorial k : ℝ)) (Real.exp (y * v)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
      have hhasSum : HasSum
          (fun k : ℕ ↦ y ^ k / (Nat.factorial k : ℝ) * (v ^ k * w v * Real.exp (-c * v)))
          (w v * Real.exp (-σ' * v)) := by
        rw [← show Real.exp (y * v) * (w v * Real.exp (-c * v)) = w v * Real.exp (-σ' * v) by
          rw [mul_left_comm, ← Real.exp_add, show y * v + -c * v = -σ' * v by simp [σ']; ring]]
        exact (hexp_hasSum.mul_right (w v * Real.exp (-c * v))).congr_fun fun k ↦ by
          rw [mul_pow]; ring
      have hnn_k : ∀ k : ℕ, 0 ≤ y ^ k / (Nat.factorial k : ℝ) *
          (v ^ k * w v * Real.exp (-c * v)) := fun k ↦
        mul_nonneg (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le)) (Real.exp_pos _).le)
      exact (ENNReal.ofReal_tsum_of_nonneg hnn_k hhasSum.summable).symm.trans
        (congrArg ENNReal.ofReal hhasSum.tsum_eq)
  have hlint_x : ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (w v * Real.exp (-σ' * v)) < ⊤ := by
    calc
      ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (w v * Real.exp (-σ' * v))
          = ∑' k : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), f_k k v := by
        rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (htsum_pt v hv).symm,
          lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
      _ = ENNReal.ofReal (∑' k : ℕ, y ^ k / (Nat.factorial k : ℝ) *
            ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v)) := by
        simp_rw [hlint_eq]
        refine (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
          (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
          (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
            mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
              (Real.exp_pos _).le)) hsumm_k).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_σ' : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ' * v)) (Set.Ioi 0) := by
    refine ⟨(hw_meas.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)]
  have hint_ge : ∀ σ : ℝ, σ' ≤ σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0) :=
    fun _ hσ ↦ integrableOn_laplace_of_le hw_meas hw_nonneg hσ hint_σ'
  exact ⟨σ', hσ'_lt, hint_ge,
    fun z hz ↦ analyticOnNhd_laplace_re_gt hw_meas hw_nonneg (fun _ hσ ↦ hint_ge _ hσ.le) z hz⟩

end LaplaceLocal

/-! ### Global real-ray propagation and meromorphic pole-freeness -/

section LaplaceGlobal

private lemma eventuallyEq_on_Ioi_of_analytic {H F : ℂ → ℂ} {σ₀ σ₁ : ℝ}
    (hH_an : AnalyticOnNhd ℂ H {z : ℂ | σ₀ < z.re})
    (hF_an : ∀ s : ℝ, σ₀ < s → AnalyticAt ℂ F (s : ℂ))
    (hHF_gt : ∀ z : ℂ, σ₁ < z.re → H z = F z) :
    ∀ s : ℝ, σ₀ < s → H =ᶠ[𝓝 (s : ℂ)] F := by
  let U₁ : Set ℝ := {s : ℝ | σ₀ < s ∧ H =ᶠ[𝓝 (s : ℂ)] F}
  let U₂ : Set ℝ := {s : ℝ | σ₀ < s ∧ ¬ (H =ᶠ[𝓝 (s : ℂ)] F)}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]; rintro s ⟨hs, hev⟩
    rcases eventually_nhds_iff.mp hev with ⟨O, hO_eq, hO_open, hsO⟩
    exact Filter.mem_of_superset
      (((hO_open.preimage continuous_ofReal).inter isOpen_Ioi).mem_nhds ⟨hsO, hs⟩)
      fun s' ⟨hs'O, hs'⟩ ↦ ⟨hs', eventually_nhds_iff.mpr ⟨O, hO_eq, hO_open, hs'O⟩⟩
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]; rintro s ⟨hs, hnev⟩
    obtain ⟨r₁, hr₁, hHr₁⟩ :=
      (hH_an (s : ℂ) (by simpa using hs)).exists_ball_analyticOnNhd
    obtain ⟨r₂, hr₂, hFr₂⟩ := (hF_an s hs).exists_ball_analyticOnNhd
    set r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    refine Filter.mem_of_superset
      (((Metric.isOpen_ball.preimage continuous_ofReal).inter isOpen_Ioi).mem_nhds
        ⟨Metric.mem_ball_self hr, hs⟩) ?_
    rintro s' ⟨hs'B, hs'⟩
    refine ⟨hs', fun hev' ↦
      hnev (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (s : ℂ) hr) ?_)⟩
    have hHr' := hHr₁.mono (Metric.ball_subset_ball (min_le_left r₁ r₂))
    exact hHr'.eqOn_of_preconnected_of_eventuallyEq
      (hFr₂.mono (Metric.ball_subset_ball (min_le_right r₁ r₂)))
      (convex_ball (s : ℂ) r).isPreconnected hs'B hev'
  set s_top : ℝ := max σ₀ σ₁ + 1
  have htop_gt₀ : σ₀ < s_top := lt_of_le_of_lt (le_max_left σ₀ σ₁) (lt_add_one _)
  have htop_gt₁ : σ₁ < s_top := lt_of_le_of_lt (le_max_right σ₀ σ₁) (lt_add_one _)
  have htop_in : s_top ∈ U₁ := ⟨htop_gt₀, Filter.eventuallyEq_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using htop_gt₁))
    fun z hz ↦ hHF_gt z hz⟩
  intro s hs
  rcases isPreconnected_Ioi.subset_or_subset hU₁_open hU₂_open
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (fun t ht ↦ by
        by_cases h : H =ᶠ[𝓝 (t : ℂ)] F
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, h⟩) with h1 | h2
  · exact (h1 hs).2
  · exact absurd htop_in.2 (h2 htop_gt₀).2

private lemma eventuallyEq_nhdsNE_of_meromorphicOn_re_gt {F H : ℂ → ℂ} {σ_star σ₁ : ℝ}
    (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hH_an : AnalyticOnNhd ℂ H {z : ℂ | σ_star < z.re})
    (hFH : ∀ z : ℂ, σ₁ < z.re → H z = F z) {z : ℂ} (hz : σ_star < z.re) :
    F =ᶠ[𝓝[≠] z] H := by
  let U : Set ℂ := {u : ℂ | σ_star < u.re}
  have hH_mero : MeromorphicOn H U := fun u hu ↦ (hH_an u hu).meromorphicAt
  have hsub_mero : MeromorphicOn (F - H) U := hF_mero.sub hH_mero
  set s₀ : ℝ := max σ_star σ₁ + 1
  have hs₀_U : (s₀ : ℂ) ∈ U := by
    change σ_star < (s₀ : ℂ).re
    simp only [ofReal_re, s₀]
    exact lt_of_le_of_lt (le_max_left σ_star σ₁) (lt_add_one _)
  have hs₀_gt₁ : σ₁ < (s₀ : ℂ).re := by
    simp only [ofReal_re, s₀]
    exact lt_of_le_of_lt (le_max_right σ_star σ₁) (lt_add_one _)
  have htop_s₀ : meromorphicOrderAt (F - H) (s₀ : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact (Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_gt₁)
      fun u hu ↦ by simp [hFH u hu]).filter_mono nhdsWithin_le_nhds
  have htop_z : meromorphicOrderAt (F - H) z = ⊤ :=
    hsub_mero.meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_re_gt σ_star).isPreconnected hs₀_U hz htop_s₀
  simpa [sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp htop_z

/-- Landau's real-singularity propagation for Laplace integrals of nonnegative measurable
functions: if `v ↦ w v * Real.exp (-σ * v)` is integrable on `(0, ∞)` for `σ > σ₁`, its complex
Laplace integral equals `F` on `{z : ℂ | σ₁ < z.re}`, and `F` is complex-analytic at `(s : ℂ)` for
every real `s > σ_star`, then the Laplace integral is integrable (real and complex) and
complex-analytic on `{z : ℂ | σ_star < z.re}` and agrees with `F` in a complex neighborhood of
every real `s > σ_star`. -/
theorem laplace_integrableOn_of_analyticOn_Ioi {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    {F : ℂ → ℂ}
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ)) :
    (∀ σ : ℝ, σ_star < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0)) ∧
    (∀ z : ℂ, σ_star < z.re →
      IntegrableOn (fun v : ℝ ↦ (w v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0)) ∧
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v))
      {z : ℂ | σ_star < z.re} ∧
    ∀ s : ℝ, σ_star < s →
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) =ᶠ[𝓝 (s : ℂ)] F := by
  let S : Set ℝ := {σ : ℝ | σ_star ≤ σ ∧ ∀ τ : ℝ, σ < τ →
    IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-τ * v)) (Set.Ioi 0)}
  have hS_top : max σ_star σ₁ ∈ S :=
    ⟨le_max_left _ _, fun τ hτ ↦ hint τ (lt_of_le_of_lt (le_max_right _ _) hτ)⟩
  have hS_ne : S.Nonempty := ⟨max σ_star σ₁, hS_top⟩
  have hS_bdd : BddBelow S := ⟨σ_star, fun _ h ↦ h.1⟩
  set σ₀ : ℝ := sInf S
  have hσ_le : σ_star ≤ σ₀ := le_csInf hS_ne fun _ h ↦ h.1
  have hσ₀_int : ∀ τ : ℝ, σ₀ < τ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-τ * v)) (Set.Ioi 0) := fun τ hτ ↦ by
    obtain ⟨σ, hσS, hστ⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hτ
    exact hσS.2 τ hστ
  have hσ₀_eq : σ₀ = σ_star := by
    by_contra hne
    have hlt : σ_star < σ₀ := lt_of_le_of_ne hσ_le (Ne.symm hne)
    have hH_an₀ : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v))
        {z : ℂ | σ₀ < z.re} :=
      analyticOnNhd_laplace_re_gt hw_meas hw_nonneg hσ₀_int
    have hHF₀ := eventuallyEq_on_Ioi_of_analytic hH_an₀
      (fun s hs ↦ hF_an s (hlt.trans hs)) hF_eq
    obtain ⟨σ', hσ'_lt, hσ'_int, -⟩ :=
      laplace_integrableOn_lt_of_analyticAt hw_meas hw_nonneg hσ₀_int (hF_an σ₀ hlt) hHF₀
    have hmem : max σ_star σ' ∈ S :=
      ⟨le_max_left _ _, fun τ hτ ↦ hσ'_int τ (lt_of_le_of_lt (le_max_right _ _) hτ).le⟩
    exact not_lt_of_ge (csInf_le hS_bdd hmem) (max_lt hlt hσ'_lt)
  have hint_star : ∀ σ : ℝ, σ_star < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0) :=
    hσ₀_eq ▸ hσ₀_int
  have hH_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v))
      {z : ℂ | σ_star < z.re} :=
    analyticOnNhd_laplace_re_gt hw_meas hw_nonneg hint_star
  exact ⟨hint_star,
    fun z hz ↦ integrableOn_complex_laplace_of_re_ge hw_meas hw_nonneg le_rfl (hint_star z.re hz),
    hH_an, eventuallyEq_on_Ioi_of_analytic hH_an hF_an hF_eq⟩

/-- Under the hypotheses of Landau's theorem for a nonnegative Laplace integral, any meromorphic
continuation `F` on `{z : ℂ | σ_star < z.re}` agrees on a punctured neighborhood of every point `z`
in `{z : ℂ | σ_star < z.re}` with the complex Laplace integral. -/
theorem eventuallyEq_nhdsNE_of_laplace_nonneg {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) :
    F =ᶠ[𝓝[≠] z] fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v) :=
  eventuallyEq_nhdsNE_of_meromorphicOn_re_gt hF_mero
    (laplace_integrableOn_of_analyticOn_Ioi hw_meas hw_nonneg hint hF_eq hF_an).2.2.1 hF_eq hz

/-- Half-plane pole-free theorem for Laplace integrals of nonnegative measurable functions: if `F`
is meromorphic on `{z : ℂ | σ_star < z.re}`, agrees on `{z : ℂ | σ₁ < z.re}` with the Laplace
integral of `w ≥ 0`, and is analytic at every real `s > σ_star`, then `0 ≤ meromorphicOrderAt F z`
for every `z` with `σ_star < z.re` (so `F` has no poles in `{z : ℂ | σ_star < z.re}`). -/
theorem meromorphicOrderAt_nonneg_of_laplace_nonneg {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) :
    0 ≤ meromorphicOrderAt F z := by
  have hL_an :=
    (laplace_integrableOn_of_analyticOn_Ioi hw_meas hw_nonneg hint hF_eq hF_an).2.2.1 z hz
  rw [meromorphicOrderAt_congr
    (eventuallyEq_nhdsNE_of_laplace_nonneg hw_meas hw_nonneg hint hF_mero hF_eq hF_an hz)]
  exact hL_an.meromorphicOrderAt_nonneg

/-- At any point `z` in `{z : ℂ | σ_star < z.re}` where the meromorphic continuation `F` is
continuous, `F z` equals the Laplace integral of `w` at `z` and `F` is complex-analytic at `z`. -/
theorem analyticAt_of_laplace_nonneg {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) (hcont : ContinuousAt F z) :
    F z = (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) ∧ AnalyticAt ℂ F z := by
  have hL_an :=
    (laplace_integrableOn_of_analyticOn_Ioi hw_meas hw_nonneg hint hF_eq hF_an).2.2.1 z hz
  have hev_ne :=
    eventuallyEq_nhdsNE_of_laplace_nonneg hw_meas hw_nonneg hint hF_mero hF_eq hF_an hz
  have hev : F =ᶠ[𝓝 z] fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v) :=
    (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hL_an.continuousAt).mp hev_ne
  exact ⟨hev.eq_of_nhds, hL_an.congr hev.symm⟩

end LaplaceGlobal

/-! ### Upper-tail Mellin integrals on `(A, ∞)` (`0 < A`, Montgomery--Vaughan Lemma 15.1) -/

section MellinTail

private lemma image_mul_exp_Ioi {A : ℝ} (hA : 0 < A) :
    (fun v : ℝ ↦ A * Real.exp v) '' Set.Ioi (0 : ℝ) = Set.Ioi A := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact lt_mul_of_one_lt_right hA (Real.one_lt_exp_iff.mpr hv)
  · intro hu
    refine ⟨Real.log (u / A), Real.log_pos ((one_lt_div hA).mpr hu), ?_⟩
    rw [Real.exp_log (div_pos (hA.trans hu) hA), mul_div_cancel₀ _ hA.ne']

private lemma ofReal_mul_exp_cpow_neg {A : ℝ} (hA : 0 < A) (v : ℝ) (z : ℂ) :
    ((A * Real.exp v : ℝ) : ℂ) ^ (-z) = (A : ℂ) ^ (-z) * Complex.exp (-z * v) := by
  have hAe : 0 < A * Real.exp v := mul_pos hA (Real.exp_pos v)
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hAe.ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne'),
    ← Complex.ofReal_log hAe.le, ← Complex.ofReal_log hA.le,
    Real.log_mul hA.ne' (Real.exp_pos v).ne', Real.log_exp, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_comm (v : ℂ) (-z)]

private lemma analyticAt_mul_cpow_neg {A : ℝ} (hA : 0 < A) (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ (A : ℂ) * (A : ℂ) ^ (-u)) z := by
  have hfn : (fun u : ℂ ↦ (A : ℂ) * (A : ℂ) ^ (-u)) =
      fun u : ℂ ↦ (A : ℂ) * Complex.exp ((Complex.log (A : ℂ)) * (-u)) := by
    ext u; rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne')]
  rw [hfn]
  fun_prop

private lemma mul_cpow_neg_ne_zero {A : ℝ} (hA : 0 < A) (z : ℂ) :
    (A : ℂ) * (A : ℂ) ^ (-z) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hA.ne')
    (by rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA.ne')]; exact Complex.exp_ne_zero _)

/-- Under the exponential substitution `u = A * Real.exp v` (`0 < A`), Lebesgue integrability of
`u ↦ g u * u ^ (-σ)` on `(A, ∞)` is equivalent to Lebesgue integrability of
`v ↦ (Real.exp v * g (A * Real.exp v)) * Real.exp (-σ * v)` on `(0, ∞)`. -/
theorem integrableOn_mellin_tail_iff_laplace {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) (σ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A) ↔
      IntegrableOn
        (fun v : ℝ ↦ (Real.exp v * g (A * Real.exp v)) * Real.exp (-σ * v))
        (Set.Ioi 0) := by
  rw [← image_mul_exp_Ioi hA,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul A).hasDerivWithinAt)
      (fun v₁ _ v₂ _ h ↦ Real.exp_injective (mul_left_cancel₀ hA.ne' h))]
  have hcongr : Set.EqOn
      (fun v : ℝ ↦ |A * Real.exp v| • (g (A * Real.exp v) * (A * Real.exp v) ^ (-σ)))
      (fun v : ℝ ↦ (A * A ^ (-σ)) * ((Real.exp v * g (A * Real.exp v)) * Real.exp (-σ * v)))
      (Set.Ioi 0) := fun v _ ↦ by
    dsimp only
    rw [abs_of_pos (mul_pos hA (Real.exp_pos v)), smul_eq_mul,
      Real.mul_rpow hA.le (Real.exp_pos v).le, ← Real.exp_mul, show v * -σ = -σ * v by ring]
    ring
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  have hAσ : A * A ^ (-σ) ≠ 0 := mul_ne_zero hA.ne' (Real.rpow_pos_of_pos hA _).ne'
  exact ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul (A * A ^ (-σ))⁻¹)
      (fun _ _ ↦ inv_mul_cancel_left₀ hAσ _) measurableSet_Ioi,
    fun h ↦ h.const_mul (A * A ^ (-σ))⟩

/-- Exponential change of variables `u = A * Real.exp v` (`0 < A`) expressing an upper-tail
complex Mellin integral on `(A, ∞)` as `(A : ℂ) * (A : ℂ) ^ (-z)` times a complex Laplace integral
on `(0, ∞)`. -/
theorem integral_mellin_tail_eq_cpow_mul_laplace {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) (z : ℂ) :
    (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) =
      (A : ℂ) * (A : ℂ) ^ (-z) *
        ∫ v in Set.Ioi (0 : ℝ),
          ((Real.exp v * g (A * Real.exp v) : ℝ) : ℂ) * Complex.exp (-z * v) := by
  rw [← image_mul_exp_Ioi hA,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul A).hasDerivWithinAt)
      (fun v₁ _ v₂ _ h ↦ Real.exp_injective (mul_left_cancel₀ hA.ne' h))]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [abs_of_pos (mul_pos hA (Real.exp_pos v)), Complex.real_smul, ofReal_mul_exp_cpow_neg hA]
  push_cast
  ring

/-- Upper-tail Mellin form of Landau's real-singularity theorem on `(A, ∞)` (`0 < A`): if
`g : ℝ → ℝ` is measurable with `0 ≤ g u` for `A ≤ u`, `u ↦ g u * u ^ (-σ)` is Lebesgue-integrable
on `(A, ∞)` for `σ > σ₁`, its complex Mellin tail integral equals `F` on `{z : ℂ | σ₁ < z.re}`,
and `F` is complex-analytic at `(s : ℂ)` for every real `s > σ_star`, then the Mellin tail integral
is integrable (real and complex) and complex-analytic on `{z : ℂ | σ_star < z.re}` and agrees with
`F` in a complex neighborhood of every real `s > σ_star`. -/
theorem mellin_tail_integrableOn_of_analyticOn_Ioi {A : ℝ} (hA : 0 < A) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ u : ℝ, A ≤ u → 0 ≤ g u) {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A))
    {F : ℂ → ℂ}
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ)) :
    (∀ σ : ℝ, σ_star < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A)) ∧
    (∀ z : ℂ, σ_star < z.re →
      IntegrableOn (fun u : ℝ ↦ (g u : ℂ) * (u : ℂ) ^ (-z)) (Set.Ioi A)) ∧
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z))
      {z : ℂ | σ_star < z.re} ∧
    ∀ s : ℝ, σ_star < s →
      (fun z : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) =ᶠ[𝓝 (s : ℂ)] F := by
  let w : ℝ → ℝ := fun v ↦ Real.exp v * g (A * Real.exp v)
  have hw_meas : Measurable w :=
    Real.continuous_exp.measurable.mul
      (hg_meas.comp (measurable_const.mul Real.continuous_exp.measurable))
  have hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v := fun v hv ↦
    mul_nonneg (Real.exp_pos v).le
      (hg_nonneg (A * Real.exp v) (le_mul_of_one_le_right hA.le (Real.one_le_exp hv)))
  have hw_int : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0) :=
    fun σ hσ ↦ (integrableOn_mellin_tail_iff_laplace hA g σ).mp (hint σ hσ)
  let Φ : ℂ → ℂ := fun z ↦ (A : ℂ) * (A : ℂ) ^ (-z)
  let F_L : ℂ → ℂ := fun z ↦ (Φ z)⁻¹ * F z
  have hFL_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F_L z := fun z hz ↦ by
    have hm := (hF_eq z hz).symm.trans (integral_mellin_tail_eq_cpow_mul_laplace hA g z)
    have hmul : (Φ z)⁻¹ * F z = (Φ z)⁻¹ *
        (Φ z * ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) :=
      congrArg ((Φ z)⁻¹ * ·) hm
    rwa [inv_mul_cancel_left₀ (mul_cpow_neg_ne_zero hA z), eq_comm] at hmul
  have hFL_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F_L (s : ℂ) := fun s hs ↦
    ((analyticAt_mul_cpow_neg hA (s : ℂ)).inv (mul_cpow_neg_ne_zero hA (s : ℂ))).mul (hF_an s hs)
  obtain ⟨hw_star, hw_cstar, hLw_an, hLw_ev⟩ :=
    laplace_integrableOn_of_analyticOn_Ioi hw_meas hw_nonneg hw_int hFL_eq hFL_an
  have hg_star : ∀ σ : ℝ, σ_star < σ →
      IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A) :=
    fun σ hσ ↦ (integrableOn_mellin_tail_iff_laplace hA g σ).mpr (hw_star σ hσ)
  have hg_cstar : ∀ z : ℂ, σ_star < z.re →
      IntegrableOn (fun u : ℝ ↦ (g u : ℂ) * (u : ℂ) ^ (-z)) (Set.Ioi A) := fun z hz ↦ by
    rw [← image_mul_exp_Ioi hA,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul A).hasDerivWithinAt)
        (fun v₁ _ v₂ _ h ↦ Real.exp_injective (mul_left_cancel₀ hA.ne' h))]
    refine IntegrableOn.congr_fun ((hw_cstar z hz).const_mul (Φ z)) (fun v _ ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (mul_pos hA (Real.exp_pos v)), Complex.real_smul, ofReal_mul_exp_cpow_neg hA]
    simp only [Φ, w]; push_cast; ring
  have hM_eq : (fun z : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Φ z * ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v) := by
    ext z; exact integral_mellin_tail_eq_cpow_mul_laplace hA g z
  have hM_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) {z : ℂ | σ_star < z.re} := by
    rw [hM_eq]
    exact fun z hz ↦ (analyticAt_mul_cpow_neg hA z).mul (hLw_an z hz)
  have hM_ev : ∀ s : ℝ, σ_star < s →
      (fun z : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) =ᶠ[𝓝 (s : ℂ)] F := fun s hs ↦ by
    filter_upwards [hLw_ev s hs] with z hz
    rw [integral_mellin_tail_eq_cpow_mul_laplace hA g z]
    change Φ z * (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z
    rw [hz]
    exact mul_inv_cancel_left₀ (mul_cpow_neg_ne_zero hA z) (F z)
  exact ⟨hg_star, hg_cstar, hM_an, hM_ev⟩

/-- For a measurable kernel `g ≥ 0` on `[A, ∞)` (`0 < A`) whose upper-tail Mellin integral agrees
on `{z : ℂ | σ₁ < z.re}` with `F` meromorphic on `{z : ℂ | σ_star < z.re}` and analytic along
`(σ_star, ∞) ⊂ ℝ`, `F` agrees on a punctured neighborhood of every `z` in `{z : ℂ | σ_star < z.re}`
with the upper-tail Mellin integral. -/
theorem mellin_tail_eventuallyEq_nhdsNE_of_analyticOn_Ioi {A : ℝ} (hA : 0 < A)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ u : ℝ, A ≤ u → 0 ≤ g u)
    {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) :
    F =ᶠ[𝓝[≠] z] fun w : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-w) :=
  eventuallyEq_nhdsNE_of_meromorphicOn_re_gt hF_mero
    (mellin_tail_integrableOn_of_analyticOn_Ioi hA hg_meas hg_nonneg hint hF_eq hF_an).2.2.1
    hF_eq hz

/-- Half-plane pole-free theorem for upper-tail Mellin integrals on `(A, ∞)` (`0 < A`): if `F` is
meromorphic on `{z : ℂ | σ_star < z.re}`, agrees on `{z : ℂ | σ₁ < z.re}` with the upper-tail
Mellin integral of `g ≥ 0`, and is analytic at every real `s > σ_star`, then
`0 ≤ meromorphicOrderAt F z` for every `z` with `σ_star < z.re` (so `F` has no poles anywhere in
`{z : ℂ | σ_star < z.re}`). -/
theorem mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi {A : ℝ} (hA : 0 < A)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ u : ℝ, A ≤ u → 0 ≤ g u)
    {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) :
    0 ≤ meromorphicOrderAt F z := by
  have hM_an :=
    (mellin_tail_integrableOn_of_analyticOn_Ioi hA hg_meas hg_nonneg hint hF_eq hF_an).2.2.1 z hz
  rw [meromorphicOrderAt_congr
    (mellin_tail_eventuallyEq_nhdsNE_of_analyticOn_Ioi hA hg_meas hg_nonneg hint hF_mero hF_eq
      hF_an hz)]
  exact hM_an.meromorphicOrderAt_nonneg

/-- For a measurable kernel `g ≥ 0` on `[A, ∞)` (`0 < A`) whose upper-tail Mellin integral agrees
on `{z : ℂ | σ₁ < z.re}` with `F` meromorphic on `{z : ℂ | σ_star < z.re}` and analytic along
`(σ_star, ∞) ⊂ ℝ`, at any point `z` in `{z : ℂ | σ_star < z.re}` where `F` is continuous, `F z`
equals the upper-tail Mellin integral at `z` and `F` is complex-analytic at `z`. -/
theorem mellin_tail_analyticAt_of_analyticOn_Ioi {A : ℝ} (hA : 0 < A)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ u : ℝ, A ≤ u → 0 ≤ g u)
    {σ_star σ₁ : ℝ}
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Set.Ioi A))
    {F : ℂ → ℂ} (hF_mero : MeromorphicOn F {z : ℂ | σ_star < z.re})
    (hF_eq : ∀ z : ℂ, σ₁ < z.re →
      (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) = F z)
    (hF_an : ∀ s : ℝ, σ_star < s → AnalyticAt ℂ F (s : ℂ))
    {z : ℂ} (hz : σ_star < z.re) (hcont : ContinuousAt F z) :
    F z = (∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-z)) ∧ AnalyticAt ℂ F z := by
  have hM_an :=
    (mellin_tail_integrableOn_of_analyticOn_Ioi hA hg_meas hg_nonneg hint hF_eq hF_an).2.2.1 z hz
  have hev_ne := mellin_tail_eventuallyEq_nhdsNE_of_analyticOn_Ioi hA hg_meas hg_nonneg hint
    hF_mero hF_eq hF_an hz
  have hev : F =ᶠ[𝓝 z] fun w : ℂ ↦ ∫ u in Set.Ioi A, (g u : ℂ) * (u : ℂ) ^ (-w) :=
    (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hM_an.continuousAt).mp hev_ne
  exact ⟨hev.eq_of_nhds, hM_an.congr hev.symm⟩

end MellinTail

/-! ### Positive abscissa example and oscillatory sharpness counterexample -/

section Witnesses

/-- For `1 < z.re`, the constant nonnegative kernel `g = 1` on `(1, ∞)` has upper-tail Mellin
integral `∫ u in Set.Ioi 1, (u : ℂ) ^ (-z) = (z - 1)⁻¹`. -/
theorem integral_Ioi_one_cpow_neg_eq_sub_one_inv {z : ℂ} (hz : 1 < z.re) :
    (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-z)) = (z - 1)⁻¹ := by
  rw [integral_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow]
  have hz1 : -z + 1 ≠ 0 := fun h ↦ by
    have : (-z + 1).re = 0 := by rw [h, zero_re]
    simp only [add_re, neg_re, one_re] at this; linarith
  have hz2 : z - 1 ≠ 0 := fun h ↦ hz1 (by linear_combination -h)
  field_simp
  ring

/-- At the real convergence abscissa `z = 1`, the meromorphic continuation `z ↦ (z - 1)⁻¹` of
`∫ u in Set.Ioi 1, (u : ℂ) ^ (-z)` has a simple pole (`meromorphicOrderAt = -1 < 0`), fails to be
complex-analytic, and `u ↦ u ^ (-1 : ℝ)` is not Lebesgue-integrable on `(1, ∞)`. -/
theorem meromorphicOrderAt_sub_one_inv_eq_neg_one :
    meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) (1 : ℂ) = -1 ∧
      ¬ AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) (1 : ℂ) ∧
      ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioi 1) := by
  have hord : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) (1 : ℂ) = -1 := by
    have h := meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := (1 : ℂ)) (n := (-1 : ℤ))
    exact (congrArg (meromorphicOrderAt · 1) (funext fun z : ℂ ↦ (zpow_neg_one (z - 1)).symm)).trans
      h
  have hnot_an : ¬ AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) (1 : ℂ) := fun han ↦ by
    have hnn := han.meromorphicOrderAt_nonneg
    rw [hord] at hnn
    exact absurd hnn (by decide)
  have hnot_int : ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioi 1) := fun hint ↦
    not_integrableOn_Ioi_inv (a := (1 : ℝ))
      (hint.congr_fun (fun u _ ↦ Real.rpow_neg_one u) measurableSet_Ioi)
  exact ⟨hord, hnot_an, hnot_int⟩

/-- For `0 < z.re`, the sign-changing kernel `w v = Real.sin v` has Laplace integral
`∫ v in Set.Ioi 0, (Real.sin v : ℂ) * Complex.exp (-z * v) = (z ^ 2 + 1)⁻¹`. -/
theorem integral_Ioi_sin_mul_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    (∫ v in Set.Ioi (0 : ℝ), (Real.sin v : ℂ) * Complex.exp (-z * v)) = (z ^ 2 + 1)⁻¹ := by
  have hre₁ : (I - z).re < 0 := by simp [sub_re, I_re]; linarith
  have hre₂ : (-I - z).re < 0 := by simp [sub_re, neg_re, I_re]; linarith
  have hint₁ : IntegrableOn (fun v : ℝ ↦ Complex.exp ((I - z) * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre₁ 0
  have hint₂ : IntegrableOn (fun v : ℝ ↦ Complex.exp ((-I - z) * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre₂ 0
  have hfn : (fun v : ℝ ↦ (Real.sin v : ℂ) * Complex.exp (-z * v)) =
      fun v : ℝ ↦ (I / 2) * (Complex.exp ((-I - z) * v) - Complex.exp ((I - z) * v)) := by
    ext v
    rw [Complex.ofReal_sin, Complex.sin]
    have he₁ : Complex.exp (-(v : ℂ) * I) * Complex.exp (-z * v) = Complex.exp ((-I - z) * v) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he₂ : Complex.exp ((v : ℂ) * I) * Complex.exp (-z * v) = Complex.exp ((I - z) * v) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc ((Complex.exp (-(v : ℂ) * I) - Complex.exp ((v : ℂ) * I)) * I / 2) *
          Complex.exp (-z * v)
        = (I / 2) * (Complex.exp (-(v : ℂ) * I) * Complex.exp (-z * v) -
            Complex.exp ((v : ℂ) * I) * Complex.exp (-z * v)) := by ring
      _ = (I / 2) * (Complex.exp ((-I - z) * v) - Complex.exp ((I - z) * v)) := by rw [he₁, he₂]
  rw [hfn, integral_const_mul, integral_sub hint₂ hint₁,
    integral_exp_mul_complex_Ioi hre₂ 0, integral_exp_mul_complex_Ioi hre₁ 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : I - z ≠ 0 := fun h ↦ by
    have : (I - z).re = 0 := by rw [h, zero_re]
    linarith
  have h2 : -I - z ≠ 0 := fun h ↦ by
    have : (-I - z).re = 0 := by rw [h, zero_re]
    linarith
  have hfac : z ^ 2 + 1 = (I - z) * (-I - z) := by
    calc z ^ 2 + 1 = z ^ 2 - I ^ 2 := by rw [Complex.I_sq]; ring
      _ = (I - z) * (-I - z) := by ring
  have h3 : z ^ 2 + 1 ≠ 0 := hfac ▸ mul_ne_zero h1 h2
  field_simp [h1, h2, h3]
  calc I * (-(I - z) - -(-I - z)) * (z ^ 2 + 1)
      = -2 * I ^ 2 * (z ^ 2 + 1) := by ring
    _ = 2 * ((I - z) * (-I - z)) := by rw [Complex.I_sq, ← hfac]; ring
    _ = 2 * (-I - z) * (I - z) := by ring

/-- Sharpness of the nonnegativity hypothesis `0 ≤ w v`: the Laplace continuation
`z ↦ (z ^ 2 + 1)⁻¹` of `Real.sin` is complex-analytic at `(s : ℂ)` for every real `s : ℝ`
(in particular at `0` and on `(-1, ∞)`), yet `Real.sin` is not Lebesgue-integrable on `(0, ∞)`. -/
theorem analyticAt_sq_add_one_inv_ofReal_and_not_integrableOn_sin :
    (∀ s : ℝ, AnalyticAt ℂ (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) (s : ℂ)) ∧
      ¬ IntegrableOn (fun v : ℝ ↦ Real.sin v) (Set.Ioi 0) := by
  refine ⟨fun s ↦ (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 + 1) (s : ℂ)).inv ?_,
    fun hint ↦ ?_⟩
  · exact_mod_cast (by positivity : (s ^ 2 + 1 : ℝ) ≠ 0)
  · have htend := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have hsin_int : ∀ b : ℝ, (∫ v in (0 : ℝ)..b, Real.sin v) = 1 - Real.cos b := fun b ↦ by
      rw [integral_sin, Real.cos_zero]
    simp_rw [hsin_int] at htend
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hseq₀ : Tendsto (fun n : ℕ ↦ (2 * Real.pi) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop h2pi tendsto_natCast_atTop_atTop
    have hseq₁ : Tendsto (fun n : ℕ ↦ (2 * Real.pi) * (n : ℝ) + Real.pi) atTop atTop :=
      hseq₀.atTop_add tendsto_const_nhds
    have hlim₀ : Tendsto (fun n : ℕ ↦ 1 - Real.cos ((2 * Real.pi) * (n : ℝ))) atTop
        (𝓝 (∫ v in Set.Ioi (0 : ℝ), Real.sin v)) := htend.comp hseq₀
    have hlim₁ : Tendsto (fun n : ℕ ↦ 1 - Real.cos ((2 * Real.pi) * (n : ℝ) + Real.pi)) atTop
        (𝓝 (∫ v in Set.Ioi (0 : ℝ), Real.sin v)) := htend.comp hseq₁
    have hval₀ : (fun n : ℕ ↦ 1 - Real.cos ((2 * Real.pi) * (n : ℝ))) = fun _ ↦ (0 : ℝ) := by
      ext n
      have hcos : Real.cos ((2 * Real.pi) * (n : ℝ)) = 1 := by
        simpa [mul_comm] using Real.cos_nat_mul_two_pi n
      rw [hcos, sub_self]
    have hval₁ : (fun n : ℕ ↦ 1 - Real.cos ((2 * Real.pi) * (n : ℝ) + Real.pi)) =
        fun _ ↦ (2 : ℝ) := by
      ext n
      rw [Real.cos_add_pi, show (2 * Real.pi) * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi]
      norm_num
    rw [hval₀] at hlim₀
    rw [hval₁] at hlim₁
    have h0 : (∫ v in Set.Ioi (0 : ℝ), Real.sin v) = 0 :=
      tendsto_nhds_unique hlim₀ tendsto_const_nhds
    have h2 : (∫ v in Set.Ioi (0 : ℝ), Real.sin v) = 2 :=
      tendsto_nhds_unique hlim₁ tendsto_const_nhds
    linarith

end Witnesses

end MeasureTheory
