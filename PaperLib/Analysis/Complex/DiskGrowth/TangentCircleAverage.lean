module

public import PaperLib.Analysis.Complex.DiskGrowth.Defs
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tangent Subdisk Circle Averages in Disk Growth Classes

This module establishes geometric chord-distance lower bounds for circles internally tangent to the
unit circle in $\mathbb{C}$ and deduces an explicit uniform upper bound on the circle average of
$\log \|f\|$ over any internally tangent subdisk $\overline{D}(z_0, r) \subseteq \overline{D}(0, 1)$
with $r \in [3/4, 1)$ for every function $f \in \mathcal{S}_1$ (`Complex.IsDiskGrowth 1`), proved
completely under standard Lean axioms.

## Main declarations

* `Real.one_sub_dist_tangent_lower_ge`: lower-semicircle chord-distance bound
  $((1 - r) / (2 r)) x^2 \le 1 - \sqrt{x^2 + (1 - r + \sqrt{r^2 - x^2})^2}$ for $r \in (0, 1)$ and
  $x \in [-r, r]$.
* `Real.one_sub_dist_tangent_upper_ge`: upper-semicircle chord-distance bound
  $r (1 - r) \le 1 - \sqrt{x^2 + (1 - r - \sqrt{r^2 - x^2})^2}$ for $r \in (0, 1)$ and
  $x \in [-r, r]$.
* `Complex.tangentCircleAverageBound`, `Complex.tangentCircleAverageBound_def`,
  `Complex.tangentCircleAverageBound_pos`: explicit positive constant
  $\log (8 / (r (1 - r)))$ controlling tangent subdisk circle averages for $r \in [3/4, 1)$.
* `Complex.IsDiskGrowth.circleAverage_log_norm_le_of_tangent`,
  `Complex.IsDiskGrowth.integral_log_norm_circle_le_of_tangent`: circle average and angular
  integral upper bounds for $\log \|f\|$ on internally tangent subdisks when $f \in \mathcal{S}_1$.
* `Complex.isDiskGrowth_one_tangentCircleAverage_witness`,
  `Complex.isDiskGrowth_inv_one_sub_tangentCircleAverage_witness`: concrete bounded and
  boundary-pole witnesses in $\mathcal{S}_1$ on an internally tangent subdisk.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  arXiv:2409.09553 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Real Set

open scoped Interval

namespace Real

/-- Lower-semicircle chord distance bound for an internally tangent subdisk of radius `r` in
the unit disk: for `r ∈ (0, 1)` and `x ∈ [-r, r]`,
`((1 - r) / (2 * r)) * x ^ 2 ≤ 1 - √(x ^ 2 + (1 - r + √(r ^ 2 - x ^ 2)) ^ 2)`. -/
theorem one_sub_dist_tangent_lower_ge {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-r) r) :
    ((1 - r) / (2 * r)) * x ^ 2 ≤
      1 - Real.sqrt (x ^ 2 + (1 - r + Real.sqrt (r ^ 2 - x ^ 2)) ^ 2) := by
  rcases hr with ⟨hr0, hr1⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h2r : 0 < 2 * r := by positivity
  have hx_sq : x ^ 2 ≤ r ^ 2 := by nlinarith
  have hrx : 0 ≤ r ^ 2 - x ^ 2 := sub_nonneg.mpr hx_sq
  set s : ℝ := Real.sqrt (r ^ 2 - x ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hrx
  have hs_le : s ≤ r := by nlinarith [sq_nonneg x]
  set c : ℝ := ((1 - r) / (2 * r)) * x ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_le_one : c ≤ 1 := by
    have hmul : ((1 - r) / (2 * r)) * x ^ 2 ≤ ((1 - r) / (2 * r)) * r ^ 2 := by
      gcongr
    have hr2 : ((1 - r) / (2 * r)) * r ^ 2 = r * (1 - r) / 2 := by
      field_simp [hr0.ne']
    nlinarith
  have hdiff : x ^ 2 = (r - s) * (r + s) := by linarith
  have hx_div : x ^ 2 / (2 * r) ≤ r - s := by
    rw [div_le_iff₀ h2r]
    nlinarith
  have h2c : 2 * c ≤ 2 * (1 - r) * (r - s) := by
    have h2c_eq : 2 * c = 2 * (1 - r) * (x ^ 2 / (2 * r)) := by
      dsimp [c]
      field_simp [hr0.ne']
    rw [h2c_eq]
    gcongr
  have hrad_le : x ^ 2 + (1 - r + s) ^ 2 ≤ (1 - c) ^ 2 := by
    nlinarith [sq_nonneg c]
  have hsqrt_le : Real.sqrt (x ^ 2 + (1 - r + s) ^ 2) ≤ 1 - c :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hrad_le⟩
  linarith

/-- Upper-semicircle chord distance bound for an internally tangent subdisk of radius `r` in
the unit disk: for `r ∈ (0, 1)` and `x ∈ [-r, r]`,
`r * (1 - r) ≤ 1 - √(x ^ 2 + (1 - r - √(r ^ 2 - x ^ 2)) ^ 2)`. -/
theorem one_sub_dist_tangent_upper_ge {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-r) r) :
    r * (1 - r) ≤
      1 - Real.sqrt (x ^ 2 + (1 - r - Real.sqrt (r ^ 2 - x ^ 2)) ^ 2) := by
  rcases hr with ⟨hr0, hr1⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hx_sq : x ^ 2 ≤ r ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (r ^ 2 - x ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx_sq)
  have hc_lt : r * (1 - r) < 1 := by nlinarith
  have hrad_le : x ^ 2 + (1 - r - s) ^ 2 ≤ (1 - r * (1 - r)) ^ 2 := by
    nlinarith [sq_nonneg (r * (1 - r))]
  have hsqrt_le : Real.sqrt (x ^ 2 + (1 - r - s) ^ 2) ≤ 1 - r * (1 - r) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hrad_le⟩
  linarith

end Real

namespace Complex

/-- Explicit upper bound `log (8 / (r * (1 - r)))` on the circle average of `log ‖f‖` over an
internally tangent subdisk of radius `r` in the unit disk for any `f ∈ 𝒮_1`. -/
@[expose] noncomputable def tangentCircleAverageBound (r : ℝ) : ℝ :=
  Real.log (8 / (r * (1 - r)))

/-- Unfolding equation for `Complex.tangentCircleAverageBound`. -/
theorem tangentCircleAverageBound_def (r : ℝ) :
    tangentCircleAverageBound r = Real.log (8 / (r * (1 - r))) := rfl

/-- Positivity of `Complex.tangentCircleAverageBound r` for `r ∈ [3 / 4, 1)`. -/
theorem tangentCircleAverageBound_pos {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1) :
    0 < tangentCircleAverageBound r := by
  rcases hr with ⟨hr34, hr1⟩
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 0 < r * (1 - r) := mul_pos hr0 h1r
  have hgt : 1 < 8 / (r * (1 - r)) := by
    rw [one_lt_div hden]
    nlinarith
  rw [tangentCircleAverageBound_def]
  exact Real.log_pos hgt

section Helpers

/-- Norm of the center of an internally tangent subdisk `closedBall z₀ r ⊆ closedBall 0 1`
with `r ∈ (0, 1)`. -/
private lemma norm_center_eq_one_sub {z₀ : ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1)
    (htan : (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty) :
    ‖z₀‖ = 1 - r := by
  rcases hr with ⟨hr0, hr1⟩
  rcases htan with ⟨w, hw1, hw0⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hw1
  rw [Metric.mem_sphere, dist_zero_right] at hw0
  have hlow : 1 - r ≤ ‖z₀‖ := by
    have htri : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by
      simpa using norm_add_le z₀ (w - z₀)
    linarith
  have hz0_pos : 0 < ‖z₀‖ := by linarith
  set w' : ℂ := z₀ + ((r / ‖z₀‖ : ℝ) : ℂ) * z₀
  have hw'_mem : w' ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub_eq : w' - z₀ = ((r / ‖z₀‖ : ℝ) : ℂ) * z₀ := add_sub_cancel_left z₀ _
    rw [hsub_eq, norm_mul, Complex.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hz0_pos.ne']
  have hw'_le : ‖w'‖ ≤ 1 := by
    have h0 := hsub hw'_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at h0
  have hw'_eq : ‖w'‖ = ‖z₀‖ + r := by
    have hfac : w' = ((1 + r / ‖z₀‖ : ℝ) : ℂ) * z₀ := by
      dsimp [w']
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hz0_pos.ne']
  linarith

/-- Normalized tangent-circle modulus identity: for `r ∈ (0, 1)` and `φ : ℝ`,
`1 - ‖-(1 - r) * I + r * exp (φ * I)‖ ≥ (r * (1 - r) / 2) * (Real.cos φ) ^ 2`. -/
private lemma one_sub_norm_neg_one_sub_mul_I_add_exp_ge {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (φ : ℝ) :
    (r * (1 - r) / 2) * (Real.cos φ) ^ 2 ≤
      1 - ‖-((1 - r : ℝ) : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  rcases hr with ⟨hr0, hr1⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set z : ℂ := -((1 - r : ℝ) : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_eq :
      z = ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ - (1 - r) : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hz_re : z.re = r * Real.cos φ := by
    simpa [Complex.cos_ofReal_re] using congrArg Complex.re hz_eq
  have hz_im : z.im = r * Real.sin φ - (1 - r) := by
    simpa [Complex.sin_ofReal_re] using congrArg Complex.im hz_eq
  set x : ℝ := r * Real.cos φ
  have hx_mem : x ∈ Set.Icc (-r) r := by
    refine ⟨?_, ?_⟩
    · nlinarith [Real.neg_one_le_cos φ]
    · nlinarith [Real.cos_le_one φ]
  have hsin_sq : (r * Real.sin φ) ^ 2 = r ^ 2 - x ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq φ
    dsimp [x]
    linear_combination r ^ 2 * hpyth
  have hrx : 0 ≤ r ^ 2 - x ^ 2 := by
    rw [← hsin_sq]
    exact sq_nonneg _
  set s : ℝ := Real.sqrt (r ^ 2 - x ^ 2)
  have hnorm_sq : ‖z‖ ^ 2 = x ^ 2 + (r * Real.sin φ - (1 - r)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    ring
  have hcoeff : ((1 - r) / (2 * r)) * x ^ 2 = (r * (1 - r) / 2) * (Real.cos φ) ^ 2 := by
    dsimp [x]
    field_simp [hr0.ne']
  by_cases hsin : Real.sin φ ≤ 0
  · have hrsin : r * Real.sin φ = -s := by
      have hle : r * Real.sin φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le hsin
      have hsq : (-s) ^ 2 = (r * Real.sin φ) ^ 2 := by
        rw [neg_sq, Real.sq_sqrt hrx, hsin_sq]
      nlinarith [Real.sqrt_nonneg (r ^ 2 - x ^ 2)]
    have hnorm_eq : ‖z‖ = Real.sqrt (x ^ 2 + (1 - r + s) ^ 2) := by
      have hrad : x ^ 2 + (1 - r + s) ^ 2 = ‖z‖ ^ 2 := by
        rw [hnorm_sq, hrsin]
        ring
      rw [hrad, Real.sqrt_sq (norm_nonneg z)]
    rw [hnorm_eq, ← hcoeff]
    exact Real.one_sub_dist_tangent_lower_ge ⟨hr0, hr1⟩ hx_mem
  · push Not at hsin
    have hrsin : r * Real.sin φ = s := by
      have hge : 0 ≤ r * Real.sin φ := mul_nonneg hr0.le hsin.le
      have hsq : s ^ 2 = (r * Real.sin φ) ^ 2 := by
        rw [Real.sq_sqrt hrx, hsin_sq]
      nlinarith [Real.sqrt_nonneg (r ^ 2 - x ^ 2)]
    have hnorm_eq : ‖z‖ = Real.sqrt (x ^ 2 + (1 - r - s) ^ 2) := by
      have hrad : x ^ 2 + (1 - r - s) ^ 2 = ‖z‖ ^ 2 := by
        rw [hnorm_sq, hrsin]
        ring
      rw [hrad, Real.sqrt_sq (norm_nonneg z)]
    have hup := Real.one_sub_dist_tangent_upper_ge ⟨hr0, hr1⟩ hx_mem
    have hcos_le : (Real.cos φ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ)]
    have hstep : (r * (1 - r) / 2) * (Real.cos φ) ^ 2 ≤ r * (1 - r) := by
      nlinarith [mul_pos hr0 h1r]
    rw [hnorm_eq]
    exact hstep.trans hup

/-- Phase-shifted chord bound along any internally tangent circle `circleMap z₀ r θ`. -/
private lemma exists_phase_one_sub_norm_circleMap_ge {z₀ : ℂ} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1)
    (htan : (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty) :
    ∃ α : ℝ, ∀ θ : ℝ,
      (r * (1 - r) / 2) * (Real.cos (θ - α)) ^ 2 ≤ 1 - ‖circleMap z₀ r θ‖ := by
  rcases hr with ⟨hr0, hr1⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hz0_norm : ‖z₀‖ = 1 - r := norm_center_eq_one_sub ⟨hr0, hr1⟩ hsub htan
  set u : ℂ := Complex.I * z₀ / ((1 - r : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, hz0_norm, Complex.norm_of_nonneg h1r.le,
      div_self h1r.ne']
  refine ⟨Complex.arg u, fun θ ↦ ?_⟩
  have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm] at h
    simpa using h
  have hz0_eq :
      z₀ = -((1 - r : ℝ) : ℂ) * Complex.I * Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    rw [hu_exp]
    dsimp [u]
    have h1r_c : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r.ne'
    calc
      z₀ = -((Complex.I * Complex.I) * z₀) := by simp
      _ = -((1 - r : ℝ) : ℂ) * Complex.I * (Complex.I * z₀ / ((1 - r : ℝ) : ℂ)) := by
        field_simp [h1r_c]
  have hcm_norm :
      ‖circleMap z₀ r θ‖ =
        ‖-((1 - r : ℝ) : ℂ) * Complex.I +
          (r : ℂ) * Complex.exp (((θ - Complex.arg u : ℝ) : ℂ) * Complex.I)‖ := by
    rw [circleMap, hz0_eq]
    have hexp :
        Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (((θ - Complex.arg u : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfac :
        -((1 - r : ℝ) : ℂ) * Complex.I * Complex.exp ((Complex.arg u : ℂ) * Complex.I) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
          (-((1 - r : ℝ) : ℂ) * Complex.I +
            (r : ℂ) * Complex.exp (((θ - Complex.arg u : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
      rw [hexp]
      ring
    rw [hfac, norm_mul, hu_exp, hu_norm, mul_one]
  rw [hcm_norm]
  exact one_sub_norm_neg_one_sub_mul_I_add_exp_ge ⟨hr0, hr1⟩ (θ - Complex.arg u)

/-- Periodicity of `θ ↦ Real.log |Real.cos θ|` with period `2 * π`. -/
private lemma periodic_log_abs_cos :
    Function.Periodic (fun θ : ℝ ↦ Real.log |Real.cos θ|) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [Real.cos_add_two_pi]

/-- Evaluation of `∫ θ in 0..2 * π, Real.log |Real.cos θ| = -2 * Real.log 2 * Real.pi`. -/
private lemma integral_log_abs_cos_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log |Real.cos θ| = -2 * Real.log 2 * Real.pi := by
  have hcongr :
      (fun θ : ℝ ↦ Real.log |Real.cos θ|) =
        fun θ : ℝ ↦ Real.log (Real.sin (θ + Real.pi / 2)) := by
    ext θ
    rw [Real.log_abs, Real.sin_add_pi_div_two]
  rw [hcongr]
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.log (Real.sin θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (Real.pi / 2)
  rw [zero_add, add_comm (Real.pi / 2) (2 * Real.pi)] at hshift
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ Real.log (Real.sin x)) (Real.pi / 2),
    zero_add, ← hshift]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
    (by simpa [Function.comp_def] using (intervalIntegrable_log_sin (a := 0) (b := Real.pi)))
    (by simpa [Function.comp_def] using
      (intervalIntegrable_log_sin (a := Real.pi) (b := 2 * Real.pi)))
  rw [← hsplit, integral_log_sin_zero_pi]
  have hpi_per : Function.Periodic (fun θ : ℝ ↦ Real.log (Real.sin θ)) Real.pi := by
    intro θ
    dsimp only
    rw [Real.sin_add_pi, Real.log_neg_eq_log]
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), Real.log (Real.sin θ) = -Real.log 2 * Real.pi := by
    have h := hpi_per.intervalIntegral_add_eq 0 Real.pi
    rw [zero_add, ← two_mul] at h
    rw [← h, integral_log_sin_zero_pi]
  rw [hsecond]
  ring

end Helpers

namespace IsDiskGrowth

/-- Circle average upper bound for `log ‖f‖` on any circle `∂D(z₀, r)` internally tangent to the
unit circle (`r ∈ [3 / 4, 1)`, `closedBall z₀ r ⊆ closedBall 0 1`, and
`sphere z₀ r ∩ sphere 0 1` nonempty), for every `f ∈ 𝒮_1`. -/
theorem circleAverage_log_norm_le_of_tangent {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    {z₀ : ℂ} {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1)
    (hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1)
    (htan : (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) z₀ r ≤ Complex.tangentCircleAverageBound r := by
  by_cases hInt : CircleIntegrable (fun z ↦ Real.log ‖f z‖) z₀ r
  · rcases hr with ⟨hr34, hr1⟩
    have hr0 : 0 < r := by linarith
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hden_pos : 0 < r * (1 - r) := mul_pos hr0 h1r
    obtain ⟨α, hα⟩ := exists_phase_one_sub_norm_circleMap_ge ⟨hr0, hr1⟩ hsub htan
    have hcos_int : IntervalIntegrable (fun θ : ℝ ↦ Real.log |Real.cos (θ - α)|) volume
        0 (2 * Real.pi) := by
      have hlog : (fun θ : ℝ ↦ Real.log |Real.cos (θ - α)|) =
          fun θ : ℝ ↦ (Real.log ∘ Real.cos) (θ - α) := by
        ext θ
        simp [Real.log_abs]
      rw [hlog]
      simpa using (intervalIntegrable_log_cos (a := 0 - α) (b := 2 * Real.pi - α)).comp_sub_right α
    let g : ℝ → ℝ := fun θ ↦ Real.log (2 / (r * (1 - r))) - 2 * Real.log |Real.cos (θ - α)|
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      intervalIntegrable_const.sub (hcos_int.const_mul 2)
    have hae : ∀ᵐ θ ∂volume, Real.log ‖f (circleMap z₀ r θ)‖ ≤ g θ := by
      have hnull : volume {θ : ℝ | Real.cos (θ - α) = 0} = 0 := by
        have hsub_range :
            {θ : ℝ | Real.cos (θ - α) = 0} ⊆
              Set.range (fun k : ℤ ↦ α - Real.pi / 2 + (k : ℝ) * Real.pi) := by
          intro θ hθ
          have hsin0 : Real.sin (θ - α + Real.pi / 2) = 0 := by
            rw [Real.sin_add_pi_div_two]
            exact hθ
          rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
          exact ⟨k, by linarith⟩
        exact measure_mono_null hsub_range ((Set.countable_range _).measure_zero volume)
      have hae_all : ∀ᵐ θ ∂volume, Real.cos (θ - α) ≠ 0 := by
        rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
        simpa [Set.compl_ofPred] using hnull
      filter_upwards [hae_all] with θ hcos_ne
      have hcos_pos : 0 < (Real.cos (θ - α)) ^ 2 := sq_pos_of_ne_zero hcos_ne
      have hgap : 0 < 1 - ‖circleMap z₀ r θ‖ :=
        lt_of_lt_of_le (by positivity) (hα θ)
      have hz_mem : circleMap z₀ r θ ∈ Metric.ball 0 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hfnorm : ‖f (circleMap z₀ r θ)‖ ≤ 2 / (r * (1 - r) * (Real.cos (θ - α)) ^ 2) := by
        calc
          ‖f (circleMap z₀ r θ)‖ ≤ 1 / (1 - ‖circleMap z₀ r θ‖) := hf.norm_le hz_mem
          _ ≤ 1 / ((r * (1 - r) / 2) * (Real.cos (θ - α)) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (hα θ)
          _ = 2 / (r * (1 - r) * (Real.cos (θ - α)) ^ 2) := by
            field_simp [hden_pos.ne', hcos_pos.ne']
      have hlog_le :
          Real.log ‖f (circleMap z₀ r θ)‖ ≤
            Real.log (2 / (r * (1 - r) * (Real.cos (θ - α)) ^ 2)) := by
        by_cases hfz : f (circleMap z₀ r θ) = 0
        · rw [hfz, norm_zero, Real.log_zero]
          have hgt1 : 1 < 2 / (r * (1 - r) * (Real.cos (θ - α)) ^ 2) := by
            rw [one_lt_div (by positivity)]
            have hcos_le1 : (Real.cos (θ - α)) ^ 2 ≤ 1 := by
              nlinarith [Real.sin_sq_add_cos_sq (θ - α), sq_nonneg (Real.sin (θ - α))]
            nlinarith
          exact (Real.log_pos hgt1).le
        · exact Real.log_le_log (norm_pos_iff.mpr hfz) hfnorm
      have hlog_eq :
          Real.log (2 / (r * (1 - r) * (Real.cos (θ - α)) ^ 2)) = g θ := by
        dsimp [g]
        rw [← div_div, Real.log_div (by positivity) hcos_pos.ne',
          Real.log_pow, Nat.cast_ofNat, Real.log_abs]
      rwa [hlog_eq] at hlog_le
    have hint_le := intervalIntegral.integral_mono_ae (by positivity) hInt hg_int hae
    have hg_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        (2 * Real.pi) * Complex.tangentCircleAverageBound r := by
      dsimp [g]
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcos_int.const_mul 2),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      have hshift_cos :
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log |Real.cos (θ - α)| =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log |Real.cos θ| := by
        have h := periodic_log_abs_cos.intervalIntegral_add_eq 0 (-α)
        rw [zero_add, add_comm (-α) (2 * Real.pi)] at h
        have hsub_eq :
            (fun θ : ℝ ↦ Real.log |Real.cos (θ - α)|) =
              fun θ : ℝ ↦ Real.log |Real.cos (θ + -α)| := by
          ext θ
          rw [sub_eq_add_neg]
        rw [hsub_eq, intervalIntegral.integral_comp_add_right (fun x ↦ Real.log |Real.cos x|) (-α),
          zero_add, ← h]
      rw [hshift_cos, integral_log_abs_cos_zero_two_pi, Complex.tangentCircleAverageBound_def]
      have hlog_comb :
          Real.log (2 / (r * (1 - r))) + 2 * Real.log 2 = Real.log (8 / (r * (1 - r))) := by
        have h2log : 2 * Real.log 2 = Real.log 4 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, Real.log_pow, Nat.cast_ofNat]
        rw [h2log, ← Real.log_mul (by positivity) (by norm_num)]
        congr 1
        ring
      calc
        2 * Real.pi * Real.log (2 / (r * (1 - r))) - 2 * (-2 * Real.log 2 * Real.pi) =
            2 * Real.pi * (Real.log (2 / (r * (1 - r))) + 2 * Real.log 2) := by ring
        _ = 2 * Real.pi * Real.log (8 / (r * (1 - r))) := by rw [hlog_comb]
    rw [Real.circleAverage_def, smul_eq_mul]
    calc
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖f (circleMap z₀ r θ)‖ ≤
          (2 * Real.pi)⁻¹ * ((2 * Real.pi) * Complex.tangentCircleAverageBound r) := by
        gcongr
        exact hint_le.trans_eq hg_eval
      _ = Complex.tangentCircleAverageBound r := by
        field_simp [Real.pi_ne_zero]
  · rw [Real.circleAverage.integral_undef hInt]
    exact (Complex.tangentCircleAverageBound_pos hr).le

/-- Explicit angular integral form of `Complex.IsDiskGrowth.circleAverage_log_norm_le_of_tangent`:
`(2 * π)⁻¹ * ∫ θ in 0..2 * π, log ‖f (z₀ + r * exp (θ * I))‖ ≤ tangentCircleAverageBound r`. -/
theorem integral_log_norm_circle_le_of_tangent {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    {z₀ : ℂ} {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1)
    (hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1)
    (htan : (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      Complex.tangentCircleAverageBound r := by
  have h := hf.circleAverage_log_norm_le_of_tangent hr hsub htan
  rw [Real.circleAverage_def, smul_eq_mul] at h
  simpa [circleMap, mul_comm (r : ℂ)] using h

end IsDiskGrowth

section Witnesses

/-- Geometric setup for the canonical tangent subdisk `closedBall (1 / 4) (3 / 4) ⊆ closedBall 0 1`
tangent to the unit circle at `z = 1`. -/
private lemma closedBall_quarter_three_quarters_tangent :
    (3 / 4 : ℝ) ∈ Set.Ico (3 / 4 : ℝ) 1 ∧
      Metric.closedBall (1 / 4 : ℂ) (3 / 4) ⊆ Metric.closedBall 0 1 ∧
      (Metric.sphere (1 / 4 : ℂ) (3 / 4) ∩ Metric.sphere 0 1).Nonempty := by
  refine ⟨left_mem_Ico.mpr (by norm_num), fun z hz ↦ ?_, ⟨(1 : ℂ), ?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖z - 1 / 4‖ := by
      simpa using norm_add_le (1 / 4 : ℂ) (z - 1 / 4)
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
    linarith
  · rw [Metric.mem_sphere, dist_eq_norm]
    rw [show (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
  · rw [Metric.mem_sphere, dist_zero_right, norm_one]

/-- Non-vacuity witness for `Complex.IsDiskGrowth.circleAverage_log_norm_le_of_tangent`:
the constant function `z ↦ 1` in `𝒮_1` satisfies the tangent-circle average bound on the
internally tangent disk `closedBall (1 / 4) (3 / 4) ⊆ closedBall 0 1` (tangent at `1`). -/
theorem isDiskGrowth_one_tangentCircleAverage_witness :
    IsDiskGrowth 1 (fun _ : ℂ ↦ (1 : ℂ)) ∧
      (3 / 4 : ℝ) ∈ Set.Ico (3 / 4 : ℝ) 1 ∧
      Metric.closedBall (1 / 4 : ℂ) (3 / 4) ⊆ Metric.closedBall 0 1 ∧
      (Metric.sphere (1 / 4 : ℂ) (3 / 4) ∩ Metric.sphere 0 1).Nonempty ∧
      Real.circleAverage (fun z ↦ Real.log ‖(fun _ : ℂ ↦ (1 : ℂ)) z‖) (1 / 4 : ℂ) (3 / 4) ≤
        Complex.tangentCircleAverageBound (3 / 4) := by
  rcases closedBall_quarter_three_quarters_tangent with ⟨hr, hsub, htan⟩
  exact ⟨isDiskGrowth_one, hr, hsub, htan,
    isDiskGrowth_one.circleAverage_log_norm_le_of_tangent hr hsub htan⟩

/-- Boundary-singularity witness for `Complex.IsDiskGrowth.circleAverage_log_norm_le_of_tangent`:
`z ↦ (1 - z)⁻¹` in `𝒮_1` satisfies the tangent-circle average bound on the internally tangent
disk `closedBall (1 / 4) (3 / 4) ⊆ closedBall 0 1` whose tangency point `z = 1` is the pole of
`z ↦ (1 - z)⁻¹`. -/
theorem isDiskGrowth_inv_one_sub_tangentCircleAverage_witness :
    IsDiskGrowth 1 (fun z : ℂ ↦ (1 - z)⁻¹) ∧
      (3 / 4 : ℝ) ∈ Set.Ico (3 / 4 : ℝ) 1 ∧
      Metric.closedBall (1 / 4 : ℂ) (3 / 4) ⊆ Metric.closedBall 0 1 ∧
      (Metric.sphere (1 / 4 : ℂ) (3 / 4) ∩ Metric.sphere 0 1).Nonempty ∧
      Real.circleAverage (fun z ↦ Real.log ‖(fun z : ℂ ↦ (1 - z)⁻¹) z‖) (1 / 4 : ℂ) (3 / 4) ≤
        Complex.tangentCircleAverageBound (3 / 4) := by
  rcases closedBall_quarter_three_quarters_tangent with ⟨hr, hsub, htan⟩
  exact ⟨isDiskGrowth_inv_one_sub, hr, hsub, htan,
    isDiskGrowth_inv_one_sub.circleAverage_log_norm_le_of_tangent hr hsub htan⟩

end Witnesses

end Complex
