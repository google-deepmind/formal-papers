module

public import PaperLib.Analysis.SpecialFunctions.CosineFilter

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Range, Tail Decay, and Main-Peak Monotonicity of the Cosine Time-Averaging Filter

This module establishes the sharp global range `[-1 / 2, 1]` of the continuous cosine
time-averaging filter `Real.cosineFilter ω T (1 / 2)` over any positive integer number of carrier
periods (`ω * T = 2 * π * N`, `0 < N`), together with strict attainment characterizations,
inverse-distance tail decay, uniform convergence to the unnormalized sinc profile near the carrier
frequency, and strict monotonicity on the upper main-peak flank.

## Main declarations

* `Real.sin_lt_mul_one_sub_sq_div_pi_sq`, `Real.sin_le_mul_one_sub_sq_div_pi_sq`: cubic sine
  envelope `sin x ≤ x * (1 - x ^ 2 / π ^ 2)` on `[0, π]`, strict on `(0, π)`.
* `Real.cosineFilter_half_scale`, `Real.cosineFilter_half_zero`,
  `Real.cosineFilter_half_eq_rational_mul_sin`: period-scaling reduction, zero-frequency value
  `-(1 / 2)`, and closed-form rational-sine identity away from `0` and `±ω`.
* `Real.abs_cosineFilter_half_le_of_gt`, `Real.abs_cosineFilter_half_lt_half_of_ge`: explicit
  tail decay `3 / (4 * π * N * (x - 1))` for `1 < x` and uniform `< 1 / 2` bound for
  `1 + 1 / (2 * N) ≤ x`.
* `Real.cosineFilter_half_mem_Icc`, `Real.cosineFilter_half_le_one`,
  `Real.neg_half_le_cosineFilter_half`, `Real.cosineFilter_half_lt_one_of_abs_ne`,
  `Real.neg_half_lt_cosineFilter_half_of_ne_zero`, `Real.range_cosineFilter_half`: sharp global
  range `Set.Icc (-(1 / 2)) 1` and strict interior inequalities away from the unique extremal
  frequencies `μ = 0` and `|μ| = |ω|`.
* `Real.abs_cosineFilter_half_shifted_sub_sinc_le`,
  `Real.strictAntiOn_cosineFilter_half_mainPeak`, `Real.cosineFilter_half_mainPeak_end_lt`:
  `O(N⁻²)` sinc approximation around `x = 1`, strict monotonicity on `[1, 1 + 1 / (4 * N)]`,
  and upper endpoint bound `< 7 / 10`.
* `Real.cosineFilter_alpha_one_zero_lt_neg_half`, `Real.cosineFilter_alpha_neg_two_zero_gt_one`,
  `Real.cosineFilter_noninteger_period_gt_one`: sharpness witnesses showing that perturbing
  either `α = 1 / 2` or the integer-period condition leaves `[-1 / 2, 1]`.

All results are proved under standard Lean axioms.

## References

* Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, Ngan Le, Donald W. Schwendeman,
  *EigenWave: An Optimal O(N) Method for Computing Eigenvalues and Eigenvectors by
  Time-Filtering the Wave Equation*, arXiv:2507.18282 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Real

/-! ### Private elementary trigonometric and algebraic helpers -/

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (-t + t ^ 3 / 6 + sin t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24)
        (0 - (2 * t ^ 1) / 2 + (4 * t ^ 3) / 24) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
    convert h1.sub (hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      linarith [sin_gt_sub_cube ht]
  have h0 : f 0 ≤ f x := hmono self_mem_Ici hx hx
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), cos_zero] at h0
  linarith

private lemma sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - (3 * t ^ 2) / 6 + (5 * t ^ 4) / 120) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
    convert h1.sub (hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      linarith [cos_le_one_sub_sq_div_two_add_pow_four_div_24 ht.le]
  have h0 : g 0 ≤ g x := hmono self_mem_Ici hx hx
  simp only [g, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0), sin_zero] at h0
  linarith

private lemma sin_two_pi_nat_sub (N : ℕ) (y : ℝ) :
    sin (2 * π * (N : ℝ) - y) = -sin y := by
  have h := sin_add_int_mul_two_pi (-y) (N : ℤ)
  rw [show -y + ((N : ℤ) : ℝ) * (2 * π) = 2 * π * (N : ℝ) - y by push_cast; ring,
    sin_neg] at h
  exact h

private lemma sin_two_pi_nat_add (N : ℕ) (y : ℝ) :
    sin (2 * π * (N : ℝ) + y) = sin y := by
  have h := sin_add_int_mul_two_pi y (N : ℤ)
  rw [show y + ((N : ℤ) : ℝ) * (2 * π) = 2 * π * (N : ℝ) + y by push_cast; ring] at h
  exact h

private lemma sinc_two_pi_mul_nat_eq_zero {N : ℕ} (hN : 0 < N) :
    sinc (2 * π * (N : ℝ)) = 0 := by
  have hne : 2 * π * (N : ℝ) ≠ 0 := by positivity
  rw [sinc_of_ne_zero hne]
  have hsin : sin (2 * π * (N : ℝ)) = 0 := by
    simpa using sin_two_pi_nat_add N 0
  rw [hsin, zero_div]

private lemma mul_ne_zero_of_mul_eq_two_pi_nat {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) : ω ≠ 0 ∧ T ≠ 0 := by
  have hpos : 0 < ω * T := by rw [hωT]; positivity
  exact mul_ne_zero_iff.mp hpos.ne'

/-! ### Cubic sine envelope on `[0, π]` -/

/-- Strict cubic upper envelope `sin x < x * (1 - x ^ 2 / π ^ 2)` on `(0, π)`. -/
theorem sin_lt_mul_one_sub_sq_div_pi_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) π) :
    sin x < x * (1 - x ^ 2 / π ^ 2) := by
  have hpi3 : (3 : ℝ) < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  have hpi_pos : 0 < π := pi_pos
  by_cases h1 : x ≤ π / 2
  · have hsin : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_sub_cube_add_pow_five hx.1.le
    have hcoeff : 1 / π ^ 2 + x ^ 2 / 120 < 1 / 6 := by
      have hx2 : x ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hx.1]
      have hinv : 1 / π ^ 2 < 1 / 9 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hpi_pos) (by norm_num)]
        nlinarith
      have hterm : x ^ 2 / 120 < 16 / 480 := by nlinarith
      linarith
    have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
    have hstrict : x ^ 3 * (1 / π ^ 2 + x ^ 2 / 120) < x ^ 3 * (1 / 6) :=
      mul_lt_mul_of_pos_left hcoeff hx3
    have hlin : x - x ^ 3 / 6 + x ^ 5 / 120 < x * (1 - x ^ 2 / π ^ 2) := by
      have heq : x * (1 - x ^ 2 / π ^ 2) - (x - x ^ 3 / 6 + x ^ 5 / 120) =
          x ^ 3 * (1 / 6) - x ^ 3 * (1 / π ^ 2 + x ^ 2 / 120) := by ring
      linarith
    exact lt_of_le_of_lt hsin hlin
  · push Not at h1
    by_cases h2 : x ≤ 2 * π / 3
    · set t : ℝ := x / π
      have ht1 : 1 / 2 < t := by rw [lt_div_iff₀ hpi_pos]; linarith
      have ht2 : t ≤ 2 / 3 := by rw [div_le_iff₀ hpi_pos]; linarith
      have hpoly : 10 / 27 ≤ t * (1 - t ^ 2) := by
        have hfac : t * (1 - t ^ 2) - 10 / 27 =
            (2 / 3 - t) * (t ^ 2 + 2 / 3 * t - 5 / 9) := by ring
        have hpos1 : 0 ≤ 2 / 3 - t := by linarith
        have hpos2 : 0 ≤ t ^ 2 + 2 / 3 * t - 5 / 9 := by nlinarith
        nlinarith
      have hval : x * (1 - x ^ 2 / π ^ 2) = π * (t * (1 - t ^ 2)) := by
        simp only [t]
        field_simp
      have hgt1 : 1 < x * (1 - x ^ 2 / π ^ 2) := by rw [hval]; nlinarith
      exact lt_of_le_of_lt (sin_le_one x) hgt1
    · push Not at h2
      have hrem : 0 < π - x := by linarith [hx.2]
      have hsin : sin x ≤ π - x := by
        rw [← sin_pi_sub]
        exact sin_le hrem.le
      have hmul : π ^ 2 < x * (π + x) := by nlinarith
      have hratio : 1 < x * (π + x) / π ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hpi_pos)]
        linarith
      have hval : x * (1 - x ^ 2 / π ^ 2) = (π - x) * (x * (π + x) / π ^ 2) := by
        field_simp
        ring
      have hgt : π - x < x * (1 - x ^ 2 / π ^ 2) := by rw [hval]; nlinarith
      exact lt_of_le_of_lt hsin hgt

/-- Non-strict cubic upper envelope `sin x ≤ x * (1 - x ^ 2 / π ^ 2)` on `[0, π]`. -/
theorem sin_le_mul_one_sub_sq_div_pi_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) π) :
    sin x ≤ x * (1 - x ^ 2 / π ^ 2) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hxpi
    · simp
    · exact (sin_lt_mul_one_sub_sq_div_pi_sq ⟨hx0, hxpi⟩).le

/-! ### Scaling reduction, zero value, and rational-sine representation -/

/-- Period-scaling invariance of the `α = 1 / 2` cosine filter over `N` full carrier periods:
evaluating `cosineFilter ω T (1 / 2)` at `μ` reduces to unit carrier frequency and window
`2 * π * N` evaluated at `μ / ω`. -/
theorem cosineFilter_half_scale {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) (μ : ℝ) :
    cosineFilter ω T (1 / 2) μ = cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (μ / ω) := by
  obtain ⟨hω, hT⟩ := mul_ne_zero_of_mul_eq_two_pi_nat hN hωT
  have h2piN : 2 * π * (N : ℝ) ≠ 0 := by positivity
  rw [cosineFilter_eq_sinc ω hT (1 / 2) μ, cosineFilter_eq_sinc 1 h2piN (1 / 2) (μ / ω)]
  have h1 : (ω - μ) * T = (1 - μ / ω) * (2 * π * (N : ℝ)) := by rw [← hωT]; field_simp
  have h2 : (ω + μ) * T = (1 + μ / ω) * (2 * π * (N : ℝ)) := by rw [← hωT]; field_simp
  have h3 : μ * T = μ / ω * (2 * π * (N : ℝ)) := by rw [← hωT]; field_simp
  rw [h1, h2, h3]

/-- At zero frequency `μ = 0`, the `α = 1 / 2` cosine filter over any positive integer number of
carrier periods evaluates to `-(1 / 2)`. -/
theorem cosineFilter_half_zero {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) :
    cosineFilter ω T (1 / 2) 0 = -(1 / 2) := by
  obtain ⟨_, hT⟩ := mul_ne_zero_of_mul_eq_two_pi_nat hN hωT
  rw [cosineFilter_zero_right ω hT (1 / 2), hωT, sinc_two_pi_mul_nat_eq_zero hN]
  ring

/-- Closed-form rational-sine identity for `cosineFilter ω T (1 / 2) μ` over an integer number of
carrier periods (`ω * T = 2 * π * N`), valid for all `μ ∉ {0, ω, -ω}`. -/
theorem cosineFilter_half_eq_rational_mul_sin {ω T : ℝ} {N : ℕ} (hT : T ≠ 0)
    (hωT : ω * T = 2 * π * (N : ℝ)) {μ : ℝ} (hμ0 : μ ≠ 0) (hμω : μ ≠ ω) (hμnω : μ ≠ -ω) :
    cosineFilter ω T (1 / 2) μ =
      ((ω ^ 2 + 3 * μ ^ 2) / (2 * μ * (μ ^ 2 - ω ^ 2))) * (sin (μ * T) / T) := by
  rw [cosineFilter_eq_sinc ω hT (1 / 2) μ]
  have hsub_ne : (ω - μ) * T ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hμω.symm) hT
  have hadd_ne : (ω + μ) * T ≠ 0 := mul_ne_zero (fun h ↦ hμnω (by linarith)) hT
  have hmul_ne : μ * T ≠ 0 := mul_ne_zero hμ0 hT
  rw [sinc_of_ne_zero hsub_ne, sinc_of_ne_zero hadd_ne, sinc_of_ne_zero hmul_ne]
  have hsin_sub : sin ((ω - μ) * T) = -sin (μ * T) := by
    rw [show (ω - μ) * T = 2 * π * (N : ℝ) - μ * T by linarith [hωT]]
    exact sin_two_pi_nat_sub N (μ * T)
  have hsin_add : sin ((ω + μ) * T) = sin (μ * T) := by
    rw [show (ω + μ) * T = 2 * π * (N : ℝ) + μ * T by linarith [hωT]]
    exact sin_two_pi_nat_add N (μ * T)
  rw [hsin_sub, hsin_add]
  have hsub' : ω - μ ≠ 0 := sub_ne_zero.mpr hμω.symm
  have hadd' : ω + μ ≠ 0 := fun h ↦ hμnω (by linarith)
  have hsq : μ ^ 2 - ω ^ 2 ≠ 0 := by
    rw [show μ ^ 2 - ω ^ 2 = (μ - ω) * (μ + ω) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hμω) (fun h ↦ hμnω (by linarith))
  field_simp
  ring

private lemma cosineFilter_half_norm_eq {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≠ 1) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x =
      (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) * sin (2 * π * (N : ℝ) * x) := by
  have hT : 2 * π * (N : ℝ) ≠ 0 := by positivity
  rw [cosineFilter_half_eq_rational_mul_sin hT (one_mul _) hx0.ne' hx1 (by linarith)]
  have hsq : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (by linarith)
  rw [show x * (2 * π * (N : ℝ)) = 2 * π * (N : ℝ) * x by ring]
  field_simp
  ring

/-! ### Tail decay for the normalized filter (`x > 1`) -/

/-- Inverse-distance tail bound for the normalized `α = 1 / 2` cosine filter on `(1, ∞)`. -/
theorem abs_cosineFilter_half_le_of_gt {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 1 < x) :
    |cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x| ≤
      3 / (4 * π * (N : ℝ) * (x - 1)) := by
  have hx0 : 0 < x := by linarith
  rw [cosineFilter_half_norm_eq hN hx0 hx.ne', abs_mul, abs_div]
  have hnum_pos : 0 < 1 + 3 * x ^ 2 := by positivity
  have hden_pos : 0 < 4 * π * (N : ℝ) * x * (x ^ 2 - 1) :=
    mul_pos (by positivity) (by nlinarith)
  rw [abs_of_pos hnum_pos, abs_of_pos hden_pos]
  have hstep1 :
      (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) * |sin (2 * π * (N : ℝ) * x)| ≤
      (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) := by
    simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
  have hstep2 :
      (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) ≤
      3 / (4 * π * (N : ℝ) * (x - 1)) := by
    have h4 : 0 < 4 * π * (N : ℝ) * (x - 1) := mul_pos (by positivity) (by linarith)
    rw [div_le_div_iff₀ hden_pos h4]
    have hpoly : 1 + 3 * x ^ 2 ≤ 3 * (x * (x + 1)) := by nlinarith
    have heq : 3 * (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) =
        (3 * (x * (x + 1))) * (4 * π * (N : ℝ) * (x - 1)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpoly h4.le
  exact hstep1.trans hstep2

/-- Uniform sidelobe bound `|cosineFilter 1 (2 * π * N) (1 / 2) x| < 1 / 2` for all
`x ≥ 1 + 1 / (2 * N)`. -/
theorem abs_cosineFilter_half_lt_half_of_ge {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : 1 + 1 / (2 * (N : ℝ)) ≤ x) :
    |cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x| < 1 / 2 := by
  have hx1 : 1 < x := by
    have : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  have htail := abs_cosineFilter_half_le_of_gt hN hx1
  have hxm1 : 1 / (2 * (N : ℝ)) ≤ x - 1 := by linarith
  have h4pos : 0 < 4 * π * (N : ℝ) * (x - 1) := mul_pos (by positivity) (by linarith)
  have hstep : 3 / (4 * π * (N : ℝ) * (x - 1)) ≤ 3 / (2 * π) := by
    rw [div_le_div_iff₀ h4pos (by positivity)]
    have hmul : 1 ≤ 2 * (N : ℝ) * (x - 1) := by
      have := mul_le_mul_of_nonneg_left hxm1 (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    have heq : 3 * (4 * π * (N : ℝ) * (x - 1)) = 3 * (2 * π) * (2 * (N : ℝ) * (x - 1)) := by ring
    rw [heq]
    nlinarith [pi_pos]
  have hlt : 3 / (2 * π) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_gt_three]
  exact lt_of_le_of_lt (htail.trans hstep) hlt

/-! ### Sharp global range `[-1 / 2, 1]` -/

private lemma sin_two_pi_nat_mul_bounds {N : ℕ} (hN : 0 < N) {u : ℝ}
    (hu0 : 0 < u) (hu : u < 1 / (2 * (N : ℝ))) :
    0 < sin (2 * π * (N : ℝ) * u) ∧
      sin (2 * π * (N : ℝ) * u) < 2 * π * (N : ℝ) * u * (1 - 4 * u ^ 2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < 2 * π * (N : ℝ) * u := by positivity
  have hz_lt : 2 * π * (N : ℝ) * u < π := by
    have hNu : 2 * (N : ℝ) * u < 1 := by
      have := mul_lt_mul_of_pos_left hu (show (0 : ℝ) < 2 * (N : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith [pi_pos]
  refine ⟨sin_pos_of_pos_of_lt_pi hz_pos hz_lt, ?_⟩
  have h := sin_lt_mul_one_sub_sq_div_pi_sq ⟨hz_pos, hz_lt⟩
  have heq : (2 * π * (N : ℝ) * u) ^ 2 / π ^ 2 = 4 * (N : ℝ) ^ 2 * u ^ 2 := by
    field_simp; ring
  rw [heq] at h
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hle : 1 - 4 * (N : ℝ) ^ 2 * u ^ 2 ≤ 1 - 4 * u ^ 2 := by nlinarith
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hle hz_pos.le)

private lemma cosineFilter_half_norm_Ioo_near_zero {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hA : x < 1 / (2 * (N : ℝ))) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x ∈ Ioo (-(1 / 2) : ℝ) 1 := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_two_pi_nat_mul_bounds hN hx0 hA
  have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hden_pos : 0 < 4 * π * (N : ℝ) * x * (1 - x ^ 2) := mul_pos (by positivity) h1mx_pos
  have hneg : cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x =
      -((1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        sin (2 * π * (N : ℝ) * x)) := by
    rw [cosineFilter_half_norm_eq hN hx0 hx1.ne]
    have h1mx : 1 - x ^ 2 ≠ 0 := h1mx_pos.ne'
    have hxm1 : x ^ 2 - 1 ≠ 0 := by linarith
    field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [hneg]
    have h1 := mul_lt_mul_of_pos_left hsin_lt
      (show 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) by positivity)
    have h2 : (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        (2 * π * (N : ℝ) * x * (1 - 4 * x ^ 2)) =
        (1 + 3 * x ^ 2) * (1 - 4 * x ^ 2) / (2 * (1 - x ^ 2)) := by
      have h1mx : 1 - x ^ 2 ≠ 0 := h1mx_pos.ne'
      field_simp; ring
    have h3 : (1 + 3 * x ^ 2) * (1 - 4 * x ^ 2) / (2 * (1 - x ^ 2)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have hx4 : 0 < x ^ 4 := pow_pos hx0 4
      nlinarith
    linarith
  · have hpos : 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        sin (2 * π * (N : ℝ) * x) := by positivity
    linarith

private lemma cosineFilter_half_norm_Ioo_mid {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hA : 1 / (2 * (N : ℝ)) ≤ x)
    (hB : x ≤ 1 - 1 / (2 * (N : ℝ))) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x ∈ Ioo (-(1 / 2) : ℝ) 1 := by
  have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hden_pos : 0 < 4 * π * (N : ℝ) * x * (1 - x ^ 2) := mul_pos (by positivity) h1mx_pos
  have habs : |cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x| < 1 / 2 := by
    rw [cosineFilter_half_norm_eq hN hx0 hx1.ne, abs_mul]
    have habs_coeff :
        |(1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1))| =
        (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) := by
      rw [show (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) =
          -((1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2))) by
        have h1mx : 1 - x ^ 2 ≠ 0 := h1mx_pos.ne'
        have hxm1 : x ^ 2 - 1 ≠ 0 := by linarith
        field_simp; ring, abs_neg, abs_of_pos (by positivity)]
    rw [habs_coeff]
    have hstep1 :
        (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
          |sin (2 * π * (N : ℝ) * x)| ≤
        (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) := by
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
    have hstep2 : (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have h6 : 1 + 3 * x ^ 2 < 6 * (N : ℝ) * x * (1 - x ^ 2) := by
        by_cases hx_half : x ≤ 1 / 2
        · have hNx : 1 ≤ 2 * (N : ℝ) * x := by
            have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
            rwa [mul_one_div_cancel (by positivity)] at this
          have h1mx : 1 / 2 ≤ 1 - x := by linarith
          have hprod : 3 / 2 ≤ 3 * (2 * (N : ℝ) * x) * (1 - x) := by nlinarith
          have h1 : 3 / 2 * (1 + x) ≤ 6 * (N : ℝ) * x * (1 - x ^ 2) := by
            rw [show 6 * (N : ℝ) * x * (1 - x ^ 2) =
                (3 * (2 * (N : ℝ) * x) * (1 - x)) * (1 + x) by ring]
            exact mul_le_mul_of_nonneg_right hprod (by linarith)
          nlinarith
        · push Not at hx_half
          have hN1x : 1 ≤ 2 * (N : ℝ) * (1 - x) := by
            have := mul_le_mul_of_nonneg_left (show 1 / (2 * (N : ℝ)) ≤ 1 - x by linarith)
              (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
            rwa [mul_one_div_cancel (by positivity)] at this
          have h1 : 3 * x * (1 + x) ≤ 6 * (N : ℝ) * x * (1 - x ^ 2) := by
            rw [show 6 * (N : ℝ) * x * (1 - x ^ 2) =
                (3 * x * (1 + x)) * (2 * (N : ℝ) * (1 - x)) by ring]
            have hpos : 0 ≤ 3 * x * (1 + x) := by positivity
            nlinarith
          nlinarith
      have hprod_pos : 0 < (N : ℝ) * x * (1 - x ^ 2) := mul_pos (by positivity) h1mx_pos
      have hpi : 6 * (N : ℝ) * x * (1 - x ^ 2) < 2 * π * (N : ℝ) * x * (1 - x ^ 2) := by
        rw [show 6 * (N : ℝ) * x * (1 - x ^ 2) = 6 * ((N : ℝ) * x * (1 - x ^ 2)) by ring,
          show 2 * π * (N : ℝ) * x * (1 - x ^ 2) = (2 * π) * ((N : ℝ) * x * (1 - x ^ 2)) by ring]
        exact mul_lt_mul_of_pos_right (by linarith [pi_gt_three]) hprod_pos
      linarith
    exact lt_of_le_of_lt hstep1 hstep2
  rw [abs_lt] at habs
  exact ⟨habs.1, by linarith [habs.2]⟩

private lemma cosineFilter_half_norm_Ioo_near_one_left {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hB : 1 - 1 / (2 * (N : ℝ)) < x) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x ∈ Ioo (-(1 / 2) : ℝ) 1 := by
  set u : ℝ := 1 - x
  have hu_pos : 0 < u := by linarith
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_two_pi_nat_mul_bounds hN hu_pos (by linarith)
  have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hden_pos : 0 < 4 * π * (N : ℝ) * x * (1 - x ^ 2) := mul_pos (by positivity) h1mx_pos
  have hpos_form : cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x =
      (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        sin (2 * π * (N : ℝ) * u) := by
    have hsin_eq : sin (2 * π * (N : ℝ) * x) = -sin (2 * π * (N : ℝ) * u) := by
      rw [show 2 * π * (N : ℝ) * x = 2 * π * (N : ℝ) - 2 * π * (N : ℝ) * u by
        simp only [u]; ring]
      exact sin_two_pi_nat_sub N (2 * π * (N : ℝ) * u)
    rw [cosineFilter_half_norm_eq hN hx0 hx1.ne, hsin_eq]
    have h1mx : 1 - x ^ 2 ≠ 0 := h1mx_pos.ne'
    have hxm1 : x ^ 2 - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hpos_form]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        sin (2 * π * (N : ℝ) * u) := by positivity
    linarith
  · have h1 := mul_lt_mul_of_pos_left hsin_lt
      (show 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) by positivity)
    have h2 : (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (1 - x ^ 2)) *
        (2 * π * (N : ℝ) * u * (1 - 4 * u ^ 2)) =
        (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) / (2 * x * (1 + x)) := by
      rw [show 1 - x ^ 2 = u * (1 + x) by simp only [u]; ring]
      have h1px : 1 + x ≠ 0 := by linarith
      field_simp; ring
    have h3 : (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) / (2 * x * (1 + x)) < 1 := by
      rw [div_lt_one (by positivity)]
      have h5 : 2 * x * (1 + x) - (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) =
          3 * u ^ 2 * (4 * (u - 1) ^ 2 + 1) := by simp only [u]; ring
      have h6 : 0 < 3 * u ^ 2 * (4 * (u - 1) ^ 2 + 1) := by positivity
      linarith
    linarith

private lemma cosineFilter_half_norm_Ioo_near_one_right {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx1 : 1 < x) (hC : x < 1 + 1 / (2 * (N : ℝ))) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x ∈ Ioo (-(1 / 2) : ℝ) 1 := by
  have hx0 : 0 < x := by linarith
  set u : ℝ := x - 1
  have hu_pos : 0 < u := by linarith
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_two_pi_nat_mul_bounds hN hu_pos (by linarith)
  have hxm1_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < 4 * π * (N : ℝ) * x * (x ^ 2 - 1) := mul_pos (by positivity) hxm1_pos
  have hsin_eq : sin (2 * π * (N : ℝ) * x) = sin (2 * π * (N : ℝ) * u) := by
    rw [show 2 * π * (N : ℝ) * x = 2 * π * (N : ℝ) + 2 * π * (N : ℝ) * u by
      simp only [u]; ring]
    exact sin_two_pi_nat_add N (2 * π * (N : ℝ) * u)
  rw [cosineFilter_half_norm_eq hN hx0 hx1.ne', hsin_eq]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) *
        sin (2 * π * (N : ℝ) * u) := by positivity
    linarith
  · have h1 := mul_lt_mul_of_pos_left hsin_lt
      (show 0 < (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) by positivity)
    have h2 : (1 + 3 * x ^ 2) / (4 * π * (N : ℝ) * x * (x ^ 2 - 1)) *
        (2 * π * (N : ℝ) * u * (1 - 4 * u ^ 2)) =
        (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) / (2 * x * (x + 1)) := by
      rw [show x ^ 2 - 1 = u * (x + 1) by simp only [u]; ring]
      have hxp1 : x + 1 ≠ 0 := by linarith
      field_simp; ring
    have h3 : (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) / (2 * x * (x + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      have h5 : 2 * x * (x + 1) - (1 + 3 * x ^ 2) * (1 - 4 * u ^ 2) =
          15 * u ^ 2 + 24 * u ^ 3 + 12 * u ^ 4 := by simp only [u]; ring
      have h6 : 0 < 15 * u ^ 2 + 24 * u ^ 3 + 12 * u ^ 4 := by positivity
      linarith
    linarith

private lemma cosineFilter_half_norm_mem_Ioo_of_pos_ne_one {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) x ∈ Ioo (-(1 / 2) : ℝ) 1 := by
  by_cases hlt1 : x < 1
  · by_cases hA : x < 1 / (2 * (N : ℝ))
    · exact cosineFilter_half_norm_Ioo_near_zero hN hx0 hlt1 hA
    · push Not at hA
      by_cases hB : x ≤ 1 - 1 / (2 * (N : ℝ))
      · exact cosineFilter_half_norm_Ioo_mid hN hx0 hlt1 hA hB
      · push Not at hB
        exact cosineFilter_half_norm_Ioo_near_one_left hN hx0 hlt1 hB
  · have hgt1 : 1 < x := lt_of_le_of_ne (not_lt.mp hlt1) hx1.symm
    by_cases hC : x < 1 + 1 / (2 * (N : ℝ))
    · exact cosineFilter_half_norm_Ioo_near_one_right hN hgt1 hC
    · push Not at hC
      have habs := abs_cosineFilter_half_lt_half_of_ge hN hC
      rw [abs_lt] at habs
      exact ⟨habs.1, by linarith [habs.2]⟩

private lemma cosineFilter_abs_right (ω T α μ : ℝ) :
    cosineFilter ω T α |μ| = cosineFilter ω T α μ := by
  rcases le_total 0 μ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, cosineFilter_neg]

/-- Global range inclusion: for any positive integer number of carrier periods
(`ω * T = 2 * π * N`, `0 < N`), the `α = 1 / 2` cosine filter takes values in `[-1 / 2, 1]`. -/
theorem cosineFilter_half_mem_Icc {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) (μ : ℝ) :
    cosineFilter ω T (1 / 2) μ ∈ Icc (-(1 / 2) : ℝ) 1 := by
  rw [cosineFilter_half_scale hN hωT μ, ← cosineFilter_abs_right]
  rcases eq_or_lt_of_le (abs_nonneg (μ / ω)) with hx0 | hxpos
  · rw [← hx0, cosineFilter_half_zero hN (one_mul _)]
    exact ⟨le_rfl, by norm_num⟩
  · by_cases hx1 : |μ / ω| = 1
    · rw [hx1, cosineFilter_self_of_mul_eq_two_pi_mul_nat hN (by positivity) (one_mul _)]
      exact ⟨by norm_num, le_rfl⟩
    · have hmem := cosineFilter_half_norm_mem_Ioo_of_pos_ne_one hN hxpos hx1
      exact ⟨hmem.1.le, hmem.2.le⟩

/-- Sharp upper bound `cosineFilter ω T (1 / 2) μ ≤ 1` over any positive integer number of carrier
periods. -/
theorem cosineFilter_half_le_one {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) (μ : ℝ) :
    cosineFilter ω T (1 / 2) μ ≤ 1 :=
  (cosineFilter_half_mem_Icc hN hωT μ).2

/-- Sharp lower bound `-(1 / 2) ≤ cosineFilter ω T (1 / 2) μ` over any positive integer number of
carrier periods. -/
theorem neg_half_le_cosineFilter_half {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) (μ : ℝ) :
    -(1 / 2) ≤ cosineFilter ω T (1 / 2) μ :=
  (cosineFilter_half_mem_Icc hN hωT μ).1

/-- Strict upper bound `cosineFilter ω T (1 / 2) μ < 1` away from the carrier frequencies
`|μ| = |ω|`. -/
theorem cosineFilter_half_lt_one_of_abs_ne {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) {μ : ℝ} (hμ : |μ| ≠ |ω|) :
    cosineFilter ω T (1 / 2) μ < 1 := by
  obtain ⟨hω, _⟩ := mul_ne_zero_of_mul_eq_two_pi_nat hN hωT
  rw [cosineFilter_half_scale hN hωT μ, ← cosineFilter_abs_right]
  rcases eq_or_lt_of_le (abs_nonneg (μ / ω)) with hx0 | hxpos
  · rw [← hx0, cosineFilter_half_zero hN (one_mul _)]
    norm_num
  · have hx1 : |μ / ω| ≠ 1 := by
      rw [abs_div]
      exact mt (div_eq_one_iff_eq (abs_ne_zero.mpr hω)).mp hμ
    exact (cosineFilter_half_norm_mem_Ioo_of_pos_ne_one hN hxpos hx1).2

/-- Strict lower bound `-(1 / 2) < cosineFilter ω T (1 / 2) μ` for every nonzero frequency
`μ ≠ 0`. -/
theorem neg_half_lt_cosineFilter_half_of_ne_zero {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) {μ : ℝ} (hμ : μ ≠ 0) :
    -(1 / 2) < cosineFilter ω T (1 / 2) μ := by
  obtain ⟨hω, _⟩ := mul_ne_zero_of_mul_eq_two_pi_nat hN hωT
  rw [cosineFilter_half_scale hN hωT μ, ← cosineFilter_abs_right]
  have hxpos : 0 < |μ / ω| := abs_pos.mpr (div_ne_zero hμ hω)
  by_cases hx1 : |μ / ω| = 1
  · rw [hx1, cosineFilter_self_of_mul_eq_two_pi_mul_nat hN (by positivity) (one_mul _)]
    norm_num
  · exact (cosineFilter_half_norm_mem_Ioo_of_pos_ne_one hN hxpos hx1).1

/-- Exact range identity: for any positive integer number of carrier periods
(`ω * T = 2 * π * N`, `0 < N`), the image of `cosineFilter ω T (1 / 2)` is precisely
`[-1 / 2, 1]`. -/
theorem range_cosineFilter_half {ω T : ℝ} {N : ℕ} (hN : 0 < N)
    (hωT : ω * T = 2 * π * (N : ℝ)) :
    range (cosineFilter ω T (1 / 2)) = Icc (-(1 / 2) : ℝ) 1 := by
  obtain ⟨_, hT⟩ := mul_ne_zero_of_mul_eq_two_pi_nat hN hωT
  apply Subset.antisymm
  · rintro y ⟨μ, rfl⟩
    exact cosineFilter_half_mem_Icc hN hωT μ
  · intro y hy
    have h0 : cosineFilter ω T (1 / 2) 0 = -(1 / 2) := cosineFilter_half_zero hN hωT
    have hω_val : cosineFilter ω T (1 / 2) |ω| = 1 := by
      rw [cosineFilter_abs_right]
      exact cosineFilter_self_of_mul_eq_two_pi_mul_nat hN hT hωT (1 / 2)
    have hivt := intermediate_value_Icc (abs_nonneg ω)
      (continuous_cosineFilter ω T (1 / 2)).continuousOn
    rw [h0, hω_val] at hivt
    obtain ⟨μ, _, hμ⟩ := hivt hy
    exact ⟨μ, hμ⟩

/-! ### Period-scaling sinc approximation and main-peak monotonicity -/

private lemma cosineFilter_half_shifted_eq {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : 0 ≤ z) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (1 + z / (2 * π * (N : ℝ))) =
      sinc z + z * sin z / ((4 * π * (N : ℝ) + z) * (4 * π * (N : ℝ) + 2 * z)) := by
  have hT : 2 * π * (N : ℝ) ≠ 0 := by positivity
  rw [cosineFilter_eq_sinc 1 hT (1 / 2) (1 + z / (2 * π * (N : ℝ)))]
  have h1 : (1 - (1 + z / (2 * π * (N : ℝ)))) * (2 * π * (N : ℝ)) = -z := by
    field_simp; ring
  have h2 : (1 + (1 + z / (2 * π * (N : ℝ)))) * (2 * π * (N : ℝ)) =
      4 * π * (N : ℝ) + z := by
    field_simp; ring
  have h3 : (1 + z / (2 * π * (N : ℝ))) * (2 * π * (N : ℝ)) =
      2 * π * (N : ℝ) + z := by
    field_simp
  rw [h1, h2, h3, sinc_neg]
  have hd1 : 4 * π * (N : ℝ) + z ≠ 0 := by positivity
  have hd2 : 2 * π * (N : ℝ) + z ≠ 0 := by positivity
  rw [sinc_of_ne_zero hd1, sinc_of_ne_zero hd2]
  have hsin1 : sin (4 * π * (N : ℝ) + z) = sin z := by
    rw [show 4 * π * (N : ℝ) + z = 2 * π * ((2 * N : ℕ) : ℝ) + z by push_cast; ring]
    exact sin_two_pi_nat_add (2 * N) z
  have hsin2 : sin (2 * π * (N : ℝ) + z) = sin z := sin_two_pi_nat_add N z
  rw [hsin1, hsin2]
  have hd3 : 4 * π * (N : ℝ) + 2 * z ≠ 0 := by positivity
  field_simp
  ring

/-- Period-scaling sinc approximation near the carrier frequency: for every `N ≥ 1` and `t ≥ 0`,
`cosineFilter 1 (2 * π * N) (1 / 2) (1 + t / N)` approximates `sinc (2 * π * t)` up to
`t / (8 * π * N ^ 2)`. -/
theorem abs_cosineFilter_half_shifted_sub_sinc_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    |cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (1 + t / (N : ℝ)) - sinc (2 * π * t)| ≤
      t / (8 * π * (N : ℝ) ^ 2) := by
  have hz : 0 ≤ 2 * π * t := by positivity
  have harg : 1 + t / (N : ℝ) = 1 + (2 * π * t) / (2 * π * (N : ℝ)) := by
    have hpi : π ≠ 0 := pi_ne_zero
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [harg, cosineFilter_half_shifted_eq hN hz, add_sub_cancel_left]
  have hd1 : 0 < 4 * π * (N : ℝ) + 2 * π * t := by positivity
  have hd2 : 0 < 4 * π * (N : ℝ) + 2 * (2 * π * t) := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg hz, abs_of_pos (mul_pos hd1 hd2)]
  have hstep1 :
      2 * π * t * |sin (2 * π * t)| /
        ((4 * π * (N : ℝ) + 2 * π * t) * (4 * π * (N : ℝ) + 2 * (2 * π * t))) ≤
      2 * π * t / ((4 * π * (N : ℝ)) * (4 * π * (N : ℝ))) := by
    have hnum : 2 * π * t * |sin (2 * π * t)| ≤ 2 * π * t := by
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (2 * π * t)) hz
    have hden : (4 * π * (N : ℝ)) * (4 * π * (N : ℝ)) ≤
        (4 * π * (N : ℝ) + 2 * π * t) * (4 * π * (N : ℝ) + 2 * (2 * π * t)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hnum (mul_pos hd1 hd2).le).trans
      (div_le_div_of_nonneg_left hz (by positivity) hden)
  have heq : 2 * π * t / ((4 * π * (N : ℝ)) * (4 * π * (N : ℝ))) =
      t / (8 * π * (N : ℝ) ^ 2) := by
    have hpi : π ≠ 0 := pi_ne_zero
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact hstep1.trans_eq heq

private lemma mul_cos_sub_sin_lt_neg_cube_div_six {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (π / 2)) :
    z * cos z - sin z < -(z ^ 3 / 6) := by
  let ψ : ℝ → ℝ := fun t ↦ sin t - t * cos t - t ^ 3 / 6
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (t * (sin t - t / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ u * cos u) (1 * cos t + t * (-sin t)) t :=
      (hasDerivAt_id t).mul (hasDerivAt_cos t)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (3 * t ^ 2 / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    convert ((hasDerivAt_sin t).sub h1).sub h2 using 1
    ring
  have hmono : StrictMonoOn ψ (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsin : 2 / π * t ≤ sin t := mul_le_sin ht.1.le ht.2.le
      have hpi4 : π < 4 := pi_lt_four
      have hhalf : t / 2 < 2 / π * t := by
        have hcoeff : (1 / 2 : ℝ) < 2 / π := by
          rw [div_lt_div_iff₀ (by norm_num) pi_pos]
          linarith
        have := mul_lt_mul_of_pos_right hcoeff ht.1
        linarith
      exact mul_pos ht.1 (by linarith)
  have h0 : ψ 0 < ψ z :=
    hmono (left_mem_Icc.mpr (by positivity)) ⟨hz.1.le, hz.2.le⟩ hz.1
  simp only [ψ, sin_zero, zero_mul, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h0
  linarith

/-- Strict monotonicity of the normalized `α = 1 / 2` cosine filter on the upper main-peak flank
`[1, 1 + 1 / (4 * N)]`. -/
theorem strictAntiOn_cosineFilter_half_mainPeak {N : ℕ} (hN : 0 < N) :
    StrictAntiOn (cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2))
      (Icc 1 (1 + 1 / (4 * (N : ℝ)))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℝ := 4 * π * (N : ℝ)
  have hM12 : 12 < M := by simp only [M]; nlinarith [pi_gt_three]
  have hMpos : 0 < M := by linarith
  let H : ℝ → ℝ := fun z ↦
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (1 + z / (2 * π * (N : ℝ)))
  have hH_anti : StrictAntiOn H (Icc 0 (π / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (π / 2))
    · have hcont : Continuous H :=
        (continuous_cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2)).comp
          (continuous_const.add (continuous_id.div_const (2 * π * (N : ℝ))))
      exact hcont.continuousOn
    · intro z hz
      rw [interior_Icc] at hz
      have hEq : H =ᶠ[nhds z]
          (fun t ↦ sinc t + t * sin t / ((M + t) * (M + 2 * t))) := by
        filter_upwards [Ioi_mem_nhds hz.1] with t ht
        exact cosineFilter_half_shifted_eq hN (le_of_lt ht)
      have hz0 : 0 < z := hz.1
      have hD_pos : 0 < (M + z) * (M + 2 * z) := by positivity
      have hD_ne : (M + z) * (M + 2 * z) ≠ 0 := hD_pos.ne'
      have hnum : HasDerivAt (fun t : ℝ ↦ t * sin t) (1 * sin z + z * cos z) z :=
        (hasDerivAt_id z).mul (hasDerivAt_sin z)
      have hden : HasDerivAt (fun t : ℝ ↦ (M + t) * (M + 2 * t))
          (1 * (M + 2 * z) + (M + z) * 2) z := by
        have h1 : HasDerivAt (fun t : ℝ ↦ M + t) 1 z := (hasDerivAt_id z).const_add M
        have h2 : HasDerivAt (fun t : ℝ ↦ M + 2 * t) 2 z := by
          simpa using ((hasDerivAt_id z).const_mul 2).const_add M
        exact h1.mul h2
      have hR : HasDerivAt (fun t : ℝ ↦ t * sin t / ((M + t) * (M + 2 * t)))
          (((1 * sin z + z * cos z) * ((M + z) * (M + 2 * z)) -
            (z * sin z) * (1 * (M + 2 * z) + (M + z) * 2)) /
            ((M + z) * (M + 2 * z)) ^ 2) z :=
        hnum.div hden hD_ne
      have hsinc_deriv : HasDerivAt sinc ((z * cos z - sin z) / z ^ 2) z := by
        have hz_ne : z ≠ 0 := hz.1.ne'
        convert hasDerivAt_sinc_of_ne_zero hz_ne using 1
        field_simp
      have hH_deriv : HasDerivAt H
          ((z * cos z - sin z) / z ^ 2 +
            (((1 * sin z + z * cos z) * ((M + z) * (M + 2 * z)) -
              (z * sin z) * (1 * (M + 2 * z) + (M + z) * 2)) /
              ((M + z) * (M + 2 * z)) ^ 2)) z :=
        (hsinc_deriv.add hR).congr_of_eventuallyEq hEq
      rw [hH_deriv.deriv]
      have hsinc_lt : (z * cos z - sin z) / z ^ 2 < -(z / 6) := by
        rw [div_lt_iff₀ (sq_pos_of_pos hz.1)]
        have h := mul_cos_sub_sin_lt_neg_cube_div_six hz
        linarith
      have hsin_pos : 0 < sin z := sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, pi_pos])
      have hR_lt :
          ((1 * sin z + z * cos z) * ((M + z) * (M + 2 * z)) -
            (z * sin z) * (1 * (M + 2 * z) + (M + z) * 2)) /
            ((M + z) * (M + 2 * z)) ^ 2 < z / 72 := by
        have hdrop :
            ((1 * sin z + z * cos z) * ((M + z) * (M + 2 * z)) -
              (z * sin z) * (1 * (M + 2 * z) + (M + z) * 2)) /
              ((M + z) * (M + 2 * z)) ^ 2 <
            (sin z + z * cos z) / ((M + z) * (M + 2 * z)) := by
          have hsub_pos : 0 < (z * sin z) * (1 * (M + 2 * z) + (M + z) * 2) := by
            have hz1 : 0 < z := hz.1
            positivity
          have heq : (sin z + z * cos z) / ((M + z) * (M + 2 * z)) =
              ((1 * sin z + z * cos z) * ((M + z) * (M + 2 * z))) /
                ((M + z) * (M + 2 * z)) ^ 2 := by
            field_simp
          rw [heq, div_lt_div_iff_of_pos_right (sq_pos_of_pos hD_pos)]
          linarith
        have hnum_le : sin z + z * cos z ≤ 2 * z := by
          have h1 : sin z ≤ z := sin_le hz.1.le
          have h2 : z * cos z ≤ z := by nlinarith [cos_le_one z, hz.1]
          linarith
        have hden_gt : 144 < (M + z) * (M + 2 * z) := by nlinarith [hz.1]
        have hbound : (sin z + z * cos z) / ((M + z) * (M + 2 * z)) < z / 72 := by
          rw [div_lt_div_iff₀ hD_pos (by norm_num)]
          nlinarith [hz.1]
        exact hdrop.trans hbound
      linarith [hz.1]
  have hmem : ∀ {x : ℝ}, x ∈ Icc 1 (1 + 1 / (4 * (N : ℝ))) →
      2 * π * (N : ℝ) * (x - 1) ∈ Icc 0 (π / 2) := by
    intro x hx
    refine ⟨mul_nonneg (by positivity) (by linarith [hx.1]), ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (show x - 1 ≤ 1 / (4 * (N : ℝ)) by linarith [hx.2])
      (show (0 : ℝ) ≤ 2 * π * (N : ℝ) by positivity)
    have heq : 2 * π * (N : ℝ) * (1 / (4 * (N : ℝ))) = π / 2 := by field_simp; ring
    linarith
  have hinv : ∀ x : ℝ, 1 + (2 * π * (N : ℝ) * (x - 1)) / (2 * π * (N : ℝ)) = x := by
    intro x
    have hT : 2 * π * (N : ℝ) ≠ 0 := by positivity
    field_simp; ring
  intro x₁ hx₁ x₂ hx₂ hlt
  have hz_lt : 2 * π * (N : ℝ) * (x₁ - 1) < 2 * π * (N : ℝ) * (x₂ - 1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  simpa only [H, hinv] using hH_anti (hmem hx₁) (hmem hx₂) hz_lt

/-- At the right endpoint `x = 1 + 1 / (4 * N)` of the main-peak flank, the normalized `α = 1 / 2`
cosine filter is strictly below `7 / 10`. -/
theorem cosineFilter_half_mainPeak_end_lt {N : ℕ} (hN : 0 < N) :
    cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (1 + 1 / (4 * (N : ℝ))) < 7 / 10 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have happrox := abs_cosineFilter_half_shifted_sub_sinc_le hN (t := 1 / 4) (by norm_num)
  rw [show 1 + (1 / 4 : ℝ) / (N : ℝ) = 1 + 1 / (4 * (N : ℝ)) by ring,
    show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, sinc_pi_div_two] at happrox
  have hle : cosineFilter 1 (2 * π * (N : ℝ)) (1 / 2) (1 + 1 / (4 * (N : ℝ))) ≤
      2 / π + (1 / 4) / (8 * π * (N : ℝ) ^ 2) := by
    linarith [(abs_le.mp happrox).2]
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hterm : (1 / 4 : ℝ) / (8 * π * (N : ℝ) ^ 2) ≤ 1 / (32 * π) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos]
  have hsum : 2 / π + 1 / (32 * π) = 65 / (32 * π) := by
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  have hlt : 65 / (32 * π) < 7 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_gt_three]
  linarith

/-! ### Sharpness and non-vacuity witnesses -/

/-- Changing the baseline parameter from `α = 1 / 2` to `α = 1` exits the lower range endpoint
`-(1 / 2)`: at unit carrier frequency over one period, `cosineFilter 1 (2 * π) 1 0 = -1`. -/
theorem cosineFilter_alpha_one_zero_lt_neg_half :
    cosineFilter 1 (2 * π) 1 0 = -1 ∧ cosineFilter 1 (2 * π) 1 0 < -(1 / 2) := by
  have hval : cosineFilter 1 (2 * π) 1 0 = -1 := by
    rw [cosineFilter_zero_right 1 (by positivity) 1, one_mul,
      show (2 * π : ℝ) = 2 * π * ((1 : ℕ) : ℝ) by norm_num,
      sinc_two_pi_mul_nat_eq_zero Nat.one_pos]
    ring
  exact ⟨hval, by linarith⟩

/-- Changing the baseline parameter from `α = 1 / 2` to `α = -2` exits the upper range endpoint
`1`: at unit carrier frequency over one period, `cosineFilter 1 (2 * π) (-2) 0 = 2`. -/
theorem cosineFilter_alpha_neg_two_zero_gt_one :
    cosineFilter 1 (2 * π) (-2) 0 = 2 ∧ 1 < cosineFilter 1 (2 * π) (-2) 0 := by
  have hval : cosineFilter 1 (2 * π) (-2) 0 = 2 := by
    rw [cosineFilter_zero_right 1 (by positivity) (-2), one_mul,
      show (2 * π : ℝ) = 2 * π * ((1 : ℕ) : ℝ) by norm_num,
      sinc_two_pi_mul_nat_eq_zero Nat.one_pos]
    ring
  exact ⟨hval, by linarith⟩

/-- Dropping the integer-period condition `ω * T = 2 * π * N` violates the upper bound `1` even at
`α = 1 / 2`: for `ω = 1` and `T = π / 6`, `cosineFilter 1 (π / 6) (1 / 2) 0 = 6 / π - 1 / 2`. -/
theorem cosineFilter_noninteger_period_gt_one :
    cosineFilter 1 (π / 6) (1 / 2) 0 = 6 / π - 1 / 2 ∧
      1 < cosineFilter 1 (π / 6) (1 / 2) 0 := by
  have hval : cosineFilter 1 (π / 6) (1 / 2) 0 = 6 / π - 1 / 2 := by
    rw [cosineFilter_zero_right 1 (by positivity) (1 / 2), one_mul,
      sinc_of_ne_zero (by positivity), sin_pi_div_six]
    field_simp
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlt : 3 / 2 < 6 / π := by
    rw [div_lt_div_iff₀ (by norm_num) pi_pos]
    linarith [pi_lt_four]
  linarith

end Real
