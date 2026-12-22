module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Meromorphic Incomplete Beta Function: Hypergeometric Bridges, Calculus, and Reflection

This module develops the real-variable theory of the unnormalized meromorphic incomplete Beta
function `Real.meromorphicIncompleteBeta` (`B_z(a, b)`) and its first-parameter scaled companion
`Real.scaledIncompleteBeta` (`B̃_z(a, b)`), extending Euler's integral
`∫ t in 0..z, t ^ (a - 1) * (1 - t) ^ (b - 1)` across non-integer negative parameters:

1. **Definitions and special values**: `Real.meromorphicIncompleteBeta` via the binomial power
   series `z ^ a * ∑' j, (1 - b)_j / (j! * (a + j)) * z ^ j`, `Real.scaledIncompleteBeta` via
   `z ^ a * ₂F₁(a, 1 - b; a + 1; z)`, vanishing at `z = 0` for `a ≠ 0`, `B̃_z(0, b) = 1`, and
   `B_z(a, 1) = z ^ a / a`.
2. **Power-series convergence and `₂F₁` bridges**: absolute convergence on `|z| < 1` away from
   `a ∈ -ℕ`, the identities `a * B_z(a, b) = B̃_z(a, b)` and
   `B_z(a, b) = (z ^ a / a) * ₂F₁(a, 1 - b; a + 1; z)`, and the pole-free series expansion of
   `B̃_z(a, b)` across `a = 0`.
3. **Euler integral representation and positivity**: for `0 < a`, arbitrary `b : ℝ`, and
   `0 ≤ z < 1`, interval integrability, the integral formula
   `B_z(a, b) = ∫ t in 0..z, t ^ (a - 1) * (1 - t) ^ (b - 1)`, nonnegativity, strict positivity,
   the strict parameter-step inequality `B_z(a + 1, b) < z * B_z(a, b)` on `0 < z < 1`, and
   compatibility with `ProbabilityTheory.beta a b * TauCeti.regularizedIncompleteBeta a b z` when
   `0 < b`.
4. **Derivatives, recurrences, and meromorphic reflection**: differentiation on `(0, 1)`,
   integration-by-parts parameter-shift recurrences, the shifted reciprocal-argument derivative of
   `u ↦ u ^ (a - α) * B_{1 - β / u}(a + 1, -α)`, and the meromorphic reflection identity
   `B_z(a, b) + B_{1 - z}(b, a) = Γ(a) * Γ(b) / Γ(a + b)` for `a ∉ -ℕ` and `b ∉ ℤ`.
5. **Negative-parameter witnesses**: `B_{1/2}(1, -1/2) = 2 * √2 - 2 > 0` and
   `B_{1/2}(1/2, -1/2) + B_{1/2}(-1/2, 1/2) = 0`.

## Main declarations

* `Real.meromorphicIncompleteBeta`, `Real.meromorphicIncompleteBeta_def`,
  `Real.scaledIncompleteBeta`, `Real.scaledIncompleteBeta_def`.
* `Real.meromorphicIncompleteBeta_zero_right`, `Real.scaledIncompleteBeta_zero_right`,
  `Real.scaledIncompleteBeta_zero_left`, `Real.meromorphicIncompleteBeta_one_right`.
* `Real.summable_norm_meromorphicIncompleteBeta_series`,
  `Real.hasSum_meromorphicIncompleteBeta_series`,
  `Real.mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta`,
  `Real.meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric`,
  `Real.scaledIncompleteBeta_eq_rpow_mul_one_add_tsum`.
* `Real.intervalIntegrable_meromorphicIncompleteBeta_integrand`,
  `Real.meromorphicIncompleteBeta_eq_integral`, `Real.meromorphicIncompleteBeta_nonneg`,
  `Real.meromorphicIncompleteBeta_pos`, `Real.meromorphicIncompleteBeta_add_one_lt_mul`,
  `Real.meromorphicIncompleteBeta_eq_beta_mul_regularizedIncompleteBeta`.
* `Real.hasDerivAt_meromorphicIncompleteBeta`, `Real.deriv_meromorphicIncompleteBeta`,
  `Real.add_mul_meromorphicIncompleteBeta_add_one`,
  `Real.add_mul_meromorphicIncompleteBeta_add_one_eq_mul`,
  `Real.meromorphicIncompleteBeta_add_one_left`,
  `Real.hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div`,
  `Real.hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div_eq_mul`,
  `Real.meromorphicIncompleteBeta_add_meromorphicIncompleteBeta_one_sub`.
* `Real.meromorphicIncompleteBeta_one_neg_half_half`,
  `Real.meromorphicIncompleteBeta_one_neg_half_half_pos`,
  `Real.meromorphicIncompleteBeta_half_neg_half_add`.

## References

* Carl A. Wesolowski, Jane Alcorn, Geoffrey T. Tucker, *A series acceleration algorithm for the
  gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics*,
  arXiv:2109.04038 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

namespace Real

/-! ### 1. Definitions and Special Values -/

/-- The unnormalized meromorphic incomplete Beta function
`B_z(a, b) = z ^ a * ∑' j : ℕ, (1 - b)_j / (j! * (a + j)) * z ^ j`, extending Euler's integral
`∫ t in 0..z, t ^ (a - 1) * (1 - t) ^ (b - 1)` to `a ∈ ℝ \ (-ℕ)` for arbitrary `b : ℝ` and
`z ∈ (0, 1)`. -/
def meromorphicIncompleteBeta (a b z : ℝ) : ℝ :=
  z ^ a * ∑' j : ℕ, (ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) * z ^ j

/-- Unfolding equation for `Real.meromorphicIncompleteBeta` in terms of its defining binomial
power series. -/
theorem meromorphicIncompleteBeta_def (a b z : ℝ) :
    meromorphicIncompleteBeta a b z =
      z ^ a * ∑' j : ℕ, (ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) * z ^ j := by
  rfl

/-- First-parameter scaled companion `B̃_z(a, b) = z ^ a * ₂F₁(a, 1 - b; a + 1; z)` of the
meromorphic incomplete Beta function, analytic across `a = 0` with
`a * B_z(a, b) = B̃_z(a, b)` for `a ∉ -ℕ` and `|z| < 1`. -/
def scaledIncompleteBeta (a b z : ℝ) : ℝ :=
  z ^ a * ordinaryHypergeometric a (1 - b) (a + 1) z

/-- Unfolding equation for `Real.scaledIncompleteBeta` in terms of `ordinaryHypergeometric`. -/
theorem scaledIncompleteBeta_def (a b z : ℝ) :
    scaledIncompleteBeta a b z = z ^ a * ordinaryHypergeometric a (1 - b) (a + 1) z := by
  rfl

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma mul_eval_ascPochhammer_add_one (a : ℝ) (j : ℕ) :
    a * (ascPochhammer ℝ j).eval (a + 1) = (ascPochhammer ℝ j).eval a * (a + j) := by
  rw [← eval_ascPochhammer_succ_left_real, ascPochhammer_succ_eval]

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (j : ℕ) :
    (ascPochhammer ℝ j).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma ordinaryHypergeometric_zero_left (b c z : ℝ) :
    ordinaryHypergeometric (0 : ℝ) b c z = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [eval_ascPochhammer_succ_left_real]

/-- At `z = 0`, `Real.meromorphicIncompleteBeta a b 0 = 0` whenever `a ≠ 0`. -/
theorem meromorphicIncompleteBeta_zero_right {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    meromorphicIncompleteBeta a b 0 = 0 := by
  rw [meromorphicIncompleteBeta_def, zero_rpow ha, zero_mul]

/-- At `z = 0`, `Real.scaledIncompleteBeta a b 0 = 0` whenever `a ≠ 0`. -/
theorem scaledIncompleteBeta_zero_right {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    scaledIncompleteBeta a b 0 = 0 := by
  rw [scaledIncompleteBeta_def, zero_rpow ha, zero_mul]

/-- At `a = 0`, `Real.scaledIncompleteBeta 0 b z = 1` for all `b z : ℝ`. -/
@[simp, grind =]
theorem scaledIncompleteBeta_zero_left (b z : ℝ) :
    scaledIncompleteBeta 0 b z = 1 := by
  rw [scaledIncompleteBeta_def, rpow_zero, one_mul, ordinaryHypergeometric_zero_left]

/-- At `b = 1`, the binomial series collapses to its `j = 0` term, giving
`Real.meromorphicIncompleteBeta a 1 z = z ^ a / a` whenever `a ≠ 0`. -/
theorem meromorphicIncompleteBeta_one_right {a : ℝ} (ha : a ≠ 0) (z : ℝ) :
    meromorphicIncompleteBeta a 1 z = z ^ a / a := by
  rw [eq_div_iff ha, meromorphicIncompleteBeta_def, sub_self, tsum_eq_single 0]
  · simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, add_zero, pow_zero, mul_one]
    field_simp [ha]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp

/-! ### 2. Power-Series Convergence and `₂F₁` Bridges -/

private lemma hgCoeff_eq_mul_meromorphicIncompleteBeta_coeff {a : ℝ}
    (ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0) (b : ℝ) {j : ℕ} (haj : a + j ≠ 0) :
    ordinaryHypergeometricCoefficient a (1 - b) (a + 1) j =
      a * (ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) := by
  have hpoch_ne : (ascPochhammer ℝ j).eval (a + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall ha1 j
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hrel := mul_eval_ascPochhammer_add_one a j
  simp only [ordinaryHypergeometricCoefficient]
  rw [eq_div_iff (mul_ne_zero hj_ne haj)]
  calc (j ! : ℝ)⁻¹ * (ascPochhammer ℝ j).eval a * (ascPochhammer ℝ j).eval (1 - b) *
        ((ascPochhammer ℝ j).eval (a + 1))⁻¹ * ((j ! : ℝ) * (a + j))
      = ((ascPochhammer ℝ j).eval a * (a + j)) * ((ascPochhammer ℝ j).eval (a + 1))⁻¹ *
          ((j ! : ℝ)⁻¹ * (j ! : ℝ)) * (ascPochhammer ℝ j).eval (1 - b) := by ring
    _ = a * (ascPochhammer ℝ j).eval (1 - b) := by
        rw [← hrel, mul_assoc a, mul_inv_cancel₀ hpoch_ne, inv_mul_cancel₀ hj_ne]
        ring

private lemma meromorphicIncompleteBeta_coeff_eq_inv_mul_hgCoeff {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (b : ℝ) (j : ℕ) :
    (ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) =
      a⁻¹ * ordinaryHypergeometricCoefficient a (1 - b) (a + 1) j := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (n + 1)
  rw [hgCoeff_eq_mul_meromorphicIncompleteBeta_coeff ha1 b (ha j)]
  field_simp [ha0]

private lemma summable_norm_hg_real (a b c : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable fun j : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c j * z ^ j‖ := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun j ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

/-- For `a + n ≠ 0` (`∀ n : ℕ`) and `|z| < 1`, the binomial power series defining
`Real.meromorphicIncompleteBeta a b z` converges absolutely. -/
theorem summable_norm_meromorphicIncompleteBeta_series {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable fun j : ℕ ↦ ‖(ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) * z ^ j‖ := by
  refine ((summable_norm_hg_real a (1 - b) (a + 1) hz).mul_left ‖a⁻¹‖).congr fun j ↦ ?_
  rw [meromorphicIncompleteBeta_coeff_eq_inv_mul_hgCoeff ha b j, mul_assoc a⁻¹, eq_comm, norm_mul]

/-- For `a + n ≠ 0` (`∀ n : ℕ`) and `|z| < 1`, the `z ^ a`-weighted binomial series sums to
`Real.meromorphicIncompleteBeta a b z`. -/
theorem hasSum_meromorphicIncompleteBeta_series {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (b : ℝ) {z : ℝ}
    (hz : |z| < 1) :
    HasSum
      (fun j : ℕ ↦ z ^ a * ((ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) * z ^ j))
      (meromorphicIncompleteBeta a b z) := by
  rw [meromorphicIncompleteBeta_def]
  exact (summable_norm_meromorphicIncompleteBeta_series ha b hz).of_norm.hasSum.mul_left (z ^ a)

/-- Hypergeometric bridge `B_z(a, b) = (z ^ a / a) * ₂F₁(a, 1 - b; a + 1; z)` for
`a + n ≠ 0` (`∀ n : ℕ`) and `|z| < 1`. -/
theorem meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric {a : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    meromorphicIncompleteBeta a b z = z ^ a / a * ordinaryHypergeometric a (1 - b) (a + 1) z := by
  have hsum : HasSum
      (fun j : ℕ ↦ (ascPochhammer ℝ j).eval (1 - b) / ((j ! : ℝ) * (a + j)) * z ^ j)
      (a⁻¹ * ordinaryHypergeometric a (1 - b) (a + 1) z) := by
    refine ((hasSum_ordinaryHypergeometric a (1 - b) (a + 1)
      (by simpa [Real.norm_eq_abs] using hz)).mul_left a⁻¹).congr_fun fun j ↦ ?_
    rw [meromorphicIncompleteBeta_coeff_eq_inv_mul_hgCoeff ha b j, mul_assoc]
  rw [meromorphicIncompleteBeta_def, hsum.tsum_eq]
  ring

/-- Scaling relation `a * B_z(a, b) = B̃_z(a, b)` for `a + n ≠ 0` (`∀ n : ℕ`) and `|z| < 1`. -/
theorem mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    a * meromorphicIncompleteBeta a b z = scaledIncompleteBeta a b z := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  rw [meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric ha b hz, scaledIncompleteBeta_def]
  field_simp [ha0]

/-- Pole-free power-series representation of `Real.scaledIncompleteBeta a b z` on `|z| < 1`
whenever `(a + 1) + n ≠ 0` for all `n : ℕ` (including across `a = 0`). -/
theorem scaledIncompleteBeta_eq_rpow_mul_one_add_tsum {a : ℝ} (ha : ∀ n : ℕ, (a + 1) + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    scaledIncompleteBeta a b z =
      z ^ a * (1 + ∑' j : ℕ,
        a * (ascPochhammer ℝ (j + 1)).eval (1 - b) /
          (((j + 1)! : ℝ) * (a + (j + 1 : ℕ))) * z ^ (j + 1)) := by
  have hhg := hasSum_ordinaryHypergeometric a (1 - b) (a + 1)
    (z := z) (by simpa [Real.norm_eq_abs] using hz)
  rw [← hasSum_nat_add_iff' 1] at hhg
  have h0 : ∑ i ∈ range 1, ordinaryHypergeometricCoefficient a (1 - b) (a + 1) i * z ^ i = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [h0] at hhg
  have hshift : HasSum
      (fun j : ℕ ↦ a * (ascPochhammer ℝ (j + 1)).eval (1 - b) /
        (((j + 1)! : ℝ) * (a + (j + 1 : ℕ))) * z ^ (j + 1))
      (ordinaryHypergeometric a (1 - b) (a + 1) z - 1) := by
    refine hhg.congr_fun fun j ↦ ?_
    have haj : a + (j + 1 : ℕ) ≠ 0 := by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha j
    rw [hgCoeff_eq_mul_meromorphicIncompleteBeta_coeff ha b haj]
  rw [scaledIncompleteBeta_def, hshift.tsum_eq]
  ring

/-! ### 3. Euler Integral Representation, Positivity, and Parameter Step -/

/-- For `0 < a`, arbitrary `b : ℝ`, and `0 ≤ z < 1`, the Euler Beta integrand
`t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)` is interval-integrable on `0..z`. -/
theorem intervalIntegrable_meromorphicIncompleteBeta_integrand {a : ℝ} (ha : 0 < a) (b : ℝ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) MeasureTheory.volume 0 z := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
  rw [Set.uIcc_of_le hz0] at ht
  linarith [ht.2]

/-- **Euler integral representation of the meromorphic incomplete Beta function**: for `0 < a`,
arbitrary `b : ℝ` (including `b ≤ 0`), and `0 ≤ z < 1`,
`Real.meromorphicIncompleteBeta a b z = ∫ t in 0..z, t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
theorem meromorphicIncompleteBeta_eq_integral {a : ℝ} (ha : 0 < a) (b : ℝ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    meromorphicIncompleteBeta a b z = ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rcases hz0.eq_or_lt with rfl | hz_pos
  · rw [meromorphicIncompleteBeta_zero_right ha.ne' b, intervalIntegral.integral_same]
  · have ha_nat : ∀ n : ℕ, a + n ≠ 0 := fun n ↦ by positivity
    have hz_abs : |z| < 1 := by rw [abs_of_pos hz_pos]; exact hz1
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    rw [meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric ha_nat b hz_abs,
      Real.ordinaryHypergeometric_eq_euler_integral (1 - b) ha (lt_add_one a) hz_abs,
      show a + 1 - a = (1 : ℝ) by ring, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
    have hpref : z ^ a / a * (a * Real.Gamma a / Real.Gamma a *
        ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ ((1 : ℝ) - 1) * (1 - z * u) ^ (-(1 - b))) =
        z ^ a * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - z * u) ^ (b - 1) := by
      have hint_eq : (∫ u in (0 : ℝ)..1,
          u ^ (a - 1) * (1 - u) ^ ((1 : ℝ) - 1) * (1 - z * u) ^ (-(1 - b))) =
          ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - z * u) ^ (b - 1) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [sub_self, rpow_zero, mul_one, show -(1 - b) = b - 1 by ring]
      rw [hint_eq]
      field_simp [ha.ne', hGa]
    rw [hpref]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) hz_pos.ne' (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hscale : (∫ u in (0 : ℝ)..1, (z * u) ^ (a - 1) * (1 - z * u) ^ (b - 1)) =
        z ^ (a - 1) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - z * u) ^ (b - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [Real.mul_rpow hz_pos.le hu.1.le, mul_assoc]
    rw [hscale] at hsub
    have hza : z ^ a = z * z ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add_one hz_pos.ne' (a - 1)]
      ring
    rw [hza, mul_assoc, hsub, mul_inv_cancel_left₀ hz_pos.ne']

private lemma integral_pos_of_nonneg_of_continuousOn_half {z : ℝ} (hz : 0 < z) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 z) (hg_nonneg : ∀ t ∈ Set.Ioc 0 z, 0 ≤ g t)
    (hg_cont : ContinuousOn g (Set.Icc (z / 2) z))
    (hg_pos : ∀ t ∈ Set.Ioo (z / 2) z, 0 < g t) :
    0 < ∫ t in (0 : ℝ)..z, g t := by
  have hhalf_le : (0 : ℝ) ≤ z / 2 := by linarith
  have hhalf_lt : z / 2 < z := by linarith
  have hhalf_mem : z / 2 ∈ Set.uIcc 0 z := by
    rw [Set.uIcc_of_le hz.le]
    exact ⟨hhalf_le, hhalf_lt.le⟩
  have hg_left : IntervalIntegrable g volume 0 (z / 2) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hhalf_mem)
  have hg_right : IntervalIntegrable g volume (z / 2) z :=
    hg_int.mono_set (Set.uIcc_subset_uIcc hhalf_mem Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_left hg_right]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(z / 2), g t := by
    rw [intervalIntegral.integral_of_le hhalf_le]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hg_nonneg t ⟨ht.1, ht.2.trans hhalf_lt.le⟩
  have h2 : 0 < ∫ t in (z / 2)..z, g t :=
    intervalIntegral.integral_pos hhalf_lt hg_cont
      (fun t ht ↦ hg_nonneg t ⟨by linarith [ht.1], ht.2⟩)
      ⟨3 * z / 4, ⟨by linarith, by linarith⟩, hg_pos (3 * z / 4) ⟨by linarith, by linarith⟩⟩
  linarith

/-- For `0 < a`, arbitrary `b : ℝ`, and `0 ≤ z < 1`, `0 ≤ Real.meromorphicIncompleteBeta a b z`. -/
theorem meromorphicIncompleteBeta_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    0 ≤ meromorphicIncompleteBeta a b z := by
  rw [meromorphicIncompleteBeta_eq_integral ha b hz0 hz1]
  exact intervalIntegral.integral_nonneg hz0 fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- For `0 < a`, arbitrary `b : ℝ`, and `0 < z < 1`, `0 < Real.meromorphicIncompleteBeta a b z`. -/
theorem meromorphicIncompleteBeta_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < 1) :
    0 < meromorphicIncompleteBeta a b z := by
  rw [meromorphicIncompleteBeta_eq_integral ha b hz0.le hz1]
  refine integral_pos_of_nonneg_of_continuousOn_half hz0
    (intervalIntegrable_meromorphicIncompleteBeta_integrand ha b hz0.le hz1)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _))
    ?_ (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _))
  exact (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.1])).mul
    (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2]))

/-- Strict parameter-step bound `B_z(a + 1, b) < z * B_z(a, b)`
for `0 < a`, arbitrary `b : ℝ`, and `0 < z < 1`. -/
theorem meromorphicIncompleteBeta_add_one_lt_mul {a : ℝ} (ha : 0 < a) (b : ℝ) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < 1) :
    meromorphicIncompleteBeta (a + 1) b z < z * meromorphicIncompleteBeta a b z := by
  have ha1 : 0 < a + 1 := by linarith
  have hint_a := intervalIntegrable_meromorphicIncompleteBeta_integrand ha b hz0.le hz1
  have hint_a1 := intervalIntegrable_meromorphicIncompleteBeta_integrand ha1 b hz0.le hz1
  suffices hpos : 0 < z * meromorphicIncompleteBeta a b z -
      meromorphicIncompleteBeta (a + 1) b z by
    linarith
  rw [meromorphicIncompleteBeta_eq_integral ha b hz0.le hz1,
    meromorphicIncompleteBeta_eq_integral ha1 b hz0.le hz1,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint_a.const_mul z) hint_a1]
  have hcongr : (∫ t in (0 : ℝ)..z,
      (z * (t ^ (a - 1) * (1 - t) ^ (b - 1)) - t ^ (a + 1 - 1) * (1 - t) ^ (b - 1))) =
      ∫ t in (0 : ℝ)..z, (z - t) * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    rw [intervalIntegral.integral_of_le hz0.le, intervalIntegral.integral_of_le hz0.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hta : t ^ (a + 1 - 1) = t * t ^ (a - 1) := by
      rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one ht.1.ne' (a - 1), mul_comm]
    rw [hta]; ring
  rw [hcongr]
  have hg_int : IntervalIntegrable
      (fun t : ℝ ↦ (z - t) * (t ^ (a - 1) * (1 - t) ^ (b - 1))) volume 0 z :=
    hint_a.continuousOn_mul (by fun_prop)
  refine integral_pos_of_nonneg_of_continuousOn_half hz0 hg_int
    (fun t ht ↦ mul_nonneg (by linarith [ht.2])
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)))
    ?_ (fun t ht ↦ mul_pos (by linarith [ht.2])
      (mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
        (Real.rpow_pos_of_pos (by linarith [ht.2]) _)))
  exact (ContinuousOn.sub continuousOn_const (by fun_prop)).mul
    ((ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.1])).mul
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2])))

/-- When both shape parameters are positive (`0 < a`, `0 < b`) and `0 ≤ z < 1`,
`Real.meromorphicIncompleteBeta a b z` agrees with
`ProbabilityTheory.beta a b * TauCeti.regularizedIncompleteBeta a b z`. -/
theorem meromorphicIncompleteBeta_eq_beta_mul_regularizedIncompleteBeta {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    meromorphicIncompleteBeta a b z =
      ProbabilityTheory.beta a b * TauCeti.regularizedIncompleteBeta a b z := by
  rw [meromorphicIncompleteBeta_eq_integral ha b hz0 hz1,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hz0, hz1.le⟩]
  exact (mul_div_cancel₀ _ (ProbabilityTheory.beta_pos ha hb).ne').symm

/-! ### 4. Derivatives, Recurrences, and Meromorphic Reflection -/

private lemma ordinaryHypergeometric_self_right (α : ℝ) {γ z : ℝ}
    (hγ : ∀ n : ℕ, γ + n ≠ 0) (hz : |z| < 1) :
    ordinaryHypergeometric α γ γ z = (1 - z) ^ (-α) := by
  rw [Real.ordinaryHypergeometric_euler_transform α γ hγ hz,
    show γ - α - γ = -α by ring, sub_self, ordinaryHypergeometric_symm,
    ordinaryHypergeometric_zero_left, mul_one]

private lemma hasSum_ascPochhammer_div_factorial_mul_pow (β : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval β / (j ! : ℝ) * z ^ j) ((1 - z) ^ (-β)) := by
  have h1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  rw [← ordinaryHypergeometric_self_right β h1 hz]
  refine (hasSum_ordinaryHypergeometric β 1 1
    (by simpa [Real.norm_eq_abs] using hz)).congr_fun fun j ↦ ?_
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [hj_ne]

private lemma hasSum_mul_pow_shift₁_real (g : ℕ → ℝ) (z S : ℝ)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma ordinaryHypergeometric_add_mul_deriv_term {a : ℝ} (ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    ordinaryHypergeometric a (1 - b) (a + 1) z +
      z * ((1 - b) / (a + 1) * ordinaryHypergeometric (a + 1) (1 - b + 1) (a + 1 + 1) z) =
      (1 - z) ^ (b - 1) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have h1 := hasSum_ordinaryHypergeometric a (1 - b) (a + 1) hz_norm
  have h2_base := (hasSum_ordinaryHypergeometric (a + 1) (1 - b + 1) (a + 1 + 1) hz_norm).mul_left
    ((1 - b) / (a + 1))
  let d : ℕ → ℝ := fun k ↦
    (1 - b) / (a + 1) * ordinaryHypergeometricCoefficient (a + 1) (1 - b + 1) (a + 1 + 1) k
  have h2 := hasSum_mul_pow_shift₁_real d z _ (h2_base.congr_fun fun k ↦ by dsimp [d]; ring)
  rw [show b - 1 = -(1 - b) by ring]
  refine (h1.add h2).unique
    ((hasSum_ascPochhammer_div_factorial_mul_pow (1 - b) hz).congr_fun fun j ↦ ?_)
  rcases j with _ | k
  · simp [ordinaryHypergeometricCoefficient]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, d]
    have hak : a + (k + 1 : ℕ) ≠ 0 := by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha1 k
    have ha1_0 : a + 1 ≠ 0 := by simpa using ha1 0
    have ha2 : ∀ n : ℕ, (a + 1 + 1) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha1 (n + 1)
    have hpoch_a2 : (ascPochhammer ℝ k).eval (a + 1 + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall ha2 k
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hrel_b : (1 - b) * (ascPochhammer ℝ k).eval (1 - b + 1) =
        (ascPochhammer ℝ (k + 1)).eval (1 - b) :=
      (eval_ascPochhammer_succ_left_real k (1 - b)).symm
    have hrel_a : (a + 1) * (ascPochhammer ℝ k).eval (a + 1 + 1) =
        (ascPochhammer ℝ k).eval (a + 1) * (a + (k + 1 : ℕ)) := by
      rw [← eval_ascPochhammer_succ_left_real, ascPochhammer_succ_eval]
      push_cast; ring
    have hd_term : (1 - b) / (a + 1) *
        ordinaryHypergeometricCoefficient (a + 1) (1 - b + 1) (a + 1 + 1) k =
        ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (k + 1)).eval (1 - b) /
          (((k + 1)! : ℝ) * (a + (k + 1 : ℕ))) := by
      simp only [ordinaryHypergeometricCoefficient]
      rw [eq_div_iff (mul_ne_zero hk1_ne hak)]
      calc (1 - b) / (a + 1) * ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (a + 1) *
            (ascPochhammer ℝ k).eval (1 - b + 1) * ((ascPochhammer ℝ k).eval (a + 1 + 1))⁻¹) *
            (((k + 1)! : ℝ) * (a + (k + 1 : ℕ)))
          = ((1 - b) * (ascPochhammer ℝ k).eval (1 - b + 1)) *
              ((ascPochhammer ℝ k).eval (a + 1) * (a + (k + 1 : ℕ))) *
              ((a + 1) * (ascPochhammer ℝ k).eval (a + 1 + 1))⁻¹ *
              ((k ! : ℝ)⁻¹ * ((k + 1)! : ℝ)) := by
            field_simp [ha1_0, hpoch_a2]
        _ = ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (k + 1)).eval (1 - b) := by
            rw [hrel_b, ← hrel_a, mul_assoc ((ascPochhammer ℝ (k + 1)).eval (1 - b)),
              mul_inv_cancel₀ (mul_ne_zero ha1_0 hpoch_a2), Nat.factorial_succ, Nat.cast_mul]
            field_simp [hk_ne]
    rw [hgCoeff_eq_mul_meromorphicIncompleteBeta_coeff ha1 b hak, hd_term]
    field_simp [hk1_ne, hak]

/-- **Derivative of `Real.meromorphicIncompleteBeta` on `(0, 1)`**: if `a + n ≠ 0` for all
`n : ℕ`, then for every `b : ℝ` and `z ∈ (0, 1)`, `w ↦ meromorphicIncompleteBeta a b w` has
derivative `z ^ (a - 1) * (1 - z) ^ (b - 1)` at `z`. -/
theorem hasDerivAt_meromorphicIncompleteBeta {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (b : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (meromorphicIncompleteBeta a b) (z ^ (a - 1) * (1 - z) ^ (b - 1)) z := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (n + 1)
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hev : meromorphicIncompleteBeta a b =ᶠ[𝓝 z]
      fun w ↦ a⁻¹ * (w ^ a * ordinaryHypergeometric a (1 - b) (a + 1) w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    have hw_abs : |w| < 1 := by rw [abs_of_pos hw.1]; exact hw.2
    rw [meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric ha b hw_abs]
    ring
  have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ a) (a * z ^ (a - 1)) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).congr_deriv (by ring)
  have hd_hg : HasDerivAt (ordinaryHypergeometric a (1 - b) (a + 1))
      (a * (1 - b) / (a + 1) * ordinaryHypergeometric (a + 1) (1 - b + 1) (a + 1 + 1) z) z :=
    hasDerivAt_ordinaryHypergeometric a (1 - b) ha1 (by simpa [Real.norm_eq_abs] using hz_abs)
  have hd := ((hd_pow.mul hd_hg).const_mul a⁻¹).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hza : z ^ a = z ^ (a - 1) * z := by
    rw [← Real.rpow_add_one hz.1.ne' (a - 1), sub_add_cancel]
  calc a⁻¹ * (a * z ^ (a - 1) * ordinaryHypergeometric a (1 - b) (a + 1) z +
        z ^ a * (a * (1 - b) / (a + 1) *
          ordinaryHypergeometric (a + 1) (1 - b + 1) (a + 1 + 1) z))
      = z ^ (a - 1) * (ordinaryHypergeometric a (1 - b) (a + 1) z +
          z * ((1 - b) / (a + 1) *
            ordinaryHypergeometric (a + 1) (1 - b + 1) (a + 1 + 1) z)) := by
        rw [hza]; field_simp [ha0]
    _ = z ^ (a - 1) * (1 - z) ^ (b - 1) := by
        rw [ordinaryHypergeometric_add_mul_deriv_term ha1 b hz_abs]

/-- Derivative formula
`deriv (Real.meromorphicIncompleteBeta a b) z = z ^ (a - 1) * (1 - z) ^ (b - 1)` for
`a + n ≠ 0` (`∀ n : ℕ`), arbitrary `b : ℝ`, and `z ∈ (0, 1)`. -/
theorem deriv_meromorphicIncompleteBeta {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (b : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (meromorphicIncompleteBeta a b) z = z ^ (a - 1) * (1 - z) ^ (b - 1) :=
  (hasDerivAt_meromorphicIncompleteBeta ha b hz).deriv

/-- **Pole-free parameter-shift recurrence**: if `(a + 1) + n ≠ 0` for all `n : ℕ` (including
`a = 0`), then for all `b : ℝ` and `z ∈ (0, 1)`,
`(a + b) * B_z(a + 1, b) + z ^ a * (1 - z) ^ b = B̃_z(a, b)`. -/
theorem add_mul_meromorphicIncompleteBeta_add_one {a : ℝ} (ha : ∀ n : ℕ, (a + 1) + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (a + b) * meromorphicIncompleteBeta (a + 1) b z + z ^ a * (1 - z) ^ b =
      scaledIncompleteBeta a b z := by
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  let s : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (1 - b) / ((k ! : ℝ) * (a + 1 + k))
  have hs_sum : HasSum (fun k : ℕ ↦ s k * z ^ k) (∑' k : ℕ, s k * z ^ k) :=
    (summable_norm_meromorphicIncompleteBeta_series ha b hz_abs).of_norm.hasSum
  have hshift := (hasSum_mul_pow_shift₁_real s z _ hs_sum).mul_left (a + b)
  have hbin : HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval (-b) / (j ! : ℝ) * z ^ j)
      ((1 - z) ^ b) := by
    simpa only [neg_neg] using hasSum_ascPochhammer_div_factorial_mul_pow (-b) hz_abs
  have hhg := hasSum_ordinaryHypergeometric a (1 - b) (a + 1)
    (z := z) (by simpa [Real.norm_eq_abs] using hz_abs)
  have hseries_eq : (a + b) * (z * ∑' k : ℕ, s k * z ^ k) + (1 - z) ^ b =
      ordinaryHypergeometric a (1 - b) (a + 1) z := by
    refine (hshift.add hbin).unique (hhg.congr_fun fun j ↦ ?_)
    rcases j with _ | k
    · simp [ordinaryHypergeometricCoefficient]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, s]
      have hak : a + (k + 1 : ℕ) ≠ 0 := by
        simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha k
      have ha1k : a + 1 + (k : ℝ) = a + (k + 1 : ℕ) := by push_cast; ring
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hb_poch : (ascPochhammer ℝ (k + 1)).eval (-b) =
          -b * (ascPochhammer ℝ k).eval (1 - b) := by
        rw [eval_ascPochhammer_succ_left_real, show -b + 1 = 1 - b by ring]
      rw [hgCoeff_eq_mul_meromorphicIncompleteBeta_coeff ha b hak, ha1k, hb_poch,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk_ne, hak, show ((k : ℝ) + 1) ≠ 0 by positivity]
      push_cast
      ring
  rw [meromorphicIncompleteBeta_def, Real.rpow_add_one hz.1.ne' a, scaledIncompleteBeta_def,
    ← hseries_eq]
  dsimp only [s]
  ring

/-- Unscaled parameter-shift identity
`(a + b) * B_z(a + 1, b) + z ^ a * (1 - z) ^ b = a * B_z(a, b)`
for `a + n ≠ 0` (`∀ n : ℕ`), arbitrary `b : ℝ`, and `z ∈ (0, 1)`. -/
theorem add_mul_meromorphicIncompleteBeta_add_one_eq_mul {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (b : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (a + b) * meromorphicIncompleteBeta (a + 1) b z + z ^ a * (1 - z) ^ b =
      a * meromorphicIncompleteBeta a b z := by
  have ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (n + 1)
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  rw [add_mul_meromorphicIncompleteBeta_add_one ha1 b hz,
    ← mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta ha b hz_abs]

/-- First-parameter step recurrence
`B_z(a + 1, b) = a / (a + b) * B_z(a, b) - z ^ a * (1 - z) ^ b / (a + b)`
for `a + n ≠ 0` (`∀ n : ℕ`), `a + b ≠ 0`, and `z ∈ (0, 1)`. -/
theorem meromorphicIncompleteBeta_add_one_left {a b : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (hab : a + b ≠ 0)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    meromorphicIncompleteBeta (a + 1) b z =
      a / (a + b) * meromorphicIncompleteBeta a b z - z ^ a * (1 - z) ^ b / (a + b) := by
  have h := add_mul_meromorphicIncompleteBeta_add_one_eq_mul ha b hz
  field_simp [hab]
  linear_combination h

/-- **Shifted reciprocal-argument derivative**: for `0 < β < t`, `(a + 1) + n ≠ 0` (`∀ n : ℕ`),
and arbitrary `α : ℝ`, `u ↦ u ^ (a - α) * B_{1 - β / u}(a + 1, -α)` has derivative
`t ^ (a - α - 1) * Real.scaledIncompleteBeta a (-α) (1 - β / t)` at `t`. -/
theorem hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div {a : ℝ}
    (ha : ∀ n : ℕ, (a + 1) + n ≠ 0) (α : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : β < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ (a - α) * meromorphicIncompleteBeta (a + 1) (-α) (1 - β / u))
      (t ^ (a - α - 1) * scaledIncompleteBeta a (-α) (1 - β / t)) t := by
  have ht_pos : 0 < t := hβ.trans ht
  have hdiv_pos : 0 < β / t := div_pos hβ ht_pos
  have hz : 1 - β / t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one ht_pos).mpr ht), by linarith⟩
  have hd_u : HasDerivAt (fun u : ℝ ↦ u ^ (a - α)) ((a - α) * t ^ (a - α - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).congr_deriv (by ring)
  have hd_z : HasDerivAt (fun u : ℝ ↦ 1 - β / u) (β / t ^ 2) t := by
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 - β * u⁻¹) (β / t ^ 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_inv ht_pos.ne').const_mul β)).congr_deriv
        (by field_simp [ht_pos.ne']; ring))
    simpa only [div_eq_mul_inv] using hinv
  have hd_ib := (hasDerivAt_meromorphicIncompleteBeta ha (-α) hz).comp t hd_z
  refine (hd_u.mul hd_ib).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hrp1 : (β / t) ^ (-α - 1) * (β / t) = (β / t) ^ (-α) := by
    rw [← Real.rpow_add_one hdiv_pos.ne' (-α - 1), sub_add_cancel]
  have hrp2 : t ^ (a - α) * t⁻¹ = t ^ (a - α - 1) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht_pos.ne' (a - α)]
  have hterm2 : t ^ (a - α) * (((1 - β / t) ^ (a + 1 - 1) * (1 - (1 - β / t)) ^ (-α - 1)) *
      (β / t ^ 2)) = t ^ (a - α - 1) * ((1 - β / t) ^ a * (1 - (1 - β / t)) ^ (-α)) := by
    rw [add_sub_cancel_right, show 1 - (1 - β / t) = β / t by ring,
      show β / t ^ 2 = (β / t) * t⁻¹ by field_simp [ht_pos.ne']]
    calc t ^ (a - α) * ((1 - β / t) ^ a * (β / t) ^ (-α - 1) * (β / t * t⁻¹))
        = (t ^ (a - α) * t⁻¹) * ((1 - β / t) ^ a * ((β / t) ^ (-α - 1) * (β / t))) := by ring
      _ = t ^ (a - α - 1) * ((1 - β / t) ^ a * (β / t) ^ (-α)) := by rw [hrp1, hrp2]
  rw [hterm2, ← add_mul_meromorphicIncompleteBeta_add_one ha (-α) hz]
  ring

/-- When `a + n ≠ 0` for all `n : ℕ` and `0 < β < t`,
`u ↦ u ^ (a - α) * Real.meromorphicIncompleteBeta (a + 1) (-α) (1 - β / u)` has derivative
`a * t ^ (a - α - 1) * Real.meromorphicIncompleteBeta a (-α) (1 - β / t)` at `t`. -/
theorem hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div_eq_mul {a : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (α : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : β < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ (a - α) * meromorphicIncompleteBeta (a + 1) (-α) (1 - β / u))
      (a * t ^ (a - α - 1) * meromorphicIncompleteBeta a (-α) (1 - β / t)) t := by
  have ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (n + 1)
  have ht_pos : 0 < t := hβ.trans ht
  have hz_pos : 0 < 1 - β / t := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz_abs : |1 - β / t| < 1 := by
    rw [abs_of_pos hz_pos]
    linarith [div_pos hβ ht_pos]
  refine (hasDerivAt_rpow_mul_meromorphicIncompleteBeta_one_sub_div ha1 α hβ ht).congr_deriv ?_
  rw [← mul_meromorphicIncompleteBeta_eq_scaledIncompleteBeta ha (-α) hz_abs]
  ring

/-- **Meromorphic reflection identity for the incomplete Beta function**: for all `a b z : ℝ` with
`a + n ≠ 0` (`∀ n : ℕ`), `b ≠ k` (`∀ k : ℤ`), and `z ∈ (0, 1)`,
`B_z(a, b) + B_{1 - z}(b, a) = Γ(a) * Γ(b) / Γ(a + b)`. -/
theorem meromorphicIncompleteBeta_add_meromorphicIncompleteBeta_one_sub {a b z : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ k : ℤ, b ≠ k) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    meromorphicIncompleteBeta a b z + meromorphicIncompleteBeta b a (1 - z) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have ha1 : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (n + 1)
  have hb_nat : ∀ n : ℕ, b + n ≠ 0 := fun n h ↦ hb (-(n : ℤ)) (by push_cast; linarith)
  have hb1_nat : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n h ↦
    hb (-((n + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have h1b_nat : ∀ n : ℕ, (1 - b) + n ≠ 0 := fun n h ↦
    hb ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have h1z_abs : |1 - z| < 1 := by rw [abs_of_pos h1z_pos]; linarith [hz.1]
  have hGa_ne : Real.Gamma a ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ ha m (by linarith)
  have hGnb_ne : Real.Gamma (-b) ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hb (m : ℤ) (by push_cast; linarith)
  have hconn := Real.ordinaryHypergeometric_connection_one_sub (a := a) (b := 1 - b) (c := a + 1)
    ha1 (fun k hk ↦ hb k (by linarith)) hz
  have hhg1 : ordinaryHypergeometric a (1 - b) (a + (1 - b) - (a + 1) + 1) (1 - z) = z ^ (-a) := by
    rw [show a + (1 - b) - (a + 1) + 1 = 1 - b by ring,
      ordinaryHypergeometric_self_right a h1b_nat h1z_abs, sub_sub_cancel]
  have hhg2 : ordinaryHypergeometric ((a + 1) - a) ((a + 1) - (1 - b))
      ((a + 1) - a - (1 - b) + 1) (1 - z) =
      z ^ (-a) * ordinaryHypergeometric b (1 - a) (b + 1) (1 - z) := by
    rw [show (a + 1) - a = (1 : ℝ) by ring, show (a + 1) - (1 - b) = a + b by ring,
      show (1 : ℝ) - (1 - b) + 1 = b + 1 by ring,
      Real.ordinaryHypergeometric_euler_transform 1 (a + b) hb1_nat h1z_abs, sub_sub_cancel,
      show b + 1 - 1 - (a + b) = -a by ring, show b + 1 - 1 = b by ring,
      show b + 1 - (a + b) = 1 - a by ring]
  have hG1 : Real.Gamma (a + 1) * Real.Gamma ((a + 1) - a - (1 - b)) /
      (Real.Gamma ((a + 1) - a) * Real.Gamma ((a + 1) - (1 - b))) =
      a * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
    rw [show (a + 1) - a - (1 - b) = b by ring, show (a + 1) - a = (1 : ℝ) by ring,
      show (a + 1) - (1 - b) = a + b by ring, Real.Gamma_add_one ha0, Real.Gamma_one, one_mul]
    ring
  have hG2 : Real.Gamma (a + 1) * Real.Gamma (a + (1 - b) - (a + 1)) /
      (Real.Gamma a * Real.Gamma (1 - b)) = -(a / b) := by
    have hnb_ne : -b ≠ 0 := neg_ne_zero.mpr hb0
    rw [show a + (1 - b) - (a + 1) = -b by ring, show (1 - b : ℝ) = -b + 1 by ring,
      Real.Gamma_add_one ha0, Real.Gamma_add_one hnb_ne]
    field_simp [hGa_ne, hGnb_ne, hb0]
  rw [hhg1, hhg2, hG1, hG2, show (a + 1) - a - (1 - b) = b by ring] at hconn
  have hza_cancel : z ^ a * z ^ (-a) = 1 := by
    rw [← Real.rpow_add hz.1, add_neg_cancel, rpow_zero]
  rw [meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric ha b hz_abs,
    meromorphicIncompleteBeta_eq_div_mul_ordinaryHypergeometric hb_nat a h1z_abs, hconn]
  have hstep : z ^ a / a *
      (a * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * z ^ (-a) +
        (1 - z) ^ b * -(a / b) * (z ^ (-a) * ordinaryHypergeometric b (1 - a) (b + 1) (1 - z))) +
      (1 - z) ^ b / b * ordinaryHypergeometric b (1 - a) (b + 1) (1 - z) =
      (z ^ a * z ^ (-a)) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) +
        (1 - z ^ a * z ^ (-a)) *
          ((1 - z) ^ b / b * ordinaryHypergeometric b (1 - a) (b + 1) (1 - z)) := by
    field_simp [ha0, hb0]
    ring
  rw [hstep, hza_cancel, one_mul, sub_self, zero_mul, add_zero]

/-! ### 5. Concrete Negative-Parameter Witnesses -/

/-- Explicit evaluation `Real.meromorphicIncompleteBeta 1 (-1 / 2) (1 / 2) = 2 * √2 - 2` at
negative second parameter `b = -1 / 2`. -/
theorem meromorphicIncompleteBeta_one_neg_half_half :
    meromorphicIncompleteBeta 1 (-1 / 2) (1 / 2) = 2 * √2 - 2 := by
  rw [meromorphicIncompleteBeta_eq_integral (by norm_num : (0 : ℝ) < 1) (-1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u : ℝ ↦ 2 * (1 - u) ^ (-1 / 2 : ℝ))
        (t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((-1 / 2 : ℝ) - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hrp :=
      ((Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl h1t)).comp t hsub).const_mul 2
    refine hrp.congr_deriv ?_
    rw [sub_self, rpow_zero]
    ring
  have hint := intervalIntegrable_meromorphicIncompleteBeta_integrand (a := 1) (z := 1 / 2)
    (by norm_num) (-1 / 2) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hhalf : ((1 : ℝ) - 1 / 2) ^ (-1 / 2 : ℝ) = √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg zero_le_two, inv_inv,
      ← Real.sqrt_eq_rpow]
  rw [hhalf, sub_zero, one_rpow, mul_one]

/-- Strict positivity witness `0 < Real.meromorphicIncompleteBeta 1 (-1 / 2) (1 / 2)`. -/
theorem meromorphicIncompleteBeta_one_neg_half_half_pos :
    0 < meromorphicIncompleteBeta 1 (-1 / 2) (1 / 2) :=
  meromorphicIncompleteBeta_pos (by norm_num) (-1 / 2) (by norm_num) (by norm_num)

/-- Reflection cancellation witness at `a = 1 / 2`, `b = -1 / 2`, `z = 1 / 2`, where `a + b = 0`
is a pole of `Γ`:
`B_{1/2}(1/2, -1/2) + B_{1/2}(-1/2, 1/2) = 0`. -/
theorem meromorphicIncompleteBeta_half_neg_half_add :
    meromorphicIncompleteBeta (1 / 2) (-1 / 2) (1 / 2) +
      meromorphicIncompleteBeta (-1 / 2) (1 / 2) (1 / 2) = 0 := by
  have ha : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hb : ∀ k : ℤ, (-1 / 2 : ℝ) ≠ k := fun k hk ↦ by
    have hk2 : (2 * k : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = -1)
    omega
  have hrefl :=
    meromorphicIncompleteBeta_add_meromorphicIncompleteBeta_one_sub ha hb (z := (1 / 2 : ℝ))
      (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num,
    Real.Gamma_zero, div_zero] at hrefl
  exact hrefl

end Real

end
