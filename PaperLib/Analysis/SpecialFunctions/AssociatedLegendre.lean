module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Associated Legendre Functions on `(1, ∞)` and Regularized Gaussian Hypergeometric Calculus

This module develops the unit-disk calculus and differential equation of Olver's regularized
Gaussian hypergeometric function `Complex.regularizedGaussHGFun` (`𝐅(a, b; c; z)`) together with
the associated Legendre functions of the first and second kind on `{z : ℂ | 1 < z.re}` and `(1, ∞)`
(Olver *et al.*, *NIST Handbook of Mathematical Functions*, 2010, Chapters 14 and 15; Abramowitz
and Stegun, *Handbook of Mathematical Functions*, 1972, Chapter 8).

## Main declarations

* `Complex.regularizedGaussHGFun_eq_tsum`,
  `PaperLib.Analysis.SpecialFunctions.regularizedGaussHGFun_zero`,
  `Complex.hasSum_regularizedGaussHGFun`, `Complex.hasDerivAt_regularizedGaussHGFun`,
  `Complex.regularizedGaussHGFun_ode`: unit-disk series, derivative, and Gauss ODE.
* `Complex.associatedLegendreP`, `Complex.olverLegendreQ`, `Complex.associatedLegendreQ`:
  associated Legendre functions of the first and second kind, their `₂F₁` and Pfaff representations,
  `{z : ℂ | 1 < z.re}` holomorphicity, `(1, ∞)` smoothness, Legendre ODEs, and special values.

## References

* Howard S. Cohl, Ernie G. Kalnins, *Fundamental solution of the Laplacian in the hyperboloid
  model of hyperbolic geometry*, arXiv:1201.4406 (2012) (source licensed under CC-PDDC).
-/

public section
noncomputable section

open Filter Finset Polynomial Set
open scoped ContDiff Nat Topology

namespace Complex

/-! ### 1. Regularized Gaussian Hypergeometric Calculus and ODE -/

private def regGaussCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! * Gamma (c + n))

private lemma regularizedGaussHGFunSeries_apply (a b c z : ℂ) (n : ℕ) :
    (regularizedGaussHGFunSeries a b c n fun _ ↦ z) = regGaussCoeff a b c n * z ^ n := by
  have hc := coeff_regularizedGaussHGFunSeries (a := a) (b := b) (c := c) (n := n)
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries,
    FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [hc, regGaussCoeff, mul_comm]

/-- Power-series expansion `𝐅(a, b; c; z) = ∑' n, (a)_n (b)_n / (n! Γ(c + n)) * z ^ n`. -/
theorem regularizedGaussHGFun_eq_tsum (a b c z : ℂ) :
    regularizedGaussHGFun a b c z = ∑' n : ℕ,
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! * Gamma (c + n)) * z ^ n := by
  rw [regularizedGaussHGFun, FormalMultilinearSeries.sum]
  exact tsum_congr (regularizedGaussHGFunSeries_apply a b c z)

/-- At `z = 0`, `regularizedGaussHGFun a b c 0 = (Gamma c)⁻¹` unconditionally for `a, b, c : ℂ`. -/
theorem _root_.PaperLib.Analysis.SpecialFunctions.regularizedGaussHGFun_zero (a b c : ℂ) :
    regularizedGaussHGFun a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun, regularizedHGFun_zero]
  simp [regularizedHGFunCoeff]

private lemma mem_eball_regGauss (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
  Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c)
    (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)

/-- On `‖z‖ < 1`, the regularized Gauss series converges to `regularizedGaussHGFun a b c z`. -/
private theorem hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! * Gamma (c + n)) * z ^ n)
      (regularizedGaussHGFun a b c z) :=
  ((regularizedGaussHGFunSeries a b c).hasSum (mem_eball_regGauss a b c hz)).congr_fun fun n ↦
    (regularizedGaussHGFunSeries_apply a b c z n).symm

/-- On `‖z‖ < 1`, the regularized Gaussian hypergeometric series is summable for `a, b, c : ℂ`. -/
theorem summable_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! * Gamma (c + n)) * z ^ n :=
  (hasSum_regularizedGaussHGFun a b c hz).summable

private lemma summable_norm_regGaussCoeff (a b c : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖regGaussCoeff a b c n‖ * r ^ n := by
  have hmem := mem_eball_regGauss a b c (z := (r : ℂ))
    (by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  refine ((regularizedGaussHGFunSeries a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [regularizedGaussHGFunSeries_apply, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr0]

/-- When `c + n ≠ 0` (`∀ n : ℕ`), `regularizedGaussHGFun a b c z = (Γ c)⁻¹ * ₂F₁(a, b; c; z)`. -/
theorem regularizedGaussHGFun_eq_inv_Gamma_mul_ordinaryHypergeometric (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (z : ℂ) :
    regularizedGaussHGFun a b c z = (Gamma c)⁻¹ * ordinaryHypergeometric a b c z := by
  rw [← ordinaryHypergeometric_div_Gamma_eq (fun k h ↦ hc k (by linear_combination h)),
    div_eq_inv_mul]

/-- `regularizedGaussHGFun a b c` is complex-analytic on `Metric.ball 0 1` for `a, b, c : ℂ`. -/
private theorem analyticOnNhd_regularizedGaussHGFun (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.ball 0 1) := fun z hz ↦
  analyticAt_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c}) rfl
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- `regularizedGaussHGFun a b c` is complex-analytic at every `z` with `‖z‖ < 1`. -/
theorem _root_.PaperLib.Analysis.SpecialFunctions.analyticAt_regularizedGaussHGFun (a b c : ℂ)
  {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (regularizedGaussHGFun a b c) z :=
  analyticOnNhd_regularizedGaussHGFun a b c z (by simpa [Metric.mem_ball, dist_zero_right] using hz)

private lemma eval_ascPochhammer_succ_left_complex (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma mul_succ_regGaussCoeff (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * regGaussCoeff a b c (n + 1) =
      a * b * regGaussCoeff (a + 1) (b + 1) (c + 1) n := by
  simp only [regGaussCoeff, eval_ascPochhammer_succ_left_complex, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show c + ((n : ℂ) + 1) = c + 1 + (n : ℂ) by ring, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, mul_inv, mul_inv]
  linear_combination (a * b * (ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1) *
    (n ! : ℂ)⁻¹ * (Gamma (c + 1 + (n : ℂ)))⁻¹) * mul_inv_cancel₀ hn1

private lemma mul_inv_Gamma_add_one (w : ℂ) : w * (Gamma (w + 1))⁻¹ = (Gamma w)⁻¹ := by
  by_cases hw0 : w = 0
  · subst hw0; simp [Gamma_zero]
  · by_cases hneg : ∃ m : ℕ, w = -(m : ℂ)
    · rcases hneg with ⟨_ | k, rfl⟩
      · norm_num at hw0
      · rw [show -(((k + 1 : ℕ) : ℂ)) + 1 = -(k : ℂ) by push_cast; ring,
          Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
    · push Not at hneg; rw [Gamma_add_one w hw0, mul_inv]; field_simp [Gamma_ne_zero hneg]

private lemma regGaussCoeff_recurrence (a b c : ℂ) (n : ℕ) :
    (c + n) * (((n : ℂ) + 1) * regGaussCoeff a b c (n + 1)) =
      (a + n) * (b + n) * regGaussCoeff a b c n := by
  simp only [regGaussCoeff, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show c + ((n : ℂ) + 1) = (c + (n : ℂ)) + 1 by ring, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, mul_inv, mul_inv]
  linear_combination ((c + (n : ℂ)) * (Gamma ((c + (n : ℂ)) + 1))⁻¹ * (a + (n : ℂ)) *
      (b + (n : ℂ)) * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (n ! : ℂ)⁻¹) *
      mul_inv_cancel₀ hn1 +
    ((a + (n : ℂ)) * (b + (n : ℂ)) * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
      (n ! : ℂ)⁻¹) * mul_inv_Gamma_add_one (c + (n : ℂ))

/-- **Unconditional derivative of Olver's regularized Gaussian hypergeometric function**: on
`‖z‖ < 1`, `d/dz 𝐅(a, b; c; z) = a b 𝐅(a + 1, b + 1; c + 1; z)` for all `a, b, c : ℂ`. -/
private theorem hasDerivAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) z := by
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  let g : ℕ → ℂ → ℂ := fun m w ↦ regGaussCoeff a b c m * w ^ m
  let g' : ℕ → ℂ → ℂ := fun m w ↦ (m : ℂ) * regGaussCoeff a b c m * w ^ (m - 1)
  let u : ℕ → ℝ := Nat.rec 0 fun n _ ↦
    ‖a * b‖ * (‖regGaussCoeff (a + 1) (b + 1) (c + 1) n‖ * R ^ n)
  have hu : Summable u := (summable_nat_add_iff 1).mp <|
    (summable_norm_regGaussCoeff (a + 1) (b + 1) (c + 1) hR0.le hR1).mul_left _
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (regGaussCoeff a b c m)).congr_deriv (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → ‖g' m w‖ ≤ u m := by
    rintro (_ | n) w hw
    · simp [g', u]
    · rw [Metric.mem_ball, dist_zero_right] at hw; dsimp only [g', u]
      rw [Nat.add_sub_cancel, Nat.cast_succ, mul_succ_regGaussCoeff a b c n, norm_mul, norm_mul,
        norm_pow, mul_assoc]; gcongr
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) (summable_regularizedGaussHGFun a b c (z := 0) (by simp)) hzR
  rw [funext fun w ↦ regularizedGaussHGFun_eq_tsum a b c w]
  refine hd.congr_deriv (HasSum.tsum_eq ?_)
  rw [← hasSum_nat_add_iff' 1, show ∑ i ∈ range 1, g' i z = 0 by simp [g'], sub_zero]
  refine ((hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).mul_left (a * b)).congr_fun
    fun n ↦ by dsimp only [g']; rw [Nat.add_sub_cancel, Nat.cast_succ,
      mul_succ_regGaussCoeff a b c n, regGaussCoeff, mul_assoc]

/-- Formula for `deriv (regularizedGaussHGFun a b c) z` on `‖z‖ < 1` for all `a, b, c : ℂ`. -/
private theorem deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (regularizedGaussHGFun a b c) z =
      a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z :=
  (hasDerivAt_regularizedGaussHGFun a b c hz).deriv

private lemma hasSum_mul_z (g h : ℕ → ℂ) (z S : ℂ) (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S)
    (hh0 : h 0 = 0) (hhS : ∀ m, h (m + 1) = g m) : HasSum (fun n : ℕ ↦ h n * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton, hh0, zero_mul, sub_zero]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [hhS, pow_succ]; ring

/-- **Gauss's hypergeometric differential equation for `regularizedGaussHGFun`**: on `‖z‖ < 1`,
`z (1 - z) 𝐅''(z) + (c - (a + b + 1) z) 𝐅'(z) - a b 𝐅(z) = 0` for all `a, b, c : ℂ`. -/
private theorem regularizedGaussHGFun_ode (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (regularizedGaussHGFun a b c)) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFun a b c) z -
      a * b * regularizedGaussHGFun a b c z = 0 := by
  let f : ℂ → ℂ := regularizedGaussHGFun a b c
  let d : ℕ → ℂ := regGaussCoeff a b c
  have hf0 : HasSum (fun n : ℕ ↦ d n * z ^ n) (f z) := hasSum_regularizedGaussHGFun a b c hz
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * d (n + 1) * z ^ n) (deriv f z) := by
    rw [show f = regularizedGaussHGFun a b c from rfl, deriv_regularizedGaussHGFun a b c hz]
    exact ((hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).mul_left (a * b)).congr_fun
      fun n ↦ by dsimp only [d]; rw [mul_succ_regGaussCoeff a b c n, regGaussCoeff, mul_assoc]
  have hd_nhd : deriv f =ᶠ[𝓝 z]
      fun w ↦ a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact deriv_regularizedGaussHGFun a b c hw
  have hf2 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 2) * ((m : ℂ) + 1) * d (m + 2) * z ^ m)
      (deriv (deriv f) z) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).const_mul (a * b)).deriv]
    simp only [add_assoc, one_add_one_eq_two]
    refine (((hasSum_regularizedGaussHGFun (a + 2) (b + 2) (c + 2) hz).mul_left
      ((a + 1) * (b + 1))).mul_left (a * b)).congr_fun fun m ↦ ?_
    have h1 := mul_succ_regGaussCoeff a b c (m + 1)
    have h2 := mul_succ_regGaussCoeff (a + 1) (b + 1) (c + 1) m
    simp only [add_assoc, one_add_one_eq_two] at h2; dsimp only [d]; push_cast at h1 ⊢
    rw [← regGaussCoeff]; linear_combination ((m : ℂ) + 1) * z ^ m * h1 + (a * b) * z ^ m * h2
  have hzf2 := hasSum_mul_z _ (fun n ↦ (n : ℂ) * ((n : ℂ) + 1) * d (n + 1)) z _ hf2
    (by simp) (fun m ↦ by push_cast; ring)
  have hz2f2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * d n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    simpa only [← mul_assoc, ← sq] using hasSum_mul_z _ (fun n ↦ (n : ℂ) * ((n : ℂ) - 1) * d n) z _
      hzf2 (by simp) (fun m ↦ by push_cast; ring)
  have hzf1 := hasSum_mul_z _ (fun n ↦ (n : ℂ) * d n) z _ hf1 (by simp) (fun m ↦ by push_cast; ring)
  have hcomb := (hzf2.add (hf1.mul_left c)).sub
    ((hz2f2.add (hzf1.mul_left (a + b + 1))).add (hf0.mul_left (a * b)))
  linear_combination hcomb.unique ((hasSum_zero (α := ℂ)).congr_fun fun n ↦ by
    rw [show (n : ℂ) * ((n : ℂ) + 1) * d (n + 1) * z ^ n + c * (((n : ℂ) + 1) * d (n + 1) * z ^ n) -
      ((n : ℂ) * ((n : ℂ) - 1) * d n * z ^ n + (a + b + 1) * ((n : ℂ) * d n * z ^ n) +
        a * b * (d n * z ^ n)) =
      ((c + n) * (((n : ℂ) + 1) * d (n + 1)) - (a + n) * (b + n) * d n) * z ^ n by ring,
      regGaussCoeff_recurrence a b c n, sub_self, zero_mul])

/-! ### 2. Associated Legendre Functions of the First and Second Kind -/

/-- Associated Legendre function of the first kind `P_ν^μ(z)` via `regularizedGaussHGFun`. -/
def associatedLegendreP (ν μ z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
    regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1))

/-- Unfolding identity for `Complex.associatedLegendreP`. -/
theorem associatedLegendreP_def (ν μ z : ℂ) :
    associatedLegendreP ν μ z = ((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
      regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1)) := by rfl

/-- Olver's regularized associated Legendre function of the second kind `𝐐_ν^μ(z)`. -/
def olverLegendreQ (ν μ z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * (z ^ 2 - 1) ^ (μ / 2) / ((2 : ℂ) ^ (ν + 1) * z ^ (ν + μ + 1)) *
    regularizedGaussHGFun ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2) (1 / z ^ 2)

/-- Unfolding identity for `Complex.olverLegendreQ`. -/
theorem olverLegendreQ_def (ν μ z : ℂ) : olverLegendreQ ν μ z =
    (Real.sqrt Real.pi : ℂ) * (z ^ 2 - 1) ^ (μ / 2) / ((2 : ℂ) ^ (ν + 1) * z ^ (ν + μ + 1)) *
      regularizedGaussHGFun ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2) (1 / z ^ 2) := by rfl

/-- Associated Legendre function of the second kind `Q_ν^μ(z) = e^(i π μ) Γ(ν + μ + 1) 𝐐_ν^μ(z)`. -/
def associatedLegendreQ (ν μ z : ℂ) : ℂ :=
  exp (I * Real.pi * μ) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z

/-- Unfolding identity for `Complex.associatedLegendreQ`. -/
theorem associatedLegendreQ_def (ν μ z : ℂ) : associatedLegendreQ ν μ z =
    exp (I * Real.pi * μ) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z := by rfl

/-! ### 3. Ordinary Hypergeometric Representations and Pfaff Transformation -/

private lemma add_one_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z + 1 ≠ 0 := fun h ↦ by
  have hre := congrArg re h; simp only [add_re, one_re, zero_re] at hre; linarith

private lemma norm_sub_one_div_add_one_lt_one {z : ℂ} (hz : 0 < z.re) :
    ‖(z - 1) / (z + 1)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (add_one_ne_zero_of_re_pos hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]; nlinarith

/-- `₂F₁` representation of `associatedLegendreP` at `(z - 1) / (z + 1)` when `1 - μ + n ≠ 0`. -/
theorem associatedLegendreP_eq_ordinaryHypergeometric (ν : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, 1 - μ + n ≠ 0) (z : ℂ) :
    associatedLegendreP ν μ z = (Gamma (1 - μ))⁻¹ * ((z + 1) / (z - 1)) ^ (μ / 2) *
      ((z + 1) / 2) ^ ν * ordinaryHypergeometric (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1)) := by
  rw [associatedLegendreP_def,
    regularizedGaussHGFun_eq_inv_Gamma_mul_ordinaryHypergeometric (-ν) (-ν - μ) hμ]; ring

/-- Classical `₂F₁` representation of `associatedLegendreP` at `(1 - z) / 2` on `0 < z.re` and
`‖1 - z‖ < 2` when `1 - μ + n ≠ 0` (`∀ n : ℕ`), proved via Pfaff's transformation. -/
theorem associatedLegendreP_eq_ordinaryHypergeometric_pfaff (ν : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, 1 - μ + n ≠ 0) {z : ℂ} (hz_re : 0 < z.re) (hz_dist : ‖1 - z‖ < 2) :
    associatedLegendreP ν μ z = (Gamma (1 - μ))⁻¹ * ((z + 1) / (z - 1)) ^ (μ / 2) *
      ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) ((1 - z) / 2) := by
  have hw_norm : ‖(1 - z) / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have hfrac : ((1 - z) / 2) / ((1 - z) / 2 - 1) = (z - 1) / (z + 1) := by
    rw [show (1 - z) / 2 - 1 = -(z + 1) / 2 by ring]
    field_simp [add_one_ne_zero_of_re_pos hz_re]; ring
  have hpf := ordinaryHypergeometric_pfaff_transform (-ν) (ν + 1) hμ hw_norm
    (hfrac ▸ norm_sub_one_div_add_one_lt_one hz_re)
  rw [neg_neg, show (1 : ℂ) - (1 - z) / 2 = (z + 1) / 2 by ring,
    show (1 - μ) - (ν + 1) = -ν - μ by ring, hfrac] at hpf
  rw [associatedLegendreP_eq_ordinaryHypergeometric ν hμ z, mul_assoc, hpf]

/-- Real `(1, 3)` specialization of `associatedLegendreP_eq_ordinaryHypergeometric_pfaff`. -/
theorem associatedLegendreP_ofReal_eq_ordinaryHypergeometric_pfaff (ν : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, 1 - μ + n ≠ 0) {x : ℝ} (hx₁ : 1 < x) (hx₂ : x < 3) :
    associatedLegendreP ν μ x = (Gamma (1 - μ))⁻¹ * (((x + 1) / (x - 1) : ℝ) : ℂ) ^ (μ / 2) *
      ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 - x) / 2 : ℝ) : ℂ) := by
  have hz_dist : ‖(1 : ℂ) - (x : ℂ)‖ < 2 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  simpa [ofReal_div, ofReal_add, ofReal_sub, ofReal_one, ofReal_ofNat] using
    associatedLegendreP_eq_ordinaryHypergeometric_pfaff ν hμ
      (by simpa using zero_lt_one.trans hx₁) hz_dist

/-- `₂F₁` representation of `olverLegendreQ` when `ν + 3 / 2 + n ≠ 0` (`∀ n : ℕ`). -/
theorem olverLegendreQ_eq_ordinaryHypergeometric {ν : ℂ} (μ : ℂ)
    (hν : ∀ n : ℕ, ν + (3 / 2 : ℂ) + n ≠ 0) (z : ℂ) :
    olverLegendreQ ν μ z = ((Real.sqrt Real.pi : ℂ) * (z ^ 2 - 1) ^ (μ / 2) /
      ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2) * z ^ (ν + μ + 1))) *
      ordinaryHypergeometric ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2) (1 / z ^ 2) := by
  rw [olverLegendreQ_def, regularizedGaussHGFun_eq_inv_Gamma_mul_ordinaryHypergeometric _ _ hν]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- `₂F₁` representation of `associatedLegendreQ` when `ν + 3 / 2 + n ≠ 0` (`∀ n : ℕ`). -/
theorem associatedLegendreQ_eq_ordinaryHypergeometric {ν : ℂ} (μ : ℂ)
    (hν : ∀ n : ℕ, ν + (3 / 2 : ℂ) + n ≠ 0) (z : ℂ) :
    associatedLegendreQ ν μ z =
      ((Real.sqrt Real.pi : ℂ) * exp (I * Real.pi * μ) * Gamma (ν + μ + 1) * (z ^ 2 - 1) ^ (μ / 2) /
        ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2) * z ^ (ν + μ + 1))) *
      ordinaryHypergeometric ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2) (1 / z ^ 2) := by
  rw [associatedLegendreQ_def, olverLegendreQ_eq_ordinaryHypergeometric μ hν]
  simp only [div_eq_mul_inv]; ring

/-- Upper-parameter symmetric `₂F₁` representation of `associatedLegendreQ`. -/
theorem associatedLegendreQ_eq_ordinaryHypergeometric_symm {ν : ℂ} (μ : ℂ)
    (hν : ∀ n : ℕ, ν + (3 / 2 : ℂ) + n ≠ 0) (z : ℂ) :
    associatedLegendreQ ν μ z =
      ((Real.sqrt Real.pi : ℂ) * exp (I * Real.pi * μ) * Gamma (ν + μ + 1) * (z ^ 2 - 1) ^ (μ / 2) /
        ((2 : ℂ) ^ (ν + 1) * Gamma (ν + 3 / 2) * z ^ (ν + μ + 1))) *
      ordinaryHypergeometric ((ν + μ + 1) / 2) ((ν + μ + 2) / 2) (ν + 3 / 2) (1 / z ^ 2) := by
  rw [associatedLegendreQ_eq_ordinaryHypergeometric μ hν,
    ordinaryHypergeometric_symm ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2)]

/-! ### 4. Holomorphicity on `{z : ℂ | 1 < z.re}` and Smoothness on `(1, ∞)` -/

private lemma cpow_ne_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) (y : ℂ) : x ^ y ≠ 0 :=
  (cpow_def_of_ne_zero hx y).symm ▸ exp_ne_zero _

private lemma ne_zero_of_re_gt_one {z : ℂ} (hz : 1 < z.re) :
    z ≠ 0 ∧ z - 1 ≠ 0 ∧ z + 1 ≠ 0 ∧ z ^ 2 - 1 ≠ 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
  have hz1 : z - 1 ≠ 0 := fun h ↦ by
    have hre := congrArg re h; simp only [sub_re, one_re, zero_re] at hre; linarith
  have hza : z + 1 ≠ 0 := add_one_ne_zero_of_re_pos (zero_lt_one.trans hz)
  exact ⟨hz0, hz1, hza, (show z ^ 2 - 1 = (z - 1) * (z + 1) by ring) ▸ mul_ne_zero hz1 hza⟩

private lemma add_one_div_sub_one_mem_slitPlane {z : ℂ} (hz : 1 < z.re) :
    (z + 1) / (z - 1) ∈ slitPlane := by
  left; rw [div_re, ← add_div]; refine div_pos ?_ (normSq_pos.mpr (ne_zero_of_re_gt_one hz).2.1)
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, add_zero, sub_zero]; nlinarith

private lemma add_one_div_two_mem_slitPlane {z : ℂ} (hz : 1 < z.re) : (z + 1) / 2 ∈ slitPlane :=
  Or.inl (by simp only [div_ofNat_re, add_re, one_re]; linarith)

private lemma sq_sub_one_mem_slitPlane {z : ℂ} (hz : 1 < z.re) : z ^ 2 - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : z.im = 0
  · have hre : (z ^ 2 - 1).re = z.re ^ 2 - z.im ^ 2 - 1 := by
      rw [sq]; simp only [sub_re, mul_re, one_re]; ring
    exact Or.inl (by rw [hre, him]; nlinarith)
  · have him2 : (z ^ 2 - 1).im = 2 * z.re * z.im := by
      rw [sq]; simp only [sub_im, mul_im, one_im]; ring
    exact Or.inr (him2 ▸ mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) him)

private lemma norm_one_div_sq_lt_one {z : ℂ} (hz : 1 < z.re) : ‖1 / z ^ 2‖ < 1 := by
  have hz2 : 1 < ‖z ^ 2‖ := by rw [norm_pow]; nlinarith [lt_of_lt_of_le hz (re_le_norm z)]
  rwa [norm_div, norm_one, div_lt_one (zero_lt_one.trans hz2)]

/-- `associatedLegendreP ν μ` is complex-analytic on `{z : ℂ | 1 < z.re}` for all `ν, μ : ℂ`. -/
theorem analyticOnNhd_associatedLegendreP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreP ν μ) {z : ℂ | 1 < z.re} := by
  intro z hz; rw [mem_ofPred_eq] at hz; obtain ⟨_, hz1, hza, _⟩ := ne_zero_of_re_gt_one hz
  have hq : AnalyticAt ℂ (fun w : ℂ ↦ (w + 1) / (w - 1)) z :=
    (analyticAt_id.add analyticAt_const).div (analyticAt_id.sub analyticAt_const) hz1
  have hr : AnalyticAt ℂ (fun w : ℂ ↦ (w + 1) / 2) z :=
    (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
  have hu : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) / (w + 1)) z :=
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hza
  exact ((hq.cpow analyticAt_const (add_one_div_sub_one_mem_slitPlane hz)).mul
    (hr.cpow analyticAt_const (add_one_div_two_mem_slitPlane hz))).mul
    (AnalyticAt.comp (PaperLib.Analysis.SpecialFunctions.analyticAt_regularizedGaussHGFun (-ν)
      (-ν - μ) (1 - μ)
      (norm_sub_one_div_add_one_lt_one (by linarith))) hu)

/-- `olverLegendreQ ν μ` is complex-analytic on `{z : ℂ | 1 < z.re}` for all `ν, μ : ℂ`. -/
theorem analyticOnNhd_olverLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (olverLegendreQ ν μ) {z : ℂ | 1 < z.re} := by
  intro z hz; rw [mem_ofPred_eq] at hz; obtain ⟨hz0, _, _, _⟩ := ne_zero_of_re_gt_one hz
  have hden_ne := mul_ne_zero (cpow_ne_zero_of_ne_zero two_ne_zero (ν + 1))
    (cpow_ne_zero_of_ne_zero hz0 (ν + μ + 1))
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (w ^ 2 - 1) ^ (μ / 2)) z :=
    analyticAt_const.mul (((analyticAt_id.pow 2).sub analyticAt_const).cpow analyticAt_const
      (sq_sub_one_mem_slitPlane hz))
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (ν + 1) * w ^ (ν + μ + 1)) z :=
    analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (Or.inl (show 0 < z.re by linarith)))
  have hv : AnalyticAt ℂ (fun w : ℂ ↦ 1 / w ^ 2) z :=
    analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hz0)
  exact (hnum.div hden hden_ne).mul
    (AnalyticAt.comp (PaperLib.Analysis.SpecialFunctions.analyticAt_regularizedGaussHGFun _ _ _
      (norm_one_div_sq_lt_one hz)) hv)

/-- `associatedLegendreQ ν μ` is complex-analytic on `{z : ℂ | 1 < z.re}` for all `ν, μ : ℂ`. -/
theorem analyticOnNhd_associatedLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreQ ν μ) {z : ℂ | 1 < z.re} := fun z hz ↦
  analyticAt_const.mul (analyticOnNhd_olverLegendreQ ν μ z hz)

private lemma contDiffOn_ofReal_of_analyticOnNhd {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 1 < z.re}) : ContDiffOn ℝ ∞ (fun x : ℝ ↦ f x) (Ioi 1) :=
  ((hf.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ).comp
    ofRealCLM.contDiff.contDiffOn (fun _ hx ↦ by simpa using hx)

/-- The real restriction `x ↦ associatedLegendreP ν μ x` is `C^∞` on `(1, ∞)`. -/
theorem contDiffOn_associatedLegendreP_ofReal (ν μ : ℂ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ associatedLegendreP ν μ x) (Ioi 1) :=
  contDiffOn_ofReal_of_analyticOnNhd (analyticOnNhd_associatedLegendreP ν μ)

/-- The real restriction `x ↦ olverLegendreQ ν μ x` is `C^∞` on `(1, ∞)`. -/
theorem contDiffOn_olverLegendreQ_ofReal (ν μ : ℂ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ olverLegendreQ ν μ x) (Ioi 1) :=
  contDiffOn_ofReal_of_analyticOnNhd (analyticOnNhd_olverLegendreQ ν μ)

/-- The real restriction `x ↦ associatedLegendreQ ν μ x` is `C^∞` on `(1, ∞)`. -/
theorem contDiffOn_associatedLegendreQ_ofReal (ν μ : ℂ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ associatedLegendreQ ν μ x) (Ioi 1) :=
  contDiffOn_ofReal_of_analyticOnNhd (analyticOnNhd_associatedLegendreQ ν μ)

/-! ### 5. Associated Legendre Differential Equation -/

private lemma isOpen_re_gt_one : IsOpen {z : ℂ | 1 < z.re} :=
  isOpen_lt continuous_const continuous_re

private lemma legendre_ode_of_comp_regGauss {Φ L u u' : ℂ → ℂ} {L' u'' : ℂ} (ν μ a b c M : ℂ)
    {z : ℂ} (hz : 1 < z.re) (hΦ : ∀ w : ℂ, 1 < w.re → HasDerivAt Φ (L w * Φ w) w)
    (hu : ∀ w : ℂ, 1 < w.re → HasDerivAt u (u' w) w) (hu_norm : ∀ w : ℂ, 1 < w.re → ‖u w‖ < 1)
    (hL' : HasDerivAt L L' z) (hu'' : HasDerivAt u' u'' z)
    (hc2 : (z ^ 2 - 1) * u' z ^ 2 = M * (u z * (1 - u z)))
    (hc1 : (z ^ 2 - 1) * (2 * L z * u' z + u'') + 2 * z * u' z = M * (c - (a + b + 1) * u z))
    (hc0 : (z ^ 2 - 1) * (L' + L z ^ 2) + 2 * z * L z - (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) =
      -(M * (a * b))) :
    let W := fun w : ℂ ↦ Φ w * regularizedGaussHGFun a b c (u w)
    (z ^ 2 - 1) * deriv (deriv W) z + 2 * z * deriv W z -
      (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) * W z = 0 := by
  intro W; set F := regularizedGaussHGFun a b c
  have hF1 : ∀ w : ℂ, 1 < w.re → HasDerivAt F (deriv F (u w)) (u w) := fun w hw ↦
    (deriv_regularizedGaussHGFun a b c (hu_norm w hw)).symm ▸
      hasDerivAt_regularizedGaussHGFun a b c (hu_norm w hw)
  have hW_deriv : ∀ w : ℂ, 1 < w.re →
      HasDerivAt W (Φ w * (L w * F (u w) + u' w * deriv F (u w))) w := fun w hw ↦
    ((hΦ w hw).mul ((hF1 w hw).comp w (hu w hw))).congr_deriv (by dsimp only [Function.comp]; ring)
  have hev : deriv W =ᶠ[𝓝 z] fun w ↦ Φ w * (L w * F (u w) + u' w * deriv F (u w)) := by
    filter_upwards [isOpen_re_gt_one.mem_nhds hz] with w hw; exact (hW_deriv w hw).deriv
  have hF_d2 : HasDerivAt (deriv F) (deriv (deriv F) (u z)) (u z) := by
    have hevF : deriv F =ᶠ[𝓝 (u z)]
        fun y ↦ a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show u z ∈ Metric.ball (0 : ℂ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hu_norm z hz)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy; exact deriv_regularizedGaussHGFun a b c hy
    have hdF := ((hasDerivAt_regularizedGaussHGFun (a + 1) (b + 1) (c + 1)
      (hu_norm z hz)).const_mul (a * b)).congr_of_eventuallyEq hevF
    rwa [hdF.deriv]
  have hinner : HasDerivAt (fun w ↦ L w * F (u w) + u' w * deriv F (u w))
      (L' * F (u z) + L z * (deriv F (u z) * u' z) +
        (u'' * deriv F (u z) + u' z * (deriv (deriv F) (u z) * u' z))) z :=
    (hL'.mul ((hF1 z hz).comp z (hu z hz))).add (hu''.mul (hF_d2.comp z (hu z hz)))
  have hd2 : deriv (deriv W) z = Φ z * ((L' + L z ^ 2) * F (u z) +
      (2 * L z * u' z + u'') * deriv F (u z) + u' z ^ 2 * deriv (deriv F) (u z)) := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact (((hΦ z hz).mul hinner).congr_deriv (by ring)).deriv
  rw [(hW_deriv z hz).deriv, hd2]; have hode := regularizedGaussHGFun_ode a b c (hu_norm z hz)
  linear_combination Φ z * deriv (deriv F) (u z) * hc2 + Φ z * deriv F (u z) * hc1 +
    Φ z * F (u z) * hc0 + Φ z * M * hode

private lemma hasDerivAt_prefactor_P (ν μ : ℂ) {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt (fun t : ℂ ↦ ((t + 1) / (t - 1)) ^ (μ / 2) * ((t + 1) / 2) ^ ν)
      (((ν * (w - 1) - μ) / (w ^ 2 - 1)) *
        (((w + 1) / (w - 1)) ^ (μ / 2) * ((w + 1) / 2) ^ ν)) w := by
  obtain ⟨_, hw1, hw_add, _⟩ := ne_zero_of_re_gt_one hw
  have hq_slit := add_one_div_sub_one_mem_slitPlane hw
  have hq_ne : (w + 1) / (w - 1) ≠ 0 := slitPlane_ne_zero hq_slit
  have hr_slit := add_one_div_two_mem_slitPlane hw
  have hr_ne : (w + 1) / 2 ≠ 0 := slitPlane_ne_zero hr_slit
  have hq_d : HasDerivAt (fun t : ℂ ↦ (t + 1) / (t - 1)) (-2 / (w - 1) ^ 2) w :=
    (((hasDerivAt_id' w).add_const 1).div ((hasDerivAt_id' w).sub_const 1) hw1).congr_deriv
      (by field_simp [hw1]; ring)
  have hr_d : HasDerivAt (fun t : ℂ ↦ (t + 1) / 2) (1 / 2) w := by
    simpa using ((hasDerivAt_id' w).add_const (1 : ℂ)).div_const (2 : ℂ)
  refine ((hq_d.cpow_const hq_slit).mul (hr_d.cpow_const hr_slit)).congr_deriv ?_
  rw [cpow_sub _ _ hq_ne, cpow_one, cpow_sub _ _ hr_ne, cpow_one,
    show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]; field_simp [hw1, hw_add, hq_ne, hr_ne]; ring

/-- **Complex associated Legendre ODE for `associatedLegendreP`** on `{z : ℂ | 1 < z.re}`. -/
theorem associatedLegendreP_ode (ν μ : ℂ) {z : ℂ} (hz : 1 < z.re) :
    (z ^ 2 - 1) * deriv (deriv (associatedLegendreP ν μ)) z +
      2 * z * deriv (associatedLegendreP ν μ) z -
      (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) * associatedLegendreP ν μ z = 0 := by
  obtain ⟨_, hz1, hz_add, hz2⟩ := ne_zero_of_re_gt_one hz
  have hu : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun t : ℂ ↦ (t - 1) / (t + 1)) (2 / (w + 1) ^ 2) w := fun w hw ↦ by
    have hw_add := (ne_zero_of_re_gt_one hw).2.2.1
    exact (((hasDerivAt_id' w).sub_const 1).div ((hasDerivAt_id' w).add_const 1) hw_add).congr_deriv
      (by field_simp [hw_add]; ring)
  have hL' : HasDerivAt (fun w : ℂ ↦ (ν * (w - 1) - μ) / (w ^ 2 - 1))
      ((ν * (z ^ 2 - 1) - (ν * (z - 1) - μ) * (2 * z)) / (z ^ 2 - 1) ^ 2) z := by
    have hnum : HasDerivAt (fun w : ℂ ↦ ν * (w - 1) - μ) ν z := by
      simpa using (((hasDerivAt_id' z).sub_const (1 : ℂ)).const_mul ν).sub_const μ
    exact hnum.div (by simpa using (hasDerivAt_pow 2 z).sub_const (1 : ℂ)) hz2
  have hu'' : HasDerivAt (fun w : ℂ ↦ 2 / (w + 1) ^ 2) (-4 / (z + 1) ^ 3) z :=
    ((hasDerivAt_const z (2 : ℂ)).div (((hasDerivAt_id' z).add_const (1 : ℂ)).pow 2)
      (pow_ne_zero 2 hz_add)).congr_deriv
      (by simp only [Pi.pow_apply, Nat.cast_ofNat]; field_simp [hz_add]; ring)
  have hz2_eq : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  exact legendre_ode_of_comp_regGauss ν μ (-ν) (-ν - μ) (1 - μ) (2 / (z + 1)) hz
    (fun w hw ↦ hasDerivAt_prefactor_P ν μ hw) hu
    (fun w hw ↦ norm_sub_one_div_add_one_lt_one (by linarith)) hL' hu''
    (by rw [hz2_eq]; field_simp [hz1, hz_add]; ring)
    (by rw [hz2_eq]; field_simp [hz1, hz_add]; ring)
    (by rw [hz2_eq]; field_simp [hz1, hz_add]; ring)

private lemma hasDerivAt_prefactor_Q (ν μ : ℂ) {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt
      (fun t : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (t ^ 2 - 1) ^ (μ / 2) /
        ((2 : ℂ) ^ (ν + 1) * t ^ (ν + μ + 1)))
      ((μ * w / (w ^ 2 - 1) - (ν + μ + 1) / w) *
        ((Real.sqrt Real.pi : ℂ) * (w ^ 2 - 1) ^ (μ / 2) /
          ((2 : ℂ) ^ (ν + 1) * w ^ (ν + μ + 1)))) w := by
  obtain ⟨hw_ne, _, _, hs_ne⟩ := ne_zero_of_re_gt_one hw
  have h2_ne : (2 : ℂ) ^ (ν + 1) ≠ 0 := cpow_ne_zero_of_ne_zero two_ne_zero _
  have hwp_ne : w ^ (ν + μ + 1) ≠ 0 := cpow_ne_zero_of_ne_zero hw_ne _
  have hwm_ne : w ^ (ν + μ) ≠ 0 := cpow_ne_zero_of_ne_zero hw_ne _
  have hs_d : HasDerivAt (fun t : ℂ ↦ t ^ 2 - 1) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).sub_const (1 : ℂ)
  have hnum := (hs_d.cpow_const (sq_sub_one_mem_slitPlane hw) (c := μ / 2)).const_mul
    (Real.sqrt Real.pi : ℂ)
  have hden := ((hasDerivAt_id' w).cpow_const (Or.inl (by linarith)) (c := ν + μ + 1)).const_mul
    ((2 : ℂ) ^ (ν + 1))
  refine (hnum.div hden (mul_ne_zero h2_ne hwp_ne)).congr_deriv ?_
  rw [cpow_sub _ _ hs_ne, cpow_one, add_sub_cancel_right, cpow_add _ _ hw_ne, cpow_one]
  field_simp [hw_ne, hs_ne, h2_ne, hwm_ne]

/-- **Complex associated Legendre ODE for `olverLegendreQ`** on `{z : ℂ | 1 < z.re}`. -/
theorem olverLegendreQ_ode (ν μ : ℂ) {z : ℂ} (hz : 1 < z.re) :
    (z ^ 2 - 1) * deriv (deriv (olverLegendreQ ν μ)) z +
      2 * z * deriv (olverLegendreQ ν μ) z -
      (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) * olverLegendreQ ν μ z = 0 := by
  obtain ⟨hz_ne, _, _, hz2⟩ := ne_zero_of_re_gt_one hz
  have hu : ∀ w : ℂ, 1 < w.re → HasDerivAt (fun t : ℂ ↦ 1 / t ^ 2) (-2 / w ^ 3) w := fun w hw ↦ by
    have hw_ne := (ne_zero_of_re_gt_one hw).1
    have hp2 : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
    exact ((hasDerivAt_const w (1 : ℂ)).div hp2 (pow_ne_zero 2 hw_ne)).congr_deriv
      (by field_simp [hw_ne]; ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).sub_const (1 : ℂ)
  have hL' : HasDerivAt (fun w : ℂ ↦ μ * w / (w ^ 2 - 1) - (ν + μ + 1) / w)
      (-μ * (z ^ 2 + 1) / (z ^ 2 - 1) ^ 2 + (ν + μ + 1) / z ^ 2) z :=
    ((((hasDerivAt_id' z).const_mul μ).div hd2 hz2).sub
      ((hasDerivAt_const z (ν + μ + 1)).div (hasDerivAt_id' z) hz_ne)).congr_deriv
      (by field_simp [hz2, hz_ne]; ring)
  have hp3 : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
  have hu'' : HasDerivAt (fun w : ℂ ↦ -2 / w ^ 3) (6 / z ^ 4) z :=
    ((hasDerivAt_const z (-2 : ℂ)).div hp3 (pow_ne_zero 3 hz_ne)).congr_deriv
      (by field_simp [hz_ne]; ring)
  exact legendre_ode_of_comp_regGauss ν μ ((ν + μ + 2) / 2) ((ν + μ + 1) / 2) (ν + 3 / 2)
    (4 / z ^ 2) hz (fun w hw ↦ hasDerivAt_prefactor_Q ν μ hw) hu
    (fun w hw ↦ norm_one_div_sq_lt_one hw) hL' hu''
    (by field_simp [hz_ne, hz2]; ring) (by field_simp [hz_ne, hz2]; ring)
    (by field_simp [hz_ne, hz2]; ring)

/-- **Complex associated Legendre ODE for `associatedLegendreQ`** on `{z : ℂ | 1 < z.re}`. -/
theorem associatedLegendreQ_ode (ν μ : ℂ) {z : ℂ} (hz : 1 < z.re) :
    (z ^ 2 - 1) * deriv (deriv (associatedLegendreQ ν μ)) z +
      2 * z * deriv (associatedLegendreQ ν μ) z -
      (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) * associatedLegendreQ ν μ z = 0 := by
  set K : ℂ := exp (I * Real.pi * μ) * Gamma (ν + μ + 1)
  have hfun : associatedLegendreQ ν μ = fun w ↦ K * olverLegendreQ ν μ w := rfl
  have hd1 : deriv (associatedLegendreQ ν μ) z = K * deriv (olverLegendreQ ν μ) z := by
    rw [hfun, deriv_const_mul _ (analyticOnNhd_olverLegendreQ ν μ z hz).differentiableAt]
  have hd2 : deriv (deriv (associatedLegendreQ ν μ)) z =
      K * deriv (deriv (olverLegendreQ ν μ)) z := by
    have hev : deriv (associatedLegendreQ ν μ) =ᶠ[𝓝 z]
        fun w ↦ K * deriv (olverLegendreQ ν μ) w := by
      filter_upwards [isOpen_re_gt_one.mem_nhds hz] with w hw
      rw [hfun, deriv_const_mul _ (analyticOnNhd_olverLegendreQ ν μ w hw).differentiableAt]
    rw [Filter.EventuallyEq.deriv_eq hev,
      deriv_const_mul _ ((analyticOnNhd_olverLegendreQ ν μ z hz).deriv).differentiableAt]
  rw [hd1, hd2, associatedLegendreQ_def]; linear_combination K * olverLegendreQ_ode ν μ hz

private lemma legendre_ofReal_ode (ν μ : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 1 < z.re})
    (hode : ∀ {z : ℂ}, 1 < z.re →
      (z ^ 2 - 1) * deriv (deriv f) z + 2 * z * deriv f z -
        (ν * (ν + 1) + μ ^ 2 / (z ^ 2 - 1)) * f z = 0)
    {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) ^ 2 - 1) * deriv (deriv (fun t : ℝ ↦ f t)) x +
      2 * (x : ℂ) * deriv (fun t : ℝ ↦ f t) x -
      (ν * (ν + 1) + μ ^ 2 / ((x : ℂ) ^ 2 - 1)) * f x = 0 := by
  have hd1_all : ∀ t : ℝ, 1 < t → deriv (fun s : ℝ ↦ f s) t = deriv f t := fun t ht ↦
    ((hf t (by simpa using ht)).differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hev : deriv (fun s : ℝ ↦ f s) =ᶠ[𝓝 x] fun t : ℝ ↦ deriv f t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact hd1_all t ht
  rw [hd1_all x hx, Filter.EventuallyEq.deriv_eq hev,
    (((hf x (by simpa using hx)).deriv).differentiableAt.hasDerivAt.comp_ofReal).deriv]
  exact hode (by simpa using hx)

/-- **Associated Legendre ODE for `t ↦ associatedLegendreP ν μ t`** on `(1, ∞)` for `ν, μ : ℂ`. -/
theorem associatedLegendreP_ofReal_ode (ν μ : ℂ) {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) ^ 2 - 1) * deriv (deriv (fun t : ℝ ↦ associatedLegendreP ν μ t)) x +
      2 * (x : ℂ) * deriv (fun t : ℝ ↦ associatedLegendreP ν μ t) x -
      (ν * (ν + 1) + μ ^ 2 / ((x : ℂ) ^ 2 - 1)) * associatedLegendreP ν μ x = 0 :=
  legendre_ofReal_ode ν μ (analyticOnNhd_associatedLegendreP ν μ) (associatedLegendreP_ode ν μ) hx

/-- **Associated Legendre ODE for `t ↦ olverLegendreQ ν μ t`** on `(1, ∞)` for `ν, μ : ℂ`. -/
theorem olverLegendreQ_ofReal_ode (ν μ : ℂ) {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) ^ 2 - 1) * deriv (deriv (fun t : ℝ ↦ olverLegendreQ ν μ t)) x +
      2 * (x : ℂ) * deriv (fun t : ℝ ↦ olverLegendreQ ν μ t) x -
      (ν * (ν + 1) + μ ^ 2 / ((x : ℂ) ^ 2 - 1)) * olverLegendreQ ν μ x = 0 :=
  legendre_ofReal_ode ν μ (analyticOnNhd_olverLegendreQ ν μ) (olverLegendreQ_ode ν μ) hx

/-- **Associated Legendre ODE for `t ↦ associatedLegendreQ ν μ t`** on `(1, ∞)` for `ν, μ : ℂ`. -/
theorem associatedLegendreQ_ofReal_ode (ν μ : ℂ) {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) ^ 2 - 1) * deriv (deriv (fun t : ℝ ↦ associatedLegendreQ ν μ t)) x +
      2 * (x : ℂ) * deriv (fun t : ℝ ↦ associatedLegendreQ ν μ t) x -
      (ν * (ν + 1) + μ ^ 2 / ((x : ℂ) ^ 2 - 1)) * associatedLegendreQ ν μ x = 0 :=
  legendre_ofReal_ode ν μ (analyticOnNhd_associatedLegendreQ ν μ) (associatedLegendreQ_ode ν μ) hx

/-! ### 6. Special Values and Regularization Benchmarks -/

private lemma regularizedGaussHGFun_zero_left (b c z : ℂ) :
    regularizedGaussHGFun 0 b c z = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
    simp [eval_ascPochhammer_succ_left_complex]

private lemma gamma_one_half_eq_sqrt_pi :
    Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) ∧ (Real.sqrt Real.pi : ℂ) ≠ 0 :=
  ⟨by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal,
        Real.Gamma_one_half_eq], by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'⟩

/-- At degree `ν = 0` and order `μ = 0`, `associatedLegendreP 0 0 z = 1` for all `z : ℂ`. -/
@[simp]
theorem associatedLegendreP_zero_zero (z : ℂ) : associatedLegendreP 0 0 z = 1 := by
  simp [associatedLegendreP_def, regularizedGaussHGFun_zero_left]

/-- At positive integer order `μ = 1` and degree `ν = 1`, `P_1^1(x) = √(x ^ 2 - 1)` for `x > 1`. -/
theorem associatedLegendreP_one_one {x : ℝ} (hx : 1 < x) :
    associatedLegendreP 1 1 x = Real.sqrt (x ^ 2 - 1) := by
  have hreg : ∀ w : ℂ, regularizedGaussHGFun (-1) (-2) 0 w = 2 * w := fun w ↦ by
    rw [regularizedGaussHGFun_eq_tsum, tsum_eq_sum (s := range 2)]
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      norm_num [Gamma_zero, Gamma_one, ascPochhammer_one]
    · intro n hn
      have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℂ)
        (by rw [Finset.mem_range, not_lt] at hn; omega : 1 < n)
      rw [show (-1 : ℂ) = (-(1 : ℕ) : ℂ) by norm_num, h0, zero_mul, zero_div, zero_mul]
  rw [associatedLegendreP_def, show (-1 : ℂ) - 1 = -2 by norm_num, sub_self, hreg, cpow_one]
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_add_pos : 0 < x + 1 := by linarith
  have hx_add_ne : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hx_add_pos.ne'
  have hq_nonneg : 0 ≤ (x + 1) / (x - 1) := div_nonneg hx_add_pos.le hx1_pos.le
  have hpow : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((1 : ℂ) / 2) =
      (Real.sqrt ((x + 1) / (x - 1)) : ℂ) := by
    rw [show ((x : ℂ) + 1) / ((x : ℂ) - 1) = (((x + 1) / (x - 1) : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hq_nonneg,
      Real.sqrt_eq_rpow]
  have hprod : (((x : ℂ) + 1) / 2) * (2 * (((x : ℂ) - 1) / ((x : ℂ) + 1))) =
      ((x - 1 : ℝ) : ℂ) := by push_cast; field_simp [hx_add_ne]
  rw [mul_assoc, hprod, hpow, ← ofReal_mul]; congr 1
  calc Real.sqrt ((x + 1) / (x - 1)) * (x - 1)
      = Real.sqrt (((x + 1) / (x - 1)) * (x - 1) ^ 2) := by
        rw [Real.sqrt_mul hq_nonneg, Real.sqrt_sq hx1_pos.le]
    _ = Real.sqrt (x ^ 2 - 1) := by congr 1; field_simp [hx1_pos.ne']; ring

/-- At `ν = -1` and `μ = 0` (a pole of `Γ(ν + μ + 1)`), `olverLegendreQ (-1) 0 z = 1`. -/
@[simp]
theorem olverLegendreQ_neg_one_zero (z : ℂ) : olverLegendreQ (-1) 0 z = 1 := by
  obtain ⟨hG, hpi⟩ := gamma_one_half_eq_sqrt_pi
  rw [olverLegendreQ_def, show ((-1 : ℂ) + 0 + 2) / 2 = 1 / 2 by norm_num,
    show ((-1 : ℂ) + 0 + 1) / 2 = 0 by norm_num, show (-1 : ℂ) + 3 / 2 = 1 / 2 by norm_num,
    show (-1 : ℂ) + 1 = 0 by norm_num, show (-1 : ℂ) + 0 + 1 = 0 by norm_num, zero_div,
    regularizedGaussHGFun_symm, regularizedGaussHGFun_zero_left, hG]; simp [hpi]

private lemma regGaussCoeff_one_half_three_halves (n : ℕ) :
    (ascPochhammer ℂ n).eval 1 * (ascPochhammer ℂ n).eval (1 / 2) /
      (n ! * Gamma ((3 / 2 : ℂ) + n)) = 2 / ((2 * (n : ℂ) + 1) * (Real.sqrt Real.pi : ℂ)) := by
  obtain ⟨hG_half, hpi⟩ := gamma_one_half_eq_sqrt_pi
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hodd : ∀ k : ℕ, (1 / 2 : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hk2 : (2 * k + 1 : ℕ) = 0 := by
      exact_mod_cast (show (2 : ℂ) * k + 1 = 0 by linear_combination 2 * hk)
    omega
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := fun h ↦ hodd n (by linear_combination (1 / 2 : ℂ) * h)
  have hG_poch : Gamma ((1 / 2 : ℂ) + n) =
      (ascPochhammer ℂ n).eval (1 / 2) * (Real.sqrt Real.pi : ℂ) := by
    have hdiv := Gamma_add_nat_div_Gamma_eq (1 / 2 : ℂ) (n := n) fun k hk ↦
      hodd k (by linear_combination hk)
    rwa [hG_half, div_eq_iff hpi] at hdiv
  have hp_ne : (ascPochhammer ℂ n).eval (1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    exact hodd k (by linear_combination hk)
  rw [ascPochhammer_eval_one, show (3 / 2 : ℂ) + n = ((1 / 2 : ℂ) + n) + 1 by ring,
    Gamma_add_one _ (hodd n), hG_poch, div_eq_div_iff
      (mul_ne_zero hn_ne (mul_ne_zero (hodd n) (mul_ne_zero hp_ne hpi))) (mul_ne_zero h2n1 hpi)]
  ring

/-- At `ν = 0` and `μ = 0`, `olverLegendreQ 0 0 x = (1 / 2) log ((x + 1) / (x - 1))` for `x > 1`. -/
theorem olverLegendreQ_zero_zero {x : ℝ} (hx : 1 < x) :
    olverLegendreQ 0 0 x = (2 : ℂ)⁻¹ * Real.log ((x + 1) / (x - 1)) := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  obtain ⟨_, hpi⟩ := gamma_one_half_eq_sqrt_pi
  have hinv_lt : |x⁻¹| < 1 := (abs_of_pos (inv_pos.mpr hx_pos)).symm ▸ inv_lt_one_of_one_lt₀ hx
  have hLHS : HasSum (fun n : ℕ ↦ (((2 * (n : ℝ) + 1)⁻¹ * (x⁻¹) ^ (2 * n + 1) : ℝ) : ℂ))
      (olverLegendreQ 0 0 x) := by
    rw [olverLegendreQ_def, show ((0 : ℂ) + 0 + 2) / 2 = 1 by norm_num,
      show ((0 : ℂ) + 0 + 1) / 2 = 1 / 2 by norm_num, show (0 : ℂ) + 3 / 2 = 3 / 2 by norm_num,
      zero_add, zero_add, zero_add, zero_div, cpow_zero, cpow_one, cpow_one, mul_one]
    refine ((hasSum_regularizedGaussHGFun 1 (1 / 2) (3 / 2)
      (norm_one_div_sq_lt_one (by simpa using hx))).mul_left
      ((Real.sqrt Real.pi : ℂ) / (2 * (x : ℂ)))).congr_fun fun n ↦ ?_
    rw [regGaussCoeff_one_half_three_halves n, show (1 / (x : ℂ) ^ 2) ^ n = ((x : ℂ) ^ (2 * n))⁻¹ by
      rw [one_div, inv_pow, ← pow_mul]]
    push_cast; rw [pow_succ, inv_pow]
    have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    field_simp [hpi, hx_ne, h2n1, pow_ne_zero (2 * n) hx_ne]
  have hRHS_real := (Real.hasSum_log_sub_log_of_abs_lt_one hinv_lt).mul_left (2 : ℝ)⁻¹
  rw [← Real.log_div (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)).ne',
    show (1 + x⁻¹) / (1 - x⁻¹) = (x + 1) / (x - 1) by
      field_simp [hx_pos.ne', (sub_pos.mpr hx).ne']] at hRHS_real
  exact hLHS.unique <| by
    simpa [ofReal_mul, ofReal_inv, ofReal_ofNat] using
      (hasSum_ofReal.mpr hRHS_real).congr_fun fun n ↦ by push_cast; ring

/-- At `ν = μ = 0`, `associatedLegendreQ 0 0 x = (1 / 2) log ((x + 1) / (x - 1))` for `x > 1`. -/
theorem associatedLegendreQ_zero_zero {x : ℝ} (hx : 1 < x) :
    associatedLegendreQ 0 0 x = (2 : ℂ)⁻¹ * Real.log ((x + 1) / (x - 1)) := by
  rw [associatedLegendreQ_def, mul_zero, exp_zero, zero_add, zero_add, Gamma_one, mul_one, one_mul,
    olverLegendreQ_zero_zero hx]

end Complex

end
