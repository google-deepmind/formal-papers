module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryFredholm
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreContour

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Saddle-Point Estimates for Associated Laguerre Contour Integrals

This module develops the real and complex saddle-point estimates for the circular Cauchy contour
representation of `laguerrePoly`:
* exact algebraic identities at the saddle point `z₀ = √k / (√(k + d) + √k)` (`saddle_third_deriv`,
  `saddle_sub_half`, `stirling_saddle_const_eq`),
* global Gaussian decay on the shifted circle `|z| = z₀ - c / σ` (`norm_circle_integrand_ratio_le`),
* cubic phase expansion with quartic remainder (`phase_cubic_error_le`,
  `exp_phase_eq_integrand_ratio`, `real_saddle_prefactor_le`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Elementary Analytic and Saddle-Point Helpers -/

private lemma norm_log_one_add_cubic_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖ ≤ ‖z‖ ^ 4 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 3 hz1
  have hT : Complex.logTaylor 4 z = z - z ^ 2 / 2 + z ^ 3 / 3 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [hT] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hstep : ‖z‖ ^ 4 * (1 - ‖z‖)⁻¹ / 4 ≤ ‖z‖ ^ 4 := by
    have h4 : 0 ≤ ‖z‖ ^ 4 := pow_nonneg (norm_nonneg z) 4
    nlinarith
  norm_num at h
  exact h.trans hstep

private lemma norm_log_one_sub_cubic_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z) + z + z ^ 2 / 2 + z ^ 3 / 3‖ ≤ ‖z‖ ^ 4 := by
  have h := norm_log_one_add_cubic_le (z := -z) (by simpa using hz)
  have heq : Complex.log (1 + -z) - (-z - (-z) ^ 2 / 2 + (-z) ^ 3 / 3) =
      Complex.log (1 - z) + z + z ^ 2 / 2 + z ^ 3 / 3 := by
    rw [sub_eq_add_neg]; ring_nf
  rw [heq, norm_neg] at h
  exact h

/-- Quadratic bound `|log(1 + a) - a| ≤ 2 a²` for `|a| ≤ 1 / 2`. -/
theorem abs_real_log_one_add_sub_self_le_two {a : ℝ} (ha : |a| ≤ 1 / 2) :
    |Real.log (1 + a) - a| ≤ 2 * a ^ 2 := by
  have h1 : 0 < 1 + a := by linarith [(abs_le.mp ha).1]
  have hup : Real.log (1 + a) - a ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1]
  have hlo0 : 1 - (1 + a)⁻¹ ≤ Real.log (1 + a) := Real.one_sub_inv_le_log_of_pos h1
  have h2 : 1 - (1 + a)⁻¹ - a = -(a ^ 2 / (1 + a)) := by field_simp [h1.ne']; ring
  have hfrac : a ^ 2 / (1 + a) ≤ 2 * a ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg a, (abs_le.mp ha).1]
  exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg a]⟩

private lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have htrig : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ]
    have h := Real.cos_two_mul (|θ| / 2)
    rw [show 2 * (|θ| / 2) = |θ| by ring] at h
    have hs := Real.sin_sq_add_cos_sq (|θ| / 2)
    linarith
  rw [htrig]
  have h1 : 0 ≤ |θ| / 2 := by positivity
  have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin h1 h2
  have hsq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hsimp : 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  linarith

/-- The real saddle point `z₀ = √k / (√(k + d) + √k)` of the Laguerre contour phase. -/
def saddlePt (k d : ℕ) : ℝ :=
  Real.sqrt (k : ℝ) / (Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ))

/-- Positivity of `saddlePt k d` for `1 ≤ k`. -/
theorem saddlePt_pos {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : 0 < saddlePt k d := by
  unfold saddlePt
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

private lemma one_sub_saddlePt {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    1 - saddlePt k d =
      Real.sqrt ((k + d : ℕ) : ℝ) / (Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
  unfold saddlePt
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Upper bound `saddlePt k d ≤ 1 / 2` for `1 ≤ k`. -/
theorem saddlePt_le_half {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : saddlePt k d ≤ 1 / 2 := by
  unfold saddlePt
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
  have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + d : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right k d)
  rw [div_le_div_iff₀ hden two_pos]; linarith

/-- Lower bound `1 / 2 ≤ 1 - saddlePt k d` for `1 ≤ k`. -/
theorem one_sub_saddlePt_ge_half {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    1 / 2 ≤ 1 - saddlePt k d := by linarith [saddlePt_le_half hk d]

/-- Upper bound `1 - saddlePt k d < 1` for `1 ≤ k`. -/
theorem one_sub_saddlePt_lt_one {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    1 - saddlePt k d < 1 := by linarith [saddlePt_pos hk d]

private lemma div_one_sub_saddlePt_sq {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) ^ 2 = edgeCenter k d := by
  rw [one_sub_saddlePt hk d, edgeCenter_def]
  have hkd0 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  rw [div_pow, Real.sq_sqrt hkd0.le, div_div_eq_mul_div, mul_div_cancel_left₀ _ hkd0.ne']

private lemma div_saddlePt_sq {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (k : ℝ) / (saddlePt k d) ^ 2 = edgeCenter k d := by
  unfold saddlePt; rw [edgeCenter_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_pow, Real.sq_sqrt hk0.le, div_div_eq_mul_div, mul_div_cancel_left₀ _ hk0.ne']

private lemma saddle_first_deriv {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) + (k : ℝ) / saddlePt k d = edgeCenter k d := by
  have h1 := div_one_sub_saddlePt_sq hk d
  have h2 := div_saddlePt_sq hk d
  have hz : saddlePt k d ≠ 0 := (saddlePt_pos hk d).ne'
  have h1z : 1 - saddlePt k d ≠ 0 := by linarith [one_sub_saddlePt_ge_half hk d]
  have ha : ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) = (1 - saddlePt k d) * edgeCenter k d := by
    rw [← h1, sq]; field_simp [h1z]
  have hb : (k : ℝ) / saddlePt k d = saddlePt k d * edgeCenter k d := by
    rw [← h2, sq]; field_simp [hz]
  rw [ha, hb]; ring

private lemma saddle_mul_one_sub {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    saddlePt k d * (1 - saddlePt k d) = laguerreRecCoeff d k / edgeCenter k d := by
  rw [one_sub_saddlePt hk d, saddlePt, laguerreRecCoeff_def, edgeCenter_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd0 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  rw [div_mul_div_comm, ← Real.sqrt_mul hk0.le, sq]

/-- Third derivative identity `(k + d) / (1 - z₀)³ + k / z₀³ = σ³` at the saddle point. -/
theorem saddle_third_deriv {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) ^ 3 + (k : ℝ) / (saddlePt k d) ^ 3 =
      (edgeScale k d) ^ 3 := by
  have h1 := div_one_sub_saddlePt_sq hk d
  have h2 := div_saddlePt_sq hk d
  have hprod := saddle_mul_one_sub hk d
  have hcube := edgeScale_cube_mul_recCoeff (d := d) hk
  have hz : saddlePt k d ≠ 0 := (saddlePt_pos hk d).ne'
  have h1z : 1 - saddlePt k d ≠ 0 := by linarith [one_sub_saddlePt_ge_half hk d]
  have hrec : laguerreRecCoeff d k ≠ 0 := (laguerreRecCoeff_pos hk).ne'
  have hmu : edgeCenter k d ≠ 0 := (edgeCenter_pos (d := d) hk).ne'
  have hlhs : ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) ^ 3 + (k : ℝ) / (saddlePt k d) ^ 3 =
      edgeCenter k d / (saddlePt k d * (1 - saddlePt k d)) := by
    rw [show (1 - saddlePt k d) ^ 3 = (1 - saddlePt k d) ^ 2 * (1 - saddlePt k d) by ring,
      show (saddlePt k d) ^ 3 = (saddlePt k d) ^ 2 * saddlePt k d by ring,
      ← div_div, ← div_div, h1, h2]
    field_simp [hz, h1z]; ring
  rw [hlhs, hprod, div_div_eq_mul_div, ← sq, ← hcube, mul_div_cancel_left₀ _ hrec]

/-- Exact identity `z₀ - 1 / 2 = -d / (2 μ)` at the saddle point. -/
theorem saddle_sub_half {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    saddlePt k d - 1 / 2 = -((d : ℝ) / (2 * edgeCenter k d)) := by
  unfold saddlePt; rw [edgeCenter_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd0 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  have hden : Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≠ 0 := by positivity
  have hdiff : (Real.sqrt ((k + d : ℕ) : ℝ) + Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k + d : ℕ) : ℝ) - Real.sqrt (k : ℝ)) = (d : ℝ) := by
    calc _ = (Real.sqrt ((k + d : ℕ) : ℝ)) ^ 2 - (Real.sqrt (k : ℝ)) ^ 2 := by ring
      _ = ((k + d : ℕ) : ℝ) - (k : ℝ) := by rw [Real.sq_sqrt hkd0.le, Real.sq_sqrt hk0.le]
      _ = (d : ℝ) := by push_cast; ring
  field_simp [hden]
  linear_combination -hdiff

/-- Global maximum of `x^(d/2) exp((z₀ - 1/2) x)` at `x = edgeCenter k d`. -/
theorem saddle_x_weight_le {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((d : ℝ) / 2) * Real.exp ((saddlePt k d - 1 / 2) * x) ≤
      (edgeCenter k d) ^ ((d : ℝ) / 2) * Real.exp ((saddlePt k d - 1 / 2) * edgeCenter k d) := by
  have hmu : 0 < edgeCenter k d := edgeCenter_pos hk
  rw [saddle_sub_half hk d]
  have hdiv : (x / edgeCenter k d) ^ ((d : ℝ) / 2) *
      Real.exp (-((d : ℝ) / 2) * (x / edgeCenter k d - 1)) ≤ 1 := by
    have hy : x / edgeCenter k d ≤ Real.exp (x / edgeCenter k d - 1) := by
      linarith [Real.add_one_le_exp (x / edgeCenter k d - 1)]
    have hy1 : (x / edgeCenter k d) * Real.exp (-(x / edgeCenter k d - 1)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hy
    have hpow : ((x / edgeCenter k d) * Real.exp (-(x / edgeCenter k d - 1))) ^ ((d : ℝ) / 2) ≤
        1 ^ ((d : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hy1 (by positivity)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.exp_mul] at hpow
    convert hpow using 2; congr 1; ring
  have hfac : 0 ≤ (edgeCenter k d) ^ ((d : ℝ) / 2) *
      Real.exp (-((d : ℝ) / (2 * edgeCenter k d)) * edgeCenter k d) :=
    mul_nonneg (Real.rpow_nonneg hmu.le _) (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hdiv hfac
  rw [one_mul] at hmul
  refine le_trans (le_of_eq ?_) hmul
  rw [Real.div_rpow hx.le hmu.le]
  have hrp : (edgeCenter k d) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hmu _).ne'
  calc x ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / (2 * edgeCenter k d)) * x)
      = x ^ ((d : ℝ) / 2) * (Real.exp (-((d : ℝ) / 2) * (x / edgeCenter k d - 1)) *
          Real.exp (-((d : ℝ) / (2 * edgeCenter k d)) * edgeCenter k d)) := by
            rw [← Real.exp_add]; congr 2; field_simp [hmu.ne']; ring
    _ = (x ^ ((d : ℝ) / 2) / (edgeCenter k d) ^ ((d : ℝ) / 2) * (edgeCenter k d) ^ ((d : ℝ) / 2)) *
          (Real.exp (-((d : ℝ) / 2) * (x / edgeCenter k d - 1)) *
            Real.exp (-((d : ℝ) / (2 * edgeCenter k d)) * edgeCenter k d)) := by
              rw [div_mul_cancel₀ _ hrp]
    _ = _ := by ring

/-- Exact Stirling-sequence identity for the saddle-point prefactor. -/
theorem stirling_saddle_const_eq {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (edgeCenter k d / edgeScale k d) ^ (1 / 2 : ℝ) *
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
      (edgeCenter k d) ^ ((d : ℝ) / 2) *
      Real.exp ((saddlePt k d - 1 / 2) * edgeCenter k d) *
      (1 - saddlePt k d) ^ (k + d) * (saddlePt k d) ^ (-(k : ℤ)) *
      (edgeScale k d * saddlePt k d)⁻¹ =
    Real.sqrt (Stirling.stirlingSeq k / Stirling.stirlingSeq (k + d)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd0 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  have hmu : 0 < edgeCenter k d := edgeCenter_pos hk
  have hsig : 0 < edgeScale k d := edgeScale_pos hk
  have hz : 0 < saddlePt k d := saddlePt_pos hk d
  have h1z : 0 < 1 - saddlePt k d := by linarith [one_sub_saddlePt_ge_half hk d]
  have hrec : 0 < laguerreRecCoeff d k := laguerreRecCoeff_pos hk
  have hsk : 0 < Stirling.stirlingSeq k := by
    cases k with
    | zero => omega
    | succ m => exact Stirling.stirlingSeq'_pos m
  have hskd : 0 < Stirling.stirlingSeq (k + d) := by
    have : 1 ≤ k + d := by omega
    rw [show k + d = (k + d - 1) + 1 by omega]
    exact Stirling.stirlingSeq'_pos (k + d - 1)
  have hfk : (k.factorial : ℝ) =
      Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    rw [Stirling.stirlingSeq]; field_simp [(by positivity : Real.sqrt (2 * (k : ℝ)) ≠ 0),
      (pow_ne_zero k (div_ne_zero hk0.ne' (Real.exp_ne_zero 1)))]
  have hfkd : ((k + d).factorial : ℝ) =
      Stirling.stirlingSeq (k + d) * Real.sqrt (2 * ((k + d : ℕ) : ℝ)) *
        (((k + d : ℕ) : ℝ) / Real.exp 1) ^ (k + d) := by
    rw [Stirling.stirlingSeq]; field_simp [(by positivity : Real.sqrt (2 * ((k + d : ℕ) : ℝ)) ≠ 0),
      (pow_ne_zero (k + d) (div_ne_zero hkd0.ne' (Real.exp_ne_zero 1)))]
  -- Square both sides (both are positive)!
  have hL_pos : 0 ≤ (edgeCenter k d / edgeScale k d) ^ (1 / 2 : ℝ) *
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
      (edgeCenter k d) ^ ((d : ℝ) / 2) *
      Real.exp ((saddlePt k d - 1 / 2) * edgeCenter k d) *
      (1 - saddlePt k d) ^ (k + d) * (saddlePt k d) ^ (-(k : ℤ)) *
      (edgeScale k d * saddlePt k d)⁻¹ := by
    have hzpow : 0 ≤ (saddlePt k d) ^ (-(k : ℤ)) := zpow_nonneg hz.le _
    positivity
  have hR_pos : 0 ≤ Real.sqrt (Stirling.stirlingSeq k / Stirling.stirlingSeq (k + d)) :=
    Real.sqrt_nonneg _
  refine (sq_eq_sq₀ hL_pos hR_pos).mp ?_
  rw [Real.sq_sqrt (by positivity)]
  have hrp1 : ((edgeCenter k d / edgeScale k d) ^ (1 / 2 : ℝ)) ^ 2 =
      edgeCenter k d / edgeScale k d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hrp2 : ((edgeCenter k d) ^ ((d : ℝ) / 2)) ^ 2 = (edgeCenter k d) ^ d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hmu.le,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hfac_nn : 0 ≤ (k.factorial : ℝ) / ((k + d).factorial : ℝ) := by positivity
  simp only [mul_pow, hrp1, hrp2, Real.sq_sqrt hfac_nn]
  rw [hfk, hfkd]
  -- Simplify (1 - z₀)^(2(k+d)) and z₀^(-2k) using div_one_sub_saddlePt_sq and div_saddlePt_sq!
  have h1z_sq : (1 - saddlePt k d) ^ 2 = ((k + d : ℕ) : ℝ) / edgeCenter k d := by
    have h := div_one_sub_saddlePt_sq hk d
    field_simp [hmu.ne', h1z.ne'] at h ⊢; linarith
  have hz_sq : (saddlePt k d) ^ 2 = (k : ℝ) / edgeCenter k d := by
    have h := div_saddlePt_sq hk d
    field_simp [hmu.ne', hz.ne'] at h ⊢; linarith
  have hpow1 : ((1 - saddlePt k d) ^ (k + d)) ^ 2 =
      (((k + d : ℕ) : ℝ) / edgeCenter k d) ^ (k + d) := by
    rw [← pow_mul, mul_comm, pow_mul, h1z_sq]
  have hpow2 : ((saddlePt k d) ^ (-(k : ℤ))) ^ 2 =
      ((edgeCenter k d) / (k : ℝ)) ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, hz_sq, ← inv_pow, inv_div]
  have hexp2 : (Real.exp ((saddlePt k d - 1 / 2) * edgeCenter k d)) ^ 2 =
      ((Real.exp 1) ^ d)⁻¹ := by
    rw [saddle_sub_half hk d, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1; field_simp [hmu.ne']; ring
  have hsig_cube : (edgeScale k d) ^ 3 = (edgeCenter k d) ^ 2 / laguerreRecCoeff d k := by
    have h := edgeScale_cube_mul_recCoeff (d := d) hk
    field_simp [hrec.ne'] at h ⊢; linarith
  have hsqrt_rat : Real.sqrt (2 * (k : ℝ)) / Real.sqrt (2 * ((k + d : ℕ) : ℝ)) =
      (k : ℝ) / laguerreRecCoeff d k := by
    rw [laguerreRecCoeff_def, Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr two_pos).ne', Real.sqrt_mul hk0.le]
    have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
    have hsqkd : Real.sqrt ((k + d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkd0).ne'
    field_simp [hsqk, hsqkd]
    exact Real.sq_sqrt hk0.le
  rw [hpow1, hpow2, hexp2, div_pow, div_pow, div_pow, div_pow, pow_add (edgeCenter k d),
    pow_add (Real.exp 1), inv_pow, mul_pow, hz_sq]
  have he1 : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero k (Real.exp_ne_zero 1)
  have he2 : (Real.exp 1) ^ d ≠ 0 := pow_ne_zero d (Real.exp_ne_zero 1)
  have hpk : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk0.ne'
  have hpkd : ((k + d : ℕ) : ℝ) ^ (k + d) ≠ 0 := pow_ne_zero (k + d) hkd0.ne'
  have hpmu1 : (edgeCenter k d) ^ k ≠ 0 := pow_ne_zero k hmu.ne'
  have hpmu2 : (edgeCenter k d) ^ d ≠ 0 := pow_ne_zero d hmu.ne'
  have hsq2k : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have hsq2kd : Real.sqrt (2 * ((k + d : ℕ) : ℝ)) ≠ 0 := by positivity
  have hcancel :
      edgeCenter k d / edgeScale k d *
        (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) ^ k / (Real.exp 1) ^ k) /
          (Stirling.stirlingSeq (k + d) * Real.sqrt (2 * ((k + d : ℕ) : ℝ)) *
            (((k + d : ℕ) : ℝ) ^ (k + d) / ((Real.exp 1) ^ k * (Real.exp 1) ^ d)))) *
        (edgeCenter k d) ^ d * ((Real.exp 1) ^ d)⁻¹ *
        (((k + d : ℕ) : ℝ) ^ (k + d) / ((edgeCenter k d) ^ k * (edgeCenter k d) ^ d)) *
        ((edgeCenter k d) ^ k / (k : ℝ) ^ k) *
        ((edgeScale k d) ^ 2 * ((k : ℝ) / edgeCenter k d))⁻¹ =
      (Stirling.stirlingSeq k / Stirling.stirlingSeq (k + d)) *
        (Real.sqrt (2 * (k : ℝ)) / Real.sqrt (2 * ((k + d : ℕ) : ℝ))) *
        ((edgeCenter k d) ^ 2 / ((edgeScale k d) ^ 3 * (k : ℝ))) := by
    field_simp [hmu.ne', hsig.ne', hskd.ne', hk0.ne', hsq2kd, he1, he2, hpk, hpkd, hpmu1, hpmu2]
  rw [hcancel, hsqrt_rat, hsig_cube]
  field_simp [hrec.ne', hmu.ne', hk0.ne']

/-- Uniform upper bound on `√(stirlingSeq k / stirlingSeq (k + d))`. -/
theorem stirling_ratio_le_const {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    Real.sqrt (Stirling.stirlingSeq k / Stirling.stirlingSeq (k + d)) ≤
      Real.sqrt (Stirling.stirlingSeq 1 / Real.sqrt Real.pi) := by
  have hkd' : k + d ≠ 0 := by omega
  have hlo : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (k + d) :=
    Stirling.sqrt_pi_le_stirlingSeq hkd'
  have hhi : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ k - 1 by omega)
    simpa [Function.comp_def, show k - 1 + 1 = k by omega] using h
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ Stirling.stirlingSeq 1 := (Stirling.stirlingSeq'_pos 0).le
  exact div_le_div₀ h1 hhi (Real.sqrt_pos.mpr Real.pi_pos) hlo

/-! ### Asymptotic Rates of `edgeCenter`, `edgeScale`, and `saddlePt` -/

private lemma edgeScale_ge_rpow {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (k : ℝ) ^ (1 / 3 : ℝ) ≤ edgeScale k d := by
  have hcube := saddle_third_deriv hk d
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hz : 0 < saddlePt k d := saddlePt_pos hk d
  have hz1 : saddlePt k d ≤ 1 := (saddlePt_le_half hk d).trans (by norm_num)
  have h1z : 0 < 1 - saddlePt k d := by linarith [one_sub_saddlePt_ge_half hk d]
  have hle : (k : ℝ) ≤ (edgeScale k d) ^ 3 := by
    have h1 : 0 ≤ ((k + d : ℕ) : ℝ) / (1 - saddlePt k d) ^ 3 := by positivity
    have h2 : (k : ℝ) ≤ (k : ℝ) / (saddlePt k d) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hz 3)]
      have : (saddlePt k d) ^ 3 ≤ 1 := pow_le_one₀ hz.le hz1
      nlinarith
    linarith
  have hrp := Real.rpow_le_rpow hk0.le hle (by positivity : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (edgeScale k d) 3, ← Real.rpow_mul (edgeScale_pos (d := d) hk).le] at hrp
  simpa using hrp

/-- `edgeScale (k n) (d n)` tends to `+∞` whenever `k n → ∞`. -/
theorem tendsto_edgeScale_atTop {k d : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ edgeScale (k n) (d n)) atTop atTop := by
  have h1 : Tendsto (fun n ↦ ((k n : ℝ) ^ (1 / 3 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp hk)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
  exact edgeScale_ge_rpow hn (d n)

private lemma edgeScale_sq_div_edgeCenter_le {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (edgeScale k d) ^ 2 / edgeCenter k d ≤ 2 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd0 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  rw [edgeScale_def, edgeCenter_def, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  have hle : ((k + d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hk0
      (show (k : ℝ) ≤ ((k + d : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right k d)
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / 3 * (2 : ℕ))
  rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hk0.le] at hpow
  have h2 : (2 : ℝ) ^ (1 / 3 * ((2 : ℕ) : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 3 * ((2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hexp : -(1 / 2 : ℝ) * (1 / 3 * ((2 : ℕ) : ℝ)) = -(1 / 3 : ℝ) := by norm_num
  rw [hexp] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- `edgeScale (k n) (d n)² / edgeCenter (k n) (d n) → 0` whenever `k n → ∞`. -/
theorem tendsto_edgeScale_sq_div_edgeCenter {k d : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ (edgeScale (k n) (d n)) ^ 2 / edgeCenter (k n) (d n)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun n ↦ 2 * ((k n : ℝ) ^ (-(1 / 3 : ℝ))))
      atTop (nhds 0) by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp hk) |>.const_mul 2)
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (sq_nonneg _) (edgeCenter_pos (d := d n) hn).le
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    exact edgeScale_sq_div_edgeCenter_le hn (d n)

/-- `edgeScale (k n) (d n) / edgeCenter (k n) (d n)` tends to `0` whenever `k n → ∞`. -/
theorem tendsto_edgeScale_div_edgeCenter {k d : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ edgeScale (k n) (d n) / edgeCenter (k n) (d n)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_edgeScale_sq_div_edgeCenter (d := d) hk)
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (edgeScale_pos (d := d n) hn).le (edgeCenter_pos (d := d n) hn).le
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    have hs1 : 1 ≤ edgeScale (k n) (d n) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := (Real.one_rpow _).symm
        _ ≤ (k n : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow zero_le_one (by exact_mod_cast hn) (by positivity)
        _ ≤ edgeScale (k n) (d n) := edgeScale_ge_rpow hn (d n)
    have hmu : 0 < edgeCenter (k n) (d n) := edgeCenter_pos hn
    rw [div_le_div_iff_of_pos_right hmu]
    nlinarith [edgeScale_pos (d := d n) hn]

/-- Convergence of `saddlePt (k n) (d n)` to `√γ / (1 + √γ)`. -/
theorem tendsto_saddlePt {k d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n ↦ (k n : ℝ) / ((k n + d n : ℕ) : ℝ)) atTop (nhds γ)) :
    Tendsto (fun n ↦ saddlePt (k n) (d n)) atTop (nhds (Real.sqrt γ / (1 + Real.sqrt γ))) := by
  have hsq : Tendsto (fun n ↦ Real.sqrt ((k n : ℝ) / ((k n + d n : ℕ) : ℝ)))
      atTop (nhds (Real.sqrt γ)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hden : 1 + Real.sqrt γ ≠ 0 := by positivity
  have hq := hsq.div (tendsto_const_nhds.add hsq) hden
  refine hq.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
  have hkd0 : (0 : ℝ) < ((k n + d n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k n + d n)
  have hsqkd : Real.sqrt ((k n + d n : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkd0).ne'
  dsimp only [Pi.div_apply, Pi.add_apply, saddlePt]
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp [hsqkd]

/-! ### Global Gaussian Bound on the Shifted Circle `|z| = z₀ - c / σ` -/

/-- Global Gaussian upper bound for the Laguerre contour integrand on `|z| = z₀ - c / σ`. -/
theorem norm_circle_integrand_ratio_le {k d : ℕ} (hk : 1 ≤ k) {c s₀ u θ : ℝ}
    (hc : 0 < c) (hu : s₀ ≤ u) (hθ : |θ| ≤ Real.pi)
    (hr_lo : saddlePt k d / 2 ≤ saddlePt k d - c / edgeScale k d)
    (hdelta : c / (edgeScale k d * (1 - saddlePt k d)) ≤ 1)
    (hs0_small : edgeScale k d * |s₀| ≤
      c * edgeCenter k d / (4 * edgeScale k d * (1 - saddlePt k d))) :
    let z₀ := saddlePt k d
    let μ := edgeCenter k d
    let σ := edgeScale k d
    let r := z₀ - c / σ
    let x := μ + σ * u
    ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
      ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
      Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ /
    ((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r)) ≤
      Real.exp (-(c / (4 * Real.pi ^ 2)) * (σ * z₀ * θ) ^ 2) := by
  intro z₀ μ σ r x
  have hz0 : 0 < z₀ := saddlePt_pos hk d
  have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hk d]
  have hsig : 0 < σ := edgeScale_pos hk
  have hmu : 0 < μ := edgeCenter_pos hk
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr_lo
  have hr_lt : r < z₀ := by dsimp only [r]; linarith [div_pos hc hsig]
  have h1r_pos : 0 < 1 - r := by linarith [one_sub_saddlePt_ge_half hk d]
  have hnorm_e : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hnorm_1 : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, mul_comm Complex.I (θ : ℂ),
      zero_mul, sub_zero, zero_sub, add_zero, neg_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hnorm_exp : ‖Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ =
      Real.exp (x * r * Real.cos θ) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show (x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ) =
        ((x * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have hnorm_pow : ‖((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ))‖ = r ^ (-(k : ℤ)) := by
    rw [norm_zpow, norm_mul, Complex.norm_of_nonneg hr_pos.le, hnorm_e, mul_one]
  -- Simplify LHS to exp(g(1 - cos θ))
  set s : ℝ := 1 - Real.cos θ
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith [Real.cos_le_one θ]
  have hpos_sq : 0 < (1 - r) ^ 2 + 2 * r * s := by positivity
  have hnorm_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ := by
    have hsq : 0 < ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 := by
      rw [hnorm_1]; exact hpos_sq
    refine lt_of_le_of_ne (norm_nonneg _) (fun h ↦ ?_)
    rw [← h, zero_pow two_ne_zero] at hsq; exact lt_irrefl 0 hsq
  have hratio_eq :
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
        ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
        Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ /
      ((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r)) =
      Real.exp ((((k + d : ℕ) : ℝ) / 2) * Real.log (1 + 2 * r / (1 - r) ^ 2 * s) - x * r * s) := by
    rw [norm_mul, norm_mul, norm_pow, hnorm_pow, hnorm_exp]
    have hrk : r ^ (-(k : ℤ)) ≠ 0 := (zpow_pos hr_pos _).ne'
    have h1rk : (1 - r) ^ (k + d) ≠ 0 := (pow_pos h1r_pos _).ne'
    have hrat_pow :
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (k + d) / (1 - r) ^ (k + d) =
        Real.exp ((((k + d : ℕ) : ℝ) / 2) * Real.log (1 + 2 * r / (1 - r) ^ 2 * s)) := by
      have hsq_eq : (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ / (1 - r)) ^ 2 =
          1 + 2 * r / (1 - r) ^ 2 * s := by
        rw [div_pow, hnorm_1]; field_simp [h1r_pos.ne']
      rw [← div_pow, ← Real.rpow_natCast,
        ← Real.exp_log (div_pos hnorm_pos h1r_pos), ← Real.exp_mul]
      congr 1
      have hlog2 : 2 * Real.log (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ / (1 - r)) =
          Real.log (1 + 2 * r / (1 - r) ^ 2 * s) := by
        rw [← hsq_eq, Real.log_pow]; norm_num
      rw [← hlog2]; ring
    have hexp_rat : Real.exp (x * r * Real.cos θ) / Real.exp (x * r) = Real.exp (-(x * r * s)) := by
      rw [← Real.exp_sub]; congr 1; dsimp only [s]; ring
    calc ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (k + d) * r ^ (-(k : ℤ)) *
          Real.exp (x * r * Real.cos θ) /
          ((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r))
        = (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (k + d) / (1 - r) ^ (k + d)) *
          (Real.exp (x * r * Real.cos θ) / Real.exp (x * r)) := by
            field_simp [hrk, h1rk, (Real.exp_pos _).ne']
      _ = Real.exp _ * Real.exp _ := by rw [hrat_pow, hexp_rat]
      _ = _ := by rw [← Real.exp_add]; congr 1
  rw [hratio_eq]
  apply Real.exp_le_exp.mpr
  -- Step 1: log(1 + y) ≤ y
  have hlog_le : Real.log (1 + 2 * r / (1 - r) ^ 2 * s) ≤ 2 * r / (1 - r) ^ 2 * s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * r / (1 - r) ^ 2 * s by positivity)
    linarith
  have hstep1 : (((k + d : ℕ) : ℝ) / 2) * Real.log (1 + 2 * r / (1 - r) ^ 2 * s) - x * r * s ≤
      r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) * s := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ ((k + d : ℕ) : ℝ) / 2)
    have hrw : (((k + d : ℕ) : ℝ) / 2) * (2 * r / (1 - r) ^ 2 * s) - x * r * s =
        r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) * s := by ring
    linarith
  -- Step 2: (k+d)/(1-r)^2 - μ ≤ -c * μ / (2 * σ * (1 - z₀))
  set δ : ℝ := c / (σ * (1 - z₀))
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have h1r_eq : 1 - r = (1 - z₀) * (1 + δ) := by
    dsimp only [r, δ]; field_simp [hsig.ne', h1z0.ne']; ring
  have hdiff_mu : ((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - μ ≤ -c * μ / (2 * σ * (1 - z₀)) := by
    rw [h1r_eq, mul_pow, ← div_div, div_one_sub_saddlePt_sq hk d]
    have h1 : μ / (1 + δ) ^ 2 - μ = -μ * (δ * (2 + δ) / (1 + δ) ^ 2) := by
      field_simp [(by positivity : (1 + δ) ^ 2 ≠ 0)]; ring
    have h2 : δ / 2 ≤ δ * (2 + δ) / (1 + δ) ^ 2 := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      have hδ1 : δ ≤ 1 := hdelta
      have hquad : (1 + δ) ^ 2 ≤ 2 * (2 + δ) := by
        have hsq : δ ^ 2 ≤ 1 := by
          calc δ ^ 2 = δ * δ := sq δ
            _ ≤ 1 * 1 := mul_le_mul hδ1 hδ1 hδ0.le zero_le_one
            _ = 1 := one_mul 1
        linarith
      have hmul := mul_le_mul_of_nonneg_left hquad hδ0.le
      linarith
    have h3 : μ * (δ / 2) = c * μ / (2 * σ * (1 - z₀)) := by
      dsimp only [δ]; field_simp [hsig.ne', h1z0.ne']
    rw [h1]
    have h4 : μ * (δ / 2) ≤ μ * (δ * (2 + δ) / (1 + δ) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hmu.le
    rw [h3] at h4
    have hneg_eq : -c * μ / (2 * σ * (1 - z₀)) = -(c * μ / (2 * σ * (1 - z₀))) := by ring
    linarith
  -- Step 3: (k+d)/(1-r)^2 - x ≤ -c * μ / (4 * σ * (1 - z₀))
  have hdiff_x : ((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x ≤ -c * μ / (4 * σ * (1 - z₀)) := by
    have hxu : -σ * u ≤ σ * |s₀| := by
      have : -s₀ ≤ |s₀| := neg_le_abs s₀
      nlinarith [hsig]
    have harith : -c * μ / (2 * σ * (1 - z₀)) + c * μ / (4 * σ * (1 - z₀)) =
        -c * μ / (4 * σ * (1 - z₀)) := by field_simp [hsig.ne', h1z0.ne']; ring
    have hs0' : σ * |s₀| ≤ c * μ / (4 * σ * (1 - z₀)) := hs0_small
    dsimp only [x]
    linarith [hdiff_mu, hs0', hxu, harith]
  -- Step 4: combine with r ≥ z₀ / 2, s ≥ (2/π^2) θ^2, and μ / (σ^3 z₀ (1-z₀)) = 1!
  have hs_ge : (2 / Real.pi ^ 2) * θ ^ 2 ≤ s := one_sub_cos_ge_sq hθ
  have hneg : r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) ≤
      -(c * μ * z₀ / (8 * σ * (1 - z₀))) := by
    have h1 : r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) ≤
        r * (-c * μ / (4 * σ * (1 - z₀))) :=
      mul_le_mul_of_nonneg_left hdiff_x hr_pos.le
    have h2 : r * (-c * μ / (4 * σ * (1 - z₀))) ≤
        (z₀ / 2) * (-c * μ / (4 * σ * (1 - z₀))) := by
      have hneg_rhs : -c * μ / (4 * σ * (1 - z₀)) ≤ 0 := by
        rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity)
      exact mul_le_mul_of_nonpos_right hr_lo hneg_rhs
    have h3 : (z₀ / 2) * (-c * μ / (4 * σ * (1 - z₀))) =
        -(c * μ * z₀ / (8 * σ * (1 - z₀))) := by field_simp [hsig.ne', h1z0.ne']; ring
    linarith
  have hstep2 : r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) * s ≤
      -(c * μ * z₀ / (8 * σ * (1 - z₀))) * ((2 / Real.pi ^ 2) * θ ^ 2) := by
    calc r * (((k + d : ℕ) : ℝ) / (1 - r) ^ 2 - x) * s
        ≤ -(c * μ * z₀ / (8 * σ * (1 - z₀))) * s := mul_le_mul_of_nonneg_right hneg hs0
      _ ≤ -(c * μ * z₀ / (8 * σ * (1 - z₀))) * ((2 / Real.pi ^ 2) * θ ^ 2) :=
          mul_le_mul_of_nonpos_left hs_ge (neg_nonpos.mpr (by positivity))
  have hident : c * μ * z₀ / (8 * σ * (1 - z₀)) * (2 / Real.pi ^ 2 * θ ^ 2) =
      c / (4 * Real.pi ^ 2) * (σ * z₀ * θ) ^ 2 := by
    have hprod := saddle_mul_one_sub hk d
    have hcube := edgeScale_cube_mul_recCoeff (d := d) hk
    have hmu_eq : μ / (σ * (1 - z₀)) = σ ^ 2 * z₀ := by
      have h1 : σ ^ 3 * (z₀ * (1 - z₀)) = μ := by
        calc σ ^ 3 * (z₀ * (1 - z₀)) = σ ^ 3 * (laguerreRecCoeff d k / μ) := by rw [hprod]
          _ = (laguerreRecCoeff d k * σ ^ 3) / μ := by ring
          _ = μ ^ 2 / μ := by rw [hcube]
          _ = μ := by field_simp [hmu.ne']
      field_simp [hsig.ne', h1z0.ne']
      linear_combination -h1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc c * μ * z₀ / (8 * σ * (1 - z₀)) * (2 / Real.pi ^ 2 * θ ^ 2)
        = c * (μ / (σ * (1 - z₀))) * z₀ / (4 * Real.pi ^ 2) * θ ^ 2 := by
            field_simp [hsig.ne', h1z0.ne', hpi]; ring
      _ = c * (σ ^ 2 * z₀) * z₀ / (4 * Real.pi ^ 2) * θ ^ 2 := by rw [hmu_eq]
      _ = c / (4 * Real.pi ^ 2) * (σ * z₀ * θ) ^ 2 := by ring
  linarith

/-! ### Phase Expansion at `z = r * exp(I * θ)` Near `z₀` -/

/-- Quartic error bound for the cubic expansion of the Laguerre saddle-point phase. -/
theorem phase_cubic_error_le {k d : ℕ} (hk : 1 ≤ k) {x : ℝ} {z : ℂ}
    (h1 : ‖(z - (saddlePt k d : ℂ)) / ((1 - saddlePt k d : ℝ) : ℂ)‖ ≤ 1 / 2)
    (h2 : ‖(z - (saddlePt k d : ℂ)) / (saddlePt k d : ℂ)‖ ≤ 1 / 2) :
    let z₀ := saddlePt k d
    let μ := edgeCenter k d
    let σ := edgeScale k d
    let Δ : ℂ := z - (z₀ : ℂ)
    let Ψ : ℂ := ((k + d : ℕ) : ℂ) * Complex.log (1 - Δ / ((1 - z₀ : ℝ) : ℂ)) -
      (k : ℂ) * Complex.log (1 + Δ / (z₀ : ℂ)) + (x : ℂ) * Δ
    ‖Ψ - (((x - μ : ℝ) : ℂ) * Δ - ((σ ^ 3 / 3 : ℝ) : ℂ) * Δ ^ 3)‖ ≤
      ((k + d : ℕ) : ℝ) * ‖Δ / ((1 - z₀ : ℝ) : ℂ)‖ ^ 4 +
      (k : ℝ) * ‖Δ / (z₀ : ℂ)‖ ^ 4 := by
  intro z₀ μ σ Δ Ψ
  have hz0 : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (saddlePt_pos hk d).ne'
  have h1z0 : ((1 - z₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [one_sub_saddlePt_ge_half hk d])
  have hfd : (((k + d : ℕ) : ℂ) / ((1 - z₀ : ℝ) : ℂ) + (k : ℂ) / (z₀ : ℂ)) = (μ : ℂ) := by
    exact_mod_cast saddle_first_deriv hk d
  have hsd : (((k + d : ℕ) : ℂ) / ((1 - z₀ : ℝ) : ℂ) ^ 2 - (k : ℂ) / (z₀ : ℂ) ^ 2) = 0 := by
    have ha : (((k + d : ℕ) : ℂ) / ((1 - z₀ : ℝ) : ℂ) ^ 2) = (μ : ℂ) := by
      exact_mod_cast div_one_sub_saddlePt_sq hk d
    have hb : ((k : ℂ) / (z₀ : ℂ) ^ 2) = (μ : ℂ) := by
      exact_mod_cast div_saddlePt_sq hk d
    rw [ha, hb, sub_self]
  have htd : (((k + d : ℕ) : ℂ) / ((1 - z₀ : ℝ) : ℂ) ^ 3 + (k : ℂ) / (z₀ : ℂ) ^ 3) =
      ((σ ^ 3 : ℝ) : ℂ) := by
    exact_mod_cast saddle_third_deriv hk d
  set w1 : ℂ := Δ / ((1 - z₀ : ℝ) : ℂ)
  set w2 : ℂ := Δ / (z₀ : ℂ)
  have hdecomp : Ψ - (((x - μ : ℝ) : ℂ) * Δ - ((σ ^ 3 / 3 : ℝ) : ℂ) * Δ ^ 3) =
      ((k + d : ℕ) : ℂ) * (Complex.log (1 - w1) + w1 + w1 ^ 2 / 2 + w1 ^ 3 / 3) -
      (k : ℂ) * (Complex.log (1 + w2) - (w2 - w2 ^ 2 / 2 + w2 ^ 3 / 3)) := by
    dsimp only [Ψ, w1, w2]
    have hc1 : -((k + d : ℕ) : ℂ) * (Δ / ((1 - z₀ : ℝ) : ℂ)) - (k : ℂ) * (Δ / (z₀ : ℂ)) =
        -(μ : ℂ) * Δ := by
      linear_combination -Δ * hfd
    have hc2 : -((k + d : ℕ) : ℂ) * ((Δ / ((1 - z₀ : ℝ) : ℂ)) ^ 2 / 2) +
        (k : ℂ) * ((Δ / (z₀ : ℂ)) ^ 2 / 2) = 0 := by
      rw [div_pow, div_pow]
      linear_combination -(Δ ^ 2 / 2) * hsd
    have hc3 : -((k + d : ℕ) : ℂ) * ((Δ / ((1 - z₀ : ℝ) : ℂ)) ^ 3 / 3) -
        (k : ℂ) * ((Δ / (z₀ : ℂ)) ^ 3 / 3) = -(((σ ^ 3 : ℝ) : ℂ) / 3) * Δ ^ 3 := by
      rw [div_pow, div_pow]
      linear_combination -(Δ ^ 3 / 3) * htd
    have hxm : ((x - μ : ℝ) : ℂ) = (x : ℂ) - (μ : ℂ) := Complex.ofReal_sub x μ
    have hs3 : ((σ ^ 3 / 3 : ℝ) : ℂ) = ((σ ^ 3 : ℝ) : ℂ) / 3 := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hxm, hs3]
    linear_combination hc1 + hc2 + hc3
  rw [hdecomp]
  calc ‖((k + d : ℕ) : ℂ) * (Complex.log (1 - w1) + w1 + w1 ^ 2 / 2 + w1 ^ 3 / 3) -
        (k : ℂ) * (Complex.log (1 + w2) - (w2 - w2 ^ 2 / 2 + w2 ^ 3 / 3))‖
      ≤ ‖((k + d : ℕ) : ℂ) * (Complex.log (1 - w1) + w1 + w1 ^ 2 / 2 + w1 ^ 3 / 3)‖ +
        ‖(k : ℂ) * (Complex.log (1 + w2) - (w2 - w2 ^ 2 / 2 + w2 ^ 3 / 3))‖ :=
          norm_sub_le _ _
    _ = ((k + d : ℕ) : ℝ) * ‖Complex.log (1 - w1) + w1 + w1 ^ 2 / 2 + w1 ^ 3 / 3‖ +
        (k : ℝ) * ‖Complex.log (1 + w2) - (w2 - w2 ^ 2 / 2 + w2 ^ 3 / 3)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    _ ≤ ((k + d : ℕ) : ℝ) * ‖w1‖ ^ 4 + (k : ℝ) * ‖w2‖ ^ 4 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_log_one_sub_cubic_le h1) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_log_one_add_cubic_le h2) (Nat.cast_nonneg _))

/-- Identification of `exp Ψ` with the normalized Laguerre circle integrand. -/
theorem exp_phase_eq_integrand_ratio {k d : ℕ} (hk : 1 ≤ k) {x : ℝ} {z : ℂ}
    (h1 : ‖(z - (saddlePt k d : ℂ)) / ((1 - saddlePt k d : ℝ) : ℂ)‖ ≤ 1 / 2)
    (h2 : ‖(z - (saddlePt k d : ℂ)) / (saddlePt k d : ℂ)‖ ≤ 1 / 2) :
    let z₀ := saddlePt k d
    let Δ : ℂ := z - (z₀ : ℂ)
    let Ψ : ℂ := ((k + d : ℕ) : ℂ) * Complex.log (1 - Δ / ((1 - z₀ : ℝ) : ℂ)) -
      (k : ℂ) * Complex.log (1 + Δ / (z₀ : ℂ)) + (x : ℂ) * Δ
    Complex.exp Ψ =
      ((1 - z) ^ (k + d) * z ^ (-(k : ℤ)) * Complex.exp ((x : ℂ) * z)) /
      (((1 - z₀) ^ (k + d) * z₀ ^ (-(k : ℤ)) * Real.exp (x * z₀) : ℝ) : ℂ) := by
  intro z₀ Δ Ψ
  have hz0 : 0 < z₀ := saddlePt_pos hk d
  have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hk d]
  have hw1 : (1 : ℂ) - Δ / ((1 - z₀ : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖Δ / ((1 - z₀ : ℝ) : ℂ)‖ = 1 := by
      have : Δ / ((1 - z₀ : ℝ) : ℂ) = 1 := sub_eq_zero.mp h |>.symm
      rw [this, norm_one]
    linarith
  have hw2 : (1 : ℂ) + Δ / (z₀ : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖Δ / (z₀ : ℂ)‖ = 1 := by
      have : Δ / (z₀ : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    linarith
  have heq1 : (1 : ℂ) - Δ / ((1 - z₀ : ℝ) : ℂ) = (1 - z) / ((1 - z₀ : ℝ) : ℂ) := by
    have hc : ((1 - z₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z0.ne'
    dsimp only [Δ]; rw [one_sub_div hc, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have heq2 : (1 : ℂ) + Δ / (z₀ : ℂ) = z / (z₀ : ℂ) := by
    have hc : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
    dsimp only [Δ]; rw [one_add_div hc]; ring
  dsimp only [Ψ]
  rw [Complex.exp_add, Complex.exp_sub, exp_natCast_mul, exp_natCast_mul,
    Complex.exp_log hw1, Complex.exp_log hw2, heq1, heq2, div_pow, div_pow,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  push_cast
  rw [show Complex.exp ((x : ℂ) * Δ) = Complex.exp ((x : ℂ) * z) / Complex.exp ((x : ℂ) * z₀) by
    rw [← Complex.exp_sub]; congr 1; dsimp only [Δ]; ring]
  have h1c : ((1 - z₀ : ℝ) : ℂ) ^ (k + d) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h1z0.ne')
  have hzc : (z₀ : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz0.ne')
  have hzc' : z ^ k ≠ 0 := by
    have hz_ne : z ≠ 0 := by
      intro h; rw [h, zero_div] at heq2; exact hw2 heq2
    exact pow_ne_zero k hz_ne
  have hex : Complex.exp ((x : ℂ) * (z₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [h1c, hzc, hzc', hex]

/-- Exponential upper bound on the real saddle-point prefactor `P(r) / P(z₀)`. -/
theorem real_saddle_prefactor_le {k d : ℕ} (hk : 1 ≤ k) {c u : ℝ} (hc : 0 < c)
    (h1 : c / (edgeScale k d * (1 - saddlePt k d)) ≤ 1 / 2)
    (h2 : c / (edgeScale k d * saddlePt k d) ≤ 1 / 2)
    (herr : 2 * c ^ 4 / (edgeScale k d * saddlePt k d) ≤ 1) :
    let z₀ := saddlePt k d
    let μ := edgeCenter k d
    let σ := edgeScale k d
    let r := z₀ - c / σ
    let x := μ + σ * u
    ((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r)) /
    ((1 - z₀) ^ (k + d) * z₀ ^ (-(k : ℤ)) * Real.exp (x * z₀)) ≤
      Real.exp (c ^ 3 / 3 + 1 - c * u) := by
  intro z₀ μ σ r x
  have hz0 : 0 < z₀ := saddlePt_pos hk d
  have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hk d]
  have hsig : 0 < σ := edgeScale_pos hk
  have hΔ : ((r : ℂ) - (z₀ : ℂ)) = ((-(c / σ) : ℝ) : ℂ) := by
    dsimp only [r]; push_cast; ring
  have hw1 : ‖((r : ℂ) - (z₀ : ℂ)) / ((1 - z₀ : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [hΔ, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (by positivity), div_div]
    exact h1
  have hw2 : ‖((r : ℂ) - (z₀ : ℂ)) / (z₀ : ℂ)‖ ≤ 1 / 2 := by
    rw [hΔ, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (by positivity), div_div]
    exact h2
  have hexp := exp_phase_eq_integrand_ratio hk (x := x) hw1 hw2
  have hbound := phase_cubic_error_le hk (x := x) hw1 hw2
  set Ψ : ℂ := ((k + d : ℕ) : ℂ) * Complex.log (1 - ((r : ℂ) - z₀) / ((1 - z₀ : ℝ) : ℂ)) -
    (k : ℂ) * Complex.log (1 + ((r : ℂ) - z₀) / (z₀ : ℂ)) + (x : ℂ) * ((r : ℂ) - z₀)
  have htarget : (((x - μ : ℝ) : ℂ) * ((r : ℂ) - z₀) - ((σ ^ 3 / 3 : ℝ) : ℂ) * ((r : ℂ) - z₀) ^ 3) =
      ((c ^ 3 / 3 - c * u : ℝ) : ℂ) := by
    rw [hΔ]; dsimp only [x]; push_cast; field_simp [hsig.ne']; ring
  dsimp only at hbound
  rw [htarget] at hbound
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : c / σ ≤ z₀ / 2 := by
      rw [div_le_iff₀ hsig]; rw [div_le_iff₀ (by positivity)] at h2; linarith
    linarith
  have h1r_pos : 0 < 1 - r := by dsimp only [r]; linarith [div_pos hc hsig]
  have hnorm_lhs : ‖Complex.exp Ψ‖ =
      ((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r)) /
      ((1 - z₀) ^ (k + d) * z₀ ^ (-(k : ℤ)) * Real.exp (x * z₀)) := by
    rw [hexp]
    have hnum_cast : (1 - (r : ℂ)) ^ (k + d) * (r : ℂ) ^ (-(k : ℤ)) * Complex.exp ((x : ℂ) * r) =
        (((1 - r) ^ (k + d) * r ^ (-(k : ℤ)) * Real.exp (x * r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnum_cast, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    exact div_pos (mul_pos (mul_pos (pow_pos h1r_pos _) (zpow_pos hr_pos _)) (Real.exp_pos _))
      (mul_pos (mul_pos (pow_pos h1z0 _) (zpow_pos hz0 _)) (Real.exp_pos _))
  rw [← hnorm_lhs, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre_diff : Ψ.re - (c ^ 3 / 3 - c * u) ≤
      ‖Ψ - ((c ^ 3 / 3 - c * u : ℝ) : ℂ)‖ := by
    have h := Complex.re_le_norm (Ψ - ((c ^ 3 / 3 - c * u : ℝ) : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at h
  have herr_le : ((k + d : ℕ) : ℝ) * ‖((r : ℂ) - z₀) / ((1 - z₀ : ℝ) : ℂ)‖ ^ 4 +
      (k : ℝ) * ‖((r : ℂ) - z₀) / (z₀ : ℂ)‖ ^ 4 ≤ 1 := by
    have hn1 : ‖((r : ℂ) - z₀) / ((1 - z₀ : ℝ) : ℂ)‖ = c / (σ * (1 - z₀)) := by
      rw [hΔ, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_pos (by positivity), div_div]
    have hn2 : ‖((r : ℂ) - z₀) / (z₀ : ℂ)‖ = c / (σ * z₀) := by
      rw [hΔ, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_pos (by positivity), div_div]
    rw [hn1, hn2]
    have htd := saddle_third_deriv hk d
    have hkd_le : ((k + d : ℕ) : ℝ) / (1 - z₀) ^ 3 ≤ σ ^ 3 := by
      linarith [show 0 ≤ (k : ℝ) / z₀ ^ 3 by positivity]
    have hk_le : (k : ℝ) / z₀ ^ 3 ≤ σ ^ 3 := by
      linarith [show 0 ≤ ((k + d : ℕ) : ℝ) / (1 - z₀) ^ 3 by positivity]
    have ht1 : ((k + d : ℕ) : ℝ) * (c / (σ * (1 - z₀))) ^ 4 ≤ c ^ 4 / (σ * (1 - z₀)) := by
      have heq : ((k + d : ℕ) : ℝ) * (c / (σ * (1 - z₀))) ^ 4 =
          (((k + d : ℕ) : ℝ) / (1 - z₀) ^ 3) * (c ^ 4 / (σ ^ 4 * (1 - z₀))) := by
        field_simp [hsig.ne', h1z0.ne']
      rw [heq]
      calc (((k + d : ℕ) : ℝ) / (1 - z₀) ^ 3) * (c ^ 4 / (σ ^ 4 * (1 - z₀)))
          ≤ σ ^ 3 * (c ^ 4 / (σ ^ 4 * (1 - z₀))) :=
            mul_le_mul_of_nonneg_right hkd_le (by positivity)
        _ = c ^ 4 / (σ * (1 - z₀)) := by field_simp [hsig.ne', h1z0.ne']
    have ht2 : (k : ℝ) * (c / (σ * z₀)) ^ 4 ≤ c ^ 4 / (σ * z₀) := by
      have heq : (k : ℝ) * (c / (σ * z₀)) ^ 4 =
          ((k : ℝ) / z₀ ^ 3) * (c ^ 4 / (σ ^ 4 * z₀)) := by
        field_simp [hsig.ne', hz0.ne']
      rw [heq]
      calc ((k : ℝ) / z₀ ^ 3) * (c ^ 4 / (σ ^ 4 * z₀))
          ≤ σ ^ 3 * (c ^ 4 / (σ ^ 4 * z₀)) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = c ^ 4 / (σ * z₀) := by field_simp [hsig.ne', hz0.ne']
    have h1z_ge : z₀ ≤ 1 - z₀ := by linarith [saddlePt_le_half hk d]
    have ht1' : c ^ 4 / (σ * (1 - z₀)) ≤ c ^ 4 / (σ * z₀) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left h1z_ge hsig.le)
    have herr' : 2 * c ^ 4 / (σ * z₀) ≤ 1 := herr
    have h2c : c ^ 4 / (σ * z₀) + c ^ 4 / (σ * z₀) = 2 * c ^ 4 / (σ * z₀) := by ring
    linarith
  have hbound' : ‖Ψ - ((c ^ 3 / 3 - c * u : ℝ) : ℂ)‖ ≤
      ((k + d : ℕ) : ℝ) * ‖((r : ℂ) - z₀) / ((1 - z₀ : ℝ) : ℂ)‖ ^ 4 +
      (k : ℝ) * ‖((r : ℂ) - z₀) / (z₀ : ℂ)‖ ^ 4 := hbound
  linarith


end ProbabilityTheory
