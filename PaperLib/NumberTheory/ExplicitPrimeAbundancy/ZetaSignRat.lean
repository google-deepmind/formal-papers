module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEm4
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaApproxEq

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational-Kernel Per-Term Error Bounds for Verified `hardyZ` Sign Checks

This module defines the parameter validity predicate `validRatParams` and the pure-`Nat` analytic
error bound `ratAnalyticErrBase`, and proves the per-term truncation and rounding error bounds
(`ratAnalyticErrBase_sound`, `rat0_term_err`, `rat1_term_err`) used by `ZetaSignEngine`.
-/

@[expose] public section

open Complex Real

namespace ExplicitPrimeAbundancy

/-! ### 1. Rational-kernel parameter validation and analytic error bound -/

/-- Valid parameter predicate for rational-kernel sign checks (`A ∈ {6, 8, 10, 12, 14, 16}`,
`30 * A ≤ tNum / 1024 ≤ 9019`, `1 ≤ N ≤ 128`). -/
def validRatParams (tNum A N : ℕ) : Bool :=
  (A == 6 || A == 8 || A == 10 || A == 12 || A == 14 || A == 16) &&
    decide (30 * A * 1024 ≤ tNum) && decide (tNum ≤ 9019 * 1024) &&
    decide (1 ≤ N) && decide (N ≤ 128)

/-- Pure-`Nat` upper bound `(errBaseS, sqrtNHi)` for the base analytic error in
`abs_hardyZ_sub_two_re_thetaMain_ratSum1_le` (excluding phase-rotation `e4, e5`). -/
def ratAnalyticErrBase (tNum A N : ℕ) : ℕ × ℕ :=
  let sqrtNHi := isqrtUp12 (10000 * N)
  let sqrtNLo := isqrtBits 12 (10000 * N)
  let poly50 := 4 * A ^ 4 + 12 * A ^ 3 + 25 * A ^ 2 + 500 * A
  let e1a := (signS * sqrtNHi * poly50 * 1048576) / (5000 * tNum * tNum) + 1
  let q4 := if tNum ≤ 4096 * 1024 then 8 else 10
  let e1b := (signS * sqrtNHi * q4) / 12500000 + 1
  let rX := isqrtUp12 ((10000 * tNum) / 6433 + 1)
  let e2 := (signS * 14 * rX ^ (A - 1)) / (100 ^ (A - 2) * N ^ (A - 2) * sqrtNLo) + 1
  (e1a + e1b + e2 + 100, sqrtNHi)

/-- Per-term zeroth-order rational-kernel accumulator step. -/
def rat0Step (tNum m thL k2 lk isk : ℕ) : ℕ × ℕ :=
  let Sm := signS ^ m
  let uS := (signTwoPiL * 1024 * k2) / (tNum * signSPerL)
  let w0 := (signS * Sm) / (Sm + uS ^ m)
  let angK := (tNum * lk) / 1024
  let diff := if angK ≤ thL then thL - angK else angK - thL
  let trig := cosOnlyNat diff
  let cs := trig.1
  let ca := trig.2
  let v := ((isk * w0) / signS) * ca
  if cs then (v, 0) else (0, v)

/-- Per-term first-order rational-kernel imaginary weight `(cimPos, cim)`. -/
def rat1Cim (tNum A m uS : ℕ) : Bool × ℕ :=
  let Sm := signS ^ m
  let um := uS ^ m
  let D := Sm + um
  let numA := (A + 1) * Sm
  let numB := (A - 1) * um
  if numB ≤ numA then
    (true, (signS * 256 * A * Sm * um * (numA - numB)) / (tNum * D * D * D))
  else
    (false, (signS * 256 * A * Sm * um * (numB - numA)) / (tNum * D * D * D))

/-- Combine weighted amplitudes and signed trigonometric values into `(pRe, nRe, pIm, nIm)`. -/
def rat1Combine (isk w0 : ℕ) (cimP : Bool × ℕ) (trig : Bool × ℕ × Bool × ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  let aw0 := (isk * w0) / signS
  let acim := (isk * cimP.2) / signS
  let v1 := aw0 * trig.2.1
  let v2 := acim * trig.2.2.2
  let v3 := aw0 * trig.2.2.2
  let v4 := acim * trig.2.1
  ((if trig.1 then v1 else 0) + (if cimP.1 != trig.2.2.1 then v2 else 0),
   (if trig.1 then 0 else v1) + (if cimP.1 != trig.2.2.1 then 0 else v2),
   (if trig.2.2.1 then v3 else 0) + (if cimP.1 == trig.1 then v4 else 0),
   (if trig.2.2.1 then 0 else v3) + (if cimP.1 == trig.1 then 0 else v4))

/-- Per-term first-order rational-kernel accumulator step. -/
def rat1Step (tNum A m thL k2 lk isk : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let uS := (signTwoPiL * 1024 * k2) / (tNum * signSPerL)
  let Sm := signS ^ m
  let w0 := (signS * Sm) / (Sm + uS ^ m)
  let angK := (tNum * lk) / 1024
  rat1Combine isk w0 (rat1Cim tNum A m uS) (cosSinDiffNat thL angK)

@[simp]
theorem validRatParams_zero_N (tNum A : ℕ) : validRatParams tNum A 0 = false := by
  simp [validRatParams]

/-! ### 2. Rational-weight algebra and Lipschitz bounds -/

theorem validRatParams_unpack {tNum A N : ℕ} (h : validRatParams tNum A N = true) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 8 ∧ A = 2 * m ∧ 30 * A * 1024 ≤ tNum ∧ tNum ≤ 9019 * 1024 ∧
      1 ≤ N ∧ N ≤ 128 := by
  simp only [validRatParams, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, htLo⟩, htHi⟩, hNLo⟩, hNHi⟩ := h
  rcases hA with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact ⟨3, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩
  · exact ⟨4, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩
  · exact ⟨5, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩
  · exact ⟨6, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩
  · exact ⟨7, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩
  · exact ⟨8, by omega, by omega, rfl, htLo, htHi, hNLo, hNHi⟩

private lemma exp_neg_A_log_eq_pow {t k : ℝ} {m : ℕ} (ht : 0 < t) (hk : 0 < k) :
    Real.exp (-(((2 * m : ℕ) : ℝ)) * Real.log (Real.sqrt (t / (2 * π)) / k)) =
      (2 * π * k ^ 2 / t) ^ m := by
  set X : ℝ := Real.sqrt (t / (2 * π))
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX_sq : X ^ 2 = t / (2 * π) := Real.sq_sqrt (by positivity)
  have h1 : Real.exp (-(((2 * m : ℕ) : ℝ)) * Real.log (X / k)) =
      (X / k) ^ (-(((2 * m : ℕ) : ℝ))) := by
    rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
  have h2 : k ^ (2 * m) / X ^ (2 * m) = (k ^ 2 / X ^ 2) ^ m := by
    rw [pow_mul, pow_mul, div_pow]
  rw [h2, hX_sq]; congr 1; field_simp [Real.pi_pos.ne', ht.ne']

private lemma ratWeight0_of_u {t k : ℝ} {m : ℕ} (ht : 0 < t) (hk : 0 < k) :
    ratWeight0 ((2 * m : ℕ) : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) =
      1 / (1 + (2 * π * k ^ 2 / t) ^ m) := by
  rw [ratWeight0_eq, exp_neg_A_log_eq_pow ht hk]

private lemma ratWeight1_sub_ratWeight2_of_s {t k : ℝ} {m : ℕ} (ht : 0 < t) (hk : 0 < k) :
    let A : ℝ := ((2 * m : ℕ) : ℝ)
    let y : ℝ := Real.log (Real.sqrt (t / (2 * π)) / k)
    let s : ℝ := 1 / (1 + (2 * π * k ^ 2 / t) ^ m)
    (ratWeight1 A y - ratWeight2 A y) / (4 * t) =
      (A / (4 * t)) * (s * (1 - s) * (2 * A * s - (A - 1))) := by
  intro A y s
  rw [ratWeight1_eq, ratWeight2_eq, exp_neg_A_log_eq_pow ht hk]
  set r : ℝ := (2 * π * k ^ 2 / t) ^ m
  have hr_nn : 0 ≤ r := by positivity
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hs_eq : s = 1 / (1 + r) := rfl
  rw [hs_eq]
  field_simp [h1r, ht.ne']; ring

/-- Uniform bound `|ratWeight1 A y - ratWeight2 A y| ≤ (2 A + A²) / 8` for `A ≥ 0`. -/
theorem abs_ratWeight1_sub_ratWeight2_le {A y : ℝ} (hA : 0 ≤ A) :
    |ratWeight1 A y - ratWeight2 A y| ≤ (2 * A + A ^ 2) / 8 := by
  rw [ratWeight1_eq, ratWeight2_eq]
  set r : ℝ := Real.exp (-A * y)
  have hr : 0 < r := Real.exp_pos _
  have h1r : 0 < 1 + r := by linarith
  have hw1 : |A * r / (1 + r) ^ 2| ≤ A / 4 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - r)]
  have hw2 : |A ^ 2 * r * (r - 1) / (1 + r) ^ 3| ≤ A ^ 2 / 8 := by
    set s : ℝ := 1 / (1 + r)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by rw [show s = 1 / (1 + r) from rfl, div_lt_one h1r]; linarith
    set u : ℝ := 1 - 2 * s
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hid : 16 - 108 * u ^ 2 * (1 - u ^ 2) ^ 2 = (3 * u ^ 2 - 1) ^ 2 * (16 - 12 * u ^ 2) := by
      ring
    have hpoly : (u * (1 - u ^ 2)) ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ 16 - 108 * u ^ 2 * (1 - u ^ 2) ^ 2 := by
        rw [hid]; exact mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have hu_abs : |u * (1 - u ^ 2)| ≤ 1 / 2 := by
      nlinarith [sq_abs (u * (1 - u ^ 2)), abs_nonneg (u * (1 - u ^ 2))]
    have hfrac : r * (r - 1) / (1 + r) ^ 3 = (u * (1 - u ^ 2)) / 4 := by
      simp only [u, s]; field_simp [h1r.ne']; ring
    have heq : A ^ 2 * r * (r - 1) / (1 + r) ^ 3 = A ^ 2 * (r * (r - 1) / (1 + r) ^ 3) := by ring
    rw [heq, hfrac, abs_mul, abs_of_nonneg (sq_nonneg A), abs_div,
      show |(4 : ℝ)| = 4 by norm_num]
    have := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hu_abs (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg A)
    linarith [show A ^ 2 * ((1 / 2 : ℝ) / 4) = A ^ 2 / 8 by ring]
  have htri := abs_sub (A * r / (1 + r) ^ 2) (A ^ 2 * r * (r - 1) / (1 + r) ^ 3)
  linarith [show A / 4 + A ^ 2 / 8 = (2 * A + A ^ 2) / 8 by ring]

private lemma ratWeight_g_lip {A s1 s2 : ℝ} (hA : 0 ≤ A)
    (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) :
    |s1 * (1 - s1) * (2 * A * s1 - (A - 1)) - s2 * (1 - s2) * (2 * A * s2 - (A - 1))| ≤
      (A + 1) * |s1 - s2| := by
  set P : ℝ := -2 * (s1 ^ 2 + s1 * s2 + s2 ^ 2) + 3 * (s1 + s2) - 1
  have hfac : s1 * (1 - s1) * (2 * A * s1 - (A - 1)) - s2 * (1 - s2) * (2 * A * s2 - (A - 1)) =
      (s1 - s2) * (A * P + (1 - (s1 + s2))) := by simp only [P]; ring
  have hP_hi : P ≤ 1 := by
    have h1 : 2 * (1 - P) = (2 * s1 + s2 - 3 / 2) ^ 2 + 3 * (s2 - 1 / 2) ^ 2 + 1 := by
      simp only [P]; ring
    nlinarith [sq_nonneg (2 * s1 + s2 - 3 / 2), sq_nonneg (s2 - 1 / 2)]
  have hP_lo : -1 ≤ P := by
    have h1 : P + 1 = s1 * (1 - s1) + s2 * (1 - s2) + (s1 + s2) * (2 - s1 - s2) := by
      simp only [P]; ring
    nlinarith [mul_nonneg hs10 (by linarith : 0 ≤ 1 - s1),
      mul_nonneg hs20 (by linarith : 0 ≤ 1 - s2),
      mul_nonneg (by linarith : 0 ≤ s1 + s2) (by linarith : 0 ≤ 2 - s1 - s2)]
  have hP_abs : |P| ≤ 1 := abs_le.mpr ⟨hP_lo, hP_hi⟩
  have hQ_abs : |1 - (s1 + s2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoef : |A * P + (1 - (s1 + s2))| ≤ A + 1 := by
    have h1 := abs_add_le (A * P) (1 - (s1 + s2))
    rw [abs_mul, abs_of_nonneg hA] at h1
    nlinarith
  rw [hfac, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

theorem ratSum1_re_im_eq (t A : ℝ) (N : ℕ) :
    let z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t A N
    let X := Real.sqrt (t / (2 * π))
    z.re = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
      (ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) *
        Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)) -
       ((ratWeight1 A (Real.log (X / ((n : ℝ) + 1))) -
         ratWeight2 A (Real.log (X / ((n : ℝ) + 1)))) / (4 * t)) *
        Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1))) ∧
    z.im = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
      (ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) *
        Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1)) +
       ((ratWeight1 A (Real.log (X / ((n : ℝ) + 1))) -
         ratWeight2 A (Real.log (X / ((n : ℝ) + 1)))) / (4 * t)) *
        Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))) := by
  intro z X
  have hz_sum : z = ∑ n ∈ Finset.range N,
      (Complex.exp (I * (thetaMain t : ℂ)) *
        (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) *
      ((ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ) +
        (((ratWeight1 A (Real.log (X / ((n : ℝ) + 1))) -
          ratWeight2 A (Real.log (X / ((n : ℝ) + 1)))) / (4 * t) : ℝ) : ℂ) * I) := by
    simp only [z, X]; rw [ratSum1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hh : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    have hI : (I / (4 * (t : ℂ))) *
        ((ratWeight1 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) -
          ratWeight2 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) : ℝ) : ℂ) =
        (((ratWeight1 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) -
          ratWeight2 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)))) / (4 * t) : ℝ) : ℂ) *
          I := by
      push_cast; ring
    rw [hc, hh, hI, mul_assoc]
  constructor
  · rw [hz_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hreim := exp_mul_cpow_re_im (thetaMain t) (1 / 2) t (by positivity : 0 < (n : ℝ) + 1)
    rw [Complex.mul_re, hreim.1, hreim.2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [hz_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hreim := exp_mul_cpow_re_im (thetaMain t) (1 / 2) t (by positivity : 0 < (n : ℝ) + 1)
    rw [Complex.mul_im, hreim.1, hreim.2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring


/-! ### 3. Base analytic error bound and per-term rounding lemmas -/

private lemma rat_tNum_ge {tNum A m : ℕ} (hm3 : 3 ≤ m) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) : 180 * 1024 ≤ tNum := by
  subst hAm; nlinarith

theorem ratAnalyticErrBase_sound {tNum A N m : ℕ}
    (hm3 : 3 ≤ m) (hm8 : m ≤ 8) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) (htHi : tNum ≤ 9019 * 1024)
    (hNLo : 1 ≤ N) (hNHi : N ≤ 128) :
    let t : ℝ := (tNum : ℝ) / 1024
    let AR : ℝ := (A : ℝ)
    let (errBase, sqrtNHi) := ratAnalyticErrBase tNum A N
    Real.sqrt (N : ℝ) ≤ (sqrtNHi : ℝ) / 100 ∧
      4 * Real.sqrt (N : ℝ) *
        ((AR ^ 4 / 50 + 3 * AR ^ 3 / 50 + AR ^ 2 / 8 + 5 * AR / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ (AR - 1) / (N : ℝ) ^ (AR - 3 / 2) +
      1 / (1000000 * t ^ 2) ≤ (errBase : ℝ) / (signS : ℝ) := by
  intro t AR
  dsimp only [ratAnalyticErrBase]
  set sqrtNHi := isqrtUp12 (10000 * N)
  set sqrtNLo := isqrtBits 12 (10000 * N)
  set poly50 := 4 * A ^ 4 + 12 * A ^ 3 + 25 * A ^ 2 + 500 * A
  set e1a := (signS * sqrtNHi * poly50 * 1048576) / (5000 * tNum * tNum) + 1
  set q4 := if tNum ≤ 4096 * 1024 then 8 else 10
  set e1b := (signS * sqrtNHi * q4) / 12500000 + 1
  set rX := isqrtUp12 ((10000 * tNum) / 6433 + 1)
  set e2 := (signS * 14 * rX ^ (A - 1)) / (100 ^ (A - 2) * N ^ (A - 2) * sqrtNLo) + 1
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have htNum_ge : 180 * 1024 ≤ tNum := rat_tNum_ge hm3 hAm htLo
  have htNum_pos : 0 < tNum := by omega
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have ht_ge180 : 180 ≤ t := by
    have : (180 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast htNum_ge
    simp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h10000N : 10000 * N < 4 ^ 12 := by omega
  have hsqrtN_hi : Real.sqrt (N : ℝ) ≤ (sqrtNHi : ℝ) / 100 := by
    have h1 := sqrt_le_isqrtUp12 h10000N
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 10000 = 100 by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hsqrtN_lo : (sqrtNLo : ℝ) / 100 ≤ Real.sqrt (N : ℝ) := by
    have h1 := isqrtBits_le_sqrt (d := 12) h10000N
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 10000 = 100 by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hsqrtNLo_pos : 0 < sqrtNLo := by
    have hspec := isqrtBits_spec 12 (10000 * N) h10000N
    by_contra h0
    have hz : sqrtNLo = 0 := by omega
    have := hspec.2; simp only [sqrtNLo] at hz; rw [hz] at this; omega
  -- Term 1a
  have he1a : 4 * Real.sqrt (N : ℝ) *
      ((AR ^ 4 / 50 + 3 * AR ^ 3 / 50 + AR ^ 2 / 8 + 5 * AR / 2) / t ^ 2) ≤
      (e1a : ℝ) / (signS : ℝ) := by
    have hpoly_eq : AR ^ 4 / 50 + 3 * AR ^ 3 / 50 + AR ^ 2 / 8 + 5 * AR / 2 =
        (poly50 : ℝ) / 200 := by
      simp only [poly50, AR]; push_cast; ring
    have hmono : 4 * Real.sqrt (N : ℝ) * ((poly50 : ℝ) / 200 / t ^ 2) ≤
        4 * ((sqrtNHi : ℝ) / 100) * ((poly50 : ℝ) / 200 / t ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtN_hi (by norm_num)) (by positivity)
    have hgt := natDiv_real_gt (signS * sqrtNHi * poly50 * 1048576)
      (b := 5000 * tNum * tNum) (by positivity)
    have hrat : ((signS * sqrtNHi * poly50 * 1048576 : ℕ) : ℝ) /
        ((5000 * tNum * tNum : ℕ) : ℝ) =
        (signS : ℝ) * (4 * ((sqrtNHi : ℝ) / 100) * ((poly50 : ℝ) / 200 / t ^ 2)) := by
      push_cast; simp only [t]; field_simp [ht_pos.ne', htNum_ne]; ring
    rw [hpoly_eq, le_div_iff₀ hS, mul_comm _ (signS : ℝ)]
    have he1a_cast : (e1a : ℝ) = (((signS * sqrtNHi * poly50 * 1048576) /
        (5000 * tNum * tNum) : ℕ) : ℝ) + 1 := by simp only [e1a, Nat.cast_add, Nat.cast_one]
    rw [hrat] at hgt
    have := mul_le_mul_of_nonneg_left hmono hS.le
    linarith
  -- Term 1b
  have he1b : 4 * Real.sqrt (N : ℝ) * (t ^ (1 / 4 : ℝ) / 500000) ≤ (e1b : ℝ) / (signS : ℝ) := by
    have hq4 : t ^ (1 / 4 : ℝ) ≤ (q4 : ℝ) := by
      have hpow4 : t ≤ (q4 : ℝ) ^ (4 : ℕ) := by
        simp only [q4]
        split_ifs with h4096
        · have : (tNum : ℝ) ≤ 4096 * 1024 := by exact_mod_cast h4096
          simp only [t]; norm_num; linarith
        · have : (tNum : ℝ) ≤ 9019 * 1024 := by exact_mod_cast htHi
          simp only [t]; norm_num; linarith
      have hq4_nn : (0 : ℝ) ≤ (q4 : ℝ) := Nat.cast_nonneg _
      calc t ^ (1 / 4 : ℝ) ≤ ((q4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow ht_pos.le hpow4 (by norm_num)
        _ = (q4 : ℝ) ^ (((4 : ℕ) : ℝ) * (1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq4_nn]
        _ = (q4 : ℝ) := by norm_num
    have hmono : 4 * Real.sqrt (N : ℝ) * (t ^ (1 / 4 : ℝ) / 500000) ≤
        4 * ((sqrtNHi : ℝ) / 100) * ((q4 : ℝ) / 500000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN_hi (by norm_num))
        (div_le_div_of_nonneg_right hq4 (by norm_num)) (by positivity) (by positivity)
    have hgt := natDiv_real_gt (signS * sqrtNHi * q4) (b := 12500000) (by norm_num)
    have hrat : ((signS * sqrtNHi * q4 : ℕ) : ℝ) / ((12500000 : ℕ) : ℝ) =
        (signS : ℝ) * (4 * ((sqrtNHi : ℝ) / 100) * ((q4 : ℝ) / 500000)) := by
      push_cast; ring
    rw [le_div_iff₀ hS, mul_comm _ (signS : ℝ)]
    have he1b_cast : (e1b : ℝ) = (((signS * sqrtNHi * q4) / 12500000 : ℕ) : ℝ) + 1 := by
      simp only [e1b, Nat.cast_add, Nat.cast_one]
    rw [hrat] at hgt
    have := mul_le_mul_of_nonneg_left hmono hS.le
    linarith
  -- Term 2
  have he2 : 14 * Real.sqrt (t / (2 * π)) ^ (AR - 1) / (N : ℝ) ^ (AR - 3 / 2) ≤
      (e2 : ℝ) / (signS : ℝ) := by
    have hlt_rX : (10000 * tNum) / 6433 + 1 < 4 ^ 12 := by omega
    have hrX_bd : Real.sqrt (t / (2 * π)) ≤ (rX : ℝ) / 100 := by
      have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
      have h6433 : (6433 : ℝ) < 2048 * π := by linarith
      have harg_le : 10000 * (t / (2 * π)) ≤ (((10000 * tNum) / 6433 + 1 : ℕ) : ℝ) := by
        have hgt := natDiv_real_gt (10000 * tNum) (b := 6433) (by norm_num)
        have h1 : 10000 * (t / (2 * π)) = ((10000 * tNum : ℕ) : ℝ) / (2048 * π) := by
          push_cast; simp only [t]; ring
        rw [h1]
        have h2 : ((10000 * tNum : ℕ) : ℝ) / (2048 * π) ≤ ((10000 * tNum : ℕ) : ℝ) / 6433 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) h6433.le
        push_cast at h2 hgt ⊢; linarith
      have hsq := (Real.sqrt_le_sqrt harg_le).trans (sqrt_le_isqrtUp12 hlt_rX)
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 10000 = 100 by
          rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
      linarith
    have hAm1 : AR - 1 = ((A - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ A)]; simp [AR]
    have hAm32 : (N : ℝ) ^ (AR - 3 / 2) = (N : ℝ) ^ (A - 2) * Real.sqrt (N : ℝ) := by
      rw [show AR - 3 / 2 = ((A - 2 : ℕ) : ℝ) + (1 / 2 : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ A)]; simp [AR]; ring,
        Real.rpow_add hN_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hnum_le : 14 * Real.sqrt (t / (2 * π)) ^ (AR - 1) ≤ 14 * ((rX : ℝ) / 100) ^ (A - 1) := by
      rw [hAm1, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrX_bd _) (by norm_num)
    have hden_ge : (N : ℝ) ^ (A - 2) * ((sqrtNLo : ℝ) / 100) ≤ (N : ℝ) ^ (AR - 3 / 2) := by
      rw [hAm32]; exact mul_le_mul_of_nonneg_left hsqrtN_lo (by positivity)
    have hmono : 14 * Real.sqrt (t / (2 * π)) ^ (AR - 1) / (N : ℝ) ^ (AR - 3 / 2) ≤
        14 * ((rX : ℝ) / 100) ^ (A - 1) / ((N : ℝ) ^ (A - 2) * ((sqrtNLo : ℝ) / 100)) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hden_pos : 0 < 100 ^ (A - 2) * N ^ (A - 2) * sqrtNLo := by positivity
    have hgt := natDiv_real_gt (signS * 14 * rX ^ (A - 1)) hden_pos
    have hrat : ((signS * 14 * rX ^ (A - 1) : ℕ) : ℝ) /
        ((100 ^ (A - 2) * N ^ (A - 2) * sqrtNLo : ℕ) : ℝ) =
        (signS : ℝ) *
          (14 * ((rX : ℝ) / 100) ^ (A - 1) / ((N : ℝ) ^ (A - 2) * ((sqrtNLo : ℝ) / 100))) := by
      have h100 : (100 : ℝ) ^ (A - 1) = (100 : ℝ) ^ (A - 2) * 100 := by
        rw [← pow_succ, show A - 2 + 1 = A - 1 by omega]
      push_cast; rw [div_pow, h100]
      have hspos : (sqrtNLo : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqrtNLo_pos).ne'
      have hNne : (N : ℝ) ^ (A - 2) ≠ 0 := pow_ne_zero _ hN_pos.ne'
      field_simp [hspos, hNne]
    rw [le_div_iff₀ hS, mul_comm _ (signS : ℝ)]
    have he2_cast : (e2 : ℝ) = (((signS * 14 * rX ^ (A - 1)) /
        (100 ^ (A - 2) * N ^ (A - 2) * sqrtNLo) : ℕ) : ℝ) + 1 := by
      simp only [e2, Nat.cast_add, Nat.cast_one]
    rw [hrat] at hgt
    have := mul_le_mul_of_nonneg_left hmono hS.le
    linarith
  -- Term 3
  have he3 : 1 / (1000000 * t ^ 2) ≤ (100 : ℝ) / (signS : ℝ) := by
    have ht2 : (180 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
    calc 1 / (1000000 * t ^ 2) ≤ 1 / (1000000 * 180 ^ 2) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ ≤ 100 / (signS : ℝ) := by norm_num [signS_def]
  have hsum_cast : ((e1a + e1b + e2 + 100 : ℕ) : ℝ) / (signS : ℝ) =
      (e1a : ℝ) / (signS : ℝ) + (e1b : ℝ) / (signS : ℝ) + (e2 : ℝ) / (signS : ℝ) +
        100 / (signS : ℝ) := by push_cast; ring
  have hdist : 4 * Real.sqrt (N : ℝ) *
      ((AR ^ 4 / 50 + 3 * AR ^ 3 / 50 + AR ^ 2 / 8 + 5 * AR / 2) / t ^ 2 +
        t ^ (1 / 4 : ℝ) / 500000) =
      4 * Real.sqrt (N : ℝ) *
        ((AR ^ 4 / 50 + 3 * AR ^ 3 / 50 + AR ^ 2 / 8 + 5 * AR / 2) / t ^ 2) +
      4 * Real.sqrt (N : ℝ) * (t ^ (1 / 4 : ℝ) / 500000) := by ring
  refine ⟨hsqrtN_hi, ?_⟩
  rw [hsum_cast, hdist]
  exact add_le_add (add_le_add (add_le_add he1a he1b) he2) he3

private lemma rat_per_k_base {tNum A m n lk isk : ℕ}
    (hm3 : 3 ≤ m) (hm8 : m ≤ 8) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) (htHi : tNum ≤ 9019 * 1024) (hn128 : n < 128)
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ))
    (hisk_lo : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ))
    (hisk_hi : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let k : ℝ := (n : ℝ) + 1
    let kn := n + 1
    let uS := (signTwoPiL * 1024 * (kn * kn)) / (tNum * signSPerL)
    let Sm := signS ^ m
    let w0 := (signS * Sm) / (Sm + uS ^ m)
    let angK := (tNum * lk) / 1024
    let u : ℝ := 2 * π * k ^ 2 / t
    let s : ℝ := 1 / (1 + u ^ m)
    |(uS : ℝ) / (signS : ℝ) - u| ≤ 2 / (signS : ℝ) ∧
      w0 ≤ signS ∧ |(w0 : ℝ) / (signS : ℝ) - s| ≤ 17 / (signS : ℝ) ∧
      angK ≤ 10 ^ 6 * signSL ∧ |(angK : ℝ) / (signSL : ℝ) - t * Real.log k| ≤ 37 / (signS : ℝ) ∧
      (((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) ≤ k ^ (-(1 / 2 : ℝ)) ∧
      |(((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * s| ≤
        (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
  intro t k kn uS Sm w0 angK u s
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have htNum_ge : 180 * 1024 ≤ tNum := rat_tNum_ge hm3 hAm htLo
  have htNum_pos : 0 < tNum := by omega
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have ht_ge180 : 180 ≤ t := by
    have : (180 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast htNum_ge
    simp only [t]; linarith
  have ht_le9019 : t ≤ 9019 := by
    have : (tNum : ℝ) ≤ 9019 * 1024 := by exact_mod_cast htHi
    simp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hk_cast : (kn : ℝ) = k := by simp [kn, k]
  have hk_pos : 0 < k := by positivity
  have hk_le128 : k ≤ 128 := by
    have : (n : ℝ) ≤ 127 := by exact_mod_cast (by omega : n ≤ 127)
    simp only [k]; linarith
  have hu_nn : 0 ≤ u := by positivity
  have hs_nn : 0 ≤ s := by positivity
  have hs_le1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [pow_nonneg hu_nn m]) (by positivity)
  have huS_err : |(uS : ℝ) / (signS : ℝ) - u| ≤ 2 / (signS : ℝ) := by
    have hden_pos : 0 < tNum * signSPerL := by
      have : 0 < signSPerL := by norm_num [signSPerL_def]
      positivity
    have hle := natDiv_real_le (signTwoPiL * 1024 * (kn * kn)) (tNum * signSPerL)
    have hgt := natDiv_real_gt (signTwoPiL * 1024 * (kn * kn)) hden_pos
    have hSL_eq : (signSL : ℝ) = (signSPerL : ℝ) * (signS : ℝ) := by
      norm_num [signSL_def, signS_def, signSPerL_def]
    have hrat : ((signTwoPiL * 1024 * (kn * kn) : ℕ) : ℝ) / ((tNum * signSPerL : ℕ) : ℝ) /
        (signS : ℝ) = ((signTwoPiL : ℝ) / (signSL : ℝ)) * (k ^ 2 / t) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hk_cast, Nat.cast_mul, hSL_eq]
      push_cast; simp only [t]; field_simp [htNum_ne, hS.ne']
    have hhi : (uS : ℝ) / (signS : ℝ) ≤ ((signTwoPiL : ℝ) / (signSL : ℝ)) * (k ^ 2 / t) := by
      rw [← hrat]; exact div_le_div_of_nonneg_right hle hS.le
    have hlo : ((signTwoPiL : ℝ) / (signSL : ℝ)) * (k ^ 2 / t) - 1 / (signS : ℝ) ≤
        (uS : ℝ) / (signS : ℝ) := by
      rw [← hrat, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hS.le
    have hk2_le : k ^ 2 / t ≤ 92 := by
      rw [div_le_iff₀ ht_pos]
      calc k ^ 2 ≤ 128 ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le128 2
        _ ≤ 92 * t := by linarith
    have hk2_nn : 0 ≤ k ^ 2 / t := by positivity
    have hprod_err : |((signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π) * (k ^ 2 / t)| ≤
        1 / (signS : ℝ) := by
      rw [abs_mul, abs_of_nonneg hk2_nn]
      calc |(signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π| * (k ^ 2 / t)
          ≤ (1 / (5 * (signSL : ℝ))) * 92 :=
            mul_le_mul abs_signTwoPiL_sub_two_pi hk2_le hk2_nn (by positivity)
        _ ≤ 1 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
    have hp := abs_le.mp hprod_err
    have hrew : ((signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π) * (k ^ 2 / t) =
        ((signTwoPiL : ℝ) / (signSL : ℝ)) * (k ^ 2 / t) - u := by simp only [u]; ring
    rw [hrew] at hp
    have h2S : (1 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 2 / (signS : ℝ) := by ring
    have h1S : (1 : ℝ) / (signS : ℝ) ≤ 2 / (signS : ℝ) := by norm_num [signS_def]
    rw [abs_le]; constructor <;> linarith only [hhi, hlo, hp.1, hp.2, h2S, h1S]
  have hw0_le : w0 ≤ signS := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right signS (Nat.le_add_right _ _)
  have hw0_err : |(w0 : ℝ) / (signS : ℝ) - s| ≤ 17 / (signS : ℝ) := by
    have h1 := w0_nat_err (m := m) hu_nn huS_err
    have hmR : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hS.le)
  have hlogk_hi : Real.log k ≤ 5 := by
    have hk_e5 : k ≤ Real.exp 5 := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc k ≤ (27 / 10 : ℝ) ^ 5 := by linarith [show (128 : ℝ) ≤ (27 / 10) ^ 5 by norm_num]
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
        _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.log k ≤ Real.log (Real.exp 5) := Real.log_le_log hk_pos hk_e5
      _ = 5 := Real.log_exp 5
  have hlk_le : lk ≤ 6 * signSL := by
    have h1 := (abs_le.mp hlk_err).2
    have h400 : (400 : ℝ) / (signSL : ℝ) < 1 := by norm_num [signSL_def]
    have hle : (lk : ℝ) ≤ ((6 * signSL : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact (div_le_iff₀ hSL).mp (by linarith)
    exact_mod_cast hle
  have hangK_le : angK ≤ 10 ^ 6 * signSL := by
    have h1 : tNum * lk ≤ (9019 * 1024) * (6 * signSL) := Nat.mul_le_mul htHi hlk_le
    have h2 : angK ≤ ((9019 * 1024) * (6 * signSL)) / 1024 := Nat.div_le_div_right h1
    omega
  have hangK_err : |(angK : ℝ) / (signSL : ℝ) - t * Real.log k| ≤ 37 / (signS : ℝ) := by
    have hle := natDiv_real_le (tNum * lk) 1024
    have hgt := natDiv_real_gt (tNum * lk) (b := 1024) (by norm_num)
    have hhi : (angK : ℝ) / (signSL : ℝ) ≤ t * ((lk : ℝ) / (signSL : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hle hSL.le
      have h2 : ((tNum * lk : ℕ) : ℝ) / 1024 / (signSL : ℝ) =
          t * ((lk : ℝ) / (signSL : ℝ)) := by simp only [t, Nat.cast_mul]; ring
      linarith
    have hlo : t * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) ≤ (angK : ℝ) / (signSL : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hgt.le hSL.le
      have h2 : (((tNum * lk : ℕ) : ℝ) / 1024 - 1) / (signSL : ℝ) =
          t * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) := by simp only [t, Nat.cast_mul]; ring
      linarith
    have hm : |t * ((lk : ℝ) / (signSL : ℝ) - Real.log k)| ≤ 3607600 / (signSL : ℝ) := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc t * |(lk : ℝ) / (signSL : ℝ) - Real.log k|
          ≤ 9019 * (400 / (signSL : ℝ)) := mul_le_mul ht_le9019 hlk_err (abs_nonneg _) (by norm_num)
        _ = 3607600 / (signSL : ℝ) := by ring
    have hm' := abs_le.mp hm; rw [mul_sub] at hm'
    have h37a : (3607600 : ℝ) / (signSL : ℝ) + 1 / (signSL : ℝ) ≤ 37 / (signS : ℝ) := by
      norm_num [signSL_def, signS_def]
    have h37b : (3607600 : ℝ) / (signSL : ℝ) ≤ 37 / (signS : ℝ) := by
      norm_num [signSL_def, signS_def]
    rw [abs_le]; constructor <;> linarith only [hhi, hlo, hm'.1, hm'.2, h37a, h37b]
  have haw0_le : (((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) ≤ k ^ (-(1 / 2 : ℝ)) := by
    have h1 : (isk * w0) / signS ≤ isk := by
      refine Nat.div_le_of_le_mul ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right isk hw0_le
    have h2 : (((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) ≤ (isk : ℝ) / (signS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le
    linarith
  have haw0_err : |(((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * s| ≤
      (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    have hle := natDiv_real_le (isk * w0) signS
    have hgt := natDiv_real_gt (isk * w0) (b := signS) (by norm_num [signS_def])
    have hdiv : |(((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) -
        ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ))| ≤ 1 / (signS : ℝ) := by
      have hhi : (((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) ≤
          ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) := by
        have h1 := div_le_div_of_nonneg_right hle hS.le
        have h2 : ((isk * w0 : ℕ) : ℝ) / (signS : ℝ) / (signS : ℝ) =
            ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) := by rw [Nat.cast_mul]; ring
        linarith
      have hlo : ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ≤
          (((isk * w0) / signS : ℕ) : ℝ) / (signS : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hgt.le hS.le
        have h2 : (((isk * w0 : ℕ) : ℝ) / (signS : ℝ) - 1) / (signS : ℝ) =
            ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) := by
          rw [Nat.cast_mul]; ring
        linarith
      rw [abs_le]; constructor <;> linarith only [hhi, hlo]
    have hprod : |((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) - k ^ (-(1 / 2 : ℝ)) * s| ≤
        (1 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
      have hsp : ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ)) - k ^ (-(1 / 2 : ℝ)) * s =
          ((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ) - s) +
            ((isk : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ))) * s := by ring
      rw [hsp]
      have htri := abs_add_le (((isk : ℝ) / (signS : ℝ)) * ((w0 : ℝ) / (signS : ℝ) - s))
        (((isk : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ))) * s)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (isk : ℝ) / (signS : ℝ)),
        abs_of_nonneg hs_nn] at htri
      have h1 : ((isk : ℝ) / (signS : ℝ)) * |(w0 : ℝ) / (signS : ℝ) - s| ≤
          k ^ (-(1 / 2 : ℝ)) * (17 / (signS : ℝ)) :=
        mul_le_mul (by linarith) hw0_err (abs_nonneg _) (by positivity)
      have h2 : |(isk : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ))| * s ≤ 1 / (signS : ℝ) := by
        have ha : |(isk : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ))| ≤ 1 / (signS : ℝ) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc _ ≤ (1 / (signS : ℝ)) * 1 := mul_le_mul ha hs_le1 hs_nn (by positivity)
          _ = 1 / (signS : ℝ) := mul_one _
      have hrew : k ^ (-(1 / 2 : ℝ)) * (17 / (signS : ℝ)) + 1 / (signS : ℝ) =
          (1 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by ring
      linarith only [htri, h1, h2, hrew]
    have hd := abs_le.mp hdiv; have hp := abs_le.mp hprod
    have hrew : (1 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) + 1 / (signS : ℝ) =
        (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith only [hd.1, hd.2, hp.1, hp.2, hrew]
  exact ⟨huS_err, hw0_le, hw0_err, hangK_le, hangK_err, haw0_le, haw0_err⟩

theorem rat0_term_err {tNum A m thL n lk isk : ℕ}
    (hm3 : 3 ≤ m) (hm8 : m ≤ 8) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) (htHi : tNum ≤ 9019 * 1024) (hn128 : n < 128)
    (hth_le : thL ≤ 10 ^ 6 * signSL)
    (hth_err : |(thL : ℝ) / (signSL : ℝ) - (thetaMain ((tNum : ℝ) / 1024) + 8 * π)| ≤
      22 / (signS : ℝ))
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ))
    (hisk_lo : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ))
    (hisk_hi : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ)) :
    let res := rat0Step tNum m thL ((n + 1) * (n + 1)) lk isk
    let t : ℝ := (tNum : ℝ) / 1024
    let k : ℝ := (n : ℝ) + 1
    |((res.1 : ℝ) - (res.2 : ℝ)) / (signS : ℝ) ^ 2 -
      k ^ (-(1 / 2 : ℝ)) * ratWeight0 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) *
        Real.cos (thetaMain t - t * Real.log k)| ≤
      (2 + 445 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
  intro res t k
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have ht_pos : 0 < t := by
    have : (180 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast rat_tNum_ge hm3 hAm htLo
    simp only [t]; linarith
  have hk_pos : 0 < k := by positivity
  obtain ⟨_, _, _, hangK_le, hangK_err, haw0_le, haw0_err⟩ :=
    rat_per_k_base hm3 hm8 hAm htLo htHi hn128 hlk_err hisk_lo hisk_hi
  set uS := (signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)
  set Sm := signS ^ m
  set w0 := (signS * Sm) / (Sm + uS ^ m)
  set angK := (tNum * lk) / 1024
  set diff := if angK ≤ thL then thL - angK else angK - thL
  set cs := (cosOnlyNat diff).1
  set ca := (cosOnlyNat diff).2
  set aw0 := (isk * w0) / signS
  set v := aw0 * ca
  have hres_eq : res = if cs then (v, 0) else (0, v) := rfl
  have hw_eq : ratWeight0 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) =
      1 / (1 + (2 * π * k ^ 2 / t) ^ m) := by
    rw [hAm]; exact ratWeight0_of_u ht_pos hk_pos
  have hcos_err : |signedVal cs ca / (signS : ℝ) - Real.cos (thetaMain t - t * Real.log k)| ≤
      428 / (signS : ℝ) := by
    have h1 := cosOnlyNat_diff_bounds hth_le hangK_le hth_err hangK_err
    have hper8 : Real.cos (thetaMain t + 8 * π - t * Real.log k) =
        Real.cos (thetaMain t - t * Real.log k) := by
      rw [show thetaMain t + 8 * π - t * Real.log k =
        (thetaMain t - t * Real.log k) + ((4 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    rw [hper8] at h1
    have h428 : ((369 : ℝ) + 22 + 37) / (signS : ℝ) = 428 / (signS : ℝ) := by ring
    rwa [h428] at h1
  have hpq : ((res.1 : ℝ) - (res.2 : ℝ)) / (signS : ℝ) ^ 2 =
      ((aw0 : ℝ) / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ)) := by
    rw [hres_eq]
    cases cs <;> simp [v, Nat.cast_mul] <;> ring
  rw [hpq, hw_eq]
  set s : ℝ := 1 / (1 + (2 * π * k ^ 2 / t) ^ m)
  set c : ℝ := Real.cos (thetaMain t - t * Real.log k)
  have hsp : ((aw0 : ℝ) / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ)) -
      k ^ (-(1 / 2 : ℝ)) * s * c =
      ((aw0 : ℝ) / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ) - c) +
        ((aw0 : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * s) * c := by ring
  rw [hsp]
  have htri := abs_add_le (((aw0 : ℝ) / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ) - c))
    (((aw0 : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * s) * c)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (aw0 : ℝ) / (signS : ℝ))] at htri
  have h1 : ((aw0 : ℝ) / (signS : ℝ)) * |signedVal cs ca / (signS : ℝ) - c| ≤
      k ^ (-(1 / 2 : ℝ)) * (428 / (signS : ℝ)) :=
    mul_le_mul haw0_le hcos_err (abs_nonneg _) (by positivity)
  have h2 : |(aw0 : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * s| * |c| ≤
      (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    calc _ ≤ ((2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ)) * 1 :=
          mul_le_mul haw0_err (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hrew : k ^ (-(1 / 2 : ℝ)) * (428 / (signS : ℝ)) +
      (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) =
      (2 + 445 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by ring
  linarith only [htri, h1, h2, hrew]

private lemma signedVal_ite_pair (b : Bool) (v : ℕ) :
    ((if b then v else 0 : ℕ) : ℝ) - ((if b then 0 else v : ℕ) : ℝ) = signedVal b v := by
  cases b <;> simp [signedVal_true, signedVal_false]

private lemma abs_signedVal_eq (b : Bool) (n : ℕ) : |signedVal b n| = (n : ℝ) := by
  cases b <;> simp [signedVal_true, signedVal_false]

private lemma signedVal_mul_sub (b1 b2 : Bool) (a b : ℕ) :
    signedVal (b1 != b2) (a * b) = -(signedVal b1 a * signedVal b2 b) := by
  cases b1 <;> cases b2 <;> simp [signedVal_true, signedVal_false]

private lemma signedVal_mul_add (b1 b2 : Bool) (a b : ℕ) :
    signedVal (b1 == b2) (a * b) = signedVal b1 a * signedVal b2 b := by
  cases b1 <;> cases b2 <;> simp [signedVal_true, signedVal_false]

private lemma signedVal_mul_nat (b : Bool) (a c : ℕ) :
    signedVal b (a * c) = (a : ℝ) * signedVal b c := by
  cases b <;> simp [signedVal_true, signedVal_false]

private lemma abs_signedVal_div_sub_mul_eq (b : Bool) (acim cim : ℕ) (r S : ℝ) :
    |signedVal b acim / S - r * (signedVal b cim / S)| =
      |(acim : ℝ) / S - r * ((cim : ℝ) / S)| := by
  cases b
  · simp only [signedVal_false, neg_div, mul_neg]
    rw [show -((acim : ℝ) / S) - -(r * ((cim : ℝ) / S)) = -((acim : ℝ) / S - r * ((cim : ℝ) / S))
      by ring, abs_neg]
  · simp only [signedVal_true]

private lemma abs_mul_sub_mul_le {a a' b b' M ea eb : ℝ}
    (haM : |a| ≤ M) (hea : |a - a'| ≤ ea) (hb1 : |b'| ≤ 1) (heb : |b - b'| ≤ eb) :
    |a * b - a' * b'| ≤ M * eb + ea := by
  have hsp : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [hsp]
  have htri := abs_add_le (a * (b - b')) ((a - a') * b')
  rw [abs_mul, abs_mul] at htri
  have h1 : |a| * |b - b'| ≤ M * eb :=
    mul_le_mul haM heb (abs_nonneg _) ((abs_nonneg a).trans haM)
  have h2 : |a - a'| * |b'| ≤ ea := by
    calc |a - a'| * |b'| ≤ ea * 1 := mul_le_mul hea hb1 (abs_nonneg _) ((abs_nonneg _).trans hea)
      _ = ea := mul_one ea
  linarith only [htri, h1, h2]

private lemma abs_sub_sub_le {a a' b b' ea eb : ℝ}
    (ha : |a - a'| ≤ ea) (hb : |b - b'| ≤ eb) :
    |(a - b) - (a' - b')| ≤ ea + eb := by
  rw [show (a - b) - (a' - b') = (a - a') - (b - b') by ring]
  exact (abs_sub (a - a') (b - b')).trans (add_le_add ha hb)

private lemma abs_add_sub_le {a a' b b' ea eb : ℝ}
    (ha : |a - a'| ≤ ea) (hb : |b - b'| ≤ eb) :
    |(a + b) - (a' + b')| ≤ ea + eb := by
  rw [show (a + b) - (a' + b') = (a - a') + (b - b') by ring]
  exact (abs_add_le (a - a') (b - b')).trans (add_le_add ha hb)

private lemma rat1_cim_bounds {tNum A m n uS isk : ℕ}
    (hm3 : 3 ≤ m) (hm8 : m ≤ 8) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum)
    (hisk_lo : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ))
    (hisk_hi : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ))
    (huS_err : |(uS : ℝ) / (signS : ℝ) -
        2 * π * ((n : ℝ) + 1) ^ 2 / ((tNum : ℝ) / 1024)| ≤ 2 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let k : ℝ := (n : ℝ) + 1
    let cimP := rat1Cim tNum A m uS
    let acim := (isk * cimP.2) / signS
    let cimR : ℝ :=
      (ratWeight1 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) -
        ratWeight2 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k))) / (4 * t)
    ((acim : ℝ) / (signS : ℝ)) ≤ k ^ (-(1 / 2 : ℝ)) / 25 ∧
      |signedVal cimP.1 acim / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * cimR| ≤
        (2 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
  intro t k cimP acim cimR
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have htNum_ge : 180 * 1024 ≤ tNum := rat_tNum_ge hm3 hAm htLo
  have htNum_pos : 0 < tNum := by omega
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have htA : 30 * (A : ℝ) ≤ t := by
    have : ((30 * A * 1024 : ℕ) : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast htLo
    push_cast at this; simp only [t]; linarith
  have ht_pos : 0 < t := by
    have : (180 : ℝ) ≤ (30 * (A : ℝ)) := by
      have : (6 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 6 ≤ A)
      linarith
    linarith
  have hk_pos : 0 < k := by positivity
  have hA_lo : (6 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 6 ≤ A)
  have hA_hi : (A : ℝ) ≤ 16 := by exact_mod_cast (by omega : A ≤ 16)
  set Sm := signS ^ m
  set um := uS ^ m
  set D := Sm + um
  set numA := (A + 1) * Sm
  set numB := (A - 1) * um
  set cimPos := cimP.1
  set cim := cimP.2
  set u : ℝ := 2 * π * k ^ 2 / t
  set s : ℝ := 1 / (1 + u ^ m)
  set sHat : ℝ := (Sm : ℝ) / (D : ℝ)
  have hD_pos : 0 < D := by
    have : 0 < Sm := by positivity [show 0 < signS by norm_num [signS_def]]
    omega
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hSmum_ne : (Sm : ℝ) + (um : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [pow_nonneg (by positivity : 0 ≤ u) m])
    (by positivity)
  have hsHat_eq : sHat = 1 / (1 + ((uS : ℝ) / (signS : ℝ)) ^ m) := by
    simp only [sHat, D, Sm, um]; push_cast
    have hSm_ne : (signS : ℝ) ^ m ≠ 0 := pow_ne_zero m hS.ne'
    rw [div_pow]; field_simp [hSm_ne]
  have hsHat0 : 0 ≤ sHat := by positivity
  have hsHat1 : sHat ≤ 1 := by
    rw [hsHat_eq]
    exact div_le_one_of_le₀
      (by linarith [pow_nonneg (by positivity : 0 ≤ (uS : ℝ) / (signS : ℝ)) m]) (by positivity)
  have hsHat_err : |sHat - s| ≤ 16 / (signS : ℝ) := by
    rw [hsHat_eq]
    have h1 := (abs_inv_one_add_pow_sub_le m (by positivity : 0 ≤ (uS : ℝ) / (signS : ℝ))
      (by positivity : 0 ≤ u)).trans (mul_le_mul_of_nonneg_left huS_err (Nat.cast_nonneg m))
    have hm8R : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    have h2 : (m : ℝ) * (2 / (signS : ℝ)) ≤ 16 / (signS : ℝ) := by
      rw [show (m : ℝ) * (2 / (signS : ℝ)) = (2 * (m : ℝ)) / (signS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hS.le
    exact h1.trans h2
  have hcimR_eq : cimR =
      ((A : ℝ) / (4 * t)) * (s * (1 - s) * (2 * (A : ℝ) * s - ((A : ℝ) - 1))) := by
    simp only [cimR, hAm]; exact ratWeight1_sub_ratWeight2_of_s ht_pos hk_pos
  set gHat : ℝ := ((A : ℝ) / (4 * t)) * (sHat * (1 - sHat) * (2 * (A : ℝ) * sHat - ((A : ℝ) - 1)))
  have hrat_gHat : gHat = (256 * (A : ℝ) * (Sm : ℝ) * (um : ℝ) * ((numA : ℝ) - (numB : ℝ))) /
      ((tNum : ℝ) * (D : ℝ) ^ 3) := by
    have h1ms : 1 - sHat = (um : ℝ) / (D : ℝ) := by
      simp only [sHat, D, Nat.cast_add]; field_simp [hSmum_ne]; ring
    have hlin : 2 * (A : ℝ) * sHat - ((A : ℝ) - 1) = ((numA : ℝ) - (numB : ℝ)) / (D : ℝ) := by
      simp only [sHat, numA, numB, D]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
      field_simp [hSmum_ne]; ring
    simp only [gHat, h1ms, hlin, sHat, t]
    field_simp [htNum_ne, hDR_pos.ne']; ring
  have hcim_div_err : |signedVal cimPos cim / (signS : ℝ) - gHat| ≤ 1 / (signS : ℝ) := by
    have hden_pos : 0 < tNum * D * D * D := by positivity
    have hD3 : ((tNum * D * D * D : ℕ) : ℝ) = (tNum : ℝ) * (D : ℝ) ^ 3 := by
      simp only [Nat.cast_mul]; ring
    by_cases hAB : numB ≤ numA
    · have hpair : cimP = (true, (signS * 256 * A * Sm * um * (numA - numB)) /
          (tNum * D * D * D)) := by
        have hdef : cimP = if numB ≤ numA then
            (true, (signS * 256 * A * Sm * um * (numA - numB)) / (tNum * D * D * D))
          else
            (false, (signS * 256 * A * Sm * um * (numB - numA)) / (tNum * D * D * D)) := rfl
        simpa only [hAB, ↓reduceIte] using hdef
      have hcpos : cimPos = true := congrArg Prod.fst hpair
      have hcim_eq : cim = (signS * 256 * A * Sm * um * (numA - numB)) / (tNum * D * D * D) :=
        congrArg Prod.snd hpair
      rw [hcpos, signedVal_true]
      have hle := natDiv_real_le (signS * 256 * A * Sm * um * (numA - numB)) (tNum * D * D * D)
      have hgt := natDiv_real_gt (signS * 256 * A * Sm * um * (numA - numB)) hden_pos
      have hr : ((signS * 256 * A * Sm * um * (numA - numB) : ℕ) : ℝ) /
          ((tNum * D * D * D : ℕ) : ℝ) / (signS : ℝ) = gHat := by
        rw [hD3, hrat_gHat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_sub hAB, Nat.cast_ofNat]
        field_simp [hS.ne', htNum_ne, hDR_pos.ne']
      have hhi : (cim : ℝ) / (signS : ℝ) ≤ gHat := by
        rw [hcim_eq, ← hr]; exact div_le_div_of_nonneg_right hle hS.le
      have hlo : gHat - 1 / (signS : ℝ) ≤ (cim : ℝ) / (signS : ℝ) := by
        rw [hcim_eq, ← hr, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hS.le
      rw [abs_le]; constructor <;> linarith only [hhi, hlo]
    · have hpair : cimP = (false, (signS * 256 * A * Sm * um * (numB - numA)) /
          (tNum * D * D * D)) := by
        have hdef : cimP = if numB ≤ numA then
            (true, (signS * 256 * A * Sm * um * (numA - numB)) / (tNum * D * D * D))
          else
            (false, (signS * 256 * A * Sm * um * (numB - numA)) / (tNum * D * D * D)) := rfl
        simpa only [hAB, ↓reduceIte] using hdef
      have hcpos : cimPos = false := congrArg Prod.fst hpair
      have hcim_eq : cim = (signS * 256 * A * Sm * um * (numB - numA)) / (tNum * D * D * D) :=
        congrArg Prod.snd hpair
      rw [hcpos, signedVal_false, neg_div]
      have hle := natDiv_real_le (signS * 256 * A * Sm * um * (numB - numA)) (tNum * D * D * D)
      have hgt := natDiv_real_gt (signS * 256 * A * Sm * um * (numB - numA)) hden_pos
      have hr : ((signS * 256 * A * Sm * um * (numB - numA) : ℕ) : ℝ) /
          ((tNum * D * D * D : ℕ) : ℝ) / (signS : ℝ) = -gHat := by
        rw [hD3, hrat_gHat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_sub (by omega : numA ≤ numB), Nat.cast_ofNat]
        field_simp [hS.ne', htNum_ne, hDR_pos.ne']; ring
      have hhi : (cim : ℝ) / (signS : ℝ) ≤ -gHat := by
        rw [hcim_eq, ← hr]; exact div_le_div_of_nonneg_right hle hS.le
      have hlo : -gHat - 1 / (signS : ℝ) ≤ (cim : ℝ) / (signS : ℝ) := by
        rw [hcim_eq, ← hr, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hS.le
      rw [abs_le]; constructor <;> linarith only [hhi, hlo]
  have hgHat_err : |gHat - cimR| ≤ 3 / (signS : ℝ) := by
    rw [hcimR_eq]
    have hdiff : gHat - ((A : ℝ) / (4 * t)) * (s * (1 - s) * (2 * (A : ℝ) * s - ((A : ℝ) - 1))) =
        ((A : ℝ) / (4 * t)) *
          (sHat * (1 - sHat) * (2 * (A : ℝ) * sHat - ((A : ℝ) - 1)) -
            s * (1 - s) * (2 * (A : ℝ) * s - ((A : ℝ) - 1))) := by simp only [gHat]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (A : ℝ) / (4 * t))]
    have hlip :=
      (ratWeight_g_lip (A := (A : ℝ)) (by linarith only [hA_lo]) hsHat0 hsHat1 hs0 hs1).trans
        (mul_le_mul_of_nonneg_left hsHat_err (by linarith only [hA_lo]))
    have hcoef : ((A : ℝ) / (4 * t)) * ((A : ℝ) + 1) ≤ 17 / 120 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [htA, hA_lo, hA_hi]
    calc ((A : ℝ) / (4 * t)) * |sHat * (1 - sHat) * (2 * (A : ℝ) * sHat - ((A : ℝ) - 1)) -
            s * (1 - s) * (2 * (A : ℝ) * s - ((A : ℝ) - 1))|
        ≤ ((A : ℝ) / (4 * t)) * (((A : ℝ) + 1) * (16 / (signS : ℝ))) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = (((A : ℝ) / (4 * t)) * ((A : ℝ) + 1)) * (16 / (signS : ℝ)) := by ring
      _ ≤ (17 / 120) * (16 / (signS : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ 3 / (signS : ℝ) := by
          rw [show (17 / 120 : ℝ) * (16 / (signS : ℝ)) = (17 * 16 / 120) / (signS : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hS.le
  have hcim_err : |signedVal cimPos cim / (signS : ℝ) - cimR| ≤ 4 / (signS : ℝ) := by
    calc |signedVal cimPos cim / (signS : ℝ) - cimR|
        ≤ |signedVal cimPos cim / (signS : ℝ) - gHat| + |gHat - cimR| := abs_sub_le _ _ _
      _ ≤ 1 / (signS : ℝ) + 3 / (signS : ℝ) := add_le_add hcim_div_err hgHat_err
      _ = 4 / (signS : ℝ) := by ring
  have hcimR_bd : |cimR| ≤ 1 / 50 := by
    simp only [cimR, abs_div, abs_of_pos (by positivity : 0 < 4 * t)]
    have h1 := abs_ratWeight1_sub_ratWeight2_le (A := (A : ℝ))
      (y := Real.log (Real.sqrt (t / (2 * π)) / k)) (by linarith only [hA_lo])
    calc |ratWeight1 (A : ℝ) _ - ratWeight2 (A : ℝ) _| / (4 * t)
        ≤ ((2 * (A : ℝ) + (A : ℝ) ^ 2) / 8) / (4 * t) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / 50 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [htA, hA_lo, hA_hi]
  have hcim_le : (cim : ℝ) / (signS : ℝ) ≤ 1 / 25 := by
    have habs : |signedVal cimPos cim / (signS : ℝ)| = (cim : ℝ) / (signS : ℝ) := by
      rw [abs_div, abs_signedVal_eq, abs_of_pos hS]
    have h4 : (4 : ℝ) / (signS : ℝ) ≤ 1 / 50 := by norm_num [signS_def]
    calc (cim : ℝ) / (signS : ℝ) = |signedVal cimPos cim / (signS : ℝ)| := habs.symm
      _ ≤ |signedVal cimPos cim / (signS : ℝ) - cimR| + |cimR| := by
          simpa using abs_add_le (signedVal cimPos cim / (signS : ℝ) - cimR) cimR
      _ ≤ 4 / (signS : ℝ) + 1 / 50 := add_le_add hcim_err hcimR_bd
      _ ≤ 1 / 25 := by linarith only [h4]
  have hacim_le : (acim : ℝ) / (signS : ℝ) ≤ k ^ (-(1 / 2 : ℝ)) / 25 := by
    have hle := natDiv_real_le (isk * cim) signS
    have h1 : (acim : ℝ) / (signS : ℝ) ≤ ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) := by
      have h := div_le_div_of_nonneg_right hle hS.le
      have hr : ((isk * cim : ℕ) : ℝ) / (signS : ℝ) / (signS : ℝ) =
          ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) := by rw [Nat.cast_mul]; ring
      linarith only [h, hr]
    have h2 : ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) ≤
        k ^ (-(1 / 2 : ℝ)) * (1 / 25) :=
      mul_le_mul (by linarith only [hisk_lo]) hcim_le (by positivity) (by positivity)
    linarith only [h1, h2, show k ^ (-(1 / 2 : ℝ)) * (1 / 25) = k ^ (-(1 / 2 : ℝ)) / 25 by ring]
  have hacim_err : |signedVal cimPos acim / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * cimR| ≤
      (2 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    have hle := natDiv_real_le (isk * cim) signS
    have hgt := natDiv_real_gt (isk * cim) (b := signS) (by norm_num [signS_def])
    have hdiv : |signedVal cimPos acim / (signS : ℝ) -
        ((isk : ℝ) / (signS : ℝ)) * (signedVal cimPos cim / (signS : ℝ))| ≤ 1 / (signS : ℝ) := by
      rw [abs_signedVal_div_sub_mul_eq]
      have hhi : (acim : ℝ) / (signS : ℝ) ≤
          ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) := by
        have h := div_le_div_of_nonneg_right hle hS.le
        have hr : ((isk * cim : ℕ) : ℝ) / (signS : ℝ) / (signS : ℝ) =
            ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) := by rw [Nat.cast_mul]; ring
        linarith only [h, hr]
      have hlo : ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ≤
          (acim : ℝ) / (signS : ℝ) := by
        have h := div_le_div_of_nonneg_right hgt.le hS.le
        have hr : (((isk * cim : ℕ) : ℝ) / (signS : ℝ) - 1) / (signS : ℝ) =
            ((isk : ℝ) / (signS : ℝ)) * ((cim : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) := by
          rw [Nat.cast_mul]; ring
        linarith only [h, hr]
      rw [abs_le]; constructor <;> linarith only [hhi, hlo]
    have hprod : |((isk : ℝ) / (signS : ℝ)) * (signedVal cimPos cim / (signS : ℝ)) -
        k ^ (-(1 / 2 : ℝ)) * cimR| ≤ (1 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
      have hisk_abs : |(isk : ℝ) / (signS : ℝ)| ≤ k ^ (-(1 / 2 : ℝ)) := by
        rw [abs_of_nonneg (by positivity)]; linarith only [hisk_lo]
      have hisk_err : |(isk : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ))| ≤ 1 / (signS : ℝ) := by
        have h1S : (0 : ℝ) < 1 / (signS : ℝ) := by positivity
        exact abs_le.mpr ⟨by linarith only [hisk_hi], by linarith only [hisk_lo, h1S]⟩
      have hcimR_le1 : |cimR| ≤ 1 := hcimR_bd.trans (by norm_num)
      have hpm := abs_mul_sub_mul_le hisk_abs hisk_err hcimR_le1 hcim_err
      exact hpm.trans_eq (by ring)
    calc |signedVal cimPos acim / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * cimR|
        ≤ |signedVal cimPos acim / (signS : ℝ) -
            ((isk : ℝ) / (signS : ℝ)) * (signedVal cimPos cim / (signS : ℝ))| +
          |((isk : ℝ) / (signS : ℝ)) * (signedVal cimPos cim / (signS : ℝ)) -
            k ^ (-(1 / 2 : ℝ)) * cimR| := abs_sub_le _ _ _
      _ ≤ 1 / (signS : ℝ) + (1 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := add_le_add hdiv hprod
      _ = (2 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by ring
  exact ⟨hacim_le, hacim_err⟩

private lemma rat1Combine_re_im (isk w0 : ℕ) (cimP : Bool × ℕ) (trig : Bool × ℕ × Bool × ℕ) :
    let r := rat1Combine isk w0 cimP trig
    let aw0 := (isk * w0) / signS
    let acim := (isk * cimP.2) / signS
    ((r.1 : ℝ) - (r.2.1 : ℝ)) / (signS : ℝ) ^ 2 =
      ((aw0 : ℝ) / (signS : ℝ)) * (signedVal trig.1 trig.2.1 / (signS : ℝ)) -
        (signedVal cimP.1 acim / (signS : ℝ)) * (signedVal trig.2.2.1 trig.2.2.2 / (signS : ℝ)) ∧
    ((r.2.2.1 : ℝ) - (r.2.2.2 : ℝ)) / (signS : ℝ) ^ 2 =
      ((aw0 : ℝ) / (signS : ℝ)) * (signedVal trig.2.2.1 trig.2.2.2 / (signS : ℝ)) +
        (signedVal cimP.1 acim / (signS : ℝ)) * (signedVal trig.1 trig.2.1 / (signS : ℝ)) := by
  rcases cimP with ⟨cimPos, cim⟩
  rcases trig with ⟨cs, ca, ss, sa⟩
  dsimp only [rat1Combine]
  set aw0 := (isk * w0) / signS
  set acim := (isk * cim) / signS
  constructor
  · have hnum :
        (((if cs then aw0 * ca else 0) + (if cimPos != ss then acim * sa else 0) : ℕ) : ℝ) -
        (((if cs then 0 else aw0 * ca) + (if cimPos != ss then 0 else acim * sa) : ℕ) : ℝ) =
        (aw0 : ℝ) * signedVal cs ca - signedVal cimPos acim * signedVal ss sa := by
      rw [Nat.cast_add, Nat.cast_add]
      have h1 := signedVal_ite_pair cs (aw0 * ca)
      have h2 := signedVal_ite_pair (cimPos != ss) (acim * sa)
      rw [signedVal_mul_nat] at h1
      rw [signedVal_mul_sub] at h2
      linarith
    rw [hnum]; ring
  · have hnum :
        (((if ss then aw0 * sa else 0) + (if cimPos == cs then acim * ca else 0) : ℕ) : ℝ) -
        (((if ss then 0 else aw0 * sa) + (if cimPos == cs then 0 else acim * ca) : ℕ) : ℝ) =
        (aw0 : ℝ) * signedVal ss sa + signedVal cimPos acim * signedVal cs ca := by
      rw [Nat.cast_add, Nat.cast_add]
      have h1 := signedVal_ite_pair ss (aw0 * sa)
      have h2 := signedVal_ite_pair (cimPos == cs) (acim * ca)
      rw [signedVal_mul_nat] at h1
      rw [signedVal_mul_add] at h2
      linarith
    rw [hnum]; ring

private lemma rat1_combine_err_aux {aw0 acim ca sa : ℕ} {cimPos cs ss : Bool}
    {k w0R cimR φ : ℝ} (hk_pos : 0 < k)
    (haw0_le : (aw0 : ℝ) / (signS : ℝ) ≤ k ^ (-(1 / 2 : ℝ)))
    (haw0_err : |(aw0 : ℝ) / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * w0R| ≤
      (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ))
    (hacim_le : (acim : ℝ) / (signS : ℝ) ≤ k ^ (-(1 / 2 : ℝ)) / 25)
    (hacim_err : |signedVal cimPos acim / (signS : ℝ) - k ^ (-(1 / 2 : ℝ)) * cimR| ≤
      (2 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ))
    (hcos : |signedVal cs ca / (signS : ℝ) - Real.cos φ| ≤ 101 / (signS : ℝ))
    (hsin : |signedVal ss sa / (signS : ℝ) - Real.sin φ| ≤ 101 / (signS : ℝ)) :
    |((aw0 : ℝ) / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ)) -
        (signedVal cimPos acim / (signS : ℝ)) * (signedVal ss sa / (signS : ℝ)) -
        k ^ (-(1 / 2 : ℝ)) * (w0R * Real.cos φ - cimR * Real.sin φ)| ≤
        (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) ∧
      |((aw0 : ℝ) / (signS : ℝ)) * (signedVal ss sa / (signS : ℝ)) +
        (signedVal cimPos acim / (signS : ℝ)) * (signedVal cs ca / (signS : ℝ)) -
        k ^ (-(1 / 2 : ℝ)) * (w0R * Real.sin φ + cimR * Real.cos φ)| ≤
        (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have haw0_abs : |(aw0 : ℝ) / (signS : ℝ)| ≤ k ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; exact haw0_le
  have hacim_abs : |signedVal cimPos acim / (signS : ℝ)| ≤ k ^ (-(1 / 2 : ℝ)) / 25 := by
    rw [abs_div, abs_signedVal_eq, abs_of_pos hS]; exact hacim_le
  have hprod_w0 : ∀ (bt : Bool) (mt : ℕ) (tv : ℝ),
      |signedVal bt mt / (signS : ℝ) - tv| ≤ 101 / (signS : ℝ) → |tv| ≤ 1 →
      |((aw0 : ℝ) / (signS : ℝ)) * (signedVal bt mt / (signS : ℝ)) -
        k ^ (-(1 / 2 : ℝ)) * (w0R * tv)| ≤ (2 + 118 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    intro bt mt tv htv htv1
    rw [← mul_assoc]
    exact (abs_mul_sub_mul_le haw0_abs haw0_err htv1 htv).trans_eq (by ring)
  have hprod_cim : ∀ (bt : Bool) (mt : ℕ) (tv : ℝ),
      |signedVal bt mt / (signS : ℝ) - tv| ≤ 101 / (signS : ℝ) → |tv| ≤ 1 →
      |(signedVal cimPos acim / (signS : ℝ)) * (signedVal bt mt / (signS : ℝ)) -
        k ^ (-(1 / 2 : ℝ)) * (cimR * tv)| ≤ (2 + 9 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    intro bt mt tv htv htv1
    rw [← mul_assoc]
    refine (abs_mul_sub_mul_le hacim_abs hacim_err htv1 htv).trans ?_
    have hk_pos' : (0 : ℝ) < k ^ (-(1 / 2 : ℝ)) := by positivity
    rw [show k ^ (-(1 / 2 : ℝ)) / 25 * (101 / (signS : ℝ)) +
        (2 + 4 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) =
        (2 + (101 / 25 + 4) * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [hk_pos']) hS.le
  have h127 : (2 + 118 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) +
      (2 + 9 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) =
      (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by ring
  constructor
  · rw [mul_sub, ← h127]
    exact abs_sub_sub_le
      (hprod_w0 cs ca (Real.cos φ) hcos (Real.abs_cos_le_one _))
      (hprod_cim ss sa (Real.sin φ) hsin (Real.abs_sin_le_one _))
  · rw [mul_add, ← h127]
    exact abs_add_sub_le
      (hprod_w0 ss sa (Real.sin φ) hsin (Real.abs_sin_le_one _))
      (hprod_cim cs ca (Real.cos φ) hcos (Real.abs_cos_le_one _))

theorem rat1_term_err {tNum A m thL n lk isk : ℕ}
    (hm3 : 3 ≤ m) (hm8 : m ≤ 8) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) (htHi : tNum ≤ 9019 * 1024) (hn128 : n < 128)
    (hth_le : thL ≤ 10 ^ 6 * signSL)
    (hth_err : |(thL : ℝ) / (signSL : ℝ) - (thetaMain ((tNum : ℝ) / 1024) + 8 * π)| ≤
      22 / (signS : ℝ))
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ))
    (hisk_lo : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ))
    (hisk_hi : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (isk : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ)) :
    let res := rat1Step tNum A m thL ((n + 1) * (n + 1)) lk isk
    let t : ℝ := (tNum : ℝ) / 1024
    let k : ℝ := (n : ℝ) + 1
    let w0R : ℝ := ratWeight0 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k))
    let cimR : ℝ :=
      (ratWeight1 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) -
        ratWeight2 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k))) / (4 * t)
    let φ : ℝ := thetaMain t - t * Real.log k
    |((res.1 : ℝ) - (res.2.1 : ℝ)) / (signS : ℝ) ^ 2 -
        k ^ (-(1 / 2 : ℝ)) * (w0R * Real.cos φ - cimR * Real.sin φ)| ≤
        (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) ∧
      |((res.2.2.1 : ℝ) - (res.2.2.2 : ℝ)) / (signS : ℝ) ^ 2 -
        k ^ (-(1 / 2 : ℝ)) * (w0R * Real.sin φ + cimR * Real.cos φ)| ≤
        (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
  intro res t k w0R cimR φ
  have ht_pos : 0 < t := by
    have : (180 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast rat_tNum_ge hm3 hAm htLo
    simp only [t]; linarith
  have hk_pos : 0 < k := by positivity
  obtain ⟨huS_err, _, _, hangK_le, hangK_err, haw0_le, haw0_err⟩ :=
    rat_per_k_base hm3 hm8 hAm htLo htHi hn128 hlk_err hisk_lo hisk_hi
  obtain ⟨hacim_le, hacim_err⟩ :=
    rat1_cim_bounds hm3 hm8 hAm htLo hisk_lo hisk_hi huS_err
  have hreim := rat1Combine_re_im isk
    ((signS * signS ^ m) / (signS ^ m +
      ((signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)) ^ m))
    (rat1Cim tNum A m ((signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)))
    (cosSinDiffNat thL ((tNum * lk) / 1024))
  have hw0R_eq : w0R = 1 / (1 + (2 * π * k ^ 2 / t) ^ m) := by
    simp only [w0R, hAm]; exact ratWeight0_of_u ht_pos hk_pos
  have haw0_err' :
      |((((isk * ((signS * signS ^ m) / (signS ^ m +
        ((signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)) ^ m))) / signS : ℕ) : ℝ) /
        (signS : ℝ)) - k ^ (-(1 / 2 : ℝ)) * w0R| ≤
        (2 + 17 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
    rw [hw0R_eq]; exact haw0_err
  have htrig :
      |signedVal (cosSinDiffNat thL ((tNum * lk) / 1024)).1
          (cosSinDiffNat thL ((tNum * lk) / 1024)).2.1 / (signS : ℝ) - Real.cos φ| ≤
        101 / (signS : ℝ) ∧
      |signedVal (cosSinDiffNat thL ((tNum * lk) / 1024)).2.2.1
          (cosSinDiffNat thL ((tNum * lk) / 1024)).2.2.2 / (signS : ℝ) - Real.sin φ| ≤
        101 / (signS : ℝ) := by
    have h1 := cosSinNat_diff_bounds hth_le hangK_le hth_err hangK_err
    dsimp only at h1
    have hpc : Real.cos (thetaMain t + 8 * π - t * Real.log k) = Real.cos φ := by
      rw [show thetaMain t + 8 * π - t * Real.log k =
        φ + ((4 : ℕ) : ℝ) * (2 * π) by simp only [φ]; push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    have hps : Real.sin (thetaMain t + 8 * π - t * Real.log k) = Real.sin φ := by
      rw [show thetaMain t + 8 * π - t * Real.log k =
        φ + ((4 : ℕ) : ℝ) * (2 * π) by simp only [φ]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
    rw [hpc, hps] at h1
    have h101 : ((42 : ℝ) + 22 + 37) / (signS : ℝ) = 101 / (signS : ℝ) := by ring
    rw [h101] at h1
    exact h1
  have hcomb := rat1_combine_err_aux hk_pos haw0_le haw0_err' hacim_le hacim_err htrig.1 htrig.2
  have hres_eq : res = rat1Combine isk
      ((signS * signS ^ m) / (signS ^ m +
        ((signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)) ^ m))
      (rat1Cim tNum A m ((signTwoPiL * 1024 * ((n + 1) * (n + 1))) / (tNum * signSPerL)))
      (cosSinDiffNat thL ((tNum * lk) / 1024)) := rfl
  rw [hres_eq]
  exact ⟨by rw [hreim.1]; exact hcomb.1, by rw [hreim.2]; exact hcomb.2⟩

end ExplicitPrimeAbundancy
