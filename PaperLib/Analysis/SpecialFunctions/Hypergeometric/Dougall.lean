module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Bilateral Pochhammer Symbols, Dougall's `₂H₂` Summation, and the Gamma Log-Zeta Series

This module develops bilateral Pochhammer symbols, Dougall's bilateral `₂H₂(a, b; c, d; 1)`
summation theorem, and the complex logarithmic-zeta power series for the Gamma function on the open
unit disk:

1. **Bilateral Pochhammer symbols (`Hypergeometric.bilateralPochhammer`)**:
   - algebraic definition over any field extending `(a)_n` to `n : ℤ` via
     `(-1)^m / (1 - a)_m` at negative indices;
   - step recurrence, reflection quotient identity, and complex Gamma representations.
2. **Dougall's bilateral `₂H₂` summation**:
   - pole-free regularized bilateral Gamma summation on the half-space `1 < (c + d - a - b).re`
     proved via circle Fourier convolution and four-variable analytic continuation;
   - quotient bilateral Pochhammer summation formulas (`Complex.hasSum_bilateralPochhammer_dougall`
     and `Complex.tsum_bilateralPochhammer_dougall`) together with concrete evaluation and boundary
     divergence witnesses.
3. **Complex Gamma log-zeta power series on `‖z‖ < 1`**:
   - exponential zeta power series for `Γ(1 - z)` and `(exp(γ z) * Γ(1 + z))⁻¹`, and the
     regularized Euler reflection product `sin(π z) / (π z)`.

## Main declarations

* `Hypergeometric.bilateralPochhammer`, `Hypergeometric.mul_bilateralPochhammer_eq_add_one`,
  `Hypergeometric.mul_bilateralPochhammer_eq_add_one_of_ne_zero`,
  `Hypergeometric.bilateralPochhammer_neg_natCast_div`,
  `Hypergeometric.bilateralPochhammer_ne_zero`,
  `Hypergeometric.bilateralPochhammer_eq_neg_one_zpow_mul_Gamma`,
  `Hypergeometric.bilateralPochhammer_eq_Gamma_div_Gamma`,
  `Hypergeometric.bilateralPochhammer_mul_div_mul_eq_Gamma`.
* `Complex.summable_norm_dougallRegularized`, `Complex.hasSum_dougallRegularized`,
  `Complex.tsum_dougallRegularized`, `Complex.hasSum_bilateralPochhammer_dougall_regularized`,
  `Complex.hasSum_bilateralPochhammer_dougall`, `Complex.tsum_bilateralPochhammer_dougall`,
  `Complex.tsum_bilateralPochhammer_dougall_zero_zero_three_halves`,
  `Complex.not_summable_bilateralPochhammer_dougall_zero_zero_half`.
* `Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta`,
  `Complex.inv_exp_mul_Gamma_one_add_eq_exp_tsum_riemannZeta`,
  `Complex.inv_exp_mul_Gamma_one_add_mul_one_sub`.

## References

* Takumi Maesaka, Masataka Ono, *A generating function identity for finite and symmetric
  multiple zeta values via Dougall's bilateral ${}_2H_2$ summation*, arXiv:2610.17957 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics Nat Topology

namespace Hypergeometric

/-- **Bilateral Pochhammer symbol** `(a)_n` for `a` in a field `K` and `n : ℤ`: equal to the rising
factorial `(ascPochhammer K n).eval a` for `n ≥ 0`, and to `(-1)^(m + 1) / (1 - a)_{m + 1}` at
`n = -(m + 1)`. -/
def bilateralPochhammer {K : Type*} [Field K] (a : K) : ℤ → K
  | Int.ofNat n => (ascPochhammer K n).eval a
  | Int.negSucc m => (-1 : K) ^ (m + 1) / (ascPochhammer K (m + 1)).eval (1 - a)

theorem bilateralPochhammer_def {K : Type*} [Field K] (a : K) (n : ℤ) :
    bilateralPochhammer a n =
      match n with
      | Int.ofNat k => (ascPochhammer K k).eval a
      | Int.negSucc m => (-1 : K) ^ (m + 1) / (ascPochhammer K (m + 1)).eval (1 - a) := by rfl

@[simp, grind =]
theorem bilateralPochhammer_zero {K : Type*} [Field K] (a : K) : bilateralPochhammer a 0 = 1 := by
  simp [bilateralPochhammer]

@[simp, grind =]
theorem bilateralPochhammer_natCast {K : Type*} [Field K] (a : K) (n : ℕ) :
    bilateralPochhammer a (n : ℤ) = (ascPochhammer K n).eval a := by rfl

@[simp, grind =]
theorem bilateralPochhammer_negSucc {K : Type*} [Field K] (a : K) (m : ℕ) :
    bilateralPochhammer a (Int.negSucc m) =
      (-1 : K) ^ (m + 1) / (ascPochhammer K (m + 1)).eval (1 - a) := by rfl

/-- Evaluation of `bilateralPochhammer` at negated natural numbers `-(n : ℤ)`. -/
theorem bilateralPochhammer_neg_natCast {K : Type*} [Field K] (a : K) (n : ℕ) :
    bilateralPochhammer a (-(n : ℤ)) = (-1 : K) ^ n / (ascPochhammer K n).eval (1 - a) := by
  cases n with | zero => simp | succ m => rfl

@[simp, grind =]
theorem bilateralPochhammer_one {K : Type*} [Field K] (a : K) : bilateralPochhammer a 1 = a := by
  simpa using bilateralPochhammer_natCast a 1

@[simp, grind =]
theorem bilateralPochhammer_neg_one {K : Type*} [Field K] (a : K) :
    bilateralPochhammer a (-1) = -1 / (1 - a) := by
  simpa using bilateralPochhammer_neg_natCast a 1

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

/-- Step recurrence `(a + n) * bilateralPochhammer a n = bilateralPochhammer a (n + 1)` away from
denominator poles at negative indices. -/
theorem mul_bilateralPochhammer_eq_add_one {K : Type*} [Field K] (a : K) (n : ℤ)
    (hn : ∀ m : ℕ, n = Int.negSucc m → (ascPochhammer K (m + 1)).eval (1 - a) ≠ 0) :
    (a + n) * bilateralPochhammer a n = bilateralPochhammer a (n + 1) := by
  cases n with
  | ofNat k =>
    have h1 : ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [Int.ofNat_eq_natCast, h1, bilateralPochhammer_natCast, bilateralPochhammer_natCast,
      Int.cast_natCast, ascPochhammer_succ_eval, mul_comm]
  | negSucc m =>
    have hp1 : (ascPochhammer K (m + 1)).eval (1 - a) ≠ 0 := hn m rfl
    rw [ascPochhammer_succ_eval] at hp1
    have hpm := left_ne_zero_of_mul hp1
    have hfac := right_ne_zero_of_mul hp1
    have hsucc : Int.negSucc m + 1 = -((m : ℤ)) := by omega
    have ha : a + (-(m + 1 : ℕ) : K) = -(1 - a + (m : K)) := by push_cast; ring
    rw [bilateralPochhammer_negSucc, hsucc, bilateralPochhammer_neg_natCast,
      ascPochhammer_succ_eval, Int.cast_negSucc, ha, pow_succ]
    field_simp [hpm, hfac]

/-- Step recurrence `(a + n) * bilateralPochhammer a n = bilateralPochhammer a (n + 1)` under
global absence of poles `∀ k : ℕ, 1 - a + k ≠ 0`. -/
theorem mul_bilateralPochhammer_eq_add_one_of_ne_zero {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (n : ℤ) :
    (a + n) * bilateralPochhammer a n = bilateralPochhammer a (n + 1) :=
  mul_bilateralPochhammer_eq_add_one a n fun _ _ ↦ ascPochhammer_eval_ne_zero fun k _ ↦ ha k

/-- Quotient identity at negative integer indices:
`bilateralPochhammer a (-n) / bilateralPochhammer (1 - c) (-n) = (c)_n / (1 - a)_n` over any field
`K` (including at poles, where both sides vanish). -/
theorem bilateralPochhammer_neg_natCast_div {K : Type*} [Field K] (a c : K) (n : ℕ) :
    bilateralPochhammer a (-(n : ℤ)) / bilateralPochhammer (1 - c) (-(n : ℤ)) =
      (ascPochhammer K n).eval c / (ascPochhammer K n).eval (1 - a) := by
  have hne : (-1 : K) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [bilateralPochhammer_neg_natCast, bilateralPochhammer_neg_natCast, sub_sub_cancel,
    div_div_div_eq, mul_comm ((ascPochhammer K n).eval (1 - a)), mul_div_mul_left _ _ hne]

/-- Nonvanishing of `bilateralPochhammer c n` when `c + m ≠ 0` for all `m : ℤ`. -/
theorem bilateralPochhammer_ne_zero {K : Type*} [Field K] [CharZero K] {c : K}
    (hc : ∀ m : ℤ, c + m ≠ 0) (n : ℤ) : bilateralPochhammer c n ≠ 0 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, bilateralPochhammer_natCast]
    exact ascPochhammer_eval_ne_zero fun j _ ↦ by simpa using hc j
  | negSucc m =>
    rw [bilateralPochhammer_negSucc]
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (ascPochhammer_eval_ne_zero fun j _ hj ↦
        hc (-(j + 1 : ℤ)) (by push_cast; linear_combination -hj))

/-- **Complex Gamma reflection bridge for `bilateralPochhammer`**: if `1 - a + k ≠ 0` for all
`k : ℕ`, then `bilateralPochhammer a n = (-1)^n * Γ(1 - a) * (1 / Γ(1 - a - n))` for every
`n : ℤ`. -/
theorem bilateralPochhammer_eq_neg_one_zpow_mul_Gamma {a : ℂ}
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (n : ℤ) :
    bilateralPochhammer a n =
      (-1 : ℂ) ^ n * Complex.Gamma (1 - a) * (1 / Complex.Gamma (1 - a - n)) := by
  have ha_np : ∀ k : ℕ, 1 - a ≠ -(k : ℂ) := fun k hk ↦ ha k (by linear_combination hk)
  have hGa : Complex.Gamma (1 - a) ≠ 0 := Complex.Gamma_ne_zero ha_np
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, bilateralPochhammer_natCast, zpow_natCast, Int.cast_natCast]
    induction k with
    | zero => simp [mul_inv_cancel₀ hGa]
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, pow_succ, one_div, one_div]
      have hstep := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - a - (k + 1 : ℕ))
      rw [show 1 - a - ((k + 1 : ℕ) : ℂ) + 1 = 1 - a - (k : ℂ) by push_cast; ring] at hstep
      rw [hstep, show 1 - a - ((k + 1 : ℕ) : ℂ) = -(a + (k : ℂ)) by push_cast; ring]; ring
  | negSucc m =>
    rw [bilateralPochhammer_negSucc, Int.cast_negSucc,
      show 1 - a - (-(m + 1 : ℕ) : ℂ) = (1 - a) + ((m + 1 : ℕ) : ℂ) by ring,
      (div_eq_iff hGa).mp (Complex.Gamma_add_nat_div_Gamma_eq (1 - a) ha_np),
      show (-1 : ℂ) ^ Int.negSucc m = (-1 : ℂ) ^ (m + 1) by
        rw [Int.negSucc_eq, zpow_neg, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
          zpow_natCast, ← inv_pow, inv_neg, inv_one]]
    have hpoch_ne := ascPochhammer_eval_ne_zero (n := m + 1) fun k _ ↦ ha k
    field_simp [hGa, hpoch_ne]

/-- **Complex Gamma ratio bridge for `bilateralPochhammer`**: if `c + m ≠ 0` for all `m : ℤ`, then
`bilateralPochhammer c n = Γ(c + n) / Γ(c)` for every `n : ℤ`. -/
theorem bilateralPochhammer_eq_Gamma_div_Gamma {c : ℂ}
    (hc : ∀ m : ℤ, c + m ≠ 0) (n : ℤ) :
    bilateralPochhammer c n = Complex.Gamma (c + n) / Complex.Gamma c := by
  have hc_np : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ hc k (by push_cast; linear_combination hk)
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero hc_np
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, bilateralPochhammer_natCast, Int.cast_natCast]
    exact (Complex.Gamma_add_nat_div_Gamma_eq c hc_np).symm
  | negSucc m =>
    have hpos := bilateralPochhammer_eq_neg_one_zpow_mul_Gamma
      (a := 1 - c) (fun k ↦ by rw [sub_sub_cancel]; exact hc k) ((m + 1 : ℕ) : ℤ)
    rw [bilateralPochhammer_natCast, zpow_natCast, Int.cast_natCast, sub_sub_cancel,
      show c - ((m + 1 : ℕ) : ℂ) = c + Int.negSucc m by rw [Int.cast_negSucc]; ring] at hpos
    have hGcn : Complex.Gamma (c + Int.negSucc m) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦
      hc (Int.negSucc m + k) (by push_cast at hk ⊢; linear_combination hk)
    rw [bilateralPochhammer_negSucc, hpos, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hGc)
        (one_div_ne_zero hGcn)) hGc]
    field_simp [hGcn]

/-- **Bilateral `${}_2H_2` summand in terms of reciprocal Gamma factors**: away from the poles of
`Γ(1 - a)`, `Γ(1 - b)`, and `Γ(c + m)`, `Γ(d + m)`, the quotient
`(bilateralPochhammer a n * bilateralPochhammer b n) /`
`(bilateralPochhammer c n * bilateralPochhammer d n)` equals
`Γ(c) * Γ(d) * Γ(1 - a) * Γ(1 - b)` times the regularized four-Gamma product. -/
theorem bilateralPochhammer_mul_div_mul_eq_Gamma {a b c d : ℂ}
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (hb : ∀ k : ℕ, 1 - b + k ≠ 0)
    (hc : ∀ m : ℤ, c + m ≠ 0) (hd : ∀ m : ℤ, d + m ≠ 0) (n : ℤ) :
    (bilateralPochhammer a n * bilateralPochhammer b n) /
        (bilateralPochhammer c n * bilateralPochhammer d n) =
      Complex.Gamma c * Complex.Gamma d * Complex.Gamma (1 - a) * Complex.Gamma (1 - b) *
        ((1 / Complex.Gamma (1 - a - n)) * (1 / Complex.Gamma (1 - b - n)) *
          (1 / Complex.Gamma (c + n)) * (1 / Complex.Gamma (d + n))) := by
  have hne : ∀ {w : ℂ}, (∀ m : ℤ, w + m ≠ 0) → ∀ m : ℤ, Complex.Gamma (w + m) ≠ 0 :=
    fun hw m ↦ Complex.Gamma_ne_zero fun k hk ↦ hw (m + k) (by push_cast; linear_combination hk)
  have hGc : Complex.Gamma c ≠ 0 := by simpa using hne hc 0
  have hGd : Complex.Gamma d ≠ 0 := by simpa using hne hd 0
  have hsign : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [sq, ← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  rw [bilateralPochhammer_eq_neg_one_zpow_mul_Gamma ha n,
    bilateralPochhammer_eq_neg_one_zpow_mul_Gamma hb n,
    bilateralPochhammer_eq_Gamma_div_Gamma hc n, bilateralPochhammer_eq_Gamma_div_Gamma hd n]
  field_simp [hGc, hGd, hne hc n, hne hd n]
  linear_combination Complex.Gamma (1 - a) * Complex.Gamma (1 - b) *
    (Complex.Gamma (1 - a - n))⁻¹ * (Complex.Gamma (1 - b - n))⁻¹ * hsign

end Hypergeometric

/-! ### 2. Dougall's Bilateral `₂H₂` Summation -/

namespace Complex

private def dougallTerm (a b c d : ℂ) (n : ℤ) : ℂ :=
  (1 / Gamma (1 - a - n)) * (1 / Gamma (1 - b - n)) *
    (1 / Gamma (c + n)) * (1 / Gamma (d + n))

private lemma one_div_Gamma_eq_sin_mul_Gamma {z : ℂ} (hz : 0 < z.re) :
    1 / Gamma (1 - z) = sin (Real.pi * z) / Real.pi * Gamma z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hsin : sin (Real.pi * z) = 0
  · rw [hsin, zero_div, zero_mul]
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
    have hz_eq : z = k := mul_left_cancel₀ hpi (by linear_combination hk)
    rw [hz_eq] at hz ⊢
    cases k with
    | ofNat m =>
      cases m with
      | zero => simp at hz
      | succ m =>
        rw [Int.ofNat_eq_natCast, Int.cast_natCast,
          show (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring,
          Gamma_neg_nat_eq_zero, div_zero]
    | negSucc m =>
      rw [Int.cast_negSucc, neg_re, natCast_re] at hz; linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  · have href := Gamma_mul_Gamma_one_sub z
    have hG1 : Gamma (1 - z) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at href; exact div_ne_zero hpi hsin href.symm
    rw [div_eq_iff hG1]
    have hmul : sin (Real.pi * z) / (Real.pi : ℂ) * (Gamma z * Gamma (1 - z)) = 1 := by
      rw [href]; field_simp [hpi, hsin]
    linear_combination -hmul

private lemma norm_one_add_cpow_le {z α : ℂ} (hz : ‖z‖ ≤ 1) (hα : 0 < α.re) :
    ‖(1 + z) ^ α‖ ≤ (2 : ℝ) ^ α.re * Real.exp (Real.pi / 2 * |α.im|) := by
  have hre : 0 ≤ (1 + z).re := by
    rw [add_re, one_re]; linarith [neg_le_of_abs_le ((abs_re_le_norm z).trans hz)]
  have hnorm_le : ‖1 + z‖ ≤ 2 := (norm_add_le 1 z).trans (by rw [norm_one]; linarith)
  have hexp_le : -((1 + z).arg * α.im) ≤ Real.pi / 2 * |α.im| :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (abs_arg_le_pi_div_two_iff.mpr hre) (abs_nonneg _)))
  calc ‖(1 + z) ^ α‖
      ≤ ‖1 + z‖ ^ α.re / Real.exp ((1 + z).arg * α.im) := norm_cpow_le (1 + z) α
    _ = ‖1 + z‖ ^ α.re * Real.exp (-((1 + z).arg * α.im)) := by rw [div_eq_mul_inv, ← Real.exp_neg]
    _ ≤ (2 : ℝ) ^ α.re * Real.exp (Real.pi / 2 * |α.im|) :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα.le)
          (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (by positivity)

private lemma ascPochhammer_eval_add_nat (m n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]; ring

private lemma neg_one_pow_mul_ringChoose_eq (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hprev : (ascPochhammer ℂ n).eval a = (-1 : ℂ) ^ n * (n ! : ℂ) * Ring.choose (-a) n := by
      linear_combination -(eq_div_iff hn |>.mp ih)
    have hchoose : (n + 1 : ℂ) * Ring.choose (-a) (n + 1) = Ring.choose (-a) n * (-a - n) := by
      simpa [Ring.choose_one_right, add_sub_cancel_left, Nat.choose_succ_self_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) - (a + (n : ℂ)) * hprev

private lemma ringChoose_eq_neg_one_pow_mul_ascPochhammer (x : ℂ) (j : ℕ) :
    Ring.choose x j = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval (-x) / (j ! : ℂ) := by
  have h := neg_one_pow_mul_ringChoose_eq (-x) j; rw [neg_neg] at h
  have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : ℂ) ^ j * h - Ring.choose x j * hsq

private lemma ringChoose_eq_Gamma_div (α : ℂ) (hα : 0 < α.re) (n : ℕ) :
    Ring.choose α n = Gamma (1 + α) / (Gamma (n + 1) * Gamma (1 + α - n)) := by
  have hha : ∀ k : ℕ, 1 - (-α) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [sub_neg_eq_add, add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbp := Hypergeometric.bilateralPochhammer_eq_neg_one_zpow_mul_Gamma hha (n : ℤ)
  rw [Hypergeometric.bilateralPochhammer_natCast, zpow_natCast, Int.cast_natCast,
    sub_neg_eq_add] at hbp
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [ringChoose_eq_neg_one_pow_mul_ascPochhammer α n, hbp, Gamma_nat_eq_factorial n]
  calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * Gamma (1 + α) * (1 / Gamma (1 + α - n))) / (n ! : ℂ)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Gamma (1 + α) / ((n ! : ℂ) * Gamma (1 + α - n))) := by ring
    _ = Gamma (1 + α) / ((n ! : ℂ) * Gamma (1 + α - n)) := by rw [hsq, one_mul]

private lemma hasSum_one_add_cpow (α : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose α n * w ^ n) ((1 + w) ^ α) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum
    (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
  rw [zero_add] at h
  exact h.congr_fun fun n ↦ by
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

private lemma summable_norm_ringChoose_mul_pow (α : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖Ring.choose α n‖ * r ^ n) := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ α).radius :=
    Metric.eball_subset_eball (binomialSeries_radius_ge_one (𝕂 := ℂ) (𝔸 := ℂ) (a := α)) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((binomialSeries ℂ α).summable_norm_apply hmem).congr fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def circleKernel (α β : ℂ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  (1 + AddCircle.fourier (T := 2 * Real.pi) 1 θ) ^ α * (1 + AddCircle.fourier (T :=
      2 * Real.pi) (-1) θ) ^ β

private def circleKernelReg (α β : ℂ) (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  (1 + (r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) 1 θ) ^ α *
    (1 + (r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) (-1) θ) ^ β

private lemma fourier_one_ne_neg_one_ae :
    ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)),
      AddCircle.fourier (T := 2 * Real.pi) 1 θ ≠ -1 := by
  have hpi_val : AddCircle.fourier (T :=
      2 * Real.pi) 1 ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = -1 := by
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      TauCeti.fourier_coe_half_period (T := 2 * Real.pi) (by positivity) 1
  have hsub : {θ : AddCircle (2 * Real.pi) | AddCircle.fourier (T := 2 * Real.pi) 1 θ = -1} ⊆
      {((Real.pi : ℝ) : AddCircle (2 * Real.pi))} := fun θ hθ ↦ by
    rw [Set.mem_ofPred_eq, ← hpi_val, AddCircle.fourier_one, AddCircle.fourier_one] at hθ
    exact Set.mem_singleton_iff.mpr
      (AddCircle.injective_toCircle (by positivity : (2 * Real.pi : ℝ) ≠ 0) (Subtype.ext hθ))
  have hpre : (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹'
      {((Real.pi : ℝ) : AddCircle (2 * Real.pi))}).Countable := by
    refine Set.Countable.mono (fun x hx ↦ ?_)
      (Set.countable_range fun k : ℤ ↦ Real.pi + k • (2 * Real.pi))
    rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨-k, by dsimp only; simp only [zsmul_eq_mul] at hk ⊢; push_cast; linarith⟩
  have hvol : (volume : Measure (AddCircle (2 * Real.pi)))
      {((Real.pi : ℝ) : AddCircle (2 * Real.pi))} = 0 :=
    AddCircle.volume_preimage_coe_eq_zero_iff.mp (hpre.measure_zero volume)
  rw [AddCircle.volume_eq_smul_haarAddCircle, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_eq_zero] at hvol
  rw [ae_iff]
  exact measure_mono_null (fun θ hθ ↦ hsub (by simpa using hθ))
    (hvol.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne')

private lemma one_add_fourier_mem_slitPlane_ae :
    ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)),
      1 + AddCircle.fourier (T := 2 * Real.pi) 1 θ ∈ slitPlane ∧
        1 + AddCircle.fourier (T := 2 * Real.pi) (-1) θ ∈ slitPlane := by
  filter_upwards [fourier_one_ne_neg_one_ae] with θ hθ
  have hneg : AddCircle.fourier (T := 2 * Real.pi) (-1) θ ≠ -1 := fun h ↦ hθ <| by
    have h1 := TauCeti.fourier_neg_mul_fourier (T := 2 * Real.pi) 1 θ
    rw [h] at h1; linear_combination -h1
  have hmem : ∀ n : ℤ, AddCircle.fourier (T := 2 * Real.pi) n θ ≠ -1 →
      1 + AddCircle.fourier (T := 2 * Real.pi) n θ ∈ slitPlane := fun n hn ↦ by
    have hnorm : ‖AddCircle.fourier (T := 2 * Real.pi) n θ‖ = 1 := by
        rw [AddCircle.fourier_apply, Circle.norm_coe]
    have hre_nonneg : 0 ≤ (1 + AddCircle.fourier (T := 2 * Real.pi) n θ).re := by
      rw [add_re, one_re]; linarith [neg_le_of_abs_le ((abs_re_le_norm _).trans hnorm.le)]
    rw [mem_slitPlane_iff]
    rcases lt_or_eq_of_le hre_nonneg with hpos | hzero
    · exact Or.inl hpos
    · refine Or.inr fun him ↦ hn (Complex.ext ?_ ?_)
      · rw [add_re, one_re] at hzero; simp only [neg_re, one_re]; linarith
      · rw [add_im, one_im, zero_add] at him; simp only [neg_im, one_im, neg_zero]; exact him
  exact ⟨hmem 1 hθ, hmem (-1) hneg⟩

private lemma circleKernel_aestronglyMeasurable (α β : ℂ) :
    AEStronglyMeasurable (circleKernel α β) (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  (((continuous_const.add (AddCircle.fourier 1).continuous).measurable.pow_const α).mul
    ((continuous_const.add (AddCircle.fourier
        (-1)).continuous).measurable.pow_const β)).aestronglyMeasurable

private lemma norm_circleKernelReg_le {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : AddCircle (2 * Real.pi)) :
    ‖circleKernelReg α β r θ‖ ≤
      ((2 : ℝ) ^ α.re * Real.exp (Real.pi / 2 * |α.im|)) *
        ((2 : ℝ) ^ β.re * Real.exp (Real.pi / 2 * |β.im|)) := by
  have hle : ∀ n : ℤ, ‖(r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) n θ‖ ≤ 1 := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, AddCircle.fourier_apply,
        Circle.norm_coe,
      mul_one]; exact hr1
  rw [circleKernelReg, norm_mul]
  exact mul_le_mul (norm_one_add_cpow_le (hle 1) hα) (norm_one_add_cpow_le (hle (-1)) hβ)
    (norm_nonneg _) (by positivity)

private lemma memLp_circleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    MemLp (circleKernel α β) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  MemLp.of_bound (circleKernel_aestronglyMeasurable α β)
    (((2 : ℝ) ^ α.re * Real.exp (Real.pi / 2 * |α.im|)) *
      ((2 : ℝ) ^ β.re * Real.exp (Real.pi / 2 * |β.im|)))
    (Eventually.of_forall fun θ ↦ by
      simpa [circleKernel, circleKernelReg] using
        norm_circleKernelReg_le hα hβ zero_le_one le_rfl θ)

private lemma fourier_pow (n : ℤ) (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    (AddCircle.fourier (T := 2 * Real.pi) n θ) ^ k = AddCircle.fourier (T :=
        2 * Real.pi) (k * n) θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← AddCircle.fourier_add]
    exact congrArg (fun m : ℤ ↦ AddCircle.fourier (T := 2 * Real.pi) m θ) (by push_cast; ring)

private lemma fourierCoeff_circleKernelReg_of_nonneg {α β : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    AddCircle.fourierCoeff (circleKernelReg α β r) (m : ℤ) =
      ∑' k : ℕ, Ring.choose α (k + m) * Ring.choose β k * (r : ℂ) ^ (2 * k + m) := by
  have hfa := summable_norm_ringChoose_mul_pow α hr0 hr1
  have hfb := summable_norm_ringChoose_mul_pow β hr0 hr1
  let Tterm : ℕ × ℕ → AddCircle (2 * Real.pi) → ℂ := fun p θ ↦
    AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)) θ *
      ((Ring.choose α p.1 * ((r : ℂ) * AddCircle.fourier 1 θ) ^ p.1) *
        (Ring.choose β p.2 * ((r : ℂ) * AddCircle.fourier (-1) θ) ^ p.2))
  have hnorm_rf : ∀ (n : ℤ) (θ : AddCircle (2 * Real.pi)),
      ‖(r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) n θ‖ = r := fun n θ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, AddCircle.fourier_apply,
        Circle.norm_coe,
      mul_one]
  have hT_int : ∀ p : ℕ × ℕ,
      Integrable (Tterm p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) := fun _ ↦
    Continuous.integrable_of_hasCompactSupport (by dsimp only [Tterm]; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hT_sum : Summable (fun p : ℕ × ℕ ↦
      ∫ θ, ‖Tterm p θ‖ ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
    refine (hfa.mul_of_nonneg hfb (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ ?_
    simp_rw [show ∀ θ, ‖Tterm p θ‖ =
        (‖Ring.choose α p.1‖ * r ^ p.1) * (‖Ring.choose β p.2‖ * r ^ p.2) from fun θ ↦ by
      simp [Tterm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, AddCircle.fourier_apply,
        Circle.norm_coe]]; simp
  have hswap := hasSum_integral_of_summable_integral_norm hT_int hT_sum
  have hpt : ∀ θ : AddCircle (2 * Real.pi), (∑' p : ℕ × ℕ, Tterm p θ) =
      AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)) θ • circleKernelReg α β r θ := fun θ ↦ by
    have hs1 := hasSum_one_add_cpow α (w :=
        (r : ℂ) * AddCircle.fourier 1 θ) (by rw [hnorm_rf]; exact hr1)
    have hs2 := hasSum_one_add_cpow β (w :=
        (r : ℂ) * AddCircle.fourier (-1) θ) (by rw [hnorm_rf]; exact hr1)
    have habs : ∀ (s : ℂ) (k : ℤ), Summable (fun j : ℕ ↦ ‖Ring.choose s j‖ * r ^ j) →
        Summable (fun j : ℕ ↦ ‖Ring.choose s j * ((r : ℂ) * AddCircle.fourier (T :=
            2 * Real.pi) k θ) ^ j‖) :=
      fun _ _ hs ↦ hs.congr fun j ↦ by
        simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, AddCircle.fourier_apply,
            Circle.norm_coe]
    have hmul_eq := tsum_mul_tsum_of_summable_norm (habs α 1 hfa) (habs β (-1) hfb)
    rw [hs1.tsum_eq, hs2.tsum_eq] at hmul_eq
    simp only [Tterm, circleKernelReg, smul_eq_mul, tsum_mul_left, ← hmul_eq]
  have hint_eval : ∀ p : ℕ × ℕ,
      (∫ θ, Tterm p θ ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) =
        if p.1 = p.2 + m then Ring.choose α p.1 * Ring.choose β p.2 * (r : ℂ) ^ (p.1 + p.2)
        else 0 := fun ⟨j, k⟩ ↦ by
    have hrew : (fun θ : AddCircle (2 * Real.pi) ↦ Tterm (j, k) θ) = fun θ ↦
        (Ring.choose α j * Ring.choose β k * (r : ℂ) ^ (j + k)) *
          AddCircle.fourier (T := 2 * Real.pi) ((j : ℤ) - k - m) θ := by
      funext θ
      have hcombine : AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)) θ *
          (AddCircle.fourier (T := 2 * Real.pi) ((j : ℤ) * 1) θ *
            AddCircle.fourier (T := 2 * Real.pi) ((k : ℤ) * (-1)) θ) =
          AddCircle.fourier (T := 2 * Real.pi) ((j : ℤ) - k - m) θ := by
        rw [← AddCircle.fourier_add, ← AddCircle.fourier_add]
        exact congrArg (fun n : ℤ ↦ AddCircle.fourier (T := 2 * Real.pi) n θ) (by omega)
      simp only [Tterm, mul_pow, fourier_pow, pow_add]
      linear_combination (Ring.choose α j * Ring.choose β k * (r : ℂ) ^ j * (r : ℂ) ^ k) * hcombine
    have hfc : (∫ θ, AddCircle.fourier (T := 2 * Real.pi) ((j : ℤ) - k - m) θ
        ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) =
        if (m : ℤ) + k - j = 0 then 1 else 0 := by
      have h0 := congrFun (AddCircle.fourierCoeff_fourier (T :=
          2 * Real.pi) (0 : ℤ)) ((m : ℤ) + k - j)
      rw [← show AddCircle.fourierCoeff (⇑(AddCircle.fourier (T :=
          2 * Real.pi) 0)) ((m : ℤ) + k - j) =
          if (m : ℤ) + k - j = 0 then 1 else 0 by simpa [Pi.single_apply, eq_comm] using h0]
      simp only [AddCircle.fourierCoeff, AddCircle.fourier_zero, smul_eq_mul, mul_one]
      congr 1; funext θ
      exact congrArg (fun n : ℤ ↦ AddCircle.fourier (T := 2 * Real.pi) n θ) (by omega)
    rw [hrew, integral_const_mul, hfc]
    dsimp only; split_ifs with h1 h2; · rw [mul_one]
    · omega
    · omega
    · rw [mul_zero]
  rw [show AddCircle.fourierCoeff (circleKernelReg α β r) (m : ℤ) =
      ∑' p : ℕ × ℕ, ∫ θ, Tterm p θ ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) by
    rw [hswap.tsum_eq, AddCircle.fourierCoeff]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ (hpt θ).symm)]
  simp_rw [hint_eval]
  have hinj : Function.Injective (fun k : ℕ ↦ (k + m, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hdiag_sum : Summable (fun k : ℕ ↦
      Ring.choose α (k + m) * Ring.choose β k * (r : ℂ) ^ (2 * k + m)) :=
    (hswap.summable.comp_injective hinj).congr fun k ↦ by
      simp only [Function.comp_apply]
      rw [hint_eval (k + m, k), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        show k + m + k = 2 * k + m by omega]
  exact ((hinj.hasSum_iff fun ⟨j, k⟩ hnot ↦
      ite_eq_right_iff.mpr fun hjk ↦ (hnot ⟨k, Prod.ext hjk.symm rfl⟩).elim).mp
    (hdiag_sum.hasSum.congr_fun fun k ↦ by
      simp only [Function.comp_apply, ↓reduceIte, show k + m + k = 2 * k + m by omega])).tsum_eq

private lemma fourierCoeff_circleKernel_of_nonneg {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (m : ℕ) :
    AddCircle.fourierCoeff (circleKernel α β) (m : ℤ) =
      Gamma (1 + α + β) * (1 / Gamma (1 + α - m)) * (1 / Gamma (1 + β + m)) := by
  have hr_tend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa only [ofReal_one] using continuous_ofReal.continuousAt (x := (1 : ℝ)).tendsto)
  have h_tendsto_int : Tendsto (fun r : ℝ ↦ AddCircle.fourierCoeff (circleKernelReg α β r) (m : ℤ))
      (𝓝[<] 1) (𝓝 (AddCircle.fourierCoeff (circleKernel α β) (m : ℤ))) := by
    let C : ℝ := ((2 : ℝ) ^ α.re * Real.exp (Real.pi / 2 * |α.im|)) *
      ((2 : ℝ) ^ β.re * Real.exp (Real.pi / 2 * |β.im|))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      (integrable_const C) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcpow : ∀ (n : ℤ) (s : ℂ), Continuous (fun θ : AddCircle (2 * Real.pi) ↦
          (1 + (r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) n θ) ^ s) := fun n s ↦
        continuous_iff_continuousAt.mpr fun θ ↦ ContinuousAt.cpow (by fun_prop) continuousAt_const
          (mem_slitPlane_of_norm_lt_one (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, AddCircle.fourier_apply,
              Circle.norm_coe, mul_one]; exact hr.2))
      exact (((AddCircle.fourier (-(m : ℤ))).continuous).smul
        ((hcpow 1 α).mul (hcpow (-1) β))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine Eventually.of_forall fun θ ↦ ?_
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      exact norm_circleKernelReg_le hα hβ hr.1.le hr.2.le θ
    · filter_upwards [one_add_fourier_mem_slitPlane_ae] with θ hθ
      have ht : ∀ (n : ℤ) (s : ℂ), 1 + AddCircle.fourier (T := 2 * Real.pi) n θ ∈ slitPlane →
          Tendsto (fun r : ℝ ↦ (1 + (r : ℂ) * AddCircle.fourier (T := 2 * Real.pi) n θ) ^ s)
            (𝓝[<] 1) (𝓝 ((1 + AddCircle.fourier (T := 2 * Real.pi) n θ) ^ s)) := fun n s hmem ↦
        (ContinuousAt.cpow continuousAt_id continuousAt_const hmem).tendsto.comp
          (by simpa using tendsto_const_nhds.add (hr_tend.mul tendsto_const_nhds))
      exact tendsto_const_nhds.smul ((ht 1 α hθ.1).mul (ht (-1) β hθ.2))
  have hcm : ∀ k : ℕ, (m : ℂ) + 1 + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hre_gauss : 0 < (((m : ℂ) + 1) - (m - α) - (-β)).re := by
    simp only [sub_re, add_re, neg_re, natCast_re, one_re]; linarith
  have hgauss_norm := summable_norm_ordinaryHypergeometricCoefficient
    (a := (m : ℂ) - α) (b := -β) (c := (m : ℂ) + 1) hcm hre_gauss
  have hgauss_sum := tsum_ordinaryHypergeometricCoefficient
    (a := (m : ℂ) - α) (b := -β) (c := (m : ℂ) + 1) hcm hre_gauss
  have hterm_eq : ∀ k : ℕ, Ring.choose α (k + m) * Ring.choose β k =
      Ring.choose α m * ordinaryHypergeometricCoefficient ((m : ℂ) - α) (-β) ((m : ℂ) + 1) k := by
    intro k
    rw [ringChoose_eq_neg_one_pow_mul_ascPochhammer α (k + m),
      ringChoose_eq_neg_one_pow_mul_ascPochhammer β k,
      ringChoose_eq_neg_one_pow_mul_ascPochhammer α m]
    have hsplit : (ascPochhammer ℂ (k + m)).eval (-α) =
        (ascPochhammer ℂ m).eval (-α) * (ascPochhammer ℂ k).eval ((m : ℂ) - α) := by
      rw [add_comm k m, ascPochhammer_eval_add_nat, show -α + (m : ℂ) = (m : ℂ) - α by ring]
    have hfac_split : (((k + m)! : ℂ)) = (m ! : ℂ) * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) := by
      have h := ascPochhammer_eval_add_nat m k 1
      rwa [ascPochhammer_eval_one, ascPochhammer_eval_one, add_comm 1 (m : ℂ), add_comm m k] at h
    have hm_fac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpoch_m1 : (ascPochhammer ℂ k).eval ((m : ℂ) + 1) ≠ 0 := by
      have hne : (((k + m)! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero
      rw [hfac_split] at hne; exact right_ne_zero_of_mul hne
    have hsign : (-1 : ℂ) ^ (k + m) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ m := by
      rw [pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsplit, hfac_split, ordinaryHypergeometricCoefficient]
    field_simp [hm_fac, hk_fac, hpoch_m1]
    linear_combination (ascPochhammer ℂ m).eval (-α) *
      (ascPochhammer ℂ k).eval ((m : ℂ) - α) * (ascPochhammer ℂ k).eval (-β) * hsign
  have hmaj : Summable (fun k : ℕ ↦ ‖Ring.choose α (k + m) * Ring.choose β k‖) :=
    (hgauss_norm.mul_left ‖Ring.choose α m‖).congr fun k ↦ by rw [hterm_eq k, ← norm_mul]
  have h_tendsto_eq : Tendsto (fun r : ℝ ↦ AddCircle.fourierCoeff (circleKernelReg α β r) (m : ℤ))
      (𝓝[<] 1) (𝓝 (∑' k : ℕ, Ring.choose α (k + m) * Ring.choose β k)) := by
    refine (tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ by
      simpa using (hr_tend.pow (2 * k + m)).const_mul
        (Ring.choose α (k + m) * Ring.choose β k)) ?_).congr' ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (fourierCoeff_circleKernelReg_of_nonneg hr.1.le hr.2 m).symm
  rw [tendsto_nhds_unique h_tendsto_int h_tendsto_eq]
  simp_rw [hterm_eq]
  rw [tsum_mul_left, hgauss_sum, ringChoose_eq_Gamma_div α hα m,
    show (m : ℂ) + 1 - (m - α) - -β = 1 + α + β by ring,
    show (m : ℂ) + 1 - (m - α) = 1 + α by ring, show (m : ℂ) + 1 - -β = 1 + β + m by ring]
  have hGm : Gamma ((m : ℂ) + 1) ≠ 0 := by
    rw [Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hG1a : Gamma (1 + α) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have hG1bm : Gamma (1 + β + m) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m])
  by_cases hG1am : Gamma (1 + α - m) = 0
  · simp [hG1am]
  · field_simp [hGm, hG1a, hG1bm, hG1am]

private lemma fourierCoeff_circleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (m : ℤ) :
    AddCircle.fourierCoeff (circleKernel α β) m =
      Gamma (1 + α + β) * (1 / Gamma (1 + α - m)) * (1 / Gamma (1 + β + m)) := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
      fourierCoeff_circleKernel_of_nonneg hα hβ k
  | negSucc k =>
    have hsymm : (fun θ : AddCircle (2 * Real.pi) ↦ circleKernel α β (-θ)) = circleKernel β α := by
      funext θ; simp [circleKernel, AddCircle.fourier_apply, mul_comm]
    have hfc :=
      TauCeti.fourierCoeff_comp_neg (T := 2 * Real.pi) (circleKernel α β) ((k + 1 : ℕ) : ℤ)
    rw [hsymm, show -((k + 1 : ℕ) : ℤ) = Int.negSucc k by omega] at hfc
    rw [← hfc, fourierCoeff_circleKernel_of_nonneg hβ hα (k + 1),
      show 1 + β + α = 1 + α + β by ring,
      show 1 + β - ((k + 1 : ℕ) : ℂ) = 1 + β + Int.negSucc k by rw [Int.cast_negSucc]; ring,
      show 1 + α + ((k + 1 : ℕ) : ℂ) = 1 + α - Int.negSucc k by rw [Int.cast_negSucc]; ring]
    ring

private def dougallRhs (a b c d : ℂ) : ℂ :=
  Gamma (c + d - a - b - 1) * (1 / Gamma (c - a)) * (1 / Gamma (d - a)) *
    (1 / Gamma (c - b)) * (1 / Gamma (d - b))

private lemma hasSum_dougallTerm_of_re_pos {a b c d : ℂ}
    (ha : a.re < 0) (hb : b.re < 0) (hc : 1 < c.re) (hd : 1 < d.re) :
    HasSum (dougallTerm a b c d) (dougallRhs a b c d) := by
  have hα₁ : 0 < (-a).re := by rw [neg_re]; linarith
  have hβ₁ : 0 < (c - 1).re := by rw [sub_re, one_re]; linarith
  have hα₂ : 0 < (d - 1).re := by rw [sub_re, one_re]; linarith
  have hβ₂ : 0 < (-b).re := by rw [neg_re]; linarith
  have hα : 0 < (-a + (d - 1)).re := by rw [add_re]; exact add_pos hα₁ hα₂
  have hβ : 0 < ((c - 1) + -b).re := by rw [add_re]; exact add_pos hβ₁ hβ₂
  have hconv := (memLp_circleKernel hα₁ hβ₁).hasSum_fourierCoeff_mul (memLp_circleKernel hα₂ hβ₂) 0
  have hprod_ae : circleKernel (-a) (c - 1) * circleKernel (d - 1) (-b) =ᵐ[AddCircle.haarAddCircle]
      circleKernel (-a + (d - 1)) ((c - 1) + -b) := by
    filter_upwards [one_add_fourier_mem_slitPlane_ae] with θ hθ
    simp only [Pi.mul_apply, circleKernel]
    rw [cpow_add _ _ (slitPlane_ne_zero hθ.1), cpow_add _ _ (slitPlane_ne_zero hθ.2)]; ring
  rw [AddCircle.fourierCoeff_congr_ae hprod_ae, fourierCoeff_circleKernel hα hβ 0] at hconv
  simp_rw [zero_sub, fourierCoeff_circleKernel hα₁ hβ₁, fourierCoeff_circleKernel hα₂ hβ₂] at hconv
  have hG1 : Gamma (c - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sub_re]; linarith)
  have hG2 : Gamma (d - b) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sub_re]; linarith)
  convert (hconv.mul_left ((Gamma (c - a))⁻¹ * (Gamma (d - b))⁻¹)).congr_fun (fun n ↦ ?_) using 1
  · rw [dougallRhs, show 1 + (-a + (d - 1)) + ((c - 1) + -b) = c + d - a - b - 1 by ring,
      show 1 + (-a + (d - 1)) - ((0 : ℤ) : ℂ) = d - a by simp; ring,
      show 1 + ((c - 1) + -b) + ((0 : ℤ) : ℂ) = c - b by simp; ring]
    field_simp [hG1, hG2]
  · rw [show 1 + -a + (c - 1) = c - a by ring, show 1 + (d - 1) + -b = d - b by ring,
      show 1 + -a - (n : ℂ) = 1 - a - n by ring, show 1 + (c - 1) + (n : ℂ) = c + n by ring,
      show 1 + (d - 1) - ((-n : ℤ) : ℂ) = d + n by rw [Int.cast_neg]; ring,
      show 1 + -b + ((-n : ℤ) : ℂ) = 1 - b - n by rw [Int.cast_neg]; ring, dougallTerm]
    field_simp [hG1, hG2]

private lemma sin_add_nat_mul_pi_complex (z : ℂ) (n : ℕ) :
    sin (z + (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * sin z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, sin_add_pi, ih, pow_succ]; ring

private lemma abs_log_norm_Gamma_add_nat_sub_le (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ∀ n : ℕ, 2 * R ≤ (n : ℝ) →
      |Real.log ‖Gamma (w + n)‖ -
        (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2)| ≤ C := by
  refine ⟨2 + 2 * R + (R + 1 / 2) + R * (Real.pi / 2) + R, fun w hw n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by linarith
  have hwre : |w.re| ≤ R := (abs_re_le_norm w).trans hw
  have hwim : |w.im| ≤ R := (abs_im_le_norm w).trans hw
  have hs_re : (n : ℝ) / 2 ≤ (w + n).re := by
    rw [add_re, natCast_re]; linarith [(abs_le.mp hwre).1]
  have hs_ne : w + n ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [zero_re] at this; linarith
  have hs_norm_pos : 0 < ‖w + n‖ := norm_pos_iff.mpr hs_ne
  have hs_norm_lo : (n : ℝ) / 2 ≤ ‖w + n‖ := hs_re.trans (re_le_norm _)
  have hnorm_sub : |‖w + n‖ - (n : ℝ)| ≤ R := by
    rw [abs_le]
    have h1 := norm_add_le w (n : ℂ); rw [Complex.norm_natCast] at h1
    have h2 := norm_sub_le (w + n) w; rw [add_sub_cancel_left, Complex.norm_natCast] at h2
    exact ⟨by linarith, by linarith⟩
  have hs_arg : |(w + n).arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst2 : |Real.log ‖Gamma (w + n)‖ -
      (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
        Real.log (2 * Real.pi) / 2)| ≤ 2 := by
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2) (by positivity)
      (by simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using hs_arg) hs_ne
    refine hst.le.trans ?_
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt zero_le_two, div_le_iff₀ (by positivity)]
    linarith
  have hupper : Real.log ‖w + n‖ - Real.log (n : ℝ) ≤ R / (n : ℝ) := by
    rw [← Real.log_div hs_norm_pos.ne' hn_pos.ne']
    calc Real.log (‖w + n‖ / (n : ℝ))
        ≤ ‖w + n‖ / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hs_norm_pos hn_pos)
      _ = (‖w + n‖ - (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ R / (n : ℝ) := div_le_div_of_nonneg_right (abs_le.mp hnorm_sub).2 hn_pos.le
  have hlower : -(2 * R / (n : ℝ)) ≤ Real.log ‖w + n‖ - Real.log (n : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos hn_pos hs_norm_pos)
    rw [Real.log_div hn_pos.ne' hs_norm_pos.ne',
      show (n : ℝ) / ‖w + n‖ - 1 = ((n : ℝ) - ‖w + n‖) / ‖w + n‖ by
        field_simp [hs_norm_pos.ne']] at hinv
    have h2 : ((n : ℝ) - ‖w + n‖) / ‖w + n‖ ≤ 2 * R / (n : ℝ) :=
      calc ((n : ℝ) - ‖w + n‖) / ‖w + n‖
          ≤ R / ‖w + n‖ :=
            div_le_div_of_nonneg_right (by linarith [(abs_le.mp hnorm_sub).1]) (norm_nonneg _)
        _ ≤ R / ((n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs_norm_lo
        _ = 2 * R / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hlog_abs : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 2 * R / (n : ℝ) :=
    abs_le.mpr ⟨hlower, hupper.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)⟩
  have hlog_diff : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 1 :=
    hlog_abs.trans ((div_le_one hn_pos).mpr hn)
  have hn_log : |(n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left hlog_abs hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
  have hw_log : |(w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ R + 1 / 2 := by
    rw [abs_mul]
    have h1 : |w.re - 1 / 2| ≤ R + 1 / 2 :=
      (abs_sub _ _).trans (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith)
    exact (mul_le_mul h1 hlog_diff (abs_nonneg _) (by linarith)).trans_eq (mul_one _)
  have him_arg : |w.im * (w + n).arg| ≤ R * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul hwim hs_arg (abs_nonneg _) (by linarith)
  set A := Real.log ‖Gamma (w + n)‖ -
    (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
      Real.log (2 * Real.pi) / 2)
  set B := (n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set D := (w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set E := w.im * (w + n).arg
  rw [show Real.log ‖Gamma (w + n)‖ -
      (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2) =
      (((A + B) + D) - E) - w.re by
    simp only [A, B, D, E, add_re, add_im, natCast_re, natCast_im, add_zero]; ring]
  have h1 := abs_sub (((A + B) + D) - E) w.re; have h2 := abs_sub ((A + B) + D) E
  have h3 := abs_add_le (A + B) D; have h4 := abs_add_le A B
  linarith

private lemma norm_sin_pi_mul_add_nat_le {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (n : ℕ) :
    ‖sin (Real.pi * (w + n))‖ ≤ Real.exp (Real.pi * R) := by
  have hper : sin (Real.pi * (w + n)) = (-1 : ℂ) ^ n * sin (Real.pi * w) := by
    rw [mul_add, mul_comm (Real.pi : ℂ) (n : ℂ)]
    exact sin_add_nat_mul_pi_complex ((Real.pi : ℂ) * w) n
  rw [hper, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, sin]
  have h1 : ‖exp (-(Real.pi * w) * I)‖ = Real.exp ((Real.pi * w).im) := by
    rw [norm_exp]; simp [mul_re, I_re, I_im]
  have h2 : ‖exp (Real.pi * w * I)‖ = Real.exp (-(Real.pi * w).im) := by
    rw [norm_exp]; simp [mul_re, I_re, I_im]
  have hnorm_sin : ‖(exp (-(Real.pi * w) * I) - exp (Real.pi * w * I)) * I / 2‖ ≤
      Real.exp |(Real.pi * w).im| :=
    calc ‖(exp (-(Real.pi * w) * I) - exp (Real.pi * w * I)) * I / 2‖
        = ‖exp (-(Real.pi * w) * I) - exp (Real.pi * w * I)‖ / 2 := by
          rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
      _ ≤ (‖exp (-(Real.pi * w) * I)‖ + ‖exp (Real.pi * w * I)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
      _ = (Real.exp ((Real.pi * w).im) + Real.exp (-(Real.pi * w).im)) / 2 := by rw [h1, h2]
      _ ≤ (Real.exp |(Real.pi * w).im| + Real.exp |(Real.pi * w).im|) / 2 := by
          gcongr; exacts [le_abs_self _, neg_le_abs _]
      _ = Real.exp |(Real.pi * w).im| := by ring
  refine hnorm_sin.trans (Real.exp_le_exp.mpr ?_)
  rw [im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left ((abs_im_le_norm w).trans hw) Real.pi_pos.le

private lemma norm_dougallTerm_nat_bound {R : ℝ} (hR : 1 ≤ R) (ε : ℝ) :
    ∃ M > 0, ∃ N : ℕ, ∀ a b c d : ℂ,
      ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R → ‖d‖ ≤ R →
      1 + ε ≤ (c + d - a - b).re →
      ∀ n : ℕ, N ≤ n → ‖dougallTerm a b c d (n : ℤ)‖ ≤ M * (n : ℝ) ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := abs_log_norm_Gamma_add_nat_sub_le R hR
  refine ⟨Real.exp (2 * (Real.pi * R) + 4 * C) / Real.pi ^ 2, by positivity,
    ⌈2 * R⌉₊ + 1, fun a b c d ha hb hc hd hre n hn ↦ ?_⟩
  have hn_ge : 2 * R ≤ (n : ℝ) := by
    have : (⌈2 * R⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * R)]
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpos_arg : ∀ w : ℂ, ‖w‖ ≤ R → 0 < (w + n).re := fun w hw ↦ by
    rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm w).trans hw)).1]
  have hre_a := hpos_arg a ha; have hre_b := hpos_arg b hb
  have hre_c := hpos_arg c hc; have hre_d := hpos_arg d hd
  have hGa_pos : 0 < ‖Gamma (a + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hre_a)
  have hGb_pos : 0 < ‖Gamma (b + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hre_b)
  have hGc_pos : 0 < ‖Gamma (c + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hre_c)
  have hGd_pos : 0 < ‖Gamma (d + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hre_d)
  have href : ∀ {w : ℂ}, 0 < (w + n).re →
      1 / Gamma (1 - w - (n : ℂ)) = sin (Real.pi * (w + n)) / Real.pi * Gamma (w + n) :=
    fun hw ↦ by
      rw [show 1 - _ - (n : ℂ) = 1 - (_ + n) by ring]; exact one_div_Gamma_eq_sin_mul_Gamma hw
  have hnorm_eq : ‖dougallTerm a b c d (n : ℤ)‖ =
      ‖sin (Real.pi * (a + n))‖ * ‖sin (Real.pi * (b + n))‖ / Real.pi ^ 2 *
        (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ / (‖Gamma (c + n)‖ * ‖Gamma (d + n)‖)) := by
    rw [dougallTerm, Int.cast_natCast, href hre_a, href hre_b]
    simp only [norm_mul, norm_div, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; ring
  have hlog_ratio :
      Real.log (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ / (‖Gamma (c + n)‖ * ‖Gamma (d + n)‖)) ≤
        4 * C + (-(1 + ε)) * Real.log (n : ℝ) := by
    rw [Real.log_div (mul_pos hGa_pos hGb_pos).ne' (mul_pos hGc_pos hGd_pos).ne',
      Real.log_mul hGa_pos.ne' hGb_pos.ne', Real.log_mul hGc_pos.ne' hGd_pos.ne']
    have ha' := abs_le.mp (hC a ha n hn_ge); have hb' := abs_le.mp (hC b hb n hn_ge)
    have hc' := abs_le.mp (hC c hc n hn_ge); have hd' := abs_le.mp (hC d hd n hn_ge)
    have hre_diff : a.re + b.re - c.re - d.re ≤ -(1 + ε) := by
      simp only [sub_re, add_re] at hre; linarith
    have := mul_le_mul_of_nonneg_right hre_diff (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n))
    linarith
  have hratio_le :
      ‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ / (‖Gamma (c + n)‖ * ‖Gamma (d + n)‖) ≤
        Real.exp (4 * C) * (n : ℝ) ^ (-(1 + ε)) := by
    rw [← Real.exp_log (div_pos (mul_pos hGa_pos hGb_pos) (mul_pos hGc_pos hGd_pos)),
      Real.rpow_def_of_pos hn_pos, ← Real.exp_add, mul_comm (Real.log (n : ℝ))]
    exact Real.exp_le_exp.mpr hlog_ratio
  have hsin_prod :
      ‖sin (Real.pi * (a + n))‖ * ‖sin (Real.pi * (b + n))‖ / Real.pi ^ 2 ≤
        Real.exp (2 * (Real.pi * R)) / Real.pi ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg Real.pi)
    calc ‖sin (Real.pi * (a + n))‖ * ‖sin (Real.pi * (b + n))‖
        ≤ Real.exp (Real.pi * R) * Real.exp (Real.pi * R) :=
          mul_le_mul (norm_sin_pi_mul_add_nat_le ha n) (norm_sin_pi_mul_add_nat_le hb n)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * (Real.pi * R)) := by rw [← Real.exp_add]; ring_nf
  rw [hnorm_eq]
  calc ‖sin (Real.pi * (a + n))‖ * ‖sin (Real.pi * (b + n))‖ / Real.pi ^ 2 *
        (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ / (‖Gamma (c + n)‖ * ‖Gamma (d + n)‖))
      ≤ (Real.exp (2 * (Real.pi * R)) / Real.pi ^ 2) *
          (Real.exp (4 * C) * (n : ℝ) ^ (-(1 + ε))) :=
        mul_le_mul hsin_prod hratio_le (by positivity) (by positivity)
    _ = Real.exp (2 * (Real.pi * R) + 4 * C) / Real.pi ^ 2 * (n : ℝ) ^ (-(1 + ε)) := by
        rw [Real.exp_add]; ring

private lemma dougallTerm_neg_eq (a b c d : ℂ) (n : ℤ) :
    dougallTerm a b c d (-n) = dougallTerm (1 - c) (1 - d) (1 - a) (1 - b) n := by
  simp only [dougallTerm, Int.cast_neg, show 1 - a - -(n : ℂ) = 1 - a + n by ring,
    show 1 - b - -(n : ℂ) = 1 - b + n by ring, show c + -(n : ℂ) = 1 - (1 - c) - n by ring,
    show d + -(n : ℂ) = 1 - (1 - d) - n by ring]; ring

private lemma norm_dougallTerm_int_bound {R : ℝ} (hR : 1 ≤ R) (ε : ℝ) :
    ∃ M > 0, ∃ N : ℕ, ∀ a b c d : ℂ,
      ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R → ‖d‖ ≤ R →
      1 + ε ≤ (c + d - a - b).re →
      ∀ n : ℤ, N ≤ n.natAbs → ‖dougallTerm a b c d n‖ ≤ M * (n.natAbs : ℝ) ^ (-(1 + ε)) := by
  obtain ⟨M, hM, N, hbound⟩ := norm_dougallTerm_nat_bound (R := R + 1) (by linarith) ε
  refine ⟨M, hM, N, fun a b c d ha hb hc hd hre n hn ↦ ?_⟩
  rcases Int.natAbs_eq n with hpos | hneg
  · rw [hpos]
    exact hbound a b c d (by linarith) (by linarith) (by linarith) (by linarith) hre n.natAbs hn
  · set k : ℕ := n.natAbs
    have hsub : ∀ {w : ℂ}, ‖w‖ ≤ R → ‖1 - w‖ ≤ R + 1 := fun hw ↦
      (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
    have hre' : 1 + ε ≤ ((1 - a) + (1 - b) - (1 - c) - (1 - d)).re := by
      rwa [show (1 - a) + (1 - b) - (1 - c) - (1 - d) = c + d - a - b by ring]
    rw [show n = -(k : ℤ) from hneg, dougallTerm_neg_eq]
    exact hbound _ _ _ _ (hsub hc) (hsub hd) (hsub ha) (hsub hb) hre' k hn

private lemma summable_int_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℤ ↦ (n.natAbs : ℝ) ^ (-(1 + ε))) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + ε))) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)).congr fun k ↦
      (Real.rpow_neg (Nat.cast_nonneg k) _).symm
  refine Summable.of_nat_of_neg_add_one (by simpa using hnat) ?_
  exact ((summable_nat_add_iff 1).mpr hnat).congr fun k ↦ by
    rw [show (-(k + 1 : ℤ)).natAbs = k + 1 by omega]

/-- **Absolute summability of the regularized bilateral `${}_2H_2` series**: for all complex
parameters `a, b, c, d : ℂ` with `1 < (c + d - a - b).re`, the reciprocal-Gamma bilateral series
is absolutely summable over `ℤ`. -/
theorem summable_norm_dougallRegularized {a b c d : ℂ} (hre : 1 < (c + d - a - b).re) :
    Summable (fun n : ℤ ↦
      ‖(1 / Gamma (1 - a - n)) * (1 / Gamma (1 - b - n)) *
        (1 / Gamma (c + n)) * (1 / Gamma (d + n))‖) := by
  let ε : ℝ := (c + d - a - b).re - 1
  let R : ℝ := max 1 (max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖))
  obtain ⟨M, _, N, hbound⟩ := norm_dougallTerm_int_bound (R := R) (le_max_left _ _) ε
  have hmaj := (summable_int_rpow_neg (sub_pos.mpr hre)).mul_left M
  have hfin : {n : ℤ | ¬ N ≤ n.natAbs}.Finite :=
    (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ by
      rw [Set.mem_ofPred_eq] at hn; exact ⟨by omega, by omega⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (f := fun n : ℤ ↦ if N ≤ n.natAbs then M * (n.natAbs : ℝ) ^ (-(1 + ε))
      else ‖dougallTerm a b c d n‖) (fun n ↦ ?_) ?_
  · split_ifs with hn
    · exact hbound a b c d
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (by dsimp [ε]; linarith) n hn
    · exact le_rfl
  · refine hmaj.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    exact hfin.subset fun n hn hle ↦ hn (ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)).symm

private lemma analyticOnNhd_dougallSum_of_affine
    {a₀ b₀ c₀ d₀ α β γ δ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ z ∈ U, 1 < ((c₀ + γ * z) + (d₀ + δ * z) - (a₀ + α * z) - (b₀ + β * z)).re) :
    AnalyticOnNhd ℂ
      (fun z ↦ ∑' n : ℤ, dougallTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) n) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  have hloc : HasSumLocallyUniformlyOn
      (fun n z ↦ dougallTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) n)
      (fun z ↦ ∑' n : ℤ, dougallTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) n) U := by
    apply hasSumLocallyUniformlyOn_of_forall_compact hU
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ : ℤ ↦ (0 : ℝ)) summable_zero
        fun _ _ hx ↦ hx.elim
    obtain ⟨Rz, hRz⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let g : ℂ → ℝ := fun z ↦ ((c₀ + γ * z) + (d₀ + δ * z) - (a₀ + α * z) - (b₀ + β * z)).re
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne (by fun_prop : Continuous g).continuousOn
    let ε : ℝ := g z₀ - 1
    let R : ℝ := max 1 (max (max (‖a₀‖ + ‖α‖ * max Rz 0) (‖b₀‖ + ‖β‖ * max Rz 0))
      (max (‖c₀‖ + ‖γ‖ * max Rz 0) (‖d₀‖ + ‖δ‖ * max Rz 0)))
    obtain ⟨M, _, N, hbound⟩ := norm_dougallTerm_int_bound (R := R) (le_max_left _ _) ε
    refine HasSumUniformlyOn.of_norm_le_summable_eventually
      ((summable_int_rpow_neg (ε := ε) (sub_pos.mpr (hre z₀ (hKU hz₀K)))).mul_left M) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
    by_contra hnot; apply hn; intro z hz
    have hzn : ‖z‖ ≤ max Rz 0 := (hRz z hz).trans (le_max_left _ _)
    have hna : ‖a₀ + α * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hnb : ‖b₀ + β * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hnc : ‖c₀ + γ * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hnd : ‖d₀ + δ * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hgre : 1 + ε ≤ g z := by have hmin : g z₀ ≤ g z := hz₀_min hz; dsimp only [ε]; linarith
    have hNle : N ≤ n.natAbs := by simp only [Set.mem_Icc, not_and_or, not_le] at hnot; omega
    exact hbound _ _ _ _ hna hnb hnc hnd hgre n hNle
  refine hloc.differentiableOn
    (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦ ?_) hU
  have hd : ∀ (f : ℂ → ℂ), Differentiable ℂ f → Differentiable ℂ (fun z ↦ 1 / Gamma (f z)) :=
    fun f hf ↦ by simp_rw [one_div]; exact differentiable_one_div_Gamma.comp hf
  exact ((((hd _ (by fun_prop)).mul (hd _ (by fun_prop))).mul
    (hd _ (by fun_prop))).mul (hd _ (by fun_prop))).differentiableOn

private lemma analyticOnNhd_dougallRhs_of_affine
    {a₀ b₀ c₀ d₀ α β γ δ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ z ∈ U, 1 < ((c₀ + γ * z) + (d₀ + δ * z) - (a₀ + α * z) - (b₀ + β * z)).re) :
    AnalyticOnNhd ℂ
      (fun z ↦ dougallRhs (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z)) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  have hG : DifferentiableOn ℂ
      (fun z ↦ Gamma ((c₀ + γ * z) + (d₀ + δ * z) - (a₀ + α * z) - (b₀ + β * z) - 1)) U := by
    intro z hz
    have hnp : ∀ m : ℕ, (c₀ + γ * z) + (d₀ + δ * z) - (a₀ + α * z) - (b₀ + β * z) - 1 ≠ -(m : ℂ) :=
      fun m hm ↦ by
        have := congrArg Complex.re hm; rw [sub_re, one_re, neg_re, natCast_re] at this
        linarith [hre z hz, Nat.cast_nonneg (α := ℝ) m]
    exact ((differentiableAt_Gamma _ hnp).comp z (by fun_prop)).differentiableWithinAt
  have hd : ∀ (f : ℂ → ℂ), Differentiable ℂ f → DifferentiableOn ℂ (fun z ↦ 1 / Gamma (f z)) U :=
    fun f hf ↦ by simp_rw [one_div]; exact (differentiable_one_div_Gamma.comp hf).differentiableOn
  exact (((hG.mul (hd _ (by fun_prop))).mul (hd _ (by fun_prop))).mul
    (hd _ (by fun_prop))).mul (hd _ (by fun_prop))

private lemma dougall_eq_of_affine_halfPlane_lt {a₀ b₀ c₀ d₀ α β γ δ z : ℂ} {M t₀ : ℝ}
    (ht₀ : t₀ < M) (hz : z.re < M)
    (hre : ∀ w : ℂ, w.re < M →
      1 < ((c₀ + γ * w) + (d₀ + δ * w) - (a₀ + α * w) - (b₀ + β * w)).re)
    (hbase : ∀ w : ℂ, w.re < t₀ →
      1 < ((c₀ + γ * w) + (d₀ + δ * w) - (a₀ + α * w) - (b₀ + β * w)).re →
      (∑' n : ℤ, dougallTerm (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w) n) =
        dougallRhs (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w)) :
    (∑' n : ℤ, dougallTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) n) =
      dougallRhs (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) := by
  have hz₀ : ((t₀ - 1 : ℝ) : ℂ) ∈ {w : ℂ | w.re < M} := by simp; linarith
  exact (analyticOnNhd_dougallSum_of_affine (isOpen_re_lt M) hre)
    |>.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_dougallRhs_of_affine (isOpen_re_lt M) hre)
      (convex_halfSpace_re_lt M).isPreconnected hz₀
      ((Filter.Eventually.mono (nhdsWithin_le_nhds ((isOpen_re_lt t₀).mem_nhds (by simp)))
        fun w hw ↦ hbase w hw (hre w (hw.trans ht₀))).frequently) hz

private lemma dougall_eq_of_affine_halfPlane_gt {a₀ b₀ c₀ d₀ α β γ δ z : ℂ} {M t₀ : ℝ}
    (ht₀ : M < t₀) (hz : M < z.re)
    (hre : ∀ w : ℂ, M < w.re →
      1 < ((c₀ + γ * w) + (d₀ + δ * w) - (a₀ + α * w) - (b₀ + β * w)).re)
    (hbase : ∀ w : ℂ, t₀ < w.re →
      1 < ((c₀ + γ * w) + (d₀ + δ * w) - (a₀ + α * w) - (b₀ + β * w)).re →
      (∑' n : ℤ, dougallTerm (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w) n) =
        dougallRhs (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w)) :
    (∑' n : ℤ, dougallTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) n) =
      dougallRhs (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) (d₀ + δ * z) := by
  have hz₀ : ((t₀ + 1 : ℝ) : ℂ) ∈ {w : ℂ | M < w.re} := by simp; linarith
  exact (analyticOnNhd_dougallSum_of_affine (isOpen_re_gt M) hre)
    |>.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_dougallRhs_of_affine (isOpen_re_gt M) hre)
      (convex_halfSpace_re_gt M).isPreconnected hz₀
      ((Filter.Eventually.mono (nhdsWithin_le_nhds ((isOpen_re_gt t₀).mem_nhds (by simp)))
        fun w hw ↦ hbase w hw (hre w (ht₀.trans hw))).frequently) hz

private lemma tsum_dougallTerm_eq_step1 {a b c d : ℂ}
    (hb : b.re < 0) (hc : 1 < c.re) (hd : 1 < d.re) (hre : 1 < (c + d - a - b).re) :
    (∑' n : ℤ, dougallTerm a b c d n) = dougallRhs a b c d := by
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    dougall_eq_of_affine_halfPlane_lt (a₀ := 0) (b₀ := b) (c₀ := c) (d₀ := d)
      (α := 1) (β := 0) (γ := 0) (δ := 0) (z := a) (M := (c + d - b).re - 1) (t₀ := 0)
      (by simp only [sub_re, add_re]; linarith) (by simp only [sub_re, add_re] at hre ⊢; linarith)
      (fun w hw ↦ by
        simp only [sub_re, add_re, zero_mul, add_zero, zero_add, one_mul] at hw ⊢; linarith)
      (fun w hw _ ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          (hasSum_dougallTerm_of_re_pos hw hb hc hd).tsum_eq)

private lemma tsum_dougallTerm_eq_step2 {a b c d : ℂ}
    (hc : 1 < c.re) (hd : 1 < d.re) (hre : 1 < (c + d - a - b).re) :
    (∑' n : ℤ, dougallTerm a b c d n) = dougallRhs a b c d := by
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    dougall_eq_of_affine_halfPlane_lt (a₀ := a) (b₀ := 0) (c₀ := c) (d₀ := d)
      (α := 0) (β := 1) (γ := 0) (δ := 0) (z := b)
      (M := (c + d - a).re - 1) (t₀ := min 0 ((c + d - a).re - 2))
      ((min_le_right _ _).trans_lt (by linarith)) (by simp only [sub_re, add_re] at hre ⊢; linarith)
      (fun w hw ↦ by
        simp only [sub_re, add_re, zero_mul, add_zero, zero_add, one_mul] at hw ⊢; linarith)
      (fun w hw hwre ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          tsum_dougallTerm_eq_step1 (hw.trans_le (min_le_left _ _)) hc hd
            (by simpa only [zero_mul, add_zero, zero_add, one_mul] using hwre))

private lemma tsum_dougallTerm_eq_step3 {a b c d : ℂ}
    (hd : 1 < d.re) (hre : 1 < (c + d - a - b).re) :
    (∑' n : ℤ, dougallTerm a b c d n) = dougallRhs a b c d := by
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    dougall_eq_of_affine_halfPlane_gt (a₀ := a) (b₀ := b) (c₀ := 0) (d₀ := d)
      (α := 0) (β := 0) (γ := 1) (δ := 0) (z := c)
      (M := (a + b - d).re + 1) (t₀ := max 1 ((a + b - d).re + 2))
      ((by linarith : (a + b - d).re + 1 < (a + b - d).re + 2).trans_le (le_max_right _ _))
      (by simp only [sub_re, add_re] at hre ⊢; linarith)
      (fun w hw ↦ by
        simp only [sub_re, add_re, zero_mul, add_zero, zero_add, one_mul] at hw ⊢; linarith)
      (fun w hw hwre ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          tsum_dougallTerm_eq_step2 ((le_max_left _ _).trans_lt hw) hd
            (by simpa only [zero_mul, add_zero, zero_add, one_mul] using hwre))

private lemma tsum_dougallTerm_eq_general {a b c d : ℂ} (hre : 1 < (c + d - a - b).re) :
    (∑' n : ℤ, dougallTerm a b c d n) = dougallRhs a b c d := by
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    dougall_eq_of_affine_halfPlane_gt (a₀ := a) (b₀ := b) (c₀ := c) (d₀ := 0)
      (α := 0) (β := 0) (γ := 0) (δ := 1) (z := d)
      (M := (a + b - c).re + 1) (t₀ := max 1 ((a + b - c).re + 2))
      ((by linarith : (a + b - c).re + 1 < (a + b - c).re + 2).trans_le (le_max_right _ _))
      (by simp only [sub_re, add_re] at hre ⊢; linarith)
      (fun w hw ↦ by
        simp only [sub_re, add_re, zero_mul, add_zero, zero_add, one_mul] at hw ⊢; linarith)
      (fun w hw hwre ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          tsum_dougallTerm_eq_step3 ((le_max_left _ _).trans_lt hw)
            (by simpa only [zero_mul, add_zero, zero_add, one_mul] using hwre))

/-- **Pole-free regularized Dougall bilateral `${}_2H_2` summation (`HasSum` form)**: for all
`a, b, c, d : ℂ` with `1 < (c + d - a - b).re`,
`∑_{n ∈ ℤ} (1/Γ(1 - a - n)) (1/Γ(1 - b - n)) (1/Γ(c + n)) (1/Γ(d + n))` converges unconditionally
to `Γ(c + d - a - b - 1) / (Γ(c - a) Γ(d - a) Γ(c - b) Γ(d - b))` (written pole-free with
reciprocal Gamma factors). -/
theorem hasSum_dougallRegularized {a b c d : ℂ} (hre : 1 < (c + d - a - b).re) :
    HasSum
      (fun n : ℤ ↦
        (1 / Gamma (1 - a - n)) * (1 / Gamma (1 - b - n)) *
          (1 / Gamma (c + n)) * (1 / Gamma (d + n)))
      (Gamma (c + d - a - b - 1) * (1 / Gamma (c - a)) * (1 / Gamma (d - a)) *
        (1 / Gamma (c - b)) * (1 / Gamma (d - b))) := by
  have hsum : HasSum (dougallTerm a b c d) (dougallRhs a b c d) :=
    tsum_dougallTerm_eq_general hre ▸ (summable_norm_dougallRegularized hre).of_norm.hasSum
  exact hsum

/-- **Pole-free regularized Dougall bilateral `${}_2H_2` summation (`tsum` form)**: for all
`a, b, c, d : ℂ` with `1 < (c + d - a - b).re`. -/
theorem tsum_dougallRegularized {a b c d : ℂ} (hre : 1 < (c + d - a - b).re) :
    (∑' n : ℤ,
      (1 / Gamma (1 - a - n)) * (1 / Gamma (1 - b - n)) *
        (1 / Gamma (c + n)) * (1 / Gamma (d + n))) =
      Gamma (c + d - a - b - 1) * (1 / Gamma (c - a)) * (1 / Gamma (d - a)) *
        (1 / Gamma (c - b)) * (1 / Gamma (d - b)) :=
  (hasSum_dougallRegularized hre).tsum_eq

/-- **Dougall's bilateral `${}_2H_2` summation (unrestricted reciprocal-Gamma form)**: under
`1 < (c + d - a - b).re` and pole-avoidance for `1 - a`, `1 - b`, `c`, `d`, the bilateral
Pochhammer series converges unconditionally to
`Γ(c) Γ(d) Γ(1 - a) Γ(1 - b) Γ(c + d - a - b - 1)` times the product of the four reciprocal Gamma
factors. -/
theorem hasSum_bilateralPochhammer_dougall_regularized {a b c d : ℂ}
    (hre : 1 < (c + d - a - b).re)
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (hb : ∀ k : ℕ, 1 - b + k ≠ 0)
    (hc : ∀ n : ℤ, c + n ≠ 0) (hd : ∀ n : ℤ, d + n ≠ 0) :
    HasSum
      (fun n : ℤ ↦
        (Hypergeometric.bilateralPochhammer a n * Hypergeometric.bilateralPochhammer b n) /
          (Hypergeometric.bilateralPochhammer c n * Hypergeometric.bilateralPochhammer d n))
      (Gamma c * Gamma d * Gamma (1 - a) * Gamma (1 - b) * Gamma (c + d - a - b - 1) *
        (1 / Gamma (c - a)) * (1 / Gamma (d - a)) * (1 / Gamma (c - b)) * (1 / Gamma (d - b))) := by
  convert ((hasSum_dougallRegularized hre).mul_left
    (Gamma c * Gamma d * Gamma (1 - a) * Gamma (1 - b))).congr_fun
    (fun n ↦ Hypergeometric.bilateralPochhammer_mul_div_mul_eq_Gamma ha hb hc hd n) using 1
  ring

/-- **Dougall's bilateral `${}_2H_2` summation (`HasSum` quotient form)**: under
`1 < (c + d - a - b).re`, pole-avoidance for `1 - a`, `1 - b`, `c`, `d`, and non-pole hypotheses
on `c - a`, `d - a`, `c - b`, `d - b` ensuring `Γ(c - a) Γ(d - a) Γ(c - b) Γ(d - b) ≠ 0`,
`∑_{n ∈ ℤ} ((a)_n (b)_n) / ((c)_n (d)_n) =`
`(Γ(c) Γ(d) Γ(1 - a) Γ(1 - b) Γ(c + d - a - b - 1)) / (Γ(c - a) Γ(d - a) Γ(c - b) Γ(d - b))`. -/
theorem hasSum_bilateralPochhammer_dougall {a b c d : ℂ}
    (hre : 1 < (c + d - a - b).re)
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (hb : ∀ k : ℕ, 1 - b + k ≠ 0)
    (hc : ∀ n : ℤ, c + n ≠ 0) (hd : ∀ n : ℤ, d + n ≠ 0)
    (hca : ∀ k : ℕ, c - a + k ≠ 0) (hda : ∀ k : ℕ, d - a + k ≠ 0)
    (hcb : ∀ k : ℕ, c - b + k ≠ 0) (hdb : ∀ k : ℕ, d - b + k ≠ 0) :
    HasSum
      (fun n : ℤ ↦
        (Hypergeometric.bilateralPochhammer a n * Hypergeometric.bilateralPochhammer b n) /
          (Hypergeometric.bilateralPochhammer c n * Hypergeometric.bilateralPochhammer d n))
      ((Gamma c * Gamma d * Gamma (1 - a) * Gamma (1 - b) * Gamma (c + d - a - b - 1)) /
        (Gamma (c - a) * Gamma (d - a) * Gamma (c - b) * Gamma (d - b))) := by
  have hne : ∀ {w : ℂ}, (∀ k : ℕ, w + k ≠ 0) → Gamma w ≠ 0 :=
    fun hw ↦ Gamma_ne_zero fun k hk ↦ hw k (by linear_combination hk)
  convert hasSum_bilateralPochhammer_dougall_regularized hre ha hb hc hd using 1
  field_simp [hne hca, hne hda, hne hcb, hne hdb]

/-- **Dougall's bilateral `${}_2H_2` summation (`tsum` quotient form)**. -/
theorem tsum_bilateralPochhammer_dougall {a b c d : ℂ}
    (hre : 1 < (c + d - a - b).re)
    (ha : ∀ k : ℕ, 1 - a + k ≠ 0) (hb : ∀ k : ℕ, 1 - b + k ≠ 0)
    (hc : ∀ n : ℤ, c + n ≠ 0) (hd : ∀ n : ℤ, d + n ≠ 0)
    (hca : ∀ k : ℕ, c - a + k ≠ 0) (hda : ∀ k : ℕ, d - a + k ≠ 0)
    (hcb : ∀ k : ℕ, c - b + k ≠ 0) (hdb : ∀ k : ℕ, d - b + k ≠ 0) :
    (∑' n : ℤ,
      (Hypergeometric.bilateralPochhammer a n * Hypergeometric.bilateralPochhammer b n) /
        (Hypergeometric.bilateralPochhammer c n * Hypergeometric.bilateralPochhammer d n)) =
      (Gamma c * Gamma d * Gamma (1 - a) * Gamma (1 - b) * Gamma (c + d - a - b - 1)) /
        (Gamma (c - a) * Gamma (d - a) * Gamma (c - b) * Gamma (d - b)) :=
  (hasSum_bilateralPochhammer_dougall hre ha hb hc hd hca hda hcb hdb).tsum_eq

/-- Non-terminating concrete evaluation witness for Dougall's bilateral `${}_2H_2` summation:
at `(a, b, c, d) = (0, 0, 3/2, 3/2)` (where every negative-index term is nonzero and the series
does not terminate in the negative direction), the bilateral sum equals `4 / π`. -/
theorem tsum_bilateralPochhammer_dougall_zero_zero_three_halves :
    (∑' n : ℤ,
      (Hypergeometric.bilateralPochhammer (0 : ℂ) n * Hypergeometric.bilateralPochhammer 0 n) /
        (Hypergeometric.bilateralPochhammer (3 / 2 : ℂ) n *
          Hypergeometric.bilateralPochhammer (3 / 2 : ℂ) n)) = 4 / Real.pi := by
  have h1 : ∀ k : ℕ, (1 : ℂ) - 0 + k ≠ 0 := fun k hk ↦ by
    have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h32 : ∀ n : ℤ, (3 / 2 : ℂ) + n ≠ 0 := fun n hn ↦ by
    have : (3 / 2 : ℝ) + (n : ℝ) = 0 := by simpa using congrArg Complex.re hn
    have h2 : (2 * n + 3 : ℤ) = 0 := by
      exact_mod_cast (by push_cast; linarith : ((2 * n + 3 : ℤ) : ℝ) = 0)
    omega
  have h32_nat : ∀ k : ℕ, (3 / 2 : ℂ) - 0 + k ≠ 0 := fun k ↦ by simpa using h32 (k : ℤ)
  rw [tsum_bilateralPochhammer_dougall (by norm_num) h1 h1 h32 h32 h32_nat h32_nat h32_nat h32_nat]
  have hG32 : Gamma (3 / 2 : ℂ) = 1 / 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Gamma_add_one _ (by norm_num),
      Gamma_one_half_eq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_sq : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) := by
    rw [sq, ← cpow_add _ _ hpi_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cpow_one]
  have hsqrt_ne : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsqrt_sq; exact hpi_ne hsqrt_sq.symm
  rw [show (3 / 2 : ℂ) + 3 / 2 - 0 - 0 - 1 = 2 by norm_num,
    show (3 / 2 : ℂ) - 0 = 3 / 2 by norm_num, sub_zero, Gamma_one, show Gamma (2 : ℂ) = 1 by simp,
    hG32]
  field_simp [hpi_ne, hsqrt_ne]
  rw [hsqrt_sq]; ring

private lemma ascPochhammer_one_half_div_factorial_sq_ge (k : ℕ) :
    (1 : ℝ) / (4 * ((k : ℝ) + 1)) ≤ (((ascPochhammer ℝ k).eval (1 / 2)) / (k ! : ℝ)) ^ 2 := by
  have hprod_ge : ∀ m : ℕ,
      1 / 4 ≤ ((m : ℝ) + 1 / 4) * (((ascPochhammer ℝ m).eval (1 / 2)) / (m ! : ℝ)) ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep : (ascPochhammer ℝ (m + 1)).eval (1 / 2) / ((m + 1)! : ℝ) =
          ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) * ((ascPochhammer ℝ m).eval (1 / 2) / (m ! : ℝ)) := by
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        field_simp [hm1, hfac]; ring
      have hmono : (m : ℝ) + 1 / 4 ≤
          (((m + 1 : ℕ) : ℝ) + 1 / 4) * (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) ^ 2 := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        push_cast; nlinarith
      rw [hstep, mul_pow, ← mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg _))
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
  exact (show (1 : ℝ) / (4 * ((k : ℝ) + 1)) ≤ (1 / 4 : ℝ) / ((k : ℝ) + 1 / 4) by
    rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith).trans
    ((div_le_iff₀ hk_pos).mpr (by linarith [hprod_ge k]))

/-- Boundary-sharpness witness for `1 < (c + d - a - b).re` in Dougall's bilateral summation:
at `(a, b, c, d) = (0, 0, 1/2, 1/2)` all pole-avoidance hypotheses hold and
`(c + d - a - b).re = 1`, yet the bilateral Pochhammer series diverges (its negative-index terms
compare to `(n + 1)⁻¹`). -/
theorem not_summable_bilateralPochhammer_dougall_zero_zero_half :
    ¬ Summable (fun n : ℤ ↦
      (Hypergeometric.bilateralPochhammer (0 : ℂ) n * Hypergeometric.bilateralPochhammer 0 n) /
        (Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) n *
          Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) n)) := by
  intro hs
  have hre_sum := Complex.reCLM.summable
    (hs.comp_injective (neg_injective.comp Nat.cast_injective))
  have hpoch_real : ∀ k : ℕ, (ascPochhammer ℂ k).eval (1 / 2 : ℂ) =
      (((ascPochhammer ℝ k).eval (1 / 2 : ℝ) : ℝ) : ℂ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  have hterm : ∀ k : ℕ,
      Complex.reCLM
        ((Hypergeometric.bilateralPochhammer (0 : ℂ) (-(k : ℤ)) *
          Hypergeometric.bilateralPochhammer 0 (-(k : ℤ))) /
        (Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) (-(k : ℤ)) *
          Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) (-(k : ℤ)))) =
        (((ascPochhammer ℝ k).eval (1 / 2)) / (k ! : ℝ)) ^ 2 := fun k ↦ by
    have hdiv := Hypergeometric.bilateralPochhammer_neg_natCast_div (K := ℂ) (0 : ℂ) (1 / 2 : ℂ) k
    rw [show (1 : ℂ) - (1 / 2 : ℂ) = 1 / 2 by norm_num, sub_zero, ascPochhammer_eval_one] at hdiv
    rw [← div_mul_div_comm, hdiv, ← sq, hpoch_real k, reCLM_apply]
    exact congrArg Complex.re (by push_cast; rfl :
      ((((ascPochhammer ℝ k).eval (1 / 2 : ℝ) : ℝ) : ℂ) / (k ! : ℂ)) ^ 2 =
        (((((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) / (k ! : ℝ)) ^ 2 : ℝ) : ℂ))
  simp_rw [Function.comp_apply, hterm] at hre_sum
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) :=
    ((hre_sum.of_nonneg_of_le (fun _ ↦ by positivity)
      ascPochhammer_one_half_div_factorial_sq_ge).mul_left 4).congr fun k ↦ by field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hharm))

end Complex

/-! ### 3. Complex Gamma Log-Zeta Power Series on `‖z‖ < 1` -/

namespace Complex

private lemma summable_one_div_add_one_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma tsum_one_div_add_one_sq_le : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  have htele : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
    fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [div_sub_div _ _ hk1.ne' hk2.ne', show (1 : ℝ) * (k + 2) - (k + 1) * 1 = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hk1 hk2) (by nlinarith)
  have hst : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))]
    have hsum_eq : ∀ N : ℕ,
        ∑ k ∈ range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htail : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 :=
    (Summable.tsum_le_tsum htele (hst.summable.of_nonneg_of_le (fun _ ↦ by positivity) htele)
      hst.summable).trans_eq hst.tsum_eq
  rw [summable_one_div_add_one_sq.tsum_eq_zero_add, Nat.cast_zero,
    show (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 by norm_num,
    show (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
      ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 from tsum_congr fun k ↦ by push_cast; ring_nf]
  linarith

private lemma norm_riemannZeta_add_two_le (m : ℕ) : ‖riemannZeta ((m : ℂ) + 2)‖ ≤ 2 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow
    (by simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) m])]
  have hnorm_term : ∀ k : ℕ,
      ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((m : ℂ) + 2)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hrpow : ((k : ℝ) + 1) ^ (2 : ℝ) ≤ ((k : ℝ) + 1) ^ (((m : ℂ) + 2).re) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [Real.rpow_two] at hrpow; exact one_div_le_one_div_of_le (by positivity) hrpow
  have hsum_c := summable_one_div_add_one_sq.of_norm_bounded hnorm_term
  exact ((norm_tsum_le_tsum_norm hsum_c.norm).trans
    (Summable.tsum_le_tsum hnorm_term hsum_c.norm summable_one_div_add_one_sq)).trans
    tsum_one_div_add_one_sq_le

private lemma hasDerivAt_tsum_riemannZeta_div_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * w ^ (m + 2))
      (∑' m : ℕ, riemannZeta ((m : ℂ) + 2) * z ^ (m + 1)) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hu : Summable (fun m : ℕ ↦ (2 : ℝ) * r ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2).comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (m : ℕ) (w : ℂ) ↦ riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * w ^ (m + 2))
    (g' := fun (m : ℕ) (w : ℂ) ↦ riemannZeta ((m : ℂ) + 2) * w ^ (m + 1))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (y₀ := 0)
    (fun m w _ ↦ ?_) (fun m w hw ↦ ?_) (Metric.mem_ball_self hr0) (by simp)
    (by rwa [Metric.mem_ball, dist_zero_right])
  · refine ((hasDerivAt_pow (m + 2) w).const_mul
      (riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2))).congr_deriv ?_
    have hm_ne : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    rw [show m + 2 - 1 = m + 1 by omega, show ((m + 2 : ℕ) : ℂ) = (m : ℂ) + 2 by push_cast; ring]
    field_simp [hm_ne]
  · rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_riemannZeta_add_two_le m) (pow_le_pow_left₀ (norm_nonneg w) hw.le _)
      (pow_nonneg (norm_nonneg w) _) zero_le_two

private lemma tsum_riemannZeta_mul_pow_eq_gaussSeries {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' m : ℕ, riemannZeta ((m : ℂ) + 2) * z ^ (m + 1)) =
      -(∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 - z + n))) := by
  let F : ℕ × ℕ → ℂ := fun p ↦ z ^ (p.1 + 1) / ((p.2 : ℂ) + 1) ^ (p.1 + 2)
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ = ‖z‖ ^ (p.1 + 1) / ((p.2 : ℝ) + 1) ^ (p.1 + 2) :=
    fun ⟨m, n⟩ ↦ by
      rw [norm_div, norm_pow, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simp_rw [hF_norm]
      have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ (m + 2)) := by
        simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
      exact (hs.mul_left (‖z‖ ^ (m + 1))).congr fun n ↦ by ring
    · have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ) * ‖z‖ ^ (m + 1)) :=
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2).comp_injective
          (fun _ _ h ↦ Nat.add_right_cancel h)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
      simp_rw [hF_norm, div_eq_mul_inv, tsum_mul_left]
      have hle2 : ∀ n : ℕ, (((n : ℝ) + 1) ^ (m + 2))⁻¹ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by omega))
      have hs2 : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
        simpa [one_div] using summable_one_div_add_one_sq
      have htsum_le : (∑' n : ℕ, (((n : ℝ) + 1) ^ (m + 2))⁻¹) ≤ 2 :=
        (Summable.tsum_le_tsum hle2 (hs2.of_nonneg_of_le (fun _ ↦ by positivity) hle2) hs2).trans
          (by simpa [one_div] using tsum_one_div_add_one_sq_le)
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left htsum_le (pow_nonneg (norm_nonneg z) _)
  have hcomm := Summable.tsum_comm (f := fun m n ↦ F (m, n)) hsum_norm.of_norm
  have hrow : ∀ m : ℕ, (∑' n : ℕ, F (m, n)) = riemannZeta ((m : ℂ) + 2) * z ^ (m + 1) := fun m ↦ by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow
      (by simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) m]),
      ← tsum_mul_right]
    exact tsum_congr fun n ↦ by
      simp only [F, show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]; ring
  have hcol : ∀ n : ℕ, (∑' m : ℕ, F (m, n)) = -(1 / ((n : ℂ) + 1) - 1 / (1 - z + n)) := fun n ↦ by
    have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hratio : ‖z / ((n : ℂ) + 1)‖ < 1 := by
      rw [norm_div, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)]
      exact (div_le_self (norm_nonneg z) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hz
    have hmul := (hasSum_geometric_of_norm_lt_one hratio).mul_left (z / ((n : ℂ) + 1) ^ 2)
    rw [show (fun m : ℕ ↦ z / ((n : ℂ) + 1) ^ 2 * (z / ((n : ℂ) + 1)) ^ m) = fun m ↦ F (m, n) by
      funext m; simp only [F, div_pow]
      rw [div_mul_div_comm, ← pow_succ', ← pow_add, show 2 + m = m + 2 by omega]] at hmul
    have h1zn_ne : (1 : ℂ) - z + n ≠ 0 := fun h0 ↦ by
      rw [show z = (n : ℂ) + 1 by linear_combination -h0, div_self hn_ne, norm_one] at hratio
      exact lt_irrefl 1 hratio
    rw [hmul.tsum_eq, show (1 : ℂ) - z / ((n : ℂ) + 1) = (1 - z + n) / ((n : ℂ) + 1) by
      field_simp [hn_ne]; ring, inv_div]
    field_simp [hn_ne, h1zn_ne]; ring
  simp_rw [← hrow, hcomm.symm, hcol, tsum_neg]

/-- **Complex Gamma log-zeta power series on the open unit disk**: for all `z : ℂ` with `‖z‖ < 1`,
`Γ(1 - z) = exp(γ z + ∑_{n ≥ 0} ζ(n + 2) / (n + 2) * z ^ (n + 2))`. -/
theorem Gamma_one_sub_eq_exp_tsum_riemannZeta {z : ℂ} (hz : ‖z‖ < 1) :
    Gamma (1 - z) =
      exp (Real.eulerMascheroniConstant * z +
        ∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)) := by
  let U : Set ℂ := Metric.ball 0 1
  let G : ℂ → ℂ := fun w ↦
    Real.eulerMascheroniConstant * w +
      ∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * w ^ (n + 2)
  let H : ℂ → ℂ := fun w ↦ Gamma (1 - w) * exp (-G w)
  have hmemU : ∀ {w : ℂ}, w ∈ U → ‖w‖ < 1 := fun hw ↦ by simpa [U] using hw
  have h1w_np : ∀ {w : ℂ}, w ∈ U → ∀ m : ℕ, 1 - w ≠ -(m : ℂ) := fun {w} hw m hm ↦ by
    have hre := congrArg Complex.re hm; rw [sub_re, one_re, neg_re, natCast_re] at hre
    linarith [re_le_norm w, hmemU hw, Nat.cast_nonneg (α := ℝ) m]
  have hH_hasDeriv : ∀ w ∈ U, HasDerivAt H 0 w := fun w hw ↦ by
    have hG_deriv : HasDerivAt G (-digamma (1 - w)) w := by
      refine (((hasDerivAt_id w).const_mul (Real.eulerMascheroniConstant : ℂ)).add
        (hasDerivAt_tsum_riemannZeta_div_mul_pow (hmemU hw))).congr_deriv ?_
      rw [mul_one, tsum_riemannZeta_mul_pow_eq_gaussSeries (hmemU hw),
        digamma_eq_gaussSeries (h1w_np hw)]; ring
    have hGam : HasDerivAt (fun u : ℂ ↦ Gamma (1 - u)) (-deriv Gamma (1 - w)) w := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        HasDerivAt.comp w (differentiableAt_Gamma (1 - w) (h1w_np hw)).hasDerivAt
          ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w))
    have hexp : HasDerivAt (fun u : ℂ ↦ exp (-G u)) (exp (-G w) * digamma (1 - w)) w :=
      (by simpa only [neg_neg] using hG_deriv.fun_neg :
        HasDerivAt (fun u : ℂ ↦ -G u) (digamma (1 - w)) w).cexp
    refine (hGam.mul hexp).congr_deriv ?_
    rw [digamma_def, logDeriv_apply]; have hGne := Gamma_ne_zero (h1w_np hw)
    field_simp [hGne]; ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hH_hasDeriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hH_hasDeriv w hw).deriv) (by simpa [U] using hz) (by simp [U] : (0 : ℂ) ∈ U)
  rw [show H 0 = 1 by simp [H, G]] at hconst
  exact mul_right_cancel₀ (exp_ne_zero (-G z))
    (hconst.trans (by rw [← exp_add, add_neg_cancel, exp_zero]))

/-- **Reciprocal log-zeta power series for `(exp(γ z) * Γ(1 + z))⁻¹`** on `‖z‖ < 1`:
`(exp(γ z) * Γ(1 + z))⁻¹ = exp(∑_{n ≥ 0} (-1)^(n + 1) * ζ(n + 2) / (n + 2) * z ^ (n + 2))`. -/
theorem inv_exp_mul_Gamma_one_add_eq_exp_tsum_riemannZeta {z : ℂ} (hz : ‖z‖ < 1) :
    (exp (Real.eulerMascheroniConstant * z) * Gamma (1 + z))⁻¹ =
      exp (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) *
        z ^ (n + 2)) := by
  have hG := Gamma_one_sub_eq_exp_tsum_riemannZeta (z := -z) (by simpa using hz)
  rw [sub_neg_eq_add] at hG
  have hsum_neg :
      -(∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * (-z) ^ (n + 2)) =
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) *
          z ^ (n + 2) := by
    rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℂ) (n + 1)]; ring
  rw [hG, ← exp_add, ← exp_neg]; congr 1; linear_combination hsum_neg

/-- **Regularized Euler reflection product on `z ≠ 0`**:
`(exp(γ z) * Γ(1 + z) * (exp(-γ z) * Γ(1 - z)))⁻¹ = sin(π z) / (π z)`. -/
theorem inv_exp_mul_Gamma_one_add_mul_one_sub {z : ℂ} (hz0 : z ≠ 0) :
    (exp (Real.eulerMascheroniConstant * z) * Gamma (1 + z) *
        (exp (-Real.eulerMascheroniConstant * z) * Gamma (1 - z)))⁻¹ =
      sin (Real.pi * z) / (Real.pi * z) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_cancel : exp (Real.eulerMascheroniConstant * z) * Gamma (1 + z) *
      (exp (-Real.eulerMascheroniConstant * z) * Gamma (1 - z)) =
      Gamma (1 + z) * Gamma (1 - z) := by
    rw [show exp (Real.eulerMascheroniConstant * z) * Gamma (1 + z) *
        (exp (-Real.eulerMascheroniConstant * z) * Gamma (1 - z)) =
        (exp (Real.eulerMascheroniConstant * z) * exp (-Real.eulerMascheroniConstant * z)) *
          (Gamma (1 + z) * Gamma (1 - z)) by ring, ← exp_add,
      show (Real.eulerMascheroniConstant : ℂ) * z +
        -(Real.eulerMascheroniConstant : ℂ) * z = 0 by ring, exp_zero, one_mul]
  rw [hexp_cancel, add_comm 1 z, Gamma_add_one z hz0, mul_assoc, Gamma_mul_Gamma_one_sub z]
  field_simp [hpi_ne, hz0]

end Complex

end
