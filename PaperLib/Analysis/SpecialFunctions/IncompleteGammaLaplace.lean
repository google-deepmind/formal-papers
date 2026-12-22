module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Integer-Order Laplace and Logarithmic-Mellin Integrals for Incomplete Gamma Functions

This module establishes integer-order negative-index identities and Laplace-type integral
evaluations involving `Real.upperIncompleteGamma` ($\Gamma(-n, y)$) and `Real.digamma`
($\psi(n + 1)$).

## Main declarations

* `Real.factorial_mul_upperIncompleteGamma_neg_nat`: alternating binomial expansion of
  $n!\,\Gamma(-n, y)$ in terms of scaled upper incomplete Gamma functions
  $\Psi(k, y) = y^{-k}\Gamma(k, y)$ for $y > 0$.
* `Real.integrableOn_pow_mul_exp_neg_div_one_add_mul`: integrability of
  $x^n e^{-c x} / (1 + \rho x)$ on $(0, \infty)$ for $c, \rho > 0$.
* `Real.integral_Ioi_pow_mul_exp_neg_div_one_add_mul`: Laplace transform evaluation
  $\int_0^\infty x^n e^{-c x} (1 + \rho x)^{-1}\,dx = \Gamma(n + 1)\rho^{-(n+1)} e^{c/\rho}
  \Gamma(-n, c/\rho)$ (Gradshteyn and Ryzhik, 7th ed., formula 3.383-10).
* `Real.integrableOn_pow_mul_exp_neg_mul_log`: integrability of $x^n e^{-c x} \log x$ on
  $(0, \infty)$ for $c > 0$.
* `Real.integral_Ioi_pow_mul_exp_neg_mul_log`: logarithmic Laplace-Mellin evaluation
  $\int_0^\infty x^n e^{-c x} \log x\,dx = \Gamma(n + 1) c^{-(n+1)}(\psi(n + 1) - \log c)$
  (Gradshteyn and Ryzhik, 7th ed., formula 4.352-1).

## References

* Vaibhav Kumar, Barry Cardiff, Mark F. Flanagan, *NOMA-Based Cooperative Relaying with Receive
  Diversity in Nakagami-m Fading Channels*, arXiv:2011.11692 (2020) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Negative-integer upper incomplete Gamma expansion -/

private lemma succ_mul_choose_eq_choose_mul_succ (m k : ℕ) :
    (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc
        (m + 2) * (m + 1).choose (k + 1)
          = (m + 2) * (m.choose k + m.choose (k + 1)) := by rw [Nat.choose_succ_succ]
        _ = (m + 1) * m.choose k + (m + 1) * m.choose (k + 1) + m.choose k + m.choose (k + 1) := by
            ring
        _ = (m + 1).choose (k + 1) * (k + 1) + (m + 1).choose (k + 2) * (k + 2) +
              (m + 1).choose (k + 1) := by
            rw [← ih k, ← ih (k + 1), Nat.choose_succ_succ m k]
            ring
        _ = ((m + 1).choose (k + 1) + (m + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (m + 2).choose (k + 2) * (k + 2) := by rw [← Nat.choose_succ_succ]

private lemma scaledUpperGamma_nat_add_one (k : ℕ) {y : ℝ} (hy : 0 < y) :
    scaledUpperGamma ((k + 1 : ℕ) : ℝ) y =
      (k : ℝ) * y⁻¹ * scaledUpperGamma (k : ℝ) y + y⁻¹ * Real.exp (-y) := by
  have hrec := upperIncompleteGamma_add_one_of_pos_right (k : ℝ) hy
  rw [scaledUpperGamma_def, scaledUpperGamma_def, Nat.cast_succ, hrec, neg_add_rev,
    rpow_add hy, rpow_neg_one]
  have hy_pow : y ^ (-(k : ℝ)) * y ^ (k : ℝ) = 1 := by
    rw [← rpow_add hy, neg_add_cancel, rpow_zero]
  calc
    y⁻¹ * y ^ (-(k : ℝ)) * ((k : ℝ) * upperIncompleteGamma (k : ℝ) y + y ^ (k : ℝ) * Real.exp (-y))
      = (k : ℝ) * y⁻¹ * (y ^ (-(k : ℝ)) * upperIncompleteGamma (k : ℝ) y) +
          y⁻¹ * (y ^ (-(k : ℝ)) * y ^ (k : ℝ)) * Real.exp (-y) := by ring
    _ = (k : ℝ) * y⁻¹ * (y ^ (-(k : ℝ)) * upperIncompleteGamma (k : ℝ) y) +
          y⁻¹ * Real.exp (-y) := by rw [hy_pow, mul_one]

private lemma alternating_scaledUpperGamma_succ_sum (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) =
      (n.factorial : ℝ) * y ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-y) := by
  induction n with
  | zero =>
    simp [scaledUpperGamma_def, upperIncompleteGamma_one_left hy.le]
  | succ m ih =>
    have hbinom :
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) * (y⁻¹ * Real.exp (-y)) = 0 := by
      have hpow : (1 + (-1 : ℝ)) ^ (m + 1) =
          ∑ k ∈ Finset.range (m + 2),
            (1 : ℝ) ^ k * (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) :=
        add_pow (1 : ℝ) (-1 : ℝ) (m + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, one_mul] at hpow
      rw [← Finset.sum_mul]
      have hsum :
          ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) = 0 := by
        simpa only [mul_comm] using hpow.symm
      rw [hsum, zero_mul]
    have hsplit :
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) *
            scaledUpperGamma ((k + 1 : ℕ) : ℝ) y =
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) *
            ((k : ℝ) * y⁻¹ * scaledUpperGamma (k : ℝ) y) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hsub :
          (∑ k ∈ Finset.range (m + 2),
            (((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y -
            ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) *
              ((k : ℝ) * y⁻¹ * scaledUpperGamma (k : ℝ) y))) =
          ∑ k ∈ Finset.range (m + 2),
            ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k) * (y⁻¹ * Real.exp (-y)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [scaledUpperGamma_nat_add_one k hy]
        ring
      rw [hsub, hbinom]
    rw [hsplit, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hterm :
        (∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m + 1 - (k + 1)) *
            (((k + 1 : ℕ) : ℝ) * y⁻¹ * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y)) =
        ((m + 1 : ℕ) : ℝ) * y⁻¹ *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast (succ_mul_choose_eq_choose_mul_succ m k).symm
      rw [Nat.succ_sub_succ_eq_sub]
      calc
        ((m + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m - k) *
            (((k + 1 : ℕ) : ℝ) * y⁻¹ * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y)
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (m - k) * y⁻¹ *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * y⁻¹ *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * y⁻¹ *
              ((m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) := by
            ring
    rw [hterm, ih]
    have hy_exp :
        y⁻¹ * y ^ (-((m + 1 : ℕ) : ℝ)) = y ^ (-((m + 2 : ℕ) : ℝ)) := by
      rw [← rpow_neg_one y, ← rpow_add hy]
      congr 1
      push_cast
      ring
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc
      ((m + 1 : ℕ) : ℝ) * y⁻¹ * ((m.factorial : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) * Real.exp (-y))
        = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) *
            (y⁻¹ * y ^ (-((m + 1 : ℕ) : ℝ))) * Real.exp (-y) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * y ^ (-((m + 2 : ℕ) : ℝ)) * Real.exp (-y) := by
          rw [hy_exp]

/-- Alternating binomial expansion of `n! * Γ(-n, y)` in terms of scaled upper incomplete
Gamma functions `Ψ(k, y) = y ^ (-k) * Γ(k, y)` for every `n : ℕ` and `0 < y`. -/
theorem factorial_mul_upperIncompleteGamma_neg_nat (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (n.factorial : ℝ) * upperIncompleteGamma (-(n : ℝ)) y =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma (k : ℝ) y := by
  induction n with
  | zero =>
    simp [scaledUpperGamma_def]
  | succ m ih =>
    have hrec := upperIncompleteGamma_add_one_of_pos_right (-((m + 1 : ℕ) : ℝ)) hy
    have hshift : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
    rw [hshift] at hrec
    have hlhs :
        (((m + 1).factorial : ℝ) * upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) y) =
          (m.factorial : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) * Real.exp (-y) -
            (m.factorial : ℝ) * upperIncompleteGamma (-(m : ℝ)) y := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc
        (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) y
          = (m.factorial : ℝ) *
              (((m + 1 : ℕ) : ℝ) * upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) y) := by
            ring
        _ = (m.factorial : ℝ) *
              (y ^ (-((m + 1 : ℕ) : ℝ)) * Real.exp (-y) - upperIncompleteGamma (-(m : ℝ)) y) := by
            congr 1; linarith
        _ = (m.factorial : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) * Real.exp (-y) -
              (m.factorial : ℝ) * upperIncompleteGamma (-(m : ℝ)) y := by ring
    rw [hlhs, ih, ← alternating_scaledUpperGamma_succ_sum m hy]
    rw [Finset.sum_range_succ' _ (m + 1)]
    have hsplit_ih :
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma (k : ℝ) y) =
        (∑ k ∈ Finset.range (m + 1),
          (m.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m - (k + 1)) *
            scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) +
          (m.choose 0 : ℝ) * (-1 : ℝ) ^ (m - 0) * scaledUpperGamma ((0 : ℕ) : ℝ) y := by
      rw [Finset.sum_range_succ' _ m]
      congr 1
      have hzero : m.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [Finset.sum_range_succ, hzero]
      simp
    rw [hsplit_ih]
    have hrearr :
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) -
        ((∑ k ∈ Finset.range (m + 1),
            (m.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m - (k + 1)) *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) +
          (m.choose 0 : ℝ) * (-1 : ℝ) ^ (m - 0) * scaledUpperGamma ((0 : ℕ) : ℝ) y) =
        ((∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) -
          (∑ k ∈ Finset.range (m + 1),
            (m.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m - (k + 1)) *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y)) +
          -((m.choose 0 : ℝ) * (-1 : ℝ) ^ (m - 0) * scaledUpperGamma ((0 : ℕ) : ℝ) y) := by ring
    rw [hrearr]
    congr 1
    · have hsub :
          (∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m + 1 - (k + 1)) *
              scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) =
          ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) * scaledUpperGamma ((k + 1 : ℕ) : ℝ) y -
              (m.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (m - (k + 1)) *
                scaledUpperGamma ((k + 1 : ℕ) : ℝ) y) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) with rfl | hkm
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
          simp
        · have hexp : m - k = (m - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          ring
      rw [hsub, Finset.sum_sub_distrib]
    · symm
      rw [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_succ']
      rw [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      ring

/-! ### Rational-exponential Laplace integral (Gradshteyn–Ryzhik 3.383-10) -/

private lemma rational_laplace_integrand_eq {n : ℕ} {c ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    x ^ n * Real.exp (-(c * x)) / (1 + ρ * x) =
      (1 / ρ ^ n) *
        ((1 + ρ * x) ^ (-1 : ℝ) * (ρ * x) ^ n * Real.exp (-((c / ρ) * (ρ * x)))) := by
  have h1 : 0 < 1 + ρ * x := by positivity
  rw [rpow_neg_one, mul_pow, ← mul_assoc (c / ρ), div_mul_cancel₀ c hρ.ne']
  field_simp [hρ.ne', h1.ne']

/-- Integrability of `x ^ n * exp (-(c * x)) / (1 + ρ * x)` on `(0, ∞)` for `0 < c` and
`0 < ρ`. -/
theorem integrableOn_pow_mul_exp_neg_div_one_add_mul (n : ℕ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) / (1 + ρ * x)) (Ioi 0) := by
  have hbase : IntegrableOn
      (fun u : ℝ ↦ (1 + u) ^ (-1 : ℝ) * u ^ n * Real.exp (-((c / ρ) * u))) (Ioi 0) :=
    integrableOn_one_add_rpow_mul_pow_exp_neg n (-1) (div_pos hc hρ)
  have hcomp : IntegrableOn
      (fun x : ℝ ↦ (1 + ρ * x) ^ (-1 : ℝ) * (ρ * x) ^ n * Real.exp (-((c / ρ) * (ρ * x))))
      (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ (1 + u) ^ (-1 : ℝ) * u ^ n * Real.exp (-((c / ρ) * u))) 0 hρ).2
      (by simpa only [mul_zero] using hbase)
  have hmul : IntegrableOn
      (fun x : ℝ ↦ (1 / ρ ^ n) *
        ((1 + ρ * x) ^ (-1 : ℝ) * (ρ * x) ^ n * Real.exp (-((c / ρ) * (ρ * x)))))
      (Ioi 0) :=
    hcomp.const_mul (1 / ρ ^ n)
  exact hmul.congr_fun
    (fun x hx ↦ (rational_laplace_integrand_eq hρ hx).symm) measurableSet_Ioi

/-- Rational-exponential Laplace integral (Gradshteyn–Ryzhik 3.383-10): for `n : ℕ`, `0 < c`,
and `0 < ρ`,
`∫ x in Set.Ioi 0, x ^ n * exp (-(c * x)) / (1 + ρ * x) =`
`Real.Gamma (n + 1) / ρ ^ (n + 1) * exp (c / ρ) * upperIncompleteGamma (-n) (c / ρ)`. -/
theorem integral_Ioi_pow_mul_exp_neg_div_one_add_mul (n : ℕ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(c * x)) / (1 + ρ * x) =
      Gamma ((n : ℝ) + 1) / ρ ^ (n + 1) * Real.exp (c / ρ) *
        upperIncompleteGamma (-(n : ℝ)) (c / ρ) := by
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(c * x)) / (1 + ρ * x) =
      ∫ x in Ioi (0 : ℝ), (1 / ρ ^ n) *
        ((1 + ρ * x) ^ (-1 : ℝ) * (ρ * x) ^ n * Real.exp (-((c / ρ) * (ρ * x)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ rational_laplace_integrand_eq hρ hx
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 + u) ^ (-1 : ℝ) * u ^ n * Real.exp (-((c / ρ) * u))) 0 hρ,
    mul_zero, smul_eq_mul,
    integral_Ioi_one_add_rpow_mul_pow_exp_neg n (-1) (div_pos hc hρ)]
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma (-1 + (k : ℝ) + 1) (c / ρ)) =
      (n.factorial : ℝ) * upperIncompleteGamma (-(n : ℝ)) (c / ρ) := by
    have hsimp :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma (-1 + (k : ℝ) + 1) (c / ρ)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma (k : ℝ) (c / ρ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : -1 + (k : ℝ) + 1 = (k : ℝ) := by ring
      rw [hk]
    rw [hsimp, factorial_mul_upperIncompleteGamma_neg_nat n (div_pos hc hρ)]
  rw [hsum, ← Nat.cast_succ, ← Gamma_nat_eq_factorial, pow_succ, Nat.cast_succ]
  field_simp [hρ.ne']

/-! ### Logarithmic Laplace-Mellin integral (Gradshteyn–Ryzhik 4.352-1) -/

/-- Integrability of `x ^ n * exp (-(c * x)) * log x` on `(0, ∞)` for every `n : ℕ` and
`0 < c`. -/
theorem integrableOn_pow_mul_exp_neg_mul_log (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) * Real.log x) (Ioi 0) := by
  have h01 : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) * Real.log x) (Ioc 0 1) := by
    have hlog : IntegrableOn Real.log (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        intervalIntegral.intervalIntegrable_log'
    have hcont : Continuous (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x))) :=
      (continuous_pow n).mul (continuous_exp.comp (continuous_const.mul continuous_id).neg)
    have hbdd : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) * Real.log x) (Ioc 0 1) := by
      refine hlog.bdd_mul (c := 1) hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le n) (exp_nonneg _))]
      calc
        x ^ n * Real.exp (-(c * x))
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hx.1.le hx.2)
              (Real.exp_le_one_iff.2 (by nlinarith [hx.1])) (exp_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact hbdd
  have h1inf : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) * Real.log x) (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (((n + 2 : ℕ) : ℝ) - 1) * Real.exp (-(c * x)))
        (Ioi 1) :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hc zero_le_one
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x)) * Real.log x) (Ioi 1) :=
      (((continuous_pow n).mul
        (continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn).mul
        (Real.continuousOn_log.mono fun x (hx : (1 : ℝ) < x) ↦ (zero_lt_one.trans hx).ne')
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (1 : ℝ) < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hx0.le n) (exp_nonneg _)) (Real.log_nonneg hx.le))]
    have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hrpow : x ^ (((n + 2 : ℕ) : ℝ) - 1) = x ^ n * x := by
      have hexp : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, rpow_natCast x (n + 1), pow_succ]
    rw [hrpow]
    calc
      x ^ n * Real.exp (-(c * x)) * Real.log x
        ≤ x ^ n * Real.exp (-(c * x)) * x :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (pow_nonneg hx0.le n) (exp_nonneg _))
      _ = x ^ n * x * Real.exp (-(c * x)) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

private lemma hasDerivAt_neg_pow_mul_exp_neg_mul_log (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ (n + 1) * Real.exp (-t) * Real.log t))
      (u ^ (n + 1) * Real.exp (-u) * Real.log u -
        ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u) * Real.log u) -
        u ^ n * Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * u ^ n) u := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) u
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have h3 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hu_pow : u ^ (n + 1) * u⁻¹ = u ^ n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu.ne', mul_one]
  have hprod := ((h1.mul h2).mul h3).neg
  refine hprod.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  calc
    -((((n + 1 : ℕ) : ℝ) * u ^ n * Real.exp (-u) + u ^ (n + 1) * -Real.exp (-u)) * Real.log u +
        u ^ (n + 1) * Real.exp (-u) * u⁻¹)
      = u ^ (n + 1) * Real.exp (-u) * Real.log u -
          ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u) * Real.log u) -
          (u ^ (n + 1) * u⁻¹) * Real.exp (-u) := by ring
    _ = u ^ (n + 1) * Real.exp (-u) * Real.log u -
          ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u) * Real.log u) -
          u ^ n * Real.exp (-u) := by rw [hu_pow]

private lemma tendsto_neg_pow_mul_exp_neg_mul_log_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ -(t ^ (n + 1) * Real.exp (-t) * Real.log t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (n + 2) * Real.exp (-t)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)
  have hbound : Tendsto (fun t : ℝ ↦ t ^ (n + 1) * Real.exp (-t) * Real.log t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (exp_nonneg _))
        (Real.log_nonneg ht)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hlog : Real.log t ≤ t :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)).trans (by linarith)
      calc
        t ^ (n + 1) * Real.exp (-t) * Real.log t
          ≤ t ^ (n + 1) * Real.exp (-t) * t :=
            mul_le_mul_of_nonneg_left hlog
              (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (exp_nonneg _))
        _ = t ^ (n + 2) * Real.exp (-t) := by rw [pow_succ]; ring
  simpa only [neg_zero] using hbound.neg

private lemma tendsto_neg_pow_mul_exp_neg_mul_log_nhdsGT_zero (n : ℕ) :
    Tendsto (fun t : ℝ ↦ -(t ^ (n + 1) * Real.exp (-t) * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ -(t ^ n * Real.exp (-t) * (t * Real.log t))) :=
    (((continuous_pow n).mul (continuous_exp.comp continuous_neg)).mul Real.continuous_mul_log).neg
  have hlim : Tendsto (fun t : ℝ ↦ -(t ^ n * Real.exp (-t) * (t * Real.log t))) (𝓝[>] 0) (𝓝 0) := by
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp
  refine hlim.congr fun t ↦ ?_
  rw [pow_succ]
  ring

private lemma integral_Ioi_pow_mul_exp_neg_mul_log_one (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) * Real.log u =
      Gamma ((n : ℝ) + 1) * digamma ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    have hgamma : eulerMascheroniConstant = -∫ u in Ioi (0 : ℝ), Real.log u * Real.exp (-u) :=
      eulerMascheroniConstant_eq_neg_integral_log
    have hcongr :
        ∫ u in Ioi (0 : ℝ), u ^ 0 * Real.exp (-u) * Real.log u =
        ∫ u in Ioi (0 : ℝ), Real.log u * Real.exp (-u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [pow_zero, one_mul, mul_comm]
    rw [hcongr, Nat.cast_zero, zero_add, Gamma_one, digamma_one, one_mul]
    linarith
  | succ m ih =>
    let g : ℝ → ℝ := fun u ↦
      u ^ (m + 1) * Real.exp (-u) * Real.log u -
        ((m + 1 : ℕ) : ℝ) * (u ^ m * Real.exp (-u) * Real.log u) -
        u ^ m * Real.exp (-u)
    have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (m + 1) * Real.exp (-u) * Real.log u) (Ioi 0) := by
      simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_log (m + 1) zero_lt_one
    have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-u) * Real.log u) (Ioi 0) := by
      simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_log m zero_lt_one
    have hint3 : IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-u)) (Ioi 0) := by
      have h3 := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
        (s := (m : ℝ) + 1) (c := 1) (a := 0) (by positivity) zero_lt_one le_rfl
      refine h3.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, rpow_natCast u m, one_mul]
    have hg_int : IntegrableOn g (Ioi 0) :=
      (hint1.sub (hint2.const_mul _)).sub hint3
    have ha_val : ∀ a : ℝ, 0 < a →
        ∫ u in Ioi a, g u = a ^ (m + 1) * Real.exp (-a) * Real.log a := fun a ha ↦ by
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun u (hu : a ≤ u) ↦ hasDerivAt_neg_pow_mul_exp_neg_mul_log m (ha.trans_le hu))
        (hg_int.mono_set (Ioi_subset_Ioi ha.le))
        (tendsto_neg_pow_mul_exp_neg_mul_log_atTop m)
      simpa only [zero_sub, neg_neg] using hftc
    have hlim_int : Tendsto (fun a : ℝ ↦ ∫ u in Ioi a, g u) (𝓝[>] 0)
        (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
      have hdom : Tendsto (fun a : ℝ ↦ ∫ u : ℝ, (Ioi a).indicator g u) (𝓝[>] 0)
          (𝓝 (∫ u : ℝ, (Ioi (0 : ℝ)).indicator g u)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u ↦ ‖(Ioi (0 : ℝ)).indicator g u‖)
          ?_ ?_ ((hg_int.integrable_indicator measurableSet_Ioi).norm) ?_
        · filter_upwards [self_mem_nhdsWithin] with a (ha : (0 : ℝ) < a)
          exact ((hg_int.mono_set (Ioi_subset_Ioi ha.le)).integrable_indicator
            measurableSet_Ioi).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with a (ha : (0 : ℝ) < a)
          exact Eventually.of_forall fun u ↦ by
            by_cases hu : a < u
            · rw [indicator_of_mem (mem_Ioi.2 hu), indicator_of_mem (mem_Ioi.2 (ha.trans hu))]
            · rw [indicator_of_notMem (show u ∉ Ioi a from hu), norm_zero]
              exact norm_nonneg _
        · exact Eventually.of_forall fun u ↦ by
            by_cases hu : (0 : ℝ) < u
            · rw [indicator_of_mem (mem_Ioi.2 hu)]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with a ha
              rw [indicator_of_mem (mem_Ioi.2 ha)]
            · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with a (ha : (0 : ℝ) < a)
              rw [indicator_of_notMem (show u ∉ Ioi a from fun h ↦ hu (ha.trans h))]
      simpa only [integral_indicator measurableSet_Ioi] using hdom
    have hlim_rhs : Tendsto (fun a : ℝ ↦ a ^ (m + 1) * Real.exp (-a) * Real.log a) (𝓝[>] 0)
        (𝓝 0) := by
      simpa only [neg_neg, neg_zero] using (tendsto_neg_pow_mul_exp_neg_mul_log_nhdsGT_zero m).neg
    have hg_zero : ∫ u in Ioi (0 : ℝ), g u = 0 :=
      tendsto_nhds_unique (hlim_int.congr' (by
        filter_upwards [self_mem_nhdsWithin] with a ha using ha_val a ha)) hlim_rhs
    have hg_expand :
        ∫ u in Ioi (0 : ℝ), g u =
          (∫ u in Ioi (0 : ℝ), u ^ (m + 1) * Real.exp (-u) * Real.log u) -
            ((m + 1 : ℕ) : ℝ) * (∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) * Real.log u) -
            ∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) := by
      have h12 :
          ∫ u in Ioi (0 : ℝ),
            (u ^ (m + 1) * Real.exp (-u) * Real.log u -
              ((m + 1 : ℕ) : ℝ) * (u ^ m * Real.exp (-u) * Real.log u)) =
          (∫ u in Ioi (0 : ℝ), u ^ (m + 1) * Real.exp (-u) * Real.log u) -
            ((m + 1 : ℕ) : ℝ) * (∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) * Real.log u) := by
        rw [integral_sub hint1 (hint2.const_mul ((m + 1 : ℕ) : ℝ)), integral_const_mul]
      calc
        ∫ u in Ioi (0 : ℝ), g u
          = (∫ u in Ioi (0 : ℝ),
              (u ^ (m + 1) * Real.exp (-u) * Real.log u -
                ((m + 1 : ℕ) : ℝ) * (u ^ m * Real.exp (-u) * Real.log u))) -
              ∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) :=
            integral_sub (hint1.sub (hint2.const_mul ((m + 1 : ℕ) : ℝ))) hint3
        _ = (∫ u in Ioi (0 : ℝ), u ^ (m + 1) * Real.exp (-u) * Real.log u) -
              ((m + 1 : ℕ) : ℝ) * (∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) * Real.log u) -
              ∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) := by rw [h12]
    have hpow_int : ∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u) = Gamma ((m : ℝ) + 1) := by
      have h3 := integral_Ioi_zero_rpow_mul_exp_neg_mul
        (s := (m : ℝ) + 1) (c := 1) (by positivity) zero_lt_one
      rw [one_rpow, one_mul] at h3
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h3
      rw [add_sub_cancel_right, rpow_natCast u m, one_mul]
    rw [hg_expand, ih, hpow_int] at hg_zero
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hdig : digamma (((m : ℝ) + 1) + 1) = digamma ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
      digamma_apply_add_one fun k ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ, Gamma_add_one hne, hdig]
    have hlin :
        ∫ u in Ioi (0 : ℝ), u ^ (m + 1) * Real.exp (-u) * Real.log u =
          ((m : ℝ) + 1) * (Gamma ((m : ℝ) + 1) * digamma ((m : ℝ) + 1)) +
            Gamma ((m : ℝ) + 1) := by
      push_cast at hg_zero
      linarith
    rw [hlin]
    field_simp [hne]

/-- Logarithmic Laplace-Mellin integral (Gradshteyn–Ryzhik 4.352-1): for every `n : ℕ` and
`0 < c`,
`∫ x in Set.Ioi 0, x ^ n * exp (-(c * x)) * log x =`
`Real.Gamma (n + 1) / c ^ (n + 1) * (Real.digamma (n + 1) - log c)`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_log (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(c * x)) * Real.log x =
      Gamma ((n : ℝ) + 1) / c ^ (n + 1) * (digamma ((n : ℝ) + 1) - Real.log c) := by
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(c * x)) * Real.log x =
      ∫ x in Ioi (0 : ℝ), (1 / c ^ n) *
        ((c * x) ^ n * Real.exp (-(c * x)) * (Real.log (c * x) - Real.log c)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.log_mul hc.ne' hx.ne', add_sub_cancel_left, mul_pow]
    field_simp [hc.ne']
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ n * Real.exp (-u) * (Real.log u - Real.log c)) 0 hc,
    mul_zero, smul_eq_mul]
  have hint_log : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u) * Real.log u) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_log n zero_lt_one
  have hint_pow : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Ioi 0) := by
    have h3 := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := (n : ℝ) + 1) (c := 1) (a := 0) (by positivity) zero_lt_one le_rfl
    refine h3.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, rpow_natCast u n, one_mul]
  have hsplit :
      ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) * (Real.log u - Real.log c) =
        (∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) * Real.log u) -
          Real.log c * ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) := by
    have heq :
        ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) * (Real.log u - Real.log c) =
        ∫ u in Ioi (0 : ℝ),
          (u ^ n * Real.exp (-u) * Real.log u - Real.log c * (u ^ n * Real.exp (-u))) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [heq, integral_sub hint_log (hint_pow.const_mul _), integral_const_mul]
  have hpow_int : ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) = Gamma ((n : ℝ) + 1) := by
    have h3 := integral_Ioi_zero_rpow_mul_exp_neg_mul
      (s := (n : ℝ) + 1) (c := 1) (by positivity) zero_lt_one
    rw [one_rpow, one_mul] at h3
    refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h3
    rw [add_sub_cancel_right, rpow_natCast u n, one_mul]
  rw [hsplit, integral_Ioi_pow_mul_exp_neg_mul_log_one n, hpow_int, pow_succ]
  field_simp [hc.ne']

end Real

end
