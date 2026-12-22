module

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Power and Logarithmic Moments of Shifted Legendre Polynomials

Develops exact closed-form power and logarithmic moments on `[0, 1]` for the shifted Legendre
polynomials $P_n(2x - 1)$:

1. **Shifted Legendre binomial expansion**: expresses $(P_n)(2X - 1) \in \mathbb{Q}[X]$ and its
   $\mathbb{Q}$-algebra evaluations in the $(X - 1)^{n-k} X^k$ basis via the Jacobi bridge.
2. **Shifted Legendre power moment integral**: for every $p > -1$ and $n \in \mathbb{N}$,
   $$\int_0^1 x^p P_n(2x - 1)\,dx
     = \frac{\Gamma(p + 1)^2}{\Gamma(p - n + 1)\,\Gamma(p + n + 2)},$$
   proved via the alternating Pochhammer summation identity, with specialization at $p = -1/2$ to
   $2(-1)^n / (2n + 1)$.
3. **Log-weighted Beta derivative and integral**: differentiates Euler's Beta integral with respect
   to its first positive parameter to evaluate $\int_0^1 (\log x) x^{a-1} (1 - x)^{b-1}\,dx$ as
   $B(a, b)(\psi(a) - \psi(a + b))$.
4. **Shifted Legendre log-inverse-square-root moment**: evaluates
   $$\int_0^1 \frac{\log x}{\sqrt{x}}\,P_n(2x - 1)\,dx
     = \frac{4(-1)^n H_n}{2n + 1} - \frac{8(-1)^n H_{2n}}{2n + 1}
       - \frac{4(-1)^n}{(2n + 1)^2},$$
   together with concrete evaluations at $n = 0$ ($-4$) and $n = 1$ ($28/9$).

## Main declarations

* `Polynomial.legendre_comp_two_mul_X_sub_one`, `Polynomial.aeval_legendre_two_mul_sub_one`:
  shifted Legendre binomial expansion in `ℚ[X]` and in any commutative `ℚ`-algebra.
* `Real.intervalIntegrable_rpow_mul_legendre_two_mul_sub_one`,
  `Real.integral_rpow_mul_legendre_two_mul_sub_one`,
  `Real.integral_inv_sqrt_mul_legendre_two_mul_sub_one`: shifted Legendre power moments for
  `-1 < p` and at `p = -1 / 2`.
* `Real.intervalIntegrable_log_mul_rpow_mul_one_sub_rpow`, `Real.hasDerivAt_beta_left`,
  `Real.hasDerivAt_integral_rpow_mul_one_sub_rpow`,
  `Real.integral_log_mul_rpow_mul_one_sub_rpow`: parametric derivative of Euler's Beta function
  and log-weighted Beta integral for `0 < a` and `0 < b`.
* `Real.intervalIntegrable_log_div_sqrt_mul_legendre_two_mul_sub_one`,
  `Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one`: shifted Legendre
  log-inverse-square-root moment in terms of harmonic numbers `harmonic n` and `harmonic (2 * n)`.
* `Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one_zero`,
  `Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one_one`,
  `Real.integral_inv_sqrt_mul_legendre_two_mul_sub_one_one`,
  `Real.integral_log_mul_rpow_mul_one_sub_rpow_one_one`: low-degree special values.

## References

* Arjun K. Rathie, John M. Campbell, *Generalizations and variants of Knuth's old sum*,
  arXiv:2205.05905 (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

/-! ### 1. Shifted Legendre Binomial Expansion -/

section ShiftedBinomial

/-- Binomial expansion of the shifted Legendre polynomial `(legendre n).comp (C 2 * X - 1)` in
`ℚ[X]`. -/
theorem legendre_comp_two_mul_X_sub_one (n : ℕ) :
    (legendre n).comp (C 2 * X - 1) =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ (n - k) * X ^ k := by
  have hjac := legendre_map_eq_jacobiPoly ℚ n
  rw [Algebra.algebraMap_self, Polynomial.map_id] at hjac
  rw [hjac, jacobiPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hhalf : (C (2 : ℚ)⁻¹ * C 2 : ℚ[X]) = 1 := by rw [← map_mul]; norm_num
  have h1 : (C (2 : ℚ)⁻¹ * (X - 1)).comp (C 2 * X - 1) = X - 1 := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    rw [show (C 2 * X - 1 - 1 : ℚ[X]) = C 2 * (X - 1) by rw [C_ofNat]; ring, ← mul_assoc,
      hhalf, one_mul]
  have h2 : (C (2 : ℚ)⁻¹ * (X + 1)).comp (C 2 * X - 1) = X := by
    simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]
    rw [show (C 2 * X - 1 + 1 : ℚ[X]) = C 2 * X by ring, ← mul_assoc, hhalf, one_mul]
  simp only [mul_comp, C_comp, pow_comp, h1, h2]
  rw [zero_add, Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hkn, ← sq]

/-- Binomial expansion of the shifted Legendre evaluation `aeval (2 * x - 1) (legendre n)` in any
commutative `ℚ`-algebra `R`. -/
theorem aeval_legendre_two_mul_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval (2 * x - 1) (legendre n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 2 * (x - 1) ^ (n - k) * x ^ k := by
  have h := congrArg (aeval x) (legendre_comp_two_mul_X_sub_one n)
  simpa only [aeval_comp, map_sub, map_mul, aeval_C, map_ofNat, aeval_X, map_one, map_sum,
    map_pow, map_natCast] using h

end ShiftedBinomial

end Polynomial

namespace Real

/-! ### 2. Shifted Legendre Power Moments on `[0, 1]` -/

section PowerMoments

private lemma aeval_legendre_two_mul_sub_one_real (n : ℕ) (x : ℝ) :
    Polynomial.aeval (2 * x - 1) (legendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2 * x ^ k * (1 - x) ^ (n - k) := by
  rw [Polynomial.aeval_legendre_two_mul_sub_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show x - 1 = -(1 - x) by ring, neg_pow]
  ring

private lemma continuous_aeval_legendre_two_mul_sub_one (n : ℕ) :
    Continuous (fun x : ℝ ↦ Polynomial.aeval (2 * x - 1) (legendre n)) := by
  simp_rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact ((legendre n).map (algebraMap ℚ ℝ)).continuous.comp
    ((continuous_const.mul continuous_id).sub continuous_const)

/-- Interval integrability on `[0, 1]` of `x ^ p * P_n(2 * x - 1)` for `-1 < p`. -/
theorem intervalIntegrable_rpow_mul_legendre_two_mul_sub_one {p : ℝ} (hp : -1 < p) (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ p * Polynomial.aeval (2 * x - 1) (legendre n))
      volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
    (continuous_aeval_legendre_two_mul_sub_one n).continuousOn

private lemma factorial_mul_ascPochhammer_add_one {k n : ℕ} (hkn : k ≤ n) :
    (k ! : ℝ) * (ascPochhammer ℝ (n - k)).eval ((1 : ℝ) + k) = (n ! : ℝ) := by
  have hreg : ∀ m : ℕ, (1 : ℝ) + k ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  rw [← Gamma_add_nat_div_Gamma_eq (1 + k) hreg (n := n - k),
    show (1 : ℝ) + k + ((n - k : ℕ) : ℝ) = (n : ℝ) + 1 by rw [Nat.cast_sub hkn]; ring,
    show (1 : ℝ) + k = (k : ℝ) + 1 by ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk]

private lemma neg_one_pow_mul_ascPochhammer_neg (p : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-p) =
      (ascPochhammer ℝ n).eval (p - n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    have hsucc : (ascPochhammer ℝ (n + 1)).eval (p - ((n + 1 : ℕ) : ℝ) + 1) =
        (p - n) * (ascPochhammer ℝ n).eval (p - n + 1) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hl,
        ascPochhammer_eval_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
      push_cast
      ring_nf
    rw [ascPochhammer_succ_eval, pow_succ, hsucc, ← ih]
    ring

private lemma integral_rpow_mul_legendre_two_mul_sub_one_eq_ascPochhammer
    {p : ℝ} (hp : -1 < p) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ p * Polynomial.aeval (2 * x - 1) (legendre n) =
      (Gamma (p + 1) / Gamma (p + n + 2)) *
        (ascPochhammer ℝ n).eval (p - n + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hp1_reg : ∀ m : ℕ, p + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓp1 : Gamma (p + 1) ≠ 0 := (Gamma_pos_of_pos hp1).ne'
  have hΓpn2 : Gamma (p + n + 2) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have h_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      x ^ p * Polynomial.aeval (2 * x - 1) (legendre n) =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [aeval_legendre_two_mul_sub_one_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_sub_cancel_right, add_sub_cancel_right, rpow_add hx.1, rpow_natCast, rpow_natCast]
    ring
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun x : ℝ ↦
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)))
        volume 0 1 := fun k _ ↦
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])).const_mul _
  rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_finsetSum hterm_int]
  have hterm_eq : ∀ k ∈ Finset.range (n + 1),
      ∫ x in (0 : ℝ)..1,
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) =
        ((-1 : ℝ) ^ n * Gamma (p + 1) / Gamma (p + n + 2)) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ k).eval (p + 1) *
            (ascPochhammer ℝ (n - k)).eval ((1 : ℝ) + k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)]),
      ProbabilityTheory.beta,
      show p + k + 1 + (((n - k : ℕ) : ℝ) + 1) = p + n + 2 by rw [Nat.cast_sub hkn]; ring,
      show p + k + 1 = (p + 1) + k by ring]
    have hΓk : Gamma ((p + 1) + k) =
        (ascPochhammer ℝ k).eval (p + 1) * Gamma (p + 1) :=
      (div_eq_iff hΓp1).mp (Gamma_add_nat_div_Gamma_eq (p + 1) hp1_reg (n := k))
    have hΓnk : Gamma (((n - k : ℕ) : ℝ) + 1) = ((n - k)! : ℝ) := Gamma_nat_eq_factorial (n - k)
    have hch : (n.choose k : ℝ) * ((n - k)! : ℝ) =
        (ascPochhammer ℝ (n - k)).eval ((1 : ℝ) + k) := by
      have hnat : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      push_cast at hnat
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [← factorial_mul_ascPochhammer_add_one hkn] at hnat
      apply mul_left_cancel₀ hk_ne
      linear_combination hnat
    have hpow : (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [hΓk, hΓnk, hpow]
    calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (n.choose k : ℝ) ^ 2 *
          (((ascPochhammer ℝ k).eval (p + 1) * Gamma (p + 1)) * ((n - k)! : ℝ) /
            Gamma (p + n + 2))
        = ((-1 : ℝ) ^ n * Gamma (p + 1) / Gamma (p + n + 2)) *
            ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ k).eval (p + 1) *
              ((n.choose k : ℝ) * ((n - k)! : ℝ))) := by ring
      _ = _ := by rw [hch]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
    TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer n (p + 1) 1,
    show (1 : ℝ) - (p + 1) = -p by ring]
  calc ((-1 : ℝ) ^ n * Gamma (p + 1) / Gamma (p + n + 2)) *
        (ascPochhammer ℝ n).eval (-p)
      = (Gamma (p + 1) / Gamma (p + n + 2)) *
          ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-p)) := by ring
    _ = (Gamma (p + 1) / Gamma (p + n + 2)) *
          (ascPochhammer ℝ n).eval (p - n + 1) := by
        rw [neg_one_pow_mul_ascPochhammer_neg]

/-- **Shifted Legendre power moment integral**: for every `p > -1` and `n : ℕ`,
`∫ x in 0..1, x ^ p * P_n(2 * x - 1) = Γ(p + 1)² / (Γ(p - n + 1) * Γ(p + n + 2))`. -/
theorem integral_rpow_mul_legendre_two_mul_sub_one {p : ℝ} (hp : -1 < p) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ p * Polynomial.aeval (2 * x - 1) (legendre n) =
      (Gamma (p + 1)) ^ 2 / (Gamma (p - n + 1) * Gamma (p + n + 2)) := by
  rw [integral_rpow_mul_legendre_two_mul_sub_one_eq_ascPochhammer hp n]
  by_cases hreg : ∀ m : ℕ, p - n + 1 ≠ -(m : ℝ)
  · have hΓpn1 : Gamma (p - n + 1) ≠ 0 := Gamma_ne_zero hreg
    have hpoch := Gamma_add_nat_div_Gamma_eq (p - n + 1) hreg (n := n)
    rw [show p - (n : ℝ) + 1 + n = p + 1 by ring] at hpoch
    rw [← hpoch]
    ring
  · push Not at hreg
    obtain ⟨m, hm⟩ := hreg
    have hmn : m < n := by
      have hpos : (0 : ℝ) < (n : ℝ) - m := by linarith
      exact_mod_cast (by linarith : (m : ℝ) < n)
    have hpoch0 : (ascPochhammer ℝ n).eval (p - n + 1) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨m, hmn, by linear_combination hm⟩
    rw [hpoch0, mul_zero, hm, Gamma_neg_nat_eq_zero, zero_mul, div_zero]

/-- Specialization of the shifted Legendre power moment at `p = -1 / 2`:
`∫ x in 0..1, x ^ (-1 / 2) * P_n(2 * x - 1) = 2 * (-1) ^ n / (2 * n + 1)`. -/
theorem integral_inv_sqrt_mul_legendre_two_mul_sub_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (-1 / 2 : ℝ) * Polynomial.aeval (2 * x - 1) (legendre n) =
      2 * (-1 : ℝ) ^ n / (2 * n + 1) := by
  rw [integral_rpow_mul_legendre_two_mul_sub_one (p := -1 / 2) (by norm_num) n]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have h2 : (-1 / 2 : ℝ) - n + 1 = 1 - (n + 1 / 2) := by ring
  have h3 : (-1 / 2 : ℝ) + n + 2 = (n + 1 / 2) + 1 := by ring
  rw [h1, h2, h3, Gamma_one_half_eq, sq_sqrt pi_pos.le,
    Gamma_add_one (by positivity : (n : ℝ) + 1 / 2 ≠ 0)]
  have hsin : sin (π * (n + 1 / 2)) = (-1 : ℝ) ^ n := by
    rw [mul_add, mul_one_div, sin_add_pi_div_two, mul_comm π, cos_nat_mul_pi]
  have href := Gamma_mul_Gamma_one_sub ((n : ℝ) + 1 / 2)
  rw [hsin] at href
  have hΓ_ne : Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hΓ1_ne : Gamma (1 - ((n : ℝ) + 1 / 2)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at href
    exact div_ne_zero pi_ne_zero (pow_ne_zero n (by norm_num)) href.symm
  have href' : Gamma (1 - ((n : ℝ) + 1 / 2)) * Gamma ((n : ℝ) + 1 / 2) = π / (-1 : ℝ) ^ n := by
    linarith [mul_comm (Gamma ((n : ℝ) + 1 / 2)) (Gamma (1 - ((n : ℝ) + 1 / 2)))]
  rw [show Gamma (1 - ((n : ℝ) + 1 / 2)) * (((n : ℝ) + 1 / 2) * Gamma ((n : ℝ) + 1 / 2)) =
      ((n : ℝ) + 1 / 2) * (Gamma (1 - ((n : ℝ) + 1 / 2)) * Gamma ((n : ℝ) + 1 / 2)) by ring,
    href']
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [pi_ne_zero, h2n, hpow]

end PowerMoments

/-! ### 3. Log-Weighted Beta Derivative and Integral -/

section BetaLog

/-- Interval integrability on `[0, 1]` of `log x * x ^ (a - 1) * (1 - x) ^ (b - 1)` for
`0 < a` and `0 < b`. -/
theorem intervalIntegrable_log_mul_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ log x * x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 / a) * (x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)))
      (Set.Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (half_pos ha) hb)).const_mul (2 / a)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hlog_neg : log x ≤ 0 := log_nonpos hx0.le hx1.le
  have hlog_bd : -log x ≤ (2 / a) * x ^ (-(a / 2)) := by
    have hlow := neg_rpow_div_le_log hx0.le (half_pos ha)
    rw [neg_div] at hlow
    have hmul : x ^ (-(a / 2)) / (a / 2) = (2 / a) * x ^ (-(a / 2)) := by ring
    linarith
  have hpow_nn : 0 ≤ x ^ (a - 1) := rpow_nonneg hx0.le _
  have h1x_nn : 0 ≤ (1 - x) ^ (b - 1) := rpow_nonneg (sub_nonneg.mpr hx1.le) _
  rw [norm_mul, norm_mul, norm_eq_abs, norm_of_nonneg hpow_nn, norm_of_nonneg h1x_nn,
    abs_of_nonpos hlog_neg]
  calc (-log x) * x ^ (a - 1) * (1 - x) ^ (b - 1)
      ≤ ((2 / a) * x ^ (-(a / 2))) * x ^ (a - 1) * (1 - x) ^ (b - 1) := by gcongr
    _ = (2 / a) * (x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)) := by
        rw [mul_assoc, mul_assoc]
        congr 1
        rw [← mul_assoc, ← rpow_add hx0, show -(a / 2) + (a - 1) = a / 2 - 1 by ring]

private lemma hasDerivAt_gamma_of_ne_neg_nat {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    HasDerivAt Gamma (Gamma x * digamma x) x := by
  have hd := (differentiableAt_Gamma hx).hasDerivAt
  have hdig : digamma x = deriv Gamma x / Gamma x := by rw [digamma_def, logDeriv_apply]
  have hne : Gamma x ≠ 0 := Gamma_ne_zero hx
  rwa [show deriv Gamma x = Gamma x * digamma x by rw [hdig]; field_simp [hne]] at hd

/-- Derivative of `p ↦ ProbabilityTheory.beta p b` with respect to its first parameter `p` at
`a > 0` (`0 < b`). -/
theorem hasDerivAt_beta_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun p : ℝ ↦ ProbabilityTheory.beta p b)
      (ProbabilityTheory.beta a b * (digamma a - digamma (a + b))) a := by
  have ha_reg : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hab_reg : ∀ m : ℕ, a + b ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnum := (hasDerivAt_gamma_of_ne_neg_nat ha_reg).mul_const (Gamma b)
  have hden := (hasDerivAt_gamma_of_ne_neg_nat hab_reg).comp a ((hasDerivAt_id' a).add_const b)
  have hΓab : Gamma (a + b) ≠ 0 := (Gamma_pos_of_pos (add_pos ha hb)).ne'
  refine (hnum.div hden hΓab).congr_deriv ?_
  rw [ProbabilityTheory.beta]
  dsimp only [Function.comp_apply]
  field_simp [hΓab]

/-- Differentiation under the integral sign with respect to the left Beta exponent `p`:
`p ↦ ∫ x in 0..1, x ^ (p - 1) * (1 - x) ^ (b - 1)` has derivative
`∫ x in 0..1, log x * x ^ (a - 1) * (1 - x) ^ (b - 1)` at `a > 0` (`0 < b`). -/
theorem hasDerivAt_integral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun p : ℝ ↦ ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (b - 1))
      (∫ x in (0 : ℝ)..1, log x * x ^ (a - 1) * (1 - x) ^ (b - 1)) a := by
  let F : ℝ → ℝ → ℝ := fun p x ↦ x ^ (p - 1) * (1 - x) ^ (b - 1)
  let F' : ℝ → ℝ → ℝ := fun p x ↦ log x * x ^ (p - 1) * (1 - x) ^ (b - 1)
  let bound : ℝ → ℝ := fun x ↦ |log x| * x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)
  have hF_meas : ∀ᶠ p in nhds a, AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc 0 1)) :=
    Filter.Eventually.of_forall fun p ↦ (by fun_prop : Measurable (F p)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F a) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hF'_meas : AEStronglyMeasurable (F' a) (volume.restrict (Set.uIoc 0 1)) :=
    (by fun_prop : Measurable (F' a)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ p ∈ Set.Ioi (a / 2), ‖F' p x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx p hp ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hpow : x ^ (p - 1) ≤ x ^ (a / 2 - 1) :=
      rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith [Set.mem_Ioi.mp hp])
    have hp_nn : 0 ≤ x ^ (p - 1) := rpow_nonneg hx.1.le _
    have h1x_nn : 0 ≤ (1 - x) ^ (b - 1) := rpow_nonneg (sub_nonneg.mpr hx.2) _
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_eq_abs, norm_of_nonneg hp_nn, norm_of_nonneg h1x_nn]
    gcongr
  have hbound_int : IntervalIntegrable bound volume 0 1 := by
    have hnorm := (intervalIntegrable_log_mul_rpow_mul_one_sub_rpow (half_pos ha) hb).norm
    refine hnorm.congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx_nn : 0 ≤ x ^ (a / 2 - 1) := rpow_nonneg hx.1.le _
    have h1x_nn : 0 ≤ (1 - x) ^ (b - 1) := rpow_nonneg (sub_nonneg.mpr hx.2) _
    dsimp only [bound]
    rw [norm_mul, norm_mul, norm_eq_abs, norm_of_nonneg hx_nn, norm_of_nonneg h1x_nn]
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ p ∈ Set.Ioi (a / 2), HasDerivAt (fun q : ℝ ↦ F q x) (F' p x) p := by
    refine Filter.Eventually.of_forall fun x hx p _ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hd := (HasDerivAt.const_rpow hx.1 ((hasDerivAt_id' p).sub_const 1)).mul_const
      ((1 - x) ^ (b - 1))
    exact hd.congr_deriv (by dsimp only [F']; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self ha)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- **Log-weighted Euler Beta integral**: for `0 < a` and `0 < b`,
`∫ x in 0..1, log x * x ^ (a - 1) * (1 - x) ^ (b - 1) = B(a, b) * (ψ(a) - ψ(a + b))`. -/
theorem integral_log_mul_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, log x * x ^ (a - 1) * (1 - x) ^ (b - 1) =
      ProbabilityTheory.beta a b * (digamma a - digamma (a + b)) := by
  have hev : (fun p : ℝ ↦ ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (b - 1)) =ᶠ[nhds a]
      fun p : ℝ ↦ ProbabilityTheory.beta p b := by
    filter_upwards [Ioi_mem_nhds ha] with p hp
    exact TauCeti.integral_rpow_mul_one_sub_rpow hp hb
  exact (hasDerivAt_integral_rpow_mul_one_sub_rpow ha hb).unique
    ((hasDerivAt_beta_left ha hb).congr_of_eventuallyEq hev)

end BetaLog

/-! ### 4. Shifted Legendre Log-Inverse-Square-Root Moment -/

section LogInvSqrtMoment

/-- Interval integrability on `[0, 1]` of `(log x / √x) * P_n(2 * x - 1)`. -/
theorem intervalIntegrable_log_div_sqrt_mul_legendre_two_mul_sub_one (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre n))
      volume 0 1 := by
  have hbase : IntervalIntegrable
      (fun x : ℝ ↦ log x * x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) volume 0 1 :=
    intervalIntegrable_log_mul_rpow_mul_one_sub_rpow (by norm_num) one_pos
  have hmul := hbase.mul_continuousOn (continuous_aeval_legendre_two_mul_sub_one n).continuousOn
  refine hmul.congr fun x hx ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hpow : x ^ ((1 / 2 : ℝ) - 1) = (sqrt x)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg hx.1.le]
    congr 1
    norm_num
  rw [sub_self, rpow_zero, mul_one, hpow, div_eq_mul_inv]

private lemma sum_inv_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1)⁻¹ =
      (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
    push_cast
    have hcancel : ((2 * (n : ℝ) + 1 + 1)⁻¹ : ℝ) - ((n : ℝ) + 1)⁻¹ / 2 = 0 := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    linear_combination -hcancel

private lemma digamma_one_half_sub_nat (n : ℕ) :
    digamma (1 / 2 - (n : ℝ)) = digamma ((n : ℝ) + 1 / 2) := by
  have hreg : ∀ k : ℤ, ((n : ℂ) + 1 / 2) ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.intCast_re] at hre
    norm_num at hre
    have h2 : (2 : ℤ) * n + 1 = 2 * k := by
      exact_mod_cast (by linarith : (2 : ℝ) * n + 1 = 2 * k)
    omega
  have href := Complex.digamma_one_sub hreg
  have hcot : Complex.cot (Real.pi * ((n : ℂ) + 1 / 2)) = 0 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (Real.pi : ℂ) * ((n : ℂ) + 1 / 2) = (n : ℂ) * Real.pi + Real.pi / 2 by ring,
      Complex.cos_add_pi_div_two]
    have hsin : Complex.sin ((n : ℂ) * Real.pi) = 0 := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_mul] using Complex.sin_nat_mul_pi n
    simp [hsin]
  rw [hcot, mul_zero, add_zero, show (1 : ℂ) - ((n : ℂ) + 1 / 2) = 1 / 2 - (n : ℂ) by ring] at href
  have href_re := congrArg Complex.re href
  rw [show (1 / 2 - (n : ℂ)) = ((1 / 2 - (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show ((n : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.digamma_ofReal, Complex.digamma_ofReal, Complex.ofReal_re, Complex.ofReal_re]
    at href_re
  exact href_re

private lemma digamma_nat_add_one_half (n : ℕ) :
    digamma ((n : ℝ) + 1 / 2) =
      digamma (1 / 2) + 2 * (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  have hreg : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrec := digamma_apply_add_nat hreg n
  have hsum : ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) + k)⁻¹ =
      2 * (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
    have hterm : ∀ k ∈ Finset.range n, ((1 / 2 : ℝ) + k)⁻¹ = 2 * (2 * (k : ℝ) + 1)⁻¹ := by
      intro k _
      have hk1 : (2 : ℝ) * k + 1 ≠ 0 := by positivity
      field_simp [hk1]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_inv_two_mul_add_one]
    ring
  rw [add_comm (1 / 2 : ℝ) (n : ℝ), hsum] at hrec
  linarith

private lemma hasDerivAt_integral_rpow_mul_legendre_neg_one_half (n : ℕ) :
    HasDerivAt
      (fun p : ℝ ↦ ∫ x in (0 : ℝ)..1, x ^ p * Polynomial.aeval (2 * x - 1) (legendre n))
      (∫ x in (0 : ℝ)..1, (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre n))
      (-1 / 2) := by
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2
  have hev : (fun p : ℝ ↦
      ∫ x in (0 : ℝ)..1, x ^ p * Polynomial.aeval (2 * x - 1) (legendre n)) =ᶠ[
        nhds (-1 / 2 : ℝ)]
      fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        c k * ∫ x in (0 : ℝ)..1, x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)] with p hp
    have h_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
        x ^ p * Polynomial.aeval (2 * x - 1) (legendre n) =
          ∑ k ∈ Finset.range (n + 1),
            c k * (x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) := by
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [aeval_legendre_two_mul_sub_one_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_sub_cancel_right, add_sub_cancel_right, rpow_add hx.1, rpow_natCast, rpow_natCast]
      dsimp only [c]
      ring
    have hterm_int : ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable
          (fun x : ℝ ↦ c k * (x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)))
          volume 0 1 := fun k _ ↦
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
        (by linarith [Set.mem_Ioi.mp hp, Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])).const_mul _
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_finsetSum hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hsum_deriv : HasDerivAt
      (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        c k * ∫ x in (0 : ℝ)..1, x ^ (p + k + 1 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1))
      (∑ k ∈ Finset.range (n + 1),
        c k * ∫ x in (0 : ℝ)..1,
          log x * x ^ (((-1 / 2 : ℝ) + k + 1) - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1))
      (-1 / 2) := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hak : 0 < (-1 / 2 : ℝ) + ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbk : 0 < ((n - k : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n - k)]
    have hterm := (hasDerivAt_integral_rpow_mul_one_sub_rpow hak hbk).comp (-1 / 2 : ℝ)
      ((hasDerivAt_id' (-1 / 2 : ℝ)).add_const ((k : ℝ) + 1))
    refine (hterm.const_mul (c k)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
      |>.congr_deriv ?_
    · dsimp only [Function.comp_apply]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show p + k + 1 - 1 = p + ((k : ℝ) + 1) - 1 by ring]
    · simp only [mul_one]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show (-1 / 2 : ℝ) + ((k : ℝ) + 1) - 1 = -1 / 2 + k + 1 - 1 by ring]
  have hsum_int :
      ∑ k ∈ Finset.range (n + 1),
        c k * ∫ x in (0 : ℝ)..1,
          log x * x ^ (((-1 / 2 : ℝ) + k + 1) - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1) =
      ∫ x in (0 : ℝ)..1,
        (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre n) := by
    have hterm_log_int : ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable
          (fun x : ℝ ↦ c k * (log x * x ^ (((-1 / 2 : ℝ) + k + 1) - 1) *
            (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)))
          volume 0 1 := fun k _ ↦
      (intervalIntegrable_log_mul_rpow_mul_one_sub_rpow
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])).const_mul _
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hterm_log_int]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [aeval_legendre_two_mul_sub_one_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsqrt : x ^ (((-1 / 2 : ℝ) + k + 1) - 1) = (sqrt x)⁻¹ * x ^ k := by
      rw [show (-1 / 2 : ℝ) + k + 1 - 1 = -(1 / 2 : ℝ) + k by ring, rpow_add hx.1,
        rpow_neg hx.1.le, ← sqrt_eq_rpow, rpow_natCast]
    rw [hsqrt, add_sub_cancel_right, rpow_natCast, div_eq_mul_inv]
    dsimp only [c]
    ring
  rw [hsum_int] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq hev

/-- **Shifted Legendre log-inverse-square-root moment**:
`∫ x in 0..1, (log x / √x) * P_n(2 * x - 1) =
  4 * (-1) ^ n * H_n / (2 * n + 1) - 8 * (-1) ^ n * H_{2n} / (2 * n + 1) -
    4 * (-1) ^ n / (2 * n + 1)²`. -/
theorem integral_log_div_sqrt_mul_legendre_two_mul_sub_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre n) =
      4 * (-1 : ℝ) ^ n * (harmonic n : ℝ) / (2 * n + 1) -
        8 * (-1 : ℝ) ^ n * (harmonic (2 * n) : ℝ) / (2 * n + 1) -
        4 * (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ 2 := by
  have hev : (fun p : ℝ ↦
      ∫ x in (0 : ℝ)..1, x ^ p * Polynomial.aeval (2 * x - 1) (legendre n)) =ᶠ[
        nhds (-1 / 2 : ℝ)]
      fun p : ℝ ↦ (Gamma (p + 1)) ^ 2 / (Gamma (p - n + 1) * Gamma (p + n + 2)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)] with p hp
    exact integral_rpow_mul_legendre_two_mul_sub_one hp n
  have h1_reg : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2_reg : ∀ m : ℕ, (1 / 2 : ℝ) - n ≠ -(m : ℝ) := fun m h ↦ by
    have h2 : (2 : ℤ) * m - 2 * n = -1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * m - 2 * n = -1)
    omega
  have h3_reg : ∀ m : ℕ, (n : ℝ) + 3 / 2 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hu : HasDerivAt (fun p : ℝ ↦ (Gamma (p + 1)) ^ 2)
      (2 * Gamma (1 / 2) * (Gamma (1 / 2) * digamma (1 / 2))) (-1 / 2) := by
    have hg := hasDerivAt_gamma_of_ne_neg_nat h1_reg
    rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num] at hg
    have h := hg.comp (-1 / 2 : ℝ) ((hasDerivAt_id' (-1 / 2 : ℝ)).add_const 1)
    simpa [Function.comp_def, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h.fun_pow 2
  have hv1 : HasDerivAt (fun p : ℝ ↦ Gamma (p - n + 1))
      (Gamma (1 / 2 - n) * digamma (1 / 2 - n)) (-1 / 2) := by
    have hg := hasDerivAt_gamma_of_ne_neg_nat h2_reg
    rw [show (1 / 2 : ℝ) - n = (-1 / 2 : ℝ) - n + 1 by ring] at hg
    have h := hg.comp (-1 / 2 : ℝ) (((hasDerivAt_id' (-1 / 2 : ℝ)).sub_const (n : ℝ)).add_const 1)
    simpa [Function.comp_def, show (-1 / 2 : ℝ) - n + 1 = 1 / 2 - n by ring] using h
  have hv2 : HasDerivAt (fun p : ℝ ↦ Gamma (p + n + 2))
      (Gamma (n + 3 / 2) * digamma (n + 3 / 2)) (-1 / 2) := by
    have hg := hasDerivAt_gamma_of_ne_neg_nat h3_reg
    rw [show (n : ℝ) + 3 / 2 = (-1 / 2 : ℝ) + n + 2 by ring] at hg
    have h := hg.comp (-1 / 2 : ℝ) (((hasDerivAt_id' (-1 / 2 : ℝ)).add_const (n : ℝ)).add_const 2)
    simpa [Function.comp_def, show (-1 / 2 : ℝ) + n + 2 = n + 3 / 2 by ring] using h
  have hG1 : Gamma (1 / 2 - n) ≠ 0 := Gamma_ne_zero h2_reg
  have hG2 : Gamma (n + 3 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGden : Gamma (1 / 2 - n) * Gamma (n + 3 / 2) ≠ 0 := mul_ne_zero hG1 hG2
  have hdiv : HasDerivAt
      (fun p : ℝ ↦ (Gamma (p + 1)) ^ 2 / (Gamma (p - n + 1) * Gamma (p + n + 2)))
      (((Gamma (1 / 2)) ^ 2 / (Gamma (1 / 2 - n) * Gamma (n + 3 / 2))) *
        (2 * digamma (1 / 2) - digamma (1 / 2 - n) - digamma (n + 3 / 2)))
      (-1 / 2) := by
    refine (hu.div (hv1.mul hv2) (by
      simpa [show (-1 / 2 : ℝ) - n + 1 = 1 / 2 - n by ring,
        show (-1 / 2 : ℝ) + n + 2 = n + 3 / 2 by ring] using hGden)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (-1 / 2 : ℝ) - n + 1 = 1 / 2 - n by ring,
      show (-1 / 2 : ℝ) + n + 2 = n + 3 / 2 by ring]
    field_simp [hG1, hG2]
    ring
  have hval := (hasDerivAt_integral_rpow_mul_legendre_neg_one_half n).unique
    (hdiv.congr_of_eventuallyEq hev)
  have hval_eval : (Gamma (1 / 2)) ^ 2 / (Gamma (1 / 2 - n) * Gamma (n + 3 / 2)) =
      2 * (-1 : ℝ) ^ n / (2 * n + 1) := by
    have hpow := integral_rpow_mul_legendre_two_mul_sub_one (p := -1 / 2) (by norm_num) n
    rw [integral_inv_sqrt_mul_legendre_two_mul_sub_one] at hpow
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (-1 / 2 : ℝ) - n + 1 = 1 / 2 - n by ring,
      show (-1 / 2 : ℝ) + n + 2 = n + 3 / 2 by ring] using hpow.symm
  have hdig3 : digamma ((n : ℝ) + 3 / 2) = digamma ((n : ℝ) + 1 / 2) + 2 / (2 * n + 1) := by
    have hreg : ∀ m : ℕ, (n : ℝ) + 1 / 2 ≠ -(m : ℝ) := fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hrec := digamma_apply_add_one hreg
    rw [show (n : ℝ) + 1 / 2 + 1 = n + 3 / 2 by ring] at hrec
    rw [hrec]
    have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
    field_simp [h2n]
  have hdig_comb : 2 * digamma (1 / 2) - digamma (1 / 2 - n) - digamma (n + 3 / 2) =
      2 * (harmonic n : ℝ) - 4 * (harmonic (2 * n) : ℝ) - 2 / (2 * n + 1) := by
    rw [digamma_one_half_sub_nat, hdig3, digamma_nat_add_one_half]
    ring
  rw [hval, hval_eval, hdig_comb]
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp [h2n]
  ring

end LogInvSqrtMoment

/-! ### 5. Low-Degree Special Values -/

section SpecialValues

/-- Log-inverse-square-root Legendre moment at `n = 0`:
`∫ x in 0..1, (log x / √x) * P₀(2 * x - 1) = -4`. -/
theorem integral_log_div_sqrt_mul_legendre_two_mul_sub_one_zero :
    ∫ x in (0 : ℝ)..1, (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre 0) =
      -4 := by
  rw [integral_log_div_sqrt_mul_legendre_two_mul_sub_one 0]
  norm_num

/-- Log-inverse-square-root Legendre moment at `n = 1`:
`∫ x in 0..1, (log x / √x) * P₁(2 * x - 1) = 28 / 9`. -/
theorem integral_log_div_sqrt_mul_legendre_two_mul_sub_one_one :
    ∫ x in (0 : ℝ)..1, (log x / sqrt x) * Polynomial.aeval (2 * x - 1) (legendre 1) =
      28 / 9 := by
  rw [integral_log_div_sqrt_mul_legendre_two_mul_sub_one 1]
  norm_num [harmonic_succ]

/-- Inverse-square-root Legendre moment at `n = 1`:
`∫ x in 0..1, x ^ (-1 / 2) * P₁(2 * x - 1) = -2 / 3`. -/
theorem integral_inv_sqrt_mul_legendre_two_mul_sub_one_one :
    ∫ x in (0 : ℝ)..1, x ^ (-1 / 2 : ℝ) * Polynomial.aeval (2 * x - 1) (legendre 1) =
      -2 / 3 := by
  rw [integral_inv_sqrt_mul_legendre_two_mul_sub_one 1]
  norm_num

/-- Log-weighted Beta integral at `(a, b) = (1, 1)`:
`∫ x in 0..1, log x * x ^ (1 - 1) * (1 - x) ^ (1 - 1) = -1`. -/
theorem integral_log_mul_rpow_mul_one_sub_rpow_one_one :
    ∫ x in (0 : ℝ)..1, log x * x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1) = -1 := by
  rw [integral_log_mul_rpow_mul_one_sub_rpow one_pos one_pos, ProbabilityTheory.beta,
    show (1 : ℝ) + 1 = 2 by norm_num, Gamma_one, Gamma_two,
    show digamma 2 = digamma 1 + 1 / 1 by
      simpa [one_add_one_eq_two] using
        digamma_apply_add_one (x := (1 : ℝ)) fun m h ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]]
  ring

end SpecialValues

end Real

end
