module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complex
public import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Prime Zeta Higher-Power Tails and Exponential-Integral Continuation

This module develops the higher prime-power tail series of the prime zeta function
$P(s) = \sum_{p} p^{-s}$ on the half-plane $\mathrm{Re}(s) > \tfrac{1}{2}$ and proves the
unconditional exponential-integral limit for $P(s)$ in the classical convergence half-plane
$\mathrm{Re}(s) > 1$:

- **Higher-power prime zeta series**: defines
  $$T(s) \coloneqq \sum_{n=0}^{\infty} \frac{P((n + 2)s)}{n + 2}, \qquad
    T_{\mathrm{alt}}(s) \coloneqq \sum_{n=0}^{\infty} (-1)^n \frac{P((n + 2)s)}{n + 2},$$
  and proves unconditional absolute summability for all $s \in \mathbb{C}$ with
  $\mathrm{Re}(s) > \tfrac{1}{2}$.
- **Euler-product logarithm identities**: proves $\exp(P(s) + T(s)) = \zeta(s)$ and
  $\exp(-P(s) + T_{\mathrm{alt}}(s)) = \zeta(2s) / \zeta(s)$ unconditionally for
  $\mathrm{Re}(s) > 1$, as well as the parity cancellation identity
  $\exp(T(s) + T_{\mathrm{alt}}(s)) = \zeta(2s)$ across the entire half-plane
  $\mathrm{Re}(s) > \tfrac{1}{2}$.
- **Exponential-integral limit on $\mathrm{Re}(s) > 1$**: proves unconditionally that for
  $\mathrm{Re}(s) > 1$, the regularized partial sum
  $\sum_{p \le x} p^{-s} + E_1((s - 1)\log x)$ converges as $x \to \infty$ to $L = P(s)$
  satisfying $\exp(L + T(s)) = \zeta(s)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Complex.primeZetaHigherPowerSum`, `PaperLib.Complex.primeZetaHigherPowerSum_def`,
  `PaperLib.Complex.primeZetaAltHigherPowerSum`, `PaperLib.Complex.primeZetaAltHigherPowerSum_def`:
  higher prime-power series $T(s)$ and alternating series $T_{\mathrm{alt}}(s)$.

## Main results

- `PaperLib.Complex.summable_primeZetaHigherPowerSum`,
  `PaperLib.Complex.summable_primeZetaAltHigherPowerSum`,
  `PaperLib.Complex.primeZetaHigherPowerSum_of_re_le_zero`,
  `PaperLib.Complex.primeZetaAltHigherPowerSum_of_re_le_zero`,
  `PaperLib.Complex.primeZetaHigherPowerSum_zero`,
  `PaperLib.Complex.primeZetaAltHigherPowerSum_zero`: unconditional summability for
  $\mathrm{Re}(s) > \tfrac{1}{2}$ and vanishing outside the half-plane of convergence.
- `PaperLib.Complex.exp_primeZeta_add_higherPowerSum`,
  `PaperLib.Complex.exp_primeZetaHigherPowerSum_add_alt`,
  `PaperLib.Complex.exp_neg_primeZeta_add_altHigherPowerSum`: unconditional exponential-logarithm
  identities connecting $P(s)$, $T(s)$, $T_{\mathrm{alt}}(s)$, $\zeta(s)$, and $\zeta(2s)$.
- `PaperLib.Complex.exists_primeZeta_asymptotic_of_one_lt_re`: unconditional verification of the
  exponential-integral limit on $\mathrm{Re}(s) > 1$.

## References

- C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968), 187–202,
  doi:10.1007/bf01933420.
- S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511623707.
- T. M. Apostol, *Introduction to Analytic Number Theory*,
  Springer, 1976, doi:10.1007/978-1-4757-5579-4.
* Artur Kawalec, *Analytical continuation of Euler prime product for $\Re(s)>\tfrac{1}{2}$
  assuming (RH)*, arXiv:2603.28808 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Complex

section PrimeZetaHigherPower

open Filter
open scoped Topology

/-- The higher-power prime zeta tail series
$$T(s) = \sum_{n=0}^{\infty} \frac{P((n + 2)s)}{n + 2}
  = \sum_{m=2}^{\infty} \frac{P(m s)}{m},$$
convergent for $\mathrm{Re}(s) > \tfrac{1}{2}$. -/
noncomputable def primeZetaHigherPowerSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ)

/-- Definitional unfolding lemma for `PaperLib.Complex.primeZetaHigherPowerSum`. -/
theorem primeZetaHigherPowerSum_def (s : ℂ) :
    primeZetaHigherPowerSum s =
      ∑' n : ℕ, primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ) := by
  rfl

/-- The alternating higher-power prime zeta tail series
$$T_{\mathrm{alt}}(s) = \sum_{n=0}^{\infty} (-1)^n \frac{P((n + 2)s)}{n + 2}
  = \sum_{m=2}^{\infty} (-1)^m \frac{P(m s)}{m},$$
convergent for $\mathrm{Re}(s) > \tfrac{1}{2}$. -/
noncomputable def primeZetaAltHigherPowerSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ)

/-- Definitional unfolding lemma for `PaperLib.Complex.primeZetaAltHigherPowerSum`. -/
theorem primeZetaAltHigherPowerSum_def (s : ℂ) :
    primeZetaAltHigherPowerSum s =
      ∑' n : ℕ, (-1 : ℂ) ^ n * primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ) := by
  rfl

/-- For $\mathrm{Re}(s) \le 0$, every higher-power term vanishes so
`PaperLib.Complex.primeZetaHigherPowerSum s = 0`. -/
theorem primeZetaHigherPowerSum_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    primeZetaHigherPowerSum s = 0 := by
  rw [primeZetaHigherPowerSum_def]
  have hzero : ∀ n : ℕ, primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ) = 0 := fun n ↦ by
    have hre : (((n + 2 : ℕ) : ℂ) * s).re ≤ 1 := by
      have hmul : (((n + 2 : ℕ) : ℂ) * s).re = ((n + 2 : ℕ) : ℝ) * s.re := by simp
      rw [hmul]
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs).trans zero_le_one
    rw [primeZeta_of_re_le_one hre, zero_div]
  simp only [hzero, tsum_zero]

/-- At $s = 0$, `PaperLib.Complex.primeZetaHigherPowerSum 0 = 0`. -/
@[simp]
theorem primeZetaHigherPowerSum_zero : primeZetaHigherPowerSum 0 = 0 :=
  primeZetaHigherPowerSum_of_re_le_zero (by simp)

/-- For $\mathrm{Re}(s) \le 0$, every alternating higher-power term vanishes so
`PaperLib.Complex.primeZetaAltHigherPowerSum s = 0`. -/
theorem primeZetaAltHigherPowerSum_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    primeZetaAltHigherPowerSum s = 0 := by
  rw [primeZetaAltHigherPowerSum_def]
  have hzero :
      ∀ n : ℕ, (-1 : ℂ) ^ n * primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ) = 0 :=
    fun n ↦ by
      have hre : (((n + 2 : ℕ) : ℂ) * s).re ≤ 1 := by
        have hmul : (((n + 2 : ℕ) : ℂ) * s).re = ((n + 2 : ℕ) : ℝ) * s.re := by simp
        rw [hmul]
        exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs).trans zero_le_one
      rw [primeZeta_of_re_le_one hre, mul_zero, zero_div]
  simp only [hzero, tsum_zero]

/-- At $s = 0$, `PaperLib.Complex.primeZetaAltHigherPowerSum 0 = 0`. -/
@[simp]
theorem primeZetaAltHigherPowerSum_zero : primeZetaAltHigherPowerSum 0 = 0 :=
  primeZetaAltHigherPowerSum_of_re_le_zero (by simp)

/-! ### Unconditional Summability on $\mathrm{Re}(s) > 1/2$ -/

private lemma norm_primeZeta_shift_le {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    ‖primeZeta (((n + 2 : ℕ) : ℂ) * s)‖ ≤
      ((2 : ℝ) ^ (-s.re)) ^ n * PaperLib.Real.primeZeta (2 * s.re) := by
  have hs_pos : 0 < s.re := by linarith
  have h2s : 1 < 2 * s.re := by linarith
  have hns_re : 1 < (((n + 2 : ℕ) : ℂ) * s).re := by
    have hre : (((n + 2 : ℕ) : ℂ) * s).re = ((n + 2 : ℕ) : ℝ) * s.re := by simp
    rw [hre]
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    nlinarith
  rw [primeZeta_def]
  have hsum_c : Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * s))) :=
    summable_prime_cpow_neg_iff.mpr hns_re
  have hsum_r : Summable (fun p : Nat.Primes ↦ ((2 : ℝ) ^ (-s.re)) ^ n * (p : ℝ) ^ (-(2 * s.re))) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr h2s).mul_left _
  calc ‖∑' p : Nat.Primes, (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * s))‖
    _ ≤ ∑' p : Nat.Primes, ‖(p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * s))‖ :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' p : Nat.Primes, ((2 : ℝ) ^ (-s.re)) ^ n * (p : ℝ) ^ (-(2 * s.re)) := by
        refine Summable.tsum_le_tsum (fun p ↦ ?_) hsum_c.norm hsum_r
        have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
        rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hexp : (-(((n + 2 : ℕ) : ℂ) * s)).re = -(2 * s.re) + (n : ℝ) * (-s.re) := by
          simp only [_root_.Complex.neg_re, _root_.Complex.mul_re, _root_.Complex.natCast_re,
            _root_.Complex.natCast_im, zero_mul, sub_zero]
          push_cast
          ring
        rw [hexp, _root_.Real.rpow_add hp_pos, mul_comm (n : ℝ) (-s.re),
          _root_.Real.rpow_mul hp_pos.le, _root_.Real.rpow_natCast, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (_root_.Real.rpow_nonneg hp_pos.le _)
        exact pow_le_pow_left₀ (_root_.Real.rpow_nonneg hp_pos.le _)
          (_root_.Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)) n
    _ = ((2 : ℝ) ^ (-s.re)) ^ n * PaperLib.Real.primeZeta (2 * s.re) := by
        rw [tsum_mul_left, PaperLib.Real.primeZeta_def]

/-- Unconditional summability of `PaperLib.Complex.primeZetaHigherPowerSum` for
$\mathrm{Re}(s) > \tfrac{1}{2}$. -/
theorem summable_primeZetaHigherPowerSum {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ ↦ primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ)) := by
  have hs_pos : 0 < s.re := by linarith
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-s.re) := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt_one : (2 : ℝ) ^ (-s.re) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have hgeom :
      Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-s.re)) ^ n * PaperLib.Real.primeZeta (2 * s.re)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_right _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_div, _root_.Complex.norm_natCast]
  have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  calc ‖primeZeta (((n + 2 : ℕ) : ℂ) * s)‖ / ((n + 2 : ℕ) : ℝ)
    _ ≤ ‖primeZeta (((n + 2 : ℕ) : ℂ) * s)‖ :=
        div_le_self (norm_nonneg _) hn2
    _ ≤ ((2 : ℝ) ^ (-s.re)) ^ n * PaperLib.Real.primeZeta (2 * s.re) :=
        norm_primeZeta_shift_le hs n

/-- Unconditional summability of `PaperLib.Complex.primeZetaAltHigherPowerSum` for
$\mathrm{Re}(s) > \tfrac{1}{2}$. -/
theorem summable_primeZetaAltHigherPowerSum {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ)) := by
  refine (summable_primeZetaHigherPowerSum hs).norm.of_norm_bounded fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]

/-! ### Euler-Product Logarithm Identities -/

private lemma summable_prime_power_pair {s : ℂ} (hs : 1 < s.re) :
    Summable (Function.uncurry fun (p : Nat.Primes) (n : ℕ) ↦
      ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have _h1r_pos : 0 < 1 - (2 : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
  rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hpr_lt : (p : ℝ) ^ (-s.re) < 1 :=
      (_root_.Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)).trans_lt hr_lt
    have hgeom : Summable (fun n : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (_root_.Real.rpow_nonneg hp_pos.le _) hpr_lt).comp_injective
        (add_left_injective 1)
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    dsimp only [Function.uncurry]
    rw [norm_div, norm_pow, ← _root_.Complex.ofReal_natCast,
      _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, _root_.Complex.norm_natCast]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    exact div_le_self (pow_nonneg (_root_.Real.rpow_nonneg hp_pos.le _) _) hn1
  · have hp_sum : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) :=
      (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hs).div_const _
    refine hp_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_le : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
      _root_.Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)
    have hgeom_p : Summable (fun n : ℕ ↦ (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ n) :=
      (summable_geometric_of_lt_one (_root_.Real.rpow_nonneg zero_le_two _) hr_lt).mul_left _
    have hinner_sum : Summable (fun n : ℕ ↦
        ‖Function.uncurry (fun (p : Nat.Primes) (n : ℕ) ↦
          ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (p, n)‖) := by
      refine hgeom_p.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [Function.uncurry]
      rw [norm_div, norm_pow, ← _root_.Complex.ofReal_natCast,
        _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, _root_.Complex.norm_natCast, pow_succ']
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      calc ((p : ℝ) ^ (-s.re) * ((p : ℝ) ^ (-s.re)) ^ n) / ((n + 1 : ℕ) : ℝ)
        _ ≤ (p : ℝ) ^ (-s.re) * ((p : ℝ) ^ (-s.re)) ^ n :=
            div_le_self (mul_nonneg (_root_.Real.rpow_nonneg hp_pos.le _)
              (pow_nonneg (_root_.Real.rpow_nonneg hp_pos.le _) _)) hn1
        _ ≤ (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (_root_.Real.rpow_nonneg hp_pos.le _) hp_le n)
              (_root_.Real.rpow_nonneg hp_pos.le _)
    calc ∑' n : ℕ, ‖Function.uncurry (fun (p : Nat.Primes) (n : ℕ) ↦
          ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (p, n)‖
      _ ≤ ∑' n : ℕ, (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hinner_sum hgeom_p
          dsimp only [Function.uncurry]
          rw [norm_div, norm_pow, ← _root_.Complex.ofReal_natCast,
            _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, _root_.Complex.norm_natCast,
            pow_succ']
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          calc ((p : ℝ) ^ (-s.re) * ((p : ℝ) ^ (-s.re)) ^ n) / ((n + 1 : ℕ) : ℝ)
            _ ≤ (p : ℝ) ^ (-s.re) * ((p : ℝ) ^ (-s.re)) ^ n :=
                div_le_self (mul_nonneg (_root_.Real.rpow_nonneg hp_pos.le _)
                  (pow_nonneg (_root_.Real.rpow_nonneg hp_pos.le _) _)) hn1
            _ ≤ (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ n :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (_root_.Real.rpow_nonneg hp_pos.le _) hp_le n)
                  (_root_.Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (_root_.Real.rpow_nonneg zero_le_two _) hr_lt,
            div_eq_mul_inv]

/-- Exponential-logarithm identity $\exp(P(s) + T(s)) = \zeta(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem exp_primeZeta_add_higherPowerSum {s : ℂ} (hs : 1 < s.re) :
    _root_.Complex.exp (primeZeta s + primeZetaHigherPowerSum s) = riemannZeta s := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have h_euler := riemannZeta_eulerProduct_exp_log hs
  have h_log_eq : (∑' p : Nat.Primes, -_root_.Complex.log (1 - (p : ℂ) ^ (-s))) =
      primeZeta s + primeZetaHigherPowerSum s := by
    have h_inner : (fun p : Nat.Primes ↦ -_root_.Complex.log (1 - (p : ℂ) ^ (-s))) =
        fun p : Nat.Primes ↦ ∑' n : ℕ, ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
      ext p
      have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
        rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        exact (_root_.Real.rpow_le_rpow_of_nonpos zero_lt_two hp2
            (neg_nonpos.mpr hs_pos.le)).trans_lt
          (_root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos))
      simpa only [Nat.cast_add, Nat.cast_one] using
        (_root_.Complex.hasSum_taylorSeries_neg_log' hnorm).tsum_eq.symm
    have hpair := summable_prime_power_pair hs
    have hcomm :
        (∑' p : Nat.Primes, ∑' n : ℕ, ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
          ∑' n : ℕ, ∑' p : Nat.Primes, ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) :=
      (hpair.tsum_comm' (fun p ↦ hpair.prod_factor p)
        (fun n ↦ hpair.prod_symm.prod_factor n)).symm
    rw [h_inner, hcomm]
    have h_term : ∀ n : ℕ,
        (∑' p : Nat.Primes, ((p : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
          primeZeta (((n + 1 : ℕ) : ℂ) * s) / ((n + 1 : ℕ) : ℂ) := by
      intro n
      rw [tsum_div_const, primeZeta_def]
      congr 1
      refine tsum_congr fun p ↦ ?_
      rw [← _root_.Complex.cpow_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [h_term]
    have hsum_all : Summable (fun n : ℕ ↦
        primeZeta (((n + 1 : ℕ) : ℂ) * s) / ((n + 1 : ℕ) : ℂ)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.add_assoc] using summable_primeZetaHigherPowerSum (by linarith : 1 / 2 < s.re)
    rw [hsum_all.tsum_eq_zero_add]
    simp [primeZetaHigherPowerSum_def, Nat.add_assoc]
  rw [← h_log_eq, h_euler]

/-- Parity cancellation identity $\exp(T(s) + T_{\mathrm{alt}}(s)) = \zeta(2s)$ valid
unconditionally for all $\mathrm{Re}(s) > \tfrac{1}{2}$. -/
theorem exp_primeZetaHigherPowerSum_add_alt {s : ℂ} (hs : 1 / 2 < s.re) :
    _root_.Complex.exp (primeZetaHigherPowerSum s + primeZetaAltHigherPowerSum s) =
      riemannZeta (2 * s) := by
  have hsum1 := summable_primeZetaHigherPowerSum hs
  have hsum2 := summable_primeZetaAltHigherPowerSum hs
  have h2s : 1 < (2 * s).re := by
    have : (2 * s).re = 2 * s.re := by simp
    linarith
  have h_comb : primeZetaHigherPowerSum s + primeZetaAltHigherPowerSum s =
      primeZeta (2 * s) + primeZetaHigherPowerSum (2 * s) := by
    rw [primeZetaHigherPowerSum_def, primeZetaAltHigherPowerSum_def, ← hsum1.tsum_add hsum2]
    let g : ℕ → ℂ := fun n ↦
      primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ) +
        (-1 : ℂ) ^ n * primeZeta (((n + 2 : ℕ) : ℂ) * s) / ((n + 2 : ℕ) : ℂ)
    have hg_even : HasSum (fun m : ℕ ↦ g (2 * m))
        (primeZeta (2 * s) + primeZetaHigherPowerSum (2 * s)) := by
      have heq : (fun m : ℕ ↦ g (2 * m)) =
          fun m : ℕ ↦ primeZeta (((m + 1 : ℕ) : ℂ) * (2 * s)) / ((m + 1 : ℕ) : ℂ) := by
        ext m
        dsimp only [g]
        rw [pow_mul, neg_one_sq, one_pow, one_mul]
        have harg : (((2 * m + 2 : ℕ) : ℂ) * s) = (((m + 1 : ℕ) : ℂ) * (2 * s)) := by
          push_cast; ring
        have hden : ((2 * m + 2 : ℕ) : ℂ) = 2 * ((m + 1 : ℕ) : ℂ) := by
          push_cast; ring
        rw [harg, hden]
        ring
      rw [heq]
      have hsum_all : Summable (fun m : ℕ ↦
          primeZeta (((m + 1 : ℕ) : ℂ) * (2 * s)) / ((m + 1 : ℕ) : ℂ)) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.add_assoc] using
          summable_primeZetaHigherPowerSum (by linarith : 1 / 2 < (2 * s).re)
      have htsum : (∑' m : ℕ, primeZeta (((m + 1 : ℕ) : ℂ) * (2 * s)) / ((m + 1 : ℕ) : ℂ)) =
          primeZeta (2 * s) + primeZetaHigherPowerSum (2 * s) := by
        rw [hsum_all.tsum_eq_zero_add]
        simp [primeZetaHigherPowerSum_def, Nat.add_assoc]
      rw [← htsum]
      exact hsum_all.hasSum
    have hg_odd : HasSum (fun m : ℕ ↦ g (2 * m + 1)) 0 := by
      have heq : (fun m : ℕ ↦ g (2 * m + 1)) = fun _ : ℕ ↦ (0 : ℂ) := by
        ext m
        dsimp only [g]
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        ring
      rw [heq]
      exact hasSum_zero
    simpa only [g, add_zero] using (hg_even.even_add_odd hg_odd).tsum_eq
  rw [h_comb, exp_primeZeta_add_higherPowerSum h2s]

/-- Quotient Euler-product identity $\exp(-P(s) + T_{\mathrm{alt}}(s)) = \zeta(2s) / \zeta(s)$
for $\mathrm{Re}(s) > 1$. -/
theorem exp_neg_primeZeta_add_altHigherPowerSum {s : ℂ} (hs : 1 < s.re) :
    _root_.Complex.exp (-primeZeta s + primeZetaAltHigherPowerSum s) =
      riemannZeta (2 * s) / riemannZeta s := by
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 := exp_primeZeta_add_higherPowerSum hs
  have h2 := exp_primeZetaHigherPowerSum_add_alt (by linarith : 1 / 2 < s.re)
  rw [eq_div_iff hζ_ne, ← h1, ← _root_.Complex.exp_add, ← h2]
  congr 1
  ring

/-! ### Exponential-Integral Limit on $\mathrm{Re}(s) > 1$ -/

private lemma tendsto_partialPrimeSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) atTop
      (𝓝 (primeZeta s)) := by
  rw [primeZeta_eq_tsum_ite]
  have hsum_ite : Summable (fun n : ℕ ↦ if n.Prime then (n : ℂ) ^ (-s) else 0) := by
    have hsub : Summable (fun p : {n : ℕ // n.Prime} ↦ (p : ℂ) ^ (-s)) :=
      summable_prime_cpow_neg_iff.mpr hs
    have hind : Summable ({n : ℕ | n.Prime}.indicator (fun n : ℕ ↦ (n : ℂ) ^ (-s))) :=
      summable_subtype_iff_indicator.mp hsub
    have heq_ind : ({n : ℕ | n.Prime}.indicator (fun n : ℕ ↦ (n : ℂ) ^ (-s))) =
        fun n : ℕ ↦ if n.Prime then (n : ℂ) ^ (-s) else 0 := by
      ext n
      simp [Set.indicator_apply]
    rwa [heq_ind] at hind
  have hlim_nat : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      if n.Prime then (n : ℂ) ^ (-s) else 0) atTop
      (𝓝 (∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0)) :=
    (hsum_ite.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  have heq : (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) =
      fun x : ℝ ↦ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), if n.Prime then (n : ℂ) ^ (-s) else 0 := by
    ext x
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  rw [heq]
  exact hlim_nat.comp hfloor

private lemma tendsto_expIntegralE1_sub_one_mul_log {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℝ ↦ _root_.Complex.expIntegralE1 ((s -
      1) * (Real.log x : ℂ))) atTop (𝓝 0) := by
  have hs1 : 0 < s.re - 1 := sub_pos.mpr hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun x : ℝ ↦ x ^ (1 - s.re) / (s.re - 1)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx1 : 1 < x := lt_trans (_root_.Real.one_lt_exp_iff.mpr zero_lt_one) hx
    have hlog1 : 1 < Real.log x := (_root_.Real.lt_log_iff_exp_lt (zero_lt_one.trans hx1)).mpr hx
    have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog1
    have hz_re : ((s - 1) * (Real.log x : ℂ)).re = (s.re - 1) * Real.log x := by simp
    have hz_pos : 0 < ((s - 1) * (Real.log x : ℂ)).re := by
      rw [hz_re]; exact mul_pos hs1 hlog_pos
    refine (_root_.Complex.norm_expIntegralE1_le_exp_neg_div hz_pos).trans ?_
    rw [hz_re]
    have hden : s.re - 1 ≤ (s.re - 1) * Real.log x :=
      le_mul_of_one_le_right hs1.le hlog1.le
    calc Real.exp (-((s.re - 1) * Real.log x)) / ((s.re - 1) * Real.log x)
      _ ≤ Real.exp (-((s.re - 1) * Real.log x)) / (s.re - 1) :=
          div_le_div_of_nonneg_left (_root_.Real.exp_nonneg _) hs1 hden
      _ = x ^ (1 - s.re) / (s.re - 1) := by
          rw [_root_.Real.rpow_def_of_pos (zero_lt_one.trans hx1)]
          congr 2
          ring
  · have hlim_rpow : Tendsto (fun x : ℝ ↦ x ^ (1 - s.re)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop hs1
    simpa using hlim_rpow.div_const (s.re - 1)

/-- Unconditional verification of the prime-zeta exponential-integral limit in the classical
convergence half-plane $\mathrm{Re}(s) > 1$ with $L = P(s)$. -/
theorem exists_primeZeta_asymptotic_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ∃ L : ℂ,
      _root_.Complex.exp (L + primeZetaHigherPowerSum s) = riemannZeta s ∧
      Tendsto (fun x : ℝ ↦
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
          _root_.Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ))) atTop (𝓝 L) := by
  refine ⟨primeZeta s, exp_primeZeta_add_higherPowerSum hs, ?_⟩
  simpa using
    (tendsto_partialPrimeSum_of_one_lt_re hs).add (tendsto_expIntegralE1_sub_one_mul_log hs)

end PrimeZetaHigherPower

end PaperLib.Complex
