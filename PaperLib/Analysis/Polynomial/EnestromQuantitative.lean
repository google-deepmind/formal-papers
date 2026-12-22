module

public import PaperLib.Analysis.Polynomial.RootLocation

import PaperLib.Analysis.Polynomial.BernsteinLax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quantitative Eneström–Kakeya Bounds and Unit-Circle Monomial Rigidity

This module establishes quantitative two-sided modulus bounds around the Eneström–Kakeya ratio
annulus $\alpha_n(p) \le \|z\| \le \beta_n(p)$ together with unit-circle unimodular monomial
rigidity for complex polynomials:

1. **Quantitative Eneström–Kakeya inequalities**: for $n \ge 1$ and $p \in \mathbb{R}[X]$ with
   $a_k = 0$ for $k > n$ and $a_k > 0$ for $0 \le k \le n$ (without requiring coefficient
   monotonicity), let $r = \alpha_n(p) = \min_{0 \le k < n} a_k / a_{k+1}$ and
   $R = \beta_n(p) = \max_{0 \le k < n} a_k / a_{k+1}$. For $\|z\| \le r$, both product bounds
   $a_0 (r - \|z\|) \le \|(r - z) p(z)\| \le a_0 (r + \|z\|)$ hold unconditionally, yielding the
   quotient bounds $(r - \|z\|) / \|r - z\| \le \|p(z)\| / a_0 \le (r + \|z\|) / \|r - z\|$ for
   $z \neq r$. Dually, for $\|z\| \ge R$, both product bounds
   $a_n \|z\|^n (\|z\| - R) \le \|(R - z) p(z)\| \le a_n \|z\|^n (R + \|z\|)$ hold unconditionally,
   yielding $(\|z\| - R) / \|z - R\| \le \|p(z)\| / (a_n \|z\|^n) \le (R + \|z\|) / \|R - z\|$
   for $z \neq R$.
2. **Unit-circle unimodular monomial rigidity**: any $p \in \mathbb{C}[X]$ satisfying $\|p(z)\| = 1$
   on the unit circle $\{\|z\| = 1\}$ is a unimodular monomial $c X^n$ with $\|c\| = 1$.

## Main declarations

- `Polynomial.coeff_zero_mul_enestromLower_sub_le_norm_sub_mul_aeval`,
  `Polynomial.norm_sub_mul_aeval_le_coeff_zero_mul_enestromLower_add`,
  `Polynomial.enestromLower_sub_div_le_norm_aeval_div_coeff_zero`,
  `Polynomial.norm_aeval_div_coeff_zero_le_enestromLower_add_div`.
- `Polynomial.coeff_mul_norm_pow_mul_sub_enestromUpper_le_norm_sub_mul_aeval`,
  `Polynomial.norm_sub_mul_aeval_le_coeff_mul_norm_pow_mul_enestromUpper_add`,
  `Polynomial.sub_enestromUpper_div_le_norm_aeval_div_coeff_mul_norm_pow`,
  `Polynomial.norm_aeval_div_coeff_mul_norm_pow_le_enestromUpper_add_div`.
- `Polynomial.eq_C_leadingCoeff_mul_X_pow_of_norm_eval_eq_one`,
  `Polynomial.eq_C_mul_X_pow_of_norm_eval_eq_one`.
- Concrete witnesses:
  `Polynomial.enestrom_quantitative_witness_linear`,
  `Polynomial.norm_eval_I_mul_X_sq_eq_one`,
  `Polynomial.not_forall_norm_eval_one_add_X_eq_one`.

## References

* Marc Technau, *Shapiro's problem on polynomials with large partial sums of coefficients*,
  arXiv:2603.24405 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section QuantitativeEnestrom

private lemma one_sub_mul_sum_range_succ {R : Type*} [CommRing R] (a : ℕ → R) (z : R) (n : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (n + 1), a k * z ^ k =
      a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k) * z ^ (k + 1)) - a n * z ^ (n + 1) := by
  induction n with
  | zero => rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (fun k ↦ (a (k + 1) - a k) * _)]
    ring

private lemma aeval_complex_eq_sum_range_succ_mul {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    aeval z p =
      ∑ k ∈ Finset.range (n + 1), ((p.coeff k : ℂ) * (c : ℂ) ^ k) * (z / (c : ℂ)) ^ k := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hdeg))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [Complex.real_smul, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hc0)]

private lemma inner_error_bound {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : ‖z‖ ≤ enestromLower n p) :
    ‖(enestromLower n p : ℂ) * (p.coeff 0 : ℂ) -
        ((enestromLower n p : ℂ) - z) * aeval z p‖ ≤ p.coeff 0 * ‖z‖ := by
  set r := enestromLower n p
  have hr : 0 < r := enestromLower_pos hn hpos
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set ζ : ℂ := z / (r : ℂ)
  have hζ_norm : ‖ζ‖ = ‖z‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hζ_le : ‖ζ‖ ≤ 1 := by rw [hζ_norm]; exact (div_le_one hr).mpr hz
  let a : ℕ → ℂ := fun k ↦ (p.coeff k : ℂ) * (r : ℂ) ^ k
  have htel : (p.coeff 0 : ℂ) - (1 - ζ) * aeval z p =
      (∑ k ∈ Finset.range n, (a k - a (k + 1)) * ζ ^ (k + 1)) + a n * ζ ^ (n + 1) := by
    have hsum := one_sub_mul_sum_range_succ a ζ n
    rw [← aeval_complex_eq_sum_range_succ_mul hdeg hr.ne' z] at hsum
    have ha0 : a 0 = (p.coeff 0 : ℂ) := by simp [a]
    have hneg : ∑ k ∈ Finset.range n, (a (k + 1) - a k) * ζ ^ (k + 1) =
        -∑ k ∈ Finset.range n, (a k - a (k + 1)) * ζ ^ (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ha0, hneg] at hsum
    linear_combination -hsum
  have hpow_le : ∀ m : ℕ, ‖ζ‖ ^ (m + 1) ≤ ‖ζ‖ := fun m ↦ by
    rw [pow_succ']
    exact mul_le_of_le_one_right (norm_nonneg ζ) (pow_le_one₀ (norm_nonneg ζ) hζ_le)
  have hcoeff_nonneg : ∀ k < n, 0 ≤ p.coeff k - p.coeff (k + 1) * r := fun k hk ↦ by
    have hdiv := (le_div_iff₀ (hpos (k + 1) (by omega))).mp (enestromLower_le_div hk p)
    linarith
  have hcore : ‖(p.coeff 0 : ℂ) - (1 - ζ) * aeval z p‖ ≤ p.coeff 0 * ‖ζ‖ := by
    rw [htel]
    calc ‖(∑ k ∈ Finset.range n, (a k - a (k + 1)) * ζ ^ (k + 1)) + a n * ζ ^ (n + 1)‖
        ≤ ‖∑ k ∈ Finset.range n, (a k - a (k + 1)) * ζ ^ (k + 1)‖ + ‖a n * ζ ^ (n + 1)‖ :=
          norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range n, (p.coeff k - p.coeff (k + 1) * r) * r ^ k * ‖ζ‖ ^ (k + 1)) +
            p.coeff n * r ^ n * ‖ζ‖ ^ (n + 1) := by
          refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)) ?_
          · have hkn : k < n := Finset.mem_range.mp hk
            have heq : a k - a (k + 1) =
                ((p.coeff k - p.coeff (k + 1) * r : ℝ) : ℂ) * (r : ℂ) ^ k := by
              dsimp only [a]; push_cast; rw [pow_succ]; ring
            rw [heq, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hcoeff_nonneg k hkn), norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hr.le, norm_pow]
          · dsimp only [a]
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hpos n le_rfl).le, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hr.le, norm_pow]
      _ ≤ (∑ k ∈ Finset.range n, (p.coeff k - p.coeff (k + 1) * r) * r ^ k * ‖ζ‖) +
            p.coeff n * r ^ n * ‖ζ‖ := by
          refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hpow_le k)
              (mul_nonneg (hcoeff_nonneg k (Finset.mem_range.mp hk)) (pow_nonneg hr.le k))
          · exact mul_le_mul_of_nonneg_left (hpow_le n)
              (mul_nonneg (hpos n le_rfl).le (pow_nonneg hr.le n))
      _ = ((∑ k ∈ Finset.range n, (p.coeff k * r ^ k - p.coeff (k + 1) * r ^ (k + 1))) +
            p.coeff n * r ^ n) * ‖ζ‖ := by
          rw [← Finset.sum_mul, ← add_mul]
          congr 2
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      _ = p.coeff 0 * ‖ζ‖ := by
          rw [Finset.sum_range_sub' (fun k ↦ p.coeff k * r ^ k) n]; simp
  have hmul := mul_le_mul_of_nonneg_left hcore hr.le
  have hlhs : r * ‖(p.coeff 0 : ℂ) - (1 - ζ) * aeval z p‖ =
      ‖(r : ℂ) * (p.coeff 0 : ℂ) - ((r : ℂ) - z) * aeval z p‖ := by
    have hnorm_r : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.le
    conv_lhs => rw [← hnorm_r, ← norm_mul]
    congr 1
    dsimp only [ζ]
    field_simp [hr0]
  have hrhs : r * (p.coeff 0 * ‖ζ‖) = p.coeff 0 * ‖z‖ := by
    rw [hζ_norm]; field_simp [hr.ne']
  rwa [hlhs, hrhs] at hmul

private lemma outer_error_bound {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : enestromUpper n p ≤ ‖z‖) :
    ‖((enestromUpper n p : ℂ) - z) * aeval z p + (p.coeff n : ℂ) * z ^ (n + 1)‖ ≤
      p.coeff n * ‖z‖ ^ n * enestromUpper n p := by
  set R := enestromUpper n p
  have hR : 0 < R := enestromUpper_pos hn hpos
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  set ζ : ℂ := z / (R : ℂ)
  have hζ_norm : ‖ζ‖ = ‖z‖ / R := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hζ_ge : 1 ≤ ‖ζ‖ := by rw [hζ_norm]; exact (one_le_div hR).mpr hz
  let a : ℕ → ℂ := fun k ↦ (p.coeff k : ℂ) * (R : ℂ) ^ k
  have htel : (1 - ζ) * aeval z p + a n * ζ ^ (n + 1) =
      (p.coeff 0 : ℂ) + ∑ k ∈ Finset.range n, (a (k + 1) - a k) * ζ ^ (k + 1) := by
    have hsum := one_sub_mul_sum_range_succ a ζ n
    rw [← aeval_complex_eq_sum_range_succ_mul hdeg hR.ne' z] at hsum
    have ha0 : a 0 = (p.coeff 0 : ℂ) := by simp [a]
    rw [ha0] at hsum
    linear_combination hsum
  have hcoeff_nonneg : ∀ k < n, 0 ≤ p.coeff (k + 1) * R - p.coeff k := fun k hk ↦ by
    have hdiv := (div_le_iff₀ (hpos (k + 1) (by omega))).mp (div_le_enestromUpper hk p)
    linarith
  have hcore : ‖(1 - ζ) * aeval z p + a n * ζ ^ (n + 1)‖ ≤ p.coeff n * ‖z‖ ^ n := by
    rw [htel]
    calc ‖(p.coeff 0 : ℂ) + ∑ k ∈ Finset.range n, (a (k + 1) - a k) * ζ ^ (k + 1)‖
        ≤ ‖(p.coeff 0 : ℂ)‖ + ‖∑ k ∈ Finset.range n, (a (k + 1) - a k) * ζ ^ (k + 1)‖ :=
          norm_add_le _ _
      _ ≤ p.coeff 0 + ∑ k ∈ Finset.range n, (p.coeff (k + 1) * R - p.coeff k) * R ^ k *
            ‖ζ‖ ^ (k + 1) := by
          refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
          · rw [Complex.norm_real, Real.norm_of_nonneg (hpos 0 (Nat.zero_le n)).le]
          · have hkn : k < n := Finset.mem_range.mp hk
            have heq : a (k + 1) - a k =
                ((p.coeff (k + 1) * R - p.coeff k : ℝ) : ℂ) * (R : ℂ) ^ k := by
              dsimp only [a]; push_cast; rw [pow_succ]; ring
            rw [heq, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hcoeff_nonneg k hkn), norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hR.le, norm_pow]
      _ ≤ p.coeff 0 * ‖ζ‖ ^ n +
            ∑ k ∈ Finset.range n, (p.coeff (k + 1) * R - p.coeff k) * R ^ k * ‖ζ‖ ^ n := by
          refine add_le_add (le_mul_of_one_le_right (hpos 0 (Nat.zero_le n)).le
            (one_le_pow₀ hζ_ge)) (Finset.sum_le_sum fun k hk ↦ ?_)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hζ_ge (Finset.mem_range.mp hk))
            (mul_nonneg (hcoeff_nonneg k (Finset.mem_range.mp hk)) (pow_nonneg hR.le k))
      _ = (p.coeff 0 + ∑ k ∈ Finset.range n,
            (p.coeff (k + 1) * R ^ (k + 1) - p.coeff k * R ^ k)) * ‖ζ‖ ^ n := by
          rw [← Finset.sum_mul, ← add_mul]
          congr 2
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      _ = p.coeff n * R ^ n * ‖ζ‖ ^ n := by
          rw [Finset.sum_range_sub (fun k ↦ p.coeff k * R ^ k) n]; simp
      _ = p.coeff n * ‖z‖ ^ n := by
          rw [mul_assoc, ← mul_pow, hζ_norm, mul_div_cancel₀ _ hR.ne']
  have hmul := mul_le_mul_of_nonneg_left hcore hR.le
  have hlhs : R * ‖(1 - ζ) * aeval z p + a n * ζ ^ (n + 1)‖ =
      ‖((R : ℂ) - z) * aeval z p + (p.coeff n : ℂ) * z ^ (n + 1)‖ := by
    have hnorm_R : ‖(R : ℂ)‖ = R := Complex.norm_of_nonneg hR.le
    conv_lhs => rw [← hnorm_R, ← norm_mul]
    congr 1
    dsimp only [a, ζ]
    rw [mul_add, ← mul_assoc (R : ℂ), mul_sub, mul_one, mul_div_cancel₀ z hR0]
    congr 1
    rw [div_pow]
    field_simp [hR0]
    ring
  have hrhs : R * (p.coeff n * ‖z‖ ^ n) = p.coeff n * ‖z‖ ^ n * R := by ring
  rwa [hlhs, hrhs] at hmul

/-- **Quantitative Eneström–Kakeya inner product lower bound**: for $n \ge 1$, $p \in \mathbb{R}[X]$
with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$, and $\|z\| \le \alpha_n(p)$, we have
$a_0 (\alpha_n(p) - \|z\|) \le \|(\alpha_n(p) - z) p(z)\|$. -/
theorem coeff_zero_mul_enestromLower_sub_le_norm_sub_mul_aeval {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : ‖z‖ ≤ enestromLower n p) :
    p.coeff 0 * (enestromLower n p - ‖z‖) ≤ ‖((enestromLower n p : ℂ) - z) * aeval z p‖ := by
  have hr : 0 < enestromLower n p := enestromLower_pos hn hpos
  have ha0 : 0 ≤ p.coeff 0 := (hpos 0 (Nat.zero_le n)).le
  have hnorm : ‖(enestromLower n p : ℂ) * (p.coeff 0 : ℂ)‖ = p.coeff 0 * enestromLower n p := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_real,
      Real.norm_of_nonneg ha0, mul_comm]
  have htri := norm_sub_le
    ((enestromLower n p : ℂ) * (p.coeff 0 : ℂ) - ((enestromLower n p : ℂ) - z) * aeval z p)
    (-(((enestromLower n p : ℂ) - z) * aeval z p))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hnorm] at htri
  linarith [inner_error_bound hn hdeg hpos hz]

/-- **Quantitative Eneström–Kakeya inner product upper bound**: for $n \ge 1$, $p \in \mathbb{R}[X]$
with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$, and $\|z\| \le \alpha_n(p)$, we have
$\|(\alpha_n(p) - z) p(z)\| \le a_0 (\alpha_n(p) + \|z\|)$. -/
theorem norm_sub_mul_aeval_le_coeff_zero_mul_enestromLower_add {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : ‖z‖ ≤ enestromLower n p) :
    ‖((enestromLower n p : ℂ) - z) * aeval z p‖ ≤ p.coeff 0 * (enestromLower n p + ‖z‖) := by
  have hr : 0 < enestromLower n p := enestromLower_pos hn hpos
  have ha0 : 0 ≤ p.coeff 0 := (hpos 0 (Nat.zero_le n)).le
  have hnorm : ‖(enestromLower n p : ℂ) * (p.coeff 0 : ℂ)‖ = p.coeff 0 * enestromLower n p := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_real,
      Real.norm_of_nonneg ha0, mul_comm]
  have htri := norm_sub_le ((enestromLower n p : ℂ) * (p.coeff 0 : ℂ))
    ((enestromLower n p : ℂ) * (p.coeff 0 : ℂ) - ((enestromLower n p : ℂ) - z) * aeval z p)
  rw [sub_sub_cancel, hnorm] at htri
  linarith [inner_error_bound hn hdeg hpos hz]

/-- **Quantitative Eneström–Kakeya inner quotient lower bound**: for $n \ge 1$,
$p \in \mathbb{R}[X]$ with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$,
$\|z\| \le \alpha_n(p)$, and $z \neq \alpha_n(p)$, we have
$(\alpha_n(p) - \|z\|) / \|\alpha_n(p) - z\| \le \|p(z)\| / a_0$. -/
theorem enestromLower_sub_div_le_norm_aeval_div_coeff_zero {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : ‖z‖ ≤ enestromLower n p) (hne : z ≠ (enestromLower n p : ℂ)) :
    (enestromLower n p - ‖z‖) / ‖(enestromLower n p : ℂ) - z‖ ≤ ‖aeval z p‖ / p.coeff 0 := by
  have ha0 : 0 < p.coeff 0 := hpos 0 (Nat.zero_le n)
  have hdiff : 0 < ‖(enestromLower n p : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [div_le_div_iff₀ hdiff ha0]
  have hprod := coeff_zero_mul_enestromLower_sub_le_norm_sub_mul_aeval hn hdeg hpos hz
  rw [norm_mul] at hprod
  linarith

/-- **Quantitative Eneström–Kakeya inner quotient upper bound**: for $n \ge 1$,
$p \in \mathbb{R}[X]$ with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$,
$\|z\| \le \alpha_n(p)$, and $z \neq \alpha_n(p)$, we have
$\|p(z)\| / a_0 \le (\alpha_n(p) + \|z\|) / \|\alpha_n(p) - z\|$. -/
theorem norm_aeval_div_coeff_zero_le_enestromLower_add_div {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : ‖z‖ ≤ enestromLower n p) (hne : z ≠ (enestromLower n p : ℂ)) :
    ‖aeval z p‖ / p.coeff 0 ≤ (enestromLower n p + ‖z‖) / ‖(enestromLower n p : ℂ) - z‖ := by
  have ha0 : 0 < p.coeff 0 := hpos 0 (Nat.zero_le n)
  have hdiff : 0 < ‖(enestromLower n p : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [div_le_div_iff₀ ha0 hdiff]
  have hprod := norm_sub_mul_aeval_le_coeff_zero_mul_enestromLower_add hn hdeg hpos hz
  rw [norm_mul] at hprod
  linarith

/-- **Quantitative Eneström–Kakeya outer product lower bound**: for $n \ge 1$, $p \in \mathbb{R}[X]$
with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$, and $\beta_n(p) \le \|z\|$, we have
$a_n \|z\|^n (\|z\| - \beta_n(p)) \le \|(\beta_n(p) - z) p(z)\|$. -/
theorem coeff_mul_norm_pow_mul_sub_enestromUpper_le_norm_sub_mul_aeval {p : ℝ[X]} {n : ℕ}
    (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : enestromUpper n p ≤ ‖z‖) :
    p.coeff n * ‖z‖ ^ n * (‖z‖ - enestromUpper n p) ≤
      ‖((enestromUpper n p : ℂ) - z) * aeval z p‖ := by
  have hnorm : ‖(p.coeff n : ℂ) * z ^ (n + 1)‖ = p.coeff n * ‖z‖ ^ n * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos n le_rfl).le, norm_pow, pow_succ,
      mul_assoc]
  have htri := norm_sub_le
    (((enestromUpper n p : ℂ) - z) * aeval z p + (p.coeff n : ℂ) * z ^ (n + 1))
    (((enestromUpper n p : ℂ) - z) * aeval z p)
  rw [add_sub_cancel_left, hnorm] at htri
  linarith [outer_error_bound hn hdeg hpos hz]

/-- **Quantitative Eneström–Kakeya outer product upper bound**: for $n \ge 1$, $p \in \mathbb{R}[X]$
with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$, and $\beta_n(p) \le \|z\|$, we have
$\|(\beta_n(p) - z) p(z)\| \le a_n \|z\|^n (\beta_n(p) + \|z\|)$. -/
theorem norm_sub_mul_aeval_le_coeff_mul_norm_pow_mul_enestromUpper_add {p : ℝ[X]} {n : ℕ}
    (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : enestromUpper n p ≤ ‖z‖) :
    ‖((enestromUpper n p : ℂ) - z) * aeval z p‖ ≤
      p.coeff n * ‖z‖ ^ n * (enestromUpper n p + ‖z‖) := by
  have hnorm : ‖(p.coeff n : ℂ) * z ^ (n + 1)‖ = p.coeff n * ‖z‖ ^ n * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos n le_rfl).le, norm_pow, pow_succ,
      mul_assoc]
  have htri := norm_sub_le
    (((enestromUpper n p : ℂ) - z) * aeval z p + (p.coeff n : ℂ) * z ^ (n + 1))
    ((p.coeff n : ℂ) * z ^ (n + 1))
  rw [add_sub_cancel_right, hnorm] at htri
  linarith [outer_error_bound hn hdeg hpos hz]

/-- **Quantitative Eneström–Kakeya outer quotient lower bound**: for $n \ge 1$,
$p \in \mathbb{R}[X]$ with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$,
$\beta_n(p) \le \|z\|$, and $z \neq \beta_n(p)$, we have
$(\|z\| - \beta_n(p)) / \|z - \beta_n(p)\| \le \|p(z)\| / (a_n \|z\|^n)$. -/
theorem sub_enestromUpper_div_le_norm_aeval_div_coeff_mul_norm_pow {p : ℝ[X]} {n : ℕ}
    (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : enestromUpper n p ≤ ‖z‖) (hne : z ≠ (enestromUpper n p : ℂ)) :
    (‖z‖ - enestromUpper n p) / ‖z - (enestromUpper n p : ℂ)‖ ≤
      ‖aeval z p‖ / (p.coeff n * ‖z‖ ^ n) := by
  have hz_pos : 0 < ‖z‖ := (enestromUpper_pos hn hpos).trans_le hz
  have hden : 0 < p.coeff n * ‖z‖ ^ n := mul_pos (hpos n le_rfl) (pow_pos hz_pos n)
  have hdiff : 0 < ‖z - (enestromUpper n p : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [div_le_div_iff₀ hdiff hden]
  have hprod := coeff_mul_norm_pow_mul_sub_enestromUpper_le_norm_sub_mul_aeval hn hdeg hpos hz
  rw [norm_mul, norm_sub_rev (enestromUpper n p : ℂ) z] at hprod
  linarith

/-- **Quantitative Eneström–Kakeya outer quotient upper bound**: for $n \ge 1$,
$p \in \mathbb{R}[X]$ with $a_k = 0$ for $k > n$ and $a_k > 0$ for $k \le n$,
$\beta_n(p) \le \|z\|$, and $z \neq \beta_n(p)$, we have
$\|p(z)\| / (a_n \|z\|^n) \le (\beta_n(p) + \|z\|) / \|\beta_n(p) - z\|$. -/
theorem norm_aeval_div_coeff_mul_norm_pow_le_enestromUpper_add_div {p : ℝ[X]} {n : ℕ}
    (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : enestromUpper n p ≤ ‖z‖) (hne : z ≠ (enestromUpper n p : ℂ)) :
    ‖aeval z p‖ / (p.coeff n * ‖z‖ ^ n) ≤
      (enestromUpper n p + ‖z‖) / ‖(enestromUpper n p : ℂ) - z‖ := by
  have hz_pos : 0 < ‖z‖ := (enestromUpper_pos hn hpos).trans_le hz
  have hden : 0 < p.coeff n * ‖z‖ ^ n := mul_pos (hpos n le_rfl) (pow_pos hz_pos n)
  have hdiff : 0 < ‖(enestromUpper n p : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [div_le_div_iff₀ hden hdiff]
  have hprod := norm_sub_mul_aeval_le_coeff_mul_norm_pow_mul_enestromUpper_add hn hdeg hpos hz
  rw [norm_mul] at hprod
  linarith

end QuantitativeEnestrom

section UnitCircleMonomial

/-- **Unit-circle unimodular monomial rigidity (leading-coefficient form)**: if
$p \in \mathbb{C}[X]$ satisfies $\|p(z)\| = 1$ for every $z \in \mathbb{C}$ with $\|z\| = 1$, then
$p = C(p.\mathrm{leadingCoeff}) \cdot X^{\deg^+ p}$ and $\|p.\mathrm{leadingCoeff}\| = 1$. -/
theorem eq_C_leadingCoeff_mul_X_pow_of_norm_eval_eq_one {p : ℂ[X]}
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ = 1) :
    p = C p.leadingCoeff * X ^ p.natDegree ∧ ‖p.leadingCoeff‖ = 1 := by
  let n := p.natDegree
  have hdeg : ∀ j > n, p.coeff j = 0 := fun _ hj ↦ coeff_eq_zero_of_natDegree_lt hj
  have hinf : Set.Infinite {z : ℂ | (p * p.conjReverse n).eval z = (X ^ n : ℂ[X]).eval z} := by
    have hIco : Set.Infinite (Set.Ico (0 : ℝ) (2 * Real.pi)) := Set.Ico_infinite Real.two_pi_pos
    have hinj : Set.InjOn (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) (Set.Ico 0 (2 * Real.pi)) :=
      Subtype.val_injective.comp_injOn (Circle.exp_injOn_Ico (by simp))
    refine (hIco.image hinj).mono ?_
    rintro z ⟨θ, _, rfl⟩
    have hz : ‖(Circle.exp θ : ℂ)‖ = 1 := Circle.norm_coe _
    rw [Set.mem_ofPred_eq, eval_mul, eval_conjReverse_of_norm_eq_one hdeg hz, eval_pow, eval_X,
      mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow, hp _ hz, one_pow,
      Complex.ofReal_one, mul_one]
  have hmul : p * p.conjReverse n = X ^ n := eq_of_infinite_eval_eq _ _ hinf
  have hroots : ∀ w ∈ p.roots, w = 0 := fun w hw ↦ by
    have hp0 : p ≠ 0 := fun h0 ↦ by simpa [h0] using hp 1 norm_one
    have hw_eval : p.eval w = 0 := (mem_roots hp0).mp hw
    have hw_pow : w ^ n = 0 := by
      have h := congrArg (eval w) hmul
      simpa [hw_eval] using h.symm
    exact eq_zero_of_pow_eq_zero hw_pow
  have hp_eq : p = C p.leadingCoeff * X ^ n := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    congr 1
    have hmap : p.roots.map (fun a ↦ X - C a) = Multiset.replicate p.roots.card X := by
      rw [← Multiset.map_const' p.roots X]
      exact Multiset.map_congr rfl fun a ha ↦ by rw [hroots a ha, C_0, sub_zero]
    rw [hmap, Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree]
  have hlc : ‖p.leadingCoeff‖ = 1 := by
    have h1 := hp 1 norm_one
    conv_lhs at h1 => rw [hp_eq]
    simpa using h1
  exact ⟨hp_eq, hlc⟩

/-- **Unit-circle unimodular monomial rigidity**: if $p \in \mathbb{C}[X]$ satisfies $\|p(z)\| = 1$
for every $z \in \mathbb{C}$ with $\|z\| = 1$, then there exist $c \in \mathbb{C}$ with $\|c\| = 1$
and $n \in \mathbb{N}$ such that $p = C(c) \cdot X^n$. -/
theorem eq_C_mul_X_pow_of_norm_eval_eq_one {p : ℂ[X]}
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ = 1) :
    ∃ (c : ℂ) (n : ℕ), ‖c‖ = 1 ∧ p = C c * X ^ n :=
  let ⟨hp_eq, hlc⟩ := eq_C_leadingCoeff_mul_X_pow_of_norm_eval_eq_one hp
  ⟨p.leadingCoeff, p.natDegree, hlc, hp_eq⟩

end UnitCircleMonomial

section Witnesses

/-- Active quantitative Eneström–Kakeya witness on `p = C 2 * X + 1 : ℝ[X]` (`n = 1`):
`r = R = 1 / 2`, witnessing the inner quotient bounds at `z = 0` and the outer quotient bounds at
`z = -1`. -/
theorem enestrom_quantitative_witness_linear :
    let p : ℝ[X] := C 2 * X + 1
    enestromLower 1 p = 1 / 2 ∧ enestromUpper 1 p = 1 / 2 ∧
      ((1 / 2 - ‖(0 : ℂ)‖) / ‖((1 / 2 : ℝ) : ℂ) - 0‖ ≤ ‖aeval (0 : ℂ) p‖ / p.coeff 0 ∧
        ‖aeval (0 : ℂ) p‖ / p.coeff 0 ≤ (1 / 2 + ‖(0 : ℂ)‖) / ‖((1 / 2 : ℝ) : ℂ) - 0‖) ∧
      ((‖(-1 : ℂ)‖ - 1 / 2) / ‖(-1 : ℂ) - ((1 / 2 : ℝ) : ℂ)‖ ≤
          ‖aeval (-1 : ℂ) p‖ / (p.coeff 1 * ‖(-1 : ℂ)‖ ^ 1) ∧
        ‖aeval (-1 : ℂ) p‖ / (p.coeff 1 * ‖(-1 : ℂ)‖ ^ 1) ≤
          (1 / 2 + ‖(-1 : ℂ)‖) / ‖((1 / 2 : ℝ) : ℂ) - (-1 : ℂ)‖) := by
  intro p
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 2 := by simp [p, coeff_one]
  have hdeg : ∀ k > 1, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_X, coeff_one, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hpos : ∀ k ≤ 1, 0 < p.coeff k := fun k hk ↦ by interval_cases k <;> linarith
  have hlow : enestromLower 1 p = 1 / 2 := by rw [enestromLower_one, hc0, hc1]
  have hupp : enestromUpper 1 p = 1 / 2 := by rw [enestromUpper_one, hc0, hc1]
  have hi1 := enestromLower_sub_div_le_norm_aeval_div_coeff_zero le_rfl hdeg hpos (z := (0 : ℂ))
    (by norm_num [hlow]) (by norm_num [hlow])
  have hi2 := norm_aeval_div_coeff_zero_le_enestromLower_add_div le_rfl hdeg hpos (z := (0 : ℂ))
    (by norm_num [hlow]) (by norm_num [hlow])
  have ho1 := sub_enestromUpper_div_le_norm_aeval_div_coeff_mul_norm_pow le_rfl hdeg hpos
    (z := (-1 : ℂ)) (by norm_num [hupp]) (by norm_num [hupp])
  have ho2 := norm_aeval_div_coeff_mul_norm_pow_le_enestromUpper_add_div le_rfl hdeg hpos
    (z := (-1 : ℂ)) (by norm_num [hupp]) (by norm_num [hupp])
  rw [hlow] at hi1 hi2
  rw [hupp] at ho1 ho2
  exact ⟨hlow, hupp, ⟨hi1, hi2⟩, ⟨ho1, ho2⟩⟩

/-- Positive witness for unit-circle unimodular monomial rigidity: `C Complex.I * X ^ 2` has
constant norm `1` on the unit circle. -/
theorem norm_eval_I_mul_X_sq_eq_one (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(C Complex.I * X ^ 2).eval z‖ = 1 := by
  simp [hz]

/-- Negative witness for unit-circle unimodular monomial rigidity: the non-monomial `1 + X` does
not have constant norm `1` on the unit circle (vanishing at `z = -1`). -/
theorem not_forall_norm_eval_one_add_X_eq_one :
    ¬ ∀ z : ℂ, ‖z‖ = 1 → ‖(1 + X : ℂ[X]).eval z‖ = 1 := by
  intro h
  have h1 := h (-1) (by simp)
  simp at h1

end Witnesses

end Polynomial
