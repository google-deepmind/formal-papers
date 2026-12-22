module

public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
import Mathlib.Analysis.PSeries

/-!
# Two-Sided Zeta Bounds for Even Bernoulli Numbers and Sieved Zeta Log-Convexity

This module develops Euler's zeta formula, strict sign alternation, half-point Bernoulli polynomial
differences, Dilcher's specialized even-product binomial sum, two-sided Abramowitz–Stegun bounds
for even Riemann zeta values and even Bernoulli numbers, and strict log-convexity of the sieved even
zeta series $(1 - N^{-2r}) \zeta(2r)$, following:
* Euler's even-zeta identity expressing $B_{2n}$ and $|B_{2n}|$ via $\sum_{k=1}^\infty k^{-2n}$,
  strict positivity of $(-1)^{n+1} B_{2n}$ in $\mathbb{R}$ and $\mathbb{Q}$, the half-point
  difference $B_{2n}(1/2) - B_{2n}(0) = 2(2^{-2n} - 1) B_{2n}$, and the Dilcher specialization for
  $\sum_{j=0}^{k-1} \binom{2k+2}{2j+2} |(B_{2j+2}(1/2) - B_{2j+2}(0))(B_{2k-2j}(1/2) -
  B_{2k-2j}(0))|$;
* strict two-sided dyadic bounds $1 < \zeta(2n) < (1 - 2^{1-2n})^{-1}$ for $n \ge 1$, the resulting
  Abramowitz–Stegun inequalities for $|B_{2n}|$, sharpness at $n = 0$, and the $n = 1$ witness;
* the sieved even zeta series `Bernoulli.sievedEvenZeta` $(1 - N^{-2r}) \zeta(2r)$, its
  coprime-to-$N$ Dirichlet series `HasSum` representation, its bridge to
  $(N^{2r} - 1)|B_{2r}| / (2r)!$, strict log-convexity $S_N(r)^2 < S_N(r - 1) S_N(r + 1)$ for
  $N \ge 2$ and $r \ge 2$, strict monotonicity of consecutive ratios, and strict decrease of
  symmetric products $S_N(j + 1) S_N(k - j)$.

## Main declarations

- `Bernoulli.bernoulli_two_mul_eq_zeta`, `Bernoulli.mul_bernoulli_two_mul_pos`,
  `Bernoulli.mul_bernoulli_two_mul_rat_pos`, `Bernoulli.abs_bernoulli_two_mul_eq_mul`,
  `Bernoulli.abs_bernoulli_two_mul_eq_zeta`: Euler's even-zeta representation and alternating sign
  of $B_{2n}$
- `Bernoulli.bernoulliFun_two_mul_half_sub_zero`,
  `Bernoulli.bernoulli_two_mul_eq_bernoulliFun_half_sub_zero_div`,
  `Bernoulli.sum_choose_abs_bernoulliFun_half_sub_zero`,
  `Bernoulli.sum_choose_abs_bernoulliFun_half_sub_zero_eq_abs`: half-point Bernoulli polynomial
  difference and Dilcher even-product binomial sum
- `Bernoulli.one_lt_tsum_one_div_nat_pow_even`, `Bernoulli.tsum_one_div_nat_pow_even_lt`,
  `Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli`,
  `Bernoulli.abs_bernoulli_lt_two_mul_factorial_div_two_pi_pow_mul`: two-sided Abramowitz–Stegun
  inequalities for $\zeta(2n)$ and $|B_{2n}|$
- `Bernoulli.sievedEvenZeta`, `Bernoulli.hasSum_sievedEvenZeta`,
  `Bernoulli.pow_sub_one_mul_abs_bernoulli_div_factorial`, `Bernoulli.sievedEvenZeta_sq_lt`,
  `Bernoulli.sievedEvenZeta_div_lt`, `Bernoulli.sievedEvenZeta_mul_lt`: sieved even zeta series,
  Bernoulli bridge, strict log-convexity, and symmetric-product monotonicity

## References

* Bibekananda Maji, Tithi Sarkar, *Zeros of Ramanujan-type Polynomials*, arXiv:2306.10283 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Bernoulli

open scoped Nat

section ZetaAndHalfDifference

/-- Euler's zeta identity solved for the even Bernoulli number $B_{2n}$ ($n \ge 1$):
$B_{2n} = (-1)^{n+1} \frac{2(2n)!}{(2\pi)^{2n}} \sum_{k=0}^\infty \frac{1}{k^{2n}}$. -/
theorem bernoulli_two_mul_eq_zeta {n : ℕ} (hn : 1 ≤ n) :
    (_root_.bernoulli (2 * n) : ℝ) =
      (-1 : ℝ) ^ (n + 1) * (2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n)) *
        (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) := by
  have hzeta := (hasSum_zeta_nat (by omega : n ≠ 0)).tsum_eq
  have hpow2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ, mul_comm]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2pow : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpipow : Real.pi ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hzeta, mul_pow, hpow2]
  field_simp [h2pow, hpipow, hfac]
  linear_combination -(_root_.bernoulli (2 * n) : ℝ) * hsign

/-- Strict sign alternation of even Bernoulli numbers in $\mathbb{R}$: for every $n \ge 1$,
$0 < (-1)^{n+1} B_{2n}$. -/
theorem mul_bernoulli_two_mul_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ (n + 1) * (_root_.bernoulli (2 * n) : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * n)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h1 : (1 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) := by
    simpa using hsum.le_tsum 1 fun k _ ↦ by positivity
  have hzeta_pos : 0 < ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) := lt_of_lt_of_le zero_lt_one h1
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h_eq : (-1 : ℝ) ^ (n + 1) * (_root_.bernoulli (2 * n) : ℝ) =
      (2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n)) *
        (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) := by
    rw [bernoulli_two_mul_eq_zeta hn]
    linear_combination ((2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n)) *
      (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n))) * hsign
  rw [h_eq]
  positivity

/-- Strict sign alternation of even Bernoulli numbers in $\mathbb{Q}$: for every $n \ge 1$,
$0 < (-1)^{n+1} B_{2n}$. -/
theorem mul_bernoulli_two_mul_rat_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℚ) ^ (n + 1) * _root_.bernoulli (2 * n) := by
  exact_mod_cast mul_bernoulli_two_mul_pos hn

/-- Absolute value of an even Bernoulli number in terms of its alternating sign ($n \ge 1$):
$|B_{2n}| = (-1)^{n+1} B_{2n}$. -/
theorem abs_bernoulli_two_mul_eq_mul {n : ℕ} (hn : 1 ≤ n) :
    |(_root_.bernoulli (2 * n) : ℝ)| = (-1 : ℝ) ^ (n + 1) * (_root_.bernoulli (2 * n) : ℝ) := by
  rw [← abs_of_pos (mul_bernoulli_two_mul_pos hn), abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

/-- Unsigned Euler zeta identity for the absolute value of an even Bernoulli number ($n \ge 1$):
$|B_{2n}| = \frac{2(2n)!}{(2\pi)^{2n}} \sum_{k=0}^\infty \frac{1}{k^{2n}}$. -/
theorem abs_bernoulli_two_mul_eq_zeta {n : ℕ} (hn : 1 ≤ n) :
    |(_root_.bernoulli (2 * n) : ℝ)| =
      2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) := by
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [abs_bernoulli_two_mul_eq_mul hn, bernoulli_two_mul_eq_zeta hn]
  linear_combination (2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) *
    (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n))) * hsign

/-- Half-point difference identity for even-degree Bernoulli polynomials ($n \ge 1$):
$B_{2n}(1/2) - B_{2n}(0) = 2(2^{-2n} - 1) B_{2n}$. -/
theorem bernoulliFun_two_mul_half_sub_zero {n : ℕ} (hn : 1 ≤ n) :
    bernoulliFun (2 * n) (1 / 2) - bernoulliFun (2 * n) 0 =
      2 * ((2 : ℝ) ^ (-(2 * (n : ℤ))) - 1) * (_root_.bernoulli (2 * n) : ℝ) := by
  rw [one_div, bernoulliFun_eval_half, bernoulliFun_eval_zero]
  have hpow : (2 : ℝ) / (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [pow_succ, ← mul_comm (2 : ℝ), div_eq_mul_inv, mul_inv, mul_inv_cancel_left₀ two_ne_zero]
  have hzpow : 2 * (2 : ℝ) ^ (-(2 * (n : ℤ))) = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg,
      show -((2 * n - 1 : ℕ) : ℤ) = 1 + -(2 * (n : ℤ)) by omega,
      zpow_add₀ two_ne_zero, zpow_one]
  linear_combination ((_root_.bernoulli (2 * n) : ℝ)) * (hpow - hzpow)

/-- Expression of the even Bernoulli number $B_{2n}$ ($n \ge 1$) via the half-point difference
$B_{2n}(1/2) - B_{2n}(0)$:
$B_{2n} = \frac{B_{2n}(1/2) - B_{2n}(0)}{2(2^{-2n} - 1)}$. -/
theorem bernoulli_two_mul_eq_bernoulliFun_half_sub_zero_div {n : ℕ} (hn : 1 ≤ n) :
    (_root_.bernoulli (2 * n) : ℝ) =
      (bernoulliFun (2 * n) (1 / 2) - bernoulliFun (2 * n) 0) /
        (2 * ((2 : ℝ) ^ (-(2 * (n : ℤ))) - 1)) := by
  have hlt : (2 : ℝ) ^ (-(2 * (n : ℤ))) < 1 := by
    simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : -(2 * (n : ℤ)) < 0)
  have hne : 2 * ((2 : ℝ) ^ (-(2 * (n : ℤ))) - 1) ≠ 0 := by linarith
  rw [bernoulliFun_two_mul_half_sub_zero hn, mul_div_cancel_left₀ _ hne]

private lemma bernoulliFun_odd_half_sub_zero {r : ℕ} (hr : 1 ≤ r) :
    bernoulliFun (2 * r + 1) (1 / 2) - bernoulliFun (2 * r + 1) 0 = 0 := by
  rw [one_div, bernoulliFun_eval_half_eq_zero, bernoulliFun_eval_zero,
    bernoulli_eq_zero_of_odd ⟨r, rfl⟩ (by omega), Rat.cast_zero, sub_zero]

private lemma mul_bernoulliFun_two_mul_half_sub_zero_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ n * (bernoulliFun (2 * n) (1 / 2) - bernoulliFun (2 * n) 0) := by
  have hlt : (2 : ℝ) ^ (-(2 * (n : ℤ))) < 1 := by
    simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : -(2 * (n : ℤ)) < 0)
  have hpos := mul_bernoulli_two_mul_pos hn
  have hrew : (-1 : ℝ) ^ n * (bernoulliFun (2 * n) (1 / 2) - bernoulliFun (2 * n) 0) =
      2 * (1 - (2 : ℝ) ^ (-(2 * (n : ℤ)))) *
        ((-1 : ℝ) ^ (n + 1) * (_root_.bernoulli (2 * n) : ℝ)) := by
    rw [bernoulliFun_two_mul_half_sub_zero hn, pow_succ]
    ring
  rw [hrew]
  exact mul_pos (by linarith) hpos

/-- Dilcher-specialized binomial convolution of absolute half-point Bernoulli differences: for
every $k \ge 1$,
$\sum_{j=0}^{k-1} \binom{2k+2}{2j+2} |(B_{2j+2}(1/2) - B_{2j+2}(0))
(B_{2k-2j}(1/2) - B_{2k-2j}(0))| = (-1)^k \cdot 4(2k + 1)(1 - 2^{-(2k+2)}) B_{2k+2}$. -/
theorem sum_choose_abs_bernoulliFun_half_sub_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k,
        ((2 * k + 2).choose (2 * j + 2) : ℝ) *
          |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
            (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)| =
      (-1 : ℝ) ^ k * 4 * (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
        (_root_.bernoulli (2 * k + 2) : ℝ) := by
  let d : ℕ → ℝ := fun m ↦ bernoulliFun m (1 / 2) - bernoulliFun m 0
  have hd0 : d 0 = 0 := by simp [d]
  have hd_odd : ∀ r : ℕ, 1 ≤ r → d (2 * r + 1) = 0 := fun r hr ↦ bernoulliFun_odd_half_sub_zero hr
  have habs : ∀ j ∈ Finset.range k,
      |d (2 * j + 2) * d (2 * k - 2 * j)| =
        (-1 : ℝ) ^ (k + 1) * (d (2 * j + 2) * d (2 * k - 2 * j)) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hp1 := mul_bernoulliFun_two_mul_half_sub_zero_pos (n := j + 1) (by omega)
    have hp2 := mul_bernoulliFun_two_mul_half_sub_zero_pos (n := k - j) (by omega)
    have hmul : 0 < (-1 : ℝ) ^ (k + 1) * (d (2 * j + 2) * d (2 * k - 2 * j)) := by
      have heq : ((-1 : ℝ) ^ (j + 1) * d (2 * (j + 1))) *
          ((-1 : ℝ) ^ (k - j) * d (2 * (k - j))) =
          (-1 : ℝ) ^ (k + 1) * (d (2 * j + 2) * d (2 * k - 2 * j)) := by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * (k - j) = 2 * k - 2 * j by omega,
          mul_mul_mul_comm, ← pow_add, show j + 1 + (k - j) = k + 1 by omega]
      rw [← heq]
      exact mul_pos hp1 hp2
    calc |d (2 * j + 2) * d (2 * k - 2 * j)|
      _ = |(-1 : ℝ) ^ (k + 1)| * |d (2 * j + 2) * d (2 * k - 2 * j)| := by simp
      _ = |(-1 : ℝ) ^ (k + 1) * (d (2 * j + 2) * d (2 * k - 2 * j))| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ (k + 1) * (d (2 * j + 2) * d (2 * k - 2 * j)) := abs_of_pos hmul
  have hsum_sign :
      ∑ j ∈ Finset.range k, ((2 * k + 2).choose (2 * j + 2) : ℝ) *
          |d (2 * j + 2) * d (2 * k - 2 * j)| =
        (-1 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range k,
          ((2 * k + 2).choose (2 * j + 2) : ℝ) * d (2 * j + 2) * d (2 * k + 2 - (2 * j + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [habs j hj, show 2 * k + 2 - (2 * j + 2) = 2 * k - 2 * j by omega]
    ring
  have hsum_full :
      ∑ j ∈ Finset.range k,
          ((2 * k + 2).choose (2 * j + 2) : ℝ) * d (2 * j + 2) * d (2 * k + 2 - (2 * j + 2)) =
        ∑ m ∈ Finset.range (2 * k + 3),
          ((2 * k + 2).choose m : ℝ) * d m * d (2 * k + 2 - m) := by
    rw [← Finset.sum_image (f := fun m ↦ ((2 * k + 2).choose m : ℝ) * d m * d (2 * k + 2 - m))
      (g := fun j ↦ 2 * j + 2) (fun a _ b _ (h : 2 * a + 2 = 2 * b + 2) ↦ by omega)]
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
    · rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · have hmlt : m < 2 * k + 3 := Finset.mem_range.mp hm
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rcases eq_or_ne r 0 with rfl | hr0
        · simp [hd0]
        · rcases eq_or_ne r (k + 1) with rfl | hrk
          · simp [show 2 * k + 2 - (k + 1 + (k + 1)) = 0 by omega, hd0]
          · exfalso
            exact hnot (Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      · rcases eq_or_ne r 0 with rfl | hr0
        · simp [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hd_odd k hk]
        · simp [hd_odd r (by omega)]
  have hn1 : 1 ≤ 2 * k + 2 := by omega
  have hhh := bernoulliFun_dilcher_convolution hn1 (1 / 2) (1 / 2)
  have hh0 := bernoulliFun_dilcher_convolution hn1 (1 / 2) 0
  have h0h := bernoulliFun_dilcher_convolution hn1 0 (1 / 2)
  have h00 := bernoulliFun_dilcher_convolution hn1 0 0
  have hexp :
      ∑ m ∈ Finset.range (2 * k + 3),
          ((2 * k + 2).choose m : ℝ) * d m * d (2 * k + 2 - m) =
        2 * (2 * (k : ℝ) + 1) *
          (bernoulliFun (2 * k + 2) (1 / 2) - bernoulliFun (2 * k + 2) 0) := by
    have hsplit : ∀ m ∈ Finset.range (2 * k + 3),
        ((2 * k + 2).choose m : ℝ) * d m * d (2 * k + 2 - m) =
          ((2 * k + 2).choose m : ℝ) * bernoulliFun m (1 / 2) *
              bernoulliFun (2 * k + 2 - m) (1 / 2) -
            ((2 * k + 2).choose m : ℝ) * bernoulliFun m (1 / 2) *
              bernoulliFun (2 * k + 2 - m) 0 -
            ((2 * k + 2).choose m : ℝ) * bernoulliFun m 0 *
              bernoulliFun (2 * k + 2 - m) (1 / 2) +
            ((2 * k + 2).choose m : ℝ) * bernoulliFun m 0 *
              bernoulliFun (2 * k + 2 - m) 0 := fun _ _ ↦ by dsimp only [d]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, show 2 * k + 3 = (2 * k + 2) + 1 by rfl, hhh, hh0, h0h, h00]
    simp only [show 2 * k + 2 - 1 = 2 * k + 1 by omega, add_halves, sub_self, mul_zero, zero_sub,
      add_zero, zero_add, bernoulliFun_endpoints_eq_of_ne_one (by omega : 2 * k + 2 ≠ 1)]
    have hodd_half : bernoulliFun (2 * k + 1) (1 / 2) = 0 := by
      rw [one_div, bernoulliFun_eval_half_eq_zero]
    have hodd_zero : bernoulliFun (2 * k + 1) 0 = 0 := by
      rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), Rat.cast_zero]
    rw [hodd_half, hodd_zero]
    push_cast
    ring
  change ∑ j ∈ Finset.range k,
      ((2 * k + 2).choose (2 * j + 2) : ℝ) * |d (2 * j + 2) * d (2 * k - 2 * j)| = _
  rw [hsum_sign, hsum_full, hexp, show 2 * k + 2 = 2 * (k + 1) by omega,
    bernoulliFun_two_mul_half_sub_zero (n := k + 1) (by omega)]
  rw [show -(2 * ((k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ) + 2) by push_cast; ring, pow_succ (-1 : ℝ) k]
  ring

/-- Unsigned form of `Bernoulli.sum_choose_abs_bernoulliFun_half_sub_zero` ($k \ge 1$) in terms of
$|B_{2k+2}|$:
$\sum_{j=0}^{k-1} \binom{2k+2}{2j+2} |(B_{2j+2}(1/2) - B_{2j+2}(0))
(B_{2k-2j}(1/2) - B_{2k-2j}(0))| = 4(2k + 1)(1 - 2^{-(2k+2)}) |B_{2k+2}|$. -/
theorem sum_choose_abs_bernoulliFun_half_sub_zero_eq_abs {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k,
        ((2 * k + 2).choose (2 * j + 2) : ℝ) *
          |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
            (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)| =
      4 * (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
        |(_root_.bernoulli (2 * k + 2) : ℝ)| := by
  rw [sum_choose_abs_bernoulliFun_half_sub_zero hk, show 2 * k + 2 = 2 * (k + 1) by omega,
    abs_bernoulli_two_mul_eq_mul (n := k + 1) (by omega), pow_succ (-1 : ℝ) (k + 1),
    pow_succ (-1 : ℝ) k]
  ring

end ZetaAndHalfDifference

section AbramowitzStegunBounds

/-- Strict lower bound $1 < \sum_{k=0}^\infty \frac{1}{k^{2n}}$ for even zeta values ($n \ge 1$). -/
theorem one_lt_tsum_one_div_nat_pow_even {n : ℕ} (hn : 1 ≤ n) :
    1 < ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) := by
  have hsum : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * n)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hle : ∑ k ∈ ({1, 2} : Finset ℕ), 1 / (k : ℝ) ^ (2 * n) ≤
      ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) :=
    hsum.sum_le_tsum ({1, 2} : Finset ℕ) fun _ _ ↦ by positivity
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hle
  have h2pos : (0 : ℝ) < 1 / ((2 : ℕ) : ℝ) ^ (2 * n) := by positivity
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * n) = 1 := by simp
  linarith

private lemma dyadic_block_sum_le (n j : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), 1 / (k : ℝ) ^ (2 * n) ≤
      ((2 : ℝ) ^ (1 - (2 * (n : ℤ)))) ^ j := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)),
      1 / (k : ℝ) ^ (2 * n) ≤ 1 / ((2 ^ j : ℕ) : ℝ) ^ (2 * n) := by
    intro k hk
    have hk_ge : 2 ^ j ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow_le : ((2 ^ j : ℕ) : ℝ) ^ (2 * n) ≤ (k : ℝ) ^ (2 * n) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk_ge) (2 * n)
    exact one_div_le_one_div_of_le (by positivity) hpow_le
  calc ∑ k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), 1 / (k : ℝ) ^ (2 * n)
    _ ≤ ∑ _k ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), 1 / ((2 ^ j : ℕ) : ℝ) ^ (2 * n) :=
        Finset.sum_le_sum hterm
    _ = ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ) ^ (2 * n)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ (1 - (2 * (n : ℤ)))) ^ j := by
        have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
          rw [pow_succ, Nat.mul_two, Nat.add_sub_cancel]
        have hr : (2 : ℝ) ^ (1 - (2 * (n : ℤ))) = 2 / (2 : ℝ) ^ (2 * n) := by
          rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one,
            show -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
            div_eq_mul_inv]
        rw [hsub, hr, div_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul,
          mul_comm j (2 * n)]
        ring

/-- Strict dyadic upper bound $\sum_{k=0}^\infty \frac{1}{k^{2n}} < \frac{1}{1 - 2^{1-2n}}$ for
even zeta values ($n \ge 1$). -/
theorem tsum_one_div_nat_pow_even_lt {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) < 1 / (1 - (2 : ℝ) ^ (1 - (2 * (n : ℤ)))) := by
  let f : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ (2 * n)
  let r : ℝ := (2 : ℝ) ^ (1 - (2 * (n : ℤ)))
  let δ : ℝ := 1 / (2 : ℝ) ^ (2 * n) - 1 / (3 : ℝ) ^ (2 * n)
  have hr_eq : r = 2 / (2 : ℝ) ^ (2 * n) := by
    dsimp only [r]
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one,
      show -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      div_eq_mul_inv]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_lt_one : r < 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ one_le_two (by omega)
    rw [hr_eq, div_lt_one (by positivity)]
    linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h23 : (2 : ℝ) ^ (2 * n) < (3 : ℝ) ^ (2 * n) :=
      pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) h23)
  have hdyadic : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico 1 (2 ^ (m + 2)), f k ≤ (∑ j ∈ Finset.range (m + 2), r ^ j) - δ := by
    intro m
    induction m with
    | zero =>
      have hIco : Finset.Ico 1 (2 ^ 2) = ({1, 2, 3} : Finset ℕ) := by decide
      rw [Nat.zero_add, hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [f, δ]
      rw [pow_zero, pow_one, hr_eq]
      simp only [Nat.cast_one, Nat.cast_ofNat, one_pow, div_one]
      ring_nf
      exact le_rfl
    | succ m ih =>
      have hsplit := Finset.sum_Ico_consecutive f (Nat.one_le_two_pow (n := m + 2))
        (Nat.pow_le_pow_right (by positivity) (Nat.le_succ (m + 2)))
      rw [show m + 1 + 2 = (m + 2) + 1 by omega]
      rw [← hsplit, Finset.sum_range_succ]
      have hblk := dyadic_block_sum_le n (m + 2)
      linarith
  have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, r ^ j ≤ 1 / (1 - r) := by
    intro M
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt_one
    rw [le_div_iff₀ h1mr]
    have hmul := geom_sum_mul_neg r M
    have hrM : 0 ≤ r ^ M := pow_nonneg hr_pos.le M
    linarith
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ 1 / (1 - r) - δ := by
    intro N
    have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun _ ↦ by dsimp only [f]; positivity
    have hN_lt : N ≤ 2 ^ (N + 2) := le_trans (Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by positivity) (by omega))
    have hsub_range : ∑ k ∈ Finset.range N, f k ≤ ∑ k ∈ Finset.range (2 ^ (N + 2)), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_lt) fun k _ _ ↦ hf_nonneg k
    have hf0 : f 0 = 0 := by simp [f, zero_pow (by omega : 2 * n ≠ 0)]
    have hIco01 : Finset.Ico 0 1 = ({0} : Finset ℕ) := by decide
    have hrange_eq : ∑ k ∈ Finset.range (2 ^ (N + 2)), f k =
        ∑ k ∈ Finset.Ico 1 (2 ^ (N + 2)), f k := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive f (Nat.zero_le 1) (Nat.one_le_two_pow (n := N + 2)),
        hIco01, Finset.sum_singleton, hf0, zero_add]
    exact le_trans hsub_range
      (hrange_eq.le.trans ((hdyadic N).trans (sub_le_sub_right (hgeom (N + 2)) δ)))
  have htsum_le : (∑' k : ℕ, f k) ≤ 1 / (1 - r) - δ :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ by dsimp only [f]; positivity) hpartial
  linarith

/-- Strict lower Abramowitz–Stegun zeta bound for even Bernoulli numbers ($n \ge 1$):
$\frac{2(2n)!}{(2\pi)^{2n}} < |B_{2n}|$. -/
theorem two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) < |(_root_.bernoulli (2 * n) : ℝ)| := by
  rw [abs_bernoulli_two_mul_eq_zeta hn]
  exact lt_mul_of_one_lt_right (by positivity) (one_lt_tsum_one_div_nat_pow_even hn)

/-- Strict upper Abramowitz–Stegun zeta bound for even Bernoulli numbers ($n \ge 1$):
$|B_{2n}| < \frac{2(2n)!}{(2\pi)^{2n}(1 - 2^{1-2n})}$. -/
theorem abs_bernoulli_lt_two_mul_factorial_div_two_pi_pow_mul {n : ℕ} (hn : 1 ≤ n) :
    |(_root_.bernoulli (2 * n) : ℝ)| <
      2 * ((2 * n)! : ℝ) / ((2 * Real.pi) ^ (2 * n) * (1 - (2 : ℝ) ^ (1 - (2 * (n : ℤ))))) := by
  calc |(_root_.bernoulli (2 * n) : ℝ)|
    _ = 2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) :=
        abs_bernoulli_two_mul_eq_zeta hn
    _ < 2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) *
          (1 / (1 - (2 : ℝ) ^ (1 - (2 * (n : ℤ))))) :=
        mul_lt_mul_of_pos_left (tsum_one_div_nat_pow_even_lt hn) (by positivity)
    _ = 2 * ((2 * n)! : ℝ) /
          ((2 * Real.pi) ^ (2 * n) * (1 - (2 : ℝ) ^ (1 - (2 * (n : ℤ))))) := by
        rw [mul_one_div, div_div]

/-- Sharpness of the hypothesis $1 \le n$ in
`Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli`: at $n = 0$,
$|B_0| = 1 < 2 = \frac{2 \cdot 0!}{(2\pi)^0}$. -/
theorem abs_bernoulli_zero_lt_two :
    |(_root_.bernoulli 0 : ℝ)| < 2 * (0! : ℝ) / (2 * Real.pi) ^ 0 := by
  norm_num

/-- Explicit $n = 1$ benchmark check of the two-sided Abramowitz–Stegun bounds at $B_2 = 1/6$:
$|B_2| = \frac{1}{6}$ and $\frac{1}{\pi^2} < \frac{1}{6} < \frac{2}{\pi^2}$. -/
theorem abs_bernoulli_two_bounds_witness :
    |(_root_.bernoulli 2 : ℝ)| = 1 / 6 ∧
      1 / Real.pi ^ 2 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < 2 / Real.pi ^ 2 := by
  have habs : |(_root_.bernoulli 2 : ℝ)| = 1 / 6 := by norm_num [bernoulli_two]
  have hlo := two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli (n := 1) le_rfl
  have hhi := abs_bernoulli_lt_two_mul_factorial_div_two_pi_pow_mul (n := 1) le_rfl
  simp only [Nat.mul_one, habs] at hlo hhi
  have hlo_eq : 2 * (2! : ℝ) / (2 * Real.pi) ^ 2 = 1 / Real.pi ^ 2 := by
    rw [Nat.factorial_two]
    field_simp [Real.pi_ne_zero]
    ring
  have hhi_eq : 2 * (2! : ℝ) /
      ((2 * Real.pi) ^ 2 * (1 - (2 : ℝ) ^ (1 - (2 * (1 : ℤ))))) = 2 / Real.pi ^ 2 := by
    rw [Nat.factorial_two, show (1 : ℤ) - 2 * (1 : ℤ) = -1 by norm_num, zpow_neg_one,
      Nat.cast_ofNat]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨habs, hlo_eq ▸ hlo, hhi_eq ▸ hhi⟩

end AbramowitzStegunBounds

section SievedEvenZeta

/-- The sieved even zeta series $S_N(r) := (1 - N^{-2r}) \sum_{d=0}^\infty \frac{1}{d^{2r}}$
for $N, r \in \mathbb{N}$. -/
noncomputable def sievedEvenZeta (N r : ℕ) : ℝ :=
  (1 - (N : ℝ) ^ (-(2 * (r : ℤ)))) * ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * r)

/-- Definitional formula for `Bernoulli.sievedEvenZeta`. -/
theorem sievedEvenZeta_def (N r : ℕ) :
    sievedEvenZeta N r =
      (1 - (N : ℝ) ^ (-(2 * (r : ℤ)))) * ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * r) := rfl

@[simp, grind =]
theorem sievedEvenZeta_one_left (r : ℕ) : sievedEvenZeta 1 r = 0 := by
  simp [sievedEvenZeta]

@[simp, grind =]
theorem sievedEvenZeta_zero_right (N : ℕ) : sievedEvenZeta N 0 = 0 := by
  simp [sievedEvenZeta]

/-- Strict positivity of `Bernoulli.sievedEvenZeta N r` whenever $N \ge 2$ and $r \ge 1$. -/
theorem sievedEvenZeta_pos {N r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) :
    0 < sievedEvenZeta N r := by
  rw [sievedEvenZeta_def]
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hzpow : (N : ℝ) ^ (-(2 * (r : ℤ))) < 1 := by
    simpa using zpow_lt_zpow_right₀ hN_gt (by omega : -(2 * (r : ℤ)) < 0)
  have htsum : 0 < ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * r) :=
    lt_trans zero_lt_one (one_lt_tsum_one_div_nat_pow_even hr)
  exact mul_pos (sub_pos.mpr hzpow) htsum

/-- Series representation of `Bernoulli.sievedEvenZeta N r` ($N \ge 1$, $r \ge 1$) by sieving out
multiples of $N$: $\sum_{N \nmid d} \frac{1}{d^{2r}} = (1 - N^{-2r}) \zeta(2r)$. -/
theorem hasSum_sievedEvenZeta {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    HasSum (fun d : ℕ ↦ if N ∣ d then (0 : ℝ) else 1 / (d : ℝ) ^ (2 * r))
      (sievedEvenZeta N r) := by
  let f : ℕ → ℝ := fun d ↦ 1 / (d : ℝ) ^ (2 * r)
  let f_div : ℕ → ℝ := fun d ↦ if N ∣ d then 1 / (d : ℝ) ^ (2 * r) else 0
  have hf : HasSum f (∑' d : ℕ, f d) :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * r)).hasSum
  have hNz : (N : ℝ) ^ (-(2 * (r : ℤ))) = 1 / (N : ℝ) ^ (2 * r) := by
    rw [show -(2 * (r : ℤ)) = -((2 * r : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  have h_mult : HasSum (f_div ∘ fun m : ℕ ↦ N * m)
      ((N : ℝ) ^ (-(2 * (r : ℤ))) * ∑' m : ℕ, f m) := by
    refine (hf.mul_left ((N : ℝ) ^ (-(2 * (r : ℤ))))).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, f_div, f, dvd_mul_right, ↓reduceIte, Nat.cast_mul, mul_pow,
      hNz]
    ring
  have hf_div : HasSum f_div ((N : ℝ) ^ (-(2 * (r : ℤ))) * ∑' d : ℕ, f d) := by
    refine ((mul_right_injective₀ (by omega : N ≠ 0)).hasSum_iff ?_).mp h_mult
    intro d hd
    have hndvd : ¬ N ∣ d := fun ⟨m, hm⟩ ↦ hd ⟨m, hm.symm⟩
    simp [f_div, hndvd]
  have hsub := hf.sub hf_div
  rw [sievedEvenZeta_def, show (1 - (N : ℝ) ^ (-(2 * (r : ℤ)))) * ∑' d : ℕ, f d =
    (∑' d : ℕ, f d) - (N : ℝ) ^ (-(2 * (r : ℤ))) * ∑' d : ℕ, f d by ring]
  refine hsub.congr_fun fun d ↦ ?_
  by_cases hd : N ∣ d <;> simp [f, f_div, hd]

/-- Topological-sum (`tsum`) formula for `Bernoulli.sievedEvenZeta N r` ($N \ge 1$, $r \ge 1$). -/
theorem sievedEvenZeta_eq_tsum {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    sievedEvenZeta N r = ∑' d : ℕ, if N ∣ d then (0 : ℝ) else 1 / (d : ℝ) ^ (2 * r) :=
  (hasSum_sievedEvenZeta hN hr).tsum_eq.symm

/-- Bridge between $(N^{2r} - 1) |B_{2r}| / (2r)!$ and `Bernoulli.sievedEvenZeta N r`
for $N \ge 1$ and $r \ge 1$. -/
theorem pow_sub_one_mul_abs_bernoulli_div_factorial {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ((N : ℝ) ^ (2 * r) - 1) * (|(_root_.bernoulli (2 * r) : ℝ)| / ((2 * r)! : ℝ)) =
      2 * (N : ℝ) ^ (2 * r) / (2 * Real.pi) ^ (2 * r) * sievedEvenZeta N r := by
  have hfac : ((2 * r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_ne : (N : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hN_mul : (N : ℝ) ^ (2 * r) * (1 - (N : ℝ) ^ (-(2 * (r : ℤ)))) = (N : ℝ) ^ (2 * r) - 1 := by
    rw [show -(2 * (r : ℤ)) = -((2 * r : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mul_sub, mul_one, mul_inv_cancel₀ hN_ne]
  rw [← hN_mul, abs_bernoulli_two_mul_eq_zeta hr, sievedEvenZeta_def]
  field_simp [hfac]

/-- Strict log-convexity of the sieved even zeta series: for every $N \ge 2$ and $r \ge 2$,
$S_N(r)^2 < S_N(r - 1) S_N(r + 1)$. -/
theorem sievedEvenZeta_sq_lt {N r : ℕ} (hN : 2 ≤ N) (hr : 2 ≤ r) :
    sievedEvenZeta N r ^ 2 < sievedEvenZeta N (r - 1) * sievedEvenZeta N (r + 1) := by
  have hS2_pos : 0 < sievedEvenZeta N (r + 1) := sievedEvenZeta_pos hN (by omega)
  let t : ℝ := sievedEvenZeta N r / sievedEvenZeta N (r + 1)
  let g : ℕ → ℝ := fun d ↦
    if N ∣ d then 0 else (1 / (d : ℝ) ^ (r - 1) - t * (1 / (d : ℝ) ^ (r + 1))) ^ 2
  have hg_sum : HasSum g
      (sievedEvenZeta N (r - 1) - 2 * t * sievedEvenZeta N r +
        t ^ 2 * sievedEvenZeta N (r + 1)) := by
    have h0 := hasSum_sievedEvenZeta (N := N) (r := r - 1) (by omega) (by omega)
    have h1 := (hasSum_sievedEvenZeta (N := N) (r := r) (by omega) (by omega)).mul_left (2 * t)
    have h2 :=
      (hasSum_sievedEvenZeta (N := N) (r := r + 1) (by omega) (by omega)).mul_left (t ^ 2)
    refine ((h0.sub h1).add h2).congr_fun fun d ↦ ?_
    by_cases hd : N ∣ d
    · simp [g, hd]
    · simp only [g, hd, ↓reduceIte]
      have hp0 : ((d : ℝ) ^ (r - 1))⁻¹ ^ 2 = ((d : ℝ) ^ (2 * (r - 1)))⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm]
      have hp1 : ((d : ℝ) ^ (r - 1))⁻¹ * ((d : ℝ) ^ (r + 1))⁻¹ = ((d : ℝ) ^ (2 * r))⁻¹ := by
        rw [← mul_inv, ← pow_add, show r - 1 + (r + 1) = 2 * r by omega]
      have hp2 : ((d : ℝ) ^ (r + 1))⁻¹ ^ 2 = ((d : ℝ) ^ (2 * (r + 1)))⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm]
      calc (1 / (d : ℝ) ^ (r - 1) - t * (1 / (d : ℝ) ^ (r + 1))) ^ 2
        _ = ((d : ℝ) ^ (r - 1))⁻¹ ^ 2 - 2 * t * (((d : ℝ) ^ (r - 1))⁻¹ * ((d : ℝ) ^ (r + 1))⁻¹) +
              t ^ 2 * ((d : ℝ) ^ (r + 1))⁻¹ ^ 2 := by simp only [one_div]; ring
        _ = 1 / (d : ℝ) ^ (2 * (r - 1)) - 2 * t * (1 / (d : ℝ) ^ (2 * r)) +
              t ^ 2 * (1 / (d : ℝ) ^ (2 * (r + 1))) := by
            rw [hp0, hp1, hp2]; simp only [one_div]
  have hpair_pos : 0 < g 1 + g (N + 1) := by
    have hnd1 : ¬ N ∣ 1 := fun h ↦ by have := Nat.le_of_dvd zero_lt_one h; omega
    have hndN1 : ¬ N ∣ N + 1 := fun h ↦ hnd1 ((Nat.dvd_add_right (dvd_refl N)).mp h)
    simp only [g, hnd1, hndN1, ↓reduceIte, Nat.cast_one, one_pow, div_one, mul_one]
    by_contra hle
    push Not at hle
    have hsq1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (1 / ((N + 1 : ℕ) : ℝ) ^ (r - 1) -
        t * (1 / ((N + 1 : ℕ) : ℝ) ^ (r + 1))) ^ 2 := sq_nonneg _
    have ht1 : t = 1 := by
      have h0 : (1 - t) ^ 2 = 0 := le_antisymm (by linarith) hsq1
      linarith [sq_eq_zero_iff.mp h0]
    have h0' : (1 / ((N + 1 : ℕ) : ℝ) ^ (r - 1) -
        t * (1 / ((N + 1 : ℕ) : ℝ) ^ (r + 1))) ^ 2 = 0 := le_antisymm (by linarith) hsq2
    have heq := sq_eq_zero_iff.mp h0'
    rw [ht1, one_mul, sub_eq_zero] at heq
    have hpow_lt : ((N + 1 : ℕ) : ℝ) ^ (r - 1) < ((N + 1 : ℕ) : ℝ) ^ (r + 1) :=
      pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < N + 1)) (by omega)
    have hinv_gt : 1 / ((N + 1 : ℕ) : ℝ) ^ (r + 1) < 1 / ((N + 1 : ℕ) : ℝ) ^ (r - 1) :=
      one_div_lt_one_div_of_lt (by positivity) hpow_lt
    linarith
  have hg_le : g 1 + g (N + 1) ≤ ∑' d : ℕ, g d := by
    have hsum_pair : ∑ d ∈ ({1, N + 1} : Finset ℕ), g d = g 1 + g (N + 1) :=
      Finset.sum_pair (by omega)
    rw [← hsum_pair]
    exact hg_sum.summable.sum_le_tsum ({1, N + 1} : Finset ℕ) fun d _ ↦ by
      by_cases hd : N ∣ d <;> simp [g, hd, sq_nonneg]
  have hval : sievedEvenZeta N (r - 1) - 2 * t * sievedEvenZeta N r +
      t ^ 2 * sievedEvenZeta N (r + 1) =
      (sievedEvenZeta N (r - 1) * sievedEvenZeta N (r + 1) - sievedEvenZeta N r ^ 2) /
        sievedEvenZeta N (r + 1) := by
    dsimp only [t]
    field_simp [hS2_pos.ne']
    ring
  have hdiv_pos : 0 <
      (sievedEvenZeta N (r - 1) * sievedEvenZeta N (r + 1) - sievedEvenZeta N r ^ 2) /
        sievedEvenZeta N (r + 1) := by
    rw [← hval, ← hg_sum.tsum_eq]
    exact lt_of_lt_of_le hpair_pos hg_le
  have hnum_pos : 0 <
      sievedEvenZeta N (r - 1) * sievedEvenZeta N (r + 1) - sievedEvenZeta N r ^ 2 :=
    (div_pos_iff_of_pos_right hS2_pos).mp hdiv_pos
  linarith

/-- Strict monotonicity of consecutive sieved-zeta ratios: for $N \ge 2$ and $1 \le a < b$,
$\frac{S_N(a + 1)}{S_N(a)} < \frac{S_N(b + 1)}{S_N(b)}$. -/
theorem sievedEvenZeta_div_lt {N a b : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a < b) :
    sievedEvenZeta N (a + 1) / sievedEvenZeta N a <
      sievedEvenZeta N (b + 1) / sievedEvenZeta N b := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      sievedEvenZeta N (m + 1) / sievedEvenZeta N m <
        sievedEvenZeta N (m + 2) / sievedEvenZeta N (m + 1) := by
    intro m hm
    rw [div_lt_div_iff₀ (sievedEvenZeta_pos hN hm) (sievedEvenZeta_pos hN (by omega))]
    have hsq := sievedEvenZeta_sq_lt (N := N) (r := m + 1) hN (by omega)
    simp only [Nat.add_sub_cancel] at hsq
    linarith
  refine Nat.le_induction (hstep a ha) (fun m hm ih ↦ ?_) b (Nat.succ_le_of_lt hab)
  exact lt_trans ih (hstep m (by omega))

/-- Strict decrease of symmetric sieved-zeta products toward the middle: for $N \ge 2$, $1 \le j$,
and $2j \le k - 1$, $S_N(j + 1) S_N(k - j) < S_N(j) S_N(k - j + 1)$. -/
theorem sievedEvenZeta_mul_lt {N k j : ℕ} (hN : 2 ≤ N) (hj1 : 1 ≤ j) (hjk : 2 * j ≤ k - 1) :
    sievedEvenZeta N (j + 1) * sievedEvenZeta N (k - j) <
      sievedEvenZeta N j * sievedEvenZeta N (k - j + 1) := by
  have hdiv := sievedEvenZeta_div_lt (N := N) (a := j) (b := k - j) hN hj1 (by omega)
  rw [div_lt_div_iff₀ (sievedEvenZeta_pos hN hj1) (sievedEvenZeta_pos hN (by omega))] at hdiv
  linarith

end SievedEvenZeta

end Bernoulli
