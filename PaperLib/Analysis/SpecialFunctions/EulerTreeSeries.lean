module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.LambertWSeries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Euler Tree Series, Boundary Summability, and Borel–Tanner Kummer Expansions

This module develops the algebraic and analytic theory of Euler's generalized tree power series
$\sum_{n=0}^{\infty} \frac{\alpha (\alpha + n)^{n-1}}{n!} x^n = e^{-\alpha W_0(-x)}$ (with $n = 0$
term $1$), its weighted companion
$\sum_{n=0}^{\infty} \frac{(\alpha + n)^n}{n!} x^n = \frac{e^{-\alpha W_0(-x)}}{1 + W_0(-x)}$,
their specializations along $x = u e^{-u}$ and monotone boundary limits as $u \uparrow 1^{-}$, and
the real and complex Borel–Tanner partial-fraction expansions of Kummer's confluent hypergeometric
function ${}_1F_1(1; \sigma - X + 1; -X)$:

1. **Symmetric Abel–Euler exponential convolution (`EulerTree.eulerTreeRingCoeff`)**: over any
   commutative ring $R$, $E_0(\alpha) = 1$, $E_n(\alpha) = \alpha (\alpha + n)^{n-1}$ ($n \ge 1$)
   satisfies $\sum_{k=0}^{n} \binom{n}{k} E_k(\alpha) E_{n-k}(\beta) = E_n(\alpha + \beta)$ and
   $\sum_{k=0}^{n} \binom{n}{k} E_k(\alpha) (n - k)^{n-k} = (\alpha + n)^n$.
2. **Analytic Euler tree and weighted factorial-power series**: norm bounds on $|x| < e^{-1}$,
   Cauchy-product additivity and continuity in $\alpha$, $\mathbb{Q}$-dense evaluation to
   $\exp(-\alpha W_0(-x))$, and evaluation of $\sum_{n=0}^{\infty} \frac{(\alpha + n)^n}{n!} x^n$.
3. **Euler specialization $u e^{-u}$, boundary limit $u \uparrow 1^{-}$, and $n = 0$ sharpness**:
   closed-form sums on $[0, 1)$, boundary convergence at $e^{-1}$ for $\alpha \ge 0$, Borel–Tanner
   normalization, $\mathbb{Z}$-exponent sum $\sigma^{-1}$, and $\mathbb{N}$-truncation sharpness.
4. **Borel–Tanner Kummer–pole expansion**: dominated-convergence proof on $\mathrm{Re}(X) < \sigma$
   ($\sigma > 0$) of $\sum_{n=0}^{\infty} \frac{(\sigma + n)^n}{n!}
   \frac{e^{-(\sigma + n)}}{\sigma + n - X} = (\sigma - X)^{-1} M(1, \sigma - X + 1, -X)$ and its
   real corollary for $X < \sigma$.

## Main declarations

* `EulerTree.eulerTreeRingCoeff`, `EulerTree.eulerTreeRingCoeff_def`,
  `EulerTree.map_eulerTreeRingCoeff`, `EulerTree.sum_choose_mul_eulerTreeRingCoeff`,
  `EulerTree.sum_choose_mul_eulerTreeRingCoeff_mul_pow`.
* `Real.eulerTreeCoeff`, `Real.eulerTreeTerm`, `Real.eulerTreeCoeff_eq_div_add_mul`,
  `Real.norm_eulerTreeTerm_le`, `Real.summable_norm_eulerTreeTerm`, `Real.summable_eulerTreeTerm`,
  `Real.tsum_eulerTreeTerm_add`, `Real.tsum_eulerTreeTerm_one`, `Real.hasSum_eulerTreeTerm`,
  `Real.tsum_eulerTreeTerm`.
* `Real.hasSum_pow_div_factorial_mul_pow`, `Real.summable_pow_add_div_factorial_mul_pow`,
  `Real.hasSum_pow_add_div_factorial_mul_pow`, `Real.tsum_pow_add_div_factorial_mul_pow`.
* `Real.abs_mul_exp_neg_lt_exp_neg_one`, `Real.abs_mul_exp_neg_le_exp_neg_one`,
  `Real.neg_lambertW_neg_mul_exp_neg`, `Real.hasSum_eulerTreeTerm_mul_exp_neg`,
  `Real.hasSum_pow_add_div_factorial_mul_exp_neg`, `Real.hasSum_borelTanner_partition_of_unity`.
* `Real.summable_eulerTreeTerm_exp_neg_one`, `Real.hasSum_eulerTreeTerm_exp_neg_one`,
  `Real.hasSum_eulerTreeCoeff_mul_exp_neg`, `Real.hasSum_div_add_mul_exp_neg`,
  `Real.hasSum_zpow_sub_one_div_factorial_mul_exp_neg`,
  `Real.hasSum_nat_pow_sub_one_div_factorial_mul_exp_neg`,
  `Real.tsum_nat_pow_sub_one_div_factorial_mul_exp_neg_ne_inv`,
  `Real.tsum_naive_eulerTreeTerm_exp_neg_one_ne_exp`.
* `Complex.inv_mul_kummerM_one_eq_euler_integral`, `Complex.integral_cpow_mul_one_sub_mul_exp_neg`,
  `Complex.hasSum_borelTanner_div_sub_eq_kummerM`, `Complex.tsum_borelTanner_div_sub_eq_kummerM`,
  `Real.hasSum_borelTanner_div_sub_eq_kummerM`, `Real.tsum_borelTanner_div_sub_eq_kummerM`,
  `Real.summable_borelTanner_div_sub`.

## References

* Fabrice Guillemin, *On the number of departures from the $M/M/\infty$ queue in a finite time
  interval*, arXiv:2208.05166 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Topology

/-! ### 1. Symmetric Abel–Euler exponential convolution over commutative rings -/

namespace EulerTree

section RingConvolution

/-- Ring-level Euler–Abel tree sequence over a commutative ring $R$: equal to $1$ at $n = 0$ and
$\alpha (\alpha + n)^{n-1}$ for $n \ge 1$. -/
def eulerTreeRingCoeff {R : Type*} [CommRing R] (α : R) (n : ℕ) : R :=
  if n = 0 then 1 else α * (α + (n : R)) ^ (n - 1)

/-- Definitional unfolding of `eulerTreeRingCoeff`. -/
theorem eulerTreeRingCoeff_def {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    eulerTreeRingCoeff α n = if n = 0 then 1 else α * (α + (n : R)) ^ (n - 1) := by rfl

@[simp, grind =] theorem eulerTreeRingCoeff_zero {R : Type*} [CommRing R] (α : R) :
    eulerTreeRingCoeff α 0 = 1 := by simp [eulerTreeRingCoeff_def]

theorem eulerTreeRingCoeff_of_ne_zero {R : Type*} [CommRing R] (α : R) {n : ℕ} (hn : n ≠ 0) :
    eulerTreeRingCoeff α n = α * (α + (n : R)) ^ (n - 1) := by
  rw [eulerTreeRingCoeff_def, ite_eq_right hn]

theorem eulerTreeRingCoeff_of_pos {R : Type*} [CommRing R] (α : R) {n : ℕ} (hn : 0 < n) :
    eulerTreeRingCoeff α n = α * (α + (n : R)) ^ (n - 1) := eulerTreeRingCoeff_of_ne_zero α hn.ne'

/-- Successor formula `eulerTreeRingCoeff α (n + 1) = α * (α + (n + 1)) ^ n`. -/
theorem eulerTreeRingCoeff_succ {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    eulerTreeRingCoeff α (n + 1) = α * (α + ((n : R) + 1)) ^ n := by
  rw [eulerTreeRingCoeff_of_ne_zero α (Nat.add_one_ne_zero n), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]

@[simp, grind =] theorem eulerTreeRingCoeff_one {R : Type*} [CommRing R] (α : R) :
    eulerTreeRingCoeff α 1 = α := by rw [eulerTreeRingCoeff_of_ne_zero α one_ne_zero]; simp

@[simp, grind =] theorem eulerTreeRingCoeff_zero_left_succ {R : Type*} [CommRing R] (n : ℕ) :
    eulerTreeRingCoeff (0 : R) (n + 1) = 0 := by
  rw [eulerTreeRingCoeff_of_ne_zero 0 (Nat.add_one_ne_zero n), zero_mul]

/-- Ring homomorphisms preserve `eulerTreeRingCoeff`. -/
theorem map_eulerTreeRingCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α : R)
    (n : ℕ) : f (eulerTreeRingCoeff α n) = eulerTreeRingCoeff (f α) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eulerTreeRingCoeff_of_ne_zero _ (Nat.add_one_ne_zero m),
      eulerTreeRingCoeff_of_ne_zero _ (Nat.add_one_ne_zero m)]; simp

private lemma range_succ_eq_insert_icc (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext k; simp only [mem_range, mem_insert, mem_Icc]; omega

private lemma icc_one_succ_eq_insert (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
  ext k; simp only [mem_Icc, mem_insert]; omega

private lemma choose_succ_mul_sub_nat {m k : ℕ} (hk : k ≤ m) :
    (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
  rw [← Nat.choose_symm (by omega : k ≤ m + 1), ← Nat.choose_symm hk,
    show m + 1 - k = (m - k) + 1 by omega, mul_comm ((m + 1).choose _)]
  linarith [Nat.add_one_mul_choose_eq m (m - k)]

/-- **Mixed Abel–Euler binomial identity**: over any commutative ring $R$, for all $\alpha \in R$
and $n \in \mathbb{N}$,
$\sum_{k=0}^{n} \binom{n}{k} E_k(\alpha) (n - k)^{n-k} = (\alpha + n)^n$. -/
theorem sum_choose_mul_eulerTreeRingCoeff_mul_pow {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * eulerTreeRingCoeff α k * ((n - k : ℕ) : R) ^ (n - k) =
      (α + (n : R)) ^ n := by
  have h := abel_binomial n α 0 1
  simp only [add_zero, mul_one, zero_add] at h
  rw [range_succ_eq_insert_icc, sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one,
    eulerTreeRingCoeff_zero, mul_one, one_mul, Nat.sub_zero, h]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [eulerTreeRingCoeff_of_ne_zero α (by have := (mem_Icc.mp hk).1; omega)]; ring

/-- **Symmetric Abel–Euler exponential convolution**: over any commutative ring $R$, for all
$\alpha, \beta \in R$ and $n \in \mathbb{N}$,
$\sum_{k=0}^{n} \binom{n}{k} E_k(\alpha) E_{n-k}(\beta) = E_n(\alpha + \beta)$. -/
theorem sum_choose_mul_eulerTreeRingCoeff {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * eulerTreeRingCoeff α k * eulerTreeRingCoeff β (n - k) =
      eulerTreeRingCoeff (α + β) n := by
  rcases n with _ | m
  · simp
  · have hab1 := abel_binomial (m + 1) α β 1
    have hab2 := abel_binomial m α (β + 1) 1
    simp only [mul_one] at hab1 hab2
    rw [icc_one_succ_eq_insert m, sum_insert (by simp)] at hab1
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, add_zero,
      pow_zero, mul_one, Nat.add_sub_cancel] at hab1
    have hsplit : ∀ k ∈ Icc 1 m,
        ((m + 1).choose k : R) * α * (α + (k : R)) ^ (k - 1) *
          (β + ((m + 1 - k : ℕ) : R)) ^ (m + 1 - k) =
        ((m + 1).choose k : R) * eulerTreeRingCoeff α k * eulerTreeRingCoeff β (m + 1 - k) +
          ((m + 1 : ℕ) : R) * ((m.choose k : R) * α * (α + (k : R)) ^ (k - 1) *
            (β + 1 + ((m - k : ℕ) : R)) ^ (m - k)) := by
      intro k hk
      have ⟨hk1, hkm⟩ := mem_Icc.mp hk
      have hsub1 : m + 1 - k = (m - k) + 1 := by omega
      rw [eulerTreeRingCoeff_of_ne_zero α (by omega), eulerTreeRingCoeff_of_ne_zero β (by omega)]
      have hch : ((m + 1).choose k : R) * ((m + 1 - k : ℕ) : R) =
          ((m + 1 : ℕ) : R) * (m.choose k : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, choose_succ_mul_sub_nat hkm]
      have hpow : (β + ((m + 1 - k : ℕ) : R)) ^ (m + 1 - k) =
          (β + ((m + 1 - k : ℕ) : R)) * (β + ((m + 1 - k : ℕ) : R)) ^ (m - k) := by
        rw [hsub1, pow_succ']
      have hcast_sub : β + ((m + 1 - k : ℕ) : R) = β + 1 + ((m - k : ℕ) : R) := by
        rw [hsub1, Nat.cast_add, Nat.cast_one]; ring
      rw [show m + 1 - k - 1 = m - k by omega, hpow]
      calc ((m + 1).choose k : R) * α * (α + (k : R)) ^ (k - 1) *
            ((β + ((m + 1 - k : ℕ) : R)) * (β + ((m + 1 - k : ℕ) : R)) ^ (m - k))
          = ((m + 1).choose k : R) * (α * (α + (k : R)) ^ (k - 1)) *
              (β * (β + ((m + 1 - k : ℕ) : R)) ^ (m - k)) +
            (((m + 1).choose k : R) * ((m + 1 - k : ℕ) : R)) *
              (α * (α + (k : R)) ^ (k - 1) * (β + ((m + 1 - k : ℕ) : R)) ^ (m - k)) := by ring
        _ = _ := by rw [hch, hcast_sub]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, show ∑ k ∈ Icc 1 m,
        (m.choose k : R) * α * (α + (k : R)) ^ (k - 1) *
          (β + 1 + ((m - k : ℕ) : R)) ^ (m - k) =
        (α + (β + 1) + (m : R)) ^ m - (β + 1 + (m : R)) ^ m by linear_combination -hab2] at hab1
    rw [range_succ_eq_insert_icc (m + 1), sum_insert (by simp), icc_one_succ_eq_insert m,
      sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, eulerTreeRingCoeff_zero, mul_one, one_mul,
      Nat.sub_zero, Nat.choose_self, Nat.sub_self]
    rw [eulerTreeRingCoeff_of_ne_zero β (Nat.add_one_ne_zero m),
      eulerTreeRingCoeff_of_ne_zero α (Nat.add_one_ne_zero m),
      eulerTreeRingCoeff_of_ne_zero (α + β) (Nat.add_one_ne_zero m), Nat.add_sub_cancel]
    have hcastN : ((m + 1 : ℕ) : R) = (m : R) + 1 := by push_cast; rfl
    rw [show (α + β + ((m + 1 : ℕ) : R)) ^ (m + 1) =
          (α + β + ((m + 1 : ℕ) : R)) * (α + (β + 1) + (m : R)) ^ m by
          rw [pow_succ', hcastN]; congr 2; ring,
      show (β + ((m + 1 : ℕ) : R)) ^ (m + 1) =
          (β + ((m + 1 : ℕ) : R)) * (β + 1 + (m : R)) ^ m by rw [pow_succ', hcastN]; congr 2; ring,
      show (α + (β + 1) + (m : R)) ^ m = (α + β + ((m + 1 : ℕ) : R)) ^ m by
        rw [hcastN]; congr 1; ring,
      show (β + 1 + (m : R)) ^ m = (β + ((m + 1 : ℕ) : R)) ^ m by rw [hcastN]; congr 1; ring]
      at hab1
    linear_combination -hab1

end RingConvolution

end EulerTree

/-! ### 2. Analytic Euler tree series and weighted factorial-power series -/

namespace Real

open EulerTree

noncomputable section

section EulerTreeSeries

/-- The $n$-th Maclaurin coefficient of Euler's exponential tree series $e^{-\alpha W_0(-x)}$:
$1$ at $n = 0$ and $\alpha (\alpha + n)^{n-1} / n!$ for $n \ge 1$. -/
def eulerTreeCoeff (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ)

/-- Definitional unfolding of `Real.eulerTreeCoeff`. -/
theorem eulerTreeCoeff_def (α : ℝ) (n : ℕ) :
    eulerTreeCoeff α n = if n = 0 then 1 else α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ) := by rfl

/-- Bridge between `Real.eulerTreeCoeff` and `EulerTree.eulerTreeRingCoeff`. -/
theorem eulerTreeCoeff_eq_eulerTreeRingCoeff_div_factorial (α : ℝ) (n : ℕ) :
    eulerTreeCoeff α n = eulerTreeRingCoeff α n / (n ! : ℝ) := by
  rw [eulerTreeCoeff_def, eulerTreeRingCoeff_def]; split_ifs with hn <;> simp [hn]

@[simp, grind =] theorem eulerTreeCoeff_zero (α : ℝ) : eulerTreeCoeff α 0 = 1 := by
  simp [eulerTreeCoeff_def]

theorem eulerTreeCoeff_of_ne_zero (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    eulerTreeCoeff α n = α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ) := by
  rw [eulerTreeCoeff_def, ite_eq_right hn]

theorem eulerTreeCoeff_of_pos (α : ℝ) {n : ℕ} (hn : 0 < n) :
    eulerTreeCoeff α n = α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ) :=
  eulerTreeCoeff_of_ne_zero α hn.ne'

/-- Successor formula `eulerTreeCoeff α (n + 1) = α * (α + (n + 1)) ^ n / (n + 1)!`. -/
theorem eulerTreeCoeff_succ (α : ℝ) (n : ℕ) :
    eulerTreeCoeff α (n + 1) = α * (α + (n + 1 : ℝ)) ^ n / ((n + 1)! : ℝ) := by
  rw [eulerTreeCoeff_of_ne_zero α (Nat.add_one_ne_zero n), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]

@[simp, grind =] theorem eulerTreeCoeff_one_right (α : ℝ) : eulerTreeCoeff α 1 = α := by
  rw [eulerTreeCoeff_of_ne_zero α one_ne_zero]; simp

@[simp, grind =] theorem eulerTreeCoeff_zero_left_succ (n : ℕ) : eulerTreeCoeff 0 (n + 1) = 0 := by
  rw [eulerTreeCoeff_succ]; simp

/-- Nonnegativity `0 ≤ eulerTreeCoeff α n` for `0 ≤ α`. -/
theorem eulerTreeCoeff_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ eulerTreeCoeff α n := by
  rw [eulerTreeCoeff_def]; split_ifs
  · exact zero_le_one
  · positivity

/-- Strict positivity `0 < eulerTreeCoeff α n` for `0 < α`. -/
theorem eulerTreeCoeff_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < eulerTreeCoeff α n := by
  rw [eulerTreeCoeff_def]; split_ifs
  · exact zero_lt_one
  · have : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos; positivity

/-- Quotient-factorial factorization
`eulerTreeCoeff α n = (α / (α + n)) * ((α + n) ^ n / n!)` whenever `α + n ≠ 0` (in particular for
all `n` when `0 < α`). -/
theorem eulerTreeCoeff_eq_div_add_mul {α : ℝ} {n : ℕ} (hαn : α + (n : ℝ) ≠ 0) :
    eulerTreeCoeff α n = (α / (α + (n : ℝ))) * ((α + (n : ℝ)) ^ n / (n ! : ℝ)) := by
  cases n with
  | zero => simp [div_self (show α ≠ 0 by simpa using hαn)]
  | succ m =>
    rw [eulerTreeCoeff_of_ne_zero α (Nat.add_one_ne_zero m), Nat.add_sub_cancel, pow_succ']
    field_simp [hαn, Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero]

/-- The $n$-th term $\mathrm{eulerTreeCoeff}(\alpha, n)\,x^n$ of Euler's exponential tree series. -/
def eulerTreeTerm (α : ℝ) (n : ℕ) (x : ℝ) : ℝ := eulerTreeCoeff α n * x ^ n

/-- Definitional unfolding of `Real.eulerTreeTerm`. -/
theorem eulerTreeTerm_def (α : ℝ) (n : ℕ) (x : ℝ) :
    eulerTreeTerm α n x = eulerTreeCoeff α n * x ^ n := by rfl

@[simp, grind =] theorem eulerTreeTerm_zero (α x : ℝ) : eulerTreeTerm α 0 x = 1 := by
  simp [eulerTreeTerm_def]

@[simp, grind =] theorem eulerTreeTerm_succ_at_zero (α : ℝ) (n : ℕ) :
    eulerTreeTerm α (n + 1) 0 = 0 := by simp [eulerTreeTerm_def]

/-- Origin evaluation `eulerTreeTerm α n 0 = if n = 0 then 1 else 0`. -/
theorem eulerTreeTerm_at_zero (α : ℝ) (n : ℕ) :
    eulerTreeTerm α n 0 = if n = 0 then 1 else 0 := by cases n <;> simp

theorem eulerTreeTerm_of_ne_zero (α : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    eulerTreeTerm α n x = (α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ)) * x ^ n := by
  rw [eulerTreeTerm_def, eulerTreeCoeff_of_ne_zero α hn]

theorem eulerTreeTerm_of_pos (α : ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    eulerTreeTerm α n x = (α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ)) * x ^ n :=
  eulerTreeTerm_of_ne_zero α hn.ne' x

/-- Successor formula for `Real.eulerTreeTerm`. -/
theorem eulerTreeTerm_succ (α : ℝ) (n : ℕ) (x : ℝ) :
    eulerTreeTerm α (n + 1) x = (α * (α + (n + 1 : ℝ)) ^ n / ((n + 1)! : ℝ)) * x ^ (n + 1) := by
  rw [eulerTreeTerm_def, eulerTreeCoeff_succ]

/-- Nonnegativity `0 ≤ eulerTreeTerm α n x` when `0 ≤ α` and `0 ≤ x`. -/
theorem eulerTreeTerm_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ eulerTreeTerm α n x := mul_nonneg (eulerTreeCoeff_nonneg hα n) (pow_nonneg hx n)

private lemma pow_div_factorial_le_exp_one_pow (n : ℕ) :
    (n : ℝ) ^ n / (n ! : ℝ) ≤ exp 1 ^ n := by
  rw [← exp_natCast_mul, mul_one]; exact pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n

private lemma mul_exp_one_lt_one_of_lt {r : ℝ} (hr : r < exp (-1)) : r * exp 1 < 1 :=
  (mul_lt_mul_of_pos_right hr (exp_pos 1)).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero])

private lemma abs_add_pow_le_pow_mul_exp (α : ℝ) {N : ℕ} (hN1 : 1 ≤ N) {m : ℕ} (hm : m ≤ N) :
    |α + (N : ℝ)| ^ m ≤ (N : ℝ) ^ N * exp |α| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hbase : |α + (N : ℝ)| ≤ (N : ℝ) * (1 + |α| / (N : ℝ)) := by
    have htri := (abs_add_le α (N : ℝ)).trans_eq (by rw [abs_of_pos hN_pos])
    have hrew : (N : ℝ) * (1 + |α| / (N : ℝ)) = |α| + (N : ℝ) := by field_simp [hN_pos.ne']; ring
    linarith
  calc |α + (N : ℝ)| ^ m
      ≤ ((N : ℝ) * (1 + |α| / (N : ℝ))) ^ m := pow_le_pow_left₀ (abs_nonneg _) hbase m
    _ = (N : ℝ) ^ m * (1 + |α| / (N : ℝ)) ^ m := mul_pow _ _ m
    _ ≤ (N : ℝ) ^ N * (1 + |α| / (N : ℝ)) ^ N :=
        mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hN1) hm)
          (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hm)
          (by positivity) (by positivity)
    _ ≤ (N : ℝ) ^ N * exp |α| :=
        mul_le_mul_of_nonneg_left
          (one_add_div_pow_le_exp (by linarith [abs_nonneg α, hN_pos])) (by positivity)

/-- Uniform geometric-exponential bound on `Real.eulerTreeTerm`:
`‖eulerTreeTerm α n x‖ ≤ max 1 (|α| * exp |α|) * (|x| * exp 1) ^ n`. -/
theorem norm_eulerTreeTerm_le (α : ℝ) (n : ℕ) (x : ℝ) :
    ‖eulerTreeTerm α n x‖ ≤ max 1 (|α| * exp |α|) * (|x| * exp 1) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    set N : ℕ := m + 1
    rw [Real.norm_eq_abs, eulerTreeTerm_of_ne_zero α (Nat.add_one_ne_zero m),
      Nat.add_sub_cancel, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos (Nat.cast_pos.mpr N.factorial_pos : (0 : ℝ) < (N ! : ℝ))]
    have hcoeff : |α| * |α + (N : ℝ)| ^ m / (N ! : ℝ) ≤ (|α| * exp |α|) * exp 1 ^ N := by
      calc |α| * |α + (N : ℝ)| ^ m / (N ! : ℝ)
          ≤ |α| * ((N : ℝ) ^ N * exp |α|) / (N ! : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (abs_add_pow_le_pow_mul_exp α (Nat.succ_pos m) (Nat.le_succ m)) (abs_nonneg α))
              (Nat.cast_nonneg _)
        _ = (|α| * exp |α|) * ((N : ℝ) ^ N / (N ! : ℝ)) := by ring
        _ ≤ (|α| * exp |α|) * exp 1 ^ N :=
            mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_one_pow N) (by positivity)
    calc (|α| * |α + (N : ℝ)| ^ m / (N ! : ℝ)) * |x| ^ N
        ≤ (max 1 (|α| * exp |α|) * exp 1 ^ N) * |x| ^ N :=
          mul_le_mul_of_nonneg_right
            (hcoeff.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
            (by positivity)
      _ = max 1 (|α| * exp |α|) * (|x| * exp 1) ^ N := by rw [mul_pow]; ring

/-- Absolute summability of `Real.eulerTreeTerm α · x` on `|x| < exp (-1)`. -/
theorem summable_norm_eulerTreeTerm (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun n : ℕ ↦ ‖eulerTreeTerm α n x‖ :=
  ((summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one_of_lt hx)).mul_left
    (max 1 (|α| * exp |α|))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
    norm_eulerTreeTerm_le α n x

/-- Summability of `Real.eulerTreeTerm α · x` on `|x| < exp (-1)`. -/
theorem summable_eulerTreeTerm (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun n : ℕ ↦ eulerTreeTerm α n x :=
  (summable_norm_eulerTreeTerm α hx).of_norm

private lemma eulerTreeTerm_mul_div_factorial_pow (α x : ℝ) (b : ℕ → ℝ) {n k : ℕ} (hkn : k ≤ n) :
    eulerTreeTerm α k x * (b (n - k) / ((n - k)! : ℝ) * x ^ (n - k)) =
      (x ^ n / (n ! : ℝ)) * ((n.choose k : ℝ) * eulerTreeRingCoeff α k * b (n - k)) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hinv : ((k ! : ℝ) * ((n - k)! : ℝ))⁻¹ = (n ! : ℝ)⁻¹ * (n.choose k : ℝ) := by
    field_simp [hk_ne, hnk_ne, hn_ne]; linarith
  have hxpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [eulerTreeTerm_def, eulerTreeCoeff_eq_eulerTreeRingCoeff_div_factorial]
  calc (eulerTreeRingCoeff α k / (k ! : ℝ) * x ^ k) * (b (n - k) / ((n - k)! : ℝ) * x ^ (n - k))
      = ((k ! : ℝ) * ((n - k)! : ℝ))⁻¹ * eulerTreeRingCoeff α k * b (n - k) *
          (x ^ k * x ^ (n - k)) := by simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (x ^ n / (n ! : ℝ)) * ((n.choose k : ℝ) * eulerTreeRingCoeff α k * b (n - k)) := by
        rw [hinv, hxpow, div_eq_mul_inv]; ring

/-- Exponential convolution law `B(α) * B(β) = B(α + β)` for `∑' n, eulerTreeTerm α n x` on
`|x| < exp (-1)`. -/
theorem tsum_eulerTreeTerm_add (α β : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    (∑' n, eulerTreeTerm α n x) * (∑' n, eulerTreeTerm β n x) =
      ∑' n, eulerTreeTerm (α + β) n x := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_eulerTreeTerm α hx) (summable_norm_eulerTreeTerm β hx)]
  refine tsum_congr fun n ↦ ?_
  have hterm : ∀ k ∈ range (n + 1),
      eulerTreeTerm α k x * eulerTreeTerm β (n - k) x =
        (x ^ n / (n ! : ℝ)) *
          ((n.choose k : ℝ) * eulerTreeRingCoeff α k * eulerTreeRingCoeff β (n - k)) := by
    intro k hk
    rw [eulerTreeTerm_def β, eulerTreeCoeff_eq_eulerTreeRingCoeff_div_factorial β]
    exact eulerTreeTerm_mul_div_factorial_pow α x (eulerTreeRingCoeff β)
      (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_eulerTreeRingCoeff α β n, eulerTreeTerm_def,
    eulerTreeCoeff_eq_eulerTreeRingCoeff_div_factorial]; ring

private lemma mul_eulerTreeTerm_one_eq_treeSeriesTerm_succ (n : ℕ) (x : ℝ) :
    x * eulerTreeTerm 1 n x = treeSeriesTerm (n + 1) x := by
  cases n with
  | zero => rw [eulerTreeTerm_zero, mul_one, treeSeriesTerm_succ]; simp
  | succ m =>
    rw [eulerTreeTerm_succ, treeSeriesTerm_of_ne_zero (by omega : m + 2 ≠ 0)]
    have hfac : (((m + 2)! : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * (((m + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have h1 : 1 + (m + 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    have hdiv : ((m + 2 : ℕ) : ℝ) ^ (m + 1) / (((m + 2)! : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) ^ m / (((m + 1)! : ℕ) : ℝ) := by
      rw [hfac, pow_succ']; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
    rw [h1, one_mul, show m + 2 - 1 = m + 1 by omega, hdiv, pow_succ' x (m + 1)]; ring

/-- Unit-parameter evaluation `∑' n, eulerTreeTerm 1 n x = exp (-lambertW (-x))` for
`|x| < exp (-1)`. -/
theorem tsum_eulerTreeTerm_one {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' n, eulerTreeTerm 1 n x = exp (-lambertW (-x)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : ∀ n : ℕ, n ≠ 0 → eulerTreeTerm 1 n 0 = 0 := fun n hn ↦ by
      rw [eulerTreeTerm_at_zero, ite_eq_right hn]
    rw [tsum_eq_single 0 h0]; simp
  · have hmul : x * (∑' n, eulerTreeTerm 1 n x) = ∑' m, treeSeriesTerm m x := by
      have h1 := (summable_eulerTreeTerm 1 hx).hasSum.mul_left x
      have h2 : HasSum (fun n ↦ treeSeriesTerm (n + 1) x) (∑' m, treeSeriesTerm m x) := by
        have h := (hasSum_nat_add_iff' 1).mpr (summable_treeSeriesTerm hx).hasSum
        simpa [treeSeriesTerm_zero] using h
      exact h1.unique (h2.congr_fun fun n ↦ mul_eulerTreeTerm_one_eq_treeSeriesTerm_succ n x)
    have hfeq := tsum_treeSeriesTerm_mul_exp_neg hx
    rw [tsum_treeSeriesTerm hx, neg_neg] at hfeq
    rw [tsum_treeSeriesTerm hx] at hmul
    apply mul_left_cancel₀ hx0
    calc x * ∑' n, eulerTreeTerm 1 n x = -lambertW (-x) := hmul
      _ = (-lambertW (-x) * exp (lambertW (-x))) * exp (-lambertW (-x)) := by
          rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ = x * exp (-lambertW (-x)) := by rw [hfeq]

private lemma continuous_tsum_eulerTreeTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Continuous fun α : ℝ ↦ ∑' n, eulerTreeTerm α n x := by
  have hterm_cont : ∀ n : ℕ, Continuous fun α : ℝ ↦ eulerTreeTerm α n x := fun n ↦ by
    cases n with
    | zero => simpa using continuous_const
    | succ m =>
      rw [funext fun α ↦ eulerTreeTerm_succ α m x]; fun_prop
  rw [continuous_iff_continuousAt]; intro α₀
  set M : ℝ := |α₀| + 1
  have hM_pos : 0 < M := by positivity
  have hu : Summable fun n : ℕ ↦ max 1 (M * exp M) * (|x| * exp 1) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one_of_lt hx)).mul_left _
  have hcontOn : ContinuousOn (fun α : ℝ ↦ ∑' n, eulerTreeTerm α n x) (Set.Icc (-M) M) :=
    continuousOn_tsum (fun n ↦ (hterm_cont n).continuousOn) hu fun n α hα ↦ by
      have hαM : |α| ≤ M := abs_le.mpr hα
      have hmax : max 1 (|α| * exp |α|) ≤ max 1 (M * exp M) :=
        max_le_max le_rfl (mul_le_mul hαM (exp_le_exp.mpr hαM) (by positivity) hM_pos.le)
      exact (norm_eulerTreeTerm_le α n x).trans (mul_le_mul_of_nonneg_right hmax (by positivity))
  exact hcontOn.continuousAt (Icc_mem_nhds (by simp [M]; linarith [neg_abs_le α₀])
    (by simp [M]; linarith [le_abs_self α₀]))

/-- **Euler's generalized exponential tree series**: for all $\alpha \in \mathbb{R}$ and
$|x| < e^{-1}$, `HasSum (fun n ↦ eulerTreeTerm α n x) (exp (-α * lambertW (-x)))`. -/
theorem hasSum_eulerTreeTerm (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun n ↦ eulerTreeTerm α n x) (exp (-α * lambertW (-x))) := by
  let B : ℝ → ℝ := fun β ↦ ∑' n, eulerTreeTerm β n x
  have hB_zero : B 0 = 1 := by
    rw [show B 0 = ∑' n, eulerTreeTerm 0 n x from rfl, tsum_eq_single 0 fun n hn ↦ ?_]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [eulerTreeTerm_def]
  have hB_add : ∀ β γ : ℝ, B (β + γ) = B β * B γ := fun β γ ↦ (tsum_eulerTreeTerm_add β γ hx).symm
  have hB_one : B 1 = exp (-lambertW (-x)) := tsum_eulerTreeTerm_one hx
  have hB_nat_mul : ∀ (k : ℕ) (β : ℝ), B ((k : ℝ) * β) = B β ^ k := fun k β ↦ by
    induction k with
    | zero => simp [hB_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hB_add, ih, pow_succ]
  have hB_nat : ∀ k : ℕ, B (k : ℝ) = exp (-(k : ℝ) * lambertW (-x)) := fun k ↦ by
    have h1 := hB_nat_mul k 1
    rw [mul_one, hB_one, ← exp_natCast_mul] at h1
    exact h1.trans (by congr 1; ring)
  have hB_int : ∀ z : ℤ, B (z : ℝ) = exp (-(z : ℝ) * lambertW (-x)) := fun z ↦ by
    rcases z with k | k
    · simpa using hB_nat k
    · have hsum : B ((k + 1 : ℕ) : ℝ) * B (Int.negSucc k : ℝ) = 1 := by
        rw [← hB_add, show (((k + 1 : ℕ) : ℝ) + (Int.negSucc k : ℝ)) = 0 by
          rw [Int.cast_negSucc]; ring, hB_zero]
      apply mul_left_cancel₀ (show B ((k + 1 : ℕ) : ℝ) ≠ 0 by rw [hB_nat]; exact exp_ne_zero _)
      rw [hsum, hB_nat, ← exp_add, show (-((k + 1 : ℕ) : ℝ) * lambertW (-x) +
        -(Int.negSucc k : ℝ) * lambertW (-x)) = 0 by rw [Int.cast_negSucc]; ring, exp_zero]
  have hB_nonneg : ∀ β : ℝ, 0 ≤ B β := fun β ↦ by
    have hsq : B β = B (β / 2) * B (β / 2) := by rw [← hB_add, add_halves]
    rw [hsq]; exact mul_self_nonneg _
  have hB_rat : ∀ q : ℚ, B (q : ℝ) = exp (-(q : ℝ) * lambertW (-x)) := fun q ↦ by
    have hqd : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have h : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
      exact_mod_cast h
    have hpow : B (q : ℝ) ^ q.den = exp (-(q : ℝ) * lambertW (-x)) ^ q.den := by
      rw [← hB_nat_mul q.den (q : ℝ), ← exp_natCast_mul, hqd, hB_int q.num]
      congr 1; rw [← hqd]; ring
    exact (pow_left_inj₀ (hB_nonneg _) (exp_pos _).le q.pos.ne').mp hpow
  have heq_all : B = fun β : ℝ ↦ exp (-β * lambertW (-x)) :=
    Rat.denseRange_cast.equalizer (continuous_tsum_eulerTreeTerm hx) (by fun_prop) (funext hB_rat)
  rw [← congr_fun heq_all α]; exact (summable_eulerTreeTerm α hx).hasSum

/-- Closed-form sum `∑' n, eulerTreeTerm α n x = exp (-α * lambertW (-x))` for all `α : ℝ` and
`|x| < exp (-1)`. -/
theorem tsum_eulerTreeTerm (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' n, eulerTreeTerm α n x = exp (-α * lambertW (-x)) :=
  (hasSum_eulerTreeTerm α hx).tsum_eq

/-! ### 3. Weighted factorial-power series $\sum_{n=0}^{\infty} \frac{(\alpha + n)^n}{n!} x^n$ -/

private lemma summable_norm_pow_div_factorial_mul_pow {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun n : ℕ ↦ ‖(n : ℝ) ^ n / (n ! : ℝ) * x ^ n‖ := by
  refine (summable_geometric_of_lt_one (by positivity)
    (mul_exp_one_lt_one_of_lt hx)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_one_pow n) (by positivity)).trans_eq
    (by rw [mul_pow, mul_comm])

/-- Unweighted factorial-power series (`α = 0`): for `|x| < exp (-1)`,
`HasSum (fun n ↦ (n : ℝ) ^ n / (n ! : ℝ) * x ^ n) (1 / (1 + lambertW (-x)))`. -/
theorem hasSum_pow_div_factorial_mul_pow {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ n / (n ! : ℝ) * x ^ n) (1 / (1 + lambertW (-x))) := by
  have hshift_summable : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ k / (k ! : ℝ) * x ^ k := by
    refine (((summable_geometric_of_lt_one (by positivity)
      (mul_exp_one_lt_one_of_lt hx)).mul_left (exp 1)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hcoeff : ((k + 1 : ℕ) : ℝ) ^ k / (k ! : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ) := by
      rw [hfac, pow_succ']
      exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k))).symm
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity), hcoeff]
    exact (mul_le_mul_of_nonneg_right
      ((pow_div_factorial_le_exp_one_pow (k + 1)).trans_eq (pow_succ' (exp 1) k))
      (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have htend_range :
      Tendsto (fun M : ℕ ↦ ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ k / (k ! : ℝ) * x ^ k)
        atTop (𝓝 (((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹)) := by
    refine (tendsto_deriv_treeSeriesPartialSum_inv hx).congr fun M ↦ ?_
    induction M with
    | zero => simp
    | succ m ih =>
      rw [icc_one_succ_eq_insert m, sum_insert (by simp), sum_range_succ, ← ih, add_comm]; simp
  have hshift_sum : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ k / (k ! : ℝ) * x ^ k)
      (((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹) := by
    rw [← tendsto_nhds_unique hshift_summable.hasSum.tendsto_sum_nat htend_range]
    exact hshift_summable.hasSum
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hnegx_gt : -exp (-1) < -x := by linarith [(abs_lt.mp hx).2]
  have h1W : 1 + lambertW (-x) ≠ 0 := by linarith [lambertW_neg_one_lt hnegx_gt]
  have hwew : lambertW (-x) * exp (lambertW (-x)) = -x := lambertW_mul_exp hnegx_gt.le
  have hrhs : 1 / (1 + lambertW (-x)) - 1 =
      x * (((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹) := by
    field_simp [h1W, exp_ne_zero (lambertW (-x))]; linear_combination -hwew
  rw [hrhs]; refine (hshift_sum.mul_left x).congr_fun fun k ↦ ?_
  have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [hfac, pow_succ' (((k + 1 : ℕ) : ℝ)) k,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k)), pow_succ' x k]; ring

/-- Absolute summability of `(α + n) ^ n / n! * x ^ n` for all `α : ℝ` and `|x| < exp (-1)`. -/
theorem summable_norm_pow_add_div_factorial_mul_pow (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun n : ℕ ↦ ‖(α + (n : ℝ)) ^ n / (n ! : ℝ) * x ^ n‖ := by
  refine ((summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one_of_lt hx)).mul_left
    (exp |α|)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  cases n with
  | zero => simp [one_le_exp (abs_nonneg α)]
  | succ m =>
    set N : ℕ := m + 1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_pos (Nat.cast_pos.mpr N.factorial_pos : (0 : ℝ) < (N ! : ℝ))]
    calc |α + (N : ℝ)| ^ N / (N ! : ℝ) * |x| ^ N
        ≤ ((N : ℝ) ^ N * exp |α| / (N ! : ℝ)) * |x| ^ N :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (abs_add_pow_le_pow_mul_exp α (Nat.succ_pos m) le_rfl)
              (Nat.cast_nonneg _)) (by positivity)
      _ = exp |α| * ((N : ℝ) ^ N / (N ! : ℝ)) * |x| ^ N := by ring
      _ ≤ exp |α| * exp 1 ^ N * |x| ^ N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_one_pow N) (exp_pos _).le)
            (by positivity)
      _ = exp |α| * (|x| * exp 1) ^ N := by rw [mul_pow]; ring

/-- Summability of `(α + n) ^ n / n! * x ^ n` for all `α : ℝ` and `|x| < exp (-1)`. -/
theorem summable_pow_add_div_factorial_mul_pow (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun n : ℕ ↦ (α + (n : ℝ)) ^ n / (n ! : ℝ) * x ^ n :=
  (summable_norm_pow_add_div_factorial_mul_pow α hx).of_norm

/-- **Weighted factorial-power series**: for all $\alpha \in \mathbb{R}$ and $|x| < e^{-1}$,
`HasSum (fun n ↦ (α + n) ^ n / n! * x ^ n) (exp (-α * lambertW (-x)) / (1 + lambertW (-x)))`. -/
theorem hasSum_pow_add_div_factorial_mul_pow (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun n : ℕ ↦ (α + (n : ℝ)) ^ n / (n ! : ℝ) * x ^ n)
      (exp (-α * lambertW (-x)) / (1 + lambertW (-x))) := by
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_eulerTreeTerm α hx) (summable_norm_pow_div_factorial_mul_pow hx)
  rw [tsum_eulerTreeTerm α hx, (hasSum_pow_div_factorial_mul_pow hx).tsum_eq, mul_one_div]
    at hcauchy
  have hcongr : (∑' n : ℕ, ∑ k ∈ range (n + 1),
        eulerTreeTerm α k x * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k)! : ℝ) * x ^ (n - k))) =
      ∑' n : ℕ, (α + (n : ℝ)) ^ n / (n ! : ℝ) * x ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hterm : ∀ k ∈ range (n + 1),
        eulerTreeTerm α k x * (((n - k : ℕ) : ℝ) ^ (n - k) / ((n - k)! : ℝ) * x ^ (n - k)) =
          (x ^ n / (n ! : ℝ)) *
            ((n.choose k : ℝ) * eulerTreeRingCoeff α k * ((n - k : ℕ) : ℝ) ^ (n - k)) :=
      fun k hk ↦ eulerTreeTerm_mul_div_factorial_pow α x (fun j ↦ (j : ℝ) ^ j)
        (Nat.lt_succ_iff.mp (mem_range.mp hk))
    rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_eulerTreeRingCoeff_mul_pow α n]; ring
  rw [hcongr] at hcauchy; rw [hcauchy]
  exact (summable_pow_add_div_factorial_mul_pow α hx).hasSum

/-- Closed-form sum of the weighted factorial-power series for all `α : ℝ` and `|x| < exp (-1)`. -/
theorem tsum_pow_add_div_factorial_mul_pow (α : ℝ) {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' n : ℕ, (α + (n : ℝ)) ^ n / (n ! : ℝ) * x ^ n =
      exp (-α * lambertW (-x)) / (1 + lambertW (-x)) :=
  (hasSum_pow_add_div_factorial_mul_pow α hx).tsum_eq

end EulerTreeSeries

/-! ### 4. Euler specialization $u e^{-u}$, boundary limit $u \uparrow 1^{-}$, and $n = 0$ checks -/

section BoundaryAndSpecialization

/-- Strict bound `u * exp (-u) < exp (-1)` for every `u ≠ 1`. -/
theorem mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ≠ 1) : u * exp (-u) < exp (-1) := by
  calc u * exp (-u)
      < exp (u - 1) * exp (-u) :=
        mul_lt_mul_of_pos_right (by linarith [add_one_lt_exp (sub_ne_zero.mpr hu)]) (exp_pos (-u))
    _ = exp (-1) := by rw [← exp_add]; congr 1; ring

/-- On `[0, 1)`, `|u * exp (-u)| < exp (-1)`. -/
theorem abs_mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |u * exp (-u)| < exp (-1) := by
  rw [abs_of_nonneg (mul_nonneg hu.1 (exp_pos _).le)]; exact mul_exp_neg_lt_exp_neg_one hu.2.ne

/-- On `[0, 1]`, `|u * exp (-u)| ≤ exp (-1)`. -/
theorem abs_mul_exp_neg_le_exp_neg_one {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |u * exp (-u)| ≤ exp (-1) := by
  rw [abs_of_nonneg (mul_nonneg hu.1 (exp_pos _).le)]; exact mul_exp_neg_le_exp_neg_one u

/-- Cayley tree inversion on `[0, 1]`: `-lambertW (-(u * exp (-u))) = u`. -/
theorem neg_lambertW_neg_mul_exp_neg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -lambertW (-(u * exp (-u))) = u := by
  have h := lambertW_mul_exp_self (show -1 ≤ -u by linarith [hu.2])
  rw [neg_mul] at h; linarith

/-- Euler specialization of `Real.hasSum_eulerTreeTerm` on `[0, 1)`:
`HasSum (fun n ↦ eulerTreeTerm α n (u * exp (-u))) (exp (α * u))`. -/
theorem hasSum_eulerTreeTerm_mul_exp_neg (α : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n ↦ eulerTreeTerm α n (u * exp (-u))) (exp (α * u)) := by
  have h := hasSum_eulerTreeTerm α (abs_mul_exp_neg_lt_exp_neg_one hu)
  rwa [show -α * lambertW (-(u * exp (-u))) = α * (-lambertW (-(u * exp (-u)))) by ring,
    neg_lambertW_neg_mul_exp_neg ⟨hu.1, hu.2.le⟩] at h

/-- Euler specialization of `Real.hasSum_pow_add_div_factorial_mul_pow` on `[0, 1)`:
`HasSum (fun n ↦ (α + n) ^ n / n! * (u * exp (-u)) ^ n) (exp (α * u) / (1 - u))`. -/
theorem hasSum_pow_add_div_factorial_mul_exp_neg (α : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (α + (n : ℝ)) ^ n / (n ! : ℝ) * (u * exp (-u)) ^ n)
      (exp (α * u) / (1 - u)) := by
  have h := hasSum_pow_add_div_factorial_mul_pow α (abs_mul_exp_neg_lt_exp_neg_one hu)
  have hW : lambertW (-(u * exp (-u))) = -u := by
    linarith [neg_lambertW_neg_mul_exp_neg ⟨hu.1, hu.2.le⟩]
  rwa [hW, neg_mul_neg, ← sub_eq_add_neg] at h

/-- Exact Borel–Tanner partition of unity on `[0, 1)`: for all `α : ℝ` and `u ∈ [0, 1)`,
`HasSum (fun n ↦ (α + n) ^ n / n! * u ^ n * (1 - u) * exp (-(α + n) * u)) 1`. -/
theorem hasSum_borelTanner_partition_of_unity (α : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      (α + (n : ℝ)) ^ n / (n ! : ℝ) * u ^ n * (1 - u) * exp (-(α + (n : ℝ)) * u)) 1 := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have hmul := (hasSum_pow_add_div_factorial_mul_exp_neg α hu).mul_right ((1 - u) * exp (-α * u))
  have hrhs : exp (α * u) / (1 - u) * ((1 - u) * exp (-α * u)) = 1 := by
    field_simp [h1u]; rw [← exp_add, add_neg_cancel, exp_zero]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [mul_pow, ← exp_natCast_mul, show exp (-(α + (n : ℝ)) * u) =
    exp ((n : ℝ) * -u) * exp (-α * u) by rw [← exp_add]; congr 1; ring]; ring

private lemma sum_eulerTreeTerm_exp_neg_one_le {α : ℝ} (hα : 0 ≤ α) (s : Finset ℕ) :
    ∑ n ∈ s, eulerTreeTerm α n (exp (-1)) ≤ exp α := by
  have hcont : Continuous fun u : ℝ ↦ ∑ n ∈ s, eulerTreeTerm α n (u * exp (-u)) := by
    simp only [eulerTreeTerm_def]; fun_prop
  have htend : Tendsto (fun u : ℝ ↦ ∑ n ∈ s, eulerTreeTerm α n (u * exp (-u)))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ s, eulerTreeTerm α n (exp (-1)))) := by
    simpa [one_mul] using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  have hsum := hasSum_eulerTreeTerm_mul_exp_neg α ⟨hu.1.le, hu.2⟩
  exact (hsum.summable.sum_le_tsum s fun n _ ↦
    eulerTreeTerm_nonneg hα (mul_nonneg hu.1.le (exp_pos _).le) n).trans
    (hsum.tsum_eq.trans_le (exp_le_exp.mpr (mul_le_of_le_one_right hα hu.2.le)))

/-- Boundary summability at `x = exp (-1)`: for `0 ≤ α`,
`Summable (fun n ↦ eulerTreeTerm α n (exp (-1)))`. -/
theorem summable_eulerTreeTerm_exp_neg_one {α : ℝ} (hα : 0 ≤ α) :
    Summable fun n ↦ eulerTreeTerm α n (exp (-1)) :=
  summable_of_sum_le (c := exp α) (fun n ↦ eulerTreeTerm_nonneg hα (exp_pos _).le n)
    (sum_eulerTreeTerm_exp_neg_one_le hα)

/-- **Boundary Euler tree series at $x = e^{-1}$**: for every $\alpha \ge 0$,
`HasSum (fun n ↦ eulerTreeTerm α n (exp (-1))) (exp α)`. -/
theorem hasSum_eulerTreeTerm_exp_neg_one {α : ℝ} (hα : 0 ≤ α) :
    HasSum (fun n ↦ eulerTreeTerm α n (exp (-1))) (exp α) := by
  have hs := summable_eulerTreeTerm_exp_neg_one hα
  have hge : exp α ≤ ∑' n, eulerTreeTerm α n (exp (-1)) := by
    have htend : Tendsto (fun u : ℝ ↦ exp (α * u)) (𝓝[<] (1 : ℝ)) (𝓝 (exp α)) := by
      have hc : Continuous fun u : ℝ ↦ exp (α * u) := by fun_prop
      simpa [mul_one] using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    have hsum := hasSum_eulerTreeTerm_mul_exp_neg α ⟨hu.1.le, hu.2⟩
    rw [← hsum.tsum_eq]
    refine hsum.summable.tsum_le_tsum (fun n ↦ ?_) hs
    rw [eulerTreeTerm_def, eulerTreeTerm_def]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hu.1.le (exp_pos _).le) (mul_exp_neg_le_exp_neg_one u) n)
      (eulerTreeCoeff_nonneg hα n)
  rw [← le_antisymm (hs.tsum_le_of_sum_le (sum_eulerTreeTerm_exp_neg_one_le hα)) hge]
  exact hs.hasSum

/-- **Borel–Tanner total-mass identity**: for every $\alpha \ge 0$,
`HasSum (fun n ↦ eulerTreeCoeff α n * exp (-(α + n))) 1`. -/
theorem hasSum_eulerTreeCoeff_mul_exp_neg {α : ℝ} (hα : 0 ≤ α) :
    HasSum (fun n ↦ eulerTreeCoeff α n * exp (-(α + (n : ℝ)))) 1 := by
  have h := (hasSum_eulerTreeTerm_exp_neg_one hα).mul_right (exp (-α))
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [eulerTreeTerm_def, mul_assoc, ← exp_natCast_mul, ← exp_add]; congr 2; ring

/-- Quotient-form Borel–Tanner normalization for $\alpha > 0$:
`HasSum (fun n ↦ (α / (α + n)) * ((α + n) ^ n / n!) * exp (-(α + n))) 1`. -/
theorem hasSum_div_add_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    HasSum (fun n : ℕ ↦ (α / (α + (n : ℝ))) * ((α + (n : ℝ)) ^ n / (n ! : ℝ)) *
      exp (-(α + (n : ℝ)))) 1 :=
  (hasSum_eulerTreeCoeff_mul_exp_neg hα.le).congr_fun fun n ↦ by
    rw [eulerTreeCoeff_eq_div_add_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])]

/-- With true integer exponent `(n : ℤ) - 1`, for every `σ > 0`,
`HasSum (fun n : ℕ ↦ (σ + n) ^ ((n : ℤ) - 1) / n! * exp (-(σ + n))) σ⁻¹`. -/
theorem hasSum_zpow_sub_one_div_factorial_mul_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦
      (σ + (n : ℝ)) ^ ((n : ℤ) - 1) / (n ! : ℝ) * exp (-(σ + (n : ℝ)))) σ⁻¹ := by
  have h := (hasSum_eulerTreeCoeff_mul_exp_neg hσ.le).mul_left σ⁻¹
  rw [mul_one] at h; refine h.congr_fun fun n ↦ ?_
  cases n with
  | zero =>
    simp only [eulerTreeCoeff_zero, one_mul, Nat.cast_zero, add_zero, zero_sub, zpow_neg, zpow_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
  | succ m =>
    rw [eulerTreeCoeff_of_ne_zero σ (Nat.add_one_ne_zero m), Nat.add_sub_cancel,
      show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
    field_simp [hσ.ne']

/-- Exact evaluation of the $\mathbb{N}$-truncated $(n - 1)$ series: because `(0 - 1 : ℕ) = 0`,
for every $\sigma > 0$,
`HasSum (fun n : ℕ ↦ (σ + n) ^ (n - 1) / n! * exp (-(σ + n))) (σ⁻¹ + (1 - σ⁻¹) * exp (-σ))`. -/
theorem hasSum_nat_pow_sub_one_div_factorial_mul_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (σ + (n : ℝ)) ^ (n - 1) / (n ! : ℝ) * exp (-(σ + (n : ℝ))))
      (σ⁻¹ + (1 - σ⁻¹) * exp (-σ)) := by
  rw [← hasSum_nat_add_iff' 1]
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zpow_sub_one_div_factorial_mul_exp_neg hσ)
  simp only [range_one, sum_singleton, Nat.cast_zero, add_zero, Nat.zero_sub, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_sub, zpow_neg, zpow_one] at hz ⊢
  rw [show σ⁻¹ + (1 - σ⁻¹) * exp (-σ) - exp (-σ) = σ⁻¹ - σ⁻¹ * exp (-σ) by ring]
  exact hz.congr_fun fun m ↦ by
    rw [Nat.add_sub_cancel, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]

/-- **Sharpness against $\mathbb{N}$-truncated subtraction at $n = 0$**: for every $\sigma > 0$
with $\sigma \ne 1$, replacing $(n : \mathbb{Z}) - 1$ by $n - 1 : \mathbb{N}$ yields a sum strictly
distinct from $\sigma^{-1}$. -/
theorem tsum_nat_pow_sub_one_div_factorial_mul_exp_neg_ne_inv {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) :
    (∑' n : ℕ, (σ + (n : ℝ)) ^ (n - 1) / (n ! : ℝ) * exp (-(σ + (n : ℝ)))) ≠ σ⁻¹ := by
  rw [(hasSum_nat_pow_sub_one_div_factorial_mul_exp_neg hσ).tsum_eq]; intro heq
  rcases mul_eq_zero.mp (show (1 - σ⁻¹) * exp (-σ) = 0 by linarith) with h1 | hexp
  · exact hσ1 (inv_eq_one.mp (by linarith))
  · exact exp_ne_zero (-σ) hexp

/-- **Sharpness of `eulerTreeCoeff α 0 = 1` vs `α * (α + 0) ^ (0 - 1)`**: for every `α ≥ 0` with
`α ≠ 1`, omitting the `n = 0` guard in `eulerTreeCoeff` shifts the boundary sum at `exp (-1)` from
`exp α` to `exp α + (α - 1) ≠ exp α`. -/
theorem tsum_naive_eulerTreeTerm_exp_neg_one_ne_exp {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≠ 1) :
    (∑' n : ℕ, (α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ)) * exp (-1) ^ n) ≠ exp α := by
  have htrue := (hasSum_nat_add_iff' 1).mpr (hasSum_eulerTreeTerm_exp_neg_one hα)
  simp only [range_one, sum_singleton, eulerTreeTerm_zero] at htrue
  have hnaive : HasSum (fun n : ℕ ↦ (α * (α + (n : ℝ)) ^ (n - 1) / (n ! : ℝ)) * exp (-1) ^ n)
      (exp α + (α - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, add_zero, Nat.zero_sub, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show exp α + (α - 1) - α = exp α - 1 by ring]
    exact htrue.congr_fun fun m ↦ (eulerTreeTerm_of_ne_zero α (Nat.add_one_ne_zero m) _).symm
  rw [hnaive.tsum_eq]; intro heq; exact hα1 (by linarith)

end BoundaryAndSpecialization

end

end Real

/-! ### 5. Borel–Tanner partial-fraction expansion of Kummer's confluent hypergeometric function -/

namespace Complex

noncomputable section

private lemma ae_uIoc_zero_one_mem_Ioo : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 1} = 0 by simp)] with u hu1 hu
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩

private lemma ascPochhammer_div_mul_add_one {w : ℂ} (hw : ∀ n : ℕ, w + n ≠ 0) (k : ℕ) :
    w⁻¹ * ((ascPochhammer ℂ k).eval w / ((ascPochhammer ℂ k).eval (w + 1) * (k ! : ℂ))) =
      ((k ! : ℂ) * (w + k))⁻¹ := by
  have hleft : (ascPochhammer ℂ (k + 1)).eval w = w * (ascPochhammer ℂ k).eval (w + 1) := by
    have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
    rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
  have hstep : w * (ascPochhammer ℂ k).eval (w + 1) = (ascPochhammer ℂ k).eval w * (w + k) := by
    rw [← hleft, ascPochhammer_succ_eval]
  have hpoch_ne : (ascPochhammer ℂ k).eval w ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
    exact hw j (by linear_combination hj)
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hwk : w + k ≠ 0 := hw k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hw1_ne : (ascPochhammer ℂ k).eval (w + 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hstep; exact mul_ne_zero hpoch_ne hwk hstep.symm
  rw [div_eq_mul_inv, mul_inv]; field_simp [hw0, hwk, hk_ne, hpoch_ne, hw1_ne]
  linear_combination -hstep

/-- **Complex Euler integral for `w⁻¹ * Complex.kummerM 1 (w + 1) z`** on the right half-plane
`0 < w.re`:
`w⁻¹ * Complex.kummerM 1 (w + 1) z = ∫ u in 0..1, exp (z * (1 - u)) * (u : ℂ) ^ (w - 1)`. -/
theorem inv_mul_kummerM_one_eq_euler_integral {w : ℂ} (hw : 0 < w.re) (z : ℂ) :
    w⁻¹ * kummerM 1 (w + 1) z =
      ∫ u in (0 : ℝ)..1, exp (z * (1 - (u : ℂ))) * (u : ℂ) ^ (w - 1) := by
  have hwn : ∀ n : ℕ, w + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h; simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw1n : ∀ n : ℕ, w + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hwn (n + 1)
  rw [kummerM_kummer_transform 1 hw1n z, show w + 1 - 1 = w by ring]
  have hser : HasSum (fun k : ℕ ↦ (-z) ^ k / ((k ! : ℂ) * (w + k)))
      (w⁻¹ * kummerM w (w + 1) (-z)) :=
    ((hasSum_kummerM w hw1n (-z)).mul_left w⁻¹).congr_fun fun k ↦ by
      rw [← mul_assoc, ascPochhammer_div_mul_add_one hwn k, div_eq_inv_mul]
  let F : ℕ → ℝ → ℂ := fun k u ↦ ((-z) ^ k / (k ! : ℂ)) * (u : ℂ) ^ (w + k - 1)
  let B : ℕ → ℝ → ℝ := fun k u ↦ (‖z‖ ^ k / (k ! : ℝ)) * u ^ (w.re - 1)
  have hw_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (w.re - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hre_gt : ∀ k : ℕ, -1 < (w + k - 1).re := fun k ↦ by
    simp only [add_re, natCast_re, sub_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ι (0 : ℝ) 1)) := fun k ↦ by
    rw [Set.uIoc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_cpow' (hre_gt k)).1.aestronglyMeasurable.const_mul _
  have h_bound : ∀ k, ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F k u‖ ≤ B k u := fun k ↦ by
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
    obtain ⟨hu0, hu1⟩ := hu hmem; dsimp only [F, B]
    rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
      norm_cpow_eq_rpow_re_of_pos hu0]
    simp only [add_re, natCast_re, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by positivity)
  have h_sum_B : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → Summable (fun k ↦ B k u) :=
    Eventually.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial ‖z‖).mul_right _
  have h_int_B : IntervalIntegrable (fun u ↦ ∑' k, B k u) volume 0 1 := by
    rw [show (fun u ↦ ∑' k, B k u) = fun u ↦ (∑' k, ‖z‖ ^ k / (k ! : ℝ)) * u ^ (w.re - 1) from
      funext fun _ ↦ tsum_mul_right]; exact hw_int.const_mul _
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      HasSum (fun k ↦ F k u) (exp (-z * (u : ℂ)) * (u : ℂ) ^ (w - 1)) := by
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
    obtain ⟨hu0, _⟩ := hu hmem
    have hexp : HasSum (fun k : ℕ ↦ (-z * (u : ℂ)) ^ k / (k ! : ℂ)) (exp (-z * (u : ℂ))) := by
      rw [exp_eq_exp_ℂ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-z * (u : ℂ))
    refine (hexp.mul_right ((u : ℂ) ^ (w - 1))).congr_fun fun k ↦ ?_
    dsimp only [F]
    have hpow_u : (u : ℂ) ^ (w + k - 1) = (u : ℂ) ^ k * (u : ℂ) ^ (w - 1) := by
      rw [← cpow_natCast (u : ℂ) k, ← cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
    rw [hpow_u, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
  have hdom' : HasSum (fun k : ℕ ↦ (-z) ^ k / ((k ! : ℂ) * (w + k)))
      (∫ u in (0 : ℝ)..1, exp (-z * (u : ℂ)) * (u : ℂ) ^ (w - 1)) :=
    (intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound h_sum_B h_int_B
      h_lim).congr_fun fun k ↦ by
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (hre_gt k))]
      simp only [sub_add_cancel, ofReal_one, one_cpow, ofReal_zero, zero_cpow (hwn k), sub_zero]
      rw [div_mul_div_comm, mul_one]
  calc w⁻¹ * (exp z * kummerM w (w + 1) (-z))
      = exp z * (w⁻¹ * kummerM w (w + 1) (-z)) := by ring
    _ = exp z * ∫ u in (0 : ℝ)..1, exp (-z * (u : ℂ)) * (u : ℂ) ^ (w - 1) := by
        rw [hser.unique hdom']
    _ = ∫ u in (0 : ℝ)..1, exp z * (exp (-z * (u : ℂ)) * (u : ℂ) ^ (w - 1)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ u in (0 : ℝ)..1, exp (z * (1 - (u : ℂ))) * (u : ℂ) ^ (w - 1) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [← mul_assoc, ← exp_add]; congr 2; ring

private lemma intervalIntegrable_cpow_mul_one_sub_exp {w : ℂ} (hw : 0 < w.re) :
    IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) * (1 - (u : ℂ)) * exp (-w * (u : ℂ)))
      volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (w - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp [hw])
  have h2 : ContinuousOn (fun u : ℝ ↦ (1 - (u : ℂ)) * exp (-w * (u : ℂ))) (Set.uIcc 0 1) := by
    fun_prop
  simpa only [mul_assoc] using h1.mul_continuousOn h2

/-- Exact Beta-Laplace evaluation on `(0, 1]` for `0 < w.re`:
`∫ u in 0..1, (u : ℂ) ^ (w - 1) * (1 - u) * exp (-w * u) = w⁻¹ * exp (-w)`. -/
theorem integral_cpow_mul_one_sub_mul_exp_neg {w : ℂ} (hw : 0 < w.re) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (w - 1) * (1 - (u : ℂ)) * exp (-w * (u : ℂ))) =
      w⁻¹ * exp (-w) := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  let G : ℝ → ℂ := fun u ↦ w⁻¹ * (u : ℂ) ^ w * exp (-w * (u : ℂ))
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    ((continuous_const.mul (continuous_ofReal_cpow_const hw)).mul (by fun_prop)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G ((u : ℂ) ^ (w - 1) * (1 - (u : ℂ)) * exp (-w * (u : ℂ))) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ w⁻¹ * (y : ℂ) ^ w) ((u : ℂ) ^ (w - 1)) u := by
      convert (hasDerivAt_ofReal_cpow_const hu.1.ne' hw_ne).const_mul w⁻¹ using 1
      rw [← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
    have hd2 : HasDerivAt (fun y : ℝ ↦ exp (-w * (y : ℂ))) (-w * exp (-w * (u : ℂ))) u := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -w * (y : ℂ)) (-w * 1) u :=
        (ofRealCLM.hasDerivAt (x := u)).const_mul (-w)
      convert hlin.cexp using 1
      ring
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow : (u : ℂ) ^ w = (u : ℂ) ^ (w - 1) * (u : ℂ) := by
      conv_lhs => rw [show w = (w - 1) + 1 by ring]
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_one]
    rw [hpow]
    calc (u : ℂ) ^ (w - 1) * exp (-w * (u : ℂ)) +
          w⁻¹ * ((u : ℂ) ^ (w - 1) * (u : ℂ)) * (-w * exp (-w * (u : ℂ)))
        = (u : ℂ) ^ (w - 1) * (1 - (u : ℂ) * (w⁻¹ * w)) * exp (-w * (u : ℂ)) := by ring
      _ = (u : ℂ) ^ (w - 1) * (1 - (u : ℂ)) * exp (-w * (u : ℂ)) := by
          rw [inv_mul_cancel₀ hw_ne, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hderiv
    (intervalIntegrable_cpow_mul_one_sub_exp hw)]
  simp [G, zero_cpow hw_ne]

/-- **Complex Borel–Tanner Kummer–pole expansion**: for every real $\sigma > 0$ and every
$X \in \mathbb{C}$ with $\mathrm{Re}(X) < \sigma$,
`HasSum (fun n ↦ ((σ + n) ^ n / n! * exp (-(σ + n))) / (σ + n - X))`
`((σ - X)⁻¹ * Complex.kummerM 1 (σ - X + 1) (-X))`. -/
theorem hasSum_borelTanner_div_sub_eq_kummerM {σ : ℝ} (hσ : 0 < σ) {X : ℂ} (hX : X.re < σ) :
    HasSum (fun n : ℕ ↦
      (((σ + (n : ℝ)) ^ n / (n ! : ℝ) * Real.exp (-(σ + (n : ℝ))) : ℝ) : ℂ) /
        ((σ : ℂ) + (n : ℂ) - X))
      (((σ : ℂ) - X)⁻¹ * kummerM 1 ((σ : ℂ) - X + 1) (-X)) := by
  set w : ℂ := (σ : ℂ) - X
  have hw_re : 0 < w.re := by simp [w, sub_pos.mpr hX]
  have hwn_re : ∀ n : ℕ, 0 < (w + (n : ℂ)).re := fun n ↦ by
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [inv_mul_kummerM_one_eq_euler_integral hw_re (-X)]
  let c : ℕ → ℝ := fun n ↦ (σ + (n : ℝ)) ^ n / (n ! : ℝ)
  let F : ℕ → ℝ → ℂ := fun n u ↦
    (c n : ℂ) * exp (-X) *
      ((u : ℂ) ^ (w + (n : ℂ) - 1) * (1 - (u : ℂ)) * exp (-(w + (n : ℂ)) * (u : ℂ)))
  let B : ℕ → ℝ → ℝ := fun n u ↦
    c n * Real.exp (-X.re) *
      (u ^ (w.re + (n : ℝ) - 1) * (1 - u) * Real.exp (-(σ + (n : ℝ) - X.re) * u))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) := fun n ↦ by
    have hint := (intervalIntegrable_cpow_mul_one_sub_exp (hwn_re n)).const_mul
      ((c n : ℂ) * exp (-X))
    rw [Set.uIoc_of_le zero_le_one]; exact hint.1.aestronglyMeasurable
  have hB_hasSum : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n ↦ B n u) (Real.exp (-X.re * (1 - u)) * u ^ (w.re - 1)) := fun u hu ↦ by
    have hpart := (Real.hasSum_borelTanner_partition_of_unity σ ⟨hu.1.le, hu.2⟩).mul_right
      (Real.exp (-X.re * (1 - u)) * u ^ (w.re - 1))
    rw [one_mul] at hpart; refine hpart.congr_fun fun n ↦ ?_
    dsimp only [B, c]
    have hupow : u ^ (w.re + (n : ℝ) - 1) = u ^ n * u ^ (w.re - 1) := by
      rw [← Real.rpow_natCast u n, ← Real.rpow_add hu.1]; congr 1; ring
    have hexp : Real.exp (-X.re) * Real.exp (-(σ + (n : ℝ) - X.re) * u) =
        Real.exp (-(σ + (n : ℝ)) * u) * Real.exp (-X.re * (1 - u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hmul_exp : c n * Real.exp (-X.re) *
          (u ^ (w.re + (n : ℝ) - 1) * (1 - u) * Real.exp (-(σ + (n : ℝ) - X.re) * u)) =
        c n * u ^ (w.re + (n : ℝ) - 1) * (1 - u) *
          (Real.exp (-X.re) * Real.exp (-(σ + (n : ℝ) - X.re) * u)) := by ring
    dsimp only [c] at hmul_exp; rw [hmul_exp, hupow, hexp]; ring
  have h_bound : ∀ n, ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F n u‖ ≤ B n u := fun n ↦ by
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
    obtain ⟨hu0, hu1⟩ := hu hmem
    have hc_nn : 0 ≤ c n := by dsimp only [c]; positivity
    dsimp only [F, B]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hc_nn,
      norm_exp, neg_re, norm_cpow_eq_rpow_re_of_pos hu0,
      show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu1.le), norm_exp]
    have hre_exp : (-(w + (n : ℂ)) * (u : ℂ)).re = -(σ + (n : ℝ) - X.re) * u := by
      rw [show -(w + (n : ℂ)) * (u : ℂ) = (u : ℂ) * (X - (σ : ℂ) - (n : ℂ)) by dsimp only [w]; ring,
        re_ofReal_mul]; simp only [sub_re, ofReal_re, natCast_re]; ring
    rw [hre_exp, show (w + (n : ℂ) - 1).re = w.re + (n : ℝ) - 1 by simp]
  have h_sum_B : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → Summable (fun n ↦ B n u) := by
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem using (hB_hasSum u (hu hmem)).summable
  have h_int_B : IntervalIntegrable (fun u ↦ ∑' n, B n u) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (w.re - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : ContinuousOn (fun u : ℝ ↦ Real.exp (-X.re * (1 - u))) (Set.uIcc 0 1) := by fun_prop
    have hint_lim : IntervalIntegrable
        (fun u : ℝ ↦ Real.exp (-X.re * (1 - u)) * u ^ (w.re - 1)) volume 0 1 := by
      simpa only [mul_comm] using h1.mul_continuousOn h2
    refine hint_lim.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
      using (hB_hasSum u (hu hmem)).tsum_eq.symm
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n ↦ F n u) (exp (-X * (1 - (u : ℂ))) * (u : ℂ) ^ (w - 1)) := by
    filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
    obtain ⟨hu0, hu1⟩ := hu hmem
    have hpartC : HasSum
        (fun n : ℕ ↦ (((c n * u ^ n * (1 - u) * Real.exp (-(σ + (n : ℝ)) * u) : ℝ)) : ℂ))
        ((1 : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr (Real.hasSum_borelTanner_partition_of_unity σ ⟨hu0.le, hu1⟩)
    rw [ofReal_one] at hpartC
    have hmul := hpartC.mul_right (exp (-X * (1 - (u : ℂ))) * (u : ℂ) ^ (w - 1))
    rw [one_mul] at hmul; refine hmul.congr_fun fun n ↦ ?_
    dsimp only [F]
    have hupow : (u : ℂ) ^ (w + (n : ℂ) - 1) = (u : ℂ) ^ n * (u : ℂ) ^ (w - 1) := by
      rw [← cpow_natCast (u : ℂ) n, ← cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
    have hexp : exp (-X) * exp (-(w + (n : ℂ)) * (u : ℂ)) =
        (Real.exp (-(σ + (n : ℝ)) * u) : ℂ) * exp (-X * (1 - (u : ℂ))) := by
      rw [ofReal_exp, ← exp_add, ← exp_add]; congr 1; dsimp only [w]; push_cast; ring
    have hmul_exp : (c n : ℂ) * exp (-X) *
          ((u : ℂ) ^ (w + (n : ℂ) - 1) * (1 - (u : ℂ)) * exp (-(w + (n : ℂ)) * (u : ℂ))) =
        (c n : ℂ) * (u : ℂ) ^ (w + (n : ℂ) - 1) * (1 - (u : ℂ)) *
          (exp (-X) * exp (-(w + (n : ℂ)) * (u : ℂ))) := by ring
    rw [hmul_exp, hupow, hexp]; push_cast; ring
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound h_sum_B
    h_int_B h_lim).congr_fun fun n ↦ ?_
  dsimp only [F, c]
  rw [intervalIntegral.integral_const_mul, integral_cpow_mul_one_sub_mul_exp_neg (hwn_re n)]
  have hwn_eq : w + (n : ℂ) = (σ : ℂ) + (n : ℂ) - X := by dsimp only [w]; ring
  have hexp_cancel : (Real.exp (-(σ + (n : ℝ))) : ℂ) = exp (-X) * exp (-(w + (n : ℂ))) := by
    rw [ofReal_exp, ← exp_add]; congr 1; dsimp only [w]; push_cast; ring
  rw [hwn_eq] at hexp_cancel ⊢
  rw [ofReal_mul, hexp_cancel, div_eq_mul_inv]; ring

/-- `tsum` form of `Complex.hasSum_borelTanner_div_sub_eq_kummerM` for `0 < σ` and `X.re < σ`. -/
theorem tsum_borelTanner_div_sub_eq_kummerM {σ : ℝ} (hσ : 0 < σ) {X : ℂ} (hX : X.re < σ) :
    (∑' n : ℕ, (((σ + (n : ℝ)) ^ n / (n ! : ℝ) * Real.exp (-(σ + (n : ℝ))) : ℝ) : ℂ) /
        ((σ : ℂ) + (n : ℂ) - X)) =
      ((σ : ℂ) - X)⁻¹ * kummerM 1 ((σ : ℂ) - X + 1) (-X) :=
  (hasSum_borelTanner_div_sub_eq_kummerM hσ hX).tsum_eq

end

end Complex

namespace Real

noncomputable section

/-- **Real Borel–Tanner Kummer–pole expansion**: for `0 < σ` and `X < σ`,
`HasSum (fun n ↦ (σ + n) ^ n / n! * exp (-(σ + n)) / (σ + n - X))`
`((σ - X)⁻¹ * Real.kummerM 1 (σ - X + 1) (-X))`. -/
theorem hasSum_borelTanner_div_sub_eq_kummerM {σ X : ℝ} (hσ : 0 < σ) (hX : X < σ) :
    HasSum (fun n : ℕ ↦
      (σ + (n : ℝ)) ^ n / (n ! : ℝ) * exp (-(σ + (n : ℝ))) / (σ + (n : ℝ) - X))
      ((σ - X)⁻¹ * kummerM 1 (σ - X + 1) (-X)) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_borelTanner_div_sub_eq_kummerM hσ (X := (X : ℂ)) (by simpa using hX))
  have hall : ((σ : ℂ) - (X : ℂ))⁻¹ *
      Complex.kummerM 1 ((σ : ℂ) - (X : ℂ) + 1) (-(X : ℂ)) =
      (((σ - X)⁻¹ * kummerM 1 (σ - X + 1) (-X) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← complex_kummerM_ofReal]; push_cast; rfl
  rw [hall, Complex.ofReal_re] at hC
  refine hC.congr_fun fun n ↦ ?_
  have hden : (σ : ℂ) + (n : ℂ) - (X : ℂ) = ((σ + (n : ℝ) - X : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, ← Complex.ofReal_div, Complex.ofReal_re]

/-- `tsum` form of `Real.hasSum_borelTanner_div_sub_eq_kummerM` for `0 < σ` and `X < σ`. -/
theorem tsum_borelTanner_div_sub_eq_kummerM {σ X : ℝ} (hσ : 0 < σ) (hX : X < σ) :
    (∑' n : ℕ, (σ + (n : ℝ)) ^ n / (n ! : ℝ) * exp (-(σ + (n : ℝ))) / (σ + (n : ℝ) - X)) =
      (σ - X)⁻¹ * kummerM 1 (σ - X + 1) (-X) :=
  (hasSum_borelTanner_div_sub_eq_kummerM hσ hX).tsum_eq

/-- Summability of the real Borel–Tanner Kummer series for `0 < σ` and `X < σ`. -/
theorem summable_borelTanner_div_sub {σ X : ℝ} (hσ : 0 < σ) (hX : X < σ) :
    Summable fun n : ℕ ↦
      (σ + (n : ℝ)) ^ n / (n ! : ℝ) * exp (-(σ + (n : ℝ))) / (σ + (n : ℝ) - X) :=
  (hasSum_borelTanner_div_sub_eq_kummerM hσ hX).summable

end

end Real
