module

public import PaperLib.Combinatorics.Enumerative.BellComposition
public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

/-!
# Ward Numbers, Total Ward Numbers, and Multivariate Ward Polynomials

This module develops the combinatorics, algebra, and formal power series generating theory of
Ward numbers $W(n, k) = S_2(n + k, k)$ (OEIS A269939), total Ward numbers
$W_n = \sum_{k=1}^{n} W(n, k)$ (the phylogenetic-tree / Schröder fourth-problem sequence OEIS
A000311 shifted by index), multivariate Ward polynomials $W_{n, k}(a_1, a_2, \dots)$ over an
arbitrary commutative $\mathbb{Q}$-algebra, and their exponential generating series.

## Main declarations

- `Nat.wardNumber`, `Nat.wardNumber_def`, `Nat.wardNumber_zero_zero`,
  `Nat.wardNumber_zero_succ`, `Nat.wardNumber_succ_zero`, `Nat.wardNumber_eq_zero_of_lt`,
  `Nat.wardNumber_one_right`, `Nat.wardNumber_self`, `Nat.wardNumber_pos`,
  `Nat.wardNumber_pos_iff`, `Nat.wardNumber_succ_succ`: Ward numbers $W(n, k)$, boundary values,
  closed forms, positivity characterization, and triangular recurrence.
- `Nat.totalWardNumber`, `Nat.totalWardNumber_def`, `Nat.totalWardNumber_zero`,
  `Nat.totalWardNumber_eq_sum_range`, plus exact numerical evaluations up to $n = 6$: total Ward
  numbers and exact low-degree table entries.
- `Combinatorics.wardPoly`, `Combinatorics.wardPoly_def`, `Combinatorics.wardPoly_zero_zero`,
  `Combinatorics.wardPoly_succ_zero`, `Combinatorics.wardPoly_zero_succ`,
  `Combinatorics.wardPoly_eq_zero_of_lt`, `Combinatorics.wardPoly_one`,
  `Combinatorics.wardPoly_self`, `Combinatorics.wardPoly_congr`,
  `Combinatorics.wardPoly_congr_sub`, `Combinatorics.map_wardPoly`, `Combinatorics.wardPoly_smul`,
  `Combinatorics.wardPoly_pow_mul`, `Combinatorics.wardPoly_eq_sum_piAntidiag`,
  `Combinatorics.wardPoly_eq_sum_piAntidiag_Icc`, `Combinatorics.wardPoly_succ_succ`,
  `Combinatorics.wardPoly_const_one`, plus concrete evaluations $W_{1, 1}$ through $W_{5, 5}$:
  multivariate Ward polynomials, symmetries, multinomial expansion, convolution recurrence, and
  specialization to Ward numbers.
- `PowerSeries.wardGenSeries`, `PowerSeries.wardGenSeries_def`,
  `PowerSeries.coeff_wardGenSeries_zero`, `PowerSeries.coeff_wardGenSeries_succ`,
  `PowerSeries.constantCoeff_wardGenSeries`, `PowerSeries.map_wardGenSeries`,
  `PowerSeries.hasSubst_wardGenSeries`, `PowerSeries.X_mul_wardGenSeries_const_one`,
  `PowerSeries.inv_factorial_smul_wardGenSeries_pow`,
  `PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow`,
  `Combinatorics.exists_wardPoly_witness`: formal Ward generating series, power identity, and
  rational non-vacuity witness.

## References

* Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*,
  arXiv:2510.24866 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries

/-! ### Ward numbers and total Ward numbers -/

namespace Nat

/-- The Ward number $W(n, k) = S_2(n + k, k)$ (OEIS A269939), indexing partitions of an
$(n + k)$-element set into $k$ subsets of cardinality at least $2$ (equivalently, phylogenetic
trees with $n + 1$ labeled leaves and $k$ internal vertices). -/
def wardNumber (n k : ℕ) : ℕ :=
  stirlingSecondAssoc2 (n + k) k

/-- Definitional unfolding of `Nat.wardNumber`. -/
theorem wardNumber_def (n k : ℕ) : wardNumber n k = stirlingSecondAssoc2 (n + k) k := by
  rfl

/-- Base evaluation $W(0, 0) = 1$. -/
@[simp]
theorem wardNumber_zero_zero : wardNumber 0 0 = 1 := by
  rw [wardNumber_def, zero_add, stirlingSecondAssoc2_zero_zero]

/-- Boundary vanishing $W(0, k + 1) = 0$. -/
@[simp]
theorem wardNumber_zero_succ (k : ℕ) : wardNumber 0 (k + 1) = 0 := by
  rw [wardNumber_def, zero_add]
  exact stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega)

/-- Boundary vanishing $W(n + 1, 0) = 0$. -/
@[simp]
theorem wardNumber_succ_zero (n : ℕ) : wardNumber (n + 1) 0 = 0 := by
  rw [wardNumber_def, add_zero, stirlingSecondAssoc2_succ_zero]

/-- Vanishing above the diagonal: $W(n, k) = 0$ whenever $n < k$. -/
theorem wardNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : wardNumber n k = 0 := by
  rw [wardNumber_def]
  exact stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega)

/-- First-column evaluation: $W(n, 1) = 1$ for all $n \ge 1$. -/
theorem wardNumber_one_right {n : ℕ} (hn : 1 ≤ n) : wardNumber n 1 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [wardNumber_def]; decide
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [wardNumber_def] at ih ⊢
    rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, stirlingSecondAssoc2_add_two_succ,
      stirlingSecondAssoc2_succ_zero, mul_zero, add_zero, Nat.zero_add, one_mul]
    exact ih

/-- Diagonal evaluation $W(n, n) = \frac{(2 n)!}{2^n n!}$ for all $n \in \mathbb{N}$. -/
theorem wardNumber_self (n : ℕ) :
    wardNumber n n = (2 * n).factorial / (2 ^ n * n.factorial) := by
  rw [wardNumber_def, ← two_mul, stirlingSecondAssoc2_two_mul]

/-- Positivity $W(n, k) > 0$ for all $1 \le k \le n$. -/
theorem wardNumber_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < wardNumber n k := by
  rw [wardNumber_def]
  exact stirlingSecondAssoc2_pos hk (by omega)

/-- Exact positivity criterion for `Nat.wardNumber`: $W(n, k) > 0$ if and only if either
$(n, k) = (0, 0)$ or $1 \le k \le n$. -/
theorem wardNumber_pos_iff (n k : ℕ) :
    0 < wardNumber n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  rw [wardNumber_def, stirlingSecondAssoc2_pos_iff]
  omega

/-- Triangular recurrence for Ward numbers:
$W(n + 1, k + 1) = (k + 1) W(n, k + 1) + (n + k + 1) W(n, k)$. -/
theorem wardNumber_succ_succ (n k : ℕ) :
    wardNumber (n + 1) (k + 1) =
      (k + 1) * wardNumber n (k + 1) + (n + k + 1) * wardNumber n k := by
  rw [wardNumber_def, wardNumber_def, wardNumber_def,
    show n + 1 + (k + 1) = (n + k) + 2 by omega, stirlingSecondAssoc2_add_two_succ,
    show n + k + 1 = n + (k + 1) by omega]

/-- The $n$-th total Ward number $W_n = \sum_{k = 1}^{n} W(n, k)$, giving the $n$-th positive row
sum of the Ward triangle (matching OEIS A000311 shifted by one: $1, 4, 26, 236, 2752, 39208$ for
$n = 1, \dots, 6$, preceded by $W(0, 0) = 1$). -/
def totalWardNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, wardNumber n k

/-- Definitional unfolding of `Nat.totalWardNumber`. -/
theorem totalWardNumber_def (n : ℕ) :
    totalWardNumber n = ∑ k ∈ Finset.Icc 1 n, wardNumber n k := by
  rfl

/-- Base evaluation $W_0 = 0$. -/
@[simp]
theorem totalWardNumber_zero : totalWardNumber 0 = 0 := by
  simp [totalWardNumber_def]

/-- For $n \ge 1$, `Nat.totalWardNumber n` equals the full row sum $\sum_{k=0}^{n} W(n, k)$. -/
theorem totalWardNumber_eq_sum_range {n : ℕ} (hn : 1 ≤ n) :
    totalWardNumber n = ∑ k ∈ Finset.range (n + 1), wardNumber n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [totalWardNumber_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)),
    wardNumber_succ_zero, zero_add,
    show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext; simp]

/-- Exact value $W(1, 1) = 1$. -/
theorem wardNumber_one_one : wardNumber 1 1 = 1 :=
  wardNumber_one_right (by decide)

/-- Exact value $W(2, 2) = 3$. -/
theorem wardNumber_two_two : wardNumber 2 2 = 3 := by
  rw [wardNumber_succ_succ, wardNumber_eq_zero_of_lt (by decide),
    wardNumber_one_right (by decide)]

/-- Exact value $W(3, 2) = 10$. -/
theorem wardNumber_three_two : wardNumber 3 2 = 10 := by
  rw [wardNumber_succ_succ, wardNumber_two_two, wardNumber_one_right (by decide)]

/-- Exact value $W(3, 3) = 15$. -/
theorem wardNumber_three_three : wardNumber 3 3 = 15 := by
  rw [wardNumber_succ_succ, wardNumber_eq_zero_of_lt (by decide), wardNumber_two_two]

/-- Exact value $W(4, 2) = 25$. -/
theorem wardNumber_four_two : wardNumber 4 2 = 25 := by
  rw [wardNumber_succ_succ, wardNumber_three_two, wardNumber_one_right (by decide)]

/-- Exact value $W(4, 3) = 105$. -/
theorem wardNumber_four_three : wardNumber 4 3 = 105 := by
  rw [wardNumber_succ_succ, wardNumber_three_three, wardNumber_three_two]

/-- Exact value $W(4, 4) = 105$. -/
theorem wardNumber_four_four : wardNumber 4 4 = 105 := by
  rw [wardNumber_succ_succ, wardNumber_eq_zero_of_lt (by decide), wardNumber_three_three]

/-- Exact value $W(5, 2) = 56$. -/
theorem wardNumber_five_two : wardNumber 5 2 = 56 := by
  rw [wardNumber_succ_succ, wardNumber_four_two, wardNumber_one_right (by decide)]

/-- Exact value $W(5, 3) = 490$. -/
theorem wardNumber_five_three : wardNumber 5 3 = 490 := by
  rw [wardNumber_succ_succ, wardNumber_four_three, wardNumber_four_two]

/-- Exact value $W(5, 4) = 1260$. -/
theorem wardNumber_five_four : wardNumber 5 4 = 1260 := by
  rw [wardNumber_succ_succ, wardNumber_four_four, wardNumber_four_three]

/-- Exact value $W(5, 5) = 945$. -/
theorem wardNumber_five_five : wardNumber 5 5 = 945 := by
  rw [wardNumber_succ_succ, wardNumber_eq_zero_of_lt (by decide), wardNumber_four_four]

/-- Exact value $W(6, 2) = 119$. -/
theorem wardNumber_six_two : wardNumber 6 2 = 119 := by
  rw [wardNumber_succ_succ, wardNumber_five_two, wardNumber_one_right (by decide)]

/-- Exact value $W(6, 3) = 1918$. -/
theorem wardNumber_six_three : wardNumber 6 3 = 1918 := by
  rw [wardNumber_succ_succ, wardNumber_five_three, wardNumber_five_two]

/-- Exact value $W(6, 4) = 9450$. -/
theorem wardNumber_six_four : wardNumber 6 4 = 9450 := by
  rw [wardNumber_succ_succ, wardNumber_five_four, wardNumber_five_three]

/-- Exact value $W(6, 5) = 17325$. -/
theorem wardNumber_six_five : wardNumber 6 5 = 17325 := by
  rw [wardNumber_succ_succ, wardNumber_five_five, wardNumber_five_four]

/-- Exact value $W(6, 6) = 10395$. -/
theorem wardNumber_six_six : wardNumber 6 6 = 10395 := by
  rw [wardNumber_succ_succ, wardNumber_eq_zero_of_lt (by decide), wardNumber_five_five]

/-- Exact value $W_1 = 1$. -/
theorem totalWardNumber_one : totalWardNumber 1 = 1 := by
  rw [totalWardNumber_def, Finset.Icc_self, Finset.sum_singleton,
    wardNumber_one_right (by decide)]

/-- Exact value $W_2 = 4$. -/
theorem totalWardNumber_two : totalWardNumber 2 = 4 := by
  rw [totalWardNumber_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    wardNumber_one_right (by decide), wardNumber_two_two]

/-- Exact value $W_3 = 26$. -/
theorem totalWardNumber_three : totalWardNumber 3 = 26 := by
  rw [totalWardNumber_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardNumber_one_right (by decide), wardNumber_three_two, wardNumber_three_three]
  norm_num

/-- Exact value $W_4 = 236$. -/
theorem totalWardNumber_four : totalWardNumber 4 = 236 := by
  rw [totalWardNumber_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardNumber_one_right (by decide), wardNumber_four_two, wardNumber_four_three,
    wardNumber_four_four]
  norm_num

/-- Exact value $W_5 = 2752$. -/
theorem totalWardNumber_five : totalWardNumber 5 = 2752 := by
  rw [totalWardNumber_def, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardNumber_one_right (by decide), wardNumber_five_two, wardNumber_five_three,
    wardNumber_five_four, wardNumber_five_five]
  norm_num

/-- Exact value $W_6 = 39208$. -/
theorem totalWardNumber_six : totalWardNumber 6 = 39208 := by
  rw [totalWardNumber_def, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardNumber_one_right (by decide), wardNumber_six_two, wardNumber_six_three,
    wardNumber_six_four, wardNumber_six_five, wardNumber_six_six]
  norm_num

end Nat

/-! ### Multivariate Ward polynomials -/

namespace Combinatorics

section WardPoly

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The multivariate Ward polynomial $W_{n, k}(a_1, a_2, \dots)$ over a commutative
$\mathbb{Q}$-algebra $R$, defined by factorial and index-shift rescaling of
`Combinatorics.incompleteBellPoly`:
$W_{n, k}(a) = \frac{(n + k)!}{n!} B_{n, k}(a_1 / 2, a_2 / 3, \dots)$. -/
def wardPoly (n k : ℕ) (a : ℕ → R) : R :=
  algebraMap ℚ R (((n + k).factorial : ℚ) / (n.factorial : ℚ)) *
    incompleteBellPoly n k (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m)

/-- Definitional unfolding of `Combinatorics.wardPoly`. -/
theorem wardPoly_def (n k : ℕ) (a : ℕ → R) :
    wardPoly n k a =
      algebraMap ℚ R (((n + k).factorial : ℚ) / (n.factorial : ℚ)) *
        incompleteBellPoly n k (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m) := by
  rfl

/-- Base evaluation $W_{0, 0}(a) = 1$. -/
@[simp]
theorem wardPoly_zero_zero (a : ℕ → R) : wardPoly 0 0 a = 1 := by
  rw [wardPoly_def, Nat.add_zero, div_self (by norm_num), map_one, one_mul,
    incompleteBellPoly_zero_zero]

/-- Boundary vanishing $W_{n + 1, 0}(a) = 0$. -/
@[simp]
theorem wardPoly_succ_zero (n : ℕ) (a : ℕ → R) : wardPoly (n + 1) 0 a = 0 := by
  rw [wardPoly_def, incompleteBellPoly_succ_zero, mul_zero]

/-- Boundary vanishing $W_{0, k + 1}(a) = 0$. -/
@[simp]
theorem wardPoly_zero_succ (k : ℕ) (a : ℕ → R) : wardPoly 0 (k + 1) a = 0 := by
  rw [wardPoly_def, incompleteBellPoly_zero_succ, mul_zero]

/-- Vanishing above the diagonal: $W_{n, k}(a) = 0$ whenever $n < k$. -/
theorem wardPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (a : ℕ → R) : wardPoly n k a = 0 := by
  rw [wardPoly_def, incompleteBellPoly_eq_zero_of_lt h, mul_zero]

/-- First-column evaluation: $W_{n, 1}(a) = a_n$ for all $n \ge 1$. -/
theorem wardPoly_one {n : ℕ} (hn : 1 ≤ n) (a : ℕ → R) : wardPoly n 1 a = a n := by
  rw [wardPoly_def, incompleteBellPoly_one hn, ← mul_assoc, ← map_mul]
  have hq : ((n + 1).factorial : ℚ) / (n.factorial : ℚ) * ((n + 1 : ℕ) : ℚ)⁻¹ = 1 := by
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [hq, map_one, one_mul]

/-- Diagonal evaluation $W_{n, n}(a) = W(n, n) a_1^n$ for all $n \in \mathbb{N}$. -/
theorem wardPoly_self (n : ℕ) (a : ℕ → R) :
    wardPoly n n a = (Nat.wardNumber n n : R) * a 1 ^ n := by
  rw [wardPoly_def, incompleteBellPoly_self, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
    Nat.wardNumber_self]
  have hdiv : 2 ^ n * n.factorial ∣ (2 * n).factorial := by
    refine ⟨Nat.stirlingSecondAssoc2 (2 * n) n, ?_⟩
    rw [mul_comm (2 ^ n * n.factorial), Nat.stirlingSecondAssoc2_two_mul_mul n]
  have hnat_q : (((2 * n).factorial / (2 ^ n * n.factorial) : ℕ) : ℚ) =
      ((2 * n).factorial : ℚ) / ((2 ^ n * n.factorial : ℕ) : ℚ) :=
    Nat.cast_div hdiv (Nat.cast_ne_zero.mpr
      (Nat.mul_pos (pow_pos (by decide) n) (Nat.factorial_pos n)).ne')
  have hq : ((n + n).factorial : ℚ) / (n.factorial : ℚ) * (((1 + 1 : ℕ) : ℚ)⁻¹) ^ n =
      (((2 * n).factorial / (2 ^ n * n.factorial) : ℕ) : ℚ) := by
    have h2 : (((1 + 1 : ℕ) : ℚ)⁻¹) = (2 : ℚ)⁻¹ := by norm_num
    rw [hnat_q, ← two_mul, h2]
    push_cast
    field_simp
    rw [← mul_pow]
    norm_num
  rw [hq, map_natCast]

/-- Support congruence: $W_{n, k}(a)$ depends only on $a_1, \dots, a_n$. -/
theorem wardPoly_congr {n k : ℕ} {a b : ℕ → R} (h : ∀ m, 1 ≤ m → m ≤ n → a m = b m) :
    wardPoly n k a = wardPoly n k b := by
  rw [wardPoly_def, wardPoly_def]
  exact congrArg _ (incompleteBellPoly_congr fun m hm1 hmn ↦ by rw [h m hm1 hmn])

/-- Sharp active-variable support: for $1 \le k \le n$, $W_{n, k}(a)$ depends only on
$a_1, \dots, a_{n - k + 1}$. -/
theorem wardPoly_congr_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {a b : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → a m = b m) :
    wardPoly n k a = wardPoly n k b := by
  rw [wardPoly_def, wardPoly_def]
  exact congrArg _ (incompleteBellPoly_congr_sub hk hkn fun m hm1 hm2 ↦ by rw [h m hm1 hm2])

/-- Ring homomorphism compatibility of `Combinatorics.wardPoly`. -/
theorem map_wardPoly {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n k : ℕ) (a : ℕ → R) :
    f (wardPoly n k a) = wardPoly n k (fun m ↦ f (a m)) := by
  rw [wardPoly_def, wardPoly_def, map_mul, RingHom.map_rat_algebraMap, map_incompleteBellPoly]
  congr 2
  ext m
  rw [map_mul, RingHom.map_rat_algebraMap]

/-- Homogeneity in the variable sequence: $W_{n, k}(c a) = c^k W_{n, k}(a)$. -/
theorem wardPoly_smul (n k : ℕ) (c : R) (a : ℕ → R) :
    wardPoly n k (fun m ↦ c * a m) = c ^ k * wardPoly n k a := by
  rw [wardPoly_def, wardPoly_def]
  have hfun : (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * (c * a m)) =
      fun m ↦ c * (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m) := by
    ext m; ring
  rw [hfun, incompleteBellPoly_smul]
  ring

/-- Weight homogeneity: $W_{n, k}(r^m a_m) = r^n W_{n, k}(a)$. -/
theorem wardPoly_pow_mul (n k : ℕ) (r : R) (a : ℕ → R) :
    wardPoly n k (fun m ↦ r ^ m * a m) = r ^ n * wardPoly n k a := by
  rw [wardPoly_def, wardPoly_def]
  have hfun : (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * (r ^ m * a m)) =
      fun m ↦ r ^ m * (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m) := by
    ext m; ring
  rw [hfun, incompleteBellPoly_pow_mul]
  ring

/-- Explicit multinomial-partition expansion of $W_{n, k}(a)$: for $k \le n$ and
$n - k + 1 \le M$,
$W_{n, k}(a) = \sum_{\substack{\sum_{i=1}^M l_i = k \\ \sum_{i=1}^M i l_i = n}}
\frac{(n + k)!}{\prod_{i=1}^M l_i!} \prod_{i=1}^M \left(\frac{a_i}{(i + 1)!}\right)^{l_i}$. -/
theorem wardPoly_eq_sum_piAntidiag {n k M : ℕ} (hk : k ≤ n) (hM : n - k + 1 ≤ M)
    (a : ℕ → R) :
    wardPoly n k a =
      ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 M) k).filter
          (fun l ↦ ∑ i ∈ Finset.Icc 1 M, i * l i = n),
        algebraMap ℚ R
            (((n + k).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ))) *
          ∏ i ∈ Finset.Icc 1 M,
            (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * a i) ^ l i := by
  rw [wardPoly_def, incompleteBellPoly_eq_sum_piAntidiag hk hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq :
      (((n + k).factorial : ℚ) / (n.factorial : ℚ)) *
          ((n.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ))) =
        ((n + k).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ)) := by
    field_simp
  rw [← mul_assoc, ← map_mul, hq]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [← mul_inv, Nat.factorial_succ i]
  push_cast
  ring_nf

/-- Tight-cutoff multinomial-partition expansion of $W_{n, k}(a)$ at $M = n - k + 1$. -/
theorem wardPoly_eq_sum_piAntidiag_Icc {n k : ℕ} (hk : k ≤ n) (a : ℕ → R) :
    wardPoly n k a =
      ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 (n - k + 1)) k).filter
          (fun l ↦ ∑ i ∈ Finset.Icc 1 (n - k + 1), i * l i = n),
        algebraMap ℚ R
            (((n + k).factorial : ℚ) /
              (∏ i ∈ Finset.Icc 1 (n - k + 1), ((l i).factorial : ℚ))) *
          ∏ i ∈ Finset.Icc 1 (n - k + 1),
            (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * a i) ^ l i :=
  wardPoly_eq_sum_piAntidiag hk le_rfl a

/-- Binomial convolution recurrence for multivariate Ward polynomials: for all
$n, k \in \mathbb{N}$,
$W_{n + 1, k + 1}(a) =
\sum_{i = 1}^{n - k + 1} \binom{n + k + 1}{i} a_i\, W_{n + 1 - i, k}(a)$. -/
theorem wardPoly_succ_succ (n k : ℕ) (a : ℕ → R) :
    wardPoly (n + 1) (k + 1) a =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        ((n + k + 1).choose i : R) * a i * wardPoly (n + 1 - i) k a := by
  by_cases hkn : k ≤ n
  · let y : ℕ → R := fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m
    have h1 :
        ((n + 1 : ℕ) : R) * incompleteBellPoly (n + 1) (k + 1) y =
          ∑ i ∈ Finset.Icc 1 (n - k + 1),
            (i : R) * ((n + 1).choose i : R) * y i * incompleteBellPoly (n + 1 - i) k y := by
      rw [incompleteBellPoly_succ_succ_Icc hkn y, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun i hi ↦ ⟨i - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          by rw [Finset.mem_Icc] at hi; omega⟩, by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j _ ↦ ?_)
      have hchR : ((n + 1 : ℕ) : R) * (n.choose j : R) =
          ((j + 1 : ℕ) : R) * ((n + 1).choose (j + 1) : R) := by
        have hch := Nat.add_one_mul_choose_eq n j
        rw [mul_comm _ (j + 1)] at hch
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hch
      calc
        ((n + 1 : ℕ) : R) * ((n.choose j : R) * y (j + 1) * incompleteBellPoly (n - j) k y)
          = (((n + 1 : ℕ) : R) * (n.choose j : R)) * y (j + 1) *
              incompleteBellPoly (n + 1 - (j + 1)) k y := by rw [Nat.succ_sub_succ]; ring
        _ = ((j + 1 : ℕ) : R) * ((n + 1).choose (j + 1) : R) * y (j + 1) *
              incompleteBellPoly (n + 1 - (j + 1)) k y := by rw [hchR]
        _ = _ := by push_cast; rfl
    have h2 :
        (k + 1 : R) * incompleteBellPoly (n + 1) (k + 1) y =
          ∑ i ∈ Finset.Icc 1 (n - k + 1),
            ((n + 1).choose i : R) * y i * incompleteBellPoly (n + 1 - i) k y := by
      have hs := nsmul_incompleteBellPoly_eq_sum_choose (R := R) (n + 1) k y
      rwa [show n + 1 - k = n - k + 1 by omega] at hs
    have hsum :
        ((n + k + 2 : ℕ) : R) * incompleteBellPoly (n + 1) (k + 1) y =
          ∑ i ∈ Finset.Icc 1 (n - k + 1),
            ((n + 1).choose i : R) * a i * incompleteBellPoly (n + 1 - i) k y := by
      have hadd := congrArg₂ (· + ·) h1 h2
      have hL :
          ((n + 1 : ℕ) : R) * incompleteBellPoly (n + 1) (k + 1) y +
              (k + 1 : R) * incompleteBellPoly (n + 1) (k + 1) y =
            ((n + k + 2 : ℕ) : R) * incompleteBellPoly (n + 1) (k + 1) y := by
        push_cast; ring
      rw [hL, ← Finset.sum_add_distrib] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hyi : ((i + 1 : ℕ) : R) * y i = a i := by
        dsimp [y]
        rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), map_one, one_mul]
      calc
        (i : R) * ((n + 1).choose i : R) * y i * incompleteBellPoly (n + 1 - i) k y +
            ((n + 1).choose i : R) * y i * incompleteBellPoly (n + 1 - i) k y
          = ((n + 1).choose i : R) * (((i + 1 : ℕ) : R) * y i) *
              incompleteBellPoly (n + 1 - i) k y := by push_cast; ring
        _ = ((n + 1).choose i : R) * a i * incompleteBellPoly (n + 1 - i) k y := by rw [hyi]
    have hscaled := congrArg
      (fun r : R ↦ algebraMap ℚ R (((n + k + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) * r)
      hsum
    have hLHS :
        algebraMap ℚ R (((n + k + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) *
            (((n + k + 2 : ℕ) : R) * incompleteBellPoly (n + 1) (k + 1) y) =
          wardPoly (n + 1) (k + 1) a := by
      rw [wardPoly_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 2
      have hfac : (n + 1 + (k + 1)).factorial = (n + k + 2) * (n + k + 1).factorial := by
        rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.factorial_succ]
      rw [hfac]
      push_cast
      ring
    rw [hLHS, Finset.mul_sum] at hscaled
    rw [hscaled]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : i ≤ n + 1 := by omega
    have hi2 : i ≤ n + k + 1 := by omega
    have hc1 : ((n + 1).choose i : ℚ) * (i.factorial : ℚ) * ((n + 1 - i).factorial : ℚ) =
        ((n + 1).factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi1
    have hc2 : ((n + k + 1).choose i : ℚ) * (i.factorial : ℚ) *
        ((n + k + 1 - i).factorial : ℚ) = ((n + k + 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi2
    have hq :
        (((n + k + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) * ((n + 1).choose i : ℚ) =
          ((n + k + 1).choose i : ℚ) *
            (((n + 1 - i + k).factorial : ℚ) / ((n + 1 - i).factorial : ℚ)) := by
      have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hn1 : ((n + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      have hni : ((n + 1 - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - i))
      have hch0 : ((n + 1).choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi1).ne'
      rw [show n + 1 - i + k = n + k + 1 - i by omega, ← hc2, ← hc1]
      field_simp
    calc
      algebraMap ℚ R (((n + k + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) *
          (((n + 1).choose i : R) * a i * incompleteBellPoly (n + 1 - i) k y)
        = algebraMap ℚ R ((((n + k + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) *
            ((n + 1).choose i : ℚ)) * (a i * incompleteBellPoly (n + 1 - i) k y) := by
            rw [map_mul, map_natCast]; ring
      _ = ((n + k + 1).choose i : R) * a i *
            (algebraMap ℚ R (((n + 1 - i + k).factorial : ℚ) / ((n + 1 - i).factorial : ℚ)) *
              incompleteBellPoly (n + 1 - i) k y) := by
            rw [hq, map_mul, map_natCast]; ring
      _ = ((n + k + 1).choose i : R) * a i * wardPoly (n + 1 - i) k a := by rw [← wardPoly_def]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [wardPoly_eq_zero_of_lt (by omega) a, show n - k + 1 = 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, Nat.add_sub_cancel, wardPoly_eq_zero_of_lt hlt a, mul_zero]

/-- Concrete evaluation $W_{1, 1}(a) = a_1$. -/
theorem wardPoly_one_one (a : ℕ → R) : wardPoly 1 1 a = a 1 :=
  wardPoly_one (by decide) a

/-- Concrete evaluation $W_{2, 1}(a) = a_2$. -/
theorem wardPoly_two_one (a : ℕ → R) : wardPoly 2 1 a = a 2 :=
  wardPoly_one (by decide) a

/-- Concrete evaluation $W_{2, 2}(a) = 3 a_1^2$. -/
theorem wardPoly_two_two (a : ℕ → R) : wardPoly 2 2 a = 3 * a 1 ^ 2 := by
  rw [wardPoly_self, Nat.wardNumber_two_two]; norm_num

/-- Concrete evaluation $W_{3, 1}(a) = a_3$. -/
theorem wardPoly_three_one (a : ℕ → R) : wardPoly 3 1 a = a 3 :=
  wardPoly_one (by decide) a

/-- Concrete evaluation $W_{3, 2}(a) = 10 a_1 a_2$. -/
theorem wardPoly_three_two (a : ℕ → R) : wardPoly 3 2 a = 10 * a 1 * a 2 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (2 - 1 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide), wardPoly_two_one, wardPoly_one_one]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{3, 3}(a) = 15 a_1^3$. -/
theorem wardPoly_three_three (a : ℕ → R) : wardPoly 3 3 a = 15 * a 1 ^ 3 := by
  rw [wardPoly_self, Nat.wardNumber_three_three]; norm_num

/-- Concrete evaluation $W_{4, 1}(a) = a_4$. -/
theorem wardPoly_four_one (a : ℕ → R) : wardPoly 4 1 a = a 4 :=
  wardPoly_one (by decide) a

/-- Concrete evaluation $W_{4, 2}(a) = 15 a_1 a_3 + 10 a_2^2$. -/
theorem wardPoly_four_two (a : ℕ → R) : wardPoly 4 2 a = 15 * a 1 * a 3 + 10 * a 2 ^ 2 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (3 - 1 + 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardPoly_three_one, wardPoly_two_one, wardPoly_one_one]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{4, 3}(a) = 105 a_1^2 a_2$. -/
theorem wardPoly_four_three (a : ℕ → R) : wardPoly 4 3 a = 105 * a 1 ^ 2 * a 2 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (3 - 2 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide), wardPoly_three_two, wardPoly_two_two]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{4, 4}(a) = 105 a_1^4$. -/
theorem wardPoly_four_four (a : ℕ → R) : wardPoly 4 4 a = 105 * a 1 ^ 4 := by
  rw [wardPoly_self, Nat.wardNumber_four_four]; norm_num

/-- Concrete evaluation $W_{5, 1}(a) = a_5$. -/
theorem wardPoly_five_one (a : ℕ → R) : wardPoly 5 1 a = a 5 :=
  wardPoly_one (by decide) a

/-- Concrete evaluation $W_{5, 2}(a) = 21 a_1 a_4 + 35 a_2 a_3$. -/
theorem wardPoly_five_two (a : ℕ → R) : wardPoly 5 2 a = 21 * a 1 * a 4 + 35 * a 2 * a 3 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (4 - 1 + 1) = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardPoly_four_one, wardPoly_three_one, wardPoly_two_one, wardPoly_one_one]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{5, 3}(a) = 210 a_1^2 a_3 + 280 a_1 a_2^2$. -/
theorem wardPoly_five_three (a : ℕ → R) :
    wardPoly 5 3 a = 210 * a 1 ^ 2 * a 3 + 280 * a 1 * a 2 ^ 2 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (4 - 2 + 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wardPoly_four_two, wardPoly_three_two, wardPoly_two_two]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{5, 4}(a) = 1260 a_1^3 a_2$. -/
theorem wardPoly_five_four (a : ℕ → R) : wardPoly 5 4 a = 1260 * a 1 ^ 3 * a 2 := by
  rw [wardPoly_succ_succ, show Finset.Icc 1 (4 - 3 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide), wardPoly_four_three, wardPoly_three_three]
  norm_num [Nat.choose]; ring

/-- Concrete evaluation $W_{5, 5}(a) = 945 a_1^5$. -/
theorem wardPoly_five_five (a : ℕ → R) : wardPoly 5 5 a = 945 * a 1 ^ 5 := by
  rw [wardPoly_self, Nat.wardNumber_five_five]; norm_num

end WardPoly

end Combinatorics

/-! ### Formal Ward generating series -/

namespace PowerSeries

section WardGenSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal Ward exponential generating series
$\mathcal{W}_a(X) = \sum_{n = 1}^{\infty} \frac{a_n}{(n + 1)!} X^n$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
def wardGenSeries (a : ℕ → R) : R⟦X⟧ :=
  expGenSeries (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m)

/-- Definitional unfolding of `PowerSeries.wardGenSeries`. -/
theorem wardGenSeries_def (a : ℕ → R) :
    wardGenSeries a = expGenSeries (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m) := by
  rfl

/-- Zeroth coefficient of `PowerSeries.wardGenSeries`. -/
@[simp, grind =]
theorem coeff_wardGenSeries_zero (a : ℕ → R) : coeff 0 (wardGenSeries a) = 0 := by
  rw [wardGenSeries_def, coeff_expGenSeries_zero]

/-- Successor coefficient $[X^{n+1}] \mathcal{W}_a(X) = \frac{a_{n+1}}{(n + 2)!}$. -/
@[simp, grind =]
theorem coeff_wardGenSeries_succ (n : ℕ) (a : ℕ → R) :
    coeff (n + 1) (wardGenSeries a) =
      algebraMap ℚ R (((n + 2).factorial : ℚ)⁻¹) * a (n + 1) := by
  rw [wardGenSeries_def, coeff_expGenSeries_succ, ← mul_assoc, ← map_mul]
  congr 2
  rw [← mul_inv, Nat.factorial_succ (n + 1)]
  push_cast
  ring

/-- Constant term of `PowerSeries.wardGenSeries` vanishes. -/
@[simp]
theorem constantCoeff_wardGenSeries (a : ℕ → R) : constantCoeff (wardGenSeries a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wardGenSeries_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.wardGenSeries`. -/
@[simp]
theorem map_wardGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (a : ℕ → R) :
    map f (wardGenSeries a) = wardGenSeries (fun m ↦ f (a m)) := by
  rw [wardGenSeries_def, wardGenSeries_def, map_expGenSeries]
  congr 1
  ext m
  rw [map_mul, RingHom.map_rat_algebraMap]

/-- `PowerSeries.wardGenSeries a` has zero constant term and is therefore substitutable. -/
theorem hasSubst_wardGenSeries (a : ℕ → R) : HasSubst (wardGenSeries a) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_wardGenSeries a)

/-- Specialization of `PowerSeries.wardGenSeries` to the all-ones sequence:
$X \, \mathcal{W}_1(X) = \exp(X) - 1 - X$. -/
theorem X_mul_wardGenSeries_const_one :
    (X : R⟦X⟧) * wardGenSeries (fun _ ↦ (1 : R)) = exp R - 1 - X := by
  ext m
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [coeff_succ_X_mul, coeff_wardGenSeries_succ, mul_one, map_sub, map_sub,
      coeff_exp, coeff_one, coeff_X]
    simp

/-- Generating identity for multivariate Ward polynomials:
$\frac{1}{k!} \mathcal{W}_a(X)^k = \sum_{n=0}^{\infty} \frac{W_{n, k}(a)}{(n + k)!} X^n$. -/
theorem inv_factorial_smul_wardGenSeries_pow (k : ℕ) (a : ℕ → R) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (wardGenSeries a) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (((n + k).factorial : ℚ)⁻¹) * Combinatorics.wardPoly n k a := by
  ext n
  rw [coeff_smul, smul_eq_mul, wardGenSeries_def]
  have hbell := coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * a m)
  rw [coeff_smul, smul_eq_mul] at hbell
  rw [hbell, coeff_mk, Combinatorics.wardPoly_def]
  rw [← mul_assoc (algebraMap ℚ R (((n + k).factorial : ℚ)⁻¹)), ← map_mul]
  congr 2
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk0 : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  field_simp

/-- Coefficient extraction for `PowerSeries.wardGenSeries`:
$(n + k)!\, [X^n]\!\left(\frac{1}{k!} \mathcal{W}_a(X)^k\right) = W_{n, k}(a)$. -/
theorem coeff_inv_factorial_smul_wardGenSeries_pow (n k : ℕ) (a : ℕ → R) :
    ((n + k).factorial : R) *
        coeff n (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (wardGenSeries a) ^ k) =
      Combinatorics.wardPoly n k a := by
  rw [inv_factorial_smul_wardGenSeries_pow, coeff_mk, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))), map_one, one_mul]

end WardGenSeries

end PowerSeries

/-! ### Ward-number specialization and non-vacuity witness -/

namespace Combinatorics

private lemma coeff_add_X_pow_mul {R : Type*} [CommRing R] (k n : ℕ) (F : R⟦X⟧) :
    PowerSeries.coeff (n + k) ((PowerSeries.X : R⟦X⟧) ^ k * F) = PowerSeries.coeff n F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, show n + (k + 1) = (n + k) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, ih]

/-- All-ones specialization of multivariate Ward polynomials:
$W_{n, k}(1, 1, \dots) = W(n, k)$ for all $n, k \in \mathbb{N}$. -/
theorem wardPoly_const_one {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    wardPoly n k (fun _ ↦ (1 : R)) = (Nat.wardNumber n k : R) := by
  let x₀ : ℕ → R := fun m ↦ if m ≤ 1 then 0 else (1 : R)
  have hx₀ : PowerSeries.expGenSeries x₀ = PowerSeries.exp R - 1 - PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp [x₀]
    · simp [x₀, PowerSeries.coeff_X]
  have hpow :
      (PowerSeries.X : R⟦X⟧) ^ k *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) •
            (PowerSeries.wardGenSeries (fun _ ↦ (1 : R))) ^ k) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x₀) ^ k := by
    rw [hx₀, ← PowerSeries.X_mul_wardGenSeries_const_one, mul_pow,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff (n + k)) hpow
  rw [coeff_add_X_pow_mul, PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow,
    incompleteBellPoly_zero_first_eq_stirlingSecondAssoc2] at hcoeff
  have hmul := congrArg (fun r : R ↦ ((n + k).factorial : R) * r) hcoeff
  rw [PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))), map_one,
    one_mul] at hmul
  rwa [Nat.wardNumber_def]

/-- Non-vacuity and separation witness on `ℚ`: verifies `Nat.wardNumber 4 2 = 25`,
`Nat.totalWardNumber 3 = 26`, `Nat.totalWardNumber 4 = 236`, the evaluation
$W_{4, 2}(1, 2, 3, \dots) = 85 \ne 25 = W_{4, 2}(1, 1, \dots)$, and the generating-function
coefficient extraction $(4 + 2)!\, [X^4]\!\left(\frac{1}{2!} \mathcal{W}_a(X)^2\right) =
W_{4, 2}(a)$ for $a_m = m$. -/
theorem exists_wardPoly_witness :
    Nontrivial ℚ ∧
      Nat.wardNumber 4 2 = 25 ∧
      Nat.totalWardNumber 3 = 26 ∧
      Nat.totalWardNumber 4 = 236 ∧
      wardPoly 4 2 (fun m ↦ (m : ℚ)) = 85 ∧
      wardPoly 4 2 (fun _ ↦ (1 : ℚ)) = (Nat.wardNumber 4 2 : ℚ) ∧
      ((4 + 2).factorial : ℚ) * PowerSeries.coeff 4
          (algebraMap ℚ ℚ (((Nat.factorial 2 : ℕ) : ℚ)⁻¹) •
            (PowerSeries.wardGenSeries (fun m ↦ (m : ℚ))) ^ 2) = 85 := by
  refine ⟨inferInstance, Nat.wardNumber_four_two, Nat.totalWardNumber_three,
    Nat.totalWardNumber_four, ?_, wardPoly_const_one 4 2, ?_⟩
  · rw [wardPoly_four_two]; norm_num
  · rw [PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow, wardPoly_four_two]; norm_num

end Combinatorics
