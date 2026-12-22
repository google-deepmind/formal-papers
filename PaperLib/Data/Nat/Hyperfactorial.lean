module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hyperfactorials, Superfactorial Duality, and Factorial-Deletion Squares

For `n : ℕ`, the *hyperfactorial* `Nat.hyperfactorial n` (`∏ k ∈ Finset.Icc 1 n, k ^ k`) is dual
to Mathlib's superfactorial `Nat.superFactorial n` (`∏ k ∈ Finset.Icc 1 n, k !`) in the triangular
array of exponents `1, ..., n`. Building on `Mathlib.Data.Nat.Factorial.SuperFactorial`,
`Mathlib.Data.Nat.Factorial.DoubleFactorial`, and `Mathlib.LinearAlgebra.Vandermonde`, this
module establishes:

1. Recursive and finite-product characterizations, positivity, and strict monotonicity on
   `Set.Ici 1` for `Nat.hyperfactorial`, together with the multiplicative duality
   `superFactorial n * hyperfactorial n = (n !) ^ (n + 1)` and the Pascal row-product formula
   `(∏ k ∈ Finset.range (n + 1), n.choose k) * superFactorial n = hyperfactorial n`.
2. Scaling invariance of Vandermonde determinants over arbitrary commutative rings and the closed
   formula `d ^ (n + 1).choose 2 * (Nat.superFactorial n : R)` for affine-progression Vandermonde
   matrices `(a + i * d) ^ j` (specializing at `(a, d) = (0, 1)` to Mathlib's
   `Matrix.det_vandermonde_id_eq_superFactorial`), alongside unconditional double-factorial
   identities and prime-factorization formulas for double factorials, superfactorials, and
   hyperfactorials.
3. The Erdős–Graham / Putnam single-factorial deletion predicate `Nat.HasSquareFactorialDeletion`,
   the exact square quotient identity for `superFactorial (4 * m) / (2 * m)!`, positive deletion
   results for `N = 1`, `N = 2`, and `N = 4 * m` (`1 ≤ m`), and explicit non-square obstructions
   at `N ∈ {0, 3, 5}`.

## Main declarations

* `Nat.hyperfactorial`: recursive definition of `H(n) = ∏ k ∈ Finset.Icc 1 n, k ^ k`, with
  `Nat.hyperfactorial_zero`, `Nat.hyperfactorial_one`, `Nat.hyperfactorial_two`,
  `Nat.hyperfactorial_succ`, `Nat.prod_Icc_pow_self`, `Nat.prod_range_succ_pow_succ`, and
  `Nat.prod_range_pow_self`.
* `Nat.hyperfactorial_pos`, `Nat.one_le_hyperfactorial`,
  `Nat.hyperfactorial_lt_hyperfactorial_succ`, `Nat.hyperfactorial_strictMonoOn`:
  positivity and strict growth of `Nat.hyperfactorial` on `Set.Ici 1`.
* `Nat.superFactorial_mul_hyperfactorial`, `Nat.superFactorial_sub_one_mul_hyperfactorial`:
  exact multiplicative dualities `superFactorial n * hyperfactorial n = (n !) ^ (n + 1)` and
  `superFactorial (n - 1) * hyperfactorial n = (n !) ^ n` (`1 ≤ n`).
* `Nat.prod_choose_mul_superFactorial`, `Nat.superFactorial_dvd_hyperfactorial`,
  `Nat.hyperfactorial_div_superFactorial`, `Nat.superFactorial_le_hyperfactorial`,
  `Nat.superFactorial_eq_hyperfactorial_iff`, `Nat.superFactorial_lt_hyperfactorial`:
  Pascal row-product quotient and sharp comparison between `superFactorial` and `hyperfactorial`.
* `Matrix.det_vandermonde_mul_left`, `Matrix.det_vandermonde_mul_right`,
  `Matrix.det_vandermonde_affine`: scaling law for Vandermonde determinants and determinant of
  the affine-progression Vandermonde matrix `a + i * d`.
* `Nat.factorial_two_mul_add_one`, `Nat.choose_two_mul_succ_mul_factorial`,
  `Nat.centralBinom_succ_mul_factorial`, `Nat.superFactorial_two_mul_eq_sq_mul_doubleFactorial`:
  double-factorial splittings for odd factorials, central binomials, and even superfactorials.
* `Nat.odd_doubleFactorial_two_mul_add_one`,
  `Nat.factorization_doubleFactorial_two_mul_add_one_two`,
  `Nat.factorization_doubleFactorial_two_mul_two`,
  `Nat.factorization_doubleFactorial_two_mul_add_one_add`, `Nat.factorization_superFactorial`,
  `Nat.factorization_hyperfactorial`: parity and prime-factorization formulas for double
  factorials, superfactorials, and hyperfactorials.
* `Nat.HasSquareFactorialDeletion`, `Nat.factorial_dvd_superFactorial`,
  `Nat.factorial_two_mul_dvd_superFactorial_four_mul`,
  `Nat.superFactorial_four_mul_div_factorial_two_mul`, `Nat.hasSquareFactorialDeletion_four_mul`,
  `Nat.hasSquareFactorialDeletion_one`, `Nat.hasSquareFactorialDeletion_two`,
  `Nat.not_hasSquareFactorialDeletion_zero`, `Nat.not_hasSquareFactorialDeletion_three`,
  `Nat.not_hasSquareFactorialDeletion_five`: single-factorial deletion squares and obstructions.

## References

* Luca Onnis, *On the $p$-adic valuation of a hyperfactorial*, arXiv:2109.05616 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Hyperfactorials and Pascal row-product duality -/

/-- The hyperfactorial `H(n) = ∏ k ∈ Finset.Icc 1 n, k ^ k`, defined recursively by
`hyperfactorial 0 = 1` and `hyperfactorial (n + 1) = (n + 1) ^ (n + 1) * hyperfactorial n`. -/
def hyperfactorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) ^ (n + 1) * hyperfactorial n

/-- Base value `hyperfactorial 0 = 1`. -/
@[simp, grind =]
theorem hyperfactorial_zero : hyperfactorial 0 = 1 := by
  rfl

/-- Recurrence `hyperfactorial (n + 1) = (n + 1) ^ (n + 1) * hyperfactorial n`. -/
theorem hyperfactorial_succ (n : ℕ) :
    hyperfactorial (n + 1) = (n + 1) ^ (n + 1) * hyperfactorial n := by
  rfl

/-- Evaluation `hyperfactorial 1 = 1`. -/
@[simp, grind =]
theorem hyperfactorial_one : hyperfactorial 1 = 1 := by
  rfl

/-- Evaluation `hyperfactorial 2 = 4`. -/
@[simp, grind =]
theorem hyperfactorial_two : hyperfactorial 2 = 4 := by
  rfl

/-- Product expansion of the hyperfactorial over `Finset.Icc 1 n`. -/
@[simp, grind =]
theorem prod_Icc_pow_self : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, k ^ k = hyperfactorial n
  | 0 => by rfl
  | n + 1 => by
    rw [← Finset.Ico_add_one_right_eq_Icc 1, Finset.prod_Ico_succ_top le_add_self,
      Finset.Ico_add_one_right_eq_Icc 1 n, prod_Icc_pow_self n, hyperfactorial_succ, mul_comm]

/-- Product expansion of the hyperfactorial over `Finset.range n` via shifted indices `k + 1`. -/
@[simp, grind =]
theorem prod_range_succ_pow_succ (n : ℕ) :
    ∏ k ∈ Finset.range n, (k + 1) ^ (k + 1) = hyperfactorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, hyperfactorial_succ, mul_comm]

/-- Product expansion of the hyperfactorial over `Finset.range (n + 1)` (using `0 ^ 0 = 1`). -/
@[simp, grind =]
theorem prod_range_pow_self : ∀ n : ℕ, ∏ k ∈ Finset.range (n + 1), k ^ k = hyperfactorial n
  | 0 => by rfl
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_range_pow_self n, hyperfactorial_succ, mul_comm]

/-- Definitional bridge expressing `Nat.hyperfactorial n` as `∏ k ∈ Finset.Icc 1 n, k ^ k`. -/
theorem hyperfactorial_def (n : ℕ) : hyperfactorial n = ∏ k ∈ Finset.Icc 1 n, k ^ k :=
  (prod_Icc_pow_self n).symm

/-- Every hyperfactorial is strictly positive. -/
theorem hyperfactorial_pos : ∀ n : ℕ, 0 < hyperfactorial n
  | 0 => by rw [hyperfactorial_zero]; exact zero_lt_one
  | n + 1 => by
    rw [hyperfactorial_succ]
    exact Nat.mul_pos (Nat.pow_pos (succ_pos n)) (hyperfactorial_pos n)

/-- Every hyperfactorial is nonzero. -/
theorem hyperfactorial_ne_zero (n : ℕ) : hyperfactorial n ≠ 0 :=
  (hyperfactorial_pos n).ne'

/-- Every hyperfactorial is at least `1`. -/
theorem one_le_hyperfactorial (n : ℕ) : 1 ≤ hyperfactorial n :=
  hyperfactorial_pos n

/-- For every `1 ≤ n`, `hyperfactorial n < hyperfactorial (n + 1)`. -/
theorem hyperfactorial_lt_hyperfactorial_succ {n : ℕ} (hn : 1 ≤ n) :
    hyperfactorial n < hyperfactorial (n + 1) := by
  rw [hyperfactorial_succ]
  exact lt_mul_of_one_lt_left (hyperfactorial_pos n) (Nat.one_lt_pow (by omega) (by omega))

/-- `Nat.hyperfactorial` is monotone on `ℕ`. -/
theorem hyperfactorial_mono : Monotone hyperfactorial := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact le_rfl
  · exact (hyperfactorial_lt_hyperfactorial_succ (Nat.one_le_iff_ne_zero.mpr hn)).le

/-- `Nat.hyperfactorial` is strictly monotone on `Set.Ici 1`. -/
theorem hyperfactorial_strictMonoOn : StrictMonoOn hyperfactorial (Set.Ici 1) := by
  intro a ha b _ hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · have hb1 : 1 ≤ b := le_trans ha (Nat.le_of_lt hlt)
      exact (ih hb1 hlt).trans (hyperfactorial_lt_hyperfactorial_succ hb1)
    · exact hyperfactorial_lt_hyperfactorial_succ ha

/-- Multiplicative duality between superfactorial and hyperfactorial:
`superFactorial n * hyperfactorial n = (n !) ^ (n + 1)`. -/
theorem superFactorial_mul_hyperfactorial :
    ∀ n : ℕ, superFactorial n * hyperfactorial n = (n !) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    calc
      superFactorial (n + 1) * hyperfactorial (n + 1)
        = (n + 1)! * ((n + 1) ^ (n + 1) * (superFactorial n * hyperfactorial n)) := by
            rw [superFactorial_succ, hyperfactorial_succ]
            ring
      _ = (n + 1)! * ((n + 1) ^ (n + 1) * (n !) ^ (n + 1)) := by
            rw [superFactorial_mul_hyperfactorial n]
      _ = (n + 1)! * ((n + 1) * n !) ^ (n + 1) := by
            rw [← Nat.mul_pow]
      _ = ((n + 1)!) ^ (n + 2) := by
            rw [← factorial_succ, ← Nat.pow_succ']

/-- Shifted multiplicative duality: for `1 ≤ n`,
`superFactorial (n - 1) * hyperfactorial n = (n !) ^ n`. -/
theorem superFactorial_sub_one_mul_hyperfactorial {n : ℕ} (hn : 1 ≤ n) :
    superFactorial (n - 1) * hyperfactorial n = (n !) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply Nat.eq_of_mul_eq_mul_left (factorial_pos (m + 1))
  calc
    (m + 1)! * (superFactorial (m + 1 - 1) * hyperfactorial (m + 1))
      = superFactorial (m + 1) * hyperfactorial (m + 1) := by
          rw [Nat.add_sub_cancel, ← mul_assoc, ← superFactorial_succ]
    _ = ((m + 1)!) ^ (m + 2) := superFactorial_mul_hyperfactorial (m + 1)
    _ = (m + 1)! * ((m + 1)!) ^ (m + 1) := by rw [Nat.pow_succ']

private theorem superFactorial_pos_aux : ∀ n : ℕ, 0 < superFactorial n
  | 0 => zero_lt_one
  | n + 1 => by
    rw [superFactorial_succ]
    exact Nat.mul_pos (factorial_pos (n + 1)) (superFactorial_pos_aux n)

/-- Pascal row-product formula: multiplying the row-`n` binomial product by `superFactorial n`
gives `hyperfactorial n`. -/
theorem prod_choose_mul_superFactorial (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), n.choose k) * superFactorial n = hyperfactorial n := by
  have hrow :
      (∏ k ∈ Finset.range (n + 1), n.choose k) *
        (∏ k ∈ Finset.range (n + 1), k !) *
        (∏ k ∈ Finset.range (n + 1), (n - k)!) = (n !) ^ (n + 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    calc
      ∏ k ∈ Finset.range (n + 1), (n.choose k * k ! * (n - k)!)
        = ∏ _k ∈ Finset.range (n + 1), n ! := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            exact choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = (n !) ^ (n + 1) := by
            rw [Finset.prod_const, Finset.card_range]
  have hrefl : ∏ k ∈ Finset.range (n + 1), (n - k)! = superFactorial n := by
    have hr := Finset.prod_range_reflect (fun k ↦ k !) (n + 1)
    simpa only [Nat.add_sub_cancel, prod_range_succ_factorial] using hr
  rw [prod_range_succ_factorial, hrefl, ← superFactorial_mul_hyperfactorial n,
    mul_comm (superFactorial n) (hyperfactorial n)] at hrow
  exact Nat.eq_of_mul_eq_mul_right (superFactorial_pos_aux n) hrow

/-- `superFactorial n` divides `hyperfactorial n` for every `n : ℕ`. -/
theorem superFactorial_dvd_hyperfactorial (n : ℕ) :
    superFactorial n ∣ hyperfactorial n :=
  ⟨∏ k ∈ Finset.range (n + 1), n.choose k,
    by rw [mul_comm, prod_choose_mul_superFactorial]⟩

/-- The exact quotient `hyperfactorial n / superFactorial n` equals the product of the binomial
coefficients in row `n` of Pascal's triangle. -/
theorem hyperfactorial_div_superFactorial (n : ℕ) :
    hyperfactorial n / superFactorial n = ∏ k ∈ Finset.range (n + 1), n.choose k := by
  rw [← prod_choose_mul_superFactorial n, Nat.mul_div_cancel _ (superFactorial_pos_aux n)]

/-- `superFactorial n ≤ hyperfactorial n` for every `n : ℕ`. -/
theorem superFactorial_le_hyperfactorial (n : ℕ) :
    superFactorial n ≤ hyperfactorial n :=
  Nat.le_of_dvd (hyperfactorial_pos n) (superFactorial_dvd_hyperfactorial n)

/-- For every `2 ≤ n`, `superFactorial n < hyperfactorial n`. -/
theorem superFactorial_lt_hyperfactorial {n : ℕ} (hn : 2 ≤ n) :
    superFactorial n < hyperfactorial n := by
  have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hprod : 2 ≤ ∏ k ∈ Finset.range (n + 1), n.choose k := by
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) (fun k ↦ n.choose k) hmem, choose_one_right]
    have hrest : 1 ≤ ∏ k ∈ (Finset.range (n + 1)).erase 1, n.choose k := by
      refine Finset.one_le_prod fun k hk ↦ ?_
      exact choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)))
    calc
      2 = 2 * 1 := (mul_one 2).symm
      _ ≤ n * ∏ k ∈ (Finset.range (n + 1)).erase 1, n.choose k := Nat.mul_le_mul hn hrest
  calc
    superFactorial n = 1 * superFactorial n := (one_mul _).symm
    _ < 2 * superFactorial n :=
        (Nat.mul_lt_mul_right (superFactorial_pos_aux n)).mpr (by decide)
    _ ≤ (∏ k ∈ Finset.range (n + 1), n.choose k) * superFactorial n :=
        Nat.mul_le_mul_right _ hprod
    _ = hyperfactorial n := prod_choose_mul_superFactorial n

/-- `superFactorial n = hyperfactorial n` holds if and only if `n ≤ 1`. -/
theorem superFactorial_eq_hyperfactorial_iff {n : ℕ} :
    superFactorial n = hyperfactorial n ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra! hn
    exact (superFactorial_lt_hyperfactorial hn).ne h
  · intro hn
    rcases n with _ | _ | n
    · rfl
    · rfl
    · omega

end Nat

namespace Matrix

/-! ### Scaling and affine-progression Vandermonde determinants -/

/-- Left-scaling the nodes of an `n × n` Vandermonde matrix by `d` multiplies its determinant by
`d ^ n.choose 2`. -/
theorem det_vandermonde_mul_left {R : Type*} [CommRing R] {n : ℕ} (d : R) (v : Fin n → R) :
    (Matrix.vandermonde fun i : Fin n ↦ d * v i).det =
      d ^ n.choose 2 * (Matrix.vandermonde v).det := by
  have hmat : Matrix.vandermonde (fun i : Fin n ↦ d * v i) =
      Matrix.of fun i j : Fin n ↦ d ^ (j : ℕ) * Matrix.vandermonde v i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, mul_pow]
  rw [hmat, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]

/-- Right-scaling the nodes of an `n × n` Vandermonde matrix by `d` multiplies its determinant by
`d ^ n.choose 2`. -/
theorem det_vandermonde_mul_right {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (d : R) :
    (Matrix.vandermonde fun i : Fin n ↦ v i * d).det =
      d ^ n.choose 2 * (Matrix.vandermonde v).det := by
  have hcomm : (fun i : Fin n ↦ v i * d) = fun i : Fin n ↦ d * v i := by
    funext i
    exact mul_comm (v i) d
  rw [hcomm, det_vandermonde_mul_left]

/-- Determinant of the `(n + 1) × (n + 1)` Vandermonde matrix on the affine progression
`i ↦ a + (i : R) * d` over an arbitrary commutative ring `R`, specializing at `(a, d) = (0, 1)` to
`Matrix.det_vandermonde_id_eq_superFactorial`. -/
theorem det_vandermonde_affine {R : Type*} [CommRing R] (a d : R) (n : ℕ) :
    (Matrix.vandermonde fun i : Fin (n + 1) ↦ a + (i.val : R) * d).det =
      d ^ (n + 1).choose 2 * (Nat.superFactorial n : R) := by
  have hshift : (fun i : Fin (n + 1) ↦ a + (i.val : R) * d) =
      fun i : Fin (n + 1) ↦ (i.val : R) * d + a := by
    funext i
    exact add_comm a ((i.val : R) * d)
  rw [hshift, Matrix.det_vandermonde_add, det_vandermonde_mul_right,
    Matrix.det_vandermonde_id_eq_superFactorial]

end Matrix

namespace Nat

/-! ### Double-factorial splittings and prime valuations -/

/-- Parity-splitting factorization of odd factorials:
`(2 * n + 1)! = 2 ^ n * n ! * (2 * n + 1)‼`. -/
theorem factorial_two_mul_add_one (n : ℕ) :
    (2 * n + 1)! = 2 ^ n * n ! * (2 * n + 1)‼ := by
  rw [factorial_eq_mul_doubleFactorial, doubleFactorial_two_mul, mul_comm]

/-- Central-binomial double-factorial identity:
`(2 * (n + 1)).choose (n + 1) * (n + 1)! = 2 ^ (n + 1) * (2 * n + 1)‼`. -/
theorem choose_two_mul_succ_mul_factorial (n : ℕ) :
    (2 * (n + 1)).choose (n + 1) * (n + 1)! = 2 ^ (n + 1) * (2 * n + 1)‼ := by
  apply Nat.eq_of_mul_eq_mul_right (factorial_pos (n + 1))
  have hchoose := choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  rw [hsub] at hchoose
  calc
    (2 * (n + 1)).choose (n + 1) * (n + 1)! * (n + 1)!
      = (2 * (n + 1))! := hchoose
    _ = (2 * n + 2) * (2 * n + 1)! := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, factorial_succ]
    _ = 2 ^ (n + 1) * (2 * n + 1)‼ * ((n + 1) * n !) := by
          rw [factorial_two_mul_add_one, Nat.pow_succ]
          ring
    _ = 2 ^ (n + 1) * (2 * n + 1)‼ * (n + 1)! := by
          rw [← factorial_succ]

/-- Reformulation of `Nat.choose_two_mul_succ_mul_factorial` in terms of `Nat.centralBinom`. -/
theorem centralBinom_succ_mul_factorial (n : ℕ) :
    (n + 1).centralBinom * (n + 1)! = 2 ^ (n + 1) * (2 * n + 1)‼ := by
  rw [centralBinom_eq_two_mul_choose, choose_two_mul_succ_mul_factorial]

/-- Even superfactorials factor as a square of the odd-factorial prefix product times `(2 * n)‼`. -/
theorem superFactorial_two_mul_eq_sq_mul_doubleFactorial (n : ℕ) :
    superFactorial (2 * n) = (∏ i ∈ Finset.range n, (2 * i + 1)!) ^ 2 * (2 * n)‼ := by
  rw [superFactorial_two_mul, mul_assoc, ← doubleFactorial_two_mul]

/-- Every odd double factorial `(2 * n + 1)‼` is odd. -/
theorem odd_doubleFactorial_two_mul_add_one : ∀ n : ℕ, Odd ((2 * n + 1)‼)
  | 0 => odd_one
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, doubleFactorial_add_two]
    exact (_root_.odd_two_mul_add_one (n + 1)).mul (odd_doubleFactorial_two_mul_add_one n)

/-- The `2`-adic valuation of `(2 * n + 1)‼` vanishes. -/
@[simp, grind =]
theorem factorization_doubleFactorial_two_mul_add_one_two (n : ℕ) :
    ((2 * n + 1)‼).factorization 2 = 0 := by
  apply factorization_eq_zero_of_not_dvd
  rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
  exact odd_doubleFactorial_two_mul_add_one n

/-- The `2`-adic valuation of `(2 * n)‼` equals `n + (n !).factorization 2`. -/
theorem factorization_doubleFactorial_two_mul_two (n : ℕ) :
    ((2 * n)‼).factorization 2 = n + (n !).factorization 2 := by
  rw [doubleFactorial_two_mul, factorization_mul (by positivity) (factorial_ne_zero n),
    add_apply, Nat.factorization_pow_self prime_two]

/-- For every `p ≠ 2`, `((2 * n + 1)‼).factorization p + (n !).factorization p =
((2 * n + 1)!).factorization p`. -/
theorem factorization_doubleFactorial_two_mul_add_one_add {p : ℕ} (hp2 : p ≠ 2) (n : ℕ) :
    ((2 * n + 1)‼).factorization p + (n !).factorization p = ((2 * n + 1)!).factorization p := by
  have hdf0 : (2 * n + 1)‼ ≠ 0 := (doubleFactorial_pos (2 * n + 1)).ne'
  rw [factorial_eq_mul_doubleFactorial, doubleFactorial_two_mul,
    factorization_mul hdf0 (mul_ne_zero (by positivity) (factorial_ne_zero n)),
    factorization_mul (by positivity) (factorial_ne_zero n),
    add_apply, add_apply, factorization_pow, smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, mul_zero, zero_add]

/-- Pointwise prime-factorization formula for `superFactorial n`:
`(superFactorial n).factorization p = ∑ k ∈ Finset.Icc 1 n, (k !).factorization p`. -/
theorem factorization_superFactorial {p : ℕ} (n : ℕ) :
    (superFactorial n).factorization p = ∑ k ∈ Finset.Icc 1 n, (k !).factorization p := by
  rw [← prod_Icc_factorial, Nat.factorization_prod_apply fun k _ ↦ factorial_ne_zero k]

/-- Prime-factorization function of `hyperfactorial n` as a weighted sum over `Finset.Icc 1 n`. -/
theorem factorization_hyperfactorial_eq_sum (n : ℕ) :
    (hyperfactorial n).factorization = ∑ k ∈ Finset.Icc 1 n, k • k.factorization := by
  rw [← prod_Icc_pow_self]
  have hne : ∀ k ∈ Finset.Icc 1 n, k ^ k ≠ 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    positivity
  rw [factorization_prod hne]
  exact Finset.sum_congr rfl fun k _ ↦ factorization_pow k k

/-- Pointwise prime-factorization formula for `hyperfactorial n`:
`(hyperfactorial n).factorization p = ∑ k ∈ Finset.Icc 1 n, k * k.factorization p`. -/
theorem factorization_hyperfactorial {p : ℕ} (n : ℕ) :
    (hyperfactorial n).factorization p = ∑ k ∈ Finset.Icc 1 n, k * k.factorization p := by
  rw [factorization_hyperfactorial_eq_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

/-! ### Single-factorial deletions producing perfect squares -/

/-- A natural number `N` admits a *square factorial deletion* if deleting a single factor `k!`
(`1 ≤ k ≤ N`) from `superFactorial N` leaves a square quotient `superFactorial N / k !`. -/
def HasSquareFactorialDeletion (N : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 N, IsSquare (superFactorial N / k !)

/-- Definitional expansion of `Nat.HasSquareFactorialDeletion`. -/
theorem hasSquareFactorialDeletion_def (N : ℕ) :
    N.HasSquareFactorialDeletion = ∃ k ∈ Finset.Icc 1 N, IsSquare (superFactorial N / k !) := by
  rfl

/-- Equivalence characterization of `Nat.HasSquareFactorialDeletion`. -/
theorem hasSquareFactorialDeletion_iff {N : ℕ} :
    N.HasSquareFactorialDeletion ↔ ∃ k ∈ Finset.Icc 1 N, IsSquare (superFactorial N / k !) := by
  rfl

/-- Decidability of `Nat.HasSquareFactorialDeletion`. -/
instance instDecidablePredHasSquareFactorialDeletion :
    DecidablePred HasSquareFactorialDeletion :=
  fun N ↦ inferInstanceAs (Decidable (∃ k ∈ Finset.Icc 1 N, IsSquare (superFactorial N / k !)))

/-- Every factorial `k!` with `k ≤ N` divides `superFactorial N`. -/
theorem factorial_dvd_superFactorial {k N : ℕ} (hkN : k ≤ N) :
    k ! ∣ superFactorial N := by
  rw [← prod_range_succ_factorial N]
  exact Finset.dvd_prod_of_mem (fun j ↦ j !) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))

/-- Division-free characterization of `Nat.HasSquareFactorialDeletion`. -/
theorem hasSquareFactorialDeletion_iff_exists_mul_sq {N : ℕ} :
    N.HasSquareFactorialDeletion ↔
      ∃ k ∈ Finset.Icc 1 N, ∃ r : ℕ, superFactorial N = k ! * (r * r) := by
  rw [hasSquareFactorialDeletion_iff]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  have hdvd : k ! ∣ superFactorial N := factorial_dvd_superFactorial (Finset.mem_Icc.mp hk).2
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← hr, Nat.mul_div_cancel' hdvd]
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr, Nat.mul_div_cancel_left _ (factorial_pos k)]

/-- For every `m : ℕ`, `(2 * m)!` divides `superFactorial (4 * m)`. -/
theorem factorial_two_mul_dvd_superFactorial_four_mul (m : ℕ) :
    (2 * m)! ∣ superFactorial (4 * m) :=
  factorial_dvd_superFactorial (by omega)

/-- Exact square quotient formula for `superFactorial (4 * m) / (2 * m)!`. -/
theorem superFactorial_four_mul_div_factorial_two_mul (m : ℕ) :
    superFactorial (4 * m) / (2 * m)! =
      (2 ^ m * ∏ i ∈ Finset.range (2 * m), (2 * i + 1)!) ^ 2 := by
  rw [superFactorial_four_mul, mul_comm (∏ i ∈ Finset.range (2 * m), (2 * i + 1)!) (2 ^ m),
    Nat.mul_div_cancel _ (factorial_pos (2 * m))]

/-- Erdős–Graham / Putnam factorial deletion theorem: for every `1 ≤ m`, `4 * m` admits a square
factorial deletion (achieved by deleting `(2 * m)!`). -/
theorem hasSquareFactorialDeletion_four_mul {m : ℕ} (hm : 1 ≤ m) :
    HasSquareFactorialDeletion (4 * m) := by
  rw [hasSquareFactorialDeletion_iff]
  refine ⟨2 * m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [superFactorial_four_mul_div_factorial_two_mul]
  exact ⟨2 ^ m * ∏ i ∈ Finset.range (2 * m), (2 * i + 1)!, sq _⟩

/-- `N = 1` admits a square factorial deletion (`superFactorial 1 / 1! = 1 = 1 ^ 2`). -/
theorem hasSquareFactorialDeletion_one : HasSquareFactorialDeletion 1 := by
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, 1, rfl⟩

/-- `N = 2` admits a square factorial deletion (`superFactorial 2 / 2! = 1 = 1 ^ 2`). -/
theorem hasSquareFactorialDeletion_two : HasSquareFactorialDeletion 2 := by
  exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, 1, rfl⟩

/-- `N = 0` does not admit a square factorial deletion because `Finset.Icc 1 0` is empty. -/
theorem not_hasSquareFactorialDeletion_zero : ¬ HasSquareFactorialDeletion 0 := by
  rintro ⟨k, hk, -⟩
  simp only [Finset.mem_Icc] at hk
  omega

/-- `N = 3` does not admit a square factorial deletion (`superFactorial 3 / k! ∈ {12, 6, 2}`). -/
theorem not_hasSquareFactorialDeletion_three : ¬ HasSquareFactorialDeletion 3 := by
  rintro ⟨k, hk, s, hs⟩
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hk3⟩
  have hsf3 : superFactorial 3 = 12 := by
    rw [superFactorial_succ, superFactorial_two]
    norm_num [factorial]
  rw [hsf3] at hs
  rcases k with _ | _ | _ | _ | k
  · omega
  · exact Nat.not_exists_sq (m := 3) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 2) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 1) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · omega

/-- `N = 5` does not admit a square factorial deletion
(`superFactorial 5 / k! ∈ {34560, 17280, 5760, 1440, 288}`). -/
theorem not_hasSquareFactorialDeletion_five : ¬ HasSquareFactorialDeletion 5 := by
  rintro ⟨k, hk, s, hs⟩
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hk5⟩
  have hsf5 : superFactorial 5 = 34560 := by
    rw [superFactorial_succ, superFactorial_succ, superFactorial_succ, superFactorial_two]
    norm_num [factorial]
  rw [hsf5] at hs
  rcases k with _ | _ | _ | _ | _ | _ | k
  · omega
  · exact Nat.not_exists_sq (m := 185) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 131) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 75) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 37) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · exact Nat.not_exists_sq (m := 16) (by norm_num [factorial]) (by norm_num [factorial])
      ⟨s, hs.symm⟩
  · omega

/-! ### Non-vacuity, non-tautology, and strictness witnesses -/

/-- Non-vacuity witness: there exists `N > 2` admitting a square factorial deletion (`N = 4`). -/
theorem exists_gt_two_hasSquareFactorialDeletion : ∃ N > 2, HasSquareFactorialDeletion N :=
  ⟨4, by decide, hasSquareFactorialDeletion_four_mul (m := 1) le_rfl⟩

/-- Non-tautology witness: there exists `N > 0` not admitting a square factorial deletion
(`N = 3`). -/
theorem exists_pos_not_hasSquareFactorialDeletion : ∃ N > 0, ¬ HasSquareFactorialDeletion N :=
  ⟨3, by decide, not_hasSquareFactorialDeletion_three⟩

/-- Strictness witness for `Nat.superFactorial_le_hyperfactorial` (`superFactorial 2 = 2 < 4 =
hyperfactorial 2`). -/
theorem exists_superFactorial_lt_hyperfactorial : ∃ n : ℕ, superFactorial n < hyperfactorial n :=
  ⟨2, superFactorial_lt_hyperfactorial le_rfl⟩

/-- Non-degeneracy witness for `Matrix.det_vandermonde_affine` over the nontrivial ring `ℤ`. -/
theorem exists_det_vandermonde_affine_ne_zero :
    ∃ a d : ℤ, (Matrix.vandermonde fun i : Fin 3 ↦ a + (i.val : ℤ) * d).det ≠ 0 := by
  refine ⟨1, 2, ?_⟩
  rw [Matrix.det_vandermonde_affine 1 2 2, superFactorial_two]
  norm_num [Nat.choose]

end Nat
