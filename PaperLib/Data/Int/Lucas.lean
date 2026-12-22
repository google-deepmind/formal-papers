module

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Bilateral Integer Lucas Numbers and Modular Periodicity

This module extends the companion Lucas sequence `Nat.lucas : ℕ → ℕ` (`L_0 = 2`, `L_1 = 1`,
`L_{n + 2} = L_n + L_{n + 1}`) across all integers as `Int.lucas : ℤ → ℤ` alongside the bilateral
Fibonacci sequence `Int.fib : ℤ → ℤ`. We establish reflection symmetry (`lucas_neg_natCast`,
`lucas_neg`), everywhere non-vanishing (`lucas_ne_zero`), linear Fibonacci–Lucas bridges
(`lucas_eq_two_mul_fib_add_one_sub_fib`, `two_mul_fib_add_one`,
`lucas_eq_fib_sub_one_add_fib_add_one`) and the bilateral recurrence (`lucas_add_two`), bilateral
norm, addition, subtraction, duplication, strict even-index positivity, and period-`3`
greatest-common-divisor identities, and McDaniel's bilateral congruence modulo `lucas (2 * k)`
together with negative-index benchmarks and sharpness of the odd-multiplier hypothesis.

## Main declarations

* `Int.lucas`: the bilateral integer Lucas sequence extending `Nat.lucas` with `lucas 0 = 2`,
  `lucas 1 = 1`, and `lucas (n + 2) = lucas n + lucas (n + 1)` for all `n : ℤ`.
* `Int.lucas_neg_natCast`, `Int.lucas_neg`, `Int.natAbs_lucas`, `Int.lucas_ne_zero`: reflection
  symmetry `lucas (-n) = if Even n then lucas n else -lucas n`, absolute-value agreement with
  `Nat.lucas`, and universal non-vanishing `lucas n ≠ 0`.
* `Int.lucas_eq_two_mul_fib_add_one_sub_fib`, `Int.two_mul_fib_add_one`,
  `Int.lucas_eq_fib_sub_one_add_fib_add_one`, `Int.lucas_add_two`: linear Fibonacci–Lucas bridges
  and bilateral second-order recurrence over `ℤ`.
* `Int.lucas_sq_sub_five_mul_fib_sq`, `Int.two_mul_fib_add`, `Int.two_mul_lucas_add`,
  `Int.two_mul_fib_sub`, `Int.two_mul_lucas_sub`, `Int.fib_two_mul_eq_fib_mul_lucas`,
  `Int.two_mul_lucas_two_mul`, `Int.lucas_two_mul`, `Int.lucas_two_mul_pos`, `Int.gcd_fib_lucas`,
  `Int.isCoprime_fib_lucas_iff`: bilateral norm, addition, subtraction, duplication, even-index
  positivity `0 < lucas (2 * n)`, and period-`3` coprimality dichotomy.
* `Int.fib_add_four_mul`, `Int.fib_add_four_mul_modEq`, `Int.fib_add_eight_mul_modEq`,
  `Int.fib_add_eight_mul_mul_modEq`, `Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_one`,
  `Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_three`, `Int.fib_two_mul_mul_add_modEq_ite`:
  anti-periodicity of half-period `4 * k`, periodicity of period `8 * k`, and McDaniel's bilateral
  congruence modulo `lucas (2 * k)`.

## References

* Gérsica Freitas, Jean Lelis, Elaine Silva, *A Jacobi Symbol Criterion Involving $k$-Fibonacci
  and $k$-Lucas numbers and Integer Points on Elliptic Curves*, arXiv:2203.11755 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

/-! ### Bilateral definition, reflection symmetry, and linear bridges -/

/-- The bilateral companion Lucas sequence `(L_n)_{n ∈ ℤ}`, extending `Nat.lucas` to all integers
so that `lucas 0 = 2`, `lucas 1 = 1`, and `lucas (n + 2) = lucas n + lucas (n + 1)` for all
`n : ℤ`. -/
def lucas (n : ℤ) : ℤ :=
  if 0 ≤ n then (Nat.lucas n.toNat : ℤ) else
  if Even n then (Nat.lucas (-n).toNat : ℤ) else -(Nat.lucas (-n).toNat : ℤ)

/-- Explicit piecewise unfolding of `Int.lucas` in terms of `Nat.lucas`. -/
theorem lucas_def (n : ℤ) :
    lucas n = if 0 ≤ n then (Nat.lucas n.toNat : ℤ) else
      if Even n then (Nat.lucas (-n).toNat : ℤ) else -(Nat.lucas (-n).toNat : ℤ) :=
  rfl

/-- On natural-number casts, `Int.lucas` agrees with `Nat.lucas`. -/
@[simp, grind =]
theorem lucas_natCast (n : ℕ) : lucas n = Nat.lucas n := rfl

/-- Base value `lucas 0 = 2`. -/
@[simp, grind =]
theorem lucas_zero : lucas 0 = 2 := by
  simpa using lucas_natCast 0

/-- Base value `lucas 1 = 1`. -/
@[simp, grind =]
theorem lucas_one : lucas 1 = 1 := by
  simpa using lucas_natCast 1

/-- Value `lucas 2 = 3`. -/
@[simp, grind =]
theorem lucas_two : lucas 2 = 3 := by
  simpa [Nat.lucas_two] using lucas_natCast 2

/-- Negative-index value `lucas (-1) = -1`. -/
@[simp, grind =]
theorem lucas_neg_one : lucas (-1) = -1 := by
  simp [lucas]

/-- Negative-index value `lucas (-2) = 3`. -/
@[simp, grind =]
theorem lucas_neg_two : lucas (-2) = 3 := by
  simp [lucas]

/-- For `0 ≤ n`, `Int.lucas n` equals `Nat.lucas n.toNat`. -/
theorem lucas_of_nonneg {n : ℤ} (hn : 0 ≤ n) : lucas n = Nat.lucas n.toNat := by
  simp [lucas, hn]

/-- Reflection formula on negated natural numbers: `lucas (-n) = (-1) ^ n * Nat.lucas n`. -/
theorem lucas_neg_natCast (n : ℕ) : lucas (-n) = (-1) ^ n * (Nat.lucas n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases n.even_or_odd with hev | hodd
    · simp [lucas, hn0, hev, hev.neg_one_pow]
    · have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      simp [lucas, hn0, hnot_ev, hodd.neg_one_pow]

/-- For an even integer `n`, `Int.lucas n` equals `Nat.lucas n.natAbs`. -/
theorem lucas_of_even {n : ℤ} (hn : Even n) : lucas n = Nat.lucas n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp
  · have hk : Even k := by simpa using hn
    rw [lucas_neg_natCast, hk.neg_one_pow]
    simp

/-- Reflection symmetry for all integers: `lucas (-n)` equals `lucas n` if `n` is even and
`-lucas n` if `n` is odd. -/
theorem lucas_neg (n : ℤ) : lucas (-n) = if Even n then lucas n else -lucas n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases k.even_or_odd with hk | hk
    · simp [lucas_neg_natCast, hk, hk.neg_one_pow]
    · have hnot_k : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp [lucas_neg_natCast, hnot_k, hk.neg_one_pow]
  · rcases k.even_or_odd with hk | hk
    · simp [lucas_neg_natCast, hk, hk.neg_one_pow]
    · have hnot_k : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp [lucas_neg_natCast, hnot_k, hk.neg_one_pow]

/-- For an even integer `n`, `lucas (-n) = lucas n`. -/
theorem lucas_neg_of_even {n : ℤ} (hn : Even n) : lucas (-n) = lucas n := by
  simp [lucas_neg, hn]

/-- For an odd integer `n`, `lucas (-n) = -lucas n`. -/
theorem lucas_neg_of_odd {n : ℤ} (hn : Odd n) : lucas (-n) = -lucas n := by
  have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
  simp [lucas_neg, hnot]

/-- The natural absolute value of `Int.lucas n` agrees with `Nat.lucas n.natAbs`. -/
@[simp, grind =]
theorem natAbs_lucas (n : ℤ) : (lucas n).natAbs = Nat.lucas n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp
  · rw [lucas_neg_natCast, Int.natAbs_mul, Int.natAbs_pow]
    simp

/-- Every bilateral Lucas number has absolute value at least `1`. -/
theorem one_le_natAbs_lucas (n : ℤ) : 1 ≤ (lucas n).natAbs := by
  rw [natAbs_lucas]
  exact Nat.one_le_lucas n.natAbs

/-- No bilateral Lucas number vanishes: `lucas n ≠ 0` for all `n : ℤ`. -/
@[simp]
theorem lucas_ne_zero (n : ℤ) : lucas n ≠ 0 := by
  have h := one_le_natAbs_lucas n
  exact Int.natAbs_ne_zero.mp (by omega)

/-- Linear expression of the bilateral Lucas sequence in terms of consecutive Fibonacci numbers:
`lucas n = 2 * fib (n + 1) - fib n` for all `n : ℤ`. -/
theorem lucas_eq_two_mul_fib_add_one_sub_fib (n : ℤ) : lucas n = 2 * fib (n + 1) - fib n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have h := congrArg (Nat.cast (R := ℤ)) (Nat.two_mul_fib_succ k)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ← fib_natCast, ← fib_natCast,
      ← lucas_natCast] at h
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
    omega
  · rcases k with _ | m
    · simp
    · have hsucc : (Nat.lucas (m + 1) : ℤ) = 2 * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
        have hL := congrArg (Nat.cast (R := ℤ)) (Nat.lucas_succ_eq_fib_add_fib_add_two m)
        have hF := congrArg (Nat.cast (R := ℤ)) (Nat.fib_add_two (n := m))
        push_cast at hL hF
        omega
      have hshift : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hshift, lucas_neg_natCast, fib_neg_natCast, fib_neg_natCast, hsucc,
        pow_succ (-1 : ℤ) (m + 1)]
      ring

/-- Bilateral linear Fibonacci–Lucas identity `2 * fib (n + 1) = fib n + lucas n` for all
`n : ℤ`. -/
theorem two_mul_fib_add_one (n : ℤ) : 2 * fib (n + 1) = fib n + lucas n := by
  have h := lucas_eq_two_mul_fib_add_one_sub_fib n
  omega

/-- Centered bilateral linear Fibonacci–Lucas identity `lucas n = fib (n - 1) + fib (n + 1)` for
all `n : ℤ`. -/
theorem lucas_eq_fib_sub_one_add_fib_add_one (n : ℤ) : lucas n = fib (n - 1) + fib (n + 1) := by
  have hL := lucas_eq_two_mul_fib_add_one_sub_fib n
  have hF := fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hF
  omega

/-- Bilateral second-order recurrence `lucas (n + 2) = lucas n + lucas (n + 1)` for all `n : ℤ`. -/
theorem lucas_add_two (n : ℤ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  have h0 := lucas_eq_two_mul_fib_add_one_sub_fib n
  have h1 := lucas_eq_two_mul_fib_add_one_sub_fib (n + 1)
  have h2 := lucas_eq_two_mul_fib_add_one_sub_fib (n + 2)
  have hf1 := fib_add_two n
  have hf2 := fib_add_two (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at h1
  rw [show n + 1 + 2 = n + 2 + 1 by omega, show n + 1 + 1 = n + 2 by omega] at hf2
  omega

/-- Backward step of the bilateral Lucas recurrence: `lucas n = lucas (n + 2) - lucas (n + 1)`. -/
theorem lucas_eq_lucas_add_two_sub_lucas_add_one (n : ℤ) :
    lucas n = lucas (n + 2) - lucas (n + 1) := by
  rw [lucas_add_two, add_sub_cancel_right]

/-- Middle step of the bilateral Lucas recurrence: `lucas (n + 1) = lucas (n + 2) - lucas n`. -/
theorem lucas_add_one (n : ℤ) : lucas (n + 1) = lucas (n + 2) - lucas n := by
  rw [lucas_add_two, add_sub_cancel_left]

/-! ### Bilateral norm, addition, duplication, positivity, and coprimality laws -/

/-- Bilateral Fibonacci–Lucas norm identity: `lucas n ^ 2 - 5 * fib n ^ 2 = 4 * (-1) ^ n.natAbs`
for all `n : ℤ`. -/
theorem lucas_sq_sub_five_mul_fib_sq (n : ℤ) :
    lucas n ^ 2 - 5 * fib n ^ 2 = 4 * (-1) ^ n.natAbs := by
  have hL := lucas_eq_fib_sub_one_add_fib_add_one n
  have hF : fib n = fib (n + 1) - fib (n - 1) := by
    have h := fib_add_two (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
    omega
  have hcass := fib_succ_mul_fib_pred_sub_fib_sq n
  calc
    lucas n ^ 2 - 5 * fib n ^ 2
      = (fib (n - 1) + fib (n + 1)) ^ 2 - 5 * (fib (n + 1) - fib (n - 1)) ^ 2 := by
          rw [hL, hF]
    _ = 4 * (fib (n + 1) * fib (n - 1) - (fib (n + 1) - fib (n - 1)) ^ 2) := by ring
    _ = 4 * (fib (n + 1) * fib (n - 1) - fib n ^ 2) := by rw [← hF]
    _ = 4 * (-1) ^ n.natAbs := by rw [hcass]

/-- Bilateral mixed Fibonacci–Lucas addition law:
`2 * fib (m + n) = fib m * lucas n + lucas m * fib n` for all `m n : ℤ`. -/
theorem two_mul_fib_add (m n : ℤ) :
    2 * fib (m + n) = fib m * lucas n + lucas m * fib n := by
  have hmn := fib_add m n
  have hnm := fib_add n m
  rw [add_comm n m] at hnm
  have hsum : 2 * fib (m + n) =
      (fib (m - 1) * fib n + fib m * fib (n + 1)) +
        (fib (n - 1) * fib m + fib n * fib (m + 1)) := by
    linarith
  rw [hsum, lucas_eq_fib_sub_one_add_fib_add_one m, lucas_eq_fib_sub_one_add_fib_add_one n]
  ring

/-- Bilateral Lucas addition law:
`2 * lucas (m + n) = 5 * fib m * fib n + lucas m * lucas n` for all `m n : ℤ`. -/
theorem two_mul_lucas_add (m n : ℤ) :
    2 * lucas (m + n) = 5 * fib m * fib n + lucas m * lucas n := by
  have hLmn := lucas_eq_two_mul_fib_add_one_sub_fib (m + n)
  have hLm := lucas_eq_two_mul_fib_add_one_sub_fib m
  have hLn := lucas_eq_two_mul_fib_add_one_sub_fib n
  have hFmn := fib_add m n
  have hFmn1 : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
    have h := fib_add (m + 1) n
    simpa [add_right_comm] using h
  have hFm1 : fib (m - 1) = fib (m + 1) - fib m := by
    have h := fib_add_two (m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h
    omega
  rw [hLmn, hLm, hLn, hFmn1, hFmn, hFm1]
  ring

private theorem neg_one_pow_natAbs_of_even {n : ℤ} (hn : Even n) :
    (-1 : ℤ) ^ n.natAbs = 1 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hk : Even k := by simpa using hn
    exact hk.neg_one_pow
  · have hk : Even k := by simpa using hn
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact hk.neg_one_pow

private theorem neg_one_pow_natAbs_of_odd {n : ℤ} (hn : Odd n) :
    (-1 : ℤ) ^ n.natAbs = -1 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hk : Odd k := by simpa using hn
    exact hk.neg_one_pow
  · have hk : Odd k := by simpa using hn
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact hk.neg_one_pow

/-- Bilateral mixed Fibonacci–Lucas subtraction law:
`2 * (-1) ^ n.natAbs * fib (m - n) = fib m * lucas n - lucas m * fib n` for all `m n : ℤ`. -/
theorem two_mul_fib_sub (m n : ℤ) :
    2 * (-1) ^ n.natAbs * fib (m - n) = fib m * lucas n - lucas m * fib n := by
  have hadd := two_mul_fib_add m (-n)
  rw [← sub_eq_add_neg] at hadd
  rcases Int.even_or_odd n with hn | hn
  · have hF : fib (-n) = -fib n := by simp [fib_neg, hn]
    rw [lucas_neg_of_even hn, hF] at hadd
    rw [neg_one_pow_natAbs_of_even hn]
    linarith
  · have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
    have hF : fib (-n) = fib n := by simp [fib_neg, hnot]
    rw [lucas_neg_of_odd hn, hF] at hadd
    rw [neg_one_pow_natAbs_of_odd hn]
    linarith

/-- Bilateral Lucas subtraction law:
`2 * (-1) ^ n.natAbs * lucas (m - n) = lucas m * lucas n - 5 * fib m * fib n` for all `m n : ℤ`. -/
theorem two_mul_lucas_sub (m n : ℤ) :
    2 * (-1) ^ n.natAbs * lucas (m - n) = lucas m * lucas n - 5 * fib m * fib n := by
  have hadd := two_mul_lucas_add m (-n)
  rw [← sub_eq_add_neg] at hadd
  rcases Int.even_or_odd n with hn | hn
  · have hF : fib (-n) = -fib n := by simp [fib_neg, hn]
    rw [lucas_neg_of_even hn, hF] at hadd
    rw [neg_one_pow_natAbs_of_even hn]
    linarith
  · have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
    have hF : fib (-n) = fib n := by simp [fib_neg, hnot]
    rw [lucas_neg_of_odd hn, hF] at hadd
    rw [neg_one_pow_natAbs_of_odd hn]
    linarith

/-- Bilateral Fibonacci duplication identity: `fib (2 * n) = fib n * lucas n` for all `n : ℤ`. -/
theorem fib_two_mul_eq_fib_mul_lucas (n : ℤ) : fib (2 * n) = fib n * lucas n := by
  rw [fib_two_mul, ← lucas_eq_two_mul_fib_add_one_sub_fib]

/-- Every bilateral Lucas number `lucas n` divides `fib (2 * n)`. -/
theorem lucas_dvd_fib_two_mul (n : ℤ) : lucas n ∣ fib (2 * n) :=
  ⟨fib n, by rw [fib_two_mul_eq_fib_mul_lucas, mul_comm]⟩

/-- Sum-of-squares form of bilateral Lucas index doubling:
`2 * lucas (2 * n) = 5 * fib n ^ 2 + lucas n ^ 2` for all `n : ℤ`. -/
theorem two_mul_lucas_two_mul (n : ℤ) :
    2 * lucas (2 * n) = 5 * fib n ^ 2 + lucas n ^ 2 := by
  have h := two_mul_lucas_add n n
  rw [← two_mul] at h
  linarith [sq (fib n), sq (lucas n)]

/-- Bilateral Lucas duplication identity:
`lucas (2 * n) = lucas n ^ 2 - 2 * (-1) ^ n.natAbs` for all `n : ℤ`. -/
theorem lucas_two_mul (n : ℤ) : lucas (2 * n) = lucas n ^ 2 - 2 * (-1) ^ n.natAbs := by
  have h1 := two_mul_lucas_two_mul n
  have h2 := lucas_sq_sub_five_mul_fib_sq n
  omega

/-- Every even-indexed bilateral Lucas number is strictly positive: `0 < lucas (2 * n)` for all
`n : ℤ`. -/
theorem lucas_two_mul_pos (n : ℤ) : 0 < lucas (2 * n) := by
  have h2 := two_mul_lucas_two_mul n
  have hL : 0 < lucas n ^ 2 := sq_pos_of_ne_zero (lucas_ne_zero n)
  have hF : 0 ≤ 5 * fib n ^ 2 := by positivity
  omega

/-- Period-`3` greatest-common-divisor dichotomy over `ℤ`: `Int.gcd (fib n) (lucas n)` equals `2`
if `3 ∣ n` and `1` otherwise. -/
theorem gcd_fib_lucas (n : ℤ) : Int.gcd (fib n) (lucas n) = if 3 ∣ n then 2 else 1 := by
  have hF : (fib n).natAbs = Nat.fib n.natAbs := by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp
    · rw [fib_neg_natCast, Int.natAbs_mul, Int.natAbs_pow]
      simp
  have hdvd : (3 : ℤ) ∣ n ↔ 3 ∣ n.natAbs := by
    rw [← Int.natCast_dvd]
    rfl
  rw [Int.gcd, hF, natAbs_lucas, Nat.gcd_fib_lucas]
  simp only [hdvd]

/-- Bilateral Fibonacci and Lucas numbers at index `n : ℤ` are coprime if and only if `¬ 3 ∣ n`. -/
theorem isCoprime_fib_lucas_iff {n : ℤ} : IsCoprime (fib n) (lucas n) ↔ ¬ 3 ∣ n := by
  rw [Int.isCoprime_iff_gcd_eq_one, gcd_fib_lucas]
  split_ifs with h3 <;> simp [h3]

/-! ### Anti-periodicity and McDaniel's bilateral congruence modulo `lucas (2 * k)` -/

/-- Bilateral four-step Fibonacci shift identity:
`fib (m + 4 * k) + fib m = lucas (2 * k) * fib (m + 2 * k)` for all `k m : ℤ`. -/
theorem fib_add_four_mul (k m : ℤ) :
    fib (m + 4 * k) + fib m = lucas (2 * k) * fib (m + 2 * k) := by
  have hpos := two_mul_fib_add (m + 2 * k) (2 * k)
  have hneg := two_mul_fib_add (m + 2 * k) (-(2 * k))
  have hev : Even (2 * k) := even_two_mul k
  have hL : lucas (-(2 * k)) = lucas (2 * k) := lucas_neg_of_even hev
  have hF : fib (-(2 * k)) = -fib (2 * k) := by simp [fib_neg, hev]
  rw [show m + 2 * k + 2 * k = m + 4 * k by ring] at hpos
  rw [show m + 2 * k + -(2 * k) = m by ring, hL, hF] at hneg
  linarith

/-- Anti-periodicity of `Int.fib` modulo `lucas (2 * k)` along shifts of `4 * k`:
`fib (m + 4 * k) ≡ -fib m [ZMOD lucas (2 * k)]` for all `k m : ℤ`. -/
theorem fib_add_four_mul_modEq (k m : ℤ) :
    fib (m + 4 * k) ≡ -fib m [ZMOD lucas (2 * k)] := by
  rw [modEq_iff_dvd]
  refine ⟨-fib (m + 2 * k), ?_⟩
  have h := fib_add_four_mul k m
  linarith

/-- Periodicity of `Int.fib` modulo `lucas (2 * k)` along shifts of `8 * k`:
`fib (m + 8 * k) ≡ fib m [ZMOD lucas (2 * k)]` for all `k m : ℤ`. -/
theorem fib_add_eight_mul_modEq (k m : ℤ) :
    fib (m + 8 * k) ≡ fib m [ZMOD lucas (2 * k)] := by
  have h1 : fib ((m + 4 * k) + 4 * k) ≡ -fib (m + 4 * k) [ZMOD lucas (2 * k)] :=
    fib_add_four_mul_modEq k (m + 4 * k)
  have h2 : -fib (m + 4 * k) ≡ -(-fib m) [ZMOD lucas (2 * k)] :=
    (fib_add_four_mul_modEq k m).neg
  rw [show m + 8 * k = (m + 4 * k) + 4 * k by ring]
  simpa using h1.trans h2

private theorem fib_add_eight_mul_natCast_modEq (k m : ℤ) :
    ∀ n : ℕ, fib (m + 8 * k * n) ≡ fib m [ZMOD lucas (2 * k)]
  | 0 => by simp
  | n + 1 => by
    have hstep : fib ((m + 8 * k * n) + 8 * k) ≡ fib (m + 8 * k * n) [ZMOD lucas (2 * k)] :=
      fib_add_eight_mul_modEq k (m + 8 * k * n)
    rw [show m + 8 * k * ((n + 1 : ℕ) : ℤ) = (m + 8 * k * n) + 8 * k by push_cast; ring]
    exact hstep.trans (fib_add_eight_mul_natCast_modEq k m n)

/-- Periodicity of `Int.fib` modulo `lucas (2 * k)` along arbitrary integer multiples of `8 * k`:
`fib (m + 8 * k * t) ≡ fib m [ZMOD lucas (2 * k)]` for all `k m t : ℤ`. -/
theorem fib_add_eight_mul_mul_modEq (k m t : ℤ) :
    fib (m + 8 * k * t) ≡ fib m [ZMOD lucas (2 * k)] := by
  obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
  · exact fib_add_eight_mul_natCast_modEq k m n
  · have h := fib_add_eight_mul_natCast_modEq k (m + 8 * k * -(n : ℤ)) n
    rw [show m + 8 * k * -(n : ℤ) + 8 * k * (n : ℤ) = m by ring] at h
    exact h.symm

/-- For an even integer `t`, shifting by `4 * k * t` preserves `Int.fib` modulo `lucas (2 * k)`. -/
theorem fib_add_four_mul_mul_modEq_of_even {k m t : ℤ} (ht : Even t) :
    fib (m + 4 * k * t) ≡ fib m [ZMOD lucas (2 * k)] := by
  obtain ⟨q, rfl⟩ := ht
  rw [show m + 4 * k * (q + q) = m + 8 * k * q by ring]
  exact fib_add_eight_mul_mul_modEq k m q

/-- For an odd integer `t`, shifting by `4 * k * t` negates `Int.fib` modulo `lucas (2 * k)`. -/
theorem fib_add_four_mul_mul_modEq_of_odd {k m t : ℤ} (ht : Odd t) :
    fib (m + 4 * k * t) ≡ -fib m [ZMOD lucas (2 * k)] := by
  obtain ⟨q, rfl⟩ := ht
  rw [show m + 4 * k * (2 * q + 1) = (m + 4 * k) + 8 * k * q by ring]
  exact (fib_add_eight_mul_mul_modEq k (m + 4 * k) q).trans (fib_add_four_mul_modEq k m)

/-- **McDaniel's bilateral congruence** (`g % 4 = 1` branch): for all `k m g : ℤ` with
`g % 4 = 1`, `fib (2 * k * g + m) ≡ fib (2 * k + m) [ZMOD lucas (2 * k)]`. -/
theorem fib_two_mul_mul_add_modEq_of_emod_four_eq_one {k m g : ℤ} (hg : g % 4 = 1) :
    fib (2 * k * g + m) ≡ fib (2 * k + m) [ZMOD lucas (2 * k)] := by
  have hg_eq : g = 4 * (g / 4) + 1 := by omega
  rw [show 2 * k * g + m = (2 * k + m) + 8 * k * (g / 4) by
    conv_lhs => rw [hg_eq]
    ring]
  exact fib_add_eight_mul_mul_modEq k (2 * k + m) (g / 4)

/-- **McDaniel's bilateral congruence** (`g % 4 = 3` branch): for all `k m g : ℤ` with
`g % 4 = 3`, `fib (2 * k * g + m) ≡ -fib (2 * k + m) [ZMOD lucas (2 * k)]`. -/
theorem fib_two_mul_mul_add_modEq_of_emod_four_eq_three {k m g : ℤ} (hg : g % 4 = 3) :
    fib (2 * k * g + m) ≡ -fib (2 * k + m) [ZMOD lucas (2 * k)] := by
  have hg_eq : g = 4 * (g / 4) + 3 := by omega
  rw [show 2 * k * g + m = ((2 * k + m) + 4 * k) + 8 * k * (g / 4) by
    conv_lhs => rw [hg_eq]
    ring]
  exact (fib_add_eight_mul_mul_modEq k ((2 * k + m) + 4 * k) (g / 4)).trans
    (fib_add_four_mul_modEq k (2 * k + m))

/-- **McDaniel's bilateral congruence** for arbitrary odd multipliers: for all `k m g : ℤ` with
`Odd g`, `fib (2 * k * g + m)` is congruent modulo `lucas (2 * k)` to `fib (2 * k + m)` when
`g % 4 = 1` and to `-fib (2 * k + m)` otherwise. -/
theorem fib_two_mul_mul_add_modEq_ite {k m g : ℤ} (hg : Odd g) :
    fib (2 * k * g + m) ≡
      (if g % 4 = 1 then fib (2 * k + m) else -fib (2 * k + m)) [ZMOD lucas (2 * k)] := by
  split_ifs with hg1
  · exact fib_two_mul_mul_add_modEq_of_emod_four_eq_one hg1
  · obtain ⟨q, rfl⟩ := hg
    exact fib_two_mul_mul_add_modEq_of_emod_four_eq_three (by omega)

/-! ### Negative-index benchmarks and sharpness of the odd-multiplier hypothesis -/

/-- Concrete negative-index benchmark for the `g % 4 = 1` branch of McDaniel's congruence at
`k = -2`, `m = -3`, `g = -3` (`fib 9 = 34 ≡ 13 = fib (-7) [ZMOD 7]`). -/
theorem fib_two_mul_mul_add_modEq_neg_two_neg_three_neg_three :
    fib (2 * (-2) * (-3) + (-3)) ≡ fib (2 * (-2) + (-3)) [ZMOD lucas (2 * (-2))] :=
  fib_two_mul_mul_add_modEq_of_emod_four_eq_one (by decide)

/-- Concrete negative-index benchmark for the `g % 4 = 3` branch of McDaniel's congruence at
`k = -2`, `m = -3`, `g = -5` (`fib 17 = 1597 ≡ -13 = -fib (-7) [ZMOD 7]`). -/
theorem fib_two_mul_mul_add_modEq_neg_two_neg_three_neg_five :
    fib (2 * (-2) * (-5) + (-3)) ≡ -fib (2 * (-2) + (-3)) [ZMOD lucas (2 * (-2))] :=
  fib_two_mul_mul_add_modEq_of_emod_four_eq_three (by decide)

/-- Non-vacuity witness showing that both residue branches (`g₁ % 4 = 1` and `g₃ % 4 = 3`) of
McDaniel's bilateral congruence are inhabited with strictly negative indices `k, m, g₁, g₃ < 0`. -/
theorem exists_neg_indices_fib_two_mul_mul_add_modEq :
    ∃ k < (0 : ℤ), ∃ m < (0 : ℤ), ∃ g₁ < (0 : ℤ), ∃ g₃ < (0 : ℤ),
      g₁ % 4 = 1 ∧ g₃ % 4 = 3 ∧
      fib (2 * k * g₁ + m) ≡ fib (2 * k + m) [ZMOD lucas (2 * k)] ∧
      fib (2 * k * g₃ + m) ≡ -fib (2 * k + m) [ZMOD lucas (2 * k)] :=
  ⟨-2, by decide, -3, by decide, -3, by decide, -5, by decide, by decide, by decide,
    fib_two_mul_mul_add_modEq_neg_two_neg_three_neg_three,
    fib_two_mul_mul_add_modEq_neg_two_neg_three_neg_five⟩

/-- Sharpness of `Odd g` in `Int.fib_two_mul_mul_add_modEq_ite`: at `k = 1`, `m = 0`, and even
multiplier `g = 2`, `fib 4 = 3` is congruent to neither `fib 2 = 1` nor `-fib 2 = -1` modulo
`lucas 2 = 3`. -/
theorem not_fib_two_mul_mul_add_modEq_of_even_two :
    ¬ fib (2 * 1 * 2 + 0) ≡ fib (2 * 1 + 0) [ZMOD lucas (2 * 1)] ∧
      ¬ fib (2 * 1 * 2 + 0) ≡ -fib (2 * 1 + 0) [ZMOD lucas (2 * 1)] := by
  have hf4 : fib 4 = 3 := by
    have h3 : fib 3 = 2 := by simpa using fib_add_two 1
    simpa [h3] using fib_add_two 2
  rw [show (2 : ℤ) * 1 * 2 + 0 = 4 from rfl, show (2 : ℤ) * 1 + 0 = 2 from rfl,
    show (2 : ℤ) * 1 = 2 from rfl, hf4, fib_two, lucas_two]
  decide

/-- Existential sharpness witness showing that `Odd g` cannot be dropped in McDaniel's bilateral
congruence. -/
theorem exists_even_not_fib_two_mul_mul_add_modEq :
    ∃ k m g : ℤ, Even g ∧
      ¬ fib (2 * k * g + m) ≡ fib (2 * k + m) [ZMOD lucas (2 * k)] ∧
      ¬ fib (2 * k * g + m) ≡ -fib (2 * k + m) [ZMOD lucas (2 * k)] :=
  ⟨1, 0, 2, ⟨1, rfl⟩, not_fib_two_mul_mul_add_modEq_of_even_two.1,
    not_fib_two_mul_mul_add_modEq_of_even_two.2⟩

end Int
