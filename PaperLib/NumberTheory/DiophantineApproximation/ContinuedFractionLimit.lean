module

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.PartialQuotients

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Infinite Regular Continued Fractions and Irrationality Exponent Realization

This module develops reusable continued-fraction realization infrastructure for infinite sequences
of positive integers `a : ℕ → ℕ` (`∀ k, 1 ≤ a k`) with an integer head `a₀ : ℤ`, bridging
explicit sequence-indexed generalized continued fractions `GenContFract.ofSeq a₀ a` to
Mathlib's `GenContFract.of`, `Real.convergent`, `Real.partialQuotient`, and
`TauCeti.irrationalityExponent`:

1. **Sequence continued fractions and integer continuants**: `GenContFract.ofSeq a₀ a` encoding
   `[a₀; a 0, a 1, …]` over `ℝ`, integer continuant sequences `Real.contDen a` (`q_n`) and
   `Real.contNum a₀ a` (`p_n`), Euler–Cassini determinant identity, coprimality, shift formulas,
   positivity, monotonicity, Fibonacci and exponential growth `2 ^ (n / 2) ≤ Real.contDen a n`,
   and exact identification with `(GenContFract.ofSeq a₀ a).nums` and `.dens`.
2. **Convergence, value realization, and shift recurrence**: Cauchy convergence of
   `(GenContFract.ofSeq a₀ a).convs`, the realized limit `Real.ofContFract a₀ a`, strict even–odd
   bracketing, unit-interval enclosure `(a₀ : ℝ) < Real.ofContFract a₀ a < (a₀ : ℝ) + 1`, the
   Gauss shift identity
   `Real.ofContFract a₀ a = a₀ + (Real.ofContFract (a 0) (fun k ↦ a (k + 1)))⁻¹`,
   exact floor and fractional part evaluation, and irrationality.
3. **Canonical continued-fraction identification and irrationality exponent**: exact identification
   of `GenContFract.of (Real.ofContFract a₀ a)` with `GenContFract.ofSeq a₀ a`, partial
   denominators, `Real.partialQuotient`, reduced convergent denominators and numerators, and the
   partial-quotient irrationality exponent formula `Real.irrationalityExponent_ofContFract`.
4. **Benchmarks and sharpness**: exact evaluations
   `Real.ofContFract 1 (fun _ ↦ 1) = Real.goldenRatio`,
   `Real.ofContFract 0 (fun _ ↦ 1) = Real.goldenRatio⁻¹`, `Real.ofContFract 1 (fun _ ↦ 2) = √2`,
   bounded-partial-quotient and `μ = 2` consequences, and sharpness of the positivity hypothesis
   `∀ k, 1 ≤ a k`.

## Main declarations

- `GenContFract.ofSeq`, `GenContFract.ofSeq_def`, `GenContFract.ofSeq_h`,
  `GenContFract.ofSeq_s_get?`, `GenContFract.ofSeq_partNums_get?`,
  `GenContFract.ofSeq_partDens_get?`, `GenContFract.isSimpContFract_ofSeq`,
  `GenContFract.not_terminatedAt_ofSeq`.
- `Real.contDen`, `Real.contDen_def`, `Real.contDen_zero`, `Real.contDen_one`,
  `Real.contDen_add_two`, `Real.contNum`, `Real.contNum_def`, `Real.contNum_zero`,
  `Real.contNum_one`, `Real.contNum_add_two`, `Real.one_le_contDen`, `Real.contDen_pos`,
  `Real.monotone_contDen`, `Real.contDen_strictMono_of_pos`, `Real.fib_succ_le_contDen`,
  `Real.two_pow_div_two_le_contDen`, `Real.tendsto_contDen`, `Real.contNum_mul_contDen_succ_sub`,
  `Real.isCoprime_contNum_contDen`, `GenContFract.ofSeq_nums`, `GenContFract.ofSeq_dens`.
- `Real.ofContFract`, `Real.ofContFract_def`, `Real.tendsto_ofContFract_convs`,
  `Real.ofContFract_mem_Ioo`, `Real.ofContFract_eq_add_inv`, `Real.floor_ofContFract`,
  `Real.fract_ofContFract`, `Real.irrational_ofContFract`.
- `Real.of_ofContFract`, `Real.partDens_of_ofContFract`, `Real.partialQuotient_ofContFract`,
  `Real.den_convergent_ofContFract`, `Real.num_convergent_ofContFract`,
  `Real.irrationalityExponent_ofContFract`.
- `Real.contDen_one_eq_fib`, `Real.ofContFract_one_one`, `Real.ofContFract_zero_one`,
  `Real.ofContFract_one_two`, `Real.hasBoundedPartialQuotients_ofContFract`,
  `Real.irrationalityExponent_ofContFract_of_bdd`,
  `Real.irrationalityExponent_ofContFract_zero_one`,
  `Real.irrationalityExponent_ofContFract_one_one`,
  `GenContFract.not_exists_tendsto_ofSeq_convs_zero_tail`,
  `Real.two_pow_div_two_le_contDen_sharp`.

## References

* Alex Meiburg, *Bounds on Irrationality Measures and the Flint-Hills Series*, arXiv:2208.13356
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped ENNReal Topology

namespace GenContFract

/-! ### Sequence-indexed generalized continued fractions -/

/-- The infinite generalized continued fraction `[a₀; a 0, a 1, …]` over `ℝ` with integer head
`a₀ : ℤ`, all partial numerators equal to `1`, and `k`-th partial denominator `(a k : ℝ)`. -/
def ofSeq (a₀ : ℤ) (a : ℕ → ℕ) : GenContFract ℝ :=
  ⟨(a₀ : ℝ), Stream'.Seq.ofStream fun k ↦ ⟨1, (a k : ℝ)⟩⟩

/-- Definitional equality for `GenContFract.ofSeq`. -/
theorem ofSeq_def (a₀ : ℤ) (a : ℕ → ℕ) :
    ofSeq a₀ a = ⟨(a₀ : ℝ), Stream'.Seq.ofStream fun k ↦ ⟨1, (a k : ℝ)⟩⟩ := by
  rfl

/-- The head term of `GenContFract.ofSeq a₀ a` is `(a₀ : ℝ)`. -/
@[simp, grind =]
theorem ofSeq_h (a₀ : ℤ) (a : ℕ → ℕ) : (ofSeq a₀ a).h = (a₀ : ℝ) := by
  rfl

/-- The partial pair sequence of `GenContFract.ofSeq a₀ a`. -/
theorem ofSeq_s (a₀ : ℤ) (a : ℕ → ℕ) :
    (ofSeq a₀ a).s = Stream'.Seq.ofStream fun k ↦ ⟨1, (a k : ℝ)⟩ := by
  rfl

/-- The `k`-th partial pair of `GenContFract.ofSeq a₀ a` is `some ⟨1, (a k : ℝ)⟩`. -/
@[simp, grind =]
theorem ofSeq_s_get? (a₀ : ℤ) (a : ℕ → ℕ) (k : ℕ) :
    (ofSeq a₀ a).s.get? k = some ⟨1, (a k : ℝ)⟩ := by
  rfl

/-- The partial numerator stream of `GenContFract.ofSeq a₀ a` is identically `1`. -/
theorem ofSeq_partNums (a₀ : ℤ) (a : ℕ → ℕ) :
    (ofSeq a₀ a).partNums = Stream'.Seq.ofStream fun _ ↦ (1 : ℝ) :=
  Stream'.Seq.ext fun _ ↦ rfl

/-- The `k`-th partial numerator of `GenContFract.ofSeq a₀ a` is `some 1`. -/
@[simp, grind =]
theorem ofSeq_partNums_get? (a₀ : ℤ) (a : ℕ → ℕ) (k : ℕ) :
    (ofSeq a₀ a).partNums.get? k = some (1 : ℝ) := by
  rfl

/-- The partial denominator stream of `GenContFract.ofSeq a₀ a`. -/
theorem ofSeq_partDens (a₀ : ℤ) (a : ℕ → ℕ) :
    (ofSeq a₀ a).partDens = Stream'.Seq.ofStream fun k ↦ (a k : ℝ) :=
  Stream'.Seq.ext fun _ ↦ rfl

/-- The `k`-th partial denominator of `GenContFract.ofSeq a₀ a` is `some (a k : ℝ)`. -/
@[simp, grind =]
theorem ofSeq_partDens_get? (a₀ : ℤ) (a : ℕ → ℕ) (k : ℕ) :
    (ofSeq a₀ a).partDens.get? k = some (a k : ℝ) := by
  rfl

/-- `GenContFract.ofSeq a₀ a` is a simple continued fraction. -/
@[simp]
theorem isSimpContFract_ofSeq (a₀ : ℤ) (a : ℕ → ℕ) : (ofSeq a₀ a).IsSimpContFract := by
  intro k x hx
  rw [ofSeq_partNums_get?, Option.some.injEq] at hx
  exact hx.symm

/-- `GenContFract.ofSeq a₀ a` never terminates at any index `k : ℕ`. -/
@[simp]
theorem not_terminatedAt_ofSeq (a₀ : ℤ) (a : ℕ → ℕ) (k : ℕ) : ¬(ofSeq a₀ a).TerminatedAt k := by
  rw [terminatedAt_iff_s_none, ofSeq_s_get?]
  exact Option.some_ne_none _

/-- Tail shift identity for `(GenContFract.ofSeq a₀ a).s`. -/
theorem ofSeq_s_tail (a₀ : ℤ) (a : ℕ → ℕ) :
    (ofSeq a₀ a).s.tail = (ofSeq (a 0 : ℤ) fun k ↦ a (k + 1)).s :=
  Stream'.Seq.ext fun _ ↦ rfl

end GenContFract

namespace Real

/-! ### Integer continuant sequences -/

/-- The `n`-th continuant denominator `q_n(a) ∈ ℕ` of `[a₀; a 0, a 1, …]`, defined recursively by
`q_0(a) = 1`, `q_1(a) = a 0`, and `q_{n+2}(a) = a (n + 1) * q_{n+1}(a) + q_n(a)`. -/
def contDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * contDen a (n + 1) + contDen a n

/-- Definitional recurrence equation for `Real.contDen`. -/
theorem contDen_def (a : ℕ → ℕ) (n : ℕ) :
    contDen a n =
      match n with
      | 0 => 1
      | 1 => a 0
      | k + 2 => a (k + 1) * contDen a (k + 1) + contDen a k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value `Real.contDen a 0 = 1`. -/
@[simp, grind =]
theorem contDen_zero (a : ℕ → ℕ) : contDen a 0 = 1 := by
  rfl

/-- Base value `Real.contDen a 1 = a 0`. -/
@[simp, grind =]
theorem contDen_one (a : ℕ → ℕ) : contDen a 1 = a 0 := by
  rfl

/-- Two-step recurrence `Real.contDen a (n + 2) = a (n + 1) * contDen a (n + 1) + contDen a n`. -/
@[simp, grind =]
theorem contDen_add_two (a : ℕ → ℕ) (n : ℕ) :
    contDen a (n + 2) = a (n + 1) * contDen a (n + 1) + contDen a n := by
  rfl

/-- The `n`-th continuant numerator `p_n(a₀, a) ∈ ℤ` of `[a₀; a 0, a 1, …]`, defined recursively
by `p_0(a₀, a) = a₀`, `p_1(a₀, a) = a₀ * a 0 + 1`, and
`p_{n+2}(a₀, a) = (a (n + 1) : ℤ) * p_{n+1}(a₀, a) + p_n(a₀, a)`. -/
def contNum (a₀ : ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => a₀
  | 1 => a₀ * (a 0 : ℤ) + 1
  | n + 2 => (a (n + 1) : ℤ) * contNum a₀ a (n + 1) + contNum a₀ a n

/-- Definitional recurrence equation for `Real.contNum`. -/
theorem contNum_def (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    contNum a₀ a n =
      match n with
      | 0 => a₀
      | 1 => a₀ * (a 0 : ℤ) + 1
      | k + 2 => (a (k + 1) : ℤ) * contNum a₀ a (k + 1) + contNum a₀ a k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value `Real.contNum a₀ a 0 = a₀`. -/
@[simp, grind =]
theorem contNum_zero (a₀ : ℤ) (a : ℕ → ℕ) : contNum a₀ a 0 = a₀ := by
  rfl

/-- Base value `Real.contNum a₀ a 1 = a₀ * (a 0 : ℤ) + 1`. -/
@[simp, grind =]
theorem contNum_one (a₀ : ℤ) (a : ℕ → ℕ) : contNum a₀ a 1 = a₀ * (a 0 : ℤ) + 1 := by
  rfl

/-- Two-step recurrence
`Real.contNum a₀ a (n + 2) = (a (n + 1) : ℤ) * contNum a₀ a (n + 1) + contNum a₀ a n`. -/
@[simp, grind =]
theorem contNum_add_two (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    contNum a₀ a (n + 2) = (a (n + 1) : ℤ) * contNum a₀ a (n + 1) + contNum a₀ a n := by
  rfl

/-- `Real.contDen a n` depends only on `a k` for `k < n`. -/
theorem contDen_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, a k = b k) :
    contDen a n = contDen b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · exact h 0 Nat.zero_lt_one
    · rw [contDen_add_two, contDen_add_two, h (k + 1) (by omega),
        ih (k + 1) (by omega) fun j hj ↦ h j (by omega),
        ih k (by omega) fun j hj ↦ h j (by omega)]

/-- `Real.contNum a₀ a n` depends only on `a k` for `k < n`. -/
theorem contNum_congr (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, a k = b k) :
    contNum a₀ a n = contNum a₀ b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [h 0 Nat.zero_lt_one]
    · rw [contNum_add_two, contNum_add_two, h (k + 1) (by omega),
        ih (k + 1) (by omega) fun j hj ↦ h j (by omega),
        ih k (by omega) fun j hj ↦ h j (by omega)]

/-- Shift identity: `contNum (a 0 : ℤ) (fun k ↦ a (k + 1)) n = (contDen a (n + 1) : ℤ)`. -/
theorem contNum_shift (a : ℕ → ℕ) (n : ℕ) :
    contNum (a 0 : ℤ) (fun k ↦ a (k + 1)) n = (contDen a (n + 1) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [contDen_add_two]; ring
    · rw [contNum_add_two, contDen_add_two, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

/-- Head-splitting identity:
`contNum a₀ a (n + 1) = a₀ * (contDen a (n + 1) : ℤ) + (contDen (fun k ↦ a (k + 1)) n : ℤ)`. -/
theorem contNum_succ_eq_add_contDen (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    contNum a₀ a (n + 1) =
      a₀ * (contDen a (n + 1) : ℤ) + (contDen (fun k ↦ a (k + 1)) n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [contNum_add_two a₀ a (k + 1), contDen_add_two a (k + 1),
        contDen_add_two (fun j ↦ a (j + 1)) k, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

/-- **Euler–Cassini determinant identity** for `Real.contNum` and `Real.contDen`:
`p_n * q_{n+1} - p_{n+1} * q_n = (-1) ^ (n + 1)`. -/
theorem contNum_mul_contDen_succ_sub (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    contNum a₀ a n * (contDen a (n + 1) : ℤ) - contNum a₀ a (n + 1) * (contDen a n : ℤ) =
      (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [contNum_add_two, contDen_add_two, pow_succ]
    push_cast
    linear_combination -ih

/-- Adjacent continuants `Real.contNum a₀ a n` and `Real.contDen a n` are Bézout-coprime in `ℤ`. -/
theorem isCoprime_contNum_contDen (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    IsCoprime (contNum a₀ a n) (contDen a n : ℤ) := by
  have hdet := contNum_mul_contDen_succ_sub a₀ a n
  set u : ℤ := (-1 : ℤ) ^ (n + 1)
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  exact ⟨u * (contDen a (n + 1) : ℤ), -u * contNum a₀ a (n + 1), by
    linear_combination u * hdet + hu⟩

/-- Coprimality in `ℕ` of `|(Real.contNum a₀ a n)|` and `Real.contDen a n`. -/
theorem natCoprime_contNum_contDen (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (contNum a₀ a n).natAbs (contDen a n) := by
  simpa [Int.natAbs_natCast] using
    Int.isCoprime_iff_nat_coprime.mp (isCoprime_contNum_contDen a₀ a n)

/-- Lower bound `a n * Real.contDen a n ≤ Real.contDen a (n + 1)`. -/
theorem mul_contDen_le_contDen_succ (a : ℕ → ℕ) (n : ℕ) :
    a n * contDen a n ≤ contDen a (n + 1) := by
  cases n with
  | zero => simp
  | succ k => rw [contDen_add_two]; omega

private lemma two_pow_div_two_le_fib : ∀ n : ℕ, 2 ^ (n / 2) ≤ Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have hk := ih k (by omega)
      have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ', hfib]
      omega

/-! ### Growth bounds for `Real.contDen` -/

section ContDenBounds

variable {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k)
include ha

/-- Fibonacci lower bound `Nat.fib (n + 1) ≤ Real.contDen a n` when `∀ k, 1 ≤ a k`. -/
theorem fib_succ_le_contDen (n : ℕ) : Nat.fib (n + 1) ≤ contDen a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using ha 0
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hmul : Nat.fib (k + 2) ≤ a (k + 1) * contDen a (k + 1) :=
        calc Nat.fib (k + 2) = 1 * Nat.fib (k + 2) := (one_mul _).symm
          _ ≤ a (k + 1) * contDen a (k + 1) := Nat.mul_le_mul (ha (k + 1)) hk1
      rw [contDen_add_two, show k + 2 + 1 = (k + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
      exact add_le_add hmul hk0

/-- Positivity lower bound `1 ≤ Real.contDen a n` when `∀ k, 1 ≤ a k`. -/
theorem one_le_contDen (n : ℕ) : 1 ≤ contDen a n :=
  (Nat.fib_pos.mpr (Nat.succ_pos n)).trans_le (fib_succ_le_contDen ha n)

/-- Strict positivity `0 < Real.contDen a n` when `∀ k, 1 ≤ a k`. -/
theorem contDen_pos (n : ℕ) : 0 < contDen a n :=
  Nat.zero_lt_one.trans_le (one_le_contDen ha n)

/-- One-step monotonicity `Real.contDen a n ≤ Real.contDen a (n + 1)` when `∀ k, 1 ≤ a k`. -/
theorem contDen_le_succ (n : ℕ) : contDen a n ≤ contDen a (n + 1) := by
  cases n with
  | zero => simpa using ha 0
  | succ k =>
    rw [contDen_add_two]
    have hmul : contDen a (k + 1) ≤ a (k + 1) * contDen a (k + 1) :=
      Nat.le_mul_of_pos_left _ (ha (k + 1))
    omega

/-- Monotonicity of `Real.contDen a` when `∀ k, 1 ≤ a k`. -/
theorem monotone_contDen : Monotone (contDen a) :=
  monotone_nat_of_le_succ (contDen_le_succ ha)

/-- Strict one-step growth `Real.contDen a n < Real.contDen a (n + 1)` for `1 ≤ n`. -/
theorem contDen_lt_succ {n : ℕ} (hn : 1 ≤ n) : contDen a n < contDen a (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [contDen_add_two]
  have hmul : contDen a (k + 1) ≤ a (k + 1) * contDen a (k + 1) :=
    Nat.le_mul_of_pos_left _ (ha (k + 1))
  have hpos : 0 < contDen a k := contDen_pos ha k
  omega

/-- Strict monotonicity `Real.contDen a m < Real.contDen a n` for `1 ≤ m < n`. -/
theorem contDen_strictMono_of_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    contDen a m < contDen a n :=
  (contDen_lt_succ ha hm).trans_le (monotone_contDen ha hmn)

/-- Upper bound `Real.contDen a (n + 1) ≤ (a n + 1) * Real.contDen a n`. -/
theorem contDen_succ_le_add_one_mul_contDen (n : ℕ) :
    contDen a (n + 1) ≤ (a n + 1) * contDen a n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [contDen_add_two, add_mul, one_mul]
    exact Nat.add_le_add_left (contDen_le_succ ha k) _

/-- Exponential lower bound `2 ^ (n / 2) ≤ Real.contDen a n` when `∀ k, 1 ≤ a k`. -/
theorem two_pow_div_two_le_contDen (n : ℕ) : 2 ^ (n / 2) ≤ contDen a n :=
  (two_pow_div_two_le_fib n).trans (fib_succ_le_contDen ha n)

/-- Linear lower bound `n ≤ Real.contDen a n` when `∀ k, 1 ≤ a k`. -/
theorem le_contDen (n : ℕ) : n ≤ contDen a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using ha 0
    · have hk1 := ih (k + 1) (by omega)
      have hpos : 0 < contDen a k := contDen_pos ha k
      have hmul : contDen a (k + 1) ≤ a (k + 1) * contDen a (k + 1) :=
        Nat.le_mul_of_pos_left _ (ha (k + 1))
      rw [contDen_add_two]
      omega

/-- The continuant denominators `Real.contDen a n` tend to infinity when `∀ k, 1 ≤ a k`. -/
theorem tendsto_contDen : Tendsto (contDen a) atTop atTop :=
  tendsto_atTop_mono (le_contDen ha) tendsto_id

end ContDenBounds

end Real

namespace GenContFract

/-! ### Identification of `GenContFract.ofSeq` continuants and convergence -/

/-- Exact identification of the auxiliary continuants of `GenContFract.ofSeq a₀ a` at `n + 1`
with `(Real.contNum a₀ a n, Real.contDen a n)` cast into `ℝ`. -/
theorem ofSeq_contsAux_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (ofSeq a₀ a).contsAux (n + 1) = ⟨(Real.contNum a₀ a n : ℝ), (Real.contDen a n : ℝ)⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have hs : (ofSeq a₀ a).s.get? 0 = some ⟨1, (a 0 : ℝ)⟩ := ofSeq_s_get? a₀ a 0
      rw [contsAux_recurrence hs zeroth_contAux_eq_one_zero (first_contAux_eq_h_one)]
      simp [mul_comm]
    · have hs : (ofSeq a₀ a).s.get? (k + 1) = some ⟨1, (a (k + 1) : ℝ)⟩ :=
        ofSeq_s_get? a₀ a (k + 1)
      rw [contsAux_recurrence hs (ih k (by omega)) (ih (k + 1) (by omega))]
      simp only [Real.contNum_add_two, Real.contDen_add_two]
      push_cast
      ring_nf

/-- Exact identification `(GenContFract.ofSeq a₀ a).nums n = (Real.contNum a₀ a n : ℝ)`. -/
theorem ofSeq_nums (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (ofSeq a₀ a).nums n = (Real.contNum a₀ a n : ℝ) := by
  rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, ofSeq_contsAux_succ]

/-- Exact identification `(GenContFract.ofSeq a₀ a).dens n = (Real.contDen a n : ℝ)`. -/
theorem ofSeq_dens (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (ofSeq a₀ a).dens n = (Real.contDen a n : ℝ) := by
  rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, ofSeq_contsAux_succ]

/-- Explicit ratio formula
`(GenContFract.ofSeq a₀ a).convs n = (Real.contNum a₀ a n : ℝ) / Real.contDen a n`. -/
theorem ofSeq_convs (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (ofSeq a₀ a).convs n = (Real.contNum a₀ a n : ℝ) / Real.contDen a n := by
  rw [conv_eq_num_div_den, ofSeq_nums, ofSeq_dens]

section Convergence

variable (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k)
include ha

private lemma contDen_real_pos (n : ℕ) : (0 : ℝ) < Real.contDen a n :=
  Nat.cast_pos.mpr (Real.contDen_pos ha n)

/-- One-step convergent difference:
`convs (n + 1) - convs n = (-1) ^ n / (Real.contDen a n * Real.contDen a (n + 1))`. -/
theorem ofSeq_convs_succ_sub (n : ℕ) :
    (ofSeq a₀ a).convs (n + 1) - (ofSeq a₀ a).convs n =
      (-1 : ℝ) ^ n / ((Real.contDen a n : ℝ) * Real.contDen a (n + 1)) := by
  have hq0 : (Real.contDen a n : ℝ) ≠ 0 := (contDen_real_pos ha n).ne'
  have hq1 : (Real.contDen a (n + 1) : ℝ) ≠ 0 := (contDen_real_pos ha (n + 1)).ne'
  have hdet : (Real.contNum a₀ a (n + 1) : ℝ) * Real.contDen a n -
      (Real.contNum a₀ a n : ℝ) * Real.contDen a (n + 1) = (-1 : ℝ) ^ n := by
    have hz := Real.contNum_mul_contDen_succ_sub a₀ a n
    have hz' : Real.contNum a₀ a (n + 1) * (Real.contDen a n : ℤ) -
        Real.contNum a₀ a n * (Real.contDen a (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
      rw [pow_succ] at hz
      linear_combination -hz
    exact_mod_cast hz'
  rw [ofSeq_convs, ofSeq_convs, div_sub_div _ _ hq1 hq0]
  congr 1
  · linear_combination hdet
  · ring

/-- Two-step convergent difference:
`convs (n + 2) - convs n = (-1) ^ n * a (n + 1) / (Real.contDen a n * Real.contDen a (n + 2))`. -/
theorem ofSeq_convs_add_two_sub (n : ℕ) :
    (ofSeq a₀ a).convs (n + 2) - (ofSeq a₀ a).convs n =
      (-1 : ℝ) ^ n * (a (n + 1) : ℝ) / ((Real.contDen a n : ℝ) * Real.contDen a (n + 2)) := by
  have hq0 : (Real.contDen a n : ℝ) ≠ 0 := (contDen_real_pos ha n).ne'
  have hq2 : (Real.contDen a (n + 2) : ℝ) ≠ 0 := (contDen_real_pos ha (n + 2)).ne'
  have hdet1 : (Real.contNum a₀ a (n + 1) : ℝ) * Real.contDen a n -
      (Real.contNum a₀ a n : ℝ) * Real.contDen a (n + 1) = (-1 : ℝ) ^ n := by
    have hz := Real.contNum_mul_contDen_succ_sub a₀ a n
    have hz' : Real.contNum a₀ a (n + 1) * (Real.contDen a n : ℤ) -
        Real.contNum a₀ a n * (Real.contDen a (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
      rw [pow_succ] at hz
      linear_combination -hz
    exact_mod_cast hz'
  rw [ofSeq_convs, ofSeq_convs, div_sub_div _ _ hq2 hq0]
  congr 1
  · simp only [Real.contNum_add_two, Real.contDen_add_two]
    push_cast
    linear_combination (a (n + 1) : ℝ) * hdet1
  · ring

/-- Absolute one-step convergent difference:
`|(ofSeq a₀ a).convs (n + 1) - (ofSeq a₀ a).convs n| = 1 / (q_n * q_{n+1})`. -/
theorem abs_ofSeq_convs_succ_sub (n : ℕ) :
    |(ofSeq a₀ a).convs (n + 1) - (ofSeq a₀ a).convs n| =
      1 / ((Real.contDen a n : ℝ) * Real.contDen a (n + 1)) := by
  have hpos : 0 < (Real.contDen a n : ℝ) * Real.contDen a (n + 1) :=
    mul_pos (contDen_real_pos ha n) (contDen_real_pos ha (n + 1))
  rw [ofSeq_convs_succ_sub a₀ ha n, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos]

/-- When `∀ k, 1 ≤ a k`, the convergent sequence `(GenContFract.ofSeq a₀ a).convs` is Cauchy in
`ℝ`, with geometric step bound `dist (convs n) (convs (n + 1)) ≤ (1 / 2) ^ n`. -/
theorem cauchySeq_ofSeq_convs : CauchySeq (ofSeq a₀ a).convs := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n ↦ ?_
  rw [Real.dist_eq, abs_sub_comm, abs_ofSeq_convs_succ_sub a₀ ha n, one_mul, one_div,
    one_div, inv_pow]
  have h1 : (2 : ℝ) ^ (n / 2) ≤ Real.contDen a n := by
    exact_mod_cast Real.two_pow_div_two_le_contDen ha n
  have h2 : (2 : ℝ) ^ ((n + 1) / 2) ≤ Real.contDen a (n + 1) := by
    exact_mod_cast Real.two_pow_div_two_le_contDen ha (n + 1)
  have hpow : (2 : ℝ) ^ n ≤ (Real.contDen a n : ℝ) * Real.contDen a (n + 1) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2 + (n + 1) / 2) := by
          congr 1; omega
      _ = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ ((n + 1) / 2) := pow_add _ _ _
      _ ≤ (Real.contDen a n : ℝ) * Real.contDen a (n + 1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  exact inv_anti₀ (by positivity) hpow

/-- The even-indexed convergents `k ↦ (GenContFract.ofSeq a₀ a).convs (2 * k)` are strictly
increasing when `∀ k, 1 ≤ a k`. -/
theorem strictMono_ofSeq_convs_even :
    StrictMono fun k : ℕ ↦ (ofSeq a₀ a).convs (2 * k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hdiff := ofSeq_convs_add_two_sub a₀ ha (2 * k)
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  have ha1 : (0 : ℝ) < a (2 * k + 1) := Nat.cast_pos.mpr (ha (2 * k + 1))
  have hden : 0 < (Real.contDen a (2 * k) : ℝ) * Real.contDen a (2 * k + 2) :=
    mul_pos (contDen_real_pos ha (2 * k)) (contDen_real_pos ha (2 * k + 2))
  rw [hpow, one_mul] at hdiff
  have hpos : 0 < (ofSeq a₀ a).convs (2 * k + 2) - (ofSeq a₀ a).convs (2 * k) := by
    rw [hdiff]
    exact div_pos ha1 hden
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  linarith

/-- The odd-indexed convergents `k ↦ (GenContFract.ofSeq a₀ a).convs (2 * k + 1)` are strictly
decreasing when `∀ k, 1 ≤ a k`. -/
theorem strictAnti_ofSeq_convs_odd :
    StrictAnti fun k : ℕ ↦ (ofSeq a₀ a).convs (2 * k + 1) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hdiff := ofSeq_convs_add_two_sub a₀ ha (2 * k + 1)
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
  have ha1 : (0 : ℝ) < a (2 * k + 2) := Nat.cast_pos.mpr (ha (2 * k + 2))
  have hden : 0 < (Real.contDen a (2 * k + 1) : ℝ) * Real.contDen a (2 * k + 3) :=
    mul_pos (contDen_real_pos ha (2 * k + 1)) (contDen_real_pos ha (2 * k + 3))
  rw [hpow, neg_one_mul, neg_div] at hdiff
  have hneg : (ofSeq a₀ a).convs (2 * k + 3) - (ofSeq a₀ a).convs (2 * k + 1) < 0 := by
    rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, hdiff]
    exact neg_lt_zero.mpr (div_pos ha1 hden)
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  linarith

end Convergence

end GenContFract

namespace Real

/-! ### Value realization, bracketing, and Gauss shift recurrence -/

/-- The real number `[a₀; a 0, a 1, …]` realized as the limit of the convergents of
`GenContFract.ofSeq a₀ a`. -/
noncomputable def ofContFract (a₀ : ℤ) (a : ℕ → ℕ) : ℝ :=
  limUnder atTop (GenContFract.ofSeq a₀ a).convs

/-- Definitional equality for `Real.ofContFract`. -/
theorem ofContFract_def (a₀ : ℤ) (a : ℕ → ℕ) :
    ofContFract a₀ a = limUnder atTop (GenContFract.ofSeq a₀ a).convs := by
  rfl

section Realization

variable (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k)
include ha

/-- When `∀ k, 1 ≤ a k`, the convergents `(GenContFract.ofSeq a₀ a).convs` converge to
`Real.ofContFract a₀ a`. -/
theorem tendsto_ofContFract_convs :
    Tendsto (GenContFract.ofSeq a₀ a).convs atTop (𝓝 (ofContFract a₀ a)) :=
  (GenContFract.cauchySeq_ofSeq_convs a₀ ha).tendsto_limUnder

/-- Strict lower bracketing: every even convergent lies strictly below `Real.ofContFract a₀ a`. -/
theorem ofSeq_convs_even_lt_ofContFract (k : ℕ) :
    (GenContFract.ofSeq a₀ a).convs (2 * k) < ofContFract a₀ a := by
  have he : Tendsto (fun m : ℕ ↦ (GenContFract.ofSeq a₀ a).convs (2 * m)) atTop
      (𝓝 (ofContFract a₀ a)) :=
    (tendsto_ofContFract_convs a₀ ha).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have hmono : Monotone fun m : ℕ ↦ (GenContFract.ofSeq a₀ a).convs (2 * m) :=
    (GenContFract.strictMono_ofSeq_convs_even a₀ ha).monotone
  have hlt : (GenContFract.ofSeq a₀ a).convs (2 * k) <
      (GenContFract.ofSeq a₀ a).convs (2 * (k + 1)) :=
    GenContFract.strictMono_ofSeq_convs_even a₀ ha (Nat.lt_succ_self k)
  exact hlt.trans_le (hmono.ge_of_tendsto he (k + 1))

/-- Strict upper bracketing: `Real.ofContFract a₀ a` lies strictly below every odd convergent. -/
theorem ofContFract_lt_ofSeq_convs_odd (k : ℕ) :
    ofContFract a₀ a < (GenContFract.ofSeq a₀ a).convs (2 * k + 1) := by
  have ho : Tendsto (fun m : ℕ ↦ (GenContFract.ofSeq a₀ a).convs (2 * m + 1)) atTop
      (𝓝 (ofContFract a₀ a)) :=
    (tendsto_ofContFract_convs a₀ ha).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have hanti : Antitone fun m : ℕ ↦ (GenContFract.ofSeq a₀ a).convs (2 * m + 1) :=
    (GenContFract.strictAnti_ofSeq_convs_odd a₀ ha).antitone
  have hlt : (GenContFract.ofSeq a₀ a).convs (2 * (k + 1) + 1) <
      (GenContFract.ofSeq a₀ a).convs (2 * k + 1) :=
    GenContFract.strictAnti_ofSeq_convs_odd a₀ ha (Nat.lt_succ_self k)
  exact (hanti.le_of_tendsto ho (k + 1)).trans_lt hlt

/-- **Unit-interval enclosure**: when `∀ k, 1 ≤ a k`, `Real.ofContFract a₀ a` lies strictly
between `(a₀ : ℝ)` and `(a₀ : ℝ) + 1`. -/
theorem ofContFract_mem_Ioo :
    (a₀ : ℝ) < ofContFract a₀ a ∧ ofContFract a₀ a < (a₀ : ℝ) + 1 := by
  have hlo : (GenContFract.ofSeq a₀ a).convs (2 * 0) < ofContFract a₀ a :=
    ofSeq_convs_even_lt_ofContFract a₀ ha 0
  have hhi : ofContFract a₀ a < (GenContFract.ofSeq a₀ a).convs (2 * 0 + 1) :=
    ofContFract_lt_ofSeq_convs_odd a₀ ha 0
  rw [mul_zero, GenContFract.ofSeq_convs, contNum_zero, contDen_zero, Nat.cast_one, div_one] at hlo
  rw [mul_zero, zero_add, GenContFract.ofSeq_convs, contNum_one, contDen_one] at hhi
  have ha0 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
  have h1_eq : (↑(a₀ * (a 0 : ℤ) + 1) : ℝ) / (a 0 : ℝ) = (a₀ : ℝ) + (a 0 : ℝ)⁻¹ := by
    push_cast
    field_simp
  have hinv_le : (a 0 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha0
  exact ⟨hlo, hhi.trans_le (by linarith)⟩

/-- **Gauss shift recurrence**: when `∀ k, 1 ≤ a k`,
`Real.ofContFract a₀ a = (a₀ : ℝ) + (Real.ofContFract (a 0 : ℤ) (fun k ↦ a (k + 1)))⁻¹`. -/
theorem ofContFract_eq_add_inv :
    ofContFract a₀ a = (a₀ : ℝ) + (ofContFract (a 0 : ℤ) fun k ↦ a (k + 1))⁻¹ := by
  let b : ℕ → ℕ := fun k ↦ a (k + 1)
  have hb : ∀ k : ℕ, 1 ≤ b k := fun k ↦ ha (k + 1)
  have htail_pos : 0 < ofContFract (a 0 : ℤ) b := by
    have hmem := (ofContFract_mem_Ioo (a 0 : ℤ) hb).1
    have ha0 : (0 : ℝ) < (a 0 : ℝ) := Nat.cast_pos.mpr (ha 0)
    have hcast : ((a 0 : ℤ) : ℝ) = (a 0 : ℝ) := Int.cast_natCast (a 0)
    linarith
  have hstep : ∀ n : ℕ,
      (GenContFract.ofSeq a₀ a).convs (n + 1) =
        (a₀ : ℝ) + ((GenContFract.ofSeq (a 0 : ℤ) b).convs n)⁻¹ := by
    intro n
    have hq1 : (Real.contDen a (n + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (contDen_pos ha (n + 1))).ne'
    have hqb : (Real.contDen b n : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (contDen_pos hb n)).ne'
    rw [GenContFract.ofSeq_convs, GenContFract.ofSeq_convs, contNum_succ_eq_add_contDen,
      contNum_shift, inv_div]
    dsimp only [b]
    push_cast
    field_simp
  have ht_lhs : Tendsto (fun n : ℕ ↦ (GenContFract.ofSeq a₀ a).convs (n + 1)) atTop
      (𝓝 (ofContFract a₀ a)) :=
    (tendsto_ofContFract_convs a₀ ha).comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun n : ℕ ↦ (a₀ : ℝ) + ((GenContFract.ofSeq (a 0 : ℤ) b).convs n)⁻¹)
      atTop (𝓝 ((a₀ : ℝ) + (ofContFract (a 0 : ℤ) b)⁻¹)) :=
    tendsto_const_nhds.add ((tendsto_ofContFract_convs (a 0 : ℤ) hb).inv₀ htail_pos.ne')
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun n ↦ (hstep n).symm)

/-- **Floor evaluation**: when `∀ k, 1 ≤ a k`, `⌊Real.ofContFract a₀ a⌋ = a₀`. -/
@[simp]
theorem floor_ofContFract : ⌊ofContFract a₀ a⌋ = a₀ :=
  let ⟨hlo, hhi⟩ := ofContFract_mem_Ioo a₀ ha
  Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩

/-- **Fractional-part evaluation**: when `∀ k, 1 ≤ a k`,
`Int.fract (Real.ofContFract a₀ a) = (Real.ofContFract (a 0 : ℤ) (fun k ↦ a (k + 1)))⁻¹`. -/
theorem fract_ofContFract :
    Int.fract (ofContFract a₀ a) = (ofContFract (a 0 : ℤ) fun k ↦ a (k + 1))⁻¹ := by
  rw [Int.fract, floor_ofContFract a₀ ha, ofContFract_eq_add_inv a₀ ha]
  ring

end Realization

private lemma of_s_ofContFract_aux (k : ℕ) :
    ∀ (a₀ : ℤ) (a : ℕ → ℕ), (∀ j, 1 ≤ a j) →
      (GenContFract.of (ofContFract a₀ a)).s.get? k = some ⟨1, (a k : ℝ)⟩ := by
  induction k with
  | zero =>
    intro a₀ a ha
    have hne : Int.fract (ofContFract a₀ a) ≠ 0 := by
      have hpos : 0 < ofContFract (a 0 : ℤ) fun j ↦ a (j + 1) := by
        have hmem := (ofContFract_mem_Ioo (a 0 : ℤ) fun j ↦ ha (j + 1)).1
        have ha0 : (0 : ℝ) < ((a 0 : ℤ) : ℝ) := by exact_mod_cast ha 0
        linarith
      rw [fract_ofContFract a₀ ha]
      exact inv_ne_zero hpos.ne'
    have hhead : (GenContFract.of (ofContFract a₀ a)).s.head =
        some ⟨1, (⌊(Int.fract (ofContFract a₀ a))⁻¹⌋ : ℝ)⟩ :=
      GenContFract.of_s_head hne
    change (GenContFract.of (ofContFract a₀ a)).s.head = _
    rw [hhead, fract_ofContFract a₀ ha, inv_inv, floor_ofContFract _ fun j ↦ ha (j + 1),
      Int.cast_natCast]
  | succ k ih =>
    intro a₀ a ha
    rw [GenContFract.of_s_succ, fract_ofContFract a₀ ha, inv_inv]
    exact ih (a 0 : ℤ) (fun j ↦ a (j + 1)) (fun j ↦ ha (j + 1))

section Canonical

variable (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k)
include ha

/-! ### Canonical continued-fraction identification and irrationality exponent -/

/-- The `k`-th partial pair of `GenContFract.of (Real.ofContFract a₀ a)` equals
`some ⟨1, (a k : ℝ)⟩` when `∀ k, 1 ≤ a k`. -/
theorem of_s_ofContFract (k : ℕ) :
    (GenContFract.of (ofContFract a₀ a)).s.get? k = some ⟨1, (a k : ℝ)⟩ :=
  of_s_ofContFract_aux k a₀ a ha

/-- **Canonical continued-fraction identification**: when `∀ k, 1 ≤ a k`,
`GenContFract.of (Real.ofContFract a₀ a) = GenContFract.ofSeq a₀ a`. -/
theorem of_ofContFract :
    GenContFract.of (ofContFract a₀ a) = GenContFract.ofSeq a₀ a := by
  apply GenContFract.ext
  · simp [GenContFract.of_h_eq_floor, floor_ofContFract a₀ ha]
  · exact Stream'.Seq.ext fun k ↦ by rw [of_s_ofContFract a₀ ha k, GenContFract.ofSeq_s_get?]

/-- **Irrationality**: every infinite regular continued fraction `Real.ofContFract a₀ a` with
`∀ k, 1 ≤ a k` is irrational. -/
theorem irrational_ofContFract : Irrational (ofContFract a₀ a) := by
  rintro ⟨q, hq⟩
  have hterm : (GenContFract.of (ofContFract a₀ a)).Terminates :=
    (GenContFract.terminates_iff_rat _).mpr ⟨q, hq.symm⟩
  obtain ⟨k, hk⟩ := hterm
  rw [of_ofContFract a₀ ha] at hk
  exact GenContFract.not_terminatedAt_ofSeq a₀ a k hk

/-- **Partial denominator identification**: when `∀ k, 1 ≤ a k`,
`(GenContFract.of (Real.ofContFract a₀ a)).partDens.get? k = some ((a k : ℕ) : ℝ)`. -/
theorem partDens_of_ofContFract (k : ℕ) :
    (GenContFract.of (ofContFract a₀ a)).partDens.get? k = some ((a k : ℕ) : ℝ) := by
  rw [of_ofContFract a₀ ha, GenContFract.ofSeq_partDens_get?]

/-- **Partial quotient identification**: when `∀ k, 1 ≤ a k`,
`(Real.ofContFract a₀ a).partialQuotient k = a k`. -/
theorem partialQuotient_ofContFract (k : ℕ) :
    (ofContFract a₀ a).partialQuotient k = a k := by
  rw [partialQuotient_def, partDens_of_ofContFract a₀ ha k]
  exact Nat.floor_natCast (a k)

/-- **Convergent denominator identification**: when `∀ k, 1 ≤ a k`,
`((Real.ofContFract a₀ a).convergent k).den = Real.contDen a k`. -/
theorem den_convergent_ofContFract (k : ℕ) :
    ((ofContFract a₀ a).convergent k).den = contDen a k := by
  have h := Real.den_convergent (ofContFract a₀ a) k
  rw [of_ofContFract a₀ ha, GenContFract.ofSeq_dens] at h
  exact_mod_cast h

/-- **Convergent numerator identification**: when `∀ k, 1 ≤ a k`,
`((Real.ofContFract a₀ a).convergent k).num = Real.contNum a₀ a k`. -/
theorem num_convergent_ofContFract (k : ℕ) :
    ((ofContFract a₀ a).convergent k).num = contNum a₀ a k := by
  have h := Real.num_convergent (ofContFract a₀ a) k
  rw [of_ofContFract a₀ ha, GenContFract.ofSeq_nums] at h
  exact_mod_cast h

/-- **Rational convergent equality**: when `∀ k, 1 ≤ a k`,
`((Real.ofContFract a₀ a).convergent k : ℝ) = (GenContFract.ofSeq a₀ a).convs k`. -/
theorem convergent_ofContFract (k : ℕ) :
    ((ofContFract a₀ a).convergent k : ℝ) = (GenContFract.ofSeq a₀ a).convs k := by
  rw [← Real.convs_eq_convergent, of_ofContFract a₀ ha]

end Canonical

/-- **Irrationality exponent of a realized continued fraction**: when `∀ k, 1 ≤ a k`,
`TauCeti.irrationalityExponent (Real.ofContFract a₀ a)` equals
`2 + Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (Real.log (a k) / Real.log (Real.contDen a k)))
Filter.atTop`. -/
theorem irrationalityExponent_ofContFract (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k) :
    TauCeti.irrationalityExponent (ofContFract a₀ a) =
      2 + limsup (fun k : ℕ ↦ ENNReal.ofReal (Real.log (a k) / Real.log (contDen a k)))
        atTop := by
  have hirr : Irrational (ofContFract a₀ a) := irrational_ofContFract a₀ ha
  rw [hirr.irrationalityExponent_eq_two_add_limsup]
  congr 2
  funext k
  rw [partDens_of_ofContFract a₀ ha k, Option.getD_some,
    den_convergent_ofContFract a₀ ha k]

/-! ### Benchmarks, bounded partial quotients, and sharpness -/

/-- The continuant denominators of the all-ones sequence equal shifted Fibonacci numbers:
`Real.contDen (fun _ ↦ 1) n = Nat.fib (n + 1)`. -/
@[simp]
theorem contDen_one_eq_fib : ∀ n : ℕ, contDen (fun _ ↦ 1) n = Nat.fib (n + 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [contDen_add_two, one_mul, contDen_one_eq_fib (n + 1), contDen_one_eq_fib n]
    conv_rhs => rw [show n + 2 + 1 = (n + 1) + 2 from rfl, Nat.fib_add_two, add_comm]

/-- Benchmark evaluation: `Real.ofContFract 1 (fun _ ↦ 1) = Real.goldenRatio`. -/
theorem ofContFract_one_one : ofContFract 1 (fun _ ↦ 1) = goldenRatio := by
  have ha : ∀ k : ℕ, 1 ≤ (fun _ : ℕ ↦ 1) k := fun _ ↦ le_rfl
  set x := ofContFract 1 (fun _ ↦ 1)
  have hx1 : 1 < x := by simpa using (ofContFract_mem_Ioo 1 ha).1
  have hrec : x = 1 + x⁻¹ := by
    simpa [x] using ofContFract_eq_add_inv 1 ha
  have hmul : x * x = x + 1 := by
    have h0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    calc x * x = x * (1 + x⁻¹) := by conv_rhs => rw [← hrec]
      _ = x + x * x⁻¹ := by ring
      _ = x + 1 := by rw [mul_inv_cancel₀ h0]
  have hsq : (2 * x - 1) ^ 2 = 5 := by linarith [show (2 * x - 1) ^ 2 = 4 * (x * x - x) + 1 by ring]
  have hsqrt : 2 * x - 1 = √5 := by
    rw [← sqrt_sq (by linarith : 0 ≤ 2 * x - 1), hsq]
  rw [goldenRatio]
  linarith

/-- Benchmark evaluation: `Real.ofContFract 0 (fun _ ↦ 1) = Real.goldenRatio⁻¹`. -/
theorem ofContFract_zero_one : ofContFract 0 (fun _ ↦ 1) = goldenRatio⁻¹ := by
  have ha : ∀ k : ℕ, 1 ≤ (fun _ : ℕ ↦ 1) k := fun _ ↦ le_rfl
  simpa [ofContFract_one_one] using ofContFract_eq_add_inv 0 ha

/-- Benchmark evaluation: `Real.ofContFract 1 (fun _ ↦ 2) = √2`. -/
theorem ofContFract_one_two : ofContFract 1 (fun _ ↦ 2) = √2 := by
  have ha : ∀ k : ℕ, 1 ≤ (fun _ : ℕ ↦ 2) k := fun _ ↦ by norm_num
  have hx1 : 1 < ofContFract 1 (fun _ ↦ 2) := by
    simpa using (ofContFract_mem_Ioo 1 ha).1
  have h1 := ofContFract_eq_add_inv 1 ha
  have h2 := ofContFract_eq_add_inv 2 ha
  have h1' : ofContFract 1 (fun _ ↦ 2) = 1 + (ofContFract 2 (fun _ ↦ 2))⁻¹ := by
    simpa using h1
  have h2' : ofContFract 2 (fun _ ↦ 2) = 2 + (ofContFract 2 (fun _ ↦ 2))⁻¹ := by
    simpa using h2
  have h2_eq : ofContFract 2 (fun _ ↦ 2) = 1 + ofContFract 1 (fun _ ↦ 2) := by
    linarith
  have hrec : ofContFract 1 (fun _ ↦ 2) = 1 + (1 + ofContFract 1 (fun _ ↦ 2))⁻¹ := by
    calc ofContFract 1 (fun _ ↦ 2) = 1 + (ofContFract 2 (fun _ ↦ 2))⁻¹ := h1'
      _ = 1 + (1 + ofContFract 1 (fun _ ↦ 2))⁻¹ := by rw [h2_eq]
  have h0 : 1 + ofContFract 1 (fun _ ↦ 2) ≠ 0 := by linarith
  have hsq : (ofContFract 1 (fun _ ↦ 2)) ^ 2 = 2 := by
    have hm : (ofContFract 1 (fun _ ↦ 2) - 1) * (1 + ofContFract 1 (fun _ ↦ 2)) = 1 := by
      calc (ofContFract 1 (fun _ ↦ 2) - 1) * (1 + ofContFract 1 (fun _ ↦ 2))
          = (1 + ofContFract 1 (fun _ ↦ 2))⁻¹ * (1 + ofContFract 1 (fun _ ↦ 2)) := by
            rw [show ofContFract 1 (fun _ ↦ 2) - 1 = (1 + ofContFract 1 (fun _ ↦ 2))⁻¹ by
              linarith]
        _ = 1 := inv_mul_cancel₀ h0
    linarith
  rw [← sqrt_sq (by linarith : 0 ≤ ofContFract 1 (fun _ ↦ 2)), hsq]

/-- If `∀ k, 1 ≤ a k` and `a` is bounded above, then `Real.ofContFract a₀ a` has bounded partial
quotients. -/
theorem hasBoundedPartialQuotients_ofContFract (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ k : ℕ, 1 ≤ a k) (hbdd : ∃ M : ℕ, ∀ k : ℕ, a k ≤ M) :
    (ofContFract a₀ a).HasBoundedPartialQuotients := by
  obtain ⟨M, hM⟩ := hbdd
  refine (hasBoundedPartialQuotients_iff).mpr ⟨irrational_ofContFract a₀ ha, M, fun k ↦ ?_⟩
  rw [partialQuotient_ofContFract a₀ ha k]
  exact hM k

/-- Concrete sharpness witness for `Real.two_pow_div_two_le_contDen`: equality holds at `n = 2`
for the all-ones sequence `a = fun _ ↦ 1`. -/
theorem two_pow_div_two_le_contDen_sharp :
    2 ^ (2 / 2) = contDen (fun _ ↦ 1) 2 := by
  norm_num

/-- Any bounded positive sequence `1 ≤ a k ≤ M` realizes a real number with irrationality
exponent `2`. -/
theorem irrationalityExponent_ofContFract_of_bdd (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ k : ℕ, 1 ≤ a k) (hbdd : ∃ M : ℕ, ∀ k : ℕ, a k ≤ M) :
    TauCeti.irrationalityExponent (ofContFract a₀ a) = 2 := by
  have hbad : TauCeti.BadlyApproximable (ofContFract a₀ a) :=
    TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mpr
      (hasBoundedPartialQuotients_ofContFract a₀ ha hbdd)
  exact hbad.irrationalityExponent_eq

/-- Benchmark: `TauCeti.irrationalityExponent (Real.ofContFract 0 (fun _ ↦ 1)) = 2`. -/
theorem irrationalityExponent_ofContFract_zero_one :
    TauCeti.irrationalityExponent (ofContFract 0 (fun _ ↦ 1)) = 2 := by
  have ha : ∀ k : ℕ, 1 ≤ (fun _ : ℕ ↦ 1) k := fun _ ↦ le_rfl
  rw [irrationalityExponent_ofContFract 0 ha]
  simp [Real.log_one]

/-- Benchmark: `TauCeti.irrationalityExponent (Real.ofContFract 1 (fun _ ↦ 1)) = 2`. -/
theorem irrationalityExponent_ofContFract_one_one :
    TauCeti.irrationalityExponent (ofContFract 1 (fun _ ↦ 1)) = 2 :=
  irrationalityExponent_ofContFract_of_bdd 1 (fun _ ↦ le_rfl) ⟨1, fun _ ↦ le_rfl⟩

end Real

namespace GenContFract

/-- **Sharpness of `∀ k, 1 ≤ a k` for convergence**: for `a 0 = 1` and `a (k + 1) = 0`, all
continuant denominators equal `1` (strictly positive), yet `(GenContFract.ofSeq 0 a).convs`
oscillates between `0` and `1` and does not converge in `ℝ`. -/
theorem not_exists_tendsto_ofSeq_convs_zero_tail :
    let a : ℕ → ℕ := fun | 0 => 1 | _ + 1 => 0
    (∀ n : ℕ, Real.contDen a n = 1) ∧
      ¬∃ L : ℝ, Tendsto (ofSeq 0 a).convs atTop (𝓝 L) := by
  let a : ℕ → ℕ := fun | 0 => 1 | _ + 1 => 0
  have hden : ∀ n : ℕ, Real.contDen a n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp [a]
      · rw [Real.contDen_add_two]
        simpa [a] using ih k (by omega)
  have hnum_even : ∀ k : ℕ, Real.contNum 0 a (2 * k) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Real.contNum_add_two]
      simpa [a] using ih
  have hnum_odd : ∀ k : ℕ, Real.contNum 0 a (2 * k + 1) = 1 := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Real.contNum_add_two]
      simpa [a] using ih
  refine ⟨hden, fun ⟨L, hL⟩ ↦ ?_⟩
  have he : Tendsto (fun k : ℕ ↦ (ofSeq 0 a).convs (2 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have ho : Tendsto (fun k : ℕ ↦ (ofSeq 0 a).convs (2 * k + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := by
    simpa [ofSeq_convs, hden, hnum_even] using he
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
    simpa [ofSeq_convs, hden, hnum_odd] using ho
  have hL0 : L = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have hL1 : L = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith

end GenContFract
