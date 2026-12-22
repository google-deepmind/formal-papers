module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mertens' First Sum and the Prime-Power Logarithmic Defect

This module defines Mertens' first weighted prime sum `ArithmeticFunction.mertensFirstSum`
and proves the unconditional inequality `mertensFirstSum n ≤ Real.log n` for all `n ≥ 2` via
Legendre's factorial valuation formula and Chebyshev's upper bound `θ(x) ≤ (log 4) x`.
It also defines the prime-power logarithmic defect constant
`ArithmeticFunction.primePowerLogDefect = ∑' p : Nat.Primes, log p / (p * (p - 1))`, establishes
its summability, and proves the six-decimal enclosure
`755366 / 1000000 < primePowerLogDefect < 755367 / 1000000 < Real.log (21284 / 10000)` via an
exact partial-fraction and Dirichlet-series decomposition into `-ζ'(2)/ζ(2)`, `-ζ'(3)/ζ(3)`,
and a rapidly convergent residual prime series.

## Main declarations

- `ArithmeticFunction.mertensFirstSum`: the finite weighted prime sum `∑_{p ≤ n} log p / p`.
- `ArithmeticFunction.mertensFirstSum_le_log`: `mertensFirstSum n ≤ Real.log n` for all `2 ≤ n`.
- `ArithmeticFunction.primePowerLogDefect`: the convergent prime series
  `∑' p : Nat.Primes, Real.log p / (p * (p - 1))`.
- `ArithmeticFunction.summable_primePowerLogDefect`,
  `ArithmeticFunction.hasSum_primePowerLogDefect`,
  `ArithmeticFunction.primePowerLogDefect_eq_tsum_nat`,
  `ArithmeticFunction.primePowerLogDefect_pos`: summability, natural-index form, and positivity.
- `ArithmeticFunction.primePowerLogDefect_gt`,
  `ArithmeticFunction.primePowerLogDefect_lt`,
  `ArithmeticFunction.primePowerLogDefect_lt_log_21284`: six-decimal enclosure and logarithmic
  upper bound.

## References

* Cheuk Fung (Joshua) Lau, *On the number of prime factors of consecutive integers*,
  arXiv:2604.15042 (2026) (source licensed under CC BY 4.0).
-/

open scoped BigOperators Nat
open Filter Set Topology

namespace ArithmeticFunction

/-! ### 1. Certified Prime Logarithm Table -/

private def primeLogTable : List (ℕ × ℕ × ℕ) := [
  (2, 693147130, 693147229), (3, 1098612210, 1098612361), (5, 1609437786, 1609438033),
  (7, 1945909971, 1945910322), (11, 2397894992, 2397895543), (13, 2564949027, 2564949678),
  (17, 2833212905, 2833213757), (19, 2944438500, 2944439452), (23, 3135493632, 3135494785),
  (29, 3367295082, 3367296532), (31, 3433986408, 3433987961), (37, 3610916935, 3610918788),
  (41, 3713571018, 3713573073), (43, 3761199026, 3761201181), (47, 3850146395, 3850148750),
  (53, 3970290549, 3970293201), (59, 4077535925, 4077538878), (61, 4110872287, 4110875341),
  (67, 4204690877, 4204694223), (71, 4262678006, 4262681554), (73, 4290457536, 4290461194),
  (79, 4369445837, 4369449782), (83, 4418838473, 4418842631), (89, 4488634043, 4488638465),
  (97, 4574708467, 4574713325), (101, 4615117877, 4615122935), (103, 4634726345, 4634731505),
  (107, 4672826064, 4672831425), (109, 4691345114, 4691350573), (113, 4727384912, 4727390564),
  (127, 4844183855, 4844190199), (131, 4875193972, 4875200533), (137, 4919977339, 4919984203),
  (139, 4934470352, 4934477313), (149, 5003942454, 5003949919), (151, 5017275954, 5017283516)
]

private def primeLogEntryOk (e : ℕ × ℕ × ℕ) : Bool :=
  let (p, lo, hi) := e
  decide (1 < p) &&
    decide ((Complex.fpS : ℤ) ≤ (p : ℤ) * (Complex.expNegSplit lo - 25)) &&
    decide ((p : ℤ) * (Complex.expNegSplit hi + 25) ≤ (Complex.fpS : ℤ))

private lemma primeLogTable_ok : primeLogTable.all primeLogEntryOk = true := by decide

private lemma exp_neg_split_bounds (n : ℕ) :
    ((Complex.expNegSplit n - 25 : ℤ) : ℝ) / (Complex.fpS : ℝ) ≤
        Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) ∧
      Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) ≤
        ((Complex.expNegSplit n + 25 : ℤ) : ℝ) / (Complex.fpS : ℝ) := by
  have h := abs_le.mp (Complex.abs_fpVal_expNegSplit_sub_le n)
  rw [Complex.fpVal_def] at h
  constructor <;> (push_cast; (try rw [sub_div]); (try rw [add_div]); linarith)

private lemma log_le_of_expNegSplit_cert {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hcert : y * (((Complex.expNegSplit n + 25 : ℤ) : ℝ) / (Complex.fpS : ℝ)) ≤ 1) :
    Real.log y ≤ (n : ℝ) / (Complex.fpS : ℝ) := by
  rw [Real.log_le_iff_le_exp hy]
  have hmul := (mul_le_mul_of_nonneg_left (exp_neg_split_bounds n).2 hy.le).trans hcert
  have hpos := Real.exp_pos ((n : ℝ) / (Complex.fpS : ℝ))
  have hid : y * Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) *
      Real.exp ((n : ℝ) / (Complex.fpS : ℝ)) = y := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  nlinarith

private lemma le_log_of_expNegSplit_cert {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hcert : 1 ≤ y * (((Complex.expNegSplit n - 25 : ℤ) : ℝ) / (Complex.fpS : ℝ))) :
    (n : ℝ) / (Complex.fpS : ℝ) ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le hy]
  have hmul := hcert.trans (mul_le_mul_of_nonneg_left (exp_neg_split_bounds n).1 hy.le)
  have hpos := Real.exp_pos ((n : ℝ) / (Complex.fpS : ℝ))
  have hid : y * Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) *
      Real.exp ((n : ℝ) / (Complex.fpS : ℝ)) = y := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  nlinarith

private lemma log_bounds_of_entryOk {p lo hi : ℕ} (h : primeLogEntryOk (p, lo, hi) = true) :
    0 < p ∧ (lo : ℝ) / (Complex.fpS : ℝ) ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (hi : ℝ) / (Complex.fpS : ℝ) := by
  simp only [primeLogEntryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hS_pos : (0 : ℝ) < (Complex.fpS : ℝ) := by norm_num [Complex.fpS_def]
  refine ⟨by omega, le_log_of_expNegSplit_cert hp_pos ?_, log_le_of_expNegSplit_cert hp_pos ?_⟩
  · rw [mul_div_assoc', one_le_div hS_pos]; exact_mod_cast h.1.2
  · rw [mul_div_assoc', div_le_one hS_pos]; exact_mod_cast h.2

private def stripPrime (p lo hi : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, n => (n, 0, 0)
  | fuel + 1, n => Complex.strictNat n fun n' ↦
      if n' % p = 0 then
        match stripPrime p lo hi fuel (n' / p) with | (m, a, b) => (m, a + lo, b + hi)
      else (n', 0, 0)

private lemma stripPrime_spec {p lo hi : ℕ} (hp : 0 < p)
    (hlo : (lo : ℝ) / (Complex.fpS : ℝ) ≤ Real.log (p : ℝ))
    (hhi : Real.log (p : ℝ) ≤ (hi : ℝ) / (Complex.fpS : ℝ)) :
    ∀ fuel n, 0 < n → let r := stripPrime p lo hi fuel n
      0 < r.1 ∧
        (r.2.1 : ℝ) / (Complex.fpS : ℝ) + Real.log (r.1 : ℝ) ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (r.2.2 : ℝ) / (Complex.fpS : ℝ) + Real.log (r.1 : ℝ)
  | 0, n, hn => by
    simp only [stripPrime, Nat.cast_zero, zero_div, zero_add]; exact ⟨hn, le_rfl, le_rfl⟩
  | fuel + 1, n, hn => by
    have hst : stripPrime p lo hi (fuel + 1) n = if n % p = 0 then
        match stripPrime p lo hi fuel (n / p) with | (m, a, b) => (m, a + lo, b + hi)
        else (n, 0, 0) := by cases n <;> rfl
    dsimp only; rw [hst]; split_ifs with hmod
    · have hdiv_pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) hp
      have hmul : n = (n / p) * p := by
        have h := Nat.div_add_mod n p; rw [hmod, add_zero, mul_comm] at h; exact h.symm
      have hlog : Real.log (n : ℝ) = Real.log ((n / p : ℕ) : ℝ) + Real.log (p : ℝ) := by
        conv_lhs => rw [hmul]
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rcases stripPrime_spec hp hlo hhi fuel (n / p) hdiv_pos with ⟨hpos, h1, h2⟩
      refine ⟨hpos, ?_, ?_⟩ <;> (push_cast; rw [add_div]; linarith)
    · simp only [Nat.cast_zero, zero_div, zero_add]; exact ⟨hn, le_rfl, le_rfl⟩

private def factorLog : List (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ
  | [], n => (n, 0, 0)
  | (p, lo, hi) :: rest, n => Complex.strictNat n fun n' ↦
      if n' < p then (n', 0, 0)
      else match stripPrime p lo hi 8 n' with
        | (m1, a1, b1) => match factorLog rest m1 with | (m2, a2, b2) => (m2, a1 + a2, b1 + b2)

private lemma factorLog_spec :
    ∀ tbl : List (ℕ × ℕ × ℕ), tbl.all primeLogEntryOk = true →
      ∀ n, 0 < n → let r := factorLog tbl n
        0 < r.1 ∧
          (r.2.1 : ℝ) / (Complex.fpS : ℝ) + Real.log (r.1 : ℝ) ≤ Real.log (n : ℝ) ∧
          Real.log (n : ℝ) ≤ (r.2.2 : ℝ) / (Complex.fpS : ℝ) + Real.log (r.1 : ℝ)
  | [], _, n, hn => by
    simp only [factorLog, Nat.cast_zero, zero_div, zero_add]; exact ⟨hn, le_rfl, le_rfl⟩
  | (p, lo, hi) :: rest, hok, n, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases log_bounds_of_entryOk hok.1 with ⟨hp, hlo, hhi⟩
    have hfl : factorLog ((p, lo, hi) :: rest) n = if n < p then (n, 0, 0)
        else match stripPrime p lo hi 8 n with
          | (m1, a1, b1) => match factorLog rest m1 with
            | (m2, a2, b2) => (m2, a1 + a2, b1 + b2) := by cases n <;> rfl
    dsimp only; rw [hfl]; split_ifs with hnp
    · simp only [Nat.cast_zero, zero_div, zero_add]; exact ⟨hn, le_rfl, le_rfl⟩
    · have h1 := stripPrime_spec hp hlo hhi 8 n hn
      have h2 := factorLog_spec rest hok.2 (stripPrime p lo hi 8 n).1 h1.1
      dsimp only at h1 h2 ⊢
      refine ⟨h2.1, ?_, ?_⟩ <;>
        (push_cast; rw [add_div]; linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2])

private def allRange (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (b ≤ a)
  | d + 1, a, b => if b ≤ a then true else if a + 1 = b then P a
      else allRange P d a ((a + b) / 2) && allRange P d ((a + b) / 2) b

private lemma allRange_spec {P : ℕ → Bool} :
    ∀ d a b, allRange P d a b = true → ∀ n, a ≤ n → n < b → P n = true
  | 0, _, _, h, _, _, _ => by simp only [allRange, decide_eq_true_eq] at h; omega
  | d + 1, a, b, h, n, h1, h2 => by
    simp only [allRange] at h; split_ifs at h with hba h1b
    · omega
    · exact (by omega : n = a) ▸ h
    · simp only [Bool.and_eq_true] at h
      exact if hlt : n < (a + b) / 2 then allRange_spec d a ((a + b) / 2) h.1 n h1 hlt
        else allRange_spec d ((a + b) / 2) b h.2 n (by omega) h2

private lemma checkFactorRange_ok :
    allRange (fun n ↦ (factorLog primeLogTable n).1 == 1) 9 1 152 = true := by decide

private lemma log_bounds_of_factorLog {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 151) :
    ((factorLog primeLogTable n).2.1 : ℝ) / (Complex.fpS : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((factorLog primeLogTable n).2.2 : ℝ) / (Complex.fpS : ℝ) := by
  have heq1 := beq_iff_eq.mp (allRange_spec 9 1 152 checkFactorRange_ok n h1 (by omega))
  have hspec := factorLog_spec primeLogTable primeLogTable_ok n (by omega)
  dsimp only at hspec; rw [heq1, Nat.cast_one, Real.log_one, add_zero, add_zero] at hspec
  exact hspec.2

private lemma log_ge_of_factorLog_ge {n c : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 151)
    (hc : c ≤ (factorLog primeLogTable n).2.1) :
    (c : ℝ) / 1000000000 ≤ Real.log (n : ℝ) := by
  have hS : (Complex.fpS : ℝ) = 1000000000 := by norm_num [Complex.fpS_def]
  exact le_trans (by rw [hS]; exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
    (log_bounds_of_factorLog h1 h2).1

private lemma log_le_of_factorLog_le {n c : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 151)
    (hc : (factorLog primeLogTable n).2.2 ≤ c) :
    Real.log (n : ℝ) ≤ (c : ℝ) / 1000000000 := by
  have hS : (Complex.fpS : ℝ) = 1000000000 := by norm_num [Complex.fpS_def]
  exact (log_bounds_of_factorLog h1 h2).2.trans
    (by rw [hS]; exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a + 1 = b then f a else 0
  | d + 1, a, b => if b ≤ a then 0 else if a + 1 = b then f a
      else sumRange f d a ((a + b) / 2) + sumRange f d ((a + b) / 2) b

private lemma sumRange_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ d a b, b - a ≤ 2 ^ d → sumRange f d a b = ∑ n ∈ Finset.Ico a b, f n
  | 0, a, b, h => by
    simp only [sumRange]; have : b - a ≤ 1 := by simpa using h
    split_ifs with hab
    · rw [← hab, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
  | d + 1, a, b, h => by
    simp only [sumRange]; split_ifs with hba hab
    · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    · rw [← hab, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [sumRange_eq_sum_Ico f d a ((a + b) / 2) (by omega),
        sumRange_eq_sum_Ico f d ((a + b) / 2) b (by omega),
        Finset.sum_Ico_consecutive f (by omega) (by omega)]

private lemma nat_div_bounds {x : ℝ} {lo hi d : ℕ} (hd : 0 < d)
    (hlo : (lo : ℝ) / (Complex.fpS : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (Complex.fpS : ℝ)) :
    (((lo * 10) / d : ℕ) : ℝ) / (10 * (Complex.fpS : ℝ)) ≤ x / (d : ℝ) ∧
      x / (d : ℝ) ≤ (((hi * 10) / d + 1 : ℕ) : ℝ) / (10 * (Complex.fpS : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS_pos : (0 : ℝ) < (Complex.fpS : ℝ) := by norm_num [Complex.fpS_def]
  have hS10 : (0 : ℝ) < 10 * (Complex.fpS : ℝ) := by positivity
  constructor
  · have hq : (((lo * 10) / d : ℕ) : ℝ) * (d : ℝ) ≤ (lo : ℝ) * 10 := by
      exact_mod_cast Nat.div_mul_le_self (lo * 10) d
    rw [div_le_div_iff₀ hS10 hd_pos]; rw [div_le_iff₀ hS_pos] at hlo; nlinarith
  · have hlt : hi * 10 < ((hi * 10) / d + 1) * d := by
      linarith [Nat.div_add_mod (hi * 10) d, Nat.mod_lt (hi * 10) hd, mul_comm d ((hi * 10) / d)]
    have hq : (hi : ℝ) * 10 ≤ (((hi * 10) / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast hlt.le
    rw [div_le_div_iff₀ hd_pos hS10]; rw [le_div_iff₀ hS_pos] at hhi; nlinarith

/-! ### 2. First Mertens Sum -/

@[expose] public section

/-- Mertens' first weighted prime sum `∑_{p ≤ n} log p / p` over primes `p` in `[1, n]`. -/
noncomputable def mertensFirstSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Definitional unfolding of `mertensFirstSum`. -/
theorem mertensFirstSum_def (n : ℕ) :
    mertensFirstSum n =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := rfl

@[simp]
theorem mertensFirstSum_zero : mertensFirstSum 0 = 0 := by simp [mertensFirstSum_def]

@[simp]
theorem mertensFirstSum_one : mertensFirstSum 1 = 0 := by
  rw [mertensFirstSum_def, show (Finset.Icc 1 1).filter Nat.Prime = ∅ from by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    intro h hp; have := hp.two_le; omega, Finset.sum_empty]

/-- Explicit value of `mertensFirstSum 2`. -/
theorem mertensFirstSum_two : mertensFirstSum 2 = Real.log 2 / 2 := by
  rw [mertensFirstSum_def, show (Finset.Icc 1 2).filter Nat.Prime = {2} from by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ by have := hp.two_le; omega,
      fun h ↦ by subst h; exact ⟨⟨by omega, le_rfl⟩, Nat.prime_two⟩⟩,
    Finset.sum_singleton]; norm_num

/-- `mertensFirstSum n` is nonnegative for every `n : ℕ`. -/
theorem mertensFirstSum_nonneg (n : ℕ) : 0 ≤ mertensFirstSum n :=
  Finset.sum_nonneg fun _ hp ↦ div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (by positivity)

/-- `mertensFirstSum` is monotone in `n`. -/
theorem mertensFirstSum_mono : Monotone mertensFirstSum := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hmn⟩, hp.2⟩)
    (fun _ hp _ ↦ div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (by positivity))

/-- Step recurrence for `mertensFirstSum` when `n + 1` is prime. -/
theorem mertensFirstSum_succ_of_prime {n : ℕ} (hp : (n + 1).Prime) :
    mertensFirstSum (n + 1) = mertensFirstSum n + Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by
  rw [mertensFirstSum_def, mertensFirstSum_def,
    show (Finset.Icc 1 (n + 1)).filter Nat.Prime =
        insert (n + 1) ((Finset.Icc 1 n).filter Nat.Prime) from by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨⟨h1, h2⟩, hpr⟩ ↦
          if h : p = n + 1 then Or.inl h else Or.inr ⟨⟨h1, by omega⟩, hpr⟩,
        fun h ↦ h.elim (fun heq ↦ by subst heq; exact ⟨⟨by omega, le_rfl⟩, hp⟩)
          (fun ⟨⟨h1, h2⟩, hpr⟩ ↦ ⟨⟨h1, by omega⟩, hpr⟩)⟩,
    Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc, not_and]; intro h _; omega),
    add_comm]
  push_cast; rfl

/-- Step recurrence for `mertensFirstSum` when `n + 1` is not prime. -/
theorem mertensFirstSum_succ_of_not_prime {n : ℕ} (hp : ¬ (n + 1).Prime) :
    mertensFirstSum (n + 1) = mertensFirstSum n := by
  rw [mertensFirstSum_def, mertensFirstSum_def]; congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, hpr⟩ ↦
      ⟨⟨h1, by by_contra hgt; exact hp ((by omega : p = n + 1) ▸ hpr)⟩, hpr⟩,
    fun ⟨⟨h1, h2⟩, hpr⟩ ↦ ⟨⟨h1, by omega⟩, hpr⟩⟩

end

private lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hih := ih (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hfac : Real.log ((k + 1)! : ℝ) = Real.log (k ! : ℝ) + Real.log ((k : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
          Real.log_mul (by positivity) (by positivity), add_comm]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        linarith [show (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) by
          field_simp [hk1_pos.ne']; ring]
      have hstep := mul_le_mul_of_nonneg_left h2 hk1_pos.le
      rw [mul_one_div_cancel hk1_pos.ne'] at hstep
      rw [hfac]; push_cast; linarith

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n ! : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n !).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hpf : (n !).primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p; rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero n), Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨fun ⟨hp, hdvd⟩ ↦ ⟨⟨hp.one_le, (Nat.Prime.dvd_factorial hp).mp hdvd⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
  have hprod : (n ! : ℝ) =
      ∏ p ∈ (n !).primeFactors, ((p : ℝ) ^ ((n !).factorization p)) := by
    have h' : (∏ p ∈ (n !).primeFactors, p ^ ((n !).factorization p) : ℕ) = n ! := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    conv_lhs => rw [← h']
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hprod, Real.log_prod fun p hp ↦ pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero), hpf]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.log_pow _ _

private lemma div_sub_one_le_nat_div (n k : ℕ) (hk : 0 < k) :
    (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmod : n < (n / k) * k + k := by
    linarith [Nat.div_add_mod n k, Nat.mod_lt n hk, mul_comm k (n / k)]
  have hR : (n : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hmod.le
  rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith

private lemma factorization_factorial_ge_sum {n p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 5) : ∑ i ∈ S, n / p ^ i ≤ (n !).factorization p := by
  rw [Nat.factorization_def (n !) hp,
    @multiplicity_factorial p n (n + 6) ⟨hp⟩ (by have := Nat.log_le_self p n; omega)]
  exact Finset.sum_le_sum_of_subset fun i hi ↦ by have := hS i hi; rw [Finset.mem_Ico]; omega

private lemma log_factorial_lower_of_ge_80 {n : ℕ} (hn : 80 ≤ n) :
    ((n : ℝ) * mertensFirstSum n - Chebyshev.theta (n : ℝ)) +
      (((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ) * Real.log 2 +
       ((n / 9 + n / 27 : ℕ) : ℝ) * Real.log 3 + ((n / 25 : ℕ) : ℝ) * Real.log 5 +
       ((n / 49 : ℕ) : ℝ) * Real.log 7) ≤ Real.log (n ! : ℝ) := by
  set P := (Finset.Icc 1 n).filter Nat.Prime
  have hfac_ge : ∀ p ∈ P, ((n / p : ℕ) : ℝ) +
      (if p = 2 then ((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ)
       else if p = 3 then ((n / 9 + n / 27 : ℕ) : ℝ)
       else if p = 5 then ((n / 25 : ℕ) : ℝ)
       else if p = 7 then ((n / 49 : ℕ) : ℝ) else 0) ≤ ((n !).factorization p : ℝ) := by
    intro p hp; have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    split_ifs with h2 h3 h5 h7
    · subst h2; have h := factorization_factorial_ge_sum (n := n) Nat.prime_two
        (S := {1, 2, 3, 4, 5}) (by decide)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
      norm_num at h
      have hle : n / 2 + (n / 4 + n / 8 + n / 16 + n / 32) ≤ (n !).factorization 2 := by omega
      exact_mod_cast hle
    · subst h3; have h := factorization_factorial_ge_sum (n := n) Nat.prime_three
        (S := {1, 2, 3}) (by decide)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
      norm_num at h
      exact_mod_cast (by omega : n / 3 + (n / 9 + n / 27) ≤ (n !).factorization 3)
    · subst h5; have h := factorization_factorial_ge_sum (n := n) (by decide : Nat.Prime 5)
        (S := {1, 2}) (by decide)
      rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h; norm_num at h; exact_mod_cast h
    · subst h7; have h := factorization_factorial_ge_sum (n := n) (by decide : Nat.Prime 7)
        (S := {1, 2}) (by decide)
      rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h; norm_num at h; exact_mod_cast h
    · rw [add_zero]; have h := factorization_factorial_ge_sum (n := n) hpr (S := {1}) (by decide)
      simp only [Finset.sum_singleton, pow_one] at h; exact_mod_cast h
  have hsum_lower : (∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ) * Real.log 2 +
       ((n / 9 + n / 27 : ℕ) : ℝ) * Real.log 3 + ((n / 25 : ℕ) : ℝ) * Real.log 5 +
       ((n / 49 : ℕ) : ℝ) * Real.log 7) ≤ Real.log (n ! : ℝ) := by
    rw [log_factorial_eq_sum_factorization]
    have hsub : ({2, 3, 5, 7} : Finset ℕ) ⊆ P := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
    have hsplit : ∑ p ∈ P, (if p = 2 then ((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ)
        else if p = 3 then ((n / 9 + n / 27 : ℕ) : ℝ) else if p = 5 then ((n / 25 : ℕ) : ℝ)
        else if p = 7 then ((n / 49 : ℕ) : ℝ) else 0) * Real.log (p : ℝ) =
        ((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ) * Real.log 2 +
        ((n / 9 + n / 27 : ℕ) : ℝ) * Real.log 3 + ((n / 25 : ℕ) : ℝ) * Real.log 5 +
        ((n / 49 : ℕ) : ℝ) * Real.log 7 := by
      rw [← Finset.sum_subset hsub]
      · simp [Finset.sum_insert, Finset.sum_singleton]; ring
      · intro p _ hpnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
        simp [hpnot.1, hpnot.2.1, hpnot.2.2.1, hpnot.2.2.2]
    rw [← hsplit, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp ↦ by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hfac_ge p hp)
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have hmain_lower : (n : ℝ) * mertensFirstSum n - Chebyshev.theta (n : ℝ) ≤
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hth : Chebyshev.theta (n : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩,
        fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
    rw [mertensFirstSum_def, Finset.mul_sum, hth, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (div_sub_one_le_nat_div n p hpr.pos)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  linarith

private lemma mertensFirstSum_le_log_of_ge_80 {n : ℕ} (hn : 80 ≤ n) :
    mertensFirstSum n ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hextra2 :
      (15 / 32 : ℝ) * (n : ℝ) - 4 ≤ ((n / 4 + n / 8 + n / 16 + n / 32 : ℕ) : ℝ) := by
    push_cast
    linarith [div_sub_one_le_nat_div n 4 (by omega), div_sub_one_le_nat_div n 8 (by omega),
      div_sub_one_le_nat_div n 16 (by omega), div_sub_one_le_nat_div n 32 (by omega)]
  have hextra3 : (4 / 27 : ℝ) * (n : ℝ) - 2 ≤ ((n / 9 + n / 27 : ℕ) : ℝ) := by
    push_cast
    linarith [div_sub_one_le_nat_div n 9 (by omega), div_sub_one_le_nat_div n 27 (by omega)]
  have hextra5 : (1 / 25 : ℝ) * (n : ℝ) - 1 ≤ ((n / 25 : ℕ) : ℝ) := by
    linarith [div_sub_one_le_nat_div n 25 (by omega)]
  have hextra7 : (1 / 49 : ℝ) * (n : ℝ) - 1 ≤ ((n / 49 : ℕ) : ℝ) := by
    linarith [div_sub_one_le_nat_div n 49 (by omega)]
  have hl2a := log_ge_of_factorLog_ge (n := 2) (c := 693000000) (by omega) (by omega) (by decide)
  have hl2b := log_le_of_factorLog_le (n := 2) (c := 694000000) (by omega) (by omega) (by decide)
  have hl3a := log_ge_of_factorLog_ge (n := 3) (c := 1098000000) (by omega) (by omega) (by decide)
  have hl3b := log_le_of_factorLog_le (n := 3) (c := 1099000000) (by omega) (by omega) (by decide)
  have hl5a := log_ge_of_factorLog_ge (n := 5) (c := 1609000000) (by omega) (by omega) (by decide)
  have hl5b := log_le_of_factorLog_le (n := 5) (c := 1610000000) (by omega) (by omega) (by decide)
  have hl7a := log_ge_of_factorLog_ge (n := 7) (c := 1945000000) (by omega) (by omega) (by decide)
  have hl7b := log_le_of_factorLog_le (n := 7) (c := 1946000000) (by omega) (by omega) (by decide)
  have hl80 := log_le_of_factorLog_le (n := 80) (c := 4390000000) (by omega) (by omega) (by decide)
  norm_num at hl2a hl2b hl3a hl3b hl5a hl5b hl7a hl7b hl80
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log 80 + ((n : ℝ) - 80) / 80 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 80))
    rw [Real.log_div hn_pos.ne' (by norm_num : (80 : ℝ) ≠ 0)] at h1; linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hmul : (n : ℝ) * mertensFirstSum n ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hn80 : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [log_factorial_lower_of_ge_80 hn, log_factorial_le (by omega : 1 ≤ n),
      Chebyshev.theta_le_log4_mul_x hn_pos.le, hlog4, hlogn_le,
      mul_le_mul_of_nonneg_right hextra2 (by linarith : 0 ≤ Real.log 2),
      mul_le_mul_of_nonneg_right hextra3 (by linarith : 0 ≤ Real.log 3),
      mul_le_mul_of_nonneg_right hextra5 (by linarith : 0 ≤ Real.log 5),
      mul_le_mul_of_nonneg_right hextra7 (by linarith : 0 ≤ Real.log 7)]
  exact le_of_mul_le_mul_left hmul hn_pos

private def lastPrime (prev : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => prev
  | (p, _, _) :: rest => lastPrime p rest

private def mertensSmallCheck : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (p, lo, hi) :: rest, prev, acc =>
    let acc' := acc + (hi * 10) / p + 1
    decide (prev < p) && decide (acc' ≤ lo * 10) &&
      (List.range' (prev + 1) (p - prev - 1)).all (fun k ↦ !decide k.Prime) &&
      mertensSmallCheck rest p acc'

private lemma mertensSmallCheck_ok :
    mertensSmallCheck (primeLogTable.take 22) 1 0 = true := by decide

private lemma mertensFirstSum_eq_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ k, a < k → k ≤ b → ¬ k.Prime) : mertensFirstSum b = mertensFirstSum a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ k ih =>
    by_cases hle : a ≤ k
    · rw [mertensFirstSum_succ_of_not_prime (hno (k + 1) (by omega) le_rfl),
        ih hle (fun m hm1 hm2 ↦ hno m hm1 (by omega))]
    · rw [show a = k + 1 by omega]

private lemma mertensSmallCheck_spec :
    ∀ (tbl : List (ℕ × ℕ × ℕ)) (prev acc : ℕ),
      tbl.all primeLogEntryOk = true →
      tbl.all (fun e ↦ decide e.1.Prime) = true → 1 ≤ prev →
      (∀ n, 2 ≤ n → n ≤ prev → mertensFirstSum n ≤ Real.log (n : ℝ)) →
      mertensFirstSum prev ≤ (acc : ℝ) / (10 * (Complex.fpS : ℝ)) →
      mertensSmallCheck tbl prev acc = true →
      ∀ n, 2 ≤ n → n ≤ lastPrime prev tbl → mertensFirstSum n ≤ Real.log (n : ℝ)
  | [], prev, _, _, _, _, hprev, _, _, n, h2, hle => hprev n h2 hle
  | (p, lo, hi) :: rest, prev, acc, hok, hpr, h1, hprev, hacc, hchk, n, h2, hle => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok hpr
    simp only [mertensSmallCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hlt, hbound⟩, hgap⟩, hrest⟩
    rcases log_bounds_of_entryOk hok.1 with ⟨hp_pos, hlo, hhi⟩
    have hno : ∀ k, prev < k → k ≤ p - 1 → ¬ k.Prime := fun k hk1 hk2 ↦ by
      simpa using List.all_eq_true.mp hgap k
        (List.mem_range'.mpr ⟨k - (prev + 1), by omega, by omega⟩)
    have hmp : mertensFirstSum p ≤
        ((acc + ((hi * 10) / p + 1) : ℕ) : ℝ) / (10 * (Complex.fpS : ℝ)) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      have hstep :
          mertensFirstSum p = mertensFirstSum (p - 1) + Real.log (p : ℝ) / (p : ℝ) := by
        conv_lhs => rw [hp_eq]
        rw [mertensFirstSum_succ_of_prime (hp_eq ▸ hpr.1),
          show ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) by exact_mod_cast hp_eq.symm]
      rw [hstep, mertensFirstSum_eq_of_no_primes (by omega : prev ≤ p - 1) hno, Nat.cast_add,
        add_div]
      linarith [(nat_div_bounds hp_pos hlo hhi).2]
    have hlog_p : mertensFirstSum p ≤ Real.log (p : ℝ) := by
      have hS_pos : (0 : ℝ) < (Complex.fpS : ℝ) := by norm_num [Complex.fpS_def]
      have hR : ((acc + ((hi * 10) / p + 1) : ℕ) : ℝ) ≤ (lo : ℝ) * 10 := by
        exact_mod_cast (by omega)
      refine (hmp.trans ?_).trans hlo
      rw [div_le_div_iff₀ (by positivity) hS_pos]; nlinarith
    have hprev' : ∀ m, 2 ≤ m → m ≤ p → mertensFirstSum m ≤ Real.log (m : ℝ) := by
      intro m hm2 hmp'
      by_cases hmp_eq : m = p
      · exact hmp_eq ▸ hlog_p
      · by_cases hmle : m ≤ prev
        · exact hprev m hm2 hmle
        · have hprev2 : 2 ≤ prev := by
            by_contra hlt2; have : prev = 1 := by omega
            subst this; exact hno 2 (by omega) (by omega) Nat.prime_two
          rw [mertensFirstSum_eq_of_no_primes (by omega : prev ≤ m)
            (fun k hk1 hk2 ↦ hno k hk1 (by omega))]
          exact (hprev prev hprev2 le_rfl).trans (Real.log_le_log
            (by exact_mod_cast (by omega : 0 < prev)) (by exact_mod_cast (by omega : prev ≤ m)))
    exact mertensSmallCheck_spec rest p (acc + (hi * 10) / p + 1) hok.2 hpr.2 (by omega) hprev'
      (by simpa [add_assoc] using hmp) hrest n h2 hle

@[expose] public section

/-- **Mertens' first upper bound**: `∑_{p ≤ n} log p / p ≤ log n` for every `n ≥ 2`. -/
theorem mertensFirstSum_le_log {n : ℕ} (hn : 2 ≤ n) :
    mertensFirstSum n ≤ Real.log (n : ℝ) := by
  by_cases h80 : 80 ≤ n
  · exact mertensFirstSum_le_log_of_ge_80 h80
  · have hok : (primeLogTable.take 22).all primeLogEntryOk = true := by decide
    have hpr : (primeLogTable.take 22).all (fun e ↦ decide e.1.Prime) = true := by decide
    have hlast : lastPrime 1 (primeLogTable.take 22) = 79 := by decide
    exact mertensSmallCheck_spec (primeLogTable.take 22) 1 0 hok hpr le_rfl
      (fun _ h1 h2 ↦ by omega) (by simp) mertensSmallCheck_ok n hn (by omega)

end

/-! ### 3. Prime-Power Logarithmic Defect and Dirichlet Decomposition -/

@[expose] public section

/-- The prime-power logarithmic defect constant `∑' p : Nat.Primes, log p / (p * (p - 1))`. -/
noncomputable def primePowerLogDefect : ℝ :=
  ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))

/-- Definitional unfolding of `primePowerLogDefect`. -/
theorem primePowerLogDefect_def :
    primePowerLogDefect =
      ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) := rfl

end

private lemma summable_log_div_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
  · by_cases hn : n = 0
    · simp [hn]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  · by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
        rw [Real.log_sqrt hn_pos.le] at hsq; linarith
      have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
      refine (div_le_div_of_nonneg_left (Real.log_nonneg hn1) (by positivity)
        (pow_le_pow_right₀ hn1 hs)).trans ?_
      rw [← hrpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hn_pos, Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)]

@[expose] public section

/-- Summability of the defining series of `primePowerLogDefect`. -/
theorem summable_primePowerLogDefect :
    Summable (fun p : Nat.Primes ↦
      Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) := by
  have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    (((summable_log_div_pow (s := 2) le_rfl).mul_left 2).comp_injective hinj)
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    have hlog_nn : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by linarith)
    change Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤
      2 * (Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ (2 : ℕ))
    rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by positivity)]
    have hsq :
        ((p : ℕ) : ℝ) ^ (2 : ℕ) ≤ 2 * (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) := by
      nlinarith
    nlinarith

/-- `HasSum` witness for `primePowerLogDefect`. -/
theorem hasSum_primePowerLogDefect :
    HasSum (fun p : Nat.Primes ↦
      Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))
      primePowerLogDefect := summable_primePowerLogDefect.hasSum

/-- Equivalent natural-number indexed series form of `primePowerLogDefect`. -/
theorem primePowerLogDefect_eq_tsum_nat :
    primePowerLogDefect =
      ∑' p : ℕ, if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  rw [primePowerLogDefect_def]
  let g : ℕ → ℝ :=
    fun p ↦ if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hsupp :
      Function.support g ⊆ Set.range (Subtype.val : Nat.Primes → ℕ) := fun n hn ↦ by
    simp only [Function.mem_support, g, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    exact ⟨⟨n, hn.1⟩, rfl⟩
  rw [← Subtype.val_injective.tsum_eq hsupp]; exact tsum_congr fun p ↦ by simp [g, p.property]

/-- Positivity of `primePowerLogDefect`. -/
theorem primePowerLogDefect_pos : 0 < primePowerLogDefect := by
  rw [primePowerLogDefect_def]
  refine summable_primePowerLogDefect.tsum_pos (fun p ↦ ?_) ⟨2, Nat.prime_two⟩
    (by norm_num; exact Real.log_pos (by norm_num))
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
  exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)

end

private lemma summable_vonMangoldt_div_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun d : ℕ ↦ ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    (fun _ ↦ div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity))
    (summable_log_div_pow hs)

private lemma tsum_prime_log_div_pow_sub_one {s : ℕ} (hs : 2 ≤ s) :
    ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ s - 1) =
      ∑' d : ℕ, ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s := by
  have hΛ := summable_vonMangoldt_div_pow hs
  let powMap : Nat.Primes × ℕ → ℕ := fun x ↦ (x.1 : ℕ) ^ (x.2 + 1)
  have hinj : Function.Injective powMap := by
    rintro ⟨p1, k1⟩ ⟨p2, k2⟩ h; dsimp only [powMap] at h
    have hdvd : (p1 : ℕ) ∣ (p2 : ℕ) ^ (k2 + 1) := by
      rw [← h]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
    have hp_eq : p1 = p2 :=
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq p1.property p2.property).mp
        (p1.property.dvd_of_dvd_pow hdvd))
    subst hp_eq; exact Prod.ext rfl (Nat.succ.inj (Nat.pow_right_injective p1.property.two_le h))
  have hsupp :
      Function.support (fun d : ℕ ↦ ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s) ⊆
        Set.range powMap := fun d hd ↦ by
    simp only [Function.mem_support, ne_eq] at hd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp fun h0 ↦ hd (by simp [h0]))
    exact ⟨(⟨p, hp⟩, k - 1), by simp [powMap, Nat.sub_add_cancel hk]⟩
  have hprod := (hΛ.comp_injective hinj).tsum_prod'
    (fun _ ↦ (hΛ.comp_injective hinj).comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
  simp only [Function.comp_apply] at hprod
  rw [← hinj.tsum_eq hsupp, hprod]; refine tsum_congr fun p ↦ ?_
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
  have hps_gt1 : (1 : ℝ) < ((p : ℕ) : ℝ) ^ s := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ ((p : ℕ) : ℝ) ^ s :=
      le_trans (pow_le_pow_right₀ (by norm_num) hs) (pow_le_pow_left₀ (by norm_num) hp2 s)
    linarith
  have hterm : ∀ k : ℕ, ArithmeticFunction.vonMangoldt (powMap (p, k)) /
      ((powMap (p, k) : ℕ) : ℝ) ^ s =
      (Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ s) *
        ((((p : ℕ) : ℝ) ^ s)⁻¹) ^ k := fun k ↦ by
    simp only [powMap, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime p.property, Nat.cast_pow]
    rw [← pow_mul, mul_comm (k + 1) s, pow_mul, pow_succ', inv_pow, ← div_eq_mul_inv, div_div,
      mul_comm (((p : ℕ) : ℝ) ^ s)]
  simp_rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hps_gt1)]
  have hne : ((p : ℕ) : ℝ) ^ s ≠ 0 := by positivity
  have hsub_ne : ((p : ℕ) : ℝ) ^ s - 1 ≠ 0 := by linarith
  field_simp [hne, hsub_ne]

private lemma tsum_vonMangoldt_mul_zeta {s : ℕ} (hs : 2 ≤ s) :
    (∑' d : ℕ, ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s) *
        (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ s) =
      ∑' N : ℕ, Real.log (N : ℝ) / (N : ℝ) ^ s := by
  have hΛ := summable_vonMangoldt_div_pow hs
  have hζ : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ s) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hprod : Summable (fun x : ℕ × ℕ ↦
      (ArithmeticFunction.vonMangoldt x.1 / (x.1 : ℝ) ^ s) * ((1 : ℝ) / (x.2 : ℝ) ^ s)) :=
    summable_mul_of_summable_norm
      (hΛ.congr fun _ ↦ (Real.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (by positivity))).symm)
      (hζ.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
  rw [hΛ.tsum_mul_tsum hζ hprod]
  let ψ : (Σ N : ℕ, {d : ℕ // d ∈ N.divisors}) → ℕ × ℕ :=
    fun x ↦ (x.2.val, x.1 / x.2.val)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨N1, d1⟩ ⟨N2, d2⟩ h; simp only [ψ, Prod.mk.injEq] at h
    have hN : N1 = N2 := by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d1.property), h.2, h.1,
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d2.property)]
    subst hN; exact Sigma.ext rfl (heq_of_eq (Subtype.ext h.1))
  have hsupp : Function.support (fun x : ℕ × ℕ ↦
      (ArithmeticFunction.vonMangoldt x.1 / (x.1 : ℝ) ^ s) * ((1 : ℝ) / (x.2 : ℝ) ^ s)) ⊆
      Set.range ψ := by
    rintro ⟨d, m⟩ hdm; simp only [Function.mem_support, ne_eq] at hdm
    have hd0 : d ≠ 0 := by rintro rfl; exact hdm (by simp)
    have hm0 : m ≠ 0 := by rintro rfl; exact hdm (by simp [zero_pow (by omega : s ≠ 0)])
    exact ⟨⟨d * m, ⟨d, Nat.mem_divisors.mpr
        ⟨dvd_mul_right d m, mul_ne_zero hd0 hm0⟩⟩⟩,
      by simp [ψ, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd0)]⟩
  have hsig := (hprod.comp_injective hψ_inj).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
  simp only [Function.comp_apply] at hsig
  rw [← hψ_inj.tsum_eq hsupp, hsig]; refine tsum_congr fun N ↦ ?_
  rw [tsum_fintype]; dsimp only [ψ]
  rw [Finset.sum_coe_sort N.divisors
      (fun d ↦ (ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s) *
        ((1 : ℝ) / ((N / d : ℕ) : ℝ) ^ s)),
    Finset.sum_congr rfl fun d hd ↦ by
      have hmul : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [mul_one_div, div_div, ← mul_pow, hmul],
    ← Finset.sum_div, ArithmeticFunction.vonMangoldt_sum]

private lemma primePowerLogDefect_decomp :
    primePowerLogDefect =
      (∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ)) / (Real.pi ^ 2 / 6) +
      (∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (3 : ℕ)) /
        (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ)) +
      ∑' p : Nat.Primes, Real.log (p : ℕ) /
        (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1)) := by
  let f2 : Nat.Primes → ℝ := fun p ↦ Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ (2 : ℕ) - 1)
  let f3 : Nat.Primes → ℝ := fun p ↦ Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1)
  let fR : Nat.Primes → ℝ := fun p ↦ Real.log (p : ℕ) /
    (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1))
  have hp3 : ∀ p : Nat.Primes, (0 : ℝ) < ((p : ℕ) : ℝ) ^ (3 : ℕ) - 1 := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    nlinarith [sq_nonneg (((p : ℕ) : ℝ) - 2)]
  have hpart : ∀ p : Nat.Primes,
      Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) =
        f2 p + f3 p + fR p := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    simp only [f2, f3, fR]
    field_simp [show ((p : ℕ) : ℝ) ≠ 0 by linarith,
      show ((p : ℕ) : ℝ) - 1 ≠ 0 by linarith,
      show ((p : ℕ) : ℝ) + 1 ≠ 0 by linarith,
      show ((p : ℕ) : ℝ) ^ (2 : ℕ) - 1 ≠ 0 by nlinarith, (hp3 p).ne']
    ring
  have hf2_nn : ∀ p, 0 ≤ f2 p := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  have hf3_nn : ∀ p, 0 ≤ f3 p := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (hp3 p).le
  have hfR_nn : ∀ p, 0 ≤ fR p := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by nlinarith) (hp3 p).le)
  have hs2 : Summable f2 := Summable.of_nonneg_of_le hf2_nn
    (fun p ↦ by rw [hpart p]; linarith [hf3_nn p, hfR_nn p]) summable_primePowerLogDefect
  have hs3 : Summable f3 := Summable.of_nonneg_of_le hf3_nn
    (fun p ↦ by rw [hpart p]; linarith [hf2_nn p, hfR_nn p]) summable_primePowerLogDefect
  have hsR : Summable fR := Summable.of_nonneg_of_le hfR_nn
    (fun p ↦ by rw [hpart p]; linarith [hf2_nn p, hf3_nn p]) summable_primePowerLogDefect
  have hsum_eq : primePowerLogDefect = (∑' p, f2 p) + (∑' p, f3 p) + (∑' p, fR p) := by
    rw [primePowerLogDefect_def, tsum_congr hpart, (hs2.add hs3).tsum_add hsR, hs2.tsum_add hs3]
  have hz3_pos : (0 : ℝ) < ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).tsum_pos
      (fun _ ↦ by positivity) 1 (by norm_num)
  have heq2 : ∑' p, f2 p =
      (∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ)) / (Real.pi ^ 2 / 6) := by
    rw [eq_div_iff (by positivity), ← hasSum_zeta_two.tsum_eq]
    have h := tsum_vonMangoldt_mul_zeta (s := 2) le_rfl
    rwa [← tsum_prime_log_div_pow_sub_one (s := 2) le_rfl] at h
  have heq3 : ∑' p, f3 p = (∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (3 : ℕ)) /
      (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ)) := by
    rw [eq_div_iff hz3_pos.ne']
    have h := tsum_vonMangoldt_mul_zeta (s := 3) (by omega)
    rwa [← tsum_prime_log_div_pow_sub_one (s := 3) (by omega)] at h
  rw [hsum_eq, heq2, heq3]

/-! ### 4. Convexity Tail Bounds and Six-Decimal Enclosure -/

private lemma monotoneOn_of_hasDerivAt_nonneg {f : ℝ → ℝ} (f' : ℝ → ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hd : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ interior s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hnn x hx)

private lemma tsum_tail_bounds_of_convex {f f' F : ℝ → ℝ} {M : ℕ}
    (hF : ∀ x, (M : ℝ) + 1 / 2 ≤ x → HasDerivAt F (f x) x)
    (hf : ∀ x, (M : ℝ) + 1 / 2 ≤ x → HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ici ((M : ℝ) + 1 / 2)))
    (hF_np : ∀ x, (M : ℝ) + 1 / 2 ≤ x → F x ≤ 0)
    (hF_lim : Tendsto F atTop (nhds 0)) (hf_lim : Tendsto f atTop (nhds 0))
    (hsumm : Summable (fun k : ℕ ↦ f ((k + (M + 1) : ℕ) : ℝ))) :
    -F ((M + 1 : ℕ) : ℝ) + f ((M + 1 : ℕ) : ℝ) / 2 ≤
        ∑' k : ℕ, f ((k + (M + 1) : ℕ) : ℝ) ∧
      ∑' k : ℕ, f ((k + (M + 1) : ℕ) : ℝ) ≤ -F ((M : ℝ) + 1 / 2) := by
  have hmid : ∀ k : ℕ, f ((k + (M + 1) : ℕ) : ℝ) ≤
      F (((k + (M + 1) : ℕ) : ℝ) + 1 / 2) - F (((k + (M + 1) : ℕ) : ℝ) - 1 / 2) := by
    intro k; set c : ℝ := ((k + (M + 1) : ℕ) : ℝ)
    have hc : (M : ℝ) + 1 / 2 ≤ c - 1 / 2 := by push_cast [c]; linarith
    let g : ℝ → ℝ := fun t ↦ F (c + t) - F (c - t) - 2 * t * f c
    let g' : ℝ → ℝ := fun t ↦ f (c + t) + f (c - t) - 2 * f c
    have hg : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦ by
      have h1 := (hF (c + t) (by linarith [ht.1])).comp t ((hasDerivAt_id t).const_add c)
      have h2 := (hF (c - t) (by linarith [ht.2])).comp t ((hasDerivAt_id t).const_sub c)
      have h3 : HasDerivAt (fun u ↦ 2 * u * f c) (2 * f c) t :=
        (((hasDerivAt_id t).const_mul 2).mul_const (f c)).congr_deriv (by ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by simp only [g']; ring)
    have hmon' : MonotoneOn g' (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_hasDerivAt_nonneg (fun t ↦ f' (c + t) - f' (c - t))
        (convex_Icc (0 : ℝ) (1 / 2))
        (fun t ht ↦ (((hf (c + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add c)).add
          ((hf (c - t) (by linarith [ht.2])).comp t ((hasDerivAt_id t).const_sub c))
          |>.sub_const (2 * f c)).congr_deriv (by ring))
        (fun t ht ↦ by
          have ht' := interior_subset ht
          exact sub_nonneg.mpr (hmono (mem_Ici.mpr (by linarith [ht'.2]))
            (mem_Ici.mpr (by linarith [ht'.1])) (by linarith [ht'.1])))
    have hmon : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_hasDerivAt_nonneg g' (convex_Icc (0 : ℝ) (1 / 2)) hg fun t ht ↦ by
        have ht' := interior_subset ht
        have h0 := hmon' ⟨le_rfl, by norm_num⟩ ht' ht'.1
        simp only [g', add_zero, sub_zero] at h0; linarith
    have h01 := hmon ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    simp only [g, add_zero, sub_zero, mul_zero] at h01; linarith
  have htrap : ∀ k : ℕ, F (((k + (M + 1) : ℕ) : ℝ) + 1) - F ((k + (M + 1) : ℕ) : ℝ) ≤
      (f ((k + (M + 1) : ℕ) : ℝ) + f (((k + (M + 1) : ℕ) : ℝ) + 1)) / 2 := by
    intro k; set c : ℝ := ((k + (M + 1) : ℕ) : ℝ)
    have hc : (M : ℝ) + 1 / 2 ≤ c := by push_cast [c]; linarith
    let h : ℝ → ℝ := fun t ↦ t * (f c + f (c + t)) / 2 - (F (c + t) - F c)
    have hmon : MonotoneOn h (Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivAt_nonneg
        (fun t ↦ (f c + f (c + t) + t * f' (c + t)) / 2 - f (c + t))
        (convex_Icc (0 : ℝ) 1)
        (fun t ht ↦ ((((hasDerivAt_id t).mul (((hf (c + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add c)).const_add (f c))).div_const 2).sub
          (((hF (c + t) (by linarith [ht.1])).comp t ((hasDerivAt_id t).const_add c)).sub_const
            (F c))).congr_deriv (by simp only [Function.comp_apply, id_eq]; ring))
        (fun t ht ↦ by
          have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f'
            (by linarith [ht'.1] : c < c + t)
            (fun u hu ↦ (hf u (hc.trans hu.1)).continuousAt.continuousWithinAt)
            (fun u hu ↦ hf u (hc.trans hu.1.le))
          have hle := hmono (mem_Ici.mpr (hc.trans hξ.1.le))
            (mem_Ici.mpr (by linarith [ht'.1])) hξ.2.le
          have hdiff : f (c + t) - f c = t * f' ξ := by
            rw [hslope]; field_simp [ht'.1.ne']; ring
          nlinarith [ht'.1])
    have h01 := hmon ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [h, add_zero, zero_mul, sub_self, one_mul] at h01; linarith
  have hpart_hi : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, f ((k + (M + 1) : ℕ) : ℝ) ≤
        -F ((M : ℝ) + 1 / 2) := fun N ↦ by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hmid k
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ F ((k : ℝ) + (M : ℝ) + 1 / 2)) N
    simp only [Nat.cast_zero, zero_add] at htel
    rw [show ∑ k ∈ Finset.range N,
        (F (((k + (M + 1) : ℕ) : ℝ) + 1 / 2) - F (((k + (M + 1) : ℕ) : ℝ) - 1 / 2)) =
        F ((N : ℝ) + (M : ℝ) + 1 / 2) - F ((M : ℝ) + 1 / 2) from by
      rw [← htel]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf] at hsum
    linarith [hF_np ((N : ℝ) + (M : ℝ) + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) N])]
  have hpart_lo : ∀ N : ℕ, (F ((N + (M + 1) : ℕ) : ℝ) - F ((M + 1 : ℕ) : ℝ)) +
      (f ((M + 1 : ℕ) : ℝ) - f ((N + (M + 1) : ℕ) : ℝ)) / 2 ≤
      ∑ k ∈ Finset.range N, f ((k + (M + 1) : ℕ) : ℝ) := fun N ↦ by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ htrap k
    have htel (u : ℝ → ℝ) : ∑ k ∈ Finset.range N,
        (u (((k + (M + 1) : ℕ) : ℝ) + 1) - u ((k + (M + 1) : ℕ) : ℝ)) =
        u ((N + (M + 1) : ℕ) : ℝ) - u ((M + 1 : ℕ) : ℝ) := by
      have h := Finset.sum_range_sub (fun k : ℕ ↦ u ((k + (M + 1) : ℕ) : ℝ)) N
      simp only [zero_add] at h
      rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    rw [htel F, Finset.sum_congr rfl (fun k _ ↦ show (f ((k + (M + 1) : ℕ) : ℝ) +
        f (((k + (M + 1) : ℕ) : ℝ) + 1)) / 2 = f ((k + (M + 1) : ℕ) : ℝ) +
        (f (((k + (M + 1) : ℕ) : ℝ) + 1) - f ((k + (M + 1) : ℕ) : ℝ)) / 2 by ring),
      Finset.sum_add_distrib, ← Finset.sum_div, htel f] at hsum
    linarith
  have hsh : Tendsto (fun N : ℕ ↦ ((N + (M + 1) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat (M + 1))
  have hlhs : Tendsto (fun N : ℕ ↦ (F ((N + (M + 1) : ℕ) : ℝ) - F ((M + 1 : ℕ) : ℝ)) +
      (f ((M + 1 : ℕ) : ℝ) - f ((N + (M + 1) : ℕ) : ℝ)) / 2) atTop
      (nhds (-F ((M + 1 : ℕ) : ℝ) + f ((M + 1 : ℕ) : ℝ) / 2)) := by
    simpa using ((hF_lim.comp hsh).sub_const (F ((M + 1 : ℕ) : ℝ))).add
      (((tendsto_const_nhds (x := f ((M + 1 : ℕ) : ℝ))).sub
        (hf_lim.comp hsh)).div_const (2 : ℝ))
  exact ⟨le_of_tendsto_of_tendsto hlhs hsumm.hasSum.tendsto_sum_nat
      (Eventually.of_forall hpart_lo),
    le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hpart_hi)⟩

private lemma tendsto_log_div_pow_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ k) atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk)).tendsto_div_nhds_zero
    |>.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _; rw [Real.rpow_natCast])

private lemma tsum_split_Icc {f : ℕ → ℝ} (hf0 : f 0 = 0) (hs : Summable f) (M : ℕ) :
    ∑' n : ℕ, f n = (∑ n ∈ Finset.Icc 1 M, f n) + ∑' k : ℕ, f (k + (M + 1)) := by
  rw [← hs.sum_add_tsum_nat_add (M + 1), Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), hf0,
    zero_add]; rfl

private noncomputable def tailAntideriv (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -(((k - 1 : ℕ) : ℝ) * a * Real.log x + ((k - 1 : ℕ) : ℝ) * b + a) /
    (((k - 1 : ℕ) : ℝ) ^ (2 : ℕ) * x ^ (k - 1))

private lemma tail_log_linear_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k M : ℕ}
    (hk : 2 ≤ k) (hM : 3 ≤ M) :
    -tailAntideriv a b k ((M + 1 : ℕ) : ℝ) +
        (a * Real.log ((M + 1 : ℕ) : ℝ) + b) / (2 * ((M + 1 : ℕ) : ℝ) ^ k) ≤
      ∑' n : ℕ,
        (a * Real.log ((n + (M + 1) : ℕ) : ℝ) + b) / ((n + (M + 1) : ℕ) : ℝ) ^ k ∧
    ∑' n : ℕ,
        (a * Real.log ((n + (M + 1) : ℕ) : ℝ) + b) / ((n + (M + 1) : ℕ) : ℝ) ^ k ≤
      -tailAntideriv a b k ((M : ℝ) + 1 / 2) := by
  let f : ℝ → ℝ := fun x ↦ (a * Real.log x + b) / x ^ k
  let f' : ℝ → ℝ := fun x ↦ (a - (k : ℝ) * a * Real.log x - (k : ℝ) * b) / x ^ (k + 1)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hF : ∀ x, (M : ℝ) + 1 / 2 ≤ x →
      HasDerivAt (tailAntideriv a b k) (f x) x := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hnum : HasDerivAt
        (fun u ↦ -(((k - 1 : ℕ) : ℝ) * a * Real.log u + ((k - 1 : ℕ) : ℝ) * b + a))
        (-(((k - 1 : ℕ) : ℝ) * a * x⁻¹)) x :=
      (((Real.hasDerivAt_log hx0).const_mul _).add_const _).add_const a |>.neg
    have hden : HasDerivAt (fun u ↦ ((k - 1 : ℕ) : ℝ) ^ (2 : ℕ) * u ^ (k - 1))
        (((k - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (((k - 1 : ℕ) : ℝ) * x ^ (k - 2))) x :=
      ((hasDerivAt_pow (k - 1) x).const_mul (((k - 1 : ℕ) : ℝ) ^ (2 : ℕ))).congr_deriv
        (by simp [show k - 1 - 1 = k - 2 by omega])
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have hpow1 : x ^ (k - 1) = x * x ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have hpow2 : x ^ k = x * x ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpx : x ^ (k - 2) ≠ 0 := pow_ne_zero _ hx0
    simp only [f]; rw [hpow2, hpow1]; field_simp [hx0, hk1_pos.ne', hpx]; ring
  have hf : ∀ x, (M : ℝ) + 1 / 2 ≤ x → HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (by linarith : 0 < x).ne'
    refine ((((Real.hasDerivAt_log hx0).const_mul a).add_const b).div (hasDerivAt_pow k x)
      (pow_ne_zero k hx0)).congr_deriv ?_
    have hpow1 : x ^ k = x * x ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpx : x ^ (k - 1) ≠ 0 := pow_ne_zero _ hx0
    simp only [f']; rw [pow_succ', hpow1]; field_simp [hx0, hpx]; rw [pow_succ', hpow1]; ring
  have hmono : MonotoneOn f' (Ici ((M : ℝ) + 1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg
      (fun x ↦ ((k : ℝ) * ((k : ℝ) + 1) * a * Real.log x + (k : ℝ) * ((k : ℝ) + 1) * b -
        (2 * (k : ℝ) + 1) * a) / x ^ (k + 2))
      (convex_Ici _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx0 : x ≠ 0 := (by linarith [mem_Ici.mp hx] : 0 < x).ne'
      have hnum : HasDerivAt (fun u ↦ a - (k : ℝ) * a * Real.log u - (k : ℝ) * b)
          (-((k : ℝ) * a * x⁻¹)) x := by
        convert (((Real.hasDerivAt_log hx0).const_mul ((k : ℝ) * a)).neg.const_add a).sub_const
          ((k : ℝ) * b) using 1
      have hden : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
        simpa [Nat.cast_add_one] using hasDerivAt_pow (k + 1) x
      refine (hnum.div hden (pow_ne_zero (k + 1) hx0)).congr_deriv ?_
      have hpx : x ^ k ≠ 0 := pow_ne_zero k hx0
      rw [pow_succ x (k + 1), pow_succ x k]; field_simp [hx0, hpx]; ring
    · have hx' : (M : ℝ) + 1 / 2 ≤ x := interior_subset hx
      have hx_pos : 0 < x := by linarith
      have hlog1 : 1 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le hx_pos]; linarith [Real.exp_one_lt_d9]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (2 * (k : ℝ) + 1) * a ≤ (k : ℝ) * ((k : ℝ) + 1) * a :=
        mul_le_mul_of_nonneg_right (by nlinarith) ha
      have h2 : (k : ℝ) * ((k : ℝ) + 1) * a ≤ (k : ℝ) * ((k : ℝ) + 1) * a * Real.log x :=
        le_mul_of_one_le_right (by positivity) hlog1
      exact div_nonneg (by linarith [show 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * b by positivity])
        (by positivity)
  have hF_np : ∀ x, (M : ℝ) + 1 / 2 ≤ x → tailAntideriv a b k x ≤ 0 := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hF_lim : Tendsto (tailAntideriv a b k) atTop (nhds 0) := by
    have h0 : -(((k - 1 : ℕ) : ℝ) * a / ((k - 1 : ℕ) : ℝ) ^ (2 : ℕ)) * 0 +
        -((((k - 1 : ℕ) : ℝ) * b + a) / ((k - 1 : ℕ) : ℝ) ^ (2 : ℕ)) *
          (0 : ℝ) ^ (k - 1) = 0 := by
      simp [zero_pow (by omega : k - 1 ≠ 0)]
    rw [← h0]
    exact (((tendsto_log_div_pow_atTop (k := k - 1) (by omega)).const_mul _).add
      ((tendsto_inv_atTop_zero.pow (k - 1)).const_mul _)).congr
      fun x ↦ by simp only [tailAntideriv, inv_pow]; ring
  have hf_lim : Tendsto f atTop (nhds 0) := by
    have h0 : a * 0 + b * (0 : ℝ) ^ k = 0 := by simp [zero_pow (by omega : k ≠ 0)]
    rw [← h0]
    exact (((tendsto_log_div_pow_atTop (k := k) (by omega)).const_mul a).add
      ((tendsto_inv_atTop_zero.pow k).const_mul b)).congr fun x ↦ by simp only [f, inv_pow]; ring
  have hsum_f : Summable (fun n : ℕ ↦ f (n : ℝ)) :=
    (((summable_log_div_pow hk).mul_left a).add ((Real.summable_one_div_nat_pow.mpr
      (by omega : 1 < k)).mul_left b)).congr fun _ ↦ by simp only [f]; ring
  have h := tsum_tail_bounds_of_convex (M := M) hF hf hmono hF_np hF_lim hf_lim
    ((summable_nat_add_iff (M + 1)).mpr hsum_f)
  rwa [show f ((M + 1 : ℕ) : ℝ) / 2 =
    (a * Real.log ((M + 1 : ℕ) : ℝ) + b) / (2 * ((M + 1 : ℕ) : ℝ) ^ k) by
      simp only [f]; ring] at h

private noncomputable def residualTerm (n : ℕ) : ℝ :=
  if n.Prime then
    Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) ^ (3 : ℕ) - 1))
  else 0

private lemma residual_tail_term_le {k : ℕ} (hlog101 : Real.log 101 ≤ 462 / 100) :
    residualTerm (k + 101) ≤ (1 / 60 : ℝ) *
      (1 / ((k + 100 : ℕ) : ℝ) ^ (3 : ℕ) - 1 / ((k + 101 : ℕ) : ℝ) ^ (3 : ℕ)) := by
  simp only [residualTerm]
  set x : ℝ := ((k + 100 : ℕ) : ℝ)
  have hx0 : (0 : ℝ) < x := by positivity
  have hx1' : ((k + 101 : ℕ) : ℝ) = x + 1 := by push_cast [x]; ring
  have htele : (1 : ℝ) / (20 * (x + 1) ^ (4 : ℕ)) ≤
      (1 / 60 : ℝ) * (1 / x ^ (3 : ℕ) - 1 / (x + 1) ^ (3 : ℕ)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (1 / 60 : ℝ) * (1 * (x + 1) ^ (3 : ℕ) - x ^ (3 : ℕ) * 1) *
        (20 * (x + 1) ^ (4 : ℕ)) - 1 * (x ^ (3 : ℕ) * (x + 1) ^ (3 : ℕ)) =
        (x + 1) ^ (3 : ℕ) * (6 * x ^ (2 : ℕ) + 4 * x + 1) / 3 := by ring
    have hnn :
        (0 : ℝ) ≤ (x + 1) ^ (3 : ℕ) * (6 * x ^ (2 : ℕ) + 4 * x + 1) / 3 := by positivity
    linarith
  rw [hx1']; refine le_trans ?_ htele
  split_ifs with hp
  · set y : ℝ := x + 1
    have hy101 : (101 : ℝ) ≤ y := by
      have : (100 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 100 ≤ k + 100)
      linarith
    have hlogy : Real.log y ≤ y / 20 := by
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : 0 < y) (by norm_num : (0 : ℝ) < 101))
      rw [Real.log_div (by linarith) (by norm_num : (101 : ℝ) ≠ 0)] at h1; nlinarith
    have hy2 : (10201 : ℝ) ≤ y ^ (2 : ℕ) := by nlinarith
    have h3 : (1000 : ℝ) ≤ y ^ (3 : ℕ) - 1 := by nlinarith
    have hden : y ^ (4 : ℕ) ≤ (y + 1) * (y ^ (3 : ℕ) - 1) := by
      linarith [show (y + 1) * (y ^ (3 : ℕ) - 1) - y ^ (4 : ℕ) = y ^ (3 : ℕ) - y - 1 by ring,
        show 0 ≤ y ^ (3 : ℕ) - y - 1 by nlinarith]
    have hden_pos : 0 < y * (y + 1) * (y ^ (3 : ℕ) - 1) :=
      mul_pos (by nlinarith) (by linarith : 0 < y ^ (3 : ℕ) - 1)
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : Real.log y * (20 * y ^ (4 : ℕ)) ≤ y * y ^ (4 : ℕ) := by
      nlinarith [pow_pos (by linarith : (0 : ℝ) < y) 4]
    linarith [mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ y)]
  · positivity

private lemma cert_log_101_le : (factorLog primeLogTable 101).2.2 ≤ 4620000000 := by decide

private lemma residualTerm_nonneg (n : ℕ) : 0 ≤ residualTerm n := by
  simp only [residualTerm]; split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have h3 : (7 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) - 1 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by nlinarith) (by linarith))
  · exact le_rfl

private lemma summable_residualTerm : Summable residualTerm := by
  refine Summable.of_nonneg_of_le residualTerm_nonneg (fun n ↦ ?_)
    (summable_log_div_pow (s := 2) le_rfl)
  simp only [residualTerm]; split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have h3 : (7 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) - 1 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    have h2 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by nlinarith)
  · by_cases hn0 : n = 0
    · simp [hn0]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)

private lemma residual_tail_part_le (N : ℕ) :
    ∑ k ∈ Finset.range N, residualTerm (k + 101) ≤ 1 / (60 * (100 : ℝ) ^ (3 : ℕ)) := by
  have hlog101 :=
    log_le_of_factorLog_le (n := 101) (c := 4620000000) (by omega) (by omega) cert_log_101_le
  have hlog101' : Real.log 101 ≤ 462 / 100 := by norm_num at hlog101; linarith
  have h1 : ∑ k ∈ Finset.range N, residualTerm (k + 101) ≤ ∑ k ∈ Finset.range N,
      (1 / 60 : ℝ) *
        (1 / ((k + 100 : ℕ) : ℝ) ^ (3 : ℕ) - 1 / ((k + 101 : ℕ) : ℝ) ^ (3 : ℕ)) :=
    Finset.sum_le_sum fun k _ ↦ residual_tail_term_le (k := k) hlog101'
  rw [← Finset.mul_sum] at h1
  have htel :=
    Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + 100 : ℕ) : ℝ) ^ (3 : ℕ)) N
  have hcongr : ∑ k ∈ Finset.range N,
      (1 / ((k + 100 : ℕ) : ℝ) ^ (3 : ℕ) - 1 / ((k + 101 : ℕ) : ℝ) ^ (3 : ℕ)) =
      ∑ k ∈ Finset.range N,
        (1 / ((k + 100 : ℕ) : ℝ) ^ (3 : ℕ) - 1 / (((k + 1) + 100 : ℕ) : ℝ) ^ (3 : ℕ)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show k + 101 = (k + 1) + 100 by omega]
  rw [hcongr, htel, zero_add] at h1
  have hsub :
      (1 : ℝ) / ((100 : ℕ) : ℝ) ^ (3 : ℕ) - 1 / ((N + 100 : ℕ) : ℝ) ^ (3 : ℕ) ≤
        1 / (100 : ℝ) ^ (3 : ℕ) := by
    rw [Nat.cast_ofNat]; exact sub_le_self _ (by positivity)
  calc ∑ k ∈ Finset.range N, residualTerm (k + 101)
      ≤ (1 / 60 : ℝ) * (1 / (100 : ℝ) ^ (3 : ℕ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hsub (by norm_num))
    _ = 1 / (60 * (100 : ℝ) ^ (3 : ℕ)) := by ring

private lemma residual_prime_bounds :
    (∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1))) ≤
      (∑' p : Nat.Primes, Real.log (p : ℕ) /
        (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1))) ∧
    (∑' p : Nat.Primes, Real.log (p : ℕ) /
        (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1))) ≤
      (∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1))) +
        1 / (60 * 100 ^ (3 : ℕ)) := by
  have htsum_eq : (∑' p : Nat.Primes, Real.log (p : ℕ) /
      (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1))) =
      ∑' n, residualTerm n := by
    have hsupp : Function.support residualTerm ⊆ Set.range (Subtype.val : Nat.Primes → ℕ) :=
      fun n hn ↦ by
        simp only [Function.mem_support, residualTerm, ne_eq, ite_eq_right_iff,
          Classical.not_imp] at hn
        exact ⟨⟨n, hn.1⟩, rfl⟩
    rw [← Subtype.val_injective.tsum_eq hsupp]
    exact tsum_congr fun p ↦ by simp [residualTerm, p.property]
  have hsplit := tsum_split_Icc (by simp [residualTerm]) summable_residualTerm 100
  have hfin : ∑ n ∈ Finset.Icc 1 100, residualTerm n =
      ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1)) := by
    simpa only [residualTerm] using (Finset.sum_filter _ _).symm
  rw [htsum_eq, hsplit, hfin,
    show ∑' k : ℕ, residualTerm (k + (100 + 1)) = ∑' k : ℕ, residualTerm (k + 101) from rfl]
  have htail : ∑' k : ℕ, residualTerm (k + 101) ≤ 1 / (60 * (100 : ℝ) ^ (3 : ℕ)) :=
    le_of_tendsto ((summable_nat_add_iff 101).mpr summable_residualTerm).hasSum.tendsto_sum_nat
      (Eventually.of_forall residual_tail_part_le)
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun k ↦ residualTerm_nonneg (k + 101)),
    add_le_add le_rfl htail⟩

private lemma sum_log_div_pow_bounds {M s : ℕ} (hM : M ≤ 150) :
    (sumRange (fun n ↦ ((factorLog primeLogTable n).2.1 * 10) / n ^ s) 8 1 (M + 1) : ℝ) /
        10000000000 ≤
      (∑ n ∈ Finset.Icc (1 : ℕ) M, Real.log (n : ℝ) / (n : ℝ) ^ s) ∧
    (∑ n ∈ Finset.Icc (1 : ℕ) M, Real.log (n : ℝ) / (n : ℝ) ^ s) ≤
      (sumRange (fun n ↦ ((factorLog primeLogTable n).2.2 * 10) / n ^ s + 1) 8 1 (M + 1) : ℝ) /
        10000000000 := by
  have hS10 : (10 * (Complex.fpS : ℝ)) = 10000000000 := by norm_num [Complex.fpS_def]
  rw [sumRange_eq_sum_Ico _ 8 1 (M + 1) (by omega), sumRange_eq_sum_Ico _ 8 1 (M + 1) (by omega),
    show (Finset.Ico 1 (M + 1) : Finset ℕ) = Finset.Icc 1 M from rfl, ← hS10,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  constructor <;> refine Finset.sum_le_sum fun n hn ↦ ?_
  · rw [Finset.mem_Icc] at hn; have hb := log_bounds_of_factorLog hn.1 (by omega)
    simpa [Nat.cast_pow] using (nat_div_bounds (d := n ^ s) (Nat.pow_pos (by omega)) hb.1 hb.2).1
  · rw [Finset.mem_Icc] at hn; have hb := log_bounds_of_factorLog hn.1 (by omega)
    simpa [Nat.cast_pow] using (nat_div_bounds (d := n ^ s) (Nat.pow_pos (by omega)) hb.1 hb.2).2

private lemma sum_Z3_fin_bounds :
    (sumRange (fun n ↦ 10000000000 / n ^ 3) 6 1 61 : ℝ) / 10000000000 ≤
      (∑ n ∈ Finset.Icc (1 : ℕ) 60, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ)) ∧
    (∑ n ∈ Finset.Icc (1 : ℕ) 60, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ)) ≤
      (sumRange (fun n ↦ 10000000000 / n ^ 3 + 1) 6 1 61 : ℝ) / 10000000000 := by
  have hS10 : (10 * (Complex.fpS : ℝ)) = 10000000000 := by norm_num [Complex.fpS_def]
  have h1 : ((Complex.fpS : ℕ) : ℝ) / (Complex.fpS : ℝ) = 1 := by norm_num [Complex.fpS_def]
  rw [sumRange_eq_sum_Ico _ 6 1 61 (by omega), sumRange_eq_sum_Ico _ 6 1 61 (by omega),
    show (Finset.Ico 1 61 : Finset ℕ) = Finset.Icc 1 60 from rfl, ← hS10,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  constructor <;> refine Finset.sum_le_sum fun n hn ↦ ?_
  · rw [Finset.mem_Icc] at hn
    simpa [Complex.fpS_def, Nat.cast_pow] using
      (nat_div_bounds (x := 1) (lo := Complex.fpS) (hi := Complex.fpS) (d := n ^ 3)
        (Nat.pow_pos (by omega)) h1.le h1.ge).1
  · rw [Finset.mem_Icc] at hn
    simpa [Complex.fpS_def, Nat.cast_pow] using
      (nat_div_bounds (x := 1) (lo := Complex.fpS) (hi := Complex.fpS) (d := n ^ 3)
        (Nat.pow_pos (by omega)) h1.le h1.ge).2

private lemma sum_R_fin_bounds :
    (sumRange (fun p ↦ if p.Prime then ((factorLog primeLogTable p).2.1 * 10) /
        (p * (p + 1) * (p ^ 3 - 1)) else 0) 7 1 101 : ℝ) / 10000000000 ≤
      (∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1))) ∧
    (∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1))) ≤
      (sumRange (fun p ↦ if p.Prime then ((factorLog primeLogTable p).2.2 * 10) /
        (p * (p + 1) * (p ^ 3 - 1)) + 1 else 0) 7 1 101 : ℝ) / 10000000000 := by
  have hS10 : (10 * (Complex.fpS : ℝ)) = 10000000000 := by norm_num [Complex.fpS_def]
  rw [sumRange_eq_sum_Ico _ 7 1 101 (by omega), sumRange_eq_sum_Ico _ 7 1 101 (by omega),
    show (Finset.Ico 1 101 : Finset ℕ) = Finset.Icc 1 100 from rfl, ← hS10, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  have hcast : ∀ p : ℕ, 2 ≤ p → 0 < p * (p + 1) * (p ^ 3 - 1) ∧
      ((p * (p + 1) * (p ^ 3 - 1) : ℕ) : ℝ) =
        (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ (3 : ℕ) - 1) := fun p hp2 ↦ by
    have h8 : 8 ≤ p ^ 3 := by simpa using Nat.pow_le_pow_left hp2 3
    refine ⟨Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add_one, Nat.cast_sub (by omega : 1 ≤ p ^ 3),
      Nat.cast_pow, Nat.cast_one]
  constructor <;> refine Finset.sum_le_sum fun p hp ↦ ?_
  · rw [Finset.mem_Icc] at hp; split_ifs with hpr
    · rcases hcast p hpr.two_le with ⟨hd, hc⟩
      have hb := log_bounds_of_factorLog hp.1 (by omega)
      simpa only [hc] using (nat_div_bounds (d := p * (p + 1) * (p ^ 3 - 1)) hd hb.1 hb.2).1
    · simp
  · rw [Finset.mem_Icc] at hp; split_ifs with hpr
    · rcases hcast p hpr.two_le with ⟨hd, hc⟩
      have hb := log_bounds_of_factorLog hp.1 (by omega)
      simpa only [hc] using (nat_div_bounds (d := p * (p + 1) * (p ^ 3 - 1)) hd hb.1 hb.2).2
    · simp

private lemma cert_L2_fin_lo : 8975883868 ≤
    sumRange (fun n ↦ ((factorLog primeLogTable n).2.1 * 10) / n ^ 2) 8 1 151 := by decide

private lemma cert_L2_fin_hi :
    sumRange (fun n ↦ ((factorLog primeLogTable n).2.2 * 10) / n ^ 2 + 1) 8 1 151 ≤
      8975885631 := by decide

private lemma cert_L3_fin_lo : 1974975269 ≤
    sumRange (fun n ↦ ((factorLog primeLogTable n).2.1 * 10) / n ^ 3) 8 1 61 := by decide

private lemma cert_L3_fin_hi :
    sumRange (fun n ↦ ((factorLog primeLogTable n).2.2 * 10) / n ^ 3 + 1) 8 1 61 ≤
      1974975617 := by decide

private lemma cert_Z3_fin_lo :
    12019203072 ≤ sumRange (fun n ↦ 10000000000 / n ^ 3) 6 1 61 := by decide

private lemma cert_Z3_fin_hi :
    sumRange (fun n ↦ 10000000000 / n ^ 3 + 1) 6 1 61 ≤ 12019203132 := by decide

private lemma cert_R_fin_lo : 205829302 ≤
    sumRange (fun p ↦ if p.Prime then ((factorLog primeLogTable p).2.1 * 10) /
      (p * (p + 1) * (p ^ 3 - 1)) else 0) 7 1 101 := by decide

private lemma cert_R_fin_hi :
    sumRange (fun p ↦ if p.Prime then ((factorLog primeLogTable p).2.2 * 10) /
      (p * (p + 1) * (p ^ 3 - 1)) + 1 else 0) 7 1 101 ≤ 205829358 := by decide

private lemma div10_le {a b : ℕ} {x : ℝ} (h1 : a ≤ b) (h2 : (b : ℝ) / 10000000000 ≤ x) :
    (a : ℝ) / 10000000000 ≤ x :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)) h2

private lemma le_div10 {a b : ℕ} {x : ℝ} (h1 : x ≤ (a : ℝ) / 10000000000) (h2 : a ≤ b) :
    x ≤ (b : ℝ) / 10000000000 :=
  h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num))

private lemma primePowerLogDefect_enclosure :
    (755366 / 1000000 : ℝ) < primePowerLogDefect ∧
      primePowerLogDefect < (755367 / 1000000 : ℝ) := by
  have hl151 :=
    log_ge_of_factorLog_ge (n := 151) (c := 5017275954) (by omega) (by omega) (by decide)
  have hl61 := log_ge_of_factorLog_ge (n := 61) (c := 4110872287) (by omega) (by omega) (by decide)
  have hl2 := log_ge_of_factorLog_ge (n := 2) (c := 693147130) (by omega) (by omega) (by decide)
  have hl7 := log_le_of_factorLog_le (n := 7) (c := 1945910322) (by omega) (by omega) (by decide)
  have hl43 := log_le_of_factorLog_le (n := 43) (c := 3761201181) (by omega) (by omega) (by decide)
  have hl11 := log_le_of_factorLog_le (n := 11) (c := 2397895543) (by omega) (by omega) (by decide)
  norm_num at hl151 hl61 hl2 hl7 hl43 hl11
  have hlog301_2 : Real.log (301 / 2) = Real.log 7 + Real.log 43 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (301 : ℝ) = 7 * 43 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hlog121_2 : Real.log (121 / 2) = 2 * Real.log 11 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (121 : ℝ) = 11 ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num
  have htL2 := tail_log_linear_bounds (a := 1) (b := 0) (k := 2) (M := 150)
    zero_le_one le_rfl le_rfl (by omega)
  have htL3 := tail_log_linear_bounds (a := 1) (b := 0) (k := 3) (M := 60)
    zero_le_one le_rfl (by omega) (by omega)
  have htZ3 := tail_log_linear_bounds (a := 0) (b := 1) (k := 3) (M := 60)
    le_rfl zero_le_one (by omega) (by omega)
  simp only [tailAntideriv] at htL2 htL3 htZ3; norm_num at htL2 htL3 htZ3
  set L2 := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ)
  set L3 := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (3 : ℕ)
  set Z3 := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 : ℕ)
  set R := ∑' p : Nat.Primes, Real.log (p : ℕ) /
    (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) ^ (3 : ℕ) - 1))
  have hL2_sp :
      L2 = (∑ n ∈ Finset.Icc (1 : ℕ) 150, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ)) +
        ∑' n : ℕ, Real.log ((n : ℝ) + 151) / ((n : ℝ) + 151) ^ (2 : ℕ) := by
    simpa [L2] using
      tsum_split_Icc (f := fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ))
        (by simp) (summable_log_div_pow (s := 2) le_rfl) 150
  have hL3_sp :
      L3 = (∑ n ∈ Finset.Icc (1 : ℕ) 60, Real.log (n : ℝ) / (n : ℝ) ^ (3 : ℕ)) +
        ∑' n : ℕ, Real.log ((n : ℝ) + 61) / ((n : ℝ) + 61) ^ (3 : ℕ) := by
    simpa [L3] using
      tsum_split_Icc (f := fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (3 : ℕ))
        (by simp) (summable_log_div_pow (s := 3) (by omega)) 60
  have hZ3_sp : Z3 = (∑ n ∈ Finset.Icc (1 : ℕ) 60, ((n : ℝ) ^ (3 : ℕ))⁻¹) +
      ∑' n : ℕ, (((n : ℝ) + 61) ^ (3 : ℕ))⁻¹ := by
    simpa [Z3, one_div] using
      tsum_split_Icc (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 : ℕ))
        (by simp) (Real.summable_one_div_nat_pow.mpr (by norm_num)) 60
  have hL2_b := sum_log_div_pow_bounds (M := 150) (s := 2) le_rfl
  have hL3_b := sum_log_div_pow_bounds (M := 60) (s := 3) (by omega)
  have hL2_f1 := div10_le cert_L2_fin_lo hL2_b.1; have hL2_f2 := le_div10 hL2_b.2 cert_L2_fin_hi
  have hL3_f1 := div10_le cert_L3_fin_lo hL3_b.1; have hL3_f2 := le_div10 hL3_b.2 cert_L3_fin_hi
  have hZ3_f1 := div10_le cert_Z3_fin_lo sum_Z3_fin_bounds.1
  have hZ3_f2 := le_div10 sum_Z3_fin_bounds.2 cert_Z3_fin_hi
  have hR_f1 := div10_le cert_R_fin_lo sum_R_fin_bounds.1
  have hR_f2 := le_div10 sum_R_fin_bounds.2 cert_R_fin_hi
  norm_num at hL2_f1 hL2_f2 hL3_f1 hL3_f2 hZ3_f1 hZ3_f2 hR_f1 hR_f2
  have hL2_lo : (9375479 / 10000000 : ℝ) ≤ L2 := by
    linarith only [hL2_sp, hL2_f1, htL2.1, hl151]
  have hL2_hi : L2 ≤ (9375485 / 10000000 : ℝ) := by
    linarith only [hL2_sp, hL2_f2, htL2.2, hlog301_2, hl7, hl43, hl2]
  have hL3_lo : (19812615 / 100000000 : ℝ) ≤ L3 := by
    linarith only [hL3_sp, hL3_f1, htL3.1, hl61]
  have hL3_hi : L3 ≤ (19812630 / 100000000 : ℝ) := by
    linarith only [hL3_sp, hL3_f2, htL3.2, hlog121_2, hl11, hl2]
  have hZ3_lo : (120205688 / 100000000 : ℝ) ≤ Z3 := by linarith only [hZ3_sp, hZ3_f1, htZ3.1]
  have hZ3_hi : Z3 ≤ (120205692 / 100000000 : ℝ) := by linarith only [hZ3_sp, hZ3_f2, htZ3.2]
  have hR_lo : (20582930 / 1000000000 : ℝ) ≤ R := by
    linarith only [hR_f1, residual_prime_bounds.1]
  have hR_hi : R ≤ (20582953 / 1000000000 : ℝ) := by
    linarith only [hR_f2, residual_prime_bounds.2]
  have hpi_lo : (314159265 / 100000000 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159266 / 100000000 : ℝ) := by linarith only [Real.pi_lt_d20]
  have hZ2_lo : (164493406 / 100000000 : ℝ) < Real.pi ^ 2 / 6 := by nlinarith only [hpi_lo]
  have hZ2_hi : Real.pi ^ 2 / 6 < (164493408 / 100000000 : ℝ) := by
    nlinarith only [hpi_lo, hpi_hi]
  have hQ2_lo : (56996077 / 100000000 : ℝ) < L2 / (Real.pi ^ 2 / 6) := by
    rw [lt_div_iff₀ (by linarith only [hZ2_lo])]; nlinarith only [hL2_lo, hZ2_hi]
  have hQ2_hi : L2 / (Real.pi ^ 2 / 6) < (56996120 / 100000000 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hZ2_lo])]; nlinarith only [hL2_hi, hZ2_lo]
  have hQ3_lo : (16482259 / 100000000 : ℝ) < L3 / Z3 := by
    rw [lt_div_iff₀ (by linarith only [hZ3_lo])]; nlinarith only [hL3_lo, hZ3_hi]
  have hQ3_hi : L3 / Z3 < (16482274 / 100000000 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hZ3_lo])]; nlinarith only [hL3_hi, hZ3_lo]
  rw [primePowerLogDefect_decomp]
  exact ⟨by linarith only [hQ2_lo, hQ3_lo, hR_lo], by linarith only [hQ2_hi, hQ3_hi, hR_hi]⟩

@[expose] public section

/-- Six-decimal lower bound `0.755366 < primePowerLogDefect`. -/
theorem primePowerLogDefect_gt : (755366 / 1000000 : ℝ) < primePowerLogDefect :=
  primePowerLogDefect_enclosure.1

/-- Six-decimal upper bound `primePowerLogDefect < 0.755367`. -/
theorem primePowerLogDefect_lt : primePowerLogDefect < (755367 / 1000000 : ℝ) :=
  primePowerLogDefect_enclosure.2

/-- Logarithmic upper bound `primePowerLogDefect < log (21284 / 10000)`. -/
theorem primePowerLogDefect_lt_log_21284 :
    primePowerLogDefect < Real.log (21284 / 10000 : ℝ) := by
  have hcert : (10000 : ℤ) * (Complex.fpS : ℤ) ≤
      (21284 : ℤ) * (Complex.expNegSplit 755367000 - 25) := by decide
  have hlog : (755367 / 1000000 : ℝ) ≤ Real.log (21284 / 10000 : ℝ) := by
    have h := le_log_of_expNegSplit_cert (y := (21284 / 10000 : ℝ)) (by norm_num) (n := 755367000)
      (by
        have hS_pos : (0 : ℝ) < (Complex.fpS : ℝ) := by norm_num [Complex.fpS_def]
        have hR : (10000 : ℝ) * (Complex.fpS : ℝ) ≤
            (21284 : ℝ) * ((Complex.expNegSplit 755367000 - 25 : ℤ) : ℝ) := by
          exact_mod_cast hcert
        rw [div_mul_div_comm, one_le_div (by positivity)]; linarith)
    norm_num [Complex.fpS_def] at h; linarith
  exact primePowerLogDefect_lt.trans_le hlog

end

end ArithmeticFunction
