module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`b` Digit Omission, Thin-Set Counting, and Congruence Obstructions

This module develops the foundational arithmetic and combinatorics of natural numbers omitting a
prescribed base-`b` digit under standard Lean axioms:
* **Base-`b` digit omission (`Nat.OmitsDigit`)**: canonical definition `d ∉ Nat.digits b n` without
  leading zeros, computable `DecidablePred` instance, trivial omission for `n = 0` and `b ≤ d`,
  recursive Euclidean characterization for `0 < n`, and uniform `b * q + r` characterizations for
  both `1 ≤ d` and `d = 0`;
* **Exact power-of-`b` counting**: bijective proofs that `#{0 ≤ n < b ^ k : OmitsDigit b d n}`
  equals `(b - 1) ^ k` when `1 ≤ d < b` (and `9 ^ k` in base `10`) and equals
  `∑ i ∈ Finset.range (k + 1), (b - 1) ^ i` when `d = 0`;
* **Thin-set power upper bound and decimal saving exponent**: global bound
  `#{0 ≤ n ≤ N : OmitsDigit b d n} ≤ (b - 1) * N ^ (Real.log (b - 1) / Real.log b)` for `2 ≤ b`,
  `1 ≤ d < b`, and `1 ≤ N`, together with the sharp two-sided enclosure
  `0.045 < 1 - Real.log 9 / Real.log 10 < 0.046`;
* **Base-`2` Mersenne characterization**: `OmitsDigit 2 1 n ↔ n = 0`, binary repunit
  characterization `OmitsDigit 2 0 n ↔ ∃ k, n = 2 ^ k - 1`, and prime specialization identifying
  primes omitting `0` in base `2` with Mersenne primes `2 ^ k - 1` (`2 ≤ k`);
* **Unconditional base cases and sharpness obstructions**: infinitude of primes omitting `d` when
  `2 ≤ b ≤ d`, the exact coprime proportion within each decimal digit-omission set,
  and finite prime sets under congruence or exhaustion obstructions (`b = 2, d = 1` gives `∅`;
  `b = 3, d = 1` forces `2 ∣ n` and gives `{2}`; omitting `{1, 3, 7, 9}` in base `10` gives
  `{2, 5}`).

## Main declarations

* `Nat.OmitsDigit`, `Nat.omitsDigit_def`, `Nat.omitsDigit_iff`, `Nat.instDecidablePredOmitsDigit`,
  `Nat.omitsDigit_zero`, `Nat.omitsDigit_of_base_le`, `Nat.omitsDigit_iff_mod_and_div`,
  `Nat.omitsDigit_mul_add_iff`, `Nat.omitsDigit_zero_mul_add_iff`,
  `Nat.not_omitsDigit_zero_mul_of_pos`, `Nat.omitsDigit_of_lt`, `Nat.omitsDigit_ofDigits_iff`.
* `Nat.card_filter_omitsDigit_range_pow`, `Nat.card_filter_omitsDigit_ten_range_pow`,
  `Nat.card_filter_omitsDigit_zero_range_pow`.
* `Nat.card_filter_omitsDigit_Iic_le_rpow`, `Nat.card_filter_omitsDigit_ten_Iic_le_rpow`,
  `Nat.decimal_missing_digit_exponent_bounds`.
* `Nat.omitsDigit_two_one_iff`, `Nat.digits_two_pow_sub_one`,
  `Nat.omitsDigit_two_zero_iff_exists_pow_sub_one`,
  `Nat.prime_and_omitsDigit_two_zero_iff_mersenne`.
* `Nat.count_omitsDigit_ten_mul`, `Nat.coprime_omitsDigit_ten_count_discrepancy`,
  `Nat.tendsto_coprime_omitsDigit_ten_proportion`.
* `Nat.infinite_primes_omitsDigit_of_base_le`, `Nat.infinite_coprime_ten_omitsDigit`.
* `Nat.setOf_prime_omitsDigit_two_one_eq_empty`, `Nat.finite_primes_omitsDigit_two_one`,
  `Nat.dvd_two_of_omitsDigit_three_one`, `Nat.setOf_prime_omitsDigit_three_one_eq_singleton`,
  `Nat.finite_primes_omitsDigit_three_one`, `Nat.setOf_prime_omitsAllCoprimeDecimalDigits_eq`,
  `Nat.finite_primes_omitsAllCoprimeDecimalDigits`.

## References

* James Maynard, *Primes with restricted digits*, Invent. Math. 217 (2019), 127–218,
  introduction, discussion after (1.1), DOI `10.1007/s00222-019-00865-6`.
* Kannan Soundararajan, *The work of James Maynard*, arXiv:2207.03463 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Base-`b` Digit Omission and Recursive Characterizations -/

/-- A natural number `n` *omits the digit `d` in base `b`* if `d` does not occur in its canonical
base-`b` digit expansion `Nat.digits b n` (without leading zeros). -/
def OmitsDigit (b d n : ℕ) : Prop :=
  d ∉ Nat.digits b n

/-- Definitional equality for `Nat.OmitsDigit`. -/
theorem omitsDigit_def (b d n : ℕ) : OmitsDigit b d n = (d ∉ Nat.digits b n) :=
  rfl

/-- Unfolding characterization of `Nat.OmitsDigit` in terms of `Nat.digits`. -/
@[simp low, grind =]
theorem omitsDigit_iff {b d n : ℕ} : OmitsDigit b d n ↔ d ∉ Nat.digits b n :=
  Iff.rfl

/-- Computable decidability of `Nat.OmitsDigit b d`. -/
instance instDecidablePredOmitsDigit (b d : ℕ) : DecidablePred (Nat.OmitsDigit b d) :=
  fun n ↦ inferInstanceAs (Decidable (d ∉ Nat.digits b n))

/-- The natural number `0` omits every digit `d` in every base `b`, since `Nat.digits b 0 = []`
(tagged `@[simp high]` so `simp` discharges `0` directly before unfolding via `omitsDigit_iff`). -/
@[simp high]
theorem omitsDigit_zero (b d : ℕ) : OmitsDigit b d 0 := by
  simp [OmitsDigit]

/-- Whenever `2 ≤ b` and `b ≤ d`, every natural number `n` omits `d` in base `b` because every
canonical base-`b` digit is strictly less than `b`. -/
theorem omitsDigit_of_base_le {b d : ℕ} (hb : 2 ≤ b) (hd : b ≤ d) (n : ℕ) : OmitsDigit b d n := by
  intro hmem
  exact absurd (Nat.digits_lt_base hb hmem) (not_lt_of_ge hd)

/-- Recursive Euclidean step for `Nat.OmitsDigit`: for `2 ≤ b` and `0 < n`, `n` omits `d` in base
`b` if and only if its least significant digit `n % b` differs from `d` and `n / b` omits `d`. -/
theorem omitsDigit_iff_mod_and_div {b d n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    OmitsDigit b d n ↔ n % b ≠ d ∧ OmitsDigit b d (n / b) := by
  rw [omitsDigit_iff, omitsDigit_iff, Nat.digits_of_two_le_of_pos hb hn, List.mem_cons, not_or,
    ne_comm]

/-- Uniform Euclidean step for nonzero digits `1 ≤ d`: for `2 ≤ b`, `q : ℕ`, and `r < b`,
`b * q + r` omits `d` in base `b` if and only if `r ≠ d` and `q` omits `d` (including at
`q = 0, r = 0` since `0 ≠ d`). -/
theorem omitsDigit_mul_add_iff {b d q r : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hr : r < b) :
    OmitsDigit b d (b * q + r) ↔ r ≠ d ∧ OmitsDigit b d q := by
  rcases eq_or_ne (b * q + r) 0 with hzero | hpos
  · obtain ⟨hbq, hr0⟩ := Nat.add_eq_zero_iff.mp hzero
    have hq : q = 0 := (mul_eq_zero.mp hbq).resolve_left (by omega)
    subst hq hr0
    simp only [mul_zero, add_zero, omitsDigit_zero, and_true, true_iff]
    exact Nat.ne_of_lt hd
  · rw [omitsDigit_iff_mod_and_div hb (Nat.pos_of_ne_zero hpos)]
    have hmod : (b * q + r) % b = r := by
      rw [mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (b * q + r) / b = q := by
      rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
    rw [hmod, hdiv]

/-- Euclidean step for omitting `0`: for `2 ≤ b`, `q : ℕ`, and `1 ≤ r < b`, `b * q + r` omits `0`
in base `b` if and only if `q` omits `0`. -/
theorem omitsDigit_zero_mul_add_iff {b q r : ℕ} (hb : 2 ≤ b) (hr0 : 1 ≤ r) (hrb : r < b) :
    OmitsDigit b 0 (b * q + r) ↔ OmitsDigit b 0 q := by
  have hpos : 0 < b * q + r := by omega
  rw [omitsDigit_iff_mod_and_div hb hpos]
  have hmod : (b * q + r) % b = r := by
    rw [mul_add_mod, Nat.mod_eq_of_lt hrb]
  have hdiv : (b * q + r) / b = q := by
    rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hrb, add_zero]
  rw [hmod, hdiv]
  exact ⟨And.right, fun hq ↦ ⟨by omega, hq⟩⟩

/-- Every positive multiple `b * q` (`2 ≤ b`, `0 < q`) has trailing base-`b` digit `0` and hence
fails to omit `0`. -/
theorem not_omitsDigit_zero_mul_of_pos {b q : ℕ} (hb : 2 ≤ b) (hq : 0 < q) :
    ¬ OmitsDigit b 0 (b * q) := by
  have hpos : 0 < b * q := Nat.mul_pos (by omega) hq
  rw [omitsDigit_iff_mod_and_div hb hpos, Nat.mul_mod_right]
  simp

/-- Any single-digit number `n < b` with `n ≠ d` omits `d` in base `b`. -/
theorem omitsDigit_of_lt {b d n : ℕ} (hn : n < b) (hnd : n ≠ d) : OmitsDigit b d n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact omitsDigit_zero b d
  · rw [omitsDigit_iff, Nat.digits_of_lt b n hn0 hn, List.mem_singleton]
    exact hnd.symm

/-- Digit omission for `Nat.ofDigits b L` on a canonical base-`b` digit list `L` reduces to list
non-membership `d ∉ L`. -/
theorem omitsDigit_ofDigits_iff {b d : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hL_lt : ∀ x ∈ L, x < b)
    (hL_last : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    OmitsDigit b d (Nat.ofDigits b L) ↔ d ∉ L := by
  rw [omitsDigit_iff, Nat.digits_ofDigits b hb L hL_lt hL_last]

/-! ### 2. Exact Power-of-`b` Counting Formulas -/

/-- For any base `b ≥ 2`, any nonzero digit `1 ≤ d < b`, and any `k : ℕ`, the number of integers
`n < b ^ k` omitting `d` in base `b` is `(b - 1) ^ k`. -/
theorem card_filter_omitsDigit_range_pow {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) :
    ((Finset.range (b ^ k)).filter (OmitsDigit b d)).card = (b - 1) ^ k := by
  induction k with
  | zero =>
    have hfilter : (Finset.range (b ^ 0)).filter (OmitsDigit b d) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ omitsDigit_zero b d⟩⟩
    rw [hfilter, Finset.card_singleton, pow_zero]
  | succ k ih =>
    let S := (Finset.range (b ^ k)).filter (OmitsDigit b d)
    let R := (Finset.range b).erase d
    have hbij : (S ×ˢ R).card = ((Finset.range (b ^ (k + 1))).filter (OmitsDigit b d)).card := by
      refine Finset.card_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hqS, hrR⟩ := Finset.mem_product.mp hp
        obtain ⟨hq_range, hq_omit⟩ := Finset.mem_filter.mp hqS
        have hq_lt : p.1 < b ^ k := Finset.mem_range.mp hq_range
        have hr_ne : p.2 ≠ d := Finset.ne_of_mem_erase hrR
        have hr_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hrR)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · calc
            b * p.1 + p.2 < b * p.1 + b := by omega
            _ = b * (p.1 + 1) := by ring
            _ ≤ b * b ^ k := Nat.mul_le_mul_left b hq_lt
            _ = b ^ (k + 1) := Nat.pow_succ'.symm
        · exact (omitsDigit_mul_add_iff hb hd0 hr_lt).mpr ⟨hr_ne, hq_omit⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hr₁ : p₁.2 < b :=
          Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₁).2)
        have hr₂ : p₂.2 < b :=
          Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₂).2)
        have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
        rw [mul_add_mod, Nat.mod_eq_of_lt hr₁, mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
        have hfst : p₁.1 = p₂.1 := by
          have hb_pos : 0 < b := by omega
          have hmul : b * p₁.1 = b * p₂.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hb_pos hmul
        exact Prod.ext hfst hmod
      · intro n hn
        obtain ⟨hn_range, hn_omit⟩ := Finset.mem_filter.mp hn
        have hn_lt : n < b ^ (k + 1) := Finset.mem_range.mp hn_range
        have hr_lt : n % b < b := Nat.mod_lt n (by omega)
        have hdiv_eq : b * (n / b) + n % b = n := Nat.div_add_mod n b
        have hn_omit' : OmitsDigit b d (b * (n / b) + n % b) := hdiv_eq.symm ▸ hn_omit
        obtain ⟨hr_ne, hq_omit⟩ := (omitsDigit_mul_add_iff hb hd0 hr_lt).mp hn_omit'
        have hq_lt : n / b < b ^ k := by
          refine Nat.div_lt_of_lt_mul ?_
          simpa only [pow_succ'] using hn_lt
        refine ⟨(n / b, n % b), Finset.mem_product.mpr ⟨?_, ?_⟩, hdiv_eq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_omit⟩
        · exact Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr hr_lt⟩
    have hR_card : R.card = b - 1 := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hdb), Finset.card_range]
    rw [← hbij, Finset.card_product, ih, hR_card, pow_succ]

/-- Decimal specialization of `Nat.card_filter_omitsDigit_range_pow`: for every nonzero decimal
digit `1 ≤ d < 10` and every `k : ℕ`, `9 ^ k` integers `n < 10 ^ k` omit `d` in base `10`. -/
theorem card_filter_omitsDigit_ten_range_pow {d : ℕ} (hd0 : 1 ≤ d) (hdb : d < 10) (k : ℕ) :
    ((Finset.range (10 ^ k)).filter (OmitsDigit 10 d)).card = 9 ^ k :=
  card_filter_omitsDigit_range_pow (by decide) hd0 hdb k

/-- For any base `b ≥ 2` and any `k : ℕ`, the number of integers `n < b ^ k` omitting `0` in their
canonical base-`b` expansion equals the geometric sum `∑ i ∈ Finset.range (k + 1), (b - 1) ^ i`. -/
theorem card_filter_omitsDigit_zero_range_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    ((Finset.range (b ^ k)).filter (OmitsDigit b 0)).card =
      ∑ i ∈ Finset.range (k + 1), (b - 1) ^ i := by
  induction k with
  | zero =>
    have hfilter : (Finset.range (b ^ 0)).filter (OmitsDigit b 0) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ omitsDigit_zero b 0⟩⟩
    rw [hfilter, Finset.card_singleton, Finset.range_one, Finset.sum_singleton, pow_zero]
  | succ k ih =>
    let T := (Finset.range (b ^ (k + 1))).filter (OmitsDigit b 0)
    let S := (Finset.range (b ^ k)).filter (OmitsDigit b 0)
    let R₀ := (Finset.range b).erase 0
    have h0T : 0 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), omitsDigit_zero b 0⟩
    have hbij : (S ×ˢ R₀).card = (T.erase 0).card := by
      refine Finset.card_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hqS, hrR⟩ := Finset.mem_product.mp hp
        obtain ⟨hq_range, hq_omit⟩ := Finset.mem_filter.mp hqS
        have hq_lt : p.1 < b ^ k := Finset.mem_range.mp hq_range
        have hr_ne : p.2 ≠ 0 := Finset.ne_of_mem_erase hrR
        have hr_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hrR)
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
        · calc
            b * p.1 + p.2 < b * p.1 + b := by omega
            _ = b * (p.1 + 1) := by ring
            _ ≤ b * b ^ k := Nat.mul_le_mul_left b hq_lt
            _ = b ^ (k + 1) := Nat.pow_succ'.symm
        · exact (omitsDigit_zero_mul_add_iff hb (by omega) hr_lt).mpr hq_omit
      · intro p₁ hp₁ p₂ hp₂ heq
        have hr₁ : p₁.2 < b :=
          Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₁).2)
        have hr₂ : p₂.2 < b :=
          Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₂).2)
        have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
        rw [mul_add_mod, Nat.mod_eq_of_lt hr₁, mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
        have hfst : p₁.1 = p₂.1 := by
          have hb_pos : 0 < b := by omega
          have hmul : b * p₁.1 = b * p₂.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hb_pos hmul
        exact Prod.ext hfst hmod
      · intro n hn
        have hn_ne : n ≠ 0 := Finset.ne_of_mem_erase hn
        obtain ⟨hn_range, hn_omit⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)
        have hn_lt : n < b ^ (k + 1) := Finset.mem_range.mp hn_range
        obtain ⟨hr_ne, hq_omit⟩ :=
          (omitsDigit_iff_mod_and_div hb (Nat.pos_of_ne_zero hn_ne)).mp hn_omit
        have hr_lt : n % b < b := Nat.mod_lt n (by omega)
        have hq_lt : n / b < b ^ k := by
          refine Nat.div_lt_of_lt_mul ?_
          simpa only [pow_succ'] using hn_lt
        refine ⟨(n / b, n % b), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod n b⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_omit⟩
        · exact Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr hr_lt⟩
    have hR₀_card : R₀.card = b - 1 := by
      dsimp only [R₀]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    have hT_card : T.card = (T.erase 0).card + 1 := (Finset.card_erase_add_one h0T).symm
    change T.card = ∑ i ∈ Finset.range (k + 1 + 1), (b - 1) ^ i
    rw [hT_card, ← hbij, Finset.card_product, ih, hR₀_card,
      Finset.sum_range_succ' (fun i ↦ (b - 1) ^ i) (k + 1), pow_zero]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul]

/-! ### 3. Thin-Set Power Upper Bound and Decimal Saving Exponent -/

/-- Global thin-set upper bound: for `2 ≤ b`, `1 ≤ d < b`, and `1 ≤ N`, the number of integers in
`[0, N]` omitting `d` in base `b` is at most `(b - 1) * N ^ (log (b - 1) / log b)`. -/
theorem card_filter_omitsDigit_Iic_le_rpow {b d N : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (hN : 1 ≤ N) :
    (((Finset.Iic N).filter (OmitsDigit b d)).card : ℝ) ≤
      ((b - 1 : ℕ) : ℝ) * (N : ℝ) ^ (Real.log ((b - 1 : ℕ) : ℝ) / Real.log (b : ℝ)) := by
  let k := Nat.log b N
  have hb1 : 1 < b := by omega
  have hN0 : N ≠ 0 := by omega
  have hpow_le : b ^ k ≤ N := Nat.pow_log_le_self b hN0
  have hlt_pow : N < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb1 N
  have hsub : (Finset.Iic N).filter (OmitsDigit b d) ⊆
      (Finset.range (b ^ (k + 1))).filter (OmitsDigit b d) := by
    intro n hn
    obtain ⟨hn_le, hn_omit⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_Iic.mp hn_le).trans_lt hlt_pow), hn_omit⟩
  have hcard_nat : ((Finset.Iic N).filter (OmitsDigit b d)).card ≤ (b - 1) * (b - 1) ^ k := by
    calc
      ((Finset.Iic N).filter (OmitsDigit b d)).card
        ≤ ((Finset.range (b ^ (k + 1))).filter (OmitsDigit b d)).card := Finset.card_le_card hsub
      _ = (b - 1) ^ (k + 1) := card_filter_omitsDigit_range_pow hb hd0 hdb (k + 1)
      _ = (b - 1) * (b - 1) ^ k := Nat.pow_succ'
  have hcard_real : (((Finset.Iic N).filter (OmitsDigit b d)).card : ℝ) ≤
      ((b - 1 : ℕ) : ℝ) * (((b - 1 : ℕ) : ℝ) ^ k) := by
    exact_mod_cast hcard_nat
  refine hcard_real.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (b - 1)))
  have hb_sub_one_ge : 1 ≤ b - 1 := by omega
  have hb_sub_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hb_sub_one_ge
  have hb_sub_ge_one : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hb_sub_one_ge
  have hb_gt_one : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt_one
  have hlog_sub_nonneg : 0 ≤ Real.log ((b - 1 : ℕ) : ℝ) := Real.log_nonneg hb_sub_ge_one
  let α : ℝ := Real.log ((b - 1 : ℕ) : ℝ) / Real.log (b : ℝ)
  have hα_nonneg : 0 ≤ α := div_nonneg hlog_sub_nonneg hlog_b_pos.le
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hb_pos k
  have hpow_eq : (((b - 1 : ℕ) : ℝ) ^ k) = ((b : ℝ) ^ k) ^ α := by
    rw [← Real.rpow_natCast ((b - 1 : ℕ) : ℝ) k, Real.rpow_def_of_pos hb_sub_pos,
      Real.rpow_def_of_pos hbk_pos, Real.log_pow]
    congr 1
    dsimp only [α]
    have hlog_ne : Real.log (b : ℝ) ≠ 0 := hlog_b_pos.ne'
    field_simp [hlog_ne]
  have hbk_le_N : (b : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hpow_le
  rw [hpow_eq]
  exact Real.rpow_le_rpow hbk_pos.le hbk_le_N hα_nonneg

/-- Decimal specialization of `Nat.card_filter_omitsDigit_Iic_le_rpow`: for `1 ≤ d < 10` and
`1 ≤ N`, at most `9 * N ^ (log 9 / log 10)` integers in `[0, N]` omit `d` in base `10`. -/
theorem card_filter_omitsDigit_ten_Iic_le_rpow {d N : ℕ} (hd0 : 1 ≤ d) (hdb : d < 10)
    (hN : 1 ≤ N) :
    (((Finset.Iic N).filter (OmitsDigit 10 d)).card : ℝ) ≤
      9 * (N : ℝ) ^ (Real.log 9 / Real.log 10) := by
  simpa using card_filter_omitsDigit_Iic_le_rpow (b := 10) (by decide) hd0 hdb hN

/-- Explicit two-sided bounds on the decimal missing-digit saving exponent:
`0.045 < 1 - Real.log 9 / Real.log 10 < 0.046` (proved via `9 ^ 22 < 10 ^ 21` and
`10 ^ 83 < 9 ^ 87`). -/
theorem decimal_missing_digit_exponent_bounds :
    (0.045 : ℝ) < 1 - Real.log 9 / Real.log 10 ∧ 1 - Real.log 9 / Real.log 10 < 0.046 := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpow1 : (9 : ℝ) ^ 22 < (10 : ℝ) ^ 21 := by norm_num
  have hlog1 : 22 * Real.log 9 < 21 * Real.log 10 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow1
  have hpow2 : (10 : ℝ) ^ 83 < (9 : ℝ) ^ 87 := by norm_num
  have hlog2 : 83 * Real.log 10 < 87 * Real.log 9 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow2
  constructor
  · have hdiv1 : Real.log 9 / Real.log 10 < 0.955 :=
      (div_lt_iff₀ hlog10).mpr (by linarith)
    linarith
  · have hdiv2 : 0.954 < Real.log 9 / Real.log 10 :=
      (lt_div_iff₀ hlog10).mpr (by linarith)
    linarith

/-! ### 4. Base-`2` Characterizations and Mersenne Primes -/

/-- In base `2`, a natural number omits the digit `1` if and only if it equals `0`. -/
theorem omitsDigit_two_one_iff {n : ℕ} : OmitsDigit 2 1 n ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hmem : (Nat.digits 2 n).getLast hne ∈ Nat.digits 2 n := List.getLast_mem hne
    have hlt : (Nat.digits 2 n).getLast hne < 2 := Nat.digits_lt_base (by decide) hmem
    have hnz : (Nat.digits 2 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hn
    have heq1 : (Nat.digits 2 n).getLast hne = 1 := by omega
    exact h (heq1 ▸ hmem)
  · rintro rfl
    exact omitsDigit_zero 2 1

private lemma ofDigits_two_replicate_one (k : ℕ) :
    Nat.ofDigits 2 (List.replicate k 1) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- For every `k : ℕ`, the canonical binary expansion of `2 ^ k - 1` consists of `k` ones. -/
theorem digits_two_pow_sub_one (k : ℕ) :
    Nat.digits 2 (2 ^ k - 1) = List.replicate k 1 := by
  rw [← ofDigits_two_replicate_one k]
  refine Nat.digits_ofDigits 2 (by decide) (List.replicate k 1) ?_ ?_
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
    decide
  · intro hne
    rw [List.eq_of_mem_replicate (List.getLast_mem hne)]
    decide

/-- In base `2`, a natural number omits `0` if and only if it has the Mersenne form `2 ^ k - 1` for
some `k : ℕ`. -/
theorem omitsDigit_two_zero_iff_exists_pow_sub_one {n : ℕ} :
    OmitsDigit 2 0 n ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  refine ⟨fun h ↦ ⟨(Nat.digits 2 n).length, ?_⟩, ?_⟩
  · have hrep : Nat.digits 2 n = List.replicate (Nat.digits 2 n).length 1 := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
      have hlt : x < 2 := Nat.digits_lt_base (by decide) hx
      have hne0 : x ≠ 0 := fun hx0 ↦ h (hx0 ▸ hx)
      omega
    calc
      n = Nat.ofDigits 2 (Nat.digits 2 n) := (Nat.ofDigits_digits 2 n).symm
      _ = Nat.ofDigits 2 (List.replicate (Nat.digits 2 n).length 1) :=
        congrArg (Nat.ofDigits 2) hrep
      _ = 2 ^ (Nat.digits 2 n).length - 1 := ofDigits_two_replicate_one _
  · rintro ⟨k, rfl⟩
    rw [omitsDigit_iff, digits_two_pow_sub_one]
    intro hmem
    exact absurd (List.eq_of_mem_replicate hmem) (by decide)

/-- A prime `p` omits `0` in base `2` if and only if `p` is a Mersenne prime `2 ^ k - 1` with
`2 ≤ k`. -/
theorem prime_and_omitsDigit_two_zero_iff_mersenne {p : ℕ} :
    p.Prime ∧ OmitsDigit 2 0 p ↔ p.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ p = 2 ^ k - 1 := by
  refine ⟨fun ⟨hp, homit⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, k, _, hk_eq⟩ ↦ ⟨hp, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := omitsDigit_two_zero_iff_exists_pow_sub_one.mp homit
    have hp2 : 2 ≤ 2 ^ k - 1 := hp.two_le
    refine ⟨k, ?_, rfl⟩
    rcases k with _ | _ | k
    · norm_num at hp2
    · norm_num at hp2
    · omega
  · exact omitsDigit_two_zero_iff_exists_pow_sub_one.mpr ⟨k, hk_eq⟩

/-! ### 5. Unconditional Base Cases under standard Lean axioms -/

/-- Unconditional trivial-digit base case: whenever `2 ≤ b` and `b ≤ d`, the set of primes omitting
`d` in base `b` equals the set of all primes and is therefore infinite. -/
theorem infinite_primes_omitsDigit_of_base_le {b d : ℕ} (hb : 2 ≤ b) (hd : b ≤ d) :
    {p : ℕ | p.Prime ∧ OmitsDigit b d p}.Infinite := by
  have heq : {p : ℕ | p.Prime ∧ OmitsDigit b d p} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ ↦ omitsDigit_of_base_le hb hd p
  rw [heq]
  exact Nat.infinite_setOfPred_prime

private lemma count_congr_lt {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {n : ℕ}
    (h : ∀ r < n, P r ↔ Q r) : count P n = count Q n := by
  simp only [count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ h i (Finset.mem_range.mp hi))

private lemma omitsDigit_ten_append {d q r : ℕ} (hq : 0 < q) (hr : r < 10) :
    OmitsDigit 10 d (10 * q + r) ↔ r ≠ d ∧ OmitsDigit 10 d q := by
  rw [omitsDigit_iff_mod_and_div (by decide) (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, add_zero]

private lemma count_decimal_block {P : ℕ → Prop} [DecidablePred P] {d q : ℕ}
    (hP : ∀ r < 10, P (10 * q + r) ↔ P r) (hq : 0 < q) :
    count (fun r ↦ P (10 * q + r) ∧ OmitsDigit 10 d (10 * q + r)) 10 =
      if OmitsDigit 10 d q then count (fun r ↦ P r ∧ r ≠ d) 10 else 0 := by
  by_cases h : OmitsDigit 10 d q
  · simp only [h, ite_true]
    apply count_congr_lt
    intro r hr
    rw [hP r hr, omitsDigit_ten_append hq hr]
    simp [h]
  · simp only [h, ite_false]
    rw [count_iff_forall_not]
    intro r hr
    rw [omitsDigit_ten_append hq hr]
    simp [h]

private abbrev unitTails (d : ℕ) : ℕ := if d.Coprime 10 then 3 else 4

private theorem decimal_unitTails {d : ℕ} (hd : d < 10) :
    count (fun r ↦ r.Coprime 10 ∧ r ≠ d) 10 = unitTails d :=
  (by decide : ∀ j : Fin 10,
    count (fun r : ℕ ↦ r.Coprime 10 ∧ r ≠ (j : ℕ)) 10 = unitTails j) ⟨d, hd⟩

private theorem decimal_tails {d : ℕ} (hd : d < 10) :
    count (fun r : ℕ ↦ True ∧ r ≠ d) 10 = 9 :=
  (by decide : ∀ j : Fin 10, count (fun r : ℕ ↦ True ∧ r ≠ (j : ℕ)) 10 = 9) ⟨d, hd⟩

/-- Exact counts at a multiple of ten. Nine terminal digits are allowed. Three are units
when the omitted digit is coprime to ten, and four otherwise. For `d = 0` the extra one counts
zero itself, whose canonical expansion is empty: there are ten admissible numbers below ten. -/
theorem count_omitsDigit_ten_mul {d : ℕ} (hd : d < 10) (q : ℕ) :
    count (OmitsDigit 10 d) (10 * (q + 1)) =
        9 * count (OmitsDigit 10 d) (q + 1) + (if d = 0 then 1 else 0) ∧
      count (fun n ↦ n.Coprime 10 ∧ OmitsDigit 10 d n) (10 * (q + 1)) =
        (if d.Coprime 10 then 3 else 4) * count (OmitsDigit 10 d) (q + 1) := by
  induction q with
  | zero =>
    exact (by decide : ∀ j : Fin 10,
      count (OmitsDigit 10 j) 10 = 9 * count (OmitsDigit 10 j) 1 + (if (j : ℕ) = 0 then 1 else 0) ∧
      count (fun n ↦ n.Coprime 10 ∧ OmitsDigit 10 j n) 10 =
        unitTails j * count (OmitsDigit 10 j) 1) ⟨d, hd⟩
  | succ q ih =>
    have hq : 0 < q + 1 := Nat.succ_pos _
    have ha := count_decimal_block (P := fun _ ↦ True) (d := d) (fun _ _ ↦ Iff.rfl) hq
    simp only [true_and] at ha
    have he : count (fun r : ℕ ↦ r ≠ d) 10 = 9 := by simpa only [true_and] using decimal_tails hd
    rw [he] at ha
    have hc := count_decimal_block (P := fun n ↦ n.Coprime 10) (d := d)
      (fun r _ ↦ by rw [Nat.add_comm (10 * _) r, Nat.coprime_add_mul_left_left]) hq
    rw [decimal_unitTails hd] at hc
    rw [Nat.mul_succ, count_add _ (10 * (q + 1)) 10, count_add _ (10 * (q + 1)) 10,
      ih.1, ih.2, ha, hc, count_succ _ (q + 1)]
    split_ifs <;> simp_all [unitTails, Nat.mul_add, add_comm, add_left_comm]

/-- Uniform discrepancy between nine times the coprime count and the allowed-tail count
times the count of digit-omitting integers, at an arbitrary cutoff. This finite-error form of the
coprimality proportion following (1.1) in Maynard's *Primes with restricted digits*
does not use the theorem about primes. -/
theorem coprime_omitsDigit_ten_count_discrepancy {d : ℕ} (hd : d < 10) (X : ℕ) :
    let a := count (OmitsDigit 10 d) X
    let c := count (fun n ↦ n.Coprime 10 ∧ OmitsDigit 10 d n) X
    let u := if d.Coprime 10 then 3 else 4
    9 * c ≤ u * a + 81 ∧ u * a ≤ 9 * c + 81 := by
  dsimp only
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 10 ∧ X = 10 * q + r :=
    ⟨X / 10, X % 10, Nat.mod_lt _ (by decide), (Nat.div_add_mod X 10).symm⟩
  let P := fun n : ℕ ↦ n.Coprime 10 ∧ OmitsDigit 10 d n
  change 9 * count P _ ≤ _ ∧ _ ≤ 9 * count P _ + _
  have hC := count_le (fun k ↦ P (10 * q + k)) (n := r)
  have hA := count_le (fun k ↦ OmitsDigit 10 d (10 * q + k)) (n := r)
  rw [count_add P, count_add (OmitsDigit 10 d)]
  cases q with
  | zero =>
    simp only [Nat.mul_zero, count_zero, Nat.zero_add] at *
    split_ifs <;> omega
  | succ q =>
    obtain ⟨ha, hc⟩ := count_omitsDigit_ten_mul hd q
    change count P (10 * (q + 1)) = _ at hc
    rw [ha, hc]
    split_ifs <;> omega

private theorem pow_le_count_omitsDigit_ten {d : ℕ} (hd : d < 10) (k : ℕ) :
    9 ^ k ≤ count (OmitsDigit 10 d) (10 ^ k) := by
  rw [count_eq_card_filter_range]
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · rw [card_filter_omitsDigit_zero_range_pow (by decide)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
  · rw [card_filter_omitsDigit_range_pow (by decide) hpos hd]

/-- The limiting proportion of integers coprime to ten among the integers omitting a
fixed decimal digit: one third when the omitted digit is coprime to ten, and four ninths
otherwise. This is the proportion following equation (1.1) of Maynard, not the conjectured
asymptotic for the number of primes in (1.1). The denominator counts digit-omitting integers,
not all integers. Including zero (empty canonical expansion) changes at most one term. -/
theorem tendsto_coprime_omitsDigit_ten_proportion {d : ℕ} (hd : d < 10) :
    Filter.Tendsto (fun X : ℕ ↦
      (count (fun n ↦ n.Coprime 10 ∧ OmitsDigit 10 d n) X : ℝ) /
        (count (OmitsDigit 10 d) X : ℝ)) Filter.atTop
      (nhds (((if d.Coprime 10 then 3 else 4 : ℕ) : ℝ) / 9)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (9 / ε)
  have hk' := (div_lt_iff₀ hε).mp hk
  refine ⟨10 ^ k, fun X hX ↦ ?_⟩
  let a := count (OmitsDigit 10 d) X
  let c := count (fun n ↦ n.Coprime 10 ∧ OmitsDigit 10 d n) X
  let u : ℕ := if d.Coprime 10 then 3 else 4
  have haN : k < a := (Nat.lt_pow_self (by decide : 1 < 9)).trans_le
    ((pow_le_count_omitsDigit_ten hd k).trans (count_monotone _ hX))
  have haR : (k : ℝ) < a := by exact_mod_cast haN
  have ha : 0 < (a : ℝ) := (Nat.cast_nonneg k).trans_lt haR
  obtain ⟨hl, hr⟩ := coprime_omitsDigit_ten_count_discrepancy hd X
  have hl' : 9 * (c : ℝ) ≤ (u : ℝ) * a + 81 := by exact_mod_cast hl
  have hr' : (u : ℝ) * a ≤ 9 * (c : ℝ) + 81 := by exact_mod_cast hr
  rw [Real.dist_eq]
  change |(c : ℝ) / a - (u : ℝ) / 9| < ε
  rw [div_sub_div _ _ ha.ne' (by norm_num), abs_div, abs_of_pos (mul_pos ha (by norm_num)),
    div_lt_iff₀ (mul_pos ha (by norm_num)), abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right haR.le hε.le]

/-- For every decimal digit `d < 10`, infinitely many natural numbers coprime to ten omit `d`. -/
theorem infinite_coprime_ten_omitsDigit {d : ℕ} (hd : d < 10) :
    {n : ℕ | n.Coprime 10 ∧ OmitsDigit 10 d n}.Infinite := by
  intro hf
  let k := hf.toFinset.card
  have hk : k < 9 ^ k := Nat.lt_pow_self (by decide)
  have hpow := pow_le_count_omitsDigit_ten hd k
  obtain ⟨q, hq⟩ : ∃ q, 10 ^ k = q + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hfin := count_le_card (p := fun n : ℕ ↦ n.Coprime 10 ∧ OmitsDigit 10 d n) hf
    (10 * (q + 1))
  rw [(count_omitsDigit_ten_mul hd q).2, ← hq] at hfin
  change _ ≤ k at hfin
  split_ifs at hfin <;> omega

/-! ### 6. Hypothesis-Sharpness Counterexamples and Congruence Obstructions -/

/-- Sharpness obstruction at `b = 2, d = 1`: no prime omits the digit `1` in base `2`. -/
theorem setOf_prime_omitsDigit_two_one_eq_empty :
    {p : ℕ | p.Prime ∧ OmitsDigit 2 1 p} = ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, omitsDigit_two_one_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hp rfl
  exact Nat.not_prime_zero hp

/-- In particular, `{p | p.Prime ∧ OmitsDigit 2 1 p}` is finite. -/
theorem finite_primes_omitsDigit_two_one :
    {p : ℕ | p.Prime ∧ OmitsDigit 2 1 p}.Finite := by
  rw [setOf_prime_omitsDigit_two_one_eq_empty]
  exact Set.finite_empty

/-- Parity obstruction at `b = 3, d = 1`: every natural number omitting `1` in base `3` has only
even ternary digits `{0, 2}` and is therefore divisible by `2`. -/
theorem dvd_two_of_omitsDigit_three_one {n : ℕ} (hn : OmitsDigit 3 1 n) : 2 ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero 2
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨hmod, hdiv⟩ := (omitsDigit_iff_mod_and_div (by decide) hn_pos).mp hn
      obtain ⟨k, hk⟩ := ih (n / 3) (Nat.div_lt_self hn_pos (by decide)) hdiv
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hdiv_eq : n % 3 + 3 * (n / 3) = n := Nat.mod_add_div n 3
      refine ⟨n % 3 / 2 + 3 * k, ?_⟩
      omega

/-- Sharpness obstruction at `b = 3, d = 1`: `2` is the unique prime omitting `1` in base `3`. -/
theorem setOf_prime_omitsDigit_three_one_eq_singleton :
    {p : ℕ | p.Prime ∧ OmitsDigit 3 1 p} = {2} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, homit⟩ ↦ ?_, ?_⟩
  · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (dvd_two_of_omitsDigit_three_one homit)).symm
  · rintro rfl
    exact ⟨Nat.prime_two, by decide⟩

/-- Consequently, `{p | p.Prime ∧ OmitsDigit 3 1 p}` is finite (refuting naive extension of
single-digit prime infinitude to arbitrary bases `b ≥ 3`). -/
theorem finite_primes_omitsDigit_three_one :
    {p : ℕ | p.Prime ∧ OmitsDigit 3 1 p}.Finite := by
  rw [setOf_prime_omitsDigit_three_one_eq_singleton]
  exact Set.finite_singleton 2

/-- Sharpness obstruction for multi-digit omission in base `10`: the primes omitting all four
coprime decimal digits `{1, 3, 7, 9}` are precisely `{2, 5}`. -/
theorem setOf_prime_omitsAllCoprimeDecimalDigits_eq :
    {p : ℕ | p.Prime ∧ ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), OmitsDigit 10 d p} = {2, 5} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, homit⟩ ↦ ?_, ?_⟩
  · have h1 : p % 10 ≠ 1 :=
      ((omitsDigit_iff_mod_and_div (by decide) hp.pos).mp (homit 1 (by decide))).1
    have h3 : p % 10 ≠ 3 :=
      ((omitsDigit_iff_mod_and_div (by decide) hp.pos).mp (homit 3 (by decide))).1
    have h7 : p % 10 ≠ 7 :=
      ((omitsDigit_iff_mod_and_div (by decide) hp.pos).mp (homit 7 (by decide))).1
    have h9 : p % 10 ≠ 9 :=
      ((omitsDigit_iff_mod_and_div (by decide) hp.pos).mp (homit 9 (by decide))).1
    have hlt : p % 10 < 10 := Nat.mod_lt p (by decide)
    have hdiv_eq : p % 10 + 10 * (p / 10) = p := Nat.mod_add_div p 10
    rcases eq_or_ne (p % 10) 5 with hr5 | hr_ne5
    · have hdvd5 : 5 ∣ p := ⟨2 * (p / 10) + 1, by omega⟩
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd5).symm)
    · have hdvd2 : 2 ∣ p := ⟨p % 10 / 2 + 5 * (p / 10), by omega⟩
      exact Or.inl (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd2).symm)
  · rintro (rfl | rfl) <;> decide

/-- Consequently, omitting all four coprime decimal digits `{1, 3, 7, 9}` leaves only finitely many
primes. -/
theorem finite_primes_omitsAllCoprimeDecimalDigits :
    {p : ℕ | p.Prime ∧ ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), OmitsDigit 10 d p}.Finite := by
  rw [setOf_prime_omitsAllCoprimeDecimalDigits_eq]
  exact (Set.finite_singleton 5).insert 2

end Nat
