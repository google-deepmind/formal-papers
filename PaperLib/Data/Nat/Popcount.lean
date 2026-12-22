module

public import Mathlib.Data.Nat.Multiplicity
public import TauCeti.Data.Nat.Bit.Indices

import Batteries.Data.Nat.Bitwise
import PaperLib.Data.Nat.RadixCarry
import TauCeti.Data.Nat.Choose.Digits
import TauCeti.Data.Nat.Digits

/-!
# Binary Set Codes, Hamming Weight, and Glaisher's Odd-Binomial Theorem

Every natural number `n : ℕ` corresponds via `Finset.equivBitIndices : ℕ ≃ Finset ℕ` to its finite
set of `1`-bit indices, with inverse `s ↦ ∑ i ∈ s, 2 ^ i`. Extending `TauCeti.Data.Nat.Bit.Indices`
(which decodes bitwise inclusive-or, conjunction, and difference to finite-set union, intersection,
and set difference), this module completes the binary set-code dictionary with symmetric difference,
establishes the unconditional carry-splitting identities relating integer addition to bitwise
operations, develops the binary Hamming weight `Nat.popcount` together with Legendre's `2`-adic
factorial identity, Kummer's binary binomial valuation formula, and Glaisher's theorem counting odd
binomial coefficients in row `n` of Pascal's triangle, and formalizes the binary Hamming metric
`Nat.bitHammingDist` alongside the evil/odious Thue–Morse parity partition on dyadic intervals.

## Main declarations

* `Finset.equivBitIndices_xor`, `Finset.equivBitIndices_two_pow_sub_one`: bitwise exclusive-or
  decodes under `Finset.equivBitIndices` to finite-set symmetric difference `symmDiff`, and
  `2 ^ k - 1` decodes to `Finset.range k`.
* `Nat.lor_add_land`, `Nat.xor_add_land`, `Nat.xor_add_two_mul_land`: unconditional identities
  `(m ||| n) + (m &&& n) = m + n`, `(m ^^^ n) + (m &&& n) = m ||| n`, and
  `(m ^^^ n) + 2 * (m &&& n) = m + n`.
* `Nat.land_eq_zero_tfae`, `Nat.disjoint_equivBitIndices_iff`, `Nat.add_eq_lor_iff`,
  `Nat.add_eq_xor_iff`: four-way equivalence between `m &&& n = 0`, disjoint binary supports,
  `m + n = m ||| n`, and `m + n = m ^^^ n`.
* `Nat.popcount`: binary Hamming weight `(Finset.equivBitIndices n).card`, with list-length,
  base-`2` digit-sum (`popcount_eq_sum_digits_two`), and bounded-filter representations, binary
  recurrences, power-of-two characterization `popcount_eq_one_iff`, logarithmic upper bound
  `popcount_le_log_succ`, and ones'-complement duality `popcount_two_pow_sub_one_sub`.
* `Nat.popcount_lor_add_popcount_land`, `Nat.popcount_xor_add_two_mul_popcount_land`,
  `Nat.popcount_ldiff_add_popcount_land`: modular valuation and set-difference laws for `popcount`.
* `Nat.factorization_factorial_two_add_popcount`, `Nat.multiplicity_two_factorial_add_popcount`,
  `Nat.popcount_add_add_factorization_choose_two`, `Nat.popcount_add_add_multiplicity_two_choose`:
  Legendre's `2`-adic factorial formula and Kummer's binary carry-deficit identity.
* `Nat.popcount_add_eq_tfae`, `Nat.card_filter_odd_choose`, `Nat.card_filter_not_two_dvd_choose`:
  subadditivity equality characterization and Glaisher's theorem counting odd binomial coefficients
  in row `n` of Pascal's triangle as `2 ^ n.popcount`.
* `Nat.bitHammingDist`, `Nat.IsEvil`, `Nat.IsOdious`, `Nat.card_filter_isEvil_range_two_pow`,
  `Nat.card_filter_isOdious_range_two_pow`: exclusive-or invariant binary Hamming metric and exact
  `2 ^ (k - 1)` Thue–Morse parity equidistribution on `Finset.range (2 ^ k)` for `1 ≤ k`.
-/

public section

namespace Finset

/-- Bitwise exclusive-or decodes under `Finset.equivBitIndices` to finite-set symmetric
difference. -/
theorem equivBitIndices_xor (m n : ℕ) :
    equivBitIndices (m ^^^ n) = symmDiff (equivBitIndices m) (equivBitIndices n) := by
  ext x
  simp only [equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_xor,
    mem_symmDiff]
  cases m.testBit x <;> cases n.testBit x <;> simp

/-- The binary support of `2 ^ k - 1` is `Finset.range k`. -/
@[grind =]
theorem equivBitIndices_two_pow_sub_one (k : ℕ) :
    equivBitIndices (2 ^ k - 1) = range k := by
  ext i
  simp [Nat.testBit_two_pow_sub_one]

end Finset

namespace Nat

/-! ### Bitwise addition splitting and carry-free characterization -/

/-- Integer addition splits across bitwise inclusive-or and bitwise conjunction:
`(m ||| n) + (m &&& n) = m + n`. -/
theorem lor_add_land (m n : ℕ) : (m ||| n) + (m &&& n) = m + n := by
  calc
    (m ||| n) + (m &&& n)
      = Finset.equivBitIndices.symm (Finset.equivBitIndices (m ||| n)) +
          Finset.equivBitIndices.symm (Finset.equivBitIndices (m &&& n)) := by simp
    _ = (∑ i ∈ Finset.equivBitIndices m ∪ Finset.equivBitIndices n, 2 ^ i) +
          (∑ i ∈ Finset.equivBitIndices m ∩ Finset.equivBitIndices n, 2 ^ i) := by
        rw [Finset.equivBitIndices_lor, Finset.equivBitIndices_land]
        rfl
    _ = (∑ i ∈ Finset.equivBitIndices m, 2 ^ i) +
          (∑ i ∈ Finset.equivBitIndices n, 2 ^ i) := Finset.sum_union_inter
    _ = Finset.equivBitIndices.symm (Finset.equivBitIndices m) +
          Finset.equivBitIndices.symm (Finset.equivBitIndices n) := rfl
    _ = m + n := by simp

/-- Bitwise inclusive-or splits as the sum of bitwise exclusive-or and bitwise conjunction:
`(m ^^^ n) + (m &&& n) = m ||| n`. -/
theorem xor_add_land (m n : ℕ) : (m ^^^ n) + (m &&& n) = m ||| n := by
  have hdisj : Disjoint (symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n))
      (Finset.equivBitIndices m ∩ Finset.equivBitIndices n) :=
    disjoint_symmDiff_inf _ _
  have hunion : symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n) ∪
      (Finset.equivBitIndices m ∩ Finset.equivBitIndices n) =
      Finset.equivBitIndices m ∪ Finset.equivBitIndices n :=
    symmDiff_sup_inf (Finset.equivBitIndices m) (Finset.equivBitIndices n)
  calc
    (m ^^^ n) + (m &&& n)
      = Finset.equivBitIndices.symm (Finset.equivBitIndices (m ^^^ n)) +
          Finset.equivBitIndices.symm (Finset.equivBitIndices (m &&& n)) := by simp
    _ = (∑ i ∈ symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n), 2 ^ i) +
          (∑ i ∈ Finset.equivBitIndices m ∩ Finset.equivBitIndices n, 2 ^ i) := by
        rw [Finset.equivBitIndices_xor, Finset.equivBitIndices_land]
        rfl
    _ = ∑ i ∈ Finset.equivBitIndices m ∪ Finset.equivBitIndices n, 2 ^ i := by
        rw [← Finset.sum_union hdisj, hunion]
    _ = Finset.equivBitIndices.symm (Finset.equivBitIndices (m ||| n)) := by
        rw [Finset.equivBitIndices_lor]
        rfl
    _ = m ||| n := by simp

/-- Integer addition decomposes into bitwise exclusive-or plus twice bitwise conjunction:
`(m ^^^ n) + 2 * (m &&& n) = m + n`. -/
theorem xor_add_two_mul_land (m n : ℕ) : (m ^^^ n) + 2 * (m &&& n) = m + n := by
  calc
    (m ^^^ n) + 2 * (m &&& n) = ((m ^^^ n) + (m &&& n)) + (m &&& n) := by ring
    _ = (m ||| n) + (m &&& n) := by rw [xor_add_land]
    _ = m + n := lor_add_land m n

/-- Binary supports of `m` and `n` are disjoint if and only if `m &&& n = 0`. -/
theorem disjoint_equivBitIndices_iff {m n : ℕ} :
    Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices n) ↔ m &&& n = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.equivBitIndices_land]
  have h0 : (∅ : Finset ℕ) = Finset.equivBitIndices 0 := by simp
  rw [h0, Finset.equivBitIndices.injective.eq_iff]

/-- Integer addition agrees with bitwise inclusive-or if and only if `m &&& n = 0`. -/
theorem add_eq_lor_iff {m n : ℕ} : m + n = m ||| n ↔ m &&& n = 0 := by
  have h := lor_add_land m n
  omega

/-- Integer addition agrees with bitwise exclusive-or if and only if `m &&& n = 0`. -/
theorem add_eq_xor_iff {m n : ℕ} : m + n = m ^^^ n ↔ m &&& n = 0 := by
  have h := xor_add_two_mul_land m n
  omega

/-- Four-way equivalence characterizing carry-free binary addition of `m` and `n`:
`m &&& n = 0`, disjointness of binary supports, `m + n = m ||| n`, and `m + n = m ^^^ n`. -/
theorem land_eq_zero_tfae (m n : ℕ) :
    List.TFAE [m &&& n = 0,
      Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices n),
      m + n = m ||| n,
      m + n = m ^^^ n] := by
  tfae_have 2 ↔ 1 := disjoint_equivBitIndices_iff
  tfae_have 3 ↔ 1 := add_eq_lor_iff
  tfae_have 4 ↔ 1 := add_eq_xor_iff
  tfae_finish

/-! ### Binary Hamming weight (`popcount`) and ones'-complement duality -/

/-- The binary Hamming weight (population count) of a natural number `n`, defined as the
cardinality of its finite set of `1`-bit indices `Finset.equivBitIndices n`. -/
def popcount (n : ℕ) : ℕ := (Finset.equivBitIndices n).card

/-- Definitional expansion of `Nat.popcount` as the cardinality of `Finset.equivBitIndices n`. -/
theorem popcount_def (n : ℕ) : n.popcount = (Finset.equivBitIndices n).card := by rfl

/-- The population count of `n` equals the length of the sorted bit-index list `n.bitIndices`. -/
theorem popcount_eq_length_bitIndices (n : ℕ) : n.popcount = n.bitIndices.length := by
  rw [popcount_def, Finset.equivBitIndices_apply, List.toFinset_card_of_nodup bitIndices_nodup]

/-- The population count of `n` equals the number of `i < n` at which `n.testBit i` is `true`. -/
theorem popcount_eq_card_filter_range (n : ℕ) :
    n.popcount = ((Finset.range n).filter fun i ↦ n.testBit i = true).card := by
  simp [popcount_def, Finset.equivBitIndices_apply, bitIndices_eq_filter_range,
    List.toFinset_range]

/-- The binary Hamming weight of `0` is `0`. -/
@[simp, grind =]
theorem popcount_zero : popcount 0 = 0 := by
  simp [popcount_eq_length_bitIndices]

/-- The binary Hamming weight of `1` is `1`. -/
@[simp, grind =]
theorem popcount_one : popcount 1 = 1 := by
  simp [popcount_eq_length_bitIndices]

/-- Doubling a natural number preserves its binary Hamming weight. -/
@[simp, grind =]
theorem popcount_two_mul (n : ℕ) : popcount (2 * n) = n.popcount := by
  simp [popcount_eq_length_bitIndices]

/-- Doubling a natural number and adding `1` increases its binary Hamming weight by `1`. -/
@[simp, grind =]
theorem popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = n.popcount + 1 := by
  simp [popcount_eq_length_bitIndices]

/-- Left-shifting a natural number by `k` binary places preserves its binary Hamming weight. -/
@[simp, grind =]
theorem popcount_two_pow_mul (k n : ℕ) : popcount (2 ^ k * n) = n.popcount := by
  simp [popcount_eq_length_bitIndices]

/-- Every power of `2` has binary Hamming weight `1`. -/
@[simp, grind =]
theorem popcount_two_pow (k : ℕ) : popcount (2 ^ k) = 1 := by
  simp [popcount_eq_length_bitIndices]

/-- Every bit below `k` is set in `2 ^ k - 1`, so `(2 ^ k - 1).popcount = k`. -/
@[simp, grind =]
theorem popcount_two_pow_sub_one (k : ℕ) : popcount (2 ^ k - 1) = k := by
  rw [popcount_def, Finset.equivBitIndices_two_pow_sub_one, Finset.card_range]

/-- The population count of `n` coincides with the sum of the base-`2` digits of `n`. -/
theorem popcount_eq_sum_digits_two (n : ℕ) : n.popcount = (Nat.digits 2 n).sum := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rw [bit_false, popcount_two_mul, ih]
      have h0 := sum_digits_add_mul (b := 2) (j := 0) (by omega) n
      simpa using h0.symm
    · rw [bit_true, popcount_two_mul_add_one, ih]
      have h1 := sum_digits_add_mul (b := 2) (j := 1) (by omega) n
      rw [add_comm 1 (2 * n), add_comm 1 (digits 2 n).sum] at h1
      exact h1.symm

/-- The population count of `n` vanishes if and only if `n = 0`. -/
@[simp, grind =]
theorem popcount_eq_zero_iff {n : ℕ} : n.popcount = 0 ↔ n = 0 := by
  rw [popcount_def, Finset.card_eq_zero]
  have h0 : (∅ : Finset ℕ) = Finset.equivBitIndices 0 := by simp
  rw [h0, Finset.equivBitIndices.injective.eq_iff]

/-- The population count of `n` is positive if and only if `0 < n`. -/
theorem popcount_pos_iff {n : ℕ} : 0 < n.popcount ↔ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, popcount_eq_zero_iff]

/-- The population count of `n` equals `1` if and only if `n` is a power of `2`. -/
theorem popcount_eq_one_iff {n : ℕ} : n.popcount = 1 ↔ ∃ j : ℕ, n = 2 ^ j := by
  rw [popcount_def, Finset.card_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hpow : ({j} : Finset ℕ) = Finset.equivBitIndices (2 ^ j) := by
      simp [Finset.equivBitIndices_apply]
    exact Finset.equivBitIndices.injective (hj.trans hpow)
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simp [Finset.equivBitIndices_apply]⟩

/-- The population count of `n` never exceeds `n`. -/
theorem popcount_le_self (n : ℕ) : n.popcount ≤ n := by
  simpa only [← popcount_eq_sum_digits_two] using Nat.digit_sum_le 2 n

/-- For every natural number `n`, its population count is at most `Nat.log 2 n + 1`. -/
theorem popcount_le_log_succ (n : ℕ) : n.popcount ≤ Nat.log 2 n + 1 := by
  rw [popcount_def]
  have hsub : Finset.equivBitIndices n ⊆ Finset.range (Nat.log 2 n + 1) := by
    intro i hi
    simp only [Finset.equivBitIndices_apply, List.mem_toFinset, mem_bitIndices] at hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by omega) (ge_two_pow_of_testBit hi)
  exact (Finset.card_le_card hsub).trans (by simp)

/-! ### Modular valuation, Kummer's binary formula, and Glaisher's theorem -/

/-- Modular valuation law for binary Hamming weight:
`(m ||| n).popcount + (m &&& n).popcount = m.popcount + n.popcount`. -/
theorem popcount_lor_add_popcount_land (m n : ℕ) :
    (m ||| n).popcount + (m &&& n).popcount = m.popcount + n.popcount := by
  simp only [popcount_def, Finset.equivBitIndices_lor, Finset.equivBitIndices_land,
    Finset.card_union_add_card_inter]

/-- Bitwise set-difference law for binary Hamming weight:
`(Nat.ldiff m n).popcount + (m &&& n).popcount = m.popcount`. -/
theorem popcount_ldiff_add_popcount_land (m n : ℕ) :
    (Nat.ldiff m n).popcount + (m &&& n).popcount = m.popcount := by
  simp only [popcount_def, Finset.equivBitIndices_ldiff, Finset.equivBitIndices_land,
    Finset.card_sdiff_add_card_inter]

/-- Ones'-complement law for binary Hamming weight: if `n < 2 ^ k`, then
`(2 ^ k - 1 - n).popcount + n.popcount = k`. -/
theorem popcount_two_pow_sub_one_sub {n k : ℕ} (hn : n < 2 ^ k) :
    (2 ^ k - 1 - n).popcount + n.popcount = k := by
  have hldiff : 2 ^ k - 1 - n = Nat.ldiff (2 ^ k - 1) n := by
    rw [eq_iff_testBit_eq]
    intro i
    rw [show 2 ^ k - 1 - n = 2 ^ k - (n + 1) by omega, testBit_two_pow_sub_succ hn,
      testBit_ldiff, testBit_two_pow_sub_one]
  conv_lhs => enter [2, 1]; rw [← Nat.and_two_pow_sub_one_of_lt_two_pow hn, Nat.and_comm]
  rw [hldiff, popcount_ldiff_add_popcount_land, popcount_two_pow_sub_one]

/-- Symmetric-difference identity for binary Hamming weight:
`(m ^^^ n).popcount + 2 * (m &&& n).popcount = m.popcount + n.popcount`. -/
theorem popcount_xor_add_two_mul_popcount_land (m n : ℕ) :
    (m ^^^ n).popcount + 2 * (m &&& n).popcount = m.popcount + n.popcount := by
  have hdisj : Disjoint (symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n))
      (Finset.equivBitIndices m ∩ Finset.equivBitIndices n) :=
    disjoint_symmDiff_inf _ _
  have hunion : symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n) ∪
      (Finset.equivBitIndices m ∩ Finset.equivBitIndices n) =
      Finset.equivBitIndices m ∪ Finset.equivBitIndices n :=
    symmDiff_sup_inf (Finset.equivBitIndices m) (Finset.equivBitIndices n)
  have hxor_land : (m ^^^ n).popcount + (m &&& n).popcount = (m ||| n).popcount := by
    simp only [popcount_def, Finset.equivBitIndices_xor, Finset.equivBitIndices_land,
      Finset.equivBitIndices_lor]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hlor := popcount_lor_add_popcount_land m n
  omega

/-- Legendre's `2`-adic factorial identity via `Nat.factorization`:
`(n !).factorization 2 + n.popcount = n`. -/
theorem factorization_factorial_two_add_popcount (n : ℕ) :
    (n !).factorization 2 + n.popcount = n := by
  have hleg := sub_one_mul_factorization_factorial (n := n) prime_two
  rw [show 2 - 1 = 1 from rfl, one_mul, ← popcount_eq_sum_digits_two] at hleg
  have hle := popcount_le_self n
  omega

/-- Legendre's `2`-adic factorial identity via `multiplicity`:
`multiplicity 2 (n !) + n.popcount = n`. -/
theorem multiplicity_two_factorial_add_popcount (n : ℕ) :
    multiplicity 2 (n !) + n.popcount = n := by
  rw [multiplicity_eq_factorization prime_two, factorization_factorial_two_add_popcount]

/-- Kummer's binary binomial valuation identity:
`(m + n).popcount + ((m + n).choose m).factorization 2 = m.popcount + n.popcount`. -/
theorem popcount_add_add_factorization_choose_two (m n : ℕ) :
    (m + n).popcount + ((m + n).choose m).factorization 2 = m.popcount + n.popcount := by
  simpa only [Nat.reduceSub, one_mul, ← popcount_eq_sum_digits_two, add_comm] using
    sub_one_mul_factorization_choose_add_add_sum_digits prime_two m n

/-- Kummer's binary binomial valuation identity in `multiplicity` form:
`(m + n).popcount + multiplicity 2 ((m + n).choose m) = m.popcount + n.popcount`. -/
theorem popcount_add_add_multiplicity_two_choose (m n : ℕ) :
    (m + n).popcount + multiplicity 2 ((m + n).choose m) = m.popcount + n.popcount := by
  rw [multiplicity_eq_factorization prime_two, popcount_add_add_factorization_choose_two]

/-- Binary Hamming weight is subadditive under natural-number addition:
`(m + n).popcount ≤ m.popcount + n.popcount`. -/
theorem popcount_add_le (m n : ℕ) : (m + n).popcount ≤ m.popcount + n.popcount := by
  simpa only [← popcount_eq_sum_digits_two] using sum_digits_add_le 2 m n

/-- Binary Hamming weight is additive on `(m, n)` if and only if `(m + n).choose m` is odd. -/
theorem popcount_add_eq_iff_odd_choose {m n : ℕ} :
    (m + n).popcount = m.popcount + n.popcount ↔ Odd ((m + n).choose m) := by
  rw [popcount_eq_sum_digits_two, popcount_eq_sum_digits_two, popcount_eq_sum_digits_two,
    ← isCarryFree_iff_sum_digits_add_eq le_rfl, ← Nat.not_even_iff_odd, even_iff_two_dvd,
    prime_two.not_dvd_choose_iff_isCarryFree (Nat.le_add_right m n), Nat.add_sub_cancel_left]

/-- Binary Hamming weight is additive on `(m, n)` if and only if `m &&& n = 0`. -/
theorem popcount_add_eq_iff_land_eq_zero {m n : ℕ} :
    (m + n).popcount = m.popcount + n.popcount ↔ m &&& n = 0 := by
  rw [popcount_eq_sum_digits_two, popcount_eq_sum_digits_two, popcount_eq_sum_digits_two,
    ← isCarryFree_iff_sum_digits_add_eq le_rfl, isCarryFree_iff_forall_digit_add_lt le_rfl,
    eq_iff_testBit_eq]
  refine forall_congr' fun i ↦ ?_
  rw [← toNat_testBit m i, ← toNat_testBit n i, testBit_and, zero_testBit]
  cases m.testBit i <;> cases n.testBit i <;> decide

/-- The binomial coefficient `(m + n).choose m` is odd if and only if `m &&& n = 0`. -/
theorem odd_choose_add_iff_land_eq_zero {m n : ℕ} :
    Odd ((m + n).choose m) ↔ m &&& n = 0 :=
  popcount_add_eq_iff_odd_choose.symm.trans popcount_add_eq_iff_land_eq_zero

/-- Three-way equivalence between additivity of `popcount`, oddness of `(m + n).choose m`, and
`m &&& n = 0`. -/
theorem popcount_add_eq_tfae (m n : ℕ) :
    List.TFAE [(m + n).popcount = m.popcount + n.popcount,
      Odd ((m + n).choose m),
      m &&& n = 0] := by
  tfae_have 1 ↔ 2 := popcount_add_eq_iff_odd_choose
  tfae_have 1 ↔ 3 := popcount_add_eq_iff_land_eq_zero
  tfae_finish

private theorem prod_map_succ_eq_two_pow_sum :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → (L.map (· + 1)).prod = 2 ^ L.sum
  | [], _ => by simp
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have htail : ∀ x ∈ L, x < 2 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have hd2 : d + 1 = 2 ^ d := by interval_cases d <;> rfl
    rw [List.map_cons, List.prod_cons, List.sum_cons, pow_add, hd2,
      prod_map_succ_eq_two_pow_sum htail]

/-- **Glaisher's theorem** (non-divisibility form): the number of `k ≤ n` for which `2` does not
divide `n.choose k` equals `2 ^ n.popcount`. -/
theorem card_filter_not_two_dvd_choose (n : ℕ) :
    ((Finset.range (n + 1)).filter fun k ↦ ¬ 2 ∣ n.choose k).card = 2 ^ n.popcount := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_filter_not_dvd_choose (p := 2) n, popcount_eq_sum_digits_two]
  exact prod_map_succ_eq_two_pow_sum fun d hd ↦ Nat.digits_lt_base (by omega) hd

/-- **Glaisher's theorem**: the number of odd binomial coefficients in row `n` of Pascal's
triangle equals `2 ^ n.popcount`. -/
theorem card_filter_odd_choose (n : ℕ) :
    ((Finset.range (n + 1)).filter fun k ↦ Odd (n.choose k)).card = 2 ^ n.popcount := by
  have hcongr : ((Finset.range (n + 1)).filter fun k ↦ Odd (n.choose k)) =
      ((Finset.range (n + 1)).filter fun k ↦ ¬ 2 ∣ n.choose k) := by
    ext k
    simp [← Nat.not_even_iff_odd, even_iff_two_dvd]
  rw [hcongr, card_filter_not_two_dvd_choose]

/-! ### Binary Hamming distance and the evil–odious Thue–Morse partition -/

/-- The binary Hamming distance between natural numbers `m` and `n`, defined as `(m ^^^ n).popcount`
(the number of bit positions at which `m` and `n` differ). -/
def bitHammingDist (m n : ℕ) : ℕ := (m ^^^ n).popcount

/-- Definitional expansion of `Nat.bitHammingDist`. -/
theorem bitHammingDist_def (m n : ℕ) : bitHammingDist m n = (m ^^^ n).popcount := by rfl

/-- Binary Hamming distance equals the cardinality of the symmetric difference of binary
supports. -/
theorem bitHammingDist_eq_card_symmDiff (m n : ℕ) :
    bitHammingDist m n = (symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n)).card := by
  rw [bitHammingDist_def, popcount_def, Finset.equivBitIndices_xor]

/-- The binary Hamming distance from any natural number to itself is `0`. -/
@[simp, grind =]
theorem bitHammingDist_self (n : ℕ) : bitHammingDist n n = 0 := by
  simp [bitHammingDist_def]

/-- The binary Hamming distance from `0` to `n` equals `n.popcount`. -/
@[simp, grind =]
theorem bitHammingDist_zero_left (n : ℕ) : bitHammingDist 0 n = n.popcount := by
  simp [bitHammingDist_def]

/-- The binary Hamming distance from `n` to `0` equals `n.popcount`. -/
@[simp, grind =]
theorem bitHammingDist_zero_right (n : ℕ) : bitHammingDist n 0 = n.popcount := by
  simp [bitHammingDist_def]

/-- Binary Hamming distance vanishes if and only if its arguments are equal. -/
@[simp, grind =]
theorem bitHammingDist_eq_zero_iff {m n : ℕ} : bitHammingDist m n = 0 ↔ m = n := by
  rw [bitHammingDist_def, popcount_eq_zero_iff, Nat.xor_eq_zero_iff]

/-- Symmetry of binary Hamming distance. -/
theorem bitHammingDist_comm (m n : ℕ) : bitHammingDist m n = bitHammingDist n m := by
  rw [bitHammingDist_def, bitHammingDist_def, Nat.xor_comm]

/-- Triangle inequality for binary Hamming distance. -/
theorem bitHammingDist_triangle (l m n : ℕ) :
    bitHammingDist l n ≤ bitHammingDist l m + bitHammingDist m n := by
  simp only [bitHammingDist_eq_card_symmDiff]
  have hsub : symmDiff (Finset.equivBitIndices l) (Finset.equivBitIndices n) ⊆
      symmDiff (Finset.equivBitIndices l) (Finset.equivBitIndices m) ∪
        symmDiff (Finset.equivBitIndices m) (Finset.equivBitIndices n) :=
    symmDiff_triangle (Finset.equivBitIndices l) (Finset.equivBitIndices m)
      (Finset.equivBitIndices n)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Left translation invariance of binary Hamming distance under bitwise exclusive-or. -/
@[simp, grind =]
theorem bitHammingDist_xor_left (k m n : ℕ) :
    bitHammingDist (k ^^^ m) (k ^^^ n) = bitHammingDist m n := by
  rw [bitHammingDist_def, bitHammingDist_def, Nat.xor_assoc, Nat.xor_left_comm m k n,
    Nat.xor_xor_cancel_left]

/-- Right translation invariance of binary Hamming distance under bitwise exclusive-or. -/
@[simp, grind =]
theorem bitHammingDist_xor_right (m n k : ℕ) :
    bitHammingDist (m ^^^ k) (n ^^^ k) = bitHammingDist m n := by
  rw [Nat.xor_comm m k, Nat.xor_comm n k, bitHammingDist_xor_left]

/-- A natural number `n` is *evil* if its binary Hamming weight `n.popcount` is even. -/
def IsEvil (n : ℕ) : Prop := Even n.popcount

/-- A natural number `n` is *odious* if its binary Hamming weight `n.popcount` is odd. -/
def IsOdious (n : ℕ) : Prop := Odd n.popcount

/-- Definitional expansion of `Nat.IsEvil`. -/
theorem isEvil_def (n : ℕ) : n.IsEvil = Even n.popcount := by rfl

/-- Definitional expansion of `Nat.IsOdious`. -/
theorem isOdious_def (n : ℕ) : n.IsOdious = Odd n.popcount := by rfl

/-- Logical equivalence characterizing `Nat.IsEvil`: `n.IsEvil ↔ Even n.popcount`. -/
@[simp, grind =]
theorem isEvil_iff {n : ℕ} : n.IsEvil ↔ Even n.popcount := by rfl

/-- Logical equivalence characterizing `Nat.IsOdious`: `n.IsOdious ↔ Odd n.popcount`. -/
@[simp, grind =]
theorem isOdious_iff {n : ℕ} : n.IsOdious ↔ Odd n.popcount := by rfl

/-- Decidability of `Nat.IsEvil`. -/
instance instDecidablePredIsEvil : DecidablePred IsEvil :=
  fun n ↦ inferInstanceAs (Decidable (Even n.popcount))

/-- Decidability of `Nat.IsOdious`. -/
instance instDecidablePredIsOdious : DecidablePred IsOdious :=
  fun n ↦ inferInstanceAs (Decidable (Odd n.popcount))

/-- A natural number is not evil if and only if it is odious. -/
theorem not_isEvil_iff_isOdious {n : ℕ} : ¬ n.IsEvil ↔ n.IsOdious := by
  rw [isEvil_iff, isOdious_iff, Nat.not_even_iff_odd]

/-- A natural number is not odious if and only if it is evil. -/
theorem not_isOdious_iff_isEvil {n : ℕ} : ¬ n.IsOdious ↔ n.IsEvil := by
  rw [isEvil_iff, isOdious_iff, Nat.not_odd_iff_even]

/-- Every natural number is either evil or odious. -/
theorem isEvil_or_isOdious (n : ℕ) : n.IsEvil ∨ n.IsOdious :=
  Nat.even_or_odd n.popcount

/-- No natural number is simultaneously evil and odious. -/
theorem not_isEvil_and_isOdious (n : ℕ) : ¬ (n.IsEvil ∧ n.IsOdious) := by
  rw [← not_isEvil_iff_isOdious]
  tauto

/-- Bitwise exclusive-or `m ^^^ n` is evil if and only if `m` and `n` have the same evilness. -/
theorem isEvil_xor_iff {m n : ℕ} : (m ^^^ n).IsEvil ↔ (m.IsEvil ↔ n.IsEvil) := by
  simp only [isEvil_iff, even_iff]
  have h := popcount_xor_add_two_mul_popcount_land m n
  omega

/-- Bitwise exclusive-or `m ^^^ n` is odious if and only if exactly one of `m` and `n` is
odious. -/
theorem isOdious_xor_iff {m n : ℕ} : (m ^^^ n).IsOdious ↔ (m.IsOdious ↔ ¬ n.IsOdious) := by
  simp only [isOdious_iff, odd_iff]
  have h := popcount_xor_add_two_mul_popcount_land m n
  omega

private theorem card_filter_isEvil_eq_card_filter_isOdious {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter IsEvil).card =
      ((Finset.range (2 ^ k)).filter IsOdious).card := by
  have h1lt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by omega)
  refine Finset.card_nbij' (· ^^^ 1) (· ^^^ 1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨Nat.xor_lt_two_pow hn.1 h1lt, ?_⟩
    rw [isOdious_xor_iff]
    have h1 : (1 : ℕ).IsOdious := by simp
    have hn1 : ¬ n.IsOdious := not_isOdious_iff_isEvil.mpr hn.2
    tauto
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨Nat.xor_lt_two_pow hn.1 h1lt, ?_⟩
    rw [isEvil_xor_iff]
    have h1 : ¬ (1 : ℕ).IsEvil := by simp
    have hn1 : ¬ n.IsEvil := fun he ↦ not_isEvil_and_isOdious n ⟨he, hn.2⟩
    tauto
  · intro n _
    exact Nat.xor_xor_cancel_right n 1
  · intro n _
    exact Nat.xor_xor_cancel_right n 1

/-- For every `1 ≤ k`, the dyadic interval `Finset.range (2 ^ k)` contains exactly `2 ^ (k - 1)`
evil integers. -/
theorem card_filter_isEvil_range_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter IsEvil).card = 2 ^ (k - 1) := by
  have heq := card_filter_isEvil_eq_card_filter_isOdious hk
  have hpart : ((Finset.range (2 ^ k)).filter IsEvil).card +
      ((Finset.range (2 ^ k)).filter fun n ↦ ¬ n.IsEvil).card = (Finset.range (2 ^ k)).card :=
    Finset.card_filter_add_card_filter_not _
  have hnot : ((Finset.range (2 ^ k)).filter fun n ↦ ¬ n.IsEvil) =
      ((Finset.range (2 ^ k)).filter IsOdious) := by
    ext n
    simp
  rw [hnot, Finset.card_range, ← heq] at hpart
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [pow_succ']
  omega

/-- For every `1 ≤ k`, the dyadic interval `Finset.range (2 ^ k)` contains exactly `2 ^ (k - 1)`
odious integers. -/
theorem card_filter_isOdious_range_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter IsOdious).card = 2 ^ (k - 1) := by
  rw [← card_filter_isEvil_eq_card_filter_isOdious hk, card_filter_isEvil_range_two_pow hk]

/-! ### Non-vacuity and strictness witnesses -/

/-- Non-vacuity witness: there exists a nonzero evil natural number (`3 = 1 + 2`). -/
theorem exists_isEvil : ∃ n : ℕ, n ≠ 0 ∧ n.IsEvil :=
  ⟨3, by decide, by
    rw [isEvil_iff, show (3 : ℕ) = 2 * 1 + 1 from rfl, popcount_two_mul_add_one, popcount_one]
    decide⟩

/-- Non-tautology witness: there exists a natural number that is not evil (`1`). -/
theorem exists_not_isEvil : ∃ n : ℕ, ¬ n.IsEvil :=
  ⟨1, by simp⟩

/-- Non-vacuity witness: there exists an odious natural number (`1`). -/
theorem exists_isOdious : ∃ n : ℕ, n.IsOdious :=
  ⟨1, by simp⟩

/-- Non-tautology witness: there exists a nonzero natural number that is not odious (`3`). -/
theorem exists_not_isOdious : ∃ n : ℕ, n ≠ 0 ∧ ¬ n.IsOdious := by
  obtain ⟨n, hn0, he⟩ := exists_isEvil
  exact ⟨n, hn0, not_isOdious_iff_isEvil.mpr he⟩

/-- Strictness witness for `popcount_add_le`: binary carries strictly decrease total Hamming weight
(`(1 + 1).popcount < (1 : ℕ).popcount + (1 : ℕ).popcount`). -/
theorem exists_popcount_add_lt : ∃ m n : ℕ, (m + n).popcount < m.popcount + n.popcount :=
  ⟨1, 1, by rw [show (1 : ℕ) + 1 = 2 ^ 1 from rfl, popcount_two_pow, popcount_one]; omega⟩

end Nat
