module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Size

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity

/-!
# Integer Bit Length and Signed Bitwise Truncation

Reusable arithmetic and analytic infrastructure on `ℤ`, `ℕ`, and `ℝ` under standard Lean axioms for
integer binary bit lengths, unsigned bit digits, signed `l`-bit truncation (retaining at most the
`l` most significant bits of `|z|` while preserving `z.sign`), dyadic floor-multiple
representations, tower absorption, monotonicity, sharp relative-perturbation bounds, componentwise
vector liftings, and worst-case extremal witnesses.

## Main definitions

- `PaperLib.Int.bitLength`: binary bit length of an integer `z` via `z.natAbs.size`.
- `PaperLib.Int.bitDigit`: `j`-th unsigned binary digit (`0` or `1` in `ℤ`) of `|z|`.
- `PaperLib.Int.bitTrunc`: signed `l`-bit truncation of an integer `z`.
- `PaperLib.Int.bitTruncVec`: componentwise signed `l`-bit truncation of an integer vector
  `c : ι → ℤ`.
- `PaperLib.Int.maxBitLength`: maximum integer bit length across a finite index type `ι`.
- `PaperLib.Int.bitTruncWitness`: extremal `k`-bit integer family maximizing truncation error.

## Main results

- **Bit length and ceiling base-`2` logarithm**: dyadic sandwich bounds
  `PaperLib.Int.two_pow_pred_le_natAbs` and `PaperLib.Int.natAbs_lt_two_pow`, and the exact real
  logarithm bridge `PaperLib.Int.ceil_logb_two_abs_add_one_eq_bitLength`.
- **Binary digits and signed reconstruction**: partial bit-sum remainder identity
  `PaperLib.Int.sum_testBit_two_pow_eq_mod` and signed binary expansion
  `PaperLib.Int.sign_mul_sum_bitDigit_two_pow`.
- **Signed `l`-bit truncation**: dyadic floor-multiple characterization
  `PaperLib.Int.bitTrunc_eq_sign_mul_div_mul`, exactness
  `PaperLib.Int.bitTrunc_eq_self_of_bitLength_le`, sign and bit-length invariance
  `PaperLib.Int.sign_bitTrunc` and `PaperLib.Int.bitLength_bitTrunc`, coarse-after-fine tower
  absorption `PaperLib.Int.bitTrunc_bitTrunc_of_le`, idempotence `PaperLib.Int.bitTrunc_idem`, and
  monotonicity `PaperLib.Int.bitTrunc_mono`.
- **Sharp real relative-perturbation bounds**: strict nonzero relative error bounds
  `PaperLib.Int.abs_bitTrunc_sub_lt` and `PaperLib.Int.abs_bitTrunc_sub_lt_tight`, unconditional
  `zpow` bound `PaperLib.Int.abs_bitTrunc_sub_le`, and sign-split two-sided bounds
  `PaperLib.Int.bitTrunc_bounds_of_nonneg` and `PaperLib.Int.bitTrunc_bounds_of_neg`.
- **Vector lifting and sharpness witnesses**: vector ceiling logarithm formula
  `PaperLib.Int.ceil_logb_two_sup_abs_add_one_eq_maxBitLength` and worst-case sharpness bounds
  `PaperLib.Int.exists_bitTruncWitness_gt_sub` and
  `PaperLib.Int.two_pow_inv_lt_abs_bitTrunc_sub_bitTruncWitness`.

## References

- J. B. Orlin, A. S. Schulz, and S. Sengupta, *ε-optimization schemes and L-bit precision
  (extended abstract)*, in *Proceedings of the Thirty-Second Annual ACM Symposium on Theory of
  Computing (STOC 2000)*, 2000, doi:10.1145/335305.335377.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer, 1993, doi:10.1007/978-3-642-78240-4.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
* Dominik Kuzinowicz, Paweł Lichocki, Gioni Mexi, Marc E. Pfetsch, Sebastian Pokutta, et al.,
  *Objective Coefficient Rounding and Almost Symmetries in Binary Programs*, arXiv:2512.10507
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### 1. Bit length and ceiling base-`2` logarithm -/

section BitLength

/-- Binary bit length of an integer `z`, defined as the binary size of `z.natAbs` (`0` at `z = 0`,
and the unique `k ≥ 1` with `2 ^ (k - 1) ≤ |z| < 2 ^ k` for `z ≠ 0`). -/
def bitLength (z : ℤ) : ℕ :=
  z.natAbs.size

/-- Definitional expansion of `PaperLib.Int.bitLength`. -/
theorem bitLength_def (z : ℤ) : bitLength z = z.natAbs.size := by
  rfl

/-- The bit length of `0` is `0`. -/
@[simp, grind =]
theorem bitLength_zero : bitLength 0 = 0 := by
  rfl

/-- Negation preserves integer bit length. -/
@[simp, grind =]
theorem bitLength_neg (z : ℤ) : bitLength (-z) = bitLength z := by
  simp [bitLength_def]

/-- The bit length of a natural-number cast `(n : ℤ)` equals `n.size`. -/
@[simp, grind =]
theorem bitLength_natCast (n : ℕ) : bitLength (n : ℤ) = n.size := by
  simp [bitLength_def]

/-- The bit length of `1` is `1`. -/
@[simp, grind =]
theorem bitLength_one : bitLength 1 = 1 := by
  rfl

/-- An integer has positive bit length if and only if it is nonzero. -/
theorem bitLength_pos_iff {z : ℤ} : 0 < bitLength z ↔ z ≠ 0 := by
  rw [bitLength_def, Nat.size_pos, _root_.Int.natAbs_pos]

/-- An integer has zero bit length if and only if it is zero. -/
theorem bitLength_eq_zero_iff {z : ℤ} : bitLength z = 0 ↔ z = 0 := by
  rw [bitLength_def, Nat.size_eq_zero, _root_.Int.natAbs_eq_zero]

/-- Upper dyadic bound `z.natAbs < 2 ^ bitLength z` for every integer `z`. -/
theorem natAbs_lt_two_pow (z : ℤ) : z.natAbs < 2 ^ bitLength z :=
  Nat.lt_size_self z.natAbs

/-- Lower dyadic bound `2 ^ (bitLength z - 1) ≤ z.natAbs` for every nonzero integer `z`. -/
theorem two_pow_pred_le_natAbs {z : ℤ} (hz : z ≠ 0) : 2 ^ (bitLength z - 1) ≤ z.natAbs := by
  have hk : 0 < bitLength z := bitLength_pos_iff.mpr hz
  exact Nat.lt_size.mp (Nat.sub_lt hk Nat.one_pos)

/-- Characterization of `bitLength z ≤ k` via `z.natAbs < 2 ^ k`. -/
theorem bitLength_le_iff {z : ℤ} {k : ℕ} : bitLength z ≤ k ↔ z.natAbs < 2 ^ k :=
  Nat.size_le

/-- Characterization of `k < bitLength z` via `2 ^ k ≤ z.natAbs`. -/
theorem lt_bitLength_iff {z : ℤ} {k : ℕ} : k < bitLength z ↔ 2 ^ k ≤ z.natAbs :=
  Nat.lt_size

/-- Exact dyadic sandwich characterization of `bitLength z = k` for `1 ≤ k`. -/
theorem bitLength_eq_iff {z : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    bitLength z = k ↔ 2 ^ (k - 1) ≤ z.natAbs ∧ z.natAbs < 2 ^ k := by
  rw [← bitLength_le_iff, ← lt_bitLength_iff]
  omega

/-- Monotonicity of `PaperLib.Int.bitLength` with respect to `Int.natAbs`. -/
theorem bitLength_le_bitLength_of_natAbs_le {a b : ℤ} (h : a.natAbs ≤ b.natAbs) :
    bitLength a ≤ bitLength b :=
  Nat.size_le_size h

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases _root_.Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

/-- Exact ceiling base-`2` logarithm formula `⌈log₂(|z| + 1)⌉₊ = bitLength z` for all `z : ℤ`. -/
theorem ceil_logb_two_abs_add_one_eq_bitLength (z : ℤ) :
    ⌈Real.logb 2 (|(z : ℝ)| + 1)⌉₊ = bitLength z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · set k := bitLength z
    have hk : 0 < k := bitLength_pos_iff.mpr hz
    rw [Nat.ceil_eq_iff hk.ne']
    have habs : |(z : ℝ)| = (z.natAbs : ℝ) := abs_intCast_eq_natAbs z
    have hlow_nat : 2 ^ (k - 1) < z.natAbs + 1 :=
      Nat.lt_succ_of_le (two_pow_pred_le_natAbs hz)
    have hhigh_nat : z.natAbs + 1 ≤ 2 ^ k :=
      Nat.succ_le_of_lt (natAbs_lt_two_pow z)
    have hlow_real : (2 : ℝ) ^ (k - 1) < |(z : ℝ)| + 1 := by
      rw [habs]
      exact_mod_cast hlow_nat
    have hhigh_real : |(z : ℝ)| + 1 ≤ (2 : ℝ) ^ k := by
      rw [habs]
      exact_mod_cast hhigh_nat
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hpos_arg : (0 : ℝ) < |(z : ℝ)| + 1 := by positivity
    constructor
    · have hlt := Real.logb_lt_logb h2 hpos_pow hlow_real
      simpa [Real.logb_pow, Real.logb_self_eq_one h2] using hlt
    · have hle := Real.logb_le_logb_of_le h2 hpos_arg hhigh_real
      simpa [Real.logb_pow, Real.logb_self_eq_one h2] using hle

end BitLength

/-! ### 2. Binary digits and signed reconstruction -/

section BitDigit

/-- The `j`-th unsigned binary digit (`0` or `1` in `ℤ`) of `|z|`. -/
def bitDigit (z : ℤ) (j : ℕ) : ℤ :=
  if z.natAbs.testBit j then 1 else 0

/-- Definitional expansion of `PaperLib.Int.bitDigit`. -/
theorem bitDigit_def (z : ℤ) (j : ℕ) :
    bitDigit z j = if z.natAbs.testBit j then 1 else 0 := by
  rfl

/-- Every binary digit of `0` is `0`. -/
@[simp, grind =]
theorem bitDigit_zero (j : ℕ) : bitDigit 0 j = 0 := by
  simp [bitDigit_def]

/-- Negation preserves unsigned binary digits. -/
@[simp, grind =]
theorem bitDigit_neg (z : ℤ) (j : ℕ) : bitDigit (-z) j = bitDigit z j := by
  simp [bitDigit_def]

/-- Each binary digit `bitDigit z j` takes values in `{0, 1}`. -/
theorem bitDigit_eq_zero_or_one (z : ℤ) (j : ℕ) : bitDigit z j = 0 ∨ bitDigit z j = 1 := by
  rw [bitDigit_def]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every binary digit is nonnegative. -/
theorem bitDigit_nonneg (z : ℤ) (j : ℕ) : 0 ≤ bitDigit z j := by
  rcases bitDigit_eq_zero_or_one z j with h | h <;> omega

/-- Every binary digit is at most `1`. -/
theorem bitDigit_le_one (z : ℤ) (j : ℕ) : bitDigit z j ≤ 1 := by
  rcases bitDigit_eq_zero_or_one z j with h | h <;> omega

/-- Binary digits at indices `j ≥ bitLength z` vanish. -/
theorem bitDigit_eq_zero_of_bitLength_le {z : ℤ} {j : ℕ} (hj : bitLength z ≤ j) :
    bitDigit z j = 0 := by
  rw [bitDigit_def]
  have hlt : z.natAbs < 2 ^ j :=
    (natAbs_lt_two_pow z).trans_le (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.testBit_eq_false_of_lt hlt]
  simp

private lemma testBit_eq_decide_div_mod (m k : ℕ) :
    m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- For a nonzero integer `z`, the top binary digit at index `bitLength z - 1` equals `1`. -/
theorem bitDigit_pred_bitLength {z : ℤ} (hz : z ≠ 0) : bitDigit z (bitLength z - 1) = 1 := by
  rw [bitDigit_def]
  have hk : 0 < bitLength z := bitLength_pos_iff.mpr hz
  have hlow : 2 ^ (bitLength z - 1) ≤ z.natAbs := two_pow_pred_le_natAbs hz
  have hhigh : z.natAbs < 2 * 2 ^ (bitLength z - 1) := by
    have hpow : 2 ^ bitLength z = 2 * 2 ^ (bitLength z - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, Nat.mul_comm]
    simpa [hpow] using natAbs_lt_two_pow z
  have hdiv : z.natAbs / 2 ^ (bitLength z - 1) = 1 := by
    have hpos : 0 < 2 ^ (bitLength z - 1) := by positivity
    have hge : 1 ≤ z.natAbs / 2 ^ (bitLength z - 1) :=
      (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlow)
    have hlt : z.natAbs / 2 ^ (bitLength z - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr hhigh
    omega
  have htb : z.natAbs.testBit (bitLength z - 1) = true := by
    rw [testBit_eq_decide_div_mod, hdiv]
    rfl
  simp [htb]

/-- Partial unsigned binary expansion: summing the lowest `k` bits of `m : ℕ` yields
`m % 2 ^ k`. -/
theorem sum_testBit_two_pow_eq_mod (m k : ℕ) :
    (∑ j ∈ Finset.range k, if m.testBit j then (2 : ℕ) ^ j else 0) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, testBit_eq_decide_div_mod]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- Unsigned binary reconstruction of `(z.natAbs : ℤ)` from `PaperLib.Int.bitDigit`. -/
theorem sum_bitDigit_two_pow_eq_natAbs (z : ℤ) :
    ∑ j ∈ Finset.range (bitLength z), bitDigit z j * (2 : ℤ) ^ j = (z.natAbs : ℤ) := by
  have hmod : z.natAbs % 2 ^ bitLength z = z.natAbs :=
    Nat.mod_eq_of_lt (natAbs_lt_two_pow z)
  have hnat := sum_testBit_two_pow_eq_mod z.natAbs (bitLength z)
  rw [hmod] at hnat
  calc
    ∑ j ∈ Finset.range (bitLength z), bitDigit z j * (2 : ℤ) ^ j
        = ∑ j ∈ Finset.range (bitLength z),
            ((if z.natAbs.testBit j then (2 : ℕ) ^ j else 0 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bitDigit_def]
          split_ifs <;> simp
    _ = ((∑ j ∈ Finset.range (bitLength z),
          if z.natAbs.testBit j then (2 : ℕ) ^ j else 0 : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
    _ = (z.natAbs : ℤ) := by exact_mod_cast hnat

/-- Exact signed binary reconstruction
`z.sign * ∑_{j < bitLength z} bitDigit z j * 2 ^ j = z`. -/
theorem sign_mul_sum_bitDigit_two_pow (z : ℤ) :
    z.sign * ∑ j ∈ Finset.range (bitLength z), bitDigit z j * (2 : ℤ) ^ j = z := by
  rw [sum_bitDigit_two_pow_eq_natAbs, _root_.Int.sign_mul_natAbs]

end BitDigit

/-! ### 3. Signed `l`-bit truncation -/

section BitTrunc

/-- Signed `l`-bit truncation of an integer `z`: retains at most the `l` most significant bits of
`|z|` (indices in `[bitLength z - l, bitLength z)`) and zeros out the lowest `bitLength z - l`
bits while preserving `z.sign`. -/
def bitTrunc (l : ℕ) (z : ℤ) : ℤ :=
  z.sign * ∑ j ∈ Finset.Ico (bitLength z - l) (bitLength z), bitDigit z j * (2 : ℤ) ^ j

/-- Definitional expansion of `PaperLib.Int.bitTrunc`. -/
theorem bitTrunc_def (l : ℕ) (z : ℤ) :
    bitTrunc l z =
      z.sign * ∑ j ∈ Finset.Ico (bitLength z - l) (bitLength z), bitDigit z j * (2 : ℤ) ^ j := by
  rfl

/-- Zero-bit truncation vanishes identically. -/
@[simp, grind =]
theorem bitTrunc_zero_left (z : ℤ) : bitTrunc 0 z = 0 := by
  simp [bitTrunc_def]

/-- Truncating `0` to `l` bits yields `0`. -/
@[simp, grind =]
theorem bitTrunc_zero_right (l : ℕ) : bitTrunc l 0 = 0 := by
  simp [bitTrunc_def]

/-- Signed `l`-bit truncation is an odd map: `bitTrunc l (-z) = -bitTrunc l z`. -/
@[simp, grind =]
theorem bitTrunc_neg (l : ℕ) (z : ℤ) : bitTrunc l (-z) = -bitTrunc l z := by
  simp [bitTrunc_def, _root_.Int.sign_neg, neg_mul]

private lemma sum_Ico_bitDigit_two_pow_eq_div_mul (l : ℕ) (z : ℤ) :
    ∑ j ∈ Finset.Ico (bitLength z - l) (bitLength z), bitDigit z j * (2 : ℤ) ^ j =
      (((z.natAbs / 2 ^ (bitLength z - l)) * 2 ^ (bitLength z - l) : ℕ) : ℤ) := by
  set d := bitLength z - l
  have hd : d ≤ bitLength z := Nat.sub_le (bitLength z) l
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ bitDigit z j * (2 : ℤ) ^ j) hd
  have hlow : ∑ j ∈ Finset.range d, bitDigit z j * (2 : ℤ) ^ j =
      ((z.natAbs % 2 ^ d : ℕ) : ℤ) := by
    have hnat := sum_testBit_two_pow_eq_mod z.natAbs d
    calc
      ∑ j ∈ Finset.range d, bitDigit z j * (2 : ℤ) ^ j
          = ((∑ j ∈ Finset.range d,
              if z.natAbs.testBit j then (2 : ℕ) ^ j else 0 : ℕ) : ℤ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bitDigit_def]
            split_ifs <;> simp
      _ = ((z.natAbs % 2 ^ d : ℕ) : ℤ) := by exact_mod_cast hnat
  rw [hlow, sum_bitDigit_two_pow_eq_natAbs] at hsplit
  have hdiv : (z.natAbs / 2 ^ d) * 2 ^ d + z.natAbs % 2 ^ d = z.natAbs := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod z.natAbs (2 ^ d)
  have hdivZ : (((z.natAbs / 2 ^ d) * 2 ^ d : ℕ) : ℤ) + ((z.natAbs % 2 ^ d : ℕ) : ℤ) =
      (z.natAbs : ℤ) := by
    exact_mod_cast hdiv
  linarith

/-- Dyadic floor-multiple characterization of `PaperLib.Int.bitTrunc`. -/
theorem bitTrunc_eq_sign_mul_div_mul (l : ℕ) (z : ℤ) :
    bitTrunc l z =
      z.sign * (((z.natAbs / 2 ^ (bitLength z - l)) * 2 ^ (bitLength z - l) : ℕ) : ℤ) := by
  rw [bitTrunc_def, sum_Ico_bitDigit_two_pow_eq_div_mul]

/-- Exact formula for `(bitTrunc l z).natAbs` as a dyadic floor multiple of `z.natAbs`. -/
theorem natAbs_bitTrunc (l : ℕ) (z : ℤ) :
    (bitTrunc l z).natAbs = (z.natAbs / 2 ^ (bitLength z - l)) * 2 ^ (bitLength z - l) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [bitTrunc_eq_sign_mul_div_mul, _root_.Int.natAbs_mul,
      _root_.Int.natAbs_sign_of_ne_zero hz, Nat.one_mul, _root_.Int.natAbs_natCast]

/-- Exact remainder formula `z - bitTrunc l z = z.sign * (z.natAbs % 2 ^ (bitLength z - l))`. -/
theorem sub_bitTrunc_eq_sign_mul_mod (l : ℕ) (z : ℤ) :
    z - bitTrunc l z = z.sign * ((z.natAbs % 2 ^ (bitLength z - l) : ℕ) : ℤ) := by
  set d := bitLength z - l
  have hdiv : (z.natAbs / 2 ^ d) * 2 ^ d + z.natAbs % 2 ^ d = z.natAbs := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod z.natAbs (2 ^ d)
  have hdivZ : (((z.natAbs / 2 ^ d) * 2 ^ d : ℕ) : ℤ) + ((z.natAbs % 2 ^ d : ℕ) : ℤ) =
      (z.natAbs : ℤ) := by
    exact_mod_cast hdiv
  calc
    z - bitTrunc l z
        = z.sign * (z.natAbs : ℤ) -
            z.sign * (((z.natAbs / 2 ^ d) * 2 ^ d : ℕ) : ℤ) := by
          rw [_root_.Int.sign_mul_natAbs, bitTrunc_eq_sign_mul_div_mul]
    _ = z.sign * ((z.natAbs : ℤ) - (((z.natAbs / 2 ^ d) * 2 ^ d : ℕ) : ℤ)) := by ring
    _ = z.sign * ((z.natAbs % 2 ^ d : ℕ) : ℤ) := by rw [← hdivZ, add_sub_cancel_left]

/-- Exact unsigned error `(z - bitTrunc l z).natAbs = z.natAbs % 2 ^ (bitLength z - l)`. -/
theorem natAbs_sub_bitTrunc (l : ℕ) (z : ℤ) :
    (z - bitTrunc l z).natAbs = z.natAbs % 2 ^ (bitLength z - l) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [sub_bitTrunc_eq_sign_mul_mod, _root_.Int.natAbs_mul,
      _root_.Int.natAbs_sign_of_ne_zero hz, Nat.one_mul, _root_.Int.natAbs_natCast]

/-- Dyadic floor-multiple formula for `bitTrunc l z` when `0 ≤ z`. -/
theorem bitTrunc_of_nonneg (l : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    bitTrunc l z = (((z.natAbs / 2 ^ (bitLength z - l)) * 2 ^ (bitLength z - l) : ℕ) : ℤ) := by
  rcases hz.eq_or_lt with rfl | hpos
  · simp
  · rw [bitTrunc_eq_sign_mul_div_mul, _root_.Int.sign_eq_one_of_pos hpos, one_mul]

/-- Truncation preserves nonnegativity. -/
theorem bitTrunc_nonneg {l : ℕ} {z : ℤ} (hz : 0 ≤ z) : 0 ≤ bitTrunc l z := by
  rw [bitTrunc_of_nonneg l hz]
  exact _root_.Int.natCast_nonneg _

/-- For `0 ≤ z`, `bitTrunc l z ≤ z`. -/
theorem bitTrunc_le_self_of_nonneg (l : ℕ) {z : ℤ} (hz : 0 ≤ z) : bitTrunc l z ≤ z := by
  rw [bitTrunc_of_nonneg l hz]
  have hle : (z.natAbs / 2 ^ (bitLength z - l)) * 2 ^ (bitLength z - l) ≤ z.natAbs :=
    Nat.div_mul_le_self _ _
  have hz_eq : ((z.natAbs : ℕ) : ℤ) = z := _root_.Int.natAbs_of_nonneg hz
  exact (_root_.Int.ofNat_le.mpr hle).trans_eq hz_eq

/-- For `z ≤ 0`, `z ≤ bitTrunc l z`. -/
theorem self_le_bitTrunc_of_nonpos (l : ℕ) {z : ℤ} (hz : z ≤ 0) : z ≤ bitTrunc l z := by
  have hneg : 0 ≤ -z := neg_nonneg.mpr hz
  have h := bitTrunc_le_self_of_nonneg l hneg
  rw [bitTrunc_neg] at h
  linarith

/-- If `bitLength z ≤ l`, signed `l`-bit truncation is exact (`bitTrunc l z = z`). -/
theorem bitTrunc_eq_self_of_bitLength_le {l : ℕ} {z : ℤ} (h : bitLength z ≤ l) :
    bitTrunc l z = z := by
  have hd : bitLength z - l = 0 := Nat.sub_eq_zero_of_le h
  rw [bitTrunc_eq_sign_mul_div_mul, hd, pow_zero, Nat.div_one, mul_one,
    _root_.Int.sign_mul_natAbs]

/-- Truncation never increases absolute magnitude: `(bitTrunc l z).natAbs ≤ z.natAbs`. -/
theorem natAbs_bitTrunc_le (l : ℕ) (z : ℤ) : (bitTrunc l z).natAbs ≤ z.natAbs := by
  rw [natAbs_bitTrunc]
  exact Nat.div_mul_le_self _ _

/-- When `1 ≤ l` and `z ≠ 0`, `bitTrunc l z` retains the leading `2 ^ (bitLength z - 1)` bit. -/
theorem two_pow_pred_le_natAbs_bitTrunc {l : ℕ} (hl : 1 ≤ l) {z : ℤ} (hz : z ≠ 0) :
    2 ^ (bitLength z - 1) ≤ (bitTrunc l z).natAbs := by
  rw [natAbs_bitTrunc]
  set k := bitLength z
  set d := k - l
  have hk : 1 ≤ k := bitLength_pos_iff.mpr hz
  have hd_le : d ≤ k - 1 := by omega
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 1 - d) * 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le]
  have hpos : 0 < 2 ^ d := by positivity
  have hdiv : 2 ^ (k - 1 - d) ≤ z.natAbs / 2 ^ d := by
    rw [Nat.le_div_iff_mul_le hpos, ← hpow]
    exact two_pow_pred_le_natAbs hz
  calc
    2 ^ (k - 1) = 2 ^ (k - 1 - d) * 2 ^ d := hpow
    _ ≤ (z.natAbs / 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hdiv

/-- For `1 ≤ l`, `bitTrunc l` preserves `Int.sign`. -/
theorem sign_bitTrunc {l : ℕ} (hl : 1 ≤ l) (z : ℤ) : (bitTrunc l z).sign = z.sign := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hpos_nat : 0 < (bitTrunc l z).natAbs :=
      lt_of_lt_of_le (by positivity) (two_pow_pred_le_natAbs_bitTrunc hl hz)
    rw [bitTrunc_eq_sign_mul_div_mul, ← natAbs_bitTrunc]
    have hpos_int : (0 : ℤ) < ((bitTrunc l z).natAbs : ℤ) := _root_.Int.natCast_pos.mpr hpos_nat
    rw [_root_.Int.sign_mul, _root_.Int.sign_eq_one_of_pos hpos_int, mul_one,
      _root_.Int.sign_sign]

/-- For `1 ≤ l`, `bitTrunc l` preserves `PaperLib.Int.bitLength`. -/
theorem bitLength_bitTrunc {l : ℕ} (hl : 1 ≤ l) (z : ℤ) :
    bitLength (bitTrunc l z) = bitLength z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hk : 1 ≤ bitLength z := bitLength_pos_iff.mpr hz
    rw [bitLength_eq_iff hk]
    exact ⟨two_pow_pred_le_natAbs_bitTrunc hl hz,
      (natAbs_bitTrunc_le l z).trans_lt (natAbs_lt_two_pow z)⟩

/-- For `1 ≤ l`, `bitTrunc l z = 0` if and only if `z = 0`. -/
theorem bitTrunc_eq_zero_iff {l : ℕ} (hl : 1 ≤ l) {z : ℤ} : bitTrunc l z = 0 ↔ z = 0 := by
  rw [← bitLength_eq_zero_iff, bitLength_bitTrunc hl, bitLength_eq_zero_iff]

/-- Coarse-after-fine tower absorption: for `l₁ ≤ l₂`, truncating to `l₂` bits and then to `l₁`
bits equals truncating directly to `l₁` bits. -/
theorem bitTrunc_bitTrunc_of_le {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (z : ℤ) :
    bitTrunc l₁ (bitTrunc l₂ z) = bitTrunc l₁ z := by
  rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁
  · simp
  · by_cases hz : z = 0
    · subst hz
      simp
    · have hl₂ : 1 ≤ l₂ := le_trans hl₁ h
      set w := bitTrunc l₂ z
      have hw_sign : w.sign = z.sign := sign_bitTrunc hl₂ z
      have hw_len : bitLength w = bitLength z := bitLength_bitTrunc hl₂ z
      have hw_abs : w.natAbs = (z.natAbs / 2 ^ (bitLength z - l₂)) * 2 ^ (bitLength z - l₂) :=
        natAbs_bitTrunc l₂ z
      set d₁ := bitLength z - l₁
      set d₂ := bitLength z - l₂
      have hd : d₂ ≤ d₁ := Nat.sub_le_sub_left h (bitLength z)
      have hpow : 2 ^ d₁ = 2 ^ d₂ * 2 ^ (d₁ - d₂) := by
        rw [← pow_add, Nat.add_sub_of_le hd]
      have hdiv : w.natAbs / 2 ^ d₁ = z.natAbs / 2 ^ d₁ := by
        rw [hw_abs, hpow, mul_comm (2 ^ d₂),
          Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ d₂), Nat.div_div_eq_div_mul,
          mul_comm (2 ^ (d₁ - d₂))]
      rw [bitTrunc_eq_sign_mul_div_mul l₁ w, hw_sign, hw_len, hdiv,
        ← bitTrunc_eq_sign_mul_div_mul l₁ z]

/-- Idempotence of signed `l`-bit truncation. -/
@[simp, grind =]
theorem bitTrunc_idem (l : ℕ) (z : ℤ) : bitTrunc l (bitTrunc l z) = bitTrunc l z :=
  bitTrunc_bitTrunc_of_le le_rfl z

/-- Coarsening implication: equality at `l₂`-bit precision implies equality at every coarser
`l₁`-bit precision with `l₁ ≤ l₂`. -/
theorem bitTrunc_eq_of_bitTrunc_eq {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) {a b : ℤ}
    (hab : bitTrunc l₂ a = bitTrunc l₂ b) : bitTrunc l₁ a = bitTrunc l₁ b := by
  rw [← bitTrunc_bitTrunc_of_le h a, hab, bitTrunc_bitTrunc_of_le h b]

private lemma bitTrunc_mono_nonneg (l : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bitTrunc l a ≤ bitTrunc l b := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have hb : 0 ≤ b := ha.trans hab
    have hna : a.natAbs ≤ b.natAbs := by omega
    have hlen : bitLength a ≤ bitLength b := bitLength_le_bitLength_of_natAbs_le hna
    rw [bitTrunc_of_nonneg l ha, bitTrunc_of_nonneg l hb]
    exact_mod_cast (by
      rcases hlen.eq_or_lt with heq | hlt
      · rw [heq]
        exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hna)
      · have hb_ne : b ≠ 0 := by
          intro hb0
          subst hb0
          simp at hlt
        have ha_lt : (bitTrunc l a).natAbs < 2 ^ bitLength a :=
          (natAbs_bitTrunc_le l a).trans_lt (natAbs_lt_two_pow a)
        have hpow_le : 2 ^ bitLength a ≤ 2 ^ (bitLength b - 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt hlt)
        have hb_ge : 2 ^ (bitLength b - 1) ≤ (bitTrunc l b).natAbs :=
          two_pow_pred_le_natAbs_bitTrunc hl hb_ne
        rw [← natAbs_bitTrunc l a, ← natAbs_bitTrunc l b]
        exact (ha_lt.trans_le hpow_le).le.trans hb_ge :
      (a.natAbs / 2 ^ (bitLength a - l)) * 2 ^ (bitLength a - l) ≤
        (b.natAbs / 2 ^ (bitLength b - l)) * 2 ^ (bitLength b - l))

/-- Order monotonicity of `PaperLib.Int.bitTrunc l` on `ℤ`. -/
theorem bitTrunc_mono (l : ℕ) : Monotone (bitTrunc l) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact bitTrunc_mono_nonneg l ha hab
  · push Not at ha
    by_cases hb : 0 ≤ b
    · have h1 : bitTrunc l a ≤ 0 := by
        have hneg : 0 ≤ bitTrunc l (-a) := bitTrunc_nonneg (by omega)
        rw [bitTrunc_neg] at hneg
        linarith
      exact h1.trans (bitTrunc_nonneg hb)
    · push Not at hb
      have h := bitTrunc_mono_nonneg l (a := -b) (b := -a) (by omega) (by omega)
      rw [bitTrunc_neg, bitTrunc_neg] at h
      linarith

end BitTrunc

/-! ### 4. Sharp real relative-perturbation bounds -/

section ErrorBounds

private lemma abs_bitTrunc_sub_eq_mod (l : ℕ) (z : ℤ) :
    |(bitTrunc l z : ℝ) - (z : ℝ)| = ((z.natAbs % 2 ^ (bitLength z - l) : ℕ) : ℝ) := by
  rw [abs_sub_comm, ← _root_.Int.cast_sub, abs_intCast_eq_natAbs, natAbs_sub_bitTrunc]

/-- Sharp refined strict relative-error bound for `1 ≤ l` and `z ≠ 0`:
`|(bitTrunc l z : ℝ) - z| < (1 / (2 ^ (l - 1) + 1)) * |z|`. -/
theorem abs_bitTrunc_sub_lt_tight {l : ℕ} (hl : 1 ≤ l) {z : ℤ} (hz : z ≠ 0) :
    |(bitTrunc l z : ℝ) - (z : ℝ)| < (1 / ((2 : ℝ) ^ (l - 1) + 1)) * |(z : ℝ)| := by
  by_cases hkl : bitLength z ≤ l
  · rw [bitTrunc_eq_self_of_bitLength_le hkl, sub_self, abs_zero]
    exact mul_pos (by positivity) (abs_pos.mpr (_root_.Int.cast_ne_zero.mpr hz))
  · push Not at hkl
    set k := bitLength z
    set d := k - l
    set r := z.natAbs % 2 ^ d
    have hd_pos : 0 < 2 ^ d := by positivity
    have hr_lt : r < 2 ^ d := Nat.mod_lt z.natAbs hd_pos
    have hr_le : r ≤ 2 ^ d - 1 := Nat.le_sub_one_of_lt hr_lt
    have hpow_eq : 2 ^ (l - 1) * 2 ^ d = 2 ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hm_split : (bitTrunc l z).natAbs + r = z.natAbs := by
      rw [natAbs_bitTrunc, mul_comm]
      exact Nat.div_add_mod z.natAbs (2 ^ d)
    have htrunc_ge : 2 ^ (k - 1) ≤ (bitTrunc l z).natAbs :=
      two_pow_pred_le_natAbs_bitTrunc hl hz
    have hmul_lt : (2 ^ (l - 1) + 1) * r < z.natAbs := by
      have h1 : 2 ^ (l - 1) * r < 2 ^ (k - 1) := by
        calc
          2 ^ (l - 1) * r ≤ 2 ^ (l - 1) * (2 ^ d - 1) := Nat.mul_le_mul_left _ hr_le
          _ < 2 ^ (l - 1) * 2 ^ d :=
            Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hd_pos Nat.one_pos) (by positivity)
          _ = 2 ^ (k - 1) := hpow_eq
      calc
        (2 ^ (l - 1) + 1) * r = 2 ^ (l - 1) * r + r := by ring
        _ < 2 ^ (k - 1) + r := Nat.add_lt_add_right h1 r
        _ ≤ (bitTrunc l z).natAbs + r := Nat.add_le_add_right htrunc_ge r
        _ = z.natAbs := hm_split
    have hmul_real : (((2 : ℝ) ^ (l - 1) + 1) * (r : ℝ)) < |(z : ℝ)| := by
      rw [abs_intCast_eq_natAbs]
      exact_mod_cast hmul_lt
    rw [abs_bitTrunc_sub_eq_mod, one_div_mul_eq_div, lt_div_iff₀' (by positivity)]
    exact hmul_real

/-- Strict dyadic relative-perturbation bound for `1 ≤ l` and `z ≠ 0`:
`|(bitTrunc l z : ℝ) - z| < (1 / 2 ^ (l - 1)) * |z|`. -/
theorem abs_bitTrunc_sub_lt {l : ℕ} (hl : 1 ≤ l) {z : ℤ} (hz : z ≠ 0) :
    |(bitTrunc l z : ℝ) - (z : ℝ)| < (1 / (2 : ℝ) ^ (l - 1)) * |(z : ℝ)| := by
  refine (abs_bitTrunc_sub_lt_tight hl hz).trans_le ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Unconditional relative-perturbation bound for all `l : ℕ` and `z : ℤ`:
`|(bitTrunc l z : ℝ) - z| ≤ (1 / 2 ^ ((l : ℤ) - 1)) * |z|`. -/
theorem abs_bitTrunc_sub_le (l : ℕ) (z : ℤ) :
    |(bitTrunc l z : ℝ) - (z : ℝ)| ≤ (1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * |(z : ℝ)| := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [bitTrunc_zero_left]
    have hzpow : (1 : ℝ) / (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [hzpow]
    simp only [_root_.Int.cast_zero, zero_sub, abs_neg]
    linarith [abs_nonneg (z : ℝ)]
  · by_cases hz : z = 0
    · subst hz
      simp
    · have hzpow : (2 : ℝ) ^ ((l : ℤ) - 1) = (2 : ℝ) ^ (l - 1) := by
        have hcast : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
        rw [hcast, zpow_natCast]
      rw [hzpow]
      exact (abs_bitTrunc_sub_lt hl hz).le

/-- Non-strict dyadic relative-perturbation bound for `1 ≤ l` and all `z : ℤ`. -/
theorem abs_bitTrunc_sub_le_of_one_le {l : ℕ} (hl : 1 ≤ l) (z : ℤ) :
    |(bitTrunc l z : ℝ) - (z : ℝ)| ≤ (1 / (2 : ℝ) ^ (l - 1)) * |(z : ℝ)| := by
  have hzpow : (2 : ℝ) ^ ((l : ℤ) - 1) = (2 : ℝ) ^ (l - 1) := by
    have hcast : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]
  simpa [hzpow] using abs_bitTrunc_sub_le l z

/-- Sign-split perturbation sandwich for nonnegative integers `0 ≤ z`. -/
theorem bitTrunc_bounds_of_nonneg (l : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    (1 - 1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * (z : ℝ) ≤ (bitTrunc l z : ℝ) ∧
      (bitTrunc l z : ℝ) ≤ (z : ℝ) ∧
      (bitTrunc l z : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * (z : ℝ) := by
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hle : (bitTrunc l z : ℝ) ≤ (z : ℝ) := by exact_mod_cast bitTrunc_le_self_of_nonneg l hz
  have herr := abs_bitTrunc_sub_le l z
  rw [abs_of_nonneg hzR, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at herr
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ ((l : ℤ) - 1) := by positivity
  have hup : (z : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * (z : ℝ) := by
    nlinarith [hpos, hzR]
  refine ⟨?_, hle, hle.trans hup⟩
  linarith

/-- Sign-split perturbation sandwich for negative integers `z < 0`. -/
theorem bitTrunc_bounds_of_neg (l : ℕ) {z : ℤ} (hz : z < 0) :
    (1 + 1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * (z : ℝ) ≤ (z : ℝ) ∧
      (z : ℝ) ≤ (bitTrunc l z : ℝ) ∧
      (bitTrunc l z : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ ((l : ℤ) - 1)) * (z : ℝ) := by
  have hneg : 0 ≤ -z := by omega
  obtain ⟨h1, h2, h3⟩ := bitTrunc_bounds_of_nonneg l hneg
  rw [bitTrunc_neg] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

end ErrorBounds

/-! ### 5. Vector lifting (`bitTruncVec`, `maxBitLength`) -/

section VectorLifting

/-- Componentwise signed `l`-bit truncation of an integer vector `c : ι → ℤ`. -/
def bitTruncVec {ι : Type*} (l : ℕ) (c : ι → ℤ) : ι → ℤ :=
  fun i ↦ bitTrunc l (c i)

/-- Definitional expansion of `PaperLib.Int.bitTruncVec`. -/
theorem bitTruncVec_def {ι : Type*} (l : ℕ) (c : ι → ℤ) :
    bitTruncVec l c = fun i ↦ bitTrunc l (c i) := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.Int.bitTruncVec`. -/
@[simp, grind =]
theorem bitTruncVec_apply {ι : Type*} (l : ℕ) (c : ι → ℤ) (i : ι) :
    bitTruncVec l c i = bitTrunc l (c i) := by
  rfl

/-- Zero-bit vector truncation yields the zero vector. -/
@[simp, grind =]
theorem bitTruncVec_zero_left {ι : Type*} (c : ι → ℤ) : bitTruncVec 0 c = 0 := by
  ext i
  simp

/-- Vector truncation of the zero vector is zero. -/
@[simp, grind =]
theorem bitTruncVec_zero_right {ι : Type*} (l : ℕ) : bitTruncVec l (0 : ι → ℤ) = 0 := by
  ext i
  simp

/-- Vector truncation commutes with negation. -/
@[simp, grind =]
theorem bitTruncVec_neg {ι : Type*} (l : ℕ) (c : ι → ℤ) :
    bitTruncVec l (-c) = -bitTruncVec l c := by
  ext i
  simp

/-- Componentwise tower absorption: for `l₁ ≤ l₂`,
`bitTruncVec l₁ (bitTruncVec l₂ c) = bitTruncVec l₁ c`. -/
theorem bitTruncVec_bitTruncVec_of_le {ι : Type*} {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (c : ι → ℤ) :
    bitTruncVec l₁ (bitTruncVec l₂ c) = bitTruncVec l₁ c := by
  ext i
  exact bitTrunc_bitTrunc_of_le h (c i)

/-- Idempotence of `PaperLib.Int.bitTruncVec`. -/
@[simp, grind =]
theorem bitTruncVec_idem {ι : Type*} (l : ℕ) (c : ι → ℤ) :
    bitTruncVec l (bitTruncVec l c) = bitTruncVec l c :=
  bitTruncVec_bitTruncVec_of_le le_rfl c

/-- Vector coarsening implication: equality at `l₂`-bit precision implies equality at every coarser
`l₁`-bit precision with `l₁ ≤ l₂`. -/
theorem bitTruncVec_eq_of_bitTruncVec_eq {ι : Type*} {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) {a b : ι → ℤ}
    (hab : bitTruncVec l₂ a = bitTruncVec l₂ b) : bitTruncVec l₁ a = bitTruncVec l₁ b := by
  rw [← bitTruncVec_bitTruncVec_of_le h a, hab, bitTruncVec_bitTruncVec_of_le h b]

/-- Maximum integer bit length across all coordinates of a finitely indexed vector `c : ι → ℤ`. -/
def maxBitLength {ι : Type*} [Fintype ι] (c : ι → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ bitLength (c i)

/-- Definitional expansion of `PaperLib.Int.maxBitLength`. -/
theorem maxBitLength_def {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    maxBitLength c = Finset.univ.sup fun i ↦ bitLength (c i) := by
  rfl

/-- The maximum bit length of the zero vector is `0`. -/
@[simp, grind =]
theorem maxBitLength_zero {ι : Type*} [Fintype ι] : maxBitLength (0 : ι → ℤ) = 0 := by
  simp [maxBitLength_def]

/-- Negating a vector preserves its maximum bit length. -/
@[simp, grind =]
theorem maxBitLength_neg {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    maxBitLength (-c) = maxBitLength c := by
  simp [maxBitLength_def]

/-- Every coordinate's bit length is bounded above by `maxBitLength c`. -/
theorem bitLength_le_maxBitLength {ι : Type*} [Fintype ι] (c : ι → ℤ) (i : ι) :
    bitLength (c i) ≤ maxBitLength c :=
  Finset.le_sup (f := fun j ↦ bitLength (c j)) (Finset.mem_univ i)

/-- When `maxBitLength c ≤ l`, componentwise `l`-bit truncation leaves `c` unchanged. -/
theorem bitTruncVec_eq_self_of_maxBitLength_le {ι : Type*} [Fintype ι] {l : ℕ} {c : ι → ℤ}
    (h : maxBitLength c ≤ l) : bitTruncVec l c = c := by
  ext i
  exact bitTrunc_eq_self_of_bitLength_le ((bitLength_le_maxBitLength c i).trans h)

/-- Exact ceiling base-`2` logarithm formula for `PaperLib.Int.maxBitLength` over any nonempty
finite index type: `⌈log₂(max_i (|c_i| + 1))⌉₊ = maxBitLength c`. -/
theorem ceil_logb_two_sup_abs_add_one_eq_maxBitLength {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℤ) :
    ⌈Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(c i : ℝ)| + 1)⌉₊ =
      maxBitLength c := by
  set S := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(c i : ℝ)| + 1
  have h2 : (1 : ℝ) < 2 := by norm_num
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ |(c i : ℝ)| + 1)
    have hS : S = |(c i₀ : ℝ)| + 1 := hi₀
    rw [hS, ceil_logb_two_abs_add_one_eq_bitLength]
    exact bitLength_le_maxBitLength c i₀
  · rw [maxBitLength_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← ceil_logb_two_abs_add_one_eq_bitLength (c i)]
    refine Nat.ceil_mono ?_
    have hpos : (0 : ℝ) < |(c i : ℝ)| + 1 := by positivity
    have hle : |(c i : ℝ)| + 1 ≤ S :=
      Finset.le_sup' (fun j : ι ↦ |(c j : ℝ)| + 1) (Finset.mem_univ i)
    exact Real.logb_le_logb_of_le h2 hpos hle

end VectorLifting

/-! ### 6. Concrete examples and worst-case sharpness witnesses -/

section SharpnessWitnesses

/-- Concrete example: `2`-bit signed truncation of `-5 = -(4 + 1)` equals `-4`. -/
theorem bitTrunc_two_neg_five : bitTrunc 2 (-5) = -4 := by
  have h5 : bitLength 5 = 3 := by
    rw [bitLength_eq_iff (by decide)]
    decide
  rw [bitTrunc_neg, bitTrunc_of_nonneg 2 (by omega), h5]
  decide

/-- Concrete example: `2`-bit signed truncation of `23 = 16 + 4 + 2 + 1` equals `16`. -/
theorem bitTrunc_two_twentyThree : bitTrunc 2 23 = 16 := by
  have h23 : bitLength 23 = 5 := by
    rw [bitLength_eq_iff (by decide)]
    decide
  rw [bitTrunc_of_nonneg 2 (by omega), h23]
  decide

/-- Concrete example: `1`-bit signed truncation of `3 = 2 + 1` equals `2`. -/
theorem bitTrunc_one_three : bitTrunc 1 3 = 2 := by
  have h3 : bitLength 3 = 2 := by
    rw [bitLength_eq_iff (by decide)]
    decide
  rw [bitTrunc_of_nonneg 1 (by omega), h3]
  decide

/-- Extremal `k`-bit integer witness `z_{l, k} = 2 ^ (k - 1) + 2 ^ (k - l) - 1` maximizing the
truncation remainder `2 ^ (k - l) - 1` while minimizing the top `l`-bit prefix `2 ^ (k - 1)`. -/
def bitTruncWitness (l k : ℕ) : ℤ :=
  ((2 ^ (k - 1) + 2 ^ (k - l) - 1 : ℕ) : ℤ)

/-- Definitional expansion of `PaperLib.Int.bitTruncWitness`. -/
theorem bitTruncWitness_def (l k : ℕ) :
    bitTruncWitness l k = ((2 ^ (k - 1) + 2 ^ (k - l) - 1 : ℕ) : ℤ) := by
  rfl

/-- For `1 ≤ l` and `l + 1 ≤ k`, `bitTruncWitness l k` has exact bit length `k`. -/
theorem bitLength_bitTruncWitness {l k : ℕ} (hl : 1 ≤ l) (hk : l + 1 ≤ k) :
    bitLength (bitTruncWitness l k) = k := by
  rw [bitLength_eq_iff (by omega), bitTruncWitness_def, _root_.Int.natAbs_natCast]
  have h1 : 1 ≤ 2 ^ (k - l) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ (k - l) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, Nat.pow_succ, Nat.mul_two]
  omega

/-- For `1 ≤ l` and `l + 1 ≤ k`, `bitTrunc l (bitTruncWitness l k) = 2 ^ (k - 1)`. -/
theorem bitTrunc_bitTruncWitness {l k : ℕ} (hl : 1 ≤ l) (hk : l + 1 ≤ k) :
    bitTrunc l (bitTruncWitness l k) = (2 : ℤ) ^ (k - 1) := by
  have hnonneg : 0 ≤ bitTruncWitness l k := by
    rw [bitTruncWitness_def]
    exact _root_.Int.natCast_nonneg _
  rw [bitTrunc_of_nonneg l hnonneg, bitLength_bitTruncWitness hl hk, bitTruncWitness_def,
    _root_.Int.natAbs_natCast]
  set d := k - l
  have hd_pos : 0 < 2 ^ d := by positivity
  have hpow : 2 ^ (k - 1) = 2 ^ (l - 1) * 2 ^ d := by
    rw [← pow_add]
    congr 1
    omega
  have hval : 2 ^ (k - 1) + 2 ^ d - 1 = (2 ^ d - 1) + 2 ^ (l - 1) * 2 ^ d := by
    rw [hpow]
    omega
  have hdiv : (2 ^ (k - 1) + 2 ^ d - 1) / 2 ^ d = 2 ^ (l - 1) := by
    rw [hval, Nat.add_mul_div_right _ _ hd_pos,
      Nat.div_eq_of_lt (Nat.sub_lt hd_pos Nat.one_pos), zero_add]
  rw [hdiv, ← hpow]
  norm_cast

/-- Exact absolute truncation error `2 ^ (k - l) - 1` on `bitTruncWitness l k`. -/
theorem abs_bitTrunc_sub_bitTruncWitness {l k : ℕ} (hl : 1 ≤ l) (hk : l + 1 ≤ k) :
    |(bitTrunc l (bitTruncWitness l k) : ℝ) - (bitTruncWitness l k : ℝ)| =
      (2 : ℝ) ^ (k - l) - 1 := by
  rw [bitTrunc_bitTruncWitness hl hk, bitTruncWitness_def]
  have h1 : 1 ≤ 2 ^ (k - l) := Nat.one_le_pow _ _ (by decide)
  have hcast : ((2 ^ (k - 1) + 2 ^ (k - l) - 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - l) - 1 := by
    rw [Nat.cast_sub (h1.trans (Nat.le_add_left _ _)), Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [_root_.Int.cast_pow, _root_.Int.cast_ofNat, _root_.Int.cast_natCast, hcast, abs_sub_comm]
  have hsub : (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - l) - 1 - (2 : ℝ) ^ (k - 1) =
      (2 : ℝ) ^ (k - l) - 1 := by ring
  rw [hsub, abs_of_nonneg]
  have h1R : (1 : ℝ) ≤ (2 : ℝ) ^ (k - l) := by exact_mod_cast h1
  linarith

/-- Relative to the truncated leading-bit value `bitTrunc l (bitTruncWitness l k) = 2 ^ (k - 1)`,
the truncation error equals `1 / 2 ^ (l - 1) - 1 / 2 ^ (k - 1)`, approaching `1 / 2 ^ (l - 1)`
arbitrarily closely as `k → ∞`. -/
theorem rel_err_trunc_bitTruncWitness {l k : ℕ} (hl : 1 ≤ l) (hk : l + 1 ≤ k) :
    |(bitTrunc l (bitTruncWitness l k) : ℝ) - (bitTruncWitness l k : ℝ)| /
        |(bitTrunc l (bitTruncWitness l k) : ℝ)| =
      1 / (2 : ℝ) ^ (l - 1) - 1 / (2 : ℝ) ^ (k - 1) := by
  rw [abs_bitTrunc_sub_bitTruncWitness hl hk, bitTrunc_bitTruncWitness hl hk]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hcast : (((2 : ℤ) ^ (k - 1) : ℤ) : ℝ) = (2 : ℝ) ^ (k - 1) := by push_cast; rfl
  rw [hcast, abs_of_pos hpos]
  have hpow : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (l - 1) * (2 : ℝ) ^ (k - l) := by
    rw [← pow_add]
    congr 1
    omega
  rw [sub_div, hpow]
  have hd_ne : (2 : ℝ) ^ (k - l) ≠ 0 := by positivity
  have hl_ne : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
  field_simp [hd_ne, hl_ne]

/-- Asymptotic tightness of `1 / 2 ^ (l - 1)` on `bitTruncWitness l k`: for every `1 ≤ l` and
`δ > 0`, some `k ≥ l + 1` achieves relative error strictly above `1 / 2 ^ (l - 1) - δ` with
respect to `bitTrunc l`. -/
theorem exists_bitTruncWitness_gt_sub {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k ≥ l + 1,
      1 / (2 : ℝ) ^ (l - 1) - δ <
        |(bitTrunc l (bitTruncWitness l k) : ℝ) - (bitTruncWitness l k : ℝ)| /
          |(bitTrunc l (bitTruncWitness l k) : ℝ)| := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (l + 1) (m + 1), le_max_left _ _, ?_⟩
  set k := max (l + 1) (m + 1)
  have hk : l + 1 ≤ k := le_max_left _ _
  have hkm : m ≤ k - 1 := by omega
  rw [rel_err_trunc_bitTruncWitness hl hk]
  have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ (k - 1) := by
    have hnat : m < 2 ^ (k - 1) := lt_of_lt_of_le m.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) hkm)
    exact_mod_cast hnat
  have hinv_lt : 1 / (2 : ℝ) ^ (k - 1) < δ := by
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    rw [div_lt_iff₀ hpos_pow]
    have h1 : 1 < δ * (m : ℝ) := (div_lt_iff₀' hδ).mp hm
    nlinarith
  linarith

/-- Dyadic exponent sharpness: for every `2 ≤ l` and `l + 2 ≤ k`, `bitTruncWitness l k` strictly
exceeds `(1 / 2 ^ l) * |z|`, showing that the dyadic exponent `l - 1` in
`PaperLib.Int.abs_bitTrunc_sub_lt` cannot be improved to `l`. -/
theorem two_pow_inv_lt_abs_bitTrunc_sub_bitTruncWitness {l k : ℕ} (hl : 2 ≤ l) (hk : l + 2 ≤ k) :
    (1 / (2 : ℝ) ^ l) * |(bitTruncWitness l k : ℝ)| <
      |(bitTrunc l (bitTruncWitness l k) : ℝ) - (bitTruncWitness l k : ℝ)| := by
  have hl1 : 1 ≤ l := by omega
  have hk1 : l + 1 ≤ k := by omega
  rw [abs_bitTrunc_sub_bitTruncWitness hl1 hk1, bitTruncWitness_def, _root_.Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hd_le : 2 ^ (k - l) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl_le : 2 ^ l ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_k1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
    have hk2 : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hk2, Nat.pow_succ, Nat.mul_two]
  have hpow_k : 2 ^ k = 2 ^ l * 2 ^ (k - l) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 1 ≤ 2 ^ (k - l) := Nat.one_le_pow _ _ (by decide)
  have hnat_lt : 2 ^ (k - 1) + 2 ^ (k - l) - 1 < 2 ^ l * (2 ^ (k - l) - 1) := by
    have hmul : 2 ^ l * (2 ^ (k - l) - 1) = 2 ^ k - 2 ^ l := by
      rw [Nat.mul_sub_one, ← hpow_k]
    have hk_split : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Nat.pow_succ, Nat.mul_two]
    omega
  have hreal_lt : ((2 ^ (k - 1) + 2 ^ (k - l) - 1 : ℕ) : ℝ) <
      (2 : ℝ) ^ l * ((2 : ℝ) ^ (k - l) - 1) := by
    have hrhs : ((2 ^ l * (2 ^ (k - l) - 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ l * ((2 : ℝ) ^ (k - l) - 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hrhs]
    exact_mod_cast hnat_lt
  rw [one_div_mul_eq_div, div_lt_iff₀' (by positivity)]
  exact hreal_lt

end SharpnessWitnesses

end PaperLib.Int
