/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat

import Mathlib.Tactic.Positivity

/-!
# Fast Binary-Decimal Floating-Point Conversion and 128-Bit Power-of-Five Tables

This module formalizes the core arithmetic primitives, bit-width bounds, fallback predicates,
bitwise reduction identities, and 128-bit power-of-five and reciprocal lookup tables used in
Lemire's fast binary-decimal floating-point conversion algorithm, connecting directly to the
IEEE-754 binary interchange formats `FloatingPoint.binary32Format` and
`FloatingPoint.binary64Format` from `PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FloatingPoint.leadingZeros64`, `PaperLib.FloatingPoint.normalizeSignificand64`,
  `PaperLib.FloatingPoint.truncatedProduct128`: 64-bit unsigned leading-zero count, normalized
  64-bit significand $v = 2^l w \in [2^{63}, 2^{64})$, and 128-bit truncated product
  $(t \cdot v) / 2^{64}$.
* `PaperLib.FloatingPoint.binarySignificand64`, `PaperLib.FloatingPoint.binarySignificand32`:
  55-bit (`binary64Format.precision + 2`) and 26-bit (`binary32Format.precision + 2`) extended
  significand extractors.
* `PaperLib.FloatingPoint.needsFallback64`, `PaperLib.FloatingPoint.needsFallback32`,
  `PaperLib.FloatingPoint.computeSignificandWithFallback64`,
  `PaperLib.FloatingPoint.computeSignificandNoFallback64`,
  `PaperLib.FloatingPoint.computeSignificandWithFallback32`,
  `PaperLib.FloatingPoint.computeSignificandNoFallback32`: computable 64-bit and 32-bit fallback
  predicates and significand evaluators with and without fallback.
* `PaperLib.FloatingPoint.powerFiveTop128`, `PaperLib.FloatingPoint.lemireTableNat`,
  `PaperLib.FloatingPoint.lemireTable`, `PaperLib.FloatingPoint.truncatedPowerFiveTableNat`,
  `PaperLib.FloatingPoint.truncatedPowerFiveTable`: 128-bit truncated power-of-five and rounded
  reciprocal lookup tables over `ℕ` and `ℤ`.

## Main results

* `PaperLib.FloatingPoint.mul_ten_zpow_neg_343_lt`,
  `PaperLib.FloatingPoint.mul_ten_zpow_neg_343_lt_smallestSubnormal_binary64`,
  `PaperLib.FloatingPoint.mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow`: decimal subnormal
  underflow bound $w \cdot 10^{-343} < 2^{-1074} = x_{\mathrm{sub},\min}$ for `binary64Format`
  whenever $w < 2^{64}$, and the exact scaling identity $m \cdot 10^q = (m \cdot 5^q) \cdot 2^q$.
* `PaperLib.FloatingPoint.two_pow_63_le_normalizeSignificand64`,
  `PaperLib.FloatingPoint.normalizeSignificand64_lt_two_pow_64`,
  `PaperLib.FloatingPoint.two_pow_126_le_truncatedProduct128`,
  `PaperLib.FloatingPoint.truncatedProduct128_lt_two_pow_128`: range enclosures for 64-bit
  normalization and 128-bit truncated products.
* `PaperLib.FloatingPoint.isBinaryFloat_binarySignificand64_mul_zpow`,
  `PaperLib.FloatingPoint.isBinaryFloat_binarySignificand32_mul_zpow`: membership of scaled
  extracted significands in the extended `IsBinaryFloat` grids.
* `PaperLib.FloatingPoint.truncatedProduct128_emod_two_pow_73_eq_iff`,
  `PaperLib.FloatingPoint.not_needsFallback64_of_emod_lt`,
  `PaperLib.FloatingPoint.not_needsFallback32_of_emod_lt`: reduction of 32-bit and 64-bit
  fallback checks to $(T(q) \cdot v) \bmod 2^{137} \ge 2^{137} - 2^{64}$.
* `PaperLib.FloatingPoint.two_pow_127_le_powerFiveTop128`,
  `PaperLib.FloatingPoint.powerFiveTop128_lt_two_pow_128`,
  `PaperLib.FloatingPoint.two_pow_127_le_truncatedPowerFiveTable`,
  `PaperLib.FloatingPoint.truncatedPowerFiveTable_lt_two_pow_128`,
  `PaperLib.FloatingPoint.two_pow_127_le_lemireTable`: unconditional $[2^{127}, 2^{128})$ and
  positivity bounds for the 128-bit lookup tables.

## References

* D. Lemire, *Number parsing at a gigabyte per second*, Software: Practice and Experience 51(8),
  1700–1727 (2021).
* IEEE Computer Society, *IEEE Standard for Floating-Point Arithmetic (IEEE Std 754-2019)*,
  IEEE (2019), doi:10.1109/ieeestd.2019.8766229.
* J.-M. Muller, N. Brunie, F. de Dinechin, C.-P. Jeannerod, M. Joldeş, V. Lefèvre,
  G. Melquiond, N. Revol, and S. Torres, *Handbook of Floating-Point Arithmetic*, 2nd ed.,
  Birkhäuser (2018), doi:10.1007/978-3-319-76526-6.
* R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*, Cambridge University Press
  (2010), doi:10.1017/cbo9780511921698.
* W. D. Clinger, *How to read floating point numbers accurately*, ACM SIGPLAN Notices (2004),
  doi:10.1145/989393.989430.
* G. L. Steele and J. L. White, *How to print floating-point numbers accurately*, ACM SIGPLAN
  Notices (2004), doi:10.1145/989393.989431.
* Noble Mushtak, Daniel Lemire, *Fast Number Parsing Without Fallback*, arXiv:2212.06644 (2022)
  (source licensed under CC BY 4.0).

## Tags

floating-point, binary-decimal conversion, IEEE-754, Lemire algorithm, power-of-five table
-/

public section

namespace PaperLib.FloatingPoint

open _root_.FloatingPoint

/-! ### Decimal Subnormal Underflow and Base-10 Scaling -/

private theorem two_pow_795_lt_five_pow_343 : (2 : ℝ) ^ (795 : ℕ) < (5 : ℝ) ^ (343 : ℕ) := by
  have h1 : (2 : ℝ) ^ (160 : ℕ) < (5 : ℝ) ^ (69 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (155 : ℕ) < (5 : ℝ) ^ (67 : ℕ) := by norm_num
  have h795 : (795 : ℕ) = 160 * 4 + 155 := by decide
  have h343 : (343 : ℕ) = 69 * 4 + 67 := by decide
  rw [h795, h343, pow_add, pow_add, pow_mul, pow_mul]
  have hpow4 : ((2 : ℝ) ^ (160 : ℕ)) ^ 4 < ((5 : ℝ) ^ (69 : ℕ)) ^ 4 := by gcongr
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (155 : ℕ) := by positivity
  calc
    ((2 : ℝ) ^ (160 : ℕ)) ^ 4 * (2 : ℝ) ^ (155 : ℕ)
      < ((5 : ℝ) ^ (69 : ℕ)) ^ 4 * (2 : ℝ) ^ (155 : ℕ) := mul_lt_mul_of_pos_right hpow4 hpos2
    _ < ((5 : ℝ) ^ (69 : ℕ)) ^ 4 * (5 : ℝ) ^ (67 : ℕ) := by
      gcongr

/-- For every integer `w < 2 ^ 64`, we have `w * 10 ^ (-343 : ℤ) < 2 ^ (-1074 : ℤ)` in `ℝ`. -/
theorem mul_ten_zpow_neg_343_lt {w : ℤ} (hw : w < 2 ^ 64) :
    (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < (2 : ℝ) ^ (-1074 : ℤ) := by
  have hwR : (w : ℝ) < (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hw
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (343 : ℕ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1074 : ℕ) := by positivity
  have hz343 : (10 : ℝ) ^ (-343 : ℤ) = ((10 : ℝ) ^ (343 : ℕ))⁻¹ := by
    rw [show (-343 : ℤ) = -((343 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hz1074 : (2 : ℝ) ^ (-1074 : ℤ) = ((2 : ℝ) ^ (1074 : ℕ))⁻¹ := by
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [hz343, hz1074]
  have hstep : (w : ℝ) * ((10 : ℝ) ^ (343 : ℕ))⁻¹ <
      (2 : ℝ) ^ (64 : ℕ) * ((10 : ℝ) ^ (343 : ℕ))⁻¹ :=
    mul_lt_mul_of_pos_right hwR (inv_pos.mpr h10pos)
  refine lt_trans hstep ?_
  rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ h10pos h2pos, one_mul]
  have h10 : (10 : ℝ) = (2 : ℝ) * (5 : ℝ) := by norm_num
  have hadd1 : (64 : ℕ) + 1074 = 343 + 795 := by decide
  calc
    (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (1074 : ℕ)
      = (2 : ℝ) ^ (64 + 1074) := (pow_add 2 64 1074).symm
    _ = (2 : ℝ) ^ (343 + 795) := by rw [hadd1]
    _ = (2 : ℝ) ^ (343 : ℕ) * (2 : ℝ) ^ (795 : ℕ) := pow_add 2 343 795
    _ < (2 : ℝ) ^ (343 : ℕ) * (5 : ℝ) ^ (343 : ℕ) :=
        mul_lt_mul_of_pos_left two_pow_795_lt_five_pow_343 (by positivity)
    _ = (10 : ℝ) ^ (343 : ℕ) := by rw [h10, mul_pow]

/-- For every integer `w < 2 ^ 64`, `w * 10 ^ (-343 : ℤ)` lies strictly below the smallest
positive subnormal value `smallestSubnormal binary64Format` (`2 ^ (-1074)`) of IEEE-754
`binary64`. -/
theorem mul_ten_zpow_neg_343_lt_smallestSubnormal_binary64 {w : ℤ} (hw : w < 2 ^ 64) :
    (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < smallestSubnormal binary64Format := by
  have hsub : smallestSubnormal binary64Format = (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [smallestSubnormal_def, binary64Format_def, BinaryFormat.minNormalExponent_def]
    norm_num
  rw [hsub]
  exact mul_ten_zpow_neg_343_lt hw

/-- Real decimal-to-binary scaling identity `m * 10 ^ q = (m * 5 ^ q) * 2 ^ q`. -/
theorem mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow (m : ℝ) (q : ℤ) :
    m * (10 : ℝ) ^ q = (m * (5 : ℝ) ^ q) * (2 : ℝ) ^ q := by
  have h10 : (10 : ℝ) = (5 : ℝ) * (2 : ℝ) := by norm_num
  rw [h10, mul_zpow, mul_assoc]

/-! ### Normalization and 128-Bit Truncated Multiplication -/

/-- Number of leading zero bits of an integer `w` treated as an unsigned 64-bit word, returning `64`
when `w ≤ 0` and `63 - Nat.log2 w.natAbs` when `0 < w`. -/
@[expose] def leadingZeros64 (w : ℤ) : ℕ :=
  if w ≤ 0 then 64 else 63 - Nat.log2 w.natAbs

/-- Definitional expansion of `PaperLib.FloatingPoint.leadingZeros64`. -/
theorem leadingZeros64_def (w : ℤ) :
    leadingZeros64 w = if w ≤ 0 then 64 else 63 - Nat.log2 w.natAbs :=
  rfl

/-- On nonpositive integers `w ≤ 0`, `leadingZeros64 w` equals `64`. -/
@[simp, grind =]
theorem leadingZeros64_of_nonpos {w : ℤ} (hw : w ≤ 0) :
    leadingZeros64 w = 64 := by
  simp only [leadingZeros64_def, hw, ↓reduceIte]

/-- On positive integers `0 < w`, `leadingZeros64 w` equals `63 - Nat.log2 w.natAbs`. -/
@[simp, grind =]
theorem leadingZeros64_of_pos {w : ℤ} (hw : 0 < w) :
    leadingZeros64 w = 63 - Nat.log2 w.natAbs := by
  simp only [leadingZeros64_def, not_le.mpr hw, ↓reduceIte]

/-- For `1 ≤ w < 2 ^ 64`, `leadingZeros64 w + Nat.log2 w.natAbs = 63`. -/
theorem leadingZeros64_add_log2 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    leadingZeros64 w + Nat.log2 w.natAbs = 63 := by
  have hpos : 0 < w := lt_of_lt_of_le (by omega) hw1
  have hne : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hpos)
  have hlt : w.natAbs < 2 ^ 64 := by omega
  have hlog : Nat.log2 w.natAbs < 64 := (Nat.log2_lt hne).mpr hlt
  rw [leadingZeros64_of_pos hpos]
  omega

/-- For `1 ≤ w < 2 ^ 64`, the leading-zero count satisfies `leadingZeros64 w ≤ 63`. -/
theorem leadingZeros64_le_63 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    leadingZeros64 w ≤ 63 :=
  Nat.le.intro (leadingZeros64_add_log2 hw1 hw2)

/-- Normalizes a 64-bit integer significand `w` by shifting left by `leadingZeros64 w` bits:
`2 ^ leadingZeros64 w * w`. -/
@[expose] def normalizeSignificand64 (w : ℤ) : ℤ :=
  2 ^ leadingZeros64 w * w

/-- Definitional expansion of `PaperLib.FloatingPoint.normalizeSignificand64`. -/
theorem normalizeSignificand64_def (w : ℤ) :
    normalizeSignificand64 w = 2 ^ leadingZeros64 w * w :=
  rfl

/-- For `1 ≤ w < 2 ^ 64`, the normalized significand satisfies
`2 ^ 63 ≤ normalizeSignificand64 w`. -/
theorem two_pow_63_le_normalizeSignificand64 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    2 ^ 63 ≤ normalizeSignificand64 w := by
  have hpos : 0 < w := lt_of_lt_of_le (by omega) hw1
  have hne : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hpos)
  have hlog_le : (2 : ℤ) ^ Nat.log2 w.natAbs ≤ w := by
    have hnat : 2 ^ Nat.log2 w.natAbs ≤ w.natAbs := Nat.log2_self_le hne
    have hcast : ((2 ^ Nat.log2 w.natAbs : ℕ) : ℤ) ≤ (w.natAbs : ℤ) := Int.ofNat_le.mpr hnat
    rwa [Nat.cast_pow, Int.natAbs_of_nonneg hpos.le] at hcast
  have hsum := leadingZeros64_add_log2 hw1 hw2
  rw [normalizeSignificand64_def]
  calc
    (2 : ℤ) ^ 63 = (2 : ℤ) ^ (leadingZeros64 w + Nat.log2 w.natAbs) := by rw [hsum]
    _ = (2 : ℤ) ^ leadingZeros64 w * (2 : ℤ) ^ Nat.log2 w.natAbs := pow_add 2 _ _
    _ ≤ (2 : ℤ) ^ leadingZeros64 w * w := mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- For `1 ≤ w < 2 ^ 64`, the normalized significand satisfies
`normalizeSignificand64 w < 2 ^ 64`. -/
theorem normalizeSignificand64_lt_two_pow_64 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    normalizeSignificand64 w < 2 ^ 64 := by
  have hpos : 0 < w := lt_of_lt_of_le (by omega) hw1
  have hlt_log : w < (2 : ℤ) ^ (Nat.log2 w.natAbs + 1) := by
    have hnat : w.natAbs < 2 ^ (Nat.log2 w.natAbs + 1) := Nat.lt_log2_self
    have hcast : (w.natAbs : ℤ) < ((2 ^ (Nat.log2 w.natAbs + 1) : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Int.natAbs_of_nonneg hpos.le] at hcast
  have hsum := leadingZeros64_add_log2 hw1 hw2
  rw [normalizeSignificand64_def]
  calc
    (2 : ℤ) ^ leadingZeros64 w * w
      < (2 : ℤ) ^ leadingZeros64 w * (2 : ℤ) ^ (Nat.log2 w.natAbs + 1) :=
        mul_lt_mul_of_pos_left hlt_log (by positivity)
    _ = (2 : ℤ) ^ (leadingZeros64 w + (Nat.log2 w.natAbs + 1)) := (pow_add 2 _ _).symm
    _ = (2 : ℤ) ^ 64 := by rw [← add_assoc, hsum]

/-- For `1 ≤ w`, the normalized significand `normalizeSignificand64 w` is strictly positive. -/
theorem normalizeSignificand64_pos {w : ℤ} (hw : 1 ≤ w) : 0 < normalizeSignificand64 w := by
  rw [normalizeSignificand64_def]
  positivity

/-- The 128-bit truncated product `(t * v) / 2 ^ 64` using Euclidean integer division. -/
@[expose] def truncatedProduct128 (t v : ℤ) : ℤ :=
  (t * v) / 2 ^ 64

/-- Definitional expansion of `PaperLib.FloatingPoint.truncatedProduct128`. -/
theorem truncatedProduct128_def (t v : ℤ) :
    truncatedProduct128 t v = (t * v) / 2 ^ 64 :=
  rfl

/-- If `2 ^ 127 ≤ t` and `2 ^ 63 ≤ v`, then `2 ^ 126 ≤ truncatedProduct128 t v`. -/
theorem two_pow_126_le_truncatedProduct128 {t v : ℤ} (ht : 2 ^ 127 ≤ t) (hv : 2 ^ 63 ≤ v) :
    2 ^ 126 ≤ truncatedProduct128 t v := by
  rw [truncatedProduct128_def]
  have hmul : (2 : ℤ) ^ 126 * (2 : ℤ) ^ 64 ≤ t * v := by
    have hpow : (2 : ℤ) ^ 126 * (2 : ℤ) ^ 64 = (2 : ℤ) ^ 127 * (2 : ℤ) ^ 63 := by ring
    rw [hpow]
    exact mul_le_mul ht hv (by positivity) (le_trans (by positivity) ht)
  exact (Int.le_ediv_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hmul)

/-- If `t < 2 ^ 128` and `0 ≤ v < 2 ^ 64`, then `truncatedProduct128 t v < 2 ^ 128`. -/
theorem truncatedProduct128_lt_two_pow_128 {t v : ℤ}
    (ht : t < 2 ^ 128) (hv0 : 0 ≤ v) (hv : v < 2 ^ 64) :
    truncatedProduct128 t v < 2 ^ 128 := by
  rw [truncatedProduct128_def]
  refine Int.ediv_lt_of_lt_mul (by positivity) ?_
  by_cases ht0 : t ≤ 0
  · have hnonpos : t * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 hv0
    exact lt_of_le_of_lt hnonpos (by positivity)
  · rcases eq_or_lt_of_le hv0 with rfl | hvpos
    · simp only [mul_zero]; positivity
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hvpos)
        (mul_le_mul_of_nonneg_left hv.le (by positivity))

/-! ### Extended Binary Significand Extraction and IEEE-754 Format Bridges -/

private theorem isBinaryFloat_add_two_of_bounds {p : ℕ} {s : ℤ}
    (hlo : 2 ^ p ≤ s) (hhi : s < 2 ^ (p + 2)) (k : ℤ) :
    IsBinaryFloat (p + 2) ((s : ℝ) * (2 : ℝ) ^ k) := by
  rw [isBinaryFloat_iff]
  have h0 : 0 ≤ s := le_trans (by positivity) hlo
  rcases lt_or_ge s (2 ^ (p + 1)) with hlt | hge
  · refine Or.inr ⟨k + p, 2 * s, ?_, ?_, ?_⟩
    · have h2s : (2 : ℤ) ^ (p + 1) ≤ 2 * s := by rw [pow_succ']; omega
      have hcast : ((2 ^ (p + 1) : ℕ) : ℤ) ≤ ((2 * s).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; exact_mod_cast h2s
      exact_mod_cast hcast
    · have h2s : 2 * s < (2 : ℤ) ^ (p + 2) := by rw [pow_succ']; omega
      have hcast : ((2 * s).natAbs : ℤ) < ((2 ^ (p + 2) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; exact_mod_cast h2s
      exact_mod_cast hcast
    · push_cast
      have hpow : (2 : ℝ) ^ (k + (p : ℤ) + 1 - ((p : ℤ) + 2)) = (2 : ℝ) ^ (k - 1) := by
        congr 1; ring
      rw [hpow, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
  · refine Or.inr ⟨k + (p + 1), s, ?_, ?_, ?_⟩
    · have hcast : ((2 ^ (p + 1) : ℕ) : ℤ) ≤ (s.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg h0]; exact_mod_cast hge
      exact_mod_cast hcast
    · have hcast : (s.natAbs : ℤ) < ((2 ^ (p + 2) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg h0]; exact_mod_cast hhi
      exact_mod_cast hcast
    · congr 2
      push_cast
      ring

/-- Extracts the 55-bit (`binary64Format.precision + 2`) binary significand `z / 2 ^ 73` from a
128-bit product `z`. -/
@[expose] def binarySignificand64 (z : ℤ) : ℤ :=
  z / 2 ^ 73

/-- Definitional expansion of `PaperLib.FloatingPoint.binarySignificand64`. -/
theorem binarySignificand64_def (z : ℤ) :
    binarySignificand64 z = z / 2 ^ 73 :=
  rfl

/-- Exact 73-bit division-remainder decomposition
`2 ^ 73 * binarySignificand64 z + z % 2 ^ 73 = z`. -/
theorem two_pow_73_mul_binarySignificand64_add_emod (z : ℤ) :
    2 ^ 73 * binarySignificand64 z + z % 2 ^ 73 = z := by
  rw [binarySignificand64_def, Int.mul_ediv_add_emod]

/-- When `2 ^ 126 ≤ z`, the extracted 64-bit-float significand satisfies
`2 ^ binary64Format.precision ≤ binarySignificand64 z`
(i.e., `2 ^ 53 ≤ binarySignificand64 z`). -/
theorem two_pow_le_binarySignificand64 {z : ℤ} (hz : 2 ^ 126 ≤ z) :
    2 ^ binary64Format.precision ≤ binarySignificand64 z := by
  rw [binarySignificand64_def, binary64Format_def, BinaryFormat.precision_def]
  refine (Int.le_ediv_iff_mul_le (by positivity)).mpr ?_
  norm_num at *
  omega

/-- When `z < 2 ^ 128`, the extracted 64-bit-float significand satisfies
`binarySignificand64 z < 2 ^ (binary64Format.precision + 2)`
(i.e., `binarySignificand64 z < 2 ^ 55`). -/
theorem binarySignificand64_lt_two_pow {z : ℤ} (hz : z < 2 ^ 128) :
    binarySignificand64 z < 2 ^ (binary64Format.precision + 2) := by
  rw [binarySignificand64_def, binary64Format_def, BinaryFormat.precision_def]
  refine Int.ediv_lt_of_lt_mul (by positivity) ?_
  norm_num at *
  omega

/-- When `2 ^ 126 ≤ z < 2 ^ 128`, any binary scaling `(binarySignificand64 z : ℝ) * 2 ^ k`
belongs to the extended `(binary64Format.precision + 2)`-bit grid `IsBinaryFloat 55`. -/
theorem isBinaryFloat_binarySignificand64_mul_zpow {z : ℤ} (hlo : 2 ^ 126 ≤ z)
    (hhi : z < 2 ^ 128) (k : ℤ) :
    IsBinaryFloat (binary64Format.precision + 2)
      ((binarySignificand64 z : ℝ) * (2 : ℝ) ^ k) :=
  isBinaryFloat_add_two_of_bounds
    (two_pow_le_binarySignificand64 hlo) (binarySignificand64_lt_two_pow hhi) k

/-- Extracts the 26-bit (`binary32Format.precision + 2`) binary significand `z / 2 ^ 102` from a
128-bit product `z`. -/
@[expose] def binarySignificand32 (z : ℤ) : ℤ :=
  z / 2 ^ 102

/-- Definitional expansion of `PaperLib.FloatingPoint.binarySignificand32`. -/
theorem binarySignificand32_def (z : ℤ) :
    binarySignificand32 z = z / 2 ^ 102 :=
  rfl

/-- Exact 102-bit division-remainder decomposition
`2 ^ 102 * binarySignificand32 z + z % 2 ^ 102 = z`. -/
theorem two_pow_102_mul_binarySignificand32_add_emod (z : ℤ) :
    2 ^ 102 * binarySignificand32 z + z % 2 ^ 102 = z := by
  rw [binarySignificand32_def, Int.mul_ediv_add_emod]

/-- When `2 ^ 126 ≤ z`, the extracted 32-bit-float significand satisfies
`2 ^ binary32Format.precision ≤ binarySignificand32 z`
(i.e., `2 ^ 24 ≤ binarySignificand32 z`). -/
theorem two_pow_le_binarySignificand32 {z : ℤ} (hz : 2 ^ 126 ≤ z) :
    2 ^ binary32Format.precision ≤ binarySignificand32 z := by
  rw [binarySignificand32_def, binary32Format_def, BinaryFormat.precision_def]
  refine (Int.le_ediv_iff_mul_le (by positivity)).mpr ?_
  norm_num at *
  omega

/-- When `z < 2 ^ 128`, the extracted 32-bit-float significand satisfies
`binarySignificand32 z < 2 ^ (binary32Format.precision + 2)`
(i.e., `binarySignificand32 z < 2 ^ 26`). -/
theorem binarySignificand32_lt_two_pow {z : ℤ} (hz : z < 2 ^ 128) :
    binarySignificand32 z < 2 ^ (binary32Format.precision + 2) := by
  rw [binarySignificand32_def, binary32Format_def, BinaryFormat.precision_def]
  refine Int.ediv_lt_of_lt_mul (by positivity) ?_
  norm_num at *
  omega

/-- When `2 ^ 126 ≤ z < 2 ^ 128`, any binary scaling `(binarySignificand32 z : ℝ) * 2 ^ k`
belongs to the extended `(binary32Format.precision + 2)`-bit grid `IsBinaryFloat 26`. -/
theorem isBinaryFloat_binarySignificand32_mul_zpow {z : ℤ} (hlo : 2 ^ 126 ≤ z)
    (hhi : z < 2 ^ 128) (k : ℤ) :
    IsBinaryFloat (binary32Format.precision + 2)
      ((binarySignificand32 z : ℝ) * (2 : ℝ) ^ k) :=
  isBinaryFloat_add_two_of_bounds
    (two_pow_le_binarySignificand32 hlo) (binarySignificand32_lt_two_pow hhi) k

/-! ### Fallback Predicates and Significand Computation -/

/-- Fallback condition for 64-bit floating-point parsing: the bottom 73 bits of the 128-bit
truncated product `truncatedProduct128 (T q) (normalizeSignificand64 w)` are all `1` bits and
`q ∉ [-27, 55]`. -/
@[expose] def needsFallback64 (T : ℤ → ℤ) (w q : ℤ) : Prop :=
  truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
    ¬ (-27 ≤ q ∧ q ≤ 55)

/-- Definitional expansion of `PaperLib.FloatingPoint.needsFallback64`. -/
theorem needsFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    needsFallback64 T w q =
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)) :=
  rfl

/-- Logical equivalence characterizing `PaperLib.FloatingPoint.needsFallback64`. -/
@[grind =]
theorem needsFallback64_iff {T : ℤ → ℤ} {w q : ℤ} :
    needsFallback64 T w q ↔
      truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55) :=
  Iff.rfl

/-- Computable decidability of the 64-bit fallback predicate
`PaperLib.FloatingPoint.needsFallback64`. -/
instance instDecidableNeedsFallback64 (T : ℤ → ℤ) (w q : ℤ) :
    Decidable (needsFallback64 T w q) :=
  inferInstanceAs
    (Decidable
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)))

/-- Fallback condition for 32-bit floating-point parsing: the bottom 102 bits of the 128-bit
truncated product `truncatedProduct128 (T q) (normalizeSignificand64 w)` are all `1` bits and
`q ∉ [-27, 55]`. -/
@[expose] def needsFallback32 (T : ℤ → ℤ) (w q : ℤ) : Prop :=
  truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
    ¬ (-27 ≤ q ∧ q ≤ 55)

/-- Definitional expansion of `PaperLib.FloatingPoint.needsFallback32`. -/
theorem needsFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    needsFallback32 T w q =
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)) :=
  rfl

/-- Logical equivalence characterizing `PaperLib.FloatingPoint.needsFallback32`. -/
@[grind =]
theorem needsFallback32_iff {T : ℤ → ℤ} {w q : ℤ} :
    needsFallback32 T w q ↔
      truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55) :=
  Iff.rfl

/-- Computable decidability of the 32-bit fallback predicate
`PaperLib.FloatingPoint.needsFallback32`. -/
instance instDecidableNeedsFallback32 (T : ℤ → ℤ) (w q : ℤ) :
    Decidable (needsFallback32 T w q) :=
  inferInstanceAs
    (Decidable
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)))

/-- 64-bit binary significand computation with fallback check: returns `none` if
`needsFallback64 T w q` holds, and `some` of the 55-bit significand otherwise. -/
@[expose] def computeSignificandWithFallback64 (T : ℤ → ℤ) (w q : ℤ) : Option ℤ :=
  if needsFallback64 T w q then none
  else some (binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w)))

/-- Definitional expansion of `PaperLib.FloatingPoint.computeSignificandWithFallback64`. -/
theorem computeSignificandWithFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandWithFallback64 T w q =
      if needsFallback64 T w q then none
      else some (binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w))) :=
  rfl

/-- 64-bit binary significand computation without fallback check, returning the top 55 bits of the
128-bit truncated product. -/
@[expose] def computeSignificandNoFallback64 (T : ℤ → ℤ) (w q : ℤ) : ℤ :=
  binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w))

/-- Definitional expansion of `PaperLib.FloatingPoint.computeSignificandNoFallback64`. -/
theorem computeSignificandNoFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandNoFallback64 T w q =
      binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w)) :=
  rfl

/-- `computeSignificandWithFallback64 T w q` returns `none` if and only if `needsFallback64 T w q`
holds. -/
@[simp, grind =]
theorem computeSignificandWithFallback64_eq_none_iff {T : ℤ → ℤ} {w q : ℤ} :
    computeSignificandWithFallback64 T w q = none ↔ needsFallback64 T w q := by
  rw [computeSignificandWithFallback64_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false id h

/-- When `¬ needsFallback64 T w q`, `computeSignificandWithFallback64 T w q` equals
`some (computeSignificandNoFallback64 T w q)`. -/
@[simp, grind =]
theorem computeSignificandWithFallback64_eq_some_of_not_needsFallback64
    {T : ℤ → ℤ} {w q : ℤ} (h : ¬ needsFallback64 T w q) :
    computeSignificandWithFallback64 T w q = some (computeSignificandNoFallback64 T w q) := by
  simp only [computeSignificandWithFallback64_def, computeSignificandNoFallback64_def, h,
    ↓reduceIte]

/-- 32-bit binary significand computation with fallback check: returns `none` if
`needsFallback32 T w q` holds, and `some` of the 26-bit significand otherwise. -/
@[expose] def computeSignificandWithFallback32 (T : ℤ → ℤ) (w q : ℤ) : Option ℤ :=
  if needsFallback32 T w q then none
  else some (binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w)))

/-- Definitional expansion of `PaperLib.FloatingPoint.computeSignificandWithFallback32`. -/
theorem computeSignificandWithFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandWithFallback32 T w q =
      if needsFallback32 T w q then none
      else some (binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w))) :=
  rfl

/-- 32-bit binary significand computation without fallback check, returning the top 26 bits of the
128-bit truncated product. -/
@[expose] def computeSignificandNoFallback32 (T : ℤ → ℤ) (w q : ℤ) : ℤ :=
  binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w))

/-- Definitional expansion of `PaperLib.FloatingPoint.computeSignificandNoFallback32`. -/
theorem computeSignificandNoFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandNoFallback32 T w q =
      binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w)) :=
  rfl

/-- `computeSignificandWithFallback32 T w q` returns `none` if and only if `needsFallback32 T w q`
holds. -/
@[simp, grind =]
theorem computeSignificandWithFallback32_eq_none_iff {T : ℤ → ℤ} {w q : ℤ} :
    computeSignificandWithFallback32 T w q = none ↔ needsFallback32 T w q := by
  rw [computeSignificandWithFallback32_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false id h

/-- When `¬ needsFallback32 T w q`, `computeSignificandWithFallback32 T w q` equals
`some (computeSignificandNoFallback32 T w q)`. -/
@[simp, grind =]
theorem computeSignificandWithFallback32_eq_some_of_not_needsFallback32
    {T : ℤ → ℤ} {w q : ℤ} (h : ¬ needsFallback32 T w q) :
    computeSignificandWithFallback32 T w q = some (computeSignificandNoFallback32 T w q) := by
  simp only [computeSignificandWithFallback32_def, computeSignificandNoFallback32_def, h,
    ↓reduceIte]

/-! ### Bitwise Fallback Reductions -/

/-- Having all bottom 102 bits equal to `1` implies having all bottom 73 bits equal to `1`. -/
theorem emod_two_pow_73_eq_of_emod_two_pow_102_eq {z : ℤ}
    (hz : z % 2 ^ 102 = 2 ^ 102 - 1) : z % 2 ^ 73 = 2 ^ 73 - 1 := by
  have hdvd : (2 : ℤ) ^ 73 ∣ (2 : ℤ) ^ 102 := ⟨2 ^ 29, by norm_num⟩
  rw [← Int.emod_emod_of_dvd z hdvd, hz]
  have hdecomp : (2 : ℤ) ^ 102 - 1 = (2 ^ 29 - 1) * 2 ^ 73 + (2 ^ 73 - 1) := by ring
  rw [hdecomp, Int.mul_add_emod_self_right]
  exact Int.emod_eq_of_lt (by positivity) (by omega)

/-- The 32-bit fallback condition implies the 64-bit fallback condition. -/
theorem needsFallback32_imp_needsFallback64 {T : ℤ → ℤ} {w q : ℤ}
    (h : needsFallback32 T w q) : needsFallback64 T w q := by
  rw [needsFallback32_iff] at h
  rw [needsFallback64_iff]
  exact ⟨emod_two_pow_73_eq_of_emod_two_pow_102_eq h.1, h.2⟩

/-- The least significant 73 bits of `truncatedProduct128 t v` are all `1` bits if and only if
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem truncatedProduct128_emod_two_pow_73_eq_iff (t v : ℤ) :
    truncatedProduct128 t v % 2 ^ 73 = 2 ^ 73 - 1 ↔ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
  rw [truncatedProduct128_def]
  set x : ℤ := t * v
  set q : ℤ := x / 2 ^ 137
  set r : ℤ := x % 2 ^ 137
  have h137 : (2 : ℤ) ^ 137 = 2 ^ 64 * 2 ^ 73 := by norm_num
  have h0r : 0 ≤ r := Int.emod_nonneg x (by positivity)
  have hrlt : r < 2 ^ 137 := Int.emod_lt_of_pos x (by positivity)
  -- Step 1: Decompose `x` by `2 ^ 137` and `2 ^ 64` to get `(x / 2 ^ 64) % 2 ^ 73 = r / 2 ^ 64`.
  have hx : x = 2 ^ 64 * (2 ^ 73 * q + r / 2 ^ 64) + r % 2 ^ 64 := by
    have hdiv : x = 2 ^ 137 * q + r := (Int.mul_ediv_add_emod x (2 ^ 137)).symm
    have hrem : r = 2 ^ 64 * (r / 2 ^ 64) + r % 2 ^ 64 :=
      (Int.mul_ediv_add_emod r (2 ^ 64)).symm
    rw [hdiv, h137]
    calc
      2 ^ 64 * 2 ^ 73 * q + r
        = 2 ^ 64 * (2 ^ 73 * q) + (2 ^ 64 * (r / 2 ^ 64) + r % 2 ^ 64) := by
          rw [← hrem]; ring
      _ = 2 ^ 64 * (2 ^ 73 * q + r / 2 ^ 64) + r % 2 ^ 64 := by ring
  have hdiv64 : x / 2 ^ 64 = 2 ^ 73 * q + r / 2 ^ 64 := by
    rw [hx, Int.mul_add_ediv_left _ _ (by positivity)]
    have hmod_lt : r % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos r (by positivity)
    have hmod_nonneg : 0 ≤ r % 2 ^ 64 := Int.emod_nonneg r (by positivity)
    rw [Int.ediv_eq_zero_of_lt hmod_nonneg hmod_lt, add_zero]
  have hr64_nonneg : 0 ≤ r / 2 ^ 64 := Int.ediv_nonneg h0r (by positivity)
  have hr64_lt : r / 2 ^ 64 < 2 ^ 73 :=
    Int.ediv_lt_of_lt_mul (by positivity) (by rw [mul_comm, ← h137]; exact hrlt)
  have hmod73 : (x / 2 ^ 64) % 2 ^ 73 = r / 2 ^ 64 := by
    rw [hdiv64, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr64_nonneg hr64_lt]
  -- Step 2: Characterize `r / 2 ^ 64 = 2 ^ 73 - 1` by the threshold `r ≥ 2 ^ 137 - 2 ^ 64`.
  have hpow_sub : (2 : ℤ) ^ 64 * (2 ^ 73 - 1) = 2 ^ 137 - 2 ^ 64 := by rw [h137]; ring
  rw [hmod73]
  constructor
  · intro h
    have hge := Int.mul_ediv_add_emod r (2 ^ 64)
    have hr64_rem : 0 ≤ r % 2 ^ 64 := Int.emod_nonneg r (by positivity)
    rw [h, hpow_sub] at hge
    omega
  · intro hrge
    have hlo : 2 ^ 73 - 1 ≤ r / 2 ^ 64 := by
      refine (Int.le_ediv_iff_mul_le (by positivity)).mpr ?_
      omega
    omega

/-- If `(t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`, then the bottom 73 bits of `truncatedProduct128 t v`
cannot all be `1`. -/
theorem truncatedProduct128_emod_two_pow_73_ne_of_emod_lt {t v : ℤ}
    (h : (t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    truncatedProduct128 t v % 2 ^ 73 ≠ 2 ^ 73 - 1 := by
  rw [ne_eq, truncatedProduct128_emod_two_pow_73_eq_iff]
  omega

/-- If `(t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`, then the bottom 102 bits of `truncatedProduct128 t v`
cannot all be `1`. -/
theorem truncatedProduct128_emod_two_pow_102_ne_of_emod_lt {t v : ℤ}
    (h : (t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    truncatedProduct128 t v % 2 ^ 102 ≠ 2 ^ 102 - 1 :=
  fun h102 ↦
    truncatedProduct128_emod_two_pow_73_ne_of_emod_lt h
      (emod_two_pow_73_eq_of_emod_two_pow_102_eq h102)

/-- Elimination criterion for 64-bit fallback: if `(T q * normalizeSignificand64 w) % 2 ^ 137`
is strictly below `2 ^ 137 - 2 ^ 64` whenever `q ∉ [-27, 55]`, then `¬ needsFallback64 T w q`. -/
theorem not_needsFallback64_of_emod_lt {T : ℤ → ℤ} {w q : ℤ}
    (h : ¬ (-27 ≤ q ∧ q ≤ 55) →
      (T q * normalizeSignificand64 w) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    ¬ needsFallback64 T w q := by
  intro hfb
  rw [needsFallback64_iff] at hfb
  exact truncatedProduct128_emod_two_pow_73_ne_of_emod_lt (h hfb.2) hfb.1

/-- Elimination criterion for 32-bit fallback: if `(T q * normalizeSignificand64 w) % 2 ^ 137`
is strictly below `2 ^ 137 - 2 ^ 64` whenever `q ∉ [-27, 55]`, then `¬ needsFallback32 T w q`. -/
theorem not_needsFallback32_of_emod_lt {T : ℤ → ℤ} {w q : ℤ}
    (h : ¬ (-27 ≤ q ∧ q ≤ 55) →
      (T q * normalizeSignificand64 w) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    ¬ needsFallback32 T w q :=
  fun hfb ↦ not_needsFallback64_of_emod_lt h (needsFallback32_imp_needsFallback64 hfb)

/-! ### Lemire's 128-Bit Power-of-Five Tables -/

/-- Most significant 128 bits of `5 ^ n` (shifted up when `Nat.log2 (5 ^ n) ≤ 127` and shifted
down when `Nat.log2 (5 ^ n) > 127`). -/
@[expose] def powerFiveTop128 (n : ℕ) : ℕ :=
  if Nat.log2 (5 ^ n) ≤ 127 then
    5 ^ n * 2 ^ (127 - Nat.log2 (5 ^ n))
  else
    5 ^ n / 2 ^ (Nat.log2 (5 ^ n) - 127)

/-- Definitional expansion of `PaperLib.FloatingPoint.powerFiveTop128`. -/
theorem powerFiveTop128_def (n : ℕ) :
    powerFiveTop128 n =
      if Nat.log2 (5 ^ n) ≤ 127 then
        5 ^ n * 2 ^ (127 - Nat.log2 (5 ^ n))
      else
        5 ^ n / 2 ^ (Nat.log2 (5 ^ n) - 127) :=
  rfl

/-- Lower bound `2 ^ 127 ≤ powerFiveTop128 n` for every `n : ℕ`. -/
theorem two_pow_127_le_powerFiveTop128 (n : ℕ) : 2 ^ 127 ≤ powerFiveTop128 n := by
  have hne : 5 ^ n ≠ 0 := by positivity
  have hle : 2 ^ Nat.log2 (5 ^ n) ≤ 5 ^ n := Nat.log2_self_le hne
  rw [powerFiveTop128_def]
  split_ifs with h
  · calc
      2 ^ 127 = 2 ^ Nat.log2 (5 ^ n) * 2 ^ (127 - Nat.log2 (5 ^ n)) := by
        rw [← pow_add, Nat.add_sub_of_le h]
      _ ≤ 5 ^ n * 2 ^ (127 - Nat.log2 (5 ^ n)) := Nat.mul_le_mul_right _ hle
  · refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have hlt : 127 < Nat.log2 (5 ^ n) := Nat.lt_of_not_ge h
    calc
      2 ^ 127 * 2 ^ (Nat.log2 (5 ^ n) - 127)
        = 2 ^ Nat.log2 (5 ^ n) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      _ ≤ 5 ^ n := hle

/-- Strict upper bound `powerFiveTop128 n < 2 ^ 128` for every `n : ℕ`. -/
theorem powerFiveTop128_lt_two_pow_128 (n : ℕ) : powerFiveTop128 n < 2 ^ 128 := by
  have hlt : 5 ^ n < 2 ^ (Nat.log2 (5 ^ n) + 1) := Nat.lt_log2_self
  rw [powerFiveTop128_def]
  split_ifs with h
  · calc
      5 ^ n * 2 ^ (127 - Nat.log2 (5 ^ n))
        < 2 ^ (Nat.log2 (5 ^ n) + 1) * 2 ^ (127 - Nat.log2 (5 ^ n)) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ 128 := by
          rw [← pow_add]
          congr 1
          omega
  · refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
    have hexp : 128 + (Nat.log2 (5 ^ n) - 127) = Nat.log2 (5 ^ n) + 1 := by omega
    calc
      5 ^ n < 2 ^ (Nat.log2 (5 ^ n) + 1) := hlt
      _ = 2 ^ 128 * 2 ^ (Nat.log2 (5 ^ n) - 127) := by rw [← pow_add, hexp]

/-- Lemire's 128-bit power-of-five / rounded reciprocal lookup table over `ℕ`:
for `q ≥ 0`, the top 128 bits of `5 ^ q`; for `q < 0`,
`⌊2 ^ (128 + ⌊log₂(5 ^ |q|)⌋) / 5 ^ |q|⌋ + 1`. -/
@[expose] def lemireTableNat (q : ℤ) : ℕ :=
  if 0 ≤ q then powerFiveTop128 q.natAbs
  else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs + 1

/-- Definitional expansion of `PaperLib.FloatingPoint.lemireTableNat`. -/
theorem lemireTableNat_def (q : ℤ) :
    lemireTableNat q =
      if 0 ≤ q then powerFiveTop128 q.natAbs
      else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs + 1 :=
  rfl

/-- Evaluation of `lemireTableNat q` for nonnegative exponents `0 ≤ q`. -/
@[simp, grind =]
theorem lemireTableNat_of_nonneg {q : ℤ} (hq : 0 ≤ q) :
    lemireTableNat q = powerFiveTop128 q.natAbs := by
  simp only [lemireTableNat_def, hq, ↓reduceIte]

/-- Evaluation of `lemireTableNat q` for negative exponents `q < 0`. -/
@[simp, grind =]
theorem lemireTableNat_of_neg {q : ℤ} (hq : q < 0) :
    lemireTableNat q = 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs + 1 := by
  simp only [lemireTableNat_def, not_le.mpr hq, ↓reduceIte]

/-- Lemire's 128-bit lookup table lifted to `ℤ`. -/
@[expose] def lemireTable (q : ℤ) : ℤ :=
  (lemireTableNat q : ℤ)

/-- Definitional expansion of `PaperLib.FloatingPoint.lemireTable`. -/
theorem lemireTable_def (q : ℤ) : lemireTable q = (lemireTableNat q : ℤ) :=
  rfl

/-- Cast identification `lemireTable q = (lemireTableNat q : ℤ)`. -/
@[simp, grind =]
theorem lemireTable_eq_natCast (q : ℤ) : lemireTable q = (lemireTableNat q : ℤ) :=
  rfl

/-- Unrounded 128-bit truncated power-of-five / reciprocal table over `ℕ`, matching
`lemireTableNat` for `0 ≤ q` and omitting the `+ 1` rounding for `q < 0`. -/
@[expose] def truncatedPowerFiveTableNat (q : ℤ) : ℕ :=
  if 0 ≤ q then powerFiveTop128 q.natAbs
  else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs

/-- Definitional expansion of `PaperLib.FloatingPoint.truncatedPowerFiveTableNat`. -/
theorem truncatedPowerFiveTableNat_def (q : ℤ) :
    truncatedPowerFiveTableNat q =
      if 0 ≤ q then powerFiveTop128 q.natAbs
      else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs :=
  rfl

/-- Evaluation of `truncatedPowerFiveTableNat q` for nonnegative exponents `0 ≤ q`. -/
@[simp, grind =]
theorem truncatedPowerFiveTableNat_of_nonneg {q : ℤ} (hq : 0 ≤ q) :
    truncatedPowerFiveTableNat q = powerFiveTop128 q.natAbs := by
  simp only [truncatedPowerFiveTableNat_def, hq, ↓reduceIte]

/-- Evaluation of `truncatedPowerFiveTableNat q` for negative exponents `q < 0`. -/
@[simp, grind =]
theorem truncatedPowerFiveTableNat_of_neg {q : ℤ} (hq : q < 0) :
    truncatedPowerFiveTableNat q = 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs := by
  simp only [truncatedPowerFiveTableNat_def, not_le.mpr hq, ↓reduceIte]

/-- Unrounded 128-bit truncated power-of-five / reciprocal table lifted to `ℤ`. -/
@[expose] def truncatedPowerFiveTable (q : ℤ) : ℤ :=
  (truncatedPowerFiveTableNat q : ℤ)

/-- Definitional expansion of `PaperLib.FloatingPoint.truncatedPowerFiveTable`. -/
theorem truncatedPowerFiveTable_def (q : ℤ) :
    truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ) :=
  rfl

/-- Cast identification `truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ)`. -/
@[simp, grind =]
theorem truncatedPowerFiveTable_eq_natCast (q : ℤ) :
    truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ) :=
  rfl

private theorem two_pow_127_le_div_five_pow (n : ℕ) :
    2 ^ 127 ≤ 2 ^ (128 + Nat.log2 (5 ^ n)) / 5 ^ n := by
  refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
  have hlt : 5 ^ n < 2 ^ (Nat.log2 (5 ^ n) + 1) := Nat.lt_log2_self
  calc
    2 ^ 127 * 5 ^ n ≤ 2 ^ 127 * 2 ^ (Nat.log2 (5 ^ n) + 1) :=
      Nat.mul_le_mul_left _ hlt.le
    _ = 2 ^ (128 + Nat.log2 (5 ^ n)) := by
      rw [← pow_add]
      congr 1
      omega

private theorem div_five_pow_lt_two_pow_128 {n : ℕ} (hn : 0 < n) :
    2 ^ (128 + Nat.log2 (5 ^ n)) / 5 ^ n < 2 ^ 128 := by
  refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
  have hne : 5 ^ n ≠ 0 := by positivity
  have hle : 2 ^ Nat.log2 (5 ^ n) ≤ 5 ^ n := Nat.log2_self_le hne
  have hlt : 2 ^ Nat.log2 (5 ^ n) < 5 ^ n := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    cases hk : Nat.log2 (5 ^ n) with
    | zero =>
      rw [hk, pow_zero] at heq
      have h5 : 5 ^ 1 ≤ 5 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    | succ k =>
      rw [hk] at heq
      have hmod2 : (2 ^ (k + 1)) % 2 = 0 := by simp [pow_succ]
      have hmod5 : 5 ^ n % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
  calc
    2 ^ (128 + Nat.log2 (5 ^ n)) = 2 ^ 128 * 2 ^ Nat.log2 (5 ^ n) := pow_add 2 _ _
    _ < 2 ^ 128 * 5 ^ n := Nat.mul_lt_mul_of_pos_left hlt (by positivity)

/-- Lower bound `2 ^ 127 ≤ truncatedPowerFiveTableNat q` for every `q : ℤ`. -/
theorem two_pow_127_le_truncatedPowerFiveTableNat (q : ℤ) :
    2 ^ 127 ≤ truncatedPowerFiveTableNat q := by
  rcases le_or_gt 0 q with hq | hq
  · rw [truncatedPowerFiveTableNat_of_nonneg hq]
    exact two_pow_127_le_powerFiveTop128 q.natAbs
  · rw [truncatedPowerFiveTableNat_of_neg hq]
    exact two_pow_127_le_div_five_pow q.natAbs

/-- Strict upper bound `truncatedPowerFiveTableNat q < 2 ^ 128` for every `q : ℤ`. -/
theorem truncatedPowerFiveTableNat_lt_two_pow_128 (q : ℤ) :
    truncatedPowerFiveTableNat q < 2 ^ 128 := by
  rcases le_or_gt 0 q with hq | hq
  · rw [truncatedPowerFiveTableNat_of_nonneg hq]
    exact powerFiveTop128_lt_two_pow_128 q.natAbs
  · rw [truncatedPowerFiveTableNat_of_neg hq]
    exact div_five_pow_lt_two_pow_128 (Int.natAbs_pos.mpr hq.ne)

/-- Lower bound `2 ^ 127 ≤ truncatedPowerFiveTable q` over `ℤ` for every `q : ℤ`. -/
theorem two_pow_127_le_truncatedPowerFiveTable (q : ℤ) :
    2 ^ 127 ≤ truncatedPowerFiveTable q := by
  rw [truncatedPowerFiveTable_eq_natCast]
  exact_mod_cast two_pow_127_le_truncatedPowerFiveTableNat q

/-- Strict upper bound `truncatedPowerFiveTable q < 2 ^ 128` over `ℤ` for every `q : ℤ`. -/
theorem truncatedPowerFiveTable_lt_two_pow_128 (q : ℤ) :
    truncatedPowerFiveTable q < 2 ^ 128 := by
  rw [truncatedPowerFiveTable_eq_natCast]
  exact_mod_cast truncatedPowerFiveTableNat_lt_two_pow_128 q

/-- Lower bound `2 ^ 127 ≤ lemireTableNat q` for every `q : ℤ`. -/
theorem two_pow_127_le_lemireTableNat (q : ℤ) : 2 ^ 127 ≤ lemireTableNat q := by
  rcases le_or_gt 0 q with hq | hq
  · rw [lemireTableNat_of_nonneg hq]
    exact two_pow_127_le_powerFiveTop128 q.natAbs
  · rw [lemireTableNat_of_neg hq]
    exact le_trans (two_pow_127_le_div_five_pow q.natAbs) (Nat.le_succ _)

/-- Lower bound `2 ^ 127 ≤ lemireTable q` over `ℤ` for every `q : ℤ`. -/
theorem two_pow_127_le_lemireTable (q : ℤ) : 2 ^ 127 ≤ lemireTable q := by
  rw [lemireTable_eq_natCast]
  exact_mod_cast two_pow_127_le_lemireTableNat q

/-- Strict positivity `0 < lemireTableNat q` for every `q : ℤ`. -/
theorem lemireTableNat_pos (q : ℤ) : 0 < lemireTableNat q :=
  lt_of_lt_of_le (by positivity) (two_pow_127_le_lemireTableNat q)

/-- Strict positivity `0 < lemireTable q` over `ℤ` for every `q : ℤ`. -/
theorem lemireTable_pos (q : ℤ) : 0 < lemireTable q := by
  rw [lemireTable_eq_natCast]
  exact_mod_cast lemireTableNat_pos q

/-- Strict positivity `0 < truncatedPowerFiveTableNat q` for every `q : ℤ`. -/
theorem truncatedPowerFiveTableNat_pos (q : ℤ) : 0 < truncatedPowerFiveTableNat q :=
  lt_of_lt_of_le (by positivity) (two_pow_127_le_truncatedPowerFiveTableNat q)

/-- Strict positivity `0 < truncatedPowerFiveTable q` over `ℤ` for every `q : ℤ`. -/
theorem truncatedPowerFiveTable_pos (q : ℤ) : 0 < truncatedPowerFiveTable q := by
  rw [truncatedPowerFiveTable_eq_natCast]
  exact_mod_cast truncatedPowerFiveTableNat_pos q

/-- Equivalence `lemireTable q < 2 ^ 128 ↔ lemireTableNat q < 2 ^ 128`. -/
theorem lemireTable_lt_two_pow_128_iff (q : ℤ) :
    lemireTable q < 2 ^ 128 ↔ lemireTableNat q < 2 ^ 128 := by
  rw [lemireTable_eq_natCast]
  exact_mod_cast Iff.rfl

end PaperLib.FloatingPoint
