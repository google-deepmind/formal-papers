module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# IEEE-754 Binary Interchange Formats, Normal/Subnormal Ranges, and Concrete Constants

This module formalizes finite IEEE-754 binary floating-point interchange formats parameterized by
exponent width `expBits` and trailing significand width `fracBits` (IEEE Std 754-2019, Section 3.4),
connecting them to the unbounded binade grid `FloatingPoint.IsBinaryFloat` and round-to-nearest-even
map `FloatingPoint.rnBinade` from `PaperLib.NumericalAnalysis.FloatingPoint.Binade`:

1. **Format parameters (`BinaryFormat`)**: precision `p = fracBits + 1`, exponent bias
   `2^(expBits - 1) - 1`, normal exponent range `[minNormalExponent, maxNormalExponent]`, unit
   roundoff `formatUnitRoundoff`, `smallestNormal`, `smallestSubnormal`, and `largestFinite`.
2. **Finite IEEE-754 value set (`IsFiniteBinaryFloat`)**: zero, normal numbers, and subnormal
   numbers; embedding into `IsBinaryFloat`, tight range bounds
   `smallestSubnormal ≤ |x| ≤ largestFinite` on nonzero finite floats, and exact closure of
   `rnBinade` on the normal-to-finite range.
3. **Standard interchange formats**: concrete definitions and verified decimal enclosures for
   `binary16Format` (`fp16`), `binary32Format` (`fp32`), and `binary64Format` (`fp64`), plus
   overflow and non-membership witnesses.

## Main declarations

- `FloatingPoint.BinaryFormat`, `FloatingPoint.BinaryFormat.precision`,
  `FloatingPoint.BinaryFormat.exponentBias`, `FloatingPoint.BinaryFormat.maxNormalExponent`,
  `FloatingPoint.BinaryFormat.minNormalExponent`.
- `FloatingPoint.formatUnitRoundoff`, `FloatingPoint.smallestNormal`,
  `FloatingPoint.smallestSubnormal`, `FloatingPoint.largestFinite`.
- `FloatingPoint.IsFiniteBinaryFloat`, `FloatingPoint.isBinaryFloat_of_isFiniteBinaryFloat`,
  `FloatingPoint.abs_le_largestFinite_of_isFiniteBinaryFloat`,
  `FloatingPoint.smallestSubnormal_le_abs_of_isFiniteBinaryFloat`,
  `FloatingPoint.isFiniteBinaryFloat_rnBinade_of_bounds`,
  `FloatingPoint.isFiniteBinaryFloat_rnBinade`.
- `FloatingPoint.binary16Format`, `FloatingPoint.binary32Format`, `FloatingPoint.binary64Format`,
  and their IEEE-754 parameter and decimal bound theorems.

## References

* Longfei Gao, Kevin Harms, *Half precision wave simulation*, arXiv:2310.00236 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace FloatingPoint

/-! ### IEEE-754 binary interchange format parameters -/

section FormatParameters

/-- Parameters of an IEEE-754 binary interchange floating-point format: exponent field width
`expBits` and trailing significand (fraction) field width `fracBits`. -/
@[ext] structure BinaryFormat where
  /-- Number of exponent bits in the binary interchange encoding. -/
  expBits : ℕ
  /-- Number of trailing significand (fraction) bits in the binary interchange encoding. -/
  fracBits : ℕ

/-- Total significand precision `p = fracBits + 1` (including the implicit leading bit). -/
def BinaryFormat.precision (fmt : BinaryFormat) : ℕ := fmt.fracBits + 1

theorem BinaryFormat.precision_def (fmt : BinaryFormat) :
    fmt.precision = fmt.fracBits + 1 := by rfl

/-- Every `BinaryFormat` has positive precision `1 ≤ fmt.precision`. -/
theorem BinaryFormat.one_le_precision (fmt : BinaryFormat) : 1 ≤ fmt.precision :=
  Nat.succ_le_succ (Nat.zero_le fmt.fracBits)

/-- IEEE-754 exponent bias `2 ^ (expBits - 1) - 1`. -/
def BinaryFormat.exponentBias (fmt : BinaryFormat) : ℤ :=
  (2 ^ (fmt.expBits - 1) : ℤ) - 1

theorem BinaryFormat.exponentBias_def (fmt : BinaryFormat) :
    fmt.exponentBias = (2 ^ (fmt.expBits - 1) : ℤ) - 1 := by rfl

/-- Maximum normal binary exponent `emax = 2 ^ (expBits - 1) - 1`. -/
def BinaryFormat.maxNormalExponent (fmt : BinaryFormat) : ℤ :=
  (2 ^ (fmt.expBits - 1) : ℤ) - 1

theorem BinaryFormat.maxNormalExponent_def (fmt : BinaryFormat) :
    fmt.maxNormalExponent = (2 ^ (fmt.expBits - 1) : ℤ) - 1 := by rfl

theorem BinaryFormat.maxNormalExponent_eq_exponentBias (fmt : BinaryFormat) :
    fmt.maxNormalExponent = fmt.exponentBias := by rfl

/-- Minimum normal binary exponent `emin = 2 - 2 ^ (expBits - 1) = 1 - exponentBias`. -/
def BinaryFormat.minNormalExponent (fmt : BinaryFormat) : ℤ :=
  2 - (2 ^ (fmt.expBits - 1) : ℤ)

theorem BinaryFormat.minNormalExponent_def (fmt : BinaryFormat) :
    fmt.minNormalExponent = 2 - (2 ^ (fmt.expBits - 1) : ℤ) := by rfl

theorem BinaryFormat.minNormalExponent_eq_one_sub_maxNormalExponent (fmt : BinaryFormat) :
    fmt.minNormalExponent = 1 - fmt.maxNormalExponent := by
  rw [BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def]; ring

/-- For `2 ≤ fmt.expBits`, `1 ≤ fmt.maxNormalExponent`. -/
theorem BinaryFormat.one_le_maxNormalExponent {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    1 ≤ fmt.maxNormalExponent := by
  rw [BinaryFormat.maxNormalExponent_def]
  have hp : (2 : ℤ) ≤ 2 ^ (fmt.expBits - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (fmt.expBits - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  omega

/-- For `2 ≤ fmt.expBits`, `fmt.minNormalExponent ≤ 0`. -/
theorem BinaryFormat.minNormalExponent_nonpos {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    fmt.minNormalExponent ≤ 0 := by
  rw [BinaryFormat.minNormalExponent_eq_one_sub_maxNormalExponent]
  linarith [fmt.one_le_maxNormalExponent h]

/-- For `2 ≤ fmt.expBits`, `fmt.minNormalExponent ≤ fmt.maxNormalExponent`. -/
theorem BinaryFormat.minNormalExponent_le_maxNormalExponent {fmt : BinaryFormat}
    (h : 2 ≤ fmt.expBits) : fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
  linarith [fmt.one_le_maxNormalExponent h, fmt.minNormalExponent_nonpos h]

/-- Unit roundoff `2 ^ (-precision)` of an IEEE-754 binary format. -/
noncomputable def formatUnitRoundoff (fmt : BinaryFormat) : ℝ := unitRoundoff fmt.precision

theorem formatUnitRoundoff_def (fmt : BinaryFormat) :
    formatUnitRoundoff fmt = unitRoundoff fmt.precision := by rfl

theorem formatUnitRoundoff_pos (fmt : BinaryFormat) : 0 < formatUnitRoundoff fmt :=
  unitRoundoff_pos fmt.precision

theorem formatUnitRoundoff_le_half (fmt : BinaryFormat) : formatUnitRoundoff fmt ≤ 1 / 2 :=
  unitRoundoff_le_half fmt.one_le_precision

/-- Smallest positive normal number `2 ^ minNormalExponent` in `fmt`. -/
noncomputable def smallestNormal (fmt : BinaryFormat) : ℝ :=
  (2 : ℝ) ^ fmt.minNormalExponent

theorem smallestNormal_def (fmt : BinaryFormat) :
    smallestNormal fmt = (2 : ℝ) ^ fmt.minNormalExponent := by rfl

theorem smallestNormal_pos (fmt : BinaryFormat) : 0 < smallestNormal fmt := by
  rw [smallestNormal_def]; positivity

/-- Smallest positive subnormal number `2 ^ (minNormalExponent - fracBits)` in `fmt`. -/
noncomputable def smallestSubnormal (fmt : BinaryFormat) : ℝ :=
  (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))

theorem smallestSubnormal_def (fmt : BinaryFormat) :
    smallestSubnormal fmt = (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by rfl

theorem smallestSubnormal_pos (fmt : BinaryFormat) : 0 < smallestSubnormal fmt := by
  rw [smallestSubnormal_def]; positivity

theorem smallestSubnormal_le_smallestNormal (fmt : BinaryFormat) :
    smallestSubnormal fmt ≤ smallestNormal fmt := by
  rw [smallestSubnormal_def, smallestNormal_def]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- Largest finite number `(2 - 2 ^ (-fracBits)) * 2 ^ maxNormalExponent` in `fmt`. -/
noncomputable def largestFinite (fmt : BinaryFormat) : ℝ :=
  (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent

theorem largestFinite_def (fmt : BinaryFormat) :
    largestFinite fmt =
      (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent := by rfl

theorem largestFinite_pos (fmt : BinaryFormat) : 0 < largestFinite fmt := by
  rw [largestFinite_def]
  have h1 : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ fmt.maxNormalExponent := by positivity
  nlinarith

theorem largestFinite_lt_two_mul_zpow_maxNormal (fmt : BinaryFormat) :
    largestFinite fmt < 2 * (2 : ℝ) ^ fmt.maxNormalExponent := by
  rw [largestFinite_def]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ fmt.maxNormalExponent := by positivity
  nlinarith

theorem largestFinite_lt_zpow_maxNormal_add_one (fmt : BinaryFormat) :
    largestFinite fmt < (2 : ℝ) ^ (fmt.maxNormalExponent + 1) := by
  have h := largestFinite_lt_two_mul_zpow_maxNormal fmt
  rwa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

theorem smallestNormal_le_largestFinite {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    smallestNormal fmt ≤ largestFinite fmt := by
  rw [smallestNormal_def, largestFinite_def]
  have h1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by
    have hle : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  have h2 : (2 : ℝ) ^ fmt.minNormalExponent ≤ (2 : ℝ) ^ fmt.maxNormalExponent :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (fmt.minNormalExponent_le_maxNormalExponent h)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ fmt.minNormalExponent := by positivity
  nlinarith

theorem one_le_largestFinite {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    1 ≤ largestFinite fmt := by
  have h1 : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ fmt.maxNormalExponent :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (fmt.one_le_maxNormalExponent h)
  rw [largestFinite_def]
  nlinarith [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]

end FormatParameters

/-! ### Finite IEEE-754 binary floats and range theorems -/

section FiniteBinaryFloat

/-- A real number `x` is a finite value representable in IEEE-754 format `fmt` if it is `0`, a
normal float `m * 2 ^ (e - fracBits)` with `minNormalExponent ≤ e ≤ maxNormalExponent` and
`2 ^ fracBits ≤ |m| < 2 ^ (fracBits + 1)`, or a subnormal float
`m * 2 ^ (minNormalExponent - fracBits)` with `1 ≤ |m| < 2 ^ fracBits`. -/
def IsFiniteBinaryFloat (fmt : BinaryFormat) (x : ℝ) : Prop :=
  x = 0 ∨
    (∃ e m : ℤ, fmt.minNormalExponent ≤ e ∧ e ≤ fmt.maxNormalExponent ∧
      2 ^ fmt.fracBits ≤ m.natAbs ∧ m.natAbs < 2 ^ (fmt.fracBits + 1) ∧
      x = (m : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))) ∨
    (∃ m : ℤ, 1 ≤ m.natAbs ∧ m.natAbs < 2 ^ fmt.fracBits ∧
      x = (m : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)))

theorem isFiniteBinaryFloat_def (fmt : BinaryFormat) (x : ℝ) :
    IsFiniteBinaryFloat fmt x =
      (x = 0 ∨
        (∃ e m : ℤ, fmt.minNormalExponent ≤ e ∧ e ≤ fmt.maxNormalExponent ∧
          2 ^ fmt.fracBits ≤ m.natAbs ∧ m.natAbs < 2 ^ (fmt.fracBits + 1) ∧
          x = (m : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))) ∨
        (∃ m : ℤ, 1 ≤ m.natAbs ∧ m.natAbs < 2 ^ fmt.fracBits ∧
          x = (m : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)))) := by rfl

theorem isFiniteBinaryFloat_iff (fmt : BinaryFormat) (x : ℝ) :
    IsFiniteBinaryFloat fmt x ↔
      x = 0 ∨
        (∃ e m : ℤ, fmt.minNormalExponent ≤ e ∧ e ≤ fmt.maxNormalExponent ∧
          2 ^ fmt.fracBits ≤ m.natAbs ∧ m.natAbs < 2 ^ (fmt.fracBits + 1) ∧
          x = (m : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))) ∨
        (∃ m : ℤ, 1 ≤ m.natAbs ∧ m.natAbs < 2 ^ fmt.fracBits ∧
          x = (m : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))) := by rfl

@[simp] theorem isFiniteBinaryFloat_zero (fmt : BinaryFormat) :
    IsFiniteBinaryFloat fmt 0 := Or.inl rfl

/-- `IsFiniteBinaryFloat fmt` is closed under negation. -/
theorem IsFiniteBinaryFloat.neg {fmt : BinaryFormat} {x : ℝ} (hx : IsFiniteBinaryFloat fmt x) :
    IsFiniteBinaryFloat fmt (-x) := by
  rcases hx with rfl | ⟨e, m, helo, hehi, hmlo, hmhi, rfl⟩ | ⟨m, hmlo, hmhi, rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr (Or.inl ⟨e, -m, helo, hehi, by simpa using hmlo, by simpa using hmhi,
      by push_cast; ring⟩)
  · exact Or.inr (Or.inr ⟨-m, by simpa using hmlo, by simpa using hmhi, by push_cast; ring⟩)

@[simp, grind =] theorem isFiniteBinaryFloat_neg_iff (fmt : BinaryFormat) (x : ℝ) :
    IsFiniteBinaryFloat fmt (-x) ↔ IsFiniteBinaryFloat fmt x :=
  ⟨fun h ↦ by simpa using h.neg, IsFiniteBinaryFloat.neg⟩

private lemma isBinaryFloat_of_natAbs_lt {p : ℕ} (hp : 1 ≤ p) {m : ℤ} {r : ℤ}
    (hm_pos : 1 ≤ m.natAbs) (hm_lt : m.natAbs < 2 ^ p) :
    IsBinaryFloat p ((m : ℝ) * (2 : ℝ) ^ r) := by
  have hlog_lo : 2 ^ Nat.log 2 m.natAbs ≤ m.natAbs :=
    Nat.pow_log_le_self 2 (by omega)
  have hk_lt : Nat.log 2 m.natAbs < p := by
    by_contra hle
    have hle' : p ≤ Nat.log 2 m.natAbs := Nat.le_of_not_lt hle
    have hpow : 2 ^ p ≤ 2 ^ Nat.log 2 m.natAbs := Nat.pow_le_pow_right (by norm_num) hle'
    omega
  set j : ℕ := (p - 1) - Nat.log 2 m.natAbs
  have hj_add : Nat.log 2 m.natAbs + j = p - 1 := by omega
  have hlog_hi : m.natAbs < 2 ^ (Nat.log 2 m.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) m.natAbs
  set m' : ℤ := m * ((2 ^ j : ℕ) : ℤ)
  have hm'_abs : m'.natAbs = m.natAbs * 2 ^ j := by
    simp [m', Int.natAbs_mul]
  have hm'_lo : 2 ^ (p - 1) ≤ m'.natAbs := by
    rw [hm'_abs, ← hj_add, pow_add]
    exact Nat.mul_le_mul_right (2 ^ j) hlog_lo
  have hm'_hi : m'.natAbs < 2 ^ p := by
    rw [hm'_abs, show p = (Nat.log 2 m.natAbs + 1) + j by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hlog_hi (by positivity)
  rw [isBinaryFloat_iff]
  refine Or.inr ⟨r + (p : ℤ) - 1 - (j : ℤ), m', hm'_lo, hm'_hi, ?_⟩
  have hpow : (2 : ℝ) ^ (r + (p : ℤ) - 1 - (j : ℤ) + 1 - (p : ℤ)) =
      (2 : ℝ) ^ (r - (j : ℤ)) := by
    congr 1; ring
  rw [hpow]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  calc (m : ℝ) * (2 : ℝ) ^ r
      = (m : ℝ) * (2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (r - (j : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ h2, add_sub_cancel]
    _ = (m' : ℝ) * (2 : ℝ) ^ (r - (j : ℤ)) := by
          simp [m', zpow_natCast]

/-- Every finite IEEE-754 float belongs to the unbounded precision-`fmt.precision` binary grid
`IsBinaryFloat fmt.precision`. -/
theorem isBinaryFloat_of_isFiniteBinaryFloat {fmt : BinaryFormat} {x : ℝ}
    (hx : IsFiniteBinaryFloat fmt x) : IsBinaryFloat fmt.precision x := by
  rcases hx with rfl | ⟨e, m, _, _, hmlo, hmhi, rfl⟩ | ⟨m, hmlo, hmhi, rfl⟩
  · exact isBinaryFloat_zero fmt.precision
  · rw [isBinaryFloat_iff]
    refine Or.inr ⟨e, m, ?_, ?_, ?_⟩
    · simpa [BinaryFormat.precision_def] using hmlo
    · simpa [BinaryFormat.precision_def] using hmhi
    · simp only [BinaryFormat.precision_def, Nat.cast_add, Nat.cast_one]
      congr 2; ring
  · exact isBinaryFloat_of_natAbs_lt fmt.one_le_precision hmlo
      (lt_trans hmhi (Nat.pow_lt_pow_right (by norm_num) (by simp [BinaryFormat.precision_def])))

/-- Every finite IEEE-754 float is bounded in magnitude by `largestFinite fmt`. -/
theorem abs_le_largestFinite_of_isFiniteBinaryFloat {fmt : BinaryFormat} {x : ℝ}
    (hx : IsFiniteBinaryFloat fmt x) : |x| ≤ largestFinite fmt := by
  rcases hx with rfl | ⟨e, m, _, hehi, _, hmhi, rfl⟩ | ⟨m, _, hmhi, rfl⟩
  · simp [largestFinite_pos fmt |>.le]
  · have hm_abs_le : |(m : ℝ)| ≤ (2 : ℝ) ^ (fmt.fracBits + 1) - 1 := by
      have hm_nat : m.natAbs ≤ 2 ^ (fmt.fracBits + 1) - 1 := Nat.le_pred_of_lt hmhi
      have hpos : 1 ≤ 2 ^ (fmt.fracBits + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hcast : (m.natAbs : ℝ) ≤ ((2 ^ (fmt.fracBits + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hm_nat
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact hcast
    have he_pow : (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) ≤
        (2 : ℝ) ^ (fmt.maxNormalExponent - (fmt.fracBits : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by positivity
    rw [abs_mul, abs_of_pos hpow_pos]
    calc |(m : ℝ)| * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))
        ≤ ((2 : ℝ) ^ (fmt.fracBits + 1) - 1) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
          mul_le_mul_of_nonneg_right hm_abs_le hpow_pos.le
      _ ≤ ((2 : ℝ) ^ (fmt.fracBits + 1) - 1) *
            (2 : ℝ) ^ (fmt.maxNormalExponent - (fmt.fracBits : ℤ)) :=
          mul_le_mul_of_nonneg_left he_pow (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (fmt.fracBits + 1) := one_le_pow₀ (by norm_num)
            linarith)
      _ = largestFinite fmt := by
          rw [largestFinite_def, sub_mul, sub_mul, one_mul,
            show fmt.maxNormalExponent - (fmt.fracBits : ℤ) =
              fmt.maxNormalExponent + -(fmt.fracBits : ℤ) by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hexp : ((fmt.fracBits + 1 : ℕ) : ℤ) + fmt.maxNormalExponent =
              1 + fmt.maxNormalExponent + (fmt.fracBits : ℤ) := by push_cast; ring
          rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_one, mul_assoc ((2 : ℝ) * (2 : ℝ) ^ fmt.maxNormalExponent),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one,
            mul_comm ((2 : ℝ) ^ fmt.maxNormalExponent)]
  · have hm_abs_le : |(m : ℝ)| ≤ (2 : ℝ) ^ fmt.fracBits - 1 := by
      have hm_nat : m.natAbs ≤ 2 ^ fmt.fracBits - 1 := Nat.le_pred_of_lt hmhi
      have hpos : 1 ≤ 2 ^ fmt.fracBits := Nat.one_le_pow _ 2 (by norm_num)
      have hcast : (m.natAbs : ℝ) ≤ ((2 ^ fmt.fracBits - 1 : ℕ) : ℝ) := by
        exact_mod_cast hm_nat
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact hcast
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by
      positivity
    rw [abs_mul, abs_of_pos hpow_pos]
    have hstep : |(m : ℝ)| * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) ≤
        (1 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.minNormalExponent := by
      calc |(m : ℝ)| * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
          ≤ ((2 : ℝ) ^ fmt.fracBits - 1) *
              (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) :=
            mul_le_mul_of_nonneg_right hm_abs_le hpow_pos.le
        _ = (1 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.minNormalExponent := by
            rw [sub_mul, sub_mul, one_mul, one_mul,
              show fmt.minNormalExponent - (fmt.fracBits : ℤ) =
                fmt.minNormalExponent + -(fmt.fracBits : ℤ) by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc, ← zpow_natCast,
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have hexp : (fmt.fracBits : ℤ) + fmt.minNormalExponent =
                fmt.minNormalExponent + (fmt.fracBits : ℤ) := by ring
            rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one,
              mul_comm ((2 : ℝ) ^ fmt.minNormalExponent)]
    refine le_trans hstep ?_
    by_cases hexp : 2 ≤ fmt.expBits
    · have h1 : (1 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.minNormalExponent ≤
          (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.minNormalExponent := by
        have hp : (0 : ℝ) < (2 : ℝ) ^ fmt.minNormalExponent := by positivity
        nlinarith
      have h2 : (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.minNormalExponent ≤
          largestFinite fmt := by
        rw [largestFinite_def]
        have hpos_coeff : 0 ≤ 2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by
          have : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          linarith
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (fmt.minNormalExponent_le_maxNormalExponent hexp)) hpos_coeff
      exact le_trans h1 h2
    · have hpow1 : 2 ^ (fmt.expBits - 1) = 1 := by
        have : fmt.expBits - 1 = 0 := by omega
        simp [this]
      have hmin : fmt.minNormalExponent = 1 := by
        rw [BinaryFormat.minNormalExponent_def, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, hpow1]
        norm_num
      have hmax : fmt.maxNormalExponent = 0 := by
        rw [BinaryFormat.maxNormalExponent_def]
        have h1 : (2 ^ (fmt.expBits - 1) : ℤ) = 1 := by exact_mod_cast hpow1
        omega
      rw [hmin, largestFinite_def, hmax, zpow_one, zpow_zero, mul_one]
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by positivity
      linarith

private lemma two_pow_succ_sub_one_mul_zpow (f : ℕ) (e : ℤ) :
    ((2 ^ (f + 1) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (e - (f : ℤ)) =
      (2 - (2 : ℝ) ^ (-(f : ℤ))) * (2 : ℝ) ^ e := by
  have hpow1 : 1 ≤ 2 ^ (f + 1) := Nat.one_le_pow _ 2 (by norm_num)
  rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul,
    show e - (f : ℤ) = e + -(f : ℤ) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show ((f + 1 : ℕ) : ℤ) + e = 1 + e + (f : ℤ) by push_cast; ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
    mul_assoc ((2 : ℝ) * (2 : ℝ) ^ e), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero, mul_one, sub_mul, mul_comm ((2 : ℝ) ^ e)]

/-- Every nonzero finite IEEE-754 float has magnitude at least `smallestSubnormal fmt`. -/
theorem smallestSubnormal_le_abs_of_isFiniteBinaryFloat {fmt : BinaryFormat} {x : ℝ}
    (hx : IsFiniteBinaryFloat fmt x) (hne : x ≠ 0) :
    smallestSubnormal fmt ≤ |x| := by
  rw [smallestSubnormal_def]
  rcases hx with rfl | ⟨e, m, helo, _, hmlo, _, rfl⟩ | ⟨m, hmlo, _, rfl⟩
  · exact False.elim (hne rfl)
  · have hm_ge : (2 : ℝ) ^ fmt.fracBits ≤ |(m : ℝ)| := by
      have : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← this]
      exact_mod_cast hmlo
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by positivity
    rw [abs_mul, abs_of_pos hpow_pos]
    calc (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
        ≤ (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ ≤ (2 : ℝ) ^ e :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ |(m : ℝ)| * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
          mul_le_mul_of_nonneg_right hm_ge hpow_pos.le
  · have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← this]
      exact_mod_cast hmlo
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by
      positivity
    rw [abs_mul, abs_of_pos hpow_pos]
    simpa using mul_le_mul_of_nonneg_right hm_ge hpow_pos.le

/-- `smallestNormal fmt` is a finite IEEE-754 float whenever `2 ≤ fmt.expBits`. -/
theorem isFiniteBinaryFloat_smallestNormal {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    IsFiniteBinaryFloat fmt (smallestNormal fmt) := by
  refine Or.inr (Or.inl ⟨fmt.minNormalExponent, (2 ^ fmt.fracBits : ℤ), le_rfl,
    fmt.minNormalExponent_le_maxNormalExponent h, by simp, ?_, ?_⟩)
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self fmt.fracBits)
  · rw [smallestNormal_def]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

/-- `smallestSubnormal fmt` is a finite IEEE-754 float whenever `1 ≤ fmt.fracBits`. -/
theorem isFiniteBinaryFloat_smallestSubnormal {fmt : BinaryFormat} (h : 1 ≤ fmt.fracBits) :
    IsFiniteBinaryFloat fmt (smallestSubnormal fmt) := by
  refine Or.inr (Or.inr ⟨1, by simp, ?_, ?_⟩)
  · simpa using Nat.one_lt_pow (Nat.ne_of_gt h) (by norm_num : 1 < 2)
  · rw [smallestSubnormal_def]; norm_num

/-- `largestFinite fmt` is a finite IEEE-754 float whenever `2 ≤ fmt.expBits`. -/
theorem isFiniteBinaryFloat_largestFinite {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    IsFiniteBinaryFloat fmt (largestFinite fmt) := by
  set n : ℕ := 2 ^ (fmt.fracBits + 1) - 1
  have hn_lo : 2 ^ fmt.fracBits ≤ n := by
    dsimp [n]; rw [pow_succ]
    have h1 : 1 ≤ 2 ^ fmt.fracBits := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hn_hi : n < 2 ^ (fmt.fracBits + 1) := Nat.sub_lt (by positivity) zero_lt_one
  refine Or.inr (Or.inl ⟨fmt.maxNormalExponent, (n : ℤ),
    fmt.minNormalExponent_le_maxNormalExponent h, le_rfl,
    by rw [Int.natAbs_natCast]; exact hn_lo,
    by rw [Int.natAbs_natCast]; exact hn_hi, ?_⟩)
  rw [largestFinite_def, Int.cast_natCast]
  exact (two_pow_succ_sub_one_mul_zpow fmt.fracBits fmt.maxNormalExponent).symm

/-- `smallestNormal fmt` belongs to the unbounded grid `IsBinaryFloat fmt.precision`. -/
theorem isBinaryFloat_smallestNormal (fmt : BinaryFormat) :
    IsBinaryFloat fmt.precision (smallestNormal fmt) := by
  rw [smallestNormal_def]
  exact isBinaryFloat_zpow_two fmt.one_le_precision fmt.minNormalExponent

/-- `largestFinite fmt` belongs to the unbounded grid `IsBinaryFloat fmt.precision`. -/
theorem isBinaryFloat_largestFinite (fmt : BinaryFormat) :
    IsBinaryFloat fmt.precision (largestFinite fmt) := by
  set n : ℕ := 2 ^ (fmt.fracBits + 1) - 1
  have hn_lo : 2 ^ fmt.fracBits ≤ n := by
    dsimp [n]; rw [pow_succ]
    have h1 : 1 ≤ 2 ^ fmt.fracBits := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hn_hi : n < 2 ^ (fmt.fracBits + 1) := Nat.sub_lt (by positivity) zero_lt_one
  rw [isBinaryFloat_iff]
  refine Or.inr ⟨fmt.maxNormalExponent, (n : ℤ),
    by rw [BinaryFormat.precision_def, Nat.add_sub_cancel, Int.natAbs_natCast]; exact hn_lo,
    by rw [BinaryFormat.precision_def, Int.natAbs_natCast]; exact hn_hi, ?_⟩
  rw [largestFinite_def, BinaryFormat.precision_def, Int.cast_natCast]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  exact (two_pow_succ_sub_one_mul_zpow fmt.fracBits fmt.maxNormalExponent).symm

/-- `1` is a finite IEEE-754 float whenever `2 ≤ fmt.expBits`. -/
theorem isFiniteBinaryFloat_one {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    IsFiniteBinaryFloat fmt 1 := by
  refine Or.inr (Or.inl ⟨0, (2 ^ fmt.fracBits : ℤ), fmt.minNormalExponent_nonpos h,
    by linarith [fmt.one_le_maxNormalExponent h], by simp, ?_, ?_⟩)
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self fmt.fracBits)
  · push_cast
    rw [zero_sub, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel,
      zpow_zero]

/-- If `rnBinade fmt.precision x` falls inside `[smallestNormal fmt, largestFinite fmt]` in
magnitude, then `rnBinade fmt.precision x` is a finite (normal) IEEE-754 float in `fmt`. -/
theorem isFiniteBinaryFloat_rnBinade_of_bounds {fmt : BinaryFormat} {x : ℝ}
    (hlo : smallestNormal fmt ≤ |rnBinade fmt.precision x|)
    (hhi : |rnBinade fmt.precision x| ≤ largestFinite fmt) :
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision x) := by
  set y : ℝ := rnBinade fmt.precision x
  have hy_grid : IsBinaryFloat fmt.precision y :=
    isBinaryFloat_rnBinade fmt.one_le_precision x
  rw [isBinaryFloat_iff] at hy_grid
  rcases hy_grid with hy0 | ⟨e, m, hm_lo, hm_hi, hy_eq⟩
  · exfalso
    have hpos := smallestNormal_pos fmt
    rw [hy0, abs_zero] at hlo
    linarith
  · have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hm_lo)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) := by positivity
    have hy_abs : |y| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
      rw [hy_eq, abs_mul, abs_of_pos hpow_pos, BinaryFormat.precision_def]
      simp only [Nat.cast_add, Nat.cast_one]
      have hcast : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast, show e + 1 - ((fmt.fracBits : ℤ) + 1) = e - (fmt.fracBits : ℤ) by ring]
    have hm_abs_lo : (2 : ℝ) ^ fmt.fracBits ≤ (m.natAbs : ℝ) := by
      have : 2 ^ fmt.fracBits ≤ m.natAbs := by simpa [BinaryFormat.precision_def] using hm_lo
      exact_mod_cast this
    have hm_abs_hi : (m.natAbs : ℝ) < (2 : ℝ) ^ (fmt.fracBits + 1) := by
      have : m.natAbs < 2 ^ (fmt.fracBits + 1) := by simpa [BinaryFormat.precision_def] using hm_hi
      exact_mod_cast this
    have hy_lt : |y| < (2 : ℝ) ^ (e + 1) := by
      rw [hy_abs]
      calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))
          < (2 : ℝ) ^ (fmt.fracBits + 1) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
            mul_lt_mul_of_pos_right hm_abs_hi (by positivity)
        _ = (2 : ℝ) ^ (e + 1) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; push_cast; ring
    have hy_ge : (2 : ℝ) ^ e ≤ |y| := by
      rw [hy_abs]
      calc (2 : ℝ) ^ e
          = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
        _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
            mul_le_mul_of_nonneg_right hm_abs_lo (by positivity)
    have he_lo : fmt.minNormalExponent ≤ e := by
      have hlt_pow : (2 : ℝ) ^ fmt.minNormalExponent < (2 : ℝ) ^ (e + 1) := by
        rw [← smallestNormal_def]; exact lt_of_le_of_lt hlo hy_lt
      have : fmt.minNormalExponent < e + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
      omega
    have he_hi : e ≤ fmt.maxNormalExponent := by
      have hlt_pow : (2 : ℝ) ^ e < (2 : ℝ) ^ (fmt.maxNormalExponent + 1) :=
        lt_of_le_of_lt (le_trans hy_ge hhi) (largestFinite_lt_zpow_maxNormal_add_one fmt)
      have : e < fmt.maxNormalExponent + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
      omega
    refine Or.inr (Or.inl ⟨e, m, he_lo, he_hi, by simpa [BinaryFormat.precision_def] using hm_lo,
      by simpa [BinaryFormat.precision_def] using hm_hi, ?_⟩)
    rw [hy_eq, BinaryFormat.precision_def]
    congr 2; push_cast; ring

/-- Closure of `rnBinade fmt.precision` on the normal-to-finite magnitude range
`[smallestNormal fmt, largestFinite fmt]`. -/
theorem isFiniteBinaryFloat_rnBinade {fmt : BinaryFormat} {x : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hhi : |x| ≤ largestFinite fmt) :
    IsFiniteBinaryFloat fmt (rnBinade fmt.precision x) := by
  have hp : 1 ≤ fmt.precision := fmt.one_le_precision
  have habs_rn : |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
    rcases le_total 0 x with hx | hx
    · have hnn : 0 ≤ rnBinade fmt.precision x := by
        simpa [rnBinade_zero] using rnBinade_mono hp hx
      rw [abs_of_nonneg hx, abs_of_nonneg hnn]
    · have hnp : rnBinade fmt.precision x ≤ 0 := by
        simpa [rnBinade_zero] using rnBinade_mono hp hx
      rw [abs_of_nonpos hx, abs_of_nonpos hnp, rnBinade_neg]
  have hlo' : smallestNormal fmt ≤ |rnBinade fmt.precision x| := by
    rw [habs_rn, ← rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_smallestNormal fmt)]
    exact rnBinade_mono hp hlo
  have hhi' : |rnBinade fmt.precision x| ≤ largestFinite fmt := by
    rw [habs_rn, ← rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_largestFinite fmt)]
    exact rnBinade_mono hp hhi
  exact isFiniteBinaryFloat_rnBinade_of_bounds hlo' hhi'

end FiniteBinaryFloat

/-! ### Standard IEEE-754 binary formats: binary16, binary32, binary64 -/

section StandardFormats

/-- IEEE-754 binary16 (half precision): `5` exponent bits, `10` fraction bits (`p = 11`). -/
def binary16Format : BinaryFormat := ⟨5, 10⟩

theorem binary16Format_def : binary16Format = ⟨5, 10⟩ := by rfl

/-- IEEE-754 binary32 (single precision): `8` exponent bits, `23` fraction bits (`p = 24`). -/
def binary32Format : BinaryFormat := ⟨8, 23⟩

theorem binary32Format_def : binary32Format = ⟨8, 23⟩ := by rfl

/-- IEEE-754 binary64 (double precision): `11` exponent bits, `52` fraction bits (`p = 53`). -/
def binary64Format : BinaryFormat := ⟨11, 52⟩

theorem binary64Format_def : binary64Format = ⟨11, 52⟩ := by rfl

theorem binary16Format_params :
    binary16Format.precision = 11 ∧ binary16Format.exponentBias = 15 ∧
      binary16Format.minNormalExponent = -14 ∧ binary16Format.maxNormalExponent = 15 := by
  simp [binary16Format_def, BinaryFormat.precision_def, BinaryFormat.exponentBias_def,
    BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def]

theorem binary32Format_params :
    binary32Format.precision = 24 ∧ binary32Format.exponentBias = 127 ∧
      binary32Format.minNormalExponent = -126 ∧ binary32Format.maxNormalExponent = 127 := by
  simp [binary32Format_def, BinaryFormat.precision_def, BinaryFormat.exponentBias_def,
    BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def]

theorem binary64Format_params :
    binary64Format.precision = 53 ∧ binary64Format.exponentBias = 1023 ∧
      binary64Format.minNormalExponent = -1022 ∧ binary64Format.maxNormalExponent = 1023 := by
  simp [binary64Format_def, BinaryFormat.precision_def, BinaryFormat.exponentBias_def,
    BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def]

/-! #### IEEE-754 binary16 bounds and witnesses -/

/-- Exact value of the largest finite IEEE-754 binary16 number: `65504`. -/
theorem binary16_largestFinite_eq : largestFinite binary16Format = 65504 := by
  rw [largestFinite_def, binary16Format_def, BinaryFormat.maxNormalExponent_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary16 unit roundoff `2 ^ (-11) ≈ 4.8828e-4`. -/
theorem binary16_unitRoundoff_bounds :
    (4.88 : ℝ) * 10 ^ (-4 : ℤ) < formatUnitRoundoff binary16Format ∧
      formatUnitRoundoff binary16Format < (4.89 : ℝ) * 10 ^ (-4 : ℤ) := by
  rw [formatUnitRoundoff_def, unitRoundoff_def, binary16Format_def, BinaryFormat.precision_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary16 smallest normal `2 ^ (-14) ≈ 6.1035e-5`. -/
theorem binary16_smallestNormal_bounds :
    (6.10 : ℝ) * 10 ^ (-5 : ℤ) < smallestNormal binary16Format ∧
      smallestNormal binary16Format < (6.11 : ℝ) * 10 ^ (-5 : ℤ) := by
  rw [smallestNormal_def, binary16Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary16 smallest subnormal `2 ^ (-24) ≈ 5.9605e-8`. -/
theorem binary16_smallestSubnormal_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < smallestSubnormal binary16Format ∧
      smallestSubnormal binary16Format < (5.97 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [smallestSubnormal_def, binary16Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Concrete IEEE-754 binary16 overflow witness: `largestFinite binary16Format < 2.25 * 10 ^ 9`. -/
theorem binary16_largestFinite_lt_overflow_witness :
    largestFinite binary16Format < (2.25 : ℝ) * 10 ^ (9 : ℤ) := by
  rw [binary16_largestFinite_eq]; norm_num

/-- `2.25 * 10 ^ 9` is not a finite IEEE-754 binary16 float. -/
theorem not_isFiniteBinaryFloat_binary16_overflow :
    ¬ IsFiniteBinaryFloat binary16Format ((2.25 : ℝ) * 10 ^ (9 : ℤ)) := by
  intro h
  have hle := abs_le_largestFinite_of_isFiniteBinaryFloat h
  have hlt := binary16_largestFinite_lt_overflow_witness
  have hpos : (0 : ℝ) ≤ (2.25 : ℝ) * 10 ^ (9 : ℤ) := by positivity
  rw [abs_of_nonneg hpos] at hle
  linarith

/-! #### IEEE-754 binary32 bounds -/

/-- Decimal bounds for IEEE-754 binary32 unit roundoff `2 ^ (-24) ≈ 5.9605e-8`. -/
theorem binary32_unitRoundoff_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < formatUnitRoundoff binary32Format ∧
      formatUnitRoundoff binary32Format < (5.97 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [formatUnitRoundoff_def, unitRoundoff_def, binary32Format_def, BinaryFormat.precision_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary32 largest finite `(2 - 2 ^ (-23)) * 2 ^ 127 ≈ 3.4028e38`. -/
theorem binary32_largestFinite_bounds :
    (3.402 : ℝ) * 10 ^ (38 : ℤ) < largestFinite binary32Format ∧
      largestFinite binary32Format < (3.403 : ℝ) * 10 ^ (38 : ℤ) := by
  rw [largestFinite_def, binary32Format_def, BinaryFormat.maxNormalExponent_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary32 smallest normal `2 ^ (-126) ≈ 1.1755e-38`. -/
theorem binary32_smallestNormal_bounds :
    (1.175 : ℝ) * 10 ^ (-38 : ℤ) < smallestNormal binary32Format ∧
      smallestNormal binary32Format < (1.176 : ℝ) * 10 ^ (-38 : ℤ) := by
  rw [smallestNormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-- Decimal bounds for IEEE-754 binary32 smallest subnormal `2 ^ (-149) ≈ 1.4013e-45`. -/
theorem binary32_smallestSubnormal_bounds :
    (1.401 : ℝ) * 10 ^ (-45 : ℤ) < smallestSubnormal binary32Format ∧
      smallestSubnormal binary32Format < (1.402 : ℝ) * 10 ^ (-45 : ℤ) := by
  rw [smallestSubnormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
  norm_num

/-! #### IEEE-754 binary64 bounds (via `2^100` scaling without large-exponent `norm_num`) -/

private lemma two_pow_hundred_bounds :
    ((126765 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 30 < (2 : ℝ) ^ 100 ∧
      (2 : ℝ) ^ 100 < ((126766 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 30 := by
  norm_num

private lemma two_pow_thousand_bounds :
    (((126765 : ℝ) / 10 ^ 5) ^ 10) * (10 : ℝ) ^ 300 < (2 : ℝ) ^ 1000 ∧
      (2 : ℝ) ^ 1000 < (((126766 : ℝ) / 10 ^ 5) ^ 10) * (10 : ℝ) ^ 300 := by
  obtain ⟨hlo, hhi⟩ := two_pow_hundred_bounds
  have h2pow : (2 : ℝ) ^ 1000 = ((2 : ℝ) ^ 100) ^ 10 := by
    rw [← pow_mul]
  have h10pow : (10 : ℝ) ^ 300 = ((10 : ℝ) ^ 30) ^ 10 := by
    rw [← pow_mul]
  rw [h2pow, h10pow]
  constructor
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ hlo (by positivity) (by norm_num)
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ hhi (by positivity) (by norm_num)

/-- Decimal bounds for IEEE-754 binary64 unit roundoff `2 ^ (-53) ≈ 1.1102e-16`. -/
theorem binary64_unitRoundoff_bounds :
    (1.11 : ℝ) * 10 ^ (-16 : ℤ) < formatUnitRoundoff binary64Format ∧
      formatUnitRoundoff binary64Format < (1.12 : ℝ) * 10 ^ (-16 : ℤ) := by
  simpa [formatUnitRoundoff_def, binary64Format_def, BinaryFormat.precision_def,
    binary64UnitRoundoff_def] using binary64UnitRoundoff_bounds

private lemma binary64_largestFinite_aux {P2 P10 : ℝ} (hP10_pos : 0 < P10)
    (hlo : (((126765 : ℝ) / 10 ^ 5) ^ 10) * P10 < P2)
    (hhi : P2 < (((126766 : ℝ) / 10 ^ 5) ^ 10) * P10) :
    (1.797 : ℝ) * (P10 * (10 : ℝ) ^ 8) < (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) ∧
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) < (1.798 : ℝ) * (P10 * (10 : ℝ) ^ 8) := by
  have hc_lo : (1.797 : ℝ) * 10 ^ 8 <
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 23) := by norm_num
  have hc_hi : (2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126766 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 23) <
      (1.798 : ℝ) * 10 ^ 8 := by norm_num
  have hcoeff_pos : 0 < 2 - (2 : ℝ) ^ (-52 : ℤ) := by norm_num
  have h2_23_pos : (0 : ℝ) < (2 : ℝ) ^ 23 := by positivity
  constructor
  · calc (1.797 : ℝ) * (P10 * (10 : ℝ) ^ 8)
        = ((1.797 : ℝ) * 10 ^ 8) * P10 := by ring
      _ < ((2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126765 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 23)) *
            P10 := mul_lt_mul_of_pos_right hc_lo hP10_pos
      _ = (2 - (2 : ℝ) ^ (-52 : ℤ)) *
            ((((126765 : ℝ) / 10 ^ 5) ^ 10 * P10) * (2 : ℝ) ^ 23) := by ring
      _ < (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlo h2_23_pos) hcoeff_pos
  · calc (2 - (2 : ℝ) ^ (-52 : ℤ)) * (P2 * (2 : ℝ) ^ 23)
        < (2 - (2 : ℝ) ^ (-52 : ℤ)) *
            ((((126766 : ℝ) / 10 ^ 5) ^ 10 * P10) * (2 : ℝ) ^ 23) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hhi h2_23_pos) hcoeff_pos
      _ = ((2 - (2 : ℝ) ^ (-52 : ℤ)) * (((126766 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 23)) *
            P10 := by ring
      _ < ((1.798 : ℝ) * 10 ^ 8) * P10 := mul_lt_mul_of_pos_right hc_hi hP10_pos
      _ = (1.798 : ℝ) * (P10 * (10 : ℝ) ^ 8) := by ring

/-- Decimal bounds for IEEE-754 binary64 largest finite
`(2 - 2 ^ (-52)) * 2 ^ 1023 ≈ 1.7977e308`. -/
theorem binary64_largestFinite_bounds :
    (1.797 : ℝ) * 10 ^ (308 : ℤ) < largestFinite binary64Format ∧
      largestFinite binary64Format < (1.798 : ℝ) * 10 ^ (308 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_bounds
  have h2_split : (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ 1000 * (2 : ℝ) ^ 23 := by
    rw [← zpow_natCast (2 : ℝ) 1000, ← zpow_natCast (2 : ℝ) 23,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have h10_split : (10 : ℝ) ^ (308 : ℤ) = (10 : ℝ) ^ 300 * (10 : ℝ) ^ 8 := by
    rw [← zpow_natCast (10 : ℝ) 300, ← zpow_natCast (10 : ℝ) 8,
      ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  have hfmt : largestFinite binary64Format =
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 23) := by
    rw [largestFinite_def, binary64Format_def, BinaryFormat.maxNormalExponent_def]
    have hexp : (2 ^ (11 - 1) : ℤ) - 1 = 1023 := by norm_num
    rw [hexp, ← h2_split]
    rfl
  rw [hfmt, h10_split]
  exact binary64_largestFinite_aux (pow_pos (by norm_num) 300) hlo hhi

private lemma binary64_smallestNormal_aux {P2 P10 : ℝ} (hP2_pos : 0 < P2) (hP10_pos : 0 < P10)
    (hlo : (((126765 : ℝ) / 10 ^ 5) ^ 10) * P10 < P2)
    (hhi : P2 < (((126766 : ℝ) / 10 ^ 5) ^ 10) * P10) :
    (2.224 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 8)) < 1 / (P2 * (2 : ℝ) ^ 22) ∧
      1 / (P2 * (2 : ℝ) ^ 22) < (2.226 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 8)) := by
  have hc_lo : (((126766 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 22) * (2.224 : ℝ) < (10 : ℝ) ^ 8 := by
    norm_num
  have hc_hi : (10 : ℝ) ^ 8 < (((126765 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 22) * (2.226 : ℝ) := by
    norm_num
  have h2_22_pos : (0 : ℝ) < (2 : ℝ) ^ 22 := by positivity
  have h2_pos : 0 < P2 * (2 : ℝ) ^ 22 := mul_pos hP2_pos h2_22_pos
  have h10_pos : 0 < P10 * (10 : ℝ) ^ 8 := mul_pos hP10_pos (pow_pos (by norm_num) 8)
  constructor
  · have hmul : (2.224 : ℝ) * (P2 * (2 : ℝ) ^ 22) < P10 * (10 : ℝ) ^ 8 := by
      calc (2.224 : ℝ) * (P2 * (2 : ℝ) ^ 22)
          < (2.224 : ℝ) * ((((126766 : ℝ) / 10 ^ 5) ^ 10 * P10) * (2 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hhi h2_22_pos) (by norm_num)
        _ = ((((126766 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 22) * (2.224 : ℝ)) * P10 := by ring
        _ < (10 : ℝ) ^ 8 * P10 := mul_lt_mul_of_pos_right hc_lo hP10_pos
        _ = P10 * (10 : ℝ) ^ 8 := by ring
    rw [mul_one_div, div_lt_div_iff₀ h10_pos h2_pos, one_mul]
    exact hmul
  · have hmul : P10 * (10 : ℝ) ^ 8 < (2.226 : ℝ) * (P2 * (2 : ℝ) ^ 22) := by
      calc P10 * (10 : ℝ) ^ 8
          = (10 : ℝ) ^ 8 * P10 := by ring
        _ < ((((126765 : ℝ) / 10 ^ 5) ^ 10 * (2 : ℝ) ^ 22) * (2.226 : ℝ)) * P10 :=
            mul_lt_mul_of_pos_right hc_hi hP10_pos
        _ = (2.226 : ℝ) * ((((126765 : ℝ) / 10 ^ 5) ^ 10 * P10) * (2 : ℝ) ^ 22) := by ring
        _ < (2.226 : ℝ) * (P2 * (2 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlo h2_22_pos) (by norm_num)
    rw [mul_one_div, div_lt_div_iff₀ h2_pos h10_pos, one_mul]
    exact hmul

/-- Decimal bounds for IEEE-754 binary64 smallest normal `2 ^ (-1022) ≈ 2.2251e-308`. -/
theorem binary64_smallestNormal_bounds :
    (2.224 : ℝ) * 10 ^ (-308 : ℤ) < smallestNormal binary64Format ∧
      smallestNormal binary64Format < (2.226 : ℝ) * 10 ^ (-308 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_bounds
  have h2_inv : smallestNormal binary64Format = 1 / ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 22) := by
    rw [smallestNormal_def, binary64Format_def, BinaryFormat.minNormalExponent_def]
    have hexp : (2 : ℤ) - 2 ^ (11 - 1) = -(1022 : ℕ) := by norm_num
    rw [hexp, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_inv : (10 : ℝ) ^ (-308 : ℤ) = 1 / ((10 : ℝ) ^ 300 * (10 : ℝ) ^ 8) := by
    rw [show (-308 : ℤ) = -(308 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div, ← pow_add]
  rw [h2_inv, h10_inv]
  exact binary64_smallestNormal_aux (pow_pos (by norm_num) 1000) (pow_pos (by norm_num) 300) hlo hhi

private lemma binary64_smallestSubnormal_aux {P2 P10 : ℝ} (hP2_pos : 0 < P2) (hP10_pos : 0 < P10)
    (hlo : (((126765 : ℝ) / 10 ^ 5) ^ 10) * P10 < P2)
    (hhi : P2 < (((126766 : ℝ) / 10 ^ 5) ^ 10) * P10) :
    (4.940 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 24)) < 1 / (P2 * (2 : ℝ) ^ 74) ∧
      1 / (P2 * (2 : ℝ) ^ 74) < (4.941 : ℝ) * (1 / (P10 * (10 : ℝ) ^ 24)) := by
  have h74 : ((188894 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22 < (2 : ℝ) ^ 74 ∧
      (2 : ℝ) ^ 74 < ((188895 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22 := by norm_num
  have hc_lo : (((126766 : ℝ) / 10 ^ 5) ^ 10 * ((188895 : ℝ) / 10 ^ 5)) * (4.940 : ℝ) <
      (10 : ℝ) ^ 2 := by norm_num
  have hc_hi : (10 : ℝ) ^ 2 <
      (((126765 : ℝ) / 10 ^ 5) ^ 10 * ((188894 : ℝ) / 10 ^ 5)) * (4.941 : ℝ) := by norm_num
  have h10_22_pos : (0 : ℝ) < (10 : ℝ) ^ 22 := pow_pos (by norm_num) 22
  have h2_pos : 0 < P2 * (2 : ℝ) ^ 74 := mul_pos hP2_pos (pow_pos (by norm_num) 74)
  have h10_pos : 0 < P10 * (10 : ℝ) ^ 24 := mul_pos hP10_pos (pow_pos (by norm_num) 24)
  constructor
  · have hmul : (4.940 : ℝ) * (P2 * (2 : ℝ) ^ 74) < P10 * (10 : ℝ) ^ 24 := by
      have hprod : P2 * (2 : ℝ) ^ 74 <
          (((126766 : ℝ) / 10 ^ 5) ^ 10 * P10) * (((188895 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22) :=
        mul_lt_mul'' hhi h74.2 hP2_pos.le (by positivity)
      calc (4.940 : ℝ) * (P2 * (2 : ℝ) ^ 74)
          < (4.940 : ℝ) * ((((126766 : ℝ) / 10 ^ 5) ^ 10 * P10) *
              (((188895 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22)) :=
            mul_lt_mul_of_pos_left hprod (by norm_num)
        _ = ((((126766 : ℝ) / 10 ^ 5) ^ 10 * ((188895 : ℝ) / 10 ^ 5)) * (4.940 : ℝ)) *
              (P10 * (10 : ℝ) ^ 22) := by ring
        _ < (10 : ℝ) ^ 2 * (P10 * (10 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_right hc_lo (mul_pos hP10_pos h10_22_pos)
        _ = P10 * (10 : ℝ) ^ 24 := by
            rw [show (10 : ℝ) ^ 24 = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 22 by rw [← pow_add]]; ring
    rw [mul_one_div, div_lt_div_iff₀ h10_pos h2_pos, one_mul]
    exact hmul
  · have hmul : P10 * (10 : ℝ) ^ 24 < (4.941 : ℝ) * (P2 * (2 : ℝ) ^ 74) := by
      have hprod : (((126765 : ℝ) / 10 ^ 5) ^ 10 * P10) *
          (((188894 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22) < P2 * (2 : ℝ) ^ 74 :=
        mul_lt_mul'' hlo h74.1 (mul_nonneg (by positivity) hP10_pos.le) (by positivity)
      calc P10 * (10 : ℝ) ^ 24
          = (10 : ℝ) ^ 2 * (P10 * (10 : ℝ) ^ 22) := by
            rw [show (10 : ℝ) ^ 24 = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 22 by rw [← pow_add]]; ring
        _ < ((((126765 : ℝ) / 10 ^ 5) ^ 10 * ((188894 : ℝ) / 10 ^ 5)) * (4.941 : ℝ)) *
              (P10 * (10 : ℝ) ^ 22) :=
            mul_lt_mul_of_pos_right hc_hi (mul_pos hP10_pos h10_22_pos)
        _ = (4.941 : ℝ) * ((((126765 : ℝ) / 10 ^ 5) ^ 10 * P10) *
              (((188894 : ℝ) / 10 ^ 5) * (10 : ℝ) ^ 22)) := by ring
        _ < (4.941 : ℝ) * (P2 * (2 : ℝ) ^ 74) :=
            mul_lt_mul_of_pos_left hprod (by norm_num)
    rw [mul_one_div, div_lt_div_iff₀ h2_pos h10_pos, one_mul]
    exact hmul

/-- Decimal bounds for IEEE-754 binary64 smallest subnormal `2 ^ (-1074) ≈ 4.9407e-324`. -/
theorem binary64_smallestSubnormal_bounds :
    (4.940 : ℝ) * 10 ^ (-324 : ℤ) < smallestSubnormal binary64Format ∧
      smallestSubnormal binary64Format < (4.941 : ℝ) * 10 ^ (-324 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_pow_thousand_bounds
  have h2_inv : smallestSubnormal binary64Format = 1 / ((2 : ℝ) ^ 1000 * (2 : ℝ) ^ 74) := by
    rw [smallestSubnormal_def, binary64Format_def, BinaryFormat.minNormalExponent_def]
    have hexp : (2 : ℤ) - 2 ^ (11 - 1) - (52 : ℕ) = -(1074 : ℕ) := by norm_num
    rw [hexp, zpow_neg, zpow_natCast, one_div, ← pow_add]
  have h10_inv : (10 : ℝ) ^ (-324 : ℤ) = 1 / ((10 : ℝ) ^ 300 * (10 : ℝ) ^ 24) := by
    rw [show (-324 : ℤ) = -(324 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div, ← pow_add]
  rw [h2_inv, h10_inv]
  exact binary64_smallestSubnormal_aux (pow_pos (by norm_num) 1000) (pow_pos (by norm_num) 300)
    hlo hhi

/-- Non-vacuity witness for `IsFiniteBinaryFloat` across all three standard IEEE-754 formats:
smallest subnormal, smallest normal, `1`, and largest finite values are all finite floats. -/
theorem exists_isFiniteBinaryFloat_standard_witnesses :
    (IsFiniteBinaryFloat binary16Format (smallestSubnormal binary16Format) ∧
      IsFiniteBinaryFloat binary16Format (smallestNormal binary16Format) ∧
      IsFiniteBinaryFloat binary16Format (largestFinite binary16Format)) ∧
    (IsFiniteBinaryFloat binary32Format (smallestSubnormal binary32Format) ∧
      IsFiniteBinaryFloat binary32Format (smallestNormal binary32Format) ∧
      IsFiniteBinaryFloat binary32Format (largestFinite binary32Format)) ∧
    (IsFiniteBinaryFloat binary64Format (smallestSubnormal binary64Format) ∧
      IsFiniteBinaryFloat binary64Format (smallestNormal binary64Format) ∧
      IsFiniteBinaryFloat binary64Format (largestFinite binary64Format)) :=
  ⟨⟨isFiniteBinaryFloat_smallestSubnormal (by simp [binary16Format_def]),
    isFiniteBinaryFloat_smallestNormal (by simp [binary16Format_def]),
    isFiniteBinaryFloat_largestFinite (by simp [binary16Format_def])⟩,
   ⟨isFiniteBinaryFloat_smallestSubnormal (by simp [binary32Format_def]),
    isFiniteBinaryFloat_smallestNormal (by simp [binary32Format_def]),
    isFiniteBinaryFloat_largestFinite (by simp [binary32Format_def])⟩,
   ⟨isFiniteBinaryFloat_smallestSubnormal (by simp [binary64Format_def]),
    isFiniteBinaryFloat_smallestNormal (by simp [binary64Format_def]),
    isFiniteBinaryFloat_largestFinite (by simp [binary64Format_def])⟩⟩

/-- Non-tautology witness: `1 + formatUnitRoundoff fmt` is not a finite float in `binary16`,
`binary32`, or `binary64`. -/
theorem not_isFiniteBinaryFloat_one_add_unitRoundoff (fmt : BinaryFormat) :
    ¬ IsFiniteBinaryFloat fmt (1 + formatUnitRoundoff fmt) := by
  intro h
  have hgrid := isBinaryFloat_of_isFiniteBinaryFloat h
  rcases eq_or_lt_of_le fmt.one_le_precision with hp1 | hpge2
  · have hhalf : formatUnitRoundoff fmt = 1 / 2 := by
      rw [formatUnitRoundoff_def, unitRoundoff_def, ← hp1]; norm_num
    rw [hhalf] at hgrid
    have hfix := rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hgrid
    have hval : rnBinade fmt.precision (1 + 1 / 2) = 2 := by
      rw [← hp1, rnBinade_of_ne_zero 1 (by norm_num),
        binadeUlp_of_ne_zero 1 (by norm_num)]
      have hexp : binadeExponent ((1 : ℝ) + 1 / 2) = 0 := by
        rw [binadeExponent_eq_iff (by norm_num)]
        norm_num
      rw [hexp]
      norm_num [roundEven_def]
    linarith
  · have hfix := rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hgrid
    have habs : rnBinade fmt.precision (1 + formatUnitRoundoff fmt) = 1 :=
      rnBinade_one_add_eq_one_of_le hpge2 (formatUnitRoundoff_pos fmt).le le_rfl
    linarith [formatUnitRoundoff_pos fmt]

end StandardFormats

end FloatingPoint
