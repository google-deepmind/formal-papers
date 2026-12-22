module

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Extended Floating-Point Arithmetic, Safe Ranges, and Rounding Regimes

This module extends `PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat` (`BinaryFormat`,
`IsFiniteBinaryFloat`, `smallestNormal`, `smallestSubnormal`, `largestFinite`, `binary32Format`,
`binary64Format`) with overflow thresholds, safe-scaling ranges, extended floating-point values
(`ExtFloat` with finite reals, signed infinities, and `nan`), format-aware round-to-nearest
ties-to-even (`rnFormat`), and IEEE-754 extended arithmetic (`extAdd`, `extSub`, `extMul`,
`extDiv`).

## Main declarations

- `FloatingPoint.invSmallestNormal`, `FloatingPoint.overflowThreshold`,
  `FloatingPoint.inSafeRange`, `FloatingPoint.inSafeRange_inv_iff`,
  `FloatingPoint.smallestNormal_binary32`, `FloatingPoint.invSmallestNormal_binary32`,
  `FloatingPoint.smallestSubnormal_binary32`, `FloatingPoint.largestFinite_binary32`,
  `FloatingPoint.overflowThreshold_binary32`, and their `binary64Format` counterparts.
- `FloatingPoint.isFiniteBinaryFloat_abs_iff`, `FloatingPoint.isBinaryFloat_mul_zpow_two`,
  `FloatingPoint.isFiniteBinaryFloat_mul_zpow_two_of_bounds`,
  `FloatingPoint.rnBinade_one_sub_eq_one_of_le`.
- `FloatingPoint.ExtFloat`, `FloatingPoint.ExtFloat.isFinite`, `FloatingPoint.ExtFloat.isInf`,
  `FloatingPoint.ExtFloat.isNaN`, `FloatingPoint.ExtFloat.toReal`,
  `FloatingPoint.ExtFloat.extNeg`, `FloatingPoint.ExtFloat.extAbs`.
- `FloatingPoint.rnFormat`, `FloatingPoint.extAdd`, `FloatingPoint.extSub`,
  `FloatingPoint.extMul`, `FloatingPoint.extDiv`.
- `FloatingPoint.rnFormat_eq_zero_of_abs_lt_half_smallestSubnormal`,
  `FloatingPoint.rnFormat_eq_inf_of_overflowThreshold_le`,
  `FloatingPoint.rnFormat_eq_finite_rnBinade`,
  `FloatingPoint.rnFormat_normal_abs_le_largestFinite`,
  `FloatingPoint.isFiniteBinaryFloat_of_rnFormat_eq_finite`,
  `FloatingPoint.rnFormat_eq_finite_self_iff`, `FloatingPoint.isFloatRound_rnFormat_normal`,
  `FloatingPoint.rnFormat_mul_zpow_two_exact`, `FloatingPoint.exists_rnFormat_regimes_witnesses`.

## References

* Weslley da Silva Pereira, *An algorithm for scaling vectors by the reciprocal of a complex
  number*, arXiv:2311.05736 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Safe scaling ranges, overflow thresholds, and standard format constants -/

section FormatExtensions

/-- Reciprocal of the smallest positive normal number `2 ^ (-minNormalExponent)`. -/
noncomputable def invSmallestNormal (fmt : BinaryFormat) : ℝ :=
  (2 : ℝ) ^ (-fmt.minNormalExponent)

/-- Definitional expansion of `FloatingPoint.invSmallestNormal`. -/
theorem invSmallestNormal_def (fmt : BinaryFormat) :
    invSmallestNormal fmt = (2 : ℝ) ^ (-fmt.minNormalExponent) := by rfl

/-- `invSmallestNormal fmt` is strictly positive. -/
theorem invSmallestNormal_pos (fmt : BinaryFormat) : 0 < invSmallestNormal fmt := by
  rw [invSmallestNormal_def]; positivity

/-- `smallestNormal fmt ≤ 1` whenever `2 ≤ fmt.expBits`. -/
theorem smallestNormal_le_one {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    smallestNormal fmt ≤ 1 := by
  rw [smallestNormal_def]
  exact zpow_le_one_of_nonpos₀ (by norm_num) (fmt.minNormalExponent_nonpos h)

/-- `1 ≤ invSmallestNormal fmt` whenever `2 ≤ fmt.expBits`. -/
theorem one_le_invSmallestNormal {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    1 ≤ invSmallestNormal fmt := by
  rw [invSmallestNormal_def]
  exact one_le_zpow₀ (by norm_num) (by linarith [fmt.minNormalExponent_nonpos h])

/-- Exact reciprocal identity `smallestNormal fmt * invSmallestNormal fmt = 1`. -/
theorem smallestNormal_mul_invSmallestNormal (fmt : BinaryFormat) :
    smallestNormal fmt * invSmallestNormal fmt = 1 := by
  rw [smallestNormal_def, invSmallestNormal_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero]

/-- `invSmallestNormal fmt = (smallestNormal fmt)⁻¹`. -/
theorem invSmallestNormal_eq_inv_smallestNormal (fmt : BinaryFormat) :
    invSmallestNormal fmt = (smallestNormal fmt)⁻¹ := by
  rw [invSmallestNormal_def, smallestNormal_def, zpow_neg]

/-- `smallestSubnormal fmt < smallestNormal fmt` whenever `1 ≤ fmt.fracBits`. -/
theorem smallestSubnormal_lt_smallestNormal {fmt : BinaryFormat} (h : 1 ≤ fmt.fracBits) :
    smallestSubnormal fmt < smallestNormal fmt := by
  rw [smallestSubnormal_def, smallestNormal_def]
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Exact scaling relation `2 ^ fmt.fracBits * smallestSubnormal fmt = smallestNormal fmt`. -/
theorem pow_fracBits_mul_smallestSubnormal (fmt : BinaryFormat) :
    (2 : ℝ) ^ fmt.fracBits * smallestSubnormal fmt = smallestNormal fmt := by
  rw [smallestSubnormal_def, smallestNormal_def, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- `(2 : ℝ) ^ fmt.maxNormalExponent ≤ largestFinite fmt` for every `BinaryFormat`. -/
theorem zpow_maxNormal_le_largestFinite (fmt : BinaryFormat) :
    (2 : ℝ) ^ fmt.maxNormalExponent ≤ largestFinite fmt := by
  rw [largestFinite_def]
  have hle : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ fmt.maxNormalExponent = 1 * (2 : ℝ) ^ fmt.maxNormalExponent := (one_mul _).symm
    _ ≤ (2 - (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `1 < largestFinite fmt` whenever `2 ≤ fmt.expBits`. -/
theorem one_lt_largestFinite {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    1 < largestFinite fmt := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ fmt.maxNormalExponent := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ fmt.maxNormalExponent :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (fmt.one_le_maxNormalExponent h)
  exact lt_of_lt_of_le (by norm_num) (le_trans hpow (zpow_maxNormal_le_largestFinite fmt))

/-- `invSmallestNormal fmt` is a finite IEEE-754 float whenever `2 ≤ fmt.expBits`. -/
theorem isFiniteBinaryFloat_invSmallestNormal {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    IsFiniteBinaryFloat fmt (invSmallestNormal fmt) := by
  have hle_max : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  refine Or.inr (Or.inl ⟨-fmt.minNormalExponent, (2 ^ fmt.fracBits : ℤ),
    by linarith [fmt.minNormalExponent_nonpos h], hle_max, by simp, ?_, ?_⟩)
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self fmt.fracBits)
  · rw [invSmallestNormal_def]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

/-- Round-to-nearest-even overflow threshold `(2 - 2 ^ (-precision)) * 2 ^ maxNormalExponent`. -/
noncomputable def overflowThreshold (fmt : BinaryFormat) : ℝ :=
  (2 - (2 : ℝ) ^ (-(fmt.precision : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent

/-- Definitional expansion of `FloatingPoint.overflowThreshold`. -/
theorem overflowThreshold_def (fmt : BinaryFormat) :
    overflowThreshold fmt =
      (2 - (2 : ℝ) ^ (-(fmt.precision : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent := by rfl

/-- `overflowThreshold fmt` is strictly positive for every `BinaryFormat`. -/
theorem overflowThreshold_pos (fmt : BinaryFormat) : 0 < overflowThreshold fmt := by
  rw [overflowThreshold_def]
  have h1 : (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
            have := fmt.one_le_precision; omega)
      _ = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) < (2 : ℝ) ^ fmt.maxNormalExponent := by positivity
  nlinarith

/-- `largestFinite fmt < overflowThreshold fmt` for every `BinaryFormat`. -/
theorem largestFinite_lt_overflowThreshold (fmt : BinaryFormat) :
    largestFinite fmt < overflowThreshold fmt := by
  rw [largestFinite_def, overflowThreshold_def]
  have hlt : (2 : ℝ) ^ (-(fmt.precision : ℤ)) < (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by
      rw [BinaryFormat.precision_def]; omega)
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- `overflowThreshold fmt < 2 ^ (fmt.maxNormalExponent + 1)` for every `BinaryFormat`. -/
theorem overflowThreshold_lt_zpow (fmt : BinaryFormat) :
    overflowThreshold fmt < (2 : ℝ) ^ (fmt.maxNormalExponent + 1) := by
  rw [overflowThreshold_def, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(fmt.precision : ℤ)) := by positivity
  have he : (0 : ℝ) < (2 : ℝ) ^ fmt.maxNormalExponent := by positivity
  calc (2 - (2 : ℝ) ^ (-(fmt.precision : ℤ))) * (2 : ℝ) ^ fmt.maxNormalExponent
      < 2 * (2 : ℝ) ^ fmt.maxNormalExponent := mul_lt_mul_of_pos_right (by linarith) he
    _ = (2 : ℝ) ^ fmt.maxNormalExponent * 2 := mul_comm _ _

/-- `smallestNormal fmt < overflowThreshold fmt` whenever `2 ≤ fmt.expBits`. -/
theorem smallestNormal_lt_overflowThreshold {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) :
    smallestNormal fmt < overflowThreshold fmt :=
  lt_of_le_of_lt (smallestNormal_le_largestFinite h) (largestFinite_lt_overflowThreshold fmt)

/-- `invSmallestNormal fmt < overflowThreshold fmt` for every `BinaryFormat`. -/
theorem invSmallestNormal_lt_overflowThreshold (fmt : BinaryFormat) :
    invSmallestNormal fmt < overflowThreshold fmt := by
  have hle_max : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  have hle : invSmallestNormal fmt ≤ largestFinite fmt := by
    rw [invSmallestNormal_def]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_max)
      (zpow_maxNormal_le_largestFinite fmt)
  exact lt_of_le_of_lt hle (largestFinite_lt_overflowThreshold fmt)

/-- Safe-scaling magnitude range `[smallestNormal fmt, invSmallestNormal fmt]` closed under
reciprocal. -/
def inSafeRange (fmt : BinaryFormat) (x : ℝ) : Prop :=
  smallestNormal fmt ≤ |x| ∧ |x| ≤ invSmallestNormal fmt

/-- Definitional expansion of `FloatingPoint.inSafeRange`. -/
theorem inSafeRange_def (fmt : BinaryFormat) (x : ℝ) :
    inSafeRange fmt x = (smallestNormal fmt ≤ |x| ∧ |x| ≤ invSmallestNormal fmt) := by rfl

/-- Characterization of `FloatingPoint.inSafeRange`. -/
theorem inSafeRange_iff (fmt : BinaryFormat) (x : ℝ) :
    inSafeRange fmt x ↔ smallestNormal fmt ≤ |x| ∧ |x| ≤ invSmallestNormal fmt := by rfl

/-- Safe range is symmetric under negation. -/
@[simp, grind =] theorem inSafeRange_neg (fmt : BinaryFormat) (x : ℝ) :
    inSafeRange fmt (-x) ↔ inSafeRange fmt x := by simp [inSafeRange_iff]

/-- Safe range depends only on absolute value. -/
@[simp, grind =] theorem inSafeRange_abs (fmt : BinaryFormat) (x : ℝ) :
    inSafeRange fmt |x| ↔ inSafeRange fmt x := by simp [inSafeRange_iff]

/-- `1` lies in `inSafeRange fmt` whenever `2 ≤ fmt.expBits`. -/
theorem inSafeRange_one {fmt : BinaryFormat} (h : 2 ≤ fmt.expBits) : inSafeRange fmt 1 := by
  simpa [inSafeRange_iff] using ⟨smallestNormal_le_one h, one_le_invSmallestNormal h⟩

/-- `inSafeRange` is invariant under multiplicative inversion. -/
theorem inSafeRange_inv_iff (fmt : BinaryFormat) (x : ℝ) :
    inSafeRange fmt x⁻¹ ↔ inSafeRange fmt x := by
  by_cases hx : x = 0
  · subst hx; simp [inSafeRange_iff, (smallestNormal_pos fmt).not_ge]
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    have hsf_pos : 0 < smallestNormal fmt := smallestNormal_pos fmt
    have hinv_eq : invSmallestNormal fmt = 1 / smallestNormal fmt := by
      rw [eq_div_iff hsf_pos.ne', mul_comm, smallestNormal_mul_invSmallestNormal]
    rw [inSafeRange_iff, inSafeRange_iff, abs_inv, ← one_div, hinv_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [le_div_iff₀ hxpos] at h1
      rw [div_le_iff₀ hxpos, one_div_mul_eq_div, le_div_iff₀ hsf_pos] at h2
      exact ⟨by linarith, (le_div_iff₀ hsf_pos).mpr (by linarith)⟩
    · rw [le_div_iff₀ hsf_pos] at h2
      refine ⟨(le_div_iff₀ hxpos).mpr (by linarith), (div_le_iff₀ hxpos).mpr ?_⟩
      rw [one_div_mul_eq_div, le_div_iff₀ hsf_pos]; linarith

/-- Precision of `binary32Format` is `24`. -/
theorem binary32Format_precision : binary32Format.precision = 24 := binary32Format_params.1

/-- Minimum normal exponent of `binary32Format` is `-126`. -/
theorem binary32Format_minNormalExponent : binary32Format.minNormalExponent = -126 :=
  binary32Format_params.2.2.1

/-- Maximum normal exponent of `binary32Format` is `127`. -/
theorem binary32Format_maxNormalExponent : binary32Format.maxNormalExponent = 127 :=
  binary32Format_params.2.2.2

/-- Exact `smallestNormal` for `binary32Format`: `2 ^ (-126)`. -/
theorem smallestNormal_binary32 : smallestNormal binary32Format = (2 : ℝ) ^ (-126 : ℤ) := by
  rw [smallestNormal_def, binary32Format_minNormalExponent]

/-- Exact `invSmallestNormal` for `binary32Format`: `2 ^ 126`. -/
theorem invSmallestNormal_binary32 :
    invSmallestNormal binary32Format = (2 : ℝ) ^ (126 : ℤ) := by
  rw [invSmallestNormal_def, binary32Format_minNormalExponent]; norm_num

/-- Exact `smallestSubnormal` for `binary32Format`: `2 ^ (-149)`. -/
theorem smallestSubnormal_binary32 :
    smallestSubnormal binary32Format = (2 : ℝ) ^ (-149 : ℤ) := by
  rw [smallestSubnormal_def, binary32Format_minNormalExponent, binary32Format_def]; norm_num

/-- Exact `largestFinite` for `binary32Format`: `(2 - 2 ^ (-23)) * 2 ^ 127`. -/
theorem largestFinite_binary32 :
    largestFinite binary32Format = (2 - (2 : ℝ) ^ (-23 : ℤ)) * (2 : ℝ) ^ (127 : ℤ) := by
  rw [largestFinite_def, binary32Format_maxNormalExponent, binary32Format_def]; norm_num

/-- Exact `overflowThreshold` for `binary32Format`: `(2 - 2 ^ (-24)) * 2 ^ 127`. -/
theorem overflowThreshold_binary32 :
    overflowThreshold binary32Format = (2 - (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (127 : ℤ) := by
  rw [overflowThreshold_def, binary32Format_precision, binary32Format_maxNormalExponent]; norm_num

/-- Precision of `binary64Format` is `53`. -/
theorem binary64Format_precision : binary64Format.precision = 53 := binary64Format_params.1

/-- Minimum normal exponent of `binary64Format` is `-1022`. -/
theorem binary64Format_minNormalExponent : binary64Format.minNormalExponent = -1022 :=
  binary64Format_params.2.2.1

/-- Maximum normal exponent of `binary64Format` is `1023`. -/
theorem binary64Format_maxNormalExponent : binary64Format.maxNormalExponent = 1023 :=
  binary64Format_params.2.2.2

/-- Exact `smallestNormal` for `binary64Format`: `2 ^ (-1022)`. -/
theorem smallestNormal_binary64 : smallestNormal binary64Format = (2 : ℝ) ^ (-1022 : ℤ) := by
  rw [smallestNormal_def, binary64Format_minNormalExponent]

/-- Exact `invSmallestNormal` for `binary64Format`: `2 ^ 1022`. -/
theorem invSmallestNormal_binary64 :
    invSmallestNormal binary64Format = (2 : ℝ) ^ (1022 : ℤ) := by
  rw [invSmallestNormal_def, binary64Format_minNormalExponent]; norm_num

/-- Exact `smallestSubnormal` for `binary64Format`: `2 ^ (-1074)`. -/
theorem smallestSubnormal_binary64 :
    smallestSubnormal binary64Format = (2 : ℝ) ^ (-1074 : ℤ) := by
  rw [smallestSubnormal_def, binary64Format_minNormalExponent, binary64Format_def]; norm_num

/-- Exact `largestFinite` for `binary64Format`: `(2 - 2 ^ (-52)) * 2 ^ 1023`. -/
theorem largestFinite_binary64 :
    largestFinite binary64Format = (2 - (2 : ℝ) ^ (-52 : ℤ)) * (2 : ℝ) ^ (1023 : ℤ) := by
  rw [largestFinite_def, binary64Format_maxNormalExponent, binary64Format_def]; norm_num

/-- Exact `overflowThreshold` for `binary64Format`: `(2 - 2 ^ (-53)) * 2 ^ 1023`. -/
theorem overflowThreshold_binary64 :
    overflowThreshold binary64Format = (2 - (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (1023 : ℤ) := by
  rw [overflowThreshold_def, binary64Format_precision, binary64Format_maxNormalExponent]
  norm_num

end FormatExtensions

/-! ### Finite grid scaling and below-1 absorption -/

section FiniteGridExtensions

/-- `IsFiniteBinaryFloat fmt` depends only on absolute value. -/
theorem isFiniteBinaryFloat_abs_iff (fmt : BinaryFormat) (x : ℝ) :
    IsFiniteBinaryFloat fmt |x| ↔ IsFiniteBinaryFloat fmt x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, isFiniteBinaryFloat_neg_iff]

/-- `IsBinaryFloat p` is closed under scaling by powers of two `2 ^ k`. -/
theorem isBinaryFloat_mul_zpow_two {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rw [isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · simp
  · refine Or.inr ⟨e + k, m, hlo, hhi, ?_⟩
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring

/-- Finite IEEE-754 floats scaled by `2 ^ k` remain finite IEEE-754 floats whenever their
magnitude stays within `[smallestNormal fmt, largestFinite fmt]`. -/
theorem isFiniteBinaryFloat_mul_zpow_two_of_bounds {fmt : BinaryFormat} {x : ℝ} (k : ℤ)
    (hx : IsFiniteBinaryFloat fmt x)
    (hlo : smallestNormal fmt ≤ |x * (2 : ℝ) ^ k|)
    (hhi : |x * (2 : ℝ) ^ k| ≤ largestFinite fmt) :
    IsFiniteBinaryFloat fmt (x * (2 : ℝ) ^ k) := by
  have hgrid : IsBinaryFloat fmt.precision (x * (2 : ℝ) ^ k) :=
    isBinaryFloat_mul_zpow_two (isBinaryFloat_of_isFiniteBinaryFloat hx) k
  have hx_rn : rnBinade fmt.precision (x * (2 : ℝ) ^ k) = x * (2 : ℝ) ^ k :=
    rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hgrid
  rw [← hx_rn]
  exact isFiniteBinaryFloat_rnBinade (by simpa [hx_rn] using hlo) (by simpa [hx_rn] using hhi)

/-- **Below-1 absorption**: for `2 ≤ p` and `0 ≤ δ ≤ unitRoundoff p / 2`, rounding `1 - δ`
gives `rnBinade p (1 - δ) = 1`. -/
theorem rnBinade_one_sub_eq_one_of_le {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ ≤ unitRoundoff p / 2) : rnBinade p (1 - δ) = 1 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simpa using rnBinade_one (by omega)
  · have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
    have hu_le : unitRoundoff p ≤ 1 / 4 := by
      rw [unitRoundoff_def]
      calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 / 4 := by norm_num
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hexp : binadeExponent (1 - δ) = -1 := by
      rw [binadeExponent_eq_iff h1δ_pos.ne', abs_of_pos h1δ_pos]; norm_num; constructor <;> linarith
    have hulp : binadeUlp p (1 - δ) = unitRoundoff p := by
      rw [binadeUlp_of_ne_zero p h1δ_pos.ne', hexp, unitRoundoff_def]; congr 1; ring
    have htwo_pow : ((2 ^ p : ℤ) : ℝ) * unitRoundoff p = 1 := by
      rw [unitRoundoff_def]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hdiff_le : |(1 - δ) / unitRoundoff p - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
      have hinv : (1 : ℝ) / unitRoundoff p = ((2 ^ p : ℤ) : ℝ) := by
        rw [div_eq_iff hu_pos.ne', htwo_pow]
      rw [show (1 - δ) / unitRoundoff p - ((2 ^ p : ℤ) : ℝ) = -(δ / unitRoundoff p) by
        rw [sub_div, hinv]; ring, abs_neg, abs_of_nonneg (div_nonneg hpos.le hu_pos.le),
        div_le_iff₀ hu_pos]
      linarith
    have heven : Even (2 ^ p : ℤ) := by
      rw [show p = (p - 1) + 1 by omega, pow_succ']; exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
    rw [rnBinade_of_ne_zero p h1δ_pos.ne', hulp,
      roundEven_eq_of_even_of_abs_sub_le_half heven hdiff_le, htwo_pow]

end FiniteGridExtensions

/-! ### Extended IEEE-754 value carrier and arithmetic -/

section ExtendedArithmetic

/-- Extended IEEE-754 value: finite real value, signed infinity (`neg = true` for `-∞`,
`neg = false` for `+∞`), or NaN. -/
inductive ExtFloat where
  /-- Finite real value. -/
  | finite (val : ℝ)
  /-- Signed infinity (`neg = true` for `-∞`, `neg = false` for `+∞`). -/
  | inf (neg : Bool)
  /-- Not-a-Number (`NaN`). -/
  | nan

namespace ExtFloat

/-- Boolean predicate checking whether an `ExtFloat` is finite. -/
def isFinite : ExtFloat → Bool | .finite _ => true | _ => false

/-- Definitional expansion of `ExtFloat.isFinite`. -/
theorem isFinite_def (z : ExtFloat) :
    z.isFinite = match z with | .finite _ => true | _ => false := by rfl

@[simp, grind =] theorem isFinite_finite (x : ℝ) : (ExtFloat.finite x).isFinite = true := by rfl

@[simp, grind =] theorem isFinite_inf (s : Bool) : (ExtFloat.inf s).isFinite = false := by rfl

@[simp, grind =] theorem isFinite_nan : ExtFloat.nan.isFinite = false := by rfl

/-- Boolean predicate checking whether an `ExtFloat` is an infinity. -/
def isInf : ExtFloat → Bool | .inf _ => true | _ => false

/-- Definitional expansion of `ExtFloat.isInf`. -/
theorem isInf_def (z : ExtFloat) : z.isInf = match z with | .inf _ => true | _ => false := by rfl

@[simp, grind =] theorem isInf_finite (x : ℝ) : (ExtFloat.finite x).isInf = false := by rfl

@[simp, grind =] theorem isInf_inf (s : Bool) : (ExtFloat.inf s).isInf = true := by rfl

@[simp, grind =] theorem isInf_nan : ExtFloat.nan.isInf = false := by rfl

/-- Boolean predicate checking whether an `ExtFloat` is `nan`. -/
def isNaN : ExtFloat → Bool | .nan => true | _ => false

/-- Definitional expansion of `ExtFloat.isNaN`. -/
theorem isNaN_def (z : ExtFloat) : z.isNaN = match z with | .nan => true | _ => false := by rfl

@[simp, grind =] theorem isNaN_finite (x : ℝ) : (ExtFloat.finite x).isNaN = false := by rfl

@[simp, grind =] theorem isNaN_inf (s : Bool) : (ExtFloat.inf s).isNaN = false := by rfl

@[simp, grind =] theorem isNaN_nan : ExtFloat.nan.isNaN = true := by rfl

/-- Extract the underlying real value of an `ExtFloat`, defaulting to `0` on `inf` and `nan`. -/
def toReal : ExtFloat → ℝ | .finite x => x | _ => 0

/-- Definitional expansion of `ExtFloat.toReal`. -/
theorem toReal_def (z : ExtFloat) : z.toReal = match z with | .finite x => x | _ => 0 := by rfl

@[simp, grind =] theorem toReal_finite (x : ℝ) : (ExtFloat.finite x).toReal = x := by rfl

@[simp, grind =] theorem toReal_inf (s : Bool) : (ExtFloat.inf s).toReal = 0 := by rfl

@[simp, grind =] theorem toReal_nan : ExtFloat.nan.toReal = 0 := by rfl

/-- Negation on `ExtFloat`: negates finite reals, flips infinity sign, preserves `nan`. -/
def extNeg : ExtFloat → ExtFloat
  | .finite x => .finite (-x) | .inf s => .inf (!s) | .nan => .nan

/-- Definitional expansion of `ExtFloat.extNeg`. -/
theorem extNeg_def (z : ExtFloat) : z.extNeg =
    match z with | .finite x => .finite (-x) | .inf s => .inf (!s) | .nan => .nan := by rfl

@[simp, grind =] theorem extNeg_finite (x : ℝ) :
    (ExtFloat.finite x).extNeg = .finite (-x) := by rfl

@[simp, grind =] theorem extNeg_inf (s : Bool) : (ExtFloat.inf s).extNeg = .inf (!s) := by rfl

@[simp, grind =] theorem extNeg_nan : ExtFloat.nan.extNeg = .nan := by rfl

@[simp, grind =] theorem extNeg_extNeg (z : ExtFloat) : z.extNeg.extNeg = z := by cases z <;> simp

@[simp, grind =] theorem isFinite_extNeg (z : ExtFloat) : z.extNeg.isFinite = z.isFinite := by
  cases z <;> simp

@[simp, grind =] theorem isInf_extNeg (z : ExtFloat) : z.extNeg.isInf = z.isInf := by
  cases z <;> simp

@[simp, grind =] theorem isNaN_extNeg (z : ExtFloat) : z.extNeg.isNaN = z.isNaN := by
  cases z <;> simp

@[simp, grind =] theorem toReal_extNeg (z : ExtFloat) : z.extNeg.toReal = -z.toReal := by
  cases z <;> simp

/-- Absolute value on `ExtFloat`: takes `|x|` on finite reals, `+∞` on infinities,
and preserves `nan`. -/
def extAbs : ExtFloat → ExtFloat
  | .finite x => .finite |x| | .inf _ => .inf false | .nan => .nan

/-- Definitional expansion of `ExtFloat.extAbs`. -/
theorem extAbs_def (z : ExtFloat) : z.extAbs =
    match z with | .finite x => .finite |x| | .inf _ => .inf false | .nan => .nan := by rfl

@[simp, grind =] theorem extAbs_finite (x : ℝ) :
    (ExtFloat.finite x).extAbs = .finite |x| := by rfl

@[simp, grind =] theorem extAbs_inf (s : Bool) : (ExtFloat.inf s).extAbs = .inf false := by rfl

@[simp, grind =] theorem extAbs_nan : ExtFloat.nan.extAbs = .nan := by rfl

@[simp, grind =] theorem extAbs_extNeg (z : ExtFloat) : z.extNeg.extAbs = z.extAbs := by
  cases z <;> simp

@[simp, grind =] theorem extAbs_extAbs (z : ExtFloat) : z.extAbs.extAbs = z.extAbs := by
  cases z <;> simp

@[simp, grind =] theorem isFinite_extAbs (z : ExtFloat) : z.extAbs.isFinite = z.isFinite := by
  cases z <;> simp

@[simp, grind =] theorem isInf_extAbs (z : ExtFloat) : z.extAbs.isInf = z.isInf := by
  cases z <;> simp

@[simp, grind =] theorem isNaN_extAbs (z : ExtFloat) : z.extAbs.isNaN = z.isNaN := by
  cases z <;> simp

@[simp, grind =] theorem toReal_extAbs (z : ExtFloat) : z.extAbs.toReal = |z.toReal| := by
  cases z <;> simp

end ExtFloat

/-- IEEE-754 round-to-nearest ties-to-even projection into extended floating-point values of format
`fmt`: overflows to `±∞` at `|x| ≥ overflowThreshold fmt`, rounds subnormals at spacing
`smallestSubnormal fmt` for `|x| < smallestNormal fmt`, and uses `rnBinade fmt.precision` in the
normal range. -/
noncomputable def rnFormat (fmt : BinaryFormat) (x : ℝ) : ExtFloat :=
  if overflowThreshold fmt ≤ |x| then .inf (decide (x < 0))
  else if |x| < smallestNormal fmt then
    .finite ((roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt)
  else .finite (rnBinade fmt.precision x)

/-- Definitional expansion of `FloatingPoint.rnFormat`. -/
theorem rnFormat_def (fmt : BinaryFormat) (x : ℝ) :
    rnFormat fmt x =
      if overflowThreshold fmt ≤ |x| then .inf (decide (x < 0))
      else if |x| < smallestNormal fmt then
        .finite ((roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt)
      else .finite (rnBinade fmt.precision x) := by rfl

/-- Extended IEEE-754 addition in format `fmt`. -/
noncomputable def extAdd (fmt : BinaryFormat) : ExtFloat → ExtFloat → ExtFloat
  | .nan, _ | _, .nan => .nan
  | .inf s₁, .inf s₂ => if s₁ == s₂ then .inf s₁ else .nan
  | .inf s, .finite _ | .finite _, .inf s => .inf s
  | .finite x, .finite y => rnFormat fmt (x + y)

/-- Definitional expansion of `FloatingPoint.extAdd`. -/
theorem extAdd_def (fmt : BinaryFormat) (a b : ExtFloat) :
    extAdd fmt a b = match a, b with
      | .nan, _ | _, .nan => .nan
      | .inf s₁, .inf s₂ => if s₁ == s₂ then .inf s₁ else .nan
      | .inf s, .finite _ | .finite _, .inf s => .inf s
      | .finite x, .finite y => rnFormat fmt (x + y) := by cases a <;> cases b <;> rfl

@[simp, grind =] theorem extAdd_nan_left (fmt : BinaryFormat) (b : ExtFloat) :
    extAdd fmt .nan b = .nan := by cases b <;> rfl

@[simp, grind =] theorem extAdd_nan_right (fmt : BinaryFormat) (a : ExtFloat) :
    extAdd fmt a .nan = .nan := by cases a <;> rfl

@[simp, grind =] theorem extAdd_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extAdd fmt (.inf s₁) (.inf s₂) = if s₁ == s₂ then .inf s₁ else .nan := by rfl

@[simp, grind =] theorem extAdd_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extAdd fmt (.inf s) (.finite y) = .inf s := by rfl

@[simp, grind =] theorem extAdd_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extAdd fmt (.finite x) (.inf s) = .inf s := by rfl

@[simp, grind =] theorem extAdd_finite_finite (fmt : BinaryFormat) (x y : ℝ) :
    extAdd fmt (.finite x) (.finite y) = rnFormat fmt (x + y) := by rfl

/-- Commutativity of `FloatingPoint.extAdd`. -/
theorem extAdd_comm (fmt : BinaryFormat) (a b : ExtFloat) : extAdd fmt a b = extAdd fmt b a := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _ <;>
    simp only [extAdd_nan_left, extAdd_nan_right, extAdd_inf_finite, extAdd_finite_inf,
      extAdd_inf_inf, extAdd_finite_finite]
  · rw [add_comm]
  · cases s₁ <;> cases s₂ <;> simp

/-- Extended IEEE-754 subtraction in format `fmt`. -/
noncomputable def extSub (fmt : BinaryFormat) : ExtFloat → ExtFloat → ExtFloat
  | .nan, _ | _, .nan => .nan
  | .inf s₁, .inf s₂ => if s₁ == !s₂ then .inf s₁ else .nan
  | .inf s, .finite _ => .inf s
  | .finite _, .inf s => .inf (!s)
  | .finite x, .finite y => rnFormat fmt (x - y)

/-- Definitional expansion of `FloatingPoint.extSub`. -/
theorem extSub_def (fmt : BinaryFormat) (a b : ExtFloat) :
    extSub fmt a b = match a, b with
      | .nan, _ | _, .nan => .nan
      | .inf s₁, .inf s₂ => if s₁ == !s₂ then .inf s₁ else .nan
      | .inf s, .finite _ => .inf s | .finite _, .inf s => .inf (!s)
      | .finite x, .finite y => rnFormat fmt (x - y) := by cases a <;> cases b <;> rfl

@[simp, grind =] theorem extSub_nan_left (fmt : BinaryFormat) (b : ExtFloat) :
    extSub fmt .nan b = .nan := by cases b <;> rfl

@[simp, grind =] theorem extSub_nan_right (fmt : BinaryFormat) (a : ExtFloat) :
    extSub fmt a .nan = .nan := by cases a <;> rfl

@[simp, grind =] theorem extSub_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extSub fmt (.inf s₁) (.inf s₂) = if s₁ == !s₂ then .inf s₁ else .nan := by rfl

@[simp, grind =] theorem extSub_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extSub fmt (.inf s) (.finite y) = .inf s := by rfl

@[simp, grind =] theorem extSub_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extSub fmt (.finite x) (.inf s) = .inf (!s) := by rfl

@[simp, grind =] theorem extSub_finite_finite (fmt : BinaryFormat) (x y : ℝ) :
    extSub fmt (.finite x) (.finite y) = rnFormat fmt (x - y) := by rfl

/-- Relation `extSub fmt a b = extAdd fmt a b.extNeg`. -/
theorem extSub_eq_extAdd_extNeg (fmt : BinaryFormat) (a b : ExtFloat) :
    extSub fmt a b = extAdd fmt a b.extNeg := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _ <;> simp [sub_eq_add_neg]

/-- Extended IEEE-754 multiplication in format `fmt`. -/
noncomputable def extMul (fmt : BinaryFormat) : ExtFloat → ExtFloat → ExtFloat
  | .nan, _ | _, .nan => .nan
  | .inf s₁, .inf s₂ => .inf (xor s₁ s₂)
  | .inf s, .finite y => if y = 0 then .nan else .inf (xor s (decide (y < 0)))
  | .finite x, .inf s => if x = 0 then .nan else .inf (xor (decide (x < 0)) s)
  | .finite x, .finite y => rnFormat fmt (x * y)

/-- Definitional expansion of `FloatingPoint.extMul`. -/
theorem extMul_def (fmt : BinaryFormat) (a b : ExtFloat) :
    extMul fmt a b = match a, b with
      | .nan, _ | _, .nan => .nan
      | .inf s₁, .inf s₂ => .inf (xor s₁ s₂)
      | .inf s, .finite y => if y = 0 then .nan else .inf (xor s (decide (y < 0)))
      | .finite x, .inf s => if x = 0 then .nan else .inf (xor (decide (x < 0)) s)
      | .finite x, .finite y => rnFormat fmt (x * y) := by cases a <;> cases b <;> rfl

@[simp, grind =] theorem extMul_nan_left (fmt : BinaryFormat) (b : ExtFloat) :
    extMul fmt .nan b = .nan := by cases b <;> rfl

@[simp, grind =] theorem extMul_nan_right (fmt : BinaryFormat) (a : ExtFloat) :
    extMul fmt a .nan = .nan := by cases a <;> rfl

@[simp, grind =] theorem extMul_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extMul fmt (.inf s₁) (.inf s₂) = .inf (xor s₁ s₂) := by rfl

@[simp, grind =] theorem extMul_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extMul fmt (.inf s) (.finite y) =
      if y = 0 then .nan else .inf (xor s (decide (y < 0))) := by rfl

@[simp, grind =] theorem extMul_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extMul fmt (.finite x) (.inf s) =
      if x = 0 then .nan else .inf (xor (decide (x < 0)) s) := by rfl

@[simp, grind =] theorem extMul_finite_finite (fmt : BinaryFormat) (x y : ℝ) :
    extMul fmt (.finite x) (.finite y) = rnFormat fmt (x * y) := by rfl

/-- `0 * (±∞) = nan` in extended arithmetic. -/
theorem extMul_finite_zero_inf (fmt : BinaryFormat) (s : Bool) :
    extMul fmt (.finite 0) (.inf s) = .nan := by simp

/-- `(±∞) * 0 = nan` in extended arithmetic. -/
theorem extMul_inf_finite_zero (fmt : BinaryFormat) (s : Bool) :
    extMul fmt (.inf s) (.finite 0) = .nan := by simp

/-- Commutativity of `FloatingPoint.extMul`. -/
theorem extMul_comm (fmt : BinaryFormat) (a b : ExtFloat) :
    extMul fmt a b = extMul fmt b a := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _ <;> simp [Bool.xor_comm, mul_comm]

/-- Extended IEEE-754 division in format `fmt`. -/
noncomputable def extDiv (fmt : BinaryFormat) : ExtFloat → ExtFloat → ExtFloat
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | .inf s, .finite y => .inf (xor s (decide (y < 0)))
  | .finite _, .inf _ => .finite 0
  | .finite x, .finite y =>
    if y = 0 then (if x = 0 then .nan else .inf (decide (x < 0))) else rnFormat fmt (x / y)

/-- Definitional expansion of `FloatingPoint.extDiv`. -/
theorem extDiv_def (fmt : BinaryFormat) (a b : ExtFloat) :
    extDiv fmt a b = match a, b with
      | .nan, _ | _, .nan | .inf _, .inf _ => .nan
      | .inf s, .finite y => .inf (xor s (decide (y < 0)))
      | .finite _, .inf _ => .finite 0
      | .finite x, .finite y =>
        if y = 0 then (if x = 0 then .nan else .inf (decide (x < 0)))
        else rnFormat fmt (x / y) := by
  cases a <;> cases b <;> rfl

@[simp, grind =] theorem extDiv_nan_left (fmt : BinaryFormat) (b : ExtFloat) :
    extDiv fmt .nan b = .nan := by cases b <;> rfl

@[simp, grind =] theorem extDiv_nan_right (fmt : BinaryFormat) (a : ExtFloat) :
    extDiv fmt a .nan = .nan := by cases a <;> rfl

@[simp, grind =] theorem extDiv_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extDiv fmt (.inf s₁) (.inf s₂) = .nan := by rfl

@[simp, grind =] theorem extDiv_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extDiv fmt (.inf s) (.finite y) = .inf (xor s (decide (y < 0))) := by rfl

@[simp, grind =] theorem extDiv_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extDiv fmt (.finite x) (.inf s) = .finite 0 := by rfl

@[simp, grind =] theorem extDiv_finite_finite (fmt : BinaryFormat) (x y : ℝ) :
    extDiv fmt (.finite x) (.finite y) =
      if y = 0 then (if x = 0 then .nan else .inf (decide (x < 0)))
      else rnFormat fmt (x / y) := by rfl

/-- Division by zero on finite reals: `0 / 0 = nan` and `x / 0 = ±∞` for `x ≠ 0`. -/
theorem extDiv_finite_zero (fmt : BinaryFormat) (x : ℝ) :
    extDiv fmt (.finite x) (.finite 0) = if x = 0 then .nan else .inf (decide (x < 0)) := by simp

/-- `0 / 0 = nan` in extended arithmetic. -/
theorem extDiv_zero_zero (fmt : BinaryFormat) :
    extDiv fmt (.finite 0) (.finite 0) = .nan := by simp

/-- Nonzero finite division reduces to `rnFormat fmt (x / y)`. -/
theorem extDiv_finite_finite_of_ne_zero (fmt : BinaryFormat) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    extDiv fmt (.finite x) (.finite y) = rnFormat fmt (x / y) := by simp [hy]

end ExtendedArithmetic

/-! ### Core rounding theorems and binary32 regime witnesses -/

section RoundingTheorems

private lemma roundEven_abs (t : ℝ) : |(roundEven t : ℝ)| = (roundEven |t| : ℝ) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact abs_of_nonneg (by simpa [roundEven_zero] using roundEven_mono ht)
  · have hle : roundEven t ≤ 0 := by simpa [roundEven_zero] using roundEven_mono ht
    have hle' : (roundEven t : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonpos hle', ← Int.cast_neg, ← roundEven_neg, abs_of_nonpos ht]

private lemma abs_rnBinade_eq {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    |rnBinade p x| = rnBinade p |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact abs_of_nonneg (by simpa [rnBinade_zero] using rnBinade_mono hp hx)
  · have hle : rnBinade p x ≤ 0 := by simpa [rnBinade_zero] using rnBinade_mono hp hx
    rw [abs_of_nonpos hle, ← rnBinade_neg, abs_of_nonpos hx]

private lemma roundEven_le_of_lt_add_half {t : ℝ} {n : ℤ} (h : t < (n : ℝ) + 1 / 2) :
    roundEven t ≤ n := by
  have hlt : ((-n - 1 : ℤ) : ℝ) + 1 / 2 < -t := by push_cast; linarith
  have hneg := add_one_le_roundEven_of_add_half_lt hlt
  rw [roundEven_neg] at hneg; omega

/-- Rounding `0` under `rnFormat fmt` produces `.finite 0`. -/
@[simp, grind =] theorem rnFormat_zero (fmt : BinaryFormat) : rnFormat fmt 0 = .finite 0 := by
  have hnot : ¬ (overflowThreshold fmt ≤ |(0 : ℝ)|) := by
    rw [abs_zero, not_le]; exact overflowThreshold_pos fmt
  rw [rnFormat_def, ite_eq_right hnot, ite_eq_left (by simpa using smallestNormal_pos fmt)]; simp

/-- Symmetry of `rnFormat` under negation: `rnFormat fmt (-x) = (rnFormat fmt x).extNeg`. -/
@[simp, grind =] theorem rnFormat_neg (fmt : BinaryFormat) (x : ℝ) :
    rnFormat fmt (-x) = (rnFormat fmt x).extNeg := by
  classical
  rw [rnFormat_def, rnFormat_def, abs_neg]
  split_ifs with hov hsub
  · have hx_ne : x ≠ 0 := by
      rintro rfl; rw [abs_zero] at hov; linarith [overflowThreshold_pos fmt]
    rcases lt_or_gt_of_ne hx_ne with h | h
    · simp [h, not_lt.mpr (by linarith : (0 : ℝ) ≤ -x)]
    · simp [not_lt.mpr h.le, (by linarith : -x < 0)]
  · simp [neg_div, roundEven_neg]
  · simp [rnBinade_neg]

/-- Absolute value commutes with `rnFormat`: `rnFormat fmt |x| = (rnFormat fmt x).extAbs`. -/
@[simp, grind =] theorem rnFormat_abs (fmt : BinaryFormat) (x : ℝ) :
    rnFormat fmt |x| = (rnFormat fmt x).extAbs := by
  classical
  rw [rnFormat_def, rnFormat_def, abs_abs]
  split_ifs with hov hsub
  · simp [decide_eq_false (not_lt.mpr (abs_nonneg x))]
  · simp [abs_mul, abs_of_pos (smallestSubnormal_pos fmt), roundEven_abs, abs_div]
  · simp [abs_rnBinade_eq fmt.one_le_precision]

private lemma half_smallestSubnormal_lt_overflowThreshold (fmt : BinaryFormat) :
    smallestSubnormal fmt / 2 < overflowThreshold fmt := by
  by_cases hexp : 2 ≤ fmt.expBits
  · have hlt : smallestSubnormal fmt / 2 < smallestNormal fmt := by
      linarith [smallestSubnormal_le_smallestNormal fmt, smallestSubnormal_pos fmt]
    exact lt_trans hlt (smallestNormal_lt_overflowThreshold hexp)
  · have hpow1 : fmt.expBits - 1 = 0 := by omega
    have hmax : fmt.maxNormalExponent = 0 := by
      rw [BinaryFormat.maxNormalExponent_def, hpow1]; norm_num
    have hmin : fmt.minNormalExponent = 1 := by
      rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent, hmax]; norm_num
    have hsub_le : smallestSubnormal fmt / 2 ≤ 1 := by
      rw [smallestSubnormal_def, hmin, div_eq_mul_inv, ← zpow_neg_one,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hov_ge : (3 / 2 : ℝ) ≤ overflowThreshold fmt := by
      rw [overflowThreshold_def, hmax, zpow_zero, mul_one]
      have hp : (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ 1 / 2 := by
        calc (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
                have := fmt.one_le_precision; omega)
          _ = 1 / 2 := by norm_num
      linarith
    linarith

/-- Subnormal flush-to-zero on closed half-ULP ball: if `|x| ≤ smallestSubnormal fmt / 2`, then
`rnFormat fmt x = .finite 0`. -/
theorem rnFormat_eq_zero_of_abs_le_half_smallestSubnormal (fmt : BinaryFormat) {x : ℝ}
    (hx : |x| ≤ smallestSubnormal fmt / 2) : rnFormat fmt x = .finite 0 := by
  have hu_pos : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
  have hsub : |x| < smallestNormal fmt := by
    linarith [smallestSubnormal_le_smallestNormal fmt, hu_pos]
  have hnotov : ¬ (overflowThreshold fmt ≤ |x|) :=
    not_le.mpr (lt_of_le_of_lt hx (half_smallestSubnormal_lt_overflowThreshold fmt))
  have hdist : |x / smallestSubnormal fmt - (0 : ℤ)| ≤ 1 / 2 := by
    rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hu_pos, div_le_iff₀ hu_pos]; linarith
  rw [rnFormat_def, ite_eq_right hnotov, ite_eq_left hsub,
    roundEven_eq_of_even_of_abs_sub_le_half ⟨0, rfl⟩ hdist]
  simp

/-- Subnormal flush-to-zero: if `|x| < smallestSubnormal fmt / 2`, then
`rnFormat fmt x = .finite 0`. -/
theorem rnFormat_eq_zero_of_abs_lt_half_smallestSubnormal (fmt : BinaryFormat) {x : ℝ}
    (hx : |x| < smallestSubnormal fmt / 2) : rnFormat fmt x = .finite 0 :=
  rnFormat_eq_zero_of_abs_le_half_smallestSubnormal fmt hx.le

/-- Overflow regime: if `overflowThreshold fmt ≤ |x|`, then
`rnFormat fmt x = .inf (decide (x < 0))`. -/
theorem rnFormat_eq_inf_of_overflowThreshold_le (fmt : BinaryFormat) {x : ℝ}
    (hx : overflowThreshold fmt ≤ |x|) : rnFormat fmt x = .inf (decide (x < 0)) := by
  rw [rnFormat_def, ite_eq_left hx]

/-- Subnormal regime evaluation of `rnFormat fmt x` for `|x| < smallestNormal fmt` when
`2 ≤ fmt.expBits`. -/
theorem rnFormat_eq_finite_subnormal (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {x : ℝ}
    (hx : |x| < smallestNormal fmt) :
    rnFormat fmt x =
      .finite ((roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt) := by
  rw [rnFormat_def,
    ite_eq_right (not_le.mpr (lt_trans hx (smallestNormal_lt_overflowThreshold hExp))),
    ite_eq_left hx]

/-- Normal regime evaluation of `rnFormat fmt x`: for `smallestNormal fmt ≤ |x| < overflowThreshold
fmt`, `rnFormat fmt x = .finite (rnBinade fmt.precision x)`. -/
theorem rnFormat_eq_finite_rnBinade (fmt : BinaryFormat) {x : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hhi : |x| < overflowThreshold fmt) :
    rnFormat fmt x = .finite (rnBinade fmt.precision x) := by
  rw [rnFormat_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_lt.mpr hlo)]

/-- Subnormal rounding error bound: for `2 ≤ fmt.expBits` and `|x| < smallestNormal fmt`,
`rnFormat fmt x = .finite x_hat` with `|x_hat - x| ≤ smallestSubnormal fmt / 2`. -/
theorem abs_subnormal_rnFormat_sub_le (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {x : ℝ}
    (hx : |x| < smallestNormal fmt) :
    ∃ x_hat : ℝ, rnFormat fmt x = .finite x_hat ∧ |x_hat - x| ≤ smallestSubnormal fmt / 2 := by
  have hu_pos : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
  refine ⟨(roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt,
    rnFormat_eq_finite_subnormal fmt hExp hx, ?_⟩
  rw [show (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt - x =
      ((roundEven (x / smallestSubnormal fmt) : ℝ) - x / smallestSubnormal fmt) *
        smallestSubnormal fmt by field_simp [hu_pos.ne'],
    abs_mul, abs_of_pos hu_pos, show smallestSubnormal fmt / 2 = 1 / 2 * smallestSubnormal fmt by
      ring]
  exact mul_le_mul_of_nonneg_right (abs_roundEven_sub_le_half _) hu_pos.le

/-- Magnitude bound below overflow: for `|x| < overflowThreshold fmt`,
`|rnBinade fmt.precision x| ≤ largestFinite fmt`. -/
theorem rnFormat_normal_abs_le_largestFinite (fmt : BinaryFormat) {x : ℝ}
    (hhi : |x| < overflowThreshold fmt) :
    |rnBinade fmt.precision x| ≤ largestFinite fmt := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  rw [abs_rnBinade_eq hp1]
  by_cases hle : |x| ≤ largestFinite fmt
  · calc rnBinade fmt.precision |x|
        ≤ rnBinade fmt.precision (largestFinite fmt) := rnBinade_mono hp1 hle
      _ = largestFinite fmt :=
          rnBinade_eq_self_of_isBinaryFloat hp1 (isBinaryFloat_largestFinite fmt)
  · have h2emax_le : (2 : ℝ) ^ fmt.maxNormalExponent ≤ |x| :=
      le_trans (zpow_maxNormal_le_largestFinite fmt) (not_le.mp hle).le
    have hx_abs_ne : |x| ≠ 0 := (lt_of_lt_of_le (by positivity) h2emax_le).ne'
    have hexp : binadeExponent |x| = fmt.maxNormalExponent := by
      rw [binadeExponent_eq_iff hx_abs_ne, abs_abs]
      exact ⟨h2emax_le, lt_trans hhi (overflowThreshold_lt_zpow fmt)⟩
    set u : ℝ := (2 : ℝ) ^ (fmt.maxNormalExponent + 1 - (fmt.precision : ℤ))
    have hu_pos : 0 < u := by positivity
    have hulp : binadeUlp fmt.precision |x| = u := by
      rw [binadeUlp_of_ne_zero fmt.precision hx_abs_ne, hexp]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_mul : (2 : ℝ) ^ fmt.precision * u = (2 : ℝ) ^ (fmt.maxNormalExponent + 1) := by
      dsimp [u]; rw [← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; ring
    have h1sub : (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) * (2 : ℝ) ^ fmt.maxNormalExponent = u := by
      dsimp [u]; rw [← zpow_add₀ h2ne, BinaryFormat.precision_def]
      congr 1; push_cast; ring
    have hmax_eq : (((2 ^ fmt.precision : ℤ) - 1 : ℤ) : ℝ) * u = largestFinite fmt := by
      push_cast; rw [sub_mul, one_mul, hpow_mul, largestFinite_def, sub_mul,
        zpow_add₀ h2ne, zpow_one, h1sub]; ring
    have hov_eq :
        ((((2 ^ fmt.precision : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) * u = overflowThreshold fmt := by
      have hneg_p :
          (2 : ℝ) ^ (-(fmt.precision : ℤ)) * (2 : ℝ) ^ fmt.maxNormalExponent = u / 2 := by
        dsimp [u]
        rw [show fmt.maxNormalExponent + 1 - (fmt.precision : ℤ) =
            (-(fmt.precision : ℤ) + fmt.maxNormalExponent) + 1 by ring,
          zpow_add₀ h2ne, zpow_one, ← zpow_add₀ h2ne]; ring
      push_cast; rw [add_mul, sub_mul, one_mul, hpow_mul, overflowThreshold_def,
        sub_mul, zpow_add₀ h2ne, zpow_one, hneg_p]; ring
    rw [rnBinade_of_ne_zero fmt.precision hx_abs_ne, hulp, ← hmax_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast roundEven_le_of_lt_add_half ((div_lt_iff₀ hu_pos).mpr (hov_eq ▸ hhi)))
      hu_pos.le

/-- Every finite output of `rnFormat fmt` belongs to `IsFiniteBinaryFloat fmt` whenever
`2 ≤ fmt.expBits`. -/
theorem isFiniteBinaryFloat_of_rnFormat_eq_finite {fmt : BinaryFormat} (hExp : 2 ≤ fmt.expBits)
    {x y : ℝ} (h : rnFormat fmt x = .finite y) : IsFiniteBinaryFloat fmt y := by
  by_cases hov : overflowThreshold fmt ≤ |x|
  · rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hov] at h; cases h
  · have hlt_ov : |x| < overflowThreshold fmt := not_le.mp hov
    by_cases hsub : |x| < smallestNormal fmt
    · rw [rnFormat_eq_finite_subnormal fmt hExp hsub] at h; injection h with hy; subst hy
      set u : ℝ := smallestSubnormal fmt; have hu_pos : 0 < u := smallestSubnormal_pos fmt
      have hsf : smallestNormal fmt = ((2 ^ fmt.fracBits : ℤ) : ℝ) * u := by
        push_cast; exact (pow_fracBits_mul_smallestSubnormal fmt).symm
      set m : ℤ := roundEven (x / u)
      have hm_le : m ≤ (2 ^ fmt.fracBits : ℤ) := by
        have hlt : x / u < ((2 ^ fmt.fracBits : ℤ) : ℝ) := by
          rw [div_lt_iff₀ hu_pos, ← hsf]; exact (abs_lt.mp hsub).2
        simpa only [roundEven_intCast] using roundEven_mono hlt.le
      have hm_ge : -(2 ^ fmt.fracBits : ℤ) ≤ m := by
        have hgt : -((2 ^ fmt.fracBits : ℤ) : ℝ) < x / u := by
          rw [lt_div_iff₀ hu_pos, neg_mul, ← hsf]; exact (abs_lt.mp hsub).1
        have hmono := roundEven_mono hgt.le
        rwa [← Int.cast_neg, roundEven_intCast] at hmono
      have hm_nat_le : m.natAbs ≤ 2 ^ fmt.fracBits := by
        exact_mod_cast (show (m.natAbs : ℤ) ≤ (2 ^ fmt.fracBits : ℤ) by
          rcases Int.natAbs_eq m with h_eq | h_eq <;> omega)
      rcases eq_or_ne m.natAbs 0 with hm0 | hm_nz
      · have hm_zero : m = 0 := Int.natAbs_eq_zero.mp hm0
        rw [hm_zero, Int.cast_zero, zero_mul]
        exact isFiniteBinaryFloat_zero fmt
      · rcases hm_nat_le.eq_or_lt with heq | hlt
        · have hm_cases : m = (2 ^ fmt.fracBits : ℤ) ∨ m = -(2 ^ fmt.fracBits : ℤ) := by
            have : (m.natAbs : ℤ) = (2 ^ fmt.fracBits : ℤ) := by exact_mod_cast heq
            omega
          rcases hm_cases with hm_pos | hm_neg
          · rw [show (m : ℝ) * u = smallestNormal fmt by rw [hm_pos, ← hsf]]
            exact isFiniteBinaryFloat_smallestNormal hExp
          · rw [show (m : ℝ) * u = -smallestNormal fmt by
              rw [hm_neg, Int.cast_neg, neg_mul, ← hsf]]
            exact (isFiniteBinaryFloat_smallestNormal hExp).neg
        · exact Or.inr (Or.inr ⟨m, Nat.pos_of_ne_zero hm_nz, hlt, by rfl⟩)
    · have hnorm : smallestNormal fmt ≤ |x| := not_lt.mp hsub
      rw [rnFormat_eq_finite_rnBinade fmt hnorm hlt_ov] at h; injection h with hy; subst hy
      have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
      have hsf_le : smallestNormal fmt ≤ |rnBinade fmt.precision x| := by
        rw [abs_rnBinade_eq hp1]
        have hfix : rnBinade fmt.precision (smallestNormal fmt) = smallestNormal fmt := by
          rw [smallestNormal_def]; exact rnBinade_zpow_two hp1 fmt.minNormalExponent
        exact hfix ▸ rnBinade_mono hp1 hnorm
      exact isFiniteBinaryFloat_rnBinade_of_bounds hsf_le
        (rnFormat_normal_abs_le_largestFinite fmt hlt_ov)

/-- Fixed-point characterization of `rnFormat fmt` whenever `2 ≤ fmt.expBits`:
`rnFormat fmt x = .finite x ↔ IsFiniteBinaryFloat fmt x`. -/
theorem rnFormat_eq_finite_self_iff (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) (x : ℝ) :
    rnFormat fmt x = .finite x ↔ IsFiniteBinaryFloat fmt x := by
  refine ⟨isFiniteBinaryFloat_of_rnFormat_eq_finite hExp, fun hx ↦ ?_⟩
  have hlt_ov : |x| < overflowThreshold fmt :=
    lt_of_le_of_lt (abs_le_largestFinite_of_isFiniteBinaryFloat hx)
      (largestFinite_lt_overflowThreshold fmt)
  have hbin := isBinaryFloat_of_isFiniteBinaryFloat hx
  rcases hx with rfl | ⟨e, m, helo, _, hmlo, _, rfl⟩ | ⟨m, _, hmhi, rfl⟩
  · exact rnFormat_zero fmt
  · have hnorm : smallestNormal fmt ≤ |(m : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))| := by
      have hm_ge : (2 : ℝ) ^ fmt.fracBits ≤ |(m : ℝ)| := by
        have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← hcast]; exact_mod_cast hmlo
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by positivity
      rw [smallestNormal_def, abs_mul, abs_of_pos hpow_pos]
      calc (2 : ℝ) ^ fmt.minNormalExponent ≤ (2 : ℝ) ^ e :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) helo
        _ = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        _ ≤ |(m : ℝ)| * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
            mul_le_mul_of_nonneg_right hm_ge hpow_pos.le
    rw [rnFormat_eq_finite_rnBinade fmt hnorm hlt_ov,
      rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision hbin]
  · have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ fmt.fracBits := by
      have hnat : (m.natAbs : ℝ) < (2 : ℝ) ^ fmt.fracBits := by exact_mod_cast hmhi
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsub : |(m : ℝ) * smallestSubnormal fmt| < smallestNormal fmt := by
      rw [abs_mul, abs_of_pos (smallestSubnormal_pos fmt),
        ← pow_fracBits_mul_smallestSubnormal fmt]
      exact mul_lt_mul_of_pos_right hm_lt (smallestSubnormal_pos fmt)
    have hx_sub :
        rnFormat fmt ((m : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))) =
          .finite ((m : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))) := by
      rw [← smallestSubnormal_def, rnFormat_eq_finite_subnormal fmt hExp hsub,
        mul_div_cancel_right₀ _ (smallestSubnormal_pos fmt).ne', roundEven_intCast]
    exact hx_sub

/-- Bridge to `FloatingPoint.IsFloatRound`: in the normal non-overflowing regime
`smallestNormal fmt ≤ |x| < overflowThreshold fmt`, `rnFormat fmt x` returns a finite rounding of
`x` at unit roundoff `formatUnitRoundoff fmt`. -/
theorem isFloatRound_rnFormat_normal (fmt : BinaryFormat) {x : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hhi : |x| < overflowThreshold fmt) :
    ∃ x_hat : ℝ, rnFormat fmt x = .finite x_hat ∧
      IsFloatRound (formatUnitRoundoff fmt) x x_hat :=
  ⟨rnBinade fmt.precision x, rnFormat_eq_finite_rnBinade fmt hlo hhi,
    isFloatRound_rnBinade fmt.precision x⟩

/-- Exact power-of-two scaling when `2 ≤ fmt.expBits`: for any finite binary float `x` with
`smallestNormal fmt ≤ |x * 2 ^ k| ≤ largestFinite fmt`,
`rnFormat fmt (x * 2 ^ k) = .finite (x * 2 ^ k)`. -/
theorem rnFormat_mul_zpow_two_exact (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {x : ℝ} (k : ℤ)
    (hx : IsFiniteBinaryFloat fmt x)
    (hlo : smallestNormal fmt ≤ |x * (2 : ℝ) ^ k|)
    (hhi : |x * (2 : ℝ) ^ k| ≤ largestFinite fmt) :
    rnFormat fmt (x * (2 : ℝ) ^ k) = .finite (x * (2 : ℝ) ^ k) :=
  (rnFormat_eq_finite_self_iff fmt hExp _).mpr
    (isFiniteBinaryFloat_mul_zpow_two_of_bounds k hx hlo hhi)

/-- Concrete `binary32Format` witnesses across all four extended regimes: nontrivial normal
absorption (`1 + 2 ^ (-24)` rounds to `1`), subnormal flush-to-zero (`2 ^ (-150)` rounds to `0`),
overflow (`2 ^ 128` rounds to `+∞`), and indeterminate `0 * (+∞) = nan`. -/
theorem exists_rnFormat_regimes_witnesses :
    ∃ x_norm : ℝ,
      smallestNormal binary32Format ≤ |x_norm| ∧
      |x_norm| < overflowThreshold binary32Format ∧
      x_norm ≠ 1 ∧ rnFormat binary32Format x_norm = .finite 1 ∧
      rnFormat binary32Format ((2 : ℝ) ^ (-150 : ℤ)) = .finite 0 ∧
      rnFormat binary32Format ((2 : ℝ) ^ (128 : ℤ)) = .inf false ∧
      extMul binary32Format (.finite 0) (.inf false) = .nan := by
  have hlo : smallestNormal binary32Format ≤ |1 + (2 : ℝ) ^ (-24 : ℤ)| := by
    rw [smallestNormal_binary32, abs_of_pos (by positivity)]
    have h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))]
  have hhi : |1 + (2 : ℝ) ^ (-24 : ℤ)| < overflowThreshold binary32Format := by
    rw [overflowThreshold_binary32, abs_of_pos (by positivity)]; norm_num
  refine ⟨1 + (2 : ℝ) ^ (-24 : ℤ), hlo, hhi, by norm_num, ?_, ?_, ?_, by simp⟩
  · rw [rnFormat_eq_finite_rnBinade binary32Format hlo hhi, binary32Format_precision]
    congr 1; exact rnBinade_one_add_eq_one_of_le (by omega) (by positivity)
      (by rw [unitRoundoff_def]; norm_num)
  · exact rnFormat_eq_zero_of_abs_le_half_smallestSubnormal binary32Format
      (by rw [smallestSubnormal_binary32, abs_of_pos (by positivity)]; norm_num)
  · rw [rnFormat_eq_inf_of_overflowThreshold_le binary32Format (by
      rw [overflowThreshold_binary32, abs_of_pos (by positivity)]; norm_num),
      decide_eq_false (not_lt.mpr (by positivity))]

end RoundingTheorems

end FloatingPoint
