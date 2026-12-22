module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorFree
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactSub

import Mathlib.Tactic.Positivity

/-!
# Fused Multiply-Add Scaling, Division/Square-Root Properties, and Exact Residuals

This module extends `PaperLib.NumericalAnalysis.FloatingPoint.Binade`,
`PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding`,
`PaperLib.NumericalAnalysis.FloatingPoint.ErrorFree`,
`PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform`, and
`PaperLib.NumericalAnalysis.FloatingPoint.ExactSub` with scaling equivariance for
`FloatingPoint.fma`, relative-error, positivity, and scaling properties for `FloatingPoint.rnDiv`
and `FloatingPoint.rnSqrt`, dyadic significand/half-grid utilities and damped/strict relative
rounding bounds, and Markstein's exact FMA division and square-root residual theorems at
precision `1 ≤ p`. Midpoint exclusion and faithful rounding reside in
`PaperLib.NumericalAnalysis.FloatingPoint.Faithful`.

## Main declarations

- `FloatingPoint.fma_mul_zpow_two`.
- `FloatingPoint.isFloatRound_rnDiv`, `FloatingPoint.rnDiv_pos`,
  `FloatingPoint.rnDiv_mul_zpow_two`.
- `FloatingPoint.isFloatRound_rnSqrt`, `FloatingPoint.rnSqrt_pos`,
  `FloatingPoint.rnSqrt_mul_four_zpow`.
- `FloatingPoint.isBinaryFloat_half`, `FloatingPoint.isBinaryFloat_neg_half_mul`,
  `FloatingPoint.isBinaryFloat_three_halves`, `FloatingPoint.isBinaryFloat_pos_repr`,
  `FloatingPoint.int_ediv_two_rem`,
  `FloatingPoint.abs_rnBinade_sub_le_damped_unitRoundoff_mul`,
  `FloatingPoint.abs_rnBinade_sub_lt_unitRoundoff_mul`.
- `FloatingPoint.isBinaryFloat_sub_mul_rnDiv`, `FloatingPoint.fma_neg_mul_rnDiv_eq`,
  `FloatingPoint.isBinaryFloat_half_one_sub_mul_rnDiv`,
  `FloatingPoint.fma_neg_half_mul_rnDiv_half_eq`.
- `FloatingPoint.isBinaryFloat_sq_rnSqrt_sub`, `FloatingPoint.fma_rnSqrt_sq_sub_eq`,
  `FloatingPoint.exists_not_isBinaryFloat_sq_rnSqrt_sub`.

## Formalization notes

None.

## References

* Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root*,
  arXiv:2112.14321 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Scaling, positivity, and rounding properties for FMA, division, and square root -/

section RoundNearestOps

/-- Scaling equivariance for `FloatingPoint.fma` under powers of two on `a` and `c`. -/
theorem fma_mul_zpow_two (p : ℕ) (a b c : ℝ) (k : ℤ) :
    fma p (a * (2 : ℝ) ^ k) b (c * (2 : ℝ) ^ k) = fma p a b c * (2 : ℝ) ^ k := by
  rw [fma_def, fma_def, show (a * (2 : ℝ) ^ k) * b + c * (2 : ℝ) ^ k =
    (a * b + c) * (2 : ℝ) ^ k by ring, rnBinade_mul_zpow_two]

/-- `rnDiv p a b` satisfies `IsFloatRound (unitRoundoff p) (a / b)`. -/
theorem isFloatRound_rnDiv (p : ℕ) (a b : ℝ) :
    IsFloatRound (unitRoundoff p) (a / b) (rnDiv p a b) := by
  rw [rnDiv_def]
  exact isFloatRound_rnBinade p (a / b)

/-- Strict positivity of `rnDiv p a b` for `1 ≤ p`, `0 < a`, and `0 < b`. -/
theorem rnDiv_pos {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < rnDiv p a b := by
  rw [rnDiv_def]
  exact lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp (div_pos ha hb)).1

/-- Scaling equivariance for `rnDiv` under powers of two in the numerator. -/
theorem rnDiv_mul_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    rnDiv p (a * (2 : ℝ) ^ k) b = rnDiv p a b * (2 : ℝ) ^ k := by
  rw [rnDiv_def, rnDiv_def, mul_div_right_comm, rnBinade_mul_zpow_two]

/-- `rnSqrt p a` satisfies `IsFloatRound (unitRoundoff p) (Real.sqrt a)`. -/
theorem isFloatRound_rnSqrt (p : ℕ) (a : ℝ) :
    IsFloatRound (unitRoundoff p) (Real.sqrt a) (rnSqrt p a) := by
  rw [rnSqrt_def]
  exact isFloatRound_rnBinade p (Real.sqrt a)

/-- Strict positivity of `rnSqrt p a` for `1 ≤ p` and `0 < a`. -/
theorem rnSqrt_pos {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) :
    0 < rnSqrt p a := by
  rw [rnSqrt_def]
  exact lt_of_lt_of_le (by positivity)
    (rnBinade_mem_closed_binade hp (Real.sqrt_pos.mpr ha)).1

/-- Scaling equivariance for `rnSqrt` under even powers of two (`4 ^ k`) for `0 ≤ a`. -/
theorem rnSqrt_mul_four_zpow (p : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    rnSqrt p (a * (4 : ℝ) ^ k) = rnSqrt p a * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
  rw [rnSqrt_def, rnSqrt_def, h4, Real.sqrt_mul ha, Real.sqrt_sq hkpos.le,
    rnBinade_mul_zpow_two]

end RoundNearestOps

/-! ### Dyadic grid utilities and damped relative error -/

section DyadicGrid

/-- `1 / 2` belongs to `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_half {p : ℕ} (hp : 1 ≤ p) : IsBinaryFloat p (1 / 2 : ℝ) := by
  simpa [one_mul, zpow_neg_one] using (isBinaryFloat_one hp).mul_zpow_two hp (-1)

/-- `-0.5 * x` belongs to `IsBinaryFloat p` whenever `1 ≤ p` and `IsBinaryFloat p x`. -/
theorem isBinaryFloat_neg_half_mul {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (-0.5 * x) := by
  have h1 : IsBinaryFloat p ((-x) * (2 : ℝ) ^ (-1 : ℤ)) := hx.neg.mul_zpow_two hp (-1)
  rwa [show (-x) * (2 : ℝ) ^ (-1 : ℤ) = -0.5 * x by norm_num; ring] at h1

/-- `3 / 2` belongs to `IsBinaryFloat p` whenever `2 ≤ p`. -/
theorem isBinaryFloat_three_halves {p : ℕ} (hp : 2 ≤ p) : IsBinaryFloat p (3 / 2 : ℝ) := by
  have h1 : IsBinaryFloat p (((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) := by
    refine isBinaryFloat_int_mul_zpow (by omega) (M := 3) (-1) ?_
    have h4 : 4 ≤ 2 ^ p := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) hp)
    norm_num; omega
  rwa [show ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = (3 / 2 : ℝ) by norm_num] at h1

/-- Canonical positive binary-float significand representation `(m, binadeExponent x)` with
`2 ^ (p - 1) ≤ m < 2 ^ p` (derived from `IsBinaryFloat.exists_significand_of_ne_zero`). -/
lemma isBinaryFloat_pos_repr {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧ 0 < m ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  obtain ⟨m, hm_lo, hm_hi, hx_repr⟩ := hx.exists_significand_of_ne_zero hp hx0.ne'
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by positivity
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
      rw [← hx_repr]; exact hx0
    exact_mod_cast pos_of_mul_pos_left this hu_pos.le
  exact ⟨m, hm_lo, hm_hi, hm_pos, hx_repr⟩

/-- Remainder bounds for integer division by `2`: `0 ≤ e - 2 * (e / 2) ≤ 1`. -/
lemma int_ediv_two_rem (e : ℤ) : 0 ≤ e - 2 * (e / 2) ∧ e - 2 * (e / 2) ≤ 1 := by
  have hdiv : e % 2 + 2 * (e / 2) = e := Int.emod_add_mul_ediv e 2
  have hmod_lo : 0 ≤ e % 2 := Int.emod_nonneg e (by norm_num)
  have hmod_hi : e % 2 < 2 := Int.emod_lt_of_pos e (by norm_num)
  omega

private lemma abs_rnBinade_sub_le_damped_unitRoundoff_mul_unit {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < 2) :
    |rnBinade p x - x| ≤ (unitRoundoff p / (1 + unitRoundoff p)) * x := by
  have hxpos : 0 < x := by linarith
  have hexp : binadeExponent x = 0 := by
    rw [binadeExponent_eq_iff hxpos.ne', abs_of_pos hxpos]; exact ⟨hx1, by simpa using hx2⟩
  have hulp : binadeUlp p x = machineEps p := by
    rw [binadeUlp_of_ne_zero p hxpos.ne', hexp, zero_add, machineEps_def]
  have heps_pos : 0 < machineEps p := machineEps_pos p
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have h1u_pos : 0 < 1 + unitRoundoff p := by positivity
  set m : ℤ := roundEven (x / machineEps p)
  have hrn : rnBinade p x = (m : ℝ) * machineEps p := by
    rw [rnBinade_of_ne_zero p hxpos.ne', hulp]
  have hpow_eps : ((2 ^ (p - 1) : ℤ) : ℝ) * machineEps p = 1 := by
    rw [machineEps_def]; push_cast
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [show (p : ℤ) - 1 + (1 - (p : ℤ)) = 0 by ring]
  have hm_lo : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ (m : ℝ) := by
    have hlo_t : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ x / machineEps p := by
      rw [le_div_iff₀ heps_pos, hpow_eps]; exact hx1
    have := roundEven_mono hlo_t; rw [roundEven_intCast] at this; exact_mod_cast this
  have herr_half : |rnBinade p x - x| ≤ unitRoundoff p := by
    have hle := abs_rnBinade_sub_le_half_ulp p x
    rwa [hulp, machineEps_eq_two_mul_unitRoundoff,
      show 2 * unitRoundoff p / 2 = unitRoundoff p by ring] at hle
  by_cases hm_eq : m = (2 ^ (p - 1) : ℤ)
  · have hrn1 : rnBinade p x = 1 := by rw [hrn, hm_eq, hpow_eps]
    have hsub : |rnBinade p x - x| = x - 1 := by rw [hrn1, abs_of_nonpos (by linarith)]; ring
    have hx_le : x - 1 ≤ unitRoundoff p := by linarith [hsub ▸ herr_half]
    rw [hsub, div_mul_eq_mul_div, le_div_iff₀ h1u_pos]; nlinarith
  · have hm_ge : (2 ^ (p - 1) : ℤ) + 1 ≤ m := by
      have : (2 ^ (p - 1) : ℤ) ≤ m := by exact_mod_cast hm_lo
      omega
    have hrn_ge : 1 + machineEps p ≤ rnBinade p x := by
      have hcast1 : (((2 ^ (p - 1) : ℤ) + 1 : ℤ) : ℝ) * machineEps p = 1 + machineEps p := by
        rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hpow_eps]
      calc 1 + machineEps p
          = (((2 ^ (p - 1) : ℤ) + 1 : ℤ) : ℝ) * machineEps p := hcast1.symm
        _ ≤ (m : ℝ) * machineEps p :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) heps_pos.le
        _ = rnBinade p x := hrn.symm
    have hx_ge : 1 + unitRoundoff p ≤ x := by
      have htri : rnBinade p x - x ≤ |rnBinade p x - x| := le_abs_self _
      rw [machineEps_eq_two_mul_unitRoundoff] at hrn_ge; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1u_pos]
    exact le_trans (mul_le_mul_of_nonneg_right herr_half h1u_pos.le)
      (mul_le_mul_of_nonneg_left hx_ge hu_pos.le)

/-- Damped relative rounding bound for `rnBinade`: for `1 ≤ p`,
`|rnBinade p x - x| ≤ (unitRoundoff p / (1 + unitRoundoff p)) * |x|`. -/
theorem abs_rnBinade_sub_le_damped_unitRoundoff_mul {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    |rnBinade p x - x| ≤ (unitRoundoff p / (1 + unitRoundoff p)) * |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · set e : ℤ := binadeExponent x
    have hkpos : (0 : ℝ) < (2 : ℝ) ^ (-e) := by positivity
    have hpow : (2 : ℝ) ^ (-e) * (2 : ℝ) ^ e = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    have hlo : 1 ≤ |x| * (2 : ℝ) ^ (-e) := by
      calc (1 : ℝ) = (2 : ℝ) ^ e * (2 : ℝ) ^ (-e) := by rw [mul_comm, hpow]
        _ ≤ |x| * (2 : ℝ) ^ (-e) :=
            mul_le_mul_of_nonneg_right (zpow_binadeExponent_le_abs hx) hkpos.le
    have hhi : |x| * (2 : ℝ) ^ (-e) < 2 := by
      have h1 := mul_lt_mul_of_pos_right (abs_lt_zpow_binadeExponent_add_one hx) hkpos
      calc |x| * (2 : ℝ) ^ (-e)
          < (2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ (-e) := h1
        _ = 2 * ((2 : ℝ) ^ e * (2 : ℝ) ^ (-e)) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
        _ = 2 := by rw [mul_comm ((2 : ℝ) ^ e), hpow, mul_one]
    have hunit := abs_rnBinade_sub_le_damped_unitRoundoff_mul_unit hp hlo hhi
    have habs_rn : |rnBinade p (abs x) - abs x| = |rnBinade p x - x| := by
      rcases le_or_gt (0 : ℝ) x with hxnn | hxneg
      · rw [abs_of_nonneg hxnn]
      · have hne : rnBinade p (abs x) - abs x = -(rnBinade p x - x) := by
          rw [abs_of_neg hxneg, rnBinade_neg]; ring
        rw [hne, abs_neg]
    have hscale : |rnBinade p x - x| * (2 : ℝ) ^ (-e) =
        |rnBinade p (abs x * (2 : ℝ) ^ (-e)) - abs x * (2 : ℝ) ^ (-e)| := by
      rw [← habs_rn, rnBinade_mul_zpow_two, ← sub_mul, abs_mul, abs_of_pos hkpos]
    rw [← hscale] at hunit
    have hmul := mul_le_mul_of_nonneg_right hunit (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
    have h1 : |rnBinade p x - x| * (2 : ℝ) ^ (-e) * (2 : ℝ) ^ e = |rnBinade p x - x| := by
      rw [mul_assoc, hpow, mul_one]
    have h2 :
        (unitRoundoff p / (1 + unitRoundoff p)) * (|x| * (2 : ℝ) ^ (-e)) * (2 : ℝ) ^ e =
          (unitRoundoff p / (1 + unitRoundoff p)) * |x| := by
      rw [mul_assoc (unitRoundoff p / _), mul_assoc |x|, hpow, mul_one]
    linarith

/-- Strict relative rounding bound for `rnBinade`: for `1 ≤ p` and `x ≠ 0`,
`|rnBinade p x - x| < unitRoundoff p * |x|`. -/
theorem abs_rnBinade_sub_lt_unitRoundoff_mul {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    |rnBinade p x - x| < unitRoundoff p * |x| := by
  have hdamp := abs_rnBinade_sub_le_damped_unitRoundoff_mul hp x
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hlt : unitRoundoff p / (1 + unitRoundoff p) < unitRoundoff p := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact lt_of_le_of_lt hdamp (mul_lt_mul_of_pos_right hlt hxabs)

end DyadicGrid

/-! ### Markstein / FPHB division residual theorem -/

section MarksteinDiv

private lemma isBinaryFloat_sub_mul_rnDiv_pos {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (ha0 : 0 < a) (hb0 : 0 < b) :
    IsBinaryFloat p (a - b * rnDiv p a b) := by
  set ea : ℤ := binadeExponent a
  set eb : ℤ := binadeExponent b
  set a1 : ℝ := a * (2 : ℝ) ^ (-ea)
  set b1 : ℝ := b * (2 : ℝ) ^ (-eb)
  have ha1_bin : IsBinaryFloat p a1 := ha.mul_zpow_two hp (-ea)
  have hb1_bin : IsBinaryFloat p b1 := hb.mul_zpow_two hp (-eb)
  have ha1_pos : 0 < a1 := mul_pos ha0 (by positivity)
  have hb1_pos : 0 < b1 := mul_pos hb0 (by positivity)
  have hpow_a : (2 : ℝ) ^ ea * (2 : ℝ) ^ (-ea) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hpow_b : (2 : ℝ) ^ eb * (2 : ℝ) ^ (-eb) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have ha1_lo : 1 ≤ a1 := by
    have h := mul_le_mul_of_nonneg_right
      (by simpa [abs_of_pos ha0] using zpow_binadeExponent_le_abs ha0.ne')
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-ea))
    rwa [hpow_a] at h
  have ha1_hi : a1 < 2 := by
    have h := mul_lt_mul_of_pos_right
      (by simpa [abs_of_pos ha0] using abs_lt_zpow_binadeExponent_add_one ha0.ne')
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-ea))
    rwa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_assoc, mul_comm (2 : ℝ),
      ← mul_assoc, hpow_a, one_mul] at h
  have hb1_lo : 1 ≤ b1 := by
    have h := mul_le_mul_of_nonneg_right
      (by simpa [abs_of_pos hb0] using zpow_binadeExponent_le_abs hb0.ne')
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-eb))
    rwa [hpow_b] at h
  have hb1_hi : b1 < 2 := by
    have h := mul_lt_mul_of_pos_right
      (by simpa [abs_of_pos hb0] using abs_lt_zpow_binadeExponent_add_one hb0.ne')
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-eb))
    rwa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_assoc, mul_comm (2 : ℝ),
      ← mul_assoc, hpow_b, one_mul] at h
  obtain ⟨ma, _, _, _, hma_repr⟩ := isBinaryFloat_pos_repr hp ha1_bin ha1_pos
  obtain ⟨mb, _, hmb_nat, hmb_pos, hmb_repr⟩ := isBinaryFloat_pos_repr hp hb1_bin hb1_pos
  have hea1 : binadeExponent a1 = 0 := by
    rw [binadeExponent_eq_iff ha1_pos.ne', abs_of_pos ha1_pos]
    exact ⟨ha1_lo, by simpa using ha1_hi⟩
  have heb1 : binadeExponent b1 = 0 := by
    rw [binadeExponent_eq_iff hb1_pos.ne', abs_of_pos hb1_pos]
    exact ⟨hb1_lo, by simpa using hb1_hi⟩
  rw [hea1, zero_add] at hma_repr
  rw [heb1, zero_add] at hmb_repr
  set z : ℝ := a1 / b1
  have hz_lo : 1 / 2 < z := by
    have : 1 < 2 * z := by
      rw [show z = a1 / b1 by rfl, ← mul_div_assoc, lt_div_iff₀ hb1_pos]; linarith
    linarith
  have hz_hi : z < 2 := by rw [show z = a1 / b1 by rfl, div_lt_iff₀ hb1_pos]; linarith
  have hz_pos : 0 < z := by linarith
  have hez_cases : binadeExponent z = -1 ∨ binadeExponent z = 0 := by
    have h1 : -1 ≤ binadeExponent z := by
      by_contra hnot; push Not at hnot
      have hlt := abs_lt_zpow_binadeExponent_add_one hz_pos.ne'
      have hle2 : (2 : ℝ) ^ (binadeExponent z + 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [abs_of_pos hz_pos] at hlt; norm_num at hle2; linarith
    have h2 : binadeExponent z ≤ 0 := by
      by_contra hnot; push Not at hnot
      have hle := zpow_binadeExponent_le_abs hz_pos.ne'
      have hge1 : (1 : ℤ) ≤ binadeExponent z := hnot
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ binadeExponent z := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge1
      rw [abs_of_pos hz_pos] at hle; linarith
    omega
  set l : ℤ := binadeExponent z + 1 - (p : ℤ)
  have hl_neg : l ≤ 0 := by rcases hez_cases with h | h <;> simp [l, h, hp]
  set d : ℕ := (-l).toNat
  have hd_eq : (d : ℤ) = -l := Int.toNat_of_nonneg (by omega)
  set K : ℤ := roundEven (z / (2 : ℝ) ^ l)
  have hq1 : rnDiv p a1 b1 = (K : ℝ) * (2 : ℝ) ^ l := by
    rw [rnDiv_def, show a1 / b1 = z by rfl, rnBinade_of_ne_zero p hz_pos.ne',
      binadeUlp_of_ne_zero p hz_pos.ne']
  have hpow_l : (2 : ℝ) ^ (1 - (p : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
    have hadd : (d : ℤ) + (1 - (p : ℤ) + l) = 1 - (p : ℤ) := by rw [hd_eq]; ring
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hadd]
  set M : ℤ := ma * (2 ^ d : ℤ) - mb * K
  have hres1 : a1 - b1 * rnDiv p a1 b1 = (M : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
    have hexp_mul : (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ l = (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc a1 - b1 * rnDiv p a1 b1
        = (ma : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) -
            (mb : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * ((K : ℝ) * (2 : ℝ) ^ l) := by
          conv_lhs =>
            arg 1; rw [hma_repr]
          conv_lhs =>
            arg 2; arg 1; rw [hmb_repr]
          conv_lhs =>
            arg 2; arg 2; rw [hq1]
      _ = (ma : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ (1 - (p : ℤ) + l)) -
            (mb : ℝ) * (K : ℝ) * ((2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ l) := by
          rw [← hpow_l]; ring
      _ = (M : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
          rw [hexp_mul]; push_cast [M]; ring
  have hdiv_err : |z - rnDiv p a1 b1| ≤ (2 : ℝ) ^ l / 2 := by
    rw [rnDiv_def, abs_sub_comm]
    have h := abs_rnBinade_sub_le_half_ulp p z
    rwa [binadeUlp_of_ne_zero p hz_pos.ne'] at h
  have hres_bound : |a1 - b1 * rnDiv p a1 b1| ≤
      ((mb : ℝ) / 2) * (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
    have hfac : a1 - b1 * rnDiv p a1 b1 = b1 * (z - rnDiv p a1 b1) := by
      simp only [z]; field_simp [hb1_pos.ne']
    rw [hfac, abs_mul, abs_of_pos hb1_pos]
    calc b1 * |z - rnDiv p a1 b1|
        ≤ b1 * ((2 : ℝ) ^ l / 2) := mul_le_mul_of_nonneg_left hdiv_err hb1_pos.le
      _ = ((mb : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) * ((2 : ℝ) ^ l / 2) := by rw [hmb_repr]
      _ = ((mb : ℝ) / 2) * ((2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ l) := by ring
      _ = ((mb : ℝ) / 2) * (2 : ℝ) ^ (1 - (p : ℤ) + l) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpow_res_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (p : ℤ) + l) := by positivity
  have hM_abs : |(M : ℝ)| ≤ (mb : ℝ) / 2 := by
    rw [hres1, abs_mul, abs_of_pos hpow_res_pos] at hres_bound
    exact le_of_mul_le_mul_right hres_bound hpow_res_pos
  have hM_lt : M.natAbs < 2 ^ p := by
    have h2 : (M.natAbs : ℝ) ≤ (mb : ℝ) / 2 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hM_abs; exact hM_abs
    have hmb_lt_real : (mb : ℝ) < (2 : ℝ) ^ p := by
      have : mb < (2 ^ p : ℤ) := by
        have hmb_abs : (mb.natAbs : ℤ) = mb := Int.natAbs_of_nonneg hmb_pos.le
        have : (mb.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hmb_nat
        linarith
      exact_mod_cast this
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.one_le_pow p 2 (by norm_num)
    exact_mod_cast (by linarith : (M.natAbs : ℝ) < (2 : ℝ) ^ p)
  have hres1_bin : IsBinaryFloat p (a1 - b1 * rnDiv p a1 b1) := by
    rw [hres1]; exact isBinaryFloat_int_mul_zpow hp (M := M) (1 - (p : ℤ) + l) hM_lt
  have hrel : a - b * rnDiv p a b = (a1 - b1 * rnDiv p a1 b1) * (2 : ℝ) ^ ea := by
    have ha_eq : a = a1 * (2 : ℝ) ^ ea := by
      rw [show a1 = a * (2 : ℝ) ^ (-ea) by rfl, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    have hb_eq : b = b1 * (2 : ℝ) ^ eb := by
      rw [show b1 = b * (2 : ℝ) ^ (-eb) by rfl, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    have hab_div : a / b = (a1 / b1) * (2 : ℝ) ^ (ea - eb) := by
      rw [ha_eq, hb_eq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]; ring
    have hq_eq : rnDiv p a b = rnDiv p a1 b1 * (2 : ℝ) ^ (ea - eb) := by
      rw [rnDiv_def, rnDiv_def, hab_div, rnBinade_mul_zpow_two]
    have hepow : (2 : ℝ) ^ eb * (2 : ℝ) ^ (ea - eb) = (2 : ℝ) ^ ea := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel]
    calc a - b * rnDiv p a b
        = a1 * (2 : ℝ) ^ ea - b1 * (2 : ℝ) ^ eb * (rnDiv p a1 b1 * (2 : ℝ) ^ (ea - eb)) := by
          conv_lhs =>
            arg 1; rw [ha_eq]
          conv_lhs =>
            arg 2; arg 1; rw [hb_eq]
          conv_lhs =>
            arg 2; arg 2; rw [hq_eq]
      _ = a1 * (2 : ℝ) ^ ea -
            b1 * rnDiv p a1 b1 * ((2 : ℝ) ^ eb * (2 : ℝ) ^ (ea - eb)) := by ring
      _ = (a1 - b1 * rnDiv p a1 b1) * (2 : ℝ) ^ ea := by rw [hepow]; ring
  rw [hrel]
  exact hres1_bin.mul_zpow_two hp ea

/-- **Markstein / FPHB Division Residual Theorem**: for `1 ≤ p` and `a, b ∈ IsBinaryFloat p`
with `b ≠ 0`, the exact division residual `a - b * rnDiv p a b` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_sub_mul_rnDiv {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hb0 : b ≠ 0) :
    IsBinaryFloat p (a - b * rnDiv p a b) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have h := isBinaryFloat_sub_mul_rnDiv_pos hp ha.neg hb.neg (neg_pos.mpr ha_neg)
        (neg_pos.mpr hb_neg)
      rwa [rnDiv_def, neg_div_neg_eq, ← rnDiv_def,
        show -a - (-b) * rnDiv p a b = -(a - b * rnDiv p a b) by ring,
        isBinaryFloat_neg_iff] at h
    · exact absurd hb_zero hb0
    · have h := isBinaryFloat_sub_mul_rnDiv_pos hp ha.neg hb (neg_pos.mpr ha_neg) hb_pos
      rwa [rnDiv_def, neg_div, rnBinade_neg, ← rnDiv_def,
        show -a - b * (-rnDiv p a b) = -(a - b * rnDiv p a b) by ring,
        isBinaryFloat_neg_iff] at h
  · simp [rnDiv_def]
  · rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have h := isBinaryFloat_sub_mul_rnDiv_pos hp ha hb.neg ha_pos (neg_pos.mpr hb_neg)
      rwa [rnDiv_def, div_neg, rnBinade_neg, ← rnDiv_def,
        show a - (-b) * (-rnDiv p a b) = a - b * rnDiv p a b by ring] at h
    · exact absurd hb_zero hb0
    · exact isBinaryFloat_sub_mul_rnDiv_pos hp ha hb ha_pos hb_pos

/-- Exactness of FMA on the division residual:
`fma p (-b) (rnDiv p a b) a = a - b * rnDiv p a b`. -/
theorem fma_neg_mul_rnDiv_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hb0 : b ≠ 0) :
    fma p (-b) (rnDiv p a b) a = a - b * rnDiv p a b := by
  rw [fma_def, show (-b) * rnDiv p a b + a = a - b * rnDiv p a b by ring]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_sub_mul_rnDiv hp ha hb hb0)

/-- Scaled reciprocal residual `(1 - x * rnDiv p 1 x) / 2` belongs to `IsBinaryFloat p` for
`1 ≤ p` and nonzero `x ∈ IsBinaryFloat p`. -/
theorem isBinaryFloat_half_one_sub_mul_rnDiv {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    IsBinaryFloat p ((1 - x * rnDiv p 1 x) / 2) := by
  have h :=
    (isBinaryFloat_sub_mul_rnDiv hp (isBinaryFloat_one hp) hx hx0).mul_zpow_two hp (-1)
  rwa [zpow_neg_one, ← div_eq_mul_inv] at h

/-- Exactness of FMA on the scaled reciprocal residual:
`fma p (-0.5 * x) (rnDiv p 1 x) 0.5 = (1 - x * rnDiv p 1 x) / 2`. -/
theorem fma_neg_half_mul_rnDiv_half_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    fma p (-0.5 * x) (rnDiv p 1 x) 0.5 = (1 - x * rnDiv p 1 x) / 2 := by
  rw [fma_def, show (-0.5 * x) * rnDiv p 1 x + 0.5 = (1 - x * rnDiv p 1 x) / 2 by ring]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_half_one_sub_mul_rnDiv hp hx hx0)

end MarksteinDiv

/-! ### Markstein / FPHB square-root residual theorem -/

section MarksteinSqrt

private lemma sq_sub_exact_of_e01 {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : IsBinaryFloat p r)
    (hr1 : 1 ≤ r) (hr4 : r < 4) : IsBinaryFloat p (rnSqrt p r ^ 2 - r) := by
  have hrpos : 0 < r := by linarith
  have hexp_r : binadeExponent r = 0 ∨ binadeExponent r = 1 := by
    have h0 : 0 ≤ binadeExponent r := by
      by_contra hnot; push Not at hnot
      have hlt := abs_lt_zpow_binadeExponent_add_one hrpos.ne'
      have hle_exp : binadeExponent r + 1 ≤ 0 := by omega
      have h2le : (2 : ℝ) ^ (binadeExponent r + 1) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_exp
      rw [abs_of_pos hrpos] at hlt; linarith
    have h1 : binadeExponent r ≤ 1 := by
      by_contra hnot; push Not at hnot
      have hle := zpow_binadeExponent_le_abs hrpos.ne'
      have h2ge : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ binadeExponent r :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [abs_of_pos hrpos] at hle; norm_num at h2ge; linarith
    omega
  obtain ⟨mr, _, hmr_nat, hmr_pos, hmr_repr⟩ := isBinaryFloat_pos_repr hp hr hrpos
  set er : ℤ := binadeExponent r
  have hur_pos : (0 : ℝ) < (2 : ℝ) ^ (er + 1 - (p : ℤ)) := by positivity
  set s : ℝ := Real.sqrt r
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hr1
  have hs2 : s < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hspos : 0 < s := by linarith
  have hexp_s : binadeExponent s = 0 := by
    rw [binadeExponent_eq_iff hspos.ne', abs_of_pos hspos]; exact ⟨hs1, by simpa using hs2⟩
  set K : ℤ := roundEven (s / (2 : ℝ) ^ (1 - (p : ℤ)))
  have hys_def : rnSqrt p r = (K : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) := by
    rw [rnSqrt_def, rnBinade_of_ne_zero p hspos.ne', binadeUlp_of_ne_zero p hspos.ne',
      hexp_s, zero_add]
  have herr_half : |rnSqrt p r - s| ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
    rw [rnSqrt_def]
    have h := abs_rnBinade_sub_le_half_ulp p s
    rw [binadeUlp_of_ne_zero p hspos.ne', hexp_s, zero_add,
      show (1 : ℤ) - (p : ℤ) = -(p : ℤ) + 1 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
    linarith
  have hy_lt_two : rnSqrt p r < 2 := by
    by_contra hnot; push Not at hnot
    have hy_le_two : rnSqrt p r ≤ 2 := by
      rw [rnSqrt_def]; simpa [hexp_s] using (rnBinade_mem_closed_binade hp hspos).2
    have hy_eq_two : rnSqrt p r = 2 := le_antisymm hy_le_two hnot
    have hs_ge : 2 - (2 : ℝ) ^ (-(p : ℤ)) ≤ s := by
      rw [hy_eq_two, abs_of_nonneg (by linarith)] at herr_half; linarith
    have hr_le : r ≤ 4 - (2 : ℝ) ^ (2 - (p : ℤ)) := by
      rcases hexp_r with her0 | her1
      · have hr_lt2 : r < 2 := by
          have hlt := abs_lt_zpow_binadeExponent_add_one hrpos.ne'
          rwa [abs_of_pos hrpos, show binadeExponent r = 0 by exact her0, zero_add, zpow_one] at hlt
        have h2p_le : (2 : ℝ) ^ (2 - (p : ℤ)) ≤ 2 := by
          simpa using
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 - (p : ℤ) ≤ 1)
        linarith
      · have hmr_le : mr ≤ (2 ^ p : ℤ) - 1 := by
          have hma : (mr.natAbs : ℤ) = mr := Int.natAbs_of_nonneg hmr_pos.le
          have hm_lt : (mr.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hmr_nat
          omega
        have hmr_real : (mr : ℝ) ≤ (2 : ℝ) ^ p - 1 := by exact_mod_cast hmr_le
        have hmul := mul_le_mul_of_nonneg_right hmr_real hur_pos.le
        rw [← hmr_repr, show er = 1 by exact her1,
          show (1 : ℤ) + 1 - (p : ℤ) = 2 - (p : ℤ) by ring, sub_mul,
          ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (p : ℤ) + (2 - (p : ℤ)) = 2 by ring, one_mul] at hmul
        linarith
    have hsq_lt : r < (2 - (2 : ℝ) ^ (-(p : ℤ))) ^ 2 := by
      have h2eq : (2 : ℝ) ^ (2 - (p : ℤ)) = 4 * (2 : ℝ) ^ (-(p : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hsq : (2 - (2 : ℝ) ^ (-(p : ℤ))) ^ 2 =
          4 - 4 * (2 : ℝ) ^ (-(p : ℤ)) + ((2 : ℝ) ^ (-(p : ℤ))) ^ 2 := by ring
      have hpos_sq : 0 < ((2 : ℝ) ^ (-(p : ℤ))) ^ 2 := by positivity
      linarith
    have hs_sq : (2 - (2 : ℝ) ^ (-(p : ℤ))) ^ 2 ≤ s ^ 2 := by
      have h2nn : 0 ≤ 2 - (2 : ℝ) ^ (-(p : ℤ)) := by
        have : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        linarith
      nlinarith
    rw [Real.sq_sqrt hrpos.le] at hs_sq; linarith
  have hd_nn : (0 : ℤ) ≤ er + (p : ℤ) - 1 := by rcases hexp_r with h | h <;> omega
  set d : ℕ := (er + (p : ℤ) - 1).toNat
  have hd_eq : (d : ℤ) = er + (p : ℤ) - 1 := Int.toNat_of_nonneg hd_nn
  have hpow_r : (2 : ℝ) ^ (er + 1 - (p : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by
    rw [← zpow_natCast, hd_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hpow_s2 : ((2 : ℝ) ^ (1 - (p : ℤ))) ^ 2 = (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  set M : ℤ := K ^ 2 - mr * (2 ^ d : ℤ)
  have hres : rnSqrt p r ^ 2 - r = (M : ℝ) * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by
    calc rnSqrt p r ^ 2 - r
        = ((K : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) ^ 2 -
            (mr : ℝ) * (2 : ℝ) ^ (er + 1 - (p : ℤ)) := by
          conv_lhs =>
            arg 1; rw [hys_def]
          conv_lhs =>
            arg 2; rw [hmr_repr]
      _ = (K : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - (p : ℤ))) ^ 2 -
            (mr : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ (2 - 2 * (p : ℤ))) := by
          rw [mul_pow, hpow_r]
      _ = (M : ℝ) * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by
          rw [hpow_s2]; push_cast [M]; ring
  have hy_nn : 0 ≤ rnSqrt p r := by
    rw [rnSqrt_def]; exact le_trans (by positivity) (rnBinade_mem_closed_binade hp hspos).1
  have hsum_lt : rnSqrt p r + s < 4 := by linarith
  have hres_lt : |rnSqrt p r ^ 2 - r| < (2 : ℝ) ^ (2 - (p : ℤ)) := by
    have hfac : rnSqrt p r ^ 2 - r = (rnSqrt p r - s) * (rnSqrt p r + s) := by
      rw [show r = s ^ 2 by exact (Real.sq_sqrt hrpos.le).symm]; ring
    rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ rnSqrt p r + s by linarith)]
    calc |rnSqrt p r - s| * (rnSqrt p r + s)
        ≤ (2 : ℝ) ^ (-(p : ℤ)) * (rnSqrt p r + s) :=
          mul_le_mul_of_nonneg_right herr_half (by linarith)
      _ < (2 : ℝ) ^ (-(p : ℤ)) * 4 := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (2 : ℝ) ^ (2 - (p : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by positivity
  have hM_lt : M.natAbs < 2 ^ p := by
    have hpow_p : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) = (2 : ℝ) ^ (2 - (p : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have hmul : |(M : ℝ)| * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) <
        (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := by
      calc |(M : ℝ)| * (2 : ℝ) ^ (2 - 2 * (p : ℤ))
          = |rnSqrt p r ^ 2 - r| := by rw [← abs_of_pos hpow2_pos, ← abs_mul, ← hres]
        _ < (2 : ℝ) ^ (2 - (p : ℤ)) := hres_lt
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - 2 * (p : ℤ)) := hpow_p.symm
    have hreal : |(M : ℝ)| < (2 : ℝ) ^ p := lt_of_mul_lt_mul_right hmul hpow2_pos.le
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hreal
    exact_mod_cast hreal
  rw [hres]
  exact isBinaryFloat_int_mul_zpow hp (M := M) (2 - 2 * (p : ℤ)) hM_lt

/-- **Markstein / FPHB Square-Root Residual Theorem**: for `1 ≤ p` and `r ∈ IsBinaryFloat p` with
`0 ≤ r`, the square-root residual `rnSqrt p r ^ 2 - r` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_sq_rnSqrt_sub {p : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    IsBinaryFloat p (rnSqrt p r ^ 2 - r) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp [rnSqrt_def]
  · set er : ℤ := binadeExponent r
    set k : ℤ := er / 2
    set r' : ℝ := r * (4 : ℝ) ^ (-k)
    have h4eq : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    have hr'_bin : IsBinaryFloat p r' := by
      rw [show r' = r * (4 : ℝ) ^ (-k) by rfl, h4eq]; exact hr.mul_zpow_two hp (-2 * k)
    have hrem : 0 ≤ er - 2 * k ∧ er - 2 * k ≤ 1 := int_ediv_two_rem er
    have hr'_lo : 1 ≤ r' := by
      rw [show r' = r * (4 : ℝ) ^ (-k) by rfl, h4eq]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (er - 2 * k) := one_le_zpow₀ (by norm_num) hrem.1
      have hle := mul_le_mul_of_nonneg_right
        (by simpa [abs_of_pos hrpos] using zpow_binadeExponent_le_abs hrpos.ne')
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * k))
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show er + -2 * k = er - 2 * k by ring] at hle
      exact le_trans hge1 hle
    have hr'_hi : r' < 4 := by
      rw [show r' = r * (4 : ℝ) ^ (-k) by rfl, h4eq]
      have hle2 : (2 : ℝ) ^ (er + 1 - 2 * k) ≤ 4 := by
        calc (2 : ℝ) ^ (er + 1 - 2 * k) ≤ (2 : ℝ) ^ (2 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          _ = 4 := by norm_num
      have hlt := mul_lt_mul_of_pos_right
        (by simpa [abs_of_pos hrpos] using abs_lt_zpow_binadeExponent_add_one hrpos.ne')
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-2 * k))
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show er + 1 + -2 * k = er + 1 - 2 * k by ring] at hlt
      exact lt_of_lt_of_le hlt hle2
    have hbin' := sq_sub_exact_of_e01 hp hr'_bin hr'_lo hr'_hi
    have hr'_nonneg : 0 ≤ r' := by linarith
    have hscale_sq : rnSqrt p r ^ 2 - r = (rnSqrt p r' ^ 2 - r') * (2 : ℝ) ^ (2 * k) := by
      have hrr' : r = r' * (4 : ℝ) ^ k := by
        rw [show r' = r * (4 : ℝ) ^ (-k) by rfl, mul_assoc,
          ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
      have hy : rnSqrt p r = rnSqrt p r' * (2 : ℝ) ^ k := by
        rw [hrr', rnSqrt_mul_four_zpow p hr'_nonneg k]
      have h2sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
        rw [← zpow_natCast, ← zpow_mul, show k * (2 : ℕ) = 2 * k by ring]
      have h4eq' : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
          show (2 : ℕ) * k = 2 * k by ring]
      rw [hy, mul_pow, h2sq]
      conv_lhs => rhs; rw [hrr', h4eq']
      ring
    rw [hscale_sq]
    exact hbin'.mul_zpow_two hp (2 * k)

/-- Exactness of FMA on the square-root residual:
`fma p (rnSqrt p r) (rnSqrt p r) (-r) = rnSqrt p r ^ 2 - r`. -/
theorem fma_rnSqrt_sq_sub_eq {p : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    fma p (rnSqrt p r) (rnSqrt p r) (-r) = rnSqrt p r ^ 2 - r := by
  rw [fma_def, show rnSqrt p r * rnSqrt p r + (-r) = rnSqrt p r ^ 2 - r by ring]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_sq_rnSqrt_sub hp hr hr0)

/-- Sharpness witness for Markstein's square-root residual theorem: if `r` is not a binary float,
`rnSqrt p r ^ 2 - r` need not be a binary float (e.g. `p = 3`, `r = 41 / 32`). -/
theorem exists_not_isBinaryFloat_sq_rnSqrt_sub :
    ∃ r : ℝ, 0 < r ∧ ¬ IsBinaryFloat 3 r ∧ ¬ IsBinaryFloat 3 (rnSqrt 3 r ^ 2 - r) := by
  refine ⟨41 / 32, by norm_num, ?_, ?_⟩
  · intro hr
    have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega) hr
    have hexp : binadeExponent (41 / 32 : ℝ) = 0 := by
      rw [binadeExponent_eq_iff (by norm_num), abs_of_pos (by norm_num)]; norm_num
    have hulp : binadeUlp 3 (41 / 32 : ℝ) = 1 / 4 := by
      rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp]; norm_num
    rw [rnBinade_of_ne_zero 3 (by norm_num), hulp] at hfix
    have hrnd : roundEven ((41 / 32 : ℝ) / (1 / 4)) = 5 := by
      apply roundEven_eq_of_abs_sub_lt_half; norm_num
    rw [hrnd] at hfix; norm_num at hfix
  · have hs_lo : (9 / 8 : ℝ) < Real.sqrt (41 / 32) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : Real.sqrt (41 / 32) < (11 / 8 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hspos : 0 < Real.sqrt (41 / 32) := by linarith
    have hexp : binadeExponent (Real.sqrt (41 / 32)) = 0 := by
      rw [binadeExponent_eq_iff hspos.ne', abs_of_pos hspos, zpow_zero, zero_add, zpow_one]
      exact ⟨by linarith, by linarith⟩
    have hulp : binadeUlp 3 (Real.sqrt (41 / 32)) = 1 / 4 := by
      rw [binadeUlp_of_ne_zero 3 hspos.ne', hexp]; norm_num
    have hrnd : roundEven (Real.sqrt (41 / 32) / (1 / 4)) = 5 := by
      apply roundEven_eq_of_abs_sub_lt_half; rw [abs_lt]; constructor <;> linarith
    have hsq : rnSqrt 3 (41 / 32) = 5 / 4 := by
      rw [rnSqrt_def, rnBinade_of_ne_zero 3 hspos.ne', hulp, hrnd]; norm_num
    rw [hsq, show (5 / 4 : ℝ) ^ 2 - 41 / 32 = 9 / 32 by norm_num]
    intro hbin
    have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega) hbin
    have hexp2 : binadeExponent (9 / 32 : ℝ) = -2 := by
      rw [binadeExponent_eq_iff (by norm_num), abs_of_pos (by norm_num)]; norm_num
    have hulp2 : binadeUlp 3 (9 / 32 : ℝ) = 1 / 16 := by
      rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp2]; norm_num
    rw [rnBinade_of_ne_zero 3 (by norm_num), hulp2] at hfix
    have hdiv : (9 / 32 : ℝ) / (1 / 16) = 4 + 1 / 2 := by norm_num
    have hfl : ⌊(9 / 32 : ℝ) / (1 / 16)⌋ = 4 := by rw [hdiv, Int.floor_eq_iff]; norm_num
    have hfr : Int.fract ((9 / 32 : ℝ) / (1 / 16)) = 1 / 2 := by
      rw [Int.fract, hfl, hdiv]; norm_num
    have hrnd2 : roundEven ((9 / 32 : ℝ) / (1 / 16)) = 4 := by
      rw [roundEven_def, hfr, hfl]; norm_num
    rw [hrnd2] at hfix; norm_num at hfix

end MarksteinSqrt

end FloatingPoint
