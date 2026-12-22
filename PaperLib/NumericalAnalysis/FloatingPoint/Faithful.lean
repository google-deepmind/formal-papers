module

public import PaperLib.NumericalAnalysis.FloatingPoint.DivSqrtFma

import Mathlib.Tactic.Positivity

/-!
# Dyadic Midpoint Exclusion and Faithful Rounding

This module develops dyadic midpoint exclusion for square roots and reciprocal square roots of
radix-2 precision-`p` floating-point numbers, together with the faithful rounding predicate
`FloatingPoint.IsFaithfulRound` and its perturbed round-to-nearest criterion.

## Main declarations

- `FloatingPoint.IsBinaryMidpoint`, `FloatingPoint.isBinaryMidpoint_def`,
  `FloatingPoint.isBinaryMidpoint_iff`,
  `FloatingPoint.not_isBinaryMidpoint_sqrt_of_isBinaryFloat`,
  `FloatingPoint.not_isBinaryMidpoint_inv_sqrt_of_isBinaryFloat`,
  `FloatingPoint.exists_isBinaryMidpoint`.
- `FloatingPoint.IsFaithfulRound`, `FloatingPoint.isFaithfulRound_def`,
  `FloatingPoint.isFaithfulRound_iff`, `FloatingPoint.isFaithfulRound_iff_of_not_isBinaryFloat`,
  `FloatingPoint.isFaithfulRound_rnBinade`,
  `FloatingPoint.IsFaithfulRound.eq_of_isBinaryFloat`,
  `FloatingPoint.IsFaithfulRound.abs_sub_lt_ulp`,
  `FloatingPoint.isFaithfulRound_rnBinade_of_dist_lt_half_ulp`,
  `FloatingPoint.exists_isFaithfulRound`, `FloatingPoint.exists_not_isFaithfulRound`.

## References

* Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root*,
  arXiv:2112.14321 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Non-midpoint theorems for square root and reciprocal square root -/

section NonMidpoint

/-- A nonzero real `z` is a precision-`p` dyadic midpoint if the fractional part of
`|z| / binadeUlp p z` equals `1 / 2`. -/
def IsBinaryMidpoint (p : ℕ) (z : ℝ) : Prop :=
  z ≠ 0 ∧ Int.fract (|z| / binadeUlp p z) = 1 / 2

/-- Definitional expansion of `FloatingPoint.IsBinaryMidpoint`. -/
theorem isBinaryMidpoint_def (p : ℕ) (z : ℝ) :
    IsBinaryMidpoint p z = (z ≠ 0 ∧ Int.fract (|z| / binadeUlp p z) = 1 / 2) := by rfl

/-- Characterization of `FloatingPoint.IsBinaryMidpoint`. -/
@[simp, grind =] theorem isBinaryMidpoint_iff (p : ℕ) (z : ℝ) :
    IsBinaryMidpoint p z ↔ z ≠ 0 ∧ Int.fract (|z| / binadeUlp p z) = 1 / 2 := by rfl

private lemma isBinaryMidpoint_mul_zpow_two {p : ℕ} {z : ℝ} (k : ℤ) :
    IsBinaryMidpoint p (z * (2 : ℝ) ^ k) ↔ IsBinaryMidpoint p z := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [isBinaryMidpoint_iff, isBinaryMidpoint_iff, mul_ne_zero_iff, and_iff_left hkpos.ne',
    abs_mul, abs_of_pos hkpos, binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne']

private lemma isBinaryMidpoint_pos_repr {p : ℕ} {z : ℝ} (hz : IsBinaryMidpoint p z)
    (hz0 : 0 < z) :
    ∃ n : ℤ, z = (2 * (n : ℝ) + 1) * (2 : ℝ) ^ (binadeExponent z - (p : ℤ)) := by
  rw [isBinaryMidpoint_iff, abs_of_pos hz0, binadeUlp_of_ne_zero p hz0.ne'] at hz
  set t : ℝ := z / (2 : ℝ) ^ (binadeExponent z + 1 - (p : ℤ))
  refine ⟨⌊t⌋, ?_⟩
  have ht : t = (⌊t⌋ : ℝ) + 1 / 2 := by rw [← hz.2, Int.floor_add_fract]
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (binadeExponent z + 1 - (p : ℤ)) := by positivity
  have hz_eq : z = ((⌊t⌋ : ℝ) + 1 / 2) * (2 : ℝ) ^ (binadeExponent z + 1 - (p : ℤ)) := by
    rw [← ht]; exact (div_mul_cancel₀ z hu_pos.ne').symm
  rw [show binadeExponent z + 1 - (p : ℤ) = (binadeExponent z - (p : ℤ)) + 1 by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hz_eq
  calc z = ((⌊t⌋ : ℝ) + 1 / 2) * ((2 : ℝ) ^ (binadeExponent z - (p : ℤ)) * 2) := hz_eq
    _ = (2 * (⌊t⌋ : ℝ) + 1) * (2 : ℝ) ^ (binadeExponent z - (p : ℤ)) := by ring

private lemma odd_sq_eq_mul_two_pow_false {n m : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    (2 * n + 1) ^ 2 ≠ m * (2 ^ k : ℤ) := by
  intro heq
  have h2dvd : (2 : ℤ) ∣ m * (2 ^ k : ℤ) := by
    rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact ⟨m * (2 ^ (k - 1) : ℤ), by ring⟩
  rw [← heq] at h2dvd
  have heven : ((2 * n + 1) ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
  have hmod : ((2 * n + 1) ^ 2) % 2 = 1 := by
    rw [show (2 * n + 1) ^ 2 = 2 * (2 * n ^ 2 + 2 * n) + 1 by ring]; omega
  omega

private lemma mul_odd_sq_eq_two_pow_false {m n : ℤ} {a p : ℕ} (hm0 : 0 < m)
    (hm_lt : m < (2 ^ p : ℤ)) (hp_le : p < a) :
    m * (2 * n + 1) ^ 2 ≠ (2 ^ a : ℤ) := by
  intro heq
  set k : ℤ := 2 * n + 1
  have hodd : Odd k.natAbs := by
    have hnat_mod : k.natAbs % 2 = 1 := by
      rcases Int.natAbs_eq k with hk | hk <;> omega
    exact Nat.odd_iff.mpr hnat_mod
  have heq_nat : m.natAbs * k.natAbs ^ 2 = 2 ^ a := by
    have habs : (m * k ^ 2).natAbs = ((2 ^ a : ℤ)).natAbs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_pow] at habs; simpa using habs
  have hdiv : k.natAbs ^ 2 ∣ 2 ^ a := ⟨m.natAbs, by linarith⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hk1 : k.natAbs ^ 2 = 1 := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using hj
    · exfalso
      have h2dvd : 2 ∣ k.natAbs ^ 2 := by
        rw [hj, show j = (j - 1) + 1 by omega, pow_succ']
        exact dvd_mul_right 2 (2 ^ (j - 1))
      have h2k : 2 ∣ k.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      obtain ⟨r, hr⟩ := hodd; omega
  rw [hk1, mul_one] at heq_nat
  have h2a_gt : 2 ^ p < 2 ^ a := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hp_le
  have hm_nat_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0.le
  have hm_nat_lt : m.natAbs < 2 ^ p := by
    exact_mod_cast (hm_nat_eq ▸ hm_lt : (m.natAbs : ℤ) < 2 ^ p)
  omega

/-- **Non-midpoint theorem for square root**: for `1 ≤ p` and `0 < x` in `IsBinaryFloat p`,
`Real.sqrt x` is never a precision-`p` dyadic midpoint. -/
theorem not_isBinaryMidpoint_sqrt_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) :
    ¬ IsBinaryMidpoint p (Real.sqrt x) := by
  intro hmid
  set ex : ℤ := binadeExponent x
  set k : ℤ := ex / 2
  set x' : ℝ := x * (2 : ℝ) ^ (-2 * k)
  have h4pow : (2 : ℝ) ^ (-2 * k) = ((2 : ℝ) ^ (-k)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have hrem : 0 ≤ ex - 2 * k ∧ ex - 2 * k ≤ 1 := int_ediv_two_rem ex
  have hx'0 : 0 < x' := mul_pos hx0 (by positivity)
  have hx'_bin : IsBinaryFloat p x' := hx.mul_zpow_two hp (-2 * k)
  have hexp_x' : binadeExponent x' = ex - 2 * k := by
    rw [show x' = x * (2 : ℝ) ^ (-2 * k) by rfl, binadeExponent_mul_zpow_two hx0.ne']; ring
  have hx'_lo : 1 ≤ x' := by
    have hle := zpow_binadeExponent_le_abs hx'0.ne'
    rw [abs_of_pos hx'0, hexp_x'] at hle
    exact le_trans (one_le_zpow₀ (by norm_num) hrem.1) hle
  have hx'_hi : x' < 4 := by
    have hlt := abs_lt_zpow_binadeExponent_add_one hx'0.ne'
    rw [abs_of_pos hx'0, hexp_x'] at hlt
    have hle : (2 : ℝ) ^ (ex - 2 * k + 1) ≤ 4 := by
      calc (2 : ℝ) ^ (ex - 2 * k + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 4 := by norm_num
    exact lt_of_lt_of_le hlt hle
  set z' : ℝ := Real.sqrt x'
  have hz'pos : 0 < z' := Real.sqrt_pos.mpr hx'0
  have hz'1 : 1 ≤ z' := Real.one_le_sqrt.mpr hx'_lo
  have hz'2 : z' < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hexp_z' : binadeExponent z' = 0 := by
    rw [binadeExponent_eq_iff hz'pos.ne', abs_of_pos hz'pos]; exact ⟨hz'1, by simpa using hz'2⟩
  have hmid' : IsBinaryMidpoint p z' := by
    have hz_eq : z' = Real.sqrt x * (2 : ℝ) ^ (-k) := by
      rw [show z' = Real.sqrt (x * (2 : ℝ) ^ (-2 * k)) by rfl, h4pow,
        Real.sqrt_mul hx0.le, Real.sqrt_sq (by positivity)]
    rwa [hz_eq, isBinaryMidpoint_mul_zpow_two]
  obtain ⟨n, hz'_repr⟩ := isBinaryMidpoint_pos_repr hmid' hz'pos
  obtain ⟨m, _, _, _, hx'_repr⟩ := isBinaryFloat_pos_repr hp hx'_bin hx'0
  rw [hexp_z', zero_sub] at hz'_repr
  rw [hexp_x'] at hx'_repr
  have hsq : x' = z' ^ 2 := (Real.sq_sqrt hx'0.le).symm
  rw [hx'_repr, hz'_repr, mul_pow, show ((2 : ℝ) ^ (-(p : ℤ))) ^ 2 = (2 : ℝ) ^ (-2 * (p : ℤ)) by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring] at hsq
  set s : ℕ := (ex - 2 * k).toNat
  have hs_eq : (s : ℤ) = ex - 2 * k := Int.toNat_of_nonneg hrem.1
  have heq_exp : (2 : ℝ) ^ (-2 * (p : ℤ)) = (2 : ℝ) ^ (-(p + 1 + s : ℕ) : ℤ) *
      (2 : ℝ) ^ (ex - 2 * k + 1 - (p : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ex - 2 * k + 1 - (p : ℤ)) := by positivity
  rw [heq_exp, ← mul_assoc] at hsq
  have hcancel := mul_right_cancel₀ hpow_pos.ne' hsq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p + 1 + s : ℕ) := by positivity
  rw [zpow_neg, zpow_natCast] at hcancel
  have hmul : (m : ℝ) * (2 : ℝ) ^ (p + 1 + s : ℕ) = ((2 * n + 1 : ℤ) : ℝ) ^ 2 := by
    field_simp [h2pos.ne'] at hcancel; push_cast; linarith
  have hint : (2 * n + 1) ^ 2 = m * (2 ^ (p + 1 + s) : ℤ) := by exact_mod_cast hmul.symm
  exact odd_sq_eq_mul_two_pow_false (by omega : 1 ≤ p + 1 + s) hint

/-- **Non-midpoint theorem for reciprocal square root**: for `1 ≤ p` and `0 < x` in
`IsBinaryFloat p`, `Real.sqrt (1 / x)` is never a precision-`p` dyadic midpoint. -/
theorem not_isBinaryMidpoint_inv_sqrt_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) :
    ¬ IsBinaryMidpoint p (Real.sqrt (1 / x)) := by
  intro hmid
  set ex : ℤ := binadeExponent x
  set k : ℤ := (ex + 1) / 2
  set x' : ℝ := x * (2 : ℝ) ^ (-2 * k)
  have hrem : -1 ≤ ex - 2 * k ∧ ex - 2 * k ≤ 0 := by
    have hrem1 := int_ediv_two_rem (ex + 1); omega
  have hx'0 : 0 < x' := mul_pos hx0 (by positivity)
  have hx'_bin : IsBinaryFloat p x' := hx.mul_zpow_two hp (-2 * k)
  have hexp_x' : binadeExponent x' = ex - 2 * k := by
    rw [show x' = x * (2 : ℝ) ^ (-2 * k) by rfl, binadeExponent_mul_zpow_two hx0.ne']; ring
  have hw'eq : Real.sqrt (1 / x') = Real.sqrt (1 / x) * (2 : ℝ) ^ k := by
    have h4pow : 1 / x' = (1 / x) * ((2 : ℝ) ^ k) ^ 2 := by
      have hmul : (2 : ℝ) ^ (-2 * k) * ((2 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show -2 * k + k * (2 : ℕ) = 0 by ring, zpow_zero]
      rw [show x' = x * (2 : ℝ) ^ (-2 * k) by rfl]
      field_simp [hx0.ne', (by positivity : (2 : ℝ) ^ (-2 * k) ≠ 0)]
      exact hmul.symm
    rw [h4pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  set w' : ℝ := Real.sqrt (1 / x')
  have hw'pos : 0 < w' := Real.sqrt_pos.mpr (one_div_pos.mpr hx'0)
  have hmid' : IsBinaryMidpoint p w' := by
    have hw_eq : w' = Real.sqrt (1 / x) * (2 : ℝ) ^ k := hw'eq
    rwa [hw_eq, isBinaryMidpoint_mul_zpow_two]
  obtain ⟨m, _, hm_hi, hm_pos, hx'_repr⟩ := isBinaryFloat_pos_repr hp hx'_bin hx'0
  obtain ⟨n, hw'_repr⟩ := isBinaryMidpoint_pos_repr hmid' hw'pos
  have hm_lt : m < (2 ^ p : ℤ) := by
    have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    have : (m.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hm_hi
    omega
  rcases eq_or_lt_of_le hrem.2 with hex0 | hex_neg
  · have hx'_ge1 : 1 ≤ x' := by
      have := zpow_binadeExponent_le_abs hx'0.ne'
      rwa [abs_of_pos hx'0, hexp_x', hex0, zpow_zero] at this
    rcases hx'_ge1.eq_or_lt with hx1 | hxgt1
    · have hw1 : w' = 1 := by rw [show w' = Real.sqrt (1 / x') by rfl, ← hx1]; norm_num
      rw [isBinaryMidpoint_iff, hw1, abs_one, binadeUlp_one, machineEps_def, one_div] at hmid'
      have hpow_eq : ((2 : ℝ) ^ (1 - (p : ℤ)))⁻¹ = ((2 ^ (p - 1) : ℤ) : ℝ) := by
        rw [← zpow_neg, show -(1 - (p : ℤ)) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        push_cast; rfl
      rw [hpow_eq, Int.fract_intCast] at hmid'; norm_num at hmid'
    · have hw_lo : (1 / 2 : ℝ) ≤ w' := by
        rw [show w' = Real.sqrt (1 / x') by rfl, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine Real.sqrt_le_sqrt ?_
        have hx'_lt2 : x' < 2 := by
          have := abs_lt_zpow_binadeExponent_add_one hx'0.ne'
          rwa [abs_of_pos hx'0, hexp_x', hex0, zero_add, zpow_one] at this
        rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
        exact one_div_le_one_div_of_le hx'0 (by linarith)
      have hw_lt1 : w' < 1 := by
        rw [show w' = Real.sqrt (1 / x') by rfl, Real.sqrt_lt' (by norm_num), one_div,
          show (1 : ℝ) ^ 2 = 1 by norm_num, inv_lt_one_iff₀]
        exact Or.inr hxgt1
      have hexp_w' : binadeExponent w' = -1 := by
        rw [binadeExponent_eq_iff hw'pos.ne', abs_of_pos hw'pos]; norm_num; exact ⟨hw_lo, hw_lt1⟩
      rw [hexp_w'] at hw'_repr
      rw [hexp_x', hex0, zero_add] at hx'_repr
      have hprod : x' * w' ^ 2 = 1 := by
        rw [show w' = Real.sqrt (1 / x') by rfl, Real.sq_sqrt (by positivity),
          mul_one_div_cancel hx'0.ne']
      rw [hx'_repr, hw'_repr, mul_pow,
        show ((2 : ℝ) ^ (-1 - (p : ℤ))) ^ 2 = (2 : ℝ) ^ (-2 - 2 * (p : ℤ)) by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring] at hprod
      have hpow_sum : (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ (-2 - 2 * (p : ℤ)) =
          ((2 : ℝ) ^ (3 * p + 1 : ℕ))⁻¹ := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast, ← zpow_neg]
        congr 1; push_cast; ring
      have hmul_eq : ((m : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ^ 2) *
          ((2 : ℝ) ^ (3 * p + 1 : ℕ))⁻¹ = 1 := by
        rw [← hprod, ← hpow_sum]; push_cast; ring
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 * p + 1 : ℕ) := by positivity
      have hint_real : (m : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ (3 * p + 1 : ℕ) := by
        field_simp [h2pos.ne'] at hmul_eq; exact hmul_eq
      have hint : m * (2 * n + 1) ^ 2 = (2 ^ (3 * p + 1) : ℤ) := by exact_mod_cast hint_real
      exact mul_odd_sq_eq_two_pow_false hm_pos hm_lt (by omega : p < 3 * p + 1) hint
  · have hex_m1 : ex - 2 * k = -1 := by omega
    have hx'_lo : (1 / 2 : ℝ) ≤ x' := by
      have := zpow_binadeExponent_le_abs hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x', hex_m1] at this; norm_num at this; exact this
    have hx'_lt1 : x' < 1 := by
      have := abs_lt_zpow_binadeExponent_add_one hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x', hex_m1, neg_add_cancel, zpow_zero] at this; exact this
    have hw_lo : 1 ≤ w' := by
      rw [show w' = Real.sqrt (1 / x') by rfl, Real.one_le_sqrt, one_div, one_le_inv₀ hx'0]
      linarith
    have hw_lt2 : w' < 2 := by
      rw [show w' = Real.sqrt (1 / x') by rfl, Real.sqrt_lt' (by norm_num), one_div,
        inv_lt_comm₀ hx'0 (by norm_num)]
      linarith
    have hexp_w' : binadeExponent w' = 0 := by
      rw [binadeExponent_eq_iff hw'pos.ne', abs_of_pos hw'pos]; exact ⟨hw_lo, by simpa using hw_lt2⟩
    rw [hexp_w', zero_sub] at hw'_repr
    rw [hexp_x', hex_m1] at hx'_repr
    have hprod : x' * w' ^ 2 = 1 := by
      rw [show w' = Real.sqrt (1 / x') by rfl, Real.sq_sqrt (by positivity),
        mul_one_div_cancel hx'0.ne']
    rw [hx'_repr, hw'_repr, mul_pow,
      show ((2 : ℝ) ^ (-(p : ℤ))) ^ 2 = (2 : ℝ) ^ (-2 * (p : ℤ)) by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring] at hprod
    have hpow_sum : (2 : ℝ) ^ (-1 + 1 - (p : ℤ)) * (2 : ℝ) ^ (-2 * (p : ℤ)) =
        ((2 : ℝ) ^ (3 * p : ℕ))⁻¹ := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast, ← zpow_neg]
      congr 1; push_cast; ring
    have hmul_eq : ((m : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ^ 2) * ((2 : ℝ) ^ (3 * p : ℕ))⁻¹ = 1 := by
      rw [← hprod, ← hpow_sum]; push_cast; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 * p : ℕ) := by positivity
    have hint_real : (m : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ (3 * p : ℕ) := by
      field_simp [h2pos.ne'] at hmul_eq; exact hmul_eq
    have hint : m * (2 * n + 1) ^ 2 = (2 ^ (3 * p) : ℤ) := by exact_mod_cast hint_real
    exact mul_odd_sq_eq_two_pow_false hm_pos hm_lt (by omega : p < 3 * p) hint

/-- `1 + unitRoundoff 3 = 9 / 8` is a precision-3 dyadic midpoint. -/
theorem exists_isBinaryMidpoint : ∃ z : ℝ, IsBinaryMidpoint 3 z := by
  refine ⟨1 + unitRoundoff 3, ?_⟩
  rw [isBinaryMidpoint_iff, unitRoundoff_def]
  have hz : (1 : ℝ) + (2 : ℝ) ^ (-3 : ℤ) = 9 / 8 := by norm_num
  have hexp : binadeExponent (9 / 8 : ℝ) = 0 := by
    rw [binadeExponent_eq_iff (by norm_num), abs_of_pos (by norm_num)]; norm_num
  have hulp : binadeUlp 3 (9 / 8 : ℝ) = 1 / 4 := by
    rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp]; norm_num
  have hdiv : (9 / 8 : ℝ) / (1 / 4) = 4 + 1 / 2 := by norm_num
  have hfl : ⌊(9 / 8 : ℝ) / (1 / 4)⌋ = 4 := by rw [hdiv, Int.floor_eq_iff]; norm_num
  change (1 : ℝ) + (2 : ℝ) ^ (-3 : ℤ) ≠ 0 ∧
    Int.fract (|(1 : ℝ) + (2 : ℝ) ^ (-3 : ℤ)| /
      binadeUlp 3 ((1 : ℝ) + (2 : ℝ) ^ (-3 : ℤ))) = 1 / 2
  rw [hz, abs_of_pos (by norm_num), hulp, Int.fract, hfl, hdiv]
  norm_num

end NonMidpoint

/-! ### Faithful rounding -/

section FaithfulRounding

/-- Faithful rounding predicate: `y` is a faithful precision-`p` floating-point rounding of `x`
if `y ∈ IsBinaryFloat p` and there is no `z ∈ IsBinaryFloat p` with `x ≤ z < y` or `y < z ≤ x`.
Equivalently, `y = x` whenever `x ∈ IsBinaryFloat p`, and there is no `z ∈ IsBinaryFloat p`
strictly between `x` and `y` when `x ∉ IsBinaryFloat p`. -/
def IsFaithfulRound (p : ℕ) (x y : ℝ) : Prop :=
  IsBinaryFloat p y ∧ ¬ ∃ z : ℝ, IsBinaryFloat p z ∧ ((x ≤ z ∧ z < y) ∨ (y < z ∧ z ≤ x))

/-- Definitional expansion of `FloatingPoint.IsFaithfulRound`. -/
theorem isFaithfulRound_def (p : ℕ) (x y : ℝ) :
    IsFaithfulRound p x y =
      (IsBinaryFloat p y ∧ ¬ ∃ z : ℝ, IsBinaryFloat p z ∧ ((x ≤ z ∧ z < y) ∨ (y < z ∧ z ≤ x))) :=
  by rfl

/-- Characterization of `FloatingPoint.IsFaithfulRound`. -/
theorem isFaithfulRound_iff (p : ℕ) (x y : ℝ) :
    IsFaithfulRound p x y ↔
      IsBinaryFloat p y ∧ ¬ ∃ z : ℝ, IsBinaryFloat p z ∧ ((x ≤ z ∧ z < y) ∨ (y < z ∧ z ≤ x)) :=
  by rfl

/-- When `¬ IsBinaryFloat p x`, `IsFaithfulRound p x y` simplifies to strict-betweenness
exclusion. -/
theorem isFaithfulRound_iff_of_not_isBinaryFloat {p : ℕ} {x y : ℝ} (hx : ¬ IsBinaryFloat p x) :
    IsFaithfulRound p x y ↔
      IsBinaryFloat p y ∧ ¬ ∃ z : ℝ, IsBinaryFloat p z ∧ ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) := by
  rw [isFaithfulRound_iff]
  constructor
  · rintro ⟨hy, hno⟩
    refine ⟨hy, fun ⟨z, hz, hbet⟩ ↦ hno ⟨z, hz, ?_⟩⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.le, h2⟩
    · exact Or.inr ⟨h1, h2.le⟩
  · rintro ⟨hy, hno⟩
    refine ⟨hy, fun ⟨z, hz, hbet⟩ ↦ hno ⟨z, hz, ?_⟩⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1.eq_or_lt with rfl | hlt
      · exact absurd hz hx
      · exact Or.inl ⟨hlt, h2⟩
    · rcases h2.eq_or_lt with rfl | hlt
      · exact absurd hz hx
      · exact Or.inr ⟨h1, hlt⟩

/-- `rnBinade p x` is always a faithful rounding of `x` whenever `1 ≤ p`. -/
theorem isFaithfulRound_rnBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsFaithfulRound p x (rnBinade p x) := by
  rw [isFaithfulRound_iff]
  refine ⟨isBinaryFloat_rnBinade hp x, ?_⟩
  rintro ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hmono := rnBinade_mono hp h1
    rw [rnBinade_eq_self_of_isBinaryFloat hp hz] at hmono; linarith
  · have hmono := rnBinade_mono hp h2
    rw [rnBinade_eq_self_of_isBinaryFloat hp hz] at hmono; linarith

/-- If `x ∈ IsBinaryFloat p` and `y` is a faithful rounding of `x`, then `y = x`. -/
theorem IsFaithfulRound.eq_of_isBinaryFloat {p : ℕ} {x y : ℝ}
    (hy : IsFaithfulRound p x y) (hx : IsBinaryFloat p x) : y = x := by
  rw [isFaithfulRound_iff] at hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hy.2 ⟨x, hx, Or.inr ⟨hlt, le_rfl⟩⟩
  · exact hy.2 ⟨x, hx, Or.inl ⟨le_rfl, hgt⟩⟩

private lemma isFaithfulRound_neg_iff {p : ℕ} (x y : ℝ) :
    IsFaithfulRound p (-x) (-y) ↔ IsFaithfulRound p x y := by
  rw [isFaithfulRound_iff, isFaithfulRound_iff, isBinaryFloat_neg_iff]
  constructor
  · rintro ⟨hy, hno⟩
    refine ⟨hy, fun ⟨z, hz, hbet⟩ ↦ hno ⟨-z, hz.neg, ?_⟩⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨neg_lt_neg h2, neg_le_neg h1⟩
    · exact Or.inl ⟨neg_le_neg h2, neg_lt_neg h1⟩
  · rintro ⟨hy, hno⟩
    refine ⟨hy, fun ⟨z, hz, hbet⟩ ↦ hno ⟨-z, hz.neg, ?_⟩⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- Strict ULP bound for faithful rounding of non-grid nonzero reals: for `1 ≤ p`, `x ≠ 0`,
`¬ IsBinaryFloat p x`, and `IsFaithfulRound p x y`, one has `|y - x| < binadeUlp p x`. -/
theorem IsFaithfulRound.abs_sub_lt_ulp {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx0 : x ≠ 0) (hx : ¬ IsBinaryFloat p x) (hy : IsFaithfulRound p x y) :
    |y - x| < binadeUlp p x := by
  suffices hpos : ∀ {u v : ℝ}, 0 < u → ¬ IsBinaryFloat p u → IsFaithfulRound p u v →
      |v - u| < binadeUlp p u by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos_x
    · rw [← isFaithfulRound_neg_iff] at hy
      have hxneg : ¬ IsBinaryFloat p (-x) := by rwa [isBinaryFloat_neg_iff]
      have h := hpos (neg_pos.mpr hneg) hxneg hy
      rwa [binadeUlp_neg, show -y - -x = -(y - x) by ring, abs_neg] at h
    · exact hpos hpos_x hx hy
  intro u v hu0 hu hfv
  set e : ℤ := binadeExponent u
  set h : ℝ := binadeUlp p u
  have hh_pos : 0 < h := binadeUlp_pos p hu0.ne'
  have hh_eq : h = (2 : ℝ) ^ (e + 1 - (p : ℤ)) := binadeUlp_of_ne_zero p hu0.ne'
  set n : ℤ := ⌊u / h⌋
  have hu_ge : (2 : ℝ) ^ e ≤ u := by
    simpa [abs_of_pos hu0] using zpow_binadeExponent_le_abs hu0.ne'
  have hu_lt : u < (2 : ℝ) ^ (e + 1) := by
    simpa [abs_of_pos hu0] using abs_lt_zpow_binadeExponent_add_one hu0.ne'
  have hn_lo : (2 ^ (p - 1) : ℤ) ≤ n := by
    have hdiv_ge : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ u / h := by
      rw [le_div_iff₀ hh_pos, hh_eq]; push_cast
      rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (p : ℤ) - 1 + (e + 1 - (p : ℤ)) = e by ring]
      exact hu_ge
    exact Int.le_floor.mpr hdiv_ge
  have hn_lt : n < (2 ^ p : ℤ) := by
    have hdiv_lt : u / h < ((2 ^ p : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hh_pos, hh_eq]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (p : ℤ) + (e + 1 - (p : ℤ)) = e + 1 by ring]
      exact hu_lt
    exact Int.floor_lt.mpr hdiv_lt
  set z_lo : ℝ := (n : ℝ) * h
  set z_hi : ℝ := ((n + 1 : ℤ) : ℝ) * h
  have hn_nn : 0 ≤ n := le_trans (by positivity) hn_lo
  have hn_nat_lt : n.natAbs < 2 ^ p := by
    have h1 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn_nn
    have h2 : (n.natAbs : ℤ) < (2 ^ p : ℤ) := by omega
    exact_mod_cast h2
  have hz_lo_bin : IsBinaryFloat p z_lo := by
    rw [show z_lo = (n : ℝ) * h by rfl, hh_eq]
    exact isBinaryFloat_int_mul_zpow hp (M := n) (e + 1 - (p : ℤ)) hn_nat_lt
  have hz_hi_bin : IsBinaryFloat p z_hi := by
    rw [show z_hi = ((n + 1 : ℤ) : ℝ) * h by rfl, hh_eq]
    by_cases htop : n + 1 = (2 ^ p : ℤ)
    · rw [htop]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (p : ℤ) + (e + 1 - (p : ℤ)) = e + 1 by ring]
      exact isBinaryFloat_zpow_two hp (e + 1)
    · have hnat : (n + 1).natAbs < 2 ^ p := by
        have h1 : ((n + 1).natAbs : ℤ) = n + 1 := Int.natAbs_of_nonneg (by omega)
        have h2 : ((n + 1).natAbs : ℤ) < (2 ^ p : ℤ) := by omega
        exact_mod_cast h2
      exact isBinaryFloat_int_mul_zpow hp (M := n + 1) (e + 1 - (p : ℤ)) hnat
  have hlo_lt : z_lo < u := by
    have hle : z_lo ≤ u := by
      rw [show z_lo = (n : ℝ) * h by rfl, ← le_div_iff₀ hh_pos]; exact Int.floor_le (u / h)
    rcases hle.eq_or_lt with heq | hlt
    · exact absurd (heq ▸ hz_lo_bin) hu
    · exact hlt
  have hlt_hi : u < z_hi := by
    rw [show z_hi = ((n + 1 : ℤ) : ℝ) * h by rfl, ← div_lt_iff₀ hh_pos]
    push_cast; exact Int.lt_floor_add_one (u / h)
  rw [isFaithfulRound_iff] at hfv
  have hv_ge : z_lo ≤ v := by
    by_contra hnot; push Not at hnot
    exact hfv.2 ⟨z_lo, hz_lo_bin, Or.inr ⟨hnot, hlo_lt.le⟩⟩
  have hv_le : v ≤ z_hi := by
    by_contra hnot; push Not at hnot
    exact hfv.2 ⟨z_hi, hz_hi_bin, Or.inl ⟨hlt_hi.le, hnot⟩⟩
  have hgap : z_hi - z_lo = h := by
    rw [show z_lo = (n : ℝ) * h by rfl, show z_hi = ((n + 1 : ℤ) : ℝ) * h by rfl]
    push_cast; ring
  rw [abs_lt]; constructor <;> linarith

/-- Perturbed round-to-nearest criterion for faithful rounding: if `z, w ∈ (2 ^ e, 2 ^ (e + 1))`
and `|w - z| < 2 ^ (e - p)`, then `rnBinade p w` is a faithful precision-`p` rounding of `z`. -/
theorem isFaithfulRound_rnBinade_of_dist_lt_half_ulp {p : ℕ} (hp : 1 ≤ p) (e : ℤ) {z w : ℝ}
    (hz1 : (2 : ℝ) ^ e < z) (hz2 : z < (2 : ℝ) ^ (e + 1))
    (hw1 : (2 : ℝ) ^ e < w) (hw2 : w < (2 : ℝ) ^ (e + 1))
    (hd : |w - z| < (2 : ℝ) ^ (e - (p : ℤ))) :
    IsFaithfulRound p z (rnBinade p w) := by
  have hwpos : 0 < w := lt_trans (by positivity) hw1
  have hexp_w : binadeExponent w = e := by
    rw [binadeExponent_eq_iff hwpos.ne', abs_of_pos hwpos]; exact ⟨hw1.le, hw2⟩
  set h : ℝ := (2 : ℝ) ^ (e + 1 - (p : ℤ))
  have hh_pos : 0 < h := by positivity
  have hulp_w : binadeUlp p w = h := by rw [binadeUlp_of_ne_zero p hwpos.ne', hexp_w]
  have hhalf : (2 : ℝ) ^ (e - (p : ℤ)) = h / 2 := by
    rw [show h = (2 : ℝ) ^ (e + 1 - (p : ℤ)) by rfl,
      show e + 1 - (p : ℤ) = (e - (p : ℤ)) + 1 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have hdist_rn : |rnBinade p w - z| < h := by
    have hrn_err : |rnBinade p w - w| ≤ h / 2 := by
      have := abs_rnBinade_sub_le_half_ulp p w; rwa [hulp_w] at this
    calc |rnBinade p w - z|
        = |(rnBinade p w - w) + (w - z)| := by ring_nf
      _ ≤ |rnBinade p w - w| + |w - z| := abs_add_le _ _
      _ < h / 2 + h / 2 := add_lt_add_of_le_of_lt hrn_err (hhalf ▸ hd)
      _ = h := by ring
  set k : ℤ := roundEven (w / h)
  have hrn_eq : rnBinade p w = (k : ℝ) * h := by rw [rnBinade_of_ne_zero p hwpos.ne', hulp_w]
  have hk_bounds : (2 : ℝ) ^ e ≤ rnBinade p w ∧ rnBinade p w ≤ (2 : ℝ) ^ (e + 1) := by
    simpa [hexp_w] using rnBinade_mem_closed_binade hp hwpos
  rw [isFaithfulRound_iff]
  refine ⟨isBinaryFloat_rnBinade hp w, ?_⟩
  rintro ⟨u, hu, hbet⟩
  have hu_mem : (2 : ℝ) ^ e ≤ u ∧ u < (2 : ℝ) ^ (e + 1) := by
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hz1.le h1, lt_of_lt_of_le h2 hk_bounds.2⟩
    · exact ⟨le_trans hk_bounds.1 h1.le, lt_of_le_of_lt h2 hz2⟩
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu_mem.1
  have hexp_u : binadeExponent u = e := by
    rw [binadeExponent_eq_iff hupos.ne', abs_of_pos hupos]; exact hu_mem
  have hfix_u := rnBinade_eq_self_of_isBinaryFloat hp hu
  rw [rnBinade_of_ne_zero p hupos.ne', binadeUlp_of_ne_zero p hupos.ne', hexp_u] at hfix_u
  set m : ℤ := roundEven (u / h)
  have hu_eq : u = (m : ℝ) * h := hfix_u.symm
  rcases hbet with ⟨hzu, hu_rn⟩ | ⟨hrn_u, huz⟩
  · have hmk : m < k := by
      have hmul : (m : ℝ) * h < (k : ℝ) * h := by rwa [← hu_eq, ← hrn_eq]
      exact_mod_cast lt_of_mul_lt_mul_right hmul hh_pos.le
    have hge_h : h ≤ rnBinade p w - z := by
      have h1_real : ((k - m : ℤ) : ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ k - m)
      have hdiff : rnBinade p w - u = ((k - m : ℤ) : ℝ) * h := by
        rw [hrn_eq, hu_eq]; push_cast; ring
      have hle : h ≤ rnBinade p w - u := by
        calc h = 1 * h := (one_mul h).symm
          _ ≤ ((k - m : ℤ) : ℝ) * h := mul_le_mul_of_nonneg_right h1_real hh_pos.le
          _ = rnBinade p w - u := hdiff.symm
      linarith
    have hle_abs : rnBinade p w - z ≤ |rnBinade p w - z| := le_abs_self _
    linarith
  · have hkm : k < m := by
      have hmul : (k : ℝ) * h < (m : ℝ) * h := by rwa [← hrn_eq, ← hu_eq]
      exact_mod_cast lt_of_mul_lt_mul_right hmul hh_pos.le
    have hge_h : h ≤ z - rnBinade p w := by
      have h1_real : ((m - k : ℤ) : ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ m - k)
      have hdiff : u - rnBinade p w = ((m - k : ℤ) : ℝ) * h := by
        rw [hrn_eq, hu_eq]; push_cast; ring
      have hle : h ≤ u - rnBinade p w := by
        calc h = 1 * h := (one_mul h).symm
          _ ≤ ((m - k : ℤ) : ℝ) * h := mul_le_mul_of_nonneg_right h1_real hh_pos.le
          _ = u - rnBinade p w := hdiff.symm
      linarith
    have hle_abs : z - rnBinade p w ≤ |rnBinade p w - z| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith

/-- `1` is a faithful precision-3 rounding of `1 + unitRoundoff 3`, which is not a precision-3
binary float. -/
theorem exists_isFaithfulRound :
    ∃ x y : ℝ, ¬ IsBinaryFloat 3 x ∧ IsFaithfulRound 3 x y := by
  refine ⟨1 + unitRoundoff 3, 1, ?_, ?_⟩
  · intro h
    have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega) h
    have habs := rnBinade_one_add_eq_one_of_le (p := 3) (by omega)
      (unitRoundoff_pos 3).le le_rfl
    linarith [unitRoundoff_pos 3]
  · have habs := rnBinade_one_add_eq_one_of_le (p := 3) (by omega)
      (unitRoundoff_pos 3).le le_rfl
    simpa [habs] using isFaithfulRound_rnBinade (by omega : 1 ≤ 3) (1 + unitRoundoff 3)

/-- `1` is a precision-3 binary float that is not a faithful precision-3 rounding of `3 / 2`. -/
theorem exists_not_isFaithfulRound :
    ∃ x y : ℝ, IsBinaryFloat 3 y ∧ ¬ IsFaithfulRound 3 x y := by
  refine ⟨3 / 2, 1, isBinaryFloat_one (by omega), fun h ↦ ?_⟩
  rw [isFaithfulRound_iff] at h
  have hz_bin : IsBinaryFloat 3 (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = (5 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (M := 5) (-2) (by norm_num)
  exact h.2 ⟨5 / 4, hz_bin, Or.inr ⟨by norm_num, by norm_num⟩⟩

end FaithfulRounding

end FloatingPoint
