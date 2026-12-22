/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Log
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Data.Nat.RadixCarry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Base-`b` Logarithms, Positional Digit Fibers, and Binary Comparison Bounds

This module bridges integer logarithms `Nat.log b n` with real logarithms `Real.logb b n`,
develops finite positional digit-indicator fibers `Nat.radixDigitFiber` on `{1, …, b ^ (p + 1) - 1}`
with exact indicator reconstruction and uniqueness, and proves sharp exponential and logarithmic
comparison inequalities comparing base `2` with general bases `b > 2`.

## Main declarations

* `Real.logb_natCast_nonneg`, `Int.floor_logb_natCast`, `Nat.floor_logb_natCast`,
  `Real.logb_natCast_eq_natLog_add_fract`, `Int.floor_div_logb_eq_natLog`,
  `Nat.floor_div_logb_eq_natLog`, `Nat.log_eq_iff_pow_le_and_lt_pow`,
  `Nat.log_le_iff_le_pow_succ_sub_one`: exact bridges between `Nat.log b n`, `Int.floor`,
  `Nat.floor`, and `Real.logb` on positive natural numbers.
* `Nat.radixDigitFiber`, `Nat.radixDigitFiber_def`, `Nat.mem_radixDigitFiber_iff`,
  `Nat.radixDigitFiber_subset_Icc`, `Nat.disjoint_radixDigitFiber`,
  `Nat.pow_mul_mem_radixDigitFiber`, `Nat.radixDigitFiber_nonempty`,
  `Nat.eq_sum_range_sum_Ico_ite_div_pow_mod`, `Nat.eq_sum_radixDigitFiber_indicator`,
  `Nat.eq_sum_radixDigitFiber_two`, `Nat.eq_of_mem_radixDigitFiber_iff`,
  `Nat.radixDigitFiber_injOn`, `Nat.card_image_radixDigitFiber`: finite positional digit-value
  fibers on `{1, …, b ^ (p + 1) - 1}`, disjointness across nonzero digits, indicator-sum
  reconstruction, and injectivity of the digit-fiber signature.
* `Nat.le_two_pow_sub_two_of_four_le`, `Nat.lt_two_pow_sub_one_of_three_le`,
  `Nat.pow_sub_one_lt_two_pow_mul_sub_one`, `Nat.three_pow_succ_lt_two_pow_two_mul_add_one`,
  `Nat.log_two_add_one_le_mul_log_add_one`, `Nat.log_two_add_one_eq_iff`,
  `Nat.log_two_add_one_lt_of_ne`, `Nat.pow_div_sub_one_lt_two_pow_sub_one`,
  `Real.two_pow_sub_one_gt_of_two_lt`, `Real.logb_two_div_sub_one_lt_one`,
  `Real.two_pow_sub_one_gt_rpow_floor`: sharp comparison bounds between base `2` and bases `b > 2`.

## References

* Guglielmo Vesco, *Guess my number! From binary tricks to general base representations, how
  many cards are needed?*, arXiv:2510.01844 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Bridges between integer logarithms `Nat.log` and real logarithms `Real.logb` -/

namespace Real

/-- For `1 < b` and `1 ≤ n`, the real logarithm `Real.logb (b : ℝ) (n : ℝ)` is nonnegative. -/
theorem logb_natCast_nonneg {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) :
    0 ≤ Real.logb (b : ℝ) (n : ℝ) :=
  Real.logb_nonneg (by exact_mod_cast hb) (by exact_mod_cast hn)

end Real

namespace Int

/-- For `1 < b` and `0 < n`, the integer floor `⌊Real.logb (b : ℝ) (n : ℝ)⌋` equals
`(Nat.log b n : ℤ)`. -/
theorem floor_logb_natCast {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ⌊Real.logb (b : ℝ) (n : ℝ)⌋ = (Nat.log b n : ℤ) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le hbR hnR, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self b hn.ne'
  · rw [Real.logb_lt_iff_lt_rpow hbR hnR, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self hb n

end Int

namespace Nat

/-- For `1 < b` and `0 < n`, the natural floor `⌊Real.logb (b : ℝ) (n : ℝ)⌋₊` equals
`Nat.log b n`. -/
theorem floor_logb_natCast {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ⌊Real.logb (b : ℝ) (n : ℝ)⌋₊ = Nat.log b n := by
  have hnn : 0 ≤ Real.logb (b : ℝ) (n : ℝ) := Real.logb_natCast_nonneg hb hn
  have hint := Int.floor_logb_natCast hb hn
  rw [← Int.natCast_floor_eq_floor hnn] at hint
  exact Int.ofNat.inj hint

end Nat

namespace Real

/-- Decomposition of `Real.logb (b : ℝ) (n : ℝ)` into its integer part `Nat.log b n` and
fractional part `Int.fract (Real.logb (b : ℝ) (n : ℝ))` for `1 < b` and `0 < n`. -/
theorem logb_natCast_eq_natLog_add_fract {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    Real.logb (b : ℝ) (n : ℝ) =
      (Nat.log b n : ℝ) + Int.fract (Real.logb (b : ℝ) (n : ℝ)) := by
  have h := Int.floor_add_fract (Real.logb (b : ℝ) (n : ℝ))
  rw [Int.floor_logb_natCast hb hn, Int.cast_natCast] at h
  exact h.symm

end Real

namespace Int

/-- Change-of-base floor identity: for `1 < a`, `1 < b`, and `0 < n`,
`⌊Real.logb a n / Real.logb a b⌋ = Nat.log b n`. -/
theorem floor_div_logb_eq_natLog {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (hn : 0 < n) :
    ⌊Real.logb (a : ℝ) (n : ℝ) / Real.logb (a : ℝ) (b : ℝ)⌋ = (Nat.log b n : ℤ) := by
  have ha_log : Real.log (a : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast (by omega : 0 < a))
      (by exact_mod_cast (by omega : a ≠ 1))
  rw [Real.logb, Real.logb, div_div_div_cancel_right₀ ha_log, ← Real.logb]
  exact floor_logb_natCast hb hn

end Int

namespace Nat

/-- Change-of-base natural floor identity: for `1 < a`, `1 < b`, and `0 < n`,
`⌊Real.logb a n / Real.logb a b⌋₊ = Nat.log b n`. -/
theorem floor_div_logb_eq_natLog {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (hn : 0 < n) :
    ⌊Real.logb (a : ℝ) (n : ℝ) / Real.logb (a : ℝ) (b : ℝ)⌋₊ = Nat.log b n := by
  have ha_log : Real.log (a : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast (by omega : 0 < a))
      (by exact_mod_cast (by omega : a ≠ 1))
  rw [Real.logb, Real.logb, div_div_div_cancel_right₀ ha_log, ← Real.logb]
  exact floor_logb_natCast hb hn

/-- Characterization of `Nat.log b n = p` by bracketing powers `b ^ p ≤ n < b ^ (p + 1)` for
`1 < b` and `0 < n`. -/
theorem log_eq_iff_pow_le_and_lt_pow {b n p : ℕ} (hb : 1 < b) (hn : 0 < n) :
    Nat.log b n = p ↔ b ^ p ≤ n ∧ n < b ^ (p + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self b hn.ne', Nat.lt_pow_succ_log_self hb n⟩
  · rintro ⟨hle, hlt⟩
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow hb hn.ne').mpr hlt))
      ((Nat.le_log_iff_pow_le hb hn.ne').mpr hle)

/-- For `1 < b` and `0 < n`, `Nat.log b n ≤ p` if and only if `n ≤ b ^ (p + 1) - 1`. -/
theorem log_le_iff_le_pow_succ_sub_one {b n p : ℕ} (hb : 1 < b) (hn : 0 < n) :
    Nat.log b n ≤ p ↔ n ≤ b ^ (p + 1) - 1 := by
  have hpow : 1 ≤ b ^ (p + 1) := Nat.one_le_pow (p + 1) b (by omega)
  rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow hb hn.ne']
  change n < b ^ (p + 1) ↔ n ≤ b ^ (p + 1) - 1
  omega

/-! ### Positional base-`b` digit-indicator fibers and reconstruction -/

/-- The positional base-`b` digit fiber at exponent `k` and digit `d` within
`{1, …, b ^ (p + 1) - 1}`: all positive integers `n ≤ b ^ (p + 1) - 1` whose `k`-th base-`b`
digit `n / b ^ k % b` equals `d`. -/
def radixDigitFiber (b p k d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (b ^ (p + 1) - 1)).filter fun n ↦ n / b ^ k % b = d

/-- Definitional formula for `Nat.radixDigitFiber`. -/
theorem radixDigitFiber_def (b p k d : ℕ) :
    radixDigitFiber b p k d =
      (Finset.Icc 1 (b ^ (p + 1) - 1)).filter fun n ↦ n / b ^ k % b = d :=
  rfl

/-- Membership characterization for `Nat.radixDigitFiber`. -/
@[simp, grind =]
theorem mem_radixDigitFiber_iff {b p k d n : ℕ} :
    n ∈ radixDigitFiber b p k d ↔ 1 ≤ n ∧ n ≤ b ^ (p + 1) - 1 ∧ n / b ^ k % b = d := by
  simp [radixDigitFiber_def, and_assoc]

/-- Every positional digit fiber lies inside `{1, …, b ^ (p + 1) - 1}`. -/
theorem radixDigitFiber_subset_Icc (b p k d : ℕ) :
    radixDigitFiber b p k d ⊆ Finset.Icc 1 (b ^ (p + 1) - 1) :=
  Finset.filter_subset _ _

/-- Fibers at the same base `b`, exponent bound `p`, and digit position `k` for distinct digits
`d₁ ≠ d₂` are disjoint. -/
theorem disjoint_radixDigitFiber (b p k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂) :
    Disjoint (radixDigitFiber b p k d₁) (radixDigitFiber b p k d₂) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  rw [mem_radixDigitFiber_iff] at hn1 hn2
  exact hd (hn1.2.2.symm.trans hn2.2.2)

/-- For `k ≤ p` and `1 ≤ d < b`, the scaled power `d * b ^ k` belongs to
`radixDigitFiber b p k d`. -/
theorem pow_mul_mem_radixDigitFiber {b p k d : ℕ} (hk : k ≤ p) (hd1 : 1 ≤ d) (hdb : d < b) :
    d * b ^ k ∈ radixDigitFiber b p k d := by
  have hb_pos : 0 < b := by omega
  have hbk_pos : 0 < b ^ k := pow_pos hb_pos k
  have h1 : 1 ≤ d * b ^ k := Nat.mul_pos hd1 hbk_pos
  have hlt : d * b ^ k < b ^ (p + 1) := by
    calc
      d * b ^ k < b * b ^ k := Nat.mul_lt_mul_of_pos_right hdb hbk_pos
      _ = b ^ (k + 1) := by rw [pow_succ']
      _ ≤ b ^ (p + 1) := Nat.pow_le_pow_right hb_pos (Nat.add_le_add_right hk 1)
  have hdig : d * b ^ k / b ^ k % b = d := by
    rw [Nat.mul_div_cancel _ hbk_pos, Nat.mod_eq_of_lt hdb]
  exact mem_radixDigitFiber_iff.mpr ⟨h1, Nat.le_sub_one_of_lt hlt, hdig⟩

/-- For `k ≤ p` and `1 ≤ d < b`, the digit fiber `radixDigitFiber b p k d` is nonempty. -/
theorem radixDigitFiber_nonempty {b p k d : ℕ} (hk : k ≤ p) (hd1 : 1 ≤ d) (hdb : d < b) :
    (radixDigitFiber b p k d).Nonempty :=
  ⟨d * b ^ k, pow_mul_mem_radixDigitFiber hk hd1 hdb⟩

private lemma mod_pow_eq_sum_digits_slice' (b x k : ℕ) :
    x % b ^ k = ∑ i ∈ Finset.range k, (x / b ^ i % b) * b ^ i := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : x % b ^ (k + 1) = x % b ^ k + b ^ k * (x % b ^ (k + 1) / b ^ k) := by
      conv_lhs => rw [← Nat.mod_add_div (x % b ^ (k + 1)) (b ^ k)]
      rw [Nat.mod_mod_of_dvd x (pow_dvd_pow b (Nat.le_succ k))]
    have h2 : x % b ^ (k + 1) / b ^ k = x / b ^ k % b := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [h1, h2, Nat.mul_comm (b ^ k)]

/-- Indicator reconstruction of any `n < b ^ (p + 1)` (`2 ≤ b`) over nonzero digits `1 ≤ d < b`
and positions `k ≤ p`. -/
theorem eq_sum_range_sum_Ico_ite_div_pow_mod {b p n : ℕ} (hb : 2 ≤ b)
    (hn : n < b ^ (p + 1)) :
    n = ∑ k ∈ Finset.range (p + 1), ∑ d ∈ Finset.Ico 1 b,
      if n / b ^ k % b = d then d * b ^ k else 0 := by
  have hmod : n % b ^ (p + 1) = n := Nat.mod_eq_of_lt hn
  conv_lhs => rw [← hmod, mod_pow_eq_sum_digits_slice']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set dig := n / b ^ k % b
  have hdig_lt : dig < b := Nat.mod_lt _ (by omega)
  rcases eq_or_ne dig 0 with h0 | hpos
  · rw [h0, Nat.zero_mul]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · have hmem : dig ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, hdig_lt⟩
    rw [Finset.sum_eq_single dig
      (fun d _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
      (fun hnot ↦ absurd hmem hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Every positive integer `n ∈ {1, …, b ^ (p + 1) - 1}` (`2 ≤ b`) is reconstructed from its
membership indicators in the nonzero-digit fibers `radixDigitFiber b p k d` (`k ≤ p`,
`1 ≤ d < b`). -/
theorem eq_sum_radixDigitFiber_indicator {b p n : ℕ} (hb : 2 ≤ b) (hn1 : 1 ≤ n)
    (hn2 : n ≤ b ^ (p + 1) - 1) :
    n = ∑ k ∈ Finset.range (p + 1), ∑ d ∈ Finset.Ico 1 b,
      if n ∈ radixDigitFiber b p k d then d * b ^ k else 0 := by
  have hpow : 1 ≤ b ^ (p + 1) := Nat.one_le_pow (p + 1) b (by omega)
  have hn_lt : n < b ^ (p + 1) := by omega
  conv_lhs => rw [eq_sum_range_sum_Ico_ite_div_pow_mod hb hn_lt]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hdig : n / b ^ k % b = d
  · have hmem : n ∈ radixDigitFiber b p k d := mem_radixDigitFiber_iff.mpr ⟨hn1, hn2, hdig⟩
    simp [hdig, hmem]
  · have hnot : n ∉ radixDigitFiber b p k d := fun h ↦ hdig (mem_radixDigitFiber_iff.mp h).2.2
    simp [hdig, hnot]

/-- Binary specialization of `Nat.eq_sum_radixDigitFiber_indicator`: every
`n ∈ {1, …, 2 ^ (p + 1) - 1}` equals the sum of `2 ^ k` over those `k ≤ p` with
`n ∈ radixDigitFiber 2 p k 1`. -/
theorem eq_sum_radixDigitFiber_two {p n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (p + 1) - 1) :
    n = ∑ k ∈ Finset.range (p + 1), if n ∈ radixDigitFiber 2 p k 1 then 2 ^ k else 0 := by
  have h := eq_sum_radixDigitFiber_indicator (b := 2) (p := p) (n := n) le_rfl hn1 hn2
  have hico : Finset.Ico 1 2 = {1} := by decide
  simpa [hico] using h

/-- Uniqueness of fiber signatures: two integers `m, n ∈ {1, …, b ^ (p + 1) - 1}` (`2 ≤ b`)
that belong to the exact same fibers `radixDigitFiber b p k d` (`k ≤ p`, `1 ≤ d < b`) are
equal. -/
theorem eq_of_mem_radixDigitFiber_iff {b p m n : ℕ} (hb : 2 ≤ b)
    (hm1 : 1 ≤ m) (hm2 : m ≤ b ^ (p + 1) - 1) (hn1 : 1 ≤ n) (hn2 : n ≤ b ^ (p + 1) - 1)
    (h : ∀ k ∈ Finset.range (p + 1), ∀ d ∈ Finset.Ico 1 b,
      m ∈ radixDigitFiber b p k d ↔ n ∈ radixDigitFiber b p k d) :
    m = n := by
  rw [eq_sum_radixDigitFiber_indicator hb hm1 hm2, eq_sum_radixDigitFiber_indicator hb hn1 hn2]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [h k hk d hd]

/-- For `2 ≤ b`, distinct index pairs `(k, d) ∈ range (p + 1) ×ˢ Ico 1 b` determine distinct
digit fibers `radixDigitFiber b p k d`. -/
theorem radixDigitFiber_injOn {b p : ℕ} (hb : 2 ≤ b) :
    Set.InjOn (fun x : ℕ × ℕ ↦ radixDigitFiber b p x.1 x.2)
      ((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)) := by
  rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
  simp only [Finset.coe_range, Finset.coe_Ico, Set.mem_prod, Set.mem_Iio,
    Set.mem_Ico] at h₁ h₂
  rcases h₁ with ⟨hk₁, hd₁_1, hd₁_b⟩
  rcases h₂ with ⟨hk₂, hd₂_1, hd₂_b⟩
  dsimp only at heq
  have hmem : d₁ * b ^ k₁ ∈ radixDigitFiber b p k₂ d₂ := by
    rw [← heq]
    exact pow_mul_mem_radixDigitFiber (Nat.lt_succ_iff.mp hk₁) hd₁_1 hd₁_b
  have hdig := (mem_radixDigitFiber_iff.mp hmem).2.2
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Nat.mul_div_cancel _ (pow_pos (by omega) k₁), Nat.mod_eq_of_lt hd₁_b] at hdig
    exact Prod.ext rfl hdig
  · exfalso
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hlt_pow : d₁ * b ^ k₁ < b ^ k₂ := by
        calc
          d₁ * b ^ k₁ < b * b ^ k₁ := Nat.mul_lt_mul_of_pos_right hd₁_b (pow_pos (by omega) k₁)
          _ = b ^ (k₁ + 1) := by rw [pow_succ']
          _ ≤ b ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod] at hdig
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, k₁ = (t + 1) + k₂ := ⟨k₁ - k₂ - 1, by omega⟩
      have hdiv : d₁ * b ^ (t + 1 + k₂) / b ^ k₂ = d₁ * b ^ (t + 1) := by
        rw [pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (pow_pos (by omega) k₂)]
      have hdvd : b ∣ d₁ * b ^ (t + 1) := ⟨d₁ * b ^ t, by rw [pow_succ]; ring⟩
      rw [hdiv, Nat.mod_eq_zero_of_dvd hdvd] at hdig
      omega

/-- For `2 ≤ b`, the number of distinct positional digit fibers `radixDigitFiber b p k d`
(`k ≤ p`, `1 ≤ d < b`) equals `(b - 1) * (p + 1)`. -/
theorem card_image_radixDigitFiber {b p : ℕ} (hb : 2 ≤ b) :
    (((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)).image
      fun x : ℕ × ℕ ↦ radixDigitFiber b p x.1 x.2).card = (b - 1) * (p + 1) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ radixDigitFiber b p x.1 x.2)
      ↑((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)) := by
    rw [Finset.coe_product]
    exact radixDigitFiber_injOn (p := p) hb
  rw [Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_range, Nat.card_Ico, Nat.mul_comm]

/-! ### Exponential and logarithmic comparison bounds between base `2` and bases `b > 2` -/

/-- For every natural number `b ≥ 4`, `b ≤ 2 ^ (b - 2)`. -/
theorem le_two_pow_sub_two_of_four_le {b : ℕ} (hb : 4 ≤ b) : b ≤ 2 ^ (b - 2) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    have hpow : 4 ≤ 2 ^ (k - 2) := by
      calc
        4 = 2 ^ (4 - 2) := by decide
        _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hsub, pow_succ]
    omega

/-- For every natural number `b ≥ 3`, `b < 2 ^ (b - 1)`. -/
theorem lt_two_pow_sub_one_of_three_le {b : ℕ} (hb : 3 ≤ b) : b < 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

/-- For `4 ≤ b` and `1 ≤ k`, `b ^ k - 1 < 2 ^ ((b - 1) * k - 1)`. -/
theorem pow_sub_one_lt_two_pow_mul_sub_one {b k : ℕ} (hb : 4 ≤ b) (hk : 1 ≤ k) :
    b ^ k - 1 < 2 ^ ((b - 1) * k - 1) := by
  have h1 : b ^ k ≤ (2 ^ (b - 2)) ^ k := Nat.pow_le_pow_left (le_two_pow_sub_two_of_four_le hb) k
  have h2 : (2 ^ (b - 2)) ^ k = 2 ^ ((b - 2) * k) := (pow_mul 2 (b - 2) k).symm
  have hexp : (b - 2) * k ≤ (b - 1) * k - 1 := by
    have hmul : (b - 1) * k = (b - 2) * k + k := by
      rw [show b - 1 = (b - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have h3 : 2 ^ ((b - 2) * k) ≤ 2 ^ ((b - 1) * k - 1) := Nat.pow_le_pow_right (by decide) hexp
  have hbk : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  omega

/-- For `2 ≤ m`, `3 ^ (m + 1) < 2 ^ (2 * m + 1)`. -/
theorem three_pow_succ_lt_two_pow_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    3 ^ (m + 1) < 2 ^ (2 * m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      3 ^ (Nat.succ k + 1) = 3 ^ (k + 1) * 3 := pow_succ 3 (k + 1)
      _ < 2 ^ (2 * k + 1) * 3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 2 ^ (2 * k + 1) * 2 ^ 2 := Nat.mul_le_mul_left _ (by decide)
      _ = 2 ^ (2 * Nat.succ k + 1) := by
        rw [← pow_add]
        congr 1

/-- For every positive natural number `n` and integer base `b > 2`,
`Nat.log 2 n + 1 ≤ (b - 1) * (Nat.log b n + 1)`. -/
theorem log_two_add_one_le_mul_log_add_one {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    Nat.log 2 n + 1 ≤ (b - 1) * (Nat.log b n + 1) := by
  set m := Nat.log b n
  have hb1 : 1 < b := by omega
  have hlt_b : n < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 n
  rcases eq_or_lt_of_le (by omega : 3 ≤ b) with rfl | hb4
  · rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm1
    · rw [← hm0] at hlt_b ⊢
      have hle2 : n ≤ 2 := by omega
      interval_cases n <;> decide
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with hm1_eq | hm2
      · rw [← hm1_eq] at hlt_b ⊢
        have hle8 : n ≤ 8 := by omega
        interval_cases n <;> decide
      · have hlt2 : n < 2 ^ (2 * m + 1) :=
          hlt_b.trans (three_pow_succ_lt_two_pow_two_mul_add_one hm2)
        have hlog2 : Nat.log 2 n < 2 * m + 1 :=
          (Nat.log_lt_iff_lt_pow one_lt_two hn.ne').mpr hlt2
        omega
  · have hlt2 : n < 2 ^ ((b - 1) * (m + 1) - 1) := by
      have hsub := pow_sub_one_lt_two_pow_mul_sub_one hb4 (Nat.succ_pos m)
      rw [Nat.succ_eq_add_one] at hsub
      change n < b ^ (m + 1) at hlt_b
      omega
    have hlog2 : Nat.log 2 n < (b - 1) * (m + 1) - 1 :=
      (Nat.log_lt_iff_lt_pow one_lt_two hn.ne').mpr hlt2
    have hprod : 3 ≤ (b - 1) * (m + 1) :=
      calc
        3 = 3 * 1 := by decide
        _ ≤ (b - 1) * (m + 1) := Nat.mul_le_mul (by omega) (Nat.succ_pos m)
    omega

/-- Equality in `Nat.log 2 n + 1 = (b - 1) * (Nat.log b n + 1)` (`0 < n`, `2 < b`) holds if and
only if `(b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2)`. -/
theorem log_two_add_one_eq_iff {n b : ℕ} (hn : 0 < n) (hb : 2 < b) :
    Nat.log 2 n + 1 = (b - 1) * (Nat.log b n + 1) ↔
      (b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2) := by
  set m := Nat.log b n
  have hb1 : 1 < b := by omega
  have hle_b : b ^ m ≤ n := Nat.pow_log_le_self b hn.ne'
  have hlt_b : n < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 n
  rcases eq_or_lt_of_le (by omega : 3 ≤ b) with rfl | hb4
  · rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm1
    · rw [← hm0] at hlt_b ⊢
      have hle2 : n ≤ 2 := by omega
      interval_cases n <;> decide
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with hm1_eq | hm2
      · rw [← hm1_eq] at hle_b hlt_b ⊢
        have hge3 : 3 ≤ n := by simpa using hle_b
        have hle8 : n ≤ 8 := by omega
        interval_cases n <;> decide
      · have hlt2 : n < 2 ^ (2 * m + 1) :=
          hlt_b.trans (three_pow_succ_lt_two_pow_two_mul_add_one hm2)
        have hlog2 : Nat.log 2 n < 2 * m + 1 :=
          (Nat.log_lt_iff_lt_pow one_lt_two hn.ne').mpr hlt2
        have hn9 : 9 ≤ n :=
          calc
            9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
            _ ≤ n := hle_b
        omega
  · have hlt2 : n < 2 ^ ((b - 1) * (m + 1) - 1) := by
      have hsub := pow_sub_one_lt_two_pow_mul_sub_one hb4 (Nat.succ_pos m)
      rw [Nat.succ_eq_add_one] at hsub
      change n < b ^ (m + 1) at hlt_b
      omega
    have hlog2 : Nat.log 2 n < (b - 1) * (m + 1) - 1 :=
      (Nat.log_lt_iff_lt_pow one_lt_two hn.ne').mpr hlt2
    have hprod : 3 ≤ (b - 1) * (m + 1) :=
      calc
        3 = 3 * 1 := by decide
        _ ≤ (b - 1) * (m + 1) := Nat.mul_le_mul (by omega) (Nat.succ_pos m)
    omega

/-- Strict inequality `Nat.log 2 n + 1 < (b - 1) * (Nat.log b n + 1)` whenever `0 < n`, `2 < b`,
and `(b, n) ∉ {(3, 8), (3, 2)}`. -/
theorem log_two_add_one_lt_of_ne {n b : ℕ} (hn : 0 < n) (hb : 2 < b)
    (hne : ¬ ((b = 3 ∧ n = 8) ∨ (b = 3 ∧ n = 2))) :
    Nat.log 2 n + 1 < (b - 1) * (Nat.log b n + 1) :=
  lt_of_le_of_ne (log_two_add_one_le_mul_log_add_one hn hb)
    ((log_two_add_one_eq_iff hn hb).not.mpr hne)

/-- For every positive natural number `N` and integer base `b > 2`,
`b ^ (N / (b - 1)) - 1 < 2 ^ N - 1`. -/
theorem pow_div_sub_one_lt_two_pow_sub_one {N b : ℕ} (hN : 0 < N) (hb : 2 < b) :
    b ^ (N / (b - 1)) - 1 < 2 ^ N - 1 := by
  set k := N / (b - 1)
  have h2N : 2 ≤ 2 ^ N :=
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk1
  · rw [← hk0, pow_zero, Nat.sub_self]
    omega
  · have hb_lt : b < 2 ^ (b - 1) := lt_two_pow_sub_one_of_three_le hb
    have hpow1 : b ^ k < (2 ^ (b - 1)) ^ k := Nat.pow_lt_pow_left hb_lt hk1.ne'
    have hpow2 : (2 ^ (b - 1)) ^ k = 2 ^ ((b - 1) * k) := (pow_mul 2 (b - 1) k).symm
    have hmul : (b - 1) * k ≤ N := Nat.mul_div_le N (b - 1)
    have hpow3 : 2 ^ ((b - 1) * k) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hmul
    have hpow_lt : b ^ k < 2 ^ N := hpow1.trans_le (hpow2 ▸ hpow3)
    omega

end Nat

namespace Real

/-- For every real base `b > 2`, `b < (2 : ℝ) ^ (b - 1)`. -/
theorem two_pow_sub_one_gt_of_two_lt {b : ℝ} (hb : 2 < b) : b < (2 : ℝ) ^ (b - 1) := by
  set t := b - 2
  have ht : 0 < t := sub_pos.mpr hb
  have hexp : 1 + t * Real.log 2 ≤ Real.exp (t * Real.log 2) := by
    linarith [Real.add_one_le_exp (t * Real.log 2)]
  have h2log : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul : t < 2 * (t * Real.log 2) := by
    calc
      t = t * 1 := (mul_one t).symm
      _ < t * (2 * Real.log 2) := mul_lt_mul_of_pos_left h2log ht
      _ = 2 * (t * Real.log 2) := by ring
  have hrpow : (2 : ℝ) ^ (b - 1) = 2 * Real.exp (t * Real.log 2) := by
    rw [show b - 1 = 1 + t by ring, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) t]
  linarith

/-- For every real base `b > 2`, `Real.logb 2 b / (b - 1) < 1`. -/
theorem logb_two_div_sub_one_lt_one {b : ℝ} (hb : 2 < b) :
    Real.logb 2 b / (b - 1) < 1 := by
  have hb_pos : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  rw [div_lt_one hb1, Real.logb_lt_iff_lt_rpow one_lt_two hb_pos]
  exact two_pow_sub_one_gt_of_two_lt hb

/-- For every positive natural number `N` and real base `b > 2`,
`b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1 < (2 : ℝ) ^ N - 1`. -/
theorem two_pow_sub_one_gt_rpow_floor {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 2 < b) :
    b ^ ⌊(N : ℝ) / (b - 1)⌋ - 1 < (2 : ℝ) ^ N - 1 := by
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hdiv_nn : 0 ≤ (N : ℝ) / (b - 1) := div_nonneg (Nat.cast_nonneg N) hb1.le
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, ⌊(N : ℝ) / (b - 1)⌋ = (m : ℤ) :=
    ⟨⌊(N : ℝ) / (b - 1)⌋₊, (Int.natCast_floor_eq_floor hdiv_nn).symm⟩
  rw [hm_eq, zpow_natCast]
  rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm1
  · rw [← hm0, pow_zero, sub_self]
    have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN)
    linarith
  · have hm_le : (m : ℝ) * (b - 1) ≤ (N : ℝ) := by
      rw [← le_div_iff₀ hb1, ← Int.cast_natCast m, ← hm_eq]
      exact Int.floor_le _
    have hpow1 : b ^ m < ((2 : ℝ) ^ (b - 1)) ^ m :=
      pow_lt_pow_left₀ (two_pow_sub_one_gt_of_two_lt hb) hb0 hm1.ne'
    have hpow2 : ((2 : ℝ) ^ (b - 1)) ^ m = (2 : ℝ) ^ ((m : ℝ) * (b - 1)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (b - 1)) m, ← Real.rpow_mul (by norm_num),
        mul_comm (b - 1) (m : ℝ)]
    have hpow3 : (2 : ℝ) ^ ((m : ℝ) * (b - 1)) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hm_le
    rw [Real.rpow_natCast] at hpow3
    linarith

end Real
