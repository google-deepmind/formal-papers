module

public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Free Transformations and Compensated Summation Algorithms

This module develops error-free floating-point summation transformations (`fast2Sum` and `twoSum`)
on the radix-2 precision-`p` grid `FloatingPoint.IsBinaryFloat`, building on
`PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform`, together with standard
relative-error analysis of `fast2SumRound` and recursive Kahan compensated summation (`kahanSum`)
following Dekker (1971), Knuth (1969), and Goldberg (1991, Theorem 8):

1. **Error-free transformations (`fast2Sum`, `twoSum`)**: definitions, evaluation and zero-operand
   APIs, scaling and negation equivariance.
2. **Dekker/Sterbenz exactness of `fast2Sum`**: `fast2Sum_snd_eq_fastTwoSumErr` and
   `fast2Sum_exact_of_binadeExponent_le` (delegating to `ErrorFreeTransform`), corollary
   `fast2Sum_exact` under `|b| ≤ |a|`, and sharpness witnesses (`exists_fast2Sum_not_exact`,
   `exists_fast2Sum_exact_of_abs_lt`) showing that `binadeExponent b ≤ binadeExponent a` is
   strictly sharper than `|b| ≤ |a|` and fails if reversed.
3. **Knuth's `TwoSum` exactness (`twoSum_exact`)**: unconditional exactness `(s, t) = twoSum p a b`
   satisfying `s + t = a + b` and `IsBinaryFloat p t` for all `1 ≤ p` and all binary floats `a, b`,
   plus commutativity `twoSum_comm`.
4. **Goldberg Theorem 8 and Kahan summation (`fast2SumRound`, `kahanSum`)**: exact algebraic
   cancellation identity eliminating the `O(u) * |a|` term in `fast2SumRound`, and forward
   error bound `(2 * u + 96 * n * u ^ 2) * ∑ |x_i|` for `kahanSum` under `(n : ℝ) * u ≤ 1 / 2`.

## Main declarations

- `FloatingPoint.fast2Sum`, `FloatingPoint.fast2Sum_snd_eq_fastTwoSumErr`,
  `FloatingPoint.fast2Sum_exact_of_binadeExponent_le`,
  `FloatingPoint.fast2Sum_exact`, `FloatingPoint.exists_fast2Sum_not_exact`,
  `FloatingPoint.exists_fast2Sum_exact_of_abs_lt`.
- `FloatingPoint.twoSum`, `FloatingPoint.twoSum_exact`, `FloatingPoint.twoSum_comm`.
- `FloatingPoint.fast2SumRound`, `FloatingPoint.fast2SumRound_sub_eq`,
  `FloatingPoint.abs_fast2SumRound_sub_le`.
- `FloatingPoint.kahanSumStep`, `FloatingPoint.kahanSum`,
  `FloatingPoint.abs_kahanSum_fst_add_snd_sub_sum_le`, `FloatingPoint.abs_kahanSum_snd_le`,
  `FloatingPoint.abs_kahanSum_fst_sub_sum_le`.

## References

* Longfei Gao, Kevin Harms, *Half precision wave simulation*, arXiv:2310.00236 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Error-free transformation definitions and basic API -/

section Definitions

/-- Dekker's Fast2Sum transformation returning `(s, t)` where `s = rnBinade p (a + b)`,
`z = rnBinade p (s - a)`, and `t = rnBinade p (b - z)`. -/
@[expose] noncomputable def fast2Sum (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnBinade p (a + b)
  let z := rnBinade p (s - a)
  (s, rnBinade p (b - z))

theorem fast2Sum_def (p : ℕ) (a b : ℝ) :
    fast2Sum p a b =
      (rnBinade p (a + b), rnBinade p (b - rnBinade p (rnBinade p (a + b) - a))) := by
  rfl

@[simp, grind =] theorem fast2Sum_fst (p : ℕ) (a b : ℝ) :
    (fast2Sum p a b).1 = rnBinade p (a + b) := by rfl

@[simp, grind =] theorem fast2Sum_snd (p : ℕ) (a b : ℝ) :
    (fast2Sum p a b).2 = rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) := by rfl

@[simp, grind =] theorem fast2Sum_zero_zero (p : ℕ) : fast2Sum p 0 0 = (0, 0) := by
  simp [fast2Sum_def]

theorem fast2Sum_neg (p : ℕ) (a b : ℝ) :
    fast2Sum p (-a) (-b) = (-(fast2Sum p a b).1, -(fast2Sum p a b).2) := by
  simp only [fast2Sum_def]
  have h1 : -a + -b = -(a + b) := by ring
  have h2 : -rnBinade p (a + b) - -a = -(rnBinade p (a + b) - a) := by ring
  have h3 : -b - -rnBinade p (rnBinade p (a + b) - a) =
      -(b - rnBinade p (rnBinade p (a + b) - a)) := by ring
  ext
  · rw [h1, rnBinade_neg]
  · rw [h1, rnBinade_neg, h2, rnBinade_neg, h3, rnBinade_neg]

theorem fast2Sum_mul_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    fast2Sum p (a * (2 : ℝ) ^ k) (b * (2 : ℝ) ^ k) =
      ((fast2Sum p a b).1 * (2 : ℝ) ^ k, (fast2Sum p a b).2 * (2 : ℝ) ^ k) := by
  simp only [fast2Sum_def]
  ext
  · rw [← add_mul, rnBinade_mul_zpow_two]
  · rw [← add_mul, rnBinade_mul_zpow_two, ← sub_mul, rnBinade_mul_zpow_two, ← sub_mul,
      rnBinade_mul_zpow_two]

theorem fast2Sum_zero_left {p : ℕ} (hp : 1 ≤ p) (b : ℝ) :
    fast2Sum p 0 b = (rnBinade p b, rnBinade p (b - rnBinade p b)) := by
  simp [fast2Sum_def, rnBinade_idem hp]

theorem fast2Sum_zero_right {p : ℕ} (hp : 1 ≤ p) (a : ℝ) :
    fast2Sum p a 0 = (rnBinade p a, -rnBinade p (rnBinade p a - a)) := by
  simp [fast2Sum_def, rnBinade_idem hp]

theorem fast2Sum_zero_left_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {b : ℝ}
    (hb : IsBinaryFloat p b) : fast2Sum p 0 b = (b, 0) := by
  rw [fast2Sum_zero_left hp, rnBinade_eq_self_of_isBinaryFloat hp hb, sub_self, rnBinade_zero]

theorem fast2Sum_zero_right_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a : ℝ}
    (ha : IsBinaryFloat p a) : fast2Sum p a 0 = (a, 0) := by
  rw [fast2Sum_zero_right hp, rnBinade_eq_self_of_isBinaryFloat hp ha, sub_self, rnBinade_zero,
    neg_zero]

/-- Knuth's TwoSum transformation returning `(s, t)` via six rounded additions/subtractions,
recovering the exact rounding remainder `t = a + b - s` without ordering assumptions on `a` and `b`.
-/
@[expose] noncomputable def twoSum (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnBinade p (a + b)
  let pa := rnBinade p (s - b)
  let pb := rnBinade p (s - pa)
  let da := rnBinade p (a - pa)
  let db := rnBinade p (b - pb)
  (s, rnBinade p (da + db))

theorem twoSum_def (p : ℕ) (a b : ℝ) :
    twoSum p a b =
      (rnBinade p (a + b),
        rnBinade p
          (rnBinade p (a - rnBinade p (rnBinade p (a + b) - b)) +
            rnBinade p (b - rnBinade p (rnBinade p (a + b) -
              rnBinade p (rnBinade p (a + b) - b))))) := by
  rfl

@[simp, grind =] theorem twoSum_fst (p : ℕ) (a b : ℝ) :
    (twoSum p a b).1 = rnBinade p (a + b) := by rfl

@[simp, grind =] theorem twoSum_snd (p : ℕ) (a b : ℝ) :
    (twoSum p a b).2 =
      rnBinade p
        (rnBinade p (a - rnBinade p (rnBinade p (a + b) - b)) +
          rnBinade p (b - rnBinade p (rnBinade p (a + b) -
            rnBinade p (rnBinade p (a + b) - b)))) := by rfl

@[simp, grind =] theorem twoSum_zero_zero (p : ℕ) : twoSum p 0 0 = (0, 0) := by
  simp [twoSum_def]

theorem twoSum_neg (p : ℕ) (a b : ℝ) :
    twoSum p (-a) (-b) = (-(twoSum p a b).1, -(twoSum p a b).2) := by
  simp only [twoSum_def]
  have h1 : -a + -b = -(a + b) := by ring
  have h2 : -rnBinade p (a + b) - -b = -(rnBinade p (a + b) - b) := by ring
  have h3 : -rnBinade p (a + b) - -rnBinade p (rnBinade p (a + b) - b) =
      -(rnBinade p (a + b) - rnBinade p (rnBinade p (a + b) - b)) := by ring
  have h4 : -a - -rnBinade p (rnBinade p (a + b) - b) =
      -(a - rnBinade p (rnBinade p (a + b) - b)) := by ring
  have h5 : -b - -rnBinade p (rnBinade p (a + b) - rnBinade p (rnBinade p (a + b) - b)) =
      -(b - rnBinade p (rnBinade p (a + b) - rnBinade p (rnBinade p (a + b) - b))) := by ring
  have h6 : -rnBinade p (a - rnBinade p (rnBinade p (a + b) - b)) +
      -rnBinade p (b - rnBinade p (rnBinade p (a + b) - rnBinade p (rnBinade p (a + b) - b))) =
      -(rnBinade p (a - rnBinade p (rnBinade p (a + b) - b)) +
        rnBinade p (b - rnBinade p (rnBinade p (a + b) -
          rnBinade p (rnBinade p (a + b) - b)))) := by ring
  ext
  · rw [h1, rnBinade_neg]
  · rw [h1, rnBinade_neg, h2, rnBinade_neg, h3, rnBinade_neg, h4, rnBinade_neg, h5, rnBinade_neg,
      h6, rnBinade_neg]

theorem twoSum_mul_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    twoSum p (a * (2 : ℝ) ^ k) (b * (2 : ℝ) ^ k) =
      ((twoSum p a b).1 * (2 : ℝ) ^ k, (twoSum p a b).2 * (2 : ℝ) ^ k) := by
  simp only [twoSum_def]
  ext
  · rw [← add_mul, rnBinade_mul_zpow_two]
  · rw [← add_mul, rnBinade_mul_zpow_two, ← sub_mul, rnBinade_mul_zpow_two,
      ← sub_mul, rnBinade_mul_zpow_two, ← sub_mul, rnBinade_mul_zpow_two,
      ← sub_mul, rnBinade_mul_zpow_two, ← add_mul, rnBinade_mul_zpow_two]

theorem twoSum_zero_left_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {b : ℝ}
    (hb : IsBinaryFloat p b) : twoSum p 0 b = (b, 0) := by
  simp [twoSum_def, rnBinade_eq_self_of_isBinaryFloat hp hb]

theorem twoSum_zero_right_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a : ℝ}
    (ha : IsBinaryFloat p a) : twoSum p a 0 = (a, 0) := by
  simp [twoSum_def, rnBinade_eq_self_of_isBinaryFloat hp ha]

end Definitions

/-! ### Exactness of Fast2Sum and TwoSum via `ErrorFreeTransform` -/

section ExactTransformations

/-- Bridge between `fast2Sum` and canonical `ErrorFreeTransform.fastTwoSumErr`: under `1 ≤ p`,
`a, b ∈ IsBinaryFloat p`, and `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`,
`(fast2Sum p a b).2 = fastTwoSumErr p a b`. -/
theorem fast2Sum_snd_eq_fastTwoSumErr {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    (fast2Sum p a b).2 = fastTwoSumErr p a b :=
  rnBinade_fastTwoSum_eval_of_binadeExponent_le hp ha hb hord

/-- **Dekker's Fast2Sum exactness theorem (binade-exponent ordering)**: for any precision `p ≥ 1`,
binary floats `a, b`, and `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, `fast2Sum p a b`
recovers the exact sum `s + t = a + b` with exact remainder `t = a + b - s` lying on the
precision-`p` grid `IsBinaryFloat p t`. -/
theorem fast2Sum_exact_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    (fast2Sum p a b).1 + (fast2Sum p a b).2 = a + b ∧
      (fast2Sum p a b).2 = a + b - (fast2Sum p a b).1 ∧
      IsBinaryFloat p (fast2Sum p a b).2 := by
  have ht : (fast2Sum p a b).2 = fastTwoSumErr p a b :=
    fast2Sum_snd_eq_fastTwoSumErr hp ha hb hord
  have hgrid : IsBinaryFloat p (fastTwoSumErr p a b) :=
    isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp ha hb hord
  refine ⟨?_, ?_, ht ▸ hgrid⟩
  · rw [fast2Sum_fst, ht, rnBinade_add_add_fastTwoSumErr]
  · rw [fast2Sum_fst, ht, fastTwoSumErr_def]; ring

/-- Corollary of Dekker's theorem under magnitude ordering `|b| ≤ |a|`:
for `1 ≤ p` and binary floats `a, b` with `|b| ≤ |a|`,
`(fast2Sum p a b).1 + (fast2Sum p a b).2 = a + b`. -/
theorem fast2Sum_exact {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hle : |b| ≤ |a|) :
    (fast2Sum p a b).1 + (fast2Sum p a b).2 = a + b ∧
      (fast2Sum p a b).2 = a + b - (fast2Sum p a b).1 ∧
      IsBinaryFloat p (fast2Sum p a b).2 := by
  refine fast2Sum_exact_of_binadeExponent_le hp ha hb ?_
  by_cases ha0 : a = 0
  · left; exact ha0
  · by_cases hb0 : b = 0
    · right; left; exact hb0
    · right; right
      rw [binadeExponent_def, binadeExponent_def]
      exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) (abs_pos.mpr hb0) hle)

/-- Sharpness counterexample for `fast2Sum`: when `binadeExponent a < binadeExponent b` (and
`|a| < |b|`), `fast2Sum` can fail to be exact even for binary floats (`p = 2, a = 1, b = 6`). -/
theorem exists_fast2Sum_not_exact :
    ∃ p : ℕ, ∃ a b : ℝ, 1 ≤ p ∧ IsBinaryFloat p a ∧ IsBinaryFloat p b ∧
      binadeExponent a < binadeExponent b ∧ |a| < |b| ∧
      (fast2Sum p a b).1 + (fast2Sum p a b).2 ≠ a + b := by
  refine ⟨2, 1, 6, by norm_num, isBinaryFloat_one (p := 2) (by norm_num), ?_, ?_, by norm_num, ?_⟩
  · rw [isBinaryFloat_iff]
    exact Or.inr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  · have hb : binadeExponent (6 : ℝ) = 2 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    rw [binadeExponent_one, hb]; norm_num
  · have h7 : rnBinade 2 (1 + 6) = 8 := by
      have hexp : binadeExponent ((1 : ℝ) + 6) = 2 := by
        rw [binadeExponent_eq_iff (by norm_num)]; norm_num
      rw [rnBinade_of_ne_zero 2 (by norm_num), binadeUlp_of_ne_zero 2 (by norm_num), hexp]
      norm_num [roundEven_def]
    have hm2 : rnBinade 2 (6 - 8) = -2 := by
      have hfix := rnBinade_eq_self_of_isBinaryFloat (p := 2) (by norm_num)
        (isBinaryFloat_zpow_two (p := 2) (by norm_num) 1).neg
      norm_num at hfix ⊢
      exact hfix
    rw [fast2Sum_fst, fast2Sum_snd, h7, show (8 : ℝ) - 1 = 1 + 6 by norm_num, h7, hm2]
    norm_num

/-- Sharpness witness distinguishing `binadeExponent b ≤ binadeExponent a` from `|b| ≤ |a|`:
for `p = 2, a = 1, b = -3/2`, we have `|a| < |b|` yet `binadeExponent b ≤ binadeExponent a` and
`fast2Sum` is exact. -/
theorem exists_fast2Sum_exact_of_abs_lt :
    ∃ p : ℕ, ∃ a b : ℝ, 1 ≤ p ∧ IsBinaryFloat p a ∧ IsBinaryFloat p b ∧
      binadeExponent b ≤ binadeExponent a ∧ |a| < |b| ∧
      (fast2Sum p a b).1 + (fast2Sum p a b).2 = a + b := by
  have hb_grid : IsBinaryFloat 2 (-(3 / 2 : ℝ)) := by
    rw [isBinaryFloat_iff]
    exact Or.inr ⟨0, -3, by norm_num, by norm_num, by norm_num⟩
  have hb_exp : binadeExponent (-(3 / 2 : ℝ)) = 0 := by
    rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hexp_le : binadeExponent (-(3 / 2 : ℝ)) ≤ binadeExponent (1 : ℝ) := by
    rw [hb_exp, binadeExponent_one]
  refine ⟨2, 1, -(3 / 2 : ℝ), by norm_num, isBinaryFloat_one (p := 2) (by norm_num), hb_grid,
    hexp_le, by norm_num, ?_⟩
  exact (fast2Sum_exact_of_binadeExponent_le (p := 2) (by norm_num)
    (isBinaryFloat_one (p := 2) (by norm_num)) hb_grid (Or.inr (Or.inr hexp_le))).1

private lemma isBinaryFloat_sub_rnBinade_sub_core {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hba : binadeExponent b ≤ binadeExponent a) (hab0 : a + b ≠ 0) :
    IsBinaryFloat p (a - rnBinade p (rnBinade p (a + b) - b)) := by
  set s := rnBinade p (a + b)
  set pa := rnBinade p (s - b)
  set ea := binadeExponent a
  set es := binadeExponent (a + b)
  by_cases hsb0 : s - b = 0
  · rw [show pa = 0 by simp [pa, hsb0], sub_zero]; exact ha
  · have hes_le : es ≤ ea + 1 := binadeExponent_add_le_add_one ha0 hb0 hab0 hba
    rcases le_or_gt es ea with hes_le_ea | hes_gt_ea
    · have herr_sb : |(s - b) - a| ≤ (2 : ℝ) ^ (ea - (p : ℤ)) := by
        rw [show (s - b) - a = rnBinade p (a + b) - (a + b) by ring]
        exact le_trans (abs_rnBinade_sub_le_two_pow p hab0)
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      have ha_ge : (2 : ℝ) ^ ea ≤ |a| := zpow_binadeExponent_le_abs ha0
      have hsb_lo : (2 : ℝ) ^ (ea - 1) ≤ |s - b| := by
        have htri : |a| ≤ |s - b| + |(s - b) - a| := by
          calc |a| = |(s - b) - ((s - b) - a)| := by congr 1; ring
            _ ≤ |s - b| + |(s - b) - a| := abs_sub _ _
        have h1 : (2 : ℝ) ^ (ea - (p : ℤ)) ≤ (2 : ℝ) ^ (ea - 1) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h2 : (2 : ℝ) ^ (ea - 1) + (2 : ℝ) ^ (ea - 1) = (2 : ℝ) ^ ea := by
          rw [two_mul_zpow_two, sub_add_cancel]
        linarith
      have hsb_hi : |s - b| < (2 : ℝ) ^ (ea + 1) := by
        have ha_sub : |a| ≤ (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
          abs_le_sub_ulp_of_isBinaryFloat hp ha ha0
        have htri : |s - b| ≤ |a| + |(s - b) - a| := by
          calc |s - b| = |a + ((s - b) - a)| := by congr 1; ring
            _ ≤ |a| + |(s - b) - a| := abs_add_le _ _
        have hlt : (2 : ℝ) ^ (ea - (p : ℤ)) < (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        linarith
      have hesb_lo : ea - 1 ≤ binadeExponent (s - b) := by
        have hlt := lt_of_le_of_lt hsb_lo (abs_lt_zpow_binadeExponent_add_one hsb0)
        have : ea - 1 < binadeExponent (s - b) + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      have hesb_hi : binadeExponent (s - b) ≤ ea := by
        have hlt := lt_of_le_of_lt (zpow_binadeExponent_le_abs hsb0) hsb_hi
        have : binadeExponent (s - b) < ea + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      set esb := binadeExponent (s - b)
      have hpa_err : |pa - (s - b)| ≤ (2 : ℝ) ^ (esb - (p : ℤ)) :=
        abs_rnBinade_sub_le_two_pow p hsb0
      obtain ⟨kpa, hkpa⟩ := exists_int_mul_ulp_rnBinade p hsb0
      obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ hesb_hi)
      have hdiff : a - pa = ((ka - kpa : ℤ) : ℝ) * (2 : ℝ) ^ (esb + 1 - (p : ℤ)) := by
        rw [Int.cast_sub, sub_mul, ← hka, ← hkpa]
      have habs : |a - pa| ≤ (2 : ℝ) ^ (esb + 1) := by
        have htri : |a - pa| ≤ |pa - (s - b)| + |(s - b) - a| := by
          rw [show a - pa = -((pa - (s - b)) + ((s - b) - a)) by ring, abs_neg]
          exact abs_add_le _ _
        have h1 : (2 : ℝ) ^ (esb - (p : ℤ)) ≤ (2 : ℝ) ^ (esb + 1 - (p : ℤ)) / 2 := by
          rw [show esb + 1 - (p : ℤ) = (esb - (p : ℤ)) + 1 by ring, ← two_mul_zpow_two]; ring_nf
          exact le_rfl
        have h2 : (2 : ℝ) ^ (ea - (p : ℤ)) ≤ (2 : ℝ) ^ (esb + 1 - (p : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h3 : (2 : ℝ) ^ (esb + 1 - (p : ℤ)) / 2 + (2 : ℝ) ^ (esb + 1 - (p : ℤ)) ≤
            (2 : ℝ) ^ (esb + 1) := by
          have hu_le : (2 : ℝ) ^ (esb + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ esb :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2e : (2 : ℝ) ^ esb + (2 : ℝ) ^ esb = (2 : ℝ) ^ (esb + 1) := two_mul_zpow_two esb
          have hpos : (0 : ℝ) < (2 : ℝ) ^ esb := by positivity
          linarith
        linarith
      exact isBinaryFloat_of_int_mul_zpow_of_abs_le hp hdiff habs
    · have hes_eq : es = ea + 1 := by omega
      rcases eq_or_lt_of_le hp with rfl | hp2
      · have hm_a : |a| = (2 : ℝ) ^ ea := by
          obtain ⟨m, hlo, hhi, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat (by norm_num) ha ha0
          have hm1 : m.natAbs = 1 := by omega
          have hm_abs : |(m : ℝ)| = 1 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, hm1]; simp
          conv_lhs => rw [hm_eq, abs_mul, hm_abs, one_mul]
          simp [ea]
        have hm_b_le : |b| ≤ (2 : ℝ) ^ ea := by
          obtain ⟨m, hlo, hhi, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat (by norm_num) hb hb0
          have hm1 : m.natAbs = 1 := by omega
          have hm_abs : |(m : ℝ)| = 1 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, hm1]; simp
          have hpow : (2 : ℝ) ^ (binadeExponent b + 1 - (1 : ℕ)) ≤ (2 : ℝ) ^ ea :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          conv_lhs => rw [hm_eq, abs_mul, hm_abs, one_mul]
          rwa [abs_of_pos (by positivity)]
        have hab_ge : (2 : ℝ) ^ (ea + 1) ≤ |a + b| := by
          rw [← hes_eq]; exact zpow_binadeExponent_le_abs hab0
        have h2e : (2 : ℝ) ^ ea + (2 : ℝ) ^ ea = (2 : ℝ) ^ (ea + 1) := two_mul_zpow_two ea
        have hsum_abs : |a + b| = (2 : ℝ) ^ (ea + 1) := by
          linarith [abs_add_le a b]
        have hs_eq : s = a + b := by
          rcases abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ea + 1)) |>.mp hsum_abs with
            hpos | hneg
          · rw [show s = rnBinade 1 (a + b) by rfl, hpos]
            exact rnBinade_zpow_two (by norm_num) (ea + 1)
          · rw [show s = rnBinade 1 (a + b) by rfl, hneg, rnBinade_neg,
              rnBinade_zpow_two (by norm_num) (ea + 1)]
        rw [show pa = rnBinade 1 (s - b) by rfl, hs_eq, show a + b - b = a by ring,
          rnBinade_eq_self_of_isBinaryFloat (by norm_num) ha, sub_self]
        exact isBinaryFloat_zero 1
      · have herr_sb : |(s - b) - a| ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
          rw [show (s - b) - a = rnBinade p (a + b) - (a + b) by ring]
          have hhalf := abs_rnBinade_sub_le_two_pow p hab0
          rwa [show binadeExponent (a + b) = ea + 1 from hes_eq] at hhalf
        have ha_ge : (2 : ℝ) ^ ea ≤ |a| := zpow_binadeExponent_le_abs ha0
        have ha_sub : |a| ≤ (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
          abs_le_sub_ulp_of_isBinaryFloat hp ha ha0
        have hsb_hi : |s - b| ≤ (2 : ℝ) ^ (ea + 1) := by
          have htri : |s - b| ≤ |a| + |(s - b) - a| := by
            calc |s - b| = |a + ((s - b) - a)| := by congr 1; ring
              _ ≤ |a| + |(s - b) - a| := abs_add_le _ _
          linarith
        rcases hsb_hi.eq_or_lt with hsb_top | hsb_lt
        · have hsb_grid : IsBinaryFloat p (s - b) := by
            rcases abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ea + 1)) |>.mp hsb_top with
              hp' | hn'
            · rw [hp']; exact isBinaryFloat_zpow_two hp (ea + 1)
            · rw [hn']; exact (isBinaryFloat_zpow_two hp (ea + 1)).neg
          have hpa_eq : pa = s - b := rnBinade_eq_self_of_isBinaryFloat hp hsb_grid
          rw [hpa_eq, show a - (s - b) = b - (rnBinade p (a + b) - a) by dsimp [s]; ring]
          exact isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp ha hb (Or.inr (Or.inr hba))
        · have hsb_lo : (2 : ℝ) ^ (ea - 1) ≤ |s - b| := by
            have htri : |a| ≤ |s - b| + |(s - b) - a| := by
              calc |a| = |(s - b) - ((s - b) - a)| := by congr 1; ring
                _ ≤ |s - b| + |(s - b) - a| := abs_sub _ _
            have h1 : (2 : ℝ) ^ (ea + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (ea - 1) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            have h2 : (2 : ℝ) ^ (ea - 1) + (2 : ℝ) ^ (ea - 1) = (2 : ℝ) ^ ea := by
              rw [two_mul_zpow_two, sub_add_cancel]
            linarith
          have hesb_lo : ea - 1 ≤ binadeExponent (s - b) := by
            have hlt := lt_of_le_of_lt hsb_lo (abs_lt_zpow_binadeExponent_add_one hsb0)
            have : ea - 1 < binadeExponent (s - b) + 1 :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
            omega
          have hesb_hi : binadeExponent (s - b) ≤ ea := by
            have hlt := lt_of_le_of_lt (zpow_binadeExponent_le_abs hsb0) hsb_lt
            have : binadeExponent (s - b) < ea + 1 :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
            omega
          set esb := binadeExponent (s - b)
          have hpa_err : |pa - (s - b)| ≤ (2 : ℝ) ^ (esb - (p : ℤ)) :=
            abs_rnBinade_sub_le_two_pow p hsb0
          obtain ⟨kpa, hkpa⟩ := exists_int_mul_ulp_rnBinade p hsb0
          obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ hesb_hi)
          have hdiff : a - pa = ((ka - kpa : ℤ) : ℝ) * (2 : ℝ) ^ (esb + 1 - (p : ℤ)) := by
            rw [Int.cast_sub, sub_mul, ← hka, ← hkpa]
          have habs : |a - pa| ≤ (2 : ℝ) ^ (esb + 1) := by
            have htri : |a - pa| ≤ |pa - (s - b)| + |(s - b) - a| := by
              rw [show a - pa = -((pa - (s - b)) + ((s - b) - a)) by ring, abs_neg]
              exact abs_add_le _ _
            have h1 : (2 : ℝ) ^ (esb - (p : ℤ)) ≤ (2 : ℝ) ^ esb :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            have h2 : (2 : ℝ) ^ (ea + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ esb :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            have h3 : (2 : ℝ) ^ esb + (2 : ℝ) ^ esb = (2 : ℝ) ^ (esb + 1) := two_mul_zpow_two esb
            linarith
          exact isBinaryFloat_of_int_mul_zpow_of_abs_le hp hdiff habs

/-- **Knuth's TwoSum exactness theorem**: for every precision `1 ≤ p` and all binary floats `a, b`
(with no ordering hypothesis), `(s, t) = twoSum p a b` satisfies `s + t = a + b`, `t = a + b - s`,
and `IsBinaryFloat p t`. -/
theorem twoSum_exact {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoSum p a b).1 + (twoSum p a b).2 = a + b ∧
      (twoSum p a b).2 = a + b - (twoSum p a b).1 ∧
      IsBinaryFloat p (twoSum p a b).2 := by
  set s := rnBinade p (a + b)
  set pa := rnBinade p (s - b)
  set pb := rnBinade p (s - pa)
  set da := rnBinade p (a - pa)
  set db := rnBinade p (b - pb)
  have hs_grid : IsBinaryFloat p s := isBinaryFloat_rnBinade hp (a + b)
  by_cases ha0 : a = 0
  · subst ha0
    have ht : (twoSum p 0 b).2 = 0 := by rw [twoSum_zero_left_of_isBinaryFloat hp hb]
    rw [twoSum_fst, zero_add, rnBinade_eq_self_of_isBinaryFloat hp hb, ht]
    exact ⟨by ring, by ring, isBinaryFloat_zero p⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have ht : (twoSum p a 0).2 = 0 := by rw [twoSum_zero_right_of_isBinaryFloat hp ha]
      rw [twoSum_fst, add_zero, rnBinade_eq_self_of_isBinaryFloat hp ha, ht]
      exact ⟨by ring, by ring, isBinaryFloat_zero p⟩
    · by_cases hab0 : a + b = 0
      · have hb_eq : b = -a := by linarith
        have hs0 : s = 0 := by simp [s, hab0]
        have hpa : pa = a := by
          rw [show pa = rnBinade p (s - b) by rfl, hs0, hb_eq, zero_sub, neg_neg,
            rnBinade_eq_self_of_isBinaryFloat hp ha]
        have hpb : pb = b := by
          rw [show pb = rnBinade p (s - pa) by rfl, hs0, hpa, zero_sub, ← hb_eq,
            rnBinade_eq_self_of_isBinaryFloat hp hb]
        have hda : da = 0 := by simp [da, hpa]
        have hdb : db = 0 := by simp [db, hpb]
        have ht : (twoSum p a b).2 = 0 := by
          change rnBinade p (da + db) = 0
          simp [hda, hdb]
        rw [twoSum_fst, show rnBinade p (a + b) = s by rfl, hs0, ht, hab0]
        exact ⟨by ring, by ring, isBinaryFloat_zero p⟩
      · rcases le_or_gt (binadeExponent b) (binadeExponent a) with hba | hab_exp
        · have hrem_grid : IsBinaryFloat p (a + b - s) := by
            have h :=
              isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp ha hb (Or.inr (Or.inr hba))
            rwa [fastTwoSumErr_def,
              show b - (rnBinade p (a + b) - a) = a + b - s by dsimp [s]; ring] at h
          rcases le_or_gt (binadeExponent (a + b)) (binadeExponent b) with hsb | hbs
          · have hs_eq : s = a + b :=
              rnBinade_add_eq_self_of_exp_le hp ha hb hba hab0 hsb
            have hpa : pa = a := by
              rw [show pa = rnBinade p (s - b) by rfl, hs_eq, add_sub_cancel_right,
                rnBinade_eq_self_of_isBinaryFloat hp ha]
            have hpb : pb = b := by
              rw [show pb = rnBinade p (s - pa) by rfl, hs_eq, hpa, add_sub_cancel_left,
                rnBinade_eq_self_of_isBinaryFloat hp hb]
            have ht : (twoSum p a b).2 = 0 := by
              change rnBinade p (da + db) = 0
              simp [da, db, hpa, hpb]
            rw [twoSum_fst, show rnBinade p (a + b) = s by rfl, hs_eq, ht]
            exact ⟨by ring, by ring, isBinaryFloat_zero p⟩
          · have hexp_s : binadeExponent b < binadeExponent s :=
              lt_of_lt_of_le hbs (binadeExponent_le_binadeExponent_rnBinade hp hab0)
            have hfast_sb := fast2Sum_exact_of_binadeExponent_le hp hs_grid hb.neg
              (Or.inr (Or.inr (by simpa using hexp_s.le)))
            have hpb_eq : pb = s - pa := by
              have hspb_grid : IsBinaryFloat p (pa - s) := by
                have hexp_neg : binadeExponent (-b) ≤ binadeExponent s := by
                  simpa using hexp_s.le
                have h := isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le hp hs_grid hb.neg
                  (Or.inr (Or.inr hexp_neg))
                simpa [pa, sub_eq_add_neg] using h
              exact rnBinade_eq_self_of_isBinaryFloat hp (by simpa using hspb_grid.neg)
            have hdb_eq : db = b - pb := by
              have hdb_grid : IsBinaryFloat p (b - pb) := by
                rw [hpb_eq, show b - (s - pa) = -(s + (-b) - pa) by ring]
                have := hfast_sb.2.2
                rw [hfast_sb.2.1, fast2Sum_fst, show s + (-b) - rnBinade p (s + (-b)) =
                  s + (-b) - pa by rfl] at this
                exact this.neg
              exact rnBinade_eq_self_of_isBinaryFloat hp hdb_grid
            have hda_grid : IsBinaryFloat p (a - pa) :=
              isBinaryFloat_sub_rnBinade_sub_core hp ha hb ha0 hb0 hba hab0
            have hda_eq : da = a - pa := rnBinade_eq_self_of_isBinaryFloat hp hda_grid
            have hdsum : da + db = a + b - s := by rw [hda_eq, hdb_eq, hpb_eq]; ring
            have ht_eq : (twoSum p a b).2 = a + b - s := by
              change rnBinade p (da + db) = a + b - s
              rw [hdsum]
              exact rnBinade_eq_self_of_isBinaryFloat hp hrem_grid
            rw [twoSum_fst, show rnBinade p (a + b) = s by rfl, ht_eq]
            exact ⟨by ring, rfl, hrem_grid⟩
        · have hba_swap : binadeExponent a ≤ binadeExponent b := hab_exp.le
          have hrem_grid : IsBinaryFloat p (a + b - s) := by
            have h := isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp hb ha
              (Or.inr (Or.inr hba_swap))
            rwa [fastTwoSumErr_def,
              show a - (rnBinade p (b + a) - b) = a + b - s by dsimp [s]; ring] at h
          have hsb_grid : IsBinaryFloat p (s - b) := by
            have h := isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le hp hb ha
              (Or.inr (Or.inr hba_swap))
            simpa [s, add_comm] using h
          have hpa_eq : pa = s - b := rnBinade_eq_self_of_isBinaryFloat hp hsb_grid
          have hpb_eq : pb = b := by
            rw [show pb = rnBinade p (s - pa) by rfl, hpa_eq, show s - (s - b) = b by ring,
              rnBinade_eq_self_of_isBinaryFloat hp hb]
          have hdb_eq : db = 0 := by
            rw [show db = rnBinade p (b - pb) by rfl, hpb_eq, sub_self, rnBinade_zero]
          have hda_eq : da = a + b - s := by
            rw [show da = rnBinade p (a - pa) by rfl, hpa_eq, show a - (s - b) = a + b - s by ring]
            exact rnBinade_eq_self_of_isBinaryFloat hp hrem_grid
          have ht_eq : (twoSum p a b).2 = a + b - s := by
            change rnBinade p (da + db) = a + b - s
            rw [hda_eq, hdb_eq, add_zero]
            exact rnBinade_eq_self_of_isBinaryFloat hp hrem_grid
          rw [twoSum_fst, show rnBinade p (a + b) = s by rfl, ht_eq]
          exact ⟨by ring, rfl, hrem_grid⟩

/-- Commutativity of `twoSum` on binary floats for `1 ≤ p`: `twoSum p a b = twoSum p b a`. -/
theorem twoSum_comm {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    twoSum p a b = twoSum p b a := by
  have hab := twoSum_exact hp ha hb
  have hba := twoSum_exact hp hb ha
  ext
  · rw [twoSum_fst, twoSum_fst, add_comm]
  · rw [hab.2.1, hba.2.1, twoSum_fst, twoSum_fst, add_comm a b]

end ExactTransformations

/-! ### Standard-model Fast2Sum cancellation and Kahan compensated summation -/

section KahanSummation

/-- Standard relative-error model of `fast2Sum` with explicit elementary rounding perturbations
`δ₁, δ₂, δ₃`: `s = flAdd a b δ₁`, `z = flSub s a δ₂`, `t = flSub b z δ₃`. -/
@[expose] def fast2SumRound (a b δ₁ δ₂ δ₃ : ℝ) : ℝ × ℝ :=
  let s := flAdd a b δ₁
  let z := flSub s a δ₂
  (s, flSub b z δ₃)

theorem fast2SumRound_def (a b δ₁ δ₂ δ₃ : ℝ) :
    fast2SumRound a b δ₁ δ₂ δ₃ =
      (flAdd a b δ₁, flSub b (flSub (flAdd a b δ₁) a δ₂) δ₃) := by rfl

@[simp, grind =] theorem fast2SumRound_fst (a b δ₁ δ₂ δ₃ : ℝ) :
    (fast2SumRound a b δ₁ δ₂ δ₃).1 = flAdd a b δ₁ := by rfl

@[simp, grind =] theorem fast2SumRound_snd (a b δ₁ δ₂ δ₃ : ℝ) :
    (fast2SumRound a b δ₁ δ₂ δ₃).2 = flSub b (flSub (flAdd a b δ₁) a δ₂) δ₃ := by rfl

@[simp, grind =] theorem fast2SumRound_zero_pert (a b : ℝ) :
    fast2SumRound a b 0 0 0 = (a + b, 0) := by
  simp [fast2SumRound_def]

/-- **Goldberg's algebraic cancellation identity (Theorem 8)**: in `fast2SumRound`, the linear
`δ₁ * (a + b)` rounding error cancels completely in `s + t`, leaving
`(s + t) - (a + b) = -(b * δ₂ * (1 + δ₃) + (a + b) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃))`. -/
theorem fast2SumRound_sub_eq (a b δ₁ δ₂ δ₃ : ℝ) :
    (fast2SumRound a b δ₁ δ₂ δ₃).1 + (fast2SumRound a b δ₁ δ₂ δ₃).2 - (a + b) =
      -(b * δ₂ * (1 + δ₃) + (a + b) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)) := by
  rw [fast2SumRound_fst, fast2SumRound_snd, flAdd_def, flSub_def, flSub_def]
  ring

/-- **Goldberg's Lemma (Theorem 8 error bound)**: for `|δ₁|, |δ₂|, |δ₃| ≤ u` and `0 ≤ u`, the
first-order error in `(fast2SumRound a b δ₁ δ₂ δ₃).1 + (fast2SumRound a b δ₁ δ₂ δ₃).2` depends
only on `|b|` (not `|a|`):
`|(s + t) - (a + b)| ≤ u * |b| + ((2 + u) * |a| + (3 + u) * |b|) * u ^ 2`. -/
theorem abs_fast2SumRound_sub_le {a b δ₁ δ₂ δ₃ u : ℝ} (hu : 0 ≤ u)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) :
    |(fast2SumRound a b δ₁ δ₂ δ₃).1 + (fast2SumRound a b δ₁ δ₂ δ₃).2 - (a + b)| ≤
      u * |b| + ((2 + u) * |a| + (3 + u) * |b|) * u ^ 2 := by
  rw [fast2SumRound_sub_eq, abs_neg]
  have h13 : |1 + δ₃| ≤ 1 + u := by
    calc |1 + δ₃| ≤ |1| + |δ₃| := abs_add_le 1 δ₃
      _ = 1 + |δ₃| := by simp
      _ ≤ 1 + u := by linarith
  have h23 : |δ₂ + δ₃ + δ₂ * δ₃| ≤ 2 * u + u ^ 2 := by
    calc |δ₂ + δ₃ + δ₂ * δ₃| ≤ |δ₂ + δ₃| + |δ₂ * δ₃| := abs_add_le _ _
      _ ≤ |δ₂| + |δ₃| + |δ₂| * |δ₃| := by rw [abs_mul]; linarith [abs_add_le δ₂ δ₃]
      _ ≤ u + u + u * u := by
          have : |δ₂| * |δ₃| ≤ u * u := mul_le_mul h2 h3 (abs_nonneg δ₃) hu
          linarith
      _ = 2 * u + u ^ 2 := by ring
  have hterm1 : |b * δ₂ * (1 + δ₃)| ≤ |b| * u * (1 + u) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg b)) h13 (abs_nonneg _)
      (by positivity)
  have hterm2 : |(a + b) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)| ≤
      (|a| + |b|) * u * (2 * u + u ^ 2) := by
    rw [abs_mul, abs_mul]
    have hab : |a + b| * |δ₁| ≤ (|a| + |b|) * u :=
      mul_le_mul (abs_add_le a b) h1 (abs_nonneg δ₁) (by positivity)
    exact mul_le_mul hab h23 (abs_nonneg _) (by positivity)
  have halg : |b| * u * (1 + u) + (|a| + |b|) * u * (2 * u + u ^ 2) =
      u * |b| + ((2 + u) * |a| + (3 + u) * |b|) * u ^ 2 := by ring
  linarith [abs_add_le (b * δ₂ * (1 + δ₃)) ((a + b) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃))]

/-- Single step of Kahan compensated summation updating `(s, c)` with summand `x` via
`y = flAdd x c η` and `(s', c') = fast2SumRound s y δ₁ δ₂ δ₃`. -/
@[expose] def kahanSumStep (sc : ℝ × ℝ) (x η δ₁ δ₂ δ₃ : ℝ) : ℝ × ℝ :=
  fast2SumRound sc.1 (flAdd x sc.2 η) δ₁ δ₂ δ₃

theorem kahanSumStep_def (sc : ℝ × ℝ) (x η δ₁ δ₂ δ₃ : ℝ) :
    kahanSumStep sc x η δ₁ δ₂ δ₃ = fast2SumRound sc.1 (flAdd x sc.2 η) δ₁ δ₂ δ₃ := by rfl

/-- Recursive Kahan compensated summation of `x : Fin n → ℝ` with rounding schedules
`η, δ₁, δ₂, δ₃ : Fin n → ℝ`, returning `(s, c)`. -/
@[expose] def kahanSum : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → ℝ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _, _, _, _, _ => (0, 0)
  | _ + 1, x, η, δ₁, δ₂, δ₃ =>
      kahanSumStep
        (kahanSum (Fin.init x) (Fin.init η) (Fin.init δ₁) (Fin.init δ₂) (Fin.init δ₃))
        (x (Fin.last _)) (η (Fin.last _)) (δ₁ (Fin.last _)) (δ₂ (Fin.last _)) (δ₃ (Fin.last _))

@[simp, grind =] theorem kahanSum_zero (x η δ₁ δ₂ δ₃ : Fin 0 → ℝ) :
    kahanSum x η δ₁ δ₂ δ₃ = (0, 0) := by rfl

@[simp, grind =] theorem kahanSum_succ {n : ℕ} (x η δ₁ δ₂ δ₃ : Fin (n + 1) → ℝ) :
    kahanSum x η δ₁ δ₂ δ₃ =
      kahanSumStep
        (kahanSum (Fin.init x) (Fin.init η) (Fin.init δ₁) (Fin.init δ₂) (Fin.init δ₃))
        (x (Fin.last _)) (η (Fin.last _)) (δ₁ (Fin.last _)) (δ₂ (Fin.last _)) (δ₃ (Fin.last _)) :=
  by rfl

@[simp, grind =] theorem kahanSum_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    kahanSum x 0 0 0 0 = (∑ i : Fin n, x i, 0)
  | 0, _ => by simp
  | n + 1, x => by
    rw [kahanSum_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by ext i; rfl
    rw [hinit, kahanSum_zero_pert (Fin.init x)]
    simp [kahanSumStep_def, Fin.init]

private lemma kahanSumStep_invariant {s c S A : ℝ} (x : ℝ) {η δ₁ δ₂ δ₃ u : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u ≤ 1 / 2)
    (hη : |η| ≤ u) (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u)
    (hA_nn : 0 ≤ A) (hS_le : |S| ≤ A) (hk0 : k = 0 → A = 0)
    (hE_prev : |s + c - S| ≤ (2 * u + 96 * (k : ℝ) * u ^ 2) * A)
    (hC_prev : |c| ≤ 28 * u * A) :
    let sc' := kahanSumStep (s, c) x η δ₁ δ₂ δ₃
    |sc'.1 + sc'.2 - (S + x)| ≤ (2 * u + 96 * ((k + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) ∧
      |sc'.2| ≤ 28 * u * (A + |x|) := by
  dsimp only
  set sc' := kahanSumStep (s, c) x η δ₁ δ₂ δ₃
  set y := flAdd x c η
  set err := s + c - S
  have h1η : |1 + η| ≤ 1 + u := by
    calc |1 + η| ≤ |1| + |η| := abs_add_le 1 η
      _ = 1 + |η| := by simp
      _ ≤ 1 + u := by linarith
  have h12 : |1 + δ₂| ≤ 1 + u := by
    calc |1 + δ₂| ≤ |1| + |δ₂| := abs_add_le 1 δ₂
      _ = 1 + |δ₂| := by simp
      _ ≤ 1 + u := by linarith
  have h13 : |1 + δ₃| ≤ 1 + u := by
    calc |1 + δ₃| ≤ |1| + |δ₃| := abs_add_le 1 δ₃
      _ = 1 + |δ₃| := by simp
      _ ≤ 1 + u := by linarith
  have h23 : |δ₂ + δ₃ + δ₂ * δ₃| ≤ (2 + u) * u := by
    calc |δ₂ + δ₃ + δ₂ * δ₃| ≤ |δ₂ + δ₃| + |δ₂ * δ₃| := abs_add_le _ _
      _ ≤ |δ₂| + |δ₃| + |δ₂| * |δ₃| := by rw [abs_mul]; linarith [abs_add_le δ₂ δ₃]
      _ ≤ u + u + u * u := by
          have := mul_le_mul h2 h3 (abs_nonneg δ₃) hu
          linarith
      _ = (2 + u) * u := by ring
  have hη23 : |η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃| ≤ (2 + u) * u ^ 2 := by
    calc |η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃|
        ≤ |η * δ₂ + δ₂ * δ₃| + |η * δ₂ * δ₃| := abs_add_le _ _
      _ ≤ |η * δ₂| + |δ₂ * δ₃| + |η * δ₂ * δ₃| := by linarith [abs_add_le (η * δ₂) (δ₂ * δ₃)]
      _ = |η| * |δ₂| + |δ₂| * |δ₃| + |η| * |δ₂| * |δ₃| := by simp only [abs_mul]
      _ ≤ u * u + u * u + u * u * u := by
          have h12' := mul_le_mul hη h2 (abs_nonneg δ₂) hu
          have h23' := mul_le_mul h2 h3 (abs_nonneg δ₃) hu
          have h123' := mul_le_mul h12' h3 (abs_nonneg δ₃) (mul_nonneg hu hu)
          linarith
      _ = (2 + u) * u ^ 2 := by ring
  have hy_bound : |y| ≤ (1 + u) * (|x| + |c|) := by
    have hy_mul : |y| = |x + c| * |1 + η| := by dsimp [y]; rw [flAdd_def, abs_mul]
    rw [hy_mul, mul_comm (1 + u)]
    exact mul_le_mul (abs_add_le x c) h1η (abs_nonneg _) (by positivity)
  have hsy_eq : s + y = S + x + err + (x + c) * η := by
    dsimp [y, err]; rw [flAdd_def]; ring
  have hsy_bound : |s + y| ≤ (A + |x|) + |err| + u * (|x| + |c|) := by
    have htri : |s + y| ≤ |S + x| + |err| + |(x + c) * η| := by
      rw [hsy_eq]
      calc |S + x + err + (x + c) * η|
          ≤ |S + x + err| + |(x + c) * η| := abs_add_le _ _
        _ ≤ |S + x| + |err| + |(x + c) * η| := by linarith [abs_add_le (S + x) err]
    have hSx : |S + x| ≤ A + |x| := le_trans (abs_add_le S x) (by linarith)
    have hxc : |(x + c) * η| ≤ u * (|x| + |c|) := by
      rw [abs_mul, mul_comm]; exact mul_le_mul hη (abs_add_le x c) (abs_nonneg _) hu
    linarith
  have herr_id : sc'.1 + sc'.2 - (S + x) =
      err + x * (η - δ₂) + c * (η - δ₂) -
        (x + c) * (η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃) -
        (s + y) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃) := by
    dsimp [sc', kahanSumStep, fast2SumRound, y]
    rw [flAdd_def, flAdd_def, flSub_def, flSub_def]
    dsimp [err]
    ring
  have hc_id : sc'.2 = (-(s + y) * δ₁ * (1 + δ₂) - y * δ₂) * (1 + δ₃) := by
    dsimp [sc', kahanSumStep, fast2SumRound, y]
    simp only [flAdd_def, flSub_def]
    ring
  have hc_bound_raw : |sc'.2| ≤ u * (1 + u) * ((1 + u) * |s + y| + |y|) := by
    have hcore : |-(s + y) * δ₁ * (1 + δ₂) - y * δ₂| ≤ u * ((1 + u) * |s + y| + |y|) := by
      calc |-(s + y) * δ₁ * (1 + δ₂) - y * δ₂|
          ≤ |-(s + y) * δ₁ * (1 + δ₂)| + |y * δ₂| := abs_sub _ _
        _ = |s + y| * |δ₁| * |1 + δ₂| + |y| * |δ₂| := by simp only [abs_mul, abs_neg]
        _ ≤ |s + y| * u * (1 + u) + |y| * u := by
            have ha1 : |s + y| * |δ₁| * |1 + δ₂| ≤ |s + y| * u * (1 + u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h12
                (abs_nonneg _) (by positivity)
            have ha2 : |y| * |δ₂| ≤ |y| * u :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            linarith
        _ = u * ((1 + u) * |s + y| + |y|) := by ring
    have hprod : |sc'.2| ≤ u * ((1 + u) * |s + y| + |y|) * (1 + u) := by
      rw [hc_id, abs_mul]
      exact mul_le_mul hcore h13 (abs_nonneg _) (by positivity)
    linarith
  have herr_bound_raw : |sc'.1 + sc'.2 - (S + x)| ≤
      |err| + 2 * u * |x| + 2 * u * |c| + (|x| + |c|) * ((2 + u) * u ^ 2) +
        |s + y| * u * ((2 + u) * u) := by
    have hηd2 : |η - δ₂| ≤ 2 * u := by
      calc |η - δ₂| ≤ |η| + |δ₂| := abs_sub η δ₂
        _ ≤ u + u := add_le_add hη h2
        _ = 2 * u := by ring
    have ht1 : |err + x * (η - δ₂) + c * (η - δ₂)| ≤ |err| + 2 * u * |x| + 2 * u * |c| := by
      calc |err + x * (η - δ₂) + c * (η - δ₂)|
          ≤ |err + x * (η - δ₂)| + |c * (η - δ₂)| := abs_add_le _ _
        _ ≤ |err| + |x * (η - δ₂)| + |c * (η - δ₂)| := by
            linarith [abs_add_le err (x * (η - δ₂))]
        _ = |err| + |x| * |η - δ₂| + |c| * |η - δ₂| := by simp only [abs_mul]
        _ ≤ |err| + |x| * (2 * u) + |c| * (2 * u) := by
            have hx_t := mul_le_mul_of_nonneg_left hηd2 (abs_nonneg x)
            have hc_t := mul_le_mul_of_nonneg_left hηd2 (abs_nonneg c)
            linarith
        _ = |err| + 2 * u * |x| + 2 * u * |c| := by ring
    have ht2 : |(x + c) * (η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃)| ≤
        (|x| + |c|) * ((2 + u) * u ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (abs_add_le x c) hη23 (abs_nonneg _) (by positivity)
    have ht3 : |(s + y) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)| ≤ |s + y| * u * ((2 + u) * u) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h23
        (abs_nonneg _) (by positivity)
    have htri : |sc'.1 + sc'.2 - (S + x)| ≤
        |err + x * (η - δ₂) + c * (η - δ₂)| +
          |(x + c) * (η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃)| +
          |(s + y) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)| := by
      rw [herr_id]
      set T1 := err + x * (η - δ₂) + c * (η - δ₂)
      set T2 := (x + c) * (η * δ₂ + δ₂ * δ₃ + η * δ₂ * δ₃)
      set T3 := (s + y) * δ₁ * (δ₂ + δ₃ + δ₂ * δ₃)
      calc |T1 - T2 - T3| ≤ |T1 - T2| + |T3| := abs_sub _ _
        _ ≤ |T1| + |T2| + |T3| := by linarith [abs_sub T1 T2]
    linarith
  cases k with
  | zero =>
    have hu_half : u ≤ 1 / 2 := by simpa using hku
    have hA0 : A = 0 := hk0 rfl
    have herr0 : err = 0 := by
      have : |err| ≤ 0 := by simpa [err, hA0] using hE_prev
      exact abs_nonpos_iff.mp this
    have hc0 : c = 0 := by
      have : |c| ≤ 0 := by simpa [hA0] using hC_prev
      exact abs_nonpos_iff.mp this
    have hsy_0 : |s + y| ≤ (1 + u) * |x| := by
      have := hsy_bound
      rw [hA0, herr0, hc0, abs_zero] at this
      linarith
    have hy_0 : |y| ≤ (1 + u) * |x| := by
      have := hy_bound
      rw [hc0, abs_zero, add_zero] at this
      exact this
    constructor
    · have hstep1 : |sc'.1 + sc'.2 - (S + x)| ≤
          (2 * u + ((2 + u) + (1 + u) * (2 + u)) * u ^ 2) * |x| := by
        have hraw := herr_bound_raw
        simp only [herr0, hc0, abs_zero, zero_add, add_zero, mul_zero] at hraw
        have hsy_mul : |s + y| * u * ((2 + u) * u) ≤
            ((1 + u) * |x|) * u * ((2 + u) * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsy_0 hu) (by positivity)
        have hlin : |sc'.1 + sc'.2 - (S + x)| ≤
            2 * u * |x| + |x| * ((2 + u) * u ^ 2) + (1 + u) * |x| * u * ((2 + u) * u) :=
          le_trans hraw (by linarith)
        have heq : 2 * u * |x| + |x| * ((2 + u) * u ^ 2) + (1 + u) * |x| * u * ((2 + u) * u) =
            (2 * u + ((2 + u) + (1 + u) * (2 + u)) * u ^ 2) * |x| := by ring
        linarith
      have hcoeff : 2 * u + ((2 + u) + (1 + u) * (2 + u)) * u ^ 2 ≤ 2 * u + 96 * u ^ 2 := by
        have hmul1 : (1 + u) * (2 + u) ≤ (3 / 2) * (5 / 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        have hx1 : (2 + u) + (1 + u) * (2 + u) ≤ 96 := by linarith
        have := mul_le_mul_of_nonneg_right hx1 (sq_nonneg u)
        linarith
      have hnn : 0 ≤ 2 * u + 96 * ((0 + 1 : ℕ) : ℝ) * u ^ 2 := by positivity
      calc |sc'.1 + sc'.2 - (S + x)|
          ≤ (2 * u + ((2 + u) + (1 + u) * (2 + u)) * u ^ 2) * |x| := hstep1
        _ ≤ (2 * u + 96 * u ^ 2) * |x| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg x)
        _ = (2 * u + 96 * ((0 + 1 : ℕ) : ℝ) * u ^ 2) * |x| := by norm_num
        _ ≤ (2 * u + 96 * ((0 + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) :=
            mul_le_mul_of_nonneg_left (by linarith) hnn
    · have hsum_sy : (1 + u) * |s + y| + |y| ≤ ((1 + u) * (1 + u) + (1 + u)) * |x| := by
        have hm := mul_le_mul_of_nonneg_left hsy_0 (by positivity : 0 ≤ 1 + u)
        linarith
      have hcb : |sc'.2| ≤ u * (1 + u) * (((1 + u) * (1 + u) + (1 + u)) * |x|) :=
        le_trans hc_bound_raw (mul_le_mul_of_nonneg_left hsum_sy (by positivity))
      have hfac : (1 + u) * ((1 + u) * (1 + u) + (1 + u)) ≤ 28 := by
        have hm1 : (1 + u) * (1 + u) ≤ (3 / 2) * (3 / 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        have hm2 : (1 + u) * ((1 + u) * (1 + u) + (1 + u)) ≤
            (3 / 2) * ((3 / 2) * (3 / 2) + 3 / 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        linarith
      have hcb' : |sc'.2| ≤ u * ((1 + u) * ((1 + u) * (1 + u) + (1 + u)) * |x|) := by
        have heq : u * (1 + u) * (((1 + u) * (1 + u) + (1 + u)) * |x|) =
            u * ((1 + u) * ((1 + u) * (1 + u) + (1 + u)) * |x|) := by ring
        linarith
      calc |sc'.2| ≤ u * ((1 + u) * ((1 + u) * (1 + u) + (1 + u)) * |x|) := hcb'
        _ ≤ u * (28 * |x|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfac (abs_nonneg x)) hu
        _ = 28 * u * |x| := by ring
        _ ≤ 28 * u * (A + |x|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  | succ m =>
    have hk_ge2 : (2 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ m + 1 + 1)
    have hu_quarter : u ≤ 1 / 4 := by
      have : 2 * u ≤ ((m + 1 + 1 : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hk_ge2 hu
      linarith
    have hku_prev : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 2 - u := by
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hku; linarith
    have hek_bound : 2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2 ≤ 13 / 2 := by
      have h1' : 2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2 =
          2 * u + 96 * (((m + 1 : ℕ) : ℝ) * u) * u := by ring
      have h2' : 96 * (((m + 1 : ℕ) : ℝ) * u) * u ≤ 96 * (1 / 2 - u) * u := by
        have hm := mul_le_mul_of_nonneg_left hku_prev (by norm_num : (0 : ℝ) ≤ 96)
        exact mul_le_mul_of_nonneg_right hm hu
      have h3' : 13 / 2 - (2 * u + 96 * (1 / 2 - u) * u) = (1 / 4 - u) * (26 - 96 * u) := by ring
      have h4' : 0 ≤ (1 / 4 - u) * (26 - 96 * u) := mul_nonneg (by linarith) (by linarith)
      linarith
    set ek := 2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2
    have hek_nn : 0 ≤ ek := by positivity
    have hA1 : A ≤ A + |x| := by linarith [abs_nonneg x]
    have hE_A1 : |err| ≤ ek * (A + |x|) :=
      le_trans hE_prev (mul_le_mul_of_nonneg_left hA1 hek_nn)
    have hC_A1 : |c| ≤ 28 * u * (A + |x|) :=
      le_trans hC_prev (mul_le_mul_of_nonneg_left hA1 (by positivity))
    have hxc_A1 : |x| + |c| ≤ (1 + 28 * u) * (A + |x|) := by linarith
    have hsy_A1 : |s + y| ≤ (1 + ek + u * (1 + 28 * u)) * (A + |x|) := by
      have huxc : u * (|x| + |c|) ≤ u * ((1 + 28 * u) * (A + |x|)) :=
        mul_le_mul_of_nonneg_left hxc_A1 hu
      linarith
    have hy_A1 : |y| ≤ (1 + u) * (1 + 28 * u) * (A + |x|) := by
      calc |y| ≤ (1 + u) * (|x| + |c|) := hy_bound
        _ ≤ (1 + u) * ((1 + 28 * u) * (A + |x|)) := mul_le_mul_of_nonneg_left hxc_A1 (by positivity)
        _ = (1 + u) * (1 + 28 * u) * (A + |x|) := by ring
    constructor
    · have h2uc : 2 * u * |c| ≤ 56 * u ^ 2 * (A + |x|) := by
        have := mul_le_mul_of_nonneg_left hC_A1 (by positivity : 0 ≤ 2 * u)
        linarith
      have hxc_rem : (|x| + |c|) * ((2 + u) * u ^ 2) ≤
          (1 + 28 * u) * (2 + u) * u ^ 2 * (A + |x|) := by
        have := mul_le_mul_of_nonneg_right hxc_A1 (by positivity : 0 ≤ (2 + u) * u ^ 2)
        linarith
      have hsy_rem : |s + y| * u * ((2 + u) * u) ≤
          (1 + ek + u * (1 + 28 * u)) * (2 + u) * u ^ 2 * (A + |x|) := by
        have h1' : |s + y| * u ≤ (1 + ek + u * (1 + 28 * u)) * (A + |x|) * u :=
          mul_le_mul_of_nonneg_right hsy_A1 hu
        have h2' := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ (2 + u) * u)
        linarith
      have hE_split : |err| + 2 * u * |x| ≤
          (2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) := by
        have h1' : |err| ≤ 2 * u * A + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2 * A := by
          change |err| ≤ ek * A at hE_prev
          dsimp [ek] at hE_prev
          linarith
        have h2' : 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2 * A ≤
            96 * ((m + 1 : ℕ) : ℝ) * u ^ 2 * (A + |x|) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
        linarith
      have hcoeff96 : 56 + (1 + 28 * u) * (2 + u) +
          (1 + ek + u * (1 + 28 * u)) * (2 + u) ≤ 96 := by
        have h28u : 1 + 28 * u ≤ 8 := by linarith
        have h2u : 2 + u ≤ 9 / 4 := by linarith
        have hu28 : u * (1 + 28 * u) ≤ (1 / 4) * 8 :=
          mul_le_mul hu_quarter h28u (by positivity) (by norm_num)
        have hsy_c : 1 + ek + u * (1 + 28 * u) ≤ 19 / 2 := by linarith
        have hm1 : (1 + 28 * u) * (2 + u) ≤ 8 * (9 / 4) :=
          mul_le_mul h28u h2u (by positivity) (by norm_num)
        have hm2 : (1 + ek + u * (1 + 28 * u)) * (2 + u) ≤ (19 / 2) * (9 / 4) :=
          mul_le_mul hsy_c h2u (by positivity) (by norm_num)
        linarith
      have hrem_tot : (56 + (1 + 28 * u) * (2 + u) +
          (1 + ek + u * (1 + 28 * u)) * (2 + u)) * u ^ 2 * (A + |x|) ≤
          96 * u ^ 2 * (A + |x|) := by
        have hnn : 0 ≤ u ^ 2 * (A + |x|) := by positivity
        calc (56 + (1 + 28 * u) * (2 + u) +
              (1 + ek + u * (1 + 28 * u)) * (2 + u)) * u ^ 2 * (A + |x|)
            = (56 + (1 + 28 * u) * (2 + u) +
              (1 + ek + u * (1 + 28 * u)) * (2 + u)) * (u ^ 2 * (A + |x|)) := by ring
          _ ≤ 96 * (u ^ 2 * (A + |x|)) := mul_le_mul_of_nonneg_right hcoeff96 hnn
          _ = 96 * u ^ 2 * (A + |x|) := by ring
      have hstep : |sc'.1 + sc'.2 - (S + x)| ≤
          (2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) + 96 * u ^ 2 * (A + |x|) := by
        linarith
      have hcast : (2 * u + 96 * ((m + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) +
          96 * u ^ 2 * (A + |x|) =
          (2 * u + 96 * ((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) * (A + |x|) := by
        push_cast; ring
      linarith
    · have hsum_sy : (1 + u) * |s + y| + |y| ≤
          ((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|) := by
        have hm := mul_le_mul_of_nonneg_left hsy_A1 (by positivity : 0 ≤ 1 + u)
        linarith
      have hcb : |sc'.2| ≤ u * (1 + u) *
          (((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|)) :=
        le_trans hc_bound_raw (mul_le_mul_of_nonneg_left hsum_sy (by positivity))
      have hfac : (1 + u) *
          ((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) ≤ 28 := by
        have h1u : 1 + u ≤ 5 / 4 := by linarith
        have h28u : 1 + 28 * u ≤ 8 := by linarith
        have hu28 : u * (1 + 28 * u) ≤ (1 / 4) * 8 :=
          mul_le_mul hu_quarter h28u (by positivity) (by norm_num)
        have h1u28 : (1 + u) * (1 + 28 * u) ≤ (5 / 4) * 8 :=
          mul_le_mul h1u h28u (by positivity) (by norm_num)
        have hsy_c : 1 + ek + u * (1 + 28 * u) ≤ 19 / 2 := by linarith
        have h1usy : (1 + u) * (1 + ek + u * (1 + 28 * u)) ≤ (5 / 4) * (19 / 2) :=
          mul_le_mul h1u hsy_c (by positivity) (by norm_num)
        have hm : (1 + u) * ((1 + u) * (1 + ek + u * (1 + 28 * u)) +
            (1 + u) * (1 + 28 * u)) ≤ (5 / 4) * ((5 / 4) * (19 / 2) + (5 / 4) * 8) :=
          mul_le_mul h1u (by linarith) (by positivity) (by norm_num)
        linarith
      have hA_nn' : 0 ≤ A + |x| := by linarith [abs_nonneg x]
      have hcb' : |sc'.2| ≤ u * ((1 + u) *
          ((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|)) := by
        have heq : u * (1 + u) *
            (((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|)) =
            u * ((1 + u) *
              ((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|)) := by
          ring
        linarith
      calc |sc'.2| ≤ u * ((1 + u) *
              ((1 + u) * (1 + ek + u * (1 + 28 * u)) + (1 + u) * (1 + 28 * u)) * (A + |x|)) := hcb'
        _ ≤ u * (28 * (A + |x|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac hA_nn') hu
        _ = 28 * u * (A + |x|) := by ring

private theorem kahanSum_invariant : ∀ {n : ℕ} (x η δ₁ δ₂ δ₃ : Fin n → ℝ) {u : ℝ},
    0 ≤ u → (n : ℝ) * u ≤ 1 / 2 →
    (∀ i, |η i| ≤ u) → (∀ i, |δ₁ i| ≤ u) → (∀ i, |δ₂ i| ≤ u) → (∀ i, |δ₃ i| ≤ u) →
    |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin n, x i| ≤
      (2 * u + 96 * (n : ℝ) * u ^ 2) * ∑ i : Fin n, |x i| ∧
      |(kahanSum x η δ₁ δ₂ δ₃).2| ≤ 28 * u * ∑ i : Fin n, |x i|
  | 0, x, η, δ₁, δ₂, δ₃, u, _, _, _, _, _, _ => by simp
  | k + 1, x, η, δ₁, δ₂, δ₃, u, hu, hnu, hη, h1, h2, h3 => by
    have hku_prev : (k : ℝ) * u ≤ 1 / 2 := by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact le_trans (mul_le_mul_of_nonneg_right hle hu) hnu
    have ih := kahanSum_invariant (Fin.init x) (Fin.init η) (Fin.init δ₁) (Fin.init δ₂)
      (Fin.init δ₃) hu hku_prev (fun i ↦ hη i.castSucc) (fun i ↦ h1 i.castSucc)
      (fun i ↦ h2 i.castSucc) (fun i ↦ h3 i.castSucc)
    have hS_eq : ∑ i : Fin k, Fin.init x i = ∑ i : Fin k, x i.castSucc := rfl
    have hA_eq : ∑ i : Fin k, |Fin.init x i| = ∑ i : Fin k, |x i.castSucc| := rfl
    rw [hS_eq, hA_eq] at ih
    have hk0_A : k = 0 → ∑ i : Fin k, |x i.castSucc| = 0 := by
      rintro rfl; simp
    have hstep := kahanSumStep_invariant (x (Fin.last k)) hu hnu (hη (Fin.last k))
      (h1 (Fin.last k)) (h2 (Fin.last k)) (h3 (Fin.last k))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hk0_A ih.1 ih.2
    rw [kahanSum_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact hstep

/-- **Goldberg's Kahan summation forward error bound (Theorem 8)**: under `0 ≤ u` and
`(n : ℝ) * u ≤ 1 / 2`, if all rounding perturbations have magnitude at most `u`, the compensated
accumulator `s + c` satisfies `|(s + c) - ∑ x_i| ≤ (2 * u + 96 * n * u ^ 2) * ∑ |x_i|`,
with first-order coefficient `2 * u` independent of `n`. -/
theorem abs_kahanSum_fst_add_snd_sub_sum_le {n : ℕ} (x η δ₁ δ₂ δ₃ : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hη : ∀ i, |η i| ≤ u) (h1 : ∀ i, |δ₁ i| ≤ u) (h2 : ∀ i, |δ₂ i| ≤ u) (h3 : ∀ i, |δ₃ i| ≤ u) :
    |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin n, x i| ≤
      (2 * u + 96 * (n : ℝ) * u ^ 2) * ∑ i : Fin n, |x i| :=
  (kahanSum_invariant x η δ₁ δ₂ δ₃ hu hnu hη h1 h2 h3).1

/-- Bound on the Kahan compensation term: `|(kahanSum x η δ₁ δ₂ δ₃).2| ≤ 28 * u * ∑ |x_i|`
whenever `0 ≤ u` and `(n : ℝ) * u ≤ 1 / 2`. -/
theorem abs_kahanSum_snd_le {n : ℕ} (x η δ₁ δ₂ δ₃ : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hη : ∀ i, |η i| ≤ u) (h1 : ∀ i, |δ₁ i| ≤ u) (h2 : ∀ i, |δ₂ i| ≤ u) (h3 : ∀ i, |δ₃ i| ≤ u) :
    |(kahanSum x η δ₁ δ₂ δ₃).2| ≤ 28 * u * ∑ i : Fin n, |x i| :=
  (kahanSum_invariant x η δ₁ δ₂ δ₃ hu hnu hη h1 h2 h3).2

/-- Forward error bound for the primary Kahan sum `(kahanSum x η δ₁ δ₂ δ₃).1` alone:
`|s - ∑ x_i| ≤ (30 * u + 96 * n * u ^ 2) * ∑ |x_i|` under `0 ≤ u` and `(n : ℝ) * u ≤ 1 / 2`. -/
theorem abs_kahanSum_fst_sub_sum_le {n : ℕ} (x η δ₁ δ₂ δ₃ : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hη : ∀ i, |η i| ≤ u) (h1 : ∀ i, |δ₁ i| ≤ u) (h2 : ∀ i, |δ₂ i| ≤ u) (h3 : ∀ i, |δ₃ i| ≤ u) :
    |(kahanSum x η δ₁ δ₂ δ₃).1 - ∑ i : Fin n, x i| ≤
      (30 * u + 96 * (n : ℝ) * u ^ 2) * ∑ i : Fin n, |x i| := by
  have inv := kahanSum_invariant x η δ₁ δ₂ δ₃ hu hnu hη h1 h2 h3
  have htri : |(kahanSum x η δ₁ δ₂ δ₃).1 - ∑ i : Fin n, x i| ≤
      |(kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin n, x i| +
        |(kahanSum x η δ₁ δ₂ δ₃).2| := by
    rw [show (kahanSum x η δ₁ δ₂ δ₃).1 - ∑ i : Fin n, x i =
        ((kahanSum x η δ₁ δ₂ δ₃).1 + (kahanSum x η δ₁ δ₂ δ₃).2 - ∑ i : Fin n, x i) -
          (kahanSum x η δ₁ δ₂ δ₃).2 by ring]
    exact abs_sub _ _
  linarith [inv.1, inv.2]

end KahanSummation

end FloatingPoint
