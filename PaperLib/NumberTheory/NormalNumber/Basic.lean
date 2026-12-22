/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NormalNumber.Cylinders

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simple Normality, Base-`r` Normality, Word Frequencies, and Normality Criteria

This module builds on `PaperLib.NumberTheory.NormalNumber.Cylinders` to formalize asymptotic
digit and finite-word occurrence frequencies in positional base-`r` expansions on `ℝ`:

1. **Digit and finite-word counts (`Real`)**: `Real.digitCount` counts post-radix occurrences of
   a digit `b : ℕ` among the first `N` greedy base-`r` digits of `Int.fract α`, and
   `Real.wordCount` counts occurrences of a length-`n` word `w : Fin n → Fin r` starting before
   horizon `N`, bridging directly to `Real.digits` whenever `[NeZero r]`.
2. **Normality predicates (`Real`)**: `Real.IsSimplyNormal`, `Real.IsNormalInBase`, and
   `Real.IsAbsolutelyNormal`.
3. **Structural invariance and bounded-shift reduction (`Real`)**: invariance of simple normality
   and base-`r` normality under integer translation, base-power scaling `α ↦ r ^ k * α`,
   negation, and absolute value, non-normality of terminating expansions and `r`-adic rationals,
   and bounded-shift characterization `0 ≤ m < n`.
4. **Word equidistribution (`Real`)**: `Real.IsNormalInBase.tendsto_wordCount_div` proves that
   normality in base `r > 1` implies asymptotic frequency `1 / r ^ n` for every word
   `w : Fin n → Fin r`.
5. **Rational obstruction and separation witnesses (`Real`, `Rat`)**: no rational number is
   normal in any base `r > 1`, while `1 / 3` is simply normal in base `2` yet fails simple
   normality in bases `4` and `10` (and hence is not normal in base `2`).
6. **Piatetski-Shapiro and Pillai normality criteria (`Real`)**: Piatetski-Shapiro's upper-density
   criterion (`Real.piatetskiShapiro_isNormalInBase`), finite-word equidistribution equivalence
   (`Real.isNormalInBase_iff_wordCount`), and Pillai's unshifted power-base criterion
   (`Real.isNormalInBase_iff_forall_isSimplyNormal_pow`).

## Main declarations

* `Real.digitCount`, `Real.wordCount`, `Real.digitCount_eq_card_digits`,
  `Real.wordCount_eq_card_digits`.
* `Real.IsSimplyNormal`, `Real.IsNormalInBase`, `Real.IsAbsolutelyNormal`.
* `Real.isSimplyNormal_add_intCast_iff`, `Real.isNormalInBase_add_intCast_iff`,
  `Real.isSimplyNormal_pow_mul_iff`, `Real.isNormalInBase_pow_mul_iff`,
  `Real.not_isSimplyNormal_of_isTerminatingDigits`, `Real.not_isSimplyNormal_intCast_div_pow`,
  `Real.isSimplyNormal_neg_iff`, `Real.isNormalInBase_neg_iff`, `Real.isSimplyNormal_abs_iff`,
  `Real.isNormalInBase_abs_iff`, `Real.isNormalInBase_iff_lt`.
* `Real.wordCount_eq_sum_digitCount`, `Real.IsNormalInBase.tendsto_wordCount_div`.
* `Real.not_isNormalInBase_of_rat`, `Rat.not_isNormalInBase`, `Rat.not_isAbsolutelyNormal`,
  `Real.isSimplyNormal_two_one_third`, `Real.not_isSimplyNormal_four_one_third`,
  `Real.not_isSimplyNormal_ten_one_third`, `Real.not_isNormalInBase_two_one_third`.
* `Real.piatetskiShapiro_isNormalInBase`, `Real.isNormalInBase_iff_wordCount`,
  `Real.isNormalInBase_iff_wordCount_of_one_lt`, `Real.isNormalInBase_of_forall_isSimplyNormal_pow`,
  `Real.isNormalInBase_iff_forall_isSimplyNormal_pow`.

## References

* Edmund Weitz, *Hausdorff's forgotten proof that almost all numbers are normal*,
  arXiv:2102.00493 (2021) (source licensed under CC BY 4.0). -/

public section

namespace Real

/-! ### Digit and word occurrence counts -/

section DigitAndWordCounts

/-- Number of occurrences of digit `b : ℕ` among the first `N` post-radix greedy base-`r` digits
of `Int.fract α`. -/
@[expose]
noncomputable def digitCount (r : ℕ) (α : ℝ) (b N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦ ⌊Int.fract α * (r : ℝ) ^ (i + 1)⌋₊ % r = b).card

/-- Definitional expansion of `Real.digitCount`. -/
theorem digitCount_def (r : ℕ) (α : ℝ) (b N : ℕ) :
    digitCount r α b N =
      ((Finset.range N).filter fun i ↦ ⌊Int.fract α * (r : ℝ) ^ (i + 1)⌋₊ % r = b).card :=
  rfl

/-- At horizon `0`, `Real.digitCount` equals `0`. -/
@[simp, grind =]
theorem digitCount_zero (r : ℕ) (α : ℝ) (b : ℕ) : digitCount r α b 0 = 0 := by
  simp [digitCount_def]

/-- `Real.digitCount` is bounded above by the horizon `N`. -/
theorem digitCount_le (r : ℕ) (α : ℝ) (b N : ℕ) : digitCount r α b N ≤ N :=
  (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

/-- Bridge expressing `Real.digitCount` in terms of `Real.digits` values whenever `[NeZero r]`. -/
theorem digitCount_eq_card_digits_val {r : ℕ} [NeZero r] (α : ℝ) (b N : ℕ) :
    digitCount r α b N =
      ((Finset.range N).filter fun i ↦ (digits (Int.fract α) r i : ℕ) = b).card := by
  rw [digitCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [digits]

/-- Bridge expressing `Real.digitCount` in terms of `Real.digits` for `b : Fin r`. -/
theorem digitCount_eq_card_digits {r : ℕ} [NeZero r] (α : ℝ) (b : Fin r) (N : ℕ) :
    digitCount r α (b : ℕ) N =
      ((Finset.range N).filter fun i ↦ digits (Int.fract α) r i = b).card := by
  rw [digitCount_eq_card_digits_val]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  exact Fin.ext_iff.symm

/-- On `α ∈ [0, 1)`, `Real.digitCount r α (b : ℕ) N` matches the `Real.digits α r` count used in
prefix-cylinder measure formulas. -/
theorem digitCount_Ico_eq {r : ℕ} [NeZero r] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (b : Fin r)
    (N : ℕ) :
    digitCount r α (b : ℕ) N = ((Finset.range N).filter fun i ↦ digits α r i = b).card := by
  rw [digitCount_eq_card_digits, Int.fract_eq_self.mpr hα]

/-- Any out-of-range digit `r ≤ b` (`0 < r`) has occurrence count `0`. -/
theorem digitCount_eq_zero_of_le {r : ℕ} (hr : 0 < r) (α : ℝ) {b : ℕ} (hb : r ≤ b) (N : ℕ) :
    digitCount r α b N = 0 := by
  rw [digitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact (Nat.mod_lt _ hr).not_ge (hi ▸ hb)

/-- Integer translation leaves `Real.digitCount` invariant. -/
@[simp]
theorem digitCount_add_intCast (r : ℕ) (α : ℝ) (z : ℤ) (b N : ℕ) :
    digitCount r (α + (z : ℝ)) b N = digitCount r α b N := by
  simp [digitCount_def]

/-- Scaling by `r ^ k` shifts post-radix digit counts by `k` when `1 < r`. -/
theorem digitCount_pow_mul {r : ℕ} (hr : 1 < r) (α : ℝ) (k b N : ℕ) :
    digitCount r ((r : ℝ) ^ k * α) b N + digitCount r α b k = digitCount r α b (N + k) := by
  have : NeZero r := ⟨by omega⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hshift :
        (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) =
          (digits (Int.fract α) r (N + k) : ℕ) := by
      rw [digits_fract_pow_mul hr α k N]
    rw [digitCount_eq_card_digits_val, Finset.range_add_one, Finset.filter_insert]
    rw [digitCount_eq_card_digits_val (α := α) (N := N + 1 + k),
      show N + 1 + k = N + k + 1 by ring, Finset.range_add_one, Finset.filter_insert]
    by_cases hmem : (digits (Int.fract α) r (N + k) : ℕ) = b
    · have hmem' : (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) = b := hshift.trans hmem
      have hnot1 : N ∉ (Finset.range N).filter fun i ↦
          (digits (Int.fract ((r : ℝ) ^ k * α)) r i : ℕ) = b := by
        simp [Finset.mem_filter]
      have hnot2 : N + k ∉ (Finset.range (N + k)).filter fun i ↦
          (digits (Int.fract α) r i : ℕ) = b := by
        simp [Finset.mem_filter]
      simp only [hmem', ↓reduceIte, hmem, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2,
        ← digitCount_eq_card_digits_val (r := r) (α := (r : ℝ) ^ k * α) b N,
        ← digitCount_eq_card_digits_val (r := r) (α := α) b (N + k)]
      omega
    · have hmem' : (digits (Int.fract ((r : ℝ) ^ k * α)) r N : ℕ) ≠ b := fun h ↦
        hmem (hshift.symm.trans h)
      simp only [hmem', ↓reduceIte, hmem,
        ← digitCount_eq_card_digits_val (r := r) (α := (r : ℝ) ^ k * α) b N,
        ← digitCount_eq_card_digits_val (r := r) (α := α) b (N + k), ih]

/-- Number of starting positions `i < N` at which the length-`n` finite word `w : Fin n → Fin r`
occurs consecutively in the greedy base-`r` digits of `Int.fract α`. -/
@[expose]
noncomputable def wordCount (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦
    ∀ t : Fin n, ⌊Int.fract α * (r : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % r = (w t : ℕ)).card

/-- Definitional expansion of `Real.wordCount`. -/
theorem wordCount_def (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N =
      ((Finset.range N).filter fun i ↦
        ∀ t : Fin n, ⌊Int.fract α * (r : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % r = (w t : ℕ)).card :=
  rfl

/-- At horizon `0`, `Real.wordCount` equals `0`. -/
@[simp, grind =]
theorem wordCount_zero (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) : wordCount r α w 0 = 0 := by
  simp [wordCount_def]

/-- The empty word matches at every index `i < N`, giving `Real.wordCount r α w N = N`. -/
@[simp]
theorem wordCount_zero_length (r : ℕ) (α : ℝ) (w : Fin 0 → Fin r) (N : ℕ) :
    wordCount r α w N = N := by
  simp [wordCount_def]

/-- For a length-`1` word `w : Fin 1 → Fin r`, `Real.wordCount` coincides with
`Real.digitCount`. -/
theorem wordCount_finOne (r : ℕ) (α : ℝ) (w : Fin 1 → Fin r) (N : ℕ) :
    wordCount r α w N = digitCount r α (w 0 : ℕ) N := by
  simp only [wordCount_def, digitCount_def, Fin.forall_fin_one, Fin.val_zero, add_zero]

/-- `Real.wordCount` is bounded above by the horizon `N`. -/
theorem wordCount_le (r : ℕ) (α : ℝ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N ≤ N :=
  (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

/-- Bridge expressing `Real.wordCount` in terms of `Real.digits` whenever `[NeZero r]`. -/
theorem wordCount_eq_card_digits {r : ℕ} [NeZero r] {n : ℕ} (α : ℝ) (w : Fin n → Fin r)
    (N : ℕ) :
    wordCount r α w N =
      ((Finset.range N).filter fun i ↦
        ∀ t : Fin n, digits (Int.fract α) r (i + (t : ℕ)) = w t).card := by
  rw [wordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [digits, Fin.ext_iff, add_assoc]

/-- Integer translation leaves `Real.wordCount` invariant. -/
@[simp]
theorem wordCount_add_intCast (r : ℕ) (α : ℝ) (z : ℤ) {n : ℕ} (w : Fin n → Fin r) (N : ℕ) :
    wordCount r (α + (z : ℝ)) w N = wordCount r α w N := by
  simp [wordCount_def]

end DigitAndWordCounts

/-! ### Simple normality, base-`r` normality, and absolute normality -/

section NormalityPredicates

/-- A real number `α` is *simply normal in base `r`* if `1 < r` and every base-`r` digit
`b < r` appears with asymptotic relative frequency `1 / r` in `Int.fract α`. -/
@[expose]
def IsSimplyNormal (r : ℕ) (α : ℝ) : Prop :=
  1 < r ∧
    ∀ b : ℕ, b < r →
      Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
        (nhds (1 / (r : ℝ)))

/-- Definitional expansion of `Real.IsSimplyNormal`. -/
theorem isSimplyNormal_def (r : ℕ) (α : ℝ) :
    IsSimplyNormal r α =
      (1 < r ∧
        ∀ b : ℕ, b < r →
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
            (nhds (1 / (r : ℝ)))) :=
  rfl

/-- Characterization of `Real.IsSimplyNormal r α`. -/
@[grind =]
theorem isSimplyNormal_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r α ↔
      1 < r ∧
        ∀ b : ℕ, b < r →
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
            (nhds (1 / (r : ℝ))) :=
  Iff.rfl

/-- Characterization of `Real.IsSimplyNormal r α` in terms of `b : Fin r` when `1 < r`. -/
theorem isSimplyNormal_iff_fin {r : ℕ} (hr : 1 < r) (α : ℝ) :
    IsSimplyNormal r α ↔
      ∀ b : Fin r,
        Filter.Tendsto (fun N : ℕ ↦ (digitCount r α (b : ℕ) N : ℝ) / (N : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ))) := by
  refine ⟨fun h b ↦ h.2 (b : ℕ) b.isLt, fun h ↦ ⟨hr, fun b hb ↦ h ⟨b, hb⟩⟩⟩

/-- Any base in which a real number is simply normal satisfies `1 < r`. -/
theorem IsSimplyNormal.one_lt {r : ℕ} {α : ℝ} (h : IsSimplyNormal r α) : 1 < r :=
  h.1

/-- Extracting digit-frequency convergence from `Real.IsSimplyNormal`. -/
theorem IsSimplyNormal.tendsto_digitCount_div {r : ℕ} {α : ℝ} (h : IsSimplyNormal r α)
    {b : ℕ} (hb : b < r) :
    Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ))) :=
  h.2 b hb

/-- No real number is simply normal in a base `r ≤ 1`. -/
theorem not_isSimplyNormal_of_le_one {r : ℕ} (hr : r ≤ 1) (α : ℝ) : ¬ IsSimplyNormal r α :=
  fun h ↦ hr.not_gt h.one_lt

/-- A real number `α` is *normal in base `r`* if `1 < r` and `r ^ m * α` is simply normal in
base `r ^ n` for every `n > 0` and every `m : ℕ`. -/
@[expose]
def IsNormalInBase (r : ℕ) (α : ℝ) : Prop :=
  1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)

/-- Definitional expansion of `Real.IsNormalInBase`. -/
theorem isNormalInBase_def (r : ℕ) (α : ℝ) :
    IsNormalInBase r α =
      (1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)) :=
  rfl

/-- Characterization of `Real.IsNormalInBase r α`. -/
@[grind =]
theorem isNormalInBase_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) :=
  Iff.rfl

/-- Any base in which a real number is normal satisfies `1 < r`. -/
theorem IsNormalInBase.one_lt {r : ℕ} {α : ℝ} (h : IsNormalInBase r α) : 1 < r :=
  h.1

/-- Extracting block-base simple normality from `Real.IsNormalInBase`. -/
theorem IsNormalInBase.isSimplyNormal_pow_mul {r : ℕ} {α : ℝ} (h : IsNormalInBase r α)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) :=
  h.2 n hn m

/-- Every number normal in base `r` is simply normal in base `r`. -/
theorem IsNormalInBase.isSimplyNormal {r : ℕ} {α : ℝ} (h : IsNormalInBase r α) :
    IsSimplyNormal r α := by
  simpa using h.isSimplyNormal_pow_mul Nat.zero_lt_one 0

/-- No real number is normal in a base `r ≤ 1`. -/
theorem not_isNormalInBase_of_le_one {r : ℕ} (hr : r ≤ 1) (α : ℝ) : ¬ IsNormalInBase r α :=
  fun h ↦ hr.not_gt h.one_lt

/-- A real number `α` is *absolutely normal* if it is normal in every integer base `r > 1`. -/
@[expose]
def IsAbsolutelyNormal (α : ℝ) : Prop :=
  ∀ r : ℕ, 1 < r → IsNormalInBase r α

/-- Definitional expansion of `Real.IsAbsolutelyNormal`. -/
theorem isAbsolutelyNormal_def (α : ℝ) :
    IsAbsolutelyNormal α = ∀ r : ℕ, 1 < r → IsNormalInBase r α :=
  rfl

/-- Characterization of `Real.IsAbsolutelyNormal α`. -/
theorem isAbsolutelyNormal_iff {α : ℝ} :
    IsAbsolutelyNormal α ↔ ∀ r : ℕ, 1 < r → IsNormalInBase r α :=
  Iff.rfl

/-- Extracting base-`r` normality from `Real.IsAbsolutelyNormal`. -/
theorem IsAbsolutelyNormal.isNormalInBase {α : ℝ} (h : IsAbsolutelyNormal α)
    {r : ℕ} (hr : 1 < r) : IsNormalInBase r α :=
  h r hr

end NormalityPredicates

/-! ### Structural invariance and bounded-shift reduction -/

section StructuralInvariance

/-- Simple normality in base `r` is invariant under right translation by an integer. -/
@[simp]
theorem isSimplyNormal_add_intCast_iff {r : ℕ} {α : ℝ} (z : ℤ) :
    IsSimplyNormal r (α + (z : ℝ)) ↔ IsSimplyNormal r α := by
  simp only [isSimplyNormal_iff, digitCount_add_intCast]

/-- Simple normality in base `r` is invariant under left translation by an integer. -/
theorem isSimplyNormal_intCast_add_iff {r : ℕ} (z : ℤ) {α : ℝ} :
    IsSimplyNormal r ((z : ℝ) + α) ↔ IsSimplyNormal r α := by
  rw [add_comm, isSimplyNormal_add_intCast_iff]

/-- Normality in base `r` is invariant under right translation by an integer. -/
@[simp]
theorem isNormalInBase_add_intCast_iff {r : ℕ} {α : ℝ} (z : ℤ) :
    IsNormalInBase r (α + (z : ℝ)) ↔ IsNormalInBase r α := by
  refine and_congr_right fun _ ↦
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  have hz : (r : ℝ) ^ m * (α + (z : ℝ)) =
      (r : ℝ) ^ m * α + (((r : ℤ) ^ m * z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hz, isSimplyNormal_add_intCast_iff]

/-- Normality in base `r` is invariant under left translation by an integer. -/
theorem isNormalInBase_intCast_add_iff {r : ℕ} (z : ℤ) {α : ℝ} :
    IsNormalInBase r ((z : ℝ) + α) ↔ IsNormalInBase r α := by
  rw [add_comm, isNormalInBase_add_intCast_iff]

/-- Absolute normality is invariant under right translation by an integer. -/
@[simp]
theorem isAbsolutelyNormal_add_intCast_iff {α : ℝ} (z : ℤ) :
    IsAbsolutelyNormal (α + (z : ℝ)) ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_add_intCast_iff]

/-- Absolute normality is invariant under left translation by an integer. -/
theorem isAbsolutelyNormal_intCast_add_iff (z : ℤ) {α : ℝ} :
    IsAbsolutelyNormal ((z : ℝ) + α) ↔ IsAbsolutelyNormal α := by
  rw [add_comm, isAbsolutelyNormal_add_intCast_iff]

private lemma tendsto_ratio_add_div_self (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hk0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hN0]

private lemma tendsto_self_div_add (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + k : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) / ((N + k : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_add_atTop_iff_nat k).mpr tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hk0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hNk0]
  ring

/-- Simple normality in base `r` is invariant under scaling by `r ^ k` (`k : ℕ`). -/
theorem isSimplyNormal_pow_mul_iff {r : ℕ} {α : ℝ} (k : ℕ) :
    IsSimplyNormal r ((r : ℝ) ^ k * α) ↔ IsSimplyNormal r α := by
  by_cases hr : 1 < r
  · refine ⟨fun ⟨_, h⟩ ↦ ⟨hr, fun b hb ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hr, fun b hb ↦ ?_⟩⟩
    · refine (Filter.tendsto_add_atTop_iff_nat k).mp ?_
      have hterm1 := (tendsto_self_div_add k).mul (h b hb)
      have hterm2 :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b k : ℝ) / ((N + k : ℕ) : ℝ))
            Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_add_atTop_iff_nat k).mpr tendsto_natCast_atTop_atTop)
      have hsum := hterm1.add hterm2
      rw [one_mul, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hcnt : (digitCount r ((r : ℝ) ^ k * α) b N : ℝ) + (digitCount r α b k : ℝ) =
          (digitCount r α b (N + k) : ℝ) := by exact_mod_cast digitCount_pow_mul hr α k b N
      field_simp [hN0, hNk0]
      linarith
    · have hshift :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b (N + k) : ℝ) / ((N + k : ℕ) : ℝ))
            Filter.atTop (nhds (1 / (r : ℝ))) :=
        (Filter.tendsto_add_atTop_iff_nat k).mpr (h b hb)
      have hterm1 := (tendsto_ratio_add_div_self k).mul hshift
      have hterm2 :
          Filter.Tendsto (fun N : ℕ ↦ (digitCount r α b k : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hdiff := hterm1.sub hterm2
      rw [one_mul, sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hNk0 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hcnt : (digitCount r ((r : ℝ) ^ k * α) b N : ℝ) + (digitCount r α b k : ℝ) =
          (digitCount r α b (N + k) : ℝ) := by exact_mod_cast digitCount_pow_mul hr α k b N
      field_simp [hN0, hNk0]
      linarith
  · exact ⟨fun h ↦ False.elim (hr h.one_lt), fun h ↦ False.elim (hr h.one_lt)⟩

/-- Normality in base `r` is invariant under scaling by `r ^ k` (`k : ℕ`). -/
theorem isNormalInBase_pow_mul_iff {r : ℕ} {α : ℝ} (k : ℕ) :
    IsNormalInBase r ((r : ℝ) ^ k * α) ↔ IsNormalInBase r α := by
  by_cases hr : 1 < r
  · constructor
    · refine fun h ↦ ⟨hr, fun n hn m ↦ ?_⟩
      have hpow_mul :
          ((r ^ n : ℕ) : ℝ) ^ k * ((r : ℝ) ^ m * α) =
            (r : ℝ) ^ (k * n + m - k) * ((r : ℝ) ^ k * α) := by
        have hk_le : k ≤ k * n + m := le_trans (Nat.le_mul_of_pos_right k hn) (Nat.le_add_right _ _)
        rw [Nat.cast_pow, ← pow_mul, mul_comm n k, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel hk_le]
      have hsn := h.isSimplyNormal_pow_mul hn (k * n + m - k)
      rw [← hpow_mul] at hsn
      exact (isSimplyNormal_pow_mul_iff k).mp hsn
    · refine fun h ↦ ⟨hr, fun n hn m ↦ ?_⟩
      rw [← mul_assoc, ← pow_add]
      exact h.isSimplyNormal_pow_mul hn (m + k)
  · exact ⟨fun h ↦ False.elim (hr h.one_lt), fun h ↦ False.elim (hr h.one_lt)⟩

/-- A real number with a terminating greedy base-`r` fractional expansion (`1 < r`) is not simply
normal in base `r`. -/
theorem not_isSimplyNormal_of_isTerminatingDigits {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hterm : IsTerminatingDigits (digits (Int.fract α) r)) : ¬ IsSimplyNormal r α := by
  intro hsn
  obtain ⟨N₀, hN₀⟩ := hterm
  have hle : ∀ N : ℕ, (digitCount r α 1 N : ℝ) / (N : ℝ) ≤ (N₀ : ℝ) / (N : ℝ) := fun N ↦ by
    have hcard : digitCount r α 1 N ≤ N₀ := by
      rw [digitCount_eq_card_digits_val]
      refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (Finset.card_range N₀)
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_contra hge
      have hzero := hN₀ i (Nat.le_of_not_lt hge)
      omega
    gcongr
  have h1 := hsn.tendsto_digitCount_div hr
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (N₀ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcmp : (1 / (r : ℝ)) ≤ 0 := le_of_tendsto_of_tendsto h1 h0 (Filter.Eventually.of_forall hle)
  have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  linarith

/-- A real number with a terminating greedy base-`r` fractional expansion (`1 < r`) is not normal
in base `r`. -/
theorem not_isNormalInBase_of_isTerminatingDigits {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hterm : IsTerminatingDigits (digits (Int.fract α) r)) : ¬ IsNormalInBase r α :=
  fun h ↦ not_isSimplyNormal_of_isTerminatingDigits hr hterm h.isSimplyNormal

/-- No `r`-adic rational `(u : ℝ) / (r : ℝ) ^ N` (`u : ℤ`, `N : ℕ`) is simply normal in base
`r`. -/
theorem not_isSimplyNormal_intCast_div_pow (r : ℕ) (u : ℤ) (N : ℕ) :
    ¬ IsSimplyNormal r ((u : ℝ) / (r : ℝ) ^ N) := by
  intro h
  have hr : 1 < r := h.one_lt
  have : NeZero r := ⟨by omega⟩
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hpow : (r : ℝ) ^ N * ((u : ℝ) / (r : ℝ) ^ N) = (u : ℝ) := by field_simp [hr_ne]
  have hsn : IsSimplyNormal r (u : ℝ) := hpow ▸ (isSimplyNormal_pow_mul_iff N).mpr h
  exact not_isSimplyNormal_of_isTerminatingDigits hr ⟨0, fun n _ ↦ by simp⟩ hsn

/-- No `r`-adic rational `(u : ℝ) / (r : ℝ) ^ N` (`u : ℤ`, `N : ℕ`) is normal in base `r`. -/
theorem not_isNormalInBase_intCast_div_pow (r : ℕ) (u : ℤ) (N : ℕ) :
    ¬ IsNormalInBase r ((u : ℝ) / (r : ℝ) ^ N) :=
  fun h ↦ not_isSimplyNormal_intCast_div_pow r u N h.isSimplyNormal

private lemma isSimplyNormal_neg_of_isSimplyNormal {r : ℕ} {α : ℝ} (hα : IsSimplyNormal r α) :
    IsSimplyNormal r (-α) := by
  have hr : 1 < r := hα.one_lt
  have : NeZero r := ⟨by omega⟩
  by_cases hterm : IsTerminatingDigits (digits (Int.fract α) r)
  · exact False.elim (not_isSimplyNormal_of_isTerminatingDigits hr hterm hα)
  have hfract_ne : Int.fract α ≠ 0 := fun hz ↦ hterm ⟨0, fun n _ ↦ by simp [hz]⟩
  have hfract_neg : Int.fract (-α) = 1 - Int.fract α := Int.fract_neg hfract_ne
  let complSeq : ℕ → Fin r := fun i ↦
    ⟨r - 1 - (digits (Int.fract α) r i : ℕ), by have := (digits (Int.fract α) r i).isLt; omega⟩
  have hprop_compl : IsProperDigits complSeq := fun N ↦ by
    obtain ⟨n, hn, hpos⟩ : ∃ n ≥ N, 1 ≤ (digits (Int.fract α) r n : ℕ) := by
      by_contra hno
      push Not at hno
      exact hterm ⟨N, fun n hn ↦ by have := hno n hn; omega⟩
    exact ⟨n, hn, by dsimp [complSeq]; have := (digits (Int.fract α) r n).isLt; omega⟩
  have hsum_of : ofDigits complSeq + ofDigits (digits (Int.fract α) r) = 1 := by
    rw [ofDigits, ofDigits, ← Summable.tsum_add summable_ofDigitsTerm summable_ofDigitsTerm,
      ← ofDigits_const_last_eq_one' hr, ofDigits]
    refine tsum_congr fun i ↦ ?_
    simp only [ofDigitsTerm, complSeq]
    have hi := (digits (Int.fract α) r i).isLt
    have hcast : ((r - 1 - (digits (Int.fract α) r i : ℕ) : ℕ) : ℝ) +
        ((digits (Int.fract α) r i : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r - 1 - (digits (Int.fract α) r i : ℕ) +
        (digits (Int.fract α) r i : ℕ) = r - 1)
    rw [← add_mul, hcast]
  have hdigits_neg : digits (Int.fract (-α)) r = complSeq := by
    have hdig := ofDigits_digits hr ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
    have hof_compl : ofDigits complSeq = Int.fract (-α) := by linarith
    exact hof_compl ▸ digits_ofDigits_of_isProperDigits hr hprop_compl
  refine ⟨hr, fun b hb ↦ ?_⟩
  have hcnt : ∀ N : ℕ, digitCount r (-α) b N = digitCount r α (r - 1 - b) N := fun N ↦ by
    rw [digitCount_eq_card_digits_val, digitCount_eq_card_digits_val, hdigits_neg]
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    have hi := (digits (Int.fract α) r i).isLt
    dsimp [complSeq]
    omega
  simpa only [hcnt] using hα.tendsto_digitCount_div (by omega : r - 1 - b < r)

/-- Simple normality in base `r` is invariant under negation. -/
@[simp]
theorem isSimplyNormal_neg_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r (-α) ↔ IsSimplyNormal r α :=
  ⟨fun h ↦ by simpa using isSimplyNormal_neg_of_isSimplyNormal h,
    isSimplyNormal_neg_of_isSimplyNormal⟩

/-- Normality in base `r` is invariant under negation. -/
@[simp]
theorem isNormalInBase_neg_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r (-α) ↔ IsNormalInBase r α := by
  refine and_congr_right fun _ ↦
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  rw [mul_neg, isSimplyNormal_neg_iff]

/-- Absolute normality is invariant under negation. -/
@[simp]
theorem isAbsolutelyNormal_neg_iff {α : ℝ} :
    IsAbsolutelyNormal (-α) ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_neg_iff]

/-- Simple normality in base `r` is invariant under absolute value. -/
@[simp]
theorem isSimplyNormal_abs_iff {r : ℕ} {α : ℝ} :
    IsSimplyNormal r |α| ↔ IsSimplyNormal r α := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, isSimplyNormal_neg_iff]

/-- Normality in base `r` is invariant under absolute value. -/
@[simp]
theorem isNormalInBase_abs_iff {r : ℕ} {α : ℝ} :
    IsNormalInBase r |α| ↔ IsNormalInBase r α := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, isNormalInBase_neg_iff]

/-- Absolute normality is invariant under absolute value. -/
@[simp]
theorem isAbsolutelyNormal_abs_iff {α : ℝ} :
    IsAbsolutelyNormal |α| ↔ IsAbsolutelyNormal α := by
  simp only [isAbsolutelyNormal_iff, isNormalInBase_abs_iff]

/-- Bounded-shift characterization of base-`r` normality: it suffices to check shifts `m < n` for
each block length `n > 0`. -/
theorem isNormalInBase_iff_lt {r : ℕ} {α : ℝ} :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) := by
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun n hn m _ ↦ h n hn m⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun n hn m ↦ ?_⟩⟩
  have hmod : m % n < n := Nat.mod_lt m hn
  have hm_eq : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have hsplit : (r : ℝ) ^ m * α = ((r ^ n : ℕ) : ℝ) ^ (m / n) * ((r : ℝ) ^ (m % n) * α) := by
    conv_lhs => rw [hm_eq, pow_add, mul_assoc]
    rw [Nat.cast_pow, ← pow_mul]
  rw [hsplit, isSimplyNormal_pow_mul_iff]
  exact h n hn (m % n) hmod

/-- Constructor for `Real.IsNormalInBase` checking only bounded shifts `m < n`. -/
theorem isNormalInBase_of_isSimplyNormal_pow_mul_lt {r : ℕ} (hr : 1 < r) {α : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)) :
    IsNormalInBase r α :=
  isNormalInBase_iff_lt.mpr ⟨hr, h⟩

end StructuralInvariance

/-! ### Asymptotic frequency of arbitrary finite words -/

section WordFrequency

private lemma div_succ_eq_div_of_mod_ne {N n m : ℕ} (hn : 0 < n) (hm : m < n) (hne : m ≠ N % n) :
    (N + 1 + (n - 1 - m)) / n = (N + (n - 1 - m)) / n := by
  have hmod : N % n < n := Nat.mod_lt N hn
  let q := N / n
  let R := N % n
  have hN : N = n * q + R := (Nat.div_add_mod N n).symm
  have hnq : n * (q + 1) = n * q + n := by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : N + 1 + (n - 1 - m) = n * (q + 1) + (R - m) := by omega
    have h2 : N + (n - 1 - m) = n * (q + 1) + (R - m - 1) := by omega
    rw [h1, h2, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega : R - m < n), Nat.div_eq_of_lt (by omega : R - m - 1 < n)]
  · have h1 : N + 1 + (n - 1 - m) = n * q + (n + R - m) := by omega
    have h2 : N + (n - 1 - m) = n * q + (n + R - m - 1) := by omega
    rw [h1, h2, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega : n + R - m < n), Nat.div_eq_of_lt (by omega : n + R - m - 1 < n)]

private lemma div_mod_add_sub_eq {N n : ℕ} (hn : 0 < n) :
    (N + (n - 1 - N % n)) / n = N / n ∧ (N + 1 + (n - 1 - N % n)) / n = N / n + 1 := by
  have hmod : N % n < n := Nat.mod_lt N hn
  have hN : N = n * (N / n) + N % n := (Nat.div_add_mod N n).symm
  have hnq : n * (N / n + 1) = n * (N / n) + n := by ring
  have h1 : N + (n - 1 - N % n) = n * (N / n) + (n - 1) := by omega
  have h2 : N + 1 + (n - 1 - N % n) = n * (N / n + 1) + 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]
  · rw [h2, Nat.mul_add_div hn, Nat.div_eq_of_lt hn, add_zero]

/-- Residue-class decomposition expressing `Real.wordCount r α w N` as the sum over `m < n` of
base-`r ^ n` single-digit counts in shifted fractional parts `r ^ m * α`. -/
theorem wordCount_eq_sum_digitCount {r : ℕ} (hr : 1 < r) (α : ℝ) {n : ℕ} (hn : 0 < n)
    (w : Fin n → Fin r) (N : ℕ) :
    wordCount r α w N =
      ∑ m ∈ Finset.range n,
        digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w) ((N + (n - 1 - m)) / n) := by
  have : NeZero r := ⟨by omega⟩
  have hrn_gt : 1 < r ^ n := Nat.one_lt_pow hn.ne' hr
  have : NeZero (r ^ n) := ⟨by omega⟩
  induction N with
  | zero =>
    simp only [wordCount_zero]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    have hm_lt : m < n := Finset.mem_range.mp hm
    rw [zero_add, Nat.div_eq_of_lt (by omega : n - 1 - m < n), digitCount_zero]
  | succ N ih =>
    have hlhs :
        wordCount r α w (N + 1) =
          wordCount r α w N +
            if ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t then 1 else 0 := by
      rw [wordCount_eq_card_digits, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hP
      · have hnot : N ∉ (Finset.range N).filter fun i ↦
            ∀ t : Fin n, digits (Int.fract α) r (i + (t : ℕ)) = w t :=
          fun h ↦ Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        rw [Finset.card_insert_of_notMem hnot, ← wordCount_eq_card_digits]
      · rw [add_zero, ← wordCount_eq_card_digits]
    let m₀ : ℕ := N % n
    let q₀ : ℕ := N / n
    have hm₀_mem : m₀ ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt N hn)
    have hmatch :
        (digits (Int.fract ((r : ℝ) ^ m₀ * α)) (r ^ n) q₀ : ℕ) = Fin.radixBlockToNat w ↔
          ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t := by
      rw [digits_fract_pow_mul_pow hr hn α m₀ q₀, Fin.val_radixBlockEquiv_apply]
      have hq₀ : q₀ * n + m₀ = N := Nat.div_add_mod' N n
      constructor
      · intro heq t
        have ht := congrFun (Fin.radixBlockToNat_injective heq) t
        rwa [hq₀] at ht
      · intro hPN
        congr 1
        ext t
        rw [hq₀]
        exact congrArg Fin.val (hPN t)
    have hterm_m₀ :
        digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
            ((N + 1 + (n - 1 - m₀)) / n) =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
            ((N + (n - 1 - m₀)) / n) +
            if ∀ t : Fin n, digits (Int.fract α) r (N + (t : ℕ)) = w t then 1 else 0 := by
      obtain ⟨hdiv0, hdiv1⟩ := div_mod_add_sub_eq hn (N := N)
      change (N + (n - 1 - m₀)) / n = q₀ at hdiv0
      change (N + 1 + (n - 1 - m₀)) / n = q₀ + 1 at hdiv1
      rw [hdiv1, hdiv0, digitCount_eq_card_digits_val, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hdig hP hP
      · have hnot : q₀ ∉ (Finset.range q₀).filter fun i ↦
            (digits (Int.fract ((r : ℝ) ^ m₀ * α)) (r ^ n) i : ℕ) = Fin.radixBlockToNat w :=
          fun h ↦ Nat.lt_irrefl q₀ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        rw [Finset.card_insert_of_notMem hnot, ← digitCount_eq_card_digits_val]
      · exact False.elim (hP (hmatch.mp hdig))
      · exact False.elim (hdig (hmatch.mpr hP))
      · rw [add_zero, ← digitCount_eq_card_digits_val]
    have hsum_er :
        ∑ m ∈ (Finset.range n).erase m₀,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m)) / n) =
          ∑ m ∈ (Finset.range n).erase m₀,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + (n - 1 - m)) / n) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [div_succ_eq_div_of_mod_ne hn (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
          (Finset.ne_of_mem_erase hm)]
    have hsplit_ih :
        wordCount r α w N =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
              ((N + (n - 1 - m₀)) / n) +
            ∑ m ∈ (Finset.range n).erase m₀,
              digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + (n - 1 - m)) / n) :=
      ih.trans (Finset.add_sum_erase (Finset.range n) _ hm₀_mem).symm
    have hsplit_rhs :
        ∑ m ∈ Finset.range n,
            digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m)) / n) =
          digitCount (r ^ n) ((r : ℝ) ^ m₀ * α) (Fin.radixBlockToNat w)
              ((N + 1 + (n - 1 - m₀)) / n) +
            ∑ m ∈ (Finset.range n).erase m₀,
              digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
                ((N + 1 + (n - 1 - m)) / n) :=
      (Finset.add_sum_erase (Finset.range n) _ hm₀_mem).symm
    rw [hlhs, hsplit_ih, hsplit_rhs, hterm_m₀, hsum_er]
    ring

private lemma tendsto_residueCount_atTop {n m : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ ↦ (N + (n - 1 - m)) / n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨B * n, fun _ hN ↦ (Nat.le_div_iff_mul_le hn).mpr (by omega)⟩

private lemma tendsto_residueCount_div {n m : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ ↦ (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (n : ℝ))) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [one_div] using tendsto_const_nhds.sub h0)
    (by simpa [one_div] using tendsto_const_nhds.add h0) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hmul : (N : ℝ) ≤ (n : ℝ) * ((((N + (n - 1 - m)) / n : ℕ) : ℝ) + 1) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.le_add_right N _)
        (Nat.lt_mul_div_succ (N + (n - 1 - m)) hn)).le
    have hle : 1 / (n : ℝ) ≤ ((((N + (n - 1 - m)) / n : ℕ) : ℝ) + 1) / (N : ℝ) :=
      (div_le_div_iff₀ hnR hN0).mpr (by linarith)
    rw [add_div] at hle; simp only [one_div] at hle ⊢; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hleR : (n : ℝ) * (((N + (n - 1 - m)) / n : ℕ) : ℝ) ≤ (N : ℝ) + (n : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_div_le (N + (n - 1 - m)) n) (by omega)
    have hfin : (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (n : ℝ) + 1 / (N : ℝ) := calc
      (((N + (n - 1 - m)) / n : ℕ) : ℝ) / (N : ℝ)
        = ((n : ℝ) * (((N + (n - 1 - m)) / n : ℕ) : ℝ)) / ((n : ℝ) * (N : ℝ)) := by
            field_simp [hnR.ne', hN0.ne']
      _ ≤ ((N : ℝ) + (n : ℝ)) / ((n : ℝ) * (N : ℝ)) := by gcongr
      _ = 1 / (n : ℝ) + 1 / (N : ℝ) := by field_simp [hnR.ne', hN0.ne']
    simpa only [one_div] using hfin

/-- If `α` is normal in base `r`, every finite word `w : Fin n → Fin r` appears with asymptotic
frequency `1 / r ^ n`. -/
theorem IsNormalInBase.tendsto_wordCount_div {r : ℕ} {α : ℝ} (hα : IsNormalInBase r α)
    {n : ℕ} (w : Fin n → Fin r) :
    Filter.Tendsto (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ) ^ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [wordCount_zero_length, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (div_self (by positivity)).symm
  · have hr : 1 < r := hα.one_lt
    have hsum_eq : (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) = fun N : ℕ ↦
        ∑ m ∈ Finset.range n, (digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
          ((N + (n - 1 - m)) / n) : ℝ) / (N : ℝ) := by
      ext N; rw [wordCount_eq_sum_digitCount hr α hn w N, Nat.cast_sum, Finset.sum_div]
    rw [hsum_eq]
    have hterm : ∀ m ∈ Finset.range n, Filter.Tendsto (fun N : ℕ ↦
        (digitCount (r ^ n) ((r : ℝ) ^ m * α) (Fin.radixBlockToNat w)
          ((N + (n - 1 - m)) / n) : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((1 / (n : ℝ)) * (1 / (r : ℝ) ^ n))) := fun m hm ↦ by
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hfreq := ((hα.isSimplyNormal_pow_mul hn m).tendsto_digitCount_div
        (Fin.radixBlockToNat_lt w)).comp (tendsto_residueCount_atTop (m := m) hn)
      have hprod := (tendsto_residueCount_div (m := m) hn).mul hfreq
      rw [show (1 / ((r ^ n : ℕ) : ℝ)) = 1 / (r : ℝ) ^ n by push_cast; rfl] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      have hJR_ne : (((N + (n - 1 - m)) / n : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (by omega) hn).ne'
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_def]; field_simp [hJR_ne, hNR_ne]
    have hsum_tend := tendsto_finsetSum (Finset.range n) hterm
    have hconst_sum : ∑ _m ∈ Finset.range n, (1 / (n : ℝ)) * (1 / (r : ℝ) ^ n) =
        1 / (r : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; have : (n : ℝ) ≠ 0 := by positivity
      field_simp [this]
    rwa [hconst_sum] at hsum_tend

end WordFrequency

/-! ### Rational obstruction and separation witnesses -/

section RationalObstruction

/-- No rational real number is normal in any base `r`. -/
theorem not_isNormalInBase_of_rat {r : ℕ} {α : ℝ} (hα : ∃ q : ℚ, (q : ℝ) = α) :
    ¬ IsNormalInBase r α := by
  intro hnorm; have hr : 1 < r := hnorm.one_lt; have : NeZero r := ⟨by omega⟩
  obtain ⟨N₀, p, hp, hper⟩ := (isEventuallyPeriodicDigits_digits_fract_iff_rat hr α).mpr hα
  let β : ℝ := (r : ℝ) ^ N₀ * α
  have hβ_per : Function.Periodic (digits (Int.fract β) r) p := fun i ↦ by
    rw [digits_fract_pow_mul hr α N₀ (i + p), digits_fract_pow_mul hr α N₀ i,
      show i + p + N₀ = i + N₀ + p by ring]
    exact hper (i + N₀) (Nat.le_add_left N₀ i)
  have hβ_mod : ∀ j t : ℕ, digits (Int.fract β) r (j * p + t) = digits (Int.fract β) r t := by
    intro j t; induction j with
    | zero => simp
    | succ j ih => rw [show (j + 1) * p + t = (j * p + t) + p by ring, hβ_per, ih]
  let w₀ : Fin p → Fin r := fun t ↦ digits (Int.fract β) r (t : ℕ)
  let c : ℕ := Fin.radixBlockToNat w₀
  have hc_lt : c < r ^ p := Fin.radixBlockToNat_lt w₀
  have hrp : 1 < r ^ p := Nat.one_lt_pow hp.ne' hr
  let d : ℕ := (c + 1) % r ^ p
  have hd_lt : d < r ^ p := Nat.mod_lt _ (by omega)
  have hd_ne : d ≠ c := by
    dsimp [d]; by_cases hstep : c + 1 < r ^ p
    · rw [Nat.mod_eq_of_lt hstep]; omega
    · rw [show c + 1 = r ^ p by omega, Nat.mod_self]; omega
  have : NeZero (r ^ p) := ⟨by omega⟩
  have hdigits_const : ∀ j : ℕ, (digits (Int.fract β) (r ^ p) j : ℕ) = c := fun j ↦ by
    have hstep := digits_fract_pow_mul_pow hr hp β 0 j
    simp only [pow_zero, one_mul] at hstep; rw [hstep, Fin.val_radixBlockEquiv_apply]
    congr 1; ext t; exact congrArg Fin.val (hβ_mod j (t : ℕ))
  have hcnt_zero : ∀ J : ℕ, digitCount (r ^ p) β d J = 0 := fun J ↦ by
    rw [digitCount_eq_card_digits_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj; rw [hdigits_const j] at hj; exact hd_ne hj.symm
  have hlim := (hnorm.isSimplyNormal_pow_mul hp N₀).tendsto_digitCount_div hd_lt
  have hlim0 : Filter.Tendsto (fun J : ℕ ↦ (digitCount (r ^ p) β d J : ℝ) / (J : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [hcnt_zero, Nat.cast_zero, zero_div, tendsto_const_nhds]
  have hzero : (1 / ((r ^ p : ℕ) : ℝ)) = 0 := tendsto_nhds_unique hlim hlim0
  have hpos : (0 : ℝ) < 1 / ((r ^ p : ℕ) : ℝ) := by positivity
  linarith

/-- No rational number is normal in any base `r`. -/
theorem _root_.Rat.not_isNormalInBase (r : ℕ) (q : ℚ) : ¬ IsNormalInBase r (q : ℝ) :=
  not_isNormalInBase_of_rat ⟨q, rfl⟩

/-- No rational real number is absolutely normal. -/
theorem not_isAbsolutelyNormal_of_rat {α : ℝ} (hα : ∃ q : ℚ, (q : ℝ) = α) :
    ¬ IsAbsolutelyNormal α :=
  fun h ↦ not_isNormalInBase_of_rat hα (h.isNormalInBase one_lt_two)

/-- No rational number is absolutely normal. -/
theorem _root_.Rat.not_isAbsolutelyNormal (q : ℚ) : ¬ IsAbsolutelyNormal (q : ℝ) :=
  not_isAbsolutelyNormal_of_rat ⟨q, rfl⟩

/-- Greedy binary digits of `1 / 3` follow the alternating sequence `thirdBinaryDigits`. -/
theorem digits_one_third_two : digits (1 / 3 : ℝ) 2 = thirdBinaryDigits := by
  rw [← ofDigits_thirdBinaryDigits]
  exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_thirdBinaryDigits

private lemma card_filter_thirdBinaryDigits (d N : ℕ) (hd : d < 2) :
    ((Finset.range N).filter fun i ↦ (thirdBinaryDigits i : ℕ) = d).card =
      (N + (1 - d)) / 2 := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add,
      Nat.div_eq_of_lt (by omega : 1 - d < 2)]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hmem : N ∉ (Finset.range N).filter fun i ↦ (thirdBinaryDigits i : ℕ) = d :=
      fun h ↦ Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    by_cases hval : (thirdBinaryDigits N : ℕ) = d
    · simp only [hval, ↓reduceIte, Finset.card_insert_of_notMem hmem, ih]
      simp only [thirdBinaryDigits_apply] at hval; split_ifs at hval <;> simp at hval <;> omega
    · simp only [hval, ↓reduceIte, ih]
      simp only [thirdBinaryDigits_apply] at hval; split_ifs at hval <;> simp at hval <;> omega

/-- Separation witness: `1 / 3` is simply normal in base `2`. -/
theorem isSimplyNormal_two_one_third : IsSimplyNormal 2 (1 / 3 : ℝ) := by
  refine ⟨one_lt_two, fun b hb ↦ ?_⟩
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hcnt : ∀ N : ℕ, digitCount 2 (1 / 3 : ℝ) b N = (N + (2 - 1 - b)) / 2 := fun N ↦ by
    rw [digitCount_eq_card_digits_val, hfract, digits_one_third_two,
      card_filter_thirdBinaryDigits b N hb]
  simpa only [hcnt, Nat.cast_ofNat] using tendsto_residueCount_div (n := 2) (m := b) two_pos

private lemma one_third_digits_const {r : ℕ} [NeZero r] (hr : 1 < r) {c : ℕ} (hc : c < r)
    (hdiv : (c : ℝ) / ((r : ℝ) - 1) = 1 / 3) :
    digits (1 / 3 : ℝ) r = fun _ ↦ (⟨c, hc⟩ : Fin r) := by
  have hprop : IsProperDigits (fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r)) := fun N ↦ ⟨N, le_rfl, by
    dsimp only; by_contra hle; have heq : c = r - 1 := by omega
    have hr1 : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
    rw [heq, Nat.cast_sub hr.le, Nat.cast_one, div_self hr1] at hdiv; norm_num at hdiv⟩
  have hof : ofDigits (fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r)) = 1 / 3 := by
    simpa [hdiv] using ofDigits_eq_div_of_periodic hr Nat.zero_lt_one
      (a := fun _ : ℕ ↦ (⟨c, hc⟩ : Fin r)) (fun _ ↦ rfl)
  rw [← hof]; exact digits_ofDigits_of_isProperDigits hr hprop

private lemma not_isSimplyNormal_one_third_of_const_nz {r : ℕ} [NeZero r] (hr : 1 < r)
    {c : ℕ} (hc : c < r) (hc0 : c ≠ 0) (hdiv : (c : ℝ) / ((r : ℝ) - 1) = 1 / 3) :
    ¬ IsSimplyNormal r (1 / 3 : ℝ) := by
  intro hsn; have hdig := one_third_digits_const hr hc hdiv
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hcnt : ∀ N : ℕ, digitCount r (1 / 3 : ℝ) 0 N = 0 := fun N ↦ by
    rw [digitCount_eq_card_digits_val, hfract, hdig]; simp [hc0]
  have hlim := hsn.tendsto_digitCount_div (by omega : 0 < r)
  have hlim0 : Filter.Tendsto (fun N : ℕ ↦ (digitCount r (1 / 3 : ℝ) 0 N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by simp only [hcnt, Nat.cast_zero, zero_div, tendsto_const_nhds]
  have hzero : (1 / (r : ℝ)) = 0 := tendsto_nhds_unique hlim hlim0
  have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  linarith

/-- Greedy base-`4` digits of `1 / 3` are identically `1`. -/
theorem digits_one_third_four : digits (1 / 3 : ℝ) 4 = fun _ ↦ (1 : Fin 4) :=
  one_third_digits_const (by decide) (by decide) (by norm_num)

/-- Separation witness: `1 / 3` is not simply normal in base `4`. -/
theorem not_isSimplyNormal_four_one_third : ¬ IsSimplyNormal 4 (1 / 3 : ℝ) :=
  not_isSimplyNormal_one_third_of_const_nz (c := 1) (by decide) (by decide) one_ne_zero
    (by norm_num)

/-- Greedy base-`10` digits of `1 / 3` are identically `3`. -/
theorem digits_one_third_ten : digits (1 / 3 : ℝ) 10 = fun _ ↦ (3 : Fin 10) :=
  one_third_digits_const (by decide) (by decide) (by norm_num)

/-- Separation witness: `1 / 3` is not simply normal in base `10`. -/
theorem not_isSimplyNormal_ten_one_third : ¬ IsSimplyNormal 10 (1 / 3 : ℝ) :=
  not_isSimplyNormal_one_third_of_const_nz (c := 3) (by decide) (by decide) (by decide)
    (by norm_num)

/-- Separation witness: `1 / 3` is simply normal in base `2` yet not normal in base `2`. -/
theorem not_isNormalInBase_two_one_third : ¬ IsNormalInBase 2 (1 / 3 : ℝ) :=
  fun h ↦ not_isSimplyNormal_four_one_third (by simpa using h.isSimplyNormal_pow_mul two_pos 0)

end RationalObstruction

/-! ### Piatetski-Shapiro and Pillai normality criteria -/

section Criteria

private def piatBlockCount {b : ℕ} (m k : ℕ) (w : Fin k → Fin b)
    (u : Fin (m * k) → Fin b) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun j ↦
    ∀ t : Fin k, u ⟨j.val * k + t.val, by have := j.isLt; have := t.isLt; nlinarith⟩ = w t).card

private def blockSplitEquiv (b m k : ℕ) (hk : 0 < k) :
    (Fin (m * k) → Fin b) ≃ (Fin m → (Fin k → Fin b)) where
  toFun u j t := u ⟨j.val * k + t.val, by have := j.isLt; have := t.isLt; nlinarith⟩
  invFun v idx :=
    v ⟨idx.val / k, (Nat.div_lt_iff_lt_mul hk).mpr idx.isLt⟩ ⟨idx.val % k, Nat.mod_lt _ hk⟩
  left_inv u := funext fun idx ↦ congrArg u (Fin.ext (Nat.div_add_mod' idx.val k))
  right_inv v := funext fun j ↦ funext fun t ↦ by
    dsimp only; congr 1 <;> exact Fin.ext (by
      dsimp only; rw [mul_comm j.val k]
      first | rw [Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt, add_zero]
            | rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt])

private lemma piatBlockCount_eq_card_split {b m k : ℕ} (hk : 0 < k) (w : Fin k → Fin b)
    (u : Fin (m * k) → Fin b) :
    piatBlockCount m k w u =
      ((Finset.univ : Finset (Fin m)).filter fun j ↦ blockSplitEquiv b m k hk u j = w).card := by
  unfold piatBlockCount; refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  exact ⟨fun h ↦ funext h, fun h t ↦ congrFun h t⟩

private lemma sum_centered_indicator_eq_zero {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) (w : B) :
    ∑ x : B, ((if x = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hB0]; ring

private lemma sum_mul_centered_eq_zero_of_indep {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) {m : ℕ} (w : B) (j : Fin m)
    (g : (Fin m → B) → ℝ) (hg : ∀ v x, g (Function.update v j x) = g v) :
    ∑ v : Fin m → B,
      (((if v j = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) * g v) = 0 := by
  let e := Equiv.piSplitAt j (fun _ : Fin m ↦ B)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hfactor : ∀ (x : B) (v' : {i : Fin m // i ≠ j} → B),
      (((if e.symm (x, v') j = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) *
        g (e.symm (x, v'))) =
      (((if x = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) * g (e.symm (w, v'))) :=
    fun x v' ↦ by
      have hupd : Function.update (e.symm (w, v')) j x = e.symm (x, v') := funext fun i ↦ by
        if hi : i = j then subst hi; simp [e] else simp [e, Equiv.piSplitAt_symm_apply, hi]
      rw [show e.symm (x, v') j = x by simp [e], ← hupd, hg]
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_centered_indicator_eq_zero hB w, zero_mul]

private lemma card_bad_blocks_le {b m k : ℕ} (hb : 1 < b) (hm : 1 ≤ m) (hk : 0 < k)
    (w : Fin k → Fin b) {ε : ℝ} (hε : 0 < ε) :
    (((Finset.univ : Finset (Fin (m * k) → Fin b)).filter fun u ↦
        ε < |(piatBlockCount m k w u : ℝ) / (m : ℝ) - 1 / (b : ℝ) ^ k|).card : ℝ) ≤
      (b : ℝ) ^ (m * k) / ((m : ℝ) * ε ^ 2) := by
  let B := Fin k → Fin b; let p : ℝ := 1 / (b : ℝ) ^ k
  have hcardB : Fintype.card B = b ^ k := by simp [B]
  have hB_pos : 0 < Fintype.card B := by rw [hcardB]; exact pow_pos (by omega) k
  have hp_eq : p = 1 / (Fintype.card B : ℝ) := by simp [p, hcardB]
  let Y : Fin m → (Fin m → B) → ℝ := fun j v ↦ (if v j = w then (1 : ℝ) else 0) - p
  have hvar : ∑ v : Fin m → B, (∑ j : Fin m, Y j v) ^ 2 ≤ (m : ℝ) * (b : ℝ) ^ (m * k) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → B)))]
    have hinner : ∀ j₁ : Fin m,
        ∑ j₂ : Fin m, ∑ v : Fin m → B, Y j₁ v * Y j₂ v = ∑ v : Fin m → B, (Y j₁ v) ^ 2 :=
      fun j₁ ↦ Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ by
        simp only [Y, hp_eq]
        exact sum_mul_centered_eq_zero_of_indep hB_pos w j₁
          (fun v ↦ (if v j₂ = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ))
          fun v x ↦ by rw [Function.update_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ j₁) h) |>.trans (by simp [sq])
    simp_rw [hinner]
    have h0B : (0 : ℝ) ≤ 1 / (Fintype.card B : ℝ) := by positivity
    have h1B : 1 / (Fintype.card B : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hB_pos
    calc ∑ j₁ : Fin m, ∑ v : Fin m → B, (Y j₁ v) ^ 2
        ≤ ∑ _j₁ : Fin m, ∑ _v : Fin m → B, (1 : ℝ) := Finset.sum_le_sum fun j₁ _ ↦
            Finset.sum_le_sum fun v _ ↦ by
              have habs : |Y j₁ v| ≤ 1 := by
                simp only [Y, hp_eq]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
              rw [← sq_abs]; nlinarith [abs_nonneg (Y j₁ v)]
      _ = (m : ℝ) * (b : ℝ) ^ (m * k) := by simp [hcardB, ← pow_mul, mul_comm k m]
  let bad := (Finset.univ : Finset (Fin (m * k) → Fin b)).filter fun u ↦
    ε < |(piatBlockCount m k w u : ℝ) / (m : ℝ) - p|
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hε))]
  have hcheb : (bad.card : ℝ) * ((m : ℝ) * ε) ^ 2 ≤ (m : ℝ) * (b : ℝ) ^ (m * k) := calc
      (bad.card : ℝ) * ((m : ℝ) * ε) ^ 2 = ∑ _u ∈ bad, ((m : ℝ) * ε) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ bad, ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) ^ 2 :=
          Finset.sum_le_sum fun u hu ↦ by
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            rw [show (piatBlockCount m k w u : ℝ) / (m : ℝ) - p =
                ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) / (m : ℝ) by field_simp [hm_pos.ne'],
              abs_div, abs_of_pos hm_pos, lt_div_iff₀ hm_pos] at hu
            rw [← sq_abs ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p)]
            nlinarith [mul_pos hm_pos hε]
    _ ≤ ∑ u : Fin (m * k) → Fin b, ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ v : Fin m → B, (∑ j : Fin m, Y j v) ^ 2 := by
          rw [← Equiv.sum_comp (blockSplitEquiv b m k hk)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1; rw [piatBlockCount_eq_card_split hk]; simp [Y, Finset.sum_sub_distrib]
    _ ≤ (m : ℝ) * (b : ℝ) ^ (m * k) := hvar
  nlinarith

private lemma card_filter_shift_diff_le (P : ℕ → Prop) [DecidablePred P] (N s : ℕ) :
    |(((Finset.range N).filter fun i ↦ P (i + s)).card : ℝ) -
      (((Finset.range N).filter P).card : ℝ)| ≤ (s : ℝ) := by
  have hbij : ((Finset.range N).filter fun i ↦ P (i + s)).card =
      ((Finset.Ico s (N + s)).filter P).card := Finset.card_bij (fun i _ ↦ i + s)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
                   exact ⟨⟨by omega, by omega⟩, hi.2⟩)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      exact ⟨j - s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [Nat.sub_add_cancel hj.1.1] using hj.2⟩), by omega⟩)
  have hs1 : (Finset.Ico s (N + s)).filter P ⊆ (Finset.range N).filter P ∪ Finset.Ico N (N + s) :=
    fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at hx ⊢
      by_cases h : x < N <;> [exact Or.inl ⟨h, hx.2⟩; exact Or.inr ⟨by omega, hx.1.2⟩]
  have hs2 : (Finset.range N).filter P ⊆ (Finset.Ico s (N + s)).filter P ∪ Finset.range s :=
    fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hx ⊢
      by_cases h : s ≤ x <;> [exact Or.inl ⟨⟨h, by omega⟩, hx.2⟩; exact Or.inr (by omega)]
  have h1 : (((Finset.Ico s (N + s)).filter P).card : ℝ) ≤
      (((Finset.range N).filter P).card : ℝ) + s := by
    exact_mod_cast (Finset.card_le_card hs1).trans
      (by simpa using Finset.card_union_le ((Finset.range N).filter P) (Finset.Ico N (N + s)))
  have h2 : (((Finset.range N).filter P).card : ℝ) ≤
      (((Finset.Ico s (N + s)).filter P).card : ℝ) + s := by
    exact_mod_cast (Finset.card_le_card hs2).trans
      (by simpa using Finset.card_union_le ((Finset.Ico s (N + s)).filter P) (Finset.range s))
  rw [hbij, abs_le]; constructor <;> linarith

private lemma card_filter_win_mem_eq_sum_wordCount {b L : ℕ} [NeZero b] (y : ℝ)
    (bad : Finset (Fin L → Fin b)) (N' : ℕ) :
    ((Finset.range N').filter fun i ↦
      (fun t : Fin L ↦ digits (Int.fract y) b (i + t.val)) ∈ bad).card =
      ∑ u ∈ bad, wordCount b y u N' := by
  let a := digits (Int.fract y) b
  have hbiU : (Finset.range N').filter (fun i ↦ (fun t : Fin L ↦ a (i + t.val)) ∈ bad) =
      bad.biUnion fun u ↦ (Finset.range N').filter fun i ↦ ∀ t : Fin L, a (i + t.val) = u t := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    exact ⟨fun ⟨hi, hw⟩ ↦ ⟨fun t ↦ a (i + t.val), hw, hi, fun _ ↦ rfl⟩,
      fun ⟨u, hu, hi, hm⟩ ↦ ⟨hi, (funext hm : (fun t ↦ a (i + t.val)) = u) ▸ hu⟩⟩
  rw [hbiU, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    simp only [Finset.mem_filter] at h₁ h₂; exact hne (funext fun t ↦ (h₁.2 t).symm.trans (h₂.2 t))]
  exact Finset.sum_congr rfl fun u _ ↦ (wordCount_eq_card_digits y u N').symm

private lemma piat_shift_avg_err {b M n : ℕ} (a : ℕ → Fin b) (w : Fin n → Fin b)
    (m N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    let P : ℕ → Prop := fun j ↦ ∀ t : Fin n, a (j * n + m + t.val) = w t
    let win : ℕ → Fin (M * n) → Fin b := fun i t ↦ a (i + t.val)
    let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
    |S / ((M : ℝ) * (N : ℝ)) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| ≤
      (M : ℝ) / (N : ℝ) := by
  intro P win S
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hS_double : S = ∑ r : Fin M, (((Finset.range N).filter fun j ↦ P (j + r.val)).card : ℝ) := by
    have hterm : ∀ j : ℕ, (piatBlockCount M n w (win (j * n + m)) : ℝ) =
        ∑ r : Fin M, if P (j + r.val) then (1 : ℝ) else 0 := fun j ↦ by
      unfold piatBlockCount; rw [Finset.sum_boole]; congr 2; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, win, P]
      exact forall_congr' fun t ↦ by rw [show j * n + m + (r.val * n + t.val) =
        (j + r.val) * n + m + t.val by ring]
    dsimp only [S]; simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_boole _ _
  have hdiff : S / ((M : ℝ) * N) - (((Finset.range N).filter P).card : ℝ) / N =
      (∑ r : Fin M, ((((Finset.range N).filter fun j ↦ P (j + r.val)).card : ℝ) -
          (((Finset.range N).filter P).card : ℝ))) / ((M : ℝ) * N) := by
    rw [hS_double, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hM_pos.ne', hN_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hM_pos hN_pos)]
  exact (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun r _ ↦ (card_filter_shift_diff_le P N r.val).trans
      (show (r.val : ℝ) ≤ (M : ℝ) from by exact_mod_cast le_of_lt r.isLt)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    (mul_pos hM_pos hN_pos).le).trans_eq (by field_simp [hM_pos.ne', hN_pos.ne'])

private lemma piat_bad_avg_err {b M n N : ℕ} (hb : 1 < b) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (a : ℕ → Fin b) (w : Fin n → Fin b) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ := 1 / (b : ℝ) ^ n
    let bad : Finset (Fin (M * n) → Fin b) :=
      Finset.univ.filter fun u ↦ ε < |(piatBlockCount M n w u : ℝ) / (M : ℝ) - p|
    let win : ℕ → Fin (M * n) → Fin b := fun i t ↦ a (i + t.val)
    let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
    |S / ((M : ℝ) * (N : ℝ)) - p| ≤
      ε + (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ) := by
  intro p bad win S
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrew : S / ((M : ℝ) * N) - p =
      (∑ j ∈ Finset.range N, ((piatBlockCount M n w (win (j * n + m)) : ℝ) / M - p)) / N := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [S]; field_simp [hM_pos.ne', hN_pos.ne']
  have hpt : ∀ j : ℕ, |(piatBlockCount M n w (win (j * n + m)) : ℝ) / M - p| ≤
      ε + if win (j * n + m) ∈ bad then (1 : ℝ) else 0 := fun j ↦ by
    split_ifs with hj
    · have hbc1 : (piatBlockCount M n w (win (j * n + m)) : ℝ) / M ≤ 1 :=
        (div_le_one hM_pos).mpr <| by exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
      have hp1 : p ≤ 1 := (div_le_one (pow_pos (by positivity) n)).mpr <| by
        exact_mod_cast Nat.one_le_pow n b (by omega)
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ p by positivity,
        show (0 : ℝ) ≤ (piatBlockCount M n w (win (j * n + m)) : ℝ) / M by positivity]
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; linarith
  rw [hrew, abs_div, abs_of_pos hN_pos]
  calc _ ≤ (∑ j ∈ Finset.range N, |(piatBlockCount M n w (win (j * n + m)) : ℝ) / M - p|) / N :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN_pos.le
    _ ≤ (∑ j ∈ Finset.range N, (ε + if win (j * n + m) ∈ bad then (1 : ℝ) else 0)) / N :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hpt j) hN_pos.le
    _ = ε + (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / N := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_boole, add_div, mul_div_cancel_left₀ ε hN_pos.ne']

/-- **Piatetski-Shapiro's normality criterion**: if there exists a constant `C > 0` such that
for every word `w : Fin k → Fin r` of length `k ≥ 1` the asymptotic upper frequency of `w` in
base `r > 1` is eventually at most `C / r ^ k`, then `α` is normal in base `r`. -/
theorem piatetskiShapiro_isNormalInBase {r : ℕ} (hr : 1 < r) {α : ℝ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → Fin r,
      ∀ᶠ N : ℕ in Filter.atTop, (wordCount r α w N : ℝ) / (N : ℝ) ≤ C / (r : ℝ) ^ k) :
    IsNormalInBase r α := by
  have : NeZero r := ⟨by omega⟩; rw [isNormalInBase_iff]; refine ⟨hr, fun n hn m ↦ ?_⟩
  have hrn : 1 < r ^ n := one_lt_pow₀ hr (by omega); have : NeZero (r ^ n) := ⟨by omega⟩
  rw [isSimplyNormal_iff_fin hrn]; intro d
  let a := digits (Int.fract α) r; let w := (Fin.radixBlockEquiv r n).symm d
  let p : ℝ := 1 / (r : ℝ) ^ n
  rw [show 1 / ((r ^ n : ℕ) : ℝ) = p by simp [p], Metric.tendsto_atTop]; intro η hη
  let ε : ℝ := η / 3; have hε : 0 < ε := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 : ℝ) (((n : ℝ) + 1) * C / ε ^ 3))
  have hM_ge : 1 ≤ M := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM_gt)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hCM : ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) < ε := by
    rw [div_lt_iff₀ (mul_pos hM_pos (sq_pos_of_pos hε))]
    nlinarith [(div_lt_iff₀ (pow_pos hε 3)).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt),
      pow_succ ε 2]
  let bad : Finset (Fin (M * n) → Fin r) :=
    Finset.univ.filter fun u ↦ ε < |(piatBlockCount M n w u : ℝ) / (M : ℝ) - p|
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset bad).mpr
    fun u _ ↦ hbound (M * n) (Nat.mul_pos hM_ge hn) u)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨max (max N₀ N₁) (max m 1), fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hNm : m ≤ N := by omega
  have hN1' : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_div : (M : ℝ) / N < ε := (div_lt_iff₀ hN_pos).mpr <| by
    linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1))]
  let P : ℕ → Prop := fun j ↦ ∀ t : Fin n, a (j * n + m + t.val) = w t
  have hdc_eq :
      digitCount (r ^ n) ((r : ℝ) ^ m * α) (d : ℕ) N = ((Finset.range N).filter P).card := by
    rw [digitCount_eq_card_digits]; congr 1; ext j; simp only [Finset.mem_filter, P]
    refine and_congr_right fun _ ↦ ?_; rw [digits_fract_pow_mul_pow hr hn α m j]
    exact ⟨fun h t ↦ by simpa [w, a] using congrArg (fun x ↦ (Fin.radixBlockEquiv r n).symm x t) h,
      fun h ↦ by have hf : (fun t : Fin n ↦ a (j * n + m + t.val)) = w := funext h; simp [a, hf, w]⟩
  let win : ℕ → Fin (M * n) → Fin r := fun i t ↦ a (i + t.val)
  let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
  let N' : ℕ := N * n + m
  have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.mpr (by have := Nat.mul_pos hN1' hn; omega)
  have hN'_ratio : (N' : ℝ) / N ≤ (n : ℝ) + 1 := (div_le_iff₀ hN_pos).mpr <| by
    have hmR : (m : ℝ) ≤ N := by exact_mod_cast hNm
    have hN'R : (N' : ℝ) = N * n + m := by push_cast [N']; ring
    linarith
  have hbad_inj : ((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card ≤
      ((Finset.range N').filter fun i ↦ win i ∈ bad).card :=
    Finset.card_le_card_of_injOn (fun j ↦ j * n + m)
      (fun j hj ↦ by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
                     exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hj.1 hn) m, hj.2⟩)
      (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h))
  have hbad_freq : (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / N ≤
      ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) := by
    have h1 : (((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / N' ≤
        C / ((M : ℝ) * ε ^ 2) := by
      have hN'_ge : N₀ ≤ N' := by have := Nat.le_mul_of_pos_right N hn; omega
      rw [card_filter_win_mem_eq_sum_wordCount α bad N', Nat.cast_sum, Finset.sum_div]
      calc ∑ u ∈ bad, (wordCount r α u N' : ℝ) / N'
          ≤ (bad.card : ℝ) * (C / (r : ℝ) ^ (M * n)) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                Finset.sum_le_sum fun u hu ↦ hN₀ N' hN'_ge u hu
        _ ≤ ((r : ℝ) ^ (M * n) / ((M : ℝ) * ε ^ 2)) * (C / (r : ℝ) ^ (M * n)) :=
              mul_le_mul_of_nonneg_right (card_bad_blocks_le hr hM_ge hn w hε) (by positivity)
        _ = C / ((M : ℝ) * ε ^ 2) := by
              have hrmn : (r : ℝ) ^ (M * n) ≠ 0 := pow_ne_zero (M * n) (by positivity)
              field_simp [hrmn, hM_pos.ne', hε.ne']
    calc (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / N
        ≤ ((N' : ℝ) / N) * ((((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / N') := by
            rw [show ((N' : ℝ) / N) *
                ((((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / N') =
                (((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / N by
              field_simp [hN_pos.ne', hN'_pos.ne']]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hbad_inj) hN_pos.le
      _ ≤ ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) := by
            simpa [mul_div_assoc] using mul_le_mul hN'_ratio h1 (by positivity) (by positivity)
  rw [Real.dist_eq, hdc_eq]
  have htri : |(((Finset.range N).filter P).card : ℝ) / N - p| ≤
      |S / ((M : ℝ) * N) - (((Finset.range N).filter P).card : ℝ) / N| +
        |S / ((M : ℝ) * N) - p| := by
    rw [abs_sub_comm (S / ((M : ℝ) * N))]; exact abs_sub_le _ _ _
  have h3ε : 3 * ε = η := by dsimp only [ε]; ring
  linarith [piat_shift_avg_err a w m N hM_ge hN1', piat_bad_avg_err hr hM_ge hN1' a w m hε]

/-- Finite-word asymptotic frequency characterization of base-`r` normality. -/
theorem isNormalInBase_iff_wordCount (r : ℕ) (α : ℝ) :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → Fin r,
        Filter.Tendsto (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ) ^ k)) := by
  refine ⟨fun h ↦ ⟨h.one_lt, fun k _ w ↦ h.tendsto_wordCount_div w⟩, fun ⟨hr, hw⟩ ↦ ?_⟩
  refine piatetskiShapiro_isNormalInBase hr (by positivity : (0 : ℝ) < 2) fun k hk w ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hw k hk w) (1 / (r : ℝ) ^ k) (by positivity)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hdist := hN₀ N hN; rw [Real.dist_eq, abs_lt] at hdist
  have h2 : (1 : ℝ) / (r : ℝ) ^ k + 1 / (r : ℝ) ^ k = 2 / (r : ℝ) ^ k := by ring
  linarith

/-- Finite-word asymptotic frequency characterization of base-`r` normality when `1 < r`. -/
theorem isNormalInBase_iff_wordCount_of_one_lt {r : ℕ} (hr : 1 < r) (α : ℝ) :
    IsNormalInBase r α ↔
      ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → Fin r,
        Filter.Tendsto (fun N : ℕ ↦ (wordCount r α w N : ℝ) / (N : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ) ^ k)) := by
  rw [isNormalInBase_iff_wordCount, and_iff_right hr]

private lemma add_lt_succ_mul {K n i t : ℕ} (hi : i < K * n) (ht : t < n) :
    i + t < (K + 1) * n := by nlinarith

private lemma card_filter_match_at {b K n i : ℕ} (hi : i < K * n) (w : Fin n → Fin b) :
    ((Finset.univ : Finset (Fin ((K + 1) * n) → Fin b)).filter fun u ↦
        ∀ t : Fin n, u ⟨i + t.val, add_lt_succ_mul hi t.isLt⟩ = w t).card =
      b ^ ((K + 1) * n - n) := by
  classical
  let L : ℕ := (K + 1) * n; let Q : Fin L → Prop := fun k ↦ i ≤ k.val ∧ k.val < i + n
  have hL : L = K * n + n := by dsimp [L]; ring
  have heQ : {k : Fin L // Q k} ≃ Fin n :=
    ⟨fun k ↦ ⟨k.val.val - i, by have := k.property.2; omega⟩,
     fun t ↦ ⟨⟨i + t.val, add_lt_succ_mul hi t.isLt⟩,
       ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt i⟩⟩,
     fun k ↦ Subtype.ext (Fin.ext (Nat.add_sub_cancel' k.property.1)),
     fun t ↦ Fin.ext (Nat.add_sub_cancel_left i t.val)⟩
  have hcardC : Fintype.card {k : Fin L // ¬ Q k} = L - n := by
    have hc := Fintype.card_subtype_compl Q
    rwa [Fintype.card_fin, Fintype.card_congr heQ, Fintype.card_fin] at hc
  have hbij : ((Finset.univ : Finset (Fin L → Fin b)).filter fun u ↦
        ∀ t : Fin n, u ⟨i + t.val, add_lt_succ_mul hi t.isLt⟩ = w t).card =
      (Finset.univ : Finset ({k : Fin L // ¬ Q k} → Fin b)).card := by
    refine Finset.card_bij (fun u _ k ↦ u k.val) (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ h₁ u₂ h₂ heq ↦ funext fun k ↦ ?_) (fun g _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      by_cases hk : Q k
      · let t : Fin n := ⟨k.val - i, by have := hk.2; omega⟩
        rw [← show (⟨i + t.val, add_lt_succ_mul hi t.isLt⟩ : Fin L) = k from
          Fin.ext (Nat.add_sub_cancel' hk.1), h₁ t, h₂ t]
      · exact congrFun heq ⟨k, hk⟩
    · refine ⟨fun k ↦ if hk : Q k then w ⟨k.val - i, by have := hk.2; omega⟩ else g ⟨k, hk⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ ?_⟩),
        funext fun k ↦ by dsimp only; simp [k.property]⟩
      have hk : Q ⟨i + t.val, add_lt_succ_mul hi t.isLt⟩ :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt i⟩
      dsimp only; simp [hk]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardC]

private lemma wordCount_block_upper_bound {r : ℕ} [NeZero r] (α : ℝ) {K n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin r) (N : ℕ) :
    let L : ℕ := (K + 1) * n
    let occIn : (Fin L → Fin r) → ℕ := fun u ↦ ((Finset.univ : Finset (Fin (K * n))).filter
      fun i ↦ ∀ t : Fin n, u ⟨i.val + t.val, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card
    let blk : ℕ → (Fin L → Fin r) := fun j t ↦ digits (Int.fract α) r (j * L + (t : ℕ))
    wordCount r α w N ≤ ∑ j ∈ Finset.range (N / L), occIn (blk j) + (N / L) * n + L := by
  classical
  intro L occIn blk; have hL_pos : 0 < L := by dsimp [L]; nlinarith
  let J : ℕ := N / L
  let P : ℕ → Prop := fun p ↦ ∀ t : Fin n, digits (Int.fract α) r (p + t.val) = w t
  let A : Finset (ℕ × Fin (K * n)) := (Finset.range J ×ˢ Finset.univ).filter fun ji ↦
    ∀ t : Fin n, digits (Int.fract α) r (ji.1 * L + ji.2.val + t.val) = w t
  have hS_eq : ∑ j ∈ Finset.range J, occIn (blk j) = A.card := by
    simp only [A, occIn, blk, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [add_assoc]
  rw [wordCount_eq_card_digits, hS_eq]
  let S₁ := (Finset.range N).filter fun p ↦ P p ∧ p < J * L ∧ p % L < K * n
  let S₂ := (Finset.range N).filter fun p ↦ p < J * L ∧ K * n ≤ p % L
  let S₃ := (Finset.range N).filter fun p ↦ J * L ≤ p
  have hsub : (Finset.range N).filter P ⊆ S₁ ∪ (S₂ ∪ S₃) := fun p hp ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_range] at hp ⊢
    by_cases h1 : p < J * L
    · by_cases h2 : p % L < K * n <;>
        [exact Or.inl ⟨hp.1, hp.2, h1, h2⟩; exact Or.inr (Or.inl ⟨hp.1, h1, Nat.le_of_not_lt h2⟩)]
    · exact Or.inr (Or.inr ⟨hp.1, Nat.le_of_not_lt h1⟩)
  have hc1 : S₁.card ≤ A.card := by
    rcases Nat.eq_zero_or_pos K with rfl | hK; · simp [S₁]
    refine Finset.card_le_card_of_injOn (t := A)
      (fun p ↦ (p / L, ⟨min (p % L) (K * n - 1), by have := Nat.mul_pos hK hn; omega⟩))
      (fun p hp ↦ by
        simp only [S₁, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_univ, and_true] at hp ⊢
        refine ⟨(Nat.div_lt_iff_lt_mul hL_pos).mpr hp.2.2.1, fun t ↦ ?_⟩
        rw [min_eq_left (by omega : p % L ≤ K * n - 1),
          show p / L * L + p % L = p by rw [Nat.mul_comm, Nat.div_add_mod]]; exact hp.2.1 t)
      (fun p₁ h1 p₂ h2 heq ↦ by
        simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
        have hm := congrArg (fun x : ℕ × Fin (K * n) ↦ x.2.val) heq; dsimp only at hm
        rw [min_eq_left (by omega), min_eq_left (by omega)] at hm
        rw [← Nat.div_add_mod p₁ L, ← Nat.div_add_mod p₂ L, (Prod.mk.inj heq).1, hm])
  have hc2 : S₂.card ≤ J * n := (Finset.card_le_card_of_injOn
    (t := Finset.range J ×ˢ Finset.range n) (fun p ↦ (p / L, p % L - K * n))
    (fun p hp ↦ by
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Finset.mem_product] at hp ⊢
      have := Nat.mod_lt p hL_pos; have : L = K * n + n := by dsimp [L]; ring
      exact ⟨(Nat.div_lt_iff_lt_mul hL_pos).mpr hp.2.1, by omega⟩)
    (fun p₁ h1 p₂ h2 heq ↦ by
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hsm : p₁ % L - K * n = p₂ % L - K * n := (Prod.mk.inj heq).2
      rw [← Nat.div_add_mod p₁ L, ← Nat.div_add_mod p₂ L, (Prod.mk.inj heq).1,
        show p₁ % L = p₂ % L by omega])).trans_eq (by simp)
  have hc3 : S₃.card ≤ L := (Finset.card_le_card_of_injOn (t := Finset.range L) (fun p ↦ p - J * L)
    (fun p hp ↦ by
      simp only [S₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hlt : N < J * L + L := by have := Nat.lt_mul_div_succ N hL_pos; dsimp [J]; nlinarith
      omega)
    (fun p₁ h1 p₂ h2 heq ↦ by
      simp only [S₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      dsimp only at heq; omega)).trans_eq (Finset.card_range L)
  calc ((Finset.range N).filter P).card ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
    _ ≤ S₁.card + (S₂.card + S₃.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le S₂ S₃) _)
    _ ≤ A.card + J * n + L := by omega

/-- **Pillai's criterion (forward direction)**: if `1 < r` and `α` is simply normal in every
power base `r ^ k` (`k > 0`), then `α` is normal in base `r`. -/
theorem isNormalInBase_of_forall_isSimplyNormal_pow {r : ℕ} (hr : 1 < r) {α : ℝ}
    (h : ∀ k : ℕ, 0 < k → IsSimplyNormal (r ^ k) α) : IsNormalInBase r α := by
  classical
  have : NeZero r := ⟨by omega⟩
  refine piatetskiShapiro_isNormalInBase hr (by positivity : (0 : ℝ) < 2) fun n hn w ↦ ?_
  have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := by positivity
  let ε : ℝ := 1 / (4 * (r : ℝ) ^ n); have hε : 0 < ε := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
  let K : ℕ := K₀ + 1; let L : ℕ := (K + 1) * n
  have hK_bound : (1 : ℝ) / ((K : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity) (by push_cast [K]; linarith)).trans_lt hK₀
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  let occIn : (Fin L → Fin r) → ℕ := fun u ↦ ((Finset.univ : Finset (Fin (K * n))).filter
    fun i ↦ ∀ t : Fin n, u ⟨i.val + t.val, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card
  let blk : ℕ → (Fin L → Fin r) := fun j t ↦ digits (Int.fract α) r (j * L + (t : ℕ))
  let S : ℕ → ℕ := fun J ↦ ∑ j ∈ Finset.range J, occIn (blk j)
  have hsum_occ : ∑ u : Fin L → Fin r, (occIn u : ℝ) = (K * n : ℝ) * (r : ℝ) ^ (L - n) := by
    have hcomm : ∑ u : Fin L → Fin r, (occIn u : ℝ) = ∑ i : Fin (K * n),
        (((Finset.univ : Finset (Fin L → Fin r)).filter fun u ↦
          ∀ t : Fin n, u ⟨i.val + t.val, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card : ℝ) := by
      simp_rw [occIn, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hcomm]; simp_rw [show ∀ i : Fin (K * n), (((Finset.univ : Finset (Fin L → Fin r)).filter
      fun u ↦ ∀ t : Fin n, u ⟨i.val + t.val, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card : ℝ) =
      (r : ℝ) ^ (L - n) from fun i ↦ by
        exact_mod_cast card_filter_match_at (b := r) (K := K) (n := n) i.isLt w]
    simp [nsmul_eq_mul, Nat.cast_mul]
  have hS_eq : ∀ J : ℕ, (S J : ℝ) =
      ∑ u : Fin L → Fin r, (occIn u : ℝ) * (digitCount (r ^ L) α (Fin.radixBlockToNat u) J : ℝ) :=
    fun J ↦ by
      dsimp [S]; rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := blk)
        (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ (occIn (blk j) : ℝ))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
        nsmul_eq_mul, mul_comm, digitCount_eq_card_digits_val]
      congr 2; refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      have hdig := digits_fract_pow_mul_pow hr hL_pos α 0 j
      simp only [pow_zero, one_mul, add_zero] at hdig
      rw [hdig, Fin.val_radixBlockEquiv_apply]
      exact ⟨congrArg Fin.radixBlockToNat, fun heq ↦ Fin.radixBlockToNat_injective heq⟩
  have hSJ_lim : Filter.Tendsto (fun J : ℕ ↦ (S J : ℝ) / J) Filter.atTop
      (nhds ((K * n : ℝ) / (r : ℝ) ^ n)) := by
    rw [show (fun J : ℕ ↦ (S J : ℝ) / J) = fun J : ℕ ↦ ∑ u : Fin L → Fin r,
        (occIn u : ℝ) * ((digitCount (r ^ L) α (Fin.radixBlockToNat u) J : ℝ) / J) by
      ext J; rw [hS_eq J, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin L → Fin r)) fun u _ ↦ by
      simpa only [Nat.cast_pow] using (tendsto_const_nhds (x := (occIn u : ℝ))).mul
        ((h L hL_pos).tendsto_digitCount_div (Fin.radixBlockToNat_lt u))
    have hpow : (r : ℝ) ^ L = (r : ℝ) ^ n * (r : ℝ) ^ (L - n) := by
      rw [← pow_add, Nat.add_sub_cancel' (by dsimp [L]; nlinarith)]
    have hneL : (r : ℝ) ^ (L - n) ≠ 0 := by positivity
    rwa [← Finset.sum_mul, hsum_occ, hpow,
      show (K * n : ℝ) * ((r : ℝ) ^ (L - n) : ℝ) * (1 / ((r : ℝ) ^ n * (r : ℝ) ^ (L - n))) =
        (K * n : ℝ) / (r : ℝ) ^ n by field_simp [hrn_pos.ne', hneL]] at hlim
  have hdiv_top : Filter.Tendsto (fun N : ℕ ↦ N / L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B * L, fun N hN ↦ (Nat.le_div_iff_mul_le hL_pos).mpr hN⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hSJ_lim.comp hdiv_top) ((L : ℝ) * ε) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ ↦ (L : ℝ) / N) Filter.atTop (nhds 0)) ε hε
  refine Filter.eventually_atTop.mpr ⟨max L (max N₁ N₂), fun N hN ↦ ?_⟩
  have hNL : L ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hL_pos hNL)
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hJN_le : ((N / L : ℕ) : ℝ) / N ≤ 1 / L := by
    rw [div_le_div_iff₀ hN_pos hL_posR, one_mul]; exact_mod_cast Nat.div_mul_le_self N L
  have hS_close := hN₁ N hN1; have hL_close := hN₂ N hN2
  dsimp only [Function.comp_def] at hS_close
  rw [Real.dist_eq, abs_lt] at hS_close; rw [Real.dist_eq, sub_zero, abs_lt] at hL_close
  have hLR : (L : ℝ) = ((K : ℝ) + 1) * n := by push_cast [L]; ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hK1_0 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hS_div : (S (N / L) : ℝ) / N ≤ 1 / (r : ℝ) ^ n + ε := by
    have hJ0 : ((N / L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hNL hL_pos).ne'
    have hS_step : (S (N / L) : ℝ) / N ≤ ((K * n : ℝ) / (r : ℝ) ^ n + (L : ℝ) * ε) * (1 / L) := by
      rw [show (S (N / L) : ℝ) / N = ((S (N / L) : ℝ) / ((N / L : ℕ) : ℝ)) *
          (((N / L : ℕ) : ℝ) / N) by field_simp [hJ0, hN_pos.ne']]
      exact mul_le_mul (by linarith [hS_close.2]) hJN_le (by positivity) (by positivity)
    have hK_le : ((K * n : ℝ) / (r : ℝ) ^ n + (L : ℝ) * ε) * (1 / L) =
        ((K : ℝ) / ((K : ℝ) + 1)) * (1 / (r : ℝ) ^ n) + ε := by
      rw [hLR]; field_simp [hL_posR.ne', hn0, hK1_0, hrn_pos.ne']
    have hKK1_le : ((K : ℝ) / ((K : ℝ) + 1)) * (1 / (r : ℝ) ^ n) ≤ 1 / (r : ℝ) ^ n :=
      mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  have hJn_le : ((N / L : ℕ) : ℝ) * n / N ≤ ε :=
    (show ((N / L : ℕ) : ℝ) * n / N = (((N / L : ℕ) : ℝ) / N) * n by ring).trans_le <|
      (mul_le_mul_of_nonneg_right hJN_le (by positivity)).trans <|
        (show (1 / (L : ℝ)) * n = 1 / ((K : ℝ) + 1) by rw [hLR]; field_simp [hn0, hK1_0]).trans_le
          hK_bound.le
  have hbnd : (wordCount r α w N : ℝ) ≤ (S (N / L) : ℝ) + ((N / L : ℕ) : ℝ) * n + L := by
    exact_mod_cast wordCount_block_upper_bound α hn w N
  have hdiv_all :
      (wordCount r α w N : ℝ) / N ≤ (S (N / L) : ℝ) / N + ((N / L : ℕ) : ℝ) * n / N + L / N := by
    simpa [add_div] using div_le_div_of_nonneg_right hbnd hN_pos.le
  have h4ε : 3 * ε ≤ 1 / (r : ℝ) ^ n := by
    have : (0 : ℝ) < 1 / (r : ℝ) ^ n := by positivity
    rw [show 3 * ε = (3 / 4 : ℝ) * (1 / (r : ℝ) ^ n) by dsimp [ε]; ring]; linarith
  have h2r : (1 : ℝ) / (r : ℝ) ^ n + 1 / (r : ℝ) ^ n = 2 / (r : ℝ) ^ n := by ring
  linarith

/-- **Pillai's criterion**: `α` is normal in base `r` if and only if `1 < r` and `α` is simply
normal in every power base `r ^ k` (`k > 0`). -/
theorem isNormalInBase_iff_forall_isSimplyNormal_pow (r : ℕ) (α : ℝ) :
    IsNormalInBase r α ↔ 1 < r ∧ ∀ k : ℕ, 0 < k → IsSimplyNormal (r ^ k) α :=
  ⟨fun h ↦ ⟨h.one_lt, fun k hk ↦ by
      simpa only [pow_zero, one_mul] using h.isSimplyNormal_pow_mul hk 0⟩,
    fun ⟨hr, h⟩ ↦ isNormalInBase_of_forall_isSimplyNormal_pow hr h⟩

end Criteria

end Real
