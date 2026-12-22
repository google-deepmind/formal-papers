module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted Large Schröder Sequences and First-Return Cauchy Convolution

This module develops the 4-color height-weighted Large Schröder dynamic-programming array, its
return sequence, the first-return Cauchy-convolution recurrence, and the formal reciprocal
Cauchy-convolution identities over a field:

1. **Height-periodic step weights and DP array**: 2-periodic height-indexed up-step weights
   `Combinatorics.schroederU` and horizontal-step weights `Combinatorics.schroederE`, together with
   the horizontal-span dynamic-programming array `Combinatorics.schroederDP`, support vanishing
   above the diagonal, and parity vanishing.
2. **Return sequence and first-return convolution**: the weighted Large Schröder return sequence
   `Combinatorics.schroederSeq` and its color-swapped first-return convolution identity
   `Combinatorics.schroederSeq_first_return` (`Combinatorics.schroederSeq_succ`).
3. **Reciprocal Cauchy-convolution identities**: the formal reciprocal sequence
   `Combinatorics.schroederRecip` and its left and right Cauchy-convolution identities with
   `Combinatorics.schroederSeq`.

## Main declarations

* `Combinatorics.schroederU`, `Combinatorics.schroederE`, `Combinatorics.schroederDP`,
  `Combinatorics.schroederSeq`: 4-color Large Schröder step weights, DP array, and return sequence.
* `Combinatorics.schroederSeq_succ`, `Combinatorics.schroederSeq_first_return`: color-swapped
  first-return convolution identities.
* `Combinatorics.schroederRecip`, `Combinatorics.sum_schroederRecip_mul_schroederSeq`,
  `Combinatorics.sum_schroederSeq_mul_schroederRecip`: reciprocal formal power series coefficients
  and Cauchy inverse identities.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

section WeightsAndDP

variable {F : Type*} [Field F]

/-- Height-indexed up-step weight `(y₀ * y₂)⁻¹ ^ ((y + 1) / 2) * (y₁ * y₃)⁻¹ ^ (y / 2)` for
4-color weighted Large Schröder paths at height `y : ℕ`. -/
def schroederU (y₀ y₁ y₂ y₃ : F) (y : ℕ) : F :=
  (y₀ * y₂)⁻¹ ^ ((y + 1) / 2) * (y₁ * y₃)⁻¹ ^ (y / 2)

/-- Definitional formula for `Combinatorics.schroederU`. -/
theorem schroederU_def (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederU y₀ y₁ y₂ y₃ y = (y₀ * y₂)⁻¹ ^ ((y + 1) / 2) * (y₁ * y₃)⁻¹ ^ (y / 2) := by rfl

@[simp, grind =]
theorem schroederU_zero (y₀ y₁ y₂ y₃ : F) : schroederU y₀ y₁ y₂ y₃ 0 = 1 := by
  simp [schroederU_def]

@[simp, grind =]
theorem schroederU_one (y₀ y₁ y₂ y₃ : F) : schroederU y₀ y₁ y₂ y₃ 1 = (y₀ * y₂)⁻¹ := by
  simp [schroederU_def]

@[simp, grind =]
theorem schroederU_two (y₀ y₁ y₂ y₃ : F) :
    schroederU y₀ y₁ y₂ y₃ 2 = (y₀ * y₂)⁻¹ * (y₁ * y₃)⁻¹ := by
  simp [schroederU_def, show (2 + 1) / 2 = 1 by decide]

/-- Every height weight `schroederU y₀ y₁ y₂ y₃ y` is nonzero when `y₀, y₁, y₂, y₃` are nonzero. -/
theorem schroederU_ne_zero {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (y : ℕ) :
    schroederU y₀ y₁ y₂ y₃ y ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hy₀ hy₂)))
    (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hy₁ hy₃)))

/-- Shifting height by `1` in `schroederU` factors out `schroederU _ _ _ _ 1` and swaps colors. -/
theorem schroederU_succ (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederU y₀ y₁ y₂ y₃ (y + 1) = schroederU y₀ y₁ y₂ y₃ 1 * schroederU y₁ y₀ y₃ y₂ y := by
  rw [schroederU_def, schroederU_one, schroederU_def, show (y + 1 + 1) / 2 = y / 2 + 1 by omega,
    pow_succ]; ring

/-- Even-height step-ratio identity `u(2m) = y₀ * y₂ * u(2m + 1)` when `y₀ ≠ 0` and `y₂ ≠ 0`. -/
theorem schroederU_two_mul {y₀ y₁ y₂ y₃ : F} (hy₀ : y₀ ≠ 0) (hy₂ : y₂ ≠ 0) (m : ℕ) :
    schroederU y₀ y₁ y₂ y₃ (2 * m) = y₀ * y₂ * schroederU y₀ y₁ y₂ y₃ (2 * m + 1) := by
  have hmul : (y₀ * y₂) * (y₀ * y₂)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hy₀ hy₂)
  rw [schroederU_def, schroederU_def, show (2 * m + 1) / 2 = m by omega,
    show (2 * m) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ']
  linear_combination (y₀ * y₂)⁻¹ ^ m * (y₁ * y₃)⁻¹ ^ m * hmul.symm

/-- Odd-height step-ratio identity `u(2m + 1) = y₁ * y₃ * u(2m + 2)` when `y₁ ≠ 0` and `y₃ ≠ 0`. -/
theorem schroederU_two_mul_add_one {y₀ y₁ y₂ y₃ : F} (hy₁ : y₁ ≠ 0) (hy₃ : y₃ ≠ 0) (m : ℕ) :
    schroederU y₀ y₁ y₂ y₃ (2 * m + 1) = y₁ * y₃ * schroederU y₀ y₁ y₂ y₃ (2 * m + 2) := by
  have hmul : (y₁ * y₃) * (y₁ * y₃)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hy₁ hy₃)
  rw [schroederU_def, schroederU_def, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega, show (2 * m + 2 + 1) / 2 = m + 1 by omega, pow_succ']
  linear_combination (y₀ * y₂)⁻¹ ^ (m + 1) * (y₁ * y₃)⁻¹ ^ m * hmul.symm

/-- Parity-combined step-ratio identity `u(y) = (if Even y then y₀ * y₂ else y₁ * y₃) * u(y + 1)`
when all four color parameters are nonzero. -/
theorem schroederU_eq_mul_succ {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (y : ℕ) :
    schroederU y₀ y₁ y₂ y₃ y =
      (if Even y then y₀ * y₂ else y₁ * y₃) * schroederU y₀ y₁ y₂ y₃ (y + 1) := by
  rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [← two_mul, schroederU_two_mul hy₀ hy₂ m]
  · have hnot : ¬ Even (2 * m + 1) := by simp
    simp [hnot, schroederU_two_mul_add_one hy₁ hy₃ m]

/-- Height-indexed horizontal-step weight
`schroederU y₀ y₁ y₂ y₃ y * (if y % 2 = 0 then y₁ else y₀)` for 4-color Large Schröder paths. -/
def schroederE (y₀ y₁ y₂ y₃ : F) (y : ℕ) : F :=
  schroederU y₀ y₁ y₂ y₃ y * (if y % 2 = 0 then y₁ else y₀)

/-- Definitional formula for `Combinatorics.schroederE`. -/
theorem schroederE_def (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederE y₀ y₁ y₂ y₃ y = schroederU y₀ y₁ y₂ y₃ y * (if y % 2 = 0 then y₁ else y₀) := by
  rfl

@[simp, grind =]
theorem schroederE_zero (y₀ y₁ y₂ y₃ : F) : schroederE y₀ y₁ y₂ y₃ 0 = y₁ := by
  simp [schroederE_def]

@[simp, grind =]
theorem schroederE_one (y₀ y₁ y₂ y₃ : F) : schroederE y₀ y₁ y₂ y₃ 1 = (y₀ * y₂)⁻¹ * y₀ := by
  simp [schroederE_def]

/-- Shifting height by `1` in `schroederE` factors out `schroederU _ _ _ _ 1` and swaps colors. -/
theorem schroederE_succ (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederE y₀ y₁ y₂ y₃ (y + 1) = schroederU y₀ y₁ y₂ y₃ 1 * schroederE y₁ y₀ y₃ y₂ y := by
  rw [schroederE_def, schroederE_def, schroederU_succ, mul_assoc]; congr 2
  by_cases hy : y % 2 = 0
  · simp [hy, show (y + 1) % 2 ≠ 0 by omega]
  · simp [hy, show (y + 1) % 2 = 0 by omega]

/-- Dynamic-programming array for 4-color weighted Large Schröder paths of horizontal span `dx`
starting at height `y` and terminating at `(0, 0)`. -/
def schroederDP (y₀ y₁ y₂ y₃ : F) : ℕ → ℕ → F
  | 0, y => if y = 0 then 1 else 0
  | 1, y => if y = 1 then 1 else 0
  | dx + 2, y =>
    schroederU y₀ y₁ y₂ y₃ y * schroederDP y₀ y₁ y₂ y₃ (dx + 1) (y + 1) +
      (if 1 ≤ y then schroederDP y₀ y₁ y₂ y₃ (dx + 1) (y - 1) else 0) +
      schroederE y₀ y₁ y₂ y₃ y * schroederDP y₀ y₁ y₂ y₃ dx y

@[simp, grind =]
theorem schroederDP_zero (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederDP y₀ y₁ y₂ y₃ 0 y = if y = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem schroederDP_one (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    schroederDP y₀ y₁ y₂ y₃ 1 y = if y = 1 then 1 else 0 := by rfl

/-- Step recurrence unfolding `schroederDP` at horizontal span `dx + 2`. -/
theorem schroederDP_add_two (y₀ y₁ y₂ y₃ : F) (dx y : ℕ) :
    schroederDP y₀ y₁ y₂ y₃ (dx + 2) y =
      schroederU y₀ y₁ y₂ y₃ y * schroederDP y₀ y₁ y₂ y₃ (dx + 1) (y + 1) +
        (if 1 ≤ y then schroederDP y₀ y₁ y₂ y₃ (dx + 1) (y - 1) else 0) +
        schroederE y₀ y₁ y₂ y₃ y * schroederDP y₀ y₁ y₂ y₃ dx y := by rfl

/-- Support bound: `schroederDP` vanishes above the main diagonal `dx < y`. -/
theorem schroederDP_eq_zero_of_gt (y₀ y₁ y₂ y₃ : F) :
    ∀ {dx y : ℕ}, dx < y → schroederDP y₀ y₁ y₂ y₃ dx y = 0
  | 0, _, h => by simp [Nat.ne_of_gt h]
  | 1, y, h => by simp [show y ≠ 1 by omega]
  | dx + 2, y, h => by
    rw [schroederDP_add_two, schroederDP_eq_zero_of_gt y₀ y₁ y₂ y₃ (dx := dx + 1) (by omega),
      schroederDP_eq_zero_of_gt y₀ y₁ y₂ y₃ (dx := dx) (by omega),
      mul_zero, zero_add, mul_zero, add_zero]
    split_ifs with hy
    · exact schroederDP_eq_zero_of_gt y₀ y₁ y₂ y₃ (by omega)
    · rfl

/-- Parity vanishing: `schroederDP` vanishes whenever `dx + y` is odd. -/
theorem schroederDP_eq_zero_of_odd (y₀ y₁ y₂ y₃ : F) :
    ∀ {dx y : ℕ}, (dx + y) % 2 = 1 → schroederDP y₀ y₁ y₂ y₃ dx y = 0
  | 0, y, h => by simp [show y ≠ 0 by omega]
  | 1, y, h => by simp [show y ≠ 1 by omega]
  | dx + 2, y, h => by
    rw [schroederDP_add_two, schroederDP_eq_zero_of_odd y₀ y₁ y₂ y₃ (dx := dx + 1) (by omega),
      schroederDP_eq_zero_of_odd y₀ y₁ y₂ y₃ (dx := dx) (by omega),
      mul_zero, zero_add, mul_zero, add_zero]
    split_ifs with hy
    · exact schroederDP_eq_zero_of_odd y₀ y₁ y₂ y₃ (by omega)
    · rfl

/-- Weighted Large Schröder return sequence `S_n(y₀, y₁, y₂, y₃) = schroederDP (2 * n) 0`. -/
def schroederSeq (y₀ y₁ y₂ y₃ : F) (n : ℕ) : F := schroederDP y₀ y₁ y₂ y₃ (2 * n) 0

/-- Definitional formula for `Combinatorics.schroederSeq`. -/
theorem schroederSeq_def (y₀ y₁ y₂ y₃ : F) (n : ℕ) :
    schroederSeq y₀ y₁ y₂ y₃ n = schroederDP y₀ y₁ y₂ y₃ (2 * n) 0 := by rfl

@[simp, grind =]
theorem schroederSeq_zero (y₀ y₁ y₂ y₃ : F) : schroederSeq y₀ y₁ y₂ y₃ 0 = 1 := by
  simp [schroederSeq_def]

@[simp, grind =]
theorem schroederSeq_one (y₀ y₁ y₂ y₃ : F) : schroederSeq y₀ y₁ y₂ y₃ 1 = 1 + y₁ := by
  simp [schroederSeq_def, schroederDP_add_two]

private def elevDP (y₀ y₁ y₂ y₃ : F) (dx y : ℕ) : F :=
  (schroederU y₀ y₁ y₂ y₃ 1) ^ ((dx - y) / 2) * schroederDP y₁ y₀ y₃ y₂ dx y

private lemma elevDP_zero (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    elevDP y₀ y₁ y₂ y₃ 0 y = if y = 0 then 1 else 0 := by simp [elevDP]

private lemma elevDP_one (y₀ y₁ y₂ y₃ : F) (y : ℕ) :
    elevDP y₀ y₁ y₂ y₃ 1 y = if y = 1 then 1 else 0 := by
  by_cases hy : y = 1 <;> simp [elevDP, hy]

private lemma elevDP_add_two (y₀ y₁ y₂ y₃ : F) (dx y : ℕ) :
    elevDP y₀ y₁ y₂ y₃ (dx + 2) y =
      schroederU y₀ y₁ y₂ y₃ (y + 1) * elevDP y₀ y₁ y₂ y₃ (dx + 1) (y + 1) +
        (if 1 ≤ y then elevDP y₀ y₁ y₂ y₃ (dx + 1) (y - 1) else 0) +
        schroederE y₀ y₁ y₂ y₃ (y + 1) * elevDP y₀ y₁ y₂ y₃ dx y := by
  dsimp only [elevDP]
  rw [schroederDP_add_two, schroederU_succ _ _ _ _ y, schroederE_succ _ _ _ _ y, mul_add, mul_add]
  congr 1
  · congr 1
    · by_cases hle : y ≤ dx
      · rw [show (dx + 2 - y) / 2 = (dx - y) / 2 + 1 by omega,
          show dx + 1 - (y + 1) = dx - y by omega, pow_succ]; ring
      · simp [schroederDP_eq_zero_of_gt y₁ y₀ y₃ y₂ (show dx + 1 < y + 1 by omega)]
    · split_ifs with hy
      · rw [show dx + 2 - y = dx + 1 - (y - 1) by omega]
      · ring
  · by_cases hle : y ≤ dx
    · rw [show (dx + 2 - y) / 2 = (dx - y) / 2 + 1 by omega, pow_succ]; ring
    · simp [schroederDP_eq_zero_of_gt y₁ y₀ y₃ y₂ (show dx < y by omega)]

private lemma schroederDP_succ_eq_sum (y₀ y₁ y₂ y₃ : F) :
    ∀ (dx y : ℕ), schroederDP y₀ y₁ y₂ y₃ dx (y + 1) =
      ∑ x₀ ∈ Finset.range dx, elevDP y₀ y₁ y₂ y₃ (dx - 1 - x₀) y * schroederDP y₀ y₁ y₂ y₃ x₀ 0
  | 0, _ => by simp
  | 1, y => by simp [elevDP_zero, Nat.add_eq_right]
  | dx + 2, y => by
    rw [schroederDP_add_two, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left 1 y) h,
      Nat.add_sub_cancel]
    have ih1 := schroederDP_succ_eq_sum y₀ y₁ y₂ y₃ (dx + 1) (y + 1)
    have ih3 := schroederDP_succ_eq_sum y₀ y₁ y₂ y₃ dx y
    rw [Finset.sum_range_succ, show dx + 1 - 1 - dx = 0 by omega, elevDP_zero] at ih1
    simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel] at ih1
    rw [ih1, ih3, Finset.sum_range_succ, Finset.sum_range_succ,
      show dx + 2 - 1 - (dx + 1) = 0 by omega, show dx + 2 - 1 - dx = 1 by omega,
      elevDP_zero, elevDP_one]
    have hmid : ∑ x ∈ Finset.range dx,
        elevDP y₀ y₁ y₂ y₃ (dx + 2 - 1 - x) y * schroederDP y₀ y₁ y₂ y₃ x 0 =
        ∑ x ∈ Finset.range dx,
          (schroederU y₀ y₁ y₂ y₃ (y + 1) *
              (elevDP y₀ y₁ y₂ y₃ (dx - x) (y + 1) * schroederDP y₀ y₁ y₂ y₃ x 0) +
            (if 1 ≤ y then elevDP y₀ y₁ y₂ y₃ (dx - x) (y - 1) else 0) *
              schroederDP y₀ y₁ y₂ y₃ x 0 +
            schroederE y₀ y₁ y₂ y₃ (y + 1) *
              (elevDP y₀ y₁ y₂ y₃ (dx - 1 - x) y * schroederDP y₀ y₁ y₂ y₃ x 0)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx
        rw [show dx + 2 - 1 - x = (dx - 1 - x) + 2 by omega, elevDP_add_two,
          show dx - 1 - x + 1 = dx - x by omega]; ring
    rw [hmid, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    cases y with
    | zero =>
      simp only [Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, Nat.zero_ne_one,
        ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, one_mul]; ring
    | succ y' =>
      have ih2 := schroederDP_succ_eq_sum y₀ y₁ y₂ y₃ (dx + 1) y'
      rw [Finset.sum_range_succ, show dx + 1 - 1 - dx = 0 by omega, elevDP_zero] at ih2
      simp only [Nat.add_sub_cancel] at ih2
      rw [ih2]
      simp only [Nat.le_add_left, Nat.add_sub_cancel, show (y' + 1 = 1) ↔ (y' = 0) by omega,
        Nat.add_one_ne_zero, ↓reduceIte, zero_mul, add_zero]; ring

private lemma sum_range_two_mul_add_one_even {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (hf : ∀ x, x % 2 = 1 → f x = 0) :
    ∀ n : ℕ, ∑ x ∈ Finset.range (2 * n + 1), f x = ∑ k ∈ Finset.range (n + 1), f (2 * k)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_two_mul_add_one_even f hf n, hf (2 * n + 1) (by omega),
      add_zero, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
      ← Finset.sum_range_succ (fun k ↦ f (2 * k)) (n + 1)]

/-- Successor form of the first-return convolution identity for `schroederSeq`. -/
theorem schroederSeq_succ (y₀ y₁ y₂ y₃ : F) (n : ℕ) :
    schroederSeq y₀ y₁ y₂ y₃ (n + 1) =
      schroederE y₀ y₁ y₂ y₃ 0 * schroederSeq y₀ y₁ y₂ y₃ n +
        ∑ m ∈ Finset.range (n + 1),
          (schroederU y₀ y₁ y₂ y₃ 1) ^ m * schroederSeq y₁ y₀ y₃ y₂ m *
            schroederSeq y₀ y₁ y₂ y₃ (n - m) := by
  rw [schroederSeq_def, show 2 * (n + 1) = 2 * n + 2 by omega, schroederDP_add_two]
  simp only [schroederU_zero, one_mul, Nat.zero_add, Nat.one_le_iff_ne_zero, ne_eq,
    not_true_eq_false, ↓reduceIte, add_zero, ← schroederSeq_def]
  rw [schroederDP_succ_eq_sum y₀ y₁ y₂ y₃ (2 * n + 1) 0, sum_range_two_mul_add_one_even _
    (fun x₀ hx₀ ↦ by rw [schroederDP_eq_zero_of_odd y₀ y₁ y₂ y₃ (by omega), mul_zero]) n,
    ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hconv : ∑ m ∈ Finset.range (n + 1),
      elevDP y₀ y₁ y₂ y₃ (2 * n - 2 * (n - m)) 0 * schroederDP y₀ y₁ y₂ y₃ (2 * (n - m)) 0 =
      ∑ m ∈ Finset.range (n + 1),
        (schroederU y₀ y₁ y₂ y₃ 1) ^ m * schroederSeq y₁ y₀ y₃ y₂ m *
          schroederSeq y₀ y₁ y₂ y₃ (n - m) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [show 2 * n - 2 * (n - m) = 2 * m by omega]
      dsimp only [elevDP]; rw [show (2 * m - 0) / 2 = m by omega, ← schroederSeq_def,
        ← schroederSeq_def]
  rw [hconv, add_comm]

/-- **First-return convolution identity** for `schroederSeq` at every `n ≥ 1`. -/
theorem schroederSeq_first_return (y₀ y₁ y₂ y₃ : F) {n : ℕ} (hn : 1 ≤ n) :
    schroederSeq y₀ y₁ y₂ y₃ n =
      schroederE y₀ y₁ y₂ y₃ 0 * schroederSeq y₀ y₁ y₂ y₃ (n - 1) +
        ∑ m ∈ Finset.range n,
          (schroederU y₀ y₁ y₂ y₃ 1) ^ m * schroederSeq y₁ y₀ y₃ y₂ m *
            schroederSeq y₀ y₁ y₂ y₃ (n - 1 - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using schroederSeq_succ y₀ y₁ y₂ y₃ k

end WeightsAndDP

section ToeplitzInversion

variable {F : Type*} [Field F]

/-- Reciprocal formal power series coefficients `g_n` inverting `schroederSeq`. -/
def schroederRecip (y₀ y₁ y₂ y₃ : F) : ℕ → F
  | 0 => 1
  | m + 1 => -((y₀ * y₂)⁻¹ ^ m * schroederSeq y₁ y₀ y₃ y₂ m) - (if m = 0 then y₁ else 0)

@[simp, grind =]
theorem schroederRecip_zero (y₀ y₁ y₂ y₃ : F) : schroederRecip y₀ y₁ y₂ y₃ 0 = 1 := by rfl

@[simp, grind =]
theorem schroederRecip_succ (y₀ y₁ y₂ y₃ : F) (m : ℕ) :
    schroederRecip y₀ y₁ y₂ y₃ (m + 1) =
      -((y₀ * y₂)⁻¹ ^ m * schroederSeq y₁ y₀ y₃ y₂ m) - (if m = 0 then y₁ else 0) := by rfl

/-- Left Cauchy-convolution inverse identity `∑_{c=0}^n g_{n-c} S_c = [n = 0]`. -/
theorem sum_schroederRecip_mul_schroederSeq (y₀ y₁ y₂ y₃ : F) (n : ℕ) :
    ∑ c ∈ Finset.range (n + 1),
      schroederRecip y₀ y₁ y₂ y₃ (n - c) * schroederSeq y₀ y₁ y₂ y₃ c =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self, schroederRecip_zero, one_mul,
      ← Finset.sum_range_reflect (fun c ↦
        schroederRecip y₀ y₁ y₂ y₃ (m + 1 - c) * schroederSeq y₀ y₁ y₂ y₃ c) (m + 1)]
    simp only [Nat.add_sub_cancel]
    have hrew : ∑ j ∈ Finset.range (m + 1),
        schroederRecip y₀ y₁ y₂ y₃ (m + 1 - (m - j)) * schroederSeq y₀ y₁ y₂ y₃ (m - j) =
        ∑ j ∈ Finset.range (m + 1),
          (-((schroederU y₀ y₁ y₂ y₃ 1) ^ j * schroederSeq y₁ y₀ y₃ y₂ j *
              schroederSeq y₀ y₁ y₂ y₃ (m - j)) +
            -(if j = 0 then y₁ * schroederSeq y₀ y₁ y₂ y₃ m else 0)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [show m + 1 - (m - j) = j + 1 by omega, schroederRecip_succ, schroederU_one]
        split_ifs with hj0
        · subst hj0; simp only [Nat.sub_zero]; ring
        · ring
    rw [hrew, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
      show ∑ j ∈ Finset.range (m + 1),
        (if j = 0 then y₁ * schroederSeq y₀ y₁ y₂ y₃ m else 0) =
        y₁ * schroederSeq y₀ y₁ y₂ y₃ m by simp, schroederSeq_succ, schroederE_zero]; ring

/-- Right Cauchy-convolution inverse identity `∑_{c=0}^n S_{n-c} g_c = [n = 0]`. -/
theorem sum_schroederSeq_mul_schroederRecip (y₀ y₁ y₂ y₃ : F) (n : ℕ) :
    ∑ c ∈ Finset.range (n + 1),
      schroederSeq y₀ y₁ y₂ y₃ (n - c) * schroederRecip y₀ y₁ y₂ y₃ c =
      if n = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect _ (n + 1)]
  simp only [Nat.add_sub_cancel]
  rw [show ∑ c ∈ Finset.range (n + 1),
      schroederSeq y₀ y₁ y₂ y₃ (n - (n - c)) * schroederRecip y₀ y₁ y₂ y₃ (n - c) =
      ∑ c ∈ Finset.range (n + 1),
        schroederRecip y₀ y₁ y₂ y₃ (n - c) * schroederSeq y₀ y₁ y₂ y₃ c from
    Finset.sum_congr rfl fun c hc ↦ by
      rw [Finset.mem_range] at hc; rw [show n - (n - c) = c by omega, mul_comm],
    sum_schroederRecip_mul_schroederSeq]

end ToeplitzInversion

end Combinatorics
