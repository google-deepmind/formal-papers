/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Basic

/-!
# Superpolynomial Growth of the Binary Partition Function

This module establishes superpolynomial lower bounds and non-polynomial growth for Euler's
binary partition function `PaperLib.Nat.binaryPartition` on top of
`PaperLib.NumberTheory.Additive.BinaryPartition.Basic`:

1. **Superlinear recurrence bound (`PaperLib.Nat.mul_le_binaryPartition_four_mul`)**:
   `(m + 1) * PaperLib.Nat.binaryPartition m ≤ PaperLib.Nat.binaryPartition (4 * m)` for every
   `m : ℕ`.
2. **Quadratic-exponential power bound (`PaperLib.Nat.four_pow_choose_two_le_binaryPartition`)**:
   `4 ^ (r * (r - 1) / 2) ≤ PaperLib.Nat.binaryPartition (4 ^ r)` for every `r : ℕ`.
3. **Failure of polynomial upper bounds**:
   `PaperLib.Nat.exists_le_mul_pow_lt_binaryPartition`,
   `PaperLib.Nat.exists_mul_pow_lt_binaryPartition`, and
   `PaperLib.Nat.not_isBigO_binaryPartition_pow`, proving that
   `n ↦ (PaperLib.Nat.binaryPartition n : ℝ)` is not `O(n ^ C)` for any `C : ℕ`.

All results hold under standard Lean axioms.

## Main declarations

- `PaperLib.Nat.mul_le_binaryPartition_four_mul`
- `PaperLib.Nat.four_pow_choose_two_le_binaryPartition`
- `PaperLib.Nat.exists_le_mul_pow_lt_binaryPartition`
- `PaperLib.Nat.exists_mul_pow_lt_binaryPartition`
- `PaperLib.Nat.not_isBigO_binaryPartition_pow`

## References

* Bartosz Sobolewski, Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*,
  arXiv:2204.04011 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-- Superlinear recurrence lower bound `(m + 1) * b(m) ≤ b(4 * m)` for the binary partition
function `PaperLib.Nat.binaryPartition`. -/
theorem mul_le_binaryPartition_four_mul (m : ℕ) :
    (m + 1) * binaryPartition m ≤ binaryPartition (4 * m) := by
  rw [show 4 * m = 2 * (2 * m) by ring, binaryPartition_two_mul_eq_sum]
  have hsub : Finset.Icc m (2 * m) ⊆ Finset.range (2 * m + 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  calc
    (m + 1) * binaryPartition m
        = (Finset.Icc m (2 * m)).card * binaryPartition m := by
          rw [Nat.card_Icc]
          congr 1
          omega
    _ = ∑ _i ∈ Finset.Icc m (2 * m), binaryPartition m := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Icc m (2 * m), binaryPartition i :=
          Finset.sum_le_sum fun i hi ↦ binaryPartition_mono (Finset.mem_Icc.mp hi).1
    _ ≤ ∑ i ∈ Finset.range (2 * m + 1), binaryPartition i :=
          Finset.sum_le_sum_of_subset hsub

/-- Superpolynomial power lower bound `4 ^ (r * (r - 1) / 2) ≤ b(4 ^ r)` for all `r : ℕ`. -/
theorem four_pow_choose_two_le_binaryPartition (r : ℕ) :
    4 ^ (r * (r - 1) / 2) ≤ binaryPartition (4 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := mul_le_binaryPartition_four_mul (4 ^ r)
    rw [show 4 * 4 ^ r = 4 ^ (r + 1) by rw [pow_succ']] at hstep
    have hmul : 4 ^ r * 4 ^ (r * (r - 1) / 2) ≤ (4 ^ r + 1) * binaryPartition (4 ^ r) :=
      Nat.mul_le_mul (Nat.le_succ _) ih
    have hdvd : 2 ∣ r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    have hexp : r + r * (r - 1) / 2 = (r + 1) * r / 2 := by
      have h2 := Nat.mul_div_cancel' hdvd
      have h2' : 2 * (r + r * (r - 1) / 2) = (r + 1) * r := by
        calc
          2 * (r + r * (r - 1) / 2) = 2 * r + r * (r - 1) := by rw [mul_add, h2]
          _ = (r + 1) * r := by
            cases r with
            | zero => simp
            | succ k => simp; ring
      omega
    rw [← pow_add, hexp] at hmul
    rw [Nat.add_sub_cancel]
    exact hmul.trans hstep

/-- For any threshold `N : ℕ`, multiplier `B : ℝ`, and degree `C : ℕ`, there exists `n ≥ max N 1`
with `B * (n : ℝ) ^ C < (PaperLib.Nat.binaryPartition n : ℝ)`. -/
theorem exists_le_mul_pow_lt_binaryPartition (N : ℕ) (B : ℝ) (C : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ B * (n : ℝ) ^ C < (binaryPartition n : ℝ) := by
  obtain ⟨M, hBM⟩ := exists_nat_gt B
  let r : ℕ := max N (2 * C + 2 * M + 3)
  refine ⟨4 ^ r, ?_, Nat.one_le_pow r 4 (by positivity), ?_⟩
  · exact (le_max_left N _).trans (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by omega : 2 ≤ 4) r)))
  · have hr : 2 * C + 2 * M + 3 ≤ r := le_max_right N _
    have hM4 : B < (4 : ℝ) ^ M := hBM.trans (by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4) M)))
    have h1 : B * ((4 ^ r : ℕ) : ℝ) ^ C < (4 : ℝ) ^ (M + r * C) := by
      have hpow4 : (0 : ℝ) < (4 : ℝ) ^ (r * C) := by positivity
      calc
        B * ((4 ^ r : ℕ) : ℝ) ^ C = B * (4 : ℝ) ^ (r * C) := by push_cast; rw [← pow_mul]
        _ < (4 : ℝ) ^ M * (4 : ℝ) ^ (r * C) := mul_lt_mul_of_pos_right hM4 hpow4
        _ = (4 : ℝ) ^ (M + r * C) := (pow_add (4 : ℝ) M (r * C)).symm
    have hexp : M + r * C ≤ r * (r - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      have hmul2 : r * (2 * C + 2 * M + 2) ≤ r * (r - 1) := Nat.mul_le_mul_left r (by omega)
      have hrm : M ≤ r * M := Nat.le_mul_of_pos_left M (by omega)
      nlinarith
    exact h1.trans_le ((pow_le_pow_right₀ (by norm_num) hexp).trans
      (by exact_mod_cast four_pow_choose_two_le_binaryPartition r))

/-- For any `B : ℝ` and `C : ℕ`, there exists `n ≥ 1` with
`B * (n : ℝ) ^ C < (PaperLib.Nat.binaryPartition n : ℝ)`. -/
theorem exists_mul_pow_lt_binaryPartition (B : ℝ) (C : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ B * (n : ℝ) ^ C < (binaryPartition n : ℝ) := by
  obtain ⟨n, _, hn1, hlt⟩ := exists_le_mul_pow_lt_binaryPartition 0 B C
  exact ⟨n, hn1, hlt⟩

/-- The binary partition function `PaperLib.Nat.binaryPartition` is not `O(n ^ C)` for any
`C : ℕ`. -/
theorem not_isBigO_binaryPartition_pow (C : ℕ) :
    ¬ (fun n : ℕ ↦ (binaryPartition n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ C := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨B, hB⟩ := hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
  obtain ⟨n, hnN, _, hlt⟩ := exists_le_mul_pow_lt_binaryPartition N B C
  have hle := hN n hnN
  simp only [Real.norm_eq_abs] at hle
  rw [abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at hle
  linarith

end PaperLib.Nat
