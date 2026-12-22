module

public import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Monotone.Defs

import Mathlib.Tactic.Ring

/-!
# Pell Numbers: Shifted Recurrences, Monotonicity, Parity, and Addition Formula

This module extends the `Nat.pell` API from
`PaperLib.NumberTheory.FibonacciPolynomial.Lucas` and
`PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots` with enumerative arithmetic and
order-theoretic identities: small-index evaluations (`pell 4` through `pell 6`), the shifted
recurrence `pell (n + 1) = 2 * pell n + pell (n - 1)`, monotonicity and strict monotonicity,
zero/positivity equivalences, linear lower bounds, parity and consecutive-sum divisibility by `2`,
and the two-parameter addition identity
`pell (m + n + 1) = pell m * pell n + pell (m + 1) * pell (n + 1)`. All results are proved under
standard Lean axioms.

## Main declarations

- `Nat.pell_four`, `Nat.pell_five`, `Nat.pell_six`: small evaluations `12, 29, 70`.
- `Nat.pell_add_one`: shifted recurrence `pell (n + 1) = 2 * pell n + pell (n - 1)` for `n ≠ 0`.
- `Nat.pell_le_succ`, `Nat.pell_mono`, `Nat.pell_eq_zero`, `Nat.pell_pos_iff`, `Nat.pell_lt_succ`,
  `Nat.pell_strictMono`, `Nat.le_pell`, `Nat.succ_le_pell_succ`: monotonicity, strict
  monotonicity, zero/positivity characterizations, and linear lower bounds `n ≤ pell n` and
  `n + 1 ≤ pell (n + 1)`.
- `Nat.pell_mod_two`, `Nat.even_pell_iff`, `Nat.odd_pell_add_pell_succ`,
  `Nat.two_dvd_pell_add_pell_pred_add_one`, `Nat.one_le_pell_add_pell_succ`,
  `Nat.two_dvd_pell_add_pell_succ_sub_one`: parity characterization `pell n % 2 = n % 2` and
  divisibility of shifted sums of consecutive Pell numbers by `2`.
- `Nat.pell_add`: two-parameter addition formula
  `pell (m + n + 1) = pell m * pell n + pell (m + 1) * pell (n + 1)`.

## References

* Yujie Du, Philip B. Zhang, *Enumerations of some pattern-avoiding Fishburn permutations*,
  arXiv:2302.13767 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Small evaluations and shifted recurrence -/

/-- Concrete evaluation `pell 4 = 12`. -/
theorem pell_four : pell 4 = 12 := by
  rfl

/-- Concrete evaluation `pell 5 = 29`. -/
theorem pell_five : pell 5 = 29 := by
  rfl

/-- Concrete evaluation `pell 6 = 70`. -/
theorem pell_six : pell 6 = 70 := by
  rfl

/-- Shifted recurrence relation `pell (n + 1) = 2 * pell n + pell (n - 1)` for `n ≠ 0`. -/
theorem pell_add_one {n : ℕ} (hn : n ≠ 0) : pell (n + 1) = 2 * pell n + pell (n - 1) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m => exact pell_add_two m

/-! ### Monotonicity, positivity, and linear lower bound -/

/-- Consecutive Pell numbers are nondecreasing: `pell n ≤ pell (n + 1)`. -/
theorem pell_le_succ (n : ℕ) : pell n ≤ pell (n + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pell_add_two]
    omega

/-- The Pell sequence is monotone nondecreasing on `ℕ`. -/
@[gcongr, mono]
theorem pell_mono : Monotone pell :=
  monotone_nat_of_le_succ pell_le_succ

/-- `pell n` vanishes if and only if `n = 0`. -/
@[simp]
theorem pell_eq_zero {n : ℕ} : pell n = 0 ↔ n = 0 := by
  match n with
  | 0 => exact Iff.rfl
  | 1 => simp
  | m + 2 => simp [pell_eq_zero]

/-- `pell n` is strictly positive if and only if `0 < n`. -/
@[simp]
theorem pell_pos_iff {n : ℕ} : 0 < pell n ↔ 0 < n := by
  simp [Nat.pos_iff_ne_zero]

/-- For `1 ≤ n`, consecutive Pell numbers satisfy strict inequality `pell n < pell (n + 1)`. -/
theorem pell_lt_succ {n : ℕ} (hn : 1 ≤ n) : pell n < pell (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pell_add_two]
  have hpos : 0 < pell (m + 1) := pell_pos_iff.mpr (Nat.succ_pos m)
  omega

/-- The Pell sequence is strictly increasing on `ℕ`. -/
theorem pell_strictMono : StrictMono pell := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m => exact pell_lt_succ (Nat.succ_pos m)

/-- Linear lower bound `n ≤ pell n` for all `n : ℕ`. -/
theorem le_pell (n : ℕ) : n ≤ pell n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (pell_strictMono (Nat.lt_succ_self m))

/-- Linear lower bound `n + 1 ≤ pell (n + 1)` for all `n : ℕ`. -/
theorem succ_le_pell_succ (n : ℕ) : n + 1 ≤ pell (n + 1) :=
  le_pell (n + 1)

/-! ### Parity and divisibility of consecutive sums -/

/-- Parity of `pell n` coincides with the parity of `n`: `pell n % 2 = n % 2`. -/
theorem pell_mod_two (n : ℕ) : pell n % 2 = n % 2 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    rw [pell_add_two]
    have ih := pell_mod_two m
    omega

/-- `pell n` is even if and only if `n` is even. -/
theorem even_pell_iff {n : ℕ} : Even (pell n) ↔ Even n := by
  rw [Nat.even_iff, Nat.even_iff, pell_mod_two]

/-- The sum `pell n + pell (n + 1)` of any two consecutive Pell numbers is odd. -/
theorem odd_pell_add_pell_succ (n : ℕ) : Odd (pell n + pell (n + 1)) := by
  rw [Nat.odd_iff, Nat.add_mod, pell_mod_two, pell_mod_two]
  omega

/-- For `1 ≤ n`, `2` divides `pell n + pell (n - 1) + 1`. -/
theorem two_dvd_pell_add_pell_pred_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 ∣ pell n + pell (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine Nat.dvd_of_mod_eq_zero ?_
  have hodd := Nat.odd_iff.mp (odd_pell_add_pell_succ m)
  simp only [Nat.add_sub_cancel]
  omega

/-- Positivity lower bound `1 ≤ pell (n + 1) + pell n` guarding truncated subtraction of `1`. -/
theorem one_le_pell_add_pell_succ (n : ℕ) : 1 ≤ pell (n + 1) + pell n := by
  have hpos : 0 < pell (n + 1) := pell_pos_iff.mpr (Nat.succ_pos n)
  omega

/-- For every `n : ℕ`, `2` divides `pell (n + 1) + pell n - 1`. -/
theorem two_dvd_pell_add_pell_succ_sub_one (n : ℕ) : 2 ∣ pell (n + 1) + pell n - 1 := by
  refine Nat.dvd_of_mod_eq_zero ?_
  have hodd := Nat.odd_iff.mp (odd_pell_add_pell_succ n)
  have hle : 1 ≤ pell (n + 1) + pell n := one_le_pell_add_pell_succ n
  omega

/-! ### Addition formula -/

/-- Addition formula for Pell numbers:
`pell (m + n + 1) = pell m * pell n + pell (m + 1) * pell (n + 1)`. -/
theorem pell_add (m n : ℕ) :
    pell (m + n + 1) = pell m * pell n + pell (m + 1) * pell (n + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    specialize ih (m + 1)
    rw [add_assoc m 1 n, add_comm 1 n] at ih
    simp only [pell_add_two, ih]
    ring

end Nat
