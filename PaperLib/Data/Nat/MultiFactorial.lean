/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Natural-Number Multifactorials and Arithmetic-Progression Products

This module develops the $p$-th multifactorial $m!^{(p)}$ (`Nat.multiFactorial`) for natural
numbers $p, m \in \mathbb{N}$ under standard Lean axioms, extending
`Mathlib.Data.Nat.Factorial.DoubleFactorial`:

- Recursive definition $0!^{(p)} = 1$ and $(m + 1)!^{(p)} = (m + 1) \cdot (m + 1 - p)!^{(p)}$
  for $p > 0$ (with totalized boundary value $m!^{(0)} = \max 1 m$), step-by-$p$ recurrence over
  $\mathbb{N}$ and arbitrary semirings, strict positivity, and exact agreement with $m!$ ($p = 1$)
  and $m‼$ ($p = 2$).
- Closed-form finite-product expansions for arithmetic progressions of step $p$, including
  $(pn + r)!^{(p)} = \prod_{i=0}^{n} (pi + r)$ for $1 \le r \le p$,
  $(pn - (p - 1))!^{(p)} = \prod_{i=0}^{n-1} (pi + 1)$ for $p > 0$, and the factorial scaling law
  $(pn)!^{(p)} = p^n \cdot n!$ for $p > 0$.
- Concrete evaluations and a $p = 0$ boundary sharpness witness.

## Main definitions

- `Nat.multiFactorial`: the $p$-th multifactorial $m!^{(p)}$ on $\mathbb{N}$.

## Main results

- `Nat.multiFactorial_def`, `Nat.multiFactorial_zero`, `Nat.multiFactorial_succ`,
  `Nat.multiFactorial_succ_of_pos`, `Nat.multiFactorial_of_pos`,
  `Nat.multiFactorial_eq_self_of_le`, `Nat.multiFactorial_one`, `Nat.multiFactorial_add_self`,
  `Nat.multiFactorial_pos`, `Nat.multiFactorial_ne_zero`, `Nat.one_le_multiFactorial`.
- `Nat.multiFactorial_zero_left`, `Nat.multiFactorial_zero_left_succ`,
  `Nat.multiFactorial_one_left`, `Nat.multiFactorial_two_left`.
- `Nat.multiFactorial_mul_add_eq_prod`, `Nat.multiFactorial_mul_sub_pred_eq_prod`,
  `Nat.multiFactorial_mul_eq_pow_mul_factorial`, `Nat.cast_multiFactorial_add_self`.
- `Nat.multiFactorial_three_witness`, `Nat.multiFactorial_zero_step_witness`.

## References

- R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley (1994), ISBN `978-0-201-55802-9`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  ISBN `978-1-107-60262-5`.
- H. W. Gould and J. Quaintance, *Double Fun with Double Factorials*, Mathematics Magazine 85
  (2012), no. 3, 177–192, DOI `10.4169/math.mag.85.3.177`.
* Precious Ugo Abara, Sandra Hirche, *Fisher Information of a Family of Generalized Normal
  Distributions*, arXiv:2011.08683 (2020) (source licensed under CC BY 4.0).

## Tags

multifactorial, double factorial, arithmetic progression, factorial, combinatorics
-/

public section

open scoped Nat

namespace Nat

/-- The $p$-th multifactorial $m!^{(p)}$ of a natural number $m$, defined by $0!^{(p)} = 1$ and
$(m + 1)!^{(p)} = (m + 1) \cdot (m + 1 - p)!^{(p)}$ for $p > 0$, with totalized boundary value
$(m + 1)!^{(0)} = m + 1$ at $p = 0$. -/
def multiFactorial (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if p = 0 then m + 1
    else (m + 1) * multiFactorial p (m + 1 - p)

/-- Base value `multiFactorial p 0 = 1`. -/
@[simp]
theorem multiFactorial_zero (p : ℕ) : multiFactorial p 0 = 1 := by
  rw [multiFactorial]

/-- Successor expansion of `Nat.multiFactorial`. -/
theorem multiFactorial_succ (p m : ℕ) :
    multiFactorial p (m + 1) =
      if p = 0 then m + 1 else (m + 1) * multiFactorial p (m + 1 - p) := by
  rw [multiFactorial]

/-- Definitional expansion of `Nat.multiFactorial`. -/
lemma multiFactorial_def (p m : ℕ) :
    multiFactorial p m =
      match m with
      | 0 => 1
      | k + 1 => if p = 0 then k + 1 else (k + 1) * multiFactorial p (k + 1 - p) := by
  cases m with
  | zero => exact multiFactorial_zero p
  | succ k => exact multiFactorial_succ p k

/-- One-step recurrence for `Nat.multiFactorial` at positive step $p > 0$. -/
theorem multiFactorial_succ_of_pos {p : ℕ} (hp : 0 < p) (m : ℕ) :
    multiFactorial p (m + 1) = (m + 1) * multiFactorial p (m + 1 - p) := by
  rw [multiFactorial_succ, ite_eq_right hp.ne']

/-- Recurrence $m!^{(p)} = m \cdot (m - p)!^{(p)}$ for any $p > 0$ and $m > 0$. -/
theorem multiFactorial_of_pos {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    multiFactorial p m = m * multiFactorial p (m - p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact multiFactorial_succ_of_pos hp k

/-- For $0 < m \le p$, the $p$-th multifactorial satisfies $m!^{(p)} = m$. -/
theorem multiFactorial_eq_self_of_le {p m : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    multiFactorial p m = m := by
  have hp : 0 < p := hm.trans_le hmp
  rw [multiFactorial_of_pos hp hm, Nat.sub_eq_zero_of_le hmp, multiFactorial_zero, mul_one]

/-- Special value `multiFactorial p 1 = 1` for every $p \in \mathbb{N}$. -/
@[simp]
theorem multiFactorial_one (p : ℕ) : multiFactorial p 1 = 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [multiFactorial_succ]; simp
  · exact multiFactorial_eq_self_of_le zero_lt_one hp

/-- Step-by-$p$ recurrence $(m + p)!^{(p)} = (m + p) \cdot m!^{(p)}$ for $p > 0$. -/
theorem multiFactorial_add_self {p : ℕ} (hp : 0 < p) (m : ℕ) :
    multiFactorial p (m + p) = (m + p) * multiFactorial p m := by
  rw [multiFactorial_of_pos hp (by omega), Nat.add_sub_cancel]

/-- Every multifactorial `multiFactorial p m` is strictly positive. -/
theorem multiFactorial_pos (p : ℕ) : ∀ m : ℕ, 0 < multiFactorial p m
  | 0 => by rw [multiFactorial_zero]; exact zero_lt_one
  | m + 1 => by
    rw [multiFactorial_succ]
    split_ifs
    · exact Nat.succ_pos m
    · exact mul_pos (Nat.succ_pos m) (multiFactorial_pos p (m + 1 - p))

/-- Every multifactorial `multiFactorial p m` is nonzero. -/
theorem multiFactorial_ne_zero (p m : ℕ) : multiFactorial p m ≠ 0 :=
  (multiFactorial_pos p m).ne'

/-- Lower bound `1 ≤ multiFactorial p m` for all $p, m \in \mathbb{N}$. -/
theorem one_le_multiFactorial (p m : ℕ) : 1 ≤ multiFactorial p m :=
  multiFactorial_pos p m

/-- Boundary evaluation at step $p = 0$ on nonzero natural numbers. -/
@[simp]
theorem multiFactorial_zero_left_succ (m : ℕ) : multiFactorial 0 (m + 1) = m + 1 := by
  rw [multiFactorial_succ]; simp

/-- Boundary evaluation at step $p = 0$ for all $m \in \mathbb{N}$. -/
theorem multiFactorial_zero_left (m : ℕ) : multiFactorial 0 m = max 1 m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [multiFactorial_zero_left_succ]
    omega

/-- For step $p = 1$, `multiFactorial 1 m` coincides with the standard factorial $m!$. -/
@[simp]
theorem multiFactorial_one_left : ∀ m : ℕ, multiFactorial 1 m = m !
  | 0 => by simp
  | m + 1 => by
    rw [multiFactorial_succ_of_pos zero_lt_one, Nat.add_sub_cancel, multiFactorial_one_left m,
      factorial_succ]

/-- For step $p = 2$, `multiFactorial 2 m` coincides with the double factorial $m‼$. -/
@[simp]
theorem multiFactorial_two_left : ∀ m : ℕ, multiFactorial 2 m = m‼
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [multiFactorial_add_self zero_lt_two m, multiFactorial_two_left m,
      doubleFactorial_add_two]

/-- Arithmetic-progression product formula for residue $r \in [1, p]$:
$(pn + r)!^{(p)} = \prod_{i=0}^{n} (pi + r)$. -/
theorem multiFactorial_mul_add_eq_prod {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    ∀ n : ℕ, multiFactorial p (p * n + r) = ∏ i ∈ Finset.range (n + 1), (p * i + r)
  | 0 => by
    rw [Nat.mul_zero, zero_add, Finset.range_one, Finset.prod_singleton, Nat.mul_zero, zero_add]
    exact multiFactorial_eq_self_of_le hr1 hrp
  | n + 1 => by
    have hp : 0 < p := by omega
    have hstep : p * (n + 1) + r = (p * n + r) + p := by ring
    rw [hstep, multiFactorial_add_self hp, multiFactorial_mul_add_eq_prod hr1 hrp n,
      ← hstep, Finset.prod_range_succ (n := n + 1), mul_comm]

/-- Arithmetic-progression product representation of $(pn - (p - 1))!^{(p)}$: for $p > 0$ and any
$n \in \mathbb{N}$,
$(pn - (p - 1))!^{(p)} = \prod_{i=0}^{n-1} (pi + 1)$. -/
theorem multiFactorial_mul_sub_pred_eq_prod {p : ℕ} (hp : 0 < p) :
    ∀ n : ℕ, multiFactorial p (p * n - (p - 1)) = ∏ i ∈ Finset.range n, (p * i + 1)
  | 0 => by simp
  | n + 1 => by
    have hidx : p * (n + 1) - (p - 1) = p * n + 1 := by
      rw [Nat.mul_succ]
      omega
    rw [hidx]
    exact multiFactorial_mul_add_eq_prod le_rfl hp n

/-- Multiples of the step size evaluate to a scaled factorial: for $p > 0$ and all
$n \in \mathbb{N}$, $(pn)!^{(p)} = p^n \cdot n!$. -/
theorem multiFactorial_mul_eq_pow_mul_factorial {p : ℕ} (hp : 0 < p) :
    ∀ n : ℕ, multiFactorial p (p * n) = p ^ n * n !
  | 0 => by simp
  | n + 1 => by
    have hstep : p * (n + 1) = p * n + p := by ring
    rw [hstep, multiFactorial_add_self hp, multiFactorial_mul_eq_pow_mul_factorial hp n,
      ← hstep, pow_succ', factorial_succ]
    ring

/-- Semiring-cast recurrence for `Nat.multiFactorial` at positive step $p > 0$. -/
theorem cast_multiFactorial_add_self (R : Type*) [Semiring R] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (multiFactorial p (m + p) : R) = ((m : R) + p) * (multiFactorial p m : R) := by
  simpa only [Nat.cast_mul, Nat.cast_add] using
    congrArg (Nat.cast : ℕ → R) (multiFactorial_add_self hp m)

/-- Concrete witness for step $p = 3$: $7!^{(3)} = 28$ and $6!^{(3)} = 18$. -/
theorem multiFactorial_three_witness :
    multiFactorial 3 7 = 28 ∧ multiFactorial 3 6 = 18 := by
  have h1 : multiFactorial 3 7 = 7 * (4 * 1) := by
    rw [show 7 = 3 * 2 + 1 by norm_num, multiFactorial_mul_add_eq_prod (by norm_num) (by norm_num)]
    simp [Finset.prod_range_succ]
  have h2 : multiFactorial 3 6 = 3 ^ 2 * 2 ! := by
    rw [show 6 = 3 * 2 by norm_num, multiFactorial_mul_eq_pow_mul_factorial (by norm_num)]
  simp only [Nat.factorial] at h2
  exact ⟨by omega, by omega⟩

/-- Sharpness witness for the $p > 0$ hypothesis in `Nat.multiFactorial_add_self`: at $p = 0$ and
$m = 2$, $(2 + 0)!^{(0)} = 2 \neq 4 = (2 + 0) \cdot 2!^{(0)}$. -/
theorem multiFactorial_zero_step_witness :
    multiFactorial 0 2 = 2 ∧
      multiFactorial 0 (2 + 0) ≠ (2 + 0) * multiFactorial 0 2 := by
  have h2 : multiFactorial 0 2 = 2 := multiFactorial_zero_left_succ 1
  refine ⟨h2, ?_⟩
  rw [add_zero, h2]
  norm_num

end Nat
