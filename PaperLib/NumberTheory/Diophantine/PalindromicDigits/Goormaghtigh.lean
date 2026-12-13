module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Goormaghtigh Equation, Goormaghtigh's Conjecture, and Yuan's Theorem

This module provides the canonical `PaperLib` interface for the **Goormaghtigh Diophantine
equation**
\[
  \frac{x^m - 1}{x - 1} = \frac{y^n - 1}{y - 1}
  \qquad (2 \le y < x,\; m \ge 3,\; n \ge 3),
\]
encoded cleanly on natural numbers via geometric sums
`∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j`, together with:

1. **Canonical definitions and algebraic/digit equivalences** (strictly under standard Lean
   axioms): `PaperLib.Nat.IsGoormaghtighSolution`, `PaperLib.Nat.IsSporadicGoormaghtighSolution`,
   `PaperLib.Nat.isGoormaghtighSolution_iff_div`, `PaperLib.Nat.isGoormaghtighSolution_iff_mul`,
   `PaperLib.Nat.IsGoormaghtighSolution.div_eq`, `PaperLib.Nat.IsGoormaghtighSolution.mul_eq`,
   `PaperLib.Nat.IsGoormaghtighSolution.exp_lt`, and
   `PaperLib.Nat.isGoormaghtighSolution_iff_digits` identifying solutions with integers
   simultaneously represented as an `m`-digit base-`x` repunit and an `n`-digit base-`y`
   repunit.
2. **Canonical open Goormaghtigh conjecture and conditional consequences** (`def ... : Prop` and
   unmarked theorems strictly under standard Lean axioms): `PaperLib.Nat.GoormaghtighConjecture`
   (Goormaghtigh 1917),
   `PaperLib.Nat.GoormaghtighConjecture.not_isGoormaghtighSolution_of_three_le_right`, and
   `PaperLib.Nat.GoormaghtighConjecture.eq_of_geom_sum_eq_of_three_le`.
3. **Base-case solutions, unconditional subcase classifications, and hypothesis-sharpness
   witnesses** (unmarked, strictly under standard Lean axioms): verification of the two sporadic
   solutions `(5, 2, 3, 5)` (`31`) and `(90, 2, 3, 13)` (`8191`); impossibility of equal
   exponents `m = n` and of `(x, 2, 3, 4)`; infinite-family and concrete counterexamples
   (`PaperLib.Nat.geom_sum_two_eq_geom_sum_sub_one` and
   `PaperLib.Nat.exists_repunit_eq_two_digits`) showing necessity of `3 ≤ m`; parity forcing
   `Odd n` whenever `m = 3` and `Odd y` (`PaperLib.Nat.odd_of_geom_sum_three_eq_geom_sum_of_odd`,
   `PaperLib.Nat.IsGoormaghtighSolution.odd_of_three_of_odd`); complete classification at
   `y = 2, m = 3` for all `n ≥ 3` by integer descent
   (`PaperLib.Nat.IsGoormaghtighSolution.isSporadicGoormaghtighSolution_of_two`); and complete
   classification at `(m, n) = (3, 5)` for all bases
   (`PaperLib.Nat.IsGoormaghtighSolution.eq_five_and_two_of_three_five`).
4. **Yuan's `m = 3` theorem and corollaries** (proved here by elementary integer descent
   and a lifting argument for an integer recurrence):
   `PaperLib.Nat.yuan_goormaghtigh_three`, resolving the `m = 3` Goormaghtigh equation for odd
   right exponent `n ≥ 3` (`Odd n`, Yuan 2005; even `n ≥ 4` with even `y ≥ 4` remains an open
   subcase of Goormaghtigh's conjecture), together with the consequences
   `PaperLib.Nat.goormaghtigh_three_left`,
   `PaperLib.Nat.not_isGoormaghtighSolution_three_of_three_le`,
   `PaperLib.Nat.not_isGoormaghtighSolution_three_of_odd`,
   `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le`, and
   `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_odd`.

## Main declarations

- `PaperLib.Nat.IsGoormaghtighSolution`, `PaperLib.Nat.isGoormaghtighSolution_def`,
  `PaperLib.Nat.isGoormaghtighSolution_iff`, `PaperLib.Nat.isGoormaghtighSolution_iff_div`,
  `PaperLib.Nat.isGoormaghtighSolution_iff_mul`, `PaperLib.Nat.isGoormaghtighSolution_iff_digits`,
  `PaperLib.Nat.IsGoormaghtighSolution.div_eq`, `PaperLib.Nat.IsGoormaghtighSolution.mul_eq`,
  `PaperLib.Nat.IsGoormaghtighSolution.exp_lt`, `PaperLib.Nat.IsGoormaghtighSolution.exists_digits`
- `PaperLib.Nat.IsSporadicGoormaghtighSolution`, `PaperLib.Nat.isSporadicGoormaghtighSolution_def`,
  `PaperLib.Nat.isSporadicGoormaghtighSolution_iff`,
  `PaperLib.Nat.IsSporadicGoormaghtighSolution.isGoormaghtighSolution`
- `PaperLib.Nat.GoormaghtighConjecture`, `PaperLib.Nat.goormaghtighConjecture_def`,
  `PaperLib.Nat.goormaghtighConjecture_iff`,
  `PaperLib.Nat.GoormaghtighConjecture.not_isGoormaghtighSolution_of_three_le_right`,
  `PaperLib.Nat.GoormaghtighConjecture.eq_of_geom_sum_eq_of_three_le`
- `PaperLib.Nat.isGoormaghtighSolution_five_two_three_five`,
  `PaperLib.Nat.isGoormaghtighSolution_ninety_two_three_thirteen`,
  `PaperLib.Nat.not_isGoormaghtighSolution_self_exp`,
  `PaperLib.Nat.not_isGoormaghtighSolution_two_three_four`,
  `PaperLib.Nat.geom_sum_two_eq_geom_sum_sub_one`,
  `PaperLib.Nat.exists_repunit_eq_two_digits`,
  `PaperLib.Nat.odd_of_geom_sum_three_eq_geom_sum_of_odd`,
  `PaperLib.Nat.IsGoormaghtighSolution.odd_of_three_of_odd`,
  `PaperLib.Nat.IsGoormaghtighSolution.isSporadicGoormaghtighSolution_of_two`,
  `PaperLib.Nat.IsGoormaghtighSolution.eq_five_and_two_of_three_five`
- `PaperLib.Nat.yuan_goormaghtigh_three`
- `PaperLib.Nat.goormaghtigh_three_left`,
  `PaperLib.Nat.not_isGoormaghtighSolution_three_of_three_le`,
  `PaperLib.Nat.not_isGoormaghtighSolution_three_of_odd`,
  `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le`,
  `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_odd`
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Canonical Definitions and Basic Equivalences -/

/-- A quadruple `(x, y, m, n)` of natural numbers is a **Goormaghtigh solution** if `2 ≤ y`,
`y < x`, `3 ≤ m`, `3 ≤ n`, and `∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j`
(equivalently, `(x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1)`). -/
@[expose]
def IsGoormaghtighSolution (x y m n : ℕ) : Prop :=
  2 ≤ y ∧ y < x ∧ 3 ≤ m ∧ 3 ≤ n ∧
    ∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j

/-- Definitional equality for `PaperLib.Nat.IsGoormaghtighSolution`. -/
theorem isGoormaghtighSolution_def (x y m n : ℕ) :
    IsGoormaghtighSolution x y m n =
      (2 ≤ y ∧ y < x ∧ 3 ≤ m ∧ 3 ≤ n ∧
        ∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsGoormaghtighSolution`. -/
@[grind =]
theorem isGoormaghtighSolution_iff (x y m n : ℕ) :
    IsGoormaghtighSolution x y m n ↔
      2 ≤ y ∧ y < x ∧ 3 ≤ m ∧ 3 ≤ n ∧
        ∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j :=
  Iff.rfl

/-- Repunit division characterization of `PaperLib.Nat.IsGoormaghtighSolution`: under `2 ≤ y`,
`y < x`, `3 ≤ m`, and `3 ≤ n`, `IsGoormaghtighSolution x y m n` holds if and only if
`(x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1)`. -/
theorem isGoormaghtighSolution_iff_div {x y m n : ℕ}
    (hy : 2 ≤ y) (hyx : y < x) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsGoormaghtighSolution x y m n ↔ (x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1) := by
  have hx : 2 ≤ x := by omega
  rw [← Nat.geomSum_eq hx m, ← Nat.geomSum_eq hy n]
  exact ⟨fun h ↦ h.2.2.2.2, fun hsum ↦ ⟨hy, hyx, hm, hn, hsum⟩⟩

/-- Cross-multiplied characterization of `PaperLib.Nat.IsGoormaghtighSolution`: under `2 ≤ y`,
`y < x`, `3 ≤ m`, and `3 ≤ n`, `IsGoormaghtighSolution x y m n` holds if and only if
`(y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1)`. -/
theorem isGoormaghtighSolution_iff_mul {x y m n : ℕ}
    (hy : 2 ≤ y) (hyx : y < x) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsGoormaghtighSolution x y m n ↔ (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) := by
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hgx : x ^ m - 1 = (x - 1) * ∑ i ∈ Finset.range m, x ^ i := by
    rw [mul_comm]
    exact (geom_sum_mul_of_one_le hx1 m).symm
  have hgy : y ^ n - 1 = (y - 1) * ∑ j ∈ Finset.range n, y ^ j := by
    rw [mul_comm]
    exact (geom_sum_mul_of_one_le hy1 n).symm
  refine ⟨fun ⟨_, _, _, _, hsum⟩ ↦ ?_, fun hmul ↦ ⟨hy, hyx, hm, hn, ?_⟩⟩
  · rw [hgx, hgy, hsum]
    ring
  · rw [hgx, hgy] at hmul
    have hcomm : (x - 1) * ((y - 1) * ∑ j ∈ Finset.range n, y ^ j) =
        (y - 1) * ((x - 1) * ∑ j ∈ Finset.range n, y ^ j) := by ring
    rw [hcomm] at hmul
    have h1 : (x - 1) * ∑ i ∈ Finset.range m, x ^ i =
        (x - 1) * ∑ j ∈ Finset.range n, y ^ j :=
      Nat.mul_left_cancel (by omega : 0 < y - 1) hmul
    exact Nat.mul_left_cancel (by omega : 0 < x - 1) h1

/-- Repunit division equality for a `PaperLib.Nat.IsGoormaghtighSolution`. -/
theorem IsGoormaghtighSolution.div_eq {x y m n : ℕ} (h : IsGoormaghtighSolution x y m n) :
    (x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1) :=
  (isGoormaghtighSolution_iff_div h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h

/-- Cross-multiplied equality for a `PaperLib.Nat.IsGoormaghtighSolution`. -/
theorem IsGoormaghtighSolution.mul_eq {x y m n : ℕ} (h : IsGoormaghtighSolution x y m n) :
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) :=
  (isGoormaghtighSolution_iff_mul h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h

private lemma geom_sum_mono_right (x : ℕ) :
    Monotone (fun k ↦ ∑ i ∈ Finset.range k, x ^ i) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Finset.sum_range_succ]
    omega

private lemma geom_sum_lt_left {x y : ℕ} (hyx : y < x) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 2), y ^ j < ∑ j ∈ Finset.range (k + 2), x ^ j
  | 0 => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
    omega
  | k + 1 => by
    have ih := geom_sum_lt_left hyx k
    have hpow : y ^ (k + 2) ≤ x ^ (k + 2) := Nat.pow_le_pow_left hyx.le (k + 2)
    rw [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ _ (k + 2)]
    omega

/-- In any Goormaghtigh solution `(x, y, m, n)`, the strictly larger base `x > y` forces a strictly
smaller digit length `m < n`. -/
theorem IsGoormaghtighSolution.exp_lt {x y m n : ℕ} (h : IsGoormaghtighSolution x y m n) :
    m < n := by
  rcases h with ⟨-, hyx, -, hn, heq⟩
  by_contra! hnm
  have hn2 : n = (n - 2) + 2 := (Nat.sub_add_cancel (by omega : 2 ≤ n)).symm
  have hlt : ∑ j ∈ Finset.range n, y ^ j < ∑ j ∈ Finset.range n, x ^ j := by
    rw [hn2]
    exact geom_sum_lt_left hyx (n - 2)
  have hle : ∑ j ∈ Finset.range n, x ^ j ≤ ∑ i ∈ Finset.range m, x ^ i :=
    geom_sum_mono_right x hnm
  omega

private lemma ofDigits_replicate_one_eq_geom_sum (b k : ℕ) :
    Nat.ofDigits b (List.replicate k 1) = ∑ i ∈ Finset.range k, b ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, geom_sum_succ]
    omega

private lemma digits_geom_sum_eq_replicate_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    Nat.digits b (∑ i ∈ Finset.range k, b ^ i) = List.replicate k 1 := by
  rw [← ofDigits_replicate_one_eq_geom_sum b k]
  refine Nat.digits_ofDigits b (by omega) (List.replicate k 1) ?_ ?_
  · intro d hd
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hd
    omega
  · intro hne
    have hmem : (List.replicate k 1).getLast hne ∈ List.replicate k 1 := List.getLast_mem hne
    obtain ⟨-, hget⟩ := List.mem_replicate.mp hmem
    omega

/-- Double-base repunit digit characterization: under `2 ≤ y`, `y < x`, `3 ≤ m`, and `3 ≤ n`,
`PaperLib.Nat.IsGoormaghtighSolution x y m n` holds if and only if there exists `N : ℕ` whose
base-`x` digits consist of `m` ones and whose base-`y` digits consist of `n` ones. -/
theorem isGoormaghtighSolution_iff_digits {x y m n : ℕ}
    (hy : 2 ≤ y) (hyx : y < x) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsGoormaghtighSolution x y m n ↔
      ∃ N : ℕ, Nat.digits x N = List.replicate m 1 ∧ Nat.digits y N = List.replicate n 1 := by
  have hx : 2 ≤ x := by omega
  refine ⟨fun ⟨_, _, _, _, hsum⟩ ↦ ?_, fun ⟨N, hdx, hdy⟩ ↦ ⟨hy, hyx, hm, hn, ?_⟩⟩
  · refine ⟨∑ i ∈ Finset.range m, x ^ i, digits_geom_sum_eq_replicate_one hx m, ?_⟩
    rw [hsum]
    exact digits_geom_sum_eq_replicate_one hy n
  · have hNx : N = ∑ i ∈ Finset.range m, x ^ i := by
      have h := congrArg (Nat.ofDigits x) hdx
      simpa [Nat.ofDigits_digits, ofDigits_replicate_one_eq_geom_sum] using h
    have hNy : N = ∑ j ∈ Finset.range n, y ^ j := by
      have h := congrArg (Nat.ofDigits y) hdy
      simpa [Nat.ofDigits_digits, ofDigits_replicate_one_eq_geom_sum] using h
    exact hNx.symm.trans hNy

/-- Double-base repunit witness extracted from a `PaperLib.Nat.IsGoormaghtighSolution`. -/
theorem IsGoormaghtighSolution.exists_digits {x y m n : ℕ}
    (h : IsGoormaghtighSolution x y m n) :
    ∃ N : ℕ, Nat.digits x N = List.replicate m 1 ∧ Nat.digits y N = List.replicate n 1 :=
  (isGoormaghtighSolution_iff_digits h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h

/-- The two known sporadic solutions `(5, 2, 3, 5)` (`31 = (5^3 - 1)/4 = 2^5 - 1`) and
`(90, 2, 3, 13)` (`8191 = (90^3 - 1)/89 = 2^13 - 1`) to the Goormaghtigh equation. -/
@[expose]
def IsSporadicGoormaghtighSolution (x y m n : ℕ) : Prop :=
  (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)

/-- Definitional equality for `PaperLib.Nat.IsSporadicGoormaghtighSolution`. -/
theorem isSporadicGoormaghtighSolution_def (x y m n : ℕ) :
    IsSporadicGoormaghtighSolution x y m n =
      ((x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsSporadicGoormaghtighSolution`. -/
@[simp, grind =]
theorem isSporadicGoormaghtighSolution_iff (x y m n : ℕ) :
    IsSporadicGoormaghtighSolution x y m n ↔
      (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13) :=
  Iff.rfl

/-! ### 2. Goormaghtigh's Conjecture and Conditional Consequences -/

/-- **Goormaghtigh's Conjecture** (R. Goormaghtigh, *L'Intermédiaire des Mathématiciens* **24**
(1917), 88): the only solutions `(x, y, m, n)` in natural numbers with `2 ≤ y < x`, `3 ≤ m`, and
`3 ≤ n` to `(x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1)` are the two sporadic solutions
`(5, 2, 3, 5)` (`31`) and `(90, 2, 3, 13)` (`8191`). -/
@[expose]
def GoormaghtighConjecture : Prop :=
  ∀ ⦃x y m n : ℕ⦄, IsGoormaghtighSolution x y m n → IsSporadicGoormaghtighSolution x y m n

/-- Definitional equality for `PaperLib.Nat.GoormaghtighConjecture`. -/
theorem goormaghtighConjecture_def :
    GoormaghtighConjecture =
      (∀ ⦃x y m n : ℕ⦄,
        IsGoormaghtighSolution x y m n → IsSporadicGoormaghtighSolution x y m n) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.GoormaghtighConjecture`. -/
theorem goormaghtighConjecture_iff :
    GoormaghtighConjecture ↔
      ∀ ⦃x y m n : ℕ⦄,
        IsGoormaghtighSolution x y m n → IsSporadicGoormaghtighSolution x y m n :=
  Iff.rfl

/-- Conditional on `PaperLib.Nat.GoormaghtighConjecture`, no Goormaghtigh solution `(x, y, m, n)`
exists with smaller base `3 ≤ y`, since both sporadic solutions satisfy `y = 2`. -/
theorem GoormaghtighConjecture.not_isGoormaghtighSolution_of_three_le_right
    (hG : GoormaghtighConjecture) {x y m n : ℕ} (hy : 3 ≤ y) :
    ¬ IsGoormaghtighSolution x y m n := by
  intro hsol
  rcases hG hsol with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ <;> omega

private lemma eq_of_geom_sum_eq_self {x m n : ℕ} (hx : 1 ≤ x)
    (heq : ∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, x ^ j) : m = n := by
  have hmono : StrictMono (fun k ↦ ∑ i ∈ Finset.range k, x ^ i) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [Finset.sum_range_succ]
    have hpos : 0 < x ^ k := Nat.one_le_pow k x hx
    omega
  exact hmono.injective heq

/-- Conditional on `PaperLib.Nat.GoormaghtighConjecture`, repunits of length `≥ 3` in bases `≥ 3`
determine both their base and their length uniquely: if `3 ≤ x`, `3 ≤ y`, `3 ≤ m`, `3 ≤ n`, and
`∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j`, then `x = y` and `m = n`. -/
theorem GoormaghtighConjecture.eq_of_geom_sum_eq_of_three_le
    (hG : GoormaghtighConjecture) {x y m n : ℕ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (heq : ∑ i ∈ Finset.range m, x ^ i = ∑ j ∈ Finset.range n, y ^ j) :
    x = y ∧ m = n := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exfalso
    exact hG.not_isGoormaghtighSolution_of_three_le_right hx
      ⟨by omega, hxy, hn, hm, heq.symm⟩
  · exact ⟨rfl, eq_of_geom_sum_eq_self (by omega) heq⟩
  · exfalso
    exact hG.not_isGoormaghtighSolution_of_three_le_right hy
      ⟨by omega, hyx, hm, hn, heq⟩

/-! ### 3. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

/-- Base-case witness: `(5, 2, 3, 5)` is a Goormaghtigh solution
(`1 + 5 + 25 = 31 = 2^5 - 1`). -/
theorem isGoormaghtighSolution_five_two_three_five :
    IsGoormaghtighSolution 5 2 3 5 := by
  rw [isGoormaghtighSolution_iff]
  norm_num [Finset.sum_range_succ]

/-- Base-case witness: `(90, 2, 3, 13)` is a Goormaghtigh solution
(`1 + 90 + 8100 = 8191 = 2^13 - 1`). -/
theorem isGoormaghtighSolution_ninety_two_three_thirteen :
    IsGoormaghtighSolution 90 2 3 13 := by
  rw [isGoormaghtighSolution_iff]
  norm_num [Finset.sum_range_succ]

/-- Every sporadic solution `(x, y, m, n)` satisfies
`PaperLib.Nat.IsGoormaghtighSolution x y m n`. -/
theorem IsSporadicGoormaghtighSolution.isGoormaghtighSolution {x y m n : ℕ}
    (h : IsSporadicGoormaghtighSolution x y m n) : IsGoormaghtighSolution x y m n := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact isGoormaghtighSolution_five_two_three_five
  · exact isGoormaghtighSolution_ninety_two_three_thirteen

/-- Unconditional impossibility for equal exponents `m = n`: no pair of distinct bases `2 ≤ y < x`
can share a repunit of the same length `m ≥ 3`. -/
theorem not_isGoormaghtighSolution_self_exp (x y m : ℕ) :
    ¬ IsGoormaghtighSolution x y m m :=
  fun h ↦ (lt_irrefl m) h.exp_lt

/-- Unconditional impossibility for `(y, m, n) = (2, 3, 4)`: `1 + x + x ^ 2 = 15` has no natural
solution `x > 2` (`1 + 3 + 9 = 13 < 15 < 21 ≤ 1 + x + x ^ 2` for `x ≥ 4`). -/
theorem not_isGoormaghtighSolution_two_three_four (x : ℕ) :
    ¬ IsGoormaghtighSolution x 2 3 4 := by
  rintro ⟨-, hx, -, -, heq⟩
  norm_num [Finset.sum_range_succ] at heq
  rcases le_or_gt x 3 with hx3 | hx4
  · have hx_eq : x = 3 := by omega
    subst hx_eq
    omega
  · have hsq : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx4 2
    omega

/-- Hypothesis-sharpness family for `3 ≤ m`: for every base `y ≥ 2` and length `n ≥ 3`, setting
`x := (∑ j ∈ Finset.range n, y ^ j) - 1` yields `y < x` and
`∑ i ∈ Finset.range 2, x ^ i = ∑ j ∈ Finset.range n, y ^ j`, showing that relaxing `3 ≤ m` to
`2 ≤ m` admits infinitely many solutions. -/
theorem geom_sum_two_eq_geom_sum_sub_one {y n : ℕ} (hy : 2 ≤ y) (hn : 3 ≤ n) :
    y < (∑ j ∈ Finset.range n, y ^ j) - 1 ∧
      ∑ i ∈ Finset.range 2, ((∑ j ∈ Finset.range n, y ^ j) - 1) ^ i =
        ∑ j ∈ Finset.range n, y ^ j := by
  have hsub : ∑ j ∈ Finset.range 3, y ^ j ≤ ∑ j ∈ Finset.range n, y ^ j :=
    geom_sum_mono_right y hn
  have hr3 : ∑ j ∈ Finset.range 3, y ^ j = 1 + y + y ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  have hy2 : 4 ≤ y ^ 2 := by
    have h := Nat.pow_le_pow_left hy 2
    omega
  refine ⟨by omega, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  omega

/-- Concrete hypothesis-sharpness counterexample for `3 ≤ m`: `x = 6, y = 2` satisfies `2 ≤ y`,
`y < x`, and `(6 ^ 2 - 1) / (6 - 1) = 7 = (2 ^ 3 - 1) / (2 - 1)` (`11_6 = 111_2 = 7`), which is
not a sporadic Goormaghtigh solution. -/
theorem exists_repunit_eq_two_digits :
    ∃ x y : ℕ, 2 ≤ y ∧ y < x ∧ (x ^ 2 - 1) / (x - 1) = (y ^ 3 - 1) / (y - 1) ∧
      ¬ IsSporadicGoormaghtighSolution x y 2 3 :=
  ⟨6, 2, by decide, by decide, by decide, by simp⟩

private lemma odd_geom_sum_three (x : ℕ) : Odd (∑ i ∈ Finset.range 3, x ^ i) := by
  have hsum : ∑ i ∈ Finset.range 3, x ^ i = 1 + x + x ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum]
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨2 * k ^ 2 + k, ?_⟩
    ring
  · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
    ring

private lemma geom_sum_mod_two_of_odd {y : ℕ} (hy : Odd y) (n : ℕ) :
    (∑ j ∈ Finset.range n, y ^ j) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hy.pow (n := k))]
    omega

/-- Parity reduction for `m = 3`: for any `x, y, n : ℕ` with `Odd y`, equality
`∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j` forces `Odd n` (`1 + x + x ^ 2` is odd
while `∑ j ∈ Finset.range n, y ^ j ≡ n [MOD 2]`). -/
theorem odd_of_geom_sum_three_eq_geom_sum_of_odd {x y n : ℕ} (hy : Odd y)
    (heq : ∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j) : Odd n := by
  rw [Nat.odd_iff, ← geom_sum_mod_two_of_odd hy n, ← heq]
  exact Nat.odd_iff.mp (odd_geom_sum_three x)

/-- In any Goormaghtigh solution `(x, y, 3, n)` with `Odd y`, the right exponent `n` is odd. -/
theorem IsGoormaghtighSolution.odd_of_three_of_odd {x y n : ℕ}
    (h : IsGoormaghtighSolution x y 3 n) (hy : Odd y) : Odd n :=
  odd_of_geom_sum_three_eq_geom_sum_of_odd hy h.2.2.2.2

namespace GoormaghtighLift

open Finset

variable {R : Type*} [Ring R]

/- First, a lifting argument in an arbitrary ring.
Write Sₙ(A) = 1 + A + ⋯ + A^(n-1). For A = 1 + thD, expansion through first order
shows S_d(A) = d(1 + tW) whenever d divides t and d divides h * choose(d, 2).
Taking d = gcd(t, n) then reduces a vanishing linear observation of Sₙ(A) to
one of S_(n/d)(A^d), with the same observation modulo t. -/
private lemma block_sum (A : R) (d n : ℕ) :
    ∑ i ∈ range (d * n), A ^ i =
      (∑ i ∈ range n, (A ^ d) ^ i) * ∑ i ∈ range d, A ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, add_mul, ← pow_mul]
    simp only [pow_add, mul_sum]

private lemma expand_sum (A D : R) (s : ℕ) (h : A = 1 + s • D) (n : ℕ) :
    ∃ W : R, ∑ i ∈ range n, A ^ i =
      n • (1 : R) + s • ((n.choose 2) • D + s • W) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W + D * ((n.choose 2) • D + s • W), ?_⟩
    rw [geom_sum_succ, hW, h, add_mul, one_mul, smul_mul_assoc, mul_add D, mul_smul_comm,
      mul_one, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    simp only [Nat.reduceAdd, add_smul, smul_add, one_smul, mul_smul_comm, mul_add]
    abel

private lemma block_near (A D : R) (t h d : ℕ) (ha : A = 1 + (t * h) • D)
    (hd : d ∣ t) (hc : d ∣ h * d.choose 2) :
    ∃ W : R, (∑ i ∈ range d, A ^ i) = d • ((1 : R) + t • W) := by
  obtain ⟨V, hV⟩ := expand_sum A D (t * h) ha d
  obtain ⟨c, hc⟩ := hc
  obtain ⟨b, hb⟩ := hd
  refine ⟨c • D + h • ((b * h) • V), ?_⟩
  rw [hV, mul_smul t h, smul_add h, ← mul_smul h (d.choose 2), hc, mul_smul d c, hb]
  rw [Nat.mul_assoc d b h, mul_smul d (b * h), smul_comm h d, ← smul_add d,
    smul_comm (d * b) d, smul_add d (1 : R)]

private lemma divide_block (A D : R) (t h : ℕ) (ha : A = 1 + (t * h) • D)
    (hc : ∀ d : ℕ, d ∣ t → d ∣ h * d.choose 2)
    (n : ℕ) (hn : 0 < n) (φ : R →+ ℤ)
    (hz : φ (∑ i ∈ range n, A ^ i) = 0) : (t : ℤ) ∣ φ 1 := by
  induction n using Nat.strong_induction_on generalizing A D φ
  · rename_i n ih
    by_cases hcop : t.Coprime n
    · obtain ⟨W, hW⟩ := expand_sum A D (t * h) ha n
      rw [hW, mul_smul t h, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hz
      have hdiv : (t : ℤ) ∣ (n : ℤ) * φ 1 := by
        rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      apply Int.natCast_dvd.mpr
      exact hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdiv)
    let d := Nat.gcd t n
    have hdt := Nat.gcd_dvd_left t n
    have hdn := Nat.gcd_dvd_right t n
    have hd : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(Nat.gcd_pos_of_pos_right t hn).ne', fun he ↦ hcop (Nat.coprime_iff_gcd_eq_one.mpr he)⟩
    obtain ⟨m, he⟩ : ∃ m, n = d * m := hdn
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at he; omega)
    have hmn : m < n := by
      rw [he]
      exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hd hm)
    obtain ⟨W, hW⟩ := block_near A D t h d ha hdt (hc d hdt)
    let ψ : R →+ ℤ :=
      { toFun := fun z ↦ φ (z * (1 + t • W))
        map_zero' := by simp
        map_add' := by intros; simp [add_mul] }
    have hzero : ψ (∑ i ∈ range m, (A ^ d) ^ i) = 0 := by
      rw [he, block_sum, hW, mul_smul_comm, map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (show d ≠ 0 by omega))
    have hp : A ^ d = 1 + (t * h) • ((∑ i ∈ range d, A ^ i) * D) := by
      rw [← mul_smul_comm, show (t * h) • D = A - 1 by rw [ha]; abel, geom_sum_mul]
      abel
    have hrec := ih m hmn _ _ hp hm ψ hzero
    change (t : ℤ) ∣ φ (1 * (1 + t • W)) at hrec
    rw [one_mul, map_add, map_nsmul, nsmul_eq_mul] at hrec
    exact (dvd_add_left (dvd_mul_right (t : ℤ) (φ W))).mp hrec

/- The signed odd Lehmer recurrence can be defined here using only integers.
Modulo y a unit term must be +1 when y ≥ 3; modulo y + 1 such a term
must have index 0 or 1 modulo 4. -/
private def v (y : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | m + 2 => (y + 1) * v y (m + 1) - y ^ 2 * v y m

private lemma v_zero (y : ℤ) : v y 0 = 1 := by rw [v]

private lemma v_one (y : ℤ) : v y 1 = 1 := by rw [v]

private lemma v_add_two (y : ℤ) (m : ℕ) :
    v y (m + 2) = (y + 1) * v y (m + 1) - y ^ 2 * v y m := by rw [v]

private lemma v_one_mod (y : ℤ) (m : ℕ) : v y m ≡ 1 [ZMOD y] := by
  induction m using Nat.twoStepInduction with
  | zero => rw [v_zero]
  | one => rw [v_one]
  | more m _ ih =>
    have hz : y ≡ 0 [ZMOD y] := Int.modEq_zero_iff_dvd.mpr (dvd_refl y)
    rw [v_add_two]
    simpa using (((hz.add (Int.ModEq.refl 1)).mul ih).sub
      ((hz.pow 2).mul (Int.ModEq.refl (v y m))))

private lemma v_neg_mod (y : ℤ) (m : ℕ) : v y (m + 2) ≡ -v y m [ZMOD y + 1] := by
  have hz : y + 1 ≡ 0 [ZMOD y + 1] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hs : y ≡ -1 [ZMOD y + 1] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  rw [v_add_two]
  simpa using ((hz.mul (Int.ModEq.refl (v y (m + 1)))).sub
    ((hs.pow 2).mul (Int.ModEq.refl (v y m))))

private lemma v_four_mod (y : ℤ) (k r : ℕ) :
    v y (4 * k + r) ≡ v y r [ZMOD y + 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) + r = 4 * k + r + 2 + 2 by omega]
    have h := (v_neg_mod y (4 * k + r + 2)).trans (v_neg_mod y (4 * k + r)).neg
    rw [neg_neg] at h
    exact h.trans ih

/- If P ≡ -1 modulo t then P² ≡ 1 modulo t. When t is even the factor P - 1
also contributes a factor of 2, exactly what the binomial coefficient needs. -/
private lemma square_near (P E : R) (t : ℕ) (hp : P + 1 = t • E) :
    ∃ (h : ℕ) (D : R), P ^ 2 = 1 + (t * h) • D ∧ (∀ d : ℕ, d ∣ t → d ∣ h * d.choose 2) := by
  have hs : P ^ 2 = 1 + t • (E * (P - 1)) := by
    rw [← smul_mul_assoc, ← hp, add_mul, mul_sub, one_mul, mul_one, pow_two]
    abel
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨b, hb⟩ := ht
    have h₂ : P - 1 = 2 • (b • E - 1) := by
      rw [two_smul, sub_add_sub_comm, ← add_smul, ← hb, ← hp]
      abel
    refine ⟨2, E * (b • E - 1), ?_, ?_⟩
    · rw [hs, h₂, mul_smul_comm, mul_smul]
    · intro d _
      have hC := Nat.choose_succ_right_eq d 1
      rw [Nat.choose_one_right] at hC
      exact ⟨d - 1, by rw [Nat.mul_comm]; exact hC⟩
  · refine ⟨1, E * (P - 1), by simpa using hs, ?_⟩
    rintro d ⟨b, hb⟩
    rw [hb] at ht
    obtain ⟨k, hk⟩ := Nat.Odd.of_mul_left ht
    refine ⟨k, ?_⟩
    have hC := Nat.choose_succ_right_eq d 1
    rw [Nat.choose_one_right, show d - 1 = 2 * k by omega, ← Nat.mul_assoc, Nat.mul_comm d 2,
      Nat.mul_assoc] at hC
    rw [one_mul, ← Nat.mul_left_cancel_iff (by decide : 0 < 2), Nat.mul_comm 2 (d.choose 2)]
    exact hC

private abbrev PairEnd := Module.End ℤ (ℤ × ℤ)

private def mat (a b c d : ℤ) : PairEnd where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

private def companion (y : ℤ) : PairEnd := mat (y + 1) (-(y ^ 2)) 1 0

private lemma companion_apply (y : ℤ) (m : ℕ) :
    (companion y ^ m) (1, 1) = (v y (m + 1), v y m) := by
  induction m with
  | zero => simp [v_zero, v_one]
  | succ m ih =>
    rw [_root_.pow_succ']
    change companion y ((companion y ^ m) (1, 1)) = _
    rw [ih, v_add_two]
    simp [companion, mat, sub_eq_add_neg]

private lemma companion_near (y : ℕ) :
    ∃ (h : ℕ) (D : PairEnd), companion y ^ 4 = 1 + ((y + 1) * h) • D ∧
      (∀ d : ℕ, d ∣ y + 1 → d ∣ h * d.choose 2) := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  apply square_near _ (mat 2 (-((y : ℤ) ^ 2)) 1 (1 - (y : ℤ)))
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [pow_two, companion, mat, nsmul_eq_mul] <;> ring

private def residual (y : ℤ) : ℤ × ℤ := (y ^ 2 - 2 * y - 4, -3)

private lemma companion_residual (y : ℤ) :
    (companion y ^ 4 - 1 : PairEnd) (1, 1) = (y * (y - 1) * (y + 1)) • residual y := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
  ext <;> simp [companion, mat, residual] <;> ring

/- For the companion matrix A, put B = A⁴. The difference after 4k steps is
Sₖ(B)(B - 1)(1, 1). Remove the nonzero common scalar y(y-1)(y+1); if a coordinate
vanishes, the lifting argument forces that coordinate of the residual vector
to vanish modulo y + 1. But its coordinates are congruent to -1 and -3. -/
private lemma residual_dvd {y k : ℕ} (hy : 3 ≤ y) (hk : 0 < k) (π : ℤ × ℤ →+ ℤ)
    (he : π (v y (4 * k + 1), v y (4 * k)) = π (1, 1)) :
    (y : ℤ) + 1 ∣ π (residual y) := by
  obtain ⟨h, D, hD, hc⟩ := companion_near y
  let φ : PairEnd →+ ℤ :=
    { toFun := fun M ↦ π (M (residual y))
      map_zero' := by simp
      map_add' := by intros; simp }
  have hz : φ (∑ i ∈ range k, (companion y ^ 4) ^ i) = 0 := by
    let M : PairEnd := ∑ i ∈ range k, (companion y ^ 4) ^ i
    have hzero : π ((M * (companion y ^ 4 - 1) : PairEnd) (1, 1)) = 0 := by
      unfold M
      rw [geom_sum_mul, ← pow_mul, LinearMap.sub_apply, companion_apply, map_sub, he]
      exact sub_self _
    change π (M ((companion y ^ 4 - 1 : PairEnd) (1, 1))) = 0 at hzero
    rw [companion_residual, map_smul, map_zsmul, zsmul_eq_mul, Int.cast_id] at hzero
    have hne : (y : ℤ) * (y - 1) * (y + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  simpa [φ] using divide_block _ _ _ _ hD hc k hk φ hz

private lemma v_ne_one {y m : ℕ} (hy : 3 ≤ y) (hm : 2 ≤ m) : v y m ≠ 1 := by
  intro h
  let k := m / 4
  have hn : ¬ (1 : ℤ) ≡ -1 [ZMOD (y : ℤ) + 1] := by
    intro he
    have ht : (y : ℤ) + 1 ∣ 2 := by
      simpa using Int.modEq_iff_dvd.mp he.symm
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
    omega
  rcases (show m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 by
    dsimp [k]; omega) with h0 | h1 | h2 | h3
  · have ht : (y : ℤ) + 1 ∣ -3 :=
      residual_dvd hy (show 0 < k by omega) (AddMonoidHom.snd ℤ ℤ) (by simpa [h0] using h)
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) (dvd_neg.mp ht)
    omega
  · have ht : (y : ℤ) + 1 ∣ (y : ℤ) ^ 2 - 2 * y - 4 :=
      residual_dvd hy (show 0 < k by omega) (AddMonoidHom.fst ℤ ℤ) (by simpa [h1] using h)
    have ht' : (y : ℤ) + 1 ∣ 1 := by
      have hd := dvd_sub (dvd_mul_right ((y : ℤ) + 1) (y - 3)) ht
      rwa [show ((y : ℤ) + 1) * (y - 3) - (y ^ 2 - 2 * y - 4) = 1 by ring] at hd
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) ht'
    omega
  · have hh := (v_four_mod y k 2).trans (v_neg_mod y 0)
    rw [← h2, h, v_zero] at hh
    exact hn hh
  · have hh := (v_four_mod y k 3).trans (v_neg_mod y 1)
    rw [← h3, h, v_one] at hh
    exact hn hh

private lemma yuan_lehmer_ne_one {y m : ℕ} (hy : 3 ≤ y) (hm : 2 ≤ m) :
    (v y m).natAbs ≠ 1 := by
  intro ha
  rcases Int.natAbs_eq_iff.mp ha with h | h
  · exact v_ne_one hy hm h
  · have hh := Int.modEq_iff_dvd.mp (v_one_mod y m)
    rw [h] at hh
    have ht : (y : ℤ) ∣ 2 := by simpa using hh
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
    omega

/- The exceptional base. With E = (−A²−1)/3 and w_j = (−1)^j v_(2j),
the first four binomial terms give w_j − 1 = 9j(j−1)(j−3) modulo a
strictly higher power of 3. This also accounts for the exceptional indices. -/

private def q (j : ℕ) := j * (j - 1) * (j - 3)

private lemma q_ne_zero {j : ℕ} (hj : 4 ≤ j) : q j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)

private lemma fourth_dvd {j l : ℕ} (hl : 4 ≤ l) :
    q j ∣ l.factorial * j.choose l := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_mul_descFactorial hl]
  apply dvd_mul_of_dvd_right
  refine ⟨j - 2, ?_⟩
  simp only [q, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private lemma fact_bd {l : ℕ} (hl : 4 ≤ l) :
    l.factorial.factorization 3 + 3 ≤ l := by
  rcases eq_or_lt_of_le hl with rfl | h
  · have ht : ¬ 3 ^ 2 ∣ Nat.factorial 4 := by decide
    rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 4)] at ht
    omega
  · have hdiv := Nat.factorization_factorial_le_div_pred Nat.prime_three l
    omega

private lemma higher_dvd {j l : ℕ} (hl : 4 ≤ l) (hj : l ≤ j) :
    3 ^ ((q j).factorization 3 + 3) ∣ 3 ^ l * j.choose l := by
  have hc := (Nat.choose_pos hj).ne'
  have hq := q_ne_zero (hl.trans hj)
  have ht := (Nat.factorization_le_iff_dvd hq (mul_ne_zero (Nat.factorial_ne_zero l) hc)).mpr
    (fourth_dvd hl)
  have ht' := ht 3
  rw [Nat.factorization_mul (Nat.factorial_ne_zero l) hc, Finsupp.add_apply] at ht'
  have hp : (3 : ℕ) ^ l ≠ 0 := by positivity
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero hp hc),
    Nat.factorization_mul hp hc, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three]
  have := fact_bd hl
  omega

private lemma third_not_dvd {j : ℕ} (hj : 4 ≤ j) :
    ¬ 3 ^ ((q j).factorization 3 + 3) ∣ 9 * q j := by
  have hq := q_ne_zero hj
  rw [show 9 = 3 ^ 2 by rfl,
    Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hq),
    Nat.factorization_mul (by decide : (3 : ℕ) ^ 2 ≠ 0) hq,
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_three]
  omega

private def E : PairEnd := mat (-2) 4 (-1) 1

private def C : PairEnd := (3 : ℕ) • E + 1

private lemma C_eq : C = -(companion 2 ^ 2) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [C, E, companion, mat, pow_two, nsmul_eq_mul] <;> ring

private lemma C_step (j : ℕ) :
    (C ^ j) (1, 1) = (-1 : ℤ) ^ j • (v 2 (2 * j + 1), v 2 (2 * j)) := by
  have h : C = (-1 : ℤ) • (companion 2 ^ 2) := by simp [C_eq]
  rw [h, smul_pow, ← pow_mul, LinearMap.smul_apply, companion_apply]

private def first : PairEnd →+ ℤ where
  toFun M := (M (1, 1)).1
  map_zero' := rfl
  map_add' := by intros; rfl

private def second : PairEnd →+ ℤ where
  toFun M := (M (1, 1)).2
  map_zero' := rfl
  map_add' := by intros; rfl

private lemma C_term (j : ℕ) (φ : PairEnd →+ ℤ) :
    φ (C ^ j) =
    ∑ l ∈ range (j + 1), ((3 ^ l * j.choose l : ℕ) : ℤ) * φ (E ^ l) := by
  rw [C, (Commute.one_right ((3 : ℕ) • E)).add_pow, map_sum]
  apply sum_congr rfl
  intro l _
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, smul_pow, ← mul_smul,
    Nat.mul_comm, map_nsmul, nsmul_eq_mul]

private lemma unit_observation {j : ℕ} {φ : PairEnd →+ ℤ} (hp : φ 1 = 1)
    (ha : (φ (C ^ j)).natAbs = 1) : φ (C ^ j) = 1 := by
  rcases Int.natAbs_eq_iff.mp ha with h | h
  · exact h
  · have hz : φ (C ^ j - 1) = (3 : ℤ) * φ ((∑ i ∈ range j, C ^ i) * E) := by
      rw [← geom_sum_mul, show C - 1 = (3 : ℕ) • E by simp [C],
        mul_smul_comm, map_nsmul, nsmul_eq_mul]
      rfl
    rw [map_sub, hp, h] at hz
    omega

private lemma first_ne {j : ℕ} (hj : 0 < j) : first (C ^ j) ≠ 1 := by
  intro h
  have hp : first 1 = 1 := rfl
  have hzero : first (C ^ j - 1) = 0 := by rw [map_sub, h, hp, sub_self]
  rw [← geom_sum_mul, show C - 1 = (3 : ℕ) • E by simp [C],
    mul_smul_comm, map_nsmul, nsmul_eq_mul] at hzero
  let ψ : PairEnd →+ ℤ :=
    { toFun := fun M ↦ first (M * E)
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  have hh : C = 1 + (3 * 1 : ℕ) • E := by rw [C, mul_one, add_comm]
  have hd : ∀ d : ℕ, d ∣ 3 → d ∣ 1 * d.choose 2 := by
    intro d hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with rfl | rfl <;> decide
  have hz := divide_block C E 3 1 hh hd j hj ψ
    ((mul_eq_zero.mp hzero).resolve_left (by decide))
  have he : ψ 1 = 2 := by
    change first (1 * E) = 2
    rw [one_mul]
    rfl
  rw [he] at hz
  exact (by decide : ¬ (3 : ℤ) ∣ 2) hz

private lemma expansion_head {j : ℕ} (hj : 4 ≤ j) :
    (∑ l ∈ range 4, ((3 ^ l * j.choose l : ℕ) : ℤ) * second (E ^ l)) =
      1 + 9 * (q j : ℤ) := by
  have h₂ := Nat.descFactorial_eq_factorial_mul_choose j 2
  have h₃ := Nat.descFactorial_eq_factorial_mul_choose j 3
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h₂ h₃
  zify [show 1 ≤ j by omega, show 2 ≤ j by omega] at h₂ h₃
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    show second (E ^ 0) = 1 by rfl, show second (E ^ 1) = 0 by rfl,
    show second (E ^ 2) = -2 by rfl, show second (E ^ 3) = 2 by rfl]
  norm_num [q, Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_sub (show 3 ≤ j by omega)]
  linear_combination 9 * h₂ - 9 * h₃

private lemma second_ne {j : ℕ} (hj : 4 ≤ j) : second (C ^ j) ≠ 1 := by
  intro h
  let d : ℕ := 3 ^ ((q j).factorization 3 + 3)
  let term (l : ℕ) := ((3 ^ l * j.choose l : ℕ) : ℤ) * second (E ^ l)
  have hd : (d : ℤ) ∣ (∑ l ∈ Ico 4 (j + 1), term l) := by
    apply dvd_sum
    intro l hl
    obtain ⟨h1, h2⟩ := mem_Ico.mp hl
    apply dvd_mul_of_dvd_left
    exact_mod_cast higher_dvd h1 (show l ≤ j by omega)
  rw [C_term, ← sum_range_add_sum_Ico _ (show 4 ≤ j + 1 by omega), expansion_head hj] at h
  have he : (∑ l ∈ Ico 4 (j + 1), term l) = -(9 * (q j : ℤ)) := by
    change 1 + 9 * (q j : ℤ) + ∑ l ∈ Ico 4 (j + 1), term l = 1 at h
    omega
  rw [he, dvd_neg] at hd
  exact third_not_dvd hj (by exact_mod_cast hd)

private lemma base_two {m : ℕ} (ha : (v 2 m).natAbs = 1) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 := by
  let j := m / 2
  rcases (show m = 2 * j ∨ m = 2 * j + 1 by dsimp [j]; omega) with he | ho
  · have hh : (second (C ^ j)).natAbs = 1 := by
      change ((C ^ j) (1, 1)).2.natAbs = 1
      rw [C_step, Prod.smul_snd, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul,
        Int.natAbs_pow, ← he, ha]
      simp
    have heq := unit_observation (show second 1 = 1 by rfl) hh
    have hj : j < 4 := by
      by_contra! hj
      exact second_ne hj heq
    have h2 : j ≠ 2 := by
      intro h2
      rw [h2] at heq
      exact (by decide : second (C ^ 2) ≠ 1) heq
    omega
  · have hh : (first (C ^ j)).natAbs = 1 := by
      change ((C ^ j) (1, 1)).1.natAbs = 1
      rw [C_step, Prod.smul_fst, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul,
        Int.natAbs_pow, ← ho, ha]
      simp
    have heq := unit_observation (show first 1 = 1 by rfl) hh
    have hj : j = 0 := by
      by_contra! hj
      exact first_ne (Nat.pos_of_ne_zero hj) heq
    omega

/- Positive Pell solutions have one coherent residue modulo the full modulus 2y,
even for composite y. The step uses the norm-one element 2y−1−2√(y(y−1)). -/
private theorem square_residue {y X W : ℤ} (hy : 2 ≤ y) (hx : Odd X) (hw : 1 ≤ W)
    (he : (y - 1) * X ^ 2 + (3 * y + 1) = 4 * y * W ^ 2) :
    ∃ k : ℤ, X ^ 2 = (2 * y * k + 1) ^ 2 := by
  suffices h : ∀ b : ℕ, ∀ U Z : ℤ, 1 ≤ U → U ≤ (b : ℤ) → Odd Z →
      (y - 1) * Z ^ 2 + (3 * y + 1) = 4 * y * U ^ 2 →
      ∃ k : ℤ, Z ^ 2 = (2 * y * k + 1) ^ 2 from h W.toNat W X hw (by omega) hx he
  intro b
  induction b with
  | zero => intro U Z hU hU' _ _; omega
  | succ b ih =>
    intro U Z hU hU' hZ h
    let z := |Z|
    have hz2 : z ^ 2 = Z ^ 2 := sq_abs _
    have hzOdd : Odd z := by
      rcases abs_choice Z with h' | h'
      · rw [show z = Z from h']; exact hZ
      · rw [show z = -Z from h']; exact hZ.neg
    obtain ⟨k, hk⟩ := hzOdd
    have hz : 1 ≤ z := by have := abs_nonneg Z; dsimp [z] at *; omega
    rw [← hz2] at h ⊢
    by_cases hle : z ≤ 2 * U
    · have hz' : z + 1 ≤ 2 * U := by omega
      have hs : (z + 1) ^ 2 ≤ (2 * U) ^ 2 := by nlinarith
      have ha : 0 ≤ 4 * U ^ 2 - z ^ 2 - 3 := by nlinarith
      have hb : 0 ≤ y * (4 * U ^ 2 - z ^ 2 - 3) := mul_nonneg (by omega) ha
      refine ⟨0, ?_⟩
      nlinarith
    let U' := (2 * y - 1) * U - (y - 1) * z
    let Z' := (2 * y - 1) * z - 4 * y * U
    have hlt : U' < U := by
      dsimp [U']
      nlinarith [mul_pos (show 0 < y - 1 by omega) (show 0 < z - 2 * U by omega)]
    have hWpos : 1 ≤ U' := by
      let T := (2 * y - 1) * U + (y - 1) * z
      have ht : 0 ≤ T := by
        unfold T
        exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
      have hn : U' * T = U ^ 2 + (y - 1) * (3 * y + 1) := by
        unfold U' T
        linear_combination -(y - 1) * h
      by_contra! h0
      have hneg := mul_nonpos_of_nonpos_of_nonneg (show U' ≤ 0 by omega) ht
      nlinarith
    have hx' : Odd Z' := by
      refine ⟨y * z - 2 * y * U - k - 1, ?_⟩
      dsimp [Z']
      linear_combination -hk
    have he' : (y - 1) * Z' ^ 2 + (3 * y + 1) = 4 * y * U' ^ 2 := by
      dsimp [U', Z']
      linear_combination h
    obtain ⟨r, hr⟩ := ih U' Z' hWpos (by omega) hx' he'
    rw [show Z' = 2 * y * (z - 2 * U) - z by unfold Z'; ring] at hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with hp | hn
    · refine ⟨r - z + 2 * U, ?_⟩
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      right
      linarith
    · refine ⟨z - 2 * U + r, ?_⟩
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      left
      linarith

/- In the quadratic norm a² + (y+1)ab + y²b² the linear observation a+b ≡ 1
modulo y selects the divisible root, so the entire step can be carried out
over the integers with no prime-by-prime argument. -/
private theorem norm_descent {y : ℤ} (hy : 2 ≤ y) (v : ℕ → ℤ) (h0 : v 0 = 1) (h1 : v 1 = 1)
    (hv : ∀ j, v (j + 2) = (y + 1) * v (j + 1) - y ^ 2 * v j)
    (m : ℕ) {a b : ℤ} (hs : y ∣ a + b - 1)
    (hn : a ^ 2 + (y + 1) * a * b + y ^ 2 * b ^ 2 = y ^ (2 * m)) :
    ∃ s : ℤ, s ^ 2 = 1 ∧ a + b = s * v m ∧
      a + (y + 1 - y ^ 2) * b = s * v (m + 1) := by
  induction m generalizing a b with
  | zero =>
    rw [mul_zero, pow_zero] at hn
    have hb : b = 0 := by
      by_contra hb
      have hb' : 1 ≤ b ^ 2 := by
        rcases Int.lt_or_gt_of_ne hb with h | h <;> nlinarith
      have hΔ : 7 ≤ (3 * y + 1) * (y - 1) := by nlinarith
      have hquad : (2 * a + (y + 1) * b) ^ 2 + (3 * y + 1) * (y - 1) * b ^ 2 = 4 := by
        linear_combination 4 * hn
      have hlow := mul_le_mul hΔ hb' (by decide : (0 : ℤ) ≤ 1)
        (show 0 ≤ (3 * y + 1) * (y - 1) by omega)
      linarith [sq_nonneg (2 * a + (y + 1) * b)]
    subst b
    exact ⟨a, by simpa using hn, by simp [h0], by simp [h1]⟩
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add] at hn
    have hd : y ^ 2 ∣ a := by
      have h₂ : IsCoprime (a + (y + 1) * b) (y ^ 2) := by
        obtain ⟨r, hr⟩ := hs
        refine ⟨1 - y * (r + b), (r + b) ^ 2, ?_⟩
        linear_combination (1 - y * (r + b)) * hr
      apply h₂.symm.dvd_of_dvd_mul_left
      exact ⟨y ^ (2 * m) - b ^ 2, by linear_combination hn⟩
    obtain ⟨d, hd⟩ := dvd_neg.mpr hd
    have hA : a = -(y ^ 2 * d) := by omega
    let c := b - (y + 1) * d
    have hB : b = c + (y + 1) * d := by unfold c; ring
    have hs' : y ∣ c + d - 1 := by
      obtain ⟨r, hr⟩ := hs
      refine ⟨r + (y - 1) * d, ?_⟩
      unfold c
      linear_combination hr - hA
    have hn' : c ^ 2 + (y + 1) * c * d + y ^ 2 * d ^ 2 = y ^ (2 * m) := by
      rw [hA, hB] at hn
      apply mul_right_cancel₀ (show y ^ 2 ≠ 0 by exact pow_ne_zero _ (by omega))
      linear_combination hn
    obtain ⟨s, hu, hv₀, hv₁⟩ := ih hs' hn'
    refine ⟨s, hu, ?_, ?_⟩
    · rw [hA, hB]
      linear_combination hv₁
    · rw [hA, hB, hv]
      linear_combination (y + 1) * hv₁ - y ^ 2 * hv₀

/- Every odd-exponent solution gives a unit term of the signed recurrence. -/
private theorem norm_to_unit {y X : ℤ} (hy : 2 ≤ y) (hx : Odd X)
    (v : ℕ → ℤ) (h0 : v 0 = 1) (h1 : v 1 = 1)
    (hv : ∀ j, v (j + 2) = (y + 1) * v (j + 1) - y ^ 2 * v j) (m : ℕ)
    (he : (y - 1) * X ^ 2 + (3 * y + 1) = 4 * y ^ (2 * m + 1)) :
    (v m).natAbs = 1 := by
  have hpow : 4 * y ^ (2 * m + 1) = 4 * y * (y ^ m) ^ 2 := by
    rw [pow_succ, mul_comm (2 : ℕ) m, pow_mul]
    ring
  rw [hpow] at he
  obtain ⟨k, hk⟩ := square_residue hy hx (one_le_pow₀ (by omega) : 1 ≤ y ^ m) he
  rw [hk, ← pow_mul, mul_comm m 2] at he
  have hn : (1 - k) ^ 2 + (y + 1) * (1 - k) * k + y ^ 2 * k ^ 2 = y ^ (2 * m) := by
    apply mul_left_cancel₀ (show 4 * y ≠ 0 by omega)
    linear_combination he
  obtain ⟨s, hs, heq, -⟩ := norm_descent hy v h0 h1 hv m (by simp) hn
  have h1' : s * v m = 1 := by linarith
  have h2' : v m = s := by linear_combination s * h1' - v m * hs
  rw [h2', Int.natAbs_eq_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s ^ 2 = (1 : ℤ) ^ 2 by simpa using hs)
    with h | h <;> simp [h]

private theorem square_classification {y m : ℕ} {X : ℤ} (hy : 2 ≤ y) (hx : Odd X)
    (he : ((y : ℤ) - 1) * X ^ 2 + (3 * y + 1) = 4 * (y : ℤ) ^ (2 * m + 1)) :
    m = 0 ∨ m = 1 ∨ (y = 2 ∧ (m = 2 ∨ m = 6)) := by
  have hh := norm_to_unit (by exact_mod_cast hy : (2 : ℤ) ≤ y) hx
    (v y) (v_zero y) (v_one y) (v_add_two y) m he
  rcases eq_or_lt_of_le hy with rfl | h3
  · have := base_two (m := m) hh
    omega
  · have hm : m < 2 := by
      by_contra! hm
      exact yuan_lehmer_ne_one h3 hm hh
    omega

end GoormaghtighLift

private theorem odd_classification {x y n : ℕ} (h : IsGoormaghtighSolution x y 3 n) (hn : Odd n) :
    IsSporadicGoormaghtighSolution x y 3 n := by
  obtain ⟨m, rfl⟩ := hn
  have hm := h.exp_lt
  have hy := h.1
  have hx := h.2.1
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx1
  have hyn : 1 ≤ y ^ (2 * m + 1) := Nat.one_le_pow (2 * m + 1) y hy1
  have hm' := h.mul_eq
  zify [hy1, hx1, hx3, hyn] at hm'
  have he : ((y : ℤ) - 1) * ((x : ℤ) ^ 2 + x + 1) = (y : ℤ) ^ (2 * m + 1) - 1 := by
    apply mul_left_cancel₀ (by omega : (x : ℤ) - 1 ≠ 0)
    linear_combination hm'
  have hs : ((y : ℤ) - 1) * (2 * (x : ℤ) + 1) ^ 2 + (3 * (y : ℤ) + 1) =
      4 * (y : ℤ) ^ (2 * m + 1) := by
    linear_combination 4 * he
  rcases GoormaghtighLift.square_classification hy
      (show Odd (2 * (x : ℤ) + 1) from ⟨x, rfl⟩) hs with
    h0 | h1 | ⟨rfl, rfl | rfl⟩
  · omega
  · omega
  · norm_num at he
    exact Or.inl ⟨by nlinarith, rfl, rfl, rfl⟩
  · norm_num at he
    exact Or.inr ⟨by nlinarith, rfl, rfl, rfl⟩

/-- Classification at base two for arbitrary exponent. Odd exponents follow from
the general theorem and even exponents would give two large squares differing by 7. -/
theorem IsGoormaghtighSolution.isSporadicGoormaghtighSolution_of_two {x n : ℕ}
    (h : IsGoormaghtighSolution x 2 3 n) : IsSporadicGoormaghtighSolution x 2 3 n := by
  by_cases hodd : Odd n
  · exact odd_classification h hodd
  have heven : Even n := Nat.not_odd_iff_even.mp hodd
  exfalso
  rcases h with ⟨-, hx, -, -, heq⟩
  have h2 : ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
    simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) n
  have hx3 : ∑ i ∈ Finset.range 3, x ^ i = 1 + x + x ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hx3, h2] at heq
  have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hrn : 2 ^ (n + 2) = (2 * x + 1) ^ 2 + 7 := by
    have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
    have hsq : (2 * x + 1) ^ 2 + 7 = 4 * (1 + x + x ^ 2 + 1) := by ring
    omega
  obtain ⟨j, hj⟩ := heven
  let u := 2 ^ (j + 1)
  have hsq : u ^ 2 = (2 * x + 1) ^ 2 + 7 := by
    rw [← hrn, hj, show j + j + 2 = (j + 1) * 2 by omega, pow_mul]
  have hlt : 2 * x + 1 < u := by nlinarith
  have hv : 2 * x + 1 + 1 ≤ u := by omega
  nlinarith

/-- Unconditional classification at `(m, n) = (3, 5)` across all bases `2 ≤ y < x`: quadratic
sandwiching of `(2 * x + 1) ^ 2 + 3 = 4 * ∑ j ∈ Finset.range 5, y ^ j` forces `(x, y) = (5, 2)`. -/
theorem IsGoormaghtighSolution.eq_five_and_two_of_three_five {x y : ℕ}
    (h : IsGoormaghtighSolution x y 3 5) : x = 5 ∧ y = 2 := by
  rcases h with ⟨hy, -, -, -, heq⟩
  have h4 : (2 * x + 1) ^ 2 + 3 = 4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) := by
    have hx3 : ∑ i ∈ Finset.range 3, x ^ i = 1 + x + x ^ 2 := by
      simp [Finset.sum_range_succ, add_assoc]
    have hy5 : ∑ j ∈ Finset.range 5, y ^ j = 1 + y + y ^ 2 + y ^ 3 + y ^ 4 := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [hx3, hy5] at heq
    linarith [show (2 * x + 1) ^ 2 + 3 = 4 * (1 + x + x ^ 2) by ring]
  have hgt : 2 * y ^ 2 + y < 2 * x + 1 := by
    by_contra! hle
    have hsq : (2 * x + 1) ^ 2 ≤ (2 * y ^ 2 + y) ^ 2 := Nat.pow_le_pow_left hle 2
    have hid : (2 * y ^ 2 + y) ^ 2 + 3 + (3 * y ^ 2 + 4 * y + 1) =
        4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) := by ring
    omega
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · set y₀ := k + k
    have hge : 2 * y₀ ^ 2 + y₀ + 1 ≤ 2 * x + 1 := by omega
    have hsq : (2 * y₀ ^ 2 + y₀ + 1) ^ 2 ≤ (2 * x + 1) ^ 2 := Nat.pow_le_pow_left hge 2
    have hid : 4 * (1 + y₀ + y₀ ^ 2 + y₀ ^ 3 + y₀ ^ 4) + y₀ * (y₀ - 2) =
        (2 * y₀ ^ 2 + y₀ + 1) ^ 2 + 3 := by
      zify [hy]
      ring
    have hy2_eq : y₀ = 2 := by
      by_contra hne
      have hpos : 0 < y₀ * (y₀ - 2) := Nat.mul_pos (by omega) (by omega)
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    exact ⟨by nlinarith, rfl⟩
  · exfalso
    set y₀ := 2 * k + 1
    have hge : 2 * y₀ ^ 2 + y₀ + 2 ≤ 2 * x + 1 := by omega
    have hsq : (2 * y₀ ^ 2 + y₀ + 2) ^ 2 ≤ (2 * x + 1) ^ 2 := Nat.pow_le_pow_left hge 2
    have hid : 4 * (1 + y₀ + y₀ ^ 2 + y₀ ^ 3 + y₀ ^ 4) + (5 * y₀ ^ 2 + 3) =
        (2 * y₀ ^ 2 + y₀ + 2) ^ 2 + 3 := by ring
    omega

/-! ### 4. Proof of Yuan's Theorem and Standard Corollaries -/

/-- **Yuan's Theorem on the `m = 3` Goormaghtigh Equation for Odd `n`** (Pingzhi Yuan, *On the
diophantine equation $(x^3 - 1)/(x - 1) = (y^n - 1)/(y - 1)$*, *J. Number Theory* **112** (2005),
20--25): every Goormaghtigh solution `(x, y, 3, n)` with `2 ≤ y < x` and odd `n ≥ 3` (`Odd n`) to
`∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j` is one of the two sporadic solutions
`(5, 2, 3, 5)` (`31`) or `(90, 2, 3, 13)` (`8191`).

The independent integer proof uses a descending Pell coordinate, an integral binary
quadratic form, and a lifting argument for the signed odd Lehmer subsequence. -/
theorem yuan_goormaghtigh_three {x y n : ℕ} (h : IsGoormaghtighSolution x y 3 n) (hn : Odd n) :
    IsSporadicGoormaghtighSolution x y 3 n := by
  exact odd_classification h hn

/-- Explicit classification of Goormaghtigh solutions with left exponent `m = 3` and odd right
exponent `n`: any solution `(x, y, 3, n)` with `Odd n` satisfies `(x, y, n) = (5, 2, 5)` or
`(x, y, n) = (90, 2, 13)`. -/
theorem goormaghtigh_three_left {x y n : ℕ} (h : IsGoormaghtighSolution x y 3 n) (hn : Odd n) :
    (x = 5 ∧ y = 2 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ n = 13) := by
  rcases yuan_goormaghtigh_three h hn with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- Nonexistence of Goormaghtigh solutions with `m = 3`, smaller base `3 ≤ y`, and odd right
exponent `n`: no `3`-digit base-`x` repunit equals an odd-length base-`y` repunit (`n ≥ 3` odd)
when `3 ≤ y < x`. -/
theorem not_isGoormaghtighSolution_three_of_three_le {x y n : ℕ} (hy : 3 ≤ y) (hn : Odd n) :
    ¬ IsGoormaghtighSolution x y 3 n := by
  intro h
  rcases goormaghtigh_three_left h hn with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega

/-- Unconditional nonexistence of Goormaghtigh solutions with `m = 3` and odd smaller base `y`: for
any odd `y`, parity forces `Odd n` and `2 ≤ y` forces `3 ≤ y`, so no Goormaghtigh solution
`(x, y, 3, n)` exists. -/
theorem not_isGoormaghtighSolution_three_of_odd {x y n : ℕ} (hy : Odd y) :
    ¬ IsGoormaghtighSolution x y 3 n := fun h ↦
  not_isGoormaghtighSolution_three_of_three_le
    (by obtain ⟨k, rfl⟩ := hy; have := h.1; omega)
    (h.odd_of_three_of_odd hy) h

/-- Uniqueness of `3`-digit repunits against odd-length repunits of length `≥ 3` in bases `≥ 3`:
if `3 ≤ x`, `3 ≤ y`, `3 ≤ n`, `Odd n`, and
`∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j`, then `x = y` and `n = 3`. -/
theorem eq_of_geom_sum_three_eq_geom_sum_of_three_le {x y n : ℕ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hn : 3 ≤ n) (hn_odd : Odd n)
    (heq : ∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j) :
    x = y ∧ n = 3 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exfalso
    have hsol : IsGoormaghtighSolution y x n 3 := ⟨by omega, hxy, hn, le_rfl, heq.symm⟩
    exact absurd hsol.exp_lt (by omega)
  · exact ⟨rfl, (eq_of_geom_sum_eq_self (by omega) heq).symm⟩
  · exfalso
    exact not_isGoormaghtighSolution_three_of_three_le hy hn_odd ⟨by omega, hyx, le_rfl, hn, heq⟩

/-- Unconditional uniqueness of `3`-digit repunits in bases `≥ 3` against repunits of arbitrary
length `n ≥ 3` in any odd base `y ≥ 2`: parity automatically forces `Odd n` (`1 + x + x ^ 2` is odd
while `∑ j ∈ Finset.range n, y ^ j ≡ n [MOD 2]`) and `Odd y` with `2 ≤ y` gives `3 ≤ y`, yielding
`x = y` and `n = 3`. -/
theorem eq_of_geom_sum_three_eq_geom_sum_of_odd {x y n : ℕ}
    (hx : 3 ≤ x) (hy : 2 ≤ y) (hy_odd : Odd y) (hn : 3 ≤ n)
    (heq : ∑ i ∈ Finset.range 3, x ^ i = ∑ j ∈ Finset.range n, y ^ j) :
    x = y ∧ n = 3 :=
  eq_of_geom_sum_three_eq_geom_sum_of_three_le hx
    (by obtain ⟨k, rfl⟩ := hy_odd; omega) hn
    (odd_of_geom_sum_three_eq_geom_sum_of_odd hy_odd heq) heq

end PaperLib.Nat
