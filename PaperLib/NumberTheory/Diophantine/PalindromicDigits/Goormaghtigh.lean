module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs

import PaperLib.NumberTheory.Diophantine.RamanujanNagell
import PaperLib.NumberTheory.Diophantine.PalindromicDigits.GoormaghtighLehmerReduction
import PaperLib.NumberTheory.Diophantine.PalindromicDigits.GoormaghtighPellReduction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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
   `y = 2, m = 3` for all `n ≥ 3` via the Ramanujan–Nagell theorem
   (`PaperLib.Nat.IsGoormaghtighSolution.isSporadicGoormaghtighSolution_of_two`); and complete
   classification at `(m, n) = (3, 5)` for all bases
   (`PaperLib.Nat.IsGoormaghtighSolution.eq_five_and_two_of_three_five`).
4. **Yuan's `m = 3` theorem and corollaries** (proved via `GoormaghtighPellReduction`,
   `GoormaghtighLehmerReduction`, and an elementary four-step recurrence argument):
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

## References

* Satvik Beri, Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and
  Mertens' theorem*, arXiv:2505.08160 (2025) (source licensed under CC BY 4.0).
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

/-- Unconditional classification of `(x, 2, 3, n)` for all `n ≥ 3` (both even and odd): completing
the square `(2 * x + 1) ^ 2 + 7 = 2 ^ (n + 2)` and applying the Ramanujan–Nagell theorem shows that
every Goormaghtigh solution with `y = 2` and `m = 3` is one of `(5, 2, 3, 5)` or `(90, 2, 3, 13)`.
-/
theorem IsGoormaghtighSolution.isSporadicGoormaghtighSolution_of_two {x n : ℕ}
    (h : IsGoormaghtighSolution x 2 3 n) : IsSporadicGoormaghtighSolution x 2 3 n := by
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
  rcases Nat.two_pow_sub_seven_eq_sq_iff.mp hrn with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · omega
  · omega
  · exact Or.inl ⟨by omega, rfl, rfl, by omega⟩
  · exact Or.inr ⟨by omega, rfl, rfl, by omega⟩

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

Proved here by combining the Ramanujan–Nagell classification at `y = 2`, quadratic sandwiching at
`n = 5`, generalized Pell orbit congruence descent (`PaperLib.Nat.exists_sign_two_mul_pow_dvd_sub`),
quadratic-algebra Hensel descent (`PaperLib.Nat.lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three`),
and a four-step lifting argument for the resulting integer Lehmer sequence
(`PaperLib.Nat.lehmerSeqInt_goormaghtigh_natAbs_ne_one`). -/
theorem yuan_goormaghtigh_three {x y n : ℕ} (h : IsGoormaghtighSolution x y 3 n) (hn : Odd n) :
    IsSporadicGoormaghtighSolution x y 3 n := by
  rcases eq_or_lt_of_le h.1 with rfl | hy3
  · exact h.isSporadicGoormaghtighSolution_of_two
  · exfalso
    have hy3' : 3 ≤ y := hy3
    obtain ⟨m, rfl⟩ := hn
    have hm1 : 1 ≤ m := by
      have := h.2.2.2.1
      omega
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact not_isGoormaghtighSolution_self_exp x y 3 h
    · have hm2' : 2 ≤ m := hm2
      rcases eq_or_lt_of_le hm2' with rfl | hm3
      · obtain ⟨-, rfl⟩ := h.eq_five_and_two_of_three_five
        omega
      · have hm3' : 3 ≤ m := hm3
        have hx1 : 1 ≤ x := by
          have := h.2.1
          omega
        have hy1 : 1 ≤ y := by omega
        have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx1
        have hyn : 1 ≤ y ^ (2 * m + 1) := Nat.one_le_pow (2 * m + 1) y hy1
        have hmul_nat := h.mul_eq
        have hmul_int : ((y : ℤ) - 1) * ((x : ℤ) ^ 3 - 1) =
            ((x : ℤ) - 1) * ((y : ℤ) ^ (2 * m + 1) - 1) := by
          zify [hy1, hx1, hx3, hyn] at hmul_nat
          exact hmul_nat
        have h_sum_int : ((y : ℤ) - 1) * ((x : ℤ) ^ 2 + (x : ℤ) + 1) =
            (y : ℤ) ^ (2 * m + 1) - 1 := by
          have hfac : ((x : ℤ) - 1) * (((y : ℤ) - 1) * ((x : ℤ) ^ 2 + (x : ℤ) + 1)) =
              ((x : ℤ) - 1) * ((y : ℤ) ^ (2 * m + 1) - 1) := by
            linear_combination hmul_int
          exact mul_left_cancel₀ (by have := h.2.1; omega : (x : ℤ) - 1 ≠ 0) hfac
        have h4 : ((y : ℤ) - 1) * (2 * (x : ℤ) + 1) ^ 2 + (3 * (y : ℤ) + 1) =
            4 * (y : ℤ) ^ (2 * m + 1) := by
          linear_combination 4 * h_sum_int
        have hX_odd : Odd (2 * (x : ℤ) + 1) := ⟨(x : ℤ), by ring⟩
        obtain ⟨X', -, hX'_odd, hX'_eq, hdvd⟩ :=
          exists_sign_two_mul_pow_dvd_sub hy3' hm3' hX_odd h4
        have hU_eq := lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three
          (by omega : 2 ≤ y) hX'_odd hX'_eq hdvd
        exact lehmerSeqInt_goormaghtigh_natAbs_ne_one hy3' hm2' hU_eq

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
