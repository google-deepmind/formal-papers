module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs

import PaperLib.NumberTheory.Diophantine.ConsecutiveCubicThue
import PaperLib.NumberTheory.Diophantine.DyadicPowerObstructions
import PaperLib.NumberTheory.Diophantine.LebesguePowers
import PaperLib.NumberTheory.Diophantine.LjunggrenQuartic
import PaperLib.NumberTheory.Diophantine.PureCubicUnit
import PaperLib.NumberTheory.Diophantine.TzanakisCubic
import PaperLib.NumberTheory.ExponentialEquation.NagellLjunggren
import PaperLib.NumberTheory.ExponentialEquation.RepunitDivisibility
import Mathlib.Algebra.Ring.GeomSum

/-!
# Nagell--Ljunggren Equation and Classified Diophantine Solutions

This module provides the canonical `PaperLib` interface and unconditional proof (under standard
Lean axioms `propext`, `Classical.choice`, `Quot.sound`) for the settled regimes of the
**Nagell--Ljunggren equation**
\[
  \frac{x^n - 1}{x - 1} = y^q \qquad (x \ge 2,\; y \ge 2,\; n \ge 3,\; q \ge 2),
\]
encoded cleanly on natural numbers via `(x - 1) * y ^ q + 1 = x ^ n`, together with:

1. **Canonical definitions and algebraic/digit equivalences**:
   `PaperLib.Nat.IsNagellLjunggrenSolution`, `PaperLib.Nat.IsSporadicNagellLjunggrenSolution`,
   `PaperLib.Nat.pow_sub_one_div_sub_one_eq_sum`, `PaperLib.Nat.isNagellLjunggrenSolution_iff_sum`,
   `PaperLib.Nat.isNagellLjunggrenSolution_iff_div`, and
   `PaperLib.Nat.isNagellLjunggrenSolution_iff_digits` identifying solutions with base-`x`
   repunits `Nat.digits x (y ^ q) = List.replicate n 1`.
2. **Base-case solutions and hypothesis-sharpness witnesses**: verification of the three sporadic
   solutions `(3, 11, 5, 2)`, `(7, 20, 4, 2)`, and `(18, 7, 3, 3)`; impossibility of `(x, y, 3, 2)`
   and `(2, 2, n, q)`; and counterexamples showing necessity of `3 ≤ n`
   (`x = 3, y = 2, n = 2, q = 2` and `x = 7, y = 2, n = 2, q = 3`) and `2 ≤ q`
   (`x = 2, y = 7, n = 3, q = 1`).
3. **Unconditional classification theorem**: `PaperLib.Nat.bugeaudMihailescu_nagellLjunggren`,
   proving all four classical regimes `q = 2`, `3 ∣ n`, `4 ∣ n`, and `q = 3 ∧ n % 6 ≠ 5`
   (Nagell 1920, 1921; Ljunggren 1943; cited in Bugeaud--Mihăilescu 2007) directly from
   `PaperLib`'s Lehmer/Pell square classification, Padé-based Ljunggren quartic classification,
   2-adic/Eisenstein power obstructions, cyclic and pure cubic Thue equations, and consecutive
   cubic Thue descent.
4. **Standard corollaries**: `PaperLib.Nat.nagellLjunggren_sq`,
   `PaperLib.Nat.nagellLjunggren_three_dvd`, `PaperLib.Nat.nagellLjunggren_four_dvd`,
   `PaperLib.Nat.nagellLjunggren_cube`, and
   `PaperLib.Nat.nagellLjunggren_of_digits_eq_replicate_one`.

## Main declarations

- `PaperLib.Nat.IsNagellLjunggrenSolution`, `PaperLib.Nat.isNagellLjunggrenSolution_def`,
  `PaperLib.Nat.isNagellLjunggrenSolution_iff`, `PaperLib.Nat.pow_sub_one_div_sub_one_eq_sum`,
  `PaperLib.Nat.isNagellLjunggrenSolution_iff_sum`,
  `PaperLib.Nat.isNagellLjunggrenSolution_iff_div`,
  `PaperLib.Nat.isNagellLjunggrenSolution_iff_digits`,
  `PaperLib.Nat.IsNagellLjunggrenSolution.div_eq`,
  `PaperLib.Nat.IsNagellLjunggrenSolution.digits_eq`
- `PaperLib.Nat.IsSporadicNagellLjunggrenSolution`,
  `PaperLib.Nat.isSporadicNagellLjunggrenSolution_def`,
  `PaperLib.Nat.isSporadicNagellLjunggrenSolution_iff`,
  `PaperLib.Nat.IsSporadicNagellLjunggrenSolution.isNagellLjunggrenSolution`
- `PaperLib.Nat.isNagellLjunggrenSolution_three_eleven_five_two`,
  `PaperLib.Nat.isNagellLjunggrenSolution_seven_twenty_four_two`,
  `PaperLib.Nat.isNagellLjunggrenSolution_eighteen_seven_three_three`,
  `PaperLib.Nat.not_isNagellLjunggrenSolution_three_two`,
  `PaperLib.Nat.not_isNagellLjunggrenSolution_two_two`,
  `PaperLib.Nat.exists_repunit_pow_two_digits_two`,
  `PaperLib.Nat.exists_repunit_pow_three_digits_two`,
  `PaperLib.Nat.exists_repunit_pow_one_digits_three`
- `PaperLib.Nat.bugeaudMihailescu_nagellLjunggren`
- `PaperLib.Nat.nagellLjunggren_sq`, `PaperLib.Nat.nagellLjunggren_three_dvd`,
  `PaperLib.Nat.nagellLjunggren_four_dvd`, `PaperLib.Nat.nagellLjunggren_cube`,
  `PaperLib.Nat.nagellLjunggren_of_digits_eq_replicate_one`

## References

* Donald L. Kreher, Douglas R. Stinson, *On min-base palindromic representations of powers of
  2*, arXiv:2401.07351 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Canonical Definitions and Basic Equivalences -/

/-- A quadruple `(x, y, n, q)` of natural numbers is a **Nagell--Ljunggren solution** if
`2 ≤ x`, `2 ≤ y`, `3 ≤ n`, `2 ≤ q`, and `(x - 1) * y ^ q + 1 = x ^ n` (equivalently,
`(x ^ n - 1) / (x - 1) = y ^ q`). -/
@[expose]
def IsNagellLjunggrenSolution (x y n q : ℕ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ 3 ≤ n ∧ 2 ≤ q ∧ (x - 1) * y ^ q + 1 = x ^ n

/-- Definitional equality for `PaperLib.Nat.IsNagellLjunggrenSolution`. -/
theorem isNagellLjunggrenSolution_def (x y n q : ℕ) :
    IsNagellLjunggrenSolution x y n q =
      (2 ≤ x ∧ 2 ≤ y ∧ 3 ≤ n ∧ 2 ≤ q ∧ (x - 1) * y ^ q + 1 = x ^ n) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsNagellLjunggrenSolution`. -/
@[grind =]
theorem isNagellLjunggrenSolution_iff (x y n q : ℕ) :
    IsNagellLjunggrenSolution x y n q ↔
      2 ≤ x ∧ 2 ≤ y ∧ 3 ≤ n ∧ 2 ≤ q ∧ (x - 1) * y ^ q + 1 = x ^ n :=
  Iff.rfl

/-- For any base `x ≥ 2` and exponent `n`, the integer quotient `(x ^ n - 1) / (x - 1)` equals the
geometric sum `∑ i ∈ Finset.range n, x ^ i`. -/
theorem pow_sub_one_div_sub_one_eq_sum {x : ℕ} (hx : 2 ≤ x) (n : ℕ) :
    (x ^ n - 1) / (x - 1) = ∑ i ∈ Finset.range n, x ^ i :=
  (Nat.geomSum_eq hx n).symm

/-- Geometric-sum characterization of `PaperLib.Nat.IsNagellLjunggrenSolution`: under `2 ≤ x`,
`2 ≤ y`, `3 ≤ n`, and `2 ≤ q`, `IsNagellLjunggrenSolution x y n q` holds if and only if
`∑ i ∈ Finset.range n, x ^ i = y ^ q`. -/
theorem isNagellLjunggrenSolution_iff_sum {x y n q : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    IsNagellLjunggrenSolution x y n q ↔ ∑ i ∈ Finset.range n, x ^ i = y ^ q := by
  have hx1 : 1 ≤ x := by omega
  have hgeom : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
    rw [mul_comm]
    exact geom_sum_mul_of_one_le hx1 n
  have hpow1 : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
  have hgeom_add : (x - 1) * (∑ i ∈ Finset.range n, x ^ i) + 1 = x ^ n := by
    rw [hgeom, Nat.sub_add_cancel hpow1]
  refine ⟨fun ⟨_, _, _, _, heq⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hmul : (x - 1) * y ^ q = (x - 1) * ∑ i ∈ Finset.range n, x ^ i := by omega
    exact (Nat.mul_left_cancel (by omega : 0 < x - 1) hmul).symm
  · refine ⟨hx, hy, hn, hq, ?_⟩
    rw [← hsum]
    exact hgeom_add

/-- Repunit division characterization of `PaperLib.Nat.IsNagellLjunggrenSolution`: under `2 ≤ x`,
`2 ≤ y`, `3 ≤ n`, and `2 ≤ q`, `IsNagellLjunggrenSolution x y n q` holds if and only if
`(x ^ n - 1) / (x - 1) = y ^ q`. -/
theorem isNagellLjunggrenSolution_iff_div {x y n q : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    IsNagellLjunggrenSolution x y n q ↔ (x ^ n - 1) / (x - 1) = y ^ q := by
  rw [isNagellLjunggrenSolution_iff_sum hx hy hn hq, pow_sub_one_div_sub_one_eq_sum hx n]

private lemma ofDigits_replicate_one (x n : ℕ) :
    Nat.ofDigits x (List.replicate n 1) = ∑ i ∈ Finset.range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, geom_sum_succ]
    omega

/-- Base-`x` repunit digit characterization: for `2 ≤ x`, `3 ≤ n`, and `2 ≤ q`,
`PaperLib.Nat.IsNagellLjunggrenSolution x y n q` holds if and only if the base-`x` digits of
`y ^ q` consist of `n` ones. -/
theorem isNagellLjunggrenSolution_iff_digits {x y n q : ℕ}
    (hx : 2 ≤ x) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    IsNagellLjunggrenSolution x y n q ↔ Nat.digits x (y ^ q) = List.replicate n 1 := by
  have hdigits_rep : Nat.digits x (∑ i ∈ Finset.range n, x ^ i) = List.replicate n 1 := by
    rw [← ofDigits_replicate_one x n]
    refine Nat.digits_ofDigits x (by omega) (List.replicate n 1) ?_ ?_
    · intro l hl
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hl
      omega
    · intro hne
      have hmem : (List.replicate n 1).getLast hne ∈ List.replicate n 1 := List.getLast_mem hne
      obtain ⟨-, hget⟩ := List.mem_replicate.mp hmem
      omega
  refine ⟨fun hsol ↦ ?_, fun hdig ↦ ?_⟩
  · have hsum := (isNagellLjunggrenSolution_iff_sum hx hsol.2.1 hn hq).mp hsol
    rw [← hsum]
    exact hdigits_rep
  · have hof : y ^ q = ∑ i ∈ Finset.range n, x ^ i := by
      have h := congrArg (Nat.ofDigits x) hdig
      simpa [Nat.ofDigits_digits, ofDigits_replicate_one] using h
    have hy2 : 2 ≤ y := by
      by_contra! hy1
      have hpow_ge : x ^ 3 ≤ x ^ n := Nat.pow_le_pow_right (by omega) hn
      have h8_le : 8 ≤ x ^ n := by
        have h8 : 2 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
        omega
      have hgeom : (x - 1) * y ^ q + 1 = x ^ n := by
        have hmul : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
          rw [mul_comm]
          exact geom_sum_mul_of_one_le (by omega) n
        rw [hof, hmul, Nat.sub_add_cancel (Nat.one_le_pow n x (by omega))]
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
      · have hq0 : q ≠ 0 := by omega
        rw [zero_pow hq0, mul_zero, zero_add] at hgeom
        omega
      · rw [one_pow, mul_one] at hgeom
        have hlt_x3 : x < x ^ 3 := by
          have hx_sq : x < x * x := lt_mul_of_one_lt_right (by omega) (by omega)
          have hx_cube : x * x < x * x * x :=
            lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (by omega)) (by omega)
          have hpow3 : x ^ 3 = x * x * x := by ring
          omega
        omega
    exact (isNagellLjunggrenSolution_iff_sum hx hy2 hn hq).mpr hof.symm

/-- Repunit division equality for a `PaperLib.Nat.IsNagellLjunggrenSolution`. -/
theorem IsNagellLjunggrenSolution.div_eq {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) :
    (x ^ n - 1) / (x - 1) = y ^ q :=
  (isNagellLjunggrenSolution_iff_div h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h

/-- Base-`x` digit list equality for a `PaperLib.Nat.IsNagellLjunggrenSolution`. -/
theorem IsNagellLjunggrenSolution.digits_eq {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) :
    Nat.digits x (y ^ q) = List.replicate n 1 :=
  (isNagellLjunggrenSolution_iff_digits h.1 h.2.2.1 h.2.2.2.1).mp h

/-- The three known sporadic solutions `(3, 11, 5, 2)`, `(7, 20, 4, 2)`, and `(18, 7, 3, 3)` to
the Nagell--Ljunggren equation. -/
@[expose]
def IsSporadicNagellLjunggrenSolution (x y n q : ℕ) : Prop :=
  (x = 3 ∧ y = 11 ∧ n = 5 ∧ q = 2) ∨
    (x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2) ∨
    (x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3)

/-- Definitional equality for `PaperLib.Nat.IsSporadicNagellLjunggrenSolution`. -/
theorem isSporadicNagellLjunggrenSolution_def (x y n q : ℕ) :
    IsSporadicNagellLjunggrenSolution x y n q =
      ((x = 3 ∧ y = 11 ∧ n = 5 ∧ q = 2) ∨
        (x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2) ∨
        (x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsSporadicNagellLjunggrenSolution`. -/
@[simp, grind =]
theorem isSporadicNagellLjunggrenSolution_iff (x y n q : ℕ) :
    IsSporadicNagellLjunggrenSolution x y n q ↔
      (x = 3 ∧ y = 11 ∧ n = 5 ∧ q = 2) ∨
        (x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2) ∨
        (x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3) :=
  Iff.rfl

/-! ### 2. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

/-- Base-case witness: `(3, 11, 5, 2)` is a Nagell--Ljunggren solution
(`(3^5 - 1) / 2 = 121 = 11^2`). -/
theorem isNagellLjunggrenSolution_three_eleven_five_two :
    IsNagellLjunggrenSolution 3 11 5 2 := by
  simp only [isNagellLjunggrenSolution_iff]
  decide

/-- Base-case witness: `(7, 20, 4, 2)` is a Nagell--Ljunggren solution
(`(7^4 - 1) / 6 = 400 = 20^2`). -/
theorem isNagellLjunggrenSolution_seven_twenty_four_two :
    IsNagellLjunggrenSolution 7 20 4 2 := by
  simp only [isNagellLjunggrenSolution_iff]
  decide

/-- Base-case witness: `(18, 7, 3, 3)` is a Nagell--Ljunggren solution
(`(18^3 - 1) / 17 = 343 = 7^3`). -/
theorem isNagellLjunggrenSolution_eighteen_seven_three_three :
    IsNagellLjunggrenSolution 18 7 3 3 := by
  simp only [isNagellLjunggrenSolution_iff]
  decide

/-- Every sporadic solution `(x, y, n, q)` satisfies
`PaperLib.Nat.IsNagellLjunggrenSolution x y n q`. -/
theorem IsSporadicNagellLjunggrenSolution.isNagellLjunggrenSolution {x y n q : ℕ}
    (h : IsSporadicNagellLjunggrenSolution x y n q) : IsNagellLjunggrenSolution x y n q := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact isNagellLjunggrenSolution_three_eleven_five_two
  · exact isNagellLjunggrenSolution_seven_twenty_four_two
  · exact isNagellLjunggrenSolution_eighteen_seven_three_three

/-- Unconditional impossibility for `(n, q) = (3, 2)`: `1 + x + x ^ 2` lies strictly between
`x ^ 2` and `(x + 1) ^ 2` for every `x ≥ 2`, so it can never be a square. -/
theorem not_isNagellLjunggrenSolution_three_two (x y : ℕ) :
    ¬ IsNagellLjunggrenSolution x y 3 2 := by
  rintro ⟨hx, -, -, -, heq⟩
  rcases x with _ | k
  · omega
  · have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub] at heq
    have hcube : k * ((k + 1) ^ 2 + (k + 1) + 1) + 1 = (k + 1) ^ 3 := by ring
    have hmul : k * y ^ 2 = k * ((k + 1) ^ 2 + (k + 1) + 1) := by omega
    have hy_sq : y ^ 2 = (k + 1) ^ 2 + (k + 1) + 1 :=
      Nat.mul_left_cancel (by omega : 0 < k) hmul
    have hsq2 : (k + 2) ^ 2 = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
    rcases le_or_gt y (k + 1) with hy_le | hk_lt
    · have hpow_le : y ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left hy_le 2
      omega
    · have hpow_le : (k + 2) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hk_lt 2
      omega

/-- Unconditional impossibility for `(x, y) = (2, 2)`: `2 ^ q + 1` is odd for `q ≥ 2`, whereas
`2 ^ n` is even for `n ≥ 3`. -/
theorem not_isNagellLjunggrenSolution_two_two (n q : ℕ) :
    ¬ IsNagellLjunggrenSolution 2 2 n q := by
  rintro ⟨-, -, hn, hq, heq⟩
  have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ q)).symm
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
  rw [hq1, hn1, pow_succ, pow_succ, show 2 - 1 = 1 by decide, one_mul] at heq
  omega

/-- Hypothesis-sharpness counterexample for `3 ≤ n` at `q = 2`: `x = 3, y = 2` satisfies
`(3 - 1) * 2 ^ 2 + 1 = 3 ^ 2` (`11_3 = 4 = 2^2`), which is not a sporadic solution. -/
theorem exists_repunit_pow_two_digits_two :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ (x - 1) * y ^ 2 + 1 = x ^ 2 ∧
      ¬ IsSporadicNagellLjunggrenSolution x y 2 2 :=
  ⟨3, 2, by decide, by decide, by decide, by simp⟩

/-- Hypothesis-sharpness counterexample for `3 ≤ n` at `q = 3`: `x = 7, y = 2` satisfies
`(7 - 1) * 2 ^ 3 + 1 = 7 ^ 2` (`11_7 = 8 = 2^3`), which is not a sporadic solution. -/
theorem exists_repunit_pow_three_digits_two :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ (x - 1) * y ^ 3 + 1 = x ^ 2 ∧
      ¬ IsSporadicNagellLjunggrenSolution x y 2 3 :=
  ⟨7, 2, by decide, by decide, by decide, by simp⟩

/-- Hypothesis-sharpness counterexample for `2 ≤ q`: `x = 2, y = 7` satisfies
`(2 - 1) * 7 ^ 1 + 1 = 2 ^ 3` (`111_2 = 7^1`), which is not a sporadic solution. -/
theorem exists_repunit_pow_one_digits_three :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ (x - 1) * y ^ 1 + 1 = x ^ 3 ∧
      ¬ IsSporadicNagellLjunggrenSolution x y 3 1 :=
  ⟨2, 7, by decide, by decide, by decide, by simp⟩

/-! ### 3. Unconditional Classification Theorem -/

private lemma exists_pow_of_mul_eq_pow_of_gcd_dvd_prime
    {a b c p r : ℕ} (hr : r.Prime) (hgb : Nat.gcd a b ∣ r)
    (hr1 : r ∣ b) (hr2 : ¬ r ^ 2 ∣ b) (heq : a * b = c ^ p) :
    ∃ u : ℕ, b = r * u ^ p := by
  obtain ⟨b', rfl⟩ := hr1
  have hrb' : ¬ r ∣ b' := fun h ↦ hr2 (by rwa [sq, mul_dvd_mul_iff_left hr.ne_zero])
  have hcop : b'.Coprime (a * r) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqb' : q ∣ b' := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqar : q ∣ a * r := hqd.trans (Nat.gcd_dvd_right _ _)
    rcases hq.dvd_mul.mp hqar with hqa | hqr
    · have hqg : q ∣ Nat.gcd a (r * b') := Nat.dvd_gcd hqa (dvd_mul_of_dvd_right hqb' r)
      have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hqg.trans hgb)
      exact hrb' (hqr' ▸ hqb')
    · have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      exact hrb' (hqr' ▸ hqb')
  have hmul : b' * (a * r) = c ^ p := by
    calc b' * (a * r) = a * (r * b') := by ring
      _ = c ^ p := heq
  obtain ⟨u, hu⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop hmul
  exact ⟨u, by rw [hu]⟩

private lemma exists_pow_or_mul_pow_of_gcd_dvd_prime
    {a b c p r : ℕ} (hr : r.Prime) (hgb : Nat.gcd a b ∣ r)
    (hr2 : ¬ r ^ 2 ∣ b) (heq : a * b = c ^ p) :
    (∃ u : ℕ, b = u ^ p) ∨ (∃ u : ℕ, b = r * u ^ p) := by
  by_cases hr1 : r ∣ b
  · exact Or.inr (exists_pow_of_mul_eq_pow_of_gcd_dvd_prime hr hgb hr1 hr2 heq)
  · left
    have hcop : b.Coprime a := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      rcases hr.eq_one_or_self_of_dvd _ hgb with h1 | h2
      · exact h1
      · exfalso
        exact hr1 (h2 ▸ Nat.gcd_dvd_right a b)
    exact Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop (by rwa [mul_comm])

private lemma repunit_two_mul_eq {x m : ℕ} (hx : 2 ≤ x) (hm : 1 ≤ m) :
    (x ^ (2 * m) - 1) / (x - 1) = ((x ^ m - 1) / (x - 1)) * (x ^ m + 1) := by
  have h1 : (x ^ (m * 2) - 1) / (x - 1) =
      ((x ^ m - 1) / (x - 1)) * (((x ^ m) ^ 2 - 1) / (x ^ m - 1)) :=
    Nat.pow_sub_one_div_mul_eq (by omega) (by omega) 2
  rw [mul_comm 2 m, h1]
  congr 1
  have hxm : 2 ≤ x ^ m := le_trans hx (Nat.le_self_pow (by omega) x)
  rw [pow_sub_one_div_sub_one_eq_sum hxm 2]
  simp [Finset.sum_range_succ]
  omega

private lemma gcd_repunit_add_one_dvd_two {x m : ℕ} (hx : 2 ≤ x) :
    Nat.gcd ((x ^ m - 1) / (x - 1)) (x ^ m + 1) ∣ 2 := by
  set a := (x ^ m - 1) / (x - 1)
  have hxm : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
  have hmul : (x - 1) * a = x ^ m - 1 := Nat.mul_pow_sub_one_div (by omega) m
  have hrel : (x - 1) * a + 2 = x ^ m + 1 := by omega
  have hd1 : Nat.gcd a (x ^ m + 1) ∣ (x - 1) * a :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hd2 : Nat.gcd a (x ^ m + 1) ∣ (x - 1) * a + 2 := by
    rw [hrel]
    exact Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right hd1).mp hd2

private lemma repunit_three_mul_eq {x k : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) :
    (x ^ (3 * k) - 1) / (x - 1) =
      ((x ^ k - 1) / (x - 1)) * ((x ^ k) ^ 2 + x ^ k + 1) := by
  have h1 : (x ^ (k * 3) - 1) / (x - 1) =
      ((x ^ k - 1) / (x - 1)) * (((x ^ k) ^ 3 - 1) / (x ^ k - 1)) :=
    Nat.pow_sub_one_div_mul_eq (by omega) (by omega) 3
  rw [mul_comm 3 k, h1]
  congr 1
  have hxk : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
  rw [pow_sub_one_div_sub_one_eq_sum hxk 3]
  simp [Finset.sum_range_succ]
  ring

private lemma gcd_repunit_quad_dvd_three {x k : ℕ} (hx : 2 ≤ x) :
    Nat.gcd ((x ^ k - 1) / (x - 1)) ((x ^ k) ^ 2 + x ^ k + 1) ∣ 3 := by
  set a := (x ^ k - 1) / (x - 1)
  set X := x ^ k
  have hX : 1 ≤ X := Nat.one_le_pow k x (by omega)
  have hmul : (x - 1) * a = X - 1 := Nat.mul_pow_sub_one_div (by omega) k
  have hrel : (x - 1) * (X + 2) * a + 3 = X ^ 2 + X + 1 := by
    have hcalc : (x - 1) * (X + 2) * a = (X - 1) * (X + 2) := by
      calc (x - 1) * (X + 2) * a = (X + 2) * ((x - 1) * a) := by ring
        _ = (X + 2) * (X - 1) := by rw [hmul]
        _ = (X - 1) * (X + 2) := by ring
    rw [hcalc]
    zify [hX]
    ring
  have hd1 : Nat.gcd a (X ^ 2 + X + 1) ∣ (x - 1) * (X + 2) * a :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hd2 : Nat.gcd a (X ^ 2 + X + 1) ∣ (x - 1) * (X + 2) * a + 3 := by
    rw [hrel]
    exact Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right hd1).mp hd2

private lemma not_four_dvd_sq_add_one (X : ℕ) : ¬ 2 ^ 2 ∣ X ^ 2 + 1 := by
  intro ⟨k, hk⟩
  have hmod : (X ^ 2 + 1) % 4 = 0 := by omega
  have hsq : X ^ 2 % 4 = (X % 4) ^ 2 % 4 := by
    rw [Nat.pow_mod]
  have hlt : X % 4 < 4 := Nat.mod_lt X (by omega)
  have h0123 : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
  rcases h0123 with h | h | h | h <;> rw [h] at hsq <;> omega

private lemma not_nine_dvd_sq_add_self_add_one (X : ℕ) : ¬ 3 ^ 2 ∣ X ^ 2 + X + 1 := by
  intro ⟨k, hk⟩
  have hmod : (X ^ 2 + X + 1) % 9 = 0 := by omega
  have hq : X = 9 * (X / 9) + X % 9 := (Nat.div_add_mod X 9).symm
  have hlt : X % 9 < 9 := Nat.mod_lt X (by omega)
  have hmod' : ((X % 9) ^ 2 + X % 9 + 1) % 9 = 0 := by
    have hcalc : X ^ 2 + X + 1 =
        9 * (9 * (X / 9) ^ 2 + 2 * (X / 9) * (X % 9) + X / 9) +
        ((X % 9) ^ 2 + X % 9 + 1) := by
      conv_lhs => rw [hq]
      ring
    omega
  have hcases : X % 9 = 0 ∨ X % 9 = 1 ∨ X % 9 = 2 ∨ X % 9 = 3 ∨ X % 9 = 4 ∨
      X % 9 = 5 ∨ X % 9 = 6 ∨ X % 9 = 7 ∨ X % 9 = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] at hmod' <;> omega

private lemma not_sq_add_one_eq_sq {X u : ℕ} (hX : 1 ≤ X) : X ^ 2 + 1 ≠ u ^ 2 := by
  intro h
  rcases le_or_gt u X with hle | hgt
  · have : u ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (X + 1) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hgt 2
    have : (X + 1) ^ 2 = X ^ 2 + 2 * X + 1 := by ring
    omega

private lemma nagellLjunggren_sq_aux {x y n : ℕ} (h : IsNagellLjunggrenSolution x y n 2) :
    (x = 3 ∧ y = 11 ∧ n = 5) ∨ (x = 7 ∧ y = 20 ∧ n = 4) := by
  have hdiv : (x ^ n - 1) / (x - 1) = y ^ 2 := h.div_eq
  obtain ⟨hx, hy, hn, -, -⟩ := h
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [← two_mul] at hn hdiv
    have hm2 : 2 ≤ m := by omega
    have hfac : ((x ^ m - 1) / (x - 1)) * (x ^ m + 1) = y ^ 2 := by
      rw [← repunit_two_mul_eq hx (by omega : 1 ≤ m), hdiv]
    have hgcd : Nat.gcd ((x ^ m - 1) / (x - 1)) (x ^ m + 1) ∣ 2 :=
      gcd_repunit_add_one_dvd_two hx
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hmodd
    · rw [← two_mul] at hm2 hfac hgcd
      have hk1 : 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · -- n = 4: (x + 1) * (x ^ 2 + 1) = y ^ 2
        have h4 : (x + 1) * (x ^ 2 + 1) = y ^ 2 := by
          have h2 : (x ^ 2 - 1) / (x - 1) = x + 1 := by
            rw [pow_sub_one_div_sub_one_eq_sum hx 2]
            simp [Finset.sum_range_succ]
            omega
          simpa [h2] using hfac
        exact Or.inr ⟨(Nat.add_one_mul_sq_add_one_eq_sq_iff hx).mp h4 |>.1,
          (Nat.add_one_mul_sq_add_one_eq_sq_iff hx).mp h4 |>.2, rfl⟩
      · -- n = 4 * k with k ≥ 2
        set a := (x ^ (2 * k) - 1) / (x - 1)
        set X := x ^ k
        have hX2 : 2 ≤ X := le_trans hx (Nat.le_self_pow (by omega) x)
        have hXsq : x ^ (2 * k) = X ^ 2 := by
          dsimp [X]; rw [mul_comm, pow_mul]
        have hfac' : a * (X ^ 2 + 1) = y ^ 2 := by
          rw [← hXsq]; exact hfac
        have hgcd' : Nat.gcd a (X ^ 2 + 1) ∣ 2 := by
          rw [← hXsq]; exact hgcd
        rcases exists_pow_or_mul_pow_of_gcd_dvd_prime Nat.prime_two hgcd'
            (not_four_dvd_sq_add_one X) hfac' with ⟨u, hu⟩ | ⟨u, hu⟩
        · exfalso
          exact not_sq_add_one_eq_sq (by omega : 1 ≤ X) hu
        · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hkodd
          · exfalso
            rw [← two_mul] at hk2
            have hj1 : 1 ≤ j := by omega
            have hxj : 1 < x ^ j := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) x)
            have hX4 : X ^ 2 = (x ^ j) ^ 4 := by
              dsimp [X]; rw [← pow_mul, ← pow_mul]; ring_nf
            rw [hX4] at hu
            exact Nat.pow_four_add_one_ne_two_mul_sq hxj hu
          · -- k ≥ 3 is odd; deduce (x^(2k) - 1)/(x - 1) = 2 * v^2 and factor at k
            exfalso
            have hk3 : 3 ≤ k := by
              rcases hkodd with ⟨t, ht⟩
              omega
            have hfa : a * (2 * u ^ 2) = y ^ 2 := by
              rw [← hu]; exact hfac'
            have hu_odd : Odd u := by
              by_contra hnu
              rw [Nat.not_odd_iff_even] at hnu
              obtain ⟨u', rfl⟩ := hnu
              apply not_four_dvd_sq_add_one X
              refine ⟨2 * u' ^ 2, ?_⟩
              rw [hu]; ring
            have hcop_au : a.Coprime u := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
              have hqa : q ∣ a := hqd.trans (Nat.gcd_dvd_left _ _)
              have hqu : q ∣ u := hqd.trans (Nat.gcd_dvd_right _ _)
              have hqb : q ∣ X ^ 2 + 1 := by
                rw [hu]
                exact dvd_mul_of_dvd_right (dvd_pow hqu (by omega : 2 ≠ 0)) 2
              have hq2 : q ∣ 2 := (Nat.dvd_gcd hqa hqb).trans hgcd'
              have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
              subst hqeq
              obtain ⟨t, ht⟩ := hu_odd
              obtain ⟨s, hs⟩ := hqu
              omega
            have hcop_2u : (2 : ℕ).Coprime u := by
              obtain ⟨t, ht⟩ := hu_odd
              rw [Nat.coprime_iff_gcd_eq_one]
              have hd : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left _ _
              rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
              · exact h1
              · have h2u : 2 ∣ u := h2 ▸ Nat.gcd_dvd_right _ _
                obtain ⟨s, hs⟩ := h2u
                omega
            have hcop_2a_u2 : (2 * a).Coprime (u ^ 2) := (hcop_2u.mul_left hcop_au).pow_right 2
            have h2a_mul : (2 * a) * u ^ 2 = y ^ 2 := by
              calc (2 * a) * u ^ 2 = a * (2 * u ^ 2) := by ring
                _ = y ^ 2 := hfa
            obtain ⟨w, hw⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop_2a_u2 h2a_mul
            have h2w : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow ⟨a, hw.symm⟩
            obtain ⟨v, rfl⟩ := h2w
            have ha_eq : a = 2 * v ^ 2 := by
              have : 2 * a = 2 * (2 * v ^ 2) := by rw [hw]; ring
              omega
            -- Factor a = ((x^k - 1)/(x - 1)) * (x^k + 1)
            set c := (x ^ k - 1) / (x - 1)
            have hac : c * (x ^ k + 1) = 2 * v ^ 2 := by
              dsimp [c]; rw [← repunit_two_mul_eq hx (by omega : 1 ≤ k)]; exact ha_eq
            have hc_odd : Odd c := Nat.odd_pow_sub_one_div_of_odd (by omega) hkodd
            have hgcd_c : Nat.gcd c (x ^ k + 1) ∣ 2 := gcd_repunit_add_one_dvd_two hx
            have hcop_c : c.Coprime (x ^ k + 1) := by
              rw [Nat.coprime_iff_gcd_eq_one]
              rcases Nat.prime_two.eq_one_or_self_of_dvd _ hgcd_c with h1 | h2
              · exact h1
              · exfalso
                have h2c : 2 ∣ c := h2 ▸ Nat.gcd_dvd_left _ _
                obtain ⟨t, ht⟩ := hc_odd
                obtain ⟨s, hs⟩ := h2c
                omega
            have h2_dvd : 2 ∣ x ^ k + 1 := by
              have h2prod : 2 ∣ c * (x ^ k + 1) := ⟨v ^ 2, hac⟩
              rcases Nat.prime_two.dvd_mul.mp h2prod with h2c | h2x
              · exfalso
                obtain ⟨t, ht⟩ := hc_odd
                obtain ⟨s, hs⟩ := h2c
                omega
              · exact h2x
            obtain ⟨d, hd⟩ := h2_dvd
            have hcd : c * d = v ^ 2 := by
              have : 2 * (c * d) = 2 * v ^ 2 := by
                calc 2 * (c * d) = c * (2 * d) := by ring
                  _ = c * (x ^ k + 1) := by rw [← hd]
                  _ = 2 * v ^ 2 := hac
              omega
            have hcop_cd : c.Coprime d := hcop_c.coprime_dvd_right ⟨2, by rw [hd]; ring⟩
            obtain ⟨w₁, hw₁⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop_cd hcd
            obtain ⟨z₁, hz₁⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop_cd.symm
              (by rwa [mul_comm])
            have hw₁_gt : 1 < w₁ := by
              have hc1 : 1 < c := Nat.one_lt_pow_sub_one_div (by omega) (by omega)
              rcases le_or_gt w₁ 1 with hle | hgt
              · have : w₁ ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle 2
                omega
              · exact hgt
            have hnl := (Nat.nagellLjunggren_sq_of_odd (by omega) hw₁_gt (by omega) hkodd).mp hw₁
            rcases hnl with ⟨rfl, -, rfl⟩
            have hz122 : z₁ ^ 2 = 122 := by
              have : 2 * z₁ ^ 2 = 3 ^ 5 + 1 := by rw [← hz₁, ← hd]
              omega
            rcases le_or_gt z₁ 11 with hle | hgt
            · have : z₁ ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left hle 2
              omega
            · have : 12 ^ 2 ≤ z₁ ^ 2 := Nat.pow_le_pow_left hgt 2
              omega
    · -- m ≥ 3 is odd
      exfalso
      have hm3 : 3 ≤ m := by
        rcases hmodd with ⟨t, ht⟩
        omega
      set c := (x ^ m - 1) / (x - 1)
      have hc_odd : Odd c := Nat.odd_pow_sub_one_div_of_odd (by omega) hmodd
      have hcop : c.Coprime (x ^ m + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hgcd with h1 | h2
        · exact h1
        · exfalso
          have h2c : 2 ∣ c := h2 ▸ Nat.gcd_dvd_left _ _
          obtain ⟨t, ht⟩ := hc_odd
          obtain ⟨s, hs⟩ := h2c
          omega
      obtain ⟨w, hw⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop hfac
      obtain ⟨u, hu⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop.symm (by rwa [mul_comm])
      have hw_gt : 1 < w := by
        have hc1 : 1 < c := Nat.one_lt_pow_sub_one_div (by omega) (by omega)
        rcases le_or_gt w 1 with hle | hgt
        · have : w ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle 2
          omega
        · exact hgt
      have hnl := (Nat.nagellLjunggren_sq_of_odd (by omega) hw_gt (by omega) hmodd).mp hw
      rcases hnl with ⟨rfl, -, rfl⟩
      have hu244 : u ^ 2 = 244 := by rw [← hu]; decide
      rcases le_or_gt u 15 with hle | hgt
      · have : u ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left hle 2
        omega
      · have : 16 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hgt 2
        omega
  · exact Or.inl ((Nat.nagellLjunggren_sq_of_odd (by omega) (by omega) (by omega) hodd).mp hdiv)

private lemma nagellLjunggren_four_dvd_aux {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) (h4 : 4 ∣ n) :
    x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2 := by
  have hdiv0 : (x ^ n - 1) / (x - 1) = y ^ q := h.div_eq
  obtain ⟨hx, hy, hn, hq, -⟩ := h
  obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | hne
    · omega
    · omega
  set Y := y ^ r
  have hY2 : 2 ≤ Y := le_trans hy (Nat.le_self_pow (by omega) y)
  have hdiv : (x ^ n - 1) / (x - 1) = Y ^ p := by
    rwa [mul_comm p r, pow_mul] at hdiv0
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · have hsol2 : IsNagellLjunggrenSolution x Y n 2 :=
      (isNagellLjunggrenSolution_iff_div hx hY2 hn (by omega)).mpr hdiv
    rcases nagellLjunggren_sq_aux hsol2 with ⟨rfl, -, rfl⟩ | ⟨rfl, hY20, rfl⟩
    · exfalso; omega
    · have hr_eq : r = 1 := by
        by_contra hrne
        have hr2 : 2 ≤ r := by omega
        have hy20 : y ^ r = 20 := hY20
        have hy_le : y ≤ 4 := by
          by_contra hgt
          have h5 : 5 ≤ y := by omega
          have : 5 ^ 2 ≤ y ^ r :=
            le_trans (Nat.pow_le_pow_right (by omega) hr2) (Nat.pow_le_pow_left h5 r)
          omega
        have hy_cases : y = 2 ∨ y = 3 ∨ y = 4 := by omega
        rcases hy_cases with rfl | rfl | rfl
        · have hr_le : r ≤ 4 := by
            by_contra hgt
            have : 2 ^ 5 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with rfl | rfl | rfl <;> omega
        · have hr_le : r ≤ 2 := by
            by_contra hgt
            have : 3 ^ 3 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : r = 2 := by omega
          subst this; omega
        · have hr_le : r ≤ 2 := by
            by_contra hgt
            have : 4 ^ 3 ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : r = 2 := by omega
          subst this; omega
      subst hr_eq
      exact ⟨rfl, by simpa [Y] using hY20, rfl, rfl⟩
  · exfalso
    obtain ⟨k, rfl⟩ := h4
    have hk1 : 1 ≤ k := by omega
    set a := (x ^ (2 * k) - 1) / (x - 1)
    set X := x ^ k
    have hX2 : 2 ≤ X := le_trans hx (Nat.le_self_pow (by omega) x)
    have hXsq : x ^ (2 * k) = X ^ 2 := by
      dsimp [X]; rw [mul_comm, pow_mul]
    have hfac : a * (X ^ 2 + 1) = Y ^ p := by
      have h4k : 4 * k = 2 * (2 * k) := by ring
      rw [h4k, repunit_two_mul_eq hx (by omega : 1 ≤ 2 * k)] at hdiv
      rw [← hXsq]
      exact hdiv
    have hgcd : Nat.gcd a (X ^ 2 + 1) ∣ 2 := by
      rw [← hXsq]
      exact gcd_repunit_add_one_dvd_two hx
    rcases exists_pow_or_mul_pow_of_gcd_dvd_prime Nat.prime_two hgcd
        (not_four_dvd_sq_add_one X) hfac with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Nat.sq_add_one_ne_pow_odd_prime hp hp3 (by omega) hu
    · have h1 := Nat.sq_add_one_eq_two_mul_pow_prime_of_three_le hp hp3 hu
      omega

private lemma nagellLjunggren_three_dvd_aux {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) (h3 : 3 ∣ n) :
    x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3 := by
  have hdiv0 : (x ^ n - 1) / (x - 1) = y ^ q := h.div_eq
  obtain ⟨hx, hy, hn, hq, -⟩ := h
  obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | hne
    · omega
    · omega
  set Y := y ^ r
  have hY2 : 2 ≤ Y := le_trans hy (Nat.le_self_pow (by omega) y)
  have hdiv : (x ^ n - 1) / (x - 1) = Y ^ p := by
    rwa [mul_comm p r, pow_mul] at hdiv0
  obtain ⟨k, rfl⟩ := h3
  have hk1 : 1 ≤ k := by omega
  set X := x ^ k
  have hX2 : 2 ≤ X := le_trans hx (Nat.le_self_pow (by omega) x)
  have hfac : ((x ^ k - 1) / (x - 1)) * (X ^ 2 + X + 1) = Y ^ p := by
    rw [repunit_three_mul_eq hx hk1] at hdiv
    exact hdiv
  have hgcd : Nat.gcd ((x ^ k - 1) / (x - 1)) (X ^ 2 + X + 1) ∣ 3 :=
    gcd_repunit_quad_dvd_three hx
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · exfalso
    have hsol2 : IsNagellLjunggrenSolution x Y (3 * k) 2 :=
      (isNagellLjunggrenSolution_iff_div hx hY2 hn (by omega)).mpr hdiv
    rcases nagellLjunggren_sq_aux hsol2 with ⟨-, -, hk5⟩ | ⟨-, -, hk4⟩ <;> omega
  · have hp3' : 3 ≤ p := by omega
    rcases eq_or_lt_of_le hp3' with rfl | hp4
    · rcases exists_pow_or_mul_pow_of_gcd_dvd_prime Nat.prime_three hgcd
          (not_nine_dvd_sq_add_self_add_one X) hfac with ⟨u, hu⟩ | ⟨u, hu⟩
      · have huz : (X : ℤ) ^ 2 + (X : ℤ) + 1 = (u : ℤ) ^ 3 := by exact_mod_cast hu
        have hsolz := Int.sq_add_self_add_one_eq_cube_iff.mp huz
        have hX18 : X = 18 := by omega
        have hk_eq : k = 1 := by
          by_contra hkne
          have hk2 : 2 ≤ k := by omega
          have hx18 : x ^ k = 18 := hX18
          have hx_le : x ≤ 4 := by
            by_contra hgt
            have h5 : 5 ≤ x := by omega
            have : 5 ^ 2 ≤ x ^ k :=
              le_trans (Nat.pow_le_pow_right (by omega) hk2) (Nat.pow_le_pow_left h5 k)
            omega
          have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 := by omega
          rcases hx_cases with rfl | rfl | rfl
          · have hk_le : k ≤ 4 := by
              by_contra hgt
              have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
            rcases this with rfl | rfl | rfl <;> omega
          · have hk_le : k ≤ 2 := by
              by_contra hgt
              have : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have : k = 2 := by omega
            subst this; omega
          · have hk_le : k ≤ 2 := by
              by_contra hgt
              have : 4 ^ 3 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have : k = 2 := by omega
            subst this; omega
        subst hk_eq
        have hx18 : x = 18 := by simpa [X] using hX18
        subst hx18
        have hY7 : Y = 7 := by
          have hY3 : Y ^ 3 = 343 := by
            have : (18 ^ (3 * 1) - 1) / (18 - 1) = 343 := by decide
            omega
          rcases lt_trichotomy Y 7 with hlt | heq7 | hgt
          · have : Y ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            omega
          · exact heq7
          · have : 8 ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hgt 3
            omega
        have hr_eq : r = 1 := by
          by_contra hrne
          have hr2 : 2 ≤ r := by omega
          have hy7 : y ^ r = 7 := hY7
          have hy_le : y ≤ 2 := by
            by_contra hgt
            have h3y : 3 ≤ y := by omega
            have : 3 ^ 2 ≤ y ^ r :=
              le_trans (Nat.pow_le_pow_right (by omega) hr2) (Nat.pow_le_pow_left h3y r)
            omega
          have hy_eq : y = 2 := by omega
          subst hy_eq
          have hr_le : r ≤ 2 := by
            by_contra hgt
            have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : r = 2 := by omega
          subst this; omega
        subst hr_eq
        exact ⟨rfl, by simpa [Y] using hY7, rfl, rfl⟩
      · exfalso
        have huz : (X : ℤ) ^ 2 + (X : ℤ) + 1 = 3 * (u : ℤ) ^ 3 := by exact_mod_cast hu
        have hsolz := Int.sq_add_self_add_one_eq_three_mul_cube_iff.mp huz
        omega
    · exfalso
      have hp4' : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by omega
      rcases exists_pow_or_mul_pow_of_gcd_dvd_prime Nat.prime_three hgcd
          (not_nine_dvd_sq_add_self_add_one X) hfac with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Nat.sq_add_self_add_one_ne_pow_prime_of_five_le hp hp5 (by omega) hu
      · exact Nat.sq_add_self_add_one_ne_three_mul_pow_prime_of_five_le hp hp5 hX2 hu

private lemma nagellLjunggren_cube_aux {x y n : ℕ}
    (h : IsNagellLjunggrenSolution x y n 3) (hn6 : n % 6 ≠ 5) :
    x = 18 ∧ y = 7 ∧ n = 3 := by
  have hx : 2 ≤ x := h.1
  have hy : 2 ≤ y := h.2.1
  have hn : 3 ≤ n := h.2.2.1
  have heq : (x - 1) * y ^ 3 + 1 = x ^ n := h.2.2.2.2
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod3 with h0 | h1 | h2
  · have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨rfl, rfl, rfl, -⟩ := nagellLjunggren_three_dvd_aux h h3
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have hnm : n = 3 * (n / 3) + 1 := by omega
    have hcube : x * (x ^ (n / 3)) ^ 3 = (x - 1) * y ^ 3 + 1 := by
      calc x * (x ^ (n / 3)) ^ 3 = x ^ (3 * (n / 3) + 1) := by
            rw [← pow_mul, mul_comm (n / 3) 3, ← pow_succ']
        _ = x ^ n := by rw [← hnm]
        _ = (x - 1) * y ^ 3 + 1 := heq.symm
    have h11 := (Nat.consecutive_cube_sub_eq_one_iff hx).mp hcube
    omega
  · exfalso
    have hneven : n % 2 = 0 := by omega
    set k := n / 2
    have hnk : n = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hkodd
    · have h4 : 4 ∣ n := ⟨j, by omega⟩
      obtain ⟨-, -, -, hq2⟩ := nagellLjunggren_four_dvd_aux h h4
      omega
    · have hdiv : (x ^ (2 * k) - 1) / (x - 1) = y ^ 3 := by
        rw [← hnk]; exact h.div_eq
      have hfac : ((x ^ k - 1) / (x - 1)) * (x ^ k + 1) = y ^ 3 := by
        rw [← repunit_two_mul_eq hx hk1]; exact hdiv
      set c := (x ^ k - 1) / (x - 1)
      have hc_odd : Odd c := Nat.odd_pow_sub_one_div_of_odd (by omega) hkodd
      have hgcd : Nat.gcd c (x ^ k + 1) ∣ 2 := gcd_repunit_add_one_dvd_two hx
      have hcop : c.Coprime (x ^ k + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hgcd with h1' | h2'
        · exact h1'
        · exfalso
          have h2c : 2 ∣ c := h2' ▸ Nat.gcd_dvd_left _ _
          obtain ⟨t, ht⟩ := hc_odd
          obtain ⟨s, hs⟩ := h2c
          omega
      obtain ⟨u, hu⟩ := Nat.exists_pow_eq_of_coprime_mul_eq_pow hcop hfac
      have hk4 : 4 ≤ k := by omega
      have hu_gt : 1 < u := by
        have hc1 : 1 < c := Nat.one_lt_pow_sub_one_div (by omega) (by omega)
        rcases le_or_gt u 1 with hle | hgt
        · have : u ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hle 3
          omega
        · exact hgt
      have hmul : (x - 1) * u ^ 3 + 1 = x ^ k := by
        have h1' : (x - 1) * c = x ^ k - 1 := Nat.mul_pow_sub_one_div (by omega) k
        have hpow1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
        rw [← hu, h1', Nat.sub_add_cancel hpow1]
      have hkmod3 : k = 3 * (k / 3) + 1 := by omega
      have hcube : x * (x ^ (k / 3)) ^ 3 = (x - 1) * u ^ 3 + 1 := by
        calc x * (x ^ (k / 3)) ^ 3 = x ^ (3 * (k / 3) + 1) := by
              rw [← pow_mul, mul_comm (k / 3) 3, ← pow_succ']
          _ = x ^ k := by rw [← hkmod3]
          _ = (x - 1) * u ^ 3 + 1 := hmul.symm
      have h11 := (Nat.consecutive_cube_sub_eq_one_iff hx).mp hcube
      omega

/-- **Bugeaud--Mihăilescu Nagell--Ljunggren Theorem** (Nagell 1920, 1921; Ljunggren 1943;
cited in Bugeaud--Mihăilescu 2007, *Math. Scand.* 101, 177--183): every solution `(x, y, n, q)`
with `2 ≤ x`, `2 ≤ y`, `3 ≤ n`, and `2 ≤ q` to `(x - 1) * y ^ q + 1 = x ^ n` satisfying
`q = 2`, `3 ∣ n`, `4 ∣ n`, or `q = 3 ∧ n % 6 ≠ 5` is one of the three sporadic solutions
`(3, 11, 5, 2)`, `(7, 20, 4, 2)`, or `(18, 7, 3, 3)`. -/
theorem bugeaudMihailescu_nagellLjunggren :
    ∀ {x y n q : ℕ}, IsNagellLjunggrenSolution x y n q →
      (q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)) →
      IsSporadicNagellLjunggrenSolution x y n q := by
  intro x y n q h hcase
  rcases hcase with rfl | h3 | h4 | ⟨rfl, hn6⟩
  · rcases nagellLjunggren_sq_aux h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := nagellLjunggren_three_dvd_aux h h3
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := nagellLjunggren_four_dvd_aux h h4
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := nagellLjunggren_cube_aux h hn6
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

/-! ### 4. Standard Corollaries -/

/-- Square case (`q = 2`) of the Nagell--Ljunggren classification: any solution to
`(x - 1) * y ^ 2 + 1 = x ^ n` with `2 ≤ x`, `2 ≤ y`, and `3 ≤ n` satisfies `(x, y, n) = (3, 11, 5)`
or `(x, y, n) = (7, 20, 4)`. -/
theorem nagellLjunggren_sq {x y n : ℕ} (h : IsNagellLjunggrenSolution x y n 2) :
    (x = 3 ∧ y = 11 ∧ n = 5) ∨ (x = 7 ∧ y = 20 ∧ n = 4) := by
  rcases bugeaudMihailescu_nagellLjunggren h (Or.inl rfl) with
    ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨-, -, -, hq⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · cases hq

/-- Length-multiple-of-`3` case (`3 ∣ n`) of the Nagell--Ljunggren classification: the unique
solution with `3 ∣ n` is `(18, 7, 3, 3)`. -/
theorem nagellLjunggren_three_dvd {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) (hn : 3 ∣ n) :
    x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3 := by
  rcases bugeaudMihailescu_nagellLjunggren h (Or.inr (Or.inl hn)) with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Length-multiple-of-`4` case (`4 ∣ n`) of the Nagell--Ljunggren classification: the unique
solution with `4 ∣ n` is `(7, 20, 4, 2)`. -/
theorem nagellLjunggren_four_dvd {x y n q : ℕ}
    (h : IsNagellLjunggrenSolution x y n q) (hn : 4 ∣ n) :
    x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2 := by
  rcases bugeaudMihailescu_nagellLjunggren h (Or.inr (Or.inr (Or.inl hn))) with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exfalso; omega
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exfalso; omega

/-- Cube case (`q = 3`, `n % 6 ≠ 5`) of the Nagell--Ljunggren classification: any solution to
`(x - 1) * y ^ 3 + 1 = x ^ n` with `2 ≤ x`, `2 ≤ y`, `3 ≤ n`, and `n % 6 ≠ 5` satisfies
`(x, y, n) = (18, 7, 3)`. -/
theorem nagellLjunggren_cube {x y n : ℕ}
    (h : IsNagellLjunggrenSolution x y n 3) (hn : n % 6 ≠ 5) :
    x = 18 ∧ y = 7 ∧ n = 3 := by
  rcases bugeaudMihailescu_nagellLjunggren h (Or.inr (Or.inr (Or.inr ⟨rfl, hn⟩))) with
    ⟨-, -, -, hq⟩ | ⟨-, -, -, hq⟩ | ⟨rfl, rfl, rfl, -⟩
  · cases hq
  · cases hq
  · exact ⟨rfl, rfl, rfl⟩

/-- Base-`x` repunit digit form of the Nagell--Ljunggren classification: under `2 ≤ x`, `3 ≤ n`,
`2 ≤ q`, and `q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)`, if `Nat.digits x (y ^ q)` consists
of `n` ones, then `(x, y, n, q)` is one of the three sporadic solutions. -/
theorem nagellLjunggren_of_digits_eq_replicate_one {x y n q : ℕ}
    (hx : 2 ≤ x) (hn : 3 ≤ n) (hq : 2 ≤ q)
    (hdigits : Nat.digits x (y ^ q) = List.replicate n 1)
    (hcase : q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)) :
    IsSporadicNagellLjunggrenSolution x y n q :=
  bugeaudMihailescu_nagellLjunggren
    ((isNagellLjunggrenSolution_iff_digits hx hn hq).mpr hdigits) hcase

end PaperLib.Nat
