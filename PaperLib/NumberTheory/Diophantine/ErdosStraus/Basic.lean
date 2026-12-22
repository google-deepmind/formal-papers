module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Erdős–Straus Equation

This module develops the elementary and arithmetic theory of the **Erdős–Straus equation**
$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad 1 \le x \le y \le z,$$
formulated on canonical natural-number parameters via `PaperLib.Nat.IsErdosStrausSolution n x y z`,
together with the canonical open-conjecture predicate `PaperLib.Nat.ErdosStrausConjecture`
(Erdős 1948; Obláth 1950; Mordell 1967) following Mathlib's `RiemannHypothesis` pattern.

Every declaration in this module is proved under standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main definitions

- `PaperLib.Nat.IsErdosStrausSolution`: ordered positive solutions `0 < x ∧ x ≤ y ∧ y ≤ z ∧
  4 * x * y * z = n * (y * z + x * z + x * y)`.
- `PaperLib.Nat.ErdosStrausConjecture`: canonical open conjecture
  `∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, IsErdosStrausSolution n x y z`.
- `PaperLib.Nat.IsErdosStrausSolution.IsTypeI`, `PaperLib.Nat.IsErdosStrausSolution.IsTypeII`:
  Mordell's Type I / Type II partition of prime solutions.

## Main results

- `PaperLib.Nat.isErdosStrausSolution_iff_int`, `PaperLib.Nat.isErdosStrausSolution_iff_field`,
  `PaperLib.Nat.isErdosStrausSolution_iff_rat`: equivalence with `4 / n = 1 / x + 1 / y + 1 / z`
  over `ℤ`, `ℚ`, and any characteristic-zero field `K`.
- Projections and scaling: `PaperLib.Nat.IsErdosStrausSolution.pos_fst`, `.pos_snd`, `.pos_thd`,
  `.le_fst_snd`, `.le_snd_thd`, `.eq_mul`, `.pos_left`, `.mul_left`, `.of_dvd`.
- Prime divisibility and Mordell's partition: `PaperLib.Nat.IsErdosStrausSolution.not_dvd_fst`,
  `.dvd_thd`, `.isTypeI_or_isTypeII`, `.not_isTypeI_and_isTypeII`, `.isTypeI_iff_not_isTypeII`.
- Explicit solutions by residue class modulo `4` and prime reduction:
  `PaperLib.Nat.isErdosStrausSolution_two_iff`,
  `PaperLib.Nat.existsUnique_isErdosStrausSolution_two`,
  `PaperLib.Nat.isErdosStrausSolution_of_mod_four_eq_zero`,
  `PaperLib.Nat.isErdosStrausSolution_of_even`,
  `PaperLib.Nat.four_div_eq_greedy_of_mod_four_eq_three`,
  `PaperLib.Nat.isErdosStrausSolution_mod_four_eq_three_halving`,
  `PaperLib.Nat.isErdosStrausSolution_mod_four_eq_three_greedy`,
  `PaperLib.Nat.exists_two_distinct_isErdosStrausSolution_mod_four_eq_three`,
  `PaperLib.Nat.erdosStrausConjecture_iff_prime`,
  `PaperLib.Nat.erdosStrausConjecture_iff_prime_mod_four_eq_one`.
- Concrete witnesses and boundary sharpness:
  `PaperLib.Nat.isErdosStrausSolution_five_typeI`,
  `PaperLib.Nat.isErdosStrausSolution_five_typeII`,
  `PaperLib.Nat.not_exists_isErdosStrausSolution_zero`,
  `PaperLib.Nat.not_exists_isErdosStrausSolution_one`,
  `PaperLib.Nat.not_isErdosStrausSolution_four_one_zero_zero`.

## References

- P. Erdős, *Az $\frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_n} = \frac{a}{b}$ egyenlet
  egész számú megoldásairól*, Mat. Lapok **1** (1950), 192–210.
- R. Obláth, *Sur l'équation diophantienne $\frac{4}{n} = \frac{1}{x_1} + \frac{1}{x_2} +
  \frac{1}{x_3}$*, Mathesis **59** (1950), 308–316.
- L. J. Mordell, *Diophantine Equations*, Academic Press, 1969, Chapter 30.
- R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika **17** (1970),
  193–198, doi:10.1112/S0025579300002886.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  doi:10.1007/978-0-387-26677-0.
- C. Elsholtz and T. Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
  fractions*, J. Aust. Math. Soc. **94** (2013), 50–105, doi:10.1017/S1446788712000468.
* Kyle Bradford, *A solution to the Straus-Erdős conjecture*, arXiv:2602.11774 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Ordered Solutions, Field Equivalences, and Scaling -/

/-- An ordered triple `(x, y, z)` of natural numbers is an *Erdős–Straus solution* for `n : ℕ` if
`0 < x ≤ y ≤ z` and `4 * x * y * z = n * (y * z + x * z + x * y)` (the cleared-denominator form of
`4 / n = 1 / x + 1 / y + 1 / z`). -/
@[expose]
def IsErdosStrausSolution (n x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Definitional equality for `PaperLib.Nat.IsErdosStrausSolution`. -/
lemma isErdosStrausSolution_def (n x y z : ℕ) :
    IsErdosStrausSolution n x y z =
      (0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsErdosStrausSolution`. -/
@[grind =]
theorem isErdosStrausSolution_iff {n x y z : ℕ} :
    IsErdosStrausSolution n x y z ↔
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = n * (y * z + x * z + x * y) :=
  Iff.rfl

/-- First denominator positivity `0 < x` of an Erdős–Straus solution. -/
theorem IsErdosStrausSolution.pos_fst {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) : 0 < x :=
  h.1

/-- Ordering `x ≤ y` between the first and second denominators. -/
theorem IsErdosStrausSolution.le_fst_snd {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    x ≤ y := h.2.1

/-- Ordering `y ≤ z` between the second and third denominators. -/
theorem IsErdosStrausSolution.le_snd_thd {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    y ≤ z := h.2.2.1

/-- Cleared-denominator identity `4 * x * y * z = n * (y * z + x * z + x * y)`. -/
theorem IsErdosStrausSolution.eq_mul {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    4 * x * y * z = n * (y * z + x * z + x * y) := h.2.2.2

/-- Second denominator positivity `0 < y` of an Erdős–Straus solution. -/
theorem IsErdosStrausSolution.pos_snd {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) : 0 < y :=
  lt_of_lt_of_le h.pos_fst h.le_fst_snd

/-- Third denominator positivity `0 < z` of an Erdős–Straus solution. -/
theorem IsErdosStrausSolution.pos_thd {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) : 0 < z :=
  lt_of_lt_of_le h.pos_snd h.le_snd_thd

/-- Target parameter positivity `0 < n` whenever `n` admits an Erdős–Straus solution. -/
theorem IsErdosStrausSolution.pos_left {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    0 < n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hmul := h.eq_mul
    rw [zero_mul] at hmul
    have hpos : 0 < 4 * x * y * z :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h.pos_fst) h.pos_snd) h.pos_thd
    omega
  · omega

/-- Equivalence of `PaperLib.Nat.IsErdosStrausSolution` with the cleared-denominator equation in
`ℤ`. -/
theorem isErdosStrausSolution_iff_int {n x y z : ℕ} :
    IsErdosStrausSolution n x y z ↔
      (0 : ℤ) < x ∧ (x : ℤ) ≤ y ∧ (y : ℤ) ≤ z ∧
        4 * (x : ℤ) * y * z = (n : ℤ) * ((y : ℤ) * z + (x : ℤ) * z + (x : ℤ) * y) := by
  rw [isErdosStrausSolution_iff]
  exact ⟨fun ⟨hx, hxy, hyz, heq⟩ ↦ ⟨by exact_mod_cast hx, by exact_mod_cast hxy,
    by exact_mod_cast hyz, by exact_mod_cast heq⟩,
    fun ⟨hx, hxy, hyz, heq⟩ ↦ ⟨by exact_mod_cast hx, by exact_mod_cast hxy,
      by exact_mod_cast hyz, by exact_mod_cast heq⟩⟩

section FieldEquiv
variable (K : Type*) [Field K] [CharZero K]

/-- Over any field `K` of characteristic zero, `(x, y, z)` is an Erdős–Straus solution for `n` if
and only if `0 < n`, `0 < x ≤ y ≤ z`, and `(4 : K) / n = 1 / x + 1 / y + 1 / z`. -/
theorem isErdosStrausSolution_iff_field {n x y z : ℕ} :
    IsErdosStrausSolution n x y z ↔
      0 < n ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ (4 : K) / n = 1 / x + 1 / y + 1 / z := by
  constructor
  · intro h
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_left.ne'
    have hx : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_fst.ne'
    have hy : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_snd.ne'
    have hz : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_thd.ne'
    have hK : (4 : K) * x * y * z = (n : K) * (y * z + x * z + x * y) := by exact_mod_cast h.eq_mul
    refine ⟨h.pos_left, h.pos_fst, h.le_fst_snd, h.le_snd_thd, ?_⟩
    field_simp; linear_combination hK
  · rintro ⟨hn0, hx0, hxy, hyz, hdiv⟩
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hz0 : 0 < z := lt_of_lt_of_le hy0 hyz
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have hx : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
    have hy : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr hy0.ne'
    have hz : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr hz0.ne'
    refine ⟨hx0, hxy, hyz, ?_⟩
    have hK : (4 : K) * x * y * z = (n : K) * (y * z + x * z + x * y) := by
      field_simp at hdiv; linear_combination hdiv
    exact_mod_cast hK

end FieldEquiv

/-- Rational unit-fraction characterization: `(x, y, z)` solves the Erdős–Straus equation for `n`
if and only if `0 < n`, `0 < x ≤ y ≤ z`, and `(4 : ℚ) / n = 1 / x + 1 / y + 1 / z`. -/
theorem isErdosStrausSolution_iff_rat {n x y z : ℕ} :
    IsErdosStrausSolution n x y z ↔
      0 < n ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z :=
  isErdosStrausSolution_iff_field ℚ

/-- Positive scaling: if `(x, y, z)` solves the Erdős–Straus equation for `n` and `0 < k`, then
`(k * x, k * y, k * z)` solves the Erdős–Straus equation for `k * n`. -/
theorem IsErdosStrausSolution.mul_left {n x y z : ℕ} (h : IsErdosStrausSolution n x y z)
    {k : ℕ} (hk : 0 < k) :
    IsErdosStrausSolution (k * n) (k * x) (k * y) (k * z) := by
  refine ⟨Nat.mul_pos hk h.pos_fst, Nat.mul_le_mul_left k h.le_fst_snd,
    Nat.mul_le_mul_left k h.le_snd_thd, ?_⟩
  linear_combination k ^ 3 * h.eq_mul

/-- Divisor inheritance: if `d ∣ m` with `0 < m` and `(x, y, z)` solves the Erdős–Straus equation
for `d`, then `((m / d) * x, (m / d) * y, (m / d) * z)` solves the Erdős–Straus equation for `m`. -/
theorem IsErdosStrausSolution.of_dvd {d x y z : ℕ} (h : IsErdosStrausSolution d x y z)
    {m : ℕ} (hdvd : d ∣ m) (hm : 0 < m) :
    IsErdosStrausSolution m ((m / d) * x) ((m / d) * y) ((m / d) * z) := by
  have hmul : (m / d) * d = m := Nat.div_mul_cancel hdvd
  have hq : 0 < m / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  simpa only [hmul] using h.mul_left hq

/-! ### 2. The Open Erdős–Straus Conjecture -/

/-- **The Erdős–Straus Conjecture (1948)**: every natural number `n ≥ 2` admits positive integers
`1 ≤ x ≤ y ≤ z` satisfying `4 / n = 1 / x + 1 / y + 1 / z` (equivalently
`IsErdosStrausSolution n x y z`).

References:
* P. Erdős, *Az $\frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_n} = \frac{a}{b}$ egyenlet
  egész számú megoldásairól*, Mat. Lapok **1** (1950), 192–210.
* R. Obláth, *Sur l'équation diophantienne $\frac{4}{n} = \frac{1}{x_1} + \frac{1}{x_2} +
  \frac{1}{x_3}$*, Mathesis **59** (1950), 308–316.
* L. J. Mordell, *Diophantine Equations*, Academic Press, 1969, Chapter 30. -/
@[expose]
def ErdosStrausConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, IsErdosStrausSolution n x y z

/-- Definitional equality for `PaperLib.Nat.ErdosStrausConjecture`. -/
lemma erdosStrausConjecture_def :
    ErdosStrausConjecture =
      (∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, IsErdosStrausSolution n x y z) := rfl

/-- Unfolding characterization of `PaperLib.Nat.ErdosStrausConjecture`. -/
@[grind =]
theorem erdosStrausConjecture_iff :
    ErdosStrausConjecture ↔
      ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, IsErdosStrausSolution n x y z := Iff.rfl

/-! ### 3. Prime Divisibility and Mordell's Type I / Type II Partition -/

private lemma four_mul_fst_le_three_mul {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    4 * x ≤ 3 * n := by
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hxz : x * z ≤ y * z := Nat.mul_le_mul_right z h.le_fst_snd
  have hxy : x * y ≤ y * z := le_trans (Nat.mul_le_mul_left x h.le_snd_thd) hxz
  have hle : 4 * x * (y * z) ≤ 3 * n * (y * z) := by
    calc 4 * x * (y * z) = n * (y * z + x * z + x * y) := by linear_combination h.eq_mul
      _ ≤ n * (3 * (y * z)) := Nat.mul_le_mul_left n (by omega)
      _ = 3 * n * (y * z) := by ring
  exact Nat.le_of_mul_le_mul_right hle hyz

private lemma lt_four_mul_fst {n x y z : ℕ} (h : IsErdosStrausSolution n x y z) :
    n < 4 * x := by
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hpos : 0 < n * (x * z + x * y) :=
    Nat.mul_pos h.pos_left (Nat.add_pos_left (Nat.mul_pos h.pos_fst h.pos_thd) _)
  have hlt : n * (y * z) < 4 * x * (y * z) := by
    calc n * (y * z) < n * (y * z) + n * (x * z + x * y) := Nat.lt_add_of_pos_right hpos
      _ = 4 * x * (y * z) := by linear_combination -h.eq_mul
  exact (Nat.mul_lt_mul_right hyz).mp hlt

/-- Exact classification at `n = 2`: `(x, y, z)` solves the Erdős–Straus equation for `2` if and
only if `(x, y, z) = (1, 2, 2)`. -/
theorem isErdosStrausSolution_two_iff {x y z : ℕ} :
    IsErdosStrausSolution 2 x y z ↔ x = 1 ∧ y = 2 ∧ z = 2 := by
  constructor
  · intro h
    have h4x : 4 * x ≤ 6 := four_mul_fst_le_three_mul h
    have hx1 : x = 1 := by have := h.pos_fst; omega
    have heq := h.eq_mul
    rw [hx1] at heq
    have hprod : (y - 1) * (z - 1) = 1 := by zify [h.pos_snd, h.pos_thd]; linarith
    exact ⟨hx1, by have := Nat.eq_one_of_mul_eq_one_right hprod; omega,
      by have := Nat.eq_one_of_mul_eq_one_left hprod; omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [isErdosStrausSolution_iff]

/-- For any prime `p` and any Erdős–Straus solution `(x, y, z)` for `p`, `p` does not divide the
smallest denominator `x` (indeed `1 ≤ x < p`). -/
theorem IsErdosStrausSolution.not_dvd_fst {p x y z : ℕ} (h : IsErdosStrausSolution p x y z)
    (hp : p.Prime) : ¬ p ∣ x := by
  have h4x : 4 * x ≤ 3 * p := four_mul_fst_le_three_mul h
  have hp2 : 2 ≤ p := hp.two_le
  exact fun hdvd ↦ absurd (Nat.le_of_dvd h.pos_fst hdvd) (by omega)

/-- For any prime `p` and any Erdős–Straus solution `(x, y, z)` for `p`, `p` divides the largest
denominator `z`. -/
theorem IsErdosStrausSolution.dvd_thd {p x y z : ℕ} (h : IsErdosStrausSolution p x y z)
    (hp : p.Prime) : p ∣ z := by
  by_contra hpz
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · rcases isErdosStrausSolution_two_iff.mp h with ⟨_, _, rfl⟩
    exact hpz dvd_rfl
  · have hpx : ¬ p ∣ x := h.not_dvd_fst hp
    have h4x_gt : p < 4 * x := lt_four_mul_fst h
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp4 : ¬ p ∣ 4 := fun hd4 ↦ by
      have hle4 := Nat.le_of_dvd (by omega) hd4
      have hp_eq3 : p = 3 := by omega
      rw [hp_eq3] at hd4; omega
    have hpy : p ∣ y := by
      rcases hp.dvd_mul.mp ⟨y * z + x * z + x * y, h.eq_mul⟩ with h4xy | hzd
      · rcases hp.dvd_mul.mp h4xy with h4x | hyd
        · exact absurd ((hp.dvd_mul.mp h4x).resolve_left hp4) hpx
        · exact hyd
      · exact absurd hzd hpz
    rcases hpy with ⟨u, rfl⟩
    have hu_pos : 0 < u := by have := h.pos_snd; nlinarith
    have heq_u : 4 * x * u * z = p * u * z + x * z + p * x * u :=
      Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination h.eq_mul)
    have hsub : (4 * u - 1) * x * z = p * u * (z + x) := by
      have heq_uZ : (4 : ℤ) * x * u * z = (p : ℤ) * u * z + (x : ℤ) * z + (p : ℤ) * x * u := by
        exact_mod_cast heq_u
      zify [show 1 ≤ 4 * u by omega]
      linear_combination heq_uZ
    have hdvd_4u : p ∣ 4 * u - 1 := by
      have hd1 : p ∣ (4 * u - 1) * x * z := ⟨u * (z + x), by linear_combination hsub⟩
      rcases hp.dvd_mul.mp hd1 with h1 | hzd
      · exact (hp.dvd_mul.mp h1).resolve_right hpx
      · exact absurd hzd hpz
    rcases hdvd_4u with ⟨k, hk⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have h4u : 4 * u = p * k + 1 := by omega
    have hk_xz : 4 * k * x * z = (p * k + 1) * (z + x) := by
      refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
      calc p * (4 * k * x * z) = 4 * ((p * k) * x * z) := by ring
        _ = 4 * ((4 * u - 1) * x * z) := by rw [← hk]
        _ = p * ((4 * u) * (z + x)) := by rw [hsub]; ring
        _ = p * ((p * k + 1) * (z + x)) := by rw [h4u]
    have hyz_le : p * u ≤ z := h.le_snd_thd
    have hineqZ : (4 * (p : ℤ) * k - 4) * x ≤ (p : ℤ) * (p * k + 1) := by
      have h1 : (4 * k * x) * (p * u) ≤ 4 * k * x * z := Nat.mul_le_mul_left _ hyz_le
      have h2 : 4 * (4 * k * x * z) = (p * k + 1) * (4 * z) + 4 * (p * k + 1) * x := by
        linear_combination 4 * hk_xz
      have hcancel : 4 * p * k * x ≤ p * (p * k + 1) + 4 * x := by
        refine Nat.le_of_mul_le_mul_left ?_ hu_pos
        zify at h1 h2 h4u hyz_le ⊢; nlinarith
      have hcZ : 4 * (p : ℤ) * k * x ≤ (p : ℤ) * (p * k + 1) + 4 * x := by exact_mod_cast hcancel
      linarith
    have hpZ3 : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have h4pkZ : (0 : ℤ) ≤ 4 * (p : ℤ) * k - 4 := by nlinarith [show (1 : ℤ) ≤ k by omega]
    rcases eq_or_ne (4 * x) (p + 1) with h4x_eq | h4x_ne
    · rcases eq_or_ne k 1 with rfl | hk_ne1
      · have hpos_x : (0 : ℤ) < x := by exact_mod_cast h.pos_fst
        have h4xZ : 4 * (x : ℤ) = p + 1 := by exact_mod_cast h4x_eq
        have hkZ : 4 * (x : ℤ) * z = (p + 1) * (z + x) := by
          simpa using (by exact_mod_cast hk_xz :
            4 * (1 : ℤ) * x * z = ((p : ℤ) * 1 + 1) * (z + x))
        nlinarith
      · have hpar : (4 * u) % 2 = (p * k + 1) % 2 := congrArg (· % 2) h4u
        rw [Nat.add_mod, Nat.mul_mod p k, hp_odd, one_mul, Nat.mod_mod] at hpar
        have hkZ3 : (3 : ℤ) ≤ k := by omega
        have h4xZ : 4 * (x : ℤ) = p + 1 := by exact_mod_cast h4x_eq
        have hmul4Z : (4 * (p : ℤ) * k - 4) * (p + 1) ≤ 4 * ((p : ℤ) * (p * k + 1)) := by
          calc (4 * (p : ℤ) * k - 4) * (p + 1) = 4 * ((4 * (p : ℤ) * k - 4) * x) := by
                rw [← h4xZ]; ring
            _ ≤ 4 * ((p : ℤ) * (p * k + 1)) := by linarith
        nlinarith
    · have h4x_ge3 : (p : ℤ) + 3 ≤ 4 * x := by exact_mod_cast (show p + 3 ≤ 4 * x by omega)
      have hmul4Z : (4 * (p : ℤ) * k - 4) * (p + 3) ≤ 4 * ((p : ℤ) * (p * k + 1)) := by
        calc (4 * (p : ℤ) * k - 4) * (p + 3) ≤ (4 * (p : ℤ) * k - 4) * (4 * x) :=
              mul_le_mul_of_nonneg_left h4x_ge3 h4pkZ
          _ = 4 * ((4 * (p : ℤ) * k - 4) * x) := by ring
          _ ≤ 4 * ((p : ℤ) * (p * k + 1)) := by linarith
      rcases eq_or_ne k 1 with rfl | hk_ne1
      · rcases eq_or_ne p 3 with rfl | hp_ne3
        · have h4x_le : 4 * x ≤ 9 := four_mul_fst_le_three_mul h
          have hu1 : u = 1 := by omega
          have hx2 : x = 2 := by omega
          have hz2 : 8 * z = 4 * (z + 2) := by simpa [hx2] using hk_xz
          have hz_ge3 : 3 ≤ z := by simpa [hu1] using hyz_le
          omega
        · have hpZ5 : (5 : ℤ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
          have hmul1 : (4 * (p : ℤ) - 4) * (p + 3) ≤ 4 * ((p : ℤ) * (p + 1)) := by
            simpa using hmul4Z
          nlinarith
      · have hkZ2 : (2 : ℤ) ≤ k := by omega
        nlinarith

/-- Mordell's *Type I* Erdős–Straus solution for a prime `p`: an ordered Erdős–Straus solution
`(x, y, z)` for `p` in which `p` does not divide the middle denominator `y`
(so `¬ p ∣ x`, `¬ p ∣ y`, and `p ∣ z`). -/
@[expose]
def IsErdosStrausSolution.IsTypeI (p x y z : ℕ) : Prop :=
  IsErdosStrausSolution p x y z ∧ ¬ p ∣ y

/-- Definitional equality for `PaperLib.Nat.IsErdosStrausSolution.IsTypeI`. -/
lemma IsErdosStrausSolution.isTypeI_def (p x y z : ℕ) :
    IsErdosStrausSolution.IsTypeI p x y z = (IsErdosStrausSolution p x y z ∧ ¬ p ∣ y) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsErdosStrausSolution.IsTypeI`. -/
@[grind =]
theorem IsErdosStrausSolution.isTypeI_iff {p x y z : ℕ} :
    IsErdosStrausSolution.IsTypeI p x y z ↔ IsErdosStrausSolution p x y z ∧ ¬ p ∣ y :=
  Iff.rfl

/-- Mordell's *Type II* Erdős–Straus solution for a prime `p`: an ordered Erdős–Straus solution
`(x, y, z)` for `p` in which `p` divides the middle denominator `y`
(so `¬ p ∣ x`, `p ∣ y`, and `p ∣ z`). -/
@[expose]
def IsErdosStrausSolution.IsTypeII (p x y z : ℕ) : Prop :=
  IsErdosStrausSolution p x y z ∧ p ∣ y

/-- Definitional equality for `PaperLib.Nat.IsErdosStrausSolution.IsTypeII`. -/
lemma IsErdosStrausSolution.isTypeII_def (p x y z : ℕ) :
    IsErdosStrausSolution.IsTypeII p x y z = (IsErdosStrausSolution p x y z ∧ p ∣ y) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsErdosStrausSolution.IsTypeII`. -/
@[grind =]
theorem IsErdosStrausSolution.isTypeII_iff {p x y z : ℕ} :
    IsErdosStrausSolution.IsTypeII p x y z ↔ IsErdosStrausSolution p x y z ∧ p ∣ y :=
  Iff.rfl

/-- Exhaustiveness of Mordell's partition: every Erdős–Straus solution for `p` is either Type I or
Type II. -/
theorem IsErdosStrausSolution.isTypeI_or_isTypeII {p x y z : ℕ}
    (h : IsErdosStrausSolution p x y z) :
    IsErdosStrausSolution.IsTypeI p x y z ∨ IsErdosStrausSolution.IsTypeII p x y z :=
  if hpy : p ∣ y then Or.inr ⟨h, hpy⟩ else Or.inl ⟨h, hpy⟩

/-- Disjointness of Mordell's partition: no triple is simultaneously Type I and Type II. -/
theorem IsErdosStrausSolution.not_isTypeI_and_isTypeII (p x y z : ℕ) :
    ¬ (IsErdosStrausSolution.IsTypeI p x y z ∧ IsErdosStrausSolution.IsTypeII p x y z) :=
  fun ⟨hI, hII⟩ ↦ hI.2 hII.2

/-- Relative complement characterization of Type I vs. Type II among Erdős–Straus solutions. -/
theorem IsErdosStrausSolution.isTypeI_iff_not_isTypeII {p x y z : ℕ}
    (h : IsErdosStrausSolution p x y z) :
    IsErdosStrausSolution.IsTypeI p x y z ↔ ¬ IsErdosStrausSolution.IsTypeII p x y z :=
  ⟨fun hI hII ↦ hI.2 hII.2, fun hnII ↦ ⟨h, fun hpy ↦ hnII ⟨h, hpy⟩⟩⟩

/-- For a prime `p`, a Type I solution `(x, y, z)` satisfies `¬ p ∣ x`. -/
theorem IsErdosStrausSolution.IsTypeI.not_dvd_fst {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeI p x y z) (hp : p.Prime) : ¬ p ∣ x := h.1.not_dvd_fst hp

/-- A Type I solution `(x, y, z)` satisfies `¬ p ∣ y`. -/
theorem IsErdosStrausSolution.IsTypeI.not_dvd_snd {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeI p x y z) : ¬ p ∣ y := h.2

/-- For a prime `p`, a Type I solution `(x, y, z)` satisfies `p ∣ z`. -/
theorem IsErdosStrausSolution.IsTypeI.dvd_thd {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeI p x y z) (hp : p.Prime) : p ∣ z := h.1.dvd_thd hp

/-- For a prime `p`, a Type II solution `(x, y, z)` satisfies `¬ p ∣ x`. -/
theorem IsErdosStrausSolution.IsTypeII.not_dvd_fst {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeII p x y z) (hp : p.Prime) : ¬ p ∣ x := h.1.not_dvd_fst hp

/-- A Type II solution `(x, y, z)` satisfies `p ∣ y`. -/
theorem IsErdosStrausSolution.IsTypeII.dvd_snd {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeII p x y z) : p ∣ y := h.2

/-- For a prime `p`, a Type II solution `(x, y, z)` satisfies `p ∣ z`. -/
theorem IsErdosStrausSolution.IsTypeII.dvd_thd {p x y z : ℕ}
    (h : IsErdosStrausSolution.IsTypeII p x y z) (hp : p.Prime) : p ∣ z := h.1.dvd_thd hp

/-! ### 4. Explicit Solutions for `n = 2`, Even `n`, and `n ≡ 3 (mod 4)` -/

/-- Uniqueness of the ordered Erdős–Straus solution `(1, 2, 2)` at `n = 2`. -/
theorem existsUnique_isErdosStrausSolution_two :
    ∃! t : ℕ × ℕ × ℕ, IsErdosStrausSolution 2 t.1 t.2.1 t.2.2 := by
  refine ⟨(1, 2, 2), isErdosStrausSolution_two_iff.mpr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨x, y, z⟩ h
  rcases isErdosStrausSolution_two_iff.mp h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Explicit solution for positive even `n ≥ 2`: `(n / 2, n, n)` solves `4 / n = 2 / n + 1 / n +
1 / n`. -/
theorem isErdosStrausSolution_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsErdosStrausSolution n (n / 2) n n := by
  rcases heven with ⟨k, rfl⟩
  have hscaled := (isErdosStrausSolution_two_iff.mpr ⟨rfl, rfl, rfl⟩).mul_left (by omega : 0 < k)
  rw [show (k + k) / 2 = k by omega]
  convert hscaled using 1 <;> omega

/-- Explicit solution for positive multiples of `4`: if `0 < n` and `n % 4 = 0`, then
`(n / 2, n, n)` solves the Erdős–Straus equation for `n`. -/
theorem isErdosStrausSolution_of_mod_four_eq_zero {n : ℕ} (hn : 0 < n) (hmod : n % 4 = 0) :
    IsErdosStrausSolution n (n / 2) n n :=
  isErdosStrausSolution_of_even (by omega) ⟨n / 2, by omega⟩

/-- Greedy two-fraction identity over `ℚ` for `n % 4 = 3`: writing `m = (n + 1) / 4`, one has both
`4 / n = 4 / (n + 1) + 4 / (n * (n + 1))` and `4 / n = 1 / m + 1 / (n * m)`. -/
theorem four_div_eq_greedy_of_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) :
    (4 : ℚ) / n = 4 / (n + 1 : ℕ) + 4 / (n * (n + 1) : ℕ) ∧
      (4 : ℚ) / n = 1 / ((n + 1) / 4 : ℕ) + 1 / (n * ((n + 1) / 4) : ℕ) := by
  set m : ℕ := (n + 1) / 4
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by omega
  have h4m : 4 * m = n + 1 := by omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1Q : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have h4mQ : (4 : ℚ) * m = (n : ℚ) + 1 := by exact_mod_cast h4m
  refine ⟨?_, ?_⟩
  · push_cast; field_simp
  · push_cast; field_simp; linear_combination h4mQ

/-- First closed-form family for `n % 4 = 3` (halving the greedy remainder): setting
`m = (n + 1) / 4`, the triple `(m, 2 * n * m, 2 * n * m)` solves the Erdős–Straus equation for
`n`. -/
theorem isErdosStrausSolution_mod_four_eq_three_halving {n : ℕ} (hmod : n % 4 = 3) :
    IsErdosStrausSolution n ((n + 1) / 4) (2 * n * ((n + 1) / 4)) (2 * n * ((n + 1) / 4)) := by
  set m : ℕ := (n + 1) / 4
  have h4m : 4 * m = n + 1 := by omega
  refine ⟨by omega, ?_, le_rfl, ?_⟩
  · simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ 2 * n by omega)
  · linear_combination (4 * n ^ 2 * m ^ 2) * h4m

/-- Second closed-form family for `n % 4 = 3` (unit-fraction splitting of the greedy remainder):
setting `m = (n + 1) / 4`, the strictly increasing triple `(m, n * m + 1, n * m * (n * m + 1))`
solves the Erdős–Straus equation for `n`. -/
theorem isErdosStrausSolution_mod_four_eq_three_greedy {n : ℕ} (hmod : n % 4 = 3) :
    IsErdosStrausSolution n ((n + 1) / 4) (n * ((n + 1) / 4) + 1)
      (n * ((n + 1) / 4) * (n * ((n + 1) / 4) + 1)) := by
  set m : ℕ := (n + 1) / 4
  have h4m : 4 * m = n + 1 := by omega
  refine ⟨by omega, ?_, Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)), ?_⟩
  · have hnm : m ≤ n * m :=
      by simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ n by omega)
    omega
  · linear_combination (n * m * (n * m + 1) ^ 2) * h4m

/-- Every `n % 4 = 3` admits at least two distinct ordered Erdős–Straus solutions. -/
theorem exists_two_distinct_isErdosStrausSolution_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) :
    ∃ t₁ t₂ : ℕ × ℕ × ℕ, t₁ ≠ t₂ ∧
      IsErdosStrausSolution n t₁.1 t₁.2.1 t₁.2.2 ∧
      IsErdosStrausSolution n t₂.1 t₂.2.1 t₂.2.2 := by
  set m : ℕ := (n + 1) / 4
  have hn3 : 3 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨(m, 2 * n * m, 2 * n * m), (m, n * m + 1, n * m * (n * m + 1)), ?_,
    isErdosStrausSolution_mod_four_eq_three_halving hmod,
    isErdosStrausSolution_mod_four_eq_three_greedy hmod⟩
  intro heq
  have hy : 2 * (n * m) = n * m + 1 := by linear_combination (Prod.mk.inj (Prod.mk.inj heq).2).1
  have hnm3 : 3 ≤ n * m := by nlinarith
  omega

/-! ### 5. Reduction of the Conjecture to Primes `p ≡ 1 (mod 4)` -/

/-- Prime reduction of the Erdős–Straus conjecture: `ErdosStrausConjecture` holds for all `n ≥ 2`
if and only if every prime `p` admits an Erdős–Straus solution. -/
theorem erdosStrausConjecture_iff_prime :
    ErdosStrausConjecture ↔ ∀ p : ℕ, p.Prime → ∃ x y z : ℕ, IsErdosStrausSolution p x y z := by
  refine ⟨fun h p hp ↦ h p hp.two_le, fun hprime n hn ↦ ?_⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨x, y, z, hsol⟩ := hprime p hp
  exact ⟨(n / p) * x, (n / p) * y, (n / p) * z, hsol.of_dvd hpd (by omega)⟩

/-- Mod-`4` prime reduction of the Erdős–Straus conjecture: `ErdosStrausConjecture` holds for all
`n ≥ 2` if and only if every prime `p ≡ 1 (mod 4)` admits an Erdős–Straus solution. -/
theorem erdosStrausConjecture_iff_prime_mod_four_eq_one :
    ErdosStrausConjecture ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ x y z : ℕ, IsErdosStrausSolution p x y z := by
  rw [erdosStrausConjecture_iff_prime]
  refine ⟨fun h p hp _ ↦ h p hp, fun h1 p hp ↦ ?_⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact ⟨1, 2, 2, isErdosStrausSolution_two_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hm1 | hm3
    · exact h1 p hp hm1
    · exact ⟨(p + 1) / 4, 2 * p * ((p + 1) / 4), 2 * p * ((p + 1) / 4),
        isErdosStrausSolution_mod_four_eq_three_halving hm3⟩

/-! ### 6. Concrete Type I/II Witnesses and Boundary Sharpness -/

/-- Concrete Type I witness at `p = 5`: `(2, 4, 20)` satisfies `4 / 5 = 1 / 2 + 1 / 4 + 1 / 20`
with `¬ 5 ∣ 4`. -/
theorem isErdosStrausSolution_five_typeI : IsErdosStrausSolution.IsTypeI 5 2 4 20 := by
  simp [IsErdosStrausSolution.isTypeI_iff, isErdosStrausSolution_iff]

/-- Concrete Type II witness at `p = 5`: `(2, 5, 10)` satisfies `4 / 5 = 1 / 2 + 1 / 5 + 1 / 10`
with `5 ∣ 5`. -/
theorem isErdosStrausSolution_five_typeII : IsErdosStrausSolution.IsTypeII 5 2 5 10 := by
  simp [IsErdosStrausSolution.isTypeII_iff, isErdosStrausSolution_iff]

/-- Impossibility at `n = 0`: no triple `(x, y, z)` solves the Erdős–Straus equation for `0`. -/
theorem not_exists_isErdosStrausSolution_zero : ¬ ∃ x y z : ℕ, IsErdosStrausSolution 0 x y z := by
  rintro ⟨_, _, _, h⟩; exact Nat.lt_irrefl 0 h.pos_left

/-- Impossibility at `n = 1` (sharpness of `2 ≤ n` in `ErdosStrausConjecture`): since
`1 / x + 1 / y + 1 / z ≤ 3 < 4`, no positive triple solves `4 / 1 = 1 / x + 1 / y + 1 / z`. -/
theorem not_exists_isErdosStrausSolution_one : ¬ ∃ x y z : ℕ, IsErdosStrausSolution 1 x y z := by
  rintro ⟨x, _, _, h⟩
  have hle : 4 * x ≤ 3 := by simpa using four_mul_fst_le_three_mul h
  have hx := h.pos_fst; omega

/-- Zero-denominator guard witness at `n = 4`: `(1, 0, 0)` satisfies the cleared polynomial
identity `4 * 1 * 0 * 0 = 4 * (0 * 0 + 1 * 0 + 1 * 0)` (and even `(4 : ℚ) / 4 = 1 / 1 + 1 / 0 +
1 / 0` under division-by-zero totalization `1 / 0 = 0`), yet is rejected by
`PaperLib.Nat.IsErdosStrausSolution`. -/
theorem not_isErdosStrausSolution_four_one_zero_zero :
    4 * 1 * 0 * 0 = 4 * (0 * 0 + 1 * 0 + 1 * 0) ∧ ¬ IsErdosStrausSolution 4 1 0 0 := by
  simp [isErdosStrausSolution_iff]

end PaperLib.Nat
