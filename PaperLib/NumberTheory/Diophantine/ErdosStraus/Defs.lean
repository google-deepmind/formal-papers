module

public import PaperLib.NumberTheory.Diophantine.EgyptianFraction.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Two Egyptian Fractions and Unordered Type I / Type II Erdős–Straus Solutions

Foundational definitions, algebraic equivalences, divisor-sum parametrization for order-two
Egyptian fractions $a / b = 1 / y + 1 / z$, and unordered positive-triple predicates
`PaperLib.Nat.IsErdosStrausSol`, `PaperLib.Nat.IsErdosStrausTypeISol`, and
`PaperLib.Nat.IsErdosStrausTypeIISol` for the Erdős–Straus equation
$4 / n = 1 / x + 1 / y + 1 / z$, together with bridges to the sorted predicate
`PaperLib.Nat.IsErdosStrausSolution` and `PaperLib.Nat.HasThreeTermEgyptianRep 4`. Every
declaration in this module is proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.IsEgyptianTwoSol`, `PaperLib.Nat.IsEgyptianTwo`: order-two Egyptian fraction
  solutions and solvability.
- `PaperLib.Nat.IsErdosStrausSol`, `PaperLib.Nat.IsErdosStrausTypeISol`,
  `PaperLib.Nat.IsErdosStrausTypeIISol`, `PaperLib.Nat.HasErdosStrausTypeI`,
  `PaperLib.Nat.HasErdosStrausTypeII`: unordered Erdős–Straus solutions and general-denominator
  Type I / Type II solution classes with `_def` and `@[grind =]` `_iff` APIs.

## Main results

- `PaperLib.Nat.IsEgyptianTwoSol.symm`, `PaperLib.Nat.isEgyptianTwoSol_comm`,
  `PaperLib.Nat.isEgyptianTwoSol_mul_left_iff`, `PaperLib.Nat.IsEgyptianTwoSol.mul_denom`,
  `PaperLib.Nat.isEgyptianTwoSol_iff_int`, `PaperLib.Nat.isEgyptianTwoSol_iff_field`,
  `PaperLib.Nat.isEgyptianTwoSol_iff_rat`,
  `PaperLib.Nat.not_isEgyptianTwoSol_one_one_one_zero_and_rat_eq`,
  `PaperLib.Nat.isEgyptianTwo_iff_exists_dvd_add_dvd`: order-two Egyptian fractions and
  divisor-sum criterion.
- `PaperLib.Nat.IsErdosStrausSolution.isErdosStrausSol`,
  `PaperLib.Nat.isErdosStrausSol_iff_isErdosStrausSolution`,
  `PaperLib.Nat.IsErdosStrausSol.hasThreeTermEgyptianRep`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_iff`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_iff_exists_sorted`,
  `PaperLib.Nat.isErdosStrausTypeISol_iff_isTypeI_of_prime`,
  `PaperLib.Nat.isErdosStrausTypeIISol_iff_isTypeII_of_prime`: bridges between unordered
  solutions, sorted solutions, and `PaperLib.Nat.HasThreeTermEgyptianRep 4`.
- `PaperLib.Nat.isErdosStrausSol_iff_int`, `PaperLib.Nat.isErdosStrausSol_iff_field`,
  `PaperLib.Nat.isErdosStrausSol_iff_rat`,
  `PaperLib.Nat.not_isErdosStrausSol_two_one_one_zero_and_rat_eq`,
  `PaperLib.Nat.IsErdosStrausSol.swap_xy`, `PaperLib.Nat.IsErdosStrausSol.swap_yz`,
  `PaperLib.Nat.IsErdosStrausSol.swap_xz`, `PaperLib.Nat.IsErdosStrausSol.exists_sorted`,
  `PaperLib.Nat.not_isErdosStrausSol_zero`, `PaperLib.Nat.not_isErdosStrausSol_one`,
  `PaperLib.Nat.IsErdosStrausSol.two_le`, `PaperLib.Nat.IsErdosStrausSol.mul_left`: algebraic
  equivalences, permutations, sorting, small-$n$ impossibility, and multiplicative scaling.

## References

- R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika **17** (1970), no. 2,
  193–198, DOI `10.1112/s0025579300002886`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Graduate Texts in
  Mathematics, Springer, 1990, DOI `10.1007/978-1-4757-2103-4`.
- R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 1994,
  DOI `10.1007/978-1-4899-3585-4`.
- C. Elsholtz and T. Tao, *Counting the Number of Solutions to the Erdős–Straus Equation on Unit
  Fractions*, J. Austral. Math. Soc. **94** (2013), no. 1, 50–105,
  DOI `10.1017/s1446788712000468`.
* Miguel Angel Lopez, *A Complete Congruence System for the Erdos-Straus Conjecture*,
  arXiv:2404.01508 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Order-Two Egyptian Fractions and Divisor-Sum Parametrization -/

/-- An ordered pair `(y, z)` is an **order-two Egyptian fraction solution** for `(a, b)` if
`a, b, y, z > 0` and `a * y * z = b * (y + z)`, corresponding to `a / b = 1 / y + 1 / z`. -/
@[expose]
def IsEgyptianTwoSol (a b y z : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z)

theorem isEgyptianTwoSol_def (a b y z : ℕ) :
    IsEgyptianTwoSol a b y z = (0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z)) :=
  propext Iff.rfl

@[grind =]
theorem isEgyptianTwoSol_iff {a b y z : ℕ} :
    IsEgyptianTwoSol a b y z ↔ 0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z) := Iff.rfl

theorem IsEgyptianTwoSol.pos_left {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) : 0 < a := h.1

theorem IsEgyptianTwoSol.pos_right {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) : 0 < b := h.2.1

theorem IsEgyptianTwoSol.pos_y {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) : 0 < y := h.2.2.1

theorem IsEgyptianTwoSol.pos_z {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) : 0 < z := h.2.2.2.1

theorem IsEgyptianTwoSol.eq {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) :
    a * y * z = b * (y + z) := h.2.2.2.2

/-- Solvability of `a / b = 1 / y + 1 / z` in positive natural numbers `y, z`. -/
@[expose]
def IsEgyptianTwo (a b : ℕ) : Prop := ∃ y z : ℕ, IsEgyptianTwoSol a b y z

theorem isEgyptianTwo_def (a b : ℕ) :
    IsEgyptianTwo a b = (∃ y z : ℕ, IsEgyptianTwoSol a b y z) := propext Iff.rfl

@[grind =]
theorem isEgyptianTwo_iff {a b : ℕ} :
    IsEgyptianTwo a b ↔ ∃ y z : ℕ, IsEgyptianTwoSol a b y z := Iff.rfl

theorem IsEgyptianTwoSol.isEgyptianTwo {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) :
    IsEgyptianTwo a b := ⟨y, z, h⟩

theorem IsEgyptianTwo.pos_left {a b : ℕ} : IsEgyptianTwo a b → 0 < a := fun ⟨_, _, h⟩ ↦ h.pos_left

theorem IsEgyptianTwo.pos_right {a b : ℕ} : IsEgyptianTwo a b → 0 < b :=
  fun ⟨_, _, h⟩ ↦ h.pos_right

/-- Symmetry of order-two Egyptian fraction solutions in `(y, z)`. -/
theorem IsEgyptianTwoSol.symm {a b y z : ℕ} (h : IsEgyptianTwoSol a b y z) :
    IsEgyptianTwoSol a b z y :=
  ⟨h.pos_left, h.pos_right, h.pos_z, h.pos_y, by
    calc a * z * y = a * y * z := by ring
      _ = b * (y + z) := h.eq
      _ = b * (z + y) := by ring⟩

/-- Swapping `y` and `z` preserves `PaperLib.Nat.IsEgyptianTwoSol`. -/
theorem isEgyptianTwoSol_comm {a b y z : ℕ} :
    IsEgyptianTwoSol a b y z ↔ IsEgyptianTwoSol a b z y :=
  ⟨IsEgyptianTwoSol.symm, IsEgyptianTwoSol.symm⟩

/-- Simultaneous positive scaling of `(a, b)` leaves order-two solutions unchanged. -/
theorem isEgyptianTwoSol_mul_left_iff {m a b y z : ℕ} (hm : 0 < m) :
    IsEgyptianTwoSol (m * a) (m * b) y z ↔ IsEgyptianTwoSol a b y z := by
  rw [isEgyptianTwoSol_iff, isEgyptianTwoSol_iff]
  refine ⟨fun ⟨hma, hmb, hy, hz, heq⟩ ↦ ?_, fun ⟨ha, hb, hy, hz, heq⟩ ↦ ?_⟩
  · refine ⟨Nat.pos_of_mul_pos_left hma, Nat.pos_of_mul_pos_left hmb, hy, hz, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left hm (by
      calc m * (a * y * z) = m * a * y * z := by ring
        _ = m * b * (y + z) := heq
        _ = m * (b * (y + z)) := by ring)
  · refine ⟨Nat.mul_pos hm ha, Nat.mul_pos hm hb, hy, hz, ?_⟩
    calc m * a * y * z = m * (a * y * z) := by ring
      _ = m * (b * (y + z)) := by rw [heq]
      _ = m * b * (y + z) := by ring

/-- Scaling the denominators `(b, y, z)` by `m > 0` preserves `PaperLib.Nat.IsEgyptianTwoSol`. -/
theorem IsEgyptianTwoSol.mul_denom {a b y z : ℕ} (m : ℕ) (hm : 0 < m)
    (h : IsEgyptianTwoSol a b y z) : IsEgyptianTwoSol a (m * b) (m * y) (m * z) :=
  ⟨h.pos_left, Nat.mul_pos hm h.pos_right, Nat.mul_pos hm h.pos_y, Nat.mul_pos hm h.pos_z, by
    calc a * (m * y) * (m * z) = m * m * (a * y * z) := by ring
      _ = m * m * (b * (y + z)) := by rw [h.eq]
      _ = m * b * (m * y + m * z) := by ring⟩

/-- Equivalence of `PaperLib.Nat.IsEgyptianTwoSol` with the cleared equation over `ℤ`. -/
theorem isEgyptianTwoSol_iff_int {a b y z : ℕ} :
    IsEgyptianTwoSol a b y z ↔
      0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ (a : ℤ) * y * z = b * (y + z) := by
  rw [isEgyptianTwoSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  norm_cast

/-- Equivalence of `PaperLib.Nat.IsEgyptianTwoSol` with `a / b = 1 / y + 1 / z` in any field `K`
of characteristic zero, guarded by positivity of `a, b, y, z`. -/
theorem isEgyptianTwoSol_iff_field (K : Type*) [Field K] [CharZero K] {a b y z : ℕ} :
    IsEgyptianTwoSol a b y z ↔
      0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ (a : K) / b = 1 / y + 1 / z := by
  rw [isEgyptianTwoSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hb ↦
    and_congr_right fun hy ↦ and_congr_right fun hz ↦ ?_
  have hb0 : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hy0 : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz0 : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hbyz : (b : K) * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hy0) hz0
  have lhs_eq : (a : K) / b * ((b : K) * y * z) = (a : K) * y * z := by field_simp
  have rhs_eq : (1 / (y : K) + 1 / z) * ((b : K) * y * z) = b * (y + z) := by field_simp; ring
  refine ⟨fun heq ↦ mul_right_cancel₀ hbyz ?_, fun heq ↦ ?_⟩
  · rw [lhs_eq, rhs_eq]; exact_mod_cast heq
  · have hK := congrArg (· * ((b : K) * y * z)) heq
    rw [lhs_eq, rhs_eq] at hK; exact_mod_cast hK

/-- Equivalence of `PaperLib.Nat.IsEgyptianTwoSol` with `a / b = 1 / y + 1 / z` over `ℚ`. -/
theorem isEgyptianTwoSol_iff_rat {a b y z : ℕ} :
    IsEgyptianTwoSol a b y z ↔
      0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ (a : ℚ) / b = 1 / y + 1 / z :=
  isEgyptianTwoSol_iff_field ℚ

/-- Totalized-division guard witness in order two: `(a, b, y, z) = (1, 1, 1, 0)` satisfies
`(1 : ℚ) / 1 = 1 / 1 + 1 / 0` via `1 / 0 = 0`, yet does not satisfy
`PaperLib.Nat.IsEgyptianTwoSol`. -/
theorem not_isEgyptianTwoSol_one_one_one_zero_and_rat_eq :
    ¬ IsEgyptianTwoSol 1 1 1 0 ∧ (1 : ℚ) / 1 = 1 / 1 + 1 / 0 :=
  ⟨fun h ↦ by have := h.pos_z; omega, by norm_num⟩

/-- **Divisor-sum criterion for order-two Egyptian fractions**: for `a > 0` and `b > 0`, the
equation `a / b = 1 / y + 1 / z` is solvable in `y, z > 0` if and only if there exist divisors
`u ∣ b` and `v ∣ b` such that `a ∣ u + v`. -/
theorem isEgyptianTwo_iff_exists_dvd_add_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsEgyptianTwo a b ↔ ∃ u v : ℕ, u ∣ b ∧ v ∣ b ∧ a ∣ u + v := by
  constructor
  · rintro ⟨y, z, -, -, hy, hz, heq⟩
    set g := y.gcd z
    have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
    set y₀ := y / g
    set z₀ := z / g
    have hy_eq : g * y₀ = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)
    have hz_eq : g * z₀ = z := Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)
    have hy₀ : 0 < y₀ := Nat.pos_of_mul_pos_left (hy_eq.symm ▸ hy)
    have hz₀ : 0 < z₀ := Nat.pos_of_mul_pos_left (hz_eq.symm ▸ hz)
    have hcop : y₀.Coprime z₀ := Nat.coprime_div_gcd_div_gcd hg
    have heq0 : a * g * (y₀ * z₀) = b * (y₀ + z₀) :=
      Nat.eq_of_mul_eq_mul_left hg (by
        calc g * (a * g * (y₀ * z₀)) = a * (g * y₀) * (g * z₀) := by ring
          _ = b * (g * y₀ + g * z₀) := by rw [hy_eq, hz_eq, heq]
          _ = g * (b * (y₀ + z₀)) := by ring)
    have hcop_prod : (y₀ * z₀).Coprime (y₀ + z₀) :=
      (Nat.coprime_self_add_right.mpr hcop).mul_left
        (by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm)
    rcases hcop_prod.dvd_of_dvd_mul_right ⟨a * g, by rw [← heq0]; ring⟩ with ⟨w, hw⟩
    have hag : a * g = w * (y₀ + z₀) :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy₀ hz₀) (by
        calc y₀ * z₀ * (a * g) = a * g * (y₀ * z₀) := by ring
          _ = y₀ * z₀ * w * (y₀ + z₀) := by rw [heq0, hw]
          _ = y₀ * z₀ * (w * (y₀ + z₀)) := by ring)
    exact ⟨w * y₀, w * z₀, ⟨z₀, by rw [hw]; ring⟩, ⟨y₀, by rw [hw]; ring⟩,
      ⟨g, by rw [← mul_add, ← hag]⟩⟩
  · rintro ⟨u, v, ⟨u', hu⟩, ⟨v', hv⟩, ⟨k, hk⟩⟩
    have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hb)
    have hu'_pos : 0 < u' := Nat.pos_of_mul_pos_left (hu ▸ hb)
    have hv'_pos : 0 < v' := Nat.pos_of_mul_pos_left (hv ▸ hb)
    have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.add_pos_left hu_pos v)
    refine ⟨k * u', k * v', ha, hb, Nat.mul_pos hk_pos hu'_pos, Nat.mul_pos hk_pos hv'_pos, ?_⟩
    calc a * (k * u') * (k * v') = k * (a * k * u' * v') := by ring
      _ = k * ((u + v) * u' * v') := by rw [← hk]
      _ = k * (u * u' * v' + v * v' * u') := by ring
      _ = k * (b * v' + b * u') := by rw [← hu, ← hv]
      _ = b * (k * u' + k * v') := by ring

/-! ### 2. Unordered Erdős–Straus Solutions and General Type I / Type II Definitions -/

/-- An unordered triple `(x, y, z)` of positive natural numbers is an **Erdős–Straus solution**
for `n` if `n, x, y, z > 0` and `4 * x * y * z = n * (x * y + x * z + y * z)`, corresponding
to `4 / n = 1 / x + 1 / y + 1 / z` without imposing `x ≤ y ≤ z`. -/
@[expose]
def IsErdosStrausSol (n x y z : ℕ) : Prop :=
  0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

theorem isErdosStrausSol_def (n x y z : ℕ) :
    IsErdosStrausSol n x y z =
      (0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)) :=
  propext Iff.rfl

@[grind =]
theorem isErdosStrausSol_iff {n x y z : ℕ} :
    IsErdosStrausSol n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + x * z + y * z) := Iff.rfl

theorem IsErdosStrausSol.pos_n {n x y z : ℕ} (h : IsErdosStrausSol n x y z) : 0 < n := h.1

theorem IsErdosStrausSol.pos_x {n x y z : ℕ} (h : IsErdosStrausSol n x y z) : 0 < x := h.2.1

theorem IsErdosStrausSol.pos_y {n x y z : ℕ} (h : IsErdosStrausSol n x y z) : 0 < y := h.2.2.1

theorem IsErdosStrausSol.pos_z {n x y z : ℕ} (h : IsErdosStrausSol n x y z) : 0 < z := h.2.2.2.1

theorem IsErdosStrausSol.eq {n x y z : ℕ} (h : IsErdosStrausSol n x y z) :
    4 * x * y * z = n * (x * y + x * z + y * z) := h.2.2.2.2

/-- Every sorted `PaperLib.Nat.IsErdosStrausSolution n x y z` forgets its ordering to
`IsErdosStrausSol`. -/
theorem IsErdosStrausSolution.isErdosStrausSol {n x y z : ℕ}
    (h : IsErdosStrausSolution n x y z) : IsErdosStrausSol n x y z :=
  ⟨h.pos_left, h.pos_fst, h.pos_snd, h.pos_thd, by rw [h.eq_mul]; ring⟩

/-- On sorted triples `x ≤ y ≤ z`, `IsErdosStrausSol` and `IsErdosStrausSolution` coincide. -/
theorem isErdosStrausSol_iff_isErdosStrausSolution {n x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    IsErdosStrausSol n x y z ↔ IsErdosStrausSolution n x y z :=
  ⟨fun h ↦ ⟨h.pos_x, hxy, hyz, by rw [h.eq]; ring⟩,
    IsErdosStrausSolution.isErdosStrausSol⟩

/-- Every unordered `IsErdosStrausSol n x y z` witnesses
`PaperLib.Nat.HasThreeTermEgyptianRep 4 n`. -/
theorem IsErdosStrausSol.hasThreeTermEgyptianRep {n x y z : ℕ}
    (h : IsErdosStrausSol n x y z) : HasThreeTermEgyptianRep 4 n :=
  ⟨h.pos_n, x, y, z, h.pos_x, h.pos_y, h.pos_z, by rw [h.eq]; ring⟩

/-- Equivalence between `PaperLib.Nat.HasThreeTermEgyptianRep 4 n` and existence of an unordered
`IsErdosStrausSol n x y z`. -/
theorem hasThreeTermEgyptianRep_four_iff {n : ℕ} :
    HasThreeTermEgyptianRep 4 n ↔ ∃ x y z : ℕ, IsErdosStrausSol n x y z := by
  rw [hasThreeTermEgyptianRep_four_iff_exists_isErdosStrausSolution]
  exact ⟨fun ⟨x, y, z, h⟩ ↦ ⟨x, y, z, h.isErdosStrausSol⟩,
    fun ⟨_, _, _, h⟩ ↦
      hasThreeTermEgyptianRep_four_iff_exists_isErdosStrausSolution.mp
        h.hasThreeTermEgyptianRep⟩

/-- A **Type I Erdős–Straus solution** `(x, y, z)` for `a` satisfies `IsErdosStrausSol a x y z`
together with `a.gcd x = 1`, `a.gcd y = 1`, and `a.gcd z = a`. -/
@[expose]
def IsErdosStrausTypeISol (a x y z : ℕ) : Prop :=
  IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = 1 ∧ a.gcd z = a

theorem isErdosStrausTypeISol_def (a x y z : ℕ) :
    IsErdosStrausTypeISol a x y z =
      (IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = 1 ∧ a.gcd z = a) := propext Iff.rfl

@[grind =]
theorem isErdosStrausTypeISol_iff {a x y z : ℕ} :
    IsErdosStrausTypeISol a x y z ↔
      IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = 1 ∧ a.gcd z = a := Iff.rfl

theorem IsErdosStrausTypeISol.sol {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    IsErdosStrausSol a x y z := h.1

theorem IsErdosStrausTypeISol.gcd_x {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    a.gcd x = 1 := h.2.1

theorem IsErdosStrausTypeISol.gcd_y {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    a.gcd y = 1 := h.2.2.1

theorem IsErdosStrausTypeISol.gcd_z {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    a.gcd z = a := h.2.2.2

theorem IsErdosStrausTypeISol.dvd_z {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    a ∣ z := Nat.gcd_eq_left_iff_dvd.mp h.gcd_z

/-- A **Type II Erdős–Straus solution** `(x, y, z)` for `a` satisfies `IsErdosStrausSol a x y z`
together with `a.gcd x = 1`, `a.gcd y = a`, and `a.gcd z = a`. -/
@[expose]
def IsErdosStrausTypeIISol (a x y z : ℕ) : Prop :=
  IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = a ∧ a.gcd z = a

theorem isErdosStrausTypeIISol_def (a x y z : ℕ) :
    IsErdosStrausTypeIISol a x y z =
      (IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = a ∧ a.gcd z = a) := propext Iff.rfl

@[grind =]
theorem isErdosStrausTypeIISol_iff {a x y z : ℕ} :
    IsErdosStrausTypeIISol a x y z ↔
      IsErdosStrausSol a x y z ∧ a.gcd x = 1 ∧ a.gcd y = a ∧ a.gcd z = a := Iff.rfl

theorem IsErdosStrausTypeIISol.sol {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    IsErdosStrausSol a x y z := h.1

theorem IsErdosStrausTypeIISol.gcd_x {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    a.gcd x = 1 := h.2.1

theorem IsErdosStrausTypeIISol.gcd_y {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    a.gcd y = a := h.2.2.1

theorem IsErdosStrausTypeIISol.gcd_z {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    a.gcd z = a := h.2.2.2

theorem IsErdosStrausTypeIISol.dvd_y {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    a ∣ y := Nat.gcd_eq_left_iff_dvd.mp h.gcd_y

theorem IsErdosStrausTypeIISol.dvd_z {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    a ∣ z := Nat.gcd_eq_left_iff_dvd.mp h.gcd_z

/-- Existence of a sorted Type I Erdős–Straus solution `x ≤ y ≤ z` for `a`. -/
@[expose]
def HasErdosStrausTypeI (a : ℕ) : Prop :=
  ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeISol a x y z

theorem hasErdosStrausTypeI_def (a : ℕ) :
    HasErdosStrausTypeI a = (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeISol a x y z) :=
  propext Iff.rfl

@[grind =]
theorem hasErdosStrausTypeI_iff {a : ℕ} :
    HasErdosStrausTypeI a ↔ ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeISol a x y z := Iff.rfl

theorem HasErdosStrausTypeI.hasThreeTermEgyptianRep {a : ℕ} :
    HasErdosStrausTypeI a → HasThreeTermEgyptianRep 4 a :=
  fun ⟨_, _, _, _, _, h⟩ ↦ h.sol.hasThreeTermEgyptianRep

/-- Existence of a sorted Type II Erdős–Straus solution `x ≤ y ≤ z` for `a`. -/
@[expose]
def HasErdosStrausTypeII (a : ℕ) : Prop :=
  ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeIISol a x y z

theorem hasErdosStrausTypeII_def (a : ℕ) :
    HasErdosStrausTypeII a = (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeIISol a x y z) :=
  propext Iff.rfl

@[grind =]
theorem hasErdosStrausTypeII_iff {a : ℕ} :
    HasErdosStrausTypeII a ↔ ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausTypeIISol a x y z := Iff.rfl

theorem HasErdosStrausTypeII.hasThreeTermEgyptianRep {a : ℕ} :
    HasErdosStrausTypeII a → HasThreeTermEgyptianRep 4 a :=
  fun ⟨_, _, _, _, _, h⟩ ↦ h.sol.hasThreeTermEgyptianRep

/-- For a prime `p` and sorted triple `x ≤ y ≤ z`, `IsErdosStrausTypeISol p x y z` coincides
with `IsErdosStrausSolution.IsTypeI p x y z`. -/
theorem isErdosStrausTypeISol_iff_isTypeI_of_prime {p x y z : ℕ} (hp : p.Prime)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    IsErdosStrausTypeISol p x y z ↔ IsErdosStrausSolution.IsTypeI p x y z := by
  rw [isErdosStrausTypeISol_iff, IsErdosStrausSolution.isTypeI_iff,
    isErdosStrausSol_iff_isErdosStrausSolution hxy hyz]
  refine ⟨fun ⟨hsol, _, hgy, _⟩ ↦ ⟨hsol, fun hpy ↦ ?_⟩, fun ⟨hsol, hny⟩ ↦ ?_⟩
  · have h := Nat.gcd_eq_left hpy
    rw [hgy] at h
    exact hp.ne_one h.symm
  · exact ⟨hsol, hp.coprime_iff_not_dvd.mpr (hsol.not_dvd_fst hp),
      hp.coprime_iff_not_dvd.mpr hny, Nat.gcd_eq_left (hsol.dvd_thd hp)⟩

/-- For a prime `p` and sorted triple `x ≤ y ≤ z`, `IsErdosStrausTypeIISol p x y z` coincides
with `IsErdosStrausSolution.IsTypeII p x y z`. -/
theorem isErdosStrausTypeIISol_iff_isTypeII_of_prime {p x y z : ℕ} (hp : p.Prime)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    IsErdosStrausTypeIISol p x y z ↔ IsErdosStrausSolution.IsTypeII p x y z := by
  rw [isErdosStrausTypeIISol_iff, IsErdosStrausSolution.isTypeII_iff,
    isErdosStrausSol_iff_isErdosStrausSolution hxy hyz]
  refine ⟨fun ⟨hsol, _, hgy, _⟩ ↦ ⟨hsol, Nat.gcd_eq_left_iff_dvd.mp hgy⟩,
    fun ⟨hsol, hpy⟩ ↦ ⟨hsol, hp.coprime_iff_not_dvd.mpr (hsol.not_dvd_fst hp),
      Nat.gcd_eq_left hpy, Nat.gcd_eq_left (hsol.dvd_thd hp)⟩⟩

/-! ### 3. Algebraic Equivalences, Permutations, Sorting, and Scaling -/

/-- Equivalence of `PaperLib.Nat.IsErdosStrausSol` with the cleared equation over `ℤ`. -/
theorem isErdosStrausSol_iff_int {n x y z : ℕ} :
    IsErdosStrausSol n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * (x : ℤ) * y * z = n * (x * y + x * z + y * z) := by
  rw [isErdosStrausSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  norm_cast

/-- Equivalence of `PaperLib.Nat.IsErdosStrausSol` with `4 / n = 1 / x + 1 / y + 1 / z` in any
field `K` of characteristic zero, guarded by positivity of `n, x, y, z`. -/
theorem isErdosStrausSol_iff_field (K : Type*) [Field K] [CharZero K] {n x y z : ℕ} :
    IsErdosStrausSol n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : K) / n = 1 / x + 1 / y + 1 / z := by
  rw [isErdosStrausSol_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun hx ↦
    and_congr_right fun hy ↦ and_congr_right fun hz ↦ ?_
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx0 : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz0 : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hprod : (n : K) * x * y * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hx0) hy0) hz0
  have lhs_eq : (4 : K) / n * ((n : K) * x * y * z) = 4 * (x : K) * y * z := by field_simp
  have rhs_eq :
      (1 / (x : K) + 1 / y + 1 / z) * ((n : K) * x * y * z) = n * (x * y + x * z + y * z) := by
    field_simp; ring
  refine ⟨fun heq ↦ mul_right_cancel₀ hprod ?_, fun heq ↦ ?_⟩
  · rw [lhs_eq, rhs_eq]; exact_mod_cast heq
  · have hK := congrArg (· * ((n : K) * x * y * z)) heq
    rw [lhs_eq, rhs_eq] at hK; exact_mod_cast hK

/-- Equivalence of `PaperLib.Nat.IsErdosStrausSol` with `4 / n = 1 / x + 1 / y + 1 / z` over
`ℚ`. -/
theorem isErdosStrausSol_iff_rat {n x y z : ℕ} :
    IsErdosStrausSol n x y z ↔
      0 < n ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z :=
  isErdosStrausSol_iff_field ℚ

/-- Totalized-division guard witness in order three: `(2, 1, 1, 0)` satisfies
`(4 : ℚ) / 2 = 1 / 1 + 1 / 1 + 1 / 0` via `1 / 0 = 0`, yet violates
`PaperLib.Nat.IsErdosStrausSol`. -/
theorem not_isErdosStrausSol_two_one_one_zero_and_rat_eq :
    ¬ IsErdosStrausSol 2 1 1 0 ∧ (4 : ℚ) / 2 = 1 / 1 + 1 / 1 + 1 / 0 :=
  ⟨fun h ↦ by have := h.pos_z; omega, by norm_num⟩

/-- Transposition of `(x, y)` preserves `PaperLib.Nat.IsErdosStrausSol`. -/
theorem IsErdosStrausSol.swap_xy {n x y z : ℕ} (h : IsErdosStrausSol n x y z) :
    IsErdosStrausSol n y x z :=
  ⟨h.pos_n, h.pos_y, h.pos_x, h.pos_z, by
    calc 4 * y * x * z = 4 * x * y * z := by ring
      _ = n * (x * y + x * z + y * z) := h.eq
      _ = n * (y * x + y * z + x * z) := by ring⟩

/-- Transposition of `(y, z)` preserves `PaperLib.Nat.IsErdosStrausSol`. -/
theorem IsErdosStrausSol.swap_yz {n x y z : ℕ} (h : IsErdosStrausSol n x y z) :
    IsErdosStrausSol n x z y :=
  ⟨h.pos_n, h.pos_x, h.pos_z, h.pos_y, by
    calc 4 * x * z * y = 4 * x * y * z := by ring
      _ = n * (x * y + x * z + y * z) := h.eq
      _ = n * (x * z + x * y + z * y) := by ring⟩

/-- Transposition of `(x, z)` preserves `PaperLib.Nat.IsErdosStrausSol`. -/
theorem IsErdosStrausSol.swap_xz {n x y z : ℕ} (h : IsErdosStrausSol n x y z) :
    IsErdosStrausSol n z y x :=
  ⟨h.pos_n, h.pos_z, h.pos_y, h.pos_x, by
    calc 4 * z * y * x = 4 * x * y * z := by ring
      _ = n * (x * y + x * z + y * z) := h.eq
      _ = n * (z * y + z * x + y * x) := by ring⟩

/-- Every Erdős–Straus solution `(x, y, z)` for `n` can be permuted into nondecreasing order
`x' ≤ y' ≤ z'`. -/
theorem IsErdosStrausSol.exists_sorted {n x y z : ℕ} (h : IsErdosStrausSol n x y z) :
    ∃ x' y' z' : ℕ, x' ≤ y' ∧ y' ≤ z' ∧ IsErdosStrausSol n x' y' z' := by
  have h1 : ∃ a b : ℕ, a ≤ b ∧ IsErdosStrausSol n a b z :=
    (le_total x y).elim (fun hxy ↦ ⟨x, y, hxy, h⟩) (fun hyx ↦ ⟨y, x, hyx, h.swap_xy⟩)
  rcases h1 with ⟨a, b, hab, habz⟩
  rcases le_total b z with hbz | hzb
  · exact ⟨a, b, z, hab, hbz, habz⟩
  · exact (le_total a z).elim (fun haz ↦ ⟨a, z, b, haz, hzb, habz.swap_yz⟩)
      (fun hza ↦ ⟨z, a, b, hza, hab, habz.swap_yz.swap_xy⟩)

/-- Characterization of `PaperLib.Nat.HasThreeTermEgyptianRep 4 n` via sorted
`IsErdosStrausSol`. -/
theorem hasThreeTermEgyptianRep_four_iff_exists_sorted {n : ℕ} :
    HasThreeTermEgyptianRep 4 n ↔
      ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ IsErdosStrausSol n x y z := by
  rw [hasThreeTermEgyptianRep_four_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h.exists_sorted, fun ⟨x, y, z, _, _, h⟩ ↦ ⟨x, y, z, h⟩⟩

/-- Zero admits no Erdős–Straus solution triple. -/
theorem not_isErdosStrausSol_zero (x y z : ℕ) : ¬ IsErdosStrausSol 0 x y z :=
  fun h ↦ Nat.lt_irrefl 0 h.pos_n

/-- One admits no Erdős–Straus solution triple since `1 / x + 1 / y + 1 / z ≤ 3 < 4`. -/
theorem not_isErdosStrausSol_one (x y z : ℕ) : ¬ IsErdosStrausSol 1 x y z := by
  rintro ⟨-, hx, hy, hz, heq⟩
  have hxyz : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have h1 : x * y ≤ x * y * z := Nat.le_mul_of_pos_right _ hz
  have h2 : x * z ≤ x * y * z := by
    simpa [Nat.mul_right_comm] using Nat.le_mul_of_pos_right (x * z) hy
  have h3 : y * z ≤ x * y * z := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.le_mul_of_pos_left (y * z) hx
  have h4 : 4 * (x * y * z) = x * y + x * z + y * z := by
    calc 4 * (x * y * z) = 4 * x * y * z := by ring
      _ = 1 * (x * y + x * z + y * z) := heq
      _ = x * y + x * z + y * z := by ring
  omega

/-- Any `n` admitting an Erdős–Straus solution satisfies `2 ≤ n`. -/
theorem IsErdosStrausSol.two_le {n x y z : ℕ} (h : IsErdosStrausSol n x y z) : 2 ≤ n := by
  have hn := h.pos_n
  rcases eq_or_ne n 1 with rfl | hn1
  · exact (not_isErdosStrausSol_one x y z h).elim
  · omega

/-- Positive scaling of `(n, x, y, z)` by `m > 0` preserves `PaperLib.Nat.IsErdosStrausSol`. -/
theorem IsErdosStrausSol.mul_left {m n x y z : ℕ} (hm : 0 < m) (h : IsErdosStrausSol n x y z) :
    IsErdosStrausSol (m * n) (m * x) (m * y) (m * z) :=
  ⟨Nat.mul_pos hm h.pos_n, Nat.mul_pos hm h.pos_x, Nat.mul_pos hm h.pos_y,
    Nat.mul_pos hm h.pos_z, by
      calc 4 * (m * x) * (m * y) * (m * z) = m * m * m * (4 * x * y * z) := by ring
        _ = m * m * m * (n * (x * y + x * z + y * z)) := by rw [h.eq]
        _ = m * n * (m * x * (m * y) + m * x * (m * z) + m * y * (m * z)) := by ring⟩

end PaperLib.Nat
