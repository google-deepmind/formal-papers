module

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Three-Term Egyptian Fractions and Mordell's Congruence Theorem

This module develops the arithmetic foundations for three-term Egyptian fraction decompositions
$$\frac{a}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z} \qquad (x, y, z \in \mathbb{N}^*).$$
To exclude totalized-division artifacts such as $n = 0$ or $z = 0$ (via `1 / 0 = 0`), the canonical
predicate `PaperLib.Nat.HasThreeTermEgyptianRep` is defined in cleared positive natural-number
arithmetic: $0 < n$ and $\exists\, x, y, z > 0,\; a x y z = n (y z + x z + x y)$.

The module connects `PaperLib.Nat.HasThreeTermEgyptianRep 4 n` with the ordered Erdős–Straus
predicate `PaperLib.Nat.IsErdosStrausSolution` and canonical `PaperLib.Nat.ErdosStrausConjecture`
from `PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic`, records the canonical open conjectures
`PaperLib.Nat.SierpinskiConjecture` and `PaperLib.Nat.SchinzelEgyptianConjecture`, proves prime and
modular reduction equivalences, establishes Mordell's congruence theorem modulo $840$ via twelve
explicit algebraic identities covering every residue outside
$\{1, 121, 169, 289, 361, 529\} \pmod{840}$, and provides sharp bounds, impossibilities, and
totalized-division guard witnesses.

## Main declarations

- `PaperLib.Nat.HasThreeTermEgyptianRep`, `PaperLib.Nat.hasThreeTermEgyptianRep_def`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_iff_nat`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_iff_field`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_iff_rat`, `PaperLib.Nat.hasThreeTermEgyptianRep_of_eq`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_of_rat`: canonical predicate and equivalences across
  $\mathbb{N}$, $\mathbb{Q}$, and characteristic-zero fields.
- `PaperLib.Nat.IsErdosStrausSolution.hasThreeTermEgyptianRep`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_iff_exists_isErdosStrausSolution`,
  `PaperLib.Nat.erdosStrausConjecture_iff_hasThreeTermEgyptianRep`,
  `PaperLib.Nat.erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep`: equivalence between
  ordered Erdős–Straus solutions and `PaperLib.Nat.HasThreeTermEgyptianRep 4 n`.
- `PaperLib.Nat.HasThreeTermEgyptianRep.pos_left`,
  `PaperLib.Nat.HasThreeTermEgyptianRep.pos_right`,
  `PaperLib.Nat.HasThreeTermEgyptianRep.mul_right`,
  `PaperLib.Nat.HasThreeTermEgyptianRep.mul_dvd`, `PaperLib.Nat.hasThreeTermEgyptianRep_mul_iff`,
  `PaperLib.Nat.HasThreeTermEgyptianRep.le_three_mul`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_of_three_mul_lt`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_eight_three`: positivity, scaling, divisor
  monotonicity, and upper bounds.
- `PaperLib.Nat.hasThreeTermEgyptianRep_one_left`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_two_left`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_three_left`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_of_sub_two_dvd`: unconditional families and the trivial
  divisibility criterion $(a - 2) \mid n$.
- `PaperLib.Nat.SierpinskiConjecture`, `PaperLib.Nat.SchinzelEgyptianConjecture`,
  `PaperLib.Nat.sierpinskiConjecture_iff_prime`: canonical open conjectures (stated as `Prop`
  predicates) and prime-denominator reduction.
- `PaperLib.Nat.mordellExceptionsMod840`, `PaperLib.Nat.mem_mordellExceptionsMod840`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_of_mod_840`,
  `PaperLib.Nat.erdosStrausConjecture_iff_prime_mod_840`: Mordell's congruence theorem modulo $840$
  and the resulting six-class prime reduction.
- Positive, sharpness, negative, and totalized-division guard witnesses:
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_two`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_three`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_121`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_four_one`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_five_one`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_seven_two`,
  `PaperLib.Nat.not_hasThreeTermEgyptianRep_four_zero_and_rat_eq`,
  `PaperLib.Nat.rat_four_two_eq_with_zero_denom`.

## References

* Philemon Urbain Mballa, *Partial Resolution of the Erdös-Straus, Sierpinski, and Generalized
  Erdös-Straus Conjectures Using New Analytical Formulas*, arXiv:2502.20935 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Three-term Egyptian fraction representations and equivalences -/

/-- A pair `(a, n)` admits a **three-term Egyptian fraction representation** if `0 < n` and there
exist positive natural numbers `x, y, z` such that `a * x * y * z = n * (y * z + x * z + x * y)`,
equivalently `a / n = 1 / x + 1 / y + 1 / z` in any characteristic-zero field. -/
@[expose]
def HasThreeTermEgyptianRep (a n : ℕ) : Prop :=
  0 < n ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    a * x * y * z = n * (y * z + x * z + x * y)

/-- Definitional equality for `PaperLib.Nat.HasThreeTermEgyptianRep`. -/
theorem hasThreeTermEgyptianRep_def (a n : ℕ) :
    HasThreeTermEgyptianRep a n =
      (0 < n ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        a * x * y * z = n * (y * z + x * z + x * y)) :=
  rfl

/-- Natural-number unfolding equivalence for `PaperLib.Nat.HasThreeTermEgyptianRep`. -/
theorem hasThreeTermEgyptianRep_iff_nat {a n : ℕ} :
    HasThreeTermEgyptianRep a n ↔
      0 < n ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        a * x * y * z = n * (y * z + x * z + x * y) :=
  Iff.rfl

/-- Equivalence between `PaperLib.Nat.HasThreeTermEgyptianRep a n` and the unit-fraction identity
`a / n = 1 / x + 1 / y + 1 / z` in any field `K` of characteristic zero, guarded by positivity
of `n, x, y, z`. -/
theorem hasThreeTermEgyptianRep_iff_field (K : Type*) [Field K] [CharZero K] {a n : ℕ} :
    HasThreeTermEgyptianRep a n ↔
      0 < n ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (a : K) / (n : K) = 1 / (x : K) + 1 / (y : K) + 1 / (z : K) := by
  rw [hasThreeTermEgyptianRep_iff_nat]
  refine and_congr_right fun hn ↦ exists_congr fun x ↦ exists_congr fun y ↦
    exists_congr fun z ↦ and_congr_right fun hx ↦ and_congr_right fun hy ↦
      and_congr_right fun hz ↦ ?_
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hxK : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hyK : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hzK : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  constructor
  · intro h
    have hK :
        (a : K) * (x : K) * (y : K) * (z : K) =
          (n : K) * ((y : K) * (z : K) + (x : K) * (z : K) + (x : K) * (y : K)) := by
      exact_mod_cast h
    field_simp
    linear_combination hK
  · intro h
    have hK :
        (a : K) * (x : K) * (y : K) * (z : K) =
          (n : K) * ((y : K) * (z : K) + (x : K) * (z : K) + (x : K) * (y : K)) := by
      have h' := h
      field_simp at h'
      linear_combination h'
    exact_mod_cast hK

/-- Rational-number characterization of `PaperLib.Nat.HasThreeTermEgyptianRep a n`. -/
theorem hasThreeTermEgyptianRep_iff_rat {a n : ℕ} :
    HasThreeTermEgyptianRep a n ↔
      0 < n ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (a : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) :=
  hasThreeTermEgyptianRep_iff_field ℚ

/-- Constructor for `PaperLib.Nat.HasThreeTermEgyptianRep` from cleared positive witnesses. -/
theorem hasThreeTermEgyptianRep_of_eq {a n : ℕ} (x y z : ℕ) (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (heq : a * x * y * z = n * (y * z + x * z + x * y)) :
    HasThreeTermEgyptianRep a n :=
  ⟨hn, x, y, z, hx, hy, hz, heq⟩

/-- Constructor for `PaperLib.Nat.HasThreeTermEgyptianRep` from positive witnesses satisfying the
rational fraction identity `(a : ℚ) / n = 1 / x + 1 / y + 1 / z`. -/
theorem hasThreeTermEgyptianRep_of_rat {a n : ℕ} (x y z : ℕ) (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z)
    (heq : (a : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    HasThreeTermEgyptianRep a n :=
  hasThreeTermEgyptianRep_iff_rat.mpr ⟨hn, x, y, z, hx, hy, hz, heq⟩

@[simp]
theorem not_hasThreeTermEgyptianRep_zero_right (a : ℕ) : ¬ HasThreeTermEgyptianRep a 0 := by
  intro h
  exact Nat.lt_irrefl 0 h.1

@[simp]
theorem not_hasThreeTermEgyptianRep_zero_left (n : ℕ) : ¬ HasThreeTermEgyptianRep 0 n := by
  rintro ⟨hn, x, y, z, hx, hy, hz, heq⟩
  have hpos : 0 < n * (y * z + x * z + x * y) := by positivity
  simp only [zero_mul] at heq
  omega

/-- Any pair admitting a three-term Egyptian representation has positive numerator. -/
theorem HasThreeTermEgyptianRep.pos_left {a n : ℕ} (h : HasThreeTermEgyptianRep a n) : 0 < a := by
  by_contra ha
  have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
  subst ha0
  exact not_hasThreeTermEgyptianRep_zero_left n h

/-- Any pair admitting a three-term Egyptian representation has positive denominator. -/
theorem HasThreeTermEgyptianRep.pos_right {a n : ℕ} (h : HasThreeTermEgyptianRep a n) : 0 < n :=
  h.1

/-! ### Structural properties, bounds, and unconditional cases -/

/-- Scaling the denominator preserves three-term Egyptian fraction representability. -/
theorem HasThreeTermEgyptianRep.mul_right {a n k : ℕ} (hk : 0 < k)
    (h : HasThreeTermEgyptianRep a n) : HasThreeTermEgyptianRep a (k * n) := by
  rcases h with ⟨hn, x, y, z, hx, hy, hz, heq⟩
  refine ⟨Nat.mul_pos hk hn, k * x, k * y, k * z,
    Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  have heqZ : (a : ℤ) * x * y * z = n * (y * z + x * z + x * y) := by exact_mod_cast heq
  zify
  linear_combination (k : ℤ) ^ 3 * heqZ

/-- Divisor monotonicity: if `m ∣ n` with `0 < n` and `a / m` is representable, then so is
`a / n`. -/
theorem HasThreeTermEgyptianRep.mul_dvd {a m n : ℕ} (hd : m ∣ n) (hn : 0 < n)
    (h : HasThreeTermEgyptianRep a m) : HasThreeTermEgyptianRep a n := by
  rcases hd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn
  rw [Nat.mul_comm]
  exact h.mul_right hk

/-- Simultaneous positive scaling of numerator and denominator preserves representability. -/
theorem hasThreeTermEgyptianRep_mul_iff {a n k : ℕ} (hk : 0 < k) :
    HasThreeTermEgyptianRep (k * a) (k * n) ↔ HasThreeTermEgyptianRep a n := by
  rw [hasThreeTermEgyptianRep_iff_rat, hasThreeTermEgyptianRep_iff_rat]
  refine and_congr ⟨fun hkn ↦ Nat.pos_of_mul_pos_left hkn, fun hn ↦ Nat.mul_pos hk hn⟩ ?_
  refine exists_congr fun x ↦ exists_congr fun y ↦ exists_congr fun z ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  rw [mul_div_mul_left _ _ hkQ]

/-- Upper bound: any representable fraction `a / n` satisfies `a ≤ 3 * n`. -/
theorem HasThreeTermEgyptianRep.le_three_mul {a n : ℕ} (h : HasThreeTermEgyptianRep a n) :
    a ≤ 3 * n := by
  rcases h with ⟨_, x, y, z, hx, hy, hz, heq⟩
  have hyz : y * z ≤ x * y * z := by
    calc
      y * z = 1 * (y * z) := (one_mul _).symm
      _ ≤ x * (y * z) := Nat.mul_le_mul_right _ hx
      _ = x * y * z := (mul_assoc _ _ _).symm
  have hxz : x * z ≤ x * y * z := by
    calc
      x * z = y * (x * z) / y := (Nat.mul_div_right _ hy).symm
      _ ≤ y * (x * z) / 1 := Nat.div_le_div_left hy (by decide)
      _ = x * y * z := by rw [Nat.div_one]; ring
  have hxy : x * y ≤ x * y * z := Nat.le_mul_of_pos_right (x * y) hz
  have hprod_pos : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hmul : a * (x * y * z) ≤ (3 * n) * (x * y * z) := by
    calc
      a * (x * y * z) = a * x * y * z := by ring
      _ = n * (y * z + x * z + x * y) := heq
      _ ≤ n * (x * y * z + x * y * z + x * y * z) := by nlinarith
      _ = (3 * n) * (x * y * z) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

/-- Whenever `3 * n < a`, `a / n` admits no three-term Egyptian representation. -/
theorem not_hasThreeTermEgyptianRep_of_three_mul_lt {a n : ℕ} (h : 3 * n < a) :
    ¬ HasThreeTermEgyptianRep a n :=
  fun rep ↦ absurd rep.le_three_mul (Nat.not_le.mpr h)

/-- Even with `8 / 3 < 3`, the fraction `8 / 3` admits no three-term Egyptian fraction
decomposition. -/
theorem not_hasThreeTermEgyptianRep_eight_three : ¬ HasThreeTermEgyptianRep 8 3 := by
  rintro ⟨_, x, y, z, hx, hy, hz, heq⟩
  suffices h : ∀ u v w : ℕ, 0 < u → u ≤ v → v ≤ w →
      8 * u * v * w ≠ 3 * (v * w + u * w + u * v) by
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact h x y z hx hxy hyz heq
      · rcases le_total x z with hxz | hzx
        · exact h x z y hx hxz hzy (by linear_combination heq)
        · exact h z x y hz hzx hxy (by linear_combination heq)
    · rcases le_total x z with hxz | hzx
      · exact h y x z hy hyx hxz (by linear_combination heq)
      · rcases le_total y z with hyz | hzy
        · exact h y z x hy hyz hzx (by linear_combination heq)
        · exact h z y x hz hzy hyx (by linear_combination heq)
  intro u v w hu huv hvw h8
  rcases Nat.lt_trichotomy u 2 with hu2 | rfl | hu2
  · have hu1 : u = 1 := by omega
    subst hu1
    rcases Nat.lt_trichotomy v 2 with hv2 | rfl | hv2
    · have hv1 : v = 1 := by omega
      subst hv1
      omega
    · omega
    · have h3w : 3 * w ≤ v * w := Nat.mul_le_mul_right w hv2
      have h5 : 8 * (v * w) = 3 * (v * w) + 3 * w + 3 * v := by
        linarith [show 8 * (v * w) = 8 * 1 * v * w by ring, h8]
      omega
  · have : 3 * (v * w + 2 * w + 2 * v) ≤ 9 * (v * w) := by nlinarith
    have : 8 * 2 * v * w = 16 * (v * w) := by ring
    have hvw_pos : 0 < v * w := Nat.mul_pos (by omega) (by omega)
    omega
  · have : 3 * (v * w + u * w + u * v) ≤ 9 * (v * w) := by nlinarith
    have : 24 * (v * w) ≤ 8 * u * v * w := by
      have : 3 * (v * w) ≤ u * (v * w) := Nat.mul_le_mul_right (v * w) hu2
      nlinarith
    have hvw_pos : 0 < v * w := Nat.mul_pos (by omega) (by omega)
    omega

/-- Every unit fraction `1 / n` (`n > 0`) decomposes into three unit fractions:
`1 / n = 1 / (2 * n) + 1 / (3 * n) + 1 / (6 * n)`. -/
theorem hasThreeTermEgyptianRep_one_left {n : ℕ} (hn : 0 < n) :
    HasThreeTermEgyptianRep 1 n := by
  refine hasThreeTermEgyptianRep_of_eq (2 * n) (3 * n) (6 * n) hn
    (by omega) (by omega) (by omega) ?_
  ring

/-- Every fraction `2 / n` (`n > 0`) decomposes into three unit fractions:
`2 / n = 1 / n + 1 / (2 * n) + 1 / (2 * n)`. -/
theorem hasThreeTermEgyptianRep_two_left {n : ℕ} (hn : 0 < n) :
    HasThreeTermEgyptianRep 2 n := by
  refine hasThreeTermEgyptianRep_of_eq n (2 * n) (2 * n) hn hn (by omega) (by omega) ?_
  ring

/-- Every fraction `3 / n` (`n > 0`) decomposes into three unit fractions:
`3 / n = 1 / n + 1 / n + 1 / n`. -/
theorem hasThreeTermEgyptianRep_three_left {n : ℕ} (hn : 0 < n) :
    HasThreeTermEgyptianRep 3 n := by
  refine hasThreeTermEgyptianRep_of_eq n n n hn hn hn hn ?_
  ring

/-- Trivial divisibility criterion: for `3 ≤ a` and `0 < n`, if `(a - 2) ∣ n`, then
`a / n = 1 / (n / (a - 2)) + 1 / n + 1 / n` holds. -/
theorem hasThreeTermEgyptianRep_of_sub_two_dvd {a n : ℕ} (ha : 3 ≤ a) (hn : 0 < n)
    (hd : (a - 2) ∣ n) : HasThreeTermEgyptianRep a n := by
  have ha2_pos : 0 < a - 2 := by omega
  have hle : a - 2 ≤ n := Nat.le_of_dvd hn hd
  have hx_pos : 0 < n / (a - 2) := Nat.div_pos hle ha2_pos
  have hmul : (a - 2) * (n / (a - 2)) = n := Nat.mul_div_cancel' hd
  refine hasThreeTermEgyptianRep_of_eq (n / (a - 2)) n n hn hx_pos hn hn ?_
  zify [show 2 ≤ a by omega] at hmul ⊢
  nlinarith

/-! ### Equivalence with ordered Erdős–Straus solutions and open conjectures -/

/-- An ordered Erdős–Straus solution `(x, y, z)` for `n` witnesses `HasThreeTermEgyptianRep 4 n`. -/
theorem IsErdosStrausSolution.hasThreeTermEgyptianRep {n x y z : ℕ}
    (h : PaperLib.Nat.IsErdosStrausSolution n x y z) : HasThreeTermEgyptianRep 4 n :=
  ⟨h.pos_left, x, y, z, h.pos_fst, h.pos_snd, h.pos_thd, h.eq_mul⟩

/-- Equivalence between unordered `HasThreeTermEgyptianRep 4 n` and existence of an ordered
`PaperLib.Nat.IsErdosStrausSolution n x y z`. -/
theorem hasThreeTermEgyptianRep_four_iff_exists_isErdosStrausSolution {n : ℕ} :
    HasThreeTermEgyptianRep 4 n ↔ ∃ x y z : ℕ, PaperLib.Nat.IsErdosStrausSolution n x y z := by
  constructor
  · rintro ⟨_, x, y, z, hx, hy, hz, heq⟩
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact ⟨x, y, z, hx, hxy, hyz, heq⟩
      · rcases le_total x z with hxz | hzx
        · exact ⟨x, z, y, hx, hxz, hzy, by linear_combination heq⟩
        · exact ⟨z, x, y, hz, hzx, hxy, by linear_combination heq⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨y, x, z, hy, hyx, hxz, by linear_combination heq⟩
      · rcases le_total y z with hyz | hzy
        · exact ⟨y, z, x, hy, hyz, hzx, by linear_combination heq⟩
        · exact ⟨z, y, x, hz, hzy, hyx, by linear_combination heq⟩
  · rintro ⟨x, y, z, h⟩
    exact IsErdosStrausSolution.hasThreeTermEgyptianRep h

/-- Characterization of `PaperLib.Nat.ErdosStrausConjecture` in terms of
`PaperLib.Nat.HasThreeTermEgyptianRep 4 n`. -/
theorem erdosStrausConjecture_iff_hasThreeTermEgyptianRep :
    PaperLib.Nat.ErdosStrausConjecture ↔ ∀ n : ℕ, 2 ≤ n → HasThreeTermEgyptianRep 4 n := by
  rw [PaperLib.Nat.erdosStrausConjecture_iff]
  exact forall₂_congr fun _ _ ↦ hasThreeTermEgyptianRep_four_iff_exists_isErdosStrausSolution.symm

/-- Prime-denominator reduction of `PaperLib.Nat.ErdosStrausConjecture` in terms of
`PaperLib.Nat.HasThreeTermEgyptianRep 4 p`. -/
theorem erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep :
    PaperLib.Nat.ErdosStrausConjecture ↔ ∀ p : ℕ, p.Prime → HasThreeTermEgyptianRep 4 p := by
  rw [erdosStrausConjecture_iff_hasThreeTermEgyptianRep]
  constructor
  · intro h p hp
    exact h p hp.two_le
  · intro h n hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact (h p hp).mul_dvd hpn (by omega)

/-- The **Sierpiński conjecture**: for every integer `n ≥ 2`, `5 / n` can be written as a sum of
three positive unit fractions `1 / x + 1 / y + 1 / z`.

Formulated under standard Lean axioms following W. Sierpiński (1956), *Sur les décompositions de
nombres rationnels en fractions primaires*, Mathesis 65 (1956), 16–32. -/
@[expose]
def SierpinskiConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → HasThreeTermEgyptianRep 5 n

/-- Definitional equality for `PaperLib.Nat.SierpinskiConjecture`. -/
theorem sierpinskiConjecture_def :
    SierpinskiConjecture = (∀ n : ℕ, 2 ≤ n → HasThreeTermEgyptianRep 5 n) :=
  rfl

/-- Equivalence unfolding `PaperLib.Nat.SierpinskiConjecture`. -/
theorem sierpinskiConjecture_iff :
    SierpinskiConjecture ↔ ∀ n : ℕ, 2 ≤ n → HasThreeTermEgyptianRep 5 n :=
  Iff.rfl

/-- The **Schinzel–Sierpiński generalized Egyptian fraction conjecture**: for every integer `a ≥ 4`,
there exists a threshold `N₀` such that for all `n ≥ N₀`, `a / n` can be written as a sum of three
positive unit fractions `1 / x + 1 / y + 1 / z`.

Formulated under standard Lean axioms following A. Schinzel (1956), *Sur quelques propriétés des
nombres `3 / n` et `4 / n`*, Mathesis 65 (1956), 219–222 (the threshold `N₀` is necessary since,
for instance, `¬ HasThreeTermEgyptianRep 7 2` and `¬ HasThreeTermEgyptianRep 8 3`). -/
@[expose]
def SchinzelEgyptianConjecture : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → HasThreeTermEgyptianRep a n

/-- Definitional equality for `PaperLib.Nat.SchinzelEgyptianConjecture`. -/
theorem schinzelEgyptianConjecture_def :
    SchinzelEgyptianConjecture =
      (∀ a : ℕ, 4 ≤ a → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → HasThreeTermEgyptianRep a n) :=
  rfl

/-- Equivalence unfolding `PaperLib.Nat.SchinzelEgyptianConjecture`. -/
theorem schinzelEgyptianConjecture_iff :
    SchinzelEgyptianConjecture ↔
      ∀ a : ℕ, 4 ≤ a → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → HasThreeTermEgyptianRep a n :=
  Iff.rfl

/-- Reduction to prime denominators: `PaperLib.Nat.SierpinskiConjecture` holds if and only if
`HasThreeTermEgyptianRep 5 p` holds for every prime `p`. -/
theorem sierpinskiConjecture_iff_prime :
    SierpinskiConjecture ↔ ∀ p : ℕ, p.Prime → HasThreeTermEgyptianRep 5 p := by
  constructor
  · intro h p hp
    exact h p hp.two_le
  · intro h n hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact (h p hp).mul_dvd hpn (by omega)

/-! ### Mordell's congruence theorem modulo 840 -/

/-- The six quadratic-residue exceptional classes modulo `840` in Mordell's congruence criterion:
`{1, 11², 13², 17², 19², 23²} = {1, 121, 169, 289, 361, 529}`. -/
@[expose]
def mordellExceptionsMod840 : Finset ℕ :=
  {1, 121, 169, 289, 361, 529}

/-- Definitional equality for `PaperLib.Nat.mordellExceptionsMod840`. -/
theorem mordellExceptionsMod840_def :
    mordellExceptionsMod840 = ({1, 121, 169, 289, 361, 529} : Finset ℕ) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.mordellExceptionsMod840`. -/
@[simp, grind =]
theorem mem_mordellExceptionsMod840 {r : ℕ} :
    r ∈ mordellExceptionsMod840 ↔
      r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by
  simp [mordellExceptionsMod840_def]

private lemma rep4_of_even {n : ℕ} (hn : 2 ≤ n) (h : n % 2 = 0) :
    HasThreeTermEgyptianRep 4 n :=
  hasThreeTermEgyptianRep_of_sub_two_dvd (by omega) (by omega)
    (Nat.dvd_of_mod_eq_zero (by simpa using h))

private lemma rep4_of_mod_4_eq_3 {n : ℕ} (h : n % 4 = 3) : HasThreeTermEgyptianRep 4 n := by
  set u := (n + 1) / 4
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 4 * u - 1 := by omega
  refine hasThreeTermEgyptianRep_of_eq u (2 * u * n) (2 * u * n) (by omega) hu
    (Nat.mul_pos (Nat.mul_pos (by decide) hu) (by omega))
    (Nat.mul_pos (Nat.mul_pos (by decide) hu) (by omega)) ?_
  zify
  rw [hn_eq]
  ring

private lemma rep4_of_mod_3_eq_0 {n : ℕ} (hn : 2 ≤ n) (h : n % 3 = 0) :
    HasThreeTermEgyptianRep 4 n := by
  set u := n / 3
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : n = 3 * u := by omega
  refine hasThreeTermEgyptianRep_of_eq u (6 * u) (6 * u) (by omega) hu
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by decide) hu) ?_
  rw [hn_eq]
  ring

private lemma rep4_of_mod_3_eq_2 {n : ℕ} (h : n % 3 = 2) : HasThreeTermEgyptianRep 4 n := by
  set u := (n - 2) / 3
  have hn_eq : n = 3 * u + 2 := by omega
  refine hasThreeTermEgyptianRep_of_eq (u + 1) n ((u + 1) * n) (by omega) (by omega) (by omega)
    (Nat.mul_pos (by omega) (by omega)) ?_
  rw [hn_eq]
  ring

private lemma rep4_of_mod_8_eq_5 {n : ℕ} (h : n % 8 = 5) : HasThreeTermEgyptianRep 4 n := by
  set u := (n - 5) / 8
  have hn_eq : n = 8 * u + 5 := by omega
  refine hasThreeTermEgyptianRep_of_eq (2 * u + 2) ((u + 1) * n) (2 * (u + 1) * n) (by omega)
    (by omega) (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) ?_
  rw [hn_eq]
  ring

private lemma rep4_of_mod_5_eq_0 {n : ℕ} (hn : 2 ≤ n) (h : n % 5 = 0) :
    HasThreeTermEgyptianRep 4 n := by
  set u := n / 5
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : n = 5 * u := by omega
  refine hasThreeTermEgyptianRep_of_eq (2 * u) (4 * u) (20 * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by decide) hu) ?_
  rw [hn_eq]
  ring

private lemma rep4_of_mod_7_eq_0 {n : ℕ} (hn : 2 ≤ n) (h : n % 7 = 0) :
    HasThreeTermEgyptianRep 4 n := by
  set u := n / 7
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : n = 7 * u := by omega
  refine hasThreeTermEgyptianRep_of_eq (2 * u) (28 * u) (28 * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by decide) hu) ?_
  rw [hn_eq]
  ring

private lemma rep4_of_mod_24_1_mod_5_2 {n : ℕ} (h24 : n % 24 = 1) (h5 : n % 5 = 2) :
    HasThreeTermEgyptianRep 4 n := by
  set u := (n + 3) / 20
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 20 * u - 3 := by omega
  refine hasThreeTermEgyptianRep_of_eq (5 * u) (2 * n * u) (10 * n * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu)
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu) ?_
  zify
  rw [hn_eq]
  ring

private lemma rep4_of_mod_24_1_mod_5_3 {n : ℕ} (h24 : n % 24 = 1) (h5 : n % 5 = 3) :
    HasThreeTermEgyptianRep 4 n := by
  set u := (n + 7) / 40
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 40 * u - 7 := by omega
  refine hasThreeTermEgyptianRep_of_eq (10 * u) (2 * n * u) (5 * n * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu)
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu) ?_
  zify
  rw [hn_eq]
  ring

private lemma rep4_of_mod_24_1_mod_7_3 {n : ℕ} (h24 : n % 24 = 1) (h7 : n % 7 = 3) :
    HasThreeTermEgyptianRep 4 n := by
  set u := (n + 11) / 84
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 84 * u - 11 := by omega
  refine hasThreeTermEgyptianRep_of_eq (21 * u) (2 * n * u) (42 * n * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu)
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu) ?_
  zify
  rw [hn_eq]
  ring

private lemma rep4_of_mod_24_1_mod_7_5 {n : ℕ} (h24 : n % 24 = 1) (h7 : n % 7 = 5) :
    HasThreeTermEgyptianRep 4 n := by
  set u := (n + 23) / 168
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 168 * u - 23 := by omega
  refine hasThreeTermEgyptianRep_of_eq (42 * u) (2 * n * u) (21 * n * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu)
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu) ?_
  zify
  rw [hn_eq]
  ring

private lemma rep4_of_mod_24_1_mod_7_6 {n : ℕ} (h24 : n % 24 = 1) (h7 : n % 7 = 6) :
    HasThreeTermEgyptianRep 4 n := by
  set u := (n + 15) / 56
  have hu : 1 ≤ u := Nat.div_pos (by omega) (by decide)
  have hn_eq : (n : ℤ) = 56 * u - 15 := by omega
  refine hasThreeTermEgyptianRep_of_eq (14 * u) (n * u) (14 * n * u) (by omega)
    (Nat.mul_pos (by decide) hu) (Nat.mul_pos (by omega) hu)
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu) ?_
  zify
  rw [hn_eq]
  ring

private lemma mod_840_mem_exceptions_of_residues {r : ℕ} (hr : r < 840) (h24 : r % 24 = 1)
    (h5 : r % 5 = 1 ∨ r % 5 = 4) (h7 : r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) :
    r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by
  have hk : r / 24 < 35 := by omega
  have hr_eq : r = 24 * (r / 24) + 1 := by omega
  have hall : ∀ j : Fin 35,
      ((24 * j.val + 1) % 5 = 1 ∨ (24 * j.val + 1) % 5 = 4) →
      ((24 * j.val + 1) % 7 = 1 ∨ (24 * j.val + 1) % 7 = 2 ∨ (24 * j.val + 1) % 7 = 4) →
      24 * j.val + 1 = 1 ∨ 24 * j.val + 1 = 121 ∨ 24 * j.val + 1 = 169 ∨
      24 * j.val + 1 = 289 ∨ 24 * j.val + 1 = 361 ∨ 24 * j.val + 1 = 529 := by
    decide
  have hres := hall ⟨r / 24, hk⟩ (by simpa [← hr_eq] using h5) (by simpa [← hr_eq] using h7)
  simpa [← hr_eq] using hres

private lemma mod_24_eq_one_of_cases {n : ℕ} (h2 : n % 2 ≠ 0) (h4 : n % 4 ≠ 3)
    (h30 : n % 3 ≠ 0) (h32 : n % 3 ≠ 2) (h85 : n % 8 ≠ 5) : n % 24 = 1 := by
  omega

private lemma mod_5_cases {n : ℕ} (h0 : n % 5 ≠ 0) (h2 : n % 5 ≠ 2) (h3 : n % 5 ≠ 3) :
    n % 5 = 1 ∨ n % 5 = 4 := by
  omega

private lemma mod_7_cases {n : ℕ} (h0 : n % 7 ≠ 0) (h3 : n % 7 ≠ 3) (h5 : n % 7 ≠ 5)
    (h6 : n % 7 ≠ 6) : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  omega

/-- **Mordell's congruence theorem modulo 840**: for every `n ≥ 2` whose residue modulo `840` is
outside `{1, 121, 169, 289, 361, 529}`, `4 / n` admits a three-term Egyptian fraction
representation. -/
theorem hasThreeTermEgyptianRep_four_of_mod_840 {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 840 ∉ mordellExceptionsMod840) : HasThreeTermEgyptianRep 4 n := by
  by_cases h2 : n % 2 = 0
  · exact rep4_of_even hn h2
  by_cases h4 : n % 4 = 3
  · exact rep4_of_mod_4_eq_3 h4
  by_cases h30 : n % 3 = 0
  · exact rep4_of_mod_3_eq_0 hn h30
  by_cases h32 : n % 3 = 2
  · exact rep4_of_mod_3_eq_2 h32
  by_cases h85 : n % 8 = 5
  · exact rep4_of_mod_8_eq_5 h85
  have h24 : n % 24 = 1 := mod_24_eq_one_of_cases h2 h4 h30 h32 h85
  by_cases h50 : n % 5 = 0
  · exact rep4_of_mod_5_eq_0 hn h50
  by_cases h52 : n % 5 = 2
  · exact rep4_of_mod_24_1_mod_5_2 h24 h52
  by_cases h53 : n % 5 = 3
  · exact rep4_of_mod_24_1_mod_5_3 h24 h53
  have hn5 : n % 5 = 1 ∨ n % 5 = 4 := mod_5_cases h50 h52 h53
  by_cases h70 : n % 7 = 0
  · exact rep4_of_mod_7_eq_0 hn h70
  by_cases h73 : n % 7 = 3
  · exact rep4_of_mod_24_1_mod_7_3 h24 h73
  by_cases h75 : n % 7 = 5
  · exact rep4_of_mod_24_1_mod_7_5 h24 h75
  by_cases h76 : n % 7 = 6
  · exact rep4_of_mod_24_1_mod_7_6 h24 h76
  have hn7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := mod_7_cases h70 h73 h75 h76
  exfalso
  rw [mem_mordellExceptionsMod840] at hmod
  have hr24 : (n % 840) % 24 = 1 := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 840)]
  have hr5 : (n % 840) % 5 = 1 ∨ (n % 840) % 5 = 4 := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840)]
  have hr7 : (n % 840) % 7 = 1 ∨ (n % 840) % 7 = 2 ∨ (n % 840) % 7 = 4 := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840)]
  exact hmod (mod_840_mem_exceptions_of_residues (Nat.mod_lt n (by decide)) hr24 hr5 hr7)

/-- Prime reduction modulo `840`: `PaperLib.Nat.ErdosStrausConjecture` holds if and only if
`HasThreeTermEgyptianRep 4 p` holds for every prime `p` with `p % 840 ∈ mordellExceptionsMod840`. -/
theorem erdosStrausConjecture_iff_prime_mod_840 :
    PaperLib.Nat.ErdosStrausConjecture ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ mordellExceptionsMod840 → HasThreeTermEgyptianRep 4 p := by
  rw [erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep]
  constructor
  · intro h p hp _
    exact h p hp
  · intro h p hp
    by_cases hmod : p % 840 ∈ mordellExceptionsMod840
    · exact h p hp hmod
    · exact hasThreeTermEgyptianRep_four_of_mod_840 hp.two_le hmod

/-! ### Positive, sharpness, negative, and totalized-division guard witnesses -/

/-- Positive witness: `4 / 2 = 1 / 1 + 1 / 2 + 1 / 2`. -/
theorem hasThreeTermEgyptianRep_four_two : HasThreeTermEgyptianRep 4 2 :=
  hasThreeTermEgyptianRep_of_eq 1 2 2 (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `4 / 3 = 1 / 2 + 1 / 2 + 1 / 3`. -/
theorem hasThreeTermEgyptianRep_four_three : HasThreeTermEgyptianRep 4 3 :=
  hasThreeTermEgyptianRep_of_eq 2 2 3 (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness in `PaperLib.Nat.mordellExceptionsMod840`:
`121 % 840 ∈ mordellExceptionsMod840` and `4 / 121 = 1 / 33 + 1 / 726 + 1 / 726`. -/
theorem hasThreeTermEgyptianRep_four_121 :
    121 % 840 ∈ mordellExceptionsMod840 ∧ HasThreeTermEgyptianRep 4 121 :=
  ⟨by simp,
    hasThreeTermEgyptianRep_of_eq 33 726 726 (by omega) (by omega) (by omega) (by omega)
      (by norm_num)⟩

/-- Sharpness witness for `2 ≤ n` in `PaperLib.Nat.ErdosStrausConjecture`:
`¬ HasThreeTermEgyptianRep 4 1`. -/
theorem not_hasThreeTermEgyptianRep_four_one : ¬ HasThreeTermEgyptianRep 4 1 :=
  not_hasThreeTermEgyptianRep_of_three_mul_lt (by omega)

/-- Sharpness witness for `2 ≤ n` in `PaperLib.Nat.SierpinskiConjecture`:
`¬ HasThreeTermEgyptianRep 5 1`. -/
theorem not_hasThreeTermEgyptianRep_five_one : ¬ HasThreeTermEgyptianRep 5 1 :=
  not_hasThreeTermEgyptianRep_of_three_mul_lt (by omega)

/-- Negative witness illustrating the threshold necessity in
`PaperLib.Nat.SchinzelEgyptianConjecture`: `¬ HasThreeTermEgyptianRep 7 2`. -/
theorem not_hasThreeTermEgyptianRep_seven_two : ¬ HasThreeTermEgyptianRep 7 2 :=
  not_hasThreeTermEgyptianRep_of_three_mul_lt (by omega)

/-- Totalized-division guard witness: in `ℚ`, `4 / 0 = 1 / 0 + 1 / 0 + 1 / 0` holds via
`x / 0 = 0`, whereas `¬ HasThreeTermEgyptianRep 4 0`. -/
theorem not_hasThreeTermEgyptianRep_four_zero_and_rat_eq :
    ¬ HasThreeTermEgyptianRep 4 0 ∧
      (4 : ℚ) / (0 : ℚ) = 1 / (0 : ℚ) + 1 / (0 : ℚ) + 1 / (0 : ℚ) :=
  ⟨not_hasThreeTermEgyptianRep_zero_right 4, by norm_num⟩

/-- Degenerate-denominator guard witness: in `ℚ`, `4 / 2 = 1 / 1 + 1 / 1 + 1 / 0` holds via
`1 / 0 = 0`, demonstrating why `HasThreeTermEgyptianRep` explicitly requires `0 < x`, `0 < y`,
and `0 < z`. -/
theorem rat_four_two_eq_with_zero_denom :
    (4 : ℚ) / (2 : ℚ) = 1 / (1 : ℚ) + 1 / (1 : ℚ) + 1 / (0 : ℚ) := by
  norm_num

end PaperLib.Nat
