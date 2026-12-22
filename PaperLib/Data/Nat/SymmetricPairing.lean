/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Sym2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quarter-Square Symmetric Pairing on Natural and Positive Numbers

Standard pairing functions such as `Nat.pair`, `Nat.cantorPair`, and `Nat.boustrophedonPair` break
coordinate symmetry. Ordering pairs modulo transposition (`Sym2 ℕ`, canonically represented by
`{p : ℕ × ℕ // p.2 ≤ p.1}`) along successive antidiagonals `x + y = d` in increasing order of
`min x y` yields the **quarter-square symmetric pairing**
`Nat.symmPair m n = ⌊(m + n + 1)² / 4⌋ + min m n`, equivalently
`((m + n + 1)² - (m + n + 1) % 2) / 4 + min m n`, together with its positive-integer shift
`PNat.symmPair m n = ⌊(m + n - 1)² / 4⌋ + min m n` on `ℕ+ × ℕ+`.

All definitions and theorems in this module are proved under standard Lean axioms.

## Main definitions

* `Nat.quarterSq`: the quarter-square sequence `⌊k² / 4⌋`.
* `Nat.symmPair`: the quarter-square symmetric pairing on `ℕ × ℕ`.
* `Nat.symmDiag`, `Nat.symmUnpair`: square-root diagonal index and ordered unpairing
  `ℕ → {p : ℕ × ℕ // p.2 ≤ p.1}`.
* `Nat.symmOrderedEquiv`, `Nat.symmPairEquiv`: explicit bijections
  `{p : ℕ × ℕ // p.2 ≤ p.1} ≃ ℕ` and `Sym2 ℕ ≃ ℕ`.
* `PNat.symmPair`, `PNat.symmUnpair`, `PNat.symmOrderedEquiv`, `PNat.symmPairEquiv`: shifted
  positive-integer symmetric pairing `Sym2 ℕ+ ≃ ℕ+`.
* `Equiv.symmEquivOfEquiv`: functorial transfer of `Sym2 α ≃ α` across any equivalence `α ≃ ℕ`.

## Main results

* `Nat.four_dvd_sq_sub_mod`, `Nat.quarterSq_eq_sub_mod`, `Nat.quarterSq_succ_sub_quarterSq`:
  exact divisibility `4 ∣ k² - k % 2`, parity-residue representation, and block width
  `⌊(k + 1) / 2⌋`.
* `Nat.cast_symmPair_rat`, `Nat.symmPair_comm`: exact rational cast without truncation ambiguity
  and coordinate symmetry.
* `Nat.quarterSq_succ_le_iff_le_symmDiag`, `Nat.symmDiag_symmPair`, `Nat.symmUnpair_symmPair`,
  `Nat.symmPair_symmUnpair`: Galois equivalence, diagonal recovery, and two-sided inverse laws.
* `Nat.symmPair_eq_iff`, `Nat.image_symmPair_antidiagonal`, `Nat.symmPair_lt_symmPair_iff`:
  collision characterization by `Sym2 ℕ`, antidiagonal interval images, and
  antidiagonal-lexicographic order isomorphism.
* `PNat.coe_symmPair`, `PNat.cast_symmPair_rat`, `PNat.symmPair_eq_iff`,
  `PNat.symmPair_lt_symmPair_iff`, `Equiv.symmEquivOfEquiv_mk`: positive-integer shift laws
  and countable transfer evaluation.

## References

* John S. Lew and Arnold L. Rosenberg, *Polynomial indexing of integer lattice-points I. General
  concepts and quadratic polynomials*, Journal of Number Theory (1978),
  doi:10.1016/0022-314x(78)90035-5.
* Herbert B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN 978-0-12-238440-0.
* Robert I. Soare, *Recursively Enumerable Sets and Degrees*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-662-02460-7.
* Ronald L. Graham, Donald E. Knuth, and Oren Patashnik, *Concrete Mathematics: A Foundation for
  Computer Science*, 2nd ed., Addison-Wesley, 1994, ISBN 978-0-201-55802-9.
* Jianrui Xie, *On Symmetric Invertible Binary Pairing Functions*, arXiv:2105.10752 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open Function

/-! ### Quarter-square arithmetic and symmetric pairing on `ℕ` -/

/-- The quarter-square number `⌊k² / 4⌋` on `ℕ`. -/
@[expose, pp_nodot]
def quarterSq (k : ℕ) : ℕ :=
  k ^ 2 / 4

/-- Definitional formula for `Nat.quarterSq`. -/
theorem quarterSq_def (k : ℕ) : quarterSq k = k ^ 2 / 4 :=
  rfl

/-- `k² - k % 2` is always divisible by `4`. -/
theorem four_dvd_sq_sub_mod (k : ℕ) : 4 ∣ k ^ 2 - k % 2 := by
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmod : (q + q) % 2 = 0 := by omega
    rw [hmod, Nat.sub_zero]
    refine ⟨q ^ 2, ?_⟩
    ring
  · have hmod : (2 * q + 1) % 2 = 1 := by omega
    rw [hmod]
    refine ⟨q * (q + 1), ?_⟩
    have hsq : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    omega

/-- Quarter-square expressed via exact subtraction of the parity residue:
`quarterSq k = (k² - k % 2) / 4`. -/
theorem quarterSq_eq_sub_mod (k : ℕ) : quarterSq k = (k ^ 2 - k % 2) / 4 := by
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmod : (q + q) % 2 = 0 := by omega
    rw [quarterSq_def, hmod, Nat.sub_zero]
  · have hmod : (2 * q + 1) % 2 = 1 := by omega
    have hsq : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    rw [quarterSq_def, hmod]
    omega

/-- Multiplying `quarterSq k` by `4` clears the division: `4 * quarterSq k = k² - k % 2`. -/
theorem four_mul_quarterSq (k : ℕ) : 4 * quarterSq k = k ^ 2 - k % 2 := by
  rw [quarterSq_eq_sub_mod]
  exact Nat.mul_div_cancel' (four_dvd_sq_sub_mod k)

@[simp, grind =]
theorem quarterSq_zero : quarterSq 0 = 0 := by
  decide

@[simp, grind =]
theorem quarterSq_one : quarterSq 1 = 0 := by
  decide

/-- Evaluation of `quarterSq` at even argument `2 * t`. -/
@[simp]
theorem quarterSq_two_mul (t : ℕ) : quarterSq (2 * t) = t ^ 2 := by
  rw [quarterSq_def]
  have hsq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  rw [hsq]
  omega

/-- Evaluation of `quarterSq` at odd argument `2 * t + 1`. -/
@[simp]
theorem quarterSq_two_mul_add_one (t : ℕ) : quarterSq (2 * t + 1) = t * (t + 1) := by
  rw [quarterSq_def]
  have hsq : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [hsq]
  omega

/-- Successive difference of quarter-squares: `quarterSq (k + 1) - quarterSq k = (k + 1) / 2`. -/
theorem quarterSq_succ_sub_quarterSq (k : ℕ) :
    quarterSq (k + 1) - quarterSq k = (k + 1) / 2 := by
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega, quarterSq_two_mul, quarterSq_two_mul_add_one]
    have hmul : q * (q + 1) = q ^ 2 + q := by ring
    omega
  · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, quarterSq_two_mul,
      quarterSq_two_mul_add_one]
    have h1 : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    have h2 : q * (q + 1) = q ^ 2 + q := by ring
    omega

/-- Monotonicity of `quarterSq`. -/
theorem monotone_quarterSq : Monotone quarterSq := fun _ _ hab ↦
  Nat.div_le_div_right (Nat.pow_le_pow_left hab 2)

/-- `k ↦ quarterSq (k + 1)` is strictly monotone on `ℕ`. -/
theorem strictMono_quarterSq_succ : StrictMono (fun k ↦ quarterSq (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  apply Nat.lt_of_sub_pos
  rw [quarterSq_succ_sub_quarterSq (k + 1)]
  omega

/-- Quarter-square symmetric pairing function on `ℕ × ℕ`:
`symmPair m n = ⌊(m + n + 1)² / 4⌋ + min m n`. -/
@[expose, pp_nodot]
def symmPair (m n : ℕ) : ℕ :=
  quarterSq (m + n + 1) + min m n

/-- Definitional formula for `Nat.symmPair`. -/
theorem symmPair_def (m n : ℕ) : symmPair m n = quarterSq (m + n + 1) + min m n :=
  rfl

/-- `symmPair` expressed directly via `(m + n + 1)² / 4 + min m n`. -/
theorem symmPair_eq_sq_div_four (m n : ℕ) : symmPair m n = (m + n + 1) ^ 2 / 4 + min m n :=
  rfl

/-- `symmPair` expressed via exact subtraction of the parity residue:
`symmPair m n = ((m + n + 1)² - (m + n + 1) % 2) / 4 + min m n`. -/
theorem symmPair_eq_sub_mod (m n : ℕ) :
    symmPair m n = ((m + n + 1) ^ 2 - (m + n + 1) % 2) / 4 + min m n := by
  rw [symmPair_def, quarterSq_eq_sub_mod]

/-- Clearing division by `4` in `symmPair`:
`4 * symmPair m n = (m + n + 1)² - (m + n + 1) % 2 + 4 * min m n`. -/
theorem four_mul_symmPair (m n : ℕ) :
    4 * symmPair m n = (m + n + 1) ^ 2 - (m + n + 1) % 2 + 4 * min m n := by
  rw [symmPair_def, mul_add, four_mul_quarterSq]

/-- Exact rational formula for `Nat.symmPair`:
`(symmPair m n : ℚ) = (1 / 4) * ((m + n + 1)² - ((m + n + 1) % 2)) + min m n`. -/
theorem cast_symmPair_rat (m n : ℕ) :
    (symmPair m n : ℚ) =
      (1 / 4 : ℚ) * (((m : ℚ) + n + 1) ^ 2 - (((m + n + 1) % 2 : ℕ) : ℚ)) + min (m : ℚ) n := by
  have hmod_le : (m + n + 1) % 2 ≤ (m + n + 1) ^ 2 := by
    have hm : (m + n + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : 1 ≤ (m + n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hfour : (4 : ℚ) * (symmPair m n : ℚ) =
      (((m : ℚ) + n + 1) ^ 2 - (((m + n + 1) % 2 : ℕ) : ℚ)) + 4 * min (m : ℚ) n := by
    have hnat : ((4 * symmPair m n : ℕ) : ℚ) =
        (((m + n + 1) ^ 2 - (m + n + 1) % 2 + 4 * min m n : ℕ) : ℚ) := by
      exact_mod_cast four_mul_symmPair m n
    push_cast [hmod_le] at hnat
    rcases le_total m n with hmn | hmn
    · have hq : (m : ℚ) ≤ n := Nat.cast_le.mpr hmn
      simpa [min_eq_left hmn, min_eq_left hq] using hnat
    · have hq : (n : ℚ) ≤ m := Nat.cast_le.mpr hmn
      simpa [min_eq_right hmn, min_eq_right hq] using hnat
  linarith

/-- Symmetry of `Nat.symmPair`: `symmPair m n = symmPair n m`. -/
theorem symmPair_comm (m n : ℕ) : symmPair m n = symmPair n m := by
  simp only [symmPair_def, add_comm m n, min_comm m n]

/-- Base value `symmPair 0 0 = 0`. -/
@[simp, grind =]
theorem symmPair_zero_zero : symmPair 0 0 = 0 := by
  decide

/-- Diagonal index `symmDiag z` recovering `m + n` from `z = symmPair m n`:
equals `2 * ⌊√z⌋ - 1` when `z < ⌊√z⌋² + ⌊√z⌋`, and `2 * ⌊√z⌋` otherwise. -/
@[expose, pp_nodot]
def symmDiag (z : ℕ) : ℕ :=
  let t := Nat.sqrt z
  if z < t ^ 2 + t then 2 * t - 1 else 2 * t

/-- Definitional formula for `Nat.symmDiag`. -/
theorem symmDiag_def (z : ℕ) :
    symmDiag z = if z < (Nat.sqrt z) ^ 2 + Nat.sqrt z then 2 * Nat.sqrt z - 1 else 2 * Nat.sqrt z :=
  rfl

/-- Base value `symmDiag 0 = 0`. -/
@[simp, grind =]
theorem symmDiag_zero : symmDiag 0 = 0 := by
  decide

/-- Galois equivalence between quarter-squares and `Nat.symmDiag`:
`quarterSq (d + 1) ≤ z ↔ d ≤ symmDiag z`. -/
theorem quarterSq_succ_le_iff_le_symmDiag {d z : ℕ} :
    quarterSq (d + 1) ≤ z ↔ d ≤ symmDiag z := by
  have hgalois (d₀ : ℕ) (hq_le : quarterSq (d₀ + 1) ≤ z) (hq_gt : z < quarterSq (d₀ + 2)) :
      quarterSq (d + 1) ≤ z ↔ d ≤ d₀ := by
    refine ⟨fun hdz ↦ ?_, fun hdle ↦ (strictMono_quarterSq_succ.monotone hdle).trans hq_le⟩
    by_contra hdgt
    have hmono : quarterSq (d₀ + 2) ≤ quarterSq (d + 1) :=
      strictMono_quarterSq_succ.monotone (by omega)
    omega
  set t := Nat.sqrt z with ht
  have hlo : t ^ 2 ≤ z := Nat.sqrt_le' z
  have hhi : z < (t + 1) ^ 2 := Nat.lt_succ_sqrt' z
  rw [symmDiag_def, ← ht]
  split_ifs with hlt
  · have htpos : 1 ≤ t := by
      by_contra ht0
      have htzero : t = 0 := by omega
      rw [htzero] at hlt
      omega
    refine hgalois (2 * t - 1) ?_ ?_
    · rw [show (2 * t - 1) + 1 = 2 * t by omega, quarterSq_two_mul]
      exact hlo
    · rw [show (2 * t - 1) + 2 = 2 * t + 1 by omega, quarterSq_two_mul_add_one]
      have hmul : t * (t + 1) = t ^ 2 + t := by ring
      omega
  · refine hgalois (2 * t) ?_ ?_
    · rw [quarterSq_two_mul_add_one]
      have hmul : t * (t + 1) = t ^ 2 + t := by ring
      omega
    · rw [show 2 * t + 2 = 2 * (t + 1) by omega, quarterSq_two_mul]
      exact hhi

/-- Strict counterpart of `quarterSq_succ_le_iff_le_symmDiag`:
`z < quarterSq (d + 1) ↔ symmDiag z < d`. -/
theorem lt_quarterSq_succ_iff_symmDiag_lt {d z : ℕ} :
    z < quarterSq (d + 1) ↔ symmDiag z < d := by
  rw [← not_le, quarterSq_succ_le_iff_le_symmDiag, not_le]

/-- Monotonicity of `Nat.symmDiag`. -/
theorem monotone_symmDiag : Monotone symmDiag := by
  intro z₁ z₂ hz
  exact quarterSq_succ_le_iff_le_symmDiag.mp
    ((quarterSq_succ_le_iff_le_symmDiag.mpr le_rfl).trans hz)

/-- Lower quarter-square bound `quarterSq (symmDiag z + 1) ≤ z`. -/
theorem quarterSq_symmDiag_succ_le (z : ℕ) : quarterSq (symmDiag z + 1) ≤ z :=
  quarterSq_succ_le_iff_le_symmDiag.mpr le_rfl

/-- Strict upper quarter-square bound `z < quarterSq (symmDiag z + 2)`. -/
theorem lt_quarterSq_symmDiag_add_two (z : ℕ) : z < quarterSq (symmDiag z + 2) := by
  rw [show symmDiag z + 2 = (symmDiag z + 1) + 1 from rfl,
    lt_quarterSq_succ_iff_symmDiag_lt]
  exact lt_succ_self (symmDiag z)

/-- Unique characterization of `symmDiag z` by its enclosing consecutive quarter-squares. -/
theorem symmDiag_eq_iff {z d : ℕ} :
    symmDiag z = d ↔ quarterSq (d + 1) ≤ z ∧ z < quarterSq (d + 2) := by
  rw [show d + 2 = (d + 1) + 1 from rfl, quarterSq_succ_le_iff_le_symmDiag,
    lt_quarterSq_succ_iff_symmDiag_lt]
  omega

/-- Lower quarter-square bound `quarterSq (m + n + 1) ≤ symmPair m n`. -/
theorem quarterSq_add_succ_le_symmPair (m n : ℕ) : quarterSq (m + n + 1) ≤ symmPair m n :=
  Nat.le_add_right _ _

/-- Strict upper quarter-square bound `symmPair m n < quarterSq (m + n + 2)`. -/
theorem symmPair_lt_quarterSq_add_two (m n : ℕ) : symmPair m n < quarterSq (m + n + 2) := by
  have hdiff := quarterSq_succ_sub_quarterSq (m + n + 1)
  rw [show (m + n + 1) + 1 = m + n + 2 from rfl] at hdiff
  have hmin : min m n ≤ (m + n) / 2 := by omega
  have hle : quarterSq (m + n + 1) ≤ quarterSq (m + n + 2) :=
    monotone_quarterSq (Nat.le_succ _)
  rw [symmPair_def]
  calc
    quarterSq (m + n + 1) + min m n
        ≤ quarterSq (m + n + 1) + (m + n) / 2 := Nat.add_le_add_left hmin _
    _ < quarterSq (m + n + 1) + (quarterSq (m + n + 2) - quarterSq (m + n + 1)) := by
      rw [hdiff]
      omega
    _ = quarterSq (m + n + 2) := Nat.add_sub_of_le hle

/-- `symmDiag` recovers the coordinate sum `m + n` of `symmPair m n`. -/
@[simp, grind =]
theorem symmDiag_symmPair (m n : ℕ) : symmDiag (symmPair m n) = m + n :=
  symmDiag_eq_iff.mpr
    ⟨quarterSq_add_succ_le_symmPair m n, symmPair_lt_quarterSq_add_two m n⟩

/-- Ordered symmetric unpairing map `symmUnpair z = ⟨(d - r, r), ...⟩` with `r ≤ d - r`,
where `d = symmDiag z` and `r = z - quarterSq (d + 1)`. -/
@[expose, pp_nodot]
def symmUnpair (z : ℕ) : {p : ℕ × ℕ // p.2 ≤ p.1} :=
  let d := symmDiag z
  let r := z - quarterSq (d + 1)
  ⟨(d - r, r), by
    have hlo : quarterSq (d + 1) ≤ z := quarterSq_symmDiag_succ_le z
    have hhi : z < quarterSq (d + 2) := lt_quarterSq_symmDiag_add_two z
    have hdiff := quarterSq_succ_sub_quarterSq (d + 1)
    rw [show (d + 1) + 1 = d + 2 from rfl] at hdiff
    have hle : quarterSq (d + 1) ≤ quarterSq (d + 2) := monotone_quarterSq (Nat.le_succ _)
    omega⟩

/-- Definitional formula for `Nat.symmUnpair`. -/
theorem symmUnpair_def (z : ℕ) :
    (symmUnpair z).val =
      (symmDiag z - (z - quarterSq (symmDiag z + 1)), z - quarterSq (symmDiag z + 1)) :=
  rfl

/-- Base value `(symmUnpair 0).1 = (0, 0)`. -/
@[simp, grind =]
theorem symmUnpair_zero : (symmUnpair 0).val = (0, 0) := by
  decide

/-- The coordinates of `symmUnpair z` sum to `symmDiag z`. -/
@[simp, grind =]
theorem symmUnpair_fst_add_snd (z : ℕ) :
    (symmUnpair z).val.1 + (symmUnpair z).val.2 = symmDiag z := by
  have hle : z - quarterSq (symmDiag z + 1) ≤ symmDiag z := by
    have := (symmUnpair z).property
    change z - quarterSq (symmDiag z + 1) ≤ symmDiag z - (z - quarterSq (symmDiag z + 1)) at this
    omega
  rw [symmUnpair_def]
  dsimp
  omega

/-- `symmUnpair (symmPair m n)` recovers the sorted pair `(max m n, min m n)`. -/
@[simp, grind =]
theorem symmUnpair_symmPair (m n : ℕ) :
    (symmUnpair (symmPair m n)).val = (max m n, min m n) := by
  rw [symmUnpair_def, symmDiag_symmPair, symmPair_def, Nat.add_sub_cancel_left]
  exact Prod.ext (by dsimp; omega) rfl

/-- Left-inverse law on ordered pairs `n ≤ m`: `symmUnpair (symmPair m n) = ⟨(m, n), h⟩`. -/
theorem symmUnpair_symmPair_of_le {m n : ℕ} (h : n ≤ m) :
    symmUnpair (symmPair m n) = ⟨(m, n), h⟩ := by
  apply Subtype.ext
  rw [symmUnpair_symmPair]
  exact Prod.ext (max_eq_left h) (min_eq_right h)

/-- Right-inverse law: `symmPair (symmUnpair z).1.1 (symmUnpair z).1.2 = z`. -/
@[simp, grind =]
theorem symmPair_symmUnpair (z : ℕ) :
    symmPair (symmUnpair z).val.1 (symmUnpair z).val.2 = z := by
  have hle := quarterSq_symmDiag_succ_le z
  have hmin : min (symmUnpair z).val.1 (symmUnpair z).val.2 = (symmUnpair z).val.2 :=
    min_eq_right (symmUnpair z).property
  rw [symmPair_def, symmUnpair_fst_add_snd, hmin, symmUnpair_def]
  dsimp
  omega

/-- Explicit bijection `{p : ℕ × ℕ // p.2 ≤ p.1} ≃ ℕ` given by `symmPair` and `symmUnpair`. -/
@[expose]
def symmOrderedEquiv : {p : ℕ × ℕ // p.2 ≤ p.1} ≃ ℕ where
  toFun p := symmPair p.val.1 p.val.2
  invFun := symmUnpair
  left_inv p := symmUnpair_symmPair_of_le p.property
  right_inv := symmPair_symmUnpair

/-- Definitional formula for `Nat.symmOrderedEquiv`. -/
theorem symmOrderedEquiv_def :
    symmOrderedEquiv =
      ⟨fun p ↦ symmPair p.val.1 p.val.2, symmUnpair, fun p ↦ symmUnpair_symmPair_of_le p.property,
        symmPair_symmUnpair⟩ :=
  rfl

@[simp, grind =]
theorem symmOrderedEquiv_apply (p : {p : ℕ × ℕ // p.2 ≤ p.1}) :
    symmOrderedEquiv p = symmPair p.val.1 p.val.2 :=
  rfl

@[simp, grind =]
theorem symmOrderedEquiv_symm_apply (z : ℕ) :
    symmOrderedEquiv.symm z = symmUnpair z :=
  rfl

/-- Collision criterion for `Nat.symmPair`: two pairs produce the same code iff they determine the
same unordered pair in `Sym2 ℕ`. -/
@[simp, grind =]
theorem symmPair_eq_iff {x₁ y₁ x₂ y₂ : ℕ} :
    symmPair x₁ y₁ = symmPair x₂ y₂ ↔ s(x₁, y₁) = s(x₂, y₂) := by
  constructor
  · intro h
    have hunp : (symmUnpair (symmPair x₁ y₁)).val = (symmUnpair (symmPair x₂ y₂)).val := by
      rw [h]
    rw [symmUnpair_symmPair, symmUnpair_symmPair] at hunp
    rcases Prod.ext_iff.mp hunp with ⟨hmax, hmin⟩
    dsimp at hmax hmin
    rw [Sym2.eq_iff]
    rcases le_total x₁ y₁ with h1 | h1 <;> rcases le_total x₂ y₂ with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2] at hmax
      rw [min_eq_left h1, min_eq_left h2] at hmin
      exact Or.inl ⟨hmin, hmax⟩
    · rw [max_eq_right h1, max_eq_left h2] at hmax
      rw [min_eq_left h1, min_eq_right h2] at hmin
      exact Or.inr ⟨hmin, hmax⟩
    · rw [max_eq_left h1, max_eq_right h2] at hmax
      rw [min_eq_right h1, min_eq_left h2] at hmin
      exact Or.inr ⟨hmax, hmin⟩
    · rw [max_eq_left h1, max_eq_left h2] at hmax
      rw [min_eq_right h1, min_eq_right h2] at hmin
      exact Or.inl ⟨hmax, hmin⟩
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact symmPair_comm _ _

/-- Sharpness witness for non-injectivity on ordered pairs `ℕ × ℕ`:
`(0, 1) ≠ (1, 0)` yet `symmPair 0 1 = symmPair 1 0`. -/
theorem symmPair_zero_one_eq_one_zero : symmPair 0 1 = symmPair 1 0 :=
  symmPair_comm 0 1

/-- `Nat.symmPair` is not injective on ordered pairs `ℕ × ℕ`. -/
theorem not_injective_uncurry_symmPair : ¬ Injective (uncurry symmPair) := by
  intro h
  have h01 : ((0, 1) : ℕ × ℕ) = (1, 0) :=
    h (show uncurry symmPair (0, 1) = uncurry symmPair (1, 0) from symmPair_comm 0 1)
  exact Nat.zero_ne_one (congrArg Prod.fst h01)

/-- Explicit bijection `Sym2 ℕ ≃ ℕ` induced by `Nat.symmPair` and `Nat.symmUnpair`. -/
@[expose]
def symmPairEquiv : Sym2 ℕ ≃ ℕ where
  toFun := Sym2.lift ⟨symmPair, symmPair_comm⟩
  invFun z := s((symmUnpair z).val.1, (symmUnpair z).val.2)
  left_inv s := by
    induction s using Sym2.ind with | _ a b
    exact symmPair_eq_iff.mp (symmPair_symmUnpair (symmPair a b))
  right_inv z := symmPair_symmUnpair z

@[simp, grind =]
theorem symmPairEquiv_mk (m n : ℕ) : symmPairEquiv s(m, n) = symmPair m n :=
  rfl

@[simp, grind =]
theorem symmPairEquiv_symm_apply (z : ℕ) :
    symmPairEquiv.symm z = s((symmUnpair z).val.1, (symmUnpair z).val.2) :=
  rfl

/-- Compatibility of `Nat.symmPairEquiv` with `Nat.symmOrderedEquiv` on ordered pairs. -/
theorem symmPairEquiv_mk_eq_symmOrderedEquiv (p : {p : ℕ × ℕ // p.2 ≤ p.1}) :
    symmPairEquiv s(p.val.1, p.val.2) = symmOrderedEquiv p :=
  rfl

/-- Compatibility alias for `Nat.symmPairEquiv`. -/
abbrev symmEquiv : Sym2 ℕ ≃ ℕ :=
  symmPairEquiv

/-- Compatibility alias for `Nat.symmPairEquiv_mk`. -/
theorem symmEquiv_mk (m n : ℕ) : symmEquiv s(m, n) = symmPair m n :=
  symmPairEquiv_mk m n

/-- Compatibility alias for `Nat.symmPairEquiv_symm_apply`. -/
theorem symmEquiv_symm_apply (z : ℕ) :
    symmEquiv.symm z = s((symmUnpair z).val.1, (symmUnpair z).val.2) :=
  symmPairEquiv_symm_apply z

/-- `symmPair` maps the upper-half antidiagonal `{p ∈ Finset.antidiagonal d | p.2 ≤ p.1}`
bijectively onto `Finset.Ico (quarterSq (d + 1)) (quarterSq (d + 2))`. -/
theorem image_symmPair_antidiagonal (d : ℕ) :
    Finset.image (uncurry symmPair) ((Finset.antidiagonal d).filter fun p ↦ p.2 ≤ p.1) =
      Finset.Ico (quarterSq (d + 1)) (quarterSq (d + 2)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Ico,
    Prod.exists, uncurry]
  constructor
  · rintro ⟨x, y, ⟨rfl, _⟩, rfl⟩
    exact ⟨quarterSq_add_succ_le_symmPair x y, symmPair_lt_quarterSq_add_two x y⟩
  · intro hz
    refine ⟨(symmUnpair z).val.1, (symmUnpair z).val.2,
      ⟨?_, (symmUnpair z).property⟩, symmPair_symmUnpair z⟩
    rw [symmUnpair_fst_add_snd]
    exact symmDiag_eq_iff.mpr hz

/-- Antidiagonal-lexicographic order characterization on ordered pairs `y₁ ≤ x₁` and `y₂ ≤ x₂`:
`symmPair x₁ y₁ < symmPair x₂ y₂ ↔ x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂)`. -/
theorem symmPair_lt_symmPair_iff {x₁ y₁ x₂ y₂ : ℕ} (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) :
    symmPair x₁ y₁ < symmPair x₂ y₂ ↔
      x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂) := by
  have forward {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : b₁ ≤ a₁) (ha₂ : b₂ ≤ a₂)
      (h : a₁ + b₁ < a₂ + b₂ ∨ (a₁ + b₁ = a₂ + b₂ ∧ b₁ < b₂)) :
      symmPair a₁ b₁ < symmPair a₂ b₂ := by
    rcases h with hsum | ⟨hsum, hb⟩
    · calc
        symmPair a₁ b₁ < quarterSq (a₁ + b₁ + 2) := symmPair_lt_quarterSq_add_two a₁ b₁
        _ ≤ quarterSq (a₂ + b₂ + 1) := strictMono_quarterSq_succ.monotone (by omega)
        _ ≤ symmPair a₂ b₂ := quarterSq_add_succ_le_symmPair a₂ b₂
    · rw [symmPair_def, symmPair_def, hsum, min_eq_right ha₁, min_eq_right ha₂]
      omega
  refine ⟨fun hlt ↦ ?_, forward h₁ h₂⟩
  rcases lt_trichotomy (x₁ + y₁) (x₂ + y₂) with hsum | hsum | hsum
  · exact Or.inl hsum
  · refine Or.inr ⟨hsum, ?_⟩
    rw [symmPair_def, symmPair_def, hsum, min_eq_right h₁, min_eq_right h₂] at hlt
    omega
  · exact absurd (forward h₂ h₁ (Or.inl hsum)) (lt_asymm hlt)

end Nat

namespace PNat

/-! ### Positive-integer symmetric pairing on `ℕ+ × ℕ+` -/

/-- Positive-integer symmetric pairing function `F(m, n) = ⌊(m + n - 1)² / 4⌋ + min m n`
obtained by shifting `Nat.symmPair` to `ℕ+`. -/
@[expose, pp_nodot]
def symmPair (m n : ℕ+) : ℕ+ :=
  ⟨Nat.symmPair ((m : ℕ) - 1) ((n : ℕ) - 1) + 1, Nat.succ_pos _⟩

/-- Definitional formula for `PNat.symmPair`. -/
theorem symmPair_def (m n : ℕ+) :
    symmPair m n = ⟨Nat.symmPair ((m : ℕ) - 1) ((n : ℕ) - 1) + 1, Nat.succ_pos _⟩ :=
  rfl

/-- Underlying natural-number formula for `PNat.symmPair`:
`(symmPair m n : ℕ) = Nat.quarterSq ((m : ℕ) + n - 1) + min (m : ℕ) n`. -/
theorem coe_symmPair (m n : ℕ+) :
    (symmPair m n : ℕ) = Nat.quarterSq ((m : ℕ) + n - 1) + min (m : ℕ) n := by
  have hm : 1 ≤ (m : ℕ) := m.pos
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hsum : ((m : ℕ) - 1) + ((n : ℕ) - 1) + 1 = (m : ℕ) + n - 1 := by omega
  have hmin : min ((m : ℕ) - 1) ((n : ℕ) - 1) + 1 = min (m : ℕ) n := by
    rcases le_total (m : ℕ) (n : ℕ) with h | h <;> omega
  dsimp [symmPair]
  rw [Nat.symmPair_def, hsum]
  omega

/-- Exact rational formula for `PNat.symmPair`:
`(symmPair m n : ℚ) = (1 / 4) * ((m + n - 1)² - ((m + n - 1) % 2)) + min m n`. -/
theorem cast_symmPair_rat (m n : ℕ+) :
    ((symmPair m n : ℕ) : ℚ) =
      (1 / 4 : ℚ) * ((((m : ℚ) + n - 1) ^ 2 - ((((m : ℕ) + n - 1) % 2 : ℕ) : ℚ))) +
        min ((m : ℕ) : ℚ) n := by
  have hm : 1 ≤ (m : ℕ) := m.pos
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hsum : ((m : ℕ) - 1) + ((n : ℕ) - 1) + 1 = (m : ℕ) + n - 1 := by omega
  have hcast : (((m : ℕ) - 1 : ℕ) : ℚ) + (((n : ℕ) - 1 : ℕ) : ℚ) + 1 = (m : ℚ) + n - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_sub hn]
    push_cast
    ring
  have hmin : min (((m : ℕ) - 1 : ℕ) : ℚ) (((n : ℕ) - 1 : ℕ) : ℚ) + 1 =
      min ((m : ℕ) : ℚ) n := by
    rw [Nat.cast_sub hm, Nat.cast_sub hn]
    push_cast
    rcases le_total (m : ℕ) (n : ℕ) with h | h
    · have hq : ((m : ℕ) : ℚ) ≤ n := Nat.cast_le.mpr h
      rw [min_eq_left hq, min_eq_left (by linarith)]
      ring
    · have hq : ((n : ℕ) : ℚ) ≤ m := Nat.cast_le.mpr h
      rw [min_eq_right hq, min_eq_right (by linarith)]
      ring
  dsimp [symmPair]
  push_cast
  rw [Nat.cast_symmPair_rat, hsum, hcast]
  linarith

/-- Symmetry of `PNat.symmPair`: `symmPair m n = symmPair n m`. -/
theorem symmPair_comm (m n : ℕ+) : symmPair m n = symmPair n m := by
  apply PNat.eq
  simp only [coe_symmPair, add_comm (m : ℕ) n, min_comm (m : ℕ) n]

/-- Base value `PNat.symmPair 1 1 = 1`. -/
@[simp, grind =]
theorem symmPair_one_one : symmPair 1 1 = 1 := by
  apply PNat.eq
  simp [symmPair]

/-- Ordered symmetric unpairing map on positive integers `ℕ+ → {p : ℕ+ × ℕ+ // p.2 ≤ p.1}`. -/
@[expose, pp_nodot]
def symmUnpair (c : ℕ+) : {p : ℕ+ × ℕ+ // p.2 ≤ p.1} :=
  let q := Nat.symmUnpair ((c : ℕ) - 1)
  ⟨(⟨q.val.1 + 1, Nat.succ_pos _⟩, ⟨q.val.2 + 1, Nat.succ_pos _⟩), Nat.succ_le_succ q.property⟩

/-- Explicit coercion of `(PNat.symmUnpair c).1` to `ℕ × ℕ`. -/
theorem coe_symmUnpair (c : ℕ+) :
    (((symmUnpair c).val.1 : ℕ), ((symmUnpair c).val.2 : ℕ)) =
      ((Nat.symmUnpair ((c : ℕ) - 1)).val.1 + 1, (Nat.symmUnpair ((c : ℕ) - 1)).val.2 + 1) :=
  rfl

/-- Base value `(PNat.symmUnpair 1).1 = (1, 1)`. -/
@[simp, grind =]
theorem symmUnpair_one : (symmUnpair 1).val = (1, 1) := by
  apply Prod.ext <;> apply PNat.eq <;> simp [symmUnpair]

/-- Left-inverse law on ordered positive pairs `n ≤ m`. -/
theorem symmUnpair_symmPair_of_le {m n : ℕ+} (h : n ≤ m) :
    symmUnpair (symmPair m n) = ⟨(m, n), h⟩ := by
  have hm : 1 ≤ (m : ℕ) := m.pos
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hle : (n : ℕ) - 1 ≤ (m : ℕ) - 1 := Nat.sub_le_sub_right h 1
  apply Subtype.ext
  apply Prod.ext <;> apply PNat.eq
  · have hcoe : (symmPair m n : ℕ) - 1 = Nat.symmPair ((m : ℕ) - 1) ((n : ℕ) - 1) := rfl
    change (Nat.symmUnpair ((symmPair m n : ℕ) - 1)).val.1 + 1 = (m : ℕ)
    rw [hcoe, Nat.symmUnpair_symmPair_of_le hle]
    dsimp
    omega
  · have hcoe : (symmPair m n : ℕ) - 1 = Nat.symmPair ((m : ℕ) - 1) ((n : ℕ) - 1) := rfl
    change (Nat.symmUnpair ((symmPair m n : ℕ) - 1)).val.2 + 1 = (n : ℕ)
    rw [hcoe, Nat.symmUnpair_symmPair_of_le hle]
    dsimp
    omega

/-- Right-inverse law: `PNat.symmPair (symmUnpair c).1.1 (symmUnpair c).1.2 = c`. -/
@[simp, grind =]
theorem symmPair_symmUnpair (c : ℕ+) :
    symmPair (symmUnpair c).val.1 (symmUnpair c).val.2 = c := by
  apply PNat.eq
  have hc : 1 ≤ (c : ℕ) := c.pos
  change Nat.symmPair (((symmUnpair c).val.1 : ℕ) - 1) (((symmUnpair c).val.2 : ℕ) - 1) + 1 =
    (c : ℕ)
  have hfst : ((symmUnpair c).val.1 : ℕ) = (Nat.symmUnpair ((c : ℕ) - 1)).val.1 + 1 := rfl
  have hsnd : ((symmUnpair c).val.2 : ℕ) = (Nat.symmUnpair ((c : ℕ) - 1)).val.2 + 1 := rfl
  rw [hfst, hsnd, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.symmPair_symmUnpair]
  omega

/-- Explicit bijection `{p : ℕ+ × ℕ+ // p.2 ≤ p.1} ≃ ℕ+`. -/
@[expose]
def symmOrderedEquiv : {p : ℕ+ × ℕ+ // p.2 ≤ p.1} ≃ ℕ+ where
  toFun p := symmPair p.val.1 p.val.2
  invFun := symmUnpair
  left_inv p := symmUnpair_symmPair_of_le p.property
  right_inv := symmPair_symmUnpair

@[simp, grind =]
theorem symmOrderedEquiv_apply (p : {p : ℕ+ × ℕ+ // p.2 ≤ p.1}) :
    symmOrderedEquiv p = symmPair p.val.1 p.val.2 :=
  rfl

@[simp, grind =]
theorem symmOrderedEquiv_symm_apply (c : ℕ+) :
    symmOrderedEquiv.symm c = symmUnpair c :=
  rfl

/-- Collision criterion for `PNat.symmPair`: two positive integer pairs give the same value iff
they represent the same unordered pair in `Sym2 ℕ+`. -/
@[simp, grind =]
theorem symmPair_eq_iff {x₁ y₁ x₂ y₂ : ℕ+} :
    symmPair x₁ y₁ = symmPair x₂ y₂ ↔ s(x₁, y₁) = s(x₂, y₂) := by
  constructor
  · intro h
    have hnat :
        Nat.symmPair ((x₁ : ℕ) - 1) ((y₁ : ℕ) - 1) =
          Nat.symmPair ((x₂ : ℕ) - 1) ((y₂ : ℕ) - 1) := by
      have hcoe := congrArg (fun k : ℕ+ ↦ (k : ℕ) - 1) h
      simpa [symmPair] using hcoe
    rw [Nat.symmPair_eq_iff, Sym2.eq_iff] at hnat
    rw [Sym2.eq_iff]
    have hx₁ : 1 ≤ (x₁ : ℕ) := x₁.pos
    have hy₁ : 1 ≤ (y₁ : ℕ) := y₁.pos
    have hx₂ : 1 ≤ (x₂ : ℕ) := x₂.pos
    have hy₂ : 1 ≤ (y₂ : ℕ) := y₂.pos
    rcases hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨PNat.eq (by omega), PNat.eq (by omega)⟩
    · exact Or.inr ⟨PNat.eq (by omega), PNat.eq (by omega)⟩
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact symmPair_comm _ _

/-- Explicit bijection `Sym2 ℕ+ ≃ ℕ+`. -/
@[expose]
def symmPairEquiv : Sym2 ℕ+ ≃ ℕ+ where
  toFun := Sym2.lift ⟨symmPair, symmPair_comm⟩
  invFun c := s((symmUnpair c).val.1, (symmUnpair c).val.2)
  left_inv s := by
    induction s using Sym2.ind with | _ a b
    exact symmPair_eq_iff.mp (symmPair_symmUnpair (symmPair a b))
  right_inv c := symmPair_symmUnpair c

@[simp, grind =]
theorem symmPairEquiv_mk (m n : ℕ+) : symmPairEquiv s(m, n) = symmPair m n :=
  rfl

@[simp, grind =]
theorem symmPairEquiv_symm_apply (c : ℕ+) :
    symmPairEquiv.symm c = s((symmUnpair c).val.1, (symmUnpair c).val.2) :=
  rfl

/-- Shift bridge relating `PNat.symmPairEquiv` to `Nat.symmPairEquiv`. -/
theorem coe_symmPairEquiv (s : Sym2 ℕ+) :
    (symmPairEquiv s : ℕ) = Nat.symmPairEquiv (s.map fun k : ℕ+ ↦ (k : ℕ) - 1) + 1 := by
  induction s using Sym2.ind with | _ m n
  rfl

/-- Compatibility alias for `PNat.symmPairEquiv`. -/
abbrev symmEquiv : Sym2 ℕ+ ≃ ℕ+ :=
  symmPairEquiv

/-- Compatibility alias for `PNat.symmPairEquiv_mk`. -/
theorem symmEquiv_mk (m n : ℕ+) : symmEquiv s(m, n) = symmPair m n :=
  symmPairEquiv_mk m n

/-- Compatibility alias for `PNat.symmPairEquiv_symm_apply`. -/
theorem symmEquiv_symm_apply (c : ℕ+) :
    symmEquiv.symm c = s((symmUnpair c).val.1, (symmUnpair c).val.2) :=
  symmPairEquiv_symm_apply c

/-- Antidiagonal-lexicographic order characterization on ordered positive pairs
`y₁ ≤ x₁` and `y₂ ≤ x₂`. -/
theorem symmPair_lt_symmPair_iff {x₁ y₁ x₂ y₂ : ℕ+} (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) :
    symmPair x₁ y₁ < symmPair x₂ y₂ ↔
      x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂) := by
  have h1' : (y₁ : ℕ) - 1 ≤ (x₁ : ℕ) - 1 := Nat.sub_le_sub_right h₁ 1
  have h2' : (y₂ : ℕ) - 1 ≤ (x₂ : ℕ) - 1 := Nat.sub_le_sub_right h₂ 1
  have hlt :
      symmPair x₁ y₁ < symmPair x₂ y₂ ↔
        Nat.symmPair ((x₁ : ℕ) - 1) ((y₁ : ℕ) - 1) <
          Nat.symmPair ((x₂ : ℕ) - 1) ((y₂ : ℕ) - 1) := by
    change (symmPair x₁ y₁ : ℕ) < (symmPair x₂ y₂ : ℕ) ↔ _
    dsimp [symmPair]
    exact Nat.add_lt_add_iff_right
  rw [hlt, Nat.symmPair_lt_symmPair_iff h1' h2']
  have hx₁ : 1 ≤ (x₁ : ℕ) := x₁.pos
  have hy₁ : 1 ≤ (y₁ : ℕ) := y₁.pos
  have hx₂ : 1 ≤ (x₂ : ℕ) := x₂.pos
  have hy₂ : 1 ≤ (y₂ : ℕ) := y₂.pos
  simp only [← PNat.coe_lt_coe, ← PNat.coe_inj, PNat.add_coe]
  omega

end PNat

namespace Equiv

/-- Any type equipped with a bijection `α ≃ ℕ` inherits an explicit symmetric pairing equivalence
`Sym2 α ≃ α` via `Nat.symmPairEquiv`. -/
@[expose]
def symmEquivOfEquiv {α : Type*} (e : α ≃ ℕ) : Sym2 α ≃ α where
  toFun s := e.symm (Nat.symmPairEquiv (s.map e))
  invFun a := (Nat.symmPairEquiv.symm (e a)).map e.symm
  left_inv s := by
    induction s using Sym2.ind with | _ x y
    change ((Nat.symmPairEquiv.symm (e (e.symm (Nat.symmPair (e x) (e y))))).map e.symm) = s(x, y)
    rw [Equiv.apply_symm_apply, ← Nat.symmPairEquiv_mk, Equiv.symm_apply_apply]
    simp
  right_inv a := by
    have ha := Nat.symmPairEquiv.apply_symm_apply (e a)
    change e.symm (Nat.symmPairEquiv (((Nat.symmPairEquiv.symm (e a)).map e.symm).map e)) = a
    rw [Sym2.map_map]
    simp only [Function.comp_def, Equiv.apply_symm_apply, Sym2.map_id', id_eq, ha,
      Equiv.symm_apply_apply]

/-- Explicit evaluation of `symmEquivOfEquiv e` on `s(x, y)`. -/
@[simp, grind =]
theorem symmEquivOfEquiv_mk {α : Type*} (e : α ≃ ℕ) (x y : α) :
    symmEquivOfEquiv e s(x, y) = e.symm (Nat.symmPair (e x) (e y)) := by
  change e.symm (Nat.symmPairEquiv (Sym2.map e s(x, y))) = e.symm (Nat.symmPair (e x) (e y))
  rfl

/-- Explicit inverse evaluation of `symmEquivOfEquiv e`. -/
@[simp, grind =]
theorem symmEquivOfEquiv_symm_apply {α : Type*} (e : α ≃ ℕ) (a : α) :
    (symmEquivOfEquiv e).symm a = (Nat.symmPairEquiv.symm (e a)).map e.symm :=
  rfl

end Equiv
