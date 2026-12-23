/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Prime-Power Gaps Between Squares and Perfect Powers ($x^2 + q^\alpha = y^k$)

This module formalizes the classification of prime-power gaps between squares and perfect powers
$x^2 + q^\alpha = y^k$ for primes $q < 100$ established by Michael A. Bennett and Samir Siksek
(*Differences between perfect powers: prime power gaps*, Algebra & Number Theory **17**, no. 10
(2023), 1789–1846), together with finite solution-table infrastructure, unconditional base-case
factorization and hypothesis-sharpness counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and signed integer transfer corollaries:

1. **Explicit solution table and power-value projection** (under standard Lean axioms):
   `PaperLib.Nat.bennettSiksekTable` records the exact $58$ quadruples $(q, \alpha, y, k)$ solving
   $x^2 + q^\alpha = y^k$ in positive integers with $q < 100$ prime, $q \nmid x$, $\alpha \ge 1$,
   and $k \ge 3$; `PaperLib.Nat.bennettSiksekPowerValues` projects $(q, \alpha, y, k) \mapsto y^k$
   onto the explicit $38$-element finite set of perfect-power values; and
   `PaperLib.Nat.forall_mem_bennettSiksekTable_exists_sol` verifies all $58$ positive coprime
   witnesses $x$.
2. **Unconditional $k = 4$ factorization and hypothesis-sharpness counterexamples** (unmarked,
   under standard Lean axioms): for any odd prime $q$, $x \ge 1$ with $q \nmid x$, and
   $\alpha \ge 1$, the quartic equation $x^2 + q^\alpha = y^4$ forces $y^2 = x + 1$,
   $y^2 + x = q^\alpha$, and $2 y^2 = q^\alpha + 1$, yielding the unconditional equivalence
   $x^2 + 7 = y^4 \iff x = 3 \wedge y = 2$ over $\mathbb{N}$; four sharpness families/witnesses
   show that none of $1 \le x$, $q \nmid x$, $3 \le k$, or $q < 100$ can be omitted (and $q \ne 2$
   is sharp in the quartic factorization). The same factorization applies to arbitrary square
   targets and certifies every solution with odd $q<100$, $\alpha=1$, and even $k\ge 4$ without
   using the full classification.
3. **Canonical megatheorem pillar**: `PaperLib.Nat.bennett_siksek_prime_power_gap`.
4. **Standard `@[megatheorem_corollary]` consequences over $\mathbb{N}$ and $\mathbb{Z}$**:
   complete table-membership equivalences (`PaperLib.Nat.mem_bennettSiksekTable_iff_exists_sol`,
   `PaperLib.Nat.mem_bennettSiksekTable_iff`), perfect-power value membership
   (`PaperLib.Nat.pow_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`), and signed integer
   transfer handling both $y > 0$ and negative $y$ at even exponents $k$
   (`PaperLib.Int.mem_bennettSiksekTable_of_sq_add_prime_pow_eq_pow`,
   `PaperLib.Int.exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`).

## Main definitions

* `PaperLib.Nat.bennettSiksekTable`: the explicit $58$-element `Finset` of quadruples
  $(q, \alpha, y, k)$ solving $x^2 + q^\alpha = y^k$ with $q < 100$ prime, $q \nmid x$,
  $\alpha \ge 1$, and $k \ge 3$.
* `PaperLib.Nat.bennettSiksekPowerValues`: the $38$-element `Finset` of perfect-power values $y^k$
  attained by quadruples in `PaperLib.Nat.bennettSiksekTable`.

## Main results

* `PaperLib.Nat.bennettSiksekTable_def`, `PaperLib.Nat.card_bennettSiksekTable`,
  `PaperLib.Nat.bennettSiksekPowerValues_def`, `PaperLib.Nat.mem_bennettSiksekPowerValues_iff`,
  `PaperLib.Nat.pow_mem_bennettSiksekPowerValues`,
  `PaperLib.Nat.eq_explicit_bennettSiksekPowerValues`, `PaperLib.Nat.card_bennettSiksekPowerValues`,
  `PaperLib.Nat.forall_mem_bennettSiksekTable_exists_sol`
* `PaperLib.Nat.eq_add_one_of_sq_add_prime_pow_eq_sq`,
  `PaperLib.Nat.sq_add_prime_eq_pow_even_iff`,
  `PaperLib.Nat.sq_eq_add_one_of_sq_add_prime_pow_eq_pow_four`,
  `PaperLib.Nat.sq_add_seven_eq_pow_four_iff`,
  `PaperLib.Nat.sharpness_quartic_prime_power_gap_two`,
  `PaperLib.Nat.sharpness_prime_power_gap_zero_sq`,
  `PaperLib.Nat.sharpness_prime_power_gap_dvd`,
  `PaperLib.Nat.sharpness_prime_power_gap_exp_two`,
  `PaperLib.Nat.sharpness_prime_power_gap_prime_ge_hundred`
* `PaperLib.Nat.bennett_siksek_prime_power_gap`
* `PaperLib.Nat.mem_bennettSiksekTable_iff_exists_sol`, `PaperLib.Nat.mem_bennettSiksekTable_iff`,
  `PaperLib.Nat.pow_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`,
  `PaperLib.Int.mem_bennettSiksekTable_of_sq_add_prime_pow_eq_pow`,
  `PaperLib.Int.exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`

## References

* M. A. Bennett and S. Siksek, *Differences between perfect powers: prime power gaps*,
  Algebra & Number Theory **17**, no. 10 (2023), 1789–1846,
  DOI `10.2140/ant.2023.17.1789`.
* J. H. E. Cohn, *The diophantine equation $x^2 + C = y^n$*, Acta Arithmetica **65**, no. 4
  (1993), 367–381, DOI `10.4064/aa-65-4-367-381`.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in
  Mathematics, vol. 87, Cambridge University Press, 1986,
  DOI `10.1017/cbo9780511566042`.
* H. Cohen, *Number Theory, Volume I: Tools and Diophantine Equations*, Graduate Texts in
  Mathematics, vol. 239, Springer, 2007, DOI `10.1007/978-0-387-49923-9`.
* Mircea Merca, Ken Ono, Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
  arXiv:2501.03754 (2025) (source licensed under CC BY 4.0).

## Tags

Diophantine equations, prime power gaps, Lebesgue–Nagell equation, perfect powers
-/

public section

namespace PaperLib.Nat

/-! ### 1. Explicit Finite Solution Table and Perfect-Power Value Projection -/

/-- The explicit $58$-element finite set of quadruples $(q, \alpha, y, k) \in \mathbb{N}^4$ solving
$x^2 + q^\alpha = y^k$ in positive integers $x, y \ge 1$ with $q < 100$ prime, $q \nmid x$,
$\alpha \ge 1$, and $k \ge 3$ (Bennett–Siksek 2023). -/
@[expose]
def bennettSiksekTable : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(2, 1, 3, 3), (2, 2, 5, 3), (2, 5, 3, 4),
   (3, 4, 13, 3), (3, 5, 7, 3),
   (7, 1, 2, 3), (7, 1, 2, 4), (7, 1, 2, 5), (7, 1, 2, 7), (7, 1, 2, 15),
   (7, 1, 8, 5), (7, 1, 32, 3), (7, 2, 5, 4), (7, 2, 65, 3), (7, 3, 2, 9), (7, 3, 8, 3),
   (11, 1, 3, 3), (11, 1, 15, 3), (11, 2, 5, 3), (11, 3, 443, 3),
   (13, 1, 17, 3),
   (17, 1, 3, 4),
   (19, 1, 7, 3), (19, 1, 55, 5),
   (23, 1, 2, 5), (23, 1, 2, 11), (23, 1, 3, 3), (23, 3, 71, 3), (23, 3, 78, 4),
   (29, 2, 5, 7),
   (31, 1, 2, 5), (31, 1, 2, 8), (31, 1, 4, 4),
   (41, 2, 5, 5), (41, 2, 29, 4),
   (47, 1, 2, 7), (47, 1, 3, 5), (47, 1, 6, 3), (47, 1, 12, 3), (47, 1, 63, 3),
   (47, 2, 17, 3), (47, 3, 74, 3),
   (53, 1, 3, 6), (53, 1, 9, 3), (53, 1, 29, 3),
   (61, 1, 5, 3),
   (67, 1, 23, 3),
   (71, 1, 2, 9), (71, 1, 3, 7), (71, 1, 6, 4), (71, 1, 8, 3),
   (79, 1, 2, 7), (79, 1, 20, 3),
   (83, 1, 3, 9), (83, 1, 27, 3),
   (89, 1, 5, 3),
   (97, 1, 7, 4), (97, 2, 12545, 3)}

/-- Definitional unfolding of `PaperLib.Nat.bennettSiksekTable`. -/
theorem bennettSiksekTable_def :
    bennettSiksekTable =
      {(2, 1, 3, 3), (2, 2, 5, 3), (2, 5, 3, 4),
       (3, 4, 13, 3), (3, 5, 7, 3),
       (7, 1, 2, 3), (7, 1, 2, 4), (7, 1, 2, 5), (7, 1, 2, 7), (7, 1, 2, 15),
       (7, 1, 8, 5), (7, 1, 32, 3), (7, 2, 5, 4), (7, 2, 65, 3), (7, 3, 2, 9), (7, 3, 8, 3),
       (11, 1, 3, 3), (11, 1, 15, 3), (11, 2, 5, 3), (11, 3, 443, 3),
       (13, 1, 17, 3),
       (17, 1, 3, 4),
       (19, 1, 7, 3), (19, 1, 55, 5),
       (23, 1, 2, 5), (23, 1, 2, 11), (23, 1, 3, 3), (23, 3, 71, 3), (23, 3, 78, 4),
       (29, 2, 5, 7),
       (31, 1, 2, 5), (31, 1, 2, 8), (31, 1, 4, 4),
       (41, 2, 5, 5), (41, 2, 29, 4),
       (47, 1, 2, 7), (47, 1, 3, 5), (47, 1, 6, 3), (47, 1, 12, 3), (47, 1, 63, 3),
       (47, 2, 17, 3), (47, 3, 74, 3),
       (53, 1, 3, 6), (53, 1, 9, 3), (53, 1, 29, 3),
       (61, 1, 5, 3),
       (67, 1, 23, 3),
       (71, 1, 2, 9), (71, 1, 3, 7), (71, 1, 6, 4), (71, 1, 8, 3),
       (79, 1, 2, 7), (79, 1, 20, 3),
       (83, 1, 3, 9), (83, 1, 27, 3),
       (89, 1, 5, 3),
       (97, 1, 7, 4), (97, 2, 12545, 3)} :=
  rfl

/-- The Bennett–Siksek solution table contains exactly $58$ distinct quadruples. -/
theorem card_bennettSiksekTable : bennettSiksekTable.card = 58 := by
  let s₁ : Finset (ℕ × ℕ × ℕ × ℕ) :=
    {(2, 1, 3, 3), (2, 2, 5, 3), (2, 5, 3, 4),
     (3, 4, 13, 3), (3, 5, 7, 3),
     (7, 1, 2, 3), (7, 1, 2, 4), (7, 1, 2, 5), (7, 1, 2, 7), (7, 1, 2, 15),
     (7, 1, 8, 5), (7, 1, 32, 3), (7, 2, 5, 4), (7, 2, 65, 3), (7, 3, 2, 9), (7, 3, 8, 3),
     (11, 1, 3, 3), (11, 1, 15, 3), (11, 2, 5, 3), (11, 3, 443, 3),
     (13, 1, 17, 3)}
  let s₂ : Finset (ℕ × ℕ × ℕ × ℕ) :=
    {(17, 1, 3, 4),
     (19, 1, 7, 3), (19, 1, 55, 5),
     (23, 1, 2, 5), (23, 1, 2, 11), (23, 1, 3, 3), (23, 3, 71, 3), (23, 3, 78, 4),
     (29, 2, 5, 7),
     (31, 1, 2, 5), (31, 1, 2, 8), (31, 1, 4, 4),
     (41, 2, 5, 5), (41, 2, 29, 4),
     (47, 1, 2, 7), (47, 1, 3, 5), (47, 1, 6, 3), (47, 1, 12, 3), (47, 1, 63, 3),
     (47, 2, 17, 3), (47, 3, 74, 3)}
  let s₃ : Finset (ℕ × ℕ × ℕ × ℕ) :=
    {(53, 1, 3, 6), (53, 1, 9, 3), (53, 1, 29, 3),
     (61, 1, 5, 3),
     (67, 1, 23, 3),
     (71, 1, 2, 9), (71, 1, 3, 7), (71, 1, 6, 4), (71, 1, 8, 3),
     (79, 1, 2, 7), (79, 1, 20, 3),
     (83, 1, 3, 9), (83, 1, 27, 3),
     (89, 1, 5, 3),
     (97, 1, 7, 4), (97, 2, 12545, 3)}
  have h_eq : bennettSiksekTable = s₁ ∪ (s₂ ∪ s₃) := by
    ext x
    simp only [bennettSiksekTable_def, s₁, s₂, s₃, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, or_assoc]
  have hc₁ : s₁.card = 21 := by decide
  have hc₂ : s₂.card = 21 := by decide
  have hc₃ : s₃.card = 16 := by decide
  have hb₁ : ∀ x ∈ s₁, x.1 ≤ 13 := by decide
  have hb₂_lo : ∀ x ∈ s₂, 17 ≤ x.1 := by decide
  have hb₂_hi : ∀ x ∈ s₂, x.1 ≤ 47 := by decide
  have hb₃ : ∀ x ∈ s₃, 53 ≤ x.1 := by decide
  have hi₂₃ : s₂ ∩ s₃ = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hx₂ hx₃
    have hhi := hb₂_hi x hx₂
    have hlo := hb₃ x hx₃
    omega
  have hi₁ : s₁ ∩ (s₂ ∪ s₃) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
    intro hx₁ hx₂₃
    have hhi := hb₁ x hx₁
    rcases hx₂₃ with hx₂ | hx₃
    · have hlo := hb₂_lo x hx₂; omega
    · have hlo := hb₃ x hx₃; omega
  have h₂₃ := Finset.card_union_add_card_inter s₂ s₃
  have h₁₂₃ := Finset.card_union_add_card_inter s₁ (s₂ ∪ s₃)
  rw [hi₂₃, Finset.card_empty, add_zero, hc₂, hc₃] at h₂₃
  rw [hi₁, Finset.card_empty, add_zero, hc₁, h₂₃] at h₁₂₃
  rw [h_eq, h₁₂₃]

/-- The finite set of perfect-power values $y^k$ attained by quadruples $(q, \alpha, y, k)$ in
`PaperLib.Nat.bennettSiksekTable`. -/
@[expose]
def bennettSiksekPowerValues : Finset ℕ :=
  bennettSiksekTable.image (fun t ↦ t.2.2.1 ^ t.2.2.2)

/-- Definitional unfolding of `PaperLib.Nat.bennettSiksekPowerValues`. -/
theorem bennettSiksekPowerValues_def :
    bennettSiksekPowerValues = bennettSiksekTable.image (fun t ↦ t.2.2.1 ^ t.2.2.2) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.bennettSiksekPowerValues`. -/
theorem mem_bennettSiksekPowerValues_iff {m : ℕ} :
    m ∈ bennettSiksekPowerValues ↔ ∃ t ∈ bennettSiksekTable, t.2.2.1 ^ t.2.2.2 = m := by
  simp [bennettSiksekPowerValues_def]

/-- If $(q, \alpha, y, k)$ belongs to `PaperLib.Nat.bennettSiksekTable`, then $y^k$ belongs to
`PaperLib.Nat.bennettSiksekPowerValues`. -/
theorem pow_mem_bennettSiksekPowerValues {q α y k : ℕ}
    (ht : (q, α, y, k) ∈ bennettSiksekTable) :
    y ^ k ∈ bennettSiksekPowerValues :=
  mem_bennettSiksekPowerValues_iff.mpr ⟨(q, α, y, k), ht, rfl⟩

/-- Explicit $38$-element enumeration of `PaperLib.Nat.bennettSiksekPowerValues`. -/
theorem eq_explicit_bennettSiksekPowerValues :
    bennettSiksekPowerValues =
      {8, 16, 27, 32, 81, 125, 128, 216, 243, 256, 343, 512, 625, 729, 1296, 1728,
       2048, 2187, 2197, 2401, 3125, 3375, 4913, 8000, 12167, 19683, 24389, 32768,
       78125, 250047, 274625, 357911, 405224, 707281, 37015056, 86938307, 503284375,
       1974294778625} := by
  ext m
  simp only [mem_bennettSiksekPowerValues_iff, bennettSiksekTable_def, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  norm_num
  constructor <;> intro h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;>
      decide
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- `PaperLib.Nat.bennettSiksekPowerValues` consists of $38$ distinct perfect powers. -/
theorem card_bennettSiksekPowerValues : bennettSiksekPowerValues.card = 38 := by
  rw [eq_explicit_bennettSiksekPowerValues]
  decide

private lemma mk_table_sol {q α y k : ℕ} (x : ℕ)
    (h : q.Prime ∧ q < 100 ∧ 1 ≤ α ∧ 1 ≤ y ∧ 3 ≤ k ∧ 1 ≤ x ∧ ¬ q ∣ x ∧ x ^ 2 + q ^ α = y ^ k) :
    (q, α, y, k).1.Prime ∧ (q, α, y, k).1 < 100 ∧ 1 ≤ (q, α, y, k).2.1 ∧
      1 ≤ (q, α, y, k).2.2.1 ∧ 3 ≤ (q, α, y, k).2.2.2 ∧
      ∃ x' : ℕ, 1 ≤ x' ∧ ¬ (q, α, y, k).1 ∣ x' ∧
        x' ^ 2 + (q, α, y, k).1 ^ (q, α, y, k).2.1 = (q, α, y, k).2.2.1 ^ (q, α, y, k).2.2.2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, x, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Every quadruple $t = (q, \alpha, y, k)$ in `PaperLib.Nat.bennettSiksekTable` satisfies $q$
prime, $q < 100$, $\alpha \ge 1$, $y \ge 1$, $k \ge 3$, and admits an explicit positive integer
$x \ge 1$ with $q \nmid x$ and $x^2 + q^\alpha = y^k$. -/
theorem forall_mem_bennettSiksekTable_exists_sol :
    ∀ t ∈ bennettSiksekTable,
      t.1.Prime ∧ t.1 < 100 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 3 ≤ t.2.2.2 ∧
      ∃ x : ℕ, 1 ≤ x ∧ ¬ t.1 ∣ x ∧ x ^ 2 + t.1 ^ t.2.1 = t.2.2.1 ^ t.2.2.2 := by
  intro t ht
  simp only [bennettSiksekTable_def, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact mk_table_sol 5 (by norm_num)
  · exact mk_table_sol 11 (by norm_num)
  · exact mk_table_sol 7 (by norm_num)
  · exact mk_table_sol 46 (by norm_num)
  · exact mk_table_sol 10 (by norm_num)
  · exact mk_table_sol 1 (by norm_num)
  · exact mk_table_sol 3 (by norm_num)
  · exact mk_table_sol 5 (by norm_num)
  · exact mk_table_sol 11 (by norm_num)
  · exact mk_table_sol 181 (by norm_num)
  · exact mk_table_sol 181 (by norm_num)
  · exact mk_table_sol 181 (by norm_num)
  · exact mk_table_sol 24 (by norm_num)
  · exact mk_table_sol 524 (by norm_num)
  · exact mk_table_sol 13 (by norm_num)
  · exact mk_table_sol 13 (by norm_num)
  · exact mk_table_sol 4 (by norm_num)
  · exact mk_table_sol 58 (by norm_num)
  · exact mk_table_sol 2 (by norm_num)
  · exact mk_table_sol 9324 (by norm_num)
  · exact mk_table_sol 70 (by norm_num)
  · exact mk_table_sol 8 (by norm_num)
  · exact mk_table_sol 18 (by norm_num)
  · exact mk_table_sol 22434 (by norm_num)
  · exact mk_table_sol 3 (by norm_num)
  · exact mk_table_sol 45 (by norm_num)
  · exact mk_table_sol 2 (by norm_num)
  · exact mk_table_sol 588 (by norm_num)
  · exact mk_table_sol 6083 (by norm_num)
  · exact mk_table_sol 278 (by norm_num)
  · exact mk_table_sol 1 (by norm_num)
  · exact mk_table_sol 15 (by norm_num)
  · exact mk_table_sol 15 (by norm_num)
  · exact mk_table_sol 38 (by norm_num)
  · exact mk_table_sol 840 (by norm_num)
  · exact mk_table_sol 9 (by norm_num)
  · exact mk_table_sol 14 (by norm_num)
  · exact mk_table_sol 13 (by norm_num)
  · exact mk_table_sol 41 (by norm_num)
  · exact mk_table_sol 500 (by norm_num)
  · exact mk_table_sol 52 (by norm_num)
  · exact mk_table_sol 549 (by norm_num)
  · exact mk_table_sol 26 (by norm_num)
  · exact mk_table_sol 26 (by norm_num)
  · exact mk_table_sol 156 (by norm_num)
  · exact mk_table_sol 8 (by norm_num)
  · exact mk_table_sol 110 (by norm_num)
  · exact mk_table_sol 21 (by norm_num)
  · exact mk_table_sol 46 (by norm_num)
  · exact mk_table_sol 35 (by norm_num)
  · exact mk_table_sol 21 (by norm_num)
  · exact mk_table_sol 7 (by norm_num)
  · exact mk_table_sol 89 (by norm_num)
  · exact mk_table_sol 140 (by norm_num)
  · exact mk_table_sol 140 (by norm_num)
  · exact mk_table_sol 6 (by norm_num)
  · exact mk_table_sol 48 (by norm_num)
  · exact mk_table_sol 1405096 (by norm_num)

/-! ### 2. Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

/-- If the difference of two squares is a positive power of an odd prime not dividing
the smaller base, the two bases are consecutive. In particular this applies to
$z = y^m$ for *every* even exponent $k=2m$, not just to quartics. -/
theorem eq_add_one_of_sq_add_prime_pow_eq_sq
    {x z q α : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 ≤ x)
    (hndvd : ¬ q ∣ x) (hα : 1 ≤ α) (heq : x ^ 2 + q ^ α = z ^ 2) :
    z = x + 1 ∧ z + x = q ^ α := by
  have hqa : 1 < q ^ α := Nat.one_lt_pow (by omega) hq.one_lt
  have hxz : x < z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hfac : (z - x) * (z + x) = q ^ α := by
    obtain ⟨d, hd⟩ := Nat.le.dest hxz.le
    have hsum : x ^ 2 + (z - x) * (z + x) = z ^ 2 := by
      rw [← hd, Nat.add_sub_cancel_left]
      ring
    omega
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hq).mp ⟨z + x, hfac.symm⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp ⟨z - x, by rw [mul_comm, hfac]⟩
  have hij_zero : i = 0 ∨ j = 0 := by
    by_contra hboth
    push Not at hboth
    have hq_u : q ∣ z - x := by
      rw [hi]
      exact dvd_pow_self q hboth.1
    have hq_v : q ∣ z + x := by
      rw [hj]
      exact dvd_pow_self q hboth.2
    have hq_2x : q ∣ 2 * x := by
      have hsub : (z + x) - (z - x) = 2 * x := by omega
      exact hsub ▸ Nat.dvd_sub hq_v hq_u
    rcases hq.dvd_mul.mp hq_2x with hq_two | hq_x
    · rcases Nat.prime_two.eq_one_or_self_of_dvd q hq_two with rfl | rfl
      · exact hq.ne_one rfl
      · exact hq2 rfl
    · exact hndvd hq_x
  have hi0 : i = 0 := by
    rcases hij_zero with hi0 | hj0
    · exact hi0
    · exfalso
      rw [hj0, pow_zero] at hj
      omega
  have hu1 : z - x = 1 := by rw [hi, hi0, pow_zero]
  exact ⟨by omega, by simpa [hu1] using hfac⟩

/-- **Unconditional $k = 4$ factorization for odd primes**: for any odd prime $q$ ($q$ prime with
$q \ne 2$), $x \ge 1$ with $q \nmid x$, and $\alpha \ge 1$, if $x^2 + q^\alpha = y^4$, then
$y^2 = x + 1$, $y^2 + x = q^\alpha$, and $2 y^2 = q^\alpha + 1$. -/
theorem sq_eq_add_one_of_sq_add_prime_pow_eq_pow_four
    {x y q α : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 ≤ x)
    (hndvd : ¬ q ∣ x) (hα : 1 ≤ α) (heq : x ^ 2 + q ^ α = y ^ 4) :
    y ^ 2 = x + 1 ∧ y ^ 2 + x = q ^ α ∧ 2 * y ^ 2 = q ^ α + 1 := by
  have ⟨h₁, h₂⟩ := eq_add_one_of_sq_add_prime_pow_eq_sq hq hq2 hx hndvd hα
    (show x ^ 2 + q ^ α = (y ^ 2) ^ 2 by rw [heq, ← pow_mul])
  exact ⟨h₁, h₂, by omega⟩

set_option maxRecDepth 4096 in
/-- Bennett–Siksek, Theorem 1, for a single odd prime summand and an even exponent.
The square factorization forces $y^{k/2}=x+1=(q+1)/2\le 50$, so this entire slice
of the table can be proved without the prime-power gap megatheorem. -/
theorem sq_add_prime_eq_pow_even_iff {x y q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq100 : q < 100) (hx : 1 ≤ x) (hndvd : ¬ q ∣ x) (hk : 3 ≤ k) (heven : 2 ∣ k) :
    x ^ 2 + q = y ^ k ↔ x + 1 = y ^ (k / 2) ∧ (q, 1, y, k) ∈ bennettSiksekTable := by
  obtain ⟨m, rfl⟩ := heven
  rw [two_mul] at hk ⊢
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have split {t : ℕ} (ht : 1 ≤ t) (htq : ¬ q ∣ t) (h : t ^ 2 + q = y ^ (m + m)) :
      y ^ m = t + 1 ∧ y ^ m + t = q := by
    have hs : t ^ 2 + q ^ 1 = (y ^ m) ^ 2 := by
      simpa only [pow_one, pow_add, pow_two] using h
    simpa only [pow_one] using eq_add_one_of_sq_add_prime_pow_eq_sq hq hq2 ht htq (by decide) hs
  constructor
  · intro h
    obtain ⟨hz, hqz⟩ := split hx hndvd h
    have hz50 : y ^ m ≤ 50 := by omega
    have hy : 2 ≤ y := by
      by_contra! hle
      have := Nat.pow_le_pow_left (show y ≤ 1 by omega) m
      rw [one_pow] at this
      omega
    have hy8 : y < 8 := by
      by_contra! h8
      have h64 : 8 ^ 2 ≤ y ^ m := (Nat.pow_le_pow_left h8 2).trans
        (Nat.pow_le_pow_right (by omega) (show 2 ≤ m by omega))
      omega
    have hm6 : m < 6 := by
      by_contra! h6
      have h64 : 2 ^ 6 ≤ y ^ m := (Nat.pow_le_pow_left hy 6).trans
        (Nat.pow_le_pow_right (by omega) h6)
      omega
    have cert : ∀ (v : Fin 8) (j : Fin 6), 2 ≤ v.val → 2 ≤ j.val →
        let q' := 2 * v.val ^ j.val - 1
        q' < 100 → q'.Prime → (q', 1, v.val, j.val + j.val) ∈ bennettSiksekTable := by decide
    have hq' : 2 * y ^ m - 1 = q := by omega
    refine ⟨hz.symm, ?_⟩
    simpa only [hq'] using cert ⟨y, hy8⟩ ⟨m, hm6⟩ hy (show 2 ≤ m by omega)
      (by simpa only [hq']) (by simpa only [hq'])
  · rintro ⟨hxz, ht⟩
    obtain ⟨t, ht₁, htq, htEq⟩ := (forall_mem_bennettSiksekTable_exists_sol _ ht).2.2.2.2.2
    rw [pow_one] at htEq
    have ht' := (split ht₁ htq htEq).1
    rwa [show x = t by omega]

/-- **Unconditional quartic base case $x^2 + 7 = y^4$**: over $\mathbb{N}$, the equation
$x^2 + 7 = y^4$ holds if and only if $x = 3$ and $y = 2$. -/
theorem sq_add_seven_eq_pow_four_iff {x y : ℕ} :
    x ^ 2 + 7 = y ^ 4 ↔ x = 3 ∧ y = 2 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hx : 1 ≤ x := by
      by_contra hx0
      have hx_eq : x = 0 := by omega
      rw [hx_eq] at heq
      rcases le_or_gt y 1 with hy1 | hy2
      · interval_cases y <;> omega
      · have hy4 : 16 ≤ y ^ 4 := by
          calc
            16 = 2 ^ 4 := by norm_num
            _ ≤ y ^ 4 := Nat.pow_le_pow_left hy2 4
        omega
    have hndvd : ¬ 7 ∣ x := by
      intro hdvd
      have h7_y4 : 7 ∣ y ^ 4 := by
        rw [← heq]
        exact Nat.dvd_add (hdvd.trans (dvd_pow_self x (by decide))) (dvd_refl 7)
      have h7_y : 7 ∣ y := Nat.prime_seven.dvd_of_dvd_pow h7_y4
      obtain ⟨m, rfl⟩ := hdvd
      obtain ⟨n, rfl⟩ := h7_y
      have h49 : 49 * m ^ 2 + 7 = 49 * (49 * n ^ 4) := by
        calc
          49 * m ^ 2 + 7 = (7 * m) ^ 2 + 7 := by ring
          _ = (7 * n) ^ 4 := heq
          _ = 49 * (49 * n ^ 4) := by ring
      omega
    have hfac := sq_eq_add_one_of_sq_add_prime_pow_eq_pow_four Nat.prime_seven (by decide) hx hndvd
      (le_refl 1) (by simpa using heq)
    have hy2 : y ^ 2 = 4 := by omega
    have hy_le : y ≤ 2 := by
      by_contra hgt
      have hy9 : 9 ≤ y ^ 2 := by
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases y <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Sharpness of $q \ne 2$ in `PaperLib.Nat.sq_eq_add_one_of_sq_add_prime_pow_eq_pow_four`: at the
even prime $q = 2$, $7^2 + 2^5 = 3^4$ satisfies $1 \le 7$, $2 \nmid 7$, and $1 \le 5$, yet
$3^2 \ne 7 + 1$. -/
theorem sharpness_quartic_prime_power_gap_two :
    Nat.Prime 2 ∧ 1 ≤ (7 : ℕ) ∧ ¬ 2 ∣ (7 : ℕ) ∧ 1 ≤ (5 : ℕ) ∧
      (7 : ℕ) ^ 2 + 2 ^ 5 = 3 ^ 4 ∧ (3 : ℕ) ^ 2 ≠ 7 + 1 := by
  norm_num

/-- Sharpness of $1 \le x$ in `PaperLib.Nat.bennett_siksek_prime_power_gap`: at $x = 0$, every
$m \ge 1$ satisfies $1 \le 3 m$, $0^2 + 2^{3 m} = (2^m)^3$, and $(2, 3 m, 2^m, 3)$ is outside
`PaperLib.Nat.bennettSiksekTable`; in particular $(2, 3, 2, 3) \notin$
`PaperLib.Nat.bennettSiksekTable`. -/
theorem sharpness_prime_power_gap_zero_sq :
    (∀ m : ℕ, 1 ≤ m →
      1 ≤ 3 * m ∧ 0 ^ 2 + 2 ^ (3 * m) = (2 ^ m) ^ 3 ∧
        (2, 3 * m, 2 ^ m, 3) ∉ bennettSiksekTable) ∧
      (2, 3, 2, 3) ∉ bennettSiksekTable := by
  have hfam : ∀ m : ℕ, 1 ≤ m →
      1 ≤ 3 * m ∧ 0 ^ 2 + 2 ^ (3 * m) = (2 ^ m) ^ 3 ∧
        (2, 3 * m, 2 ^ m, 3) ∉ bennettSiksekTable := by
    intro m hm
    refine ⟨by omega, ?_, ?_⟩
    · rw [zero_pow (by decide), zero_add, mul_comm 3 m, pow_mul]
    · simp only [bennettSiksekTable_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  exact ⟨hfam, (hfam 1 (le_refl 1)).2.2⟩

/-- Sharpness of $q \nmid x$ in `PaperLib.Nat.bennett_siksek_prime_power_gap`: for every
$m \in \mathbb{N}$, $(2^{3 m + 1})^2 + 2^{6 m + 2} = (2^{2 m + 1})^3$ with $2 \mid 2^{3 m + 1}$
and $(2, 6 m + 2, 2^{2 m + 1}, 3)$ outside `PaperLib.Nat.bennettSiksekTable`; in particular, at
$m = 0$, $2^2 + 2^2 = 2^3$ and $(2, 2, 2, 3)$ is outside `PaperLib.Nat.bennettSiksekTable`. -/
theorem sharpness_prime_power_gap_dvd :
    (∀ m : ℕ,
      (2 ^ (3 * m + 1)) ^ 2 + 2 ^ (6 * m + 2) = (2 ^ (2 * m + 1)) ^ 3 ∧
        (2, 6 * m + 2, 2 ^ (2 * m + 1), 3) ∉ bennettSiksekTable) ∧
      (2, 2, 2, 3) ∉ bennettSiksekTable := by
  have hfam : ∀ m : ℕ,
      (2 ^ (3 * m + 1)) ^ 2 + 2 ^ (6 * m + 2) = (2 ^ (2 * m + 1)) ^ 3 ∧
        (2, 6 * m + 2, 2 ^ (2 * m + 1), 3) ∉ bennettSiksekTable := by
    intro m
    refine ⟨?_, ?_⟩
    · calc
        (2 ^ (3 * m + 1)) ^ 2 + 2 ^ (6 * m + 2)
            = 2 ^ ((3 * m + 1) * 2) + 2 ^ (6 * m + 2) := by rw [← pow_mul]
        _ = 2 ^ (6 * m + 2) + 2 ^ (6 * m + 2) := by rw [show (3 * m + 1) * 2 = 6 * m + 2 by omega]
        _ = 2 ^ (6 * m + 2) * 2 := by ring
        _ = 2 ^ (6 * m + 3) := by rw [← pow_succ]
        _ = 2 ^ ((2 * m + 1) * 3) := by rw [show 6 * m + 3 = (2 * m + 1) * 3 by omega]
        _ = (2 ^ (2 * m + 1)) ^ 3 := by rw [pow_mul]
    · simp only [bennettSiksekTable_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases eq_or_ne m 0 with rfl | _hm
      · norm_num
      · omega
  exact ⟨hfam, (hfam 0).2⟩

/-- Sharpness of $3 \le k$ in `PaperLib.Nat.bennett_siksek_prime_power_gap`: at exponent $k = 2$,
every $m \ge 2$ yields $3 \le 2^m - 1$, $2 \nmid (2^m - 1)$,
$(2^m - 1)^2 + 2^{m + 2} = (2^m + 1)^2$, and $(2, m + 2, 2^m + 1, 2)$ outside
`PaperLib.Nat.bennettSiksekTable`. -/
theorem sharpness_prime_power_gap_exp_two {m : ℕ} (hm : 2 ≤ m) :
    3 ≤ 2 ^ m - 1 ∧ ¬ 2 ∣ (2 ^ m - 1) ∧
      (2 ^ m - 1) ^ 2 + 2 ^ (m + 2) = (2 ^ m + 1) ^ 2 ∧
      (2, m + 2, 2 ^ m + 1, 2) ∉ bennettSiksekTable := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hm
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨t, ht⟩ := Nat.le.dest hpow
  have h2m : 2 ^ (2 + n) = 4 * t + 4 := by
    rw [pow_add, ← ht]
    ring
  have h2m2 : 2 ^ (2 + n + 2) = 16 * t + 16 := by
    rw [pow_add, h2m]
    ring
  have hsub : 2 ^ (2 + n) - 1 = 4 * t + 3 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hsub, h2m, h2m2]
    ring
  · intro hmem
    have hk := (forall_mem_bennettSiksekTable_exists_sol _ hmem).2.2.2.2.1
    dsimp only at hk
    omega

/-- Sharpness of $q < 100$ in `PaperLib.Nat.bennett_siksek_prime_power_gap`: at the prime
$q = 109 \ge 100$, $4^2 + 109^1 = 5^3$ with $109 \nmid 4$, while $(109, 1, 5, 3)$ is outside
`PaperLib.Nat.bennettSiksekTable`. -/
theorem sharpness_prime_power_gap_prime_ge_hundred :
    Nat.Prime 109 ∧ 100 ≤ 109 ∧ ¬ 109 ∣ 4 ∧ (4 : ℕ) ^ 2 + 109 ^ 1 = 5 ^ 3 ∧
      (109, 1, 5, 3) ∉ bennettSiksekTable := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hmem ↦ ?_⟩
  have hlt := (forall_mem_bennettSiksekTable_exists_sol _ hmem).2.1
  omega

/-- Non-vacuity witness under standard Lean axioms for the joint hypotheses of
`PaperLib.Nat.bennett_siksek_prime_power_gap` at the largest sporadic solution
$1405096^2 + 97^2 = 12545^3$. -/
example :
    ∃ x y q α k : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ q.Prime ∧ q < 100 ∧ 1 ≤ α ∧ 3 ≤ k ∧
      ¬ q ∣ x ∧ x ^ 2 + q ^ α = y ^ k ∧ (q, α, y, k) ∈ bennettSiksekTable :=
  ⟨1405096, 12545, 97, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by simp [bennettSiksekTable_def]⟩

/-! ### 3. Canonical Megatheorem Pillar -/

/-- **Bennett–Siksek prime-power gap theorem** (Michael A. Bennett and Samir Siksek,
*Differences between perfect powers: prime power gaps*, Algebra & Number Theory **17**, no. 10
(2023), 1789–1846, Theorem 1; DOI `10.2140/ant.2023.17.1789`): if positive integers $x, y \ge 1$,
a prime $q < 100$ with $q \nmid x$, and exponents $\alpha \ge 1$ and $k \ge 3$ satisfy
$x^2 + q^\alpha = y^k$, then $(q, \alpha, y, k)$ belongs to `PaperLib.Nat.bennettSiksekTable`. -/
megatheorem bennett_siksek_prime_power_gap
    {x y q α k : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hq : q.Prime) (hq100 : q < 100)
    (hα : 1 ≤ α) (hk : 3 ≤ k) (hndvd : ¬ q ∣ x) (heq : x ^ 2 + q ^ α = y ^ k) :
    (q, α, y, k) ∈ bennettSiksekTable

/-! ### 4. `@[megatheorem_corollary]` Consequences -/

/-- Under the standing bounds $q$ prime, $q < 100$, $\alpha \ge 1$, $y \ge 1$, and $k \ge 3$, a
quadruple $(q, \alpha, y, k)$ lies in `PaperLib.Nat.bennettSiksekTable` if and only if
$x^2 + q^\alpha = y^k$ admits a positive integer solution $x \ge 1$ not divisible by $q$. -/
@[megatheorem_corollary]
theorem mem_bennettSiksekTable_iff_exists_sol
    {q α y k : ℕ} (hq : q.Prime) (hq100 : q < 100) (hα : 1 ≤ α) (hy : 1 ≤ y) (hk : 3 ≤ k) :
    (q, α, y, k) ∈ bennettSiksekTable ↔
      ∃ x : ℕ, 1 ≤ x ∧ ¬ q ∣ x ∧ x ^ 2 + q ^ α = y ^ k :=
  ⟨fun ht ↦ (forall_mem_bennettSiksekTable_exists_sol _ ht).2.2.2.2.2,
   fun ⟨x, hx, hndvd, heq⟩ ↦
     bennett_siksek_prime_power_gap (x := x) hx hy hq hq100 hα hk hndvd heq⟩

/-- Complete characterization of membership in `PaperLib.Nat.bennettSiksekTable` for arbitrary
$(q, \alpha, y, k) \in \mathbb{N}^4$. -/
@[megatheorem_corollary]
theorem mem_bennettSiksekTable_iff {q α y k : ℕ} :
    (q, α, y, k) ∈ bennettSiksekTable ↔
      q.Prime ∧ q < 100 ∧ 1 ≤ α ∧ 1 ≤ y ∧ 3 ≤ k ∧
        ∃ x : ℕ, 1 ≤ x ∧ ¬ q ∣ x ∧ x ^ 2 + q ^ α = y ^ k :=
  ⟨fun ht ↦ forall_mem_bennettSiksekTable_exists_sol (q, α, y, k) ht,
   fun ⟨hq, hq100, hα, hy, hk, x, hx, hndvd, heq⟩ ↦
     bennett_siksek_prime_power_gap (x := x) hx hy hq hq100 hα hk hndvd heq⟩

/-- Every perfect power $y^k$ solving $x^2 + q^\alpha = y^k$ in positive integers with $q < 100$
prime, $q \nmid x$, $\alpha \ge 1$, and $k \ge 3$ belongs to the $38$-element finite set
`PaperLib.Nat.bennettSiksekPowerValues`. -/
@[megatheorem_corollary]
theorem pow_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow
    {x y q α k : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hq : q.Prime) (hq100 : q < 100)
    (hα : 1 ≤ α) (hk : 3 ≤ k) (hndvd : ¬ q ∣ x) (heq : x ^ 2 + q ^ α = y ^ k) :
    y ^ k ∈ bennettSiksekPowerValues :=
  pow_mem_bennettSiksekPowerValues (bennett_siksek_prime_power_gap hx hy hq hq100 hα hk hndvd heq)

end PaperLib.Nat

namespace PaperLib.Int

/-- **Signed integer transfer for Bennett–Siksek prime-power gaps**: for integers $x, y \in
\mathbb{Z}$, a prime $q < 100$ with $(q : \mathbb{Z}) \nmid x$, and exponents $\alpha \ge 1$ and
$k \ge 3$ satisfying $x^2 + q^\alpha = y^k$ in $\mathbb{Z}$ (allowing both $y > 0$ and $y < 0$
when $k$ is even), the quadruple $(q, \alpha, |y|, k)$ belongs to `PaperLib.Nat.bennettSiksekTable`
and $y^k = |y|^k$. -/
@[megatheorem_corollary]
theorem mem_bennettSiksekTable_of_sq_add_prime_pow_eq_pow
    {x y : ℤ} {q α k : ℕ} (hq : q.Prime) (hq100 : q < 100) (hα : 1 ≤ α) (hk : 3 ≤ k)
    (hndvd : ¬ (q : ℤ) ∣ x) (heq : x ^ 2 + (q : ℤ) ^ α = y ^ k) :
    (q, α, y.natAbs, k) ∈ PaperLib.Nat.bennettSiksekTable ∧
      y ^ k = ((y.natAbs ^ k : ℕ) : ℤ) := by
  have hx0 : x ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero (q : ℤ))
  have hx_abs : 1 ≤ x.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hx0)
  have hndvd_abs : ¬ q ∣ x.natAbs := fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
  have hqa_pos : (0 : ℤ) < (q : ℤ) ^ α := pow_pos (Int.natCast_pos.mpr hq.pos) α
  have hyk_pos : 0 < y ^ k := by
    rw [← heq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg x) hqa_pos
  have hyk_eq : y ^ k = ((y.natAbs ^ k : ℕ) : ℤ) := by
    rw [← Int.natAbs_pow]
    omega
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hyk_pos
    exact lt_irrefl 0 hyk_pos
  have hy_abs : 1 ≤ y.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy0)
  have heq_nat : x.natAbs ^ 2 + q ^ α = y.natAbs ^ k := by
    have hZ : ((x.natAbs ^ 2 + q ^ α : ℕ) : ℤ) = ((y.natAbs ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq, Nat.cast_pow, heq, hyk_eq]
    exact Int.ofNat_inj.mp hZ
  exact ⟨PaperLib.Nat.bennett_siksek_prime_power_gap hx_abs hy_abs hq hq100 hα hk hndvd_abs
    heq_nat, hyk_eq⟩

/-- For integers $x, y \in \mathbb{Z}$, a prime $q < 100$ with $(q : \mathbb{Z}) \nmid x$, and
exponents $\alpha \ge 1$ and $k \ge 3$ satisfying $x^2 + q^\alpha = y^k$ in $\mathbb{Z}$, the
value $y^k$ is the integer cast of an element of `PaperLib.Nat.bennettSiksekPowerValues`. -/
@[megatheorem_corollary]
theorem exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow
    {x y : ℤ} {q α k : ℕ} (hq : q.Prime) (hq100 : q < 100) (hα : 1 ≤ α) (hk : 3 ≤ k)
    (hndvd : ¬ (q : ℤ) ∣ x) (heq : x ^ 2 + (q : ℤ) ^ α = y ^ k) :
    ∃ m ∈ PaperLib.Nat.bennettSiksekPowerValues, y ^ k = (m : ℤ) := by
  obtain ⟨ht, hyk⟩ := mem_bennettSiksekTable_of_sq_add_prime_pow_eq_pow hq hq100 hα hk hndvd heq
  exact ⟨y.natAbs ^ k, PaperLib.Nat.pow_mem_bennettSiksekPowerValues ht, hyk⟩

end PaperLib.Int
