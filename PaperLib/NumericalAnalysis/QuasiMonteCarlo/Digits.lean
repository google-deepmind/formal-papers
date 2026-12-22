module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`b` Digit Expansions of Natural and Real Numbers

This module provides base-`b` digit expansions of natural numbers (`QMC.digit`, `QMC.digitLen`,
`QMC.nonzeroDigitPositions`) and real numbers in `[0, 1)` (`QMC.realDigit`), together with cell
constancy on `b`-adic intervals and exact recovery of finite `b`-adic expansions.

## Main declarations

- `QMC.digit`, `QMC.digitLen`, `QMC.nonzeroDigitPositions`, `QMC.realDigit`: base-`b` digits of
  natural numbers and real numbers.
- `QMC.sum_digit_mul_pow`, `QMC.digit_sum_mul_pow`, `QMC.nat_eq_of_digit_eq`: bijective base-`b`
  digit reconstruction for natural numbers.
- `QMC.realDigit_of_mem_cell`, `QMC.realDigit_sum_b_adic`, `QMC.sum_b_adic_mem_Ico`: cell
  constancy and exact recovery of finite `b`-adic expansions in `[0, 1)`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace QMC

/-- The `j`-th base-`b` digit (0-indexed) of a natural number `k`. -/
def digit (b k j : ℕ) : ℕ := (k / b ^ j) % b

/-- Number of base-`b` digits of `k`, with `digitLen b 0 = 0`. -/
def digitLen (b k : ℕ) : ℕ := if k = 0 then 0 else Nat.log b k + 1

/-- Finset of 0-indexed positions where the base-`b` expansion of `k` is nonzero. -/
def nonzeroDigitPositions (b k : ℕ) : Finset ℕ :=
  (Finset.range (digitLen b k)).filter (fun j ↦ digit b k j ≠ 0)

/-- The `a`-th base-`b` fractional digit (0-indexed, representing the `b ^ -(a + 1)` place)
of a real number `x`. -/
noncomputable def realDigit (b : ℕ) (x : ℝ) (a : ℕ) : ℕ :=
  Nat.floor (x * (b : ℝ) ^ (a + 1)) % b

lemma digit_def (b k j : ℕ) : digit b k j = (k / b ^ j) % b := rfl

lemma digitLen_def (b k : ℕ) : digitLen b k = if k = 0 then 0 else Nat.log b k + 1 := rfl

lemma nonzeroDigitPositions_def (b k : ℕ) :
    nonzeroDigitPositions b k = (Finset.range (digitLen b k)).filter (fun j ↦ digit b k j ≠ 0) :=
  rfl

lemma realDigit_def (b : ℕ) (x : ℝ) (a : ℕ) :
    realDigit b x a = Nat.floor (x * (b : ℝ) ^ (a + 1)) % b := rfl

@[simp, grind =]
lemma digit_zero (b j : ℕ) : digit b 0 j = 0 := by
  simp [digit]

@[simp, grind =]
lemma digitLen_zero (b : ℕ) : digitLen b 0 = 0 := by
  simp [digitLen]

@[simp, grind =]
lemma nonzeroDigitPositions_zero (b : ℕ) : nonzeroDigitPositions b 0 = ∅ := by
  simp [nonzeroDigitPositions]

@[simp, grind =]
lemma realDigit_zero (b a : ℕ) : realDigit b 0 a = 0 := by
  simp [realDigit]

lemma digit_lt {b : ℕ} (hb : 0 < b) (k j : ℕ) : digit b k j < b :=
  Nat.mod_lt _ hb

lemma realDigit_lt {b : ℕ} (hb : 0 < b) (x : ℝ) (a : ℕ) : realDigit b x a < b :=
  Nat.mod_lt _ hb

lemma digit_eq_zero_of_lt {b k j : ℕ} (h : k < b ^ j) : digit b k j = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

lemma lt_pow_digitLen {b k : ℕ} (hb : 1 < b) : k < b ^ digitLen b k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [digitLen, ite_eq_right_iff.2 (fun h ↦ absurd h hk)]
    exact Nat.lt_pow_succ_log_self hb k

lemma digitLen_le_of_lt_pow {b k M : ℕ} (hk : k < b ^ M) : digitLen b k ≤ M := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · rw [digitLen, ite_eq_right_iff.2 (fun h ↦ absurd h hk0)]
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hk0 hk)

lemma digit_eq_zero_of_ge_digitLen {b k j : ℕ} (hb : 1 < b) (hj : digitLen b k ≤ j) :
    digit b k j = 0 :=
  digit_eq_zero_of_lt ((lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) hj))

lemma digit_log_ne_zero {b k : ℕ} (hb : 1 < b) (hk : k ≠ 0) :
    digit b k (Nat.log b k) ≠ 0 := by
  have h1 : b ^ Nat.log b k ≤ k := Nat.pow_log_le_self b hk
  have h2 : k < b ^ (Nat.log b k + 1) := Nat.lt_pow_succ_log_self hb k
  have hpos : 0 < k / b ^ Nat.log b k := Nat.div_pos h1 (by positivity)
  have hlt : k / b ^ Nat.log b k < b := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ'] using h2
  rw [digit, Nat.mod_eq_of_lt hlt]
  omega

lemma digit_mul_pow_add {b q r m j : ℕ} (hr : r < b ^ m) :
    digit b (q * b ^ m + r) j = if j < m then digit b r j else digit b q (j - m) := by
  by_cases hb0 : b = 0
  · subst hb0
    cases m with
    | zero =>
      have hr0 : r = 0 := by simpa using hr
      subst hr0; simp [digit]
    | succ m => simp at hr
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
  split_ifs with hj
  · have hbm : b ^ m = b ^ j * b ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
    have h1 : 1 ≤ m - j := by omega
    have hbp : b ^ (m - j) = b * b ^ (m - j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    have hdiv : (q * b ^ m + r) / b ^ j = q * b ^ (m - j) + r / b ^ j := by
      rw [hbm, show q * (b ^ j * b ^ (m - j)) = b ^ j * (q * b ^ (m - j)) by ring,
        Nat.mul_add_div (Nat.pow_pos hbpos)]
    simp only [digit, hdiv, hbp]
    rw [show q * (b * b ^ (m - j - 1)) = b * (q * b ^ (m - j - 1)) by ring]
    exact Nat.mul_add_mod b _ _
  · push Not at hj
    have hbj : b ^ j = b ^ m * b ^ (j - m) := by rw [← pow_add, Nat.add_sub_of_le hj]
    have hdiv : (q * b ^ m + r) / b ^ j = q / b ^ (j - m) := by
      rw [hbj, ← Nat.div_div_eq_div_mul,
        show q * b ^ m = b ^ m * q by ring,
        Nat.mul_add_div (Nat.pow_pos hbpos), Nat.div_eq_of_lt hr, add_zero]
    simp [digit, hdiv]

lemma digit_mul_pow {b q m j : ℕ} (hb : 0 < b) :
    digit b (q * b ^ m) j = if j < m then 0 else digit b q (j - m) := by
  have h := digit_mul_pow_add (q := q) (r := 0) (m := m) (j := j) (Nat.pow_pos hb)
  simpa using h

lemma sum_digit_mul_pow {b : ℕ} (hb : 1 < b) :
    ∀ {m k : ℕ}, k < b ^ m → ∑ j ∈ Finset.range m, digit b k j * b ^ j = k
  | 0, k, hk => by
    have : k = 0 := by simpa using hk
    simp [this]
  | m + 1, k, hk => by
    rw [Finset.sum_range_succ']
    have hdiv : k / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hk
    have hih := sum_digit_mul_pow hb hdiv
    have hstep : ∀ j, digit b k (j + 1) * b ^ (j + 1) = (digit b (k / b) j * b ^ j) * b := by
      intro j
      simp only [digit, pow_succ', Nat.div_div_eq_div_mul]
      ring
    simp_rw [hstep, ← Finset.sum_mul, hih]
    simp only [digit, pow_zero, Nat.div_one, mul_one]
    linarith [Nat.div_add_mod k b]

lemma sum_lt_pow_of_digits_lt {b : ℕ} (hb : 0 < b) :
    ∀ {m : ℕ} {g : ℕ → ℕ}, (∀ j < m, g j < b) → ∑ j ∈ Finset.range m, g j * b ^ j < b ^ m
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_lt_pow_of_digits_lt hb (m := m) (fun j hj ↦ hg j (by omega))
    have h2 := hg m (Nat.lt_succ_self m)
    nlinarith [Nat.pow_pos hb (n := m)]

lemma digit_sum_mul_pow {b : ℕ} (hb : 0 < b) :
    ∀ {m : ℕ} {g : ℕ → ℕ}, (∀ j < m, g j < b) → ∀ {r : ℕ}, r < m →
      digit b (∑ j ∈ Finset.range m, g j * b ^ j) r = g r
  | 0, _, _, _, hr => by omega
  | m + 1, g, hg, r, hr => by
    rw [Finset.sum_range_succ, add_comm]
    have hsum_lt := sum_lt_pow_of_digits_lt hb (m := m) (fun j hj ↦ hg j (by omega))
    rw [digit_mul_pow_add hsum_lt]
    split_ifs with hlt
    · exact digit_sum_mul_pow hb (fun j hj ↦ hg j (by omega)) hlt
    · have hrm : r = m := by omega
      subst hrm
      simp [digit, Nat.mod_eq_of_lt (hg r (Nat.lt_succ_self r))]

lemma nat_eq_of_digit_eq {b k₁ k₂ : ℕ} (hb : 1 < b) (h : ∀ j, digit b k₁ j = digit b k₂ j) :
    k₁ = k₂ := by
  let M := max (digitLen b k₁) (digitLen b k₂)
  have h1 : k₁ < b ^ M :=
    (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : k₂ < b ^ M :=
    (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [← sum_digit_mul_pow hb h1, ← sum_digit_mul_pow hb h2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

lemma mem_nonzeroDigitPositions {b k j : ℕ} (hb : 1 < b) :
    j ∈ nonzeroDigitPositions b k ↔ digit b k j ≠ 0 := by
  simp only [nonzeroDigitPositions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hne
  by_contra hge
  push Not at hge
  exact hne (digit_eq_zero_of_ge_digitLen hb hge)

/-- On the `b`-adic cell `[c / b^M, (c + 1) / b^M)`, the first `M` fractional digits are constant
and equal to the reversed base-`b` digits of `c`. -/
lemma realDigit_of_mem_cell {b M c a : ℕ} (hb : 1 < b) (ha : a < M) {x : ℝ}
    (hx1 : (c : ℝ) / (b : ℝ) ^ M ≤ x) (hx2 : x < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ M) :
    realDigit b x a = digit b c (M - 1 - a) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hpow : (b : ℝ) ^ M = (b : ℝ) ^ (a + 1) * (b : ℝ) ^ (M - 1 - a) := by
    rw [← pow_add]; congr 1; omega
  have hbp : (0 : ℝ) < (b : ℝ) ^ (M - 1 - a) := by positivity
  have hba : (0 : ℝ) < (b : ℝ) ^ (a + 1) := by positivity
  have hlo : (c : ℝ) / (b : ℝ) ^ (M - 1 - a) ≤ x * (b : ℝ) ^ (a + 1) := by
    rw [div_le_iff₀ hbp]
    calc (c : ℝ) = (c : ℝ) / (b : ℝ) ^ M * (b : ℝ) ^ M := by field_simp
      _ ≤ x * (b : ℝ) ^ M := mul_le_mul_of_nonneg_right hx1 (by positivity)
      _ = x * (b : ℝ) ^ (a + 1) * (b : ℝ) ^ (M - 1 - a) := by rw [hpow]; ring
  have hhi : x * (b : ℝ) ^ (a + 1) < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ (M - 1 - a) := by
    rw [lt_div_iff₀ hbp]
    calc x * (b : ℝ) ^ (a + 1) * (b : ℝ) ^ (M - 1 - a)
        = x * (b : ℝ) ^ M := by rw [hpow]; ring
      _ < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ M * (b : ℝ) ^ M :=
          mul_lt_mul_of_pos_right hx2 (by positivity)
      _ = ((c + 1 : ℕ) : ℝ) := by field_simp
  set d := b ^ (M - 1 - a)
  have hdpos : 0 < d := by positivity
  have hfl : Nat.floor (x * (b : ℝ) ^ (a + 1)) = c / d := by
    rw [Nat.floor_eq_iff (le_trans (by positivity) hlo)]
    constructor
    · calc ((c / d : ℕ) : ℝ)
          ≤ (c : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hdpos)]
            exact_mod_cast Nat.div_mul_le_self c d
        _ = (c : ℝ) / (b : ℝ) ^ (M - 1 - a) := by push_cast [d]; rfl
        _ ≤ x * (b : ℝ) ^ (a + 1) := hlo
    · calc x * (b : ℝ) ^ (a + 1)
          < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ (M - 1 - a) := hhi
        _ = ((c + 1 : ℕ) : ℝ) / (d : ℝ) := by push_cast [d]; rfl
        _ ≤ ((c / d : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ (by exact_mod_cast hdpos)]
            have hlt : c + 1 ≤ (c / d + 1) * d := by
              have := Nat.lt_mul_div_succ c hdpos
              nlinarith
            exact_mod_cast hlt
  simp only [realDigit, digit, hfl, d]

/-- Exact recovery of finite base-`b` digit expansions `∑ r < M, ξ r / b ^ (r + 1)`. -/
lemma realDigit_sum_b_adic {b M : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ)
    (hξ : ∀ a < M, ξ a < b) (hξ0 : ∀ a ≥ M, ξ a = 0) (a : ℕ) :
    realDigit b (∑ r ∈ Finset.range M, (ξ r : ℝ) / (b : ℝ) ^ (r + 1)) a = ξ a := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set x : ℝ := ∑ r ∈ Finset.range M, (ξ r : ℝ) / (b : ℝ) ^ (r + 1)
  have hx_mul : x * (b : ℝ) ^ (a + 1) =
      ∑ r ∈ Finset.range M, (ξ r : ℝ) * ((b : ℝ) ^ (a + 1) / (b : ℝ) ^ (r + 1)) := by
    simp only [x, Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc]
  by_cases ha : a < M
  · have hsplit : Finset.range M = Finset.range (a + 1) ∪ Finset.Ico (a + 1) M := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ico (a + 1) M) :=
      Finset.disjoint_left.2 fun r hr1 hr2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    let intPart : ℕ := ∑ r ∈ Finset.range (a + 1), ξ r * b ^ (a - r)
    let tail : ℝ := ∑ r ∈ Finset.Ico (a + 1) M, (ξ r : ℝ) / (b : ℝ) ^ (r - a)
    have heq : x * (b : ℝ) ^ (a + 1) = (intPart : ℝ) + tail := by
      rw [hx_mul, hsplit, Finset.sum_union hdisj]
      congr 1
      · simp only [intPart, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hpow : (b : ℝ) ^ (a + 1) / (b : ℝ) ^ (r + 1) = (b : ℝ) ^ (a - r) := by
          rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
        rw [hpow]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hpow : (b : ℝ) ^ (a + 1) / (b : ℝ) ^ (r + 1) = 1 / (b : ℝ) ^ (r - a) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
        rw [hpow, mul_one_div]
    have htail_nonneg : 0 ≤ tail := Finset.sum_nonneg fun r _ ↦ by positivity
    have htail_lt_one : tail < 1 := by
      have hle : tail ≤ ∑ r ∈ Finset.Ico (a + 1) M, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r - a) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        gcongr
        exact_mod_cast Nat.le_sub_one_of_lt (hξ r hr.2)
      have hgeom : ∑ r ∈ Finset.Ico (a + 1) M, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r - a) =
          1 - 1 / (b : ℝ) ^ (M - 1 - a) := by
        have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        have hshift :
            ∑ r ∈ Finset.Ico (a + 1) M, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r - a) =
              ∑ t ∈ Finset.range (M - 1 - a), (1 / (b : ℝ) ^ t - 1 / (b : ℝ) ^ (t + 1)) := by
          refine Finset.sum_nbij (fun r ↦ r - (a + 1)) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h
            simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
            dsimp at h; omega
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_range] at ht
            exact ⟨t + (a + 1), by simp only [Finset.mem_coe, Finset.mem_Ico]; omega,
              by dsimp; omega⟩
          · intro r hr
            rw [Finset.mem_Ico] at hr
            have hidx : r - a = (r - (a + 1)) + 1 := by omega
            rw [hidx, hsub, pow_succ]
            field_simp
        rw [hshift, Finset.sum_range_sub']
        simp
      have hpos : (0 : ℝ) < 1 / (b : ℝ) ^ (M - 1 - a) := by positivity
      linarith
    have hfl : Nat.floor (x * (b : ℝ) ^ (a + 1)) = intPart := by
      rw [Nat.floor_eq_iff (by linarith [show (0 : ℝ) ≤ intPart from Nat.cast_nonneg _])]
      exact ⟨by linarith, by linarith⟩
    have hmod : intPart % b = ξ a := by
      have hsplit2 : intPart = (∑ r ∈ Finset.range a, ξ r * b ^ (a - r)) + ξ a := by
        simp only [intPart, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hdvd : b ∣ ∑ r ∈ Finset.range a, ξ r * b ^ (a - r) := by
        refine Finset.dvd_sum fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        exact dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
      obtain ⟨q, hq⟩ := hdvd
      rw [hsplit2, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (hξ a ha)]
    rw [realDigit, hfl, hmod]
  · push Not at ha
    have hzero : ξ a = 0 := hξ0 a ha
    let intPart : ℕ := ∑ r ∈ Finset.range M, ξ r * b ^ (a - r)
    have heq : x * (b : ℝ) ^ (a + 1) = (intPart : ℝ) := by
      rw [hx_mul]
      simp only [intPart, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hpow : (b : ℝ) ^ (a + 1) / (b : ℝ) ^ (r + 1) = (b : ℝ) ^ (a - r) := by
        rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
      rw [hpow]
    have hdvd : b ∣ intPart := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
    rw [realDigit, heq, Nat.floor_natCast, Nat.mod_eq_zero_of_dvd hdvd, hzero]

/-- Any finite base-`b` digit expansion lies in `[0, 1)`. -/
lemma sum_b_adic_mem_Ico {b M : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ) (hξ : ∀ a < M, ξ a < b) :
    ∑ r ∈ Finset.range M, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) ∈ Set.Ico (0 : ℝ) 1 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine ⟨Finset.sum_nonneg fun r _ ↦ by positivity, ?_⟩
  have hle : ∑ r ∈ Finset.range M, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) ≤
      ∑ r ∈ Finset.range M, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + 1) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    gcongr
    exact_mod_cast Nat.le_sub_one_of_lt (hξ r (Finset.mem_range.1 hr))
  have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have htele : ∑ r ∈ Finset.range M, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + 1) =
      1 - 1 / (b : ℝ) ^ M := by
    have : ∀ r, ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + 1) =
        1 / (b : ℝ) ^ r - 1 / (b : ℝ) ^ (r + 1) := by
      intro r; rw [hsub, pow_succ]; field_simp
    simp_rw [this, Finset.sum_range_sub']
    simp
  have hpos : (0 : ℝ) < 1 / (b : ℝ) ^ M := by positivity
  linarith

end QMC
