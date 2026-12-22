module

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Height-Weighted Łukasiewicz Paths and Height-0 Generating Series

Height-sensitive weights, small-length path classifications, nesting step-count formulas, and
height-$0$ horizontal-step generating series deformations for Łukasiewicz lattice paths over
arbitrary commutative semirings and rings.

## Main declarations

- `LukasiewiczPath.horizCountAt_nest_zero`, `LukasiewiczPath.horizCountAt_nest_succ`,
  `LukasiewiczPath.upCount_nest`, `LukasiewiczPath.downCountFrom_nest_one`,
  `LukasiewiczPath.downCountFrom_nest_add_two`, `LukasiewiczPath.horizTwo`,
  `LukasiewiczPath.sum_lukasiewiczPath_two`, `LukasiewiczPath.sum_lukasiewiczPath_three`:
  nesting step-count formulas and explicit path enumerations for lengths $2$ and $3$.
- `LukasiewiczPath.weight`, `LukasiewiczPath.weight_append`, `LukasiewiczPath.weight_hookPath`,
  `LukasiewiczPath.weight_zeroHorizDecompEquiv`: height-sensitive multiplicative path weights and
  factorization across `LukasiewiczPath.zeroHorizDecompEquiv`.
- `PowerSeries.lukasiewiczWeightSeries`, `PowerSeries.lukasiewiczWeightSeries_update_zero_mul`,
  `PowerSeries.lukasiewiczWeightSeries_update_zero_sub`,
  `PowerSeries.coeff_lukasiewiczWeightSeries_update_zero_sub`,
  `PowerSeries.coeff_lukasiewiczWeightSeries_mul_subst_inv_add_one`: height-sensitive generating
  series, height-$0$ horizontal-step shift identity, and $\mathbb{Q}$-algebra divided-difference
  deformation formula.
-/

public section

open Finset
open scoped PowerSeries

/-! ### Nesting step counts and small-length path classifications -/

namespace LukasiewiczPath

variable {ℓ k : ℕ}

private theorem card_filter_nest (P : Fin (k + 2) → Prop) [DecidablePred P] :
    #{i : Fin (k + 2) | P i} =
      (if P 0 then 1 else 0) + #{i : Fin k | P i.castSucc.succ} +
        (if P (Fin.last (k + 1)) then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last,
    Finset.card_filter]
  exact (add_assoc (if P 0 then 1 else 0) _ (if P (Fin.last (k + 1)) then 1 else 0)).symm

/-- A nested Łukasiewicz path `q.nest` has no horizontal steps at height `0`. -/
@[simp]
theorem horizCountAt_nest_zero (q : LukasiewiczPath k) : q.nest.horizCountAt 0 = 0 := by
  rw [horizCountAt_def, card_filter_nest]
  have hmid : #{i : Fin k | q.nest.prefixHeight i.castSucc.succ = 0 ∧
      q.nest.steps i.castSucc.succ = 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hht, _⟩
    have hp := q.prefixHeight_nest_succ i.isLt.le
    rw [Fin.val_succ, Fin.val_castSucc] at hht; omega
  rw [ite_eq_right (by simp), hmid, ite_eq_right (by simp)]

/-- Nesting shifts horizontal step counts upward by `1` in height. -/
@[simp]
theorem horizCountAt_nest_succ (q : LukasiewiczPath k) (h : ℕ) :
    q.nest.horizCountAt (h + 1) = q.horizCountAt h := by
  rw [horizCountAt_def, horizCountAt_def, card_filter_nest,
    ite_eq_right (by simp), ite_eq_right (by simp), zero_add, add_zero]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, steps_nest_succ_castSucc]
  have hp := q.prefixHeight_nest_succ i.isLt.le
  rw [Fin.val_succ, Fin.val_castSucc]; omega

/-- Nesting adds exactly one step of size `1` and preserves all other nonnegative step counts. -/
@[simp]
theorem upCount_nest (q : LukasiewiczPath k) (j : ℕ) :
    q.nest.upCount j = (if j = 1 then 1 else 0) + q.upCount j := by
  have hlast : ¬(q.nest.steps (Fin.last (k + 1)) = (j : ℤ)) := by simp
  rw [upCount_def, upCount_def, card_filter_nest, ite_eq_right hlast, add_zero]
  congr 1
  · by_cases hj : j = 1 <;> simp [hj, eq_comm]
  · congr 1; ext i; simp

/-- A nested path has no down steps from height `0`. -/
@[simp]
theorem downCountFrom_nest_zero (q : LukasiewiczPath k) : q.nest.downCountFrom 0 = 0 :=
  q.nest.downCountFrom_zero

/-- A nested path has exactly one down step from height `1` (its final step). -/
@[simp]
theorem downCountFrom_nest_one (q : LukasiewiczPath k) : q.nest.downCountFrom 1 = 1 := by
  rw [downCountFrom_def, card_filter_nest]
  have hlast : q.nest.prefixHeight (Fin.last (k + 1)) = 1 ∧
      q.nest.steps (Fin.last (k + 1)) = -1 :=
    ⟨by rw [Fin.val_last, q.prefixHeight_nest_succ le_rfl, q.prefixHeight_self],
      steps_nest_last q⟩
  have hmid : #{i : Fin k | q.nest.prefixHeight i.castSucc.succ = 1 ∧
      q.nest.steps i.castSucc.succ = -1} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hht, hst⟩
    rw [steps_nest_succ_castSucc] at hst
    have hge := q.one_le_prefixHeight_of_step_eq_neg_one i hst
    have hp := q.prefixHeight_nest_succ i.isLt.le
    rw [Fin.val_succ, Fin.val_castSucc] at hht; omega
  rw [ite_eq_right (by simp), hmid, ite_eq_left hlast]

/-- Nesting shifts down-step counts from heights `≥ 1` upward by `1` in height. -/
@[simp]
theorem downCountFrom_nest_add_two (q : LukasiewiczPath k) (h : ℕ) :
    q.nest.downCountFrom (h + 2) = q.downCountFrom (h + 1) := by
  rw [downCountFrom_def, downCountFrom_def, card_filter_nest]
  have hlast : ¬(q.nest.prefixHeight (Fin.last (k + 1)) = h + 2 ∧
      q.nest.steps (Fin.last (k + 1)) = -1) := by
    rw [Fin.val_last, q.prefixHeight_nest_succ le_rfl, q.prefixHeight_self]; omega
  rw [ite_eq_right (by simp), ite_eq_right hlast, zero_add, add_zero]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, steps_nest_succ_castSucc]
  have hp := q.prefixHeight_nest_succ i.isLt.le
  rw [Fin.val_succ, Fin.val_castSucc]; omega

/-- Every Łukasiewicz path of length `ℓ + 1` has initial step `0 ≤ steps 0`. -/
theorem steps_zero_nonneg (p : LukasiewiczPath (ℓ + 1)) : 0 ≤ p.steps 0 := by
  simpa using p.prefix_nonneg 1 (Nat.succ_le_succ (Nat.zero_le ℓ))

/-- The horizontal Łukasiewicz path `(0, 0)` of length `2`. -/
@[expose] def horizTwo : LukasiewiczPath 2 := horizOne.append horizOne

/-- Unfolding formula for `LukasiewiczPath.horizTwo`. -/
theorem horizTwo_def : horizTwo = horizOne.append horizOne := rfl

@[simp]
theorem horizTwo_steps (i : Fin 2) : horizTwo.steps i = 0 := by
  fin_cases i
  · exact steps_append_castAdd horizOne horizOne 0
  · exact steps_append_natAdd horizOne horizOne 0

/-- Every Łukasiewicz path of length `2` is either `horizTwo` `(0, 0)` or `hookPath 2` `(1, -1)`. -/
theorem eq_horizTwo_or_hookPath (p : LukasiewiczPath 2) :
    p = horizTwo ∨ p = hookPath 2 (by omega) := by
  have h0_nn : 0 ≤ p.steps 0 := p.steps_zero_nonneg
  have h0_le : p.steps 0 ≤ 1 := by simpa using p.steps_le_sub_one_sub 0
  have hsum : p.steps 0 + p.steps 1 = 0 := by simpa [Fin.sum_univ_two] using p.final_zero
  rcases (show p.steps 0 = 0 ∨ p.steps 0 = 1 by omega) with h0 | h1
  · left; ext i; fin_cases i
    · simpa [horizTwo_steps] using h0
    · change p.steps 1 = horizTwo.steps 1; rw [horizTwo_steps]; omega
  · right; ext i; fin_cases i
    · change p.steps 0 = (hookPath 2 (by omega)).steps ⟨0, by omega⟩
      rw [hookPath_steps_zero]; omega
    · change p.steps 1 = (hookPath 2 (by omega)).steps 1
      rw [hookPath_steps_of_pos (by omega) (by decide)]; omega

/-- Explicit two-term evaluation of any sum over `LukasiewiczPath 2`. -/
theorem sum_lukasiewiczPath_two {M : Type*} [AddCommMonoid M] (g : LukasiewiczPath 2 → M) :
    ∑ p : LukasiewiczPath 2, g p = g horizTwo + g (hookPath 2 (by omega)) := by
  have hne : horizTwo ≠ hookPath 2 (by omega) := fun h ↦ by
    have := congrArg (fun p ↦ p.steps ⟨0, by omega⟩) h
    rw [horizTwo_steps, hookPath_steps_zero] at this; omega
  have huniv : (Finset.univ : Finset (LukasiewiczPath 2)) = {horizTwo, hookPath 2 (by omega)} := by
    ext p; simp [eq_horizTwo_or_hookPath p]
  rw [huniv, Finset.sum_pair hne]

private theorem eq_of_steps_zero_one {p q : LukasiewiczPath 3}
    (h0 : p.steps 0 = q.steps 0) (h1 : p.steps 1 = q.steps 1) : p = q := by
  have hp : p.steps 0 + p.steps 1 + p.steps 2 = 0 := by
    simpa [Fin.sum_univ_three] using p.final_zero
  have hq : q.steps 0 + q.steps 1 + q.steps 2 = 0 := by
    simpa [Fin.sum_univ_three] using q.final_zero
  ext i; fin_cases i
  · exact h0
  · exact h1
  · change p.steps 2 = q.steps 2; omega

private theorem steps_three_cases (p : LukasiewiczPath 3) :
    (p.steps 0 = 0 ∧ p.steps 1 = 0) ∨ (p.steps 0 = 0 ∧ p.steps 1 = 1) ∨
    (p.steps 0 = 1 ∧ p.steps 1 = -1) ∨ (p.steps 0 = 1 ∧ p.steps 1 = 0) ∨
    (p.steps 0 = 2 ∧ p.steps 1 = -1) := by
  have h0_nn : 0 ≤ p.steps 0 := p.steps_zero_nonneg
  have h0_le : p.steps 0 ≤ 2 := by simpa using p.steps_le_sub_one_sub 0
  have h1_ge : -1 ≤ p.steps 1 := p.step_ge 1
  have h1_le : p.steps 1 ≤ 1 := by simpa using p.steps_le_sub_one_sub 1
  have h2_ge : -1 ≤ p.steps 2 := p.step_ge 2
  have hpref2 : 0 ≤ p.steps 0 + p.steps 1 := by
    have h := p.prefix_nonneg 2 (by omega); rw [Fin.sum_univ_three] at h; simpa using h
  have hsum : p.steps 0 + p.steps 1 + p.steps 2 = 0 := by
    simpa [Fin.sum_univ_three] using p.final_zero
  rcases (show p.steps 0 = 0 ∨ p.steps 0 = 1 ∨ p.steps 0 = 2 by omega) with h0 | h0 | h0
  · rcases (show p.steps 1 = 0 ∨ p.steps 1 = 1 by omega) with h1 | h1 <;> simp [h0, h1]
  · rcases (show p.steps 1 = -1 ∨ p.steps 1 = 0 by omega) with h1 | h1 <;> simp [h0, h1]
  · have h1 : p.steps 1 = -1 := by omega
    simp [h0, h1]

/-- Explicit five-term evaluation of any sum over `LukasiewiczPath 3` corresponding to the paths
`(0, 0, 0)`, `(0, 1, -1)`, `(1, -1, 0)`, `(1, 0, -1)`, and `(2, -1, -1)`. -/
theorem sum_lukasiewiczPath_three {M : Type*} [AddCommMonoid M] (g : LukasiewiczPath 3 → M) :
    ∑ p : LukasiewiczPath 3, g p =
      g (horizOne.append horizTwo) +
      g (horizOne.append (hookPath 2 (by omega))) +
      g ((hookPath 2 (by omega)).append horizOne) +
      g horizOne.nest +
      g (hookPath 3 (by omega)) := by
  let p1 : LukasiewiczPath 3 := horizOne.append horizTwo
  let p2 : LukasiewiczPath 3 := horizOne.append (hookPath 2 (by omega))
  let p3 : LukasiewiczPath 3 := (hookPath 2 (by omega)).append horizOne
  let p4 : LukasiewiczPath 3 := horizOne.nest
  let p5 : LukasiewiczPath 3 := hookPath 3 (by omega)
  have hp1 : p1.steps 0 = 0 ∧ p1.steps 1 = 0 :=
    ⟨steps_append_castAdd horizOne horizTwo 0, steps_append_natAdd horizOne horizTwo 0⟩
  have hp2 : p2.steps 0 = 0 ∧ p2.steps 1 = 1 :=
    ⟨steps_append_castAdd _ _ 0, (steps_append_natAdd horizOne (hookPath 2 (by omega)) 0).trans
      (by simpa using hookPath_steps_zero (ℓ := 2) (by omega))⟩
  have hp3 : p3.steps 0 = 1 ∧ p3.steps 1 = -1 :=
    ⟨(steps_append_castAdd (hookPath 2 (by omega)) horizOne 0).trans
        (by simpa using hookPath_steps_zero (ℓ := 2) (by omega)),
      (steps_append_castAdd (hookPath 2 (by omega)) horizOne 1).trans
        (hookPath_steps_of_pos (by omega) (by decide))⟩
  have hp4 : p4.steps 0 = 1 ∧ p4.steps 1 = 0 :=
    ⟨steps_nest_zero horizOne, steps_nest_succ_castSucc horizOne 0⟩
  have hp5 : p5.steps 0 = 2 ∧ p5.steps 1 = -1 :=
    ⟨by simpa [p5] using hookPath_steps_zero (ℓ := 3) (by omega),
      hookPath_steps_of_pos (by omega) (by decide)⟩
  have huniv : (Finset.univ : Finset (LukasiewiczPath 3)) = {p1, p2, p3, p4, p5} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases steps_three_cases p with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (eq_of_steps_zero_one (a.trans hp1.1.symm) (b.trans hp1.2.symm))
    · exact Or.inr (Or.inl (eq_of_steps_zero_one (a.trans hp2.1.symm) (b.trans hp2.2.symm)))
    · exact Or.inr (Or.inr (Or.inl
        (eq_of_steps_zero_one (a.trans hp3.1.symm) (b.trans hp3.2.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (eq_of_steps_zero_one (a.trans hp4.1.symm) (b.trans hp4.2.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (eq_of_steps_zero_one (a.trans hp5.1.symm) (b.trans hp5.2.symm)))))
  have h1 : p1 ∉ ({p2, p3, p4, p5} : Finset (LukasiewiczPath 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrArg (·.steps 1) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega⟩
  have h2 : p2 ∉ ({p3, p4, p5} : Finset (LukasiewiczPath 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrArg (·.steps 0) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega⟩
  have h3 : p3 ∉ ({p4, p5} : Finset (LukasiewiczPath 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrArg (·.steps 1) h; omega,
      fun h ↦ by have := congrArg (·.steps 0) h; omega⟩
  have h4 : p4 ≠ p5 := fun h ↦ by have := congrArg (·.steps 0) h; omega
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_pair h4]; abel

/-! ### Height-sensitive weights on Łukasiewicz paths -/

section Weights

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {ℓ ℓ₁ ℓ₂ : ℕ}

/-- The **height-sensitive weight** of `p : LukasiewiczPath ℓ` assigning `wHoriz h` to horizontal
steps at height `h ≥ 0`, `wUp j` to strict up steps `(1, j)` (`j ≥ 1`), and `wDown h` to down
steps `(1, -1)` from height `h ≥ 1`. -/
@[expose] def weight (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ) : R :=
  (∏ h ∈ Finset.range ℓ, wHoriz h ^ p.horizCountAt h) *
    (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
    (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)

/-- Unfolding formula for `LukasiewiczPath.weight`. -/
theorem weight_def (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.weight wHoriz wUp wDown =
      (∏ h ∈ Finset.range ℓ, wHoriz h ^ p.horizCountAt h) *
        (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
        (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h) := rfl

private theorem weight_eq_prod_of_le (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ)
    {N : ℕ} (hN : ℓ ≤ N) :
    p.weight wHoriz wUp wDown =
      (∏ h ∈ Finset.range N, wHoriz h ^ p.horizCountAt h) *
        (∏ j ∈ Finset.Icc 1 N, wUp j ^ p.upCount j) *
        (∏ h ∈ Finset.Icc 1 N, wDown h ^ p.downCountFrom h) := by
  rw [weight_def]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_subset (Finset.range_mono hN) fun h _ hnot ↦ ?_
    rw [p.horizCountAt_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hnot)), pow_zero]
  · refine Finset.prod_subset (Finset.Icc_subset_Icc_right hN) fun j hj hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hj hnot
    rw [p.upCount_eq_zero_of_le (hnot hj.1).le, pow_zero]
  · refine Finset.prod_subset (Finset.Icc_subset_Icc_right hN) fun h hh hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hh hnot
    rw [p.downCountFrom_eq_zero_of_lt (hnot hh.1), pow_zero]

/-- Separating the height-`0` horizontal-step weight from heights `≥ 1`. -/
theorem weight_eq_mul_Ico (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.weight wHoriz wUp wDown =
      wHoriz 0 ^ p.horizCountAt 0 *
        ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
          (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
          (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)) := by
  rw [weight_def]
  cases ℓ with
  | zero => obtain rfl : p = empty := Subsingleton.elim p empty; simp
  | succ m =>
    have hr : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.prod_insert (by simp)]; ring

@[simp, grind =]
theorem weight_empty (wHoriz wUp wDown : ℕ → R) : empty.weight wHoriz wUp wDown = 1 := by
  simp [weight_def]

@[simp, grind =]
theorem weight_horizOne (wHoriz wUp wDown : ℕ → R) :
    horizOne.weight wHoriz wUp wDown = wHoriz 0 := by simp [weight_def]

@[simp]
theorem weight_cast (h : ℓ₁ = ℓ₂) (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).weight wHoriz wUp wDown = p.weight wHoriz wUp wDown := by subst h; rfl

@[simp]
theorem weight_append (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ₁)
    (q : LukasiewiczPath ℓ₂) :
    (p.append q).weight wHoriz wUp wDown =
      p.weight wHoriz wUp wDown * q.weight wHoriz wUp wDown := by
  rw [p.weight_eq_prod_of_le wHoriz wUp wDown (Nat.le_add_right ℓ₁ ℓ₂),
    q.weight_eq_prod_of_le wHoriz wUp wDown (Nat.le_add_left ℓ₂ ℓ₁), weight_def]
  have h1 : (∏ h ∈ Finset.range (ℓ₁ + ℓ₂), wHoriz h ^ (p.append q).horizCountAt h) =
      (∏ h ∈ Finset.range (ℓ₁ + ℓ₂), wHoriz h ^ p.horizCountAt h) *
        ∏ h ∈ Finset.range (ℓ₁ + ℓ₂), wHoriz h ^ q.horizCountAt h := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [horizCountAt_append, pow_add]
  have h2 : (∏ j ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wUp j ^ (p.append q).upCount j) =
      (∏ j ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wUp j ^ p.upCount j) *
        ∏ j ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wUp j ^ q.upCount j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [upCount_append, pow_add]
  have h3 : (∏ h ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wDown h ^ (p.append q).downCountFrom h) =
      (∏ h ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wDown h ^ p.downCountFrom h) *
        ∏ h ∈ Finset.Icc 1 (ℓ₁ + ℓ₂), wDown h ^ q.downCountFrom h := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [downCountFrom_append, pow_add]
  rw [h1, h2, h3]; ring

@[simp, grind =]
theorem weight_horizTwo (wHoriz wUp wDown : ℕ → R) :
    horizTwo.weight wHoriz wUp wDown = wHoriz 0 ^ 2 := by
  rw [horizTwo_def, weight_append, weight_horizOne, sq]

@[simp]
theorem weight_horizOne_nest (wHoriz wUp wDown : ℕ → R) :
    horizOne.nest.weight wHoriz wUp wDown = wHoriz 1 * wUp 1 * wDown 1 := by
  rw [weight_def]
  have hi : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hi]
  simp [Finset.prod_range_succ]

theorem weight_hookPath {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (wHoriz wUp wDown : ℕ → R) :
    (hookPath ℓ (by omega)).weight wHoriz wUp wDown =
      wUp (ℓ - 1) * ∏ h ∈ Finset.Icc 1 (ℓ - 1), wDown h := by
  rw [weight_def]
  have h1 : (∏ h ∈ Finset.range ℓ, wHoriz h ^ (hookPath ℓ (by omega)).horizCountAt h) = 1 :=
    Finset.prod_eq_one fun h _ ↦ by rw [horizCountAt_hookPath hℓ, pow_zero]
  have h2 : (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ (hookPath ℓ (by omega)).upCount j) = wUp (ℓ - 1) := by
    rw [Finset.prod_eq_single (ℓ - 1)]
    · rw [upCount_hookPath_pred, pow_one]
    · intro j _ hj; rw [upCount_hookPath_ne hℓ hj, pow_zero]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
  have h3 : (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ (hookPath ℓ (by omega)).downCountFrom h) =
      ∏ h ∈ Finset.Icc 1 (ℓ - 1), wDown h := by
    have hsub : Finset.Icc 1 (ℓ - 1) ⊆ Finset.Icc 1 ℓ := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.prod_subset hsub]
    · exact Finset.prod_congr rfl fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        rw [downCountFrom_hookPath_of_mem (by omega) hh.1 hh.2, pow_one]
    · intro h hh hnot
      rw [Finset.mem_Icc] at hh hnot
      rw [downCountFrom_hookPath_of_not_mem (by omega) (Or.inr (by omega)), pow_zero]
  rw [h1, h2, h3, one_mul]

theorem map_weight (φ : R →+* S) (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ) :
    φ (p.weight wHoriz wUp wDown) = p.weight (φ ∘ wHoriz) (φ ∘ wUp) (φ ∘ wDown) := by
  simp [weight_def]

/-- Multiplicative factorization of `LukasiewiczPath.weight` across the height-`0` horizontal-step
decomposition `LukasiewiczPath.zeroHorizDecompEquiv`. -/
theorem weight_zeroHorizDecompEquiv (wHoriz wUp wDown : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.weight wHoriz wUp wDown =
      wHoriz 0 ^ p.horizCountAt 0 *
        ∏ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
          ((zeroHorizDecompEquiv ℓ p).2.2 a).val.weight (Function.update wHoriz 0 0) wUp wDown := by
  have hq_wt : ∀ a : Fin ((zeroHorizDecompEquiv ℓ p).1 + 1),
      ((zeroHorizDecompEquiv ℓ p).2.2 a).val.weight (Function.update wHoriz 0 0) wUp wDown =
        (∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ ((zeroHorizDecompEquiv ℓ p).2.2 a).val.horizCountAt h) *
          (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ ((zeroHorizDecompEquiv ℓ p).2.2 a).val.upCount j) *
          (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^
              ((zeroHorizDecompEquiv ℓ p).2.2 a).val.downCountFrom h) :=
    fun a ↦ by
      have hsub_le : (zeroHorizDecompEquiv ℓ p).2.1.val a ≤ ℓ := by
        have hsum := (zeroHorizDecompEquiv ℓ p).2.1.property
        have ha := Finset.single_le_sum (f := (zeroHorizDecompEquiv ℓ p).2.1.val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        omega
      rw [weight_eq_mul_Ico, ((zeroHorizDecompEquiv ℓ p).2.2 a).property, pow_zero, one_mul]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · rw [Finset.prod_congr rfl fun h hh ↦ by
          rw [Function.update_of_ne (by simp only [Finset.mem_Ico] at hh; omega)]]
        refine Finset.prod_subset (Finset.Ico_subset_Ico_right hsub_le) fun h hh hnot ↦ ?_
        simp only [Finset.mem_Ico, not_and, not_lt] at hh hnot
        rw [((zeroHorizDecompEquiv ℓ p).2.2 a).val.horizCountAt_eq_zero_of_le (hnot hh.1), pow_zero]
      · refine Finset.prod_subset (Finset.Icc_subset_Icc_right hsub_le) fun j hj hnot ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hj hnot
        rw [((zeroHorizDecompEquiv ℓ p).2.2 a).val.upCount_eq_zero_of_le (hnot hj.1).le, pow_zero]
      · refine Finset.prod_subset (Finset.Icc_subset_Icc_right hsub_le) fun h hh hnot ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hh hnot
        rw [((zeroHorizDecompEquiv ℓ p).2.2 a).val.downCountFrom_eq_zero_of_lt
            (hnot hh.1), pow_zero]
  rw [weight_eq_mul_Ico]
  congr 1
  simp_rw [hq_wt, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun h hh ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, p.horizCountAt_zeroHorizDecompEquiv (Finset.mem_Ico.mp hh).1]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Finset.prod_pow_eq_pow_sum, p.upCount_zeroHorizDecompEquiv j, ite_eq_right hj0, zero_add]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, p.downCountFrom_zeroHorizDecompEquiv h]

end Weights

end LukasiewiczPath

/-! ### Height-sensitive generating series and height-0 horizontal-step deformation -/

namespace PowerSeries

private theorem coeff_mul_subst_mul_X' {R : Type*} [CommRing R] (A G W : R⟦X⟧) (ℓ : ℕ) :
    coeff ℓ (A * G.subst (X * W)) =
      ∑ s ∈ Finset.range (ℓ + 1), coeff s G * coeff ℓ (A * (X * W) ^ s) := by
  have hXW : HasSubst (X * W) := .of_constantCoeff_zero' (by simp)
  have htrunc : coeff ℓ (A * G.subst (X * W)) =
      coeff ℓ (A * ∑ s ∈ Finset.range (ℓ + 1), C (coeff s G) * (X * W) ^ s) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    congr 1
    have hb : ab.2 ≤ ℓ := (Finset.mem_antidiagonal.mp hab).symm ▸ Nat.le_add_left ab.2 ab.1
    rw [coeff_subst' hXW, map_sum, finsum_eq_sum_of_support_subset (s := Finset.range (ℓ + 1))]
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_C_mul, smul_eq_mul]
    · intro s hs
      rw [Function.mem_support] at hs
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      refine hs ?_
      rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  rw [htrunc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show A * (C (coeff s G) * (X * W) ^ s) = C (coeff s G) * (A * (X * W) ^ s) by ring,
    coeff_C_mul]

section HeightZeroSeries

open LukasiewiczPath

/-- Ordinary generating series $Y_{w_{\mathrm{Horiz}}, w_{\mathrm{Up}}, w_{\mathrm{Down}}}(X)$ of
height-sensitive-weighted Łukasiewicz paths over a commutative semiring $R$. -/
@[expose] def lukasiewiczWeightSeries {R : Type*} [CommSemiring R] (wHoriz wUp wDown : ℕ → R) :
    R⟦X⟧ :=
  PowerSeries.mk fun ℓ ↦ ∑ p : LukasiewiczPath ℓ, p.weight wHoriz wUp wDown

/-- Unfolding formula for `PowerSeries.lukasiewiczWeightSeries`. -/
theorem lukasiewiczWeightSeries_def {R : Type*} [CommSemiring R] (wHoriz wUp wDown : ℕ → R) :
    lukasiewiczWeightSeries wHoriz wUp wDown =
      PowerSeries.mk fun ℓ ↦ ∑ p : LukasiewiczPath ℓ, p.weight wHoriz wUp wDown := rfl

@[simp, grind =]
theorem coeff_lukasiewiczWeightSeries {R : Type*} [CommSemiring R] (wHoriz wUp wDown : ℕ → R)
    (ℓ : ℕ) :
    coeff ℓ (lukasiewiczWeightSeries wHoriz wUp wDown) =
      ∑ p : LukasiewiczPath ℓ, p.weight wHoriz wUp wDown :=
  coeff_mk ℓ _

@[simp, grind =]
theorem constantCoeff_lukasiewiczWeightSeries {R : Type*} [CommSemiring R]
    (wHoriz wUp wDown : ℕ → R) :
    constantCoeff (lukasiewiczWeightSeries wHoriz wUp wDown) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lukasiewiczWeightSeries, Fintype.sum_unique,
    show (default : LukasiewiczPath 0) = empty from rfl, weight_empty]

@[simp]
theorem map_lukasiewiczWeightSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (wHoriz wUp wDown : ℕ → R) :
    (lukasiewiczWeightSeries wHoriz wUp wDown).map φ =
      lukasiewiczWeightSeries (φ ∘ wHoriz) (φ ∘ wUp) (φ ∘ wDown) := by
  ext ℓ; simp [map_sum, map_weight]

section CommRing

variable {R : Type*} [CommRing R]

private def noZeroHorizSeries (wHoriz wUp wDown : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun ℓ ↦
    ∑ q : { p : LukasiewiczPath ℓ // p.horizCountAt 0 = 0 },
      q.val.weight (Function.update wHoriz 0 0) wUp wDown

private theorem constantCoeff_noZeroHorizSeries (wHoriz wUp wDown : ℕ → R) :
    constantCoeff (noZeroHorizSeries wHoriz wUp wDown) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, noZeroHorizSeries, coeff_mk]
  let : Unique { p : LukasiewiczPath 0 // p.horizCountAt 0 = 0 } :=
    ⟨⟨⟨empty, horizCountAt_empty 0⟩⟩, fun p ↦ Subtype.ext (Subsingleton.elim p.val empty)⟩
  rw [Fintype.sum_unique]; exact weight_empty _ _ _

private theorem weight_update_zero_of_horizCountAt_zero (wHoriz wUp wDown : ℕ → R) (u : R)
    {n : ℕ} (q : LukasiewiczPath n) (hq : q.horizCountAt 0 = 0) :
    q.weight (Function.update wHoriz 0 u) wUp wDown =
      q.weight (Function.update wHoriz 0 0) wUp wDown := by
  rw [weight_eq_mul_Ico, weight_eq_mul_Ico, hq, pow_zero, pow_zero, one_mul, one_mul]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun h hh ↦ ?_) rfl) rfl
  have hne : h ≠ 0 := by simp only [Finset.mem_Ico] at hh; omega
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

private noncomputable def firstZeroHorizPos {m : ℕ} (p : LukasiewiczPath (m + 1))
    (hp : 0 < p.horizCountAt 0) : Fin (m + 1) :=
  (Finset.univ.filter fun i : Fin (m + 1) ↦ p.prefixHeight i.val = 0 ∧ p.steps i = 0).min'
    (Finset.card_pos.mp (p.horizCountAt_def 0 ▸ hp))

private theorem firstZeroHorizPos_mem {m : ℕ} (p : LukasiewiczPath (m + 1))
    (hp : 0 < p.horizCountAt 0) :
    p.prefixHeight (firstZeroHorizPos p hp).val = 0 ∧ p.steps (firstZeroHorizPos p hp) = 0 :=
  (Finset.mem_filter.mp
    (Finset.min'_mem
      (Finset.univ.filter fun i : Fin (m + 1) ↦ p.prefixHeight i.val = 0 ∧ p.steps i = 0) _)).2

private theorem firstZeroHorizPos_le {m : ℕ} (p : LukasiewiczPath (m + 1))
    (hp : 0 < p.horizCountAt 0) {j : Fin (m + 1)}
    (hj : p.prefixHeight j.val = 0 ∧ p.steps j = 0) : firstZeroHorizPos p hp ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private def mkZeroHorizSplit {m : ℕ} (k : Fin (m + 1)) (p : LukasiewiczPath (m + 1))
    (hk0 : p.prefixHeight k.val = 0) (hk1 : p.prefixHeight (k.val + 1) = 0)
    (hq0 : (p.take k.val k.isLt.le hk0).horizCountAt 0 = 0) :
    Σ j : Fin (m + 1),
      { q : LukasiewiczPath j.val // q.horizCountAt 0 = 0 } × LukasiewiczPath (m - j.val) :=
  ⟨k, ⟨p.take k.val k.isLt.le hk0, hq0⟩, (p.drop (k.val + 1) k.isLt hk1).cast (by omega)⟩

private theorem steps_append_horizOne_append {k n : ℕ} (a : LukasiewiczPath k)
    (c : LukasiewiczPath n) (i : Fin ((k + 1) + n)) :
    ((a.append horizOne).append c).steps i =
      if h1 : i.val < k then a.steps ⟨i.val, h1⟩
      else if h2 : i.val = k then 0
      else c.steps ⟨i.val - (k + 1), by omega⟩ := by
  by_cases hik : i.val < k + 1
  · conv_lhs => rw [show i = Fin.castAdd n ⟨i.val, hik⟩ from rfl, steps_append_castAdd]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hlt | heq
    · simp only [hlt, ↓reduceDIte]
      exact steps_append_castAdd a horizOne ⟨i.val, hlt⟩
    · rw [show (⟨i.val, hik⟩ : Fin (k + 1)) = Fin.natAdd k 0 from Fin.ext (by simp [heq]),
        steps_append_natAdd, horizOne_steps]
      simp only [heq, lt_irrefl, ↓reduceDIte]
  · simp only [show ¬i.val < k by omega, show i.val ≠ k by omega, ↓reduceDIte]
    conv_lhs =>
      rw [show i = Fin.natAdd (k + 1) ⟨i.val - (k + 1), by omega⟩ from Fin.ext (by simp; omega),
        steps_append_natAdd]

private noncomputable def firstZeroHorizSplitEquiv (m : ℕ) :
    { p : LukasiewiczPath (m + 1) // 0 < p.horizCountAt 0 } ≃
      Σ k : Fin (m + 1),
        { q : LukasiewiczPath k.val // q.horizCountAt 0 = 0 } × LukasiewiczPath (m - k.val) where
  toFun p :=
    let k := firstZeroHorizPos p.val p.property
    have hm0 := firstZeroHorizPos_mem p.val p.property
    have hk1 : p.val.prefixHeight (k.val + 1) = 0 := by
      have hs := p.val.intCast_prefixHeight_succ k.isLt
      rw [hm0.1, Nat.cast_zero, zero_add, hm0.2] at hs; omega
    have hq0 : (p.val.take k.val k.isLt.le hm0.1).horizCountAt 0 = 0 := by
      rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ⟨ha1, ha2⟩
      rw [prefixHeight_take _ _ _ _ a.isLt.le] at ha1; rw [steps_take] at ha2
      have hmin := Fin.le_iff_val_le_val.mp <|
        firstZeroHorizPos_le p.val p.property (j := Fin.castLE k.isLt.le a) ⟨ha1, ha2⟩
      dsimp only [k] at a; simp only [Fin.val_castLE] at hmin; omega
    mkZeroHorizSplit k p.val hm0.1 hk1 hq0
  invFun x :=
    ⟨((x.2.1.val.append horizOne).append x.2.2).cast (by have := x.1.isLt; omega), by
      simp only [horizCountAt_cast, horizCountAt_append, horizCountAt_horizOne, ↓reduceIte]; omega⟩
  left_inv p := Subtype.ext <| by
    let k := firstZeroHorizPos p.val p.property
    have hm0 := firstZeroHorizPos_mem p.val p.property
    ext i
    dsimp only [mkZeroHorizSplit]
    rw [cast_steps, steps_append_horizOne_append]
    simp only [Fin.val_cast]
    split_ifs with h1 h2
    · rw [steps_take]; rfl
    · rw [show i = k from Fin.ext h2, hm0.2]
    · rw [cast_steps, steps_drop]; congr 1; ext; simp; omega
  right_inv := fun ⟨k, q, r⟩ ↦ by
    have heq : (k.val + 1) + (m - k.val) = m + 1 := by have := k.isLt; omega
    let p := ((q.val.append horizOne).append r).cast heq
    have hp : 0 < p.horizCountAt 0 := by
      simp only [p, horizCountAt_cast, horizCountAt_append, horizCountAt_horizOne, ↓reduceIte]
      omega
    have hk_eq : firstZeroHorizPos p hp = k := by
      refine le_antisymm (firstZeroHorizPos_le p hp ⟨?_, ?_⟩) ?_
      · simp only [p, prefixHeight_cast]
        rw [prefixHeight_append_of_le _ _ (Nat.le_succ k.val),
          prefixHeight_append_of_le _ _ le_rfl, q.val.prefixHeight_self]
      · simp only [p, cast_steps, steps_append_horizOne_append, Fin.val_cast, lt_irrefl,
          ↓reduceDIte]
      · by_contra hlt
        have hjlt : (firstZeroHorizPos p hp).val < k.val := not_le.mp hlt
        have hjm := firstZeroHorizPos_mem p hp
        have hh : q.val.prefixHeight (firstZeroHorizPos p hp).val = 0 := by
          have h1 := hjm.1; simp only [p, prefixHeight_cast] at h1
          rwa [prefixHeight_append_of_le _ _ (Nat.le_succ_of_le hjlt.le),
            prefixHeight_append_of_le _ _ hjlt.le] at h1
        have hs : q.val.steps ⟨(firstZeroHorizPos p hp).val, hjlt⟩ = 0 := by
          have h2 := hjm.2
          simp only [p, cast_steps, steps_append_horizOne_append, Fin.val_cast, hjlt,
            ↓reduceDIte] at h2
          exact h2
        have hcard := q.property
        rw [horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
        exact hcard (Finset.mem_univ ⟨(firstZeroHorizPos p hp).val, hjlt⟩) ⟨hh, hs⟩
    dsimp only
    suffices ∀ (k' : Fin (m + 1)) (_ : k' = k) (hk0 : p.prefixHeight k'.val = 0)
        (hk1 : p.prefixHeight (k'.val + 1) = 0)
        (hq0 : (p.take k'.val k'.isLt.le hk0).horizCountAt 0 = 0),
        mkZeroHorizSplit k' p hk0 hk1 hq0 = ⟨k, q, r⟩ from
      this _ hk_eq _ _ _
    rintro k' rfl _ _ _
    dsimp only [mkZeroHorizSplit]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) ?_))
    · ext i
      rw [steps_take]; simp only [p, cast_steps, steps_append_horizOne_append, Fin.val_cast,
        Fin.val_castLE, i.isLt, ↓reduceDIte]
    · ext i
      rw [cast_steps, steps_drop]
      simp only [p, cast_steps, steps_append_horizOne_append, Fin.val_cast,
        show ¬k'.val + 1 + i.val < k'.val by omega, show k'.val + 1 +
            i.val ≠ k'.val by omega, ↓reduceDIte]
      congr 1; ext; simp

private theorem lukasiewiczWeightSeries_mul_one_sub_noZeroHorizSeries
    (wHoriz wUp wDown : ℕ → R) (u : R) :
    lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown *
        (1 - C u * X * noZeroHorizSeries wHoriz wUp wDown) =
      noZeroHorizSeries wHoriz wUp wDown := by
  let Yu := lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown
  let B := noZeroHorizSeries wHoriz wUp wDown
  suffices h : Yu = B + C u * X * (B * Yu) by linear_combination h
  ext ℓ
  cases ℓ with
  | zero =>
    rw [map_add, coeff_zero_eq_constantCoeff, constantCoeff_lukasiewiczWeightSeries,
      constantCoeff_noZeroHorizSeries]
    simp
  | succ m =>
    rw [map_add, show C u * X * (B * Yu) = C u * (X * (B * Yu)) by ring, coeff_C_mul,
      coeff_succ_X_mul, coeff_lukasiewiczWeightSeries,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : LukasiewiczPath (m + 1) ↦ p.horizCountAt 0 = 0)]
    congr 1
    · dsimp only [B, noZeroHorizSeries]
      rw [coeff_mk, ← Finset.sum_coe_sort]
      let e0 : { p : LukasiewiczPath (m + 1) // p.horizCountAt 0 = 0 } ≃
          { p : LukasiewiczPath (m + 1) //
            p ∈ Finset.univ.filter (fun p : LukasiewiczPath (m + 1) ↦ p.horizCountAt 0 = 0) } :=
        { toFun q := ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩⟩
          invFun q := ⟨q.val, (Finset.mem_filter.mp q.property).2⟩
          left_inv _ := Subtype.ext rfl
          right_inv _ := Subtype.ext rfl }
      rw [← e0.sum_comp]
      exact Finset.sum_congr rfl fun q _ ↦
        weight_update_zero_of_horizCountAt_zero wHoriz wUp wDown u q.val q.property
    · rw [← Finset.sum_coe_sort]
      let ePos : { p : LukasiewiczPath (m + 1) // 0 < p.horizCountAt 0 } ≃
          { p : LukasiewiczPath (m + 1) //
            p ∈ Finset.univ.filter (fun p : LukasiewiczPath (m + 1) ↦ ¬p.horizCountAt 0 = 0) } :=
        { toFun q := ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ne_of_gt q.property⟩⟩
          invFun q := ⟨q.val, Nat.pos_of_ne_zero (Finset.mem_filter.mp q.property).2⟩
          left_inv _ := Subtype.ext rfl
          right_inv _ := Subtype.ext rfl }
      rw [← ePos.sum_comp, ← (firstZeroHorizSplitEquiv m).symm.sum_comp, Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k r ↦ coeff k B * coeff r Yu), ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [B, noZeroHorizSeries, Yu]
      rw [coeff_mk, coeff_lukasiewiczWeightSeries, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [ePos, firstZeroHorizSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      rw [weight_cast, weight_append, weight_append, weight_horizOne, Function.update_self,
        weight_update_zero_of_horizCountAt_zero wHoriz wUp wDown u q.val q.property]
      ring

/-- **Height-$0$ horizontal-step series relation.** Over any commutative ring $R$, varying the
height-$0$ horizontal weight from `u` to `v` satisfies
$Y_v(X) \cdot \bigl(1 - (v - u) X Y_u(X)\bigr) = Y_u(X)$. -/
theorem lukasiewiczWeightSeries_update_zero_mul (wHoriz wUp wDown : ℕ → R) (u v : R) :
    lukasiewiczWeightSeries (Function.update wHoriz 0 v) wUp wDown *
        (1 - C (v - u) * X * lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown) =
      lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown := by
  let Yu := lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown
  let Yv := lukasiewiczWeightSeries (Function.update wHoriz 0 v) wUp wDown
  let B := noZeroHorizSeries wHoriz wUp wDown
  have hu := lukasiewiczWeightSeries_mul_one_sub_noZeroHorizSeries wHoriz wUp wDown u
  have hv := lukasiewiczWeightSeries_mul_one_sub_noZeroHorizSeries wHoriz wUp wDown v
  have hB : IsUnit B := isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_noZeroHorizSeries]; exact isUnit_one)
  refine hB.mul_left_cancel ?_
  have hdiff : B * Yv - B * Yu = B * ((C v - C u) * X * Yu * Yv) := by
    calc B * Yv - B * Yu = (Yu * (1 - C u * X * B)) * Yv - (Yv * (1 - C v * X * B)) * Yu := by
          rw [hu, hv]
      _ = B * ((C v - C u) * X * Yu * Yv) := by ring
  rw [← map_sub] at hdiff
  linear_combination hdiff

/-- **Height-$0$ horizontal-step geometric generating series (`eq:complicated_series`).** Over any
commutative ring $R$, shifting the height-$0$ horizontal weight from `u` to `u - x` satisfies
$Y_{u - x}(X) = Y_u(X) \cdot \sum_{m \ge 0} \bigl(-x X Y_u(X)\bigr)^m$. -/
theorem lukasiewiczWeightSeries_update_zero_sub (wHoriz wUp wDown : ℕ → R) (u x : R) :
    lukasiewiczWeightSeries (Function.update wHoriz 0 (u - x)) wUp wDown =
      lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown *
        (PowerSeries.mk (1 : ℕ → R)).subst
          (-C x * X * lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown) := by
  let Yu := lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown
  let Yv := lukasiewiczWeightSeries (Function.update wHoriz 0 (u - x)) wUp wDown
  let T : R⟦X⟧ := -C x * X * Yu
  have hT : HasSubst T := .of_constantCoeff_zero' (by simp [T])
  have hgeom : (1 - T) * (PowerSeries.mk (1 : ℕ → R)).subst T = 1 := by
    have h := congrArg (substAlgHom hT) (mk_one_mul_one_sub_eq_one (S := R))
    simp only [map_mul, map_sub, map_one, coe_substAlgHom, subst_X hT] at h
    rwa [mul_comm] at h
  have hmul := lukasiewiczWeightSeries_update_zero_mul wHoriz wUp wDown u (u - x)
  rw [show u - x - u = -x by ring, map_neg] at hmul
  calc Yv = Yv * ((1 - T) * (PowerSeries.mk (1 : ℕ → R)).subst T) := by rw [hgeom, mul_one]
    _ = (Yv * (1 - T)) * (PowerSeries.mk (1 : ℕ → R)).subst T := by ring
    _ = Yu * (PowerSeries.mk (1 : ℕ → R)).subst T := by rw [hmul]

/-- Finite-sum degree-`ℓ` coefficient form of `lukasiewiczWeightSeries_update_zero_sub`. -/
theorem coeff_lukasiewiczWeightSeries_update_zero_sub (wHoriz wUp wDown : ℕ → R) (u x : R)
    (ℓ : ℕ) :
    coeff ℓ (lukasiewiczWeightSeries (Function.update wHoriz 0 (u - x)) wUp wDown) =
      ∑ m ∈ Finset.range (ℓ + 1),
        (-x) ^ m * coeff ℓ (lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown *
          (X * lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown) ^ m) := by
  let Yu := lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown
  rw [lukasiewiczWeightSeries_update_zero_sub,
    show -C x * X * Yu = X * (-C x * Yu) by ring,
    coeff_mul_subst_mul_X' Yu (PowerSeries.mk (1 : ℕ → R)) (-C x * Yu) ℓ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : Yu * (X * (-C x * Yu)) ^ m = C ((-x) ^ m) * (Yu * (X * Yu) ^ m) := by
    rw [map_pow C (-x) m, map_neg]; ring
  rw [coeff_mk, Pi.one_apply, one_mul, hpow, coeff_C_mul]

private theorem sum_choose_div_succ_eq_geom_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    (u γ : A) (s : ℕ) :
    (∑ m ∈ Finset.range (s + 1),
        (s.choose m : A) * u ^ (s - m) *
          (algebraMap ℚ A (1 / (m + 1 : ℚ)) * (-γ) ^ m)) =
      algebraMap ℚ A (1 / (1 + s : ℚ)) * ∑ i ∈ Finset.range (s + 1), u ^ i * (u - γ) ^ (s - i) := by
  let U : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let Z : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hQ :
      (∑ m ∈ Finset.range (s + 1),
          (s.choose m : MvPolynomial (Fin 2) ℚ) * U ^ (s - m) *
            (MvPolynomial.C (1 / (m + 1 : ℚ)) * (-Z) ^ m)) =
        MvPolynomial.C (1 / (1 + s : ℚ)) *
          ∑ i ∈ Finset.range (s + 1), U ^ i * (U - Z) ^ (s - i) := by
    apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := ℚ) 1)
    have hbinom : U ^ (s + 1) - (U - Z) ^ (s + 1) =
        ∑ m ∈ Finset.range (s + 1),
          -(((s + 1).choose (m + 1) : MvPolynomial (Fin 2) ℚ) *
            U ^ (s - m) * (-Z) ^ (m + 1)) := by
      have hb : (U - Z) ^ (s + 1) = U ^ (s + 1) + ∑ m ∈ Finset.range (s + 1),
          ((s + 1).choose (m + 1) : MvPolynomial (Fin 2) ℚ) * U ^ (s - m) * (-Z) ^ (m + 1) := by
        rw [sub_eq_add_neg, add_comm U (-Z), add_pow, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
          add_comm, Nat.succ_sub_succ_eq_sub]
        exact congrArg (U ^ (s + 1) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [hb, sub_add_cancel_left, ← Finset.sum_neg_distrib]
    have hlhs :
        (∑ m ∈ Finset.range (s + 1),
            (s.choose m : MvPolynomial (Fin 2) ℚ) * U ^ (s - m) *
              (MvPolynomial.C (1 / (m + 1 : ℚ)) * (-Z) ^ m)) * Z =
          MvPolynomial.C (1 / (1 + s : ℚ)) * (U ^ (s + 1) - (U - Z) ^ (s + 1)) := by
      rw [hbinom, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hch_rat : (s.choose m : ℚ) * (1 / (m + 1 : ℚ)) =
          (1 / (1 + s : ℚ)) * ((s + 1).choose (m + 1) : ℚ) := by
        have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
        have hs1 : (1 + s : ℚ) ≠ 0 := by positivity
        have hq : ((s + 1 : ℚ) * (s.choose m : ℚ)) =
            ((s + 1).choose (m + 1) : ℚ) * (m + 1 : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq s m
        field_simp [hm1, hs1]; linarith
      have hch_mv : (s.choose m : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / (m + 1 : ℚ)) =
          MvPolynomial.C (1 / (1 + s : ℚ)) * ((s + 1).choose (m + 1) : MvPolynomial (Fin 2) ℚ) := by
        rw [← map_natCast MvPolynomial.C, ← map_mul, hch_rat, map_mul, map_natCast]
      calc (s.choose m : MvPolynomial (Fin 2) ℚ) * U ^ (s - m) *
              (MvPolynomial.C (1 / (m + 1 : ℚ)) * (-Z) ^ m) * Z
          = ((s.choose m : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / (m + 1 : ℚ))) *
              U ^ (s - m) * ((-Z) ^ m * Z) := by ring
        _ = MvPolynomial.C (1 / (1 + s : ℚ)) *
              -(((s + 1).choose (m + 1) : MvPolynomial (Fin 2) ℚ) *
                U ^ (s - m) * (-Z) ^ (m + 1)) := by rw [hch_mv, pow_succ (-Z)]; ring
    have hgeom := geom_sum₂_mul U (U - Z) (s + 1)
    rw [show U - (U - Z) = Z by ring, Nat.add_sub_cancel] at hgeom
    rw [hlhs, ← hgeom, mul_assoc]
  simpa only [U, Z, map_sum, map_mul, map_pow, map_sub, map_neg, map_natCast,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrArg (MvPolynomial.eval₂Hom (algebraMap ℚ A) ![u, γ]) hQ

/-- **Divided-difference height-$0$ deformation formula.** Over any commutative $\mathbb{Q}$-algebra
$R$, for $H_\gamma(T) = \sum_{m \ge 0} \frac{(-\gamma)^m}{m + 1} T^m$, the coefficient $[X^\ell]
\bigl(Y_u(X) \cdot H_\gamma(X Y_u(X))\bigr)$ equals the Łukasiewicz path sum with height-$0$
horizontal factor $u^s$ replaced by $\frac{1}{1 + s} \sum_{i = 0}^{s} u^i (u - \gamma)^{s - i}$. -/
theorem coeff_lukasiewiczWeightSeries_mul_subst_inv_add_one [Algebra ℚ R]
    (wHoriz wUp wDown : ℕ → R) (u γ : R) (ℓ : ℕ) :
    coeff ℓ
        (lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown *
          (PowerSeries.mk fun m : ℕ ↦
            algebraMap ℚ R (1 / (m + 1 : ℚ)) * (-γ) ^ m).subst
            (X * lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown)) =
      ∑ p : LukasiewiczPath ℓ,
        (algebraMap ℚ R (1 / (1 + p.horizCountAt 0 : ℚ)) *
          ∑ i ∈ Finset.range (p.horizCountAt 0 + 1),
            u ^ i * (u - γ) ^ (p.horizCountAt 0 - i)) *
          ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
            (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
            (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)) := by
  let Yu : R⟦X⟧ := lukasiewiczWeightSeries (Function.update wHoriz 0 u) wUp wDown
  let ι : R →+* Polynomial R := Polynomial.C
  let wH' : ℕ → Polynomial R := ι ∘ wHoriz
  let wU' : ℕ → Polynomial R := ι ∘ wUp
  let wD' : ℕ → Polynomial R := ι ∘ wDown
  have hYu_map : lukasiewiczWeightSeries (Function.update wH' 0 (ι u)) wU' wD' = Yu.map ι := by
    rw [map_lukasiewiczWeightSeries]
    congr 1; ext n; by_cases hn : n = 0 <;> simp [hn, wH']
  have hpoly := coeff_lukasiewiczWeightSeries_update_zero_sub wH' wU' wD' (ι u) Polynomial.X ℓ
  rw [hYu_map] at hpoly
  have hnegX_coeff : ∀ (k m : ℕ) (r : R),
      ((-Polynomial.X : Polynomial R) ^ k * ι r).coeff m =
        if k = m then (-1 : R) ^ m * r else 0 := fun k m r ↦ by
    have hX : (-Polynomial.X : Polynomial R) ^ k =
        Polynomial.C ((-1 : R) ^ k) * Polynomial.X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
        ← map_pow Polynomial.C]
    dsimp [ι]
    rw [hX, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  have hsub_coeff : ∀ s m : ℕ,
      ((ι u - Polynomial.X) ^ s).coeff m =
        if m ≤ s then (s.choose m : R) * u ^ (s - m) * (-1 : R) ^ m else 0 := fun s m ↦ by
    have hbin : (ι u - Polynomial.X) ^ s =
        ∑ k ∈ Finset.range (s + 1),
          (-Polynomial.X : Polynomial R) ^ k * ι ((s.choose k : R) * u ^ (s - k)) := by
      rw [sub_eq_add_neg, add_comm (ι u) (-Polynomial.X), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [ι]; rw [map_mul, map_pow, map_natCast]; ring
    rw [hbin, Polynomial.finsetSum_coeff]
    simp_rw [hnegX_coeff]
    rw [Finset.sum_ite_eq']
    by_cases hms : m ≤ s
    · rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hms)), ite_eq_left hms]; ring
    · rw [ite_eq_right (by simp only [Finset.mem_range, not_lt]; omega), ite_eq_right hms]
  have hcoeff_m : ∀ m ∈ Finset.range (ℓ + 1),
      (-1 : R) ^ m * coeff ℓ (Yu * (X * Yu) ^ m) =
        ∑ p : LukasiewiczPath ℓ,
          ((ι u - Polynomial.X) ^ p.horizCountAt 0).coeff m *
            ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
              (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
              (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)) := fun m hm ↦ by
    have hc := congrArg (fun P : Polynomial R ↦ P.coeff m) hpoly
    have hrhs_m : (∑ k ∈ Finset.range (ℓ + 1),
          (-Polynomial.X : Polynomial R) ^ k *
            coeff ℓ (Yu.map ι * (X * Yu.map ι) ^ k)).coeff m =
        (-1 : R) ^ m * coeff ℓ (Yu * (X * Yu) ^ m) := by
      have hmap_k : ∀ k : ℕ, coeff ℓ (Yu.map ι * (X * Yu.map ι) ^ k) =
          ι (coeff ℓ (Yu * (X * Yu) ^ k)) := fun k ↦ by
        rw [show Yu.map ι * (X * Yu.map ι) ^ k = (Yu * (X * Yu) ^ k).map ι by simp, coeff_map]
      simp_rw [hmap_k, Polynomial.finsetSum_coeff, hnegX_coeff]
      rw [Finset.sum_ite_eq', ite_eq_left hm]
    rw [hrhs_m, coeff_lukasiewiczWeightSeries, Polynomial.finsetSum_coeff] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [weight_eq_mul_Ico, Function.update_self]
    have hrest :
        (∏ h ∈ Finset.Ico 1 ℓ,
            Function.update wH' 0 (ι u - Polynomial.X) h ^ p.horizCountAt h) *
          (∏ j ∈ Finset.Icc 1 ℓ, wU' j ^ p.upCount j) *
          (∏ h ∈ Finset.Icc 1 ℓ, wD' h ^ p.downCountFrom h) =
        ι ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
          (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
          (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)) := by
      rw [Finset.prod_congr rfl fun h hh ↦ by
        rw [Function.update_of_ne (by simp only [Finset.mem_Ico] at hh; omega)]]
      simp [wH', wU', wD']
    rw [hrest, Polynomial.coeff_mul_C]
  rw [coeff_mul_subst_mul_X' Yu _ Yu ℓ]
  have hlhs_sum :
      (∑ m ∈ Finset.range (ℓ + 1),
          coeff m (PowerSeries.mk fun m : ℕ ↦ algebraMap ℚ R (1 / (m + 1 : ℚ)) * (-γ) ^ m) *
            coeff ℓ (Yu * (X * Yu) ^ m)) =
        ∑ m ∈ Finset.range (ℓ + 1),
          (algebraMap ℚ R (1 / (m + 1 : ℚ)) * γ ^ m) *
            ((-1 : R) ^ m * coeff ℓ (Yu * (X * Yu) ^ m)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [coeff_mk, show (-γ) ^ m = (-1 : R) ^ m * γ ^ m by rw [neg_eq_neg_one_mul, mul_pow]]; ring
  rw [hlhs_sum, Finset.sum_congr rfl fun m hm ↦ by rw [hcoeff_m m hm, Finset.mul_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hs_le : p.horizCountAt 0 ≤ ℓ := by
    have h1 := p.totalHorizCount_zeroHorizDecompEquiv
    have h2 := p.totalHorizCount_add_totalUpCount_add_totalDownCount; omega
  have hp_sum :
      (∑ m ∈ Finset.range (ℓ + 1),
          (algebraMap ℚ R (1 / (m + 1 : ℚ)) * γ ^ m) *
            (((ι u - Polynomial.X) ^ p.horizCountAt 0).coeff m *
              ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
                (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
                (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)))) =
        (∑ m ∈ Finset.range (p.horizCountAt 0 + 1),
          (p.horizCountAt 0).choose m * u ^ (p.horizCountAt 0 - m) *
            (algebraMap ℚ R (1 / (m + 1 : ℚ)) * (-γ) ^ m)) *
          ((∏ h ∈ Finset.Ico 1 ℓ, wHoriz h ^ p.horizCountAt h) *
            (∏ j ∈ Finset.Icc 1 ℓ, wUp j ^ p.upCount j) *
            (∏ h ∈ Finset.Icc 1 ℓ, wDown h ^ p.downCountFrom h)) := by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs_le))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hms : m ≤ p.horizCountAt 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hsub_coeff, ite_eq_left hms,
        show (-γ) ^ m = (-1 : R) ^ m * γ ^ m by rw [neg_eq_neg_one_mul, mul_pow]]; ring
    · intro m _ hnot
      have hms : ¬m ≤ p.horizCountAt 0 := by simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [hsub_coeff, ite_eq_right hms, zero_mul, mul_zero]
  rw [hp_sum, sum_choose_div_succ_eq_geom_sum u γ (p.horizCountAt 0)]

end CommRing

end HeightZeroSeries

/-! ### Non-vacuity and separation witness -/

/-- Non-vacuity witness over `ℤ`: distinguishing height-`0` and height-`1` horizontal weights
(`wHoriz 0 = 2`, `wHoriz 1 = 5`, `wUp _ = 1`, `wDown _ = 1`) separates `(1, 0, -1)` (`horizOne.nest`
of weight `5`) from `(0, 1, -1)` (`horizOne.append (hookPath 2)` of weight `2`). -/
theorem weight_horizOne_nest_ne_append_hookPath :
    LukasiewiczPath.horizOne.nest.weight (fun h ↦ if h = 0 then (2 : ℤ) else 5) (fun _ ↦ 1)
        (fun _ ↦ 1) ≠
      (LukasiewiczPath.horizOne.append (LukasiewiczPath.hookPath 2 (by omega))).weight
        (fun h ↦ if h = 0 then (2 : ℤ) else 5) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [LukasiewiczPath.weight_horizOne_nest, LukasiewiczPath.weight_append,
    LukasiewiczPath.weight_horizOne, LukasiewiczPath.weight_hookPath (by omega)]
  decide

end PowerSeries
