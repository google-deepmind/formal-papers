module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order Centered Difference Operators (1D and 2D Cartesian Grids)

This module develops the algebraic theory of higher-order centered finite-difference operators
on additive commutative groups, real vector spaces, and 2D Cartesian integer grids:

1. **1D centered difference operators**: `evenCenteredDiff` ($\delta^{2k}$), binomial closed form,
   explicit $k = 1, 2, 3, 4$ formulas, linearity, shift commutation, reflection symmetry, and
   $(2k+1)$-point stencil congruence; plus `oddAvgDiff` ($\mu\delta$), `oddMixedCenteredDiff`
   ($\mu\delta^{2k+1}$), `oddIteratedAvgDiff` ($(\mu\delta)^m$), and the 7-point identity
   $(\mu\delta)^3 = \mu\delta^3 + \frac{1}{4}\mu\delta^5$.
2. **2D Cartesian grid difference operators** on `ℤ × ℤ → ℝ`: `gridEvenDiffX`, `gridEvenDiffY`,
   `gridAxisEvenDiff`, `gridAvgDiffX`, `gridAvgDiffY`, `gridAvgDiffX3`, `gridAvgDiffY3`,
   `gridIterAvgDiffX3`, `gridIterAvgDiffY3`, and `gridAxisDot`.

## Main declarations

* `NumericalAnalysis.evenCenteredDiff`, `NumericalAnalysis.evenCenteredDiff_eq_sum_choose`,
  `NumericalAnalysis.evenCenteredDiff_one`, `NumericalAnalysis.evenCenteredDiff_two`,
  `NumericalAnalysis.evenCenteredDiff_three`, `NumericalAnalysis.evenCenteredDiff_four`,
  `NumericalAnalysis.evenCenteredDiff_add`, `NumericalAnalysis.evenCenteredDiff_sub`,
  `NumericalAnalysis.evenCenteredDiff_smul`, `NumericalAnalysis.evenCenteredDiff_const`,
  `NumericalAnalysis.evenCenteredDiff_congr`, `NumericalAnalysis.evenCenteredDiff_shift`.
* `NumericalAnalysis.oddAvgDiff`, `NumericalAnalysis.oddMixedCenteredDiff`,
  `NumericalAnalysis.oddIteratedAvgDiff`, `NumericalAnalysis.oddIteratedAvgDiff_three_eq`.
* `NumericalAnalysis.gridEvenDiffX`, `NumericalAnalysis.gridEvenDiffY`,
  `NumericalAnalysis.gridAxisEvenDiff`, `NumericalAnalysis.gridAvgDiffX`,
  `NumericalAnalysis.gridAvgDiffY`, `NumericalAnalysis.gridAvgDiffX3`,
  `NumericalAnalysis.gridAvgDiffY3`, `NumericalAnalysis.gridIterAvgDiffX3`,
  `NumericalAnalysis.gridIterAvgDiffY3`, `NumericalAnalysis.gridAxisDot`.

## References

* Eric Ngondiep, *Unconditional Stability Of A Two-Step Fourth-Order Modified Explicit
  Euler/Crank-Nicolson Approach For Solving Time-Variable Fractional Mobile-Immobile
  Advection-Dispersion Equation*, arXiv:2205.05077 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

private theorem finset_sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range k, f i + ∑ i ∈ Finset.Ico k n, f i := by
  have hunion : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]

/-! ### 1. 1D Centered Difference Operators -/

section CenteredDiff1D

variable {M V : Type*} [AddCommGroup M] [AddCommGroup V]

/-- The `k`-th iterated even centered difference operator `δ^(2k)` with step `h : M`. -/
def evenCenteredDiff : ℕ → M → (M → V) → M → V
  | 0, _, u, x => u x
  | k + 1, h, u, x =>
      evenCenteredDiff k h u (x + h) - (2 : ℕ) • evenCenteredDiff k h u x +
        evenCenteredDiff k h u (x - h)

@[simp, grind =] theorem evenCenteredDiff_zero (h : M) (u : M → V) (x : M) :
    evenCenteredDiff 0 h u x = u x := rfl

@[simp, grind =] theorem evenCenteredDiff_succ (k : ℕ) (h : M) (u : M → V) (x : M) :
    evenCenteredDiff (k + 1) h u x =
      evenCenteredDiff k h u (x + h) - (2 : ℕ) • evenCenteredDiff k h u x +
        evenCenteredDiff k h u (x - h) := rfl

/-- Explicit `k = 1` centered second difference formula. -/
theorem evenCenteredDiff_one (h : M) (u : M → V) (x : M) :
    evenCenteredDiff 1 h u x = u (x + h) - (2 : ℕ) • u x + u (x - h) := rfl

/-- Additivity of `evenCenteredDiff`. -/
@[simp] theorem evenCenteredDiff_add (k : ℕ) (h : M) (u v : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ u y + v y) x =
      evenCenteredDiff k h u x + evenCenteredDiff k h v x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, smul_add]; abel

@[simp] theorem evenCenteredDiff_neg (k : ℕ) (h : M) (u : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ -u y) x = -evenCenteredDiff k h u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, smul_neg]; abel

/-- Subtractivity of `evenCenteredDiff`. -/
@[simp] theorem evenCenteredDiff_sub (k : ℕ) (h : M) (u v : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ u y - v y) x =
      evenCenteredDiff k h u x - evenCenteredDiff k h v x := by
  have : (fun y ↦ u y - v y) = (fun y ↦ u y + -v y) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [this, evenCenteredDiff_add, evenCenteredDiff_neg, sub_eq_add_neg]

@[simp] theorem evenCenteredDiff_zsmul (k : ℕ) (h : M) (c : ℤ) (u : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ c • u y) x = c • evenCenteredDiff k h u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, smul_add, smul_sub, smul_comm (2 : ℕ) c]

/-- Constant functions are annihilated by `evenCenteredDiff k` for every `k ≥ 1`. -/
theorem evenCenteredDiff_const {k : ℕ} (hk : 1 ≤ k) (h : M) (c : V) (x : M) :
    evenCenteredDiff k h (fun _ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing x with
  | zero => simp only [evenCenteredDiff_succ, evenCenteredDiff_zero, two_nsmul]; abel
  | succ m ih => rw [evenCenteredDiff_succ, ih, ih, ih, smul_zero, sub_self, add_zero]

/-- Shift commutation of `evenCenteredDiff`. -/
theorem evenCenteredDiff_shift (k : ℕ) (h a : M) (u : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ u (y + a)) x = evenCenteredDiff k h u (x + a) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, add_right_comm, sub_add_eq_add_sub]

/-- Reflection symmetry: negating the step `h` leaves `evenCenteredDiff` unchanged. -/
theorem evenCenteredDiff_neg_step (k : ℕ) (h : M) (u : M → V) (x : M) :
    evenCenteredDiff k (-h) u x = evenCenteredDiff k h u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, ← sub_eq_add_neg, sub_neg_eq_add]; abel

/-- `evenCenteredDiff` vanishes at step `h = 0` for `k ≥ 1`. -/
theorem evenCenteredDiff_zero_step {k : ℕ} (hk : 1 ≤ k) (u : M → V) (x : M) :
    evenCenteredDiff k 0 u x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing x with
  | zero =>
    simp only [evenCenteredDiff_succ, evenCenteredDiff_zero, add_zero, sub_zero, two_nsmul]; abel
  | succ m ih => rw [evenCenteredDiff_succ, add_zero, sub_zero, ih, smul_zero, sub_self, add_zero]

private theorem int_binom_centered_step (k j : ℕ) :
    (if 2 ≤ j then (-1 : ℤ) ^ (j - 2) * (Nat.choose (2 * k) (j - 2) : ℤ) else 0) -
      2 * (if 1 ≤ j ∧ j ≤ 2 * k + 1 then
        (-1 : ℤ) ^ (j - 1) * (Nat.choose (2 * k) (j - 1) : ℤ) else 0) +
      (if j ≤ 2 * k then (-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ) else 0) =
    (-1 : ℤ) ^ j * (Nat.choose (2 * k + 2) j : ℤ) := by
  rcases j with _ | _ | m
  · simp
  · have h1 : Nat.choose (2 * k + 2) 1 = Nat.choose (2 * k) 1 + 2 := by simp [Nat.choose_one_right]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [show 1 ≤ 2 * k by omega, h1]
  · have hch_nat : Nat.choose (2 * k + 2) (m + 2) =
        Nat.choose (2 * k) (m + 2) + 2 * Nat.choose (2 * k) (m + 1) + Nat.choose (2 * k) m := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, show m + 2 = (m + 1) + 1 by omega,
        Nat.choose_succ_succ (2 * k + 1) (m + 1), Nat.choose_succ_succ (2 * k) m,
        Nat.choose_succ_succ (2 * k) (m + 1)]; ring
    have hch : (Nat.choose (2 * k + 2) (m + 2) : ℤ) = (Nat.choose (2 * k) (m + 2) : ℤ) +
        2 * (Nat.choose (2 * k) (m + 1) : ℤ) + (Nat.choose (2 * k) m : ℤ) := by
      exact_mod_cast hch_nat
    have hif1 : (if m + 2 ≤ 2 * k then (-1 : ℤ) ^ (m + 2) * (Nat.choose (2 * k) (m + 2) : ℤ)
        else 0) = (-1 : ℤ) ^ (m + 2) * (Nat.choose (2 * k) (m + 2) : ℤ) := by
      split_ifs with h
      · rfl
      · simp [Nat.choose_eq_zero_of_lt (by omega : 2 * k < m + 2)]
    have hif2 : (if 1 ≤ m + 2 ∧ m + 2 ≤ 2 * k + 1 then
        (-1 : ℤ) ^ (m + 2 - 1) * (Nat.choose (2 * k) (m + 2 - 1) : ℤ) else 0) =
        (-1 : ℤ) ^ (m + 1) * (Nat.choose (2 * k) (m + 1) : ℤ) := by
      rw [show m + 2 - 1 = m + 1 by omega]
      split_ifs with h
      · rfl
      · simp [Nat.choose_eq_zero_of_lt (by omega : 2 * k < m + 1)]
    rw [ite_eq_left (by omega : 2 ≤ m + 2), show m + 2 - 2 = m by omega, hif1, hif2, hch,
      pow_succ (-1 : ℤ) (m + 1), pow_succ (-1 : ℤ) m]; ring

/-- Exact binomial closed form of the `k`-th iterated even centered difference. -/
theorem evenCenteredDiff_eq_sum_choose (k : ℕ) (h : M) (u : M → V) (x : M) :
    evenCenteredDiff k h u x =
      ∑ j ∈ Finset.range (2 * k + 1),
        ((-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ)) • u (x + ((j : ℤ) - (k : ℤ)) • h) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [evenCenteredDiff_succ, ih, ih, ih]
    set f : ℕ → V := fun j ↦ u (x + ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) • h)
    have hterm1 : ∑ j ∈ Finset.range (2 * k + 1),
          ((-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ)) • u (x + h + ((j : ℤ) - k) • h) =
        ∑ j ∈ Finset.range (2 * k + 3),
          (if 2 ≤ j then (-1 : ℤ) ^ (j - 2) * (Nat.choose (2 * k) (j - 2) : ℤ) else 0) • f j := by
      have hr : ∑ j ∈ Finset.range (2 * k + 3),
            (if 2 ≤ j then (-1 : ℤ) ^ (j - 2) * (Nat.choose (2 * k) (j - 2) : ℤ) else 0) • f j =
          ∑ j ∈ Finset.Ico 2 (2 * k + 3),
            (if 2 ≤ j then (-1 : ℤ) ^ (j - 2) * (Nat.choose (2 * k) (j - 2) : ℤ) else 0) • f j := by
        rw [finset_sum_range_split _ (by omega : 2 ≤ 2 * k + 3), Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp [show ¬ 2 ≤ j by omega], zero_add]
      rw [hr]
      refine Finset.sum_nbij (· + 2)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
        (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
        (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr
            (by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; omega),
          by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; dsimp; omega⟩) fun j _ ↦ ?_
      simp only [show 2 ≤ j + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, f]; congr 2
      have harg : h + ((j : ℤ) - k) • h = (((j + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) • h := by
        calc h + ((j : ℤ) - k) • h = (1 : ℤ) • h + ((j : ℤ) - k) • h := by rw [one_zsmul]
          _ = (1 + ((j : ℤ) - k)) • h := by rw [← add_zsmul]
          _ = (((j + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) • h := by congr 1; push_cast; ring
      rw [add_assoc, harg]
    have hterm2 : (2 : ℕ) • ∑ j ∈ Finset.range (2 * k + 1),
          ((-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ)) • u (x + ((j : ℤ) - k) • h) =
        ∑ j ∈ Finset.range (2 * k + 3), (2 * (if 1 ≤ j ∧ j ≤ 2 * k + 1 then
          (-1 : ℤ) ^ (j - 1) * (Nat.choose (2 * k) (j - 1) : ℤ) else 0)) • f j := by
      have hr : ∑ j ∈ Finset.range (2 * k + 3), (2 * (if 1 ≤ j ∧ j ≤ 2 * k + 1 then
            (-1 : ℤ) ^ (j - 1) * (Nat.choose (2 * k) (j - 1) : ℤ) else 0)) • f j =
          ∑ j ∈ Finset.Ico 1 (2 * k + 2), (2 * (if 1 ≤ j ∧ j ≤ 2 * k + 1 then
            (-1 : ℤ) ^ (j - 1) * (Nat.choose (2 * k) (j - 1) : ℤ) else 0)) • f j := by
        rw [Finset.sum_range_succ, finset_sum_range_split _ (by omega : 1 ≤ 2 * k + 2)]
        simp only [show ¬ (1 ≤ 2 * k + 2 ∧ 2 * k + 2 ≤ 2 * k + 1) by omega, ↓reduceIte, mul_zero,
          zero_zsmul, add_zero, Finset.sum_range_one, show ¬ (1 ≤ 0 ∧ 0 ≤ 2 * k + 1) by omega,
          zero_add]
      rw [Finset.smul_sum, hr]
      refine Finset.sum_nbij (· + 1)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
        (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr
            (by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; omega),
          by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; dsimp; omega⟩) fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega : 1 ≤ j + 1 ∧ j + 1 ≤ 2 * k + 1)]
      simp only [Nat.add_sub_cancel, f, mul_zsmul, ← natCast_zsmul]; congr 2
      rw [show ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (j : ℤ) - k by push_cast; ring]
    have hterm3 : ∑ j ∈ Finset.range (2 * k + 1),
          ((-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ)) • u (x - h + ((j : ℤ) - k) • h) =
        ∑ j ∈ Finset.range (2 * k + 3),
          (if j ≤ 2 * k then (-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ) else 0) • f j := by
      have hr : ∑ j ∈ Finset.range (2 * k + 3),
            (if j ≤ 2 * k then (-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ) else 0) • f j =
          ∑ j ∈ Finset.range (2 * k + 1),
            (if j ≤ 2 * k then (-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ) else 0) • f j := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show ¬ 2 * k + 2 ≤ 2 * k by omega, show ¬ 2 * k + 1 ≤ 2 * k by omega,
          ↓reduceIte, zero_zsmul, add_zero]
      rw [hr]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp only [show j ≤ 2 * k by omega, ↓reduceIte, f]; congr 2
      have harg : -h + ((j : ℤ) - k) • h = ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) • h := by
        calc -h + ((j : ℤ) - k) • h = (-1 : ℤ) • h + ((j : ℤ) - k) • h := by rw [neg_one_zsmul]
          _ = (-1 + ((j : ℤ) - k)) • h := by rw [← add_zsmul]
          _ = ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) • h := by congr 1; push_cast; ring
      rw [sub_eq_add_neg, add_assoc, harg]
    rw [hterm1, hterm2, hterm3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← add_zsmul, ← sub_eq_add_neg,
      show 2 * (k + 1) = 2 * k + 2 by omega, int_binom_centered_step k j]

/-- Explicit `k = 2` centered fourth difference formula. -/
theorem evenCenteredDiff_two (h : M) (u : M → V) (x : M) :
    evenCenteredDiff 2 h u x =
      u (x + (2 : ℤ) • h) - (4 : ℤ) • u (x + h) + (6 : ℤ) • u x -
        (4 : ℤ) • u (x - h) + u (x - (2 : ℤ) • h) := by
  rw [evenCenteredDiff_eq_sum_choose]
  simp only [show 2 * 2 + 1 = 5 by norm_num, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; simp only [← sub_eq_add_neg]; abel

/-- Explicit `k = 3` centered sixth difference formula. -/
theorem evenCenteredDiff_three (h : M) (u : M → V) (x : M) :
    evenCenteredDiff 3 h u x =
      u (x + (3 : ℤ) • h) - (6 : ℤ) • u (x + (2 : ℤ) • h) + (15 : ℤ) • u (x + h) -
        (20 : ℤ) • u x + (15 : ℤ) • u (x - h) - (6 : ℤ) • u (x - (2 : ℤ) • h) +
        u (x - (3 : ℤ) • h) := by
  rw [evenCenteredDiff_eq_sum_choose]
  simp only [show 2 * 3 + 1 = 7 by norm_num, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; simp only [← sub_eq_add_neg]; abel

/-- Explicit `k = 4` centered eighth difference formula. -/
theorem evenCenteredDiff_four (h : M) (u : M → V) (x : M) :
    evenCenteredDiff 4 h u x =
      u (x + (4 : ℤ) • h) - (8 : ℤ) • u (x + (3 : ℤ) • h) + (28 : ℤ) • u (x + (2 : ℤ) • h) -
        (56 : ℤ) • u (x + h) + (70 : ℤ) • u x - (56 : ℤ) • u (x - h) +
        (28 : ℤ) • u (x - (2 : ℤ) • h) - (8 : ℤ) • u (x - (3 : ℤ) • h) +
        u (x - (4 : ℤ) • h) := by
  rw [evenCenteredDiff_eq_sum_choose]
  simp only [show 2 * 4 + 1 = 9 by norm_num, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; simp only [← sub_eq_add_neg]; abel

/-- Stencil congruence: `evenCenteredDiff k h u x` depends only on `u` at `|m| ≤ k`. -/
theorem evenCenteredDiff_congr {k : ℕ} {h : M} {u v : M → V} {x : M}
    (huv : ∀ m : ℤ, |m| ≤ k → u (x + m • h) = v (x + m • h)) :
    evenCenteredDiff k h u x = evenCenteredDiff k h v x := by
  rw [evenCenteredDiff_eq_sum_choose, evenCenteredDiff_eq_sum_choose]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1; exact huv ((j : ℤ) - k) (by rw [abs_le]; omega)

end CenteredDiff1D

section CenteredDiff1DModule

variable {M R V : Type*} [AddCommGroup M] [Ring R] [AddCommGroup V] [Module R V]

/-- Scalar homogeneity of `evenCenteredDiff` over any ring `R`. -/
@[simp] theorem evenCenteredDiff_smul (k : ℕ) (h : M) (c : R) (u : M → V) (x : M) :
    evenCenteredDiff k h (fun y ↦ c • u y) x = c • evenCenteredDiff k h u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [evenCenteredDiff_succ, ih, smul_add, smul_sub, smul_comm (2 : ℕ) c]

end CenteredDiff1DModule

section OddAvgDiff1D

variable {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℝ V]

/-- The first-order centered averaging-difference operator `μδ`. -/
noncomputable def oddAvgDiff (h : M) (u : M → V) (x : M) : V :=
  (1 / 2 : ℝ) • (u (x + h) - u (x - h))

theorem oddAvgDiff_def (h : M) (u : M → V) (x : M) :
    oddAvgDiff h u x = (1 / 2 : ℝ) • (u (x + h) - u (x - h)) := rfl

/-- The mixed odd centered difference operator `μ δ^(2k+1)` (5-point stencil at `k = 1`). -/
noncomputable def oddMixedCenteredDiff (k : ℕ) (h : M) (u : M → V) (x : M) : V :=
  oddAvgDiff h (evenCenteredDiff k h u) x

theorem oddMixedCenteredDiff_def (k : ℕ) (h : M) (u : M → V) (x : M) :
    oddMixedCenteredDiff k h u x = oddAvgDiff h (evenCenteredDiff k h u) x := rfl

/-- The `m`-fold iterated centered averaging-difference operator `(μδ)^m` (7-point at `m = 3`). -/
noncomputable def oddIteratedAvgDiff (m : ℕ) (h : M) (u : M → V) (x : M) : V :=
  (oddAvgDiff h)^[m] u x

theorem oddIteratedAvgDiff_def (m : ℕ) (h : M) (u : M → V) (x : M) :
    oddIteratedAvgDiff m h u x = (oddAvgDiff h)^[m] u x := rfl

@[simp, grind =] theorem oddIteratedAvgDiff_zero (h : M) (u : M → V) (x : M) :
    oddIteratedAvgDiff 0 h u x = u x := rfl

@[simp, grind =] theorem oddIteratedAvgDiff_succ (m : ℕ) (h : M) (u : M → V) (x : M) :
    oddIteratedAvgDiff (m + 1) h u x = oddAvgDiff h (oddIteratedAvgDiff m h u) x := by
  change ((oddAvgDiff h)^[m + 1] u) x = oddAvgDiff h ((oddAvgDiff h)^[m] u) x
  rw [Function.iterate_succ_apply']

@[simp] theorem oddAvgDiff_add (h : M) (u v : M → V) (x : M) :
    oddAvgDiff h (fun y ↦ u y + v y) x = oddAvgDiff h u x + oddAvgDiff h v x := by
  simp only [oddAvgDiff, ← smul_add]; congr 1; abel

@[simp] theorem oddAvgDiff_sub (h : M) (u v : M → V) (x : M) :
    oddAvgDiff h (fun y ↦ u y - v y) x = oddAvgDiff h u x - oddAvgDiff h v x := by
  simp only [oddAvgDiff, ← smul_sub]; congr 1; abel

@[simp] theorem oddAvgDiff_smul (h : M) (c : ℝ) (u : M → V) (x : M) :
    oddAvgDiff h (fun y ↦ c • u y) x = c • oddAvgDiff h u x := by
  simp only [oddAvgDiff, ← smul_sub, smul_comm (1 / 2 : ℝ) c]

@[simp] theorem oddAvgDiff_const (h : M) (c : V) (x : M) :
    oddAvgDiff h (fun _ ↦ c) x = 0 := by simp [oddAvgDiff]

/-- Explicit 5-point formula for `oddMixedCenteredDiff 1`. -/
theorem oddMixedCenteredDiff_one (h : M) (u : M → V) (x : M) :
    oddMixedCenteredDiff 1 h u x =
      (1 / 2 : ℝ) • (u (x + (2 : ℤ) • h) - (2 : ℤ) • u (x + h) +
        (2 : ℤ) • u (x - h) - u (x - (2 : ℤ) • h)) := by
  have hp2 : x + h + h = x + (2 : ℤ) • h := by rw [two_zsmul]; abel
  have hm2 : x - h - h = x - (2 : ℤ) • h := by rw [two_zsmul]; abel
  simp only [oddMixedCenteredDiff, oddAvgDiff, evenCenteredDiff_one, hp2, hm2,
    add_sub_cancel_right, sub_add_cancel, two_nsmul, two_zsmul]
  congr 1; abel

/-- Exact 7-point algebraic identity `(μδ)^3 = μδ^3 + (1 / 4) • μδ^5`. -/
theorem oddIteratedAvgDiff_three_eq (h : M) (u : M → V) (x : M) :
    oddIteratedAvgDiff 3 h u x =
      oddMixedCenteredDiff 1 h u x + (1 / 4 : ℝ) • oddMixedCenteredDiff 2 h u x := by
  have h2 : x + h + h = x + (2 : ℤ) • h := by rw [two_zsmul]; abel
  have hm2 : x - h - h = x - (2 : ℤ) • h := by rw [two_zsmul]; abel
  have h3 : x + h + (2 : ℤ) • h = x + (3 : ℤ) • h := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, add_zsmul, one_zsmul]; abel
  have hm3 : x - h - (2 : ℤ) • h = x - (3 : ℤ) • h := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, add_zsmul, one_zsmul]; abel
  have h3' : x + h + h + h = x + (3 : ℤ) • h := by rw [h2, ← h3]; abel
  have hm3' : x - h - h - h = x - (3 : ℤ) • h := by rw [hm2, ← hm3]; abel
  have hpm1 : x + h - (2 : ℤ) • h = x - h := by rw [two_zsmul]; abel
  have hmp1 : x - h + (2 : ℤ) • h = x + h := by rw [two_zsmul]; abel
  have h3z : ∀ v : V, (3 : ℤ) • v = v + v + v := fun v ↦ by
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul]
  have h6z : ∀ v : V, (6 : ℤ) • v = (5 : ℤ) • v + v := fun v ↦ by
    rw [show (6 : ℤ) = 5 + 1 by norm_num, add_zsmul, one_zsmul]
  have h8z : ∀ v : V, (8 : ℤ) • v = (5 : ℤ) • v + (3 : ℤ) • v := fun v ↦ by
    rw [show (8 : ℤ) = 5 + 3 by norm_num, add_zsmul]
  have hexp_lhs : oddIteratedAvgDiff 3 h u x = (1 / 8 : ℝ) • (u (x + (3 : ℤ) • h) -
      (3 : ℤ) • u (x + h) + (3 : ℤ) • u (x - h) - u (x - (3 : ℤ) • h)) := by
    simp only [oddIteratedAvgDiff_succ, oddIteratedAvgDiff_zero, oddAvgDiff, ← smul_sub, smul_smul,
      h3', hm3', add_sub_cancel_right, sub_add_cancel]
    rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 8 by norm_num]; congr 1
    rw [h3z, h3z]; abel
  have hexp_m2 : oddMixedCenteredDiff 2 h u x = (1 / 2 : ℝ) • (u (x + (3 : ℤ) • h) -
      (4 : ℤ) • u (x + (2 : ℤ) • h) + (5 : ℤ) • u (x + h) - (5 : ℤ) • u (x - h) +
      (4 : ℤ) • u (x - (2 : ℤ) • h) - u (x - (3 : ℤ) • h)) := by
    simp only [oddMixedCenteredDiff, oddAvgDiff, evenCenteredDiff_two,
      h3, h2, hm2, hm3, hpm1, hmp1, add_sub_cancel_right, sub_add_cancel]; congr 1
    rw [h6z, h6z]; abel
  rw [hexp_lhs, oddMixedCenteredDiff_one, hexp_m2, smul_smul,
    show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num,
    show (1 / 2 : ℝ) = (1 / 8 : ℝ) * 4 by norm_num, mul_smul, ← smul_add]; congr 1
  simp only [show (4 : ℝ) = ((4 : ℤ) : ℝ) by norm_num, Int.cast_smul_eq_zsmul, zsmul_sub,
    zsmul_add, smul_smul]; norm_num; rw [h8z, h8z]; abel

end OddAvgDiff1D

/-! ### 2. 2D Cartesian Grid Difference Operators -/

section Grid2D

/-- `k`-th even centered difference along the `x`-axis on `ℤ × ℤ → ℝ`. -/
def gridEvenDiffX (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ := evenCenteredDiff k (1, 0) u ij

/-- `k`-th even centered difference along the `y`-axis on `ℤ × ℤ → ℝ`. -/
def gridEvenDiffY (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ := evenCenteredDiff k (0, 1) u ij

/-- Sum of `k`-th even centered differences along the `x`- and `y`-axes on `ℤ × ℤ → ℝ`. -/
def gridAxisEvenDiff (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridEvenDiffX k u ij + gridEvenDiffY k u ij

/-- First-order centered averaging difference along the `x`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridAvgDiffX (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ := oddAvgDiff (1, 0) u ij

/-- First-order centered averaging difference along the `y`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridAvgDiffY (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ := oddAvgDiff (0, 1) u ij

/-- Third-order mixed centered difference `μ δ_x^3` along the `x`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridAvgDiffX3 (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  oddMixedCenteredDiff 1 (1, 0) u ij

/-- Third-order mixed centered difference `μ δ_y^3` along the `y`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridAvgDiffY3 (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  oddMixedCenteredDiff 1 (0, 1) u ij

/-- Three-fold iterated averaging difference `(μ δ_x)^3` along the `x`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridIterAvgDiffX3 (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  oddIteratedAvgDiff 3 (1, 0) u ij

/-- Three-fold iterated averaging difference `(μ δ_y)^3` along the `y`-axis on `ℤ × ℤ → ℝ`. -/
noncomputable def gridIterAvgDiffY3 (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  oddIteratedAvgDiff 3 (0, 1) u ij

/-- Axiswise bilinear dot product `(Dx f)(Dx g) + (Dy f)(Dy g)` on `ℤ × ℤ → ℝ`. -/
def gridAxisDot (Dx Dy : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (f g : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Dx f ij * Dx g ij + Dy f ij * Dy g ij

theorem gridEvenDiffX_def (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffX k u ij = evenCenteredDiff k (1, 0) u ij := rfl

theorem gridEvenDiffY_def (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffY k u ij = evenCenteredDiff k (0, 1) u ij := rfl

theorem gridAxisEvenDiff_def (k : ℕ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridAxisEvenDiff k u ij = gridEvenDiffX k u ij + gridEvenDiffY k u ij := rfl

theorem gridAxisDot_def (Dx Dy : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (f g : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridAxisDot Dx Dy f g ij = Dx f ij * Dx g ij + Dy f ij * Dy g ij := rfl

@[simp, grind =] theorem gridEvenDiffX_zero (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffX 0 u ij = u ij := rfl

@[simp, grind =] theorem gridEvenDiffY_zero (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffY 0 u ij = u ij := rfl

@[simp, grind =] theorem gridEvenDiffX_one (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffX 1 u (i, j) = u (i + 1, j) - 2 * u (i, j) + u (i - 1, j) := by
  simp only [gridEvenDiffX, evenCenteredDiff_one, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero,
    sub_zero, nsmul_eq_mul, Nat.cast_ofNat]

@[simp, grind =] theorem gridEvenDiffY_one (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffY 1 u (i, j) = u (i, j + 1) - 2 * u (i, j) + u (i, j - 1) := by
  simp only [gridEvenDiffY, evenCenteredDiff_one, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero,
    sub_zero, nsmul_eq_mul, Nat.cast_ofNat]

@[simp, grind =] theorem gridAxisEvenDiff_one (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridAxisEvenDiff 1 u (i, j) =
      u (i + 1, j) + u (i - 1, j) + u (i, j + 1) + u (i, j - 1) - 4 * u (i, j) := by
  rw [gridAxisEvenDiff, gridEvenDiffX_one, gridEvenDiffY_one]; ring

@[simp, grind =] theorem gridEvenDiffX_two (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffX 2 u (i, j) =
      u (i + 2, j) - 4 * u (i + 1, j) + 6 * u (i, j) - 4 * u (i - 1, j) + u (i - 2, j) := by
  simp only [gridEvenDiffX, evenCenteredDiff_two, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp, grind =] theorem gridEvenDiffY_two (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffY 2 u (i, j) =
      u (i, j + 2) - 4 * u (i, j + 1) + 6 * u (i, j) - 4 * u (i, j - 1) + u (i, j - 2) := by
  simp only [gridEvenDiffY, evenCenteredDiff_two, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp, grind =] theorem gridEvenDiffX_three (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffX 3 u (i, j) =
      u (i + 3, j) - 6 * u (i + 2, j) + 15 * u (i + 1, j) - 20 * u (i, j) +
        15 * u (i - 1, j) - 6 * u (i - 2, j) + u (i - 3, j) := by
  simp only [gridEvenDiffX, evenCenteredDiff_three, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp, grind =] theorem gridEvenDiffY_three (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridEvenDiffY 3 u (i, j) =
      u (i, j + 3) - 6 * u (i, j + 2) + 15 * u (i, j + 1) - 20 * u (i, j) +
        15 * u (i, j - 1) - 6 * u (i, j - 2) + u (i, j - 3) := by
  simp only [gridEvenDiffY, evenCenteredDiff_three, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp, grind =] theorem gridAvgDiffX_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridAvgDiffX u (i, j) = (1 / 2 : ℝ) * (u (i + 1, j) - u (i - 1, j)) := by
  simp [gridAvgDiffX, oddAvgDiff]

@[simp, grind =] theorem gridAvgDiffY_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridAvgDiffY u (i, j) = (1 / 2 : ℝ) * (u (i, j + 1) - u (i, j - 1)) := by
  simp [gridAvgDiffY, oddAvgDiff]

@[simp, grind =] theorem gridAvgDiffX3_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridAvgDiffX3 u (i, j) =
      (1 / 2 : ℝ) * (u (i + 2, j) - 2 * u (i + 1, j) + 2 * u (i - 1, j) - u (i - 2, j)) := by
  simp only [gridAvgDiffX3, oddMixedCenteredDiff_one, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp, grind =] theorem gridAvgDiffY3_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    gridAvgDiffY3 u (i, j) =
      (1 / 2 : ℝ) * (u (i, j + 2) - 2 * u (i, j + 1) + 2 * u (i, j - 1) - u (i, j - 2)) := by
  simp only [gridAvgDiffY3, oddMixedCenteredDiff_one, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zsmul_eq_mul, Int.cast_ofNat]

@[simp] theorem gridEvenDiffX_add (k : ℕ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffX k (fun p ↦ u p + v p) ij = gridEvenDiffX k u ij + gridEvenDiffX k v ij :=
  evenCenteredDiff_add k (1, 0) u v ij

@[simp] theorem gridEvenDiffY_add (k : ℕ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffY k (fun p ↦ u p + v p) ij = gridEvenDiffY k u ij + gridEvenDiffY k v ij :=
  evenCenteredDiff_add k (0, 1) u v ij

@[simp] theorem gridAxisEvenDiff_add (k : ℕ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridAxisEvenDiff k (fun p ↦ u p + v p) ij =
      gridAxisEvenDiff k u ij + gridAxisEvenDiff k v ij := by
  simp only [gridAxisEvenDiff, gridEvenDiffX_add, gridEvenDiffY_add]; ring

@[simp] theorem gridEvenDiffX_smul (k : ℕ) (c : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffX k (fun p ↦ c * u p) ij = c * gridEvenDiffX k u ij :=
  evenCenteredDiff_smul k (1, 0) c u ij

@[simp] theorem gridEvenDiffY_smul (k : ℕ) (c : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridEvenDiffY k (fun p ↦ c * u p) ij = c * gridEvenDiffY k u ij :=
  evenCenteredDiff_smul k (0, 1) c u ij

@[simp] theorem gridAxisEvenDiff_smul (k : ℕ) (c : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridAxisEvenDiff k (fun p ↦ c * u p) ij = c * gridAxisEvenDiff k u ij := by
  simp only [gridAxisEvenDiff, gridEvenDiffX_smul, gridEvenDiffY_smul]; ring

/-- Horizontal stencil congruence for `gridEvenDiffX`. -/
theorem gridEvenDiffX_congr {k : ℕ} {u v : ℤ × ℤ → ℝ} {i j : ℤ}
    (huv : ∀ m : ℤ, |m| ≤ k → u (i + m, j) = v (i + m, j)) :
    gridEvenDiffX k u (i, j) = gridEvenDiffX k v (i, j) :=
  evenCenteredDiff_congr fun m hm ↦ by simpa using huv m hm

/-- Vertical stencil congruence for `gridEvenDiffY`. -/
theorem gridEvenDiffY_congr {k : ℕ} {u v : ℤ × ℤ → ℝ} {i j : ℤ}
    (huv : ∀ m : ℤ, |m| ≤ k → u (i, j + m) = v (i, j + m)) :
    gridEvenDiffY k u (i, j) = gridEvenDiffY k v (i, j) :=
  evenCenteredDiff_congr fun m hm ↦ by simpa using huv m hm

/-- 2D horizontal 7-point identity `(μ δ_x)^3 = μ δ_x^3 + (1/4) μ δ_x^5`. -/
theorem gridIterAvgDiffX3_eq (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridIterAvgDiffX3 u ij =
      gridAvgDiffX3 u ij + (1 / 4 : ℝ) * oddMixedCenteredDiff 2 (1, 0) u ij :=
  oddIteratedAvgDiff_three_eq (1, 0) u ij

/-- 2D vertical 7-point identity `(μ δ_y)^3 = μ δ_y^3 + (1/4) μ δ_y^5`. -/
theorem gridIterAvgDiffY3_eq (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridIterAvgDiffY3 u ij =
      gridAvgDiffY3 u ij + (1 / 4 : ℝ) * oddMixedCenteredDiff 2 (0, 1) u ij :=
  oddIteratedAvgDiff_three_eq (0, 1) u ij

/-- Symmetry of the axiswise dot product `gridAxisDot`. -/
theorem gridAxisDot_comm (Dx Dy : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (f g : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    gridAxisDot Dx Dy f g ij = gridAxisDot Dx Dy g f ij := by
  simp only [gridAxisDot, mul_comm]

end Grid2D

end NumericalAnalysis
