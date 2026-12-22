module

public import PaperLib.NumericalAnalysis.RootFinding.HalleyIteration
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Tactic.Ring

/-!
# Modified Shaw–Traub Triangular Polynomial and Derivative Evaluation

This module formalizes the modified Shaw–Traub triangular divided-power algorithm for evaluating
a degree-`(n + 1)` polynomial `∑ k ∈ range (n + 2), C (c k) * X ^ k` and its first two
derivatives over arbitrary commutative rings and fields:

1. **Precomputed powers and initial column (`shawTraubPow`, `shawTraubInit`)**: divided-power
   table initialization over any commutative ring `R`.
2. **Triangular difference table (`shawTraubTable`, `shawTraubVal`, `shawTraubDeriv1`,
   `shawTraubDeriv2`)**: recurrence $T_{i+1}^{j+1} = T_i^j + T_i^{j+1}$ with exact row closed
   forms `shawTraubTable_zero_eq`, `shawTraubTable_one_eq`, and `two_mul_shawTraubTable_two_eq`.
3. **Exactness and Halley bridge**: ring-level evaluation identities (`shawTraubVal_eq_eval`,
   `shawTraubTable_one_top`, `two_mul_shawTraubTable_two_top`) and field-level derivative
   identities (`shawTraubDeriv1_eq_eval_derivative`, `shawTraubDeriv2_eq_eval_derivative2`,
   `halleyPolyStep_eq_shawTraub`) for `r ≠ 0`.

## Main declarations

- `NumericalAnalysis.shawTraubPow`, `NumericalAnalysis.shawTraubPow_def`,
  `NumericalAnalysis.shawTraubPow_zero`, `NumericalAnalysis.shawTraubPow_one`,
  `NumericalAnalysis.shawTraubPow_succ`, `NumericalAnalysis.shawTraubPow_eq_pow`.
- `NumericalAnalysis.shawTraubInit`, `NumericalAnalysis.shawTraubInit_def`,
  `NumericalAnalysis.shawTraubInit_of_lt`, `NumericalAnalysis.shawTraubInit_of_le`.
- `NumericalAnalysis.shawTraubTable`, `NumericalAnalysis.shawTraubTable_def`,
  `NumericalAnalysis.shawTraubTable_diag`, `NumericalAnalysis.shawTraubTable_zero_succ`,
  `NumericalAnalysis.shawTraubTable_succ_succ_of_lt`.
- `NumericalAnalysis.shawTraubVal`, `NumericalAnalysis.shawTraubVal_def`,
  `NumericalAnalysis.shawTraubVal_apply`, `NumericalAnalysis.shawTraubDeriv1`,
  `NumericalAnalysis.shawTraubDeriv1_def`, `NumericalAnalysis.shawTraubDeriv1_apply`,
  `NumericalAnalysis.shawTraubDeriv2`, `NumericalAnalysis.shawTraubDeriv2_def`,
  `NumericalAnalysis.shawTraubDeriv2_apply`.
- `NumericalAnalysis.shawTraubTable_zero_eq`, `NumericalAnalysis.shawTraubTable_zero_top`,
  `NumericalAnalysis.shawTraubTable_one_eq`, `NumericalAnalysis.shawTraubTable_one_top`,
  `NumericalAnalysis.two_mul_shawTraubTable_two_eq`,
  `NumericalAnalysis.two_mul_shawTraubTable_two_top`, `NumericalAnalysis.shawTraubVal_eq_eval`,
  `NumericalAnalysis.shawTraubDeriv1_eq_eval_derivative`,
  `NumericalAnalysis.shawTraubDeriv2_eq_eval_derivative2`,
  `NumericalAnalysis.halleyPolyStep_eq_shawTraub`.

## References

* José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort, Mohamed Djemai,
  Alexander G. Loukianov, *On the Efficient Implementation of an Implicit Discrete-Time
  Differentiator*, arXiv:2105.00126 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Private Finset & Polynomial Helpers -/

section PrivateHelpers

private lemma sum_range_sub_eq_sum_range {R : Type*} [AddCommMonoid R] (n m : ℕ) (hm : m ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ Finset.range m, f (n - j) = ∑ l ∈ Finset.Icc (n + 1 - m) n, f l := by
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    refine ⟨n - l, Finset.mem_range.mpr (by omega), by omega⟩

private noncomputable def stCoeffPoly {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) :
    Polynomial R :=
  ∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k

private lemma stCoeffPoly_eval {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (r : R) :
    (stCoeffPoly n c).eval r = ∑ k ∈ Finset.range (n + 2), c k * r ^ k := by
  simp [stCoeffPoly, Polynomial.eval_finsetSum]

private lemma stCoeffPoly_eval_derivative {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R)
    (r : R) :
    (stCoeffPoly n c).derivative.eval r =
      ((n : R) + 1) * c (n + 1) * r ^ n +
        ∑ l ∈ Finset.Icc 1 n, (l : R) * c l * r ^ (l - 1) := by
  rw [stCoeffPoly, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_range_succ]
  have hlow : (∑ l ∈ Finset.range (n + 1), c l * (l : R) * r ^ (l - 1)) =
      ∑ l ∈ Finset.Icc 1 n, (l : R) * c l * r ^ (l - 1) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hlow, add_comm]
  push_cast
  ring

private lemma stCoeffPoly_eval_derivative2 {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R)
    (r : R) :
    (stCoeffPoly n c).derivative.derivative.eval r =
      (n : R) * ((n : R) + 1) * c (n + 1) * r ^ (n - 1) +
        ∑ l ∈ Finset.Icc 2 n, (l : R) * ((l : R) - 1) * c l * r ^ (l - 2) := by
  rw [stCoeffPoly, Polynomial.derivative_sum, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_range_succ]
  have hsub_ic : Finset.Icc 2 n ⊆ Finset.range (n + 1) := by
    intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
  have hlow :
      (∑ l ∈ Finset.range (n + 1), c l * ((l : R) * (((l - 1 : ℕ) : R) * r ^ (l - 1 - 1)))) =
        ∑ l ∈ Finset.Icc 2 n, (l : R) * ((l : R) - 1) * c l * r ^ (l - 2) := by
    refine (Finset.sum_subset hsub_ic ?_).symm.trans ?_
    · intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and, not_le] at hnot
      rcases eq_or_ne l 0 with rfl | hl0
      · simp
      · have hl1 : l = 1 := by omega
        subst hl1; simp
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [Nat.cast_sub (by omega), Nat.cast_one, show l - 1 - 1 = l - 2 by omega]
      ring
  rw [hlow, add_comm]
  congr 1
  push_cast
  ring

end PrivateHelpers

/-! ### 1. Modified Shaw–Traub Over Any Commutative Ring -/

section ShawTraubCommRing

variable {R : Type*} [CommRing R]

/-- Precomputed powers `t_i = r ^ i` (`t_0 = 1`, `t_1 = r`, `t_{i+1} = t_i * r`). -/
def shawTraubPow (r : R) : ℕ → R
  | 0 => 1
  | 1 => r
  | i + 2 => shawTraubPow r (i + 1) * r

/-- Definitional unfolding of `NumericalAnalysis.shawTraubPow`. -/
theorem shawTraubPow_def (r : R) (i : ℕ) :
    shawTraubPow r i =
      match i with
      | 0 => 1
      | 1 => r
      | k + 2 => shawTraubPow r (k + 1) * r := by
  rcases i with _ | _ | k <;> rfl

/-- Base case `i = 0` of `NumericalAnalysis.shawTraubPow`. -/
@[grind =]
theorem shawTraubPow_zero (r : R) : shawTraubPow r 0 = 1 := by rfl

/-- Base case `i = 1` of `NumericalAnalysis.shawTraubPow`. -/
@[grind =]
theorem shawTraubPow_one (r : R) : shawTraubPow r 1 = r := by rfl

/-- Step recurrence `shawTraubPow r (i + 1) = shawTraubPow r i * r`. -/
theorem shawTraubPow_succ (r : R) (i : ℕ) : shawTraubPow r (i + 1) = shawTraubPow r i * r := by
  cases i <;> simp [shawTraubPow]

/-- `shawTraubPow r i` equals `r ^ i` for all `i : ℕ`. -/
@[simp, grind =]
theorem shawTraubPow_eq_pow (r : R) (i : ℕ) : shawTraubPow r i = r ^ i := by
  induction i with
  | zero => rw [shawTraubPow_zero, pow_zero]
  | succ i ih => rw [shawTraubPow_succ, ih, pow_succ]

/-- Initial column `T_i^{-1}` (`0 ≤ i ≤ n`) of the modified Shaw–Traub table. -/
def shawTraubInit (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) : R :=
  if i < n then c (n - i) * shawTraubPow r (n - i) else c 0

/-- Definitional unfolding of `NumericalAnalysis.shawTraubInit`. -/
theorem shawTraubInit_def (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubInit n c r = fun i ↦ if i < n then c (n - i) * shawTraubPow r (n - i) else c 0 := by
  rfl

/-- Evaluation of `NumericalAnalysis.shawTraubInit` for `i < n`. -/
@[simp, grind =]
theorem shawTraubInit_of_lt {n i : ℕ} (hi : i < n) (c : ℕ → R) (r : R) :
    shawTraubInit n c r i = c (n - i) * r ^ (n - i) := by
  simp [shawTraubInit, hi]

/-- Evaluation of `NumericalAnalysis.shawTraubInit` for `n ≤ i`. -/
@[simp, grind =]
theorem shawTraubInit_of_le {n i : ℕ} (hi : n ≤ i) (c : ℕ → R) (r : R) :
    shawTraubInit n c r i = c 0 := by
  have hnot : ¬ (i < n) := by omega
  simp [shawTraubInit, hnot]

/-- Modified Shaw–Traub triangular table `T_i^j` (`j ∈ {0, 1, 2}`, `j ≤ i ≤ n + 1`). -/
def shawTraubTable (n : ℕ) (c : ℕ → R) (r : R) : ℕ → ℕ → R
  | 0, 0 => c (n + 1) * (shawTraubPow r n * r)
  | 0, i + 1 => shawTraubInit n c r i + shawTraubTable n c r 0 i
  | _ + 1, 0 => c (n + 1) * (shawTraubPow r n * r)
  | j + 1, i + 1 =>
    if i + 1 ≤ j + 1 then c (n + 1) * (shawTraubPow r n * r)
    else shawTraubTable n c r j i + shawTraubTable n c r (j + 1) i
termination_by j i => (j, i)

/-- Definitional unfolding of `NumericalAnalysis.shawTraubTable`. -/
theorem shawTraubTable_def (n : ℕ) (c : ℕ → R) (r : R) (j i : ℕ) :
    shawTraubTable n c r j i =
      match j, i with
      | 0, 0 => c (n + 1) * (shawTraubPow r n * r)
      | 0, k + 1 => shawTraubInit n c r k + shawTraubTable n c r 0 k
      | _ + 1, 0 => c (n + 1) * (shawTraubPow r n * r)
      | m + 1, k + 1 =>
        if k + 1 ≤ m + 1 then c (n + 1) * (shawTraubPow r n * r)
        else shawTraubTable n c r m k + shawTraubTable n c r (m + 1) k := by
  rcases j with _ | m <;> rcases i with _ | k <;> simp [shawTraubTable]

/-- Diagonal entries `T_j^j = c (n + 1) * r ^ (n + 1)` of `NumericalAnalysis.shawTraubTable`. -/
@[simp, grind =]
theorem shawTraubTable_diag (n : ℕ) (c : ℕ → R) (r : R) (j : ℕ) :
    shawTraubTable n c r j j = c (n + 1) * r ^ (n + 1) := by
  cases j with
  | zero => simp [shawTraubTable, pow_succ]
  | succ j => simp [shawTraubTable, pow_succ]

/-- Row-`0` recurrence step of `NumericalAnalysis.shawTraubTable`. -/
@[simp, grind =]
theorem shawTraubTable_zero_succ (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    shawTraubTable n c r 0 (i + 1) = shawTraubInit n c r i + shawTraubTable n c r 0 i := by
  simp [shawTraubTable]

/-- Interior recurrence step `T_{i+1}^{j+1} = T_i^j + T_i^{j+1}` for `j < i`. -/
theorem shawTraubTable_succ_succ_of_lt {n j i : ℕ} (hij : j < i) (c : ℕ → R) (r : R) :
    shawTraubTable n c r (j + 1) (i + 1) =
      shawTraubTable n c r j i + shawTraubTable n c r (j + 1) i := by
  have hnot : ¬ (i + 1 ≤ j + 1) := by omega
  rw [shawTraubTable_def]
  simp [hnot]

/-- Modified Shaw–Traub polynomial evaluation `T_{n+1}^0`. -/
def shawTraubVal (n : ℕ) (c : ℕ → R) (r : R) : R :=
  shawTraubTable n c r 0 (n + 1)

/-- Definitional unfolding of `NumericalAnalysis.shawTraubVal`. -/
theorem shawTraubVal_def (n : ℕ) (c : ℕ → R) :
    shawTraubVal n c = fun r ↦ shawTraubTable n c r 0 (n + 1) := by rfl

/-- Evaluation equation for `NumericalAnalysis.shawTraubVal`. -/
@[simp, grind =]
theorem shawTraubVal_apply (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubVal n c r = shawTraubTable n c r 0 (n + 1) := by rfl

/-- Closed-form invariant for row `0` of `shawTraubTable` at `i ≤ n`. -/
theorem shawTraubTable_zero_eq {n i : ℕ} (hi : i ≤ n) (c : ℕ → R) (r : R) :
    shawTraubTable n c r 0 i =
      c (n + 1) * r ^ (n + 1) + ∑ k ∈ Finset.range i, c (n - k) * r ^ (n - k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [shawTraubTable_zero_succ, ih (by omega), shawTraubInit_of_lt (by omega),
      Finset.sum_range_succ]
    ring

/-- Top entry `T_{n+1}^0` equals `(∑ k ∈ range (n + 2), C (c k) * X ^ k).eval r`. -/
theorem shawTraubTable_zero_top (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubTable n c r 0 (n + 1) =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k).eval r := by
  rw [shawTraubTable_zero_succ, shawTraubInit_of_le le_rfl, shawTraubTable_zero_eq le_rfl,
    ← stCoeffPoly, stCoeffPoly_eval, sum_range_sub_eq_sum_range n n le_rfl (fun l ↦ c l * r ^ l),
    show n + 1 - n = 1 by omega, Finset.sum_range_succ]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one]
  ring

/-- Correctness of modified Shaw–Traub polynomial evaluation over any commutative ring `R`. -/
theorem shawTraubVal_eq_eval (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubVal n c r =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k).eval r :=
  shawTraubTable_zero_top n c r

/-- Closed-form invariant for row `1` of `shawTraubTable` at `1 ≤ i ≤ n + 1`. -/
theorem shawTraubTable_one_eq {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (c : ℕ → R) (r : R) :
    shawTraubTable n c r 1 i =
      (i : R) * c (n + 1) * r ^ (n + 1) +
        ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have hi1' : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rw [shawTraubTable_succ_succ_of_lt hi1', shawTraubTable_zero_eq (by omega),
        ih hi1' (by omega), Nat.add_sub_cancel]
      have hsplit : ∑ m ∈ Finset.range i, c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 1), c (n - m) * r ^ (n - m) +
            c (n - (i - 1)) * r ^ (n - (i - 1)) := by
        nth_rw 1 [show i = (i - 1) + 1 by omega, Finset.sum_range_succ]
      have hcomb : ∑ m ∈ Finset.range (i - 1), c (n - m) * r ^ (n - m) +
          ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 1), ((i - m : ℕ) : R) * c (n - m) * r ^ (n - m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [show i - m = (i - 1 - m) + 1 by omega]
        push_cast
        ring
      have htop : ∑ m ∈ Finset.range i, ((i - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 1), ((i - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
            c (n - (i - 1)) * r ^ (n - (i - 1)) := by
        nth_rw 1 [show i = (i - 1) + 1 by omega, Finset.sum_range_succ]
        rw [show i - (i - 1) = 1 by omega, Nat.cast_one, one_mul]
      rw [hsplit, htop]
      have hre :
          c (n + 1) * r ^ (n + 1) +
              (∑ m ∈ Finset.range (i - 1), c (n - m) * r ^ (n - m) +
                c (n - (i - 1)) * r ^ (n - (i - 1))) +
              ((i : R) * c (n + 1) * r ^ (n + 1) +
                ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m)) =
            ((i : R) + 1) * c (n + 1) * r ^ (n + 1) +
              (∑ m ∈ Finset.range (i - 1), c (n - m) * r ^ (n - m) +
                ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m)) +
              c (n - (i - 1)) * r ^ (n - (i - 1)) := by ring
      rw [hre, hcomb]
      push_cast
      ring

/-- Top entry `T_{n+1}^1` equals `r * p'.eval r`. -/
theorem shawTraubTable_one_top (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubTable n c r 1 (n + 1) =
      r * (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (c k) * Polynomial.X ^ k).derivative.eval r := by
  rw [shawTraubTable_one_eq (by omega) le_rfl, Nat.add_sub_cancel, ← stCoeffPoly,
    stCoeffPoly_eval_derivative, mul_add, Finset.mul_sum]
  have hsum : ∑ m ∈ Finset.range n, ((n - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
      ∑ m ∈ Finset.range n, r * (((n - m : ℕ) : R) * c (n - m) * r ^ (n - m - 1)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hr : r ^ (n - m) = r * r ^ (n - m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hr]
    ring
  rw [hsum, sum_range_sub_eq_sum_range n n le_rfl (fun l ↦ r * ((l : R) * c l * r ^ (l - 1))),
    show n + 1 - n = 1 by omega]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [pow_succ']
  ring

/-- Closed-form invariant for `2 * shawTraubTable n c r 2 i` at `2 ≤ i ≤ n + 1`. -/
theorem two_mul_shawTraubTable_two_eq {n i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ n + 1) (c : ℕ → R)
    (r : R) :
    2 * shawTraubTable n c r 2 i =
      (i : R) * ((i : R) - 1) * c (n + 1) * r ^ (n + 1) +
        ∑ m ∈ Finset.range (i - 2),
          ((i - 1 - m : ℕ) : R) * ((i - 2 - m : ℕ) : R) * c (n - m) * r ^ (n - m) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · simp only [Nat.reduceAdd, shawTraubTable_diag, Nat.cast_ofNat, Nat.reduceSub,
        Finset.range_zero, Finset.sum_empty, add_zero]
      ring
    · have hi1' : 2 ≤ i := by omega
      have hs1 : i + 1 - 2 = i - 1 := by omega
      rw [shawTraubTable_succ_succ_of_lt hi1', mul_add,
        shawTraubTable_one_eq (by omega) (by omega), ih hi1' (by omega), Nat.add_sub_cancel,
        hs1]
      have hsplit : ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 2), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
            1 * c (n - (i - 2)) * r ^ (n - (i - 2)) := by
        nth_rw 1 [show i - 1 = (i - 2) + 1 by omega, Finset.sum_range_succ]
        rw [show i - 1 - (i - 2) = 1 by omega, Nat.cast_one]
      have hcomb :
          2 * ∑ m ∈ Finset.range (i - 2), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
            ∑ m ∈ Finset.range (i - 2),
              ((i - 1 - m : ℕ) : R) * ((i - 2 - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 2),
            ((i - m : ℕ) : R) * ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [show i - m = (i - 2 - m) + 2 by omega, show i - 1 - m = (i - 2 - m) + 1 by omega]
        push_cast
        ring
      have htop : ∑ m ∈ Finset.range (i - 1),
          ((i - m : ℕ) : R) * ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
          ∑ m ∈ Finset.range (i - 2),
              ((i - m : ℕ) : R) * ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
            2 * 1 * c (n - (i - 2)) * r ^ (n - (i - 2)) := by
        nth_rw 1 [show i - 1 = (i - 2) + 1 by omega, Finset.sum_range_succ]
        rw [show i - (i - 2) = 2 by omega, show i - 1 - (i - 2) = 1 by omega]
        norm_num
      rw [hsplit, htop]
      have hre :
          2 * ((i : R) * c (n + 1) * r ^ (n + 1) +
              (∑ m ∈ Finset.range (i - 2), ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
                1 * c (n - (i - 2)) * r ^ (n - (i - 2)))) +
              ((i : R) * ((i : R) - 1) * c (n + 1) * r ^ (n + 1) +
                ∑ m ∈ Finset.range (i - 2),
                  ((i - 1 - m : ℕ) : R) * ((i - 2 - m : ℕ) : R) * c (n - m) * r ^ (n - m)) =
            (2 * (i : R) + (i : R) * ((i : R) - 1)) * c (n + 1) * r ^ (n + 1) +
              (2 * ∑ m ∈ Finset.range (i - 2),
                  ((i - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) +
                ∑ m ∈ Finset.range (i - 2),
                  ((i - 1 - m : ℕ) : R) * ((i - 2 - m : ℕ) : R) * c (n - m) * r ^ (n - m)) +
              2 * 1 * c (n - (i - 2)) * r ^ (n - (i - 2)) := by ring
      rw [hre, hcomb]
      push_cast
      ring

/-- Top entry `2 * T_{n+1}^2` equals `r ^ 2 * p''.eval r` for `1 ≤ n`. -/
theorem two_mul_shawTraubTable_two_top {n : ℕ} (hn : 1 ≤ n) (c : ℕ → R) (r : R) :
    2 * shawTraubTable n c r 2 (n + 1) =
      r ^ 2 * (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (c k) * Polynomial.X ^ k).derivative.derivative.eval r := by
  rw [two_mul_shawTraubTable_two_eq (by omega) le_rfl, ← stCoeffPoly, stCoeffPoly_eval_derivative2,
    mul_add, Finset.mul_sum]
  rw [show n + 1 - 2 = n - 1 by omega, Nat.add_sub_cancel]
  have hsum : ∑ m ∈ Finset.range (n - 1),
      ((n - m : ℕ) : R) * ((n - 1 - m : ℕ) : R) * c (n - m) * r ^ (n - m) =
      ∑ m ∈ Finset.range (n - 1),
        r ^ 2 * (((n - m : ℕ) : R) * (((n - m : ℕ) : R) - 1) * c (n - m) * r ^ (n - m - 2)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hr : r ^ (n - m) = r ^ 2 * r ^ (n - m - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hs1 : n - 1 - m = n - m - 1 := by omega
    have hs2 : ((n - m - 1 : ℕ) : R) = ((n - m : ℕ) : R) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hr, hs1, hs2]
    ring
  rw [hsum, sum_range_sub_eq_sum_range n (n - 1) (Nat.sub_le n 1)
    (fun l ↦ r ^ 2 * ((l : R) * ((l : R) - 1) * c l * r ^ (l - 2)))]
  have hlo : n + 1 - (n - 1) = 2 := by omega
  have hrtop : r ^ (n + 1) = r ^ 2 * r ^ (n - 1) := by
    rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
  rw [hlo]
  congr 1
  rw [hrtop]
  push_cast
  ring

end ShawTraubCommRing

/-! ### 2. Derivative Divisions and Halley Bridge Over Fields -/

section ShawTraubField

variable {R : Type*} [Field R]

/-- Modified Shaw–Traub first-derivative evaluation `T_{n+1}^1 / t_1`. -/
def shawTraubDeriv1 (n : ℕ) (c : ℕ → R) (r : R) : R :=
  shawTraubTable n c r 1 (n + 1) / shawTraubPow r 1

/-- Definitional unfolding of `NumericalAnalysis.shawTraubDeriv1`. -/
theorem shawTraubDeriv1_def (n : ℕ) (c : ℕ → R) :
    shawTraubDeriv1 n c = fun r ↦ shawTraubTable n c r 1 (n + 1) / shawTraubPow r 1 := by rfl

/-- Evaluation equation for `NumericalAnalysis.shawTraubDeriv1`. -/
@[simp, grind =]
theorem shawTraubDeriv1_apply (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubDeriv1 n c r = shawTraubTable n c r 1 (n + 1) / r := by
  rw [shawTraubDeriv1, shawTraubPow_one]

/-- Modified Shaw–Traub second-derivative evaluation `2 * (T_{n+1}^2 / t_2)`. -/
def shawTraubDeriv2 (n : ℕ) (c : ℕ → R) (r : R) : R :=
  2 * (shawTraubTable n c r 2 (n + 1) / shawTraubPow r 2)

/-- Definitional unfolding of `NumericalAnalysis.shawTraubDeriv2`. -/
theorem shawTraubDeriv2_def (n : ℕ) (c : ℕ → R) :
    shawTraubDeriv2 n c =
      fun r ↦ 2 * (shawTraubTable n c r 2 (n + 1) / shawTraubPow r 2) := by rfl

/-- Evaluation equation for `NumericalAnalysis.shawTraubDeriv2`. -/
@[simp, grind =]
theorem shawTraubDeriv2_apply (n : ℕ) (c : ℕ → R) (r : R) :
    shawTraubDeriv2 n c r = 2 * (shawTraubTable n c r 2 (n + 1) / r ^ 2) := by
  rw [shawTraubDeriv2, shawTraubPow_eq_pow]

/-- Correctness of modified Shaw–Traub first-derivative evaluation for `r ≠ 0`. -/
theorem shawTraubDeriv1_eq_eval_derivative (n : ℕ) (c : ℕ → R) {r : R} (hr : r ≠ 0) :
    shawTraubDeriv1 n c r =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k).derivative.eval r := by
  rw [shawTraubDeriv1_apply, shawTraubTable_one_top, mul_div_cancel_left₀ _ hr]

/-- Correctness of modified Shaw–Traub second-derivative evaluation for `1 ≤ n` and `r ≠ 0`. -/
theorem shawTraubDeriv2_eq_eval_derivative2 {n : ℕ} (hn : 1 ≤ n) (c : ℕ → R) {r : R}
    (hr : r ≠ 0) :
    shawTraubDeriv2 n c r =
      (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (c k) * Polynomial.X ^ k).derivative.derivative.eval r := by
  rw [shawTraubDeriv2_apply, ← mul_div_assoc, two_mul_shawTraubTable_two_top hn,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]

/-- For `1 ≤ n` and `r ≠ 0` over any field `R`, the Halley step using modified Shaw–Traub
evaluation coincides with `halleyPolyStep`. -/
theorem halleyPolyStep_eq_shawTraub {n : ℕ} (hn : 1 ≤ n) (c : ℕ → R) {r : R} (hr : r ≠ 0) :
    halleyPolyStep (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k) r =
      halleyEvalStep (shawTraubVal n c r) (shawTraubDeriv1 n c r) (shawTraubDeriv2 n c r) r := by
  rw [halleyPolyStep_apply, halleyEvalStep_apply, shawTraubVal_eq_eval,
    shawTraubDeriv1_eq_eval_derivative n c hr, shawTraubDeriv2_eq_eval_derivative2 hn c hr]

end ShawTraubField

end NumericalAnalysis

end
