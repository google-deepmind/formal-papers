module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Horner
public import PaperLib.NumericalAnalysis.RootFinding.HalleyIteration
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-!
# Horner Polynomial Derivatives and Simultaneous Synthetic-Division Horner Evaluation

This module develops commutative-semiring and commutative-ring Horner evaluators for univariate
polynomials and their first two derivatives:

1. **Horner polynomial and derivative bridges (`hornerPolyEval`, `hornerDeriv1Eval`,
   `hornerDeriv2Eval`)**: instantiates `NumericalAnalysis.hornerEval` from
   `PaperLib.NumericalAnalysis.IntervalArithmetic.Horner` to evaluate any `p : Polynomial R`
   along with `p.derivative` and `p.derivative.derivative` over arbitrary commutative semirings `R`,
   proving exact agreement (`hornerPolyEval_eq_eval`, `hornerDeriv1Eval_eq_eval_derivative`,
   `hornerDeriv2Eval_eq_eval_derivative2`).
2. **Simultaneous synthetic-division Horner evaluation (`simHornerF`, `simHornerDF`,
   `simHornerDDF`, `simHornerFinalF`, `simHornerVal`, `simHornerDeriv1`, `simHornerDeriv2`)**:
   single-pass simultaneous recurrence computing a degree-`(n + 1)` polynomial and its first two
   derivatives over any commutative ring `R`, with step-by-step closed-form loop invariants,
   exactness theorems for `2 ≤ n`, and agreement with `NumericalAnalysis.halleyPolyStep` over
   arbitrary fields.

## Main declarations

- `NumericalAnalysis.hornerPolyEval`, `NumericalAnalysis.hornerPolyEval_def`,
  `NumericalAnalysis.hornerPolyEval_eq_eval`, `NumericalAnalysis.hornerDeriv1Eval`,
  `NumericalAnalysis.hornerDeriv1Eval_def`,
  `NumericalAnalysis.hornerDeriv1Eval_eq_eval_derivative`, `NumericalAnalysis.hornerDeriv2Eval`,
  `NumericalAnalysis.hornerDeriv2Eval_def`,
  `NumericalAnalysis.hornerDeriv2Eval_eq_eval_derivative2`.
- `NumericalAnalysis.simHornerF`, `NumericalAnalysis.simHornerF_def`,
  `NumericalAnalysis.simHornerF_zero`, `NumericalAnalysis.simHornerF_succ`,
  `NumericalAnalysis.simHornerDF`, `NumericalAnalysis.simHornerDF_def`,
  `NumericalAnalysis.simHornerDF_zero`, `NumericalAnalysis.simHornerDF_succ`,
  `NumericalAnalysis.simHornerDDF`, `NumericalAnalysis.simHornerDDF_def`,
  `NumericalAnalysis.simHornerDDF_zero`, `NumericalAnalysis.simHornerDDF_succ`,
  `NumericalAnalysis.simHornerFinalF`, `NumericalAnalysis.simHornerFinalF_def`,
  `NumericalAnalysis.simHornerFinalF_apply`, `NumericalAnalysis.simHornerVal`,
  `NumericalAnalysis.simHornerVal_def`, `NumericalAnalysis.simHornerVal_apply`,
  `NumericalAnalysis.simHornerDeriv1`, `NumericalAnalysis.simHornerDeriv1_def`,
  `NumericalAnalysis.simHornerDeriv1_apply`, `NumericalAnalysis.simHornerDeriv2`,
  `NumericalAnalysis.simHornerDeriv2_def`, `NumericalAnalysis.simHornerDeriv2_apply`.
- `NumericalAnalysis.simHornerF_eq`, `NumericalAnalysis.simHornerDF_eq`,
  `NumericalAnalysis.two_mul_simHornerDDF_eq`, `NumericalAnalysis.simHornerVal_eq_sum`,
  `NumericalAnalysis.simHornerDeriv1_eq_sum`, `NumericalAnalysis.simHornerDeriv2_eq_sum`,
  `NumericalAnalysis.simHornerVal_eq_eval`,
  `NumericalAnalysis.simHornerDeriv1_eq_eval_derivative`,
  `NumericalAnalysis.simHornerDeriv2_eq_eval_derivative2`,
  `NumericalAnalysis.halleyPolyStep_eq_simHorner`.

## References

* José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort, Mohamed Djemai,
  Alexander G. Loukianov, *On the Efficient Implementation of an Implicit Discrete-Time
  Differentiator*, arXiv:2105.00126 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Private Finset Reindexing Helpers -/

section PrivateHelpers

private lemma Icc_zero_eq_range (k : ℕ) : Finset.Icc 0 k = Finset.range (k + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

private lemma sum_Icc_zero_succ {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 0 (k + 1), f j = (∑ j ∈ Finset.Icc 0 k, f j) + f (k + 1) := by
  rw [Icc_zero_eq_range, Icc_zero_eq_range, Finset.sum_range_succ]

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

private lemma mul_sum_Icc_pow_sub {R : Type*} [CommSemiring R] (k : ℕ) (r : R) (g : ℕ → R) :
    r * ∑ j ∈ Finset.Icc 0 k, g j * r ^ (k - j) =
      ∑ j ∈ Finset.Icc 0 k, g j * r ^ (k + 1 - j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma sum_range_mul_pow_sub_mul {R : Type*} [CommSemiring R] (n : ℕ) (r : R) (g : ℕ → R) :
    (∑ j ∈ Finset.range n, g j * r ^ (n - 1 - j)) * r =
      ∑ j ∈ Finset.range n, g j * r ^ (n - j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hpow : n - j = (n - 1 - j) + 1 := by omega
  rw [mul_assoc, hpow, pow_succ]

private noncomputable def coeffPoly {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k

private lemma coeffPoly_eval {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (r : R) :
    (coeffPoly n c).eval r = ∑ k ∈ Finset.range (n + 2), c k * r ^ k := by
  simp [coeffPoly, Polynomial.eval_finsetSum]

private lemma coeffPoly_eval_derivative {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R)
    (r : R) :
    (coeffPoly n c).derivative.eval r =
      ((n : R) + 1) * c (n + 1) * r ^ n +
        ∑ l ∈ Finset.Icc 1 n, (l : R) * c l * r ^ (l - 1) := by
  rw [coeffPoly, Polynomial.derivative_sum]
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

private lemma coeffPoly_eval_derivative2 {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R)
    (r : R) :
    (coeffPoly n c).derivative.derivative.eval r =
      (n : R) * ((n : R) + 1) * c (n + 1) * r ^ (n - 1) +
        ∑ l ∈ Finset.Icc 2 n, (l : R) * ((l : R) - 1) * c l * r ^ (l - 2) := by
  rw [coeffPoly, Polynomial.derivative_sum, Polynomial.derivative_sum]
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

/-! ### 1. Horner Polynomial and Derivative Bridges -/

section HornerPolyBridge

variable {R : Type*} [CommSemiring R]

/-- Horner evaluation of an arbitrary polynomial `p : Polynomial R` at `r : R`, directly using
`NumericalAnalysis.hornerEval`. -/
noncomputable def hornerPolyEval (p : Polynomial R) (r : R) : R :=
  hornerEval (· + ·) (· * ·) p.natDegree (fun k ↦ p.coeff k) r

/-- Definitional unfolding of `NumericalAnalysis.hornerPolyEval`. -/
theorem hornerPolyEval_def (p : Polynomial R) (r : R) :
    hornerPolyEval p r = hornerEval (· + ·) (· * ·) p.natDegree (fun k ↦ p.coeff k) r := by rfl

/-- Exact equivalence `hornerPolyEval p r = p.eval r` over any commutative semiring `R`. -/
@[simp, grind =]
theorem hornerPolyEval_eq_eval (p : Polynomial R) (r : R) :
    hornerPolyEval p r = p.eval r := by
  rw [hornerPolyEval_def, hornerEval_eq_poly_eval]
  congr 1
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hk)).symm

/-- Horner evaluation of the first derivative `p.derivative` at `r : R` via coefficient sequence
`k ↦ ((k + 1 : R)) * p.coeff (k + 1)`. -/
noncomputable def hornerDeriv1Eval (p : Polynomial R) (r : R) : R :=
  hornerEval (· + ·) (· * ·) (p.natDegree - 1) (fun k ↦ ((k + 1 : ℕ) : R) * p.coeff (k + 1)) r

/-- Definitional unfolding of `NumericalAnalysis.hornerDeriv1Eval`. -/
theorem hornerDeriv1Eval_def (p : Polynomial R) (r : R) :
    hornerDeriv1Eval p r =
      hornerEval (· + ·) (· * ·) (p.natDegree - 1)
        (fun k ↦ ((k + 1 : ℕ) : R) * p.coeff (k + 1)) r := by rfl

/-- Exact algebraic equivalence `hornerDeriv1Eval p r = p.derivative.eval r`. -/
@[simp, grind =]
theorem hornerDeriv1Eval_eq_eval_derivative (p : Polynomial R) (r : R) :
    hornerDeriv1Eval p r = p.derivative.eval r := by
  rw [hornerDeriv1Eval_def, hornerEval_eq_sum, ← hornerPolyEval_eq_eval, hornerPolyEval_def,
    hornerEval_eq_sum]
  have hder : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hr2 : (∑ k ∈ Finset.range (p.derivative.natDegree + 1),
      p.derivative.coeff k * r ^ k) =
      ∑ k ∈ Finset.range (p.natDegree - 1 + 1),
        p.derivative.coeff k * r ^ k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    have hc : p.derivative.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hnot)
    simp [hc]
  rw [hr2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_derivative]
  push_cast
  ring

/-- Horner evaluation of the second derivative `p.derivative.derivative` at `r : R`. -/
noncomputable def hornerDeriv2Eval (p : Polynomial R) (r : R) : R :=
  hornerEval (· + ·) (· * ·) (p.natDegree - 2)
    (fun k ↦ ((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R) * p.coeff (k + 2)) r

/-- Definitional unfolding of `NumericalAnalysis.hornerDeriv2Eval`. -/
theorem hornerDeriv2Eval_def (p : Polynomial R) (r : R) :
    hornerDeriv2Eval p r =
      hornerEval (· + ·) (· * ·) (p.natDegree - 2)
        (fun k ↦ ((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R) * p.coeff (k + 2)) r := by rfl

/-- Exact algebraic equivalence `hornerDeriv2Eval p r = p.derivative.derivative.eval r`. -/
@[simp, grind =]
theorem hornerDeriv2Eval_eq_eval_derivative2 (p : Polynomial R) (r : R) :
    hornerDeriv2Eval p r = p.derivative.derivative.eval r := by
  rw [hornerDeriv2Eval_def, hornerEval_eq_sum, ← hornerPolyEval_eq_eval, hornerPolyEval_def,
    hornerEval_eq_sum]
  have hder2 : p.derivative.derivative.natDegree ≤ p.natDegree - 2 := by
    calc
      p.derivative.derivative.natDegree ≤ p.derivative.natDegree - 1 :=
        Polynomial.natDegree_derivative_le _
      _ ≤ (p.natDegree - 1) - 1 := Nat.sub_le_sub_right (Polynomial.natDegree_derivative_le p) 1
      _ = p.natDegree - 2 := by omega
  have hr2 : (∑ k ∈ Finset.range (p.derivative.derivative.natDegree + 1),
      p.derivative.derivative.coeff k * r ^ k) =
      ∑ k ∈ Finset.range (p.natDegree - 2 + 1),
        p.derivative.derivative.coeff k * r ^ k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    have hc : p.derivative.derivative.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hnot)
    simp [hc]
  rw [hr2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  push_cast
  ring

end HornerPolyBridge

/-! ### 2. Simultaneous Synthetic-Division Horner Evaluation -/

section SimHorner

section SimHornerCommRing

variable {R : Type*} [CommRing R]

/-- Primary simultaneous Horner recurrence `F_i` (`c (n+1)` is the degree-`(n+1)` coefficient). -/
def simHornerF (n : ℕ) (c : ℕ → R) (r : R) : ℕ → R
  | 0 => c (n + 1) * r + c n
  | i + 1 => r * simHornerF n c r i + c (n - i - 1)

/-- Definitional unfolding of `NumericalAnalysis.simHornerF`. -/
theorem simHornerF_def (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerF n c r i =
      match i with
      | 0 => c (n + 1) * r + c n
      | k + 1 => r * simHornerF n c r k + c (n - k - 1) := by
  cases i <;> rfl

/-- Base case `i = 0` of `NumericalAnalysis.simHornerF`. -/
@[simp, grind =]
theorem simHornerF_zero (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerF n c r 0 = c (n + 1) * r + c n := by rfl

/-- Recursive step of `NumericalAnalysis.simHornerF`. -/
@[simp, grind =]
theorem simHornerF_succ (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerF n c r (i + 1) = r * simHornerF n c r i + c (n - i - 1) := by rfl

/-- First-derivative simultaneous Horner recurrence `dF_i`. -/
def simHornerDF (n : ℕ) (c : ℕ → R) (r : R) : ℕ → R
  | 0 => c (n + 1) * r + simHornerF n c r 0
  | i + 1 => r * simHornerDF n c r i + simHornerF n c r (i + 1)

/-- Definitional unfolding of `NumericalAnalysis.simHornerDF`. -/
theorem simHornerDF_def (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerDF n c r i =
      match i with
      | 0 => c (n + 1) * r + simHornerF n c r 0
      | k + 1 => r * simHornerDF n c r k + simHornerF n c r (k + 1) := by
  cases i <;> rfl

/-- Base case `i = 0` of `NumericalAnalysis.simHornerDF`. -/
@[simp, grind =]
theorem simHornerDF_zero (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerDF n c r 0 = c (n + 1) * r + simHornerF n c r 0 := by rfl

/-- Recursive step of `NumericalAnalysis.simHornerDF`. -/
@[simp, grind =]
theorem simHornerDF_succ (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerDF n c r (i + 1) = r * simHornerDF n c r i + simHornerF n c r (i + 1) := by rfl

/-- Second-derivative simultaneous Horner recurrence `ddF_i`. -/
def simHornerDDF (n : ℕ) (c : ℕ → R) (r : R) : ℕ → R
  | 0 => c (n + 1) * r + simHornerDF n c r 0
  | i + 1 => r * simHornerDDF n c r i + simHornerDF n c r (i + 1)

/-- Definitional unfolding of `NumericalAnalysis.simHornerDDF`. -/
theorem simHornerDDF_def (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerDDF n c r i =
      match i with
      | 0 => c (n + 1) * r + simHornerDF n c r 0
      | k + 1 => r * simHornerDDF n c r k + simHornerDF n c r (k + 1) := by
  cases i <;> rfl

/-- Base case `i = 0` of `NumericalAnalysis.simHornerDDF`. -/
@[simp, grind =]
theorem simHornerDDF_zero (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerDDF n c r 0 = c (n + 1) * r + simHornerDF n c r 0 := by rfl

/-- Recursive step of `NumericalAnalysis.simHornerDDF`. -/
@[simp, grind =]
theorem simHornerDDF_succ (n : ℕ) (c : ℕ → R) (r : R) (i : ℕ) :
    simHornerDDF n c r (i + 1) = r * simHornerDDF n c r i + simHornerDF n c r (i + 1) := by rfl

/-- Terminal value `F_{n-1} = r * F_{n-2} + c 1` of simultaneous Horner evaluation. -/
def simHornerFinalF (n : ℕ) (c : ℕ → R) (r : R) : R :=
  r * simHornerF n c r (n - 2) + c 1

/-- Definitional unfolding of `NumericalAnalysis.simHornerFinalF`. -/
theorem simHornerFinalF_def (n : ℕ) (c : ℕ → R) :
    simHornerFinalF n c = fun r ↦ r * simHornerF n c r (n - 2) + c 1 := by rfl

/-- Evaluation equation for `NumericalAnalysis.simHornerFinalF`. -/
@[simp, grind =]
theorem simHornerFinalF_apply (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerFinalF n c r = r * simHornerF n c r (n - 2) + c 1 := by rfl

/-- Simultaneous Horner polynomial value `r * F_{n-1} + c 0`. -/
def simHornerVal (n : ℕ) (c : ℕ → R) (r : R) : R :=
  r * simHornerFinalF n c r + c 0

/-- Definitional unfolding of `NumericalAnalysis.simHornerVal`. -/
theorem simHornerVal_def (n : ℕ) (c : ℕ → R) :
    simHornerVal n c = fun r ↦ r * simHornerFinalF n c r + c 0 := by rfl

/-- Evaluation equation for `NumericalAnalysis.simHornerVal`. -/
@[simp, grind =]
theorem simHornerVal_apply (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerVal n c r = r * simHornerFinalF n c r + c 0 := by rfl

/-- Simultaneous Horner first-derivative evaluation `r * dF_{n-2} + F_{n-1}`. -/
def simHornerDeriv1 (n : ℕ) (c : ℕ → R) (r : R) : R :=
  r * simHornerDF n c r (n - 2) + simHornerFinalF n c r

/-- Definitional unfolding of `NumericalAnalysis.simHornerDeriv1`. -/
theorem simHornerDeriv1_def (n : ℕ) (c : ℕ → R) :
    simHornerDeriv1 n c = fun r ↦ r * simHornerDF n c r (n - 2) + simHornerFinalF n c r := by rfl

/-- Evaluation equation for `NumericalAnalysis.simHornerDeriv1`. -/
@[simp, grind =]
theorem simHornerDeriv1_apply (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerDeriv1 n c r = r * simHornerDF n c r (n - 2) + simHornerFinalF n c r := by rfl

/-- Simultaneous Horner second-derivative evaluation `2 * ddF_{n-2}`. -/
def simHornerDeriv2 (n : ℕ) (c : ℕ → R) (r : R) : R :=
  2 * simHornerDDF n c r (n - 2)

/-- Definitional unfolding of `NumericalAnalysis.simHornerDeriv2`. -/
theorem simHornerDeriv2_def (n : ℕ) (c : ℕ → R) :
    simHornerDeriv2 n c = fun r ↦ 2 * simHornerDDF n c r (n - 2) := by rfl

/-- Evaluation equation for `NumericalAnalysis.simHornerDeriv2`. -/
@[simp, grind =]
theorem simHornerDeriv2_apply (n : ℕ) (c : ℕ → R) (r : R) :
    simHornerDeriv2 n c r = 2 * simHornerDDF n c r (n - 2) := by rfl

/-- Closed-form loop invariant for `simHornerF n c r k` over any commutative ring `R`. -/
theorem simHornerF_eq (n : ℕ) (c : ℕ → R) (r : R) (k : ℕ) :
    simHornerF n c r k =
      c (n + 1) * r ^ (k + 1) + ∑ j ∈ Finset.Icc 0 k, c (n - j) * r ^ (k - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [simHornerF_succ, ih, mul_add, sum_Icc_zero_succ]
    have hsubn : n - k - 1 = n - (k + 1) := by omega
    simp only [Nat.sub_self, pow_zero, mul_one, hsubn]
    rw [mul_sum_Icc_pow_sub k r (fun j ↦ c (n - j)), ← mul_assoc, mul_comm r (c (n + 1)),
      mul_assoc, ← pow_succ']
    ring

/-- Closed-form loop invariant for `simHornerDF n c r k` over any commutative ring `R`. -/
theorem simHornerDF_eq (n : ℕ) (c : ℕ → R) (r : R) (k : ℕ) :
    simHornerDF n c r k =
      ((k : R) + 2) * c (n + 1) * r ^ (k + 1) +
        ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k - j) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [simHornerDF_succ, ih, simHornerF_eq, sum_Icc_zero_succ, sum_Icc_zero_succ]
    have hmul :
        r * ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k - j) =
          ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) := by
      simpa only [mul_assoc] using
        mul_sum_Icc_pow_sub k r (fun j ↦ ((k - j : ℕ) + 1 : R) * c (n - j))
    have hcomb :
        ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) +
          ∑ j ∈ Finset.Icc 0 k, c (n - j) * r ^ (k + 1 - j) =
        ∑ j ∈ Finset.Icc 0 k, ((k + 1 - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [show k + 1 - j = (k - j) + 1 by omega]
      push_cast
      ring
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
    rw [mul_add, hmul]
    have h1 :
        r * (((k : R) + 2) * c (n + 1) * r ^ (k + 1)) +
            ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) +
            (c (n + 1) * r ^ (k + 1 + 1) +
              (∑ j ∈ Finset.Icc 0 k, c (n - j) * r ^ (k + 1 - j) + c (n - (k + 1)))) =
          (r * (((k : R) + 2) * c (n + 1) * r ^ (k + 1)) + c (n + 1) * r ^ (k + 1 + 1)) +
            (∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) +
              ∑ j ∈ Finset.Icc 0 k, c (n - j) * r ^ (k + 1 - j)) +
            c (n - (k + 1)) := by ring
    rw [h1, hcomb, pow_succ' r (k + 1)]
    push_cast
    ring

/-- Closed-form loop invariant for `2 * simHornerDDF n c r k` over any commutative ring `R`. -/
theorem two_mul_simHornerDDF_eq (n : ℕ) (c : ℕ → R) (r : R) (k : ℕ) :
    2 * simHornerDDF n c r k =
      ((k : R) + 2) * ((k : R) + 3) * c (n + 1) * r ^ (k + 1) +
        ∑ j ∈ Finset.Icc 0 k,
          ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k - j) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [simHornerDDF_succ, mul_add, ← mul_assoc, mul_comm 2 r, mul_assoc, ih, simHornerDF_eq,
      sum_Icc_zero_succ, sum_Icc_zero_succ]
    have hmul :
        r * ∑ j ∈ Finset.Icc 0 k,
            ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k - j) =
          ∑ j ∈ Finset.Icc 0 k,
            ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k + 1 - j) := by
      simpa only [mul_assoc] using mul_sum_Icc_pow_sub k r
        (fun j ↦ ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j))
    have hcomb :
        ∑ j ∈ Finset.Icc 0 k,
            ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k + 1 - j) +
          2 * ∑ j ∈ Finset.Icc 0 k, ((k + 1 - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) =
        ∑ j ∈ Finset.Icc 0 k,
            ((k + 1 - j : ℕ) + 1 : R) * ((k + 1 - j : ℕ) + 2 : R) *
              c (n - j) * r ^ (k + 1 - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [show k + 1 - j = (k - j) + 1 by omega]
      push_cast
      ring
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
    rw [mul_add, hmul]
    have h1 :
        r * (((k : R) + 2) * ((k : R) + 3) * c (n + 1) * r ^ (k + 1)) +
            ∑ j ∈ Finset.Icc 0 k,
              ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k + 1 - j) +
            2 * ((((k + 1 : ℕ) : R) + 2) * c (n + 1) * r ^ (k + 1 + 1) +
              (∑ j ∈ Finset.Icc 0 k, ((k + 1 - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j) +
                c (n - (k + 1)))) =
          (r * (((k : R) + 2) * ((k : R) + 3) * c (n + 1) * r ^ (k + 1)) +
            2 * ((((k + 1 : ℕ) : R) + 2) * c (n + 1) * r ^ (k + 1 + 1))) +
            (∑ j ∈ Finset.Icc 0 k,
                ((k - j : ℕ) + 1 : R) * ((k - j : ℕ) + 2 : R) * c (n - j) * r ^ (k + 1 - j) +
              2 * ∑ j ∈ Finset.Icc 0 k,
                ((k + 1 - j : ℕ) + 1 : R) * c (n - j) * r ^ (k + 1 - j)) +
            2 * c (n - (k + 1)) := by ring
    rw [h1, hcomb, pow_succ' r (k + 1)]
    push_cast
    ring

private lemma simHornerFinalF_eq_simHornerF {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerFinalF n c r = simHornerF n c r (n - 1) := by
  have hk : n - 1 = (n - 2) + 1 := by omega
  have ha : n - (n - 2) - 1 = 1 := by omega
  rw [simHornerFinalF_apply, hk, simHornerF_succ, ha]

/-- Exact sum expansion `simHornerVal n c r = ∑ k ∈ Finset.range (n + 2), c k * r ^ k` for
`2 ≤ n`. -/
theorem simHornerVal_eq_sum {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerVal n c r = ∑ k ∈ Finset.range (n + 2), c k * r ^ k := by
  rw [simHornerVal_apply, simHornerFinalF_eq_simHornerF hn, simHornerF_eq]
  have h1 : n - 1 + 1 = n := by omega
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by rw [Icc_zero_eq_range, h1]
  rw [h1, mul_add, hIcc]
  have hmul : r * ∑ j ∈ Finset.range n, c (n - j) * r ^ (n - 1 - j) =
      ∑ j ∈ Finset.range n, c (n - j) * r ^ (n - j) := by
    rw [mul_comm, sum_range_mul_pow_sub_mul]
  rw [hmul, sum_range_sub_eq_sum_range n n le_rfl (fun l ↦ c l * r ^ l)]
  have hlo : n + 1 - n = 1 := by omega
  rw [hlo, Finset.sum_range_succ]
  have h0n : ∑ k ∈ Finset.range (n + 1), c k * r ^ k =
      c 0 + ∑ k ∈ Finset.Icc 1 n, c k * r ^ k := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one]
  rw [h0n, ← mul_assoc, mul_comm r (c (n + 1)), mul_assoc, ← pow_succ']
  ring

/-- Exact sum expansion of `simHornerDeriv1 n c r` for `2 ≤ n`. -/
theorem simHornerDeriv1_eq_sum {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerDeriv1 n c r =
      ((n : R) + 1) * c (n + 1) * r ^ n +
        ∑ l ∈ Finset.Icc 1 n, (l : R) * c l * r ^ (l - 1) := by
  have hk : n - 1 = (n - 2) + 1 := by omega
  rw [simHornerDeriv1_apply, simHornerFinalF_eq_simHornerF hn, hk, ← simHornerDF_succ,
    ← hk, simHornerDF_eq]
  have hlead : ((n - 1 : ℕ) : R) + 2 = (n : R) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hpow : n - 1 + 1 = n := by omega
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by rw [Icc_zero_eq_range, hpow]
  rw [hlead, hpow, hIcc]
  have hsum : ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) + 1 : R) * c (n - j) * r ^ (n - 1 - j) =
      ∑ j ∈ Finset.range n, ((n - j : ℕ) : R) * c (n - j) * r ^ (n - j - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show n - j = (n - 1 - j) + 1 by omega, show n - 1 - j = n - j - 1 by omega]
    push_cast
    ring
  rw [hsum, sum_range_sub_eq_sum_range n n le_rfl (fun l ↦ (l : R) * c l * r ^ (l - 1))]
  simp

/-- Exact sum expansion of `simHornerDeriv2 n c r` for `2 ≤ n`. -/
theorem simHornerDeriv2_eq_sum {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerDeriv2 n c r =
      (n : R) * ((n : R) + 1) * c (n + 1) * r ^ (n - 1) +
        ∑ l ∈ Finset.Icc 2 n, (l : R) * ((l : R) - 1) * c l * r ^ (l - 2) := by
  rw [simHornerDeriv2_apply, two_mul_simHornerDDF_eq]
  have hcast : ((n - 2 : ℕ) : R) + 2 = (n : R) ∧ ((n - 2 : ℕ) : R) + 3 = (n : R) + 1 := by
    rw [Nat.cast_sub hn, Nat.cast_two]
    constructor <;> ring
  have hpow : n - 2 + 1 = n - 1 := by omega
  have hIcc : Finset.Icc 0 (n - 2) = Finset.range (n - 1) := by rw [Icc_zero_eq_range, hpow]
  rw [hcast.1, hcast.2, hpow, hIcc]
  have hsum : ∑ j ∈ Finset.range (n - 1),
      ((n - 2 - j : ℕ) + 1 : R) * ((n - 2 - j : ℕ) + 2 : R) * c (n - j) * r ^ (n - 2 - j) =
      ∑ j ∈ Finset.range (n - 1),
        ((n - j : ℕ) : R) * (((n - j : ℕ) : R) - 1) * c (n - j) * r ^ (n - j - 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show n - j = (n - 2 - j) + 2 by omega, show n - 2 - j = n - j - 2 by omega]
    push_cast
    ring
  rw [hsum, sum_range_sub_eq_sum_range n (n - 1) (Nat.sub_le n 1)
    (fun l ↦ (l : R) * ((l : R) - 1) * c l * r ^ (l - 2))]
  rw [show n + 1 - (n - 1) = 2 by omega]

/-- Exact equivalence between `simHornerVal n c r` and `Polynomial.eval` of
`∑ k ∈ range (n + 2), C (c k) * X ^ k` for `2 ≤ n`. -/
theorem simHornerVal_eq_eval {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerVal n c r =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k).eval r := by
  rw [simHornerVal_eq_sum hn, ← coeffPoly, coeffPoly_eval]

/-- Exact equivalence between `simHornerDeriv1 n c r` and `Polynomial.eval` of the first
derivative of `∑ k ∈ range (n + 2), C (c k) * X ^ k` for `2 ≤ n`. -/
theorem simHornerDeriv1_eq_eval_derivative {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerDeriv1 n c r =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k).derivative.eval r := by
  rw [simHornerDeriv1_eq_sum hn]
  exact (coeffPoly_eval_derivative n c r).symm

/-- Exact equivalence between `simHornerDeriv2 n c r` and `Polynomial.eval` of the second
derivative of `∑ k ∈ range (n + 2), C (c k) * X ^ k` for `2 ≤ n`. -/
theorem simHornerDeriv2_eq_eval_derivative2 {n : ℕ} (hn : 2 ≤ n) (c : ℕ → R) (r : R) :
    simHornerDeriv2 n c r =
      (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (c k) * Polynomial.X ^ k).derivative.derivative.eval r := by
  rw [simHornerDeriv2_eq_sum hn]
  exact (coeffPoly_eval_derivative2 n c r).symm

end SimHornerCommRing

section SimHornerField

/-- For `2 ≤ n` over any field `𝕜`, the Halley step using simultaneous Horner evaluation coincides
with `halleyPolyStep`. -/
theorem halleyPolyStep_eq_simHorner {𝕜 : Type*} [Field 𝕜] {n : ℕ} (hn : 2 ≤ n) (c : ℕ → 𝕜)
    (r : 𝕜) :
    halleyPolyStep (∑ k ∈ Finset.range (n + 2), Polynomial.C (c k) * Polynomial.X ^ k) r =
      halleyEvalStep (simHornerVal n c r) (simHornerDeriv1 n c r) (simHornerDeriv2 n c r) r := by
  rw [halleyPolyStep_apply, halleyEvalStep_apply, simHornerVal_eq_eval hn,
    simHornerDeriv1_eq_eval_derivative hn, simHornerDeriv2_eq_eval_derivative2 hn]

end SimHornerField

end SimHorner

end NumericalAnalysis

end
