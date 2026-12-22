module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreTransform.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Laguerre Moments and Parameter-Shift Summation Identities

Develops iterated parameter-shift summation formulas and exact `Ioi 0` weighted moments for
generalized Laguerre polynomials `Polynomial.genLaguerre` and normalized Laguerre functions
`Real.laguerreFun`:

* Algebraic identities over any `[Field K] [CharZero K]`: re-exports
  `Polynomial.genLaguerre_eq_sum_sub_one` (from `LaguerreTransform.Basic`) and proves the
  iterated shifts `Polynomial.genLaguerre_eq_sum_sub_two` and
  `Polynomial.genLaguerre_eq_sum_sub_three`, together with the cleared-denominator
  `X`-multiplication identity `Polynomial.X_mul_genLaguerre_eq_of_one_le`.
* Real integrability and polynomial moments on `(0, ∞)`:
  `Polynomial.integrableOn_genLaguerre_sq_mul_rpow_exp_neg` (`-1 < β`),
  `Polynomial.integral_genLaguerre_sq_mul_rpow_add_one` (`-1 < α`),
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_one` (`0 < α`),
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_two` (`1 < α`), and
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_three` (`2 < α`).
* Normalized Laguerre function integrability and moment corollaries:
  `Real.integrableOn_laguerreFun_sq_mul_rpow`, `Real.integral_laguerreFun_sq`,
  `Real.integral_laguerreFun_sq_mul_id`, `Real.integral_laguerreFun_sq_mul_inv`,
  `Real.integral_laguerreFun_sq_mul_inv_sq`,
  and `Real.integral_laguerreFun_sq_mul_inv_cube`.

All results are proved under standard Lean axioms.

## Main declarations

* `Polynomial.genLaguerre_eq_sum_sub_two`, `Polynomial.genLaguerre_eq_sum_sub_three`,
  `Polynomial.X_mul_genLaguerre_eq_of_one_le`.
* `Polynomial.integrableOn_genLaguerre_sq_mul_rpow_exp_neg`,
  `Polynomial.integral_genLaguerre_sq_mul_rpow_add_one`,
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_one`,
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_two`,
  `Polynomial.integral_genLaguerre_sq_mul_rpow_sub_three`.
* `Real.integrableOn_laguerreFun_sq_mul_rpow`, `Real.integral_laguerreFun_sq`,
  `Real.integral_laguerreFun_sq_mul_id`, `Real.integral_laguerreFun_sq_mul_inv`,
  `Real.integral_laguerreFun_sq_mul_inv_sq`,
  and `Real.integral_laguerreFun_sq_mul_inv_cube`.

## References

* Amin Rezaei Akbarieh, Hossein Motavalli, *The Klein-Gordon Equation for the Coulomb Potential
  in Non-commutative Space*, arXiv:0911.4929 (2009) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

/-! ### 1. Parameter-Shift Summation and `X`-Multiplication Identities -/

section AlgebraicIdentities

private lemma nat_tri_add_succ (m : ℕ) :
    m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by positivity)]

/-- Second iterated Pascal parameter-shift summation identity:
`L_k^{(α)} = ∑ i ∈ range (k + 1), (k - i + 1) * L_i^{(α - 2)}`. -/
theorem genLaguerre_eq_sum_sub_two (K : Type*) [Field K] [CharZero K] (α : K) (k : ℕ) :
    genLaguerre K α k =
      ∑ i ∈ Finset.range (k + 1), C (((k - i + 1 : ℕ) : K)) * genLaguerre K (α - 2) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpas := genLaguerre_succ_eq_sub K (α - 1) k
    rw [sub_add_cancel] at hpas
    have hstep : genLaguerre K α (k + 1) =
        genLaguerre K α k + genLaguerre K (α - 1) (k + 1) := by
      linear_combination -hpas
    rw [hstep, ih, genLaguerre_eq_sum_sub_one K (α - 1) (k + 1),
      show (α - 1) - 1 = α - 2 by ring]
    nth_rw 2 [sum_range_succ]
    rw [sum_range_succ (n := k + 1), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hcast : ((k + 1 - i + 1 : ℕ) : K) = ((k - i + 1 : ℕ) : K) + 1 := by
        exact_mod_cast (by omega : k + 1 - i + 1 = (k - i + 1) + 1)
      rw [hcast, map_add, map_one, add_mul, one_mul]
    · simp

/-- Third iterated Pascal parameter-shift summation identity:
`L_k^{(α)} = ∑ r ∈ range (k + 1), ((k - r + 1) * (k - r + 2) / 2) * L_r^{(α - 3)}`. -/
theorem genLaguerre_eq_sum_sub_three (K : Type*) [Field K] [CharZero K] (α : K) (k : ℕ) :
    genLaguerre K α k =
      ∑ r ∈ Finset.range (k + 1),
        C ((((k - r + 1) * (k - r + 2) / 2 : ℕ) : K)) * genLaguerre K (α - 3) r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpas := genLaguerre_succ_eq_sub K (α - 1) k
    rw [sub_add_cancel] at hpas
    have hstep : genLaguerre K α (k + 1) =
        genLaguerre K α k + genLaguerre K (α - 1) (k + 1) := by
      linear_combination -hpas
    rw [hstep, ih, genLaguerre_eq_sum_sub_two K (α - 1) (k + 1),
      show (α - 1) - 2 = α - 3 by ring]
    nth_rw 2 [sum_range_succ]
    rw [sum_range_succ (n := k + 1), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hnat :
          (k - r + 1) * (k - r + 2) / 2 + (k + 1 - r + 1) =
            (k + 1 - r + 1) * (k + 1 - r + 2) / 2 := by
        rw [show k + 1 - r + 1 = (k - r + 1) + 1 by omega,
          show k + 1 - r + 2 = (k - r + 1) + 2 by omega]
        exact nat_tri_add_succ (k - r + 1)
      have hcast :
          ((((k + 1 - r + 1) * (k + 1 - r + 2) / 2 : ℕ) : K)) =
            ((((k - r + 1) * (k - r + 2) / 2 : ℕ) : K)) + ((k + 1 - r + 1 : ℕ) : K) := by
        exact_mod_cast hnat.symm
      rw [hcast, map_add]
      exact (add_mul _ _ _).symm
    · simp

/-- Three-term `X`-multiplication identity for `1 ≤ k`:
`X * L_k^{(α)} = -(k + 1) L_{k+1}^{(α)} + (2k + α + 1) L_k^{(α)} - (k + α) L_{k-1}^{(α)}`. -/
theorem X_mul_genLaguerre_eq_of_one_le (K : Type*) [Field K] [CharZero K] (α : K)
    {k : ℕ} (hk : 1 ≤ k) :
    X * genLaguerre K α k =
      -(C ((k : K) + 1) * genLaguerre K α (k + 1)) +
        C (2 * (k : K) + α + 1) * genLaguerre K α k -
        C ((k : K) + α) * genLaguerre K α (k - 1) := by
  have h := genLaguerre_mul_succ_of_one_le K α hk
  rw [sub_mul] at h
  linear_combination h

end AlgebraicIdentities

/-! ### 2. Weighted Integrability and Polynomial Moments on `(0, ∞)` -/

section RealMoments

/-- For `-1 < β`, the squared generalized Laguerre polynomial `(genLaguerre ℝ α k).eval x ^ 2`
is integrable on `(0, ∞)` against `x ^ β * Real.exp (-x)`. -/
theorem integrableOn_genLaguerre_sq_mul_rpow_exp_neg {α β : ℝ} (hβ : -1 < β) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (genLaguerre ℝ α k).eval x ^ 2 * (x ^ β * Real.exp (-x)))
      (Set.Ioi 0) := by
  refine (integrableOn_poly_mul_laguerreWeight hβ
    (genLaguerre ℝ α k * genLaguerre ℝ α k)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [eval_mul, sq]

private lemma integral_sum_C_mul_genLaguerre_sq {β : ℝ} (hβ : -1 < β) (k : ℕ) (c : ℕ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (∑ i ∈ Finset.range (k + 1), C (c i) * genLaguerre ℝ β i).eval x ^ 2 *
          (x ^ β * Real.exp (-x)) =
      ∑ i ∈ Finset.range (k + 1), c i ^ 2 * (Real.Gamma (β + i + 1) / (i ! : ℝ)) := by
  have hterm_int : ∀ i j : ℕ, IntegrableOn (fun x : ℝ ↦
      (c i * c j) *
        ((genLaguerre ℝ β i).eval x * (genLaguerre ℝ β j).eval x *
          (x ^ β * Real.exp (-x)))) (Set.Ioi 0) := fun i j ↦
    ((integrableOn_poly_mul_laguerreWeight hβ (genLaguerre ℝ β i * genLaguerre ℝ β j)).congr_fun
      (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul (c i * c j)
  have hrow_int : ∀ i ∈ Finset.range (k + 1), IntegrableOn (fun x : ℝ ↦
      ∑ j ∈ Finset.range (k + 1), (c i * c j) *
        ((genLaguerre ℝ β i).eval x * (genLaguerre ℝ β j).eval x *
          (x ^ β * Real.exp (-x)))) (Set.Ioi 0) := fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hterm_int i j
  calc ∫ x in Set.Ioi (0 : ℝ),
        (∑ i ∈ Finset.range (k + 1), C (c i) * genLaguerre ℝ β i).eval x ^ 2 *
          (x ^ β * Real.exp (-x))
      = ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (c i * c j) *
            ((genLaguerre ℝ β i).eval x * (genLaguerre ℝ β j).eval x *
              (x ^ β * Real.exp (-x))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [eval_finsetSum, sq, sum_mul, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, sum_mul, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [eval_mul, eval_C]
        ring
    _ = ∑ i ∈ Finset.range (k + 1), ∫ x in Set.Ioi (0 : ℝ),
          ∑ j ∈ Finset.range (k + 1), (c i * c j) *
            ((genLaguerre ℝ β i).eval x * (genLaguerre ℝ β j).eval x *
              (x ^ β * Real.exp (-x))) := integral_finsetSum _ hrow_int
    _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          ∫ x in Set.Ioi (0 : ℝ), (c i * c j) *
            ((genLaguerre ℝ β i).eval x * (genLaguerre ℝ β j).eval x *
              (x ^ β * Real.exp (-x))) :=
        sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int i j
    _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (c i * c j) * if i = j then Real.Gamma (β + j + 1) / (j ! : ℝ) else 0 := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_genLaguerre_mul hβ i j]
    _ = ∑ i ∈ Finset.range (k + 1), c i ^ 2 * (Real.Gamma (β + i + 1) / (i ! : ℝ)) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [sum_eq_single i]
        · simp [sq]
        · intro j _ hji
          simp [hji.symm]
        · intro hni
          exact absurd hi hni

/-- First shifted power moment of squared generalized Laguerre polynomials: for `-1 < α`,
`∫ x in Ioi 0, L_k^{(α)}(x) ^ 2 * x ^ (α + 1) * exp (-x) = (2k + α + 1) * Γ(α + k + 1) / k!`. -/
theorem integral_genLaguerre_sq_mul_rpow_add_one {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + 1) * Real.exp (-x)) =
      (2 * (k : ℝ) + α + 1) * Real.Gamma (α + k + 1) / (k ! : ℝ) := by
  cases k with
  | zero =>
    have h0 := integral_genLaguerre_mul (by linarith : -1 < α + 1) 0 0
    simp only [genLaguerre_zero, eval_one, one_mul, ↓reduceIte, Nat.cast_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, add_zero, mul_zero, zero_add] at h0 ⊢
    have heq : (fun x : ℝ ↦ (1 : ℝ) ^ 2 * (x ^ (α + 1) * Real.exp (-x))) =
        fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-x) := by ext x; ring
    rw [heq, h0, Real.Gamma_add_one (by linarith : α + 1 ≠ 0)]
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ m.zero_le
    let k := m + 1
    have hX := X_mul_genLaguerre_eq_of_one_le ℝ α hk
    have h1 : IntegrableOn (fun x : ℝ ↦
        -((k : ℝ) + 1) * ((genLaguerre ℝ α (k + 1)).eval x *
          (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_laguerreWeight hα
        (genLaguerre ℝ α (k + 1) * genLaguerre ℝ α k)).congr_fun
        (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul _
    have h2 : IntegrableOn (fun x : ℝ ↦
        (2 * (k : ℝ) + α + 1) * ((genLaguerre ℝ α k).eval x *
          (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_laguerreWeight hα
        (genLaguerre ℝ α k * genLaguerre ℝ α k)).congr_fun
        (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul _
    have h3 : IntegrableOn (fun x : ℝ ↦
        ((k : ℝ) + α) * ((genLaguerre ℝ α (k - 1)).eval x *
          (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_laguerreWeight hα
        (genLaguerre ℝ α (k - 1) * genLaguerre ℝ α k)).congr_fun
        (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul _
    calc ∫ x in Set.Ioi (0 : ℝ),
          (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + 1) * Real.exp (-x))
        = ∫ x in Set.Ioi (0 : ℝ),
            (-((k : ℝ) + 1) * ((genLaguerre ℝ α (k + 1)).eval x *
                (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x))) +
              (2 * (k : ℝ) + α + 1) * ((genLaguerre ℝ α k).eval x *
                (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x))) -
              ((k : ℝ) + α) * ((genLaguerre ℝ α (k - 1)).eval x *
                (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
          have hpow : x ^ (α + 1) = x * x ^ α := by
            rw [Real.rpow_add hx, Real.rpow_one, mul_comm]
          have hev := congrArg (eval x) hX
          simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_X] at hev
          calc (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + 1) * Real.exp (-x))
              = (x * (genLaguerre ℝ α k).eval x) * (genLaguerre ℝ α k).eval x *
                  (x ^ α * Real.exp (-x)) := by rw [hpow]; ring
            _ = _ := by rw [hev]; ring
      _ = (∫ x in Set.Ioi (0 : ℝ),
            -((k : ℝ) + 1) * ((genLaguerre ℝ α (k + 1)).eval x *
              (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x))) +
            (2 * (k : ℝ) + α + 1) * ((genLaguerre ℝ α k).eval x *
              (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) -
          ∫ x in Set.Ioi (0 : ℝ),
            ((k : ℝ) + α) * ((genLaguerre ℝ α (k - 1)).eval x *
              (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x))) :=
          integral_sub (h1.add h2) h3
      _ = ((∫ x in Set.Ioi (0 : ℝ),
              -((k : ℝ) + 1) * ((genLaguerre ℝ α (k + 1)).eval x *
                (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) +
            ∫ x in Set.Ioi (0 : ℝ),
              (2 * (k : ℝ) + α + 1) * ((genLaguerre ℝ α k).eval x *
                (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x)))) -
          ∫ x in Set.Ioi (0 : ℝ),
            ((k : ℝ) + α) * ((genLaguerre ℝ α (k - 1)).eval x *
              (genLaguerre ℝ α k).eval x * (x ^ α * Real.exp (-x))) := by
          rw [integral_add h1 h2]
      _ = (-(k : ℝ) - 1) * 0 +
            (2 * (k : ℝ) + α + 1) * (Real.Gamma (α + k + 1) / (k ! : ℝ)) -
            ((k : ℝ) + α) * 0 := by
          simp only [integral_const_mul, integral_genLaguerre_mul hα]
          have hne2 : k - 1 ≠ k := by omega
          simp [hne2]
      _ = (2 * (k : ℝ) + α + 1) * Real.Gamma (α + k + 1) / (k ! : ℝ) := by ring

private def laguerreGammaTerm (γ : ℝ) (i : ℕ) : ℝ :=
  Real.Gamma (γ + i) / (i ! : ℝ)

private def laguerreShiftSum0 (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), laguerreGammaTerm γ i

private def laguerreShiftSum1 (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ) * laguerreGammaTerm γ i

private def laguerreShiftSum2 (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ) ^ 2 * laguerreGammaTerm γ i

private def laguerreShiftSum3 (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ) ^ 3 * laguerreGammaTerm γ i

private def laguerreShiftSum4 (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    (((k - i + 1) * (k - i + 2) / 2 : ℕ) : ℝ) ^ 2 * laguerreGammaTerm γ i

private lemma gamma_add_nat_succ (γ : ℝ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ)) = Real.Gamma (γ + k + 1) := by
  congr 1; push_cast; ring

private lemma gamma_add_nat_succ_add_one (γ : ℝ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ) + 1) = Real.Gamma (γ + k + 2) := by
  congr 1; push_cast; ring

private lemma gamma_add_nat_succ_add_two (γ : ℝ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ) + 2) = Real.Gamma (γ + k + 3) := by
  congr 1; push_cast; ring

private lemma gamma_add_nat_succ_add_one_mul {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ) + 1) =
      (γ + k + 1) * Real.Gamma (γ + k + 1) := by
  rw [show γ + ((k + 1 : ℕ) : ℝ) + 1 = (γ + k + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]

private lemma gamma_add_nat_succ_add_two_mul {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ) + 2) =
      (γ + k + 2) * Real.Gamma (γ + k + 2) := by
  rw [show γ + ((k + 1 : ℕ) : ℝ) + 2 = (γ + k + 2) + 1 by push_cast; ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]

private lemma gamma_add_nat_succ_add_three_mul {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Real.Gamma (γ + ((k + 1 : ℕ) : ℝ) + 3) =
      (γ + k + 3) * Real.Gamma (γ + k + 3) := by
  rw [show γ + ((k + 1 : ℕ) : ℝ) + 3 = (γ + k + 3) + 1 by push_cast; ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]

private lemma nat_factorial_succ_cast (k : ℕ) :
    ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private lemma laguerreShiftSum0_eq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    laguerreShiftSum0 γ k = Real.Gamma (γ + k + 1) / (γ * (k ! : ℝ)) := by
  induction k with
  | zero =>
    simp only [laguerreShiftSum0, laguerreGammaTerm, range_one, sum_singleton, Nat.cast_zero,
      add_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, zero_add]
    rw [Real.Gamma_add_one hγ.ne', mul_div_cancel_left₀ _ hγ.ne']
  | succ k ih =>
    rw [laguerreShiftSum0, sum_range_succ, ← laguerreShiftSum0, ih]
    dsimp only [laguerreGammaTerm]
    rw [gamma_add_nat_succ γ k, gamma_add_nat_succ_add_one_mul hγ k, nat_factorial_succ_cast k]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hγ.ne', hk_ne, (by positivity : (k : ℝ) + 1 ≠ 0)]
    ring

private lemma laguerreShiftSum1_succ (γ : ℝ) (k : ℕ) :
    laguerreShiftSum1 γ (k + 1) = laguerreShiftSum1 γ k + laguerreShiftSum0 γ (k + 1) := by
  simp only [laguerreShiftSum1, laguerreShiftSum0, sum_range_succ (n := k + 1)]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((k + 1 - i + 1 : ℕ) : ℝ) = ((k - i + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 - i + 1 = (k - i + 1) + 1)
    rw [hcast, add_mul, one_mul]
  · simp

private lemma laguerreShiftSum1_eq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    laguerreShiftSum1 γ k = Real.Gamma (γ + k + 2) / (γ * (γ + 1) * (k ! : ℝ)) := by
  induction k with
  | zero =>
    simp only [laguerreShiftSum1, laguerreGammaTerm, range_one, sum_singleton, Nat.sub_zero,
      zero_add, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero, div_one,
      mul_one]
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hγ.ne']
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0)]
  | succ k ih =>
    rw [laguerreShiftSum1_succ, ih, laguerreShiftSum0_eq hγ (k + 1),
      gamma_add_nat_succ_add_one γ k, gamma_add_nat_succ_add_two_mul hγ k,
      nat_factorial_succ_cast k]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), hk_ne, (by positivity : (k : ℝ) + 1 ≠ 0)]
    ring

private lemma laguerreShiftSum2_succ (γ : ℝ) (k : ℕ) :
    laguerreShiftSum2 γ (k + 1) =
      laguerreShiftSum2 γ k + 2 * laguerreShiftSum1 γ (k + 1) - laguerreShiftSum0 γ (k + 1) := by
  dsimp only [laguerreShiftSum2, laguerreShiftSum1, laguerreShiftSum0]
  rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)]
  simp only [Nat.sub_self, zero_add, Nat.cast_one, one_pow, one_mul]
  rw [mul_add, mul_sum]
  have hL :
      (∑ i ∈ Finset.range (k + 1), ((k + 1 - i + 1 : ℕ) : ℝ) ^ 2 * laguerreGammaTerm γ i) =
        (∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ) ^ 2 * laguerreGammaTerm γ i) +
        (∑ i ∈ Finset.range (k + 1), 2 * (((k + 1 - i + 1 : ℕ) : ℝ) * laguerreGammaTerm γ i)) -
        (∑ i ∈ Finset.range (k + 1), laguerreGammaTerm γ i) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((k + 1 - i + 1 : ℕ) : ℝ) = ((k - i + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 - i + 1 = (k - i + 1) + 1)
    rw [hcast]
    ring
  rw [hL]
  ring

private lemma laguerreShiftSum2_eq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    laguerreShiftSum2 γ k =
      Real.Gamma (γ + k + 2) / (k ! : ℝ) *
        ((2 * (k : ℝ) + γ + 2) / (γ * (γ + 1) * (γ + 2))) := by
  induction k with
  | zero =>
    simp only [laguerreShiftSum2, laguerreGammaTerm, range_one, sum_singleton, Nat.sub_zero,
      zero_add, Nat.cast_one, one_pow, one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero,
      div_one, mul_zero]
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hγ.ne']
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0)]
  | succ k ih =>
    rw [laguerreShiftSum2_succ, ih, laguerreShiftSum1_eq hγ (k + 1),
      laguerreShiftSum0_eq hγ (k + 1), gamma_add_nat_succ_add_one γ k,
      gamma_add_nat_succ_add_two_mul hγ k, nat_factorial_succ_cast k]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0), hk_ne,
      (by positivity : (k : ℝ) + 1 ≠ 0)]
    push_cast
    ring

private lemma laguerreShiftSum3_succ (γ : ℝ) (k : ℕ) :
    laguerreShiftSum3 γ (k + 1) =
      laguerreShiftSum3 γ k + 3 * laguerreShiftSum2 γ (k + 1) -
        3 * laguerreShiftSum1 γ (k + 1) + laguerreShiftSum0 γ (k + 1) := by
  dsimp only [laguerreShiftSum3, laguerreShiftSum2, laguerreShiftSum1, laguerreShiftSum0]
  rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1), sum_range_succ (n := k + 1),
    sum_range_succ (n := k + 1)]
  simp only [Nat.sub_self, zero_add, Nat.cast_one, one_pow, one_mul]
  rw [mul_add, mul_add, mul_sum, mul_sum]
  have hL :
      (∑ i ∈ Finset.range (k + 1), ((k + 1 - i + 1 : ℕ) : ℝ) ^ 3 * laguerreGammaTerm γ i) =
        (∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ) ^ 3 * laguerreGammaTerm γ i) +
        (∑ i ∈ Finset.range (k + 1),
          3 * (((k + 1 - i + 1 : ℕ) : ℝ) ^ 2 * laguerreGammaTerm γ i)) -
        (∑ i ∈ Finset.range (k + 1),
          3 * (((k + 1 - i + 1 : ℕ) : ℝ) * laguerreGammaTerm γ i)) +
        (∑ i ∈ Finset.range (k + 1), laguerreGammaTerm γ i) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((k + 1 - i + 1 : ℕ) : ℝ) = ((k - i + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 - i + 1 = (k - i + 1) + 1)
    rw [hcast]
    ring
  rw [hL]
  ring

private lemma laguerreShiftSum3_eq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    laguerreShiftSum3 γ k =
      Real.Gamma (γ + k + 2) / (k ! : ℝ) *
        ((6 * (k : ℝ) ^ 2 + 6 * (γ + 2) * (k : ℝ) + (γ + 2) * (γ + 3)) /
          (γ * (γ + 1) * (γ + 2) * (γ + 3))) := by
  induction k with
  | zero =>
    simp only [laguerreShiftSum3, laguerreGammaTerm, range_one, sum_singleton, Nat.sub_zero,
      zero_add, Nat.cast_one, one_pow, one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero,
      div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hγ.ne']
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0),
      (by positivity : γ + 3 ≠ 0)]
  | succ k ih =>
    rw [laguerreShiftSum3_succ, ih, laguerreShiftSum2_eq hγ (k + 1),
      laguerreShiftSum1_eq hγ (k + 1), laguerreShiftSum0_eq hγ (k + 1),
      gamma_add_nat_succ_add_one γ k, gamma_add_nat_succ_add_two_mul hγ k,
      nat_factorial_succ_cast k]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0),
      (by positivity : γ + 3 ≠ 0), hk_ne, (by positivity : (k : ℝ) + 1 ≠ 0)]
    push_cast
    ring

private lemma nat_tri_cast (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  have hmul : (m * (m + 1) / 2) * 2 = m * (m + 1) := Nat.div_mul_cancel hdvd
  have hmulR : ((m * (m + 1) / 2 : ℕ) : ℝ) * 2 = (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hmul
  linarith

private lemma laguerreShiftSum4_succ (γ : ℝ) (k : ℕ) :
    laguerreShiftSum4 γ (k + 1) = laguerreShiftSum4 γ k + laguerreShiftSum3 γ (k + 1) := by
  simp only [laguerreShiftSum4, laguerreShiftSum3, sum_range_succ (n := k + 1), Nat.sub_self]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show k + 1 - i + 1 = (k - i + 1) + 1 by omega,
      show k + 1 - i + 2 = (k - i + 1) + 2 by omega,
      nat_tri_cast, nat_tri_cast]
    push_cast
    ring
  · norm_num

private lemma laguerreShiftSum4_eq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    laguerreShiftSum4 γ k =
      Real.Gamma (γ + k + 3) / (k ! : ℝ) *
        ((6 * (k : ℝ) ^ 2 + 6 * (γ + 3) * (k : ℝ) + (γ + 3) * (γ + 4)) /
          (γ * (γ + 1) * (γ + 2) * (γ + 3) * (γ + 4))) := by
  induction k with
  | zero =>
    dsimp only [laguerreShiftSum4, laguerreGammaTerm]
    rw [range_one, sum_singleton]
    norm_num
    rw [show γ + 3 = (γ + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
      show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hγ.ne']
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0),
      (by positivity : γ + 3 ≠ 0), (by positivity : γ + 4 ≠ 0)]
  | succ k ih =>
    rw [laguerreShiftSum4_succ, ih, laguerreShiftSum3_eq hγ (k + 1),
      gamma_add_nat_succ_add_two γ k, gamma_add_nat_succ_add_three_mul hγ k,
      nat_factorial_succ_cast k]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hγ.ne', (by positivity : γ + 1 ≠ 0), (by positivity : γ + 2 ≠ 0),
      (by positivity : γ + 3 ≠ 0), (by positivity : γ + 4 ≠ 0), hk_ne,
      (by positivity : (k : ℝ) + 1 ≠ 0)]
    push_cast
    ring

/-- First negative-shift moment of squared generalized Laguerre polynomials: for `0 < α`,
`∫ x in Ioi 0, L_k^{(α)}(x) ^ 2 * x ^ (α - 1) * exp (-x) = Γ(α + k + 1) / (α * k!)`. -/
theorem integral_genLaguerre_sq_mul_rpow_sub_one {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α - 1) * Real.exp (-x)) =
      Real.Gamma (α + k + 1) / (α * (k ! : ℝ)) := by
  have hpoly : genLaguerre ℝ α k =
      ∑ i ∈ Finset.range (k + 1), C (1 : ℝ) * genLaguerre ℝ (α - 1) i := by
    rw [genLaguerre_eq_sum_sub_one ℝ α k]
    simp only [map_one, one_mul]
  rw [hpoly, integral_sum_C_mul_genLaguerre_sq (by linarith : -1 < α - 1) k (fun _ ↦ 1)]
  have hsum : (∑ i ∈ Finset.range (k + 1), (1 : ℝ) ^ 2 * (Real.Gamma (α - 1 + i + 1) / (i ! : ℝ))) =
      laguerreShiftSum0 α k := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [one_pow, one_mul, laguerreGammaTerm]
    congr 2
    ring
  rw [hsum, laguerreShiftSum0_eq hα k]

/-- Second negative-shift moment of squared generalized Laguerre polynomials: for `1 < α`,
`∫ x in Ioi 0, L_k^{(α)}(x) ^ 2 * x ^ (α - 2) * exp (-x) =
  (Γ(α + k + 1) / k!) * ((2k + α + 1) / (α * (α - 1) * (α + 1)))`. -/
theorem integral_genLaguerre_sq_mul_rpow_sub_two {α : ℝ} (hα : 1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α - 2) * Real.exp (-x)) =
      Real.Gamma (α + k + 1) / (k ! : ℝ) *
        ((2 * (k : ℝ) + α + 1) / (α * (α - 1) * (α + 1))) := by
  rw [genLaguerre_eq_sum_sub_two ℝ α k,
    integral_sum_C_mul_genLaguerre_sq (by linarith : -1 < α - 2) k
      (fun i ↦ ((k - i + 1 : ℕ) : ℝ))]
  have hsum :
      (∑ i ∈ Finset.range (k + 1),
          ((k - i + 1 : ℕ) : ℝ) ^ 2 * (Real.Gamma (α - 2 + i + 1) / (i ! : ℝ))) =
        laguerreShiftSum2 (α - 1) k := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [laguerreGammaTerm]
    congr 3
    ring
  rw [hsum, laguerreShiftSum2_eq (by linarith : 0 < α - 1) k]
  congr 1
  · congr 1
    ring_nf
  · have harg1 : 2 * (k : ℝ) + (α - 1) + 2 = 2 * (k : ℝ) + α + 1 := by ring
    have harg2 : (α - 1) * (α - 1 + 1) * (α - 1 + 2) = α * (α - 1) * (α + 1) := by ring
    rw [harg1, harg2]

/-- Third negative-shift moment of squared generalized Laguerre polynomials: for `2 < α`,
`∫ x in Ioi 0, L_k^{(α)}(x) ^ 2 * x ^ (α - 3) * exp (-x) =
  (Γ(α + k + 1) / k!) *
    ((6k² + 6(α + 1)k + (α + 1)(α + 2)) / ((α - 2)(α - 1)α(α + 1)(α + 2)))`. -/
theorem integral_genLaguerre_sq_mul_rpow_sub_three {α : ℝ} (hα : 2 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α - 3) * Real.exp (-x)) =
      Real.Gamma (α + k + 1) / (k ! : ℝ) *
        ((6 * (k : ℝ) ^ 2 + 6 * (α + 1) * (k : ℝ) + (α + 1) * (α + 2)) /
          ((α - 2) * (α - 1) * α * (α + 1) * (α + 2))) := by
  rw [genLaguerre_eq_sum_sub_three ℝ α k,
    integral_sum_C_mul_genLaguerre_sq (by linarith : -1 < α - 3) k
      (fun r ↦ (((k - r + 1) * (k - r + 2) / 2 : ℕ) : ℝ))]
  have hsum :
      (∑ r ∈ Finset.range (k + 1),
          (((k - r + 1) * (k - r + 2) / 2 : ℕ) : ℝ) ^ 2 *
            (Real.Gamma (α - 3 + r + 1) / (r ! : ℝ))) =
        laguerreShiftSum4 (α - 2) k := by
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [laguerreGammaTerm]
    congr 3
    ring
  rw [hsum, laguerreShiftSum4_eq (by linarith : 0 < α - 2) k]
  congr 1
  · congr 1
    ring_nf
  · have harg1 :
        6 * (k : ℝ) ^ 2 + 6 * (α - 2 + 3) * (k : ℝ) + (α - 2 + 3) * (α - 2 + 4) =
          6 * (k : ℝ) ^ 2 + 6 * (α + 1) * (k : ℝ) + (α + 1) * (α + 2) := by ring
    have harg2 :
        (α - 2) * (α - 2 + 1) * (α - 2 + 2) * (α - 2 + 3) * (α - 2 + 4) =
          (α - 2) * (α - 1) * α * (α + 1) * (α + 2) := by ring
    rw [harg1, harg2]

end RealMoments

end Polynomial

namespace Real

/-! ### 3. Normalized Laguerre Function Moment Corollaries -/

section LaguerreFunMoments

open _root_.Polynomial

private lemma laguerreFun_sq_mul_rpow_ptwise (α : ℝ) (k : ℕ) (β : ℝ) {x : ℝ} (hx : 0 < x)
    (hΓ : 0 ≤ Real.Gamma (α + k + 1)) :
    Real.laguerreFun α k x ^ 2 * x ^ β =
      ((k ! : ℝ) / Real.Gamma (α + k + 1)) *
        ((genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + β) * Real.exp (-x))) := by
  have hsq : Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) ^ 2 =
      (k ! : ℝ) / Real.Gamma (α + k + 1) := by
    rw [Real.sq_sqrt (by rw [show (k : ℝ) + α + 1 = α + k + 1 by ring]; positivity),
      show (k : ℝ) + α + 1 = α + k + 1 by ring]
  have hrpow : (x ^ (α / 2)) ^ 2 * x ^ β = x ^ (α + β) := by
    rw [← Real.rpow_natCast (x ^ (α / 2)) 2, ← Real.rpow_mul hx.le,
      show α / 2 * (2 : ℕ) = α by norm_num, ← Real.rpow_add hx]
  have hexp : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [Real.laguerreFun_def, unitLaguerrePoly_def, eval_mul, eval_C]
  calc ((Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) *
          (genLaguerre ℝ α k).eval x) * x ^ (α / 2) * Real.exp (-x / 2)) ^ 2 * x ^ β
      = Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) ^ 2 *
          ((genLaguerre ℝ α k).eval x ^ 2 * ((x ^ (α / 2)) ^ 2 * x ^ β *
            Real.exp (-x / 2) ^ 2)) := by ring
    _ = ((k ! : ℝ) / Real.Gamma (α + k + 1)) *
          ((genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + β) * Real.exp (-x))) := by
        rw [hsq, hrpow, hexp]

/-- For `-1 < α + β`, the squared normalized Laguerre function `Real.laguerreFun α k x ^ 2`
multiplied by `x ^ β` is integrable on `(0, ∞)`. -/
theorem integrableOn_laguerreFun_sq_mul_rpow {α β : ℝ} (hαβ : -1 < α + β) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.laguerreFun α k x ^ 2 * x ^ β) (Set.Ioi 0) := by
  by_cases hΓ : 0 ≤ Real.Gamma (α + k + 1)
  · refine IntegrableOn.congr_fun
      ((integrableOn_genLaguerre_sq_mul_rpow_exp_neg (α := α) hαβ k).const_mul
        ((k ! : ℝ) / Real.Gamma (α + k + 1)))
      (fun x (hx : 0 < x) ↦ (laguerreFun_sq_mul_rpow_ptwise α k β hx hΓ).symm) measurableSet_Ioi
  · push Not at hΓ
    have hsq : Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) = 0 := by
      apply Real.sqrt_eq_zero_of_nonpos
      rw [show (k : ℝ) + α + 1 = α + k + 1 by ring]
      exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hΓ.le
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ))).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp [Real.laguerreFun_def, unitLaguerrePoly_def, hsq]

private lemma integral_laguerreFun_sq_mul_rpow_eq {α : ℝ} (hα : -1 < α) (k : ℕ) (β : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x ^ β =
      ((k ! : ℝ) / Real.Gamma (α + k + 1)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (genLaguerre ℝ α k).eval x ^ 2 * (x ^ (α + β) * Real.exp (-x)) := by
  have hΓ : 0 ≤ Real.Gamma (α + k + 1) :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
    laguerreFun_sq_mul_rpow_ptwise α k β hx hΓ

/-- Unit `L²(0, ∞)` normalization of `Real.laguerreFun α k` for `-1 < α`. -/
theorem integral_laguerreFun_sq {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 = 1 := by
  have h0 := integral_laguerreFun_sq_mul_rpow_eq hα k 0
  simp only [Real.rpow_zero, mul_one, add_zero] at h0
  rw [h0]
  have horth := integral_genLaguerre_mul hα k k
  simp only [↓reduceIte] at horth
  have heq : (fun x : ℝ ↦ (genLaguerre ℝ α k).eval x ^ 2 * (x ^ α * Real.exp (-x))) =
      fun x : ℝ ↦ (genLaguerre ℝ α k).eval x * (genLaguerre ℝ α k).eval x *
        (x ^ α * Real.exp (-x)) := by
    ext x; ring
  rw [heq, horth]
  have hΓ : Real.Gamma (α + k + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hΓ, hk]

/-- First moment of `Real.laguerreFun α k ^ 2` on `(0, ∞)` for `-1 < α`:
`∫ x in Ioi 0, laguerreFun α k x ^ 2 * x = 2 * k + α + 1`. -/
theorem integral_laguerreFun_sq_mul_id {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x = 2 * (k : ℝ) + α + 1 := by
  have h := integral_laguerreFun_sq_mul_rpow_eq hα k 1
  have hL : ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x =
      ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x ^ (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_one]
  rw [hL, h, integral_genLaguerre_sq_mul_rpow_add_one hα k]
  have hΓ : Real.Gamma (α + k + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hΓ, hk]

/-- First inverse moment of `Real.laguerreFun α k ^ 2` on `(0, ∞)` for `0 < α`:
`∫ x in Ioi 0, laguerreFun α k x ^ 2 * x⁻¹ = 1 / α`. -/
theorem integral_laguerreFun_sq_mul_inv {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x⁻¹ = 1 / α := by
  have h := integral_laguerreFun_sq_mul_rpow_eq (by linarith : -1 < α) k (-1)
  have hL : ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x⁻¹ =
      ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x ^ (-1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Real.rpow_neg_one]
  rw [hL, h, show α + (-1 : ℝ) = α - 1 by ring, integral_genLaguerre_sq_mul_rpow_sub_one hα k]
  have hΓ : Real.Gamma (α + k + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hα.ne', hΓ, hk]

/-- Second inverse moment of `Real.laguerreFun α k ^ 2` on `(0, ∞)` for `1 < α`:
`∫ x in Ioi 0, laguerreFun α k x ^ 2 * (x ^ 2)⁻¹ = (2 * k + α + 1) / (α * (α - 1) * (α + 1))`. -/
theorem integral_laguerreFun_sq_mul_inv_sq {α : ℝ} (hα : 1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * (x ^ 2)⁻¹ =
      (2 * (k : ℝ) + α + 1) / (α * (α - 1) * (α + 1)) := by
  have h := integral_laguerreFun_sq_mul_rpow_eq (by linarith : -1 < α) k (-2)
  have hL : ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * (x ^ 2)⁻¹ =
      ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL, h, show α + (-2 : ℝ) = α - 2 by ring, integral_genLaguerre_sq_mul_rpow_sub_two hα k]
  have hΓ : Real.Gamma (α + k + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hΓ, hk, (by linarith : α ≠ 0), (by linarith : α - 1 ≠ 0),
    (by linarith : α + 1 ≠ 0)]

/-- Third inverse moment of `Real.laguerreFun α k ^ 2` on `(0, ∞)` for `2 < α`:
`∫ x in Ioi 0, laguerreFun α k x ^ 2 * (x ^ 3)⁻¹ =
  (6k² + 6(α + 1)k + (α + 1)(α + 2)) / ((α - 2)(α - 1)α(α + 1)(α + 2))`. -/
theorem integral_laguerreFun_sq_mul_inv_cube {α : ℝ} (hα : 2 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * (x ^ 3)⁻¹ =
      (6 * (k : ℝ) ^ 2 + 6 * (α + 1) * (k : ℝ) + (α + 1) * (α + 2)) /
        ((α - 2) * (α - 1) * α * (α + 1) * (α + 2)) := by
  have h := integral_laguerreFun_sq_mul_rpow_eq (by linarith : -1 < α) k (-3)
  have hL : ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * (x ^ 3)⁻¹ =
      ∫ x in Set.Ioi (0 : ℝ), Real.laguerreFun α k x ^ 2 * x ^ (-3 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Real.rpow_neg hx.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL, h, show α + (-3 : ℝ) = α - 3 by ring, integral_genLaguerre_sq_mul_rpow_sub_three hα k]
  have hΓ : Real.Gamma (α + k + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hΓ, hk, (by linarith : α - 2 ≠ 0), (by linarith : α - 1 ≠ 0),
    (by linarith : α ≠ 0), (by linarith : α + 1 ≠ 0), (by linarith : α + 2 ≠ 0)]

end LaguerreFunMoments

end Real
