/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Exponential Bounds and Singular Values of Inverse Hilbert Matrices

This module develops the Euclidean operator theory of the `n × n` real Hilbert matrix
`hilbertMatrix ℝ n` with `(i, j)`-entry `((i : ℝ) + (j : ℝ) + 1)⁻¹` acting on
`EuclideanSpace ℝ (Fin n)`.

1. **Euclidean Hilbert operator and polynomial `L²([0, 1])` quadratic form**:
   `Matrix.hilbertMatrixEuclidean n` is the bounded linear operator induced by
   `Matrix.toEuclideanLin (hilbertMatrix ℝ n)` on `EuclideanSpace ℝ (Fin n)`. It is self-adjoint
   (`Matrix.isSelfAdjoint_hilbertMatrixEuclidean`), invertible
   (`Matrix.isUnit_hilbertMatrixEuclidean`), and satisfies the exact integral representation
   `⟪w, hilbertMatrixEuclidean n w⟫_ℝ = ∫ t in (0 : ℝ)..1, (∑ j : Fin n, w j * t ^ (j : ℕ)) ^ 2`
   (`Matrix.inner_hilbertMatrixEuclidean_eq_integral`).
2. **Explicit exponential coercivity and inverse operator-norm upper bound**:
   expanding `p(X) = ∑ j : Fin n, C (w j) * X ^ (j : ℕ)` in the `L²([0, 1])`-orthonormal shifted
   Legendre basis `Polynomial.shiftedLegendreOrthonormal` and bounding binomial coefficients of
   `Polynomial.shiftedLegendre` yields the unconditional quadratic-form lower bound
   `‖w‖ ^ 2 ≤ Real.exp (4 * (n : ℝ)) * ⟪w, hilbertMatrixEuclidean n w⟫_ℝ`
   (`Matrix.norm_sq_le_exp_four_mul_inner_hilbertMatrixEuclidean`), the coercivity estimate
   `‖w‖ ≤ Real.exp (4 * (n : ℝ)) * ‖hilbertMatrixEuclidean n w‖`
   (`Matrix.norm_inv_hilbertMatrixEuclidean_mul_le`), and the inverse operator-norm bound
   `‖Ring.inverse (hilbertMatrixEuclidean n)‖ ≤ Real.exp (4 * (n : ℝ))`
   (`Matrix.norm_inv_hilbertMatrixEuclidean_le`).
3. **Lower bounds and smallest singular value**:
   `1 ≤ ‖Ring.inverse (hilbertMatrixEuclidean n)‖` for `1 ≤ n`
   (`Matrix.one_le_norm_inv_hilbertMatrixEuclidean`), strict growth
   `1 < ‖Ring.inverse (hilbertMatrixEuclidean n)‖` for `2 ≤ n` via the difference test vector
   `e₀ - e₁` and a telescoping reciprocal bound (`Matrix.one_lt_norm_inv_hilbertMatrixEuclidean`),
   and the Eckart–Young reciprocal formula
   `((hilbertMatrixEuclidean n).singularValue (n - 1) : ℝ) =`
   `‖Ring.inverse (hilbertMatrixEuclidean n)‖⁻¹`
   for `1 ≤ n` (`Matrix.singularValue_hilbertMatrixEuclidean_last`).

## Main declarations

* `Matrix.hilbertMatrixEuclidean`, `Matrix.hilbertMatrixEuclidean_def`,
  `Matrix.hilbertMatrixEuclidean_apply`, `Matrix.isSelfAdjoint_hilbertMatrixEuclidean`,
  `Matrix.inner_hilbertMatrixEuclidean_eq_integral`, `Matrix.isUnit_hilbertMatrixEuclidean`
* `Matrix.norm_sq_le_exp_four_mul_inner_hilbertMatrixEuclidean`,
  `Matrix.norm_inv_hilbertMatrixEuclidean_mul_le`,
  `Matrix.norm_inv_hilbertMatrixEuclidean_le`
* `Matrix.one_le_norm_inv_hilbertMatrixEuclidean`,
  `Matrix.one_lt_norm_inv_hilbertMatrixEuclidean`,
  `Matrix.singularValue_hilbertMatrixEuclidean_last`
* `Matrix.hilbertMatrixEuclidean_two_inv_norm_gt_one`,
  `Matrix.hilbertMatrixEuclidean_three_isUnit_and_bound`

## References

* Bernd Hofmann, Peter Mathé, *The degree of ill-posedness of composite linear ill-posed
  problems with focus on the impact of the non-compact Hausdorff moment operator*,
  arXiv:2111.01036 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped InnerProductSpace Real NNReal

namespace Matrix

/-! ### 1. Euclidean Hilbert operator, integral quadratic form, and invertibility -/

/-- The `n × n` real Hilbert matrix acting as a continuous linear operator on
`EuclideanSpace ℝ (Fin n)`. -/
def hilbertMatrixEuclidean (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (hilbertMatrix ℝ n)).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.hilbertMatrixEuclidean`. -/
theorem hilbertMatrixEuclidean_def (n : ℕ) :
    hilbertMatrixEuclidean n =
      (Matrix.toEuclideanLin (hilbertMatrix ℝ n)).toContinuousLinearMap := rfl

@[simp, grind =]
theorem hilbertMatrixEuclidean_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hilbertMatrixEuclidean n w i =
      ∑ j : Fin n, (((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) + 1)⁻¹ * w j := by
  simp [hilbertMatrixEuclidean_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma hilbertMatrixEuclidean_eq_toEuclideanCLM (n : ℕ) :
    hilbertMatrixEuclidean n = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hilbertMatrix ℝ n) := by
  ext w i
  simp [hilbertMatrixEuclidean_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The Euclidean Hilbert operator `hilbertMatrixEuclidean n` is self-adjoint. -/
theorem isSelfAdjoint_hilbertMatrixEuclidean (n : ℕ) :
    IsSelfAdjoint (hilbertMatrixEuclidean n) := by
  rw [hilbertMatrixEuclidean_eq_toEuclideanCLM, IsSelfAdjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hilbertMatrix_transpose]

/-- Integral representation of the Euclidean Hilbert quadratic form on `[0, 1]`:
`⟪w, hilbertMatrixEuclidean n w⟫_ℝ = ∫ t in 0..1, (∑ j : Fin n, w j * t ^ (j : ℕ)) ^ 2`. -/
theorem inner_hilbertMatrixEuclidean_eq_integral (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, hilbertMatrixEuclidean n w⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (∑ j : Fin n, w j * t ^ (j : ℕ)) ^ 2 := by
  have hsq : (fun t : ℝ ↦ (∑ j : Fin n, w j * t ^ (j : ℕ)) ^ 2) =
      fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, (w i * w j) * t ^ ((i : ℕ) + (j : ℕ)) := by
    ext t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [hsq, intervalIntegral.integral_finsetSum fun i _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
  simp only [RCLike.inner_apply, conj_trivial, hilbertMatrixEuclidean_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  ring

/-- The Euclidean Hilbert operator `hilbertMatrixEuclidean n` is invertible (`IsUnit`) for every
`n : ℕ`. -/
theorem isUnit_hilbertMatrixEuclidean (n : ℕ) : IsUnit (hilbertMatrixEuclidean n) := by
  rw [hilbertMatrixEuclidean_eq_toEuclideanCLM]
  exact (isUnit_hilbertMatrix (K := ℝ) n).map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

/-! ### 2. Shifted Legendre expansion and exponential upper bound on `‖H_n⁻¹‖` -/

private lemma legendre_comp_two_mul_X_sub_one (m : ℕ) :
    (Polynomial.legendre m).comp (C (2 : ℝ) * X - 1) =
      C ((-1 : ℝ) ^ m) * (Polynomial.shiftedLegendre m).map (algebraMap ℤ ℝ) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show (2 * x - 1 + 1) / 2 = x by ring, eval_mul, eval_C, aeval_def, eval₂_eq_eval_map]

private lemma abs_coeff_legendre_comp_two_mul_X_sub_one (m j : ℕ) :
    |((Polynomial.legendre m).comp (C (2 : ℝ) * X - 1)).coeff j| =
      (m.choose j : ℝ) * ((m + j).choose m : ℝ) := by
  rw [legendre_comp_two_mul_X_sub_one, coeff_C_mul, coeff_map, Polynomial.coeff_shiftedLegendre]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]

private lemma sum_choose_mul_choose_le_six_pow (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((m + j).choose m : ℝ) ≤ (6 : ℝ) ^ m := by
  have h1 : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ((m + j).choose m : ℝ) ≤
        (2 : ℝ) ^ m * ((m.choose j : ℝ) * (2 : ℝ) ^ j) := by
    intro j _
    have hch : ((m + j).choose m : ℝ) ≤ (2 : ℝ) ^ (m + j) := by
      have hnat : (m + j).choose m ≤ 2 ^ (m + j) := by
        rw [← Nat.sum_range_choose (m + j)]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      exact_mod_cast hnat
    calc (m.choose j : ℝ) * ((m + j).choose m : ℝ)
        ≤ (m.choose j : ℝ) * (2 : ℝ) ^ (m + j) :=
          mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ m * ((m.choose j : ℝ) * (2 : ℝ) ^ j) := by rw [pow_add]; ring
  calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((m + j).choose m : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ m * ((m.choose j : ℝ) * (2 : ℝ) ^ j) :=
        Finset.sum_le_sum h1
    _ = (2 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (2 : ℝ) ^ j := by
        rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ m * (3 : ℝ) ^ m := by
        congr 1
        have hbin := add_pow (2 : ℝ) 1 m
        rw [show (2 : ℝ) + 1 = 3 by norm_num] at hbin
        rw [hbin]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_comm]
    _ = (6 : ℝ) ^ m := by rw [← mul_pow]; norm_num

private lemma two_mul_add_one_le_four_mul_pow (m : ℕ) :
    2 * (m : ℝ) + 1 ≤ 4 * (4 / 3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc 2 * ((k + 1 + 1 + 1 + 1 : ℕ) : ℝ) + 1
          = 2 * (k : ℝ) + 9 := by push_cast; ring
        _ ≤ (4 / 3 : ℝ) * (2 * ((k + 1 + 1 + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
        _ ≤ (4 / 3 : ℝ) * (4 * (4 / 3 : ℝ) ^ (k + 1 + 1 + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 4 * (4 / 3 : ℝ) ^ (k + 1 + 1 + 1 + 1) := by rw [pow_succ]; ring

private lemma geom_sum_48 (n : ℕ) :
    47 * ∑ m ∈ Finset.range n, (48 : ℝ) ^ m = (48 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sum_two_mul_add_one_mul_36_pow_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m ≤ (48 : ℝ) ^ n := by
  have hterm : ∀ m ∈ Finset.range n,
      (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m ≤ 4 * (48 : ℝ) ^ m := by
    intro m _
    calc (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m
        ≤ (4 * (4 / 3 : ℝ) ^ m) * (36 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (two_mul_add_one_le_four_mul_pow m) (by positivity)
      _ = 4 * ((4 / 3 : ℝ) * 36) ^ m := by rw [mul_assoc, ← mul_pow]
      _ = 4 * (48 : ℝ) ^ m := by norm_num
  calc ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m
      ≤ ∑ m ∈ Finset.range n, 4 * (48 : ℝ) ^ m := Finset.sum_le_sum hterm
    _ = 4 * ∑ m ∈ Finset.range n, (48 : ℝ) ^ m := by rw [← Finset.mul_sum]
    _ ≤ (48 : ℝ) ^ n := by
        have hgeom := geom_sum_48 n
        have hpos : (1 : ℝ) ≤ (48 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith

private lemma forty_eight_pow_le_exp_four_mul (n : ℕ) :
    (48 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have hsum : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h48 : (48 : ℝ) ≤ Real.exp 4 := by
    calc (48 : ℝ) ≤ (8 / 3 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  calc (48 : ℝ) ^ n
      ≤ (Real.exp 4) ^ n := pow_le_pow_left₀ (by norm_num) h48 n
    _ = Real.exp (4 * (n : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

private lemma poly_degree_lt_of_fin_sum {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, C (w j) * X ^ (j : ℕ)).degree < (n : WithBot ℕ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j _ ↦ ?_)
    exact (degree_C_mul_X_pow_le (j : ℕ) (w j)).trans_lt (Nat.cast_lt.mpr j.isLt)

private lemma coeff_fin_sum_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ k : Fin n, C (w k) * X ^ (k : ℕ)).coeff (j : ℕ) = w j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
    simp [hne]
  · simp

private lemma integral_shiftedLegendreOrthonormal_sum_sq {n : ℕ} (c : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1,
      (∑ m ∈ Finset.range n, c m * Polynomial.shiftedLegendreOrthonormal m t) ^ 2 =
        ∑ m ∈ Finset.range n, c m ^ 2 := by
  have hsq : (fun t : ℝ ↦
      (∑ m ∈ Finset.range n, c m * Polynomial.shiftedLegendreOrthonormal m t) ^ 2) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (c m * c k) *
          (Polynomial.shiftedLegendreOrthonormal m t *
            Polynomial.shiftedLegendreOrthonormal k t) := by
    ext t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsq, intervalIntegral.integral_finsetSum fun m _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul]
  rw [Finset.sum_eq_single m]
  · simp [sq]
  · intro k _ hkm
    simp [Ne.symm hkm]
  · intro hnot
    exact absurd hm hnot

private lemma norm_sq_le_sq_sum_abs {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ 2 ≤ (∑ j : Fin n, |w j|) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdiff : (∑ j : Fin n, |w j|) ^ 2 - ∑ j : Fin n, ‖w j‖ ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |w i| * |w j| := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : Fin n, |w i| * ∑ j : Fin n, |w j| =
        ‖w i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, |w i| * |w j| := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [Real.norm_eq_abs, sq]
    simp_rw [hsplit, Finset.sum_add_distrib, add_sub_cancel_left]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |w i| * |w j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- **Exponential coercivity of the Hilbert quadratic form**: for every `n : ℕ` and
`w : EuclideanSpace ℝ (Fin n)`,
`‖w‖ ^ 2 ≤ Real.exp (4 * (n : ℝ)) * ⟪w, hilbertMatrixEuclidean n w⟫_ℝ`. -/
theorem norm_sq_le_exp_four_mul_inner_hilbertMatrixEuclidean (n : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ 2 ≤ Real.exp (4 * (n : ℝ)) * ⟪w, hilbertMatrixEuclidean n w⟫_ℝ := by
  let p : ℝ[X] := ∑ j : Fin n, C (w j) * X ^ (j : ℕ)
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
    (poly_degree_lt_of_fin_sum w)
  let Q : ℝ[X] := ∑ m ∈ Finset.range n,
    C (c m * Real.sqrt (2 * (m : ℝ) + 1)) *
      (Polynomial.legendre m).comp (C (2 : ℝ) * X - 1)
  have hpQ : p = Q := by
    apply Polynomial.funext
    intro t
    rw [hc t]
    have hQeval : Q.eval t = ∑ m ∈ Finset.range n,
        (c m * Real.sqrt (2 * (m : ℝ) + 1)) *
          ((Polynomial.legendre m).comp (C (2 : ℝ) * X - 1)).eval t := by
      simpa only [Q, coe_evalRingHom, eval_mul, eval_C] using
        map_sum (evalRingHom t)
          (fun m ↦ C (c m * Real.sqrt (2 * (m : ℝ) + 1)) *
            (Polynomial.legendre m).comp (C (2 : ℝ) * X - 1)) (Finset.range n)
    rw [hQeval]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
      Polynomial.shiftedLegendreOrthonormal_apply, mul_assoc]
  have hw_abs : ∀ j : Fin n,
      |w j| ≤ ∑ m ∈ Finset.range n,
        |c m| * Real.sqrt (2 * (m : ℝ) + 1) *
          ((m.choose (j : ℕ) : ℝ) * ((m + (j : ℕ)).choose m : ℝ)) := by
    intro j
    have hj : w j = Q.coeff (j : ℕ) := by
      rw [← hpQ]
      exact (coeff_fin_sum_eq w j).symm
    rw [hj, finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [coeff_C_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_coeff_legendre_comp_two_mul_X_sub_one]
  have hsum_w : ∑ j : Fin n, |w j| ≤
      ∑ m ∈ Finset.range n, |c m| * (Real.sqrt (2 * (m : ℝ) + 1) * (6 : ℝ) ^ m) := by
    calc ∑ j : Fin n, |w j|
        ≤ ∑ j : Fin n, ∑ m ∈ Finset.range n,
            |c m| * Real.sqrt (2 * (m : ℝ) + 1) *
              ((m.choose (j : ℕ) : ℝ) * ((m + (j : ℕ)).choose m : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hw_abs j
      _ = ∑ m ∈ Finset.range n, |c m| * Real.sqrt (2 * (m : ℝ) + 1) *
            ∑ j : Fin n, (m.choose (j : ℕ) : ℝ) * ((m + (j : ℕ)).choose m : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range n, |c m| * (Real.sqrt (2 * (m : ℝ) + 1) * (6 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fin.sum_univ_eq_sum_range
            (fun j ↦ (m.choose j : ℝ) * ((m + j).choose m : ℝ))]
          have hsub : ∑ j ∈ Finset.range n, (m.choose j : ℝ) * ((m + j).choose m : ℝ) =
              ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((m + j).choose m : ℝ) := by
            symm
            refine Finset.sum_subset
              (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
              fun j _ hjnot ↦ ?_
            have hmj : m < j := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hjnot))
            rw [Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, zero_mul]
          rw [hsub]
          exact sum_choose_mul_choose_le_six_pow m
  have hparseval : ∑ m ∈ Finset.range n, c m ^ 2 = ⟪w, hilbertMatrixEuclidean n w⟫_ℝ := by
    rw [inner_hilbertMatrixEuclidean_eq_integral, ← integral_shiftedLegendreOrthonormal_sum_sq c]
    refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..1, f t) (funext fun t ↦ ?_)
    have heval : p.eval t = ∑ j : Fin n, w j * t ^ (j : ℕ) := by
      have hmap := map_sum (evalRingHom t) (fun j : Fin n ↦ C (w j) * X ^ (j : ℕ)) Finset.univ
      simp only [coe_evalRingHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X]
    rw [← hc t, heval]
  have hcs : (∑ m ∈ Finset.range n, |c m| * (Real.sqrt (2 * (m : ℝ) + 1) * (6 : ℝ) ^ m)) ^ 2 ≤
      (∑ m ∈ Finset.range n, c m ^ 2) *
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m ↦ |c m|)
      (fun m ↦ Real.sqrt (2 * (m : ℝ) + 1) * (6 : ℝ) ^ m)).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ sq_abs (c m)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
  have hquad_nonneg : 0 ≤ ∑ m ∈ Finset.range n, c m ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖w‖ ^ 2
      ≤ (∑ j : Fin n, |w j|) ^ 2 := norm_sq_le_sq_sum_abs w
    _ ≤ (∑ m ∈ Finset.range n, |c m| * (Real.sqrt (2 * (m : ℝ) + 1) * (6 : ℝ) ^ m)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_w 2
    _ ≤ (∑ m ∈ Finset.range n, c m ^ 2) *
          ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * (36 : ℝ) ^ m := hcs
    _ ≤ (∑ m ∈ Finset.range n, c m ^ 2) * (48 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (sum_two_mul_add_one_mul_36_pow_le n) hquad_nonneg
    _ ≤ (∑ m ∈ Finset.range n, c m ^ 2) * Real.exp (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (forty_eight_pow_le_exp_four_mul n) hquad_nonneg
    _ = Real.exp (4 * (n : ℝ)) * ⟪w, hilbertMatrixEuclidean n w⟫_ℝ := by
        rw [hparseval, mul_comm]

/-- **Exponential norm lower bound for the Euclidean Hilbert operator**: for every `n : ℕ` and
`w : EuclideanSpace ℝ (Fin n)`,
`‖w‖ ≤ Real.exp (4 * (n : ℝ)) * ‖hilbertMatrixEuclidean n w‖`. -/
theorem norm_inv_hilbertMatrixEuclidean_mul_le (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ Real.exp (4 * (n : ℝ)) * ‖hilbertMatrixEuclidean n w‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hq := norm_sq_le_exp_four_mul_inner_hilbertMatrixEuclidean n w
    have hcs : ⟪w, hilbertMatrixEuclidean n w⟫_ℝ ≤ ‖w‖ * ‖hilbertMatrixEuclidean n w‖ :=
      real_inner_le_norm w (hilbertMatrixEuclidean n w)
    have hmul : ‖w‖ ^ 2 ≤ (Real.exp (4 * (n : ℝ)) * ‖hilbertMatrixEuclidean n w‖) * ‖w‖ := by
      calc ‖w‖ ^ 2
          ≤ Real.exp (4 * (n : ℝ)) * ⟪w, hilbertMatrixEuclidean n w⟫_ℝ := hq
        _ ≤ Real.exp (4 * (n : ℝ)) * (‖w‖ * ‖hilbertMatrixEuclidean n w‖) :=
            mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
        _ = (Real.exp (4 * (n : ℝ)) * ‖hilbertMatrixEuclidean n w‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hmul) hw_pos

/-- **Exponential upper bound on the inverse Euclidean Hilbert operator norm**:
`‖Ring.inverse (hilbertMatrixEuclidean n)‖ ≤ Real.exp (4 * (n : ℝ))` for every `n : ℕ`. -/
theorem norm_inv_hilbertMatrixEuclidean_le (n : ℕ) :
    ‖Ring.inverse (hilbertMatrixEuclidean n)‖ ≤ Real.exp (4 * (n : ℝ)) :=
  ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le (Real.exp_pos _).le
    (norm_inv_hilbertMatrixEuclidean_mul_le n)

/-! ### 3. Lower bounds, smallest singular value, and concrete witnesses -/

private lemma sum_inv_succ_sub_inv_add_two (m : ℕ) :
    ∑ k ∈ Finset.range m, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) = 1 - ((m : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Strict lower bound `1 < ‖Ring.inverse (hilbertMatrixEuclidean n)‖` for every `n ≥ 2`. -/
theorem one_lt_norm_inv_hilbertMatrixEuclidean {n : ℕ} (hn : 2 ≤ n) :
    1 < ‖Ring.inverse (hilbertMatrixEuclidean n)‖ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let w : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i0 (1 : ℝ) - EuclideanSpace.single i1 (1 : ℝ)
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hw_apply : ∀ j : Fin n, w j = (if j = i0 then 1 else 0) - (if j = i1 then 1 else 0) := by
    intro j
    simp [w, PiLp.single_apply]
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, ‖w j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hw_apply, hj0, hj1]
    rw [hrest, add_zero]
    simp [hw_apply, hi01, hi01.symm]
    norm_num
  have hHw_coord : ∀ i : Fin n,
      hilbertMatrixEuclidean n w i =
        ((((i : ℕ) : ℝ) + 1) * (((i : ℕ) : ℝ) + 2))⁻¹ := by
    intro i
    rw [hilbertMatrixEuclidean_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1,
        (((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) + 1)⁻¹ * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hw_apply, hj0, hj1]
    rw [hrest, add_zero]
    simp only [hw_apply, ↓reduceIte, hi01, hi01.symm, i0, i1, Nat.cast_zero, Nat.cast_one]
    have h1 : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((i : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have h1' : ((i : ℕ) : ℝ) + 0 + 1 = ((i : ℕ) : ℝ) + 1 := by ring
    have h2' : ((i : ℕ) : ℝ) + 1 + 1 = ((i : ℕ) : ℝ) + 2 := by ring
    rw [h1', h2']
    field_simp
    ring
  have hHw_sq_lt : ‖hilbertMatrixEuclidean n w‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hterm_le : ∀ i : Fin n,
        ‖hilbertMatrixEuclidean n w i‖ ^ 2 ≤
          (((i : ℕ) : ℝ) + 1)⁻¹ - (((i : ℕ) : ℝ) + 2)⁻¹ := by
      intro i
      rw [hHw_coord i, Real.norm_eq_abs, sq_abs]
      let a : ℝ := (((i : ℕ) : ℝ) + 1) * (((i : ℕ) : ℝ) + 2)
      have ha1 : 1 ≤ a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
      have h1 : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have h2 : ((i : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have hdiff : (((i : ℕ) : ℝ) + 1)⁻¹ - (((i : ℕ) : ℝ) + 2)⁻¹ = a⁻¹ := by
        dsimp [a]
        field_simp
        ring
      have ha_le : a ≤ a ^ 2 := by nlinarith [ha1]
      change a⁻¹ ^ 2 ≤ _
      rw [hdiff, inv_pow]
      exact (inv_le_inv₀ (pow_pos ha_pos 2) ha_pos).mpr ha_le
    calc ∑ i : Fin n, ‖hilbertMatrixEuclidean n w i‖ ^ 2
        ≤ ∑ i : Fin n, ((((i : ℕ) : ℝ) + 1)⁻¹ - (((i : ℕ) : ℝ) + 2)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) n
      _ = 1 - ((n : ℝ) + 1)⁻¹ := sum_inv_succ_sub_inv_add_two n
      _ < 1 := by
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
  have hHw_lt : ‖hilbertMatrixEuclidean n w‖ < 1 := by
    nlinarith [norm_nonneg (hilbertMatrixEuclidean n w), hHw_sq_lt]
  have hw_gt_one : 1 < ‖w‖ := by
    nlinarith [norm_nonneg w, hw_sq]
  have hle : ‖w‖ ≤ ‖Ring.inverse (hilbertMatrixEuclidean n)‖ * ‖hilbertMatrixEuclidean n w‖ := by
    simpa [ContinuousLinearMap.ringInverse_apply_apply (isUnit_hilbertMatrixEuclidean n)] using
      (Ring.inverse (hilbertMatrixEuclidean n)).le_opNorm (hilbertMatrixEuclidean n w)
  have hinv_nonneg : 0 ≤ ‖Ring.inverse (hilbertMatrixEuclidean n)‖ := norm_nonneg _
  nlinarith

/-- Lower bound `1 ≤ ‖Ring.inverse (hilbertMatrixEuclidean n)‖` for every `n ≥ 1`. -/
theorem one_le_norm_inv_hilbertMatrixEuclidean {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ‖Ring.inverse (hilbertMatrixEuclidean n)‖ := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hHe0 : hilbertMatrixEuclidean 1 e0 = e0 := by
      ext i
      fin_cases i
      simp [e0]
    have hle :
        ‖e0‖ ≤ ‖Ring.inverse (hilbertMatrixEuclidean 1)‖ * ‖hilbertMatrixEuclidean 1 e0‖ := by
      simpa [ContinuousLinearMap.ringInverse_apply_apply (isUnit_hilbertMatrixEuclidean 1)] using
        (Ring.inverse (hilbertMatrixEuclidean 1)).le_opNorm (hilbertMatrixEuclidean 1 e0)
    rw [hHe0, he0_norm, mul_one] at hle
    exact hle
  · exact (one_lt_norm_inv_hilbertMatrixEuclidean h2).le

/-- **Smallest singular value of the Euclidean Hilbert operator**: for every `n ≥ 1`, the
`(n - 1)`-st singular value `(hilbertMatrixEuclidean n).singularValue (n - 1)` equals
`‖Ring.inverse (hilbertMatrixEuclidean n)‖⁻¹`. -/
theorem singularValue_hilbertMatrixEuclidean_last {n : ℕ} (hn : 1 ≤ n) :
    ((hilbertMatrixEuclidean n).singularValue (n - 1) : ℝ) =
      ‖Ring.inverse (hilbertMatrixEuclidean n)‖⁻¹ := by
  set H := hilbertMatrixEuclidean n
  have hU : IsUnit H := isUnit_hilbertMatrixEuclidean n
  set S := Ring.inverse H
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hS_pos : 0 < ‖S‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_inv_hilbertMatrixEuclidean hn)
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy_norm, hy_lt⟩ : ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 ∧ ‖S y‖ = ‖S‖ := by
      have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩
        simp
      obtain ⟨y, hy_mem, hy_max⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hne
          (continuous_norm.comp S.continuous).continuousOn
      have hy_norm : ‖y‖ = 1 := by simpa using hy_mem
      refine ⟨y, hy_norm, le_antisymm ?_ ?_⟩
      · simpa [hy_norm] using S.le_opNorm y
      · refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg (S y)) fun z ↦ ?_
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hz_mem : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            simp [norm_smul, inv_mul_cancel₀ hz_pos.ne']
          have hle : ‖S (‖z‖⁻¹ • z)‖ ≤ ‖S y‖ := hy_max hz_mem
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
            inv_mul_le_iff₀ hz_pos, mul_comm] at hle
          exact hle
    let x := S y
    have hx_norm : ‖x‖ = ‖S‖ := hy_lt
    have hHx : H x = y := ContinuousLinearMap.apply_ringInverse_apply hU y
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hx_norm
      linarith
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ x)ᗮ
    have hV_rank : Module.rank ℝ V ≤ (n - 1 : ℕ) := by
      rw [← Module.finrank_eq_rank]
      have hsum : 1 + Module.finrank ℝ V = n := by
        have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
        rwa [finrank_span_singleton hx_ne, hfin] at h
      exact_mod_cast (by omega : Module.finrank ℝ V ≤ n - 1)
    have htail : (H.singularValue (n - 1) : ℝ) ≤ ‖H ∘L Vᗮ.subtypeL‖ := by
      exact_mod_cast H.singularValue_le_nnnorm_comp_orthogonal hV_rank
    have hV_orth : Vᗮ = (ℝ ∙ x) := Submodule.orthogonal_orthogonal (ℝ ∙ x)
    have hbound : ‖H ∘L Vᗮ.subtypeL‖ ≤ ‖S‖⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      have hz_mem : (z : EuclideanSpace ℝ (Fin n)) ∈ (ℝ ∙ x) := hV_orth ▸ z.property
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_mem
      have hz_eq : (H ∘L Vᗮ.subtypeL) z = c • y := by
        simp [← hc, hHx]
      have hz_norm : ‖z‖ = |c| * ‖S‖ := by
        change ‖(z : EuclideanSpace ℝ (Fin n))‖ = |c| * ‖S‖
        rw [← hc, norm_smul, Real.norm_eq_abs, hx_norm]
      rw [hz_eq, norm_smul, Real.norm_eq_abs, hy_norm, mul_one, hz_norm]
      exact le_of_eq (by field_simp [hS_pos.ne'])
    exact htail.trans hbound
  · refine H.le_singularValue_of_lt_rank (V := ⊤) ?_ fun x _ ↦ ?_
    · rw [rank_top, ← Module.finrank_eq_rank, hfin]
      exact_mod_cast (by omega : n - 1 < n)
    · have hle : ‖x‖ ≤ ‖Ring.inverse H‖ * ‖H x‖ := by
        simpa [ContinuousLinearMap.ringInverse_apply_apply hU] using
          (Ring.inverse H).le_opNorm (H x)
      exact (inv_mul_le_iff₀ hS_pos).mpr (by simpa [S] using hle)

/-! ### 4. Concrete witnesses -/

/-- Witness at `n = 2`: `hilbertMatrixEuclidean 2` is invertible and its inverse has operator norm
strictly greater than `1` and bounded above by `Real.exp 8`. -/
theorem hilbertMatrixEuclidean_two_inv_norm_gt_one :
    1 < ‖Ring.inverse (hilbertMatrixEuclidean 2)‖ ∧
      ‖Ring.inverse (hilbertMatrixEuclidean 2)‖ ≤ Real.exp 8 :=
  ⟨one_lt_norm_inv_hilbertMatrixEuclidean le_rfl, by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) * 2 = 8 by norm_num] using
      norm_inv_hilbertMatrixEuclidean_le 2⟩

/-- Witness at `n = 3`: `hilbertMatrixEuclidean 3` is a unit, its smallest singular value equals
`‖Ring.inverse (hilbertMatrixEuclidean 3)‖⁻¹`, and
`1 < ‖Ring.inverse (hilbertMatrixEuclidean 3)‖ ≤ Real.exp 12`. -/
theorem hilbertMatrixEuclidean_three_isUnit_and_bound :
    IsUnit (hilbertMatrixEuclidean 3) ∧
      ((hilbertMatrixEuclidean 3).singularValue 2 : ℝ) =
        ‖Ring.inverse (hilbertMatrixEuclidean 3)‖⁻¹ ∧
      1 < ‖Ring.inverse (hilbertMatrixEuclidean 3)‖ ∧
      ‖Ring.inverse (hilbertMatrixEuclidean 3)‖ ≤ Real.exp 12 :=
  ⟨isUnit_hilbertMatrixEuclidean 3,
    singularValue_hilbertMatrixEuclidean_last (by decide : 1 ≤ 3),
    one_lt_norm_inv_hilbertMatrixEuclidean (by decide : 2 ≤ 3), by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) * 3 = 12 by norm_num] using
      norm_inv_hilbertMatrixEuclidean_le 3⟩

end Matrix
