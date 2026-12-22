/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.LaguerreSelberg
public import PaperLib.Probability.RandomMatrix.PfaffianSimplex
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial

/-!
# Ordered-Chamber Vandermonde Exponential Integrals via Laguerre Pfaffians

This module evaluates the ordered-chamber linear-Vandermonde exponential integral
`∫_{0 < s₀ < ⋯ < s_{m-1}} ∏_{i < j} (s_j - s_i) ∏_j exp (-s_j) ds` and its decreasing-chamber
Wishart normalization counterpart using monic Laguerre polynomial orthogonality
(`PaperLib.Analysis.SpecialFunctions.LaguerreSelberg`) and De Bruijn's simplex Pfaffian
identities (`PaperLib.Probability.RandomMatrix.PfaffianSimplex`), together with the
Gauss–Legendre duplication identity linking the resulting factorial product to the real
multivariate Gamma normalization.

## Main declarations

* `Real.monicAssocLaguerre_integral_pow_mul_eq_zero`: orthogonality of `Real.monicAssocLaguerre 0 j`
  against all monomials `x ^ s` with `s < j` on `(0, ∞)` with weight `exp (-x)`.
* `ProbabilityTheory.integral_orderedSimplex_vandermonde_exp`: closed-form evaluation of the
  increasing-simplex Vandermonde exponential integral
  `(2 ^ (m * (m - 1) / 2))⁻¹ * ∏ j : Fin m, (Nat.factorial j.val : ℝ)`.
* `ProbabilityTheory.lintegral_orderedAntiSimplex_vandermonde_exp_half`: scaled `ℝ≥0∞` integral
  over `{x : Fin m → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}` with exponential weight `exp (-x_i / 2)`,
  evaluating to `ENNReal.ofReal ((2 : ℝ) ^ m * ∏ j : Fin m, (Nat.factorial j.val : ℝ))`.
* `ProbabilityTheory.symmetricEigenvalueNormConst_mul_chamberIntegral`: algebraic duplication
  identity equating `(π ^ (m^2 / 2) / Γ_m(m / 2)) * (2 ^ m * ∏_{j < m} j!)` to
  `2 ^ (m * (m + 1) / 2) * Γ_m((m + 1) / 2)`.

## Formalization notes

None.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory
open scoped ENNReal Matrix Topology

namespace Real

private lemma integrableOn_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (s : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-c * x)) (Set.Ioi 0) volume := by
  have hs : (-1 : ℝ) < (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (s : ℝ) * Real.exp (-c * x ^ (1 : ℝ)))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hc
  refine hbase.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, Real.rpow_natCast]

private lemma integrableOn_poly_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (P : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Real.exp (-c * x)) (Set.Ioi 0) volume := by
  have hfun : (fun x : ℝ ↦ P.eval x * Real.exp (-c * x)) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (P.natDegree + 1),
        P.coeff s * (x ^ s * Real.exp (-c * x)) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfun]
  exact integrable_finsetSum _ fun s _ ↦ (integrableOn_pow_mul_exp_neg_mul hc s).const_mul _

/-- Orthogonality of the degree-`j` Laguerre polynomial `Real.monicAssocLaguerre 0 j` against
every monomial `x ^ s` with `s < j` on `(0, ∞)` with weight `exp (-x)`. -/
theorem monicAssocLaguerre_integral_pow_mul_eq_zero {s j : ℕ} (hsj : s < j) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ s * Real.monicAssocLaguerre 0 j x * Real.exp (-x) = 0 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    let Q := Real.monicAssocLaguerrePoly 0 s
    have hdeg : Q.natDegree = s := Real.natDegree_monicAssocLaguerrePoly 0 s
    have hcoeff : Q.coeff s = 1 := by
      rw [← hdeg]
      exact (Real.monic_monicAssocLaguerrePoly 0 s).leadingCoeff
    have hsplit : Q =
        (∑ r ∈ Finset.range s, Polynomial.C (Q.coeff r) * Polynomial.X ^ r) + Polynomial.X ^ s := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow Q
      rw [hdeg, Finset.sum_range_succ, hcoeff, Polynomial.C_1, one_mul] at hsum
      exact hsum
    have hpow_eq (x : ℝ) :
        x ^ s = Real.monicAssocLaguerre 0 s x - ∑ r ∈ Finset.range s, Q.coeff r * x ^ r := by
      have hev := congrArg (fun P : Polynomial ℝ ↦ P.eval x) hsplit
      simp only [Q, Real.eval_monicAssocLaguerrePoly, Polynomial.eval_add,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hev
      linarith
    have hintegrand :
        (fun x : ℝ ↦ x ^ s * Real.monicAssocLaguerre 0 j x * Real.exp (-x)) =
        fun x : ℝ ↦
          Real.monicAssocLaguerre 0 s x * Real.monicAssocLaguerre 0 j x * Real.exp (-x) -
          ∑ r ∈ Finset.range s,
            Q.coeff r * (x ^ r * Real.monicAssocLaguerre 0 j x * Real.exp (-x)) := by
      ext x
      rw [hpow_eq x, sub_mul, sub_mul]
      have hdist :
          (∑ r ∈ Finset.range s, Q.coeff r * x ^ r) * Real.monicAssocLaguerre 0 j x *
            Real.exp (-x) =
          ∑ r ∈ Finset.range s,
            Q.coeff r * (x ^ r * Real.monicAssocLaguerre 0 j x * Real.exp (-x)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hdist]
    have hint_main :
        IntegrableOn
          (fun x : ℝ ↦
            Real.monicAssocLaguerre 0 s x * Real.monicAssocLaguerre 0 j x * Real.exp (-x))
          (Set.Ioi 0) volume := by
      have h := integrableOn_poly_mul_exp_neg_mul zero_lt_one
        (Real.monicAssocLaguerrePoly 0 s * Real.monicAssocLaguerrePoly 0 j)
      refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [Polynomial.eval_mul, Real.eval_monicAssocLaguerrePoly, neg_one_mul]
    have hint_term (r : ℕ) :
        IntegrableOn
          (fun x : ℝ ↦ Q.coeff r * (x ^ r * Real.monicAssocLaguerre 0 j x * Real.exp (-x)))
          (Set.Ioi 0) volume := by
      have h : IntegrableOn
          (fun x : ℝ ↦ Q.coeff r *
            ((Polynomial.X ^ r * Real.monicAssocLaguerrePoly 0 j).eval x * Real.exp (-1 * x)))
          (Set.Ioi 0) volume :=
        (integrableOn_poly_mul_exp_neg_mul zero_lt_one
          (Polynomial.X ^ r * Real.monicAssocLaguerrePoly 0 j)).const_mul (Q.coeff r)
      refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Real.eval_monicAssocLaguerrePoly, neg_one_mul]
    have hint_sum :
        IntegrableOn
          (fun x : ℝ ↦ ∑ r ∈ Finset.range s,
            Q.coeff r * (x ^ r * Real.monicAssocLaguerre 0 j x * Real.exp (-x)))
          (Set.Ioi 0) volume :=
      integrable_finsetSum _ fun r _ ↦ hint_term r
    rw [hintegrand, MeasureTheory.integral_sub hint_main hint_sum]
    have hzero1 :
        ∫ x in Set.Ioi (0 : ℝ),
          Real.monicAssocLaguerre 0 s x * Real.monicAssocLaguerre 0 j x * Real.exp (-x) = 0 := by
      have hcongr :
          ∫ x in Set.Ioi (0 : ℝ),
            Real.monicAssocLaguerre 0 s x * Real.monicAssocLaguerre 0 j x * Real.exp (-x) =
          ∫ x in Set.Ioi (0 : ℝ),
            Real.monicAssocLaguerre 0 s x * Real.monicAssocLaguerre 0 j x *
              (x ^ (0 : ℝ) * Real.exp (-x)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [Real.rpow_zero, one_mul]
      rw [hcongr]
      exact Real.integral_monicAssocLaguerre_mul_eq_zero (by norm_num) hsj.ne
    have hzero2 :
        ∫ x in Set.Ioi (0 : ℝ),
          (∑ r ∈ Finset.range s,
            Q.coeff r * (x ^ r * Real.monicAssocLaguerre 0 j x * Real.exp (-x))) = 0 := by
      rw [integral_finsetSum _ fun r _ ↦ hint_term r]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrs : r < s := Finset.mem_range.mp hr
      rw [integral_const_mul, ih r hrs (hrs.trans hsj), mul_zero]
    rw [hzero1, hzero2, sub_zero]

end Real

namespace ProbabilityTheory

/-! ### Laguerre Polynomial Derivative Family and Limit Skew Matrix -/

private lemma integral_poly_mul_monicAssocLaguerre_zero {j : ℕ} {P : Polynomial ℝ}
    (hP : P = 0 ∨ P.natDegree < j) :
    ∫ x in Set.Ioi (0 : ℝ), P.eval x * Real.monicAssocLaguerre 0 j x * Real.exp (-x) = 0 := by
  rcases hP with rfl | hdeg
  · simp
  · have hexp :
        (fun x : ℝ ↦ P.eval x * Real.monicAssocLaguerre 0 j x * Real.exp (-x)) =
        fun x : ℝ ↦ ∑ s ∈ Finset.range (P.natDegree + 1),
          P.coeff s * (x ^ s * Real.monicAssocLaguerre 0 j x * Real.exp (-x)) := by
      ext x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hint_term (s : ℕ) :
        IntegrableOn
          (fun x : ℝ ↦ P.coeff s * (x ^ s * Real.monicAssocLaguerre 0 j x * Real.exp (-x)))
          (Set.Ioi 0) volume := by
      have h : IntegrableOn
          (fun x : ℝ ↦ P.coeff s *
            ((Polynomial.X ^ s * Real.monicAssocLaguerrePoly 0 j).eval x * Real.exp (-1 * x)))
          (Set.Ioi 0) volume :=
        (Real.integrableOn_poly_mul_exp_neg_mul zero_lt_one
          (Polynomial.X ^ s * Real.monicAssocLaguerrePoly 0 j)).const_mul (P.coeff s)
      refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Real.eval_monicAssocLaguerrePoly, neg_one_mul]
    rw [hexp, integral_finsetSum _ fun s _ ↦ hint_term s]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsj : s < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hdeg
    rw [integral_const_mul, Real.monicAssocLaguerre_integral_pow_mul_eq_zero hsj, mul_zero]

private noncomputable def stdLaguerrePoly (k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * Real.monicAssocLaguerrePoly 0 k

private noncomputable def scaledLaguerrePoly (k : ℕ) : Polynomial ℝ :=
  (stdLaguerrePoly k).comp (Polynomial.C 2 * Polynomial.X)

private noncomputable def scaledLaguerreDiffPoly (k : ℕ) : Polynomial ℝ :=
  scaledLaguerrePoly k - Polynomial.derivative (scaledLaguerrePoly k)

private noncomputable def laguerreWeightFun (k : ℕ) (t : ℝ) : ℝ :=
  (scaledLaguerrePoly k).eval t * Real.exp (-t)

private noncomputable def laguerreDerivFun (k : ℕ) (t : ℝ) : ℝ :=
  (scaledLaguerreDiffPoly k).eval t * Real.exp (-t)

private lemma natDegree_stdLaguerrePoly (k : ℕ) :
    (stdLaguerrePoly k).natDegree = k := by
  have hc : ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) ≠ 0 := by
    exact div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [stdLaguerrePoly, Polynomial.natDegree_C_mul hc, Real.natDegree_monicAssocLaguerrePoly]

private lemma leadingCoeff_stdLaguerrePoly (k : ℕ) :
    (stdLaguerrePoly k).leadingCoeff = (-1 : ℝ) ^ k / (Nat.factorial k : ℝ) :=
  (Real.monic_monicAssocLaguerrePoly 0 k).leadingCoeff_C_mul _

private lemma eval_zero_stdLaguerrePoly (k : ℕ) :
    (stdLaguerrePoly k).eval 0 = 1 := by
  rw [stdLaguerrePoly, Polynomial.eval_mul, Polynomial.eval_C, Real.eval_monicAssocLaguerrePoly,
    Real.monicAssocLaguerre_def]
  have hsum :
      (∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) *
          (∏ j ∈ Finset.Ico r k, ((0 : ℝ) + (j : ℝ) + 1)) * (0 : ℝ) ^ r) =
        (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · have hprod : (∏ j ∈ Finset.Ico 0 k, ((0 : ℝ) + (j : ℝ) + 1)) = (Nat.factorial k : ℝ) := by
        induction k with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_Ico_succ_top (Nat.zero_le n), ih, Nat.factorial_succ]
          push_cast
          ring
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
      rw [hprod]
    · intro r _ hr0
      simp [hr0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  rw [hsum]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ))
      = (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * ((Nat.factorial k : ℝ) / (Nat.factorial k : ℝ)) := by ring
    _ = 1 := by rw [hpow, div_self hfac, mul_one]

private lemma eval_zero_scaledLaguerrePoly (k : ℕ) :
    (scaledLaguerrePoly k).eval 0 = 1 := by
  simp [scaledLaguerrePoly, Polynomial.eval_comp, eval_zero_stdLaguerrePoly]

private lemma natDegree_scaledLaguerrePoly (k : ℕ) :
    (scaledLaguerrePoly k).natDegree = k := by
  have h2x_deg : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  rw [scaledLaguerrePoly, Polynomial.natDegree_comp, natDegree_stdLaguerrePoly, h2x_deg, mul_one]

private lemma leadingCoeff_scaledLaguerrePoly (k : ℕ) :
    (scaledLaguerrePoly k).leadingCoeff = (-2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  have h2x_deg : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    exact one_ne_zero
  have h2x_lead : (Polynomial.C (2 : ℝ) * Polynomial.X).leadingCoeff = 2 :=
    Polynomial.leadingCoeff_C_mul_X 2
  rw [scaledLaguerrePoly, Polynomial.leadingCoeff_comp h2x_deg, leadingCoeff_stdLaguerrePoly,
    natDegree_stdLaguerrePoly, h2x_lead, div_mul_eq_mul_div, ← mul_pow,
    show (-1 : ℝ) * 2 = -2 by norm_num]

private lemma natDegree_scaledLaguerreDiffPoly (k : ℕ) :
    (scaledLaguerreDiffPoly k).natDegree = k := by
  cases k with
  | zero =>
    have h0 : scaledLaguerrePoly 0 = 1 := by
      have hstd : stdLaguerrePoly 0 = 1 := by
        simp [stdLaguerrePoly, Real.monicAssocLaguerrePoly_zero]
      simp [scaledLaguerrePoly, hstd]
    simp [scaledLaguerreDiffPoly, h0]
  | succ k =>
    have hlt : (Polynomial.derivative (scaledLaguerrePoly (k + 1))).natDegree <
        (scaledLaguerrePoly (k + 1)).natDegree := by
      rw [natDegree_scaledLaguerrePoly]
      exact (Polynomial.natDegree_derivative_le _).trans_lt (by
        rw [natDegree_scaledLaguerrePoly]; exact Nat.lt_succ_self k)
    rw [scaledLaguerreDiffPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      natDegree_scaledLaguerrePoly]

private lemma coeff_self_scaledLaguerreDiffPoly (k : ℕ) :
    (scaledLaguerreDiffPoly k).coeff k = (-2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  cases k with
  | zero =>
    have h0 : scaledLaguerrePoly 0 = 1 := by
      have hstd : stdLaguerrePoly 0 = 1 := by
        simp [stdLaguerrePoly, Real.monicAssocLaguerrePoly_zero]
      simp [scaledLaguerrePoly, hstd]
    simp [scaledLaguerreDiffPoly, h0]
  | succ k =>
    have hlt : (Polynomial.derivative (scaledLaguerrePoly (k + 1))).natDegree < k + 1 :=
      (Polynomial.natDegree_derivative_le _).trans_lt (by
        rw [natDegree_scaledLaguerrePoly]; exact Nat.lt_succ_self k)
    have hcd : (Polynomial.derivative (scaledLaguerrePoly (k + 1))).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    calc (scaledLaguerreDiffPoly (k + 1)).coeff (k + 1)
        = (scaledLaguerrePoly (k + 1)).coeff (k + 1) := by
            rw [scaledLaguerreDiffPoly, Polynomial.coeff_sub, hcd, sub_zero]
      _ = (scaledLaguerrePoly (k + 1)).coeff (scaledLaguerrePoly (k + 1)).natDegree := by
            rw [natDegree_scaledLaguerrePoly]
      _ = (-2 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
            leadingCoeff_scaledLaguerrePoly (k + 1)

private lemma det_laguerreDerivFun_matrix (m : ℕ) (x : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ laguerreDerivFun i.val (x j)).det =
      (∏ i : Fin m, (-2 : ℝ) ^ i.val / (Nat.factorial i.val : ℝ)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        (∏ j : Fin m, Real.exp (-(x j))) := by
  let c : Fin m → ℝ := fun i ↦ (-2 : ℝ) ^ i.val / (Nat.factorial i.val : ℝ)
  let L : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i r : Fin m ↦ (c i)⁻¹ * (scaledLaguerreDiffPoly i.val).coeff r.val
  have hc_ne (i : Fin m) : c i ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val))
  have hfac :
      (Matrix.of fun i j : Fin m ↦ laguerreDerivFun i.val (x j)) =
        Matrix.diagonal c * L * (Matrix.vandermonde x)ᵀ *
          Matrix.diagonal (fun j : Fin m ↦ Real.exp (-(x j))) := by
    rw [Matrix.mul_assoc (Matrix.diagonal c) L]
    ext i j
    have hrow :
        (L * (Matrix.vandermonde x)ᵀ) i j =
          (c i)⁻¹ * (scaledLaguerreDiffPoly i.val).eval (x j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, L,
        Matrix.of_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ ↦
        (scaledLaguerreDiffPoly i.val).coeff r * x j ^ r),
        Polynomial.eval_eq_sum_range, natDegree_scaledLaguerreDiffPoly]
      exact (Finset.sum_subset (Finset.range_mono i.isLt) fun r _ hnot ↦ by
        have hgt : i.val < r := by rw [Finset.mem_range] at hnot; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_scaledLaguerreDiffPoly]; exact hgt), zero_mul]).symm
    simp only [Matrix.of_apply, laguerreDerivFun, Matrix.mul_diagonal, Matrix.diagonal_mul, hrow]
    field_simp [hc_ne i]
  have hL_tri : L.IsLowerTriangular := fun i r hir ↦ by
    simp only [L, Matrix.of_apply]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_scaledLaguerreDiffPoly]; exact hir), mul_zero]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [L, Matrix.of_apply, coeff_self_scaledLaguerreDiffPoly]
    exact inv_mul_cancel₀ (hc_ne i)
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hL_det, mul_one,
    Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

private lemma hasDerivAt_laguerreWeightFun (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ -laguerreWeightFun k s) (laguerreDerivFun k t) t := by
  have hq : HasDerivAt (fun s ↦ (scaledLaguerrePoly k).eval s)
      ((Polynomial.derivative (scaledLaguerrePoly k)).eval t) t :=
    Polynomial.hasDerivAt (scaledLaguerrePoly k) t
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1 <;>
      first | rfl | ring
  have hmul := (hq.mul he).neg
  refine hmul.congr_deriv ?_
  simp only [laguerreDerivFun, scaledLaguerreDiffPoly, Polynomial.eval_sub]
  ring

private lemma intervalIntegral_laguerreDerivFun (k : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, laguerreDerivFun k s = 1 - laguerreWeightFun k t := by
  have hcont : Continuous (laguerreDerivFun k) :=
    (scaledLaguerreDiffPoly k).continuous.mul (Real.continuous_exp.comp continuous_neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_laguerreWeightFun k s) (hcont.intervalIntegrable 0 t)]
  have h0 : laguerreWeightFun k 0 = 1 := by
    simp [laguerreWeightFun, eval_zero_scaledLaguerrePoly]
  rw [h0]
  ring

private lemma intervalIntegral_laguerreDeriv_pair_sum (i j : ℕ) (R : ℝ) :
    ∫ t in (0 : ℝ)..R,
      (laguerreDerivFun i t * laguerreWeightFun j t +
        laguerreDerivFun j t * laguerreWeightFun i t) =
      1 - laguerreWeightFun i R * laguerreWeightFun j R := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s ↦ -(laguerreWeightFun i s * laguerreWeightFun j s))
        (laguerreDerivFun i t * laguerreWeightFun j t +
          laguerreDerivFun j t * laguerreWeightFun i t) t := by
    have hi : HasDerivAt (laguerreWeightFun i) (-laguerreDerivFun i t) t :=
      ((hasDerivAt_laguerreWeightFun i t).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (neg_neg _).symm)
    have hj : HasDerivAt (laguerreWeightFun j) (-laguerreDerivFun j t) t :=
      ((hasDerivAt_laguerreWeightFun j t).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (neg_neg _).symm)
    have hprod := (hi.mul hj).neg
    refine hprod.congr_deriv ?_
    ring
  have hcont : Continuous fun t ↦
      laguerreDerivFun i t * laguerreWeightFun j t +
        laguerreDerivFun j t * laguerreWeightFun i t := by
    have hci : Continuous (laguerreDerivFun i) :=
      (scaledLaguerreDiffPoly i).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hcj : Continuous (laguerreDerivFun j) :=
      (scaledLaguerreDiffPoly j).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hwi : Continuous (laguerreWeightFun i) :=
      (scaledLaguerrePoly i).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hwj : Continuous (laguerreWeightFun j) :=
      (scaledLaguerrePoly j).continuous.mul (Real.continuous_exp.comp continuous_neg)
    exact (hci.mul hwj).add (hcj.mul hwi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 R)]
  have h0 : laguerreWeightFun i 0 * laguerreWeightFun j 0 = 1 := by
    simp [laguerreWeightFun, eval_zero_scaledLaguerrePoly]
  rw [h0]
  ring

private lemma tendsto_finset_sum_seq {ι α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι)
    (f : ι → α → β) (g : ι → β) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_laguerreWeightFun_atTop (k : ℕ) :
    Tendsto (laguerreWeightFun k) atTop (𝓝 0) := by
  have hexp : laguerreWeightFun k = fun t : ℝ ↦
      ∑ r ∈ Finset.range ((scaledLaguerrePoly k).natDegree + 1),
        (scaledLaguerrePoly k).coeff r * (t ^ r * Real.exp (-t)) := by
    ext t
    rw [laguerreWeightFun, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hexp]
  have hzero : (0 : ℝ) =
      ∑ r ∈ Finset.range ((scaledLaguerrePoly k).natDegree + 1),
        (scaledLaguerrePoly k).coeff r * 0 := by simp
  rw [hzero]
  exact tendsto_finset_sum_seq _ _ _ fun r _ ↦
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).const_mul _

private lemma tendsto_simplexSkewEntry_laguerre_lt {i j : ℕ} (hij : i < j) :
    Tendsto (fun R : ℝ ↦ simplexSkewEntry (laguerreDerivFun i) (laguerreDerivFun j) 0 R)
      atTop (𝓝 (-1)) := by
  have hformula : ∀ᶠ R : ℝ in atTop,
      simplexSkewEntry (laguerreDerivFun i) (laguerreDerivFun j) 0 R =
        (laguerreWeightFun i R - laguerreWeightFun j R +
          laguerreWeightFun i R * laguerreWeightFun j R - 1) +
          2 * ∫ t in (0 : ℝ)..R, laguerreDerivFun i t * laguerreWeightFun j t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [simplexSkewEntry_eq_intervalIntegral _ _ hR]
    have hci : Continuous (laguerreDerivFun i) :=
      (scaledLaguerreDiffPoly i).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hcj : Continuous (laguerreDerivFun j) :=
      (scaledLaguerreDiffPoly j).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hwi : Continuous (laguerreWeightFun i) :=
      (scaledLaguerrePoly i).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hwj : Continuous (laguerreWeightFun j) :=
      (scaledLaguerrePoly j).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hint_j :
        (∫ t in (0 : ℝ)..R, laguerreDerivFun j t * ∫ s in (0 : ℝ)..t, laguerreDerivFun i s) =
          (1 - laguerreWeightFun j R) -
            ∫ t in (0 : ℝ)..R, laguerreDerivFun j t * laguerreWeightFun i t := by
      have hcongr :
          (∫ t in (0 : ℝ)..R, laguerreDerivFun j t * ∫ s in (0 : ℝ)..t, laguerreDerivFun i s) =
            ∫ t in (0 : ℝ)..R,
              (laguerreDerivFun j t - laguerreDerivFun j t * laguerreWeightFun i t) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [intervalIntegral_laguerreDerivFun i t]
        ring
      have hsub := intervalIntegral.integral_sub (μ := volume) (hcj.intervalIntegrable 0 R)
        ((hcj.mul hwi).intervalIntegrable 0 R)
      simp only [Pi.mul_apply] at hsub
      rw [hcongr, hsub, intervalIntegral_laguerreDerivFun j R]
    have hint_i :
        (∫ t in (0 : ℝ)..R, laguerreDerivFun i t * ∫ s in (0 : ℝ)..t, laguerreDerivFun j s) =
          (1 - laguerreWeightFun i R) -
            ∫ t in (0 : ℝ)..R, laguerreDerivFun i t * laguerreWeightFun j t := by
      have hcongr :
          (∫ t in (0 : ℝ)..R, laguerreDerivFun i t * ∫ s in (0 : ℝ)..t, laguerreDerivFun j s) =
            ∫ t in (0 : ℝ)..R,
              (laguerreDerivFun i t - laguerreDerivFun i t * laguerreWeightFun j t) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [intervalIntegral_laguerreDerivFun j t]
        ring
      have hsub := intervalIntegral.integral_sub (μ := volume) (hci.intervalIntegrable 0 R)
        ((hci.mul hwj).intervalIntegrable 0 R)
      simp only [Pi.mul_apply] at hsub
      rw [hcongr, hsub, intervalIntegral_laguerreDerivFun i R]
    have hsum := intervalIntegral_laguerreDeriv_pair_sum i j R
    have hadd := intervalIntegral.integral_add (μ := volume) ((hci.mul hwj).intervalIntegrable 0 R)
      ((hcj.mul hwi).intervalIntegrable 0 R)
    simp only [Pi.mul_apply] at hadd
    rw [hadd] at hsum
    linarith
  have hint_ioi :
      IntegrableOn (fun t : ℝ ↦ laguerreDerivFun i t * laguerreWeightFun j t)
        (Set.Ioi 0) volume := by
    have h : IntegrableOn
        (fun t : ℝ ↦ (scaledLaguerreDiffPoly i * scaledLaguerrePoly j).eval t *
          Real.exp (-2 * t)) (Set.Ioi 0) volume :=
      Real.integrableOn_poly_mul_exp_neg_mul zero_lt_two
        (scaledLaguerreDiffPoly i * scaledLaguerrePoly j)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [laguerreDerivFun, laguerreWeightFun, Polynomial.eval_mul]
    rw [← hexp2]
    ring
  have hlim_int :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, laguerreDerivFun i t * laguerreWeightFun j t)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), laguerreDerivFun i t * laguerreWeightFun j t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_id
  have hval_zero :
      ∫ t in Set.Ioi (0 : ℝ), laguerreDerivFun i t * laguerreWeightFun j t = 0 := by
    let Pi_half : Polynomial ℝ :=
      Polynomial.C ((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
        ((scaledLaguerreDiffPoly i).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X))
    have hrew :
        (fun t : ℝ ↦ laguerreDerivFun i t * laguerreWeightFun j t) =
        fun t : ℝ ↦
          Pi_half.eval (2 * t) * Real.monicAssocLaguerre 0 j (2 * t) * Real.exp (-(2 * t)) := by
      ext t
      simp only [laguerreDerivFun, laguerreWeightFun, scaledLaguerrePoly, stdLaguerrePoly,
        Pi_half, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
        Real.eval_monicAssocLaguerrePoly]
      have hhalf : (1 / 2 : ℝ) * (2 * t) = t := by ring
      have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hhalf]
      calc (scaledLaguerreDiffPoly i).eval t * Real.exp (-t) *
            (((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
              Real.monicAssocLaguerre 0 j (2 * t) * Real.exp (-t))
          = ((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) * (scaledLaguerreDiffPoly i).eval t *
              Real.monicAssocLaguerre 0 j (2 * t) * (Real.exp (-t) * Real.exp (-t)) := by ring
        _ = _ := by rw [hexp2]
    rw [hrew, MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Pi_half.eval u * Real.monicAssocLaguerre 0 j u * Real.exp (-u)) 0 zero_lt_two,
      mul_zero, smul_eq_mul]
    have hdeg_Pi : Pi_half = 0 ∨ Pi_half.natDegree < j := by
      by_cases h0 : (scaledLaguerreDiffPoly i).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) = 0
      · left; simp only [Pi_half]; rw [h0, mul_zero]
      · right
        have hcomp_deg :
            ((scaledLaguerreDiffPoly i).comp
              (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).natDegree ≤ i := by
          rw [Polynomial.natDegree_comp, natDegree_scaledLaguerreDiffPoly]
          have h12 : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
          exact (Nat.mul_le_mul_left i h12).trans_eq (mul_one i)
        have hc : ((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) ≠ 0 :=
          div_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        calc Pi_half.natDegree
            = ((scaledLaguerreDiffPoly i).comp
                (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).natDegree := by
              dsimp only [Pi_half]
              rw [Polynomial.natDegree_C_mul hc]
          _ ≤ i := hcomp_deg
          _ < j := hij
    rw [integral_poly_mul_monicAssocLaguerre_zero hdeg_Pi, mul_zero]
  rw [hval_zero] at hlim_int
  have h1 := ((tendsto_laguerreWeightFun_atTop i).sub (tendsto_laguerreWeightFun_atTop j)).add
    ((tendsto_laguerreWeightFun_atTop i).mul (tendsto_laguerreWeightFun_atTop j))
  have h2 := (h1.sub_const (1 : ℝ)).add (hlim_int.const_mul (2 : ℝ))
  simp only [sub_self, mul_zero, add_zero, zero_sub] at h2
  exact h2.congr' (hformula.mono fun _ h ↦ h.symm)

private def signSkewMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i < j then -1 else if j < i then 1 else 0

private lemma signSkewMatrix_skew (m : ℕ) :
    (signSkewMatrix m)ᵀ = -signSkewMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, signSkewMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

private lemma signSkewMatrix_submatrix_succAbove {m n : ℕ} {e : Fin n → Fin m}
    (he : StrictMono e) :
    (signSkewMatrix m).submatrix e e = signSkewMatrix n := by
  ext i j
  simp only [Matrix.submatrix_apply, signSkewMatrix, Matrix.of_apply, he.lt_iff_lt]

private lemma pfaffian_signSkewMatrix (k : ℕ) :
    pfaffian (signSkewMatrix (2 * k)) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [pfaffian_zero_dim]
  | succ k ih =>
    let N := 2 * (k + 1)
    let p0 : Fin N := ⟨2 * k, by omega⟩
    let p1 : Fin N := ⟨2 * k + 1, by omega⟩
    let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b ↦
      if a = b then 1
      else if b.val < 2 * k ∧ a = p0 then -1
      else if b.val < 2 * k ∧ a = p1 then 1
      else 0
    have hP_tri : P.IsLowerTriangular := fun a b hab ↦ by
      have hab' : a < b := hab
      simp only [P, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · exact absurd h1 hab'.ne
      · exfalso
        have h2' : b.val < a.val := by rw [h2.2]; exact h2.1
        exact not_lt.mpr hab'.le h2'
      · exfalso
        have h3' : b.val < a.val := by rw [h3.2]; exact Nat.lt_succ_of_lt h3.1
        exact not_lt.mpr hab'.le h3'
      · rfl
    have hP_det : P.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular P hP_tri]
      exact Finset.prod_eq_one fun a _ ↦ by simp [P]
    let B : Matrix (Fin N) (Fin N) ℝ := Pᵀ * signSkewMatrix N * P
    have hB_skew : Bᵀ = -B := by
      simp only [B, Matrix.transpose_mul, signSkewMatrix_skew, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hP_col_lt (j : Fin N) (hj : j.val < 2 * k) (a : Fin N) :
        P a j =
          (if a = j then 1 else 0) - (if a = p0 then 1 else 0) + (if a = p1 then 1 else 0) := by
      have hjp0 : j ≠ p0 := fun h ↦ by have := congrArg Fin.val h; simp [p0] at this; omega
      have hjp1 : j ≠ p1 := fun h ↦ by have := congrArg Fin.val h; simp [p1] at this; omega
      have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; simp [p0, p1] at this
      simp only [P, Matrix.of_apply]
      by_cases haj : a = j
      · subst haj; simp [hjp0, hjp1]
      · by_cases hap0 : a = p0
        · subst hap0; simp [haj, hj, hp01]
        · by_cases hap1 : a = p1
          · subst hap1; simp [haj, hj, hp01.symm]
          · simp [haj, hap0, hap1]
    have hP_col_p0 (a : Fin N) : P a p0 = if a = p0 then 1 else 0 := by
      simp only [P, Matrix.of_apply]
      by_cases hap0 : a = p0
      · subst hap0; simp
      · simp [hap0, p0]
    have hP_col_p1 (a : Fin N) : P a p1 = if a = p1 then 1 else 0 := by
      simp only [P, Matrix.of_apply]
      by_cases hap1 : a = p1
      · subst hap1; simp
      · simp [hap1, p1]
    have hB_last (j : Fin (2 * k + 1)) :
        B (Fin.castSucc j) (Fin.last (2 * k + 1)) =
          if j.val = 2 * k then -1 else 0 := by
      have hp1_eq : Fin.last (2 * k + 1) = p1 := Fin.ext rfl
      rw [hp1_eq]
      have hmul_p1 (x : Fin N) : (signSkewMatrix N * P) x p1 = signSkewMatrix N x p1 := by
        simp only [Matrix.mul_apply, hP_col_p1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      dsimp only [B]
      rw [Matrix.mul_assoc]
      by_cases hjk : j.val = 2 * k
      · have hj_eq : Fin.castSucc j = p0 := Fin.ext hjk
        simp only [hjk, ↓reduceIte, hj_eq]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hmul_p1, hP_col_p0, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [signSkewMatrix, p0, p1]
      · have hj_lt : j.val < 2 * k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk
        simp only [hjk, ↓reduceIte]
        have hcol : (Fin.castSucc j : Fin N).val < 2 * k := hj_lt
        rw [Matrix.mul_apply]
        have hrow :
            (∑ x : Fin N, (Pᵀ) (Fin.castSucc j) x * (signSkewMatrix N * P) x p1) =
              signSkewMatrix N (Fin.castSucc j) p1 - signSkewMatrix N p0 p1 +
                signSkewMatrix N p1 p1 := by
          simp_rw [Matrix.transpose_apply, hmul_p1, hP_col_lt _ hcol]
          simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow]
        have h1 : (Fin.castSucc j : Fin N) < p1 := Fin.mk_lt_mk.mpr (by dsimp [p1]; omega)
        have h2 : p0 < p1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self (2 * k))
        simp [signSkewMatrix, h1, h2]
    have hB_top (a b : Fin (2 * k)) :
        B (Fin.castSucc (Fin.succAbove (Fin.last (2 * k)) a))
            (Fin.castSucc (Fin.succAbove (Fin.last (2 * k)) b)) =
          signSkewMatrix (2 * k) a b := by
      have ha_eq :
          Fin.castSucc (Fin.succAbove (Fin.last (2 * k)) a) = Fin.castSucc (Fin.castSucc a) :=
        congrArg Fin.castSucc (Fin.succAbove_last_apply a)
      have hb_eq :
          Fin.castSucc (Fin.succAbove (Fin.last (2 * k)) b) = Fin.castSucc (Fin.castSucc b) :=
        congrArg Fin.castSucc (Fin.succAbove_last_apply b)
      rw [ha_eq, hb_eq]
      let a' : Fin N := Fin.castSucc (Fin.castSucc a)
      let b' : Fin N := Fin.castSucc (Fin.castSucc b)
      have ha_lt : a'.val < 2 * k := a.isLt
      have hb_lt : b'.val < 2 * k := b.isLt
      have ha_p0 : a' < p0 := ha_lt
      have ha_p1 : a' < p1 := Nat.lt_succ_of_lt ha_lt
      have hb_p0 : b' < p0 := hb_lt
      have hb_p1 : b' < p1 := Nat.lt_succ_of_lt hb_lt
      have hMp (x : Fin N) :
          (signSkewMatrix N * P) x b' =
            signSkewMatrix N x b' - signSkewMatrix N x p0 + signSkewMatrix N x p1 := by
        simp only [Matrix.mul_apply, hP_col_lt b' hb_lt, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      have hcol_p0 : (signSkewMatrix N * P) p0 b' = 0 := by
        rw [hMp]
        have h1 : b' < p0 := hb_p0
        have h2 : ¬ p0 < b' := not_lt.mpr h1.le
        have h3 : p0 < p1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self (2 * k))
        simp [signSkewMatrix, h1, h2, h3]
      have hcol_p1 : (signSkewMatrix N * P) p1 b' = 0 := by
        rw [hMp]
        have h1 : b' < p1 := hb_p1
        have h2 : ¬ p1 < b' := not_lt.mpr h1.le
        have h3 : p0 < p1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self (2 * k))
        have h4 : ¬ p1 < p0 := not_lt.mpr h3.le
        simp [signSkewMatrix, h1, h2, h3, h4]
      dsimp only [B]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hrow :
          (∑ x : Fin N, Pᵀ a' x * (signSkewMatrix N * P) x b') =
            (signSkewMatrix N * P) a' b' - (signSkewMatrix N * P) p0 b' +
              (signSkewMatrix N * P) p1 b' := by
        simp_rw [Matrix.transpose_apply, hP_col_lt a' ha_lt]
        simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hrow, hcol_p0, hcol_p1, sub_zero, add_zero, hMp]
      have h_eq : signSkewMatrix N a' b' = signSkewMatrix (2 * k) a b := by
        simp only [signSkewMatrix, Matrix.of_apply, a', b', Fin.castSucc_lt_castSucc_iff]
      rw [h_eq]
      simp [signSkewMatrix, ha_p0, ha_p1]
    have hpf_B : pfaffian B = -pfaffian (signSkewMatrix (2 * k)) := by
      rw [pfaffian_laplace_last hB_skew, Finset.sum_eq_single (Fin.last (2 * k))]
      · rw [hB_last (Fin.last (2 * k))]
        simp only [Fin.val_last, ↓reduceIte]
        have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
        have hsub :
            B.submatrix (Fin.castSucc ∘ Fin.succAbove (Fin.last (2 * k)))
                (Fin.castSucc ∘ Fin.succAbove (Fin.last (2 * k))) =
              signSkewMatrix (2 * k) := by
          ext a b; exact hB_top a b
        rw [heven, hsub]
        ring
      · intro j _ hj
        have hj_ne : j.val ≠ 2 * k := fun h ↦ hj (Fin.ext h)
        rw [hB_last j]
        simp only [hj_ne, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpf_congr : pfaffian B = pfaffian (signSkewMatrix N) := by
      dsimp only [B]
      rw [pfaffian_congr, hP_det, one_mul]
    rw [← hpf_congr, hpf_B, ih, pow_succ]
    ring

private lemma sum_neg_one_pow_fin_odd (k : ℕ) :
    ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ j.val = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_succ, pow_mul]
    norm_num

private lemma tendsto_orderedBox_det_laguerre (m : ℕ) :
    Tendsto (fun R : ℕ ↦
      ∫ x in simplexOrderedBox m 0 (R : ℝ),
        (Matrix.of fun i j : Fin m ↦ laguerreDerivFun i.val (x j)).det)
      atTop (𝓝 ((-1 : ℝ) ^ (m / 2))) := by
  have hint_deriv (k R : ℕ) :
      IntegrableOn (laguerreDerivFun k) (Set.Ioo 0 (R : ℝ)) volume := by
    have hcont : Continuous (laguerreDerivFun k) :=
      (scaledLaguerreDiffPoly k).continuous.mul (Real.continuous_exp.comp continuous_neg)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hskew_tendsto (i j : Fin m) :
      Tendsto (fun R : ℕ ↦
        simplexSkewMatrix (fun a : Fin m ↦ laguerreDerivFun a.val) 0 (R : ℝ) i j)
        atTop (𝓝 (signSkewMatrix m i j)) := by
    have ht_nat : Tendsto (fun R : ℕ ↦ (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hij' : i.val < j.val := hij
      have hlim : Tendsto (fun R : ℕ ↦
          simplexSkewEntry (laguerreDerivFun i.val) (laguerreDerivFun j.val) 0 (R : ℝ))
          atTop (𝓝 (-1)) := (tendsto_simplexSkewEntry_laguerre_lt hij').comp ht_nat
      simpa [signSkewMatrix, hij] using hlim
    · simp only [simplexSkewMatrix_apply, simplexSkewEntry_self, signSkewMatrix, Matrix.of_apply,
        lt_self_iff_false, ↓reduceIte]
      exact tendsto_const_nhds
    · have hji' : j.val < i.val := hji
      have hlim := ((tendsto_simplexSkewEntry_laguerre_lt hji').comp ht_nat).neg
      simp only [neg_neg] at hlim
      have hnot : ¬ i < j := not_lt.mpr hji.le
      have hrew :
          (fun R : ℕ ↦
            simplexSkewMatrix (fun a : Fin m ↦ laguerreDerivFun a.val) 0 (R : ℝ) i j) =
          fun R : ℕ ↦ -simplexSkewEntry (laguerreDerivFun j.val) (laguerreDerivFun i.val) 0
            (R : ℝ) := by
        funext R
        rw [simplexSkewMatrix_apply, simplexSkewEntry_swap]
      rw [hrew]
      simpa [signSkewMatrix, hji, hnot] using hlim
  have hpf_tendsto : ∀ (n : ℕ) (e : Fin (2 * n) ↪o Fin m),
      Tendsto (fun R : ℕ ↦
        pfaffian ((simplexSkewMatrix (fun a : Fin m ↦ laguerreDerivFun a.val) 0 (R : ℝ)).submatrix
          e e))
        atTop (𝓝 ((-1 : ℝ) ^ n)) := by
    intro n e
    have hsub_eq : pfaffian ((signSkewMatrix m).submatrix e e) = (-1 : ℝ) ^ n := by
      rw [signSkewMatrix_submatrix_succAbove e.strictMono, pfaffian_signSkewMatrix n]
    rw [← hsub_eq]
    simp only [pfaffian_def]
    refine (tendsto_finset_sum_seq Finset.univ _ _ fun σ _ ↦ ?_).const_mul _
    refine (tendsto_finsetProd Finset.univ fun r _ ↦ ?_).const_mul _
    exact hskew_tendsto (e (σ ⟨2 * r.val, by omega⟩)) (e (σ ⟨2 * r.val + 1, by omega⟩))
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hev : ∀ R : ℕ,
        (∫ x in simplexOrderedBox (2 * k) 0 (R : ℝ),
          (Matrix.of fun i j : Fin (2 * k) ↦ laguerreDerivFun i.val (x j)).det) =
          pfaffian (simplexSkewMatrix (fun a : Fin (2 * k) ↦ laguerreDerivFun a.val) 0 (R : ℝ)) :=
      fun R ↦ integral_simplexOrderedBox_det_even k fun i ↦ hint_deriv i.val R
    simp_rw [hev]
    have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by omega)
    rw [hdiv]
    have hid := hpf_tendsto k (OrderEmbedding.id (α := Fin (2 * k)))
    simpa [Matrix.submatrix_id_id] using hid
  · have hodd : ∀ R : ℕ,
        (∫ x in simplexOrderedBox (2 * k + 1) 0 (R : ℝ),
          (Matrix.of fun i j : Fin (2 * k + 1) ↦ laguerreDerivFun i.val (x j)).det) =
          ∑ j : Fin (2 * k + 1),
            (-1 : ℝ) ^ j.val * (∫ t in Set.Ioo (0 : ℝ) (R : ℝ), laguerreDerivFun j.val t) *
              pfaffian ((simplexSkewMatrix
                (fun a : Fin (2 * k + 1) ↦ laguerreDerivFun a.val) 0 (R : ℝ)).submatrix
                (Fin.succAbove j) (Fin.succAbove j)) :=
      fun R ↦ integral_simplexOrderedBox_det_odd k fun i ↦ hint_deriv i.val R
    simp_rw [hodd]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hlim_sum :
        (-1 : ℝ) ^ k = ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ k := by
      rw [← Finset.sum_mul, sum_neg_one_pow_fin_odd k, one_mul]
    rw [hlim_sum]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ ?_
    have hint_lim : Tendsto (fun R : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) (R : ℝ), laguerreDerivFun j.val t)
        atTop (𝓝 1) := by
      have heq (R : ℕ) :
          (∫ t in Set.Ioo (0 : ℝ) (R : ℝ), laguerreDerivFun j.val t) =
            1 - laguerreWeightFun j.val (R : ℝ) := by
        rw [← intervalIntegral_laguerreDerivFun j.val (R : ℝ),
          intervalIntegral.integral_of_le (Nat.cast_nonneg R),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [heq]
      have hzero := (tendsto_laguerreWeightFun_atTop j.val).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hzero
    have hpf_lim :
        Tendsto (fun R : ℕ ↦
          pfaffian ((simplexSkewMatrix
            (fun a : Fin (2 * k + 1) ↦ laguerreDerivFun a.val) 0 (R : ℝ)).submatrix
            (Fin.succAbove j) (Fin.succAbove j)))
          atTop (𝓝 ((-1 : ℝ) ^ k)) :=
      hpf_tendsto k (Fin.succAboveOrderEmb j)
    have hprod := (hint_lim.const_mul ((-1 : ℝ) ^ j.val)).mul hpf_lim
    simpa only [mul_one] using hprod

/-! ### Main Ordered-Chamber Vandermonde Integral and Gamma Duplication Identity -/

private lemma integrableOn_dom_pow_exp (m : ℕ) :
    IntegrableOn (fun s : Fin m → ℝ ↦ ∏ j : Fin m, (s j) ^ j.val * Real.exp (-(s j)))
      (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) volume := by
  have hpi :
      (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) =
        Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0
  rw [IntegrableOn, hpi]
  exact Integrable.fintype_prod fun j : Fin m ↦ by
    simpa [IntegrableOn, neg_one_mul] using
      Real.integrableOn_pow_mul_exp_neg_mul zero_lt_one j.val

private lemma sum_fin_val_eq_tri (m : ℕ) :
    ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i), Finset.sum_range_id]

private lemma neg_one_pow_tri_mul_half (m : ℕ) :
    (-1 : ℝ) ^ (m * (m - 1) / 2) * (-1 : ℝ) ^ (m / 2) = 1 := by
  rw [← pow_add]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => norm_num
    | succ n =>
      have hpar : (2 * (n + 1)) * ((2 * (n + 1)) - 1) / 2 + (2 * (n + 1)) / 2 =
          2 * ((n + 1) * (n + 1)) := by
        have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [h1, show 2 * (n + 1) * (2 * n + 1) = 2 * ((n + 1) * (2 * n + 1)) by ring,
          Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
        ring
      rw [hpar, pow_mul]
      norm_num
  · have hpar : (2 * k + 1) * (2 * k + 1 - 1) / 2 + (2 * k + 1) / 2 = 2 * (k * (k + 1)) := by
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      have h2 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, h3, Nat.mul_div_right _ (by omega)]
      ring
    rw [hpar, pow_mul]
    norm_num

/-- **Ordered-Simplex Vandermonde Exponential Integral**: for every `m : ℕ`,
`∫_{0 < s₀ < ⋯ < s_{m-1}} ∏_{i < j} (s_j - s_i) ∏_j exp (-s_j) ds = 2^{-m(m-1)/2} ∏_{j < m} j!`. -/
theorem integral_orderedSimplex_vandermonde_exp (m : ℕ) :
    ∫ s in {s : Fin m → ℝ | StrictMono s ∧ ∀ i : Fin m, 0 < s i},
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) *
        (∏ j : Fin m, Real.exp (-(s j))) =
      ((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ * ∏ j : Fin m, (Nat.factorial j.val : ℝ) := by
  let S : Set (Fin m → ℝ) := {s : Fin m → ℝ | StrictMono s ∧ ∀ i : Fin m, 0 < s i}
  let P : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)
  let Φ : (Fin m → ℝ) → ℝ := fun s ↦
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) * (∏ j : Fin m, Real.exp (-(s j)))
  let bound : (Fin m → ℝ) → ℝ := fun s ↦ ∏ j : Fin m, (s j) ^ j.val * Real.exp (-(s j))
  have hS_meas : MeasurableSet S := by
    have heq : S =
        (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {s : Fin m → ℝ | s a < s b}) ∩ P := by
      ext s
      simp [S, P, StrictMono]
    rw [heq]
    exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a)
        (measurable_pi_apply b)).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  have hΦ_meas : Measurable Φ :=
    (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      (measurable_pi_apply j).sub (measurable_pi_apply i)).mul
      (Finset.measurable_prod _ fun j _ ↦ Real.measurable_exp.comp (measurable_pi_apply j).neg)
  have hS_sub_P : S ⊆ P := fun s hs i _ ↦ hs.2 i
  have hΦ_nonneg : ∀ s ∈ S, 0 ≤ Φ s := fun s hs ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
      (sub_pos.mpr (hs.1 (Finset.mem_Ioi.mp hj))).le)
      (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
  have hΦ_le_bound : ∀ s ∈ S, Φ s ≤ bound s := by
    intro s hs
    have hvand_le :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) ≤ ∏ j : Fin m, (s j) ^ j.val := by
      have hswap :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) =
            ∏ j : Fin m, ∏ i ∈ Finset.Iio j, (s j - s i) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
            Finset.mem_Iio] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact Sigma.ext (eq_of_heq (Sigma.mk.inj h).2) (heq_of_eq (Sigma.mk.inj h).1)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio,
            Finset.mem_Ioi] at hq ⊢
          exact ⟨⟨q.2, q.1⟩, hq, rfl⟩
      rw [hswap]
      refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun i hi ↦
        (sub_pos.mpr (hs.1 (Finset.mem_Iio.mp hi))).le) fun j _ ↦ ?_
      have hcard : (Finset.Iio j).card = j.val := Fin.card_Iio j
      calc (∏ i ∈ Finset.Iio j, (s j - s i))
          ≤ ∏ _i ∈ Finset.Iio j, s j :=
            Finset.prod_le_prod₀ (fun i hi ↦ (sub_pos.mpr (hs.1 (Finset.mem_Iio.mp hi))).le)
              fun i _ ↦ sub_le_self _ (hs.2 i).le
        _ = (s j) ^ j.val := by rw [Finset.prod_const, hcard]
    have hexp_nn : 0 ≤ ∏ j : Fin m, Real.exp (-(s j)) :=
      Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
    have hbound_eq : bound s = (∏ j : Fin m, (s j) ^ j.val) * (∏ j : Fin m, Real.exp (-(s j))) := by
      simp only [bound, Finset.prod_mul_distrib]
    rw [hbound_eq]
    exact mul_le_mul_of_nonneg_right hvand_le hexp_nn
  have hbound_int : Integrable bound (volume.restrict S) :=
    (integrableOn_dom_pow_exp m).mono_set hS_sub_P
  let F : ℕ → (Fin m → ℝ) → ℝ := fun R s ↦ (simplexOrderedBox m 0 (R : ℝ)).indicator Φ s
  have hF_meas (R : ℕ) : AEStronglyMeasurable (F R) (volume.restrict S) :=
    (hΦ_meas.indicator (measurableSet_simplexOrderedBox m 0 (R : ℝ))).aestronglyMeasurable
  have hF_bound (R : ℕ) : ∀ᵐ s ∂(volume.restrict S), ‖F R s‖ ≤ bound s := by
    refine ae_restrict_of_forall_mem hS_meas fun s hs ↦ ?_
    dsimp only [F]
    by_cases hR : s ∈ simplexOrderedBox m 0 (R : ℝ)
    · rw [Set.indicator_of_mem hR, Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg s hs)]
      exact hΦ_le_bound s hs
    · rw [Set.indicator_of_notMem hR, norm_zero]
      exact Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (hs.2 j).le _) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ s ∂(volume.restrict S), Tendsto (fun R : ℕ ↦ F R s) atTop (𝓝 (Φ s)) := by
    refine ae_restrict_of_forall_mem hS_meas fun s hs ↦ ?_
    have hev : ∀ᶠ R : ℕ in atTop, F R s = Φ s := by
      by_cases hm0 : m = 0
      · subst hm0
        refine Eventually.of_forall fun R ↦ ?_
        have hmem : s ∈ simplexOrderedBox 0 0 (R : ℝ) :=
          mem_simplexOrderedBox.mpr ⟨fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩
        exact Set.indicator_of_mem hmem Φ
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (s last)
        filter_upwards [eventually_ge_atTop N] with R hNR
        have hmem : s ∈ simplexOrderedBox m 0 (R : ℝ) := by
          refine mem_simplexOrderedBox.mpr ⟨hs.1, fun i ↦ ⟨hs.2 i, ?_⟩⟩
          have hle : s i ≤ s last := hs.1.monotone (Nat.le_pred_of_lt i.isLt)
          exact hle.trans_lt (hN.trans_le (Nat.cast_le.mpr hNR))
        exact Set.indicator_of_mem hmem Φ
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_bound hF_lim
  have hF_int_eq (R : ℕ) :
      (∫ s in S, F R s ∂volume) = ∫ s in simplexOrderedBox m 0 (R : ℝ), Φ s ∂volume := by
    have hsub : simplexOrderedBox m 0 (R : ℝ) ⊆ S := fun s hs ↦
      ⟨(mem_simplexOrderedBox.mp hs).1, fun i ↦ ((mem_simplexOrderedBox.mp hs).2 i).1⟩
    rw [← MeasureTheory.integral_indicator hS_meas]
    have hind : S.indicator (F R) = (simplexOrderedBox m 0 (R : ℝ)).indicator Φ := by
      ext s
      by_cases hs : s ∈ simplexOrderedBox m 0 (R : ℝ)
      · rw [Set.indicator_of_mem (hsub hs), show F R s = Φ s from Set.indicator_of_mem hs Φ,
          Set.indicator_of_mem hs]
      · by_cases hsS : s ∈ S
        · rw [Set.indicator_of_mem hsS, show F R s = 0 from Set.indicator_of_notMem hs Φ,
            Set.indicator_of_notMem hs]
        · rw [Set.indicator_of_notMem hsS, Set.indicator_of_notMem hs]
    rw [hind, MeasureTheory.integral_indicator (measurableSet_simplexOrderedBox m 0 (R : ℝ))]
  simp_rw [hF_int_eq] at hdom
  let C : ℝ := ∏ i : Fin m, (-2 : ℝ) ^ i.val / (Nat.factorial i.val : ℝ)
  have hC_ne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val))
  have hbox_eq (R : ℕ) :
      (∫ s in simplexOrderedBox m 0 (R : ℝ), Φ s ∂volume) =
        C⁻¹ * ∫ s in simplexOrderedBox m 0 (R : ℝ),
          (Matrix.of fun i j : Fin m ↦ laguerreDerivFun i.val (s j)).det ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexOrderedBox m 0 (R : ℝ)) fun s _ ↦ ?_
    rw [det_laguerreDerivFun_matrix m s]
    dsimp only [Φ, C]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
  have hlim_box :
      Tendsto (fun R : ℕ ↦ ∫ s in simplexOrderedBox m 0 (R : ℝ), Φ s ∂volume)
        atTop (𝓝 (C⁻¹ * (-1 : ℝ) ^ (m / 2))) := by
    simp_rw [hbox_eq]
    exact (tendsto_orderedBox_det_laguerre m).const_mul C⁻¹
  have heval := tendsto_nhds_unique hdom hlim_box
  rw [heval]
  have hC_inv :
      C⁻¹ = (-1 : ℝ) ^ (m * (m - 1) / 2) * ((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ *
        ∏ j : Fin m, (Nat.factorial j.val : ℝ) := by
    have hC_eq : C =
        (-1 : ℝ) ^ (m * (m - 1) / 2) * (2 : ℝ) ^ (m * (m - 1) / 2) /
          ∏ j : Fin m, (Nat.factorial j.val : ℝ) := by
      dsimp only [C]
      rw [Finset.prod_div_distrib]
      have hnum : (∏ i : Fin m, (-2 : ℝ) ^ i.val) =
          (-1 : ℝ) ^ (m * (m - 1) / 2) * (2 : ℝ) ^ (m * (m - 1) / 2) := by
        have h1 : (fun i : Fin m ↦ (-2 : ℝ) ^ i.val) =
            fun i : Fin m ↦ (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val := funext fun i ↦ by
          rw [← mul_pow, neg_one_mul]
        rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          sum_fin_val_eq_tri]
      rw [hnum]
    rw [hC_eq, inv_div]
    have hsq : (-1 : ℝ) ^ (m * (m - 1) / 2) * (-1 : ℝ) ^ (m * (m - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpow_inv : ((-1 : ℝ) ^ (m * (m - 1) / 2))⁻¹ = (-1 : ℝ) ^ (m * (m - 1) / 2) :=
      (eq_inv_of_mul_eq_one_left hsq).symm
    rw [div_eq_mul_inv, mul_inv_rev, hpow_inv]
    ring
  rw [hC_inv]
  calc ((-1 : ℝ) ^ (m * (m - 1) / 2) * ((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ *
          ∏ j : Fin m, (Nat.factorial j.val : ℝ)) * (-1 : ℝ) ^ (m / 2)
      = ((-1 : ℝ) ^ (m * (m - 1) / 2) * (-1 : ℝ) ^ (m / 2)) *
          (((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ * ∏ j : Fin m, (Nat.factorial j.val : ℝ)) := by ring
    _ = ((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ * ∏ j : Fin m, (Nat.factorial j.val : ℝ) := by
        rw [neg_one_pow_tri_mul_half m, one_mul]

/-- Scaled `ℝ≥0∞` ordered-chamber Vandermonde integral over
`{x : Fin m → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}` with exponential weight `exp (-x_i / 2)`, equal to
`ENNReal.ofReal (2 ^ m * ∏_{j < m} j!)`. -/
theorem lintegral_orderedAntiSimplex_vandermonde_exp_half (m : ℕ) :
    ∫⁻ x in {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i},
      ENNReal.ofReal ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        (∏ i : Fin m, Real.exp (-(x i) / 2))) ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ m * ∏ j : Fin m, (Nat.factorial j.val : ℝ)) := by
  let S : Set (Fin m → ℝ) := {s : Fin m → ℝ | StrictMono s ∧ ∀ i : Fin m, 0 < s i}
  let C : Set (Fin m → ℝ) := {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}
  let Φ : (Fin m → ℝ) → ℝ := fun s ↦
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) * (∏ j : Fin m, Real.exp (-(s j)))
  let Ψ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      (∏ i : Fin m, Real.exp (-(x i) / 2)))
  have hS_meas : MeasurableSet S := by
    have heq : S =
        (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {s : Fin m → ℝ | s a < s b}) ∩
          Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ) := by
      ext s; simp [S, StrictMono]
    rw [heq]
    exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a)
        (measurable_pi_apply b)).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  have hC_meas : MeasurableSet C := by
    have heq : C =
        (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {x : Fin m → ℝ | x b < x a}) ∩
          Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ) := by
      ext x; simp [C, StrictAnti]
    rw [heq]
    exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply b)
        (measurable_pi_apply a)).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  have hΦ_int : Integrable Φ (volume.restrict S) := by
    have hP : IntegrableOn (fun s : Fin m → ℝ ↦ ∏ j : Fin m, (s j) ^ j.val * Real.exp (-(s j)))
        S volume :=
      (integrableOn_dom_pow_exp m).mono_set fun _ hs _ _ ↦ hs.2 _
    have hΦ_meas : Measurable Φ :=
      (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        (measurable_pi_apply j).sub (measurable_pi_apply i)).mul
        (Finset.measurable_prod _ fun j _ ↦ Real.measurable_exp.comp (measurable_pi_apply j).neg)
    refine hP.mono' hΦ_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hS_meas fun s hs ↦ ?_
    have hnn : 0 ≤ Φ s := mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
        (sub_pos.mpr (hs.1 (Finset.mem_Ioi.mp hj))).le)
      (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hvand_le :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) ≤ ∏ j : Fin m, (s j) ^ j.val := by
      have hswap :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i)) =
            ∏ j : Fin m, ∏ i ∈ Finset.Iio j, (s j - s i) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
            Finset.mem_Iio] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact Sigma.ext (eq_of_heq (Sigma.mk.inj h).2) (heq_of_eq (Sigma.mk.inj h).1)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio,
            Finset.mem_Ioi] at hq ⊢
          exact ⟨⟨q.2, q.1⟩, hq, rfl⟩
      rw [hswap]
      refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun i hi ↦
        (sub_pos.mpr (hs.1 (Finset.mem_Iio.mp hi))).le) fun j _ ↦ ?_
      calc (∏ i ∈ Finset.Iio j, (s j - s i))
          ≤ ∏ _i ∈ Finset.Iio j, s j :=
            Finset.prod_le_prod₀ (fun i hi ↦ (sub_pos.mpr (hs.1 (Finset.mem_Iio.mp hi))).le)
              fun i _ ↦ sub_le_self _ (hs.2 i).le
        _ = (s j) ^ j.val := by rw [Finset.prod_const, Fin.card_Iio]
    have hprod_eq : (∏ j : Fin m, (s j) ^ j.val * Real.exp (-(s j))) =
        (∏ j : Fin m, (s j) ^ j.val) * (∏ j : Fin m, Real.exp (-(s j))) :=
      Finset.prod_mul_distrib
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hvand_le (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
  have hΦ_lint :
      ∫⁻ s in S, ENNReal.ofReal (Φ s) ∂volume =
        ENNReal.ofReal
          (((2 : ℝ) ^ (m * (m - 1) / 2))⁻¹ * ∏ j : Fin m, (Nat.factorial j.val : ℝ)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hΦ_int
      (ae_restrict_of_forall_mem hS_meas fun s hs ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
          (sub_pos.mpr (hs.1 (Finset.mem_Ioi.mp hj))).le)
        (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)),
      integral_orderedSimplex_vandermonde_exp m]
  let revE : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm
  have hmp_rev : MeasurePreserving revE volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm
  have hrev_app (s : Fin m → ℝ) (i : Fin m) : revE s i = s i.rev := by
    change Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm s i = s i.rev
    simp [Equiv.piCongrLeft, Fin.revPerm]
  let scaleE : (Fin m → ℝ) → (Fin m → ℝ) := fun s ↦ (2 : ℝ) • s
  have hmap_scale :
      Measure.map scaleE (volume : Measure (Fin m → ℝ)) =
        ENNReal.ofReal ((2 : ℝ) ^ m)⁻¹ • volume := by
    have hsmul := MeasureTheory.Measure.map_addHaar_smul
      (μ := (volume : Measure (Fin m → ℝ))) (r := (2 : ℝ)) (by norm_num)
    have hfinrank : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
    rw [hfinrank, abs_of_pos (inv_pos.mpr (pow_pos two_pos m))] at hsmul
    exact hsmul
  have hΨ_meas : Measurable Ψ :=
    ENNReal.measurable_ofReal.comp
      ((Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        (measurable_pi_apply i).sub (measurable_pi_apply j)).mul
        (Finset.measurable_prod _ fun i _ ↦
          Real.measurable_exp.comp ((measurable_pi_apply i).neg.div_const 2)))
  have hscale_meas : Measurable scaleE := continuous_const_smul (2 : ℝ) |>.measurable
  have hpre_scale : scaleE ⁻¹' (revE ⁻¹' C) = S := by
    ext s
    simp only [Set.mem_preimage, C, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hpos⟩
      refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
      · have hlt := ha (Fin.rev_lt_rev.mpr hab)
        simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul, Fin.rev_rev] at hlt
        linarith
      · have hp := hpos i.rev
        simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul, Fin.rev_rev] at hp
        linarith
    · rintro ⟨hm, hpos⟩
      refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
      · simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul]
        exact mul_lt_mul_of_pos_left (hm (Fin.rev_lt_rev.mpr hab)) zero_lt_two
      · simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul]
        exact mul_pos two_pos (hpos i.rev)
  have hC_int :
      ∫⁻ x in C, Ψ x ∂volume =
        ENNReal.ofReal ((2 : ℝ) ^ m) * ∫⁻ s in S, Ψ (revE (scaleE s)) ∂volume := by
    rw [← MeasureTheory.lintegral_indicator hC_meas, ← hmp_rev.lintegral_comp
      (hΨ_meas.indicator hC_meas)]
    have hind_rev : (fun y : Fin m → ℝ ↦ C.indicator Ψ (revE y)) =
        (revE ⁻¹' C).indicator (Ψ ∘ ⇑revE) := by
      ext y; by_cases hy : revE y ∈ C <;> simp [hy]
    rw [hind_rev]
    have hmap_int := MeasureTheory.lintegral_map (μ := (volume : Measure (Fin m → ℝ)))
      ((hΨ_meas.comp revE.measurable).indicator ((hC_meas.preimage revE.measurable))) hscale_meas
    rw [hmap_scale, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at hmap_int
    have hind_sc : (fun s : Fin m → ℝ ↦ (revE ⁻¹' C).indicator (Ψ ∘ ⇑revE) (scaleE s)) =
        S.indicator (fun s ↦ Ψ (revE (scaleE s))) := by
      ext s
      rw [← hpre_scale]
      by_cases hs : scaleE s ∈ revE ⁻¹' C <;> simp [hs]
    rw [hind_sc, MeasureTheory.lintegral_indicator hS_meas] at hmap_int
    calc ∫⁻ y : Fin m → ℝ, (revE ⁻¹' C).indicator (Ψ ∘ ⇑revE) y ∂volume
        = ENNReal.ofReal ((2 : ℝ) ^ m) *
            (ENNReal.ofReal ((2 : ℝ) ^ m)⁻¹ *
              ∫⁻ y : Fin m → ℝ, (revE ⁻¹' C).indicator (Ψ ∘ ⇑revE) y ∂volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ m) * ∫⁻ s in S, Ψ (revE (scaleE s)) ∂volume := by
          rw [← hmap_int]
  have hcomp_val (s : Fin m → ℝ) :
      Ψ (revE (scaleE s)) =
        ENNReal.ofReal ((2 : ℝ) ^ (m * (m - 1) / 2)) * ENNReal.ofReal (Φ s) := by
    have hvand :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (revE (scaleE s) i - revE (scaleE s) j)) =
          (2 : ℝ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s j - s i) := by
      have hterm :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (revE (scaleE s) i - revE (scaleE s) j)) =
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((2 : ℝ) * (s i.rev - s j.rev)) := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul]
        ring
      have h2prod :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((2 : ℝ) * (s i.rev - s j.rev))) =
            (∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) *
              (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s i.rev - s j.rev)) := by
        simp_rw [Finset.prod_mul_distrib]
      have hconst_card :
          (∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) = (2 : ℝ) ^ (m * (m - 1) / 2) := by
        rw [Finset.prod_sigma', Finset.prod_const]
        congr 1
        have hcard :
            (Finset.univ.sigma (fun i : Fin m ↦ Finset.Ioi i)).card = m * (m - 1) / 2 := by
          rw [Finset.card_sigma]
          simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range (fun i ↦ m - 1 - i)]
          clear hterm h2prod
          induction m with
          | zero => simp
          | succ n ih =>
            rw [Nat.add_sub_cancel]
            have hsum_eq :
                (∑ i ∈ Finset.range (n + 1), (n - i)) = ∑ j ∈ Finset.range (n + 1), j := by
              rw [← Finset.sum_range_reflect (fun j ↦ j) (n + 1)]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            rw [hsum_eq, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
        rw [hcard]
      have hreidx :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (s i.rev - s j.rev)) =
            ∏ a : Fin m, ∏ b ∈ Finset.Ioi a, (s b - s a) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hp ⊢
          exact Fin.rev_lt_rev.mpr hp
        · intro p₁ _ p₂ _ h
          have h1 : p₁.2.rev = p₂.2.rev := congrArg Sigma.fst h
          have h2 : p₁.1.rev = p₂.1.rev := eq_of_heq (Sigma.mk.inj h).2
          exact Sigma.ext (Fin.rev_inj.mp h2) (heq_of_eq (Fin.rev_inj.mp h1))
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hq ⊢
          exact ⟨⟨q.2.rev, q.1.rev⟩, Fin.rev_lt_rev.mpr hq, by simp⟩
      rw [hterm, h2prod, hconst_card, hreidx]
    have hexp :
        (∏ i : Fin m, Real.exp (-(revE (scaleE s) i) / 2)) =
          ∏ j : Fin m, Real.exp (-(s j)) := by
      have hstep :
          (∏ i : Fin m, Real.exp (-(revE (scaleE s) i) / 2)) =
            ∏ i : Fin m, Real.exp (-(s i.rev)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [hrev_app, scaleE, Pi.smul_apply, smul_eq_mul]
        congr 1; ring
      rw [hstep]
      exact Equiv.prod_comp Fin.revPerm (fun j : Fin m ↦ Real.exp (-(s j)))
    dsimp only [Ψ, Φ]
    rw [hvand, hexp, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  have hS_lint :
      ∫⁻ s in S, Ψ (revE (scaleE s)) ∂volume =
        ENNReal.ofReal ((2 : ℝ) ^ (m * (m - 1) / 2)) * ∫⁻ s in S, ENNReal.ofReal (Φ s) ∂volume := by
    simp_rw [hcomp_val]
    exact MeasureTheory.lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      ((Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        (measurable_pi_apply j).sub (measurable_pi_apply i)).mul
        (Finset.measurable_prod _ fun j _ ↦ Real.measurable_exp.comp (measurable_pi_apply j).neg)))
  rw [hC_int, hS_lint, hΦ_lint, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2ne : (2 : ℝ) ^ (m * (m - 1) / 2) ≠ 0 := by positivity
  field_simp [h2ne]

/-- **Gauss--Legendre Duplication Identity for the Symmetric Spectral Constant**: for every `m : ℕ`,
`(π ^ (m^2 / 2) / Γ_m(m / 2)) * (2 ^ m * ∏_{j < m} j!) = 2^(m(m+1)/2) * Γ_m((m + 1) / 2)`. -/
theorem symmetricEigenvalueNormConst_mul_chamberIntegral (m : ℕ) :
    (Real.pi ^ (((m : ℝ) ^ 2) / 2) / TauCeti.multivariateGamma m ((m : ℝ) / 2)) *
        ((2 : ℝ) ^ m * ∏ j : Fin m, (Nat.factorial j.val : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2)) *
        TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) := by
  have hG_pos : 0 < TauCeti.multivariateGamma m ((m : ℝ) / 2) :=
    TauCeti.multivariateGamma_pos (by linarith)
  rw [div_mul_eq_mul_div, div_eq_iff hG_pos.ne']
  clear hG_pos
  induction m with
  | zero => simp [TauCeti.multivariateGamma_zero]
  | succ m ih =>
    have hsplit1 :
        TauCeti.multivariateGamma (m + 1) (((m + 1 : ℕ) : ℝ) / 2) =
          Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) *
            TauCeti.multivariateGamma m ((m : ℝ) / 2) := by
      rw [show m + 1 = 1 + m by ring, TauCeti.multivariateGamma_add,
        TauCeti.multivariateGamma_one]
      have h1 : Real.pi ^ (((1 : ℕ) : ℝ) * (m : ℝ) / 2) = Real.pi ^ ((m : ℝ) / 2) := by
        congr 1; push_cast; ring
      have h2 : (((1 + m : ℕ) : ℝ) / 2) = ((m : ℝ) + 1) / 2 := by push_cast; ring
      have h3 : ((m : ℝ) + 1) / 2 - ((1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 := by push_cast; ring
      rw [h1, h2, h3]
    have hsplit2 :
        TauCeti.multivariateGamma (m + 1) ((((m + 1 : ℕ) : ℝ) + 1) / 2) =
          Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((((m : ℝ) + 1) / 2) + 1 / 2) *
            TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) := by
      rw [show m + 1 = 1 + m by ring, TauCeti.multivariateGamma_add,
        TauCeti.multivariateGamma_one]
      have h1 : Real.pi ^ (((1 : ℕ) : ℝ) * (m : ℝ) / 2) = Real.pi ^ ((m : ℝ) / 2) := by
        congr 1; push_cast; ring
      have h2 : ((((1 + m : ℕ) : ℝ) + 1) / 2) = (((m : ℝ) + 1) / 2) + 1 / 2 := by push_cast; ring
      have h3 : (((m : ℝ) + 1) / 2 + 1 / 2) - ((1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 := by
        push_cast; ring
      rw [h1, h2, h3]
    have hdup :
        Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma ((((m : ℝ) + 1) / 2) + 1 / 2) =
          (Nat.factorial m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * Real.pi ^ ((1 : ℝ) / 2) := by
      rw [Real.Gamma_mul_Gamma_add_half (((m : ℝ) + 1) / 2), Real.sqrt_eq_rpow]
      have h1 : 2 * (((m : ℝ) + 1) / 2) = (m : ℝ) + 1 := by ring
      have h2 : 1 - ((m : ℝ) + 1) = -(m : ℝ) := by ring
      rw [h1, h2, Real.Gamma_nat_eq_factorial]
    have hpi_pow :
        Real.pi ^ ((((m + 1 : ℕ) : ℝ) ^ 2) / 2) =
          Real.pi ^ ((m : ℝ) ^ 2 / 2) * Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) *
            Real.pi ^ ((1 : ℝ) / 2) := by
      have hexp : (((m + 1 : ℕ) : ℝ) ^ 2) / 2 =
          ((m : ℝ) ^ 2 / 2 + (m : ℝ) / 2 + (m : ℝ) / 2 + (1 : ℝ) / 2) := by
        push_cast; ring
      rw [hexp, Real.rpow_add Real.pi_pos, Real.rpow_add Real.pi_pos, Real.rpow_add Real.pi_pos]
    have h2_pow :
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2)) * (2 : ℝ) ^ (-(m : ℝ)) =
          (2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2)) * 2 := by
      have hr : (2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2)) * 2 =
          (2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2) + 1) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
      rw [hr, ← Real.rpow_add two_pos]
      congr 1
      push_cast; ring
    have hprod_fact :
        (∏ j : Fin (m + 1), (Nat.factorial j.val : ℝ)) =
          (∏ j : Fin m, (Nat.factorial j.val : ℝ)) * (Nat.factorial m : ℝ) := by
      rw [Fin.prod_univ_castSucc]
      simp
    rw [hsplit2, hsplit1]
    have hcomm :
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2)) *
            (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((((m : ℝ) + 1) / 2) + 1 / 2) *
              TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2)) *
            (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) *
              TauCeti.multivariateGamma m ((m : ℝ) / 2)) =
          ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2)) *
              (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma ((((m : ℝ) + 1) / 2) + 1 / 2))) *
            (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2)) *
            (TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) *
              TauCeti.multivariateGamma m ((m : ℝ) / 2)) := by
      ring
    rw [hcomm, hdup]
    symm
    calc ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2)) *
            ((Nat.factorial m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * Real.pi ^ ((1 : ℝ) / 2))) *
          (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2)) *
          (TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) *
            TauCeti.multivariateGamma m ((m : ℝ) / 2))
        = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2)) * (2 : ℝ) ^ (-(m : ℝ)) *
            ((Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
              (Nat.factorial m : ℝ) *
              (TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) *
                TauCeti.multivariateGamma m ((m : ℝ) / 2))) := by ring
      _ = (2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2)) * 2 *
            ((Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
              (Nat.factorial m : ℝ) *
              (TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) *
                TauCeti.multivariateGamma m ((m : ℝ) / 2))) := by rw [h2_pow]
      _ = (2 * (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
            (Nat.factorial m : ℝ)) *
            ((2 : ℝ) ^ ((m : ℝ) * (((m : ℝ) + 1) / 2)) *
              TauCeti.multivariateGamma m (((m : ℝ) + 1) / 2) *
              TauCeti.multivariateGamma m ((m : ℝ) / 2)) := by ring
      _ = (2 * (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
            (Nat.factorial m : ℝ)) *
            (Real.pi ^ (((m : ℝ) ^ 2) / 2) * ((2 : ℝ) ^ m *
              ∏ j : Fin m, (Nat.factorial j.val : ℝ))) := by rw [← ih]
      _ = Real.pi ^ ((((m + 1 : ℕ) : ℝ) ^ 2) / 2) *
            ((2 : ℝ) ^ (m + 1) * ∏ j : Fin (m + 1), (Nat.factorial j.val : ℝ)) := by
          rw [hpi_pow, hprod_fact, pow_succ]
          ring

end ProbabilityTheory
