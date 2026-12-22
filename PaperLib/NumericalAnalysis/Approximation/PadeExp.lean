/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exponential Padé Approximants and the Fasi–Higham Positivity Conjecture

Algebraic and formal-power-series theory of the $[k/m]$ Padé approximants $p_{k,m}(z) / q_{k,m}(z)$
to $e^z$ at $0$, the reciprocal Taylor coefficients $c_n(k, m)$ of $q_{k,m}^{-1}(z)$, and the
canonical open-conjecture predicates for the Fasi–Higham positivity conjecture. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.NumericalAnalysis.Approximation.padeExpOmega`,
  `PaperLib.NumericalAnalysis.Approximation.padeExpKappa`: positive denominator coefficients
  $\omega_{k,m}(j)$ and $\kappa_{k,m} = m / (k + m)$, with `padeExpOmega_eq_prod`,
  `padeExpOmega_ratio`, and `mul_padeExpOmega_eq`.
* `PaperLib.NumericalAnalysis.Approximation.padeExpNum`,
  `PaperLib.NumericalAnalysis.Approximation.padeExpDenom`: Padé numerator $p_{k,m}$ and
  denominator $q_{k,m}$ in $\mathbb{Q}[X]$, with `padeExpDenom_comp_neg_X`,
  `derivative_padeExpNum`, `derivative_padeExpDenom`, `derivative_add_padeExpDenom`,
  `padeExpDenom_ode`, `coeff_padeExpDenom_mul_exp_sub_padeExpNum`, and
  `coeff_padeExpDenom_mul_exp_sub_padeExpNum_succ`.
* `PaperLib.NumericalAnalysis.Approximation.padeExpRecipSeries`,
  `PaperLib.NumericalAnalysis.Approximation.padeExpRecipCoeff`: formal reciprocal series
  $q_{k,m}^{-1} \in \mathbb{Q}\llbracket X \rrbracket$ and Taylor coefficients $c_n(k, m)$, with
  `padeExpRecipCoeff_succ`, `eq_padeExpRecipCoeff_of_recurrence`,
  `padeExpRecipCoeff_one_right`, `eq_padeExpRecipCoeff_of_hasSum_inv_aeval`,
  `analyticOnNhd_inv_aeval_padeExpDenom`, `hasSum_padeExpRecipCoeff_inv_aeval_of_ne_zero`,
  `summable_norm_padeExpRecipCoeff_of_ne_zero`, and
  `padeExpRecipCoeff_eq_factorial_inv_mul_iteratedDeriv`.
* `PaperLib.NumericalAnalysis.Approximation.HasPositivePadeExpRecipCoeffs`,
  `PaperLib.NumericalAnalysis.Approximation.FasiHighamPositivityConjecture`,
  `PaperLib.NumericalAnalysis.Approximation.DiagonalFasiHighamPositivityConjecture`: positivity
  predicates and witnesses.

## References

* G. A. Baker, Jr. and P. Graves-Morris, *Padé Approximants*, 2nd ed., Encyclopedia of Mathematics
  and its Applications **59**, Cambridge University Press, 1996, `doi:10.1017/cbo9780511530074`,
  ISBN 978-0-521-45007-2.
* M. Fasi and N. J. Higham, "An arbitrary precision scaling and squaring algorithm for the matrix
  exponential", *SIAM J. Matrix Anal. Appl.* **40**(4), 2019, 1233–1256,
  `doi:10.1137/18M1228876`.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`,
  ISBN 978-0-89871-646-7.
* Daniel O'Shea, Xiaoran Zhang, Shayan Mohammadian, Chongmin Song, *A high-order implicit time
  integration method for linear and nonlinear dynamics with efficient computation of
  accelerations*, arXiv:2409.13397 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Nat

namespace PaperLib.NumericalAnalysis.Approximation

/-! ### Positive denominator coefficients $\omega_{k,m}(j)$ and $\kappa_{k,m}$ -/

/-- The nonnegative coefficient $\omega_{k,m}(j) = \binom{m}{j} \frac{(k+m-j)!}{(k+m)!}$ for
$j \le m$ (and $0$ for $j > m$) appearing in the $[k/m]$ exponential Padé denominator $q_{k,m}$. -/
def padeExpOmega (k m j : ℕ) : ℚ :=
  if j ≤ m then (m.choose j : ℚ) * ((k + m - j)! : ℚ) / ((k + m)! : ℚ) else 0

theorem padeExpOmega_def (k m j : ℕ) : padeExpOmega k m j =
    if j ≤ m then (m.choose j : ℚ) * ((k + m - j)! : ℚ) / ((k + m)! : ℚ) else 0 := by rfl

@[simp, grind =] theorem padeExpOmega_zero (k m : ℕ) : padeExpOmega k m 0 = 1 := by
  simp [padeExpOmega, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))]

/-- Closed form $\omega_{k,m}(1) = m / (k + m)$ for all $k, m \in \mathbb{N}$. -/
theorem padeExpOmega_one (k m : ℕ) : padeExpOmega k m 1 = (m : ℚ) / (k + m) := by
  cases m with
  | zero => simp [padeExpOmega]
  | succ m =>
    have hfac : ((k + m)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkm : ((k : ℚ) + (m + 1 : ℕ)) ≠ 0 := by positivity
    rw [padeExpOmega, ite_eq_left (Nat.succ_le_succ (Nat.zero_le m)), Nat.choose_one_right,
      show k + (m + 1) - 1 = k + m by omega, show k + (m + 1) = (k + m) + 1 by omega,
      Nat.factorial_succ]
    push_cast; field_simp [hfac, hkm]; ring

/-- Vanishing of `padeExpOmega` beyond degree $m$. -/
theorem padeExpOmega_of_gt {k m j : ℕ} (hj : m < j) : padeExpOmega k m j = 0 := by
  rw [padeExpOmega, ite_eq_right (not_le_of_gt hj)]

/-- Strict positivity of $\omega_{k,m}(j)$ for $j \le m$. -/
theorem padeExpOmega_pos {k m j : ℕ} (hj : j ≤ m) : 0 < padeExpOmega k m j := by
  rw [padeExpOmega, ite_eq_left hj]
  have h1 : (0 : ℚ) < (m.choose j : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h2 : (0 : ℚ) < ((k + m - j)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((k + m)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Nonnegativity of $\omega_{k,m}(j)$ for all $k, m, j \in \mathbb{N}$. -/
theorem padeExpOmega_nonneg (k m j : ℕ) : 0 ≤ padeExpOmega k m j :=
  if hj : j ≤ m then (padeExpOmega_pos hj).le else (padeExpOmega_of_gt (lt_of_not_ge hj)).ge

/-- Specialization $k = 0$: $\omega_{0,m}(j) = 1 / j!$ for $j \le m$ and $0$ otherwise. -/
theorem padeExpOmega_zero_left (m j : ℕ) :
    padeExpOmega 0 m j = if j ≤ m then (j ! : ℚ)⁻¹ else 0 := by
  rw [padeExpOmega]; split_ifs with hj
  · have hch : (m.choose j : ℚ) * (j ! : ℚ) * ((m - j)! : ℚ) = (m ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hjf : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [zero_add]; field_simp [hjf, hmf]; linarith
  · rfl

/-- Adjacent ratio $\omega_{k,m}(j) / \omega_{k,m}(j+1) = (j+1)(m-j+k)/(m-j)$ for $j < m$. -/
theorem padeExpOmega_ratio {k m j : ℕ} (hj : j < m) :
    padeExpOmega k m j / padeExpOmega k m (j + 1) =
      ((j + 1 : ℕ) : ℚ) * ((m - j + k : ℕ) : ℚ) / ((m - j : ℕ) : ℚ) := by
  have hj1 : j + 1 ≤ m := hj
  rw [padeExpOmega, ite_eq_left hj.le, padeExpOmega, ite_eq_left hj1]
  have hch : (m.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
      (m.choose j : ℚ) * ((m - j : ℕ) : ℚ) := by exact_mod_cast Nat.choose_succ_right_eq m j
  have hfac : ((k + m - j)! : ℚ) = ((m - j + k : ℕ) : ℚ) * ((k + m - (j + 1))! : ℚ) := by
    have hsub : k + m - j = (k + m - (j + 1)) + 1 := by omega
    have hnat : (k + m - j)! = (m - j + k) * (k + m - (j + 1))! := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub, show k + m - j = m - j + k by omega]
    exact_mod_cast hnat
  have h1 : (m.choose (j + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj1).ne'
  have h2 : ((k + m - (j + 1))! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((k + m)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((m - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]; field_simp [h1, h2, h3, h4]; linear_combination -((m - j + k : ℕ) : ℚ) * hch

/-- Product $\omega_{k,m}(j) = (j!)^{-1} \prod_{t=0}^{j-1} (m - t) / (m + k - t)$ ($j \le m$). -/
theorem padeExpOmega_eq_prod {k m j : ℕ} (hj : j ≤ m) : padeExpOmega k m j =
    (j ! : ℚ)⁻¹ * ∏ t ∈ Finset.range j, ((m - t : ℕ) : ℚ) / ((m + k - t : ℕ) : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hratio := padeExpOmega_ratio (k := k) hj
    have hpos : padeExpOmega k m (j + 1) ≠ 0 := (padeExpOmega_pos hj).ne'
    have hmj : ((m - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmjk : ((m - j + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hjf : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
      show m + k - j = m - j + k by omega]
    have hstep : padeExpOmega k m (j + 1) = padeExpOmega k m j *
        (((m - j : ℕ) : ℚ) / (((j + 1 : ℕ) : ℚ) * ((m - j + k : ℕ) : ℚ))) := by
      field_simp [hpos, hmj, hj1, hmjk] at hratio ⊢; linarith
    rw [hstep, ih (le_of_lt hj)]; field_simp [hjf, hj1, hmjk]

/-- Non-strict monotonicity ratio bound $1 \le \omega_{k,m}(j) / \omega_{k,m}(j+1)$ for $j < m$. -/
theorem one_le_padeExpOmega_ratio {k m j : ℕ} (hj : j < m) :
    1 ≤ padeExpOmega k m j / padeExpOmega k m (j + 1) := by
  rw [padeExpOmega_ratio hj, one_le_div (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast (by nlinarith : m - j ≤ (j + 1) * (m - j + k))

/-- Strict monotonicity ratio bound $1 < \omega_{k,m}(j) / \omega_{k,m}(j+1)$ for $j < m$ when
$k > 0$ or $j > 0$. -/
theorem one_lt_padeExpOmega_ratio {k m j : ℕ} (hj : j < m) (h : 0 < k ∨ 0 < j) :
    1 < padeExpOmega k m j / padeExpOmega k m (j + 1) := by
  rw [padeExpOmega_ratio hj, one_lt_div (Nat.cast_pos.mpr (by omega))]
  have hmj : 0 < m - j := by omega
  exact_mod_cast (by rcases h with hk | hj0 <;> nlinarith : m - j < (j + 1) * (m - j + k))

/-- Differentiation scaling $j\,\omega_{k,m}(j) = \omega_{k,m}(1)\,\omega_{k,m-1}(j-1)$ for
$1 \le j \le m$. -/
theorem mul_padeExpOmega_eq {k m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (j : ℚ) * padeExpOmega k m j = padeExpOmega k m 1 * padeExpOmega k (m - 1) (j - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [padeExpOmega_eq_prod hjm, padeExpOmega_one, Nat.add_sub_cancel, Nat.add_sub_cancel,
    padeExpOmega_eq_prod (by omega : j' ≤ m'), Finset.prod_range_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hprod : (∏ t ∈ Finset.range j', ((m' + 1 - (t + 1) : ℕ) : ℚ) /
      ((m' + 1 + k - (t + 1) : ℕ) : ℚ)) =
      ∏ t ∈ Finset.range j', ((m' - t : ℕ) : ℚ) / ((m' + k - t : ℕ) : ℚ) :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [Nat.add_sub_add_right, show m' + 1 + k - (t + 1) = m' + k - t by omega]
  have hj1' : ((j' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j')
  have hjf : (j' ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
  have hkm : ((k : ℚ) + (m' + 1 : ℕ)) ≠ 0 := by positivity
  rw [hprod, Nat.sub_zero, Nat.sub_zero, show ((m' + 1 + k : ℕ) : ℚ) = (k : ℚ) + (m' + 1 : ℕ) by
    push_cast; ring]
  field_simp [hj1', hjf, hkm]

/-- Shorthand $\kappa_{k,m} = \omega_{k,m}(1) = m / (k + m)$ for $q_{k,m}$'s linear coefficient. -/
def padeExpKappa (k m : ℕ) : ℚ := padeExpOmega k m 1

theorem padeExpKappa_def (k m : ℕ) : padeExpKappa k m = padeExpOmega k m 1 := by rfl

@[simp, grind =] theorem padeExpKappa_eq (k m : ℕ) : padeExpKappa k m = (m : ℚ) / (k + m) :=
  padeExpOmega_one k m

/-- Strict positivity of $\kappa_{k,m}$ for $m \ge 1$. -/
theorem padeExpKappa_pos {k m : ℕ} (hm : 1 ≤ m) : 0 < padeExpKappa k m := padeExpOmega_pos hm

/-- Upper bound $\kappa_{k,m} \le 1$ for all $k, m \in \mathbb{N}$. -/
theorem padeExpKappa_le_one (k m : ℕ) : padeExpKappa k m ≤ 1 := by
  rw [padeExpKappa_eq]; cases m with
  | zero => simp
  | succ m => rw [div_le_one (by positivity)]; linarith

/-! ### Exponential Padé numerator and denominator polynomials $p_{k,m}, q_{k,m}$ -/

/-- The numerator polynomial $p_{k,m}(z) = \sum_{j=0}^{k} \omega_{m,k}(j)\, z^j \in \mathbb{Q}[X]$
of the $[k/m]$ Padé approximant to $e^z$ at the origin. -/
noncomputable def padeExpNum (k m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (padeExpOmega m k j) * X ^ j

/-- Denominator $q_{k,m}(z) = \sum_{j=0}^{m} (-1)^j \omega_{k,m}(j)\, z^j \in \mathbb{Q}[X]$ of
the $[k/m]$ Padé approximant to $e^z$ at $0$. -/
noncomputable def padeExpDenom (k m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + 1), C ((-1 : ℚ) ^ j * padeExpOmega k m j) * X ^ j

theorem padeExpNum_def (k m : ℕ) :
    padeExpNum k m = ∑ j ∈ Finset.range (k + 1), C (padeExpOmega m k j) * X ^ j := by rfl

theorem padeExpDenom_def (k m : ℕ) : padeExpDenom k m =
    ∑ j ∈ Finset.range (m + 1), C ((-1 : ℚ) ^ j * padeExpOmega k m j) * X ^ j := by rfl

@[simp, grind =] theorem coeff_padeExpNum (k m j : ℕ) :
    (padeExpNum k m).coeff j = padeExpOmega m k j := by
  rw [padeExpNum, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (k + 1)) j]; split_ifs with hj
  · rfl
  · exact (padeExpOmega_of_gt (by simp only [Finset.mem_range] at hj; omega)).symm

@[simp, grind =] theorem coeff_padeExpDenom (k m j : ℕ) :
    (padeExpDenom k m).coeff j = (-1 : ℚ) ^ j * padeExpOmega k m j := by
  rw [padeExpDenom, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (m + 1)) j]; split_ifs with hj
  · rfl
  · rw [padeExpOmega_of_gt (by simp only [Finset.mem_range] at hj; omega), mul_zero]

@[simp] theorem eval_zero_padeExpNum (k m : ℕ) : (padeExpNum k m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeExpNum, padeExpOmega_zero]

@[simp] theorem eval_zero_padeExpDenom (k m : ℕ) : (padeExpDenom k m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_padeExpDenom, pow_zero, one_mul, padeExpOmega_zero]

/-- Constant numerator $p_{0,m}(z) = 1$. -/
theorem padeExpNum_zero_left (m : ℕ) : padeExpNum 0 m = 1 := by simp [padeExpNum]

/-- Truncated exponential sum $p_{k,0}(z) = \sum_{j=0}^{k} \frac{1}{j!} z^j$. -/
theorem padeExpNum_zero_right (k : ℕ) :
    padeExpNum k 0 = ∑ j ∈ Finset.range (k + 1), C (1 / (j ! : ℚ)) * X ^ j := by
  rw [padeExpNum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [padeExpOmega_zero_left, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    one_div]

/-- Constant denominator $q_{k,0}(z) = 1$. -/
theorem padeExpDenom_zero_right (k : ℕ) : padeExpDenom k 0 = 1 := by simp [padeExpDenom]

/-- Linear denominator $q_{k,1}(z) = 1 - \frac{1}{k+1} z$. -/
theorem padeExpDenom_one_right (k : ℕ) :
    padeExpDenom k 1 = 1 - C (1 / ((k + 1 : ℕ) : ℚ)) * X := by
  ext (_ | _ | j) <;> simp [padeExpOmega_one, padeExpOmega_of_gt, coeff_one]

/-- Truncated alternating exponential sum $q_{0,m}(z) = \sum_{j=0}^{m} \frac{(-1)^j}{j!} z^j$. -/
theorem padeExpDenom_zero_left (m : ℕ) :
    padeExpDenom 0 m = ∑ j ∈ Finset.range (m + 1), C ((-1 : ℚ) ^ j / (j ! : ℚ)) * X ^ j := by
  rw [padeExpDenom]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [padeExpOmega_zero_left, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    div_eq_mul_inv]

/-- Reflection symmetry $q_{k,m}(-X) = p_{m,k}(X)$. -/
theorem padeExpDenom_comp_neg_X (k m : ℕ) : (padeExpDenom k m).comp (-X) = padeExpNum m k := by
  have hneg : ∀ j, (-X : ℚ[X]) ^ j = C ((-1 : ℚ) ^ j) * X ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_succ, ih, map_mul, map_neg, map_one]; ring
  rw [padeExpDenom, padeExpNum, sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, hneg j, ← mul_assoc, ← C_mul, mul_right_comm, ← mul_pow]
  norm_num

/-- Reflection symmetry $p_{k,m}(-X) = q_{m,k}(X)$. -/
theorem padeExpNum_comp_neg_X (k m : ℕ) : (padeExpNum k m).comp (-X) = padeExpDenom m k := by
  rw [← padeExpDenom_comp_neg_X, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

@[simp] theorem degree_padeExpDenom (k m : ℕ) : (padeExpDenom k m).degree = m := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro j hj; rw [coeff_padeExpDenom, padeExpOmega_of_gt (Nat.cast_lt.mp hj), mul_zero]
  · rw [coeff_padeExpDenom]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) (padeExpOmega_pos le_rfl).ne'

@[simp] theorem natDegree_padeExpDenom (k m : ℕ) : (padeExpDenom k m).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_padeExpDenom k m)

@[simp] theorem leadingCoeff_padeExpDenom (k m : ℕ) :
    (padeExpDenom k m).leadingCoeff = (-1 : ℚ) ^ m * (k ! : ℚ) / ((k + m)! : ℚ) := by
  rw [leadingCoeff, natDegree_padeExpDenom, coeff_padeExpDenom, padeExpOmega, ite_eq_left le_rfl,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel, mul_div_assoc]

/-- The exponential Padé denominator $q_{k,m}$ is never the zero polynomial. -/
theorem padeExpDenom_ne_zero (k m : ℕ) : padeExpDenom k m ≠ 0 :=
  fun h ↦ by have h1 := eval_zero_padeExpDenom k m; rw [h, eval_zero] at h1; norm_num at h1

@[simp] theorem degree_padeExpNum (k m : ℕ) : (padeExpNum k m).degree = k := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro j hj; rw [coeff_padeExpNum, padeExpOmega_of_gt (Nat.cast_lt.mp hj)]
  · rw [coeff_padeExpNum]; exact (padeExpOmega_pos le_rfl).ne'

@[simp] theorem natDegree_padeExpNum (k m : ℕ) : (padeExpNum k m).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_padeExpNum k m)

@[simp] theorem leadingCoeff_padeExpNum (k m : ℕ) :
    (padeExpNum k m).leadingCoeff = (m ! : ℚ) / ((m + k)! : ℚ) := by
  rw [leadingCoeff, natDegree_padeExpNum, coeff_padeExpNum, padeExpOmega, ite_eq_left le_rfl,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel]

/-- The exponential Padé numerator $p_{k,m}$ is never the zero polynomial. -/
theorem padeExpNum_ne_zero (k m : ℕ) : padeExpNum k m ≠ 0 :=
  fun h ↦ by have h1 := eval_zero_padeExpNum k m; rw [h, eval_zero] at h1; norm_num at h1

/-- Derivative identity $q'_{k,m+1}(z) = -\kappa_{k,m+1}\,q_{k,m}(z)$. -/
theorem derivative_padeExpDenom_succ (k m : ℕ) :
    (padeExpDenom k (m + 1)).derivative = -C (padeExpKappa k (m + 1)) * padeExpDenom k m := by
  ext j
  rw [coeff_derivative, neg_mul, coeff_neg, coeff_C_mul, coeff_padeExpDenom, coeff_padeExpDenom]
  by_cases hj : j ≤ m
  · have hscale := mul_padeExpOmega_eq (k := k) (m := m + 1) (j := j + 1)
      (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_succ hj)
    simp only [Nat.add_sub_cancel, ← padeExpKappa_def, Nat.cast_add, Nat.cast_one] at hscale
    rw [pow_succ]; linear_combination (-1 : ℚ) ^ j * (-1 : ℚ) * hscale
  · have hgt : m < j := lt_of_not_ge hj
    rw [padeExpOmega_of_gt (Nat.succ_lt_succ hgt), padeExpOmega_of_gt hgt]; ring

/-- Derivative identity $q'_{k,m}(z) = -\kappa_{k,m}\,q_{k,m-1}(z)$ for $m \ge 1$. -/
theorem derivative_padeExpDenom (k m : ℕ) (hm : 1 ≤ m) :
    (padeExpDenom k m).derivative = -C (padeExpKappa k m) * padeExpDenom k (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact derivative_padeExpDenom_succ k m'

/-- Derivative identity $p'_{k+1,m}(z) = \frac{k+1}{k+1+m}\,p_{k,m}(z)$. -/
theorem derivative_padeExpNum_succ (k m : ℕ) :
    (padeExpNum (k + 1) m).derivative =
      C (((k + 1 : ℕ) : ℚ) / ((k + 1 + m : ℕ) : ℚ)) * padeExpNum k m := by
  rw [← padeExpDenom_comp_neg_X, derivative_comp, derivative_neg, derivative_X,
    derivative_padeExpDenom_succ, neg_mul, neg_mul, neg_comp, one_mul, neg_neg, mul_comp, C_comp,
    padeExpDenom_comp_neg_X, padeExpKappa_eq]
  push_cast; rw [add_comm (m : ℚ)]

/-- Derivative identity $p'_{k,m}(z) = \frac{k}{k+m}\,p_{k-1,m}(z)$ for $k \ge 1$. -/
theorem derivative_padeExpNum (k m : ℕ) (hk : 1 ≤ k) :
    (padeExpNum k m).derivative = C ((k : ℚ) / (k + m)) * padeExpNum (k - 1) m := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simpa [Nat.cast_add, Nat.cast_one] using derivative_padeExpNum_succ k' m

/-- Differential shift identity $q'_{k+1,m}(z) + q_{k+1,m}(z) = \frac{k+1}{k+1+m}\,q_{k,m}(z)$. -/
theorem derivative_add_padeExpDenom_succ (k m : ℕ) :
    (padeExpDenom (k + 1) m).derivative + padeExpDenom (k + 1) m =
      C (((k + 1 : ℕ) : ℚ) / ((k + 1 + m : ℕ) : ℚ)) * padeExpDenom k m := by
  ext j
  rw [coeff_add, coeff_derivative, coeff_C_mul, coeff_padeExpDenom, coeff_padeExpDenom,
    coeff_padeExpDenom]
  by_cases hj : j ≤ m
  · by_cases hj1 : j + 1 ≤ m
    · rw [padeExpOmega, ite_eq_left hj1, padeExpOmega, ite_eq_left hj,
        padeExpOmega, ite_eq_left hj]
      have hch : (m.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          (m.choose j : ℚ) * ((m - j : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_succ_right_eq m j
      have hfac1 : ((k + 1 + m - j)! : ℚ) =
          ((k + 1 + m - j : ℕ) : ℚ) * ((k + m - j)! : ℚ) := by
        have hsub : k + 1 + m - j = (k + m - j) + 1 := by omega
        exact_mod_cast (by conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub] :
          (k + 1 + m - j)! = (k + 1 + m - j) * (k + m - j)!)
      have hfac2 : ((k + 1 + m)! : ℚ) = ((k + 1 + m : ℕ) : ℚ) * ((k + m)! : ℚ) := by
        have hsub : k + 1 + m = (k + m) + 1 := by omega
        exact_mod_cast (by conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub] :
          (k + 1 + m)! = (k + 1 + m) * (k + m)!)
      have hsub1 : k + 1 + m - (j + 1) = k + m - j := by omega
      have h1 : ((k + 1 + m : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((k + m)! : ℚ) ≠ 0 := by positivity
      rw [hsub1, hfac1, hfac2, pow_succ]
      push_cast at hch
      have hcast : ((k + 1 + m - j : ℕ) : ℚ) - ((m - j : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_sub (by omega : m - j ≤ k + 1 + m - j),
          show k + 1 + m - j - (m - j) = k + 1 by omega]
      field_simp [h1, h2]
      calc -((m.choose (j + 1) : ℚ) * ((j : ℚ) + 1)) +
            (m.choose j : ℚ) * ((k + 1 + m - j : ℕ) : ℚ)
          = -((m.choose j : ℚ) * ((m - j : ℕ) : ℚ)) +
              (m.choose j : ℚ) * ((k + 1 + m - j : ℕ) : ℚ) := by rw [hch]
        _ = (m.choose j : ℚ) * (((k + 1 + m - j : ℕ) : ℚ) - ((m - j : ℕ) : ℚ)) := by ring
        _ = (m.choose j : ℚ) * ((k + 1 : ℕ) : ℚ) := by rw [hcast]
    · have hjm : j = m := by omega
      subst hjm
      rw [padeExpOmega_of_gt (Nat.lt_succ_self j), padeExpOmega, ite_eq_left le_rfl,
        padeExpOmega, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_mul, mul_zero,
        zero_mul, zero_add, show k + 1 + j - j = k + 1 by omega, show k + j - j = k by omega]
      have hfac1 : ((k + 1)! : ℚ) = ((k + 1 : ℕ) : ℚ) * (k ! : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      have hfac2 : ((k + 1 + j)! : ℚ) = ((k + 1 + j : ℕ) : ℚ) * ((k + j)! : ℚ) := by
        have hsub : k + 1 + j = (k + j) + 1 := by omega
        exact_mod_cast (by conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub] :
          (k + 1 + j)! = (k + 1 + j) * (k + j)!)
      have h1 : ((k + 1 + j : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((k + j)! : ℚ) ≠ 0 := by positivity
      rw [hfac1, hfac2]; field_simp [h1, h2]
  · have hgt : m < j := lt_of_not_ge hj
    rw [padeExpOmega_of_gt (Nat.lt_succ_of_lt hgt), padeExpOmega_of_gt hgt,
      padeExpOmega_of_gt hgt]; ring

/-- Differential shift identity $q'_{k,m}(z) + q_{k,m}(z) = \frac{k}{k+m}\,q_{k-1,m}(z)$ for
$k \ge 1$. -/
theorem derivative_add_padeExpDenom (k m : ℕ) (hk : 1 ≤ k) :
    (padeExpDenom k m).derivative + padeExpDenom k m =
      C ((k : ℚ) / (k + m)) * padeExpDenom (k - 1) m := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simpa [Nat.cast_add, Nat.cast_one] using derivative_add_padeExpDenom_succ k' m

private lemma coeff_X_mul_derivative (R : ℚ[X]) (j : ℕ) :
    (X * R.derivative).coeff j = (j : ℚ) * R.coeff j := by
  cases j with | zero => simp | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma coeff_X_mul_derivative_derivative (R : ℚ[X]) (j : ℕ) :
    (X * R.derivative.derivative).coeff j = (j : ℚ) * (j + 1 : ℚ) * R.coeff (j + 1) := by
  cases j with
  | zero => simp
  | succ r => rw [coeff_X_mul, coeff_derivative, coeff_derivative]; push_cast; ring

/-- Confluent hypergeometric second-order polynomial differential equation
$z\,q''_{k,m}(z) - (k + m - z)\,q'_{k,m}(z) - m\,q_{k,m}(z) = 0$ for all $k, m \in \mathbb{N}$. -/
theorem padeExpDenom_ode (k m : ℕ) :
    X * (padeExpDenom k m).derivative.derivative -
      (C ((k + m : ℕ) : ℚ) - X) * (padeExpDenom k m).derivative -
      C (m : ℚ) * padeExpDenom k m = 0 := by
  ext j
  rw [coeff_zero, coeff_sub, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_X_mul_derivative_derivative, coeff_X_mul_derivative, coeff_derivative]
  have hlhs : (j : ℚ) * ((j : ℚ) + 1) * (padeExpDenom k m).coeff (j + 1) -
      (((k + m : ℕ) : ℚ) * ((padeExpDenom k m).coeff (j + 1) * ((j : ℚ) + 1)) -
        (j : ℚ) * (padeExpDenom k m).coeff j) -
      (m : ℚ) * (padeExpDenom k m).coeff j =
      ((j : ℚ) - ((k + m : ℕ) : ℚ)) * (((j : ℚ) + 1) * (padeExpDenom k m).coeff (j + 1)) +
        ((j : ℚ) - (m : ℚ)) * (padeExpDenom k m).coeff j := by ring
  rw [hlhs, coeff_padeExpDenom, coeff_padeExpDenom]
  by_cases hj : j < m
  · have hrat := padeExpOmega_ratio (k := k) hj
    have hmj : ((m - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpos : padeExpOmega k m (j + 1) ≠ 0 := (padeExpOmega_pos hj).ne'
    have hmul : ((j : ℚ) + 1) * ((m - j + k : ℕ) : ℚ) * padeExpOmega k m (j + 1) =
        ((m - j : ℕ) : ℚ) * padeExpOmega k m j := by
      field_simp [hmj, hpos] at hrat; push_cast at hrat ⊢; linear_combination -hrat
    have hsub1 : ((k + m - j : ℕ) : ℚ) = ((k + m : ℕ) : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    have hc1 : (j : ℚ) - ((k + m : ℕ) : ℚ) = -((m - j + k : ℕ) : ℚ) := by
      rw [← show k + m - j = m - j + k by omega, hsub1]; ring
    have hsub2 : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := Nat.cast_sub hj.le
    have hc2 : (j : ℚ) - (m : ℚ) = -((m - j : ℕ) : ℚ) := by rw [hsub2]; ring
    rw [hc1, hc2, pow_succ]
    linear_combination (-1 : ℚ) ^ j * hmul
  · by_cases hjm : j = m
    · subst hjm
      rw [padeExpOmega_of_gt (Nat.lt_succ_self j)]; ring
    · have hgt : m < j := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm hjm)
      rw [padeExpOmega_of_gt (Nat.lt_succ_of_lt hgt), padeExpOmega_of_gt hgt]; ring

private lemma sum_neg_one_pow_mul_choose_mul_choose (k m n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ j * (m.choose j : ℚ) * ((k + m - j).choose (n - j) : ℚ) = (k.choose n : ℚ) := by
  induction m generalizing k n with
  | zero => rw [Finset.sum_range_succ']; simp
  | succ m ih => cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      have hsplit : ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
            ((k + (m + 1) - (j + 1)).choose (n + 1 - (j + 1)) : ℚ) =
          (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) *
            ((k + 1 + m - (j + 1)).choose (n + 1 - (j + 1)) : ℚ)) -
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ j * (m.choose j : ℚ) * ((k + m - j).choose (n - j) : ℚ) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k + (m + 1) - (j + 1) = k + m - j by omega,
          show k + 1 + m - (j + 1) = k + m - j by omega,
          show n + 1 - (j + 1) = n - j by omega, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      have hsum1 := ih (k + 1) (n + 1); rw [Finset.sum_range_succ'] at hsum1
      have hsum2 := ih k n
      have hpas : ((k + 1).choose (n + 1) : ℚ) = (k.choose n : ℚ) + (k.choose (n + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ k n
      rw [hsplit]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
        show k + (m + 1) = k + 1 + m by omega] at hsum1 ⊢; linarith

/-- Order-$(k + m + 1)$ Padé approximation property: the formal power series
$q_{k,m}(X) e^X - p_{k,m}(X)$ has vanishing coefficients through degree $k + m$. -/
theorem coeff_padeExpDenom_mul_exp_sub_padeExpNum (k m n : ℕ) (hn : n ≤ k + m) :
    PowerSeries.coeff n ((padeExpDenom k m : PowerSeries ℚ) * PowerSeries.exp ℚ -
      (padeExpNum k m : PowerSeries ℚ)) = 0 := by
  rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i (padeExpDenom k m : PowerSeries ℚ) *
      PowerSeries.coeff j (PowerSeries.exp ℚ))]
  have hterm : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (padeExpDenom k m : PowerSeries ℚ) *
        PowerSeries.coeff (n - j) (PowerSeries.exp ℚ) = (((k + m - n)! : ℚ) / ((k + m)! : ℚ)) *
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (m.choose j : ℚ) * ((k + m - j).choose (n - j) : ℚ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_coe, coeff_padeExpDenom, PowerSeries.coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_cases hjm : j ≤ m
    · rw [padeExpOmega, ite_eq_left hjm]
      have hch : ((k + m - j).choose (n - j) : ℚ) * ((n - j)! : ℚ) * ((k + m - n)! : ℚ) =
          ((k + m - j)! : ℚ) := by
        exact_mod_cast (show k + m - n = k + m - j - (n - j) by omega) ▸
          Nat.choose_mul_factorial_mul_factorial (by omega : n - j ≤ k + m - j)
      have h1 : ((k + m)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]; rw [← hch]; ring
    · have hgt : m < j := lt_of_not_ge hjm
      rw [padeExpOmega_of_gt hgt, Nat.choose_eq_zero_of_lt hgt]; simp
  rw [hterm, sum_neg_one_pow_mul_choose_mul_choose, Polynomial.coeff_coe, coeff_padeExpNum]
  by_cases hnk : n ≤ k
  · rw [padeExpOmega, ite_eq_left hnk, Nat.add_comm m k]; ring
  · have hgt : k < n := lt_of_not_ge hnk
    rw [padeExpOmega_of_gt hgt, Nat.choose_eq_zero_of_lt hgt]; simp

private lemma derivative_padeExpResidual (k m : ℕ) :
    PowerSeries.derivative ((padeExpDenom (k + 1) m : PowerSeries ℚ) * PowerSeries.exp ℚ -
      (padeExpNum (k + 1) m : PowerSeries ℚ)) =
      (((k + 1 : ℕ) : ℚ) / ((k + 1 + m : ℕ) : ℚ)) •
        ((padeExpDenom k m : PowerSeries ℚ) * PowerSeries.exp ℚ -
          (padeExpNum k m : PowerSeries ℚ)) := by
  rw [map_sub, Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
    PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul]
  have h1 : (padeExpDenom (k + 1) m : PowerSeries ℚ) * PowerSeries.exp ℚ +
      PowerSeries.exp ℚ * ((padeExpDenom (k + 1) m).derivative : PowerSeries ℚ) -
      ((padeExpNum (k + 1) m).derivative : PowerSeries ℚ) =
      (((padeExpDenom (k + 1) m).derivative + padeExpDenom (k + 1) m : ℚ[X]) : PowerSeries ℚ) *
        PowerSeries.exp ℚ -
      ((padeExpNum (k + 1) m).derivative : PowerSeries ℚ) := by
    rw [Polynomial.coe_add]; ring
  rw [h1, derivative_add_padeExpDenom_succ, derivative_padeExpNum_succ,
    Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, smul_sub, Algebra.smul_def,
    Algebra.smul_def]
  simp [mul_assoc]

/-- Exact leading `(k + m + 1)`-th Taylor residual coefficient of the `[k/m]` exponential Padé
approximant:
$[z^{k+m+1}]\bigl(q_{k,m}(z)\,e^z - p_{k,m}(z)\bigr) =
  (-1)^m \frac{k!\,m!}{(k+m)!\,(k+m+1)!}$. -/
theorem coeff_padeExpDenom_mul_exp_sub_padeExpNum_succ (k m : ℕ) :
    PowerSeries.coeff (k + m + 1) ((padeExpDenom k m : PowerSeries ℚ) * PowerSeries.exp ℚ -
      (padeExpNum k m : PowerSeries ℚ)) =
      (-1 : ℚ) ^ m * (k ! : ℚ) * (m ! : ℚ) / (((k + m)! : ℚ) * ((k + m + 1)! : ℚ)) := by
  induction k with
  | zero =>
    rw [zero_add, padeExpNum_zero_left, map_sub, Polynomial.coe_one, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (padeExpDenom 0 m : PowerSeries ℚ) *
          PowerSeries.coeff j (PowerSeries.exp ℚ))]
    have hsum : ∑ j ∈ Finset.range (m + 2),
        PowerSeries.coeff j (padeExpDenom 0 m : PowerSeries ℚ) *
          PowerSeries.coeff (m + 1 - j) (PowerSeries.exp ℚ) =
        ((m + 1)! : ℚ)⁻¹ *
          ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) := by
      rw [Finset.sum_range_succ, Polynomial.coeff_coe, coeff_padeExpDenom,
        padeExpOmega_of_gt (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_coe, coeff_padeExpDenom, padeExpOmega_zero_left, ite_eq_left hjm,
        PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
      have hch : ((m + 1).choose j : ℚ) * (j ! : ℚ) * ((m + 1 - j)! : ℚ) = ((m + 1)! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h2 : ((m + 1 - j)! : ℚ) ≠ 0 := by positivity
      have h3 : ((m + 1)! : ℚ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]; rw [← hch]; ring
    have halt : (∑ j ∈ Finset.range (m + 2), (-1 : ℚ) ^ j * ((m + 1).choose j : ℚ)) = 0 := by
      have h := congrArg (Int.cast (R := ℚ)) (Int.alternating_sum_range_choose (n := m + 1))
      simpa [Nat.succ_ne_zero] using h
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at halt
    have hpart : ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) =
        (-1 : ℚ) ^ m := by
      rw [pow_succ'] at halt; linarith
    have hmf : (m ! : ℚ) ≠ 0 := by positivity
    have hm1f : ((m + 1)! : ℚ) ≠ 0 := by positivity
    rw [hsum, hpart, Nat.factorial_zero, Nat.cast_one, mul_one]
    field_simp [hmf, hm1f]
  | succ k ih =>
    have hder := congrArg (PowerSeries.coeff (k + 1 + m)) (derivative_padeExpResidual k m)
    rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul,
      show k + 1 + m + 1 = (k + m + 1) + 1 by omega] at hder
    have hih : PowerSeries.coeff (k + 1 + m) ((padeExpDenom k m : PowerSeries ℚ) *
        PowerSeries.exp ℚ - (padeExpNum k m : PowerSeries ℚ)) =
        (-1 : ℚ) ^ m * (k ! : ℚ) * (m ! : ℚ) / (((k + m)! : ℚ) * ((k + m + 1)! : ℚ)) := by
      simpa [show k + 1 + m = k + m + 1 by omega] using ih
    rw [hih] at hder
    have hkm1 : ((k + 1 + m : ℕ) : ℚ) ≠ 0 := by positivity
    have hkm2 : ((k + 1 + m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfac1 : ((k + 1)! : ℚ) = ((k + 1 : ℕ) : ℚ) * (k ! : ℚ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac2 : ((k + 1 + m)! : ℚ) = ((k + 1 + m : ℕ) : ℚ) * ((k + m)! : ℚ) := by
      have hsub : k + 1 + m = (k + m) + 1 := by omega
      exact_mod_cast (by conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub] :
        (k + 1 + m)! = (k + 1 + m) * (k + m)!)
    have hfac3 : ((k + m + 1 + 1)! : ℚ) =
        ((k + 1 + m + 1 : ℕ) : ℚ) * ((k + m + 1)! : ℚ) := by
      have hsub : k + m + 1 + 1 = (k + m + 1) + 1 := by omega
      have hnat : (k + m + 1 + 1)! = (k + 1 + m + 1) * (k + m + 1)! := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub, show k + m + 1 + 1 = k + 1 + m + 1 by omega]
      exact_mod_cast hnat
    have hcast : (((k + 1 + m : ℕ) : ℚ) + 1) = ((k + 1 + m + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hcast] at hder
    have hkmnz : ((k + m)! : ℚ) ≠ 0 := by positivity
    have hkmnz1 : ((k + m + 1)! : ℚ) ≠ 0 := by positivity
    rw [show k + 1 + m + 1 = k + m + 1 + 1 by omega, hfac1, hfac2, hfac3]
    field_simp [hkm1, hkm2, hkmnz, hkmnz1] at hder ⊢
    linear_combination hder

/-- Nonvanishing of the `(k + m + 1)`-th Padé residual coefficient
$[z^{k+m+1}]\bigl(q_{k,m}(z)\,e^z - p_{k,m}(z)\bigr) \neq 0$. -/
theorem coeff_padeExpDenom_mul_exp_sub_padeExpNum_succ_ne_zero (k m : ℕ) :
    PowerSeries.coeff (k + m + 1) ((padeExpDenom k m : PowerSeries ℚ) * PowerSeries.exp ℚ -
      (padeExpNum k m : PowerSeries ℚ)) ≠ 0 := by
  rw [coeff_padeExpDenom_mul_exp_sub_padeExpNum_succ]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m + 1))))

/-! ### Reciprocal formal power series $q_{k,m}^{-1}$ and Taylor coefficients $c_n(k, m)$ -/

/-- The formal reciprocal power series $q_{k,m}(X)^{-1} \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def padeExpRecipSeries (k m : ℕ) : PowerSeries ℚ :=
  ((padeExpDenom k m : PowerSeries ℚ))⁻¹

/-- The $n$-th Taylor coefficient $c_n(k, m) \in \mathbb{Q}$ of $q_{k,m}(z)^{-1}$ at $z = 0$. -/
noncomputable def padeExpRecipCoeff (k m n : ℕ) : ℚ := PowerSeries.coeff n (padeExpRecipSeries k m)

theorem padeExpRecipSeries_def (k m : ℕ) :
    padeExpRecipSeries k m = ((padeExpDenom k m : PowerSeries ℚ))⁻¹ := by rfl

theorem padeExpRecipCoeff_def (k m n : ℕ) :
    padeExpRecipCoeff k m n = PowerSeries.coeff n (padeExpRecipSeries k m) := by rfl

private lemma constantCoeff_padeExpDenom_coe (k m : ℕ) :
    PowerSeries.constantCoeff (padeExpDenom k m : PowerSeries ℚ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, coeff_padeExpDenom,
    pow_zero, one_mul, padeExpOmega_zero]

/-- Multiplicative inverse identity $q_{k,m} \cdot q_{k,m}^{-1} = 1$ in `PowerSeries ℚ`. -/
theorem padeExpDenom_mul_padeExpRecipSeries (k m : ℕ) :
    (padeExpDenom k m : PowerSeries ℚ) * padeExpRecipSeries k m = 1 := by
  rw [padeExpRecipSeries]
  exact PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_padeExpDenom_coe]; exact one_ne_zero)

/-- Multiplicative inverse identity $q_{k,m}^{-1} \cdot q_{k,m} = 1$ in `PowerSeries ℚ`. -/
theorem padeExpRecipSeries_mul_padeExpDenom (k m : ℕ) :
    padeExpRecipSeries k m * (padeExpDenom k m : PowerSeries ℚ) = 1 := by
  rw [mul_comm, padeExpDenom_mul_padeExpRecipSeries]

@[simp, grind =] theorem padeExpRecipCoeff_zero (k m : ℕ) : padeExpRecipCoeff k m 0 = 1 := by
  rw [padeExpRecipCoeff, PowerSeries.coeff_zero_eq_constantCoeff, padeExpRecipSeries,
    PowerSeries.constantCoeff_inv, constantCoeff_padeExpDenom_coe, inv_one]

private lemma sum_range_shift_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.Icc 1 n, f j := by
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hj; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩

/-- Exact rational recurrence
$c_{n+1}(k, m) = \sum_{j=1}^{\min(m, n+1)} (-1)^{j+1} \omega_{k,m}(j)\, c_{n+1-j}(k, m)$. -/
theorem padeExpRecipCoeff_succ (k m n : ℕ) : padeExpRecipCoeff k m (n + 1) =
    ∑ j ∈ Finset.Icc 1 (min m (n + 1)),
      (-1 : ℚ) ^ (j + 1) * padeExpOmega k m j * padeExpRecipCoeff k m (n + 1 - j) := by
  have hmul := congrArg (PowerSeries.coeff (n + 1)) (padeExpDenom_mul_padeExpRecipSeries k m)
  rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (padeExpDenom k m : PowerSeries ℚ) *
        PowerSeries.coeff j (padeExpRecipSeries k m)), Finset.sum_range_succ'] at hmul
  simp only [Polynomial.coeff_coe, coeff_padeExpDenom, pow_zero, one_mul, padeExpOmega_zero,
    Nat.sub_zero, ← padeExpRecipCoeff_def] at hmul
  rw [sum_range_shift_eq_sum_Icc (n + 1)
    (fun j ↦ (-1 : ℚ) ^ j * padeExpOmega k m j * padeExpRecipCoeff k m (n + 1 - j)),
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right m (n + 1))) fun j hj hnot ↦ by
      rw [Finset.mem_Icc] at hj hnot
      rw [padeExpOmega_of_gt (by omega), mul_zero, zero_mul]] at hmul
  rw [eq_neg_of_add_eq_zero_right hmul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ]; ring

/-- Recurrence for `padeExpRecipCoeff` at any positive index $n \ge 1$. -/
theorem padeExpRecipCoeff_eq_sum_of_pos {k m n : ℕ} (hn : 1 ≤ n) : padeExpRecipCoeff k m n =
    ∑ j ∈ Finset.Icc 1 (min m n),
      (-1 : ℚ) ^ (j + 1) * padeExpOmega k m j * padeExpRecipCoeff k m (n - j) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; exact padeExpRecipCoeff_succ k m r

/-- Uniqueness of any sequence in a commutative $\mathbb{Q}$-algebra $A$ satisfying the initial
condition and recurrence of $c_n(k, m)$. -/
theorem eq_padeExpRecipCoeff_of_recurrence {A : Type*} [CommRing A] [Algebra ℚ A]
    {k m : ℕ} {c : ℕ → A} (h0 : c 0 = 1)
    (hrec : ∀ n, c (n + 1) = ∑ j ∈ Finset.Icc 1 (min m (n + 1)),
      algebraMap ℚ A ((-1 : ℚ) ^ (j + 1) * padeExpOmega k m j) * c (n + 1 - j)) :
    ∀ n, c n = algebraMap ℚ A (padeExpRecipCoeff k m n) := fun n ↦ by
  induction n using Nat.strongRecOn with
  | ind n ih => cases n with
    | zero => rw [h0, padeExpRecipCoeff_zero, map_one]
    | succ r =>
      rw [hrec r, padeExpRecipCoeff_succ, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [ih (r + 1 - j) (by omega), ← map_mul]

/-- Closed geometric-series formula $c_n(k, 1) = (1 / (k + 1))^n$. -/
theorem padeExpRecipCoeff_one_right (k n : ℕ) :
    padeExpRecipCoeff k 1 n = (1 / ((k + 1 : ℕ) : ℚ)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [padeExpRecipCoeff_succ, min_eq_left (Nat.succ_le_succ (Nat.zero_le n)), Finset.Icc_self,
      Finset.sum_singleton, Nat.add_sub_cancel, padeExpOmega_one, ih, pow_succ']; push_cast; ring

/-- Strict positivity $c_n(k, 1) > 0$ for all $k, n \in \mathbb{N}$. -/
theorem padeExpRecipCoeff_one_right_pos (k n : ℕ) : 0 < padeExpRecipCoeff k 1 n := by
  rw [padeExpRecipCoeff_one_right]; positivity

private lemma eq_zero_of_hasSum_mul_pow_eq_zero {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n ↦ c n * z ^ n) 0) : ∀ n, c n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let ρ : NNReal := ⟨r / 2, (half_pos hr).le⟩
  have hlt : ‖((ρ : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.coe_nonneg]; exact half_lt_self hr
  have htend : Filter.Tendsto (fun n ↦ ‖p n‖ * (ρ : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa [p, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.coe_nonneg]
      using (hc ((ρ : ℝ) : ℂ) hlt).summable.tendsto_atTop_zero.norm
  have hrad : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast half_pos hr)
    (p.le_radius_of_tendsto htend)
  have hfp : HasFPowerSeriesAt p.sum p 0 := ⟨p.radius, p.hasFPowerSeriesOnBall hrad⟩
  have hev : p.sum =ᶠ[nhds (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    exact ((hc z (mem_ball_zero_iff.mp hz)).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).tsum_eq
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp
    (hfp.eq_zero_of_eventually hev))

/-- Analytic identification of the reciprocal Taylor coefficients: any complex power series
summing to $q_{k,m}(z)^{-1}$ on an open disk around $0$ has coefficients equal to
`padeExpRecipCoeff k m n`. -/
theorem eq_padeExpRecipCoeff_of_hasSum_inv_aeval {k m : ℕ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n ↦ a n * z ^ n) (aeval z (padeExpDenom k m))⁻¹) :
    ∀ n, a n = (padeExpRecipCoeff k m n : ℂ) := by
  have h0_val : aeval (0 : ℂ) (padeExpDenom k m) = 1 := by
    rw [aeval_def, eval₂_at_zero, coeff_padeExpDenom, pow_zero, one_mul, padeExpOmega_zero, map_one]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    ((padeExpDenom k m).continuous_aeval.continuousAt.eventually_ne (h0_val.symm ▸ one_ne_zero))
  let q : ℕ → ℂ := fun j ↦ ((padeExpDenom k m).coeff j : ℂ)
  let d : ℕ → ℂ := fun n ↦
    (∑ j ∈ Finset.range (m + 1), if j ≤ n then q j * a (n - j) else 0) - if n = 0 then 1 else 0
  have hd_sum : ∀ z : ℂ, ‖z‖ < min r r₁ → HasSum (fun n ↦ d n * z ^ n) 0 := fun z hz ↦ by
    have hq_ne : aeval z (padeExpDenom k m) ≠ 0 :=
      hr₁ (by rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _))
    have hq_expand : aeval z (padeExpDenom k m) = ∑ j ∈ Finset.range (m + 1), q j * z ^ j := by
      rw [aeval_eq_sum_range' (lt_of_le_of_lt (natDegree_padeExpDenom k m).le (Nat.lt_succ_self m))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [q, Algebra.smul_def]
    have hterm : ∀ j ∈ Finset.range (m + 1), HasSum
        (fun n ↦ (if j ≤ n then q j * a (n - j) else 0) * z ^ n)
        (q j * z ^ j * (aeval z (padeExpDenom k m))⁻¹) := fun j _ ↦ by
      rw [← hasSum_nat_add_iff' j,
        Finset.sum_eq_zero fun i hi ↦ by simp [not_le_of_gt (Finset.mem_range.mp hi)], sub_zero]
      refine ((ha z (lt_of_lt_of_le hz (min_le_left _ _))).mul_left (q j * z ^ j)).congr_fun
        fun n ↦ ?_
      rw [ite_eq_left (Nat.le_add_left j n), Nat.add_sub_cancel, pow_add]; ring
    have hprod : HasSum
        (fun n ↦ (∑ j ∈ Finset.range (m + 1), if j ≤ n then q j * a (n - j) else 0) * z ^ n) 1 := by
      have h := hasSum_sum hterm
      rw [← Finset.sum_mul, ← hq_expand, mul_inv_cancel₀ hq_ne] at h
      exact h.congr_fun fun n ↦ by rw [Finset.sum_mul]
    have hone : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * z ^ n) 1 :=
      (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by split_ifs with hn <;> simp [hn]
    have hsub := hprod.sub hone; rw [sub_self] at hsub
    exact hsub.congr_fun fun n ↦ by simp only [d, sub_mul]
  have hd_zero := eq_zero_of_hasSum_mul_pow_eq_zero (lt_min hr hr₁_pos) hd_sum
  intro n; induction n using Nat.strongRecOn with
  | ind n ih => cases n with
    | zero =>
      have h0 := hd_zero 0; simp only [d, ↓reduceIte, sub_eq_zero] at h0
      rw [Finset.sum_range_succ'] at h0; simp [show q 0 = 1 by simp [q]] at h0; simp [h0]
    | succ r =>
      have hr_eq := hd_zero (r + 1); simp only [d, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hr_eq
      rw [Finset.sum_range_succ', ite_eq_left (Nat.zero_le _), show q 0 = 1 by simp [q], one_mul,
        Nat.sub_zero, sum_range_shift_eq_sum_Icc m
          (fun j ↦ if j ≤ r + 1 then q j * a (r + 1 - j) else 0),
        ← (Finset.sum_congr rfl fun j hj ↦
          (ite_eq_left (le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _))).symm).trans
          (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun j hj hnot ↦ by
            rw [Finset.mem_Icc] at hj hnot; exact ite_eq_right (by omega))] at hr_eq
      rw [padeExpRecipCoeff_succ]; push_cast
      rw [eq_neg_of_add_eq_zero_right hr_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [ih (r + 1 - j) (by omega)]
      simp only [q, coeff_padeExpDenom]; push_cast; rw [pow_succ]; ring

/-- Existence of an open disk around $0$ on which $q_{k,m}(z)$ does not vanish. -/
theorem exists_pos_forall_aeval_padeExpDenom_ne_zero (k m : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ < R → aeval z (padeExpDenom k m) ≠ 0 := by
  have h0_val : aeval (0 : ℂ) (padeExpDenom k m) = 1 := by
    rw [aeval_def, eval₂_at_zero, coeff_padeExpDenom, pow_zero, one_mul, padeExpOmega_zero, map_one]
  obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp
    ((padeExpDenom k m).continuous_aeval.continuousAt.eventually_ne (h0_val.symm ▸ one_ne_zero))
  exact ⟨R, hR_pos, fun z hz ↦ hR (by simpa [dist_zero_right] using hz)⟩

/-- Holomorphicity (complex analyticity) of $z \mapsto q_{k,m}(z)^{-1}$ on every zero-free open
disk $D(0, R) \subseteq \mathbb{C}$. -/
theorem analyticOnNhd_inv_aeval_padeExpDenom {k m : ℕ} {R : ℝ}
    (hR : ∀ z : ℂ, ‖z‖ < R → aeval z (padeExpDenom k m) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (aeval z (padeExpDenom k m))⁻¹) (Metric.ball 0 R) :=
  ((Polynomial.differentiable_aeval (padeExpDenom k m)).differentiableOn.inv
    fun z hz ↦ hR z (mem_ball_zero_iff.mp hz)).analyticOnNhd Metric.isOpen_ball

private lemma hasFPowerSeriesOnBall_and_deriv_inv_aeval {k m : ℕ} {ρ : NNReal}
    (hρ_pos : 0 < ρ) (hρ : ∀ z : ℂ, ‖z‖ ≤ ρ → aeval z (padeExpDenom k m) ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ (aeval z (padeExpDenom k m))⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (padeExpRecipCoeff k m n : ℂ)) 0 ρ ∧
      ∀ n : ℕ, (padeExpRecipCoeff k m n : ℂ) =
        (n ! : ℂ)⁻¹ * iteratedDeriv n (fun z : ℂ ↦ (aeval z (padeExpDenom k m))⁻¹) 0 := by
  let f : ℂ → ℂ := fun z ↦ (aeval z (padeExpDenom k m))⁻¹
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 ρ) :=
    (Polynomial.differentiable_aeval (padeExpDenom k m)).differentiableOn.inv
      fun z hz ↦ hρ z (mem_closedBall_zero_iff.mp hz)
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 ρ) 0 ρ :=
    hdiff.hasFPowerSeriesOnBall hρ_pos
  have hfp_eq : cauchyPowerSeries f 0 ρ =
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ iteratedDeriv n f 0 / (n ! : ℂ) :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries ⟨(ρ : ENNReal), hp⟩
      hp.analyticAt.hasFPowerSeriesAt
  have hsum_deriv : ∀ z : ℂ, ‖z‖ < (ρ : ℝ) →
      HasSum (fun n ↦ (iteratedDeriv n f 0 / (n ! : ℂ)) * z ^ n) (f z) := fun z hz ↦ by
    have hball : z ∈ Metric.eball (0 : ℂ) ρ := by
      rw [Metric.mem_eball, edist_zero_right]
      exact_mod_cast hz
    have hs := hp.hasSum hball
    rw [zero_add, hfp_eq] at hs
    exact hs.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hcoeff_eq := eq_padeExpRecipCoeff_of_hasSum_inv_aeval (k := k) (m := m)
    (show (0 : ℝ) < ρ from hρ_pos) hsum_deriv
  have hderiv : ∀ n : ℕ, (padeExpRecipCoeff k m n : ℂ) = (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 :=
    fun n ↦ by rw [← hcoeff_eq n, div_eq_inv_mul, mul_comm]
  have hp_scalars : cauchyPowerSeries f 0 ρ =
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ (padeExpRecipCoeff k m n : ℂ) := by
    rw [hfp_eq]
    congr 1
    exact funext hcoeff_eq
  exact ⟨hp_scalars ▸ hp, hderiv⟩

/-- Taylor power-series identity $\sum_{n=0}^{\infty} c_n(k, m)\,z^n = q_{k,m}(z)^{-1}$ on every
zero-free open disk $D(0, R) \subseteq \mathbb{C}$. -/
theorem hasSum_padeExpRecipCoeff_inv_aeval_of_ne_zero {k m : ℕ} {R : ℝ}
    (hR : ∀ z : ℂ, ‖z‖ < R → aeval z (padeExpDenom k m) ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (padeExpRecipCoeff k m n : ℂ) * z ^ n)
      (aeval z (padeExpDenom k m))⁻¹ := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hz
  let ρ : NNReal := ⟨(‖z‖ + R) / 2, by positivity⟩
  have hρ_pos : 0 < ρ := by change (0 : ℝ) < (‖z‖ + R) / 2; positivity
  have hρ_lt : (ρ : ℝ) < R := by change (‖z‖ + R) / 2 < R; linarith
  have hz_lt : ‖z‖ < (ρ : ℝ) := by change ‖z‖ < (‖z‖ + R) / 2; linarith
  have hball : z ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_eball, edist_zero_right]
    exact_mod_cast hz_lt
  have hp := (hasFPowerSeriesOnBall_and_deriv_inv_aeval hρ_pos
    (fun w hw ↦ hR w (lt_of_le_of_lt hw hρ_lt))).1
  have hs := hp.hasSum hball
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Absolute convergence of $\sum_{n=0}^{\infty} c_n(k, m)\,z^n$ throughout every zero-free open
disk $D(0, R) \subseteq \mathbb{C}$. -/
theorem summable_norm_padeExpRecipCoeff_of_ne_zero {k m : ℕ} {R : ℝ}
    (hR : ∀ z : ℂ, ‖z‖ < R → aeval z (padeExpDenom k m) ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n : ℕ ↦ ‖(padeExpRecipCoeff k m n : ℂ) * z ^ n‖) := by
  let r₁ : ℝ := (‖z‖ + R) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [norm_nonneg z]
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  have hz_lt : ‖z‖ < r₁ := by dsimp [r₁]; linarith
  have hnorm_r₁ : ‖(r₁ : ℂ)‖ < R := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖(padeExpRecipCoeff k m n : ℂ) * (r₁ : ℂ) ^ n‖) Filter.atTop (nhds 0) := by
    simpa using
      (hasSum_padeExpRecipCoeff_inv_aeval_of_ne_zero hR hnorm_r₁).summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 one_pos))
  have hgeom : Summable (fun n : ℕ ↦ (‖z‖ / r₁) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr₁_pos.le)
      ((div_lt_one hr₁_pos).mpr hz_lt)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff N).mpr hgeom)
  have hbd : ‖(padeExpRecipCoeff k m (n + N) : ℂ) * (r₁ : ℂ) ^ (n + N)‖ ≤ 1 := by
    have hmem := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.le
  have hpow : ‖z‖ ^ (n + N) = r₁ ^ (n + N) * (‖z‖ / r₁) ^ (n + N) := by
    rw [← mul_pow, mul_div_cancel₀ _ hr₁_pos.ne']
  calc ‖(padeExpRecipCoeff k m (n + N) : ℂ) * z ^ (n + N)‖
      = ‖(padeExpRecipCoeff k m (n + N) : ℂ) * (r₁ : ℂ) ^ (n + N)‖ *
          (‖z‖ / r₁) ^ (n + N) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr₁_pos, hpow, mul_assoc]
    _ ≤ 1 * (‖z‖ / r₁) ^ (n + N) :=
        mul_le_mul_of_nonneg_right hbd (pow_nonneg (div_nonneg (norm_nonneg z) hr₁_pos.le) _)
    _ = (‖z‖ / r₁) ^ (n + N) := one_mul _

/-- Exact Taylor derivative formula
$c_n(k, m) = \frac{1}{n!}\left.\frac{\mathrm{d}^n}{\mathrm{d}z^n}
  \left(\frac{1}{q_{k,m}(z)}\right)\right|_{z=0}$. -/
theorem padeExpRecipCoeff_eq_factorial_inv_mul_iteratedDeriv (k m n : ℕ) :
    (padeExpRecipCoeff k m n : ℂ) =
      (n ! : ℂ)⁻¹ * iteratedDeriv n (fun z : ℂ ↦ (aeval z (padeExpDenom k m))⁻¹) 0 := by
  obtain ⟨R, hR_pos, hR⟩ := exists_pos_forall_aeval_padeExpDenom_ne_zero k m
  let ρ : NNReal := ⟨R / 2, (half_pos hR_pos).le⟩
  have hρ_pos : 0 < ρ := by change (0 : ℝ) < R / 2; positivity
  have hρ_lt : (ρ : ℝ) < R := by change R / 2 < R; linarith
  exact (hasFPowerSeriesOnBall_and_deriv_inv_aeval hρ_pos
    (fun z hz ↦ hR z (lt_of_le_of_lt hz hρ_lt))).2 n

/-! ### Canonical Fasi–Higham positivity conjecture predicates and witnesses -/

/-- Strict positivity of all Taylor coefficients $c_n(k, m)$ of $q_{k,m}(z)^{-1}$ at $z = 0$
(studied for odd $m$ in Fasi–Higham 2019, `doi:10.1137/18M1228876`). -/
def HasPositivePadeExpRecipCoeffs (k m : ℕ) : Prop := ∀ n : ℕ, 0 < padeExpRecipCoeff k m n

theorem hasPositivePadeExpRecipCoeffs_def (k m : ℕ) :
    HasPositivePadeExpRecipCoeffs k m = ∀ n : ℕ, 0 < padeExpRecipCoeff k m n := by rfl

@[grind =] theorem hasPositivePadeExpRecipCoeffs_iff (k m : ℕ) :
    HasPositivePadeExpRecipCoeffs k m ↔ ∀ n : ℕ, 0 < padeExpRecipCoeff k m n := by rfl

/-- The Fasi–Higham positivity conjecture (M. Fasi and N. J. Higham, *SIAM J. Matrix Anal. Appl.*
**40**(4), 2019, 1233–1256, `doi:10.1137/18M1228876`): for every $k \ge 0$ and every odd
integer $m \ge 1$, all Taylor coefficients of $q_{k,m}(z)^{-1}$ at $0$ are strictly positive. -/
def FasiHighamPositivityConjecture : Prop :=
  ∀ k m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs k m

theorem fasiHighamPositivityConjecture_def : FasiHighamPositivityConjecture =
    (∀ k m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs k m) := by rfl

@[grind =] theorem fasiHighamPositivityConjecture_iff : FasiHighamPositivityConjecture ↔
    ∀ k m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs k m := by rfl

/-- The diagonal Fasi–Higham positivity conjecture (M. Fasi and N. J. Higham, *SIAM J. Matrix
Anal. Appl.* **40**(4), 2019, 1233–1256, `doi:10.1137/18M1228876`): for every odd integer
$m \ge 1$, all Taylor coefficients of the diagonal Padé denominator reciprocal $q_{m,m}(z)^{-1}$
at $0$ are strictly positive. -/
def DiagonalFasiHighamPositivityConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs m m

theorem diagonalFasiHighamPositivityConjecture_def : DiagonalFasiHighamPositivityConjecture =
    (∀ m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs m m) := by rfl

@[grind =] theorem diagonalFasiHighamPositivityConjecture_iff :
    DiagonalFasiHighamPositivityConjecture ↔
      ∀ m : ℕ, 1 ≤ m → Odd m → HasPositivePadeExpRecipCoeffs m m := by rfl

/-- The unrestricted Fasi–Higham positivity conjecture implies its diagonal specialization. -/
theorem diagonalFasiHighamPositivityConjecture_of_fasiHighamPositivityConjecture
    (h : FasiHighamPositivityConjecture) : DiagonalFasiHighamPositivityConjecture :=
  fun m hm hodd ↦ h m m hm hodd

/-- Unconditional positivity for $m = 1$ and arbitrary $k \in \mathbb{N}$. -/
theorem hasPositivePadeExpRecipCoeffs_one (k : ℕ) : HasPositivePadeExpRecipCoeffs k 1 :=
  padeExpRecipCoeff_one_right_pos k

/-- Non-vacuity witness for `HasPositivePadeExpRecipCoeffs`. -/
theorem exists_hasPositivePadeExpRecipCoeffs : ∃ k m, HasPositivePadeExpRecipCoeffs k m :=
  ⟨0, 1, hasPositivePadeExpRecipCoeffs_one 0⟩

private lemma padeExpRecipCoeff_zero_two_step (n : ℕ) (hn : 2 ≤ n) : padeExpRecipCoeff 0 2 n =
    padeExpRecipCoeff 0 2 (n - 1) - (1 / 2 : ℚ) * padeExpRecipCoeff 0 2 (n - 2) := by
  have hw2 : padeExpOmega 0 2 2 = 1 / 2 := by
    rw [padeExpOmega_zero_left, ite_eq_left le_rfl]; norm_num
  rw [padeExpRecipCoeff_eq_sum_of_pos (by omega), min_eq_left hn,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    padeExpOmega_one, hw2]; norm_num; ring

/-- Exact value $c_1(0, 2) = 1$ for $q_{0,2}(z) = 1 - z + z^2 / 2$. -/
theorem padeExpRecipCoeff_zero_two_one : padeExpRecipCoeff 0 2 1 = 1 := by
  rw [padeExpRecipCoeff_succ]; simp [Finset.Icc_self, padeExpOmega_zero_left]

/-- Exact value $c_2(0, 2) = 1 / 2$ for $q_{0,2}(z) = 1 - z + z^2 / 2$. -/
theorem padeExpRecipCoeff_zero_two_two : padeExpRecipCoeff 0 2 2 = 1 / 2 := by
  rw [padeExpRecipCoeff_zero_two_step 2 le_rfl, padeExpRecipCoeff_zero_two_one,
    padeExpRecipCoeff_zero]; norm_num

/-- Exact value $c_3(0, 2) = 0$ for the even-degree denominator $q_{0,2}(z) = 1 - z + z^2 / 2$. -/
theorem padeExpRecipCoeff_zero_two_three : padeExpRecipCoeff 0 2 3 = 0 := by
  rw [padeExpRecipCoeff_zero_two_step 3 (by decide), padeExpRecipCoeff_zero_two_two,
    padeExpRecipCoeff_zero_two_one]; norm_num

/-- Exact value $c_4(0, 2) = -1 / 4$ for $q_{0,2}(z) = 1 - z + z^2 / 2$. -/
theorem padeExpRecipCoeff_zero_two_four : padeExpRecipCoeff 0 2 4 = -1 / 4 := by
  rw [padeExpRecipCoeff_zero_two_step 4 (by decide), padeExpRecipCoeff_zero_two_three,
    padeExpRecipCoeff_zero_two_two]; norm_num

/-- Sharpness of the oddness hypothesis: $(k, m) = (0, 2)$ fails positivity since $c_3(0, 2) = 0$
and $c_4(0, 2) = -1 / 4$. -/
theorem not_hasPositivePadeExpRecipCoeffs_zero_two : ¬ HasPositivePadeExpRecipCoeffs 0 2 :=
  fun h ↦ lt_irrefl 0 (padeExpRecipCoeff_zero_two_three ▸ h 3)

/-- Non-tautology witness for `HasPositivePadeExpRecipCoeffs`. -/
theorem exists_not_hasPositivePadeExpRecipCoeffs : ∃ k m, ¬ HasPositivePadeExpRecipCoeffs k m :=
  ⟨0, 2, not_hasPositivePadeExpRecipCoeffs_zero_two⟩

end PaperLib.NumericalAnalysis.Approximation
