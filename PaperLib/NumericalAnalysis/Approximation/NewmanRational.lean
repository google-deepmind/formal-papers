/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Newman's Root-Exponential Rational Approximation of `|x|` on `[-1, 1]`

This module formalizes D. J. Newman's (1964) quantitative root-exponential rational approximation
theorem for `x ↦ |x|` on `[-1, 1]`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.Approximation.newmanXi`: Newman's exponential parameter
  `ξ = Real.exp (-1 / √n)`.
* `PaperLib.NumericalAnalysis.Approximation.newmanPolyP`,
  `PaperLib.NumericalAnalysis.Approximation.newmanPoly`: auxiliary monic polynomial
  `p_n(X) = ∏_{k < n} (X + ξ^k)` and its real evaluation.
* `PaperLib.NumericalAnalysis.Approximation.newmanNumP`,
  `PaperLib.NumericalAnalysis.Approximation.newmanDenomP`,
  `PaperLib.NumericalAnalysis.Approximation.newmanRat`: cleared numerator and denominator
  polynomials and Newman's even rational approximant
  `r_n(x) = x * (p_n(x) - p_n(-x)) / (p_n(x) + p_n(-x))`.

## Main results

* `PaperLib.NumericalAnalysis.Approximation.monic_newmanPolyP`,
  `PaperLib.NumericalAnalysis.Approximation.natDegree_newmanPolyP`,
  `PaperLib.NumericalAnalysis.Approximation.natDegree_newmanDenomP_le`,
  `PaperLib.NumericalAnalysis.Approximation.natDegree_newmanNumP_le_succ`,
  `PaperLib.NumericalAnalysis.Approximation.natDegree_newmanNumP_le_of_even`: monicity and degree
  bounds (including `≤ n` for even `n`).
* `PaperLib.NumericalAnalysis.Approximation.newmanRat_neg`,
  `PaperLib.NumericalAnalysis.Approximation.newmanRat_zero`,
  `PaperLib.NumericalAnalysis.Approximation.newmanDenom_pos`,
  `PaperLib.NumericalAnalysis.Approximation.eval_newmanDenomP_pos`,
  `PaperLib.NumericalAnalysis.Approximation.continuous_newmanPoly`,
  `PaperLib.NumericalAnalysis.Approximation.continuous_newmanRat`: even symmetry, pole-freeness,
  and continuity on `ℝ`.
* `PaperLib.NumericalAnalysis.Approximation.newman_abs_error_le`: quantitative uniform bound
  `| |x| - newmanRat n x | ≤ 3 * Real.exp (-Real.sqrt n)` on `[-1, 1]` for `n ≥ 4`.

## References

* D. J. Newman, *Rational approximation to $|x|$*, Michigan Math. J. 11 (1964), 11–14,
  doi:10.1307/mmj/1028999029.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2013, ISBN 978-1-61197-239-9.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-02888-9,
  ISBN 978-3-540-50627-0.
* Toby Driscoll, Yuji Nakatsukasa, Lloyd N. Trefethen, *AAA Rational Approximation on a
  Continuum*, arXiv:2305.03677 (2023) (source licensed under CC BY 4.0).

## Tags

rational approximation, Newman approximant, absolute value, root-exponential convergence
-/

public section

open Polynomial

namespace PaperLib.NumericalAnalysis.Approximation

/-! ### Newman's Rational Approximant to `|x|` -/

section Newman

/-- Newman's exponential parameter `ξ = exp(-1 / √n)`. -/
@[expose] noncomputable def newmanXi (n : ℕ) : ℝ := Real.exp (-1 / Real.sqrt n)

/-- At `n = 0`, `newmanXi 0 = 1`. -/
@[simp]
theorem newmanXi_zero : newmanXi 0 = 1 := by
  simp [newmanXi]

/-- `newmanXi n` is strictly positive for all `n`. -/
theorem newmanXi_pos (n : ℕ) : 0 < newmanXi n := Real.exp_pos _

/-- For `n ≥ 1`, `newmanXi n < 1`. -/
theorem newmanXi_lt_one {n : ℕ} (hn : 1 ≤ n) : newmanXi n < 1 := by
  rw [newmanXi, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hn))

/-- `newmanXi n ≤ 1` for all `n`. -/
theorem newmanXi_le_one (n : ℕ) : newmanXi n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (newmanXi_lt_one hn).le

/-- `newmanXi n ^ n = Real.exp (-Real.sqrt n)` for all `n`. -/
theorem newmanXi_pow_self (n : ℕ) : newmanXi n ^ n = Real.exp (-Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [newmanXi, ← Real.exp_natCast_mul]
    congr 1
    have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    field_simp [hsqrt_pos.ne']
    linarith

/-- Newman's auxiliary polynomial `p_n(X) = ∏_{k=0}^{n-1} (X + ξ^k)` in `ℝ[X]`. -/
@[expose] noncomputable def newmanPolyP (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range n, (Polynomial.X + Polynomial.C (newmanXi n ^ k))

/-- At `n = 0`, `newmanPolyP 0 = 1`. -/
@[simp]
theorem newmanPolyP_zero : newmanPolyP 0 = 1 := by
  simp [newmanPolyP]

/-- `newmanPolyP n` is monic. -/
theorem monic_newmanPolyP (n : ℕ) : (newmanPolyP n).Monic := by
  rw [newmanPolyP]
  exact Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C _

/-- `newmanPolyP n` is nonzero for all `n`. -/
theorem newmanPolyP_ne_zero (n : ℕ) : newmanPolyP n ≠ 0 :=
  (monic_newmanPolyP n).ne_zero

/-- `newmanPolyP n` has exact degree `n`. -/
@[simp, grind =]
theorem natDegree_newmanPolyP (n : ℕ) : (newmanPolyP n).natDegree = n := by
  rw [newmanPolyP, Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
    Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

/-- Real evaluation of Newman's auxiliary polynomial `p_n(x) = ∏_{k=0}^{n-1} (x + ξ^k)`. -/
@[expose] noncomputable def newmanPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, (x + newmanXi n ^ k)

/-- At `n = 0`, `newmanPoly 0 x = 1`. -/
@[simp]
theorem newmanPoly_zero (x : ℝ) : newmanPoly 0 x = 1 := by
  simp [newmanPoly]

/-- Evaluating `newmanPolyP n` at `x` recovers `newmanPoly n x`. -/
@[simp, grind =]
theorem eval_newmanPolyP (n : ℕ) (x : ℝ) : (newmanPolyP n).eval x = newmanPoly n x := by
  rw [newmanPolyP, newmanPoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Numerator polynomial `X * (p_n(X) - p_n(-X))` of Newman's rational approximant. -/
@[expose] noncomputable def newmanNumP (n : ℕ) : ℝ[X] :=
  Polynomial.X * (newmanPolyP n - (newmanPolyP n).comp (-Polynomial.X))

/-- Evaluating `newmanNumP n` at `x` yields `x * (newmanPoly n x - newmanPoly n (-x))`. -/
@[simp, grind =]
theorem eval_newmanNumP (n : ℕ) (x : ℝ) :
    (newmanNumP n).eval x = x * (newmanPoly n x - newmanPoly n (-x)) := by
  simp [newmanNumP, Polynomial.eval_comp]

/-- Denominator polynomial `p_n(X) + p_n(-X)` of Newman's rational approximant. -/
@[expose] noncomputable def newmanDenomP (n : ℕ) : ℝ[X] :=
  newmanPolyP n + (newmanPolyP n).comp (-Polynomial.X)

/-- Evaluating `newmanDenomP n` at `x` yields `newmanPoly n x + newmanPoly n (-x)`. -/
@[simp, grind =]
theorem eval_newmanDenomP (n : ℕ) (x : ℝ) :
    (newmanDenomP n).eval x = newmanPoly n x + newmanPoly n (-x) := by
  simp [newmanDenomP, Polynomial.eval_comp]

/-- Newman's rational approximant `r_n(x) = x * (p_n(x) - p_n(-x)) / (p_n(x) + p_n(-x))`. -/
@[expose] noncomputable def newmanRat (n : ℕ) (x : ℝ) : ℝ :=
  x * (newmanPoly n x - newmanPoly n (-x)) / (newmanPoly n x + newmanPoly n (-x))

/-- `newmanRat n x` equals `(newmanNumP n).eval x / (newmanDenomP n).eval x`. -/
theorem newmanRat_eq_eval_div (n : ℕ) (x : ℝ) :
    newmanRat n x = (newmanNumP n).eval x / (newmanDenomP n).eval x := by
  simp [newmanRat]

private theorem coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) := by simp
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : m = k
    · subst h; simp [mul_comm]
    · simp [h]

private theorem natDegree_comp_neg_X_le (p : ℝ[X]) :
    (p.comp (-Polynomial.X)).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_comp_le.trans_eq (by simp)

/-- `newmanDenomP n` has degree at most `n`. -/
theorem natDegree_newmanDenomP_le (n : ℕ) : (newmanDenomP n).natDegree ≤ n := by
  rw [newmanDenomP]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_newmanPolyP n).le ?_)
  exact (natDegree_comp_neg_X_le _).trans_eq (natDegree_newmanPolyP n)

/-- For all `n`, `newmanNumP n` has degree at most `n + 1`. -/
theorem natDegree_newmanNumP_le_succ (n : ℕ) : (newmanNumP n).natDegree ≤ n + 1 := by
  rw [newmanNumP]
  have hsub : (newmanPolyP n - (newmanPolyP n).comp (-Polynomial.X)).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_newmanPolyP n).le
      ((natDegree_comp_neg_X_le _).trans_eq (natDegree_newmanPolyP n)))
  refine Polynomial.natDegree_mul_le.trans ?_
  simpa [Polynomial.natDegree_X, Nat.add_comm] using Nat.add_le_add_left hsub 1

/-- For even `n`, the leading `X^n` terms cancel in `p_n(X) - p_n(-X)`, so `newmanNumP n` has
degree at most `n`. -/
theorem natDegree_newmanNumP_le_of_even {n : ℕ} (hn : Even n) :
    (newmanNumP n).natDegree ≤ n := by
  rw [newmanNumP]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  · have hsub : (newmanPolyP n - (newmanPolyP n).comp (-Polynomial.X)).natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_sub, coeff_comp_neg_X]
      rcases eq_or_lt_of_le (Nat.le_of_pred_lt hk) with rfl | hgt
      · simp [hn.neg_one_pow]
      · have hz : (newmanPolyP n).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_newmanPolyP]; exact hgt)
        simp [hz]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X]
    omega

/-- Even symmetry of Newman's rational approximant: `newmanRat n (-x) = newmanRat n x`. -/
@[simp, grind =]
theorem newmanRat_neg (n : ℕ) (x : ℝ) : newmanRat n (-x) = newmanRat n x := by
  rw [newmanRat, newmanRat, neg_neg]
  have hnum : (-x) * (newmanPoly n (-x) - newmanPoly n x) =
      x * (newmanPoly n x - newmanPoly n (-x)) := by ring
  rw [hnum, add_comm (newmanPoly n (-x))]

/-- `newmanRat n 0 = 0`. -/
@[simp, grind =]
theorem newmanRat_zero (n : ℕ) : newmanRat n 0 = 0 := by simp [newmanRat]

/-- For `x ≥ 0`, `newmanPoly n x > 0`. -/
theorem newmanPoly_pos_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < newmanPoly n x := by
  rw [newmanPoly]
  exact Finset.prod_pos fun k _ ↦ add_pos_of_nonneg_of_pos hx (pow_pos (newmanXi_pos n) k)

/-- For `n ≥ 1` and `x > 0`, `|newmanPoly n (-x)| < newmanPoly n x`. -/
theorem abs_newmanPoly_neg_lt_of_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    |newmanPoly n (-x)| < newmanPoly n x := by
  by_cases hzero : ∃ k ∈ Finset.range n, -x + newmanXi n ^ k = 0
  · rcases hzero with ⟨k, hk, hzk⟩
    rw [newmanPoly, Finset.prod_eq_zero hk hzk, abs_zero]
    exact newmanPoly_pos_of_nonneg n hx.le
  · push Not at hzero
    rw [newmanPoly, newmanPoly, Finset.abs_prod]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun k hk ↦ abs_pos.mpr (hzero k hk))
      (fun k _ ↦ abs_lt.mpr ⟨by linarith [pow_pos (newmanXi_pos n) k],
        by linarith [pow_pos (newmanXi_pos n) k]⟩)
      (Finset.nonempty_range_iff.mpr (by omega))

/-- Pole-freeness of Newman's approximant on `ℝ`:
`newmanPoly n x + newmanPoly n (-x) > 0` for all `n` and `x : ℝ`. -/
theorem newmanDenom_pos (n : ℕ) (x : ℝ) :
    0 < newmanPoly n x + newmanPoly n (-x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [newmanPoly_zero, newmanPoly_zero]
    norm_num
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hlt := abs_newmanPoly_neg_lt_of_pos hn (neg_pos.mpr hx)
      rw [neg_neg] at hlt
      linarith [neg_abs_le (newmanPoly n x)]
    · rw [neg_zero]
      linarith [newmanPoly_pos_of_nonneg n (le_refl (0 : ℝ))]
    · linarith [abs_newmanPoly_neg_lt_of_pos hn hx, neg_abs_le (newmanPoly n (-x))]

/-- The denominator polynomial `newmanDenomP n` is strictly positive everywhere on `ℝ`. -/
theorem eval_newmanDenomP_pos (n : ℕ) (x : ℝ) : 0 < (newmanDenomP n).eval x := by
  rw [eval_newmanDenomP]
  exact newmanDenom_pos n x

/-- `newmanPoly n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_newmanPoly (n : ℕ) : Continuous (newmanPoly n) := by
  have hprod : ∀ s : Finset ℕ, Continuous fun x ↦ ∏ k ∈ s, (x + newmanXi n ^ k) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact continuous_mul.comp ((continuous_id.add continuous_const).prodMk ih)
  exact hprod (Finset.range n)

/-- `newmanRat n` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_newmanRat (n : ℕ) : Continuous (newmanRat n) := by
  unfold newmanRat
  fun_prop (disch := exact fun x ↦ (newmanDenom_pos n x).ne')

private theorem exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hbound := Real.exp_bound (x := t) (abs_le.mpr ⟨by linarith, ht1⟩) (n := 3) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hbound
  norm_num [Nat.factorial] at hbound
  rw [abs_of_nonneg ht0] at hbound
  have hcub : t ^ 3 * (4 / 18) ≤ t ^ 2 / 2 := by nlinarith
  linarith [(abs_sub_le_iff.mp hbound).1]

private theorem one_sub_div_one_add_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 - t) / (1 + t) ≤ Real.exp (-2 * t) := by
  let h : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp (2 * u) - (1 + u)
  have hderiv : ∀ u : ℝ, HasDerivAt h ((1 - 2 * u) * Real.exp (2 * u) - 1) u := by
    intro u
    have hid := hasDerivAt_id u
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (0 - 1) u := (hasDerivAt_const u (1 : ℝ)).sub hid
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (Real.exp (2 * u) * (2 * 1)) u :=
      (Real.hasDerivAt_exp (2 * u)).comp u (hid.const_mul 2)
    have h3 : HasDerivAt (fun v : ℝ ↦ 1 + v) (0 + 1) u := (hasDerivAt_const u (1 : ℝ)).add hid
    convert (h1.mul h2).sub h3 using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
    rw [(hderiv u).deriv]
    have hle : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 * u)).le
    rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hle0 : h t ≤ h 0 := hanti (by simp) ht ht
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hle0
  rw [div_le_iff₀ (by linarith : 0 < 1 + t)]
  have hmul : (1 - t) * Real.exp (2 * t) ≤ 1 + t := by linarith
  have hfin := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-2 * t)).le
  rw [mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero, mul_one] at hfin
  linarith

private theorem exp_neg_sqrt_le_quarter {n : ℕ} (hn : 4 ≤ n) :
    Real.exp (-Real.sqrt n) ≤ 1 / 4 := by
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp (Real.sqrt n) := by
    have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    exact (by nlinarith : (4 : ℝ) ≤ Real.exp 1 ^ 2).trans
      (hexp2.le.trans (Real.exp_le_exp.mpr hsqrt2))
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

private theorem exists_pow_bracket {ξ x : ℝ} (hx_hi : x ≤ 1) {n : ℕ} (hx_lo : ξ ^ n < x) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ξ ^ m < x ∧ x ≤ ξ ^ (m - 1) := by
  induction n with
  | zero => simp at hx_lo; linarith
  | succ k ih =>
    by_cases h : ξ ^ k < x
    · rcases ih h with ⟨m, hm1, hmk, hlo, hhi⟩
      exact ⟨m, hm1, Nat.le_succ_of_le hmk, hlo, hhi⟩
    · push Not at h
      exact ⟨k + 1, Nat.succ_pos k, le_rfl, hx_lo, by simpa using h⟩

private theorem newman_sum_xi_ge {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt n / 2 ≤ ∑ j ∈ Finset.range n, newmanXi n ^ (j + 1) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
  set t : ℝ := 1 / Real.sqrt n with ht_def
  have ht0 : 0 < t := div_pos one_pos hsqrt_pos
  have ht_half : t ≤ 1 / 2 := by
    rw [ht_def, div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hξ : newmanXi n = Real.exp (-t) := by rw [newmanXi, ht_def, neg_div]
  have hξ_ne1 : newmanXi n ≠ 1 := ne_of_lt (newmanXi_lt_one (by omega))
  -- Step 1: Rewrite the geometric sum in closed form.
  have hgeom : ∑ j ∈ Finset.range n, newmanXi n ^ (j + 1) =
      (1 - Real.exp (-Real.sqrt n)) / (Real.exp t - 1) := by
    have hsum : ∑ j ∈ Finset.range n, newmanXi n ^ (j + 1) =
        newmanXi n * ∑ j ∈ Finset.range n, newmanXi n ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hsum, geom_sum_eq hξ_ne1, newmanXi_pow_self, hξ]
    have hexp_ne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht0).ne'
    have hneg_ne : Real.exp (-t) - 1 ≠ 0 := by rw [← hξ]; exact sub_ne_zero.mpr hξ_ne1
    have hprod : Real.exp (-t) * (Real.exp t - 1) = -(Real.exp (-t) - 1) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      ring
    rw [mul_div_assoc', div_eq_div_iff hneg_ne hexp_ne,
      show Real.exp (-t) * (Real.exp (-Real.sqrt n) - 1) * (Real.exp t - 1) =
        (Real.exp (-t) * (Real.exp t - 1)) * (Real.exp (-Real.sqrt n) - 1) by ring, hprod]
    ring
  -- Step 2: Compare `1 - exp(-√n) ≥ 3/4` against `exp(t) - 1 ≤ 3t/2`.
  rw [hgeom]
  have hexp_neg_le : Real.exp (-Real.sqrt n) ≤ 1 / 4 := exp_neg_sqrt_le_quarter hn
  have hexp_t_le : Real.exp t - 1 ≤ 3 / 2 * t := by
    have hle := exp_le_one_add_add_sq ht0.le (ht_half.trans (by norm_num))
    nlinarith
  have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  have hprod_t : Real.sqrt n * t = 1 := by rw [ht_def, mul_one_div_cancel hsqrt_pos.ne']
  nlinarith

private theorem abs_newmanPoly_neg_div_le {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx_lo : newmanXi n ^ n < x) (hx_hi : x ≤ 1) :
    |newmanPoly n (-x)| / newmanPoly n x ≤ Real.exp (-Real.sqrt n) := by
  have hξ0 : 0 < newmanXi n := newmanXi_pos n
  have hξ1 : newmanXi n < 1 := newmanXi_lt_one (by omega)
  have hx0 : 0 < x := lt_trans (pow_pos hξ0 n) hx_lo
  obtain ⟨m, hm1, hmn, hmlo, hmhi⟩ := exists_pow_bracket hx_hi hx_lo
  let a : ℕ → ℝ := fun j ↦ (1 - newmanXi n ^ j) / (1 + newmanXi n ^ j)
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hξ0.le hξ1.le)) (add_pos one_pos (pow_pos hξ0 j)).le
  have ha_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → a j₁ ≤ a j₂ := fun {j₁ j₂} hle ↦ by
    have hpow := pow_le_pow_of_le_one hξ0.le hξ1.le hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Step 1: Split the product at `m` where `ξ^m < x ≤ ξ^(m - 1)`.
  have hsplit : |newmanPoly n (-x)| / newmanPoly n x =
      (∏ k ∈ Finset.range m, |newmanXi n ^ k - x| / (x + newmanXi n ^ k)) *
        ∏ k ∈ Finset.Ico m n, |newmanXi n ^ k - x| / (x + newmanXi n ^ k) := by
    rw [newmanPoly, newmanPoly, Finset.abs_prod, ← Finset.prod_div_distrib]
    have hcongr : ∀ k ∈ Finset.range n,
        |-x + newmanXi n ^ k| / (x + newmanXi n ^ k) =
          |newmanXi n ^ k - x| / (x + newmanXi n ^ k) := fun k _ ↦ by
      rw [show -x + newmanXi n ^ k = newmanXi n ^ k - x by ring]
    rw [Finset.prod_congr rfl hcongr, ← Finset.prod_range_mul_prod_Ico _ hmn]
  -- Step 2: Bound the prefix product `0 ≤ k < m`.
  have hleft :
      ∏ k ∈ Finset.range m, |newmanXi n ^ k - x| / (x + newmanXi n ^ k) ≤
        ∏ j ∈ Finset.range m, a (j + 1) := by
    have hterm : ∀ k ∈ Finset.range m,
        |newmanXi n ^ k - x| / (x + newmanXi n ^ k) ≤ a (m - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hkm : k ≤ m - 1 := by omega
      have hx_le := hmhi.trans (pow_le_pow_of_le_one hξ0.le hξ1.le hkm)
      rw [abs_of_nonneg (sub_nonneg.mpr hx_le)]
      have hdiv : (newmanXi n ^ k - x) / (x + newmanXi n ^ k) ≤
          (newmanXi n ^ k - newmanXi n ^ m) / (newmanXi n ^ m + newmanXi n ^ k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hmlo, pow_pos hξ0 k]
      have hpow_eq : newmanXi n ^ m = newmanXi n ^ k * newmanXi n ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
      have heq : (newmanXi n ^ k - newmanXi n ^ m) / (newmanXi n ^ m + newmanXi n ^ k) =
          a (m - k) := by
        have hpk : newmanXi n ^ k ≠ 0 := (pow_pos hξ0 k).ne'
        rw [hpow_eq]; dsimp only [a]; field_simp [hpk]; ring
      exact hdiv.trans_eq heq
    calc
      ∏ k ∈ Finset.range m, |newmanXi n ^ k - x| / (x + newmanXi n ^ k)
        ≤ ∏ k ∈ Finset.range m, a (m - k) :=
          Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg (abs_nonneg _) (by positivity)) hterm
      _ = ∏ j ∈ Finset.range m, a (j + 1) := by
          refine Finset.prod_bij (fun k _ ↦ m - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk; rw [Finset.mem_range] at hk; congr 1; omega
  -- Step 3: Bound the suffix product `m ≤ k < n`.
  have hright :
      ∏ k ∈ Finset.Ico m n, |newmanXi n ^ k - x| / (x + newmanXi n ^ k) ≤
        ∏ j ∈ Finset.range (n - m), a (m + j + 1) := by
    have hterm : ∀ k ∈ Finset.Ico m n,
        |newmanXi n ^ k - x| / (x + newmanXi n ^ k) ≤ a (k - m + 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hxk : newmanXi n ^ k < x :=
        lt_of_le_of_lt (pow_le_pow_of_le_one hξ0.le hξ1.le hk.1) hmlo
      rw [abs_of_neg (sub_neg.mpr hxk), neg_sub]
      have hdiv : (x - newmanXi n ^ k) / (x + newmanXi n ^ k) ≤
          (newmanXi n ^ (m - 1) - newmanXi n ^ k) / (newmanXi n ^ (m - 1) + newmanXi n ^ k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hmhi, pow_pos hξ0 k]
      have hpow_eq : newmanXi n ^ k = newmanXi n ^ (m - 1) * newmanXi n ^ (k - m + 1) := by
        rw [← pow_add]; congr 1; omega
      have heq : (newmanXi n ^ (m - 1) - newmanXi n ^ k) /
          (newmanXi n ^ (m - 1) + newmanXi n ^ k) = a (k - m + 1) := by
        have hpm : newmanXi n ^ (m - 1) ≠ 0 := (pow_pos hξ0 (m - 1)).ne'
        rw [hpow_eq]; dsimp only [a]; field_simp [hpm]
      exact hdiv.trans_eq heq
    calc
      ∏ k ∈ Finset.Ico m n, |newmanXi n ^ k - x| / (x + newmanXi n ^ k)
        ≤ ∏ k ∈ Finset.Ico m n, a (k - m + 1) :=
          Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg (abs_nonneg _) (by positivity)) hterm
      _ = ∏ j ∈ Finset.range (n - m), a (j + 1) := by
          refine Finset.prod_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k _; rfl
      _ ≤ ∏ j ∈ Finset.range (n - m), a (m + j + 1) :=
          Finset.prod_le_prod₀ (fun j _ ↦ ha_nonneg _) fun j _ ↦ ha_mono (by omega)
  -- Step 4: Recombine into `∏_{j=1}^n a(j)` and apply `(1 - t)/(1 + t) ≤ exp(-2t)`.
  have hprod_comb :
      (∏ j ∈ Finset.range m, a (j + 1)) * (∏ j ∈ Finset.range (n - m), a (m + j + 1)) =
        ∏ j ∈ Finset.range n, a (j + 1) := by
    have hmul := Finset.prod_range_add (fun j ↦ a (j + 1)) m (n - m)
    rw [Nat.add_sub_of_le hmn] at hmul
    rw [← hmul]
  have hprod_exp : ∏ j ∈ Finset.range n, a (j + 1) ≤ Real.exp (-Real.sqrt n) := by
    calc
      ∏ j ∈ Finset.range n, a (j + 1)
        ≤ ∏ j ∈ Finset.range n, Real.exp (-2 * newmanXi n ^ (j + 1)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ ha_nonneg _) fun j _ ↦
            one_sub_div_one_add_le_exp (pow_pos hξ0 (j + 1)).le
      _ = Real.exp (∑ j ∈ Finset.range n, -2 * newmanXi n ^ (j + 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-2 * ∑ j ∈ Finset.range n, newmanXi n ^ (j + 1)) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-Real.sqrt n) := Real.exp_le_exp.mpr (by linarith [newman_sum_xi_ge hn])
  rw [hsplit]
  exact ((mul_le_mul hleft hright (Finset.prod_nonneg fun k _ ↦ div_nonneg (abs_nonneg _)
    (by positivity)) (Finset.prod_nonneg fun j _ ↦ ha_nonneg _)).trans_eq hprod_comb).trans
    hprod_exp

/-- **Newman's Root-Exponential Rational Approximation Theorem**: for `n ≥ 4` and `x ∈ [-1, 1]`,
`| |x| - newmanRat n x | ≤ 3 * exp(-√n)`. -/
theorem newman_abs_error_le {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x| - newmanRat n x)| ≤ 3 * Real.exp (-Real.sqrt n) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |y - newmanRat n y| ≤ 3 * Real.exp (-Real.sqrt n) by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]; exact hnonneg x hx0 hx.2
    · rw [abs_of_nonpos hx0, ← newmanRat_neg]
      exact hnonneg (-x) (neg_nonneg.mpr hx0) (by linarith [hx.1])
  intro y hy0 hy1
  have hden_pos : 0 < newmanPoly n y + newmanPoly n (-y) := newmanDenom_pos n y
  have hpy_pos : 0 < newmanPoly n y := newmanPoly_pos_of_nonneg n hy0
  have hdiff : y - newmanRat n y =
      2 * y * newmanPoly n (-y) / (newmanPoly n y + newmanPoly n (-y)) := by
    rw [newmanRat]; field_simp [hden_pos.ne']; ring
  by_cases hsmall : y ≤ newmanXi n ^ n
  · -- Case 1: `y ≤ ξ^n`, where all factors of `p_n(-y)` remain nonnegative.
    have hpny_pos : 0 < newmanPoly n (-y) := by
      rw [newmanPoly]
      refine Finset.prod_pos fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      linarith [pow_lt_pow_right_of_lt_one₀ (newmanXi_pos n) (newmanXi_lt_one (by omega)) hk]
    have hpny_le : newmanPoly n (-y) ≤ newmanPoly n y := by
      rw [newmanPoly, newmanPoly]
      refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ by linarith)
      rw [Finset.mem_range] at hk
      linarith [pow_lt_pow_right_of_lt_one₀ (newmanXi_pos n) (newmanXi_lt_one (by omega)) hk]
    rw [hdiff, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
    have hle_y : 2 * y * newmanPoly n (-y) / (newmanPoly n y + newmanPoly n (-y)) ≤ y := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    linarith [hsmall.trans_eq (newmanXi_pow_self n), Real.exp_pos (-Real.sqrt n)]
  · -- Case 2: `ξ^n < y ≤ 1`, bounded via `|p_n(-y)| / p_n(y) ≤ exp(-√n) ≤ 1/4`.
    push Not at hsmall
    have habs_le : |newmanPoly n (-y)| ≤ Real.exp (-Real.sqrt n) * newmanPoly n y :=
      (div_le_iff₀ hpy_pos).mp (abs_newmanPoly_neg_div_le hn hsmall hy1)
    have hexp_le : Real.exp (-Real.sqrt n) ≤ 1 / 4 := exp_neg_sqrt_le_quarter hn
    have hden_ge : (1 - Real.exp (-Real.sqrt n)) * newmanPoly n y ≤
        newmanPoly n y + newmanPoly n (-y) := by linarith [neg_abs_le (newmanPoly n (-y))]
    have hden_ge34 : 3 / 4 * newmanPoly n y ≤ newmanPoly n y + newmanPoly n (-y) := by nlinarith
    have hnum_le : 2 * y * |newmanPoly n (-y)| ≤ 2 * Real.exp (-Real.sqrt n) * newmanPoly n y := by
      have h1 : 2 * y * |newmanPoly n (-y)| ≤ 2 * 1 * |newmanPoly n (-y)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    rw [hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy0, div_le_iff₀ hden_pos]
    have hexp_pos : 0 < Real.exp (-Real.sqrt n) := Real.exp_pos _
    nlinarith

-- Concrete degree-4 sanity example on `[-1, 1]`.
example :
    (newmanNumP 4).natDegree ≤ 4 ∧ (newmanDenomP 4).natDegree ≤ 4 ∧
      (∀ x : ℝ, 0 < (newmanDenomP 4).eval x) ∧ newmanRat 4 0 = 0 ∧
      (∀ x : ℝ, newmanRat 4 (-x) = newmanRat 4 x) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x| - newmanRat 4 x)| ≤ 3 * Real.exp (-2) := by
  refine ⟨natDegree_newmanNumP_le_of_even ⟨2, rfl⟩, natDegree_newmanDenomP_le 4,
    eval_newmanDenomP_pos 4, newmanRat_zero 4, newmanRat_neg 4, fun x hx ↦ ?_⟩
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h := newman_abs_error_le (n := 4) le_rfl hx
  rwa [hsqrt4] at h

end Newman

end PaperLib.NumericalAnalysis.Approximation
