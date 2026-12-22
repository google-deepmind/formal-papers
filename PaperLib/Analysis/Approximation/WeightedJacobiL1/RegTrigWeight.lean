module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.FejerKernel
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Modulus
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Summability.Kernels
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Regularized Trigonometric Jacobi Weights and Fejér-Smoothed Majorants

Constructs the regularized trigonometric Jacobi weight `Polynomial.jacobiRegTrigWeight` and its
Fejér-smoothed trigonometric polynomial approximant `Polynomial.jacobiRegTrigPoly` of degree
`s * (n - 1)`, together with uniform two-sided pointwise equivalence
`Polynomial.jacobiRegTrigPoly_bounds` and the logarithmic derivative estimate
`Polynomial.jacobiRegTrigPoly_abs_deriv_le`, under standard Lean axioms.

## Main declarations

* `Polynomial.jacobiRegTrigWeight`, `Polynomial.jacobiRegTrigWeight_def`,
  `Polynomial.jacobiRegTrigWeight_apply`, `Polynomial.jacobiRegTrigWeight_pos`,
  `Polynomial.continuous_jacobiRegTrigWeight`, `Polynomial.jacobiRegTrigWeight_periodic`,
  `Polynomial.jacobiRegTrigWeight_add_pi`.
* `Polynomial.jacobiRegTrigPoly`, `Polynomial.jacobiRegTrigPoly_def`,
  `Polynomial.jacobiRegTrigPoly_apply`, `Polynomial.jacobiRegTrigPoly_periodic`,
  `Polynomial.jacobiRegTrigPoly_add_pi`, `Polynomial.jacobiRegTrigPoly_bounds`,
  `Polynomial.jacobiRegTrigPoly_mem_trigPolySubspace`, `Polynomial.jacobiRegTrigPoly_abs_deriv_le`,
  `Polynomial.continuous_jacobiRegTrigPoly`,
  `Polynomial.intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Private Fejér kernel and periodic integral helpers -/

private lemma intervalIntegral_neg_pi_pi_even' {F : ℝ → ℝ} (hF_even : ∀ θ, F (-θ) = F θ)
    (hF_int : IntervalIntegrable F volume 0 Real.pi) :
    ∫ θ in (-Real.pi)..Real.pi, F θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, F θ := by
  have heven : (fun x ↦ F (-x)) = F := _root_.funext hF_even
  have hleft_int : IntervalIntegrable F volume (-Real.pi) 0 := by
    simpa only [neg_zero, heven] using ((IntervalIntegrable.iff_comp_neg).mp hF_int).symm
  have hleft : ∫ θ in (-Real.pi)..0, F θ = ∫ θ in (0 : ℝ)..Real.pi, F θ := by
    simpa only [neg_zero, hF_even] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) F).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hF_int, hleft, two_mul]

private lemma periodic_integral_add_right' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (u + c) = ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [intervalIntegral.integral_comp_add_right f c]
  have hpeq := hf.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  rwa [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq

private lemma periodic_integral_sub_left' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (θ - u) = ∫ v in (-Real.pi)..Real.pi, f v := by
  have hcomp := intervalIntegral.integral_comp_sub_left f θ (a := -Real.pi) (b := Real.pi)
  have hpeq := hf.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
  rw [show θ - Real.pi + 2 * Real.pi = θ - -Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq
  exact hcomp.trans hpeq

private lemma split_interval_three' {f : ℝ → ℝ} {a b c d : ℝ}
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c)
    (h3 : IntervalIntegrable f volume c d) :
    ∫ x in a..d, f x = (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma fourier_sub_eq' (k : ℤ) (t u : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) k ((t - u : ℝ) : AddCircle (2 * Real.pi)) =
      AddCircle.fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) *
        AddCircle.fourier (T := 2 * Real.pi) (-k) (u : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ←
      Complex.exp_add]
  congr 1; push_cast; ring

private lemma hasDerivAt_fourier_two_pi' (k : ℤ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ AddCircle.fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi)))
      (Complex.I * (k : ℂ) * AddCircle.fourier (T :=
          2 * Real.pi) k (t : AddCircle (2 * Real.pi))) t := by
  have hf := AddCircle.hasDerivAt_fourier (2 * Real.pi) k t
  have hfac : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * Real.pi : ℝ) = Complex.I * (k : ℂ) :=
    by push_cast; field_simp [Real.pi_ne_zero]
  rwa [hfac] at hf

private lemma fejerReal_eq_sum' (n : ℕ) (v : ℝ) :
    fejerReal n v =
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) * Real.cos ((k : ℝ) * v) := by
  simp only [fejerReal_apply, AddCircle.circleFejerKernel_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddCircle.fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ) / (2 * Real.pi : ℝ) =
      (((k : ℝ) * v : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma mul_sin_sq_fejerReal' (n : ℕ) (v : ℝ) :
    (n : ℝ) * Real.sin (v / 2) ^ 2 * fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 := by
  have h := congrArg Complex.re
    (AddCircle.mul_sin_sq_circleFejerKernel_coe (T := 2 * Real.pi) n v)
  rw [show Real.pi * v / (2 * Real.pi) = v / 2 by field_simp [Real.pi_ne_zero],
    show (n : ℝ) * Real.pi * v / (2 * Real.pi) = (n : ℝ) * v / 2 by
      field_simp [Real.pi_ne_zero] ] at h
  simpa only [fejerReal_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using h

private lemma abs_sin_abs_eq_aux (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
  rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, Real.sin_neg, *]

private lemma le_fejerReal_on_inv {n : ℕ} (hn : 1 ≤ n) {v : ℝ}
    (hv : v ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) :
    (4 / Real.pi ^ 2) * (n : ℝ) ≤ fejerReal n v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi2 : Real.pi > 2 := by linarith [Real.pi_gt_three]
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [show fejerReal n 0 = (n : ℝ) by simp [fejerReal_apply]]
    have h4pi : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith)
    nlinarith
  · have habs_v : |v| ≤ 1 / (n : ℝ) := abs_le.mpr hv
    have hpos_v : 0 < |v| := abs_pos.mpr hv0
    have h1n_le : 1 / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le
    have hsin_ne : Real.sin (v / 2) ≠ 0 := fun h0 ↦ by
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := |v| / 2) (by positivity) (by linarith)
      have hs' : 0 < |Real.sin (v / 2)| := by
        rw [abs_sin_abs_eq_aux, show |v / 2| = |v| / 2 by rw [abs_div, abs_two], abs_of_pos hs]
        exact hs
      simp [h0] at hs'
    have hsin_den : |Real.sin (v / 2)| ≤ |v| / 2 := by
      simpa [abs_div] using Real.abs_sin_le_abs (x := v / 2)
    have hnv_le : (n : ℝ) * |v| / 2 ≤ Real.pi / 2 := by
      have : (n : ℝ) * |v| ≤ 1 := (le_div_iff₀' hn_pos).mp habs_v; linarith
    have hjor : (n : ℝ) * |v| / Real.pi ≤ |Real.sin ((n : ℝ) * v / 2)| := by
      have hj := Real.mul_le_sin (x := (n : ℝ) * |v| / 2) (by positivity) hnv_le
      rw [show 2 / Real.pi * ((n : ℝ) * |v| / 2) = (n : ℝ) * |v| / Real.pi by
        field_simp [Real.pi_ne_zero]] at hj
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := (n : ℝ) * |v| / 2) (by positivity)
        (by linarith)
      rwa [abs_sin_abs_eq_aux ((n : ℝ) * v / 2), show |(n : ℝ) * v / 2| = (n : ℝ) * |v| / 2 by
        rw [abs_div, abs_mul, abs_of_pos hn_pos, abs_two], abs_of_nonneg hsn]
    have hns_pos : 0 < (n : ℝ) * Real.sin (v / 2) ^ 2 := mul_pos hn_pos (sq_pos_iff.mpr hsin_ne)
    have hfeq : fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 / ((n : ℝ) * Real.sin (v / 2) ^ 2) :=
      eq_div_of_mul_eq hns_pos.ne' (by linarith [mul_sin_sq_fejerReal' n v])
    rw [hfeq, le_div_iff₀ hns_pos]
    have hsq1 : Real.sin (v / 2) ^ 2 ≤ (|v| / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (v / 2))]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_den 2
    have hsq2 : ((n : ℝ) * |v| / Real.pi) ^ 2 ≤ Real.sin ((n : ℝ) * v / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((n : ℝ) * v / 2))]; exact pow_le_pow_left₀ (by positivity) hjor 2
    calc (4 / Real.pi ^ 2) * (n : ℝ) * ((n : ℝ) * Real.sin (v / 2) ^ 2)
        ≤ (4 / Real.pi ^ 2) * (n : ℝ) * ((n : ℝ) * (|v| / 2) ^ 2) := by gcongr
      _ = ((n : ℝ) * |v| / Real.pi) ^ 2 := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ Real.sin ((n : ℝ) * v / 2) ^ 2 := hsq2

private def fejerDeriv (n : ℕ) (v : ℝ) : ℝ :=
  -∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v)

private lemma hasDerivAt_fejerReal (n : ℕ) (v : ℝ) :
    HasDerivAt (fejerReal n) (fejerDeriv n v) v := by
  rw [show fejerReal n = fun t ↦
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) * Real.cos ((k : ℝ) * t) from
    _root_.funext (fejerReal_eq_sum' n)]
  have hd : HasDerivAt (fun t ↦ ∑ k ∈ Finset.Ioo (-(n : ℤ)) n,
      (1 - |(k : ℝ)| / (n : ℝ)) * Real.cos ((k : ℝ) * t))
      (∑ k ∈ Finset.Ioo (-(n : ℤ)) n,
        (1 - |(k : ℝ)| / (n : ℝ)) * (-Real.sin ((k : ℝ) * v) * (k : ℝ))) v :=
    HasDerivAt.fun_sum fun k _ ↦ by
      simpa [mul_one] using ((Real.hasDerivAt_cos ((k : ℝ) * v)).comp v
        ((hasDerivAt_id v).const_mul (k : ℝ))).const_mul (1 - |(k : ℝ)| / (n : ℝ))
  refine hd.congr_deriv ?_
  rw [fejerDeriv, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma abs_fejerDeriv_le {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    |fejerDeriv n v| ≤ 2 * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fejerDeriv, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Ioo (-(n : ℤ)) n,
      |(1 - |(k : ℝ)| / (n : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v)| ≤ (n : ℝ) := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    have hkn : |(k : ℝ)| ≤ (n : ℝ) := by
      exact_mod_cast (abs_le.mpr ⟨hk.1.le, hk.2.le⟩ : |k| ≤ (n : ℤ))
    have h1 : |1 - |(k : ℝ)| / (n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hkn))]
      linarith [div_nonneg (abs_nonneg (k : ℝ)) hn_pos.le]
    rw [abs_mul, abs_mul]
    calc |1 - |(k : ℝ)| / (n : ℝ)| * |(k : ℝ)| * |Real.sin ((k : ℝ) * v)|
        ≤ 1 * (n : ℝ) * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = (n : ℝ) := by ring
  have hcard : ((Finset.Ioo (-(n : ℤ)) n).card : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Int.card_Ioo]; exact_mod_cast (show ((n : ℤ) - -(n : ℤ) - 1).toNat ≤ 2 * n by omega)
  calc ∑ k ∈ Finset.Ioo (-(n : ℤ)) n,
        |(1 - |(k : ℝ)| / (n : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v)|
      ≤ ((Finset.Ioo (-(n : ℤ)) n).card : ℝ) * (n : ℝ) :=
        (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (2 * (n : ℝ)) * (n : ℝ) := by gcongr
    _ = 2 * (n : ℝ) ^ 2 := by ring

private lemma abs_fejerDeriv_le_off_diag {n : ℕ} (hn : 1 ≤ n) {v : ℝ}
    (hv : 1 ≤ (n : ℝ) * |Real.sin (v / 2)|) :
    |fejerDeriv n v| ≤ 2 / Real.sin (v / 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin_pos : 0 < |Real.sin (v / 2)| := by nlinarith
  have hsin_sq_pos : 0 < Real.sin (v / 2) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hsin_pos)
  have hL : HasDerivAt (fun t ↦ (n : ℝ) * Real.sin (t / 2) ^ 2 * fejerReal n t)
      ((n : ℝ) * Real.sin (v / 2) * Real.cos (v / 2) * fejerReal n v +
        (n : ℝ) * Real.sin (v / 2) ^ 2 * fejerDeriv n v) v := by
    have hsin_d := (Real.hasDerivAt_sin (v / 2)).comp v ((hasDerivAt_id v).div_const 2)
    exact (((hsin_d.pow 2).const_mul (n : ℝ)).mul (hasDerivAt_fejerReal n v)).congr_deriv
      (by simp only [Function.comp_apply, id_eq, Pi.pow_apply]; ring)
  have hR : HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t / 2) ^ 2)
      ((n : ℝ) * Real.sin ((n : ℝ) * v / 2) * Real.cos ((n : ℝ) * v / 2)) v := by
    have hsin_d := (Real.hasDerivAt_sin ((n : ℝ) * v / 2)).comp v
      (((hasDerivAt_id v).const_mul (n : ℝ)).div_const 2)
    exact (hsin_d.pow 2).congr_deriv (by simp only [Function.comp_apply, id_eq]; ring)
  rw [_root_.funext (mul_sin_sq_fejerReal' n)] at hL
  have hcancel : Real.sin (v / 2) ^ 2 * fejerDeriv n v =
      Real.sin ((n : ℝ) * v / 2) * Real.cos ((n : ℝ) * v / 2) -
        Real.sin (v / 2) * Real.cos (v / 2) * fejerReal n v :=
    mul_left_cancel₀ hn_pos.ne' (by linear_combination hL.unique hR)
  have hfejer_bd : |Real.sin (v / 2) * Real.cos (v / 2) * fejerReal n v| ≤ 1 := by
    have hfeq : fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 / ((n : ℝ) * Real.sin (v / 2) ^ 2) :=
      eq_div_of_mul_eq (mul_pos hn_pos hsin_sq_pos).ne' (by linarith [mul_sin_sq_fejerReal' n v])
    have hfejer_le : fejerReal n v ≤ 1 / ((n : ℝ) * Real.sin (v / 2) ^ 2) := by
      rw [hfeq]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (fejerReal_nonneg n v)]
    calc |Real.sin (v / 2)| * |Real.cos (v / 2)| * fejerReal n v
        ≤ |Real.sin (v / 2)| * 1 * (1 / ((n : ℝ) * Real.sin (v / 2) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            hfejer_le (fejerReal_nonneg n v) (by positivity)
      _ = 1 / ((n : ℝ) * |Real.sin (v / 2)|) := by
          rw [← sq_abs (Real.sin (v / 2))]; field_simp [hsin_pos.ne', hn_pos.ne']
      _ ≤ 1 := (div_le_one (by linarith)).mpr hv
  have hsc : |Real.sin ((n : ℝ) * v / 2) * Real.cos ((n : ℝ) * v / 2)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)
  have hnum : |Real.sin (v / 2) ^ 2 * fejerDeriv n v| ≤ 2 := by
    rw [hcancel]; linarith [abs_sub (Real.sin ((n : ℝ) * v / 2) * Real.cos ((n : ℝ) * v / 2))
      (Real.sin (v / 2) * Real.cos (v / 2) * fejerReal n v)]
  rw [abs_mul, abs_of_pos hsin_sq_pos, mul_comm] at hnum
  exact (le_div_iff₀ hsin_sq_pos).mpr hnum

private lemma abs_deriv_fejerReal_pow_le {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (v : ℝ) :
    |(s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v| ≤
      2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1) / (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : 0 ≤ fejerReal n v := fejerReal_nonneg n v
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s), abs_of_nonneg (pow_nonneg hnn _)]
  by_cases hle : (n : ℝ) * |Real.sin (v / 2)| ≤ 1
  · have hden : (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) ≤ 4 ^ s := by
      calc (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) ≤ 2 ^ (2 * s) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 4 ^ s := by rw [pow_mul]; norm_num
    have hpow_eq : (n : ℝ) ^ (s - 1) * (2 * (n : ℝ) ^ 2) = 2 * (n : ℝ) ^ (s + 1) := by
      have hs1 : (s - 1) + 2 = s + 1 := by omega
      rw [show (n : ℝ) ^ (s - 1) * (2 * (n : ℝ) ^ 2) = 2 * ((n : ℝ) ^ (s - 1) * (n : ℝ) ^ 2) by
        ring, ← pow_add, hs1]
    calc (s : ℝ) * fejerReal n v ^ (s - 1) * |fejerDeriv n v|
        ≤ (s : ℝ) * (n : ℝ) ^ (s - 1) * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (fejerReal_le n v) (s - 1))
            (Nat.cast_nonneg s)) (abs_fejerDeriv_le hn v) (abs_nonneg _) (by positivity)
      _ = (2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1)) / 4 ^ s := by
          have : (4 : ℝ) ^ s ≠ 0 := by positivity
          rw [mul_assoc, hpow_eq]; field_simp [this]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · push Not at hle
    have hsin_pos : 0 < |Real.sin (v / 2)| := by nlinarith
    have hns_pos : 0 < (n : ℝ) * Real.sin (v / 2) ^ 2 :=
      mul_pos hn_pos (sq_pos_iff.mpr (abs_pos.mp hsin_pos))
    have hfeq : fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 / ((n : ℝ) * Real.sin (v / 2) ^ 2) :=
      eq_div_of_mul_eq hns_pos.ne' (by linarith [mul_sin_sq_fejerReal' n v])
    have hfejer_le : fejerReal n v ≤ 1 / ((n : ℝ) * Real.sin (v / 2) ^ 2) := by
      rw [hfeq]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hns_pos.le
    have hpow_eq : (1 / ((n : ℝ) * Real.sin (v / 2) ^ 2)) ^ (s - 1) * (2 / Real.sin (v / 2) ^ 2) =
        2 * (n : ℝ) ^ (s + 1) / ((n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) := by
      have hs1 : (s - 1) + (s + 1) = 2 * s := by omega
      have h2s : 2 * (s - 1) + 2 = 2 * s := by omega
      have hn2 : (n : ℝ) ^ (2 * s) = (n : ℝ) ^ (s - 1) * (n : ℝ) ^ (s + 1) := by
        rw [← pow_add, hs1]
      have hs2 : |Real.sin (v / 2)| ^ (2 * s) = |Real.sin (v / 2)| ^ (2 * (s - 1)) *
          |Real.sin (v / 2)| ^ 2 := by rw [← pow_add, h2s]
      rw [← sq_abs (Real.sin (v / 2)), div_pow, one_pow, mul_pow (n : ℝ), ← pow_mul, mul_pow,
        hn2, hs2]
      field_simp [hn_pos.ne', hsin_pos.ne']
    have hden : (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) ≤
        4 ^ s * ((n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) := by
      calc (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s)
          ≤ (2 * ((n : ℝ) * |Real.sin (v / 2)|)) ^ (2 * s) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 4 ^ s * ((n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) := by rw [mul_pow, pow_mul]; norm_num
    calc (s : ℝ) * fejerReal n v ^ (s - 1) * |fejerDeriv n v|
        ≤ (s : ℝ) * (1 / ((n : ℝ) * Real.sin (v / 2) ^ 2)) ^ (s - 1) *
            (2 / Real.sin (v / 2) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hfejer_le (s - 1))
            (Nat.cast_nonneg s)) (abs_fejerDeriv_le_off_diag hn hle.le) (abs_nonneg _)
            (by positivity)
      _ = 2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1) /
            (4 ^ s * ((n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s)) := by
          have : (4 : ℝ) ^ s ≠ 0 := by positivity
          rw [mul_assoc, hpow_eq]; field_simp [this]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma abs_abs_sin_sub_abs_sin_le (x y : ℝ) :
    |(|Real.sin x|) - (|Real.sin y|)| ≤ |Real.sin (x - y)| := by
  set a : ℝ := |Real.sin x|; set b : ℝ := |Real.sin y|
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg (Real.sin x)) (abs_nonneg (Real.sin y))) with
    hab | hab
  · have ha0 : a = 0 := by linarith [abs_nonneg (Real.sin x), abs_nonneg (Real.sin y)]
    have hb0 : b = 0 := by linarith [abs_nonneg (Real.sin x), abs_nonneg (Real.sin y)]
    simp [ha0, hb0]
  · have hsq : a ^ 2 - b ^ 2 = Real.sin (x - y) * Real.sin (x + y) := by
      calc a ^ 2 - b ^ 2
          = Real.sin x ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) -
              Real.sin y ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by
            simp [a, b, sq_abs, Real.sin_sq_add_cos_sq]
        _ = Real.sin (x - y) * Real.sin (x + y) := by rw [Real.sin_sub, Real.sin_add]; ring
    have hsum_bd : |Real.sin (x + y)| ≤ a + b := by
      rw [Real.sin_add]
      calc |Real.sin x * Real.cos y + Real.cos x * Real.sin y|
          ≤ |Real.sin x * Real.cos y| + |Real.cos x * Real.sin y| := abs_add_le _ _
        _ = a * |Real.cos y| + |Real.cos x| * b := by rw [abs_mul, abs_mul]
        _ ≤ a * 1 + 1 * b := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_cos_le_one _]
        _ = a + b := by ring
    refine le_of_mul_le_mul_right ?_ hab
    calc |a - b| * (a + b) = |a - b| * |a + b| := by rw [abs_of_pos hab]
      _ = |a ^ 2 - b ^ 2| := by rw [← abs_mul]; congr 1; ring
      _ = |Real.sin (x - y)| * |Real.sin (x + y)| := by rw [hsq, abs_mul]
      _ ≤ |Real.sin (x - y)| * (a + b) := mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)

private lemma abs_abs_cos_sub_abs_cos_le (x y : ℝ) :
    |(|Real.cos x|) - (|Real.cos y|)| ≤ |Real.sin (x - y)| := by
  simpa only [Real.sin_add_pi_div_two, add_sub_add_right_eq_sub] using
    abs_abs_sin_sub_abs_sin_le (x + Real.pi / 2) (y + Real.pi / 2)

private lemma rpow_le_rpow_mul_of_le_mul_of_one_le' {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 1 ≤ K) (h1 : a ≤ b * K) (h2 : b ≤ a * K) (p : ℝ) :
    a ^ p ≤ K ^ |p| * b ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, mul_comm (K ^ p)]
    exact (Real.rpow_le_rpow ha.le h1 hp).trans_eq (Real.mul_rpow hb.le (by linarith))
  · rw [abs_of_neg hp]
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hb (by linarith))
      ((div_le_iff₀ (by linarith)).mpr h2) hp.le).trans_eq ?_
    rw [Real.div_rpow hb.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith), mul_comm]

private lemma one_add_mul_abs_sin_pos (n : ℕ) (v : ℝ) :
    0 < 1 + (n : ℝ) * |Real.sin (v / 2)| :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))

private lemma rpow_sub_two_s_le {n s : ℕ} {M : ℝ} (hs : M + 2 ≤ 2 * (s : ℝ)) (v : ℝ) :
    (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ M / (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s) ≤
      (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) := by
  have hK_pos := one_add_mul_abs_sin_pos n v
  rw [← Real.rpow_natCast (1 + (n : ℝ) * |Real.sin (v / 2)|) (2 * s), ← Real.rpow_sub hK_pos]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
    (by push_cast; linarith)

private lemma integral_one_add_mul_abs_sin_inv_sq_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ v in (-Real.pi)..Real.pi, (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) ≤
      2 * Real.pi / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous (fun v : ℝ ↦ (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ)) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)).rpow
      continuous_const fun v ↦ Or.inl (one_add_mul_abs_sin_pos n v).ne'
  rw [intervalIntegral_neg_pi_pi_even' (fun v ↦ by rw [neg_div, Real.sin_neg, abs_neg])
    (hcont.intervalIntegrable 0 Real.pi)]
  have hcont2 : ContinuousOn (fun v : ℝ ↦ (1 + ((n : ℝ) / Real.pi) * v) ^ (-2 : ℝ))
      (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
      fun v hv ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (div_nonneg hn_pos.le Real.pi_pos.le) hv.1)).ne'
  have hcomp : ∫ v in (0 : ℝ)..Real.pi, (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) ≤
      ∫ v in (0 : ℝ)..Real.pi, (1 + ((n : ℝ) / Real.pi) * v) ^ (-2 : ℝ) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (hcont.intervalIntegrable 0 Real.pi)
      hcont2.intervalIntegrable fun v hv ↦ ?_
    have hjor : v / Real.pi ≤ Real.sin (v / 2) := by
      have h := Real.mul_le_sin (x := v / 2) (by linarith [hv.1]) (by linarith [hv.2])
      rwa [show 2 / Real.pi * (v / 2) = v / Real.pi by field_simp [Real.pi_ne_zero]] at h
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.1])
      (by linarith [hv.2, Real.pi_pos]))]
    refine Real.rpow_le_rpow_of_nonpos (by have := hv.1; positivity) ?_ (by norm_num)
    calc 1 + (n : ℝ) / Real.pi * v = 1 + (n : ℝ) * (v / Real.pi) := by ring
      _ ≤ 1 + (n : ℝ) * Real.sin (v / 2) := by gcongr
  have hint_exact : ∫ v in (0 : ℝ)..Real.pi, (1 + ((n : ℝ) / Real.pi) * v) ^ (-2 : ℝ) =
      Real.pi / (n : ℝ) * (1 - 1 / (1 + (n : ℝ))) := by
    have hF : ∀ v ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ -(Real.pi / (n : ℝ)) * (1 + ((n : ℝ) / Real.pi) * t)⁻¹)
          ((1 + ((n : ℝ) / Real.pi) * v) ^ (-2 : ℝ)) v := fun v hv ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hv
      have hpos : 0 < 1 + ((n : ℝ) / Real.pi) * v := by have := hv.1; positivity
      have harg : HasDerivAt (fun t ↦ 1 + ((n : ℝ) / Real.pi) * t) ((n : ℝ) / Real.pi) v := by
        simpa using ((hasDerivAt_id v).const_mul ((n : ℝ) / Real.pi)).const_add 1
      refine ((harg.inv hpos.ne').const_mul (-(Real.pi / (n : ℝ)))).congr_deriv ?_
      rw [show (1 + (n : ℝ) / Real.pi * v) ^ (-2 : ℝ) = ((1 + (n : ℝ) / Real.pi * v) ^ 2)⁻¹ by
        rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      field_simp [hn_pos.ne', Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont2.intervalIntegrable]
    simp only [mul_zero, add_zero, inv_one, mul_one, div_mul_cancel₀ _ Real.pi_ne_zero]; ring
  calc 2 * ∫ v in (0 : ℝ)..Real.pi, (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ)
      ≤ 2 * (Real.pi / (n : ℝ) * (1 - 1 / (1 + (n : ℝ)))) := by
        gcongr; exact hcomp.trans_eq hint_exact
    _ ≤ 2 * (Real.pi / (n : ℝ)) := by
        gcongr; exact mul_le_of_le_one_right (by positivity)
          (by linarith [show 0 ≤ 1 / (1 + (n : ℝ)) by positivity])
    _ = 2 * Real.pi / (n : ℝ) := by ring

private lemma le_fejerPowNormConst {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (4 ^ s * (2 * Real.pi))⁻¹ * (n : ℝ) ^ (1 - (s : ℝ)) ≤ fejerPowNormConst n s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous (fun v : ℝ ↦ fejerReal n v ^ s) := (continuous_fejerReal n).pow s
  have hpt : ∀ v ∈ Icc (-Real.pi) Real.pi, fejerReal n v ^ s ≤
      4 ^ s * (n : ℝ) ^ s * (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) := fun v _ ↦ by
    have h1 := pow_le_pow_left₀ (fejerReal_nonneg n v) (fejerReal_le_four_mul_div hn v) s
    rw [div_pow, mul_pow, ← pow_mul] at h1
    have hK_pos := one_add_mul_abs_sin_pos n v
    have hinv := inv_anti₀ (by positivity) (pow_le_pow_right₀
      (show 1 ≤ 1 + (n : ℝ) * |Real.sin (v / 2)| by
        linarith [mul_nonneg hn_pos.le (abs_nonneg (Real.sin (v / 2)))])
      (by omega : 2 ≤ 2 * s))
    have hrp : ((1 + (n : ℝ) * |Real.sin (v / 2)|) ^ 2)⁻¹ =
        (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hK_pos.le, Real.rpow_natCast]
    rw [div_eq_mul_inv] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by rw [hrp]))
  have hcont_rhs : Continuous (fun v : ℝ ↦
      4 ^ s * (n : ℝ) ^ s * (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ)) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)).rpow
      continuous_const fun v ↦ Or.inl (one_add_mul_abs_sin_pos n v).ne')
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
    (hcont.intervalIntegrable (-Real.pi) Real.pi (μ := volume))
    (hcont_rhs.intervalIntegrable (-Real.pi) Real.pi (μ := volume)) hpt
  rw [intervalIntegral.integral_const_mul] at hm
  have hhi : ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s ≤
      4 ^ s * (2 * Real.pi) * (n : ℝ) ^ ((s : ℝ) - 1) := by
    calc ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s
        ≤ 4 ^ s * (n : ℝ) ^ s * (2 * Real.pi / (n : ℝ)) :=
          hm.trans (mul_le_mul_of_nonneg_left (integral_one_add_mul_abs_sin_inv_sq_le hn)
            (by positivity))
      _ = 4 ^ s * (2 * Real.pi) * (n : ℝ) ^ ((s : ℝ) - 1) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_one]; ring
  have hint_pos : 0 < ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s := by
    simpa [fejerPowNormConst_def] using fejerPowNormConst_pos (n := n) (s := s) hn
  rw [fejerPowNormConst_def]
  refine le_trans ?_ (inv_anti₀ hint_pos hhi)
  rw [mul_inv (4 ^ s * (2 * Real.pi)), mul_inv (4 ^ s) (2 * Real.pi),
    ← Real.rpow_neg hn_pos.le, show -((s : ℝ) - 1) = 1 - (s : ℝ) by ring]

/-! ### Section 2: Regularized trigonometric weight and Fejér-smoothed polynomial majorant -/

section SmoothedWeightPoly

/-- Regularized trigonometric Jacobi weight
`(|sin (u / 2)| + 1 / n) ^ A * (|cos (u / 2)| + 1 / n) ^ B`. -/
def jacobiRegTrigWeight (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (|Real.sin (u / 2)| + 1 / (n : ℝ)) ^ A * (|Real.cos (u / 2)| + 1 / (n : ℝ)) ^ B

/-- Definitional unfolding of `Polynomial.jacobiRegTrigWeight`. -/
theorem jacobiRegTrigWeight_def (A B : ℝ) (n : ℕ) : jacobiRegTrigWeight A B n = fun u ↦
    (|Real.sin (u / 2)| + 1 / (n : ℝ)) ^ A * (|Real.cos (u / 2)| + 1 / (n : ℝ)) ^ B := rfl

/-- Pointwise evaluation formula for `Polynomial.jacobiRegTrigWeight`. -/
@[simp, grind =] theorem jacobiRegTrigWeight_apply (A B : ℝ) (n : ℕ) (u : ℝ) :
    jacobiRegTrigWeight A B n u =
      (|Real.sin (u / 2)| + 1 / (n : ℝ)) ^ A * (|Real.cos (u / 2)| + 1 / (n : ℝ)) ^ B := rfl

/-- Strict positivity of `Polynomial.jacobiRegTrigWeight` when `1 ≤ n`. -/
theorem jacobiRegTrigWeight_pos (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    0 < jacobiRegTrigWeight A B n u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Continuity of `Polynomial.jacobiRegTrigWeight` when `1 ≤ n`. -/
theorem continuous_jacobiRegTrigWeight (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (jacobiRegTrigWeight A B n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).abs.add continuous_const |>.rpow
    continuous_const fun _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos one_pos hn_pos)).ne').mul
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).abs.add continuous_const |>.rpow
      continuous_const fun _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos one_pos hn_pos)).ne')

/-- `2π`-periodicity of `Polynomial.jacobiRegTrigWeight`. -/
theorem jacobiRegTrigWeight_periodic (A B : ℝ) (n : ℕ) :
    Function.Periodic (jacobiRegTrigWeight A B n) (2 * Real.pi) := fun u ↦ by
  simp only [jacobiRegTrigWeight, show (u + 2 * Real.pi) / 2 = u / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.cos_add_pi, abs_neg]

/-- Half-period shift `u ↦ u + π` swaps parameters `(A, B) ↦ (B, A)` in `jacobiRegTrigWeight`. -/
theorem jacobiRegTrigWeight_add_pi (A B : ℝ) (n : ℕ) (u : ℝ) :
    jacobiRegTrigWeight A B n (u + Real.pi) = jacobiRegTrigWeight B A n u := by
  simp only [jacobiRegTrigWeight, show (u + Real.pi) / 2 = u / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, mul_comm]

private lemma jacobiRegTrigWeight_le_mul (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) (u θ : ℝ) :
    jacobiRegTrigWeight A B n u ≤
      (1 + (n : ℝ) * |Real.sin ((θ - u) / 2)|) ^ (|A| + |B|) * jacobiRegTrigWeight A B n θ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set K : ℝ := 1 + (n : ℝ) * |Real.sin ((θ - u) / 2)|
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hs_abs := abs_abs_sin_sub_abs_sin_le (u / 2) (θ / 2)
  have hc_abs := abs_abs_cos_sub_abs_cos_le (u / 2) (θ / 2)
  rw [show u / 2 - θ / 2 = -((θ - u) / 2) by ring, Real.sin_neg, abs_neg] at hs_abs hc_abs
  have h1n : |Real.sin ((θ - u) / 2)| = (1 / (n : ℝ)) * ((n : ℝ) * |Real.sin ((θ - u) / 2)|) := by
    field_simp [hn_pos.ne']
  have hstep : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| ≤ |Real.sin ((θ - u) / 2)| →
      x + 1 / (n : ℝ) ≤ (y + 1 / (n : ℝ)) * K := fun x y _ hy hxy ↦ by
    have hdiff := (abs_le.mp hxy).2; nlinarith [abs_nonneg (Real.sin ((θ - u) / 2)), h1n]
  have hp1 := rpow_le_rpow_mul_of_le_mul_of_one_le' (by positivity) (by positivity) hK
    (hstep _ _ (abs_nonneg _) (abs_nonneg _) hs_abs)
    (hstep _ _ (abs_nonneg _) (abs_nonneg _) ((abs_sub_comm _ _).trans_le hs_abs)) A
  have hp2 := rpow_le_rpow_mul_of_le_mul_of_one_le' (by positivity) (by positivity) hK
    (hstep _ _ (abs_nonneg _) (abs_nonneg _) hc_abs)
    (hstep _ _ (abs_nonneg _) (abs_nonneg _) ((abs_sub_comm _ _).trans_le hc_abs)) B
  rw [jacobiRegTrigWeight, jacobiRegTrigWeight, Real.rpow_add (by positivity : 0 < K)]
  exact (mul_le_mul hp1 hp2 (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq (by ring)

/-- Fejér-kernel-smoothed trigonometric polynomial approximant of `jacobiRegTrigWeight A B n`. -/
def jacobiRegTrigPoly (A B : ℝ) (n s : ℕ) (θ : ℝ) : ℝ :=
  (∫ v in (-Real.pi)..Real.pi,
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re ^ s)⁻¹ *
    ∫ u in (-Real.pi)..Real.pi, (AddCircle.circleFejerKernel (T := 2 * Real.pi) n
      ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re ^ s * jacobiRegTrigWeight A B n u

/-- Definitional unfolding of `Polynomial.jacobiRegTrigPoly`. -/
theorem jacobiRegTrigPoly_def (A B : ℝ) (n s : ℕ) :
    jacobiRegTrigPoly A B n s = fun θ ↦ (∫ v in (-Real.pi)..Real.pi,
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re ^ s)⁻¹ *
      ∫ u in (-Real.pi)..Real.pi, (AddCircle.circleFejerKernel (T := 2 * Real.pi) n
        ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re ^ s * jacobiRegTrigWeight A B n u := rfl

/-- Pointwise evaluation formula for `Polynomial.jacobiRegTrigPoly`. -/
@[simp, grind =] theorem jacobiRegTrigPoly_apply (A B : ℝ) (n s : ℕ) (θ : ℝ) :
    jacobiRegTrigPoly A B n s θ = (∫ v in (-Real.pi)..Real.pi,
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re ^ s)⁻¹ *
      ∫ u in (-Real.pi)..Real.pi, (AddCircle.circleFejerKernel (T := 2 * Real.pi) n
        ((θ - u : ℝ) : AddCircle (2 * Real.pi))).re ^ s * jacobiRegTrigWeight A B n u := rfl

private lemma jacobiRegTrigPoly_eq_fejerReal (A B : ℝ) (n s : ℕ) (θ : ℝ) :
    jacobiRegTrigPoly A B n s θ = fejerPowNormConst n s *
      ∫ u in (-Real.pi)..Real.pi, fejerReal n (θ - u) ^ s * jacobiRegTrigWeight A B n u := by
  rw [jacobiRegTrigPoly_apply, fejerPowNormConst_apply]; simp_rw [fejerReal_apply]

/-- `2π`-periodicity of `Polynomial.jacobiRegTrigPoly`. -/
theorem jacobiRegTrigPoly_periodic (A B : ℝ) (n s : ℕ) :
    Function.Periodic (jacobiRegTrigPoly A B n s) (2 * Real.pi) := fun θ ↦ by
  simp only [jacobiRegTrigPoly_eq_fejerReal]; congr 2; ext u
  rw [show θ + 2 * Real.pi - u = (θ - u) + 2 * Real.pi by ring, fejerReal_periodic]

/-- Half-period shift `θ ↦ θ + π` swaps parameters `(A, B) ↦ (B, A)` in `jacobiRegTrigPoly`. -/
theorem jacobiRegTrigPoly_add_pi (A B : ℝ) (n s : ℕ) (θ : ℝ) :
    jacobiRegTrigPoly A B n s (θ + Real.pi) = jacobiRegTrigPoly B A n s θ := by
  simp only [jacobiRegTrigPoly_eq_fejerReal]; congr 1
  have hper : Function.Periodic
      (fun u ↦ fejerReal n (θ + Real.pi - u) ^ s * jacobiRegTrigWeight A B n u)
      (2 * Real.pi) := fun u ↦ by
    dsimp only
    rw [show θ + Real.pi - (u + 2 * Real.pi) = (θ + Real.pi - u) - 2 * Real.pi by ring,
      (fejerReal_periodic n).sub_eq, jacobiRegTrigWeight_periodic]
  rw [← periodic_integral_add_right' hper Real.pi]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show θ + Real.pi - (u + Real.pi) = θ - u by ring, jacobiRegTrigWeight_add_pi]

private lemma jacobiRegTrigPoly_eq_integral_shift (A B : ℝ) (n s : ℕ) (θ : ℝ) :
    jacobiRegTrigPoly A B n s θ = fejerPowNormConst n s *
      ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) := by
  simp only [jacobiRegTrigPoly_eq_fejerReal]; congr 1
  have hper : Function.Periodic
      (fun v ↦ fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v)) (2 * Real.pi) := fun v ↦ by
    dsimp only
    rw [fejerReal_periodic, show θ - (v + 2 * Real.pi) = (θ - v) - 2 * Real.pi by ring,
      (jacobiRegTrigWeight_periodic A B n).sub_eq]
  rw [← periodic_integral_sub_left' hper θ]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_sub_cancel]

private lemma integral_ker_mul_jacobiRegTrigWeight_le {A B : ℝ} {n s : ℕ} (hn : 1 ≤ n)
    (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) {C : ℝ} (hC : 0 ≤ C) (θ : ℝ) {ker : ℝ → ℝ}
    (hker_cont : Continuous ker)
    (hker_bd : ∀ v : ℝ, |ker v| ≤ C / (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s)) :
    |∫ v in (-Real.pi)..Real.pi, ker v * jacobiRegTrigWeight A B n (θ - v)| ≤
      C * (2 * Real.pi / (n : ℝ)) * jacobiRegTrigWeight A B n θ := by
  have hg_pos := jacobiRegTrigWeight_pos A B hn θ
  have hcont_l : Continuous (fun v ↦ |ker v * jacobiRegTrigWeight A B n (θ - v)|) :=
    (hker_cont.mul ((continuous_jacobiRegTrigWeight A B hn).comp
      (continuous_const.sub continuous_id))).abs
  have hcont_r : Continuous (fun v : ℝ ↦
      C * (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) * jacobiRegTrigWeight A B n θ) :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)).rpow
      continuous_const fun v ↦ Or.inl (one_add_mul_abs_sin_pos n v).ne')).mul continuous_const
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
    (hcont_l.intervalIntegrable (-Real.pi) Real.pi (μ := volume))
    (hcont_r.intervalIntegrable (-Real.pi) Real.pi (μ := volume)) fun v _ ↦ by
      rw [abs_mul, abs_of_pos (jacobiRegTrigWeight_pos A B hn _)]
      have hg_bd := jacobiRegTrigWeight_le_mul A B hn (θ - v) θ
      rw [show θ - (θ - v) = v by ring] at hg_bd
      have h1 := mul_le_mul (hker_bd v) hg_bd (jacobiRegTrigWeight_pos A B hn _).le (by positivity)
      have h2 := rpow_sub_two_s_le (n := n) hs v
      calc |ker v| * jacobiRegTrigWeight A B n (θ - v)
          ≤ C * ((1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (|A| + |B|) /
              (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (2 * s)) *
              jacobiRegTrigWeight A B n θ := h1.trans_eq (by ring)
        _ ≤ C * (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) *
              jacobiRegTrigWeight A B n θ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hg_pos.le
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans
    (hmono.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_one_add_mul_abs_sin_inv_sq_le hn) hC) hg_pos.le))

/-- Uniform two-sided pointwise equivalence between `jacobiRegTrigPoly A B n s` and
`jacobiRegTrigWeight A B n` whenever `1 ≤ n` and `|A| + |B| + 2 ≤ 2 * s`. -/
theorem jacobiRegTrigPoly_bounds (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n)
    (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) (θ : ℝ) :
    ((4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s) *
        jacobiRegTrigWeight A B n θ ≤ jacobiRegTrigPoly A B n s θ ∧
    jacobiRegTrigPoly A B n s θ ≤
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) * jacobiRegTrigWeight A B n θ := by
  have hs1 : 1 ≤ s := by
    have : (2 : ℝ) ≤ 2 * (s : ℝ) := by linarith [abs_nonneg A, abs_nonneg B]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ s)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc_pos := fejerPowNormConst_pos (n := n) (s := s) hn
  have hg_pos := jacobiRegTrigWeight_pos A B hn θ
  have hcont_int : Continuous (fun v ↦ fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v)) :=
    ((continuous_fejerReal n).pow s).mul
      ((continuous_jacobiRegTrigWeight A B hn).comp (continuous_const.sub continuous_id))
  rw [jacobiRegTrigPoly_eq_integral_shift]
  have hupper : fejerPowNormConst n s *
      ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) ≤
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) * jacobiRegTrigWeight A B n θ := by
    have hint := integral_ker_mul_jacobiRegTrigWeight_le hn hs (C := 4 ^ s * (n : ℝ) ^ s)
      (by positivity) θ (ker := fun v ↦ fejerReal n v ^ s) ((continuous_fejerReal n).pow s)
      fun v ↦ by
        rw [abs_of_nonneg (pow_nonneg (fejerReal_nonneg n v) _)]
        have h := pow_le_pow_left₀ (fejerReal_nonneg n v) (fejerReal_le_four_mul_div hn v) s
        rwa [div_pow, mul_pow, ← pow_mul] at h
    have hnn_int : 0 ≤ ∫ v in (-Real.pi)..Real.pi,
        fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun v _ ↦
        mul_nonneg (pow_nonneg (fejerReal_nonneg n v) _) (jacobiRegTrigWeight_pos A B hn _).le
    rw [abs_of_nonneg hnn_int] at hint
    have hnrp : (n : ℝ) ^ (1 - (s : ℝ)) * ((n : ℝ) ^ s / (n : ℝ)) = 1 := by
      rw [show (n : ℝ) ^ s / (n : ℝ) = (n : ℝ) ^ ((s : ℝ) - 1) by
        rw [← Real.rpow_natCast, Real.rpow_sub hn_pos, Real.rpow_one],
        ← Real.rpow_add hn_pos, show (1 - (s : ℝ)) + ((s : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    have hnc := fejerPowNormConst_le (n := n) (s := s) hn
    calc fejerPowNormConst n s * ∫ v in (-Real.pi)..Real.pi,
          fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v)
        ≤ (fejerPowNormConst n s * (4 ^ s * (n : ℝ) ^ s * (2 * Real.pi / (n : ℝ)))) *
            jacobiRegTrigWeight A B n θ := by
          rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hint hnc_pos.le).trans_eq (by ring)
      _ ≤ (((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (n : ℝ) ^ (1 - (s : ℝ))) *
            (4 ^ s * (n : ℝ) ^ s * (2 * Real.pi / (n : ℝ)))) * jacobiRegTrigWeight A B n θ := by
          gcongr
      _ = _ := by
          rw [show ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (n : ℝ) ^ (1 - (s : ℝ))) *
              (4 ^ s * (n : ℝ) ^ s * (2 * Real.pi / (n : ℝ))) =
              ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) *
                ((n : ℝ) ^ (1 - (s : ℝ)) * ((n : ℝ) ^ s / (n : ℝ))) by ring, hnrp, mul_one]
  have hlower : ((4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) *
      2 * (4 / Real.pi ^ 2) ^ s) * jacobiRegTrigWeight A B n θ ≤
      fejerPowNormConst n s * ∫ v in (-Real.pi)..Real.pi,
        fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) := by
    have hsp := split_interval_three' (hcont_int.intervalIntegrable (-Real.pi) (-(1 / (n : ℝ))))
      (hcont_int.intervalIntegrable _ (1 / (n : ℝ))) (hcont_int.intervalIntegrable _ Real.pi)
    have hsub_le : 1 / (n : ℝ) ≤ Real.pi := by
      have := div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le
      linarith [Real.pi_gt_three]
    have hnn1 : 0 ≤ ∫ v in (-Real.pi)..(-(1 / (n : ℝ))),
        fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) :=
      intervalIntegral.integral_nonneg (by linarith) fun v _ ↦
        mul_nonneg (pow_nonneg (fejerReal_nonneg n v) _) (jacobiRegTrigWeight_pos A B hn _).le
    have hnn2 : 0 ≤ ∫ v in (1 / (n : ℝ))..Real.pi,
        fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) :=
      intervalIntegral.integral_nonneg hsub_le fun v _ ↦
        mul_nonneg (pow_nonneg (fejerReal_nonneg n v) _) (jacobiRegTrigWeight_pos A B hn _).le
    let capC : ℝ := (4 / Real.pi ^ 2 * (n : ℝ)) ^ s * (3 / 2 : ℝ) ^ (-(|A| + |B|)) *
      jacobiRegTrigWeight A B n θ
    have hcapC_nn : 0 ≤ capC :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)) hg_pos.le
    have hcap := intervalIntegral.integral_mono_on (a := -(1 / (n : ℝ))) (b := 1 / (n : ℝ))
      (by linarith [one_div_pos.mpr hn_pos])
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ capC) volume _ _)
      (hcont_int.intervalIntegrable _ _) fun v hv ↦ by
        have hfe := pow_le_pow_left₀ (by positivity) (le_fejerReal_on_inv hn hv) s
        have hsin_v : |Real.sin (v / 2)| ≤ 1 / (2 * (n : ℝ)) := by
          have h1 : |Real.sin (v / 2)| ≤ |v / 2| := Real.abs_sin_le_abs
          rw [abs_div, abs_two] at h1; have := abs_le.mpr hv
          linarith [show 1 / (n : ℝ) / 2 = 1 / (2 * (n : ℝ)) by ring]
        have hK_le : 1 + (n : ℝ) * |Real.sin (v / 2)| ≤ 3 / 2 := by
          have h2 : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
          linarith [mul_le_mul_of_nonneg_left hsin_v hn_pos.le]
        have hg_low := jacobiRegTrigWeight_le_mul A B hn θ (θ - v)
        rw [show (θ - v) - θ = -v by ring, neg_div, Real.sin_neg, abs_neg] at hg_low
        have hK_pos := one_add_mul_abs_sin_pos n v
        have hKpow : 0 < (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (|A| + |B|) :=
          Real.rpow_pos_of_pos hK_pos _
        have hg_low' : (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-(|A| + |B|)) *
              jacobiRegTrigWeight A B n θ ≤ jacobiRegTrigWeight A B n (θ - v) := by
          rw [Real.rpow_neg hK_pos.le]; exact (inv_mul_le_iff₀ hKpow).mpr hg_low
        have hK_rpow := Real.rpow_le_rpow_of_nonpos hK_pos hK_le
          (neg_nonpos.mpr (add_nonneg (abs_nonneg A) (abs_nonneg B)))
        calc capC = (4 / Real.pi ^ 2 * (n : ℝ)) ^ s *
              ((3 / 2 : ℝ) ^ (-(|A| + |B|)) * jacobiRegTrigWeight A B n θ) := by
              dsimp [capC]; ring
          _ ≤ fejerReal n v ^ s * jacobiRegTrigWeight A B n (θ - v) :=
              mul_le_mul hfe ((mul_le_mul_of_nonneg_right hK_rpow hg_pos.le).trans hg_low')
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg_pos.le)
                (pow_nonneg (fejerReal_nonneg n v) _)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show 1 / (n : ℝ) - -(1 / (n : ℝ)) = 2 * (n : ℝ)⁻¹ by ring] at hcap
    have hcap_rw : ((4 ^ s * (2 * Real.pi))⁻¹ * (n : ℝ) ^ (1 - (s : ℝ))) * (2 * (n : ℝ)⁻¹ * capC) =
        ((4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s) *
          jacobiRegTrigWeight A B n θ := by
      dsimp only [capC]; rw [mul_pow, Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_natCast]
      field_simp [hn_pos.ne', Real.pi_ne_zero]
    rw [← hcap_rw]
    exact mul_le_mul (le_fejerPowNormConst hn hs1) (hcap.trans (by linarith))
      (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hn_pos.le)) hcapC_nn) hnc_pos.le
  exact ⟨hlower, hupper⟩

private lemma fejerKernelPow_mem_trigPolySubspace (n s : ℕ) (hn : 1 ≤ n) :
    let K0 : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.circleFejerKernel (T := 2 * Real.pi) n, AddCircle.continuous_circleFejerKernel n⟩
    K0 ^ s ∈ AddCircle.trigPolySubspace (2 * Real.pi) (s * (n - 1)) := by
  intro K0; have hK0 := AddCircle.circleFejerKernel_mem_trigPolySubspace (T := 2 * Real.pi) hn
  induction s with
  | zero => simpa using AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0
  | succ k ih =>
    rw [pow_succ, show (k + 1) * (n - 1) = k * (n - 1) + (n - 1) by ring]
    exact AddCircle.mul_mem_trigPolySubspace ih hK0

/-- Realization of `jacobiRegTrigPoly A B n s` as a trigonometric polynomial in
`AddCircle.trigPolySubspace (2 * π) (s * (n - 1))`. -/
theorem jacobiRegTrigPoly_mem_trigPolySubspace (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n) :
    ∃ P : C(AddCircle (2 * Real.pi), ℂ),
      P ∈ AddCircle.trigPolySubspace (2 * Real.pi) (s * (n - 1)) ∧
      ∀ θ : ℝ, P (θ : AddCircle (2 * Real.pi)) = (jacobiRegTrigPoly A B n s θ : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let K0 : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.circleFejerKernel (T := 2 * Real.pi) n, AddCircle.continuous_circleFejerKernel n⟩
  have hKs := fejerKernelPow_mem_trigPolySubspace n s hn
  let gLift : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.liftPeriodic (T := 2 * Real.pi)
    (fun u ↦ (jacobiRegTrigWeight A B n u : ℂ))
    (fun u ↦ by dsimp only; rw [jacobiRegTrigWeight_periodic A B n u])
    (Complex.continuous_ofReal.comp (continuous_jacobiRegTrigWeight A B hn))
  let conv : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.circleConv (T := 2 * Real.pi) (K0 ^ s) gLift,
      AddCircle.continuous_circleConv_left (K0 ^ s).continuous
        (gLift.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩
  let P : C(AddCircle (2 * Real.pi), ℂ) := ((2 * Real.pi * fejerPowNormConst n s : ℝ) : ℂ) • conv
  refine ⟨P, Submodule.smul_mem _ _ (AddCircle.circleConv_mem_trigPolySubspace hKs gLift),
    fun θ ↦ ?_⟩
  have hcomm := congrFun (AddCircle.circleConv_comm (T := 2 * Real.pi) (K0 ^ s) gLift)
    (θ : AddCircle (2 * Real.pi))
  change ((2 * Real.pi * fejerPowNormConst n s : ℝ) : ℂ) *
      AddCircle.circleConv (T := 2 * Real.pi) (K0 ^ s) gLift (θ : AddCircle (2 * Real.pi)) =
    (jacobiRegTrigPoly A B n s θ : ℂ)
  rw [hcomm, AddCircle.circleConv_apply, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, show (2 * Real.pi * fejerPowNormConst n s) * (2 * Real.pi)⁻¹ =
      fejerPowNormConst n s by field_simp [Real.two_pi_pos.ne']]
  have hKs_eval : ∀ v : ℝ, (K0 ^ s) (v : AddCircle (2 * Real.pi)) =
      ((fejerReal n v ^ s : ℝ) : ℂ) := fun v ↦ by
    simp only [K0, FunLike.coe_pow, Pi.pow_apply, ContinuousMap.coe_mk]
    rw [← AddCircle.ofReal_re_circleFejerKernel n (v : AddCircle (2 * Real.pi)),
      ← Complex.ofReal_pow, fejerReal_apply]
  have hint_eq : ∫ a in (-Real.pi)..Real.pi,
      (gLift (a : AddCircle (2 * Real.pi))) • (⇑K0 ^ s) ((θ : AddCircle (2 * Real.pi)) - a) =
      ((∫ u in (-Real.pi)..Real.pi,
        fejerReal n (θ - u) ^ s * jacobiRegTrigWeight A B n u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hg_u : gLift (u : AddCircle (2 * Real.pi)) = (jacobiRegTrigWeight A B n u : ℂ) :=
      AddCircle.liftPeriodic_coe _ _ _ u
    rw [hg_u, smul_eq_mul, ← AddCircle.coe_sub]
    change _ * (K0 ^ s) ((θ - u : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [hKs_eval, ← Complex.ofReal_mul, mul_comm]
  rw [hint_eq, ← Complex.ofReal_mul, jacobiRegTrigPoly_eq_fejerReal]

private lemma hasDerivAt_jacobiRegTrigPoly (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasDerivAt (jacobiRegTrigPoly A B n s) (fejerPowNormConst n s * ∫ u in (-Real.pi)..Real.pi,
      ((s : ℝ) * fejerReal n (θ - u) ^ (s - 1) * fejerDeriv n (θ - u)) *
        jacobiRegTrigWeight A B n u) θ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; set N : ℕ := s * (n - 1)
  let K0 : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.circleFejerKernel (T := 2 * Real.pi) n, AddCircle.continuous_circleFejerKernel n⟩
  have hKs := fejerKernelPow_mem_trigPolySubspace n s hn
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N; set c := b.repr ⟨K0 ^ s, hKs⟩
  have hsum : ∀ v : AddCircle (2 * Real.pi),
      (K0 ^ s) v = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • AddCircle.fourier (T :=
          2 * Real.pi) k.val v :=
    fun v ↦ by
      simpa [b, c, AddCircle.coe_trigPolyBasis] using
        congrArg (fun x : AddCircle.trigPolySubspace (2 * Real.pi) N ↦
          (x : C(AddCircle (2 * Real.pi), ℂ)) v) (b.sum_repr ⟨K0 ^ s, hKs⟩).symm
  have hKs_eval : ∀ v : ℝ, (K0 ^ s) (v : AddCircle (2 * Real.pi)) =
      ((fejerReal n v ^ s : ℝ) : ℂ) := fun v ↦ by
    simp only [K0, FunLike.coe_pow, Pi.pow_apply, ContinuousMap.coe_mk]
    rw [← AddCircle.ofReal_re_circleFejerKernel n (v : AddCircle (2 * Real.pi)),
      ← Complex.ofReal_pow, fejerReal_apply]
  have hKs_deriv_eq : ∀ v : ℝ,
      ∑ k : Finset.Icc (-(N : ℤ)) N, c k * (Complex.I * (k.val : ℂ)) *
        AddCircle.fourier (T := 2 * Real.pi) k.val (v : AddCircle (2 * Real.pi)) =
        (((s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v : ℝ) : ℂ) := fun v ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (K0 ^ s) (t : AddCircle (2 * Real.pi)))
        (∑ k : Finset.Icc (-(N : ℤ)) N, c k * (Complex.I * (k.val : ℂ)) *
          AddCircle.fourier (T := 2 * Real.pi) k.val (v : AddCircle (2 * Real.pi))) v := by
      rw [show (fun t : ℝ ↦ (K0 ^ s) (t : AddCircle (2 * Real.pi))) = fun t : ℝ ↦
          ∑ k : Finset.Icc (-(N : ℤ)) N, c k * AddCircle.fourier (T := 2 * Real.pi) k.val
            (t : AddCircle (2 * Real.pi)) from _root_.funext fun t ↦ hsum _]
      exact HasDerivAt.fun_sum fun k _ ↦ by
        simpa only [mul_assoc, mul_left_comm] using
          (hasDerivAt_fourier_two_pi' k.val v).const_mul (c k)
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((fejerReal n t ^ s : ℝ) : ℂ))
        (((s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v : ℝ) : ℂ) v := by
      simpa only [Pi.pow_apply, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using
        ((hasDerivAt_fejerReal n v).pow s).ofReal_comp
    rw [show (fun t : ℝ ↦ (K0 ^ s) (t : AddCircle (2 * Real.pi))) =
      fun t : ℝ ↦ ((fejerReal n t ^ s : ℝ) : ℂ) from _root_.funext hKs_eval] at hd1
    exact hd1.unique hd2
  have hg_cont := Complex.continuous_ofReal.comp (continuous_jacobiRegTrigWeight A B hn)
  let coeff : Finset.Icc (-(N : ℤ)) N → ℂ := fun k ↦ (fejerPowNormConst n s : ℂ) * c k *
    ∫ u in (-Real.pi)..Real.pi, AddCircle.fourier (T :=
        2 * Real.pi) (-k.val) (u : AddCircle (2 * Real.pi)) *
      (jacobiRegTrigWeight A B n u : ℂ)
  have hpi_eq : ∀ t : ℝ, (jacobiRegTrigPoly A B n s t : ℂ) = ∑ k : Finset.Icc (-(N : ℤ)) N,
      coeff k * AddCircle.fourier (T := 2 * Real.pi) k.val (t : AddCircle (2 * Real.pi)) :=
          fun t ↦ by
    rw [jacobiRegTrigPoly_eq_fejerReal, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hterm : ∀ u : ℝ, ((fejerReal n (t - u) ^ s * jacobiRegTrigWeight A B n u : ℝ) : ℂ) =
        ∑ k : Finset.Icc (-(N : ℤ)) N, c k * AddCircle.fourier (T := 2 * Real.pi) k.val
            (t : AddCircle (2 * Real.pi)) * (AddCircle.fourier (T := 2 * Real.pi) (-k.val)
            (u : AddCircle (2 * Real.pi)) * (jacobiRegTrigWeight A B n u : ℂ)) := fun u ↦ by
      rw [Complex.ofReal_mul, ← hKs_eval (t - u), hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [fourier_sub_eq' k.val t u]; simp; ring
    have hint : ∀ k ∈ (Finset.univ : Finset (Finset.Icc (-(N : ℤ)) N)),
        IntervalIntegrable (fun u : ℝ ↦ c k * AddCircle.fourier (T := 2 * Real.pi) k.val
          (t : AddCircle (2 * Real.pi)) * (AddCircle.fourier (T := 2 * Real.pi) (-k.val)
          (u : AddCircle (2 * Real.pi)) * (jacobiRegTrigWeight A B n u : ℂ)))
          volume (-Real.pi) Real.pi := fun k _ ↦ Continuous.intervalIntegrable
      (continuous_const.mul (((AddCircle.fourier (T := 2 * Real.pi) (-k.val)).continuous.comp
        (AddCircle.continuous_mk' (2 * Real.pi))).mul hg_cont)) _ _
    simp_rw [hterm]; rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; dsimp [coeff]; ring
  have hd_complex : HasDerivAt (fun t : ℝ ↦ (jacobiRegTrigPoly A B n s t : ℂ))
      (∑ k : Finset.Icc (-(N : ℤ)) N, coeff k * (Complex.I * (k.val : ℂ)) *
        AddCircle.fourier (T := 2 * Real.pi) k.val (θ : AddCircle (2 * Real.pi))) θ := by
    rw [_root_.funext hpi_eq]; exact HasDerivAt.fun_sum fun k _ ↦ by
      simpa only [mul_assoc] using (hasDerivAt_fourier_two_pi' k.val θ).const_mul (coeff k)
  have hint_t : ∀ k ∈ (Finset.univ : Finset (Finset.Icc (-(N : ℤ)) N)),
      IntervalIntegrable (fun u : ℝ ↦ c k * (Complex.I * (k.val : ℂ)) *
        AddCircle.fourier (T := 2 * Real.pi) k.val ((θ - u : ℝ) : AddCircle (2 * Real.pi)) *
          (jacobiRegTrigWeight A B n u : ℂ)) volume (-Real.pi) Real.pi := fun k _ ↦
    Continuous.intervalIntegrable ((continuous_const.mul ((AddCircle.fourier (T := 2 * Real.pi)
      k.val).continuous.comp ((AddCircle.continuous_mk' (2 * Real.pi)).comp
      (continuous_const.sub continuous_id)))).mul hg_cont) _ _
  have hd_val : ∑ k : Finset.Icc (-(N : ℤ)) N, coeff k * (Complex.I * (k.val : ℂ)) *
      AddCircle.fourier (T := 2 * Real.pi) k.val (θ : AddCircle (2 * Real.pi)) =
      ((fejerPowNormConst n s * ∫ u in (-Real.pi)..Real.pi, ((s : ℝ) * fejerReal n (θ - u) ^
        (s - 1) * fejerDeriv n (θ - u)) * jacobiRegTrigWeight A B n u : ℝ) : ℂ) := by
    have hterm_eq : ∑ k : Finset.Icc (-(N : ℤ)) N, coeff k * (Complex.I * (k.val : ℂ)) *
        AddCircle.fourier (T := 2 * Real.pi) k.val (θ : AddCircle (2 * Real.pi)) =
        (fejerPowNormConst n s : ℂ) * ∑ k : Finset.Icc (-(N : ℤ)) N,
          ∫ u in (-Real.pi)..Real.pi, c k * (Complex.I * (k.val : ℂ)) *
            AddCircle.fourier (T := 2 * Real.pi) k.val ((θ - u : ℝ) : AddCircle (2 * Real.pi)) *
              (jacobiRegTrigWeight A B n u : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfactor : ∀ u : ℝ, c k * (Complex.I * (k.val : ℂ)) *
          AddCircle.fourier (T := 2 * Real.pi) k.val ((θ - u : ℝ) : AddCircle (2 * Real.pi)) *
            (jacobiRegTrigWeight A B n u : ℂ) =
          (c k * (Complex.I * (k.val : ℂ)) * AddCircle.fourier (T := 2 * Real.pi) k.val
            (θ : AddCircle (2 * Real.pi))) * (AddCircle.fourier (T := 2 * Real.pi) (-k.val)
            (u : AddCircle (2 * Real.pi)) * (jacobiRegTrigWeight A B n u : ℂ)) :=
        fun u ↦ by rw [fourier_sub_eq' k.val θ u]; ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]; dsimp only [coeff]; ring
    rw [hterm_eq, ← intervalIntegral.integral_finsetSum hint_t]
    simp_rw [← Finset.sum_mul, hKs_deriv_eq, ← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_mul]
  rw [hd_val] at hd_complex
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd_complex).congr_deriv rfl

/-- Logarithmic-derivative bound for `jacobiRegTrigPoly A B n s` when `1 ≤ n` and
`α` / `β` exponent condition `|A| + |B| + 2 ≤ 2 * s` holds. -/
theorem jacobiRegTrigPoly_abs_deriv_le (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n)
    (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) (θ : ℝ) :
    |deriv (jacobiRegTrigPoly A B n s) θ| ≤
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (2 * (s : ℝ) * 4 ^ s * (2 * Real.pi)) /
        ((4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s)) *
        (n : ℝ) * jacobiRegTrigPoly A B n s θ := by
  have hs1 : 1 ≤ s := by
    have : (2 : ℝ) ≤ 2 * (s : ℝ) := by linarith [abs_nonneg A, abs_nonneg B]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ s)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc_pos := fejerPowNormConst_pos (n := n) (s := s) hn
  have hg_pos := jacobiRegTrigWeight_pos A B hn θ
  rw [(hasDerivAt_jacobiRegTrigPoly A B hn θ).deriv]
  have hper : Function.Periodic (fun v ↦ ((s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v) *
      jacobiRegTrigWeight A B n (θ - v)) (2 * Real.pi) := fun v ↦ by
    dsimp only
    have hfd : fejerDeriv n (v + 2 * Real.pi) = fejerDeriv n v := by
      simp only [fejerDeriv]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_add, Real.sin_add_int_mul_two_pi]
    rw [fejerReal_periodic n v, hfd, show θ - (v + 2 * Real.pi) = (θ - v) - 2 * Real.pi by ring,
      (jacobiRegTrigWeight_periodic A B n).sub_eq]
  have hrewrite : ∫ u in (-Real.pi)..Real.pi, ((s : ℝ) * fejerReal n (θ - u) ^ (s - 1) *
      fejerDeriv n (θ - u)) * jacobiRegTrigWeight A B n u =
      ∫ v in (-Real.pi)..Real.pi, ((s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v) *
        jacobiRegTrigWeight A B n (θ - v) := by
    rw [← periodic_integral_sub_left' hper θ]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
  rw [hrewrite, abs_mul, abs_of_pos hnc_pos]
  have hcont_ker : Continuous (fun v ↦ (s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v) := by
    have hfd_cont : Continuous (fejerDeriv n) := by
      rw [show fejerDeriv n = fun v ↦ -∑ k ∈ Finset.Ioo (-(n : ℤ)) n,
          (1 - |(k : ℝ)| / (n : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v) from rfl]; fun_prop
    exact (continuous_const.mul ((continuous_fejerReal n).pow (s - 1))).mul hfd_cont
  have hint := integral_ker_mul_jacobiRegTrigWeight_le hn hs
    (C := 2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1)) (by positivity) θ hcont_ker
    (abs_deriv_fejerReal_pow_le hn hs1)
  have hnc := fejerPowNormConst_le (n := n) (s := s) hn
  have hfac : ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (n : ℝ) ^ (1 - (s : ℝ))) *
      (2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1) * (2 * Real.pi / (n : ℝ))) =
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (2 * (s : ℝ) * 4 ^ s * (2 * Real.pi))) * (n : ℝ) := by
    rw [pow_succ (n : ℝ) s, Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_natCast]
    field_simp [hn_pos.ne', Real.pi_ne_zero]
  have hstep1 : fejerPowNormConst n s * |∫ v in (-Real.pi)..Real.pi,
        ((s : ℝ) * fejerReal n v ^ (s - 1) * fejerDeriv n v) *
          jacobiRegTrigWeight A B n (θ - v)| ≤
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (2 * (s : ℝ) * 4 ^ s * (2 * Real.pi))) * (n : ℝ) *
        jacobiRegTrigWeight A B n θ := by
    calc fejerPowNormConst n s * _ ≤ fejerPowNormConst n s *
          (2 * (s : ℝ) * 4 ^ s * (n : ℝ) ^ (s + 1) * (2 * Real.pi / (n : ℝ)) *
            jacobiRegTrigWeight A B n θ) := mul_le_mul_of_nonneg_left hint hnc_pos.le
      _ ≤ _ := by
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc (by positivity))
            hg_pos.le).trans_eq (by rw [hfac])
  set c_lo : ℝ :=
    (4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s
  have hg_le : jacobiRegTrigWeight A B n θ ≤ c_lo⁻¹ * jacobiRegTrigPoly A B n s θ := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact (jacobiRegTrigPoly_bounds A B hn hs θ).1
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hg_le (by positivity)).trans_eq
    (by rw [div_eq_mul_inv]; ring))

/-- Continuity of `jacobiRegTrigPoly A B n s` for `1 ≤ n`. -/
theorem continuous_jacobiRegTrigPoly (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n) :
    Continuous (jacobiRegTrigPoly A B n s) := by
  obtain ⟨P, _, hP⟩ := jacobiRegTrigPoly_mem_trigPolySubspace A B (s := s) hn
  rw [show jacobiRegTrigPoly A B n s = fun θ : ℝ ↦ (P (θ : AddCircle (2 * Real.pi))).re from
    _root_.funext fun θ ↦ by rw [hP θ, Complex.ofReal_re]]
  exact Complex.continuous_re.comp (P.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi)))

/-- Interval integrability of `θ ↦ ‖V θ‖ * jacobiRegTrigPoly A B n s θ` for `1 ≤ n`. -/
theorem intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly (A B : ℝ) {n s : ℕ} (hn : 1 ≤ n)
    (V : C(AddCircle (2 * Real.pi), ℂ)) (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ)
      volume a b :=
  ((V.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).norm.mul
    (continuous_jacobiRegTrigPoly A B hn)).intervalIntegrable a b

end SmoothedWeightPoly

end Polynomial
end
