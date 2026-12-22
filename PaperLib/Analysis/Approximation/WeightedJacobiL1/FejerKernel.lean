module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Summability.Kernels
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real Fejér-Power Kernels, Polynomial Realization, and Moment Estimates

Develops the real Fejér-power convolution operator on `ℝ`, its algebraic polynomial realization in
Chebyshev coordinates `t = cos θ`, its integration-by-parts derivative identity, and localized
`|sin (θ / 2)|^A` kernel moment and convolution estimates under standard Lean axioms.

## Main declarations

* `Polynomial.fejerReal`, `Polynomial.fejerPowNormConst`, `Polynomial.fejerConv`: real Fejér
  kernel, power normalization constant, and periodic convolution operator, together with
  `Polynomial.continuous_fejerConv`, `Polynomial.fejerConv_eq_poly_eval_cos`,
  `Polynomial.hasDerivAt_fejerConv_ibp`, and `Polynomial.fejerConv_const_eq`.
* `Polynomial.integral_fejerReal_pow_mul_sin_rpow_le`, `Polynomial.fejerReal_moment_sin_rpow_le`,
  `Polynomial.fejerReal_conv_sin_rpow_le`: moment and `|sin (· / 2)|^A` kernel convolution
  bounds for `1 ≤ m` and `-1 < A`.

* `Polynomial.fejerConv_one_cos`: concrete non-degenerate witness at `m = 1, s = 1`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press, 2002.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Real Fejér kernel, normalization constant, and convolution operator -/

private lemma intervalIntegral_neg_pi_pi_even' {F : ℝ → ℝ} (hF_even : ∀ θ, F (-θ) = F θ)
    (hF_int : IntervalIntegrable F volume 0 Real.pi) :
    ∫ θ in (-Real.pi)..Real.pi, F θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, F θ := by
  have hleft_int : IntervalIntegrable F volume (-Real.pi) 0 := by
    simpa only [neg_zero, _root_.funext hF_even] using
      ((IntervalIntegrable.iff_comp_neg).mp hF_int).symm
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

/-- Real part of the `2π`-periodic Fejér kernel of order `n` evaluated at `v : ℝ`. -/
def fejerReal (n : ℕ) (v : ℝ) : ℝ :=
  (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re

/-- Definitional unfolding of `Polynomial.fejerReal`. -/
theorem fejerReal_def (n : ℕ) :
    fejerReal n = fun (v : ℝ) ↦
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re := by
  ext v; unfold fejerReal; rfl

/-- Pointwise evaluation formula for `Polynomial.fejerReal`. -/
@[simp, grind =] theorem fejerReal_apply (n : ℕ) (v : ℝ) :
    fejerReal n v =
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) n (v : AddCircle (2 * Real.pi))).re := by
  unfold fejerReal; rfl

/-- Nonnegativity of `Polynomial.fejerReal`. -/
theorem fejerReal_nonneg (n : ℕ) (v : ℝ) : 0 ≤ fejerReal n v := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact AddCircle.circleFejerKernel_re_nonneg (T := 2 * Real.pi) n _

/-- `2π`-periodicity of `Polynomial.fejerReal`. -/
theorem fejerReal_periodic (n : ℕ) : Function.Periodic (fejerReal n) (2 * Real.pi) := fun x ↦ by
  simp only [fejerReal, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private theorem fejerReal_eq_sum (n : ℕ) (v : ℝ) :
    fejerReal n v =
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) * Real.cos ((k : ℝ) * v) := by
  simp only [fejerReal, AddCircle.circleFejerKernel_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddCircle.fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ) / (2 * Real.pi : ℝ) =
      (((k : ℝ) * v : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Evenness of `Polynomial.fejerReal`. -/
@[grind =] theorem fejerReal_neg (n : ℕ) (v : ℝ) : fejerReal n (-v) = fejerReal n v := by
  simp only [fejerReal_eq_sum, mul_neg, Real.cos_neg]

/-- Continuity of `Polynomial.fejerReal`. -/
@[fun_prop] theorem continuous_fejerReal (n : ℕ) : Continuous (fejerReal n) := by
  rw [show fejerReal n = fun v ↦
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) * Real.cos ((k : ℝ) * v) from
    _root_.funext (fejerReal_eq_sum n)]
  fun_prop

/-- Upper bound `fejerReal n v ≤ n`. -/
theorem fejerReal_le (n : ℕ) (v : ℝ) : fejerReal n v ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fejerReal]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : fejerReal n v ≤ ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) := by
    rw [fejerReal_eq_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hkn : |(k : ℝ)| ≤ (n : ℝ) := by exact_mod_cast (abs_le.mpr ⟨hk.1.le, hk.2.le⟩ : |k| ≤ n)
    exact mul_le_of_le_one_right (sub_nonneg.mpr ((div_le_one hn_pos).mpr hkn)) (Real.cos_le_one _)
  have h0 : ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / (n : ℝ)) = (n : ℝ) := by
    have h := fejerReal_eq_sum n 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h; rw [← h, fejerReal]; simp
  exact hsum.trans_eq h0

private lemma mul_sin_sq_fejerReal (n : ℕ) (v : ℝ) :
    (n : ℝ) * Real.sin (v / 2) ^ 2 * fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 := by
  have h := congrArg Complex.re
    (AddCircle.mul_sin_sq_circleFejerKernel_coe (T := 2 * Real.pi) n v)
  rw [show Real.pi * v / (2 * Real.pi) = v / 2 by field_simp [Real.pi_ne_zero],
    show (n : ℝ) * Real.pi * v / (2 * Real.pi) = (n : ℝ) * v / 2 by
      field_simp [Real.pi_ne_zero] ] at h
  simpa only [fejerReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using h

/-- Localized pointwise upper bound `fejerReal n v ≤ 4 * n / (1 + n * |sin (v / 2)|)^2`
for `1 ≤ n`. -/
theorem fejerReal_le_four_mul_div {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    fejerReal n v ≤ 4 * (n : ℝ) / (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hle : (n : ℝ) * |Real.sin (v / 2)| ≤ 1
  · have hden : (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + (n : ℝ) * |Real.sin (v / 2)| ≤ 2) 2).trans_eq (by norm_num)
    calc fejerReal n v ≤ (n : ℝ) := fejerReal_le n v
      _ = 4 * (n : ℝ) / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · push Not at hle
    have hns_pos : 0 < (n : ℝ) * Real.sin (v / 2) ^ 2 :=
      mul_pos hn_pos (sq_pos_iff.mpr (abs_pos.mp (by nlinarith)))
    have hfeq :
        fejerReal n v = Real.sin ((n : ℝ) * v / 2) ^ 2 / ((n : ℝ) * Real.sin (v / 2) ^ 2) :=
      eq_div_of_mul_eq hns_pos.ne' (by linarith [mul_sin_sq_fejerReal n v])
    have hbound1 : fejerReal n v ≤ (n : ℝ) / ((n : ℝ) * |Real.sin (v / 2)|) ^ 2 := by
      rw [hfeq, div_le_div_iff₀ hns_pos (by positivity)]
      calc Real.sin ((n : ℝ) * v / 2) ^ 2 * ((n : ℝ) * |Real.sin (v / 2)|) ^ 2
          ≤ 1 * ((n : ℝ) * |Real.sin (v / 2)|) ^ 2 := by gcongr; exact Real.sin_sq_le_one _
        _ = (n : ℝ) * ((n : ℝ) * Real.sin (v / 2) ^ 2) := by rw [one_mul, mul_pow, sq_abs]; ring
    have hden : (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ 2 ≤
        4 * ((n : ℝ) * |Real.sin (v / 2)|) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + (n : ℝ) * |Real.sin (v / 2)| ≤
        2 * ((n : ℝ) * |Real.sin (v / 2)|)) 2).trans_eq (by ring)
    calc fejerReal n v ≤ (n : ℝ) / ((n : ℝ) * |Real.sin (v / 2)|) ^ 2 := hbound1
      _ = 4 * (n : ℝ) / (4 * ((n : ℝ) * |Real.sin (v / 2)|) ^ 2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma abs_sin_abs_eq' (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
  rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, Real.sin_neg, *]

private lemma div_pi_le_abs_sin_half {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ Real.pi) :
    v / Real.pi ≤ |Real.sin (v / 2)| := by
  have h := Real.mul_le_sin (x := v / 2) (by linarith) (by linarith)
  rw [show 2 / Real.pi * (v / 2) = v / Real.pi by field_simp [Real.pi_ne_zero] ] at h
  rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]

private lemma one_add_mul_abs_sin_pos' (n : ℕ) (v : ℝ) :
    0 < 1 + (n : ℝ) * |Real.sin (v / 2)| :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))

private lemma integral_one_add_mul_abs_sin_inv_sq_le' {n : ℕ} (hn : 1 ≤ n) :
    ∫ v in (-Real.pi)..Real.pi, (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) ≤
      2 * Real.pi / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous (fun v : ℝ ↦ (1 + (n : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ)) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)).rpow
      continuous_const fun v ↦ Or.inl (one_add_mul_abs_sin_pos' n v).ne'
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
    have hjor := div_pi_le_abs_sin_half hv.1 hv.2
    refine Real.rpow_le_rpow_of_nonpos (by have := hv.1; positivity) ?_ (by norm_num)
    calc 1 + (n : ℝ) / Real.pi * v = 1 + (n : ℝ) * (v / Real.pi) := by ring
      _ ≤ 1 + (n : ℝ) * |Real.sin (v / 2)| := by gcongr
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
        rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] ]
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

/-- Normalization constant `(∫_{-π}^{π} fejerReal n v ^ s dv)⁻¹` for the Fejér-power kernel. -/
def fejerPowNormConst (n s : ℕ) : ℝ := (∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s)⁻¹

/-- Definitional unfolding of `Polynomial.fejerPowNormConst`. -/
theorem fejerPowNormConst_def (n s : ℕ) :
    fejerPowNormConst n s = (∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s)⁻¹ := by
  unfold fejerPowNormConst; rfl

/-- Pointwise evaluation formula for `Polynomial.fejerPowNormConst`. -/
@[simp, grind =] theorem fejerPowNormConst_apply (n s : ℕ) :
    fejerPowNormConst n s = (∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s)⁻¹ := by
  unfold fejerPowNormConst; rfl

private lemma integral_fejerReal_pow_lower {n s : ℕ} (hn : 1 ≤ n) :
    2 * (4 / Real.pi ^ 2) ^ s * (n : ℝ) ^ ((s : ℝ) - 1) ≤
      ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous (fun v : ℝ ↦ fejerReal n v ^ s) := (continuous_fejerReal n).pow s
  have hsub_le : 1 / (n : ℝ) ≤ Real.pi := by
    have := div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le
    linarith [Real.pi_gt_three]
  have hfeq : ∀ v ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      (4 / Real.pi ^ 2) * (n : ℝ) ≤ fejerReal n v := fun v hv ↦ by
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [show fejerReal n 0 = (n : ℝ) by simp [fejerReal] ]
      have : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr
        (by nlinarith [Real.pi_gt_three])
      nlinarith
    · have habs_v : |v| ≤ 1 / (n : ℝ) := abs_le.mpr hv
      have h1n_le : 1 / (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le
      have hsin_ne : Real.sin (v / 2) ≠ 0 := fun h0 ↦ by
        have hs := Real.sin_pos_of_pos_of_lt_pi (x := |v| / 2) (div_pos (abs_pos.mpr hv0) two_pos)
          (by linarith [Real.pi_gt_three])
        have hs' : 0 < |Real.sin (v / 2)| := by
          rw [abs_sin_abs_eq', show |v / 2| = |v| / 2 by rw [abs_div, abs_two], abs_of_pos hs]
          exact hs
        simp [h0] at hs'
      have hjor : (n : ℝ) * |v| / Real.pi ≤ |Real.sin ((n : ℝ) * v / 2)| := by
        rw [abs_sin_abs_eq' ((n : ℝ) * v / 2), show |(n : ℝ) * v / 2| = (n : ℝ) * |v| / 2 by
          rw [abs_div, abs_mul, abs_of_pos hn_pos, abs_two] ]
        exact div_pi_le_abs_sin_half (by positivity)
          (by have := (le_div_iff₀' hn_pos).mp habs_v; linarith [Real.pi_gt_three])
      have hns_pos : 0 < (n : ℝ) * Real.sin (v / 2) ^ 2 := mul_pos hn_pos (sq_pos_iff.mpr hsin_ne)
      have hfeq_div : fejerReal n v =
          Real.sin ((n : ℝ) * v / 2) ^ 2 / ((n : ℝ) * Real.sin (v / 2) ^ 2) :=
        eq_div_of_mul_eq hns_pos.ne' (by linarith [mul_sin_sq_fejerReal n v])
      rw [hfeq_div, le_div_iff₀ hns_pos]
      have hsq1 : Real.sin (v / 2) ^ 2 ≤ (|v| / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (v / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [abs_div] using (Real.abs_sin_le_abs : |Real.sin (v / 2)| ≤ |v / 2|)) 2
      have hsq2 : ((n : ℝ) * |v| / Real.pi) ^ 2 ≤ Real.sin ((n : ℝ) * v / 2) ^ 2 := by
        rw [← sq_abs (Real.sin ((n : ℝ) * v / 2))]; exact pow_le_pow_left₀ (by positivity) hjor 2
      calc (4 / Real.pi ^ 2) * (n : ℝ) * ((n : ℝ) * Real.sin (v / 2) ^ 2)
          ≤ (4 / Real.pi ^ 2) * (n : ℝ) * ((n : ℝ) * (|v| / 2) ^ 2) := by gcongr
        _ = ((n : ℝ) * |v| / Real.pi) ^ 2 := by field_simp [Real.pi_ne_zero]; ring
        _ ≤ Real.sin ((n : ℝ) * v / 2) ^ 2 := hsq2
  have h1 := intervalIntegral.integral_mono_on (a := -(1 / (n : ℝ))) (b := 1 / (n : ℝ))
    (by linarith [one_div_pos.mpr hn_pos])
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ ↦ ((4 / Real.pi ^ 2) * (n : ℝ)) ^ s) volume _ _)
    (hcont.intervalIntegrable _ _) fun v hv ↦ pow_le_pow_left₀ (by positivity) (hfeq v hv) s
  have hsp := split_interval_three' (hcont.intervalIntegrable (-Real.pi) (-(1 / (n : ℝ))))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable (1 / (n : ℝ)) Real.pi)
  have hnn1 : 0 ≤ ∫ v in (-Real.pi)..(-(1 / (n : ℝ))), fejerReal n v ^ s :=
    intervalIntegral.integral_nonneg (by linarith) fun v _ ↦ pow_nonneg (fejerReal_nonneg n v) _
  have hnn2 : 0 ≤ ∫ v in (1 / (n : ℝ))..Real.pi, fejerReal n v ^ s :=
    intervalIntegral.integral_nonneg hsub_le fun v _ ↦ pow_nonneg (fejerReal_nonneg n v) _
  have hval : ∫ v in (-(1 / (n : ℝ)))..(1 / (n : ℝ)), ((4 / Real.pi ^ 2) * (n : ℝ)) ^ s =
      2 * (4 / Real.pi ^ 2) ^ s * (n : ℝ) ^ ((s : ℝ) - 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow, ← Real.rpow_natCast (n : ℝ) s,
      Real.rpow_sub hn_pos, Real.rpow_one,
      show 1 / (n : ℝ) - -(1 / (n : ℝ)) = 2 * (n : ℝ)⁻¹ by ring, div_eq_mul_inv]; ring
  linarith

/-- Strict positivity of `Polynomial.fejerPowNormConst` for `1 ≤ n`. -/
theorem fejerPowNormConst_pos {n s : ℕ} (hn : 1 ≤ n) : 0 < fejerPowNormConst n s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fejerPowNormConst_def]
  exact inv_pos.mpr (lt_of_lt_of_le (by positivity) (integral_fejerReal_pow_lower hn))

/-- Upper bound `fejerPowNormConst n s ≤ (2 * (4 / π^2)^s)⁻¹ * n ^ (1 - s)` for `1 ≤ n`. -/
theorem fejerPowNormConst_le {n s : ℕ} (hn : 1 ≤ n) :
    fejerPowNormConst n s ≤ (2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (n : ℝ) ^ (1 - (s : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fejerPowNormConst_def]
  refine (inv_anti₀ (by positivity) (integral_fejerReal_pow_lower hn)).trans_eq ?_
  rw [mul_inv, ← Real.rpow_neg hn_pos.le, show -((s : ℝ) - 1) = 1 - (s : ℝ) by ring]

/-- Normalization identity `fejerPowNormConst n s * ∫_{-π}^{π} fejerReal n v ^ s dv = 1`. -/
theorem fejerPowNormConst_mul_integral_fejerReal_pow {n s : ℕ} (hn : 1 ≤ n) :
    fejerPowNormConst n s * ∫ v in (-Real.pi)..Real.pi, fejerReal n v ^ s = 1 := by
  have hpos := fejerPowNormConst_pos (n := n) (s := s) hn
  rw [fejerPowNormConst_def] at hpos ⊢
  exact inv_mul_cancel₀ (inv_pos.mp hpos).ne'

/-- Periodic convolution with the normalized `s`-th power of the Fejér kernel of order `m`. -/
def fejerConv (m s : ℕ) (H : ℝ → ℝ) (θ : ℝ) : ℝ :=
  fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * H u

/-- Definitional unfolding of `Polynomial.fejerConv`. -/
theorem fejerConv_def (m s : ℕ) (H : ℝ → ℝ) :
    fejerConv m s H = fun θ ↦
      fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * H u := by
  ext θ; unfold fejerConv; rfl

/-- Pointwise evaluation formula for `Polynomial.fejerConv`. -/
@[simp, grind =] theorem fejerConv_apply (m s : ℕ) (H : ℝ → ℝ) (θ : ℝ) :
    fejerConv m s H θ =
      fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * H u := by
  unfold fejerConv; rfl

/-- Continuity of `Polynomial.fejerConv m s g` whenever `g` is integrable on `[-π, π]`. -/
@[fun_prop] theorem continuous_fejerConv (m s : ℕ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    Continuous (fejerConv m s g) := by
  rw [fejerConv_def]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hg_int :
      Integrable (fun u ↦ (m : ℝ) ^ s * ‖g u‖) (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hg).norm.const_mul _
  have hcont : Continuous (fun θ : ℝ ↦
      ∫ u in Ioc (-Real.pi) Real.pi, fejerReal m (θ - u) ^ s * g u) := by
    refine continuous_of_dominated (fun θ ↦ ?_) (fun θ ↦ ?_) hg_int ?_
    · exact (((continuous_fejerReal m).comp (continuous_const.sub continuous_id)).pow s
        |>.aestronglyMeasurable).mul hg.1.aestronglyMeasurable
    · refine Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (fejerReal_nonneg m _) _),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (fejerReal_nonneg m _) (fejerReal_le m _) s) (abs_nonneg _)
    · exact Eventually.of_forall fun u ↦
        (((continuous_fejerReal m).comp (continuous_id.sub continuous_const)).pow s).mul
          continuous_const
  refine continuous_const.mul (hcont.congr fun θ ↦ ?_)
  rw [intervalIntegral.integral_of_le hpi]

/-- Evenness of `Polynomial.fejerConv` when `H` is even. -/
theorem fejerConv_even (m s : ℕ) {H : ℝ → ℝ} (hH_even : ∀ u, H (-u) = H u) (θ : ℝ) :
    fejerConv m s H (-θ) = fejerConv m s H θ := by
  simp only [fejerConv_def]; congr 1
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun u ↦ fejerReal m (-θ - u) ^ s * H u)
  rw [neg_neg] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [show -θ - -u = -(θ - u) by ring, fejerReal_neg, hH_even]

/-- Algebraic polynomial realization in `t = cos θ` for `fejerConv m s H`: there exists
`S : ℝ[X]` of degree `≤ s * (m - 1)` such that `S.eval (cos θ) = fejerConv m s H θ` for all
`θ : ℝ`. -/
theorem fejerConv_eq_poly_eval_cos {m s : ℕ} (hm : 1 ≤ m) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_even : ∀ u, H (-u) = H u)
    (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ S : ℝ[X], S.natDegree ≤ s * (m - 1) ∧
      ∀ θ : ℝ, S.eval (Real.cos θ) = fejerConv m s H θ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let K0 : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.circleFejerKernel (T := 2 * Real.pi) m, AddCircle.continuous_circleFejerKernel m⟩
  have hKs : K0 ^ s ∈ AddCircle.trigPolySubspace (2 * Real.pi) (s * (m - 1)) := by
    have hK0 := AddCircle.circleFejerKernel_mem_trigPolySubspace (T := 2 * Real.pi) hm
    induction s with
    | zero => simpa using AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0
    | succ k ih =>
      rw [pow_succ, show (k + 1) * (m - 1) = k * (m - 1) + (m - 1) by ring]
      exact AddCircle.mul_mem_trigPolySubspace ih hK0
  have hH_perC : Function.Periodic (fun u : ℝ ↦ (H u : ℂ)) (2 * Real.pi) :=
    fun u ↦ congrArg Complex.ofReal (hH_per u)
  let HLift : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun u ↦ (H u : ℂ)) hH_perC
      (Complex.continuous_ofReal.comp hH_cont)
  have hHLift_eval : ∀ u : ℝ, HLift (u : AddCircle (2 * Real.pi)) = (H u : ℂ) :=
    AddCircle.liftPeriodic_coe (T := 2 * Real.pi) (fun u ↦ (H u : ℂ)) hH_perC _
  let conv : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.circleConv (T := 2 * Real.pi) (K0 ^ s) HLift,
      AddCircle.continuous_circleConv_left (K0 ^ s).continuous
        (HLift.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩
  let P : C(AddCircle (2 * Real.pi), ℂ) := ((2 * Real.pi * fejerPowNormConst m s : ℝ) : ℂ) • conv
  have hP_mem : P ∈ AddCircle.trigPolySubspace (2 * Real.pi) (s * (m - 1)) :=
    Submodule.smul_mem _ _ (AddCircle.circleConv_mem_trigPolySubspace hKs HLift)
  have hP_eval : ∀ θ : ℝ, P (θ : AddCircle (2 * Real.pi)) = (fejerConv m s H θ : ℂ) := fun θ ↦ by
    have hcomm := congrFun (AddCircle.circleConv_comm (T := 2 * Real.pi) (K0 ^ s) HLift)
      (θ : AddCircle (2 * Real.pi))
    change ((2 * Real.pi * fejerPowNormConst m s : ℝ) : ℂ) *
        AddCircle.circleConv (T := 2 * Real.pi) (K0 ^ s) HLift (θ : AddCircle (2 * Real.pi)) =
      (fejerConv m s H θ : ℂ)
    rw [hcomm, AddCircle.circleConv_apply, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, show (2 * Real.pi * fejerPowNormConst m s) * (2 * Real.pi)⁻¹ =
        fejerPowNormConst m s by field_simp [Real.two_pi_pos.ne'] ]
    have hKs_eval : ∀ v : ℝ, (K0 ^ s) (v : AddCircle (2 * Real.pi)) =
        ((fejerReal m v ^ s : ℝ) : ℂ) := fun v ↦ by
      simp only [K0, FunLike.coe_pow, Pi.pow_apply, ContinuousMap.coe_mk]
      rw [← AddCircle.ofReal_re_circleFejerKernel m (v : AddCircle (2 * Real.pi)),
        ← Complex.ofReal_pow, fejerReal_apply]
    have hint_eq : ∫ a in (-Real.pi)..Real.pi,
        (HLift (a : AddCircle (2 * Real.pi))) • (⇑K0 ^ s) ((θ : AddCircle (2 * Real.pi)) - a) =
        ((∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * H u : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change (HLift (u : AddCircle (2 * Real.pi))) *
          (K0 ^ s) ((θ : AddCircle (2 * Real.pi)) - (u : AddCircle (2 * Real.pi))) = _
      rw [hHLift_eval u, ← AddCircle.coe_sub, hKs_eval, ← Complex.ofReal_mul, mul_comm]
    rw [hint_eq, ← Complex.ofReal_mul, fejerConv_apply]
  set N : ℕ := s * (m - 1)
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N
  set c := b.repr ⟨P, hP_mem⟩
  let S : ℝ[X] := ∑ k : Finset.Icc (-(N : ℤ)) N, C ((c k).re) * Polynomial.Chebyshev.T ℝ k.val
  refine ⟨S, ?_, fun θ ↦ ?_⟩
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
      (natDegree_C_mul_le _ _).trans ?_)
    rw [Polynomial.Chebyshev.natDegree_T]; have hk := Finset.mem_Icc.mp k.property; omega
  · have hsumP : ∀ x : AddCircle (2 * Real.pi),
        P x = ∑ k : Finset.Icc (-(N : ℤ)) N, c k * AddCircle.fourier (T :=
            2 * Real.pi) k.val x := fun x ↦ by
      simpa [b, c, AddCircle.coe_trigPolyBasis, smul_eq_mul] using
        congrArg (fun q : AddCircle.trigPolySubspace (2 * Real.pi) N ↦
          (q : C(AddCircle (2 * Real.pi), ℂ)) x) (b.sum_repr ⟨P, hP_mem⟩).symm
    have hcos_id : ∀ (k : ℤ) (θ : ℝ),
        (1 / 2 : ℂ) * (AddCircle.fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) +
          AddCircle.fourier (T := 2 * Real.pi) k ((-θ : ℝ) : AddCircle (2 * Real.pi))) =
          ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := fun k θ ↦ by
      rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
          (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
        show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    have havg : ((fejerConv m s H θ : ℝ) : ℂ) =
        ∑ k : Finset.Icc (-(N : ℤ)) N, c k * ((Real.cos ((k.val : ℝ) * θ) : ℝ) : ℂ) := by
      have hhalf : ((fejerConv m s H θ : ℝ) : ℂ) = (1 / 2 : ℂ) *
          (P (θ : AddCircle (2 * Real.pi)) + P ((-θ : ℝ) : AddCircle (2 * Real.pi))) := by
        rw [hP_eval θ, hP_eval (-θ), fejerConv_even m s hH_even θ]; ring
      rw [hhalf, hsumP (θ : AddCircle (2 * Real.pi)), hsumP ((-θ : ℝ) : AddCircle (2 * Real.pi)),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_add, mul_left_comm, hcos_id]
    have hre := congrArg Complex.re havg
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hre
    rw [hre, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos]

/-- Integration-by-parts derivative identity for `fejerConv m s H`. -/
theorem hasDerivAt_fejerConv_ibp {m s : ℕ} {H D : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hD_int : ∀ a b : ℝ, IntervalIntegrable D volume a b)
    (hftc : ∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u)
    (hH_ac : AbsolutelyContinuousOnInterval H (-Real.pi) Real.pi) (θ : ℝ) :
    HasDerivAt (fejerConv m s H)
      (fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * D u) θ := by
  let fejerDeriv : ℝ → ℝ := fun v ↦
    ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, -(1 - |(k : ℝ)| / (m : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v)
  let K' : ℝ → ℝ := fun v ↦ (s : ℝ) * fejerReal m v ^ (s - 1) * fejerDeriv v
  have hK'_cont : Continuous K' := (continuous_const.mul ((continuous_fejerReal m).pow (s - 1))).mul
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hfd_deriv : ∀ v : ℝ, HasDerivAt (fejerReal m) (fejerDeriv v) v := fun v ↦ by
    rw [show fejerReal m = fun x ↦ ∑ k ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 - |(k : ℝ)| / (m : ℝ)) * Real.cos ((k : ℝ) * x) from _root_.funext (fejerReal_eq_sum m)]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hd := (Real.hasDerivAt_cos ((k : ℝ) * v)).comp v
      (by simpa using (hasDerivAt_id v).const_mul (k : ℝ))
    exact (hd.const_mul (1 - |(k : ℝ)| / (m : ℝ))).congr_deriv (by ring)
  have hK'_deriv : ∀ v : ℝ, HasDerivAt (fun t ↦ fejerReal m t ^ s) (K' v) v := fun v ↦
    (hfd_deriv v).pow s
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ v : ℝ, |K' v| ≤ M' := by
    let B : ℝ := ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, |(1 - |(k : ℝ)| / (m : ℝ)) * (k : ℝ)|
    refine ⟨(s : ℝ) * (m : ℝ) ^ (s - 1) * B, by positivity, fun v ↦ ?_⟩
    have hfe : |fejerReal m v| ≤ (m : ℝ) := by
      rw [abs_of_nonneg (fejerReal_nonneg m v)]; exact fejerReal_le m v
    have hfd : |fejerDeriv v| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by
        rw [show -(1 - |(k : ℝ)| / (m : ℝ)) * (k : ℝ) * Real.sin ((k : ℝ) * v) =
            -((1 - |(k : ℝ)| / (m : ℝ)) * (k : ℝ)) * Real.sin ((k : ℝ) * v) by ring,
          abs_mul, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    dsimp only [K']; rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hfe _)
      (Nat.cast_nonneg s)) hfd (abs_nonneg _) (by positivity)
  let F : ℝ → ℝ → ℝ := fun t u ↦ fejerReal m (t - u) ^ s * H u
  let F' : ℝ → ℝ → ℝ := fun t u ↦ K' (t - u) * H u
  have h_dom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -Real.pi) (b := Real.pi) (x₀ := θ) (s := univ) (F := F) (F' := F')
    (bound := fun u ↦ M' * |H u|) univ_mem
    (Eventually.of_forall fun x ↦ (((continuous_fejerReal m).comp
      (continuous_const.sub continuous_id)).pow s |>.mul hH_cont).aestronglyMeasurable)
    ((((continuous_fejerReal m).comp (continuous_const.sub continuous_id)).pow s |>.mul
      hH_cont).intervalIntegrable _ _)
    ((hK'_cont.comp (continuous_const.sub continuous_id) |>.mul hH_cont).aestronglyMeasurable)
    (Eventually.of_forall fun u _ t _ ↦ by
      change ‖K' (t - u) * H u‖ ≤ M' * |H u|
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM'.2 _) (abs_nonneg _))
    ((hH_cont.abs.const_mul M').intervalIntegrable _ _)
    (Eventually.of_forall fun u _ t _ ↦ by
      have hd := (hK'_deriv (t - u)).comp t ((hasDerivAt_id t).sub_const u)
      exact (hd.mul_const (H u)).congr_deriv (by simp [F']))
  have h_deriv_raw : HasDerivAt (fejerConv m s H)
      (fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, K' (θ - u) * H u) θ := by
    rw [fejerConv_def]; exact (h_dom.2.const_mul (fejerPowNormConst m s)).congr_deriv rfl
  let φ : ℝ → ℝ := fun u ↦ fejerReal m (θ - u) ^ s
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-K' (θ - u)) u := fun u ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ θ - t) (-1) u := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id u).neg.const_add θ
    exact ((hK'_deriv (θ - u)).comp u hsub).congr_deriv (by simp)
  have hφ_ac : AbsolutelyContinuousOnInterval φ (-Real.pi) Real.pi := by
    have hK'_sub_int : ∀ b : ℝ, IntervalIntegrable (fun x ↦ -K' (θ - x)) volume (-Real.pi) b :=
      fun b ↦ (hK'_cont.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ b
    have hφ_eq : φ = fun u ↦ φ (-Real.pi) + ∫ x in (-Real.pi)..u, -K' (θ - x) := by
      ext u; linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hφ_deriv x) (hK'_sub_int u)]
    rw [hφ_eq]
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simp
      ).comp_absolutelyContinuousOnInterval
      ((hK'_sub_int Real.pi).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hibp := hφ_ac.integral_mul_deriv_eq_deriv_mul hH_ac
  have h_bdry : φ Real.pi * H Real.pi - φ (-Real.pi) * H (-Real.pi) = 0 := by
    have hH_pi : H Real.pi = H (-Real.pi) := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hH_per (-Real.pi)
    have hφ_pi : φ Real.pi = φ (-Real.pi) := by
      dsimp only [φ]
      rw [show θ - Real.pi = (θ - -Real.pi) - 2 * Real.pi by ring, (fejerReal_periodic m).sub_eq]
    rw [hH_pi, hφ_pi, sub_self]
  have h_deriv_H : ∀ᵐ u ∂volume, u ∈ uIoc (-Real.pi) Real.pi → deriv H u = D u := by
    have h0_mem : (0 : ℝ) ∈ uIcc (-Real.pi) Real.pi := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have heq_fn : (fun y ↦ H 0 + ∫ t in (0 : ℝ)..y, D t) = H := by ext y; linarith [hftc y]
    refine (hD_int (-Real.pi) Real.pi).ae_hasDerivAt_integral.mono fun u hu hm ↦ ?_
    have hd := (hu (uIoc_subset_uIcc hm) 0 h0_mem).const_add (H 0)
    rw [heq_fn] at hd; exact hd.deriv
  have h_lhs_eq : ∫ u in (-Real.pi)..Real.pi, φ u * deriv H u =
      ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * D u :=
    intervalIntegral.integral_congr_ae (h_deriv_H.mono fun u hu hm ↦ by rw [hu hm])
  have h_rhs_eq : ∫ u in (-Real.pi)..Real.pi, deriv φ u * H u =
      -∫ u in (-Real.pi)..Real.pi, K' (θ - u) * H u := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [(hφ_deriv u).deriv, neg_mul]
  rw [h_lhs_eq, h_bdry, zero_sub, h_rhs_eq, neg_neg] at hibp
  rwa [← hibp] at h_deriv_raw

/-- Fejér-power convolution preserves constant functions (`fejerConv m s (fun _ ↦ 1) θ = 1`). -/
theorem fejerConv_const_eq {m s : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    fejerConv m s (fun _ ↦ (1 : ℝ)) θ = 1 := by
  rw [fejerConv_apply]
  simp_rw [mul_one]
  have hper : Function.Periodic (fun v ↦ fejerReal m v ^ s) (2 * Real.pi) := fun v ↦ by
    dsimp only; rw [fejerReal_periodic m v]
  rw [periodic_integral_sub_left' hper θ]
  exact fejerPowNormConst_mul_integral_fejerReal_pow hm

/-! ### Section 2: Localized kernel decay, moments, and `|sin (· / 2)|^A` convolution bounds -/

private lemma periodic_subinterval_le_full {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi) :
    ∫ x in a..b, f x ≤ ∫ x in (-Real.pi)..Real.pi, f x := by
  have hmono : ∫ x in a..b, f x ≤ ∫ x in a..(a + 2 * Real.pi), f x :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Eventually.of_forall hf_nn) (hf_int a (a + 2 * Real.pi))
  have hper := hf.intervalIntegral_add_eq a (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  exact hmono.trans_eq hper

private lemma intervalIntegrable_abs_sin_rpow {A : ℝ} (hA : -1 < A) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ |Real.sin (θ / 2)| ^ A) volume a b :=
  (intervalIntegrable_jacobiTrigWeight hA (by norm_num : (-1 : ℝ) < 0) a b).congr
    fun θ _ ↦ by rw [jacobiTrigWeight_apply, Real.rpow_zero, mul_one]

private lemma periodic_abs_sin_rpow (A : ℝ) :
    Function.Periodic (fun θ ↦ |Real.sin (θ / 2)| ^ A) (2 * Real.pi) := fun θ ↦ by
  simp only [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]

private lemma intervalIntegrable_abs_sin_rpow_shift {A : ℝ} (hA : -1 < A) (w a b : ℝ) :
    IntervalIntegrable (fun v ↦ |Real.sin ((w + v) / 2)| ^ A) volume a b := by
  simpa [add_comm] using (intervalIntegrable_abs_sin_rpow hA (w + a) (w + b)).comp_add_left w

private lemma intervalIntegrable_fejerReal_pow_mul_sin_shift {A : ℝ} (hA : -1 < A)
    (m s : ℕ) (w a b : ℝ) :
    IntervalIntegrable (fun v ↦ fejerReal m v ^ s * |Real.sin ((w + v) / 2)| ^ A)
      volume a b :=
  (intervalIntegrable_abs_sin_rpow_shift hA w a b).continuousOn_mul
    ((continuous_fejerReal m).pow s).continuousOn

private lemma integral_rpow_abs_subinterval_le {A : ℝ} (hA0 : -1 < A) (hA1 : A < 0)
    (a : ℝ) {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1 / 4) :
    ∫ θ in a..(a + L), |Real.sin (θ / 2)| ^ A ≤
      (2 * Real.pi ^ (-A) / (A + 1) + 2 ^ (-A)) * L ^ (A + 1) := by
  set k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  set a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have ha'_lo : -Real.pi ≤ a' := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((a + Real.pi) / (2 * Real.pi)))
    dsimp only [a']; linarith
  have ha'_hi : a' < Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((a + Real.pi) / (2 * Real.pi)))
    dsimp only [a']; linarith
  have hshift : ∫ θ in a..(a + L), |Real.sin (θ / 2)| ^ A =
      ∫ θ in a'..(a' + L), |Real.sin (θ / 2)| ^ A := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun θ ↦ |Real.sin (θ / 2)| ^ A) ((k : ℝ) * (2 * Real.pi)) (a := a) (b := a + L)
    rw [show a + L - (k : ℝ) * (2 * Real.pi) = a' + L by dsimp only [a']; ring] at hcomp
    rw [← hcomp]; exact intervalIntegral.integral_congr fun θ _ ↦
      ((periodic_abs_sin_rpow A).sub_int_mul_eq k).symm
  have hint_abs_pow : ∀ x y : ℝ, IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ A) volume x y := fun x y ↦ by
    have h0 : ∀ z : ℝ, IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ A) volume 0 z := fun z ↦ by
      rcases le_total 0 z with hz | hz
      · refine (intervalIntegral.intervalIntegrable_rpow' hA0 (a := 0) (b := z)).congr_ae ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hz]
        exact Eventually.of_forall fun θ hθ ↦ by rw [abs_of_pos hθ.1]
      · have h1 : IntervalIntegrable (fun θ : ℝ ↦ (-θ) ^ A) volume z 0 :=
          (IntervalIntegrable.iff_comp_neg (a := z) (b := 0) (f := fun θ : ℝ ↦ (-θ) ^ A)).mpr (by
            simpa only [neg_neg, neg_zero] using
              (intervalIntegral.intervalIntegrable_rpow' hA0 (a := 0) (b := -z)).symm)
        refine (h1.congr_ae ?_).symm
        rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hz]
        exact Eventually.of_forall fun θ hθ ↦ by rw [abs_of_nonpos hθ.2]
    exact (h0 x).symm.trans (h0 y)
  have h0L : ∫ t in (0 : ℝ)..L, t ^ A = L ^ (A + 1) / (A + 1) := by
    rw [_root_.integral_rpow (Or.inl hA0), Real.zero_rpow (by linarith), sub_zero]
  have h2L : L ^ (A + 1) / (A + 1) ≤ 2 * L ^ (A + 1) / (A + 1) := by
    rw [mul_div_assoc]
    linarith [div_nonneg (Real.rpow_nonneg hL0.le (A + 1)) (by linarith : 0 ≤ A + 1)]
  have h_abs_pow_int : ∫ θ in a'..(a' + L), |θ| ^ A ≤ 2 * L ^ (A + 1) / (A + 1) := by
    rcases le_or_gt 0 a' with ha0 | ha0
    · have h1 := intervalIntegral.integral_comp_add_left (fun θ : ℝ ↦ |θ| ^ A) a'
        (a := (0 : ℝ)) (b := L)
      rw [add_zero] at h1
      have hint_a : IntervalIntegrable (fun t : ℝ ↦ |a' + t| ^ A) volume 0 L := by
        simpa only [sub_self, add_sub_cancel_left] using (hint_abs_pow a' (a' + L)).comp_add_left a'
      have h2 : ∫ t in (0 : ℝ)..L, |a' + t| ^ A ≤ ∫ t in (0 : ℝ)..L, t ^ A := by
        refine intervalIntegral.integral_mono_ae_restrict hL0.le hint_a
          (intervalIntegral.intervalIntegrable_rpow' hA0) ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 0)} = 0)] with t ht0 ht
        exact Real.rpow_le_rpow_of_nonpos (lt_of_le_of_ne ht.1 (Ne.symm ht0))
          (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith) hA1.le
      rw [h1, h0L] at h2; exact h2.trans h2L
    · rcases le_or_gt (a' + L) 0 with haL0 | haL0
      · have h1 := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ |θ| ^ A) (a' + L)
          (a := (0 : ℝ)) (b := L)
        rw [sub_zero, add_sub_cancel_right] at h1
        have hint_sub : IntervalIntegrable (fun t : ℝ ↦ |a' + L - t| ^ A) volume 0 L := by
          simpa only [sub_self, add_sub_cancel_left] using
            ((hint_abs_pow a' (a' + L)).comp_sub_left (a' + L)).symm
        have h2 : ∫ t in (0 : ℝ)..L, |a' + L - t| ^ A ≤ ∫ t in (0 : ℝ)..L, t ^ A := by
          refine intervalIntegral.integral_mono_ae_restrict hL0.le hint_sub
            (intervalIntegral.intervalIntegrable_rpow' hA0) ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ (t ≠ 0)} = 0)] with t ht0 ht
          exact Real.rpow_le_rpow_of_nonpos (lt_of_le_of_ne ht.1 (Ne.symm ht0))
            (by rw [abs_of_nonpos (by linarith [ht.1])]; linarith) hA1.le
        rw [h1, h0L] at h2; exact h2.trans h2L
      · have hsub_L : ∫ θ in a'..(a' + L), |θ| ^ A ≤ ∫ θ in (-L)..L, |θ| ^ A :=
          intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
            (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (abs_nonneg θ) A) (hint_abs_pow (-L) L)
        have hsymm : ∫ θ in (-L)..L, |θ| ^ A = 2 * L ^ (A + 1) / (A + 1) := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (hint_abs_pow (-L) 0) (hint_abs_pow 0 L)
          have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L)
            (fun θ : ℝ ↦ |θ| ^ A)
          rw [neg_zero] at hc; simp only [abs_neg] at hc
          have hpos_eq : ∫ θ in (0 : ℝ)..L, |θ| ^ A = L ^ (A + 1) / (A + 1) := by
            rw [← h0L]; refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hL0.le]
            exact Eventually.of_forall fun θ hθ ↦ by rw [abs_of_pos hθ.1]
          rw [← hsp, ← hc, hpos_eq]; ring
        exact hsub_L.trans_eq hsymm
  have h_pt : ∀ θ ∈ Icc a' (a' + L), θ ≠ 0 →
      |Real.sin (θ / 2)| ^ A ≤ Real.pi ^ (-A) * |θ| ^ A + 2 ^ (-A) := fun θ hθ hθ0 ↦ by
    rcases le_or_gt θ Real.pi with hle | hgt
    · have hsin_lb : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
        rw [abs_sin_abs_eq' (θ / 2), show |θ / 2| = |θ| / 2 by rw [abs_div, abs_two] ]
        exact div_pi_le_abs_sin_half (abs_nonneg _) (abs_le.mpr ⟨by linarith [ha'_lo, hθ.1], hle⟩)
      have hpow : |Real.sin (θ / 2)| ^ A ≤ (|θ| / Real.pi) ^ A :=
        Real.rpow_le_rpow_of_nonpos (div_pos (abs_pos.mpr hθ0) Real.pi_pos) hsin_lb hA1.le
      have hrw : (|θ| / Real.pi) ^ A = Real.pi ^ (-A) * |θ| ^ A := by
        rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr Real.pi_pos.le),
          Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le, mul_comm]
      exact (hpow.trans_eq hrw).trans (le_add_of_nonneg_right (Real.rpow_nonneg two_pos.le _))
    · have hcos_lb : 1 / 2 ≤ Real.sin (θ / 2) := by
        rw [show θ / 2 = (θ - Real.pi) / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
          ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_gt_three, hθ.2, ha'_hi])
      have hpow := Real.rpow_le_rpow_of_nonpos (by norm_num) (hcos_lb.trans (le_abs_self _)) hA1.le
      rw [show (1 / 2 : ℝ) ^ A = 2 ^ (-A) by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le] ] at hpow
      exact hpow.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _)))
  have hmono : ∫ θ in a'..(a' + L), |Real.sin (θ / 2)| ^ A ≤
      ∫ θ in a'..(a' + L), (Real.pi ^ (-A) * |θ| ^ A + 2 ^ (-A)) := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith)
      (intervalIntegrable_abs_sin_rpow hA0 a' (a' + L))
      (((hint_abs_pow a' (a' + L)).const_mul _).add intervalIntegrable_const) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp : volume {θ : ℝ | ¬ (θ ≠ 0)} = 0)] with θ hθ0 hθ
    exact h_pt θ hθ hθ0
  have hL_pow : L ≤ L ^ (A + 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hL0 (by linarith : L ≤ 1) (by linarith : A + 1 ≤ 1)
  rw [hshift]
  calc ∫ θ in a'..(a' + L), |Real.sin (θ / 2)| ^ A
      ≤ ∫ θ in a'..(a' + L), (Real.pi ^ (-A) * |θ| ^ A + 2 ^ (-A)) := hmono
    _ = Real.pi ^ (-A) * (∫ θ in a'..(a' + L), |θ| ^ A) + 2 ^ (-A) * L := by
        rw [intervalIntegral.integral_add ((hint_abs_pow a' (a' + L)).const_mul _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm L]
    _ ≤ Real.pi ^ (-A) * (2 * L ^ (A + 1) / (A + 1)) + 2 ^ (-A) * L ^ (A + 1) := by
        have h2nn : (0 : ℝ) ≤ 2 ^ (-A) := Real.rpow_nonneg two_pos.le _
        have hpnn : (0 : ℝ) ≤ Real.pi ^ (-A) := Real.rpow_nonneg Real.pi_pos.le _
        gcongr
    _ = (2 * Real.pi ^ (-A) / (A + 1) + 2 ^ (-A)) * L ^ (A + 1) := by ring

/-- Moment bound for the normalized `s`-th power of the Fejér kernel against `|sin (v / 2)|^r`. -/
theorem integral_fejerReal_pow_mul_sin_rpow_le {m s : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr0 : 0 ≤ r) (hrs : r + 2 ≤ 2 * (s : ℝ)) :
    fejerPowNormConst m s * ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin (v / 2)| ^ r ≤
      ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) * (m : ℝ) ^ (-r) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcont_K : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  have hcont_S : Continuous (fun v : ℝ ↦ |Real.sin (v / 2)| ^ r) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).abs.rpow_const fun _ ↦ Or.inr hr0
  have hcont_dom : Continuous (fun v : ℝ ↦
      4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ)) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)).rpow
      continuous_const fun v ↦ Or.inl (one_add_mul_abs_sin_pos' m v).ne')
  have hpt : ∀ v : ℝ, fejerReal m v ^ s * |Real.sin (v / 2)| ^ r ≤
      4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) := fun v ↦ by
    have hpos := one_add_mul_abs_sin_pos' m v
    have h1_le : 1 ≤ 1 + (m : ℝ) * |Real.sin (v / 2)| :=
      le_add_of_nonneg_right (mul_nonneg hm_pos.le (abs_nonneg _))
    have hK : fejerReal m v ^ s ≤
        4 ^ s * (m : ℝ) ^ (s : ℝ) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-(2 * (s : ℝ))) := by
      have h1 := pow_le_pow_left₀ (fejerReal_nonneg m v) (fejerReal_le_four_mul_div hm v) s
      rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast (m : ℝ) s,
        ← Real.rpow_natCast ((1 + (m : ℝ) * |Real.sin (v / 2)|) ^ 2) s,
        ← Real.rpow_natCast (1 + (m : ℝ) * |Real.sin (v / 2)|) 2,
        ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le,
        show ((2 : ℕ) : ℝ) * (s : ℝ) = 2 * (s : ℝ) by norm_num] at h1
      exact h1.trans_eq (by ring)
    have hS : |Real.sin (v / 2)| ^ r ≤
        (m : ℝ) ^ (-r) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ r := by
      have hmul : |Real.sin (v / 2)| ≤ (m : ℝ)⁻¹ * (1 + (m : ℝ) * |Real.sin (v / 2)|) := by
        rw [le_inv_mul_iff₀ hm_pos]; linarith
      calc |Real.sin (v / 2)| ^ r
          ≤ ((m : ℝ)⁻¹ * (1 + (m : ℝ) * |Real.sin (v / 2)|)) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) hmul hr0
        _ = (m : ℝ) ^ (-r) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ r := by
            rw [Real.mul_rpow (inv_nonneg.mpr hm_pos.le) hpos.le, Real.inv_rpow hm_pos.le,
              ← Real.rpow_neg hm_pos.le]
    have hpow_le : (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (r - 2 * (s : ℝ)) ≤
        (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
    calc fejerReal m v ^ s * |Real.sin (v / 2)| ^ r
        ≤ (4 ^ s * (m : ℝ) ^ (s : ℝ) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-(2 * (s : ℝ)))) *
            ((m : ℝ) ^ (-r) * (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ r) :=
          mul_le_mul hK hS (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = 4 ^ s * ((m : ℝ) ^ (s : ℝ) * (m : ℝ) ^ (-r)) *
            ((1 + (m : ℝ) * |Real.sin (v / 2)|) ^ r *
              (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-(2 * (s : ℝ)))) := by ring
      _ = 4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) *
            (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (r - 2 * (s : ℝ)) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hpos, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ ≤ _ := by gcongr
  have hint := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hcont_K.mul hcont_S).intervalIntegrable (-Real.pi) Real.pi (μ := volume))
    (hcont_dom.intervalIntegrable (-Real.pi) Real.pi (μ := volume)) fun v _ ↦ hpt v
  rw [intervalIntegral.integral_const_mul] at hint
  have hint_pos : 0 ≤ ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin (v / 2)| ^ r :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun v _ ↦
      mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hdom_bd : 4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) *
      ∫ v in (-Real.pi)..Real.pi, (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ (-2 : ℝ) ≤
      4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) * (2 * Real.pi / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (integral_one_add_mul_abs_sin_inv_sq_le' hm) (by positivity)
  calc fejerPowNormConst m s *
        ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin (v / 2)| ^ r
      ≤ ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (m : ℝ) ^ (1 - (s : ℝ))) *
          (4 ^ s * (m : ℝ) ^ ((s : ℝ) - r) * (2 * Real.pi / (m : ℝ))) :=
        mul_le_mul (fejerPowNormConst_le (n := m) (s := s) hm) (hint.trans hdom_bd)
          hint_pos (by positivity)
    _ = ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) *
          ((m : ℝ) ^ (1 - (s : ℝ)) * (m : ℝ) ^ ((s : ℝ) - r) * (m : ℝ) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    _ = ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)) * (m : ℝ) ^ (-r) := by
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 2; ring

/-- Off-origin pointwise decay `fejerReal m v ^ s ≤ (4 * π^2)^s * m^(-s) * v^(-2s)` on `(0, π]`. -/
theorem fejerReal_pow_le_on_Icc {m s : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ Real.pi) :
    fejerReal m v ^ s ≤
      (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * v ^ (-(2 * (s : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsin_lb := div_pi_le_abs_sin_half hv0.le hv1
  have hfe1 : fejerReal m v ≤ 4 * Real.pi ^ 2 * (m : ℝ)⁻¹ * v ^ (-2 : ℝ) := by
    have hden : (m : ℝ) * (v / Real.pi) ≤ 1 + (m : ℝ) * |Real.sin (v / 2)| :=
      le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left hsin_lb hm_pos.le)
    calc fejerReal m v ≤ 4 * (m : ℝ) / (1 + (m : ℝ) * |Real.sin (v / 2)|) ^ 2 :=
          fejerReal_le_four_mul_div hm v
      _ ≤ 4 * (m : ℝ) / ((m : ℝ) * (v / Real.pi)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hden 2)
      _ = 4 * Real.pi ^ 2 * (m : ℝ)⁻¹ * v ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hv0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hm_pos.ne', hv0.ne', Real.pi_ne_zero]
  have hpow := pow_le_pow_left₀ (fejerReal_nonneg m v) hfe1 s
  rwa [mul_pow, mul_pow, ← Real.rpow_natCast (m : ℝ)⁻¹ s, Real.inv_rpow hm_pos.le,
    ← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (v ^ (-2 : ℝ)) s,
    ← Real.rpow_mul hv0.le, show (-2 : ℝ) * (s : ℝ) = -(2 * (s : ℝ)) by ring] at hpow

private lemma fejerReal_pow_le_on_Icc_eighth {m s : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hv0 : 1 / 8 ≤ v) (hv1 : v ≤ Real.pi) :
    fejerReal m v ^ s ≤ (4 * (8 * Real.pi) ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) := by
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv0
  have hv_pow : v ^ (-(2 * (s : ℝ))) ≤ (8 : ℝ) ^ (2 * s) := by
    calc v ^ (-(2 * (s : ℝ))) ≤ (1 / 8 : ℝ) ^ (-(2 * (s : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hv0 (by linarith [Nat.cast_nonneg (α := ℝ) s])
      _ = (8 : ℝ) ^ (2 * s) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
            show 2 * (s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ((fejerReal_pow_le_on_Icc hm hv_pos hv1).trans
    (mul_le_mul_of_nonneg_left hv_pow (by positivity))).trans_eq ?_
  rw [mul_pow 4 (Real.pi ^ 2) s, mul_pow 4 ((8 * Real.pi) ^ 2) s,
    mul_pow 8 Real.pi 2, mul_pow (8 ^ 2) (Real.pi ^ 2) s, pow_mul (8 : ℝ) 2 s]; ring

private lemma integral_abs_sin_rpow_ball_le {A : ℝ} (hA : -1 < A) :
    ∃ C > 0, ∀ (u : ℝ) {v : ℝ}, 0 < v → v ≤ 1 / 8 → |Real.sin (u / 2)| ≤ 8 * v →
      ∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A ≤ C * v ^ (A + 1) := by
  rcases le_or_gt 0 A with hA0 | hA_neg
  · refine ⟨2 * 9 ^ A, by positivity, fun u {v} hv0 _ huv ↦ ?_⟩
    have hpt : ∀ θ ∈ Icc (u - v) (u + v), |Real.sin (θ / 2)| ^ A ≤ (9 * v) ^ A := fun θ hθ ↦ by
      have hlip := Real.lipschitzWith_sin.dist_le_mul (θ / 2) (u / 2)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show θ / 2 - u / 2 = (θ - u) / 2 by ring, abs_div, abs_two] at hlip
      have htri := abs_sub_abs_le_abs_sub (Real.sin (θ / 2)) (Real.sin (u / 2))
      have hbd : |Real.sin (θ / 2)| ≤ 9 * v := by
        have : |θ - u| ≤ v := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        linarith
      exact Real.rpow_le_rpow (abs_nonneg _) hbd hA0
    have hm := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_abs_sin_rpow hA (u - v) (u + v)) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show u + v - (u - v) = 2 * v by ring,
      Real.mul_rpow (by norm_num) hv0.le] at hm
    exact hm.trans_eq (by rw [Real.rpow_add hv0, Real.rpow_one]; ring)
  · set C₀ : ℝ := 2 * Real.pi ^ (-A) / (A + 1) + 2 ^ (-A)
    have hC₀_pos : 0 < C₀ := by
      dsimp only [C₀]; exact add_pos (div_pos (by positivity) (by linarith)) (by positivity)
    refine ⟨C₀ * 2 ^ (A + 1), by positivity, fun u {v} hv0 hv8 _ ↦ ?_⟩
    have h1 := integral_rpow_abs_subinterval_le hA hA_neg (u - v) (L := 2 * v) (by positivity)
      (by linarith)
    rw [show u - v + 2 * v = u + v by ring, Real.mul_rpow two_pos.le hv0.le] at h1
    exact h1.trans_eq (by dsimp only [C₀]; ring)

private lemma quarter_div_rpow_lower {m : ℕ} (hm : 1 ≤ m) (A : ℝ) {x : ℝ}
    (hx0 : 1 / (4 * (m : ℝ)) ≤ x) (hx1 : x ≤ 1) :
    (m : ℝ) ^ (-max 0 A) ≤ 4 ^ |A| * x ^ A := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx0
  rcases le_or_gt 0 A with hA | hA
  · rw [max_eq_right hA, abs_of_nonneg hA]
    have h1 := Real.rpow_le_rpow (by positivity) hx0 hA
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by norm_num) hm_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) A)
    rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
      Real.rpow_zero, one_mul] at h2
  · rw [max_eq_left hA.le, neg_zero, Real.rpow_zero]
    have h1 : 1 ≤ x ^ A := by simpa using Real.rpow_le_rpow_of_nonpos hx_pos hx1 hA.le
    have h4 : (1 : ℝ) ≤ 4 ^ |A| := Real.one_le_rpow (by norm_num) (abs_nonneg A)
    nlinarith

private lemma integral_rpow_Icc_eighth_le {L r : ℝ} (hL0 : 0 < L) (hL8 : L ≤ 1 / 8)
    (hr : 0 < -r - 1) :
    ∫ v in L..(1 / 8), v ^ r ≤ L ^ (r + 1) / (-r - 1) := by
  rw [_root_.integral_rpow (Or.inr ⟨by linarith,
    by rw [uIcc_of_le hL8]; intro h0; linarith [h0.1, hL0]⟩)]
  have h8_nn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (r + 1) := by positivity
  rw [show r + 1 = -(-r - 1) by ring, div_neg, show -(-r - 1) = r + 1 by ring,
    show -(((1 / 8 : ℝ) ^ (r + 1) - L ^ (r + 1)) / (-r - 1)) =
      (L ^ (r + 1) - (1 / 8 : ℝ) ^ (r + 1)) / (-r - 1) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

private lemma scale_m_L_rpow_le {m s : ℕ} (hm : 1 ≤ m) {A r u : ℝ}
    (hrs : r + 1 ≤ 2 * (s : ℝ)) (hu : 1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)|) :
    let L : ℝ := (1 / 8) * |Real.sin (u / 2)|
    (m : ℝ) ^ (1 - 2 * (s : ℝ)) * L ^ (A + r + 1 - 2 * (s : ℝ)) ≤
      (32 : ℝ) ^ (2 * (s : ℝ) - r - 1) * (8 : ℝ) ^ (-A) *
        (m : ℝ) ^ (-r) * |Real.sin (u / 2)| ^ A := by
  intro L
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsin_pos : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (by positivity) hu
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hmL : 1 / 32 ≤ (m : ℝ) * L := by
    dsimp only [L]
    have h1 : (m : ℝ) * ((1 / 8) * (1 / (4 * (m : ℝ)))) = 1 / 32 := by field_simp [hm_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hu hm_pos.le]
  have h1 : ((m : ℝ) * L) ^ (r + 1 - 2 * (s : ℝ)) ≤ (32 : ℝ) ^ (2 * (s : ℝ) - r - 1) := by
    calc ((m : ℝ) * L) ^ (r + 1 - 2 * (s : ℝ))
        ≤ (1 / 32 : ℝ) ^ (r + 1 - 2 * (s : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hmL (by linarith)
      _ = (32 : ℝ) ^ (2 * (s : ℝ) - r - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
  have hLA : L ^ A = (8 : ℝ) ^ (-A) * |Real.sin (u / 2)| ^ A := by
    dsimp only [L]
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  calc (m : ℝ) ^ (1 - 2 * (s : ℝ)) * L ^ (A + r + 1 - 2 * (s : ℝ))
      = (m : ℝ) ^ (-r) * (((m : ℝ) * L) ^ (r + 1 - 2 * (s : ℝ)) * L ^ A) := by
        rw [Real.mul_rpow hm_pos.le hL0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hm_pos,
          mul_assoc _ _ (L ^ A), ← Real.rpow_add hL0]
        rw [show -r + (r + 1 - 2 * (s : ℝ)) = 1 - 2 * (s : ℝ) by ring,
          show r + 1 - 2 * (s : ℝ) + A = A + r + 1 - 2 * (s : ℝ) by ring]
    _ ≤ (m : ℝ) ^ (-r) * ((32 : ℝ) ^ (2 * (s : ℝ) - r - 1) *
          ((8 : ℝ) ^ (-A) * |Real.sin (u / 2)| ^ A)) := by
        rw [← hLA]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0.le _)) (by positivity)
    _ = _ := by ring

private lemma abs_sin_rpow_ball_pt {A : ℝ} {u θ : ℝ}
    (hsin_pos : 0 < |Real.sin (u / 2)|) (hv : |θ - u| ≤ (1 / 8) * |Real.sin (u / 2)|) :
    |Real.sin (θ / 2)| ^ A ≤ 2 ^ |A| * |Real.sin (u / 2)| ^ A := by
  have hlip := Real.lipschitzWith_sin.dist_le_mul (θ / 2) (u / 2)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show θ / 2 - u / 2 = (θ - u) / 2 by ring, abs_div, abs_two] at hlip
  have htri1 := abs_sub_abs_le_abs_sub (Real.sin (θ / 2)) (Real.sin (u / 2))
  have htri2 := abs_sub_abs_le_abs_sub (Real.sin (u / 2)) (Real.sin (θ / 2))
  rw [abs_sub_comm] at htri2
  exact rpow_le_rpow_mul_of_le_mul_of_one_le'
    (lt_of_lt_of_le (by positivity) (by linarith : (1 / 2) * |Real.sin (u / 2)| ≤ _))
    hsin_pos (by norm_num) (by linarith) (by linarith) A

/-- Moment bound against `v^q * ∫_{u-v}^{u+v} |sin (θ / 2)|^A dθ` for `1 / (4m) ≤ |sin (u / 2)|`. -/
theorem fejerReal_moment_sin_rpow_le {A : ℝ} (hA : -1 < A) {q : ℝ} (hq : 0 ≤ q)
    {s : ℕ} (hs : max 0 A + q + 3 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      fejerPowNormConst m s *
        ∫ v in (0 : ℝ)..Real.pi,
          fejerReal m v ^ s * v ^ q * (∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A) ≤
        C * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A := by
  obtain ⟨C_b, hCb_pos, hCb⟩ := integral_abs_sin_rpow_ball_le hA
  set C_nc : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹
  have hC_nc_pos : 0 < C_nc := by dsimp only [C_nc]; positivity
  set C_mom : ℝ := C_nc * 4 ^ s * (2 * Real.pi)
  set I_sin : ℝ := ∫ θ in (-Real.pi)..Real.pi, |Real.sin (θ / 2)| ^ A
  have hI_sin_nn : 0 ≤ I_sin := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h2s_exp : 0 < 2 * (s : ℝ) - A - q - 2 := by linarith [le_max_right 0 A]
  set C₁ : ℝ := 2 ^ (|A| + 1) * Real.pi ^ (q + 1) * C_mom
  set C₂ : ℝ := C_nc * (4 * Real.pi ^ 2) ^ s * C_b / (2 * (s : ℝ) - A - q - 2) *
      (32 : ℝ) ^ (2 * (s : ℝ) - q - 2) * (8 : ℝ) ^ (-A)
  set C₃ : ℝ :=
    C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * Real.pi ^ (q + 1) * (I_sin + 1) * (4 : ℝ) ^ |A|
  refine ⟨C₁ + C₂ + C₃, by positivity, fun {m} hm {u} hu ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsin_pos : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (by positivity) hu
  set L : ℝ := (1 / 8) * |Real.sin (u / 2)|
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL8 : L ≤ 1 / 8 := by dsimp only [L]; linarith [Real.abs_sin_le_one (u / 2)]
  have h8_pi : (1 / 8 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  let Φ : ℝ → ℝ := fun y ↦ ∫ θ in (0 : ℝ)..y, |Real.sin (θ / 2)| ^ A
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (intervalIntegrable_abs_sin_rpow hA) 0
  let B : ℝ → ℝ := fun v ↦ ∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A
  have hB_cont : Continuous B := by
    have hB_eq : ∀ v : ℝ, B v = Φ (u + v) - Φ (u - v) := fun v ↦ by
      dsimp only [B, Φ]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_sin_rpow hA (u - v) 0)
        (intervalIntegrable_abs_sin_rpow hA 0 (u + v))
      rw [intervalIntegral.integral_symm 0 (u - v)] at hsp; linarith
    rw [show B = fun v ↦ Φ (u + v) - Φ (u - v) from _root_.funext hB_eq]
    exact (hΦ_cont.comp (continuous_const.add continuous_id)).sub
      (hΦ_cont.comp (continuous_const.sub continuous_id))
  have hB_nn : ∀ {v : ℝ}, 0 ≤ v → 0 ≤ B v := fun {v} hv ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let g : ℝ → ℝ := fun v ↦ fejerReal m v ^ s * v ^ q * B v
  have hg_cont : ContinuousOn g (Icc 0 Real.pi) :=
    ((((continuous_fejerReal m).pow s).continuousOn).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq)).mul hB_cont.continuousOn
  have hg_int : ∀ a b : ℝ, a ∈ Icc 0 Real.pi → b ∈ Icc 0 Real.pi →
      IntervalIntegrable g volume a b := fun a b ha hb ↦
    (hg_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsp := split_interval_three'
    (hg_int 0 L ⟨le_rfl, hL0.le.trans (hL8.trans h8_pi)⟩ ⟨hL0.le, hL8.trans h8_pi⟩)
    (hg_int L (1 / 8) ⟨hL0.le, hL8.trans h8_pi⟩ ⟨by norm_num, h8_pi⟩)
    (hg_int (1 / 8) Real.pi ⟨by norm_num, h8_pi⟩ ⟨Real.pi_pos.le, le_rfl⟩)
  have hnc_nn := (fejerPowNormConst_pos (n := m) (s := s) hm).le
  have hm_comb : (m : ℝ) ^ (1 - (s : ℝ)) * (m : ℝ) ^ (-(s : ℝ)) =
      (m : ℝ) ^ (1 - 2 * (s : ℝ)) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
  have h_p1 : fejerPowNormConst m s * ∫ v in (0 : ℝ)..L, g v ≤
      C₁ * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A := by
    have hB_loc : ∀ v ∈ Icc 0 L, B v ≤ 2 ^ (|A| + 1) * v * |Real.sin (u / 2)| ^ A := fun v hv ↦ by
      have hm0 := intervalIntegral.integral_mono_on (by linarith [hv.1])
        (intervalIntegrable_abs_sin_rpow hA (u - v) (u + v)) intervalIntegrable_const
        fun θ hθ ↦ abs_sin_rpow_ball_pt hsin_pos
          ((abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans hv.2)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show u + v - (u - v) = 2 * v by ring] at hm0
      exact hm0.trans_eq (by rw [Real.rpow_add two_pos, Real.rpow_one]; ring)
    have hKs_sin_cont :
        Continuous (fun v : ℝ ↦ fejerReal m v ^ s * |Real.sin (v / 2)| ^ (q + 1)) :=
      ((continuous_fejerReal m).pow s).mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).abs.rpow_const
          fun _ ↦ Or.inr (by positivity))
    have hm1 := intervalIntegral.integral_mono_on hL0.le
      (hg_int 0 L ⟨le_rfl, hL0.le.trans (hL8.trans h8_pi)⟩ ⟨hL0.le, hL8.trans h8_pi⟩)
      ((hKs_sin_cont.const_mul (2 ^ (|A| + 1) * Real.pi ^ (q + 1) *
        |Real.sin (u / 2)| ^ A)).intervalIntegrable 0 L) fun v hv ↦ by
        have hv_sin : v ^ (q + 1) ≤ Real.pi ^ (q + 1) * |Real.sin (v / 2)| ^ (q + 1) := by
          have hv_le : v ≤ Real.pi * |Real.sin (v / 2)| :=
            ((div_le_iff₀ Real.pi_pos).mp
              (div_pi_le_abs_sin_half hv.1 (hv.2.trans (hL8.trans h8_pi)))).trans_eq
              (mul_comm _ _)
          exact (Real.rpow_le_rpow hv.1 hv_le (by positivity)).trans_eq
            (Real.mul_rpow Real.pi_pos.le (abs_nonneg _))
        have hfs : 0 ≤ fejerReal m v ^ s := pow_nonneg (fejerReal_nonneg m v) _
        have h1 : g v ≤ 2 ^ (|A| + 1) * |Real.sin (u / 2)| ^ A *
            fejerReal m v ^ s * (v ^ q * v) :=
          (mul_le_mul_of_nonneg_left (hB_loc v hv)
            (mul_nonneg hfs (Real.rpow_nonneg hv.1 _))).trans_eq (by ring)
        have hvq1 : v ^ q * v ≤ Real.pi ^ (q + 1) * |Real.sin (v / 2)| ^ (q + 1) := by
          rcases eq_or_lt_of_le hv.1 with rfl | hvp
          · rw [mul_zero]; positivity
          · rw [show v ^ q * v = v ^ (q + 1) by rw [Real.rpow_add hvp, Real.rpow_one] ]
            exact hv_sin
        exact h1.trans ((mul_le_mul_of_nonneg_left hvq1 (by positivity)).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul] at hm1
    have hfull : ∫ v in (0 : ℝ)..L, fejerReal m v ^ s * |Real.sin (v / 2)| ^ (q + 1) ≤
        ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin (v / 2)| ^ (q + 1) :=
      intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) hL0.le (hL8.trans h8_pi)
        (Eventually.of_forall fun v ↦ by have := fejerReal_nonneg m v; positivity)
        (hKs_sin_cont.intervalIntegrable _ _)
    have hmom := integral_fejerReal_pow_mul_sin_rpow_le (s := s) hm (r := q + 1) (by positivity)
      (by linarith [le_max_left 0 A])
    have h1 : fejerPowNormConst m s * ∫ v in (0 : ℝ)..L, g v ≤
        2 ^ (|A| + 1) * Real.pi ^ (q + 1) * |Real.sin (u / 2)| ^ A * (fejerPowNormConst m s *
          ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin (v / 2)| ^ (q + 1)) :=
      (mul_le_mul_of_nonneg_left
        (hm1.trans (mul_le_mul_of_nonneg_left hfull (by positivity))) hnc_nn).trans_eq (by ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq
      (by dsimp only [C₁]; ring))
  have h_p2 : fejerPowNormConst m s * ∫ v in L..(1 / 8), g v ≤
      C₂ * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A := by
    have hdom_cont : ContinuousOn (fun v : ℝ ↦ (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
        C_b * v ^ (A + q + 1 - 2 * (s : ℝ))) (uIcc L (1 / 8)) := by
      rw [uIcc_of_le hL8]; exact continuousOn_const.mul (continuousOn_id.rpow_const fun v hv ↦
        Or.inl (by dsimp only [id_eq]; linarith [hv.1]))
    have hm1 := intervalIntegral.integral_mono_on hL8
      (hg_int L (1 / 8) ⟨hL0.le, hL8.trans h8_pi⟩ ⟨by norm_num, h8_pi⟩)
      hdom_cont.intervalIntegrable fun v hv ↦ by
        have hv_pos : 0 < v := lt_of_lt_of_le hL0 hv.1
        have hfe := fejerReal_pow_le_on_Icc (s := s) hm hv_pos (hv.2.trans h8_pi)
        have hBv := hCb u hv_pos hv.2 (by dsimp only [L] at hv; linarith [hv.1])
        refine (mul_le_mul (mul_le_mul_of_nonneg_right hfe (Real.rpow_nonneg hv_pos.le _)) hBv
          (hB_nn hv_pos.le) (by positivity)).trans_eq ?_
        rw [show ((4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * v ^ (-(2 * (s : ℝ)))) *
              v ^ q * (C_b * v ^ (A + 1)) = (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
              C_b * (v ^ (-(2 * (s : ℝ))) * v ^ q * v ^ (A + 1)) by ring,
          ← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 2; ring
    rw [intervalIntegral.integral_const_mul] at hm1
    have hexact :=
      integral_rpow_Icc_eighth_le (r := A + q + 1 - 2 * (s : ℝ)) hL0 hL8 (by linarith)
    rw [show A + q + 1 - 2 * (s : ℝ) + 1 = A + q + 2 - 2 * (s : ℝ) by ring,
      show -(A + q + 1 - 2 * (s : ℝ)) - 1 = 2 * (s : ℝ) - A - q - 2 by ring] at hexact
    have hg_nn : 0 ≤ ∫ v in L..(1 / 8), g v := intervalIntegral.integral_nonneg hL8 fun v hv ↦
      mul_nonneg (mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _)
        (Real.rpow_nonneg (lt_of_lt_of_le hL0 hv.1).le _)) (hB_nn (lt_of_lt_of_le hL0 hv.1).le)
    have hsc := scale_m_L_rpow_le (s := s) hm (r := q + 1) (A := A)
      (by linarith [le_max_left 0 A]) hu
    rw [show A + (q + 1) + 1 - 2 * (s : ℝ) = A + q + 2 - 2 * (s : ℝ) by ring,
      show 2 * (s : ℝ) - (q + 1) - 1 = 2 * (s : ℝ) - q - 2 by ring] at hsc
    have h1 : fejerPowNormConst m s * ∫ v in L..(1 / 8), g v ≤
        C_nc * (4 * Real.pi ^ 2) ^ s * C_b / (2 * (s : ℝ) - A - q - 2) *
          ((m : ℝ) ^ (1 - 2 * (s : ℝ)) * L ^ (A + q + 2 - 2 * (s : ℝ))) :=
      (mul_le_mul (fejerPowNormConst_le hm)
        (hm1.trans (mul_le_mul_of_nonneg_left hexact (by positivity))) hg_nn
        (by positivity)).trans_eq (by rw [← hm_comb]; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq
      (by dsimp only [C₂]; ring))
  have h_p3 : fejerPowNormConst m s * ∫ v in (1 / 8)..Real.pi, g v ≤
      C₃ * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A := by
    have hm1 := intervalIntegral.integral_mono_on h8_pi
      (hg_int (1 / 8) Real.pi ⟨by norm_num, h8_pi⟩ ⟨Real.pi_pos.le, le_rfl⟩)
      (intervalIntegrable_const (c := (4 * (8 * Real.pi) ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
        Real.pi ^ q * (I_sin + 1))) fun v hv ↦ by
        have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
        have hBv : B v ≤ I_sin + 1 :=
          (periodic_subinterval_le_full (periodic_abs_sin_rpow A)
            (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (intervalIntegrable_abs_sin_rpow hA) (by linarith [hv_pos])
            (by linarith [hv.2])).trans (by linarith)
        exact mul_le_mul (mul_le_mul (fejerReal_pow_le_on_Icc_eighth (s := s) hm hv.1 hv.2)
          (Real.rpow_le_rpow hv_pos.le hv.2 hq) (Real.rpow_nonneg hv_pos.le _) (by positivity))
          hBv (hB_nn hv_pos.le) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm1
    have hm_W : (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤
        (4 : ℝ) ^ |A| * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A := by
      have h1 : (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤ (m : ℝ) ^ (-(q + 1)) * (m : ℝ) ^ (-max 0 A) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)).trans_eq
          (Real.rpow_add hm_pos _ _)
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (quarter_div_rpow_lower hm A hu (Real.abs_sin_le_one _))
        (by positivity)).trans_eq (by ring))
    have hg_nn : 0 ≤ ∫ v in (1 / 8)..Real.pi, g v :=
      intervalIntegral.integral_nonneg h8_pi fun v hv ↦
        mul_nonneg (mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _)
          (Real.rpow_nonneg (by linarith [hv.1]) _)) (hB_nn (by linarith [hv.1]))
    have hpi_q : Real.pi * Real.pi ^ q = Real.pi ^ (q + 1) := by
      rw [Real.rpow_add Real.pi_pos, Real.rpow_one, mul_comm]
    have h1 : fejerPowNormConst m s * ∫ v in (1 / 8)..Real.pi, g v ≤
        C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * Real.pi ^ (q + 1) * (I_sin + 1) *
          (m : ℝ) ^ (1 - 2 * (s : ℝ)) :=
      (mul_le_mul (fejerPowNormConst_le hm)
        (hm1.trans (mul_le_mul_of_nonneg_right (by linarith : Real.pi - 1 / 8 ≤ Real.pi)
          (by positivity))) hg_nn (by positivity)).trans_eq
        (by rw [← hpi_q, ← hm_comb]; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hm_W (by positivity)).trans_eq
      (by dsimp only [C₃]; ring))
  rw [hsp, mul_add, mul_add]
  exact (add_le_add (add_le_add h_p1 h_p2) h_p3).trans_eq (by ring)

/-- Off-origin tail convolution bound on `[L, π]` for `|sin ((w + v) / 2)|^A`. -/
private lemma fejerReal_tail_sin_rpow_le {A : ℝ} (hA : -1 < A) {s : ℕ} (hs : 2 ≤ s)
    (hAs : max 0 A + 2 ≤ 2 * (s : ℝ)) :
    ∃ C_tail > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u w : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      |Real.sin (w / 2)| = |Real.sin (u / 2)| →
      fejerPowNormConst m s *
          ∫ v in ((1 / 8 : ℝ) * |Real.sin (u / 2)|)..Real.pi,
            fejerReal m v ^ s * |Real.sin ((w + v) / 2)| ^ A ≤
        C_tail * |Real.sin (u / 2)| ^ A := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set C_nc : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹
  have hC_nc_pos : 0 < C_nc := by dsimp only [C_nc]; positivity
  obtain ⟨C_b, hCb_pos, hCb⟩ := integral_abs_sin_rpow_ball_le hA
  have h2sA_pos : 0 < 2 * (s : ℝ) - A - 1 := by linarith [le_max_right 0 A]
  set I_sin : ℝ := ∫ θ in (-Real.pi)..Real.pi, |Real.sin (θ / 2)| ^ A
  have hI_sin_nn : 0 ≤ I_sin := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set C_tail : ℝ := C_nc * (4 * Real.pi ^ 2) ^ s *
      (C_b * (1 + 2 * (s : ℝ) / (2 * (s : ℝ) - A - 1))) *
      (32 : ℝ) ^ (2 * (s : ℝ) - 1) * (8 : ℝ) ^ (-A) +
    C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * (I_sin + 1) * (4 : ℝ) ^ |A|
  refine ⟨C_tail, by positivity, fun {m} hm {u w} hu hw_eq ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsin_u_pos : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (by positivity) hu
  let F : ℝ → ℝ := fun v ↦ fejerReal m v ^ s * |Real.sin ((w + v) / 2)| ^ A
  have hint_prod := intervalIntegrable_fejerReal_pow_mul_sin_shift hA m s w
  set L : ℝ := (1 / 8) * |Real.sin (u / 2)|
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL8 : L ≤ 1 / 8 := by dsimp only [L]; linarith [Real.abs_sin_le_one (u / 2)]
  have h8_pi : (1 / 8 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsp_r := (intervalIntegral.integral_add_adjacent_intervals
    (hint_prod L (1 / 8)) (hint_prod (1 / 8) Real.pi)).symm
  have hG_bd : ∀ v ∈ Icc L (1 / 8),
      ∫ t in L..v, |Real.sin ((w + t) / 2)| ^ A ≤ C_b * v ^ (A + 1) := fun v hv ↦ by
    have hv_pos : 0 < v := lt_of_lt_of_le hL0 hv.1
    have hsub : ∫ t in L..v, |Real.sin ((w + t) / 2)| ^ A ≤
        ∫ θ in (w - v)..(w + v), |Real.sin (θ / 2)| ^ A := by
      rw [intervalIntegral.integral_comp_add_left (fun θ ↦ |Real.sin (θ / 2)| ^ A) w]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith [hv.1]) le_rfl
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (intervalIntegrable_abs_sin_rpow hA (w - v) (w + v))
    exact hsub.trans (hCb w hv_pos hv.2 (by rw [hw_eq]; dsimp only [L] at hv; linarith [hv.1]))
  have hpart1 : ∫ v in L..(1 / 8), F v ≤
      (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
        (C_b * (1 + 2 * (s : ℝ) / (2 * (s : ℝ) - A - 1))) * L ^ (A + 1 - 2 * (s : ℝ)) := by
    have hS_int := intervalIntegrable_abs_sin_rpow_shift hA w L
    have hpow_cont : ∀ p : ℝ, ContinuousOn (fun v : ℝ ↦ v ^ p) (uIcc L (1 / 8)) := fun p ↦ by
      rw [uIcc_of_le hL8]
      exact continuousOn_id.rpow_const fun v hv ↦ Or.inl (by dsimp only [id_eq]; linarith [hv.1])
    have h1 : ∫ v in L..(1 / 8), F v ≤ (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
          ∫ v in L..(1 / 8), v ^ (-(2 * (s : ℝ))) * |Real.sin ((w + v) / 2)| ^ A := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hL8 (hint_prod L (1 / 8))
        (((hS_int (1 / 8)).continuousOn_mul (hpow_cont _)).const_mul _) fun v hv ↦
          (mul_le_mul_of_nonneg_right
            (fejerReal_pow_le_on_Icc hm (lt_of_lt_of_le hL0 hv.1) (hv.2.trans h8_pi))
            (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
    let G : ℝ → ℝ := fun v ↦ ∫ t in L..v, |Real.sin ((w + t) / 2)| ^ A
    let ψ : ℝ → ℝ := fun v ↦ v ^ (-(2 * (s : ℝ)))
    have hG_ac : AbsolutelyContinuousOnInterval G L (1 / 8) :=
      (hS_int (1 / 8)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hψ_ac : AbsolutelyContinuousOnInterval ψ L (1 / 8) := by
      refine (contDiffOn_id.rpow_const_of_ne fun v hv ↦ ?_).absolutelyContinuousOnInterval
      rw [uIcc_of_le hL8] at hv; dsimp only [id_eq]; linarith [hv.1]
    have hibp := hψ_ac.integral_mul_deriv_eq_deriv_mul hG_ac
    have h_lhs_ibp : ∫ v in L..(1 / 8), ψ v * deriv G v =
        ∫ v in L..(1 / 8), v ^ (-(2 * (s : ℝ))) * |Real.sin ((w + v) / 2)| ^ A :=
      intervalIntegral.integral_congr_ae <| (hS_int (1 / 8)).ae_hasDerivAt_integral.mono
        fun v hv hm ↦ by rw [(hv (uIoc_subset_uIcc hm) L left_mem_uIcc).deriv]
    have h_bdry_le : ψ (1 / 8) * G (1 / 8) ≤ C_b * L ^ (A + 1 - 2 * (s : ℝ)) := by
      have h1 : ψ (1 / 8) * G (1 / 8) ≤ C_b * (1 / 8 : ℝ) ^ (A + 1 - 2 * (s : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left (hG_bd (1 / 8) ⟨hL8, le_rfl⟩)
          (by dsimp only [ψ]; positivity)).trans_eq ?_
        dsimp only [ψ]; rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 8)]
        congr 2; ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hL0 hL8 (by linarith [le_max_right 0 A])) hCb_pos.le)
    have h_int_ibp : -∫ v in L..(1 / 8), deriv ψ v * G v ≤
        C_b * (2 * (s : ℝ) / (2 * (s : ℝ) - A - 1)) * L ^ (A + 1 - 2 * (s : ℝ)) := by
      rw [← intervalIntegral.integral_neg]
      have h_eq : ∫ v in L..(1 / 8), -(deriv ψ v * G v) =
          ∫ v in L..(1 / 8), 2 * (s : ℝ) * v ^ (-(2 * (s : ℝ)) - 1) * G v :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [uIcc_of_le hL8] at hv
          have hd : HasDerivAt ψ (-(2 * (s : ℝ)) * v ^ (-(2 * (s : ℝ)) - 1)) v := by
            simpa [ψ, mul_one] using (hasDerivAt_id v).rpow_const (p := -(2 * (s : ℝ)))
              (Or.inl (lt_of_lt_of_le hL0 hv.1).ne')
          rw [hd.deriv]; ring
      rw [h_eq]
      have hm1 : ∫ v in L..(1 / 8), 2 * (s : ℝ) * v ^ (-(2 * (s : ℝ)) - 1) * G v ≤
          ∫ v in L..(1 / 8), 2 * (s : ℝ) * C_b * v ^ (A - 2 * (s : ℝ)) := by
        refine intervalIntegral.integral_mono_on hL8
          ((continuousOn_const.mul (hpow_cont _)).mul hG_ac.continuousOn).intervalIntegrable
          (continuousOn_const.mul (hpow_cont _)).intervalIntegrable fun v hv ↦ ?_
        have hv_pos : 0 < v := lt_of_lt_of_le hL0 hv.1
        refine (mul_le_mul_of_nonneg_left (hG_bd v hv) (by positivity)).trans_eq ?_
        rw [show 2 * (s : ℝ) * v ^ (-(2 * (s : ℝ)) - 1) * (C_b * v ^ (A + 1)) =
            2 * (s : ℝ) * C_b * (v ^ (-(2 * (s : ℝ)) - 1) * v ^ (A + 1)) by ring,
          ← Real.rpow_add hv_pos]; congr 2; ring
      have hexact := integral_rpow_Icc_eighth_le (r := A - 2 * (s : ℝ)) hL0 hL8 (by linarith)
      rw [show A - 2 * (s : ℝ) + 1 = A + 1 - 2 * (s : ℝ) by ring,
        show -(A - 2 * (s : ℝ)) - 1 = 2 * (s : ℝ) - A - 1 by ring] at hexact
      rw [intervalIntegral.integral_const_mul] at hm1
      exact (hm1.trans (mul_le_mul_of_nonneg_left hexact (by positivity))).trans_eq (by ring)
    have h_tot : ∫ v in L..(1 / 8), v ^ (-(2 * (s : ℝ))) * |Real.sin ((w + v) / 2)| ^ A ≤
        (C_b * (1 + 2 * (s : ℝ) / (2 * (s : ℝ) - A - 1))) * L ^ (A + 1 - 2 * (s : ℝ)) := by
      rw [← h_lhs_ibp, hibp, show G L = 0 by simp [G], mul_zero, sub_zero, sub_eq_add_neg]
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h_tot (by positivity)).trans_eq (by ring))
  have hpart2 : ∫ v in (1 / 8)..Real.pi, F v ≤
      (4 * (8 * Real.pi) ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * I_sin := by
    have h1 : ∫ v in (1 / 8)..Real.pi, F v ≤
        (4 * (8 * Real.pi) ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
          ∫ v in (1 / 8)..Real.pi, |Real.sin ((w + v) / 2)| ^ A := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h8_pi (hint_prod (1 / 8) Real.pi)
        ((intervalIntegrable_abs_sin_rpow_shift hA w _ _).const_mul _) fun v hv ↦
          mul_le_mul_of_nonneg_right (fejerReal_pow_le_on_Icc_eighth (s := s) hm hv.1 hv.2)
            (Real.rpow_nonneg (abs_nonneg _) _)
    have hfull_w : ∫ v in (1 / 8)..Real.pi, |Real.sin ((w + v) / 2)| ^ A ≤ I_sin :=
      (periodic_subinterval_le_full
        (fun v ↦ by simpa [add_assoc] using periodic_abs_sin_rpow A (w + v))
        (fun v ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (intervalIntegrable_abs_sin_rpow_shift hA w) h8_pi (by linarith [Real.pi_pos])).trans_eq
        (by simpa [add_comm, I_sin] using
          periodic_integral_add_right' (periodic_abs_sin_rpow A) w)
    exact h1.trans (mul_le_mul_of_nonneg_left hfull_w (by positivity))
  have hL_scale : (m : ℝ) ^ (1 - 2 * (s : ℝ)) * L ^ (A + 1 - 2 * (s : ℝ)) ≤
      (32 : ℝ) ^ (2 * (s : ℝ) - 1) * (8 : ℝ) ^ (-A) * |Real.sin (u / 2)| ^ A := by
    simpa only [add_zero, sub_zero, neg_zero, Real.rpow_zero, mul_one] using
      scale_m_L_rpow_le (s := s) hm (r := 0) (A := A) (by linarith) hu
  have hm_tail : (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤ 4 ^ |A| * |Real.sin (u / 2)| ^ A :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)).trans
      (quarter_div_rpow_lower hm A hu (Real.abs_sin_le_one _))
  have hint_nn : 0 ≤ ∫ v in L..Real.pi, F v :=
    intervalIntegral.integral_nonneg (hL8.trans h8_pi) fun v _ ↦
      mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hm_comb : (m : ℝ) ^ (1 - (s : ℝ)) * (m : ℝ) ^ (-(s : ℝ)) =
      (m : ℝ) ^ (1 - 2 * (s : ℝ)) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
  have h_tot : fejerPowNormConst m s * ∫ v in L..Real.pi, F v ≤
      C_nc * (4 * Real.pi ^ 2) ^ s * (C_b * (1 + 2 * (s : ℝ) / (2 * (s : ℝ) - A - 1))) *
          ((m : ℝ) ^ (1 - 2 * (s : ℝ)) * L ^ (A + 1 - 2 * (s : ℝ))) +
        C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * I_sin * (m : ℝ) ^ (1 - 2 * (s : ℝ)) := by
    have hmul : fejerPowNormConst m s * ∫ v in L..Real.pi, F v ≤
        (C_nc * (m : ℝ) ^ (1 - (s : ℝ))) *
          ((4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
            (C_b * (1 + 2 * (s : ℝ) / (2 * (s : ℝ) - A - 1))) * L ^ (A + 1 - 2 * (s : ℝ)) +
          (4 * (8 * Real.pi) ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * I_sin) := by
      refine mul_le_mul (fejerPowNormConst_le (n := m) (s := s) hm) ?_ hint_nn (by positivity)
      rw [hsp_r]; exact add_le_add hpart1 hpart2
    exact hmul.trans_eq (by rw [← hm_comb]; ring)
  have h2 : C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * I_sin * (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤
      C_nc * (4 * (8 * Real.pi) ^ 2) ^ s * (I_sin + 1) * (4 ^ |A| * |Real.sin (u / 2)| ^ A) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)).trans (mul_le_mul_of_nonneg_left hm_tail (by positivity))
  exact h_tot.trans ((add_le_add (mul_le_mul_of_nonneg_left hL_scale (by positivity)) h2).trans_eq
    (by dsimp only [C_tail]; ring))

/-- Weighted `|sin ((u + v) / 2)|^A` Fejér-power convolution bound for all `-1 < A` and
`max 0 A + 2 ≤ 2 * s`. -/
theorem fejerReal_conv_sin_rpow_le {A : ℝ} (hA : -1 < A) {s : ℕ} (hs : 2 ≤ s)
    (hAs : max 0 A + 2 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      fejerPowNormConst m s *
        ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin ((u + v) / 2)| ^ A ≤
        C * |Real.sin (u / 2)| ^ A := by
  obtain ⟨C_tail, hC_tail_pos, h_right_bd⟩ := fejerReal_tail_sin_rpow_le hA hs hAs
  refine ⟨2 ^ |A| + 2 * C_tail, by positivity, fun {m} hm {u} hu ↦ ?_⟩
  have hsin_u_pos : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (by positivity) hu
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  let F : ℝ → ℝ := fun v ↦ fejerReal m v ^ s * |Real.sin ((u + v) / 2)| ^ A
  have hint_prod := intervalIntegrable_fejerReal_pow_mul_sin_shift hA m s u
  set L : ℝ := (1 / 8) * |Real.sin (u / 2)|
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL8 : L ≤ 1 / 8 := by dsimp only [L]; linarith [Real.abs_sin_le_one (u / 2)]
  have h_mid_bd : fejerPowNormConst m s * ∫ v in (-L)..L, F v ≤
      2 ^ |A| * |Real.sin (u / 2)| ^ A := by
    have hmono := intervalIntegral.integral_mono_on (by linarith) (hint_prod (-L) L)
      ((hKs_cont.intervalIntegrable (-L) L).mul_const _) fun v hv ↦
        mul_le_mul_of_nonneg_left (abs_sin_rpow_ball_pt hsin_u_pos
          (by rw [add_sub_cancel_left]; exact abs_le.mpr hv))
          (pow_nonneg (fejerReal_nonneg m v) _)
    have hsub_full :
        ∫ v in (-L)..L, fejerReal m v ^ s ≤ ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s :=
      intervalIntegral.integral_mono_interval (by linarith [Real.pi_gt_three]) (by linarith)
        (by linarith [Real.pi_gt_three])
        (Eventually.of_forall fun v ↦ pow_nonneg (fejerReal_nonneg m v) _)
        (hKs_cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const] at hmono
    have hnc_nn := (fejerPowNormConst_pos (n := m) (s := s) hm).le
    have h1 := (mul_le_mul_of_nonneg_left hmono hnc_nn).trans_eq (mul_assoc _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_full hnc_nn)
      (by positivity : 0 ≤ 2 ^ |A| * |Real.sin (u / 2)| ^ A)
    exact (h1.trans h2).trans_eq
      (by rw [fejerPowNormConst_mul_integral_fejerReal_pow hm, one_mul])
  have h_left_bd : fejerPowNormConst m s * ∫ v in (-Real.pi)..(-L), F v ≤
      C_tail * |Real.sin (u / 2)| ^ A := by
    have heq : ∫ v in (-Real.pi)..(-L), F v =
        ∫ v in L..Real.pi, fejerReal m v ^ s * |Real.sin ((-u + v) / 2)| ^ A := by
      rw [← intervalIntegral.integral_comp_neg (a := L) (b := Real.pi) F]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [F, fejerReal_neg]
      rw [show (u + -v) / 2 = -((-u + v) / 2) by ring, Real.sin_neg, abs_neg]
    rw [heq]; exact h_right_bd hm hu (by rw [neg_div, Real.sin_neg, abs_neg])
  have hsp_all := split_interval_three'
    (hint_prod (-Real.pi) (-L)) (hint_prod (-L) L) (hint_prod L Real.pi)
  change fejerPowNormConst m s * ∫ v in (-Real.pi)..Real.pi, F v ≤ _
  rw [hsp_all, mul_add, mul_add]
  exact (add_le_add (add_le_add h_left_bd h_mid_bd) (h_right_bd hm hu rfl)).trans_eq (by ring)

/-- Concrete non-degenerate witness: for `m = 1, s = 1`, `fejerReal 1 v = 1`,
`fejerPowNormConst 1 1 = (2 * Real.pi)⁻¹`, and `fejerConv 1 1 Real.cos θ = 0`. -/
theorem fejerConv_one_cos (θ : ℝ) :
    fejerReal 1 θ = 1 ∧ fejerPowNormConst 1 1 = (2 * Real.pi)⁻¹ ∧
      fejerConv 1 1 Real.cos θ = 0 := by
  have h1 : ∀ v : ℝ, fejerReal 1 v = 1 := fun v ↦ by
    rw [fejerReal_eq_sum]; simp [show Finset.Ioo (-1 : ℤ) 1 = ({0} : Finset ℤ) by decide]
  refine ⟨h1 θ, ?_, ?_⟩
  · rw [fejerPowNormConst_apply]
    simp_rw [h1, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  · simp only [fejerConv_apply, h1, one_pow, one_mul]
    rw [integral_cos]; simp

end Polynomial
end
