module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Weighted Logarithmic Integrals and Landau–Page Real-Zero Uniqueness

This module establishes:
1. The weighted offset logarithmic integral `Real.logIntegralPow`, its integration-by-parts
   antiderivative identity `Real.logIntegralPow_eq_div_log_sub_add`, uniform error bound on
   `[3 / 4, 1]`, and `O(x ^ β / log x ^ 2)` remainder estimate (including the `β = 1`
   specialization `Real.logIntegral_sub_div_log_isBigO`).
2. Simplicity and uniqueness of a Landau–Page real zero `β ∈ [1 - c₀ / (log q + 2), 1)` among
   all nonprincipal Dirichlet `L`-functions modulo `q`
   (`MeasureTheory.PolynomialSiegelWalfisz.exists_landauPage_real_zero_uniqueness`), together with
   contour-shifting and logarithmic-derivative estimates around a simple real zero.

## Main declarations

- `Real.logIntegralPow`, `Real.logIntegralPow_def`, `Real.logIntegralPow_two`,
  `Real.logIntegralPow_one_eq_logIntegral`, `Real.logIntegralPow_nonneg`,
  `Real.hasDerivAt_rpow_div_log`, `Real.logIntegralPow_eq_div_log_sub_add`,
  `Real.abs_logIntegralPow_sub_div_le_of_mem_Icc`, `Real.logIntegralPow_sub_div_log_isBigO`,
  `Real.logIntegral_sub_div_log_isBigO`, `Real.logIntegralPow_three_fourths_four_pos`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_landauPage_real_zero_uniqueness`,
  `MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_real`,
  `MeasureTheory.PolynomialSiegelWalfisz.perron_rect_shift_error_real`,
  `MeasureTheory.PolynomialSiegelWalfisz.logDeriv_LFunction_bound_of_at_most_one_real_zero`,
  `MeasureTheory.PolynomialSiegelWalfisz.differentiableOn_landauPage_residue`,
  `MeasureTheory.PolynomialSiegelWalfisz.psiTwist_zeroFree_rect_diff`: simplicity and uniqueness of
  any Landau–Page real zero modulo `q`, contour-shifting, and `L'/L` bounds.

## References

* JinHua Fei, *Hardy-Littlewood Conjecture and Exceptional real Zero*, arXiv:1407.7289 (2014)
  (source licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped ComplexConjugate LSeries.notation

/-! ### Part 1: Weighted Logarithmic Integral `Real.logIntegralPow` -/

namespace Real

/-- The weighted offset logarithmic integral
$\mathrm{Li}_\beta(x) = \int_2^x t^{\beta - 1} (\log t)^{-1}\,dt$. -/
@[expose] noncomputable def logIntegralPow (β x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, t ^ (β - 1) * (Real.log t)⁻¹

/-- Definitional equation of `Real.logIntegralPow`. -/
theorem logIntegralPow_def (β x : ℝ) :
    logIntegralPow β x = ∫ t in (2 : ℝ)..x, t ^ (β - 1) * (Real.log t)⁻¹ := rfl

/-- At `x = 2`, `Real.logIntegralPow β 2` vanishes. -/
@[simp]
theorem logIntegralPow_two (β : ℝ) : logIntegralPow β 2 = 0 := by
  rw [logIntegralPow_def, intervalIntegral.integral_same]

/-- At `β = 1`, `Real.logIntegralPow 1 x` reduces to `TauCeti.Real.logIntegral x`. -/
@[simp]
theorem logIntegralPow_one_eq_logIntegral (x : ℝ) :
    logIntegralPow 1 x = TauCeti.Real.logIntegral x := by
  rw [logIntegralPow_def, TauCeti.Real.logIntegral_def]
  simp

/-- For `2 ≤ x`, `Real.logIntegralPow β x` is nonnegative. -/
theorem logIntegralPow_nonneg (β : ℝ) {x : ℝ} (hx : 2 ≤ x) : 0 ≤ logIntegralPow β x := by
  rw [logIntegralPow_def]
  refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
  have ht_pos : 0 < t := by linarith [ht.1]
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
  positivity

private lemma intervalIntegrable_rpow_mul_inv_log {γ x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (γ - 1) * (Real.log t)⁻¹) volume 2 x := by
  have hmin : (1 : ℝ) < min 2 x := lt_min one_lt_two hx
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht1 : 1 < t := hmin.trans_le ht.1
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).mul
    ((Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos ht1).ne'))

private lemma intervalIntegrable_rpow_div_log_sq {γ x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (γ - 1) / Real.log t ^ 2) volume 2 x := by
  have hmin : (1 : ℝ) < min 2 x := lt_min one_lt_two hx
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht1 : 1 < t := hmin.trans_le ht.1
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).div
    ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero 2 (Real.log_pos ht1).ne'))

/-- Derivative of `t ↦ t ^ β / (β * Real.log t)` on `(1, ∞)` for `β ≠ 0`. -/
theorem hasDerivAt_rpow_div_log {β t : ℝ} (hβ : β ≠ 0) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ β / (β * Real.log u))
      (t ^ (β - 1) * (Real.log t)⁻¹ - β⁻¹ * (t ^ (β - 1) / Real.log t ^ 2)) t := by
  have ht_pos : 0 < t := by linarith
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ β) (β * t ^ (β - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
  have hd_den : HasDerivAt (fun u : ℝ ↦ β * Real.log u) (β * t⁻¹) t :=
    (Real.hasDerivAt_log ht_pos.ne').const_mul β
  refine (hd_num.div hd_den (mul_ne_zero hβ hlog_ne)).congr_deriv ?_
  have hpow : t ^ (β - 1) * t = t ^ β := by
    rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
  field_simp [hβ, hlog_ne, ht_pos.ne']
  calc β * t ^ (β - 1) * Real.log t * t - t ^ β
      = (t ^ (β - 1) * t) * (β * Real.log t) - t ^ β := by ring
    _ = t ^ β * (β * Real.log t) - t ^ β := by rw [hpow]
    _ = (t ^ (β - 1) * t) * (β * Real.log t) - (t ^ (β - 1) * t) := by rw [hpow]
    _ = t ^ (β - 1) * t * (β * Real.log t - 1) := by ring

/-- Integration-by-parts identity for `Real.logIntegralPow` (`β ≠ 0`, `1 < x`):
`logIntegralPow β x = x ^ β / (β * Real.log x) - 2 ^ β / (β * Real.log 2) +
  β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2`. -/
theorem logIntegralPow_eq_div_log_sub_add {β x : ℝ} (hβ : β ≠ 0) (hx : 1 < x) :
    logIntegralPow β x =
      x ^ β / (β * Real.log x) - 2 ^ β / (β * Real.log 2) +
        β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2 := by
  have hmin : (1 : ℝ) < min 2 x := lt_min one_lt_two hx
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ β / (β * Real.log u))
        (t ^ (β - 1) * (Real.log t)⁻¹ - β⁻¹ * (t ^ (β - 1) / Real.log t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_rpow_div_log hβ (hmin.trans_le ht.1)
  have hint := (intervalIntegrable_rpow_mul_inv_log (γ := β) hx).sub
    ((intervalIntegrable_rpow_div_log_sq (γ := β) hx).const_mul β⁻¹)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_sub (intervalIntegrable_rpow_mul_inv_log (γ := β) hx)
    ((intervalIntegrable_rpow_div_log_sq (γ := β) hx).const_mul β⁻¹),
    intervalIntegral.integral_const_mul, ← logIntegralPow_def] at hftc
  linarith

private lemma integral_rpow_sub_one_le {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (β - 1) ≤ β⁻¹ * b ^ β := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    exact Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ ↦ β⁻¹ * u ^ β) (t ^ (β - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    refine ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).const_mul β⁻¹).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnn : 0 ≤ β⁻¹ * a ^ β := mul_nonneg (inv_nonneg.mpr hβ.le) (Real.rpow_nonneg ha.le β)
  linarith

private lemma integral_rpow_div_log_sq_le {β a b : ℝ} (hβ : 0 < β) (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (β - 1) / Real.log t ^ 2 ≤ (Real.log a ^ 2 * β)⁻¹ * b ^ β := by
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos ha
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1) / Real.log t ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).div
      ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero 2 (Real.log_pos ht1).ne')
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (Real.log a ^ 2)⁻¹ * t ^ (β - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1])))
  have hmono : ∫ t in a..b, t ^ (β - 1) / Real.log t ^ 2 ≤
      ∫ t in a..b, (Real.log a ^ 2)⁻¹ * t ^ (β - 1) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun t ht ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.1]) _)
    exact inv_anti₀ (pow_pos hloga_pos 2)
      (pow_le_pow_left₀ hloga_pos.le (Real.log_le_log ha_pos ht.1) 2)
  rw [intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans ?_
  calc (Real.log a ^ 2)⁻¹ * ∫ t in a..b, t ^ (β - 1)
      ≤ (Real.log a ^ 2)⁻¹ * (β⁻¹ * b ^ β) :=
        mul_le_mul_of_nonneg_left (integral_rpow_sub_one_le hβ ha_pos hab) (by positivity)
    _ = (Real.log a ^ 2 * β)⁻¹ * b ^ β := by rw [mul_inv, mul_assoc]

private lemma beta_inv_integral_rpow_div_log_sq_le {β a b : ℝ}
    (hβ : 0 < β) (ha : 1 < a) (hab : a ≤ b) :
    β⁻¹ * ∫ t in a..b, t ^ (β - 1) / Real.log t ^ 2 ≤ (Real.log a ^ 2 * β ^ 2)⁻¹ * b ^ β := by
  calc β⁻¹ * ∫ t in a..b, t ^ (β - 1) / Real.log t ^ 2
      ≤ β⁻¹ * ((Real.log a ^ 2 * β)⁻¹ * b ^ β) :=
        mul_le_mul_of_nonneg_left (integral_rpow_div_log_sq_le hβ ha hab) (inv_nonneg.mpr hβ.le)
    _ = (Real.log a ^ 2 * β ^ 2)⁻¹ * b ^ β := by ring

/-- Explicit uniform remainder estimate for `Real.logIntegralPow β x` on `β ∈ [3 / 4, 1]` and
`4 ≤ x`: `|logIntegralPow β x - x ^ β / (β * log x)| ≤ 100 * (x ^ β / log x ^ 2)`. -/
theorem abs_logIntegralPow_sub_div_le_of_mem_Icc {β x : ℝ}
    (hβ0 : 3 / 4 ≤ β) (hβ1 : β ≤ 1) (hx : 4 ≤ x) :
    |logIntegralPow β x - x ^ β / (β * Real.log x)| ≤ 100 * (x ^ β / Real.log x ^ 2) := by
  have hβ_pos : 0 < β := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_lo : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hβ_inv : β⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hβ_pos (by norm_num)]; linarith
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (Real.log_pos one_lt_two) (by norm_num)]; linarith
  have hcoef4 : (Real.log 2 ^ 2 * β ^ 2)⁻¹ ≤ 4 := by
    have h1 : (Real.log 2 ^ 2)⁻¹ ≤ 9 / 4 := by
      rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hlog2_inv 2).trans_eq (by norm_num)
    have h2 : (β ^ 2)⁻¹ ≤ 16 / 9 := by
      rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hβ_inv 2).trans_eq (by norm_num)
    rw [mul_inv]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by norm_num)
  let A : ℝ := 2 ^ β / (β * Real.log 2)
  let I : ℝ := β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2
  have hA_le : A ≤ 4 := by
    have h2β : (2 : ℝ) ^ β ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2)
    have hden : (1 / 2 : ℝ) ≤ β * Real.log 2 := by nlinarith
    exact (div_le_div₀ (by norm_num) h2β (by norm_num) hden).trans_eq (by norm_num)
  have hA_nn : 0 ≤ A := by positivity
  have hI_nn : 0 ≤ I := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      positivity)
  have hid : logIntegralPow β x - x ^ β / (β * Real.log x) = -A + I := by
    rw [logIntegralPow_eq_div_log_sub_add hβ_pos.ne' (by linarith)]; dsimp only [A, I]; ring
  rw [hid]
  by_cases hx16 : x ≤ 16
  · have hI_le : I ≤ 4 * x ^ β :=
      (beta_inv_integral_rpow_div_log_sq_le hβ_pos one_lt_two (by linarith : (2 : ℝ) ≤ x)).trans
        (mul_le_mul_of_nonneg_right hcoef4 (Real.rpow_nonneg hx_pos.le β))
    have h1x : (1 : ℝ) ≤ x ^ β := Real.one_le_rpow (by linarith) hβ_pos.le
    have h4x : (4 : ℝ) ≤ 4 * x ^ β := by linarith
    have habs_le : |-A + I| ≤ 4 * x ^ β := by rw [abs_le]; constructor <;> linarith
    have hlogx_le : Real.log x ≤ 4 := by
      have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log hx_pos (by linarith)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlogx_sq : Real.log x ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ hlogx_pos.le hlogx_le 2).trans_eq (by norm_num)
    have hx_div : x ^ β ≤ 16 * (x ^ β / Real.log x ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogx_pos 2)]
      nlinarith [Real.rpow_nonneg hx_pos.le β]
    nlinarith [show 0 ≤ x ^ β / Real.log x ^ 2 by positivity]
  · push Not at hx16
    let s : ℝ := x ^ (1 / 4 : ℝ)
    have hs2 : 2 ≤ s := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx16.le
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      linarith
    have hsx : s ≤ x := by
      simpa [s, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hsplit : (∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2) =
        (∫ t in (2 : ℝ)..s, t ^ (β - 1) / Real.log t ^ 2) +
          ∫ t in s..x, t ^ (β - 1) / Real.log t ^ 2 := by
      have hint := intervalIntegrable_rpow_div_log_sq (γ := β) (x := x) (by linarith)
      have hsub1 : Set.uIcc (2 : ℝ) s ⊆ Set.uIcc (2 : ℝ) x := by
        rw [Set.uIcc_of_le hs2, Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)]
        exact Set.Icc_subset_Icc_right hsx
      have hsub2 : Set.uIcc s x ⊆ Set.uIcc (2 : ℝ) x := by
        rw [Set.uIcc_of_le hsx, Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)]
        exact Set.Icc_subset_Icc_left hs2
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set hsub1) (hint.mono_set hsub2)).symm
    have hs_pow : s ^ β = x ^ (β / 4) := by
      dsimp only [s]; rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hI1 : β⁻¹ * ∫ t in (2 : ℝ)..s, t ^ (β - 1) / Real.log t ^ 2 ≤ 4 * x ^ (β / 4) := by
      rw [← hs_pow]
      exact (beta_inv_integral_rpow_div_log_sq_le hβ_pos one_lt_two hs2).trans
        (mul_le_mul_of_nonneg_right hcoef4 (Real.rpow_nonneg (by linarith) _))
    have hI2 : β⁻¹ * ∫ t in s..x, t ^ (β - 1) / Real.log t ^ 2 ≤
        (256 / 9) * (x ^ β / Real.log x ^ 2) := by
      have hlogs : (Real.log s ^ 2 * β ^ 2)⁻¹ = (16 * β⁻¹ ^ 2) / Real.log x ^ 2 := by
        dsimp only [s]; rw [Real.log_rpow hx_pos]; field_simp; norm_num
      have hβ2 : 16 * β⁻¹ ^ 2 ≤ 256 / 9 := by
        have h2 : β⁻¹ ^ 2 ≤ 16 / 9 :=
          (pow_le_pow_left₀ (by positivity) hβ_inv 2).trans_eq (by norm_num)
        linarith
      refine (beta_inv_integral_rpow_div_log_sq_le hβ_pos (by linarith : 1 < s) hsx).trans ?_
      rw [hlogs, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hβ2 (by positivity)
    have hlogx_sq : Real.log x ^ 2 ≤ (1024 / 81) * x ^ (3 * β / 4) := by
      have hexp := Real.add_one_le_exp ((9 / 32 : ℝ) * Real.log x)
      rw [mul_comm, ← Real.rpow_def_of_pos hx_pos] at hexp
      have hsq : Real.log x ^ 2 ≤ ((32 / 9 : ℝ) * x ^ (9 / 32 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogx_pos.le (by linarith) 2
      have hpow1 : ((32 / 9 : ℝ) * x ^ (9 / 32 : ℝ)) ^ 2 = (1024 / 81) * x ^ (9 / 16 : ℝ) := by
        rw [mul_pow, ← Real.rpow_two (x ^ (9 / 32 : ℝ)), ← Real.rpow_mul hx_pos.le]; norm_num
      have hpow2 : x ^ (9 / 16 : ℝ) ≤ x ^ (3 * β / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      nlinarith
    have hx4_le : x ^ (β / 4) ≤ (1024 / 81) * (x ^ β / Real.log x ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogx_pos 2)]
      calc x ^ (β / 4) * Real.log x ^ 2
          ≤ x ^ (β / 4) * ((1024 / 81) * x ^ (3 * β / 4)) :=
            mul_le_mul_of_nonneg_left hlogx_sq (Real.rpow_nonneg hx_pos.le _)
        _ = (1024 / 81) * (x ^ (β / 4) * x ^ (3 * β / 4)) := by ring
        _ = (1024 / 81) * x ^ β := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have h1_le : (1 : ℝ) ≤ x ^ (β / 4) := Real.one_le_rpow (by linarith) (by positivity)
    have h4_le : (4 : ℝ) ≤ 4 * x ^ (β / 4) := by linarith
    have hI_le : I ≤ (6400 / 81) * (x ^ β / Real.log x ^ 2) := by
      have h1 : I = (β⁻¹ * ∫ t in (2 : ℝ)..s, t ^ (β - 1) / Real.log t ^ 2) +
          β⁻¹ * ∫ t in s..x, t ^ (β - 1) / Real.log t ^ 2 := by dsimp only [I]; rw [hsplit, mul_add]
      linarith
    have hA_bound : A ≤ (4096 / 81) * (x ^ β / Real.log x ^ 2) := by linarith
    have hnn : 0 ≤ x ^ β / Real.log x ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith

/-- Asymptotic remainder estimate `logIntegralPow β x - x ^ β / (β * log x) = O(x ^ β / log x ^ 2)`
as `x → ∞` for every `β > 0`. -/
theorem logIntegralPow_sub_div_log_isBigO {β : ℝ} (hβ : 0 < β) :
    (fun x : ℝ ↦ logIntegralPow β x - x ^ β / (β * Real.log x)) =O[atTop]
      fun x : ℝ ↦ x ^ β / Real.log x ^ 2 := by
  have hlo : Real.log =o[atTop] fun x : ℝ ↦ x ^ (β / 4) :=
    isLittleO_log_rpow_atTop (div_pos hβ zero_lt_four)
  have hlo2 : (fun x : ℝ ↦ Real.log x ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (β / 2) := by
    refine (hlo.mul hlo).congr' (Eventually.of_forall fun x ↦ (sq (Real.log x)).symm) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ (β / 4) * x ^ (β / 4) = x ^ (β / 2)
    rw [← Real.rpow_add hx]; congr 1; ring
  let C : ℝ := 2 ^ β / (β * Real.log 2) + (Real.log 2 ^ 2 * β ^ 2)⁻¹ + 4 / β ^ 2
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlo2.bound zero_lt_one] with x hx4 hlog_bd
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt2 : 2 ≤ Real.sqrt x := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hx4
  have hsqrtx : Real.sqrt x ≤ x := by rw [Real.sqrt_le_self_iff]; exact Or.inr (by linarith)
  have hsplit : (∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..Real.sqrt x, t ^ (β - 1) / Real.log t ^ 2) +
        ∫ t in Real.sqrt x..x, t ^ (β - 1) / Real.log t ^ 2 := by
    have hint := intervalIntegrable_rpow_div_log_sq (γ := β) (x := x) (by linarith)
    have hsub1 : Set.uIcc (2 : ℝ) (Real.sqrt x) ⊆ Set.uIcc (2 : ℝ) x := by
      rw [Set.uIcc_of_le hsqrt2, Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)]
      exact Set.Icc_subset_Icc_right hsqrtx
    have hsub2 : Set.uIcc (Real.sqrt x) x ⊆ Set.uIcc (2 : ℝ) x := by
      rw [Set.uIcc_of_le hsqrtx, Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)]
      exact Set.Icc_subset_Icc_left hsqrt2
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)).symm
  have hsqrt_pow : (Real.sqrt x) ^ β = x ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hI1 : β⁻¹ * ∫ t in (2 : ℝ)..Real.sqrt x, t ^ (β - 1) / Real.log t ^ 2 ≤
      (Real.log 2 ^ 2 * β ^ 2)⁻¹ * x ^ (β / 2) := by
    rw [← hsqrt_pow]; exact beta_inv_integral_rpow_div_log_sq_le hβ one_lt_two hsqrt2
  have hI2 : β⁻¹ * ∫ t in Real.sqrt x..x, t ^ (β - 1) / Real.log t ^ 2 ≤
      (4 / β ^ 2) * (x ^ β / Real.log x ^ 2) := by
    have hlog_sq : (Real.log (Real.sqrt x) ^ 2 * β ^ 2)⁻¹ = (4 / β ^ 2) / Real.log x ^ 2 := by
      rw [Real.log_sqrt hx_pos.le]; field_simp; norm_num
    refine (beta_inv_integral_rpow_div_log_sq_le hβ (by linarith : 1 < Real.sqrt x) hsqrtx).trans ?_
    rw [hlog_sq, div_mul_eq_mul_div, mul_div_assoc]
  have hlog_sq_le : Real.log x ^ 2 ≤ x ^ (β / 2) := by
    simpa [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] using hlog_bd
  have h1_le_x : (1 : ℝ) ≤ x ^ (β / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hpow_split : x ^ (β / 2) * x ^ (β / 2) = x ^ β := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have h_half_le : x ^ (β / 2) ≤ x ^ β / Real.log x ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogx_pos 2)]
    exact (mul_le_mul_of_nonneg_left hlog_sq_le (Real.rpow_nonneg hx_pos.le _)).trans_eq hpow_split
  have h1_le_div : 1 ≤ x ^ β / Real.log x ^ 2 := h1_le_x.trans h_half_le
  have hsp : β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2 =
      (β⁻¹ * ∫ t in (2 : ℝ)..Real.sqrt x, t ^ (β - 1) / Real.log t ^ 2) +
        β⁻¹ * ∫ t in Real.sqrt x..x, t ^ (β - 1) / Real.log t ^ 2 := by
    rw [hsplit, mul_add]
  have hid : logIntegralPow β x - x ^ β / (β * Real.log x) =
      -(2 ^ β / (β * Real.log 2)) +
        ((β⁻¹ * ∫ t in (2 : ℝ)..Real.sqrt x, t ^ (β - 1) / Real.log t ^ 2) +
          β⁻¹ * ∫ t in Real.sqrt x..x, t ^ (β - 1) / Real.log t ^ 2) := by
    rw [logIntegralPow_eq_div_log_sub_add hβ.ne' (by linarith), hsp]; ring
  have hI_nn : 0 ≤ β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hβ.le) (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      positivity)
  have hA_nn : 0 ≤ 2 ^ β / (β * Real.log 2) :=
    div_nonneg (Real.rpow_nonneg zero_le_two β) (mul_nonneg hβ.le (Real.log_nonneg one_le_two))
  have hI_bound : β⁻¹ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t ^ 2 ≤
      ((Real.log 2 ^ 2 * β ^ 2)⁻¹ + 4 / β ^ 2) * (x ^ β / Real.log x ^ 2) := by
    rw [hsp]
    calc (β⁻¹ * ∫ t in (2 : ℝ)..Real.sqrt x, t ^ (β - 1) / Real.log t ^ 2) +
          β⁻¹ * ∫ t in Real.sqrt x..x, t ^ (β - 1) / Real.log t ^ 2
        ≤ (Real.log 2 ^ 2 * β ^ 2)⁻¹ * x ^ (β / 2) + (4 / β ^ 2) * (x ^ β / Real.log x ^ 2) :=
          add_le_add hI1 hI2
      _ ≤ (Real.log 2 ^ 2 * β ^ 2)⁻¹ * (x ^ β / Real.log x ^ 2) +
            (4 / β ^ 2) * (x ^ β / Real.log x ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left h_half_le (by positivity : 0 ≤ (Real.log 2 ^ 2 * β ^ 2)⁻¹))
            le_rfl
      _ = ((Real.log 2 ^ 2 * β ^ 2)⁻¹ + 4 / β ^ 2) * (x ^ β / Real.log x ^ 2) := by ring
  have hA_bound : 2 ^ β / (β * Real.log 2) ≤
      (2 ^ β / (β * Real.log 2)) * (x ^ β / Real.log x ^ 2) :=
    le_mul_of_one_le_right hA_nn h1_le_div
  have hC_bound : C * (x ^ β / Real.log x ^ 2) =
      (2 ^ β / (β * Real.log 2)) * (x ^ β / Real.log x ^ 2) +
        ((Real.log 2 ^ 2 * β ^ 2)⁻¹ + 4 / β ^ 2) * (x ^ β / Real.log x ^ 2) := by
    dsimp only [C]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [logIntegralPow_eq_div_log_sub_add hβ.ne' (by linarith)]
  rw [abs_le]; constructor <;> linarith

/-- Explicit positivity check on the canonical benchmark `β = 3 / 4`, `x = 4`:
`0 < logIntegralPow (3 / 4) 4`. -/
theorem logIntegralPow_three_fourths_four_pos : 0 < logIntegralPow (3 / 4) 4 := by
  rw [logIntegralPow_def]
  refine intervalIntegral.integral_pos (by norm_num : (2 : ℝ) < 4)
    (fun t ht ↦ ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).mul
      ((Real.continuousAt_log (by linarith [ht.1])).inv₀
        (Real.log_pos (by linarith [ht.1])).ne')).continuousWithinAt)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
      (inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1]))))
    ⟨3, ⟨by norm_num, by norm_num⟩,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (inv_pos.mpr (Real.log_pos (by norm_num)))⟩

/-- Asymptotic remainder estimate `TauCeti.Real.logIntegral x - x / log x = O(x / log x ^ 2)` as
`x → ∞`, obtained as the `β = 1` specialization of `Real.logIntegralPow_sub_div_log_isBigO`. -/
theorem logIntegral_sub_div_log_isBigO :
    (fun x : ℝ ↦ TauCeti.Real.logIntegral x - x / Real.log x) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ 2 := by
  simpa [logIntegralPow_one_eq_logIntegral] using
    logIntegralPow_sub_div_log_isBigO zero_lt_one

end Real

/-! ### Part 2: Landau–Page Real-Zero Simplicity, Uniqueness, and Contour Estimates -/

namespace MeasureTheory.PolynomialSiegelWalfisz

private lemma contradiction_of_quad_linear {α β γ K lg : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hK1 : 1 ≤ K) (hlg1 : 1 ≤ lg)
    (hK_big : (β + γ) / α < K)
    (hquad : 0 ≤ -α * (K ^ 2 * lg) + β * lg + γ * K) : False := by
  have hK_pos : 0 < K := by linarith
  have h1 : (β + γ) * K < α * K ^ 2 := by
    have hlt := (div_lt_iff₀ hα).mp hK_big
    nlinarith
  have h2 : β * lg + γ * K ≤ (β + γ) * K * lg := by
    have hβ_le : β * lg ≤ β * K * lg := by
      have : β ≤ β * K := le_mul_of_one_le_right hβ hK1
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hγ_le : γ * K ≤ γ * K * lg := le_mul_of_one_le_right (mul_nonneg hγ hK_pos.le) hlg1
    linarith
  have h3 : (β + γ) * K * lg < α * K ^ 2 * lg :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  linarith

private lemma quad_pair_neg_re_logDeriv_nonneg {q : ℕ} [NeZero q]
    {χ₁ χ₂ : DirichletCharacter ℂ q} (h1 : χ₁.IsQuadratic) (h2 : χ₂.IsQuadratic)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv riemannZeta (σ : ℂ)).re +
      (-logDeriv χ₁.LFunction (σ : ℂ)).re +
      (-logDeriv χ₂.LFunction (σ : ℂ)).re +
      (-logDeriv (χ₁ * χ₂).LFunction (σ : ℂ)).re := by
  have hre1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hsζ : -logDeriv riemannZeta (σ : ℂ) =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt hre1
  have hs1 : -logDeriv χ₁.LFunction (σ : ℂ) =
      LSeries (↗χ₁ * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) := by
    rw [χ₁.logDeriv_LFunction_eq_neg_LSeries hre1, neg_neg]
  have hs2 : -logDeriv χ₂.LFunction (σ : ℂ) =
      LSeries (↗χ₂ * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) := by
    rw [χ₂.logDeriv_LFunction_eq_neg_LSeries hre1, neg_neg]
  have hs12 : -logDeriv (χ₁ * χ₂).LFunction (σ : ℂ) =
      LSeries (↗(χ₁ * χ₂) * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) := by
    rw [(χ₁ * χ₂).logDeriv_LFunction_eq_neg_LSeries hre1, neg_neg]
  rw [hsζ, hs1, hs2, hs12]
  have hsumζ := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1).hasSum
  have hsum1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hre1).hasSum
  have hsum2 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hre1).hasSum
  have hsum12 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hre1).hasSum
  have hsum_all := ((hsumζ.add hsum1).add hsum2).add hsum12
  have hre_sum := Complex.hasSum_re hsum_all
  simp only [Complex.add_re] at hre_sum
  refine hre_sum.nonneg fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpow : ((n : ℂ) ^ (-(σ : ℂ))) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg]
    have hprod_nn : 0 ≤ 1 + (χ₁ n).re + (χ₂ n).re + (χ₁ n * χ₂ n).re := by
      rcases h1 n with c1 | c1 | c1 <;> rcases h2 n with c2 | c2 | c2 <;>
        simp [c1, c2]; norm_num
    simp only [LSeries.term_of_ne_zero hn.ne', Pi.mul_apply, MulChar.mul_apply]
    have hterm_eq : ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ) +
        χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ) +
        χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ) +
        (χ₁ n * χ₂ n) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
        (1 + (χ₁ n).re + (χ₂ n).re + (χ₁ n * χ₂ n).re) *
          (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
      have hdiv : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.cpow_neg, hpow]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hdiv]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re, hterm_eq]
    exact mul_nonneg hprod_nn (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))

private lemma neg_re_logDeriv_LFunction_le_sub_sum_divisor {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
      100 * Real.log (12 * (q : ℝ) / η) -
        ∑ ρ ∈ T, (MeromorphicOn.divisor χ.LFunction
          (closedBall ((1 + η : ℝ) : ℂ) (1 / 4)) ρ : ℝ) *
          ((((1 + η : ℝ) : ℂ) - ρ)⁻¹).re := by
  classical
  let s₀ : ℂ := ((1 + η : ℝ) : ℂ)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = 0 := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
    have hbd := norm_inv_LFunction_le χ hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd
    have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
    rw [div_eq_mul_inv]; linarith
  let M : ℝ := Real.log (12 * (q : ℝ) / η)
  have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div hη0]; nlinarith)
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ (1 / 2)) :=
    fun z _ ↦ (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro z hz
    have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
    have hz_re_hi : z.re ≤ 2 := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
    have hz_im : |z.im| ≤ 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_im, hs₀_im, sub_zero] at this; exact this
    have hzn : ‖z‖ ≤ 3 :=
      (Complex.norm_le_abs_re_add_abs_im z).trans
        (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hL_le : ‖χ.LFunction z‖ ≤ 6 * (q : ℝ) := by
      refine (χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < z.re)).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < z.re)]
      have hqzn : (q : ℝ) * ‖z‖ ≤ 3 * (q : ℝ) := by nlinarith
      nlinarith
    rw [Real.exp_log (by positivity)]
    have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
    rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
    exact (mul_le_mul hL_le hinv_s₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let R : ℝ := 1 / 2
  let D := MeromorphicOn.divisor χ.LFunction (closedBall s₀ (R / 2))
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (R / 2))
  let S : Finset ℂ := hD_fin.toFinset
  have hf_half : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ (R / 2)) :=
    hf.mono (closedBall_subset_closedBall (by norm_num))
  have h1 := landau_logDeriv_bound (by norm_num : (0 : ℝ) < R) hM_pos hf hs₀_ne hbd s₀
    (mem_closedBall_self (by positivity)) hs₀_ne
  have hre_bound : -((logDeriv χ.LFunction s₀ - ∑ᶠ ρ, (D ρ : ℂ) / (s₀ - ρ)).re) ≤ 100 * M :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (h1.trans_eq (by dsimp only [R]; ring)))
  have hfinsum_eq : ∑ᶠ ρ, (D ρ : ℂ) / (s₀ - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (s₀ - ρ) := by
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ ?_
    rw [Function.mem_support] at hρ
    exact (Set.Finite.mem_toFinset hD_fin).mpr fun h0 ↦ hρ (by simp [h0])
  rw [hfinsum_eq, Complex.sub_re, Complex.re_sum] at hre_bound
  have hterm_eq : ∀ ρ : ℂ, ((D ρ : ℂ) / (s₀ - ρ)).re = (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re := fun ρ ↦ by
    rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
  have hterm_nn : ∀ ρ ∈ S, 0 ≤ ((D ρ : ℂ) / (s₀ - ρ)).re := by
    intro ρ hρS
    have hρB : ρ ∈ closedBall s₀ (R / 2) :=
      D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρS)
    have hDpos : 0 < D ρ :=
      lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_half ρ)
        (Ne.symm ((Set.Finite.mem_toFinset hD_fin).mp hρS))
    have hρ0 : χ.LFunction ρ = 0 := by
      by_contra hne
      have h0 : D ρ = 0 := by
        rw [hf_half.meromorphicOn.divisor_apply hρB,
          (hf_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]
        rfl
      exact hDpos.ne' h0
    have hρ_le : ρ.re ≤ s₀.re := by
      by_contra hgt; push Not at hgt
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (hs₀_gt1.trans hgt).le hρ0
    rw [hterm_eq, Complex.inv_re, Complex.sub_re]
    exact mul_nonneg (by exact_mod_cast hDpos.le)
      (div_nonneg (sub_nonneg.mpr hρ_le) (Complex.normSq_nonneg _))
  have hsum_le : ∑ ρ ∈ T, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re ≤
      ∑ ρ ∈ S, ((D ρ : ℂ) / (s₀ - ρ)).re := by
    calc
      ∑ ρ ∈ T, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re
        = ∑ ρ ∈ T, ((D ρ : ℂ) / (s₀ - ρ)).re := Finset.sum_congr rfl fun ρ _ ↦ (hterm_eq ρ).symm
      _ = ∑ ρ ∈ T.filter (· ∈ S), ((D ρ : ℂ) / (s₀ - ρ)).re :=
          (Finset.sum_filter_of_ne fun ρ _ hne ↦
            (Set.Finite.mem_toFinset hD_fin).mpr fun hD0 ↦ hne (by simp [hD0])).symm
      _ ≤ ∑ ρ ∈ S, ((D ρ : ℂ) / (s₀ - ρ)).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
            fun ρ hρS _ ↦ hterm_nn ρ hρS
  have hR_eq : R / 2 = 1 / 4 := by dsimp only [R]; norm_num
  dsimp only [D] at hre_bound hsum_le
  rw [hR_eq] at hre_bound hsum_le
  change -(logDeriv χ.LFunction s₀).re ≤
    100 * M - ∑ ρ ∈ T, (MeromorphicOn.divisor χ.LFunction
      (closedBall s₀ (1 / 4)) ρ : ℝ) * ((s₀ - ρ)⁻¹).re
  linarith only [hre_bound, hsum_le]

private lemma quad_of_landauPage_zero {c₀ c_vp : ℝ} (hc_vp_pos : 0 < c_vp)
    (hc₀_vp : c₀ ≤ c_vp / 2)
    (hc_vp : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - c_vp / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
        (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β : ℝ} (hβ_lo : 1 - c₀ / (Real.log q + 2) ≤ β) (hLβ : χ.LFunction (β : ℂ) = 0) :
    χ.IsQuadratic := by
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg h1q
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
  have hlog_bd : Real.log ((q : ℝ) * (|(β : ℂ).im| + 3)) + 2 ≤ 2 * (Real.log q + 2) := by
    rw [Complex.ofReal_im, abs_zero, zero_add, Real.log_mul hq_pos.ne' (by norm_num)]
    linarith
  have hstep : c₀ / (Real.log q + 2) ≤
      c_vp / (Real.log ((q : ℝ) * (|(β : ℂ).im| + 3)) + 2) := by
    have h1 : c₀ / (Real.log q + 2) ≤ c_vp / (2 * (Real.log q + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : c_vp / (2 * (Real.log q + 2)) ≤
        c_vp / (Real.log ((q : ℝ) * (|(β : ℂ).im| + 3)) + 2) :=
      div_le_div_of_nonneg_left hc_vp_pos.le
        (by positivity [Real.log_nonneg (by nlinarith [abs_nonneg (β : ℂ).im] :
          1 ≤ (q : ℝ) * (|(β : ℂ).im| + 3))]) hlog_bd
    linarith
  by_contra hnot
  exact hc_vp q χ hχ (β : ℂ) (by rw [Complex.ofReal_re]; linarith) (Or.inl hnot) hLβ

private lemma landauPage_quad_contradiction {K lg M₀ η : ℝ} (A_c B_c t_sum : ℝ)
    (hA : 0 ≤ A_c) (hB : 0 ≤ B_c)
    (hK1 : 1 ≤ K) (hlg2 : 2 ≤ lg) (hM₀ : 0 ≤ M₀)
    (hK_big : (A_c + M₀ + B_c) / (1 / 3 : ℝ) < K)
    (hη_inv : η⁻¹ = (2 / 3) * (K ^ 2 * lg))
    (hsum : 0 ≤ η⁻¹ + M₀ + (A_c * lg + B_c * K - t_sum))
    (ht : (3 / 2 : ℝ) * η⁻¹ ≤ t_sum) : False := by
  have hM₀_le : M₀ ≤ M₀ * lg := le_mul_of_one_le_right hM₀ (by linarith only [hlg2])
  have heq : η⁻¹ - (3 / 2 : ℝ) * η⁻¹ = -(1 / 3 : ℝ) * (K ^ 2 * lg) := by
    rw [hη_inv]; ring
  have hmain : 0 ≤ -(1 / 3 : ℝ) * (K ^ 2 * lg) + (A_c + M₀) * lg + B_c * K := by
    linarith only [hsum, ht, hM₀_le, heq]
  exact contradiction_of_quad_linear (by norm_num) (by positivity) hB
    hK1 (by linarith only [hlg2]) hK_big hmain

/-- **Landau–Page real-zero simplicity and uniqueness theorem.**
There is an absolute constant `0 < c₀ ≤ 1 / 40` such that for every modulus `q ≥ 1`, at most one
nonprincipal Dirichlet character `χ` modulo `q` has a real zero `β ∈ [1 - c₀ / (log q + 2), 1)`,
and any such `χ` is quadratic and any such `β` is a unique, simple zero of `χ.LFunction`. -/
theorem exists_landauPage_real_zero_uniqueness :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 →
          χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧
            meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ) := by
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  obtain ⟨c_vp, hc_vp_pos, hc_vp⟩ := exists_LFunction_zeroFree_region
  let M₀ : ℝ := max Cζ 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let K : ℝ := max (max (10000 + 20 * M₀) (1 / c_vp)) 100
  have hK_100 : 100 ≤ K := le_max_right _ _
  have hK_big0 : 10000 + 20 * M₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_vp : 1 / c_vp ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_1 : 1 ≤ K := by linarith only [hK_100]
  let c₀ : ℝ := 1 / (2 * K ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_40 : c₀ ≤ 1 / 40 := by
    dsimp only [c₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hK_100]
  have hc₀_vp : c₀ ≤ c_vp / 2 := by
    have hK_le_sq : K ≤ K ^ 2 := by nlinarith only [hK_1]
    have h1 : c₀ ≤ 1 / (2 * K) := by
      dsimp only [c₀]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hK_le_sq])
    have h2 : 1 / (2 * K) ≤ c_vp / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hc_vp_pos).mp hK_vp
      linarith only [this]
    exact h1.trans h2
  refine ⟨c₀, hc₀_pos, hc₀_40, fun q _ χ hχ β hβ_lo hβ_lt hLβ ↦ ?_⟩
  have hquad : χ.IsQuadratic :=
    quad_of_landauPage_zero hc_vp_pos hc₀_vp hc_vp hχ hβ_lo hLβ
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg h1q
  let lg : ℝ := Real.log q + 2
  have hlg_ge2 : 2 ≤ lg := by dsimp only [lg]; linarith only [hlogq_nn]
  let η : ℝ := 3 * c₀ / lg
  have hη_pos : 0 < η := by positivity
  have hη_eq : η = 3 / (2 * K ^ 2 * lg) := by dsimp only [η, c₀]; field_simp
  have hη_inv : η⁻¹ = (2 / 3) * (K ^ 2 * lg) := by
    dsimp only [η, c₀]; field_simp
  have hη_16 : η ≤ 1 / 16 := by
    rw [hη_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hK2 : 10000 ≤ K ^ 2 := by nlinarith only [hK_100]
    nlinarith only [hK2, hlg_ge2]
  let s₀ : ℂ := ((1 + η : ℝ) : ℂ)
  have hs₀_gt1 : 1 < s₀.re := by simp [s₀, hη_pos]
  have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have hζ_s₀ : (-logDeriv riemannZeta s₀).re ≤ η⁻¹ + M₀ := by
    have hbd := hCζ η hη_pos (by linarith only [hη_16])
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hcast : ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) := by push_cast; ring
    dsimp only [s₀]
    rw [hcast]
    have hle := le_abs_self ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹)
    have hM : Cζ ≤ M₀ := le_max_left Cζ 0
    linarith only [hre, hle, hM]
  have hlog_ratio : Real.log (12 * (q : ℝ) / η) ≤ 3 * lg + 2 * K := by
    have hprod : 12 * (q : ℝ) / η = 8 * (q : ℝ) * K ^ 2 * lg := by
      rw [hη_eq]; field_simp; ring
    rw [hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hq_pos.ne',
      Real.log_pow, Nat.cast_ofNat]
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 :=
              pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
          _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h8
    have hlogK : Real.log K ≤ K :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hloglg : Real.log lg ≤ lg :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogq_eq : Real.log q = lg - 2 := by dsimp only [lg]; ring
    linarith only [hlog8, hlogK, hloglg, hlogq_eq, hlg_ge2]
  have hzero_geom : ∀ β₁ : ℝ, 1 - c₀ / lg ≤ β₁ → β₁ < 1 →
      (β₁ : ℂ) ∈ closedBall s₀ (1 / 4) ∧ (3 / 4) * η⁻¹ ≤ ((s₀ - (β₁ : ℂ))⁻¹).re := by
    intro β₁ hβ₁_lo hβ₁_lt
    have hc₀lg : c₀ / lg = η / 3 := by dsimp only [η]; ring
    have h1sub_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁_lt
    have h1sub_le : 1 - β₁ ≤ η / 3 := by linarith only [hβ₁_lo, hc₀lg]
    have hdiff : s₀ - (β₁ : ℂ) = (((η + (1 - β₁) : ℝ) : ℂ)) := by dsimp only [s₀]; push_cast; ring
    have hpos_sum : 0 < η + (1 - β₁) := by linarith only [hη_pos, h1sub_pos]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_comm, dist_eq_norm, hdiff, Complex.norm_real,
        Real.norm_of_nonneg hpos_sum.le]
      linarith only [h1sub_le, hη_16]
    · rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re]
      calc (3 / 4) * η⁻¹ = ((4 / 3) * η)⁻¹ := by ring
        _ ≤ (η + (1 - β₁))⁻¹ := inv_anti₀ hpos_sum (by linarith only [h1sub_le])
  have hD_pos_of_zero : ∀ {ψ : DirichletCharacter ℂ q}, ψ ≠ 1 →
      ∀ {β₁ : ℝ}, 1 - c₀ / lg ≤ β₁ → β₁ < 1 → ψ.LFunction (β₁ : ℂ) = 0 →
        (1 : ℝ) ≤ (MeromorphicOn.divisor ψ.LFunction (closedBall s₀ (1 / 4)) (β₁ : ℂ) : ℝ) := by
    intro ψ hψ β₁ hβ₁_lo hβ₁_lt hψ0
    have hball : (β₁ : ℂ) ∈ closedBall s₀ (1 / 4) := (hzero_geom β₁ hβ₁_lo hβ₁_lt).1
    have hf_an : AnalyticOnNhd ℂ ψ.LFunction (closedBall s₀ (1 / 4)) :=
      fun z _ ↦ (DirichletCharacter.differentiable_LFunction hψ).analyticAt z
    have hs₀_ψ : ψ.LFunction s₀ ≠ 0 := ψ.LFunction_ne_zero_of_one_le_re (Or.inl hψ) hs₀_gt1.le
    have hne_top : meromorphicOrderAt ψ.LFunction (β₁ : ℂ) ≠ ⊤ :=
      hf_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
        ((convex_closedBall s₀ (1 / 4)).isConnected (nonempty_closedBall.mpr (by norm_num)))
        ⟨s₀, mem_closedBall_self (by norm_num), hs₀_ψ⟩ hball
    have hne_zero : meromorphicOrderAt ψ.LFunction (β₁ : ℂ) ≠ 0 :=
      (hf_an (β₁ : ℂ) hball).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
        (not_not.mpr hψ0)
    have hD_nn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an (β₁ : ℂ)
    have hD_ne0 : MeromorphicOn.divisor ψ.LFunction (closedBall s₀ (1 / 4)) (β₁ : ℂ) ≠ 0 := by
      rw [hf_an.meromorphicOn.divisor_apply hball]
      intro h0
      have hcoe := WithTop.coe_untop₀_of_ne_top hne_top
      rw [h0] at hcoe; exact hne_zero hcoe.symm
    exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne hD_nn (Ne.symm hD_ne0))
  have hterm_ge_of_zero : ∀ {ψ : DirichletCharacter ℂ q}, ψ ≠ 1 →
      ∀ {β₁ : ℝ}, 1 - c₀ / lg ≤ β₁ → β₁ < 1 → ψ.LFunction (β₁ : ℂ) = 0 →
        (3 / 4) * η⁻¹ ≤ (MeromorphicOn.divisor ψ.LFunction (closedBall s₀ (1 / 4))
          (β₁ : ℂ) : ℝ) * ((s₀ - (β₁ : ℂ))⁻¹).re := by
    intro ψ hψ β₁ h1 h2 h3
    have hD_nn :
        (0 : ℝ) ≤ (MeromorphicOn.divisor ψ.LFunction (closedBall s₀ (1 / 4)) (β₁ : ℂ) : ℝ) := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (fun z _ ↦ (DirichletCharacter.differentiable_LFunction hψ).analyticAt z) (β₁ : ℂ)
    exact (one_mul _).symm.trans_le
      (mul_le_mul (hD_pos_of_zero hψ h1 h2 h3) (hzero_geom β₁ h1 h2).2 (by positivity) hD_nn)
  have hmult_lt2 : MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4)) (β : ℂ) < 2 := by
    by_contra hge2; push Not at hge2
    have hD_ge2 : (2 : ℝ) ≤
        (MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4)) (β : ℂ) : ℝ) := by
      exact_mod_cast hge2
    have hβ_re := (hzero_geom β hβ_lo hβ_lt).2
    have hL_bd := neg_re_logDeriv_LFunction_le_sub_sum_divisor hχ hη_pos hη_16 {(β : ℂ)}
    rw [Finset.sum_singleton] at hL_bd
    have h34_nn : 0 ≤ ((s₀ - (β : ℂ))⁻¹).re := (by positivity : 0 ≤ (3 / 4) * η⁻¹).trans hβ_re
    have hterm_ge : (3 / 2 : ℝ) * η⁻¹ ≤ (MeromorphicOn.divisor χ.LFunction
        (closedBall s₀ (1 / 4)) (β : ℂ) : ℝ) * ((s₀ - (β : ℂ))⁻¹).re := by
      calc (3 / 2 : ℝ) * η⁻¹ = 2 * ((3 / 4) * η⁻¹) := by ring
        _ ≤ 2 * ((s₀ - (β : ℂ))⁻¹).re := mul_le_mul_of_nonneg_left hβ_re zero_le_two
        _ ≤ _ := mul_le_mul_of_nonneg_right hD_ge2 h34_nn
    have h341 := one_add_quad_neg_re_logDeriv_nonneg hquad (by linarith only [hη_pos] : 1 < 1 + η)
    exact landauPage_quad_contradiction 300 200 _ (by norm_num) (by norm_num) hK_1 hlg_ge2 hM₀_nn
      (by linarith only [hK_big0, hM₀_nn]) hη_inv
      (by linarith only [h341, hζ_s₀, hL_bd, hlog_ratio]) hterm_ge
  have hord_one : meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) := by
    have hD1_le : (1 : ℤ) ≤
        MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4)) (β : ℂ) := by
      exact_mod_cast hD_pos_of_zero hχ hβ_lo hβ_lt hLβ
    have hD_int1 : MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4)) (β : ℂ) = 1 := by omega
    have hball := (hzero_geom β hβ_lo hβ_lt).1
    have hf_an : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ (1 / 4)) :=
      fun z _ ↦ (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hne_top : meromorphicOrderAt χ.LFunction (β : ℂ) ≠ ⊤ :=
      hf_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
        ((convex_closedBall s₀ (1 / 4)).isConnected (nonempty_closedBall.mpr (by norm_num)))
        ⟨s₀, mem_closedBall_self (by norm_num), hs₀_ne⟩ hball
    rw [hf_an.meromorphicOn.divisor_apply hball] at hD_int1
    simpa [WithTop.coe_untop₀_of_ne_top hne_top] using
      congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) hD_int1
  refine ⟨hquad, hord_one, ?_, ?_⟩
  · intro β' hβ'_lo hβ'_lt hLβ'; by_contra hne
    have hne_c : (β : ℂ) ≠ (β' : ℂ) := fun h ↦ hne (Complex.ofReal_injective h).symm
    have hL_bd := neg_re_logDeriv_LFunction_le_sub_sum_divisor hχ hη_pos hη_16 {(β : ℂ), (β' : ℂ)}
    rw [Finset.sum_pair hne_c] at hL_bd
    have h341 := one_add_quad_neg_re_logDeriv_nonneg hquad (by linarith only [hη_pos] : 1 < 1 + η)
    let t₁ : ℝ := (MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4))
      (β : ℂ) : ℝ) * ((s₀ - (β : ℂ))⁻¹).re
    let t₂ : ℝ := (MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4))
      (β' : ℂ) : ℝ) * ((s₀ - (β' : ℂ))⁻¹).re
    exact landauPage_quad_contradiction 300 200 (t₁ + t₂) (by norm_num) (by norm_num)
      hK_1 hlg_ge2 hM₀_nn (by linarith only [hK_big0, hM₀_nn]) hη_inv
      (by linarith only [h341, hζ_s₀, hL_bd, hlog_ratio])
      (by linarith only [hterm_ge_of_zero hχ hβ_lo hβ_lt hLβ,
        hterm_ge_of_zero hχ hβ'_lo hβ'_lt hLβ'])
  · intro χ' hχ' β' hβ'_lo hβ'_lt hLβ'; by_contra hne_χ
    have hquad' := quad_of_landauPage_zero hc_vp_pos hc₀_vp hc_vp hχ' hβ'_lo hLβ'
    have hmul_ne : χ * χ' ≠ 1 := by
      intro hmul; apply hne_χ; ext a
      have h1 := congrArg (fun ψ : DirichletCharacter ℂ q ↦ ψ a) hmul
      rw [MulChar.mul_apply, MulChar.one_apply a.isUnit] at h1
      rcases hquad a with ha | ha | ha
      · rw [ha, zero_mul] at h1; exact absurd h1 zero_ne_one
      · rw [ha, one_mul] at h1; exact h1.trans ha.symm
      · rw [ha] at h1; exact (by linear_combination -h1 : χ' a = -1).trans ha.symm
    have hL1 := neg_re_logDeriv_LFunction_le_sub_sum_divisor hχ hη_pos hη_16 {(β : ℂ)}
    have hL2 := neg_re_logDeriv_LFunction_le_sub_sum_divisor hχ' hη_pos hη_16 {(β' : ℂ)}
    have hL3 := neg_re_logDeriv_LFunction_le_sub_sum_divisor hmul_ne hη_pos hη_16 ∅
    rw [Finset.sum_singleton] at hL1 hL2; rw [Finset.sum_empty, sub_zero] at hL3
    have h4 := quad_pair_neg_re_logDeriv_nonneg hquad hquad' (by linarith only [hη_pos] : 1 < 1 + η)
    let t₁ : ℝ := (MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4))
      (β : ℂ) : ℝ) * ((s₀ - (β : ℂ))⁻¹).re
    let t₂ : ℝ := (MeromorphicOn.divisor χ'.LFunction (closedBall s₀ (1 / 4))
      (β' : ℂ) : ℝ) * ((s₀ - (β' : ℂ))⁻¹).re
    exact landauPage_quad_contradiction 900 600 (t₁ + t₂) (by norm_num) (by norm_num)
      hK_1 hlg_ge2 hM₀_nn (by linarith only [hK_big0, hM₀_nn]) hη_inv
      (by linarith only [h4, hζ_s₀, hL1, hL2, hL3, hlog_ratio])
      (by linarith only [hterm_ge_of_zero hχ hβ_lo hβ_lt hLβ,
        hterm_ge_of_zero hχ' hβ'_lo hβ'_lt hLβ'])

/-! ### Part 3: Contour Shifting and Logarithmic-Derivative Estimates Around a Simple Real Zero -/

/-- Shifted Perron vertical integral bound when the simple pole lies at a real point
`β ∈ (1 - r, c)` rather than `1`. -/
theorem norm_vertical_integral_shift_simple_pole_real {H G : ℂ → ℂ} {R : ℂ}
    {r c β T M_v M_h : ℝ} (hrβ : 1 - r < β) (hβc : β < c) (hT : 0 < T)
    (hG : DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T))
    (hHG : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T,
      s ≠ (β : ℂ) → G s = H s - R * (s - (β : ℂ))⁻¹)
    (hleft : ∀ t ∈ Set.Icc (-T) T, ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ M_v / (1 + |t|))
    (htop : ∀ σ ∈ Set.Icc (1 - r) c, ‖H ((σ : ℂ) + (T : ℝ) * I)‖ ≤ M_h)
    (hbot : ∀ σ ∈ Set.Icc (1 - r) c, ‖H ((σ : ℂ) + (-T : ℝ) * I)‖ ≤ M_h) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R‖ ≤
      M_v * Real.log (1 + T) / π + M_h * (c - (1 - r)) / π := by
  let r' : ℝ := β - (1 - r)
  let c' : ℝ := 1 + (c - β)
  let shift : ℂ := ((β - 1 : ℝ) : ℂ)
  have hr' : 0 < r' := sub_pos.mpr hrβ
  have hc' : 1 < c' := lt_add_of_pos_right 1 (sub_pos.mpr hβc)
  have hmem : ∀ w ∈ Set.uIcc (1 - r') c' ×ℂ Set.uIcc (-T) T,
      w + shift ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T := by
    intro w hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith only [hr', hc'] : 1 - r' ≤ c')] at hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith only [hrβ, hβc] : 1 - r ≤ c)]
    exact ⟨⟨by
        dsimp only [shift]; simp only [Complex.add_re, Complex.ofReal_re]; linarith only [hw.1.1],
      by dsimp only [shift]; simp only [Complex.add_re, Complex.ofReal_re]; linarith only [hw.1.2]⟩,
      by simpa [shift] using hw.2⟩
  have hG' : DifferentiableOn ℂ (fun w ↦ G (w + shift))
      (Set.uIcc (1 - r') c' ×ℂ Set.uIcc (-T) T) :=
    hG.comp (differentiable_id.add_const shift).differentiableOn hmem
  have hHG' : ∀ w ∈ Set.uIcc (1 - r') c' ×ℂ Set.uIcc (-T) T,
      w ≠ 1 → G (w + shift) = H (w + shift) - R * (w - 1)⁻¹ := by
    intro w hw hw1
    have hne : w + shift ≠ (β : ℂ) := fun h ↦ hw1 (by
      have h1 : w = (β : ℂ) - shift := eq_sub_of_add_eq h
      rw [h1]; dsimp only [shift]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring)
    rw [← show (w + shift) - (β : ℂ) = w - 1 by
      dsimp only [shift]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring]
    exact hHG (w + shift) (hmem w hw) hne
  have hleft' : ∀ t ∈ Set.Icc (-T) T,
      ‖H ((((1 - r' : ℝ) : ℂ) + t * I) + shift)‖ ≤ M_v / (1 + |t|) := fun t ht ↦ by
    rw [show (((1 - r' : ℝ) : ℂ) + t * I) + shift = ((1 - r : ℝ) : ℂ) + t * I by
      dsimp only [r', shift]; push_cast; ring]
    exact hleft t ht
  have htop' : ∀ σ ∈ Set.Icc (1 - r') c',
      ‖H (((σ : ℂ) + (T : ℝ) * I) + shift)‖ ≤ M_h := fun σ hσ ↦ by
    rw [show ((σ : ℂ) + (T : ℝ) * I) + shift = ((σ + (β - 1) : ℝ) : ℂ) + (T : ℝ) * I by
      dsimp only [shift]; push_cast; ring]
    exact htop (σ + (β - 1)) ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have hbot' : ∀ σ ∈ Set.Icc (1 - r') c',
      ‖H (((σ : ℂ) + (-T : ℝ) * I) + shift)‖ ≤ M_h := fun σ hσ ↦ by
    rw [show ((σ : ℂ) + (-T : ℝ) * I) + shift = ((σ + (β - 1) : ℝ) : ℂ) + (-T : ℝ) * I by
      dsimp only [shift]; push_cast; ring]
    exact hbot (σ + (β - 1)) ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have h := norm_vertical_integral_shift_simple_pole_one hr' hc' hT hG' hHG' hleft' htop' hbot'
  have hint :
      ∫ t in (-T)..T, H (((c' : ℂ) + t * I) + shift) = ∫ t in (-T)..T, H ((c : ℂ) + t * I) :=
    intervalIntegral.integral_congr fun t _ ↦
      congrArg H (by dsimp only [c', shift]; push_cast; ring)
  rwa [hint, show c' - (1 - r') = c - (1 - r) by dsimp only [c', r']; ring] at h

/-- Perron truncation plus horizontal/vertical contour-shift error bound around a simple real pole
`β ∈ (1 - 3 / 4 * r, 1]`. -/
theorem perron_rect_shift_error_real {C_p : ℝ} (hC_p : 0 < C_p)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    {N : ℕ} (hN : 3 ≤ N) {y u r T c c₀ M_coef β : ℝ}
    (hy_eq : y = (N : ℝ) + 1 / 2) (hu_eq : u = Real.log y)
    (hr_eq : r = c₀ / Real.sqrt u) (hT_eq : T = Real.exp (c₀ * Real.sqrt u))
    (hc_eq : c = 1 + 1 / u) (hc₀ : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20) (hM_coef : 0 < M_coef)
    (hu4 : 4 ≤ u) (hT2 : 2 ≤ T) (hβ_lo : 1 - (3 / 4) * r < β) (hβ_le1 : β ≤ 1)
    {f : ℕ → ℂ} (hf_bd : ∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n)
    {F G : ℂ → ℂ} {R : ℂ}
    (hFL : ∀ t : ℝ, LSeries f ((c : ℂ) + t * I) = F ((c : ℂ) + t * I))
    (hG : DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T))
    (hHG : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ (β : ℂ) →
      G s = F s * ((y : ℂ) ^ s / s) - R * (s - (β : ℂ))⁻¹)
    (hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
      ‖F z‖ ≤ M_coef * u ^ 2) :
    ‖(∑ n ∈ Icc 1 N, f n) - R‖ ≤
      (C_p + 20 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
  have hy3 : (3 : ℝ) ≤ y := by
    have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith [hy_eq]
  have hy_pos : 0 < y := by linarith
  have hsqrt_u2 : 2 ≤ Real.sqrt u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hu4
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr20 : r ≤ 1 / 20 := by rw [hr_eq]; exact (div_le_self hc₀.le (by linarith)).trans hc₀_20
  have hc_gt1 : 1 < c := by rw [hc_eq]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc_le2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  let H : ℂ → ℂ := fun s ↦ F s * ((y : ℂ) ^ s / s)
  have hper : ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
      ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * u ^ 2 / T := by
    have h0 := hperron N T f hN hT2 hf_bd
    simp only [← hy_eq, ← hu_eq, ← hc_eq] at h0
    have hint_eq : ∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t =
        ∫ t in (-T)..T, H ((c : ℂ) + t * I) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [H]; rw [hFL t, TauCeti.perronIntegrand_def]
    rwa [hint_eq] at h0
  let M_ld : ℝ := M_coef * u ^ 2
  have hM_ld_pos : 0 < M_ld := by positivity
  have hleft_bd : ∀ t ∈ Set.Icc (-T) T,
      ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ (2 * M_ld * y ^ (1 - r)) / (1 + |t|) := by
    intro t ht
    let z : ℂ := ((1 - r : ℝ) : ℂ) + t * I
    have hdist : r / 4 ≤ ‖z - (β : ℂ)‖ := by
      have h1 := Complex.abs_re_le_norm (z - (β : ℂ))
      rw [Complex.sub_re, show z.re = 1 - r by simp [z], Complex.ofReal_re,
        abs_of_neg (by linarith only [hβ_lo, hr_pos])] at h1
      linarith only [h1, hβ_lo]
    have hFz := hF_bd z (by simp [z]) (by simp [z]; linarith)
      (by simpa [z] using abs_le.mpr ht) hdist
    have hpow : ‖(y : ℂ) ^ z‖ = y ^ (1 - r) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp [z]
    have hz_pos : 0 < ‖z‖ :=
      norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simp [z]; linarith))
    have h1t : 1 + |t| ≤ 2 * ‖z‖ := by
      have hzr : z.re = 1 - r := by simp [z]
      have hzi : z.im = t := by simp [z]
      have hsq1 : (1 + |t|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, hzr, hzi]
        nlinarith [sq_nonneg (1 - 2 * |t|), sq_nonneg (1 - r), sq_abs t]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq1
    have hinv : ‖z‖⁻¹ ≤ 2 / (1 + |t|) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]; linarith
    dsimp only [H]; rw [norm_mul, norm_div, hpow, div_eq_mul_inv]
    exact (mul_le_mul hFz (mul_le_mul_of_nonneg_left hinv (by positivity))
      (by positivity) hM_ld_pos.le).trans_eq (by ring)
  have hhoriz_bd : ∀ (u_im : ℝ), |u_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (u_im : ℝ) * I)‖ ≤ 3 * M_ld * y / T := by
    intro u_im hu_im σ hσ
    let z : ℂ := (σ : ℂ) + (u_im : ℝ) * I
    have hdist : r / 4 ≤ ‖z - (β : ℂ)‖ := by
      have h1 := Complex.abs_im_le_norm (z - (β : ℂ))
      rw [Complex.sub_im, show z.im = u_im by simp [z], Complex.ofReal_im, sub_zero, hu_im] at h1
      linarith only [h1, hr20, hT2]
    have hFz := hF_bd z (by simp [z, hσ.1]) (by simp [z, hσ.2]) (by simp [z, hu_im]) hdist
    have hpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans ?_
      rw [hc_eq, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos, ← hu_eq,
        mul_one_div_cancel (by linarith : u ≠ 0)]
      nlinarith [Real.exp_one_lt_d9]
    have hinv : ‖z‖⁻¹ ≤ 1 / T := by
      have him : T ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z
        rwa [show z.im = u_im by simp [z], hu_im] at this
      rw [one_div]; exact inv_anti₀ (by linarith) him
    dsimp only [H]; rw [norm_mul, norm_div, div_eq_mul_inv]
    calc ‖F z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹)
        ≤ M_ld * ((3 * y) * (1 / T)) :=
          mul_le_mul hFz (mul_le_mul hpow hinv (by positivity) (by positivity))
            (by positivity) hM_ld_pos.le
      _ = 3 * M_ld * y / T := by ring
  have hshift := norm_vertical_integral_shift_simple_pole_real (by linarith) (by linarith)
    (by linarith) hG hHG hleft_bd (htop := hhoriz_bd T (abs_of_pos (by linarith)))
    (hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have hyr_eq : y ^ (1 - r) = y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos, ← hu_eq,
      hr_eq, show u * -(c₀ / Real.sqrt u) = -c₀ * (u / Real.sqrt u) by ring,
      Real.div_sqrt]
  have hTinv_eq : T⁻¹ = Real.exp (-c₀ * Real.sqrt u) := by rw [hT_eq, ← Real.exp_neg]; ring_nf
  have hlog1T_nn : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hlog1T : Real.log (1 + T) ≤ u := by
    have h1 : 1 + T ≤ 2 * T := by linarith
    have h2 : Real.log (1 + T) ≤ Real.log 2 + Real.log T :=
      (Real.log_le_log (by positivity) h1).trans_eq (Real.log_mul two_ne_zero (by linarith))
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogT : Real.log T ≤ u / 2 := by
      rw [hT_eq, Real.log_exp]
      have hsq : Real.sqrt u ≤ u / 2 := by
        have : Real.sqrt u * 2 ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul_of_nonneg_left hsqrt_u2 (Real.sqrt_nonneg u)
        rw [Real.mul_self_sqrt (by linarith)] at this; linarith
      nlinarith [Real.sqrt_nonneg u]
    linarith
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
  have hca_le : c - (1 - r) ≤ 2 := by linarith
  have htri : ‖(∑ n ∈ Icc 1 N, f n) - R‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R‖ := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      norm_sub_le (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R)
        (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n)
  have hu23 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hterm1 : C_p * y * u ^ 2 / T ≤ C_p * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rw [div_eq_mul_inv, hTinv_eq]
    have hnn : 0 ≤ C_p * y * Real.exp (-c₀ * Real.sqrt u) := by positivity
    calc C_p * y * u ^ 2 * Real.exp (-c₀ * Real.sqrt u)
        = (C_p * y * Real.exp (-c₀ * Real.sqrt u)) * u ^ 2 := by ring
      _ ≤ (C_p * y * Real.exp (-c₀ * Real.sqrt u)) * u ^ 3 := mul_le_mul_of_nonneg_left hu23 hnn
      _ = C_p * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by ring
  have hterm2 : (2 * M_ld * y ^ (1 - r)) * Real.log (1 + T) / π ≤
      (2 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rw [hyr_eq]
    have h1 : (2 * M_ld * (y * Real.exp (-c₀ * Real.sqrt u))) * Real.log (1 + T) / π ≤
        (2 * M_ld * (y * Real.exp (-c₀ * Real.sqrt u))) * u := by
      refine (div_le_self (by positivity) hpi1).trans ?_
      exact mul_le_mul_of_nonneg_left hlog1T (by positivity)
    exact h1.trans_eq (by dsimp only [M_ld]; ring)
  have hterm3 : (3 * M_ld * y / T) * (c - (1 - r)) / π ≤
      (18 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    have hM_ld_nn : 0 ≤ M_ld := hM_ld_pos.le
    have hexp_nn : 0 ≤ Real.exp (-c₀ * Real.sqrt u) := (Real.exp_pos _).le
    have h3M : 0 ≤ 3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) := by positivity
    rw [div_eq_mul_inv (3 * M_ld * y) T, hTinv_eq]
    have h1 : (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * (c - (1 - r)) / π ≤
        6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) := by
      calc (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * (c - (1 - r)) / π
          ≤ (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * (c - (1 - r)) :=
            div_le_self (mul_nonneg h3M (by linarith)) hpi1
        _ ≤ (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * 2 :=
            mul_le_mul_of_nonneg_left hca_le h3M
        _ = 6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) := by ring
    refine h1.trans ?_
    calc 6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)
        = 6 * M_coef * y * Real.exp (-c₀ * Real.sqrt u) * u ^ 2 := by dsimp only [M_ld]; ring
      _ ≤ 6 * M_coef * y * Real.exp (-c₀ * Real.sqrt u) * u ^ 3 :=
          mul_le_mul_of_nonneg_left hu23 (by positivity)
      _ ≤ 18 * M_coef * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
          have hnn : 0 ≤ M_coef * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by positivity
          linarith
  calc ‖(∑ n ∈ Icc 1 N, f n) - R‖
      ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n‖ +
          ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R‖ := htri
    _ ≤ C_p * y * u ^ 2 / T +
          ((2 * M_ld * y ^ (1 - r)) * Real.log (1 + T) / π +
            (3 * M_ld * y / T) * (c - (1 - r)) / π) := add_le_add hper hshift
    _ ≤ C_p * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) +
          ((2 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) +
            (18 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u)) :=
        add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = (C_p + 20 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by ring

/-- Logarithmic-derivative bound for `χ.LFunction` on the punctured strip
`1 - r ≤ Re(z) ≤ 2`, `|Im(z)| ≤ T`, `r / 4 ≤ ‖z - β‖` when `χ.LFunction` has at most a simple
zero at `β` and no other zeros in `1 - 3 * r ≤ Re(w)`, `|Im(w)| ≤ T + 1`. -/
theorem logDeriv_LFunction_bound_of_at_most_one_real_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T β : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T → β ≤ 1 →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0) →
        (χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ)) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
          ‖logDeriv χ.LFunction z‖ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_logDeriv_LFunction_le_inv_add
  let C : ℝ := max 34 (4 + C₁)
  refine ⟨C, by positivity,
    fun q _ χ hχ r T β hr0 hr20 hT hβ1 hzf hmult z hz_lo hz_hi hz_im hzβ ↦ ?_⟩
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4) / r) :=
    Real.log_nonneg (by rw [one_le_div hr0]; nlinarith)
  by_cases hright : 1 + r / 4 ≤ z.re
  · have hbd := hC₁ q χ z (by linarith)
    have hinv : (z.re - 1)⁻¹ ≤ 4 / r :=
      (inv_anti₀ (by positivity : 0 < r / 4) (by linarith)).trans_eq (by ring)
    have hC1_le : C₁ ≤ C₁ / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h4C : 4 + C₁ ≤ C := le_max_right _ _
    calc ‖logDeriv χ.LFunction z‖ ≤ (z.re - 1)⁻¹ + C₁ := hbd
      _ ≤ 4 / r + C₁ / r := add_le_add hinv hC1_le
      _ = (4 + C₁) * 1 / r := by ring
      _ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r :=
          div_le_div_of_nonneg_right
            (mul_le_mul h4C (by linarith) zero_le_one (by positivity)) hr0.le
  · push Not at hright
    let s₀ : ℂ := ((1 + r / 4 : ℝ) : ℂ) + (z.im : ℂ) * I
    let R : ℝ := 5 * r
    have hR : 0 < R := by positivity
    have hs₀_re : s₀.re = 1 + r / 4 := by simp [s₀]
    have hs₀_im : s₀.im = z.im := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne : χ.LFunction s₀ ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
    have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 5 / r := by
      have hbd := norm_inv_LFunction_le χ hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at hbd
      have h2le : (2 : ℝ) ≤ r⁻¹ := (le_inv_comm₀ zero_lt_two hr0).mpr (by linarith)
      have h4r : (r / 4)⁻¹ + 2 ≤ 5 / r := by
        calc (r / 4)⁻¹ + 2 = 4 * r⁻¹ + 2 := by ring
          _ ≤ 4 * r⁻¹ + r⁻¹ := add_le_add le_rfl h2le
          _ = 5 / r := by ring
      exact hbd.trans h4r
    let M : ℝ := Real.log (10 * (q : ℝ) * (T + 4) / r)
    have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div hr0]; nlinarith)
    have hbd : ∀ w ∈ closedBall s₀ R, ‖χ.LFunction w‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
      intro w hw
      have hdw : ‖w - s₀‖ ≤ 5 * r := by simpa [mem_closedBall, dist_eq_norm, R] using hw
      have hw_re : 1 / 2 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
      have hw_re_hi : w.re ≤ 2 := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
      have hw_im : |w.im| ≤ T + 1 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this; linarith [abs_sub_abs_le_abs_sub w.im z.im]
      have hwn : ‖w‖ ≤ T + 4 :=
        (Complex.norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hLw : ‖χ.LFunction w‖ ≤ 2 * (q : ℝ) * (T + 4) := by
        refine (χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < w.re)).trans ?_
        rw [div_le_iff₀ (by linarith : 0 < w.re)]
        have hqwn : (q : ℝ) * ‖w‖ ≤ (q : ℝ) * (T + 4) :=
          mul_le_mul_of_nonneg_left hwn (by positivity)
        nlinarith [show 0 ≤ (q : ℝ) * (T + 4) by positivity]
      rw [Real.exp_log (by positivity), ← div_le_iff₀ (norm_pos_iff.mpr hs₀_ne),
        div_eq_mul_inv, ← norm_inv]
      exact (mul_le_mul hLw hinv_s₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hz_ne : χ.LFunction z ≠ 0 := hzf z (by linarith) (by linarith) fun h ↦ by
      rw [h, sub_self, norm_zero] at hzβ; linarith only [hr0, hzβ]
    have hz_ball : z ∈ closedBall s₀ (R / 4) := by
      rw [mem_closedBall, dist_eq_norm,
        show z - s₀ = (((z.re - (1 + r / 4) : ℝ) : ℂ)) by apply Complex.ext <;> simp [s₀],
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      dsimp only [R]; linarith
    have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ R) :=
      fun w _ ↦ (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
    have hld := landau_logDeriv_bound hR hM_pos hf hs₀_ne hbd z hz_ball hz_ne
    let D := MeromorphicOn.divisor χ.LFunction (closedBall s₀ (R / 2))
    have hf_half : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ (R / 2)) :=
      hf.mono (closedBall_subset_closedBall (by linarith))
    have hD_other : ∀ ρ : ℂ, ρ ≠ (β : ℂ) → (D ρ : ℂ) / (z - ρ) = 0 := by
      intro ρ hρβ
      by_cases hρB : ρ ∈ closedBall s₀ (R / 2)
      · have hdw : ‖ρ - s₀‖ ≤ 5 * r / 2 := by simpa [mem_closedBall, dist_eq_norm, R] using hρB
        have hρ_re : 1 - 3 * r ≤ ρ.re := by
          have := (Complex.abs_re_le_norm (ρ - s₀)).trans hdw
          rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
        have hρ_im : |ρ.im| ≤ T + 1 := by
          have := (Complex.abs_im_le_norm (ρ - s₀)).trans hdw
          rw [Complex.sub_im, hs₀_im] at this; linarith [abs_sub_abs_le_abs_sub ρ.im z.im]
        have hD0 : D ρ = 0 := by
          rw [hf_half.meromorphicOn.divisor_apply hρB,
            (hf_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
              (hzf ρ hρ_re hρ_im hρβ)]
          rfl
        simp [hD0]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hρB]
    have hfinsum : ∑ᶠ ρ, (D ρ : ℂ) / (z - ρ) = (D (β : ℂ) : ℂ) / (z - (β : ℂ)) :=
      finsum_eq_single _ (β : ℂ) hD_other
    have hDβ_le : ‖(D (β : ℂ) : ℂ)‖ ≤ 1 := by
      by_cases hβB : (β : ℂ) ∈ closedBall s₀ (R / 2)
      · by_cases hβ0 : χ.LFunction (β : ℂ) = 0
        · rw [hf_half.meromorphicOn.divisor_apply hβB, hmult hβ0]; norm_num
        · have hD0 : D (β : ℂ) = 0 := by
            rw [hf_half.meromorphicOn.divisor_apply hβB,
              (hf_half (β : ℂ) hβB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hβ0]
            rfl
          simp [hD0]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hβB]
    have hsum_norm : ‖∑ᶠ ρ, (D ρ : ℂ) / (z - ρ)‖ ≤ 4 / r := by
      rw [hfinsum, norm_div]
      exact (div_le_div₀ (by positivity) hDβ_le (by positivity) hzβ).trans_eq (by ring)
    have hlog10 : Real.log 10 ≤ 3 := by
      have h10 : (10 : ℝ) ≤ Real.exp 3 := by
        calc (10 : ℝ) ≤ (5 / 2) ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
          _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h10
    have hM_le : M ≤ Real.log ((q : ℝ) * (T + 4) / r) + 3 := by
      dsimp only [M]
      rw [show 10 * (q : ℝ) * (T + 4) / r = 10 * ((q : ℝ) * (T + 4) / r) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    have htri := norm_add_le (logDeriv χ.LFunction z - ∑ᶠ ρ, (D ρ : ℂ) / (z - ρ))
      (∑ᶠ ρ, (D ρ : ℂ) / (z - ρ))
    rw [sub_add_cancel] at htri
    have h34 : (34 : ℝ) ≤ C := le_max_left _ _
    calc ‖logDeriv χ.LFunction z‖ ≤ 50 * M / (5 * r) + 4 / r := by linarith
      _ ≤ (10 * (Real.log ((q : ℝ) * (T + 4) / r) + 3) + 4) / r := by
          have : 50 * M / (5 * r) + 4 / r = (10 * M + 4) / r := by ring
          rw [this]; gcongr
      _ ≤ 34 * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r :=
          div_le_div_of_nonneg_right (by linarith) hr0.le
      _ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by gcongr

/-- Holomorphic continuation of `(-L'/L)(s) * (y^s / s) - (-(y^β / β)) * (s - β)⁻¹` across a
simple real zero `β` of `χ.LFunction`. -/
theorem differentiableOn_landauPage_residue {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {β y r c T : ℝ}
    (hy : 0 < y) (hβ_pos : 0 < β) (hr_pos : 1 - r ≤ c) (hr_lo : 0 < 1 - r)
    (hLβ : χ.LFunction (β : ℂ) = 0)
    (hord : meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ))
    (hzf : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ (β : ℂ) → χ.LFunction s ≠ 0) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) ∧
      ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ (β : ℂ) →
        G s = (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s) -
          (-((y : ℂ) ^ (β : ℂ) / (β : ℂ))) * (s - (β : ℂ))⁻¹ := by
  let g : ℂ → ℂ := dslope χ.LFunction (β : ℂ)
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      isOpen_univ).dslope (β : ℂ)
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (Set.mem_univ z)).differentiableAt
  have hχ_eq : ∀ s : ℂ, χ.LFunction s = (s - (β : ℂ)) * g s := fun s ↦ by
    simpa [g, hLβ] using (sub_smul_dslope χ.LFunction (β : ℂ) s).symm
  have hg_beta_ne : g (β : ℂ) ≠ 0 := by
    have hL_an := (DirichletCharacter.differentiable_LFunction hχ).analyticAt (β : ℂ)
    obtain ⟨g₀, hg₀_an, hg₀_ne, h_ev⟩ := (meromorphicOrderAt_eq_int_iff hL_an.meromorphicAt).mp hord
    have hev_ne : g =ᶠ[𝓝[≠] (β : ℂ)] g₀ := by
      filter_upwards [h_ev, self_mem_nhdsWithin] with w hw hne
      exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (by rw [← hχ_eq w, hw]; simp)
    exact (((hg_diff.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hg₀_an.continuousAt).mp hev_ne).eq_of_nhds) ▸ hg₀_ne
  have hg_ne_rect : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, g s ≠ 0 := fun s hs ↦ by
    rcases eq_or_ne s (β : ℂ) with rfl | hne
    · exact hg_beta_ne
    · exact fun hg0 ↦ hzf s hs hne (by rw [hχ_eq s, hg0, mul_zero])
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let hpow : ℂ → ℂ := fun w ↦ (y : ℂ) ^ w / w
  have hpow_an : AnalyticOnNhd ℂ hpow U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    exact ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div
      differentiableAt_id (Complex.ne_zero_of_re_pos hw)).differentiableWithinAt
  let dpow : ℂ → ℂ := dslope hpow (β : ℂ)
  have hdpow_an : AnalyticOnNhd ℂ dpow U := hpow_an.dslope (β : ℂ)
  refine ⟨fun s ↦ -dpow s - (deriv g s / g s) * hpow s, fun s hs ↦ ?_, fun s hs hne ↦ ?_⟩
  · have hsU : s ∈ U := by
      rw [Complex.mem_reProdIm, Set.uIcc_of_le hr_pos] at hs
      change 0 < s.re; linarith only [hr_lo, hs.1.1]
    exact ((hdpow_an s hsU).differentiableAt.neg.sub
      (((hg_an s (Set.mem_univ s)).deriv.differentiableAt.div (hg_diff s)
        (hg_ne_rect s hs)).mul (hpow_an s hsU).differentiableAt)).differentiableWithinAt
  · have hsU : s ∈ U := by
      rw [Complex.mem_reProdIm, Set.uIcc_of_le hr_pos] at hs
      change 0 < s.re; linarith only [hr_lo, hs.1.1]
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hsU
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hsub0 : s - (β : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hgs0 : g s ≠ 0 := hg_ne_rect s hs
    have hdpow_eq : dpow s = (hpow s - hpow (β : ℂ)) * (s - (β : ℂ))⁻¹ := by
      dsimp only [dpow]; rw [dslope_of_ne _ hne, slope_def_field, div_eq_mul_inv]
    have hd_L : deriv χ.LFunction s = 1 * g s + (s - (β : ℂ)) * deriv g s := by
      rw [show χ.LFunction = fun w ↦ (w - (β : ℂ)) * g w from funext hχ_eq]
      exact (((hasDerivAt_id s).sub_const (β : ℂ)).mul (hg_diff s).hasDerivAt).deriv
    change -dpow s - (deriv g s / g s) * hpow s = _
    rw [hdpow_eq, logDeriv_apply, hd_L, hχ_eq s]
    dsimp only [hpow]; field_simp; ring

/-- Holomorphic continuation of `(-L'/L)(s) * (y^s / s)` on a zero-free rectangle. -/
theorem psiTwist_zeroFree_rect_diff {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y r c T : ℝ}
    (hy_pos : 0 < y) (hrc : 1 - r ≤ c) (hr_pos : 0 < 1 - r) (hT0 : 0 ≤ T)
    (hzf : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → χ.LFunction z ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
      (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
  intro z hz
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hrc, Set.uIcc_of_le (by linarith)] at hz
  have hne0 : χ.LFunction z ≠ 0 := hzf z hz.1.1 hz.1.2 (abs_le.mpr hz.2)
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith [hz.1.1])
  have hd_ld : DifferentiableAt ℂ (fun w ↦ -logDeriv χ.LFunction w) z := by
    change DifferentiableAt ℂ (fun w ↦ -(deriv χ.LFunction w / χ.LFunction w)) z
    have hdL := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).deriv
    exact (hdL.differentiableAt.div
      (DirichletCharacter.differentiable_LFunction hχ z) hne0).neg
  have hd_pow : DifferentiableAt ℂ (fun w ↦ (y : ℂ) ^ w / w) z :=
    (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
      differentiableAt_id hz0
  exact (hd_ld.mul hd_pow).differentiableWithinAt

end MeasureTheory.PolynomialSiegelWalfisz
