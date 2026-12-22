/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
public import PaperLib.NumberTheory.LSeries.MertensRH
public import TauCeti.NumberTheory.Mertens.Basic
public import TauCeti.NumberTheory.Mertens.CofinalCutoff
public import TauCeti.NumberTheory.Mertens.EulerProductBound
public import TauCeti.NumberTheory.Mertens.Rescaling
public import TauCeti.NumberTheory.Mertens.ThetaTransfer
public import TauCeti.NumberTheory.Mertens.Totient

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.Chebyshev.PrimeTail

/-!
# Conditional Prime-Reciprocal and Euler-Product Mertens Asymptotics under RH

Building on `PaperLib.LSeries.mertens_vonMangoldt_rh_asymptotic` and
`PaperLib.LSeries.abs_theta_sub_id_le_of_rh`, this module derives the conditional Mertens
asymptotic expansion for the prime Euler-product logarithm `∑_{p ≤ x} -log(1 - p⁻¹)` together
with the reciprocal-square prime sum asymptotic on `(y, x]` and the `ψ(x) - θ(x)` expansion.

## Main Results

* `PaperLib.LSeries.sum_primesLE_inv_sq_Ioc_asymptotic`: under `RiemannHypothesis`, for `4 ≤ y ≤ x`,
  $$\sum_{y < p \le x} \frac{1}{p^2}
    = \frac{1}{y \log y} - \frac{1}{x \log x} + O\!\left(\frac{1}{y (\log y)^2}\right).$$
* `PaperLib.LSeries.psi_sub_theta_rh_asymptotic`: under `RiemannHypothesis`, for all `x ≥ 4`,
  $$\psi(x) - \theta(x) = \sqrt{x} + O\!\left(\frac{\sqrt{x}}{\log x}\right).$$
* `PaperLib.LSeries.sum_primesLE_neg_log_one_sub_inv_rh_asymptotic`: under `RiemannHypothesis`,
  for all `x ≥ 16`,
  $$\gamma + \log\log x - \sum_{p \le x} -\log(1 - p^{-1})
    = -\frac{\theta(x) - x}{x \log x} -
      \frac{2 + \sum_{k=0}^\infty \frac{2\cos(t_k \log x)}{1/4+t_k^2}}{\sqrt{x}\,\log x}
      + O\!\left(\frac{1}{\sqrt{x}\,(\log x)^2}\right).$$

## References

- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics
  and Mathematical Physics 30, Cambridge University Press, Chapter IV, Theorem 28, pp. 73–76.
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, DOI `10.1007/s11139-022-00572-6`.
-/

public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt Topology

namespace PaperLib.LSeries

private lemma log_two_ge_half' : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_le_two_sqrt' {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (Real.log x) ^ 2 ≤ (x ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn h 2
  have hsimp : (x ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 = 16 * Real.sqrt x := by
    rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hx0.le]
    norm_num [Real.sqrt_eq_rpow]
    ring
  linarith

private lemma log_cube_le_forty_eight_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 48 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hu : 0 ≤ Real.log x / 2 := by linarith [Real.log_nonneg hx]
  have hexp := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfact3] at hexp
  have hexp_eq : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
  rw [hexp_eq] at hexp
  have hsq : 0 ≤ (Real.log x / 2) ^ 2 / 2 := by positivity
  nlinarith

private lemma sum_prime_log_eq_theta (t : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (if n.Prime then Real.log n else 0) = Chebyshev.theta t := by
  simp [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

private lemma integral_inv_sq_eq {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    ∫ t in y..x, (t ^ 2)⁻¹ = y⁻¹ - x⁻¹ := by
  have hx : 0 < x := hy.trans_le hyx
  have hrew : (∫ t in y..x, (t ^ 2)⁻¹) = ∫ t in y..x, t ^ (-2 : ℤ) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [zpow_neg, show (t ^ (2 : ℤ)) = t ^ (2 : ℕ) by norm_cast]
  rw [hrew, integral_zpow (n := -2) (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt hy hx⟩)]
  norm_num
  ring

/-- Under `RiemannHypothesis`, the reciprocal-square prime sum on `(y, x]` satisfies
`∑_{y < p ≤ x} p⁻² = 1/(y log y) - 1/(x log x) + O(1/(y (log y)²))` uniformly for `4 ≤ y ≤ x`. -/
theorem sum_primesLE_inv_sq_Ioc_asymptotic (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ y x : ℝ, 4 ≤ y → y ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) -
        (1 / (y * Real.log y) - 1 / (x * Real.log x))| ≤
        C / (y * (Real.log y) ^ 2) := by
  obtain ⟨Cθ, hCθpos, hCθ⟩ := abs_theta_sub_id_le_of_rh hRH
  refine ⟨1 + 240 * Cθ, by positivity, fun y x hy hyx ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy_ge : 1 ≤ Real.log y := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have h2 := Real.log_two_gt_d9
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      linarith
    exact h4.trans (Real.log_le_log (by norm_num) hy)
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log n else 0
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 * Real.log t)⁻¹
  let f' : ℝ → ℝ := fun t ↦ -((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))
  have hf_deriv : ∀ t : ℝ, 1 < t → HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht
    have hmul : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.log u)
        (2 * t * Real.log t + t ^ 2 * t⁻¹) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id' t).fun_pow 2
      exact h1.mul (Real.hasDerivAt_log ht0.ne')
    have hinv := hmul.inv (mul_pos (pow_pos ht0 2) hlt).ne'
    convert hinv using 1
    simp only [f']
    field_simp [ht0.ne', hlt.ne']
  have hcont_f' : ContinuousOn f' (Set.Icc y x) := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    unfold f'
    have h1 : ContinuousAt (fun u : ℝ ↦ 2 * Real.log u + 1) t :=
      (continuousAt_const.mul (Real.continuousAt_log ht0.ne')).add continuousAt_const
    have h2 : ContinuousAt (fun u : ℝ ↦ u ^ 3 * (Real.log u) ^ 2) t :=
      (continuousAt_id.pow 3).mul ((Real.continuousAt_log ht0.ne').pow 2)
    exact (h1.div h2 (mul_pos (pow_pos ht0 3) (pow_pos hlt 2)).ne').neg.continuousWithinAt
  have habel := sum_mul_eq_sub_sub_integral_mul c hy0.le hyx (f := f)
    (fun t ht ↦ (hf_deriv t (by linarith [ht.1])).differentiableAt)
    (by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hyx]
      exact (hcont_f'.intervalIntegrable_of_Icc hyx).congr fun t ht ↦
        (hf_deriv t (by
          have := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hyx ▸ ht)
          linarith [this.1])).deriv.symm)
  have hleft : ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, f n * c n =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹ := by
    rw [Nat.primesLE_eq_filter_Icc_zero]
    simp only [c, mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun p hp ↦ ?_
    · ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
      rw [Nat.floor_lt hy0.le]
      tauto
    · simp only [Finset.mem_filter] at hp
      have hp_gt : y < (p : ℝ) := hp.2
      have hlogp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [f]
      field_simp [hlogp]
  rw [hleft, sum_prime_log_eq_theta, sum_prime_log_eq_theta,
    ← intervalIntegral.integral_of_le hyx] at habel
  have hint_neg : (∫ t in y..x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in y..x, Chebyshev.theta t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hyx] at ht
    rw [(hf_deriv t (by linarith [ht.1])).deriv, sum_prime_log_eq_theta]
    simp only [f']; ring
  rw [hint_neg] at habel
  have hcont_g : ContinuousOn (fun t : ℝ ↦ (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))
      (Set.Icc y x) := by
    simpa [f'] using hcont_f'.neg
  have hi_theta_g : IntervalIntegrable
      (fun t : ℝ ↦ Chebyshev.theta t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)))
      volume y x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hyx]
    have hconst : IntegrableOn (fun _ : ℝ ↦ (Real.log 4 * x) * (3 / (y ^ 3 * Real.log y)))
        (Set.Ioc y x) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Chebyshev.theta t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)))
        (volume.restrict (Set.Ioc y x)) :=
      Chebyshev.theta_mono.measurable.aestronglyMeasurable.mul
        ((hcont_g.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    refine hconst.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := hy0.trans ht.1
    have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1.le
    have hlt_pos : 0 < Real.log t := hlogy.trans_le hlt
    have hpos : 0 < (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg t), abs_of_pos hpos]
    have h1 : Chebyshev.theta t ≤ Real.log 4 * x :=
      (Chebyshev.theta_le_log4_mul_x ht0.le).trans
        (mul_le_mul_of_nonneg_left ht.2 (Real.log_nonneg (by norm_num)))
    have h2 : (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2) ≤
        3 / (y ^ 3 * Real.log y) := by
      have h3 : (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2) ≤
          3 / (t ^ 3 * Real.log t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : 2 * Real.log t + 1 ≤ 3 * Real.log t := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle (mul_pos (pow_pos ht0 3) hlt_pos).le
        linarith
      exact h3.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hy0.le ht.1.le 3) hlt hlogy.le (pow_nonneg ht0.le 3)))
    exact mul_le_mul h1 h2 hpos.le (by positivity)
  have hi_lin : IntervalIntegrable
      (fun t : ℝ ↦ t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))) volume y x :=
    (continuousOn_id.mul hcont_g).intervalIntegrable_of_Icc hyx
  have hi_err : IntervalIntegrable
      (fun t : ℝ ↦ (Chebyshev.theta t - t) * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)))
      volume y x :=
    (hi_theta_g.sub hi_lin).congr fun t _ ↦ by ring
  have hcont_inv2 : ContinuousOn (fun t : ℝ ↦ (t ^ 2 * (Real.log t) ^ 2)⁻¹) (Set.Icc y x) := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 2)).inv₀
      (mul_pos (pow_pos ht0 2) (pow_pos hlt 2)).ne' |>.continuousWithinAt
  have hcont_tinv2 : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc y x) := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    exact ((continuousAt_id.pow 2).inv₀ (pow_pos ht0 2).ne').continuousWithinAt
  have hmain_int : ∫ t in y..x, t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)) =
      2 * (1 / (y * Real.log y) - 1 / (x * Real.log x)) -
        ∫ t in y..x, (t ^ 2 * (Real.log t) ^ 2)⁻¹ := by
    let w : ℝ → ℝ := fun t ↦ 2 * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
    have hcw : ContinuousOn w (Set.Icc y x) := by
      intro t ht
      have ht0 : 0 < t := hy0.trans_le ht.1
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact (continuousAt_const.mul (((Real.continuousAt_log ht0.ne').add continuousAt_const).div
        ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 2))
        (mul_pos (pow_pos ht0 2) (pow_pos hlt 2)).ne')).continuousWithinAt
    have hftc : ∫ t in y..x, w t =
        2 * (1 / (y * Real.log y) - 1 / (x * Real.log x)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ -2 * (u * Real.log u)⁻¹)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hyx] at ht
          have ht0 : 0 < t := hy0.trans_le ht.1
          have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t := by
            have hd := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')
            convert hd using 1; field_simp [ht0.ne']
          have hd := (hmul.inv (mul_pos ht0 hlt).ne').const_mul (-2)
          convert hd using 1
          dsimp only [w]
          field_simp [ht0.ne', hlt.ne'])
        (hcw.intervalIntegrable_of_Icc hyx)
      rw [h]; ring
    rw [← hftc, ← intervalIntegral.integral_sub (hcw.intervalIntegrable_of_Icc hyx)
      (hcont_inv2.intervalIntegrable_of_Icc hyx)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hyx] at ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    dsimp only [w]
    field_simp [ht0.ne', hlt.ne']
    ring
  have herr_inv2 : |∫ t in y..x, (t ^ 2 * (Real.log t) ^ 2)⁻¹| ≤ 1 / (y * (Real.log y) ^ 2) := by
    have hnn : 0 ≤ ∫ t in y..x, (t ^ 2 * (Real.log t) ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hyx fun t ht ↦ by
        have ht0 : 0 < t := hy0.trans_le ht.1
        have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity
    rw [abs_of_nonneg hnn]
    have hle : ∫ t in y..x, (t ^ 2 * (Real.log t) ^ 2)⁻¹ ≤
        ∫ t in y..x, ((Real.log y) ^ 2)⁻¹ * (t ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hyx (hcont_inv2.intervalIntegrable_of_Icc hyx)
        ((hcont_tinv2.intervalIntegrable_of_Icc hyx).const_mul _) fun t ht ↦ ?_
      have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1
      rw [mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hlogy 2) (pow_le_pow_left₀ hlogy.le hlt 2)) (by positivity)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_eq hy0 hyx]
    have hxinv_nn : 0 ≤ x⁻¹ := by positivity
    calc ((Real.log y) ^ 2)⁻¹ * (y⁻¹ - x⁻¹) ≤ ((Real.log y) ^ 2)⁻¹ * y⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (y * (Real.log y) ^ 2) := by ring
  have hθ_bd_term : ∀ t : ℝ, y ≤ t →
      |(Chebyshev.theta t - t) / (t ^ 2 * Real.log t)| ≤
        (48 * Cθ) / (y * (Real.log y) ^ 2) := fun t ht ↦ by
    have ht0 : 0 < t := hy0.trans_le ht
    have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht
    have hlt_pos : 0 < Real.log t := hlogy.trans_le hlt
    have hcube := log_cube_le_forty_eight_sqrt (by linarith : 1 ≤ t)
    rw [abs_div, abs_of_pos (mul_pos (pow_pos ht0 2) hlt_pos)]
    calc |Chebyshev.theta t - t| / (t ^ 2 * Real.log t)
        ≤ (Cθ * Real.sqrt t * (Real.log t) ^ 2) / (t ^ 2 * Real.log t) :=
          div_le_div_of_nonneg_right (hCθ t (by linarith)) (by positivity)
      _ = Cθ * Real.log t / (t * Real.sqrt t) := by
          have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
          have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
          rw [div_eq_div_iff (by positivity) (by positivity)]
          have h1 : Cθ * Real.sqrt t * (Real.log t) ^ 2 * (t * Real.sqrt t) =
              Cθ * (Real.sqrt t * Real.sqrt t) * t * (Real.log t) ^ 2 := by ring
          rw [h1, hsq]; ring
      _ ≤ (48 * Cθ) / (t * (Real.log t) ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos ht0 (Real.sqrt_pos.mpr ht0)) (by positivity)]
          have hmul : Cθ * (Real.log t) ^ 3 ≤ Cθ * (48 * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hcube hCθpos.le
          have hmul2 := mul_le_mul_of_nonneg_right hmul ht0.le
          linarith
      _ ≤ (48 * Cθ) / (y * (Real.log y) ^ 2) := by gcongr
  have herr_int_θ : |∫ t in y..x,
      (Chebyshev.theta t - t) * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))| ≤
      (144 * Cθ) / (y * (Real.log y) ^ 2) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := y) (b := x)
      (f := fun t : ℝ ↦
        (Chebyshev.theta t - t) * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)))
      (g := fun t : ℝ ↦ (144 * Cθ / (Real.log y) ^ 2) * (t ^ 2)⁻¹) hyx ?_
      ((hcont_tinv2.intervalIntegrable_of_Icc (μ := volume) hyx).const_mul _)
    · rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_eq hy0 hyx]
      have hxinv_nn : 0 ≤ x⁻¹ := by positivity
      calc (144 * Cθ / (Real.log y) ^ 2) * (y⁻¹ - x⁻¹)
          ≤ (144 * Cθ / (Real.log y) ^ 2) * y⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (144 * Cθ) / (y * (Real.log y) ^ 2) := by ring
    · refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have hyt : y < t := ht.1
      have ht0 : 0 < t := hy0.trans hyt
      have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1.le
      have hlt_pos : 0 < Real.log t := hlogy.trans_le hlt
      have hpos : 0 < (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2) := by positivity
      have h3 : (2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2) ≤
          3 / (t ^ 3 * Real.log t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : 2 * Real.log t + 1 ≤ 3 * Real.log t := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle (mul_pos (pow_pos ht0 3) hlt_pos).le
        linarith
      have hcube := log_cube_le_forty_eight_sqrt (by linarith : 1 ≤ t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      calc |Chebyshev.theta t - t| * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))
          ≤ (Cθ * Real.sqrt t * (Real.log t) ^ 2) * (3 / (t ^ 3 * Real.log t)) :=
            mul_le_mul (hCθ t (by linarith)) h3 hpos.le (by positivity)
        _ = 3 * Cθ * Real.log t / (t ^ 2 * Real.sqrt t) := by
            have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
            have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
            rw [show (Cθ * Real.sqrt t * (Real.log t) ^ 2) * (3 / (t ^ 3 * Real.log t)) =
                (3 * Cθ * Real.sqrt t * (Real.log t) ^ 2) / (t ^ 3 * Real.log t) by ring,
              div_eq_div_iff (by positivity) (by positivity)]
            have h1 : 3 * Cθ * Real.sqrt t * (Real.log t) ^ 2 * (t ^ 2 * Real.sqrt t) =
                3 * Cθ * (Real.sqrt t * Real.sqrt t) * t ^ 2 * (Real.log t) ^ 2 := by ring
            rw [h1, hsq]; ring
        _ ≤ 144 * Cθ / (t ^ 2 * (Real.log t) ^ 2) := by
            rw [div_le_div_iff₀ (mul_pos (pow_pos ht0 2) (Real.sqrt_pos.mpr ht0)) (by positivity)]
            have hmul : 3 * Cθ * (Real.log t) ^ 3 ≤ 144 * Cθ * Real.sqrt t := by nlinarith
            have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_pos ht0 2).le
            linarith
        _ ≤ 144 * Cθ / (t ^ 2 * (Real.log y) ^ 2) := by gcongr
        _ = (144 * Cθ / (Real.log y) ^ 2) * (t ^ 2)⁻¹ := by ring
  have hsplit_int :
      ∫ t in y..x, Chebyshev.theta t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)) =
      (∫ t in y..x, t * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))) +
        ∫ t in y..x,
          (Chebyshev.theta t - t) * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_add hi_lin hi_err]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hfinal_eq :
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) -
        (1 / (y * Real.log y) - 1 / (x * Real.log x)) =
      (Chebyshev.theta x - x) / (x ^ 2 * Real.log x) -
      (Chebyshev.theta y - y) / (y ^ 2 * Real.log y) -
      (∫ t in y..x, (t ^ 2 * (Real.log t) ^ 2)⁻¹) +
      (∫ t in y..x,
        (Chebyshev.theta t - t) * ((2 * Real.log t + 1) / (t ^ 3 * (Real.log t) ^ 2))) := by
    rw [habel, hsplit_int, hmain_int]
    simp only [f]
    field_simp [hy0.ne', hx0.ne', hlogy.ne', hlogx.ne']
    ring
  rw [hfinal_eq]
  have htri4 : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    calc |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |d| := by linarith [abs_sub (a - b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_sub a b]
  refine (htri4 _ _ _ _).trans ?_
  calc _ ≤ (48 * Cθ) / (y * (Real.log y) ^ 2) + (48 * Cθ) / (y * (Real.log y) ^ 2) +
          1 / (y * (Real.log y) ^ 2) + (144 * Cθ) / (y * (Real.log y) ^ 2) := by
            linarith [hθ_bd_term x hyx, hθ_bd_term y le_rfl, herr_inv2, herr_int_θ]
    _ = (1 + 240 * Cθ) / (y * (Real.log y) ^ 2) := by ring

/-- Under `RiemannHypothesis`, `ψ(x) - θ(x) = √x + O(√x / log x)` for all `x ≥ 4`. -/
theorem psi_sub_theta_rh_asymptotic (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x →
      |(Chebyshev.psi x - Chebyshev.theta x) - Real.sqrt x| ≤
        C * Real.sqrt x / Real.log x := by
  obtain ⟨Cθ, hCθpos, hCθ⟩ := abs_theta_sub_id_le_of_rh hRH
  refine ⟨96 * Cθ + 288 * Real.log 4 + 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_ge2 : 2 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hN_ge2 : 2 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]; linarith
  rw [Chebyshev.psi_eq_theta_add_sum_theta (by linarith : 2 ≤ x), add_sub_cancel_left]
  simp_rw [one_div]
  have hsplit : ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) =
      Chebyshev.theta (Real.sqrt x) +
        ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hN_ge2, Finset.sum_insert (by simp)]
    congr 2
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hsplit]
  have hrew : Chebyshev.theta (Real.sqrt x) +
      (∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹))) -
      Real.sqrt x =
      (Chebyshev.theta (Real.sqrt x) - Real.sqrt x) +
        ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) := by ring
  rw [hrew]
  have hterm2 : |Chebyshev.theta (Real.sqrt x) - Real.sqrt x| ≤
      (96 * Cθ) * Real.sqrt x / Real.log x := by
    have h1 := hCθ (Real.sqrt x) hsq_ge2
    have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
    have hcube := log_cube_le_forty_eight_sqrt (by linarith : 1 ≤ Real.sqrt x)
    rw [hlog_sq] at h1 hcube
    have hsq_sq : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt hsqx.le
    have hsq4_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsqx
    calc |Chebyshev.theta (Real.sqrt x) - Real.sqrt x|
        ≤ Cθ * Real.sqrt (Real.sqrt x) * (Real.log x / 2) ^ 2 := h1
      _ ≤ (96 * Cθ) * Real.sqrt x / Real.log x := by
          rw [le_div_iff₀ hlogx]
          have hcb : Cθ * Real.sqrt (Real.sqrt x) * (Real.log x / 2) ^ 2 * Real.log x =
              2 * Cθ * Real.sqrt (Real.sqrt x) * (Real.log x / 2) ^ 3 := by ring
          rw [hcb]
          calc 2 * Cθ * Real.sqrt (Real.sqrt x) * (Real.log x / 2) ^ 3
              ≤ 2 * Cθ * Real.sqrt (Real.sqrt x) * (48 * Real.sqrt (Real.sqrt x)) :=
                mul_le_mul_of_nonneg_left hcube (by positivity)
            _ = 96 * Cθ * (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) := by ring
            _ = (96 * Cθ) * Real.sqrt x := by rw [hsq_sq]
  have hsum3_nn : 0 ≤ ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊,
      Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) :=
    Finset.sum_nonneg fun _ _ ↦ Chebyshev.theta_nonneg _
  have hsum3 : |∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊,
      Chebyshev.theta (x ^ ((k : ℝ)⁻¹))| ≤
      (288 * Real.log 4) * Real.sqrt x / Real.log x := by
    rw [abs_of_nonneg hsum3_nn]
    have hterm_le : ∀ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊,
        Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) ≤ Real.log 4 * x ^ ((1 : ℝ) / 3) := fun k hk ↦ by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hinv_le : (k : ℝ)⁻¹ ≤ (1 : ℝ) / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hk3
      have hpow_le : x ^ ((k : ℝ)⁻¹) ≤ x ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hinv_le
      exact (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)).trans
        (mul_le_mul_of_nonneg_left hpow_le (Real.log_nonneg (by norm_num)))
    have hcard : ((Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊).card : ℝ) ≤ 2 * Real.log x := by
      have hc : (Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊).card ≤ ⌊Real.log x / Real.log 2⌋₊ := by
        rw [Nat.card_Icc]; omega
      have hfl : (⌊Real.log x / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
        Nat.floor_le (by positivity)
      have hdiv : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith [log_two_ge_half']
      exact (Nat.cast_le.mpr hc).trans (hfl.trans hdiv)
    have hlog2_rpow : (Real.log x) ^ 2 ≤ 144 * x ^ ((1 : ℝ) / 6) := by
      have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 12)
      have hsq := pow_le_pow_left₀ hlogx.le h 2
      have hsimp : (x ^ ((1 : ℝ) / 12) / (1 / 12)) ^ 2 = 144 * x ^ ((1 : ℝ) / 6) := by
        rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 12)), ← Real.rpow_mul hx0.le]
        norm_num
        ring
      linarith
    have hpow_prod : x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
    calc ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹))
        ≤ ((Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊).card : ℝ) *
            (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
          simpa using Finset.sum_le_sum hterm_le
      _ ≤ (2 * Real.log x) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (288 * Real.log 4) * Real.sqrt x / Real.log x := by
          rw [le_div_iff₀ hlogx]
          have h1 : (2 * Real.log x) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) * Real.log x =
              2 * Real.log 4 * x ^ ((1 : ℝ) / 3) * (Real.log x) ^ 2 := by ring
          rw [h1]
          calc 2 * Real.log 4 * x ^ ((1 : ℝ) / 3) * (Real.log x) ^ 2
              ≤ 2 * Real.log 4 * x ^ ((1 : ℝ) / 3) * (144 * x ^ ((1 : ℝ) / 6)) :=
                mul_le_mul_of_nonneg_left hlog2_rpow (by positivity)
            _ = 288 * Real.log 4 * (x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6)) := by ring
            _ = (288 * Real.log 4) * Real.sqrt x := by rw [hpow_prod]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ (96 * Cθ) * Real.sqrt x / Real.log x + (288 * Real.log 4) * Real.sqrt x / Real.log x :=
        add_le_add hterm2 hsum3
    _ = (96 * Cθ + 288 * Real.log 4) * Real.sqrt x / Real.log x := by ring
    _ ≤ (96 * Cθ + 288 * Real.log 4 + 1) * Real.sqrt x / Real.log x :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hsqx.le) hlogx.le

/-- Prime-power excess asymptotic under RH: for `x ≥ 16`,
`∑_{p ≤ x} -log(1 - p⁻¹) - ∑_{2 ≤ n ≤ x} Λ(n)/(n log n) = 1/(√x log x) + O(1/(√x (log x)²))`. -/
private lemma primePowerExcess_rh_asymptotic (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      |((∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n))) -
        1 / (Real.sqrt x * Real.log x)| ≤
        C / (Real.sqrt x * (Real.log x) ^ 2) := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ := sum_primesLE_inv_sq_Ioc_asymptotic hRH
  refine ⟨2 * C₂ + 2000, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_ge4 : 4 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hsq_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  rw [TauCeti.sum_Icc_vonMangoldt_div_mul_log_eq, ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun p ↦
    -Real.log (1 - (p : ℝ)⁻¹) - ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), 1 / ((k : ℝ) * (p : ℝ) ^ k)
  change |(∑ p ∈ Nat.primesLE ⌊x⌋₊, g p) - 1 / (Real.sqrt x * Real.log x)| ≤ _
  let S_hi := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ))
  let S_lo := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ Real.sqrt x < (p : ℝ))
  have hsplit : ∑ p ∈ Nat.primesLE ⌊x⌋₊, g p = (∑ p ∈ S_hi, g p) + ∑ p ∈ S_lo, g p :=
    (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊)
      (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) g).symm
  rw [hsplit]
  have hlog_eq_one : ∀ p ∈ S_hi, p.log ⌊x⌋₊ = 1 := fun p hp ↦ by
    have ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primesLE hp_mem
    have hp_le : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp_mem
    have hge1 : 1 ≤ p.log ⌊x⌋₊ := by
      have : p ^ 1 ≤ ⌊x⌋₊ := by simpa using hp_le
      exact Nat.le_log_of_pow_le hp_prime.one_lt this
    have hlt2 : p.log ⌊x⌋₊ < 2 := by
      refine Nat.log_lt_of_lt_pow ?_ ?_
      · have hfl_ge : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast)
        omega
      · have hsq : x < (p : ℝ) ^ 2 := by
          calc x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx0.le).symm
            _ < (p : ℝ) ^ 2 := pow_lt_pow_left₀ hp_gt hsqx.le (by norm_num)
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
        exact_mod_cast hfl.trans_lt hsq
    omega
  have hg_hi_decomp : ∀ p ∈ S_hi,
      0 ≤ g p - ((p : ℝ) ^ 2)⁻¹ / 2 ∧ g p - ((p : ℝ) ^ 2)⁻¹ / 2 ≤ 2 / (p : ℝ) ^ 3 := fun p hp ↦ by
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp_mem
    have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
    have hplog := hlog_eq_one p hp
    have hg_eq : g p - ((p : ℝ) ^ 2)⁻¹ / 2 =
        -Real.log (1 - (p : ℝ)⁻¹) - ∑ k ∈ Finset.Icc (1 : ℕ) 2, 1 / ((k : ℝ) * (p : ℝ) ^ k) := by
      simp only [g, hplog]
      have hs1 : ∑ k ∈ Finset.Icc (1 : ℕ) 1, 1 / ((k : ℝ) * (p : ℝ) ^ k) = ((p : ℝ))⁻¹ := by
        rw [Finset.Icc_self, Finset.sum_singleton]; push_cast; ring
      have hs2 : ∑ k ∈ Finset.Icc (1 : ℕ) 2, 1 / ((k : ℝ) * (p : ℝ) ^ k) =
          ((p : ℝ))⁻¹ + ((p : ℝ) ^ 2)⁻¹ / 2 := by
        rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
        push_cast; ring
      rw [hs1, hs2]; ring
    rw [hg_eq]
    refine ⟨Real.neg_log_one_sub_inv_sub_sum_Icc_nonneg hp1 2, ?_⟩
    simpa [div_eq_mul_inv] using Real.neg_log_one_sub_inv_sub_sum_Icc_le hp2 2
  have hsum_hi_rem : |∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2)| ≤ 8 / x := by
    have hnn : 0 ≤ ∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2) :=
      Finset.sum_nonneg fun p hp ↦ (hg_hi_decomp p hp).1
    rw [abs_of_nonneg hnn]
    have hle1 : ∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2) ≤
        (2 / Real.sqrt x) * ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ (hg_hi_decomp p hp).2.trans ?_
      have hp_gt : Real.sqrt x < (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hp0 : 0 < (p : ℝ) := hsqx.trans hp_gt
      rw [show (2 / Real.sqrt x) * ((p : ℝ) ^ 2)⁻¹ = 2 / (Real.sqrt x * (p : ℝ) ^ 2) by ring,
        show (p : ℝ) ^ 3 = (p : ℝ) * (p : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hp_gt.le (by positivity))
    have htail : ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ ≤ 4 / Real.sqrt x := by
      have hsumm := TauCeti.summable_prime_inv_sq_gt (Real.sqrt x)
      have hsub : ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ ≤
          ∑' p : ℕ, if p.Prime ∧ Real.sqrt x < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 := by
        calc ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹
            = ∑ p ∈ S_hi, (if p.Prime ∧ Real.sqrt x < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) :=
              Finset.sum_congr rfl fun p hp ↦ by
                have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
                simp [Nat.prime_of_mem_primesLE h1, h2]
          _ ≤ _ := hsumm.sum_le_tsum S_hi (fun p _ ↦ by split_ifs <;> positivity)
      exact hsub.trans (TauCeti.tsum_prime_inv_sq_gt_le hsqx)
    calc ∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2)
        ≤ (2 / Real.sqrt x) * (4 / Real.sqrt x) :=
          hle1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = 8 / x := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hx0.le]; norm_num
  have hsum_lo : |∑ p ∈ S_lo, g p| ≤ 12 * x ^ (-(2 : ℝ) / 3) := by
    have hnn : 0 ≤ ∑ p ∈ S_lo, g p := Finset.sum_nonneg fun p hp ↦ by
      have hp_mem := (Finset.mem_filter.mp hp).1
      exact Real.neg_log_one_sub_inv_sub_sum_Icc_nonneg
        (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp_mem) _
    rw [abs_of_nonneg hnn]
    rw [← Finset.sum_filter_add_sum_filter_not S_lo (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)) g]
    have hx3_pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
    have hpart1 : ∑ p ∈ S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)), g p ≤
        4 * x ^ (-(2 : ℝ) / 3) := by
      have hterm : ∀ p ∈ S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)),
          g p ≤ 4 / x := fun p hp ↦ by
        have hp_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hp_prime := Nat.prime_of_mem_primesLE hp_mem
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hgt : ⌊x⌋₊ < p ^ (p.log ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self hp_prime.one_lt _
        have hx_le : x / 2 ≤ (p : ℝ) ^ (p.log ⌊x⌋₊ + 1) := by
          have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
          have hcast : (⌊x⌋₊ : ℝ) < (p : ℝ) ^ (p.log ⌊x⌋₊ + 1) := by exact_mod_cast hgt
          linarith
        calc g p ≤ 2 * ((p : ℝ) ^ (p.log ⌊x⌋₊ + 1))⁻¹ :=
              Real.neg_log_one_sub_inv_sub_sum_Icc_le hp2 _
          _ ≤ 2 * (x / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hx_le) (by norm_num)
          _ = 4 / x := by field_simp [hx0.ne']; ring
      have hcard : ((S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3))).card : ℝ) ≤
          x ^ ((1 : ℝ) / 3) := by
        have hsub : S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)) ⊆
            Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊ := fun p hp ↦ by
          have hp_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hp_le := (Finset.mem_filter.mp hp).2
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp_mem).one_lt.le,
            Nat.le_floor hp_le⟩
        have hc : (S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3))).card ≤
            ⌊x ^ ((1 : ℝ) / 3)⌋₊ := by
          calc _ ≤ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊).card := Finset.card_le_card hsub
            _ = ⌊x ^ ((1 : ℝ) / 3)⌋₊ := by rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hx3_pos.le)
      calc ∑ p ∈ S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)), g p
          ≤ ((S_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3))).card : ℝ) * (4 / x) := by
            simpa using Finset.sum_le_sum hterm
        _ ≤ x ^ ((1 : ℝ) / 3) * (4 / x) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 * x ^ (-(2 : ℝ) / 3) := by
            rw [show x ^ ((1 : ℝ) / 3) * (4 / x) = 4 * (x ^ ((1 : ℝ) / 3) / x ^ (1 : ℝ)) by
                simp; ring, ← Real.rpow_sub hx0]
            norm_num
    have hpart2 : ∑ p ∈ S_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3)), g p ≤
        8 * x ^ (-(2 : ℝ) / 3) := by
      let S_mid := S_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x ^ ((1 : ℝ) / 3))
      have hterm : ∀ p ∈ S_mid, g p ≤ (2 / x ^ ((1 : ℝ) / 3)) * ((p : ℝ) ^ 2)⁻¹ := fun p hp ↦ by
        have ⟨hp_lo, hp_nle⟩ := Finset.mem_filter.mp hp
        have ⟨hp_mem, hp_nsq⟩ := Finset.mem_filter.mp hp_lo
        have hp_prime := Nat.prime_of_mem_primesLE hp_mem
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp_gt : x ^ ((1 : ℝ) / 3) < (p : ℝ) := lt_of_not_ge hp_nle
        have hp_le_sq : (p : ℝ) ≤ Real.sqrt x := not_lt.mp hp_nsq
        have hp2_le : p ^ 2 ≤ ⌊x⌋₊ := by
          refine Nat.le_floor ?_
          push_cast
          calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hp_le_sq 2
            _ = x := Real.sq_sqrt hx0.le
        have hlog_ge2 : 2 ≤ p.log ⌊x⌋₊ := Nat.le_log_of_pow_le hp_prime.one_lt hp2_le
        have hpow_ge3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (p.log ⌊x⌋₊ + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc g p ≤ 2 * ((p : ℝ) ^ (p.log ⌊x⌋₊ + 1))⁻¹ :=
              Real.neg_log_one_sub_inv_sub_sum_Icc_le hp2 _
          _ ≤ 2 * ((p : ℝ) ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_ge3) (by norm_num)
          _ ≤ (2 / x ^ ((1 : ℝ) / 3)) * ((p : ℝ) ^ 2)⁻¹ := by
              rw [show (2 / x ^ ((1 : ℝ) / 3)) * ((p : ℝ) ^ 2)⁻¹ =
                  2 / (x ^ ((1 : ℝ) / 3) * (p : ℝ) ^ 2) by ring,
                show 2 * ((p : ℝ) ^ 3)⁻¹ = 2 / ((p : ℝ) * (p : ℝ) ^ 2) by ring]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_right hp_gt.le (by positivity))
      have htail : ∑ p ∈ S_mid, ((p : ℝ) ^ 2)⁻¹ ≤ 4 / x ^ ((1 : ℝ) / 3) := by
        have hsumm := TauCeti.summable_prime_inv_sq_gt (x ^ ((1 : ℝ) / 3))
        have hsub : ∑ p ∈ S_mid, ((p : ℝ) ^ 2)⁻¹ ≤
            ∑' p : ℕ, if p.Prime ∧ x ^ ((1 : ℝ) / 3) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 := by
          calc ∑ p ∈ S_mid, ((p : ℝ) ^ 2)⁻¹
              = ∑ p ∈ S_mid,
                  (if p.Prime ∧ x ^ ((1 : ℝ) / 3) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) :=
                Finset.sum_congr rfl fun p hp ↦ by
                  have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
                  have h3 := (Finset.mem_filter.mp h1).1
                  have hgt : x ^ ((1 : ℝ) / 3) < (p : ℝ) := lt_of_not_ge h2
                  split_ifs with h
                  · rfl
                  · exact absurd ⟨Nat.prime_of_mem_primesLE h3, hgt⟩ h
            _ ≤ _ := hsumm.sum_le_tsum S_mid (fun p _ ↦ by split_ifs <;> positivity)
        exact hsub.trans (TauCeti.tsum_prime_inv_sq_gt_le hx3_pos)
      calc ∑ p ∈ S_mid, g p
          ≤ (2 / x ^ ((1 : ℝ) / 3)) * ∑ p ∈ S_mid, ((p : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 / x ^ ((1 : ℝ) / 3)) * (4 / x ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 8 * x ^ (-(2 : ℝ) / 3) := by
            rw [div_mul_div_comm, ← Real.rpow_add hx0, div_eq_mul_inv, ← Real.rpow_neg hx0.le]
            norm_num
    linarith
  have hmain_p2 := hC₂ (Real.sqrt x) x hsq_ge4 hsq_le_x
  have hmain_half : |(∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ / 2) - 1 / (Real.sqrt x * Real.log x)| ≤
      (2 * C₂ + 1) / (Real.sqrt x * (Real.log x) ^ 2) := by
    have hhalf_eq : (1 / (Real.sqrt x * Real.log (Real.sqrt x)) - 1 / (x * Real.log x)) / 2 =
        1 / (Real.sqrt x * Real.log x) - 1 / (2 * x * Real.log x) := by
      rw [hlog_sq]; field_simp [hx0.ne', hsqx.ne', hlogx.ne']
    have hsum_div : ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ / 2 = (∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹) / 2 :=
      (Finset.sum_div _ _ _).symm
    have hrew : (∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ / 2) - 1 / (Real.sqrt x * Real.log x) =
        ((∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹) - (1 / (Real.sqrt x * Real.log (Real.sqrt x)) -
          1 / (x * Real.log x))) / 2 - 1 / (2 * x * Real.log x) := by
      rw [hsum_div]; linear_combination hhalf_eq
    rw [hrew]
    have h1 : |((∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹) - (1 / (Real.sqrt x * Real.log (Real.sqrt x)) -
        1 / (x * Real.log x))) / 2| ≤ (2 * C₂) / (Real.sqrt x * (Real.log x) ^ 2) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ (C₂ / (Real.sqrt x * (Real.log (Real.sqrt x)) ^ 2)) / 2 :=
            div_le_div_of_nonneg_right hmain_p2 (by norm_num)
        _ = (2 * C₂) / (Real.sqrt x * (Real.log x) ^ 2) := by
            rw [hlog_sq]; field_simp [hsqx.ne', hlogx.ne']
    have h2 : |1 / (2 * x * Real.log x)| ≤ 1 / (Real.sqrt x * (Real.log x) ^ 2) := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hlog2 := log_le_two_sqrt' hx0
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      nlinarith [mul_pos hsqx hlogx]
    calc |_ - _| ≤ _ + _ := abs_sub _ _
      _ ≤ (2 * C₂) / (Real.sqrt x * (Real.log x) ^ 2) +
          1 / (Real.sqrt x * (Real.log x) ^ 2) := add_le_add h1 h2
      _ = (2 * C₂ + 1) / (Real.sqrt x * (Real.log x) ^ 2) := by ring
  have h8x : 8 / x ≤ 128 / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [div_le_div_iff₀ hx0 (by positivity)]
    have hlog2 := log_sq_le_sixteen_sqrt (by linarith : 1 ≤ x)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    nlinarith [hsqx]
  have h12x : 12 * x ^ (-(2 : ℝ) / 3) ≤ 1728 / (Real.sqrt x * (Real.log x) ^ 2) := by
    have hlog2 : (Real.log x) ^ 2 ≤ 144 * x ^ ((1 : ℝ) / 6) := by
      have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 12)
      have hsq := pow_le_pow_left₀ hlogx.le h 2
      have hsimp : (x ^ ((1 : ℝ) / 12) / (1 / 12)) ^ 2 = 144 * x ^ ((1 : ℝ) / 6) := by
        rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 12)), ← Real.rpow_mul hx0.le]
        norm_num
        ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hpow : x ^ (-(2 : ℝ) / 3) * Real.sqrt x * x ^ ((1 : ℝ) / 6) = 1 := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    calc 12 * x ^ (-(2 : ℝ) / 3) * (Real.sqrt x * (Real.log x) ^ 2)
        ≤ 12 * x ^ (-(2 : ℝ) / 3) * (Real.sqrt x * (144 * x ^ ((1 : ℝ) / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hsqx.le) (by positivity)
      _ = 1728 * (x ^ (-(2 : ℝ) / 3) * Real.sqrt x * x ^ ((1 : ℝ) / 6)) := by ring
      _ = 1728 := by rw [hpow, mul_one]
  have hrew_all : (∑ p ∈ S_hi, g p) + (∑ p ∈ S_lo, g p) - 1 / (Real.sqrt x * Real.log x) =
      ((∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ / 2) - 1 / (Real.sqrt x * Real.log x)) +
      (∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2)) +
      (∑ p ∈ S_lo, g p) := by
    have hs : ∑ p ∈ S_hi, (g p - ((p : ℝ) ^ 2)⁻¹ / 2) =
        (∑ p ∈ S_hi, g p) - ∑ p ∈ S_hi, ((p : ℝ) ^ 2)⁻¹ / 2 := Finset.sum_sub_distrib _ _
    linarith
  rw [hrew_all]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  refine (htri3 _ _ _).trans ?_
  calc _ ≤ (2 * C₂ + 1) / (Real.sqrt x * (Real.log x) ^ 2) +
          128 / (Real.sqrt x * (Real.log x) ^ 2) +
          1728 / (Real.sqrt x * (Real.log x) ^ 2) := by
            linarith [hmain_half, hsum_hi_rem.trans h8x, hsum_lo.trans h12x]
    _ = (2 * C₂ + 1857) / (Real.sqrt x * (Real.log x) ^ 2) := by ring
    _ ≤ (2 * C₂ + 2000) / (Real.sqrt x * (Real.log x) ^ 2) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Under `RiemannHypothesis`, the conditional Mertens asymptotic formula for the prime
Euler-product logarithm holds uniformly for all `x ≥ 16`:
$$\gamma + \log\log x - \sum_{p \le x} -\log(1 - p^{-1})
  = -\frac{\theta(x) - x}{x \log x}
    - \frac{2 + \mathrm{zetaZeroOscSum}(\log x)}{\sqrt{x}\,\log x}
    + O\!\left(\frac{1}{\sqrt{x}\,(\log x)^2}\right).$$ -/
theorem sum_primesLE_neg_log_one_sub_inv_rh_asymptotic (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      |(Real.eulerMascheroniConstant + Real.log (Real.log x) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
        (-(Chebyshev.theta x - x) / (x * Real.log x) -
          (2 + Complex.zetaZeroOscSum (Real.log x)) / (Real.sqrt x * Real.log x))| ≤
        C / (Real.sqrt x * (Real.log x) ^ 2) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := mertens_vonMangoldt_rh_asymptotic hRH
  obtain ⟨C₂, hC₂pos, hC₂⟩ := psi_sub_theta_rh_asymptotic hRH
  obtain ⟨C₃, hC₃pos, hC₃⟩ := primePowerExcess_rh_asymptotic hRH
  refine ⟨C₁ + C₂ + C₃, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsq_div : Real.sqrt x / (x * Real.log x) = 1 / (Real.sqrt x * Real.log x) := by
    rw [div_eq_div_iff (mul_pos hx0 hlogx).ne' (mul_pos hsqx hlogx).ne']
    nlinarith [hsq]
  have hrew :
      (Real.eulerMascheroniConstant + Real.log (Real.log x) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
        (-(Chebyshev.theta x - x) / (x * Real.log x) -
          (2 + Complex.zetaZeroOscSum (Real.log x)) / (Real.sqrt x * Real.log x)) =
      ((Real.eulerMascheroniConstant + Real.log (Real.log x) -
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n)) -
        (-(Chebyshev.psi x - x) / (x * Real.log x) -
          Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x))) -
      (((Chebyshev.psi x - Chebyshev.theta x) - Real.sqrt x) / (x * Real.log x)) -
      (((∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n))) -
        1 / (Real.sqrt x * Real.log x)) := by
    have hsplit2 : (2 + Complex.zetaZeroOscSum (Real.log x)) / (Real.sqrt x * Real.log x) =
        1 / (Real.sqrt x * Real.log x) + 1 / (Real.sqrt x * Real.log x) +
          Complex.zetaZeroOscSum (Real.log x) / (Real.sqrt x * Real.log x) := by ring
    have hdiff : ((Chebyshev.psi x - Chebyshev.theta x) - Real.sqrt x) / (x * Real.log x) =
        (Chebyshev.psi x - x) / (x * Real.log x) - (Chebyshev.theta x - x) / (x * Real.log x) -
          Real.sqrt x / (x * Real.log x) := by ring
    rw [hsplit2, hdiff, hsq_div]
    ring
  rw [hrew]
  have hmid : |((Chebyshev.psi x - Chebyshev.theta x) - Real.sqrt x) / (x * Real.log x)| ≤
      C₂ / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos hx0 hlogx)]
    calc |(Chebyshev.psi x - Chebyshev.theta x) - Real.sqrt x| / (x * Real.log x)
        ≤ (C₂ * Real.sqrt x / Real.log x) / (x * Real.log x) :=
          div_le_div_of_nonneg_right (hC₂ x (by linarith)) (by positivity)
      _ = C₂ / (Real.sqrt x * (Real.log x) ^ 2) := by
          rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
          have h1 : C₂ * Real.sqrt x * (Real.sqrt x * (Real.log x) ^ 2) =
              C₂ * (Real.sqrt x * Real.sqrt x) * (Real.log x) ^ 2 := by ring
          rw [h1, hsq]; ring
  have h1 := hC₁ x (by linarith)
  have h3 := hC₃ x hx
  have htri3 : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_sub (a - b) c, abs_sub a b]
  refine (htri3 _ _ _).trans ?_
  calc _ ≤ C₁ / (Real.sqrt x * (Real.log x) ^ 2) + C₂ / (Real.sqrt x * (Real.log x) ^ 2) +
          C₃ / (Real.sqrt x * (Real.log x) ^ 2) := by linarith
    _ = (C₁ + C₂ + C₃) / (Real.sqrt x * (Real.log x) ^ 2) := by ring

end PaperLib.LSeries
