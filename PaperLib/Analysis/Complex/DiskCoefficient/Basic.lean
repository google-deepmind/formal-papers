/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Disk Hardy Space Coefficient Foundations

This module provides analytic foundations for sharp interior evaluation, boundary radial-mean
bounds, power-weighted series lower bounds, and Abel-summation kernel estimates on the open unit
disc `Metric.ball (0 : ℂ) 1` and its Hardy spaces `Complex.DiskHardySpace p` ($1 \le p < \infty$):

1. **Sharp interior point evaluation in $H^p(\mathbb{D})$**:
   `Complex.DiskHardySpace.norm_eval_le` and `Complex.DiskHardySpace.norm_evalCLM_le` prove the
   sharp bound `‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖` via conformal Möbius pullbacks and
   Jensen's inequality on the unit circle.
2. **Boundary radial-mean domination for continuous boundary extensions**:
   `Complex.DiskHardySpace.radialMean_le_radialMean_one_of_continuousOn` and
   `Complex.DiskHardySpace.norm_rpow_le_radialMean_one_of_continuousOn` bound the interior radial
   $L^p$ means and Hardy norm by the boundary integral `radialMean p f 1` for functions holomorphic
   on `Metric.ball (0 : ℂ) 1` and continuous on `Metric.closedBall (0 : ℂ) 1`.
3. **Power-weighted series lower bound**:
   `Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow` gives the uniform lower bound
   `c * (1 - t) ^ (-β) ≤ ∑' k : ℕ, (k + 1 : ℝ) ^ (β - 1) * t ^ (k + 1)` on `[1 / 2, 1)` for
   `0 < β`.
4. **Abel-summation Dirichlet-type kernel bound**:
   `Real.sum_rpow_neg_le_div` and `Complex.norm_sum_rpow_mul_exp_le` establish the uniform partial
   sum bound `‖∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-α) * exp (k * θ * I)‖ ≤
   (1 / (1 - α) + 2 * π) * |θ| ^ (α - 1)` for `0 < α < 1` and `0 < |θ| ≤ π`.

## References

* Mostafa Hassanlou, Hamid Vaezi, *Weighted composition operators on weak vector-valued weighted
  Bergman spaces and Hardy spaces*, arXiv:1211.6399 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### Section 1: Sharp Interior Point Evaluation and Boundary Radial-Mean Bound -/

namespace Complex.DiskHardySpace

section SharpEval

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma hp_ge_one : (1 : ℝ) ≤ p := Fact.out

private lemma hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

omit [Fact (1 ≤ p)] in
private lemma radialMean_rotate (f : ℂ → ℂ) (φ r : ℝ) :
    radialMean p (fun z ↦ f (Complex.exp (Complex.I * (φ : ℂ)) * z)) r = radialMean p f r := by
  rw [radialMean_eq_intervalIntegral, radialMean_eq_intervalIntegral]
  congr 1
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) (2 * Real.pi) := by
    intro θ
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]
  have heq : (fun θ : ℝ ↦
      ‖f (Complex.exp (Complex.I * (φ : ℂ)) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p) =
      fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)))‖ ^ p := by
    funext θ
    congr 3
    rw [show Complex.I * ((θ + φ : ℝ) : ℂ) =
      Complex.I * (φ : ℂ) + Complex.I * (θ : ℂ) by push_cast; ring, Complex.exp_add]
    ring
  rw [heq, intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) φ,
    zero_add, add_comm (2 * Real.pi) φ]
  simpa using hper.intervalIntegral_add_eq φ 0

private lemma norm_circleAverage_rpow_le (g : ℂ → ℂ)
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    ‖Real.circleAverage g 0 1‖ ^ p ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
  have hp1 : (1 : ℝ) ≤ p := hp_ge_one
  have hp0 : (0 : ℝ) < p := hp_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcont_c : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
    hg.comp_continuous (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)) fun θ ↦ by
      rw [mem_sphere_zero_iff_norm, mul_comm Complex.I (θ : ℂ),
        Complex.norm_exp_ofReal_mul_I]
  set μ : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))) univ = 1
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi_pos).ne' ENNReal.ofReal_ne_top⟩
  have hinv_ne : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2pi_pos).ne'
  have hinv_toReal : (ENNReal.ofReal (2 * Real.pi))⁻¹.toReal = (2 * Real.pi)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal h2pi_pos.le]
  have hmap_eq : ∀ θ : ℝ, circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * (θ : ℂ)) := fun θ ↦ by
    simp [circleMap, mul_comm]
  have havg_eq : Real.circleAverage g 0 1 =
      ∫ θ, g (Complex.exp (Complex.I * (θ : ℂ))) ∂μ := by
    rw [Real.circleAverage_def, integral_smul_measure, hinv_toReal,
      ← intervalIntegral.integral_of_le h2pi_pos.le]
    simp_rw [hmap_eq]
  have hnorm_int : Integrable (fun θ : ℝ ↦ ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖) μ :=
    ((hcont_c.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).smul_measure hinv_ne
  have hrpow_int : Integrable (fun θ : ℝ ↦ ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) μ :=
    (((hcont_c.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self).smul_measure hinv_ne
  have hjensen :
      (∫ θ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ) ^ p ≤
        ∫ θ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ∂μ :=
    (convexOn_rpow hp1).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int hrpow_int
  have hnorm_le : ‖Real.circleAverage g 0 1‖ ≤
      ∫ θ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ := by
    rw [havg_eq]
    exact norm_integral_le_integral_norm _
  calc ‖Real.circleAverage g 0 1‖ ^ p
      ≤ (∫ θ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
    _ ≤ ∫ θ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ∂μ := hjensen
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
        rw [integral_smul_measure, hinv_toReal, ← intervalIntegral.integral_of_le h2pi_pos.le,
          smul_eq_mul]

private lemma one_add_mul_mem_slitPlane {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 : ℂ) + (b : ℂ) * w ∈ Complex.slitPlane := by
  left
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hre_ge : -1 ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have : ((1 : ℂ) + (b : ℂ) * w).re = 1 + b * w.re := by simp
  rw [this]; nlinarith

private lemma norm_mobius_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(w + (b : ℂ)) / ((1 : ℂ) + (b : ℂ) * w)‖ ≤ 1 := by
  have hden_ne : (1 : ℂ) + (b : ℂ) * w ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane hb0 hb1 hw)
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖w + (b : ℂ)‖ ^ 2 ≤ ‖(1 : ℂ) + (b : ℂ) * w‖ ^ 2 := by
    have hw1 : ‖w‖ ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.mp hw; nlinarith [norm_nonneg w]
    have hdiff : ‖(1 : ℂ) + (b : ℂ) * w‖ ^ 2 - ‖w + (b : ℂ)‖ ^ 2 =
        (1 - b ^ 2) * (1 - ‖w‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
      ring
    nlinarith [show 0 ≤ 1 - b ^ 2 by nlinarith, show 0 ≤ 1 - ‖w‖ ^ 2 by linarith]
  nlinarith [norm_nonneg (w + (b : ℂ)), norm_nonneg ((1 : ℂ) + (b : ℂ) * w)]

private lemma real_mul_exp_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

private lemma real_mul_exp_mem_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

private lemma mobius_exp_eq_exp_integral {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) + (b : ℂ)) /
        ((1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * ((∫ t in (0 : ℝ)..θ,
        (1 - b ^ 2) / ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 : ℝ) : ℂ)) := by
  set k : ℝ → ℝ := fun t ↦
    (1 - b ^ 2) / ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
  set φ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hden_ne : ∀ t : ℝ, (1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun t ↦
    Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane hb0 hb1 (by
      rw [mem_closedBall_zero_iff, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]))
  have hnum_ne : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) + (b : ℂ) ≠ 0 := fun t h ↦ by
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = ‖-(b : ℂ)‖ := by
      rw [show Complex.exp (Complex.I * (t : ℂ)) = -(b : ℂ) from eq_neg_of_add_eq_zero_left h]
    rw [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hb0] at h1
    linarith
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden_ne t))
    exact (((continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).norm).pow 2)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (k t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 t)
      (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
  set e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  set ψ : ℝ → ℂ := fun t ↦ (e t + (b : ℂ)) / ((1 : ℂ) + (b : ℂ) * e t)
  set H : ℝ → ℂ := fun t ↦ ψ t * Complex.exp (-Complex.I * ((φ t : ℝ) : ℂ))
  have he_deriv : ∀ t : ℝ, HasDerivAt e (Complex.I * e t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [e, mul_comm] using h1.cexp
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (Complex.I * e t * ((1 : ℂ) - (b : ℂ) ^ 2) /
        ((1 : ℂ) + (b : ℂ) * e t) ^ 2) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ e s + (b : ℂ)) (Complex.I * e t) t :=
      (he_deriv t).add_const (b : ℂ)
    have hden : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (b : ℂ) * e s)
        ((b : ℂ) * (Complex.I * e t)) t :=
      ((he_deriv t).const_mul (b : ℂ)).const_add (1 : ℂ)
    convert hnum.div hden (hden_ne t) using 1
    ring
  have hexp_φ_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((φ s : ℝ) : ℂ)))
        (-Complex.I * ((k t : ℝ) : ℂ) * Complex.exp (-Complex.I * ((φ t : ℝ) : ℂ))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((φ s : ℝ) : ℂ)) ((k t : ℝ) : ℂ) t :=
      (hφ_deriv t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((φ s : ℝ) : ℂ))
        (-Complex.I * ((k t : ℝ) : ℂ)) t := h1.const_mul (-Complex.I)
    simpa [mul_comm] using h2.cexp
  have hnorm_sq_eq : ∀ t : ℝ,
      ((‖(1 : ℂ) + (b : ℂ) * e t‖ ^ 2 : ℝ) : ℂ) =
        ((1 : ℂ) + (b : ℂ) * e t) * ((e t + (b : ℂ)) * (e t)⁻¹) := fun t ↦ by
    have hconj_e : starRingEnd ℂ (e t) = (e t)⁻¹ := by
      simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, Complex.exp_neg]
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, hconj_e]
    have he_ne : e t ≠ 0 := Complex.exp_ne_zero _
    field_simp [he_ne]
  have hH_deriv : ∀ t : ℝ, HasDerivAt H 0 t := fun t ↦ by
    have hd := (hψ_deriv t).mul (hexp_φ_deriv t)
    convert hd using 1
    have hden_t : (1 : ℂ) + (b : ℂ) * e t ≠ 0 := hden_ne t
    have hnum_t : e t + (b : ℂ) ≠ 0 := hnum_ne t
    have he_ne : e t ≠ 0 := Complex.exp_ne_zero _
    have hk_cast : ((k t : ℝ) : ℂ) =
        ((1 : ℂ) - (b : ℂ) ^ 2) / ((‖(1 : ℂ) + (b : ℂ) * e t‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [k]; push_cast; rfl
    rw [hk_cast, hnorm_sq_eq t]
    dsimp only [ψ]
    field_simp [hden_t, hnum_t, he_ne]
    ring
  have hH_const : H θ = H 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hH_deriv t).differentiableAt)
      (fun t ↦ (hH_deriv t).deriv) θ 0
  have hH0 : H 0 = 1 := by
    have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
    have hden0 : (1 : ℂ) + (b : ℂ) ≠ 0 := by
      simpa [e] using hden_ne 0
    simp only [H, ψ, e, hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hden0]
  rw [hH0] at hH_const
  calc ψ θ = H θ * Complex.exp (Complex.I * ((φ θ : ℝ) : ℂ)) := by
        dsimp only [H]
        rw [mul_assoc, ← Complex.exp_add, show -Complex.I * ((φ θ : ℝ) : ℂ) +
          Complex.I * ((φ θ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    _ = Complex.exp (Complex.I * ((φ θ : ℝ) : ℂ)) := by rw [hH_const, one_mul]

private lemma poissonKernel_neg_ofReal_eq {b : ℝ} (t : ℝ) :
    poissonKernel (0 : ℂ) (-(b : ℂ)) (circleMap (0 : ℂ) 1 t) =
      (1 - b ^ 2) / ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 := by
  rw [poissonKernel_def]
  simp only [sub_zero, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_neg_eq_add]
  have he1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hb_norm : ‖-(b : ℂ)‖ ^ 2 = b ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden : ‖Complex.exp ((t : ℂ) * Complex.I) + (b : ℂ)‖ =
      ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ := by
    have hconj : ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ =
        ‖starRingEnd ℂ ((1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ :=
      (Complex.norm_conj _).symm
    rw [hconj]
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, neg_mul]
    have hmul : ‖Complex.exp ((t : ℂ) * Complex.I) *
        ((1 : ℂ) + (b : ℂ) * Complex.exp (-(Complex.I * (t : ℂ))))‖ =
        ‖(1 : ℂ) + (b : ℂ) * Complex.exp (-(Complex.I * (t : ℂ)))‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hmul]
    congr 1
    rw [mul_add, mul_one, mul_left_comm, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + -(Complex.I * (t : ℂ)) = 0 by ring, Complex.exp_zero, mul_one]
  rw [he1, one_pow, hb_norm, hden]

private lemma norm_eval_real_le_of_radius (f : DiskHardySpace p) {r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀R : r₀ < R) (hR1 : R < 1) :
    ‖f (r₀ : ℂ)‖ * (1 - (r₀ / R) ^ 2) ^ (1 / p) ≤ ‖f‖ := by
  have hp0 : (0 : ℝ) < p := hp_pos
  have hR0 : 0 < R := lt_of_le_of_lt hr₀ hr₀R
  set b : ℝ := r₀ / R
  have hb0 : 0 ≤ b := div_nonneg hr₀ hR0.le
  have hb1 : b < 1 := (div_lt_one hR0).mpr hr₀R
  have hb2_pos : 0 < 1 - b ^ 2 := by nlinarith
  set ψ : ℂ → ℂ := fun w ↦ (w + (b : ℂ)) / ((1 : ℂ) + (b : ℂ) * w)
  set c_fac : ℝ := (1 - b ^ 2) ^ (1 / p)
  have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos hb2_pos _
  set G : ℂ → ℂ := fun w ↦
    f ((R : ℂ) * ψ w) * (c_fac : ℂ) * ((1 : ℂ) + (b : ℂ) * w) ^ ((-(2 / p) : ℝ) : ℂ)
  have hRψ_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, (R : ℂ) * ψ w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (mul_le_of_le_one_right hR0.le (norm_mobius_le hb0 hb1 hw)).trans_lt hR1
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall (0 : ℂ) 1) :=
    (differentiableOn_id.add (differentiableOn_const _)).div
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      fun w hw ↦ Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane hb0 hb1 hw)
  have hpow_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ((1 : ℂ) + (b : ℂ) * w) ^ ((-(2 / p) : ℝ) : ℂ))
      (Metric.closedBall (0 : ℂ) 1) :=
    ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).cpow_const
      fun w hw ↦ one_add_mul_mem_slitPlane hb0 hb1 hw
  have hG_diff_cl : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) 1) :=
    (((f.differentiableOn.comp ((differentiableOn_const _).mul hψ_diff) hRψ_ball).mul
      (differentiableOn_const _)).mul hpow_diff)
  have hG_dcc : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) |1|) := by
    rw [abs_one]
    exact ⟨hG_diff_cl.mono ball_subset_closedBall,
      by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hG_diff_cl.continuousOn⟩
  have hmv : Real.circleAverage G 0 1 = G 0 := hG_dcc.circleAverage
  have hG0 : G 0 = f (r₀ : ℂ) * (c_fac : ℂ) := by
    have hRb : (R : ℂ) * (b : ℂ) = (r₀ : ℂ) := by
      dsimp only [b]; push_cast; field_simp [hR0.ne']
    simp [G, ψ, hRb]
  have hG0_norm : ‖G 0‖ = ‖f (r₀ : ℂ)‖ * c_fac := by
    rw [hG0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  set k : ℝ → ℝ := fun t ↦
    (1 - b ^ 2) / ‖(1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
  set φ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hden_ne : ∀ t : ℝ, (1 : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun t ↦
    Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane hb0 hb1 (by
      rw [mem_closedBall_zero_iff, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]))
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden_ne t))
    exact (((continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).norm).pow 2)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (k t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 t)
      (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hφ2pi : φ (2 * Real.pi) = 2 * Real.pi := by
    have havg : Real.circleAverage (poissonKernel (0 : ℂ) (-(b : ℂ))) 0 1 = 1 :=
      TauCeti.circleAverage_poissonKernel (by
        rw [abs_one, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]
        exact hb1)
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel (0 : ℂ) (-(b : ℂ)) (circleMap (0 : ℂ) 1 t) = φ (2 * Real.pi) :=
      intervalIntegral.integral_congr fun t _ ↦ poissonKernel_neg_ofReal_eq t
    rw [hint_eq] at havg
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    calc φ (2 * Real.pi) = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * φ (2 * Real.pi)) := by
          field_simp [h2pi_ne]
      _ = 2 * Real.pi := by rw [havg, mul_one]
  have hG_rpow : ∀ t : ℝ, ‖G (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p =
      ‖f ((R : ℂ) * Complex.exp (Complex.I * ((φ t : ℝ) : ℂ)))‖ ^ p * k t := fun t ↦ by
    have hψe : ψ (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * ((φ t : ℝ) : ℂ)) :=
      mobius_exp_eq_exp_integral hb0 hb1 t
    dsimp only [G]
    rw [hψe, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      Complex.norm_cpow_real, Real.mul_rpow (mul_nonneg (norm_nonneg _) hc_pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (norm_nonneg _) hc_pos.le,
      show c_fac ^ p = 1 - b ^ 2 by
        dsimp only [c_fac]
        rw [← Real.rpow_mul hb2_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one],
      ← Real.rpow_mul (norm_nonneg _),
      show -(2 / p) * p = (-2 : ℝ) by field_simp [hp0.ne'],
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      ← sq, mul_assoc, ← div_eq_mul_inv]
  set F : ℝ → ℝ := fun u ↦ ‖f ((R : ℂ) * Complex.exp (Complex.I * (u : ℂ)))‖ ^ p
  have hF_cont : Continuous F := by
    refine ((f.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))) fun u ↦
        real_mul_exp_mem_ball hR0.le hR1 u).norm).rpow_const fun _ ↦ Or.inr hp0.le
  have hsub_int : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p =
      ∫ u in (0 : ℝ)..(2 * Real.pi), F u := by
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p
        = ∫ t in (0 : ℝ)..(2 * Real.pi), (F ∘ φ) t * k t :=
          intervalIntegral.integral_congr fun t _ ↦ hG_rpow t
      _ = ∫ u in φ 0..φ (2 * Real.pi), F u :=
          intervalIntegral.integral_comp_mul_deriv
            (fun t _ ↦ hφ_deriv t) hk_cont.continuousOn hF_cont
      _ = ∫ u in (0 : ℝ)..(2 * Real.pi), F u := by rw [hφ0, hφ2pi]
  have hpow_le : (‖f (r₀ : ℂ)‖ * c_fac) ^ p ≤ ‖f‖ ^ p := by
    calc (‖f (r₀ : ℂ)‖ * c_fac) ^ p = ‖G 0‖ ^ p := by rw [hG0_norm]
      _ = ‖Real.circleAverage G 0 1‖ ^ p := by rw [hmv]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p :=
          norm_circleAverage_rpow_le G (hG_diff_cl.continuousOn.mono sphere_subset_closedBall)
      _ = radialMean p f R := by rw [hsub_int, radialMean_eq_intervalIntegral]
      _ ≤ ‖f‖ ^ p := radialMean_le_norm_rpow f ⟨hR0.le, hR1⟩
  calc ‖f (r₀ : ℂ)‖ * c_fac = ((‖f (r₀ : ℂ)‖ * c_fac) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (mul_nonneg (norm_nonneg _) hc_pos.le), mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ (‖f‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) hc_pos.le) p) hpow_le
          (by positivity)
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Sharp interior point-evaluation bound in `DiskHardySpace p` ($1 \le p < \infty$):
for every `f : DiskHardySpace p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖`. -/
theorem norm_eval_le (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set r₀ : ℝ := ‖z‖
  have hr₀ : 0 ≤ r₀ := norm_nonneg z
  set u : ℂ := Complex.exp (Complex.I * (Complex.arg z : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [mul_comm Complex.I (Complex.arg z : ℂ), Complex.norm_exp_ofReal_mul_I]
  have huz : u * (r₀ : ℂ) = z := by
    dsimp only [u, r₀]
    rw [mul_comm, mul_comm Complex.I (Complex.arg z : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  set gfun : ℂ → ℂ := fun w ↦ f (u * w)
  have hg_diff : DifferentiableOn ℂ gfun (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp hw
  have hg_hb : SatisfiesHardyBound p gfun :=
    (satisfiesHardyBound_iff p gfun).mpr ⟨‖f‖ ^ p, fun r hr ↦ by
      rw [radialMean_rotate]; exact radialMean_le_norm_rpow f hr⟩
  set g : DiskHardySpace p := mkOfDifferentiableOn gfun hg_diff hg_hb
  have hg_norm : ‖g‖ ≤ ‖f‖ := by
    refine norm_le_of_forall_radialMean_le g (norm_nonneg f) fun r hr ↦ ?_
    have hmean_eq : radialMean p g r = radialMean p gfun r := by
      rw [radialMean_eq_intervalIntegral, radialMean_eq_intervalIntegral]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mkOfDifferentiableOn_apply_of_mem hg_diff hg_hb (real_mul_exp_mem_ball hr.1 hr.2 θ)]
    rw [hmean_eq, radialMean_rotate]
    exact radialMean_le_norm_rpow f hr
  have hg_r0 : g (r₀ : ℂ) = f z := by
    have hr0_ball : (r₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₀]; exact hz1
    rw [mkOfDifferentiableOn_apply_of_mem hg_diff hg_hb hr0_ball]
    dsimp only [gfun]; rw [huz]
  have hprod_le : ‖f z‖ * (1 - r₀ ^ 2) ^ (1 / p) ≤ ‖f‖ := by
    have hlim : Tendsto (fun R : ℝ ↦ ‖g (r₀ : ℂ)‖ * (1 - (r₀ / R) ^ 2) ^ (1 / p))
        (𝓝[<] (1 : ℝ)) (𝓝 (‖g (r₀ : ℂ)‖ * (1 - r₀ ^ 2) ^ (1 / p))) := by
      have hdiv : Tendsto (fun R : ℝ ↦ r₀ / R) (𝓝[<] (1 : ℝ)) (𝓝 r₀) := by
        have h1 : Tendsto (fun R : ℝ ↦ r₀ / R) (𝓝[<] (1 : ℝ)) (𝓝 (r₀ / 1)) :=
          tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
        rwa [div_one] at h1
      exact tendsto_const_nhds.mul
        ((tendsto_const_nhds.sub (hdiv.pow 2)).rpow_const (Or.inl h1z2_pos.ne'))
    rw [← hg_r0]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hz1] with R ⟨hr₀R, hR1⟩
    exact (norm_eval_real_le_of_radius g hr₀ hr₀R hR1).trans hg_norm
  have hmul : (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * (1 - ‖z‖ ^ 2) ^ (1 / p) = 1 := by
    rw [← Real.rpow_add h1z2_pos, neg_add_cancel, Real.rpow_zero]
  calc ‖f z‖ = (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * (‖f z‖ * (1 - ‖z‖ ^ 2) ^ (1 / p)) := by
        calc ‖f z‖ = ‖f z‖ * 1 := (mul_one _).symm
          _ = ‖f z‖ * ((1 - ‖z‖ ^ 2) ^ (-(1 / p)) * (1 - ‖z‖ ^ 2) ^ (1 / p)) := by rw [hmul]
          _ = (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * (‖f z‖ * (1 - ‖z‖ ^ 2) ^ (1 / p)) := by ring
    _ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖ :=
        mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg h1z2_pos.le _)

/-- Sharp operator-norm bound for interior point evaluation `evalCLM p z hz` on `DiskHardySpace p`
($1 \le p < \infty$): `‖evalCLM p z hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p))`. -/
theorem norm_evalCLM_le (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖evalCLM p z hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / p)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg h1z2_pos.le _)
    fun f ↦ norm_eval_le f hz

end SharpEval

section BoundaryRadialMean

variable {p : ℝ} [Fact (1 ≤ p)]

/-- If `f : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and continuous on
`Metric.closedBall (0 : ℂ) 1`, then every interior radial $L^p$ mean (`r ∈ [0, 1)`) is bounded by
the boundary mean `radialMean p f 1`. -/
theorem radialMean_le_radialMean_one_of_continuousOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p f r ≤ radialMean p f 1 := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  have hlim_int : Tendsto
      (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)) := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ p)
      ?_ ?_ (integrable_const (M ^ p)) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
      exact (((hfc.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦
          real_mul_exp_mem_closedBall hs0.le hs1.le θ).norm).rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (hM _ (real_mul_exp_mem_closedBall hs0.le hs1.le θ)) hp0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hpt : Tendsto (fun s : ℝ ↦ (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          (𝓝[<] (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).mul tendsto_const_nhds
      have hmaps : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ),
          (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
        exact real_mul_exp_mem_closedBall hs0.le hs1.le θ
      have hf_lim : Tendsto (fun s : ℝ ↦ f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          (𝓝[<] (1 : ℝ)) (𝓝 (f (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
        (hfc _ (real_mul_exp_mem_closedBall zero_le_one le_rfl θ)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt hmaps)
      exact (hf_lim.norm).rpow_const (Or.inr hp0.le)
  have hlim_mean : Tendsto (fun s : ℝ ↦ radialMean p f s) (𝓝[<] (1 : ℝ))
      (𝓝 (radialMean p f 1)) := by
    simp_rw [radialMean_eq_intervalIntegral]; exact hlim_int.const_mul (2 * Real.pi)⁻¹
  refine ge_of_tendsto hlim_mean ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with s ⟨hrs, hs1⟩
  exact radialMean_mono hp0 hf hr.1 hrs.le hs1

/-- Any function holomorphic on `Metric.ball (0 : ℂ) 1` and continuous on
`Metric.closedBall (0 : ℂ) 1` satisfies `SatisfiesHardyBound p f`. -/
theorem satisfiesHardyBound_of_continuousOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    SatisfiesHardyBound p f :=
  (satisfiesHardyBound_iff p f).mpr
    ⟨radialMean p f 1, fun _ hr ↦ radialMean_le_radialMean_one_of_continuousOn hf hfc hr⟩

/-- For `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` and continuous on
`Metric.closedBall (0 : ℂ) 1`, the $p$-th power of the `DiskHardySpace p` norm of
`mkOfDifferentiableOn f hf hb` is at most `radialMean p f 1`. -/
theorem norm_rpow_le_radialMean_one_of_continuousOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hb : SatisfiesHardyBound p f := satisfiesHardyBound_of_continuousOn hf hfc) :
    ‖mkOfDifferentiableOn f hf hb‖ ^ p ≤ radialMean p f 1 := by
  rw [norm_rpow_eq_iSup]
  refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
  have hmean_eq : radialMean p (mkOfDifferentiableOn f hf hb) r = radialMean p f r := by
    rw [radialMean_eq_intervalIntegral, radialMean_eq_intervalIntegral]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mkOfDifferentiableOn_apply_of_mem hf hb (real_mul_exp_mem_ball hr.1 hr.2 θ)]
  rw [hmean_eq]
  exact radialMean_le_radialMean_one_of_continuousOn hf hfc hr

end BoundaryRadialMean

end Complex.DiskHardySpace

/-! ### Section 2: Power-Weighted Series Lower Bound -/

namespace Real

/-- Elementary power-weighted geometric series lower bound: for every `β > 0`, there exists `c > 0`
such that for all `t ∈ [1 / 2, 1)`, the series `∑' k : ℕ, (k + 1 : ℝ) ^ (β - 1) * t ^ (k + 1)`
converges and satisfies `c * (1 - t) ^ (-β) ≤ ∑' k : ℕ, (k + 1 : ℝ) ^ (β - 1) * t ^ (k + 1)`. -/
theorem exists_pos_mul_rpow_le_tsum_rpow_mul_pow {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1,
      Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1)) ∧
        c * (1 - t) ^ (-β) ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) := by
  set c : ℝ := min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) * (2 : ℝ) ^ (-β) * (1 / 16 : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun t ⟨ht_lo, ht_hi⟩ ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_hi
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1)) := by
    set m : ℕ := Nat.ceil (max (β - 1) 0)
    have hpow_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ m) * t ^ (k + 1)) := by
      have h0 := (summable_pow_mul_geometric_of_norm_lt_one m
        (r := t) (by rw [Real.norm_of_nonneg ht0]; exact ht_hi))
      have h1 := (summable_nat_add_iff 1).mpr h0
      simpa [Nat.cast_add, Nat.cast_one] using h1
    refine hpow_sum.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (pow_nonneg ht0 _)) fun k ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 _)
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc ((k + 1 : ℝ) ^ (β - 1)) ≤ (k + 1 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 ((le_max_left _ _).trans (Nat.le_ceil _))
      _ = (k + 1 : ℝ) ^ m := Real.rpow_natCast _ m
  refine ⟨hsum, ?_⟩
  set N : ℕ := Nat.floor (1 / (1 - t))
  have hN_ge2 : 2 ≤ N := by
    refine Nat.le_floor ?_
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, le_div_iff₀ h1t_pos]; linarith
  have hN_le : (N : ℝ) ≤ 1 / (1 - t) := Nat.floor_le (by positivity)
  have hN_ge_half : (1 / 2 : ℝ) * (1 - t)⁻¹ ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (1 - t)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div h1t_pos]; linarith
    have h2 : 1 / (1 - t) = (1 - t)⁻¹ := one_div _
    linarith [Nat.sub_one_lt_floor (1 / (1 - t))]
  have ht_pow_ge : ∀ k ∈ Finset.range N, (1 / 16 : ℝ) ≤ t ^ (k + 1) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hk1_le : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
    have hlog_ge : -2 * (1 - t) ≤ Real.log t := by
      have h1 : Real.log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
      rw [one_div, Real.log_inv] at h1
      have h2 : t⁻¹ - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
      have h3 : (1 - t) / t ≤ 2 * (1 - t) := by
        rw [div_le_iff₀ ht_pos]; nlinarith
      linarith
    have hexp_ge : (-2 : ℝ) ≤ ((k + 1 : ℝ) * Real.log t) := by
      have hk1_1t : (k + 1 : ℝ) * (1 - t) ≤ 1 := by
        calc (k + 1 : ℝ) * (1 - t) ≤ (N : ℝ) * (1 - t) :=
              mul_le_mul_of_nonneg_right hk1_le h1t_pos.le
          _ ≤ (1 / (1 - t)) * (1 - t) := mul_le_mul_of_nonneg_right hN_le h1t_pos.le
          _ = 1 := by field_simp [h1t_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))
      linarith
    have h_exp2 : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-1 / 2 : ℝ)]
      have he1 : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have he2 : Real.exp 2 ≤ 16 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) he2
    calc (1 / 16 : ℝ) ≤ Real.exp (-2) := h_exp2
      _ ≤ Real.exp ((k + 1 : ℝ) * Real.log t) := Real.exp_le_exp.mpr hexp_ge
      _ = t ^ ((k + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_def_of_pos ht_pos, mul_comm]; norm_cast
      _ = t ^ (k + 1) := Real.rpow_natCast t (k + 1)
  have hsum_range_le :
      ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) ≤
        ∑' k : ℕ, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) :=
    hsum.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg ht0 _)
  have hfactor :
      (1 / 16 : ℝ) * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) ≤
        ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ht_pow_ge k hk) (Real.rpow_nonneg (by positivity) _)
  have hlower_rpow :
      min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) * (N : ℝ) ^ β ≤
        ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) := by
    rcases le_or_gt β 1 with hβ1 | hβ1
    · have hterm : ∀ k ∈ Finset.range N, (N : ℝ) ^ (β - 1) ≤ (k + 1 : ℝ) ^ (β - 1) := fun k hk ↦
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (sub_nonpos.mpr hβ1)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) * (N : ℝ) ^ β
          ≤ 1 * (N : ℝ) ^ β := mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (by norm_num)) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) * (N : ℝ) ^ (β - 1) := by
            rw [one_mul, ← Real.rpow_one_add' hN_pos.le (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
            congr 1; ring
        _ = ∑ _k ∈ Finset.range N, (N : ℝ) ^ (β - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (β - 1) := Finset.sum_le_sum hterm
    · set M : ℕ := N / 2
      have hM_le_N : M ≤ N := Nat.div_le_self N 2
      have hM_ge : (N : ℝ) / 2 ≤ (N - M : ℝ) := by
        have h1 : (N : ℕ) ≤ 2 * (N - M) := by omega
        have h2 : (N : ℝ) ≤ 2 * ((N - M : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub hM_le_N] at h2
        linarith
      have hsub_sum :
          ∑ k ∈ Finset.Ico M N, ((k + 1 : ℝ) ^ (β - 1)) ≤
            ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
          Real.rpow_nonneg (by positivity) _
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hterm : ∀ k ∈ Finset.Ico M N,
          ((N : ℝ) / 2) ^ (β - 1) ≤ (k + 1 : ℝ) ^ (β - 1) := fun k hk ↦ by
        refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.mpr hβ1.le)
        have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
        have h1 : N ≤ 2 * (k + 1) := by omega
        have h2 : (N : ℝ) ≤ 2 * (k + 1 : ℝ) := by exact_mod_cast h1
        linarith
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) * (N : ℝ) ^ β
          ≤ (1 / 2 : ℝ) ^ β * (N : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hN_pos.le _)
        _ = ((N : ℝ) / 2) ^ β := by
            rw [← Real.mul_rpow (by norm_num) hN_pos.le]; congr 1; ring
        _ = ((N : ℝ) / 2) * ((N : ℝ) / 2) ^ (β - 1) := by
            rw [← Real.rpow_one_add' (by positivity) (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
            congr 1; ring
        _ ≤ ((N - M : ℕ) : ℝ) * ((N : ℝ) / 2) ^ (β - 1) := by
            rw [Nat.cast_sub hM_le_N]
            exact mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg (by positivity) _)
        _ = ∑ _k ∈ Finset.Ico M N, ((N : ℝ) / 2) ^ (β - 1) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico M N, (k + 1 : ℝ) ^ (β - 1) := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (β - 1) := hsub_sum
  have hN_rpow : (2 : ℝ) ^ (-β) * (1 - t) ^ (-β) ≤ (N : ℝ) ^ β := by
    have h1 : ((1 / 2 : ℝ) * (1 - t)⁻¹) ^ β ≤ (N : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) hN_ge_half hβ.le
    calc (2 : ℝ) ^ (-β) * (1 - t) ^ (-β)
        = (1 / 2 : ℝ) ^ β * ((1 - t)⁻¹) ^ β := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
            Real.inv_rpow h1t_pos.le, ← Real.rpow_neg h1t_pos.le]
      _ = ((1 / 2 : ℝ) * (1 - t)⁻¹) ^ β := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ ≤ (N : ℝ) ^ β := h1
  calc c * (1 - t) ^ (-β)
      = (1 / 16 : ℝ) * (min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (-β) * (1 - t) ^ (-β))) := by dsimp only [c]; ring
    _ ≤ (1 / 16 : ℝ) * (min ((1 / 2 : ℝ) ^ β) (1 / 2 : ℝ) * (N : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_rpow (by positivity)) (by norm_num)
    _ ≤ (1 / 16 : ℝ) * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left hlower_rpow (by norm_num)
    _ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) := hfactor
    _ ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ (β - 1)) * t ^ (k + 1) := hsum_range_le

end Real

/-! ### Section 3: Abel-Summation Dirichlet-Type Kernel Bound -/

namespace Real

/-- Integral comparison bound for negative powers: for `0 ≤ α < 1` and any `M : ℕ`,
`∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) / (1 - α)`. -/
theorem sum_rpow_neg_le_div {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  induction M with
  | zero =>
    simp [Real.zero_rpow h1α_pos.ne']
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
        (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) := by
      have hint_eq : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-α) =
          (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) := by
        rw [integral_rpow (Or.inl (by linarith))]
        ring_nf
      rw [← hint_eq]
      have hle_mn : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hconst : ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-α) =
          ((m + 1 : ℕ) : ℝ) ^ (-α) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_ae_restrict hle_mn
        (continuous_const.intervalIntegrable _ _)
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ?_
      have hne0 : ∀ᵐ x ∂volume.restrict (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)), x ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with x hx hx0
      have hx_pos : 0 < x := lt_of_le_of_ne ((Nat.cast_nonneg m).trans hx.1) hx0.symm
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (neg_nonpos.mpr hα0)
    calc ((m + 1 : ℕ) : ℝ) ^ (-α) + ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-α)
        ≤ (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) +
            (m : ℝ) ^ (1 - α) / (1 - α) := add_le_add hstep ih
      _ = ((m + 1 : ℕ) : ℝ) ^ (1 - α) / (1 - α) := by ring

end Real

namespace Complex

private lemma norm_sum_exp_Icc_le (a b : ℕ) {θ : ℝ} (hθ0 : θ ≠ 0) (hθpi : |θ| ≤ Real.pi) :
    ‖∑ k ∈ Finset.Icc a b, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      Real.pi / |θ| := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, norm_zero]
    exact div_nonneg Real.pi_pos.le (abs_nonneg θ)
  push Not at hab
  set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h1ζ_lb : (2 / Real.pi) * |θ| ≤ ‖(1 : ℂ) - ζ‖ := by
    have hsq : ‖(1 : ℂ) - ζ‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      dsimp only [ζ]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at h
        linarith
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsin : (1 / Real.pi) * |θ| ≤ |Real.sin (θ / 2)| := by
      have habs : |θ / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith
      have h := Real.mul_le_sin (abs_nonneg (θ / 2)) habs
      have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
        rcases le_or_gt 0 (θ / 2) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
            (by linarith [le_abs_self θ]))]
        · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            h0.le (by linarith [neg_abs_le θ]))]
      rw [hsin_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
      linarith [show 2 / Real.pi * (|θ| / 2) = 1 / Real.pi * |θ| by ring]
    have hsq_le : ((2 / Real.pi) * |θ|) ^ 2 ≤ ‖(1 : ℂ) - ζ‖ ^ 2 := by
      rw [hsq]
      have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg θ)) hsin 2
      rw [sq_abs] at h1
      have h4 : ((2 / Real.pi) * |θ|) ^ 2 = 4 * ((1 / Real.pi) * |θ|) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) - ζ), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      (abs_nonneg θ)]
  have h1ζ_pos : 0 < ‖(1 : ℂ) - ζ‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hθ0)) h1ζ_lb
  have hgeom : ((1 : ℂ) - ζ) * ∑ k ∈ Finset.Icc a b, ζ ^ k = ζ ^ a - ζ ^ (b + 1) := by
    have hcard : Finset.Icc a b = Finset.image (fun j ↦ a + j) (Finset.range (b + 1 - a)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hcard, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    have hsplit_pow : ∑ j ∈ Finset.range (b + 1 - a), ζ ^ (a + j) =
        ζ ^ a * ∑ j ∈ Finset.range (b + 1 - a), ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ pow_add ζ a j
    rw [hsplit_pow]
    have hgs := geom_sum_mul_neg ζ (b + 1 - a)
    calc ((1 : ℂ) - ζ) * (ζ ^ a * ∑ j ∈ Finset.range (b + 1 - a), ζ ^ j)
        = ζ ^ a * ((∑ j ∈ Finset.range (b + 1 - a), ζ ^ j) * (1 - ζ)) := by ring
      _ = ζ ^ a * (1 - ζ ^ (b + 1 - a)) := by rw [hgs]
      _ = ζ ^ a - ζ ^ (a + (b + 1 - a)) := by rw [mul_sub, mul_one, ← pow_add]
      _ = ζ ^ a - ζ ^ (b + 1) := by rw [Nat.add_sub_of_le (by omega)]
  have hsum_eq : ∑ k ∈ Finset.Icc a b, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      ∑ k ∈ Finset.Icc a b, ζ ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [ζ]
    rw [← exp_natCast_mul]
    congr 1; ring
  rw [hsum_eq]
  have hnum_le : ‖ζ ^ a - ζ ^ (b + 1)‖ ≤ 2 := by
    calc ‖ζ ^ a - ζ ^ (b + 1)‖ ≤ ‖ζ ^ a‖ + ‖ζ ^ (b + 1)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_pow, hζ_norm, one_pow, one_pow]
      _ = 2 := by norm_num
  have hmul_norm : ‖(1 : ℂ) - ζ‖ * ‖∑ k ∈ Finset.Icc a b, ζ ^ k‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum_le
  calc ‖∑ k ∈ Finset.Icc a b, ζ ^ k‖ ≤ 2 / ‖(1 : ℂ) - ζ‖ :=
        (le_div_iff₀' h1ζ_pos).mpr hmul_norm
    _ ≤ 2 / ((2 / Real.pi) * |θ|) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) (abs_pos.mpr hθ0)) h1ζ_lb
    _ = Real.pi / |θ| := by field_simp [Real.pi_ne_zero, (abs_pos.mpr hθ0).ne']

private lemma abel_sum_Icc (a : ℕ → ℂ) (b : ℕ → ℂ) (m n : ℕ) (hmn : m < n) :
    ∑ k ∈ Finset.Icc (m + 1) n, a k * b k =
      a n * (∑ j ∈ Finset.Icc (m + 1) n, b j) +
        ∑ k ∈ Finset.Icc (m + 1) (n - 1),
          (a k - a (k + 1)) * (∑ j ∈ Finset.Icc (m + 1) k, b j) := by
  induction n with
  | zero => omega
  | succ r ih =>
    by_cases hmr : m = r
    · subst hmr
      simp
    · have hlt : m < r := by omega
      have hIcc1 : Finset.Icc (m + 1) (r + 1) = insert (r + 1) (Finset.Icc (m + 1) r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (m + 1) r = insert r (Finset.Icc (m + 1) (r - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : r + 1 ∉ Finset.Icc (m + 1) r := by simp
      have hnot2 : r ∉ Finset.Icc (m + 1) (r - 1) := by simp; omega
      have hstep : ∑ k ∈ Finset.Icc (m + 1) r,
            (a k - a (k + 1)) * ∑ j ∈ Finset.Icc (m + 1) k, b j =
          (a r - a (r + 1)) * ∑ j ∈ Finset.Icc (m + 1) r, b j +
            ∑ k ∈ Finset.Icc (m + 1) (r - 1),
              (a k - a (k + 1)) * ∑ j ∈ Finset.Icc (m + 1) k, b j := by
        rw [hIcc2, Finset.sum_insert hnot2, ← hIcc2]
      rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih hlt, Nat.add_sub_cancel,
        hstep]
      ring

/-- Abel-summation Dirichlet-type kernel estimate: for `0 < α < 1`, any `n : ℕ`, and any nonzero
`θ ∈ [-π, π]`,
`‖∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ ≤
  (1 / (1 - α) + 2 * Real.pi) * |θ| ^ (α - 1)`. -/
theorem norm_sum_rpow_mul_exp_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) {θ : ℝ}
    (hθ0 : θ ≠ 0) (hθpi : |θ| ≤ Real.pi) :
    ‖∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ ≤
      (1 / (1 - α) + 2 * Real.pi) * |θ| ^ (α - 1) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ0
  set M : ℕ := Nat.floor (|θ|⁻¹)
  set m : ℕ := min n M
  have hm_le_M : m ≤ M := min_le_right n M
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_Icc.mp hk1).2
    have h2 := (Finset.mem_Icc.mp hk2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead :
      ‖∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ ≤
        (1 / (1 - α)) * |θ| ^ (α - 1) := by
    have htri :
        ‖∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ ≤
          ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-α) := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
        show (k : ℂ) * (θ : ℂ) * Complex.I = ((k * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hm_r : (m : ℝ) ≤ |θ|⁻¹ :=
      (Nat.cast_le.mpr hm_le_M).trans (Nat.floor_le (inv_nonneg.mpr habs_pos.le))
    calc ‖∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
            Complex.exp ((k : ℂ) * θ * Complex.I)‖
        ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-α) := htri
      _ ≤ (m : ℝ) ^ (1 - α) / (1 - α) := Real.sum_rpow_neg_le_div hα0.le hα1 m
      _ ≤ (|θ|⁻¹) ^ (1 - α) / (1 - α) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_r h1α_pos.le) h1α_pos.le
      _ = (1 / (1 - α)) * |θ| ^ (α - 1) := by
          rw [Real.inv_rpow habs_pos.le, ← Real.rpow_neg habs_pos.le,
            show -(1 - α) = α - 1 by ring, one_div, div_eq_inv_mul]
  have htail :
      ‖∑ k ∈ Finset.Icc (m + 1) n,
          (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ ≤
        (2 * Real.pi) * |θ| ^ (α - 1) := by
    by_cases hmn : m < n
    · have hm_eq_M : m = M := by
        dsimp only [m] at hmn ⊢
        omega
      have hm1_gt : |θ|⁻¹ < ((m + 1 : ℕ) : ℝ) := by
        rw [hm_eq_M]
        exact_mod_cast Nat.lt_floor_add_one (|θ|⁻¹)
      rw [abel_sum_Icc (fun k ↦ (((k : ℝ) ^ (-α) : ℝ) : ℂ))
        (fun k ↦ Complex.exp ((k : ℂ) * θ * Complex.I)) m n hmn]
      set K : ℝ := Real.pi / |θ|
      have hK_nn : 0 ≤ K := div_nonneg Real.pi_pos.le habs_pos.le
      have hbd1 : ‖(((n : ℝ) ^ (-α) : ℝ) : ℂ) *
          ∑ j ∈ Finset.Icc (m + 1) n, Complex.exp ((j : ℂ) * θ * Complex.I)‖ ≤
          (n : ℝ) ^ (-α) * K := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        exact mul_le_mul_of_nonneg_left (norm_sum_exp_Icc_le (m + 1) n hθ0 hθpi)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have hbd2 : ‖∑ k ∈ Finset.Icc (m + 1) (n - 1),
            ((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
              ∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I)‖ ≤
          (((m + 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) * K := by
        have hstep_le : ∀ k ∈ Finset.Icc (m + 1) (n - 1),
            ‖((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
              ∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I)‖ ≤
            ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) * K := fun k hk ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have h1 := (Finset.mem_Icc.mp hk).1
            exact_mod_cast lt_of_lt_of_le (Nat.succ_pos m) h1
          have hdiff_nn : 0 ≤ (k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α) :=
            sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hk_pos
              (by exact_mod_cast Nat.le_succ k) (neg_nonpos.mpr hα0.le))
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (norm_sum_exp_Icc_le (m + 1) k hθ0 hθpi) hdiff_nn
        have htelescope : ∑ k ∈ Finset.Icc (m + 1) (n - 1),
            ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) =
            ((m + 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α) := by
          have hsub : ∀ r : ℕ, m < r →
              ∑ k ∈ Finset.Icc (m + 1) (r - 1), ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) =
              ((m + 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α) := by
            intro r hr
            induction r with
            | zero => omega
            | succ q ihq =>
              by_cases hmq : m = q
              · subst hmq; simp
              · have hlt : m < q := by omega
                have hIcc : Finset.Icc (m + 1) q = insert q (Finset.Icc (m + 1) (q - 1)) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : q ∉ Finset.Icc (m + 1) (q - 1) := by simp; omega
                rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ihq hlt]
                ring
          exact hsub n hmn
        calc ‖∑ k ∈ Finset.Icc (m + 1) (n - 1),
                ((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
                  ∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I)‖
            ≤ ∑ k ∈ Finset.Icc (m + 1) (n - 1),
                ‖((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
                  ∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc (m + 1) (n - 1),
                ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) * K :=
              Finset.sum_le_sum hstep_le
          _ = (∑ k ∈ Finset.Icc (m + 1) (n - 1),
                ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α))) * K := (Finset.sum_mul _ _ _).symm
          _ = (((m + 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) * K := by rw [htelescope]
      have hm1_rpow : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ |θ| ^ α := by
        calc ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (|θ|⁻¹) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (inv_pos.mpr habs_pos) hm1_gt.le (neg_nonpos.mpr hα0.le)
          _ = |θ| ^ α := by
              rw [Real.inv_rpow habs_pos.le, Real.rpow_neg habs_pos.le, inv_inv]
      have htotal_le :
          ((m + 1 : ℕ) : ℝ) ^ (-α) * K ≤ (2 * Real.pi) * |θ| ^ (α - 1) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ^ (-α) * K ≤ |θ| ^ α * (Real.pi / |θ|) :=
          mul_le_mul_of_nonneg_right hm1_rpow hK_nn
        have h2 : |θ| ^ α * (Real.pi / |θ|) = Real.pi * |θ| ^ (α - 1) := by
          rw [div_eq_mul_inv, Real.rpow_sub habs_pos, Real.rpow_one, div_eq_mul_inv]; ring
        have h3 : Real.pi * |θ| ^ (α - 1) ≤ (2 * Real.pi) * |θ| ^ (α - 1) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (Real.rpow_nonneg habs_pos.le _)
        exact h1.trans (h2.le.trans h3)
      calc ‖(((n : ℝ) ^ (-α) : ℝ) : ℂ) *
              (∑ j ∈ Finset.Icc (m + 1) n, Complex.exp ((j : ℂ) * θ * Complex.I)) +
              ∑ k ∈ Finset.Icc (m + 1) (n - 1),
                ((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
                  (∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I))‖
          ≤ ‖(((n : ℝ) ^ (-α) : ℝ) : ℂ) *
              (∑ j ∈ Finset.Icc (m + 1) n, Complex.exp ((j : ℂ) * θ * Complex.I))‖ +
            ‖∑ k ∈ Finset.Icc (m + 1) (n - 1),
              ((((k : ℝ) ^ (-α) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
                (∑ j ∈ Finset.Icc (m + 1) k, Complex.exp ((j : ℂ) * θ * Complex.I))‖ :=
            norm_add_le _ _
        _ ≤ (n : ℝ) ^ (-α) * K + (((m + 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) * K :=
            add_le_add hbd1 hbd2
        _ = ((m + 1 : ℕ) : ℝ) ^ (-α) * K := by ring
        _ ≤ (2 * Real.pi) * |θ| ^ (α - 1) := htotal_le
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg habs_pos.le _)
  calc ‖(∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)) +
          ∑ k ∈ Finset.Icc (m + 1) n,
            (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖
      ≤ ‖∑ k ∈ Finset.Icc 1 m, (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
          Complex.exp ((k : ℂ) * θ * Complex.I)‖ +
        ‖∑ k ∈ Finset.Icc (m + 1) n,
          (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)‖ := norm_add_le _ _
    _ ≤ (1 / (1 - α)) * |θ| ^ (α - 1) + (2 * Real.pi) * |θ| ^ (α - 1) :=
        add_le_add hhead htail
    _ = (1 / (1 - α) + 2 * Real.pi) * |θ| ^ (α - 1) := by ring

end Complex
