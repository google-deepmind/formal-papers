/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletGreen.Defs
public import PaperLib.Analysis.PDE.DirichletGreen.DivergencePotential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Unit-Ball Benchmark for Dirichlet Green Kernels

This module instantiates `PDE.IsDirichletGreenKernel` and `PDE.IsDiniDirichletGreenKernel` on the
Euclidean unit ball `B(0, 1) ⊆ ℝ^m` (`m ≥ 3`) for the negative Laplacian `L = -Δ` (`a ≡ I`) and
the explicit unit-ball Green kernel `TauCeti.ballGreenKernel m` under standard Lean axioms. It
also applies `PDE.exists_w1p0_divergence_potential_of_isDiniDirichletGreenKernel` to this
benchmark, verifying joint satisfiability of the Dini Dirichlet Green kernel hypotheses on a
non-degenerate higher-dimensional PDE domain.

## Main declarations

* `PDE.isDirichletGreenKernel_ballGreenKernel`: `TauCeti.ballGreenKernel m` is a
  Dirichlet Green kernel on `B(0, 1) ⊆ ℝ^m` (`m ≥ 3`) for `-Δ` with explicit constants
  `K₁ = (m (m - 2) ω_m)⁻¹` and `K₂ = K₁ / 3`.
* `PDE.isDiniDirichletGreenKernel_ballGreenKernel`: `TauCeti.ballGreenKernel m` is a
  Dini Dirichlet Green kernel on `B(0, 1) ⊆ ℝ^m` (`m ≥ 3`) for `-Δ` with explicit gradient and
  mixed-derivative constants `C₁ = 2 (m ω_m)⁻¹` and `C₂ = (2 m + 4) (m ω_m)⁻¹`.
* `PDE.exists_isDiniDirichletGreenKernel_unitBall`: existential witness packaging
  `isDiniDirichletGreenKernel_ballGreenKernel`.
* `PDE.exists_w1p0_divergence_potential_unitBall`: non-vacuous benchmark specialization
  of `PDE.exists_w1p0_divergence_potential_of_isDiniDirichletGreenKernel` to the unit ball.

## References

* Grigori Rozenblum, Nikolai Shirokov, *Approximation of functions on a compact set by solutions
  of elliptic equations. Quantitative results*, arXiv:2307.11219 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace PDE

section Helpers

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

private abbrev unitBallOpens (m : ℕ) : Opens (EuclideanSpace ℝ (Fin m)) :=
  ⟨Metric.ball 0 1, isOpen_ball⟩

private lemma nontrivial_euclideanSpace_of_pos_bb {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private abbrev newtonConst (m : ℕ) : ℝ :=
  ((m : ℝ) * ((m : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹

private abbrev gradConst (m : ℕ) : ℝ :=
  ((m : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹

private lemma newtonConst_pos {m : ℕ} (hm : 3 ≤ m) : 0 < newtonConst m := by
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    volume_real_unitBall_pos m
  positivity

private lemma gradConst_pos {m : ℕ} (hm : 3 ≤ m) : 0 < gradConst m := by
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    volume_real_unitBall_pos m
  positivity

private abbrev reflPoly {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1

private lemma reflPoly_comm {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    reflPoly x y = reflPoly y x := by
  dsimp only [reflPoly]
  rw [real_inner_comm x y]
  ring

private lemma reflPoly_eq_norm_sub_sq_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    reflPoly x y = ‖y - x‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real, real_inner_comm x y]
  ring

private lemma reflPoly_ge_one_sub_mul_sq {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    (1 - ‖x‖ * ‖y‖) ^ 2 ≤ reflPoly x y := by
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  linarith [show (1 - ‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + 1 by ring]

private lemma norm_sub_sq_le_reflPoly {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖y - x‖ ^ 2 ≤ reflPoly x y := by
  rw [reflPoly_eq_norm_sub_sq_add]
  have hx' : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy' : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  linarith [mul_nonneg hx' hy']

private lemma reflPoly_pos_of_lt_one {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 < reflPoly x y := by
  have hxy : ‖x‖ * ‖y‖ < 1 :=
    (mul_le_mul_of_nonneg_right hx.le (norm_nonneg y)).trans_lt (by simpa using hy)
  exact norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy.ne

private lemma norm_sq_norm_sq_smul_sub_eq {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ‖‖x‖ ^ 2 • y - x‖ ^ 2 = ‖x‖ ^ 2 * reflPoly x y := by
  calc ‖‖x‖ ^ 2 • y - x‖ ^ 2
    _ = ⟪‖x‖ ^ 2 • y - x, ‖x‖ ^ 2 • y - x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ‖x‖ ^ 2 * reflPoly x y := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm x y, RCLike.conj_to_real]
      ring

private lemma norm_norm_sq_smul_sub_eq {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    (hQ : 0 ≤ reflPoly x y) :
    ‖‖x‖ ^ 2 • y - x‖ = ‖x‖ * Real.sqrt (reflPoly x y) := by
  have hsq : ‖‖x‖ ^ 2 • y - x‖ ^ 2 = (‖x‖ * Real.sqrt (reflPoly x y)) ^ 2 := by
    rw [norm_sq_norm_sq_smul_sub_eq, mul_pow, Real.sq_sqrt hQ]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq

private lemma infDist_frontier_ball_le {m : ℕ} (hm : 3 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) :
    Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)) ≤ 1 - ‖x‖ := by
  have := nontrivial_euclideanSpace_of_pos_bb (by omega : 1 ≤ m)
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin m)) one_ne_zero]
  let z : EuclideanSpace ℝ (Fin m) :=
    if x = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖x‖⁻¹ • x
  have hz_mem : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [z, hx0]
    · simp [z, hx0, norm_smul]
  have hdist : dist x z = 1 - ‖x‖ := by
    rw [dist_eq_norm]
    by_cases hx0 : x = 0
    · simp [z, hx0]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hinv : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hx.le
      have heq : x - z = (1 - ‖x‖⁻¹) • x := by
        simp only [z, hx0, ↓reduceIte, sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hinv)]
      calc -(1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖⁻¹ * ‖x‖ - ‖x‖ := by ring
        _ = 1 - ‖x‖ := by rw [inv_mul_cancel₀ hnorm_pos.ne']
  exact (Metric.infDist_le_dist_of_mem hz_mem).trans_eq hdist

private lemma measurable_newtonianKernel_sub {m : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      newtonianKernel m (p.2 - p.1)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      newtonianKernel m (p.2 - p.1)) = fun p ↦ newtonConst m * ‖p.2 - p.1‖ ^ (2 - (m : ℝ)) := by
    funext p; exact newtonianKernel_def m (p.2 - p.1)
  rw [heq]
  exact measurable_const.mul ((continuous_snd.sub continuous_fst).norm.measurable.pow_const _)

private lemma continuous_reflPoly {m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      reflPoly p.1 p.2) := by
  fun_prop

private lemma measurable_ballGreenCorrector_uncurry {m : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ballGreenCorrector m p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ballGreenCorrector m p.1 p.2) =
      fun p ↦ newtonConst m * reflPoly p.1 p.2 ^ ((2 - (m : ℝ)) / 2) := by
    funext p; exact ballGreenCorrector_def p.1 p.2
  rw [heq]
  exact measurable_const.mul (continuous_reflPoly.measurable.pow_const _)

private lemma measurable_ballGreenKernel {m : ℕ} :
    Measurable (Function.uncurry (ballGreenKernel m)) := by
  have heq : Function.uncurry (ballGreenKernel m) = fun p : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) ↦
      newtonianKernel m (p.2 - p.1) - ballGreenCorrector m p.1 p.2 := by
    funext p; exact ballGreenKernel_def p.1 p.2
  rw [heq]
  exact measurable_newtonianKernel_sub.sub measurable_ballGreenCorrector_uncurry

private lemma ballGreenKernel_bounds {m : ℕ} (hm : 3 ≤ m)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) :
    ballGreenKernel m x y ≤ newtonConst m * ‖x - y‖ ^ (2 - (m : ℝ)) ∧
    (‖x - y‖ < Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)) / 2 →
      (newtonConst m / 3) * ‖x - y‖ ^ (2 - (m : ℝ)) ≤ ballGreenKernel m x y) := by
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hc0 : 0 < newtonConst m := newtonConst_pos hm
  have hQ_pos : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx hy
  have hcorr_nn : 0 ≤ ballGreenCorrector m x y := by
    rw [ballGreenCorrector_def]
    exact mul_nonneg hc0.le (Real.rpow_nonneg hQ_pos.le _)
  have hupper : ballGreenKernel m x y ≤ newtonConst m * ‖x - y‖ ^ (2 - (m : ℝ)) := by
    rw [ballGreenKernel_def, newtonianKernel_def, norm_sub_rev y x]
    linarith
  refine ⟨hupper, fun hnear ↦ ?_⟩
  have hdist : ‖x - y‖ < (1 - ‖x‖) / 2 :=
    hnear.trans_le (div_le_div_of_nonneg_right (infDist_frontier_ball_le hm hx) (by norm_num))
  have h1x : 2 * ‖x - y‖ < 1 - ‖x‖ := by linarith
  have h1y : ‖x - y‖ < 1 - ‖y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at this
    linarith
  have hx_sq : 2 * ‖x - y‖ < 1 - ‖x‖ ^ 2 := by
    have : 1 - ‖x‖ ≤ (1 - ‖x‖) * (1 + ‖x‖) :=
      le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg x])
    linarith [show 1 - ‖x‖ ^ 2 = (1 - ‖x‖) * (1 + ‖x‖) by ring]
  have hy_sq : ‖x - y‖ < 1 - ‖y‖ ^ 2 := by
    have : 1 - ‖y‖ ≤ (1 - ‖y‖) * (1 + ‖y‖) :=
      le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg y])
    linarith [show 1 - ‖y‖ ^ 2 = (1 - ‖y‖) * (1 + ‖y‖) by ring]
  have hQ_ge : 3 * ‖x - y‖ ^ 2 ≤ reflPoly x y := by
    rw [reflPoly_eq_norm_sub_sq_add, norm_sub_rev y x]
    have hmul : 2 * ‖x - y‖ ^ 2 ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
      have : 0 ≤ ‖x - y‖ := norm_nonneg _
      nlinarith
    linarith
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hexp_neg : (2 - (m : ℝ)) / 2 ≤ -(1 : ℝ) / 2 := by linarith
  have h3_rpow : (3 : ℝ) ^ ((2 - (m : ℝ)) / 2) ≤ 2 / 3 := by
    have h1 : (3 : ℝ) ^ ((2 - (m : ℝ)) / 2) ≤ (3 : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_neg
    have h2 : (3 : ℝ) ^ (-(1 : ℝ) / 2) = ((3 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by norm_num)]
    have h3 : (3 : ℝ) / 2 < (3 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
      norm_num
    have h4 : ((3 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ < ((3 : ℝ) / 2)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h3
    norm_num at h4
    linarith
  have hcorr_le : ballGreenCorrector m x y ≤
      (2 / 3 : ℝ) * newtonConst m * ‖x - y‖ ^ (2 - (m : ℝ)) := by
    rw [ballGreenCorrector_def]
    have hpow_le : reflPoly x y ^ ((2 - (m : ℝ)) / 2) ≤
        (3 * ‖x - y‖ ^ 2) ^ ((2 - (m : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQ_ge (by linarith)
    have hsplit : (3 * ‖x - y‖ ^ 2) ^ ((2 - (m : ℝ)) / 2) =
        (3 : ℝ) ^ ((2 - (m : ℝ)) / 2) * ‖x - y‖ ^ (2 - (m : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _)]
      congr 2; push_cast; ring
    rw [hsplit] at hpow_le
    calc newtonConst m * reflPoly x y ^ ((2 - (m : ℝ)) / 2)
      _ ≤ newtonConst m * ((3 : ℝ) ^ ((2 - (m : ℝ)) / 2) * ‖x - y‖ ^ (2 - (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le hc0.le
      _ ≤ newtonConst m * ((2 / 3 : ℝ) * ‖x - y‖ ^ (2 - (m : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h3_rpow (Real.rpow_nonneg hxy_pos.le _)) hc0.le
      _ = (2 / 3 : ℝ) * newtonConst m * ‖x - y‖ ^ (2 - (m : ℝ)) := by ring
  rw [ballGreenKernel_def, newtonianKernel_def, norm_sub_rev y x]
  linarith

private lemma hasWeakFDerivOn_ballGreenKernel {m : ℕ} (hm : 3 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) :
    HasWeakFDerivOn volume (unitBallOpens m) (ballGreenKernel m x)
      (fun y ↦ innerSL ℝ (∇ (ballGreenKernel m x) y)) := by
  have := nontrivial_euclideanSpace_of_pos_bb (by omega : 1 ≤ m)
  have hnewt0 : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
      (newtonianKernel m) (fderiv ℝ (newtonianKernel m)) :=
    hasWeakFDerivOn_newtonianKernel ⊤
  have hnewt : HasWeakFDerivOn volume (unitBallOpens m) (fun y ↦ newtonianKernel m (y - x))
      (fun y ↦ fderiv ℝ (newtonianKernel m) (y - x)) := by
    simpa [sub_eq_add_neg] using hnewt0.comp_add_right (h := -x) (Set.mapsTo_univ _ _)
  have hcorr_cd : ContDiffOn ℝ 2 (ballGreenCorrector m x) (unitBallOpens m : Set _) :=
    (harmonicOnNhd_ballGreenCorrector hx.le).contDiffOn
  have hcorr : HasWeakFDerivOn volume (unitBallOpens m) (ballGreenCorrector m x)
      (fderiv ℝ (ballGreenCorrector m x)) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hcorr_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).locallyIntegrableOn
        isOpen_ball.measurableSet)
      fun y hy ↦ (hcorr_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hy)
  have hsub : HasWeakFDerivOn volume (unitBallOpens m) (ballGreenKernel m x)
      (fun y ↦ fderiv ℝ (newtonianKernel m) (y - x) - fderiv ℝ (ballGreenCorrector m x) y) := by
    have heq : ballGreenKernel m x =
        fun y ↦ newtonianKernel m (y - x) - ballGreenCorrector m x y :=
      funext (ballGreenKernel_def x)
    rw [heq]
    exact hnewt.sub hcorr
  refine hsub.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hne
  have hyx : y ≠ x := hne
  have hQ : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx (by simpa using hy)
  have hfd_n : HasFDerivAt (fun z ↦ newtonianKernel m (z - x))
      (fderiv ℝ (newtonianKernel m) (y - x)) y := by
    have hd := (hasFDerivAt_newtonianKernel m (by omega) (sub_ne_zero.mpr hyx)).differentiableAt
    exact (hd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hfd_c : HasFDerivAt (ballGreenCorrector m x) (fderiv ℝ (ballGreenCorrector m x) y) y :=
    (hasFDerivAt_ballGreenCorrector (by omega) hQ).differentiableAt.hasFDerivAt
  have hfd_g : HasFDerivAt (ballGreenKernel m x)
      (fderiv ℝ (newtonianKernel m) (y - x) - fderiv ℝ (ballGreenCorrector m x) y) y := by
    have heq : ballGreenKernel m x =
        fun z ↦ newtonianKernel m (z - x) - ballGreenCorrector m x z :=
      funext (ballGreenKernel_def x)
    rw [heq]
    exact hfd_n.sub hfd_c
  rw [← hfd_g.fderiv]
  ext v
  simp

private lemma reproducing_ballGreenKernel {m : ℕ} (hm : 3 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1)
    (φ : 𝓓(unitBallOpens m, ℝ)) :
    ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
      matrixBilinearForm ((fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) y)
        (∇ (ballGreenKernel m x) y) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y) = φ x := by
  have hibp :=
    (hasWeakFDerivOn_ballGreenKernel hm hx).integral_laplacian_smul_eq_neg_integral_inner φ
  have hΔ := integral_laplacian_mul_ballGreenKernel (by omega) (by omega) hx.le φ
  have h1 : ∫ y, Δ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y • ballGreenKernel m x y =
      -(φ : EuclideanSpace ℝ (Fin m) → ℝ) x := by
    simpa [smul_eq_mul] using hΔ
  rw [h1] at hibp
  have h2 : ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y, ∇ (ballGreenKernel m x) y⟫_ℝ = φ x := by
    linarith
  have h2' : ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y, ∇ (ballGreenKernel m x) y⟫_ℝ = φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h2
    · intro y hy
      have hnot : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin m) → ℝ) :=
        fun hm ↦ hy (φ.tsupport_subset hm)
      have hfd0 : ∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      simp [hfd0]
  rw [← h2']
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma grad_ballGreenKernel_eq {m : ℕ} (hm : 3 ≤ m)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) :
    ∇ (ballGreenKernel m x) y =
      (-gradConst m * ‖y - x‖ ^ (-(m : ℝ))) • (y - x) +
        (gradConst m * reflPoly x y ^ (-(m : ℝ) / 2)) • (‖x‖ ^ 2 • y - x) := by
  have hQ : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx hy
  have hfd := hasFDerivAt_ballGreenKernel (n := m) (by omega) hne.symm hQ
  have hgr : ∇ (ballGreenKernel m x) y = (InnerProductSpace.toDual ℝ _).symm
      (fderiv ℝ (ballGreenKernel m x) y) := rfl
  rw [hgr, hfd.fderiv, LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp only [toDual_apply_apply, sub_apply, smul_apply, innerSL_apply_apply,
    inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  ring

private lemma norm_grad_ballGreenKernel_le {m : ℕ} (hm : 3 ≤ m)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) :
    ‖∇ (ballGreenKernel m x) y‖ ≤ (2 * gradConst m) * ‖x - y‖ ^ (1 - (m : ℝ)) := by
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : 0 < gradConst m := gradConst_pos hm
  have hQ : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [grad_ballGreenKernel_eq hm hx hy hne]
  have h1 : ‖(-gradConst m * ‖y - x‖ ^ (-(m : ℝ))) • (y - x)‖ =
      gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc1,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_sub_rev y x]
    calc gradConst m * ‖x - y‖ ^ (-(m : ℝ)) * ‖x - y‖
      _ = gradConst m * (‖x - y‖ ^ (-(m : ℝ)) * ‖x - y‖ ^ (1 : ℝ)) := by simp; ring
      _ = gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) := by
        rw [← Real.rpow_add hxy_pos]; congr 2; ring
  have h2 : ‖(gradConst m * reflPoly x y ^ (-(m : ℝ) / 2)) • (‖x‖ ^ 2 • y - x)‖ ≤
      gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc1.le (Real.rpow_nonneg hQ.le _)),
      norm_norm_sq_smul_sub_eq x y hQ.le, Real.sqrt_eq_rpow]
    have hmul_x : ‖x‖ * reflPoly x y ^ ((1 : ℝ) / 2) ≤ reflPoly x y ^ ((1 : ℝ) / 2) :=
      mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hx.le
    have hprod_pow : reflPoly x y ^ (-(m : ℝ) / 2) * reflPoly x y ^ ((1 : ℝ) / 2) =
        reflPoly x y ^ ((1 - (m : ℝ)) / 2) := by
      rw [← Real.rpow_add hQ]; congr 1; ring
    have hQ_ge : ‖x - y‖ ^ 2 ≤ reflPoly x y := by
      rw [norm_sub_rev x y]
      exact norm_sub_sq_le_reflPoly hx hy
    have hpow_le : reflPoly x y ^ ((1 - (m : ℝ)) / 2) ≤ (‖x - y‖ ^ 2) ^ ((1 - (m : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos) hQ_ge (by linarith)
    have hsq_pow : (‖x - y‖ ^ 2) ^ ((1 - (m : ℝ)) / 2) = ‖x - y‖ ^ (1 - (m : ℝ)) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]; congr 1; push_cast; ring
    calc gradConst m * reflPoly x y ^ (-(m : ℝ) / 2) * (‖x‖ * reflPoly x y ^ ((1 : ℝ) / 2))
      _ ≤ gradConst m * reflPoly x y ^ (-(m : ℝ) / 2) * reflPoly x y ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hmul_x (mul_nonneg hc1.le (Real.rpow_nonneg hQ.le _))
      _ = gradConst m * reflPoly x y ^ ((1 - (m : ℝ)) / 2) := by rw [mul_assoc, hprod_pow]
      _ ≤ gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) := by
        gcongr; exact hpow_le.trans_eq hsq_pow
  calc ‖(-gradConst m * ‖y - x‖ ^ (-(m : ℝ))) • (y - x) +
        (gradConst m * reflPoly x y ^ (-(m : ℝ) / 2)) • (‖x‖ ^ 2 • y - x)‖
    _ ≤ ‖(-gradConst m * ‖y - x‖ ^ (-(m : ℝ))) • (y - x)‖ +
        ‖(gradConst m * reflPoly x y ^ (-(m : ℝ) / 2)) • (‖x‖ ^ 2 • y - x)‖ := norm_add_le _ _
    _ ≤ gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) + gradConst m * ‖x - y‖ ^ (1 - (m : ℝ)) :=
      add_le_add h1.le h2
    _ = (2 * gradConst m) * ‖x - y‖ ^ (1 - (m : ℝ)) := by ring

private noncomputable def ballGreenMixedDerivFormulaAux (c : ℝ) {m : ℕ}
    (x y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (-c) •
    (‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) +
      (((-(m : ℝ)) * ‖y - x‖ ^ (-(m : ℝ) - 2)) • (-(innerSL ℝ (y - x)))).smulRight (y - x)) +
  c •
    (reflPoly x y ^ (-(m : ℝ) / 2) •
        (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _) +
      ((-(m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1)) •
        ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y)).smulRight (‖x‖ ^ 2 • y - x))

private lemma hasFDerivAt_gradY_ballGreenKernel_of_lt_one {m : ℕ} (hm : 3 ≤ m)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) :
    HasFDerivAt (fun z ↦ ∇ (ballGreenKernel m z) y)
      (ballGreenMixedDerivFormulaAux (gradConst m) x y) x := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hQ : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx hy
  have hsub : HasFDerivAt (fun z ↦ y - z) (-ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_sub y
  let hpow1 := (hasFDerivAt_norm_rpow_of_ne (-(m : ℝ)) hyx).comp x hsub
  have hpow1' : HasFDerivAt (fun z ↦ ‖y - z‖ ^ (-(m : ℝ)))
      ((-(m : ℝ) * ‖y - x‖ ^ (-(m : ℝ) - 2)) • (-(innerSL ℝ (y - x)))) x := by
    refine hpow1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, inner_neg_right]
  have hT1 : HasFDerivAt (fun z ↦ (-gradConst m * ‖y - z‖ ^ (-(m : ℝ))) • (y - z))
      ((-gradConst m) •
        (‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) +
          (((-(m : ℝ)) * ‖y - x‖ ^ (-(m : ℝ) - 2)) • (-(innerSL ℝ (y - x)))).smulRight
            (y - x))) x := by
    have hsm := hpow1'.smul hsub
    have hcm := hsm.const_smul (-gradConst m)
    refine hcm.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [smul_smul]
  have hP : HasFDerivAt (fun z ↦ reflPoly z y)
      ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (‖y‖ ^ 2)
    have h2 : HasFDerivAt (fun z ↦ 2 * ⟪z, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ y) x := by
      have hlin := ((innerSL ℝ y).hasFDerivAt (x := x)).const_mul (2 : ℝ)
      refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp [real_inner_comm]
    have hsubP := (h1.sub h2).add_const 1
    refine hsubP.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  have hQpow : HasFDerivAt (fun z ↦ reflPoly z y ^ (-(m : ℝ) / 2))
      ((-(m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1)) •
        ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y)) x :=
    HasFDerivAt.rpow_const hP (Or.inl hQ.ne')
  have hV : HasFDerivAt (fun z ↦ ‖z‖ ^ 2 • y - z)
      (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.smul_const y).sub
      (hasFDerivAt_id x)).congr_fderiv ?_
    ext v; simp [nsmul_eq_mul]
  have hT2 : HasFDerivAt
      (fun z ↦ (gradConst m * reflPoly z y ^ (-(m : ℝ) / 2)) • (‖z‖ ^ 2 • y - z))
      (gradConst m •
        (reflPoly x y ^ (-(m : ℝ) / 2) •
            (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _) +
          ((-(m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1)) •
            ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y)).smulRight
            (‖x‖ ^ 2 • y - x))) x := by
    have hcm := (hQpow.smul hV).const_smul (gradConst m)
    refine hcm.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [smul_smul]
  have hev : (fun z ↦ ∇ (ballGreenKernel m z) y) =ᶠ[nhds x]
      fun z ↦ (-gradConst m * ‖y - z‖ ^ (-(m : ℝ))) • (y - z) +
        (gradConst m * reflPoly z y ^ (-(m : ℝ) / 2)) • (‖z‖ ^ 2 • y - z) := by
    have hmem : (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y}) ∈ nhds x :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨by simpa using hx, hne⟩
    filter_upwards [hmem] with z ⟨hz1, hzne⟩
    exact grad_ballGreenKernel_eq hm (by simpa using hz1) hy hzne
  exact (hT1.add hT2).congr_of_eventuallyEq hev

private lemma norm_ballGreenMixedDerivFormulaAux_le {m : ℕ} (hm : 3 ≤ m)
    {c : ℝ} (hc1 : 0 < c) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) :
    ‖ballGreenMixedDerivFormulaAux c x y‖ ≤
      ((2 * (m : ℝ) + 4) * c) * ‖x - y‖ ^ (-(m : ℝ)) := by
  have := nontrivial_euclideanSpace_of_pos_bb (by omega : 1 ≤ m)
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hQ : 0 < reflPoly x y := reflPoly_pos_of_lt_one hx hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hQ_ge : ‖x - y‖ ^ 2 ≤ reflPoly x y := by
    rw [norm_sub_rev x y]
    exact norm_sub_sq_le_reflPoly hx hy
  have hQ_pow : reflPoly x y ^ (-(m : ℝ) / 2) ≤ ‖x - y‖ ^ (-(m : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos) hQ_ge
      (by linarith : -(m : ℝ) / 2 ≤ 0)
    have h2 : (‖x - y‖ ^ 2) ^ (-(m : ℝ) / 2) = ‖x - y‖ ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]; congr 1; push_cast; ring
    exact h1.trans_eq h2
  let T1 := ((-(m : ℝ)) * ‖y - x‖ ^ (-(m : ℝ) - 2)) • (-(innerSL ℝ (y - x)))
  have hT1_inner : ‖T1.smulRight (y - x)‖ ≤ (m : ℝ) * ‖x - y‖ ^ (-(m : ℝ)) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hnorm_T1 : ‖T1‖ = (m : ℝ) * ‖y - x‖ ^ (-(m : ℝ) - 2) * ‖y - x‖ := by
      rw [show T1 = ((-(m : ℝ)) * ‖y - x‖ ^ (-(m : ℝ) - 2)) • (-(innerSL ℝ (y - x))) from rfl,
        norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hnorm_T1, norm_sub_rev y x]
    have hexp : ‖x - y‖ ^ (-(m : ℝ) - 2) * (‖x - y‖ * ‖x - y‖) = ‖x - y‖ ^ (-(m : ℝ)) := by
      calc ‖x - y‖ ^ (-(m : ℝ) - 2) * (‖x - y‖ * ‖x - y‖)
        _ = ‖x - y‖ ^ (-(m : ℝ) - 2) * ‖x - y‖ ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
        _ = ‖x - y‖ ^ (-(m : ℝ)) := by rw [← Real.rpow_add hxy_pos]; congr 1; ring
    refine le_of_eq ?_
    calc (m : ℝ) * ‖x - y‖ ^ (-(m : ℝ) - 2) * ‖x - y‖ * ‖x - y‖
      _ = (m : ℝ) * (‖x - y‖ ^ (-(m : ℝ) - 2) * (‖x - y‖ * ‖x - y‖)) := by ring
      _ = (m : ℝ) * ‖x - y‖ ^ (-(m : ℝ)) := by rw [hexp]
  have hT1_id : ‖‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))‖ ≤
      ‖x - y‖ ^ (-(m : ℝ)) := by
    rw [norm_smul, norm_neg, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_sub_rev y x]
  have hPart1 : ‖(-c) •
      (‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) + T1.smulRight (y - x))‖ ≤
      ((m : ℝ) + 1) * c * ‖x - y‖ ^ (-(m : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc1]
    calc c * ‖‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) + T1.smulRight (y - x)‖
      _ ≤ c * (‖‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _)‖ +
          ‖T1.smulRight (y - x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hc1.le
      _ ≤ c * (‖x - y‖ ^ (-(m : ℝ)) + (m : ℝ) * ‖x - y‖ ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1_id hT1_inner) hc1.le
      _ = ((m : ℝ) + 1) * c * ‖x - y‖ ^ (-(m : ℝ)) := by ring
  let P' := (-(m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1)) •
    ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y)
  have hP'_norm : ‖(2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y‖ ≤
      2 * reflPoly x y ^ ((1 : ℝ) / 2) := by
    have heq : (2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y =
        (2 : ℝ) • innerSL ℝ (‖y‖ ^ 2 • x - y) := by
      ext v
      simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm,
      norm_norm_sq_smul_sub_eq y x (reflPoly_comm x y ▸ hQ.le), reflPoly_comm y x,
      Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hy.le) (by norm_num)
  have hVx_norm : ‖‖x‖ ^ 2 • y - x‖ ≤ reflPoly x y ^ ((1 : ℝ) / 2) := by
    rw [norm_norm_sq_smul_sub_eq x y hQ.le, Real.sqrt_eq_rpow]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hx.le
  have hT2_a : ‖P'.smulRight (‖x‖ ^ 2 • y - x)‖ ≤ (m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hP'_bd : ‖P'‖ ≤
        (m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2 - 1) * reflPoly x y ^ ((1 : ℝ) / 2) := by
      rw [show P' = (-(m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1)) •
          ((2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y) from rfl,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.rpow_nonneg hQ.le _)]
      calc (m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1) *
            ‖(2 * ‖y‖ ^ 2) • innerSL ℝ x - (2 : ℝ) • innerSL ℝ y‖
        _ ≤ (m : ℝ) / 2 * reflPoly x y ^ (-(m : ℝ) / 2 - 1) *
            (2 * reflPoly x y ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hP'_norm (by positivity)
        _ = (m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2 - 1) * reflPoly x y ^ ((1 : ℝ) / 2) := by ring
    calc ‖P'‖ * ‖‖x‖ ^ 2 • y - x‖
      _ ≤ ((m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2 - 1) * reflPoly x y ^ ((1 : ℝ) / 2)) *
          reflPoly x y ^ ((1 : ℝ) / 2) :=
        mul_le_mul hP'_bd hVx_norm (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * (reflPoly x y ^ (-(m : ℝ) / 2 - 1) *
          (reflPoly x y ^ ((1 : ℝ) / 2) * reflPoly x y ^ ((1 : ℝ) / 2))) := by ring
      _ = (m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2) := by
        rw [← Real.rpow_add hQ, ← Real.rpow_add hQ]
        congr 2; ring
  have hT2_b : ‖reflPoly x y ^ (-(m : ℝ) / 2) •
      (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _)‖ ≤
      3 * reflPoly x y ^ (-(m : ℝ) / 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hQ.le _)]
    have hV'_norm : ‖((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin m))‖ ≤ 3 := by
      have h1 : ‖((2 : ℝ) • innerSL ℝ x).smulRight y‖ ≤ 2 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
          Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
        nlinarith [norm_nonneg x, norm_nonneg y]
      calc ‖((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _‖
        _ ≤ ‖((2 : ℝ) • innerSL ℝ x).smulRight y‖ + ‖ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin m))‖ := norm_sub_le _ _
        _ ≤ 2 + 1 := add_le_add h1 ContinuousLinearMap.norm_id_le
        _ = 3 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hV'_norm (Real.rpow_nonneg hQ.le (-(m : ℝ) / 2))]
  have hPart2 : ‖c • (reflPoly x y ^ (-(m : ℝ) / 2) •
      (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _) +
      P'.smulRight (‖x‖ ^ 2 • y - x))‖ ≤
      ((m : ℝ) + 3) * c * ‖x - y‖ ^ (-(m : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc1]
    calc c * ‖reflPoly x y ^ (-(m : ℝ) / 2) • _ + P'.smulRight (‖x‖ ^ 2 • y - x)‖
      _ ≤ c * (‖reflPoly x y ^ (-(m : ℝ) / 2) • _‖ +
          ‖P'.smulRight (‖x‖ ^ 2 • y - x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hc1.le
      _ ≤ c * (3 * reflPoly x y ^ (-(m : ℝ) / 2) +
          (m : ℝ) * reflPoly x y ^ (-(m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hT2_b hT2_a) hc1.le
      _ = ((m : ℝ) + 3) * c * reflPoly x y ^ (-(m : ℝ) / 2) := by ring
      _ ≤ ((m : ℝ) + 3) * c * ‖x - y‖ ^ (-(m : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ_pow (by positivity)
  calc ‖ballGreenMixedDerivFormulaAux c x y‖
    _ ≤ ‖(-c) •
          (‖y - x‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) + T1.smulRight (y - x))‖ +
        ‖c • (reflPoly x y ^ (-(m : ℝ) / 2) •
          (((2 : ℝ) • innerSL ℝ x).smulRight y - ContinuousLinearMap.id ℝ _) +
          P'.smulRight (‖x‖ ^ 2 • y - x))‖ :=
      norm_add_le _ _
    _ ≤ ((m : ℝ) + 1) * c * ‖x - y‖ ^ (-(m : ℝ)) +
        ((m : ℝ) + 3) * c * ‖x - y‖ ^ (-(m : ℝ)) := add_le_add hPart1 hPart2
    _ = ((2 * (m : ℝ) + 4) * c) * ‖x - y‖ ^ (-(m : ℝ)) := by ring

private lemma continuousOn_ballGreenMixedDerivPart1 (c : ℝ) (m : ℕ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (-c) • (‖p.2 - p.1‖ ^ (-(m : ℝ)) • (-ContinuousLinearMap.id ℝ _) +
          (((-(m : ℝ)) * ‖p.2 - p.1‖ ^ (-(m : ℝ) - 2)) •
            (-(innerSL ℝ (p.2 - p.1)))).smulRight (p.2 - p.1)))
      {p | p.1 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (E × E) :=
    {p | p.1 ∈ (unitBallOpens m : Set E) ∧ p.2 ∈ (unitBallOpens m : Set E) ∧ p.1 ≠ p.2}
  have hdiff_ne : ∀ p ∈ S, p.2 - p.1 ≠ 0 := fun p hp ↦ sub_ne_zero.mpr hp.2.2.symm
  have hc_sub : Continuous (fun p : E × E ↦ p.2 - p.1) := by fun_prop
  have hc_pow1 : ContinuousOn (fun p : E × E ↦ ‖p.2 - p.1‖ ^ (-(m : ℝ) - 2)) S :=
    ContinuousOn.rpow_const hc_sub.norm.continuousOn fun p hp ↦
      Or.inl (norm_ne_zero_iff.mpr (hdiff_ne p hp))
  have hc_pow2 : ContinuousOn (fun p : E × E ↦ ‖p.2 - p.1‖ ^ (-(m : ℝ))) S :=
    ContinuousOn.rpow_const hc_sub.norm.continuousOn fun p hp ↦
      Or.inl (norm_ne_zero_iff.mpr (hdiff_ne p hp))
  have hc_sr : Continuous (fun q : StrongDual ℝ E × E ↦ q.1.smulRight q.2) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂
  have hc_in : Continuous (innerSL ℝ : E → StrongDual ℝ E) := (innerSL ℝ).continuous
  have hc_in_sub : ContinuousOn (fun p : E × E ↦ -(innerSL ℝ (p.2 - p.1))) S :=
    (hc_in.comp hc_sub).continuousOn.fun_neg
  have h1 : ContinuousOn (fun p : E × E ↦ (((-(m : ℝ)) * ‖p.2 - p.1‖ ^ (-(m : ℝ) - 2)) •
      (-(innerSL ℝ (p.2 - p.1)))).smulRight (p.2 - p.1)) S :=
    hc_sr.comp_continuousOn
      (((continuousOn_const.fun_mul hc_pow1).fun_smul hc_in_sub).prodMk hc_sub.continuousOn)
  have h2 : ContinuousOn (fun p : E × E ↦ ‖p.2 - p.1‖ ^ (-(m : ℝ)) •
      (-ContinuousLinearMap.id ℝ E)) S :=
    hc_pow2.fun_smul continuousOn_const
  exact (h2.fun_add h1).fun_const_smul (-c)

private lemma continuousOn_ballGreenMixedDerivPart2 (c : ℝ) (m : ℕ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        c • (reflPoly p.1 p.2 ^ (-(m : ℝ) / 2) •
            (((2 : ℝ) • innerSL ℝ p.1).smulRight p.2 - ContinuousLinearMap.id ℝ _) +
          ((-(m : ℝ) / 2 * reflPoly p.1 p.2 ^ (-(m : ℝ) / 2 - 1)) •
            ((2 * ‖p.2‖ ^ 2) • innerSL ℝ p.1 - (2 : ℝ) • innerSL ℝ p.2)).smulRight
            (‖p.1‖ ^ 2 • p.2 - p.1)))
      {p | p.1 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (E × E) :=
    {p | p.1 ∈ (unitBallOpens m : Set E) ∧ p.2 ∈ (unitBallOpens m : Set E) ∧ p.1 ≠ p.2}
  have hQ_ne : ∀ p ∈ S, reflPoly p.1 p.2 ≠ 0 := fun p hp ↦
    (reflPoly_pos_of_lt_one (by simpa using hp.1) (by simpa using hp.2.1)).ne'
  have hc_Q : Continuous (fun p : E × E ↦ reflPoly p.1 p.2) := continuous_reflPoly
  have hc_Qpow1 : ContinuousOn (fun p : E × E ↦ reflPoly p.1 p.2 ^ (-(m : ℝ) / 2 - 1)) S :=
    ContinuousOn.rpow_const hc_Q.continuousOn fun p hp ↦ Or.inl (hQ_ne p hp)
  have hc_Qpow2 : ContinuousOn (fun p : E × E ↦ reflPoly p.1 p.2 ^ (-(m : ℝ) / 2)) S :=
    ContinuousOn.rpow_const hc_Q.continuousOn fun p hp ↦ Or.inl (hQ_ne p hp)
  have hc_sr : Continuous (fun q : StrongDual ℝ E × E ↦ q.1.smulRight q.2) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂
  have hc_in : Continuous (innerSL ℝ : E → StrongDual ℝ E) := (innerSL ℝ).continuous
  have hc_in1 : Continuous (fun p : E × E ↦ innerSL ℝ p.1) := hc_in.comp continuous_fst
  have hc_in2 : Continuous (fun p : E × E ↦ innerSL ℝ p.2) := hc_in.comp continuous_snd
  have hc_V : Continuous (fun p : E × E ↦ ‖p.1‖ ^ 2 • p.2 - p.1) := by fun_prop
  have hc_P' : ContinuousOn (fun p : E × E ↦
      (2 * ‖p.2‖ ^ 2) • innerSL ℝ p.1 - (2 : ℝ) • innerSL ℝ p.2) S := by
    have h1 : Continuous (fun p : E × E ↦ 2 * ‖p.2‖ ^ 2) := by fun_prop
    exact (h1.continuousOn.fun_smul hc_in1.continuousOn).fun_sub
      (hc_in2.continuousOn.fun_const_smul (2 : ℝ))
  have h3_sc :
      ContinuousOn (fun p : E × E ↦ -(m : ℝ) / 2 * reflPoly p.1 p.2 ^ (-(m : ℝ) / 2 - 1)) S :=
    continuousOn_const.fun_mul hc_Qpow1
  have h3_dual : ContinuousOn (fun p : E × E ↦
      (-(m : ℝ) / 2 * reflPoly p.1 p.2 ^ (-(m : ℝ) / 2 - 1)) •
      ((2 * ‖p.2‖ ^ 2) • innerSL ℝ p.1 - (2 : ℝ) • innerSL ℝ p.2)) S :=
    h3_sc.fun_smul hc_P'
  have h3 : ContinuousOn (fun p : E × E ↦
      ((-(m : ℝ) / 2 * reflPoly p.1 p.2 ^ (-(m : ℝ) / 2 - 1)) •
      ((2 * ‖p.2‖ ^ 2) • innerSL ℝ p.1 - (2 : ℝ) • innerSL ℝ p.2)).smulRight
      (‖p.1‖ ^ 2 • p.2 - p.1)) S :=
    hc_sr.comp_continuousOn (h3_dual.prodMk hc_V.continuousOn)
  have h4_in : Continuous (fun p : E × E ↦ ((2 : ℝ) • innerSL ℝ p.1).smulRight p.2) :=
    hc_sr.comp ((hc_in1.const_smul (2 : ℝ)).prodMk continuous_snd)
  have h4_sub : Continuous (fun p : E × E ↦
      ((2 : ℝ) • innerSL ℝ p.1).smulRight p.2 - ContinuousLinearMap.id ℝ E) :=
    h4_in.sub continuous_const
  have h4 : ContinuousOn (fun p : E × E ↦ reflPoly p.1 p.2 ^ (-(m : ℝ) / 2) •
      (((2 : ℝ) • innerSL ℝ p.1).smulRight p.2 - ContinuousLinearMap.id ℝ E)) S :=
    hc_Qpow2.fun_smul h4_sub.continuousOn
  exact (h4.fun_add h3).fun_const_smul c

private lemma continuousOn_ballGreenMixedDerivFormulaAux (c : ℝ) (m : ℕ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        ballGreenMixedDerivFormulaAux c p.1 p.2)
      {p | p.1 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} :=
  (continuousOn_ballGreenMixedDerivPart1 c m).fun_add
    (continuousOn_ballGreenMixedDerivPart2 c m)

private lemma continuousOn_gradY_ballGreenKernel_aux (c : ℝ) (m : ℕ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (-c * ‖p.2 - p.1‖ ^ (-(m : ℝ))) • (p.2 - p.1) +
          (c * reflPoly p.1 p.2 ^ (-(m : ℝ) / 2)) • (‖p.1‖ ^ 2 • p.2 - p.1))
      {p | p.1 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (E × E) :=
    {p | p.1 ∈ (unitBallOpens m : Set E) ∧ p.2 ∈ (unitBallOpens m : Set E) ∧ p.1 ≠ p.2}
  have hdiff_ne : ∀ p ∈ S, p.2 - p.1 ≠ 0 := fun p hp ↦ sub_ne_zero.mpr hp.2.2.symm
  have hQ_ne : ∀ p ∈ S, reflPoly p.1 p.2 ≠ 0 := fun p hp ↦
    (reflPoly_pos_of_lt_one (by simpa using hp.1) (by simpa using hp.2.1)).ne'
  have hc_sub : Continuous (fun p : E × E ↦ p.2 - p.1) := by fun_prop
  have hc_Q : Continuous (fun p : E × E ↦ reflPoly p.1 p.2) := continuous_reflPoly
  have hc_V : Continuous (fun p : E × E ↦ ‖p.1‖ ^ 2 • p.2 - p.1) := by fun_prop
  have hc_pow : ContinuousOn (fun p : E × E ↦ ‖p.2 - p.1‖ ^ (-(m : ℝ))) S :=
    ContinuousOn.rpow_const hc_sub.norm.continuousOn fun p hp ↦
      Or.inl (norm_ne_zero_iff.mpr (hdiff_ne p hp))
  have hc_Qpow : ContinuousOn (fun p : E × E ↦ reflPoly p.1 p.2 ^ (-(m : ℝ) / 2)) S :=
    ContinuousOn.rpow_const hc_Q.continuousOn fun p hp ↦ Or.inl (hQ_ne p hp)
  exact ((continuousOn_const.mul hc_pow).smul hc_sub.continuousOn).add
    ((continuousOn_const.mul hc_Qpow).smul hc_V.continuousOn)

private lemma continuousOn_gradY_ballGreenKernel {m : ℕ} (hm : 3 ≤ m) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        ∇ (ballGreenKernel m p.1) p.2)
      {p | p.1 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} := by
  refine (continuousOn_gradY_ballGreenKernel_aux (gradConst m) m).congr fun p hp ↦ ?_
  exact grad_ballGreenKernel_eq hm (by simpa using hp.1) (by simpa using hp.2.1) hp.2.2

private lemma exists_closedBall_subset_ball_of_testFunction {m : ℕ}
    (ψ : 𝓓(unitBallOpens m, ℝ)) :
    ∃ r : ℝ, (1 / 2 : ℝ) ≤ r ∧ r < 1 ∧
      tsupport (ψ : EuclideanSpace ℝ (Fin m) → ℝ) ⊆ Metric.closedBall 0 r := by
  let K := tsupport (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < 1 := by simpa using ψ.tsupport_subset hx₀K
    refine ⟨max ‖x₀‖ (1 / 2), le_max_right _ _, max_lt hx₀_lt (by norm_num), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hx₀max hy).trans (le_max_left _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, le_rfl, by norm_num, fun y hy ↦ by simp [K, hne] at hy⟩

private lemma correctorPotential_contDiffOn {m : ℕ} (hm : 3 ≤ m)
    (ψ : 𝓓(unitBallOpens m, ℝ)) :
    ∃ r R : ℝ, (1 / 2 : ℝ) ≤ r ∧ r < 1 ∧ 1 < R ∧ R * r < 1 ∧
      tsupport (ψ : EuclideanSpace ℝ (Fin m) → ℝ) ⊆ Metric.closedBall 0 r ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R,
        Integrable (fun y ↦ ballGreenCorrector m x y * ψ y)
          (volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))))) ∧
      ContDiffOn ℝ 1
        (fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
          ballGreenCorrector m x y * ψ y)
        (Metric.ball 0 R) := by
  obtain ⟨r, hr_ge, hr_lt, hr_sub⟩ := exists_closedBall_subset_ball_of_testFunction ψ
  have hr_pos : 0 < r := by linarith
  let R₂ : ℝ := (1 + r⁻¹) / 2
  have h1_lt_inv : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt
  have h1_lt_R2 : 1 < R₂ := by dsimp [R₂]; linarith
  let R₁ : ℝ := (1 + R₂) / 2
  have h1_lt_R1 : 1 < R₁ := by dsimp [R₁]; linarith
  have hR1_lt_R2 : R₁ < R₂ := by dsimp [R₁]; linarith
  have hR1_mul_r : R₁ * r < 1 := by
    have hR2r : R₂ * r = (r + 1) / 2 := by dsimp [R₂]; field_simp
    calc R₁ * r < R₂ * r := mul_lt_mul_of_pos_right hR1_lt_R2 hr_pos
      _ = (r + 1) / 2 := hR2r
      _ < 1 := by linarith
  let δ : ℝ := 1 - R₁ * r
  have hδ : 0 < δ := sub_pos.mpr hR1_mul_r
  have hQ_lb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R₁,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      δ ^ 2 ≤ reflPoly x y := by
    intro x hx y hy
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hmul : ‖x‖ * ‖y‖ ≤ R₁ * r := mul_le_mul hx.le hy (norm_nonneg _) (by positivity)
    have h1m : δ ≤ 1 - ‖x‖ * ‖y‖ := by dsimp [δ]; linarith
    exact (pow_le_pow_left₀ hδ.le h1m 2).trans (reflPoly_ge_one_sub_mul_sq x y)
  obtain ⟨Bψ, hBψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  let Bψ' : ℝ := max Bψ 0
  have hψ_bdd : ∀ y, ‖(ψ : EuclideanSpace ℝ (Fin m) → ℝ) y‖ ≤ Bψ' := fun y ↦ by
    by_cases hy : y ∈ tsupport (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    · exact (hBψ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
  have hc0 := (newtonConst_pos hm).le
  have hc1 := (gradConst_pos hm).le
  let E := EuclideanSpace ℝ (Fin m)
  let ν : Measure E := volume.restrict (unitBallOpens m : Set E)
  have hfin : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using (isBounded_ball (x := (0 : E)) (r := 1)).measure_lt_top⟩
  let F : E → E → ℝ := fun x y ↦ ballGreenCorrector m x y * ψ y
  let F' : E → E → E →L[ℝ] ℝ := fun x y ↦
    (ψ y * (-gradConst m * reflPoly x y ^ (-(m : ℝ) / 2))) •
      (‖y‖ ^ 2 • innerSL ℝ x - innerSL ℝ y)
  have hmℝ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let M₀ : ℝ := newtonConst m * (δ ^ 2) ^ ((2 - (m : ℝ)) / 2) * Bψ'
  let M₁ : ℝ := Bψ' * gradConst m * (δ ^ 2) ^ (-(m : ℝ) / 2) * (R₁ * r ^ 2 + r)
  have hF_bd : ∀ x ∈ Metric.ball (0 : E) R₁, ∀ y, ‖F x y‖ ≤ M₀ := fun x hx y ↦ by
    by_cases hy : y ∈ tsupport (ψ : E → ℝ)
    · have hQ := hQ_lb x hx y (hr_sub hy)
      have hQ_nn : 0 ≤ reflPoly x y := (sq_nonneg δ).trans hQ
      have hpow : reflPoly x y ^ ((2 - (m : ℝ)) / 2) ≤ (δ ^ 2) ^ ((2 - (m : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) hQ (by linarith)
      simp only [F, ballGreenCorrector_def, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc0]
      rw [abs_of_nonneg (Real.rpow_nonneg hQ_nn _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hc0) (hψ_bdd y) (abs_nonneg _)
        (by positivity)
    · simp only [F, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
      positivity
  have hF'_bd : ∀ x ∈ Metric.ball (0 : E) R₁, ∀ y, ‖F' x y‖ ≤ M₁ := fun x hx y ↦ by
    by_cases hy : y ∈ tsupport (ψ : E → ℝ)
    · have hyr := hr_sub hy
      have hQ := hQ_lb x hx y hyr
      have hQ_nn : 0 ≤ reflPoly x y := (sq_nonneg δ).trans hQ
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right] at hyr
      have hpow : reflPoly x y ^ (-(m : ℝ) / 2) ≤ (δ ^ 2) ^ (-(m : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) hQ (by linarith)
      have hlin_bd : ‖‖y‖ ^ 2 • innerSL ℝ x - innerSL ℝ y‖ ≤ R₁ * r ^ 2 + r := by
        have h1 : ‖‖y‖ ^ 2 • innerSL ℝ x‖ ≤ R₁ * r ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), innerSL_apply_norm]
          calc ‖y‖ ^ 2 * ‖x‖ ≤ r ^ 2 * R₁ := by gcongr
            _ = R₁ * r ^ 2 := by ring
        have h2 : ‖innerSL ℝ y‖ ≤ r := by
          rw [innerSL_apply_norm]; exact hyr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      simp only [F', norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hc1]
      rw [abs_of_nonneg (Real.rpow_nonneg hQ_nn _)]
      calc |ψ y| * (gradConst m * reflPoly x y ^ (-(m : ℝ) / 2)) *
            ‖‖y‖ ^ 2 • innerSL ℝ x - innerSL ℝ y‖
        _ ≤ Bψ' * (gradConst m * (δ ^ 2) ^ (-(m : ℝ) / 2)) * (R₁ * r ^ 2 + r) :=
          mul_le_mul
            (mul_le_mul (hψ_bdd y) (mul_le_mul_of_nonneg_left hpow hc1)
              (mul_nonneg hc1 (Real.rpow_nonneg hQ_nn _)) (le_max_right _ _))
            hlin_bd (norm_nonneg _) (by positivity)
        _ = M₁ := by ring
    · simp only [F', image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_smul, norm_zero]
      positivity
  have hmQ : ∀ x : E, Measurable (fun y : E ↦ reflPoly x y) := fun x ↦
    (((continuous_const.mul (continuous_norm.pow 2)).sub
      ((continuous_const.inner continuous_id).const_mul 2)).add continuous_const).measurable
  have hF_meas : ∀ x ∈ Metric.ball (0 : E) R₁, AEStronglyMeasurable (F x) ν := fun x _ ↦ by
    have hmF : Measurable (F x) := by
      simp only [F, ballGreenCorrector_def]
      exact (measurable_const.mul ((hmQ x).pow_const _)).mul ψ.continuous.measurable
    exact hmF.aestronglyMeasurable
  have hF'_meas : ∀ x ∈ Metric.ball (0 : E) R₁, AEStronglyMeasurable (F' x) ν := fun x _ ↦ by
    have hm1 : Measurable (fun y : E ↦ ψ y * (-gradConst m * reflPoly x y ^ (-(m : ℝ) / 2))) :=
      ψ.continuous.measurable.mul (measurable_const.mul ((hmQ x).pow_const _))
    have hm2 : Measurable (fun y : E ↦ ‖y‖ ^ 2 • innerSL ℝ x - innerSL ℝ y) :=
      ((continuous_norm.pow 2).smul continuous_const).sub (innerSL ℝ).continuous |>.measurable
    exact (hm1.smul hm2).aestronglyMeasurable
  have hF_int : ∀ x ∈ Metric.ball (0 : E) R₁, Integrable (F x) ν := fun x hx ↦
    (integrable_const M₀).mono' (hF_meas x hx) (ae_of_all _ fun y ↦ hF_bd x hx y)
  have hhasFDeriv : ∀ x ∈ Metric.ball (0 : E) R₁,
      HasFDerivAt (fun z ↦ ∫ y in (unitBallOpens m : Set E), ballGreenCorrector m z y * ψ y)
        (∫ y, F' x y ∂ν) x := fun x hx ↦ by
    have hdiff : ∀ y, ∀ z ∈ Metric.ball (0 : E) R₁, HasFDerivAt (fun w ↦ F w y) (F' z y) z := by
      intro y z hz
      by_cases hy : y ∈ tsupport (ψ : E → ℝ)
      · have hQz : 0 < reflPoly z y := lt_of_lt_of_le (sq_pos_of_pos hδ) (hQ_lb z hz y (hr_sub hy))
        have hcd := hasFDerivAt_ballGreenCorrector (n := m) (by omega) (reflPoly_comm z y ▸ hQz)
        have hcd' : HasFDerivAt (fun w ↦ ballGreenCorrector m w y)
            ((-gradConst m * reflPoly z y ^ (-(m : ℝ) / 2)) •
              (‖y‖ ^ 2 • innerSL ℝ z - innerSL ℝ y)) z := by
          have heq : (fun w ↦ ballGreenCorrector m w y) = fun w ↦ ballGreenCorrector m y w :=
            funext fun w ↦ ballGreenCorrector_comm w y
          rw [heq]
          refine hcd.congr_fderiv ?_
          ext v
          simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
            reflPoly_comm y z]
        have hmul := hcd'.mul_const (ψ y)
        refine hmul.congr_fderiv ?_
        ext v
        simp only [F', smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      · have h0 : ∀ w, F w y = 0 := fun w ↦ by simp [F, image_eq_zero_of_notMem_tsupport hy]
        have h0' : F' z y = 0 := by simp [F', image_eq_zero_of_notMem_tsupport hy]
        rw [show (fun w ↦ F w y) = fun _ ↦ (0 : ℝ) from funext h0, h0']
        exact hasFDerivAt_const 0 z
    have hball : Metric.ball (0 : E) R₁ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (bound := fun _ ↦ M₁)
      hball ((isOpen_ball.eventually_mem hx).mono fun z hz ↦ hF_meas z hz) (hF_int x hx)
      (hF'_meas x hx) (ae_of_all _ fun y z hz ↦ hF'_bd z hz y)
      (integrable_const M₁) (ae_of_all _ fun y z hz ↦ hdiff y z hz)
  have hcont_fd : ContinuousOn (fun x ↦ ∫ y, F' x y ∂ν) (Metric.ball (0 : E) R₁) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M₁)
      (fun x hx ↦ hF'_meas x hx) (fun x hx ↦ ae_of_all _ fun y ↦ hF'_bd x hx y)
      (integrable_const M₁) (ae_of_all _ fun y x hx ↦ ?_)
    by_cases hy : y ∈ tsupport (ψ : E → ℝ)
    · have hcont_on : ContinuousOn (fun z ↦ F' z y) (Metric.ball (0 : E) R₁) := by
        have hQ_cont : ContinuousOn (fun z ↦ reflPoly z y) (Metric.ball (0 : E) R₁) :=
          (((continuous_norm.pow 2).mul continuous_const).sub
            ((continuous_id.inner continuous_const).const_mul 2)).add continuous_const
              |>.continuousOn
        have hQ_ne : ∀ z ∈ Metric.ball (0 : E) R₁, reflPoly z y ≠ 0 := fun z hz ↦
          (lt_of_lt_of_le (sq_pos_of_pos hδ) (hQ_lb z hz y (hr_sub hy))).ne'
        have hpow_c : ContinuousOn (fun z ↦ reflPoly z y ^ (-(m : ℝ) / 2))
            (Metric.ball (0 : E) R₁) :=
          ContinuousOn.rpow_const hQ_cont fun z hz ↦ Or.inl (hQ_ne z hz)
        have hlin_c : Continuous (fun z : E ↦ ‖y‖ ^ 2 • innerSL ℝ z - innerSL ℝ y) :=
          ((innerSL ℝ).continuous.const_smul (‖y‖ ^ 2)).sub continuous_const
        exact (continuousOn_const.mul (continuousOn_const.mul hpow_c)).smul hlin_c.continuousOn
      exact hcont_on.continuousWithinAt hx
    · have h0 : (fun z ↦ F' z y) = fun _ ↦ 0 := funext fun z ↦ by
        simp [F', image_eq_zero_of_notMem_tsupport hy]
      rw [h0]
      exact continuousWithinAt_const
  have hfd_eq : ∀ x ∈ Metric.ball (0 : E) R₁,
      fderiv ℝ (fun z ↦ ∫ y in (unitBallOpens m : Set E), ballGreenCorrector m z y * ψ y) x =
        ∫ y, F' x y ∂ν := fun x hx ↦ (hhasFDeriv x hx).fderiv
  have hcd : ContDiffOn ℝ 1
      (fun x ↦ ∫ y in (unitBallOpens m : Set E), ballGreenCorrector m x y * ψ y)
      (Metric.ball 0 R₁) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hhasFDeriv x hx).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop,
      contDiffOn_zero.mpr (hcont_fd.congr fun x hx ↦ hfd_eq x hx)⟩
  exact ⟨r, R₁, hr_ge, hr_lt, h1_lt_R1, hR1_mul_r, hr_sub, hF_int, hcd⟩

private lemma integrable_laplacian_mul_ballGreenKernel_mul_test {m : ℕ} (hm : 3 ≤ m)
    (ψ η : 𝓓(unitBallOpens m, ℝ)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        Δ (η : EuclideanSpace ℝ (Fin m) → ℝ) p.1 * (ballGreenKernel m p.1 p.2 * ψ p.2))
      ((volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))))) := by
  have := nontrivial_euclideanSpace_of_pos_bb (by omega : 1 ≤ m)
  let E := EuclideanSpace ℝ (Fin m)
  let Ω := unitBallOpens m
  let ν : Measure E := volume.restrict (Ω : Set E)
  have hΔ_cont : Continuous (Δ (η : E → ℝ)) :=
    (η.contDiff.of_le (by simp)).continuous_laplacian
  obtain ⟨BΔ, hBΔ⟩ := hΔ_cont.bounded_above_of_compact_support η.hasCompactSupport.laplacian
  let BΔ' : ℝ := max BΔ 0
  have hΔ_bd : ∀ x : E, ‖Δ (η : E → ℝ) x‖ ≤ BΔ' := fun x ↦ (hBΔ x).trans (le_max_left _ _)
  obtain ⟨Bψ, hBψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  let Bψ' : ℝ := max Bψ 0
  have hψ_bd : ∀ y : E, ‖(ψ : E → ℝ) y‖ ≤ Bψ' := fun y ↦ (hBψ y).trans (le_max_left _ _)
  have hm_Δ : AEStronglyMeasurable (fun x ↦ Δ (η : E → ℝ) x) ν :=
    hΔ_cont.aestronglyMeasurable
  have hm_ker : AEStronglyMeasurable (fun p : E × E ↦ ballGreenKernel m p.1 p.2) (ν.prod ν) :=
    measurable_ballGreenKernel.aestronglyMeasurable
  have hae_off : ∀ᵐ p : E × E ∂(ν.prod ν),
      p.1 ∈ (Ω : Set E) ∧ p.2 ∈ (Ω : Set E) ∧ p.1 ≠ p.2 := by
    have hmem : ∀ᵐ p : E × E ∂(ν.prod ν), p.1 ∈ (Ω : Set E) ∧ p.2 ∈ (Ω : Set E) := by
      have hpr : ν.prod ν = (volume.prod volume).restrict ((Ω : Set E) ×ˢ (Ω : Set E)) := by
        simp [ν, Measure.prod_restrict]
      rw [hpr]
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)]
        with p hp
      exact hp
    have hne : ∀ᵐ p : E × E ∂(ν.prod ν), p.1 ≠ p.2 := by
      let diag : Set (E × E) := {p | p.1 = p.2}
      have hdiag : (volume.prod (volume : Measure E)) diag = 0 := by
        rw [Measure.prod_apply (show MeasurableSet diag from isClosed_diagonal.measurableSet)]
        have hpre : ∀ x : E, Prod.mk x ⁻¹' diag = {x} := fun x ↦ by
          ext y; simp [diag, eq_comm]
        simp_rw [hpre, measure_singleton]
        simp
      have hsub : ν.prod ν ≤ volume.prod volume :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      exact ae_mono hsub (compl_mem_ae_iff.mpr hdiag)
    filter_upwards [hmem, hne] with p ⟨hp1, hp2⟩ hne using ⟨hp1, hp2, hne⟩
  have hint_rpow : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (2 - (m : ℝ))) (ν.prod ν) := by
    have hmeas : Measurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (2 - (m : ℝ))) := by fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop)]
    set D : ℝ := Metric.diam (Ω : Set E)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hm' : -(Module.finrank ℝ E : ℝ) < 2 - (m : ℝ) := by
      simp [E]
    let C : ℝ := (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
      (D ^ ((Module.finrank ℝ E : ℝ) + (2 - (m : ℝ))) /
        ((Module.finrank ℝ E : ℝ) + (2 - (m : ℝ))))
    have hinner : ∀ x ∈ (Ω : Set E),
        ∫⁻ y in (Ω : Set E), ‖‖x - y‖ ^ (2 - (m : ℝ))‖ₑ ≤ ENNReal.ofReal C := by
      intro x hx
      have hΩ_cb : (Ω : Set E) ⊆ Metric.closedBall x D := fun y hy ↦
        Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem isBounded_ball hy hx)
      have hle_enorm : ∀ y : E, ‖‖x - y‖ ^ (2 - (m : ℝ))‖ₑ ≤ ‖x - y‖ₑ ^ (2 - (m : ℝ)) :=
        fun y ↦ by
          by_cases hxy : x = y
          · subst hxy
            rw [sub_self, norm_zero, eNorm_zero]
            rcases eq_or_ne (2 - (m : ℝ)) 0 with h0 | h0
            · simp [h0]
            · simp [Real.zero_rpow h0]
          · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
            rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (Real.rpow_nonneg hpos.le _),
              ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
      calc ∫⁻ y in (Ω : Set E), ‖‖x - y‖ ^ (2 - (m : ℝ))‖ₑ
        _ ≤ ∫⁻ y in (Ω : Set E), ‖x - y‖ₑ ^ (2 - (m : ℝ)) := lintegral_mono hle_enorm
        _ ≤ ∫⁻ y in Metric.closedBall x D, ‖x - y‖ₑ ^ (2 - (m : ℝ)) :=
          lintegral_mono_set hΩ_cb
        _ = ENNReal.ofReal C := TauCeti.setLIntegral_closedBall_enorm_sub_rpow hm' hD x
    have houter : ∫⁻ x in (Ω : Set E),
        ∫⁻ y in (Ω : Set E), ‖‖x - y‖ ^ (2 - (m : ℝ))‖ₑ ≤
        ENNReal.ofReal C * volume (Ω : Set E) := by
      calc ∫⁻ x in (Ω : Set E), ∫⁻ y in (Ω : Set E), ‖‖x - y‖ ^ (2 - (m : ℝ))‖ₑ
        _ ≤ ∫⁻ _ in (Ω : Set E), ENNReal.ofReal C := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          exact hinner x hx
        _ = ENNReal.ofReal C * volume (Ω : Set E) := setLIntegral_const _ _
    exact houter.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top isBounded_ball.measure_lt_top)
  refine (hint_rpow.const_mul (BΔ' * (newtonConst m * Bψ'))).mono'
    (hm_Δ.comp_fst.mul (hm_ker.mul ψ.continuous.aestronglyMeasurable.comp_snd)) ?_
  filter_upwards [hae_off] with p ⟨hp1, hp2, hne⟩
  have hp1' : ‖p.1‖ < 1 := by simpa [Ω] using hp1
  have hp2' : ‖p.2‖ < 1 := by simpa [Ω] using hp2
  have hG_nn : 0 ≤ ballGreenKernel m p.1 p.2 :=
    (ballGreenKernel_pos (by omega) hp1' hp2' hne.symm).le
  have hG_le := (ballGreenKernel_bounds hm hp1' hp2' hne).1
  have hrhs_nn : 0 ≤ newtonConst m * ‖p.1 - p.2‖ ^ (2 - (m : ℝ)) :=
    mul_nonneg (newtonConst_pos hm).le (Real.rpow_nonneg (norm_nonneg _) _)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG_nn]
  calc |Δ (η : E → ℝ) p.1| * (ballGreenKernel m p.1 p.2 * |ψ p.2|)
    _ ≤ BΔ' * ((newtonConst m * ‖p.1 - p.2‖ ^ (2 - (m : ℝ))) * Bψ') :=
      mul_le_mul (hΔ_bd p.1)
        (mul_le_mul hG_le (hψ_bd p.2) (abs_nonneg _) hrhs_nn)
        (mul_nonneg hG_nn (abs_nonneg _)) (le_max_right _ _)
    _ = (BΔ' * (newtonConst m * Bψ')) * ‖p.1 - p.2‖ ^ (2 - (m : ℝ)) := by ring

private lemma ballGreenPotential_exists_w1p0 {m : ℕ} (hm : 3 ≤ m)
    (ψ : 𝓓(unitBallOpens m, ℝ)) :
    ∃ u : W1p0 volume (unitBallOpens m) 2,
      (W1p.value (u : W1p volume (unitBallOpens m) 2)
        =ᵐ[volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m)))]
          fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
            ballGreenKernel m x y * ψ y) ∧
      (W1p.gradient (u : W1p volume (unitBallOpens m) 2)
        =ᵐ[volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m)))]
          ∇ (fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
            ballGreenKernel m x y * ψ y)) ∧
      HasWeakFDerivOn volume (unitBallOpens m)
        (fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
          ballGreenKernel m x y * ψ y)
        (fderiv ℝ (fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
          ballGreenKernel m x y * ψ y)) := by
  have := nontrivial_euclideanSpace_of_pos_bb (by omega : 1 ≤ m)
  let E := EuclideanSpace ℝ (Fin m)
  let Ω := unitBallOpens m
  let ν : Measure E := volume.restrict (Ω : Set E)
  have hfin : IsFiniteMeasure ν :=
    ⟨by simpa [ν, Ω] using (isBounded_ball (x := (0 : E)) (r := 1)).measure_lt_top⟩
  let u_ψ : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ballGreenKernel m x y * ψ y
  let w_corr : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ballGreenCorrector m x y * ψ y
  obtain ⟨r, R, hr_ge, hr_lt, h1_lt_R, hRr, hr_sub, hcorr_int, hw_cd⟩ :=
    correctorPotential_contDiffOn hm ψ
  have hconv_cd : ContDiff ℝ 1 (newtonianKernel m ⋆ (ψ : E → ℝ)) :=
    contDiff_newtonianKernel_convolution (k := (1 : ℕ∞)) (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport
  have hu_eq_diff : ∀ x ∈ Metric.ball (0 : E) R,
      u_ψ x = (newtonianKernel m ⋆ (ψ : E → ℝ)) x - w_corr x := fun x hx ↦ by
    have hni : Integrable (fun y ↦ newtonianKernel m (y - x) * ψ y) ν := by
      let g : E → ℝ := fun y ↦ ψ (y + x)
      have hg_cont : Continuous g := ψ.continuous.comp (continuous_id.add continuous_const)
      have hg_cpt : HasCompactSupport g :=
        ψ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight x)
      have hint := ((locallyIntegrable_newtonianKernel m).integrable_smul_right_of_hasCompactSupport
        hg_cont hg_cpt).comp_sub_right x
      have hint' : Integrable (fun y ↦ newtonianKernel m (y - x) * ψ y) volume := by
        simpa [g, smul_eq_mul] using hint
      exact hint'.restrict
    have hconv_eq : (newtonianKernel m ⋆ (ψ : E → ℝ)) x =
        ∫ y in (Ω : Set E), newtonianKernel m (y - x) * ψ y := by
      rw [convolution_lsmul_swap,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))]
      · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [smul_eq_mul, newtonianKernel_sub_comm]
      · intro y hy
        rw [show ψ y = 0 from ψ.zero_on_compl hy, smul_zero]
    have hsub_fn : (fun y ↦ ballGreenKernel m x y * ψ y) =
        fun y ↦ newtonianKernel m (y - x) * ψ y - ballGreenCorrector m x y * ψ y := by
      ext y; rw [ballGreenKernel_def, sub_mul]
    dsimp [u_ψ, w_corr]
    rw [hsub_fn, integral_sub hni (hcorr_int x hx), hconv_eq]
  have hu_cd : ContDiffOn ℝ 1 u_ψ (Metric.ball 0 R) :=
    ((hconv_cd.contDiffOn).sub hw_cd).congr fun x hx ↦ hu_eq_diff x hx
  have hcb_sub : Metric.closedBall (0 : E) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball h1_lt_R
  have hu_cont_cb : ContinuousOn u_ψ (closure (Ω : Set E)) := by
    rw [show (Ω : Set E) = Metric.ball 0 1 from rfl, closure_ball 0 one_ne_zero]
    exact hu_cd.continuousOn.mono hcb_sub
  have hu_zero_fr : ∀ x ∈ frontier (Ω : Set E), u_ψ x = 0 := by
    intro x hx
    rw [show (Ω : Set E) = Metric.ball 0 1 from rfl, frontier_ball 0 one_ne_zero,
      Metric.mem_sphere, dist_zero_right] at hx
    simp [u_ψ, ballGreenKernel_eq_zero_of_norm_eq_one_left hx]
  have hu_memLp : MemLp u_ψ 2 ν := by
    have hu_cont_cb' : ContinuousOn u_ψ (Metric.closedBall 0 1) :=
      hu_cd.continuousOn.mono hcb_sub
    obtain ⟨B, hB⟩ := isCompact_closedBall (0 : E) 1 |>.exists_bound_of_continuousOn hu_cont_cb'
    refine MemLp.of_bound
      ((hu_cont_cb'.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet)
      (C := B) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hB x (Metric.ball_subset_closedBall hx)
  have hfd_cont_cb : ContinuousOn (fderiv ℝ u_ψ) (Metric.closedBall 0 1) :=
    (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcb_sub
  have hfd_memLp : MemLp (fderiv ℝ u_ψ) 2 ν := by
    obtain ⟨B', hB'⟩ := isCompact_closedBall (0 : E) 1 |>.exists_bound_of_continuousOn hfd_cont_cb
    refine MemLp.of_bound
      ((hfd_cont_cb.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet)
      (C := B') ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hB' x (Metric.ball_subset_closedBall hx)
  have hu_weak : HasWeakFDerivOn volume Ω u_ψ (fderiv ℝ u_ψ) := by
    have hΩ_sub : (Ω : Set E) ⊆ Metric.ball 0 R := Metric.ball_subset_ball h1_lt_R.le
    refine hasWeakFDerivOn_of_differentiableOn
      ((hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hΩ_sub |>.locallyIntegrableOn
        isOpen_ball.measurableSet)
      fun x hx ↦ (hu_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hΩ_sub hx))
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_memLp hfd_memLp hu_weak
  have hu_mem : u ∈ w1p0Submodule volume Ω 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top isBounded_ball
      hu_cont_cb hu_zero_fr hu_val
  exact ⟨⟨u, hu_mem⟩, hu_val, hu_grad, hu_weak⟩

private lemma ballGreenPotential_mem_w1p0_and_weakSolution {m : ℕ} (hm : 3 ≤ m)
    (ψ : 𝓓(unitBallOpens m, ℝ)) :
    ∃ u : W1p0 volume (unitBallOpens m) 2,
      IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
        (testFunctionLp 2 ψ) u ∧
      (W1p.value (u : W1p volume (unitBallOpens m) 2)
        =ᵐ[volume.restrict (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m)))]
          fun x ↦ ∫ y in (unitBallOpens m : Set (EuclideanSpace ℝ (Fin m))),
            ballGreenKernel m x y * ψ y) := by
  let E := EuclideanSpace ℝ (Fin m)
  let Ω := unitBallOpens m
  let ν : Measure E := volume.restrict (Ω : Set E)
  let u_ψ : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ballGreenKernel m x y * ψ y
  obtain ⟨u₀, hu_val, hu_grad, hu_weak⟩ := ballGreenPotential_exists_w1p0 hm ψ
  let u : W1p volume Ω 2 := u₀
  have hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) x)
      ((0 : E → E) x) ((0 : E → ℝ) x)) ∞ (volume.restrict (Ω : Set E)) :=
    memLp_top_const (energyIntegrand (1 : Matrix (Fin m) (Fin m) ℝ) (0 : E) (0 : ℝ))
  have htest_eq : ∀ η : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 η) =
        ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 η) x := by
    intro η
    have hlhs1 : ∫ x in (Ω : Set E),
        ⟪W1p.gradient u x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ =
        ∫ x in (Ω : Set E), ⟪∇ u_ψ x, ∇ (η : E → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad, gradientTestFunctionLp_apply_ae (mu := volume) 2 η] with x hx1 hx2
      rw [W1p.gradient_ofTestFunctionₗ, hx1, hx2]
    have hlhs2 : ∫ x in (Ω : Set E), ⟪∇ u_ψ x, ∇ (η : E → ℝ) x⟫_ℝ =
        ∫ x, ⟪∇ (η : E → ℝ) x, ∇ u_ψ x⟫_ℝ := by
      have hcomm : ∫ x in (Ω : Set E), ⟪∇ u_ψ x, ∇ (η : E → ℝ) x⟫_ℝ =
          ∫ x in (Ω : Set E), ⟪∇ (η : E → ℝ) x, ∇ u_ψ x⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      rw [hcomm, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hnot : x ∉ tsupport (η : E → ℝ) := fun hm ↦ hx (η.tsupport_subset hm)
      have hfd0 : ∇ (η : E → ℝ) x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      simp [hfd0]
    have hu_weak_grad : HasWeakFDerivOn volume Ω u_ψ (fun x ↦ innerSL ℝ (∇ u_ψ x)) :=
      hu_weak.congr_ae_deriv (ae_of_all _ fun x ↦ (toDual_gradient (f := u_ψ) (x := x)).symm)
    have hibp := hu_weak_grad.integral_laplacian_smul_eq_neg_integral_inner η
    have hΔη_zero : ∀ x ∉ (Ω : Set E), Δ (η : E → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport
        fun hm ↦ hx (η.tsupport_subset (tsupport_laplacian_subset _ hm))
    have hprod_int : Integrable (fun p : E × E ↦
        Δ (η : E → ℝ) p.1 * (ballGreenKernel m p.1 p.2 * ψ p.2)) (ν.prod ν) :=
      integrable_laplacian_mul_ballGreenKernel_mul_test hm ψ η
    have hfub : ∫ x, Δ (η : E → ℝ) x • u_ψ x = -∫ y in (Ω : Set E), ψ y * η y := by
      calc ∫ x, Δ (η : E → ℝ) x • u_ψ x
        _ = ∫ x in (Ω : Set E), Δ (η : E → ℝ) x * u_ψ x := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))]
          · refine integral_congr_ae (ae_of_all _ fun x ↦ smul_eq_mul _ _)
          · intro x hx; rw [hΔη_zero x hx, zero_smul]
        _ = ∫ x in (Ω : Set E), ∫ y in (Ω : Set E),
            Δ (η : E → ℝ) x * (ballGreenKernel m x y * ψ y) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp [u_ψ]; rw [← integral_const_mul]
        _ = ∫ y in (Ω : Set E), ∫ x in (Ω : Set E),
            Δ (η : E → ℝ) x * (ballGreenKernel m x y * ψ y) :=
          integral_integral_swap
            (f := fun x y ↦ Δ (η : E → ℝ) x * (ballGreenKernel m x y * ψ y)) hprod_int
        _ = ∫ y in (Ω : Set E), ψ y * (-η y) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have h1 : ∫ x in (Ω : Set E), Δ (η : E → ℝ) x * (ballGreenKernel m x y * ψ y) =
              ψ y * ∫ x in (Ω : Set E), Δ (η : E → ℝ) x * ballGreenKernel m y x := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [ballGreenKernel_comm x y]; ring
          have h2 : ∫ x in (Ω : Set E), Δ (η : E → ℝ) x * ballGreenKernel m y x = -η y := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
              rw [hΔη_zero x hx, zero_mul])]
            exact integral_laplacian_mul_ballGreenKernel (by omega) (by omega)
              (by simpa [Ω] using hy : ‖y‖ < 1).le η
          rw [h1, h2]
        _ = -∫ y in (Ω : Set E), ψ y * η y := by
          simp_rw [mul_neg, integral_neg]
    have hrhs : ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x *
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 η) x = ∫ y in (Ω : Set E), ψ y * η y := by
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) η] with y hy1 hy2
      rw [hy1, hy2]
    calc energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 η)
      _ = ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η)⟫_ℝ :=
          energyFormH1_one_zero_zero_eq_inner u _
      _ = ∫ x in (Ω : Set E),
          ⟪W1p.gradient u x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ :=
          L2.inner_def _ _
      _ = ∫ x in (Ω : Set E), ⟪∇ u_ψ x, ∇ (η : E → ℝ) x⟫_ℝ := hlhs1
      _ = ∫ x, ⟪∇ (η : E → ℝ) x, ∇ u_ψ x⟫_ℝ := hlhs2
      _ = ∫ y in (Ω : Set E), ψ y * η y := neg_inj.mp (hibp.symm.trans hfub)
      _ = ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 η) x := hrhs.symm
  let S : Set (W1p volume Ω 2) :=
    {w | energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 u w =
      ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x * W1p.value w x}
  have hS_closed : IsClosed S := by
    have heq : S = {w | energyFormH1L hcoeff u w =
        ((innerSL ℝ (testFunctionLp (mu := volume) 2 ψ)).comp W1p.value) w} := by
      ext w
      have hrhs_eq : ⟪testFunctionLp (mu := volume) 2 ψ, W1p.value w⟫_ℝ =
          ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x * W1p.value w x := by
        rw [L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
      simp only [Set.mem_ofPred_eq, S, energyFormH1L_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, hrhs_eq]
      rfl
    rw [heq]
    exact isClosed_eq (energyFormH1L hcoeff u).continuous
      ((innerSL ℝ (testFunctionLp (mu := volume) 2 ψ)).comp W1p.value).continuous
  have hsub : (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) ⊆ S :=
    w1p0Submodule_subset_of_isClosed hS_closed htest_eq
  refine ⟨u₀, ?_, hu_val⟩
  rw [isWeakSolutionDirichlet_iff]
  intro w
  exact hsub w.property

end Helpers

/-! ### Unit-Ball Benchmark Theorems -/

/-- **Unit-ball Dirichlet Green kernel**: for every dimension `m ≥ 3`, `TauCeti.ballGreenKernel m`
is a Dirichlet Green kernel for `-Δ` (`a ≡ I`) on the Euclidean unit ball `B(0, 1) ⊆ ℝ^m` with
constants `K₁ = (m (m - 2) ω_m)⁻¹` and `K₂ = K₁ / 3`. -/
theorem isDirichletGreenKernel_ballGreenKernel {m : ℕ} (hm : 3 ≤ m) :
    IsDirichletGreenKernel
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin m)))
      (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ))
      (((m : ℝ) * ((m : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹)
      (((m : ℝ) * ((m : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ / 3)
      (TauCeti.ballGreenKernel m) := by
  have hc0 : 0 < newtonConst m := newtonConst_pos hm
  have hc0_div : 0 < newtonConst m / 3 := by positivity
  refine ⟨hc0, hc0_div, measurable_ballGreenKernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    exact (ballGreenKernel_pos (by omega) (by simpa using hx) (by simpa using hy) hne.symm).le
  · intro x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    have hnewt : LocallyIntegrableOn (fun y ↦ newtonianKernel m (y - x))
        (Metric.ball 0 1) volume := by
      have hint_shift : Integrable
          ((Metric.ball (-x) (1 : ℝ)).indicator (newtonianKernel m)) volume :=
        (integrable_indicator_iff isOpen_ball.measurableSet).mpr
          (((locallyIntegrable_newtonianKernel m).integrableOn_isCompact
            (isCompact_closedBall (-x) 1)).mono_set Metric.ball_subset_closedBall)
      have hint_ind : Integrable
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1).indicator
            (fun y ↦ newtonianKernel m (y - x))) volume := by
        refine (hint_shift.comp_sub_right x).congr (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
        · have hy' : y - x ∈ Metric.ball (-x) 1 := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hy
          dsimp only
          rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
        · have hy' : y - x ∉ Metric.ball (-x) 1 := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hy
          dsimp only
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
      exact ((integrable_indicator_iff isOpen_ball.measurableSet).mp hint_ind).locallyIntegrableOn
    have hcorr : LocallyIntegrableOn (ballGreenCorrector m x) (Metric.ball 0 1) volume :=
      (harmonicOnNhd_ballGreenCorrector hx'.le).contDiffOn.continuousOn.locallyIntegrableOn
        isOpen_ball.measurableSet
    have heq : ballGreenKernel m x = fun y ↦ newtonianKernel m (y - x) - ballGreenCorrector m x y :=
      funext (ballGreenKernel_def x)
    rw [heq]
    exact hnewt.sub hcorr
  · refine ⟨fun x y ↦ ∇ (ballGreenKernel m x) y, fun x hx ↦ ?_⟩
    exact ⟨hasWeakFDerivOn_ballGreenKernel hm (by simpa using hx),
      fun φ ↦ reproducing_ballGreenKernel hm (by simpa using hx) φ⟩
  · intro x hx y hy hne
    exact (ballGreenKernel_bounds hm (by simpa using hx) (by simpa using hy) hne).1
  · intro x hx y hy hne hnear
    exact (ballGreenKernel_bounds hm (by simpa using hx) (by simpa using hy) hne).2 hnear
  · intro ψ
    exact ballGreenPotential_mem_w1p0_and_weakSolution hm ψ

/-- **Unit-ball Dini Dirichlet Green kernel**: for every dimension `m ≥ 3`,
`TauCeti.ballGreenKernel m` is a Dini Dirichlet Green kernel for `-Δ` (`a ≡ I`) on the Euclidean
unit ball `B(0, 1) ⊆ ℝ^m` with constants `K₁ = (m (m - 2) ω_m)⁻¹`, `K₂ = K₁ / 3`,
`C₁ = 2 (m ω_m)⁻¹`, and `C₂ = (2 m + 4) (m ω_m)⁻¹`. -/
theorem isDiniDirichletGreenKernel_ballGreenKernel {m : ℕ} (hm : 3 ≤ m) :
    IsDiniDirichletGreenKernel
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin m)))
      (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ))
      (((m : ℝ) * ((m : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹)
      (((m : ℝ) * ((m : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ / 3)
      (2 * ((m : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹)
      ((2 * (m : ℝ) + 4) *
        ((m : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹)
      (TauCeti.ballGreenKernel m) := by
  have hc1 : 0 < 2 * gradConst m := mul_pos (by norm_num) (gradConst_pos hm)
  have hc2 : 0 < (2 * (m : ℝ) + 4) * gradConst m := by
    have hmℝ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact mul_pos (by linarith) (gradConst_pos hm)
  refine ⟨isDirichletGreenKernel_ballGreenKernel hm, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (harmonicOnNhd_ballGreenKernel (by simpa using hx : ‖x‖ < 1).le).contDiffOn.of_le
      (by norm_num)
  · intro y hy
    have heq : (fun z ↦ ballGreenKernel m z y) = ballGreenKernel m y :=
      funext fun z ↦ ballGreenKernel_comm z y
    rw [heq]
    exact (harmonicOnNhd_ballGreenKernel (by simpa using hy : ‖y‖ < 1).le).contDiffOn.of_le
      (by norm_num)
  · intro y hy
    have hy' : ‖y‖ < 1 := by simpa using hy
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y}) :=
      isOpen_ball.sdiff isClosed_singleton
    have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y},
        HasFDerivAt (fun z ↦ ∇ (ballGreenKernel m z) y)
          (ballGreenMixedDerivFormulaAux (gradConst m) x y) x :=
      fun x hx ↦ hasFDerivAt_gradY_ballGreenKernel_of_lt_one hm (by simpa using hx.1) hy' hx.2
    have hcont : ContinuousOn (fun x ↦ ballGreenMixedDerivFormulaAux (gradConst m) x y)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y}) :=
      (continuousOn_ballGreenMixedDerivFormulaAux (gradConst m) m).comp
        (f := fun x : EuclideanSpace ℝ (Fin m) ↦ (x, y))
        (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx.1, hy, hx.2⟩
    have hfd_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y},
        fderiv ℝ (fun z ↦ ∇ (ballGreenKernel m z) y) x =
          ballGreenMixedDerivFormulaAux (gradConst m) x y :=
      fun x hx ↦ (hdiff x hx).fderiv
    change ContDiffOn ℝ 1 (fun z ↦ ∇ (ballGreenKernel m z) y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ {y})
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    exact ⟨fun x hx ↦ (hdiff x hx).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop,
      contDiffOn_zero.mpr (hcont.congr fun x hx ↦ hfd_eq x hx)⟩
  · exact continuousOn_gradY_ballGreenKernel hm
  · refine (continuousOn_ballGreenMixedDerivFormulaAux (gradConst m) m).congr fun p hp ↦ ?_
    exact (hasFDerivAt_gradY_ballGreenKernel_of_lt_one hm
      (by simpa using hp.1) (by simpa using hp.2.1) hp.2.2).fderiv
  · intro x hx y hy hne
    have hleft : (fun z ↦ ballGreenKernel m z y) = ballGreenKernel m y :=
      funext fun z ↦ ballGreenKernel_comm z y
    refine ⟨?_, norm_grad_ballGreenKernel_le hm (by simpa using hx) (by simpa using hy) hne⟩
    rw [hleft, norm_sub_rev x y]
    exact norm_grad_ballGreenKernel_le hm (by simpa using hy) (by simpa using hx) hne.symm
  · intro x hx y hy hne
    have hfd := hasFDerivAt_gradY_ballGreenKernel_of_lt_one hm
      (by simpa using hx) (by simpa using hy) hne
    rw [hfd.fderiv]
    exact norm_ballGreenMixedDerivFormulaAux_le hm (gradConst_pos hm)
      (by simpa using hx) (by simpa using hy) hne

/-- **Unit-ball Dini Green kernel existence**: convenience existential form of
`PDE.isDiniDirichletGreenKernel_ballGreenKernel`. -/
theorem exists_isDiniDirichletGreenKernel_unitBall {m : ℕ} (hm : 3 ≤ m) :
    ∃ K₁ K₂ C₁ C₂ : ℝ, IsDiniDirichletGreenKernel
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin m)))
      (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) K₁ K₂ C₁ C₂ (TauCeti.ballGreenKernel m) :=
  ⟨_, _, _, _, isDiniDirichletGreenKernel_ballGreenKernel hm⟩

/-- **Unit-ball divergence-form potential representation and interior regularity**: for `m ≥ 3`
and any bounded measurable vector field `F ∈ L^∞(B(0, 1); ℝ^m)`, the unique weak solution
`u ∈ H¹₀(B(0, 1))` of `-Δ u = -div F` agrees almost everywhere on `B(0, 1)` with the Green
potential `v(x) = ∫_{B(0,1)} ⟨F(y), ∇_y G(x, y)⟩ dy` for `G = TauCeti.ballGreenKernel m`, and on
any open subset `U ⊆ B(0, 1)` where `F = 0`, `v` is `C¹` and weakly harmonic on `U`. -/
theorem exists_w1p0_divergence_potential_unitBall {m : ℕ} (hm : 3 ≤ m)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)))
    (hF_bd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖F y‖ ≤ M) :
    let Ω : Opens (EuclideanSpace ℝ (Fin m)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let v : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ⟪F y, ∇ (TauCeti.ballGreenKernel m x) y⟫_ℝ
    (∃! u : W1p0 volume Ω 2,
      (∀ w : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
          (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
            ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ) ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)] v) ∧
    (∀ {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U),
      U ⊆ Metric.ball 0 1 →
      (∀ y ∈ U, F y = 0) →
      ContDiffOn ℝ 1 v U ∧
      (∀ φ : 𝓓(⟨U, hU⟩, ℝ),
        ∫ x in U, matrixBilinearForm (1 : Matrix (Fin m) (Fin m) ℝ)
          (∇ v x) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x) = 0)) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin m)) := ⟨Metric.ball 0 1, isOpen_ball⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))) := isBounded_ball
  obtain ⟨h1, h2⟩ := exists_w1p0_divergence_potential_of_isDiniDirichletGreenKernel hm hΩ_bdd
    (fun _ _ ↦ Matrix.isSymm_one) (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const (isDiniDirichletGreenKernel_ballGreenKernel hm)
    (fun x _ y _ ↦ ballGreenKernel_comm x y) hM hF_meas hF_bd
  exact ⟨h1, fun hU hUsub hF0 ↦ let ⟨hcd, _, _, hweak⟩ := h2 hU hUsub hF0; ⟨hcd, hweak⟩⟩

end PDE
