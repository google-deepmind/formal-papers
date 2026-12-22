/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Smooth Heat Kernel Extension and Cutoff Duhamel Representation

This module constructs the smooth extension of the heat kernel across $\tau = 0$ away from
$z = 0$ and proves the derivative-free cutoff Duhamel representation formula for smooth caloric
functions on space-time cylinders.

## Proof overview

1. **Smooth extension of the heat kernel away from $(0, 0)$**:
   Define `heatKernelExt τ z := if τ ≤ 0 then 0 else heatKernel τ z` and its spatial gradient
   `gradHeatKernelExt`. Using the 1D smoothness lemma `contDiff_rpowExpNegInv`, both are jointly
   $C^\infty$ on `{p | 0 < p.1}` and on `{p | p.2 ≠ 0}` (including across `p.1 = 0`).
2. **Derivative-free cutoff Duhamel representation**:
   Multiplying a globally $C^\infty$ solution $w$ of $\partial_t w = \Delta w$ on
   `closedBall x₀ r₂ ×ˢ Icc a' b₁` by a smooth spatial cutoff `spatialRadialCutoff x₀ r₁ r₂` and
   temporal transition `temporalTransition a' t₀`, differentiating the heat-kernel pairing in
   time, integrating by parts via Green's second identity, and applying the fundamental theorem of
   calculus expresses $w(x, t)$ as a compact integral against `caloricCutKernel` supported where
   the cutoff varies (hence at uniform positive parabolic distance from $(x, t)$).

## Main declarations

* `TauCeti.PDE.rpowExpNegInv` and `TauCeti.PDE.contDiff_rpowExpNegInv`: smoothness of
  $u \mapsto \mathbf{1}_{u > 0} u^a e^{-1/u}$.
* `TauCeti.PDE.heatKernelExt` and `TauCeti.PDE.gradHeatKernelExt`: smooth extensions of the heat
  kernel and its spatial gradient across `τ = 0` away from `z = 0`, with
  `contDiffOn_heatKernelExt_of_fst_pos`, `contDiffOn_heatKernelExt_of_snd_ne_zero`,
  `contDiffOn_gradHeatKernelExt_of_fst_pos`, `contDiffOn_gradHeatKernelExt_of_snd_ne_zero`.
* `TauCeti.PDE.spatialRadialCutoff`, `TauCeti.PDE.temporalTransition`, and
  `TauCeti.PDE.caloricCutKernel`: smooth cutoffs and the derivative-free cutoff Duhamel kernel,
  with `contDiffOn_caloricCutKernel`.
* `TauCeti.PDE.caloric_eq_setIntegral_cutKernel_of_smooth`: derivative-free cutoff Duhamel
  representation for smooth caloric functions.

## References

* Alessia E. Kogoj, Ermanno Lanconelli, *On the Perron solution of the caloric Dirichlet
  problem: an elementary approach*, arXiv:2106.10475 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### Section 1: Smooth Extension of `τ^a exp(-1/τ)` and the Heat Kernel -/

section HeatKernelExt

/-- The 1D function `u ↦ if u ≤ 0 then 0 else u ^ a * exp (-u⁻¹)` for a real exponent `a`. -/
def rpowExpNegInv (a : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u ^ a * Real.exp (-u⁻¹)

/-- Definitional unfolding of `rpowExpNegInv`. -/
theorem rpowExpNegInv_def (a u : ℝ) :
    rpowExpNegInv a u = if u ≤ 0 then 0 else u ^ a * Real.exp (-u⁻¹) := by
  rw [rpowExpNegInv]

@[simp]
theorem rpowExpNegInv_of_nonpos {a u : ℝ} (hu : u ≤ 0) : rpowExpNegInv a u = 0 := by
  simp [rpowExpNegInv, hu]

@[simp]
theorem rpowExpNegInv_of_pos {a u : ℝ} (hu : 0 < u) :
    rpowExpNegInv a u = u ^ a * Real.exp (-u⁻¹) := by
  simp [rpowExpNegInv, not_le.2 hu]

private theorem tendsto_rpowExpNegInv_zero (a : ℝ) :
    Tendsto (rpowExpNegInv a) (𝓝 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  have hk_nonneg : 0 ≤ a + (k : ℝ) := by linarith
  have h0 : Tendsto (fun u : ℝ ↦ (Polynomial.X ^ k).eval u⁻¹ * expNegInvGlue u) (𝓝 0) (𝓝 0) :=
    expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ k)
  have h1 : Tendsto (fun u : ℝ ↦ (min 1 (max u 0)) ^ (a + (k : ℝ))) (𝓝 0)
      (𝓝 ((min 1 (max (0 : ℝ) 0)) ^ (a + (k : ℝ)))) := by
    have hcont : Continuous fun u : ℝ ↦ (min 1 (max u 0)) ^ (a + (k : ℝ)) :=
      (continuous_const.min (continuous_id.max continuous_const)).rpow_const fun _ ↦
        Or.inr hk_nonneg
    exact hcont.continuousAt.tendsto
  have hmul : Tendsto (fun u : ℝ ↦ (min 1 (max u 0)) ^ (a + (k : ℝ)) *
      ((Polynomial.X ^ k).eval u⁻¹ * expNegInvGlue u)) (𝓝 0) (𝓝 0) := by
    simpa using h1.mul h0
  refine hmul.congr' ?_
  filter_upwards [Iio_mem_nhds one_pos] with u (hu : u < 1)
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [rpowExpNegInv_of_nonpos hu0, expNegInvGlue.zero_of_nonpos hu0]
  · have hm : min 1 (max u 0) = u := by
      rw [max_eq_left hu0.le, min_eq_right hu.le]
    rw [rpowExpNegInv_of_pos hu0, hm, Polynomial.eval_pow, Polynomial.eval_X,
      show expNegInvGlue u = Real.exp (-u⁻¹) by simp [expNegInvGlue, not_le.2 hu0]]
    have heq : u ^ (a + (k : ℝ)) * (u⁻¹) ^ k = u ^ a := by
      rw [inv_pow, ← rpow_natCast u k, ← rpow_neg hu0.le, ← rpow_add hu0]
      ring_nf
    calc u ^ (a + (k : ℝ)) * ((u⁻¹) ^ k * Real.exp (-u⁻¹))
        = (u ^ (a + (k : ℝ)) * (u⁻¹) ^ k) * Real.exp (-u⁻¹) := by ring
      _ = u ^ a * Real.exp (-u⁻¹) := by rw [heq]

private theorem hasDerivAt_rpowExpNegInv (a u : ℝ) :
    HasDerivAt (rpowExpNegInv a)
      (a * rpowExpNegInv (a - 1) u + rpowExpNegInv (a - 2) u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [rpowExpNegInv_of_nonpos hu.le, mul_zero, add_zero]
    refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with y hy
    exact rpowExpNegInv_of_nonpos hy.le
  · simp only [rpowExpNegInv_of_nonpos le_rfl, mul_zero, add_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : Tendsto (rpowExpNegInv (a - 1)) (𝓝 0) (𝓝 0) :=
      tendsto_rpowExpNegInv_zero (a - 1)
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ ({(0 : ℝ)}ᶜ : Set ℝ))
    have hy0' : y ≠ 0 := by simpa using hy
    simp only [slope_def_field, sub_zero, rpowExpNegInv_of_nonpos le_rfl]
    rcases lt_or_gt_of_ne hy0' with hy0 | hy0
    · simp [rpowExpNegInv_of_nonpos hy0.le]
    · rw [rpowExpNegInv_of_pos hy0, rpowExpNegInv_of_pos hy0, div_eq_mul_inv,
        ← rpow_neg_one y, mul_comm (y ^ a), mul_assoc, mul_comm (y ^ a), ← rpow_add hy0]
      ring_nf
  · have h1 : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * u ^ (a - 1)) u :=
      hasDerivAt_rpow_const (Or.inl hu.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹))
        (Real.exp (-u⁻¹) * (u ^ (-2 : ℝ))) u := by
      have hinv : HasDerivAt (fun x : ℝ ↦ -x⁻¹) (u ^ (-2 : ℝ)) u := by
        refine (hasDerivAt_inv hu.ne').neg.congr_deriv ?_
        have hpow : u ^ (-2 : ℝ) = -(-(u ^ 2)⁻¹) := by
          rw [neg_neg, rpow_neg hu.le]
          norm_cast
        exact hpow.symm
      simpa [mul_comm] using hinv.exp
    have hprod := h1.mul h2
    refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hu] with y hy
      exact rpowExpNegInv_of_pos hy
    · rw [rpowExpNegInv_of_pos hu, rpowExpNegInv_of_pos hu]
      have ha2 : u ^ a * u ^ (-2 : ℝ) = u ^ (a - 2) := by
        rw [← rpow_add hu]
        ring_nf
      calc a * u ^ (a - 1) * Real.exp (-u⁻¹) + u ^ a * (Real.exp (-u⁻¹) * u ^ (-2 : ℝ))
          = a * (u ^ (a - 1) * Real.exp (-u⁻¹)) + (u ^ a * u ^ (-2 : ℝ)) * Real.exp (-u⁻¹) := by
              ring
        _ = a * (u ^ (a - 1) * Real.exp (-u⁻¹)) + u ^ (a - 2) * Real.exp (-u⁻¹) := by
              rw [ha2]

/-- For every real exponent `a`, `u ↦ if u ≤ 0 then 0 else u ^ a * exp (-u⁻¹)` is `C^∞` on `ℝ`. -/
theorem contDiff_rpowExpNegInv (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rpowExpNegInv a) := by
  have hnat : ∀ (m : ℕ) (b : ℝ), ContDiff ℝ m (rpowExpNegInv b) := by
    intro m
    induction m with
    | zero =>
      intro b
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_rpowExpNegInv b u).continuousAt
    | succ m ihm =>
      intro b
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_rpowExpNegInv b u).differentiableAt, by simp, ?_⟩
      have hderiv : deriv (rpowExpNegInv b) =
          fun u ↦ b * rpowExpNegInv (b - 1) u + rpowExpNegInv (b - 2) u :=
        funext fun u ↦ (hasDerivAt_rpowExpNegInv b u).deriv
      rw [hderiv]
      exact (contDiff_const.mul (ihm (b - 1))).add (ihm (b - 2))
  exact (contDiff_all_iff_nat.mpr (fun m ↦ hnat m a)) ⊤

section

variable {n : ℕ}

/-- Smooth extension of the heat kernel to `ℝ × ℝⁿ` by `0` for `τ ≤ 0`. -/
def heatKernelExt (τ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if τ ≤ 0 then 0 else heatKernel τ z

/-- Smooth extension of the spatial gradient `∇_z K(τ, z) = -(1 / (2 τ)) K(τ, z) z` to
`ℝ × ℝⁿ` by `0` for `τ ≤ 0`. -/
def gradHeatKernelExt (τ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if τ ≤ 0 then 0 else (-(1 / (2 * τ)) * heatKernel τ z) • z

/-- Definitional unfolding of `heatKernelExt`. -/
theorem heatKernelExt_def (τ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelExt τ z = if τ ≤ 0 then 0 else heatKernel τ z := by
  rw [heatKernelExt]

/-- Definitional unfolding of `gradHeatKernelExt`. -/
theorem gradHeatKernelExt_def (τ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    gradHeatKernelExt τ z = if τ ≤ 0 then 0 else (-(1 / (2 * τ)) * heatKernel τ z) • z := by
  rw [gradHeatKernelExt]

@[simp]
theorem heatKernelExt_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelExt τ z = 0 := by
  simp [heatKernelExt, hτ]

@[simp]
theorem heatKernelExt_of_pos {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelExt τ z = heatKernel τ z := by
  simp [heatKernelExt, not_le.2 hτ]

@[simp]
theorem gradHeatKernelExt_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (z : EuclideanSpace ℝ (Fin n)) :
    gradHeatKernelExt τ z = 0 := by
  simp [gradHeatKernelExt, hτ]

@[simp]
theorem gradHeatKernelExt_of_pos {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin n)) :
    gradHeatKernelExt τ z = (-(1 / (2 * τ)) * heatKernel τ z) • z := by
  simp [gradHeatKernelExt, not_le.2 hτ]

theorem gradient_heatKernel_eq {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin n)) :
    ∇ (heatKernel τ : EuclideanSpace ℝ (Fin n) → ℝ) z = gradHeatKernelExt τ z := by
  rw [gradHeatKernelExt_of_pos hτ]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • z)) z := by
    have h := (hasFDerivAt_id z).norm_sq
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / (4 * τ)))
      ((-(1 / (4 * τ)) * Real.exp (-‖z‖ ^ 2 / (4 * τ))) •
        ((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • z))) z := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2 / (4 * τ))
        ((-1 / (4 * τ)) • ((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • z))) z := by
      have := hf.const_mul (-1 / (4 * τ))
      refine this.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      ring
    refine hlin.exp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hK : HasFDerivAt (heatKernel τ : EuclideanSpace ℝ (Fin n) → ℝ)
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((-(1 / (2 * τ)) * heatKernel τ z) • z)) z := by
    have h := hexp.const_mul
      ((4 * π * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2))
    refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ by
      rw [heatKernel_apply])).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toDual_apply_apply,
      real_inner_smul_left, two_smul, inner_add_left, heatKernel_apply]
    ring
  simp only [_root_.gradient, hK.fderiv]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _

/-- `heatKernelExt` is jointly `C^∞` on `{p | 0 < p.1}`. -/
theorem contDiffOn_heatKernelExt_of_fst_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatKernelExt p.1 p.2)
      {p | 0 < p.1} := by
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (4 * π * p.1) ^ (-(n : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) {p | 0 < p.1} := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (4 * π * p.1) ^ (-(n : ℝ) / 2)) {p | 0 < p.1} :=
      ((contDiff_const.mul contDiff_fst).contDiffOn).rpow_const_of_ne fun p hp ↦
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp).ne'
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) {p | 0 < p.1} := by
      refine ContDiffOn.exp ?_
      exact (contDiff_snd.norm_sq ℝ).neg.contDiffOn.div (contDiff_const.mul contDiff_fst).contDiffOn
        fun p hp ↦ (mul_pos (by norm_num) hp).ne'
    exact h1.mul h2
  refine hcd.congr fun p hp ↦ ?_
  rw [heatKernelExt_of_pos hp, heatKernel_apply, finrank_euclideanSpace_fin]

/-- `gradHeatKernelExt` is jointly `C^∞` on `{p | 0 < p.1}`. -/
theorem contDiffOn_gradHeatKernelExt_of_fst_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradHeatKernelExt p.1 p.2)
      {p | 0 < p.1} := by
  have hcoef : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      -(1 / (2 * p.1)) * heatKernelExt p.1 p.2) {p | 0 < p.1} :=
    (((contDiffOn_const.div (contDiff_const.mul contDiff_fst).contDiffOn
      fun p hp ↦ (mul_pos (by norm_num) hp).ne').neg).mul
        contDiffOn_heatKernelExt_of_fst_pos)
  refine (hcoef.smul contDiff_snd.contDiffOn).congr fun p hp ↦ ?_
  change gradHeatKernelExt p.1 p.2 = (-(1 / (2 * p.1)) * heatKernelExt p.1 p.2) • p.2
  rw [gradHeatKernelExt_of_pos hp, heatKernelExt_of_pos hp]

/-- `heatKernelExt` is jointly `C^∞` on `{p | p.2 ≠ 0}`, including across `p.1 = 0`. -/
theorem contDiffOn_heatKernelExt_of_snd_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatKernelExt p.1 p.2)
      {p | p.2 ≠ 0} := by
  let a : ℝ := -(n : ℝ) / 2
  have hpi_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (Real.pi * ‖p.2‖ ^ 2) ^ a) {p | p.2 ≠ 0} := by
    refine ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn).rpow_const_of_ne
      fun p hp ↦ ?_
    exact (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))).ne'
  have hu_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      rpowExpNegInv a (4 * p.1 / ‖p.2‖ ^ 2)) {p | p.2 ≠ 0} := by
    refine (contDiff_rpowExpNegInv a).contDiffOn.comp ?_ (fun _ _ ↦ mem_univ _)
    exact (contDiff_const.mul contDiff_fst).contDiffOn.div (contDiff_snd.norm_sq ℝ).contDiffOn
      fun p hp ↦ (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  refine (hpi_cd.mul hu_cd).congr fun p (hp : p.2 ≠ 0) ↦ ?_
  have hz_pos : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  rcases le_or_gt p.1 0 with hτ | hτ
  · have hu_le : 4 * p.1 / ‖p.2‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hz_pos.le
    rw [heatKernelExt_of_nonpos hτ, rpowExpNegInv_of_nonpos hu_le, mul_zero]
  · have hu_pos : 0 < 4 * p.1 / ‖p.2‖ ^ 2 := div_pos (by linarith) hz_pos
    rw [heatKernelExt_of_pos hτ, rpowExpNegInv_of_pos hu_pos, heatKernel_apply,
      finrank_euclideanSpace_fin]
    have hexp : -(4 * p.1 / ‖p.2‖ ^ 2)⁻¹ = -‖p.2‖ ^ 2 / (4 * p.1) := by field_simp
    have hpow : (Real.pi * ‖p.2‖ ^ 2) ^ a * (4 * p.1 / ‖p.2‖ ^ 2) ^ a =
        (4 * Real.pi * p.1) ^ a := by
      rw [← mul_rpow (mul_pos Real.pi_pos hz_pos).le hu_pos.le]
      congr 1
      field_simp
    rw [hexp, ← mul_assoc, hpow]

/-- `gradHeatKernelExt` is jointly `C^∞` on `{p | p.2 ≠ 0}`, including across `p.1 = 0`. -/
theorem contDiffOn_gradHeatKernelExt_of_snd_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gradHeatKernelExt p.1 p.2)
      {p | p.2 ≠ 0} := by
  let a : ℝ := -(n : ℝ) / 2 - 1
  have hpi_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      -(2 / ‖p.2‖ ^ 2) * (Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2)) {p | p.2 ≠ 0} := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        -(2 / ‖p.2‖ ^ 2)) {p | p.2 ≠ 0} :=
      (contDiffOn_const.div (contDiff_snd.norm_sq ℝ).contDiffOn
        fun p (hp : p.2 ≠ 0) ↦ (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne').neg
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2)) {p | p.2 ≠ 0} :=
      ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn).rpow_const_of_ne
        fun p (hp : p.2 ≠ 0) ↦ (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))).ne'
    exact h1.mul h2
  have hu_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      rpowExpNegInv a (4 * p.1 / ‖p.2‖ ^ 2)) {p | p.2 ≠ 0} := by
    refine (contDiff_rpowExpNegInv a).contDiffOn.comp ?_ (fun _ _ ↦ mem_univ _)
    exact (contDiff_const.mul contDiff_fst).contDiffOn.div (contDiff_snd.norm_sq ℝ).contDiffOn
      fun p hp ↦ (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  refine ((hpi_cd.mul hu_cd).smul contDiff_snd.contDiffOn).congr fun p (hp : p.2 ≠ 0) ↦ ?_
  change gradHeatKernelExt p.1 p.2 =
    (-(2 / ‖p.2‖ ^ 2) * (Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) *
      rpowExpNegInv a (4 * p.1 / ‖p.2‖ ^ 2)) • p.2
  have hz_pos : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  rcases le_or_gt p.1 0 with hτ | hτ
  · have hu_le : 4 * p.1 / ‖p.2‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hz_pos.le
    rw [gradHeatKernelExt_of_nonpos hτ, rpowExpNegInv_of_nonpos hu_le, mul_zero, zero_smul]
  · have hu_pos : 0 < 4 * p.1 / ‖p.2‖ ^ 2 := div_pos (by linarith) hz_pos
    rw [gradHeatKernelExt_of_pos hτ, rpowExpNegInv_of_pos hu_pos, heatKernel_apply,
      finrank_euclideanSpace_fin]
    congr 1
    have hexp : -(4 * p.1 / ‖p.2‖ ^ 2)⁻¹ = -‖p.2‖ ^ 2 / (4 * p.1) := by field_simp
    have hsplit : (4 * p.1 / ‖p.2‖ ^ 2) ^ a =
        (4 * p.1 / ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) * (4 * p.1 / ‖p.2‖ ^ 2) ^ (-1 : ℝ) := by
      rw [← rpow_add hu_pos]
      rfl
    have hpow : (Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) *
        (4 * p.1 / ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) = (4 * Real.pi * p.1) ^ (-(n : ℝ) / 2) := by
      rw [← mul_rpow (mul_pos Real.pi_pos hz_pos).le hu_pos.le]
      congr 1
      field_simp
    rw [hexp, hsplit, rpow_neg_one]
    symm
    calc -(2 / ‖p.2‖ ^ 2) * (Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) *
          ((4 * p.1 / ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) * (4 * p.1 / ‖p.2‖ ^ 2)⁻¹ *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)))
        = (-(2 / ‖p.2‖ ^ 2) * (4 * p.1 / ‖p.2‖ ^ 2)⁻¹) *
            ((Real.pi * ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2) * (4 * p.1 / ‖p.2‖ ^ 2) ^ (-(n : ℝ) / 2)) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by ring
      _ = -(1 / (2 * p.1)) * ((4 * Real.pi * p.1) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) := by
          rw [hpow]; field_simp; ring

end

end HeatKernelExt

/-! ### Section 2: Cutoff Duhamel Representation for Smooth Caloric Functions -/

section CutoffDuhamel

variable {n : ℕ}

/-- Smooth radial spatial cutoff equal to `1` on `closedBall x₀ r₁` and supported in
`closedBall x₀ r₂` (for `0 ≤ r₁ < r₂`). -/
def spatialRadialCutoff (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖y - x₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

/-- Definitional unfolding of `spatialRadialCutoff`. -/
theorem spatialRadialCutoff_def (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    spatialRadialCutoff x₀ r₁ r₂ y =
      Real.smoothTransition ((r₂ ^ 2 - ‖y - x₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2)) := by
  rw [spatialRadialCutoff]

/-- Smooth temporal transition equal to `0` on `(-∞, a']` and `1` on `[t₀, ∞)` (for `a' < t₀`). -/
def temporalTransition (a' t₀ s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a') / (t₀ - a'))

/-- Definitional unfolding of `temporalTransition`. -/
theorem temporalTransition_def (a' t₀ s : ℝ) :
    temporalTransition a' t₀ s = Real.smoothTransition ((s - a') / (t₀ - a')) := by
  rw [temporalTransition]

/-- The derivative-free cutoff Duhamel kernel for a smooth spatial cutoff `η` and temporal
transition `θ`:
`H((x, t), (y, s)) = (η(y) θ'(s) + θ(s) Δ η(y)) K̃(t - s, x - y) -`
`2 θ(s) ⟪∇_z K̃(t - s, x - y), ∇ η(y)⟫`. -/
def caloricCutKernel (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ)
    (p q : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (η q.1 * deriv θ q.2 + θ q.2 * Δ η q.1) * heatKernelExt (p.2 - q.2) (p.1 - q.1) -
    2 * θ q.2 * ⟪gradHeatKernelExt (p.2 - q.2) (p.1 - q.1), ∇ η q.1⟫_ℝ

/-- Definitional unfolding of `caloricCutKernel`. -/
theorem caloricCutKernel_def (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ)
    (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    caloricCutKernel η θ p q =
      (η q.1 * deriv θ q.2 + θ q.2 * Δ η q.1) * heatKernelExt (p.2 - q.2) (p.1 - q.1) -
        2 * θ q.2 * ⟪gradHeatKernelExt (p.2 - q.2) (p.1 - q.1), ∇ η q.1⟫_ℝ := by
  rw [caloricCutKernel]

@[simp]
theorem caloricCutKernel_eq_zero_of_le (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ)
    {p q : EuclideanSpace ℝ (Fin n) × ℝ} (h : p.2 ≤ q.2) :
    caloricCutKernel η θ p q = 0 := by
  have hτ : p.2 - q.2 ≤ 0 := sub_nonpos.mpr h
  simp [caloricCutKernel, heatKernelExt_of_nonpos hτ, gradHeatKernelExt_of_nonpos hτ]

theorem contDiff_spatialRadialCutoff (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialRadialCutoff x₀ r₁ r₂) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

@[simp]
theorem spatialRadialCutoff_eq_one {x₀ y : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hy : y ∈ closedBall x₀ r₁) :
    spatialRadialCutoff x₀ r₁ r₂ y = 1 := by
  have hD : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [mem_closedBall, dist_eq_norm] at hy
  exact Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hD).mpr (by nlinarith [norm_nonneg (y - x₀)]))

theorem tsupport_spatialRadialCutoff_subset {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    tsupport (spatialRadialCutoff x₀ r₁ r₂) ⊆ closedBall x₀ r₂ := by
  have hD : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra hnot
  exact hy (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (y - x₀)]) hD.le))

theorem hasCompactSupport_spatialRadialCutoff {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    HasCompactSupport (spatialRadialCutoff x₀ r₁ r₂) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂)
    ((subset_tsupport _).trans (tsupport_spatialRadialCutoff_subset hr₁ hr))

theorem contDiff_temporalTransition (a' t₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (temporalTransition a' t₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

@[simp]
theorem temporalTransition_eq_zero {a' t₀ s : ℝ} (h : a' < t₀) (hs : s ≤ a') :
    temporalTransition a' t₀ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

@[simp]
theorem temporalTransition_eq_one {a' t₀ s : ℝ} (h : a' < t₀) (hs : t₀ ≤ s) :
    temporalTransition a' t₀ s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

/-- On `ball x₀ r' ×ˢ Ioo t₁ b₂` with `r' < r₁ < r₂` and `a' < t₀ < t₁`, the cutoff kernel
`caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)` is jointly `C^∞` on
`(ball x₀ r' ×ˢ Ioo t₁ b₂) ×ˢ univ`. -/
theorem contDiffOn_caloricCutKernel {x₀ : EuclideanSpace ℝ (Fin n)} {r' r₁ r₂ a' t₀ t₁ b₂ : ℝ}
    (hr' : 0 ≤ r') (hrr₁ : r' < r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀) (ht₀₁ : t₀ < t₁) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry
        (caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)))
      ((ball x₀ r' ×ˢ Ioo t₁ b₂) ×ˢ univ) := by
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_spatialRadialCutoff x₀ r₁ r₂
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  have hθ' : ContDiff ℝ (⊤ : ℕ∞) (deriv θ) := hθ.iterate_deriv 1
  have hΔη : ContDiff ℝ (⊤ : ℕ∞) (Δ η) := hη.laplacian (by simp)
  have hgradη : ContDiff ℝ (⊤ : ℕ∞) (∇ η) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hη.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hr₁0 : 0 ≤ r₁ := hr'.trans hrr₁.le
  let tmid : ℝ := (t₀ + t₁) / 2
  have htmid_lt : tmid < t₁ := by dsimp [tmid]; linarith
  have ht₀_lt : t₀ < tmid := by dsimp [tmid]; linarith
  have hterm1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        (η pq.2.1 * deriv θ pq.2.2) * heatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1))
      ((ball x₀ r' ×ˢ Ioo t₁ b₂) ×ˢ univ) := by
    intro pq hpq
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hs : pq.2.2 < tmid
    · have hopen_pos : IsOpen {z : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) | 0 < z.1.2 - z.2.2} :=
        isOpen_lt continuous_const (continuous_fst.snd.sub continuous_snd.snd)
      have hpq_pos : 0 < pq.1.2 - pq.2.2 := by
        have ht : t₁ < pq.1.2 := hpq.1.2.1
        linarith
      have hK : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            heatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1)) pq := by
        have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
              heatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1))
            {z | 0 < z.1.2 - z.2.2} :=
          contDiffOn_heatKernelExt_of_fst_pos.comp
            ((contDiff_fst.snd.sub contDiff_snd.snd).prodMk
              (contDiff_fst.fst.sub contDiff_snd.fst)).contDiffOn
            fun z hz ↦ hz
        exact hcomp.contDiffAt (hopen_pos.mem_nhds hpq_pos)
      have hcoef : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            η z.2.1 * deriv θ z.2.2) pq :=
        ((hη.comp contDiff_snd.fst).mul (hθ'.comp contDiff_snd.snd)).contDiffAt
      exact hcoef.mul hK
    · have hs' : t₀ < pq.2.2 := by linarith
      have hopen : IsOpen {z : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) | t₀ < z.2.2} :=
        isOpen_lt continuous_const continuous_snd.snd
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs'] with z hz
      have hθ1 : θ =ᶠ[𝓝 z.2.2] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hz) fun s (hs0 : t₀ < s) ↦
          temporalTransition_eq_one hat₀ hs0.le
      have hd0 : deriv θ z.2.2 = 0 := by rw [hθ1.deriv_eq, deriv_const]
      simp [hd0]
  have hterm23 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        (θ pq.2.2 * Δ η pq.2.1) * heatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1) -
          2 * θ pq.2.2 * ⟪gradHeatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1),
            ∇ η pq.2.1⟫_ℝ)
      ((ball x₀ r' ×ˢ Ioo t₁ b₂) ×ˢ univ) := by
    intro pq hpq
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hy : dist pq.2.1 x₀ < r₁
    · have hopen : IsOpen {z : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) | dist z.2.1 x₀ < r₁} :=
        isOpen_lt (continuous_snd.fst.dist continuous_const) continuous_const
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hη1 : η =ᶠ[𝓝 z.2.1] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hyb ↦
          spatialRadialCutoff_eq_one hr₁0 hr₁₂ (ball_subset_closedBall hyb)
      have hgrad0 : ∇ η z.2.1 = 0 := by
        simp only [_root_.gradient, hη1.fderiv_eq, fderiv_const_apply, map_zero]
      have hΔ0 : Δ η z.2.1 = 0 := by
        rw [(laplacian_congr_nhds hη1).self_of_nhds, laplacian_const, Pi.zero_apply]
      simp [hgrad0, hΔ0]
    · have hne : pq.1.1 - pq.2.1 ≠ 0 := by
        intro heq
        have hx_eq : pq.1.1 = pq.2.1 := sub_eq_zero.mp heq
        have hx_lt : dist pq.1.1 x₀ < r' := mem_ball.mp hpq.1.1
        rw [hx_eq] at hx_lt
        linarith
      have hopen_ne : IsOpen {z : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) | z.1.1 - z.2.1 ≠ 0} :=
        isOpen_ne.preimage (continuous_fst.fst.sub continuous_snd.fst)
      have hK : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            heatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1)) pq := by
        have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
              heatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1))
            {z | z.1.1 - z.2.1 ≠ 0} :=
          contDiffOn_heatKernelExt_of_snd_ne_zero.comp
            ((contDiff_fst.snd.sub contDiff_snd.snd).prodMk
              (contDiff_fst.fst.sub contDiff_snd.fst)).contDiffOn
            fun z hz ↦ hz
        exact hcomp.contDiffAt (hopen_ne.mem_nhds hne)
      have hgK : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            gradHeatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1)) pq := by
        have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
              gradHeatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1))
            {z | z.1.1 - z.2.1 ≠ 0} :=
          contDiffOn_gradHeatKernelExt_of_snd_ne_zero.comp
            ((contDiff_fst.snd.sub contDiff_snd.snd).prodMk
              (contDiff_fst.fst.sub contDiff_snd.fst)).contDiffOn
            fun z hz ↦ hz
        exact hcomp.contDiffAt (hopen_ne.mem_nhds hne)
      have hcoef1 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            θ z.2.2 * Δ η z.2.1) pq :=
        ((hθ.comp contDiff_snd.snd).mul (hΔη.comp contDiff_snd.fst)).contDiffAt
      have hcoef2 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            2 * θ z.2.2) pq :=
        (contDiff_const.mul (hθ.comp contDiff_snd.snd)).contDiffAt
      have hinner : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            ⟪gradHeatKernelExt (z.1.2 - z.2.2) (z.1.1 - z.2.1), ∇ η z.2.1⟫_ℝ) pq :=
        hgK.inner ℝ (hgradη.comp contDiff_snd.fst).contDiffAt
      exact (hcoef1.mul hK).sub (hcoef2.mul hinner)
  refine (hterm1.add hterm23).congr fun pq _ ↦ ?_
  change caloricCutKernel η θ pq.1 pq.2 =
    (η pq.2.1 * deriv θ pq.2.2) * heatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1) +
      ((θ pq.2.2 * Δ η pq.2.1) * heatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1) -
        2 * θ pq.2.2 * ⟪gradHeatKernelExt (pq.1.2 - pq.2.2) (pq.1.1 - pq.2.1), ∇ η pq.2.1⟫_ℝ)
  rw [caloricCutKernel]
  ring

/-- Green's second identity for a globally `C²` function `w` against a compactly supported `C²`
function `φ` on `EuclideanSpace ℝ (Fin n)`: `∫ φ Δ w = ∫ (Δ φ) w`. -/
private lemma integral_mul_laplacian_eq_of_hasCompactSupport
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ)
    (hw_cd : ContDiff ℝ 2 w) :
    ∫ y, φ y * Δ w y = ∫ y, Δ φ y * w y := by
  obtain ⟨ζ, hζ_cd, -, hζ_one, hζ_cpt, -⟩ :=
    hφ_cpt.isCompact.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  set wζ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ζ y * w y
  have hwζ_cd : ContDiff ℝ 2 wζ := (hζ_cd.of_le (by simp)).mul hw_cd
  have hwζ_cpt : HasCompactSupport wζ := hζ_cpt.mul_right
  have hwζ_eq : ∀ y ∈ tsupport φ, wζ =ᶠ[𝓝 y] w := fun y hy ↦
    (hζ_one y hy).mono fun z hz ↦ by simp [wζ, hz]
  have h1 := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun _ _ ↦ hwζ_cd.contDiffAt) (hφ_cd.of_le one_le_two) hφ_cpt
  have h2 := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun _ _ ↦ hφ_cd.contDiffAt) (hwζ_cd.of_le one_le_two) hwζ_cpt
  have hcomm : ∫ y, ⟪∇ wζ y, ∇ φ y⟫_ℝ = ∫ y, ⟪∇ φ y, ∇ wζ y⟫_ℝ :=
    integral_congr_ae (.of_forall fun y ↦ real_inner_comm _ _)
  have hL : ∫ y, φ y * Δ wζ y = ∫ y, φ y * Δ w y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · rw [(laplacian_congr_nhds (hwζ_eq y hy)).self_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hR : ∫ y, wζ y * Δ φ y = ∫ y, Δ φ y * w y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · rw [(hwζ_eq y hy).self_of_nhds, mul_comm]
    · have hΔ0 : Δ φ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_laplacian_subset _ hm)
      simp [hΔ0]
  linarith

/-- Differentiation under the integral sign for `s ↦ ∫ y, heatKernel (t - s) (x - y) * v y s`
at `s < t`, where `v` is globally `C^∞` and supported spatially inside a closed ball. -/
private lemma hasDerivAt_integral_heatKernel_mul
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r₂ t s : ℝ} (hτ : 0 < t - s)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v))
    (hv_supp : ∀ y r, y ∉ closedBall x₀ r₂ → v y r = 0) :
    HasDerivAt (fun r ↦ ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - r) (x - y) * v y r)
      (∫ y : EuclideanSpace ℝ (Fin n),
        ((-Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) * v y s +
          heatKernel (t - s) (x - y) * deriv (fun q ↦ v y q) s)) s := by
  let δ : ℝ := (t - s) / 2
  have hδ : 0 < δ := half_pos hτ
  have hpos_cb : ∀ r ∈ closedBall s (δ / 2), 0 < t - r := fun r hr ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at hr
    dsimp [δ] at hr
    linarith [hr.2]
  have hv_cpt : ∀ r, HasCompactSupport (fun y ↦ v y r) := fun r ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) fun y hy ↦ by
      by_contra hnot
      exact hy (hv_supp y r hnot)
  have hdv_eq : ∀ y r, deriv (fun q ↦ v y q) r = fderiv ℝ (Function.uncurry v) (y, r) (0, 1) :=
    fun y r ↦ ((hv_cd.differentiable (by simp) (y, r)).hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_const r y) (hasDerivAt_id' r))).deriv
  -- Bound the derivative integrand on `closedBall s (δ / 2) ×ˢ closedBall x₀ r₂`.
  have hI'_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (-((‖x - p.2‖ ^ 2 / (4 * (t - p.1) ^ 2) - (n : ℝ) / (2 * (t - p.1))) *
            heatKernelExt (t - p.1) (x - p.2))) * v p.2 p.1 +
          heatKernelExt (t - p.1) (x - p.2) * fderiv ℝ (Function.uncurry v) (p.2, p.1) (0, 1))
      (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) := by
    have hK : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatKernelExt (t - p.1) (x - p.2))
        (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) :=
      contDiffOn_heatKernelExt_of_fst_pos.continuousOn.comp
        ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)).continuousOn
        fun p hp ↦ hpos_cb p.1 hp.1
    have hcoef1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖x - p.2‖ ^ 2 / (4 * (t - p.1) ^ 2)) (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) :=
      ((continuous_const.sub continuous_snd).norm.pow 2).continuousOn.div
        (continuousOn_const.mul ((continuous_const.sub continuous_fst).pow 2).continuousOn)
        fun p hp ↦ by have := hpos_cb p.1 hp.1; positivity
    have hcoef2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (n : ℝ) / (2 * (t - p.1))) (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) :=
      continuousOn_const.div
        (continuousOn_const.mul (continuous_const.sub continuous_fst).continuousOn)
        fun p hp ↦ by have := hpos_cb p.1 hp.1; positivity
    have hv_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ v p.2 p.1)
        (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) :=
      (hv_cd.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hdv_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (Function.uncurry v) (p.2, p.1) (0, 1))
        (closedBall s (δ / 2) ×ˢ closedBall x₀ r₂) :=
      (((hv_cd.continuous_fderiv (by simp)).comp
        (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const).continuousOn
    exact (((hcoef1.sub hcoef2).mul hK).neg.mul hv_c).add (hK.mul hdv_c)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s (δ / 2)).prod
    (isCompact_closedBall x₀ r₂)).exists_bound_of_continuousOn hI'_cont
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y ↦ heatKernel (t - r) (x - y) * v y r)
    (F' := fun r y ↦ (-Δ (heatKernel (t - r) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) *
      v y r + heatKernel (t - r) (x - y) * deriv (fun q ↦ v y q) r)
    (bound := (closedBall x₀ r₂).indicator fun _ ↦ max B 0)
    (closedBall_mem_nhds s (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [closedBall_mem_nhds s (half_pos hδ)] with r _
    exact (((contDiff_heatKernel (k := 0) (t - r)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (hv_cd.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · have hcont_s : Continuous (fun y ↦ heatKernel (t - s) (x - y) * v y s) :=
      ((contDiff_heatKernel (k := 0) (t - s)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (hv_cd.continuous.comp (continuous_id.prodMk continuous_const))
    exact hcont_s.integrable_of_hasCompactSupport (hv_cpt s).mul_left
  · have h1 : Continuous (fun y ↦
        Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) :=
      (contDiff_heatKernel (k := 2) (t - s)).continuous_laplacian.comp
        (continuous_const.sub continuous_id)
    have h2 : Continuous (fun y ↦ v y s) :=
      hv_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have h3 : Continuous (fun y ↦ heatKernel (t - s) (x - y)) :=
      (contDiff_heatKernel (k := 0) (t - s)).continuous.comp (continuous_const.sub continuous_id)
    have h4 : Continuous (fun y ↦ deriv (fun q ↦ v y q) s) := by
      simp_rw [hdv_eq]
      exact ((hv_cd.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact ((h1.neg.mul h2).add (h3.mul h4)).aestronglyMeasurable
  · refine .of_forall fun y r hr ↦ ?_
    by_cases hy : y ∈ closedBall x₀ r₂
    · rw [indicator_of_mem hy]
      have hr_pos := hpos_cb r hr
      have hpt := hB (r, y) ⟨hr, hy⟩
      simp only [laplacian_heatKernel, finrank_euclideanSpace_fin, hdv_eq y r]
      rw [← heatKernelExt_of_pos hr_pos (x - y)]
      exact hpt.trans (le_max_left _ _)
    · rw [indicator_of_notMem hy]
      have h0 : ∀ q, v y q = 0 := fun q ↦ hv_supp y q hy
      have hd0 : deriv (fun q ↦ v y q) r = 0 := by
        rw [show (fun q ↦ v y q) = fun _ ↦ (0 : ℝ) from funext h0, deriv_const]
      simp [h0 r, hd0]
  · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  · refine .of_forall fun y r hr ↦ ?_
    have hr_pos := hpos_cb r hr
    have hK_d : HasDerivAt (fun q ↦ heatKernel (t - q) (x - y))
        (-Δ (heatKernel (t - r) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) r := by
      refine ((hasDerivAt_heatKernel hr_pos (x - y)).comp r
        ((hasDerivAt_const r t).sub (hasDerivAt_id' r))).congr_deriv ?_
      ring
    have hv_d : HasDerivAt (fun q ↦ v y q) (deriv (fun q ↦ v y q) r) r :=
      ((hv_cd.differentiable (by simp) (y, r)).hasFDerivAt.comp_hasDerivAt r
        (HasDerivAt.prodMk (hasDerivAt_const r y) (hasDerivAt_id' r))).differentiableAt.hasDerivAt
    exact hK_d.mul hv_d

/-- Left limit at `s → t⁻` of `s ↦ ∫ y, heatKernel (t - s) (x - y) * v y s` is `v x t` for
globally `C^∞` `v` spatially supported inside `closedBall x₀ r₂`. -/
private lemma tendsto_integral_heatKernel_mul_left
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r₂ t : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v))
    (hv_supp : ∀ y r, y ∉ closedBall x₀ r₂ → v y r = 0) :
    Tendsto (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * v y s)
      (𝓝[<] t) (𝓝 (v x t)) := by
  have hv_t_cont : Continuous (fun y ↦ v y t) :=
    hv_cd.continuous.comp (continuous_id.prodMk continuous_const)
  have hv_t_cpt : HasCompactSupport (fun y ↦ v y t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) fun y hy ↦ by
      by_contra hnot; exact hy (hv_supp y t hnot)
  obtain ⟨Mv, hMv⟩ := hv_t_cont.bounded_above_of_compact_support hv_t_cpt
  have hlim1 : Tendsto (fun s ↦ (heatKernel (t - s) ⋆ fun y ↦ v y t) x) (𝓝[<] t) (𝓝 (v x t)) := by
    have hsub_t : Tendsto (fun s : ℝ ↦ (t - s, x)) (𝓝[<] t) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) := by
      refine Filter.Tendsto.prodMk ?_ tendsto_const_nhds
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hsub_lim : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝 (t - t)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa [sub_self] using hsub_lim
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact sub_pos.mpr hs
    exact (tendsto_heatKernel_convolution hv_t_cont.aestronglyMeasurable
      (.of_forall hMv) hv_t_cont.continuousAt).comp hsub_t
  have hlim2 : Tendsto (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      heatKernel (t - s) (x - y) * (v y s - v y t)) (𝓝[<] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif : UniformContinuousOn (Function.uncurry v)
        (closedBall x₀ r₂ ×ˢ Icc (t - 1) (t + 1)) :=
      ((isCompact_closedBall x₀ r₂).prod isCompact_Icc).uniformContinuousOn_of_continuous
        hv_cd.continuous.continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    have hpos : 0 < min δ 1 := lt_min hδ one_pos
    have hmem : Ioo (t - min δ 1) t ∈ 𝓝[<] t := by
      refine mem_nhdsWithin_iff.mpr ⟨min δ 1, hpos, fun s hs ↦ ?_⟩
      have hs1 := hs.1
      rw [mem_ball, Real.dist_eq, abs_lt] at hs1
      exact ⟨by linarith [hs1.1], hs.2⟩
    filter_upwards [hmem] with s hs
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    have hts_lt : |s - t| < min δ 1 := by
      rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2, hpos]⟩
    have hdiff_le : ∀ y, |v y s - v y t| ≤ ε / 2 := by
      intro y
      by_cases hy : y ∈ closedBall x₀ r₂
      · have hs_mem : (y, s) ∈ closedBall x₀ r₂ ×ˢ Icc (t - 1) (t + 1) :=
          ⟨hy, ⟨by linarith [hs.1, min_le_right δ 1], by linarith [hs.2]⟩⟩
        have ht_mem : (y, t) ∈ closedBall x₀ r₂ ×ˢ Icc (t - 1) (t + 1) :=
          ⟨hy, ⟨by linarith, by linarith⟩⟩
        have hdist : dist (y, s) (y, t) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hts_lt.trans_le (min_le_left _ _)
        simpa [Real.dist_eq] using (hδ_uc (y, s) hs_mem (y, t) ht_mem hdist).le
      · rw [hv_supp y s hy, hv_supp y t hy, sub_self, abs_zero]
        exact (half_pos hε).le
    rw [Real.dist_eq, sub_zero]
    have hint_K : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel (t - s) (x - y))
        volume := (integrable_heatKernel hτ).comp_sub_left x
    have hle_int : ‖∫ y : EuclideanSpace ℝ (Fin n),
        heatKernel (t - s) (x - y) * (v y s - v y t)‖ ≤ ε / 2 := by
      calc ‖∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * (v y s - v y t)‖
          ≤ ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * (ε / 2) := by
            refine norm_integral_le_of_norm_le (hint_K.mul_const (ε / 2)) (.of_forall fun y ↦ ?_)
            rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ _).le, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hdiff_le y) (heatKernel_pos hτ _).le
        _ = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y)) * (ε / 2) :=
            integral_mul_const _ _
        _ = ε / 2 := by
            rw [integral_sub_left_eq_self (heatKernel (t - s)) volume x, integral_heatKernel hτ,
              one_mul]
    exact (show |∫ y, heatKernel (t - s) (x - y) * (v y s - v y t)| ≤ ε / 2 from hle_int).trans_lt
      (half_lt_self hε)
  have hsum : Tendsto (fun s ↦ (heatKernel (t - s) ⋆ fun y ↦ v y t) x +
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * (v y s - v y t))
      (𝓝[<] t) (𝓝 (v x t + 0)) := hlim1.add hlim2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  have hconv_eq : (heatKernel (t - s) ⋆ fun y ↦ v y t) x =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * v y t := by
    rw [convolution_def, ← integral_sub_left_eq_self (fun z ↦
      ContinuousLinearMap.lsmul ℝ ℝ (heatKernel (t - s) z) (v (x - z) t)) volume x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [sub_sub_cancel]
  have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel (t - s) (x - y) * v y t)
      volume :=
    (((contDiff_heatKernel (k := 0) (t - s)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      hv_t_cont).integrable_of_hasCompactSupport hv_t_cpt.mul_left
  have hv_s_cpt : HasCompactSupport (fun y ↦ v y s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) fun y hy ↦ by
      by_contra hnot; exact hy (hv_supp y s hnot)
  have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      heatKernel (t - s) (x - y) * (v y s - v y t)) volume :=
    (((contDiff_heatKernel (k := 0) (t - s)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      ((hv_cd.continuous.comp (continuous_id.prodMk continuous_const)).sub
        hv_t_cont)).integrable_of_hasCompactSupport (hv_s_cpt.sub hv_t_cpt).mul_left
  rw [hconv_eq, ← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Green-identity time derivative for the cutoff heat-kernel pairing. -/
private lemma hasDerivAt_integral_heatKernel_mul_cutoff
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ b₁ t s : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hw_pde : ∀ y ∈ closedBall x₀ r₂, ∀ r ∈ Icc a' b₁,
      deriv (fun q ↦ w y q) r = Δ (fun z ↦ w z r) y)
    (ht_le : t ≤ b₁) (hs : s ∈ Ioo a' t) :
    HasDerivAt
      (fun r ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        heatKernel (t - r) (x - y) *
          (spatialRadialCutoff x₀ r₁ r₂ y * temporalTransition a' t₀ r * w y r))
      (∫ y : EuclideanSpace ℝ (Fin n),
        caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) (y, s) *
          w y s) s := by
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_spatialRadialCutoff x₀ r₁ r₂
  have hη_cpt : HasCompactSupport η := hasCompactSupport_spatialRadialCutoff hr₁ hr₁₂
  have hη_supp : tsupport η ⊆ closedBall x₀ r₂ := tsupport_spatialRadialCutoff_subset hr₁ hr₁₂
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y r ↦ η y * θ r * w y r
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v) :=
    ((hη.comp contDiff_fst).mul (hθ.comp contDiff_snd)).mul hw_cd
  have hv_supp : ∀ y r, y ∉ closedBall x₀ r₂ → v y r = 0 := fun y r hy ↦ by
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hη_supp hm)
    simp [v, hη0]
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hdiff_F := hasDerivAt_integral_heatKernel_mul (x₀ := x₀) (x := x) (r₂ := r₂)
    hτ hv_cd hv_supp
  suffices hint_eq : (∫ y : EuclideanSpace ℝ (Fin n),
      ((-Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) * v y s +
        heatKernel (t - s) (x - y) * deriv (fun r ↦ v y r) s)) =
      ∫ y : EuclideanSpace ℝ (Fin n), caloricCutKernel η θ (x, t) (y, s) * w y s by
    rwa [hint_eq] at hdiff_F
  let Ky : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ heatKernel (t - s) (x - y)
  let ws : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y s
  have hKy_cd : ContDiff ℝ 2 Ky :=
    (contDiff_heatKernel (k := 2) (t - s)).comp (contDiff_const.sub contDiff_id)
  have hws_cd : ContDiff ℝ 2 ws :=
    (hw_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hη_cd2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  have hΔKy : ∀ y, Δ Ky y = Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y) := by
    intro y
    have hrefl : ∀ z : EuclideanSpace ℝ (Fin n),
        AffineIsometryEquiv.pointReflection ℝ ((2 : ℝ)⁻¹ • x) z = x - z := by
      intro z
      simp only [AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      module
    have h1 : Ky = (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) ∘
        (AffineIsometryEquiv.pointReflection ℝ ((2 : ℝ)⁻¹ • x)) := by
      ext z
      simp only [Ky, Function.comp_apply, hrefl z]
    have h2 := congrFun (laplacian_comp_affineIsometryEquiv_right
      (AffineIsometryEquiv.pointReflection ℝ ((2 : ℝ)⁻¹ • x))
      (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ)) y
    rw [← h1] at h2
    rw [h2, Function.comp_apply, hrefl y]
  have hgradKy : ∀ y, ∇ Ky y = -gradHeatKernelExt (t - s) (x - y) := by
    intro y
    have hK_d : HasFDerivAt (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ)
        ((toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradHeatKernelExt (t - s) (x - y))) (x - y) := by
      have hd := ((contDiff_heatKernel (k := 1) (t - s)).differentiable one_ne_zero
        (x - y)).hasFDerivAt
      have hg := gradient_heatKernel_eq hτ (x - y)
      rw [_root_.gradient] at hg
      have heq : fderiv ℝ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y) =
          (toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradHeatKernelExt (t - s) (x - y)) := by
        rw [← hg, (toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply]
      rwa [← heq]
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x - z)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv (by simp)
    have hfd : fderiv ℝ Ky y =
        (toDual ℝ (EuclideanSpace ℝ (Fin n))) (-gradHeatKernelExt (t - s) (x - y)) := by
      have hcomp : HasFDerivAt Ky
          (((toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradHeatKernelExt (t - s) (x - y))).comp
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
        hK_d.comp y hsub
      rw [hcomp.fderiv]
      ext u
      simp [map_neg]
    simp only [_root_.gradient, hfd]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _
  have hgreen : ∫ y, (Ky y * η y) * Δ ws y = ∫ y, Δ (fun z ↦ Ky z * η z) y * ws y :=
    integral_mul_laplacian_eq_of_hasCompactSupport (hKy_cd.mul hη_cd2) hη_cpt.mul_left hws_cd
  have hdv_s : ∀ y, deriv (fun r ↦ v y r) s =
      η y * deriv θ s * ws y + η y * θ s * Δ ws y := by
    intro y
    have hθd : HasDerivAt θ (deriv θ s) s := (hθ.differentiable (by simp) s).hasDerivAt
    have hwd : HasDerivAt (fun r ↦ w y r) (deriv (fun r ↦ w y r) s) s :=
      ((hw_cd.differentiable (by simp) (y, s)).hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_const s y) (hasDerivAt_id' s))).differentiableAt.hasDerivAt
    have hvd : HasDerivAt (fun r ↦ v y r)
        (η y * deriv θ s * w y s + η y * θ s * deriv (fun r ↦ w y r) s) s :=
      ((hθd.const_mul (η y)).mul hwd).congr_deriv (by ring)
    rw [hvd.deriv]
    by_cases hy : y ∈ closedBall x₀ r₂
    · rw [hw_pde y hy s ⟨hs.1.le, hs.2.le.trans ht_le⟩]
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hη_supp hm)
      simp [hη0]
  have hint_A : Integrable (fun y ↦ (-Δ Ky y) * (η y * θ s * ws y)) volume :=
    ((hKy_cd.continuous_laplacian.neg).mul
      ((hη.continuous.mul continuous_const).mul hws_cd.continuous)).integrable_of_hasCompactSupport
        ((hη_cpt.mul_right).mul_right).mul_left
  have hint_B : Integrable (fun y ↦ Ky y * (η y * deriv θ s * ws y)) volume :=
    (hKy_cd.continuous.mul
      ((hη.continuous.mul continuous_const).mul hws_cd.continuous)).integrable_of_hasCompactSupport
        ((hη_cpt.mul_right).mul_right).mul_left
  have hint_AB : Integrable
      (fun y ↦ (-Δ Ky y) * (η y * θ s * ws y) + Ky y * (η y * deriv θ s * ws y)) volume :=
    hint_A.add hint_B
  have hint_C : Integrable (fun y ↦ Ky y * (η y * θ s * Δ ws y)) volume :=
    (hKy_cd.continuous.mul
      ((hη.continuous.mul continuous_const).mul
        hws_cd.continuous_laplacian)).integrable_of_hasCompactSupport
        ((hη_cpt.mul_right).mul_right).mul_left
  have hint_D : Integrable (fun y ↦ θ s * (Δ (fun z ↦ Ky z * η z) y * ws y)) volume :=
    (continuous_const.mul
      (((hKy_cd.mul hη_cd2).continuous_laplacian).mul
        hws_cd.continuous)).integrable_of_hasCompactSupport
        (((hη_cpt.mul_left).laplacian).mul_right).mul_left
  have hsplit1 :
      ∫ y, ((-Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) * v y s +
          heatKernel (t - s) (x - y) * deriv (fun r ↦ v y r) s) =
        (∫ y, (-Δ Ky y) * (η y * θ s * ws y)) +
          (∫ y, Ky y * (η y * deriv θ s * ws y)) +
          (∫ y, Ky y * (η y * θ s * Δ ws y)) := by
    have hrew : (fun y ↦ (-Δ (heatKernel (t - s) : EuclideanSpace ℝ (Fin n) → ℝ) (x - y)) * v y s +
          heatKernel (t - s) (x - y) * deriv (fun r ↦ v y r) s) =
        fun y ↦ ((-Δ Ky y) * (η y * θ s * ws y) + Ky y * (η y * deriv θ s * ws y)) +
          Ky y * (η y * θ s * Δ ws y) := funext fun y ↦ by
      simp only [v, Ky, ws, hΔKy y, hdv_s y]
      ring
    rw [hrew, integral_add hint_AB hint_C, integral_add hint_A hint_B]
  have hC_eq : ∫ y, Ky y * (η y * θ s * Δ ws y) =
      ∫ y, θ s * (Δ (fun z ↦ Ky z * η z) y * ws y) := by
    have h1 : (fun y ↦ Ky y * (η y * θ s * Δ ws y)) =
        fun y ↦ θ s * ((Ky y * η y) * Δ ws y) := funext fun y ↦ by ring
    rw [h1, integral_const_mul, hgreen, ← integral_const_mul]
  rw [hsplit1, hC_eq, ← integral_add hint_A hint_B, ← integral_add hint_AB hint_D]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hleib := (hKy_cd.contDiffAt (x := y)).laplacian_fun_mul (hη_cd2.contDiffAt (x := y))
  simp only [caloricCutKernel, heatKernelExt_of_pos hτ, hleib, hgradKy y, inner_neg_left, Ky, ws]
  ring

/-- Spatial cutoff support identity and continuity for the time-slice kernel integral. -/
private lemma continuous_and_setIntegral_caloricCutKernel_mul
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ b₁ t : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : Continuous (Function.uncurry w))
    (hx : x ∈ ball x₀ r₁) (ht : t ∈ Ioo t₀ b₁) :
    (∀ s, ∫ y : EuclideanSpace ℝ (Fin n),
        caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) (y, s) *
          w y s =
      ∫ y in closedBall x₀ r₂,
        caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) (y, s) *
          w y s) ∧
    Continuous (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) (y, s) *
        w y s) ∧
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) q *
        w q.1 q.2) (closedBall x₀ r₂ ×ˢ Icc a' b₁) volume := by
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  have hη_supp : tsupport η ⊆ closedBall x₀ r₂ := tsupport_spatialRadialCutoff_subset hr₁ hr₁₂
  let r' : ℝ := (dist x x₀ + r₁) / 2
  have hx_dist : dist x x₀ < r₁ := mem_ball.mp hx
  have hrr' : dist x x₀ < r' := by dsimp [r']; linarith
  have hr'r₁ : r' < r₁ := by dsimp [r']; linarith
  have hr'0 : 0 ≤ r' := by dsimp [r']; linarith [dist_nonneg (x := x) (y := x₀)]
  let t₁' : ℝ := (t₀ + t) / 2
  have ht₀t₁' : t₀ < t₁' := by dsimp [t₁']; linarith [ht.1]
  have ht₁'t : t₁' < t := by dsimp [t₁']; linarith [ht.1]
  have hKcut_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (caloricCutKernel η θ))
      ((ball x₀ r' ×ˢ Ioo t₁' (b₁ + 1)) ×ˢ univ) :=
    contDiffOn_caloricCutKernel hr'0 hr'r₁ hr₁₂ hat₀ ht₀t₁'
  have hK_q : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      caloricCutKernel η θ (x, t) q) := by
    have hcomp : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Function.uncurry (caloricCutKernel η θ) ((x, t), q)) :=
      hKcut_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun q ↦ ⟨⟨mem_ball.mpr hrr', ⟨ht₁'t, by linarith [ht.2]⟩⟩, mem_univ q⟩
    simpa only [Function.uncurry_apply_pair] using hcomp
  have hKcut_q_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      caloricCutKernel η θ (x, t) q * w q.1 q.2) := hK_q.mul hw_cont
  have hG_eq_set : ∀ s, (∫ y : EuclideanSpace ℝ (Fin n),
      caloricCutKernel η θ (x, t) (y, s) * w y s) =
      ∫ y in closedBall x₀ r₂, caloricCutKernel η θ (x, t) (y, s) * w y s := by
    intro s
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hη_supp hm)
    have hΔ0 : Δ η y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hη_supp (tsupport_laplacian_subset _ hm))
    have hgrad0 : ∇ η y = 0 := by
      have hopen : (closedBall x₀ r₂)ᶜ ∈ 𝓝 y := isClosed_closedBall.isOpen_compl.mem_nhds hy
      have h0 : η =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.mem_of_superset hopen fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hη_supp hm)
      simp only [_root_.gradient, h0.fderiv_eq, fderiv_const_apply, map_zero]
    simp [caloricCutKernel, hη0, hΔ0, hgrad0]
  have hG_cont : Continuous (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      caloricCutKernel η θ (x, t) (y, s) * w y s) := by
    rw [show (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n), caloricCutKernel η θ (x, t) (y, s) * w y s) =
        fun s ↦ ∫ y in closedBall x₀ r₂, caloricCutKernel η θ (x, t) (y, s) * w y s from
      funext hG_eq_set]
    refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ r₂).prod
      (isCompact_closedBall s₀ 1)).exists_bound_of_continuousOn hKcut_q_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
    · filter_upwards [closedBall_mem_nhds s₀ one_pos] with s _
      exact (hKcut_q_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds s₀ one_pos] with s hs
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
      exact (hB (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
    · exact .of_forall fun y ↦
        (hKcut_q_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
  refine ⟨hG_eq_set, hG_cont, hKcut_q_cont.continuousOn.integrableOn_compact
    ((isCompact_closedBall x₀ r₂).prod isCompact_Icc)⟩

/-- **Derivative-free cutoff Duhamel representation for smooth caloric functions**:
if `w` is globally `C^∞` and solves `∂_t w = Δ w` on `closedBall x₀ r₂ ×ˢ Icc a' b₁`,
then for every `(x, t) ∈ ball x₀ r₁ ×ˢ Ioo t₀ b₁`:
`w x t = ∫ q in (closedBall x₀ r₂ ×ˢ Icc a' b₁), caloricCutKernel η θ (x, t) q * w q.1 q.2`. -/
theorem caloric_eq_setIntegral_cutKernel_of_smooth
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ b₁ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w))
    (hw_pde : ∀ y ∈ closedBall x₀ r₂, ∀ s ∈ Icc a' b₁,
      deriv (fun r ↦ w y r) s = Δ (fun z ↦ w z s) y)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ ball x₀ r₁) (ht : t ∈ Ioo t₀ b₁) :
    w x t = ∫ q in (closedBall x₀ r₂ ×ˢ Icc a' b₁),
      caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) q *
        w q.1 q.2 := by
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_spatialRadialCutoff x₀ r₁ r₂
  have hη_supp : tsupport η ⊆ closedBall x₀ r₂ := tsupport_spatialRadialCutoff_subset hr₁ hr₁₂
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  have ha_lt_t : a' < t := hat₀.trans ht.1
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ η y * θ s * w y s
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v) :=
    ((hη.comp contDiff_fst).mul (hθ.comp contDiff_snd)).mul hw_cd
  have hv_supp : ∀ y r, y ∉ closedBall x₀ r₂ → v y r = 0 := fun y r hy ↦ by
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hη_supp hm)
    simp [v, hη0]
  let F : ℝ → ℝ := fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n), heatKernel (t - s) (x - y) * v y s
  let G : ℝ → ℝ := fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n),
    caloricCutKernel η θ (x, t) (y, s) * w y s
  have hF_deriv : ∀ s ∈ Ioo a' t, HasDerivAt F (G s) s := fun s hs ↦
    hasDerivAt_integral_heatKernel_mul_cutoff hr₁ hr₁₂ hw_cd hw_pde ht.2.le hs
  have hF_a' : F a' = 0 := by
    have h0 : ∀ y, v y a' = 0 := fun y ↦ by
      simp [v, θ, temporalTransition_eq_zero hat₀ le_rfl]
    simp [F, h0]
  have hF_tendsto_t : Tendsto F (𝓝[<] t) (𝓝 (w x t)) := by
    have hvxt : v x t = w x t := by
      simp [v, η, θ, spatialRadialCutoff_eq_one hr₁ hr₁₂ (ball_subset_closedBall hx),
        temporalTransition_eq_one hat₀ ht.1.le]
    simpa only [F, hvxt] using tendsto_integral_heatKernel_mul_left (x₀ := x₀) (x := x) (r₂ := r₂)
      (t := t) hv_cd hv_supp
  have hF_tendsto_a' : Tendsto F (𝓝[>] a') (𝓝 (F a')) :=
    (hasDerivAt_integral_heatKernel_mul (x₀ := x₀) (x := x) (r₂ := r₂)
      (sub_pos.mpr ha_lt_t) hv_cd hv_supp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hG_eq_set, hG_cont, hKcut_q_int⟩ :=
    continuous_and_setIntegral_caloricCutKernel_mul hr₁ hr₁₂ hat₀ hw_cd.continuous hx ht
  have hftc : ∫ s in a'..t, G s = w x t - F a' :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha_lt_t hF_deriv
      (hG_cont.intervalIntegrable a' t) hF_tendsto_a' hF_tendsto_t
  rw [hF_a', sub_zero] at hftc
  have hG_zero_ge : ∀ s, t ≤ s → G s = 0 := fun s hs ↦ by
    have h0 : ∀ y, caloricCutKernel η θ (x, t) (y, s) = 0 := fun y ↦
      caloricCutKernel_eq_zero_of_le η θ hs
    simp [G, h0]
  have hint_split : ∫ s in a'..t, G s = ∫ s in Icc a' b₁, G s := by
    rw [intervalIntegral.integral_of_le ha_lt_t.le, ← integral_Icc_eq_integral_Ioc]
    have hsub : Icc a' t ⊆ Icc a' b₁ := Icc_subset_Icc_right ht.2.le
    rw [← integral_indicator isClosed_Icc.measurableSet,
      ← integral_indicator isClosed_Icc.measurableSet]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs1 : s ∈ Icc a' t
    · rw [indicator_of_mem hs1, indicator_of_mem (hsub hs1)]
    · rw [indicator_of_notMem hs1]
      by_cases hs2 : s ∈ Icc a' b₁
      · rw [indicator_of_mem hs2]
        have hts : t < s := by
          by_contra hle
          exact hs1 ⟨hs2.1, not_lt.mp hle⟩
        exact (hG_zero_ge s hts.le).symm
      · rw [indicator_of_notMem hs2]
  rw [← hftc, hint_split]
  have hfub : ∫ q in closedBall x₀ r₂ ×ˢ Icc a' b₁,
      caloricCutKernel η θ (x, t) q * w q.1 q.2 =
      ∫ s in Icc a' b₁, ∫ y in closedBall x₀ r₂,
        caloricCutKernel η θ (x, t) (y, s) * w y s := by
    have hprod_meas : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict
        (closedBall x₀ r₂ ×ˢ Icc a' b₁) =
        (volume.restrict (closedBall x₀ r₂)).prod (volume.restrict (Icc a' b₁)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod_meas]
    exact integral_prod_symm _ (hprod_meas ▸ hKcut_q_int)
  rw [hfub]
  refine setIntegral_congr_fun isClosed_Icc.measurableSet fun s _ ↦ hG_eq_set s

end CutoffDuhamel

end TauCeti.PDE
