/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Weakly Singular Harmonic Layer Kernels and `C⁰ → C^{0,α}` Double-Layer Mapping

Weakly singular kernel bounds, far-field gradient estimates, surface-kernel integrability and
integral bounds, and the boundedness `W_{∂Ω} : C⁰(∂Ω) →L[ℝ] C^{0,α}(∂Ω)` on bounded `C^{1,α}`
domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`) under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.mkFrontierHolderCLM`:
  continuous linear map constructor into
  `TauCeti.HolderSpace α E ℝ`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryOpC0ToHolderCLM`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryOpHolderZeroCLM`:
  continuous linear
  operators `W_{∂Ω} : C⁰(∂Ω) →L[ℝ] C^{0,α}(∂Ω)` and `C^{0,0}(∂Ω) →L[ℝ] C^{0,α}(∂Ω)`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_doubleLayerKernel_le`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_adjointDoubleLayerKernel_le`:
  weakly singular kernel
  bounds on bounded `C^{1,α}` domains.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_doubleLayerBoundaryOp_holder_bound`: uniform
  `C^{0,α}(∂Ω)` estimate for `W_{∂Ω}` acting on bounded measurable densities.

## References

* C. Miranda, *Atti Accad. Naz. Lincei Mem.* (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open HolderPotential (doubleLayerBoundaryOp doubleLayerPotential extFrontierFun
  laplaceFundamentalSolution)
open TauCeti (HolderSpace)
open TauCeti.PDE (IsBoundedCkHolderDomain c1OutwardNormal euclideanSurfaceMeasure)
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section KernelBounds

private lemma coe_le_one_of_ckDomain {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def kernelConst (n : ℕ) : ℝ :=
  ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

private lemma kernelConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kernelConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private lemma eq_of_two_mul_norm_sub_le_zero {E : Type*} [NormedAddCommGroup E]
    {x₁ x₂ : E} (h : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - x₂‖) : x₁ = x₂ := by
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x₁ - x₂)]))

private lemma rpow_div_two_nat_le {r x p : ℝ} {k : ℕ} (hr : 0 < r) (hp : p ≤ 0)
    (hx : r / 2 ≤ x) (hpk : -p = k) : x ^ p ≤ (2 : ℝ) ^ k * r ^ p :=
  (Real.rpow_le_rpow_of_nonpos (half_pos hr) hx hp).trans_eq (by
    rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, hpk,
      Real.rpow_natCast, mul_comm])

private lemma half_norm_sub_le_of_two_mul_le {E : Type*} [NormedAddCommGroup E]
    {x₁ x₂ y : E} (h : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖) : ‖x₂ - y‖ / 2 ≤ ‖x₁ - y‖ := by
  have h1 := norm_add_le (x₂ - x₁) (x₁ - y); rw [sub_add_sub_cancel, norm_sub_rev x₂ x₁] at h1
  linarith

private lemma rpow_one_add_le_mul_rpow {a b α : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (1 + α) ≤ a * b ^ α := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) ha

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma abs_norm_rpow_neg_sub_le {n : ℕ}
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} (h : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖) :
    |‖x₁ - y‖ ^ (-(n : ℝ)) - ‖x₂ - y‖ ^ (-(n : ℝ))| ≤
      (n : ℝ) * (2 : ℝ) ^ (n + 1) * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ (-(n : ℝ) - 1) := by
  by_cases hxy : x₂ = y
  · subst hxy; obtain rfl := eq_of_two_mul_norm_sub_le_zero h; simp
  have hpos : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hz_low : ∀ z ∈ closedBall (x₂ - y) ‖x₁ - x₂‖, ‖x₂ - y‖ / 2 ≤ ‖z‖ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; have ht := norm_add_le ((x₂ - y) - z) z
    rw [sub_add_cancel, norm_sub_rev (x₂ - y) z] at ht; linarith
  have hmvt : ‖‖x₁ - y‖ ^ (-(n : ℝ)) - ‖x₂ - y‖ ^ (-(n : ℝ))‖ ≤
      (n : ℝ) * (2 : ℝ) ^ (n + 1) * ‖x₂ - y‖ ^ (-(n : ℝ) - 1) * ‖(x₁ - y) - (x₂ - y)‖ :=
    (convex_closedBall (x₂ - y) ‖x₁ - x₂‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (TauCeti.hasFDerivAt_norm_rpow_of_ne (-(n : ℝ))
        (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hpos) (hz_low z hz)))).differentiableAt)
      (fun z hz ↦ by
        rw [TauCeti.norm_fderiv_norm_rpow_of_ne (-(n : ℝ))
          (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hpos) (hz_low z hz))),
          abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
        exact (mul_le_mul_of_nonneg_left (rpow_div_two_nat_le (k := n + 1) hpos (by linarith)
          (hz_low z hz) (by push_cast; ring)) (Nat.cast_nonneg n)).trans_eq (by ring))
      (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm, show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel])
  rw [Real.norm_eq_abs, show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma abs_fderiv_laplace_sub_apply_le {n : ℕ} (hn : 3 ≤ n)
    {x₁ x₂ y v : EuclideanSpace ℝ (Fin n)} (h : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖)
    {A B : ℝ} (hA : |⟪x₁ - x₂, v⟫_ℝ| ≤ A) (hB : |⟪x₂ - y, v⟫_ℝ| ≤ B) :
    |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) v -
        fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) v| ≤
      kernelConst n * ((2 : ℝ) ^ n * A * ‖x₂ - y‖ ^ (-(n : ℝ)) +
        (n : ℝ) * (2 : ℝ) ^ (n + 1) * B * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ (-(n : ℝ) - 1)) := by
  have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  by_cases hxy : x₂ = y
  · subst hxy; obtain rfl := eq_of_two_mul_norm_sub_le_zero h; have := (abs_nonneg _).trans hA
    simp only [sub_self, norm_zero, abs_zero, mul_zero, add_zero, zero_mul]; positivity
  have hpos : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrpow₁ := rpow_div_two_nat_le hpos (neg_nonpos.mpr (Nat.cast_nonneg n))
    (half_norm_sub_le_of_two_mul_le h) (by ring : -(-(n : ℝ)) = n)
  rw [HolderPotential.fderiv_laplaceFundamentalSolution_apply (by omega : n ≠ 2),
    HolderPotential.fderiv_laplaceFundamentalSolution_apply (by omega : n ≠ 2)]
  change |(kernelConst n * _) * _ - (kernelConst n * _) * _| ≤ _
  rw [show ⟪x₁ - y, v⟫_ℝ = ⟪x₁ - x₂, v⟫_ℝ + ⟪x₂ - y, v⟫_ℝ by
      rw [← inner_add_left, sub_add_sub_cancel],
    show kernelConst n * ‖x₁ - y‖ ^ (-(n : ℝ)) * (⟪x₁ - x₂, v⟫_ℝ + ⟪x₂ - y, v⟫_ℝ) -
        kernelConst n * ‖x₂ - y‖ ^ (-(n : ℝ)) * ⟪x₂ - y, v⟫_ℝ =
      kernelConst n * (⟪x₁ - x₂, v⟫_ℝ * ‖x₁ - y‖ ^ (-(n : ℝ)) +
        ⟪x₂ - y, v⟫_ℝ * (‖x₁ - y‖ ^ (-(n : ℝ)) - ‖x₂ - y‖ ^ (-(n : ℝ)))) by ring,
    abs_mul, abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hc_pos.le
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (mul_le_mul hA hrpow₁ (Real.rpow_nonneg (norm_nonneg _) _)
      ((abs_nonneg _).trans hA)).trans_eq (by ring)
  · rw [abs_mul]; exact (mul_le_mul hB (abs_norm_rpow_neg_sub_le h) (abs_nonneg _)
      ((abs_nonneg _).trans hB)).trans_eq (by ring)

/-- Weakly singular bound for the double-layer kernel on any bounded `C^{1,α}` domain (`n ≥ 3`). -/
theorem abs_doubleLayerKernel_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |fderiv ℝ (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal (by omega : 0 < n) Ω y)| ≤
        C * ‖x - y‖ ^ (1 + (α : ℝ) - (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hnc⟩ := abs_inner_sub_c1OutwardNormal_le hΩ
  have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  refine ⟨kernelConst n * C₀, mul_pos hc_pos hC₀, fun x hx y hy ↦ ?_⟩
  rw [HolderPotential.fderiv_laplaceFundamentalSolution_apply (by omega : n ≠ 2)]
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, norm_zero, inner_zero_left, mul_zero, abs_zero]; positivity
  have hpow := rpow_mul_rpow_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (show -(n : ℝ) + (1 + (α : ℝ)) = 1 + (α : ℝ) - n by ring)
  change |(kernelConst n * ‖x - y‖ ^ (-(n : ℝ))) * _| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (mul_le_mul_of_nonneg_left (hnc x hx y hy) (by positivity)).trans_eq
    (by linear_combination kernelConst n * C₀ * hpow)

/-- Weakly singular bound for the adjoint double-layer kernel on bounded `C^{1,α}` domains
(`n ≥ 3`). -/
theorem abs_adjointDoubleLayerKernel_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |fderiv ℝ (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal (by omega : 0 < n) Ω x)| ≤
        C * ‖x - y‖ ^ (1 + (α : ℝ) - (n : ℝ)) :=
  let ⟨C, hC, hbd⟩ := abs_doubleLayerKernel_le hn hΩ
  ⟨C, hC, fun x hx y hy ↦ by
    have h1 := hbd y hy x hx; rwa [show y - x = -(x - y) by abel,
      HolderPotential.fderiv_laplaceFundamentalSolution_neg (by omega), neg_apply, abs_neg,
      norm_neg] at h1⟩

/-- Smooth far-field gradient difference bound for the Laplace fundamental solution. -/
theorem exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ x₂ y : EuclideanSpace ℝ (Fin n), 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
      ‖fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)‖ ≤
        C * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ (-(n : ℝ)) := by
  have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  refine ⟨kernelConst n * ((2 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ (n + 1)), by positivity,
    fun x₁ x₂ y hxy ↦ ?_⟩
  by_cases hx2y : x₂ = y
  · subst hx2y; obtain rfl := eq_of_two_mul_norm_sub_le_zero hxy; simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, Real.norm_eq_abs]
  have hpow := rpow_mul_rpow_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hx2y))
    (show (1 : ℝ) + (-(n : ℝ) - 1) = -n by ring); rw [Real.rpow_one] at hpow
  exact (abs_fderiv_laplace_sub_apply_le hn hxy (abs_real_inner_le_norm (x₁ - x₂) v)
    (abs_real_inner_le_norm (x₂ - y) v)).trans_eq (by
      linear_combination (kernelConst n * (n : ℝ) * (2 : ℝ) ^ (n + 1) * ‖x₁ - x₂‖ * ‖v‖) * hpow)

private lemma abs_fderiv_sub_normal_of_two_mul_le_aux {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      ∀ z ∈ ({x₂, y} : Set (EuclideanSpace ℝ (Fin n))), 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω z) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω z)| ≤
          C * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) := by
  obtain ⟨C_nc, hC_nc, hnc⟩ := abs_inner_sub_c1OutwardNormal_le hΩ
  obtain ⟨K_ν, hK_ν⟩ := HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain
    (coe_le_one_of_ckDomain hΩ) hΩ
  have hc_pos := kernelConst_pos (by omega : 1 ≤ n); let A := C_nc + (K_ν : ℝ)
  refine ⟨kernelConst n * ((2 : ℝ) ^ n * A + (n : ℝ) * (2 : ℝ) ^ (n + 1) * A), by positivity,
    fun x₁ hx₁ x₂ hx₂ y hy z hz hxy ↦ ?_⟩
  by_cases hx2y : x₂ = y
  · subst hx2y; obtain rfl := eq_of_two_mul_norm_sub_le_zero hxy
    simp only [sub_self, norm_zero, abs_zero, mul_zero, zero_mul, le_refl]
  have hpos : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2y)
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; have hA : C_nc ≤ A := le_add_of_nonneg_right
    K_ν.coe_nonneg
  have hAB : |⟪x₁ - x₂, ν z⟫_ℝ| ≤ A * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ (α : ℝ) ∧
      |⟪x₂ - y, ν z⟫_ℝ| ≤ A * ‖x₂ - y‖ ^ (1 + (α : ℝ)) := by
    have hpow := rpow_one_add_le_mul_rpow α.coe_nonneg (norm_nonneg (x₁ - x₂))
      (by linarith [norm_nonneg (x₁ - x₂)] : ‖x₁ - x₂‖ ≤ ‖x₂ - y‖)
    rcases mem_insert_iff.mp hz with rfl | hz_y
    · refine ⟨((hnc x₁ hx₁ z hx₂).trans (mul_le_mul_of_nonneg_left hpow hC_nc.le)).trans
        (by rw [← mul_assoc]; gcongr), ?_⟩
      have h1 := hnc y hy z hx₂; rw [← neg_sub z y, inner_neg_left, abs_neg, norm_neg] at h1
      exact h1.trans (by gcongr)
    · rw [mem_singleton_iff] at hz_y; subst hz_y
      have h1 : |⟪x₁ - x₂, ν x₂⟫_ℝ| ≤ C_nc * ‖x₁ - x₂‖ * ‖x₂ - z‖ ^ (α : ℝ) :=
        ((hnc x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_left hpow hC_nc.le)).trans_eq (by ring)
      have hhold := hK_ν.dist_le hy hx₂; rw [dist_eq_norm, dist_eq_norm, norm_sub_rev z x₂] at hhold
      have h2 : |⟪x₁ - x₂, ν z - ν x₂⟫_ℝ| ≤ (K_ν : ℝ) * ‖x₁ - x₂‖ * ‖x₂ - z‖ ^ (α : ℝ) :=
        ((abs_real_inner_le_norm (x₁ - x₂) (ν z - ν x₂)).trans
          (mul_le_mul_of_nonneg_left hhold (norm_nonneg _))).trans_eq (by ring)
      refine ⟨?_, (hnc x₂ hx₂ z hy).trans (by gcongr)⟩
      rw [show ⟪x₁ - x₂, ν z⟫_ℝ = ⟪x₁ - x₂, ν x₂⟫_ℝ + ⟪x₁ - x₂, ν z - ν x₂⟫_ℝ by
        rw [inner_sub_right]; ring]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [A]; ring))
  have hpow1 := rpow_mul_rpow_eq hpos (show (α : ℝ) + -(n : ℝ) = (α : ℝ) - n by ring)
  have hpow2 := rpow_mul_rpow_eq hpos (show 1 + (α : ℝ) + (-(n : ℝ) - 1) = (α : ℝ) - n by ring)
  exact (abs_fderiv_laplace_sub_apply_le hn hxy hAB.1 hAB.2).trans_eq (by
    linear_combination (kernelConst n * (2 : ℝ) ^ n * A * ‖x₁ - x₂‖) * hpow1 +
      (kernelConst n * (n : ℝ) * (2 : ℝ) ^ (n + 1) * A * ‖x₁ - x₂‖) * hpow2)

/-- Far-field difference bound for the double-layer kernel on `C^{1,α}` domains (`n ≥ 3`). -/
theorem exists_abs_doubleLayerKernel_sub_le_of_two_mul_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (c1OutwardNormal (by omega : 0 < n) Ω y) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω y)| ≤
          C * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) :=
  let ⟨C, hC, hbd⟩ := abs_fderiv_sub_normal_of_two_mul_le_aux hn hΩ
  ⟨C, hC, fun x₁ hx₁ x₂ hx₂ y hy h ↦ hbd x₁ hx₁ x₂ hx₂ y hy y (Or.inr rfl) h⟩

/-- Far-field difference bound for `∇S_n(x₁ - y) - ∇S_n(x₂ - y)` paired against `ν_Ω(x₂)`. -/
theorem exists_abs_fderiv_laplaceFundamentalSolution_sub_normal_le_of_two_mul_le {n : ℕ}
    {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂)| ≤
          C * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) :=
  let ⟨C, hC, hbd⟩ := abs_fderiv_sub_normal_of_two_mul_le_aux hn hΩ
  ⟨C, hC, fun x₁ hx₁ x₂ hx₂ y hy h ↦ hbd x₁ hx₁ x₂ hx₂ y hy x₂ (Or.inl rfl) h⟩

/-- Far-field difference bound for the adjoint double-layer kernel on `C^{1,α}` domains
(`n ≥ 3`). -/
theorem exists_abs_adjointDoubleLayerKernel_sub_le_of_two_mul_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₁) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂)| ≤
          C * (‖x₁ - x₂‖ ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ)) +
            ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hc_pos := kernelConst_pos hn1
  obtain ⟨C_d, _, hdiff⟩ :=
    exists_abs_fderiv_laplaceFundamentalSolution_sub_normal_le_of_two_mul_le hn hΩ
  obtain ⟨K_ν, hK_ν⟩ := HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain
    (coe_le_one_of_ckDomain hΩ) hΩ
  let C := max (kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ)) C_d + 1
  refine ⟨C, by positivity, fun x₁ hx₁ x₂ hx₂ y hy hxy ↦ ?_⟩
  by_cases hx2y : x₂ = y
  · subst hx2y; obtain rfl := eq_of_two_mul_norm_sub_le_zero hxy
    simp only [sub_self, norm_zero, abs_zero, zero_mul]; positivity
  have hpos : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2y)
  have hlow := half_norm_sub_le_of_two_mul_le hxy; let ν := c1OutwardNormal (by omega : 0 < n) Ω
  have hle_op := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)) (ν x₁ - ν x₂)
  rw [Real.norm_eq_abs, HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)
    (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hpos) hlow))] at hle_op
  have hpow := rpow_div_two_nat_le (k := n - 1) hpos
    (sub_nonpos.mpr (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)) hlow
    (by rw [neg_sub]; simpa using (Nat.cast_sub hn1).symm)
  have hν_dist := hK_ν.dist_le hx₁ hx₂; rw [dist_eq_norm, dist_eq_norm] at hν_dist
  have ht1 : |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁ - ν x₂)| ≤
      C * ‖x₁ - x₂‖ ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ)) := by
    refine (hle_op.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hc_pos.le) hν_dist
      (norm_nonneg _) (by positivity))).trans ?_
    change (kernelConst n * ((2 : ℝ) ^ (n - 1) * ‖x₂ - y‖ ^ (1 - (n : ℝ)))) *
      ((K_ν : ℝ) * ‖x₁ - x₂‖ ^ (α : ℝ)) ≤ _
    have hC1 : kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) ≤ C := (le_max_left _ _).trans (by
      linarith)
    rw [show (kernelConst n * ((2 : ℝ) ^ (n - 1) * ‖x₂ - y‖ ^ (1 - (n : ℝ)))) *
        ((K_ν : ℝ) * ‖x₁ - x₂‖ ^ (α : ℝ)) =
      (kernelConst n * 2 ^ (n - 1) * (K_ν : ℝ)) * ‖x₁ - x₂‖ ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ))
      by ring]; gcongr
  have hC2 : C_d ≤ C := (le_max_right _ _).trans (by linarith)
  have ht2 := (hdiff x₁ hx₁ x₂ hx₂ y hy hxy).trans (by gcongr : _ ≤ C * ‖x₁ - x₂‖ * _)
  rw [show fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁) -
      fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂) =
    fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁ - ν x₂) +
      (fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₂) -
        fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂)) by rw [map_sub]; ring]
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

end KernelBounds

section SurfaceMeasureAndIntegrals

/-- Every singleton has Euclidean `(n - 1)`-surface measure zero on a bounded Lipschitz domain
when `n ≥ 2`. -/
theorem surfaceMeasure_singleton_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    (p : EuclideanSpace ℝ (Fin n)) : euclideanSurfaceMeasure Ω {p} = 0 := by
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply' isClosed_frontier.measurableSet, inter_self] at hlt
  have hfin : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]; exact ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨C_σ, _, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedLipschitzDomain hΩ
  have htoReal : (euclideanSurfaceMeasure Ω {p}).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M := max C_σ 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hM)
    let r : ℝ := 1 / ((k : ℝ) + 1); have hr : 0 < r := by positivity
    have h1 := (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr)))).trans (hσ_ball p hr.le)
    have hrpow : r ^ (n - 1) ≤ r := by
      simpa using pow_le_pow_of_le_one hr.le (div_le_one_of_le₀ (by linarith) (by positivity))
        (by omega : 1 ≤ n - 1)
    have h2 : C_σ * r ^ (n - 1) ≤ M * r := mul_le_mul (le_max_left _ _) hrpow (by positivity) hM.le
    linarith [(mul_le_mul_of_nonneg_left hk.le hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')]
  exact ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm htoReal ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)

/-- `AEStronglyMeasurable` for the outward unit normal with respect to Euclidean surface measure. -/
theorem aestronglyMeasurable_c1OutwardNormal {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    AEStronglyMeasurable (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω)
      (euclideanSurfaceMeasure Ω) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact (TauCeti.PDE.continuousOn_c1OutwardNormal
    (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ)).aestronglyMeasurable
    isClosed_frontier.measurableSet

/-- `AEStronglyMeasurable` for the zero-extension of a continuous boundary function. -/
theorem aestronglyMeasurable_extFrontierFun_of_continuous {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : frontier Ω → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (extFrontierFun Ω f) (euclideanSurfaceMeasure Ω) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact (continuousOn_iff_continuous_domRestrict.mpr
    (hf.congr fun z ↦ (HolderPotential.extFrontierFun_of_mem f
        z.property).symm)).aestronglyMeasurable
    isClosed_frontier.measurableSet

/-- Any property holding pointwise on `frontier Ω` holds `euclideanSurfaceMeasure Ω`-a.e. -/
theorem ae_surface_of_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : ∀ y ∈ frontier Ω, P y) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), P y := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall hP

private lemma nonneg_of_ae_abs_le_surface {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) : 0 ≤ M := by
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain hΩ.nonempty
  have : NeBot (ae (euclideanSurfaceMeasure Ω)) := ae_neBot.mpr fun h0 ↦ by simp [h0] at hpos
  obtain ⟨y, hy⟩ := hM.exists; exact (abs_nonneg (μ y)).trans hy

private lemma aestronglyMeasurable_fderiv_laplace_paired {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μm : Measure (EuclideanSpace ℝ (Fin n))} (hv : AEStronglyMeasurable v μm) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y) (v y)) μm := by
  rw [show (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y) (v y)) = fun y ↦
      kernelConst n * ‖x - y‖ ^ (-(n : ℝ)) * ⟪x - y, v y⟫_ℝ from
    funext fun y ↦ HolderPotential.fderiv_laplaceFundamentalSolution_apply (by omega) _ _]
  exact (measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
    _)).aestronglyMeasurable.mul
    ((continuous_const.sub continuous_id).aestronglyMeasurable.inner hv)

private lemma ae_abs_kernel_mul_le {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K μ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {C_k M : ℝ}
    (hC_k : 0 ≤ C_k)
    (hK : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |K y| ≤ C_k * ‖x - y‖ ^ (1 + (α : ℝ) - (n : ℝ)))
    (hμ : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω),
      |K y * μ y| ≤ (C_k * M) * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
  filter_upwards [hK, hμ] with y hKy hμy
  rw [abs_mul, show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
  exact (mul_le_mul hKy hμy (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_kernel_mul_of_ae_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {K μ : EuclideanSpace ℝ (Fin n) → ℝ} {C_k M : ℝ}
    (hK_m : AEStronglyMeasurable K (euclideanSurfaceMeasure Ω))
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) (x : EuclideanSpace ℝ (Fin n))
    (hK_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω),
      |K y| ≤ C_k * ‖x - y‖ ^ (1 + (α : ℝ) - (n : ℝ))) :
    Integrable (fun y ↦ K y * μ y) (euclideanSurfaceMeasure Ω) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hα_le := coe_le_one_of_ckDomain hΩ
  obtain ⟨_, _, hglob⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  have := nonneg_of_ae_abs_le_surface hΩ hM
  refine Integrable.mono' ((hglob x).1.const_mul (max C_k 0 * M)) (hK_m.mul hμ_m) ?_
  filter_upwards [hK_bd, hM] with y hKy hμy
  rw [Real.norm_eq_abs, abs_mul, show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
  exact (mul_le_mul (hKy.trans (mul_le_mul_of_nonneg_right (le_max_left C_k 0)
    (Real.rpow_nonneg (norm_nonneg _) _))) hμy (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Surface integrability of the double-layer kernel multiplied by a bounded measurable density. -/
theorem integrable_doubleLayerKernel_mul {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω y) * μ y)
      (euclideanSurfaceMeasure Ω) :=
  let ⟨_, _, hk⟩ := abs_doubleLayerKernel_le hn hΩ
  integrable_kernel_mul_of_ae_le hn hα₀ hΩ (aestronglyMeasurable_fderiv_laplace_paired hn x
    (aestronglyMeasurable_c1OutwardNormal hΩ)) hμ_m hM x (ae_surface_of_frontier fun y hy ↦
    hk x hx y hy)

/-- Surface integrability of the adjoint double-layer kernel multiplied by a bounded measurable
density. -/
theorem integrable_adjointDoubleLayerKernel_mul {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω x) * μ y)
      (euclideanSurfaceMeasure Ω) :=
  let ⟨_, _, hk⟩ := abs_adjointDoubleLayerKernel_le hn hΩ
  integrable_kernel_mul_of_ae_le hn hα₀ hΩ (aestronglyMeasurable_fderiv_laplace_paired hn x
    aestronglyMeasurable_const) hμ_m hM x (ae_surface_of_frontier fun y hy ↦ hk x hx y hy)

/-- Monotone `L¹` surface-integral comparison against a radial power `‖x - y‖ ^ p`. -/
theorem abs_setIntegral_mono_rpow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {p M_T C_g : ℝ} (hC_g : 0 ≤ C_g) (hST : S ⊆ T)
    (hT_int : IntegrableOn (fun y ↦ ‖x - y‖ ^ p) T (euclideanSurfaceMeasure Ω))
    (hT_le : ∫ y in T, ‖x - y‖ ^ p ∂(euclideanSurfaceMeasure Ω) ≤ M_T)
    (hg_int : IntegrableOn g S (euclideanSurfaceMeasure Ω))
    (hg_bd : ∀ᵐ y ∂((euclideanSurfaceMeasure Ω).restrict S), |g y| ≤ C_g * ‖x - y‖ ^ p) :
    |∫ y in S, g y ∂(euclideanSurfaceMeasure Ω)| ≤ C_g * M_T := by
  let σ := euclideanSurfaceMeasure Ω
  calc |∫ y in S, g y ∂σ| ≤ ∫ y in S, ‖g y‖ ∂σ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y in S, C_g * ‖x - y‖ ^ p ∂σ := setIntegral_mono_ae_restrict hg_int.norm
        ((hT_int.mono_set hST).const_mul C_g)
        (by filter_upwards [hg_bd] with y hy; simpa [Real.norm_eq_abs])
    _ ≤ ∫ y in T, C_g * ‖x - y‖ ^ p ∂σ := setIntegral_mono_set (hT_int.const_mul C_g)
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ h ↦ hST h)
    _ ≤ C_g * M_T := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hT_le hC_g

/-- Exterior-ball surface integral bound for far-field differences bounded by
`C_f * d * ‖x₂ - y‖ ^ (-(n - α))`. -/
theorem abs_setIntegral_compl_ball_rpow_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₂ : EuclideanSpace ℝ (Fin n)}
    {C_ext C_f d : ℝ} (hd : 0 < d) (hC_f : 0 ≤ C_f)
    (hext : IntegrableOn (fun y ↦ ‖x₂ - y‖ ^ (-((n : ℝ) - (α : ℝ))))
        (Metric.ball x₂ (2 * d))ᶜ (euclideanSurfaceMeasure Ω) ∧
      ∫ y in (Metric.ball x₂ (2 * d))ᶜ, ‖x₂ - y‖ ^ (-((n : ℝ) - (α : ℝ)))
          ∂(euclideanSurfaceMeasure Ω) ≤
        C_ext * (2 * d) ^ ((n : ℝ) - 1 - ((n : ℝ) - (α : ℝ))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : IntegrableOn f (Metric.ball x₂ (2 * d))ᶜ (euclideanSurfaceMeasure Ω))
    (hf_bd : ∀ᵐ y ∂((euclideanSurfaceMeasure Ω).restrict (Metric.ball x₂ (2 * d))ᶜ),
      |f y| ≤ C_f * d * ‖x₂ - y‖ ^ (-((n : ℝ) - (α : ℝ)))) :
    |∫ y in (Metric.ball x₂ (2 * d))ᶜ, f y ∂(euclideanSurfaceMeasure Ω)| ≤
      C_f * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * d ^ (α : ℝ) := by
  refine (abs_setIntegral_mono_rpow (by positivity) Subset.rfl hext.1 hext.2 hf_int hf_bd).trans_eq
    ?_
  rw [show (n : ℝ) - 1 - ((n : ℝ) - (α : ℝ)) = (α : ℝ) - 1 by ring, Real.mul_rpow two_pos.le hd.le]
  have hdp := rpow_mul_rpow_eq hd (show (1 : ℝ) + ((α : ℝ) - 1) = (α : ℝ) by ring)
  rw [Real.rpow_one] at hdp; linear_combination (C_f * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)) * hdp

/-- Surface-integral bound on a subset `A ⊆ B` from an a.e. constant bound and a measure bound on
`B`. -/
theorem abs_setIntegral_le_of_ae_le_const {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (euclideanSurfaceMeasure Ω)] {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f A (euclideanSurfaceMeasure Ω)) {M C_B : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ᵐ y ∂((euclideanSurfaceMeasure Ω).restrict A), |f y| ≤ M)
    (hσ_B : ((euclideanSurfaceMeasure Ω) B).toReal ≤ C_B) :
    |∫ y in A, f y ∂(euclideanSurfaceMeasure Ω)| ≤ M * C_B := by
  let σ := euclideanSurfaceMeasure Ω
  calc |∫ y in A, f y ∂σ| ≤ ∫ y in A, ‖f y‖ ∂σ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ in A, M ∂σ := setIntegral_mono_ae_restrict hf.norm
        (integrableOn_const (hs := (measure_lt_top σ A).ne))
        (by filter_upwards [hf_bd] with y hy; simpa [Real.norm_eq_abs])
    _ ≤ M * C_B := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono hAB)).trans hσ_B) hM

/-- Near-field surface integral estimate on `B(x₂, 2‖x₁ - x₂‖)` for differences of weakly singular
integrands. -/
theorem abs_integral_ball_sub_le_of_rpow_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C_loc : ℝ}
    (hball : ∀ x : EuclideanSpace ℝ (Fin n), ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (Metric.ball x δ)
        (euclideanSurfaceMeasure Ω) ∧
      ∫ y in Metric.ball x δ, ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(euclideanSurfaceMeasure Ω) ≤
        C_loc * δ ^ ((n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ))))
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {A : ℝ}
    (hA : 0 ≤ A) (hd : 0 < ‖x₁ - x₂‖) (hF₁_int : Integrable F₁ (euclideanSurfaceMeasure Ω))
    (hF₂_int : Integrable F₂ (euclideanSurfaceMeasure Ω))
    (hF₁_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω),
      |F₁ y| ≤ A * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))))
    (hF₂_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω),
      |F₂ y| ≤ A * ‖x₂ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) :
    |∫ y in Metric.ball x₂ (2 * ‖x₁ - x₂‖), (F₁ - F₂) y ∂(euclideanSurfaceMeasure Ω)| ≤
      C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * A * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  let d := ‖x₁ - x₂‖
  have hsub : Metric.ball x₂ (2 * d) ⊆ Metric.ball x₁ (3 * d) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub x₁ x₂ y).trans_lt (by dsimp [d] at hy ⊢; linarith)
  have h1 := abs_setIntegral_mono_rpow hA hsub (hball x₁ (by positivity : 0 < 3 * d)).1
    (hball x₁ (by positivity : 0 < 3 * d)).2 hF₁_int.integrableOn (ae_restrict_of_ae hF₁_bd)
  have h2 := abs_setIntegral_mono_rpow hA Subset.rfl (hball x₂ (by positivity : 0 < 2 * d)).1
    (hball x₂ (by positivity : 0 < 2 * d)).2 hF₂_int.integrableOn (ae_restrict_of_ae hF₂_bd)
  rw [show (n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ)) = (α : ℝ) by ring,
    Real.mul_rpow (by norm_num) hd.le] at h1 h2
  change |∫ y in Metric.ball x₂ (2 * d), (F₁ y - F₂ y) ∂_| ≤ _
  rw [integral_sub hF₁_int.integrableOn hF₂_int.integrableOn]
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

end SurfaceMeasureAndIntegrals

section DoubleLayerBoundaryOp

private lemma ae_abs_extFrontierFun_bcf_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (μ : BoundedContinuousFunction (frontier Ω) ℝ) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ :=
  ae_surface_of_frontier fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy]; exact μ.norm_coe_le_norm ⟨y, hy⟩

private lemma integral_mul_add_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {K f g : α → ℝ} (hf : Integrable (fun y ↦ K y * f y) μ)
    (hg : Integrable (fun y ↦ K y * g y) μ) :
    ∫ y, K y * (f + g) y ∂μ = ∫ y, K y * f y ∂μ + ∫ y, K y * g y ∂μ := by
  simpa only [Pi.add_apply, mul_add] using integral_add hf hg

/-- Uniform `C^{0,α}(∂Ω)` estimate for `W_{∂Ω}` acting on bounded measurable densities. -/
theorem exists_doubleLayerBoundaryOp_holder_bound {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ},
      AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω) →
      (∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) →
      (∀ x ∈ frontier Ω,
        |doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω μ x| ≤ C * M) ∧
      (∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω,
        |doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω μ x₁ -
          doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω μ x₂| ≤
          C * M * ‖x₁ - x₂‖ ^ (α : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  obtain ⟨C_k, hC_k, hk_bd⟩ := abs_doubleLayerKernel_le hn hΩ
  obtain ⟨C_d, hC_d, hdiff⟩ := exists_abs_doubleLayerKernel_sub_le_of_two_mul_le hn hΩ
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le hn2
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_glob, _, hglob_int⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure hn2
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le hn2
    hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  let C_sup := C_k * C_glob
  let C_hol := C_k * C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) +
    C_d * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
  let C := max C_sup C_hol + 1; refine ⟨C, by positivity, fun μ M hμ_m hM ↦ ?_⟩
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn; let σ := euclideanSurfaceMeasure Ω
  have hM_nn := nonneg_of_ae_abs_le_surface hΩ hM
  let hker_pt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ frontier Ω) :=
    ae_abs_kernel_mul_le hC_k.le (ae_surface_of_frontier fun y hy ↦ hk_bd x hx y hy) hM
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rw [HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def,
      abs_neg, ← setIntegral_univ]
    have hbd := abs_setIntegral_mono_rpow (M_T := C_glob) (by positivity : 0 ≤ C_k * M)
      Subset.rfl (hglob_int x).1.integrableOn (by rw [setIntegral_univ]; exact (hglob_int x).2)
      (integrable_doubleLayerKernel_mul hn hα₀ hΩ hμ_m hM hx).integrableOn
      (ae_restrict_of_ae (hker_pt x hx))
    have hC_sup : C_sup ≤ C := (le_max_left _ _).trans (by linarith)
    exact hbd.trans (by dsimp only [C_sup] at hC_sup; nlinarith)
  · by_cases hx12 : x₁ = x₂
    · subst hx12; simp [Real.zero_rpow hα₀.ne']
    have hd : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx12); let d := ‖x₁ - x₂‖
    let F₁ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
      (c1OutwardNormal hn₀ Ω y) * μ y
    let F₂ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
      (c1OutwardNormal hn₀ Ω y) * μ y
    have hint₁ := integrable_doubleLayerKernel_mul hn hα₀ hΩ hμ_m hM hx₁
    have hint₂ := integrable_doubleLayerKernel_mul hn hα₀ hΩ hμ_m hM hx₂
    rw [HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def,
      HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def,
      neg_sub_neg, abs_sub_comm]
    change |∫ y, F₁ y ∂σ - ∫ y, F₂ y ∂σ| ≤ _
    rw [← integral_sub hint₁ hint₂, show (fun y ↦ F₁ y - F₂ y) = F₁ - F₂ from rfl,
      ← integral_add_compl (s := Metric.ball x₂ (2 * d)) measurableSet_ball (hint₁.sub hint₂)]
    have hball_bd : |∫ y in Metric.ball x₂ (2 * d), (F₁ - F₂) y ∂σ| ≤
        C_k * C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * M * d ^ (α : ℝ) :=
      (abs_integral_ball_sub_le_of_rpow_le hball_int (by positivity : 0 ≤ C_k * M)
        hd hint₁ hint₂ (hker_pt x₁ hx₁) (hker_pt x₂ hx₂)).trans_eq (by ring)
    have hcompl_bd := abs_setIntegral_compl_ball_rpow_le (C_f := C_d * M) hd (by positivity)
      (hext_int x₂ (by positivity : 0 < 2 * d)) (hint₁.sub hint₂).integrableOn (by
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [hM, ae_surface_of_frontier fun _ h ↦ h] with y hμy hy hy_c
        rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hy_c
        rw [Pi.sub_apply, show F₁ y - F₂ y = _ from rfl, ← sub_mul, abs_mul,
          show -((n : ℝ) - (α : ℝ)) = (α : ℝ) - (n : ℝ) by ring]
        exact (mul_le_mul (hdiff x₁ hx₁ x₂ hx₂ y hy hy_c) hμy (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
    have hC_hol : C_hol ≤ C := (le_max_right _ _).trans (by linarith)
    exact (abs_add_le _ _).trans ((add_le_add hball_bd hcompl_bd).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_hol hM_nn)
        (Real.rpow_nonneg hd.le _)).trans_eq' (by dsimp only [C_hol]; ring)))

/-- Construct a continuous linear map into `HolderSpace α E ℝ` from pointwise linearity,
uniform bound, and Hölder estimate. -/
def mkFrontierHolderCLM {E X : Type*} [MetricSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {α : ℝ≥0} (hα₀ : 0 < (α : ℝ))
    (T : X → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ x₁ x₂ z, T (x₁ + x₂) z = T x₁ z + T x₂ z)
    (hsmul : ∀ c x z, T (c • x) z = c * T x z) (hsup : ∀ x z, |T x z| ≤ C * ‖x‖)
    (hhol : ∀ x z₁ z₂, |T x z₁ - T x z₂| ≤ C * ‖x‖ * dist z₁ z₂ ^ (α : ℝ)) :
    X →L[ℝ] HolderSpace α E ℝ :=
  let toHolder : X → HolderSpace α E ℝ := fun x ↦
    have hx_hol : HolderWith ⟨C * ‖x‖, mul_nonneg hC (norm_nonneg x)⟩ α (T x) :=
      holderOnWith_univ.mp (HolderOnWith.of_dist_le fun z₁ _ z₂ _ ↦ by
        rw [Real.dist_eq]; exact hhol x z₁ z₂)
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (T x) (hx_hol.continuous hα₀) (C * ‖x‖)
        fun z ↦ by rw [Real.norm_eq_abs]; exact hsup x z)
      (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hx_hol.memHolder)
  LinearMap.mkContinuous
    { toFun := toHolder
      map_add' := fun x₁ x₂ ↦ HolderSpace.ext fun z ↦ by simp [toHolder, hadd]
      map_smul' := fun c x ↦ HolderSpace.ext fun z ↦ by simp [toHolder, hsmul] } (2 * C) fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, toHolder]
      let K : ℝ≥0 := ⟨C * ‖x‖, mul_nonneg hC (norm_nonneg x)⟩
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := C * ‖x‖) (K := K)
        (mul_nonneg hC (norm_nonneg x)) (fun z ↦ by
          rw [HolderSpace.ofBoundedContinuousFunction_apply,
            BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hsup x z)
        (fun z₁ z₂ ↦ by
          simp only [HolderSpace.ofBoundedContinuousFunction_apply,
            BoundedContinuousFunction.coe_ofNormedAddCommGroup, edist_dist]
          rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
            ← ENNReal.ofReal_mul K.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (by rw [Real.dist_eq]; exact hhol x z₁ z₂))).trans_eq
        (by change C * ‖x‖ + C * ‖x‖ = 2 * C * ‖x‖; ring)

/-- Pointwise evaluation formula for `mkFrontierHolderCLM`. -/
theorem mkFrontierHolderCLM_apply {E X : Type*} [MetricSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {α : ℝ≥0} (hα₀ : 0 < (α : ℝ))
    (T : X → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ x₁ x₂ z, T (x₁ + x₂) z = T x₁ z + T x₂ z)
    (hsmul : ∀ c x z, T (c • x) z = c * T x z) (hsup : ∀ x z, |T x z| ≤ C * ‖x‖)
    (hhol : ∀ x z₁ z₂, |T x z₁ - T x z₂| ≤ C * ‖x‖ * dist z₁ z₂ ^ (α : ℝ)) (x : X) (z : E) :
    mkFrontierHolderCLM hα₀ T C hC hadd hsmul hsup hhol x z = T x z := by
  dsimp only [mkFrontierHolderCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Continuous linear map `W_{∂Ω} : C⁰(∂Ω) →L[ℝ] C^{0,α}(∂Ω)` on any bounded `C^{1,α}` domain. -/
def doubleLayerBoundaryOpC0ToHolderCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    BoundedContinuousFunction (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ :=
  let hdata := exists_doubleLayerBoundaryOp_holder_bound hn hα₀ hα₁ hΩ
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  let hsm (μ : BoundedContinuousFunction (frontier Ω) ℝ) :=
    aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous
  let hbd (μ : BoundedContinuousFunction (frontier Ω) ℝ) := ae_abs_extFrontierFun_bcf_le μ
  mkFrontierHolderCLM hα₀
    (fun μ (z : frontier Ω) ↦ doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    hdata.choose hdata.choose_spec.1.le
    (fun μ₁ μ₂ z ↦ by
      simp only [show (extFrontierFun Ω fun w ↦ (μ₁ + μ₂) w) = extFrontierFun Ω (fun w ↦ μ₁ w) +
        extFrontierFun Ω (fun w ↦ μ₂ w) by rw [← HolderPotential.extFrontierFun_add]; rfl,
        HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def]
      rw [integral_mul_add_eq (integrable_doubleLayerKernel_mul hn hα₀ hΩ (hsm μ₁)
          (hbd μ₁) z.property)
        (integrable_doubleLayerKernel_mul hn hα₀ hΩ (hsm μ₂) (hbd μ₂) z.property)]; ring)
    (fun c μ z ↦ by
      rw [show (extFrontierFun Ω fun w ↦ (c • μ) w) = c • extFrontierFun Ω (fun w ↦ μ w) by
        rw [← HolderPotential.extFrontierFun_smul]; rfl, HolderPotential.doubleLayerBoundaryOp_def,
        HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_smul_fun])
    (fun μ z ↦ (hdata.choose_spec.2 (extFrontierFun Ω fun w ↦ μ w) (hsm μ)
        (hbd μ)).1 z.val z.property)
    (fun μ z₁ z₂ ↦ by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (hdata.choose_spec.2 (extFrontierFun Ω fun w ↦ μ w) (hsm μ) (hbd μ)).2
        z₁.val z₁.property z₂.val z₂.property)

/-- Pointwise evaluation formula for `doubleLayerBoundaryOpC0ToHolderCLM`. -/
@[simp]
theorem doubleLayerBoundaryOpC0ToHolderCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundedContinuousFunction (frontier Ω) ℝ) (z : frontier Ω) :
    doubleLayerBoundaryOpC0ToHolderCLM hn hα₀ hα₁ hΩ μ z =
      doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val := by
  dsimp only [doubleLayerBoundaryOpC0ToHolderCLM]; rw [mkFrontierHolderCLM_apply]

/-- Continuous linear map `W_{∂Ω} : C^{0,0}(∂Ω) →L[ℝ] C^{0,α}(∂Ω)` via
`doubleLayerBoundaryOpC0ToHolderCLM`. -/
def doubleLayerBoundaryOpHolderZeroCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    HolderSpace 0 (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ :=
  (doubleLayerBoundaryOpC0ToHolderCLM hn hα₀ hα₁ hΩ).comp
    HolderSpace.toBoundedContinuousFunctionCLM

/-- Pointwise evaluation formula for `doubleLayerBoundaryOpHolderZeroCLM`. -/
@[simp]
theorem doubleLayerBoundaryOpHolderZeroCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace 0 (frontier Ω) ℝ) (z : frontier Ω) :
    doubleLayerBoundaryOpHolderZeroCLM hn hα₀ hα₁ hΩ μ z =
      doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val := by
  dsimp only [doubleLayerBoundaryOpHolderZeroCLM]
  simp [HolderSpace.toBoundedContinuousFunctionCLM_apply]

end DoubleLayerBoundaryOp

section Ball3Example

/- Non-degenerate example on `ball 0 1 ⊆ ℝ³`: for the constant density `1`, `W_{∂B} 1` is
strictly positive on `∂B`, so `doubleLayerBoundaryOpC0ToHolderCLM` and
`doubleLayerBoundaryOpHolderZeroCLM` are nontrivial. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    ∃ (T₀ : BoundedContinuousFunction (frontier B) ℝ →L[ℝ] HolderSpace α (frontier B) ℝ)
      (T₁ : HolderSpace 0 (frontier B) ℝ →L[ℝ] HolderSpace α (frontier B) ℝ)
      (μ₀ : BoundedContinuousFunction (frontier B) ℝ) (μ₁ : HolderSpace 0 (frontier B) ℝ),
      (∀ f z, T₀ f z = doubleLayerBoundaryOp (by norm_num : 0 < 3) B
        (extFrontierFun B fun w ↦ f w) z.val) ∧
      (∀ f z, T₁ f z = doubleLayerBoundaryOp (by norm_num : 0 < 3) B
        (extFrontierFun B fun w ↦ f w) z.val) ∧
      T₀ μ₀ ≠ 0 ∧ T₁ μ₁ ≠ 0 ∧ ∃ z : frontier B, 0 < T₀ μ₀ z ∧ 0 < T₁ μ₁ z := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  have hB_pos : 0 < euclideanSurfaceMeasure B (frontier B) :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain hB.nonempty
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hB
  let T₀ := doubleLayerBoundaryOpC0ToHolderCLM (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
  let T₁ := doubleLayerBoundaryOpHolderZeroCLM (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
  let μ₀ : BoundedContinuousFunction (frontier B) ℝ := BoundedContinuousFunction.const _ (1 : ℝ)
  let μ₁ : HolderSpace 0 (frontier B) ℝ := HolderSpace.const (1 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hfr_iff : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ frontier B ↔ ‖w‖ = 1 := fun w ↦ by
    simp [B, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_fr : e₀ ∈ frontier B := (hfr_iff e₀).mpr he₀_norm
  let z₀ : frontier B := ⟨e₀, he₀_fr⟩; let σ := euclideanSurfaceMeasure B
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    -(fderiv ℝ (laplaceFundamentalSolution 3) (e₀ - y) (c1OutwardNormal (by norm_num) B y) *
      extFrontierFun B (fun _ ↦ (1 : ℝ)) y)
  have hint_f : Integrable f σ :=
    (integrable_doubleLayerKernel_mul (M := 1) (by norm_num : 3 ≤ 3) hα₀ hB
      (aestronglyMeasurable_extFrontierFun_of_continuous continuous_const)
      (ae_surface_of_frontier fun y hy ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ hy]; norm_num) he₀_fr).neg
  have hsing : ∀ᵐ y ∂σ, y ≠ e₀ := by
    rw [ae_iff]; simpa [σ] using
      surfaceMeasure_singleton_eq_zero (by omega : 2 ≤ 3) hB.isBoundedLipschitzDomain e₀
  have hc₃ := kernelConst_pos (by norm_num : 1 ≤ 3)
  have h_ae_ge : ∀ᵐ y ∂σ, kernelConst 3 / 4 ≤ f y := by
    filter_upwards [ae_surface_of_frontier fun y hy ↦ hy, hsing] with y hy hy_ne
    have hy_norm : ‖y‖ = 1 := (hfr_iff y).mp hy
    have hne : e₀ - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy_ne)
    have hdot : ⟪e₀ - y, y⟫_ℝ = -(1 / 2 : ℝ) * ‖e₀ - y‖ ^ 2 := by
      have hsq := norm_sub_sq_real e₀ y; rw [he₀_norm, hy_norm] at hsq
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hy_norm]; linarith
    have hpow : ‖e₀ - y‖ ^ (-(3 : ℝ)) * ‖e₀ - y‖ ^ 2 = ‖e₀ - y‖⁻¹ := by
      rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        rpow_mul_rpow_eq (norm_pos_iff.mpr hne) (by norm_num : -(3 : ℝ) + 2 = -1),
        Real.rpow_neg_one]
    have hfy : f y = (kernelConst 3 / 2) * ‖e₀ - y‖⁻¹ := by
      dsimp only [f]
      rw [TauCeti.PDE.c1OutwardNormal_ball (by norm_num) 0 one_pos hy, inv_one, one_smul,
        sub_zero, HolderPotential.extFrontierFun_of_mem _ hy, mul_one,
        HolderPotential.fderiv_laplaceFundamentalSolution_apply (by norm_num : (3 : ℕ) ≠ 2), hdot]
      dsimp only [kernelConst]; linear_combination
        (((3 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ / 2) * hpow
    have hinv_ge : (2 : ℝ)⁻¹ ≤ ‖e₀ - y‖⁻¹ :=
      inv_anti₀ (norm_pos_iff.mpr hne) (by linarith [norm_sub_le e₀ y])
    rw [hfy]; linarith [mul_le_mul_of_nonneg_left hinv_ge (by positivity : 0 ≤ kernelConst 3 / 2)]
  have hσ_pos : 0 < σ.real univ := ENNReal.toReal_pos
    (lt_of_lt_of_le hB_pos (measure_mono (subset_univ (frontier B)))).ne' (measure_lt_top σ univ).ne
  have hval_pos : 0 < doubleLayerBoundaryOp (by norm_num : 0 < 3) B
      (extFrontierFun B fun _ ↦ (1 : ℝ)) e₀ := by
    rw [HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def,
      ← integral_neg]
    have hle := integral_mono_ae (integrable_const (kernelConst 3 / 4)) hint_f h_ae_ge
    rw [integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos hσ_pos (by positivity)) hle
  have hT₀_pos : 0 < T₀ μ₀ z₀ := by
    rw [doubleLayerBoundaryOpC0ToHolderCLM_apply]
    simpa only [μ₀, z₀, BoundedContinuousFunction.const_apply, B] using hval_pos
  have hT₁_pos : 0 < T₁ μ₁ z₀ := by
    rw [doubleLayerBoundaryOpHolderZeroCLM_apply]
    simpa only [μ₁, z₀, HolderSpace.const_apply, B] using hval_pos
  refine ⟨hα₀, hα₁, hB, T₀, T₁, μ₀, μ₁,
    fun f z ↦ doubleLayerBoundaryOpC0ToHolderCLM_apply (by norm_num) hα₀ hα₁ hB f z,
    fun f z ↦ doubleLayerBoundaryOpHolderZeroCLM_apply (by norm_num) hα₀ hα₁ hB f z,
    fun h0 ↦ by have h := hT₀_pos; rw [h0, HolderSpace.zero_apply] at h; exact lt_irrefl 0 h,
    fun h0 ↦ by have h := hT₁_pos; rw [h0, HolderSpace.zero_apply] at h; exact lt_irrefl 0 h,
    ⟨z₀, hT₀_pos, hT₁_pos⟩⟩

end Ball3Example

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
