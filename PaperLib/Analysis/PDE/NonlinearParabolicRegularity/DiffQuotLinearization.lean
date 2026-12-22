/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceAbsorption
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorBaseStep
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Difference-Quotient Linearization, Parabolicity, and Compactness in Parabolic Hölder Spaces

Under standard Lean axioms, provides textbook-general infrastructure for nonlinear parabolic PDE
regularity in `ParabolicC2HolderSpace α` for arbitrary Hölder exponents `α : ℝ≥0` with `0 < α` and
`α ≤ 1`:

1. **Parabolic `2`-jet Hölder bound**: `norm_jet4Of_sub_le_of_parabolicC2` bounds the spatial
   `2`-jet increment `‖jet4Of w x₁ t₁ - jet4Of w x₂ t₂‖` by `((n : ℝ) + 6) * ‖w‖ * d_par ^ α`.
2. **Compact-support Arzelà–Ascoli extraction**: `exists_parabolicC2_subseq_limit_compactSupport`
   extracts a `ParabolicC2HolderSpace α` subsequential limit from a uniformly bounded sequence
   supported spatially inside `closedBall x₀ R`.
3. **Uniform parabolicity of symmetrized integrated principal matrices**:
   `symm_integral_isUniformlyParabolicMatrix` shows that averaging the Hessian partial derivatives
   of a smooth nonlinearity along a short straight-line segment in `2`-jet space preserves uniform
   parabolicity at any base point `(x₀, t₀)`.
4. **Hadamard / FTC difference-quotient linearization**: `parabolic_diffQuot_linearization_ftc`
   expresses `h⁻¹ * (F_ext (bootJetOf w (y + h • e_s) t) - F_ext (bootJetOf w y t))` as a linear
   second-order differential operator applied to the spatial difference quotient
   `diffQuotSpatial s h w`.

## Main declarations

* `PaperLib.Analysis.PDE.norm_jet4Of_sub_le_of_parabolicC2`
* `PaperLib.Analysis.PDE.exists_parabolicC2_subseq_limit_compactSupport`
* `PaperLib.Analysis.PDE.symm_integral_isUniformlyParabolicMatrix`
* `PaperLib.Analysis.PDE.parabolic_diffQuot_linearization_ftc`
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction Interval

variable {n : ℕ}

/-! ### Section 1: Parabolic `2`-jet Hölder bound and Arzelà–Ascoli compactness extraction -/

section HolderJetAndCompactness

private lemma val_holder_le_two_mul_general {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    |w (slabMk x₁ t₁) - w (slabMk x₂ t₂)| ≤
      2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hα_le1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hnorm_v : ‖valueL w‖ ≤ ‖w‖ := norm_valueL_le w
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hnorm_dt : ‖(timeDerivL w).toBoundedContinuousFunction‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm α
        ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm α
        ((timeDerivL w).toBoundedContinuousFunction : _ → _))]
  by_cases h1 : 1 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val)
  · have htr : |w (slabMk x₁ t₁) - w (slabMk x₂ t₂)| ≤ 2 * ‖w‖ := by
      have h1' : |w (slabMk x₁ t₁)| ≤ ‖w‖ :=
        ((valueL w).norm_coe_le_norm (slabMk x₁ t₁)).trans hnorm_v
      have h2' : |w (slabMk x₂ t₂)| ≤ ‖w‖ :=
        ((valueL w).norm_coe_le_norm (slabMk x₂ t₂)).trans hnorm_v
      exact (abs_sub _ _).trans (by linarith)
    exact htr.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hα_pos.le))
  · push Not at h1
    have hd_nn : 0 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := parabolicDist_nonneg _ _
    have hsp : |w (slabMk x₁ t₁) - w (slabMk x₂ t₁)| ≤ ‖spatialFDerivL w‖ * ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun y ↦ w (slabMk y t₁)) (f' := fun y ↦ spatialFDerivL w (slabMk y t₁))
          (s := univ) (C := ‖spatialFDerivL w‖)
          (fun y _ ↦ (w.hasSpatialFDerivAt t₁ y).hasFDerivWithinAt)
          (fun y _ ↦ (spatialFDerivL w).norm_coe_le_norm _)
          convex_univ (mem_univ x₂) (mem_univ x₁)
    have htm : |w (slabMk x₂ t₁) - w (slabMk x₂ t₂)| ≤
        ‖(timeDerivL w).toBoundedContinuousFunction‖ * |t₁.val - t₂.val| := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := timeExtension hτ.le w x₂) (f' := timeExtension hτ.le (timeDerivL w) x₂)
        (s := Icc 0 τ) (C := ‖(timeDerivL w).toBoundedContinuousFunction‖)
        (fun s hs ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le hs] using
            w.hasTimeDerivWithinAt x₂ ⟨s, hs⟩)
        (fun s _ ↦ by
          simpa [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply] using
            (timeDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
        (convex_Icc 0 τ) t₂.property t₁.property
      simpa [timeExtension_def, projIcc_of_mem hτ.le t₁.property, projIcc_of_mem hτ.le t₂.property,
        Real.norm_eq_abs] using hm
    have hdx_le : ‖x₁ - x₂‖ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def, ← dist_eq_norm]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hsqrt_le : √|t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    have hdt_le : |t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 := by
      calc |t₁.val - t₂.val| = (√|t₁.val - t₂.val|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg |t₁.val - t₂.val|]) hsqrt_le
    have hsq_le : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by nlinarith [hd_nn, h1]
    have hd_rpow : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
      calc parabolicDist (x₁, t₁.val) (x₂, t₂.val)
          = parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hd_nn h1.le hα_pos.le hα_le1
    have hsp' : |w (slabMk x₁ t₁) - w (slabMk x₂ t₁)| ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) :=
      hsp.trans (mul_le_mul hnorm_dx hdx_le (norm_nonneg _) (norm_nonneg _))
    have htm' : |w (slabMk x₂ t₁) - w (slabMk x₂ t₂)| ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) :=
      htm.trans (mul_le_mul hnorm_dt (hdt_le.trans hsq_le) (abs_nonneg _) (norm_nonneg _))
    exact ((abs_sub_le _ (w (slabMk x₂ t₁)) _).trans (by linarith)).trans
      (mul_le_mul_of_nonneg_left hd_rpow (by positivity))

private lemma grad_holder_le_two_mul_general {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    ‖gradient (fun y ↦ w (slabMk y t₁)) x₁ - gradient (fun y ↦ w (slabMk y t₂)) x₂‖ ≤
      2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hα_le1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hnorm_dxx : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      NNReal.coe_nonneg (nnHolderNorm α
        ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (timeDerivL w).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm α
        ((timeDerivL w).toBoundedContinuousFunction : _ → _))]
  rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv, ← map_sub,
    (w.hasSpatialFDerivAt t₁ x₁).fderiv, (w.hasSpatialFDerivAt t₂ x₂).fderiv]
  refine (norm_gradOfCLM_le _).trans ?_
  by_cases h1 : 1 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val)
  · have htr : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤ 2 * ‖w‖ :=
      (norm_sub_le _ _).trans (by
        linarith [((spatialFDerivL w).norm_coe_le_norm (slabMk x₁ t₁)).trans hnorm_dx,
          ((spatialFDerivL w).norm_coe_le_norm (slabMk x₂ t₂)).trans hnorm_dx])
    exact htr.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hα_pos.le))
  · push Not at h1
    have hd_nn : 0 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := parabolicDist_nonneg _ _
    have hsp : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₁)‖ ≤
        ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ * ‖x₁ - x₂‖ := by
      simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y ↦ spatialFDerivL w (slabMk y t₁))
        (f' := fun y ↦ spatialSecondFDerivL w (slabMk y t₁))
        (s := univ) (C := ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖)
        (fun y _ ↦ (w.hasSpatialSecondFDerivAt t₁ y).hasFDerivWithinAt)
        (fun y _ ↦ by
          rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
        convex_univ (mem_univ x₂) (mem_univ x₁)
    let H₂ := nnHolderNorm α ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)
    let Hₜ := nnHolderNorm α ((timeDerivL w).toBoundedContinuousFunction : _ → _)
    have hK_time : timeEHolderNorm (((1 : ℝ≥0) + α) / 2)
        (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦
          timeExtension hτ.le (spatialFDerivL w) p.val.space (slabTime p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      have ht_le := timeEHolderNorm_le_eHolderNorm_add_eHolderNorm α
        (a := 0) (b := τ)
        (u := fun y s ↦ timeExtension hτ.le w y s)
        (u' := fun y s ↦ timeExtension hτ.le (spatialFDerivL w) y s)
        (u'' := fun y s ↦ timeExtension hτ.le (spatialSecondFDerivL w) y s)
        (uₜ := fun y s ↦ timeExtension hτ.le (timeDerivL w) y s)
        (fun t ht y ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasSpatialFDerivAt ⟨t, ht⟩ y)
        (fun t ht y ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasSpatialSecondFDerivAt ⟨t, ht⟩ y)
        (fun y t ht ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
            w.hasTimeDerivWithinAt y ⟨t, ht⟩)
      refine ht_le.trans (add_le_add ?_ ?_)
      · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
          (spatialSecondFDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
      · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
          (timeDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
    have htm : ‖spatialFDerivL w (slabMk x₂ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ) * |t₁.val - t₂.val| ^ ((1 + (α : ℝ)) / 2) := by
      have h_est := timeEHolderNorm_le_iff.mp hK_time x₂ t₁ t₂
      simp only [timeExtension_of_mem, space_slabMk, slabTime_slabMk] at h_est
      have h_ed : edist (spatialFDerivL w (slabMk x₂ t₁)) (spatialFDerivL w (slabMk x₂ t₂)) ≤ _ :=
        h_est
      rw [edist_dist, dist_eq_norm] at h_ed
      have hrhs : (↑(H₂ + Hₜ) : ℝ≥0∞) * edist t₁ t₂ ^ ((((1 : ℝ≥0) + α) / 2 : ℝ≥0) : ℝ) =
          ENNReal.ofReal (((H₂ + Hₜ : ℝ≥0) : ℝ) * |t₁.val - t₂.val| ^ ((1 + (α : ℝ)) / 2)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          Subtype.edist_eq, edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
        push_cast; rfl
      rw [hrhs] at h_ed
      exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp h_ed
    have hH_le : ((H₂ + Hₜ : ℝ≥0) : ℝ) ≤ ‖w‖ := by
      rw [ParabolicC2HolderSpace.norm_def]; push_cast
      linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
        norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
        norm_nonneg (timeDerivL w).toBoundedContinuousFunction]
    have hdx_le : ‖x₁ - x₂‖ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def, ← dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hsqrt_le : √|t₁.val - t₂.val| ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
      rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    have hdt_exp : |t₁.val - t₂.val| ^ ((1 + (α : ℝ)) / 2) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
      have h_abs_le1 : |t₁.val - t₂.val| ≤ 1 := by
        have hsq1 : (√|t₁.val - t₂.val|) ^ 2 ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg |t₁.val - t₂.val|]) hsqrt_le
        rw [Real.sq_sqrt (abs_nonneg _)] at hsq1
        exact hsq1.trans (by nlinarith [hd_nn, h1])
      have h_half : |t₁.val - t₂.val| ^ ((1 + (α : ℝ)) / 2) ≤ |t₁.val - t₂.val| ^ ((α : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h_abs_le1 (by positivity) (by linarith)
      have h_eq : |t₁.val - t₂.val| ^ ((α : ℝ) / 2) = (√|t₁.val - t₂.val|) ^ (α : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
      rw [h_eq] at h_half
      exact h_half.trans (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hα_pos.le)
    have hd_rpow : parabolicDist (x₁, t₁.val) (x₂, t₂.val) ≤
        parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
      calc parabolicDist (x₁, t₁.val) (x₂, t₂.val)
          = parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hd_nn h1.le hα_pos.le hα_le1
    have hsp' : ‖spatialFDerivL w (slabMk x₁ t₁) - spatialFDerivL w (slabMk x₂ t₁)‖ ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
      hsp.trans (mul_le_mul hnorm_dxx (hdx_le.trans hd_rpow) (norm_nonneg _) (norm_nonneg _))
    have htm' : ‖spatialFDerivL w (slabMk x₂ t₁) - spatialFDerivL w (slabMk x₂ t₂)‖ ≤
        ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
      htm.trans (mul_le_mul hH_le hdt_exp (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spatialFDerivL w (slabMk x₂ t₁)) _).trans
      (by linarith)

/-- Parabolic `α`-Hölder bound (`0 < α ≤ 1`) on the spatial `2`-jet `jet4Of w` for
`w ∈ ParabolicC2HolderSpace α`. -/
theorem norm_jet4Of_sub_le_of_parabolicC2 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    ‖jet4Of w x₁ t₁ - jet4Of w x₂ t₂‖ ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
  have hdist : dist (slabMk x₁ t₁) (slabMk x₂ t₂) = parabolicDist (x₁, t₁.val) (x₂, t₂.val) := by
    simp [dist_slab_eq_parabolicDist]
  have hval := val_holder_le_two_mul_general hα hα1 w x₁ x₂ t₁ t₂
  have hgrad := grad_holder_le_two_mul_general hα hα1 w x₁ x₂ t₁ t₂
  have hhess : ‖hessianMatrix (fun y ↦ w (slabMk y t₁)) x₁ -
      hessianMatrix (fun y ↦ w (slabMk y t₂)) x₂‖ ≤
      ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) := by
    have hfd_eq : ∀ t, fderiv ℝ (fun y ↦ w (slabMk y t)) = fun y ↦ spatialFDerivL w (slabMk y t) :=
      fun t ↦ funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
    have h1 := holderSpace_norm_sub_le (spatialSecondFDerivL w) (slabMk x₁ t₁) (slabMk x₂ t₂)
    rw [hdist] at h1
    refine Matrix.norm_le_iff (mul_nonneg (norm_nonneg w)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)) |>.mpr fun i j ↦ ?_
    rw [Real.norm_eq_abs, Matrix.sub_apply, hessianMatrix_apply, hessianMatrix_apply,
      hfd_eq t₁, hfd_eq t₂, (w.hasSpatialSecondFDerivAt t₁ x₁).fderiv,
      (w.hasSpatialSecondFDerivAt t₂ x₂).fderiv]
    have hsub : |(spatialSecondFDerivL w (slabMk x₁ t₁) -
        spatialSecondFDerivL w (slabMk x₂ t₂))
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ‖spatialSecondFDerivL w (slabMk x₁ t₁) - spatialSecondFDerivL w (slabMk x₂ t₂)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
    have h1e : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
    have h2e : ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ = 1 := by simp
    simp only [_root_.sub_apply] at hsub
    rw [h1e, h2e, mul_one, mul_one] at hsub
    exact hsub.trans (h1.trans (mul_le_mul_of_nonneg_right (norm_spatialSecondFDerivL_le w)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  rw [jet4Of_apply, jet4Of_apply, Prod.norm_def, Prod.norm_def]
  have h2_le : 2 * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w])
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have h1_le : ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) ≤
      ((n : ℝ) + 6) * ‖w‖ * parabolicDist (x₁, t₁.val) (x₂, t₂.val) ^ (α : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w])
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  exact max_le (by simpa [Real.norm_eq_abs] using hval.trans h2_le)
    (max_le (hgrad.trans h2_le) (hhess.trans h1_le))

private lemma bcf_subseq_of_compact_holder
    {K : Type*} [MetricSpace K] [CompactSpace K]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {α : ℝ≥0} (hα : 0 < α) {M : ℝ} (hM : 0 ≤ M)
    (f : ℕ → K →ᵇ Y)
    (hbd : ∀ k p, ‖f k p‖ ≤ M)
    (hhold : ∀ k p q, ‖f k p - f k q‖ ≤ M * dist p q ^ (α : ℝ)) :
    ∃ (φ : ℕ → ℕ) (f_lim : K →ᵇ Y),
      StrictMono φ ∧ Tendsto (fun k ↦ f (φ k)) atTop (𝓝 f_lim) := by
  let S : Set Y := closedBall 0 M
  let A : Set (K →ᵇ Y) := range f
  have hequi : Equicontinuous ((↑) : A → K → Y) := by
    rw [Equicontinuous]
    intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨(ε / (M + 1)) ^ ((α : ℝ)⁻¹), by positivity, fun q hpq ⟨g, k, hk⟩ ↦ ?_⟩
    subst hk
    rw [dist_eq_norm]
    have hpq_rpow : dist q p ^ (α : ℝ) < ((ε / (M + 1)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
      Real.rpow_lt_rpow dist_nonneg hpq (NNReal.coe_pos.mpr hα)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
      Real.rpow_one] at hpq_rpow
    change ‖(f k) p - (f k) q‖ < ε
    rw [norm_sub_rev]
    calc ‖f k q - f k p‖ ≤ M * dist q p ^ (α : ℝ) := hhold k q p
      _ ≤ (M + 1) * dist q p ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := by gcongr
      _ = ε := by field_simp
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli S (isCompact_closedBall 0 M) A
      (by rintro g p ⟨k, rfl⟩; exact mem_closedBall_zero_iff.mpr (hbd k p)) hequi
  obtain ⟨f_lim, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
  exact ⟨φ, f_lim, hφ, hlim⟩

private lemma global_tendsto_of_res_general
    {τ : ℝ} {K_set : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)}
    {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    (F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y)
    (fK : K_set →ᵇ Y)
    (hres : Tendsto (fun k ↦ (F k).compContinuous ⟨Subtype.val, continuous_subtypeVal⟩)
      atTop (𝓝 fK))
    (hout : ∀ k, ∀ p ∉ K_set, F k p = 0) :
    ∃ F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y,
      Tendsto F atTop (𝓝 F_lim) := by
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hres.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hlt := hN j hj k hk
    rw [dist_eq_norm] at hlt ⊢
    have hle_half : ‖F j - F k‖ ≤ ε / 2 := by
      refine BoundedContinuousFunction.norm_le (half_pos hε).le |>.mpr fun p ↦ ?_
      by_cases hp : p ∈ K_set
      · have hp' := ((F j).compContinuous ⟨Subtype.val, continuous_subtypeVal⟩ -
          (F k).compContinuous ⟨Subtype.val, continuous_subtypeVal⟩).norm_coe_le_norm ⟨p, hp⟩
        exact hp'.trans hlt.le
      · rw [_root_.sub_apply, hout j p hp, hout k p hp, sub_self, norm_zero]
        exact (half_pos hε).le
    exact hle_half.trans_lt (half_lt_self hε)
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma hasDerivWithinAt_timeExtension_of_uniform_limit_general
    {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (W : ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (u_inf ut_inf : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ ℝ)
    (hu_lim : Tendsto (fun k ↦ valueL (W k)) atTop (𝓝 u_inf))
    (hut_lim : Tendsto (fun k ↦ (timeDerivL (W k)).toBoundedContinuousFunction) atTop (𝓝 ut_inf))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    HasDerivWithinAt (timeExtension hτ.le u_inf x) (ut_inf (slabMk x t)) (Icc 0 τ) t.val := by
  have hint_eq : ∀ s ∈ Icc (0 : ℝ) τ,
      timeExtension hτ.le u_inf x s - timeExtension hτ.le u_inf x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le ut_inf x r := fun s hs ↦ by
    have hk_int : ∀ k, timeExtension hτ.le (valueL (W k)) x s -
        timeExtension hτ.le (valueL (W k)) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (timeDerivL (W k)) x r := fun k ↦ by
      have hc : ContinuousOn (timeExtension hτ.le (valueL (W k)) x) (Icc 0 s) :=
        ((continuous_timeExtension hτ.le (valueL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousOn
      have hd : ∀ r ∈ Ioo 0 s, HasDerivAt (timeExtension hτ.le (valueL (W k)) x)
          (timeExtension hτ.le (timeDerivL (W k)) x r) r := fun r hr ↦ by
        have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans hs.2⟩
        simpa [timeExtension_def, projIcc_of_mem hτ.le hr_Icc] using
          ((W k).hasTimeDerivWithinAt x ⟨r, hr_Icc⟩).hasDerivAt
            (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
      have hint : IntervalIntegrable (timeExtension hτ.le (timeDerivL (W k)) x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le (timeDerivL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc hd hint).symm
    have hL_lim : Tendsto (fun k ↦ timeExtension hτ.le (valueL (W k)) x s -
        timeExtension hτ.le (valueL (W k)) x 0) atTop
        (𝓝 (timeExtension hτ.le u_inf x s - timeExtension hτ.le u_inf x 0)) := by
      have h1 := (continuous_eval_const (slabMk x ⟨s, hs⟩)).continuousAt.tendsto.comp hu_lim
      have h0 := (continuous_eval_const
        (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)).continuousAt.tendsto.comp hu_lim
      simpa [timeExtension_def, projIcc_of_mem hτ.le hs,
        projIcc_of_mem hτ.le (left_mem_Icc.mpr hτ.le)] using h1.sub h0
    have hR_lim : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..s,
        timeExtension hτ.le (timeDerivL (W k)) x r) atTop
        (𝓝 (∫ r in (0 : ℝ)..s, timeExtension hτ.le ut_inf x r)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hs_nn := hs.1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hut_lim (ε / (s + 1)) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hi1 : IntervalIntegrable (timeExtension hτ.le (timeDerivL (W k)) x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le (timeDerivL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable (timeExtension hτ.le ut_inf x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le ut_inf.continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
      have hbd : ∀ r ∈ uIoc 0 s, ‖timeExtension hτ.le (timeDerivL (W k)) x r -
          timeExtension hτ.le ut_inf x r‖ ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction -
            ut_inf‖ := fun r _ ↦ by
        simpa [timeExtension_def] using
          ((timeDerivL (W k)).toBoundedContinuousFunction - ut_inf).norm_coe_le_norm
            (slabMk x (projIcc 0 τ hτ.le r))
      calc ‖∫ r in (0 : ℝ)..s, (timeExtension hτ.le (timeDerivL (W k)) x r -
              timeExtension hτ.le ut_inf x r)‖
          ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction - ut_inf‖ * |s - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction - ut_inf‖ * (s + 1) := by
            rw [sub_zero, abs_of_nonneg hs_nn]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (s + 1)) * (s + 1) :=
            mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN k hk) (by linarith)
        _ = ε := by field_simp
    exact tendsto_nhds_unique hL_lim (hR_lim.congr fun k ↦ (hk_int k).symm)
  let f_ut : ℝ → ℝ := fun r ↦ ut_inf (slabMk x (projIcc (0 : ℝ) τ hτ.le r))
  have hcont : Continuous f_ut :=
    ut_inf.continuous.comp (continuous_slabMk.comp (Continuous.prodMk continuous_const
      (continuous_projIcc (a := (0 : ℝ)) (b := τ) (h := hτ.le))))
  have ht_fact : Fact (t.val ∈ Icc 0 τ) := ⟨t.property⟩
  have hd_add := (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t.val)
    (s := Icc 0 τ) (t := Icc 0 τ) (hcont.intervalIntegrable 0 t.val)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousWithinAt).const_add
    (timeExtension hτ.le u_inf x 0)
  have hfeq : f_ut = timeExtension hτ.le ut_inf x :=
    funext fun r ↦ by simp [f_ut, timeExtension_def]
  have hcongr : EqOn (fun s ↦ timeExtension hτ.le u_inf x 0 + ∫ r in (0 : ℝ)..s, f_ut r)
      (timeExtension hτ.le u_inf x) (Icc 0 τ) := fun s hs ↦ by
    dsimp only; rw [hfeq]; linarith [hint_eq s hs]
  have hd' := hd_add.congr (fun s hs ↦ (hcongr hs).symm) (hcongr t.property).symm
  simpa [f_ut, projIcc_of_mem hτ.le t.property] using hd'

private lemma holderSpace_of_bounded_holder_general
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) (f : X →ᵇ Y)
    (hhold_real : ∀ p q, dist (f p) (f q) ≤ M * dist p q ^ (α : ℝ)) :
    ∃ h : HolderSpace α X Y, ∀ p, h p = f p := by
  have hhold : HolderWith (Real.toNNReal M) α f := fun p q ↦ by
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (f p) (f q))
        ≤ ENNReal.ofReal (M * dist p q ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal (hhold_real p q)
      _ = ((Real.toNNReal M : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist p q) ^ (α : ℝ) := by
          rw [ENNReal.ofReal_mul hM,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
            ENNReal.ofReal_eq_coe_nnreal hM, Real.toNNReal_of_nonneg hM]
  exact ⟨HolderSpace.ofBoundedContinuousFunction f hhold.memHolder, fun p ↦ by
    rw [← HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]⟩

/-- Extracts a `ParabolicC2HolderSpace α` (`0 < α ≤ 1`) subsequential limit `W_lim` and strictly
monotone index map `ψ` from a uniformly bounded sequence `W k` supported spatially inside
`closedBall x₀ R`. -/
theorem exists_parabolicC2_subseq_limit_compactSupport
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (W : ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hW_bd : ∀ k, ‖W k‖ ≤ M)
    (hW_supp : ∀ k, ∀ x ∉ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, W k (slabMk x t) = 0) :
    ∃ (ψ : ℕ → ℕ)
      (W_lim : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ),
      StrictMono ψ ∧
      ∀ x (t : Icc (0 : ℝ) τ),
        Tendsto (fun k ↦ W (ψ k) (slabMk x t)) atTop (𝓝 (W_lim (slabMk x t))) := by
  let K_set : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) := {p | p.val.space ∈ closedBall x₀ R}
  have hK_cs : CompactSpace K_set := isCompact_iff_compactSpace.mp (by
    have himg : K_set =
        (fun q : EuclideanSpace ℝ (Fin n) × Icc (0 : ℝ) τ ↦ slabMk q.1 q.2) ''
          (closedBall x₀ R ×ˢ univ) := by
      ext p; simp only [K_set, mem_ofPred_eq, mem_image, mem_prod, mem_univ, and_true]
      exact ⟨fun hp ↦ ⟨(p.val.space, slabTime p), hp, slabMk_space_slabTime p⟩,
        by rintro ⟨⟨x, t⟩, hx, rfl⟩; simpa [space_slabMk] using hx⟩
    rw [himg]; exact ((isCompact_closedBall x₀ R).prod isCompact_univ).image continuous_slabMk)
  have hW_out : ∀ k, ∀ p ∉ K_set,
      W k p = 0 ∧ spatialFDerivL (W k) p = 0 ∧
      spatialSecondFDerivL (W k) p = 0 ∧ timeDerivL (W k) p = 0 :=
    fun k p hp ↦ hs_vanish_outside_closedBall hτ (W k) (hW_supp k) p hp
  let res : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y) → (K_set →ᵇ Y) :=
    fun f ↦ f.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  have hv_bd : ∀ k, ‖valueHolderL hα1 (W k)‖ ≤ 24 * M := fun k ↦
    ((le_add_of_nonneg_right (norm_nonneg (spatialFDerivHolderL hα1 (W k)))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1 (W k))).trans
      (mul_le_mul_of_nonneg_left (hW_bd k) (by norm_num))
  have hdx_bd : ∀ k, ‖spatialFDerivHolderL hα1 (W k)‖ ≤ 24 * M := fun k ↦
    ((le_add_of_nonneg_left (norm_nonneg (valueHolderL hα1 (W k)))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1 (W k))).trans
      (mul_le_mul_of_nonneg_left (hW_bd k) (by norm_num))
  have hdxx_bd : ∀ k, ‖spatialSecondFDerivL (W k)‖ ≤ M := fun k ↦
    (norm_spatialSecondFDerivL_le (W k)).trans (hW_bd k)
  have hdt_bd : ∀ k, ‖timeDerivL (W k)‖ ≤ M := fun k ↦
    (norm_timeDerivL_le (W k)).trans (hW_bd k)
  obtain ⟨φ₁, f₁, hφ₁_sm, hφ₁_lim⟩ := bcf_subseq_of_compact_holder hα (by positivity : 0 ≤ 24 * M)
    (fun k ↦ res (valueL (W k)))
    (fun k p ↦ ((valueL (W k)).norm_coe_le_norm p.val).trans
      ((norm_valueL_le (W k)).trans ((hW_bd k).trans (by linarith [hM]))))
    (fun k p q ↦ by
      have h1 := holderSpace_norm_sub_le (valueHolderL hα1 (W k)) p.val q.val
      rw [valueHolderL_apply, valueHolderL_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hv_bd k) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₂, f₂, hφ₂_sm, hφ₂_lim⟩ := bcf_subseq_of_compact_holder hα (by positivity : 0 ≤ 24 * M)
    (fun k ↦ res (spatialFDerivL (W (φ₁ k))))
    (fun k p ↦ by
      have h1 := (spatialFDerivHolderL hα1 (W (φ₁ k))).norm_apply_le p.val
      rw [spatialFDerivHolderL_apply] at h1; exact h1.trans (hdx_bd (φ₁ k)))
    (fun k p q ↦ by
      have h1 := holderSpace_norm_sub_le (spatialFDerivHolderL hα1 (W (φ₁ k))) p.val q.val
      rw [spatialFDerivHolderL_apply, spatialFDerivHolderL_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hdx_bd (φ₁ k)) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₃, f₃, hφ₃_sm, hφ₃_lim⟩ := bcf_subseq_of_compact_holder hα hM
    (fun k ↦ res (spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction)
    (fun k p ↦ by
      change ‖(spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction p.val‖ ≤ M
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact ((spatialSecondFDerivL (W (φ₁ (φ₂ k)))).norm_apply_le p.val).trans
        (hdxx_bd (φ₁ (φ₂ k))))
    (fun k p q ↦ by
      change ‖(spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction p.val -
          (spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction q.val‖ ≤
        M * dist p q ^ (α : ℝ)
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact (holderSpace_norm_sub_le (spatialSecondFDerivL (W (φ₁ (φ₂ k)))) p.val q.val).trans
        (mul_le_mul_of_nonneg_right (hdxx_bd (φ₁ (φ₂ k))) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₄, f₄, hφ₄_sm, hφ₄_lim⟩ := bcf_subseq_of_compact_holder hα hM
    (fun k ↦ res (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction)
    (fun k p ↦ by
      change ‖(timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction p.val‖ ≤ M
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact ((timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).norm_apply_le p.val).trans
        (hdt_bd (φ₁ (φ₂ (φ₃ k)))))
    (fun k p q ↦ by
      change ‖(timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction p.val -
          (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction q.val‖ ≤
        M * dist p q ^ (α : ℝ)
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact (holderSpace_norm_sub_le (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))) p.val q.val).trans
        (mul_le_mul_of_nonneg_right (hdt_bd (φ₁ (φ₂ (φ₃ k)))) (Real.rpow_nonneg dist_nonneg _)))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
  have hψ_sm : StrictMono ψ := hφ₁_sm.comp (hφ₂_sm.comp (hφ₃_sm.comp hφ₄_sm))
  obtain ⟨u_inf, hu_lim⟩ := global_tendsto_of_res_general (fun k ↦ valueL (W (ψ k))) f₁
    (hφ₁_lim.comp (hφ₂_sm.comp (hφ₃_sm.comp hφ₄_sm)).tendsto_atTop)
    fun k p hp ↦ (hW_out (ψ k) p hp).1
  obtain ⟨ux_inf, hux_lim⟩ := global_tendsto_of_res_general (fun k ↦ spatialFDerivL (W (ψ k))) f₂
    (hφ₂_lim.comp (hφ₃_sm.comp hφ₄_sm).tendsto_atTop)
    fun k p hp ↦ (hW_out (ψ k) p hp).2.1
  obtain ⟨uxx_inf, huxx_lim⟩ := global_tendsto_of_res_general
    (fun k ↦ (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction) f₃
    (hφ₃_lim.comp hφ₄_sm.tendsto_atTop)
    fun k p hp ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply]; exact (hW_out (ψ k) p hp).2.2.1
  obtain ⟨ut_inf, hut_lim⟩ := global_tendsto_of_res_general
    (fun k ↦ (timeDerivL (W (ψ k))).toBoundedContinuousFunction) f₄ hφ₄_lim
    fun k p hp ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply]; exact (hW_out (ψ k) p hp).2.2.2
  have hpt_lim : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y}
      {F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y},
      Tendsto F atTop (𝓝 F_lim) → ∀ p, Tendsto (fun k ↦ F k p) atTop (𝓝 (F_lim p)) :=
    fun hF p ↦ (continuous_eval_const p).continuousAt.tendsto.comp hF
  obtain ⟨uxx_h, huxx_eq⟩ := holderSpace_of_bounded_holder_general (α := α) hM uxx_inf fun p q ↦ by
    rw [dist_eq_norm (uxx_inf p) (uxx_inf q)]
    refine le_of_tendsto ((hpt_lim huxx_lim p).sub (hpt_lim huxx_lim q)).norm
      (Eventually.of_forall fun k ↦ ?_)
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact (holderSpace_norm_sub_le (spatialSecondFDerivL (W (ψ k))) p q).trans
      (mul_le_mul_of_nonneg_right (hdxx_bd (ψ k)) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨ut_h, hut_eq⟩ := holderSpace_of_bounded_holder_general (α := α) hM ut_inf fun p q ↦ by
    rw [dist_eq_norm (ut_inf p) (ut_inf q)]
    refine le_of_tendsto ((hpt_lim hut_lim p).sub (hpt_lim hut_lim q)).norm
      (Eventually.of_forall fun k ↦ ?_)
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact (holderSpace_norm_sub_le (timeDerivL (W (ψ k))) p q).trans
      (mul_le_mul_of_nonneg_right (hdt_bd (ψ k)) (Real.rpow_nonneg dist_nonneg _))
  have h_unif_of_bcf : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y}
      {F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y},
      Tendsto F atTop (𝓝 F_lim) →
      ∀ t : Icc (0 : ℝ) τ,
        TendstoUniformly (fun k y ↦ F k (slabMk y t)) (fun y ↦ F_lim (slabMk y t)) atTop := by
    intro Y _ _ F F_lim hF t
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with k hk y
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((F k - F_lim).norm_coe_le_norm (slabMk y t))
      (by simpa [dist_eq_norm] using hN k hk)
  have hdx_inf : ∀ t : Icc (0 : ℝ) τ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y ↦ u_inf (slabMk y t)) (ux_inf (slabMk x t)) x := fun t x ↦
    hasFDerivAt_of_tendstoUniformly (h_unif_of_bcf hux_lim t)
      (fun k y ↦ (W (ψ k)).hasSpatialFDerivAt t y) (fun y ↦ hpt_lim hu_lim (slabMk y t)) x
  have hdxx_inf : ∀ t : Icc (0 : ℝ) τ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y ↦ ux_inf (slabMk y t)) (uxx_h (slabMk x t)) x := fun t x ↦ by
    have h1 := hasFDerivAt_of_tendstoUniformly (h_unif_of_bcf huxx_lim t)
      (fun k y ↦ by
        rw [HolderSpace.coe_toBoundedContinuousFunction]
        exact (W (ψ k)).hasSpatialSecondFDerivAt t y)
      (fun y ↦ hpt_lim hux_lim (slabMk y t)) x
    simpa [← huxx_eq (slabMk x t)] using h1
  have hdt_inf : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : Icc (0 : ℝ) τ,
      HasDerivWithinAt (timeExtension hτ.le u_inf x) (ut_h (slabMk x t)) (Icc 0 τ) t.val :=
    fun x t ↦ by
      rw [hut_eq (slabMk x t)]
      exact hasDerivWithinAt_timeExtension_of_uniform_limit_general hτ (fun k ↦ W (ψ k))
        u_inf ut_inf hu_lim hut_lim x t
  refine ⟨ψ, ParabolicC2HolderSpace.mk u_inf ux_inf uxx_h ut_h hdx_inf hdxx_inf hdt_inf, hψ_sm,
    fun x t ↦ ?_⟩
  rw [← valueL_apply, valueL_mk]
  exact hpt_lim hu_lim (slabMk x t)

end HolderJetAndCompactness

/-! ### Section 2: Uniform parabolicity and Hadamard/FTC difference-quotient linearization -/

section LinearizationAndParabolicity

/-- Uniform parabolicity of the symmetrized principal matrix obtained by averaging the Hessian
partial derivatives of a smooth nonlinearity `F_ext` along the straight-line segment in `2`-jet
space connecting `bootJetOf w x₀ t₀` to `bootJetOf w (x₀ + h • e_s) t₀`. -/
theorem symm_integral_isUniformlyParabolicMatrix
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v))
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : Icc (0 : ℝ) τ)
    (hw0_mem : bootJetOf w x₀ t₀ ∈ K_tube)
    {h₀ h : ℝ} (hh₀_2 : h₀ + ((n : ℝ) + 6) * ‖w‖ * h₀ ^ (α : ℝ) ≤ δ_par) (hh_le : |h| ≤ h₀)
    (e_s : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e_s‖ = 1)
    (A_hs a_h : Fin n → Fin n →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p,
      A_hs i j p = ∫ θ in (0 : ℝ)..1,
        fderiv ℝ F_ext
          ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
            θ • bootJetOf w (p.val.space + h • e_s) (slabTime p))
          (0, 0, 0, Matrix.single i j 1))
    (ha_def : ∀ i j, a_h i j = (1 / 2 : ℝ) • (A_hs i j + A_hs j i)) :
    IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁)
      (Matrix.of fun i j ↦ a_h i j (slabMk x₀ t₀)) := by
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a_h i j (slabMk x₀ t₀)
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  have hKw_nn : 0 ≤ K_w := by positivity
  have h₀_nn : 0 ≤ h₀ := (abs_nonneg h).trans hh_le
  have hsymm : A₀.IsSymm := by
    ext i j
    simp only [A₀, Matrix.transpose_apply, Matrix.of_apply, ha_def, HolderSpace.smul_apply,
      HolderSpace.add_apply]
    rw [add_comm]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × BootJet4 n := fun θ ↦
    (1 - θ) • bootJetOf w x₀ t₀ + θ • bootJetOf w (x₀ + h • e_s) t₀
  have hc_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let M_γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun θ ↦
    matrixPartialDeriv (fun R ↦ F_ext ((γ θ).1, (γ θ).2.1, (γ θ).2.2.1, R)) (γ θ).2.2.2
  have hquad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ ∧
      A₀.toQuadraticForm' ξ ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 := by
    intro ξ
    have hseg_par : ∀ θ ∈ Icc (0 : ℝ) 1,
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ (M_γ θ).toQuadraticForm' ξ ∧
        (M_γ θ).toQuadraticForm' ξ ≤ (2 * Lam₁) * ‖ξ‖ ^ 2 := fun θ hθ ↦ by
      refine hpar_thick _ hw0_mem (γ θ) ?_ ξ
      have hdiff_s : γ θ - bootJetOf w x₀ t₀ =
          θ • (bootJetOf w (x₀ + h • e_s) t₀ - bootJetOf w x₀ t₀) := by
        dsimp only [γ]; module
      rw [dist_eq_norm, hdiff_s, norm_smul, Real.norm_of_nonneg hθ.1]
      have hdist_w : ‖bootJetOf w (x₀ + h • e_s) t₀ - bootJetOf w x₀ t₀‖ ≤ δ_par := by
        rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        refine max_le ?_ ?_
        · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          nlinarith [hh₀_2, Real.rpow_nonneg h₀_nn (α : ℝ), hKw_nn]
        · have hj := norm_jet4Of_sub_le_of_parabolicC2 hα hα1 w (x₀ + h • e_s) x₀ t₀ t₀
          have hpd : parabolicDist (x₀ + h • e_s, t₀.val) (x₀, t₀.val) = |h| := by
            rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero]
            dsimp only
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          rw [hpd] at hj
          have hrpow : |h| ^ (α : ℝ) ≤ h₀ ^ (α : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hh_le (NNReal.coe_nonneg α)
          calc ‖jet4Of w (x₀ + h • e_s) t₀ - jet4Of w x₀ t₀‖ ≤ K_w * |h| ^ (α : ℝ) := hj
            _ ≤ K_w * h₀ ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow hKw_nn
            _ ≤ δ_par := by linarith [abs_nonneg h, hh₀_2, hh_le]
      calc θ * ‖bootJetOf w (x₀ + h • e_s) t₀ - bootJetOf w x₀ t₀‖
          ≤ 1 * δ_par := mul_le_mul hθ.2 hdist_w (norm_nonneg _) zero_le_one
        _ = δ_par := one_mul _
    have hint_ij : ∀ i j : Fin n, IntervalIntegrable
        (fun θ ↦ M_γ θ i j * ξ i * ξ j) MeasureTheory.volume 0 1 := fun i j ↦ by
      simp_rw [M_γ, matrixPartialDeriv_fderiv_eq hF_cd]
      exact ((((hcont_fdv (0, 0, 0, Matrix.single i j 1)).comp hc_γ).mul
        continuous_const).mul continuous_const).intervalIntegrable 0 1
    have hint_i : ∀ i : Fin n, IntervalIntegrable
        (fun θ ↦ ∑ j : Fin n, M_γ θ i j * ξ i * ξ j) MeasureTheory.volume 0 1 := fun i ↦ by
      have hs : (fun θ ↦ ∑ j : Fin n, M_γ θ i j * ξ i * ξ j) =
          ∑ j : Fin n, (fun θ ↦ M_γ θ i j * ξ i * ξ j) := by
        ext θ; simp only [Finset.sum_apply]
      rw [hs]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
    have hsymm_sum : A₀.toQuadraticForm' ξ =
        (Matrix.of fun i j ↦ A_hs i j (slabMk x₀ t₀)).toQuadraticForm' ξ := by
      rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, A₀ i j * ξ i * ξ j =
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk x₀ t₀) * ξ i * ξ j +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A_hs j i (slabMk x₀ t₀) * ξ i * ξ j := by
        simp only [A₀, Matrix.of_apply, ha_def, HolderSpace.smul_apply, HolderSpace.add_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i : Fin n, ∑ j : Fin n, A_hs j i (slabMk x₀ t₀) * ξ i * ξ j =
          ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk x₀ t₀) * ξ i * ξ j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring_nf; rfl
    have hint_eq : (Matrix.of fun i j ↦ A_hs i j (slabMk x₀ t₀)).toQuadraticForm' ξ =
        ∫ θ in (0 : ℝ)..1, (M_γ θ).toQuadraticForm' ξ := by
      rw [toQuadraticForm'_eq_doubleSum]
      have hA_eq' : ∀ i j, A_hs i j (slabMk x₀ t₀) = ∫ θ in (0 : ℝ)..1, M_γ θ i j := fun i j ↦ by
        rw [hA_eq]
        simp only [space_slabMk, slabTime_slabMk]
        exact intervalIntegral.integral_congr fun θ _ ↦
          (matrixPartialDeriv_fderiv_eq hF_cd (γ θ) i j).symm
      simp_rw [Matrix.of_apply, hA_eq', ← intervalIntegral.integral_mul_const]
      have hsum_j : ∀ i : Fin n, (∑ j : Fin n, ∫ θ in (0 : ℝ)..1, M_γ θ i j * ξ i * ξ j) =
          ∫ θ in (0 : ℝ)..1, ∑ j : Fin n, M_γ θ i j * ξ i * ξ j := fun i ↦
        (intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j).symm
      simp_rw [hsum_j]
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
      exact intervalIntegral.integral_congr fun θ _ ↦ (toQuadraticForm'_eq_doubleSum _ ξ).symm
    rw [hsymm_sum, hint_eq]
    have hint_q : IntervalIntegrable (fun θ ↦ (M_γ θ).toQuadraticForm' ξ)
        MeasureTheory.volume 0 1 := by
      have hs : (fun θ ↦ (M_γ θ).toQuadraticForm' ξ) =
          ∑ i : Fin n, (fun θ ↦ ∑ j : Fin n, M_γ θ i j * ξ i * ξ j) := by
        ext θ; simp only [Finset.sum_apply, toQuadraticForm'_eq_doubleSum]
      rw [hs]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_i i
    constructor
    · simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        hint_q fun θ hθ ↦ (hseg_par θ hθ).1
    · simpa using intervalIntegral.integral_mono_on zero_le_one hint_q
        intervalIntegrable_const fun θ hθ ↦ (hseg_par θ hθ).2
  exact isUniformlyParabolicMatrix_iff.mpr ⟨by positivity, by linarith, hsymm,
    fun ξ ↦ by simpa only [toQuadraticForm'_eq_doubleSum] using hquad ξ⟩

/-- Hadamard / fundamental-theorem-of-calculus linearization of a smooth nonlinearity `F_ext`
evaluated on the parabolic `2`-jet of `w ∈ ParabolicC2HolderSpace α` along a spatial difference
quotient `Δ_h^s w` in any coordinate direction `s : Fin n`. -/
theorem parabolic_diffQuot_linearization_ftc
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v))
    {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) {h : ℝ} (hh_ne : h ≠ 0)
    (B₀ B₁ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hB₀_eq : ∀ p, B₀ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single s 1, 0, 0, 0))
    (hB₁_eq : ∀ p, B₁ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 1, 0, 0))
    (hB₂_eq : ∀ i p, B₂ i p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 0, EuclideanSpace.single i 1, 0))
    (hA_eq : ∀ i j p, A_hs i j p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 0, 0, Matrix.single i j 1))
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    let dw := h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)
    h⁻¹ * (F_ext (bootJetOf w (y + h • EuclideanSpace.single s 1) t) -
        F_ext (bootJetOf w y t)) =
      B₀ (slabMk y t) +
      B₁ (slabMk y t) * valueHolderL hα1 dw (slabMk y t) +
      ∑ i : Fin n, B₂ i (slabMk y t) *
        spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) +
      ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk y t) *
        spatialSecondFDerivL dw (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro dw
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × BootJet4 n := fun θ ↦
    (1 - θ) • bootJetOf w y t + θ • bootJetOf w (y + h • e_s) t
  have hcγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_d : ∀ θ, HasDerivAt γ (bootJetOf w (y + h • e_s) t - bootJetOf w y t) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • bootJetOf w y t)
        ((-1 : ℝ) • bootJetOf w y t) θ :=
      (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul
        (hasDerivAt_const θ (bootJetOf w y t))).congr_deriv (by module)
    have h2 : HasDerivAt (fun r : ℝ ↦ r • bootJetOf w (y + h • e_s) t)
        ((1 : ℝ) • bootJetOf w (y + h • e_s) t) θ :=
      ((hasDerivAt_id θ).smul (hasDerivAt_const θ (bootJetOf w (y + h • e_s) t))).congr_deriv
        (by module)
    exact (h1.add h2).congr_deriv (by module)
  have hcomp_d : ∀ θ, HasDerivAt (fun r ↦ F_ext (γ r))
      (fderiv ℝ F_ext (γ θ) (bootJetOf w (y + h • e_s) t - bootJetOf w y t)) θ :=
    fun θ ↦ (hF_cd.differentiable (by simp) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d θ)
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hcomp_d θ) (((hcont_fdv _).comp hcγ).intervalIntegrable 0 1)
  have hγ0 : γ 0 = bootJetOf w y t := by simp [γ]
  have hγ1 : γ 1 = bootJetOf w (y + h • e_s) t := by simp [γ]
  rw [hγ0, hγ1] at hftc0
  rw [← hftc0, ← intervalIntegral.integral_const_mul]
  let B₀_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (e_s, 0, 0, 0)
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hdecomp : h⁻¹ • (bootJetOf w (y + h • e_s) t - bootJetOf w y t) =
      B₀_v + valueHolderL hα1 dw (slabMk y t) • B₁_v +
      ∑ i : Fin n, spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) • B₂_v i +
      ∑ i : Fin n, ∑ j : Fin n,
        spatialSecondFDerivL dw (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • v_R i j := by
    have h1 : h⁻¹ • ((y + h • e_s) - y) = e_s := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh_ne, one_smul]
    have h2 : h⁻¹ * (w (slabMk (y + h • e_s) t) - w (slabMk y t)) =
        valueHolderL hα1 dw (slabMk y t) := by
      simp [dw, valueHolderL_apply, translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul, e_s]
    have h3 : h⁻¹ • (gradient (fun z ↦ w (slabMk z t)) (y + h • e_s) -
        gradient (fun z ↦ w (slabMk z t)) y) =
        ∑ i : Fin n, spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) •
          EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        have hgc : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
            (gradOfCLM L) k = L (EuclideanSpace.single k (1 : ℝ)) := fun L ↦ by
          have h1' : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (gradOfCLM L) =
              L (EuclideanSpace.single k (1 : ℝ)) := by
            change inner ℝ (EuclideanSpace.single k (1 : ℝ))
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) = _
            rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
          have h2' : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (gradOfCLM L) =
              (gradOfCLM L) k := by
            rw [PiLp.inner_apply]; simp [PiLp.single_apply]
          exact h2'.symm.trans h1'
        rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv,
          (w.hasSpatialFDerivAt t (y + h • e_s)).fderiv, (w.hasSpatialFDerivAt t y).fderiv,
          hgc, hgc]
        simp [dw, spatialFDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul, e_s]
      · intro i _ hik; simp [hik.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h4 : h⁻¹ • (hessianMatrix (fun z ↦ w (slabMk z t)) (y + h • e_s) -
        hessianMatrix (fun z ↦ w (slabMk z t)) y) =
        ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
          Matrix.single i j (1 : ℝ) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hfd_eq : fderiv ℝ (fun z ↦ w (slabMk z t)) =
              fun z ↦ spatialFDerivL w (slabMk z t) :=
            funext fun z ↦ (w.hasSpatialFDerivAt t z).fderiv
          simp only [hessianMatrix_apply, hfd_eq,
            (w.hasSpatialSecondFDerivAt t (y + h • e_s)).fderiv,
            (w.hasSpatialSecondFDerivAt t y).fderiv]
          simp [dw, spatialSecondFDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul, e_s]
        · intro j' _ hj'; simp [hj']
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro i' _ hi'; simp [hi']
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    apply Prod.ext
    · simp only [bootJetOf_apply, B₀_v, B₁_v, B₂_v, v_R, Prod.smul_fst, Prod.fst_sub,
        Prod.fst_add, Prod.fst_sum, smul_zero, Finset.sum_const_zero, add_zero]
      exact h1
    · apply Prod.ext
      · simp only [bootJetOf_apply, jet4Of_apply, B₀_v, B₁_v, B₂_v, v_R, Prod.smul_snd,
          Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add,
          Prod.snd_sum, Prod.fst_sum, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero,
          add_zero, zero_add]
        exact h2
      · apply Prod.ext
        · simp only [bootJetOf_apply, jet4Of_apply, B₀_v, B₁_v, B₂_v, v_R, Prod.smul_snd,
            Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add,
            Prod.snd_sum, Prod.fst_sum, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
          exact h3
        · simp only [bootJetOf_apply, jet4Of_apply, B₀_v, B₁_v, B₂_v, v_R, Prod.smul_snd,
            Prod.snd_sub, Prod.snd_add, Prod.snd_sum, smul_zero, Finset.sum_const_zero, zero_add]
          exact h4
  have hlin_int : ∀ θ, h⁻¹ * fderiv ℝ F_ext (γ θ)
      (bootJetOf w (y + h • e_s) t - bootJetOf w y t) =
      fderiv ℝ F_ext (γ θ) B₀_v +
      valueHolderL hα1 dw (slabMk y t) * fderiv ℝ F_ext (γ θ) B₁_v +
      ∑ i : Fin n, spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) *
        fderiv ℝ F_ext (γ θ) (B₂_v i) +
      ∑ i : Fin n, ∑ j : Fin n,
        spatialSecondFDerivL dw (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ F_ext (γ θ) (v_R i j) := fun θ ↦ by
    have h_sm := congrArg (fderiv ℝ F_ext (γ θ)) hdecomp
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at h_sm
    rw [h_sm, map_add, map_add, map_add, map_smul, smul_eq_mul, map_sum, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
  simp_rw [hlin_int]
  have hc_f : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n, IntervalIntegrable
      (fun θ ↦ fderiv ℝ F_ext (γ θ) v) MeasureTheory.volume 0 1 := fun v ↦
    ((hcont_fdv v).comp hcγ).intervalIntegrable 0 1
  have hint_B₂ : IntervalIntegrable (fun θ ↦ ∑ i : Fin n,
      spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) *
        fderiv ℝ F_ext (γ θ) (B₂_v i)) MeasureTheory.volume 0 1 := by
    have hs : (fun θ ↦ ∑ i : Fin n, spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) *
        fderiv ℝ F_ext (γ θ) (B₂_v i)) = ∑ i : Fin n, (fun θ ↦
        spatialFDerivL dw (slabMk y t) (EuclideanSpace.single i 1) *
          fderiv ℝ F_ext (γ θ) (B₂_v i)) := by
      ext θ; simp only [Finset.sum_apply]
    rw [hs]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hc_f _).const_mul _
  have hint_i' : ∀ i : Fin n, IntervalIntegrable (fun θ ↦ ∑ j : Fin n,
      spatialSecondFDerivL dw (slabMk y t) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * fderiv ℝ F_ext (γ θ) (v_R i j))
      MeasureTheory.volume 0 1 := fun i ↦ by
    have hs : (fun θ ↦ ∑ j : Fin n, spatialSecondFDerivL dw (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ F_ext (γ θ) (v_R i j)) = ∑ j : Fin n, (fun θ ↦
        spatialSecondFDerivL dw (slabMk y t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * fderiv ℝ F_ext (γ θ) (v_R i j)) := by
      ext θ; simp only [Finset.sum_apply]
    rw [hs]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hc_f _).const_mul _
  have hint_R : IntervalIntegrable (fun θ ↦ ∑ i : Fin n, ∑ j : Fin n,
      spatialSecondFDerivL dw (slabMk y t) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * fderiv ℝ F_ext (γ θ) (v_R i j))
      MeasureTheory.volume 0 1 := by
    have hs : (fun θ ↦ ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ F_ext (γ θ) (v_R i j)) = ∑ i : Fin n, (fun θ ↦ ∑ j : Fin n,
        spatialSecondFDerivL dw (slabMk y t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * fderiv ℝ F_ext (γ θ) (v_R i j)) := by
      ext θ; simp only [Finset.sum_apply]
    rw [hs]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_i' i
  rw [intervalIntegral.integral_add ((hc_f _).add ((hc_f _).const_mul _) |>.add hint_B₂) hint_R,
    intervalIntegral.integral_add ((hc_f _).add ((hc_f _).const_mul _)) hint_B₂,
    intervalIntegral.integral_add (hc_f _) ((hc_f _).const_mul _),
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc_f (B₂_v i)).const_mul _,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint_i' i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc_f (v_R _ j)).const_mul _,
    intervalIntegral.integral_const_mul]
  rw [hB₀_eq, hB₁_eq]
  simp_rw [hB₂_eq, hA_eq]
  simp only [γ, B₀_v, B₁_v, B₂_v, v_R, e_s, space_slabMk, slabTime_slabMk]
  rw [mul_comm (valueHolderL hα1 dw (slabMk y t)) _]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end LinearizationAndParabolicity

end PaperLib.Analysis.PDE

end
