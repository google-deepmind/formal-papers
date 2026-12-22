/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherWeakSol

import PaperLib.Geometry.MeanCurvatureBernstein.HigherLinearized
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Quantitative interior `C^{2,α}` regularity for truncated area weak solutions

This module applies De Giorgi Hölder continuity and divergence-form Schauder regularity to the
weak linearized PDE of `PaperLib.Geometry.MeanCurvatureBernstein.HigherLinearized` in arbitrary
dimension `n + 1`, obtaining quantitative interior `C^{2,α}` estimates on concentric balls, global
`C²` locally Hölder-Hessian representatives on arbitrary open sets `Ω ⊆ ℝ^{n+1}`, and uniform
`C^{2,α}` a priori estimates for classical `C²` minimal graphs with a gradient bound. All results
hold under standard Lean axioms.

## Main results (in `PaperLib.Geometry.MeanCurvatureBernstein`)

* `exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol`:
  quantitative interior `C^{2,α}` estimate on concentric balls for weak solutions of
  `-div(truncAreaGrad M (∇ u)) = 0`.
* `exists_contDiffOn_two_locally_holder_of_isTruncAreaWeakSol`:
  global `C²` representative with locally `α`-Hölder Hessian on an arbitrary open set
  `Ω ⊆ ℝ^{n+1}`.
* `exists_hessian_bound_and_holder_of_graphMeanCurvature_eq_zero`:
  uniform `C^{2,α}` a priori bound on `closedBall x₀ (r / 4)` for classical `C²` minimal graphs on
  `ball x₀ r` with `‖∇ u‖ ≤ M`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.Geometry.MeanCurvatureBernstein

/-! ### Elementary Hölder, `L²`-to-`L^∞`, and `C²` assembly helpers -/

section Helpers

private theorem holderOnWith_of_dist_le_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C α : ℝ≥0} {f : X → Y} {S : Set X}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderOnWith C α f S := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem holderOnWith_of_le_exponent {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K α₀ α : ℝ≥0} {D : ℝ} {f : X → Y} {S : Set X}
    (h : HolderOnWith K α₀ f S) (hα : α ≤ α₀) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    HolderOnWith (K * D.toNNReal ^ ((α₀ : ℝ) - (α : ℝ))) α f S := by
  refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 : dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α₀ : ℝ) := h.dist_le hx hy
  have hsub0 : 0 ≤ (α₀ : ℝ) - (α : ℝ) := sub_nonneg.2 hα
  by_cases hd0 : dist x y = 0
  · have hpos_α₀ : (α₀ : ℝ) ≠ 0 ∨ (α₀ : ℝ) = 0 := ne_or_eq _ _
    rcases hpos_α₀ with hne | hzero
    · rw [hd0, Real.zero_rpow hne, mul_zero] at h1
      exact h1.trans (by positivity)
    · have hα_zero : (α : ℝ) = 0 := le_antisymm (by linarith [show (α : ℝ) ≤ (α₀ : ℝ) from hα])
        α.coe_nonneg
      rw [hzero, Real.rpow_zero, mul_one] at h1
      rw [hzero, hα_zero, sub_self, NNReal.rpow_zero, mul_one, Real.rpow_zero, mul_one]
      exact h1
  · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hrpow : dist x y ^ (α₀ : ℝ) =
        dist x y ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hdpos, sub_add_cancel]
    have hD_le : dist x y ^ ((α₀ : ℝ) - (α : ℝ)) ≤ D ^ ((α₀ : ℝ) - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg (hdiam x hx y hy) hsub0
    have hcoe : ((K * D.toNNReal ^ ((α₀ : ℝ) - (α : ℝ)) : ℝ≥0) : ℝ) =
        (K : ℝ) * D ^ ((α₀ : ℝ) - (α : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal D hD]
    rw [hcoe]
    calc dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α₀ : ℝ) := h1
      _ = (K : ℝ) * (dist x y ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ)) := by rw [hrpow]
      _ ≤ (K : ℝ) * (D ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          gcongr
      _ = (K : ℝ) * D ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

private theorem holderOnWith_mono_const {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ α : ℝ≥0} {f : X → Y} {S : Set X}
    (h : HolderOnWith K₁ α f S) (hK : K₁ ≤ K₂) : HolderOnWith K₂ α f S :=
  fun x hx y hy ↦ (h x hx y hy).trans (by gcongr)

private theorem holderOnWith_sum_basis {n : ℕ} {K α : ℝ≥0}
    {p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hp : ∀ k : Fin (n + 1), HolderOnWith K α (p k) S) :
    HolderOnWith (((n + 1 : ℕ) : ℝ≥0) * K) α
      (fun x ↦ ∑ k : Fin (n + 1), p k x • EuclideanSpace.basisFun (Fin (n + 1)) ℝ k) S := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin (n + 1), (p k x • b k - p k y • b k)‖
      ≤ ∑ k : Fin (n + 1), ‖p k x • b k - p k y • b k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (n + 1), (K : ℝ) * dist x y ^ (α : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, b.orthonormal.1 k, mul_one, ← Real.dist_eq]
        exact (hp k).dist_le hx hy
    _ = ((((n + 1 : ℕ) : ℝ≥0) * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        simp [mul_assoc]

private theorem measureReal_ball_eq_zero_center {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (ρ : ℝ) :
    volume.real (ball x₀ ρ) = volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) := by
  have hpre : ball x₀ ρ =
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y + (-x₀)) ⁻¹'
        ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [sub_eq_add_neg]
  rw [Measure.real, Measure.real, hpre, measure_preimage_add_right]

private theorem norm_le_of_holderOnWith_l2_ball {n : ℕ} {K α : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : HolderOnWith K α f (closedBall x₀ ρ))
    {g : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict (ball x₀ ρ))}
    (hfg : (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (ball x₀ ρ)] f) :
    ∀ z ∈ closedBall x₀ ρ,
      ‖f z‖ ≤ (K : ℝ) * (2 * ρ) ^ (α : ℝ) +
        (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)))⁻¹ * ‖g‖ := by
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hvol_pos : 0 < volume.real (ball x₀ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hρ).ne' measure_ball_lt_top.ne
  have hsqrt_pos : 0 < √(volume.real (ball x₀ ρ)) := Real.sqrt_pos.2 hvol_pos
  have h1_mem :
      MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) 2 (volume.restrict (ball x₀ ρ)) :=
    memLp_const 1
  have hgn_mem : MemLp (fun y ↦ ‖g y‖) 2 (volume.restrict (ball x₀ ρ)) := (Lp.memLp g).norm
  have h1_norm : ‖h1_mem.toLp (fun _ ↦ (1 : ℝ))‖ = √(volume.real (ball x₀ ρ)) := by
    have hsq := h1_mem.norm_toLp_sq
    simp only [Real.norm_eq_abs, abs_one, one_pow, integral_const, MeasurableSet.univ,
      measureReal_restrict_apply, univ_inter, smul_eq_mul, mul_one] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hgn_norm : ‖hgn_mem.toLp (fun y ↦ ‖g y‖)‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgn_mem.coeFn_toLp, eLpNorm_norm]
    exact Lp.aestronglyMeasurable g
  have hint_g : ∫ y in ball x₀ ρ, ‖g y‖ ≤ √(volume.real (ball x₀ ρ)) * ‖g‖ := by
    have heq : ∫ y in ball x₀ ρ, ‖g y‖ =
        ⟪h1_mem.toLp (fun _ ↦ (1 : ℝ)), hgn_mem.toLp (fun y ↦ ‖g y‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp, hgn_mem.coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.conj_to_real, mul_one]
    rw [heq, ← h1_norm, ← hgn_norm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  intro z hz
  have hpt : ∀ y ∈ ball x₀ ρ, ‖f z‖ ≤ (K : ℝ) * (2 * ρ) ^ (α : ℝ) + ‖f y‖ := by
    intro y hy
    have hyc : y ∈ closedBall x₀ ρ := ball_subset_closedBall hy
    have hdist : dist z y ≤ 2 * ρ := by
      calc dist z y ≤ dist z x₀ + dist x₀ y := dist_triangle z x₀ y
        _ = dist z x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ ρ + ρ := add_le_add hz hyc
        _ = 2 * ρ := by ring
    have hosc : ‖f z - f y‖ ≤ (K : ℝ) * (2 * ρ) ^ (α : ℝ) := by
      rw [← dist_eq_norm]
      calc dist (f z) (f y) ≤ (K : ℝ) * dist z y ^ (α : ℝ) := hf.dist_le hz hyc
        _ ≤ (K : ℝ) * (2 * ρ) ^ (α : ℝ) := by
            gcongr
    linarith [norm_le_insert' (f z) (f y)]
  have hint_le : ∫ _ in ball x₀ ρ, ‖f z‖ ≤
      ∫ y in ball x₀ ρ, ((K : ℝ) * (2 * ρ) ^ (α : ℝ) + ‖g y‖) := by
    refine integral_mono_ae (integrable_const _)
      ((integrable_const _).add (hgn_mem.integrable one_le_two)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hfg] with y hy hgy
    rw [hgy]
    exact hpt y hy
  rw [integral_add (integrable_const _) (hgn_mem.integrable one_le_two),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hint_le
  have hmul : volume.real (ball x₀ ρ) * ‖f z‖ ≤
      volume.real (ball x₀ ρ) * ((K : ℝ) * (2 * ρ) ^ (α : ℝ) +
        (√(volume.real (ball x₀ ρ)))⁻¹ * ‖g‖) := by
    have hsq : volume.real (ball x₀ ρ) * (√(volume.real (ball x₀ ρ)))⁻¹ =
        √(volume.real (ball x₀ ρ)) := by
      calc volume.real (ball x₀ ρ) * (√(volume.real (ball x₀ ρ)))⁻¹
          = (√(volume.real (ball x₀ ρ)) * √(volume.real (ball x₀ ρ))) *
              (√(volume.real (ball x₀ ρ)))⁻¹ := by rw [Real.mul_self_sqrt hvol_pos.le]
        _ = √(volume.real (ball x₀ ρ)) := by field_simp [hsqrt_pos.ne']
    have hcalc : volume.real (ball x₀ ρ) *
        ((K : ℝ) * (2 * ρ) ^ (α : ℝ) + (√(volume.real (ball x₀ ρ)))⁻¹ * ‖g‖) =
        volume.real (ball x₀ ρ) * ((K : ℝ) * (2 * ρ) ^ (α : ℝ)) +
        √(volume.real (ball x₀ ρ)) * ‖g‖ := by
      calc volume.real (ball x₀ ρ) *
              ((K : ℝ) * (2 * ρ) ^ (α : ℝ) + (√(volume.real (ball x₀ ρ)))⁻¹ * ‖g‖)
          = volume.real (ball x₀ ρ) * ((K : ℝ) * (2 * ρ) ^ (α : ℝ)) +
              (volume.real (ball x₀ ρ) * (√(volume.real (ball x₀ ρ)))⁻¹) * ‖g‖ := by ring
        _ = volume.real (ball x₀ ρ) * ((K : ℝ) * (2 * ρ) ^ (α : ℝ)) +
              √(volume.real (ball x₀ ρ)) * ‖g‖ := by rw [hsq]
    linarith
  have hdiv := le_of_mul_le_mul_left hmul hvol_pos
  rw [measureReal_ball_eq_zero_center x₀ ρ] at hdiv
  exact hdiv

private theorem opNorm_innerSL_smulRight_le {n : ℕ}
    (v : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    ‖(innerSL ℝ v).smulRight (innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k))‖ ≤
      ‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
  have hbk : ‖innerSL ℝ (b k)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, innerSL_apply_apply, Real.norm_eq_abs]
    simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) y
  calc |⟪v, z⟫_ℝ| * ‖innerSL ℝ (b k)‖
      ≤ (‖v‖ * ‖z‖) * 1 := mul_le_mul (abs_real_inner_le_norm v z) hbk (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖v‖ * ‖z‖ := mul_one _

private theorem exists_contDiffOn_two_with_hessian_on_ball {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2}
    {w : Fin (n + 1) → W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2}
    {H : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw_line : ∀ k : Fin (n + 1),
      HasWeakLineDerivOn volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ (W1p.value u)
        (W1p.value (w k)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k))
    (hH_cont : ∀ k : Fin (n + 1), ContinuousOn (H k) (ball x₀ (r / 2)))
    (hH_ae : ∀ k : Fin (n + 1),
      (W1p.gradient (w k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ (r / 2))] H k) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 g (ball x₀ (r / 2)) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (ball x₀ (r / 2))] g ∧
      ∀ x ∈ ball x₀ (r / 2),
        fderiv ℝ (fderiv ℝ g) x =
          ∑ k : Fin (n + 1),
            (innerSL ℝ (H k x)).smulRight
              (innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hB2B1 : B₂ ≤ B₁ := ball_subset_ball (by linarith)
  have hB2O : B₂ ≤ Omega := ball_subset_ball (by linarith)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hex_gk (k : Fin (n + 1)) : ∃ gk : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 1 gk (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (W1p.value (w k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))] gk ∧
      ∀ x ∈ (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))), HasFDerivAt gk (innerSL ℝ (H k x)) x := by
    have hweak : HasWeakFDerivOn volume B₂ (W1p.value (w k)) (fun x ↦ innerSL ℝ (H k x)) :=
      ((W1p.hasWeakFDerivOn (w k)).mono hB2B1).congr_ae_deriv ((hH_ae k).fun_comp (innerSL ℝ))
    have hU_cont : ContinuousOn (fun x ↦ innerSL ℝ (H k x))
        (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin (n + 1)))).continuous.comp_continuousOn (hH_cont k)
    exact hweak.exists_contDiffOn_one_ae_eq hU_cont
  choose gk hgk_cd hgk_ae hgk_fd using hex_gk
  have hu_loc : LocallyIntegrableOn (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    ((W1p.hasWeakFDerivOn u).mono hB2O).locallyIntegrableOn
  have hline_gk (k : Fin (n + 1)) : HasWeakLineDerivOn volume B₂ (W1p.value u) (gk k) (b k) :=
    ((hw_line k).mono hB2B1).congr_ae_deriv (hgk_ae k)
  obtain ⟨hU_cd, hU_weak⟩ :=
    contDiffOn_sum_innerSL_and_hasWeakFDerivOn (b := b) (k := (1 : ℕ∞)) hgk_cd hu_loc hline_gk
  obtain ⟨g, hg_cd, hug_ae, hg_fd⟩ := hU_weak.exists_contDiffOn_succ_ae_eq hU_cd
  have hg_cd2 : ContDiffOn ℝ 2 g (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h2 : ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 := by norm_num
    rw [h2] at hg_cd
    convert hg_cd
  refine ⟨g, hg_cd2, hug_ae, fun x hx ↦ ?_⟩
  let U : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    fun y ↦ ∑ k : Fin (n + 1), gk k y • innerSL ℝ (b k)
  have hev : fderiv ℝ g =ᶠ[𝓝 x] U := by
    filter_upwards [B₂.isOpen.mem_nhds hx] with y hy
    exact (hg_fd y hy).fderiv
  rw [hev.fderiv_eq]
  have hU_fd : HasFDerivAt U
      (∑ k : Fin (n + 1), (innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))) x := by
    have hterm (k : Fin (n + 1)) :
        HasFDerivAt (fun y ↦ gk k y • innerSL ℝ (b k))
          ((innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))) x :=
      (hgk_fd k x hx).smul_const (innerSL ℝ (b k))
    simpa only [U] using HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  exact hU_fd.fderiv

end Helpers

/-! ### Quantitative interior `C^{2,α}` regularity on concentric balls -/

section BallRegularity

private theorem deGiorgi_grad_holder_step {n : ℕ} {M r B_grad : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2}
    {w : Fin (n + 1) → W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2}
    {lam : ℝ} {α₀ α : ℝ≥0} {C_DG : ℝ} (hC_DG : 0 ≤ C_DG)
    (hDG : ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) →
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {v : W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2},
      PDE.UniformlyEllipticOn (ball x₀ (3 * r / 4)) a lam 1 →
      AEStronglyMeasurable a (volume.restrict (ball x₀ (3 * r / 4))) →
      (∀ φ : W1p0 volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2,
        PDE.energyFormH1 a 0 0 v (φ : W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2) = 0) →
      0 < r / 16 → cthickening (r / 16) (closedBall x₀ (5 * r / 8)) ⊆ ball x₀ (3 * r / 4) →
      HolderOnWith (C_DG * (r / 16) ^ (-(α₀ : ℝ)) *
        ((r / 16) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
          √(∫ y in ball x₀ (3 * r / 4), W1p.value v y ^ 2))).toNNReal
        α₀ (preciseRepresentative volume (W1p.value v)) (closedBall x₀ (5 * r / 8)))
    (hα_le : α ≤ α₀)
    (ha_ell : PDE.UniformlyEllipticOn (ball x₀ (3 * r / 4))
      (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) lam 1)
    (ha_meas : AEStronglyMeasurable
      (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x))
      (volume.restrict (ball x₀ (3 * r / 4))))
    (hw_val : ∀ k : Fin (n + 1),
      (W1p.value (w k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (ball x₀ (3 * r / 4))]
          fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (n + 1)) ℝ k⟫_ℝ)
    (hw_pde : ∀ k : Fin (n + 1),
      ∀ v : W1p0 volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2,
        PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 (w k)
          (v : W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2) = 0)
    (hgrad_le : ‖W1p.gradient u‖ ≤ B_grad) :
    let R_DG := r / 16
    let K_DG_max := (C_DG * R_DG ^ (-(α₀ : ℝ)) *
      (R_DG ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * B_grad)).toNNReal
    let K_1 := K_DG_max * (5 * r / 4).toNNReal ^ ((α₀ : ℝ) - (α : ℝ))
    let P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun x ↦ ∑ k : Fin (n + 1),
        preciseRepresentative volume (W1p.value (w k)) x •
          EuclideanSpace.basisFun (Fin (n + 1)) ℝ k
    HolderOnWith (((n + 1 : ℕ) : ℝ≥0) * K_1) α P (closedBall x₀ (5 * r / 8)) ∧
    P =ᵐ[volume.restrict (ball x₀ (3 * r / 4))]
      (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
  dsimp only
  let Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  have hB1O : B₁ ≤ Omega := ball_subset_ball (by linarith)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let R_DG : ℝ := r / 16
  have hR_DG_pos : 0 < R_DG := by positivity
  let K₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall x₀ (5 * r / 8)
  have hcthick : cthickening R_DG K₂ ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x hx
    have hne : K₂.Nonempty := ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨y, hyK₂, hyd⟩ := (isCompact_closedBall x₀ (5 * r / 8)).exists_infDist_eq_dist hne x
    have hle : dist x y ≤ R_DG := by
      rw [← hyd, Metric.infDist, ← ENNReal.toReal_ofReal hR_DG_pos.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.1 hx)
    change dist x x₀ < 3 * r / 4
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ ≤ R_DG + 5 * r / 8 := add_le_add hle hyK₂
      _ < 3 * r / 4 := by dsimp only [R_DG]; linarith
  let K_DG_max : ℝ≥0 := (C_DG * R_DG ^ (-(α₀ : ℝ)) *
    (R_DG ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * B_grad)).toNNReal
  let K_1 : ℝ≥0 := K_DG_max * (5 * r / 4).toNNReal ^ ((α₀ : ℝ) - (α : ℝ))
  let p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun k ↦ preciseRepresentative volume (W1p.value (w k))
  have hp_holder (k : Fin (n + 1)) : HolderOnWith K_1 α (p k) K₂ := by
    have hDG_k := hDG ha_ell ha_meas (hw_pde k) hR_DG_pos hcthick
    have hl2_w :
        √(∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value (w k) y ^ 2) ≤
          B_grad := by
      have hsq :
          ∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value (w k) y ^ 2 ≤
            ‖W1p.gradient u‖ ^ 2 := by
        have hint_u : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ 2)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
          (Lp.memLp (W1p.gradient u)).norm.integrable_sq
        have hval_sq :
            ∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value (w k) y ^ 2 ≤
              ∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u y‖ ^ 2 := by
          refine integral_mono_ae ((Lp.memLp (W1p.value (w k))).integrable_sq.congr
            (Eventually.of_forall fun y ↦ by simp))
            (hint_u.mono_set hB1O) ?_
          filter_upwards [hw_val k] with y hy
          rw [hy]
          have h1 : |⟪W1p.gradient u y, b k⟫_ℝ| ≤ ‖W1p.gradient u y‖ := by
            simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (W1p.gradient u y) (b k)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
        have hmono := setIntegral_mono_set hint_u
          (Eventually.of_forall fun y ↦ sq_nonneg _) (Eventually.of_forall hB1O)
        have hnorm_sq :
            ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u y‖ ^ 2 =
              ‖W1p.gradient u‖ ^ 2 := by
          have h1 := (Lp.memLp (W1p.gradient u)).norm_toLp_sq
          rw [Lp.toLp_coeFn] at h1
          exact h1.symm
        linarith
      have hsqrt_le :
          √(∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value (w k) y ^ 2) ≤
            ‖W1p.gradient u‖ := by
        calc √(∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value (w k) y ^ 2)
            ≤ √(‖W1p.gradient u‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ‖W1p.gradient u‖ := Real.sqrt_sq (norm_nonneg _)
      exact hsqrt_le.trans hgrad_le
    have hK_le : (C_DG * R_DG ^ (-(α₀ : ℝ)) * (R_DG ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
        √(∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            W1p.value (w k) y ^ 2))).toNNReal ≤ K_DG_max := by
      refine Real.toNNReal_le_toNNReal ?_
      have h1 : 0 ≤ C_DG * R_DG ^ (-(α₀ : ℝ)) := by positivity
      have h2 : 0 ≤ R_DG ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2_w h2) h1
    have hDG_k' : HolderOnWith K_DG_max α₀ (p k) K₂ := holderOnWith_mono_const hDG_k hK_le
    refine holderOnWith_of_le_exponent hDG_k' hα_le (by positivity) fun x hx y hy ↦ ?_
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ 5 * r / 8 + 5 * r / 8 := add_le_add hx hy
      _ = 5 * r / 4 := by ring
  refine ⟨holderOnWith_sum_basis hp_holder, ?_⟩
  have hp_ae (k : Fin (n + 1)) :
      p k =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ ⟪W1p.gradient u x, b k⟫_ℝ := by
    have hloc : LocallyIntegrableOn (W1p.value (w k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (W1p.value (w k))).locallyIntegrable (by norm_num))
    exact (ae_eq_restrict_preciseRepresentative B₁.isOpen hloc).symm.trans (hw_val k)
  have hall : ∀ᵐ x ∂volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ k : Fin (n + 1), p k x = ⟪W1p.gradient u x, b k⟫_ℝ := ae_all_iff.2 hp_ae
  filter_upwards [hall] with x hx
  ext j
  change (∑ k : Fin (n + 1), p k x • b k) j = (W1p.gradient u x) j
  rw [← inner_basisFun_eq_apply (∑ k : Fin (n + 1), p k x • b k) j, sum_inner]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_smul_left, inner_basisFun_eq_apply, hx j, inner_basisFun_eq_apply]
    simp [b, EuclideanSpace.basisFun_apply]
  · intro k _ hkj
    rw [real_inner_smul_left, inner_basisFun_eq_apply]
    simp [b, EuclideanSpace.basisFun_apply, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem hessian_bound_and_holder_of_H {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r C_H : ℝ} {K_H α : ℝ≥0}
    (hr : 0 < r) (hα_pos : 0 < α)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2}
    {w : Fin (n + 1) → W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2}
    (hw_line : ∀ k : Fin (n + 1),
      HasWeakLineDerivOn volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ (W1p.value u)
        (W1p.value (w k)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k))
    (H : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hH_holder : ∀ k : Fin (n + 1), HolderOnWith K_H α (H k) (closedBall x₀ (r / 2)))
    (hH_ae : ∀ k : Fin (n + 1),
      (W1p.gradient (w k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ (r / 2))] H k)
    (hH_norm : ∀ k : Fin (n + 1), ∀ z ∈ closedBall x₀ (r / 2), ‖H k z‖ ≤ C_H) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 g (ball x₀ (r / 2)) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (ball x₀ (r / 2))] g ∧
      (∀ x ∈ ball x₀ (r / 2), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ((n : ℝ) + 1) * C_H) ∧
      HolderOnWith (((n + 1 : ℕ) : ℝ≥0) * K_H) α
        (fderiv ℝ (fderiv ℝ g)) (ball x₀ (r / 2)) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hH_cont (k : Fin (n + 1)) : ContinuousOn (H k) (ball x₀ (r / 2)) :=
    ((hH_holder k).continuousOn hα_pos).mono ball_subset_closedBall
  obtain ⟨g, hg_cd2, hug_ae, hg_hess⟩ :=
    exists_contDiffOn_two_with_hessian_on_ball hr hw_line hH_cont hH_ae
  refine ⟨g, hg_cd2, hug_ae, ?_, ?_⟩
  · intro x hx
    rw [hg_hess x hx]
    have hns : ‖∑ k : Fin (n + 1), (innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))‖ ≤
        ∑ k : Fin (n + 1), ‖(innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))‖ :=
      norm_sum_le Finset.univ fun k ↦ (innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))
    have hsum : ∑ k : Fin (n + 1), ‖(innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k))‖ ≤
        ∑ _k : Fin (n + 1), C_H :=
      Finset.sum_le_sum fun k _ ↦
        (opNorm_innerSL_smulRight_le (H k x) k).trans (hH_norm k x (ball_subset_closedBall hx))
    have hconst : ∑ _k : Fin (n + 1), C_H = ((n : ℝ) + 1) * C_H := by simp
    exact hns.trans (hsum.trans_eq hconst)
  · refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hg_hess x hx, hg_hess y hy, ← Finset.sum_sub_distrib]
    have hns : ‖∑ k : Fin (n + 1), ((innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k)) -
          (innerSL ℝ (H k y)).smulRight (innerSL ℝ (b k)))‖ ≤
        ∑ k : Fin (n + 1), ‖(innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k)) -
          (innerSL ℝ (H k y)).smulRight (innerSL ℝ (b k))‖ :=
      norm_sum_le Finset.univ fun k ↦
        (innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k)) -
          (innerSL ℝ (H k y)).smulRight (innerSL ℝ (b k))
    have hsum : ∑ k : Fin (n + 1), ‖(innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k)) -
          (innerSL ℝ (H k y)).smulRight (innerSL ℝ (b k))‖ ≤
        ∑ _k : Fin (n + 1), (K_H : ℝ) * dist x y ^ (α : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsub : (innerSL ℝ (H k x)).smulRight (innerSL ℝ (b k)) -
          (innerSL ℝ (H k y)).smulRight (innerSL ℝ (b k)) =
          (innerSL ℝ (H k x - H k y)).smulRight (innerSL ℝ (b k)) := by
        ext z w
        simp [sub_mul]
      rw [hsub]
      calc ‖(innerSL ℝ (H k x - H k y)).smulRight (innerSL ℝ (b k))‖
          ≤ ‖H k x - H k y‖ := opNorm_innerSL_smulRight_le (H k x - H k y) k
        _ = dist (H k x) (H k y) := (dist_eq_norm _ _).symm
        _ ≤ (K_H : ℝ) * dist x y ^ (α : ℝ) :=
            (hH_holder k).dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    have hconst : ∑ _k : Fin (n + 1), (K_H : ℝ) * dist x y ^ (α : ℝ) =
        ((((n + 1 : ℕ) : ℝ≥0) * K_H : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      simp [mul_assoc]
    exact hns.trans (hsum.trans_eq hconst)

private theorem schauder_hessian_holder_step {n : ℕ} {M r lam B_wgrad M_sch C_Sch : ℝ}
    {L_M K_1 K_a α : ℝ≥0} (hr : 0 < r) (hC_Sch : 0 ≤ C_Sch)
    (hlam : lam = truncEllipticityConst M)
    (hK_a : K_a = L_M * (((n + 1 : ℕ) : ℝ≥0) * K_1))
    (hM_sch : M_sch = (K_a : ℝ) * (r / 16) ^ (α : ℝ))
    (hL_M : LipschitzWith L_M (fun p : EuclideanSpace ℝ (Fin (n + 1)) ↦
      PDE.matrixBilinearForm (truncAreaHessMatrix M p)))
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2}
    {w : Fin (n + 1) → W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2}
    {P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hP_holder : HolderOnWith (((n + 1 : ℕ) : ℝ≥0) * K_1) α P (closedBall x₀ (5 * r / 8)))
    (hP_ae : P =ᵐ[volume.restrict (ball x₀ (3 * r / 4))]
      (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
    (hw_gnorm_B : ∀ k : Fin (n + 1), ‖W1p.gradient (w k)‖ ≤ B_wgrad)
    (hw_pde : ∀ k : Fin (n + 1),
      ∀ v : W1p0 volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2,
        PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 (w k)
          (v : W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2) = 0)
    (hSch : ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) →
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG : ℝ≥0} {v : W1p volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2},
      PDE.UniformlyEllipticOn (closedBall x₀ (r / 2)) a lam 1 →
      HolderOnWith Ka α (fun x ↦ PDE.matrixBilinearForm (a x))
        (thickening (r / 16) (closedBall x₀ (r / 2))) →
      HolderOnWith KG α G (thickening (r / 16) (closedBall x₀ (r / 2))) →
      (Ka : ℝ) * (r / 16) ^ (α : ℝ) ≤ M_sch →
      (∀ φ : 𝓓((⟨ball x₀ (3 * r / 4), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
        PDE.energyFormH1 a 0 0 v
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ (3 * r / 4), isOpen_ball⟩ 2 φ) =
          ∫ x in ball x₀ (3 * r / 4),
            ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      0 < r / 16 → thickening (r / 16) (closedBall x₀ (r / 2)) ⊆ ball x₀ (3 * r / 4) →
      HolderOnWith (C_Sch * ((KG : ℝ) +
        (r / 16) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient v‖)).toNNReal
        α (preciseRepresentative volume (W1p.gradient v : _ → _)) (closedBall x₀ (r / 2))) :
    let K_H : ℝ≥0 :=
      (C_Sch * ((0 : ℝ≥0) + (r / 16) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * B_wgrad)).toNNReal
    let C_H : ℝ := (K_H : ℝ) * (2 * (r / 2)) ^ (α : ℝ) +
      (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2))))⁻¹ * B_wgrad
    let H : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun k ↦ preciseRepresentative volume (W1p.gradient (w k) : _ → _)
    (∀ k : Fin (n + 1), HolderOnWith K_H α (H k) (closedBall x₀ (r / 2))) ∧
    (∀ k : Fin (n + 1),
      (W1p.gradient (w k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ (r / 2))] H k) ∧
    (∀ k : Fin (n + 1), ∀ z ∈ closedBall x₀ (r / 2), ‖H k z‖ ≤ C_H) := by
  dsimp only
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hB2B1 : B₂ ≤ B₁ := ball_subset_ball (by linarith)
  let R_DG : ℝ := r / 16
  have hR_DG_pos : 0 < R_DG := by positivity
  let K₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall x₀ (5 * r / 8)
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall x₀ (r / 2)
  let aP : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ truncAreaHessMatrix M (P x)
  have hthick_K₂ : thickening R_DG S ⊆ K₂ := by
    intro x hx
    obtain ⟨y, hyS, hyd⟩ := Metric.mem_thickening_iff.1 hx
    change dist x x₀ ≤ 5 * r / 8
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ ≤ R_DG + r / 2 := add_le_add hyd.le hyS
      _ ≤ 5 * r / 8 := by dsimp only [R_DG]; linarith
  have hthick_B₁ : thickening R_DG S ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hthick_K₂.trans (closedBall_subset_ball (by linarith))
  have haP_ell : PDE.UniformlyEllipticOn S aP lam 1 := by
    rw [hlam]
    exact truncAreaHessMatrix_uniformlyEllipticOn S M P
  have haP_holder :
      HolderOnWith K_a α (fun x ↦ PDE.matrixBilinearForm (aP x)) (thickening R_DG S) := by
    refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
    have h1 := hL_M.dist_le_mul (P x) (P y)
    have h2 := (hP_holder.mono hthick_K₂).dist_le hx hy
    have h3 : ((K_a : ℝ≥0) : ℝ) = (L_M : ℝ) * ((((n + 1 : ℕ) : ℝ≥0) * K_1 : ℝ≥0) : ℝ) := by
      rw [hK_a]; simp
    rw [h3, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L_M.coe_nonneg)
  have hzero_holder :
      HolderOnWith 0 α (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (0 : EuclideanSpace ℝ (Fin (n + 1)))) (thickening R_DG S) :=
    holderOnWith_of_dist_le_mul fun _ _ _ _ ↦ by simp
  have hw_pde_aP (k : Fin (n + 1)) (φ : 𝓓(B₁, ℝ)) :
      PDE.energyFormH1 aP 0 0 (w k) (W1p.ofTestFunctionₗ volume B₁ 2 φ) =
      ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
    have h0 := hw_pde k ⟨W1p.ofTestFunctionₗ volume B₁ 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hrhs : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = 0 := by simp
    rw [hrhs, ← h0, PDE.energyFormH1_zero_zero_eq_setIntegral,
      PDE.energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hP_ae] with x hx
    dsimp only [aP]
    rw [hx]
  let K_H : ℝ≥0 :=
    (C_Sch * ((0 : ℝ≥0) + R_DG ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * B_wgrad)).toNNReal
  let C_H : ℝ := (K_H : ℝ) * (2 * (r / 2)) ^ (α : ℝ) +
    (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2))))⁻¹ * B_wgrad
  let H : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k ↦ preciseRepresentative volume (W1p.gradient (w k) : _ → _)
  have hH_holder (k : Fin (n + 1)) : HolderOnWith K_H α (H k) S := by
    have hS_k := hSch haP_ell haP_holder hzero_holder hM_sch.ge (hw_pde_aP k) hR_DG_pos hthick_B₁
    refine holderOnWith_mono_const hS_k ?_
    refine Real.toNNReal_le_toNNReal ?_
    have h1 : 0 ≤ R_DG ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hw_gnorm_B k) h1
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC_Sch
  have hH_ae (k : Fin (n + 1)) :
      (W1p.gradient (w k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))] H k := by
    have hloc : LocallyIntegrableOn
        (W1p.gradient (w k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (((Lp.memLp (W1p.gradient (w k))).mono_measure
          (Measure.restrict_mono hB2B1 le_rfl)).locallyIntegrable (by norm_num))
    exact ae_eq_restrict_preciseRepresentative B₂.isOpen hloc
  have hH_norm (k : Fin (n + 1)) : ∀ z ∈ S, ‖H k z‖ ≤ C_H := by
    let gw : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      ((Lp.memLp (W1p.gradient (w k))).mono_measure
        (Measure.restrict_mono hB2B1 le_rfl)).toLp _
    have hgw_ae : (gw : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))] H k :=
      (((Lp.memLp (W1p.gradient (w k))).mono_measure
        (Measure.restrict_mono hB2B1 le_rfl)).coeFn_toLp).trans (hH_ae k)
    have hgw_norm : ‖gw‖ ≤ B_wgrad := by
      have h1 : ‖gw‖ ≤ ‖W1p.gradient (w k)‖ := by
        rw [Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (((Lp.memLp (W1p.gradient (w k))).mono_measure
            (Measure.restrict_mono hB2B1 le_rfl)).coeFn_toLp)]
        exact ENNReal.toReal_mono (Lp.memLp (W1p.gradient (w k))).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono hB2B1 le_rfl))
      exact h1.trans (hw_gnorm_B k)
    intro z hz
    have hbd := norm_le_of_holderOnWith_l2_ball (half_pos hr) (hH_holder k) hgw_ae z hz
    calc ‖H k z‖ ≤ (K_H : ℝ) * (2 * (r / 2)) ^ (α : ℝ) +
            (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2))))⁻¹ * ‖gw‖ := hbd
      _ ≤ (K_H : ℝ) * (2 * (r / 2)) ^ (α : ℝ) +
            (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2))))⁻¹ * B_wgrad := by
          gcongr
      _ = C_H := rfl
  exact ⟨hH_holder, hH_ae, hH_norm⟩

/-- **Quantitative interior `C^{2,α}` regularity on concentric balls.**
For any `n`, `M`, `r > 0`, and gradient `L²`-bound `B_grad ≥ 0`, there exist `α ∈ (0, 1)`,
`C_hess ≥ 0`, and `K_hess` (depending only on `n, M, r, B_grad`) such that every weak solution `u`
of `-div(truncAreaGrad M (∇ u)) = 0` on `B(x₀, r)` in `ℝ^{n+1}` with
`‖∇ u‖_{L²(B(x₀, r))} ≤ B_grad` admits a `C²` representative `g` on `B(x₀, r / 2)` whose Hessian
`fderiv ℝ (fderiv ℝ g)` is bounded by `C_hess` and `α`-Hölder with constant `K_hess` on all of
`B(x₀, r / 2)` (and in particular on `closedBall x₀ (r / 4)`). -/
theorem exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol
    {n : ℕ} (M r B_grad : ℝ) (hr : 0 < r) (hB : 0 ≤ B_grad) :
    ∃ (α : ℝ≥0) (C_hess : ℝ) (K_hess : ℝ≥0), 0 < α ∧ α < 1 ∧ 0 ≤ C_hess ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
        (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2),
        IsTruncAreaWeakSol M u →
        ‖W1p.gradient u‖ ≤ B_grad →
        ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
          ContDiffOn ℝ 2 g (ball x₀ (r / 2)) ∧
          (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[volume.restrict (ball x₀ (r / 2))] g ∧
          (∀ x ∈ ball x₀ (r / 2), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C_hess) ∧
          HolderOnWith K_hess α (fderiv ℝ (fderiv ℝ g)) (ball x₀ (r / 2)) := by
  let lam : ℝ := truncEllipticityConst M
  have hlam_pos : 0 < lam := truncEllipticityConst_pos M
  obtain ⟨C_H2_raw, hC_H2_raw_pos, hH2⟩ :=
    exists_partial_w1p_and_linearized_pde_on_ball (n := n + 1)
  let C_H2 : ℝ := 4 * C_H2_raw
  have hC_H2_pos : 0 < C_H2 := by positivity
  obtain ⟨α₀, C_DG, hα₀_pos, hα₀_le, hC_DG_pos, hDG⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative (ι := Fin (n + 1)) (mu := volume) (lam := lam)
      (Lam := 1)
  obtain ⟨L_M, hL_M⟩ := matrixBilinearForm_truncAreaHessMatrix_exists_lipschitzWith (n := n + 1) M
  let α : ℝ≥0 := α₀ / 2
  have hα_pos : 0 < α := half_pos hα₀_pos
  have hα_lt1 : α < 1 := by
    calc α = α₀ / 2 := rfl
      _ ≤ 1 / 2 := by gcongr
      _ < 1 := by norm_num
  have hα_le : α ≤ α₀ := half_le_self (zero_le : (0 : ℝ≥0) ≤ α₀)
  let R_DG : ℝ := r / 16
  have hR_DG_pos : 0 < R_DG := by positivity
  let K_DG_max : ℝ≥0 :=
    (C_DG * R_DG ^ (-(α₀ : ℝ)) *
      (R_DG ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * B_grad)).toNNReal
  let K_1 : ℝ≥0 := K_DG_max * (5 * r / 4).toNNReal ^ ((α₀ : ℝ) - (α : ℝ))
  let K_a : ℝ≥0 := L_M * (((n + 1 : ℕ) : ℝ≥0) * K_1)
  let M_sch : ℝ := (K_a : ℝ) * R_DG ^ (α : ℝ)
  obtain ⟨C_Sch, hC_Sch_nonneg, hSch⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα_pos hα_lt1 (lam := lam) (Lam := 1) (M := M_sch)
  let B_wgrad : ℝ := C_H2 / (lam * r) * B_grad
  have hB_wgrad_nonneg : 0 ≤ B_wgrad := by positivity
  let K_H : ℝ≥0 :=
    (C_Sch * ((0 : ℝ≥0) + R_DG ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * B_wgrad)).toNNReal
  let C_H : ℝ := (K_H : ℝ) * (2 * (r / 2)) ^ (α : ℝ) +
    (√(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2))))⁻¹ * B_wgrad
  have hC_H_nonneg : 0 ≤ C_H := by positivity
  refine ⟨α, ((n : ℝ) + 1) * C_H, ((n + 1 : ℕ) : ℝ≥0) * K_H, hα_pos, hα_lt1, by positivity, ?_⟩
  intro x₀ u hu hgrad_le
  let Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  have hB1O : B₁ ≤ Omega := ball_subset_ball (by linarith)
  have hw_ex (k : Fin (n + 1)) :=
    hH2 M x₀ (by positivity : 0 < 3 * r / 4) (by linarith : 3 * r / 4 < r) u hu k
  choose w hw_val hw_line hw_gnorm hw_pde using hw_ex
  have hw_gnorm_B (k : Fin (n + 1)) : ‖W1p.gradient (w k)‖ ≤ B_wgrad := by
    have heq :
        C_H2_raw / (truncEllipticityConst M * (r - 3 * r / 4)) = C_H2 / (lam * r) := by
      have hlam_eq : truncEllipticityConst M = lam := rfl
      have hC_eq : C_H2 = 4 * C_H2_raw := rfl
      have hr4 : 0 < r - 3 * r / 4 := by linarith
      rw [hlam_eq, hC_eq, div_eq_div_iff (mul_pos hlam_pos hr4).ne' (mul_pos hlam_pos hr).ne']
      ring
    have h1 := hw_gnorm k
    rw [heq] at h1
    have h2 : C_H2 / (lam * r) * ‖W1p.gradient u‖ ≤ C_H2 / (lam * r) * B_grad :=
      mul_le_mul_of_nonneg_left hgrad_le (by positivity)
    exact h1.trans h2
  have ha_ell : PDE.UniformlyEllipticOn (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) lam 1 :=
    truncAreaHessMatrix_uniformlyEllipticOn
      (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) M (W1p.gradient u : _ → _)
  have ha_meas : AEStronglyMeasurable
      (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x))
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) ↦ truncAreaHessMatrix M p) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (truncAreaHessMatrix_entry_contDiff M i j).continuous
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure (Measure.restrict_mono hB1O le_rfl))
  -- Step 1: De Giorgi Hölder estimate for `P = ∑ p_k • b_k` on `K₂` and `P =ᵐ ∇ u` on `B₁`.
  let P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ ∑ k : Fin (n + 1),
      preciseRepresentative volume (W1p.value (w k)) x •
        EuclideanSpace.basisFun (Fin (n + 1)) ℝ k
  obtain ⟨hP_holder, hP_ae⟩ :=
    deGiorgi_grad_holder_step hr hC_DG_pos.le (fun ha hm hp hr16 hc ↦ hDG ha hm hp hr16 hc)
      hα_le ha_ell ha_meas hw_val hw_pde hgrad_le
  -- Step 2: Schauder estimate for `H_k = preciseRepresentative (∇ w_k)` on `S`.
  let H : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k ↦ preciseRepresentative volume (W1p.gradient (w k) : _ → _)
  obtain ⟨hH_holder, hH_ae, hH_norm⟩ :=
    schauder_hessian_holder_step hr hC_Sch_nonneg rfl rfl rfl hL_M hP_holder hP_ae
      hw_gnorm_B hw_pde (fun he hh hg hm hp hr16 hth ↦ hSch he hh hg hm hp hr16 hth)
  -- Step 3: Assemble the `C²` representative `g` on `B₂` and bound/Hölder-estimate `fderiv² g`.
  exact hessian_bound_and_holder_of_H hr hα_pos hw_line H hH_holder hH_ae hH_norm

end BallRegularity

/-! ### Global `C^{2,α}_loc` representative and uniform `C^{2,α}` a priori bound -/

section GlobalAndAPriori

/-- Every weak solution `u ∈ H¹(Ω)` of `-div(truncAreaGrad M (∇ u)) = 0` on an arbitrary open set
`Ω ⊆ ℝ^{n+1}` admits a global `C²` representative `g` on `Ω` whose Hessian is locally `α`-Hölder.
-/
theorem exists_contDiffOn_two_locally_holder_of_isTruncAreaWeakSol
    {n : ℕ} {M : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume Omega 2} (hu : IsTruncAreaWeakSol M u) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 g Omega ∧
      (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] g ∧
      ∀ x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ∃ r > 0, ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
          ∃ (α K : ℝ≥0), 0 < α ∧ α < 1 ∧
            HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) (ball x₀ r) := by
  have hloc_rep : ∀ x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ U ∈ 𝓝 x₀, ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContDiffOn ℝ 2 g U ∧
        (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict U] g := by
    intro x₀ hx₀
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
    have hBO : B ≤ Omega := hrO
    let uB : W1p volume B 2 := W1p.restrictL hBO u
    have huB : IsTruncAreaWeakSol M uB := hu.restrictL hBO
    obtain ⟨α, C_hess, K_hess, _, _, _, hball⟩ :=
      exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol (n := n) M r ‖W1p.gradient uB‖
        hr (norm_nonneg _)
    obtain ⟨g, hg_cd2, hugB, _, _⟩ := hball x₀ uB huB le_rfl
    have hB2B : ball x₀ (r / 2) ⊆ (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      ball_subset_ball (by linarith)
    have hug :
        (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (ball x₀ (r / 2))]
          g := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB2B (W1p.value_restrictL_ae hBO u),
        hugB] with x h1 h2
      rw [← h1, h2]
    exact ⟨ball x₀ (r / 2), ball_mem_nhds x₀ (half_pos hr), g, hg_cd2, hug⟩
  obtain ⟨g, hg_cd2, hug⟩ := exists_contDiffOn_ae_eq_of_locally hloc_rep
  refine ⟨g, hg_cd2, hug, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  have hBO : B ≤ Omega := hrO
  let uB : W1p volume B 2 := W1p.restrictL hBO u
  have huB : IsTruncAreaWeakSol M uB := hu.restrictL hBO
  obtain ⟨α, _, K_hess, hα_pos, hα_lt1, _, hball⟩ :=
    exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol (n := n) M r ‖W1p.gradient uB‖
      hr (norm_nonneg _)
  obtain ⟨gloc, hgloc_cd2, hugB, _, hgloc_holder⟩ := hball x₀ uB huB le_rfl
  have hB2B : ball x₀ (r / 2) ⊆ (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ball_subset_ball (by linarith)
  have hB2O : ball x₀ (r / 2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hB2B.trans hrO
  have hae_eq : g =ᵐ[volume.restrict (ball x₀ (r / 2))] gloc := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB2O hug,
      ae_restrict_of_ae_restrict_of_subset hB2B (W1p.value_restrictL_ae hBO u), hugB]
      with x h1 h2 h3
    rw [← h1, ← h2, h3]
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have heqOn : EqOn g gloc (ball x₀ (r / 2)) :=
    Measure.eqOn_open_of_ae_eq hae_eq B₂.isOpen (hg_cd2.continuousOn.mono hB2O)
      hgloc_cd2.continuousOn
  have hhess_eq : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ gloc)) (ball x₀ (r / 2)) := by
    intro y hy
    have hev1 : g =ᶠ[𝓝 y] gloc := Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) heqOn
    exact hev1.fderiv.fderiv_eq
  refine ⟨r / 2, half_pos hr, hB2O, α, K_hess, hα_pos, hα_lt1, ?_⟩
  refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
  rw [hhess_eq hx, hhess_eq hy]
  exact hgloc_holder.dist_le hx hy

/-- **Uniform `C^{2,α}` a priori bound for classical `C²` minimal graphs with bounded gradient.**
For any `n`, `M`, and `r > 0`, there exist `α ∈ (0, 1)`, `C_hess ≥ 0`, and `K_hess` (depending only
on `n`, `M`, and `r`) such that every classical `C²` minimal graph `u` on `ball x₀ r` in `ℝ^{n+1}`
with `‖∇ u‖ ≤ M` satisfies `‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C_hess` on `closedBall x₀ (r / 4)` and is
`α`-Hölder with constant `K_hess` on `closedBall x₀ (r / 4)`. -/
theorem exists_hessian_bound_and_holder_of_graphMeanCurvature_eq_zero
    {n : ℕ} (M r : ℝ) (hr : 0 < r) :
    ∃ (α : ℝ≥0) (C_hess : ℝ) (K_hess : ℝ≥0), 0 < α ∧ α < 1 ∧ 0 ≤ C_hess ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        ContDiffOn ℝ 2 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, graphMeanCurvature u x = 0) →
        (∀ x ∈ ball x₀ r, ‖∇ u x‖ ≤ M) →
        (∀ x ∈ closedBall x₀ (r / 4), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C_hess) ∧
        HolderOnWith K_hess α (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ (r / 4)) := by
  let r₁ : ℝ := 7 * r / 8
  have hr₁ : 0 < r₁ := by positivity
  let B_grad : ℝ := √(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₁)) * max M 0
  have hB_grad : 0 ≤ B_grad := by positivity
  obtain ⟨α, C_hess, K_hess, hα_pos, hα_lt1, hC_hess, hball⟩ :=
    exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol (n := n) M r₁ B_grad hr₁ hB_grad
  refine ⟨α, C_hess, K_hess, hα_pos, hα_lt1, hC_hess, ?_⟩
  intro x₀ u hu_cd2 hH hgradM
  let Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  have hV_cl : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (closure_ball_subset_closedBall).trans (closedBall_subset_ball (by dsimp only [r₁]; linarith))
  have hV_cpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall x₀ r₁).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  obtain ⟨uV, huV_val, huV_grad, huV_sol⟩ :=
    isTruncAreaWeakSol_of_graphMeanCurvature_eq_zero (Omega := Omega) (V := V)
      hu_cd2 hH hgradM hV_cpt hV_cl
  have hgrad_bound : ‖W1p.gradient uV‖ ≤ B_grad := by
    have hsq : ‖W1p.gradient uV‖ ^ 2 ≤ B_grad ^ 2 := by
      have h1 := (Lp.memLp (W1p.gradient uV)).norm_toLp_sq
      rw [Lp.toLp_coeFn] at h1
      rw [h1]
      have hle : ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient uV x‖ ^ 2 ≤
          ∫ _ in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), (max M 0) ^ 2 := by
        let _ : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        refine integral_mono_ae (Lp.memLp (W1p.gradient uV)).norm.integrable_sq
          (integrable_const _) ?_
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet, huV_grad] with x hxV hxg
        rw [hxg]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hgradM x (hV_cl (subset_closure hxV))).trans (le_max_left M 0)) 2
      rw [setIntegral_const, smul_eq_mul] at hle
      change ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient uV x‖ ^ 2 ≤
          volume.real (ball x₀ r₁) * (max M 0) ^ 2 at hle
      rw [measureReal_ball_eq_zero_center x₀ r₁] at hle
      have hBsq : B_grad ^ 2 =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₁) * (max M 0) ^ 2 := by
        dsimp only [B_grad]
        rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      linarith
    nlinarith [norm_nonneg (W1p.gradient uV)]
  obtain ⟨g, hg_cd2, hug_ae, hg_bound, hg_holder⟩ := hball x₀ uV huV_sol hgrad_bound
  have hsub2 : ball x₀ (r₁ / 2) ⊆ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ball_subset_ball (by linarith)
  have hsubO : ball x₀ (r₁ / 2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hsub2.trans (subset_closure.trans hV_cl)
  have hae_ug : u =ᵐ[volume.restrict (ball x₀ (r₁ / 2))] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 huV_val, hug_ae] with x h1 h2
    rw [← h1, h2]
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (r₁ / 2), isOpen_ball⟩
  have heqOn : EqOn u g (ball x₀ (r₁ / 2)) :=
    Measure.eqOn_open_of_ae_eq hae_ug B₂.isOpen (hu_cd2.continuousOn.mono hsubO)
      hg_cd2.continuousOn
  have hhess_eq : EqOn (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ g)) (ball x₀ (r₁ / 2)) := by
    intro y hy
    have hev : u =ᶠ[𝓝 y] g := Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) heqOn
    exact hev.fderiv.fderiv_eq
  have hcb_sub : closedBall x₀ (r / 4) ⊆ ball x₀ (r₁ / 2) :=
    closedBall_subset_ball (by dsimp only [r₁]; linarith)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [hhess_eq (hcb_sub hx)]
    exact hg_bound x (hcb_sub hx)
  · refine holderOnWith_of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hhess_eq (hcb_sub hx), hhess_eq (hcb_sub hy)]
    exact hg_holder.dist_le (hcb_sub hx) (hcb_sub hy)

end GlobalAndAPriori

end PaperLib.Geometry.MeanCurvatureBernstein
