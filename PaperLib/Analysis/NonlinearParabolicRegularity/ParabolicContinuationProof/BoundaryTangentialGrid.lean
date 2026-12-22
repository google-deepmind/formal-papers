/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceAbsorption

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Tangential Grid Helpers and Half-Ball PDE Identity

Provides the half-space `{y | 0 ≤ y (lastIdx hn)} × [0, τ]` tangential helpers and lower-grid
PDE identity under standard Lean axioms:

1. **Even-reflection & single-direction jet differentiation helpers**:
   `hsEvenAbs_norm_eq`, `hsEvenAbs_add_single_ne`, `diffQuotSpatial_last_zero`,
   `hasDerivAt_jet4Of_of_single_coordDeriv`.
2. **Tangential masked lower grid and half-ball PDE identity**:
   `tangGridMaskL`, `tangGridMaskL_apply`, `evalTangLowerGrid`, `evalTangLowerGrid_apply`,
   `lowerPDEForcing_tangGridMaskL`, and `tangential_lowerPDEForcing_eq_on_halfBall`.

## Main declarations

All public declarations live in
`PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof`:

* `hsEvenAbs_norm_eq`
* `hsEvenAbs_add_single_ne`
* `diffQuotSpatial_last_zero`
* `hasDerivAt_jet4Of_of_single_coordDeriv`
* `tangGridMaskL`
* `tangGridMaskL_apply`
* `evalTangLowerGrid`
* `evalTangLowerGrid_apply`
* `lowerPDEForcing_tangGridMaskL`
* `tangential_lowerPDEForcing_eq_on_halfBall`
-/

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof

open Filter Function Matrix Metric Set Topology
open TauCeti (ParabolicSpaceTime ParabolicC2HolderSpace)
open TauCeti.PDE (hsEvenAbs hsEvenAbs_apply lastIdx
  BootJet4 jet4Of bootJetOf bootJetOf_apply LowerGrid lowerRestrictL
  lowerShiftCLM lowerShiftVec lowerPDEForcing ΦStep ΦStep_add_two contDiff_ΦStep
  contDiff_lowerPDEForcing timeDeriv_jet_comm_open hasDerivWithinAt_jet4Of_of_timeDerivL_eq
  gradOfCLM gradOfCLM_fderiv hessianMatrix hessianMatrix_apply hessOfCLM hessOfCLM_apply)
open TauCeti.ParabolicSpaceTime
open TauCeti.ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction Interval

variable {n : ℕ}

/-! ### Section 1: Half-space helpers and single-direction jet differentiation -/

section TangentialHelpers

/-- Isometry of the coordinatewise even reflection `hsEvenAbs` on `EuclideanSpace ℝ (Fin n)`. -/
public lemma hsEvenAbs_norm_eq (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖hsEvenAbs hn y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = lastIdx hn
  · simp [hsEvenAbs_apply, hi, sq_abs]
  · simp [hsEvenAbs_apply, hi]

/-- Tangential coordinate shifts `y + h • e_s` (`s ≠ lastIdx hn`) commute with `hsEvenAbs`. -/
public lemma hsEvenAbs_add_single_ne (hn : 0 < n) {s : Fin n} (hs : s ≠ lastIdx hn)
    (y : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    hsEvenAbs hn (y + h • EuclideanSpace.single s 1) =
      hsEvenAbs hn y + h • EuclideanSpace.single s 1 := by
  ext i
  by_cases hi : i = lastIdx hn
  · simp [hsEvenAbs_apply, hi, hs.symm]
  · simp [hsEvenAbs_apply, hi]

/-- Tangential spatial difference quotients preserve homogeneous Dirichlet values on
`{y | y (lastIdx hn) = 0}`. -/
public lemma diffQuotSpatial_last_zero (hn : 0 < n) {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    {s : Fin n} (hs : s ≠ lastIdx hn) (h : ℝ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0) :
    ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ,
      (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)) (slabMk y t) = 0 := by
  intro y hy t
  have hyh : (y + h • (EuclideanSpace.single s 1 : EuclideanSpace ℝ (Fin n))) (lastIdx hn) = 0 := by
    simp [hy, hs.symm]
  simp [translateLIE_apply, slabSpaceMap_slabMk, hw_bdy _ hyh t, hw_bdy _ hy t]

private lemma ftc_val_along_single
    {U_op : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (s : Fin n)
    {w w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw_s : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      w_s (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))
    {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ_ball : ball x δ ⊆ U_op) (t : Icc (0 : ℝ) τ)
    {r : ℝ} (hr : r ∈ ball (0 : ℝ) (δ / 2))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball x (δ / 2)) :
    w (slabMk (z + r • EuclideanSpace.single s 1) t) - w (slabMk z t) =
      ∫ u in (0 : ℝ)..r, w_s (slabMk (z + u • EuclideanSpace.single s 1) t) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hball_mem : ∀ u : ℝ, |u| < δ / 2 → z + u • e_s ∈ U_op := fun u hu ↦ hδ_ball (by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖(z + u • e_s) - x‖ = ‖(z - x) + u • e_s‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖u • e_s‖ := norm_add_le _ _
      _ = ‖z - x‖ + |u| := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      _ < δ / 2 + δ / 2 := add_lt_add hz hu
      _ = δ := add_halves δ)
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hderiv : ∀ u ∈ [[(0 : ℝ), r]],
      HasDerivAt (fun v : ℝ ↦ w (slabMk (z + v • e_s) t))
        (w_s (slabMk (z + u • e_s) t)) u := fun u hu ↦ by
    have hu_bd : |u| < δ / 2 := by
      have hle : |u| ≤ |r| := by
        rcases le_total 0 r with h0r | hr0
        · rw [Set.uIcc_of_le h0r] at hu
          rw [abs_of_nonneg hu.1, abs_of_nonneg h0r]; exact hu.2
        · rw [Set.uIcc_of_ge hr0] at hu
          rw [abs_of_nonpos hu.2, abs_of_nonpos hr0]; linarith [hu.1]
      exact lt_of_le_of_lt hle hr
    have hl : HasDerivAt (fun v : ℝ ↦ z + v • e_s) e_s u := by
      simpa using ((hasDerivAt_id u).smul_const e_s).const_add z
    have hc := (w.hasSpatialFDerivAt t (z + u • e_s)).comp_hasDerivAt u hl
    simp only [Function.comp_def] at hc
    rw [hw_s _ (hball_mem u hu_bd) t]
    exact hc
  have hcont : Continuous (fun u : ℝ ↦ w_s (slabMk (z + u • e_s) t)) :=
    (valueL w_s).continuous.comp (continuous_slabMk.comp ((continuous_const.add
      (continuous_id.smul continuous_const)).prodMk continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hderiv u hu)
    (hcont.intervalIntegrable 0 r)
  simpa only [zero_smul, add_zero] using hint.symm

private lemma ftc_d1_along_single
    {U_op : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (s : Fin n)
    {w w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw_s : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      w_s (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))
    {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_ball : ball x δ ⊆ U_op) (t : Icc (0 : ℝ) τ)
    {r : ℝ} (hr : r ∈ ball (0 : ℝ) (δ / 2))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball x (δ / 4)) :
    spatialFDerivL w (slabMk (z + r • EuclideanSpace.single s 1) t) -
        spatialFDerivL w (slabMk z t) =
      ∫ u in (0 : ℝ)..r, spatialFDerivL w_s (slabMk (z + u • EuclideanSpace.single s 1) t) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hz2 : z ∈ ball x (δ / 2) := ball_subset_ball (by linarith) hz
  have hshift_w : HasFDerivAt (fun z' ↦ w (slabMk (z' + r • e_s) t))
      (spatialFDerivL w (slabMk (z + r • e_s) t)) z := by
    simpa [Function.comp_def] using (w.hasSpatialFDerivAt t (z + r • e_s)).comp z
      ((hasFDerivAt_id z).add_const (r • e_s))
  have hd_lhs : HasFDerivAt (fun z' ↦ w (slabMk (z' + r • e_s) t) - w (slabMk z' t))
      (spatialFDerivL w (slabMk (z + r • e_s) t) - spatialFDerivL w (slabMk z t)) z :=
    hshift_w.sub (w.hasSpatialFDerivAt t z)
  have hfd_ws_shift : ∀ (u : ℝ) z', HasFDerivAt (fun y ↦ w_s (slabMk (y + u • e_s) t))
      (spatialFDerivL w_s (slabMk (z' + u • e_s) t)) z' := fun u z' ↦ by
    simpa [Function.comp_def] using (w_s.hasSpatialFDerivAt t (z' + u • e_s)).comp z'
      ((hasFDerivAt_id z').add_const (u • e_s))
  have hd_rhs_raw := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume)
    (f := fun z' (u : ℝ) ↦ w_s (slabMk (z' + u • e_s) t)) (a := (0 : ℝ)) (b := r)
    (u := ball x (δ / 2)) (isOpen_ball.mem_nhds hz2)
    ((valueL w_s).continuous.comp (continuous_slabMk.comp
      ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
        continuous_const))).continuousOn
    (fun u _ z' _ ↦ (hfd_ws_shift u z').differentiableAt.differentiableWithinAt)
    (by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            fderiv ℝ (fun y ↦ w_s (slabMk (y + p.2 • e_s) t)) p.1) =
          fun p ↦ spatialFDerivL w_s (slabMk (p.1 + p.2 • e_s) t) :=
        funext fun p ↦ (hfd_ws_shift p.2 p.1).fderiv
      rw [heq]
      exact ((spatialFDerivL w_s).continuous.comp (continuous_slabMk.comp
        ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
          continuous_const))).continuousOn)
  have hd_rhs : HasFDerivAt (fun z' ↦ ∫ u in (0 : ℝ)..r, w_s (slabMk (z' + u • e_s) t))
      (∫ u in (0 : ℝ)..r, spatialFDerivL w_s (slabMk (z + u • e_s) t)) z :=
    hd_rhs_raw.congr_fderiv (intervalIntegral.integral_congr fun u _ ↦
      (hfd_ws_shift u z).fderiv)
  have hev_eq : (fun z' ↦ w (slabMk (z' + r • e_s) t) - w (slabMk z' t)) =ᶠ[𝓝 z]
      fun z' ↦ ∫ u in (0 : ℝ)..r, w_s (slabMk (z' + u • e_s) t) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz2) fun z' hz' ↦
      ftc_val_along_single s hw_s hδ_ball t hr hz'
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)

private lemma ftc_d2_along_single
    {U_op : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (s : Fin n)
    {w w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw_s : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      w_s (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))
    {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_ball : ball x δ ⊆ U_op) (t : Icc (0 : ℝ) τ)
    {r : ℝ} (hr : r ∈ ball (0 : ℝ) (δ / 2)) :
    spatialSecondFDerivL w (slabMk (x + r • EuclideanSpace.single s 1) t) -
        spatialSecondFDerivL w (slabMk x t) =
      ∫ u in (0 : ℝ)..r,
        spatialSecondFDerivL w_s (slabMk (x + u • EuclideanSpace.single s 1) t) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hx4 : x ∈ ball x (δ / 4) := mem_ball_self (by positivity)
  have hshift_d1 : HasFDerivAt (fun z' ↦ spatialFDerivL w (slabMk (z' + r • e_s) t))
      (spatialSecondFDerivL w (slabMk (x + r • e_s) t)) x := by
    simpa [Function.comp_def] using (w.hasSpatialSecondFDerivAt t (x + r • e_s)).comp x
      ((hasFDerivAt_id x).add_const (r • e_s))
  have hd_lhs : HasFDerivAt
      (fun z' ↦ spatialFDerivL w (slabMk (z' + r • e_s) t) - spatialFDerivL w (slabMk z' t))
      (spatialSecondFDerivL w (slabMk (x + r • e_s) t) -
        spatialSecondFDerivL w (slabMk x t)) x :=
    hshift_d1.sub (w.hasSpatialSecondFDerivAt t x)
  have hfd_ws2_shift : ∀ (u : ℝ) z', HasFDerivAt
      (fun y ↦ spatialFDerivL w_s (slabMk (y + u • e_s) t))
      (spatialSecondFDerivL w_s (slabMk (z' + u • e_s) t)) z' := fun u z' ↦ by
    simpa [Function.comp_def] using (w_s.hasSpatialSecondFDerivAt t (z' + u • e_s)).comp z'
      ((hasFDerivAt_id z').add_const (u • e_s))
  have hd_rhs_raw := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume)
    (f := fun z' (u : ℝ) ↦ spatialFDerivL w_s (slabMk (z' + u • e_s) t))
    (a := (0 : ℝ)) (b := r) (u := ball x (δ / 4)) (isOpen_ball.mem_nhds hx4)
    ((spatialFDerivL w_s).continuous.comp (continuous_slabMk.comp
      ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
        continuous_const))).continuousOn
    (fun u _ z' _ ↦ (hfd_ws2_shift u z').differentiableAt.differentiableWithinAt)
    (by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            fderiv ℝ (fun y ↦ spatialFDerivL w_s (slabMk (y + p.2 • e_s) t)) p.1) =
          fun p ↦ spatialSecondFDerivL w_s (slabMk (p.1 + p.2 • e_s) t) :=
        funext fun p ↦ (hfd_ws2_shift p.2 p.1).fderiv
      rw [heq]
      exact ((spatialSecondFDerivL w_s).continuous.comp (continuous_slabMk.comp
        ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
          continuous_const))).continuousOn)
  have hd_rhs : HasFDerivAt
      (fun z' ↦ ∫ u in (0 : ℝ)..r, spatialFDerivL w_s (slabMk (z' + u • e_s) t))
      (∫ u in (0 : ℝ)..r, spatialSecondFDerivL w_s (slabMk (x + u • e_s) t)) x :=
    hd_rhs_raw.congr_fderiv (intervalIntegral.integral_congr fun u _ ↦
      (hfd_ws2_shift u x).fderiv)
  have hev_eq : (fun z' ↦
        spatialFDerivL w (slabMk (z' + r • e_s) t) - spatialFDerivL w (slabMk z' t)) =ᶠ[𝓝 x]
      fun z' ↦ ∫ u in (0 : ℝ)..r, spatialFDerivL w_s (slabMk (z' + u • e_s) t) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx4) fun z' hz' ↦
      ftc_d1_along_single s hw_s hδ_pos hδ_ball t hr hz'
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)

/-- Single-direction derivative of `x ↦ jet4Of w x t` along `e_s` on an open set `U_op`,
requiring only `w_s = ∂_{e_s} w` (without assuming transverse coordinate derivatives). -/
public lemma hasDerivAt_jet4Of_of_single_coordDeriv
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op)
    {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ} (s : Fin n)
    {w w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw_s : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      w_s (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_op) (t : Icc (0 : ℝ) τ) :
    HasDerivAt (fun r : ℝ ↦ jet4Of w (x + r • EuclideanSpace.single s 1) t)
      (jet4Of w_s x t) 0 := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hsymm_w : ∀ y u₁ u₂,
      spatialSecondFDerivL w (slabMk y t) u₁ u₂ = spatialSecondFDerivL w (slabMk y t) u₂ u₁ :=
    fun y u₁ u₂ ↦ by
      simpa [w.fderiv_fderiv_eq t y] using
        ((w.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp) u₁ u₂
  have hfd_ws : ∀ y ∈ U_op, ∀ v,
      spatialFDerivL w_s (slabMk y t) v = spatialSecondFDerivL w (slabMk y t) e_s v := by
    intro y hy v
    have hev : (fun z ↦ w_s (slabMk z t)) =ᶠ[𝓝 y] fun z ↦ spatialFDerivL w (slabMk z t) e_s :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hw_s z hz t
    have h1 := w_s.hasSpatialFDerivAt t y
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ e_s).hasFDerivAt.comp y
      (w.hasSpatialSecondFDerivAt t y)).congr_of_eventuallyEq hev
    have h3 : spatialFDerivL w_s (slabMk y t) v = spatialSecondFDerivL w (slabMk y t) v e_s := by
      simpa using DFunLike.congr_fun (h1.unique h2) v
    exact h3.trans (hsymm_w y v e_s)
  have h1 : HasDerivAt (fun r : ℝ ↦ w (slabMk (x + r • e_s) t)) (w_s (slabMk x t)) 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ x + r • e_s) e_s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_s).const_add x
    have hfd := w.hasSpatialFDerivAt t x
    rw [show x = x + (0 : ℝ) • e_s by simp] at hfd
    have hc := hfd.comp_hasDerivAt 0 hl
    simp only [Function.comp_def, zero_smul, add_zero] at hc
    rw [hw_s x hx t]
    exact hc
  have h2 : HasDerivAt (fun r : ℝ ↦ gradient (fun y ↦ w (slabMk y t)) (x + r • e_s))
      (gradient (fun y ↦ w_s (slabMk y t)) x) 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ x + r • e_s) e_s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_s).const_add x
    have hfd_grad : HasFDerivAt (fun y ↦ gradient (fun z ↦ w (slabMk z t)) y)
        (gradOfCLM.comp (spatialSecondFDerivL w (slabMk x t))) x := by
      have heq_g : (fun y ↦ gradient (fun z ↦ w (slabMk z t)) y) =
          fun y ↦ gradOfCLM (spatialFDerivL w (slabMk y t)) := by
        ext y k; rw [← gradOfCLM_fderiv, (w.hasSpatialFDerivAt t y).fderiv]
      rw [heq_g]
      exact gradOfCLM.hasFDerivAt.comp x (w.hasSpatialSecondFDerivAt t x)
    have hrhs : gradOfCLM (spatialSecondFDerivL w (slabMk x t) e_s) =
        gradient (fun y ↦ w_s (slabMk y t)) x := by
      rw [← gradOfCLM_fderiv, (w_s.hasSpatialFDerivAt t x).fderiv]
      congr 1; ext v; exact (hfd_ws x hx v).symm
    rw [show x = x + (0 : ℝ) • e_s by simp] at hfd_grad
    have hc := hfd_grad.comp_hasDerivAt 0 hl
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, zero_smul, add_zero] at hc
    rw [← hrhs]
    exact hc
  have h3 : HasDerivAt (fun r : ℝ ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + r • e_s))
      (hessianMatrix (fun y ↦ w_s (slabMk y t)) x) 0 := by
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU x hx
    have hftc_d2 : ∀ r ∈ ball (0 : ℝ) (δ / 2),
        spatialSecondFDerivL w (slabMk (x + r • e_s) t) - spatialSecondFDerivL w (slabMk x t) =
          ∫ u in (0 : ℝ)..r, spatialSecondFDerivL w_s (slabMk (x + u • e_s) t) := fun r hr ↦
      ftc_d2_along_single s hw_s hδ_pos hδ_ball t hr
    have hcont_d2 : Continuous (fun u : ℝ ↦ spatialSecondFDerivL w_s (slabMk (x + u • e_s) t)) :=
      (spatialSecondFDerivL w_s).continuous.comp (continuous_slabMk.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
    have hpi : ∀ p q : Fin n,
        HasDerivAt (fun r : ℝ ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + r • e_s) p q)
          (hessianMatrix (fun y ↦ w_s (slabMk y t)) x p q) 0 := fun p q ↦ by
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q 1)).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (EuclideanSpace.single p 1))
      have hcont_ev :
          Continuous (fun u : ℝ ↦ ev (spatialSecondFDerivL w_s (slabMk (x + u • e_s) t))) :=
        ev.continuous.comp hcont_d2
      have hd_int := intervalIntegral.integral_hasDerivAt_right
        (hcont_ev.intervalIntegrable 0 0) (hcont_ev.stronglyMeasurableAtFilter _ _)
        hcont_ev.continuousAt
      simp only [zero_smul, add_zero] at hd_int
      have hadd := hd_int.const_add (ev (spatialSecondFDerivL w (slabMk x t)))
      have hev : (fun r : ℝ ↦ ev (spatialSecondFDerivL w (slabMk (x + r • e_s) t))) =ᶠ[𝓝 (0 : ℝ)]
          fun r ↦ ev (spatialSecondFDerivL w (slabMk x t)) +
            ∫ u in (0 : ℝ)..r, ev (spatialSecondFDerivL w_s (slabMk (x + u • e_s) t)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < δ / 2)))
          fun r hr ↦ by
            have hev_sub : ev (spatialSecondFDerivL w (slabMk (x + r • e_s) t)) -
                ev (spatialSecondFDerivL w (slabMk x t)) =
                ∫ u in (0 : ℝ)..r, ev (spatialSecondFDerivL w_s (slabMk (x + u • e_s) t)) := by
              rw [← map_sub, hftc_d2 r hr,
                ev.intervalIntegral_comp_comm (hcont_d2.intervalIntegrable 0 r)]
            exact eq_add_of_sub_eq' hev_sub
      have hd_ev := hadd.congr_of_eventuallyEq hev
      have hfn : (fun r : ℝ ↦ ev (spatialSecondFDerivL w (slabMk (x + r • e_s) t))) =
          fun r ↦ hessianMatrix (fun y ↦ w (slabMk y t)) (x + r • e_s) p q := funext fun r ↦ by
        simp [ev, hessianMatrix_apply, w.fderiv_fderiv_eq]
      have hval : ev (spatialSecondFDerivL w_s (slabMk x t)) =
          hessianMatrix (fun y ↦ w_s (slabMk y t)) x p q := by
        simp [ev, hessianMatrix_apply, w_s.fderiv_fderiv_eq]
      rwa [hfn, hval] at hd_ev
    let ofL : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun p ↦ continuous_pi fun q ↦
          (continuous_apply q).comp (continuous_apply p) }
    exact ofL.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ hpi p q)
  exact h1.prodMk (h2.prodMk h3)

end TangentialHelpers

/-! ### Section 2: Tangential masked lower grid and half-ball PDE identity -/

section TangentialLowerGrid

/-- Continuous linear projection masking all non-tangential multi-indices in `LowerGrid n d k`
to `0` (`∃ r, σ r = lastIdx hn`), leaving purely tangential entries unchanged. -/
@[expose] public def tangGridMaskL (hn : 0 < n) (d k : ℕ) :
    LowerGrid n d k →L[ℝ] LowerGrid n d k :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((LinearMap.toContinuousLinearMap
      ({ toFun := fun g l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then g.2.1 l σ j else 0
         map_add' := fun g₁ g₂ ↦ by
           funext l σ j
           by_cases h : ∀ r : Fin l.val, σ r ≠ lastIdx hn <;> simp [h]
         map_smul' := fun c g ↦ by
           funext l σ j
           by_cases h : ∀ r : Fin l.val, σ r ≠ lastIdx hn <;> simp [h] } :
        LowerGrid n d k →ₗ[ℝ]
          ((l : Fin (d + 1)) → (Fin l.val → Fin n) → Fin k → BootJet4 n))).prod
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun g l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then g.2.2 l σ else 0
           map_add' := fun g₁ g₂ ↦ by
             funext l σ
             by_cases h : ∀ r : Fin l.val, σ r ≠ lastIdx hn <;> simp [h]
           map_smul' := fun c g ↦ by
             funext l σ
             by_cases h : ∀ r : Fin l.val, σ r ≠ lastIdx hn <;> simp [h] } :
          LowerGrid n d k →ₗ[ℝ]
            ((l : Fin d) → (Fin l.val → Fin n) → BootJet4 n)))))

/-- Pointwise evaluation of the tangential mask linear map `tangGridMaskL`. -/
@[simp] public lemma tangGridMaskL_apply (hn : 0 < n) (d k : ℕ) (g : LowerGrid n d k) :
    tangGridMaskL hn d k g =
      (g.1,
        fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then g.2.1 l σ j else 0,
        fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then g.2.2 l σ else 0) := rfl

/-- Evaluates the masked tangential `LowerGrid` of `W` at `(x, t)`. -/
@[expose] public def evalTangLowerGrid (hn : 0 < n) {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) : LowerGrid n d k :=
  tangGridMaskL hn d k (x, fun _l σ j ↦ jet4Of (W (List.ofFn σ) j.val) x t,
    fun _l σ ↦ jet4Of (W (List.ofFn σ) k) x t)

/-- Pointwise evaluation of `evalTangLowerGrid`. -/
@[simp] public lemma evalTangLowerGrid_apply (hn : 0 < n) {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    evalTangLowerGrid hn W d k x t =
      (x,
        fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (List.ofFn σ) j.val) x t else 0,
        fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (List.ofFn σ) k) x t else 0) := rfl

private lemma lowerRestrictL_eq (n d k : ℕ) (g : LowerGrid n (d + 1) k) :
    lowerRestrictL n d k g =
      (g.1, fun l σ j ↦ g.2.1 l.castSucc σ j, fun l σ ↦ g.2.2 l.castSucc σ) := rfl

private lemma lowerShiftCLM_eq (n d k : ℕ) (i : Fin n) (g : LowerGrid n (d + 1) k) :
    lowerShiftCLM n d k i g =
      (0, fun (l : Fin (d + 1)) σ j ↦ g.2.1 l.succ (Fin.cons i σ) j,
        fun (l : Fin d) σ ↦ g.2.2 l.succ (Fin.cons i σ)) := rfl

private lemma lowerShiftVec_eq (n d k : ℕ) (i : Fin n) :
    lowerShiftVec n d k i = (EuclideanSpace.single i 1, 0, 0) := rfl

private lemma lowerPDEForcing_zero_cons_nil
    (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ) (i : Fin n)
    (g : LowerGrid n 1 0) :
    lowerPDEForcing F_ext 0 [i] (by simp) g =
      fderiv ℝ F_ext (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0) (EuclideanSpace.single i 1, 0) := rfl

private lemma lowerPDEForcing_zero_cons_cons
    (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ) (i i' : Fin n)
    (L' : List (Fin n)) (g : LowerGrid n (i :: i' :: L').length 0) :
    lowerPDEForcing F_ext 0 (i :: i' :: L') (by simp) g =
      fderiv ℝ (fderiv ℝ F_ext)
        (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0)
        (EuclideanSpace.single i 1, g.2.2 ⟨1, by simp⟩ (fun _ ↦ i))
        (0, g.2.2 ⟨(i' :: L').length, by simp⟩ (fun r ↦ (i' :: L').get ⟨r.val, r.isLt⟩)) +
      fderiv ℝ (lowerPDEForcing F_ext 0 (i' :: L') (by simp))
        (lowerRestrictL n (i' :: L').length 0 g)
        (lowerShiftVec n (i' :: L').length 0 i + lowerShiftCLM n (i' :: L').length 0 i g) := rfl

private lemma lowerPDEForcing_succ_nil
    (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ) (k' : ℕ)
    (g : LowerGrid n 0 (k' + 1)) :
    lowerPDEForcing F_ext (k' + 1) [] (by simp) g =
      ΦStep F_ext (k' + 1)
        (fun j : Fin (k' + 1) ↦ (if j.val = 0 then g.1 else 0, g.2.1 0 Fin.elim0 j)) := rfl

private lemma lowerPDEForcing_succ_cons
    (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ) (k' : ℕ) (i : Fin n)
    (L' : List (Fin n)) (g : LowerGrid n (i :: L').length (k' + 1)) :
    lowerPDEForcing F_ext (k' + 1) (i :: L') (by simp) g =
      fderiv ℝ (fderiv ℝ F_ext)
        (g.1, g.2.1 0 Fin.elim0 0)
        (EuclideanSpace.single i 1, g.2.1 ⟨1, by simp⟩ (fun _ ↦ i) 0)
        (0, g.2.2 ⟨L'.length, by simp⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩)) +
      fderiv ℝ (lowerPDEForcing F_ext (k' + 1) L' (by simp))
        (lowerRestrictL n L'.length (k' + 1) g)
        (lowerShiftVec n L'.length (k' + 1) i + lowerShiftCLM n L'.length (k' + 1) i g) := rfl

private lemma lowerRestrictL_tangGridMaskL (hn : 0 < n) (d k : ℕ) (g : LowerGrid n (d + 1) k) :
    lowerRestrictL n d k (tangGridMaskL hn (d + 1) k g) =
      tangGridMaskL hn d k (lowerRestrictL n d k g) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> rfl

private lemma lowerShiftVec_tangGridMaskL (hn : 0 < n) (d k : ℕ) (i : Fin n) :
    tangGridMaskL hn d k (lowerShiftVec n d k i) = lowerShiftVec n d k i := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext l σ j; simp [lowerShiftVec_eq]
    · funext l σ; simp [lowerShiftVec_eq]

private lemma lowerShiftCLM_tangGridMaskL (hn : 0 < n) (d k : ℕ) {i : Fin n}
    (hi : i ≠ lastIdx hn) (g : LowerGrid n (d + 1) k) :
    lowerShiftCLM n d k i (tangGridMaskL hn (d + 1) k g) =
      tangGridMaskL hn d k (lowerShiftCLM n d k i g) := by
  have hiff : ∀ {m : ℕ} (σ : Fin m → Fin n),
      (∀ r : Fin (m + 1), (Fin.cons i σ : Fin (m + 1) → Fin n) r ≠ lastIdx hn) ↔
        (∀ r : Fin m, σ r ≠ lastIdx hn) :=
    fun {m} σ ↦ ⟨fun h r ↦ by simpa using h r.succ,
      fun h ↦ Fin.forall_fin_succ.mpr ⟨hi, fun r ↦ h r⟩⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext l σ j
      simp only [lowerShiftCLM_eq, tangGridMaskL_apply, Fin.val_succ, hiff]
    · funext l σ
      simp only [lowerShiftCLM_eq, tangGridMaskL_apply, Fin.val_succ, hiff]

private lemma fderiv_comp_tangGridMaskL (hn : 0 < n) {d k : ℕ}
    {G : LowerGrid n d k → ℝ} (hG_diff : Differentiable ℝ G)
    (hG_mask : ∀ h, G (tangGridMaskL hn d k h) = G h) (h v : LowerGrid n d k) :
    fderiv ℝ G (tangGridMaskL hn d k h) (tangGridMaskL hn d k v) = fderiv ℝ G h v := by
  have hcomp : G ∘ tangGridMaskL hn d k = G := funext hG_mask
  have hfd : HasFDerivAt (G ∘ tangGridMaskL hn d k)
      ((fderiv ℝ G (tangGridMaskL hn d k h)).comp (tangGridMaskL hn d k)) h :=
    (hG_diff (tangGridMaskL hn d k h)).hasFDerivAt.comp h (tangGridMaskL hn d k).hasFDerivAt
  rw [hcomp] at hfd
  simpa using DFunLike.congr_fun (hfd.unique (hG_diff h).hasFDerivAt) v

/-- Invariance of `lowerPDEForcing` on tangential lists `L` under the tangential grid projection
`tangGridMaskL`. -/
public lemma lowerPDEForcing_tangGridMaskL (hn : 0 < n)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF : ContDiff ℝ ∞ F_ext) :
    ∀ (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length),
      (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ g : LowerGrid n L.length k,
        lowerPDEForcing F_ext k L hk (tangGridMaskL hn L.length k g) =
          lowerPDEForcing F_ext k L hk g := by
  intro k L hk hL_tan g
  cases k with
  | zero =>
    induction L with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hk rfl))
    | cons i L' ih =>
      have hi : i ≠ lastIdx hn := hL_tan i (by simp)
      cases L' with
      | nil =>
        simp [lowerPDEForcing_zero_cons_nil, tangGridMaskL_apply]
      | cons i' L'' =>
        have hL'_tan : ∀ q ∈ i' :: L'', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have ih' : ∀ h, lowerPDEForcing F_ext 0 (i' :: L'') (by simp)
            (tangGridMaskL hn (i' :: L'').length 0 h) =
            lowerPDEForcing F_ext 0 (i' :: L'') (by simp) h := fun h ↦ ih hL'_tan (by simp) h
        have hG'_diff : Differentiable ℝ (lowerPDEForcing F_ext 0 (i' :: L'') (by simp)) :=
          (contDiff_lowerPDEForcing hF 0 (i' :: L'') (by simp)).differentiable (by simp)
        rw [lowerPDEForcing_zero_cons_cons, lowerPDEForcing_zero_cons_cons]
        have h0 : (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2 ⟨0, by simp⟩ Fin.elim0 =
            g.2.2 ⟨0, by simp⟩ Fin.elim0 := by
          simp [tangGridMaskL_apply]
        have h1 : (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2 ⟨1, by simp⟩ (fun _ ↦ i) =
            g.2.2 ⟨1, by simp⟩ (fun _ ↦ i) := by
          simp [tangGridMaskL_apply, hi]
        have hL_val : (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2
            ⟨(i' :: L'').length, by simp⟩ (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩) =
            g.2.2 ⟨(i' :: L'').length, by simp⟩ (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩) := by
          simp only [tangGridMaskL_apply]
          rw [ite_eq_left_iff]
          intro h
          exact False.elim (h fun r ↦ hL'_tan _ (List.get_mem _ _))
        change fderiv ℝ (fderiv ℝ F_ext)
            ((tangGridMaskL hn (i :: i' :: L'').length 0 g).1,
              (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2 ⟨0, by simp⟩ Fin.elim0)
            (EuclideanSpace.single i 1,
              (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2 ⟨1, by simp⟩ (fun _ ↦ i))
            (0, (tangGridMaskL hn (i :: i' :: L'').length 0 g).2.2
              ⟨(i' :: L'').length, by simp⟩ (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩)) +
          fderiv ℝ (lowerPDEForcing F_ext 0 (i' :: L'') (by simp))
            (lowerRestrictL n (i' :: L'').length 0 (tangGridMaskL hn (i :: i' :: L'').length 0 g))
            (lowerShiftVec n (i' :: L'').length 0 i +
              lowerShiftCLM n (i' :: L'').length 0 i
                (tangGridMaskL hn (i :: i' :: L'').length 0 g)) =
          fderiv ℝ (fderiv ℝ F_ext)
            (g.1, g.2.2 ⟨0, by simp⟩ Fin.elim0)
            (EuclideanSpace.single i 1, g.2.2 ⟨1, by simp⟩ (fun _ ↦ i))
            (0, g.2.2 ⟨(i' :: L'').length, by simp⟩ (fun r ↦ (i' :: L'').get ⟨r.val, r.isLt⟩)) +
          fderiv ℝ (lowerPDEForcing F_ext 0 (i' :: L'') (by simp))
            (lowerRestrictL n (i' :: L'').length 0 g)
            (lowerShiftVec n (i' :: L'').length 0 i + lowerShiftCLM n (i' :: L'').length 0 i g)
        rw [h0, h1, hL_val]
        congr 1
        let g' : LowerGrid n ((i' :: L'').length + 1) 0 := g
        have h_r : lowerRestrictL n (i' :: L'').length 0
            (tangGridMaskL hn (i :: i' :: L'').length 0 g) =
            tangGridMaskL hn (i' :: L'').length 0 (lowerRestrictL n (i' :: L'').length 0 g) :=
          lowerRestrictL_tangGridMaskL hn (i' :: L'').length 0 g'
        have h_s : lowerShiftCLM n (i' :: L'').length 0 i
            (tangGridMaskL hn (i :: i' :: L'').length 0 g) =
            tangGridMaskL hn (i' :: L'').length 0 (lowerShiftCLM n (i' :: L'').length 0 i g) :=
          lowerShiftCLM_tangGridMaskL hn (i' :: L'').length 0 hi g'
        have h_v : lowerShiftVec n (i' :: L'').length 0 i =
            tangGridMaskL hn (i' :: L'').length 0 (lowerShiftVec n (i' :: L'').length 0 i) :=
          (lowerShiftVec_tangGridMaskL hn (i' :: L'').length 0 i).symm
        conv_lhs => rw [h_r, h_s, h_v, ← map_add]
        exact fderiv_comp_tangGridMaskL hn hG'_diff ih' _ _
  | succ k' =>
    induction L with
    | nil =>
      simp [lowerPDEForcing_succ_nil, tangGridMaskL_apply]
    | cons i L' ih =>
      have hi : i ≠ lastIdx hn := hL_tan i (by simp)
      have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
      have ih' : ∀ h, lowerPDEForcing F_ext (k' + 1) L' (by simp)
          (tangGridMaskL hn L'.length (k' + 1) h) =
          lowerPDEForcing F_ext (k' + 1) L' (by simp) h := fun h ↦ ih hL'_tan (by simp) h
      have hG'_diff : Differentiable ℝ (lowerPDEForcing F_ext (k' + 1) L' (by simp)) :=
        (contDiff_lowerPDEForcing hF (k' + 1) L' (by simp)).differentiable (by simp)
      rw [lowerPDEForcing_succ_cons, lowerPDEForcing_succ_cons]
      have h0 : (tangGridMaskL hn (i :: L').length (k' + 1) g).2.1 0 Fin.elim0 0 =
          g.2.1 0 Fin.elim0 0 := by
        simp [tangGridMaskL_apply]
      have h1 : (tangGridMaskL hn (i :: L').length (k' + 1) g).2.1 ⟨1, by simp⟩ (fun _ ↦ i) 0 =
          g.2.1 ⟨1, by simp⟩ (fun _ ↦ i) 0 := by
        simp [tangGridMaskL_apply, hi]
      have hL_val : (tangGridMaskL hn (i :: L').length (k' + 1) g).2.2
          ⟨L'.length, by simp⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩) =
          g.2.2 ⟨L'.length, by simp⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩) := by
        simp only [tangGridMaskL_apply]
        rw [ite_eq_left_iff]
        intro h
        exact False.elim (h fun r ↦ hL'_tan _ (List.get_mem _ _))
      have hfst : (tangGridMaskL hn (i :: L').length (k' + 1) g).1 = g.1 := rfl
      rw [hfst, h0, h1, hL_val]
      congr 1
      let g' : LowerGrid n (L'.length + 1) (k' + 1) := g
      have h_r : lowerRestrictL n L'.length (k' + 1)
          (tangGridMaskL hn (i :: L').length (k' + 1) g) =
          tangGridMaskL hn L'.length (k' + 1) (lowerRestrictL n L'.length (k' + 1) g) :=
        lowerRestrictL_tangGridMaskL hn L'.length (k' + 1) g'
      have h_s : lowerShiftCLM n L'.length (k' + 1) i
          (tangGridMaskL hn (i :: L').length (k' + 1) g) =
          tangGridMaskL hn L'.length (k' + 1) (lowerShiftCLM n L'.length (k' + 1) i g) :=
        lowerShiftCLM_tangGridMaskL hn L'.length (k' + 1) hi g'
      have h_v : lowerShiftVec n L'.length (k' + 1) i =
          tangGridMaskL hn L'.length (k' + 1) (lowerShiftVec n L'.length (k' + 1) i) :=
        (lowerShiftVec_tangGridMaskL hn L'.length (k' + 1) i).symm
      conv_lhs => rw [h_r, h_s, h_v, ← map_add]
      exact fderiv_comp_tangGridMaskL hn hG'_diff ih' _ _

private lemma tangential_lowerPDEForcing_base_k
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU_op : IsOpen U_op) {τ : ℝ} {hτ : 0 < τ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF : ContDiff ℝ ∞ F_ext)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {N_max : ℕ}
    (hW_dt : ∀ j ≤ N_max, ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] (j + 1) (slabMk x t) = timeDerivL (W [] j) (slabMk x t))
    (hW_base : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] 1 (slabMk x t) = F_ext (bootJetOf (W [] 0) x t)) :
    ∀ k, k ≤ N_max → ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] (k + 1) (slabMk x t) =
        if k = 0 then F_ext (bootJetOf (W [] 0) x t)
        else fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W [] k) x t) +
          ΦStep F_ext k (fun j : Fin k ↦
            (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t)) := by
  intro k hk x hx t
  induction k generalizing t with
  | zero => simpa using hW_base x hx t
  | succ k' ih =>
    have hpr : projIcc 0 τ hτ.le t.val = t := projIcc_of_mem hτ.le t.property
    rcases k' with _ | k''
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hd_lhs : HasDerivWithinAt (fun s : ℝ ↦
          W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          (W [] 2 (slabMk x t)) (Icc 0 τ) t.val := by
        have := (timeDeriv_jet_comm_open hU_op
          (fun x' hx' t' ↦ hW_dt 1 hk x' hx' t') x hx t).1
        simpa [timeExtension_def] using this
      have hd_jet0 : HasDerivWithinAt (fun s : ℝ ↦
          bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
          (0, jet4Of (W [] 1) x t) (Icc 0 τ) t.val :=
        (hasDerivWithinAt_const t.val (Icc 0 τ) x).prodMk
          (hasDerivWithinAt_jet4Of_of_timeDerivL_eq hU_op
            (fun x' hx' t' ↦ hW_dt 0 (Nat.zero_le _) x' hx' t') hx t)
      have hd_rhs := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t.val
        hd_jet0)
      have heq_on : EqOn (fun s ↦ W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          (fun s ↦ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s)))
          (Icc 0 τ) := fun s _ ↦ hW_base x hx (projIcc 0 τ hτ.le s)
      have hd_rhs' : HasDerivWithinAt (fun s ↦ W [] 1 (slabMk x (projIcc 0 τ hτ.le s)))
          ((fderiv ℝ F_ext (bootJetOf (W [] 0) x t)) (0, jet4Of (W [] 1) x t))
          (Icc 0 τ) t.val :=
        (hd_rhs.congr heq_on (heq_on t.property)).congr_deriv (by rw [hpr]; rfl)
      simpa using (uniqueDiffOn_Icc hτ _ t.property).eq_deriv (Icc 0 τ) hd_lhs hd_rhs'
    · have ih' := ih (by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
      have hd_lhs : HasDerivWithinAt (fun s : ℝ ↦
          W [] (k'' + 2) (slabMk x (projIcc 0 τ hτ.le s)))
          (W [] (k'' + 3) (slabMk x t)) (Icc 0 τ) t.val := by
        have := (timeDeriv_jet_comm_open hU_op
          (fun x' hx' t' ↦ hW_dt (k'' + 2) hk x' hx' t') x hx t).1
        simpa [timeExtension_def] using this
      have hd_jet : ∀ j ≤ k'' + 1, HasDerivWithinAt (fun s : ℝ ↦
          ((if j = 0 then x else 0,
            jet4Of (W [] j) x (projIcc 0 τ hτ.le s)) : EuclideanSpace ℝ (Fin n) × BootJet4 n))
          (0, jet4Of (W [] (j + 1)) x t) (Icc 0 τ) t.val := fun j hj ↦
        (hasDerivWithinAt_const t.val (Icc 0 τ) (if j = 0 then x else 0)).prodMk
          (hasDerivWithinAt_jet4Of_of_timeDerivL_eq hU_op
            (fun x' hx' t' ↦ hW_dt j (by omega) x' hx' t') hx t)
      have hfd1_d : HasDerivWithinAt (fun s : ℝ ↦
          fderiv ℝ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s)))
          (fderiv ℝ (fderiv ℝ F_ext) (bootJetOf (W [] 0) x t) (0, jet4Of (W [] 1) x t))
          (Icc 0 τ) t.val := by
        have h1 := (((hF.fderiv_right (m := ∞) le_rfl).differentiable
          (by decide) _).hasFDerivAt).comp_hasDerivWithinAt t.val (hd_jet 0 (Nat.zero_le _))
        exact h1.congr_deriv (by rw [bootJetOf_apply, hpr]; rfl)
      have hterm1 : HasDerivWithinAt
          (fun s : ℝ ↦
            fderiv ℝ F_ext (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
              (0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)))
          (fderiv ℝ (fderiv ℝ F_ext) (bootJetOf (W [] 0) x t) (0, jet4Of (W [] 1) x t)
              (0, jet4Of (W [] (k'' + 1)) x t) +
            fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W [] (k'' + 2)) x t))
          (Icc 0 τ) t.val := by
        have hif0 : (if k'' + 1 = 0 then x else (0 : EuclideanSpace ℝ (Fin n))) = 0 :=
          ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero k'')
        have hd_jet_k : HasDerivWithinAt (fun s : ℝ ↦
            ((0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)) :
              EuclideanSpace ℝ (Fin n) × BootJet4 n))
            (0, jet4Of (W [] (k'' + 2)) x t) (Icc 0 τ) t.val := by
          simpa only [hif0] using hd_jet (k'' + 1) (le_refl _)
        exact (hfd1_d.clm_apply hd_jet_k).congr_deriv (by simp only [hpr]; rfl)
      have hterm2 : HasDerivWithinAt
          (fun s : ℝ ↦ ΦStep F_ext (k'' + 1) (fun j : Fin (k'' + 1) ↦
            ((if j.val = 0 then x else 0,
              jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
              EuclideanSpace ℝ (Fin n) × BootJet4 n)))
          (fderiv ℝ (ΦStep F_ext (k'' + 1))
            (fun j : Fin (k'' + 1) ↦ (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t))
            (fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t)))
          (Icc 0 τ) t.val := by
        have hpi : HasDerivWithinAt
            (fun s : ℝ ↦ fun j : Fin (k'' + 1) ↦
              ((if j.val = 0 then x else 0,
                jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
                EuclideanSpace ℝ (Fin n) × BootJet4 n))
            (fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t))
            (Icc 0 τ) t.val :=
          hasDerivWithinAt_pi.mpr fun j : Fin (k'' + 1) ↦ hd_jet j.val (by omega)
        exact (((contDiff_ΦStep hF (k'' + 1)).differentiable (by decide) _).hasFDerivAt
          |>.comp_hasDerivWithinAt t.val hpi).congr_deriv (by simp only [hpr]; rfl)
      have heq_on : EqOn (fun s ↦
          W [] (k'' + 2) (slabMk x (projIcc 0 τ hτ.le s)))
          (fun s ↦ fderiv ℝ F_ext
              (bootJetOf (W [] 0) x (projIcc 0 τ hτ.le s))
              (0, jet4Of (W [] (k'' + 1)) x (projIcc 0 τ hτ.le s)) +
            ΦStep F_ext (k'' + 1) (fun j : Fin (k'' + 1) ↦
              ((if j.val = 0 then x else 0,
                jet4Of (W [] j.val) x (projIcc 0 τ hτ.le s)) :
                EuclideanSpace ℝ (Fin n) × BootJet4 n)))
          (Icc 0 τ) := fun s _ ↦ by
        simpa [bootJetOf_apply, Nat.add_assoc] using ih' (projIcc 0 τ hτ.le s)
      have hsum := (hterm1.add hterm2).congr heq_on (heq_on t.property)
      have heq_val := (uniqueDiffOn_Icc hτ _ t.property).eq_deriv (Icc 0 τ) hd_lhs hsum
      rw [heq_val, ΦStep_add_two]
      have h_rhs0 : (if (0 : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (0 : Fin (k'' + 2)).val) x t) = bootJetOf (W [] 0) x t := rfl
      have h_rhs1 : (if (⟨1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (⟨1, by omega⟩ : Fin (k'' + 2)).val) x t) =
          (0, jet4Of (W [] 1) x t) := rfl
      have h_rhsk : (if (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
          jet4Of (W [] (⟨k'' + 1, by omega⟩ : Fin (k'' + 2)).val) x t) =
          (0, jet4Of (W [] (k'' + 1)) x t) :=
        Prod.ext (by simp) rfl
      have h_lam0 : (fun j : Fin (k'' + 1) ↦
          (if (⟨j.val, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
            jet4Of (W [] (⟨j.val, by omega⟩ : Fin (k'' + 2)).val) x t)) =
          fun j : Fin (k'' + 1) ↦ (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t) := rfl
      have h_lam1 : (fun j : Fin (k'' + 1) ↦
          (if (⟨j.val + 1, by omega⟩ : Fin (k'' + 2)).val = 0 then x else 0,
            jet4Of (W [] (⟨j.val + 1, by omega⟩ : Fin (k'' + 2)).val) x t)) =
          fun j : Fin (k'' + 1) ↦ (0, jet4Of (W [] (j.val + 1)) x t) :=
        funext fun j ↦ Prod.ext (by simp) rfl
      rw [h_rhs0, h_rhs1, h_rhsk, h_lam0, h_lam1, show k'' + 1 + 1 = k'' + 2 from rfl]
      simp only [add_assoc]
      exact add_left_comm _ _ _

private lemma hasFDerivAt_evalTangLowerGrid (hn : 0 < n)
    {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU_op : IsOpen U_op)
    {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M K : ℕ}
    (hW_dx : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length < M → ∀ j, L.length + j ≤ M + K →
      ∀ p : Fin n, p ≠ lastIdx hn → ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W (p :: L) j (slabMk x t) =
          spatialFDerivL (W L j) (slabMk x t) (EuclideanSpace.single p 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_op) (t : Icc (0 : ℝ) τ)
    {d' k' : ℕ} (hdM : d' < M) (hk' : k' ≤ K) {i : Fin n} (hi : i ≠ lastIdx hn) :
    HasFDerivAt (fun s : ℝ ↦ evalTangLowerGrid hn W d' k' (x + s • EuclideanSpace.single i 1) t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lowerShiftVec n d' k' i + lowerShiftCLM n d' k' i
        (evalTangLowerGrid hn W (d' + 1) k' x t))) 0 := by
  have hx_d : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hA_d : HasDerivAt (fun s : ℝ ↦ fun (l : Fin (d' + 1)) (σ : Fin l.val → Fin n)
        (j : Fin k') ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (List.ofFn σ) j.val) (x + s • EuclideanSpace.single i 1) t else 0)
      (fun l σ j ↦
        if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (i :: List.ofFn σ) j.val) x t else 0) 0 := by
    refine hasDerivAt_pi.mpr fun (l : Fin (d' + 1)) ↦
      hasDerivAt_pi.mpr fun (σ : Fin l.val → Fin n) ↦
      hasDerivAt_pi.mpr fun (j : Fin k') ↦ ?_
    by_cases hσ : ∀ r : Fin l.val, σ r ≠ lastIdx hn
    · simp_rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hσ))]
      have htan_σ : ∀ q ∈ List.ofFn σ, q ≠ lastIdx hn := fun q hq ↦ by
        rw [List.mem_ofFn] at hq
        obtain ⟨r, rfl⟩ := hq
        exact hσ r
      exact hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
        (fun x' hx' t' ↦ hW_dx (List.ofFn σ) htan_σ (by simp; omega) j.val (by simp; omega)
          i hi x' hx' t')
        hx t
    · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
      exact hasDerivAt_const 0 (0 : BootJet4 n)
  have hB_d : HasDerivAt (fun s : ℝ ↦ fun (l : Fin d') (σ : Fin l.val → Fin n) ↦
        if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (List.ofFn σ) k') (x + s • EuclideanSpace.single i 1) t else 0)
      (fun l σ ↦
        if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          jet4Of (W (i :: List.ofFn σ) k') x t else 0) 0 := by
    refine hasDerivAt_pi.mpr fun (l : Fin d') ↦
      hasDerivAt_pi.mpr fun (σ : Fin l.val → Fin n) ↦ ?_
    by_cases hσ : ∀ r : Fin l.val, σ r ≠ lastIdx hn
    · simp_rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hσ))]
      have htan_σ : ∀ q ∈ List.ofFn σ, q ≠ lastIdx hn := fun q hq ↦ by
        rw [List.mem_ofFn] at hq
        obtain ⟨r, rfl⟩ := hq
        exact hσ r
      exact hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
        (fun x' hx' t' ↦ hW_dx (List.ofFn σ) htan_σ (by simp; omega) k' (by simp; omega)
          i hi x' hx' t')
        hx t
    · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
      exact hasDerivAt_const 0 (0 : BootJet4 n)
  have hiff : ∀ {m : ℕ} (σ : Fin m → Fin n),
      (∀ r : Fin (m + 1), (Fin.cons i σ : Fin (m + 1) → Fin n) r ≠ lastIdx hn) ↔
        (∀ r : Fin m, σ r ≠ lastIdx hn) :=
    fun {m} σ ↦ ⟨fun h r ↦ by simpa using h r.succ,
      fun h ↦ Fin.forall_fin_succ.mpr ⟨hi, fun r ↦ h r⟩⟩
  have h_deriv : HasDerivAt
      (fun s : ℝ ↦ evalTangLowerGrid hn W d' k' (x + s • EuclideanSpace.single i 1) t)
      (lowerShiftVec n d' k' i + lowerShiftCLM n d' k' i
        (evalTangLowerGrid hn W (d' + 1) k' x t)) 0 := by
    refine (hx_d.prodMk (hA_d.prodMk hB_d)).congr_deriv ?_
    apply Prod.ext
    · simp [lowerShiftVec_eq, lowerShiftCLM_eq]
    · apply Prod.ext
      · funext l σ j
        simp only [lowerShiftVec_eq, lowerShiftCLM_eq, evalTangLowerGrid_apply, List.ofFn_succ,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.val_succ, hiff]
        split_ifs <;> simp
      · funext l σ
        simp only [lowerShiftVec_eq, lowerShiftCLM_eq, evalTangLowerGrid_apply, List.ofFn_succ,
          Prod.snd_add, Pi.add_apply, Fin.val_succ, hiff]
        split_ifs <;> simp
  exact h_deriv.hasFDerivAt.congr_fderiv (by ext1; simp)

private lemma continuous_jet4Of_slice {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t : Icc (0 : ℝ) τ) :
    Continuous (fun y ↦ jet4Of u y t) := by
  have hsl : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ slabMk y t) :=
    continuous_slabMk.comp (continuous_id.prodMk continuous_const)
  have hc1 : Continuous (fun y ↦ u (slabMk y t)) := (valueL u).continuous.comp hsl
  have hc2 : Continuous (fun y ↦ gradient (fun z ↦ u (slabMk z t)) y) := by
    have heq : (fun y ↦ gradient (fun z ↦ u (slabMk z t)) y) =
        fun y ↦ gradOfCLM (spatialFDerivL u (slabMk y t)) := by
      ext y k; rw [← gradOfCLM_fderiv, (u.hasSpatialFDerivAt t y).fderiv]
    rw [heq]
    exact (gradOfCLM (n := n)).continuous.comp ((spatialFDerivL u).continuous.comp hsl)
  have hc3 : Continuous (fun y ↦ hessianMatrix (fun z ↦ u (slabMk z t)) y) := by
    have heq : (fun y ↦ hessianMatrix (fun z ↦ u (slabMk z t)) y) =
        fun y ↦ hessOfCLM (spatialSecondFDerivL u (slabMk y t)) := by
      ext y i j
      have hfd : fderiv ℝ (fun z ↦ u (slabMk z t)) = fun z ↦ spatialFDerivL u (slabMk z t) :=
        funext fun z ↦ (u.hasSpatialFDerivAt t z).fderiv
      rw [hessianMatrix_apply, hfd, (u.hasSpatialSecondFDerivAt t y).fderiv, hessOfCLM_apply]
    rw [heq]
    exact hessOfCLM.continuous.comp ((spatialSecondFDerivL u).continuous.comp hsl)
  have heq_jet : (fun y ↦ jet4Of u y t) = fun y ↦ (u (slabMk y t),
      gradient (fun z ↦ u (slabMk z t)) y, hessianMatrix (fun z ↦ u (slabMk z t)) y) :=
    funext fun _ ↦ rfl
  rw [heq_jet]
  exact hc1.prodMk (hc2.prodMk hc3)

/-- Tangential recursive space-time PDE identity for `W L (k + 1)` on the half-ball
`ball 0 r ∩ {y | 0 ≤ y (lastIdx hn)}`, requiring `W` only to satisfy coordinate derivatives
along tangential directions `p ≠ lastIdx hn` on tangential lists `L`. -/
public lemma tangential_lowerPDEForcing_eq_on_halfBall (hn : 0 < n)
    {r τ : ℝ} {hτ : 0 < τ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF : ContDiff ℝ ∞ F_ext)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M K : ℕ}
    (hW_dt : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ M → ∀ j, L.length + j ≤ M + K →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ x (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W L (j + 1) (slabMk x t) = timeDerivL (W L j) (slabMk x t))
    (hW_dx : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length < M → ∀ j, L.length + j ≤ M + K →
      ∀ p : Fin n, p ≠ lastIdx hn →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ x (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
          W (p :: L) j (slabMk x t) =
            spatialFDerivL (W L j) (slabMk x t) (EuclideanSpace.single p 1))
    (hW_base : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ x (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, W [] 1 (slabMk x t) = F_ext (bootJetOf (W [] 0) x t)) :
    ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ M → ∀ k ≤ K, ∀ hk : (k = 0 → 0 < L.length),
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ x (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W L (k + 1) (slabMk x t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k x t) := by
  let U_op : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | 0 < y (lastIdx hn)}
  have hU_op : IsOpen U_op :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
  have hbase_k : ∀ k, k ≤ M + K → ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      W [] (k + 1) (slabMk x t) =
        if k = 0 then F_ext (bootJetOf (W [] 0) x t)
        else fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W [] k) x t) +
          ΦStep F_ext k (fun j : Fin k ↦
            (if j.val = 0 then x else 0, jet4Of (W [] j.val) x t)) :=
    tangential_lowerPDEForcing_base_k hU_op hF W
      (fun j hj x hx t ↦ hW_dt [] (by simp) (Nat.zero_le M) j (by simpa using hj) x hx.1 hx.2.le t)
      (fun x hx t ↦ hW_base x hx.1 hx.2.le t)
  have heval_deriv : ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
      ∀ d' k', d' < M → k' ≤ K → ∀ {i : Fin n}, i ≠ lastIdx hn →
      HasFDerivAt (fun s : ℝ ↦ evalTangLowerGrid hn W d' k' (x + s • EuclideanSpace.single i 1) t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (lowerShiftVec n d' k' i + lowerShiftCLM n d' k' i
          (evalTangLowerGrid hn W (d' + 1) k' x t))) 0 :=
    fun x hx t d' k' hdM hk' {i} hi ↦
      hasFDerivAt_evalTangLowerGrid hn hU_op W
        (fun L hL_tan hLM j hj p hp x' hx' t' ↦
          hW_dx L hL_tan hLM j hj p hp x' hx'.1 hx'.2.le t')
        hx t hdM hk' hi
  have hop : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ M → ∀ k ≤ K,
      ∀ hk : k = 0 → 0 < L.length, ∀ x ∈ U_op, ∀ t : Icc (0 : ℝ) τ,
        W L (k + 1) (slabMk x t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k x t) := by
    intro L hL_tan hLM k hkK hk x hx t
    cases k with
    | zero =>
      induction L generalizing x with
      | nil => exact False.elim (Nat.lt_irrefl 0 (hk rfl))
      | cons i L' ih =>
        have hi : i ≠ lastIdx hn := hL_tan i (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        cases L' with
        | nil =>
          have hl : HasDerivAt (fun s : ℝ ↦
              W [] 1 (slabMk (x + s • EuclideanSpace.single i 1) t))
              (W [i] 1 (slabMk x t)) 0 := by
            have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (EuclideanSpace.single i (1 : ℝ))).const_add x
            have hfd := (W [] 1).hasSpatialFDerivAt t x
            rw [show x = x + (0 : ℝ) • EuclideanSpace.single i 1 by simp] at hfd
            have h1 := hfd.comp_hasDerivAt 0 hl0
            simp only [Function.comp_def, zero_smul, add_zero] at h1
            simp only [List.length_cons, List.length_nil] at hLM
            rw [hW_dx [] (by simp) (by simp only [List.length_nil]; omega) 1
              (by simp only [List.length_nil]; omega) i hi x hx.1 hx.2.le t]
            exact h1
          have hr_jet : HasDerivAt (fun s : ℝ ↦
              bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
              (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
            have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (EuclideanSpace.single i (1 : ℝ))).const_add x
            simp only [List.length_cons, List.length_nil] at hLM
            exact hl0.prodMk (hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
              (fun x' hx' t' ↦ hW_dx [] (by simp) (by simp only [List.length_nil]; omega) 0
                (by simp) i hi x' hx'.1 hx'.2.le t')
              hx t)
          have hr := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet)
          have hev : (fun s : ℝ ↦ W [] 1 (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[𝓝 0]
              fun s ↦ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t) := by
            have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
              continuousAt_const.add (continuousAt_id.smul continuousAt_const)
            have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
              simpa using hx
            exact (hl_cont.eventually (hU_op.mem_nhds hmem0)).mono fun s hs ↦
              hW_base _ hs.1 hs.2.le t
          have heq := hl.unique (hr.congr_of_eventuallyEq hev)
          simp only [zero_smul, add_zero] at heq
          rw [heq, show (EuclideanSpace.single i (1 : ℝ), jet4Of (W [i] 0) x t) =
              (0, jet4Of (W [i] 0) x t) + (EuclideanSpace.single i 1, 0) by ext <;> simp, map_add]
          simp only [lowerPDEForcing_zero_cons_nil, evalTangLowerGrid_apply, bootJetOf_apply]
          rfl
        | cons i' L'' =>
          simp only [List.length_cons] at hLM
          let L_tail := i' :: L''
          have hLt_len : L_tail.length = L''.length + 1 := rfl
          have hLt_tan : ∀ q ∈ L_tail, q ≠ lastIdx hn := hL'_tan
          have ih' : ∀ y ∈ U_op, W L_tail 1 (slabMk y t) =
              fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L_tail 0) y t) +
                lowerPDEForcing F_ext 0 L_tail (by simp [L_tail])
                  (evalTangLowerGrid hn W L_tail.length 0 y t) := fun y hy ↦
            ih hLt_tan (by rw [hLt_len]; omega) y hy (by simp)
          have hl : HasDerivAt (fun s : ℝ ↦
              W L_tail 1 (slabMk (x + s • EuclideanSpace.single i 1) t))
              (W (i :: L_tail) 1 (slabMk x t)) 0 := by
            have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (EuclideanSpace.single i (1 : ℝ))).const_add x
            have hfd := (W L_tail 1).hasSpatialFDerivAt t x
            rw [show x = x + (0 : ℝ) • EuclideanSpace.single i 1 by simp] at hfd
            have h1 := hfd.comp_hasDerivAt 0 hl0
            simp only [Function.comp_def, zero_smul, add_zero] at h1
            rw [hW_dx L_tail hLt_tan (by rw [hLt_len]; omega) 1 (by rw [hLt_len]; omega)
              i hi x hx.1 hx.2.le t]
            exact h1
          have hr_jet0 : HasDerivAt (fun s : ℝ ↦
              bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
              (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
            have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (EuclideanSpace.single i (1 : ℝ))).const_add x
            exact hl0.prodMk (hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
              (fun x' hx' t' ↦ hW_dx [] (by simp) (by simp only [List.length_nil]; omega) 0
                (by simp) i hi x' hx'.1 hx'.2.le t')
              hx t)
          have hr_jetL : HasDerivAt (fun s : ℝ ↦
              ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (W L_tail 0)
                (x + s • EuclideanSpace.single i 1) t))
              (0, jet4Of (W (i :: L_tail) 0) x t) 0 :=
            (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk
              (hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
                (fun x' hx' t' ↦ hW_dx L_tail hLt_tan (by rw [hLt_len]; omega) 0
                  (by rw [hLt_len]; omega) i hi x' hx'.1 hx'.2.le t')
                hx t)
          have hfd1_d := ((hF.fderiv_right (m := ∞) (by simp)).differentiable
            (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet0
          have hr1 := hfd1_d.clm_apply hr_jetL
          have hr2 := ((contDiff_lowerPDEForcing hF 0 L_tail (by simp [L_tail])).differentiable
            (by simp) _).hasFDerivAt.comp_hasDerivAt 0
            (heval_deriv x hx t L_tail.length 0 (by rw [hLt_len]; omega) hkK hi).hasDerivAt
          have hev : (fun s : ℝ ↦ W L_tail 1 (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[𝓝 0]
              fun s ↦ fderiv ℝ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
                  (0, jet4Of (W L_tail 0) (x + s • EuclideanSpace.single i 1) t) +
                lowerPDEForcing F_ext 0 L_tail (by simp [L_tail])
                  (evalTangLowerGrid hn W L_tail.length 0
                    (x + s • EuclideanSpace.single i 1) t) := by
            have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
              continuousAt_const.add (continuousAt_id.smul continuousAt_const)
            have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
              simpa using hx
            exact (hl_cont.eventually (hU_op.mem_nhds hmem0)).mono fun s hs ↦ ih' _ hs
          have heq := hl.unique ((hr1.add hr2).congr_of_eventuallyEq hev)
          have h_restr : lowerRestrictL n L_tail.length 0
              (evalTangLowerGrid hn W (L_tail.length + 1) 0 x t) =
              evalTangLowerGrid hn W L_tail.length 0 x t := by
            simp only [lowerRestrictL_eq, evalTangLowerGrid_apply]
            apply Prod.ext
            · rfl
            · apply Prod.ext <;> rfl
          have h_allL : ∀ r : Fin L_tail.length, L_tail.get ⟨r.val, r.isLt⟩ ≠ lastIdx hn := fun r ↦
            hLt_tan _ (List.get_mem _ _)
          have h_all1 : ∀ r : Fin 1, (fun _ : Fin 1 ↦ i) r ≠ lastIdx hn := fun _ ↦ hi
          have h_g0 : (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).1 = x := rfl
          have h_g20 : (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2 ⟨0, by simp⟩
              Fin.elim0 = jet4Of (W [] 0) x t := by
            simp [evalTangLowerGrid_apply]
          have h_g21 : (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2
              ⟨1, by simp [L_tail]⟩ (fun _ ↦ i) = jet4Of (W [i] 0) x t := by
            rw [evalTangLowerGrid_apply]
            dsimp only
            rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h_all1))]
            simp only [List.ofFn_succ, List.ofFn_zero]
          have h_g2L : (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2
              ⟨L_tail.length, by simp⟩ (fun r ↦ L_tail.get ⟨r.val, r.isLt⟩) =
              jet4Of (W L_tail 0) x t := by
            rw [evalTangLowerGrid_apply]
            dsimp only
            rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h_allL)), List.ofFn_get]
          rw [lowerPDEForcing_zero_cons_cons]
          change W (i :: L_tail) 1 (slabMk x t) =
            fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W (i :: L_tail) 0) x t) +
              (fderiv ℝ (fderiv ℝ F_ext)
                ((evalTangLowerGrid hn W (i :: L_tail).length 0 x t).1,
                  (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2 ⟨0, by simp⟩ Fin.elim0)
                (EuclideanSpace.single i 1,
                  (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2 ⟨1, by simp [L_tail]⟩
                    (fun _ ↦ i))
                (0, (evalTangLowerGrid hn W (i :: L_tail).length 0 x t).2.2
                  ⟨L_tail.length, by simp⟩ (fun r ↦ L_tail.get ⟨r.val, r.isLt⟩)) +
                fderiv ℝ (lowerPDEForcing F_ext 0 L_tail (by simp [L_tail]))
                  (lowerRestrictL n L_tail.length 0
                    (evalTangLowerGrid hn W (L_tail.length + 1) 0 x t))
                  (lowerShiftVec n L_tail.length 0 i +
                    lowerShiftCLM n L_tail.length 0 i
                      (evalTangLowerGrid hn W (L_tail.length + 1) 0 x t)))
          rw [h_g0, h_g20, h_g21, h_g2L, h_restr]
          simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.smulRight_apply,
            one_apply_eq_self, one_smul] at heq
          rw [heq, bootJetOf_apply]
          simp only [add_assoc]
          exact add_left_comm _ _ _
    | succ k' =>
      induction L generalizing x with
      | nil =>
        have hb := hbase_k (k' + 1) (by simp only [List.length_nil] at hLM; omega) x hx t
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb
        simpa [lowerPDEForcing_succ_nil, evalTangLowerGrid_apply, bootJetOf_apply] using hb
      | cons i L' ih =>
        have hi : i ≠ lastIdx hn := hL_tan i (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        simp only [List.length_cons] at hLM
        have ih' : ∀ y ∈ U_op, W L' (k' + 2) (slabMk y t) =
            fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L' (k' + 1)) y t) +
              lowerPDEForcing F_ext (k' + 1) L' (by simp)
                (evalTangLowerGrid hn W L'.length (k' + 1) y t) := fun y hy ↦
          ih hL'_tan (by omega) y hy (by simp)
        have hl : HasDerivAt (fun s : ℝ ↦
            W L' (k' + 2) (slabMk (x + s • EuclideanSpace.single i 1) t))
            (W (i :: L') (k' + 2) (slabMk x t)) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          have hfd := (W L' (k' + 2)).hasSpatialFDerivAt t x
          rw [show x = x + (0 : ℝ) • EuclideanSpace.single i 1 by simp] at hfd
          have h1 := hfd.comp_hasDerivAt 0 hl0
          simp only [Function.comp_def, zero_smul, add_zero] at h1
          rw [hW_dx L' hL'_tan (by omega) (k' + 2) (by omega) i hi x hx.1 hx.2.le t]
          exact h1
        have hr_jet0 : HasDerivAt (fun s : ℝ ↦
            bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
            (EuclideanSpace.single i 1, jet4Of (W [i] 0) x t) 0 := by
          have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ))).const_add x
          exact hl0.prodMk (hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
            (fun x' hx' t' ↦ hW_dx [] (by simp) (by simp only [List.length_nil]; omega) 0
              (by simp) i hi x' hx'.1 hx'.2.le t')
            hx t)
        have hr_jetL : HasDerivAt (fun s : ℝ ↦
            ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (W L' (k' + 1))
              (x + s • EuclideanSpace.single i 1) t))
            (0, jet4Of (W (i :: L') (k' + 1)) x t) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk
            (hasDerivAt_jet4Of_of_single_coordDeriv hU_op i
              (fun x' hx' t' ↦ hW_dx L' hL'_tan (by omega) (k' + 1) (by omega) i hi
                x' hx'.1 hx'.2.le t')
              hx t)
        have hfd1_d := ((hF.fderiv_right (m := ∞) (by simp)).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hr_jet0
        have hr1 := hfd1_d.clm_apply hr_jetL
        have hr2 := ((contDiff_lowerPDEForcing hF (k' + 1) L' (by simp)).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (heval_deriv x hx t L'.length (k' + 1) (by omega) hkK hi).hasDerivAt
        have hev : (fun s : ℝ ↦ W L' (k' + 2) (slabMk (x + s • EuclideanSpace.single i 1) t)) =ᶠ[
            𝓝 0]
            fun s ↦ fderiv ℝ F_ext (bootJetOf (W [] 0) (x + s • EuclideanSpace.single i 1) t)
                (0, jet4Of (W L' (k' + 1)) (x + s • EuclideanSpace.single i 1) t) +
              lowerPDEForcing F_ext (k' + 1) L' (by simp)
                (evalTangLowerGrid hn W L'.length (k' + 1)
                  (x + s • EuclideanSpace.single i 1) t) := by
          have hl_cont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hmem0 : (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) 0 ∈ U_op := by
            simpa using hx
          exact (hl_cont.eventually (hU_op.mem_nhds hmem0)).mono fun s hs ↦ ih' _ hs
        have heq := hl.unique ((hr1.add hr2).congr_of_eventuallyEq hev)
        have h_restr : lowerRestrictL n L'.length (k' + 1)
            (evalTangLowerGrid hn W (i :: L').length (k' + 1) x t) =
            evalTangLowerGrid hn W L'.length (k' + 1) x t := by
          simp only [lowerRestrictL_eq, evalTangLowerGrid_apply]
          apply Prod.ext
          · rfl
          · apply Prod.ext <;> rfl
        have h_allL : ∀ r : Fin L'.length, L'.get ⟨r.val, r.isLt⟩ ≠ lastIdx hn := fun r ↦
          hL'_tan _ (List.get_mem _ _)
        have h_all1 : ∀ r : Fin 1, (fun _ : Fin 1 ↦ i) r ≠ lastIdx hn := fun _ ↦ hi
        have h_g0 : (evalTangLowerGrid hn W (i :: L').length (k' + 1) x t).1 = x := rfl
        have h_g10 : (evalTangLowerGrid hn W (i :: L').length (k' + 1) x t).2.1 0 Fin.elim0 0 =
            jet4Of (W [] 0) x t := by
          simp [evalTangLowerGrid_apply]
        have h_g11 : (evalTangLowerGrid hn W (i :: L').length (k' + 1) x t).2.1
            ⟨1, by simp⟩ (fun _ ↦ i) 0 = jet4Of (W [i] 0) x t := by
          rw [evalTangLowerGrid_apply]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h_all1))]
          simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero]
        have h_g2L : (evalTangLowerGrid hn W (i :: L').length (k' + 1) x t).2.2
            ⟨L'.length, by simp⟩ (fun r ↦ L'.get ⟨r.val, r.isLt⟩) =
            jet4Of (W L' (k' + 1)) x t := by
          rw [evalTangLowerGrid_apply]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h_allL)), List.ofFn_get]
        rw [lowerPDEForcing_succ_cons, h_g0, h_g10, h_g11, h_g2L, h_restr]
        simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, one_smul] at heq
        rw [heq, bootJetOf_apply]
        simp only [add_assoc]
        exact add_left_comm _ _ _
  intro L hL_tan hLM k hkK hk x hx_ball hx_last t
  have hcont_jet4 : ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
      Continuous (fun y ↦ jet4Of u y t) := fun u ↦ continuous_jet4Of_slice u t
  have hcont_boot : Continuous (fun y ↦ bootJetOf (W [] 0) y t) :=
    continuous_id.prodMk (hcont_jet4 (W [] 0))
  have hcont_grid : Continuous (fun y ↦ evalTangLowerGrid hn W L.length k y t) :=
    (tangGridMaskL hn L.length k).continuous.comp
      (continuous_id.prodMk
        ((continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_pi fun _ ↦ hcont_jet4 _).prodMk
          (continuous_pi fun _ ↦ continuous_pi fun _ ↦ hcont_jet4 _)))
  have hcont_L : Continuous (fun y ↦ W L (k + 1) (slabMk y t)) :=
    (valueL (W L (k + 1))).continuous.comp
      (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
  have hcont_R : Continuous (fun y ↦
      fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L k) y t) +
        lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k y t)) :=
    (((hF.fderiv_right (m := ∞) (by simp)).continuous.comp hcont_boot).clm_apply
      (continuous_const.prodMk (hcont_jet4 (W L k)))).add
      ((contDiff_lowerPDEForcing hF k L hk).continuous.comp hcont_grid)
  have hx_dist : ‖x‖ < r := by simpa [mem_ball, dist_zero_right] using hx_ball
  let δ : ℝ := r - ‖x‖
  have hδ : 0 < δ := sub_pos.mpr hx_dist
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  have he_last_norm : ‖e_last‖ = 1 := by simp [e_last]
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x + (δ / ((m : ℝ) + 2)) • e_last
  have hseq_mem : ∀ m : ℕ, seq m ∈ U_op := fun m ↦ by
    have hm_pos : (0 : ℝ) < δ / ((m : ℝ) + 2) := by positivity
    have hm_lt : δ / ((m : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [show (0 : ℝ) ≤ m by positivity])
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      calc ‖seq m‖ ≤ ‖x‖ + ‖(δ / ((m : ℝ) + 2)) • e_last‖ := norm_add_le _ _
        _ = ‖x‖ + δ / ((m : ℝ) + 2) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos, he_last_norm, mul_one]
        _ < ‖x‖ + δ := by linarith
        _ = r := by dsimp only [δ]; ring
    · simp only [Set.mem_ofPred_eq, seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_last,
        PiLp.single_apply, ↓reduceIte, mul_one]
      linarith
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    have h0 : Tendsto (fun m : ℕ ↦ δ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add (h0.smul_const e_last)
  have hL_lim := (hcont_L.continuousAt (x := x)).tendsto.comp hseq_lim
  have hR_lim := (hcont_R.continuousAt (x := x)).tendsto.comp hseq_lim
  refine tendsto_nhds_unique hL_lim (hR_lim.congr' (Eventually.of_forall fun m ↦ ?_))
  exact (hop L hL_tan hLM k hkK hk (seq m) (hseq_mem m) t).symm

end TangentialLowerGrid

end PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof

end
