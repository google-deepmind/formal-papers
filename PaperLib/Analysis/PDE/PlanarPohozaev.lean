/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.Harnack.Planar
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Planar Annulus Pohozaev Identities and Disk Green Oscillation Bounds

Develops two-dimensional elliptic PDE Pohozaev identities on closed annuli and uniform oscillation
bounds for planar disk Green potentials and harmonic functions:

1. **Annulus, radial derivative, and Pohozaev boundary integrand**: `TauCeti.PDE.closedAnnulus`,
   `TauCeti.PDE.centeredRadialDeriv`, and `TauCeti.PDE.pohozaevBdryIntegrand`, with `@[simp]`,
   `_def`,
   symmetry, and measurability/compactness APIs.
2. **Bilinear and exponential annulus identities**:
   `TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_add` (via Stokes' theorem
   `TauCeti.integral_extDeriv_annulus`), its diagonal specialization
   `TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_self`, the exponential radial divergence
   identity `TauCeti.PDE.integral_annulus_exp_mul_radialDeriv`, and the radial-asymptotic boundary
   limit `TauCeti.PDE.tendsto_pohozaevBdryIntegrand_of_radial_asymp`.
3. **Planar disk Green kernel and harmonic oscillation bounds**:
   `TauCeti.PDE.norm_sub_le_norm_one_sub_conj_mul`,
   `TauCeti.PDE.abs_planarGreenKernel_sub_le_of_dist`,
   `TauCeti.PDE.abs_integral_planarGreenKernel_sub_le`, and
   `TauCeti.PDE.abs_harmonicContOnCl_sub_le_osc`.
4. **Non-vacuity witnesses**: explicit evaluation of the Pohozaev identity for `z ↦ ‖z‖ ^ 2` on
   an annulus and oscillation witness `z ↦ z.re` on the unit disk.

## Main declarations

* `TauCeti.PDE.closedAnnulus`, `TauCeti.PDE.closedAnnulus_def`, `TauCeti.PDE.mem_closedAnnulus_iff`,
  `TauCeti.PDE.measurableSet_closedAnnulus`.
* `TauCeti.PDE.centeredRadialDeriv`, `TauCeti.PDE.centeredRadialDeriv_def`,
  `TauCeti.PDE.centeredRadialDeriv_const`,
  `TauCeti.PDE.centeredRadialDeriv_add`, `TauCeti.PDE.centeredRadialDeriv_smul`.
* `TauCeti.PDE.pohozaevBdryIntegrand`, `TauCeti.PDE.pohozaevBdryIntegrand_def`,
  `TauCeti.PDE.pohozaevBdryIntegrand_comm`.
* `TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_add`,
  `TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_self`,
  `TauCeti.PDE.integral_annulus_exp_mul_radialDeriv`,
  `TauCeti.PDE.tendsto_pohozaevBdryIntegrand_of_radial_asymp`.
* `TauCeti.PDE.norm_sub_le_norm_one_sub_conj_mul`,
  `TauCeti.PDE.abs_planarGreenKernel_sub_le_of_dist`,
  `TauCeti.PDE.abs_integral_planarGreenKernel_sub_le`,
  `TauCeti.PDE.abs_harmonicContOnCl_sub_le_osc`,
  `TauCeti.PDE.abs_green_log_harmonic_sub_le`.
* `TauCeti.PDE.pohozaevBdryIntegrand_normSq`,
  `TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_normSq`,
  `TauCeti.PDE.harmonicContOnCl_re_unitBall`, `TauCeti.PDE.abs_re_sub_le_two_of_mem_unitBall`,
  `TauCeti.PDE.liouvilleHalf_contDiff_integrable_lap`,
  `TauCeti.PDE.liouvilleHalf_rescaled_add_two_mul_log_le_zero`.

## References

* Leilei Cui, Zhaohu Nie, Wen Yang, *Affine Toda system of $\mathbf{A}$ and $\mathbf{C}^t$ type:
  compactness and affine Weyl group*, arXiv:2305.01221 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Real

/-! ### 1. Annulus, Radial Derivative, and Pohozaev Boundary Integrand -/

/-- The closed annulus `{z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}` centered at `z₀`. -/
def closedAnnulus (z₀ : ℂ) (a b : ℝ) : Set ℂ := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}

/-- Defining formula for `TauCeti.PDE.closedAnnulus`. -/
theorem closedAnnulus_def (z₀ : ℂ) (a b : ℝ) :
    closedAnnulus z₀ a b = {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := rfl

@[simp] theorem mem_closedAnnulus_iff {z₀ z : ℂ} {a b : ℝ} :
    z ∈ closedAnnulus z₀ a b ↔ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b := Iff.rfl

/-- A closed annulus is closed in `ℂ`. -/
theorem isClosed_closedAnnulus (z₀ : ℂ) (a b : ℝ) : IsClosed (closedAnnulus z₀ a b) := by
  have hn : Continuous fun z : ℂ ↦ ‖z - z₀‖ := by fun_prop
  exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)

/-- A closed annulus is compact in `ℂ`. -/
theorem isCompact_closedAnnulus (z₀ : ℂ) (a b : ℝ) : IsCompact (closedAnnulus z₀ a b) :=
  (isCompact_closedBall z₀ b).of_isClosed_subset (isClosed_closedAnnulus z₀ a b)
    fun _ hz ↦ mem_closedBall_iff_norm.2 hz.2

/-- A closed annulus is measurable in `ℂ`. -/
theorem measurableSet_closedAnnulus (z₀ : ℂ) (a b : ℝ) : MeasurableSet (closedAnnulus z₀ a b) :=
  (isClosed_closedAnnulus z₀ a b).measurableSet

/-- Centered radial derivative `(z - z₀) · ∇u(z) = Du(z)(z - z₀)` of `u : ℂ → ℝ` about `z₀`. -/
def centeredRadialDeriv (z₀ : ℂ) (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z (z - z₀)

/-- Defining formula for `TauCeti.PDE.centeredRadialDeriv`. -/
theorem centeredRadialDeriv_def (z₀ : ℂ) (u : ℂ → ℝ) (z : ℂ) :
    centeredRadialDeriv z₀ u z = fderiv ℝ u z (z - z₀) := rfl

@[simp] theorem centeredRadialDeriv_const (z₀ : ℂ) (c : ℝ) (z : ℂ) :
    centeredRadialDeriv z₀ (fun _ ↦ c) z = 0 := by
  simp [centeredRadialDeriv]

@[simp] theorem centeredRadialDeriv_add {z₀ : ℂ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    centeredRadialDeriv z₀ (u + v) z = centeredRadialDeriv z₀ u z + centeredRadialDeriv z₀ v z := by
  simp [centeredRadialDeriv, fderiv_add hu hv]

@[simp] theorem centeredRadialDeriv_neg (z₀ : ℂ) (u : ℂ → ℝ) (z : ℂ) :
    centeredRadialDeriv z₀ (-u) z = -centeredRadialDeriv z₀ u z := by
  rw [centeredRadialDeriv, fderiv_neg]; rfl

@[simp] theorem centeredRadialDeriv_sub {z₀ : ℂ} {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    centeredRadialDeriv z₀ (u - v) z = centeredRadialDeriv z₀ u z - centeredRadialDeriv z₀ v z := by
  simp [centeredRadialDeriv, fderiv_sub hu hv]

@[simp] theorem centeredRadialDeriv_smul (z₀ : ℂ) (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    centeredRadialDeriv z₀ (c • u) z = c * centeredRadialDeriv z₀ u z := by
  rw [centeredRadialDeriv, fderiv_const_smul_field]; rfl

/-- The bilinear Pohozaev boundary integrand on the circle of radius `r` centered at `z₀`:
`2 Du(ζ)(r e^{iθ}) Dv(ζ)(r e^{iθ}) - r² (Du(ζ)(1) Dv(ζ)(1) + Du(ζ)(I) Dv(ζ)(I))`,
where `ζ = circleMap z₀ r θ`. -/
def pohozaevBdryIntegrand (z₀ : ℂ) (u v : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  2 * fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ) *
      fderiv ℝ v (circleMap z₀ r θ) (circleMap 0 r θ) -
    r ^ 2 * (fderiv ℝ u (circleMap z₀ r θ) 1 * fderiv ℝ v (circleMap z₀ r θ) 1 +
      fderiv ℝ u (circleMap z₀ r θ) I * fderiv ℝ v (circleMap z₀ r θ) I)

/-- Defining formula for `TauCeti.PDE.pohozaevBdryIntegrand`. -/
theorem pohozaevBdryIntegrand_def (z₀ : ℂ) (u v : ℂ → ℝ) (r θ : ℝ) :
    pohozaevBdryIntegrand z₀ u v r θ =
      2 * fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ) *
          fderiv ℝ v (circleMap z₀ r θ) (circleMap 0 r θ) -
        r ^ 2 * (fderiv ℝ u (circleMap z₀ r θ) 1 * fderiv ℝ v (circleMap z₀ r θ) 1 +
          fderiv ℝ u (circleMap z₀ r θ) I * fderiv ℝ v (circleMap z₀ r θ) I) := rfl

/-- Symmetry of the bilinear Pohozaev boundary integrand in `u` and `v`. -/
theorem pohozaevBdryIntegrand_comm (z₀ : ℂ) (u v : ℂ → ℝ) (r θ : ℝ) :
    pohozaevBdryIntegrand z₀ u v r θ = pohozaevBdryIntegrand z₀ v u r θ := by
  simp only [pohozaevBdryIntegrand_def]; ring

@[simp] theorem pohozaevBdryIntegrand_zero_radius (z₀ : ℂ) (u v : ℂ → ℝ) (θ : ℝ) :
    pohozaevBdryIntegrand z₀ u v 0 θ = 0 := by simp [pohozaevBdryIntegrand]

/-! ### 2. Annulus Pohozaev and Exponential Divergence Identities -/

private noncomputable def planeOneForm (P Q : ℂ → ℝ) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦
  P z • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM -
  Q z • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM

private lemma planeOneForm_apply (P Q : ℂ → ℝ) (z w : ℂ) :
    planeOneForm P Q z (fun _ ↦ w) = P z * w.im - Q z * w.re := by simp [planeOneForm]

private lemma contDiffAt_planeOneForm {P Q : ℂ → ℝ} {z : ℂ}
    (hP : ContDiffAt ℝ 1 P z) (hQ : ContDiffAt ℝ 1 Q z) : ContDiffAt ℝ 1 (planeOneForm P Q) z :=
  (hP.smul contDiffAt_const).sub (hQ.smul contDiffAt_const)

private lemma extDeriv_planeOneForm_apply {P Q : ℂ → ℝ} {z : ℂ}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) :
    extDeriv (planeOneForm P Q) z ![1, I] = fderiv ℝ P z 1 + fderiv ℝ Q z I := by
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt ((hP.smul_const _).sub (hQ.smul_const _)) 1 I]
  have h1 : (fun y ↦ planeOneForm P Q y (fun _ ↦ I)) = P := by ext y; simp [planeOneForm_apply]
  have h2 : (fun y ↦ planeOneForm P Q y (fun _ ↦ (1 : ℂ))) = -Q := by
    ext y; simp [planeOneForm_apply]
  rw [h1, h2, fderiv_neg, neg_apply, sub_neg_eq_add]

private lemma planeOneForm_circleMap (P Q : ℂ → ℝ) (z₀ : ℂ) (r θ : ℝ) :
    planeOneForm P Q (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) =
      (circleMap 0 r θ).re * P (circleMap z₀ r θ) +
        (circleMap 0 r θ).im * Q (circleMap z₀ r θ) := by
  simp only [planeOneForm_apply, mul_im, I_re, mul_zero, I_im, mul_one, mul_re]; ring

private lemma fderiv_apply_sub_center (z₀ : ℂ) (u : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ u z (z - z₀) = (z - z₀).re * fderiv ℝ u z 1 + (z - z₀).im * fderiv ℝ u z I := by
  have hz : z - z₀ = (z - z₀).re • (1 : ℂ) + (z - z₀).im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma circleMap_zero_re_sq_add_im_sq (r θ : ℝ) :
    (circleMap 0 r θ).re ^ 2 + (circleMap 0 r θ).im ^ 2 = r ^ 2 := by
  have h : ‖circleMap 0 r θ‖ ^ 2 = r ^ 2 := by rw [norm_circleMap_zero, sq_abs]
  rw [Complex.sq_norm, normSq_apply] at h; linarith

private lemma contDiffAt_re_sub (z₀ z : ℂ) : ContDiffAt ℝ 1 (fun w : ℂ ↦ (w - z₀).re) z :=
  Complex.reCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)

private lemma contDiffAt_im_sub (z₀ z : ℂ) : ContDiffAt ℝ 1 (fun w : ℂ ↦ (w - z₀).im) z :=
  Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)

private lemma contDiffAt_fderiv_apply {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w v) z :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
    (hu.fderiv_right (m := 1) (by norm_num))

private lemma hasFDerivAt_re_sub (z₀ z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (w - z₀).re) Complex.reCLM z := by
  convert Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const z₀ z))
    using 1 <;> (ext; simp)

private lemma hasFDerivAt_im_sub (z₀ z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (w - z₀).im) Complex.imCLM z := by
  convert Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const z₀ z))
    using 1 <;> (ext; simp)

private lemma hasFDerivAt_fderiv_apply {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    HasFDerivAt (fun w ↦ fderiv ℝ u w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) z)) z := by
  convert ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v z) using 1
  ext w; simp

/-- **Bilinear Pohozaev identity on a closed annulus**: for `C²` functions `u, v` near
`closedAnnulus z₀ a b` (`0 ≤ a ≤ b`),
`∫_A (Δu · (z - z₀)·∇v + Δv · (z - z₀)·∇u) =
  ∫_{-π}^π I(z₀, u, v, b, θ) dθ - ∫_{-π}^π I(z₀, u, v, a, θ) dθ`. -/
theorem integral_annulus_laplacian_mul_radialDeriv_add {z₀ : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u v : ℂ → ℝ} (hu : ∀ z ∈ closedAnnulus z₀ a b, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ closedAnnulus z₀ a b, ContDiffAt ℝ 2 v z) :
    ∫ z in closedAnnulus z₀ a b,
        (Δ u z * centeredRadialDeriv z₀ v z + Δ v z * centeredRadialDeriv z₀ u z) =
      (∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ u v b θ) -
      (∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ u v a θ) := by
  let x : ℂ → ℝ := fun z ↦ (z - z₀).re; let y : ℂ → ℝ := fun z ↦ (z - z₀).im
  let u₁ : ℂ → ℝ := fun z ↦ fderiv ℝ u z 1; let u₂ : ℂ → ℝ := fun z ↦ fderiv ℝ u z I
  let v₁ : ℂ → ℝ := fun z ↦ fderiv ℝ v z 1; let v₂ : ℂ → ℝ := fun z ↦ fderiv ℝ v z I
  let P : ℂ → ℝ := x * (u₁ * v₁ - u₂ * v₂) + y * (u₂ * v₁ + u₁ * v₂)
  let Q : ℂ → ℝ := x * (u₁ * v₂ + u₂ * v₁) + y * (u₂ * v₂ - u₁ * v₁)
  have hstokes := TauCeti.integral_extDeriv_annulus (ω := planeOneForm P Q) z₀ ha hab fun z hz ↦ by
    have hx := contDiffAt_re_sub z₀ z; have hy := contDiffAt_im_sub z₀ z
    have hu₁ := contDiffAt_fderiv_apply (hu z hz) 1; have hu₂ := contDiffAt_fderiv_apply (hu z hz) I
    have hv₁ := contDiffAt_fderiv_apply (hv z hz) 1; have hv₂ := contDiffAt_fderiv_apply (hv z hz) I
    exact contDiffAt_planeOneForm
      ((hx.mul ((hu₁.mul hv₁).sub (hu₂.mul hv₂))).add (hy.mul ((hu₂.mul hv₁).add (hu₁.mul hv₂))))
      ((hx.mul ((hu₁.mul hv₂).add (hu₂.mul hv₁))).add (hy.mul ((hu₂.mul hv₂).sub (hu₁.mul hv₁))))
  have hint_eq : EqOn (fun z ↦ extDeriv (planeOneForm P Q) z ![1, I])
      (fun z ↦ Δ u z * centeredRadialDeriv z₀ v z + Δ v z * centeredRadialDeriv z₀ u z)
      (closedAnnulus z₀ a b) := fun z hz ↦ by
    have huz := hu z hz; have hvz := hv z hz
    have hdu := (huz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdv := (hvz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hu₁ := hasFDerivAt_fderiv_apply huz 1; have hu₂ := hasFDerivAt_fderiv_apply huz I
    have hv₁ := hasFDerivAt_fderiv_apply hvz 1; have hv₂ := hasFDerivAt_fderiv_apply hvz I
    have hP := ((hasFDerivAt_re_sub z₀ z).mul ((hu₁.mul hv₁).sub (hu₂.mul hv₂))).add
      ((hasFDerivAt_im_sub z₀ z).mul ((hu₂.mul hv₁).add (hu₁.mul hv₂)))
    have hQ := ((hasFDerivAt_re_sub z₀ z).mul ((hu₁.mul hv₂).add (hu₂.mul hv₁))).add
      ((hasFDerivAt_im_sub z₀ z).mul ((hu₂.mul hv₂).sub (hu₁.mul hv₁)))
    dsimp only [P, Q, x, y, u₁, u₂, v₁, v₂]
    rw [extDeriv_planeOneForm_apply hP.differentiableAt hQ.differentiableAt, hP.fderiv, hQ.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      one_re, one_im, I_re, I_im, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdu,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdv,
      centeredRadialDeriv_def, centeredRadialDeriv_def, fderiv_apply_sub_center z₀ u z,
      fderiv_apply_sub_center z₀ v z, hu₁.fderiv, hu₂.fderiv, hv₁.fderiv, hv₂.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      (huz.isSymmSndFDerivAt (by norm_num)).eq I 1, (hvz.isSymmSndFDerivAt (by norm_num)).eq I 1]
    ring
  have hbdry : ∀ r θ : ℝ, planeOneForm P Q (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) =
      pohozaevBdryIntegrand z₀ u v r θ := fun r θ ↦ by
    rw [planeOneForm_circleMap, pohozaevBdryIntegrand_def]
    set ζ := circleMap 0 r θ
    have hu_ζ : fderiv ℝ u (circleMap z₀ r θ) ζ =
        ζ.re * u₁ (circleMap z₀ r θ) + ζ.im * u₂ (circleMap z₀ r θ) := by
      simpa only [circleMap_sub_center] using fderiv_apply_sub_center z₀ u (circleMap z₀ r θ)
    have hv_ζ : fderiv ℝ v (circleMap z₀ r θ) ζ =
        ζ.re * v₁ (circleMap z₀ r θ) + ζ.im * v₂ (circleMap z₀ r θ) := by
      simpa only [circleMap_sub_center] using fderiv_apply_sub_center z₀ v (circleMap z₀ r θ)
    simp only [P, Q, x, y, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, circleMap_sub_center]
    rw [hu_ζ, hv_ζ, ← circleMap_zero_re_sq_add_im_sq r θ]; ring
  change (∫ z in closedAnnulus z₀ a b, extDeriv (planeOneForm P Q) z ![1, I]) = _ at hstokes
  rw [setIntegral_congr_fun (measurableSet_closedAnnulus z₀ a b) hint_eq] at hstokes
  simp_rw [hbdry] at hstokes; exact hstokes

/-- **Diagonal Pohozaev identity on a closed annulus**: for `C²` function `u` near
`closedAnnulus z₀ a b` (`0 ≤ a ≤ b`),
`2 ∫_A Δu · (z - z₀)·∇u = ∫_{-π}^π I(z₀, u, u, b, θ) dθ - ∫_{-π}^π I(z₀, u, u, a, θ) dθ`. -/
theorem integral_annulus_laplacian_mul_radialDeriv_self {z₀ : ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {u : ℂ → ℝ} (hu : ∀ z ∈ closedAnnulus z₀ a b, ContDiffAt ℝ 2 u z) :
    2 * ∫ z in closedAnnulus z₀ a b, Δ u z * centeredRadialDeriv z₀ u z =
      (∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ u u b θ) -
      (∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ u u a θ) := by
  have h := integral_annulus_laplacian_mul_radialDeriv_add ha hab hu hu
  have heq : (fun z ↦ Δ u z * centeredRadialDeriv z₀ u z + Δ u z * centeredRadialDeriv z₀ u z) =
      fun z ↦ 2 * (Δ u z * centeredRadialDeriv z₀ u z) := by ext z; ring
  rwa [heq, integral_const_mul] at h

/-- **Exponential radial divergence identity on a closed annulus**: for `C¹` function `u` near
`closedAnnulus z₀ a b` (`0 ≤ a ≤ b`),
`∫_A e^u (z - z₀)·∇u =
  -2 ∫_A e^u + b² ∫_{-π}^π e^{u(z₀ + b e^{iθ})} dθ - a² ∫_{-π}^π e^{u(z₀ + a e^{iθ})} dθ`. -/
theorem integral_annulus_exp_mul_radialDeriv {z₀ : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u : ℂ → ℝ} (hu : ∀ z ∈ closedAnnulus z₀ a b, ContDiffAt ℝ 1 u z) :
    ∫ z in closedAnnulus z₀ a b, Real.exp (u z) * centeredRadialDeriv z₀ u z =
      -2 * (∫ z in closedAnnulus z₀ a b, Real.exp (u z)) +
      b ^ 2 * (∫ θ in -Real.pi..Real.pi, Real.exp (u (circleMap z₀ b θ))) -
      a ^ 2 * (∫ θ in -Real.pi..Real.pi, Real.exp (u (circleMap z₀ a θ))) := by
  let P : ℂ → ℝ := (fun z ↦ Real.exp (u z)) * fun z ↦ (z - z₀).re
  let Q : ℂ → ℝ := (fun z ↦ Real.exp (u z)) * fun z ↦ (z - z₀).im
  have hstokes := TauCeti.integral_extDeriv_annulus (ω := planeOneForm P Q) z₀ ha hab fun z hz ↦
    contDiffAt_planeOneForm
      ((Real.contDiff_exp.contDiffAt.comp z (hu z hz)).mul (contDiffAt_re_sub z₀ z))
      ((Real.contDiff_exp.contDiffAt.comp z (hu z hz)).mul (contDiffAt_im_sub z₀ z))
  have hint_eq : EqOn (fun z ↦ extDeriv (planeOneForm P Q) z ![1, I])
      (fun z ↦ Real.exp (u z) * centeredRadialDeriv z₀ u z + 2 * Real.exp (u z))
      (closedAnnulus z₀ a b) := fun z hz ↦ by
    have hexp : HasFDerivAt (fun w ↦ Real.exp (u w)) (Real.exp (u z) • fderiv ℝ u z) z :=
      (Real.hasDerivAt_exp (u z)).comp_hasFDerivAt z
        ((hu z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hP := hexp.mul (hasFDerivAt_re_sub z₀ z); have hQ := hexp.mul (hasFDerivAt_im_sub z₀ z)
    dsimp only [P, Q]
    rw [extDeriv_planeOneForm_apply hP.differentiableAt hQ.differentiableAt, hP.fderiv, hQ.fderiv]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      one_re, I_im, smul_eq_mul]
    rw [centeredRadialDeriv_def, fderiv_apply_sub_center]; ring
  have hbdry : ∀ r θ : ℝ, planeOneForm P Q (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) =
      r ^ 2 * Real.exp (u (circleMap z₀ r θ)) := fun r θ ↦ by
    rw [planeOneForm_circleMap]
    simp only [P, Q, Pi.mul_apply, circleMap_sub_center]
    linear_combination Real.exp (u (circleMap z₀ r θ)) * circleMap_zero_re_sq_add_im_sq r θ
  have hK := isCompact_closedAnnulus z₀ a b
  have hcont1 : ContinuousOn (fun z ↦ Real.exp (u z) * centeredRadialDeriv z₀ u z)
      (closedAnnulus z₀ a b) := fun z hz ↦ by
    obtain ⟨U, hU, hUc⟩ := contDiffAt_zero.1 ((hu z hz).fderiv_right (m := 0) le_rfl)
    exact ((Real.continuous_exp.continuousAt.comp (hu z hz).continuousAt).mul
      ((hUc.continuousAt hU).clm_apply
        (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hcont2 : ContinuousOn (fun z ↦ 2 * Real.exp (u z)) (closedAnnulus z₀ a b) := fun z hz ↦
    (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (hu z hz).continuousAt)).continuousWithinAt
  change (∫ z in closedAnnulus z₀ a b, extDeriv (planeOneForm P Q) z ![1, I]) = _ at hstokes
  rw [setIntegral_congr_fun (measurableSet_closedAnnulus z₀ a b) hint_eq,
    integral_add (hcont1.integrableOn_compact hK) (hcont2.integrableOn_compact hK),
    integral_const_mul] at hstokes
  simp_rw [hbdry] at hstokes
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstokes; linarith

private noncomputable def pohozaevBilin (r θ : ℝ) (A B : ℂ →L[ℝ] ℝ) : ℝ :=
  2 * A (circleMap 0 r θ) * B (circleMap 0 r θ) - r ^ 2 * (A 1 * B 1 + A I * B I)

private lemma pohozaevBilin_sub (r θ : ℝ) (A₁ A₂ B₁ B₂ : ℂ →L[ℝ] ℝ) :
    pohozaevBilin r θ A₁ B₁ - pohozaevBilin r θ A₂ B₂ =
      pohozaevBilin r θ (A₁ - A₂) (B₁ - B₂) + pohozaevBilin r θ (A₁ - A₂) B₂ +
      pohozaevBilin r θ A₂ (B₁ - B₂) := by simp only [pohozaevBilin, sub_apply]; ring

private lemma pohozaevBilin_innerSL {r : ℝ} (hr : 0 < r) (θ c_u c_v : ℝ) :
    pohozaevBilin r θ ((c_u / r ^ 2) • innerSL ℝ (circleMap 0 r θ))
      ((c_v / r ^ 2) • innerSL ℝ (circleMap 0 r θ)) = c_u * c_v := by
  set ζ := circleMap 0 r θ
  have h1 : innerSL ℝ ζ ζ = r ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have h2 : innerSL ℝ ζ 1 = ζ.re := by simp [innerSL_apply_apply, Complex.inner]
  have h3 : innerSL ℝ ζ I = ζ.im := by simp [innerSL_apply_apply, Complex.inner]
  have hr2 : ζ.re ^ 2 + ζ.im ^ 2 = r ^ 2 := circleMap_zero_re_sq_add_im_sq r θ
  have hr0 : r ≠ 0 := hr.ne'
  simp only [pohozaevBilin, smul_apply, smul_eq_mul, h2, h3]
  rw [show (innerSL ℝ) ζ (circleMap 0 r θ) = r ^ 2 from h1]
  have hre_im : c_u / r ^ 2 * ζ.re * (c_v / r ^ 2 * ζ.re) +
      c_u / r ^ 2 * ζ.im * (c_v / r ^ 2 * ζ.im) =
      c_u * c_v * (ζ.re ^ 2 + ζ.im ^ 2) / r ^ 4 := by ring
  rw [hre_im, hr2]; field_simp; ring

private lemma abs_pohozaevBilin_le {r : ℝ} (hr : 0 < r) (θ : ℝ) (A B : ℂ →L[ℝ] ℝ) :
    |pohozaevBilin r θ A B| ≤ 4 * (‖A‖ * r) * (‖B‖ * r) := by
  set ζ := circleMap 0 r θ
  have hζ : ‖ζ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have hAζ : |A ζ| ≤ ‖A‖ * r := by simpa [Real.norm_eq_abs, hζ] using A.le_opNorm ζ
  have hBζ : |B ζ| ≤ ‖B‖ * r := by simpa [Real.norm_eq_abs, hζ] using B.le_opNorm ζ
  have hA1 : |A 1| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using A.le_opNorm 1
  have hB1 : |B 1| ≤ ‖B‖ := by simpa [Real.norm_eq_abs] using B.le_opNorm 1
  have hAI : |A I| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using A.le_opNorm I
  have hBI : |B I| ≤ ‖B‖ := by simpa [Real.norm_eq_abs] using B.le_opNorm I
  have htri : |pohozaevBilin r θ A B| ≤
      2 * |A ζ| * |B ζ| + r ^ 2 * (|A 1| * |B 1| + |A I| * |B I|) := by
    rw [pohozaevBilin]; refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    gcongr; exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
  linarith [show 2 * |A ζ| * |B ζ| ≤ 2 * (‖A‖ * r) * (‖B‖ * r) by gcongr,
    show r ^ 2 * (|A 1| * |B 1| + |A I| * |B I|) ≤ r ^ 2 * (‖A‖ * ‖B‖ + ‖A‖ * ‖B‖) by gcongr]

private lemma abs_pohozaevBdryIntegrand_sub_le {z₀ : ℂ} {u v : ℂ → ℝ} {r c_u c_v δ : ℝ}
    (hr : 0 < r) (θ : ℝ)
    (hu : ‖fderiv ℝ u (circleMap z₀ r θ) - (c_u / r ^ 2) • innerSL ℝ (circleMap 0 r θ)‖ * r ≤ δ)
    (hv : ‖fderiv ℝ v (circleMap z₀ r θ) - (c_v / r ^ 2) • innerSL ℝ (circleMap 0 r θ)‖ * r ≤ δ) :
    |pohozaevBdryIntegrand z₀ u v r θ - c_u * c_v| ≤ 4 * δ * (δ + |c_u| + |c_v|) := by
  set A₁ := fderiv ℝ u (circleMap z₀ r θ); set B₁ := fderiv ℝ v (circleMap z₀ r θ)
  set A₀ := (c_u / r ^ 2) • innerSL ℝ (circleMap 0 r θ)
  set B₀ := (c_v / r ^ 2) • innerSL ℝ (circleMap 0 r θ)
  have hδ_nn : 0 ≤ δ := le_trans (mul_nonneg (norm_nonneg _) hr.le) hu
  have hA₀ : ‖A₀‖ * r = |c_u| := by
    rw [norm_smul, innerSL_apply_norm, norm_circleMap_zero, abs_of_pos hr, Real.norm_eq_abs,
      abs_div, abs_pow, abs_of_pos hr]; field_simp
  have hB₀ : ‖B₀‖ * r = |c_v| := by
    rw [norm_smul, innerSL_apply_norm, norm_circleMap_zero, abs_of_pos hr, Real.norm_eq_abs,
      abs_div, abs_pow, abs_of_pos hr]; field_simp
  change |pohozaevBilin r θ A₁ B₁ - c_u * c_v| ≤ _
  rw [← pohozaevBilin_innerSL hr θ c_u c_v, pohozaevBilin_sub]
  have hb1 := abs_pohozaevBilin_le hr θ (A₁ - A₀) (B₁ - B₀)
  have hb2 := abs_pohozaevBilin_le hr θ (A₁ - A₀) B₀
  have hb3 := abs_pohozaevBilin_le hr θ A₀ (B₁ - B₀)
  have h1 : 4 * (‖A₁ - A₀‖ * r) * (‖B₁ - B₀‖ * r) ≤ 4 * δ * δ := by gcongr
  have h2 : 4 * (‖A₁ - A₀‖ * r) * (‖B₀‖ * r) ≤ 4 * δ * |c_v| := by rw [hB₀]; gcongr
  have h3 : 4 * (‖A₀‖ * r) * (‖B₁ - B₀‖ * r) ≤ 4 * |c_u| * δ := by rw [hA₀]; gcongr
  have habs := (abs_add_le _ _).trans (add_le_add (abs_add_le
    (pohozaevBilin r θ (A₁ - A₀) (B₁ - B₀)) (pohozaevBilin r θ (A₁ - A₀) B₀))
    (le_refl |pohozaevBilin r θ A₀ (B₁ - B₀)|))
  linarith [show 4 * δ * δ + 4 * δ * |c_v| + 4 * |c_u| * δ = 4 * δ * (δ + |c_u| + |c_v|) by ring]

/-- **Radial-asymptotic boundary limit**: if the Fréchet derivatives of `u k` and `v k` on the
circle of radius `r k` around `z₀` approach `(c_u / (r k)²) ⟪ζ, ·⟫` and `(c_v / (r k)²) ⟪ζ, ·⟫`
in operator norm scaled by `r k`, then the Pohozaev boundary integral converges to `2π c_u c_v`. -/
theorem tendsto_pohozaevBdryIntegrand_of_radial_asymp
    {ι : Type*} {l : Filter ι} {z₀ : ℂ} {r : ι → ℝ} {u v : ι → ℂ → ℝ} {c_u c_v : ℝ}
    (hr : ∀ᶠ k in l, 0 < r k)
    (hcont : ∀ᶠ k in l, ContinuousOn
      (fun θ ↦ pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ) (Set.Icc (-Real.pi) Real.pi))
    (hu : ∀ ε > 0, ∀ᶠ k in l, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖fderiv ℝ (u k) (circleMap z₀ (r k) θ) -
        (c_u / (r k) ^ 2) • innerSL ℝ (circleMap 0 (r k) θ)‖ * r k ≤ ε)
    (hv : ∀ ε > 0, ∀ᶠ k in l, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖fderiv ℝ (v k) (circleMap z₀ (r k) θ) -
        (c_v / (r k) ^ 2) • innerSL ℝ (circleMap 0 (r k) θ)‖ * r k ≤ ε) :
    Filter.Tendsto
      (fun k ↦ ∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ)
      l (nhds (2 * Real.pi * c_u * c_v)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := 1 + |c_u| + |c_v|; have hM : 0 < M := by positivity
  set δ : ℝ := min 1 (ε / (16 * Real.pi * M))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 8 * Real.pi * (δ * (δ + |c_u| + |c_v|)) < ε := by
    have hle : δ * (δ + |c_u| + |c_v|) ≤ (ε / (16 * Real.pi * M)) * M :=
      mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
    have hsimp : 8 * Real.pi * ((ε / (16 * Real.pi * M)) * M) = ε / 2 := by
      field_simp [Real.pi_ne_zero, hM.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8 * Real.pi)]
  filter_upwards [hr, hcont, hu δ hδ, hv δ hδ] with k hrk hcontk huk hvk
  set C : ℝ := 4 * δ * (δ + |c_u| + |c_v|)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint1 : IntervalIntegrable
      (fun θ ↦ pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ) volume (-Real.pi) Real.pi :=
    hcontk.intervalIntegrable_of_Icc hpi_le
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ - c_u * c_v)
    (a := -Real.pi) (b := Real.pi) (C := C) fun θ hθ ↦ by
      have hθ' := Set.uIcc_of_le hpi_le ▸ Set.uIoc_subset_uIcc hθ
      simpa only [Real.norm_eq_abs] using
        abs_pohozaevBdryIntegrand_sub_le hrk θ (huk θ hθ') (hvk θ hθ')
  have hsub_eq : (∫ θ in -Real.pi..Real.pi,
      pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ - c_u * c_v) =
      (∫ θ in -Real.pi..Real.pi, pohozaevBdryIntegrand z₀ (u k) (v k) (r k) θ) -
        2 * Real.pi * c_u * c_v := by
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← hsub_eq]
  have habs_pi : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring
  have hC_eq : C * (2 * Real.pi) = 8 * Real.pi * (δ * (δ + |c_u| + |c_v|)) := by dsimp [C]; ring
  rw [habs_pi, hC_eq] at hint_norm; linarith

/-! ### 3. Planar Disk Green Kernel & Harmonic Oscillation Bounds -/

/-- For two points `x, y` in the open unit disk, `‖x - y‖ ≤ ‖1 - starRingEnd ℂ x * y‖`. -/
theorem norm_sub_le_norm_one_sub_conj_mul {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x - y‖ ≤ ‖1 - starRingEnd ℂ x * y‖ :=
  (TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hx hy).le.trans_eq
    (Complex.norm_one_sub_conj_mul_comm x y)

private lemma log_one_sub_conj_mul_sub_le {a b y : ℂ} {C M : ℝ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hy : ‖y‖ < 1) (hyb : 0 < ‖y - b‖) (hab : ‖a - b‖ ≤ C) (hM : 1 + C / ‖y - b‖ ≤ M) :
    Real.log ‖1 - starRingEnd ℂ a * y‖ - Real.log ‖1 - starRingEnd ℂ b * y‖ ≤ Real.log M := by
  have ha_pos : 0 < ‖1 - starRingEnd ℂ a * y‖ :=
    norm_pos_iff.mpr (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hy.le ha)
  have hb_pos : 0 < ‖1 - starRingEnd ℂ b * y‖ :=
    norm_pos_iff.mpr (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hy.le hb)
  have hdiff : ‖(1 - starRingEnd ℂ a * y) - (1 - starRingEnd ℂ b * y)‖ ≤ C := by
    rw [show (1 - starRingEnd ℂ a * y) - (1 - starRingEnd ℂ b * y) = starRingEnd ℂ (b - a) * y by
      simp only [map_sub]; ring, norm_mul, Complex.norm_conj, norm_sub_rev]
    exact (mul_le_mul hab hy.le (norm_nonneg y) ((norm_nonneg _).trans hab)).trans_eq (mul_one C)
  have htri : ‖1 - starRingEnd ℂ a * y‖ ≤ ‖1 - starRingEnd ℂ b * y‖ + C := by
    have h := norm_add_le (1 - starRingEnd ℂ b * y)
      ((1 - starRingEnd ℂ a * y) - (1 - starRingEnd ℂ b * y))
    rw [add_sub_cancel] at h; linarith
  have hcb_ge := (norm_sub_le_norm_one_sub_conj_mul hb hy).trans_eq' (norm_sub_rev b y)
  have hcb_pos : 0 < ‖1 - starRingEnd ℂ b * y‖ := hyb.trans_le hcb_ge
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans hab
  have hmul : ‖1 - starRingEnd ℂ a * y‖ ≤ M * ‖1 - starRingEnd ℂ b * y‖ := by
    calc ‖1 - starRingEnd ℂ a * y‖ ≤ ‖1 - starRingEnd ℂ b * y‖ + C := htri
      _ = (1 + C / ‖1 - starRingEnd ℂ b * y‖) * ‖1 - starRingEnd ℂ b * y‖ := by
          field_simp [hcb_pos.ne']
      _ ≤ (1 + C / ‖y - b‖) * ‖1 - starRingEnd ℂ b * y‖ := by gcongr
      _ ≤ M * ‖1 - starRingEnd ℂ b * y‖ := by gcongr
  rw [← Real.log_div ha_pos.ne' hb_pos.ne']
  exact Real.log_le_log (div_pos ha_pos hb_pos) ((div_le_iff₀ hb_pos).2 hmul)

private lemma planarGreenKernel_sub_eq_log_div (x₁ x₂ y : ℂ) :
    TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y =
      ((Real.log ‖y - x₂‖ - Real.log ‖y - x₁‖) +
        (Real.log ‖1 - starRingEnd ℂ x₁ * y‖ - Real.log ‖1 - starRingEnd ℂ x₂ * y‖)) /
        (2 * Real.pi) := by
  simp only [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def]; ring

/-- Pointwise oscillation bound for `TauCeti.planarGreenKernel` when `x₁, x₂` are within
distance `d` and `y` stays at distance at least `d / 4` from both `x₁` and `x₂`. -/
theorem abs_planarGreenKernel_sub_le_of_dist {x₁ x₂ y : ℂ} {d : ℝ} (hd : 0 < d)
    (hx₁ : ‖x₁‖ < 1) (hx₂ : ‖x₂‖ < 1) (hy : ‖y‖ < 1)
    (h12 : ‖x₁ - x₂‖ ≤ d) (h1y : d / 4 ≤ ‖x₁ - y‖) (h2y : d / 4 ≤ ‖x₂ - y‖) :
    |TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y| ≤
      Real.log 25 / (2 * Real.pi) := by
  have hy1_pos : 0 < ‖y - x₁‖ := by rw [norm_sub_rev]; linarith
  have hy2_pos : 0 < ‖y - x₂‖ := by rw [norm_sub_rev]; linarith
  have hy12 : ‖y - x₁‖ ≤ 5 * ‖y - x₂‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub y x₂ x₁
    rw [norm_sub_rev x₂ x₁] at htri; linarith [norm_sub_rev x₂ y]
  have hy21 : ‖y - x₂‖ ≤ 5 * ‖y - x₁‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub y x₁ x₂, norm_sub_rev x₁ y]
  have hlog_n : |Real.log ‖y - x₂‖ - Real.log ‖y - x₁‖| ≤ Real.log 5 := abs_sub_le_iff.2
    ⟨Real.log_div hy2_pos.ne' hy1_pos.ne' ▸
       Real.log_le_log (div_pos hy2_pos hy1_pos) ((div_le_iff₀ hy1_pos).2 hy21),
     Real.log_div hy1_pos.ne' hy2_pos.ne' ▸
       Real.log_le_log (div_pos hy1_pos hy2_pos) ((div_le_iff₀ hy2_pos).2 hy12)⟩
  have h5_1 : 1 + d / ‖y - x₁‖ ≤ 5 := by
    rw [one_add_div hy1_pos.ne']; exact (div_le_iff₀ hy1_pos).2 (by linarith [norm_sub_rev x₁ y])
  have h5_2 : 1 + d / ‖y - x₂‖ ≤ 5 := by
    rw [one_add_div hy2_pos.ne']; exact (div_le_iff₀ hy2_pos).2 (by linarith [norm_sub_rev x₂ y])
  have hlog_c : |Real.log ‖1 - starRingEnd ℂ x₁ * y‖ - Real.log ‖1 - starRingEnd ℂ x₂ * y‖| ≤
      Real.log 5 := abs_sub_le_iff.2
    ⟨log_one_sub_conj_mul_sub_le hx₁ hx₂ hy hy2_pos h12 h5_2,
     log_one_sub_conj_mul_sub_le hx₂ hx₁ hy hy1_pos (norm_sub_rev x₁ x₂ ▸ h12) h5_1⟩
  rw [planarGreenKernel_sub_eq_log_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hlog25 : Real.log 5 + Real.log 5 = Real.log 25 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  gcongr; exact (abs_add_le _ _).trans (by linarith [hlog_n, hlog_c, hlog25])

private lemma integrableOn_neg_log_div_closedBall (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℂ ↦ -Real.log (‖y - c‖ / R)) (Metric.closedBall c R) := by
  have htrunc := ((TauCeti.locallyIntegrable_log_norm (μ := (volume : Measure ℂ)))
    |>.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)).integrable_indicator
      measurableSet_closedBall
  have hcomp : IntegrableOn (fun y : ℂ ↦ Real.log ‖y - c‖) (Metric.closedBall c R) :=
    (htrunc.comp_sub_right c).integrableOn.congr_fun (fun y hy ↦ by
      have hy0 : y - c ∈ Metric.closedBall (0 : ℂ) R := by
        simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hy
      simp [Set.indicator_of_mem hy0]) measurableSet_closedBall
  have hae : (fun y : ℂ ↦ -Real.log (‖y - c‖ / R)) =ᵐ[volume.restrict (Metric.closedBall c R)]
      fun y : ℂ ↦ -Real.log ‖y - c‖ + Real.log R := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton c))] with y hy
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)) hR.ne']; ring
  have hconst : IntegrableOn (fun _ : ℂ ↦ Real.log R) (Metric.closedBall c R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  exact (hcomp.neg.add hconst).congr_fun_ae hae.symm

private lemma integral_closedAnnulus_neg_log_div_le (c : ℂ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ y in closedAnnulus c ε R, -Real.log (‖y - c‖ / R) ≤ Real.pi / 2 * R ^ 2 := by
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  let g : ℂ → ℝ := fun y ↦ -Real.log (‖y - c‖ / R)
  have hcont : ContinuousOn g (closedAnnulus c ε R) := fun y hy ↦ by
    have hne : ‖y - c‖ / R ≠ 0 := div_ne_zero (by linarith [hy.1]) hR.ne'
    exact ((continuousAt_id.sub continuousAt_const).norm.div_const R |>.log hne).neg
      |>.continuousWithinAt
  rw [closedAnnulus_def, TauCeti.integral_annulus_eq_integral_circleMap hε.le hεR
    (hcont.integrableOn_compact (isCompact_closedAnnulus c ε R))]
  simp_rw [smul_eq_mul]
  have houter : (∫ r in ε..R, r * ∫ θ in -Real.pi..Real.pi, g (circleMap c r θ)) =
      2 * Real.pi * ∫ r in ε..R, r * (-Real.log (r / R)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hε (Set.uIcc_of_le hεR ▸ hr).1
    have hconst : (fun θ ↦ g (circleMap c r θ)) = fun _ ↦ -Real.log (r / R) := by
      ext θ; simp [g, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring
  let F : ℝ → ℝ := fun r ↦ r ^ 2 / 4 - r ^ 2 / 2 * Real.log (r / R)
  have hF : ∀ r ∈ Set.uIcc ε R, HasDerivAt F (r * (-Real.log (r / R))) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hε (Set.uIcc_of_le hεR ▸ hr).1
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (r / 2) r := by
      simpa using ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
    have h2a : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
      simpa using ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
    have h2b : HasDerivAt (fun t : ℝ ↦ Real.log (t / R)) r⁻¹ r := by
      refine (((hasDerivAt_id r).div_const R).log (div_ne_zero hr_pos.ne' hR.ne')).congr_deriv ?_
      rw [id_eq]; field_simp [hr_pos.ne', hR.ne']
    refine (h1.sub (h2a.mul h2b)).congr_deriv ?_
    rw [show (r ^ 2 / 2) * r⁻¹ = r / 2 by field_simp [hr_pos.ne']]; ring
  have hint_r : IntervalIntegrable (fun r ↦ r * (-Real.log (r / R))) volume ε R :=
    ContinuousOn.intervalIntegrable fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hε (Set.uIcc_of_le hεR ▸ hr).1
      exact (continuousAt_id.mul
        ((continuousAt_id.div_const R).log (div_ne_zero hr_pos.ne' hR.ne')).neg).continuousWithinAt
  rw [houter, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_r]
  have hFR : F R = R ^ 2 / 4 := by simp [F, hR.ne']
  have hFε_nn : 0 ≤ F ε := by
    have hterm2 := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε ^ 2 / 2)
      (Real.log_nonpos (div_pos hε hR).le ((div_le_one hR).2 hεR)))
    dsimp [F]; linarith [show 0 ≤ ε ^ 2 / 4 by positivity]
  rw [hFR]; nlinarith [Real.pi_pos]

private lemma integral_ball_neg_log_div_le (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ y in Metric.ball c R, -Real.log (‖y - c‖ / R) ≤ Real.pi / 2 * R ^ 2 := by
  let g : ℂ → ℝ := fun y ↦ -Real.log (‖y - c‖ / R)
  have hg_nn : ∀ y ∈ Metric.closedBall c R, 0 ≤ g y := fun y hy ↦ by
    rcases eq_or_ne y c with rfl | hyc
    · simp [g]
    · exact neg_nonneg.2 (Real.log_nonpos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyc)) hR).le
        ((div_le_one hR).2 (mem_closedBall_iff_norm.1 hy)))
  let A : ℕ → Set ℂ := fun n ↦ closedAnnulus c (R / (n + 1 : ℝ)) R
  have hA_mono : Monotone A := fun m n hmn z hz ↦
    ⟨(div_le_div_of_nonneg_left hR.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hz.1, hz.2⟩
  have hA_union : (⋃ n : ℕ, A n) = Metric.closedBall c R \ {c} := by
    ext z
    simp only [Set.mem_iUnion, A, mem_closedAnnulus_iff, Set.mem_sdiff, Metric.mem_closedBall,
      dist_eq_norm, Set.mem_singleton_iff]
    refine ⟨fun ⟨n, hn1, hn2⟩ ↦ ⟨hn2, fun hzc ↦ ?_⟩, fun ⟨hzR, hzc⟩ ↦ ?_⟩
    · rw [hzc, sub_self, norm_zero] at hn1
      linarith [show (0 : ℝ) < R / (n + 1 : ℝ) by positivity]
    · obtain ⟨n, hn⟩ :=
        exists_nat_one_div_lt (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzc)) hR)
      rw [div_lt_div_iff₀ (by positivity) hR, one_mul] at hn
      exact ⟨n, (div_le_iff₀ (by positivity)).2 hn.le, hzR⟩
  have hg_int := integrableOn_neg_log_div_closedBall c hR
  have htend := MeasureTheory.tendsto_setIntegral_of_monotone
    (fun (n : ℕ) ↦ measurableSet_closedAnnulus c (R / (n + 1 : ℝ)) R) hA_mono
    (hg_int.mono_set (hA_union ▸ Set.sdiff_subset))
  have hle_union : ∫ y in ⋃ n : ℕ, A n, g y ≤ Real.pi / 2 * R ^ 2 :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ integral_closedAnnulus_neg_log_div_le c
      (by positivity) (div_le_self hR.le (by exact_mod_cast Nat.le_add_left 1 n)))
  have hunion_eq : (∫ y in ⋃ n : ℕ, A n, g y) = ∫ y in Metric.closedBall c R, g y := by
    have hmeas : MeasurableSet (⋃ n : ℕ, A n) :=
      MeasurableSet.iUnion fun (n : ℕ) ↦ measurableSet_closedAnnulus c (R / (n + 1 : ℝ)) R
    rw [← integral_indicator hmeas, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with y hy
    have hmem : y ∈ ⋃ n : ℕ, A n ↔ y ∈ Metric.closedBall c R := by
      rw [hA_union]; exact ⟨And.left, fun hyB ↦ ⟨hyB, hy⟩⟩
    by_cases hyB : y ∈ Metric.closedBall c R <;> simp [hmem, hyB]
  have hball_le : ∫ y in Metric.ball c R, g y ≤ ∫ y in Metric.closedBall c R, g y :=
    setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_closedBall hg_nn)
      Metric.ball_subset_closedBall.eventuallySubset
  linarith

private lemma integrableOn_planarGreenKernel_ball (x : ℂ) (hx : ‖x‖ < 1) :
    IntegrableOn (TauCeti.planarGreenKernel x) (Metric.ball (0 : ℂ) 1) := by
  rw [show TauCeti.planarGreenKernel x = fun y ↦ TauCeti.planarNewtonianKernel (y - x) -
    TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ x * y) from
    funext (TauCeti.planarGreenKernel_def x)]
  have htrunc := (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) 2)).integrable_indicator measurableSet_closedBall
  have h1 : IntegrableOn (fun y ↦ TauCeti.planarNewtonianKernel (y - x))
      (Metric.ball (0 : ℂ) 1) :=
    (htrunc.comp_sub_right x).integrableOn.congr_fun (fun y hy ↦ by
      have hnorm : ‖y - x‖ ≤ 2 := (norm_sub_le y x).trans (by linarith [mem_ball_zero_iff.1 hy])
      simp [Metric.mem_closedBall, dist_zero_right, hnorm]) measurableSet_ball
  have hcont : ContinuousOn (fun y ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ x * y))
      (Metric.closedBall (0 : ℂ) 1) := fun y hy ↦ by
    simp_rw [TauCeti.planarNewtonianKernel_def]
    exact (continuousAt_const.mul ((continuousAt_const.sub
      (continuousAt_const.mul continuousAt_id)).norm.log (norm_ne_zero_iff.mpr
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.1 hy) hx)))).continuousWithinAt
  exact h1.sub ((hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall)

private lemma dist_sub_lt_of_mem_ball {y x₀ x : ℂ} {r₁ r₂ : ℝ}
    (hy : y ∈ Metric.ball x₀ r₁) (hx : x ∈ Metric.ball x₀ r₂) : ‖y - x‖ < r₁ + r₂ := by
  have htri := norm_sub_le_norm_sub_add_norm_sub y x₀ x
  rw [norm_sub_rev x₀ x] at htri; linarith [mem_ball_iff_norm.1 hy, mem_ball_iff_norm.1 hx]

private lemma dist_sub_ge_quarter_of_mem_ball_diff {y x₀ x : ℂ} {d : ℝ}
    (hy : y ∉ Metric.ball x₀ (3 / 4 * d)) (hx : x ∈ Metric.ball x₀ (d / 2)) :
    d / 4 ≤ ‖x - y‖ := by
  have hy0 : 3 / 4 * d ≤ ‖y - x₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have htri := norm_sub_le_norm_sub_add_norm_sub y x x₀
  rw [norm_sub_rev y x] at htri; linarith [mem_ball_iff_norm.1 hx]

private lemma log_one_sub_conj_mul_sub_le_neg_log {a b y : ℂ} {d : ℝ} (hd : 0 < d)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hy : ‖y‖ < 1) (hyb : 0 < ‖y - b‖)
    (hyb_lt : ‖y - b‖ < 2 * d) (hab : ‖a - b‖ ≤ d) :
    Real.log ‖1 - starRingEnd ℂ a * y‖ - Real.log ‖1 - starRingEnd ℂ b * y‖ ≤
      -Real.log (‖y - b‖ / (3 * d)) := by
  have hM : 1 + d / ‖y - b‖ ≤ 3 * d / ‖y - b‖ := by
    rw [one_add_div hyb.ne']; exact (div_le_div_iff_of_pos_right hyb).2 (by linarith)
  have h := log_one_sub_conj_mul_sub_le ha hb hy hyb hab hM
  rw [Real.log_div (by positivity) hyb.ne'] at h
  rw [Real.log_div hyb.ne' (by positivity)]; linarith

private lemma abs_planarGreenKernel_sub_le_near {x₀ x₁ x₂ y : ℂ} {d : ℝ} (hd : 0 < d)
    (hx₁ : x₁ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hx₂ : x₂ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hy : y ∈ Metric.ball x₀ (3 / 4 * d) ∩ Metric.ball (0 : ℂ) 1)
    (hy1 : y ≠ x₁) (hy2 : y ≠ x₂) :
    |TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y| ≤
      (1 / Real.pi) * (-Real.log (‖y - x₁‖ / (3 * d)) + -Real.log (‖y - x₂‖ / (3 * d))) := by
  have hx1_n := mem_ball_zero_iff.1 hx₁.2; have hx2_n := mem_ball_zero_iff.1 hx₂.2
  have hy_n := mem_ball_zero_iff.1 hy.2
  have h12 : ‖x₁ - x₂‖ ≤ d := by linarith [dist_sub_lt_of_mem_ball hx₁.1 hx₂.1]
  have hy1_lt : ‖y - x₁‖ < 2 * d := by linarith [dist_sub_lt_of_mem_ball hy.1 hx₁.1]
  have hy2_lt : ‖y - x₂‖ < 2 * d := by linarith [dist_sub_lt_of_mem_ball hy.1 hx₂.1]
  have hy1_pos : 0 < ‖y - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy1)
  have hy2_pos : 0 < ‖y - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy2)
  have hlog_c12 := log_one_sub_conj_mul_sub_le_neg_log hd hx1_n hx2_n hy_n hy2_pos hy2_lt h12
  have hlog_c21 := log_one_sub_conj_mul_sub_le_neg_log hd hx2_n hx1_n hy_n
    hy1_pos hy1_lt (norm_sub_rev x₁ x₂ ▸ h12)
  have hnn1 : 0 ≤ -Real.log (‖y - x₁‖ / (3 * d)) := neg_nonneg.2 (Real.log_nonpos
    (div_pos hy1_pos (by positivity)).le ((div_le_one (by positivity)).2 (by linarith)))
  have hnn2 : 0 ≤ -Real.log (‖y - x₂‖ / (3 * d)) := neg_nonneg.2 (Real.log_nonpos
    (div_pos hy2_pos (by positivity)).le ((div_le_one (by positivity)).2 (by linarith)))
  have hlog_c_abs :
      |Real.log ‖1 - starRingEnd ℂ x₁ * y‖ - Real.log ‖1 - starRingEnd ℂ x₂ * y‖| ≤
        -Real.log (‖y - x₁‖ / (3 * d)) + -Real.log (‖y - x₂‖ / (3 * d)) :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hlog_n_abs : |Real.log ‖y - x₂‖ - Real.log ‖y - x₁‖| ≤
      -Real.log (‖y - x₁‖ / (3 * d)) + -Real.log (‖y - x₂‖ / (3 * d)) := by
    have heq : Real.log ‖y - x₂‖ - Real.log ‖y - x₁‖ =
        Real.log (‖y - x₂‖ / (3 * d)) - Real.log (‖y - x₁‖ / (3 * d)) := by
      rw [Real.log_div hy2_pos.ne' (by positivity), Real.log_div hy1_pos.ne' (by positivity)]; ring
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonpos (neg_nonneg.1 hnn2), abs_of_nonpos (neg_nonneg.1 hnn1), add_comm]
  rw [planarGreenKernel_sub_eq_log_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hsum := (abs_add_le _ _).trans (add_le_add hlog_n_abs hlog_c_abs)
  have hdiv : |Real.log ‖y - x₂‖ - Real.log ‖y - x₁‖ +
      (Real.log ‖1 - starRingEnd ℂ x₁ * y‖ - Real.log ‖1 - starRingEnd ℂ x₂ * y‖)| / (2 * Real.pi) ≤
      (2 * (-Real.log (‖y - x₁‖ / (3 * d)) + -Real.log (‖y - x₂‖ / (3 * d)))) / (2 * Real.pi) := by
    gcongr; linarith
  exact hdiv.trans_eq (by field_simp [Real.pi_ne_zero])

private lemma integral_subset_neg_log_div_le {U : Set ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hU : U ⊆ Metric.ball c R) :
    ∫ y in U, -Real.log (‖y - c‖ / R) ≤ Real.pi / 2 * R ^ 2 := by
  refine (setIntegral_mono_set
    ((integrableOn_neg_log_div_closedBall c hR).mono_set Metric.ball_subset_closedBall)
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
    (EventuallySubset.of_subset hU)).trans
    (integral_ball_neg_log_div_le c hR)
  rcases eq_or_ne y c with rfl | hyc
  · simp
  · exact neg_nonneg.2 (Real.log_nonpos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyc)) hR).le
      ((div_le_one hR).2 (mem_ball_iff_norm.1 hy).le))

private lemma integral_ball_inter_abs_planarGreenKernel_sub_le {x₀ x₁ x₂ : ℂ} {d : ℝ} (hd : 0 < d)
    (hx₁ : x₁ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hx₂ : x₂ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1) :
    ∫ y in Metric.ball x₀ (3 / 4 * d) ∩ Metric.ball (0 : ℂ) 1,
      |TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y| ≤ 9 * d ^ 2 := by
  let U : Set ℂ := Metric.ball x₀ (3 / 4 * d) ∩ Metric.ball (0 : ℂ) 1
  have hU_meas : MeasurableSet U := measurableSet_ball.inter measurableSet_ball
  have hG_U_int := ((integrableOn_planarGreenKernel_ball x₁ (mem_ball_zero_iff.1 hx₁.2)).sub
    (integrableOn_planarGreenKernel_ball x₂ (mem_ball_zero_iff.1 hx₂.2))).mono_set
    (inter_subset_right : U ⊆ _)
  have hU_sub1 : U ⊆ Metric.ball x₁ (3 * d) := fun _ hy ↦
    mem_ball_iff_norm.2 (by linarith [dist_sub_lt_of_mem_ball hy.1 hx₁.1])
  have hU_sub2 : U ⊆ Metric.ball x₂ (3 * d) := fun _ hy ↦
    mem_ball_iff_norm.2 (by linarith [dist_sub_lt_of_mem_ball hy.1 hx₂.1])
  have hlog1_int := (integrableOn_neg_log_div_closedBall x₁ (by positivity)).mono_set
    (hU_sub1.trans Metric.ball_subset_closedBall)
  have hlog2_int := (integrableOn_neg_log_div_closedBall x₂ (by positivity)).mono_set
    (hU_sub2.trans Metric.ball_subset_closedBall)
  have hne : ∀ᵐ y ∂(volume.restrict U), y ∉ ({x₁, x₂} : Set ℂ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite {x₁, x₂}).measure_zero volume))
  have hmono : ∫ y in U, |TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y| ≤
      ∫ y in U, (1 / Real.pi) *
        (-Real.log (‖y - x₁‖ / (3 * d)) + -Real.log (‖y - x₂‖ / (3 * d))) := by
    refine integral_mono_ae hG_U_int.abs ((hlog1_int.add hlog2_int).const_mul _) ?_
    filter_upwards [ae_restrict_mem hU_meas, hne] with y hy hy_ne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_ne
    exact abs_planarGreenKernel_sub_le_near hd hx₁ hx₂ hy hy_ne.1 hy_ne.2
  have hle1 := integral_subset_neg_log_div_le (c := x₁) (by positivity) hU_sub1
  have hle2 := integral_subset_neg_log_div_le (c := x₂) (by positivity) hU_sub2
  rw [integral_const_mul, integral_add hlog1_int hlog2_int] at hmono
  have hpi_alg : (1 / Real.pi) * (Real.pi / 2 * (3 * d) ^ 2 + Real.pi / 2 * (3 * d) ^ 2) =
      9 * d ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  linarith [hmono, mul_le_mul_of_nonneg_left (add_le_add hle1 hle2)
    (by positivity : 0 ≤ 1 / Real.pi), hpi_alg]

/-- **Uniform oscillation bound for planar disk Green potentials**: for `x₀ ∈ ball 0 1`, `d > 0`,
`x₁, x₂ ∈ ball x₀ (d / 2) ∩ ball 0 1`, `∫_{ball 0 1} |f| ≤ M`, and `|f| ≤ K / d²` on
`ball x₀ (3d / 4) ∩ ball 0 1`,
`|∫_{ball 0 1} (G(x₁, y) - G(x₂, y)) f(y) dy| ≤ (log 25 / (2π)) M + 9 K`. -/
theorem abs_integral_planarGreenKernel_sub_le {f : ℂ → ℝ} {x₀ x₁ x₂ : ℂ} {d M K : ℝ}
    (hx₀ : x₀ ∈ Metric.ball (0 : ℂ) 1) (hd : 0 < d)
    (hx₁ : x₁ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hx₂ : x₂ ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hf_int : IntegrableOn f (Metric.ball (0 : ℂ) 1))
    (hf_l1 : ∫ y in Metric.ball (0 : ℂ) 1, |f y| ≤ M)
    (hf_linf : ∀ y ∈ Metric.ball x₀ (3 / 4 * d) ∩ Metric.ball (0 : ℂ) 1, |f y| ≤ K / d ^ 2) :
    |∫ y in Metric.ball (0 : ℂ) 1,
      (TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y) * f y| ≤
      Real.log 25 / (2 * Real.pi) * M + 9 * K := by
  have hK : 0 ≤ K := (div_nonneg_iff.1 ((abs_nonneg (f x₀)).trans
    (hf_linf x₀ ⟨mem_ball_self (by positivity), hx₀⟩))).elim And.left
    fun h ↦ by linarith [sq_pos_of_pos hd]
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let U : Set ℂ := Metric.ball x₀ (3 / 4 * d) ∩ B; let V : Set ℂ := B \ Metric.ball x₀ (3 / 4 * d)
  let Gdiff : ℂ → ℝ := fun y ↦ TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y
  have hU_meas : MeasurableSet U := measurableSet_ball.inter measurableSet_ball
  have hV_meas : MeasurableSet V := measurableSet_ball.diff measurableSet_ball
  have hUV_disj : Disjoint U V := disjoint_sdiff_self_right.mono_left inter_subset_left
  have hUV_union : U ∪ V = B := by dsimp only [U, V]; rw [Set.inter_comm _ B, Set.inter_union_sdiff]
  have hx1_norm := mem_ball_zero_iff.1 hx₁.2; have hx2_norm := mem_ball_zero_iff.1 hx₂.2
  have h12 : ‖x₁ - x₂‖ ≤ d := by linarith [dist_sub_lt_of_mem_ball hx₁.1 hx₂.1]
  have hV_bd : ∀ y ∈ V, |Gdiff y| ≤ Real.log 25 / (2 * Real.pi) := fun y hy ↦
    abs_planarGreenKernel_sub_le_of_dist hd hx1_norm hx2_norm (mem_ball_zero_iff.1 hy.1) h12
      (dist_sub_ge_quarter_of_mem_ball_diff hy.2 hx₁.1)
      (dist_sub_ge_quarter_of_mem_ball_diff hy.2 hx₂.1)
  have hG_meas : AEStronglyMeasurable Gdiff (volume.restrict V) :=
    (by dsimp only [Gdiff]; simp_rw [TauCeti.planarGreenKernel_def,
      TauCeti.planarNewtonianKernel_def]; fun_prop : Measurable Gdiff).aestronglyMeasurable
  have hV_int : IntegrableOn (fun y ↦ Gdiff y * f y) V :=
    (hf_int.mono_set Set.sdiff_subset).bdd_mul (c := Real.log 25 / (2 * Real.pi)) hG_meas <| by
      filter_upwards [ae_restrict_mem hV_meas] with y hy; simpa [Real.norm_eq_abs] using hV_bd y hy
  have hG_U_int : IntegrableOn Gdiff U :=
    ((integrableOn_planarGreenKernel_ball x₁ hx1_norm).sub
      (integrableOn_planarGreenKernel_ball x₂ hx2_norm)).mono_set inter_subset_right
  have hU_int : IntegrableOn (fun y ↦ Gdiff y * f y) U :=
    hG_U_int.mul_bdd (c := K / d ^ 2)
      (hf_int.mono_set inter_subset_right).aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem hU_meas] with y hy
      simpa [Real.norm_eq_abs] using hf_linf y hy
  have hV_est : |∫ y in V, Gdiff y * f y| ≤ Real.log 25 / (2 * Real.pi) * M := by
    have hmono : ∫ y in V, |Gdiff y * f y| ≤ (Real.log 25 / (2 * Real.pi)) * ∫ y in V, |f y| := by
      rw [← integral_const_mul]
      refine integral_mono_ae hV_int.abs ((hf_int.mono_set Set.sdiff_subset).abs.const_mul _) ?_
      filter_upwards [ae_restrict_mem hV_meas] with y hy
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hV_bd y hy) (abs_nonneg _)
    have hset := setIntegral_mono_set hf_int.abs (ae_of_all _ fun y ↦ abs_nonneg (f y))
      (EventuallySubset.of_subset (Set.sdiff_subset : V ⊆ B))
    exact abs_integral_le_integral_abs.trans
      (hmono.trans (mul_le_mul_of_nonneg_left (hset.trans hf_l1) (by positivity)))
  have hU_est : |∫ y in U, Gdiff y * f y| ≤ 9 * K := by
    have hmono : ∫ y in U, |Gdiff y * f y| ≤ (∫ y in U, |Gdiff y|) * (K / d ^ 2) := by
      rw [← integral_mul_const]
      refine integral_mono_ae hU_int.abs (hG_U_int.abs.mul_const _) ?_
      filter_upwards [ae_restrict_mem hU_meas] with y hy
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_linf y hy) (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right
      (integral_ball_inter_abs_planarGreenKernel_sub_le hd hx₁ hx₂) (by positivity : 0 ≤ K / d ^ 2)
    have hsimp : (9 * d ^ 2) * (K / d ^ 2) = 9 * K := by field_simp [hd.ne']
    linarith [abs_integral_le_integral_abs (f := fun y ↦ Gdiff y * f y)
      (μ := volume.restrict U), hmono, hmul, hsimp]
  change |∫ y in B, Gdiff y * f y| ≤ _
  rw [← hUV_union, setIntegral_union hUV_disj hV_meas hU_int hV_int]
  exact (abs_add_le _ _).trans (by linarith [hU_est, hV_est])

/-- **Interior oscillation bound for harmonic functions on the unit disk**: if `h` is harmonic on
`Metric.ball (0 : ℂ) 1` and continuous on its closure, and `|h x - h y| ≤ C` for all
`x, y ∈ Metric.sphere (0 : ℂ) 1`, then `|h x - h y| ≤ C` on `Metric.ball (0 : ℂ) 1`. -/
theorem abs_harmonicContOnCl_sub_le_osc {h : ℂ → ℝ} {C : ℝ}
    (hh : InnerProductSpace.HarmonicContOnCl h (Metric.ball (0 : ℂ) 1))
    (hosc : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1, |h x - h y| ≤ C) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, |h x - h y| ≤ C := by
  have hlower : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      h x - C ≤ h z := fun x hx z hz ↦ by
    have hsub := (hh.const_sub (C + h z)).nonneg_of_nonneg_on_sphere
      (fun w hw ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.1 (hosc w hw z hz)).2]) hx
    simp only [Pi.sub_apply] at hsub; linarith
  have hdiff : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      h x - h y ≤ C := fun x hx y hy ↦ by
    have hsub := (hh.add_const (C - h x)).nonneg_of_nonneg_on_sphere
      (fun z hz ↦ by simp only [Pi.add_apply]; linarith [hlower x hx z hz]) hy
    simp only [Pi.add_apply] at hsub; linarith
  exact fun x hx y hy ↦ abs_le.2 ⟨by linarith [hdiff y hy x hx], hdiff x hx y hy⟩

private lemma infDist_ge_quarter_of_mem_ball {badSet : Set ℂ} {x₀ y : ℂ} {d : ℝ}
    (hd : d = Metric.infDist x₀ badSet) (hd_pos : 0 < d)
    (hy : y ∈ Metric.ball x₀ (3 / 4 * d)) : d / 4 < Metric.infDist y badSet := by
  have hne : badSet.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.infDist_empty] at hd; linarith
  have hdist : dist x₀ y < 3 / 4 * d := by rw [dist_comm]; exact mem_ball.1 hy
  have hle : d - dist x₀ y ≤ Metric.infDist y badSet :=
    (Metric.le_infDist hne).2 fun p hp ↦ by
      linarith [dist_triangle x₀ y p, hd ▸ Metric.infDist_le_dist_of_mem hp]
  linarith

private lemma abs_le_sixteen_mul_div_sq {badSet : Set ℂ} {f : ℂ → ℝ} {x₀ y : ℂ}
    {d L : ℝ} (hd : d = Metric.infDist x₀ badSet) (hd_pos : 0 < d)
    (hy : y ∈ Metric.ball x₀ (3 / 4 * d) ∩ Metric.ball (0 : ℂ) 1)
    (hf_pt : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ badSet, |f w| ≤ L / Metric.infDist w badSet ^ 2) :
    |f y| ≤ 16 * L / d ^ 2 := by
  have hinf := infDist_ge_quarter_of_mem_ball hd hd_pos hy.1
  have hy_not : y ∉ badSet := fun hmem ↦ by
    rw [Metric.infDist_zero_of_mem hmem] at hinf; linarith
  have hpt := hf_pt y ⟨hy.2, hy_not⟩
  have hinf_pos : 0 < Metric.infDist y badSet := by linarith
  have hL_nn : 0 ≤ L := by
    by_contra hL; push Not at hL
    linarith [div_neg_of_neg_of_pos hL (sq_pos_of_pos hinf_pos), abs_nonneg (f y)]
  have hsq : (d / 4) ^ 2 ≤ Metric.infDist y badSet ^ 2 := by gcongr
  have hdiv : L / Metric.infDist y badSet ^ 2 ≤ L / (d / 4) ^ 2 := by gcongr
  exact hpt.trans (hdiv.trans_eq (by field_simp [hd_pos.ne']; ring))

private lemma integrableOn_planarGreenKernel_mul {badSet : Set ℂ} {f : ℂ → ℝ} {x₀ x : ℂ}
    {d L : ℝ} (hd : d = Metric.infDist x₀ badSet) (hd_pos : 0 < d)
    (hx : x ∈ Metric.ball x₀ (d / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hf_int : IntegrableOn f (Metric.ball (0 : ℂ) 1))
    (hf_pt : ∀ y ∈ Metric.ball (0 : ℂ) 1 \ badSet, |f y| ≤ L / Metric.infDist y badSet ^ 2) :
    IntegrableOn (fun y ↦ TauCeti.planarGreenKernel x y * f y) (Metric.ball (0 : ℂ) 1) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let U : Set ℂ := Metric.ball x₀ (3 / 4 * d) ∩ B
  let V : Set ℂ := B \ Metric.ball x₀ (3 / 4 * d)
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.2
  have hU_int : IntegrableOn (fun y ↦ TauCeti.planarGreenKernel x y * f y) U :=
    ((integrableOn_planarGreenKernel_ball x hx_norm).mono_set inter_subset_right).mul_bdd
      (c := 16 * L / d ^ 2) (hf_int.mono_set inter_subset_right).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem (measurableSet_ball.inter measurableSet_ball)] with y hy
          simpa [Real.norm_eq_abs] using abs_le_sixteen_mul_div_sq hd hd_pos hy hf_pt)
  have hV_int : IntegrableOn (fun y ↦ TauCeti.planarGreenKernel x y * f y) V := by
    have hG_meas : AEStronglyMeasurable (TauCeti.planarGreenKernel x) (volume.restrict V) :=
      (show Measurable (fun y ↦ TauCeti.planarGreenKernel x y) by
        simp_rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def]
        fun_prop).aestronglyMeasurable
    let CG : ℝ := (|Real.log (d / 4)| + 2 * Real.log 2 + |Real.log (1 - ‖x‖)|) / (2 * Real.pi)
    refine (hf_int.mono_set Set.sdiff_subset).bdd_mul (c := CG) hG_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.1
    have hy_out : 3 / 4 * d ≤ ‖y - x₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    have hyx_ge : d / 4 ≤ ‖y - x‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub y x x₀, mem_ball_iff_norm.1 hx.1]
    have hyx_le : ‖y - x‖ ≤ 2 := (norm_sub_le y x).trans (by linarith)
    have h1x_ge : 1 - ‖x‖ ≤ ‖1 - starRingEnd ℂ x * y‖ := by
      have hle : ‖starRingEnd ℂ x * y‖ ≤ ‖x‖ := by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_right (norm_nonneg x) hy_norm.le
      linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ x * y), norm_one (α := ℂ)]
    have h1x_le : ‖1 - starRingEnd ℂ x * y‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one, norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg x, norm_nonneg y])
    have hlog1 : |Real.log ‖y - x‖| ≤ |Real.log (d / 4)| + Real.log 2 := abs_le.2
      ⟨by linarith [Real.log_le_log (by positivity) hyx_ge, neg_abs_le (Real.log (d / 4)),
          Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
       by linarith [Real.log_le_log (by linarith) hyx_le, abs_nonneg (Real.log (d / 4))]⟩
    have hlog2 : |Real.log ‖1 - starRingEnd ℂ x * y‖| ≤ |Real.log (1 - ‖x‖)| + Real.log 2 :=
      abs_le.2 ⟨by linarith [Real.log_le_log (by linarith) h1x_ge,
          neg_abs_le (Real.log (1 - ‖x‖)), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
       by linarith [Real.log_le_log (by linarith) h1x_le, abs_nonneg (Real.log (1 - ‖x‖))]⟩
    rw [Real.norm_eq_abs, TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
      TauCeti.planarNewtonianKernel_def,
      show (-(2 * Real.pi)⁻¹ * Real.log ‖y - x‖ -
          -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ x * y‖) =
          (Real.log ‖1 - starRingEnd ℂ x * y‖ - Real.log ‖y - x‖) / (2 * Real.pi) by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    dsimp only [CG]; gcongr; exact (abs_sub _ _).trans (by linarith [hlog1, hlog2])
  have hUV : U ∪ V = B := by dsimp only [U, V]; rw [Set.inter_comm _ B, Set.inter_union_sdiff]
  change IntegrableOn (fun y ↦ TauCeti.planarGreenKernel x y * f y) B
  rw [← hUV]; exact hU_int.union hV_int

/-- **Uniform oscillation bound for Green + harmonic + singular logarithm decompositions on the
unit disk**: if `u = ∫_{B₁} G(·, y) f(y) dy + h + 2 α log ‖·‖` outside `badSet` (with `0 ∈ badSet`
whenever `α ≠ 0`), `‖f‖_{L¹} ≤ M`, `|f(y)| ≤ L / dist(y, badSet)²`, and `osc_{∂B₁} h ≤ B`, then
`|u x₁ - u x₂| ≤ (log 25 / (2π)) M + 144 L + B + 2 |α| log 3`
on `B(x₀, dist(x₀, badSet)/2) ∩ B₁`. -/
theorem abs_green_log_harmonic_sub_le {badSet : Set ℂ} {α M L B : ℝ} {u f h : ℂ → ℝ}
    (hf_int : IntegrableOn f (Metric.ball (0 : ℂ) 1))
    (hf_l1 : ∫ y in Metric.ball (0 : ℂ) 1, |f y| ≤ M)
    (hf_pt : ∀ y ∈ Metric.ball (0 : ℂ) 1 \ badSet, |f y| ≤ L / Metric.infDist y badSet ^ 2)
    (hh_harm : InnerProductSpace.HarmonicContOnCl h (Metric.ball (0 : ℂ) 1))
    (hh_osc : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1, |h x - h y| ≤ B)
    (h0_bad : α ≠ 0 → (0 : ℂ) ∈ badSet)
    (hdecomp : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet,
      u z = (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel z y * f y) +
        h z + 2 * α * Real.log ‖z‖)
    {x₀ : ℂ} (hx₀ : x₀ ∈ Metric.ball (0 : ℂ) 1) (hd : 0 < Metric.infDist x₀ badSet)
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ Metric.ball x₀ (Metric.infDist x₀ badSet / 2) ∩ Metric.ball (0 : ℂ) 1)
    (hx₂ : x₂ ∈ Metric.ball x₀ (Metric.infDist x₀ badSet / 2) ∩ Metric.ball (0 : ℂ) 1) :
    |u x₁ - u x₂| ≤ Real.log 25 / (2 * Real.pi) * M + 144 * L + B + 2 * |α| * Real.log 3 := by
  set d : ℝ := Metric.infDist x₀ badSet
  have hx1_not : x₁ ∉ badSet := fun hmem ↦ by
    have hinf := infDist_ge_quarter_of_mem_ball rfl hd (Metric.ball_subset_ball (by linarith) hx₁.1)
    rw [Metric.infDist_zero_of_mem hmem] at hinf; linarith
  have hx2_not : x₂ ∉ badSet := fun hmem ↦ by
    have hinf := infDist_ge_quarter_of_mem_ball rfl hd (Metric.ball_subset_ball (by linarith) hx₂.1)
    rw [Metric.infDist_zero_of_mem hmem] at hinf; linarith
  have hint1 := integrableOn_planarGreenKernel_mul rfl hd hx₁ hf_int hf_pt
  have hint2 := integrableOn_planarGreenKernel_mul rfl hd hx₂ hf_int hf_pt
  have hG_bd := abs_integral_planarGreenKernel_sub_le hx₀ hd hx₁ hx₂
    hf_int hf_l1 (fun y hy ↦ abs_le_sixteen_mul_div_sq rfl hd hy hf_pt)
  have hh_bd := abs_harmonicContOnCl_sub_le_osc hh_harm hh_osc x₁ hx₁.2 x₂ hx₂.2
  have hlog_bd : |2 * α * Real.log ‖x₁‖ - 2 * α * Real.log ‖x₂‖| ≤ 2 * |α| * Real.log 3 := by
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hd0 : d ≤ ‖x₀‖ := by
        simpa [d, dist_zero_right] using Metric.infDist_le_dist_of_mem (h0_bad hα0)
      have hx1_d : ‖x₁ - x₀‖ < d / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁.1
      have hx2_d : ‖x₂ - x₀‖ < d / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₂.1
      have hx1_gt : d / 2 < ‖x₁‖ := by linarith [norm_sub_norm_le x₀ x₁, norm_sub_rev x₀ x₁]
      have hx2_gt : d / 2 < ‖x₂‖ := by linarith [norm_sub_norm_le x₀ x₂, norm_sub_rev x₀ x₂]
      have hx1_pos : 0 < ‖x₁‖ := by linarith
      have hx2_pos : 0 < ‖x₂‖ := by linarith
      have hx12 : ‖x₁ - x₂‖ < d := by
        linarith [norm_sub_le_norm_sub_add_norm_sub x₁ x₀ x₂, norm_sub_rev x₀ x₂]
      have hx1_le : ‖x₁‖ ≤ 3 * ‖x₂‖ := by linarith [norm_sub_norm_le x₁ x₂]
      have hx2_le : ‖x₂‖ ≤ 3 * ‖x₁‖ := by
        linarith [norm_sub_norm_le x₂ x₁, norm_sub_rev x₂ x₁]
      have hl1 : Real.log ‖x₁‖ - Real.log ‖x₂‖ ≤ Real.log 3 := by
        have h := Real.log_le_log hx1_pos hx1_le
        rw [Real.log_mul (by norm_num) hx2_pos.ne'] at h; linarith
      have hl2 : Real.log ‖x₂‖ - Real.log ‖x₁‖ ≤ Real.log 3 := by
        have h := Real.log_le_log hx2_pos hx2_le
        rw [Real.log_mul (by norm_num) hx1_pos.ne'] at h; linarith
      rw [show 2 * α * Real.log ‖x₁‖ - 2 * α * Real.log ‖x₂‖ =
          2 * α * (Real.log ‖x₁‖ - Real.log ‖x₂‖) by ring, abs_mul,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨hl1, hl2⟩) (by positivity)
  have hdiff_G : (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel x₁ y * f y) -
      (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel x₂ y * f y) =
      ∫ y in Metric.ball (0 : ℂ) 1,
        (TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y) * f y := by
    rw [← integral_sub hint1 hint2]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hdecomp x₁ ⟨hx₁.2, hx1_not⟩, hdecomp x₂ ⟨hx₂.2, hx2_not⟩,
    show ((∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel x₁ y * f y) +
        h x₁ + 2 * α * Real.log ‖x₁‖) -
      ((∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel x₂ y * f y) +
        h x₂ + 2 * α * Real.log ‖x₂‖) =
      ((∫ y in Metric.ball (0 : ℂ) 1,
        (TauCeti.planarGreenKernel x₁ y - TauCeti.planarGreenKernel x₂ y) * f y) +
        (h x₁ - h x₂)) + (2 * α * Real.log ‖x₁‖ - 2 * α * Real.log ‖x₂‖) by
      rw [← hdiff_G]; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by linarith)) hlog_bd)

/-! ### 4. Non-Vacuity Witnesses -/

private lemma fderiv_normSq_complex (z w : ℂ) :
    fderiv ℝ (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) z w = 2 * ⟪z, w⟫_ℝ := by
  rw [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]; simp; ring

/-- Exact boundary integrand evaluation for the quadratic radial function `z ↦ ‖z‖ ^ 2`:
`pohozaevBdryIntegrand 0 (fun z ↦ ‖z‖ ^ 2) (fun z ↦ ‖z‖ ^ 2) r θ = 4 * r ^ 4`. -/
theorem pohozaevBdryIntegrand_normSq (r θ : ℝ) :
    pohozaevBdryIntegrand 0 (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z : ℂ ↦ ‖z‖ ^ 2) r θ = 4 * r ^ 4 := by
  rw [pohozaevBdryIntegrand_def, circleMap_zero]
  set ζ : ℂ := ↑r * Complex.exp (↑θ * I)
  have hζ_eq : ζ = circleMap 0 r θ := (circleMap_zero r θ).symm
  rw [fderiv_normSq_complex ζ ζ, fderiv_normSq_complex ζ 1, fderiv_normSq_complex ζ I,
    show ⟪ζ, ζ⟫_ℝ = r ^ 2 by rw [real_inner_self_eq_norm_sq, hζ_eq, norm_circleMap_zero, sq_abs],
    show ⟪ζ, (1 : ℂ)⟫_ℝ = ζ.re by simp [Complex.inner],
    show ⟪ζ, I⟫_ℝ = ζ.im by simp [Complex.inner]]
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = r ^ 2 := by
    rw [hζ_eq]; exact circleMap_zero_re_sq_add_im_sq r θ
  linear_combination -4 * r ^ 2 * hsq

/-- Concrete non-vacuity witness for the annulus Pohozaev identity: for `u z = ‖z‖ ^ 2` on
`closedAnnulus 0 a b` (`0 ≤ a ≤ b`), `2 ∫_A Δu · centeredRadialDeriv 0 u = 8π (b⁴ - a⁴)`. -/
theorem integral_annulus_laplacian_mul_radialDeriv_normSq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * ∫ z in closedAnnulus 0 a b,
        Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z * centeredRadialDeriv 0 (fun w : ℂ ↦ ‖w‖ ^ 2) z =
      8 * Real.pi * (b ^ 4 - a ^ 4) := by
  rw [integral_annulus_laplacian_mul_radialDeriv_self ha hab
    fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt]
  simp_rw [pohozaevBdryIntegrand_normSq, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The real-part coordinate function `z ↦ z.re` is harmonic on the open unit disk and continuous
on its closure. -/
theorem harmonicContOnCl_re_unitBall :
    InnerProductSpace.HarmonicContOnCl Complex.re (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun z _ ↦ ⟨Complex.reCLM.contDiff.contDiffAt, Eventually.of_forall fun w ↦ ?_⟩,
    Complex.reCLM.continuous.continuousOn⟩
  rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ Complex.re = fun _ : ℂ ↦ Complex.reCLM from
    funext fun _ ↦ Complex.reCLM.hasFDerivAt.fderiv]
  change traceL (fderiv ℝ (fun _ : ℂ ↦ Complex.reCLM) w) = 0; rw [fderiv_const_apply, map_zero]

/-- Concrete non-vacuity witness for `TauCeti.PDE.abs_harmonicContOnCl_sub_le_osc`: `z ↦ z.re` has
boundary oscillation at most `2` on `Metric.sphere (0 : ℂ) 1`, hence interior oscillation at most
`2` on `Metric.ball (0 : ℂ) 1`, with nontrivial interior separation `1` at `±1/2`. -/
theorem abs_re_sub_le_two_of_mem_unitBall :
    (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, |x.re - y.re| ≤ 2) ∧
      |(1 / 2 : ℂ).re - (-1 / 2 : ℂ).re| = 1 := by
  refine ⟨abs_harmonicContOnCl_sub_le_osc harmonicContOnCl_re_unitBall ?_, by norm_num⟩
  intro x hx y hy
  have hx' : |x.re| ≤ 1 := (Complex.abs_re_le_norm x).trans_eq (mem_sphere_zero_iff_norm.1 hx)
  have hy' : |y.re| ≤ 1 := (Complex.abs_re_le_norm y).trans_eq (mem_sphere_zero_iff_norm.1 hy)
  exact (abs_sub x.re y.re).trans (by linarith)

/-- Standard normalized entire planar Liouville bubble `w(z) = -2 log (1 + ‖z‖² / 4)` with
`w(0) = 0`: `w` is `C²`, `exp (w)` is integrable on `ℂ`, and `Δ w = -2 exp (w)` everywhere. -/
theorem liouvilleHalf_contDiff_integrable_lap :
    let w : ℂ → ℝ := fun z ↦ -2 * Real.log (1 + ‖z‖ ^ 2 / 4)
    ContDiff ℝ 2 w ∧ Integrable (fun z ↦ Real.exp (w z)) ∧
      ∀ z : ℂ, Δ w z = -(2 * Real.exp (w z)) := by
  intro w
  let F : ℝ → ℝ := fun s ↦ -2 * Real.log s
  let q : ℂ → ℝ := fun z ↦ 1 + (1 / 4 : ℝ) * ‖z‖ ^ 2
  have hw_eq : w = F ∘ q := funext fun z ↦ by
    dsimp only [w, F, q, Function.comp_apply]
    rw [show ‖z‖ ^ 2 / 4 = (1 / 4 : ℝ) * ‖z‖ ^ 2 by ring]
  have hq_pos : ∀ z : ℂ, 0 < q z := fun z ↦ by positivity
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hw_cd : ContDiff ℝ 2 w := hw_eq ▸ contDiff_iff_contDiffAt.2 fun z ↦
    (contDiffAt_const.mul (Real.contDiffAt_log.2 (hq_pos z).ne')).comp z hq_cd.contDiffAt
  have hw_exp : ∀ z : ℂ, Real.exp (w z) = (q z) ^ (-2 : ℝ) := fun z ↦ by
    have hp := hq_pos z
    rw [Real.rpow_neg hp.le, Real.rpow_two, hw_eq]
    dsimp only [F, Function.comp_apply]
    rw [show (-2 : ℝ) * Real.log (q z) = -(((2 : ℕ) : ℝ) * Real.log (q z)) by norm_num,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hp, inv_eq_one_div]
  refine ⟨hw_cd, ?_, fun z ↦ ?_⟩
  · have hbase : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num [Complex.finrank_real_complex])
    refine (hbase.const_mul 16).mono' hw_cd.continuous.rexp.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have hp1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by simp only [q]; linarith : (1 + ‖z‖ ^ 2) / 4 ≤ q z) (by norm_num : (-2 : ℝ) ≤ 0)
    have h2 : ((1 + ‖z‖ ^ 2) / 4) ^ (-2 : ℝ) = 16 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hp1.le, Real.rpow_two, Real.rpow_two]
      field_simp; ring
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hw_exp]
    simpa [show (-(4 : ℝ) / 2 : ℝ) = -2 by norm_num] using h1.trans_eq h2
  · have hp := hq_pos z
    have hF1 : ∀ s > 0, deriv F s = -2 / s := fun s hs ↦ by
      have hd : HasDerivAt F (-2 * s⁻¹) s := (Real.hasDerivAt_log hs.ne').const_mul (-2 : ℝ)
      rw [hd.deriv]; ring
    have hF2 : deriv (deriv F) (q z) = 2 / (q z) ^ 2 := by
      have hev : deriv F =ᶠ[nhds (q z)] fun s ↦ -2 * s⁻¹ :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hp) fun s hs ↦ by
          change deriv F s = -2 * s⁻¹; rw [hF1 s hs]; ring
      rw [hev.deriv_eq, ((hasDerivAt_inv hp.ne').const_mul (-2)).deriv]; ring
    have hq_lap : Δ q z = 1 := by
      have h := (contDiffAt_const (c := (1 : ℝ))).laplacian_add
        (((contDiff_norm_sq ℝ).const_smul (1 / 4 : ℝ)).contDiffAt (x := z))
      have hsmul := InnerProductSpace.laplacian_smul (1 / 4 : ℝ)
        ((contDiff_norm_sq ℝ).contDiffAt (n := 2) (x := z))
      rw [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add] at h
      change Δ ((fun _ : ℂ ↦ (1 : ℝ)) + (1 / 4 : ℝ) • fun y : ℂ ↦ ‖y‖ ^ 2) z =
          Δ ((1 / 4 : ℝ) • fun y : ℂ ↦ ‖y‖ ^ 2) z at h
      have hq_fun : (fun _ : ℂ ↦ (1 : ℝ)) + (1 / 4 : ℝ) • (fun y : ℂ ↦ ‖y‖ ^ 2) = q :=
        funext fun y ↦ by simp [q, smul_eq_mul]
      rw [hq_fun] at h
      rw [h, hsmul, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
      norm_num
    have hq_grad : ‖gradient q z‖ ^ 2 = ‖z‖ ^ 2 / 4 := by
      have hfd : HasFDerivAt q ((0 : ℂ →L[ℝ] ℝ) + (1 / 4 : ℝ) • ((2 : ℕ) • innerSL ℝ z)) z :=
        (hasFDerivAt_const (1 : ℝ) z).fun_add
          ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (1 / 4 : ℝ))
      rw [zero_add, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul,
        show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at hfd
      have hgr : gradient q z = (1 / 2 : ℝ) • z := by
        rw [gradient, hfd.fderiv, map_smul,
          show (InnerProductSpace.toDual ℝ ℂ).symm (innerSL ℝ z) = z from
            (InnerProductSpace.toDual ℝ ℂ).symm_apply_eq.mpr rfl]
      rw [hgr, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    have hF_cd : ContDiffAt ℝ 2 F (q z) := contDiffAt_const.mul (Real.contDiffAt_log.2 hp.ne')
    rw [hw_eq, hF_cd.laplacian_comp hq_cd.contDiffAt, hF2, hF1 (q z) hp, hq_lap, hq_grad,
      ← hw_eq, hw_exp, Real.rpow_neg hp.le, Real.rpow_two]
    field_simp [hp.ne']; ring

/-- Sharp AM–GM bubbling-disk upper bound for the rescaled Liouville bubble: for any `z ≠ 0` and
`ε > 0`, `-2 log (1 + ‖z / ε‖² / 4) - 2 log ε + 2 log ‖z‖ ≤ 0`. -/
theorem liouvilleHalf_rescaled_add_two_mul_log_le_zero {z : ℂ} {ε : ℝ}
    (hz : z ≠ 0) (hε : 0 < ε) :
    -2 * Real.log (1 + ‖z / (ε : ℂ)‖ ^ 2 / 4) - 2 * Real.log ε + 2 * Real.log ‖z‖ ≤ 0 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnrm : ‖z / (ε : ℂ)‖ = ‖z‖ / ε := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hmul : ‖z‖ ≤ ε * (1 + (‖z‖ / ε) ^ 2 / 4) := by
    have hs : 0 ≤ (ε - ‖z‖ / 2) ^ 2 := sq_nonneg _
    have hle : ‖z‖ * (4 * ε) ≤ ε * (4 * ε) + ‖z‖ ^ 2 := by nlinarith
    have hdiv : ‖z‖ ≤ (ε * (4 * ε) + ‖z‖ ^ 2) / (4 * ε) := (le_div_iff₀ (by positivity)).2 hle
    linarith [show ε * (1 + (‖z‖ / ε) ^ 2 / 4) = (ε * (4 * ε) + ‖z‖ ^ 2) / (4 * ε) by
      have := hε.ne'; field_simp]
  have hlog := Real.log_le_log hr hmul
  rw [Real.log_mul hε.ne' (by positivity)] at hlog
  rw [hnrm]; linarith

end TauCeti.PDE

end
