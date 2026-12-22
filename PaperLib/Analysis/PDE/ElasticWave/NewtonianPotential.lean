/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Vector Newtonian Potential on `EuclideanSpace ℝ (Fin 2)`

This module develops the planar vector Newtonian potential on `EuclideanSpace ℝ (Fin 2)` by
bridging to the complex logarithmic potential theory in
`TauCeti.Analysis.PDE.FundamentalSolution.Planar`:

1. **Isometric plane-to-complex bridge**: `PaperLib.Elasticity.planeToComplex` identifies
   `EuclideanSpace ℝ (Fin 2)` with `ℂ` as a measure-preserving linear isometry equivalence,
   together with `@[simp]` coordinate lemmas,
   `PaperLib.Elasticity.measurePreserving_planeToComplex`, and
   `PaperLib.Elasticity.volume_real_closedBall_plane`.
2. **Vector Newtonian potential, smoothness, and Poisson equation**:
   `PaperLib.Elasticity.planarVectorNewtonianPotential` convolves each component of
   `f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` with
   `TauCeti.planarNewtonianKernel ∘ planeToComplex`. When `f` has compact support, `C^∞`
   regularity is preserved (`PaperLib.Elasticity.contDiff_planarVectorNewtonianPotential`) and `C²`
   sources satisfy Poisson's equation `-Δu = f`
   (`PaperLib.Elasticity.laplacian_planarVectorNewtonianPotential` and
   `PaperLib.Elasticity.laplacian_planarVectorNewtonianPotential_apply`).
3. **Far-field, annular, and near-field gradient estimates**: for `C¹` sources supported in
   `closedBall 0 L`, pointwise `O(‖x‖⁻¹)` decay of coordinate gradients
   (`PaperLib.Elasticity.norm_grad_planarVectorNewtonianPotential_le` and
   `PaperLib.Elasticity.sum_norm_grad_sq_planarVectorNewtonianPotential_le`), logarithmic annular
   `L²`-gradient bounds
   (`PaperLib.Elasticity.integral_annulus_grad_sq_planarVectorNewtonianPotential_le`), and local
   `L²(closedBall 0 (2 * L))`-gradient bounds for bounded sources
   (`PaperLib.Elasticity.integral_closedBall_grad_sq_planarVectorNewtonianPotential_le`).

## Main definitions

* `PaperLib.Elasticity.planeToComplex`: linear isometry bridge between `EuclideanSpace ℝ (Fin 2)`
  and `ℂ`.
* `PaperLib.Elasticity.planarVectorNewtonianPotential`: componentwise planar vector Newtonian
  potential.

## Main results

* `PaperLib.Elasticity.measurePreserving_planeToComplex`,
  `PaperLib.Elasticity.volume_real_closedBall_plane`: measure preservation and planar disk volume.
* `PaperLib.Elasticity.contDiff_planarVectorNewtonianPotential`: `C^∞` regularity for compactly
  supported smooth sources.
* `PaperLib.Elasticity.laplacian_planarVectorNewtonianPotential`,
  `PaperLib.Elasticity.laplacian_planarVectorNewtonianPotential_apply`: vector and coordinate
  Poisson identities `Δ (planarVectorNewtonianPotential f) x = -f x`.
* `PaperLib.Elasticity.norm_grad_planarVectorNewtonianPotential_le`,
  `PaperLib.Elasticity.sum_norm_grad_sq_planarVectorNewtonianPotential_le`: far-field `O(‖x‖⁻¹)`
  gradient decay outside `ball 0 (2 * L)`.
* `PaperLib.Elasticity.integral_annulus_grad_sq_planarVectorNewtonianPotential_le`: annular
  `L²`-gradient estimate with logarithmic growth `(4 / π) ‖f‖_{L¹}² log (R / (2L))`.
* `PaperLib.Elasticity.integral_closedBall_grad_sq_planarVectorNewtonianPotential_le`: near-field
  `L²(closedBall 0 (2 * L))`-gradient bound `128 π L⁴ M²`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in Mathematics,
  Springer, 2003, DOI:10.1007/978-3-642-61497-2.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, DOI:10.1007/978-3-642-61798-0.
* M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences 115, Springer,
  2010, DOI:10.1007/978-1-4419-7055-8.
* Ruy Coimbra Charão, Ryo Ikehata, *On the system of $2$-D elastic waves with critical space
  dependent damping*, arXiv:2503.06854 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Elasticity

open Gradient InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Convolution Real

/-! ### Isometric Bridge Between `EuclideanSpace ℝ (Fin 2)` and `ℂ` -/

/-- Canonical linear isometry equivalence `x ↦ ⟨x 0, x 1⟩` between `EuclideanSpace ℝ (Fin 2)`
and `ℂ`. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  map_add' x y := Complex.ext (by simp) (by simp)
  map_smul' c x := Complex.ext (by simp) (by simp)
  norm_map' x := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq]
    congr 1
    simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

/-- Definitional unfolding of `planeToComplex`. -/
theorem planeToComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex x = ⟨x 0, x 1⟩ := by
  rfl

/-- Real part of `planeToComplex x` is `x 0`. -/
@[simp, grind =]
theorem planeToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex x).re = x 0 := by
  rfl

/-- Imaginary part of `planeToComplex x` is `x 1`. -/
@[simp, grind =]
theorem planeToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex x).im = x 1 := by
  rfl

/-- Coordinate `0` of `planeToComplex.symm z` is `z.re`. -/
@[simp, grind =]
theorem planeToComplex_symm_apply_zero (z : ℂ) :
    planeToComplex.symm z 0 = z.re := by
  rfl

/-- Coordinate `1` of `planeToComplex.symm z` is `z.im`. -/
@[simp, grind =]
theorem planeToComplex_symm_apply_one (z : ℂ) :
    planeToComplex.symm z 1 = z.im := by
  rfl

/-- `planeToComplex` preserves planar Lebesgue volume. -/
theorem measurePreserving_planeToComplex :
    MeasurePreserving planeToComplex volume volume := by
  exact planeToComplex.measurePreserving

/-- `planeToComplex.symm` preserves planar Lebesgue volume. -/
theorem measurePreserving_planeToComplex_symm :
    MeasurePreserving planeToComplex.symm volume volume := by
  exact planeToComplex.symm.measurePreserving

/-- The real Lebesgue volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin 2)`
is `π r²`. -/
theorem volume_real_closedBall_plane (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.closedBall x r) =
      Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-! ### Vector Newtonian Potential, Smoothness, and Poisson's Equation -/

/-- The planar vector Newtonian potential of
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`, defined componentwise by convolution
with `TauCeti.planarNewtonianKernel ∘ planeToComplex`. -/
def planarVectorNewtonianPotential
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    ((TauCeti.planarNewtonianKernel ∘ planeToComplex) ⋆ fun y ↦ f y i) x

/-- Definitional unfolding of `planarVectorNewtonianPotential`. -/
theorem planarVectorNewtonianPotential_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVectorNewtonianPotential f x =
      WithLp.toLp 2 fun i ↦
        ((TauCeti.planarNewtonianKernel ∘ planeToComplex) ⋆ fun y ↦ f y i) x := by
  rfl

/-- Coordinate evaluation of `planarVectorNewtonianPotential`. -/
@[simp, grind =]
theorem planarVectorNewtonianPotential_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarVectorNewtonianPotential f x i =
      ((TauCeti.planarNewtonianKernel ∘ planeToComplex) ⋆ fun y ↦ f y i) x := by
  rfl

private lemma planarVectorNewtonianPotential_apply_eq_complex
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarVectorNewtonianPotential f x i =
      (TauCeti.planarNewtonianKernel ⋆ fun z ↦ f (planeToComplex.symm z) i)
        (planeToComplex x) := by
  rw [planarVectorNewtonianPotential_apply, MeasureTheory.convolution_def,
    MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply]
  rw [← measurePreserving_planeToComplex.integral_comp
    planeToComplex.toHomeomorph.measurableEmbedding]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← map_sub]
  simp

private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private lemma contDiff_coord_comp_symm {k : ℕ∞}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ k f) (i : Fin 2) :
    ContDiff ℝ k (fun z : ℂ ↦ f (planeToComplex.symm z) i) := by
  change ContDiff ℝ k (coordCLM i ∘ f ∘ planeToComplex.symm)
  exact (coordCLM i).contDiff.comp (hf.comp planeToComplex.symm.contDiff)

private lemma hasCompactSupport_coord_comp_symm
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (fun z : ℂ ↦ f (planeToComplex.symm z) i) := by
  change HasCompactSupport ((coordCLM i ∘ f) ∘ planeToComplex.symm.toHomeomorph)
  exact (hc.comp_left (map_zero (coordCLM i))).comp_homeomorph planeToComplex.symm.toHomeomorph

private lemma contDiff_planarVectorNewtonianPotential_of_contDiff {k : ℕ∞}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (planarVectorNewtonianPotential f) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ k (fun x ↦ planarVectorNewtonianPotential f x i) := by
    intro i
    have hfun : (fun x ↦ planarVectorNewtonianPotential f x i) =
        (TauCeti.planarNewtonianKernel ⋆ fun z ↦ f (planeToComplex.symm z) i) ∘
          planeToComplex :=
      funext fun x ↦ planarVectorNewtonianPotential_apply_eq_complex f x i
    rw [hfun]
    exact (TauCeti.contDiff_planarNewtonianKernel_convolution
      (contDiff_coord_comp_symm hf i) (hasCompactSupport_coord_comp_symm hc i)).comp
      planeToComplex.contDiff
  have hsum : planarVectorNewtonianPotential f =
      fun x ↦ planarVectorNewtonianPotential f x 0 • EuclideanSpace.single 0 (1 : ℝ) +
        planarVectorNewtonianPotential f x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext x j
    fin_cases j <;> simp
  rw [hsum]
  exact ((hcoord 0).smul contDiff_const).add ((hcoord 1).smul contDiff_const)

/-- The planar vector Newtonian potential of a `C^∞` compactly supported vector field is
`C^∞`. -/
theorem contDiff_planarVectorNewtonianPotential
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (planarVectorNewtonianPotential f) :=
  contDiff_planarVectorNewtonianPotential_of_contDiff hf hc

/-- Each coordinate of the planar vector Newtonian potential of a `C²` compactly supported vector
field solves Poisson's equation `-Δ uᵢ = fᵢ`. -/
theorem laplacian_planarVectorNewtonianPotential_apply
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Δ (fun y ↦ planarVectorNewtonianPotential f y i) x = -f x i := by
  let g : ℂ → ℝ := fun z ↦ f (planeToComplex.symm z) i
  have hfun : (fun y ↦ planarVectorNewtonianPotential f y i) =
      (TauCeti.planarNewtonianKernel ⋆ g) ∘ planeToComplex := by
    ext y
    exact planarVectorNewtonianPotential_apply_eq_complex f y i
  rw [hfun, TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex
    (TauCeti.planarNewtonianKernel ⋆ g)]
  have hg : ContDiff ℝ 2 g := contDiff_coord_comp_symm (k := 2) hf i
  have hcg : HasCompactSupport g := hasCompactSupport_coord_comp_symm hc i
  rw [Function.comp_apply, TauCeti.laplacian_planarNewtonianKernel_convolution hg hcg]
  simp [g]

/-- **Poisson's equation for the planar vector Newtonian potential.** For `f` of class `C²` with
compact support on `EuclideanSpace ℝ (Fin 2)`, `Δ (planarVectorNewtonianPotential f) x = -f x`. -/
theorem laplacian_planarVectorNewtonianPotential
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (planarVectorNewtonianPotential f) x = -f x := by
  have hu : ContDiff ℝ 2 (planarVectorNewtonianPotential f) :=
    contDiff_planarVectorNewtonianPotential_of_contDiff (k := 2) hf hc
  ext i
  change (coordCLM i ∘ Δ (planarVectorNewtonianPotential f)) x = -f x i
  rw [← (hu.contDiffAt (x := x)).laplacian_CLM_comp_left]
  exact laplacian_planarVectorNewtonianPotential_apply hf hc x i

/-! ### Gradient Decay, Annular Polar Estimate, and Local `L²` Bound -/

private lemma hasCompactSupport_of_norm_gt_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ} (hsupp : ∀ y, L < ‖y‖ → f y = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  exact hy (hsupp y hgt)

private lemma continuous_sum_norm_grad_sq
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Continuous (fun x ↦ ∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) := by
  have hcoord : ∀ i : Fin 2,
      Continuous (fun x ↦ ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) := by
    intro i
    have hu : ContDiff ℝ 1 (fun y ↦ planarVectorNewtonianPotential f y i) := by
      change ContDiff ℝ 1 (coordCLM i ∘ planarVectorNewtonianPotential f)
      exact (coordCLM i).contDiff.comp
        (contDiff_planarVectorNewtonianPotential_of_contDiff (k := 1) hf hc)
    have hfderiv : Continuous (fderiv ℝ (fun y ↦ planarVectorNewtonianPotential f y i)) :=
      hu.continuous_fderiv one_ne_zero
    have hgrad : Continuous (∇ (fun y ↦ planarVectorNewtonianPotential f y i)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp hfderiv
    exact hgrad.norm.pow 2
  simp_rw [Fin.sum_univ_two]
  exact (hcoord 0).add (hcoord 1)

private lemma norm_grad_coord_eq_complex
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ =
      ‖fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ fun z ↦ f (planeToComplex.symm z) i)
        (planeToComplex x)‖ := by
  let g : ℂ → ℝ := fun z ↦ f (planeToComplex.symm z) i
  have hfun : (fun y ↦ planarVectorNewtonianPotential f y i) =
      (TauCeti.planarNewtonianKernel ⋆ g) ∘ planeToComplex := by
    ext y
    exact planarVectorNewtonianPotential_apply_eq_complex f y i
  have hu : ContDiff ℝ 1 (TauCeti.planarNewtonianKernel ⋆ g) :=
    TauCeti.contDiff_planarNewtonianKernel_convolution
      (contDiff_coord_comp_symm (k := 1) hf i) (hasCompactSupport_coord_comp_symm hc i)
  have hgrad_norm : ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ =
      ‖fderiv ℝ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.norm_map _
  have hfd : fderiv ℝ ((TauCeti.planarNewtonianKernel ⋆ g) ∘ planeToComplex) x =
      (fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) (planeToComplex x)).comp
        (planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    ((hu.differentiable one_ne_zero (planeToComplex x)).hasFDerivAt.comp x
      planeToComplex.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hgrad_norm, hfun, hfd]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    simpa [planeToComplex.norm_map] using
      (fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) (planeToComplex x)).le_opNorm
        (planeToComplex y)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have h := ((fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) (planeToComplex x)).comp
      (planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)).le_opNorm (planeToComplex.symm z)
    simpa [planeToComplex.symm.norm_map] using h

private lemma fderiv_complex_potential_apply
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 2) (w v : ℂ) :
    fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ fun z ↦ f (planeToComplex.symm z) i) w v =
      ∫ z, fderiv ℝ TauCeti.planarNewtonianKernel (w - z) v * f (planeToComplex.symm z) i := by
  let g : ℂ → ℝ := fun z ↦ f (planeToComplex.symm z) i
  rw [(hasCompactSupport_coord_comp_symm hc i).fderiv_planarNewtonianKernel_convolution_apply
    (contDiff_coord_comp_symm (k := 1) hf i) w v]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun z ↦ fderiv ℝ TauCeti.planarNewtonianKernel z v * g (w - z)) volume w]
  simp [g]

/-- Far-field pointwise decay of each coordinate gradient of `planarVectorNewtonianPotential`:
when `f` is `C¹` and vanishes outside `closedBall 0 L`, for every `x` with `2 * L ≤ ‖x‖` and
`0 < ‖x‖`, `‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ≤ (π ‖x‖)⁻¹ ∫ y, ‖f y‖`. -/
theorem norm_grad_planarVectorNewtonianPotential_le
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ y, L < ‖y‖ → f y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 * L ≤ ‖x‖) (hx₀ : 0 < ‖x‖) (i : Fin 2) :
    ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ≤
      (Real.pi * ‖x‖)⁻¹ * ∫ y, ‖f y‖ := by
  have hc : HasCompactSupport f := hasCompactSupport_of_norm_gt_eq_zero hsupp
  rw [norm_grad_coord_eq_complex hf hc x i]
  let g : ℂ → ℝ := fun z ↦ f (planeToComplex.symm z) i
  have hg_cont : Continuous g :=
    (contDiff_coord_comp_symm (k := 1) hf i).continuous
  have hg_int : Integrable g :=
    hg_cont.integrable_of_hasCompactSupport (hasCompactSupport_coord_comp_symm hc i)
  have hf_int : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  set w : ℂ := planeToComplex x
  have hw_norm : ‖w‖ = ‖x‖ := planeToComplex.norm_map x
  have hw₀ : 0 < ‖w‖ := hw_norm ▸ hx₀
  have hwx : 2 * L ≤ ‖w‖ := hw_norm ▸ hx
  have hop : ‖fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w‖ ≤
      (Real.pi * ‖w‖)⁻¹ * ∫ z, ‖g z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_complex_potential_apply hf hc i w v]
    have hint_bound : Integrable (fun z : ℂ ↦ (Real.pi * ‖w‖)⁻¹ * ‖v‖ * ‖g z‖) :=
      hg_int.norm.const_mul _
    have hle : ∀ z : ℂ,
        ‖fderiv ℝ TauCeti.planarNewtonianKernel (w - z) v * g z‖ ≤
          (Real.pi * ‖w‖)⁻¹ * ‖v‖ * ‖g z‖ := by
      intro z
      by_cases hz : L < ‖z‖
      · have hgz : g z = 0 := by
          have hz' : L < ‖planeToComplex.symm z‖ := by simpa using hz
          simp [g, hsupp _ hz']
        simp [hgz]
      · push Not at hz
        have hhalf : ‖w‖ / 2 ≤ ‖w - z‖ := by
          rcases eq_or_lt_of_le hL with rfl | hL_pos
          · have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg z))
            rw [hz0, sub_zero]
            linarith
          · have h2L : 0 < 2 * L := mul_pos zero_lt_two hL_pos
            linarith [norm_sub_norm_le w z, h2L]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ((fderiv ℝ TauCeti.planarNewtonianKernel (w - z)).le_opNorm v).trans ?_
        rw [TauCeti.norm_fderiv_planarNewtonianKernel]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        have hden : Real.pi * ‖w‖ ≤ 2 * Real.pi * ‖w - z‖ := by
          nlinarith [Real.pi_pos]
        exact inv_anti₀ (by positivity) hden
    calc ‖∫ z, fderiv ℝ TauCeti.planarNewtonianKernel (w - z) v * g z‖
        ≤ ∫ z, (Real.pi * ‖w‖)⁻¹ * ‖v‖ * ‖g z‖ :=
          norm_integral_le_of_norm_le hint_bound (.of_forall hle)
      _ = ((Real.pi * ‖w‖)⁻¹ * ∫ z, ‖g z‖) * ‖v‖ := by
          rw [integral_const_mul]
          ring
  have hint_g_le : ∫ z, ‖g z‖ ≤ ∫ y, ‖f y‖ := by
    have hcomp : ∫ z, ‖g z‖ = ∫ y, ‖f y i‖ := by
      rw [← measurePreserving_planeToComplex.integral_comp
        planeToComplex.toHomeomorph.measurableEmbedding]
      simp [g]
    rw [hcomp]
    have hcoord_cont : Continuous (fun y ↦ ‖f y i‖) := by
      change Continuous (fun y ↦ ‖(coordCLM i ∘ f) y‖)
      exact ((coordCLM i).continuous.comp hf.continuous).norm
    refine integral_mono_ae (hf_int.norm.mono' hcoord_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)) hf_int.norm (ae_of_all _ fun y ↦ ?_)
    · simpa using PiLp.norm_apply_le (f y) i
    · simpa using PiLp.norm_apply_le (f y) i
  calc ‖fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w‖
      ≤ (Real.pi * ‖w‖)⁻¹ * ∫ z, ‖g z‖ := hop
    _ ≤ (Real.pi * ‖x‖)⁻¹ * ∫ y, ‖f y‖ := by
        rw [hw_norm]
        exact mul_le_mul_of_nonneg_left hint_g_le (by positivity)

/-- Far-field squared Euclidean gradient decay of `planarVectorNewtonianPotential`: when `f` is `C¹`
and vanishes outside `closedBall 0 L`, for every `x` with `2 * L ≤ ‖x‖`,
`‖x‖² ∑ᵢ ‖∇ (planarVectorNewtonianPotential f · i) x‖² ≤ (2 / π²) (∫ y, ‖f y‖)²`. -/
theorem sum_norm_grad_sq_planarVectorNewtonianPotential_le
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ y, L < ‖y‖ → f y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 * L ≤ ‖x‖) :
    ‖x‖ ^ 2 * (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
      (2 / Real.pi ^ 2) * (∫ y, ‖f y‖) ^ 2 := by
  by_cases hx₀ : 0 < ‖x‖
  · have hterm : ∀ i : Fin 2,
        ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2 ≤
          ((Real.pi * ‖x‖)⁻¹ * ∫ y, ‖f y‖) ^ 2 := fun i ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_grad_planarVectorNewtonianPotential_le hf hL hsupp hx hx₀ i) 2
    have hsum : (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
        2 * ((Real.pi * ‖x‖)⁻¹ * ∫ y, ‖f y‖) ^ 2 := by
      simpa [Fin.sum_univ_two, two_mul] using add_le_add (hterm 0) (hterm 1)
    calc ‖x‖ ^ 2 * (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2)
        ≤ ‖x‖ ^ 2 * (2 * ((Real.pi * ‖x‖)⁻¹ * ∫ y, ‖f y‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (2 / Real.pi ^ 2) * (∫ y, ‖f y‖) ^ 2 := by
          have hx_ne : ‖x‖ ≠ 0 := hx₀.ne'
          field_simp
  · have hx_eq : ‖x‖ = 0 := le_antisymm (not_lt.mp hx₀) (norm_nonneg _)
    rw [hx_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity

/-- Annular polar-coordinate `L²`-gradient estimate for `planarVectorNewtonianPotential`: when `f`
is `C¹`, `0 < L`, `2 * L ≤ R`, and `f` vanishes outside `closedBall 0 L`,
`∫ x in {x | 2 * L ≤ ‖x‖ ∧ ‖x‖ ≤ R}, ∑ᵢ ‖∇ (planarVectorNewtonianPotential f · i) x‖² ≤
(4 / π) (∫ y, ‖f y‖)² (log R - log (2 * L))`. -/
theorem integral_annulus_grad_sq_planarVectorNewtonianPotential_le
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) {L R : ℝ} (hL : 0 < L) (hR : 2 * L ≤ R)
    (hsupp : ∀ y, L < ‖y‖ → f y = 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 2 * L ≤ ‖x‖ ∧ ‖x‖ ≤ R},
        (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
      (4 / Real.pi) * (∫ y, ‖f y‖) ^ 2 * (Real.log R - Real.log (2 * L)) := by
  have hc : HasCompactSupport f := hasCompactSupport_of_norm_gt_eq_zero hsupp
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 2 * L ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  set C : ℝ := (2 / Real.pi ^ 2) * (∫ y, ‖f y‖) ^ 2
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_compact : IsCompact A :=
    (isCompact_closedBall 0 R).of_isClosed_subset hA_closed fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2
  have hg_int : IntegrableOn
      (fun x ↦ ∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) A :=
    (continuous_sum_norm_grad_sq hf hc).continuousOn.integrableOn_compact hA_compact
  have hh_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * ‖x‖⁻¹ ^ 2) A := by
    refine continuousOn_const.mul ((continuous_norm.continuousOn.inv₀ fun x hx ↦ ?_).pow 2)
    have hx_mem : 2 * L ≤ ‖x‖ := hx.1
    linarith
  have hh_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * ‖x‖⁻¹ ^ 2) A :=
    hh_cont.integrableOn_compact hA_compact
  have hmono : ∫ x in A,
      (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
      ∫ x in A, C * ‖x‖⁻¹ ^ 2 := by
    refine setIntegral_mono_on hg_int hh_int hA_closed.measurableSet fun x hx ↦ ?_
    have hx_mem : 2 * L ≤ ‖x‖ := hx.1
    have hx_pos : 0 < ‖x‖ := by linarith
    have hsq := sum_norm_grad_sq_planarVectorNewtonianPotential_le hf hL.le hsupp hx_mem
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ‖x‖⁻¹ ^ 2)
    have hcancel :
        ‖x‖ ^ 2 * (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) *
          ‖x‖⁻¹ ^ 2 = ∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2 := by
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      field_simp
    rwa [hcancel] at hmul
  set AC : Set ℂ := {z | 2 * L ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R}
  have hpre : planeToComplex ⁻¹' AC = A := by
    ext x
    simp [AC, A]
  have htrans : ∫ x in A, C * ‖x‖⁻¹ ^ 2 = ∫ z in AC, C * ‖z‖⁻¹ ^ 2 := by
    rw [← hpre, ← measurePreserving_planeToComplex.setIntegral_preimage_emb
      planeToComplex.toHomeomorph.measurableEmbedding (fun z : ℂ ↦ C * ‖z‖⁻¹ ^ 2) AC]
    simp
  have hC_cont : ContinuousOn (fun z : ℂ ↦ C * ‖z‖⁻¹ ^ 2) AC := by
    refine continuousOn_const.mul ((continuous_norm.continuousOn.inv₀ fun z hz ↦ ?_).pow 2)
    have hz_mem : 2 * L ≤ ‖z - 0‖ := hz.1
    rw [sub_zero] at hz_mem
    linarith
  have hAC_closed : IsClosed AC :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hAC_cpt : IsCompact AC :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hAC_closed fun z hz ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hz.2
  have hpolar : ∫ z in AC, C * ‖z‖⁻¹ ^ 2 =
      ∫ r in (2 * L)..R, r • ∫ θ in -π..π, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 :=
    TauCeti.integral_annulus_eq_integral_circleMap (by linarith) hR
      (hC_cont.integrableOn_compact hAC_cpt)
  have hrad : ∫ r in (2 * L)..R, r • ∫ θ in -π..π, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 =
      (4 / Real.pi) * (∫ y, ‖f y‖) ^ 2 * (Real.log R - Real.log (2 * L)) := by
    have hcongr : ∫ r in (2 * L)..R, r • ∫ θ in -π..π, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 =
        ∫ r in (2 * L)..R, (2 * Real.pi * C) * r⁻¹ := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR] at hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hcircle : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
        simp [abs_of_pos hr_pos]
      simp_rw [hcircle, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc (2 * L) R := by
      rw [Set.uIcc_of_le hR, Set.mem_Icc]
      rintro ⟨h1, _⟩
      linarith
    rw [integral_inv h0_notMem, Real.log_div (by linarith) (by linarith)]
    simp only [C]
    field_simp
    ring
  exact hmono.trans (htrans.trans (hpolar.trans hrad)).le

private lemma integral_closedBall_inv_norm_sub_le (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ w in Metric.closedBall z R, (2 * Real.pi * ‖w - z‖)⁻¹ ≤ R := by
  have hset : Metric.closedBall z R = {w : ℂ | 0 ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ R} := by
    ext w
    simp [Metric.mem_closedBall, dist_eq_norm, norm_nonneg]
  rw [hset, ← Complex.integral_comp_polarCoord_symm_Icc
    (fun w : ℂ ↦ (2 * Real.pi * ‖w - z‖)⁻¹) z le_rfl (b := R)]
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 • (2 * Real.pi * ‖(z + Complex.polarCoord.symm p) - z‖)⁻¹
  have hφ_nonneg : ∀ p ∈ Set.Icc (0, -π) (R, π), 0 ≤ φ p := fun p hp ↦ by
    have hp1 : 0 ≤ p.1 := hp.1.1
    dsimp only [φ]
    positivity
  have hφ_le : ∀ p ∈ Set.Icc (0, -π) (R, π), φ p ≤ (2 * Real.pi)⁻¹ := fun p hp ↦ by
    have hp1 : 0 ≤ p.1 := hp.1.1
    have hnorm : ‖(z + Complex.polarCoord.symm p) - z‖ = p.1 := by
      rw [add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_nonneg hp1]
    dsimp only [φ]
    rw [hnorm, smul_eq_mul]
    rcases eq_or_lt_of_le hp1 with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · have hp_ne : p.1 ≠ 0 := hpos.ne'
      field_simp
      exact le_rfl
  have hφ_meas : Measurable φ := by
    dsimp only [φ]
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (2 * Real.pi)⁻¹) (Set.Icc (0, -π) (R, π)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hφ_int : IntegrableOn φ (Set.Icc (0, -π) (R, π)) := by
    refine hconst_int.mono' hφ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    rw [Real.norm_of_nonneg (hφ_nonneg p hp)]
    exact hφ_le p hp
  have hmono : ∫ p in Set.Icc (0, -π) (R, π), φ p ≤
      ∫ _ in Set.Icc (0, -π) (R, π), (2 * Real.pi)⁻¹ :=
    integral_mono_ae hφ_int hconst_int
      ((ae_restrict_mem measurableSet_Icc).mono fun p hp ↦ hφ_le p hp)
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Set.Icc_prod_eq, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  have hnonneg : 0 ≤ (R - 0) * (π - -π) :=
    mul_nonneg (sub_nonneg.mpr hR) (by linarith [Real.pi_pos])
  rw [ENNReal.toReal_ofReal hnonneg]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

private lemma integrableOn_fderiv_kernel_sub_left (z : ℂ) (K : Set ℂ) (hK : IsCompact K) :
    IntegrableOn (fun w : ℂ ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z - w)) K := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.subLeft z
  have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume z
  have himg : IntegrableOn (fderiv ℝ TauCeti.planarNewtonianKernel) (e '' K) :=
    TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
      (hK.image e.continuous)
  exact (hmp.integrableOn_image e.measurableEmbedding).mp himg

private lemma integrableOn_fderiv_kernel_sub_right (z : ℂ) (K : Set ℂ) (hK : IsCompact K) :
    IntegrableOn (fun w : ℂ ↦ fderiv ℝ TauCeti.planarNewtonianKernel (w - z)) K := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-z)
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-z)
  have himg : IntegrableOn (fderiv ℝ TauCeti.planarNewtonianKernel) (e '' K) :=
    TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
      (hK.image e.continuous)
  have heq : (fun w : ℂ ↦ fderiv ℝ TauCeti.planarNewtonianKernel (w - z)) =
      fderiv ℝ TauCeti.planarNewtonianKernel ∘ e :=
    funext fun w ↦ by simp [e, sub_eq_add_neg]
  rw [heq]
  exact (hmp.integrableOn_image e.measurableEmbedding).mp himg

private lemma norm_grad_planarVectorNewtonianPotential_le_of_mem_closedBall
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbound : ∀ y, ‖f y‖ ≤ M) (hsupp : ∀ y, L < ‖y‖ → f y = 0)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * L))
    (i : Fin 2) :
    ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ≤ 3 * L * M := by
  have hc : HasCompactSupport f := hasCompactSupport_of_norm_gt_eq_zero hsupp
  rw [norm_grad_coord_eq_complex hf hc x i]
  let g : ℂ → ℝ := fun w ↦ f (planeToComplex.symm w) i
  set z : ℂ := planeToComplex x
  have hz_norm : ‖z‖ ≤ 2 * L := by
    simpa [z, Metric.mem_closedBall, dist_zero_right] using hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_complex_potential_apply hf hc i z v]
  have hcompl : ∀ w ∈ (Metric.closedBall (0 : ℂ) L)ᶜ,
      fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v * g w = 0 := by
    intro w hw
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have hw' : L < ‖planeToComplex.symm w‖ := by simpa using hw
    simp [g, hsupp _ hw']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hint_ker : IntegrableOn (fun w : ℂ ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z - w))
      (Metric.closedBall (0 : ℂ) L) :=
    integrableOn_fderiv_kernel_sub_left z (Metric.closedBall (0 : ℂ) L)
      (isCompact_closedBall (0 : ℂ) L)
  have hsub : Metric.closedBall (0 : ℂ) L ⊆ Metric.closedBall z (3 * L) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
      _ ≤ L + 2 * L := add_le_add hw hz_norm
      _ = 3 * L := by ring
  have hint_lhs : IntegrableOn
      (fun w : ℂ ↦ ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v * g w‖)
      (Metric.closedBall (0 : ℂ) L) := by
    have h1 : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w)‖ * ‖v‖ * M)
        (Metric.closedBall (0 : ℂ) L) :=
      (hint_ker.norm.mul_const ‖v‖).mul_const M
    have hmeas : AEStronglyMeasurable
        (fun w : ℂ ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v)
        (volume.restrict (Metric.closedBall (0 : ℂ) L)) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        hint_ker.aestronglyMeasurable
    refine h1.mono' ((hmeas.mul
      (contDiff_coord_comp_symm (k := 1) hf i).continuous.aestronglyMeasurable).norm) ?_
    filter_upwards with w
    rw [norm_norm, norm_mul]
    refine mul_le_mul ((fderiv ℝ TauCeti.planarNewtonianKernel (z - w)).le_opNorm v) ?_
      (norm_nonneg _) (by positivity)
    simpa [g] using (PiLp.norm_apply_le (f (planeToComplex.symm w)) i).trans
      (hbound (planeToComplex.symm w))
  have hint_rhs : IntegrableOn (fun w : ℂ ↦ (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹)
      (Metric.closedBall z (3 * L)) := by
    have heq : (fun w : ℂ ↦ (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹) =
        fun w : ℂ ↦ (M * ‖v‖) * ‖fderiv ℝ TauCeti.planarNewtonianKernel (w - z)‖ := by
      ext w
      rw [TauCeti.norm_fderiv_planarNewtonianKernel]
    rw [heq]
    exact (integrableOn_fderiv_kernel_sub_right z (Metric.closedBall z (3 * L))
      (isCompact_closedBall z (3 * L))).norm.const_mul (M * ‖v‖)
  have hpt : ∀ w ∈ Metric.closedBall (0 : ℂ) L,
      ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v * g w‖ ≤
        (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹ := by
    intro w _
    rw [norm_mul]
    have h1 : ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v‖ ≤
        (2 * Real.pi * ‖w - z‖)⁻¹ * ‖v‖ := by
      refine ((fderiv ℝ TauCeti.planarNewtonianKernel (z - w)).le_opNorm v).trans ?_
      rw [TauCeti.norm_fderiv_planarNewtonianKernel, norm_sub_rev]
    have h2 : ‖g w‖ ≤ M := by
      simpa [g] using (PiLp.norm_apply_le (f (planeToComplex.symm w)) i).trans
        (hbound (planeToComplex.symm w))
    calc ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v‖ * ‖g w‖
        ≤ ((2 * Real.pi * ‖w - z‖)⁻¹ * ‖v‖) * M :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹ := by ring
  calc ‖∫ w in Metric.closedBall (0 : ℂ) L,
          fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v * g w‖
      ≤ ∫ w in Metric.closedBall (0 : ℂ) L,
          ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - w) v * g w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in Metric.closedBall (0 : ℂ) L,
          (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹ :=
        setIntegral_mono_on hint_lhs (hint_rhs.mono_set hsub) measurableSet_closedBall hpt
    _ ≤ ∫ w in Metric.closedBall z (3 * L),
          (M * ‖v‖) * (2 * Real.pi * ‖w - z‖)⁻¹ :=
        setIntegral_mono_set hint_rhs (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
    _ = (M * ‖v‖) * ∫ w in Metric.closedBall z (3 * L), (2 * Real.pi * ‖w - z‖)⁻¹ :=
        integral_const_mul _ _
    _ ≤ (M * ‖v‖) * (3 * L) :=
        mul_le_mul_of_nonneg_left (integral_closedBall_inv_norm_sub_le z (by positivity))
          (by positivity)
    _ = (3 * L * M) * ‖v‖ := by ring

/-- Near-field local `L²(closedBall 0 (2 * L))`-gradient bound for `planarVectorNewtonianPotential`:
when `f` is `C¹`, `0 ≤ L`, `0 ≤ M`, `‖f y‖ ≤ M` everywhere, and `f` vanishes outside
`closedBall 0 L`,
`∫ x in closedBall 0 (2 * L), ∑ᵢ ‖∇ (planarVectorNewtonianPotential f · i) x‖² ≤ 128 π L⁴ M²`. -/
theorem integral_closedBall_grad_sq_planarVectorNewtonianPotential_le
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbound : ∀ y, ‖f y‖ ≤ M) (hsupp : ∀ y, L < ‖y‖ → f y = 0) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * L),
        (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
      128 * Real.pi * L ^ 4 * M ^ 2 := by
  have hc : HasCompactSupport f := hasCompactSupport_of_norm_gt_eq_zero hsupp
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (2 * L)
  have hg_int : IntegrableOn
      (fun x ↦ ∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) B :=
    (continuous_sum_norm_grad_sq hf hc).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * L))
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 32 * L ^ 2 * M ^ 2) B :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall 0 (2 * L))
  have hmono : ∫ x in B,
      (∑ i : Fin 2, ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2) ≤
      ∫ _ in B, (32 * L ^ 2 * M ^ 2) := by
    refine setIntegral_mono_on hg_int hconst_int measurableSet_closedBall fun x hx ↦ ?_
    have hterm : ∀ i : Fin 2,
        ‖∇ (fun y ↦ planarVectorNewtonianPotential f y i) x‖ ^ 2 ≤ (4 * L * M) ^ 2 := fun i ↦ by
      have h1 := norm_grad_planarVectorNewtonianPotential_le_of_mem_closedBall hf hL hM hbound
        hsupp hx i
      have h2 : 3 * L * M ≤ 4 * L * M := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have hsum := add_le_add (hterm 0) (hterm 1)
    simp only [Fin.sum_univ_two]
    linarith
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_plane 0 (by positivity)]
  ring

end PaperLib.Elasticity

end
