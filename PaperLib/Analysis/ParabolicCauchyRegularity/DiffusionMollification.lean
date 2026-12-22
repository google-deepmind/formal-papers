/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicHolderDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.Matrix.NormInterop.EuclideanWithLpNormBridge
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Spatial Bump Mollification of Uniformly Elliptic Diffusion Matrices

Spatial bump mollification `ρ_normed * M` for matrix fields
`M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` and arbitrary smooth bumps
`ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))`: differentiation under the convolution integral,
preservation of symmetry, uniform ellipticity, and `ρ`-independent first- and second-order spatial
derivative bounds, quantitative `O(ρ.rOut)` approximation in `C⁰` and `C¹`, and parameter-dependent
corollaries yielding `HolderSpace α` divergence-form parabolic coefficients `(a, b, ∂_k a, ∂_k b)`
along Lipschitz parameter curves for any `α ≤ 1`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.PDE.mollifierBump`: canonical smooth bump centered at `0` with inner radius `ε / 2` and
  outer radius `ε`.
- `PaperLib.PDE.mollifyDiffusionEntry`, `PaperLib.PDE.mollifyDiffusion`: spatial bump mollification
  of a matrix field `M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` against an arbitrary
  smooth bump `ρ`.
- `PaperLib.PDE.DiffusionBoundsOn`: uniform ellipticity, symmetry, smoothness, and derivative
  bounds on a compact convex parameter subset `K ⊆ U`.
- `PaperLib.PDE.MollifiedParabolicCoeffs`: bundled `HolderSpace α` divergence-form parabolic
  coefficients `(a, b)` and their first spatial coordinate derivatives `(da, db)` along a curve.

## Main results

- `PaperLib.PDE.mollifyDiffusion_isSymm`, `PaperLib.PDE.mollifyDiffusion_elliptic`,
  `PaperLib.PDE.mollifyDiffusionEntry_contDiff`, `PaperLib.PDE.mollifyDiffusionEntry_abs_le`,
  `PaperLib.PDE.mollifyDiffusionEntry_fderiv_eq_conv`,
  `PaperLib.PDE.mollifyDiffusionEntry_fderiv_fderiv_eq_conv`,
  `PaperLib.PDE.mollifyDiffusionEntry_abs_fderiv_le`,
  `PaperLib.PDE.mollifyDiffusionEntry_abs_fderiv_fderiv_le`,
  `PaperLib.PDE.mollifyDiffusionEntry_approx_le`,
  `PaperLib.PDE.mollifyDiffusionEntry_fderiv_approx_le`,
  `PaperLib.PDE.mollifyDiffusionEntry_sub_le`: preservation of symmetry, ellipticity, smoothness,
  right-differentiation identities, uniform derivative bounds, `O(ρ.rOut)` approximation, and
  stability for spatial matrix fields.
- `PaperLib.PDE.exists_diffusionBoundsOn`,
  `PaperLib.PDE.DiffusionBoundsOn.mollifyDiffusion_elliptic`,
  `PaperLib.PDE.DiffusionBoundsOn.mollifyDiffusionEntry_param_sub_le`,
  `PaperLib.PDE.exists_mollifiedParabolicCoeffs`: compact-subset parameter-family corollaries and
  existence of bundled `HolderSpace α` coefficients along Lipschitz parameter curves.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS, 1996,
  DOI:10.1090/gsm/012.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI:10.1007/978-3-642-61497-2.
- L. C. Evans, *Partial Differential Equations*, AMS, 2010, DOI:10.1090/gsm/019.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI:10.1007/978-3-642-61798-0.
-/

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.ParabolicCauchyRegularity
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.PDE
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal InnerProductSpace NNReal

/-! ### Spatial bump mollification of matrix fields -/

section SpatialMollification

/-- Canonical smooth bump centered at `0` with inner radius `ε / 2` and outer radius `ε`. -/
public def mollifierBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self hε

/-- Inner radius of `mollifierBump d hε` equals `ε / 2`. -/
@[simp]
public theorem mollifierBump_rIn (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (mollifierBump d hε).rIn = ε / 2 := by
  simp [mollifierBump]

/-- Outer radius of `mollifierBump d hε` equals `ε`. -/
@[simp]
public theorem mollifierBump_rOut (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (mollifierBump d hε).rOut = ε := by
  simp [mollifierBump]

/-- Spatially mollified entry `(ρ_normed * M^{ij})(v)` of a matrix field
`M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
public def mollifyDiffusionEntry {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ M w i j)) v

/-- Spatially mollified diffusion matrix `(ρ_normed * M)(v)` of a matrix field
`M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
public def mollifyDiffusion {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ mollifyDiffusionEntry ρ M i j v

/-- Entrywise evaluation of `mollifyDiffusion` equals `mollifyDiffusionEntry`. -/
@[simp]
public theorem mollifyDiffusion_apply {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    mollifyDiffusion ρ M v i j = mollifyDiffusionEntry ρ M i j v := by
  rw [mollifyDiffusion, Matrix.of_apply]

private theorem fderiv_normed_convolution_apply {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) v h =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ f w h) v := by
  have hiter := congrFun (ρ.iteratedFDeriv_normed_convolution (μ := volume) hf (k := 1) le_rfl) v
  have happ := congrArg (fun L ↦ L ![h]) hiter
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at happ
  rw [happ]
  have hint : Integrable (fun z ↦ ρ.normed volume z • iteratedFDeriv ℝ 1 f (v - z)) volume :=
    (ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
      (hf.continuous_iteratedFDeriv (by simp)) v).integrable
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![h]) hint
  simpa [convolution_def, iteratedFDeriv_one_apply] using hcomm.symm

/-- Spatial bump mollification preserves matrix symmetry. -/
public theorem mollifyDiffusion_isSymm {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ w, (M w).IsSymm) (v : EuclideanSpace ℝ (Fin d)) :
    (mollifyDiffusion ρ M v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mollifyDiffusion, Matrix.of_apply, mollifyDiffusionEntry]
  have hfun : (fun w ↦ M w j i) = fun w ↦ M w i j := funext fun w ↦
    congrFun (congrFun (hSymm w) i) j
  rw [hfun]

/-- Spatial bump mollification preserves uniform lower and upper quadratic-form ellipticity
bounds `(lam, Lam)` for continuous matrix fields. -/
public theorem mollifyDiffusion_elliptic {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : ∀ i j, Continuous (fun w ↦ M w i j))
    {lam Lam : ℝ}
    (hell : ∀ w ξ,
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((M w).toEuclideanLin ξ) ∧
      inner ℝ ξ ((M w).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2)
    (v ξ : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((mollifyDiffusion ρ M v).toEuclideanLin ξ) ∧
    inner ℝ ξ ((mollifyDiffusion ρ M v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2 := by
  have hint : ∀ i j, Integrable (fun z ↦ ρ.normed volume z * M (v - z) i j) volume :=
    fun i j ↦ ((ρ.hasCompactSupport_normed).convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
      (hM_cont i j) v).integrable
  have hterm_int : ∀ i j,
      Integrable (fun z ↦ ρ.normed volume z * (M (v - z) i j * ξ j * ξ i)) volume :=
    fun i j ↦ (((hint i j).mul_const (ξ j)).mul_const (ξ i)).congr
      (Eventually.of_forall fun z ↦ by ring)
  have hquad_eq : inner ℝ ξ ((mollifyDiffusion ρ M v).toEuclideanLin ξ) =
      ∫ z, ρ.normed volume z * inner ℝ ξ ((M (v - z)).toEuclideanLin ξ) := by
    have hinner : ∀ w, inner ℝ ξ ((M w).toEuclideanLin ξ) =
        ∑ i, ∑ j, M w i j * ξ j * ξ i := fun w ↦ by
      rw [PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
    simp_rw [hinner]
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
      mollifyDiffusion, Matrix.of_apply, mollifyDiffusionEntry, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, Finset.sum_mul]
    have hpull : ∀ i j : Fin d,
        (∫ z, ρ.normed volume z * M (v - z) i j) * ξ j * ξ i =
          ∫ z, ρ.normed volume z * (M (v - z) i j * ξ j * ξ i) := fun i j ↦ by
      rw [← integral_mul_const, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    have hsum1 : ∑ i : Fin d, ∑ j : Fin d,
          (∫ z, ρ.normed volume z * M (v - z) i j) * ξ j * ξ i =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ z, ρ.normed volume z * (M (v - z) i j * ξ j * ξ i) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpull i j
    rw [hsum1]
    have hinner_sum : ∀ i : Fin d,
        ∑ j : Fin d, ∫ z, ρ.normed volume z * (M (v - z) i j * ξ j * ξ i) =
          ∫ z, ∑ j : Fin d, ρ.normed volume z * (M (v - z) i j * ξ j * ξ i) := fun i ↦
      (integral_finsetSum _ fun j _ ↦ hterm_int i j).symm
    simp_rw [hinner_sum]
    rw [← integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Finset.mul_sum]
  have hint_quad : Integrable
      (fun z ↦ ρ.normed volume z * inner ℝ ξ ((M (v - z)).toEuclideanLin ξ)) volume := by
    have hinner : (fun z ↦ ρ.normed volume z * inner ℝ ξ ((M (v - z)).toEuclideanLin ξ)) =
        fun z ↦ ∑ i, ∑ j, ρ.normed volume z * (M (v - z) i j * ξ j * ξ i) :=
      funext fun z ↦ by
        rw [PiLp.inner_apply]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
          conj_trivial, Finset.sum_mul, Finset.mul_sum]
    rw [hinner]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int i j
  rw [hquad_eq]
  constructor
  · calc lam * ‖ξ‖ ^ 2
        = ∫ z, ρ.normed volume z * (lam * ‖ξ‖ ^ 2) := by
          rw [integral_mul_const, ρ.integral_normed, one_mul]
      _ ≤ ∫ z, ρ.normed volume z * inner ℝ ξ ((M (v - z)).toEuclideanLin ξ) :=
          integral_mono (ρ.integrable_normed.mul_const _) hint_quad fun z ↦
            mul_le_mul_of_nonneg_left (hell (v - z) ξ).1 (ρ.nonneg_normed z)
  · calc ∫ z, ρ.normed volume z * inner ℝ ξ ((M (v - z)).toEuclideanLin ξ)
        ≤ ∫ z, ρ.normed volume z * (Lam * ‖ξ‖ ^ 2) :=
          integral_mono hint_quad (ρ.integrable_normed.mul_const _) fun z ↦
            mul_le_mul_of_nonneg_left (hell (v - z) ξ).2 (ρ.nonneg_normed z)
      _ = Lam * ‖ξ‖ ^ 2 := by rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- Spatial `C^∞` smoothness of `mollifyDiffusionEntry ρ M i j` for any locally integrable
entry `w ↦ M w i j`. -/
public theorem mollifyDiffusionEntry_contDiff {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hloc : LocallyIntegrable (fun w ↦ M w i j) volume) :
    ContDiff ℝ ∞ (mollifyDiffusionEntry ρ M i j) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed (n := ⊤)) hloc

/-- Uniform entrywise bound `|mollifyDiffusionEntry ρ M i j v| ≤ Lam` preserved by spatial
bump mollification. -/
public theorem mollifyDiffusionEntry_abs_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d} {Lam : ℝ}
    (hbound : ∀ w, |M w i j| ≤ Lam) (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ M i j v| ≤ Lam := by
  have h := ρ.norm_normed_convolution_le (μ := volume)
    (g := fun w ↦ M w i j) (M := Lam)
    (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hbound w) v
  simpa [mollifyDiffusionEntry, Real.norm_eq_abs] using h

/-- The first directional derivative of `mollifyDiffusionEntry ρ M i j` equals the bump
convolution of the directional derivative of `M · i j`. -/
public theorem mollifyDiffusionEntry_fderiv_eq_conv {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcd : ContDiff ℝ 1 (fun w ↦ M w i j))
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyDiffusionEntry ρ M i j) v h =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ (fun u ↦ M u i j) w h) v :=
  fderiv_normed_convolution_apply ρ hcd v h

/-- The iterated directional derivative of `mollifyDiffusionEntry ρ M i j` along `(h₁, h₂)` equals
the bump convolution of the corresponding second directional derivative of `M · i j`. -/
public theorem mollifyDiffusionEntry_fderiv_fderiv_eq_conv {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcd : ContDiff ℝ 2 (fun w ↦ M w i j))
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ M i j) w h₁) v h₂ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ M u' i j) u h₁) w h₂) v := by
  have hfun : (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ M i j) w h₁) =
      ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ (fun u ↦ M u i j) w h₁ :=
    funext fun w ↦ mollifyDiffusionEntry_fderiv_eq_conv ρ (hcd.of_le one_le_two) w h₁
  rw [hfun]
  have hf1 : ContDiff ℝ 1 (fun w ↦ fderiv ℝ (fun u ↦ M u i j) w h₁) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact fderiv_normed_convolution_apply ρ hf1 v h₂

/-- The first directional derivative of `mollifyDiffusionEntry ρ M i j` equals the convolution of
the directional derivative of `ρ.normed volume` with `M · i j`. -/
public theorem mollifyDiffusionEntry_fderiv_eq_left {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hloc : LocallyIntegrable (fun w ↦ M w i j) volume)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyDiffusionEntry ρ M i j) v h =
      ((fun w ↦ fderiv ℝ (ρ.normed volume) w h)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ M w i j)) v := by
  have hfun : mollifyDiffusionEntry ρ M i j =
      (fun w ↦ M w i j) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume := by
    ext w; rw [mollifyDiffusionEntry, ← convolution_flip]
  rw [hfun]
  have h1 := (ρ.hasCompactSupport_normed (μ := volume)).fderiv_convolution_right_apply
    (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ).flip hloc (ρ.contDiff_normed (n := 1)) v h
  rw [h1, convolution_flip]

/-- The iterated directional derivative of `mollifyDiffusionEntry ρ M i j` along `(h₁, h₂)` equals
the convolution of the iterated directional derivative of `ρ.normed volume` with `M · i j`. -/
public theorem mollifyDiffusionEntry_fderiv_fderiv_eq_left {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hloc : LocallyIntegrable (fun w ↦ M w i j) volume)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ M i j) w h₁) v h₂ =
      ((fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (ρ.normed volume) u h₁) w h₂)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ M w i j)) v := by
  let κ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ fderiv ℝ (ρ.normed volume) u h₁
  have hfun : (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ M i j) w h₁) =
      (fun w ↦ M w i j) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] κ₁ := by
    ext w
    rw [mollifyDiffusionEntry_fderiv_eq_left ρ hloc w h₁, ← convolution_flip]
  have hκ₁_cd : ContDiff ℝ 1 κ₁ :=
    ((ρ.contDiff_normed (n := ⊤)).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hκ₁_supp : HasCompactSupport κ₁ :=
    ((ρ.hasCompactSupport_normed (μ := volume)).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L h₁) rfl
  rw [hfun]
  have h1 := hκ₁_supp.fderiv_convolution_right_apply (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hloc hκ₁_cd v h₂
  rw [h1, convolution_flip]

/-- Bump-independent bound on first spatial derivatives of `mollifyDiffusionEntry ρ M i j`. -/
public theorem mollifyDiffusionEntry_abs_fderiv_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcd : ContDiff ℝ 1 (fun w ↦ M w i j)) {C : ℝ}
    (hD : ∀ w, ‖fderiv ℝ (fun u ↦ M u i j) w‖ ≤ C)
    (v h : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (mollifyDiffusionEntry ρ M i j) v h| ≤ C * ‖h‖ := by
  rw [mollifyDiffusionEntry_fderiv_eq_conv ρ hcd v h]
  have h1 := ρ.norm_normed_convolution_le (μ := volume)
    (g := fun w ↦ fderiv ℝ (fun u ↦ M u i j) w h) (M := C * ‖h‖)
    (Eventually.of_forall fun w ↦ ((fderiv ℝ (fun u ↦ M u i j) w).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hD w) (norm_nonneg h))) v
  simpa [Real.norm_eq_abs] using h1

/-- Bump-independent bound on second spatial derivatives of `mollifyDiffusionEntry ρ M i j`. -/
public theorem mollifyDiffusionEntry_abs_fderiv_fderiv_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcd : ContDiff ℝ 2 (fun w ↦ M w i j)) {C₂ : ℝ}
    (hD₂ : ∀ w, ‖iteratedFDeriv ℝ 2 (fun u ↦ M u i j) w‖ ≤ C₂)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ M i j) w h₁) v h₂| ≤
      C₂ * ‖h₁‖ * ‖h₂‖ := by
  rw [mollifyDiffusionEntry_fderiv_fderiv_eq_conv ρ hcd v h₁ h₂]
  have h1 := ρ.norm_normed_convolution_le (μ := volume)
    (g := fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ M u' i j) u h₁) w h₂)
    (M := C₂ * ‖h₁‖ * ‖h₂‖)
    (Eventually.of_forall fun w ↦ by
      have hd : HasFDerivAt (fun u ↦ fderiv ℝ (fun u' ↦ M u' i j) u h₁)
          ((ContinuousLinearMap.apply ℝ ℝ h₁).comp
            (fderiv ℝ (fderiv ℝ (fun u' ↦ M u' i j)) w)) w := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℝ ℝ h₁).hasFDerivAt.comp w
            ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w).hasFDerivAt
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      calc ‖fderiv ℝ (fderiv ℝ (fun u' ↦ M u' i j)) w h₂ h₁‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fun u' ↦ M u' i j)) w‖ * ‖h₂‖ * ‖h₁‖ :=
            (fderiv ℝ (fderiv ℝ (fun u' ↦ M u' i j)) w).le_opNorm₂ h₂ h₁
        _ = ‖iteratedFDeriv ℝ 2 (fun u' ↦ M u' i j) w‖ * ‖h₁‖ * ‖h₂‖ := by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; ring
        _ ≤ C₂ * ‖h₁‖ * ‖h₂‖ := by gcongr; exact hD₂ w) v
  simpa [Real.norm_eq_abs] using h1

/-- Uniform `O(ρ.rOut)` approximation of a Lipschitz continuous entry `M · i j` by
`mollifyDiffusionEntry ρ M i j`. -/
public theorem mollifyDiffusionEntry_approx_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcont : Continuous (fun w ↦ M w i j)) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ w u, |M w i j - M u i j| ≤ C * ‖w - u‖) (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ M i j v - M v i j| ≤ C * ρ.rOut := by
  have h1 := ρ.dist_normed_convolution_le (μ := volume) hcont.aestronglyMeasurable
    (x₀ := v) (ε := C * ρ.rOut) fun w hw ↦ by
      rw [Real.dist_eq]
      have hdist : ‖w - v‖ ≤ ρ.rOut := by
        simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw).le
      exact (hlip w v).trans (mul_le_mul_of_nonneg_left hdist hC)
  simpa [mollifyDiffusionEntry, Real.dist_eq] using h1

/-- Uniform `O(ρ.rOut)` approximation of first coordinate partial derivatives of `M · i j` by
those of `mollifyDiffusionEntry ρ M i j`. -/
public theorem mollifyDiffusionEntry_fderiv_approx_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j k : Fin d}
    (hcd : ContDiff ℝ 1 (fun w ↦ M w i j)) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hlip : ∀ w u,
      |fderiv ℝ (fun x ↦ M x i j) w (EuclideanSpace.single k 1) -
        fderiv ℝ (fun x ↦ M x i j) u (EuclideanSpace.single k 1)| ≤ C₂ * ‖w - u‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (mollifyDiffusionEntry ρ M i j) v (EuclideanSpace.single k 1) -
      fderiv ℝ (fun u ↦ M u i j) v (EuclideanSpace.single k 1)| ≤ C₂ * ρ.rOut := by
  rw [mollifyDiffusionEntry_fderiv_eq_conv ρ hcd v (EuclideanSpace.single k 1)]
  have hcont : Continuous
      (fun w ↦ fderiv ℝ (fun u ↦ M u i j) w (EuclideanSpace.single k 1)) :=
    (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 := ρ.dist_normed_convolution_le (μ := volume) hcont.aestronglyMeasurable
    (x₀ := v) (ε := C₂ * ρ.rOut) fun w hw ↦ by
      rw [Real.dist_eq]
      have hdist : ‖w - v‖ ≤ ρ.rOut := by
        simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw).le
      exact (hlip w v).trans (mul_le_mul_of_nonneg_left hdist hC₂)
  simpa [Real.dist_eq] using h1

/-- Stability of spatial bump mollification under uniform entrywise perturbations of matrix
fields. -/
public theorem mollifyDiffusionEntry_sub_le {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {M₁ M₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {i j : Fin d}
    (hcont₁ : Continuous (fun w ↦ M₁ w i j)) (hcont₂ : Continuous (fun w ↦ M₂ w i j))
    {δ : ℝ} (hδ : ∀ w, |M₁ w i j - M₂ w i j| ≤ δ) (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ M₁ i j v - mollifyDiffusionEntry ρ M₂ i j v| ≤ δ := by
  have hi1 : Integrable (fun z ↦ ρ.normed volume z * M₁ (v - z) i j) volume :=
    ((ρ.hasCompactSupport_normed).convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
      hcont₁ v).integrable
  have hi2 : Integrable (fun z ↦ ρ.normed volume z * M₂ (v - z) i j) volume :=
    ((ρ.hasCompactSupport_normed).convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
      hcont₂ v).integrable
  have hsub : mollifyDiffusionEntry ρ M₁ i j v - mollifyDiffusionEntry ρ M₂ i j v =
      ∫ z, ρ.normed volume z * (M₁ (v - z) i j - M₂ (v - z) i j) := by
    simp only [mollifyDiffusionEntry, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∫ z, ρ.normed volume z * (M₁ (v - z) i j - M₂ (v - z) i j)‖
      ≤ ∫ z, ρ.normed volume z * δ := by
        refine norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const _)
          (Eventually.of_forall fun z ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed z), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hδ (v - z)) (ρ.nonneg_normed z)
    _ = δ := by rw [integral_mul_const, ρ.integral_normed, one_mul]

end SpatialMollification

/-! ### Compact-subset parameter-family bounds and curve corollaries -/

section ParameterFamilies

/-- Uniform ellipticity, symmetry, smoothness, and bounded-derivative constants of a
parameter-dependent diffusion family `A` on a compact convex subset `K ⊆ U`. -/
public structure DiffusionBoundsOn {d m : ℕ} (U K : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (lam Lam C_A : ℝ) : Prop where
  /-- The diffusion family `A` is uniformly elliptic on `U`. -/
  isElliptic : IsUniformlyEllipticDiffusion U A
  /-- The parameter subset `K` is contained in `U`. -/
  subset : K ⊆ U
  /-- The parameter subset `K` is compact. -/
  isCompact : IsCompact K
  /-- The parameter subset `K` is convex. -/
  convex : Convex ℝ K
  /-- Positivity of the lower ellipticity constant `lam`. -/
  lam_pos : 0 < lam
  /-- Ordering `lam ≤ Lam` between the lower and upper ellipticity constants. -/
  lam_le_Lam : lam ≤ Lam
  /-- Nonnegativity of the derivative bound `C_A`. -/
  C_A_nonneg : 0 ≤ C_A
  /-- Uniform lower and upper quadratic-form ellipticity bounds on `K × ℝ^d`. -/
  elliptic : ∀ z ∈ K, ∀ v ξ,
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A z v).toEuclideanLin ξ) ∧
    inner ℝ ξ ((A z v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2
  /-- Uniform `C_A` bounds on first spatial, first parameter, and second spatial derivatives of
  each entry `A z v i j` for `z ∈ K` and `v ∈ ℝ^d`. -/
  deriv_bounds : ∀ i j, ∀ z ∈ K, ∀ v,
    ‖fderiv ℝ (fun w ↦ A z w i j) v‖ ≤ C_A ∧
    ‖fderiv ℝ (fun u ↦ A u v i j) z‖ ≤ C_A ∧
    ‖iteratedFDeriv ℝ 2 (fun w ↦ A z w i j) v‖ ≤ C_A

/-- Extract packaged ellipticity and derivative constants `DiffusionBoundsOn` for a uniformly
elliptic diffusion family `A` on any compact convex subset `K ⊆ U`. -/
public theorem exists_diffusionBoundsOn {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUniformlyEllipticDiffusion U A) (hKU : K ⊆ U) (hK : IsCompact K)
    (hconv : Convex ℝ K) :
    ∃ lam Lam C_A : ℝ, DiffusionBoundsOn U K A lam Lam C_A := by
  obtain ⟨lam, Lam, hlam, hle, hell⟩ := hA.2.2.1 K hKU hK
  obtain ⟨C_A, hCA0, hCA⟩ := hA.2.2.2 K hKU hK
  exact ⟨lam, Lam, C_A, ⟨hA, hKU, hK, hconv, hlam, hle, hCA0, hell, hCA⟩⟩

/-- Positivity of the upper ellipticity constant `Lam` from `0 < lam ≤ Lam`. -/
public theorem DiffusionBoundsOn.Lam_pos {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) : 0 < Lam :=
  lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam

/-- For each fixed parameter `z ∈ K`, every entry `w ↦ A z w i j` is `C^∞` in space. -/
public theorem DiffusionBoundsOn.contDiff_space {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d) :
    ContDiff ℝ ∞ (fun w ↦ A z w i j) :=
  (hB.isElliptic.2.1 i j).comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun w ↦ ⟨hB.subset hz, mem_univ w⟩

/-- Operator-norm bound `‖A(z, v) ξ‖ ≤ Lam * ‖ξ‖` for symmetric uniformly elliptic `A` with
`z ∈ K`. -/
public theorem DiffusionBoundsOn.norm_toEuclideanLin_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (v ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(A z v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖ := by
  have hM : (A z v).IsSymm := hB.isElliptic.isSymm (hB.subset hz) v
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin d),
      inner ℝ x ((A z v).toEuclideanLin y) = inner ℝ ((A z v).toEuclideanLin x) y := fun x y ↦ by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A z v j i = A z v i j from congrFun (congrFun hM i) j]; ring
  set w := (A z v).toEuclideanLin ξ
  have hquad : ∀ ζ, 0 ≤ inner ℝ ζ ((A z v).toEuclideanLin ζ) ∧
      inner ℝ ζ ((A z v).toEuclideanLin ζ) ≤ Lam * ‖ζ‖ ^ 2 := fun ζ ↦
    ⟨le_trans (mul_nonneg hB.lam_pos.le (sq_nonneg ‖ζ‖)) (hB.elliptic z hz v ζ).1,
      (hB.elliptic z hz v ζ).2⟩
  have hdisc : (2 * inner ℝ ξ ((A z v).toEuclideanLin w)) ^ 2 -
      4 * inner ℝ w ((A z v).toEuclideanLin w) * inner ℝ ξ ((A z v).toEuclideanLin ξ) ≤ 0 := by
    have hpoly : ∀ t : ℝ, 0 ≤ inner ℝ w ((A z v).toEuclideanLin w) * (t * t) +
        (2 * inner ℝ ξ ((A z v).toEuclideanLin w)) * t +
        inner ℝ ξ ((A z v).toEuclideanLin ξ) := fun t ↦ by
      have h0 := (hquad (ξ + t • w)).1
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm ((A z v).toEuclideanLin ξ) w, ← hsymm] at h0
      linarith
    exact discrim_le_zero hpoly
  have hcs : (‖w‖ ^ 2) ^ 2 ≤
      inner ℝ ξ ((A z v).toEuclideanLin ξ) * inner ℝ w ((A z v).toEuclideanLin w) := by
    rw [← real_inner_self_eq_norm_sq, ← hsymm]; linarith
  have hprod : inner ℝ ξ ((A z v).toEuclideanLin ξ) * inner ℝ w ((A z v).toEuclideanLin w) ≤
      (Lam * ‖ξ‖ ^ 2) * (Lam * ‖w‖ ^ 2) :=
    mul_le_mul (hquad ξ).2 (hquad w).2 (hquad w).1 (mul_nonneg hB.Lam_pos.le (sq_nonneg ‖ξ‖))
  have hsq : ‖w‖ ^ 2 ≤ (Lam * ‖ξ‖) ^ 2 := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; simp [sq_nonneg]
    · exact le_of_mul_le_mul_right (by nlinarith) (sq_pos_of_ne_zero hw0)
  nlinarith [norm_nonneg w, mul_nonneg hB.Lam_pos.le (norm_nonneg ξ)]

/-- Uniform entrywise bound `|A z v i j| ≤ Lam` for `z ∈ K` and `v ∈ ℝ^d`. -/
public theorem DiffusionBoundsOn.abs_entry_le {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |A z v i j| ≤ Lam :=
  EuclideanSpace.WithLpInterop.entry_abs_le_of_toEuclideanLin_le
    (hB.norm_toEuclideanLin_le hz v) i j

/-- Global spatial Lipschitz bound `|A z v i j - A z w i j| ≤ C_A * ‖v - w‖` for `z ∈ K`. -/
public theorem DiffusionBoundsOn.abs_sub_space_le {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    |A z v i j - A z w i j| ≤ C_A * ‖v - w‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun u ↦ A z u i j)
    (fun u _ ↦ (hB.contDiff_space hz i j).differentiable (by simp) u)
    (fun u _ ↦ (hB.deriv_bounds i j z hz u).1)
    convex_univ (mem_univ w) (mem_univ v)
  simpa [Real.norm_eq_abs] using this

/-- Parameter Lipschitz bound `|A z₁ v i j - A z₂ v i j| ≤ C_A * ‖z₁ - z₂‖` on convex `K ⊆ U`
when `U` is open. -/
public theorem DiffusionBoundsOn.abs_sub_param_le {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (hU_open : IsOpen U) {z₁ z₂ : EuclideanSpace ℝ (Fin m)} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K)
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    |A z₁ v i j - A z₂ v i j| ≤ C_A * ‖z₁ - z₂‖ := by
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (fun u ↦ A u v i j) z := fun z hz ↦ by
    have hcd : ContDiffOn ℝ ∞ (fun u ↦ A u v i j) U :=
      (hB.isElliptic.2.1 i j).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun u hu ↦ ⟨hu, mem_univ v⟩
    exact (hcd.contDiffAt (hU_open.mem_nhds (hB.subset hz))).differentiableAt (by simp)
  have := hB.convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz ↦ (hB.deriv_bounds i j z hz v).2.1) hz₂ hz₁
  simpa [Real.norm_eq_abs] using this

/-- Global spatial Lipschitz bound `|∂_k A(z, v)_{ij} - ∂_k A(z, w)_{ij}| ≤ C_A * ‖v - w‖` on the
first coordinate derivatives for `z ∈ K`. -/
public theorem DiffusionBoundsOn.abs_fderiv_sub_space_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j k : Fin d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun u ↦ A z u i j) v (EuclideanSpace.single k 1) -
      fderiv ℝ (fun u ↦ A z u i j) w (EuclideanSpace.single k 1)| ≤ C_A * ‖v - w‖ := by
  have hcd := hB.contDiff_space hz i j
  have h1 : ContDiff ℝ 1 (fun u ↦ fderiv ℝ (fun u' ↦ A z u' i j) u (EuclideanSpace.single k 1)) :=
    (hcd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hbound : ∀ u, ‖fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ A z u'' i j) u'
      (EuclideanSpace.single k 1)) u‖ ≤ C_A := fun u ↦ by
    have hd : HasFDerivAt
        (fun u' ↦ fderiv ℝ (fun u'' ↦ A z u'' i j) u' (EuclideanSpace.single k 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ (fun u'' ↦ A z u'' i j)) u)) u := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp u
          ((hcd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero u).hasFDerivAt
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hB.C_A_nonneg fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hnorm1 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    calc ‖fderiv ℝ (fderiv ℝ (fun u'' ↦ A z u'' i j)) u h (EuclideanSpace.single k 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fun u'' ↦ A z u'' i j)) u‖ * ‖h‖ *
            ‖EuclideanSpace.single k (1 : ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ (fun u'' ↦ A z u'' i j)) u).le_opNorm₂ _ _
      _ = ‖iteratedFDeriv ℝ 2 (fun u'' ↦ A z u'' i j) u‖ * ‖h‖ := by
          rw [hnorm1, mul_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      _ ≤ C_A * ‖h‖ := mul_le_mul_of_nonneg_right (hB.deriv_bounds i j z hz u).2.2 (norm_nonneg h)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun u _ ↦ h1.differentiable one_ne_zero u) (fun u _ ↦ hbound u)
    convex_univ (mem_univ w) (mem_univ v)
  simpa [Real.norm_eq_abs] using this

/-- Symmetry of the spatially mollified diffusion matrix for a parameter `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusion_isSymm {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (v : EuclideanSpace ℝ (Fin d)) :
    (mollifyDiffusion ρ (A z) v).IsSymm :=
  PaperLib.PDE.mollifyDiffusion_isSymm ρ (fun w ↦ hB.isElliptic.isSymm (hB.subset hz) w) v

/-- Uniform ellipticity of the spatially mollified diffusion matrix for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusion_elliptic {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (v ξ : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((mollifyDiffusion ρ (A z) v).toEuclideanLin ξ) ∧
    inner ℝ ξ ((mollifyDiffusion ρ (A z) v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2 :=
  PaperLib.PDE.mollifyDiffusion_elliptic ρ (fun i j ↦ (hB.contDiff_space hz i j).continuous)
    (hB.elliptic z hz) v ξ

/-- Spatial `C^∞` smoothness of `mollifyDiffusionEntry ρ (A z) i j` for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_contDiff {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d) :
    ContDiff ℝ ∞ (mollifyDiffusionEntry ρ (A z) i j) :=
  PaperLib.PDE.mollifyDiffusionEntry_contDiff ρ
    (hB.contDiff_space hz i j).continuous.locallyIntegrable

/-- Uniform entrywise bound `|mollifyDiffusionEntry ρ (A z) i j v| ≤ Lam` for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_abs_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ (A z) i j v| ≤ Lam :=
  PaperLib.PDE.mollifyDiffusionEntry_abs_le ρ (fun w ↦ hB.abs_entry_le hz w i j) v

/-- First directional spatial derivative of `mollifyDiffusionEntry ρ (A z) i j` as a right
convolution for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_fderiv_eq_conv {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) v h =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ (fun u ↦ A z u i j) w h) v :=
  PaperLib.PDE.mollifyDiffusionEntry_fderiv_eq_conv ρ ((hB.contDiff_space hz i j).of_le (by simp))
    v h

/-- Iterated directional spatial derivative of `mollifyDiffusionEntry ρ (A z) i j` as a right
convolution for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_fderiv_fderiv_eq_conv {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) w h₁) v h₂ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ A z u' i j) u h₁) w h₂) v :=
  PaperLib.PDE.mollifyDiffusionEntry_fderiv_fderiv_eq_conv ρ
    ((hB.contDiff_space hz i j).of_le (by simp)) v h₁ h₂

/-- First directional spatial derivative of `mollifyDiffusionEntry ρ (A z) i j` as a left
convolution for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_fderiv_eq_left {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) v h =
      ((fun w ↦ fderiv ℝ (ρ.normed volume) w h)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ A z w i j)) v :=
  PaperLib.PDE.mollifyDiffusionEntry_fderiv_eq_left ρ
    (hB.contDiff_space hz i j).continuous.locallyIntegrable v h

/-- Iterated directional spatial derivative of `mollifyDiffusionEntry ρ (A z) i j` as a left
convolution for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_fderiv_fderiv_eq_left {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) w h₁) v h₂ =
      ((fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (ρ.normed volume) u h₁) w h₂)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ A z w i j)) v :=
  PaperLib.PDE.mollifyDiffusionEntry_fderiv_fderiv_eq_left ρ
    (hB.contDiff_space hz i j).continuous.locallyIntegrable v h₁ h₂

/-- Bump-independent bound on first spatial derivatives of `mollifyDiffusionEntry ρ (A z) i j`
for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_abs_fderiv_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) v h| ≤ C_A * ‖h‖ :=
  PaperLib.PDE.mollifyDiffusionEntry_abs_fderiv_le ρ ((hB.contDiff_space hz i j).of_le (by simp))
    (fun w ↦ (hB.deriv_bounds i j z hz w).1) v h

/-- Bump-independent bound on second spatial derivatives of `mollifyDiffusionEntry ρ (A z) i j`
for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_abs_fderiv_fderiv_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) w h₁) v h₂| ≤
      C_A * ‖h₁‖ * ‖h₂‖ :=
  PaperLib.PDE.mollifyDiffusionEntry_abs_fderiv_fderiv_le ρ
    ((hB.contDiff_space hz i j).of_le (by simp))
    (fun w ↦ (hB.deriv_bounds i j z hz w).2.2) v h₁ h₂

/-- Uniform `O(ρ.rOut)` approximation
`|mollifyDiffusionEntry ρ (A z) i j v - A z v i j| ≤ C_A * ρ.rOut` for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_approx_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ (A z) i j v - A z v i j| ≤ C_A * ρ.rOut :=
  PaperLib.PDE.mollifyDiffusionEntry_approx_le ρ (hB.contDiff_space hz i j).continuous
    hB.C_A_nonneg (hB.abs_sub_space_le hz i j) v

/-- Uniform `O(ρ.rOut)` approximation of first spatial partial derivatives for `z ∈ K`. -/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_fderiv_approx_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (i j k : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (mollifyDiffusionEntry ρ (A z) i j) v (EuclideanSpace.single k 1) -
      fderiv ℝ (fun u ↦ A z u i j) v (EuclideanSpace.single k 1)| ≤ C_A * ρ.rOut :=
  PaperLib.PDE.mollifyDiffusionEntry_fderiv_approx_le ρ
    ((hB.contDiff_space hz i j).of_le (by simp)) hB.C_A_nonneg
    (hB.abs_fderiv_sub_space_le hz i j k) v

/-- Parameter Lipschitz stability for spatially mollified diffusions on `K`:
`|mollifyDiffusionEntry ρ (A z₁) i j v - mollifyDiffusionEntry ρ (A z₂) i j v| ≤ C_A * ‖z₁ - z₂‖`.
-/
public theorem DiffusionBoundsOn.mollifyDiffusionEntry_param_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K)
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    |mollifyDiffusionEntry ρ (A z₁) i j v - mollifyDiffusionEntry ρ (A z₂) i j v| ≤
      C_A * ‖z₁ - z₂‖ :=
  PaperLib.PDE.mollifyDiffusionEntry_sub_le ρ
    (hB.contDiff_space hz₁ i j).continuous (hB.contDiff_space hz₂ i j).continuous
    (fun w ↦ hB.abs_sub_param_le hU_open hz₁ hz₂ i j w) v

private theorem exists_holderSpace_kernel_conv {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ_cd : ContDiff ℝ 1 κ) (hκ_supp : HasCompactSupport κ)
    (i j : Fin d) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ,
      ∀ (v : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        f (slabMk v t) =
          (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ A (y t) w i j)) v := by
  have hκ_int : Integrable (fun z ↦ |κ z|) volume :=
    hκ_cd.continuous.abs.integrable_of_hasCompactSupport hκ_supp.abs
  have hDκ_int : Integrable (fun z ↦ ‖fderiv ℝ κ z‖) volume :=
    (hκ_cd.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      (hκ_supp.fderiv ℝ).norm
  set Iκ : ℝ := ∫ z, |κ z|
  set IDκ : ℝ := ∫ z, ‖fderiv ℝ κ z‖
  have hIκ0 : 0 ≤ Iκ := integral_nonneg fun z ↦ abs_nonneg _
  have hIDκ0 : 0 ≤ IDκ := integral_nonneg fun z ↦ norm_nonneg _
  let F : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → ℝ := fun p ↦
    (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun w ↦ A (y (slabTime p)) w i j)) (p : ParabolicSpaceTime _).space
  have hM : ∀ p, ‖F p‖ ≤ Lam * Iκ := fun p ↦ by
    simp only [F, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    calc ‖∫ z, κ z * A (y (slabTime p)) ((p : ParabolicSpaceTime _).space - z) i j‖
        ≤ ∫ z, |κ z| * Lam := by
          refine norm_integral_le_of_norm_le (hκ_int.mul_const Lam)
            (Eventually.of_forall fun z ↦ ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (hB.abs_entry_le (hyK _ (slabTime p).property) _ i j) (abs_nonneg _)
      _ = Lam * Iκ := by rw [integral_mul_const, mul_comm]
  have hx : ∀ (t : Icc t₀ t₁) (v w : EuclideanSpace ℝ (Fin d)),
      ‖F (slabMk v t) - F (slabMk w t)‖ ≤ (Lam * IDκ) * ‖v - w‖ := fun t v w ↦ by
    have hlip := hκ_supp.lipschitzWith_convolution_left (μ := volume) hκ_cd
      (hB.contDiff_space (hyK t t.property) i j).continuous.locallyIntegrable
      (M := Lam) fun z ↦ by
        simpa [Real.norm_eq_abs] using hB.abs_entry_le (hyK t t.property) z i j
    have h1 := hlip.dist_le_mul v w
    rw [Real.coe_toNNReal _ (mul_nonneg hB.Lam_pos.le hIDκ0)] at h1
    simpa [F, dist_eq_norm] using h1
  have ht : ∀ (v : EuclideanSpace ℝ (Fin d)) (t s : Icc t₀ t₁),
      ‖F (slabMk v t) - F (slabMk v s)‖ ≤ (C_A * L_y * Iκ) * |(t : ℝ) - s| := fun v t s ↦ by
    have hi_t : Integrable (fun z ↦ κ z * A (y t) (v - z) i j) volume :=
      (hκ_supp.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (hκ_cd.continuous.integrable_of_hasCompactSupport hκ_supp).locallyIntegrable
        (hB.contDiff_space (hyK t t.property) i j).continuous v).integrable
    have hi_s : Integrable (fun z ↦ κ z * A (y s) (v - z) i j) volume :=
      (hκ_supp.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (hκ_cd.continuous.integrable_of_hasCompactSupport hκ_supp).locallyIntegrable
        (hB.contDiff_space (hyK s s.property) i j).continuous v).integrable
    have hsub : F (slabMk v t) - F (slabMk v s) =
        ∫ z, κ z * (A (y t) (v - z) i j - A (y s) (v - z) i j) := by
      simp only [F, space_slabMk, slabTime_slabMk, convolution_def,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub hi_t hi_s]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    rw [hsub]
    calc ‖∫ z, κ z * (A (y t) (v - z) i j - A (y s) (v - z) i j)‖
        ≤ ∫ z, |κ z| * (C_A * (L_y * |(t : ℝ) - s|)) := by
          refine norm_integral_le_of_norm_le (hκ_int.mul_const _)
            (Eventually.of_forall fun z ↦ ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (hB.abs_sub_param_le hU_open (hyK t t.property) (hyK s s.property) i j (v -
              z)).trans
            (mul_le_mul_of_nonneg_left (hyLip t t.property s s.property) hB.C_A_nonneg)
      _ = (C_A * L_y * Iκ) * |(t : ℝ) - s| := by rw [integral_mul_const]; ring
  exact ⟨holderSpaceOfBoundedSlab hα F (mul_nonneg hB.Lam_pos.le hIκ0)
    (mul_nonneg hB.Lam_pos.le hIDκ0) (mul_nonneg (mul_nonneg hB.C_A_nonneg hLy0) hIκ0)
    hM hx ht, fun v t ↦ by simp [holderSpaceOfBoundedSlab_apply, F]⟩

/-- Packaged `HolderSpace α` coefficients `(a, b)` and their spatial `e_k`-derivatives `(da, db)`
for the divergence-form operator `∂_t - div((ρ * A(y(t), ·)) ∇·) = ∂_t - a : D² - b · ∇`. -/
public structure MollifiedParabolicCoeffs {d m : ℕ} (α : ℝ≥0)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ t₁ : ℝ) where
  /-- Mollified diffusion matrix entries `a_{ij}`. -/
  a : Fin d → Fin d → HolderSpace α
    (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ
  /-- Drift coefficients `b_j = ∑_i ∂_i a_{ij}`. -/
  b : Fin d → HolderSpace α
    (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ
  /-- Spatial partial derivatives `∂_k a_{ij}`. -/
  da : Fin d → Fin d → Fin d → HolderSpace α
    (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ
  /-- Spatial partial derivatives `∂_k b_j`. -/
  db : Fin d → Fin d → HolderSpace α
    (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ
  /-- Pointwise identification of `a i j` with the mollified diffusion entry. -/
  a_eq : ∀ i j (v : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
    a i j (slabMk v t) = mollifyDiffusionEntry ρ (A (y t)) i j v
  /-- Pointwise identification of the drift `b j` with the divergence `∑_i ∂_i (ρ * A)^{ij}`. -/
  b_eq : ∀ j (v : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
    b j (slabMk v t) = ∑ i : Fin d,
      fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) v (EuclideanSpace.single i 1)
  /-- Pointwise identification of `da k i j` with the `k`-th partial derivative `∂_k a_{ij}`. -/
  da_eq : ∀ k i j (v : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
    da k i j (slabMk v t) =
      fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) v (EuclideanSpace.single k 1)
  /-- Pointwise identification of `db k j` with the `k`-th partial derivative `∂_k b_j`. -/
  db_eq : ∀ k j (v : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
    db k j (slabMk v t) = ∑ i : Fin d,
      fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) w
        (EuclideanSpace.single i 1)) v (EuclideanSpace.single k 1)
  /-- Directional derivative of `a i j` along the `k`-th coordinate axis equals `da k i j`. -/
  hasDeriv_a : ∀ k i j (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun r : ℝ ↦ a i j (slabMk (v + r • EuclideanSpace.single k 1) t))
      (da k i j (slabMk v t)) 0
  /-- Directional derivative of `b j` along the `k`-th coordinate axis equals `db k j`. -/
  hasDeriv_b : ∀ k j (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun r : ℝ ↦ b j (slabMk (v + r • EuclideanSpace.single k 1) t))
      (db k j (slabMk v t)) 0

/-- Construct `MollifiedParabolicCoeffs α` for any `α ≤ 1`, any smooth bump `ρ`, and any
`L_y`-Lipschitz curve `y` on `[t₀, t₁]` taking values in `K`. -/
public theorem exists_mollifiedParabolicCoeffs {d m : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    Nonempty (MollifiedParabolicCoeffs α ρ A y t₀ t₁) := by
  have ha_ex : ∀ i j, ∃ f : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ,
      ∀ v (t : Icc t₀ t₁), f (slabMk v t) = mollifyDiffusionEntry ρ (A (y t)) i j v := fun i j ↦
    exists_holderSpace_kernel_conv hB hU_open hLy0 hyK hyLip
      (ρ.contDiff_normed (n := 1)) ρ.hasCompactSupport_normed i j hα
  choose a ha_eq using ha_ex
  have hda_ex : ∀ k i j, ∃ f : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ,
      ∀ v (t : Icc t₀ t₁), f (slabMk v t) =
        fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) v (EuclideanSpace.single k 1) :=
    fun k i j ↦ by
      let κ : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ fderiv ℝ (ρ.normed volume) w (EuclideanSpace.single k 1)
      have hκ_cd : ContDiff ℝ 1 κ :=
        ((ρ.contDiff_normed (n := ⊤)).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
      have hκ_supp : HasCompactSupport κ :=
        (ρ.hasCompactSupport_normed.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) rfl
      obtain ⟨f, hf⟩ := exists_holderSpace_kernel_conv hB hU_open hLy0 hyK hyLip
        hκ_cd hκ_supp i j hα
      exact ⟨f, fun v t ↦ by rw [hf v t, hB.mollifyDiffusionEntry_fderiv_eq_left ρ
          (hyK t t.property)]⟩
  choose da hda_eq using hda_ex
  have hd2a_ex : ∀ k i j, ∃ f : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ,
      ∀ v (t : Icc t₀ t₁), f (slabMk v t) =
        fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) w
          (EuclideanSpace.single i 1)) v (EuclideanSpace.single k 1) := fun k i j ↦ by
    let κ₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun w ↦ fderiv ℝ (ρ.normed volume) w (EuclideanSpace.single i 1)
    have hκ₁_cd : ContDiff ℝ ∞ κ₁ :=
      ((ρ.contDiff_normed (n := ⊤)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hκ₁_supp : HasCompactSupport κ₁ :=
      (ρ.hasCompactSupport_normed.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) rfl
    let κ₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun w ↦ fderiv ℝ κ₁ w (EuclideanSpace.single k 1)
    have hκ₂_cd : ContDiff ℝ 1 κ₂ :=
      (hκ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
    have hκ₂_supp : HasCompactSupport κ₂ :=
      (hκ₁_supp.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) rfl
    obtain ⟨f, hf⟩ := exists_holderSpace_kernel_conv hB hU_open hLy0 hyK hyLip
      hκ₂_cd hκ₂_supp i j hα
    exact ⟨f, fun v t ↦ by
      rw [hf v t, hB.mollifyDiffusionEntry_fderiv_fderiv_eq_left ρ (hyK t t.property)]⟩
  choose d2a hd2a_eq using hd2a_ex
  let b : Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ := fun j ↦ ∑ i : Fin d, da i i j
  let db : Fin d → Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ := fun k j ↦ ∑ i : Fin d, d2a k i j
  refine ⟨⟨a, b, da, db, ha_eq, fun j v t ↦ ?_, hda_eq, fun k j v t ↦ ?_,
    fun k i j t v ↦ ?_, fun k j t v ↦ ?_⟩⟩
  · simp [b, hda_eq]
  · simp [db, hd2a_eq]
  · have hfun : (fun r : ℝ ↦ a i j (slabMk (v + r • EuclideanSpace.single k 1) t)) =
        fun r : ℝ ↦ mollifyDiffusionEntry ρ (A (y t)) i j (v + r • EuclideanSpace.single k 1) :=
      funext fun r ↦ ha_eq i j _ t
    rw [hfun, hda_eq k i j v t]
    have hlin : HasDerivAt (fun r : ℝ ↦ v + r • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add v
    have hcd := hB.mollifyDiffusionEntry_contDiff ρ (hyK t t.property) i j
    have hv0 : HasFDerivAt (mollifyDiffusionEntry ρ (A (y t)) i j)
        (fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) v)
        (v + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using (hcd.differentiable (by simp) v).hasFDerivAt
    exact hv0.comp_hasDerivAt (0 : ℝ) hlin
  · have hfun : (fun r : ℝ ↦ b j (slabMk (v + r • EuclideanSpace.single k 1) t)) =
        fun r : ℝ ↦ ∑ i : Fin d,
          fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) (v + r • EuclideanSpace.single k 1)
            (EuclideanSpace.single i 1) :=
      funext fun r ↦ by simp [b, hda_eq]
    rw [hfun]
    have hdbv : db k j (slabMk v t) = ∑ i : Fin d,
        fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) w
          (EuclideanSpace.single i 1)) v (EuclideanSpace.single k 1) := by
      simp [db, hd2a_eq]
    rw [hdbv]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ v + r • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add v
    have hcd := ((hB.mollifyDiffusionEntry_contDiff ρ (hyK t t.property) i j).fderiv_right
      (m := 1) (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
    have hv0 : HasFDerivAt
        (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) w (EuclideanSpace.single i 1))
        (fderiv ℝ (fun w ↦ fderiv ℝ (mollifyDiffusionEntry ρ (A (y t)) i j) w
          (EuclideanSpace.single i 1)) v)
        (v + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using (hcd.differentiable one_ne_zero v).hasFDerivAt
    exact hv0.comp_hasDerivAt (0 : ℝ) hlin

end ParameterFamilies

end PaperLib.PDE
