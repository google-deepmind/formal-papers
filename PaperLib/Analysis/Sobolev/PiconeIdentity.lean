/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Euclidean Divergence, Pointwise $L^p$-Picone Residual, and Weighted Hardy–CKN Identities

This module develops coordinate-free Euclidean divergence, compact-support divergence and
integration-by-parts identities on finite-dimensional real inner product spaces, the pointwise
$L^p$-Picone residual, and the resulting weighted $L^2$, $L^p$ ($1 < p$), and $L^1$ vector-field
Hardy, quotient Hardy, and scaling-optimized Caffarelli–Kohn–Nirenberg (CKN) identities and
inequalities.

## Mathematical summary

1. **Euclidean divergence (`MeasureTheory.euclideanDiv`)**:
   Defined coordinate-freely on any real normed space `E` by
   `euclideanDiv F x := LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap`.
   On a finite-dimensional real inner product space `E`, it expands in any orthonormal basis `b`
   as `∑ i, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ`, satisfies the product rule
   `euclideanDiv (fun y ↦ g y • F y) x = ⟪gradient g x, F x⟫_ℝ + g x * euclideanDiv F x`,
   recovers the Laplacian on gradients (`euclideanDiv (gradient f) x = Δ f x`), and satisfies
   compact-support divergence vanishing (`∫ x in Ω, euclideanDiv F x ∂μ = 0`) and integration by
   parts (`∫ x in Ω, φ x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient φ x, F x⟫_ℝ ∂μ`) against
   any additive Haar measure `μ`.

2. **Pointwise $L^p$-Picone residual (`MeasureTheory.piconeResidual`)**:
   Defined on any real inner product space `E` by
   `piconeResidual p X Y := (p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p + p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ`.
   At `p = 2` it reduces to `‖X + Y‖ ^ 2`; for all `1 < p` it is nonnegative, positively
   `p`-homogeneous, and vanishes if and only if `X = -Y`.

3. **Weighted $L^2$ vector-field and quotient Hardy identities**:
   For `C¹` weight `V` and vector field `F` on open `Ω` and compactly supported `C¹` test function
   `u` with `tsupport u ⊆ Ω`,
   `∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ =`
   `(∫ x in Ω, (euclideanDiv (fun y ↦ V y • F y) x - V x * ‖F x‖ ^ 2) * u x ^ 2 ∂μ) +`
   `∫ x in Ω, V x * ‖gradient u x + u x • F x‖ ^ 2 ∂μ`.
   Specializing to `F x = -(f x)⁻¹ • gradient f x` for positive `C²` weight `f` yields the
   weighted $L^2$ quotient identity and Hardy inequality.

4. **Weighted $L^p$ ($1 < p$ and $p = 1$) Picone identities and Hardy inequalities**:
   For `1 < p`, integrating `|u| ^ p` against `euclideanDiv ((V * ‖F‖ ^ (p - 2)) • F)` yields the
   exact vector-field $L^p$-Picone identity, the quotient $L^p$-Picone identity for `F = -∇f / f`,
   and the corresponding weighted $L^p$-Hardy inequality. At `p = 1`, smooth regularization
   `u_δ = √(u ^ 2 + δ ^ 2) - δ` and dominated convergence yield the weighted $L^1$ divergence
   bound and weighted $L^1$-Hardy inequality.

5. **Scaling-optimized weighted $L^p$-CKN identity and inequality**:
   Rescaling `F ↦ κ ^ (1 / (p - 1)) • F` and optimizing over `κ > 0` gives the exact weighted
   $L^p$-CKN identity with Picone residual when both energies are positive, and the unconditional
   weighted $L^p$-CKN inequality for all compactly supported `C¹` test functions.

## Main declarations

* `MeasureTheory.euclideanDiv`, `MeasureTheory.euclideanDiv_def`,
  `MeasureTheory.euclideanDiv_zero`, `MeasureTheory.euclideanDiv_const`,
  `MeasureTheory.euclideanDiv_add`, `MeasureTheory.euclideanDiv_sub`,
  `MeasureTheory.euclideanDiv_neg`, `MeasureTheory.euclideanDiv_const_smul`,
  `MeasureTheory.euclideanDiv_congr_of_eventuallyEq`,
  `MeasureTheory.euclideanDiv_eq_zero_of_notMem_tsupport`,
  `MeasureTheory.euclideanDiv_id_eq_finrank`, `MeasureTheory.euclideanDiv_eq_sum_inner`,
  `MeasureTheory.euclideanDiv_eq_sum_fderiv_inner`, `MeasureTheory.euclideanDiv_smul_fun`,
  `MeasureTheory.euclideanDiv_gradient_eq_laplacian`, `MeasureTheory.continuousOn_euclideanDiv`,
  `MeasureTheory.continuous_euclideanDiv`, `MeasureTheory.hasCompactSupport_euclideanDiv`,
  `MeasureTheory.integral_euclideanDiv_eq_zero`, `MeasureTheory.setIntegral_euclideanDiv_eq_zero`,
  `MeasureTheory.setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient`.
* `MeasureTheory.piconeResidual`, `MeasureTheory.piconeResidual_def`,
  `MeasureTheory.piconeResidual_two`, `MeasureTheory.piconeResidual_nonneg`,
  `MeasureTheory.piconeResidual_eq_zero_iff`, `MeasureTheory.piconeResidual_smul`,
  `MeasureTheory.piconeResidual_neg_self_eq_zero`, `MeasureTheory.piconeResidual_pos_of_ne_neg`.
* `MeasureTheory.setIntegral_mul_norm_gradient_sq_eq_vectorField`,
  `MeasureTheory.setIntegral_mul_norm_gradient_sq_eq_quotient`,
  `MeasureTheory.setIntegral_mul_norm_gradient_sq_ge_quotient`.
* `MeasureTheory.contDiffOn_norm_rpow_sub_two_smul`, `MeasureTheory.contDiff_abs_rpow`,
  `MeasureTheory.hasGradientAt_abs_rpow`, `MeasureTheory.contDiff_abs_rpow_comp`,
  `MeasureTheory.setIntegral_mul_norm_gradient_rpow_add_eq_picone`,
  `MeasureTheory.setIntegral_mul_norm_gradient_rpow_eq_picone`,
  `MeasureTheory.setIntegral_mul_norm_gradient_rpow_ge_hardy`,
  `MeasureTheory.setIntegral_mul_norm_gradient_ge_div_abs`,
  `MeasureTheory.setIntegral_mul_norm_gradient_ge_hardy_one`.
* `MeasureTheory.setIntegral_ckn_eq_with_residual`, `MeasureTheory.setIntegral_ckn_le`.
* `MeasureTheory.setIntegral_deriv_sq_eq_vectorField_witness`.

## References

* Xia Huang, Dong Ye, *On Sharp Anisotropic Hardy Inequalities*, arXiv:2411.12322 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Function InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Euclidean Divergence and Compact-Support Integration by Parts -/

section EuclideanDivBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate-free Euclidean divergence of a vector field `F : E → E` at `x`, defined as the
linear-algebraic trace of its Fréchet derivative `fderiv ℝ F x`. -/
def euclideanDiv (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap

/-- Definitional unfolding of `MeasureTheory.euclideanDiv`. -/
theorem euclideanDiv_def (F : E → E) (x : E) :
    euclideanDiv F x = LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap := by
  rfl

/-- The divergence of the zero vector field vanishes identically. -/
@[simp]
theorem euclideanDiv_zero (x : E) : euclideanDiv (0 : E → E) x = 0 := by
  simp [euclideanDiv_def]

/-- The divergence of a constant vector field vanishes identically. -/
@[simp]
theorem euclideanDiv_const (c x : E) : euclideanDiv (fun _ ↦ c) x = 0 := by
  simp [euclideanDiv_def]

/-- Divergence is additive at points where both vector fields are Fréchet differentiable. -/
theorem euclideanDiv_add {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y + G y) x = euclideanDiv F x + euclideanDiv G x := by
  rw [euclideanDiv_def, fderiv_fun_add hF hG]
  exact map_add (LinearMap.trace ℝ E) (fderiv ℝ F x).toLinearMap (fderiv ℝ G x).toLinearMap

/-- Divergence is subtractive at points where both vector fields are Fréchet differentiable. -/
theorem euclideanDiv_sub {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y - G y) x = euclideanDiv F x - euclideanDiv G x := by
  rw [euclideanDiv_def, fderiv_fun_sub hF hG]
  exact map_sub (LinearMap.trace ℝ E) (fderiv ℝ F x).toLinearMap (fderiv ℝ G x).toLinearMap

/-- Divergence commutes with negation unconditionally. -/
@[simp]
theorem euclideanDiv_neg (F : E → E) (x : E) :
    euclideanDiv (fun y ↦ -F y) x = -euclideanDiv F x := by
  rw [euclideanDiv_def, fderiv_fun_neg]
  exact map_neg (LinearMap.trace ℝ E) (fderiv ℝ F x).toLinearMap

/-- Divergence commutes with constant real scalar multiplication unconditionally. -/
@[simp]
theorem euclideanDiv_const_smul (c : ℝ) (F : E → E) (x : E) :
    euclideanDiv (fun y ↦ c • F y) x = c * euclideanDiv F x := by
  rw [euclideanDiv_def, show (fun y ↦ c • F y) = c • F from rfl, fderiv_const_smul_field]
  exact map_smul (LinearMap.trace ℝ E) c (fderiv ℝ F x).toLinearMap

/-- Divergence depends only on the germ of the vector field at `x`. -/
theorem euclideanDiv_congr_of_eventuallyEq {F G : E → E} {x : E} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  simp only [euclideanDiv_def, h.fderiv_eq]

/-- Divergence vanishes outside the topological support of the vector field. -/
theorem euclideanDiv_eq_zero_of_notMem_tsupport {F : E → E} {x : E} (hx : x ∉ tsupport F) :
    euclideanDiv F x = 0 := by
  simp only [euclideanDiv_def, fderiv_of_notMem_tsupport ℝ hx,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

/-- The divergence of a compactly supported vector field has compact support. -/
theorem hasCompactSupport_euclideanDiv {F : E → E} (hF : HasCompactSupport F) :
    HasCompactSupport (euclideanDiv F) :=
  hF.mono' fun _ hx ↦ by_contra fun h ↦ hx (euclideanDiv_eq_zero_of_notMem_tsupport h)

/-- The divergence of the identity vector field equals the dimension `Module.finrank ℝ E`. -/
theorem euclideanDiv_id_eq_finrank [FiniteDimensional ℝ E] (x : E) :
    euclideanDiv (id : E → E) x = Module.finrank ℝ E := by
  rw [euclideanDiv_def, fderiv_id]
  exact LinearMap.trace_id ℝ E

end EuclideanDivBasic

section EuclideanDivInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any finite orthonormal basis `b`, the Euclidean divergence equals the sum of diagonal
inner products `∑ i, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ`. -/
theorem euclideanDiv_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (F : E → E) (x : E) :
    euclideanDiv F x = ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ := by
  simpa [euclideanDiv_def] using LinearMap.trace_eq_sum_inner (fderiv ℝ F x).toLinearMap b

/-- At a differentiability point, the Euclidean divergence expands as the sum of directional
derivatives of the coordinate functions `y ↦ ⟪F y, b i⟫_ℝ` along an orthonormal basis `b`. -/
theorem euclideanDiv_eq_sum_fderiv_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv F x = ∑ i, fderiv ℝ (fun y ↦ ⟪F y, b i⟫_ℝ) x (b i) := by
  rw [euclideanDiv_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_inner_apply ℝ hF (differentiableAt_const (b i)), fderiv_fun_const]
  simp [real_inner_comm]

variable [FiniteDimensional ℝ E]

/-- Product rule for the Euclidean divergence of a scalar multiple `g • F` of a vector field:
`euclideanDiv (fun y ↦ g y • F y) x = ⟪gradient g x, F x⟫_ℝ + g x * euclideanDiv F x`. -/
theorem euclideanDiv_smul_fun {g : E → ℝ} {F : E → E} {x : E} (hg : DifferentiableAt ℝ g x)
    (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ g y • F y) x = ⟪gradient g x, F x⟫_ℝ + g x * euclideanDiv F x := by
  have hfd : fderiv ℝ (fun y ↦ g y • F y) x =
      g x • fderiv ℝ F x + (fderiv ℝ g x).smulRight (F x) :=
    (hg.hasFDerivAt.smul hF.hasFDerivAt).fderiv
  rw [euclideanDiv_def, hfd]
  have hlin : (g x • fderiv ℝ F x + (fderiv ℝ g x).smulRight (F x)).toLinearMap =
      g x • (fderiv ℝ F x).toLinearMap + (fderiv ℝ g x).toLinearMap.smulRight (F x) := by
    ext v
    simp
  rw [hlin, map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, ← inner_gradient_left, add_comm, euclideanDiv_def]

/-- The Euclidean divergence of the gradient of a function whose Fréchet derivative is
differentiable at `x` equals its Laplacian `Δ f x`. -/
theorem euclideanDiv_gradient_eq_laplacian {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    euclideanDiv (gradient f) x = Δ f x := by
  set b := stdOrthonormalBasis ℝ E
  set L : StrongDual ℝ E →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearMap
  have hgrad : gradient f = L ∘ fderiv ℝ f := by
    ext y
    rfl
  have hfd : fderiv ℝ (gradient f) x = L.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgrad]
    exact (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [euclideanDiv_eq_sum_inner b, hfd, TauCeti.laplacian_eq_traceL,
    ContinuousLinearMap.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, real_inner_comm]
  change (toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))) (b i) = _
  rw [(toDual ℝ E).apply_symm_apply]

/-- The Euclidean divergence of a `C¹` vector field on an open set `Ω` is continuous on `Ω`. -/
theorem continuousOn_euclideanDiv {Ω : Set E} {F : E → E} (hF : ContDiffOn ℝ 1 F Ω)
    (hΩ : IsOpen Ω) : ContinuousOn (euclideanDiv F) Ω := by
  set b := stdOrthonormalBasis ℝ E
  have hfd : ContinuousOn (fderiv ℝ F) Ω := hF.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hsum : ContinuousOn (fun x ↦ ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ) Ω :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.inner (hfd.clm_apply continuousOn_const)
  exact hsum.congr fun x _ ↦ euclideanDiv_eq_sum_inner b F x

/-- The Euclidean divergence of a globally `C¹` vector field is continuous. -/
theorem continuous_euclideanDiv {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous (euclideanDiv F) :=
  continuousOn_univ.mp (continuousOn_euclideanDiv hF.contDiffOn isOpen_univ)

end EuclideanDivInner

section PrivateHelpers

private lemma hasCompactSupport_of_vanish_of_eq_zero {E G H : Type*} [TopologicalSpace E]
    [Zero G] [Zero H] {u : E → G} {g : E → H} (hsupp : HasCompactSupport u)
    (hg : ∀ x, u x = 0 → g x = 0) : HasCompactSupport g :=
  hsupp.mono' fun x hx ↦ by_contra fun h ↦ hx (hg x (image_eq_zero_of_notMem_tsupport h))

private lemma tsupport_subset_of_vanish_of_eq_zero {E G H : Type*} [TopologicalSpace E]
    [Zero G] [Zero H] {u : E → G} {g : E → H} (hg : ∀ x, u x = 0 → g x = 0) :
    tsupport g ⊆ tsupport u :=
  closure_mono fun x hx ↦ by_contra fun hu ↦ hx (hg x (by simpa using hu))

private lemma continuous_of_continuousOn_of_tsupport_subset {E G : Type*} [TopologicalSpace E]
    [TopologicalSpace G] [Zero G] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → G}
    (hf : ContinuousOn f Ω) (hsub : tsupport f ⊆ Ω) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact hf.continuousAt (hΩ.mem_nhds hx)
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub h)
    exact continuousAt_const.congr h0.symm

private lemma contDiff_of_contDiffOn_of_tsupport_subset {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → G} (hf : ContDiffOn ℝ 1 f Ω) (hsub : tsupport f ⊆ Ω) : ContDiff ℝ 1 f := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact hf.contDiffAt (hΩ.mem_nhds hx)
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma tsupport_subset_of_vanish_of_eq_zero_and_gradient {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Zero H] {u : E → ℝ}
    {g : E → H} (hg : ∀ x, u x = 0 → gradient u x = 0 → g x = 0) :
    tsupport g ⊆ tsupport u :=
  closure_minimal
    (fun x hx ↦ by_contra fun hu ↦
      hx (hg x (image_eq_zero_of_notMem_tsupport hu) (TauCeti.gradient_of_notMem_tsupport hu)))
    (isClosed_tsupport u)

private lemma contDiffOn_gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) : ContDiffOn ℝ 1 (gradient f) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (toDual ℝ E).symm.contDiff.comp_contDiffOn hfd

private lemma integrableOn_of_continuousOn_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {g : E → ℝ}
    (hg : ContinuousOn g Ω) (hsupp : HasCompactSupport g) (hsub : tsupport g ⊆ Ω) :
    IntegrableOn g Ω μ :=
  ((continuous_of_continuousOn_of_tsupport_subset hΩ hg hsub).integrable_of_hasCompactSupport
    hsupp).integrableOn

private lemma integrableOn_mul_of_vanish {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {u a b : E → ℝ}
    (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) (hb0 : ∀ x, u x = 0 → b x = 0) :
    IntegrableOn (fun x ↦ a x * b x) Ω μ :=
  integrableOn_of_continuousOn_of_tsupport_subset hΩ (ha.mul hb)
    (hasCompactSupport_of_vanish_of_eq_zero hsupp fun x hx ↦ by simp [hb0 x hx])
    ((tsupport_subset_of_vanish_of_eq_zero fun x hx ↦ by simp [hb0 x hx]).trans hsub)

private lemma integrableOn_mul_norm_gradient_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {V u : E → ℝ} {p : ℝ}
    (hp : 0 < p) (hV : ContinuousOn V Ω) (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    IntegrableOn (fun x ↦ V x * ‖gradient u x‖ ^ p) Ω μ :=
  integrableOn_of_continuousOn_of_tsupport_subset hΩ
    (hV.mul ((hu.continuous_gradient one_ne_zero).continuousOn.norm.rpow_const
      fun _ _ ↦ Or.inr hp.le))
    (hsupp.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx, Real.zero_rpow hp.ne'])
    ((tsupport_subset_of_vanish_of_eq_zero_and_gradient
      fun x _ hgx ↦ by simp [hgx, Real.zero_rpow hp.ne']).trans hsub)

end PrivateHelpers

section DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Compact-support divergence theorem on `E`: the integral of `euclideanDiv F` against any
additive Haar measure vanishes for every compactly supported `C¹` vector field `F : E → E`. -/
theorem integral_euclideanDiv_eq_zero {F : E → E} (hF : ContDiff ℝ 1 F)
    (hsupp : HasCompactSupport F) :
    ∫ x, euclideanDiv F x ∂μ = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have heq : euclideanDiv F = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ ⟪F y, b i⟫_ℝ) x (b i) := by
    ext x
    exact euclideanDiv_eq_sum_fderiv_inner b (hF.differentiable one_ne_zero x)
  rw [heq, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (hF.inner ℝ contDiff_const)
      (hasCompactSupport_of_vanish_of_eq_zero hsupp fun y hy ↦ by simp [hy]) (b i)
  · intro i _
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (hF.inner ℝ contDiff_const)
      (hasCompactSupport_of_vanish_of_eq_zero hsupp fun y hy ↦ by simp [hy]) (b i)

/-- Compact-support divergence theorem on an open set `Ω`: if `F` is `C¹` on `Ω` with compact
support contained in `Ω`, then `∫ x in Ω, euclideanDiv F x ∂μ = 0`. -/
theorem setIntegral_euclideanDiv_eq_zero {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : ContDiffOn ℝ 1 F Ω) (hsupp : HasCompactSupport F) (hsub : tsupport F ⊆ Ω) :
    ∫ x in Ω, euclideanDiv F x ∂μ = 0 := by
  have hF_global : ContDiff ℝ 1 F := contDiff_of_contDiffOn_of_tsupport_subset hΩ hF hsub
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    euclideanDiv_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)]
  exact integral_euclideanDiv_eq_zero hF_global hsupp

/-- Integration by parts for Euclidean divergence on an open set `Ω`: for a `C¹` vector field `F`
on `Ω` and a compactly supported `C¹` scalar test function `φ` with `tsupport φ ⊆ Ω`,
`∫ x in Ω, φ x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient φ x, F x⟫_ℝ ∂μ`. -/
theorem setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : ContDiffOn ℝ 1 F Ω) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, φ x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient φ x, F x⟫_ℝ ∂μ := by
  have hG_cd : ContDiff ℝ 1 (fun y ↦ φ y • F y) :=
    hF.contDiff_smul_of_tsupport_subset hΩ hφ.contDiffOn hsub
  have hG_supp : HasCompactSupport (fun y ↦ φ y • F y) :=
    hasCompactSupport_of_vanish_of_eq_zero hsupp fun y hy ↦ by simp [hy]
  have hG_sub : tsupport (fun y ↦ φ y • F y) ⊆ Ω :=
    (tsupport_smul_subset_left (f := φ) (g := F)).trans hsub
  have hdiv_zero : ∫ x in Ω, euclideanDiv (fun y ↦ φ y • F y) x ∂μ = 0 :=
    setIntegral_euclideanDiv_eq_zero hΩ hG_cd.contDiffOn hG_supp hG_sub
  have hcongr : ∫ x in Ω, euclideanDiv (fun y ↦ φ y • F y) x ∂μ =
      ∫ x in Ω, (⟪gradient φ x, F x⟫_ℝ + φ x * euclideanDiv F x) ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    exact euclideanDiv_smul_fun (hφ.differentiable one_ne_zero x)
      ((hF.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx))
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      ((hφ.continuous_gradient one_ne_zero).continuousOn.inner hF.continuousOn)
      (hsupp.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx])
      ((tsupport_subset_of_vanish_of_eq_zero_and_gradient fun x _ hgx ↦ by simp [hgx]).trans hsub)
  have hint2 : IntegrableOn (fun x ↦ φ x * euclideanDiv F x) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      (hφ.continuous.continuousOn.mul (continuousOn_euclideanDiv hF hΩ))
      (hasCompactSupport_of_vanish_of_eq_zero hsupp fun x hx ↦ by simp [hx])
      ((tsupport_subset_of_vanish_of_eq_zero fun x hx ↦ by simp [hx]).trans hsub)
  rw [hcongr, integral_add hint1 hint2] at hdiv_zero
  linarith

end DivergenceTheorem

/-! ### 2. Pointwise $L^p$-Picone Residual -/

section PiconeResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise $L^p$-Picone residual on a real inner product space `E`, defined by
`piconeResidual p X Y = (p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p + p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ`.
At `p = 2` this reduces to `‖X + Y‖ ^ 2`, and for every `1 < p` it is nonnegative and vanishes
if and only if `X = -Y`. -/
def piconeResidual (p : ℝ) (X Y : E) : ℝ :=
  (p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p + p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ

/-- Definitional unfolding of `MeasureTheory.piconeResidual`. -/
theorem piconeResidual_def (p : ℝ) (X Y : E) :
    piconeResidual p X Y = (p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p + p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ := by
  rfl

/-- At `p = 2`, the Picone residual equals the squared norm `‖X + Y‖ ^ 2`. -/
@[simp]
theorem piconeResidual_two (X Y : E) : piconeResidual 2 X Y = ‖X + Y‖ ^ 2 := by
  rw [piconeResidual_def, norm_add_sq_real, real_inner_comm]
  norm_num [Real.rpow_two]
  ring

private lemma piconeResidual_lower_bound {p : ℝ} (hp : 1 < p) (X Y : E) :
    (p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p - p * ‖Y‖ ^ (p - 1) * ‖X‖ ≤ piconeResidual p X Y := by
  rw [piconeResidual_def]
  by_cases hY : Y = 0
  · subst hY
    simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hcs : -(‖Y‖ * ‖X‖) ≤ ⟪Y, X⟫_ℝ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm Y X)).1]
    have hmul : p * ‖Y‖ ^ (p - 2) * (-(‖Y‖ * ‖X‖)) ≤ p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hpow : ‖Y‖ ^ (p - 2) * ‖Y‖ = ‖Y‖ ^ (p - 1) := by
      rw [← Real.rpow_add_one hYpos.ne']
      congr 1
      ring
    have heq : p * ‖Y‖ ^ (p - 2) * (-(‖Y‖ * ‖X‖)) = -(p * ‖Y‖ ^ (p - 1) * ‖X‖) := by
      calc p * ‖Y‖ ^ (p - 2) * (-(‖Y‖ * ‖X‖))
          = -(p * (‖Y‖ ^ (p - 2) * ‖Y‖) * ‖X‖) := by ring
        _ = -(p * ‖Y‖ ^ (p - 1) * ‖X‖) := by rw [hpow]
    linarith

private lemma young_mul_rpow_sub_one {p : ℝ} (hp : 1 < p) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * (a * b ^ (p - 1)) ≤ a ^ p + (p - 1) * b ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hyoung := Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb (p - 1)) hpq
  have hbq : (b ^ (p - 1)) ^ q = b ^ p := by
    rw [← Real.rpow_mul hb, hpq.sub_one_mul_conj]
  have hmul := mul_le_mul_of_nonneg_left hyoung hp0.le
  have hdiv : p * (b ^ p / q) = (p / q) * b ^ p := by ring
  rw [hbq, mul_add, mul_div_cancel₀ _ hp0.ne', hdiv, hpq.div_conj_eq_sub_one] at hmul
  exact hmul

/-- For every `1 < p`, the pointwise $L^p$-Picone residual is nonnegative. -/
theorem piconeResidual_nonneg {p : ℝ} (hp : 1 < p) (X Y : E) : 0 ≤ piconeResidual p X Y := by
  have hyoung := young_mul_rpow_sub_one hp ‖X‖ ‖Y‖ (norm_nonneg X) (norm_nonneg Y)
  have hlow := piconeResidual_lower_bound hp X Y
  linarith

/-- For `1 < p`, the pointwise $L^p$-Picone residual vanishes if and only if `X = -Y`. -/
theorem piconeResidual_eq_zero_iff {p : ℝ} (hp : 1 < p) (X Y : E) :
    piconeResidual p X Y = 0 ↔ X = -Y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro hzero
    by_cases hY : Y = 0
    · subst hY
      rw [piconeResidual_def, norm_zero, Real.zero_rpow hp0.ne', inner_zero_left] at hzero
      have hXp : ‖X‖ ^ p = 0 := by linarith
      have hXn : ‖X‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg X) (Ne.symm hne)) p).ne' hXp
      simpa using norm_eq_zero.mp hXn
    · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
      set q := p.conjExponent
      have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
      have hYq : (‖Y‖ ^ (p - 1)) ^ q = ‖Y‖ ^ p := by
        rw [← Real.rpow_mul (norm_nonneg Y), hpq.sub_one_mul_conj]
      have hyoung_mul := young_mul_rpow_sub_one hp ‖X‖ ‖Y‖ (norm_nonneg X) (norm_nonneg Y)
      have hlow := piconeResidual_lower_bound hp X Y
      have heq_p : p * (‖X‖ * ‖Y‖ ^ (p - 1)) = ‖X‖ ^ p + (p - 1) * ‖Y‖ ^ p := by linarith
      have hyoung_eq : ‖X‖ * ‖Y‖ ^ (p - 1) = ‖X‖ ^ p / p + (‖Y‖ ^ (p - 1)) ^ q / q := by
        have hdiv : p * (‖Y‖ ^ p / q) = (p / q) * ‖Y‖ ^ p := by ring
        have hrhs : p * (‖X‖ ^ p / p + ‖Y‖ ^ p / q) = ‖X‖ ^ p + (p - 1) * ‖Y‖ ^ p := by
          rw [mul_add, mul_div_cancel₀ _ hp0.ne', hdiv, hpq.div_conj_eq_sub_one]
        rw [hYq]
        nlinarith
      have hnorm_p_eq : ‖X‖ ^ p = ‖Y‖ ^ p := by
        have := (Real.young_inequality_eq_iff_of_nonneg (norm_nonneg X)
          (Real.rpow_nonneg (norm_nonneg Y) (p - 1)) hpq).mp hyoung_eq
        rwa [hYq] at this
      have hnorm_eq : ‖X‖ = ‖Y‖ :=
        Real.rpow_left_injOn hp0.ne' (norm_nonneg X) (norm_nonneg Y) hnorm_p_eq
      have hinner_eq : ⟪Y, X⟫_ℝ = -(‖Y‖ * ‖X‖) := by
        have hpow : ‖Y‖ ^ (p - 2) * ‖Y‖ = ‖Y‖ ^ (p - 1) := by
          rw [← Real.rpow_add_one hYpos.ne']
          congr 1
          ring
        have h1 : p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ = -(p * ‖Y‖ ^ (p - 1) * ‖X‖) := by
          rw [piconeResidual_def] at hzero
          linarith
        have hmul_eq : p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ = p * ‖Y‖ ^ (p - 2) * (-(‖Y‖ * ‖X‖)) := by
          calc p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ
              = -(p * (‖Y‖ ^ (p - 2) * ‖Y‖) * ‖X‖) := by rw [h1, hpow]
            _ = p * ‖Y‖ ^ (p - 2) * (-(‖Y‖ * ‖X‖)) := by ring
        exact mul_left_cancel₀ (by positivity) hmul_eq
      have hsq : ‖X + Y‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, real_inner_comm, hinner_eq, hnorm_eq]
        ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl
    rw [piconeResidual_def, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    by_cases hY : Y = 0
    · simp [hY, Real.zero_rpow hp0.ne']
    · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
      have hpow : ‖Y‖ ^ (p - 2) * ‖Y‖ ^ (2 : ℕ) = ‖Y‖ ^ p := by
        rw [← Real.rpow_natCast ‖Y‖ 2, ← Real.rpow_add hYpos]
        congr 1
        norm_num
      calc (p - 1) * ‖Y‖ ^ p + ‖Y‖ ^ p + p * ‖Y‖ ^ (p - 2) * -(‖Y‖ ^ 2)
          = (p - 1) * ‖Y‖ ^ p + ‖Y‖ ^ p - p * (‖Y‖ ^ (p - 2) * ‖Y‖ ^ (2 : ℕ)) := by ring
        _ = (p - 1) * ‖Y‖ ^ p + ‖Y‖ ^ p - p * ‖Y‖ ^ p := by rw [hpow]
        _ = 0 := by ring

/-- Positive `p`-homogeneity of the pointwise $L^p$-Picone residual for `1 < p`. -/
theorem piconeResidual_smul {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c) (X Y : E) :
    piconeResidual p (c • X) (c • Y) = c ^ p * piconeResidual p X Y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [piconeResidual_def, Real.zero_rpow hp0.ne']
  · rw [piconeResidual_def, piconeResidual_def, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hcpos, Real.mul_rpow hcpos.le (norm_nonneg Y),
      Real.mul_rpow hcpos.le (norm_nonneg X), real_inner_smul_left, real_inner_smul_right]
    by_cases hY : Y = 0
    · simp [hY, Real.zero_rpow hp0.ne']
    · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
      rw [Real.mul_rpow hcpos.le hYpos.le]
      have hcpow : c ^ (p - 2) * (c * c) = c ^ p := by
        calc c ^ (p - 2) * (c * c)
            = c ^ (p - 2) * c ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
          _ = c ^ (p - 2 + 2) := (Real.rpow_add hcpos _ _).symm
          _ = c ^ p := by ring_nf
      calc (p - 1) * (c ^ p * ‖Y‖ ^ p) + c ^ p * ‖X‖ ^ p +
              p * (c ^ (p - 2) * ‖Y‖ ^ (p - 2)) * (c * (c * ⟪Y, X⟫_ℝ))
          = c ^ p * ((p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p) +
              p * (c ^ (p - 2) * (c * c)) * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ := by ring
        _ = c ^ p * ((p - 1) * ‖Y‖ ^ p + ‖X‖ ^ p + p * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ) := by
            rw [hcpow]
            ring

/-- Sharpness witness: the $L^p$-Picone residual vanishes identically on opposite vectors
`(-X, X)` for every `1 < p`. -/
theorem piconeResidual_neg_self_eq_zero {p : ℝ} (hp : 1 < p) (X : E) :
    piconeResidual p (-X) X = 0 :=
  (piconeResidual_eq_zero_iff hp (-X) X).mpr rfl

/-- Strict positivity of the $L^p$-Picone residual away from the equality locus `X = -Y`. -/
theorem piconeResidual_pos_of_ne_neg {p : ℝ} (hp : 1 < p) {X Y : E} (h : X ≠ -Y) :
    0 < piconeResidual p X Y :=
  (piconeResidual_nonneg hp X Y).lt_of_ne' (mt (piconeResidual_eq_zero_iff hp X Y).mp h)

private lemma piconeResidual_smul_right {p : ℝ} (hp : 1 < p) (X Y : E) (a : ℝ) :
    piconeResidual p X (a • Y) =
      (p - 1) * ‖Y‖ ^ p * |a| ^ p + ‖X‖ ^ p +
        p * |a| ^ (p - 2) * a * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [piconeResidual_def, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg a) (norm_nonneg Y), real_inner_smul_left]
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow hp0.ne']
  · by_cases hY : Y = 0
    · simp [hY, Real.zero_rpow hp0.ne']
    · rw [Real.mul_rpow (abs_nonneg a) (norm_nonneg Y)]
      ring

end PiconeResidual

/-! ### 3. Weighted $L^2$ Vector-Field and Quotient Hardy Identities -/

section WeightedL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Weighted $L^2$ vector-field Hardy identity on an open set `Ω`: for `C¹` weight `V` and vector
field `F` on `Ω` and a compactly supported `C¹` test function `u` with `tsupport u ⊆ Ω`,
`∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ` decomposes into the divergence-minus-square potential term
plus the nonnegative weighted square `∫ x in Ω, V x * ‖gradient u x + u x • F x‖ ^ 2 ∂μ`. -/
theorem setIntegral_mul_norm_gradient_sq_eq_vectorField {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {F : E → E} (hF : ContDiffOn ℝ 1 F Ω)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ =
      (∫ x in Ω, (euclideanDiv (fun y ↦ V y • F y) x - V x * ‖F x‖ ^ 2) * u x ^ 2 ∂μ) +
        ∫ x in Ω, V x * ‖gradient u x + u x • F x‖ ^ 2 ∂μ := by
  have hVF : ContDiffOn ℝ 1 (fun y ↦ V y • F y) Ω := hV.smul hF
  have hu2_cd : ContDiff ℝ 1 (fun y ↦ u y ^ 2) := hu.pow 2
  have hu2_supp : HasCompactSupport (fun y ↦ u y ^ 2) :=
    hasCompactSupport_of_vanish_of_eq_zero hsupp fun y hy ↦ by simp [hy]
  have hu2_sub : tsupport (fun y ↦ u y ^ 2) ⊆ Ω :=
    (tsupport_subset_of_vanish_of_eq_zero fun y hy ↦ by simp [hy]).trans hsub
  have hibp := setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient (μ := μ)
    hΩ hVF hu2_cd hu2_supp hu2_sub
  have hgrad_u2 : ∀ x, gradient (fun y ↦ u y ^ 2) x = (2 * u x) • gradient u x := fun x ↦ by
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u x) (u x) := by
      simpa using hasDerivAt_pow 2 (u x)
    exact (hderiv.comp_hasGradientAt (hu.differentiable one_ne_zero x).hasGradientAt).gradient
  have hdiv_eq : ∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * u x ^ 2 ∂μ =
      -(∫ x in Ω, 2 * u x * V x * ⟪gradient u x, F x⟫_ℝ ∂μ) := by
    rw [setIntegral_congr_fun hΩ.measurableSet (fun x _ ↦ mul_comm _ _), hibp]
    congr 1
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [hgrad_u2 x, real_inner_smul_left, real_inner_smul_right]
    ring
  have hint_div : IntegrableOn (fun x ↦ euclideanDiv (fun y ↦ V y • F y) x * u x ^ 2) Ω μ :=
    integrableOn_mul_of_vanish hΩ (continuousOn_euclideanDiv hVF hΩ)
      hu2_cd.continuous.continuousOn hsupp hsub fun x hx ↦ by simp [hx]
  have hint_F2 : IntegrableOn (fun x ↦ V x * ‖F x‖ ^ 2 * u x ^ 2) Ω μ :=
    integrableOn_mul_of_vanish hΩ (hV.continuousOn.mul (hF.continuousOn.norm.pow 2))
      hu2_cd.continuous.continuousOn hsupp hsub fun x hx ↦ by simp [hx]
  have hint_cross : IntegrableOn (fun x ↦ 2 * u x * V x * ⟪gradient u x, F x⟫_ℝ) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      (((continuousOn_const.mul hu.continuous.continuousOn).mul hV.continuousOn).mul
        ((hu.continuous_gradient one_ne_zero).continuousOn.inner hF.continuousOn))
      (hasCompactSupport_of_vanish_of_eq_zero hsupp fun x hx ↦ by simp [hx])
      ((tsupport_subset_of_vanish_of_eq_zero fun x hx ↦ by simp [hx]).trans hsub)
  have hint_grad : IntegrableOn (fun x ↦ V x * ‖gradient u x‖ ^ 2) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      (hV.continuousOn.mul ((hu.continuous_gradient one_ne_zero).continuousOn.norm.pow 2))
      (hsupp.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx])
      ((tsupport_subset_of_vanish_of_eq_zero_and_gradient fun x _ hgx ↦ by simp [hgx]).trans hsub)
  have hpot : ∫ x in Ω, (euclideanDiv (fun y ↦ V y • F y) x - V x * ‖F x‖ ^ 2) * u x ^ 2 ∂μ =
      (∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * u x ^ 2 ∂μ) -
        ∫ x in Ω, V x * ‖F x‖ ^ 2 * u x ^ 2 ∂μ := by
    rw [← integral_sub hint_div hint_F2]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
  have hint_gc : IntegrableOn
      (fun x ↦ V x * ‖gradient u x‖ ^ 2 + 2 * u x * V x * ⟪gradient u x, F x⟫_ℝ) Ω μ :=
    hint_grad.add hint_cross
  have hrem : ∫ x in Ω, V x * ‖gradient u x + u x • F x‖ ^ 2 ∂μ =
      (∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ) +
        (∫ x in Ω, 2 * u x * V x * ⟪gradient u x, F x⟫_ℝ ∂μ) +
        ∫ x in Ω, V x * ‖F x‖ ^ 2 * u x ^ 2 ∂μ := by
    rw [← integral_add hint_grad hint_cross, ← integral_add hint_gc hint_F2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hpot, hdiv_eq, hrem]
  ring

/-- Weighted $L^2$ quotient Hardy identity on an open set `Ω`: specializing the vector-field
identity to `F x = -(f x)⁻¹ • gradient f x` for a positive `C²` function `f` on `Ω` yields
`∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ = -(∫ x in Ω, (euclideanDiv (V • ∇f) x / f x) * u x ^ 2 ∂μ)`
`+ ∫ x in Ω, V x * f x ^ 2 * ‖gradient (u / f) x‖ ^ 2 ∂μ`. -/
theorem setIntegral_mul_norm_gradient_sq_eq_quotient {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hf_pos : ∀ x ∈ Ω, 0 < f x) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ =
      -(∫ x in Ω, (euclideanDiv (fun y ↦ V y • gradient f y) x / f x) * u x ^ 2 ∂μ) +
        ∫ x in Ω, V x * f x ^ 2 * ‖gradient (fun y ↦ u y / f y) x‖ ^ 2 ∂μ := by
  have hgf : ContDiffOn ℝ 1 (gradient f) Ω := contDiffOn_gradient_of_isOpen hΩ hf
  have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (by norm_num)
  have hf_ne : ∀ x ∈ Ω, f x ≠ 0 := fun x hx ↦ (hf_pos x hx).ne'
  set F : E → E := fun y ↦ -(f y)⁻¹ • gradient f y
  have hF : ContDiffOn ℝ 1 F Ω := (hf1.inv hf_ne).neg.smul hgf
  rw [setIntegral_mul_norm_gradient_sq_eq_vectorField hΩ hV hF hu hsupp hsub]
  congr 1
  · rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hfx : 0 < f x := hf_pos x hx
    have hV_diff : DifferentiableAt ℝ V x :=
      (hV.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hf_diff : DifferentiableAt ℝ f x :=
      (hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hgf_diff : DifferentiableAt ℝ (gradient f) x :=
      (hgf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hVF_eq : (fun y ↦ V y • F y) =ᶠ[𝓝 x]
        fun y ↦ (-(f y)⁻¹) • (V y • gradient f y) := by
      filter_upwards [hΩ.mem_nhds hx] with y _
      simp only [F, neg_smul, smul_neg, smul_smul]
      rw [← neg_smul]
      congr 1
      ring
    have hinv_deriv : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (f x ^ 2)⁻¹ (f x) := by
      simpa using (hasDerivAt_inv hfx.ne').fun_neg
    have hinv_grad : HasGradientAt (fun y ↦ -(f y)⁻¹) ((f x ^ 2)⁻¹ • gradient f x) x :=
      hinv_deriv.comp_hasGradientAt hf_diff.hasGradientAt
    have hdiv_smul := euclideanDiv_smul_fun hinv_grad.differentiableAt
      (hV_diff.fun_smul hgf_diff)
    rw [euclideanDiv_congr_of_eventuallyEq hVF_eq, hdiv_smul, hinv_grad.gradient,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hFnorm : ‖F x‖ ^ 2 = (f x ^ 2)⁻¹ * ‖gradient f x‖ ^ 2 := by
      simp only [F, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfx, mul_pow,
        inv_pow]
    rw [hFnorm]
    ring
  · refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hfx : 0 < f x := hf_pos x hx
    have hf_diff : DifferentiableAt ℝ f x :=
      (hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hu_diff : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
    have hinv_f : HasFDerivAt (fun y ↦ (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x := by
      refine ((hasDerivAt_inv hfx.ne').comp_hasFDerivAt x hf_diff.hasFDerivAt).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
    have hquot_f : HasFDerivAt (fun y ↦ u y / f y)
        ((f x)⁻¹ • (fderiv ℝ u x + (-(u x / f x)) • fderiv ℝ f x)) x := by
      have hmul := hu_diff.hasFDerivAt.mul hinv_f
      refine (hmul.congr_of_eventuallyEq
        (.of_forall fun y ↦ (div_eq_mul_inv (u y) (f y)).symm)).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      field_simp [hfx.ne']
      ring
    have hquot_grad : gradient (fun y ↦ u y / f y) x = (f x)⁻¹ • (gradient u x + u x • F x) := by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hquot_f.congr_fderiv ?_
      ext v
      simp only [F, add_apply, smul_apply, toDual_apply_apply, real_inner_smul_left,
        inner_add_left, inner_gradient_left, smul_eq_mul]
      ring
    rw [hquot_grad, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfx, mul_pow, inv_pow]
    field_simp [hfx.ne']

/-- Weighted $L^2$ quotient Hardy inequality on an open set `Ω` for a nonnegative `C¹` weight `V`
and positive `C²` test weight `f`. -/
theorem setIntegral_mul_norm_gradient_sq_ge_quotient {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hf_pos : ∀ x ∈ Ω, 0 < f x)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω, (euclideanDiv (fun y ↦ V y • gradient f y) x / f x) * u x ^ 2 ∂μ) ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ^ 2 ∂μ := by
  rw [setIntegral_mul_norm_gradient_sq_eq_quotient hΩ hV hf hf_pos hu hsupp hsub]
  have hnonneg : 0 ≤ ∫ x in Ω, V x * f x ^ 2 * ‖gradient (fun y ↦ u y / f y) x‖ ^ 2 ∂μ :=
    setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (mul_nonneg (hV_nonneg x hx) (sq_nonneg _)) (sq_nonneg _)
  linarith

end WeightedL2

/-! ### 4. Regularity Helpers and Weighted $L^p$ / $L^1$ Picone and Hardy Results -/

section RegularityHelpers

/-- If `F` is `C¹` and nowhere vanishing on `Ω`, then `x ↦ ‖F x‖ ^ (p - 2) • F x` is `C¹` on `Ω`
for every real exponent `p`. -/
theorem contDiffOn_norm_rpow_sub_two_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} {F : E → E} {p : ℝ} (hF : ContDiffOn ℝ 1 F Ω)
    (hF_ne : ∀ x ∈ Ω, F x ≠ 0) :
    ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω :=
  ((hF.norm ℝ hF_ne).rpow_const_of_ne fun x hx ↦ norm_ne_zero_iff.mpr (hF_ne x hx)).smul hF

/-- For every `1 < p`, the real map `t ↦ |t| ^ p` is continuously differentiable on `ℝ`. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
  simpa only [Real.norm_eq_abs] using contDiff_norm_rpow (E := ℝ) hp

/-- For `1 < p`, if `u : E → ℝ` is differentiable at `x`, then `y ↦ |u y| ^ p` has gradient
`(p * |u x| ^ (p - 2) * u x) • gradient u x` at `x`. -/
theorem hasGradientAt_abs_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : 1 < p) {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    HasGradientAt (fun y ↦ |u y| ^ p) ((p * |u x| ^ (p - 2) * u x) • gradient u x) x :=
  (hasDerivAt_abs_rpow (u x) hp).comp_hasGradientAt hu.hasGradientAt

/-- For `1 < p`, if `u : E → ℝ` is `C¹`, then `x ↦ |u x| ^ p` is `C¹`. -/
theorem contDiff_abs_rpow_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun x ↦ |u x| ^ p) :=
  (contDiff_abs_rpow hp).comp hu

end RegularityHelpers

section WeightedLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Weighted $L^p$ vector-field Picone identity on an open set `Ω` for `1 < p`: integrating
`|u| ^ p` against `euclideanDiv ((V * ‖F‖ ^ (p - 2)) • F)` balances the sum of weighted gradient
and potential energies against the weighted integral of `piconeResidual p (gradient u) (u • F)`. -/
theorem setIntegral_mul_norm_gradient_rpow_add_eq_picone {p : ℝ} (hp : 1 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {F : E → E}
    (hFp : ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω) (hFc : ContinuousOn F Ω)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, (V x * ‖gradient u x‖ ^ p + (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p) ∂μ =
      (∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) +
        ∫ x in Ω, V x * piconeResidual p (gradient u x) (u x • F x) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set G : E → E := fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y
  have hG : ContDiffOn ℝ 1 G Ω :=
    (hV.smul hFp).congr fun y _ ↦ mul_smul (V y) (‖F y‖ ^ (p - 2)) (F y)
  have hφ_cd : ContDiff ℝ 1 (fun y ↦ |u y| ^ p) := contDiff_abs_rpow_comp hp hu
  have hφ_vanish : ∀ y, u y = 0 → |u y| ^ p = 0 := fun y hy ↦ by
    simp [hy, Real.zero_rpow hp0.ne']
  have hφ_supp : HasCompactSupport (fun y ↦ |u y| ^ p) :=
    hasCompactSupport_of_vanish_of_eq_zero hsupp hφ_vanish
  have hφ_sub : tsupport (fun y ↦ |u y| ^ p) ⊆ Ω :=
    (tsupport_subset_of_vanish_of_eq_zero hφ_vanish).trans hsub
  have hibp := setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient (μ := μ)
    hΩ hG hφ_cd hφ_supp hφ_sub
  have hdiv_eq : ∫ x in Ω, euclideanDiv G x * |u x| ^ p ∂μ =
      -(∫ x in Ω, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ ∂μ) := by
    rw [setIntegral_congr_fun hΩ.measurableSet (fun x _ ↦ mul_comm _ _), hibp]
  have hcross_eq : ∀ x, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ =
      V x * (p * |u x| ^ (p - 2) * u x * ‖F x‖ ^ (p - 2) * ⟪F x, gradient u x⟫_ℝ) := fun x ↦ by
    rw [(hasGradientAt_abs_rpow hp (hu.differentiable one_ne_zero x)).gradient]
    simp only [G, real_inner_smul_left, real_inner_smul_right, real_inner_comm (gradient u x)]
    ring
  have hpic_cont : ContinuousOn (fun x ↦ V x * piconeResidual p (gradient u x) (u x • F x)) Ω := by
    have hderiv_cont : Continuous (fun t : ℝ ↦ p * |t| ^ (p - 2) * t) :=
      ((contDiff_abs_rpow hp).continuous_deriv le_rfl).congr
        fun t ↦ (hasDerivAt_abs_rpow t hp).deriv
    have hterm1 : ContinuousOn (fun x ↦ (p - 1) * ‖F x‖ ^ p * |u x| ^ p) Ω :=
      (continuousOn_const.mul (hFc.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)).mul
        hφ_cd.continuous.continuousOn
    have hterm2 : ContinuousOn (fun x ↦ ‖gradient u x‖ ^ p) Ω :=
      (hu.continuous_gradient one_ne_zero).continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hterm3 : ContinuousOn
        (fun x ↦ (p * |u x| ^ (p - 2) * u x) * ⟪‖F x‖ ^ (p - 2) • F x, gradient u x⟫_ℝ) Ω :=
      (hderiv_cont.comp hu.continuous).continuousOn.mul
        (hFp.continuousOn.inner (hu.continuous_gradient one_ne_zero).continuousOn)
    exact (hV.continuousOn.mul ((hterm1.add hterm2).add hterm3)).congr fun x _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, real_inner_smul_left]
      rw [piconeResidual_smul_right hp (gradient u x) (F x) (u x)]
      ring
  have hint_cross : IntegrableOn (fun x ↦ ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      ((hφ_cd.continuous_gradient one_ne_zero).continuousOn.inner hG.continuousOn)
      (hφ_supp.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx])
      ((tsupport_subset_of_vanish_of_eq_zero_and_gradient
        fun x _ hgx ↦ by simp [hgx]).trans hφ_sub)
  have hint_pic : IntegrableOn (fun x ↦ V x * piconeResidual p (gradient u x) (u x • F x)) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ hpic_cont
      (hsupp.mono_of_forall_gradient fun x hux hgx ↦ by
        simp [hux, hgx, piconeResidual_def, Real.zero_rpow hp0.ne'])
      ((tsupport_subset_of_vanish_of_eq_zero_and_gradient fun x hux hgx ↦ by
        simp [hux, hgx, piconeResidual_def, Real.zero_rpow hp0.ne']).trans hsub)
  rw [hdiv_eq, neg_add_eq_sub, ← integral_sub hint_pic hint_cross]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  rw [piconeResidual_smul_right hp (gradient u x) (F x) (u x), hcross_eq x]
  ring

/-- Weighted $L^p$ quotient Picone identity on an open set `Ω` for `1 < p`: specializing the
vector-field Picone identity to `F x = -(f x)⁻¹ • gradient f x` for a positive `C²` function `f`
with nonvanishing gradient on `Ω` cancels the `(p - 1)` potential term identically. -/
theorem setIntegral_mul_norm_gradient_rpow_eq_picone {p : ℝ} (hp : 1 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hf_pos : ∀ x ∈ Ω, 0 < f x) (hgrad_ne : ∀ x ∈ Ω, gradient f x ≠ 0)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ =
      -(∫ x in Ω, (euclideanDiv (fun y ↦ (V y * ‖gradient f y‖ ^ (p - 2)) • gradient f y) x /
          f x ^ (p - 1)) * |u x| ^ p ∂μ) +
        ∫ x in Ω, V x * piconeResidual p (gradient u x) ((-(u x / f x)) • gradient f x) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgf : ContDiffOn ℝ 1 (gradient f) Ω := contDiffOn_gradient_of_isOpen hΩ hf
  have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (by norm_num)
  have hf_ne : ∀ x ∈ Ω, f x ≠ 0 := fun x hx ↦ (hf_pos x hx).ne'
  set F : E → E := fun y ↦ -(f y)⁻¹ • gradient f y
  have hF_cd : ContDiffOn ℝ 1 F Ω := (hf1.inv hf_ne).neg.smul hgf
  have hF_ne : ∀ x ∈ Ω, F x ≠ 0 := fun x hx ↦
    smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hf_ne x hx))) (hgrad_ne x hx)
  have hFp : ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω :=
    contDiffOn_norm_rpow_sub_two_smul hF_cd hF_ne
  have hbase := setIntegral_mul_norm_gradient_rpow_add_eq_picone (μ := μ)
    hp hΩ hV hFp hF_cd.continuousOn hu hsupp hsub
  set H : E → E := fun y ↦ (V y * ‖gradient f y‖ ^ (p - 2)) • gradient f y
  have hH_cd : ContDiffOn ℝ 1 H Ω :=
    (hV.smul (contDiffOn_norm_rpow_sub_two_smul (p := p) hgf hgrad_ne)).congr
      fun y _ ↦ mul_smul (V y) (‖gradient f y‖ ^ (p - 2)) (gradient f y)
  have hdiv_pt : ∀ x ∈ Ω,
      euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x =
        (p - 1) * V x * ‖F x‖ ^ p - euclideanDiv H x / f x ^ (p - 1) := fun x hx ↦ by
    have hfx : 0 < f x := hf_pos x hx
    have hgfx : 0 < ‖gradient f x‖ := norm_pos_iff.mpr (hgrad_ne x hx)
    have hf_diff : DifferentiableAt ℝ f x :=
      (hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hH_diff : DifferentiableAt ℝ H x :=
      (hH_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
    have hvf_eq : (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) =ᶠ[𝓝 x]
        fun y ↦ (-(f y ^ (-(p - 1)))) • H y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hfy : 0 < f y := hf_pos y hy
      have hFn : ‖F y‖ = (f y)⁻¹ * ‖gradient f y‖ := by
        simp only [F, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfy]
      have hFpow : ‖F y‖ ^ (p - 2) * (f y)⁻¹ =
          f y ^ (-(p - 1)) * ‖gradient f y‖ ^ (p - 2) := by
        rw [hFn, Real.mul_rpow (inv_nonneg.mpr hfy.le) (norm_nonneg _),
          Real.inv_rpow hfy.le, ← Real.rpow_neg hfy.le]
        have hfcomb : f y ^ (-(p - 2)) * (f y)⁻¹ = f y ^ (-(p - 1)) := by
          rw [← Real.rpow_neg_one (f y), ← Real.rpow_add hfy]
          congr 1
          ring
        calc f y ^ (-(p - 2)) * ‖gradient f y‖ ^ (p - 2) * (f y)⁻¹
            = (f y ^ (-(p - 2)) * (f y)⁻¹) * ‖gradient f y‖ ^ (p - 2) := by ring
          _ = f y ^ (-(p - 1)) * ‖gradient f y‖ ^ (p - 2) := by rw [hfcomb]
      have hsc : -(V y * ‖F y‖ ^ (p - 2) * (f y)⁻¹) =
          -(f y ^ (-(p - 1)) * (V y * ‖gradient f y‖ ^ (p - 2))) := by
        calc -(V y * ‖F y‖ ^ (p - 2) * (f y)⁻¹)
            = -(V y * (‖F y‖ ^ (p - 2) * (f y)⁻¹)) := by ring
          _ = -(V y * (f y ^ (-(p - 1)) * ‖gradient f y‖ ^ (p - 2))) := by rw [hFpow]
          _ = -(f y ^ (-(p - 1)) * (V y * ‖gradient f y‖ ^ (p - 2))) := by ring
      change (V y * ‖F y‖ ^ (p - 2)) • (-(f y)⁻¹ • gradient f y) =
        (-(f y ^ (-(p - 1)))) • ((V y * ‖gradient f y‖ ^ (p - 2)) • gradient f y)
      rw [smul_smul, smul_smul, mul_neg, neg_mul, hsc]
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ -(t ^ (-(p - 1))))
        ((p - 1) * f x ^ (-p)) (f x) := by
      have hd := (Real.hasDerivAt_rpow_const (p := -(p - 1)) (Or.inl hfx.ne')).fun_neg
      convert hd using 1
      rw [show -(p - 1) - 1 = -p by ring]
      ring
    have hg_grad : HasGradientAt (fun y ↦ -(f y ^ (-(p - 1))))
        (((p - 1) * f x ^ (-p)) • gradient f x) x :=
      hg_deriv.comp_hasGradientAt hf_diff.hasGradientAt
    rw [euclideanDiv_congr_of_eventuallyEq hvf_eq,
      euclideanDiv_smul_fun hg_grad.differentiableAt hH_diff, hg_grad.gradient]
    have hinner : ⟪((p - 1) * f x ^ (-p)) • gradient f x, H x⟫_ℝ =
        (p - 1) * V x * ‖F x‖ ^ p := by
      simp only [H, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hFn : ‖F x‖ = (f x)⁻¹ * ‖gradient f x‖ := by
        simp only [F, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfx]
      have hgpow : ‖gradient f x‖ ^ (p - 2) * ‖gradient f x‖ ^ 2 = ‖gradient f x‖ ^ p := by
        rw [← Real.rpow_two ‖gradient f x‖, ← Real.rpow_add hgfx]
        congr 1
        ring
      have hfpow : f x ^ (-p) = ((f x)⁻¹) ^ p := by
        rw [Real.inv_rpow hfx.le, Real.rpow_neg hfx.le]
      rw [hFn, Real.mul_rpow (inv_nonneg.mpr hfx.le) hgfx.le, ← hfpow]
      calc V x * ‖gradient f x‖ ^ (p - 2) * ((p - 1) * f x ^ (-p) * ‖gradient f x‖ ^ 2)
          = (p - 1) * V x * (f x ^ (-p) * (‖gradient f x‖ ^ (p - 2) * ‖gradient f x‖ ^ 2)) := by
            ring
        _ = (p - 1) * V x * (f x ^ (-p) * ‖gradient f x‖ ^ p) := by rw [hgpow]
    rw [hinner, Real.rpow_neg hfx.le, neg_mul, ← div_eq_inv_mul]
    ring
  have hφ_cd : ContDiff ℝ 1 (fun y ↦ |u y| ^ p) := contDiff_abs_rpow_comp hp hu
  have hφ_vanish : ∀ y, u y = 0 → |u y| ^ p = 0 := fun y hy ↦ by
    simp [hy, Real.zero_rpow hp0.ne']
  have hint_grad := integrableOn_mul_norm_gradient_rpow (μ := μ)
    hΩ hp0 hV.continuousOn hu hsupp hsub
  have hint_pot : IntegrableOn (fun x ↦ (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p) Ω μ :=
    integrableOn_mul_of_vanish hΩ
      ((continuousOn_const.mul hV.continuousOn).mul
        (hF_cd.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
      hφ_cd.continuous.continuousOn hsupp hsub hφ_vanish
  have hint_divH : IntegrableOn (fun x ↦ (euclideanDiv H x / f x ^ (p - 1)) * |u x| ^ p) Ω μ :=
    integrableOn_mul_of_vanish hΩ
      ((continuousOn_euclideanDiv hH_cd hΩ).div
        (hf1.continuousOn.rpow_const fun x hx ↦ Or.inl (hf_ne x hx))
        fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx) _).ne')
      hφ_cd.continuous.continuousOn hsupp hsub hφ_vanish
  have hdiv_int : ∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ =
      (∫ x in Ω, (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p ∂μ) -
        ∫ x in Ω, (euclideanDiv H x / f x ^ (p - 1)) * |u x| ^ p ∂μ := by
    rw [← integral_sub hint_pot hint_divH]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    rw [hdiv_pt x hx]
    ring
  have hpic_eq : ∫ x in Ω, V x * piconeResidual p (gradient u x) (u x • F x) ∂μ =
      ∫ x in Ω, V x * piconeResidual p (gradient u x) ((-(u x / f x)) • gradient f x) ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    simp only [F, neg_smul, smul_neg, smul_smul, div_eq_mul_inv]
  rw [integral_add hint_grad hint_pot, hdiv_int, hpic_eq] at hbase
  linarith

/-- Weighted $L^p$ quotient Hardy inequality on an open set `Ω` for `1 < p`, nonnegative `C¹`
weight `V`, and positive `C²` test weight `f` with nonvanishing gradient. -/
theorem setIntegral_mul_norm_gradient_rpow_ge_hardy {p : ℝ} (hp : 1 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hgrad_ne : ∀ x ∈ Ω, gradient f x ≠ 0) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω, (euclideanDiv (fun y ↦ (V y * ‖gradient f y‖ ^ (p - 2)) • gradient f y) x /
        f x ^ (p - 1)) * |u x| ^ p ∂μ) ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ := by
  rw [setIntegral_mul_norm_gradient_rpow_eq_picone hp hΩ hV hf hf_pos hgrad_ne hu hsupp hsub]
  have hnonneg : 0 ≤ ∫ x in Ω,
      V x * piconeResidual p (gradient u x) ((-(u x / f x)) • gradient f x) ∂μ :=
    setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (hV_nonneg x hx) (piconeResidual_nonneg hp _ _)
  linarith

/-- Weighted $L^1$ divergence-gradient inequality on an open set `Ω`: for a nonnegative `C¹`
weight `V`, a `C¹` vector field `F` with `‖F x‖ ≤ 1` on `Ω`, and a compactly supported `C¹` test
function `u` with `tsupport u ⊆ Ω`,
`∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ ≤ ∫ x in Ω, V x * ‖gradient u x‖ ∂μ`. -/
theorem setIntegral_mul_norm_gradient_ge_div_abs {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {F : E → E} (hF : ContDiffOn ℝ 1 F Ω) (hF_norm : ∀ x ∈ Ω, ‖F x‖ ≤ 1)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := by
  set G : E → E := fun y ↦ V y • F y
  have hG : ContDiffOn ℝ 1 G Ω := hV.smul hF
  set δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  set reg : ℕ → E → ℝ := fun n x ↦ √(u x ^ 2 + δ n ^ 2) - δ n
  have hreg_nonneg : ∀ n x, 0 ≤ reg n x := fun n x ↦ by
    have hle : δ n ≤ √(u x ^ 2 + δ n ^ 2) := by
      calc δ n = √(δ n ^ 2) := (Real.sqrt_sq (hδ_pos n).le).symm
        _ ≤ √(u x ^ 2 + δ n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (u x)])
    linarith
  have hreg_le_abs : ∀ n x, reg n x ≤ |u x| := fun n x ↦ by
    have hsq : √(u x ^ 2 + δ n ^ 2) ≤ |u x| + δ n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs (u x), abs_nonneg (u x), hδ_pos n]
    linarith
  have hreg_zero : ∀ n x, u x = 0 → reg n x = 0 := fun n x hx ↦ by
    simp [reg, hx, Real.sqrt_sq (hδ_pos n).le]
  have hreg_cd : ∀ n, ContDiff ℝ 1 (reg n) := fun n ↦
    (((hu.pow 2).add contDiff_const).sqrt fun x ↦ by positivity [hδ_pos n]).sub contDiff_const
  have hreg_grad : ∀ n x,
      gradient (reg n) x = (u x / √(u x ^ 2 + δ n ^ 2)) • gradient u x := fun n x ↦ by
    have hpos : 0 < u x ^ 2 + δ n ^ 2 := by positivity [hδ_pos n]
    have hderiv_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + δ n ^ 2) (2 * u x) (u x) := by
      simpa using (hasDerivAt_pow 2 (u x)).add_const (δ n ^ 2)
    have hderiv_sqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + δ n ^ 2) - δ n)
        (u x / √(u x ^ 2 + δ n ^ 2)) (u x) := by
      have hd := (hderiv_sq.sqrt hpos.ne').sub_const (δ n)
      convert hd using 1
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    exact (hderiv_sqrt.comp_hasGradientAt (hu.differentiable one_ne_zero x).hasGradientAt).gradient
  have hint_rhs : IntegrableOn (fun x ↦ V x * ‖gradient u x‖) Ω μ :=
    integrableOn_of_continuousOn_of_tsupport_subset hΩ
      (hV.continuousOn.mul (hu.continuous_gradient one_ne_zero).continuousOn.norm)
      (hsupp.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx])
      ((tsupport_subset_of_vanish_of_eq_zero_and_gradient
        fun x _ hgx ↦ by simp [hgx]).trans hsub)
  have hstep : ∀ n, ∫ x in Ω, euclideanDiv G x * reg n x ∂μ ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := fun n ↦ by
    have hsupp_n : HasCompactSupport (reg n) :=
      hasCompactSupport_of_vanish_of_eq_zero hsupp (hreg_zero n)
    have hsub_n : tsupport (reg n) ⊆ Ω :=
      (tsupport_subset_of_vanish_of_eq_zero (hreg_zero n)).trans hsub
    have hibp := setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient (μ := μ)
      hΩ hG (hreg_cd n) hsupp_n hsub_n
    have hlhs : ∫ x in Ω, euclideanDiv G x * reg n x ∂μ =
        ∫ x in Ω, -⟪gradient (reg n) x, G x⟫_ℝ ∂μ := by
      rw [integral_neg, ← hibp]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ mul_comm _ _
    have hint_lhs : IntegrableOn (fun x ↦ -⟪gradient (reg n) x, G x⟫_ℝ) Ω μ :=
      (integrableOn_of_continuousOn_of_tsupport_subset hΩ
        (((hreg_cd n).continuous_gradient one_ne_zero).continuousOn.inner hG.continuousOn)
        (hsupp_n.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx])
        ((tsupport_subset_of_vanish_of_eq_zero_and_gradient
          fun x _ hgx ↦ by simp [hgx]).trans hsub_n)).neg
    rw [hlhs]
    refine setIntegral_mono_on hint_lhs hint_rhs hΩ.measurableSet fun x hx ↦ ?_
    have hnorm_grad : ‖gradient (reg n) x‖ ≤ ‖gradient u x‖ := by
      rw [hreg_grad n x, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity [hδ_pos n]))]
      have hle : |u x| / √(u x ^ 2 + δ n ^ 2) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity [hδ_pos n]))]
        calc |u x| = √(u x ^ 2) := (Real.sqrt_sq_eq_abs (u x)).symm
          _ ≤ √(u x ^ 2 + δ n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ n)])
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    have hcs : -⟪gradient (reg n) x, F x⟫_ℝ ≤ ‖gradient (reg n) x‖ * ‖F x‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (gradient (reg n) x) (F x))).1]
    calc -⟪gradient (reg n) x, G x⟫_ℝ
        = V x * (-⟪gradient (reg n) x, F x⟫_ℝ) := by
          simp only [G, real_inner_smul_right]
          ring
      _ ≤ V x * (‖gradient (reg n) x‖ * ‖F x‖) :=
          mul_le_mul_of_nonneg_left hcs (hV_nonneg x hx)
      _ ≤ V x * (‖gradient u x‖ * 1) := by
          gcongr
          · exact hV_nonneg x hx
          · exact hF_norm x hx
      _ = V x * ‖gradient u x‖ := by ring
  have hbound_int : Integrable (fun x ↦ |euclideanDiv G x| * |u x|) (μ.restrict Ω) :=
    integrableOn_mul_of_vanish hΩ (continuousOn_euclideanDiv hG hΩ).abs
      hu.continuous.abs.continuousOn hsupp hsub fun x hx ↦ by simp [hx]
  have hmeas : ∀ n, AEStronglyMeasurable (fun x ↦ euclideanDiv G x * reg n x) (μ.restrict Ω) :=
    fun n ↦ (integrableOn_mul_of_vanish hΩ (continuousOn_euclideanDiv hG hΩ)
      (hreg_cd n).continuous.continuousOn hsupp hsub (hreg_zero n)).aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ x ∂μ.restrict Ω,
      ‖euclideanDiv G x * reg n x‖ ≤ |euclideanDiv G x| * |u x| := fun n ↦
    .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hreg_nonneg n x)]
      exact mul_le_mul_of_nonneg_left (hreg_le_abs n x) (abs_nonneg _)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ euclideanDiv G x * reg n x) atTop (𝓝 (euclideanDiv G x * |u x|)) :=
    .of_forall fun x ↦ by
      have hsq_tendsto : Tendsto (fun n ↦ u x ^ 2 + δ n ^ 2) atTop (𝓝 (u x ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hδ_tendsto.pow 2)
      have hreg_tendsto : Tendsto (fun n ↦ reg n x) atTop (𝓝 |u x|) := by
        simpa [reg, Real.sqrt_sq_eq_abs] using hsq_tendsto.sqrt.sub hδ_tendsto
      exact tendsto_const_nhds.mul hreg_tendsto
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun x ↦ |euclideanDiv G x| * |u x|) hmeas hbound_int hdom hlim) (.of_forall hstep)

/-- Weighted $L^1$ Hardy inequality on an open set `Ω`: specializing the $L^1$ divergence-gradient
bound to the unit vector field `F x = -(‖gradient f x‖)⁻¹ • gradient f x` for a `C²` function `f`
with nonvanishing gradient on `Ω`. -/
theorem setIntegral_mul_norm_gradient_ge_hardy_one {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hgrad_ne : ∀ x ∈ Ω, gradient f x ≠ 0)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x| ∂μ) ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := by
  have hgf : ContDiffOn ℝ 1 (gradient f) Ω := contDiffOn_gradient_of_isOpen hΩ hf
  set F : E → E := fun y ↦ -(‖gradient f y‖)⁻¹ • gradient f y
  have hF_cd : ContDiffOn ℝ 1 F Ω :=
    ((hgf.norm ℝ hgrad_ne).inv fun x hx ↦ norm_ne_zero_iff.mpr (hgrad_ne x hx)).neg.smul hgf
  have hF_norm : ∀ x ∈ Ω, ‖F x‖ ≤ 1 := fun x hx ↦ by
    have hpos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr (hgrad_ne x hx)
    simp only [F, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne', le_rfl]
  have hbound := setIntegral_mul_norm_gradient_ge_div_abs (μ := μ)
    hΩ hV hV_nonneg hF_cd hF_norm hu hsupp hsub
  have hdiv_eq : ∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ =
      -(∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x| ∂μ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hvf : (fun y ↦ V y • F y) =ᶠ[𝓝 x]
        fun y ↦ -((V y * ‖gradient f y‖⁻¹) • gradient f y) := by
      filter_upwards [hΩ.mem_nhds hx] with y _
      simp only [F, neg_smul, smul_neg, smul_smul]
    rw [euclideanDiv_congr_of_eventuallyEq hvf, euclideanDiv_neg, neg_mul]
  rwa [hdiv_eq] at hbound

end WeightedLp

/-! ### 5. Scaling-Optimized Weighted $L^p$-CKN Identity and Inequality -/

section WeightedCKN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma setIntegral_ckn_scaled_eq {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {F : E → E}
    (hFp : ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω) (hFc : ContinuousOn F Ω)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω)
    {κ : ℝ} (hκ : 0 < κ) :
    (∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ) / (p * κ) +
        ((p - 1) / p) * κ ^ (1 / (p - 1)) * (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ) =
      (1 / p) * (∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) +
        (1 / (p * κ)) * ∫ x in Ω,
          V x * piconeResidual p (gradient u x) ((κ ^ (1 / (p - 1)) * u x) • F x) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set c : ℝ := κ ^ (1 / (p - 1))
  have hc : 0 < c := Real.rpow_pos_of_pos hκ _
  have hc_pow : c ^ (p - 1) = κ := by
    rw [← Real.rpow_mul hκ.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hc_p : c ^ p = κ ^ (p / (p - 1)) := by
    rw [← Real.rpow_mul hκ.le]
    congr 1
    ring
  have hscaled_vec : ∀ y, ‖c • F y‖ ^ (p - 2) • (c • F y) = κ • (‖F y‖ ^ (p - 2) • F y) :=
    fun y ↦ by
      by_cases hFy : F y = 0
      · simp [hFy]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _),
          smul_smul, smul_smul]
        congr 1
        have hc_comb : c ^ (p - 2) * c = κ := by
          rw [← Real.rpow_add_one hc.ne', show p - 2 + 1 = p - 1 by ring, hc_pow]
        calc c ^ (p - 2) * ‖F y‖ ^ (p - 2) * c
            = (c ^ (p - 2) * c) * ‖F y‖ ^ (p - 2) := by ring
          _ = κ * ‖F y‖ ^ (p - 2) := by rw [hc_comb]
  have hFκ_p : ContDiffOn ℝ 1 (fun x ↦ ‖c • F x‖ ^ (p - 2) • (c • F x)) Ω :=
    (contDiffOn_const.smul hFp).congr fun x _ ↦ hscaled_vec x
  have hFκ_c : ContinuousOn (fun x ↦ c • F x) Ω := continuousOn_const.smul hFc
  have hpic := setIntegral_mul_norm_gradient_rpow_add_eq_picone (μ := μ)
    hp hΩ hV hFκ_p hFκ_c hu hsupp hsub
  have hint1 := integrableOn_mul_norm_gradient_rpow (μ := μ) hΩ hp0 hV.continuousOn hu hsupp hsub
  have hint2 : IntegrableOn (fun x ↦ (p - 1) * V x * ‖c • F x‖ ^ p * |u x| ^ p) Ω μ :=
    integrableOn_mul_of_vanish hΩ
      ((continuousOn_const.mul hV.continuousOn).mul
        (hFκ_c.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
      (contDiff_abs_rpow_comp hp hu).continuous.continuousOn hsupp hsub
      fun x hx ↦ by simp [hx, Real.zero_rpow hp0.ne']
  have hI2_eq : ∫ x in Ω, (p - 1) * V x * ‖c • F x‖ ^ p * |u x| ^ p ∂μ =
      (p - 1) * κ ^ (p / (p - 1)) * ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _), hc_p]
    ring
  have hdiv_eq : ∫ x in Ω,
        euclideanDiv (fun y ↦ (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y)) x * |u x| ^ p ∂μ =
      κ * ∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    have hfun : (fun y ↦ (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y)) =
        fun y ↦ κ • ((V y * ‖F y‖ ^ (p - 2)) • F y) := by
      ext y
      calc (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y)
          = V y • (‖c • F y‖ ^ (p - 2) • (c • F y)) := mul_smul ..
        _ = V y • (κ • (‖F y‖ ^ (p - 2) • F y)) := by rw [hscaled_vec y]
        _ = κ • (V y • (‖F y‖ ^ (p - 2) • F y)) := smul_comm ..
        _ = κ • ((V y * ‖F y‖ ^ (p - 2)) • F y) := by rw [mul_smul]
    rw [hfun, euclideanDiv_const_smul]
    ring
  have hrem_eq : ∫ x in Ω, V x * piconeResidual p (gradient u x) (u x • (c • F x)) ∂μ =
      ∫ x in Ω, V x * piconeResidual p (gradient u x) ((c * u x) • F x) ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [smul_smul, mul_comm (u x) c]
  rw [integral_add hint1 hint2, hI2_eq, hdiv_eq, hrem_eq] at hpic
  have hκ_div : κ ^ (p / (p - 1)) / κ = κ ^ (1 / (p - 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one κ, ← Real.rpow_add hκ]
    congr 1
    field_simp [hp1.ne']
    ring
  have hscale := congrArg (fun t ↦ t / (p * κ)) hpic
  calc (∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ) / (p * κ) +
          ((p - 1) / p) * κ ^ (1 / (p - 1)) * (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ)
      = ((∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ) +
          (p - 1) * κ ^ (p / (p - 1)) * (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ)) / (p * κ) := by
        rw [← hκ_div]
        field_simp [hp0.ne', hκ.ne']
    _ = (κ * (∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) +
          ∫ x in Ω, V x * piconeResidual p (gradient u x) ((c * u x) • F x) ∂μ) / (p * κ) := hscale
    _ = (1 / p) * (∫ x in Ω,
            euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) +
          (1 / (p * κ)) * ∫ x in Ω,
            V x * piconeResidual p (gradient u x) ((c * u x) • F x) ∂μ := by
        field_simp [hp0.ne', hκ.ne']

/-- Scaling-optimized weighted $L^p$-CKN identity with explicit Picone residual: when both
`I₁ = ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ` and `I₂ = ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ`
are positive, setting `κ₀ = (I₁ / I₂) ^ ((p - 1) / p)` yields the exact multiplicative CKN
identity. -/
theorem setIntegral_ckn_eq_with_residual {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) {F : E → E}
    (hFp : ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω) (hFc : ContinuousOn F Ω)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω)
    (hI₁ : 0 < ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ)
    (hI₂ : 0 < ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ) :
    let I₁ := ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ
    let I₂ := ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ
    let κ₀ := (I₁ / I₂) ^ ((p - 1) / p)
    I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) =
      (1 / p) * (∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) +
        (1 / (p * κ₀)) * ∫ x in Ω,
          V x * piconeResidual p (gradient u x) ((κ₀ ^ (1 / (p - 1)) * u x) • F x) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set I₁ := ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ
  set I₂ := ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ
  set κ₀ := (I₁ / I₂) ^ ((p - 1) / p)
  have hκ₀ : 0 < κ₀ := Real.rpow_pos_of_pos (div_pos hI₁ hI₂) _
  have hscaled := setIntegral_ckn_scaled_eq (μ := μ) hp hΩ hV hFp hFc hu hsupp hsub hκ₀
  have hterm1 : I₁ / (p * κ₀) = (1 / p) * (I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p)) := by
    have hdiv : I₁ / κ₀ = I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
      rw [show κ₀ = I₁ ^ ((p - 1) / p) / I₂ ^ ((p - 1) / p) from
          Real.div_rpow hI₁.le hI₂.le _,
        div_div_eq_mul_div, mul_comm, mul_div_assoc]
      have hI₁_pow : I₁ / I₁ ^ ((p - 1) / p) = I₁ ^ (1 / p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hI₁.le, ← Real.rpow_one_add' hI₁.le]
        · congr 1
          field_simp [hp0.ne']
          ring
        · have : 1 + -((p - 1) / p) = 1 / p := by field_simp [hp0.ne']; ring
          rw [this]
          positivity
      rw [hI₁_pow, mul_comm]
    rw [← div_div, div_right_comm, hdiv]
    ring
  have hterm2 : ((p - 1) / p) * κ₀ ^ (1 / (p - 1)) * I₂ =
      ((p - 1) / p) * (I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p)) := by
    have hκ₀_pow : κ₀ ^ (1 / (p - 1)) * I₂ = I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
      have hexp : (p - 1) / p * (1 / (p - 1)) = 1 / p := by
        field_simp [hp0.ne', hp1.ne']
      rw [show κ₀ ^ (1 / (p - 1)) = (I₁ / I₂) ^ (1 / p) by
          rw [← Real.rpow_mul (div_pos hI₁ hI₂).le, hexp],
        Real.div_rpow hI₁.le hI₂.le _, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [div_eq_mul_inv, ← Real.rpow_neg hI₂.le, ← Real.rpow_one_add' hI₂.le]
      · congr 1
        field_simp [hp0.ne']
        ring
      · have : 1 + -(1 / p) = (p - 1) / p := by field_simp [hp0.ne']; ring
        rw [this]
        positivity
    rw [mul_assoc, hκ₀_pow]
  have hlhs : I₁ / (p * κ₀) + ((p - 1) / p) * κ₀ ^ (1 / (p - 1)) * I₂ =
      I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
    rw [hterm1, hterm2]
    have hsum : (1 / p : ℝ) + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
    linear_combination (I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p)) * hsum
  exact hlhs.symm.trans hscaled

/-- Unconditional weighted $L^p$-CKN inequality on an open set `Ω` for `1 < p` and nonnegative `C¹`
weight `V`, valid without assuming positivity of the energy integrals. -/
theorem setIntegral_ckn_le {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x) {F : E → E}
    (hFp : ContDiffOn ℝ 1 (fun x ↦ ‖F x‖ ^ (p - 2) • F x) Ω) (hFc : ContinuousOn F Ω)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    (1 / p) * (∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ) ≤
      (∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ) ^ (1 / p) *
        (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set I₁ := ∫ x in Ω, V x * ‖gradient u x‖ ^ p ∂μ
  set I₂ := ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂μ
  set D := ∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p ∂μ
  have hI₁_nonneg : 0 ≤ I₁ :=
    setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (norm_nonneg _) _)
  have hI₂_nonneg : 0 ≤ I₂ :=
    setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound : ∀ κ : ℝ, 0 < κ →
      (1 / p) * D ≤ I₁ / (p * κ) + ((p - 1) / p) * κ ^ (1 / (p - 1)) * I₂ := fun κ hκ ↦ by
    have hscaled := setIntegral_ckn_scaled_eq (μ := μ) hp hΩ hV hFp hFc hu hsupp hsub hκ
    have hres_nonneg : 0 ≤ (1 / (p * κ)) * ∫ x in Ω,
        V x * piconeResidual p (gradient u x) ((κ ^ (1 / (p - 1)) * u x) • F x) ∂μ :=
      mul_nonneg (by positivity) (setIntegral_nonneg hΩ.measurableSet fun x hx ↦
        mul_nonneg (hV_nonneg x hx) (piconeResidual_nonneg hp _ _))
    linarith
  rcases hI₁_nonneg.eq_or_lt with hI₁_eq | hI₁_pos
  · rw [← hI₁_eq, Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_mul]
    rcases hI₂_nonneg.eq_or_lt with hI₂_eq | hI₂_pos
    · have h1 := hbound 1 zero_lt_one
      rw [← hI₁_eq, ← hI₂_eq] at h1
      simpa using h1
    · by_contra hgt
      push Not at hgt
      set c : ℝ := ((1 / p) * D) / (2 * ((p - 1) / p) * I₂)
      have hc : 0 < c := div_pos hgt (by positivity)
      set κ : ℝ := c ^ (p - 1)
      have hκ : 0 < κ := Real.rpow_pos_of_pos hc _
      have hκ_pow : κ ^ (1 / (p - 1)) = c := by
        rw [← Real.rpow_mul hc.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
      have hle := hbound κ hκ
      rw [← hI₁_eq, zero_div, zero_add, hκ_pow] at hle
      have hval : ((p - 1) / p) * c * I₂ = (1 / p) * D / 2 := by
        simp only [c]
        field_simp [hp0.ne', hp1.ne', hI₂_pos.ne']
      linarith
  · rcases hI₂_nonneg.eq_or_lt with hI₂_eq | hI₂_pos
    · rw [← hI₂_eq, Real.zero_rpow (div_ne_zero hp1.ne' hp0.ne'), mul_zero]
      by_contra hgt
      push Not at hgt
      have hD : 0 < D := pos_of_mul_pos_right hgt (by positivity)
      set κ : ℝ := 2 * I₁ / D
      have hκ : 0 < κ := div_pos (by positivity) hD
      have hle := hbound κ hκ
      rw [← hI₂_eq, mul_zero, add_zero] at hle
      have hval : I₁ / (p * κ) = (1 / p) * D / 2 := by
        simp only [κ]
        field_simp [hp0.ne', hI₁_pos.ne', hD.ne']
      linarith
    · have hid := setIntegral_ckn_eq_with_residual (μ := μ)
        hp hΩ hV hFp hFc hu hsupp hsub hI₁_pos hI₂_pos
      dsimp only at hid
      have hκ₀ : 0 < (I₁ / I₂) ^ ((p - 1) / p) :=
        Real.rpow_pos_of_pos (div_pos hI₁_pos hI₂_pos) _
      have hres_nonneg : 0 ≤ (1 / (p * (I₁ / I₂) ^ ((p - 1) / p))) * ∫ x in Ω,
          V x * piconeResidual p (gradient u x)
            ((((I₁ / I₂) ^ ((p - 1) / p)) ^ (1 / (p - 1)) * u x) • F x) ∂μ :=
        mul_nonneg (by positivity) (setIntegral_nonneg hΩ.measurableSet fun x hx ↦
          mul_nonneg (hV_nonneg x hx) (piconeResidual_nonneg hp _ _))
      linarith

end WeightedCKN

/-! ### 6. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete one-dimensional non-vacuity witness of the weighted $L^2$ vector-field Hardy identity:
for any smooth bump function `b : ContDiffBump (0 : ℝ)` (in particular `b 0 = 1 ≠ 0`), applying
`setIntegral_mul_norm_gradient_sq_eq_vectorField` with weight `V = 1` and vector field `F = id` on
`ℝ` yields the classical Heisenberg–uncertainty identity
`∫ x : ℝ, (deriv b x) ^ 2 = (∫ x : ℝ, (1 - x ^ 2) * b x ^ 2) + ∫ x : ℝ, (deriv b x + x * b x) ^ 2`.
-/
theorem setIntegral_deriv_sq_eq_vectorField_witness (b : ContDiffBump (0 : ℝ)) :
    ∫ x : ℝ, (deriv b x) ^ 2 =
      (∫ x : ℝ, (1 - x ^ 2) * b x ^ 2) + ∫ x : ℝ, (deriv b x + x * b x) ^ 2 := by
  have hid := setIntegral_mul_norm_gradient_sq_eq_vectorField (μ := volume) (Ω := (univ : Set ℝ))
    isOpen_univ (V := fun _ ↦ (1 : ℝ)) contDiffOn_const (F := id) contDiffOn_id
    (b.contDiff (n := 1)) b.hasCompactSupport (subset_univ _)
  have hdiv1 : ∀ x : ℝ, euclideanDiv (fun y : ℝ ↦ y) x = 1 := fun x ↦ by
    simpa [Function.id_def] using euclideanDiv_id_eq_finrank (E := ℝ) x
  simp only [Measure.restrict_univ, one_mul, gradient_eq_deriv', Real.norm_eq_abs, sq_abs,
    smul_eq_mul, id_eq, hdiv1] at hid
  rw [hid]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

end NonVacuityWitness

end MeasureTheory
