module

public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector `H^1_0` Divergence–Curl–Gradient Identity and Skew-Convective Gradient Estimates

This module develops vector-valued first-order `L^2` Sobolev calculus on `TauCeti.W1p` and
`TauCeti.w1p0Submodule` over arbitrary open subsets `Ω` without boundary regularity assumptions:

1. **Cross-derivative swap on `W^{1,2}_0(Ω)`**: for test functions `φ, ψ ∈ 𝓓(Ω, ℝ)` and directions
   `v, w ∈ E` on any finite-dimensional real inner product space `E` with additive Haar measure
   `mu`, integrating by parts swaps the directional gradients:
   `∫_Ω ⟪v, ∇φ⟫ ⟪w, ∇ψ⟫ dmu = ∫_Ω ⟪w, ∇φ⟫ ⟪v, ∇ψ⟫ dmu`. Continuity of the `L^2` directional
   gradient bilinear pairing extends this via `TauCeti.w1p0Submodule_subset_of_isClosed` to all
   `u, z ∈ w1p0Submodule mu Ω 2` (`TauCeti.w1p0_integral_inner_gradient_comm`).
2. **Vector `[H^1_0(Ω)]^d` divergence–curl–gradient identity**: over any open subset
   `Ω : Opens (EuclideanSpace ℝ (Fin d))`, combining weak partial projections `TauCeti.w1pPartialL`,
   weak divergence `TauCeti.w1pVecDiv`, weak curl-norm-squared `TauCeti.w1pVecCurlNormSq`, and
   Euclidean Parseval yields `‖w1pVecDiv u‖^2 + w1pVecCurlNormSq u = ∑ i, ‖W1p.gradient (u i)‖^2`
   whenever `∀ i, u i ∈ w1p0Submodule mu Ω 2` (`TauCeti.norm_w1pVecDiv_sq_add_curlNormSq_eq`),
   giving `‖w1pVecDiv u‖ ≤ w1pVecGradNorm u` (`TauCeti.norm_w1pVecDiv_le_w1pVecGradNorm`).
3. **Bochner `L^∞`–`L^2`–`L^2` skew-convective gradient Hölder bound**: for any velocity
   `u : Fin d → W1p mu Ω 2`, `uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)`, and
   `q : W1p mu Ω 2`, the Temam skew-convective gradient pairing `TauCeti.w1pSkewConvectiveGradForm`
   has an integrable integrand and obeys the dimension-free estimate
   `|w1pSkewConvectiveGradForm u uInf q| ≤ ‖uInf‖ * ‖∇q‖ * (w1pVecGradNorm u + (1/2) * ‖∇·u‖)`
   (`TauCeti.abs_w1pSkewConvectiveGradForm_le`), paired with
   `TauCeti.memLp_top_of_continuousOn_closure`.
4. **Sharpness and non-vacuity witnesses on `(0, 1)^2`**: without `w1p0Submodule`, the radial field
   `u(x) = (x_0, x_1)` on `(0, 1)^2` satisfies `w1pVecGradNorm u = √2 < 2 = ‖w1pVecDiv u‖`
   (`TauCeti.w1pVecGradNorm_lt_norm_w1pVecDiv_unitSquareRadialVec`), whereas the polynomial bubble
   field `u(x) = (x_0 (1 - x_0) x_1 (1 - x_1), 0)` lies in `[H^1_0((0, 1)^2)]^2 ∩ L^∞((0, 1)^2)^2`
   with strictly positive gradient and `L^∞` norms.

## Main declarations

* `TauCeti.integral_inner_gradient_testFunction_comm`,
  `TauCeti.setIntegral_inner_gradient_testFunction_comm`,
  `TauCeti.w1p_integrable_inner_gradient_mul`, `TauCeti.w1p0_integral_inner_gradient_comm`.
* `TauCeti.w1pPartialL`, `TauCeti.w1pVecDiv`, `TauCeti.w1pVecL2Inner`, `TauCeti.w1pVecGradInner`,
  `TauCeti.w1pVecGradNorm`, `TauCeti.w1pVecCurlNormSq`.
* `TauCeti.sum_norm_w1pPartialL_sq_eq`, `TauCeti.norm_w1pVecDiv_sq_add_curlNormSq_eq`,
  `TauCeti.norm_w1pVecDiv_sq_add_curlNormSq_eq_w1pVecGradNorm_sq`,
  `TauCeti.norm_w1pVecDiv_sq_le`, `TauCeti.norm_w1pVecDiv_le_w1pVecGradNorm`.
* `TauCeti.memLp_top_of_continuousOn_closure`,
  `TauCeti.norm_toLp_top_le_of_continuousOn_closure`, `TauCeti.norm_toLp_top_le_sSup_closure`,
  `TauCeti.w1pConvectiveVec`, `TauCeti.w1pSkewConvectiveGradForm`,
  `TauCeti.integrable_w1pSkewConvectiveGradForm_integrand`,
  `TauCeti.abs_w1pSkewConvectiveGradForm_le`,
  `TauCeti.abs_w1pSkewConvectiveGradForm_le_of_mem_w1p0Submodule`.
* `TauCeti.unitSquare`, `TauCeti.unitSquareRadialVec`,
  `TauCeti.w1pVecGradNorm_lt_norm_w1pVecDiv_unitSquareRadialVec`,
  `TauCeti.not_forall_unitSquareRadialVec_mem_w1p0Submodule`,
  `TauCeti.unitSquareBubbleFun`, `TauCeti.unitSquareBubbleVec`, `TauCeti.unitSquareBubbleInf`,
  `TauCeti.unitSquareBubbleVec_mem_w1p0Submodule`,
  `TauCeti.w1pVecGradNorm_unitSquareBubbleVec_pos`, `TauCeti.norm_unitSquareBubbleInf_pos`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Cross-Derivative Swap on `W^{1,2}_0(Ω)` -/

section W1pIntegrable

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- For any `u, z ∈ W^{1,2}(Ω)` and directions `v, w ∈ E`, the product `⟪v, ∇u⟫ ⟪w, ∇z⟫` is
integrable on `Ω`. -/
theorem w1p_integrable_inner_gradient_mul (u z : W1p mu Ω 2) (v w : E) :
    Integrable (fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ * ⟪w, W1p.gradient z x⟫_ℝ) (mu.restrict Ω) :=
  ((Lp.memLp (W1p.gradient u)).const_inner v).integrable_mul
    ((Lp.memLp (W1p.gradient z)).const_inner w)

private def w1pDirGradL (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) (v : E) :
    W1p mu Ω 2 →L[ℝ] Lp ℝ 2 (mu.restrict Ω) :=
  ((innerSL ℝ v).compLpL 2 (mu.restrict Ω)).comp W1p.gradient

private theorem w1pDirGradL_apply_ae (v : E) (u : W1p mu Ω 2) :
    ∀ᵐ x ∂mu.restrict Ω, w1pDirGradL mu Ω v u x = ⟪v, W1p.gradient u x⟫_ℝ := by
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (μ := mu.restrict Ω) (p := 2) (W1p.gradient u)]
    with x hx
  simpa only [w1pDirGradL, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hx

private theorem inner_w1pDirGradL_eq_setIntegral (u z : W1p mu Ω 2) (v w : E) :
    ⟪w1pDirGradL mu Ω v u, w1pDirGradL mu Ω w z⟫_ℝ =
      ∫ x in Ω, ⟪v, W1p.gradient u x⟫_ℝ * ⟪w, W1p.gradient z x⟫_ℝ ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [w1pDirGradL_apply_ae v u, w1pDirGradL_apply_ae w z] with x hu hz
  rw [RCLike.inner_apply, conj_trivial, hu, hz, mul_comm]

end W1pIntegrable

section CrossDerivativeSwap

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- For smooth compactly supported test functions `φ, ψ ∈ 𝓓(Ω, ℝ)` and directions `v, w ∈ E`,
integrating `⟪v, ∇φ⟫ ⟪w, ∇ψ⟫` over `E` against an additive Haar measure is symmetric in `(v, w)`. -/
theorem integral_inner_gradient_testFunction_comm (φ ψ : 𝓓(Ω, ℝ)) (v w : E) :
    ∫ x, ⟪v, gradient (φ : E → ℝ) x⟫_ℝ * ⟪w, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu =
      ∫ x, ⟪w, gradient (φ : E → ℝ) x⟫_ℝ * ⟪v, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu := by
  let U : E → ℝ × ℝ := fun x ↦ ((φ : E → ℝ) x, (ψ : E → ℝ) x)
  have hU : ContDiff ℝ 2 U := (φ.contDiff.of_le (by simp)).prodMk (ψ.contDiff.of_le (by simp))
  have hsupp : HasCompactSupport U := by
    refine HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_union, not_or] at hnot
    exact hx (Prod.ext (image_eq_zero_of_notMem_tsupport (f := (φ : E → ℝ)) hnot.1)
      (image_eq_zero_of_notMem_tsupport (f := (ψ : E → ℝ)) hnot.2))
  let B₀ : (ℝ × ℝ) →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (B₀.flip.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).flip
  have hB : ∀ (z₁ z₂ : E) (x : E), B (fderiv ℝ U x z₁) (fderiv ℝ U x z₂) =
      ⟪z₁, gradient (φ : E → ℝ) x⟫_ℝ * ⟪z₂, gradient (ψ : E → ℝ) x⟫_ℝ := by
    intro z₁ z₂ x
    have hfU : fderiv ℝ U x = (fderiv ℝ (φ : E → ℝ) x).prod (fderiv ℝ (ψ : E → ℝ) x) :=
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.prodMk
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    have hgrad : ∀ (g : E → ℝ) (z : E), fderiv ℝ g x z = ⟪z, gradient g x⟫_ℝ := fun g z ↦ by
      rw [← inner_gradient_left, real_inner_comm]
    rw [hfU]
    simp only [B, B₀, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.prod_apply, hgrad]
    rfl
  simpa only [hB] using integral_bilinear_fderiv_apply_comm (μ := mu) B hU hsupp v w

/-- Set-integral form of `TauCeti.integral_inner_gradient_testFunction_comm` on `Ω`. -/
theorem setIntegral_inner_gradient_testFunction_comm (φ ψ : 𝓓(Ω, ℝ)) (v w : E) :
    ∫ x in Ω, ⟪v, gradient (φ : E → ℝ) x⟫_ℝ * ⟪w, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu =
      ∫ x in Ω, ⟪w, gradient (φ : E → ℝ) x⟫_ℝ * ⟪v, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu := by
  have hout : ∀ z₁ z₂ : E,
      ∫ x in Ω, ⟪z₁, gradient (φ : E → ℝ) x⟫_ℝ * ⟪z₂, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu =
        ∫ x, ⟪z₁, gradient (φ : E → ℝ) x⟫_ℝ * ⟪z₂, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu := fun z₁ z₂ ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]
  rw [hout v w, hout w v, integral_inner_gradient_testFunction_comm]

/-- **Cross-derivative swap on `W^{1,2}_0(Ω)`.** For any open set `Ω ⊆ E` (with no boundary
regularity or boundedness assumed), any `u, z ∈ W^{1,2}_0(Ω)`, and any directions `v, w ∈ E`,
`∫_Ω ⟪v, ∇u⟫ ⟪w, ∇z⟫ dmu = ∫_Ω ⟪w, ∇u⟫ ⟪v, ∇z⟫ dmu`. -/
theorem w1p0_integral_inner_gradient_comm {u z : W1p mu Ω 2}
    (hu : u ∈ w1p0Submodule mu Ω 2) (hz : z ∈ w1p0Submodule mu Ω 2) (v w : E) :
    ∫ x in Ω, ⟪v, W1p.gradient u x⟫_ℝ * ⟪w, W1p.gradient z x⟫_ℝ ∂mu =
      ∫ x in Ω, ⟪w, W1p.gradient u x⟫_ℝ * ⟪v, W1p.gradient z x⟫_ℝ ∂mu := by
  have htest_grad : ∀ (φ : 𝓓(Ω, ℝ)) (y : E),
      w1pDirGradL mu Ω y (W1p.ofTestFunctionₗ mu Ω 2 φ) =ᵐ[mu.restrict Ω]
        fun x ↦ ⟪y, gradient (φ : E → ℝ) x⟫_ℝ := fun φ y ↦ by
    filter_upwards [w1pDirGradL_apply_ae y (W1p.ofTestFunctionₗ mu Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Ω) 2 φ] with x hx hφ
    rw [hx, W1p.gradient_ofTestFunctionₗ, hφ]
  have htest_pair : ∀ (φ ψ : 𝓓(Ω, ℝ)) (y₁ y₂ : E),
      ⟪w1pDirGradL mu Ω y₁ (W1p.ofTestFunctionₗ mu Ω 2 φ),
        w1pDirGradL mu Ω y₂ (W1p.ofTestFunctionₗ mu Ω 2 ψ)⟫_ℝ =
        ∫ x in Ω, ⟪y₁, gradient (φ : E → ℝ) x⟫_ℝ * ⟪y₂, gradient (ψ : E → ℝ) x⟫_ℝ ∂mu := by
    intro φ ψ y₁ y₂
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [htest_grad φ y₁, htest_grad ψ y₂] with x h₁ h₂
    rw [RCLike.inner_apply, conj_trivial, h₁, h₂, mul_comm]
  have hstep1 : ∀ ψ : 𝓓(Ω, ℝ),
      ⟪w1pDirGradL mu Ω v u, w1pDirGradL mu Ω w (W1p.ofTestFunctionₗ mu Ω 2 ψ)⟫_ℝ =
        ⟪w1pDirGradL mu Ω w u, w1pDirGradL mu Ω v (W1p.ofTestFunctionₗ mu Ω 2 ψ)⟫_ℝ := fun ψ ↦ by
    refine w1p0Submodule_subset_of_isClosed (isClosed_eq
      ((w1pDirGradL mu Ω v).continuous.inner continuous_const)
      ((w1pDirGradL mu Ω w).continuous.inner continuous_const)) (fun φ ↦ ?_) hu
    change ⟪w1pDirGradL mu Ω v (W1p.ofTestFunctionₗ mu Ω 2 φ),
        w1pDirGradL mu Ω w (W1p.ofTestFunctionₗ mu Ω 2 ψ)⟫_ℝ =
      ⟪w1pDirGradL mu Ω w (W1p.ofTestFunctionₗ mu Ω 2 φ),
        w1pDirGradL mu Ω v (W1p.ofTestFunctionₗ mu Ω 2 ψ)⟫_ℝ
    rw [htest_pair, htest_pair, setIntegral_inner_gradient_testFunction_comm]
  have hpair : ⟪w1pDirGradL mu Ω v u, w1pDirGradL mu Ω w z⟫_ℝ =
      ⟪w1pDirGradL mu Ω w u, w1pDirGradL mu Ω v z⟫_ℝ :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq
      (continuous_const.inner (w1pDirGradL mu Ω w).continuous)
      (continuous_const.inner (w1pDirGradL mu Ω v).continuous)) hstep1 hz
  rwa [inner_w1pDirGradL_eq_setIntegral, inner_w1pDirGradL_eq_setIntegral] at hpair

end CrossDerivativeSwap

/-! ### 2. Vector Sobolev Operators and the `[H^1_0(Ω)]^d` Divergence–Curl–Gradient Identity -/

section VectorSobolev

variable {d : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `j`-th weak partial derivative projection `∂_j : W^{1,2}(Ω) →L[ℝ] L^2(Ω)` on
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
def w1pPartialL (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    W1p mu Ω 2 →L[ℝ] Lp ℝ 2 (mu.restrict Ω) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.single j (1 : ℝ))).compLpL 2 (mu.restrict Ω)).comp W1p.gradient

theorem w1pPartialL_def (j : Fin d) :
    w1pPartialL mu Ω j =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single j (1 : ℝ))).compLpL 2 (mu.restrict Ω)).comp W1p.gradient := rfl

/-- Almost everywhere on `Ω`, `w1pPartialL mu Ω j u` pairs `EuclideanSpace.single j 1` with `∇u`. -/
theorem w1pPartialL_apply_ae_inner (j : Fin d) (u : W1p mu Ω 2) :
    ∀ᵐ x ∂mu.restrict Ω,
      w1pPartialL mu Ω j u x = ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ := by
  filter_upwards [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (μ := mu.restrict Ω) (p := 2)
    (W1p.gradient u)] with x hx
  simpa only [w1pPartialL_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply] using hx

/-- Almost everywhere on `Ω`, `w1pPartialL mu Ω j u` evaluates coordinate `j` of `∇u`. -/
theorem w1pPartialL_apply_ae (j : Fin d) (u : W1p mu Ω 2) :
    ∀ᵐ x ∂mu.restrict Ω, w1pPartialL mu Ω j u x = (W1p.gradient u x).ofLp j := by
  filter_upwards [w1pPartialL_apply_ae_inner j u] with x hx
  rw [hx, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

/-- Euclidean Parseval identity for weak partial derivatives:
`∑ j, ‖w1pPartialL mu Ω j u‖ ^ 2 = ‖W1p.gradient u‖ ^ 2`. -/
theorem sum_norm_w1pPartialL_sq_eq (u : W1p mu Ω 2) :
    ∑ j : Fin d, ‖w1pPartialL mu Ω j u‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  have hint : ∀ j : Fin d, Integrable (fun x ↦ ‖w1pPartialL mu Ω j u x‖ ^ 2) (mu.restrict Ω) :=
    fun j ↦ (Lp.memLp (w1pPartialL mu Ω j u)).norm.integrable_sq
  simp_rw [fun j ↦ (Lp.integral_norm_sq_eq_norm_sq (w1pPartialL mu Ω j u)).symm]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae ?_
  filter_upwards [Filter.eventually_all.2 fun j ↦ w1pPartialL_apply_ae j u] with x hx
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j, Real.norm_eq_abs, sq_abs]

/-- Coordinate cross-derivative swap on `W^{1,2}_0(Ω)`: `⟪∂_i u, ∂_j z⟫ = ⟪∂_j u, ∂_i z⟫`. -/
theorem w1p0_inner_w1pPartialL_comm {u z : W1p mu Ω 2}
    (hu : u ∈ w1p0Submodule mu Ω 2) (hz : z ∈ w1p0Submodule mu Ω 2) (i j : Fin d) :
    ⟪w1pPartialL mu Ω i u, w1pPartialL mu Ω j z⟫_ℝ =
      ⟪w1pPartialL mu Ω j u, w1pPartialL mu Ω i z⟫_ℝ := by
  have hpair : ∀ a b : Fin d, ⟪w1pPartialL mu Ω a u, w1pPartialL mu Ω b z⟫_ℝ =
      ∫ x in Ω, ⟪EuclideanSpace.single a (1 : ℝ), W1p.gradient u x⟫_ℝ *
        ⟪EuclideanSpace.single b (1 : ℝ), W1p.gradient z x⟫_ℝ ∂mu := fun a b ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialL_apply_ae_inner a u, w1pPartialL_apply_ae_inner b z] with x ha hb
    rw [RCLike.inner_apply, conj_trivial, ha, hb, mul_comm]
  rw [hpair i j, hpair j i]
  exact w1p0_integral_inner_gradient_comm hu hz
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- Weak divergence `∇ · u = ∑ i, ∂_i u_i` of `u : Fin d → W^{1,2}(Ω)` in `L^2(Ω)`. -/
def w1pVecDiv (u : Fin d → W1p mu Ω 2) : Lp ℝ 2 (mu.restrict Ω) :=
  ∑ i : Fin d, w1pPartialL mu Ω i (u i)

theorem w1pVecDiv_def (u : Fin d → W1p mu Ω 2) :
    w1pVecDiv u = ∑ i : Fin d, w1pPartialL mu Ω i (u i) := rfl

@[simp, grind =]
theorem w1pVecDiv_zero : w1pVecDiv (0 : Fin d → W1p mu Ω 2) = 0 := by simp [w1pVecDiv_def]

@[simp, grind =]
theorem w1pVecDiv_add (u v : Fin d → W1p mu Ω 2) :
    w1pVecDiv (u + v) = w1pVecDiv u + w1pVecDiv v := by
  simp [w1pVecDiv_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem w1pVecDiv_neg (u : Fin d → W1p mu Ω 2) : w1pVecDiv (-u) = -w1pVecDiv u := by
  simp [w1pVecDiv_def, Finset.sum_neg_distrib]

@[simp, grind =]
theorem w1pVecDiv_sub (u v : Fin d → W1p mu Ω 2) :
    w1pVecDiv (u - v) = w1pVecDiv u - w1pVecDiv v := by
  simp [w1pVecDiv_def, Finset.sum_sub_distrib]

@[simp, grind =]
theorem w1pVecDiv_smul (c : ℝ) (u : Fin d → W1p mu Ω 2) : w1pVecDiv (c • u) = c • w1pVecDiv u := by
  simp [w1pVecDiv_def, Finset.smul_sum]

/-- Almost everywhere on `Ω`, `w1pVecDiv u` equals `∑ i, (∇(u i)(x))_i`. -/
theorem w1pVecDiv_apply_ae (u : Fin d → W1p mu Ω 2) :
    ∀ᵐ x ∂mu.restrict Ω, w1pVecDiv u x = ∑ i : Fin d, (W1p.gradient (u i) x).ofLp i := by
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
      (fun i ↦ w1pPartialL mu Ω i (u i)),
    Filter.eventually_all.2 fun i ↦ w1pPartialL_apply_ae i (u i)] with x hx hc
  rw [w1pVecDiv_def, hx]
  exact Finset.sum_congr rfl fun i _ ↦ hc i

/-- Vector `L^2(Ω)` inner product `∑ i, ⟪u_i, v_i⟫_{L^2(Ω)}` on `Fin d → W^{1,2}(Ω)`. -/
def w1pVecL2Inner (u v : Fin d → W1p mu Ω 2) : ℝ :=
  ∑ i : Fin d, ⟪W1p.value (u i), W1p.value (v i)⟫_ℝ

theorem w1pVecL2Inner_def (u v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u v = ∑ i : Fin d, ⟪W1p.value (u i), W1p.value (v i)⟫_ℝ := rfl

/-- Symmetry of `TauCeti.w1pVecL2Inner`. -/
theorem w1pVecL2Inner_comm (u v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u v = w1pVecL2Inner v u :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

@[simp, grind =]
theorem w1pVecL2Inner_zero_left (v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner (0 : Fin d → W1p mu Ω 2) v = 0 := by simp [w1pVecL2Inner_def]

@[simp, grind =]
theorem w1pVecL2Inner_zero_right (u : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u (0 : Fin d → W1p mu Ω 2) = 0 := by simp [w1pVecL2Inner_def]

@[simp, grind =]
theorem w1pVecL2Inner_add_left (u₁ u₂ v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner (u₁ + u₂) v = w1pVecL2Inner u₁ v + w1pVecL2Inner u₂ v := by
  simp [w1pVecL2Inner_def, inner_add_left, Finset.sum_add_distrib]

@[simp, grind =]
theorem w1pVecL2Inner_add_right (u v₁ v₂ : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u (v₁ + v₂) = w1pVecL2Inner u v₁ + w1pVecL2Inner u v₂ := by
  simp [w1pVecL2Inner_def, inner_add_right, Finset.sum_add_distrib]

@[simp, grind =]
theorem w1pVecL2Inner_smul_left (c : ℝ) (u v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner (c • u) v = c * w1pVecL2Inner u v := by
  simp [w1pVecL2Inner_def, inner_smul_left, Finset.mul_sum]

@[simp, grind =]
theorem w1pVecL2Inner_smul_right (c : ℝ) (u v : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u (c • v) = c * w1pVecL2Inner u v := by
  simp [w1pVecL2Inner_def, inner_smul_right, Finset.mul_sum]

/-- Diagonal evaluation of `TauCeti.w1pVecL2Inner` as the sum of squared component `L^2` norms. -/
theorem w1pVecL2Inner_self (u : Fin d → W1p mu Ω 2) :
    w1pVecL2Inner u u = ∑ i : Fin d, ‖W1p.value (u i)‖ ^ 2 := by simp [w1pVecL2Inner_def]

/-- Nonnegativity of `TauCeti.w1pVecL2Inner u u`. -/
theorem w1pVecL2Inner_self_nonneg (u : Fin d → W1p mu Ω 2) : 0 ≤ w1pVecL2Inner u u := by
  rw [w1pVecL2Inner_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vector gradient `L^2(Ω)` inner product `∑ i, ⟪∇u_i, ∇v_i⟫_{L^2(Ω)}` on `Fin d → W^{1,2}(Ω)`. -/
def w1pVecGradInner (u v : Fin d → W1p mu Ω 2) : ℝ :=
  ∑ i : Fin d, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ

theorem w1pVecGradInner_def (u v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u v = ∑ i : Fin d, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ := rfl

/-- Symmetry of `TauCeti.w1pVecGradInner`. -/
theorem w1pVecGradInner_comm (u v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u v = w1pVecGradInner v u :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

@[simp, grind =]
theorem w1pVecGradInner_zero_left (v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner (0 : Fin d → W1p mu Ω 2) v = 0 := by
  simp [w1pVecGradInner_def]

@[simp, grind =]
theorem w1pVecGradInner_zero_right (u : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u (0 : Fin d → W1p mu Ω 2) = 0 := by
  simp [w1pVecGradInner_def]

@[simp, grind =]
theorem w1pVecGradInner_add_left (u₁ u₂ v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner (u₁ + u₂) v = w1pVecGradInner u₁ v + w1pVecGradInner u₂ v := by
  simp [w1pVecGradInner_def, inner_add_left, Finset.sum_add_distrib]

@[simp, grind =]
theorem w1pVecGradInner_add_right (u v₁ v₂ : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u (v₁ + v₂) = w1pVecGradInner u v₁ + w1pVecGradInner u v₂ := by
  simp [w1pVecGradInner_def, inner_add_right, Finset.sum_add_distrib]

@[simp, grind =]
theorem w1pVecGradInner_smul_left (c : ℝ) (u v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner (c • u) v = c * w1pVecGradInner u v := by
  simp [w1pVecGradInner_def, inner_smul_left, Finset.mul_sum]

@[simp, grind =]
theorem w1pVecGradInner_smul_right (c : ℝ) (u v : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u (c • v) = c * w1pVecGradInner u v := by
  simp [w1pVecGradInner_def, inner_smul_right, Finset.mul_sum]

/-- Diagonal evaluation of `TauCeti.w1pVecGradInner` as the sum of squared gradient norms. -/
theorem w1pVecGradInner_self (u : Fin d → W1p mu Ω 2) :
    w1pVecGradInner u u = ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 := by simp [w1pVecGradInner_def]

/-- Nonnegativity of `TauCeti.w1pVecGradInner u u`. -/
theorem w1pVecGradInner_self_nonneg (u : Fin d → W1p mu Ω 2) : 0 ≤ w1pVecGradInner u u := by
  rw [w1pVecGradInner_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vector `H^1` seminorm `‖∇u‖_{L^2(Ω)} = √(∑ i, ‖∇u_i‖_{L^2(Ω)}^2)` on `Fin d → W^{1,2}(Ω)`. -/
def w1pVecGradNorm (u : Fin d → W1p mu Ω 2) : ℝ :=
  Real.sqrt (∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2)

theorem w1pVecGradNorm_def (u : Fin d → W1p mu Ω 2) :
    w1pVecGradNorm u = Real.sqrt (∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2) := rfl

/-- Nonnegativity of `TauCeti.w1pVecGradNorm`. -/
theorem w1pVecGradNorm_nonneg (u : Fin d → W1p mu Ω 2) : 0 ≤ w1pVecGradNorm u :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem w1pVecGradNorm_sq (u : Fin d → W1p mu Ω 2) :
    w1pVecGradNorm u ^ 2 = ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem w1pVecGradNorm_zero : w1pVecGradNorm (0 : Fin d → W1p mu Ω 2) = 0 := by
  simp [w1pVecGradNorm_def]

@[simp, grind =]
theorem w1pVecGradNorm_neg (u : Fin d → W1p mu Ω 2) : w1pVecGradNorm (-u) = w1pVecGradNorm u := by
  simp [w1pVecGradNorm_def]

/-- Absolute homogeneity of `TauCeti.w1pVecGradNorm` under real scalar multiplication. -/
theorem w1pVecGradNorm_smul (c : ℝ) (u : Fin d → W1p mu Ω 2) :
    w1pVecGradNorm (c • u) = |c| * w1pVecGradNorm u := by
  have hsum : ∑ i : Fin d, ‖W1p.gradient ((c • u) i)‖ ^ 2 =
      c ^ 2 * ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [w1pVecGradNorm_def, w1pVecGradNorm_def, hsum, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Cauchy–Schwarz inequality for `TauCeti.w1pVecGradInner` and `TauCeti.w1pVecGradNorm`. -/
theorem abs_w1pVecGradInner_le (u v : Fin d → W1p mu Ω 2) :
    |w1pVecGradInner u v| ≤ w1pVecGradNorm u * w1pVecGradNorm v := by
  have h1 : |w1pVecGradInner u v| ≤ ∑ i : Fin d, ‖W1p.gradient (u i)‖ * ‖W1p.gradient (v i)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ abs_real_inner_le_norm _ _)
  have hcs : (∑ i : Fin d, ‖W1p.gradient (u i)‖ * ‖W1p.gradient (v i)‖) ^ 2 ≤
      (w1pVecGradNorm u * w1pVecGradNorm v) ^ 2 := by
    rw [mul_pow, w1pVecGradNorm_sq, w1pVecGradNorm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact h1.trans (le_of_sq_le_sq hcs (mul_nonneg (w1pVecGradNorm_nonneg u)
    (w1pVecGradNorm_nonneg v)))

/-- Triangle inequality for `TauCeti.w1pVecGradNorm`. -/
theorem w1pVecGradNorm_add_le (u v : Fin d → W1p mu Ω 2) :
    w1pVecGradNorm (u + v) ≤ w1pVecGradNorm u + w1pVecGradNorm v := by
  have hsq : w1pVecGradNorm (u + v) ^ 2 ≤ (w1pVecGradNorm u + w1pVecGradNorm v) ^ 2 := by
    have hexp : w1pVecGradNorm (u + v) ^ 2 =
        w1pVecGradNorm u ^ 2 + 2 * w1pVecGradInner u v + w1pVecGradNorm v ^ 2 := by
      rw [w1pVecGradNorm_sq, w1pVecGradNorm_sq, w1pVecGradNorm_sq, ← w1pVecGradInner_self,
        ← w1pVecGradInner_self, ← w1pVecGradInner_self, w1pVecGradInner_add_left,
        w1pVecGradInner_add_right, w1pVecGradInner_add_right, w1pVecGradInner_comm v u]
      ring
    nlinarith [(le_abs_self _).trans (abs_w1pVecGradInner_le u v)]
  exact le_of_sq_le_sq hsq (add_nonneg (w1pVecGradNorm_nonneg u) (w1pVecGradNorm_nonneg v))

/-- Weak curl-norm-squared `(1 / 2) * ∑ i, ∑ j, ‖∂_j u_i - ∂_i u_j‖_{L^2(Ω)}^2` on
`Fin d → W^{1,2}(Ω)`. -/
def w1pVecCurlNormSq (u : Fin d → W1p mu Ω 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    ‖w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)‖ ^ 2

theorem w1pVecCurlNormSq_def (u : Fin d → W1p mu Ω 2) :
    w1pVecCurlNormSq u = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      ‖w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)‖ ^ 2 := rfl

/-- Nonnegativity of `TauCeti.w1pVecCurlNormSq`. -/
theorem w1pVecCurlNormSq_nonneg (u : Fin d → W1p mu Ω 2) : 0 ≤ w1pVecCurlNormSq u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem w1pVecCurlNormSq_zero : w1pVecCurlNormSq (0 : Fin d → W1p mu Ω 2) = 0 := by
  simp [w1pVecCurlNormSq_def]

@[simp, grind =]
theorem w1pVecCurlNormSq_neg (u : Fin d → W1p mu Ω 2) :
    w1pVecCurlNormSq (-u) = w1pVecCurlNormSq u := by
  rw [w1pVecCurlNormSq_def, w1pVecCurlNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : w1pPartialL mu Ω j ((-u) i) - w1pPartialL mu Ω i ((-u) j) =
      -(w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)) := by
    simp only [Pi.neg_apply, map_neg]; abel
  rw [h, norm_neg]

/-- Quadratic scaling of `TauCeti.w1pVecCurlNormSq` under real scalar multiplication. -/
theorem w1pVecCurlNormSq_smul (c : ℝ) (u : Fin d → W1p mu Ω 2) :
    w1pVecCurlNormSq (c • u) = c ^ 2 * w1pVecCurlNormSq u := by
  rw [w1pVecCurlNormSq_def, w1pVecCurlNormSq_def]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      ‖w1pPartialL mu Ω j ((c • u) i) - w1pPartialL mu Ω i ((c • u) j)‖ ^ 2) =
      c ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
        ‖w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : w1pPartialL mu Ω j ((c • u) i) - w1pPartialL mu Ω i ((c • u) j) =
        c • (w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)) := by
      simp only [Pi.smul_apply, map_smul, smul_sub]
    rw [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum]; ring

/-- **Exact `[H^1_0(Ω)]^d` divergence–curl–gradient identity.** For any open `Ω ⊆ ℝ^d` (without
boundary regularity) and any `u : Fin d → W^{1,2}(Ω)` whose components lie in `W^{1,2}_0(Ω)`,
`‖∇ · u‖_{L^2(Ω)}^2 + (1 / 2) ∑_{i, j} ‖∂_j u_i - ∂_i u_j‖_{L^2(Ω)}^2 = ∑_i ‖∇u_i‖_{L^2(Ω)}^2`. -/
theorem norm_w1pVecDiv_sq_add_curlNormSq_eq {u : Fin d → W1p mu Ω 2}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule mu Ω 2) :
    ‖w1pVecDiv u‖ ^ 2 + w1pVecCurlNormSq u = ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 := by
  have hdiv_sq : ‖w1pVecDiv u‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ⟪w1pPartialL mu Ω j (u i), w1pPartialL mu Ω i (u j)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, w1pVecDiv_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ w1p0_inner_w1pPartialL_comm (hu i) (hu j) i j
  have hcurl : ∑ i : Fin d, ∑ j : Fin d,
      ‖w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)‖ ^ 2 =
      2 * (∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialL mu Ω j (u i)‖ ^ 2) -
        2 * ∑ i : Fin d, ∑ j : Fin d,
          ⟪w1pPartialL mu Ω j (u i), w1pPartialL mu Ω i (u j)⟫_ℝ := by
    have hexp : ∀ i j : Fin d,
        ‖w1pPartialL mu Ω j (u i) - w1pPartialL mu Ω i (u j)‖ ^ 2 =
          (‖w1pPartialL mu Ω j (u i)‖ ^ 2 + ‖w1pPartialL mu Ω i (u j)‖ ^ 2) -
            2 * ⟪w1pPartialL mu Ω j (u i), w1pPartialL mu Ω i (u j)⟫_ℝ := fun i j ↦ by
      rw [norm_sub_sq_real]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ ‖w1pPartialL mu Ω i (u j)‖ ^ 2)]
    ring
  have hparseval : (∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialL mu Ω j (u i)‖ ^ 2) =
      ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sum_norm_w1pPartialL_sq_eq (u i)
  rw [hdiv_sq, w1pVecCurlNormSq_def, hcurl, hparseval]; ring

/-- Equivalent squared-seminorm form of `TauCeti.norm_w1pVecDiv_sq_add_curlNormSq_eq`. -/
theorem norm_w1pVecDiv_sq_add_curlNormSq_eq_w1pVecGradNorm_sq {u : Fin d → W1p mu Ω 2}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule mu Ω 2) :
    ‖w1pVecDiv u‖ ^ 2 + w1pVecCurlNormSq u = w1pVecGradNorm u ^ 2 := by
  rw [norm_w1pVecDiv_sq_add_curlNormSq_eq hu, w1pVecGradNorm_sq]

/-- Dimension-free squared `L^2(Ω)` divergence bound on `[H^1_0(Ω)]^d`:
`‖∇ · u‖_{L^2(Ω)}^2 ≤ ∑ i, ‖∇u_i‖_{L^2(Ω)}^2`. -/
theorem norm_w1pVecDiv_sq_le {u : Fin d → W1p mu Ω 2}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule mu Ω 2) :
    ‖w1pVecDiv u‖ ^ 2 ≤ ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 := by
  linarith [norm_w1pVecDiv_sq_add_curlNormSq_eq hu, w1pVecCurlNormSq_nonneg u]

/-- Dimension-free `L^2(Ω)` divergence bound on `[H^1_0(Ω)]^d`:
`‖w1pVecDiv u‖ ≤ w1pVecGradNorm u`. -/
theorem norm_w1pVecDiv_le_w1pVecGradNorm {u : Fin d → W1p mu Ω 2}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule mu Ω 2) :
    ‖w1pVecDiv u‖ ≤ w1pVecGradNorm u :=
  le_of_sq_le_sq (by rw [w1pVecGradNorm_sq]; exact norm_w1pVecDiv_sq_le hu)
    (w1pVecGradNorm_nonneg u)

end VectorSobolev

/-! ### 3. Continuous-Closure `L^∞` Helper and Skew-Convective Gradient Hölder Estimate -/

section MemLpTopClosure

variable {E F : Type*} [MeasurableSpace E] [MetricSpace E] [ProperSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F]

/-- On a bounded open set `Ω` of a proper metric space `E`, any map `g : E → F` continuous on
`closure Ω` belongs to `L^∞(Ω, mu)` for every measure `mu` on `E`. -/
theorem memLp_top_of_continuousOn_closure (mu : Measure E) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → F}
    (hg : ContinuousOn g (closure (Ω : Set E))) :
    MemLp g ⊤ (mu.restrict Ω) := by
  have hK : IsCompact (closure (Ω : Set E)) := hΩ.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact memLp_top_of_bound
    (hg.aestronglyMeasurable_of_subset_isCompact hK Ω.isOpen.measurableSet subset_closure) C
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2
      (.of_forall fun x hx ↦ hC x (subset_closure hx)))

/-- Explicit uniform upper bound and nonnegativity for the `L^∞(Ω, mu)` norm of
`memLp_top_of_continuousOn_closure`. -/
theorem norm_toLp_top_le_of_continuousOn_closure (mu : Measure E) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → F}
    (hg : ContinuousOn g (closure (Ω : Set E))) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ closure (Ω : Set E), ‖g x‖ ≤ C) :
    0 ≤ ‖(memLp_top_of_continuousOn_closure mu hΩ hg).toLp g‖ ∧
      ‖(memLp_top_of_continuousOn_closure mu hΩ hg).toLp g‖ ≤ C := by
  refine ⟨norm_nonneg _, Lp.norm_le_of_ae_bound_top hC0 ?_⟩
  filter_upwards [(memLp_top_of_continuousOn_closure mu hΩ hg).coeFn_toLp,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx]; exact hC x (subset_closure hxΩ)

/-- On a nonempty bounded open set `Ω`, the `L^∞(Ω, mu)` norm of `g` is nonnegative and bounded by
`sSup ((fun x ↦ ‖g x‖) '' closure Ω)`. -/
theorem norm_toLp_top_le_sSup_closure (mu : Measure E) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hΩne : (Ω : Set E).Nonempty) {g : E → F}
    (hg : ContinuousOn g (closure (Ω : Set E))) :
    0 ≤ ‖(memLp_top_of_continuousOn_closure mu hΩ hg).toLp g‖ ∧
      ‖(memLp_top_of_continuousOn_closure mu hΩ hg).toLp g‖ ≤
        sSup ((fun x ↦ ‖g x‖) '' closure (Ω : Set E)) := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  have hbdd : BddAbove ((fun x ↦ ‖g x‖) '' closure (Ω : Set E)) :=
    (hΩ.isCompact_closure.image_of_continuousOn hg.norm).bddAbove
  exact norm_toLp_top_le_of_continuousOn_closure mu hΩ hg
    ((norm_nonneg (g x₀)).trans (le_csSup hbdd ⟨x₀, subset_closure hx₀, rfl⟩))
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩

end MemLpTopClosure

section ConvectiveGradForm

variable {d : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise convective derivative vector `((uInf · ∇) v)(x) = ∑ j, uInf_j(x) ∂_j v(x)` in
`EuclideanSpace ℝ (Fin d)`. -/
def w1pConvectiveVec (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω))
    (v : Fin d → W1p mu Ω 2) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, (uInf x).ofLp j •
    WithLp.toLp 2 (fun i : Fin d ↦ (W1p.gradient (v i) x).ofLp j)

theorem w1pConvectiveVec_def (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω))
    (v : Fin d → W1p mu Ω 2) (x : EuclideanSpace ℝ (Fin d)) :
    w1pConvectiveVec uInf v x = ∑ j : Fin d, (uInf x).ofLp j •
      WithLp.toLp 2 (fun i : Fin d ↦ (W1p.gradient (v i) x).ofLp j) := rfl

@[simp, grind =]
theorem w1pConvectiveVec_ofLp (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω))
    (v : Fin d → W1p mu Ω 2) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (w1pConvectiveVec uInf v x).ofLp i = ⟪uInf x, W1p.gradient (v i) x⟫_ℝ := by
  rw [w1pConvectiveVec_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Temam skew-symmetric convective gradient pairing
`∫_Ω (((u · ∇) u + (1/2) (∇ · u) u) · ∇q) dmu` evaluated using an `L^∞(Ω)` representative `uInf` of
the transport velocity and a scalar pressure test `q ∈ W^{1,2}(Ω)`. -/
def w1pSkewConvectiveGradForm (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) : ℝ :=
  ∫ x in Ω, (∑ i : Fin d,
    (⟪uInf x, W1p.gradient (u i) x⟫_ℝ +
      (1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) *
      (W1p.gradient q x).ofLp i) ∂mu

theorem w1pSkewConvectiveGradForm_def (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf q =
      ∫ x in Ω, (∑ i : Fin d,
        (⟪uInf x, W1p.gradient (u i) x⟫_ℝ +
          (1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) *
          (W1p.gradient q x).ofLp i) ∂mu := rfl

/-- Inner-product representation of `TauCeti.w1pSkewConvectiveGradForm` via
`TauCeti.w1pConvectiveVec`. -/
theorem w1pSkewConvectiveGradForm_eq_setIntegral_inner (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf q =
      ∫ x in Ω, ⟪w1pConvectiveVec uInf u x + (1 / 2 : ℝ) • (w1pVecDiv u x • uInf x),
        W1p.gradient q x⟫_ℝ ∂mu := by
  rw [w1pSkewConvectiveGradForm_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  change (⟪uInf x, W1p.gradient (u i) x⟫_ℝ + (1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) *
      (W1p.gradient q x).ofLp i =
    (W1p.gradient q x).ofLp i *
      ((w1pConvectiveVec uInf u x).ofLp i + (1 / 2 : ℝ) * (w1pVecDiv u x * (uInf x).ofLp i))
  rw [w1pConvectiveVec_ofLp]; ring

/-- Any two `L^∞(Ω)` representatives agreeing almost everywhere on `Ω` with `W1p.value (u i)` are
equal in `L^∞(Ω)` and induce the same skew-convective gradient pairing. -/
theorem w1pSkewConvectiveGradForm_congr_uInf (u : Fin d → W1p mu Ω 2)
    {uInf₁ uInf₂ : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)}
    (h₁ : ∀ᵐ x ∂mu.restrict Ω, ∀ i : Fin d, (uInf₁ x).ofLp i = W1p.value (u i) x)
    (h₂ : ∀ᵐ x ∂mu.restrict Ω, ∀ i : Fin d, (uInf₂ x).ofLp i = W1p.value (u i) x)
    (q : W1p mu Ω 2) :
    uInf₁ = uInf₂ ∧
      w1pSkewConvectiveGradForm u uInf₁ q = w1pSkewConvectiveGradForm u uInf₂ q := by
  have heq : uInf₁ = uInf₂ := Lp.ext (by
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    ext i; exact (hx₁ i).trans (hx₂ i).symm)
  exact ⟨heq, heq ▸ rfl⟩

private lemma memLp_two_grad_coord (q : W1p mu Ω 2) (i : Fin d) :
    MemLp (fun x ↦ (W1p.gradient q x).ofLp i) 2 (mu.restrict Ω) :=
  MemLp.of_le (Lp.memLp (W1p.gradient q)).norm
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient q)))
    (.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        PiLp.norm_apply_le (W1p.gradient q x) i)

private lemma integrable_convective_part (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    Integrable (fun x ↦ ∑ i : Fin d,
      ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i) (mu.restrict Ω) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have h1 : MemLp (fun x ↦ ⟪uInf x, W1p.gradient (u i) x⟫_ℝ) 2 (mu.restrict Ω) := by
    refine MemLp.of_le ((Lp.memLp (W1p.gradient (u i))).norm.const_mul ‖uInf‖)
      ((Lp.aestronglyMeasurable uInf).inner (Lp.aestronglyMeasurable (W1p.gradient (u i)))) ?_
    filter_upwards [Lp.ae_norm_le_norm_top uInf] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact h1.integrable_mul (memLp_two_grad_coord q i)

private lemma integrable_div_part (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    Integrable (fun x ↦ ∑ i : Fin d,
      ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i)
      (mu.restrict Ω) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hq := memLp_two_grad_coord q i
  have h2 : MemLp (fun x ↦ (uInf x).ofLp i * (W1p.gradient q x).ofLp i) 2 (mu.restrict Ω) := by
    refine MemLp.of_le (hq.const_mul ‖uInf‖)
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable uInf)).mul hq.aestronglyMeasurable) ?_
    filter_upwards [Lp.ae_norm_le_norm_top uInf] with x hx
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((PiLp.norm_apply_le (uInf x) i).trans hx) (norm_nonneg _)
  have hprod := ((Lp.memLp (w1pVecDiv u)).integrable_mul h2).const_mul (1 / 2 : ℝ)
  exact hprod.congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)

/-- Integrability of the skew-convective gradient integrand on `Ω`. -/
theorem integrable_w1pSkewConvectiveGradForm_integrand (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    Integrable (fun x ↦ ∑ i : Fin d,
      (⟪uInf x, W1p.gradient (u i) x⟫_ℝ +
        (1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) *
        (W1p.gradient q x).ofLp i) (mu.restrict Ω) := by
  convert (integrable_convective_part u uInf q).add (integrable_div_part u uInf q) using 1
  ext x
  simp only [Pi.add_apply, ← Finset.sum_add_distrib, add_mul]

@[simp, grind =]
theorem w1pSkewConvectiveGradForm_zero_right (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) :
    w1pSkewConvectiveGradForm u uInf 0 = 0 := by
  rw [w1pSkewConvectiveGradForm_def]
  have hzero : W1p.gradient (0 : W1p mu Ω 2) = 0 := map_zero W1p.gradient
  rw [hzero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (mu.restrict (Ω : Set _))] with x hx
  change ∑ i : Fin d,
    (⟪uInf x, W1p.gradient (u i) x⟫_ℝ +
      (1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) *
      (((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (mu.restrict (Ω : Set _))) x).ofLp i) = 0
  rw [hx]
  simp

@[simp, grind =]
theorem w1pSkewConvectiveGradForm_add_right (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q₁ q₂ : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf (q₁ + q₂) =
      w1pSkewConvectiveGradForm u uInf q₁ + w1pSkewConvectiveGradForm u uInf q₂ := by
  rw [w1pSkewConvectiveGradForm_def, w1pSkewConvectiveGradForm_def, w1pSkewConvectiveGradForm_def,
    ← integral_add (integrable_w1pSkewConvectiveGradForm_integrand u uInf q₁)
      (integrable_w1pSkewConvectiveGradForm_integrand u uInf q₂)]
  refine integral_congr_ae ?_
  rw [map_add W1p.gradient]
  filter_upwards [Lp.coeFn_add (W1p.gradient q₁) (W1p.gradient q₂)] with x hx
  simp only [Pi.add_apply, hx, PiLp.add_apply, ← Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem w1pSkewConvectiveGradForm_smul_right (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (c : ℝ) (q : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf (c • q) = c * w1pSkewConvectiveGradForm u uInf q := by
  rw [w1pSkewConvectiveGradForm_def, w1pSkewConvectiveGradForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hsmul : W1p.gradient (c • q) = c • W1p.gradient q := map_smul W1p.gradient c q
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient q)] with x hx
  simp only [Pi.smul_apply, hx, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem w1pSkewConvectiveGradForm_neg_right (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf (-q) = -w1pSkewConvectiveGradForm u uInf q := by
  simpa using w1pSkewConvectiveGradForm_smul_right u uInf (-1 : ℝ) q

@[simp, grind =]
theorem w1pSkewConvectiveGradForm_sub_right (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q₁ q₂ : W1p mu Ω 2) :
    w1pSkewConvectiveGradForm u uInf (q₁ - q₂) =
      w1pSkewConvectiveGradForm u uInf q₁ - w1pSkewConvectiveGradForm u uInf q₂ := by
  rw [sub_eq_add_neg, w1pSkewConvectiveGradForm_add_right, w1pSkewConvectiveGradForm_neg_right,
    ← sub_eq_add_neg]

/-- **Bochner `L^∞`–`L^2`–`L^2` Hölder bound for the skew-convective gradient pairing.**
With exact constants `1` and `1 / 2` and no dimensional `√d` factor,
`|w1pSkewConvectiveGradForm u uInf q| ≤ ‖uInf‖ * ‖∇q‖ * (w1pVecGradNorm u + (1/2) * ‖∇·u‖)`. -/
theorem abs_w1pSkewConvectiveGradForm_le (u : Fin d → W1p mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    |w1pSkewConvectiveGradForm u uInf q| ≤
      ‖uInf‖ * ‖W1p.gradient q‖ * (w1pVecGradNorm u + (1 / 2 : ℝ) * ‖w1pVecDiv u‖) := by
  let ν := mu.restrict Ω
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.sqrt (∑ i : Fin d, ‖W1p.gradient (u i) x‖ ^ 2)
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin d, ‖W1p.gradient (u i) x‖ ^ 2) ν :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      ((Lp.aestronglyMeasurable (W1p.gradient (u i))).norm).pow 2).congr
      (.of_forall fun x ↦ by simp)
  have hG_sq : (fun x ↦ ‖G x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ‖W1p.gradient (u i) x‖ ^ 2 := by
    ext x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hint (i : Fin d) : Integrable (fun x ↦ ‖W1p.gradient (u i) x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient (u i))).aestronglyMeasurable).1
      (Lp.memLp (W1p.gradient (u i)))
  have hG_memLp : MemLp G 2 ν :=
    (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hsum_meas)).2
      (hG_sq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hint i)
  have hG_norm : ‖hG_memLp.toLp G‖ = w1pVecGradNorm u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (w1pVecGradNorm_nonneg u)).1 ?_
    rw [MemLp.norm_toLp_sq hG_memLp, w1pVecGradNorm_sq, hG_sq,
      integral_finsetSum Finset.univ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦ W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u i)
  let hQ_memLp : MemLp (fun x ↦ ‖W1p.gradient q x‖) 2 ν := (Lp.memLp (W1p.gradient q)).norm
  have hQ_norm : ‖hQ_memLp.toLp _‖ = ‖W1p.gradient q‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient q)), ← Lp.norm_def]
  let hD_memLp : MemLp (fun x ↦ ‖w1pVecDiv u x‖) 2 ν := (Lp.memLp (w1pVecDiv u)).norm
  have hD_norm : ‖hD_memLp.toLp _‖ = ‖w1pVecDiv u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (w1pVecDiv u)), ← Lp.norm_def]
  have hF₁_bound : |∫ x, (∑ i : Fin d,
      ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i) ∂ν| ≤
      ‖uInf‖ * ‖W1p.gradient q‖ * w1pVecGradNorm u := by
    have hae : ∀ᵐ x ∂ν, ‖∑ i : Fin d,
        ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i‖ ≤
        ‖uInf‖ * (‖W1p.gradient q x‖ * G x) := by
      filter_upwards [Lp.ae_norm_le_norm_top uInf] with x hx
      have hrewrite : (∑ i : Fin d,
          ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i) =
          ⟪uInf x, ∑ i : Fin d, (W1p.gradient q x).ofLp i • W1p.gradient (u i) x⟫_ℝ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
      have hvec : ‖∑ i : Fin d, (W1p.gradient q x).ofLp i • W1p.gradient (u i) x‖ ≤
          ‖W1p.gradient q x‖ * G x := by
        have htri : ‖∑ i : Fin d, (W1p.gradient q x).ofLp i • W1p.gradient (u i) x‖ ≤
            ∑ i : Fin d, |(W1p.gradient q x).ofLp i| * ‖W1p.gradient (u i) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])
        have hcs : (∑ i : Fin d, |(W1p.gradient q x).ofLp i| * ‖W1p.gradient (u i) x‖) ^ 2 ≤
            (‖W1p.gradient q x‖ * G x) ^ 2 := by
          rw [mul_pow, EuclideanSpace.real_norm_sq_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i ↦ |(W1p.gradient q x).ofLp i|) (fun i ↦ ‖W1p.gradient (u i) x‖)
        exact htri.trans (le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
      rw [hrewrite]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hx hvec (norm_nonneg _) (norm_nonneg _))
    have hQG_le : ∫ x, ‖W1p.gradient q x‖ * G x ∂ν ≤ ‖W1p.gradient q‖ * w1pVecGradNorm u := by
      have hinner : ∫ x, ‖W1p.gradient q x‖ * G x ∂ν = ⟪hQ_memLp.toLp _, hG_memLp.toLp G⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hQ_memLp.coeFn_toLp, hG_memLp.coeFn_toLp] with x hQ hG
        rw [RCLike.inner_apply, conj_trivial, hQ, hG, mul_comm]
      rw [hinner, ← hQ_norm, ← hG_norm]
      exact real_inner_le_norm _ _
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (∑ i : Fin d,
          ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i) ∂ν‖
        ≤ ∫ x, ‖uInf‖ * (‖W1p.gradient q x‖ * G x) ∂ν :=
          norm_integral_le_of_norm_le ((hQ_memLp.integrable_mul hG_memLp).const_mul ‖uInf‖) hae
      _ = ‖uInf‖ * ∫ x, ‖W1p.gradient q x‖ * G x ∂ν := integral_const_mul _ _
      _ ≤ ‖uInf‖ * (‖W1p.gradient q‖ * w1pVecGradNorm u) :=
          mul_le_mul_of_nonneg_left hQG_le (norm_nonneg _)
      _ = ‖uInf‖ * ‖W1p.gradient q‖ * w1pVecGradNorm u := (mul_assoc _ _ _).symm
  have hF₂_bound : |∫ x, (∑ i : Fin d,
      ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i) ∂ν| ≤
      (1 / 2 : ℝ) * ‖uInf‖ * ‖W1p.gradient q‖ * ‖w1pVecDiv u‖ := by
    have hae : ∀ᵐ x ∂ν, ‖∑ i : Fin d,
        ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i‖ ≤
        ((1 / 2 : ℝ) * ‖uInf‖) * (‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖) := by
      filter_upwards [Lp.ae_norm_le_norm_top uInf] with x hx
      have hrewrite : (∑ i : Fin d,
          ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i) =
          (1 / 2 : ℝ) * w1pVecDiv u x * ⟪uInf x, W1p.gradient q x⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        change ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i =
          (1 / 2 : ℝ) * w1pVecDiv u x * ((W1p.gradient q x).ofLp i * (uInf x).ofLp i)
        ring
      rw [hrewrite, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
      have hinner : ‖⟪uInf x, W1p.gradient q x⟫_ℝ‖ ≤ ‖uInf‖ * ‖W1p.gradient q x‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      calc (1 / 2 : ℝ) * ‖w1pVecDiv u x‖ * ‖⟪uInf x, W1p.gradient q x⟫_ℝ‖
          ≤ (1 / 2 : ℝ) * ‖w1pVecDiv u x‖ * (‖uInf‖ * ‖W1p.gradient q x‖) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = ((1 / 2 : ℝ) * ‖uInf‖) * (‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖) := by ring
    have hQD_le : ∫ x, ‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖ ∂ν ≤
        ‖W1p.gradient q‖ * ‖w1pVecDiv u‖ := by
      have hinner : ∫ x, ‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖ ∂ν =
          ⟪hQ_memLp.toLp _, hD_memLp.toLp _⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hQ_memLp.coeFn_toLp, hD_memLp.coeFn_toLp] with x hQ hD
        rw [RCLike.inner_apply, conj_trivial, hQ, hD, mul_comm]
      rw [hinner, ← hQ_norm, ← hD_norm]
      exact real_inner_le_norm _ _
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (∑ i : Fin d,
          ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i) ∂ν‖
        ≤ ∫ x, ((1 / 2 : ℝ) * ‖uInf‖) * (‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖) ∂ν :=
          norm_integral_le_of_norm_le
            ((hQ_memLp.integrable_mul hD_memLp).const_mul ((1 / 2 : ℝ) * ‖uInf‖)) hae
      _ = ((1 / 2 : ℝ) * ‖uInf‖) * ∫ x, ‖W1p.gradient q x‖ * ‖w1pVecDiv u x‖ ∂ν :=
          integral_const_mul _ _
      _ ≤ ((1 / 2 : ℝ) * ‖uInf‖) * (‖W1p.gradient q‖ * ‖w1pVecDiv u‖) :=
          mul_le_mul_of_nonneg_left hQD_le (by positivity)
      _ = (1 / 2 : ℝ) * ‖uInf‖ * ‖W1p.gradient q‖ * ‖w1pVecDiv u‖ := by ring
  have hsplit : w1pSkewConvectiveGradForm u uInf q =
      (∫ x, (∑ i : Fin d, ⟪uInf x, W1p.gradient (u i) x⟫_ℝ * (W1p.gradient q x).ofLp i) ∂ν) +
        ∫ x, (∑ i : Fin d,
          ((1 / 2 : ℝ) * w1pVecDiv u x * (uInf x).ofLp i) * (W1p.gradient q x).ofLp i) ∂ν := by
    rw [w1pSkewConvectiveGradForm_def,
      ← integral_add (integrable_convective_part u uInf q) (integrable_div_part u uInf q)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hF₁_bound hF₂_bound).trans_eq (by ring))

/-- On `[H^1_0(Ω)]^d`, combining `TauCeti.abs_w1pSkewConvectiveGradForm_le` with
`‖w1pVecDiv u‖ ≤ w1pVecGradNorm u` gives the constant-`3 / 2` estimate. -/
theorem abs_w1pSkewConvectiveGradForm_le_of_mem_w1p0Submodule {u : Fin d → W1p mu Ω 2}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule mu Ω 2)
    (uInf : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (mu.restrict Ω)) (q : W1p mu Ω 2) :
    |w1pSkewConvectiveGradForm u uInf q| ≤
      (3 / 2 : ℝ) * ‖uInf‖ * ‖W1p.gradient q‖ * w1pVecGradNorm u := by
  have hdiv := norm_w1pVecDiv_le_w1pVecGradNorm hu
  calc |w1pSkewConvectiveGradForm u uInf q|
      ≤ ‖uInf‖ * ‖W1p.gradient q‖ * (w1pVecGradNorm u + (1 / 2 : ℝ) * ‖w1pVecDiv u‖) :=
        abs_w1pSkewConvectiveGradForm_le u uInf q
    _ ≤ ‖uInf‖ * ‖W1p.gradient q‖ * (w1pVecGradNorm u + (1 / 2 : ℝ) * w1pVecGradNorm u) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (3 / 2 : ℝ) * ‖uInf‖ * ‖W1p.gradient q‖ * w1pVecGradNorm u := by ring

end ConvectiveGradForm

/-! ### 4. Sharpness and Non-Vacuity Witnesses on `unitSquare = (0, 1)^2` -/

section Witnesses

/-- The open planar unit square `(0, 1)^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 1}
  is_open' := by
    have hEq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 1} =
        ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Ioo (0 : ℝ) 1 := by ext x; simp [mem_Ioo]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem unitSquare_def :
    (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 1} := rfl

@[simp, grind =]
theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 1 := Iff.rfl

/-- The open unit square `(0, 1)^2` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquare :
    Bornology.IsBounded (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  have h0 := hx 0; have h1 := hx 1
  have hb0 : ‖x 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [h0.1, h0.2]
  have hb1 : ‖x 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [h1.1, h1.2]
  linarith

/-- The open unit square `(0, 1)^2` is nonempty. -/
theorem nonempty_unitSquare : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num⟩

/-- The planar Lebesgue measure of `(0, 1)^2` equals `1`. -/
theorem volume_unitSquare : volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1 := by ext x; simp [Set.mem_pi, mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    unitSquare.isOpen.measurableSet.nullMeasurableSet, hpre, Real.volume_pi_Ioo]
  simp

/-- The radial linear vector field `x ↦ (x_0, x_1)` on `(0, 1)^2` in `[W^{1,2}((0, 1)^2)]^2`. -/
def unitSquareRadialVec (i : Fin 2) : W1p volume unitSquare 2 :=
  (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
    isBounded_unitSquare
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single i (1 : ℝ)))).choose

/-- Almost everywhere on `(0, 1)^2`, `W1p.value (unitSquareRadialVec i)` evaluates coordinate `i`.
-/
theorem value_unitSquareRadialVec_ae (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (unitSquareRadialVec i) x = x.ofLp i := by
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
    isBounded_unitSquare (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single i (1 : ℝ)))).choose_spec.1] with x hx
  rw [unitSquareRadialVec, hx]
  simp [EuclideanSpace.inner_single_left]

/-- Almost everywhere on `(0, 1)^2`, `W1p.gradient (unitSquareRadialVec i)` equals the `i`-th
standard basis vector. -/
theorem gradient_unitSquareRadialVec_ae (i : Fin 2) :
    ∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.gradient (unitSquareRadialVec i) x = EuclideanSpace.single i (1 : ℝ) := by
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
    isBounded_unitSquare (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single i (1 : ℝ)))).choose_spec.2] with x hx
  simpa [unitSquareRadialVec] using hx

/-- On `(0, 1)^2`, the radial field `x ↦ (x_0, x_1)` has total squared gradient norm `2`. -/
theorem sum_norm_gradient_unitSquareRadialVec_sq :
    ∑ i : Fin 2, ‖W1p.gradient (unitSquareRadialVec i)‖ ^ 2 = 2 := by
  have hcomp : ∀ i : Fin 2, ‖W1p.gradient (unitSquareRadialVec i)‖ ^ 2 = 1 := fun i ↦ by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : (fun x ↦ ‖W1p.gradient (unitSquareRadialVec i) x‖ ^ 2) =ᵐ[volume.restrict unitSquare]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [gradient_unitSquareRadialVec_ae i] with x hx
      rw [hx, (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 i, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, volume_unitSquare, ENNReal.toReal_one]
  simp [hcomp]

/-- On `(0, 1)^2`, `w1pVecGradNorm unitSquareRadialVec = √2`. -/
theorem w1pVecGradNorm_unitSquareRadialVec :
    w1pVecGradNorm unitSquareRadialVec = Real.sqrt 2 := by
  rw [w1pVecGradNorm_def, sum_norm_gradient_unitSquareRadialVec_sq]

/-- On `(0, 1)^2`, the radial field `x ↦ (x_0, x_1)` has `‖w1pVecDiv u‖^2 = 4`. -/
theorem norm_w1pVecDiv_unitSquareRadialVec_sq :
    ‖w1pVecDiv unitSquareRadialVec‖ ^ 2 = 4 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun x ↦ ‖w1pVecDiv unitSquareRadialVec x‖ ^ 2) =ᵐ[volume.restrict unitSquare]
      fun _ ↦ (4 : ℝ) := by
    filter_upwards [w1pVecDiv_apply_ae unitSquareRadialVec,
      gradient_unitSquareRadialVec_ae 0, gradient_unitSquareRadialVec_ae 1] with x hdiv h0 h1
    rw [hdiv, Fin.sum_univ_two, h0, h1]
    norm_num [PiLp.single_apply]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ, volume_unitSquare, ENNReal.toReal_one, one_mul]

/-- On `(0, 1)^2`, `‖w1pVecDiv unitSquareRadialVec‖ = 2`. -/
theorem norm_w1pVecDiv_unitSquareRadialVec : ‖w1pVecDiv unitSquareRadialVec‖ = 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
    (by rw [norm_w1pVecDiv_unitSquareRadialVec_sq]; norm_num)

/-- **Sharpness counterexample without `w1p0Submodule`.** On `(0, 1)^2`, `u(x) = (x_0, x_1)`
satisfies `w1pVecGradNorm u = √2 < 2 = ‖w1pVecDiv u‖`, showing `‖w1pVecDiv u‖ ≤ w1pVecGradNorm u`
fails without `w1p0Submodule`. -/
theorem w1pVecGradNorm_lt_norm_w1pVecDiv_unitSquareRadialVec :
    w1pVecGradNorm unitSquareRadialVec < ‖w1pVecDiv unitSquareRadialVec‖ := by
  rw [w1pVecGradNorm_unitSquareRadialVec, norm_w1pVecDiv_unitSquareRadialVec]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Consequently, `unitSquareRadialVec` does not have all components in
`w1p0Submodule volume unitSquare 2`. -/
theorem not_forall_unitSquareRadialVec_mem_w1p0Submodule :
    ¬ ∀ i : Fin 2, unitSquareRadialVec i ∈ w1p0Submodule volume unitSquare 2 :=
  fun h ↦ (norm_w1pVecDiv_le_w1pVecGradNorm h).not_gt
    w1pVecGradNorm_lt_norm_w1pVecDiv_unitSquareRadialVec

/-- Scalar polynomial bubble `b(x) = x_0 (1 - x_0) x_1 (1 - x_1)` vanishing on `∂(0, 1)^2`. -/
def unitSquareBubbleFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 1 * (1 - x.ofLp 1))

theorem unitSquareBubbleFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareBubbleFun x = x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 1 * (1 - x.ofLp 1)) := rfl

/-- Smoothness of the polynomial bubble `TauCeti.unitSquareBubbleFun`. -/
theorem contDiff_unitSquareBubbleFun : ContDiff ℝ ⊤ unitSquareBubbleFun := by
  have heq : unitSquareBubbleFun = fun x ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x *
        (1 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) *
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x *
          (1 - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x)) := rfl
  rw [heq]; fun_prop

private theorem unitSquareBubbleFun_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitSquareBubbleFun x = 0 := by
  have hclosed : IsClosed
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ y.ofLp i ∧ y.ofLp i ≤ 1} := by
    have hEq : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ y.ofLp i ∧ y.ofLp i ≤ 1} =
        ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Icc (0 : ℝ) 1 := by ext y; simp [mem_Icc]
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hsub : closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y | ∀ i : Fin 2, 0 ≤ y.ofLp i ∧ y.ofLp i ≤ 1} :=
    closure_minimal (fun _ hy i ↦ ⟨(hy i).1.le, (hy i).2.le⟩) hclosed
  have hx_cl : ∀ i : Fin 2, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := hsub hx.1
  have hx_not_open : ¬ ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < 1 := by
    simpa only [unitSquare.isOpen.interior_eq, SetLike.mem_coe, mem_unitSquare_iff] using hx.2
  push Not at hx_not_open
  obtain ⟨i, hi⟩ := hx_not_open
  fin_cases i
  · by_cases h0 : 0 < x.ofLp 0
    · simp [unitSquareBubbleFun_def, le_antisymm (hx_cl 0).2 (hi h0)]
    · simp [unitSquareBubbleFun_def, le_antisymm (not_lt.1 h0) (hx_cl 0).1]
  · by_cases h0 : 0 < x.ofLp 1
    · simp [unitSquareBubbleFun_def, le_antisymm (hx_cl 1).2 (hi h0)]
    · simp [unitSquareBubbleFun_def, le_antisymm (not_lt.1 h0) (hx_cl 1).1]

/-- Scalar polynomial bubble `b(x) = x_0 (1 - x_0) x_1 (1 - x_1)` in `W^{1,2}((0, 1)^2)`. -/
def unitSquareBubbleScalar : W1p volume unitSquare 2 :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := unitSquare)
    (p := 2) isOpen_univ (contDiff_unitSquareBubbleFun.of_le le_top).contDiffOn
    isBounded_unitSquare.isCompact_closure subset_closure (subset_univ _)).choose

private theorem value_unitSquareBubbleScalar_ae :
    W1p.value unitSquareBubbleScalar =ᵐ[volume.restrict unitSquare] unitSquareBubbleFun := by
  rw [unitSquareBubbleScalar]
  exact (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitSquare) (p := 2) isOpen_univ
    (contDiff_unitSquareBubbleFun.of_le le_top).contDiffOn
    isBounded_unitSquare.isCompact_closure subset_closure (subset_univ _)).choose_spec.1

private theorem gradient_unitSquareBubbleScalar_ae :
    W1p.gradient unitSquareBubbleScalar =ᵐ[volume.restrict unitSquare]
      gradient unitSquareBubbleFun := by
  rw [unitSquareBubbleScalar]
  exact (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitSquare) (p := 2) isOpen_univ
    (contDiff_unitSquareBubbleFun.of_le le_top).contDiffOn
    isBounded_unitSquare.isCompact_closure subset_closure (subset_univ _)).choose_spec.2

/-- Nonzero planar bubble vector field `x ↦ (x_0 (1 - x_0) x_1 (1 - x_1), 0)` in
`[W^{1,2}_0((0, 1)^2)]^2`. -/
def unitSquareBubbleVec (i : Fin 2) : W1p volume unitSquare 2 :=
  if i = 0 then unitSquareBubbleScalar else 0

/-- Every component of `TauCeti.unitSquareBubbleVec` belongs to `w1p0Submodule volume unitSquare 2`.
-/
theorem unitSquareBubbleVec_mem_w1p0Submodule (i : Fin 2) :
    unitSquareBubbleVec i ∈ w1p0Submodule volume unitSquare 2 := by
  fin_cases i
  · simpa [unitSquareBubbleVec] using
      W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) isBounded_unitSquare
        contDiff_unitSquareBubbleFun.continuous.continuousOn
        (fun _ hx ↦ unitSquareBubbleFun_eq_zero_of_mem_frontier hx)
        value_unitSquareBubbleScalar_ae
  · simp [unitSquareBubbleVec]

/-- The vector gradient norm of `TauCeti.unitSquareBubbleVec` is strictly positive, confirming
non-vacuity of the `[H^1_0((0, 1)^2)]^2` divergence–curl–gradient identity and bound. -/
theorem w1pVecGradNorm_unitSquareBubbleVec_pos : 0 < w1pVecGradNorm unitSquareBubbleVec := by
  have hgrad_ne : W1p.gradient unitSquareBubbleScalar ≠ 0 := by
    intro hzero
    have hg := gradient_unitSquareBubbleScalar_ae.symm
    rw [hzero] at hg
    have hae0 : gradient unitSquareBubbleFun =ᵐ[volume.restrict unitSquare] 0 :=
      hg.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    have hopen : IsOpen ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | gradient unitSquareBubbleFun x ≠ 0}) :=
      unitSquare.isOpen.inter
        (isOpen_ne_fun (contDiff_unitSquareBubbleFun.continuous_gradient (by simp))
          continuous_const)
    have hmeas0 : volume ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | gradient unitSquareBubbleFun x ≠ 0}) = 0 := by
      have h1 : volume.restrict unitSquare {x | gradient unitSquareBubbleFun x ≠ 0} = 0 :=
        ae_iff.1 hae0
      rwa [Measure.restrict_apply' unitSquare.isOpen.measurableSet, inter_comm] at h1
    have hempty := (hopen.measure_eq_zero_iff volume).1 hmeas0
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      t • EuclideanSpace.single 0 (1 : ℝ) + (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    have hγ_mem : γ (1 / 4) ∈ unitSquare := fun i ↦ by
      fin_cases i <;> norm_num [γ, PiLp.single_apply]
    have hgrad0 : gradient unitSquareBubbleFun (γ (1 / 4)) = 0 := by
      by_contra hne
      exact eq_empty_iff_forall_notMem.1 hempty (γ (1 / 4)) ⟨hγ_mem, hne⟩
    have hfderiv0 : fderiv ℝ unitSquareBubbleFun (γ (1 / 4)) = 0 := gradient_eq_zero_iff.1 hgrad0
    have hγ_diff : DifferentiableAt ℝ γ (1 / 4) :=
      (differentiableAt_id.smul_const _).add (differentiableAt_const _)
    have hd_zero : HasDerivAt (unitSquareBubbleFun ∘ γ) 0 (1 / 4) := by
      have hdiff := contDiff_unitSquareBubbleFun.differentiable (by simp) (γ (1 / 4))
      simpa only [hfderiv0, zero_apply] using
        hdiff.hasFDerivAt.comp_hasDerivAt (1 / 4) hγ_diff.hasDerivAt
    have hpoly : unitSquareBubbleFun ∘ γ = fun t : ℝ ↦ (1 / 4 : ℝ) * t - (1 / 4 : ℝ) * (t * t) := by
      ext t
      simp only [Function.comp_apply, unitSquareBubbleFun_def, γ, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      norm_num; ring
    have hd_pos : HasDerivAt (unitSquareBubbleFun ∘ γ) (1 / 8 : ℝ) (1 / 4) := by
      rw [hpoly]
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t) ((1 / 4 : ℝ) * 1) (1 / 4) :=
        (hasDerivAt_id (1 / 4 : ℝ)).const_mul (1 / 4 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (t * t))
          ((1 / 4 : ℝ) * (1 * (1 / 4 : ℝ) + (1 / 4 : ℝ) * 1)) (1 / 4) :=
        ((hasDerivAt_id (1 / 4 : ℝ)).mul (hasDerivAt_id (1 / 4 : ℝ))).const_mul (1 / 4 : ℝ)
      exact (h1.sub h2).congr_deriv (by norm_num)
    have heq := hd_zero.unique hd_pos
    norm_num at heq
  rw [w1pVecGradNorm_def, Real.sqrt_pos, Fin.sum_univ_two]
  have hpos0 : 0 < ‖W1p.gradient (unitSquareBubbleVec 0)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 hgrad_ne)
  linarith [sq_nonneg ‖W1p.gradient (unitSquareBubbleVec 1)‖]

/-- Pointwise vector polynomial bubble `x ↦ (b(x), 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareBubbleVecFun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  unitSquareBubbleFun x • EuclideanSpace.single 0 (1 : ℝ)

/-- Continuity of `TauCeti.unitSquareBubbleVecFun`. -/
theorem continuous_unitSquareBubbleVecFun : Continuous unitSquareBubbleVecFun :=
  contDiff_unitSquareBubbleFun.continuous.smul continuous_const

/-- `L^∞((0, 1)^2)` representative of `TauCeti.unitSquareBubbleVec`, built via
`TauCeti.memLp_top_of_continuousOn_closure`. -/
def unitSquareBubbleInf :
    Lp (EuclideanSpace ℝ (Fin 2)) ⊤
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_top_of_continuousOn_closure volume isBounded_unitSquare
    continuous_unitSquareBubbleVecFun.continuousOn).toLp unitSquareBubbleVecFun

theorem unitSquareBubbleInf_def :
    unitSquareBubbleInf =
      (memLp_top_of_continuousOn_closure volume isBounded_unitSquare
        continuous_unitSquareBubbleVecFun.continuousOn).toLp unitSquareBubbleVecFun := rfl

/-- Almost everywhere on `(0, 1)^2`, `TauCeti.unitSquareBubbleInf` agrees componentwise with
`W1p.value (unitSquareBubbleVec i)`. -/
theorem unitSquareBubbleInf_ae_eq_value :
    ∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ i : Fin 2, (unitSquareBubbleInf x).ofLp i = W1p.value (unitSquareBubbleVec i) x := by
  have hInf := (memLp_top_of_continuousOn_closure volume isBounded_unitSquare
    continuous_unitSquareBubbleVecFun.continuousOn).coeFn_toLp
  have h0 : W1p.value (unitSquareBubbleVec 0) =ᵐ[volume.restrict unitSquare] unitSquareBubbleFun :=
    value_unitSquareBubbleScalar_ae
  have h1 : W1p.value (unitSquareBubbleVec 1) =ᵐ[volume.restrict unitSquare] 0 := by
    have hz : W1p.value (unitSquareBubbleVec 1) = 0 := by
      simp [unitSquareBubbleVec]
    rw [hz]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))
  filter_upwards [hInf, h0, h1] with x hx hx0 hx1 i
  rw [unitSquareBubbleInf_def, hx]
  fin_cases i
  · simp [Fin.zero_eta, hx0, unitSquareBubbleVecFun]
  · simp [Fin.mk_one, hx1, unitSquareBubbleVecFun]

/-- The `L^∞((0, 1)^2)` norm of `TauCeti.unitSquareBubbleInf` is strictly positive, confirming joint
non-vacuity of `TauCeti.abs_w1pSkewConvectiveGradForm_le_of_mem_w1p0Submodule`. -/
theorem norm_unitSquareBubbleInf_pos : 0 < ‖unitSquareBubbleInf‖ := by
  rw [norm_pos_iff]
  intro hzero
  have hInf0 := (memLp_top_of_continuousOn_closure volume isBounded_unitSquare
    continuous_unitSquareBubbleVecFun.continuousOn).coeFn_toLp
  have hInf := hInf0.symm
  rw [← unitSquareBubbleInf_def, hzero] at hInf
  have hae0 := hInf.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤
    (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
  have hopen : IsOpen ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x | unitSquareBubbleVecFun x ≠ 0}) :=
    unitSquare.isOpen.inter (isOpen_ne_fun continuous_unitSquareBubbleVecFun continuous_const)
  have hmeas0 : volume ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x | unitSquareBubbleVecFun x ≠ 0}) = 0 := by
    have h1 : volume.restrict unitSquare {x | unitSquareBubbleVecFun x ≠ 0} = 0 := ae_iff.1 hae0
    rwa [Measure.restrict_apply' unitSquare.isOpen.measurableSet, inter_comm] at h1
  have hempty := (hopen.measure_eq_zero_iff volume).1 hmeas0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hx₀_mem : x₀ ∈ unitSquare := fun _ ↦ by norm_num [x₀]
  have hx₀_ne : unitSquareBubbleVecFun x₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [unitSquareBubbleVecFun, unitSquareBubbleFun_def, x₀, PiLp.single_apply] at hc
  exact eq_empty_iff_forall_notMem.1 hempty x₀ ⟨hx₀_mem, hx₀_ne⟩

end Witnesses

end TauCeti
