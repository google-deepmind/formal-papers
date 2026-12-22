/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.Holder.CkDomainNormal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Tangential Curl Derivatives (Maue Operators) and Surface Integration by Parts

This module constructs the Maue tangential curl derivative operator
`M_{v, w} μ(z) = ⟪ν_Ω(z), v⟫ ⟪∇_T μ(z), w⟫ - ⟪ν_Ω(z), w⟫ ⟪∇_T μ(z), v⟫`
on bounded `C^{1,α}` Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 ≤ α ≤ 1`) and proves surface
integration by parts under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.tangentialCurlDerivCLM`: continuous linear map
  `BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.tangGradHolder_mulCLM`:
  Leibniz rule for the tangential
  gradient of a product in `BoundaryC1Holder α Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_tangentialCurlDeriv_eq_zero`:
  `∫_{∂Ω} M_{v, w} μ dσ = 0`, proved via a partition of unity, chart coordinate cancellation of
  the surface area Jacobian, `HolderMollifier` smoothing of `C¹` graph profiles, Schwarz symmetry
  of second derivatives, and dominated convergence.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_mul_tangentialCurlDeriv_eq_neg`:
  `∫_{∂Ω} φ (M_{v, w} μ) dσ = -∫_{∂Ω} (M_{v, w} φ) μ dσ`.

## References

* A. W. Maue, *Zur Formulierung eines allgemeinen Beugungsproblems durch eine
  Integralgleichung*, Z. Physik 126 (1949), 601–618.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

section MaueOperator

private lemma coe_le_one_of_isBoundedCkHolderDomain {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def curlBilinear {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun ν ξ ↦ ⟪ν, v⟫_ℝ * ⟪ξ, w⟫_ℝ - ⟪ν, w⟫_ℝ * ⟪ξ, v⟫_ℝ)
      (fun ν₁ ν₂ ξ ↦ by simp only [inner_add_left]; ring)
      (fun c ν ξ ↦ by simp only [real_inner_smul_left]; ring)
      (fun ν ξ₁ ξ₂ ↦ by simp only [inner_add_left]; ring)
      (fun c ν ξ ↦ by simp only [real_inner_smul_left]; ring))
    (2 * ‖v‖ * ‖w‖)
    fun ν ξ ↦ by
      have h1 : |⟪ν, v⟫_ℝ * ⟪ξ, w⟫_ℝ| ≤ ‖ν‖ * ‖v‖ * (‖ξ‖ * ‖w‖) := by
        rw [abs_mul]
        exact mul_le_mul (abs_real_inner_le_norm ν v) (abs_real_inner_le_norm ξ w)
          (abs_nonneg _) (by positivity)
      have h2 : |⟪ν, w⟫_ℝ * ⟪ξ, v⟫_ℝ| ≤ ‖ν‖ * ‖w‖ * (‖ξ‖ * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul (abs_real_inner_le_norm ν w) (abs_real_inner_le_norm ξ v)
          (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs]
      calc
        |⟪ν, v⟫_ℝ * ⟪ξ, w⟫_ℝ - ⟪ν, w⟫_ℝ * ⟪ξ, v⟫_ℝ|
          ≤ |⟪ν, v⟫_ℝ * ⟪ξ, w⟫_ℝ| + |⟪ν, w⟫_ℝ * ⟪ξ, v⟫_ℝ| := abs_sub _ _
        _ ≤ ‖ν‖ * ‖v‖ * (‖ξ‖ * ‖w‖) + ‖ν‖ * ‖w‖ * (‖ξ‖ * ‖v‖) := add_le_add h1 h2
        _ = 2 * ‖v‖ * ‖w‖ * ‖ν‖ * ‖ξ‖ := by ring

private lemma curlBilinear_apply {n : ℕ} (v w ν ξ : EuclideanSpace ℝ (Fin n)) :
    curlBilinear v w ν ξ = ⟪ν, v⟫_ℝ * ⟪ξ, w⟫_ℝ - ⟪ν, w⟫_ℝ * ⟪ξ, v⟫_ℝ :=
  rfl

/-- **Maue Tangential Curl Derivative Operator**
`M_{v, w} μ(z) = ⟪ν_Ω(z), v⟫ ⟪∇_T μ(z), w⟫ - ⟪ν_Ω(z), w⟫ ⟪∇_T μ(z), v⟫` mapping
`C^{1,α}(∂Ω)` boundedly linearly into `C^{0,α}(∂Ω)`. -/
def tangentialCurlDerivCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (v w : EuclideanSpace ℝ (Fin n)) :
    HolderPotential.BoundaryC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  let hα := coe_le_one_of_isBoundedCkHolderDomain hΩ
  ((curlBilinear v w).compHolder₂ (HolderPotential.c1OutwardNormalHolder hα hΩ)).comp
    HolderPotential.BoundaryC1Holder.tangGradHolderCLM

@[simp]
theorem tangentialCurlDerivCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (v w : EuclideanSpace ℝ (Fin n))
    (μ : HolderPotential.BoundaryC1Holder α Ω) (z : frontier Ω) :
    tangentialCurlDerivCLM hΩ v w μ z =
      ⟪TauCeti.PDE.c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val, v⟫_ℝ *
          ⟪μ.tangGradHolder z, w⟫_ℝ -
        ⟪TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val, w⟫_ℝ *
          ⟪μ.tangGradHolder z, v⟫_ℝ := by
  let hα := coe_le_one_of_isBoundedCkHolderDomain hΩ
  dsimp only [tangentialCurlDerivCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compHolder₂_apply,
    HolderPotential.BoundaryC1Holder.tangGradHolderCLM_apply,
    HolderPotential.c1OutwardNormalHolder_apply hα hΩ z, curlBilinear_apply]

end MaueOperator

section ChartCalculusHelpers

private lemma euclideanSplitJoin_inner_eq {n : ℕ} (hn : 0 < n)
    (a c : EuclideanSpace ℝ (Fin (n - 1))) (b d : ℝ) :
    ⟪@euclideanSplitJoin n a b, @euclideanSplitJoin n c d⟫_ℝ = ⟪a, c⟫_ℝ + b * d := by
  have he : TauCeti.PDE.euclideanSplitEquiv hn (@euclideanSplitJoin n a b) =
      WithLp.toLp 2 (b, a) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  have he' : TauCeti.PDE.euclideanSplitEquiv hn (@euclideanSplitJoin n c d) =
      WithLp.toLp 2 (d, c) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  rw [← (TauCeti.PDE.euclideanSplitEquiv hn).inner_map_map, he, he', WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_graphPoint {n : ℕ} (hn : 0 < n)
    (C : BoundaryGraphChart n) (hcd : ContDiff ℝ 1 C.profile)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    HasFDerivAt C.graphPoint
      ((C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((TauCeti.PDE.euclideanSplitEquiv
          hn).symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
            (EuclideanSpace ℝ (Fin (n - 1)))).symm.toContinuousLinearMap.comp
              ((fderiv ℝ C.profile y').prod
                (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1)))))))
      y' := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have heq : C.graphPoint = fun z ↦ C.center + C.rotation.symm
      ((TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2 (C.profile z, z))) := by
    funext z
    rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
    congr 2
    symm
    rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
    exact WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  rw [heq]
  have hp : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (C.profile z, z))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        ((fderiv ℝ C.profile y').prod (ContinuousLinearMap.id ℝ E))) y' :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp y'
      (((hcd.differentiable one_ne_zero y').hasFDerivAt).prodMk
        (ContinuousLinearMap.id ℝ E).hasFDerivAt)
  exact (((C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((TauCeti.PDE.euclideanSplitEquiv
      hn).symm.toContinuousLinearEquiv.toContinuousLinearMap)).hasFDerivAt.comp
      y' hp).const_add C.center)

private lemma tangent_normal_eq_zero_of_orthogonal {n : ℕ} (hn : 0 < n)
    (C : BoundaryGraphChart n) (y' : EuclideanSpace ℝ (Fin (n - 1)))
    {Δ : EuclideanSpace ℝ (Fin n)}
    (h_norm : ⟪Δ, C.inwardNormal y'⟫_ℝ = 0)
    (h_tang : ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ⟪Δ, C.rotation.symm (@euclideanSplitJoin n v (fderiv ℝ C.profile y' v))⟫_ℝ = 0) :
    Δ = 0 := by
  let w : EuclideanSpace ℝ (Fin n) := C.rotation Δ
  let w' : EuclideanSpace ℝ (Fin (n - 1)) := tangentialCoord w; let wn : ℝ := verticalCoord w
  have hw_eq : w = @euclideanSplitJoin n w' wn :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord w).symm
  have h1 : wn = ⟪gradient C.profile y', w'⟫_ℝ := by
    have h0 := h_norm
    rw [BoundaryGraphChart.inwardNormal_apply, ← C.rotation.inner_map_map,
      C.rotation.apply_symm_apply] at h0
    change ⟪w, @euclideanSplitJoin n (-gradient C.profile y') 1⟫_ℝ = 0 at h0
    rw [hw_eq, euclideanSplitJoin_inner_eq hn, mul_one, inner_neg_right, real_inner_comm] at h0
    linarith
  have h2 : ‖w'‖ ^ 2 + wn ^ 2 = 0 := by
    have hv := h_tang w'
    rw [← C.rotation.inner_map_map, C.rotation.apply_symm_apply] at hv
    change ⟪w, @euclideanSplitJoin n w' (fderiv ℝ C.profile y' w')⟫_ℝ = 0 at hv
    rw [hw_eq, euclideanSplitJoin_inner_eq hn, ← inner_gradient_left,
      real_inner_self_eq_norm_sq, ← h1] at hv
    calc ‖w'‖ ^ 2 + wn ^ 2 = ‖w'‖ ^ 2 + wn * wn := by ring
      _ = 0 := hv
  have hw'0 : w' = 0 := by
    rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖w'‖, sq_nonneg wn, norm_nonneg w']
  have hwn0 : wn = 0 := by nlinarith [sq_nonneg ‖w'‖, sq_nonneg wn]
  have hw0 : w = 0 := by
    rw [hw_eq, hw'0, hwn0]; ext i
    by_cases hi : i.val < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
  exact C.rotation.injective (by simpa [w] using hw0)

/-- Product rule for the tangential gradient of `BoundaryC1Holder.mulCLM`:
`∇_T(φ μ) = φ ∇_T μ + μ ∇_T φ` on `∂Ω`. -/
theorem tangGradHolder_mulCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (φ μ : HolderPotential.BoundaryC1Holder α Ω) (z : frontier Ω) :
    (HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z =
      φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, _, _, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z.val z.property
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hfd : ∀ w, ‖fderiv ℝ C.profile w‖ ≤ M := fun w ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl w
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hcd.differentiable one_ne_zero) w) (fun w _ ↦ hfd w) (mem_univ b) (mem_univ a)
  let r₁ : ℝ := r₀ / (2 * (M + 1))
  have hr₁ : 0 < r₁ := div_pos hr₀ (by positivity)
  have hsqrt_le : Real.sqrt (1 + M ^ 2) < 2 * (M + 1) :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [hM.le])
  have hr₁_sqrt : r₁ ≤ r₀ / Real.sqrt (1 + M ^ 2) :=
    div_le_div_of_nonneg_left hr₀.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le.le
  have hcgp_0 : C.graphPoint 0 = z.val := by
    have hz0 : @euclideanSplitJoin n 0 0 = 0 := by
      ext i; by_cases hi : i.val < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
    rw [BoundaryGraphChart.graphPoint_apply, h0, hz0, BoundaryGraphChart.fromCoord_apply,
      map_zero, add_zero, hcent]
  have hmaps : MapsTo C.graphPoint (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₁)
      (frontier Ω) := fun y' hy' ↦ by
    have hball : C.graphPoint y' ∈ ball C.center r₀ :=
      graphPoint_mem_ball_of_norm_lt hn C hr₀ hM.le h0 hlip
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hy') hr₁_sqrt)
    have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq]
      exact ⟨hball, by
        rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.toCoord_fromCoord,
          verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]⟩
    exact hmem.2
  let g₁ := HolderPotential.extFrontierFun Ω φ
  let g₂ := HolderPotential.extFrontierFun Ω μ
  let g₁₂ := HolderPotential.extFrontierFun Ω (HolderPotential.BoundaryC1Holder.mulCLM φ μ)
  have hg₁ : HasFDerivWithinAt g₁ (innerSL ℝ (φ.tangGradHolder z)) (frontier Ω) z.val :=
    φ.hasFDerivWithinAt_frontier hΩ (fun w ↦ by
      dsimp only [g₁]
      rw [HolderPotential.extFrontierFun_of_mem _ w.property,
        HolderPotential.BoundaryC1Holder.valHolder_apply]) z
  have hg₂ : HasFDerivWithinAt g₂ (innerSL ℝ (μ.tangGradHolder z)) (frontier Ω) z.val :=
    μ.hasFDerivWithinAt_frontier hΩ (fun w ↦ by
      dsimp only [g₂]
      rw [HolderPotential.extFrontierFun_of_mem _ w.property,
        HolderPotential.BoundaryC1Holder.valHolder_apply]) z
  have hg₁₂ : HasFDerivWithinAt g₁₂
      (innerSL ℝ ((HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z))
      (frontier Ω) z.val :=
    (HolderPotential.BoundaryC1Holder.mulCLM φ μ).hasFDerivWithinAt_frontier hΩ (fun w ↦ by
      dsimp only [g₁₂]
      rw [HolderPotential.extFrontierFun_of_mem _ w.property,
        HolderPotential.BoundaryC1Holder.valHolder_apply]) z
  have hev_prod : g₁₂ =ᶠ[𝓝[frontier Ω] z.val] fun x ↦ g₁ x * g₂ x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [g₁₂, g₁, g₂, HolderPotential.extFrontierFun_of_mem _ hx,
      HolderPotential.BoundaryC1Holder.mulCLM_apply]
  have hmul_fd : HasFDerivWithinAt g₁₂
      (innerSL ℝ (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z)) (frontier Ω) z.val := by
    have hmul := (hg₁.mul hg₂).congr_of_eventuallyEq hev_prod (by
      simp only [g₁₂, g₁, g₂, Pi.mul_apply, HolderPotential.extFrontierFun_of_mem _ z.property,
        HolderPotential.BoundaryC1Holder.mulCLM_apply])
    have hL : g₁ z.val • innerSL ℝ (μ.tangGradHolder z) +
        g₂ z.val • innerSL ℝ (φ.tangGradHolder z) =
        innerSL ℝ (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z) := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        inner_add_left, inner_smul_left, g₁, g₂, HolderPotential.extFrontierFun_of_mem _ z.property]
      rfl
    rwa [← hL]
  have hcgp_fd := hasFDerivAt_graphPoint hn C hcd 0
  have hcomp1 : HasFDerivAt (fun y' ↦ g₁₂ (C.graphPoint y'))
      ((innerSL ℝ ((HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z)).comp _) 0 :=
    ((hcgp_0 ▸ hg₁₂).comp 0 hcgp_fd.hasFDerivWithinAt hmaps).hasFDerivAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have hcomp2 : HasFDerivAt (fun y' ↦ g₁₂ (C.graphPoint y'))
      ((innerSL ℝ (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z)).comp _) 0 :=
    ((hcgp_0 ▸ hmul_fd).comp 0 hcgp_fd.hasFDerivWithinAt hmaps).hasFDerivAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have huniq := hcomp1.unique hcomp2
  have hν_eq : TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val =
      C.unitOutwardNormal 0 := by
    rw [← hcgp_0]
    exact c1OutwardNormal_graphPoint_eq hΩ hr₀ hM.le hcd hmatch
      (by rw [hcgp_0, hcent]; exact mem_ball_self hr₀)
  have h_norm_ort : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ⟪ξ, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ =
        0 → ⟪ξ, C.inwardNormal 0⟫_ℝ = 0 := fun ξ hξ ↦ by
    rw [hν_eq, BoundaryGraphChart.unitOutwardNormal_apply, inner_neg_right,
      real_inner_smul_right] at hξ
    have hpos : 0 < ‖C.inwardNormal 0‖⁻¹ :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (C.one_le_norm_inwardNormal hn 0))
    nlinarith
  have hΔ_norm : ⟪(HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z -
      (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z), C.inwardNormal 0⟫_ℝ = 0 := by
    rw [inner_sub_left,
      h_norm_ort _ ((HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder_inner_normal hΩ z),
      sub_eq_zero, inner_add_left, inner_smul_left, inner_smul_left,
      h_norm_ort _ (μ.tangGradHolder_inner_normal hΩ z),
      h_norm_ort _ (φ.tangGradHolder_inner_normal hΩ z), mul_zero, mul_zero, add_zero]
  have hΔ_tang : ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ⟪(HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z -
          (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z),
        C.rotation.symm (@euclideanSplitJoin n v (fderiv ℝ C.profile 0 v))⟫_ℝ = 0 := fun v ↦ by
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ ↦ L v) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] at hv
    have hjoin : (TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2
        (fderiv ℝ C.profile 0 v, v)) = @euclideanSplitJoin n v (fderiv ℝ C.profile 0 v) := by
      rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
      exact WithLp.ofLp_injective 2 (Prod.ext
        (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
        (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
    change innerSL ℝ ((HolderPotential.BoundaryC1Holder.mulCLM φ μ).tangGradHolder z)
        (C.rotation.symm ((TauCeti.PDE.euclideanSplitEquiv hn).symm
          (WithLp.toLp 2 (fderiv ℝ C.profile 0 v, v)))) =
      innerSL ℝ (φ z • μ.tangGradHolder z + μ z • φ.tangGradHolder z)
        (C.rotation.symm ((TauCeti.PDE.euclideanSplitEquiv hn).symm
          (WithLp.toLp 2 (fderiv ℝ C.profile 0 v, v)))) at hv
    rw [hjoin, innerSL_apply_apply, innerSL_apply_apply] at hv
    rw [inner_sub_left, hv, sub_self]
  exact sub_eq_zero.mp (tangent_normal_eq_zero_of_orthogonal hn C 0 hΔ_norm hΔ_tang)

private lemma tangGradHolder_eq_zero_outside_compact {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderPotential.BoundaryC1Holder α Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hμ_zero : ∀ z : frontier Ω, z.val ∉ K → μ z = 0)
    (z : frontier Ω) (hz : z.val ∉ K) : μ.tangGradHolder z = 0 := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, _, _, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
    ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z.val z.property
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hfd : ∀ w, ‖fderiv ℝ C.profile w‖ ≤ M := fun w ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl w
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hcd.differentiable one_ne_zero) w) (fun w _ ↦ hfd w) (mem_univ b) (mem_univ a)
  let r₁ : ℝ := r₀ / (2 * (M + 1))
  have hr₁ : 0 < r₁ := div_pos hr₀ (by positivity)
  have hsqrt_le : Real.sqrt (1 + M ^ 2) < 2 * (M + 1) :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [hM.le])
  have hr₁_sqrt : r₁ ≤ r₀ / Real.sqrt (1 + M ^ 2) :=
    div_le_div_of_nonneg_left hr₀.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le.le
  have hcgp_0 : C.graphPoint 0 = z.val := by
    have hz0 : @euclideanSplitJoin n 0 0 = 0 := by
      ext i; by_cases hi : i.val < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
    rw [BoundaryGraphChart.graphPoint_apply, h0, hz0, BoundaryGraphChart.fromCoord_apply,
      map_zero, add_zero, hcent]
  let g := HolderPotential.extFrontierFun Ω μ
  have hg_fd : HasFDerivWithinAt g (innerSL ℝ (μ.tangGradHolder z)) (frontier Ω) z.val :=
    μ.hasFDerivWithinAt_frontier hΩ (fun w ↦ by
      dsimp only [g]
      rw [HolderPotential.extFrontierFun_of_mem _ w.property,
        HolderPotential.BoundaryC1Holder.valHolder_apply]) z
  have hg_zero_nhds : g =ᶠ[𝓝[frontier Ω] z.val] 0 := by
    filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hz)] with x hx
    by_cases hxfr : x ∈ frontier Ω
    · simp only [g, HolderPotential.extFrontierFun_of_mem _ hxfr, Pi.zero_apply]
      exact hμ_zero ⟨x, hxfr⟩ hx
    · simp [g, HolderPotential.extFrontierFun_of_notMem _ hxfr]
  have hg_fd0 : HasFDerivWithinAt g 0 (frontier Ω) z.val :=
    (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) z.val (frontier Ω)).congr_of_eventuallyEq hg_zero_nhds
      (by simp [g, hμ_zero z hz])
  have hmaps : MapsTo C.graphPoint (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₁)
      (frontier Ω) := fun y' hy' ↦ by
    have hball : C.graphPoint y' ∈ ball C.center r₀ :=
      graphPoint_mem_ball_of_norm_lt hn C hr₀ hM.le h0 hlip
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hy') hr₁_sqrt)
    have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq]
      exact ⟨hball, by
        rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.toCoord_fromCoord,
          verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]⟩
    exact hmem.2
  have hcgp_fd := hasFDerivAt_graphPoint hn C hcd 0
  have hcomp1 : HasFDerivAt (fun y' ↦ g (C.graphPoint y'))
      ((innerSL ℝ (μ.tangGradHolder z)).comp _) 0 :=
    ((hcgp_0 ▸ hg_fd).comp 0 hcgp_fd.hasFDerivWithinAt hmaps).hasFDerivAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have hcomp2 : HasFDerivAt (fun y' ↦ g (C.graphPoint y'))
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp _) 0 :=
    ((hcgp_0 ▸ hg_fd0).comp 0 hcgp_fd.hasFDerivWithinAt hmaps).hasFDerivAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have huniq := hcomp1.unique hcomp2
  have hν_eq : TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val =
      C.unitOutwardNormal 0 := by
    rw [← hcgp_0]
    exact c1OutwardNormal_graphPoint_eq hΩ hr₀ hM.le hcd hmatch
      (by rw [hcgp_0, hcent]; exact mem_ball_self hr₀)
  have h_norm : ⟪μ.tangGradHolder z, C.inwardNormal 0⟫_ℝ = 0 := by
    have hξ := μ.tangGradHolder_inner_normal hΩ z
    rw [hν_eq, BoundaryGraphChart.unitOutwardNormal_apply, inner_neg_right,
      real_inner_smul_right] at hξ
    have hpos : 0 < ‖C.inwardNormal 0‖⁻¹ :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (C.one_le_norm_inwardNormal hn 0))
    nlinarith
  have h_tang : ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ⟪μ.tangGradHolder z,
        C.rotation.symm (@euclideanSplitJoin n v (fderiv ℝ C.profile 0 v))⟫_ℝ = 0 := fun v ↦ by
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ ↦ L v) huniq
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hv
    have hjoin : (TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2
        (fderiv ℝ C.profile 0 v, v)) = @euclideanSplitJoin n v (fderiv ℝ C.profile 0 v) := by
      rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
      exact WithLp.ofLp_injective 2 (Prod.ext
        (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
        (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
    change innerSL ℝ (μ.tangGradHolder z) (C.rotation.symm
      ((TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2 (fderiv ℝ C.profile 0 v, v)))) =
      0 at hv
    rwa [hjoin, innerSL_apply_apply] at hv
  exact tangent_normal_eq_zero_of_orthogonal hn C 0 h_norm h_tang

end ChartCalculusHelpers

section MaueIntegrationByParts

private lemma fderiv_radialMollification_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_cd : ContDiff ℝ 1 φ)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (x v : E) :
    fderiv ℝ (radialMollification φ δ g) x v =
      ∫ y : E, fderiv ℝ g (x - y) v * rescaledMollifier φ δ y := by
  have hg_loc : LocallyIntegrable g volume := hg.continuous.locallyIntegrable
  rw [fderiv_radialMollification_eq_integral hδ hφ_supp hφ_cd hg_loc x]
  have hψ_cd : ContDiff ℝ 1 (fun y : E ↦ g (x - y) * rescaledMollifier φ δ y) :=
    (hg.comp (contDiff_const.sub contDiff_id)).mul (contDiff_rescaledMollifier δ hφ_cd)
  have hψ_cs : HasCompactSupport (fun y : E ↦ g (x - y) * rescaledMollifier φ δ y) :=
    (hasCompactSupport_rescaledMollifier hδ hφ_supp).mul_left
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hψ_cd hψ_cs v
  have hderiv : ∀ y : E,
      fderiv ℝ (fun z : E ↦ g (x - z) * rescaledMollifier φ δ z) y v =
        g (x - y) * fderiv ℝ (rescaledMollifier φ δ) y v -
          fderiv ℝ g (x - y) v * rescaledMollifier φ δ y := fun y ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ g (x - z)) (-(fderiv ℝ g (x - y))) y := by
      have hc := (hg.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      refine hc.congr_fderiv ?_
      ext u; simp
    have h2 : HasFDerivAt (rescaledMollifier φ δ)
        (fderiv ℝ (rescaledMollifier φ δ) y) y :=
      ((contDiff_rescaledMollifier δ hφ_cd).differentiable one_ne_zero y).hasFDerivAt
    rw [show (fun z : E ↦ g (x - z) * rescaledMollifier φ δ z) =
        (fun z ↦ g (x - z)) * rescaledMollifier φ δ from rfl, (h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  simp_rw [hderiv] at h0
  have hint1 : Integrable (fun y : E ↦ g (x - y) * fderiv ℝ (rescaledMollifier φ δ) y v)
      volume := by
    have hcont : Continuous (fun y : E ↦ g (x - y) * fderiv ℝ (rescaledMollifier φ δ) y v) :=
      (hg.continuous.comp (continuous_const.sub continuous_id)).mul
        (((contDiff_rescaledMollifier δ hφ_cd).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    have hcs : HasCompactSupport
        (fun y : E ↦ g (x - y) * fderiv ℝ (rescaledMollifier φ δ) y v) :=
      ((hasCompactSupport_rescaledMollifier hδ hφ_supp).fderiv_apply ℝ v).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun y : E ↦ fderiv ℝ g (x - y) v * rescaledMollifier φ δ y)
      volume := by
    have hcont : Continuous (fun y : E ↦ fderiv ℝ g (x - y) v * rescaledMollifier φ δ y) :=
      (((hg.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const).mul
        (contDiff_rescaledMollifier δ hφ_cd).continuous
    have hcs : HasCompactSupport
        (fun y : E ↦ fderiv ℝ g (x - y) v * rescaledMollifier φ δ y) :=
      (hasCompactSupport_rescaledMollifier hδ hφ_supp).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [integral_sub hint1 hint2] at h0
  have hsmul_eq : (∫ y : E, g (x - y) • fderiv ℝ (rescaledMollifier φ δ) y) v =
      ∫ y : E, g (x - y) * fderiv ℝ (rescaledMollifier φ δ) y v := by
    have hcont : Continuous (fun y : E ↦ g (x - y) • fderiv ℝ (rescaledMollifier φ δ) y) :=
      (hg.continuous.comp (continuous_const.sub continuous_id)).smul
        ((contDiff_rescaledMollifier δ hφ_cd).continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun y : E ↦ g (x - y) • fderiv ℝ (rescaledMollifier φ δ) y) :=
      ((hasCompactSupport_rescaledMollifier hδ hφ_supp).fderiv ℝ).mono
        fun y hy h0y ↦ hy (by simp [h0y])
    rw [ContinuousLinearMap.integral_apply (hcont.integrable_of_hasCompactSupport hcs)]
    simp [smul_eq_mul]
  rw [hsmul_eq]
  exact sub_eq_zero.mp h0

private lemma integral_fderiv_comm_sub_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g μ₀ : E → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hgrad_bd : ∀ y, ‖fderiv ℝ g y‖ ≤ M)
    (hμ : ContDiff ℝ 1 μ₀) (hμ_cs : HasCompactSupport μ₀) (a b : E) :
    ∫ y : E, (fderiv ℝ g y a * fderiv ℝ μ₀ y b - fderiv ℝ g y b * fderiv ℝ μ₀ y a) = 0 := by
  let φ : E → ℝ := normalizedRadialBump
  have hφ_cd1 : ContDiff ℝ 1 φ := contDiff_normalizedRadialBump
  have hφ_cd2 : ContDiff ℝ 2 φ := contDiff_normalizedRadialBump
  have hφ_nn : ∀ y : E, 0 ≤ φ y := normalizedRadialBump_nonneg
  have hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0 := fun _ hy ↦
    normalizedRadialBump_eq_zero_of_one_le_norm hy
  have hφ_int : ∫ y : E, φ y = 1 := integral_normalizedRadialBump
  let δk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδk_pos : ∀ k, 0 < δk k := fun k ↦ by positivity
  have hδk_lim : Tendsto δk atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall hδk_pos⟩
  let g_k : ℕ → E → ℝ := fun k ↦ radialMollification φ (δk k) g
  have hg_k_cd2 : ∀ k, ContDiff ℝ 2 (g_k k) := fun k ↦
    contDiff_radialMollification (hδk_pos k) hφ_supp hφ_cd2 hg.continuous.locallyIntegrable
  have h_k_zero : ∀ k, ∫ y : E,
      (fderiv ℝ (g_k k) y a * fderiv ℝ μ₀ y b -
        fderiv ℝ (g_k k) y b * fderiv ℝ μ₀ y a) = 0 := fun k ↦ by
    let p1 : E → ℝ := fun y ↦ fderiv ℝ (g_k k) y a * μ₀ y
    let p2 : E → ℝ := fun y ↦ fderiv ℝ (g_k k) y b * μ₀ y
    have hp1_cd : ContDiff ℝ 1 p1 :=
      (((hg_k_cd2 k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul hμ
    have hp2_cd : ContDiff ℝ 1 p2 :=
      (((hg_k_cd2 k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul hμ
    have h01 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) hp1_cd hμ_cs.mul_left b
    have h02 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) hp2_cd hμ_cs.mul_left a
    have hdp1 : ∀ y, fderiv ℝ p1 y b =
        fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z a) y b * μ₀ y +
          fderiv ℝ (g_k k) y a * fderiv ℝ μ₀ y b := fun y ↦ by
      have ha_fd : HasFDerivAt (fun z ↦ fderiv ℝ (g_k k) z a)
          (fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z a) y) y :=
        ((((hg_k_cd2 k).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const).differentiable one_ne_zero y).hasFDerivAt
      have hμ_fd := (hμ.differentiable one_ne_zero y).hasFDerivAt
      rw [show p1 = (fun z ↦ fderiv ℝ (g_k k) z a) * μ₀ from rfl, (ha_fd.mul hμ_fd).fderiv]
      simp [add_comm, mul_comm]
    have hdp2 : ∀ y, fderiv ℝ p2 y a =
        fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z b) y a * μ₀ y +
          fderiv ℝ (g_k k) y b * fderiv ℝ μ₀ y a := fun y ↦ by
      have hb_fd : HasFDerivAt (fun z ↦ fderiv ℝ (g_k k) z b)
          (fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z b) y) y :=
        ((((hg_k_cd2 k).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const).differentiable one_ne_zero y).hasFDerivAt
      have hμ_fd := (hμ.differentiable one_ne_zero y).hasFDerivAt
      rw [show p2 = (fun z ↦ fderiv ℝ (g_k k) z b) * μ₀ from rfl, (hb_fd.mul hμ_fd).fderiv]
      simp [add_comm, mul_comm]
    have hschwarz : ∀ y, fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z a) y b =
        fderiv ℝ (fun z ↦ fderiv ℝ (g_k k) z b) y a := fun y ↦
      TauCeti.fderiv_fderiv_apply_comm ((hg_k_cd2 k).contDiffAt) (by simp) a b
    have hint1 : Integrable (fderiv ℝ p1 · b) volume :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hp1_cd hμ_cs.mul_left b
    have hint2 : Integrable (fderiv ℝ p2 · a) volume :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hp2_cd hμ_cs.mul_left a
    have hsub := congrArg₂ (· - ·) h01 h02
    rw [sub_zero, ← integral_sub hint1 hint2] at hsub
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) hsub
    rw [hdp1 y, hdp2 y, hschwarz y]
    ring
  let Fk : ℕ → E → ℝ := fun k y ↦
    fderiv ℝ (g_k k) y a * fderiv ℝ μ₀ y b - fderiv ℝ (g_k k) y b * fderiv ℝ μ₀ y a
  let F : E → ℝ := fun y ↦
    fderiv ℝ g y a * fderiv ℝ μ₀ y b - fderiv ℝ g y b * fderiv ℝ μ₀ y a
  have h_fderiv_eq : ∀ k y v, fderiv ℝ (g_k k) y v =
      radialMollification φ (δk k) (fun z ↦ fderiv ℝ g z v) y := fun k y v ↦ by
    dsimp only [g_k]
    rw [radialMollification_apply]
    exact fderiv_radialMollification_of_contDiff (hδk_pos k) hφ_supp hφ_cd1 hg y v
  have hFk_meas : ∀ k, AEStronglyMeasurable (Fk k) volume := fun k ↦ by
    have hc : Continuous (Fk k) :=
      ((((hg_k_cd2 k).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hμ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).sub
        ((((hg_k_cd2 k).continuous_fderiv (by simp)).clm_apply continuous_const).mul
          ((hμ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    exact hc.aestronglyMeasurable
  have h_tendsto_pt : ∀ (y v : E),
      Tendsto (fun k ↦ fderiv ℝ (g_k k) y v) atTop (𝓝 (fderiv ℝ g y v)) := fun y v ↦ by
    have h_diff_eq : ∀ k, fderiv ℝ (g_k k) y v - fderiv ℝ g y v =
        ∫ z : E, (fderiv ℝ g (y - z) v - fderiv ℝ g y v) * rescaledMollifier φ (δk k) z :=
      fun k ↦ by
        have hint_1 : Integrable (fun z : E ↦ fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z)
            volume :=
          integrable_mul_rescaledMollifier_of_locallyIntegrable (hδk_pos k) hφ_cd1.continuous
            hφ_supp
            (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).locallyIntegrable) y
        have hint_2 : Integrable (fun z : E ↦ fderiv ℝ g y v * rescaledMollifier φ (δk k) z)
            volume :=
          (integrable_rescaledMollifier (hδk_pos k) integrable_normalizedRadialBump).const_mul _
        have hconst : fderiv ℝ g y v =
            ∫ z : E, fderiv ℝ g y v * rescaledMollifier φ (δk k) z := by
          rw [integral_const_mul, integral_rescaledMollifier (hδk_pos k), hφ_int, mul_one]
        calc
          fderiv ℝ (g_k k) y v - fderiv ℝ g y v
            = (∫ z : E, fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z) -
                (∫ z : E, fderiv ℝ g y v * rescaledMollifier φ (δk k) z) := by
              rw [h_fderiv_eq k y v, radialMollification_apply]
              exact congrArg₂ (· - ·) rfl hconst
          _ = ∫ z : E, (fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z -
                fderiv ℝ g y v * rescaledMollifier φ (δk k) z) :=
              (integral_sub hint_1 hint_2).symm
          _ = ∫ z : E, (fderiv ℝ g (y - z) v - fderiv ℝ g y v) * rescaledMollifier φ (δk k) z :=
              integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hcont_at : ContinuousAt (fun z : E ↦ fderiv ℝ g z v) y :=
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_nhdsWithin_iff.mp hδk_lim).1 η hη
    refine ⟨N, fun k hk ↦ ?_⟩
    have hδ_lt : δk k < η := by
      simpa [Real.dist_eq, abs_of_pos (hδk_pos k)] using hN k hk
    rw [h_diff_eq k, Real.norm_eq_abs]
    have hint_norm : Integrable (fun z : E ↦
        |fderiv ℝ g (y - z) v - fderiv ℝ g y v| * rescaledMollifier φ (δk k) z) volume := by
      have hc : Continuous (fun z : E ↦
          |fderiv ℝ g (y - z) v - fderiv ℝ g y v| * rescaledMollifier φ (δk k) z) :=
        ((((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const).sub continuous_const).abs.mul
          (contDiff_rescaledMollifier (δk k) hφ_cd1).continuous
      exact hc.integrable_of_hasCompactSupport
        ((hasCompactSupport_rescaledMollifier (hδk_pos k) hφ_supp).mul_left)
    have h_le : |∫ z : E, (fderiv ℝ g (y - z) v - fderiv ℝ g y v) *
        rescaledMollifier φ (δk k) z| ≤
        ∫ z : E, (ε / 2) * rescaledMollifier φ (δk k) z := by
      calc
        |∫ z : E, (fderiv ℝ g (y - z) v - fderiv ℝ g y v) * rescaledMollifier φ (δk k) z|
          = ‖∫ z : E, (fderiv ℝ g (y - z) v - fderiv ℝ g y v) *
              rescaledMollifier φ (δk k) z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z : E, ‖(fderiv ℝ g (y - z) v - fderiv ℝ g y v) *
              rescaledMollifier φ (δk k) z‖ := norm_integral_le_integral_norm _
        _ = ∫ z : E, |fderiv ℝ g (y - z) v - fderiv ℝ g y v| * rescaledMollifier φ (δk k) z := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (rescaledMollifier_nonneg (hδk_pos k).le hφ_nn z)]
        _ ≤ ∫ z : E, (ε / 2) * rescaledMollifier φ (δk k) z := by
            refine integral_mono hint_norm
              ((integrable_rescaledMollifier (hδk_pos k)
                integrable_normalizedRadialBump).const_mul (ε / 2)) fun z ↦ ?_
            by_cases hz : δk k ≤ ‖z‖
            · rw [rescaledMollifier_eq_zero_of_le_norm (hδk_pos k) hφ_supp hz, mul_zero, mul_zero]
            · push Not at hz
              have hdz : dist (y - z) y < η := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz.trans hδ_lt
              exact mul_le_mul_of_nonneg_right (le_of_lt (hη_sub hdz))
                (rescaledMollifier_nonneg (hδk_pos k).le hφ_nn z)
    have h_eps_eq : ∫ z : E, (ε / 2) * rescaledMollifier φ (δk k) z = ε / 2 := by
      rw [integral_const_mul, integral_rescaledMollifier (hδk_pos k), hφ_int, mul_one]
    rw [Real.dist_eq, sub_zero, abs_abs]
    linarith
  have h_fderiv_bd : ∀ k y v, |fderiv ℝ (g_k k) y v| ≤ M * ‖v‖ := fun k y v ↦ by
    rw [h_fderiv_eq k y v, radialMollification_apply]
    have hint_norm : Integrable (fun z : E ↦
        |fderiv ℝ g (y - z) v| * rescaledMollifier φ (δk k) z) volume := by
      have hc : Continuous (fun z : E ↦
          |fderiv ℝ g (y - z) v| * rescaledMollifier φ (δk k) z) :=
        (((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const).abs.mul (contDiff_rescaledMollifier (δk k) hφ_cd1).continuous
      exact hc.integrable_of_hasCompactSupport
        ((hasCompactSupport_rescaledMollifier (hδk_pos k) hφ_supp).mul_left)
    calc |∫ z : E, fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z|
        = ‖∫ z : E, fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ z : E, ‖fderiv ℝ g (y - z) v * rescaledMollifier φ (δk k) z‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z : E, |fderiv ℝ g (y - z) v| * rescaledMollifier φ (δk k) z := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rescaledMollifier_nonneg (hδk_pos k).le hφ_nn z)]
      _ ≤ ∫ z : E, (M * ‖v‖) * rescaledMollifier φ (δk k) z := by
          refine integral_mono hint_norm ((integrable_rescaledMollifier (hδk_pos k)
            integrable_normalizedRadialBump).const_mul (M * ‖v‖)) fun z ↦ ?_
          exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm (fderiv ℝ g (y - z))
            v).trans (mul_le_mul_of_nonneg_right (hgrad_bd (y - z)) (norm_nonneg v)))
            (rescaledMollifier_nonneg (hδk_pos k).le hφ_nn z)
      _ = M * ‖v‖ := by
          rw [integral_const_mul, integral_rescaledMollifier (hδk_pos k), hφ_int, mul_one]
  let bound : E → ℝ := fun y ↦ M * ‖a‖ * |fderiv ℝ μ₀ y b| + M * ‖b‖ * |fderiv ℝ μ₀ y a|
  have hbound_int : Integrable bound volume :=
    ((Continuous.integrable_of_hasCompactSupport
      (((hμ.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
      ((hμ_cs.fderiv_apply ℝ b).abs)).const_mul (M * ‖a‖)).add
      ((Continuous.integrable_of_hasCompactSupport
        (((hμ.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
        ((hμ_cs.fderiv_apply ℝ a).abs)).const_mul (M * ‖b‖))
  have hFk_bound : ∀ k y, ‖Fk k y‖ ≤ bound y := fun k y ↦ by
    dsimp only [Fk, bound]; rw [Real.norm_eq_abs]
    calc |fderiv ℝ (g_k k) y a * fderiv ℝ μ₀ y b - fderiv ℝ (g_k k) y b * fderiv ℝ μ₀ y a|
        ≤ |fderiv ℝ (g_k k) y a * fderiv ℝ μ₀ y b| +
            |fderiv ℝ (g_k k) y b * fderiv ℝ μ₀ y a| := abs_sub _ _
      _ = |fderiv ℝ (g_k k) y a| * |fderiv ℝ μ₀ y b| +
            |fderiv ℝ (g_k k) y b| * |fderiv ℝ μ₀ y a| := by rw [abs_mul, abs_mul]
      _ ≤ M * ‖a‖ * |fderiv ℝ μ₀ y b| + M * ‖b‖ * |fderiv ℝ μ₀ y a| :=
          add_le_add (mul_le_mul_of_nonneg_right (h_fderiv_bd k y a) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (h_fderiv_bd k y b) (abs_nonneg _))
  have hFk_lim : ∀ y, Tendsto (fun k ↦ Fk k y) atTop (𝓝 (F y)) := fun y ↦
    ((h_tendsto_pt y a).mul tendsto_const_nhds).sub ((h_tendsto_pt y b).mul tendsto_const_nhds)
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence bound hFk_meas hbound_int
      (fun k ↦ Eventually.of_forall (hFk_bound k)) (Eventually.of_forall hFk_lim))
    (tendsto_const_nhds.congr fun k ↦ (h_k_zero k).symm)

private lemma continuous_graphPoint' {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (hcd : Continuous C.profile) : Continuous C.graphPoint := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have heq : C.graphPoint = fun y' ↦ C.center + C.rotation.symm
      ((TauCeti.PDE.euclideanSplitEquiv hn).symm (WithLp.toLp 2 (C.profile y', y'))) := by
    funext y'; rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
    congr 2; symm
    rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
    exact WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  rw [heq]
  exact continuous_const.add (C.rotation.symm.continuous.comp
    ((TauCeti.PDE.euclideanSplitEquiv hn).symm.continuous.comp
      ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (hcd.prodMk continuous_id))))

private lemma integral_tangentialCurlDeriv_eq_zero_of_compact_subset {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {C : BoundaryGraphChart n} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (_h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hgrad_bd : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M)
    (_hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_cpt : IsCompact K) (hK_sub : K ⊆ ball C.center r₀)
    (ν : HolderPotential.BoundaryC1Holder α Ω)
    (hν_zero : ∀ z : frontier Ω, z.val ∉ K → ν z = 0)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ∫ x, HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w ν) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have hcont_cgp : Continuous C.graphPoint :=
    continuous_graphPoint' hn C hcd.continuous
  have hex_zero : ∀ x ∉ ball C.center r₀,
      HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w ν) x = 0 := fun x hx ↦ by
    by_cases hxfr : x ∈ frontier Ω
    · have hxK : x ∉ K := fun hm ↦ hx (hK_sub hm)
      have htg := tangGradHolder_eq_zero_outside_compact hΩ ν hK_cpt.isClosed hν_zero ⟨x, hxfr⟩ hxK
      rw [HolderPotential.extFrontierFun_of_mem _ hxfr,
        show (⇑(tangentialCurlDerivCLM hΩ v w ν) ⟨x, hxfr⟩ : ℝ) =
          tangentialCurlDerivCLM hΩ v w ν ⟨x, hxfr⟩ from rfl,
        tangentialCurlDerivCLM_apply, htg]
      simp
    · exact HolderPotential.extFrontierFun_of_notMem _ hxfr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hex_zero,
    integral_euclideanSurfaceMeasure_inter_ball_eq hn C hr₀ hM (hcd.differentiable one_ne_zero)
      hmatch isOpen_ball.measurableSet Subset.rfl]
  let U₀ : Set E' := C.graphPoint ⁻¹' ball C.center r₀
  let K₀ : Set E' := C.graphPoint ⁻¹' K
  let μ₀ : E' → ℝ := fun y' ↦ HolderPotential.extFrontierFun Ω ν (C.graphPoint y')
  have hU₀_open : IsOpen U₀ := isOpen_ball.preimage hcont_cgp
  have hK₀_closed : IsClosed K₀ := hK_cpt.isClosed.preimage hcont_cgp
  have hK₀_sub_U₀ : K₀ ⊆ U₀ := preimage_mono hK_sub
  have hK₀_sub_ball : K₀ ⊆ ball (0 : E') r₀ := fun y' hy' ↦ by
    have hball : C.graphPoint y' ∈ ball C.center r₀ := hK_sub hy'
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.graphPoint_apply,
      BoundaryGraphChart.fromCoord_apply,
      add_sub_cancel_left, C.rotation.symm.norm_map] at hball
    have hn_le : ‖y'‖ ≤ ‖@euclideanSplitJoin n y' (C.profile y')‖ := by
      have := norm_tangentialCoord_le (@euclideanSplitJoin n y' (C.profile y'))
      rwa [tangentialCoord_euclideanSplitJoin] at this
    exact lt_of_le_of_lt hn_le hball
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_closedBall (0 : E') r₀).of_isClosed_subset hK₀_closed
      (hK₀_sub_ball.trans ball_subset_closedBall)
  have hμ₀_zero_notK : ∀ y' : E', C.graphPoint y' ∉ K → μ₀ y' = 0 := fun y' hy' ↦ by
    dsimp only [μ₀]
    by_cases hxfr : C.graphPoint y' ∈ frontier Ω
    · rw [HolderPotential.extFrontierFun_of_mem _ hxfr]
      exact hν_zero ⟨C.graphPoint y', hxfr⟩ hy'
    · exact HolderPotential.extFrontierFun_of_notMem _ hxfr
  have hμ₀_cs : HasCompactSupport μ₀ :=
    HasCompactSupport.of_support_subset_isCompact hK₀_cpt fun y' hy' ↦ by
      by_contra hnot
      exact hy' (hμ₀_zero_notK y' hnot)
  have hmaps : MapsTo C.graphPoint U₀ (frontier Ω) := fun y' hy' ↦ by
    have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq]
      exact ⟨hy', by
        rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.toCoord_fromCoord,
          verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]⟩
    exact hmem.2
  have hμ₀_fd_on_U₀ : ∀ (y' : E') (hy' : y' ∈ U₀), HasFDerivAt μ₀
      ((innerSL ℝ (ν.tangGradHolder ⟨C.graphPoint y', hmaps hy'⟩)).comp
        (fderiv ℝ C.graphPoint y')) y' := fun y' hy' ↦ by
    have hg_fd : HasFDerivWithinAt (HolderPotential.extFrontierFun Ω ν)
        (innerSL ℝ (ν.tangGradHolder ⟨C.graphPoint y', hmaps hy'⟩))
        (frontier Ω) (C.graphPoint y') :=
      ν.hasFDerivWithinAt_frontier hΩ (fun w ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ w.property,
          HolderPotential.BoundaryC1Holder.valHolder_apply]) ⟨C.graphPoint y', hmaps hy'⟩
    have hfd_self : HasFDerivAt C.graphPoint (fderiv ℝ C.graphPoint y') y' :=
      (hasFDerivAt_graphPoint hn C hcd y').differentiableAt.hasFDerivAt
    exact (hg_fd.comp y' hfd_self.hasFDerivWithinAt hmaps).hasFDerivAt
      (hU₀_open.mem_nhds hy')
  have hμ₀_cd : ContDiff ℝ 1 μ₀ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y' ↦ ?_, continuous_iff_continuousAt.mpr fun y' ↦ ?_⟩
    · by_cases hy' : y' ∈ U₀
      · exact (hμ₀_fd_on_U₀ y' hy').differentiableAt
      · have hnotK₀ : y' ∉ K₀ := fun hm ↦ hy' (hK₀_sub_U₀ hm)
        have hev : μ₀ =ᶠ[𝓝 y'] 0 := by
          filter_upwards [hK₀_closed.isOpen_compl.mem_nhds hnotK₀] with z hz
          exact hμ₀_zero_notK z hz
        exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hy' : y' ∈ U₀
      · let g_tang : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
          by classical exact if hx : x ∈ frontier Ω then ν.tangGradHolder ⟨x, hx⟩ else 0
        have hg_tang_cont : ContinuousOn g_tang (frontier Ω) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (frontier Ω).domRestrict g_tang = fun z : frontier Ω ↦ ν.tangGradHolder z := by
            funext z
            change g_tang z.val = _
            dsimp only [g_tang]
            classical exact dite_eq_left z.property
          rw [heq]
          exact ν.tangGradHolder.continuous
        have hcomp_cont : ContinuousAt
            (fun w : E' ↦ (innerSL ℝ (g_tang (C.graphPoint w))).comp
              (fderiv ℝ C.graphPoint w)) y' := by
          have h1 : ContinuousAt (fun w : E' ↦ g_tang (C.graphPoint w)) y' :=
            (hg_tang_cont.comp hcont_cgp.continuousOn hmaps).continuousAt
              (hU₀_open.mem_nhds hy')
          have h2 : ContinuousAt (fun w : E' ↦ innerSL ℝ (g_tang (C.graphPoint w))) y' :=
            (innerSL ℝ).continuous.continuousAt.comp h1
          have h3 : ContinuousAt (fderiv ℝ C.graphPoint) y' := by
            have heq_cgp : C.graphPoint = fun z ↦ C.center + C.rotation.symm
                ((TauCeti.PDE.euclideanSplitEquiv hn).symm
                  (WithLp.toLp 2 (C.profile z, z))) := by
              funext z
              rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
              congr 2
              symm
              rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
              exact WithLp.ofLp_injective 2 (Prod.ext
                (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
                (by simp [TauCeti.PDE.snd_euclideanSplitEquiv,
                  tangentialCoord_euclideanSplitJoin]))
            have hcgp_cd1 : ContDiff ℝ 1 C.graphPoint := by
              rw [heq_cgp]
              exact contDiff_const.add
                ((C.rotation.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
                  (TauCeti.PDE.euclideanSplitEquiv
                    hn).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
                  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
                    E').symm.toContinuousLinearMap.contDiff.comp (hcd.prodMk contDiff_id)))
            exact (hcgp_cd1.continuous_fderiv one_ne_zero).continuousAt
          exact h2.clm_comp h3
        refine hcomp_cont.congr ?_
        filter_upwards [hU₀_open.mem_nhds hy'] with w hw
        have hgt : g_tang (C.graphPoint w) =
          ν.tangGradHolder ⟨C.graphPoint w, hmaps hw⟩ := by
          dsimp only [g_tang]; classical exact dite_eq_left (hmaps hw)
        rw [hgt, (hμ₀_fd_on_U₀ w hw).fderiv]
      · have hnotK₀ : y' ∉ K₀ := fun hm ↦ hy' (hK₀_sub_U₀ hm)
        have hev : fderiv ℝ μ₀ =ᶠ[𝓝 y'] 0 := by
          have hevμ : μ₀ =ᶠ[𝓝 y'] 0 := by
            filter_upwards [hK₀_closed.isOpen_compl.mem_nhds hnotK₀] with z hz
            exact hμ₀_zero_notK z hz
          exact hevμ.eventuallyEq_nhds.mono fun x hx ↦ hx.fderiv_eq.trans (by simp)
        exact continuousAt_const.congr hev.symm
  let v_rot : EuclideanSpace ℝ (Fin n) := C.rotation v
  let w_rot : EuclideanSpace ℝ (Fin n) := C.rotation w
  let v' : E' := tangentialCoord v_rot
  let v_n : ℝ := verticalCoord v_rot
  let w' : E' := tangentialCoord w_rot
  let w_n : ℝ := verticalCoord w_rot
  have hv_eq : v_rot = @euclideanSplitJoin n v' v_n :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord v_rot).symm
  have hw_eq : w_rot = @euclideanSplitJoin n w' w_n :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord w_rot).symm
  let rhs : E' → ℝ := fun y' ↦
    (fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
      fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v') +
      (w_n * fderiv ℝ μ₀ y' v' - v_n * fderiv ℝ μ₀ y' w')
  have h_integrand_eq : ∀ y' : E',
      ‖C.inwardNormal y'‖ •
        HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w ν)
          (C.graphPoint y') = rhs y' := by
    intro y'
    by_cases hy' : y' ∈ U₀
    · have hfr : C.graphPoint y' ∈ frontier Ω := hmaps hy'
      have hν_eq := c1OutwardNormal_graphPoint_eq hΩ hr₀ hM hcd hmatch hy'
      rw [smul_eq_mul, HolderPotential.extFrontierFun_of_mem _ hfr,
        show (⇑(tangentialCurlDerivCLM hΩ v w ν) ⟨C.graphPoint y', hfr⟩ : ℝ) =
          tangentialCurlDerivCLM hΩ v w ν ⟨C.graphPoint y', hfr⟩ from rfl,
        tangentialCurlDerivCLM_apply, hν_eq, BoundaryGraphChart.unitOutwardNormal_apply]
      have hpos : 0 < ‖C.inwardNormal y'‖ :=
        lt_of_lt_of_le zero_lt_one (C.one_le_norm_inwardNormal hn y')
      let τ : EuclideanSpace ℝ (Fin n) := ν.tangGradHolder ⟨C.graphPoint y', hfr⟩
      let τ_rot : EuclideanSpace ℝ (Fin n) := C.rotation τ
      let τ' : E' := tangentialCoord τ_rot
      let τ_n : ℝ := verticalCoord τ_rot
      have hτ_eq : τ_rot = @euclideanSplitJoin n τ' τ_n :=
        (euclideanSplitJoin_tangentialCoord_verticalCoord τ_rot).symm
      have h_scale : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖C.inwardNormal y'‖ * ⟪-(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y'), x⟫_ℝ =
            -⟪C.inwardNormal y', x⟫_ℝ := fun x ↦ by
        rw [inner_neg_left, real_inner_smul_left]
        field_simp [hpos.ne']
      have h_N_inner : ∀ (a : E') (a_n : ℝ) (x : EuclideanSpace ℝ (Fin n)),
          C.rotation x = @euclideanSplitJoin n a a_n →
          ⟪C.inwardNormal y', x⟫_ℝ = a_n - fderiv ℝ C.profile y' a := fun a a_n x hx_eq ↦ by
        rw [BoundaryGraphChart.inwardNormal_apply, ← C.rotation.inner_map_map,
          C.rotation.apply_symm_apply]
        change ⟪@euclideanSplitJoin n (-gradient C.profile y') 1, C.rotation x⟫_ℝ = _
        rw [hx_eq, euclideanSplitJoin_inner_eq hn, inner_neg_left, inner_gradient_left, one_mul]
        ring
      have h_N_v := h_N_inner v' v_n v hv_eq
      have h_N_w := h_N_inner w' w_n w hw_eq
      have h_dμ : ∀ u' : E', fderiv ℝ μ₀ y' u' = ⟪τ', u'⟫_ℝ + τ_n * fderiv ℝ C.profile y' u' := by
        intro u'
        rw [(hμ₀_fd_on_U₀ y' hy').fderiv, ContinuousLinearMap.comp_apply]
        have hjoin : fderiv ℝ C.graphPoint y' u' =
            C.rotation.symm (@euclideanSplitJoin n u' (fderiv ℝ C.profile y' u')) := by
          rw [(hasFDerivAt_graphPoint hn C hcd y').fderiv]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply]
          change C.rotation.symm ((TauCeti.PDE.euclideanSplitEquiv hn).symm
              (WithLp.toLp 2 (fderiv ℝ C.profile y' u', u'))) =
            C.rotation.symm (@euclideanSplitJoin n u' (fderiv ℝ C.profile y' u'))
          congr 1
          rw [(TauCeti.PDE.euclideanSplitEquiv hn).symm_apply_eq]
          exact WithLp.ofLp_injective 2 (Prod.ext
            (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
            (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
        rw [hjoin, innerSL_apply_apply, ← C.rotation.inner_map_map, C.rotation.apply_symm_apply]
        change ⟪τ_rot, @euclideanSplitJoin n u' (fderiv ℝ C.profile y' u')⟫_ℝ = _
        rw [hτ_eq, euclideanSplitJoin_inner_eq hn]
      have h_τ_v : ⟪τ, v⟫_ℝ = fderiv ℝ μ₀ y' v' + τ_n * ⟪C.inwardNormal y', v⟫_ℝ := by
        rw [← C.rotation.inner_map_map]
        change ⟪τ_rot, v_rot⟫_ℝ = _
        rw [hτ_eq, hv_eq, euclideanSplitJoin_inner_eq hn, h_dμ v', h_N_v]
        ring
      have h_τ_w : ⟪τ, w⟫_ℝ = fderiv ℝ μ₀ y' w' + τ_n * ⟪C.inwardNormal y', w⟫_ℝ := by
        rw [← C.rotation.inner_map_map]
        change ⟪τ_rot, w_rot⟫_ℝ = _
        rw [hτ_eq, hw_eq, euclideanSplitJoin_inner_eq hn, h_dμ w', h_N_w]
        ring
      change ‖C.inwardNormal y'‖ *
          (⟪-(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y'), v⟫_ℝ * ⟪τ, w⟫_ℝ -
            ⟪-(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y'), w⟫_ℝ * ⟪τ, v⟫_ℝ) = rhs y'
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h_scale v, h_scale w, h_τ_v, h_τ_w, h_N_v, h_N_w]
      dsimp only [rhs]
      ring
    · have hnotK : C.graphPoint y' ∉ K := fun hm ↦ hy' (hK_sub hm)
      have hnotK₀ : y' ∉ K₀ := fun hm ↦ hy' (hK₀_sub_U₀ hm)
      have hevμ : μ₀ =ᶠ[𝓝 y'] 0 := by
        filter_upwards [hK₀_closed.isOpen_compl.mem_nhds hnotK₀] with z hz
        exact hμ₀_zero_notK z hz
      have hfd0 : fderiv ℝ μ₀ y' = 0 := by rw [hevμ.fderiv_eq]; simp
      have h_lhs0 : HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w ν)
          (C.graphPoint y') = 0 := by
        by_cases hfr : C.graphPoint y' ∈ frontier Ω
        · have htg := tangGradHolder_eq_zero_outside_compact hΩ ν hK_cpt.isClosed hν_zero
            ⟨C.graphPoint y', hfr⟩ hnotK
          rw [HolderPotential.extFrontierFun_of_mem _ hfr,
            show (⇑(tangentialCurlDerivCLM hΩ v w ν) ⟨C.graphPoint y', hfr⟩ : ℝ) =
              tangentialCurlDerivCLM hΩ v w ν ⟨C.graphPoint y', hfr⟩ from rfl,
            tangentialCurlDerivCLM_apply, htg]
          simp
        · exact HolderPotential.extFrontierFun_of_notMem _ hfr
      dsimp only [rhs]
      rw [h_lhs0, hfd0]
      simp
  rw [setIntegral_congr_fun hU₀_open.measurableSet fun y' _ ↦ h_integrand_eq y',
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦ by
      have hnotK₀ : y' ∉ K₀ := fun hm ↦ hy' (hK₀_sub_U₀ hm)
      have hevμ : μ₀ =ᶠ[𝓝 y'] 0 := by
        filter_upwards [hK₀_closed.isOpen_compl.mem_nhds hnotK₀] with z hz
        exact hμ₀_zero_notK z hz
      have hfd0 : fderiv ℝ μ₀ y' = 0 := by rw [hevμ.fderiv_eq]; simp
      simp [rhs, hfd0]]
  have hint_comm : Integrable (fun y' : E' ↦
      fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
        fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v') volume := by
    have hc : Continuous (fun y' : E' ↦
        fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
          fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v') :=
      ((((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hμ₀_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).sub
        (((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hμ₀_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
    have hcs : HasCompactSupport (fun y' : E' ↦
        fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
          fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v') :=
      ((hμ₀_cs.fderiv_apply ℝ w').mul_left).sub ((hμ₀_cs.fderiv_apply ℝ v').mul_left)
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_v' : Integrable (fun y' : E' ↦ w_n * fderiv ℝ μ₀ y' v') volume :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (μ := volume) hμ₀_cd hμ₀_cs v').const_mul w_n
  have hint_w' : Integrable (fun y' : E' ↦ v_n * fderiv ℝ μ₀ y' w') volume :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (μ := volume) hμ₀_cd hμ₀_cs w').const_mul v_n
  rw [show rhs = fun y' ↦ (fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
        fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v') +
      (w_n * fderiv ℝ μ₀ y' v' - v_n * fderiv ℝ μ₀ y' w') from rfl,
    integral_add (f := fun y' : E' ↦
        fderiv ℝ C.profile y' v' * fderiv ℝ μ₀ y' w' -
          fderiv ℝ C.profile y' w' * fderiv ℝ μ₀ y' v')
      (g := fun y' : E' ↦ w_n * fderiv ℝ μ₀ y' v' - v_n * fderiv ℝ μ₀ y' w')
      hint_comm (hint_v'.sub hint_w'),
    integral_sub hint_v' hint_w', integral_const_mul, integral_const_mul,
    integral_fderiv_comm_sub_eq_zero hcd hgrad_bd hμ₀_cd hμ₀_cs v' w',
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hμ₀_cd hμ₀_cs v',
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hμ₀_cd hμ₀_cs w']
  ring

private lemma exists_frontier_chart_cover_and_partition {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ (m : ℕ) (C : Fin m → BoundaryGraphChart n) (r₀ M : Fin m → ℝ)
      (ψ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, 0 < r₀ i ∧ 0 ≤ M i ∧ (C i).profile 0 = 0 ∧ ContDiff ℝ 1 (C i).profile ∧
        (∀ y', ‖fderiv ℝ (C i).profile y'‖ ≤ M i) ∧
        (∀ a b, |(C i).profile a - (C i).profile b| ≤ M i * ‖a - b‖) ∧
        (C i).MatchesCylinder (r₀ i) (M i) Ω) ∧
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ ball (C i).center (r₀ i)) ∧
      ∀ x ∈ frontier Ω, ∑ i : Fin m, ψ i x = 1 := by
  obtain ⟨_, _, _, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C_at hcent h0 hcd hbd _ hmatch using fun x : frontier Ω ↦ hcharts x.val x.property
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ ball x.val r₀)
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hr₀⟩)
  let m : ℕ := t.card; let eFin : Fin m ≃ t := t.equivFin.symm
  let C : Fin m → BoundaryGraphChart n := fun i ↦ C_at (eFin i).val
  have hcov : frontier Ω ⊆ ⋃ i : Fin m, ball (C i).center r₀ := fun x hx ↦ by
    obtain ⟨y, hyt, hyb⟩ := mem_iUnion₂.mp (ht hx)
    let i : Fin m := eFin.symm ⟨y, hyt⟩
    have hxi : x ∈ ball (C i).center r₀ := by
      dsimp only [C]; rw [hcent]; simpa [i, eFin] using hyb
    exact mem_iUnion.mpr ⟨i, hxi⟩
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_supp, _, hψ_sum⟩ :=
    exists_contDiff_partitionOfUnity_of_isCompact hfr_cpt (fun _ ↦ isOpen_ball) hcov
  refine ⟨m, C, fun _ ↦ r₀, fun _ ↦ M, ψ, fun i ↦ ?_,
    fun i ↦ ⟨hψ_cd i, hψ_cs i, hψ_supp i⟩, hψ_sum⟩
  have hfd : ∀ z, ‖fderiv ℝ (C i).profile z‖ ≤ M := fun z ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hbd _ 1 le_rfl z
  have hlip : ∀ a b, |(C i).profile a - (C i).profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ((hcd _).differentiable one_ne_zero) z)
      (fun z _ ↦ hfd z) (mem_univ b) (mem_univ a)
  exact ⟨hr₀, hM.le, h0 _, hcd _, hfd, hlip, hmatch _⟩

private lemma integrable_extFrontierFun_surface {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hfin : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    {f : frontier Ω → ℝ} (hf : Continuous f) :
    Integrable (HolderPotential.extFrontierFun Ω f) (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hcont : ContinuousOn (HolderPotential.extFrontierFun Ω f) (frontier Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (frontier Ω).domRestrict (HolderPotential.extFrontierFun Ω f) = f := by
      funext z; exact HolderPotential.extFrontierFun_of_mem f z.property
    rwa [heq]
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M_s, hMs⟩ := hfr_cpt.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound ?_ M_s ?_
  · rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
  · rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ hMs x hx

private noncomputable def holderSpaceOfContDiffOne {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ 1 f) : TauCeti.HolderSpace α K F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let bcf : BoundedContinuousFunction K F := BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ f z.val, hf.continuous.comp continuous_subtypeVal⟩
  have hf_mem : MemHolder α (bcf : K → F) := by
    by_cases hne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      have hcb_ne : (closedBall (0 : E) R).Nonempty := let ⟨x, hx⟩ := hne; ⟨x, hR hx⟩
      obtain ⟨x₁, _, hx₁⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn hcb_ne
        (hf.continuous_fderiv one_ne_zero).norm.continuousOn
      obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.continuous.norm.continuousOn
      let L : ℝ≥0 := ⟨‖fderiv ℝ f x₁‖, norm_nonneg _⟩; let M₀ : ℝ≥0 := ⟨‖f x₀‖, norm_nonneg _⟩
      have hlip : LipschitzOnWith L f K := by
        rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [dist_eq_norm, dist_eq_norm]
        exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z hz ↦ hx₁ hz) (hR hy) (hR hx)
      have hhold : HolderOnWith (L + 2 * M₀) α f K :=
        hlip.holderOnWith_of_norm_le (fun z hz ↦ hx₀ hz) (NNReal.coe_le_coe.mp hα)
      exact HolderWith.memHolder (C :=
          L + 2 * M₀) fun z₁ z₂ ↦ hhold z₁.val z₁.property z₂.val z₂.property
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact HolderWith.memHolder (C := 0) fun z₁ ↦ False.elim (by simpa [hne] using z₁.property)
  exact TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hf_mem

private lemma holderSpaceOfContDiffOne_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ 1 f) (z : K) :
    holderSpaceOfContDiffOne hα hK hf z = f z.val := by
  dsimp only [holderSpaceOfContDiffOne]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; rfl

private noncomputable def boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    HolderPotential.BoundaryC1Holder α Ω :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_isBoundedCkHolderDomain hΩ
  let hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  let hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let valH := holderSpaceOfContDiffOne hα hfr_cpt (hg.of_le (by norm_num))
  let hgrad_cd : ContDiff ℝ 1 (gradient g) := by
    have heq : gradient g = fun x ↦ InnerProductSpace.toDualSymmL (fderiv ℝ g x) := by
      funext x; simp [gradient, InnerProductSpace.toDualSymmL_apply]
    exact heq ▸ InnerProductSpace.toDualSymmL.contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))
  let gradAmb := holderSpaceOfContDiffOne hα hfr_cpt hgrad_cd
  let νH := HolderPotential.c1OutwardNormalHolder hα hΩ
  let innerBilin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let dotH := innerBilin.compHolder₂ gradAmb νH
  let gradH := gradAmb - (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ dotH νH
  have hinnerBilin : ∀ a b : EuclideanSpace ℝ (Fin n), innerBilin a b = ⟪a, b⟫_ℝ :=
    fun a b ↦ innerSL_apply_apply ℝ a b
  HolderPotential.BoundaryC1Holder.mkOfDomain hΩ valH gradH
    (fun x ↦ by
      simp only [gradH, dotH, νH, gradAmb, TauCeti.HolderSpace.sub_apply,
        ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        HolderPotential.c1OutwardNormalHolder_apply hα hΩ x, hinnerBilin,
        holderSpaceOfContDiffOne_apply, inner_sub_left, real_inner_smul_left]
      have hnu_sq : ⟪TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
          Ω x.val, TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
          Ω x.val⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, TauCeti.PDE.norm_c1OutwardNormal hC1 x.property, one_pow]
      rw [hnu_sq, mul_one, sub_self])
    (fun x ↦ by dsimp only [valH]; rw [holderSpaceOfContDiffOne_apply])
    (fun x ↦ by
      have hg_fd : HasFDerivWithinAt g (innerSL ℝ (gradient g x.val)) (frontier Ω) x.val := by
        have hfd := (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x.val).hasFDerivAt
        have heq : innerSL ℝ (gradient g x.val) = fderiv ℝ g x.val := by
          ext v; rw [innerSL_apply_apply, inner_gradient_left]
        exact (heq ▸ hfd.congr_fderiv hfd.fderiv.symm).hasFDerivWithinAt
      have h0_fd : HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (dotH x • innerSL ℝ (TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.val)) (frontier Ω) x.val :=
        ((HolderPotential.hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ
          x.property).const_smul (dotH x)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp) (by simp)
      have hsub := hg_fd.sub h0_fd
      have hg_eq : g - (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = g := by funext y; simp
      have hL_eq : innerSL ℝ (gradient g x.val) -
          dotH x • innerSL ℝ (TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.val) = innerSL ℝ (gradH x) := by
        ext v
        simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, gradH, dotH, νH,
          gradAmb, TauCeti.HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
          ContinuousLinearMap.lsmul_apply, HolderPotential.c1OutwardNormalHolder_apply hα hΩ x,
          hinnerBilin, holderSpaceOfContDiffOne_apply, inner_sub_left, real_inner_smul_left]
      rwa [hg_eq, hL_eq] at hsub)

private lemma boundaryC1HolderOfContDiffTwo_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (z : frontier Ω) :
    boundaryC1HolderOfContDiffTwo hΩ hg z = g z.val := by
  dsimp only [boundaryC1HolderOfContDiffTwo]
  rw [← HolderPotential.BoundaryC1Holder.valHolder_apply,
    HolderPotential.BoundaryC1Holder.valHolder_mkOfDomain, holderSpaceOfContDiffOne_apply]

private lemma tangGradHolder_boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (z : frontier Ω) :
    (boundaryC1HolderOfContDiffTwo hΩ hg).tangGradHolder z =
      gradient g z.val - ⟪gradient g z.val,
        TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ •
        TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val := by
  dsimp only [boundaryC1HolderOfContDiffTwo]
  rw [HolderPotential.BoundaryC1Holder.tangGradHolder_mkOfDomain]
  have hinnerBilin : ∀ a b : EuclideanSpace ℝ (Fin n),
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) a b =
        ⟪a, b⟫_ℝ := fun a b ↦ innerSL_apply_apply ℝ a b
  simp only [TauCeti.HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.lsmul_apply,
    HolderPotential.c1OutwardNormalHolder_apply (coe_le_one_of_isBoundedCkHolderDomain hΩ) hΩ z,
    hinnerBilin, holderSpaceOfContDiffOne_apply]

/-- **Surface Integration by Parts for the Maue Operator** (`∫_{∂Ω} M_{v, w} μ dσ = 0`): for
every bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 ≤ α ≤ 1`), constant directions
`v, w ∈ ℝⁿ`, and `μ ∈ C^{1,α}(∂Ω)`, the surface integral of `M_{v, w} μ` vanishes. -/
theorem integral_tangentialCurlDeriv_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (v w : EuclideanSpace ℝ (Fin n)) (μ : HolderPotential.BoundaryC1Holder α Ω) :
    ∫ x, HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w μ) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
  have hfin : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨m, C, r₀, M, ψ, hcharts, hψ_spec, hsum⟩ :=
    exists_frontier_chart_cover_and_partition hΩ
  let χ : Fin m → HolderPotential.BoundaryC1Holder α Ω := fun i ↦
    boundaryC1HolderOfContDiffTwo hΩ ((hψ_spec i).1.of_le (by simp))
  have hχ_apply : ∀ (i : Fin m) (z : frontier Ω), χ i z = ψ i z.val := fun i z ↦
    boundaryC1HolderOfContDiffTwo_apply hΩ ((hψ_spec i).1.of_le (by simp)) z
  let ν : Fin m → HolderPotential.BoundaryC1Holder α Ω := fun i ↦
    HolderPotential.BoundaryC1Holder.mulCLM (χ i) μ
  have hsum_bdry : ∀ (s : Finset (Fin m)) (f : Fin m → HolderPotential.BoundaryC1Holder α Ω)
      (z : frontier Ω), (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := fun s f z ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [HolderPotential.BoundaryC1Holder.zero_apply]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        HolderPotential.BoundaryC1Holder.add_apply, ih]
  have hμ_eq : μ = ∑ i : Fin m, ν i := by
    apply HolderPotential.BoundaryC1Holder.ext; intro z; rw [hsum_bdry]
    have hpt : ∀ i : Fin m, ν i z = ψ i z.val * μ z := fun i ↦ by
      dsimp only [ν]; rw [HolderPotential.BoundaryC1Holder.mulCLM_apply, hχ_apply i z]
    simp_rw [hpt, ← Finset.sum_mul, hsum z.val z.property, one_mul]
  have hM_eq : tangentialCurlDerivCLM hΩ v w μ =
      ∑ i : Fin m, tangentialCurlDerivCLM hΩ v w (ν i) := by
    conv_lhs => rw [hμ_eq]
    exact map_sum (tangentialCurlDerivCLM hΩ v w) ν Finset.univ
  have hext_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w μ) x =
        ∑ i : Fin m, HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w (ν i)) x := by
    intro x
    by_cases hxfr : x ∈ frontier Ω
    · simp only [HolderPotential.extFrontierFun_of_mem _ hxfr]
      change (tangentialCurlDerivCLM hΩ v w μ) ⟨x, hxfr⟩ =
        ∑ i : Fin m, (tangentialCurlDerivCLM hΩ v w (ν i)) ⟨x, hxfr⟩
      rw [hM_eq, TauCeti.HolderSpace.sum_apply]
    · simp [HolderPotential.extFrontierFun_of_notMem _ hxfr]
  have hint : ∀ i : Fin m,
      Integrable (HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w (ν i)))
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun i ↦
    integrable_extFrontierFun_surface hΩ.isBounded hfin
      (tangentialCurlDerivCLM hΩ v w (ν i)).continuous
  simp_rw [hext_eq]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨hr₀, hM, h0, hcd, hgrad_bd, hlip, hmatch⟩ := hcharts i
  obtain ⟨_hψ_cd, hψ_cs, hψ_supp⟩ := hψ_spec i
  refine integral_tangentialCurlDeriv_eq_zero_of_compact_subset hΩ hr₀ hM h0 hcd hgrad_bd hlip
    hmatch hψ_cs hψ_supp (ν i) (fun z hz ↦ ?_) v w
  dsimp only [ν]
  rw [HolderPotential.BoundaryC1Holder.mulCLM_apply, hχ_apply i z,
    image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **Antisymmetric Integration by Parts for the Maue Operator**:
`∫_{∂Ω} φ (M_{v, w} μ) dσ = -∫_{∂Ω} (M_{v, w} φ) μ dσ` for any bounded `C^{1,α}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 ≤ α ≤ 1`), directions `v, w ∈ ℝⁿ`, and `φ, μ ∈ C^{1,α}(∂Ω)`. -/
theorem integral_mul_tangentialCurlDeriv_eq_neg {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (v w : EuclideanSpace ℝ (Fin n)) (φ μ : HolderPotential.BoundaryC1Holder α Ω) :
    (∫ x, HolderPotential.extFrontierFun Ω φ x *
        HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w μ) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      -(∫ x, HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w φ) x *
          HolderPotential.extFrontierFun Ω μ x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) := by
  have hfin : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h0 := integral_tangentialCurlDeriv_eq_zero hΩ v w
    (HolderPotential.BoundaryC1Holder.mulCLM φ μ)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      HolderPotential.extFrontierFun Ω
          (tangentialCurlDerivCLM hΩ v w (HolderPotential.BoundaryC1Holder.mulCLM φ μ)) x =
        HolderPotential.extFrontierFun Ω φ x *
          HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w μ) x +
        HolderPotential.extFrontierFun Ω (tangentialCurlDerivCLM hΩ v w φ) x *
          HolderPotential.extFrontierFun Ω μ x := fun x ↦ by
    by_cases hxfr : x ∈ frontier Ω
    · simp only [HolderPotential.extFrontierFun_of_mem _ hxfr]
      rw [tangentialCurlDerivCLM_apply, tangentialCurlDerivCLM_apply, tangentialCurlDerivCLM_apply,
        tangGradHolder_mulCLM hΩ φ μ ⟨x, hxfr⟩, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      ring
    · simp [HolderPotential.extFrontierFun_of_notMem _ hxfr]
  have hint_prod : ∀ (f g : frontier Ω → ℝ), Continuous f → Continuous g →
      Integrable (fun x ↦ HolderPotential.extFrontierFun Ω f x *
        HolderPotential.extFrontierFun Ω g x) (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    fun f g hf hg ↦ by
      have heq : (fun x ↦ HolderPotential.extFrontierFun Ω f x *
          HolderPotential.extFrontierFun Ω g x) =
          HolderPotential.extFrontierFun Ω (fun z ↦ f z * g z) := by
        funext x; by_cases hxfr : x ∈ frontier Ω <;>
          simp [HolderPotential.extFrontierFun_of_mem, HolderPotential.extFrontierFun_of_notMem,
            hxfr]
      rw [heq]; exact integrable_extFrontierFun_surface hΩ.isBounded hfin (hf.mul hg)
  have hint1 := hint_prod φ (tangentialCurlDerivCLM hΩ v w μ)
    φ.valHolder.continuous (tangentialCurlDerivCLM hΩ v w μ).continuous
  have hint2 := hint_prod (tangentialCurlDerivCLM hΩ v w φ) μ
    (tangentialCurlDerivCLM hΩ v w φ).continuous μ.valHolder.continuous
  simp_rw [hpt] at h0
  rw [integral_add hint1 hint2] at h0
  linarith

/- Non-degenerate example for the Maue tangential curl operator and surface integration by parts
on the three-dimensional unit ball `B = ball 0 1 ⊆ ℝ³`, taking `v = e₀`, `w = e₁`, `φ(x) = x₀`,
and `μ(x) = x₁`, so that `M_{e₀, e₁} μ(x) = x₀ ≠ 0` and
`∫_{∂B} φ (M_{e₀, e₁} μ) dσ = ∫_{∂B} x₀² dσ > 0`. -/
example {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    ∃ (hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (v w : EuclideanSpace ℝ (Fin 3))
      (φ μ : HolderPotential.BoundaryC1Holder α B),
      tangentialCurlDerivCLM hB v w μ ≠ 0 ∧
      0 < (∫ x, HolderPotential.extFrontierFun B φ x *
          HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB v w μ) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure B)) ∧
      (∫ x, HolderPotential.extFrontierFun B φ x *
          HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB v w μ) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure B)) =
        -(∫ x, HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB v w φ) x *
            HolderPotential.extFrontierFun B μ x
            ∂(TauCeti.PDE.euclideanSurfaceMeasure B)) := by
  intro B
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα one_pos 0
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let φ := boundaryC1HolderOfContDiffTwo hB (L₀.contDiff.of_le le_top)
  let μ := boundaryC1HolderOfContDiffTwo hB (L₁.contDiff.of_le le_top)
  have hφ_apply : ∀ z : frontier B, φ z = z.val 0 := fun z ↦ by
    dsimp only [φ]; rw [boundaryC1HolderOfContDiffTwo_apply]; rfl
  have hgrad_μ : ∀ z : frontier B, μ.tangGradHolder z = e₁ - z.val 1 • z.val := fun z ↦ by
    dsimp only [μ]; rw [tangGradHolder_boundaryC1HolderOfContDiffTwo]
    have hgrad_L₁ : gradient L₁ z.val = e₁ := by
      rw [gradient, L₁.fderiv]; refine ext_inner_right ℝ fun w ↦ ?_
      rw [InnerProductSpace.toDual_symm_apply]; change L₁ w = ⟪e₁, w⟫_ℝ
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]; rfl
    have hν : TauCeti.PDE.c1OutwardNormal (by omega : 0 < 3) B z.val = z.val := by
      simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 zero_lt_one z.property
    rw [hgrad_L₁, hν, show ⟪e₁, z.val⟫_ℝ = z.val 1 by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]]
  have hM_apply : ∀ z : frontier B, tangentialCurlDerivCLM hB e₀ e₁ μ z = z.val 0 := fun z ↦ by
    have hν : TauCeti.PDE.c1OutwardNormal (by omega : 0 < 3) B z.val = z.val := by
      simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 zero_lt_one z.property
    have h01 : ⟪e₁, e₀⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]; simp [e₀]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]; simp [e₁]
    have hz0 : ⟪z.val, e₀⟫_ℝ = z.val 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have hz1 : ⟪z.val, e₁⟫_ℝ = z.val 1 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [tangentialCurlDerivCLM_apply, hν, hgrad_μ z, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, hz0, hz1, h11, h01]; ring
  have he₀_fr : e₀ ∈ frontier B := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm,
      PiLp.norm_single, norm_one]
  refine ⟨hB, e₀, e₁, φ, μ, ?_, ?_, integral_mul_tangentialCurlDeriv_eq_neg hB e₀ e₁ φ μ⟩
  · intro h0; have h1 := hM_apply ⟨e₀, he₀_fr⟩; rw [h0, TauCeti.HolderSpace.zero_apply] at h1
    have hval : e₀ 0 = 1 := by simp [e₀]
    linarith
  · have hfin := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hB
    obtain ⟨_, _, _, r₀, M, hck⟩ :=
      TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hB.isBoundedCkHolderDomain_one_zero
    rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
    obtain ⟨C, hcent, h0, hcd, _hbd, _, hmatch⟩ := hcharts e₀ he₀_fr
    let r : ℝ := min r₀ (1 / 2)
    have hr_pos : 0 < r := lt_min hr₀ (by norm_num); have hr_le : r ≤ r₀ := min_le_left _ _
    let E : Set (EuclideanSpace ℝ (Fin 3)) := ball C.center r
    have hE_meas : MeasurableSet E := isOpen_ball.measurableSet
    have hint_full : Integrable (fun x ↦ HolderPotential.extFrontierFun B φ x *
        HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB e₀ e₁ μ) x)
        (TauCeti.PDE.euclideanSurfaceMeasure B) := by
      have heq : (fun x ↦ HolderPotential.extFrontierFun B φ x *
          HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB e₀ e₁ μ) x) =
          HolderPotential.extFrontierFun B (fun z ↦ φ z * tangentialCurlDerivCLM hB e₀ e₁ μ z) := by
        funext x; by_cases hxfr : x ∈ frontier B <;>
          simp [HolderPotential.extFrontierFun_of_mem, HolderPotential.extFrontierFun_of_notMem,
            hxfr]
      rw [heq]; exact integrable_extFrontierFun_surface hB.isBounded hfin
        (φ.valHolder.continuous.mul (tangentialCurlDerivCLM hB e₀ e₁ μ).continuous)
    have h_nn : ∀ x, 0 ≤ HolderPotential.extFrontierFun B φ x *
        HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB e₀ e₁ μ) x := fun x ↦ by
      by_cases hxfr : x ∈ frontier B
      · simp only [HolderPotential.extFrontierFun_of_mem _ hxfr]
        rw [hφ_apply ⟨x, hxfr⟩,
          show (⇑(tangentialCurlDerivCLM hB e₀ e₁ μ) ⟨x, hxfr⟩ : ℝ) =
            tangentialCurlDerivCLM hB e₀ e₁ μ ⟨x, hxfr⟩ from rfl, hM_apply ⟨x, hxfr⟩]
        exact mul_self_nonneg _
      · simp [HolderPotential.extFrontierFun_of_notMem _ hxfr]
    let E' : Set (EuclideanSpace ℝ (Fin 3)) := E ∩ frontier B
    have hE'_meas : MeasurableSet E' := hE_meas.inter isClosed_frontier.measurableSet
    have hmeas_E'_eq :
        TauCeti.PDE.euclideanSurfaceMeasure B E' = TauCeti.PDE.euclideanSurfaceMeasure B E := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, Measure.restrict_apply hE'_meas,
        Measure.restrict_apply hE_meas, inter_assoc, inter_self]
    have h_low : (1 / 4 : ℝ) * (TauCeti.PDE.euclideanSurfaceMeasure B E).toReal ≤
        ∫ x, HolderPotential.extFrontierFun B φ x *
          HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB e₀ e₁ μ) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
      have h1 : (1 / 4 : ℝ) * (TauCeti.PDE.euclideanSurfaceMeasure B E).toReal =
          ∫ _x in E', (1 / 4 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def, hmeas_E'_eq]
      have h2 : ∫ _x in E', (1 / 4 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure B) ≤
          ∫ x in E', HolderPotential.extFrontierFun B φ x *
            HolderPotential.extFrontierFun B (tangentialCurlDerivCLM hB e₀ e₁ μ) x
            ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
        refine setIntegral_mono_on (integrableOn_const (C := (1 / 4 : ℝ))
            (hs := (measure_lt_top _ _).ne))
          hint_full.integrableOn hE'_meas fun x ⟨hxE, hxfr⟩ ↦ ?_
        simp only [HolderPotential.extFrontierFun_of_mem _ hxfr]
        rw [hφ_apply ⟨x, hxfr⟩,
          show (⇑(tangentialCurlDerivCLM hB e₀ e₁ μ) ⟨x, hxfr⟩ : ℝ) =
            tangentialCurlDerivCLM hB e₀ e₁ μ ⟨x, hxfr⟩ from rfl, hM_apply ⟨x, hxfr⟩]
        have hdist : ‖e₀ - x‖ < 1 / 2 := by
          have hxE' : x ∈ ball e₀ r := by simpa [E, hcent] using hxE
          rw [mem_ball, dist_eq_norm, norm_sub_rev] at hxE'
          exact hxE'.trans_le (min_le_right _ _)
        have hsub_le : 1 - x 0 ≤ ‖e₀ - x‖ := by
          rw [show (1 : ℝ) - x 0 = (e₀ - x) 0 by simp [e₀]]
          exact (le_abs_self _).trans (PiLp.norm_apply_le (e₀ - x) 0)
        nlinarith
      exact h1.trans_le (h2.trans (setIntegral_le_integral hint_full (Eventually.of_forall h_nn)))
    have hsurf_pos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure B E).toReal := by
      have hcont_cgp := continuous_graphPoint' (by omega : 0 < 3) C hcd.continuous
      let U := C.graphPoint ⁻¹' E; have hU_open : IsOpen U := isOpen_ball.preimage hcont_cgp
      have h0_mem : (0 : EuclideanSpace ℝ (Fin (3 - 1))) ∈ U := by
        change C.graphPoint 0 ∈ ball C.center r
        have hcgp0 : C.graphPoint 0 = C.center := by
          have hz0 : @euclideanSplitJoin 3 0 0 = 0 := by
            ext i; by_cases hi : i.val < 3 - 1 <;> simp [euclideanSplitJoin_apply, hi]
          rw [BoundaryGraphChart.graphPoint_apply, h0, hz0, BoundaryGraphChart.fromCoord_apply,
            map_zero, add_zero]
        rw [hcgp0]; exact mem_ball_self hr_pos
      have hU_sub : U ⊆ ball (0 : EuclideanSpace ℝ (Fin (3 - 1))) r₀ := fun y' hy' ↦ by
        have hball : C.graphPoint y' ∈ ball C.center r₀ := ball_subset_ball hr_le hy'
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm, BoundaryGraphChart.graphPoint_apply,
          BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
            C.rotation.symm.norm_map] at hball
        have hn_le : ‖y'‖ ≤ ‖@euclideanSplitJoin 3 y' (C.profile y')‖ := by
          have := norm_tangentialCoord_le (@euclideanSplitJoin 3 y' (C.profile y'))
          rwa [tangentialCoord_euclideanSplitJoin] at this
        exact lt_of_le_of_lt hn_le hball
      have hU_lt : volume U < ⊤ := (measure_mono hU_sub).trans_lt isBounded_ball.measure_lt_top
      have hU_pos : 0 < volume.real U :=
        ENNReal.toReal_pos (hU_open.measure_pos volume ⟨0, h0_mem⟩).ne' hU_lt.ne
      have hint_chart : IntegrableOn (fun y' : EuclideanSpace ℝ (Fin (3 - 1)) ↦
          ‖C.inwardNormal y'‖ • (1 : ℝ)) U volume :=
        (integrableOn_euclideanSurfaceMeasure_inter_ball_iff (by omega : 0 < 3) C hr₀ hM.le
          (hcd.differentiable one_ne_zero) hmatch hE_meas (ball_subset_ball hr_le)
          (fun _ ↦ (1 : ℝ))).mp
          (integrableOn_const (C := (1 : ℝ)) (hs := (measure_lt_top _ _).ne))
      have hsurf_eq : (TauCeti.PDE.euclideanSurfaceMeasure B E).toReal =
          ∫ y' in U, ‖C.inwardNormal y'‖ := by
        rw [show (TauCeti.PDE.euclideanSurfaceMeasure B E).toReal =
            ∫ _x in E, (1 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure B) by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def],
          integral_euclideanSurfaceMeasure_inter_ball_eq (by omega : 0 < 3) C hr₀ hM.le
            (hcd.differentiable one_ne_zero) hmatch hE_meas (ball_subset_ball hr_le)]
        simp [U]
      have hU_le : volume.real U ≤ ∫ y' in U, ‖C.inwardNormal y'‖ := by
        rw [show volume.real U = ∫ _y' in U, (1 : ℝ) by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]]
        exact setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := hU_lt.ne))
          (by simpa [smul_eq_mul] using hint_chart) hU_open.measurableSet fun y' _ ↦
          C.one_le_norm_inwardNormal (by omega : 0 < 3) y'
      linarith
    linarith

end MaueIntegrationByParts

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
