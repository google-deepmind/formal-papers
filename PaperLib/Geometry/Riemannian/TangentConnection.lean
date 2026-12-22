/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Sasaki Horizontal and Vertical Gradients on Slit Tangent Bundles

Reusable differential-geometric infrastructure for horizontal and vertical lifts and Sasaki
horizontal and vertical gradients of real-valued functions on `TangentBundle I M` and
`slitTangentBundle I M` of a finite-dimensional Riemannian manifold.

## Main declarations

All public declarations live in `Manifold`:
- `slitTangentBundle`, `slitTangentOver`, `isOpen_slitTangentBundle`, `isOpen_slitTangentOver`,
  `continuous_fiberNorm`, `contMDiffOn_fiberNorm`, `eventually_add_smul_mem_slitTangentBundle`:
  slit tangent bundle `TM \ 0_M`, base-restricted slit bundle, openness, and fibre norm regularity.
- `verticalLift`, `horizontalLift`, `hasMFDerivAt_verticalCurve`,
  `hasMFDerivAt_totalSpace_sectionAlongCurve`,
  `hasMFDerivAt_horizontalLift_of_alongCurve_eq_zero`, `hasMFDerivAt_radialParallel_lift`:
  vertical and Levi-Civita horizontal lifts and curve/parallel-transport characterizations.
- `verticalGradient`, `horizontalGradient`, `inner_verticalGradient_eq_fderiv`,
  `inner_verticalGradient_eq_mvfderiv`, `inner_verticalGradient`,
  `inner_horizontalGradient_eq_mvfderiv`, `hasDerivAt_verticalCurve_inner_verticalGradient`,
  `hasDerivAt_parallelCurve_inner_horizontalGradient`,
  `inner_horizontalGradient_eq_deriv_parallelCurve`,
  `hasDerivAt_radialParallel_inner_horizontalGradient`,
  `inner_horizontalGradient_eq_deriv_radialParallel`,
  `exists_parallelCurve_hasDerivAt_inner_horizontalGradient`: Sasaki vertical and horizontal
  gradients `∇^v f(x, ξ), ∇^h f(x, ξ) ∈ T_x M`.
- `mfderiv_section_eq_horizontalLift_add_verticalLift`,
  `hasMFDerivAt_section_eq_horizontalLift_add_verticalLift`, `isOpen_nonvanishingLocus`,
  `contMDiffOn_comp_section_slitTangent`,
  `mvfderiv_comp_section_eq_horizontalGradient_add_verticalGradient`,
  `inner_mgradient_comp_section`, `contMDiffOn_comp_mgradient_slitTangent`,
  `mvfderiv_comp_mgradient_eq_horizontalGradient_add_verticalGradient`,
  `mvfderiv_comp_mgradient_eq_horizontalGradient_add_hessian`, `mgradient_comp_mgradient_eq`:
  Sasaki splitting and chain rule along vector fields `Y` and gradients `∇u`.
- `verticalGradient_comp_proj`, `horizontalGradient_comp_proj`, `continuous_comp_fiberNorm`,
  `contMDiffOn_comp_fiberNorm`, `horizontalGradient_comp_fiberNorm_eq_zero`,
  `verticalGradient_comp_fiberNorm`, `norm_verticalGradient_comp_fiberNorm`,
  `horizontalGradient_eq_zero_of_abs_eq_comp_fiberNorm`,
  `verticalGradient_eq_smul_of_abs_eq_comp_fiberNorm`,
  `verticalGradient_eq_div_smul_of_abs_eq_comp_fiberNorm`,
  `norm_verticalGradient_of_abs_eq_comp_fiberNorm`: base-only functions, fibre-norm radial
  functions `Φ(‖ξ‖)`, and prescribed-modulus rigidity `|f(x, ξ)| = ψ(‖ξ‖) > 0`.
- `horizontalLift_model_space_apply`, `fromTangentSpace_horizontalGradient_model_space`,
  `fromTangentSpace_verticalGradient_model_space`: flat Euclidean horizontal lift and
  slice-gradient formulas.

## References

* Weiyang Li, Fanheng Xu, *Interior gradient estimates for mean curvature equations on
  Riemannian manifolds*, arXiv:2610.24745 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Slit tangent bundle and fibre norm regularity -/

section SlitTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The **slit tangent bundle** `TM \ 0_M` of a manifold `M`, consisting of all tangent bundle
elements with nonzero fibre vector. -/
def slitTangentBundle : Set (TangentBundle I M) := {v : TangentBundle I M | v.snd ≠ 0}

theorem slitTangentBundle_def : slitTangentBundle I M = {v : TangentBundle I M | v.snd ≠ 0} := by
  rw [slitTangentBundle]

variable {I M}

@[simp, grind =]
theorem mem_slitTangentBundle_iff {v : TangentBundle I M} :
    v ∈ slitTangentBundle I M ↔ v.snd ≠ 0 := by
  rw [slitTangentBundle_def, Set.mem_ofPred_eq]

theorem mk_mem_slitTangentBundle_iff {x : M} {ξ : TangentSpace I x} :
    TotalSpace.mk' E x ξ ∈ slitTangentBundle I M ↔ ξ ≠ 0 := by
  rw [mem_slitTangentBundle_iff]

variable (I) in
/-- The **slit tangent bundle over a base subset** `s ⊆ M`, consisting of all nonzero tangent
vectors based at points of `s`. -/
def slitTangentOver (s : Set M) : Set (TangentBundle I M) :=
  {v : TangentBundle I M | v.proj ∈ s ∧ v.snd ≠ 0}

theorem slitTangentOver_def (s : Set M) :
    slitTangentOver I s = {v : TangentBundle I M | v.proj ∈ s ∧ v.snd ≠ 0} := by
  rw [slitTangentOver]

@[simp, grind =]
theorem mem_slitTangentOver_iff {s : Set M} {v : TangentBundle I M} :
    v ∈ slitTangentOver I s ↔ v.proj ∈ s ∧ v.snd ≠ 0 := by
  rw [slitTangentOver_def, Set.mem_ofPred_eq]

theorem mk_mem_slitTangentOver_iff {s : Set M} {x : M} {ξ : TangentSpace I x} :
    TotalSpace.mk' E x ξ ∈ slitTangentOver I s ↔ x ∈ s ∧ ξ ≠ 0 := by
  rw [mem_slitTangentOver_iff]

theorem slitTangentOver_subset_slitTangentBundle (s : Set M) :
    slitTangentOver I s ⊆ slitTangentBundle I M :=
  fun _ hv ↦ (mem_slitTangentOver_iff.mp hv).2

@[simp]
theorem slitTangentOver_univ : slitTangentOver I (univ : Set M) = slitTangentBundle I M := by
  ext v; simp

/-- If `ξ ≠ 0`, any affine fibre line `t ↦ TotalSpace.mk' E x (ξ + t • Y)` stays in `TM \ 0_M`
for `t` sufficiently close to `0`. -/
theorem eventually_add_smul_mem_slitTangentBundle {x : M} {ξ : TangentSpace I x} (hξ : ξ ≠ 0)
    (Y : TangentSpace I x) :
    ∀ᶠ t : ℝ in 𝓝 0, TotalSpace.mk' E x (ξ + t • Y) ∈ slitTangentBundle I M := by
  have hcont : Continuous (fun t : ℝ ↦ tangentSpaceCastModel I x (ξ + t • Y)) := by
    rw [show (fun t : ℝ ↦ tangentSpaceCastModel I x (ξ + t • Y)) =
      fun t : ℝ ↦ tangentSpaceCastModel I x ξ + t • tangentSpaceCastModel I x Y from
      funext fun _ ↦ by rw [map_add, map_smul]]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have h0 : tangentSpaceCastModel I x (ξ + (0 : ℝ) • Y) ≠ 0 := by simp [hξ]
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h0)]
    with t ht
  rw [mk_mem_slitTangentBundle_iff]
  exact fun hzero ↦ ht (by simp [hzero])

/-- On a `C¹` manifold, the slit tangent bundle `TM \ 0_M` is open in `TM`. -/
theorem isOpen_slitTangentBundle [IsManifold I 1 M] : IsOpen (slitTangentBundle I M) := by
  rw [isOpen_iff_mem_nhds]; intro v hv
  rw [mem_slitTangentBundle_iff] at hv
  let e := trivializationAt E (TangentSpace I) v.proj
  have hx : v.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) v.proj
  have hsrc : v ∈ e.source := e.mem_source.2 hx
  have hev : (e v).2 ≠ 0 := fun h0 ↦ hv ((e.linearEquivAt ℝ v.proj hx).map_eq_zero_iff.mp h0)
  have hcont : ContinuousAt (fun w : TangentBundle I M ↦ (e w).2) v :=
    continuous_snd.continuousAt.comp
      (e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hsrc))
  filter_upwards [e.open_source.mem_nhds hsrc,
      hcont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hev)] with w hwsrc hwnz
  rw [mem_slitTangentBundle_iff]
  exact fun hw0 ↦ hwnz ((e.linearEquivAt ℝ w.proj (e.mem_source.1 hwsrc)).map_eq_zero_iff.mpr hw0)

/-- Over an open subset `s ⊆ M` of a `C¹` manifold, `slitTangentOver I s` is open in `TM`. -/
theorem isOpen_slitTangentOver [IsManifold I 1 M] {s : Set M} (hs : IsOpen s) :
    IsOpen (slitTangentOver I s) := by
  rw [show slitTangentOver I s = TotalSpace.proj ⁻¹' s ∩ slitTangentBundle I M by ext v; simp]
  exact (hs.preimage (FiberBundle.continuous_proj E (TangentSpace I))).inter
    isOpen_slitTangentBundle

/-- When `f` is `C¹` on `TM \ 0_M` and `ξ ≠ 0`, `f` is manifold-differentiable at `(x, ξ)`. -/
theorem mdifferentiableAt_of_contMDiffOn_slitTangentBundle [IsManifold I 1 M]
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {x : M} {ξ : TangentSpace I x} (hξ : ξ ≠ 0) :
    MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ) := by
  have hmem : TotalSpace.mk' E x ξ ∈ slitTangentBundle I M := mk_mem_slitTangentBundle_iff.mpr hξ
  exact ((hf (TotalSpace.mk' E x ξ) hmem).contMDiffAt
    (isOpen_slitTangentBundle.mem_nhds hmem)).mdifferentiableAt one_ne_zero

end SlitTangentBundle

section FiberNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The fibre norm `(x, ξ) ↦ ‖ξ‖` is continuous on the entire tangent bundle. -/
theorem continuous_fiberNorm
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] :
    Continuous (fun v : TangentBundle I M ↦ ‖v.snd‖) := by
  have hsq : ContMDiff I.tangent 𝓘(ℝ) 0 (fun v : TangentBundle I M ↦ ‖v.snd‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (contMDiff_id (I := I.tangent) (n := 0)).inner_bundle contMDiff_id
  exact hsq.continuous.sqrt.congr fun v ↦ Real.sqrt_sq (norm_nonneg v.snd)

/-- The fibre norm `(x, ξ) ↦ ‖ξ‖` is `C^n` on the slit tangent bundle `TM \ 0_M`. -/
theorem contMDiffOn_fiberNorm {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] :
    ContMDiffOn I.tangent 𝓘(ℝ) n (fun v : TangentBundle I M ↦ ‖v.snd‖) (slitTangentBundle I M) := by
  have hsq : ContMDiff I.tangent 𝓘(ℝ) n (fun v : TangentBundle I M ↦ ‖v.snd‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (contMDiff_id (I := I.tangent) (n := n)).inner_bundle contMDiff_id
  have hsqrt : ContMDiffOn I.tangent 𝓘(ℝ) n
      (fun v : TangentBundle I M ↦ Real.sqrt (‖v.snd‖ ^ 2)) (slitTangentBundle I M) := fun v hv ↦ by
    have hpos : 0 < ‖v.snd‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (mem_slitTangentBundle_iff.mp hv))
    exact (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
      (f := fun q : TangentBundle I M ↦ ‖q.snd‖ ^ 2) hsq.contMDiffAt.contMDiffWithinAt
  exact hsqrt.congr fun v _ ↦ (Real.sqrt_sq (norm_nonneg v.snd)).symm

/-- If `Φ : ℝ → ℝ` is continuous on `[0, ∞)`, then `(x, ξ) ↦ Φ ‖ξ‖` is continuous on `TM`. -/
theorem continuous_comp_fiberNorm
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ici 0)) :
    Continuous (fun v : TangentBundle I M ↦ Φ ‖v.snd‖) :=
  hΦ.comp_continuous continuous_fiberNorm fun v ↦ norm_nonneg v.snd

/-- If `Φ : ℝ → ℝ` is `C^n` on `(0, ∞)`, then `(x, ξ) ↦ Φ ‖ξ‖` is `C^n` on `TM \ 0_M`. -/
theorem contMDiffOn_comp_fiberNorm {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ n Φ (Ioi 0)) :
    ContMDiffOn I.tangent 𝓘(ℝ) n (fun v : TangentBundle I M ↦ Φ ‖v.snd‖)
      (slitTangentBundle I M) := fun v hv ↦
  (hΦ.contDiffAt (isOpen_Ioi.mem_nhds
    (norm_pos_iff.mpr (mem_slitTangentBundle_iff.mp hv)))).comp_contMDiffWithinAt
    (f := fun q : TangentBundle I M ↦ ‖q.snd‖) (contMDiffOn_fiberNorm (n := n) v hv)

end FiberNorm

/-! ### 2. Vertical and horizontal lifts on the tangent bundle -/

section VerticalLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **canonical vertical lift** `T_x M →L[ℝ] T_{(x, ξ)} TM` sending `Y ∈ T_x M` to the initial
velocity `(0, Y)` of the fibre line `t ↦ (x, ξ + t • Y)` at `t = 0`. -/
def verticalLift (x : M) (ξ : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I.tangent (TotalSpace.mk' E x ξ) :=
  (0 : TangentSpace I x →L[ℝ] E).prod (tangentSpaceCastModel I x).toContinuousLinearMap

theorem verticalLift_def (x : M) (ξ : TangentSpace I x) :
    verticalLift I x ξ =
      (0 : TangentSpace I x →L[ℝ] E).prod (tangentSpaceCastModel I x).toContinuousLinearMap := by
  rw [verticalLift]

@[simp, grind =]
theorem verticalLift_apply (x : M) (ξ Y : TangentSpace I x) :
    verticalLift I x ξ Y = ((0 : E), tangentSpaceCastModel I x Y) := by
  rw [verticalLift_def]; rfl

variable {I}

/-- The affine fibre curve `t ↦ TotalSpace.mk' E x (ξ + t • Y)` has manifold derivative
`verticalLift I x ξ Y` at `t = 0`. -/
theorem hasMFDerivAt_verticalCurve (x : M) (ξ Y : TangentSpace I x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E x (ξ + t • Y)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I x ξ Y)) := by
  have hd := hasMFDerivAt_totalSpaceMk_add_smul (IB := I) (F := E) (V := TangentSpace I) x ξ Y
  rw [continuousLinearMapAt_trivializationAt_self] at hd
  rwa [verticalLift_apply]

end VerticalLift

/-! ### 3. Horizontal lift and Sasaki horizontal and vertical gradients -/

section LiftsAndGradients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Sasaki (Levi-Civita) horizontal lift** `T_x M →L[ℝ] T_{(x, ξ)} TM` at `(x, ξ)`, sending
`X ∈ T_x M` to `(X, -Γ_x(ξ, X))` in the canonical tangent-bundle chart centred at `(x, ξ)`. -/
def horizontalLift (x : M) (ξ : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I.tangent (TotalSpace.mk' E x ξ) :=
  (tangentSpaceCastModel I x).toContinuousLinearMap.prod
    (-(christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
        (tangentSpaceCastModel I x ξ)).comp
      (tangentSpaceCastModel I x).toContinuousLinearMap)

theorem horizontalLift_def (x : M) (ξ : TangentSpace I x) :
    horizontalLift I x ξ =
      (tangentSpaceCastModel I x).toContinuousLinearMap.prod
        (-(christoffelMap (finBasis ℝ E)
            ((leviCivitaConnection I M).isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
            (tangentSpaceCastModel I x ξ)).comp
          (tangentSpaceCastModel I x).toContinuousLinearMap) := by
  rw [horizontalLift]

@[simp, grind =]
theorem horizontalLift_apply (x : M) (ξ X : TangentSpace I x) :
    horizontalLift I x ξ X =
      (tangentSpaceCastModel I x X,
        -christoffelMap (finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
          (tangentSpaceCastModel I x ξ) (tangentSpaceCastModel I x X)) := by
  rw [horizontalLift_def]; rfl

theorem horizontalLift_zero_left (x : M) (X : TangentSpace I x) :
    horizontalLift I x 0 X = (tangentSpaceCastModel I x X, (0 : E)) := by
  rw [horizontalLift_apply]; simp only [map_zero, zero_apply, neg_zero]; rfl

/-- Evaluating the horizontal lift along the diagonal `X = ξ` recovers the geodesic spray. -/
theorem horizontalLift_self_eq_geodesicSpray (x : M) (ξ : TangentSpace I x) :
    horizontalLift I x ξ ξ = geodesicSpray I M (TotalSpace.mk' E x ξ) := by
  rw [horizontalLift_apply, geodesicSpray_apply (I := I) (M := M)]; rfl

/-- **Velocity decomposition of a lifted section along a curve.** For a curve `γ : ℝ → M` with
`γ 0 = x` and `curveVelocity I γ 0 = X` and a differentiable section `V` along `γ` at `0` with
`V 0 = ξ`, the lifted curve `t ↦ TotalSpace.mk' E (γ t) (V t)` has velocity at `t = 0` equal to
`horizontalLift I x ξ X + verticalLift I x ξ (alongCurve (leviCivitaConnection I M) γ V 0)`. -/
theorem hasMFDerivAt_totalSpace_sectionAlongCurve
    {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)} {x : M} {ξ X : TangentSpace I x}
    (hγ0 : γ 0 = x) (hV0 : V 0 = ξ)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0)
    (hγ' : curveVelocity I γ 0 = X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (horizontalLift I x ξ X +
          verticalLift I x ξ
            (tangentSpaceCast I (γ 0) x (alongCurve (leviCivitaConnection I M) γ V 0)))) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (Bundle.mdifferentiableAt_proj (fun y : M ↦ TangentSpace I y)).comp 0 hV
  have hbase_deriv : HasDerivAt (extChartAt I (γ 0) ∘ γ) (tangentSpaceCastModel I x X) 0 :=
    (hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hγ)).congr_deriv
      (by rw [hγ']; rfl)
  have hsec_diff : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ 0)) 0 :=
    differentiableAt_sectionCoord γ V hV
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))
  have hev : sectionCoord ℝ (F := E) γ V (γ 0) =ᶠ[𝓝 0]
      fun r : ℝ ↦ (trivializationAt E (TangentSpace I) (γ 0)
        (TotalSpace.mk' E (γ r) (V r))).2 := by
    have hmem : ∀ᶠ r : ℝ in 𝓝 0, γ r ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
      hγ.continuousAt.preimage_mem_nhds
        ((trivializationAt E (TangentSpace I) (γ 0)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
    filter_upwards [hmem] with r hr
    rw [sectionCoord_apply]
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hr (V r)
  have hfib_deriv : HasDerivAt (fun r : ℝ ↦ (trivializationAt E (TangentSpace I) (γ 0)
      (TotalSpace.mk' E (γ r) (V r))).2) (deriv (sectionCoord ℝ (F := E) γ V (γ 0)) 0) 0 :=
    hsec_diff.hasDerivAt.congr_of_eventuallyEq hev.symm
  have halong := continuousLinearMapAt_alongCurveWithin (leviCivitaConnection I M)
    (γ := γ) (s := univ) (t := 0) rfl V
  rw [alongCurveWithin_univ, derivWithin_univ, derivWithin_univ, hbase_deriv.deriv] at halong
  have hsum : horizontalLift I x ξ X +
      verticalLift I x ξ
        (tangentSpaceCast I (γ 0) x (alongCurve (leviCivitaConnection I M) γ V 0)) =
      (tangentSpaceCastModel I x X, deriv (sectionCoord ℝ (F := E) γ V (γ 0)) 0) := by
    subst hγ0
    have hcast : tangentSpaceCastModel I (γ 0)
        (tangentSpaceCast I (γ 0) (γ 0) (alongCurve (leviCivitaConnection I M) γ V 0)) =
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
          (alongCurve (leviCivitaConnection I M) γ V 0) := by
      rw [continuousLinearMapAt_trivializationAt_self]; rfl
    have hV0' : (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) (V 0) =
        tangentSpaceCastModel I (γ 0) ξ := by
      rw [continuousLinearMapAt_trivializationAt_self, hV0]; rfl
    apply (tangentSpaceCastModel I.tangent (TotalSpace.mk' E (γ 0) ξ)).injective
    rw [map_add, horizontalLift_apply, verticalLift_apply, hcast, halong, hV0']
    exact Prod.ext (add_zero _) (by rw [Prod.snd_add]; change -_ + (_ + _) = _; abel)
  rw [hsum, hasMFDerivAt_totalSpace_curve_iff]
  exact ⟨hV.continuousAt, hbase_deriv, hfib_deriv⟩

/-- **Curve / parallel-transport characterization of `horizontalLift`.** -/
theorem hasMFDerivAt_horizontalLift_of_alongCurve_eq_zero
    {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)} {x : M} {ξ X : TangentSpace I x}
    (hγ0 : γ 0 = x) (hV0 : V 0 = ξ)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0)
    (hγ' : curveVelocity I γ 0 = X)
    (hpar : alongCurve (leviCivitaConnection I M) γ V 0 = 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (horizontalLift I x ξ X)) := by
  have hd := hasMFDerivAt_totalSpace_sectionAlongCurve hγ0 hV0 hV hγ'
  rwa [hpar, map_zero, map_zero, add_zero] at hd

/-- **Radial geodesic parallel-transport lift** along `γ(t) = riemannianExp I M x (t • X)`. -/
theorem hasMFDerivAt_radialParallel_lift [I.Boundaryless] [T2Space M]
    {x : M} {U : Set (TangentSpace I x)} (hN : IsNormalDomain I M x U)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (ξ X : TangentSpace I x)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • X ∈ U) (h0 : (0 : ℝ) ∈ Icc l r) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent
      (fun t : ℝ ↦ TotalSpace.mk' E (riemannianExp I M x (t • X))
        (hN.radialParallelLinearMap b X hlr hseg t ξ)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (horizontalLift I x ξ X)) := by
  refine hasMFDerivAt_horizontalLift_of_alongCurve_eq_zero
    (by simp) (hN.radialParallelLinearMap_apply_zero b X hlr hseg ξ)
    ((hN.contMDiffAt_radialParallelLinearMap_apply b X hlr hseg ξ (hseg 0 h0)).mdifferentiableAt
      (by simp))
    (curveVelocity_riemannianExp_smul_zero x X) ?_
  rw [show (fun t : ℝ ↦ hN.radialParallelLinearMap b X hlr hseg t ξ) =
      fun t : ℝ ↦ b.normalFrameExpansion (U := U) (riemannianExp I M x (t • X))
        (hN.radialParallelCoefficients b X hlr hseg t ξ) from
      funext fun t ↦ hN.radialParallelLinearMap_apply b X hlr hseg t ξ]
  exact hN.alongCurve_radialParallel_eq_zero b X hlr hseg ξ h0

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private def riemannianTangentToModel (x : M) : TangentSpace I x →L[ℝ] E :=
  (tangentSpaceCastModel I x).toContinuousLinearMap

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
variable (I) in
/-- The **Sasaki vertical gradient** `∇^v f(x, ξ) ∈ T_x M` of `f : TangentBundle I M → ℝ` at
`(x, ξ)`, defined as the fibrewise Riesz dual of the Fréchet derivative of `η ↦ f(x, η)` at `ξ`. -/
def verticalGradient (f : TangentBundle I M → ℝ) (x : M) (ξ : TangentSpace I x) :
    TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    (fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem verticalGradient_def (f : TangentBundle I M → ℝ) (x : M) (ξ : TangentSpace I x) :
    verticalGradient I f x ξ =
      Riemannian.Tensor.rieszDual (I := I) x
        (fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ) := by
  rw [verticalGradient]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp, grind =]
theorem inner_verticalGradient_eq_fderiv (f : TangentBundle I M → ℝ) (x : M)
    (ξ Y : TangentSpace I x) :
    inner ℝ (verticalGradient I f x ξ) Y =
      fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ Y := by
  rw [verticalGradient_def, Riemannian.Tensor.inner_rieszDual]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem inner_verticalGradient_right_eq_fderiv (f : TangentBundle I M → ℝ) (x : M)
    (ξ Y : TangentSpace I x) :
    inner ℝ Y (verticalGradient I f x ξ) =
      fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ Y := by
  rw [real_inner_comm, inner_verticalGradient_eq_fderiv]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem eq_verticalGradient_iff {f : TangentBundle I M → ℝ} {x : M} {ξ w : TangentSpace I x} :
    w = verticalGradient I f x ξ ↔
      ∀ Y : TangentSpace I x, inner ℝ w Y =
        fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ Y := by
  rw [verticalGradient_def]; exact Riemannian.Tensor.eq_rieszDual_iff_inner_eq

variable (I) in
/-- The **Sasaki horizontal gradient** `∇^h f(x, ξ) ∈ T_x M` of `f : TangentBundle I M → ℝ` at
`(x, ξ)`, defined as the fibrewise Riesz dual of `X ↦ df_{(x, ξ)}(X^h)`. -/
def horizontalGradient (f : TangentBundle I M → ℝ) (x : M) (ξ : TangentSpace I x) :
    TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    ((mvfderiv I.tangent f (TotalSpace.mk' E x ξ)).comp (horizontalLift I x ξ))

theorem horizontalGradient_def (f : TangentBundle I M → ℝ) (x : M) (ξ : TangentSpace I x) :
    horizontalGradient I f x ξ =
      Riemannian.Tensor.rieszDual (I := I) x
        ((mvfderiv I.tangent f (TotalSpace.mk' E x ξ)).comp (horizontalLift I x ξ)) := by
  rw [horizontalGradient]

@[simp, grind =]
theorem inner_horizontalGradient_eq_mvfderiv (f : TangentBundle I M → ℝ) (x : M)
    (ξ X : TangentSpace I x) :
    inner ℝ (horizontalGradient I f x ξ) X =
      mvfderiv I.tangent f (TotalSpace.mk' E x ξ) (horizontalLift I x ξ X) := by
  rw [horizontalGradient_def, Riemannian.Tensor.inner_rieszDual]; rfl

theorem inner_horizontalGradient_right_eq_mvfderiv (f : TangentBundle I M → ℝ) (x : M)
    (ξ X : TangentSpace I x) :
    inner ℝ X (horizontalGradient I f x ξ) =
      mvfderiv I.tangent f (TotalSpace.mk' E x ξ) (horizontalLift I x ξ X) := by
  rw [real_inner_comm, inner_horizontalGradient_eq_mvfderiv]

theorem eq_horizontalGradient_iff {f : TangentBundle I M → ℝ} {x : M} {ξ w : TangentSpace I x} :
    w = horizontalGradient I f x ξ ↔
      ∀ X : TangentSpace I x, inner ℝ w X =
        mvfderiv I.tangent f (TotalSpace.mk' E x ξ) (horizontalLift I x ξ X) := by
  rw [horizontalGradient_def]; exact Riemannian.Tensor.eq_rieszDual_iff_inner_eq

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem hasFDerivAt_fiberRestriction_aux {f : TangentBundle I M → ℝ}
    {x : M} {ξ : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) :
    ∃ L : TangentSpace I x →L[ℝ] ℝ,
      HasFDerivAt (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) L ξ ∧
      ∀ Y : TangentSpace I x,
        L Y = mvfderiv I.tangent f (TotalSpace.mk' E x ξ) (verticalLift I x ξ Y) := by
  let z₀ : TangentBundle I M := TotalSpace.mk' E x ξ
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let cast : TangentSpace I x →L[ℝ] E := (tangentSpaceCastModel I x).toContinuousLinearMap
  have hmk_coord : ∀ η : TangentSpace I x, extChartAt I.tangent z₀ (TotalSpace.mk' E x η) =
      (extChartAt I x x, cast η) := fun η ↦ by
    rw [FiberBundle.extChartAt]
    simp only [PartialEquiv.refl_coe, id_eq, PartialEquiv.trans_apply, PartialEquiv.prod_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
    rw [show z₀.proj = x from rfl, Trivialization.coe_fst _ (e.mem_source.2 hx),
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx,
      continuousLinearMapAt_trivializationAt_self]
    rfl
  have hmk_src : ∀ η : TangentSpace I x, TotalSpace.mk' E x η ∈ (extChartAt I.tangent z₀).source :=
    fun _ ↦ by
      rw [FiberBundle.extChartAt]
      simp only [PartialEquiv.trans_source, OpenPartialHomeomorph.coe_toPartialEquiv,
        Trivialization.coe_coe, mem_inter_iff, mem_preimage]
      rw [show z₀.proj = x from rfl]
      refine ⟨e.mem_source.2 hx, ?_⟩
      change e ⟨x, _⟩ ∈ (extChartAt I x).source ×ˢ univ
      rw [mem_prod, Trivialization.coe_fst _ (e.mem_source.2 hx)]
      exact ⟨mem_extChartAt_source x, trivial⟩
  let ι_clm : TangentSpace I x →L[ℝ] E × E := (0 : TangentSpace I x →L[ℝ] E).prod cast
  have hι : HasFDerivAt (fun η : TangentSpace I x ↦ (extChartAt I x x, cast η)) ι_clm ξ :=
    (hasFDerivAt_const (extChartAt I x x) ξ).prodMk cast.hasFDerivAt
  have hmaps : MapsTo (fun η : TangentSpace I x ↦ (extChartAt I x x, cast η))
      univ (range I.tangent) := fun η _ ↦ by
    dsimp only; rw [← hmk_coord η]
    exact extChartAt_target_subset_range z₀ ((extChartAt I.tangent z₀).map_source (hmk_src η))
  have hchart := hf.hasMFDerivAt.2
  rw [hmk_coord ξ] at hchart
  have hcomp_w := hchart.comp ξ hι.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at hcomp_w
  refine ⟨_, hcomp_w.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ ?_), fun Y ↦ ?_⟩
  · change f (TotalSpace.mk' E x η) =
      writtenInExtChartAt I.tangent 𝓘(ℝ) z₀ f (extChartAt I x x, cast η)
    rw [← hmk_coord η, writtenInExtChartAt, extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_coe, id_eq, Function.comp_apply]
    rw [(extChartAt I.tangent z₀).left_inv (hmk_src η)]
  · rw [ContinuousLinearMap.comp_apply, verticalLift_apply]; rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pairing `verticalGradient I f x ξ` with `Y` evaluates `df_{(x, ξ)}` on `verticalLift I x ξ Y`
whenever `f` is manifold-differentiable at `(x, ξ)`. -/
theorem inner_verticalGradient_eq_mvfderiv {f : TangentBundle I M → ℝ}
    {x : M} {ξ : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) (Y : TangentSpace I x) :
    inner ℝ (verticalGradient I f x ξ) Y =
      mvfderiv I.tangent f (TotalSpace.mk' E x ξ) (verticalLift I x ξ Y) := by
  obtain ⟨L, hL, hLY⟩ := hasFDerivAt_fiberRestriction_aux hf
  rw [inner_verticalGradient_eq_fderiv, hL.fderiv, hLY]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Fibre-line directional-derivative formula for `verticalGradient`** (under fibrewise
differentiability). -/
theorem hasDerivAt_verticalCurve_of_differentiableAt {f : TangentBundle I M → ℝ}
    {x : M} {ξ : TangentSpace I x}
    (hf : DifferentiableAt ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ)
    (Y : TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' E x (ξ + t • Y)))
      (inner ℝ (verticalGradient I f x ξ) Y) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • Y) Y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add ξ
  have hf0 : HasFDerivAt (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η))
      (fderiv ℝ (fun η : TangentSpace I x ↦ f (TotalSpace.mk' E x η)) ξ) (ξ + (0 : ℝ) • Y) := by
    simpa using hf.hasFDerivAt
  rw [inner_verticalGradient_eq_fderiv]
  exact hf0.comp_hasDerivAt 0 hline

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Fibre-line `HasDerivAt` characterization of `verticalGradient`** when `f` is
manifold-differentiable at `(x, ξ)`. -/
theorem hasDerivAt_verticalCurve_inner_verticalGradient {f : TangentBundle I M → ℝ}
    {x : M} {ξ : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) (Y : TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' E x (ξ + t • Y)))
      (inner ℝ (verticalGradient I f x ξ) Y) 0 := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_fiberRestriction_aux hf
  exact hasDerivAt_verticalCurve_of_differentiableAt hL.differentiableAt Y

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Characteristic identity for `verticalGradient`:**
`⟪∇^v f(x, ξ), Y⟫ = (d/dt)|_{t=0} f(x, ξ + t • Y)`. -/
theorem inner_verticalGradient {f : TangentBundle I M → ℝ} {x : M} {ξ : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) (Y : TangentSpace I x) :
    inner ℝ (verticalGradient I f x ξ) Y =
      deriv (fun t : ℝ ↦ f (TotalSpace.mk' E x (ξ + t • Y))) 0 :=
  (hasDerivAt_verticalCurve_inner_verticalGradient hf Y).deriv.symm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_tangent_congr_pt (f : TangentBundle I M → ℝ)
    {z₁ z₂ : TangentBundle I M} (hz : z₁ = z₂) (w : E × E) :
    mvfderiv I.tangent f z₁ w = mvfderiv I.tangent f z₂ w := by
  subst hz; rfl

/-- **Parallel-curve `HasDerivAt` characterization of `horizontalGradient`.** -/
theorem hasDerivAt_parallelCurve_inner_horizontalGradient
    {f : TangentBundle I M → ℝ} {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)}
    {x : M} {ξ X : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ))
    (hγ0 : γ 0 = x) (hV0 : V 0 = ξ)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0)
    (hγ' : curveVelocity I γ 0 = X)
    (hpar : alongCurve (leviCivitaConnection I M) γ V 0 = 0) :
    HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' E (γ t) (V t)))
      (inner ℝ (horizontalGradient I f x ξ) X) 0 := by
  have hlift := hasMFDerivAt_horizontalLift_of_alongCurve_eq_zero hγ0 hV0 hV hγ' hpar
  have hpt : TotalSpace.mk' E (γ 0) (V 0) = TotalSpace.mk' E x ξ := by subst hγ0; simp [hV0]
  have hd := hasDerivAt_comp_curve (g := f) (by rwa [hpt]) hlift
  exact hd.congr_deriv <| (mvfderiv_tangent_congr_pt f hpt (horizontalLift I x ξ X)).trans
    (inner_horizontalGradient_eq_mvfderiv f x ξ X).symm

/-- **Parallel-curve `deriv` characterization of `horizontalGradient`:**
`⟪∇^h f(x, ξ), X⟫ = (d/dt)|_{t=0} f(γ(t), V(t))`. -/
theorem inner_horizontalGradient_eq_deriv_parallelCurve
    {f : TangentBundle I M → ℝ} {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)}
    {x : M} {ξ X : TangentSpace I x}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ))
    (hγ0 : γ 0 = x) (hV0 : V 0 = ξ)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (V t)) 0)
    (hγ' : curveVelocity I γ 0 = X)
    (hpar : alongCurve (leviCivitaConnection I M) γ V 0 = 0) :
    inner ℝ (horizontalGradient I f x ξ) X =
      deriv (fun t : ℝ ↦ f (TotalSpace.mk' E (γ t) (V t))) 0 :=
  (hasDerivAt_parallelCurve_inner_horizontalGradient hf hγ0 hV0 hV hγ' hpar).deriv.symm

/-- **Radial geodesic parallel-transport `HasDerivAt` formula for `horizontalGradient`.** -/
theorem hasDerivAt_radialParallel_inner_horizontalGradient [I.Boundaryless] [T2Space M]
    {f : TangentBundle I M → ℝ} {x : M} {U : Set (TangentSpace I x)}
    (hN : IsNormalDomain I M x U)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {ξ : TangentSpace I x} (X : TangentSpace I x)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • X ∈ U) (h0 : (0 : ℝ) ∈ Icc l r)
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) :
    HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' E (riemannianExp I M x (t • X))
        (hN.radialParallelLinearMap b X hlr hseg t ξ)))
      (inner ℝ (horizontalGradient I f x ξ) X) 0 := by
  have hlift := hasMFDerivAt_radialParallel_lift hN b ξ X hlr hseg h0
  have hpt : TotalSpace.mk' E (riemannianExp I M x ((0 : ℝ) • X))
      (hN.radialParallelLinearMap b X hlr hseg 0 ξ) = TotalSpace.mk' E x ξ := by
    have h1 : riemannianExp I M x ((0 : ℝ) • X) = x := by simp
    have h2 : hN.radialParallelLinearMap b X hlr hseg 0 ξ = ξ :=
      hN.radialParallelLinearMap_apply_zero b X hlr hseg ξ
    exact TotalSpace.ext h1 (by rw [h2]; exact (TauCeti.heq_tangentSpaceCast h1.symm ξ).symm)
  have hd := hasDerivAt_comp_curve (g := f) (by rwa [hpt]) hlift
  exact hd.congr_deriv <| (mvfderiv_tangent_congr_pt f hpt (horizontalLift I x ξ X)).trans
    (inner_horizontalGradient_eq_mvfderiv f x ξ X).symm

/-- **Radial geodesic parallel-transport `deriv` formula for `horizontalGradient`:**
`⟪∇^h f(x, ξ), X⟫ = (d/dt)|_{t=0} f(exp_x(t X), P_{0,t} ξ)`. -/
theorem inner_horizontalGradient_eq_deriv_radialParallel [I.Boundaryless] [T2Space M]
    {f : TangentBundle I M → ℝ} {x : M} {U : Set (TangentSpace I x)}
    (hN : IsNormalDomain I M x U)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {ξ : TangentSpace I x} (X : TangentSpace I x)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • X ∈ U) (h0 : (0 : ℝ) ∈ Icc l r)
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) :
    inner ℝ (horizontalGradient I f x ξ) X =
      deriv (fun t : ℝ ↦ f (TotalSpace.mk' E (riemannianExp I M x (t • X))
        (hN.radialParallelLinearMap b X hlr hseg t ξ))) 0 :=
  (hasDerivAt_radialParallel_inner_horizontalGradient hN b X hlr hseg h0 hf).deriv.symm

/-- **Intrinsic existence of a smooth norm-preserving parallel lift** realizing
`horizontalGradient` along `γ(t) = exp_x(t • X)`. -/
theorem exists_parallelCurve_hasDerivAt_inner_horizontalGradient [I.Boundaryless] [T2Space M]
    (x : M) (ξ X : TangentSpace I x) :
    ∃ ε > 0, ∃ V : ∀ t : ℝ, TangentSpace I (riemannianExp I M x (t • X)),
      V 0 = ξ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t : ℝ ↦ TotalSpace.mk' E (riemannianExp I M x (t • X)) (V t)) (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε,
        alongCurve (leviCivitaConnection I M) (fun s : ℝ ↦ riemannianExp I M x (s • X)) V t = 0) ∧
      (∀ t ∈ Ioo (-ε) ε, ‖V t‖ = ‖ξ‖) ∧
      (∀ f : TangentBundle I M → ℝ,
        MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x ξ) →
        HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' E (riemannianExp I M x (t • X)) (V t)))
          (inner ℝ (horizontalGradient I f x ξ) X) 0) := by
  obtain ⟨R, hR, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
  have hmem0 : (0 : ℝ) • X ∈ Metric.ball (0 : TangentSpace I x) R := by simp [hR]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)) 0 hmem0
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hneg : -ε < ε := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hseg : ∀ t ∈ Icc (-ε) ε, t • X ∈ Metric.ball (0 : TangentSpace I x) R := fun t ht ↦ by
    apply hball; rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by dsimp only [ε] at ht; linarith [ht.1], by dsimp only [ε] at ht; linarith [ht.2]⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine ⟨ε, hε, fun t ↦ hN.radialParallelLinearMap b X hneg.le hseg t ξ,
    hN.radialParallelLinearMap_apply_zero b X hneg.le hseg ξ, ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦ (hN.contMDiffAt_radialParallelLinearMap_apply b X hneg.le hseg ξ
      (hseg t (Ioo_subset_Icc_self ht))).contMDiffWithinAt
  · intro t ht
    rw [show (fun s : ℝ ↦ hN.radialParallelLinearMap b X hneg.le hseg s ξ) =
        fun s : ℝ ↦ b.normalFrameExpansion (U := Metric.ball 0 R) (riemannianExp I M x (s • X))
          (hN.radialParallelCoefficients b X hneg.le hseg s ξ) from
        funext fun s ↦ hN.radialParallelLinearMap_apply b X hneg.le hseg s ξ]
    exact hN.alongCurve_radialParallel_eq_zero b X hneg.le hseg ξ (Ioo_subset_Icc_self ht)
  · intro t ht; dsimp only
    rw [← hN.radialParallelIsometry_apply b X hneg hseg h0 (Ioo_subset_Icc_self ht) ξ]
    exact (hN.radialParallelIsometry b X hneg hseg h0 (Ioo_subset_Icc_self ht)).norm_map ξ
  · exact fun _ hf ↦ hasDerivAt_radialParallel_inner_horizontalGradient hN b X hneg.le hseg h0 hf

end LiftsAndGradients

/-! ### 4. The Sasaki chain rule for vector fields and gradients -/

section SasakiChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Sasaki differential splitting of a vector field:** for `Y` differentiable at `x`,
`(ds_Y)_x(X) = horizontalLift I x (Y x) X + verticalLift I x (Y x) (∇_X Y(x))`. -/
theorem mfderiv_section_eq_horizontalLift_add_verticalLift
    {Y : (y : M) → TangentSpace I y} {x : M}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (Y y)) x)
    (X : TangentSpace I x) :
    mfderiv I I.tangent (fun y ↦ TotalSpace.mk' E y (Y y)) x X =
      horizontalLift I x (Y x) X +
        verticalLift I x (Y x) (leviCivitaConnection I M Y x X) := by
  obtain ⟨γ, hγ0, hγ_smooth, hγ'⟩ :=
    exists_contMDiffAt_curveVelocity_eq (I := I) (n := ∞) x
      (BoundarylessManifold.isInteriorPoint) X (0 : ℝ)
  subst hγ0
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ_smooth.mdifferentiableAt (by simp)
  have hd₁ := hasMFDerivAt_totalSpace_sectionAlongCurve
    (V := fun t ↦ Y (γ t)) rfl rfl (hY.comp 0 hγ) hγ'
  have hpull : alongCurve (leviCivitaConnection I M) γ (fun t ↦ Y (γ t)) 0 =
      leviCivitaConnection I M Y (γ 0) (curveVelocity I γ 0) :=
    alongCurve_pullback (leviCivitaConnection I M) γ Y (hasMFDerivAt_curveVelocity hγ) hY
  have h1 := (curveVelocityWithin_map (f := fun y ↦ TotalSpace.mk' E y (Y y)) hY
    uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt).symm
  have h2 := curveVelocityWithin_eq_of_hasMFDerivWithinAt hd₁.hasMFDerivWithinAt
    uniqueDiffWithinAt_univ
  rw [curveVelocityWithin_univ, Function.comp_def, h2, hpull, hγ'] at h1
  exact h1

/-- `HasMFDerivAt` form of the Sasaki differential splitting of a vector field `Y` at `x`. -/
theorem hasMFDerivAt_section_eq_horizontalLift_add_verticalLift
    {Y : (y : M) → TangentSpace I y} {x : M}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (Y y)) x) :
    HasMFDerivAt I I.tangent (fun y ↦ TotalSpace.mk' E y (Y y)) x
      (horizontalLift I x (Y x) +
        (verticalLift I x (Y x)).comp (leviCivitaConnection I M Y x)) :=
  hY.hasMFDerivAt.congr_mfderiv <| ContinuousLinearMap.ext fun X ↦ by
    rw [add_apply, ContinuousLinearMap.comp_apply]
    exact mfderiv_section_eq_horizontalLift_add_verticalLift hY X

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an open subset `U ⊆ M`, the nonvanishing locus `{y ∈ U | Y y ≠ 0}` of a continuous vector
field `Y` on `U` is open in `M`. -/
theorem isOpen_nonvanishingLocus {U : Set M} (hU : IsOpen U)
    {Y : (y : M) → TangentSpace I y}
    (hY : ContinuousOn (fun y ↦ TotalSpace.mk' E y (Y y)) U) :
    IsOpen {y ∈ U | Y y ≠ 0} := by
  rw [show {y ∈ U | Y y ≠ 0} =
    U ∩ (fun y ↦ TotalSpace.mk' E y (Y y)) ⁻¹' slitTangentBundle I M by ext y; simp]
  exact hY.isOpen_inter_preimage hU isOpen_slitTangentBundle

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Regularity part of the Sasaki chain rule:** if `f ∈ C¹(TM \ 0_M)` and `Y` is a `C¹` vector
field on `U ⊆ M`, then `y ↦ f(y, Y(y))` is `C¹` on `{y ∈ U | Y y ≠ 0}`. -/
theorem contMDiffOn_comp_section_slitTangent {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (Y y))) {y ∈ U | Y y ≠ 0} :=
  hf.comp (hY.mono fun _ hy ↦ hy.1) fun _ hy ↦ mk_mem_slitTangentBundle_iff.mpr hy.2

/-- **Pointwise Sasaki chain rule along a vector field.** -/
theorem mvfderiv_comp_section_of_mdifferentiableAt {f : TangentBundle I M → ℝ}
    {Y : (y : M) → TangentSpace I y} {x : M}
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) f (TotalSpace.mk' E x (Y x)))
    (hY : MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (Y y)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (Y y))) x X =
      inner ℝ (horizontalGradient I f x (Y x)) X +
        inner ℝ (verticalGradient I f x (Y x)) (leviCivitaConnection I M Y x X) := by
  have hm : mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (Y y))) x =
      (mvfderiv I.tangent f (TotalSpace.mk' E x (Y x))).comp
        (horizontalLift I x (Y x) +
          (verticalLift I x (Y x)).comp (leviCivitaConnection I M Y x)) :=
    (hf.hasMFDerivAt.comp x (hasMFDerivAt_section_eq_horizontalLift_add_verticalLift hY)).mfderiv
  rw [hm, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply, map_add,
    inner_horizontalGradient_eq_mvfderiv, inner_verticalGradient_eq_mvfderiv hf]

/-- **Sasaki chain rule along a `C¹` vector field on an open set:** for `f ∈ C¹(TM \ 0_M)`,
`Y ∈ C¹(U)` on open `U ⊆ M`, `x ∈ U` with `Y x ≠ 0`, and `X : T_x M`,
`d[y ↦ f(y, Y y)]_x(X) = ⟪∇^h f(x, Y x), X⟫ + ⟪∇^v f(x, Y x), ∇_X Y(x)⟫`. -/
theorem mvfderiv_comp_section_eq_horizontalGradient_add_verticalGradient
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U)
    {x : M} (hx : x ∈ U) (hYx : Y x ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (Y y))) x X =
      inner ℝ (horizontalGradient I f x (Y x)) X +
        inner ℝ (verticalGradient I f x (Y x)) (leviCivitaConnection I M Y x X) :=
  mvfderiv_comp_section_of_mdifferentiableAt
    (mdifferentiableAt_of_contMDiffOn_slitTangentBundle hf hYx)
    (((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero) X

/-- **Gradient pairing form of the Sasaki chain rule** along a `C¹` vector field `Y`. -/
theorem inner_mgradient_comp_section
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U)
    {x : M} (hx : x ∈ U) (hYx : Y x ≠ 0) (X : TangentSpace I x) :
    inner ℝ (mgradient I (fun y ↦ f (TotalSpace.mk' E y (Y y))) x) X =
      inner ℝ (horizontalGradient I f x (Y x)) X +
        inner ℝ (verticalGradient I f x (Y x)) (leviCivitaConnection I M Y x X) := by
  rw [inner_mgradient,
    mvfderiv_comp_section_eq_horizontalGradient_add_verticalGradient hf hU hY hx hYx X]

omit [I.Boundaryless] in
private theorem contMDiffOn_mgradient_of_open {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (mgradient I u y)) U := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  intro y hy
  have huy : ContMDiffAt I 𝓘(ℝ) (1 + 1) u y := by
    simpa only [one_add_one_eq_two] using (hu y hy).contMDiffAt (hU.mem_nhds hy)
  exact (contMDiffAt_mgradient (I := I) (n := 1) huy).contMDiffWithinAt

omit [I.Boundaryless] in
/-- If `f ∈ C¹(TM \ 0_M)` and `u ∈ C²(U)` on open `U ⊆ M`, then `y ↦ f(y, ∇u(y))` is `C¹` on
`{y ∈ U | ∇u(y) ≠ 0}`. -/
theorem contMDiffOn_comp_mgradient_slitTangent
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y)))
      {y ∈ U | mgradient I u y ≠ 0} :=
  contMDiffOn_comp_section_slitTangent hf (contMDiffOn_mgradient_of_open hU hu)

/-- **Sasaki chain rule for `y ↦ f(y, ∇u(y))` (covariant-derivative form).** -/
theorem mvfderiv_comp_mgradient_eq_horizontalGradient_add_verticalGradient
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) (hux : mgradient I u x ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x X =
      inner ℝ (horizontalGradient I f x (mgradient I u x)) X +
        inner ℝ (verticalGradient I f x (mgradient I u x))
          (leviCivitaConnection I M (mgradient I u) x X) :=
  mvfderiv_comp_section_eq_horizontalGradient_add_verticalGradient hf hU
    (contMDiffOn_mgradient_of_open hU hu) hx hux X

/-- **Sasaki chain rule for `y ↦ f(y, ∇u(y))` (Hessian form):**
`d[y ↦ f(y, ∇u y)]_x(X) = ⟪∇^h f(x, ∇u x), X⟫ + hessian I u x X (∇^v f(x, ∇u x))`. -/
theorem mvfderiv_comp_mgradient_eq_horizontalGradient_add_hessian
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) (hux : mgradient I u x ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x X =
      inner ℝ (horizontalGradient I f x (mgradient I u x)) X +
        hessian I u x X (verticalGradient I f x (mgradient I u x)) := by
  rw [mvfderiv_comp_mgradient_eq_horizontalGradient_add_verticalGradient hf hU hu hx hux X,
    ← ModelWithCorners.hessianForm_apply, ModelWithCorners.hessianForm_def,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm (leviCivitaConnection I M (mgradient I u) x X)]

/-- **Explicit Riemannian gradient of `y ↦ f(y, ∇u(y))`:**
`∇[y ↦ f(y, ∇u y)](x) = ∇^h f(x, ∇u x) + ∇_{∇^v f(x, ∇u x)} ∇u(x)`. -/
theorem mgradient_comp_mgradient_eq
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) (hux : mgradient I u x ≠ 0) :
    mgradient I (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x =
      horizontalGradient I f x (mgradient I u x) +
        leviCivitaConnection I M (mgradient I u) x
          (verticalGradient I f x (mgradient I u x)) := by
  have hux_smooth : ContMDiffAt I 𝓘(ℝ) 2 u x := (hu x hx).contMDiffAt (hU.mem_nhds hx)
  symm; rw [eq_mgradient_iff]; intro X
  rw [mvfderiv_comp_mgradient_eq_horizontalGradient_add_hessian hf hU hu hx hux X,
    hessian_symm x hux_smooth X (verticalGradient I f x (mgradient I u x)),
    ← ModelWithCorners.hessianForm_apply, ModelWithCorners.hessianForm_def,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left]

end SasakiChainRule

/-! ### 5. Base-only functions, fibre-norm radial functions, and prescribed-modulus rigidity -/

section SpecialFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A base-only function `v ↦ H v.proj` has identically zero vertical gradient. -/
@[simp]
theorem verticalGradient_comp_proj (H : M → ℝ) (x : M) (ξ : TangentSpace I x) :
    verticalGradient I (fun v : TangentBundle I M ↦ H v.proj) x ξ = 0 := by
  have hconst : (fun η : TangentSpace I x ↦ H (TotalSpace.mk' E x η).proj) = fun _ ↦ H x := rfl
  rw [verticalGradient_def, hconst, fderiv_const_apply, LinearIsometryEquiv.map_zero]

/-- For a base-only function `v ↦ H v.proj` with `H` differentiable at `x`, the horizontal gradient
at `(x, ξ)` equals the Riemannian gradient `mgradient I H x`. -/
theorem horizontalGradient_comp_proj {H : M → ℝ} {x : M}
    (hH : MDifferentiableAt I 𝓘(ℝ) H x) (ξ : TangentSpace I x) :
    horizontalGradient I (fun v : TangentBundle I M ↦ H v.proj) x ξ = mgradient I H x := by
  apply ext_inner_right ℝ; intro X
  obtain ⟨_, _, _, _, _, _, _, hderiv⟩ :=
    exists_parallelCurve_hasDerivAt_inner_horizontalGradient (I := I) x ξ X
  have hd₁ := hderiv (fun v : TangentBundle I M ↦ H v.proj)
    (hH.comp (TotalSpace.mk' E x ξ) (Bundle.mdifferentiableAt_proj (fun y : M ↦ TangentSpace I y)))
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • X)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0 :=
    (contMDiffAt_riemannianExp (by simp : (0 : ℝ) • X ∈ expDomain I M x)).comp 0
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
  have hd₂ := hasDerivAt_comp_curve (g := H) (by rwa [hγ0])
    (hasMFDerivAt_curveVelocity (hγ_smooth.mdifferentiableAt (by simp)))
  have hval : mvfderiv I H (γ 0) (curveVelocity I γ 0) = inner ℝ (mgradient I H x) X := by
    rw [← inner_mgradient]
    have hcast : ∀ (q : M), q = x → ∀ w : TangentSpace I q, w = X →
        inner ℝ (mgradient I H q) w = inner ℝ (mgradient I H x) X := by
      intro q hq w hw; subst hq; rw [hw]
    exact hcast (γ 0) hγ0 (curveVelocity I γ 0) (curveVelocity_riemannianExp_smul_zero x X)
  exact hd₁.unique (hd₂.congr_deriv hval)

/-- `ContMDiff` specialization of `horizontalGradient_comp_proj`. -/
theorem horizontalGradient_comp_proj_of_contMDiff {H : M → ℝ}
    (hH : ContMDiff I 𝓘(ℝ) 1 H) (x : M) (ξ : TangentSpace I x) :
    horizontalGradient I (fun v : TangentBundle I M ↦ H v.proj) x ξ = mgradient I H x :=
  horizontalGradient_comp_proj (hH.contMDiffAt.mdifferentiableAt one_ne_zero) ξ

/-- **Vanishing horizontal gradient of fibre-norm radial functions:** if `ξ ≠ 0` and `Φ` is
differentiable at `‖ξ‖`, then `horizontalGradient I (fun v ↦ Φ ‖v.2‖) x ξ = 0`. -/
theorem horizontalGradient_comp_fiberNorm_eq_zero {Φ : ℝ → ℝ} {x : M} {ξ : TangentSpace I x}
    (hξ : ξ ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖ξ‖) :
    horizontalGradient I (fun v : TangentBundle I M ↦ Φ ‖v.snd‖) x ξ = 0 := by
  have hmem : TotalSpace.mk' E x ξ ∈ slitTangentBundle I M := mk_mem_slitTangentBundle_iff.mpr hξ
  have hnorm_mdiff : MDifferentiableAt I.tangent 𝓘(ℝ) (fun v : TangentBundle I M ↦ ‖v.snd‖)
      (TotalSpace.mk' E x ξ) :=
    ((contMDiffOn_fiberNorm (I := I) (n := 1) (TotalSpace.mk' E x ξ) hmem).contMDiffAt
      (isOpen_slitTangentBundle.mem_nhds hmem)).mdifferentiableAt one_ne_zero
  have hf_mdiff := hΦ.mdifferentiableAt.comp (TotalSpace.mk' E x ξ) hnorm_mdiff
  apply ext_inner_right ℝ; intro X; rw [inner_zero_left]
  obtain ⟨ε, hε, V, _, _, _, hVnorm, hderiv⟩ :=
    exists_parallelCurve_hasDerivAt_inner_horizontalGradient (I := I) x ξ X
  have hev : (fun t : ℝ ↦ Φ ‖V t‖) =ᶠ[𝓝 0] fun _ : ℝ ↦ Φ ‖ξ‖ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)]
      with t ht
    rw [hVnorm t ht]
  exact (hderiv (fun v : TangentBundle I M ↦ Φ ‖v.snd‖) hf_mdiff).unique
    ((hasDerivAt_const (0 : ℝ) (Φ ‖ξ‖)).congr_of_eventuallyEq hev)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem hasFDerivAt_tangentSpace_norm {x : M} {ξ : TangentSpace I x} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun η : TangentSpace I x ↦ ‖η‖) ((1 / ‖ξ‖) • innerSL ℝ ξ) ξ := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hcomp : HasFDerivAt (fun η : TangentSpace I x ↦ Real.sqrt (‖η‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)) ξ :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_hasFDerivAt ξ
      (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  rw [show (fun η : TangentSpace I x ↦ Real.sqrt (‖η‖ ^ 2)) = fun η ↦ ‖η‖ from
    funext fun η ↦ Real.sqrt_sq (norm_nonneg η), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Y ↦ ?_)
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hpos.ne']

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Vertical gradient of a fibre-norm radial function:** if `ξ ≠ 0` and `Φ` is differentiable at
`‖ξ‖`, then `∇^v [Φ(‖·‖)](x, ξ) = (Φ'(‖ξ‖) / ‖ξ‖) • ξ`. -/
theorem verticalGradient_comp_fiberNorm {Φ : ℝ → ℝ} {x : M} {ξ : TangentSpace I x}
    (hξ : ξ ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖ξ‖) :
    verticalGradient I (fun v : TangentBundle I M ↦ Φ ‖v.snd‖) x ξ =
      (deriv Φ ‖ξ‖ / ‖ξ‖) • ξ := by
  have hfderiv : HasFDerivAt (fun η : TangentSpace I x ↦ Φ ‖η‖)
      (deriv Φ ‖ξ‖ • ((1 / ‖ξ‖) • innerSL ℝ ξ)) ξ :=
    hΦ.hasDerivAt.comp_hasFDerivAt ξ (hasFDerivAt_tangentSpace_norm hξ)
  symm; rw [eq_verticalGradient_iff]; intro Y
  change inner ℝ ((deriv Φ ‖ξ‖ / ‖ξ‖) • ξ) Y = fderiv ℝ (fun η : TangentSpace I x ↦ Φ ‖η‖) ξ Y
  rw [hfderiv.fderiv, real_inner_smul_left]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Norm of the vertical gradient of a fibre-norm radial function:**
`‖∇^v [Φ(‖·‖)](x, ξ)‖ = |Φ'(‖ξ‖)|` for `ξ ≠ 0`. -/
theorem norm_verticalGradient_comp_fiberNorm {Φ : ℝ → ℝ} {x : M} {ξ : TangentSpace I x}
    (hξ : ξ ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖ξ‖) :
    ‖verticalGradient I (fun v : TangentBundle I M ↦ Φ ‖v.snd‖) x ξ‖ = |deriv Φ ‖ξ‖| := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [verticalGradient_comp_fiberNorm hξ hΦ, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

private theorem eq_sign_mul_abs_on_isPreconnected {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsPreconnected S) {φ : α → ℝ} (hcont : ContinuousOn φ S)
    (hne : ∀ z ∈ S, φ z ≠ 0) {z₀ : α} (hz₀ : z₀ ∈ S) :
    ∀ z ∈ S, φ z = (if 0 < φ z₀ then (1 : ℝ) else -1) * |φ z| := by
  have hord : OrdConnected (φ '' S) := (hS.image φ hcont).ordConnected
  intro z hz
  by_cases hpos₀ : 0 < φ z₀
  · simp only [hpos₀, ↓reduceIte, one_mul]
    rcases lt_or_gt_of_ne (hne z hz) with hneg | hpos
    · exfalso
      rcases hord.out ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨hneg.le, hpos₀.le⟩ with ⟨w, hw, hw0⟩
      exact hne w hw hw0
    · exact (abs_of_pos hpos).symm
  · simp only [hpos₀, ↓reduceIte, neg_one_mul]
    have hneg₀ : φ z₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos₀) (hne z₀ hz₀)
    rcases lt_or_gt_of_ne (hne z hz) with hneg | hpos
    · rw [abs_of_neg hneg, neg_neg]
    · exfalso
      rcases hord.out ⟨z₀, hz₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨hneg₀.le, hpos.le⟩ with ⟨w, hw, hw0⟩
      exact hne w hw hw0

/-- **Prescribed-modulus horizontal rigidity:** if `f ∈ C¹(TM \ 0_M)` satisfies
`|f v| = g_mod ‖v.2‖` on `slitTangentOver I U` for an open set `U ⊆ M` and a function
`g_mod : ℝ → ℝ` with `g_mod ‖ξ‖ > 0`, then `∇^h f(x, ξ) = 0` for every `x ∈ U` and `ξ ≠ 0`. -/
theorem horizontalGradient_eq_zero_of_abs_eq_comp_fiberNorm
    {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {g_mod : ℝ → ℝ}
    (hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.snd‖)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0)
    (hg_pos : 0 < g_mod ‖ξ‖) :
    horizontalGradient I f x ξ = 0 := by
  have hf_mdiff := mdifferentiableAt_of_contMDiffOn_slitTangentBundle hf hξ
  apply ext_inner_right ℝ; intro X; rw [inner_zero_left]
  obtain ⟨ε₁, hε₁, V, _, hV_smooth, _, hVnorm, hderiv⟩ :=
    exists_parallelCurve_hasDerivAt_inner_horizontalGradient (I := I) x ξ X
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • X)
  have h0mem₁ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁⟩
  have hγ_cont : ContinuousAt γ 0 :=
    ((Bundle.contMDiff_proj (TangentSpace I : M → Type _) (IB := I) (n := ∞)).comp_contMDiffOn
      hV_smooth).continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0mem₁)
  have hγ0 : γ 0 = x := by simp [γ]
  obtain ⟨ε₂, hε₂, hballU⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hγ_cont.preimage_mem_nhds (hU.mem_nhds (by rwa [hγ0])))
  let ε : ℝ := min (ε₁ / 2) (ε₂ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₁) (half_pos hε₂)
  have hsub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := fun t ht ↦ by
    have hle : ε ≤ ε₁ / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemU : ∀ t ∈ Ioo (-ε) ε, γ t ∈ U := fun t ht ↦ by
    apply hballU; rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    have hle : ε ≤ ε₂ / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let γ_lift : ℝ → TangentBundle I M := fun t ↦ TotalSpace.mk' E (γ t) (V t)
  have hmem_slitU : ∀ t ∈ Ioo (-ε) ε, γ_lift t ∈ slitTangentOver I U := fun t ht ↦
    mk_mem_slitTangentOver_iff.mpr
      ⟨hmemU t ht, norm_ne_zero_iff.mp (by rw [hVnorm t (hsub₁ ht)]; exact norm_ne_zero_iff.mpr hξ)⟩
  let φ : ℝ → ℝ := fun t ↦ f (γ_lift t)
  have hφ_cont : ContinuousOn φ (Ioo (-ε) ε) :=
    hf.continuousOn.comp (hV_smooth.mono hsub₁).continuousOn fun t ht ↦
      slitTangentOver_subset_slitTangentBundle U (hmem_slitU t ht)
  have hφ_abs : ∀ t ∈ Ioo (-ε) ε, |φ t| = g_mod ‖ξ‖ := fun t ht ↦ by
    dsimp only [φ, γ_lift]; rw [hmod _ (hmem_slitU t ht), hVnorm t (hsub₁ ht)]
  have hφ_ne : ∀ t ∈ Ioo (-ε) ε, φ t ≠ 0 := fun t ht h0 ↦ by
    have habs := hφ_abs t ht; rw [h0, abs_zero] at habs; linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hconst_on := eq_sign_mul_abs_on_isPreconnected isPreconnected_Ioo hφ_cont hφ_ne h0_mem
  have hev : φ =ᶠ[𝓝 0] fun _ : ℝ ↦ φ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
    refine (hconst_on t ht).trans ?_
    rw [hφ_abs t ht, ← hφ_abs 0 h0_mem]
    exact (hconst_on 0 h0_mem).symm
  exact (hderiv f hf_mdiff).unique ((hasDerivAt_const (0 : ℝ) (φ 0)).congr_of_eventuallyEq hev)

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Prescribed-modulus vertical gradient formula (sign form):**
`∇^v f(x, ξ) = ((if 0 < f(x, ξ) then 1 else -1) * g_mod'(‖ξ‖) / ‖ξ‖) • ξ`. -/
theorem verticalGradient_eq_smul_of_abs_eq_comp_fiberNorm {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M)) {U : Set M} {g_mod : ℝ → ℝ}
    (hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.snd‖) (hg_pos : ∀ r > 0, 0 < g_mod r)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0)
    (hg_diff : DifferentiableAt ℝ g_mod ‖ξ‖) :
    verticalGradient I f x ξ =
      ((if 0 < f (TotalSpace.mk' E x ξ) then (1 : ℝ) else -1) * deriv g_mod ‖ξ‖ / ‖ξ‖) • ξ := by
  have hr₀ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let B : Set (TangentSpace I x) := Metric.ball ξ (‖ξ‖ / 2)
  have hξB : ξ ∈ B := Metric.mem_ball_self (half_pos hr₀)
  have hB_nz : ∀ η ∈ B, η ≠ 0 := fun η hη h0 ↦ by
    rw [h0, Metric.mem_ball, dist_zero_left] at hη; linarith
  have hB_slitU : ∀ η ∈ B, TotalSpace.mk' E x η ∈ slitTangentOver I U := fun η hη ↦
    mk_mem_slitTangentOver_iff.mpr ⟨hx, hB_nz η hη⟩
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hmk_cont : Continuous (fun η : TangentSpace I x ↦ TotalSpace.mk' E x η) := by
    refine continuous_iff_continuousAt.mpr fun η ↦
      (FiberBundle.continuousAt_totalSpace E
        (f := fun ζ : TangentSpace I x ↦ TotalSpace.mk' E x ζ)).mpr ⟨continuousAt_const, ?_⟩
    rw [show (fun ζ : TangentSpace I x ↦
        (trivializationAt E (TangentSpace I) x (TotalSpace.mk' E x ζ)).2) =
        riemannianTangentToModel x from funext fun ζ ↦ by
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxbase,
        continuousLinearMapAt_trivializationAt_self]; rfl]
    exact (riemannianTangentToModel x).continuous.continuousAt
  let ψ : TangentSpace I x → ℝ := fun η ↦ f (TotalSpace.mk' E x η)
  have hψ_cont : ContinuousOn ψ B := hf.continuousOn.comp hmk_cont.continuousOn fun η hη ↦
    slitTangentOver_subset_slitTangentBundle U (hB_slitU η hη)
  have hψ_ne : ∀ η ∈ B, ψ η ≠ 0 := fun η hη h0 ↦ by
    have habs : |ψ η| = g_mod ‖η‖ := hmod _ (hB_slitU η hη)
    rw [h0, abs_zero] at habs; linarith [hg_pos ‖η‖ (norm_pos_iff.mpr (hB_nz η hη))]
  have hsign := eq_sign_mul_abs_on_isPreconnected (convex_ball ξ (‖ξ‖ / 2)).isPreconnected
    hψ_cont hψ_ne hξB
  let sgn : ℝ := if 0 < f (TotalSpace.mk' E x ξ) then (1 : ℝ) else -1
  have hev : ψ =ᶠ[𝓝 ξ] fun η : TangentSpace I x ↦ sgn * g_mod ‖η‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hξB] with η hη
    rw [hsign η hη, hmod _ (hB_slitU η hη)]
  have hfd_sgn : HasFDerivAt (fun η : TangentSpace I x ↦ sgn * g_mod ‖η‖)
      (sgn • (deriv g_mod ‖ξ‖ • ((1 / ‖ξ‖) • innerSL ℝ ξ))) ξ :=
    (hg_diff.hasDerivAt.comp_hasFDerivAt ξ (hasFDerivAt_tangentSpace_norm hξ)).const_smul sgn
  symm; rw [eq_verticalGradient_iff]; intro Y
  change inner ℝ ((sgn * deriv g_mod ‖ξ‖ / ‖ξ‖) • ξ) Y = fderiv ℝ ψ ξ Y
  rw [hev.fderiv_eq, hfd_sgn.fderiv, real_inner_smul_left]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Prescribed-modulus vertical gradient formula (ratio form):**
`∇^v f(x, ξ) = (f(x, ξ) / g_mod ‖ξ‖ * g_mod'(‖ξ‖) / ‖ξ‖) • ξ`. -/
theorem verticalGradient_eq_div_smul_of_abs_eq_comp_fiberNorm {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M)) {U : Set M} {g_mod : ℝ → ℝ}
    (hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.snd‖) (hg_pos : ∀ r > 0, 0 < g_mod r)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0)
    (hg_diff : DifferentiableAt ℝ g_mod ‖ξ‖) :
    verticalGradient I f x ξ =
      (f (TotalSpace.mk' E x ξ) / g_mod ‖ξ‖ * deriv g_mod ‖ξ‖ / ‖ξ‖) • ξ := by
  rw [verticalGradient_eq_smul_of_abs_eq_comp_fiberNorm hf hmod hg_pos hx hξ hg_diff]
  have habs : |f (TotalSpace.mk' E x ξ)| = g_mod ‖ξ‖ :=
    hmod _ (mk_mem_slitTangentOver_iff.mpr ⟨hx, hξ⟩)
  have hg₀ : 0 < g_mod ‖ξ‖ := hg_pos ‖ξ‖ (norm_pos_iff.mpr hξ)
  have hsgn : (if 0 < f (TotalSpace.mk' E x ξ) then (1 : ℝ) else -1) =
      f (TotalSpace.mk' E x ξ) / g_mod ‖ξ‖ := by
    by_cases hpos : 0 < f (TotalSpace.mk' E x ξ)
    · simp only [hpos, ↓reduceIte, ← habs, abs_of_pos hpos, div_self hpos.ne']
    · simp only [hpos, ↓reduceIte]
      have hne : f (TotalSpace.mk' E x ξ) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs; linarith
      rw [← habs, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hne), div_neg_self hne]
  rw [hsgn]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Norm of `verticalGradient` under prescribed modulus:**
`‖∇^v f(x, ξ)‖ = |g_mod'(‖ξ‖)|` for `x ∈ U` and `ξ ≠ 0`. -/
theorem norm_verticalGradient_of_abs_eq_comp_fiberNorm {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M)) {U : Set M} {g_mod : ℝ → ℝ}
    (hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.snd‖) (hg_pos : ∀ r > 0, 0 < g_mod r)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0)
    (hg_diff : DifferentiableAt ℝ g_mod ‖ξ‖) :
    ‖verticalGradient I f x ξ‖ = |deriv g_mod ‖ξ‖| := by
  have hr₀ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [verticalGradient_eq_smul_of_abs_eq_comp_fiberNorm hf hmod hg_pos hx hξ hg_diff,
    norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr₀]
  have hsgn_abs : |if 0 < f (TotalSpace.mk' E x ξ) then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> simp
  rw [hsgn_abs, one_mul, div_mul_cancel₀ _ hr₀.ne']

end SpecialFunctions

/-! ### 6. Euclidean model-space formulas and nonvanishing horizontal-gradient witnesses -/

section EuclideanModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space with its standard flat metric, the horizontal
lift at `(x, ξ)` is `X ↦ (fromTangentSpace x X, 0)`. -/
theorem horizontalLift_model_space_apply (x : E) (ξ X : TangentSpace 𝓘(ℝ, E) x) :
    horizontalLift 𝓘(ℝ, E) x ξ X = (NormedSpace.fromTangentSpace x X, (0 : E)) := by
  rw [horizontalLift_apply, christoffelMap_leviCivita_model_space]
  simp only [zero_apply, neg_zero]; rfl

/-- On a flat inner product space `E`, `fromTangentSpace x (horizontalGradient 𝓘(ℝ, E) f x ξ)`
equals the Euclidean `gradient` at `x` of the base slice holding `fromTangentSpace x ξ` fixed. -/
theorem fromTangentSpace_horizontalGradient_model_space {f : TangentBundle 𝓘(ℝ, E) E → ℝ}
    {x : E} {ξ : TangentSpace 𝓘(ℝ, E) x}
    (hf : MDifferentiableAt (𝓘(ℝ, E).tangent) 𝓘(ℝ) f (TotalSpace.mk' E x ξ)) :
    NormedSpace.fromTangentSpace x (horizontalGradient 𝓘(ℝ, E) f x ξ) =
      gradient (fun y : E ↦ f (TotalSpace.mk' E y
        ((NormedSpace.fromTangentSpace y).symm (NormedSpace.fromTangentSpace x ξ)))) x := by
  let ξ₀ : E := NormedSpace.fromTangentSpace x ξ
  let C : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm ξ₀
  have hC_smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun y : E ↦ TotalSpace.mk' E y (C y)) := fun _ ↦
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞) (V := fun _ : E ↦ ξ₀)).2 contDiffAt_const
  let g : E → ℝ := fun y ↦ f (TotalSpace.mk' E y (C y))
  have hCx : TotalSpace.mk' E x (C x) = TotalSpace.mk' E x ξ := by simp [C, ξ₀]
  have hg_diff : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp <|
    (show MDifferentiableAt (𝓘(ℝ, E).tangent) 𝓘(ℝ) f (TotalSpace.mk' E x (C x)) by rwa [hCx]).comp x
      (hC_smooth.contMDiffAt.mdifferentiableAt (by simp))
  apply ext_inner_right ℝ; intro u
  let γ : ℝ → E := fun t ↦ x + t • u
  have hline : HasDerivAt γ u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hdiff_γ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := hdiff_γ.contMDiff
  have hγ0 : γ 0 = x := by simp [γ]
  have hvel : curveVelocity 𝓘(ℝ, E) γ 0 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
      ((hasDerivAt_iff_hasFDerivAt.mp hline).hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)) uniqueDiffWithinAt_univ
  have hpull : alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) γ (fun t ↦ C (γ t)) 0 = 0 := by
    rw [alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, E) E) γ C
      (hasMFDerivAt_curveVelocity (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)))
      (hC_smooth.contMDiffAt.mdifferentiableAt (by simp))]
    exact DFunLike.congr_fun (leviCivitaConnection_const_model_space ξ₀ (γ 0)) _
  have hd₁ := hasDerivAt_parallelCurve_inner_horizontalGradient
    (I := 𝓘(ℝ, E)) (V := fun t ↦ C (γ t)) (X := (NormedSpace.fromTangentSpace x).symm u)
    hf hγ0 rfl
    ((hC_smooth.comp hγ_smooth).contMDiffAt.mdifferentiableAt (by simp)) hvel hpull
  have hc : HasDerivAt (fun t : ℝ ↦ g (γ t)) (fderiv ℝ g x u) 0 :=
    (show HasFDerivAt g (fderiv ℝ g x) (γ 0) by rw [hγ0]; exact hg_diff.hasFDerivAt
      ).comp_hasDerivAt 0 hline
  calc
    inner ℝ (NormedSpace.fromTangentSpace x (horizontalGradient 𝓘(ℝ, E) f x ξ)) u =
        inner ℝ (horizontalGradient 𝓘(ℝ, E) f x ξ) ((NormedSpace.fromTangentSpace x).symm u) := by
      simpa using (inner_tangentSpace_vectorSpace (horizontalGradient 𝓘(ℝ, E) f x ξ)
        ((NormedSpace.fromTangentSpace x).symm u)).symm
    _ = fderiv ℝ g x u := hd₁.unique hc
    _ = inner ℝ (gradient g x) u := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

/-- On a flat inner product space `E`, `fromTangentSpace x (verticalGradient 𝓘(ℝ, E) f x ξ)` equals
the Euclidean `gradient` of the fibre slice `v ↦ f(x, fromTangentSpace_x⁻¹ v)`. -/
theorem fromTangentSpace_verticalGradient_model_space (f : TangentBundle 𝓘(ℝ, E) E → ℝ)
    (x : E) (ξ : TangentSpace 𝓘(ℝ, E) x) :
    NormedSpace.fromTangentSpace x (verticalGradient 𝓘(ℝ, E) f x ξ) =
      gradient (fun v : E ↦ f (TotalSpace.mk' E x ((NormedSpace.fromTangentSpace x).symm v)))
        (NormedSpace.fromTangentSpace x ξ) := by
  let L : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv
      continuous_toFun := (NormedSpace.fromTangentSpace x).continuous
      continuous_invFun := (NormedSpace.fromTangentSpace x).symm.continuous }
  let g : E → ℝ := fun v ↦ f (TotalSpace.mk' E x ((NormedSpace.fromTangentSpace x).symm v))
  have hcomp : (fun η : TangentSpace 𝓘(ℝ, E) x ↦ f (TotalSpace.mk' E x η)) = g ∘ L :=
    funext fun η ↦ by simp [g, L]
  apply ext_inner_right ℝ; intro u
  have hinner : inner ℝ (NormedSpace.fromTangentSpace x (verticalGradient 𝓘(ℝ, E) f x ξ)) u =
      inner ℝ (verticalGradient 𝓘(ℝ, E) f x ξ) (L.symm u) :=
    (inner_tangentSpace_vectorSpace (verticalGradient 𝓘(ℝ, E) f x ξ)
      ((NormedSpace.fromTangentSpace x).symm u)).symm
  rw [hinner, inner_verticalGradient_eq_fderiv, hcomp, L.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

end EuclideanModelSpace

end Manifold
