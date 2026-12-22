/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Flow
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Killing.Converse
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Global and Local Killing Flows, Constant Speed, Geodesic Orbits, and Poincaré Recurrence

This module develops the global and local geometric dynamics of Killing vector fields on smooth
Riemannian manifolds:

1. **Global Riemannian-isometry flow of a complete Killing field**: every complete Killing field
   `X` generates a one-parameter subgroup `IsKillingField.flowRiemannianIsometryHom` of the
   isometry group `Isom I M`, whose time-`t` map `IsKillingField.flowRiemannianIsometry` has
   underlying map `flowOf X t`. Consequently `flowOf X t` preserves Riemannian extended distance,
   ambient distance, geodesics, and the Riemannian volume measure `riemannianVolume I M`.
2. **Local isometry invariance without completeness and pullback/restriction**: at every
   `(t, x) ∈ flowDomain v` of a `C¹` vector field, `mfderiv I I (flowOf v t) x` is invertible with
   inverse `mfderiv I I (flowOf v (-t)) (flowOf v t x)`. For any (possibly incomplete) Killing
   field `X`, `flowOf X t` restricts on every open subset `U` contained in `{y | (t, y) ∈
   flowDomain X}` (such as `flowSliceOpens`) to a local Riemannian isometry `U → M`, and
   preserves `pathELength` along every `C¹` curve segment inside `{y | (t, y) ∈ flowDomain X}`.
   Moreover, pulling back a Killing field along any local Riemannian isometry (in particular
   restricting to an open submanifold) yields a Killing field
   (`IsLocalRiemannianIsometry.isKillingField_mpullback`, `IsKillingField.restrictOpen`).
3. **Constant-speed norm along integral curves and geodesic integral curves of constant-length
   Killing fields**: along every integral curve `γ` on a preconnected parameter set (and in
   particular along `t ↦ flowOf X t x`, relating directly to `mfderiv_flowOf_apply_self`), both
   `⟪X (γ t), X (γ t)⟫` and `‖X (γ t)‖` are constant. For any Killing field `X`,
   `∇_X X = -(1 / 2) grad(‖X‖²)` (`IsKillingField.leviCivitaConnection_self_eq_neg_half_mgradient`);
   hence if `‖X ·‖` is locally (or globally) constant, `∇_X X = 0` and every integral curve of
   `X` on a `UniqueDiffOn` parameter set is a geodesic
   (`IsKillingField.isGeodesicCurveOn_of_isMIntegralCurveOn`,
   `IsKillingField.isGeodesicCurve_of_isMIntegralCurve`).
4. **Open-submanifold volume monotonicity and finite-volume / compact Poincaré recurrence**:
   for `U : Opens M` carrying the restricted metric (`open scoped TauCeti`),
   `riemannianVolume I U = (riemannianVolume I M).comap Subtype.val`, giving
   `riemannianVolume I U s = riemannianVolume I M (Subtype.val '' s)` and finiteness when
   `riemannianVolume I M` is finite. For any complete Killing field on a finite-volume Riemannian
   manifold, `flowOf X t` is `Conservative`, almost every point of any null-measurable set
   returns infinitely often, every nonempty open set has a recurrent point, and under
   `[SecondCountableTopology M]` almost every point visits every neighborhood infinitely often. On
   compact boundaryless manifolds these hold unconditionally for every Killing field.
5. **Non-vacuity and sharpness witnesses**:
   - **Witness 1**: unit-speed rotation Killing field on the compact round unit circle
     `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` (Killing, complete, constant unit speed `1`,
     geodesic orbits, periodic return at `t = 2π`, and Poincaré recurrent).
   - **Witness 2**: incomplete Killing field on the open unit disk
     `Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)` (constant unit field restricted to the open
     disk: Killing, nonzero, `¬ IsCompleteVectorField`, finite-time flow defined on an open
     neighborhood of `0` as a local Riemannian isometry, and finite Riemannian volume).
   - **Witness 3**: non-compact sharpness on `EuclideanSpace ℝ (Fin 2)` (complete nonzero Killing
     translation field, `riemannianVolume 𝓘(ℝ, E) E = volume`, infinite total volume, and
     permanent escape from `Metric.ball 0 1`, showing finite volume / compactness cannot be
     dropped from Poincaré recurrence).

## Main declarations

* `TauCeti.Manifold.IsKillingField.flowRiemannianIsometry`,
  `TauCeti.Manifold.IsKillingField.flowRiemannianIsometryHom`: time-`t` isometry and
  one-parameter subgroup `ℝ →+ Additive (Isom I M)` of a complete Killing field.
* `TauCeti.Manifold.IsKillingField.riemannianEDist_flowOf_eq`,
  `TauCeti.Manifold.IsKillingField.edist_flowOf_eq`,
  `TauCeti.Manifold.IsKillingField.dist_flowOf_eq`,
  `TauCeti.Manifold.IsKillingField.isGeodesicCurveOn_flowOf_iff`,
  `TauCeti.Manifold.IsKillingField.measurePreserving_flowOf`: global invariance laws.
* `TauCeti.Manifold.isInvertible_mfderiv_flowOf`, `TauCeti.Manifold.flowSliceOpens`,
  `TauCeti.Manifold.IsKillingField.isLocalRiemannianIsometry_flowOf_restrict`,
  `TauCeti.Manifold.IsKillingField.pathELength_flowOf_comp`,
  `TauCeti.IsLocalRiemannianIsometry.isKillingField_mpullback`,
  `TauCeti.Manifold.isLocalRiemannianIsometry_subtypeVal`,
  `TauCeti.Manifold.IsKillingField.restrictOpen`: local Killing flow invariance without
  completeness, pullback invariance, and open restriction.
* `TauCeti.Manifold.IsKillingField.mvfderiv_inner_self_apply_self`,
  `TauCeti.Manifold.IsKillingField.inner_self_eq_of_isMIntegralCurveOn`,
  `TauCeti.Manifold.IsKillingField.norm_eq_of_isMIntegralCurveOn`,
  `TauCeti.Manifold.IsKillingField.norm_flowOf_self`,
  `TauCeti.Manifold.IsKillingField.leviCivitaConnection_self_eq_neg_half_mgradient`,
  `TauCeti.Manifold.IsKillingField.leviCivitaConnection_self_eq_zero_of_forall_norm_eq`,
  `TauCeti.Manifold.IsKillingField.isGeodesicCurveOn_of_isMIntegralCurveOn`,
  `TauCeti.Manifold.IsKillingField.isGeodesicCurve_of_isMIntegralCurve`: constant speed and
  geodesic integral curves of constant-length Killing fields.
* `TauCeti.Manifold.riemannianVolume_open_eq_comap`,
  `TauCeti.Manifold.riemannianVolume_open_eq`,
  `TauCeti.Manifold.riemannianVolume_open_univ_le`,
  `TauCeti.Manifold.isFiniteMeasure_riemannianVolume_open`: open-submanifold volume monotonicity.
* `TauCeti.Manifold.IsKillingField.conservative_flowOf`,
  `TauCeti.Manifold.IsKillingField.ae_mem_imp_frequently_flowOf_mem`,
  `TauCeti.Manifold.IsKillingField.exists_mem_frequently_flowOf_mem_of_isOpen`,
  `TauCeti.Manifold.IsKillingField.ae_frequently_flowOf_mem_of_mem_nhds` (and
  `*_of_compactSpace` corollaries): finite-volume and compact Poincaré recurrence.
* `TauCeti.Manifold.exists_compact_killingFlow_witness`,
  `TauCeti.Manifold.exists_incomplete_killingFlow_witness`,
  `TauCeti.Manifold.exists_noncompact_killingFlow_no_recurrence_witness`: concrete witnesses.

## References

* Vicent Gimeno, Jose M. Sotoca, *Geometric approach to non-relativistic Quantum Dynamics of
  mixed states*, arXiv:1302.1333 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TopologicalSpace VectorField
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Global Riemannian-isometry flow of a complete Killing field -/

section GlobalKillingFlow

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

/-- The time-`t` map of the flow of a complete Killing field is a smooth Riemannian
self-isometry of `M`. -/
@[expose] def IsKillingField.flowRiemannianIsometry (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) : Isom I M where
  toDiffeomorph := globalFlowDiffeomorph hcomplete (n := (⊤ : ℕ∞)) (by simp) hX.contMDiff t
  inner_mfderiv' x v w := by
    have heq : (globalFlowDiffeomorph hcomplete (n := (⊤ : ℕ∞)) (by simp) hX.contMDiff t :
        M → M) = flowOf X t := by
      rw [coe_globalFlowDiffeomorph, flowOf_eq_globalFlow]
    rw [heq]
    exact hX.inner_mfderiv_flowOf (hcomplete.mem_flowDomain t x) v w

/-- As a function `M → M`, `IsKillingField.flowRiemannianIsometry` is `flowOf X t`. -/
@[simp]
theorem IsKillingField.coe_flowRiemannianIsometry (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    ⇑(hX.flowRiemannianIsometry hcomplete t) = flowOf X t := by
  change ⇑(globalFlowDiffeomorph hcomplete (n := (⊤ : ℕ∞)) (by simp) hX.contMDiff t) = flowOf X t
  rw [coe_globalFlowDiffeomorph, flowOf_eq_globalFlow]

/-- Pointwise evaluation of `IsKillingField.flowRiemannianIsometry` is `flowOf X t x`. -/
@[simp]
theorem IsKillingField.flowRiemannianIsometry_apply (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) (x : M) :
    hX.flowRiemannianIsometry hcomplete t x = flowOf X t x := by
  rw [← coe_flowRiemannianIsometry]

/-- At time `0`, the Killing flow isometry is the identity element of `Isom I M`. -/
@[simp]
theorem IsKillingField.flowRiemannianIsometry_zero (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) :
    hX.flowRiemannianIsometry hcomplete 0 = 1 := by
  ext x
  simp

/-- The group law for the Killing flow in `Isom I M`: time `t + s` acts as time `t` after
time `s`. -/
theorem IsKillingField.flowRiemannianIsometry_add (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t s : ℝ) :
    hX.flowRiemannianIsometry hcomplete (t + s) =
      hX.flowRiemannianIsometry hcomplete t * hX.flowRiemannianIsometry hcomplete s := by
  ext x
  have h1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
  simp only [RiemannianIsometry.mul_apply, flowRiemannianIsometry_apply]
  rw [(flowOf_add h1 (hcomplete.mem_flowDomain s x) (hcomplete.mem_flowDomain t _)).2, add_comm]

/-- The inverse isometry of `flowRiemannianIsometry` at time `t` is the flow at time `-t`. -/
@[simp]
theorem IsKillingField.flowRiemannianIsometry_symm (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    (hX.flowRiemannianIsometry hcomplete t).symm = hX.flowRiemannianIsometry hcomplete (-t) := by
  ext x
  have h1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
  apply (hX.flowRiemannianIsometry hcomplete t).injective
  change (hX.flowRiemannianIsometry hcomplete t)
      ((hX.flowRiemannianIsometry hcomplete t).symm x) =
    (hX.flowRiemannianIsometry hcomplete t) (hX.flowRiemannianIsometry hcomplete (-t) x)
  rw [RiemannianIsometry.apply_symm_apply, flowRiemannianIsometry_apply,
    flowRiemannianIsometry_apply,
    (flowOf_add h1 (hcomplete.mem_flowDomain (-t) x) (hcomplete.mem_flowDomain t _)).2,
    neg_add_cancel, flowOf_zero]

/-- Group-inverse form of `IsKillingField.flowRiemannianIsometry_symm`. -/
@[simp]
theorem IsKillingField.flowRiemannianIsometry_inv (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    (hX.flowRiemannianIsometry hcomplete t)⁻¹ = hX.flowRiemannianIsometry hcomplete (-t) :=
  hX.flowRiemannianIsometry_symm hcomplete t

/-- The flow of a complete Killing field as a one-parameter subgroup `ℝ →+ Additive (Isom I M)`. -/
@[expose] def IsKillingField.flowRiemannianIsometryHom (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) :
    ℝ →+ Additive (Isom I M) where
  toFun t := Additive.ofMul (hX.flowRiemannianIsometry hcomplete t)
  map_zero' := Additive.toMul.injective (by simp)
  map_add' t s := by
    apply Additive.toMul.injective
    simp only [toMul_add, toMul_ofMul]
    exact hX.flowRiemannianIsometry_add hcomplete t s

/-- Evaluation of `IsKillingField.flowRiemannianIsometryHom` at `t` recovers
`flowRiemannianIsometry`. -/
@[simp]
theorem IsKillingField.toMul_flowRiemannianIsometryHom (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    (hX.flowRiemannianIsometryHom hcomplete t).toMul =
      hX.flowRiemannianIsometry hcomplete t :=
  rfl

/-- The flow of a complete Killing field preserves Riemannian extended distance. -/
theorem IsKillingField.riemannianEDist_flowOf_eq (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) (x y : M) :
    riemannianEDist I (flowOf X t x) (flowOf X t y) = riemannianEDist I x y := by
  simpa only [flowRiemannianIsometry_apply] using
    (hX.flowRiemannianIsometry hcomplete t).riemannianEDist_eq x y

/-- The flow of a complete Killing field preserves ambient extended distance on a Riemannian
manifold. -/
theorem IsKillingField.edist_flowOf_eq [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) (x y : M) :
    edist (flowOf X t x) (flowOf X t y) = edist x y := by
  rw [IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I)]
  exact hX.riemannianEDist_flowOf_eq hcomplete t x y

/-- The flow of a complete Killing field preserves ambient distance on a Riemannian metric
space. -/
theorem IsKillingField.dist_flowOf_eq [PseudoMetricSpace M] [IsRiemannianManifold I M]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) (x y : M) :
    dist (flowOf X t x) (flowOf X t y) = dist x y := by
  rw [dist_edist, dist_edist, hX.edist_flowOf_eq hcomplete t x y]

/-- The flow of a complete Killing field preserves geodesics on every parameter set with unique
derivatives. -/
theorem IsKillingField.isGeodesicCurveOn_flowOf_iff (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) {γ : ℝ → M} {s : Set ℝ} :
    IsGeodesicCurveOn I (fun r ↦ flowOf X t (γ r)) s ↔ IsGeodesicCurveOn I γ s := by
  change IsGeodesicCurveOn I (flowOf X t ∘ γ) s ↔ IsGeodesicCurveOn I γ s
  simpa only [coe_flowRiemannianIsometry] using
    (hX.flowRiemannianIsometry hcomplete t).isGeodesicCurveOn_comp_iff (γ := γ) (s := s)

/-- The flow of a complete Killing field preserves all-time geodesics. -/
theorem IsKillingField.isGeodesicCurve_flowOf_iff (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) (t : ℝ) {γ : ℝ → M} :
    IsGeodesicCurve I (fun r ↦ flowOf X t (γ r)) ↔ IsGeodesicCurve I γ := by
  change IsGeodesicCurve I (flowOf X t ∘ γ) ↔ IsGeodesicCurve I γ
  simpa only [coe_flowRiemannianIsometry] using
    (hX.flowRiemannianIsometry hcomplete t).isGeodesicCurve_comp_iff (γ := γ)

/-- The flow of a complete Killing field preserves the Riemannian volume measure. -/
theorem IsKillingField.measurePreserving_flowOf [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    MeasurePreserving (flowOf X t) (riemannianVolume I M) (riemannianVolume I M) := by
  simpa only [coe_flowRiemannianIsometry] using
    (hX.flowRiemannianIsometry hcomplete t).measurePreserving_riemannianVolume

end GlobalKillingFlow

/-! ### 2. Local isometry invariance without completeness and pullback of Killing fields -/

section FlowDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- Differentiating `flowOf v (-t) ∘ flowOf v t = id` near `x` gives the left-inverse identity
for `mfderiv I I (flowOf v (-t)) (flowOf v t x)` and `mfderiv I I (flowOf v t) x` in the common
model space `E`. -/
theorem mfderiv_flowOf_neg_apply_mfderiv_flowOf [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x} (hv : CMDiff 1 (T% v))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) (w : TangentSpace I x) :
    @Eq E (mfderiv I I (flowOf v (-t)) (flowOf v t x) (mfderiv I I (flowOf v t) x w)) w := by
  have hopen := isOpen_flowDomain hv
  have hneg : (-t, flowOf v t x) ∈ flowDomain v := neg_mem_flowDomain_flowOf hv ht
  have hdt : MDifferentiableAt I I (flowOf v t) x :=
    (contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id ht).mdifferentiableAt
      one_ne_zero
  have hdneg : MDifferentiableAt I I (flowOf v (-t)) (flowOf v t x) :=
    (contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id hneg).mdifferentiableAt
      one_ne_zero
  have hcomp_ev : (flowOf v (-t) ∘ flowOf v t) =ᶠ[𝓝 x] id := by
    have hnhds : ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain v :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds ht)
    filter_upwards [hnhds] with y hy
    exact flowOf_neg_flowOf hv hy
  have hder : HasMFDerivAt I I (flowOf v (-t) ∘ flowOf v t) x
      (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
    (hasMFDerivAt_id (I := I) x).congr_of_eventuallyEq_abuse hcomp_ev
  have hcomp : mfderiv I I (flowOf v (-t) ∘ flowOf v t) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := hder.mfderiv
  have hchain := DFunLike.congr_fun ((mfderiv_comp x hdneg hdt).symm.trans hcomp) w
  simp only [ContinuousLinearMap.comp_apply] at hchain
  exact hchain

/-- Differentiating `flowOf v t ∘ flowOf v (-t) = id` near `flowOf v t x` gives the right-inverse
identity in the common model space `E`. -/
theorem mfderiv_flowOf_apply_mfderiv_flowOf_neg [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x} (hv : CMDiff 1 (T% v))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) (w : TangentSpace I (flowOf v t x)) :
    @Eq E (mfderiv I I (flowOf v t) x (mfderiv I I (flowOf v (-t)) (flowOf v t x) w)) w := by
  have hneg : (-t, flowOf v t x) ∈ flowDomain v := neg_mem_flowDomain_flowOf hv ht
  have h := mfderiv_flowOf_neg_apply_mfderiv_flowOf hv hneg w
  rwa [neg_neg, flowOf_neg_flowOf hv ht] at h

/-- At every `(t, x) ∈ flowDomain v` of a `C¹` vector field `v`, the differential of the time-`t`
map `flowOf v t` at `x` is injective. -/
theorem injective_mfderiv_flowOf [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x} (hv : CMDiff 1 (T% v))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) :
    Injective (mfderiv I I (flowOf v t) x) := fun u₁ u₂ hu ↦ by
  have h1 := mfderiv_flowOf_neg_apply_mfderiv_flowOf hv ht u₁
  have h2 := mfderiv_flowOf_neg_apply_mfderiv_flowOf hv ht u₂
  exact h1.symm.trans ((congrArg (mfderiv I I (flowOf v (-t)) (flowOf v t x)) hu).trans h2)

/-- At every `(t, x) ∈ flowDomain v` of a `C¹` vector field `v` on a finite-dimensional manifold,
`mfderiv I I (flowOf v t) x` is invertible. -/
theorem isInvertible_mfderiv_flowOf [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x} (hv : CMDiff 1 (T% v))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) :
    (mfderiv I I (flowOf v t) x).IsInvertible := by
  let L : TangentSpace I x →L[ℝ] TangentSpace I (flowOf v t x) := mfderiv I I (flowOf v t) x
  have hinj : Injective L := injective_mfderiv_flowOf hv ht
  have hbij : Bijective L := by
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rfl : Module.finrank ℝ (TangentSpace I x) =
        Module.finrank ℝ (TangentSpace I (flowOf v t x)))).mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- The open slice of points `y : M` for which the maximal flow of `v` exists up to time `t`. -/
@[expose] def flowSliceOpens [IsManifold I 1 M]
    (v : Π x : M, TangentSpace I x) (hv : CMDiff 1 (T% v)) (t : ℝ) : Opens M :=
  ⟨{y : M | (t, y) ∈ flowDomain v},
    (isOpen_flowDomain hv).preimage (continuous_const.prodMk continuous_id)⟩

@[simp]
theorem mem_flowSliceOpens [IsManifold I 1 M]
    (v : Π x : M, TangentSpace I x) (hv : CMDiff 1 (T% v)) (t : ℝ) (y : M) :
    y ∈ flowSliceOpens v hv t ↔ (t, y) ∈ flowDomain v :=
  Iff.rfl

end FlowDerivative

section LocalKillingFlow

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section IsLocalIsometry

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

open scoped TauCeti in
/-- Without assuming completeness, for any open set `U : Opens M` contained in the time-`t` slice
of `flowDomain X`, the restriction `(fun y : U ↦ flowOf X t y)` of a Killing flow is a local
Riemannian isometry `U → M`. -/
theorem IsKillingField.isLocalRiemannianIsometry_flowOf_restrict
    (hX : IsKillingField I X) {t : ℝ} {U : Opens M}
    (hU : ∀ y ∈ U, (t, y) ∈ flowDomain X) :
    IsLocalRiemannianIsometry I I (fun y : U ↦ flowOf X t y) where
  contMDiff y :=
    (contMDiffAt_flowOf_comp (n := (⊤ : ℕ∞)) (by simp) hX.contMDiff contMDiffAt_const
      contMDiffAt_id (hU y y.property)).comp y (contMDiff_subtypeVal (x := y))
  isInvertible_mfderiv y := by
    have hX1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
    have hdt : MDifferentiableAt I I (flowOf X t) (y : M) :=
      (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id
        (hU y y.property)).mdifferentiableAt one_ne_zero
    rw [show (fun z : U ↦ flowOf X t z) = flowOf X t ∘ (Subtype.val : U → M) from rfl,
      mfderiv_comp y hdt (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
      mfderiv_subtype_val]
    exact (isInvertible_mfderiv_flowOf hX1 (hU y y.property)).comp
      ⟨tangentSpaceOpenEquiv (I := I) y, rfl⟩
  inner_mfderiv y v w := by
    have hX1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
    have hdt : MDifferentiableAt I I (flowOf X t) (y : M) :=
      (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id
        (hU y y.property)).mdifferentiableAt one_ne_zero
    rw [show (fun z : U ↦ flowOf X t z) = flowOf X t ∘ (Subtype.val : U → M) from rfl,
      mfderiv_comp_apply y hdt (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
      mfderiv_comp_apply y hdt (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      hX.inner_mfderiv_flowOf (hU y y.property), inner_tangentSpace_open]
    rfl

open scoped TauCeti in
/-- At every `(t, x) ∈ flowDomain X` of a (possibly incomplete) Killing field `X`, there exists an
open neighborhood `U` of `x` inside `{y | (t, y) ∈ flowDomain X}` on which `flowOf X t` restricts
to a local Riemannian isometry `U → M`. -/
theorem IsKillingField.exists_isOpen_isLocalRiemannianIsometry_flowOf
    (hX : IsKillingField I X) {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain X) :
    ∃ U : Opens M, x ∈ U ∧ (∀ y ∈ U, (t, y) ∈ flowDomain X) ∧
      IsLocalRiemannianIsometry I I (fun y : U ↦ flowOf X t y) :=
  ⟨flowSliceOpens X (hX.contMDiff.of_le (by simp)) t, ht, fun _ hy ↦ hy,
    hX.isLocalRiemannianIsometry_flowOf_restrict fun _ hy ↦ hy⟩

/-- Without assuming completeness, `flowOf X t` preserves the Riemannian length `pathELength` of
any `C¹` curve on `[a, b]` whose trace lies inside `{y | (t, y) ∈ flowDomain X}`. -/
theorem IsKillingField.pathELength_flowOf_comp (hX : IsKillingField I X)
    {t : ℝ} {γ : ℝ → M} {a b : ℝ} (hγ : CMDiff[Icc a b] 1 γ)
    (hdom : ∀ s ∈ Icc a b, (t, γ s) ∈ flowDomain X) :
    pathELength I (flowOf X t ∘ γ) a b = pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hγs : MDiffAt γ s :=
    (hγ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero
  have hX1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
  have hflow : MDiffAt (flowOf X t) (γ s) :=
    (contMDiffAt_flowOf_comp le_rfl hX1 contMDiffAt_const contMDiffAt_id
      (hdom s hs_icc)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply s hflow hγs]
  simp only [← ofReal_norm, hX.norm_mfderiv_flowOf (hdom s hs_icc)]

end IsLocalIsometry

end LocalKillingFlow

section PullbackKilling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Pulling back a Killing field along a local Riemannian isometry yields a Killing field. -/
theorem _root_.TauCeti.IsLocalRiemannianIsometry.isKillingField_mpullback {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {X : Π y : N, TangentSpace J y}
    (hX : IsKillingField J X) :
    IsKillingField I (mpullback I J f X) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ((isMetricCompatible_leviCivitaConnection (M := M) I).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (M := M) I)).2
      ⟨hf.contMDiff_mpullback hX.contMDiff, fun x u ↦ ?_⟩
  rw [← hf.inner_mfderiv x,
    hf.mfderiv_leviCivitaConnection_mpullback (hX.contMDiff.mdifferentiable (by simp) (f x))]
  have hskew := hX.inner_covariantDerivative_eq_neg
    (isMetricCompatible_leviCivitaConnection (M := N) J)
    (torsion_leviCivitaConnection_eq_zero (M := N) J) (f x)
    (mfderiv I J f x u) (mfderiv I J f x u)
  linarith [real_inner_comm (mfderiv I J f x u)
    (leviCivitaConnection J N X (f x) (mfderiv I J f x u))]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
open scoped TauCeti in
/-- The inclusion of an open submanifold `U : Opens M` with its restricted Riemannian metric is a
local Riemannian isometry into `M`. -/
theorem isLocalRiemannianIsometry_subtypeVal (U : Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) where
  contMDiff := contMDiff_subtypeVal
  isInvertible_mfderiv x := ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, inner_tangentSpace_open]
    rfl

open scoped TauCeti in
/-- Restricting a Killing field to an open submanifold `U : Opens M` yields a Killing field on
`U` with the restricted Riemannian metric. -/
theorem IsKillingField.restrictOpen {X : Π x : M, TangentSpace I x}
    (hX : IsKillingField I X) (U : Opens M) :
    IsKillingField I (mpullback I I (Subtype.val : U → M) X) :=
  (isLocalRiemannianIsometry_subtypeVal U).isKillingField_mpullback hX

end PullbackKilling

/-! ### 3. Constant-speed norm and geodesic integral curves of constant-length Killing fields -/

section KillingMvfderivSelf

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

/-- The directional derivative of the squared Riemannian norm `y ↦ ⟪X y, X y⟫` along a Killing
field `X` itself vanishes identically. -/
theorem IsKillingField.mvfderiv_inner_self_apply_self (hX : IsKillingField I X) (x : M) :
    mvfderiv I (fun y ↦ inner ℝ (X y) (X y)) x (X x) = 0 := by
  rw [hX.mvfderiv_inner hX.contMDiff hX.contMDiff x]
  simp [mlieBracket_self]

end KillingMvfderivSelf

section ConstantSpeedAndGeodesic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- Along any integral curve `γ` of a Killing field `X` on a preconnected parameter set `s`, the
squared speed `⟪X (γ t), X (γ t)⟫` is constant. -/
theorem IsKillingField.inner_self_eq_of_isMIntegralCurveOn
    (hX : IsKillingField I X) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    inner ℝ (X (γ a)) (X (γ a)) = inner ℝ (X (γ b)) (X (γ b)) := by
  let f : M → ℝ := fun y ↦ inner ℝ (X y) (X y)
  have hf_diff : MDiff f := fun y ↦
    mdifferentiableAt_inner (hX.contMDiff.mdifferentiable (by simp) y)
      (hX.contMDiff.mdifferentiable (by simp) y)
  have hderiv : ∀ t ∈ s, HasDerivWithinAt (f ∘ γ) 0 s t := fun t ht ↦ by
    have hcomp := hasDerivWithinAt_comp_curve (hf_diff (γ t)) (hγ t ht)
    rwa [hX.mvfderiv_inner_self_apply_self (γ t)] at hcomp
  rcases eq_or_ne a b with rfl | hab
  · rfl
  have hsub : uIcc a b ⊆ s := hconn.ordConnected.uIcc_subset ha hb
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (inf_lt_sup.mpr hab)
  exact (convex_uIcc a b).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ ((hderiv t (hsub ht)).mono hsub).differentiableWithinAt)
    (fun t ht ↦ by
      rw [← toSpanSingleton_derivWithin, ((hderiv t (hsub ht)).mono hsub).derivWithin (hu t ht),
        ContinuousLinearMap.toSpanSingleton_zero])
    left_mem_uIcc right_mem_uIcc

omit [FiniteDimensional ℝ E] in
/-- Along any integral curve `γ` of a Killing field `X` on a preconnected parameter set `s`, the
speed `‖X (γ t)‖` is constant. -/
theorem IsKillingField.norm_eq_of_isMIntegralCurveOn
    (hX : IsKillingField I X) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖X (γ a)‖ = ‖X (γ b)‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    hX.inner_self_eq_of_isMIntegralCurveOn hγ hconn ha hb]

omit [FiniteDimensional ℝ E] in
/-- Along any global integral curve `γ` of a Killing field `X`, `⟪X (γ t), X (γ t)⟫` is constant
for all `t : ℝ`. -/
theorem IsKillingField.inner_self_eq_of_isMIntegralCurve
    (hX : IsKillingField I X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (a b : ℝ) :
    inner ℝ (X (γ a)) (X (γ a)) = inner ℝ (X (γ b)) (X (γ b)) :=
  hX.inner_self_eq_of_isMIntegralCurveOn (hγ.isMIntegralCurveOn univ) isPreconnected_univ
    (mem_univ a) (mem_univ b)

omit [FiniteDimensional ℝ E] in
/-- Along any global integral curve `γ` of a Killing field `X`, `‖X (γ t)‖` is constant for all
`t : ℝ`. -/
theorem IsKillingField.norm_eq_of_isMIntegralCurve
    (hX : IsKillingField I X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (a b : ℝ) :
    ‖X (γ a)‖ = ‖X (γ b)‖ :=
  hX.norm_eq_of_isMIntegralCurveOn (hγ.isMIntegralCurveOn univ) isPreconnected_univ
    (mem_univ a) (mem_univ b)

/-- Along any flow trajectory `t ↦ flowOf X t x` of a Killing field, `⟪X (flowOf X t x),
X (flowOf X t x)⟫ = ⟪X x, X x⟫` wherever the flow exists (directly combining
`mfderiv_flowOf_apply_self` with `IsKillingField.inner_mfderiv_flowOf`). -/
theorem IsKillingField.inner_flowOf_self [I.Boundaryless] [T2Space M]
    (hX : IsKillingField I X) {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain X) :
    inner ℝ (X (flowOf X t x)) (X (flowOf X t x)) = inner ℝ (X x) (X x) := by
  have h1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
  rw [← mfderiv_flowOf_apply_self h1 ht]
  exact hX.inner_mfderiv_flowOf ht (X x) (X x)

/-- Along any flow trajectory `t ↦ flowOf X t x` of a Killing field, `‖X (flowOf X t x)‖ = ‖X x‖`
wherever the flow exists. -/
theorem IsKillingField.norm_flowOf_self [I.Boundaryless] [T2Space M]
    (hX : IsKillingField I X) {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain X) :
    ‖X (flowOf X t x)‖ = ‖X x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hX.inner_flowOf_self ht]

/-- **Covariant self-derivative of a Killing field**: `∇_X X = -(1 / 2) grad(‖X‖²)` at every
point `p : M`. -/
theorem IsKillingField.leviCivitaConnection_self_eq_neg_half_mgradient [T2Space M]
    (hX : IsKillingField I X) (p : M) :
    leviCivitaConnection I M X p (X p) =
      -(1 / 2 : ℝ) • mgradient I (fun y ↦ inner ℝ (X y) (X y)) p := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have htor := torsion_leviCivitaConnection_eq_zero (M := M) I
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [real_inner_smul_left, inner_mgradient]
  have hmetric := hcov.mvfderiv_inner_eq (FiberBundle.extend E w)
    (hX.contMDiff.mdifferentiable (by simp) p) (hX.contMDiff.mdifferentiable (by simp) p)
  simp only [FiberBundle.extend_apply_self] at hmetric
  have hskew := hX.inner_covariantDerivative_eq_neg hcov htor p w (X p)
  have hsym1 : inner ℝ (X p) (leviCivitaConnection I M X p w) =
      inner ℝ (leviCivitaConnection I M X p w) (X p) := real_inner_comm _ _
  have hsym2 : inner ℝ w (leviCivitaConnection I M X p (X p)) =
      inner ℝ (leviCivitaConnection I M X p (X p)) w := real_inner_comm _ _
  linarith

/-- If a Killing field `X` has locally constant norm near `p`, then `∇_X X = 0` at `p`. -/
theorem IsKillingField.leviCivitaConnection_self_eq_zero_of_eventually_norm_eq [T2Space M]
    (hX : IsKillingField I X) {p : M} {c : ℝ}
    (hconst : (fun y ↦ ‖X y‖) =ᶠ[𝓝 p] fun _ ↦ c) :
    leviCivitaConnection I M X p (X p) = 0 := by
  have hev : (fun y ↦ inner ℝ (X y) (X y)) =ᶠ[𝓝 p] fun _ ↦ c ^ 2 := by
    filter_upwards [hconst] with y hy
    rw [real_inner_self_eq_norm_sq, hy]
  have hgrad : mgradient I (fun y ↦ inner ℝ (X y) (X y)) p = 0 := by
    rw [mgradient_eq_zero_iff, hev.mvfderiv_eq, mvfderiv_const]
  rw [hX.leviCivitaConnection_self_eq_neg_half_mgradient, hgrad, smul_zero]

/-- If a Killing field `X` has globally constant norm `‖X y‖ = c`, then `∇_X X = 0`
everywhere. -/
theorem IsKillingField.leviCivitaConnection_self_eq_zero_of_forall_norm_eq [T2Space M]
    (hX : IsKillingField I X) {c : ℝ} (hconst : ∀ y, ‖X y‖ = c) (p : M) :
    leviCivitaConnection I M X p (X p) = 0 :=
  hX.leviCivitaConnection_self_eq_zero_of_eventually_norm_eq (Eventually.of_forall hconst)

/-- **Constant-length Killing field => geodesic integral curves**: if `∇_X X = 0` along the image
of an integral curve `γ` of a Killing field `X` on a `UniqueDiffOn` parameter set `s`, then `γ`
is a geodesic on `s`. -/
theorem IsKillingField.isGeodesicCurveOn_of_isMIntegralCurveOn_of_self_eq_zero
    [BoundarylessManifold I M]
    (hX : IsKillingField I X) {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : IsMIntegralCurveOn γ X s)
    (hzero : ∀ t ∈ s, leviCivitaConnection I M X (γ t) (X (γ t)) = 0) :
    IsGeodesicCurveOn I γ s := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    contMDiffOn_two_of_isMIntegralCurveOn hγ fun t _ ↦
      (hX.contMDiff.of_le (by simp)).contMDiffAt
  refine ⟨hs, hγ2, fun r hr ↦ ?_⟩
  have heqOn : EqOn (curveVelocityWithin I γ s) (fun t ↦ X (γ t)) s := fun t ht ↦
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t ht) (hs t ht)
  rw [accelerationWithin_def,
    alongCurveWithin_congr (leviCivitaConnection I M) γ (curveVelocityWithin I γ s)
      (eventually_nhdsWithin_of_forall fun t ht ↦ heqOn ht) (heqOn hr),
    alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ X
      (hs r hr) (hγ2.mdifferentiableOn (by norm_num) r hr)
      (hX.contMDiff.mdifferentiable (by simp) (γ r)),
    heqOn hr, hzero r hr]

/-- Every integral curve on a `UniqueDiffOn` parameter set of a constant-length Killing field
(`∀ y, ‖X y‖ = c`) is a geodesic. -/
theorem IsKillingField.isGeodesicCurveOn_of_isMIntegralCurveOn
    [BoundarylessManifold I M] [T2Space M]
    (hX : IsKillingField I X) {c : ℝ} (hconst : ∀ y, ‖X y‖ = c)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : IsMIntegralCurveOn γ X s) :
    IsGeodesicCurveOn I γ s :=
  hX.isGeodesicCurveOn_of_isMIntegralCurveOn_of_self_eq_zero hs hγ fun t _ ↦
    hX.leviCivitaConnection_self_eq_zero_of_forall_norm_eq hconst (γ t)

/-- Every global integral curve of a constant-length Killing field (`∀ y, ‖X y‖ = c`) is an
all-time geodesic. -/
theorem IsKillingField.isGeodesicCurve_of_isMIntegralCurve [BoundarylessManifold I M] [T2Space M]
    (hX : IsKillingField I X) {c : ℝ} (hconst : ∀ y, ‖X y‖ = c)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) :
    IsGeodesicCurve I γ :=
  (isGeodesicCurveOn_univ (I := I)).1 <|
    hX.isGeodesicCurveOn_of_isMIntegralCurveOn hconst uniqueDiffOn_univ
      (hγ.isMIntegralCurveOn univ)

end ConstantSpeedAndGeodesic

/-! ### 4. Open-submanifold volume monotonicity and finite-volume / compact Poincaré recurrence -/

section OpenVolume

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

open scoped TauCeti in
/-- On an open submanifold `U : Opens M` carrying the restricted Riemannian metric, the Riemannian
volume measure of `U` equals the comap of the ambient Riemannian volume measure along
`Subtype.val`. -/
theorem riemannianVolume_open_eq_comap (U : Opens M) [LindelofSpace U] :
    riemannianVolume I U = (riemannianVolume I M).comap (Subtype.val : U → M) := by
  symm
  refine eq_riemannianVolume_iff.2 fun α ↦ ?_
  ext s hs
  have hemb : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtypeVal U.isOpen.measurableSet
  have hsα : MeasurableSet (s ∩ (chartAt H α).source) :=
    hs.inter (chartAt H α).open_source.measurableSet
  have hsub_map : MapsTo (Subtype.val : U → M) (s ∩ (chartAt H α).source)
      (chartAt H (α : M)).source := by
    intro y hy
    have hy' : y ∈ ((chartAt H (α : M)).subtypeRestr ⟨α⟩).source := hy.2
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy'
  have himg_sub : (Subtype.val : U → M) '' (s ∩ (chartAt H α).source) ⊆
      (chartAt H (α : M)).source := hsub_map.image_subset
  rw [Measure.restrict_apply hs, hemb.comap_apply,
    riemannianVolume_apply_of_subset himg_sub, ← chartRiemannianVolume_restrict_source α,
    Measure.restrict_apply hs]
  refine chartRiemannianVolume_image_of_inner_mfderiv hsα
    Subtype.val_injective.injOn inter_subset_right hsub_map
    (fun y _ v w ↦ by rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      inner_tangentSpace_open]; rfl)
    rfl

open scoped TauCeti in
/-- For any subset `s` of an open submanifold `U : Opens M`, the Riemannian volume of `s` in `U`
equals the ambient Riemannian volume of `Subtype.val '' s`. -/
theorem riemannianVolume_open_eq (U : Opens M) [LindelofSpace U] (s : Set U) :
    riemannianVolume I U s = riemannianVolume I M (Subtype.val '' s) := by
  have hemb : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtypeVal U.isOpen.measurableSet
  rw [riemannianVolume_open_eq_comap U, hemb.comap_apply]

open scoped TauCeti in
/-- The total Riemannian volume of an open submanifold `U : Opens M` is at most the total
ambient Riemannian volume of `M`. -/
theorem riemannianVolume_open_univ_le (U : Opens M) [LindelofSpace U] :
    riemannianVolume I U Set.univ ≤ riemannianVolume I M Set.univ := by
  rw [riemannianVolume_open_eq U Set.univ]
  exact measure_mono (subset_univ _)

open scoped TauCeti in
/-- An open submanifold of a finite-volume Riemannian manifold has finite Riemannian volume. -/
theorem isFiniteMeasure_riemannianVolume_open (U : Opens M) [LindelofSpace U]
    [IsFiniteMeasure (riemannianVolume I M)] :
    IsFiniteMeasure (riemannianVolume I U) :=
  ⟨(riemannianVolume_open_univ_le U).trans_lt (measure_lt_top (riemannianVolume I M) Set.univ)⟩

end OpenVolume

section PoincareRecurrence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Iterating the time-`t` map of a complete `C¹` vector field `n` times evaluates to `flowOf` at
time `(n : ℝ) * t`. -/
theorem iterate_flowOf {v : Π x : M, TangentSpace I x}
    (hv : CMDiff 1 (T% v)) (hcomplete : IsCompleteVectorField v)
    (t : ℝ) (n : ℕ) (x : M) :
    (flowOf v t)^[n] x = flowOf v ((n : ℝ) * t) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, (flowOf_add hv (hcomplete.mem_flowDomain ((n : ℝ) * t) x)
      (hcomplete.mem_flowDomain t _)).2, Nat.cast_succ, add_mul, one_mul]

/-- On a finite-volume smooth boundaryless Hausdorff Riemannian manifold, the time-`t` map of
any complete Killing field is a conservative dynamical system with respect to
`riemannianVolume I M`. -/
theorem IsKillingField.conservative_flowOf [LindelofSpace M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    Conservative (flowOf X t) (riemannianVolume I M) :=
  (hX.measurePreserving_flowOf hcomplete t).conservative

/-- **Measure-theoretic Poincaré recurrence for finite-volume Killing flows**: for a complete
Killing field `X` on a finite-volume Riemannian manifold and any null-measurable set `s`, almost
every point `x ∈ s` returns to `s` for infinitely many `n : ℕ` under
`n ↦ flowOf X ((n : ℝ) * t) x`. -/
theorem IsKillingField.ae_mem_imp_frequently_flowOf_mem [LindelofSpace M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) {s : Set M}
    (hs : NullMeasurableSet s (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ s → ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ s := by
  have hrec := (hX.conservative_flowOf hcomplete t).ae_mem_imp_frequently_image_mem hs
  filter_upwards [hrec] with x hx hxs
  simpa only [iterate_flowOf (hX.contMDiff.of_le (by simp)) hcomplete] using hx hxs

/-- Every positive-measure null-measurable set on a finite-volume Riemannian manifold contains a
point returning infinitely often under the flow of a complete Killing field. -/
theorem IsKillingField.exists_mem_frequently_flowOf_mem [LindelofSpace M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) {s : Set M}
    (hs : NullMeasurableSet s (riemannianVolume I M))
    (hs_pos : 0 < riemannianVolume I M s) :
    ∃ x ∈ s, ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ s := by
  have hrec := (hX.conservative_flowOf hcomplete t).frequently_ae_mem_and_frequently_image_mem
    hs hs_pos.ne'
  obtain ⟨x, hxs, hfreq⟩ := hrec.exists
  exact ⟨x, hxs, by
    simpa only [iterate_flowOf (hX.contMDiff.of_le (by simp)) hcomplete] using hfreq⟩

/-- Every nonempty open set on a finite-volume Riemannian manifold contains a point returning
infinitely often under the flow of a complete Killing field. -/
theorem IsKillingField.exists_mem_frequently_flowOf_mem_of_isOpen [LindelofSpace M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ U :=
  hX.exists_mem_frequently_flowOf_mem hcomplete t hU.nullMeasurableSet (hU.measure_pos _ hne)

/-- For every nonempty open set `U` on a finite-volume Riemannian manifold and every `N : ℕ`,
there exists `n ≥ N` and `x ∈ U` with `flowOf X ((n : ℝ) * t) x ∈ U`. -/
theorem IsKillingField.exists_ge_mem_flowOf_mem_of_isOpen [LindelofSpace M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ x ∈ U, flowOf X ((n : ℝ) * t) x ∈ U := by
  obtain ⟨x, hxU, hfreq⟩ :=
    hX.exists_mem_frequently_flowOf_mem_of_isOpen hcomplete t hU hne
  obtain ⟨n, hnx, hnN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
  exact ⟨n, hnN, x, hxU, hnx⟩

/-- **Topological Poincaré recurrence for finite-volume Killing flows**: on a second-countable
finite-volume smooth boundaryless Hausdorff Riemannian manifold, almost every point returns
infinitely often to every one of its neighborhoods under `n ↦ flowOf X ((n : ℝ) * t) x`. -/
theorem IsKillingField.ae_frequently_flowOf_mem_of_mem_nhds [SecondCountableTopology M]
    [IsFiniteMeasure (riemannianVolume I M)]
    (hX : IsKillingField I X) (hcomplete : IsCompleteVectorField X) (t : ℝ) :
    ∀ᵐ x ∂riemannianVolume I M, ∀ U ∈ 𝓝 x,
      ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ U := by
  have hrec := (hX.conservative_flowOf hcomplete t).ae_frequently_mem_of_mem_nhds
  filter_upwards [hrec] with x hx U hU
  simpa only [iterate_flowOf (hX.contMDiff.of_le (by simp)) hcomplete] using hx U hU

/-- On a compact smooth boundaryless Hausdorff Riemannian manifold, every Killing flow is
conservative. -/
theorem IsKillingField.conservative_flowOf_of_compactSpace [CompactSpace M]
    (hX : IsKillingField I X) (t : ℝ) :
    Conservative (flowOf X t) (riemannianVolume I M) :=
  hX.conservative_flowOf (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t

/-- Compact-manifold specialization of `IsKillingField.ae_mem_imp_frequently_flowOf_mem`. -/
theorem IsKillingField.ae_mem_imp_frequently_flowOf_mem_of_compactSpace [CompactSpace M]
    (hX : IsKillingField I X) (t : ℝ) {s : Set M}
    (hs : NullMeasurableSet s (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ s → ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ s :=
  hX.ae_mem_imp_frequently_flowOf_mem
    (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t hs

/-- Compact-manifold specialization of `IsKillingField.exists_mem_frequently_flowOf_mem`. -/
theorem IsKillingField.exists_mem_frequently_flowOf_mem_of_compactSpace [CompactSpace M]
    (hX : IsKillingField I X) (t : ℝ) {s : Set M}
    (hs : NullMeasurableSet s (riemannianVolume I M))
    (hs_pos : 0 < riemannianVolume I M s) :
    ∃ x ∈ s, ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ s :=
  hX.exists_mem_frequently_flowOf_mem
    (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t hs hs_pos

/-- Compact-manifold specialization of `IsKillingField.exists_mem_frequently_flowOf_mem_of_isOpen`.
-/
theorem IsKillingField.exists_mem_frequently_flowOf_mem_of_isOpen_of_compactSpace [CompactSpace M]
    (hX : IsKillingField I X) (t : ℝ) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ U :=
  hX.exists_mem_frequently_flowOf_mem_of_isOpen
    (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t hU hne

/-- Compact-manifold specialization of `IsKillingField.exists_ge_mem_flowOf_mem_of_isOpen`. -/
theorem IsKillingField.exists_ge_mem_flowOf_mem_of_isOpen_of_compactSpace [CompactSpace M]
    (hX : IsKillingField I X) (t : ℝ) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ x ∈ U, flowOf X ((n : ℝ) * t) x ∈ U :=
  hX.exists_ge_mem_flowOf_mem_of_isOpen
    (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t hU hne N

/-- Compact-manifold specialization of `IsKillingField.ae_frequently_flowOf_mem_of_mem_nhds`. -/
theorem IsKillingField.ae_frequently_flowOf_mem_of_mem_nhds_of_compactSpace
    [CompactSpace M] [SecondCountableTopology M] (hX : IsKillingField I X) (t : ℝ) :
    ∀ᵐ x ∂riemannianVolume I M, ∀ U ∈ 𝓝 x,
      ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) x ∈ U :=
  hX.ae_frequently_flowOf_mem_of_mem_nhds
    (isCompleteVectorField_of_compactSpace (hX.contMDiff.of_le (by simp))) t

end PoincareRecurrence

/-! ### 5. Non-vacuity and sharpness witnesses -/

section EuclideanHelpers

/-- A constant vector field on a finite-dimensional real inner-product space `F` is smooth and
Killing with respect to the standard flat Riemannian metric. -/
theorem isKillingField_const_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (v : F) :
    IsKillingField 𝓘(ℝ, F) (fun x : F ↦ (NormedSpace.fromTangentSpace x).symm v) := by
  let X : Π x : F, TangentSpace 𝓘(ℝ, F) x := fun x ↦ (NormedSpace.fromTangentSpace x).symm v
  have hX_smooth : CMDiff ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (V := X) (n := ∞)).2 contDiff_const
  refine ((isMetricCompatible_leviCivitaConnection (M := F)
      𝓘(ℝ, F)).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (M := F) 𝓘(ℝ, F))).2 ⟨hX_smooth, fun x u ↦ ?_⟩
  have hconn : leviCivitaConnection 𝓘(ℝ, F) F X x = 0 :=
    leviCivitaConnection_const_model_space v x
  rw [hconn, zero_apply, inner_zero_left]

/-- On a real inner-product space `F`, every constant vector field is complete. -/
theorem isCompleteVectorField_const_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) :
    IsCompleteVectorField (fun x : F ↦ (NormedSpace.fromTangentSpace x).symm v) := by
  let X : Π x : F, TangentSpace 𝓘(ℝ, F) x := fun x ↦ (NormedSpace.fromTangentSpace x).symm v
  have hcurve (x : F) : IsMIntegralCurve (fun t : ℝ ↦ x + t • v) X := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact hd.hasFDerivAt.hasMFDerivAt
  exact isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ⟨_, by simp, hcurve x⟩

/-- Explicit flow formula `flowOf X t x = x + t • v` for a constant vector field on `F`. -/
theorem flowOf_const_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v x : F) (t : ℝ) :
    flowOf (fun y : F ↦ (NormedSpace.fromTangentSpace y).symm v) t x = x + t • v := by
  let X : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm v
  have hX1 : CMDiff 1 (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (V := X) (n := 1)).2 contDiff_const
  have hcurve : IsMIntegralCurve (fun s : ℝ ↦ x + s • v) X := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact hd.hasFDerivAt.hasMFDerivAt
  simpa only [zero_smul, add_zero] using flowOf_eq_of_isMIntegralCurve hX1 hcurve t

/-- On a finite-dimensional real inner-product space `F` (with its Borel `σ`-algebra), the
Riemannian volume measure of the standard flat metric coincides with Lebesgue/Haar `volume`. -/
theorem riemannianVolume_innerProductSpace_eq_volume
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)] :
    riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) := by
  symm
  refine eq_riemannianVolume_iff.2 fun α ↦ ?_
  have hsource : (chartAt F α).source = Set.univ := rfl
  rw [hsource, Measure.restrict_univ]
  have hmap := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, F)) (M := F) α
    (ContinuousLinearEquiv.refl ℝ F) (fun v w ↦ by
      simp only [ContinuousLinearEquiv.coe_refl', id_eq, TangentBundle.symmL_model_space]
      rfl)
  ext s hs
  have hm_eq : ‹MeasurableSpace F› = extChartAtMeasurableSpaceE (E := F) :=
    BorelSpace.measurable_eq.trans extChartAtBorelSpaceE.measurable_eq.symm
  have hmeas : @Measurable F F extChartAtMeasurableSpaceE _ (ContinuousLinearEquiv.refl ℝ F) := by
    change @Measurable F F extChartAtMeasurableSpaceE _ id
    rw [hm_eq]
    exact measurable_id
  have hmap_s := congrArg (fun ν : Measure F ↦ ν s) hmap
  rw [Measure.map_apply hmeas hs, ContinuousLinearEquiv.coe_refl', preimage_id] at hmap_s
  rw [chartRiemannianVolume_apply α hs]
  have himage : extChartAt 𝓘(ℝ, F) α '' (s ∩ (extChartAt 𝓘(ℝ, F) α).source) = s := by simp
  rw [himage]
  have hgram : ∀ x : F, Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α x =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α α := fun x ↦ by
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      TangentBundle.symmL_model_space]
    rfl
  have hconst : ∀ y ∈ s,
      ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α ((extChartAt 𝓘(ℝ, F) α).symm y)) =
        ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α) := fun y _ ↦ by
    rw [chartVolumeDensity_def, chartVolumeDensity_def, hgram]
  have hs' : @MeasurableSet F extChartAtMeasurableSpaceE s := hm_eq ▸ hs
  rw [setLIntegral_congr_fun hs' hconst, setLIntegral_const, hmap_s, smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  have hpos : 0 < chartVolumeDensity (I := 𝓘(ℝ, F)) α α :=
    chartVolumeDensity_pos α (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) α)
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

end EuclideanHelpers

section CompactWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private def rot2dLinear (t : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cos t * x.ofLp 0 - Real.sin t * x.ofLp 1,
        Real.sin t * x.ofLp 0 + Real.cos t * x.ofLp 1]
    map_add' x y := by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' c x := by
      ext i
      fin_cases i <;> simp <;> ring }

private lemma norm_rot2dLinear (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2dLinear t x‖ = ‖x‖ := by
  have hsq : ‖rot2dLinear t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (Real.cos t * x.ofLp 0 - Real.sin t * x.ofLp 1) ^ 2 +
        (Real.sin t * x.ofLp 0 + Real.cos t * x.ofLp 1) ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (Real.sin_sq_add_cos_sq t)
  nlinarith [norm_nonneg (rot2dLinear t x), norm_nonneg x]

private def rot2dEquiv (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := rot2dLinear t
      norm_map' := norm_rot2dLinear t }
    (fun y ↦ ⟨rot2dLinear (-t) y, by
      ext i
      fin_cases i
      · change Real.cos t * (Real.cos (-t) * y.ofLp 0 - Real.sin (-t) * y.ofLp 1) -
            Real.sin t * (Real.sin (-t) * y.ofLp 0 + Real.cos (-t) * y.ofLp 1) = y.ofLp 0
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (y.ofLp 0) * Real.sin_sq_add_cos_sq t
      · change Real.sin t * (Real.cos (-t) * y.ofLp 0 - Real.sin (-t) * y.ofLp 1) +
            Real.cos t * (Real.sin (-t) * y.ofLp 0 + Real.cos (-t) * y.ofLp 1) = y.ofLp 1
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (y.ofLp 1) * Real.sin_sq_add_cos_sq t⟩)

/-- Unit-speed rotation vector field on the unit circle `S¹ = Metric.sphere (0 : ℝ²) 1`,
constructed smoothly from the height gradients `p₀ ∇h₁ - p₁ ∇h₀`. -/
@[expose] def circleRotationField (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentSpace (𝓡 1) p :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  inner ℝ e₀ (p : EuclideanSpace ℝ (Fin 2)) •
      Manifold.mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ e₁ (q : EuclideanSpace ℝ (Fin 2))) p -
    inner ℝ e₁ (p : EuclideanSpace ℝ (Fin 2)) •
      Manifold.mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ e₀ (q : EuclideanSpace ℝ (Fin 2))) p

private lemma mvfderiv_coe_circleRotationField (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) p
        (circleRotationField p) =
      inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 2)) •
          EuclideanSpace.single 1 (1 : ℝ) -
        inner ℝ (EuclideanSpace.single 1 (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 2)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
  dsimp only [circleRotationField]
  rw [map_sub, map_smul, map_smul,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
  module

private lemma contMDiff_circleRotationField :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨p, circleRotationField p⟩ :
          TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hh₀ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ e₀ (q : EuclideanSpace ℝ (Fin 2))) :=
    ((innerSL ℝ e₀).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1))).of_le le_top
  have hh₁ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ e₁ (q : EuclideanSpace ℝ (Fin 2))) :=
    ((innerSL ℝ e₁).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1))).of_le le_top
  have hg₀ : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨q, Manifold.mgradient (𝓡 1)
          (fun r : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            inner ℝ e₀ (r : EuclideanSpace ℝ (Fin 2))) q⟩ :
          TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞) (by simpa using hh₀)
  have hg₁ : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨q, Manifold.mgradient (𝓡 1)
          (fun r : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            inner ℝ e₁ (r : EuclideanSpace ℝ (Fin 2))) q⟩ :
          TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞) (by simpa using hh₁)
  exact (hh₀.smul_section hg₁).sub_section (hh₁.smul_section hg₀)

/-- **Witness 1**: On the compact unit circle `S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`circleRotationField` is a complete Killing field of constant unit norm `1`, its flow is rigid
rotation (so `flowOf X (2 * π) p = p` and every orbit is a geodesic), and it satisfies Poincaré
recurrence on every nonempty open set. -/
theorem exists_compact_killingFlow_witness :
    ∃ (X : Π p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, TangentSpace (𝓡 1) p),
      IsKillingField (𝓡 1) X ∧
      IsCompleteVectorField X ∧
      (∀ p, ‖X p‖ = 1) ∧
      (∀ p, IsGeodesicCurve (𝓡 1) (fun t ↦ flowOf X t p)) ∧
      (∀ p, flowOf X (2 * Real.pi) p = p) ∧
      (∀ (t : ℝ) (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
        IsOpen U → U.Nonempty →
        ∃ p ∈ U, ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * t) p ∈ U) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h00 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp
  have h11 : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by simp
  have h01 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  have h10 : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  have hnorm_X : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖circleRotationField p‖ = 1 := fun p ↦ by
    have hsq : ‖circleRotationField p‖ ^ 2 = 1 := by
      rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_circleRotationField,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      have hp : inner ℝ e₀ (p : EuclideanSpace ℝ (Fin 2)) ^ 2 +
          inner ℝ e₁ (p : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 := by
        have hnp : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [norm_eq_of_mem_sphere p, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hnp
        simpa [Fin.sum_univ_two, e₀, e₁, EuclideanSpace.inner_single_left, Real.norm_eq_abs,
          sq_abs] using hnp
      dsimp only [e₀, e₁] at hp; linarith
    nlinarith [norm_nonneg (circleRotationField p)]
  have hflow_eq : ∀ (t : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      flowOf circleRotationField t p = rot2dEquiv t • p := by
    intro t p
    let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun s ↦ rot2dEquiv s • p
    have hcoe_formula : ∀ r : ℝ, (γ r : EuclideanSpace ℝ (Fin 2)) =
        (Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
          Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₀ +
        (Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
          Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₁ := fun r ↦ by
      rw [LinearIsometryEquiv.coe_smul_unitSphere]
      ext i; change (rot2dLinear r (p : EuclideanSpace ℝ (Fin 2))).ofLp i = _
      dsimp only [rot2dLinear, LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i <;> simp [e₀, e₁]
    have hγ_curve : IsMIntegralCurve γ circleRotationField := fun s ↦ by
      have hdiff_coe : HasDerivAt (fun r : ℝ ↦ (γ r : EuclideanSpace ℝ (Fin 2)))
          (mvfderiv (𝓡 1)
            ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) (γ s)
            (circleRotationField (γ s))) s := by
        rw [show (fun r : ℝ ↦ (γ r : EuclideanSpace ℝ (Fin 2))) = fun r ↦
          (Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
            Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₀ +
          (Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
            Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₁ from
          funext hcoe_formula]
        have hd0 : HasDerivAt (fun r : ℝ ↦
            Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
              Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1)
            (-Real.sin s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
              Real.cos s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) s :=
          ((Real.hasDerivAt_cos s).mul_const _).sub ((Real.hasDerivAt_sin s).mul_const _)
        have hd1 : HasDerivAt (fun r : ℝ ↦
            Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
              Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1)
            (Real.cos s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
              Real.sin s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) s := by
          convert ((Real.hasDerivAt_sin s).mul_const ((p : EuclideanSpace ℝ (Fin 2)).ofLp 0)).add
            ((Real.hasDerivAt_cos s).mul_const ((p : EuclideanSpace ℝ (Fin 2)).ofLp 1)) using 1
          ring
        convert (hd0.smul_const e₀).add (hd1.smul_const e₁) using 1
        rw [mvfderiv_coe_circleRotationField]
        ext i
        have hg0 : (γ s : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
            Real.cos s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
              Real.sin s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 := by
          rw [hcoe_formula s]; simp [e₀, e₁]
        have hg1 : (γ s : EuclideanSpace ℝ (Fin 2)).ofLp 1 =
            Real.sin s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
              Real.cos s * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 := by
          rw [hcoe_formula s]; simp [e₀, e₁]
        fin_cases i <;>
          simp [EuclideanSpace.inner_single_left, hg0, hg1, e₀, e₁]; ring
      have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓡 1) ω γ := by
        have hcoe_smooth : ContDiff ℝ ω (fun r : ℝ ↦ (γ r : EuclideanSpace ℝ (Fin 2))) := by
          rw [show (fun r : ℝ ↦ (γ r : EuclideanSpace ℝ (Fin 2))) = fun r ↦
            (Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 -
              Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₀ +
            (Real.sin r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
              Real.cos r * (p : EuclideanSpace ℝ (Fin 2)).ofLp 1) • e₁ from
            funext hcoe_formula]
          exact (((Real.contDiff_cos.mul contDiff_const).sub
            (Real.contDiff_sin.mul contDiff_const)).smul contDiff_const).add
            (((Real.contDiff_sin.mul contDiff_const).add
              (Real.contDiff_cos.mul contDiff_const)).smul contDiff_const)
        exact hcoe_smooth.contMDiff.codRestrict_sphere (n := 1) fun r ↦ (γ r).property
      have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 1) γ s := (hγ_smooth s).mdifferentiableAt (by simp)
      have hvel_eq : curveVelocity (𝓡 1) γ s = circleRotationField (γ s) := by
        apply injective_mvfderiv_subtypeVal_sphere (γ s)
        have hcomp := hasDerivAt_comp_curve
          ((contMDiff_coe_sphere (n := 1) (m := 1)).mdifferentiableAt (by simp))
          (hasMFDerivAt_curveVelocity hmd)
        exact hcomp.unique hdiff_coe
      rw [← hvel_eq]
      exact hasMFDerivAt_curveVelocity hmd
    have h1 : ContMDiff (𝓡 1) (𝓡 1).tangent 1
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (⟨q, circleRotationField q⟩ :
            TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
      contMDiff_circleRotationField.of_le (by simp)
    have h0_eq : γ 0 = p := by
      ext i
      rw [hcoe_formula 0]
      fin_cases i <;> simp [Real.cos_zero, Real.sin_zero, e₀, e₁]
    simpa only [h0_eq] using flowOf_eq_of_isMIntegralCurve h1 hγ_curve t
  have hKill : IsKillingField (𝓡 1) circleRotationField := by
    refine isKillingField_of_eventually_norm_mfderiv_flowOf contMDiff_circleRotationField
      fun x u ↦ Eventually.of_forall fun t ↦ ?_
    have heq_fun : flowOf circleRotationField t =
        (LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 1) (k := 1) (rot2dEquiv t)) := by
      ext p
      rw [hflow_eq, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply]
    rw [heq_fun]
    exact (LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 1) (k := 1)
      (rot2dEquiv t)).norm_mfderiv x u
  refine ⟨circleRotationField, hKill,
    isCompleteVectorField_of_compactSpace (contMDiff_circleRotationField.of_le (by simp)),
    hnorm_X, fun p ↦ ?_, fun p ↦ ?_, fun t U hU hne ↦ ?_⟩
  · have hcomplete := isCompleteVectorField_of_compactSpace
      (contMDiff_circleRotationField.of_le (by simp))
    have hcurve : IsMIntegralCurve (fun t ↦ flowOf circleRotationField t p) circleRotationField :=
      fun t ↦ ((isMIntegralCurveOn_flowOf (contMDiff_circleRotationField.of_le (by simp))
        p).isMIntegralCurveAt (by simp [hcomplete.mem_flowDomain])).hasMFDerivAt
    exact hKill.isGeodesicCurve_of_isMIntegralCurve hnorm_X hcurve
  · rw [hflow_eq]
    ext i
    rw [LinearIsometryEquiv.coe_smul_unitSphere]
    change (rot2dLinear (2 * Real.pi) (p : EuclideanSpace ℝ (Fin 2))).ofLp i =
      (p : EuclideanSpace ℝ (Fin 2)).ofLp i
    fin_cases i <;> simp [rot2dLinear, Real.cos_two_pi, Real.sin_two_pi]
  · exact hKill.exists_mem_frequently_flowOf_mem_of_isOpen_of_compactSpace t hU hne

end CompactWitness

section IncompleteWitness

open scoped TauCeti

/-- The open unit disk in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def openUnitDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

local instance instIsContRiemEuclideanTwo :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)

/-- **Witness 2**: Restricting the constant unit field `e₀` to `openUnitDisk` gives a nonzero
Killing field on an open Riemannian submanifold that has finite Riemannian volume yet is NOT
complete (`¬ IsCompleteVectorField`), while its flow at `t = 1 / 2` is defined on an open
neighborhood of `0` and restricts there to a local Riemannian isometry. -/
theorem exists_incomplete_killingFlow_witness :
    let X₀ : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
      fun x ↦ (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 0 (1 : ℝ))
    let X : Π x : openUnitDisk, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : openUnitDisk → EuclideanSpace ℝ (Fin 2)) X₀
    let x₀ : openUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X ∧
      ‖X x₀‖ = 1 ∧
      ¬ IsCompleteVectorField X ∧
      IsFiniteMeasure (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) openUnitDisk) ∧
      ((1 / 2 : ℝ), x₀) ∈ flowDomain X ∧
      ∃ V : Opens openUnitDisk, x₀ ∈ V ∧
        (∀ y ∈ V, ((1 / 2 : ℝ), y) ∈ flowDomain X) ∧
        IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : V ↦ flowOf X (1 / 2) y) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let X₀ : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm v₀
  let ι : openUnitDisk → EuclideanSpace ℝ (Fin 2) := Subtype.val
  let X : Π x : openUnitDisk, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι X₀
  let x₀ : openUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hv₀_norm : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
  have hι_iso : IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι := isLocalRiemannianIsometry_subtypeVal openUnitDisk
  have hX₀ : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X₀ :=
    isKillingField_const_innerProductSpace v₀
  have hX : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X := hX₀.restrictOpen openUnitDisk
  have hnorm : ‖X x₀‖ = 1 := by
    have hsq : ‖X x₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hι_iso.inner_mfderiv x₀, hι_iso.mfderiv_apply_mpullback]
      change inner ℝ v₀ v₀ = 1; rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
    nlinarith [norm_nonneg (X x₀)]
  have hnot_comp : ¬ IsCompleteVectorField X := by
    intro hcomp
    have hX1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      ι (flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) X t x₀)
    have hγ_curve : IsMIntegralCurve γ X₀ := fun t ↦ by
      have hmt : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun s ↦ flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) X s x₀) t :=
        mdifferentiableAt_flowOf hX1 (hcomp.mem_flowDomain t x₀)
      have hvel := curveVelocity_flowOf hX1 (hcomp.mem_flowDomain t x₀)
      have hcomp_deriv := (hι_iso.mdifferentiableAt _).hasMFDerivAt.comp t
        (hasMFDerivAt_curveVelocity hmt)
      refine hcomp_deriv.congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_
      have hmf := hι_iso.mfderiv_apply_mpullback X₀ (flowOf X t x₀)
      change mfderiv (𝓡 2) (𝓡 2) ι (flowOf X t x₀) (X (flowOf X t x₀)) = X₀ (γ t) at hmf
      change mfderiv (𝓡 2) (𝓡 2) ι (flowOf X t x₀)
          (((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity (𝓡 2) (fun s ↦ flowOf X s x₀) t)) r) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X₀ (γ t))) r
      rw [hvel, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
      change mfderiv (𝓡 2) (𝓡 2) ι (flowOf X t x₀) (r • X (flowOf X t x₀)) = r • X₀ (γ t)
      rw [map_smul, hmf]
    have hγ_eq : ∀ t : ℝ, γ t = t • v₀ := fun t ↦ by
      have hX₀1 : CMDiff 1 (T% X₀) := hX₀.contMDiff.of_le (by simp)
      have heq := flowOf_eq_of_isMIntegralCurve hX₀1 hγ_curve t
      rw [show γ 0 = (0 : EuclideanSpace ℝ (Fin 2)) by simp [γ, x₀, ι],
        flowOf_const_innerProductSpace, zero_add] at heq
      exact heq.symm
    have hlt : ‖γ 1‖ < 1 := by
      simpa only [openUnitDisk, Opens.mem_mk, Metric.mem_ball, dist_zero_right, γ, ι] using
        (flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) X 1 x₀).property
    rw [hγ_eq 1, one_smul, hv₀_norm] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  have hfin : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) openUnitDisk) := by
    refine ⟨?_⟩
    rw [riemannianVolume_open_eq openUnitDisk Set.univ,
      riemannianVolume_innerProductSpace_eq_volume, Subtype.coe_image_univ]
    exact measure_ball_lt_top
  have hhalf : ((1 / 2 : ℝ), x₀) ∈ flowDomain X := by
    let δ : ℝ → openUnitDisk := fun t ↦ if ht : |t| < 1 then
      ⟨t • v₀, by simpa [openUnitDisk, norm_smul, hv₀_norm] using ht⟩ else x₀
    have hδ_curve : IsMIntegralCurveOn δ X (Ioo (-1) 1) := fun t ht ↦ by
      have hsub : (fun s : ℝ ↦ (δ s : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 t] fun s ↦ s • v₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        simp [δ, abs_lt.2 hs]
      have hderiv_coe : HasDerivAt (fun s : ℝ ↦ (δ s : EuclideanSpace ℝ (Fin 2))) v₀ t := by
        refine HasDerivAt.congr_of_eventuallyEq ?_ hsub
        simpa using (hasDerivAt_id t).smul_const v₀
      have hderiv_U : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) δ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (δ t))) := by
        refine ⟨(continuousAt_codRestrict_iff _).2 hderiv_coe.continuousAt, ?_⟩
        have hchart : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) t δ =ᶠ[𝓝 t]
            fun s ↦ s • v₀ := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          change (δ s : EuclideanSpace ℝ (Fin 2)) = s • v₀
          simp [δ, abs_lt.2 hs]
        have hf : HasDerivAt (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) t δ)
            v₀ t := by
          refine HasDerivAt.congr_of_eventuallyEq ?_ hchart
          simpa using (hasDerivAt_id t).smul_const v₀
        refine hf.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun r ↦ ?_)
        have hmf := congrArg (NormedSpace.fromTangentSpace (ι (δ t)))
          (hι_iso.mfderiv_apply_mpullback X₀ (δ t))
        change NormedSpace.fromTangentSpace (ι (δ t))
            (mfderiv (𝓡 2) (𝓡 2) ι (δ t) (X (δ t))) = v₀ at hmf
        rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmf
        have hcast : ∀ w : TangentSpace (𝓡 2) (δ t),
            tangentSpaceCastModel (𝓡 2) (δ t) w =
              NormedSpace.fromTangentSpace (ι (δ t)) (tangentSpaceOpenEquiv (δ t) w) := fun w ↦ by
          rw [tangentSpaceOpenEquiv_apply]; rfl
        rw [ContinuousLinearMap.toSpanSingleton_apply]
        change r • v₀ = tangentSpaceCastModel (𝓡 2) (δ t) (r • X (δ t))
        rw [hcast, map_smul, map_smul, hmf]
      exact hderiv_U.hasMFDerivWithinAt
    rw [mem_flowDomain]
    exact hδ_curve.subset_maximalIntegralCurveInterval (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
      (by simp [δ, x₀]) (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)
  exact ⟨hX, hnorm, hnot_comp, hfin, hhalf,
    hX.exists_isOpen_isLocalRiemannianIsometry_flowOf hhalf⟩

end IncompleteWitness

section NonCompactWitness

local instance instIsContRiemEuclideanTwoNonCompact :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)

/-- **Witness 3 (Non-compact sharpness of Poincaré recurrence)**: on flat
`EuclideanSpace ℝ (Fin 2)`, the constant unit translation field `e₀` is a complete Killing field and
`Metric.ball 0 1` is a nonempty open set of positive Riemannian volume, yet
`EuclideanSpace ℝ (Fin 2)` is non-compact, has infinite total Riemannian volume, and no point of
`Metric.ball 0 1` returns to `Metric.ball 0 1` under `t = 2` (or infinitely often under `t = 1`).
-/
theorem exists_noncompact_killingFlow_no_recurrence_witness :
    ∃ (X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (U : Set (EuclideanSpace ℝ (Fin 2))),
      IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X ∧ IsCompleteVectorField X ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) ∧
      riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) Set.univ = ⊤ ∧
      IsOpen U ∧ U.Nonempty ∧
      0 < riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) U ∧
      (∀ x ∈ U, ∀ n : ℕ, 0 < n → flowOf X ((n : ℝ) * 2) x ∉ U) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ¬ ∃ᶠ n : ℕ in atTop, flowOf X ((n : ℝ) * 1) x ∈ U) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm v₀
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hv₀_norm : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
  refine ⟨X, U, isKillingField_const_innerProductSpace v₀,
    isCompleteVectorField_const_innerProductSpace v₀, not_compactSpace_iff.mpr inferInstance, ?_,
    Metric.isOpen_ball, ⟨0, Metric.mem_ball_self one_pos⟩,
    Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self one_pos⟩, ?_, ?_⟩
  · rw [riemannianVolume_innerProductSpace_eq_volume, measure_univ_of_isAddLeftInvariant volume]
  · intro x hxU n hn
    rw [flowOf_const_innerProductSpace]
    simp only [U, Metric.mem_ball, dist_zero_right] at hxU ⊢
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnorm_shift : ‖((n : ℝ) * 2) • v₀‖ = (n : ℝ) * 2 := by
      rw [norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_le_norm_add (((n : ℝ) * 2) • v₀) x
    rw [add_comm] at htri; linarith
  · intro x hfreq
    rw [Nat.frequently_atTop_iff_infinite] at hfreq
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
    obtain ⟨n, hn, hnN⟩ := hfreq.exists_gt N
    have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hnN
    have hnorm_shift : ‖((n : ℝ) * 1) • v₀‖ = (n : ℝ) := by
      rw [mul_one, norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    change flowOf X ((n : ℝ) * 1) x ∈ U at hn
    rw [flowOf_const_innerProductSpace] at hn
    simp only [U, Metric.mem_ball, dist_zero_right] at hn
    have htri := norm_sub_le_norm_add (((n : ℝ) * 1) • v₀) x
    rw [add_comm] at htri; linarith

end NonCompactWitness

end TauCeti.Manifold

end
