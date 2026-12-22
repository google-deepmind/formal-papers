/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Smooth Minkowski Gauges, Supporting Hyperplanes, and Reflexive Projections

This module develops four reusable pillars of smooth convex geometry and reflexive weak
compactness on real normed and Hilbert spaces, building directly on `TauCeti.subdifferential`,
Rockafellar's differentiability theorem (`TauCeti.gradient_toReal_eq_of_mem_subdifferential` and
`TauCeti.gradient_toReal_mem_subdifferential`), Mathlib's Minkowski `gauge`, and
`TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded`:

1. **Open-set subdifferential singleton theorem for differentiable convex functions**:
   bridges `TauCeti.subdifferential (innerₗ E)` to `gradient f x` on `Set.univ` and on open convex
   domains `U` (extended by `⊤` off `U`), together with sharpness witnesses (`‖·‖` at `0`, whose
   subdifferential is `Metric.closedBall 0 1`, and `id` restricted to `Set.Ioi 0` at `0 ∉ Set.Ioi 0`
   whose subdifferential is `∅`).
2. **Closedness of continuous linear images of bounded closed convex sets in reflexive and Hilbert
   spaces**: transfers weak compactness in reflexive spaces along weak-to-weak continuity of
   continuous linear maps (`WeakSpace.map`) and specializes to Hilbert spaces and orthogonal
   projections (`Submodule.orthogonalProjectionOnto`, `Submodule.starProjection`).
3. **Smooth-boundary convex sets and Minkowski gauge supporting hyperplane calculus**:
   introduces `TauCeti.HasDifferentiableBoundary`, `TauCeti.IsSupportingNormal`,
   `TauCeti.supportingHyperplaneOfNormal`, `TauCeti.IsSupportingHyperplaneAt`, and
   `TauCeti.supportingHyperplaneAt`, proves Euler's homogeneity identity
   `⟪gradient (gauge A) x, x⟫_ℝ = gauge A x`, uniqueness of the supporting normal and supporting
   hyperplane at every boundary point `x ∈ frontier A`, disjointness of the translated supporting
   hyperplane from `interior A` and `H + interior A`, and the exact secant-line characterization
   of `supportingHyperplaneAt A x` as the set of directions whose affine line through `x` misses
   `interior A`.
4. **Non-vacuity and canonical witnesses**: verifies `HasDifferentiableBoundary` for the closed
   unit ball `Metric.closedBall (0 : E) 1` in any real Hilbert space, computes its gauge gradient
   `‖x‖⁻¹ • x` for `x ≠ 0`, and identifies `supportingHyperplaneAt (Metric.closedBall 0 1) x`
   with `(Submodule.span ℝ {x})ᗮ` at every unit vector `x`, alongside negative witnesses showing
   the non-triviality of `HasDifferentiableBoundary` and `IsSupportingNormal`.

## Main declarations

* `TauCeti.mem_subdifferential_innerₗ_coe_iff`, `TauCeti.mem_subdifferential_innerₗ_ite_iff`,
  `TauCeti.subdifferential_innerₗ_coe_eq_singleton_gradient`,
  `TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_gradient`,
  `TauCeti.subdifferential_innerₗ_ite_eq_singleton_gradient`,
  `TauCeti.mem_subdifferential_innerₗ_ite_iff_eq_gradient`,
  `TauCeti.subdifferential_innerₗ_coe_eq_singleton_gradient_of_contDiffOn`,
  `TauCeti.subdifferential_innerₗ_norm_zero`,
  `TauCeti.subdifferential_innerₗ_ite_Ioi_zero_empty`.
* `TauCeti.isClosed_image_continuousLinearMap_of_isBounded_of_isClosed_of_convex`,
  `TauCeti.isClosed_image_continuousLinearMap_hilbert`,
  `TauCeti.isClosed_orthogonalProjectionOnto_image_of_isBounded_of_isClosed_of_convex`,
  `TauCeti.isClosed_starProjection_image_of_isBounded_of_isClosed_of_convex`.
* `TauCeti.HasDifferentiableBoundary`, `TauCeti.hasDifferentiableBoundary_def`,
  `TauCeti.IsSupportingNormal`, `TauCeti.isSupportingNormal_iff`,
  `TauCeti.supportingHyperplaneOfNormal`, `TauCeti.mem_supportingHyperplaneOfNormal_iff`,
  `TauCeti.IsSupportingHyperplaneAt`, `TauCeti.isSupportingHyperplaneAt_iff_exists`,
  `TauCeti.supportingHyperplaneAt`, `TauCeti.mem_supportingHyperplaneAt_iff`.
* `TauCeti.convexOn_gauge_of_zero_mem_interior`, `TauCeti.isSupportingNormal_iff_eq_gradient`,
  `TauCeti.inner_gradient_gauge_self`, `TauCeti.inner_gradient_gauge_self_of_mem_frontier`,
  `TauCeti.gradient_gauge_ne_zero_of_mem_frontier`, `TauCeti.isSupportingHyperplaneAt_iff`,
  `TauCeti.existsUnique_isSupportingHyperplaneAt`,
  `TauCeti.supportingHyperplane_translate_disjoint_interior`,
  `TauCeti.addSubgroup_add_singleton_inter_add_eq_empty_iff`,
  `TauCeti.submodule_add_singleton_inter_add_eq_empty_iff`,
  `TauCeti.supportingHyperplane_translate_disjoint_add_interior`,
  `TauCeti.exists_mem_span_add_inter_interior_of_not_mem`,
  `TauCeti.supportingHyperplaneAt_eq_setOf_disjoint_span`.
* `TauCeti.hasDifferentiableBoundary_closedBall_one`, `TauCeti.gradient_gauge_closedBall_one`,
  `TauCeti.supportingHyperplaneAt_closedBall_one`,
  `TauCeti.exists_not_isSupportingNormal_closedBall_one`,
  `TauCeti.not_hasDifferentiableBoundary_unitSquare`.

## References

* Gustave Bainier, Benoit Marx, Jean-Christophe Ponsart, *Orthogonal Projection of Convex Sets
  with a Differentiable Boundary*, arXiv:2302.08937 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped Pointwise InnerProductSpace

namespace TauCeti

/-! ### Open-set subdifferential singleton theorem for differentiable convex functions -/

section InnerSubdifferential

section InnerProductBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership in `subdifferential (innerₗ E)` for a real-valued function `f : E → ℝ` coerced to
`EReal` is equivalent to the inner-product subgradient inequality `f x + ⟪z, y - x⟫_ℝ ≤ f y`. -/
theorem mem_subdifferential_innerₗ_coe_iff {f : E → ℝ} {x z : E} :
    z ∈ subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x ↔
      ∀ y : E, f x + ⟪z, y - x⟫_ℝ ≤ f y := by
  rw [mem_subdifferential_coe_iff (innerₗ E) f]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Membership in `subdifferential (innerₗ E)` at `x ∈ U` for `f : E → ℝ` extended by `⊤` off `U`
is equivalent to the inner-product subgradient inequality on `U`. -/
theorem mem_subdifferential_innerₗ_ite_iff {U : Set E} [DecidablePred (· ∈ U)] {f : E → ℝ}
    {x z : E} (hx : x ∈ U) :
    z ∈ subdifferential (innerₗ E) (fun y ↦ if y ∈ U then (f y : EReal) else ⊤) x ↔
      ∀ y ∈ U, f x + ⟪z, y - x⟫_ℝ ≤ f y := by
  rw [mem_subdifferential_ite_iff (innerₗ E) hx]
  refine forall₂_congr fun y _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- On any real inner product space, the inner-product subdifferential of the norm `‖·‖` at the
origin equals the closed unit ball `Metric.closedBall 0 1`. -/
theorem subdifferential_innerₗ_norm_zero :
    subdifferential (innerₗ E) (fun y : E ↦ (‖y‖ : EReal)) 0 = Metric.closedBall 0 1 := by
  ext z
  rw [mem_subdifferential_innerₗ_coe_iff, mem_closedBall_zero_iff]
  constructor
  · intro hz
    have hself := hz z
    simp only [norm_zero, zero_add, sub_zero, real_inner_self_eq_norm_sq] at hself
    rcases eq_or_ne ‖z‖ 0 with h0 | hne
    · rw [h0]; exact zero_le_one
    · have hpos : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' hne
      nlinarith
  · intro hz y
    simp only [norm_zero, zero_add, sub_zero]
    calc
      ⟪z, y⟫_ℝ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg y)
      _ = ‖y‖ := one_mul ‖y‖

end InnerProductBasic

section HilbertSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A vector `z` is an inner-product subgradient of a globally convex function `f : E → ℝ` at a
point `x` where `f` is Fréchet differentiable if and only if `z = gradient f x`. -/
theorem mem_subdifferential_innerₗ_coe_iff_eq_gradient {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x z : E} (hdiff : DifferentiableAt ℝ f x) :
    z ∈ subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x ↔ z = gradient f x := by
  have htoReal : (fun y ↦ ((f y : EReal)).toReal) = f := funext fun _ ↦ EReal.toReal_coe _
  constructor
  · intro hz
    have hdom : ∀ᶠ y in 𝓝 x, (f y : EReal) ≠ ⊤ :=
      Eventually.of_forall fun y ↦ EReal.coe_ne_top (f y)
    have hgrad := gradient_toReal_eq_of_mem_subdifferential hz hdom (htoReal.symm ▸ hdiff)
    simpa only [htoReal] using hgrad.symm
  · rintro rfl
    rw [mem_subdifferential_innerₗ_coe_iff]
    intro y
    linarith [hf.inner_gradient_sub_le hdiff y]

/-- For a globally convex function `f : E → ℝ` on a real Hilbert space, if `f` is differentiable
at `x`, then `subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x = {gradient f x}`. -/
theorem subdifferential_innerₗ_coe_eq_singleton_gradient {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hdiff : DifferentiableAt ℝ f x) :
    subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x = {gradient f x} := by
  ext z
  exact mem_subdifferential_innerₗ_coe_iff_eq_gradient hf hdiff

/-- On a real Hilbert space, if `f : E → ℝ` is convex on an open set `U`, `x ∈ U`, and `f` is
differentiable at `x`, then a vector `z` is an inner-product subgradient at `x` of the extension
of `f` by `⊤` off `U` if and only if `z = gradient f x`. -/
theorem mem_subdifferential_innerₗ_ite_iff_eq_gradient {U : Set E} [DecidablePred (· ∈ U)]
    {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x z : E} (hx : x ∈ U)
    (hdiff : DifferentiableAt ℝ f x) :
    z ∈ subdifferential (innerₗ E) (fun y ↦ if y ∈ U then (f y : EReal) else ⊤) x ↔
      z = gradient f x := by
  let g : E → EReal := fun y ↦ if y ∈ U then (f y : EReal) else ⊤
  have heq : (fun y ↦ (g y).toReal) =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [g, hy]
  have hdiff_g : DifferentiableAt ℝ (fun y ↦ (g y).toReal) x := hdiff.congr_of_eventuallyEq heq
  have hgrad_eq : gradient (fun y ↦ (g y).toReal) x = gradient f x := heq.gradient_eq
  constructor
  · intro hz
    have hdom : ∀ᶠ y in 𝓝 x, g y ≠ ⊤ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [g, hy]
    have hgrad := gradient_toReal_eq_of_mem_subdifferential hz hdom hdiff_g
    exact (hgrad_eq ▸ hgrad).symm
  · rintro rfl
    have hepi : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hf
    have hbot : ∀ y, g y ≠ ⊥ := fun y ↦ ite_ne_bot y
    have hx_ne : g x ≠ ⊤ := by simp [g, hx]
    have hmem := gradient_toReal_mem_subdifferential hepi hbot hx_ne hdiff_g
    rwa [hgrad_eq] at hmem

/-- Open-set subdifferential singleton theorem: if `f : E → ℝ` is convex on an open set `U` in a
real Hilbert space, `x ∈ U`, and `f` is differentiable at `x`, then the inner-product
subdifferential at `x` of `f` extended by `⊤` off `U` is `{gradient f x}`. -/
theorem subdifferential_innerₗ_ite_eq_singleton_gradient {U : Set E} [DecidablePred (· ∈ U)]
    {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hdiff : DifferentiableAt ℝ f x) :
    subdifferential (innerₗ E) (fun y ↦ if y ∈ U then (f y : EReal) else ⊤) x =
      {gradient f x} := by
  ext z
  exact mem_subdifferential_innerₗ_ite_iff_eq_gradient hf hU hx hdiff

/-- If `f : E → ℝ` is globally convex on a real Hilbert space and `C¹` on an open set `U`, then
at every `x ∈ U` its inner-product subdifferential is the singleton `{gradient f x}`. -/
theorem subdifferential_innerₗ_coe_eq_singleton_gradient_of_contDiffOn {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hU : IsOpen U) (hC1 : ContDiffOn ℝ 1 f U) {x : E} (hx : x ∈ U) :
    subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x = {gradient f x} :=
  subdifferential_innerₗ_coe_eq_singleton_gradient hf
    ((hC1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))

/-- Sharpness witness for the open-set hypothesis `x ∈ U`: on `ℝ`, extending `id` by `⊤` off
`Set.Ioi 0` yields an empty inner-product subdifferential at `0 ∉ Set.Ioi 0`. -/
theorem subdifferential_innerₗ_ite_Ioi_zero_empty :
    subdifferential (innerₗ ℝ)
      (fun y : ℝ ↦ if y ∈ Set.Ioi (0 : ℝ) then (y : EReal) else ⊤) 0 = ∅ := by
  apply subdifferential_eq_empty_of_eq_top
  simp

end HilbertSubdiff

end InnerSubdifferential

/-! ### Closedness of continuous linear images in reflexive and Hilbert spaces -/

section ReflexiveClosedImage

/-- In a reflexive real seminormed space `E`, the image of every bounded, closed, convex set `K`
under any continuous linear map `T : E →L[ℝ] F` into a real normed space `F` is closed. -/
theorem isClosed_image_continuousLinearMap_of_isBounded_of_isClosed_of_convex
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (T : E →L[ℝ] F) {K : Set E}
    (hK_bdd : IsBounded K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed (T '' K) := by
  have hcomp_E : IsCompact (toWeakSpace ℝ E '' K) :=
    isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hK_closed hK_conv hK_bdd
  have hcomp_F : IsCompact (WeakSpace.map T '' (toWeakSpace ℝ E '' K)) :=
    hcomp_E.image (WeakSpace.map T).continuous
  have himg : WeakSpace.map T '' (toWeakSpace ℝ E '' K) = toWeakSpace ℝ F '' (T '' K) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himg] at hcomp_F
  have hclosed_weak : IsClosed (toWeakSpace ℝ F '' (T '' K)) := hcomp_F.isClosed
  have hconv_img : Convex ℝ (T '' K) := hK_conv.linear_image T.toLinearMap
  have hcl_eq : closure (T '' K) = T '' K := by
    apply Set.image_injective.mpr (toWeakSpace ℝ F).injective
    rw [hconv_img.toWeakSpace_closure ℝ, hclosed_weak.closure_eq]
  exact closure_eq_iff_isClosed.mp hcl_eq

/-- In a real Hilbert space `E`, the image of every bounded, closed, convex set `K` under any
continuous linear map `T : E →L[ℝ] F` into a real normed space `F` is closed. -/
theorem isClosed_image_continuousLinearMap_hilbert
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {K : Set E}
    (hK_bdd : IsBounded K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed (T '' K) :=
  isClosed_image_continuousLinearMap_of_isBounded_of_isClosed_of_convex
    surjective_inclusionInDoubleDual_of_innerProductSpace T hK_bdd hK_closed hK_conv

/-- In a real Hilbert space `E`, the orthogonal projection `V.orthogonalProjectionOnto '' K` of
any bounded, closed, convex set `K` onto a subspace `V` admitting orthogonal projection is closed
in `V`. -/
theorem isClosed_orthogonalProjectionOnto_image_of_isBounded_of_isClosed_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] {K : Set E}
    (hK_bdd : IsBounded K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed (V.orthogonalProjectionOnto '' K) :=
  isClosed_image_continuousLinearMap_hilbert V.orthogonalProjectionOnto hK_bdd hK_closed hK_conv

/-- In a real Hilbert space `E`, the ambient orthogonal projection `V.starProjection '' K` of
any bounded, closed, convex set `K` onto a subspace `V` admitting orthogonal projection is closed
in `E`. -/
theorem isClosed_starProjection_image_of_isBounded_of_isClosed_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] {K : Set E}
    (hK_bdd : IsBounded K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed (V.starProjection '' K) :=
  isClosed_image_continuousLinearMap_hilbert V.starProjection hK_bdd hK_closed hK_conv

end ReflexiveClosedImage

/-! ### Smooth-boundary convex sets and Minkowski gauge supporting hyperplane calculus -/

section AlgebraicParallelism

/-- Translating an additive subgroup `H` by `x` misses `S` if and only if it misses `H + S`. -/
theorem addSubgroup_add_singleton_inter_add_eq_empty_iff {E : Type*} [AddCommGroup E]
    (H : AddSubgroup E) (S : Set E) (x : E) :
    ((H : Set E) + {x}) ∩ ((H : Set E) + S) = ∅ ↔ ((H : Set E) + {x}) ∩ S = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    have hy' : y ∈ ((H : Set E) + {x}) ∩ ((H : Set E) + S) :=
      ⟨hy.1, 0, H.zero_mem, y, hy.2, zero_add y⟩
    rw [h] at hy'
    exact hy'
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    rcases hy.1 with ⟨h₁, hh₁, z, hz, hy₁⟩
    rw [Set.mem_singleton_iff] at hz
    rw [hz] at hy₁
    rcases hy.2 with ⟨h₂, hh₂, s, hs, hy₂⟩
    have hs_mem : s ∈ ((H : Set E) + {x}) ∩ S := by
      refine ⟨⟨h₁ - h₂, H.sub_mem hh₁ hh₂, x, Set.mem_singleton x, ?_⟩, hs⟩
      have heq : h₁ + x = h₂ + s := hy₁.trans hy₂.symm
      calc
        h₁ - h₂ + x = (h₁ + x) - h₂ := by abel
        _ = (h₂ + s) - h₂ := by rw [heq]
        _ = s := by abel
    rw [h] at hs_mem
    exact hs_mem

/-- Translating a submodule `H` by `x` misses `S` if and only if it misses `H + S`. -/
theorem submodule_add_singleton_inter_add_eq_empty_iff {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] (H : Submodule R E) (S : Set E) (x : E) :
    ((H : Set E) + {x}) ∩ ((H : Set E) + S) = ∅ ↔ ((H : Set E) + {x}) ∩ S = ∅ :=
  addSubgroup_add_singleton_inter_add_eq_empty_iff H.toAddSubgroup S x

end AlgebraicParallelism

section SmoothGaugeDefs

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `A` of a real normed space has a `C¹`-differentiable boundary (via its Minkowski
gauge) if `gauge A` is `C¹` away from the origin, i.e., `ContDiffOn ℝ 1 (gauge A) {0}ᶜ`. -/
def HasDifferentiableBoundary (A : Set E) : Prop :=
  ContDiffOn ℝ 1 (gauge A) {0}ᶜ

/-- Definitional characterization of `HasDifferentiableBoundary A`. -/
@[simp]
theorem hasDifferentiableBoundary_def (A : Set E) :
    HasDifferentiableBoundary A ↔ ContDiffOn ℝ 1 (gauge A) {0}ᶜ := Iff.rfl

end NormedDefs

section InnerDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `z` is a supporting normal of `A` at `x` if `x ∈ frontier A` and `z` belongs to the
inner-product subdifferential of `gauge A` at `x`. -/
def IsSupportingNormal (A : Set E) (x z : E) : Prop :=
  x ∈ frontier A ∧ z ∈ subdifferential (innerₗ E) (fun y ↦ (gauge A y : EReal)) x

/-- Characterization of `IsSupportingNormal A x z` via the gauge subgradient inequality. -/
theorem isSupportingNormal_iff (A : Set E) (x z : E) :
    IsSupportingNormal A x z ↔
      x ∈ frontier A ∧ ∀ y : E, gauge A x + ⟪z, y - x⟫_ℝ ≤ gauge A y := by
  rw [IsSupportingNormal, mem_subdifferential_innerₗ_coe_iff]

/-- The hyperplane orthogonal to a vector `z`, defined as the kernel of `innerSL ℝ z`. -/
def supportingHyperplaneOfNormal (z : E) : Submodule ℝ E :=
  LinearMap.ker (innerSL ℝ z).toLinearMap

/-- Membership in `supportingHyperplaneOfNormal z` is orthogonality `⟪z, v⟫_ℝ = 0`. -/
@[simp, grind =]
theorem mem_supportingHyperplaneOfNormal_iff (z v : E) :
    v ∈ supportingHyperplaneOfNormal z ↔ ⟪z, v⟫_ℝ = 0 := Iff.rfl

/-- A linear subspace `H` is a supporting hyperplane of `A` at `x` if it is the orthogonal
complement of some supporting normal `z` of `A` at `x`. -/
def IsSupportingHyperplaneAt (A : Set E) (x : E) (H : Submodule ℝ E) : Prop :=
  ∃ z : E, IsSupportingNormal A x z ∧ H = supportingHyperplaneOfNormal z

/-- Definitional characterization of `IsSupportingHyperplaneAt A x H`. -/
theorem isSupportingHyperplaneAt_iff_exists (A : Set E) (x : E) (H : Submodule ℝ E) :
    IsSupportingHyperplaneAt A x H ↔
      ∃ z : E, IsSupportingNormal A x z ∧ H = supportingHyperplaneOfNormal z := Iff.rfl

end InnerDefs

section HilbertDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The canonical supporting hyperplane of `A` at `x`, defined as the hyperplane orthogonal to
`gradient (gauge A) x`. -/
def supportingHyperplaneAt (A : Set E) (x : E) : Submodule ℝ E :=
  supportingHyperplaneOfNormal (gradient (gauge A) x)

/-- Membership in `supportingHyperplaneAt A x` is orthogonality to `gradient (gauge A) x`. -/
@[simp, grind =]
theorem mem_supportingHyperplaneAt_iff (A : Set E) (x v : E) :
    v ∈ supportingHyperplaneAt A x ↔ ⟪gradient (gauge A) x, v⟫_ℝ = 0 := Iff.rfl

end HilbertDefs

end SmoothGaugeDefs

section SmoothGaugeTheory

/-- If `A` is a convex subset of a real topological vector space with `0 ∈ interior A`, then
`gauge A` is globally convex on `Set.univ`. -/
theorem convexOn_gauge_of_zero_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) :
    ConvexOn ℝ Set.univ (gauge A) := by
  have habs : Absorbent ℝ A := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    gauge A (a • x + b • y) ≤ gauge A (a • x) + gauge A (b • y) :=
      gauge_add_le hconv habs (a • x) (b • y)
    _ = a * gauge A x + b * gauge A y := by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Any point of `frontier A` is nonzero when `0 ∈ interior A`. -/
private lemma ne_zero_of_mem_frontier {E : Type*} [TopologicalSpace E] [Zero E]
    {A : Set E} (h0 : (0 : E) ∈ interior A) {x : E} (hx : x ∈ frontier A) : x ≠ 0 :=
  fun h ↦ hx.2 (h ▸ h0)

/-- For any supporting hyperplane `H` of a convex set `A` with `0 ∈ interior A` at `x`, the
translate `H + {x}` is disjoint from `interior A`. No differentiability of `gauge A` is needed. -/
theorem supportingHyperplane_translate_disjoint_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A)
    {x : E} {H : Submodule ℝ E} (hH : IsSupportingHyperplaneAt A x H) :
    ((H : Set E) + {x}) ∩ interior A = ∅ := by
  rcases hH with ⟨z, hz, rfl⟩
  have hnhds : A ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hgx : gauge A x = 1 := (gauge_eq_one_iff_mem_frontier hconv hnhds).mpr hz.1
  have hsub := (isSupportingNormal_iff A x z).mp hz
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  rcases hy.1 with ⟨v, hv, w, hw, hy_eq⟩
  rw [Set.mem_singleton_iff] at hw
  rw [hw] at hy_eq
  have hy_eq' : v + x = y := hy_eq
  have hv0 : ⟪z, v⟫_ℝ = 0 := (mem_supportingHyperplaneOfNormal_iff z v).mp hv
  have hlt : gauge A (v + x) < 1 :=
    (gauge_lt_one_iff_mem_interior hconv hnhds).mpr (by rw [hy_eq']; exact hy.2)
  have hge := hsub.2 (v + x)
  rw [hgx, add_sub_cancel_right, hv0, add_zero] at hge
  linarith

/-- For any supporting hyperplane `H` of a convex set `A` with `0 ∈ interior A` at `x`, the
translate `H + {x}` is disjoint from the thickened interior `H + interior A`. -/
theorem supportingHyperplane_translate_disjoint_add_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A)
    {x : E} {H : Submodule ℝ E} (hH : IsSupportingHyperplaneAt A x H) :
    ((H : Set E) + {x}) ∩ ((H : Set E) + interior A) = ∅ :=
  (submodule_add_singleton_inter_add_eq_empty_iff H (interior A) x).mpr
    (supportingHyperplane_translate_disjoint_interior hconv h0 hH)

/-- When `HasDifferentiableBoundary A`, `gauge A` is differentiable at every nonzero point. -/
private lemma differentiableAt_gauge_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hdiff : HasDifferentiableBoundary A) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gauge A) x :=
  (hdiff.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hx)

section HilbertSmoothGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Uniqueness of the supporting normal.** If `A` is convex with `0 ∈ interior A` and
`HasDifferentiableBoundary A`, then at any boundary point `x ∈ frontier A`, a vector `z` is a
supporting normal of `A` at `x` if and only if `z = gradient (gauge A) x`. -/
theorem isSupportingNormal_iff_eq_gradient {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x z : E} (hx : x ∈ frontier A) :
    IsSupportingNormal A x z ↔ z = gradient (gauge A) x := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_frontier h0 hx
  have hd : DifferentiableAt ℝ (gauge A) x := differentiableAt_gauge_of_ne_zero hdiff hx0
  have hgc : ConvexOn ℝ Set.univ (gauge A) := convexOn_gauge_of_zero_mem_interior hconv h0
  rw [IsSupportingNormal, and_iff_right hx, mem_subdifferential_innerₗ_coe_iff_eq_gradient hgc hd]

/-- **Euler's homogeneity identity for the Minkowski gauge.** For any set `A` with
`HasDifferentiableBoundary A`, at every nonzero point `x ≠ 0`,
`⟪gradient (gauge A) x, x⟫_ℝ = gauge A x`. -/
theorem inner_gradient_gauge_self {A : Set E}
    (hdiff : HasDifferentiableBoundary A) {x : E} (hx : x ≠ 0) :
    ⟪gradient (gauge A) x, x⟫_ℝ = gauge A x := by
  have hd : DifferentiableAt ℝ (gauge A) x := differentiableAt_gauge_of_ne_zero hdiff hx
  have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ ↦ gauge A (t • x)) (⟪gradient (gauge A) x, x⟫_ℝ) 1 := by
    have hd1 : HasFDerivAt (gauge A) (fderiv ℝ (gauge A) x) ((1 : ℝ) • x) := by
      simpa only [one_smul] using hd.hasFDerivAt
    have h1 := hd1.comp_hasDerivAt (1 : ℝ) hline
    simpa only [Function.comp_def, inner_gradient_left] using h1
  have hhom : (fun t : ℝ ↦ gauge A (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t * gauge A x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [gauge_smul_of_nonneg (le_of_lt ht), smul_eq_mul]
  have hmul : HasDerivAt (fun t : ℝ ↦ t * gauge A x) (gauge A x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (gauge A x)
  have hcomp' : HasDerivAt (fun t : ℝ ↦ gauge A (t • x)) (gauge A x) 1 :=
    hmul.congr_of_eventuallyEq hhom
  exact hcomp.unique hcomp'

/-- At a boundary point `x ∈ frontier A` of a convex set with `0 ∈ interior A` and
`HasDifferentiableBoundary A`, `⟪gradient (gauge A) x, x⟫_ℝ = 1`. -/
theorem inner_gradient_gauge_self_of_mem_frontier {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x : E} (hx : x ∈ frontier A) :
    ⟪gradient (gauge A) x, x⟫_ℝ = 1 := by
  rw [inner_gradient_gauge_self hdiff (ne_zero_of_mem_frontier h0 hx),
    (gauge_eq_one_iff_mem_frontier hconv (mem_interior_iff_mem_nhds.mp h0)).mpr hx]

/-- At a boundary point `x ∈ frontier A` of a convex set with `0 ∈ interior A` and
`HasDifferentiableBoundary A`, `gradient (gauge A) x ≠ 0`. -/
theorem gradient_gauge_ne_zero_of_mem_frontier {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x : E} (hx : x ∈ frontier A) :
    gradient (gauge A) x ≠ 0 := by
  intro hzero
  have h1 := inner_gradient_gauge_self_of_mem_frontier hconv h0 hdiff hx
  rw [hzero, inner_zero_left] at h1
  exact zero_ne_one h1

/-- At a boundary point `x ∈ frontier A` of a convex set with `0 ∈ interior A` and
`HasDifferentiableBoundary A`, `H` is a supporting hyperplane of `A` at `x` if and only if
`H = supportingHyperplaneAt A x`. -/
theorem isSupportingHyperplaneAt_iff {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x : E} (hx : x ∈ frontier A) (H : Submodule ℝ E) :
    IsSupportingHyperplaneAt A x H ↔ H = supportingHyperplaneAt A x := by
  rw [isSupportingHyperplaneAt_iff_exists, supportingHyperplaneAt]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [(isSupportingNormal_iff_eq_gradient hconv h0 hdiff hx).mp hz]
  · rintro rfl
    exact ⟨gradient (gauge A) x,
      (isSupportingNormal_iff_eq_gradient hconv h0 hdiff hx).mpr rfl, rfl⟩

/-- **Uniqueness of the supporting hyperplane.** A convex set `A` with `0 ∈ interior A` and
`HasDifferentiableBoundary A` admits a unique supporting hyperplane at every boundary point
`x ∈ frontier A`. -/
theorem existsUnique_isSupportingHyperplaneAt {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x : E} (hx : x ∈ frontier A) :
    ∃! H : Submodule ℝ E, IsSupportingHyperplaneAt A x H :=
  ⟨supportingHyperplaneAt A x,
    (isSupportingHyperplaneAt_iff hconv h0 hdiff hx _).mpr rfl,
    fun H hH ↦ (isSupportingHyperplaneAt_iff hconv h0 hdiff hx H).mp hH⟩

/-- Every direction `v ∉ supportingHyperplaneAt A x` determines an affine line through `x` that
enters `interior A`. -/
theorem exists_mem_span_add_inter_interior_of_not_mem {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x v : E} (hx : x ∈ frontier A) (hv : v ∉ supportingHyperplaneAt A x) :
    ((Submodule.span ℝ {v} : Set E) + {x}) ∩ interior A ≠ ∅ := by
  have hnhds : A ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hgx : gauge A x = 1 := (gauge_eq_one_iff_mem_frontier hconv hnhds).mpr hx
  have hd : DifferentiableAt ℝ (gauge A) x :=
    differentiableAt_gauge_of_ne_zero hdiff (ne_zero_of_mem_frontier h0 hx)
  have hne : ⟪gradient (gauge A) x, v⟫_ℝ ≠ 0 := by
    rwa [mem_supportingHyperplaneAt_iff] at hv
  -- Pick `w = ± v` so that `⟪gradient (gauge A) x, w⟫_ℝ < 0`.
  have hex_neg : ∃ s : ℝ, ⟪gradient (gauge A) x, s • v⟫_ℝ < 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨1, by simpa using hlt⟩
    · exact ⟨-1, by simpa [inner_smul_right] using neg_lt_zero.mpr hgt⟩
  rcases hex_neg with ⟨s, hs⟩
  set w : E := s • v
  have hderiv : HasDerivAt (fun t : ℝ ↦ gauge A (x + t • w)) (⟪gradient (gauge A) x, w⟫_ℝ) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hd0 : HasFDerivAt (gauge A) (fderiv ℝ (gauge A) x) (x + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp := hd0.comp_hasDerivAt (0 : ℝ) hpath
    simpa only [Function.comp_def, inner_gradient_left] using hcomp
  have hslope := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (gauge A (x + t • w) - gauge A x) < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hs)] with t ht
    simpa only [smul_eq_mul, zero_add, zero_smul, add_zero] using ht
  obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hlt1 : gauge A (x + t • w) < 1 := by
    have hsub_neg : gauge A (x + t • w) - gauge A x < 0 :=
      (mul_neg_iff.mp ht_neg).elim (fun h ↦ h.2) (fun h ↦ absurd (inv_pos.mpr ht_pos) h.1.not_gt)
    linarith
  have hint : x + t • w ∈ interior A := (gauge_lt_one_iff_mem_interior hconv hnhds).mp hlt1
  have hspan : t • w ∈ Submodule.span ℝ ({v} : Set E) := by
    rw [show t • w = (t * s) • v from smul_smul t s v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  refine Set.ne_empty_iff_nonempty.mpr ⟨t • w + x, ?_, by rwa [add_comm]⟩
  exact ⟨t • w, hspan, x, Set.mem_singleton x, rfl⟩

/-- **Secant-line characterization of the supporting hyperplane.** Under `Convex ℝ A`,
`0 ∈ interior A`, and `HasDifferentiableBoundary A`, a vector `v` lies in
`supportingHyperplaneAt A x` (for `x ∈ frontier A`) if and only if the affine line
`ℝ • v + {x}` through `x` is disjoint from `interior A`. -/
theorem supportingHyperplaneAt_eq_setOf_disjoint_span {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x : E} (hx : x ∈ frontier A) :
    (supportingHyperplaneAt A x : Set E) =
      {v : E | ((Submodule.span ℝ {v} : Set E) + {x}) ∩ interior A = ∅} := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hv
    have hH : IsSupportingHyperplaneAt A x (supportingHyperplaneAt A x) :=
      (isSupportingHyperplaneAt_iff hconv h0 hdiff hx _).mpr rfl
    have hdisj := supportingHyperplane_translate_disjoint_interior hconv h0 hH
    have hsub : (Submodule.span ℝ {v} : Set E) ⊆ (supportingHyperplaneAt A x : Set E) := by
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    have hy' : y ∈ ((supportingHyperplaneAt A x : Set E) + {x}) ∩ interior A := by
      refine ⟨?_, hy.2⟩
      rcases hy.1 with ⟨u, hu, z, hz, rfl⟩
      exact ⟨u, hsub hu, z, hz, rfl⟩
    rw [hdisj] at hy'
    exact hy'
  · intro hdisj
    by_contra hv
    exact exists_mem_span_add_inter_interior_of_not_mem hconv h0 hdiff hx hv hdisj

end HilbertSmoothGauge

end SmoothGaugeTheory

/-! ### Non-vacuity and canonical witnesses -/

section Witnesses

/-- The closed unit ball `Metric.closedBall (0 : E) 1` in a real inner product space has a
`C¹`-differentiable boundary, since its Minkowski gauge is the Euclidean norm `‖·‖`. -/
theorem hasDifferentiableBoundary_closedBall_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    HasDifferentiableBoundary (Metric.closedBall (0 : E) 1) := by
  rw [hasDifferentiableBoundary_def]
  have hgauge : gauge (Metric.closedBall (0 : E) 1) = (norm : E → ℝ) := by
    ext x
    simp [gauge_closedBall zero_le_one]
  rw [hgauge]
  intro x hx
  exact (contDiffAt_norm ℝ hx).contDiffWithinAt

section HilbertWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Away from the origin, the gradient of `gauge (Metric.closedBall (0 : E) 1)` is the unit
radial vector `‖x‖⁻¹ • x`. -/
theorem gradient_gauge_closedBall_one {x : E} (hx : x ≠ 0) :
    gradient (gauge (Metric.closedBall (0 : E) 1)) x = ‖x‖⁻¹ • x := by
  have hgauge : gauge (Metric.closedBall (0 : E) 1) = (norm : E → ℝ) := by
    ext y
    simp [gauge_closedBall zero_le_one]
  rw [hgauge]
  have hf := hasFDerivAt_norm_of_ne hx
  have htoDual : InnerProductSpace.toDual ℝ E (‖x‖⁻¹ • x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (htoDual.symm ▸ hf)).gradient

/-- At every unit vector `x` (`‖x‖ = 1`) in a real Hilbert space, the supporting hyperplane of
`Metric.closedBall (0 : E) 1` at `x` is the orthogonal complement `(Submodule.span ℝ {x})ᗮ`. -/
theorem supportingHyperplaneAt_closedBall_one {x : E} (hx : ‖x‖ = 1) :
    supportingHyperplaneAt (Metric.closedBall (0 : E) 1) x = (Submodule.span ℝ {x})ᗮ := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  ext v
  rw [mem_supportingHyperplaneAt_iff, gradient_gauge_closedBall_one hx0, hx, inv_one, one_smul,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Non-vacuity and negative separation witness: on any nontrivial real Hilbert space `E`, there
exist a unit boundary point `x ∈ frontier (Metric.closedBall 0 1)` and a vector `z` such that
`x` is a supporting normal at `x` while `0` is not a supporting normal at `x`. -/
theorem exists_not_isSupportingNormal_closedBall_one [Nontrivial E] :
    ∃ x : E, x ∈ frontier (Metric.closedBall (0 : E) 1) ∧
      IsSupportingNormal (Metric.closedBall (0 : E) 1) x x ∧
      ¬ IsSupportingNormal (Metric.closedBall (0 : E) 1) x 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  set x : E := ‖u‖⁻¹ • u
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx_norm
    exact zero_ne_one hx_norm
  have hconv : Convex ℝ (Metric.closedBall (0 : E) 1) := convex_closedBall 0 1
  have h0 : (0 : E) ∈ interior (Metric.closedBall (0 : E) 1) := by
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds 0 zero_lt_one
  have hfront : x ∈ frontier (Metric.closedBall (0 : E) 1) := by
    rw [← gauge_eq_one_iff_mem_frontier hconv (mem_interior_iff_mem_nhds.mp h0),
      gauge_closedBall zero_le_one, hx_norm, div_one]
  have hgrad : gradient (gauge (Metric.closedBall (0 : E) 1)) x = x := by
    rw [gradient_gauge_closedBall_one hx0, hx_norm, inv_one, one_smul]
  have hdiff := hasDifferentiableBoundary_closedBall_one (E := E)
  refine ⟨x, hfront,
    (isSupportingNormal_iff_eq_gradient hconv h0 hdiff hfront).mpr hgrad.symm, ?_⟩
  rw [isSupportingNormal_iff_eq_gradient hconv h0 hdiff hfront, hgrad]
  exact hx0.symm

/-- Negative witness for `HasDifferentiableBoundary`: on `EuclideanSpace ℝ (Fin 2)`, the closed
square `A = {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is convex with `0 ∈ interior A`, yet its Minkowski gauge
`x ↦ max |x 0| |x 1|` is not differentiable at the corner `(1, 1)`, so
`¬ HasDifferentiableBoundary A`. -/
theorem not_hasDifferentiableBoundary_unitSquare :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
    Convex ℝ A ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A ∧ ¬ HasDifferentiableBoundary A := by
  intro A
  have hconv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    have h0 : |(a • x + b • y) 0| ≤ 1 := by
      calc
        |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith [hx.1, hy.1]
        _ = 1 := by linarith
    have h1 : |(a • x + b • y) 1| ≤ 1 := by
      calc
        |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith [hx.2, hy.2]
        _ = 1 := by linarith
    exact ⟨h0, h1⟩
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [mem_ball_zero_iff] at hx
    have hc (i : Fin 2) : |x i| ≤ 1 :=
      ((Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)).trans hx.le
    exact ⟨hc 0, hc 1⟩
  have hgauge (x : EuclideanSpace ℝ (Fin 2)) : gauge A x = max |x 0| |x 1| := by
    set m : ℝ := max |x 0| |x 1|
    have hm : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
    have habs : Absorbent ℝ A := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0_int)
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hr : 0 < m + ε / 2 := by linarith
      have hmem : (m + ε / 2)⁻¹ • x ∈ A := by
        have hc (i : Fin 2) : |((m + ε / 2)⁻¹ • x) i| ≤ 1 := by
          change |(m + ε / 2)⁻¹ * x i| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
          fin_cases i
          · exact (le_max_left |x 0| |x 1|).trans (by linarith)
          · exact (le_max_right |x 0| |x 1|).trans (by linarith)
        exact ⟨hc 0, hc 1⟩
      have hle : gauge A x ≤ m + ε / 2 :=
        gauge_le_of_mem hr.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr hmem)
      linarith
    · rw [gauge_def']
      refine le_csInf ?_ ?_
      · obtain ⟨r, hr, hrx⟩ := habs.gauge_set_nonempty (x := x)
        exact ⟨r, hr, (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hrx⟩
      · rintro r ⟨hr, hrx⟩
        have hc0 : |x 0| ≤ r := by
          have h := hrx.1
          change |r⁻¹ * x 0| ≤ 1 at h
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one] at h
          exact h
        have hc1 : |x 1| ≤ r := by
          have h := hrx.2
          change |r⁻¹ * x 1| ≤ 1 at h
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one] at h
          exact h
        exact max_le hc0 hc1
  refine ⟨hconv, h0_int, fun hdiff ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hx₀0 : x₀ 0 = 1 := rfl
  have hx₀1 : x₀ 1 = 1 := rfl
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 0 := rfl
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [hx₀0] at this
  have hd : DifferentiableAt ℝ (gauge A) x₀ := differentiableAt_gauge_of_ne_zero hdiff hx₀_ne
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hd0 : HasFDerivAt (gauge A) (fderiv ℝ (gauge A) x₀) (x₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ gauge A (x₀ + t • v)) (fderiv ℝ (gauge A) x₀ v) 0 := by
    simpa only [Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
  have hval (t : ℝ) (ht : -1 ≤ t) : gauge A (x₀ + t • v) = max (1 + t) 1 := by
    rw [hgauge]
    have h0' : (x₀ + t • v) 0 = 1 + t := by
      change x₀ 0 + t * v 0 = 1 + t
      rw [hx₀0, hv0, mul_one]
    have h1' : (x₀ + t • v) 1 = 1 := by
      change x₀ 1 + t * v 1 = 1
      rw [hx₀1, hv1, mul_zero, add_zero]
    rw [h0', h1', abs_of_nonneg (by linarith), abs_one]
  -- For `t ≥ 0`, `gauge A (x₀ + t • v) = 1 + t`, forcing derivative `1`.
  have hright : HasDerivWithinAt (fun t : ℝ ↦ gauge A (x₀ + t • v)) 1 (Set.Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Set.Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_add (1 : ℝ)
    refine h1.congr (fun t ht ↦ ?_) (by rw [hval 0 (by norm_num)]; norm_num)
    rw [hval t (by linarith [Set.mem_Ici.mp ht]), max_eq_left (by linarith [Set.mem_Ici.mp ht])]
  -- For `t ∈ [-1, 0]`, `gauge A (x₀ + t • v) = 1`, forcing derivative `0`.
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ gauge A (x₀ + t • v)) 0 (Set.Iic 0) 0 := by
    have h0' : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Set.Iic 0) 0 :=
      hasDerivWithinAt_const 0 (Set.Iic 0) (1 : ℝ)
    refine h0'.congr_of_eventuallyEq ?_ (by rw [hval 0 (by norm_num)]; norm_num)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      self_mem_nhdsWithin] with t ht1 ht2
    rw [hval t (le_of_lt ht1), max_eq_right (by linarith [Set.mem_Iic.mp ht2])]
  have eq1 : fderiv ℝ (gauge A) x₀ v = 1 :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  have eq0 : fderiv ℝ (gauge A) x₀ v = 0 :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

end HilbertWitnesses

end Witnesses

end TauCeti

end

end
