/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Constrained Steepest Descent and Pullback Natural Gradient on Manifolds

Reusable Riemannian optimization infrastructure for natural gradient descent (NGD) steps,
norm-constrained steepest descent directions, and orthogonal pushforward projection of pullback
Riemannian gradients on smooth finite-dimensional manifolds:

1. **Riemannian NGD updates and constrained steepest descent**:
   - `Optimization.NaturalGradient.ngdStep`: geodesic update
     $\exp_x(\eta \, dx)$ on a smooth Riemannian manifold, with `ngdStep_def`,
     `ngdStep_zero`, and `ngdStep_model_space`.
   - `Optimization.NaturalGradient.steepestDescentUnitDir`: norm-$\varepsilon$ steepest
     descent direction $-(\varepsilon / \|\mathrm{grad}_{g_M} L(x)\|) \, \mathrm{grad}_{g_M} L(x)$,
     with norm identity `norm_steepestDescentUnitDir`, Cauchy–Schwarz optimality
     `mvfderiv_steepestDescentUnitDir_le`, and equality characterization
     `mvfderiv_steepestDescentUnitDir_eq_iff`.
   - `Optimization.NaturalGradient.eq_neg_mgradient_iff_forall_inner` and
     `Optimization.NaturalGradient.mvfderiv_neg_mgradient`: Riesz duality and quadratic
     directional-derivative decrease for the negative Riemannian gradient.
2. **Pullback metric & pushforward projection theorem**:
   - `Optimization.NaturalGradient.tangentImageSubmodule`: tangent range
     $\mathrm{im}(df_x) \subseteq T_{f(x)} N$, with orthogonal complement decomposition
     `tangentSpace_orth_decomp`.
   - `Optimization.NaturalGradient.mfderiv_pullbackNgdDir_eq_starProjection`: general
     pullback natural gradient equation without injectivity assumptions, characterizing $df_x(dx) =
     -P_{\mathrm{im}(df_x)}(\mathrm{grad}_{g_N} \bar{L}(f(x)))$.
   - `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient` and
     `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient_of_surjective`:
     pushforward of the pullback Riemannian gradient on `TauCeti.WithMetric (gN.pullback f hf hinj)`
     equals $-P_{\mathrm{im}(df_x)}(\mathrm{grad}_{g_N} \bar{L}(f(x)))$, with directional decrease
     $-\|P_{\mathrm{im}(df_x)}(\mathrm{grad}_{g_N} \bar{L}(f(x)))\|^2$, and full recovery
     $-\mathrm{grad}_{g_N} \bar{L}(f(x))$ when $df_x$ is surjective.
   - `Optimization.NaturalGradient.constrained_steepestDescent_in_range`: constrained steepest
     descent optimality of the normalized projected gradient within $\mathrm{im}(df_x)$.
   - Concrete Euclidean benchmarks: a curved immersion $\mathbb{R} \to \mathbb{R}^2$ exhibiting
     strict orthogonal projection and a shear/scaling isomorphism $\mathbb{R}^2 \to \mathbb{R}^2$
     exhibiting full ambient gradient recovery.

## Main declarations

* `Optimization.NaturalGradient.ngdStep`, `Optimization.NaturalGradient.ngdStep_def`,
  `Optimization.NaturalGradient.ngdStep_zero`, `Optimization.NaturalGradient.ngdStep_model_space`.
* `Optimization.NaturalGradient.steepestDescentUnitDir`,
  `Optimization.NaturalGradient.steepestDescentUnitDir_def`,
  `Optimization.NaturalGradient.steepestDescentUnitDir_zero_radius`,
  `Optimization.NaturalGradient.norm_steepestDescentUnitDir`,
  `Optimization.NaturalGradient.mvfderiv_steepestDescentUnitDir_apply`,
  `Optimization.NaturalGradient.mvfderiv_steepestDescentUnitDir_le`,
  `Optimization.NaturalGradient.mvfderiv_steepestDescentUnitDir_eq_iff`,
  `Optimization.NaturalGradient.eq_neg_mgradient_iff_forall_inner`,
  `Optimization.NaturalGradient.mvfderiv_neg_mgradient`,
  `Optimization.NaturalGradient.mvfderiv_neg_mgradient_nonpos`.
* `Optimization.NaturalGradient.tangentImageSubmodule`,
  `Optimization.NaturalGradient.tangentImageSubmodule_def`,
  `Optimization.NaturalGradient.mem_tangentImageSubmodule_iff`,
  `Optimization.NaturalGradient.tangentSpace_orth_decomp`,
  `Optimization.NaturalGradient.mfderiv_pullbackNgdDir_eq_starProjection`,
  `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient_of_inner_eq`,
  `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient_of_bundle`,
  `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient`,
  `Optimization.NaturalGradient.mfderiv_withMetric_pullback_mgradient_of_surjective`,
  `Optimization.NaturalGradient.constrained_steepestDescent_in_range`,
  `Optimization.NaturalGradient.parabolaImmersion_pullback_ngd_witness`,
  `Optimization.NaturalGradient.shearEquiv_pullback_ngd_witness`.

## References

* Shaojun Dong, Fengyu Le, Meng Zhang, Si-Jing Tao, Chao Wang, et al., *Generalization to the
  Natural Gradient Descent*, arXiv:2210.02764 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Optimization.NaturalGradient

/-! ### 1. Geodesic NGD Updates and Constrained Steepest Descent on Manifolds -/

section GeodesicStep

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Geodesic natural gradient descent update $\exp_x(\eta \, dx)$ on a smooth finite-dimensional
Riemannian manifold `M`, moving from `x` along the tangent direction `dx` with step size `η`. -/
noncomputable def ngdStep (x : M) (η : ℝ) (dx : TangentSpace I x) : M :=
  riemannianExp I M x (η • dx)

/-- Definitional unfolding of `Optimization.NaturalGradient.ngdStep`. -/
theorem ngdStep_def (x : M) (η : ℝ) (dx : TangentSpace I x) :
    ngdStep I x η dx = riemannianExp I M x (η • dx) :=
  rfl

/-- A zero-step geodesic NGD update leaves the base point unchanged. -/
@[simp]
theorem ngdStep_zero [I.Boundaryless] [T2Space M] (x : M) (dx : TangentSpace I x) :
    ngdStep I x 0 dx = x := by
  rw [ngdStep_def, zero_smul, riemannianExp_zero]

/-- On a finite-dimensional real inner product space, the geodesic NGD update reduces to the
Euclidean step `x + η • dx`. -/
@[simp]
theorem ngdStep_model_space {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (x : F) (η : ℝ) (dx : TangentSpace 𝓘(ℝ, F) x) :
    ngdStep 𝓘(ℝ, F) x η dx = x + η • NormedSpace.fromTangentSpace x dx := by
  rw [ngdStep_def, riemannianExp_model_space, map_smul]

end GeodesicStep

section SteepestDescent

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Normalized steepest descent tangent vector $-(\varepsilon / \|\mathrm{grad}_{g_M} L(x)\|) \,
\mathrm{grad}_{g_M} L(x)$ of radius `ε` at `x` for objective `L : M → ℝ`. -/
noncomputable def steepestDescentUnitDir (L : M → ℝ) (x : M) (ε : ℝ) : TangentSpace I x :=
  -(ε / ‖mgradient I L x‖) • mgradient I L x

/-- Definitional unfolding of `Optimization.NaturalGradient.steepestDescentUnitDir`. -/
theorem steepestDescentUnitDir_def (L : M → ℝ) (x : M) (ε : ℝ) :
    steepestDescentUnitDir I L x ε = -(ε / ‖mgradient I L x‖) • mgradient I L x :=
  rfl

/-- At radius `0`, the normalized steepest descent direction vanishes. -/
@[simp]
theorem steepestDescentUnitDir_zero_radius (L : M → ℝ) (x : M) :
    steepestDescentUnitDir I L x 0 = 0 := by
  rw [steepestDescentUnitDir_def, zero_div, neg_zero, zero_smul]

/-- At a stationary point where `mgradient I L x = 0`, `steepestDescentUnitDir` vanishes. -/
@[simp]
theorem steepestDescentUnitDir_of_mgradient_eq_zero {L : M → ℝ} {x : M}
    (hg : mgradient I L x = 0) (ε : ℝ) :
    steepestDescentUnitDir I L x ε = 0 := by
  rw [steepestDescentUnitDir_def, hg, smul_zero]

/-- For nonzero Riemannian gradient and nonnegative radius `ε`, the normalized steepest descent
vector has Riemannian norm equal to `ε`. -/
theorem norm_steepestDescentUnitDir {L : M → ℝ} {x : M} {ε : ℝ}
    (hg : mgradient I L x ≠ 0) (hε : 0 ≤ ε) :
    ‖steepestDescentUnitDir I L x ε‖ = ε := by
  rw [steepestDescentUnitDir_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hε (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]

/-- Directional derivative of `L` along `steepestDescentUnitDir I L x ε` equals
`- (ε * ‖mgradient I L x‖)` whenever `mgradient I L x ≠ 0`. -/
theorem mvfderiv_steepestDescentUnitDir_apply {L : M → ℝ} {x : M}
    (hg : mgradient I L x ≠ 0) (ε : ℝ) :
    mvfderiv I L x (steepestDescentUnitDir I L x ε) = -(ε * ‖mgradient I L x‖) := by
  rw [steepestDescentUnitDir_def, ← inner_mgradient, inner_smul_right,
    real_inner_self_eq_norm_sq, sq, ← mul_assoc, neg_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg), neg_mul]

/-- **Constrained steepest descent optimality**: among all tangent vectors `v` at `x` of
Riemannian norm `ε > 0`, `steepestDescentUnitDir I L x ε` minimizes `mvfderiv I L x v`. -/
theorem mvfderiv_steepestDescentUnitDir_le {L : M → ℝ} {x : M} {ε : ℝ}
    (hg : mgradient I L x ≠ 0) (hε : 0 < ε) {v : TangentSpace I x} (hv : ‖v‖ = ε) :
    mvfderiv I L x (steepestDescentUnitDir I L x ε) ≤ mvfderiv I L x v := by
  have hnorm : ‖steepestDescentUnitDir I L x ε‖ = ε :=
    norm_steepestDescentUnitDir hg hε.le
  rw [mvfderiv_steepestDescentUnitDir_apply hg ε, ← inner_mgradient, ← hnorm]
  have hcs : inner ℝ (-mgradient I L x) v ≤ ‖-mgradient I L x‖ * ‖v‖ :=
    real_inner_le_norm (-mgradient I L x) v
  rw [inner_neg_left, norm_neg, hv, ← hnorm, mul_comm] at hcs
  linarith

/-- **Constrained steepest descent uniqueness**: on the sphere `{v | ‖v‖ = ε}` (`ε > 0`) at a
non-stationary point, equality `mvfderiv I L x (steepestDescentUnitDir I L x ε) = mvfderiv I L x v`
holds if and only if `v = steepestDescentUnitDir I L x ε`. -/
theorem mvfderiv_steepestDescentUnitDir_eq_iff {L : M → ℝ} {x : M} {ε : ℝ}
    (hg : mgradient I L x ≠ 0) (hε : 0 < ε) {v : TangentSpace I x} (hv : ‖v‖ = ε) :
    mvfderiv I L x (steepestDescentUnitDir I L x ε) = mvfderiv I L x v ↔
      v = steepestDescentUnitDir I L x ε := by
  have hnorm : ‖steepestDescentUnitDir I L x ε‖ = ε :=
    norm_steepestDescentUnitDir hg hε.le
  rw [mvfderiv_steepestDescentUnitDir_apply hg ε, ← inner_mgradient]
  have hneg : -mgradient I L x ≠ 0 := neg_ne_zero.mpr hg
  have hiff : -inner ℝ (mgradient I L x) v =
      ‖steepestDescentUnitDir I L x ε‖ * ‖mgradient I L x‖ ↔
      steepestDescentUnitDir I L x ε = v := by
    rw [hnorm]
    simpa [inner_neg_left, norm_neg, hv, mul_comm, steepestDescentUnitDir_def] using
      inner_eq_norm_mul_iff_div (𝕜 := ℝ) (y := v) hneg
  rw [show -(ε * ‖mgradient I L x‖) =
      -(‖steepestDescentUnitDir I L x ε‖ * ‖mgradient I L x‖) by rw [hnorm],
    neg_eq_iff_eq_neg, eq_comm]
  exact hiff.trans eq_comm

/-- **Riesz duality for the negative gradient**: a tangent vector `dx` satisfies
`inner ℝ dx v = -mvfderiv I L x v` for all `v` if and only if `dx = -mgradient I L x`. -/
theorem eq_neg_mgradient_iff_forall_inner {L : M → ℝ} {x : M} {dx : TangentSpace I x} :
    (∀ v : TangentSpace I x, inner ℝ dx v = -mvfderiv I L x v) ↔
      dx = -mgradient I L x := by
  rw [← neg_eq_iff_eq_neg, eq_mgradient_iff]
  refine forall_congr' fun v ↦ ?_
  rw [inner_neg_left, neg_eq_iff_eq_neg]

/-- Moving in the negative Riemannian gradient direction yields directional derivative
`-‖mgradient I L x‖ ^ 2`. -/
theorem mvfderiv_neg_mgradient (L : M → ℝ) (x : M) :
    mvfderiv I L x (-mgradient I L x) = -‖mgradient I L x‖ ^ 2 := by
  rw [map_neg, ← inner_mgradient, real_inner_self_eq_norm_sq]

/-- Moving in the negative Riemannian gradient direction is non-increasing to first order. -/
theorem mvfderiv_neg_mgradient_nonpos (L : M → ℝ) (x : M) :
    mvfderiv I L x (-mgradient I L x) ≤ 0 := by
  rw [mvfderiv_neg_mgradient]
  exact neg_nonpos.mpr (sq_nonneg _)

end SteepestDescent

/-! ### 2. Pullback Metric and Pushforward Projection Theorem -/

section PullbackProjection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Tangent image submodule $\mathrm{im}(df_x) \subseteq T_{f(x)} N$ of a map `f : M → N` at
`x : M`. -/
noncomputable def tangentImageSubmodule (f : M → N) (x : M) :
    Submodule ℝ (TangentSpace J (f x)) :=
  LinearMap.range (mfderiv I J f x).toLinearMap

variable {I J}

/-- Definitional unfolding of `Optimization.NaturalGradient.tangentImageSubmodule`. -/
theorem tangentImageSubmodule_def (f : M → N) (x : M) :
    tangentImageSubmodule I J f x = LinearMap.range (mfderiv I J f x).toLinearMap :=
  rfl

/-- Membership characterization for `tangentImageSubmodule`: a tangent vector at `f x` lies in
`tangentImageSubmodule I J f x` iff it is in the image of `mfderiv I J f x`. -/
@[simp]
theorem mem_tangentImageSubmodule_iff (f : M → N) (x : M) (w : TangentSpace J (f x)) :
    w ∈ tangentImageSubmodule I J f x ↔
      ∃ v : TangentSpace I x, mfderiv I J f x v = w :=
  Iff.rfl

/-- When `mfderiv I J f x` is surjective, `tangentImageSubmodule I J f x` is the entire tangent
space `⊤`. -/
theorem tangentImageSubmodule_eq_top_of_surjective {f : M → N} {x : M}
    (hsurj : Function.Surjective (mfderiv I J f x)) :
    tangentImageSubmodule I J f x = ⊤ :=
  LinearMap.range_eq_top.mpr hsurj

section InnerProductTarget

variable [FiniteDimensional ℝ F] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Orthogonal direct-sum decomposition of any tangent vector `w : TangentSpace J (f x)` into its
orthogonal projections onto `tangentImageSubmodule I J f x` and its orthogonal complement. -/
theorem tangentSpace_orth_decomp (f : M → N) (x : M) (w : TangentSpace J (f x)) :
    w = (tangentImageSubmodule I J f x).starProjection w +
        (tangentImageSubmodule I J f x)ᗮ.starProjection w ∧
      inner ℝ ((tangentImageSubmodule I J f x).starProjection w)
        ((tangentImageSubmodule I J f x)ᗮ.starProjection w) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  · exact (Submodule.starProjection_apply_mem (tangentImageSubmodule I J f x)ᗮ w)
      ((tangentImageSubmodule I J f x).starProjection w)
      (Submodule.starProjection_apply_mem (tangentImageSubmodule I J f x) w)

/-- **General pushforward projection equivalence (without injectivity)**: if `f : M → N` is
differentiable at `x` and `Lbar : N → ℝ` is differentiable at `f x`, then `dx : TangentSpace I x`
solves the pullback natural gradient equation `⟪df_x(dx), df_x(v)⟫ = -d(Lbar ∘ f)_x(v)` for all
`v` if and only if `df_x(dx)` equals the negated orthogonal projection of `grad Lbar (f x)` onto
`tangentImageSubmodule I J f x`. -/
theorem mfderiv_pullbackNgdDir_eq_starProjection
    [IsManifold J 1 N]
    {f : M → N} {Lbar : N → ℝ} {x : M} {dx : TangentSpace I x}
    (hf : MDifferentiableAt I J f x) (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x)) :
    (∀ v : TangentSpace I x,
      inner ℝ (mfderiv I J f x dx) (mfderiv I J f x v) = -mvfderiv I (Lbar ∘ f) x v) ↔
      mfderiv I J f x dx =
        -(tangentImageSubmodule I J f x).starProjection (mgradient J Lbar (f x)) := by
  set K := tangentImageSubmodule I J f x
  set g := mgradient J Lbar (f x)
  have hchain : ∀ v : TangentSpace I x,
      mvfderiv I (Lbar ∘ f) x v = inner ℝ (K.starProjection g) (mfderiv I J f x v) := by
    intro v
    rw [mvfderiv_comp_apply x hLbar hf v, ← inner_mgradient]
    have hvK : mfderiv I J f x v ∈ K := ⟨v, rfl⟩
    have horth : inner ℝ (g - K.starProjection g) (mfderiv I J f x v) = 0 :=
      Submodule.starProjection_inner_eq_zero g (mfderiv I J f x v) hvK
    rw [inner_sub_left, sub_eq_zero] at horth
    exact horth
  have hiff_zero :
      (∀ v : TangentSpace I x,
        inner ℝ (mfderiv I J f x dx) (mfderiv I J f x v) = -mvfderiv I (Lbar ∘ f) x v) ↔
      ∀ w ∈ K, inner ℝ (mfderiv I J f x dx + K.starProjection g) w = 0 := by
    simp only [hchain, inner_add_left, add_eq_zero_iff_eq_neg]
    exact ⟨fun h w ⟨v, hv⟩ ↦ hv ▸ h v, fun h v ↦ h _ ⟨v, rfl⟩⟩
  rw [hiff_zero]
  constructor
  · intro h
    have hmem : mfderiv I J f x dx + K.starProjection g ∈ K :=
      K.add_mem ⟨dx, rfl⟩ (K.starProjection_apply_mem g)
    have hself : inner ℝ (mfderiv I J f x dx + K.starProjection g)
        (mfderiv I J f x dx + K.starProjection g) = 0 :=
      h _ hmem
    rw [inner_self_eq_zero, add_eq_zero_iff_eq_neg] at hself
    exact hself
  · intro h w _
    rw [h, neg_add_cancel, inner_zero_left]

/-- **Constrained steepest descent inside the tangent image**: if `dy = -P_{im(df_x)}(grad Lbar
(f x))` is nonzero, then for every `ε > 0` and every `w ∈ tangentImageSubmodule I J f x` with
`‖w‖ = ε`, `(ε / ‖dy‖) • dy` minimizes `mvfderiv J Lbar (f x) w`. -/
theorem constrained_steepestDescent_in_range
    [IsManifold J 1 N]
    (f : M → N) (Lbar : N → ℝ) (x : M)
    {dy : TangentSpace J (f x)}
    (hdy : dy = -(tangentImageSubmodule I J f x).starProjection (mgradient J Lbar (f x)))
    (hdy_ne : dy ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {w : TangentSpace J (f x)} (hw_mem : w ∈ tangentImageSubmodule I J f x)
    (hw_norm : ‖w‖ = ε) :
    mvfderiv J Lbar (f x) ((ε / ‖dy‖) • dy) ≤ mvfderiv J Lbar (f x) w := by
  set K := tangentImageSubmodule I J f x
  set g := mgradient J Lbar (f x)
  have hnorm_step : ‖(ε / ‖dy‖) • dy‖ = ε := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (norm_pos_iff.mpr hdy_ne)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdy_ne)]
  have hproj_eq : K.starProjection g = -dy := by
    rw [hdy, neg_neg]
  have hdy_mem : dy ∈ K := by
    rw [hdy]
    exact K.neg_mem (K.starProjection_apply_mem g)
  have heval : ∀ u ∈ K, mvfderiv J Lbar (f x) u = -inner ℝ dy u := by
    intro u hu
    rw [← inner_mgradient]
    have horth : inner ℝ (g - K.starProjection g) u = 0 :=
      Submodule.starProjection_inner_eq_zero g u hu
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, hproj_eq, inner_neg_left]
  rw [heval _ (K.smul_mem _ hdy_mem), heval _ hw_mem]
  have hcs : inner ℝ dy w ≤ ‖dy‖ * ‖w‖ := real_inner_le_norm dy w
  have hstep_inner : inner ℝ dy ((ε / ‖dy‖) • dy) = ‖dy‖ * ε := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdy_ne), mul_comm]
  rw [hw_norm] at hcs
  linarith [hnorm_step]

end InnerProductTarget

end PullbackProjection

section PullbackMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Pushforward projection and directional decrease for the pullback Riemannian gradient on
`WithMetric (gN.pullback f hf hinj)` when `N` carries a compatible `RiemannianBundle`. -/
theorem mfderiv_withMetric_pullback_mgradient_of_inner_eq
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {n : ℕ∞ω}
    (gN : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hgN : ∀ y (v w : TangentSpace J y), inner ℝ v w = gN.inner y v w)
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : N → ℝ) (x : WithMetric (gN.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric)) :
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric)) ∧
      mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -‖(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric))‖ ^ 2 := by
  set dx : TangentSpace I x := -mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x
  set dx₀ : TangentSpace I x.ofWithMetric := mfderiv I I WithMetric.ofWithMetric x dx
  have hf_at : MDifferentiableAt I J f x.ofWithMetric := hf.mdifferentiableAt (by simp)
  have hcomp_f : mfderiv I J (f ∘ WithMetric.ofWithMetric) x dx =
      mfderiv I J f x.ofWithMetric dx₀ := by
    rw [WithMetric.mfderiv_comp_ofWithMetric f x, ContinuousLinearMap.comp_apply]
  have hinner_eq : ∀ v₀ : TangentSpace I x.ofWithMetric,
      inner ℝ (mfderiv I J f x.ofWithMetric dx₀) (mfderiv I J f x.ofWithMetric v₀) =
        -mvfderiv I (Lbar ∘ f) x.ofWithMetric v₀ := by
    intro v₀
    let v : TangentSpace I x :=
      mfderiv I I (WithMetric.toWithMetric (gN.pullback f hf hinj)) x.ofWithMetric v₀
    have hv₀ : mfderiv I I WithMetric.ofWithMetric x v = v₀ :=
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric v₀
    rw [hgN (f x.ofWithMetric), ← gN.pullback_inner f hf hinj x.ofWithMetric dx₀ v₀,
      ← hv₀, ← WithMetric.inner_def x dx v]
    simp only [dx, inner_neg_left, inner_mgradient]
    have hcomp_L : mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x v =
        mvfderiv I (Lbar ∘ f) x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x v) :=
      WithMetric.mvfderiv_comp_ofWithMetric_apply (Lbar ∘ f) x v
    rw [hcomp_L, hv₀]
  have hpush : mfderiv I J (f ∘ WithMetric.ofWithMetric) x dx =
      -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric)) := by
    rw [hcomp_f]
    exact (mfderiv_pullbackNgdDir_eq_starProjection hf_at hLbar).1 hinner_eq
  refine ⟨hpush, ?_⟩
  set p := (tangentImageSubmodule I J f x.ofWithMetric).starProjection
    (mgradient J Lbar (f x.ofWithMetric))
  calc
    mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x dx
      = mvfderiv I (Lbar ∘ f) x.ofWithMetric dx₀ :=
          WithMetric.mvfderiv_comp_ofWithMetric_apply (Lbar ∘ f) x dx
    _ = mvfderiv J Lbar (f x.ofWithMetric) (mfderiv I J f x.ofWithMetric dx₀) :=
          mvfderiv_comp_apply x.ofWithMetric hLbar hf_at dx₀
    _ = mvfderiv J Lbar (f x.ofWithMetric) (-p) := by rw [← hcomp_f, hpush]
    _ = -mvfderiv J Lbar (f x.ofWithMetric) p := map_neg _ _
    _ = -inner ℝ (mgradient J Lbar (f x.ofWithMetric)) p := by rw [inner_mgradient]
    _ = -inner ℝ p p := by
          have hpK : p ∈ tangentImageSubmodule I J f x.ofWithMetric :=
            Submodule.starProjection_apply_mem _ _
          have horth : inner ℝ (mgradient J Lbar (f x.ofWithMetric) - p) p = 0 :=
            Submodule.starProjection_inner_eq_zero _ p hpK
          rw [inner_sub_left, sub_eq_zero] at horth
          rw [horth]
    _ = -‖p‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]

/-- Pushforward projection theorem when `N` already carries a `C^n` Riemannian bundle
instance, using `ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`. -/
theorem mfderiv_withMetric_pullback_mgradient_of_bundle
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : N → ℝ)
    (x : WithMetric ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := n) (F := F) (V := fun y : N ↦ TangentSpace J y)).pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric)) :
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric)) ∧
      mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -‖(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric))‖ ^ 2 :=
  mfderiv_withMetric_pullback_mgradient_of_inner_eq
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (fun y v w ↦ (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner y v w).symm)
    hf hinj Lbar x hLbar

/-- **Pushforward projection theorem for pullback natural gradient descent**: for an immersion
`f : M → N` into `(N, gN)` and `gM := gN.pullback f hf hinj`, the pushforward of the pullback
negative Riemannian gradient `-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x` on
`WithMetric gM` equals `-P_{im(df_x)}(grad_{gN} Lbar (f x.ofWithMetric))`, and its directional
derivative equals `-‖P_{im(df_x)}(grad_{gN} Lbar (f x.ofWithMetric))‖ ^ 2`. -/
theorem mfderiv_withMetric_pullback_mgradient
    {n : ℕ∞ω}
    (gN : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : N → ℝ) (x : WithMetric (gN.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric)) :
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric)) ∧
      mvfderiv I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -‖(tangentImageSubmodule I J f x.ofWithMetric).starProjection
          (mgradient J Lbar (f x.ofWithMetric))‖ ^ 2 :=
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  mfderiv_withMetric_pullback_mgradient_of_inner_eq gN (fun _ _ _ ↦ rfl) hf hinj Lbar x hLbar

/-- **Full ambient gradient recovery under surjectivity**: when `mfderiv I J f x.ofWithMetric` is
surjective (e.g., for a local diffeomorphism), the pushforward of the pullback negative
Riemannian gradient recovers `-mgradient J Lbar (f x.ofWithMetric)` exactly. -/
theorem mfderiv_withMetric_pullback_mgradient_of_surjective
    {n : ℕ∞ω}
    (gN : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (Lbar : N → ℝ) (x : WithMetric (gN.pullback f hf hinj))
    (hLbar : MDifferentiableAt J 𝓘(ℝ) Lbar (f x.ofWithMetric))
    (hsurj : Function.Surjective (mfderiv I J f x.ofWithMetric)) :
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
    mfderiv I J (f ∘ WithMetric.ofWithMetric) x
        (-mgradient I (Lbar ∘ f ∘ WithMetric.ofWithMetric) x) =
      -mgradient J Lbar (f x.ofWithMetric) := by
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  have hmain := (mfderiv_withMetric_pullback_mgradient gN hf hinj Lbar x hLbar).1
  rwa [tangentImageSubmodule_eq_top_of_surjective hsurj, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply] at hmain

end PullbackMetric

/-! ### 3. Concrete Euclidean and Subspace Benchmark Witnesses -/

section Witnesses

private lemma inner_single_zero_self :
    inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  rw [real_inner_self_eq_norm_sq,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, one_pow]

private lemma inner_single_one_self :
    inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
  rw [real_inner_self_eq_norm_sq,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1, one_pow]

private lemma inner_single_zero_one :
    inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide)

private lemma inner_single_one_zero :
    inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide)

private lemma inner_tangentSpace_euc2 {y : EuclideanSpace ℝ (Fin 2)}
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :
    inner ℝ u w =
      inner ℝ (NormedSpace.fromTangentSpace y u) (NormedSpace.fromTangentSpace y w) :=
  rfl

/-- Parabolic curve immersion `t ↦ (t, t² / 2)` into `ℝ²`. -/
def parabolaImmersion (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single 0 (1 : ℝ) +
    ((1 / 2 : ℝ) * t ^ 2) • EuclideanSpace.single 1 (1 : ℝ)

private lemma hasDerivAt_parabolaImmersion (t : ℝ) :
    HasDerivAt parabolaImmersion
      (EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ)) t := by
  unfold parabolaImmersion
  have h0 : HasDerivAt (fun s : ℝ ↦ s • (EuclideanSpace.single 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 0 (1 : ℝ)) t := by
    simpa using (hasDerivAt_id t).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  have h1s : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
    have hpow := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    convert hpow using 1
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) •
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (t • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t :=
    h1s.smul_const (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  exact h0.add h1

private lemma mfderiv_parabolaImmersion (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion t v =
      (NormedSpace.fromTangentSpace (parabolaImmersion t)).symm
        ((NormedSpace.fromTangentSpace t v) •
          (EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ))) := by
  have hf : HasFDerivAt parabolaImmersion
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ))) t :=
    (hasDerivAt_parabolaImmersion t).hasFDerivAt
  rw [mfderiv_eq_fderiv, hf.fderiv]
  rfl

/-- Smoothness of `parabolaImmersion` at order `ω + 1`. -/
theorem contMDiff_parabolaImmersion :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ω + 1) parabolaImmersion := by
  rw [contMDiff_iff_contDiff]
  change ContDiff ℝ ⊤ parabolaImmersion
  unfold parabolaImmersion
  fun_prop

/-- Everywhere-injectivity of the differential of `parabolaImmersion`. -/
theorem injective_mfderiv_parabolaImmersion (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion t) := by
  intro v₁ v₂ hv
  rw [mfderiv_parabolaImmersion, mfderiv_parabolaImmersion] at hv
  have hv' := (NormedSpace.fromTangentSpace (parabolaImmersion t)).symm.injective hv
  have hinner := congrArg (inner ℝ (EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 2))) hv'
  simp only [real_inner_smul_right, inner_add_right, inner_single_zero_self,
    inner_single_zero_one, mul_zero, add_zero, mul_one] at hinner
  exact (NormedSpace.fromTangentSpace t).injective hinner

/-- **Non-surjective immersion benchmark (`ℝ → ℝ²`)**: along the parabolic immersion
`f(t) = (t, t² / 2)` at `t = 1` with linear objective `Lbar(y) = ⟪3 e₀ + e₁, y⟫`, the differential
`df₁` is injective but not surjective (having tilted image `ℝ ∙ (e₀ + e₁)`), the pullback natural
gradient pushes forward to `-2(e₀ + e₁)` (strictly projecting out the normal component `e₀ - e₁`),
and its normalized multiple minimizes `dLbar_{f(1)}` on the `ε`-sphere in `im(df₁)`. -/
theorem parabolaImmersion_pullback_ngd_witness :
    let gN := riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))
    let hf := contMDiff_parabolaImmersion
    let hinj := injective_mfderiv_parabolaImmersion
    let gM := gN.pullback parabolaImmersion hf hinj
    let Lbar : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      inner ℝ ((3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        EuclideanSpace.single 1 (1 : ℝ)) y
    let x : WithMetric gM := WithMetric.toWithMetric gM (1 : ℝ)
    let dy : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (parabolaImmersion 1) :=
      -((2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)))
    ¬ Function.Surjective
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion 1) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (parabolaImmersion ∘ WithMetric.ofWithMetric) x
          (-mgradient 𝓘(ℝ, ℝ)
            (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x) = dy ∧
      dy ≠ -mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1) ∧
      mvfderiv 𝓘(ℝ, ℝ) (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x
          (-mgradient 𝓘(ℝ, ℝ)
            (Lbar ∘ parabolaImmersion ∘ WithMetric.ofWithMetric) x) = -8 ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ {w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (parabolaImmersion 1)},
          w ∈ tangentImageSubmodule 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            parabolaImmersion 1 →
          ‖w‖ = ε →
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1)
              ((ε / ‖dy‖) • dy) ≤
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1) w := by
  intro gN hf hinj gM Lbar x dy
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hnsurj : ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion 1) := by
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj ((NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm (e0 - e1))
    rw [mfderiv_parabolaImmersion] at hv
    have hv' := (NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm.injective hv
    have h0 := congrArg (inner ℝ (e0 - e1)) hv'
    simp only [e0, e1, one_smul, real_inner_smul_right, inner_sub_left, inner_add_right,
      inner_sub_right, inner_single_zero_self, inner_single_one_self, inner_single_zero_one,
      inner_single_one_zero] at h0
    norm_num at h0
  have hLbar_diff : DifferentiableAt ℝ Lbar (parabolaImmersion 1) :=
    (innerSL ℝ ((3 : ℝ) • e0 + e1)).differentiableAt
  have hLbar_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) Lbar
      (parabolaImmersion 1) :=
    hLbar_diff.mdifferentiableAt
  have hgrad_Lbar : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1) =
      (NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm ((3 : ℝ) • e0 + e1) := by
    apply (NormedSpace.fromTangentSpace (parabolaImmersion 1)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,
      mgradient_eq_gradient_of_eq rfl Lbar (parabolaImmersion 1)]
    have hg : HasGradientAt Lbar ((3 : ℝ) • e0 + e1) (parabolaImmersion 1) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((3 : ℝ) • e0 + e1)).hasFDerivAt
    exact hg.gradient
  have hproj :
      (tangentImageSubmodule 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        parabolaImmersion 1).starProjection
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1)) =
        (NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm ((2 : ℝ) • (e0 + e1)) := by
    rw [hgrad_Lbar]
    refine Submodule.eq_starProjection_of_mem_orthogonal'
      (z := (NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm (e0 - e1))
      ⟨(NormedSpace.fromTangentSpace (1 : ℝ)).symm 2, ?_⟩ ?_ ?_
    · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion 1
        ((NormedSpace.fromTangentSpace (1 : ℝ)).symm 2) =
        (NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm ((2 : ℝ) • (e0 + e1))
      rw [mfderiv_parabolaImmersion, ContinuousLinearEquiv.apply_symm_apply, one_smul]
    · rw [Submodule.mem_orthogonal]
      rintro w ⟨v, rfl⟩
      change inner ℝ
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaImmersion 1 v)
        ((NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm (e0 - e1)) = 0
      rw [mfderiv_parabolaImmersion, inner_tangentSpace_euc2]
      simp only [ContinuousLinearEquiv.apply_symm_apply, e0, e1, one_smul, real_inner_smul_left,
        inner_add_left, inner_sub_right, inner_single_zero_self, inner_single_one_self,
        inner_single_zero_one, inner_single_one_zero]
      ring
    · apply (NormedSpace.fromTangentSpace (parabolaImmersion 1)).injective
      simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
      ext i
      fin_cases i <;> simp [e0, e1] <;> ring
  have hgN : ∀ y (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y),
      inner ℝ v w = gN.inner y v w := fun _ _ _ ↦ rfl
  have hmain := mfderiv_withMetric_pullback_mgradient_of_inner_eq gN hgN hf hinj Lbar x hLbar_mdiff
  have hx1 : x.ofWithMetric = 1 := rfl
  rw [hx1, hproj] at hmain
  have hdy_eq : dy =
      -(tangentImageSubmodule 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          parabolaImmersion 1).starProjection
            (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1)) := by
    rw [hproj]
    rfl
  have hdy_ne : dy ≠ 0 := by
    intro h0
    have hinner := congrArg
      (inner ℝ ((NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm e0)) h0
    rw [inner_tangentSpace_euc2, inner_tangentSpace_euc2] at hinner
    change inner ℝ e0 (-((2 : ℝ) • (e0 + e1))) = inner ℝ e0 (0 : EuclideanSpace ℝ (Fin 2))
      at hinner
    simp only [e0, e1, inner_neg_right, real_inner_smul_right, inner_add_right,
      inner_single_zero_self, inner_single_zero_one, add_zero, mul_one,
      inner_zero_right] at hinner
    norm_num at hinner
  have hne_full : dy ≠
      -mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (parabolaImmersion 1) := by
    intro heq
    rw [hgrad_Lbar] at heq
    have hinner := congrArg
      (inner ℝ ((NormedSpace.fromTangentSpace (parabolaImmersion 1)).symm e1)) heq
    rw [inner_tangentSpace_euc2, inner_tangentSpace_euc2] at hinner
    change inner ℝ e1 (-((2 : ℝ) • (e0 + e1))) = inner ℝ e1 (-((3 : ℝ) • e0 + e1)) at hinner
    simp only [e0, e1, inner_neg_right, real_inner_smul_right, inner_add_right,
      inner_single_one_zero, inner_single_one_self, zero_add, mul_one] at hinner
    norm_num at hinner
  have hnorm_sq :
      ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) (parabolaImmersion 1)).symm
        ((2 : ℝ) • (e0 + e1))‖ ^ 2 = 8 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_euc2]
    simp only [e0, e1, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, inner_single_zero_self,
      inner_single_one_self, inner_single_zero_one, inner_single_one_zero]
    norm_num
  refine ⟨hnsurj, hmain.1, hne_full, ?_, ?_⟩
  · rw [hmain.2, hnorm_sq]
  · intro ε hε w hw_mem hw_norm
    exact constrained_steepestDescent_in_range parabolaImmersion Lbar 1
      hdy_eq hdy_ne hε hw_mem hw_norm

/-- Non-diagonal shear-scaling continuous linear equivalence `(x₀, x₁) ↦ (2 x₀ + x₁, 3 x₁)` on
`ℝ²`. -/
def shearCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * x 0 + x 1, 3 * x 1]
      invFun := fun y ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(y 0 - (1 / 3 : ℝ) * y 1) / 2, (1 / 3 : ℝ) * y 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun y ↦ by
        ext i
        fin_cases i
        · simp
          ring
        · simp }
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Smoothness of `shearCLE` at order `ω + 1`. -/
theorem contMDiff_shearCLE :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ω + 1) (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  rw [contMDiff_iff_contDiff]
  exact (shearCLE : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff

private lemma mfderiv_shearCLE_apply (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x v =
      (NormedSpace.fromTangentSpace (shearCLE x)).symm
        (shearCLE (NormedSpace.fromTangentSpace x v)) := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hf : fderiv ℝ (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x =
      (shearCLE : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (shearCLE : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.fderiv
  rw [hf]
  rfl

/-- Everywhere-injectivity of the differential of `shearCLE`. -/
theorem injective_mfderiv_shearCLE (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) := by
  intro v₁ v₂ hv
  rw [mfderiv_shearCLE_apply, mfderiv_shearCLE_apply] at hv
  exact (NormedSpace.fromTangentSpace x).injective
    (shearCLE.injective ((NormedSpace.fromTangentSpace (shearCLE x)).symm.injective hv))

/-- **Surjective linear isomorphism benchmark (`ℝ² → ℝ²`)**: for the non-diagonal shear-scaling
isomorphism `f(x₀, x₁) = (2 x₀ + x₁, 3 x₁)` and shifted quadratic objective
`Lbar(y) = (1 / 2) ‖y - c‖²`, even though the pullback metric `f* g_N` is anisotropic, `df_x` is
surjective and the pushforward of the pullback natural gradient recovers the full ambient
negative gradient `-grad Lbar(f(x))`. -/
theorem shearEquiv_pullback_ngd_witness (c x₀ : EuclideanSpace ℝ (Fin 2)) :
    let gN := riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))
    let hf := contMDiff_shearCLE
    let hinj := injective_mfderiv_shearCLE
    let gM := gN.pullback (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) hf hinj
    let Lbar : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2
    let x : WithMetric gM := WithMetric.toWithMetric gM x₀
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
          WithMetric.ofWithMetric) x
        (-mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Lbar ∘ (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
            WithMetric.ofWithMetric) x) =
      -mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Lbar (shearCLE x₀) := by
  intro gN hf hinj gM Lbar x
  have hLbar_diff : DifferentiableAt ℝ Lbar (shearCLE x₀) :=
    ((differentiableAt_id.sub_const c).norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (shearCLE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x.ofWithMetric) := by
    intro w
    obtain ⟨u, hu⟩ := shearCLE.surjective
      (NormedSpace.fromTangentSpace (shearCLE x.ofWithMetric) w)
    refine ⟨(NormedSpace.fromTangentSpace x.ofWithMetric).symm u, ?_⟩
    rw [mfderiv_shearCLE_apply, ContinuousLinearEquiv.apply_symm_apply, hu,
      ContinuousLinearEquiv.symm_apply_apply]
  exact mfderiv_withMetric_pullback_mgradient_of_surjective gN hf hinj Lbar x
    hLbar_diff.mdifferentiableAt hsurj

end Witnesses

end Optimization.NaturalGradient

end
