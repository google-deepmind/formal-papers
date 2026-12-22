module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.Integral.GeodesicXRayTransform.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-!
# Geodesically Convex Functions, Udrişte's Gradient Criterion, and Greene–Wu Subharmonicity

This module develops the intrinsic calculus of geodesically convex scalar functions on
finite-dimensional Riemannian manifolds without assuming geodesic completeness:
1. Geodesic convexity `TauCeti.Manifold.IsGeodesicallyConvex`, convex-cone closure properties
   (constants, addition, nonnegative scalar multiplication, pointwise supremum), pullback
   invariance under local and global Riemannian isometries, and convexity of compositions `u ∘ γ`
   on convex parameter sets and closed intervals `[a, b]`.
2. Udrişte's first-order supporting-hyperplane characterization
   `TauCeti.Manifold.isGeodesicallyConvex_iff_inner_mgradient_le` for differentiable functions on
   smooth boundaryless Hausdorff Riemannian manifolds, established on `TauCeti.Manifold.expDomain`
   via finite-endpoint geodesic extension.
3. Second-order covariant Hessian characterization
   `TauCeti.Manifold.isGeodesicallyConvex_iff_hessian_self_nonneg` and Greene–Wu's subharmonicity
   theorem `TauCeti.Manifold.laplaceBeltrami_nonneg_of_isGeodesicallyConvex` (`0 ≤ Δ_g u`) for
   `C^2` geodesically convex functions.
4. Equivalence with linear convexity on finite-dimensional real inner-product spaces and concrete
   positive, negative, and subharmonic non-convex sharpness witnesses on
   `EuclideanSpace ℝ (Fin 2)` in `namespace Riemannian`.

## Main declarations

* `TauCeti.Manifold.IsGeodesicallyConvex`, `TauCeti.Manifold.isGeodesicallyConvex_def`,
  `TauCeti.Manifold.isGeodesicallyConvex_iff`
* `TauCeti.Manifold.isGeodesicallyConvex_const`, `TauCeti.Manifold.isGeodesicallyConvex_zero`,
  `TauCeti.Manifold.IsGeodesicallyConvex.add`,
  `TauCeti.Manifold.IsGeodesicallyConvex.smul_nonneg`,
  `TauCeti.Manifold.IsGeodesicallyConvex.sup`,
  `TauCeti.Manifold.IsGeodesicallyConvex.comp_isLocalRiemannianIsometry`,
  `TauCeti.RiemannianIsometry.isGeodesicallyConvex_comp_iff`
* `TauCeti.Manifold.IsGeodesicallyConvex.convexOn_comp_geodesicOn`,
  `TauCeti.Manifold.convexOn_comp_geodesic_of_isGeodesicallyConvex`
* `TauCeti.Manifold.IsGeodesicallyConvex.inner_mgradient_le`,
  `TauCeti.Manifold.isGeodesicallyConvex_of_inner_le`,
  `TauCeti.Manifold.isGeodesicallyConvex_iff_inner_mgradient_le`
* `TauCeti.Manifold.isGeodesicallyConvex_of_hessian_self_nonneg`,
  `TauCeti.Manifold.hessian_self_nonneg_of_isGeodesicallyConvex`,
  `TauCeti.Manifold.isGeodesicallyConvex_iff_hessian_self_nonneg`,
  `TauCeti.Manifold.laplaceBeltrami_nonneg_of_isGeodesicallyConvex`
* `TauCeti.Manifold.isGeodesicallyConvex_model_space_iff_convexOn_univ`
* `Riemannian.geodesicallyConvex_norm_sq_euclidean2`,
  `Riemannian.not_isGeodesicallyConvex_neg_norm_sq_euclidean2`,
  `Riemannian.saddleSubharmonicEuclidean2`,
  `Riemannian.laplaceBeltrami_saddleSubharmonicEuclidean2`,
  `Riemannian.not_isGeodesicallyConvex_saddleSubharmonicEuclidean2`,
  `Riemannian.laplaceBeltrami_nonneg_and_not_isGeodesicallyConvex_euclidean2`

## References

* Absos Ali Shaikh, Chandan Kumar Mondal, *Some results on $\eta$-Ricci Soliton and gradient
  $\rho$-Einstein soliton in a complete Riemannian manifold*, arXiv:1808.04789 (2018) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Bundle CovariantDerivative Filter Manifold Set
open PaperLib.Geometry.Integral.GeodesicXRayTransform
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Geodesic Convexity, Cone Closure, Isometry Pullbacks, and Geodesic Composition -/

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- A scalar function `u : M → ℝ` on a Riemannian manifold is **geodesically convex** if for every
geodesic segment `γ : ℝ → M` on `[0, 1]` and every parameter `t ∈ [0, 1]`,
`u (γ t) ≤ (1 - t) * u (γ 0) + t * u (γ 1)`. -/
def IsGeodesicallyConvex (u : M → ℝ) : Prop :=
  ∀ (γ : ℝ → M), IsGeodesicCurveOn I γ (Set.Icc (0 : ℝ) 1) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u (γ t) ≤ (1 - t) * u (γ 0) + t * u (γ 1)

variable (I M) in
/-- Definitional formula for `TauCeti.Manifold.IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvex_def (u : M → ℝ) :
    IsGeodesicallyConvex I M u =
      (∀ (γ : ℝ → M), IsGeodesicCurveOn I γ (Set.Icc (0 : ℝ) 1) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, u (γ t) ≤ (1 - t) * u (γ 0) + t * u (γ 1)) := rfl

@[simp, grind =]
theorem isGeodesicallyConvex_iff {u : M → ℝ} :
    IsGeodesicallyConvex I M u ↔
      ∀ (γ : ℝ → M), IsGeodesicCurveOn I γ (Set.Icc (0 : ℝ) 1) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, u (γ t) ≤ (1 - t) * u (γ 0) + t * u (γ 1) := Iff.rfl

variable (I M) in
/-- Every constant scalar function on a Riemannian manifold is geodesically convex. -/
theorem isGeodesicallyConvex_const (c : ℝ) :
    IsGeodesicallyConvex I M (fun _ : M ↦ c) :=
  fun _ _ t _ ↦ by linarith

variable (I M) in
/-- The zero function on a Riemannian manifold is geodesically convex. -/
theorem isGeodesicallyConvex_zero : IsGeodesicallyConvex I M (0 : M → ℝ) :=
  isGeodesicallyConvex_const I M 0

/-- Pointwise sum of two geodesically convex functions is geodesically convex. -/
theorem IsGeodesicallyConvex.add {u v : M → ℝ}
    (hu : IsGeodesicallyConvex I M u) (hv : IsGeodesicallyConvex I M v) :
    IsGeodesicallyConvex I M (u + v) := by
  intro γ hγ t ht
  have h1 := hu γ hγ t ht
  have h2 := hv γ hγ t ht
  dsimp only [Pi.add_apply]
  linarith

/-- Nonnegative scalar multiple of a geodesically convex function is geodesically convex. -/
theorem IsGeodesicallyConvex.smul_nonneg {u : M → ℝ}
    (hu : IsGeodesicallyConvex I M u) {c : ℝ} (hc : 0 ≤ c) :
    IsGeodesicallyConvex I M (c • u) := by
  intro γ hγ t ht
  have h := mul_le_mul_of_nonneg_left (hu γ hγ t ht) hc
  dsimp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Pointwise supremum of two geodesically convex functions is geodesically convex. -/
theorem IsGeodesicallyConvex.sup {u v : M → ℝ}
    (hu : IsGeodesicallyConvex I M u) (hv : IsGeodesicallyConvex I M v) :
    IsGeodesicallyConvex I M (u ⊔ v) := by
  intro γ hγ t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  dsimp only [Pi.sup_apply]
  refine sup_le ?_ ?_
  · calc u (γ t)
        ≤ (1 - t) * u (γ 0) + t * u (γ 1) := hu γ hγ t ht
      _ ≤ (1 - t) * (u (γ 0) ⊔ v (γ 0)) + t * (u (γ 1) ⊔ v (γ 1)) := by
        gcongr <;> exact le_sup_left
  · calc v (γ t)
        ≤ (1 - t) * v (γ 0) + t * v (γ 1) := hv γ hγ t ht
      _ ≤ (1 - t) * (u (γ 0) ⊔ v (γ 0)) + t * (u (γ 1) ⊔ v (γ 1)) := by
        gcongr <;> exact le_sup_right

section Pullback
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- Pulling back a geodesically convex function along a local Riemannian isometry preserves
geodesic convexity. -/
theorem IsGeodesicallyConvex.comp_isLocalRiemannianIsometry {u : N → ℝ}
    (hu : IsGeodesicallyConvex J N u) {f : M → N} (hf : IsLocalRiemannianIsometry I J f) :
    IsGeodesicallyConvex I M (u ∘ f) :=
  fun γ hγ t ht ↦ hu (f ∘ γ) (hf.isGeodesicCurveOn_comp hγ) t ht

/-- A global Riemannian isometry preserves and reflects geodesic convexity under pullback. -/
theorem _root_.TauCeti.RiemannianIsometry.isGeodesicallyConvex_comp_iff
    (Φ : RiemannianIsometry I J M N) {u : N → ℝ} :
    IsGeodesicallyConvex I M (u ∘ Φ) ↔ IsGeodesicallyConvex J N u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry⟩
  have h' := h.comp_isLocalRiemannianIsometry Φ.symm.isLocalRiemannianIsometry
  have hcomp : (u ∘ Φ) ∘ Φ.symm = u := funext fun y ↦ congrArg u (Φ.apply_symm_apply y)
  rwa [hcomp] at h'

end Pullback

/-- Composing a geodesically convex function with a geodesic on any convex parameter set `s ⊆ ℝ`
produces a convex real function on `s`. -/
theorem IsGeodesicallyConvex.convexOn_comp_geodesicOn {u : M → ℝ}
    (hu : IsGeodesicallyConvex I M u) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hs : Convex ℝ s) :
    ConvexOn ℝ s (u ∘ γ) := by
  refine ⟨hs, fun s₀ hs₀ s₁ hs₁ p q hp hq hpq ↦ ?_⟩
  have hmaps : MapsTo (fun t : ℝ ↦ (s₁ - s₀) * t + s₀) (Set.Icc (0 : ℝ) 1) s := by
    intro t ht
    have heq : (s₁ - s₀) * t + s₀ = (1 - t) • s₀ + t • s₁ := by
      simp only [smul_eq_mul]
      ring
    dsimp only
    rw [heq]
    exact hs hs₀ hs₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_aff : IsGeodesicCurveOn I (γ ∘ fun t : ℝ ↦ (s₁ - s₀) * t + s₀) (Set.Icc (0 : ℝ) 1) :=
    hγ.comp_affine (s₁ - s₀) s₀ (uniqueDiffOn_Icc zero_lt_one) hmaps
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hineq := hu _ hγ_aff q hq_mem
  have hp_eq : 1 - q = p := by linarith
  have harg : (s₁ - s₀) * q + s₀ = p • s₀ + q • s₁ := by
    simp only [smul_eq_mul, ← hp_eq]
    ring
  simpa only [Function.comp_apply, mul_zero, zero_add, mul_one, sub_add_cancel, harg, hp_eq,
    smul_eq_mul] using hineq

/-- Composing a geodesically convex function with a geodesic on `[a, b]` yields a convex function
on `[a, b]`. -/
theorem convexOn_comp_geodesic_of_isGeodesicallyConvex {u : M → ℝ}
    (hu : IsGeodesicallyConvex I M u) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) (u ∘ γ) :=
  hu.convexOn_comp_geodesicOn hγ (convex_Icc a b)

/-- **Second-order sufficiency for geodesic convexity.** On any `C^2` Riemannian manifold with
`C^1` metric, a `C^2` scalar function whose covariant Hessian is positive semidefinite everywhere
is geodesically convex. -/
theorem isGeodesicallyConvex_of_hessian_self_nonneg {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hhess : ∀ (x : M) (v : TangentSpace I x), 0 ≤ hessian I u x v v) :
    IsGeodesicallyConvex I M u := by
  intro γ hγ t ht
  set s : Set ℝ := Set.Icc (0 : ℝ) 1
  have hcont : ContinuousOn (u ∘ γ) s := hu.continuous.comp_continuousOn hγ.continuousOn
  have hint : interior s = Set.Ioo (0 : ℝ) 1 := interior_Icc
  have hf' : ∀ r ∈ interior s,
      HasDerivWithinAt (u ∘ γ) (derivWithin (u ∘ γ) s r) (interior s) r := by
    intro r hr
    have hrs : r ∈ s := interior_subset hr
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) u (γ r) := (hu (γ r)).mdifferentiableAt two_ne_zero
    have hd : HasDerivWithinAt (u ∘ γ) (mvfderiv I u (γ r) (curveVelocityWithin I γ s r)) s r :=
      hasDerivWithinAt_comp_curve hmd
        (hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn r hrs))
    have heq : derivWithin (u ∘ γ) s r = mvfderiv I u (γ r) (curveVelocityWithin I γ s r) :=
      hd.derivWithin (hγ.uniqueDiffOn r hrs)
    rw [heq]
    exact hd.mono interior_subset
  have hf'' : ∀ r ∈ interior s, HasDerivWithinAt (derivWithin (u ∘ γ) s)
      (hessian I u (γ r) (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r))
      (interior s) r := by
    intro r hr
    exact (hasDerivWithinAt_derivWithin_comp_geodesic hγ (fun q _ ↦ hu (γ q))
      (interior_subset hr)).mono interior_subset
  have hconv : ConvexOn ℝ s (u ∘ γ) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont hf' hf''
      fun r _ ↦ hhess (γ r) (curveVelocityWithin I γ s r)
  have hcomb := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one] using hcomb

end Basic

/-! ### 2. Udrişte's First-Order Gradient Characterization -/

section FirstOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **First-order necessity for geodesic convexity.** If `u` is geodesically convex and
differentiable at `x`, then `⟪mgradient I u x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x` for every
`v ∈ expDomain I M x`. -/
theorem IsGeodesicallyConvex.inner_mgradient_le {u : M → ℝ}
    (hconv : IsGeodesicallyConvex I M u) {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    {v : TangentSpace I x} (hv : v ∈ expDomain I M x) :
    ⟪mgradient I u x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let γ : ℝ → M := maximalGeodesic I M x v
  have h1 : (1 : ℝ) ∈ geodesicInterval I M x v := mem_expDomain_iff.mp hv
  have h0 : (0 : ℝ) ∈ geodesicInterval I M x v := zero_mem_geodesicInterval
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ geodesicInterval I M x v :=
    ordConnected_geodesicInterval.out h0 h1
  have hγFrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x v
  have hγIcc : IsGeodesicCurveOn I γ (Set.Icc (0 : ℝ) 1) :=
    hγFrom.isGeodesicCurveOn.mono (uniqueDiffOn_Icc zero_lt_one) hIcc
  have hconv_γ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (u ∘ γ) :=
    convexOn_comp_geodesic_of_isGeodesicallyConvex hconv hγIcc
  have hγ0 : γ 0 = x := maximalGeodesic_zero x v
  have hu0 : MDifferentiableAt I 𝓘(ℝ, ℝ) u (γ 0) := hγ0.symm ▸ hu
  have hmf_γ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hγFrom.hasMFDerivAt_zero (isOpen_geodesicInterval.mem_nhds h0)
  have hd0 : HasDerivAt (u ∘ γ) (mvfderiv I u (γ 0) v) 0 :=
    hasDerivAt_comp_curve hu0 hmf_γ
  have hd_eq : mvfderiv I u (γ 0) v = ⟪mgradient I u x, v⟫_ℝ := by
    rw [inner_mgradient]
    exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, ℝ)) (f := u) hγ0) v
  rw [hd_eq] at hd0
  have hγ1 : γ 1 = riemannianExp I M x v := (riemannianExp_def x v).symm
  have hslope := hconv_γ.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hd0
  simpa only [slope_def_field, Function.comp_apply, sub_zero, div_one, hγ0, hγ1] using hslope

/-- **First-order supporting-vector sufficiency for geodesic convexity.** If a tangent vector field
`X` satisfies `⟪X x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x` on `expDomain I M x` at every `x : M`,
then `u` is geodesically convex (with no differentiability assumption on `u`). -/
theorem isGeodesicallyConvex_of_inner_le {u : M → ℝ} (X : Π x : M, TangentSpace I x)
    (hX : ∀ (x : M) (v : TangentSpace I x), v ∈ expDomain I M x →
      ⟪X x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x) :
    IsGeodesicallyConvex I M u := by
  let _ : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro γ hγ t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  have hγ_oo : IsGeodesicCurveOn I γ (Set.Ioo (0 : ℝ) 1) :=
    hγ.mono (uniqueDiffOn_Ioo 0 1) Ioo_subset_Icc_self
  obtain ⟨c, hc, d, hd, δ, hδ, heq⟩ :=
    hγ_oo.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc zero_lt_one hγ.continuousOn
  have h0_cd : (0 : ℝ) ∈ Set.Ioo c d := ⟨hc, zero_lt_one.trans hd⟩
  have ht_cd : t ∈ Set.Ioo c d := ⟨hc.trans ht0, ht1.trans hd⟩
  have h1_cd : (1 : ℝ) ∈ Set.Ioo c d := ⟨hc.trans zero_lt_one, hd⟩
  set w : TangentSpace I (δ t) := curveVelocity I δ t
  have hmem_left : (-t) • w ∈ expDomain I M (δ t) := by
    rw [← mem_geodesicInterval_iff_smul_mem_expDomain]
    simpa only [zero_sub] using hδ.sub_mem_geodesicInterval ht_cd h0_cd
  have hmem_right : (1 - t) • w ∈ expDomain I M (δ t) :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp (hδ.sub_mem_geodesicInterval ht_cd h1_cd)
  have hexp_left : riemannianExp I M (δ t) ((-t) • w) = γ 0 := by
    rw [riemannianExp_smul, show (-t : ℝ) = 0 - t by ring, hδ.maximalGeodesic_sub_eq ht_cd h0_cd,
      heq (left_mem_Icc.mpr zero_le_one)]
  have hexp_right : riemannianExp I M (δ t) ((1 - t) • w) = γ 1 := by
    rw [riemannianExp_smul, hδ.maximalGeodesic_sub_eq ht_cd h1_cd,
      heq (right_mem_Icc.mpr zero_le_one)]
  have hδt : δ t = γ t := heq ht
  have hleft := hX (δ t) ((-t) • w) hmem_left
  have hright := hX (δ t) ((1 - t) • w) hmem_right
  rw [real_inner_smul_right, hexp_left, hδt] at hleft
  rw [real_inner_smul_right, hexp_right, hδt] at hright
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb1 := mul_le_mul_of_nonneg_left hleft h1mt.le
  have hcomb2 := mul_le_mul_of_nonneg_left hright ht0.le
  linarith

/-- **Udrişte's first-order gradient characterization of geodesic convexity.** On a smooth
boundaryless Hausdorff Riemannian manifold, a differentiable function `u : M → ℝ` is geodesically
convex if and only if `⟪mgradient I u x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x` for every `x : M`
and every `v ∈ expDomain I M x`. -/
theorem isGeodesicallyConvex_iff_inner_mgradient_le {u : M → ℝ}
    (hu : MDifferentiable I 𝓘(ℝ) u) :
    IsGeodesicallyConvex I M u ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ expDomain I M x →
        ⟪mgradient I u x, v⟫_ℝ ≤ u (riemannianExp I M x v) - u x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨fun hconv x _ hv ↦ hconv.inner_mgradient_le (hu x) hv,
    isGeodesicallyConvex_of_inner_le (mgradient I u)⟩

end FirstOrder

/-! ### 3. Covariant Hessian Necessity and Greene–Wu Subharmonicity -/

section SecondOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Second-order necessity for geodesic convexity.** On a smooth boundaryless Riemannian
manifold, every `C^2` geodesically convex function `u : M → ℝ` has positive semidefinite covariant
Hessian at every point. -/
theorem hessian_self_nonneg_of_isGeodesicallyConvex {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hconv : IsGeodesicallyConvex I M u)
    (x : M) (v : TangentSpace I x) :
    0 ≤ hessian I u x v v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨a, b, _, h0_ab, γ, hγFrom⟩ := exists_geodesicCurveOnFrom_Ioo (I := I) (M := M) x v
  set ε : ℝ := min (-a) b / 2 with hε_def
  have hε : 0 < ε := by
    have ha : 0 < -a := neg_pos.mpr h0_ab.1
    exact half_pos (lt_min ha h0_ab.2)
  have hsub : Set.Icc (-ε) ε ⊆ Set.Ioo a b := by
    intro r hr
    have hmin_a : min (-a) b ≤ -a := min_le_left _ _
    have hmin_b : min (-a) b ≤ b := min_le_right _ _
    exact ⟨by linarith [hr.1, hε_def], by linarith [hr.2, hε_def]⟩
  set s : Set ℝ := Set.Icc (-ε) ε
  have hneg_lt : -ε < ε := by linarith
  have h0_s : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hγs : IsGeodesicCurveOnFrom I γ s x v :=
    hγFrom.mono (uniqueDiffOn_Icc hneg_lt) hsub h0_s
  have hconv_s : ConvexOn ℝ s (u ∘ γ) :=
    convexOn_comp_geodesic_of_isGeodesicallyConvex hconv hγs.isGeodesicCurveOn
  have hdiff_s : DifferentiableOn ℝ (u ∘ γ) s := by
    intro r hr
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) u (γ r) := (hu (γ r)).mdifferentiableAt two_ne_zero
    exact (hasDerivWithinAt_comp_curve hmd
      (hasMFDerivWithinAt_curveVelocityWithin
        (hγs.isGeodesicCurveOn.mdifferentiableOn r hr))).differentiableWithinAt
  have hmono : MonotoneOn (derivWithin (u ∘ γ) s) s := hconv_s.monotoneOn_derivWithin hdiff_s
  set g : ℝ → ℝ := derivWithin (u ∘ γ) s
  set g' : ℝ := hessian I u (γ 0) (curveVelocityWithin I γ s 0) (curveVelocityWithin I γ s 0)
  have hg_deriv : HasDerivWithinAt g g' s 0 :=
    hasDerivWithinAt_derivWithin_comp_geodesic hγs.isGeodesicCurveOn (fun r _ ↦ hu (γ r)) h0_s
  have hg_right : HasDerivWithinAt g g' (Set.Ioi 0) 0 :=
    (hg_deriv.hasDerivAt (Icc_mem_nhds (by linarith) hε)).hasDerivWithinAt
  have htend : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hg_right
  have hnonneg_slope : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 r := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hrs : r ∈ s := ⟨by linarith [hr.1], hr.2.le⟩
    have hle : g 0 ≤ g r := hmono h0_s hrs hr.1.le
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hle) hr.1.le
  have hg'_nonneg : 0 ≤ g' := ge_of_tendsto htend hnonneg_slope
  have hinit_hess : g' = hessian I u x v v :=
    congrArg (fun z : TangentBundle I M ↦ hessian I u z.proj z.snd z.snd) hγs.initial_eq
  rwa [hinit_hess] at hg'_nonneg

/-- **Second-order covariant Hessian characterization of geodesic convexity.** On a smooth
boundaryless Riemannian manifold, a `C^2` function `u : M → ℝ` is geodesically convex if and only
if `0 ≤ hessian I u x v v` for every `x : M` and `v : TangentSpace I x`. -/
theorem isGeodesicallyConvex_iff_hessian_self_nonneg {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    IsGeodesicallyConvex I M u ↔ ∀ (x : M) (v : TangentSpace I x), 0 ≤ hessian I u x v v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ⟨hessian_self_nonneg_of_isGeodesicallyConvex hu,
    isGeodesicallyConvex_of_hessian_self_nonneg hu⟩

/-- **Greene–Wu subharmonicity theorem (1971).** On a smooth boundaryless Riemannian manifold,
every `C^2` geodesically convex scalar function `u : M → ℝ` satisfies
`0 ≤ laplaceBeltrami I u x` at every point `x : M`. -/
theorem laplaceBeltrami_nonneg_of_isGeodesicallyConvex {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hconv : IsGeodesicallyConvex I M u) (x : M) :
    0 ≤ laplaceBeltrami I u x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [laplaceBeltrami_eq_sum_hessian I u x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦ hessian_self_nonneg_of_isGeodesicallyConvex hu hconv x _

end SecondOrder

/-! ### 4. Equivalence with Linear Convexity on Inner-Product Spaces -/

section ModelSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a finite-dimensional real inner-product space endowed with its flat Riemannian metric,
geodesic convexity of `u : F → ℝ` coincides with linear convexity on `Set.univ` (without any
regularity assumption on `u`). -/
theorem isGeodesicallyConvex_model_space_iff_convexOn_univ {u : F → ℝ} :
    IsGeodesicallyConvex 𝓘(ℝ, F) F u ↔ ConvexOn ℝ Set.univ u := by
  refine ⟨fun hu ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun hu γ hγ t ht ↦ ?_⟩
  · have hγ : IsGeodesicCurveOn 𝓘(ℝ, F) (fun r : ℝ ↦ x + r • (y - x)) (Set.Icc (0 : ℝ) 1) :=
      ((isGeodesicCurveOn_univ (I := 𝓘(ℝ, F))).mpr
        (isGeodesicCurve_add_smul x (y - x))).mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hineq := hu _ hγ b hb_mem
    have ha_eq : 1 - b = a := by linarith
    have hpt : x + b • (y - x) = a • x + b • y := by
      rw [← ha_eq]
      module
    have h1 : x + (1 : ℝ) • (y - x) = y := by module
    simpa only [zero_smul, add_zero, h1, hpt, ha_eq, smul_eq_mul] using hineq
  · obtain ⟨p, v, hpv⟩ := (isGeodesicCurveOn_iff_exists_eqOn_add_smul
      (uniqueDiffOn_Icc zero_lt_one) isPreconnected_Icc).mp hγ
    have h0 : γ 0 = p := by simpa using hpv (left_mem_Icc.mpr zero_le_one)
    have h1 : γ 1 = p + v := by simpa using hpv (right_mem_Icc.mpr zero_le_one)
    have hcomb : γ t = (1 - t) • γ 0 + t • γ 1 := by
      rw [hpv ht, h0, h1]
      module
    rw [hcomb]
    simpa only [smul_eq_mul] using hu.2 trivial trivial (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)

end ModelSpace

end TauCeti.Manifold

/-! ### 5. Concrete Sharpness Witnesses on the Euclidean Plane -/

namespace Riemannian

open TauCeti.Manifold

private lemma hessian_norm_sq_self_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    hessian 𝓘(ℝ, F) (fun z : F ↦ ‖z‖ ^ 2) x v v = 2 * ‖v‖ ^ 2 := by
  have hfd : ∀ y : F, HasFDerivAt (fun z : F ↦ ‖z‖ ^ 2)
      ((InnerProductSpace.toDual ℝ F) ((2 : ℝ) • y)) y := fun y ↦
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv (by ext w; simp)
  have hgrad_eq : gradient (fun y : F ↦ ‖y‖ ^ 2) = fun y : F ↦ (2 : ℝ) • y := by
    ext y
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd y)).gradient
  have hgrad : DifferentiableAt ℝ (gradient (fun y : F ↦ ‖y‖ ^ 2)) x := by
    rw [hgrad_eq]
    exact differentiableAt_id.const_smul (2 : ℝ)
  rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply]
  have hfd_eq : fderiv ℝ (fun z : F ↦ ‖z‖ ^ 2) =
      ((InnerProductSpace.toDual ℝ F).toContinuousLinearMap) ∘ (fun y : F ↦ (2 : ℝ) • y) := by
    ext y w
    exact DFunLike.congr_fun (hfd y).fderiv w
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : F ↦ ‖z‖ ^ 2)) x =
      ((InnerProductSpace.toDual ℝ F).toContinuousLinearMap).comp
        ((2 : ℝ) • ContinuousLinearMap.id ℝ F) := by
    rw [hfd_eq]
    exact (((InnerProductSpace.toDual ℝ F).toContinuousLinearMap.hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul (2 : ℝ))).fderiv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hfd2]
  change (InnerProductSpace.toDual ℝ F ((2 : ℝ) • NormedSpace.fromTangentSpace x v))
    (NormedSpace.fromTangentSpace x v) = _
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_tangentSpace_vectorSpace]

private lemma laplaceBeltrami_proj_sq_euclidean {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2) x = 2 := by
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  let q : EuclideanSpace ℝ (Fin n) → ℝ := (fun r : ℝ ↦ r ^ 2) ∘ ℓ
  have hq_smooth : ContDiff ℝ 2 q := (contDiff_id.pow 2).comp ℓ.contDiff
  change laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q x = 2
  rw [laplaceBeltrami_eq_laplacian hq_smooth x]
  have hfd : ∀ y : EuclideanSpace ℝ (Fin n), HasFDerivAt q ((2 * ℓ y) • ℓ) y := fun y ↦ by
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ℓ y) (ℓ y) := by
      simpa using hasDerivAt_pow 2 (ℓ y)
    exact hpow.comp_hasFDerivAt y ℓ.hasFDerivAt
  have hfd_eq : fderiv ℝ q = fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * ℓ y) • ℓ :=
    funext fun y ↦ (hfd y).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ q) x := by
    rw [hfd_eq]
    exact (ℓ.differentiableAt.const_mul 2).smul_const ℓ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ q y (b j)) x (b j) =
        if j = i then (2 : ℝ) else 0 := by
    intro j
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ q y (b j)) =
        fun y ↦ (2 * ℓ (b j)) * ℓ y := by
      funext y
      rw [hfd_eq, smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * ℓ (b j)) * ℓ y)
        ((2 * ℓ (b j)) • ℓ) x := by
      simpa [smul_eq_mul] using ℓ.hasFDerivAt.const_mul (2 * ℓ (b j))
    rw [hd.fderiv, smul_apply, smul_eq_mul]
    have hbj : ℓ (b j) = if j = i then (1 : ℝ) else 0 := by
      simp [ℓ, b, eq_comm]
    rw [hbj]
    split_ifs <;> norm_num
  simp [hterm]

/-- **Positive Euclidean-plane witness.** On `EuclideanSpace ℝ (Fin 2)`, `u(x) = ‖x‖ ^ 2` is
geodesically convex and satisfies `0 ≤ hessian` (`= 2 ‖v‖ ^ 2`) and `0 ≤ laplaceBeltrami` (`= 4`)
everywhere. -/
theorem geodesicallyConvex_norm_sq_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let u : V → ℝ := fun x ↦ ‖x‖ ^ 2
    IsGeodesicallyConvex 𝓘(ℝ, V) V u ∧
      (∀ (x : V) (v : TangentSpace 𝓘(ℝ, V) x), 0 ≤ hessian 𝓘(ℝ, V) u x v v) ∧
      ∀ x : V, laplaceBeltrami 𝓘(ℝ, V) u x = 4 ∧ 0 ≤ laplaceBeltrami 𝓘(ℝ, V) u x := by
  intro V u
  have hu_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 u := (contDiff_norm_sq ℝ (E := V) (n := 2)).contMDiff
  have hhess : ∀ (x : V) (v : TangentSpace 𝓘(ℝ, V) x), 0 ≤ hessian 𝓘(ℝ, V) u x v v := by
    intro x v
    rw [hessian_norm_sq_self_eq x v]
    positivity
  have hconv : IsGeodesicallyConvex 𝓘(ℝ, V) V u :=
    isGeodesicallyConvex_of_hessian_self_nonneg hu_smooth hhess
  refine ⟨hconv, hhess, fun x ↦ ?_⟩
  have hlap : laplaceBeltrami 𝓘(ℝ, V) u x = 4 := by
    rw [laplaceBeltrami_norm_sq x, finrank_euclideanSpace_fin]
    norm_num
  exact ⟨hlap, by linarith⟩

/-- **Negative Euclidean-plane witness.** On `EuclideanSpace ℝ (Fin 2)`, `v(x) = -‖x‖ ^ 2` has
`laplaceBeltrami = -4 < 0` everywhere and is not geodesically convex. -/
theorem not_isGeodesicallyConvex_neg_norm_sq_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let v : V → ℝ := fun x ↦ -‖x‖ ^ 2
    (∀ x : V, laplaceBeltrami 𝓘(ℝ, V) v x = -4) ∧
      ¬ IsGeodesicallyConvex 𝓘(ℝ, V) V v := by
  intro V v
  have hu_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun x : V ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := V) (n := 2)).contMDiff
  have hlap : ∀ x : V, laplaceBeltrami 𝓘(ℝ, V) v x = -4 := by
    intro x
    change laplaceBeltrami 𝓘(ℝ, V) (-(fun y : V ↦ ‖y‖ ^ 2)) x = -4
    rw [laplaceBeltrami_neg 𝓘(ℝ, V) hu_smooth x, laplaceBeltrami_norm_sq x,
      finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hlap, fun hconv ↦ ?_⟩
  have hnonneg := laplaceBeltrami_nonneg_of_isGeodesicallyConvex hu_smooth.neg hconv (0 : V)
  have h0 : laplaceBeltrami 𝓘(ℝ, V) v 0 = -4 := hlap 0
  linarith

/-- The quadratic saddle function `w(x) = (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)`, which is strictly subharmonic (`Δ w = 1`) yet not geodesically
convex. -/
def saddleSubharmonicEuclidean2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2

/-- Definitional formula for `Riemannian.saddleSubharmonicEuclidean2`. -/
theorem saddleSubharmonicEuclidean2_def :
    saddleSubharmonicEuclidean2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

@[simp, grind =]
theorem saddleSubharmonicEuclidean2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddleSubharmonicEuclidean2 x = (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

/-- The saddle function `w(x) = (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)` has
constant Laplace–Beltrami value `1` (hence `0 ≤ Δ w`) everywhere. -/
theorem laplaceBeltrami_saddleSubharmonicEuclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) saddleSubharmonicEuclidean2 x = 1 := by
  let V := EuclideanSpace ℝ (Fin 2)
  have h0 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun y : V ↦ (y 0) ^ 2) :=
    (((EuclideanSpace.proj (0 : Fin 2) : V →L[ℝ] ℝ).contDiff (n := 2)).pow 2).contMDiff
  have h1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun y : V ↦ (y 1) ^ 2) :=
    (((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff (n := 2)).pow 2).contMDiff
  have h1s : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 ((1 / 2 : ℝ) • fun y : V ↦ (y 1) ^ 2) :=
    ((((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff (n := 2)).pow 2).const_smul
      (1 / 2 : ℝ)).contMDiff
  have heq : (saddleSubharmonicEuclidean2 : V → ℝ) =
      (fun y : V ↦ (y 0) ^ 2) - (1 / 2 : ℝ) • (fun y : V ↦ (y 1) ^ 2) := by
    ext y
    simp [saddleSubharmonicEuclidean2_apply]
  rw [heq, laplaceBeltrami_sub 𝓘(ℝ, V) h0 h1s x,
    laplaceBeltrami_smul 𝓘(ℝ, V) (1 / 2 : ℝ) h1 x,
    laplaceBeltrami_proj_sq_euclidean 0 x, laplaceBeltrami_proj_sq_euclidean 1 x]
  norm_num

/-- The subharmonic saddle `w(x) = (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2` is not geodesically convex on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isGeodesicallyConvex_saddleSubharmonicEuclidean2 :
    ¬ IsGeodesicallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      saddleSubharmonicEuclidean2 := by
  let V := EuclideanSpace ℝ (Fin 2)
  let e₁ : V := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let γ : ℝ → V := fun t ↦ (0 : V) + t • e₁
  intro hconv
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, V) γ (Set.Icc (0 : ℝ) 1) :=
    ((isGeodesicCurveOn_univ (I := 𝓘(ℝ, V))).mpr
      (isGeodesicCurve_add_smul (0 : V) e₁)).mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hineq := hconv γ hγ (1 / 2 : ℝ) hmid
  have h0 : saddleSubharmonicEuclidean2 (γ 0) = 0 := by
    simp [γ, e₁, saddleSubharmonicEuclidean2_apply]
  have h1 : saddleSubharmonicEuclidean2 (γ 1) = -1 / 2 := by
    simp [γ, e₁, saddleSubharmonicEuclidean2_apply]
    norm_num
  have hγ_half : γ (1 / 2) = EuclideanSpace.single (1 : Fin 2) (1 / 2 : ℝ) := by
    ext i
    change ((0 : V) + (1 / 2 : ℝ) • e₁).ofLp i = _
    rw [zero_add]
    change (1 / 2 : ℝ) * e₁.ofLp i = _
    simp [e₁]
  have hhalf : saddleSubharmonicEuclidean2 (γ (1 / 2)) = -1 / 8 := by
    rw [hγ_half]
    simp [saddleSubharmonicEuclidean2_apply]
    norm_num
  rw [h0, h1, hhalf] at hineq
  norm_num at hineq

/-- **Converse sharpness witness for Greene–Wu subharmonicity.** On `EuclideanSpace ℝ (Fin 2)`,
`w(x) = (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2` is smooth and satisfies `0 ≤ laplaceBeltrami` (`Δ w = 1`)
everywhere, yet
`¬ IsGeodesicallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) w`. -/
theorem laplaceBeltrami_nonneg_and_not_isGeodesicallyConvex_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let w : V → ℝ := fun x ↦ (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ w ∧
      (∀ x : V, laplaceBeltrami 𝓘(ℝ, V) w x = 1 ∧ 0 ≤ laplaceBeltrami 𝓘(ℝ, V) w x) ∧
      ¬ IsGeodesicallyConvex 𝓘(ℝ, V) V w := by
  intro V w
  have hw_eq : w = saddleSubharmonicEuclidean2 := rfl
  have hw_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ w := by
    have hcd : ContDiff ℝ ∞ w :=
      (((EuclideanSpace.proj (0 : Fin 2) : V →L[ℝ] ℝ).contDiff.pow 2).sub
        (((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff.pow 2).const_smul (1 / 2 : ℝ)))
    exact hcd.contMDiff
  refine ⟨hw_smooth, fun x ↦ ?_, hw_eq ▸ not_isGeodesicallyConvex_saddleSubharmonicEuclidean2⟩
  have hlap : laplaceBeltrami 𝓘(ℝ, V) w x = 1 :=
    hw_eq ▸ laplaceBeltrami_saddleSubharmonicEuclidean2 x
  exact ⟨hlap, by linarith⟩

end Riemannian
