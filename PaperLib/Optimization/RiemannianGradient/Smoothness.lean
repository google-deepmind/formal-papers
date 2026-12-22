/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.RiemannianGradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Riemannian Lipschitz-Continuous Gradients and the Riemannian Descent Lemma

Reusable first-order smoothness and descent infrastructure on canonical `TauCeti` smooth Riemannian
manifolds:

1. **`Optimization.HasRiemannianLipschitzGrad`**: $L$-Lipschitz continuity of the Riemannian
   gradient field along minimizing geodesic segments (`‖P_{γ,0,1}(grad f(γ 0)) - grad f(γ 1)‖`
   bounded by `L * dist (γ 0) (γ 1)`), with full `@[simp]`/`_iff`/monotonicity API and a
   general `C²` covariant-derivative bound criterion
   `Optimization.hasRiemannianLipschitzGrad_of_norm_leviCivitaConnection_mgradient_le`.
2. **Parallel-transport propagation along arbitrary geodesics**: on a complete Riemannian manifold,
   compactness + uniform normal radii extend minimizing-geodesic gradient Lipschitz continuity to
   arbitrary radial geodesic segments `Optimization.norm_geodesicParallelTransport_mgradient_sub_le`
   and `Optimization.exists_linearIsometryEquiv_mgradient_sub_le`.
3. **Riemannian Descent Lemma**: `Optimization.riemannianDescent_le` proving
   `f (exp_x v) ≤ f x + ⟪grad f x, v⟫ + (L / 2) * ‖v‖ ^ 2` for all `x : M`, `v : T_x M`.
4. **Canonical manifold witnesses**: flat Euclidean quadratic `(1 / 2) * ‖x‖ ^ 2` on
   `EuclideanSpace ℝ (Fin 2)` (with `L = 1` Lipschitz gradient, `m = 1` PL, and sharpness for every
   `L < 1`), and curved round-sphere witnesses for height functions and symmetric Rayleigh quotients
   on `Metric.sphere 0 1` (`S^n` / `S²`).

## Main declarations

* `Optimization.HasRiemannianLipschitzGrad`, `Optimization.hasRiemannianLipschitzGrad_def`,
  `Optimization.hasRiemannianLipschitzGrad_iff`,
  `Optimization.HasRiemannianLipschitzGrad.nonneg`,
  `Optimization.HasRiemannianLipschitzGrad.contMDiff`,
  `Optimization.HasRiemannianLipschitzGrad.mdifferentiable`,
  `Optimization.HasRiemannianLipschitzGrad.norm_geodesicParallelTransport_sub_le`,
  `Optimization.HasRiemannianLipschitzGrad.mono`,
  `Optimization.HasRiemannianLipschitzGrad.add_const`.
* `Optimization.hasRiemannianLipschitzGrad_of_norm_leviCivitaConnection_mgradient_le`.
* `Optimization.isGeodesicCurveOn_riemannianExp_smul`,
  `Optimization.norm_geodesicParallelTransport_mgradient_sub_le`,
  `Optimization.exists_linearIsometryEquiv_mgradient_sub_le`,
  `Optimization.riemannianDescent_le`.
* `Optimization.hasRiemannianLipschitzGrad_of_innerProductSpace`,
  `Optimization.hasRiemannianLipschitzGrad_half_norm_sq`,
  `Optimization.hasRiemannianPL_half_norm_sq`,
  `Optimization.not_hasRiemannianLipschitzGrad_half_norm_sq_fin2`,
  `Optimization.hasRiemannianLipschitzGrad_inner_coe_sphere`,
  `Optimization.hasRiemannianLipschitzGrad_rayleigh_sphere`,
  `Optimization.s2_rayleigh_lipschitz_witness`.

## References

* Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane, *A Riemannian Inertial Adaptive
  Gradient Method with Momentum Restart*, arXiv:2609.32997 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Optimization

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian gradient `grad f` is **`L`-Lipschitz continuous** if `0 ≤ L`, `f` is `C¹`, and
for every minimizing geodesic segment `γ : [0, 1] → M` (meaning `pathELength I γ 0 1 = edist (γ 0)
(γ 1)`), `‖P_{γ,0,1}(grad f(γ 0)) - grad f(γ 1)‖ ≤ L * dist (γ 0) (γ 1)`. -/
def HasRiemannianLipschitzGrad (f : M → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
    ∀ {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1)),
      pathELength I γ 0 1 = edist (γ 0) (γ 1) →
        ‖geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0)) -
          mgradient I f (γ 1)‖ ≤ L * dist (γ 0) (γ 1)

/-- Definitional unfolding of `Optimization.HasRiemannianLipschitzGrad`. -/
theorem hasRiemannianLipschitzGrad_def (f : M → ℝ) (L : ℝ) :
    HasRiemannianLipschitzGrad I f L =
      (0 ≤ L ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
        ∀ {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1)),
          pathELength I γ 0 1 = edist (γ 0) (γ 1) →
            ‖geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0)) -
              mgradient I f (γ 1)‖ ≤ L * dist (γ 0) (γ 1)) := rfl

/-- Characterization of `Optimization.HasRiemannianLipschitzGrad`. -/
@[simp, grind =]
theorem hasRiemannianLipschitzGrad_iff {f : M → ℝ} {L : ℝ} :
    HasRiemannianLipschitzGrad I f L ↔
      0 ≤ L ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
        ∀ {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1)),
          pathELength I γ 0 1 = edist (γ 0) (γ 1) →
            ‖geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0)) -
              mgradient I f (γ 1)‖ ≤ L * dist (γ 0) (γ 1) := Iff.rfl

variable {I}

/-- Nonnegativity of the Riemannian Lipschitz constant. -/
theorem HasRiemannianLipschitzGrad.nonneg {f : M → ℝ} {L : ℝ}
    (hf : HasRiemannianLipschitzGrad I f L) : 0 ≤ L := hf.1

/-- Continuous differentiability of a function with `L`-Lipschitz Riemannian gradient. -/
theorem HasRiemannianLipschitzGrad.contMDiff {f : M → ℝ} {L : ℝ}
    (hf : HasRiemannianLipschitzGrad I f L) : ContMDiff I 𝓘(ℝ) 1 f := hf.2.1

/-- Manifold differentiability of a function with `L`-Lipschitz Riemannian gradient. -/
theorem HasRiemannianLipschitzGrad.mdifferentiable {f : M → ℝ} {L : ℝ}
    (hf : HasRiemannianLipschitzGrad I f L) : MDifferentiable I 𝓘(ℝ) f :=
  hf.contMDiff.mdifferentiable one_ne_zero

/-- Gradient-transport bound along a minimizing geodesic segment `[0, 1]`. -/
theorem HasRiemannianLipschitzGrad.norm_geodesicParallelTransport_sub_le
    {f : M → ℝ} {L : ℝ} (hf : HasRiemannianLipschitzGrad I f L)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1))
    (hmin : pathELength I γ 0 1 = edist (γ 0) (γ 1)) :
    ‖geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0)) -
      mgradient I f (γ 1)‖ ≤ L * dist (γ 0) (γ 1) :=
  hf.2.2 hγ hmin

/-- Monotonicity of `HasRiemannianLipschitzGrad` in the Lipschitz constant. -/
theorem HasRiemannianLipschitzGrad.mono {f : M → ℝ} {L L' : ℝ}
    (hf : HasRiemannianLipschitzGrad I f L) (hLL' : L ≤ L') :
    HasRiemannianLipschitzGrad I f L' :=
  ⟨hf.nonneg.trans hLL', hf.contMDiff, fun hγ hmin ↦
    (hf.norm_geodesicParallelTransport_sub_le hγ hmin).trans (by gcongr)⟩

/-- Adding a constant preserves `HasRiemannianLipschitzGrad`. -/
theorem HasRiemannianLipschitzGrad.add_const {f : M → ℝ} {L : ℝ}
    (hf : HasRiemannianLipschitzGrad I f L) (c : ℝ) :
    HasRiemannianLipschitzGrad I (fun x ↦ f x + c) L := by
  refine ⟨hf.nonneg, hf.contMDiff.add contMDiff_const, fun {γ} hγ hmin ↦ ?_⟩
  have hmgrad : ∀ x : M, mgradient I (fun y ↦ f y + c) x = mgradient I f x := by
    intro x
    apply eq_mgradient_iff.mpr
    intro v
    have hfx := hf.mdifferentiable x
    rw [inner_mgradient]
    have hadd := mvfderiv_fun_add hfx (mdifferentiableAt_const (I := I) (x := x) (c := c))
    have hconst : mvfderiv I (fun _ : M ↦ c) x = 0 := mvfderiv_const c
    exact (DFunLike.congr_fun hadd v).trans (by rw [hconst, add_zero])
  simp_rw [hmgrad]
  exact hf.norm_geodesicParallelTransport_sub_le hγ hmin

end Definition

/-! ### 1. General C² Hessian-Norm Lipschitz Criterion -/

section HessianCriterion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma differentiableWithinAt_sectionCoord_of_contMDiffOn_Icc
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    (ht : t ∈ s) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  differentiableWithinAt_sectionCoord γ V ((hV t ht).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

/-- A `C²` function whose covariant gradient derivative satisfies
`‖∇_v (grad f)‖ ≤ L * ‖v‖` everywhere has `L`-Lipschitz Riemannian gradient. -/
theorem hasRiemannianLipschitzGrad_of_norm_leviCivitaConnection_mgradient_le
    {f : M → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hbound : ∀ (x : M) (v : TangentSpace I x),
      ‖leviCivitaConnection I M (mgradient I f) x v‖ ≤ L * ‖v‖) :
    HasRiemannianLipschitzGrad I f L := by
  refine ⟨hL, hf.of_le (by norm_num), fun {γ} hγ hmin ↦ ?_⟩
  set d : TangentSpace I (γ 1) :=
    geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0)) - mgradient I f (γ 1)
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    positivity
  let u : TangentSpace I (γ 0) :=
    (geodesicParallelTransport hγ zero_le_one).symm (‖d‖⁻¹ • d)
  have hu_transport : geodesicParallelTransport hγ zero_le_one u = ‖d‖⁻¹ • d :=
    (geodesicParallelTransport hγ zero_le_one).apply_symm_apply _
  have hu_norm : ‖u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  let W : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ zero_le_one u
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (W t) (mgradient I f (γ t))
  have hgrad_smooth : ContMDiff I I.tangent 1
      (fun y : M ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) := by
    let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
    exact contMDiff_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : ∀ y : M, MDifferentiableAt I I.tangent
      (fun z : M ↦ (⟨z, mgradient I f z⟩ : TangentBundle I M)) y :=
    fun y ↦ (hgrad_smooth y).mdifferentiableAt one_ne_zero
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖curveVelocityWithin I γ (Icc 0 1) t‖ = dist (γ 0) (γ 1) := by
    intro t ht
    have hlen := hγ.pathELength_eq isPreconnected_Icc (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) ht
    rw [sub_zero, ENNReal.ofReal_one, mul_one, hmin, edist_dist, ← ofReal_norm] at hlen
    exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg (norm_nonneg _)).mp hlen).symm
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (inner ℝ (W t) (leviCivitaConnection I M (mgradient I f) (γ t)
        (curveVelocityWithin I γ (Icc 0 1) t))) (Icc 0 1) t := by
    intro t ht
    have hW_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc 0 1) t :=
      differentiableWithinAt_sectionCoord_of_contMDiffOn_Icc
        (contMDiffOn_geodesicParallelSection hγ zero_le_one u) ht
    have hg_coord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ mgradient I f (γ r)) (γ t)) (Icc 0 1) t :=
      differentiableWithinAt_sectionCoord γ (fun r ↦ mgradient I f (γ r))
        ((hgrad_mdiff (γ t)).comp_mdifferentiableWithinAt t (hγ.mdifferentiableOn t ht))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hprod :=
      (isMetricCompatible_leviCivitaConnection I).hasDerivWithinAt_inner_alongCurveWithin
        (hγ.mdifferentiableOn t ht) hW_coord hg_coord
    rw [alongCurveWithin_geodesicParallelSection hγ zero_le_one u ht, inner_zero_left, zero_add,
      alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ (mgradient I f)
        (uniqueDiffOn_Icc zero_lt_one t ht) (hγ.mdifferentiableOn t ht) (hgrad_mdiff (γ t))]
      at hprod
    exact hprod
  have hnorm_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖inner ℝ (W t) (leviCivitaConnection I M (mgradient I f) (γ t)
        (curveVelocityWithin I γ (Icc 0 1) t))‖ ≤ L * dist (γ 0) (γ 1) := by
    intro t ht
    rw [Real.norm_eq_abs]
    calc |inner ℝ (W t) (leviCivitaConnection I M (mgradient I f) (γ t)
            (curveVelocityWithin I γ (Icc 0 1) t))|
        ≤ ‖W t‖ * ‖leviCivitaConnection I M (mgradient I f) (γ t)
            (curveVelocityWithin I γ (Icc 0 1) t)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * (L * ‖curveVelocityWithin I γ (Icc 0 1) t‖) := by
          rw [norm_geodesicParallelSection hγ zero_le_one u ht, hu_norm, one_mul, one_mul]
          exact hbound (γ t) _
      _ = L * dist (γ 0) (γ 1) := by rw [one_mul, hspeed t ht]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm_bound (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hval : φ 0 - φ 1 = ‖d‖ := by
    have h0 : φ 0 = inner ℝ (geodesicParallelTransport hγ zero_le_one u)
        (geodesicParallelTransport hγ zero_le_one (mgradient I f (γ 0))) := by
      dsimp only [φ, W]
      rw [geodesicParallelSection_apply_left]
      exact ((geodesicParallelTransport hγ zero_le_one).inner_map_map u
        (mgradient I f (γ 0))).symm
    have h1 : φ 1 = inner ℝ (geodesicParallelTransport hγ zero_le_one u) (mgradient I f (γ 1)) := by
      dsimp only [φ, W]
      rw [geodesicParallelTransport_apply]
    rw [h0, h1, ← inner_sub_right]
    change inner ℝ (geodesicParallelTransport hγ zero_le_one u) d = ‖d‖
    rw [hu_transport, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd), one_mul]
  rw [norm_sub_rev, hval, norm_norm] at hmvt
  simpa using hmvt

end HessianCriterion

/-! ### 2. Arbitrary-Geodesic Gradient Propagation and the Riemannian Descent Lemma -/

section DescentLemma

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma tangentSpaceCast_mgradient_eq {f : M → ℝ} {p q : M} (hpq : p = q) :
    tangentSpaceCast I p q (mgradient I f p) = mgradient I f q := by
  subst hpq; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma tangentSpaceCast_comp_eq {p q r : M} (v : TangentSpace I p) :
    tangentSpaceCast I q r (tangentSpaceCast I p q v) = tangentSpaceCast I p r v := rfl

/-- On a complete Riemannian manifold, the radial exponential curve `t ↦ exp_x (t • v)` is a
geodesic on any parameter set with unique derivatives. -/
theorem isGeodesicCurveOn_riemannianExp_smul (x : M) (v : TangentSpace I x) (s : Set ℝ)
    (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M x (t • v)) s := by
  have heq : (fun t : ℝ ↦ riemannianExp I M x (t • v)) = maximalGeodesic I M x v :=
    funext fun t ↦ riemannianExp_smul x v t
  rw [heq]
  exact (isGeodesicCurveOnFrom_maximalGeodesic_univ x v).isGeodesicCurveOn.mono hs (subset_univ s)

/-- Local normal-domain step bound for parallel-transported gradient along a radial geodesic. -/
private lemma norm_geodesicParallelTransport_sub_step_le
    {f : M → ℝ} {L : ℝ} (hf : HasRiemannianLipschitzGrad I f L)
    (x : M) (v : TangentSpace I x) {t r δ s0 s1 : ℝ}
    (hδ_pos : 0 < δ) (hs0_nn : 0 ≤ s0) (hs0_le : s0 ≤ t)
    (hδv_lt : δ * ‖v‖ < r) (hs1 : s1 = s0 + δ)
    (hr_dom : ∀ q ∈ (fun s ↦ riemannianExp I M x (s • v)) '' Icc 0 t,
      IsNormalDomain I M q (Metric.ball (0 : TangentSpace I q) r))
    (hγ_step : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M x (s • v)) (Icc s0 s1)) :
    ‖geodesicParallelTransport hγ_step (by rw [hs1]; linarith)
        (mgradient I f (riemannianExp I M x (s0 • v))) -
      mgradient I f (riemannianExp I M x (s1 • v))‖ ≤ L * δ * ‖v‖ := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  have hnorm_dom := hr_dom (γ s0) (mem_image_of_mem γ ⟨hs0_nn, hs0_le⟩)
  let w : TangentSpace I (γ s0) := δ • curveVelocity I γ s0
  have hw_ball : w ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      norm_curveVelocity_riemannianExp_smul]
    exact hδv_lt
  let γw : ℝ → M := fun u ↦ riemannianExp I M (γ s0) (u • w)
  let φ : ℝ → ℝ := fun u ↦ δ * u + s0
  have hγ_eq_γw : γ ∘ φ = γw := by
    funext u
    dsimp only [Function.comp_apply, γ, γw, w, φ]
    rw [add_comm (δ * u) s0]
    exact riemannianExp_add_mul_smul x v s0 δ u
  have hmaps : MapsTo φ (Icc 0 1) (Icc s0 s1) := fun u hu ↦ by
    rw [hs1]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hγ_step' : IsGeodesicCurveOn I γ (Icc s0 (s0 + δ)) := by
    simpa only [← hs1] using hγ_step
  let hγφ : IsGeodesicCurveOn I (γ ∘ φ) (Icc 0 1) :=
    hγ_step'.comp_affine δ s0 (uniqueDiffOn_Icc zero_lt_one)
      (fun u hu ↦ by simpa only [← hs1] using hmaps hu)
  have hmin_φ : pathELength I (γ ∘ φ) 0 1 = edist ((γ ∘ φ) 0) ((γ ∘ φ) 1) := by
    rw [hγ_eq_γw]
    change pathELength I (fun u ↦ riemannianExp I M (γ s0) (u • w)) 0 1 =
      edist (riemannianExp I M (γ s0) ((0 : ℝ) • w)) (riemannianExp I M (γ s0) ((1 : ℝ) • w))
    rw [zero_smul, one_smul, riemannianExp_zero]
    exact hnorm_dom.pathELength_riemannianExp_smul_eq_edist_of_mem_ball subset_rfl hw_ball
  have hlip := hf.norm_geodesicParallelTransport_sub_le hγφ hmin_φ
  have hcomp := geodesicParallelTransport_comp_affine hδ_pos hγ_step' (mgradient I f (γ s0))
  have h0_pt : γ s0 = (γ ∘ φ) 0 := by
    change γ s0 = γ (δ * 0 + s0); rw [mul_zero, zero_add]
  have h1_pt : γ (s0 + δ) = (γ ∘ φ) 1 := by
    change γ (s0 + δ) = γ (δ * 1 + s0); rw [mul_one, add_comm]
  have hcast0 : tangentSpaceCast I (γ s0) ((γ ∘ φ) 0) (mgradient I f (γ s0)) =
      mgradient I f ((γ ∘ φ) 0) := tangentSpaceCast_mgradient_eq h0_pt
  have hcast1 : tangentSpaceCast I (γ (s0 + δ)) ((γ ∘ φ) 1) (mgradient I f (γ (s0 + δ))) =
      mgradient I f ((γ ∘ φ) 1) := tangentSpaceCast_mgradient_eq h1_pt
  have hdist_le : dist ((γ ∘ φ) 0) ((γ ∘ φ) 1) ≤ δ * ‖v‖ := by
    rw [hγ_eq_γw]
    change dist (riemannianExp I M (γ s0) ((0 : ℝ) • w))
        (riemannianExp I M (γ s0) ((1 : ℝ) • w)) ≤ δ * ‖v‖
    rw [zero_smul, one_smul, riemannianExp_zero]
    exact (dist_riemannianExp_le (γ s0) w).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_curveVelocity_riemannianExp_smul])
  have hnorm_eq : ‖geodesicParallelTransport hγ_step' (by linarith) (mgradient I f (γ s0)) -
        mgradient I f (γ (s0 + δ))‖ =
      ‖geodesicParallelTransport hγφ zero_le_one (mgradient I f ((γ ∘ φ) 0)) -
        mgradient I f ((γ ∘ φ) 1)‖ := by
    have hcast_eq : ∀ (p q : M) (hpq : p = q) (a b : TangentSpace I p),
        ‖a - b‖ = ‖tangentSpaceCast I p q a - tangentSpaceCast I p q b‖ := by
      rintro p _ rfl a b; rfl
    rw [hcast_eq _ _ h1_pt, ← hcomp, hcast0, hcast1]
  have hstep_rewrite : geodesicParallelTransport hγ_step (by rw [hs1]; linarith)
        (mgradient I f (γ s0)) - mgradient I f (γ s1) =
      tangentSpaceCast I (γ (s0 + δ)) (γ s1)
        (geodesicParallelTransport hγ_step' (by linarith) (mgradient I f (γ s0)) -
          mgradient I f (γ (s0 + δ))) := by
    have hcongr : ∀ (b₁ b₂ : ℝ) (hb : b₁ = b₂)
        (h₁ : IsGeodesicCurveOn I γ (Icc s0 b₁)) (h₂ : IsGeodesicCurveOn I γ (Icc s0 b₂))
        (hle₁ : s0 ≤ b₁) (hle₂ : s0 ≤ b₂),
        geodesicParallelTransport h₂ hle₂ (mgradient I f (γ s0)) - mgradient I f (γ b₂) =
          tangentSpaceCast I (γ b₁) (γ b₂)
            (geodesicParallelTransport h₁ hle₁ (mgradient I f (γ s0)) - mgradient I f (γ b₁)) := by
      rintro b₁ _ rfl h₁ h₂ hle₁ hle₂; rfl
    exact hcongr (s0 + δ) s1 hs1.symm hγ_step' hγ_step (by linarith) (by rw [hs1]; linarith)
  have hcast_norm : ∀ (p q : M) (hpq : p = q) (z : TangentSpace I p),
      ‖tangentSpaceCast I p q z‖ = ‖z‖ := by
    rintro p _ rfl z; rfl
  rw [hstep_rewrite, hcast_norm _ _ (congrArg γ hs1.symm), hnorm_eq]
  exact hlip.trans (by
    calc L * dist ((γ ∘ φ) 0) ((γ ∘ φ) 1) ≤ L * (δ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hdist_le hf.nonneg
      _ = L * δ * ‖v‖ := by ring)

/-- If `f : M → ℝ` has `L`-Lipschitz Riemannian gradient on a complete manifold `M`, then along
any radial geodesic `γ s = exp_x (s • v)` (`0 < t`),
`‖P_{γ,0,t}(grad f(x)) - grad f(γ t)‖ ≤ L * t * ‖v‖`. -/
theorem norm_geodesicParallelTransport_mgradient_sub_le
    {f : M → ℝ} {L : ℝ} (hf : HasRiemannianLipschitzGrad I f L)
    (x : M) (v : TangentSpace I x) {t : ℝ} (ht : 0 < t) :
    let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
    have hγ : IsGeodesicCurveOn I γ (Icc 0 t) :=
      isGeodesicCurveOn_riemannianExp_smul x v (Icc 0 t) (uniqueDiffOn_Icc ht)
    ‖geodesicParallelTransport hγ ht.le (tangentSpaceCast I x (γ 0) (mgradient I f x)) -
      mgradient I f (γ t)‖ ≤ L * t * ‖v‖ := by
  dsimp only
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  have hγ_full : IsGeodesicCurveOn I γ (Icc 0 t) :=
    isGeodesicCurveOn_riemannianExp_smul x v (Icc 0 t) (uniqueDiffOn_Icc ht)
  have hK : IsCompact (γ '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn hγ_full.continuousOn
  obtain ⟨r, hr_pos, U, _, hKU, hr_U⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  have hr_dom : ∀ q ∈ γ '' Icc 0 t, IsNormalDomain I M q (Metric.ball 0 r) :=
    fun q hq ↦ hr_U q (hKU hq)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (t * ‖v‖ / r)
  let N : ℕ := n₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let δ : ℝ := t / N
  have hδ_pos : 0 < δ := div_pos ht hN_pos
  have hδv_lt : δ * ‖v‖ < r := by
    have hlt : t * ‖v‖ / r < N := hn₀.trans (by exact_mod_cast Nat.lt_succ_self n₀)
    have h1 : t * ‖v‖ < N * r := (div_lt_iff₀ hr_pos).mp hlt
    calc δ * ‖v‖ = t * ‖v‖ / N := by ring
      _ < r := (div_lt_iff₀ hN_pos).mpr (by linarith)
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) * δ
  have hs_le : ∀ k ≤ N, s k ≤ t := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    calc s k = (k : ℝ) * (t / N) := rfl
      _ ≤ N * (t / N) := by gcongr
      _ = t := mul_div_cancel₀ t hN_pos.ne'
  have hs_nn : ∀ k : ℕ, 0 ≤ s k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
  have step_bound : ∀ k, k < N →
      ∀ hγ_step : IsGeodesicCurveOn I γ (Icc (s k) (s (k + 1))),
        ‖geodesicParallelTransport hγ_step (by simp [s]; linarith)
            (mgradient I f (γ (s k))) - mgradient I f (γ (s (k + 1)))‖ ≤
          L * δ * ‖v‖ := fun k hk hγ_step ↦
    norm_geodesicParallelTransport_sub_step_le hf x v hδ_pos (hs_nn k) (hs_le k hk.le) hδv_lt
      (by simp [s, Nat.cast_add]; ring) hr_dom hγ_step
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∀ hγk : IsGeodesicCurveOn I γ (Icc 0 (s k)),
        ‖geodesicParallelTransport hγk (hs_nn k)
            (tangentSpaceCast I x (γ 0) (mgradient I f x)) -
          mgradient I f (γ (s k))‖ ≤ (k : ℝ) * (L * δ * ‖v‖) := by
    intro k hk1 hkN
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro hγ1
      have h0 : x = γ 0 := by simp [γ, riemannianExp_zero]
      have hs0 : s 0 = 0 := by simp [s]
      have h1 : ∀ (a₀ : ℝ) (ha : a₀ = 0)
          (h₁ : IsGeodesicCurveOn I γ (Icc a₀ (s 1)))
          (h₂ : IsGeodesicCurveOn I γ (Icc 0 (s 1)))
          (hle₁ : a₀ ≤ s 1) (hle₂ : 0 ≤ s 1) (u : TangentSpace I (γ 0)),
          geodesicParallelTransport h₂ hle₂ u =
            geodesicParallelTransport h₁ hle₁ (tangentSpaceCast I (γ 0) (γ a₀) u) := by
        rintro _ rfl h₁ h₂ _ _ u; rfl
      have hγ_01 : IsGeodesicCurveOn I γ (Icc (s 0) (s 1)) := by simpa only [hs0] using hγ1
      rw [h1 (s 0) hs0 hγ_01 hγ1 (by rw [hs0]; exact hs_nn 1) (hs_nn 1)]
      have hcast0' : ∀ (t₀ : ℝ), t₀ = 0 →
          tangentSpaceCast I (γ 0) (γ t₀) (tangentSpaceCast I x (γ 0) (mgradient I f x)) =
            mgradient I f (γ t₀) := by
        rintro _ rfl
        exact tangentSpaceCast_mgradient_eq h0
      rw [hcast0' (s 0) hs0, Nat.cast_one, one_mul]
      exact step_bound 0 (by omega) hγ_01
    | succ k hk1 ih =>
      intro hγk1
      have hkN' : k ≤ N := hkN.trans' (Nat.le_succ k)
      have hsk_pos : 0 < s k := mul_pos (Nat.cast_pos.mpr hk1) hδ_pos
      have hsk_lt : s k < s (k + 1) := by
        have h1 : s (k + 1) = s k + δ := by simp [s, Nat.cast_add]; ring
        linarith
      let hγ_left : IsGeodesicCurveOn I γ (Icc 0 (s k)) :=
        hγk1.mono (uniqueDiffOn_Icc hsk_pos) (Icc_subset_Icc_right hsk_lt.le)
      let hγ_right : IsGeodesicCurveOn I γ (Icc (s k) (s (k + 1))) :=
        hγk1.mono (uniqueDiffOn_Icc hsk_lt) (Icc_subset_Icc_left hsk_pos.le)
      rw [geodesicParallelTransport_trans hγk1 hsk_pos hsk_lt]
      let P_right := geodesicParallelTransport hγ_right hsk_lt.le
      let a_left := geodesicParallelTransport hγ_left (hs_nn k)
        (tangentSpaceCast I x (γ 0) (mgradient I f x))
      have hsplit : P_right a_left - mgradient I f (γ (s (k + 1))) =
          P_right (a_left - mgradient I f (γ (s k))) +
            (P_right (mgradient I f (γ (s k))) - mgradient I f (γ (s (k + 1)))) := by
        rw [map_sub]; abel
      calc ‖P_right a_left - mgradient I f (γ (s (k + 1)))‖
          = ‖P_right (a_left - mgradient I f (γ (s k))) +
              (P_right (mgradient I f (γ (s k))) - mgradient I f (γ (s (k + 1))))‖ := by
            rw [hsplit]
        _ ≤ ‖P_right (a_left - mgradient I f (γ (s k)))‖ +
              ‖P_right (mgradient I f (γ (s k))) - mgradient I f (γ (s (k + 1)))‖ :=
            norm_add_le _ _
        _ = ‖a_left - mgradient I f (γ (s k))‖ +
              ‖P_right (mgradient I f (γ (s k))) - mgradient I f (γ (s (k + 1)))‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ (k : ℝ) * (L * δ * ‖v‖) + L * δ * ‖v‖ :=
            add_le_add (ih hkN' hγ_left) (step_bound k (by omega) hγ_right)
        _ = ((k + 1 : ℕ) : ℝ) * (L * δ * ‖v‖) := by push_cast; ring
  have hsN : s N = t := mul_div_cancel₀ t hN_pos.ne'
  have hγN : IsGeodesicCurveOn I γ (Icc 0 (s N)) := by rwa [hsN]
  have hres := hind N (Nat.succ_le_succ (Nat.zero_le _)) le_rfl hγN
  have hcongr_t : ∀ (t₁ t₂ : ℝ) (hteq : t₁ = t₂)
      (h₁ : IsGeodesicCurveOn I γ (Icc 0 t₁)) (h₂ : IsGeodesicCurveOn I γ (Icc 0 t₂))
      (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : TangentSpace I (γ 0)),
      ‖geodesicParallelTransport h₁ ht₁ u - mgradient I f (γ t₁)‖ =
        ‖geodesicParallelTransport h₂ ht₂ u - mgradient I f (γ t₂)‖ := by
    rintro t₁ _ rfl h₁ h₂ ht₁ ht₂ u; rfl
  rw [hcongr_t t (s N) hsN.symm _ hγN ht.le (hs_nn N)]
  refine hres.trans_eq ?_
  calc (N : ℝ) * (L * (t / N) * ‖v‖) = L * ((N : ℝ) * (t / N)) * ‖v‖ := by ring
    _ = L * t * ‖v‖ := by rw [mul_div_cancel₀ t hN_pos.ne']

/-- Existential linear-isometry form of `norm_geodesicParallelTransport_mgradient_sub_le` at
`t = 1`: there is a linear isometry `P : T_x M ≃ₗᵢ[ℝ] T_{exp_x v} M` satisfying
`‖P (grad f x) - grad f (exp_x v)‖ ≤ L * ‖v‖`. -/
theorem exists_linearIsometryEquiv_mgradient_sub_le
    {f : M → ℝ} {L : ℝ} (hf : HasRiemannianLipschitzGrad I f L)
    (x : M) (v : TangentSpace I x) :
    ∃ P : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (riemannianExp I M x v),
      ‖P (mgradient I f x) - mgradient I f (riemannianExp I M x v)‖ ≤ L * ‖v‖ := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 1) :=
    isGeodesicCurveOn_riemannianExp_smul x v (Icc 0 1) (uniqueDiffOn_Icc zero_lt_one)
  have hbound := norm_geodesicParallelTransport_mgradient_sub_le hf x v zero_lt_one
  have h0 : x = γ 0 := by simp [γ, riemannianExp_zero]
  have h1 : γ 1 = riemannianExp I M x v := by simp [γ]
  let P0 : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (γ 0) :=
    { toLinearEquiv := tangentSpaceCast I x (γ 0)
      norm_map' := fun u ↦ by
        have h : ∀ (q : M), x = q → ‖tangentSpaceCast I x q u‖ = ‖u‖ := by
          rintro _ rfl; rfl
        exact h (γ 0) h0 }
  let P1 : TangentSpace I (γ 1) ≃ₗᵢ[ℝ] TangentSpace I (riemannianExp I M x v) :=
    { toLinearEquiv := tangentSpaceCast I (γ 1) (riemannianExp I M x v)
      norm_map' := fun u ↦ by
        have h : ∀ (q : M), γ 1 = q → ‖tangentSpaceCast I (γ 1) q u‖ = ‖u‖ := by
          rintro _ rfl; rfl
        exact h (riemannianExp I M x v) h1 }
  refine ⟨P0.trans ((geodesicParallelTransport hγ zero_le_one).trans P1), ?_⟩
  have hP1 : P1 (mgradient I f (γ 1)) = mgradient I f (riemannianExp I M x v) :=
    tangentSpaceCast_mgradient_eq h1
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← hP1, ← map_sub]
  change ‖tangentSpaceCast I (γ 1) (riemannianExp I M x v)
      (geodesicParallelTransport hγ zero_le_one
        (tangentSpaceCast I x (γ 0) (mgradient I f x)) - mgradient I f (γ 1))‖ ≤ _
  have hcast_n : ∀ (p q : M) (hpq : p = q) (z : TangentSpace I p),
      ‖tangentSpaceCast I p q z‖ = ‖z‖ := by rintro p _ rfl z; rfl
  rw [hcast_n _ _ h1]
  simpa only [γ, one_smul, mul_one] using hbound

/-- **Riemannian Descent Lemma.** If `f : M → ℝ` has `L`-Lipschitz Riemannian gradient on a
complete Riemannian manifold `M`, then for every `x : M` and `v : T_x M`,
`f (exp_x v) ≤ f x + ⟪grad f x, v⟫ + (L / 2) * ‖v‖ ^ 2`. -/
theorem riemannianDescent_le
    {f : M → ℝ} {L : ℝ} (hf : HasRiemannianLipschitzGrad I f L)
    (x : M) (v : TangentSpace I x) :
    f (riemannianExp I M x v) ≤ f x + inner ℝ (mgradient I f x) v + (L / 2) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [riemannianExp_zero]
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    have hfun : γ = maximalGeodesic I M x v := funext fun t ↦ riemannianExp_smul x v t
    rw [hfun]
    exact (isGeodesicCurveOnFrom_maximalGeodesic_univ x v).isGeodesicCurveOn.contMDiffOn_infty
      |> fun hc ↦ contMDiffOn_univ.mp hc
  have hγ_mdiff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    fun t ↦ (hγ_smooth t).mdifferentiableAt (by simp)
  let h : ℝ → ℝ :=
    fun t ↦ f (γ t) - f x - t * inner ℝ (mgradient I f x) v - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let h' : ℝ → ℝ :=
    fun t ↦ inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t) -
      inner ℝ (mgradient I f x) v - L * t * ‖v‖ ^ 2
  have hcont : ContinuousOn h (Icc 0 1) := by
    refine (((hf.contMDiff.continuous.comp hγ_smooth.continuous).sub continuous_const).sub
      (continuous_id.mul continuous_const)).sub
        ((continuous_const.mul (continuous_pow 2)).mul continuous_const) |>.continuousOn
  have h0_eq : x = γ 0 := by simp [γ, riemannianExp_zero]
  have hv0 : curveVelocity I γ 0 = tangentSpaceCast I x (γ 0) v := by
    have heq := heq_of_eq (curveVelocity_riemannianExp_smul_zero x v)
    exact eq_of_heq (heq.trans (TauCeti.heq_tangentSpaceCast h0_eq v).symm)
  have hcast_inner : ∀ (q : M) (hq : x = q) (a : TangentSpace I x) (b : TangentSpace I q),
      b = tangentSpaceCast I x q v →
        inner ℝ (tangentSpaceCast I x q a) b = inner ℝ a v := by
    rintro _ rfl a _ rfl; rfl
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t ∧ h' t ≤ 0 := by
    intro t ht
    have hcomp : HasDerivAt (fun y ↦ f (γ y))
        (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)) t := by
      have hc := hasDerivAt_comp_curve (hf.mdifferentiable (γ t))
        (hasMFDerivAt_curveVelocity (hγ_mdiff t))
      rwa [← inner_mgradient] at hc
    have hlin : HasDerivAt (fun y : ℝ ↦ y * inner ℝ (mgradient I f x) v)
        (inner ℝ (mgradient I f x) v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (inner ℝ (mgradient I f x) v)
    have hquad : HasDerivAt (fun y : ℝ ↦ (L / 2) * y ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hq := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      refine hq.congr_deriv ?_
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      ring
    have hder_h : HasDerivAt h (h' t) t :=
      ((hcomp.sub_const (f x)).sub hlin).sub hquad
    refine ⟨hder_h, ?_⟩
    have hγ_seg : IsGeodesicCurveOn I γ (Icc 0 t) :=
      isGeodesicCurveOn_riemannianExp_smul x v (Icc 0 t) (uniqueDiffOn_Icc ht.1)
    let P := geodesicParallelTransport hγ_seg ht.1.le
    have hpar_inner : inner ℝ (P (tangentSpaceCast I x (γ 0) (mgradient I f x)))
          (curveVelocity I γ t) =
        inner ℝ (mgradient I f x) v := by
      have hct : curveVelocityWithin I γ (Icc 0 t) t = curveVelocity I γ t :=
        (curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc ht.1 t ⟨ht.1.le, le_rfl⟩)
          (hγ_mdiff t).mdifferentiableWithinAt).trans
            (congrFun (curveVelocityWithin_univ (γ := γ)) t)
      have hc0 : curveVelocityWithin I γ (Icc 0 t) 0 = curveVelocity I γ 0 :=
        (curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc ht.1 0 ⟨le_rfl, ht.1.le⟩)
          (hγ_mdiff 0).mdifferentiableWithinAt).trans
            (congrFun (curveVelocityWithin_univ (γ := γ)) 0)
      have hi := inner_geodesicParallelTransport_curveVelocityWithin hγ_seg ht.1.le
        (tangentSpaceCast I x (γ 0) (mgradient I f x))
      rw [hct, hc0] at hi
      exact hi.trans (hcast_inner (γ 0) h0_eq (mgradient I f x) (curveVelocity I γ 0) hv0)
    have hgrad_diff : inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t) -
          inner ℝ (mgradient I f x) v =
        inner ℝ (mgradient I f (γ t) - P (tangentSpaceCast I x (γ 0) (mgradient I f x)))
          (curveVelocity I γ t) := by
      rw [← hpar_inner, inner_sub_left]
    have hpt_bound := norm_geodesicParallelTransport_mgradient_sub_le hf x v ht.1
    have hpt_bound' : ‖mgradient I f (γ t) - P (tangentSpaceCast I x (γ 0) (mgradient I f x))‖ ≤
        L * t * ‖v‖ := by
      rw [norm_sub_rev]
      simpa only [P, γ] using hpt_bound
    calc h' t = inner ℝ (mgradient I f (γ t) - P (tangentSpaceCast I x (γ 0) (mgradient I f x)))
            (curveVelocity I γ t) - L * t * ‖v‖ ^ 2 := by dsimp only [h']; rw [hgrad_diff]
      _ ≤ ‖mgradient I f (γ t) - P (tangentSpaceCast I x (γ 0) (mgradient I f x))‖ *
            ‖curveVelocity I γ t‖ - L * t * ‖v‖ ^ 2 := by
          gcongr; exact real_inner_le_norm _ _
      _ ≤ (L * t * ‖v‖) * ‖v‖ - L * t * ‖v‖ ^ 2 := by
          rw [norm_curveVelocity_riemannianExp_smul]
          gcongr
      _ = 0 := by ring
  have hanti : AntitoneOn h (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hderiv t ht).1.hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hderiv t ht).2)
  have h10 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have hh0 : h 0 = 0 := by
    dsimp only [h, γ]
    rw [zero_smul, riemannianExp_zero]; ring
  have hh1 : h 1 = f (riemannianExp I M x v) - f x - inner ℝ (mgradient I f x) v -
      (L / 2) * ‖v‖ ^ 2 := by
    dsimp only [h, γ]
    rw [one_smul]; ring
  linarith

end DescentLemma

/-! ### 3. Canonical Euclidean and Round-Sphere Witnesses -/

section Witnesses

private lemma alongCurveWithin_const_vectorSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {γ : ℝ → F} {s : Set ℝ} (hu : UniqueDiffOn ℝ s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ s) (w : F) (t : ℝ) (ht : t ∈ s) :
    alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ
      (fun r ↦ (NormedSpace.fromTangentSpace (γ r)).symm w) s t = 0 := by
  let Y : ∀ y : F, TangentSpace 𝓘(ℝ, F) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm w
  have hY : MDiffAt (T% Y) (γ t) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun _ : F ↦ w)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  rw [alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ Y
    (hu t ht) (hγ t ht) hY]
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, F) (γ t) →L[ℝ] TangentSpace 𝓘(ℝ, F) (γ t) ↦
    L (curveVelocityWithin 𝓘(ℝ, F) γ s t)) (leviCivitaConnection_const_model_space w (γ t))

private lemma mgradient_half_norm_sq_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    mgradient 𝓘(ℝ, F) (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x = x := by
  have hd : HasFDerivAt (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ x) x := by
    have hnsq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    convert hnsq using 1
    ext u
    simp [smul_eq_mul]
  rw [mgradient_eq_gradient_of_eq rfl]
  change (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x) = x
  rw [hd.fderiv]
  have hdual : innerSL ℝ x = (InnerProductSpace.toDual ℝ F) x := by
    ext y; simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual, (InnerProductSpace.toDual ℝ F).symm_apply_apply]

/-- On a finite-dimensional real inner product space `F` with its standard flat metric, any `C¹`
function whose Euclidean `gradient` is `L`-Lipschitz satisfies `HasRiemannianLipschitzGrad`. -/
theorem hasRiemannianLipschitzGrad_of_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ContDiff ℝ 1 f)
    (hlip : ∀ x y : F, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    HasRiemannianLipschitzGrad 𝓘(ℝ, F) f L := by
  refine ⟨hL, hf.contMDiff, fun {γ} hγ _ ↦ ?_⟩
  have hP : ∀ v : TangentSpace 𝓘(ℝ, F) (γ 0),
      geodesicParallelTransport hγ zero_le_one v =
        (NormedSpace.fromTangentSpace (γ 1)).symm (NormedSpace.fromTangentSpace (γ 0) v) := by
    intro v
    let w : F := NormedSpace.fromTangentSpace (γ 0) v
    let W : ∀ r : ℝ, TangentSpace 𝓘(ℝ, F) (γ r) :=
      fun r ↦ (NormedSpace.fromTangentSpace (γ r)).symm w
    have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := F) γ W (γ t)) (Icc 0 1) t := by
      intro t ht
      have hW_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F).tangent
          (fun r ↦ TotalSpace.mk' F (γ r) (W r)) (Icc 0 1) t := by
        let Y : ∀ y : F, TangentSpace 𝓘(ℝ, F) y :=
          fun y ↦ (NormedSpace.fromTangentSpace y).symm w
        have hY : MDiffAt (T% Y) (γ t) :=
          ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
            (V := fun _ : F ↦ w)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
        exact hY.comp_mdifferentiableWithinAt t (hγ.mdifferentiableOn t ht)
      exact differentiableWithinAt_sectionCoord γ W hW_mdiff
        (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t))
    have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
        alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ W (Icc 0 1) t = 0 :=
      fun t ht ↦ alongCurveWithin_const_vectorSpace (uniqueDiffOn_Icc zero_lt_one)
        hγ.mdifferentiableOn w t ht
    have hW0 : W 0 = v := by simp [W, w]
    have hW_eq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
      hW_coord hW_par hW0 (right_mem_Icc.2 zero_le_one)
    rw [geodesicParallelTransport_apply]
    exact hW_eq.symm
  rw [hP]
  have hnorm_vs : ∀ (a : TangentSpace 𝓘(ℝ, F) (γ 1)),
      ‖a‖ = ‖NormedSpace.fromTangentSpace (γ 1) a‖ := fun a ↦ norm_tangentSpace_vectorSpace
  rw [hnorm_vs, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : NormedSpace.fromTangentSpace (γ 0) (mgradient 𝓘(ℝ, F) f (γ 0)) = gradient f (γ 0) :=
    mgradient_eq_gradient_of_eq rfl f (γ 0)
  have h1 : NormedSpace.fromTangentSpace (γ 1) (mgradient 𝓘(ℝ, F) f (γ 1)) = gradient f (γ 1) :=
    mgradient_eq_gradient_of_eq rfl f (γ 1)
  rw [h0, h1]
  change ‖gradient f (γ 0) - gradient f (γ 1)‖ ≤ L * dist (γ 0) (γ 1)
  rw [dist_eq_norm]
  exact hlip (γ 0) (γ 1)

/-- The flat quadratic `f x = (1 / 2) * ‖x‖ ^ 2` on a finite-dimensional real inner product space
has `1`-Lipschitz Riemannian gradient. -/
theorem hasRiemannianLipschitzGrad_half_norm_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    HasRiemannianLipschitzGrad 𝓘(ℝ, F) (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1 := by
  have hcd : ContDiff ℝ 1 (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_id.norm_sq ℝ)).of_le le_top
  refine hasRiemannianLipschitzGrad_of_innerProductSpace zero_le_one hcd fun x y ↦ ?_
  have hg : ∀ z : F, gradient (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := fun z ↦ by
    have hm := mgradient_half_norm_sq_eq z
    rwa [mgradient_eq_gradient_of_eq rfl] at hm
  rw [hg x, hg y, one_mul]

/-- The flat quadratic `f x = (1 / 2) * ‖x‖ ^ 2` satisfies the Riemannian Polyak–Łojasiewicz
inequality with `fStar = 0` and `m = 1`. -/
theorem hasRiemannianPL_half_norm_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    HasRiemannianPL 𝓘(ℝ, F) (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 1 := by
  refine ⟨one_pos, fun x ↦ ?_⟩
  let v : TangentSpace 𝓘(ℝ, F) x := x
  have hv : ‖v‖ = ‖x‖ := norm_tangentSpace_vectorSpace
  change 2 * 1 * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 0) ≤ ‖mgradient 𝓘(ℝ, F)
      (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x‖ ^ 2
  rw [mgradient_half_norm_sq_eq x]
  change 2 * 1 * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 0) ≤ ‖v‖ ^ 2
  rw [hv]
  linarith

/-- Sharpness witness on `ℝ²`: for every `L < 1`, `f x = (1 / 2) * ‖x‖ ^ 2` does not have
`L`-Lipschitz Riemannian gradient. -/
theorem not_hasRiemannianLipschitzGrad_half_norm_sq_fin2 {L : ℝ} (hL : L < 1) :
    ¬ HasRiemannianLipschitzGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) L := by
  intro hf
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • x₁
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc 0 1) := by
    have hfull := (isGeodesicCurveOnFrom_add_smul x₀ x₁).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
    exact hfull.congr fun t _ ↦ by simp [γ, x₀]
  have hmin : pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ 0 1 = edist (γ 0) (γ 1) := by
    have hline : γ = ⇑(ContinuousAffineMap.lineMap (R := ℝ)
        (0 : EuclideanSpace ℝ (Fin 2)) x₁) := by
      funext t
      change t • x₁ = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) x₁ t
      simp [AffineMap.lineMap_apply_module]
    rw [hline, pathELength_lineMap, eDist_eq_eNorm_sub, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, zero_sub, eNorm_neg]
  have hlip := hf.norm_geodesicParallelTransport_sub_le hγ hmin
  have hx1_norm : ‖x₁‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have h0_eq : γ 0 = 0 := by simp [γ]
  have h1_eq : γ 1 = x₁ := by simp [γ]
  have hgrad_0 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (γ 0) = 0 := by
    rw [mgradient_half_norm_sq_eq, h0_eq]; rfl
  have hgrad_1 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (γ 1) = x₁ := by
    rw [mgradient_half_norm_sq_eq, h1_eq]
  rw [hgrad_0, map_zero, zero_sub, norm_neg, hgrad_1, h0_eq, h1_eq, dist_zero_left,
    hx1_norm, mul_one] at hlip
  let v₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₁ := x₁
  have hv1 : ‖v₁‖ = ‖x₁‖ := norm_tangentSpace_vectorSpace
  change ‖v₁‖ ≤ L at hlip
  rw [hv1, hx1_norm] at hlip
  linarith

section SphereWitnesses

/-- Every height function `q ↦ ⟪a, q⟫` on the unit round `n`-sphere (`1 ≤ n`) has
`‖a‖`-Lipschitz Riemannian gradient. -/
theorem hasRiemannianLipschitzGrad_inner_coe_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] [Fact (Module.finrank ℝ E = n + 1)] (a : E) :
    have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
    @HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin n)) _ _ _
      (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _ (Metric.sphere (0 : E) 1) ms _ _ _ _
      (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) ‖a‖ := by
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
  refine @hasRiemannianLipschitzGrad_of_norm_leviCivitaConnection_mgradient_le
    (EuclideanSpace ℝ (Fin n)) _ _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _
    (Metric.sphere (0 : E) 1) ms _ _ _ _ _ _ (norm_nonneg a) ?_ ?_
  · exact (((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)
  · intro p v
    let X : ∀ q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
      mgradient (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E))
    let V : ∀ q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
      FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
    have hV : MDiffAt (T% V) p :=
      FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
    have hVp : V p = v := by simp [V]
    have hX : MDiffAt (T% X) p := by
      have hsmooth : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
          (fun q ↦ (⟨q, X q⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) :=
        contMDiff_mgradient (((innerSL ℝ a).contDiff.contMDiff.comp
          contMDiff_coe_sphere).of_le le_top)
      exact (hsmooth p).mdifferentiableAt (by simp)
    have hderiv_X : mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y (X y)) p v =
        -(inner ℝ (X p) v • (p : E) + inner ℝ a (p : E) •
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := by
      have heq : (fun y : Metric.sphere (0 : E) 1 ↦
            mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y (X y)) =
          fun y : Metric.sphere (0 : E) 1 ↦ a - inner ℝ a (y : E) • (y : E) :=
        funext fun y ↦ mvfderiv_coe_mgradient_inner_coe_sphere a y
      have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) p :=
        (contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
      have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
          (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p :=
        ((((innerSL ℝ a).contDiff.contMDiff.comp
          contMDiff_coe_sphere).of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)) p).mdifferentiableAt
          one_ne_zero
      have hhι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
          (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E) • (q : E)) p := hh.smul hι
      rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const,
        mvfderiv_fun_smul hh hι]
      simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ← inner_mgradient]
      rw [add_comm]
    let z : TangentSpace (𝓡 n) p := leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1) X p v
    have hnorm_sq : ‖z‖ ^ 2 ≤ (‖a‖ * ‖v‖) * ‖z‖ := by
      rw [← real_inner_self_eq_norm_sq]
      have hgauss :=
        (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
          (contMDiff_coe_sphere (m := 2) p) (Filter.Eventually.of_forall inner_tangentSpace_sphere)
          hV hX z
      rw [hVp, hderiv_X, inner_neg_left, inner_add_left, real_inner_smul_left,
        inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, zero_add, real_inner_smul_left,
        ← inner_tangentSpace_sphere] at hgauss
      rw [hgauss]
      calc -(inner ℝ a (p : E) * inner ℝ v z)
          ≤ |-(inner ℝ a (p : E) * inner ℝ v z)| := le_abs_self _
        _ = |inner ℝ a (p : E)| * |inner ℝ v z| := by rw [abs_neg, abs_mul]
        _ ≤ (‖a‖ * ‖(p : E)‖) * (‖v‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ = (‖a‖ * ‖v‖) * ‖z‖ := by rw [norm_eq_of_mem_sphere p, mul_one]; ring
    by_cases hz : ‖z‖ = 0
    · rw [hz]; positivity
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hnorm_sq)
        (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))

/-- Ambient tangential gradient formula and directional derivative for symmetric Rayleigh quotients
`q ↦ ⟪q, A q⟫` on `Metric.sphere 0 1`. -/
private lemma mgradient_coe_rayleigh_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) (p : Metric.sphere (0 : E) 1) :
    (∀ v : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) (A (q : E))) p v =
        2 * inner ℝ (A (p : E)) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v)) ∧
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p
      (mgradient (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) (A (q : E))) p) =
      (2 : ℝ) • A (p : E) - (2 * inner ℝ (p : E) (A (p : E))) • (p : E) := by
  have hmvf : ∀ v : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) (A (q : E))) p v =
        2 * inner ℝ (A (p : E)) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := by
    intro v
    have hinner : HasFDerivAt (fun x : E ↦ inner ℝ x (A x))
        (fderivInnerCLM ℝ ((p : E), A (p : E)) ∘SL (ContinuousLinearMap.id ℝ E).prod A) (p : E) :=
      (hasFDerivAt_id (p : E)).inner ℝ A.hasFDerivAt
    have hcomp := hinner.hasMFDerivAt.comp p
      ((contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hmf := DFunLike.congr_fun hcomp.mfderiv v
    change mvfderiv (𝓡 n) ((fun x : E ↦ inner ℝ x (A x)) ∘ (↑)) p v = _
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf, NormedSpace.fromTangentSpace_apply]
    change (fderivInnerCLM ℝ ((p : E), A (p : E)) ∘SL (ContinuousLinearMap.id ℝ E).prod A)
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    dsimp only
    have hsym : inner ℝ (p : E) (A (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v)) =
        inner ℝ (A (p : E)) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) :=
      (hA (p : E) _).symm
    rw [hsym, real_inner_comm _ (A (p : E))]
    ring
  refine ⟨hmvf, ?_⟩
  have hp : inner ℝ (p : E) (p : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have ht : (2 : ℝ) • A (p : E) - (2 * inner ℝ (p : E) (A (p : E))) • (p : E) ∈
      (ℝ ∙ (p : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hp]
    ring
  let u : TangentSpace (𝓡 n) p := (sphereTangentEquiv p).symm ⟨_, ht⟩
  have hu : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p u =
      (2 : ℝ) • A (p : E) - (2 * inner ℝ (p : E) (A (p : E))) • (p : E) := by
    rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv, LinearIsometryEquiv.apply_symm_apply]
  have hgrad : mgradient (𝓡 n)
      (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) (A (q : E))) p = u := by
    refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [inner_tangentSpace_sphere, hu, hmvf, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  rw [hgrad, hu]

/-- Every symmetric Rayleigh quotient `q ↦ ⟪q, A q⟫` (`A` self-adjoint) on the unit round
`n`-sphere (`1 ≤ n`) has `4 * ‖A‖`-Lipschitz Riemannian gradient. -/
theorem hasRiemannianLipschitzGrad_rayleigh_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] [Fact (Module.finrank ℝ E = n + 1)]
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) :
    have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
    @HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin n)) _ _ _
      (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _ (Metric.sphere (0 : E) 1) ms _ _ _ _
      (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) (A (q : E))) (4 * ‖A‖) := by
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
  let f : Metric.sphere (0 : E) 1 → ℝ := fun q ↦ inner ℝ (q : E) (A (q : E))
  have hf_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ω f :=
    ((contDiff_id.inner ℝ A.contDiff).contMDiff.comp contMDiff_coe_sphere)
  have hmvf : ∀ (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p),
      mvfderiv (𝓡 n) f p v =
        2 * inner ℝ (A (p : E)) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) :=
    fun p v ↦ (mgradient_coe_rayleigh_sphere A hA p).1 v
  have hgrad_coe : ∀ p : Metric.sphere (0 : E) 1,
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p (mgradient (𝓡 n) f p) =
        (2 : ℝ) • A (p : E) - (2 * inner ℝ (p : E) (A (p : E))) • (p : E) :=
    fun p ↦ (mgradient_coe_rayleigh_sphere A hA p).2
  refine @hasRiemannianLipschitzGrad_of_norm_leviCivitaConnection_mgradient_le
    (EuclideanSpace ℝ (Fin n)) _ _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _
    (Metric.sphere (0 : E) 1) ms _ _ _ _ _ _ (by positivity) (hf_smooth.of_le le_top) ?_
  intro p v
  let X : ∀ q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q := mgradient (𝓡 n) f
  let V : ∀ q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  have hV : MDiffAt (T% V) p :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
  have hVp : V p = v := by simp [V]
  have hX : MDiffAt (T% X) p := by
    let _ : IsManifold (𝓡 n) ((1 : ℕ∞ω) + 1) (Metric.sphere (0 : E) 1) := by
      simpa only [one_add_one_eq_two] using
        (inferInstance : IsManifold (𝓡 n) 2 (Metric.sphere (0 : E) 1))
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun q : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) q) :=
      IsContMDiffRiemannianBundle.of_le (le_top : (1 : ℕ∞ω) ≤ ω)
    exact ((contMDiff_mgradient (I := 𝓡 n) (n := (1 : ℕ∞ω))
      (hf_smooth.of_le (by norm_num : ((1 : ℕ∞ω) + 1 : ℕ∞ω) ≤ ω))) p).mdifferentiableAt
      one_ne_zero
  have hderiv_X : mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y (X y)) p v =
      (2 : ℝ) • A (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) -
        ((2 * (2 * inner ℝ (A (p : E)) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v))) •
            (p : E) +
          (2 * inner ℝ (p : E) (A (p : E))) •
            mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := by
    have heq : (fun y : Metric.sphere (0 : E) 1 ↦
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y (X y)) =
        fun y : Metric.sphere (0 : E) 1 ↦
          (2 : ℝ) • A (y : E) - (2 * inner ℝ (y : E) (A (y : E))) • (y : E) :=
      funext hgrad_coe
    have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) p :=
      (contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
    have hAι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
        (fun q : Metric.sphere (0 : E) 1 ↦ (2 : ℝ) • A (q : E)) p :=
      ((((2 : ℝ) • A).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (E := E) (n := n))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ω) p).mdifferentiableAt one_ne_zero
    have hf1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f p :=
      ((hf_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)) p).mdifferentiableAt one_ne_zero
    have hf2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q : Metric.sphere (0 : E) 1 ↦ 2 * f q) p :=
      (mdifferentiableAt_const (c := (2 : ℝ))).mul hf1
    have hmul : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
        (fun q : Metric.sphere (0 : E) 1 ↦ (2 * f q) • (q : E)) p := hf2.smul hι
    rw [heq, mvfderiv_fun_sub hAι hmul, mvfderiv_fun_smul hf2 hι]
    have hAι_val : mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ (2 : ℝ) • A (q : E)) p v =
        (2 : ℝ) • A (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := by
      change mvfderiv (𝓡 n) (((2 : ℝ) • A) ∘ (↑)) p v = _
      rw [((2 : ℝ) • A).mvfderiv_comp_apply hι v]
      rfl
    have hf2_val : mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ 2 * f q) p v =
        2 * mvfderiv (𝓡 n) f p v := by
      have hfmul :=
        mvfderiv_fun_mul (mdifferentiableAt_const (I := 𝓡 n) (x := p) (c := (2 : ℝ))) hf1
      have hfc : mvfderiv (𝓡 n) (fun _ : Metric.sphere (0 : E) 1 ↦ (2 : ℝ)) p = 0 :=
        mvfderiv_const (2 : ℝ)
      exact (DFunLike.congr_fun hfmul v).trans (by
        rw [hfc, add_apply, smul_apply, smul_apply, zero_apply, smul_zero, add_zero]
        exact smul_eq_mul 2 _)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [hAι_val, hf2_val, hmvf p v]
    dsimp only [f]
    rw [add_comm]
  let z : TangentSpace (𝓡 n) p := leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1) X p v
  have hnorm_sq : ‖z‖ ^ 2 ≤ (4 * ‖A‖ * ‖v‖) * ‖z‖ := by
    rw [← real_inner_self_eq_norm_sq]
    have hgauss :=
      (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) (Filter.Eventually.of_forall inner_tangentSpace_sphere)
        hV hX z
    rw [hVp, hderiv_X, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, zero_add,
      ← inner_tangentSpace_sphere] at hgauss
    rw [hgauss]
    set ιv := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v
    set ιz := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p z
    have hιv : ‖ιv‖ = ‖v‖ := (norm_tangentSpace_sphere p v).symm
    have hιz : ‖ιz‖ = ‖z‖ := (norm_tangentSpace_sphere p z).symm
    have h1 : |2 * inner ℝ (A ιv) ιz| ≤ (2 * ‖A‖ * ‖v‖) * ‖z‖ := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |inner ℝ (A ιv) ιz| ≤ 2 * (‖A ιv‖ * ‖ιz‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * ((‖A‖ * ‖ιv‖) * ‖ιz‖) := by gcongr; exact A.le_opNorm ιv
        _ = (2 * ‖A‖ * ‖v‖) * ‖z‖ := by rw [hιv, hιz]; ring
    have h2 : |2 * inner ℝ (p : E) (A (p : E)) * inner ℝ v z| ≤ (2 * ‖A‖ * ‖v‖) * ‖z‖ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |inner ℝ (p : E) (A (p : E))| * |inner ℝ v z|
          ≤ 2 * (‖(p : E)‖ * ‖A (p : E)‖) * (‖v‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ 2 * (‖(p : E)‖ * (‖A‖ * ‖(p : E)‖)) * (‖v‖ * ‖z‖) := by
            gcongr; exact A.le_opNorm (p : E)
        _ = (2 * ‖A‖ * ‖v‖) * ‖z‖ := by rw [norm_eq_of_mem_sphere p]; ring
    calc 2 * inner ℝ (A ιv) ιz - 2 * inner ℝ (p : E) (A (p : E)) * inner ℝ v z
        ≤ |2 * inner ℝ (A ιv) ιz| + |2 * inner ℝ (p : E) (A (p : E)) * inner ℝ v z| := by
          linarith [le_abs_self (2 * inner ℝ (A ιv) ιz),
            neg_le_abs (2 * inner ℝ (p : E) (A (p : E)) * inner ℝ v z)]
      _ ≤ (2 * ‖A‖ * ‖v‖) * ‖z‖ + (2 * ‖A‖ * ‖v‖) * ‖z‖ := add_le_add h1 h2
      _ = (4 * ‖A‖ * ‖v‖) * ‖z‖ := by ring
  by_cases hz : ‖z‖ = 0
  · rw [hz]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hnorm_sq)
      (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))

/-- Concrete curved `S²` witness: on the round unit 2-sphere with its intrinsic Riemannian metric,
symmetric Rayleigh quotients `q ↦ ⟪q, A q⟫` have `4 * ‖A‖`-Lipschitz Riemannian gradient and
satisfy the Riemannian Descent Lemma. -/
theorem s2_rayleigh_lipschitz_witness
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : A.toLinearMap.IsSymmetric) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_sphere 2
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    @HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin 2)) _ _ _
        (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (A (q : EuclideanSpace ℝ (Fin 3))))
        (4 * ‖A‖) ∧
      ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x),
        inner ℝ (riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x v :
            EuclideanSpace ℝ (Fin 3))
            (A (riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x v :
              EuclideanSpace ℝ (Fin 3))) ≤
          inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (A (x : EuclideanSpace ℝ (Fin 3))) +
            inner ℝ (mgradient (𝓡 2) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (A (q : EuclideanSpace ℝ (Fin 3)))) x) v +
            ((4 * ‖A‖) / 2) * ‖v‖ ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hcomp : @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hlip := hasRiemannianLipschitzGrad_rayleigh_sphere (n := 2) A hA
  exact ⟨hlip, fun x v ↦ @riemannianDescent_le (EuclideanSpace ℝ (Fin 2)) _ _ _
    (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp _ _ hlip x v⟩

end SphereWitnesses

end Witnesses

end Optimization

end
