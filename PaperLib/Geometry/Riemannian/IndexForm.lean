module

public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.PrescribedValue
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The Geodesic Index Form and Variational Characterization of Jacobi Fields

Bilinear calculus of the Riemannian geodesic index form `TauCeti.Manifold.geodesicIndexForm`,
integration by parts against the Jacobi operator `D_t² V + R(V, γ')γ'`, variational
characterization of Jacobi fields as the radical of the index form against endpoint-zero smooth
variations, flat model-space specialization, and Euclidean and spherical witnesses.

## Main declarations
* `TauCeti.Manifold.continuousOn_inner_sectionAlong`,
  `TauCeti.Manifold.totalSpace_alongCurveWithin_eq_of_eqOn`,
  `TauCeti.Manifold.contMDiffOn_curvatureTensor_sectionAlong`.
* `TauCeti.Manifold.geodesicIndexForm`, `TauCeti.Manifold.geodesicIndexForm_def`,
  `TauCeti.Manifold.geodesicIndexForm_comm`, `TauCeti.Manifold.geodesicIndexForm_add_left`,
  `TauCeti.Manifold.geodesicIndexForm_smul_left`, `TauCeti.Manifold.geodesicIndexForm_congr`,
  `TauCeti.Manifold.geodesicIndexForm_congr_totalSpace`,
  `TauCeti.Manifold.geodesicIndexForm_eq_integral_alongCurve`.
* `TauCeti.Manifold.geodesicIndexForm_eq_sub_integral_jacobi`,
  `TauCeti.Manifold.IsJacobiFieldOn.geodesicIndexForm_eq_sub`,
  `TauCeti.Manifold.IsJacobiFieldOn.geodesicIndexForm_eq_zero_of_eq_zero`,
  `TauCeti.Manifold.IsJacobiFieldOn.geodesicIndexForm_self_eq_zero`,
  `TauCeti.Manifold.isJacobiFieldOn_Icc_iff_geodesicIndexForm_eq_zero`.
* `TauCeti.Manifold.geodesicIndexForm_model_space`,
  `TauCeti.Manifold.exists_geodesicIndexForm_pos_euclideanSpace`,
  `TauCeti.Manifold.exists_geodesicIndexForm_neg_sphere`.

## References

* Zavier Li, *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature*,
  arXiv:2607.06723 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Bundle continuity and congruence helpers -/

section BundleHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pointwise Riemannian inner product of two continuous tangent vector fields along a curve
`γ : ℝ → M` is continuous on the parameter set `s`. -/
theorem continuousOn_inner_sectionAlong [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {V₁ V₂ : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (h₁ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) s)
    (h₂ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) s) :
    ContinuousOn (fun t ↦ inner ℝ (V₁ t) (V₂ t)) s := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) h₁ h₂

private theorem inner_eq_of_totalSpace_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} {u₁ u₂ : TangentSpace I x} {v₁ v₂ : TangentSpace I y}
    (h₁ : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y v₁)
    (h₂ : TotalSpace.mk' E x u₂ = TotalSpace.mk' E y v₂) :
    inner ℝ u₁ u₂ = inner ℝ v₁ v₂ := by
  have hxy : x = y := congrArg TotalSpace.proj h₁
  subst hxy
  rw [TotalSpace.mk_inj.mp h₁, TotalSpace.mk_inj.mp h₂]

private theorem inner_curvatureTensor_eq_of_totalSpace_eq [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x y : M} {u₁ v₁ w₁ z₁ : TangentSpace I x} {u₂ v₂ w₂ z₂ : TangentSpace I y}
    (hu : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y u₂)
    (hv : TotalSpace.mk' E x v₁ = TotalSpace.mk' E y v₂)
    (hw : TotalSpace.mk' E x w₁ = TotalSpace.mk' E y w₂)
    (hz : TotalSpace.mk' E x z₁ = TotalSpace.mk' E y z₂) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u₁ v₁ w₁) z₁ =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor y u₂ v₂ w₂) z₂ := by
  have hxy : x = y := congrArg TotalSpace.proj hu
  subst hxy
  rw [TotalSpace.mk_inj.mp hu, TotalSpace.mk_inj.mp hv,
    TotalSpace.mk_inj.mp hw, TotalSpace.mk_inj.mp hz]

/-- Two tangent vector fields along curves `γ₁, γ₂ : ℝ → M` whose total-space lifts agree on `s`
have the same covariant derivative lift along `s` at every `t ∈ s`. -/
theorem totalSpace_alongCurveWithin_eq_of_eqOn [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {V₂ : ∀ t, TangentSpace I (γ₂ t)}
    {s : Set ℝ} {t : ℝ}
    (hV : EqOn (fun r ↦ TotalSpace.mk' E (γ₁ r) (V₁ r)) (fun r ↦ TotalSpace.mk' E (γ₂ r) (V₂ r)) s)
    (ht : t ∈ s) :
    TotalSpace.mk' E (γ₁ t) (alongCurveWithin cov γ₁ V₁ s t) =
      TotalSpace.mk' E (γ₂ t) (alongCurveWithin cov γ₂ V₂ s t) := by
  have hγ : EqOn γ₁ γ₂ s := fun r hr ↦ congrArg TotalSpace.proj (hV hr)
  have hpt : γ₁ t = γ₂ t := hγ ht
  have hclm : ∀ {x y : M} {u : TangentSpace I x} {v : TangentSpace I y},
      TotalSpace.mk' E x u = TotalSpace.mk' E y v →
      (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ x u =
        (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ y v := by
    intro x y u v h; cases congrArg TotalSpace.proj h; rw [TotalSpace.mk_inj.mp h]
  have heq_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ V₂ (γ₂ t)) s := fun r hr ↦ by
    rw [sectionCoord_apply, sectionCoord_apply]; exact hclm (hV hr)
  have heq_chart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
    fun r hr ↦ congrArg (extChartAt I (γ₂ t)) (hγ hr)
  have hinchart : alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin cov γ₂ V₂ s (γ₂ t) t := by
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr heq_sec (heq_sec ht), heq_sec ht,
      derivWithin_congr heq_chart (heq_chart ht), hpt]
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ (x : E),
      TotalSpace.mk' E q ((trivializationAt E (TangentSpace I) q).symmL ℝ q x) =
        TotalSpace.mk' E (γ₂ t)
          ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) x) := by
    intro q hq x; subst hq; rfl
  have h1 : alongCurveInChartWithin cov γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [alongCurveWithin_apply, alongCurveWithin_apply, h1, hinchart]
  exact hsymm (γ₁ t) hpt _

/-- Evaluating the curvature tensor of a smooth covariant derivative on three `C^n` tangent vector
fields along a curve `γ : ℝ → M` on `s` yields a `C^n` tangent vector field along `γ` on `s`. -/
theorem contMDiffOn_curvatureTensor_sectionAlong [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {n : ℕ∞} {γ : ℝ → M} {U V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t) (cov.curvatureTensor (γ t) (U t) (V t) (W t))) s := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
  intro t ht
  have hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) I n γ s t := (contMDiffWithinAt_totalSpace_iff.mp (hU t ht)).1
  have hR := ((cov.contMDiff_curvatureTensorCLM (F := E)
    (V := fun x : M ↦ TangentSpace I x)).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt
      |>.comp_contMDiffWithinAt t hγ
  simpa only [curvatureTensorCLM_apply] using
    (((hR.clm_bundle_apply (hU t ht)).clm_bundle_apply (hV t ht)).clm_bundle_apply (hW t ht))

private theorem contMDiffOn_zero_alongCurveWithin_leviCivitaConnection [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurveWithin (leviCivitaConnection I M) γ V s r)) s := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (0 + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := 0)
    (leviCivitaConnection I M) γ V
    (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection
      (m := ∞) (k := ∞) (trivializationAt E (TangentSpace I) x).open_baseSet
      (by simp) (by simp)) hs hV

private theorem not_uniqueDiffWithinAt_singleton (a : ℝ) :
    ¬ UniqueDiffWithinAt ℝ ({a} : Set ℝ) a := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
  simp

end BundleHelpers

/-! ### 2. Definition, bilinearity, integration by parts, and Jacobi radical -/

section IndexForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **The geodesic index form along a curve.** For tangent fields `V, W` along a curve `γ : ℝ → M`
and parameters `a, b : ℝ`, `geodesicIndexForm I γ V W a b` integrates
`⟪D_t V(t), D_t W(t)⟫ - ⟪R(V(t), γ'(t))γ'(t), W(t)⟫` from `a` to `b`, with longitudinal velocities
and Levi-Civita covariant derivatives taken within `uIcc a b`. -/
def geodesicIndexForm (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (uIcc a b) t)
        (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc a b) t) -
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t))

/-- Defining formula for `geodesicIndexForm`. -/
theorem geodesicIndexForm_def (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    geodesicIndexForm I γ V W a b =
      ∫ t in a..b,
        (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (uIcc a b) t)
            (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc a b) t) -
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t)) :=
  (rfl)

/-- The geodesic index form over a degenerate parameter interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem geodesicIndexForm_same (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a : ℝ) :
    geodesicIndexForm I γ V W a a = 0 := by
  simp [geodesicIndexForm_def]

/-- Reversing the orientation of `[a, b]` negates the geodesic index form. -/
theorem geodesicIndexForm_symm (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    geodesicIndexForm I γ V W b a = -geodesicIndexForm I γ V W a b := by
  rw [geodesicIndexForm_def, geodesicIndexForm_def, uIcc_comm b a, intervalIntegral.integral_symm]

/-- The geodesic index form vanishes when its left variation field is identically zero. -/
@[simp, grind =]
theorem geodesicIndexForm_zero_left (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    geodesicIndexForm I γ (fun t ↦ (0 : TangentSpace I (γ t))) W a b = 0 := by
  simp [geodesicIndexForm_def]

/-- The geodesic index form vanishes when its right variation field is identically zero. -/
@[simp, grind =]
theorem geodesicIndexForm_zero_right (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    geodesicIndexForm I γ V (fun t ↦ (0 : TangentSpace I (γ t))) a b = 0 := by
  simp [geodesicIndexForm_def]

/-- The geodesic index form depends only on the values of the two sections on `uIcc a b`. -/
theorem geodesicIndexForm_congr {γ : ℝ → M} {V₁ V₂ W₁ W₂ : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV : EqOn V₁ V₂ (uIcc a b)) (hW : EqOn W₁ W₂ (uIcc a b)) :
    geodesicIndexForm I γ V₁ W₁ a b = geodesicIndexForm I γ V₂ W₂ a b := by
  rw [geodesicIndexForm_def, geodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hDV : alongCurveWithin (leviCivitaConnection I M) γ V₁ (uIcc a b) t =
      alongCurveWithin (leviCivitaConnection I M) γ V₂ (uIcc a b) t :=
    alongCurveWithin_congr _ γ V₁ (mem_of_superset self_mem_nhdsWithin hV) (hV ht)
  have hDW : alongCurveWithin (leviCivitaConnection I M) γ W₁ (uIcc a b) t =
      alongCurveWithin (leviCivitaConnection I M) γ W₂ (uIcc a b) t :=
    alongCurveWithin_congr _ γ W₁ (mem_of_superset self_mem_nhdsWithin hW) (hW ht)
  rw [hDV, hDW, hV ht, hW ht]

/-- Bundle-level congruence for `geodesicIndexForm` when two curves and sections have equal
tangent-bundle lifts on `uIcc a b`. -/
theorem geodesicIndexForm_congr_totalSpace
    {γ₁ γ₂ : ℝ → M} {V₁ W₁ : ∀ t, TangentSpace I (γ₁ t)} {V₂ W₂ : ∀ t, TangentSpace I (γ₂ t)}
    {a b : ℝ}
    (hV : EqOn (fun t ↦ TotalSpace.mk' E (γ₁ t) (V₁ t))
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (V₂ t)) (uIcc a b))
    (hW : EqOn (fun t ↦ TotalSpace.mk' E (γ₁ t) (W₁ t))
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (W₂ t)) (uIcc a b)) :
    geodesicIndexForm I γ₁ V₁ W₁ a b = geodesicIndexForm I γ₂ V₂ W₂ a b := by
  rw [geodesicIndexForm_def, geodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hγ : EqOn γ₁ γ₂ (uIcc a b) := fun r hr ↦ congrArg TotalSpace.proj (hV hr)
  have hDV := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M) hV ht
  have hDW := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M) hW ht
  have hvel : TotalSpace.mk' E (γ₁ t) (curveVelocityWithin I γ₁ (uIcc a b) t) =
      TotalSpace.mk' E (γ₂ t) (curveVelocityWithin I γ₂ (uIcc a b) t) := by
    simpa only [curveVelocityLiftWithin_apply] using
      Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
        (mem_of_superset self_mem_nhdsWithin hγ) (hγ ht)
  rw [inner_eq_of_totalSpace_eq hDV hDW,
    inner_curvatureTensor_eq_of_totalSpace_eq (hV ht) hvel hvel (hW ht)]

/-- When `V` and `W` are `C¹` on an open set containing `uIcc a b`, the within-interval velocities
and covariant derivatives in `geodesicIndexForm` coincide with the unrestricted ones `curveVelocity`
and `alongCurve`. -/
theorem geodesicIndexForm_eq_integral_alongCurve
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a b : ℝ}
    (hs : IsOpen s) (hsub : uIcc a b ⊆ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    geodesicIndexForm I γ V W a b =
      ∫ t in a..b,
        (inner ℝ (alongCurve (leviCivitaConnection I M) γ V t)
            (alongCurve (leviCivitaConnection I M) γ W t) -
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocity I γ t) (curveVelocity I γ t)) (W t)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [geodesicIndexForm_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hu : UniqueDiffWithinAt ℝ (uIcc a b) t := uniqueDiffOn_Icc (inf_lt_sup.mpr hab) t ht
    have hts : s ∈ 𝓝 t := hs.mem_nhds (hsub ht)
    have hV_c : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t :=
      (hV t (hsub ht)).contMDiffAt hts
    have hW_c : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t :=
      (hW t (hsub ht)).contMDiffAt hts
    have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (contMDiffAt_totalSpace_iff.mp hV_c).1.mdifferentiableAt one_ne_zero
    have hγ_chart : DifferentiableAt ℝ (extChartAt I (γ t) ∘ γ) t :=
      ((mdifferentiableAt_extChartAt (mem_chart_source H (γ t))).comp t hγ_at).differentiableAt
    have hV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t :=
      differentiableAt_sectionCoord γ V (hV_c.mdifferentiableAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hW_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t :=
      differentiableAt_sectionCoord γ W (hW_c.mdifferentiableAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    rw [alongCurveWithin_subset _ γ V (subset_univ _) hu
        hV_coord.differentiableWithinAt hγ_chart.differentiableWithinAt,
      alongCurveWithin_univ,
      alongCurveWithin_subset _ γ W (subset_univ _) hu
        hW_coord.differentiableWithinAt hγ_chart.differentiableWithinAt,
      alongCurveWithin_univ,
      curveVelocityWithin_subset (subset_univ _) hu hγ_at.mdifferentiableWithinAt,
      curveVelocityWithin_univ]

/-! ### 3. Symmetry, bilinearity, integration by parts, and Jacobi radical -/

private theorem intervalIntegrable_indexForm_integrand
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≠ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc a b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (uIcc a b)) :
    IntervalIntegrable
      (fun t ↦
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (uIcc a b) t)
          (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc a b) t) -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t))
      volume a b := by
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (inf_lt_sup.mpr hab)
  have hDV := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection hu hV
  have hDW := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection hu hW
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (uIcc a b) t)) (uIcc a b) :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by norm_num) hu.uniqueMDiffOn).congr
      fun t _ ↦ (curveVelocityLiftWithin_apply γ (uIcc a b) t).symm
  have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) (n := 0)
    (hV.of_le (by norm_num)) hvel hvel
  exact ((continuousOn_inner_sectionAlong hDV.continuousOn hDW.continuousOn).sub
    (continuousOn_inner_sectionAlong hR.continuousOn hW.continuousOn)).intervalIntegrable

/-- **Symmetry of the geodesic index form.** For any curve `γ` and sections `V, W` along `γ`,
`geodesicIndexForm I γ V W a b = geodesicIndexForm I γ W V a b`. -/
theorem geodesicIndexForm_comm (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    geodesicIndexForm I γ V W a b = geodesicIndexForm I γ W V a b := by
  rw [geodesicIndexForm_def, geodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hcurv : inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t) =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (V t) := by
    rw [hm.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I),
      hm.inner_curvatureTensor_eq_neg, curvatureTensor_antisymm]
    simp [real_inner_comm]
  rw [real_inner_comm (alongCurveWithin (leviCivitaConnection I M) γ V (uIcc a b) t), hcurv]

/-- Left additivity of the geodesic index form on `C¹` vector fields along a `C¹` curve on
`uIcc a b`. -/
theorem geodesicIndexForm_add_left {γ : ℝ → M} {V₁ V₂ W : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV₁ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) (uIcc a b))
    (hV₂ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (uIcc a b)) :
    geodesicIndexForm I γ (fun t ↦ V₁ t + V₂ t) W a b =
      geodesicIndexForm I γ V₁ W a b + geodesicIndexForm I γ V₂ W a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc a b) :=
      (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV₁
    have hint₁ := intervalIntegrable_indexForm_integrand hab hγ hV₁ hW
    have hint₂ := intervalIntegrable_indexForm_integrand hab hγ hV₂ hW
    rw [geodesicIndexForm_def, geodesicIndexForm_def, geodesicIndexForm_def,
      ← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hc₁ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₁ (γ t)) (uIcc a b) t :=
      differentiableWithinAt_sectionCoord γ V₁ ((hV₁ t ht).mdifferentiableWithinAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hc₂ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₂ (γ t)) (uIcc a b) t :=
      differentiableWithinAt_sectionCoord γ V₂ ((hV₂ t ht).mdifferentiableWithinAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    rw [alongCurveWithin_add _ γ V₁ V₂ (uIcc a b) hc₁ hc₂, inner_add_left,
      map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left]
    ring

/-- Right additivity of the geodesic index form on `C¹` vector fields along a `C¹` curve on
`uIcc a b`. -/
theorem geodesicIndexForm_add_right {γ : ℝ → M} {V W₁ W₂ : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b))
    (hW₁ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t)) (uIcc a b))
    (hW₂ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W₂ t)) (uIcc a b)) :
    geodesicIndexForm I γ V (fun t ↦ W₁ t + W₂ t) a b =
      geodesicIndexForm I γ V W₁ a b + geodesicIndexForm I γ V W₂ a b := by
  rw [geodesicIndexForm_comm, geodesicIndexForm_add_left hW₁ hW₂ hV,
    geodesicIndexForm_comm γ W₁ V, geodesicIndexForm_comm γ W₂ V]

/-- Left scalar homogeneity of the geodesic index form. -/
theorem geodesicIndexForm_smul_left (γ : ℝ → M) (c : ℝ) (V W : ∀ t, TangentSpace I (γ t))
    (a b : ℝ) :
    geodesicIndexForm I γ (fun t ↦ c • V t) W a b = c * geodesicIndexForm I γ V W a b := by
  rw [geodesicIndexForm_def, geodesicIndexForm_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [alongCurveWithin_const_smul, real_inner_smul_left, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, real_inner_smul_left]
  ring

/-- Right scalar homogeneity of the geodesic index form. -/
theorem geodesicIndexForm_smul_right (γ : ℝ → M) (c : ℝ) (V W : ∀ t, TangentSpace I (γ t))
    (a b : ℝ) :
    geodesicIndexForm I γ V (fun t ↦ c • W t) a b = c * geodesicIndexForm I γ V W a b := by
  rw [geodesicIndexForm_comm, geodesicIndexForm_smul_left, geodesicIndexForm_comm]

private theorem contMDiffOn_zero_jacobiOp {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t)
        (alongCurveWithin (leviCivitaConnection I M) γ
            (alongCurveWithin (leviCivitaConnection I M) γ V s) s t +
          (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t))) s := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV
  have hD2V := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection hs
    (contMDiffOn_alongCurveWithin_leviCivitaConnection (n := 1) (m := ∞) (k := ∞)
      (by simp) (by simp) hs hV)
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num) hs.uniqueMDiffOn).congr
      fun t _ ↦ (curveVelocityLiftWithin_apply γ s t).symm
  exact hD2V.add_sectionAlong ((contMDiffOn_curvatureTensor_sectionAlong
    (leviCivitaConnection I M) (hV.of_le (by norm_num)) hvel hvel).of_le (by norm_num))

/-- **Integration by parts for the geodesic index form against the Jacobi operator.** For `a ≤ b`,
a `C²` vector field `V`, and a `C¹` vector field `W` along `γ` on `[a, b]`,
`I_{a, b}^γ(V, W) = ⟪D_t V(b), W(b)⟫ - ⟪D_t V(a), W(a)⟫ - ∫_a^b ⟪D_t² V + R(V, γ')γ', W⟫ dt`. -/
theorem geodesicIndexForm_eq_sub_integral_jacobi
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b)) :
    geodesicIndexForm I γ V W a b =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) b) (W b) -
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) a) (W a) -
        ∫ t in a..b, inner ℝ
          (alongCurveWithin (leviCivitaConnection I M) γ
              (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) (Icc a b) t +
            (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
              (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
          (W t) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [geodesicIndexForm_same, intervalIntegral.integral_same, Icc_self,
      alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ (not_uniqueDiffWithinAt_singleton a),
      inner_zero_left, sub_self, sub_zero]
  · have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab_lt
    let cov := leviCivitaConnection I M
    have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc a b) :=
      (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV
    have hDV := contMDiffOn_alongCurveWithin_leviCivitaConnection (n := 1) (m := ∞) (k := ∞)
      (by simp) (by simp) hu hV
    have hD2V := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection hu hDV
    have hDW := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection hu hW
    let h : ℝ → ℝ := fun t ↦ inner ℝ (alongCurveWithin cov γ V (Icc a b) t) (W t)
    let h' : ℝ → ℝ := fun t ↦
      inner ℝ (alongCurveWithin cov γ (alongCurveWithin cov γ V (Icc a b)) (Icc a b) t) (W t) +
        inner ℝ (alongCurveWithin cov γ V (Icc a b) t) (alongCurveWithin cov γ W (Icc a b) t)
    have hh'_cont : ContinuousOn h' (Icc a b) :=
      (continuousOn_inner_sectionAlong hD2V.continuousOn hW.continuousOn).add
        (continuousOn_inner_sectionAlong hDV.continuousOn hDW.continuousOn)
    have hftc : ∫ t in a..b, h' t = h b - h a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (continuousOn_inner_sectionAlong hDV.continuousOn hW.continuousOn)
        (fun t ht ↦ (hm.hasDerivWithinAt_inner_alongCurveWithin
          (hγ.mdifferentiableOn two_ne_zero t (Ioo_subset_Icc_self ht))
          (differentiableWithinAt_sectionCoord γ _
            ((hDV t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt one_ne_zero)
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
          (differentiableWithinAt_sectionCoord γ W
            ((hW t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt one_ne_zero)
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
        (hh'_cont.intervalIntegrable_of_Icc hab)
    have hJ_cont := continuousOn_inner_sectionAlong (contMDiffOn_zero_jacobiOp hu hV).continuousOn
      hW.continuousOn
    have hcongr : (∫ t in a..b,
        (inner ℝ (alongCurveWithin cov γ V (Icc a b) t) (alongCurveWithin cov γ W (Icc a b) t) -
          inner ℝ (cov.curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t)) (W t))) =
        ∫ t in a..b, (h' t - inner ℝ
          (alongCurveWithin cov γ (alongCurveWithin cov γ V (Icc a b)) (Icc a b) t +
            cov.curvatureTensor (γ t) (V t)
              (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
          (W t)) := intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [h']; rw [inner_add_left]; ring
    rw [geodesicIndexForm_def, uIcc_of_le hab, hcongr,
      intervalIntegral.integral_sub (hh'_cont.intervalIntegrable_of_Icc hab)
        (hJ_cont.intervalIntegrable_of_Icc hab), hftc]

/-- Pairing a Jacobi field `V` on `[a, b]` (`a ≤ b`) against any `C¹` vector field `W` reduces the
geodesic index form to the boundary terms `⟪D_t V(b), W(b)⟫ - ⟪D_t V(a), W(a)⟫`. -/
theorem IsJacobiFieldOn.geodesicIndexForm_eq_sub
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : IsJacobiFieldOn I γ V (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b)) :
    geodesicIndexForm I γ V W a b =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) b) (W b) -
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) a) (W a) := by
  rw [geodesicIndexForm_eq_sub_integral_jacobi hab hV.contMDiffOn hW]
  have hzero : (∫ t in a..b, inner ℝ
      (alongCurveWithin (leviCivitaConnection I M) γ
          (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b)) (Icc a b) t +
        (leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
      (W t)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at ht
    rw [hV.equation t ht, inner_zero_left]
  rw [hzero, sub_zero]

/-- A Jacobi field `V` on `[a, b]` (`a ≤ b`) is index-form-orthogonal to every `C¹` vector field `W`
vanishing at both endpoints `a` and `b`. -/
theorem IsJacobiFieldOn.geodesicIndexForm_eq_zero_of_eq_zero
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : IsJacobiFieldOn I γ V (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b))
    (hWa : W a = 0) (hWb : W b = 0) :
    geodesicIndexForm I γ V W a b = 0 := by
  rw [hV.geodesicIndexForm_eq_sub hab hW, hWa, hWb, inner_zero_right, inner_zero_right, sub_self]

/-- A Jacobi field `V` on `[a, b]` (`a ≤ b`) vanishing at both endpoints has zero quadratic index
form `I_{a, b}^γ(V, V) = 0`. -/
theorem IsJacobiFieldOn.geodesicIndexForm_self_eq_zero
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : IsJacobiFieldOn I γ V (Icc a b)) (hVa : V a = 0) (hVb : V b = 0) :
    geodesicIndexForm I γ V V a b = 0 :=
  hV.geodesicIndexForm_eq_zero_of_eq_zero hab (hV.contMDiffOn.of_le (by norm_num)) hVa hVb

/-- **Variational characterization of Jacobi fields on `[a, b]`.** On a boundaryless smooth
Riemannian manifold with `a < b`, a `C²` vector field `V` along a geodesic `γ` on `[a, b]` is a
Jacobi field on `[a, b]` if and only if `geodesicIndexForm I γ V W a b = 0` for every smooth
vector field `W` along `γ` on `[a, b]` vanishing at `a` and `b`. -/
theorem isJacobiFieldOn_Icc_iff_geodesicIndexForm_eq_zero [I.Boundaryless]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a < b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b)) :
    IsJacobiFieldOn I γ V (Icc a b) ↔
      ∀ W : ∀ t, TangentSpace I (γ t),
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b) →
        W a = 0 → W b = 0 → geodesicIndexForm I γ V W a b = 0 := by
  constructor
  · exact fun hJ W hW hWa hWb ↦
      hJ.geodesicIndexForm_eq_zero_of_eq_zero hab.le (hW.of_le (by simp)) hWa hWb
  · intro hrad
    let cov := leviCivitaConnection I M
    let J : ∀ t, TangentSpace I (γ t) := fun t ↦
      alongCurveWithin cov γ (alongCurveWithin cov γ V (Icc a b)) (Icc a b) t +
        cov.curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t)
    have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) := hγ.contMDiffOn_infty
    have hJ_0 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0 (fun t ↦ TotalSpace.mk' E (γ t) (J t)) (Icc a b) :=
      contMDiffOn_zero_jacobiOp (uniqueDiffOn_Icc hab) hV
    have hJ_Ioo : ∀ t₀ ∈ Ioo a b, J t₀ = 0 := by
      intro t₀ ht₀
      by_contra hJt₀
      obtain ⟨X, hX, hXt₀⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (J t₀)
      let g : ℝ → ℝ := fun t ↦ inner ℝ (J t) (X (γ t))
      have hg_cont : ContinuousOn g (Icc a b) := continuousOn_inner_sectionAlong hJ_0.continuousOn
        (hX.comp_contMDiffOn hγ_smooth).continuousOn
      have hg_pos : 0 < g t₀ := by
        dsimp only [g]; rw [hXt₀, real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.mpr hJt₀) 2
      obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp
        (((hg_cont t₀ (Ioo_subset_Icc_self ht₀)).continuousAt
          (Icc_mem_nhds ht₀.1 ht₀.2)).eventually (lt_mem_nhds hg_pos))
      have hm_pos : 0 < min ε (min (t₀ - a) (b - t₀)) :=
        lt_min hε (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
      set r := min ε (min (t₀ - a) (b - t₀)) / 2
      have hr : 0 < r := half_pos hm_pos
      have hm_nn : 0 ≤ min ε (min (t₀ - a) (b - t₀)) := hm_pos.le
      have hr1 : r ≤ t₀ - a := (half_le_self hm_nn).trans
        ((min_le_right _ _).trans (min_le_left _ _))
      have hr2 : r ≤ b - t₀ := (half_le_self hm_nn).trans
        ((min_le_right _ _).trans (min_le_right _ _))
      let φ : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      have hφa : φ a = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀.1)]; change r ≤ -(a - t₀); linarith)
      have hφb : φ b = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀.2)]; change r ≤ b - t₀; linarith)
      let W : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • X (γ t)
      have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b) :=
        φ.contDiff.contMDiff.contMDiffOn.smul_totalSpace (hX.comp_contMDiffOn hγ_smooth)
      have hzero_int : ∫ t in a..b, φ t * g t = 0 := by
        have hibp := geodesicIndexForm_eq_sub_integral_jacobi hab.le hV (hW_smooth.of_le (by simp))
        have hWa : W a = 0 := by simp [W, hφa]
        have hWb : W b = 0 := by simp [W, hφb]
        rw [hrad W hW_smooth hWa hWb, hWa, hWb, inner_zero_right, inner_zero_right,
          sub_self, zero_sub, eq_comm, neg_eq_zero] at hibp
        simpa only [W, g, real_inner_smul_right] using hibp
      have hnn : ∀ t ∈ Icc a b, 0 ≤ φ t * g t := fun t _ ↦ by
        by_cases ht : t ∈ ball t₀ r
        · have hr_le : r ≤ ε := by
            have := min_le_left ε (min (t₀ - a) (b - t₀)); dsimp only [r]; linarith
          exact mul_nonneg φ.nonneg (hεg (lt_of_lt_of_le (Metric.mem_ball.mp ht) hr_le)).le
        · have hφt : φ t = 0 := Function.notMem_support.mp (by rwa [φ.support_eq])
          rw [hφt, zero_mul]
      have hcont_prod : ContinuousOn (fun t ↦ φ t * g t) (Icc a b) :=
        (φ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn.mul hg_cont
      have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn t (Ioc_subset_Icc_self ht))
        (hcont_prod.intervalIntegrable_of_Icc hab.le)).mp hzero_int
      have heq0 : φ t₀ * g t₀ = 0 :=
        Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
          isOpen_Ioo (hcont_prod.mono Ioo_subset_Icc_self) continuousOn_const ht₀
      rw [φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), one_mul] at heq0
      exact hg_pos.ne' heq0
    have hnorm_cont : ContinuousOn (fun t ↦ ‖J t‖) (Icc a b) := by
      have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      exact (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
        hJ_0.continuousOn
    refine ⟨hγ, hV, fun t ht ↦ ?_⟩
    change J t = 0
    rw [← norm_eq_zero]
    exact Set.EqOn.of_subset_closure
      (f := fun r ↦ ‖J r‖) (g := fun _ ↦ (0 : ℝ))
      (fun r hr ↦ by dsimp only; rw [hJ_Ioo r hr, norm_zero])
      hnorm_cont continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset ht


end IndexForm

/-! ### 3. Flat model-space formula and Euclidean/spherical witnesses -/

section Witnesses

/-- In a finite-dimensional real inner-product space `F` equipped with its standard flat Riemannian
metric, the curvature term vanishes and `geodesicIndexForm` reduces to the `L²` inner product of
ordinary `derivWithin` derivatives on `uIcc a b`. -/
theorem geodesicIndexForm_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (γ : ℝ → F) (V W : ∀ t, TangentSpace 𝓘(ℝ, F) (γ t)) (a b : ℝ) :
    geodesicIndexForm 𝓘(ℝ, F) γ V W a b =
      ∫ t in a..b,
        inner ℝ (derivWithin (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) (uIcc a b) t)
          (derivWithin (fun r ↦ NormedSpace.fromTangentSpace (γ r) (W r)) (uIcc a b) t) := by
  rw [geodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [curvatureTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, inner_zero_left, sub_zero]
  rw [← alongCurveWithin_leviCivitaConnection_model_space,
    ← alongCurveWithin_leviCivitaConnection_model_space]
  rfl

/-- **Positive Euclidean witness for the geodesic index form.** On `EuclideanSpace ℝ (Fin 2)`,
there exist an all-time unit-speed geodesic `γ` and a smooth endpoint-zero variation field `V` on
`[0, 1]` with `0 < geodesicIndexForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ V V 0 1`. -/
theorem exists_geodesicIndexForm_pos_euclideanSpace :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2))
      (V : ∀ t, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ t)),
      IsGeodesicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ t) (V t)) ∧
      V 0 = 0 ∧ V 1 = 0 ∧
      0 < geodesicIndexForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ V V 0 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ 0 + t • b 0
  let W : ∀ x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm (b 1)
  let V : ∀ t, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ t) :=
    fun t ↦ (t * (1 - t)) • W (γ t)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hW_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (W x)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const
  have hf_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ t * (1 - t)) := by fun_prop
  refine ⟨γ, V, isGeodesicCurve_add_smul 0 (b 0), ?_, ?_, ?_, ?_⟩
  · exact hf_smooth.contMDiff.smul_totalSpace (hW_smooth.comp hγ_smooth)
  · simp [V]
  · simp [V]
  · rw [geodesicIndexForm_model_space]
    have hV_eq : (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) =
        fun r : ℝ ↦ (r * (1 - r)) • b 1 := by
      ext r; simp [V, W]
    have hb1_norm : ‖b 1‖ = 1 := b.orthonormal.1 1
    rw [hV_eq]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        derivWithin (fun r : ℝ ↦ (r * (1 - r)) • b 1) (uIcc 0 1) t = (1 - 2 * t) • b 1 := by
      intro t ht
      have hhas : HasDerivAt (fun r : ℝ ↦ (r * (1 - r)) • b 1) ((1 - 2 * t) • b 1) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 - 2 * t) t := by
          have hp := (hasDerivAt_id' t).mul
            (HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t))
          exact hp.congr_deriv (by simp; ring)
        exact h1.smul_const (b 1)
      have hu : UniqueDiffWithinAt ℝ (uIcc 0 1) t := by
        rw [uIcc_of_le zero_le_one] at ht ⊢
        exact uniqueDiffOn_Icc zero_lt_one t ht
      exact hhas.hasDerivWithinAt.derivWithin hu
    have hint : (∫ t in (0 : ℝ)..1,
        inner ℝ (derivWithin (fun r : ℝ ↦ (r * (1 - r)) • b 1) (uIcc 0 1) t)
          (derivWithin (fun r : ℝ ↦ (r * (1 - r)) • b 1) (uIcc 0 1) t)) =
        ∫ t in (0 : ℝ)..1, (1 - 2 * t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hd t ht, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hb1_norm, one_pow, mul_one, sq]
    rw [hint]
    have heval : ∫ t in (0 : ℝ)..1, (1 - 2 * t) ^ 2 = 1 / 3 := by
      have hpoly : ∀ t : ℝ,
          HasDerivAt (fun r : ℝ ↦ r - 2 * r ^ 2 + 4 / 3 * r ^ 3) ((1 - 2 * t) ^ 2) t := by
        intro t
        refine (((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t)).const_mul 2)).add
          (((hasDerivAt_pow 3 t)).const_mul (4 / 3))).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hpoly t)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    rw [heval]
    positivity

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- **Negative spherical witness past the conjugate locus.** On the round unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, along a unit-speed great-circle geodesic of any
length `L > π`, there exists a smooth endpoint-zero normal variation field `V` on `[0, L]` with
`geodesicIndexForm (𝓡 2) γ V V 0 L < 0`. -/
theorem exists_geodesicIndexForm_neg_sphere {L : ℝ} (hL : Real.pi < L) :
    ∃ (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (V : ∀ t, TangentSpace (𝓡 2) (γ t)),
      IsGeodesicCurve (𝓡 2) γ ∧
      (∀ t, ‖curveVelocity (𝓡 2) γ t‖ = 1) ∧
      pathELength (𝓡 2) γ 0 L = ENNReal.ofReal L ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2).tangent ∞
        (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ t) (V t)) ∧
      V 0 = 0 ∧ V L = 0 ∧
      geodesicIndexForm (𝓡 2) γ V V 0 L < 0 := by
  have hL_pos : 0 < L := Real.pi_pos.trans hL
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨b 1, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 1)⟩
  have hpq : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) = 0 :=
    b.orthonormal.2 (by decide)
  have he2_p : inner ℝ (b 2) (p : EuclideanSpace ℝ (Fin 3)) = 0 := b.orthonormal.2 (by decide)
  have he2_q : inner ℝ (b 2) (q : EuclideanSpace ℝ (Fin 3)) = 0 := b.orthonormal.2 (by decide)
  let γ := TauCeti.sphereGreatCircle p q hpq
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
    (TauCeti.contMDiff_sphereGreatCircle p q hpq).of_le le_top
  let hgt : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun x ↦ inner ℝ (b 2) (x : EuclideanSpace ℝ (Fin 3))
  let U : ∀ t, TangentSpace (𝓡 2) (γ t) := fun t ↦ mgradient (𝓡 2) hgt (γ t)
  have hU_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2).tangent ∞
      (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ t) (U t)) :=
    (contMDiff_mgradient ((innerSL ℝ (b 2)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := ∞)))).comp hγ_smooth
  have hU_ambient : ∀ t,
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (γ t) (U t) = b 2 := fun t ↦ by
    dsimp only [U, hgt]
    rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, TauCeti.coe_sphereGreatCircle,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, he2_p, he2_q,
      mul_zero, mul_zero, add_zero, zero_smul, sub_zero]
  let covS := leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hU_par : ∀ t, alongCurve covS γ U t = 0 := fun t ↦ ext_inner_right ℝ fun w ↦ by
    have hcoord := differentiableAt_sectionCoord γ U ((hU_smooth t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
    have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 2)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) (γ r) (U r))
        0 t := by simp_rw [hU_ambient]; exact hasDerivAt_const t (b 2)
    rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_alongCurve_eq_inner
      (contMDiff_coe_sphere (m := 2)).contMDiffAt TauCeti.inner_tangentSpace_sphere
      ((hγ_smooth t).mdifferentiableAt (by simp)) hcoord ha, inner_zero_left, inner_zero_left]
  have hU_norm : ∀ t, ‖U t‖ = 1 := fun t ↦ by
    rw [TauCeti.norm_tangentSpace_sphere, hU_ambient t, b.orthonormal.1 2]
  have hU_orth_vel : ∀ t, inner ℝ (U t) (curveVelocity (𝓡 2) γ t) = 0 := fun t ↦ by
    rw [TauCeti.inner_tangentSpace_sphere, hU_ambient t,
      TauCeti.mvfderiv_coe_curveVelocity_sphereGreatCircle,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, he2_p, he2_q,
      mul_zero, mul_zero, add_zero]
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t / L)
  have hf_deriv : ∀ t, HasDerivAt f ((Real.pi / L) * Real.cos (Real.pi * t / L)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / L) (Real.pi / L) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Real.pi).div_const L
    simpa only [f, Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi * t / L)).scomp t hlin
  let V : ∀ t, TangentSpace (𝓡 2) (γ t) := fun t ↦ f t • U t
  have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2).tangent ∞
      (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ t) (V t)) :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L)).contMDiff
      |>.smul_totalSpace hU_smooth
  refine ⟨γ, V, TauCeti.isGeodesicCurve_sphereGreatCircle p q hpq,
    TauCeti.norm_curveVelocity_sphereGreatCircle p q hpq, ?_, hV_smooth, by simp [V, f], ?_, ?_⟩
  · simpa [sub_zero] using pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 2) (γ := γ)
      (a := 0) (b := L) (fun t _ ↦ TauCeti.norm_curveVelocity_sphereGreatCircle p q hpq t)
  · dsimp only [V, f]; rw [mul_div_cancel_right₀ _ hL_pos.ne', Real.sin_pi, zero_smul]
  · rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
      (hV_smooth.contMDiffOn.of_le (by simp)) (hV_smooth.contMDiffOn.of_le (by simp))]
    have hpt : ∀ t : ℝ, inner ℝ (alongCurve covS γ V t) (alongCurve covS γ V t) -
        inner ℝ (covS.curvatureTensor (γ t) (V t) (curveVelocity (𝓡 2) γ t)
          (curveVelocity (𝓡 2) γ t)) (V t) =
        (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) ^ 2 - Real.sin (Real.pi * t / L) ^ 2 := by
      intro t
      have hDtV : alongCurve covS γ V t = ((Real.pi / L) * Real.cos (Real.pi * t / L)) • U t := by
        rw [alongCurve_smul _ γ U f (hf_deriv t).differentiableAt
          (differentiableAt_sectionCoord γ U ((hU_smooth t).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt _ _ _)),
          (hf_deriv t).deriv, hU_par t, smul_zero, add_zero]
      have hR : covS.curvatureTensor (γ t) (V t) (curveVelocity (𝓡 2) γ t)
          (curveVelocity (𝓡 2) γ t) = V t := by
        dsimp only [covS, V]
        rw [TauCeti.curvatureTensor_sphere, real_inner_self_eq_norm_sq,
          TauCeti.norm_curveVelocity_sphereGreatCircle p q hpq t, one_pow, one_smul,
          real_inner_smul_left, hU_orth_vel t, mul_zero, zero_smul, sub_zero]
      have h1 : inner ℝ (alongCurve covS γ V t) (alongCurve covS γ V t) =
          (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) ^ 2 := by
        rw [hDtV, real_inner_self_eq_norm_sq, norm_smul, hU_norm t, mul_one,
          Real.norm_eq_abs, sq_abs, mul_pow]
      have h2 : inner ℝ (V t) (V t) = Real.sin (Real.pi * t / L) ^ 2 := by
        dsimp only [V, f]
        rw [real_inner_self_eq_norm_sq, norm_smul, hU_norm t, mul_one, Real.norm_eq_abs, sq_abs]
      rw [h1, hR, h2]
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t]
    have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL_pos.ne'
    have hcos : ∫ t in (0 : ℝ)..L, Real.cos (Real.pi * t / L) ^ 2 = L / 2 := by
      have h1 : (fun t : ℝ ↦ Real.cos (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.cos ((Real.pi / L) * t) ^ 2 := by ext t; ring_nf
      rw [h1, intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hc]
      simp [div_mul_cancel₀ _ hL_pos.ne', integral_cos_sq]
      field_simp
    have hsin : ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
      have h1 : (fun t : ℝ ↦ Real.sin (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.sin ((Real.pi / L) * t) ^ 2 := by ext t; ring_nf
      rw [h1, intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hc]
      simp [div_mul_cancel₀ _ hL_pos.ne', integral_sin_sq]
      field_simp
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_const_mul, hcos, hsin]
    have hpi_lt_one : Real.pi / L < 1 := (div_lt_one hL_pos).mpr hL
    have hsq_lt : (Real.pi / L) ^ 2 < 1 := by nlinarith [div_pos Real.pi_pos hL_pos]
    nlinarith

end Witnesses

end TauCeti.Manifold

end
