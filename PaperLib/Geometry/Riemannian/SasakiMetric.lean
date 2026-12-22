/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Connection Connectors, Horizontal-Vertical Splitting, and the Sasaki Metric

On a finite-dimensional smooth manifold `M` equipped with a linear connection `∇` on `TM`, the
tangent space `T_z(TM)` at `z = (x, v) ∈ TM` decomposes into horizontal and vertical subspaces via
the projection differential `dπ_M : T_z(TM) → T_x M` and the connection connector
`K_z : T_z(TM) → T_x M`. When `(M, g)` is a Riemannian manifold equipped with its Levi-Civita
connection, pulling back the orthogonal direct sum `g_x ⊕ g_x` along this splitting yields Sasaki's
Riemannian metric `g^S` on `TM`.

## Main declarations

- `RiemannianGeometry.horizontalProj`, `RiemannianGeometry.horizontalProj_apply`: differential of
  the bundle projection `π_M : TM → M`.
- `RiemannianGeometry.verticalLift`, `RiemannianGeometry.verticalLift_apply`,
  `RiemannianGeometry.horizontalProj_verticalLift`: vertical lift `vl_z : T_x M →L[ℝ] T_z(TM)`.
- `RiemannianGeometry.connectionConnector`, `RiemannianGeometry.connectionConnector_apply`,
  `RiemannianGeometry.connectionConnector_verticalLift`: connection connector `K_z` induced by a
  covariant derivative on `TM`.
- `RiemannianGeometry.horizontalLift`, `RiemannianGeometry.horizontalProj_horizontalLift`,
  `RiemannianGeometry.connectionConnector_horizontalLift`,
  `RiemannianGeometry.horizontalVerticalEquiv`: horizontal lift and continuous linear splitting
  equivalence `T_z(TM) ≃L[ℝ] T_x M × T_x M`.
- `RiemannianGeometry.horizontalProj_curveVelocity_tangentCurve`,
  `RiemannianGeometry.connectionConnector_curveVelocity_tangentCurve`: horizontal and vertical
  components of the velocity of a curve `γ(t) = (u(t), V(t))` in `TM`.
- `RiemannianGeometry.sasakiInner`, `RiemannianGeometry.sasakiInner_symm`,
  `RiemannianGeometry.sasakiInner_self_nonneg`, `RiemannianGeometry.sasakiInner_self_eq_zero_iff`,
  `RiemannianGeometry.sasakiInner_horizontalLift_verticalLift`,
  `RiemannianGeometry.sasakiInner_horizontalLift`, `RiemannianGeometry.sasakiInner_verticalLift`,
  `RiemannianGeometry.sasakiInner_vectorSpace`, `RiemannianGeometry.sasakiRiemannianMetric`,
  `RiemannianGeometry.sasakiRiemannianBundle`: Sasaki inner product on `T_z(TM)`, orthogonality
  of horizontal and vertical subspaces, Euclidean flatness, and bundled `C^n` Riemannian metric
  and `RiemannianBundle` structure on `TM`.
- `RiemannianGeometry.sasakiInner_euclideanTwo_witness`,
  `RiemannianGeometry.sasakiInner_sphereTwo_witness`: concrete non-vacuity witnesses on `ℝ²` and
  `S²`.

## References

* Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker, *Retraction based regression methods
  on Riemannian manifolds*, arXiv:2606.02116 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Connection connectors and horizontal-vertical splitting -/

section BasicProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The horizontal projection `(dπ_M)_z : T_z(TM) →L[ℝ] T_{π(z)} M` induced by the tangent bundle
projection `TotalSpace.proj : TM → M`. -/
def horizontalProj (z : TangentBundle I M) :
    TangentSpace I.tangent z →L[ℝ] TangentSpace I z.proj :=
  mfderiv I.tangent I (TotalSpace.proj : TangentBundle I M → M) z

/-- Evaluation formula for `horizontalProj`. -/
theorem horizontalProj_apply (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    horizontalProj z ξ = mfderiv I.tangent I (TotalSpace.proj : TangentBundle I M → M) z ξ := by
  unfold horizontalProj; rfl

/-- The vertical lift `vl_z : T_{π(z)} M →L[ℝ] T_z(TM)` defined as the differential at `z.2` of the
fiber inclusion `w ↦ (z.proj, w)`. -/
def verticalLift (z : TangentBundle I M) :
    TangentSpace I z.proj →L[ℝ] TangentSpace I.tangent z :=
  (mfderiv 𝓘(ℝ, E) I.tangent
    (fun w : E ↦ TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm w))
    (tangentSpaceCastModel I z.proj z.snd)).comp
    (tangentSpaceCastModel I z.proj).toContinuousLinearMap

/-- Evaluation formula for `verticalLift`. -/
theorem verticalLift_apply (z : TangentBundle I M) (w : TangentSpace I z.proj) :
    verticalLift z w =
      mfderiv 𝓘(ℝ, E) I.tangent
        (fun u : E ↦ TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm u))
        (tangentSpaceCastModel I z.proj z.snd) (tangentSpaceCastModel I z.proj w) := by
  unfold verticalLift; rfl

/-- In the extended chart of `TM` at `z`, `horizontalProj z ξ` reads as the first component of
`tangentSpaceCastModel I.tangent z ξ`. -/
private theorem tangentSpaceCastModel_horizontalProj [I.Boundaryless] (z : TangentBundle I M)
    (ξ : TangentSpace I.tangent z) :
    tangentSpaceCastModel I z.proj (horizontalProj z ξ) =
      (tangentSpaceCastModel I.tangent z ξ).1 := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  have hmd : MDifferentiableAt I.tangent I (TotalSpace.proj : TangentBundle I M → M) z :=
    (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (n := 1)).mdifferentiableAt one_ne_zero
  rw [horizontalProj_apply, hmd.mfderiv]
  have hwr : writtenInExtChartAt I.tangent I z (TotalSpace.proj : TangentBundle I M → M) =ᶠ[
      𝓝 (extChartAt I.tangent z z)] Prod.fst := by
    filter_upwards [(isOpen_extChartAt_target (I := I.tangent) z).mem_nhds
      (mem_extChartAt_target z)] with p hp
    simp only [writtenInExtChartAt, Function.comp_apply]
    have h1 := congrArg Prod.fst ((extChartAt I.tangent z).right_inv hp)
    rw [FiberBundle.extChartAt] at h1
    exact h1
  have hfd : fderivWithin ℝ
      (writtenInExtChartAt I.tangent I z (TotalSpace.proj : TangentBundle I M → M))
      (Set.range I.tangent) (extChartAt I.tangent z z) =
      ContinuousLinearMap.fst ℝ E E := by
    rw [Filter.EventuallyEq.fderivWithin_eq (hwr.filter_mono nhdsWithin_le_nhds) hwr.self_of_nhds]
    exact hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
      (I.tangent.uniqueDiffOn _ (mem_range_self _))
  rw [hfd]
  rfl

/-- In the extended chart of `TM` at `z`, `verticalLift z w` reads as
`(0, tangentSpaceCastModel I z.proj w)`. -/
private theorem tangentSpaceCastModel_verticalLift (z : TangentBundle I M)
    (w : TangentSpace I z.proj) :
    tangentSpaceCastModel I.tangent z (verticalLift z w) =
      (0, tangentSpaceCastModel I z.proj w) := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  let ι : E → TangentBundle I M :=
    fun u ↦ TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm u)
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I.tangent ι (tangentSpaceCastModel I z.proj z.snd) := by
    have hcmd : ContMDiffAt 𝓘(ℝ, E) I.tangent 1 ι (tangentSpaceCastModel I z.proj z.snd) := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_const, ?_⟩
      have hconst : (fun u : E ↦
          (trivializationAt E (TangentSpace I) z.proj
            ⟨z.proj, (tangentSpaceCastModel I z.proj).symm u⟩).2) = id := by
        ext u
        rw [← (trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt_apply_of_mem
          (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' z.proj),
          TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
        exact (tangentSpaceCastModel I z.proj).apply_symm_apply u
      rw [hconst]
      exact contMDiffAt_id
    exact hcmd.mdifferentiableAt one_ne_zero
  rw [verticalLift_apply, hmd.mfderiv]
  have hwr : writtenInExtChartAt 𝓘(ℝ, E) I.tangent (tangentSpaceCastModel I z.proj z.snd) ι =
      fun u : E ↦ (extChartAt I z.proj z.proj, u) := by
    ext u
    · simp [writtenInExtChartAt, ι]
    · change ((trivializationAt E (TangentSpace I) z.proj)
          ⟨z.proj, (tangentSpaceCastModel I z.proj).symm u⟩).2 = u
      rw [← (trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt_apply_of_mem
        (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' z.proj),
        TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
      exact (tangentSpaceCastModel I z.proj).apply_symm_apply u
  have hfderiv : fderivWithin ℝ
      (writtenInExtChartAt 𝓘(ℝ, E) I.tangent (tangentSpaceCastModel I z.proj z.snd) ι)
      (Set.range (𝓘(ℝ, E)))
      (extChartAt 𝓘(ℝ, E) (tangentSpaceCastModel I z.proj z.snd)
        (tangentSpaceCastModel I z.proj z.snd)) =
      (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E) := by
    rw [hwr]
    exact ((hasFDerivAt_const (extChartAt I z.proj z.proj) _).prodMk
      (hasFDerivAt_id _)).hasFDerivWithinAt.fderivWithin
        ((𝓘(ℝ, E)).uniqueDiffOn _ (mem_range_self _))
  rw [hfderiv]
  rfl

/-- Horizontal projection annihilates every vertical lift: `dπ_M(vl_z(w)) = 0`. -/
@[simp]
theorem horizontalProj_verticalLift [I.Boundaryless] (z : TangentBundle I M)
    (w : TangentSpace I z.proj) :
    horizontalProj z (verticalLift z w) = 0 := by
  apply (tangentSpaceCastModel I z.proj).injective
  rw [tangentSpaceCastModel_horizontalProj, tangentSpaceCastModel_verticalLift, map_zero]

end BasicProjections

section ConnectorAndSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The connection connector `K_z : T_z(TM) →L[ℝ] T_{π(z)} M` induced by a covariant derivative
`cov` on `TM`, given in the canonical trivialization at `x = z.proj` by
`K_z(ξ) = δv + Γ_x(v, δx)`. -/
def connectionConnector
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) :
    TangentSpace I.tangent z →L[ℝ] TangentSpace I z.proj :=
  let e := trivializationAt E (TangentSpace I) z.proj
  let Γ := TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj
  let vCoord : E := e.continuousLinearMapAt ℝ z.proj z.snd
  (e.symmL ℝ z.proj).comp
    ((ContinuousLinearMap.snd ℝ E E).comp
        (tangentSpaceCastModel I.tangent z).toContinuousLinearMap +
      (Γ vCoord).comp
        ((ContinuousLinearMap.fst ℝ E E).comp
          (tangentSpaceCastModel I.tangent z).toContinuousLinearMap))

/-- Evaluation formula for `connectionConnector` in chart coordinates. -/
theorem connectionConnector_apply
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    connectionConnector cov z ξ =
      (trivializationAt E (TangentSpace I) z.proj).symmL ℝ z.proj
        ((tangentSpaceCastModel I.tangent z ξ).2 +
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            (cov.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj
            ((trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt ℝ z.proj z.snd)
            (tangentSpaceCastModel I.tangent z ξ).1) := by
  unfold connectionConnector; rfl

/-- The connection connector is a left inverse to `verticalLift`: `K_z(vl_z(w)) = w`. -/
@[simp]
theorem connectionConnector_verticalLift
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (w : TangentSpace I z.proj) :
    connectionConnector cov z (verticalLift z w) = w := by
  rw [connectionConnector_apply, tangentSpaceCastModel_verticalLift, map_zero, add_zero,
    TauCeti.Manifold.symmL_trivializationAt_self]
  rfl

/-- The horizontal lift `hl_z : T_{π(z)} M →L[ℝ] T_z(TM)` characterized by
`dπ_M(hl_z(u)) = u` and `K_z(hl_z(u)) = 0`. -/
def horizontalLift
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) :
    TangentSpace I z.proj →L[ℝ] TangentSpace I.tangent z :=
  let e := trivializationAt E (TangentSpace I) z.proj
  let Γ := TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj
  let vCoord : E := e.continuousLinearMapAt ℝ z.proj z.snd
  (tangentSpaceCastModel I.tangent z).symm.toContinuousLinearMap.comp
    ((tangentSpaceCastModel I z.proj).toContinuousLinearMap.prod
      (-(Γ vCoord).comp (tangentSpaceCastModel I z.proj).toContinuousLinearMap))

/-- `horizontalProj` is a left inverse to `horizontalLift`: `dπ_M(hl_z(u)) = u`. -/
@[simp]
theorem horizontalProj_horizontalLift [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (u : TangentSpace I z.proj) :
    horizontalProj z (horizontalLift cov z u) = u := by
  apply (tangentSpaceCastModel I z.proj).injective
  rw [tangentSpaceCastModel_horizontalProj]
  simp [horizontalLift]

/-- The connection connector annihilates every horizontal lift: `K_z(hl_z(u)) = 0`. -/
@[simp]
theorem connectionConnector_horizontalLift
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (u : TangentSpace I z.proj) :
    connectionConnector cov z (horizontalLift cov z u) = 0 := by
  rw [connectionConnector_apply]
  simp only [horizontalLift, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.apply_symm_apply,
    neg_apply, neg_add_cancel, map_zero]

/-- Every second tangent vector `ξ ∈ T_z(TM)` decomposes as `hl_z(dπ_M(ξ)) + vl_z(K_z(ξ))`. -/
theorem horizontalLift_add_verticalLift_eq [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    horizontalLift cov z (horizontalProj z ξ) +
      verticalLift z (connectionConnector cov z ξ) = ξ := by
  apply (tangentSpaceCastModel I.tangent z).injective
  rw [map_add, tangentSpaceCastModel_verticalLift]
  ext
  · simp [horizontalLift, tangentSpaceCastModel_horizontalProj]
  · simp only [horizontalLift, connectionConnector_apply, tangentSpaceCastModel_horizontalProj,
      TauCeti.Manifold.symmL_trivializationAt_self, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearMap.prod_apply, neg_apply, Prod.snd_add]
    change -_ + (((tangentSpaceCastModel I.tangent z) ξ).2 + _) =
      ((tangentSpaceCastModel I.tangent z) ξ).2
    abel

/-- The horizontal-vertical splitting equivalence `Φ_z : T_z(TM) ≃L[ℝ] T_{π(z)} M × T_{π(z)} M`
sending `ξ` to `(dπ_M(ξ), K_z(ξ))`. -/
def horizontalVerticalEquiv [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) :
    TangentSpace I.tangent z ≃L[ℝ] TangentSpace I z.proj × TangentSpace I z.proj where
  toFun ξ := (horizontalProj z ξ, connectionConnector cov z ξ)
  invFun p := horizontalLift cov z p.1 + verticalLift z p.2
  left_inv ξ := horizontalLift_add_verticalLift_eq cov z ξ
  right_inv p := by
    ext <;> simp
  map_add' ξ η := by ext <;> simp
  map_smul' c ξ := by ext <;> simp
  continuous_toFun := (horizontalProj z).continuous.prodMk (connectionConnector cov z).continuous
  continuous_invFun :=
    ((horizontalLift cov z).continuous.comp continuous_fst).add
      ((verticalLift z).continuous.comp continuous_snd)

@[simp]
theorem horizontalVerticalEquiv_apply [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    horizontalVerticalEquiv cov z ξ = (horizontalProj z ξ, connectionConnector cov z ξ) := by
  unfold horizontalVerticalEquiv; rfl

@[simp]
theorem horizontalVerticalEquiv_symm_apply [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) (p : TangentSpace I z.proj × TangentSpace I z.proj) :
    (horizontalVerticalEquiv cov z).symm p = horizontalLift cov z p.1 + verticalLift z p.2 := by
  unfold horizontalVerticalEquiv; rfl

/-- The connection connector applied to the velocity of a curve `γ(t) = (u(t), V(t))` in `TM`
equals the covariant derivative `D_t V(t₀)` along `u`. -/
theorem connectionConnector_curveVelocity_tangentCurve
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {u : ℝ → M} (V : ∀ t : ℝ, TangentSpace I (u t)) {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (u t) (V t)) t₀) :
    connectionConnector cov (TotalSpace.mk' E (u t₀) (V t₀))
        (TauCeti.Manifold.curveVelocity I.tangent
          (fun t ↦ TotalSpace.mk' E (u t) (V t)) t₀) =
      cov.alongCurve u V t₀ := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  let γ : ℝ → TangentBundle I M := fun t ↦ TotalSpace.mk' E (u t) (V t)
  let z : TangentBundle I M := γ t₀
  have hchart := (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp
    (mem_extChartAt_source z)
  have htc : (tangentCoordChange I.tangent z z z)
      (TauCeti.Manifold.curveVelocity I.tangent γ t₀) =
      TauCeti.Manifold.curveVelocity I.tangent γ t₀ :=
    tangentCoordChange_self (I := I.tangent) (mem_extChartAt_source z)
  change HasDerivAt (extChartAt I.tangent z ∘ γ)
    ((tangentCoordChange I.tangent z z z)
      (TauCeti.Manifold.curveVelocity I.tangent γ t₀)) t₀ at hchart
  rw [htc] at hchart
  have hcomp : extChartAt I.tangent z ∘ γ =ᶠ[𝓝 t₀]
      fun t ↦ (extChartAt I (u t₀) (u t),
        TauCeti.Manifold.sectionCoord ℝ (F := E) u V (u t₀) t) := by
    have hcont : ContinuousAt u t₀ := by
      have hproj : MDifferentiableAt I.tangent I (TotalSpace.proj : TangentBundle I M → M) z :=
        (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (n := 1)).mdifferentiableAt one_ne_zero
      exact (hproj.comp t₀ hγ).continuousAt
    filter_upwards [hcont.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (u t₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (u t₀)))] with t ht
    ext
    · dsimp only [γ, z, Function.comp_apply]
      rfl
    · dsimp only [γ, z, Function.comp_apply]
      rw [TauCeti.Manifold.sectionCoord_apply,
        (trivializationAt E (TangentSpace I) (u t₀)).continuousLinearMapAt_apply_of_mem
          (R := ℝ) ht]
      rfl
  have hchart' := hchart.congr_of_eventuallyEq hcomp.symm
  have h1 : deriv (extChartAt I (u t₀) ∘ u) t₀ =
      (tangentSpaceCastModel I.tangent z (TauCeti.Manifold.curveVelocity I.tangent γ t₀)).1 :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t₀ hchart').deriv
  have h2 : deriv (TauCeti.Manifold.sectionCoord ℝ (F := E) u V (u t₀)) t₀ =
      (tangentSpaceCastModel I.tangent z (TauCeti.Manifold.curveVelocity I.tangent γ t₀)).2 :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t₀ hchart').deriv
  rw [connectionConnector_apply, cov.alongCurve_apply, cov.alongCurveInChartWithin_apply,
    derivWithin_univ, derivWithin_univ, ← h1, ← h2]
  rw [TauCeti.Manifold.sectionCoord_apply]

end ConnectorAndSplitting

section CurveHorizontal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The horizontal projection of the velocity of a curve `γ(t) = (u(t), V(t))` in `TM` equals the
base curve velocity `u'(t₀)`. -/
theorem horizontalProj_curveVelocity_tangentCurve
    {u : ℝ → M} (V : ∀ t : ℝ, TangentSpace I (u t)) {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (u t) (V t)) t₀) :
    horizontalProj (TotalSpace.mk' E (u t₀) (V t₀))
        (TauCeti.Manifold.curveVelocity I.tangent
          (fun t ↦ TotalSpace.mk' E (u t) (V t)) t₀) =
      TauCeti.Manifold.curveVelocity I u t₀ := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  have hproj : MDifferentiableAt I.tangent I (TotalSpace.proj : TangentBundle I M → M)
      (TotalSpace.mk' E (u t₀) (V t₀)) :=
    (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (n := 1)).mdifferentiableAt one_ne_zero
  rw [horizontalProj_apply, TauCeti.Manifold.curveVelocity_apply,
    TauCeti.Manifold.curveVelocity_apply]
  exact DFunLike.congr_fun (mfderiv_comp t₀ hproj hγ).symm _

end CurveHorizontal

/-! ### 2. The Sasaki Riemannian metric on the tangent bundle -/

section SasakiMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The **Sasaki inner product** `g^S_z(ξ, η)` on `T_z(TM)` associated with a Riemannian metric `g`
on `M` and its Levi-Civita connection:
`g^S_z(ξ, η) = g_x(ξ^{hor}, η^{hor}) + g_x(ξ^{ver}, η^{ver})`. -/
def sasakiInner (z : TangentBundle I M) (ξ η : TangentSpace I.tangent z) : ℝ :=
  inner ℝ (horizontalProj z ξ) (horizontalProj z η) +
    inner ℝ (connectionConnector (leviCivitaConnection I M) z ξ)
      (connectionConnector (leviCivitaConnection I M) z η)

/-- Unfolding identity for `sasakiInner`. -/
theorem sasakiInner_def (z : TangentBundle I M) (ξ η : TangentSpace I.tangent z) :
    sasakiInner z ξ η =
      inner ℝ (horizontalProj z ξ) (horizontalProj z η) +
        inner ℝ (connectionConnector (leviCivitaConnection I M) z ξ)
          (connectionConnector (leviCivitaConnection I M) z η) := by
  unfold sasakiInner; rfl

/-- Symmetry of the Sasaki inner product. -/
theorem sasakiInner_symm (z : TangentBundle I M) (ξ η : TangentSpace I.tangent z) :
    sasakiInner z ξ η = sasakiInner z η ξ := by
  simp only [sasakiInner_def, real_inner_comm]

/-- Left additivity of the Sasaki inner product. -/
theorem sasakiInner_add_left (z : TangentBundle I M) (ξ₁ ξ₂ η : TangentSpace I.tangent z) :
    sasakiInner z (ξ₁ + ξ₂) η = sasakiInner z ξ₁ η + sasakiInner z ξ₂ η := by
  simp only [sasakiInner_def, map_add, inner_add_left]
  ring

/-- Right additivity of the Sasaki inner product. -/
theorem sasakiInner_add_right (z : TangentBundle I M) (ξ η₁ η₂ : TangentSpace I.tangent z) :
    sasakiInner z ξ (η₁ + η₂) = sasakiInner z ξ η₁ + sasakiInner z ξ η₂ := by
  simp only [sasakiInner_def, map_add, inner_add_right]
  ring

/-- Left scalar homogeneity of the Sasaki inner product. -/
theorem sasakiInner_smul_left (z : TangentBundle I M) (c : ℝ) (ξ η : TangentSpace I.tangent z) :
    sasakiInner z (c • ξ) η = c * sasakiInner z ξ η := by
  simp only [sasakiInner_def, map_smul, real_inner_smul_left]
  ring

/-- Right scalar homogeneity of the Sasaki inner product. -/
theorem sasakiInner_smul_right (z : TangentBundle I M) (c : ℝ) (ξ η : TangentSpace I.tangent z) :
    sasakiInner z ξ (c • η) = c * sasakiInner z ξ η := by
  simp only [sasakiInner_def, map_smul, real_inner_smul_right]
  ring

/-- Nonnegativity of `sasakiInner z ξ ξ`. -/
theorem sasakiInner_self_nonneg (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    0 ≤ sasakiInner z ξ ξ :=
  add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- Positive definiteness of `sasakiInner`: `sasakiInner z ξ ξ = 0 ↔ ξ = 0`. -/
theorem sasakiInner_self_eq_zero_iff [I.Boundaryless] (z : TangentBundle I M)
    (ξ : TangentSpace I.tangent z) :
    sasakiInner z ξ ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    set a := inner ℝ (horizontalProj z ξ) (horizontalProj z ξ)
    set b := inner ℝ (connectionConnector (leviCivitaConnection I M) z ξ)
      (connectionConnector (leviCivitaConnection I M) z ξ)
    have ha0 : 0 ≤ a := real_inner_self_nonneg
    have hb0 : 0 ≤ b := real_inner_self_nonneg
    rw [sasakiInner_def] at h
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    have hhor : horizontalProj z ξ = 0 := inner_self_eq_zero.mp ha
    have hver : connectionConnector (leviCivitaConnection I M) z ξ = 0 := inner_self_eq_zero.mp hb
    rw [← horizontalLift_add_verticalLift_eq (leviCivitaConnection I M) z ξ, hhor, hver,
      map_zero, map_zero, add_zero]
  · rintro rfl
    simp [sasakiInner_def]

/-- Horizontal and vertical lifts are orthogonal for the Sasaki metric. -/
@[simp]
theorem sasakiInner_horizontalLift_verticalLift [I.Boundaryless] (z : TangentBundle I M)
    (u w : TangentSpace I z.proj) :
    sasakiInner z (horizontalLift (leviCivitaConnection I M) z u) (verticalLift z w) = 0 := by
  simp [sasakiInner_def]

/-- Horizontal lifts preserve the base Riemannian inner product (submersion property). -/
@[simp]
theorem sasakiInner_horizontalLift [I.Boundaryless] (z : TangentBundle I M)
    (u₁ u₂ : TangentSpace I z.proj) :
    sasakiInner z (horizontalLift (leviCivitaConnection I M) z u₁)
      (horizontalLift (leviCivitaConnection I M) z u₂) = inner ℝ u₁ u₂ := by
  simp [sasakiInner_def]

/-- Vertical lifts preserve the base Riemannian inner product. -/
@[simp]
theorem sasakiInner_verticalLift [I.Boundaryless] (z : TangentBundle I M)
    (w₁ w₂ : TangentSpace I z.proj) :
    sasakiInner z (verticalLift z w₁) (verticalLift z w₂) = inner ℝ w₁ w₂ := by
  simp [sasakiInner_def]

/-- On a flat inner product space `F`, the Sasaki inner product coincides with the standard product
inner product on `F × F`. -/
theorem sasakiInner_vectorSpace {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (z : TangentBundle 𝓘(ℝ, F) F)
    (ξ η : TangentSpace 𝓘(ℝ, F).tangent z) :
    sasakiInner z ξ η =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F).tangent z ξ).1
          (tangentSpaceCastModel 𝓘(ℝ, F).tangent z η).1 +
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F).tangent z ξ).2
          (tangentSpaceCastModel 𝓘(ℝ, F).tangent z η).2 := by
  have hconn (ζ : TangentSpace 𝓘(ℝ, F).tangent z) :
      tangentSpaceCastModel 𝓘(ℝ, F) z.proj
        (connectionConnector (leviCivitaConnection 𝓘(ℝ, F) F) z ζ) =
      (tangentSpaceCastModel 𝓘(ℝ, F).tangent z ζ).2 := by
    rw [connectionConnector_apply, TauCeti.Manifold.christoffelMap_apply (Module.finBasis ℝ F)
      ((leviCivitaConnection 𝓘(ℝ, F) F).isCovariantDerivativeOn
        (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).baseSet))]
    have hform : TauCeti.Manifold.christoffelForm (Module.finBasis ℝ F)
        ((leviCivitaConnection 𝓘(ℝ, F) F).isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).baseSet))
        z.proj = 0 := by
      ext (v : F) (u : F)
      have hv : (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).symm z.proj v = v :=
        TangentBundle.trivializationAt_symm_apply_self (I := 𝓘(ℝ, F)) z.proj v
      conv_lhs => rw [← hv]
      rw [← TauCeti.Manifold.covariantDerivative_symm_eq_christoffelForm (Module.finBasis ℝ F)
        ((leviCivitaConnection 𝓘(ℝ, F) F).isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).baseSet))
        (FiberBundle.mem_baseSet_trivializationAt' z.proj)]
      change (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun y : F ↦ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).symm y v)
        z.proj u = 0
      apply (tangentSpaceCastModel 𝓘(ℝ, F) z.proj).injective
      have hu : u = (tangentSpaceCastModel 𝓘(ℝ, F) z.proj).symm
          (tangentSpaceCastModel 𝓘(ℝ, F) z.proj u) :=
        ((tangentSpaceCastModel 𝓘(ℝ, F) z.proj).symm_apply_apply u).symm
      have hfn : (fun y : F ↦ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj).symm y v) =
          fun _ : F ↦ (v : TangentSpace 𝓘(ℝ, F) z.proj) := by
        ext y
        have htriv : trivializationAt F (TangentSpace 𝓘(ℝ, F)) z.proj =
            trivializationAt F (TangentSpace 𝓘(ℝ, F)) y := rfl
        rw [htriv]
        exact TangentBundle.trivializationAt_symm_apply_self (I := 𝓘(ℝ, F)) y v
      rw [hu, TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space, hfn, fderiv_const_apply]
      · rfl
      · rw [hfn]; exact differentiableAt_const (v : TangentSpace 𝓘(ℝ, F) z.proj)
    rw [hform]
    have h0 (a b : TangentSpace 𝓘(ℝ, F) z.proj) :
        ((0 : TangentSpace 𝓘(ℝ, F) z.proj →L[ℝ]
          TangentSpace 𝓘(ℝ, F) z.proj →L[ℝ] TangentSpace 𝓘(ℝ, F) z.proj) a) b = 0 := rfl
    rw [h0, map_zero, add_zero, TauCeti.Manifold.symmL_trivializationAt_self]
    rfl
  rw [sasakiInner_def]
  have h1 : inner ℝ (horizontalProj z ξ) (horizontalProj z η) =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F).tangent z ξ).1
        (tangentSpaceCastModel 𝓘(ℝ, F).tangent z η).1 := by
    rw [← tangentSpaceCastModel_horizontalProj, ← tangentSpaceCastModel_horizontalProj]
    rfl
  have h2 : inner ℝ (connectionConnector (leviCivitaConnection 𝓘(ℝ, F) F) z ξ)
      (connectionConnector (leviCivitaConnection 𝓘(ℝ, F) F) z η) =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F).tangent z ξ).2
        (tangentSpaceCastModel 𝓘(ℝ, F).tangent z η).2 := by
    rw [← hconn ξ, ← hconn η]
    rfl
  rw [h1, h2]

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- In the fixed trivialization `e₀ = trivializationAt E (TangentSpace I) z₀.proj` centered at
`z₀`, the connection connector `connectionConnector cov z` reads for `z` near `z₀` as
`(δx, δv) ↦ δv + Γ_{e₀, z.proj}((e₀ z).2, δx)`. -/
theorem inTangentCoordinates_connectionConnector_eventuallyEq [I.Boundaryless]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (z₀ : TangentBundle I M) :
    inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov) z₀ =ᶠ[𝓝 z₀]
      fun z : TangentBundle I M ↦
        let e₀ := trivializationAt E (TangentSpace I) z₀.proj
        let Γ₀ := TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          (cov.isCovariantDerivativeOn (s := e₀.baseSet)) z.proj
        ContinuousLinearMap.snd ℝ E E +
          (Γ₀ (e₀ z).2).comp (ContinuousLinearMap.fst ℝ E E) := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  let e₀ := trivializationAt E (TangentSpace I) z₀.proj
  let eT₀ := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  have hz₀_chart : z₀ ∈ (chartAt (ModelProd H E) z₀).source := mem_chart_source _ z₀
  filter_upwards [(chartAt (ModelProd H E) z₀).open_source.mem_nhds hz₀_chart] with z hz
  have hz_base : z.proj ∈ e₀.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).1 hz
  have hzT_base : z ∈ eT₀.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hz
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨δx₀, δv₀⟩
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq, Function.comp_apply,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ContinuousLinearMap.coe_comp, add_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  rw [ite_eq_left hz_base]
  let ξ : TangentSpace I.tangent z := eT₀.symmL ℝ z (δx₀, δv₀)
  change (e₀ ⟨z.proj, connectionConnector cov z ξ⟩).2 =
    δv₀ + (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e₀.baseSet)) z.proj (e₀ z).2) δx₀
  let a₀ : E × E := extChartAt I.tangent z₀ z
  let c : ℝ → E × E := fun t ↦ a₀ + t • (δx₀, δv₀)
  let γ : ℝ → TangentBundle I M := fun t ↦ (extChartAt I.tangent z₀).symm (c t)
  have ha₀_target : a₀ ∈ (extChartAt I.tangent z₀).target :=
    (extChartAt I.tangent z₀).map_source (by rwa [extChartAt_source])
  have hc0 : c 0 = a₀ := by simp [c]
  have hc_cont : ContinuousAt c 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hc_ev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ (extChartAt I.tangent z₀).target :=
    hc_cont.preimage_mem_nhds ((isOpen_extChartAt_target z₀).mem_nhds
      (by rw [hc0]; exact ha₀_target))
  have hγ0 : γ 0 = z := by
    dsimp only [γ]
    rw [hc0]
    exact (extChartAt I.tangent z₀).left_inv (by rwa [extChartAt_source])
  have hγ_chart : ∀ᶠ t in 𝓝 (0 : ℝ), extChartAt I.tangent z₀ (γ t) = c t :=
    hc_ev.mono fun t ht ↦ (extChartAt I.tangent z₀).right_inv ht
  have hext_symm_cd1 : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 1
      (extChartAt I.tangent z₀).symm a₀ :=
    (contMDiffOn_extChartAt_symm (n := 1) z₀).contMDiffAt
      ((isOpen_extChartAt_target z₀).mem_nhds ha₀_target)
  have hext_symm_diff : MDifferentiableAt 𝓘(ℝ, E × E) I.tangent
      (extChartAt I.tangent z₀).symm a₀ :=
    hext_symm_cd1.mdifferentiableAt one_ne_zero
  have hγ_cd1 : ContMDiffAt 𝓘(ℝ) I.tangent 1 γ 0 := by
    have hsymm_cd1 : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 1 (extChartAt I.tangent z₀).symm (c 0) := by
      rw [hc0]; exact hext_symm_cd1
    have hc_cd1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E × E) 1 c 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    exact hsymm_cd1.comp 0 hc_cd1
  have hγ_diff : MDifferentiableAt 𝓘(ℝ) I.tangent γ 0 :=
    hγ_cd1.mdifferentiableAt one_ne_zero
  have hvel : TauCeti.Manifold.curveVelocity I.tangent γ 0 = ξ := by
    have hsymm_has : HasMFDerivAt 𝓘(ℝ, E × E) I.tangent (extChartAt I.tangent z₀).symm (c 0)
        (eT₀.symmL ℝ z) := by
      have hm := hext_symm_diff.hasMFDerivAt
      have hsymm_eq : mfderiv 𝓘(ℝ, E × E) I.tangent (extChartAt I.tangent z₀).symm a₀ =
          eT₀.symmL ℝ z := by
        have h1 := (TangentBundle.symmL_trivializationAt (I := I.tangent) hz).symm
        rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
        exact h1
      rw [hsymm_eq, ← hc0] at hm
      exact hm
    have hc_has : HasDerivAt c (δx₀, δv₀) 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (δx₀, δv₀)).const_add a₀
    have hcomp := hsymm_has.comp 0 hc_has.hasFDerivAt.hasMFDerivAt
    have hγ_comp : γ = (extChartAt I.tangent z₀).symm ∘ c := rfl
    rw [TauCeti.Manifold.curveVelocity_apply]
    change mfderiv 𝓘(ℝ) I.tangent γ 0 1 = ξ
    rw [hγ_comp, hcomp.mfderiv]
    change eT₀.symmL ℝ z ((1 : ℝ) • (δx₀, δv₀)) = ξ
    rw [one_smul]
  have hγ_mk : (fun t ↦ TotalSpace.mk' E (γ t).proj (γ t).snd) = γ := by
    ext t <;> rfl
  have hconn := connectionConnector_curveVelocity_tangentCurve cov (fun t ↦ (γ t).snd) hγ_diff
  rw [hγ_mk, hvel, hγ0] at hconn
  have hγ_proj_diff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun t ↦ (γ t).proj) univ 0 :=
    ((Bundle.contMDiff_proj (TangentSpace I : M → Type _) (n := 1)).mdifferentiableAt
      one_ne_zero |>.comp 0 hγ_diff).mdifferentiableWithinAt
  have hsec_diff : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd)
        (γ 0).proj) univ 0 :=
    TauCeti.Manifold.differentiableWithinAt_sectionCoord (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd)
      (by rw [hγ_mk]; exact hγ_diff.mdifferentiableWithinAt)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0).proj)
  have hread := _root_.CovariantDerivative.symmL_alongCurveInChartWithin
    cov (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd)
    (by rw [hγ0]; exact hz_base)
    hγ_proj_diff hsec_diff
  change e₀.symmL ℝ (γ 0).proj
      (cov.alongCurveInChartWithin (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd) univ z₀.proj 0) =
    cov.alongCurveWithin (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd) univ 0 at hread
  have hγ0_proj : (γ 0).proj = z.proj := congrArg TotalSpace.proj hγ0
  have he₀_mk : ∀ v : TangentSpace I z.proj,
      (e₀ ⟨z.proj, v⟩).2 = e₀.continuousLinearMapAt ℝ z.proj v := fun v ↦
    (e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hz_base v).symm
  have hclm_eq :
      e₀.continuousLinearMapAt ℝ z.proj ((connectionConnector cov ⟨z.proj, z.snd⟩) ξ) =
        e₀.continuousLinearMapAt ℝ (γ 0).proj
          (cov.alongCurve (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd) 0) := by
    generalize hy : (γ 0).proj = y at hγ0_proj hconn ⊢
    cases hγ0_proj
    exact congrArg (e₀.continuousLinearMapAt ℝ z.proj) hconn
  rw [he₀_mk, hclm_eq, ← CovariantDerivative.alongCurveWithin_univ]
  rw [← hread, e₀.continuousLinearMapAt_symmL (R := ℝ) (by rw [hγ0]; exact hz_base),
    cov.alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ]
  have hγ_base_ev : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), (γ t).proj ∈ e₀.baseSet :=
    (hγ_proj_diff.continuousWithinAt.continuousAt Filter.univ_mem).preimage_mem_nhds
      (e₀.open_baseSet.mem_nhds (by rw [hγ0]; exact hz_base))
  have hsec_ev : TauCeti.Manifold.sectionCoord ℝ (F := E) (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd)
      z₀.proj =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (e₀ z).2 + t • δv₀ :=
    (hγ_chart.and hγ_base_ev).mono fun t ⟨ht, htb⟩ ↦ by
      rw [TauCeti.Manifold.sectionCoord_apply,
        e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) htb]
      exact congrArg Prod.snd ht
  have hbase_ev : (extChartAt I z₀.proj ∘ fun t ↦ (γ t).proj) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ extChartAt I z₀.proj z.proj + t • δx₀ :=
    hγ_chart.mono fun t ht ↦ congrArg Prod.fst ht
  have hsec_deriv : deriv (TauCeti.Manifold.sectionCoord ℝ (F := E)
      (fun t ↦ (γ t).proj) (fun t ↦ (γ t).snd) z₀.proj) 0 = δv₀ := by
    rw [hsec_ev.deriv_eq]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const δv₀).const_add (e₀ z).2).deriv
  have hbase_deriv : deriv (extChartAt I z₀.proj ∘ fun t ↦ (γ t).proj) 0 = δx₀ := by
    rw [hbase_ev.deriv_eq]
    simpa using
      (((hasDerivAt_id (0 : ℝ)).smul_const δx₀).const_add (extChartAt I z₀.proj z.proj)).deriv
  rw [hsec_deriv, hbase_deriv, TauCeti.Manifold.sectionCoord_apply,
    e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) (by rw [hγ0]; exact hz_base)]
  have hγ0_snd : (e₀ ⟨(γ 0).proj, (γ 0).snd⟩).2 = (e₀ z).2 := by
    rw [show (⟨(γ 0).proj, (γ 0).snd⟩ : TangentBundle I M) = γ 0 from rfl, hγ0]
  rw [hγ0_snd, hγ0_proj]

end SasakiMetric

section SasakiBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [I.Boundaryless]

omit [I.Boundaryless] in
private theorem sasakiMetricBilinear_apply
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (z : TangentBundle I M) (ξ η : TangentSpace I.tangent z) :
    let eT : TangentSpace I.tangent z ≃L[ℝ] E × E :=
      (trivializationAt (E × E) (TangentSpace I.tangent) z).continuousLinearEquivAt ℝ z
        (FiberBundle.mem_baseSet_trivializationAt' z)
    let B0 : TangentSpace I z.proj →L[ℝ] TangentSpace I z.proj →L[ℝ] ℝ := innerSL ℝ
    let L1 : (E × E) →L[ℝ] TangentSpace I z.proj :=
      (horizontalProj z).comp eT.symm.toContinuousLinearMap
    let L2 : (E × E) →L[ℝ] TangentSpace I z.proj :=
      (connectionConnector (leviCivitaConnection I M) z).comp eT.symm.toContinuousLinearMap
    let B_E : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
      B0.bilinearComp L1 L1 + B0.bilinearComp L2 L2
    (((ContinuousLinearMap.precomp ℝ eT.toContinuousLinearMap).comp
      (B_E.flip.comp eT.toContinuousLinearMap)) ξ) η =
      sasakiInner (I := I) z ξ η := by
  dsimp only
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, add_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply ℝ, innerSL_apply_apply ℝ]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    sasakiInner_def, real_inner_comm]

/-- The **Sasaki Riemannian metric** `g^S` on `TM` as a bundled `C^n` Riemannian metric,
constructed from a `C^{n+1}` Riemannian metric on a `C^{n+2}` manifold. -/
def sasakiRiemannianMetric
    (n : ℕ∞ω) [IsManifold I (n + 2) M]
    [IsContMDiffRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)] :
    ContMDiffRiemannianMetric I.tangent n (E × E)
      (TangentSpace I.tangent : TangentBundle I M → Type _) where
  inner z :=
    let _ : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    let eT : TangentSpace I.tangent z ≃L[ℝ] E × E :=
      (trivializationAt (E × E) (TangentSpace I.tangent) z).continuousLinearEquivAt ℝ z
        (FiberBundle.mem_baseSet_trivializationAt' z)
    let B0 : TangentSpace I z.proj →L[ℝ] TangentSpace I z.proj →L[ℝ] ℝ := innerSL ℝ
    let L1 : (E × E) →L[ℝ] TangentSpace I z.proj :=
      (horizontalProj z).comp eT.symm.toContinuousLinearMap
    let L2 : (E × E) →L[ℝ] TangentSpace I z.proj :=
      (connectionConnector (leviCivitaConnection I M) z).comp eT.symm.toContinuousLinearMap
    let B_E : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
      B0.bilinearComp L1 L1 + B0.bilinearComp L2 L2
    (ContinuousLinearMap.precomp ℝ eT.toContinuousLinearMap).comp
      (B_E.flip.comp eT.toContinuousLinearMap)
  symm z ξ η := by
    have : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    rw [sasakiMetricBilinear_apply, sasakiMetricBilinear_apply]
    exact sasakiInner_symm (I := I) z ξ η
  pos z ξ hξ := by
    have : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    rw [sasakiMetricBilinear_apply]
    have hnonneg : 0 ≤ sasakiInner (I := I) z ξ ξ :=
      sasakiInner_self_nonneg (I := I) z ξ
    have hne : sasakiInner (I := I) z ξ ξ ≠ 0 :=
      mt (sasakiInner_self_eq_zero_iff (I := I) z ξ).mp hξ
    exact lt_of_le_of_ne hnonneg hne.symm
  isVonNBounded z := by
    have : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    let eT : TangentSpace I.tangent z ≃L[ℝ] E × E :=
      (trivializationAt (E × E) (TangentSpace I.tangent) z).continuousLinearEquivAt ℝ z
        (FiberBundle.mem_baseSet_trivializationAt' z)
    let Φ := horizontalVerticalEquiv (leviCivitaConnection I M) z
    let Ψ : (TangentSpace I z.proj × TangentSpace I z.proj) →L[ℝ] (E × E) :=
      eT.toContinuousLinearMap.comp Φ.symm.toContinuousLinearMap
    have hB1 : Bornology.IsBounded
        {u : TangentSpace I z.proj | inner ℝ u u < 1} :=
      (NormedSpace.isVonNBounded_iff ℝ).mp (RiemannianBundle.g.isVonNBounded z.proj)
    have hBprod : Bornology.IsBounded
        ({u : TangentSpace I z.proj | inner ℝ u u < 1} ×ˢ
          {w : TangentSpace I z.proj | inner ℝ w w < 1}) :=
      hB1.prod hB1
    have hB_img : Bornology.IsBounded
        (eT '' {v : TangentSpace I.tangent z | sasakiInner (I := I) z v v < 1}) := by
      refine (Ψ.lipschitzWith.isBounded_image hBprod).subset ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv' : sasakiInner (I := I) z v v < 1 := hv
      rw [sasakiInner_def] at hv'
      have hhor_nonneg : 0 ≤ inner ℝ (horizontalProj z v) (horizontalProj z v) :=
        real_inner_self_nonneg
      have hver_nonneg : 0 ≤ inner ℝ (connectionConnector (leviCivitaConnection I M) z v)
          (connectionConnector (leviCivitaConnection I M) z v) :=
        real_inner_self_nonneg
      refine ⟨(horizontalProj z v, connectionConnector (leviCivitaConnection I M) z v),
        ⟨by change inner ℝ (horizontalProj z v) (horizontalProj z v) < 1; linarith,
         by change inner ℝ (connectionConnector (leviCivitaConnection I M) z v)
              (connectionConnector (leviCivitaConnection I M) z v) < 1; linarith⟩, ?_⟩
      change eT (Φ.symm (Φ v)) = eT v
      rw [Φ.symm_apply_apply]
    have hvn_e : Bornology.IsVonNBounded ℝ
        (eT '' {v : TangentSpace I.tangent z | sasakiInner (I := I) z v v < 1}) :=
      (NormedSpace.isVonNBounded_iff ℝ).mpr hB_img
    have hvn_pre : Bornology.IsVonNBounded ℝ
        {v : TangentSpace I.tangent z | sasakiInner (I := I) z v v < 1} := by
      rw [← eT.symm_image_image {v : TangentSpace I.tangent z | sasakiInner (I := I) z v v < 1}]
      exact hvn_e.image eT.symm.toContinuousLinearMap
    convert hvn_pre using 2
    ext v
    exact Iff.of_eq (congrArg (· < 1) (sasakiMetricBilinear_apply z v v))
  contMDiff z₀ := by
    have : IsManifold I (1 + 1) M := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
    have : IsManifold I (n + 1) M := IsManifold.of_le (add_le_add_right one_le_two n)
    have : IsManifold I (n + 1 + 1) M :=
      IsManifold.of_le (by rw [add_assoc, one_add_one_eq_two])
    have : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    have : IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_self_add : n ≤ n + 1)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle (n := 1)
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle (n := n)
    have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle (n := n + 1)
    have : ContMDiffVectorBundle n (E × E)
        (TangentSpace I.tangent : TangentBundle I M → Type _) I.tangent :=
      TangentBundle.contMDiffVectorBundle (n := n)
    obtain ⟨gM, hgM, hgM_inner⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := n) (F := E)
        (E := (TangentSpace I : M → Type _))
    have hproj_cd : ContMDiff I.tangent I (n + 1)
        (TotalSpace.proj : TangentBundle I M → M) :=
      Bundle.contMDiff_proj (TangentSpace I : M → Type _)
    have hb_along : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
        (fun z : TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          z.proj (gM z.proj)) z₀ :=
      (hgM z₀.proj).comp z₀ ((hproj_cd z₀).of_le le_self_add)
    have hhor_L : ContMDiffAt I.tangent 𝓘(ℝ, (E × E) →L[ℝ] E) n
        (inTangentCoordinates I.tangent I id TotalSpace.proj horizontalProj z₀) z₀ :=
      ((hproj_cd z₀).mfderiv_const le_rfl)
    have hhor_sec := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
      hb_along hhor_L
    have hver_L : ContMDiffAt I.tangent 𝓘(ℝ, (E × E) →L[ℝ] E) n
        (inTangentCoordinates I.tangent I id TotalSpace.proj
          (connectionConnector (leviCivitaConnection I M)) z₀) z₀ := by
      let e₀ := trivializationAt E (TangentSpace I) z₀.proj
      have : ContMDiffCovariantDerivativeOn E n (leviCivitaConnection I M).toFun e₀.baseSet :=
        _root_.CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
          (I := I) (M := M) e₀.open_baseSet (m := n + 2) (k := n + 1) le_rfl le_rfl
      have hΓ_on : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
          (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₀.baseSet))) e₀.baseSet :=
        TauCeti.Manifold.contMDiffOn_christoffelMap (Module.finBasis ℝ E) _
      have hΓ_at : ContMDiffAt I.tangent 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
          (fun z : TangentBundle I M ↦ TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₀.baseSet)) z.proj) z₀ :=
        (hΓ_on.contMDiffAt (e₀.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' z₀.proj))).comp z₀
          ((hproj_cd z₀).of_le le_self_add)
      have hv_at : ContMDiffAt I.tangent 𝓘(ℝ, E) n (fun z : TangentBundle I M ↦ (e₀ z).2) z₀ :=
        contMDiffAt_snd.comp z₀ (e₀.contMDiffOn.contMDiffAt
          (e₀.open_source.mem_nhds (e₀.mem_source.mpr
            (FiberBundle.mem_baseSet_trivializationAt' z₀.proj))))
      have hΓv_at : ContMDiffAt I.tangent 𝓘(ℝ, E →L[ℝ] E) n
          (fun z : TangentBundle I M ↦ TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₀.baseSet)) z.proj
            (e₀ z).2) z₀ :=
        hΓ_at.clm_apply hv_at
      let postFst : (E →L[ℝ] E) →L[ℝ] ((E × E) →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × E) E E).flip (ContinuousLinearMap.fst ℝ E E)
      have hterm_at : ContMDiffAt I.tangent 𝓘(ℝ, (E × E) →L[ℝ] E) n
          (fun z : TangentBundle I M ↦
            ContinuousLinearMap.snd ℝ E E +
              (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
                ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₀.baseSet)) z.proj
                (e₀ z).2).comp (ContinuousLinearMap.fst ℝ E E)) z₀ :=
        contMDiffAt_const.add (postFst.contMDiff.contMDiffAt.comp z₀ hΓv_at)
      exact hterm_at.congr_of_eventuallyEq
        (inTangentCoordinates_connectionConnector_eventuallyEq (leviCivitaConnection I M) z₀)
    have hver_sec := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
      hb_along hver_L
    have hsum_sec := hhor_sec.add_section hver_sec
    refine hsum_sec.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only
    ext ξ η
    rw [sasakiMetricBilinear_apply, sasakiInner_def]
    simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, hgM_inner]

/-- Evaluation formula for `sasakiRiemannianMetric`: its inner product on `T_z(TM)` is
`sasakiInner z`. -/
@[simp]
theorem sasakiRiemannianMetric_inner
    (n : ℕ∞ω) [IsManifold I (n + 2) M]
    [IsContMDiffRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]
    (z : TangentBundle I M) (ξ η : TangentSpace I.tangent z) :
    let _ : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
        (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
    ((sasakiRiemannianMetric (I := I) (M := M) (n := n)).inner z) ξ η =
      sasakiInner (I := I) z ξ η := by
  have : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (IB := I) (B := M) (E := (TangentSpace I : M → Type _))
      (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
  exact sasakiMetricBilinear_apply z ξ η

/-- The `RiemannianBundle` structure on `TangentBundle I M` induced by `sasakiRiemannianMetric`. -/
@[instance_reducible]
def sasakiRiemannianBundle
    (n : ℕ∞ω) [IsManifold I (n + 2) M]
    [IsContMDiffRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)] :
    RiemannianBundle (TangentSpace I.tangent : TangentBundle I M → Type _) :=
  ⟨(sasakiRiemannianMetric n).toRiemannianMetric⟩

end SasakiBundle

/-! ### 3. Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Flat witness: on `ℝ²`, the Sasaki metric evaluates on mixed horizontal-vertical vectors to the
sum of horizontal and vertical inner products. -/
theorem sasakiInner_euclideanTwo_witness (x v : EuclideanSpace ℝ (Fin 2))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    let z : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x v
    sasakiInner z
      (horizontalLift (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _) z u +
        verticalLift z w)
      (horizontalLift (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _) z u +
        verticalLift z w) =
      inner ℝ u u + inner ℝ w w := by
  intro z
  rw [sasakiInner_add_left, sasakiInner_add_right, sasakiInner_add_right,
    sasakiInner_horizontalLift, sasakiInner_horizontalLift_verticalLift,
    sasakiInner_symm z (verticalLift z w), sasakiInner_horizontalLift_verticalLift,
    sasakiInner_verticalLift]
  ring

/-- Curved witness: on the round unit `2`-sphere `S²`, horizontal and vertical lifts of tangent
vectors have orthogonal sum norm squared `‖u‖² + ‖w‖²`. -/
theorem sasakiInner_sphereTwo_witness
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v u w : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let z : TangentBundle (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x v
    sasakiInner z
      (horizontalLift (leviCivitaConnection (𝓡 2) _) z u + verticalLift z w)
      (horizontalLift (leviCivitaConnection (𝓡 2) _) z u + verticalLift z w) =
      ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  intro _ z
  rw [sasakiInner_add_left, sasakiInner_add_right, sasakiInner_add_right,
    sasakiInner_horizontalLift, sasakiInner_horizontalLift_verticalLift,
    sasakiInner_symm z (verticalLift z w), sasakiInner_horizontalLift_verticalLift,
    sasakiInner_verticalLift, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

end ConcreteWitnesses

end RiemannianGeometry
