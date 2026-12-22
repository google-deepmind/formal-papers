module

public import PaperLib.Topology.GeometricManifolds.HopfManifold
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.FiniteVolume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualFibering
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualHaken

import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.UniversalCover
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.MappingTorus.Basic
import TauCeti.Topology.MappingTorus.Refl

/-!
# Circle-Fibering Witnesses, Hyperbolic Model Transport, and Virtual-Haken Obstructions

Results proved under standard Lean axioms for virtual circle fibering (`TauCeti.IsVirtuallyFibered`)
and virtual Haken-ness (`TauCeti.IsVirtuallyHaken`) of 3-manifolds:

1. A model-transport bridge showing that every compact Hausdorff space carrying a hyperbolic
   geometric structure (`HasGeometricStructure M .hyperbolic`) is homeomorphic to a closed
   `ℝ³`-modelled smooth hyperbolic metric manifold.
2. Circle-fibering and virtual-fibering constructions via mapping tori (`F × UnitAddCircle`,
   `F × Circle`, the 3-torus `(Circle × Circle) × Circle`, `S² × S¹`, and Hopf manifolds
   `HopfManifold ℝ^(d+2) λ`).
3. Topological obstructions refuting finite covers with mapping-torus presentations and virtual
   Haken-ness for compact spaces covered by a compact simply connected locally path-connected space
   (including `S³` and every 3-dimensional lens space `L(m; ℓ₀, ℓ₁)`), spaces with finite
   fundamental group, `ℝ³`, and `Bool × T³`.

## Main declarations

- `TauCeti.exists_closed_isHyperbolic_modelEuclidean_of_hasGeometricStructure`: model-transport
  bridge under standard Lean axioms from `HasGeometricStructure M .hyperbolic` to a closed
  `ℝ³`-modelled hyperbolic metric manifold.
- `TauCeti.fibersOverCircle_prod_unitAddCircle`,
  `TauCeti.isVirtuallyFibered_prod_unitAddCircle`,
  `TauCeti.isVirtuallyFibered_prod_circle`, `TauCeti.isVirtuallyFibered_torus_three`,
  `TauCeti.isVirtuallyFibered_sphereTwo_prod_circle`, `TauCeti.isVirtuallyFibered_hopfManifold`:
  circle-fibering base-case witnesses under standard Lean axioms.
- `TauCeti.not_exists_finiteCover_mappingTorus_of_isCoveringMap_compact_simplyConnected`,
  `TauCeti.not_exists_finiteCover_mappingTorus_of_compact_simplyConnected`,
  `TauCeti.not_isVirtuallyHaken_of_finite_fundamentalGroup`,
  `TauCeti.not_isVirtuallyHaken_of_simplyConnected`,
  `TauCeti.not_exists_finiteCover_mappingTorus_sphere_three`,
  `TauCeti.not_isVirtuallyHaken_sphere_three`,
  `TauCeti.not_isVirtuallyHaken_lensSpace_three`,
  `TauCeti.not_exists_finiteCover_mappingTorus_lensSpace_three`,
  `TauCeti.not_isVirtuallyHaken_euclideanSpace_three`,
  `TauCeti.not_isVirtuallyFibered_bool_prod_torus_three`: topological obstructions under standard
  Lean axioms.
-/

public section

open Bundle Manifold Metric Set Topology
open scoped ContDiff Manifold

universe u v

namespace TauCeti

/-! ### 1. Geometric-Structure Model-Transport Bridge -/

section ModelTransportBridge

private def EuclideanTransportCopy (M : Type u) : Type u := M

/-- Under standard Lean axioms, model-transport bridge: every compact Hausdorff space carrying a
hyperbolic geometric
structure (`HasGeometricStructure M .hyperbolic`) is homeomorphic to a closed smooth
`ℝ³`-modelled metric manifold carrying a complete Riemannian metric of constant curvature `-1`
for `𝓡 3`. -/
theorem exists_closed_isHyperbolic_modelEuclidean_of_hasGeometricStructure
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (h : HasGeometricStructure M .hyperbolic) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (_ : CompactSpace M') (_ : ConnectedSpace M'),
      Nonempty (M ≃ₜ M') ∧ IsHyperbolic (I := 𝓡 3) (M := M') := by
  have hConn : ConnectedSpace M := by
    obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
    exact hp.surjective.connectedSpace hp.continuous
  obtain ⟨cHyp, mHyp, hHyp⟩ := h.exists_isHyperbolic
  obtain ⟨g⟩ := isHyperbolic_iff.mp hHyp
  -- Identify the upper-half-space model vector space with `EuclideanSpace ℝ (Fin 3)`.
  let L : ModelGeometry.hyperbolic.ChartSpace ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ ModelGeometry.hyperbolic.ModelSpace = _
      rw [ModelGeometry.finrank_modelSpace, finrank_euclideanSpace_fin])
  let Φ : ModelGeometry.hyperbolic.ChartSpace ≃ₘ^∞⟮ModelGeometry.hyperbolic.model, 𝓡 3⟯
      EuclideanSpace ℝ (Fin 3) := L.toDiffeomorph
  -- Equip `M' = EuclideanTransportCopy M` with the same topology and the transported `ℝ³`-atlas.
  let _ : TopologicalSpace (EuclideanTransportCopy M) :=
    inferInstanceAs (TopologicalSpace M)
  let eCopy : M ≃ₜ EuclideanTransportCopy M := Homeomorph.refl M
  have hCompCopy : CompactSpace (EuclideanTransportCopy M) :=
    inferInstanceAs (CompactSpace M)
  have _ : T2Space (EuclideanTransportCopy M) := inferInstanceAs (T2Space M)
  have hConnCopy : ConnectedSpace (EuclideanTransportCopy M) :=
    inferInstanceAs (ConnectedSpace M)
  let cCopy : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (EuclideanTransportCopy M) :=
    let _ : ChartedSpace ModelGeometry.hyperbolic.ChartSpace (EuclideanTransportCopy M) := cHyp
    Φ.toHomeomorph.chartedSpaceComp (EuclideanTransportCopy M)
  have mCopy : IsManifold (𝓡 3) ∞ (EuclideanTransportCopy M) :=
    let _ : ChartedSpace ModelGeometry.hyperbolic.ChartSpace (EuclideanTransportCopy M) := cHyp
    let _ : IsManifold ModelGeometry.hyperbolic.model ∞ (EuclideanTransportCopy M) := mHyp
    Φ.isManifold_chartedSpaceComp (EuclideanTransportCopy M)
  -- The identity `M' → M` is a smooth diffeomorphism between the `𝓡 3` and `ℍ³` atlases.
  let Ψ : EuclideanTransportCopy M ≃ₘ^∞⟮𝓡 3, ModelGeometry.hyperbolic.model⟯ M :=
    let _ : ChartedSpace ModelGeometry.hyperbolic.ChartSpace (EuclideanTransportCopy M) := cHyp
    Φ.chartedSpaceCompDiffeomorph (EuclideanTransportCopy M)
  have hΨ_smooth : ContMDiff (𝓡 3) ModelGeometry.hyperbolic.model (∞ + 1) Ψ := by
    simpa using Ψ.contMDiff
  have hΨ_inv : ∀ x, (mfderiv (𝓡 3) ModelGeometry.hyperbolic.model Ψ x).IsInvertible := fun _ ↦
    Ψ.isInvertible_mfderiv (by simp)
  -- Pull back the hyperbolic metric along `Ψ` and transfer constant curvature `-1`.
  let g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanTransportCopy M ↦ TangentSpace (𝓡 3) x) :=
    g.metric.pullback Ψ hΨ_smooth fun x ↦ (hΨ_inv x).injective
  have hg'_curv : g'.IsConstantCurvatureTensor (-1) := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    let _ : RiemannianBundle (fun z : EuclideanTransportCopy M ↦ TangentSpace (𝓡 3) z) :=
      ⟨g'.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace ModelGeometry.hyperbolic.model y) :=
      ⟨g.metric.toRiemannianMetric⟩
    have hiso : IsLocalRiemannianIsometry (𝓡 3) ModelGeometry.hyperbolic.model Ψ :=
      g.metric.isLocalRiemannianIsometry_pullback_of_isInvertible hΨ_smooth hΨ_inv
    apply (hΨ_inv x).injective
    rw [hiso.mfderiv_curvatureTensor x w u v, g.curvatureTensor_eq (Ψ x)]
    simp only [map_smul, map_sub, hiso.inner_mfderiv]
  let _ : RiemannianBundle (fun z : EuclideanTransportCopy M ↦ TangentSpace (𝓡 3) z) :=
    ⟨g'.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun z : EuclideanTransportCopy M ↦ TangentSpace (𝓡 3) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3))
      (V := fun z : EuclideanTransportCopy M ↦ TangentSpace (𝓡 3) z)
  let mMetric : MetricSpace (EuclideanTransportCopy M) :=
    MetricSpace.ofRiemannianMetric (𝓡 3) (EuclideanTransportCopy M)
  exact ⟨EuclideanTransportCopy M, mMetric, cCopy, mCopy, hCompCopy, hConnCopy, ⟨eCopy⟩,
    isHyperbolic_iff.mpr ⟨HyperbolicMetric.ofCompactSpace hg'_curv⟩⟩

end ModelTransportBridge

/-! ### 2. Base-Case Circle-Fibering Witnesses -/

section BaseCaseWitnesses

variable {F : Type u} [TopologicalSpace F]

/-- For every nonempty topological space `F`, the product `F × UnitAddCircle` fibers over the
circle as the mapping torus of `Homeomorph.refl F`. -/
theorem fibersOverCircle_prod_unitAddCircle [Nonempty F] :
    FibersOverCircle (F × UnitAddCircle) :=
  (MappingTorus.reflHomeomorph (F := F)).symm.fibersOverCircle
    (fibersOverCircle_mappingTorus (Homeomorph.refl F))

/-- For every connected topological space `F`, the product `F × UnitAddCircle` is virtually
fibered. -/
theorem isVirtuallyFibered_prod_unitAddCircle [ConnectedSpace F] :
    IsVirtuallyFibered (F × UnitAddCircle) :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (fibersOverCircle_prod_unitAddCircle (F := F)).isVirtuallyFibered

/-- For every connected topological space `F`, the product `F × Circle` is virtually fibered. -/
theorem isVirtuallyFibered_prod_circle [ConnectedSpace F] :
    IsVirtuallyFibered (F × Circle) :=
  (((Homeomorph.refl F).prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm).fibersOverCircle
    (fibersOverCircle_prod_unitAddCircle (F := F))).isVirtuallyFibered

/-- Under standard Lean axioms, witness: the 3-torus `(Circle × Circle) × Circle` is virtually
fibered. -/
theorem isVirtuallyFibered_torus_three :
    IsVirtuallyFibered ((Circle × Circle) × Circle) :=
  isVirtuallyFibered_prod_circle (F := Circle × Circle)

/-- Under standard Lean axioms, witness: the product `S² × S¹` is virtually fibered. -/
theorem isVirtuallyFibered_sphereTwo_prod_circle :
    IsVirtuallyFibered (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact isVirtuallyFibered_prod_circle

/-- Under standard Lean axioms, witness: every Hopf manifold `HopfManifold ℝ^(d+2) λ` (`λ > 1`, `d
: ℕ`) is
virtually fibered. -/
theorem isVirtuallyFibered_hopfManifold (d : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    IsVirtuallyFibered (HopfManifold (EuclideanSpace ℝ (Fin (d + 2))) lam hlam) := by
  have _ : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < d + 2)) 0 zero_le_one)
  exact ((hopfProdAddCircleHomeomorph (EuclideanSpace ℝ (Fin (d + 2))) hlam).isVirtuallyFibered_iff
    ).mpr (isVirtuallyFibered_prod_unitAddCircle
      (F := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))

end BaseCaseWitnesses

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **General compact universal-cover obstruction to virtual mapping-torus fibering (in Lean with
standard axioms).**
No topological space `M` covered by a compact, simply connected, locally path-connected space `E`
admits a connected finite cover `N → M` with a `MappingTorusPresentation N`: any such cover lifts
`E → M` to a covering surjection `E → N`, pulling back the mapping-torus circle projection to a
continuous real-valued lift whose values along a lifted fiber-transverse line grow linearly without
bound, contradicting compactness of `E`. -/
theorem not_exists_finiteCover_mappingTorus_of_isCoveringMap_compact_simplyConnected
    {E : Type v} {M : Type u} [TopologicalSpace E] [CompactSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace M]
    {q : E → M} (hq : IsCoveringMap q) :
    ¬ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ConnectedSpace N) (p : N → M),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) := by
  rintro ⟨N, tN, hNconn, p, hp, ⟨P⟩⟩
  have _ : ConnectedSpace M := hp.surjective.connectedSpace hp.isCoveringMap.continuous
  let _ : TopologicalSpace P.Fiber := P.fiberTopology
  have _ : Nonempty P.Fiber := P.nonemptyFiber
  let φ : P.Fiber ≃ₜ P.Fiber := P.monodromy
  let e : N ≃ₜ MappingTorus φ := P.equivalence
  -- Local path-connectedness descends from `E` to `M` and lifts back along `p` to `N`.
  have hq_surj : Function.Surjective q := hq.surjective
  have _ : LocallyPathConnectedSpace M :=
    (hq.isOpenMap.isQuotientMap hq.continuous hq_surj).locallyPathConnectedSpace
  have _ : LocallyPathConnectedSpace N :=
    hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  -- Lift `q : E → M` through `p : N → M` to a covering surjection `qLift : E → N`.
  let e₀ : E := Classical.arbitrary E
  obtain ⟨y₀, hy₀⟩ := hp.surjective (q e₀)
  obtain ⟨qLift, ⟨_, hqLift_comp⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ e₀ y₀ hy₀
  have hqLift_cov : IsCoveringMap qLift :=
    hq.of_comp_eq hp.isCoveringMap qLift.continuous hqLift_comp
  have hqLift_surj : Function.Surjective qLift := hqLift_cov.surjective
  -- Lift the circle projection `proj ∘ e ∘ qLift : E → UnitAddCircle` to `f : E → ℝ`.
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hcoe : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let g : C(E, UnitAddCircle) :=
    ⟨MappingTorus.proj φ ∘ e ∘ qLift,
      (MappingTorus.continuous_proj φ).comp (e.continuous.comp qLift.continuous)⟩
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (g e₀)
  obtain ⟨f, ⟨_, hf_comp⟩, -⟩ := hcoe.existsUnique_continuousMap_lifts g e₀ r₀ hr₀
  -- Lift the transverse line `t ↦ e⁻¹(mk φ x₀ t)` along `qLift : E → N` to a curve `γ : ℝ → E`.
  let x₀ : P.Fiber := Classical.arbitrary P.Fiber
  let α : C(ℝ, N) :=
    ⟨fun t ↦ e.symm (MappingTorus.mk φ x₀ t),
      e.symm.continuous.comp ((MappingTorus.continuous_mk φ).comp
        (continuous_const.prodMk continuous_id))⟩
  obtain ⟨z₀, hz₀⟩ := hqLift_surj (α 0)
  obtain ⟨γ, ⟨_, hγ_comp⟩, -⟩ := hqLift_cov.existsUnique_continuousMap_lifts α 0 z₀ hz₀
  -- Both `f ∘ γ` and `t ↦ t + f (γ 0)` lift `t ↦ (t : UnitAddCircle)` from `ℝ` with the same
  -- value at `0`, so they coincide by unique lifting.
  let c : ℝ := f (γ 0)
  let h₁ : C(ℝ, ℝ) := f.comp γ
  let h₂ : C(ℝ, ℝ) := ⟨fun t ↦ t + c, continuous_id.add continuous_const⟩
  let baseMap : C(ℝ, UnitAddCircle) := ⟨((↑) : ℝ → UnitAddCircle), AddCircle.continuous_mk' 1⟩
  have hh₁_lift : ∀ t : ℝ, (h₁ t : UnitAddCircle) = baseMap t := fun t ↦ by
    have h1 : (f (γ t) : UnitAddCircle) = g (γ t) := congrFun hf_comp (γ t)
    have h2 : qLift (γ t) = α t := congrFun hγ_comp t
    calc (h₁ t : UnitAddCircle) = g (γ t) := h1
      _ = MappingTorus.proj φ (e (α t)) := by simp [g, h2]
      _ = baseMap t := by simp [α]; rfl
  have hc_zero : (c : UnitAddCircle) = 0 :=
    (hh₁_lift 0).trans (by change ((0 : ℝ) : UnitAddCircle) = 0; simp)
  have hh₂_lift : ∀ t : ℝ, (h₂ t : UnitAddCircle) = baseMap t := fun t ↦ by
    change ((t + c : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
    rw [AddCircle.coe_add, hc_zero, add_zero]
  obtain ⟨_, _, huniq⟩ := hcoe.existsUnique_continuousMap_lifts baseMap 0 c hc_zero
  have heq : h₁ = h₂ :=
    (huniq h₁ ⟨rfl, funext hh₁_lift⟩).trans (huniq h₂ ⟨by simp [h₂], funext hh₂_lift⟩).symm
  -- Compactness of `E` bounds `f`, contradicting `f (γ t) = t + c` for all `t : ℝ`.
  obtain ⟨B, hB⟩ := (isCompact_range f.continuous).bddAbove
  have hle : f (γ (B - c + 1)) ≤ B := hB ⟨γ (B - c + 1), rfl⟩
  have hval : f (γ (B - c + 1)) = B + 1 := by
    have := DFunLike.congr_fun heq (B - c + 1)
    dsimp [h₁, h₂] at this
    linarith
  linarith

/-- Any compact, simply connected, locally path-connected space admits no connected finite cover
with a mapping-torus presentation. -/
theorem not_exists_finiteCover_mappingTorus_of_compact_simplyConnected
    {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] :
    ¬ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ConnectedSpace N) (p : N → M),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) :=
  not_exists_finiteCover_mappingTorus_of_isCoveringMap_compact_simplyConnected IsCoveringMap.id

/-- **General finite-`π₁` obstruction to being virtually Haken (under standard Lean axioms).**
No topological space whose fundamental group is finite at every basepoint is virtually Haken:
any covering map and any incompressible surface embedding are injective on `π₁`, contradicting
the infinite-`π₁` requirement on a closed Haken surface witness. -/
theorem not_isVirtuallyHaken_of_finite_fundamentalGroup
    {M : Type u} [TopologicalSpace M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) : ¬ IsVirtuallyHaken M := by
  intro hVH
  obtain ⟨N, _, _, p, hp, hN⟩ := isVirtuallyHaken_iff.mp hVH
  obtain ⟨_, S, _, _, f, hf⟩ := (isPossiblyNonorientableClosedHakenThreeManifold_iff N).mp hN
  obtain ⟨hf_closed, _, s, hs_inf⟩ := isClosedHakenSurfaceEmbedding_iff.mp hf
  have hf_inj :=
    (isClosedIncompressibleSurfaceEmbedding_iff.mp hf_closed).2.2.fundamentalGroup_injective s
  have hp_inj := hp.isCoveringMap.map_injective (f s)
  have _ : Finite (FundamentalGroup M (p (f s))) := hfin (p (f s))
  have hfinS : Finite (FundamentalGroup S s) := Finite.of_injective _ (hp_inj.comp hf_inj)
  exact not_finite (FundamentalGroup S s)

/-- No simply connected topological space is virtually Haken. -/
theorem not_isVirtuallyHaken_of_simplyConnected
    {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M] : ¬ IsVirtuallyHaken M :=
  not_isVirtuallyHaken_of_finite_fundamentalGroup fun _ ↦ inferInstance

/-- Sharpness of `IsHyperbolic`: the closed spherical 3-manifold `S³` admits no connected finite
cover with a mapping-torus presentation. -/
theorem not_exists_finiteCover_mappingTorus_sphere_three :
    ¬ ∃ (N : Type) (_ : TopologicalSpace N) (_ : ConnectedSpace N)
        (p : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  have _ : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact not_exists_finiteCover_mappingTorus_of_compact_simplyConnected

/-- Sharpness of `IsHyperbolic`: the closed spherical 3-manifold `S³` is not virtually Haken. -/
theorem not_isVirtuallyHaken_sphere_three :
    ¬ IsVirtuallyHaken (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  exact not_isVirtuallyHaken_of_simplyConnected

/-- Sharpness of `IsHyperbolic` on non-simply-connected closed orientable spherical 3-manifolds:
no 3-dimensional lens space `L(m; ℓ₀, ℓ₁)` is virtually Haken. -/
theorem not_isVirtuallyHaken_lensSpace_three (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ) :
    ¬ IsVirtuallyHaken (LensSpace m ℓ) :=
  not_isVirtuallyHaken_of_finite_fundamentalGroup fun x ↦ by
    obtain ⟨y, rfl⟩ := LensSpace.mk_surjective m ℓ x
    exact Finite.of_equiv _ (LensSpace.fundamentalGroupMulEquiv m ℓ le_rfl ⟨y, rfl⟩).symm.toEquiv

/-- Sharpness of `IsHyperbolic` on non-simply-connected closed orientable spherical 3-manifolds:
no 3-dimensional lens space `L(m; ℓ₀, ℓ₁)` admits a connected finite cover with a mapping-torus
presentation. -/
theorem not_exists_finiteCover_mappingTorus_lensSpace_three (m : ℕ) [NeZero m]
    (ℓ : Fin 2 → (ZMod m)ˣ) :
    ¬ ∃ (N : Type) (_ : TopologicalSpace N) (_ : ConnectedSpace N) (p : N → LensSpace m ℓ),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace_complex (k := 1) le_rfl
  have _ : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact not_exists_finiteCover_mappingTorus_of_isCoveringMap_compact_simplyConnected
    (LensSpace.isCoveringMap_mk m ℓ)

/-- Sharpness of `CompactSpace`: the noncompact Euclidean 3-space `ℝ³` is not virtually Haken. -/
theorem not_isVirtuallyHaken_euclideanSpace_three :
    ¬ IsVirtuallyHaken (EuclideanSpace ℝ (Fin 3)) := by
  intro h
  have _ : CompactSpace (EuclideanSpace ℝ (Fin 3)) := h.compactSpace
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mp
      (isCompact_univ (X := EuclideanSpace ℝ (Fin 3))).isBounded
  let v : EuclideanSpace ℝ (Fin 3) := (|C| + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hv : ‖v‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_univ v)
  have hnorm : ‖v‖ = |C| + 1 := by
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      abs_of_nonneg (by positivity)]
  linarith [le_abs_self C]

/-- Sharpness of `ConnectedSpace`: the disconnected closed 3-manifold `Bool × T³` is not virtually
fibered. -/
theorem not_isVirtuallyFibered_bool_prod_torus_three :
    ¬ IsVirtuallyFibered (Bool × ((Circle × Circle) × Circle)) := by
  intro h
  have _ : ConnectedSpace (Bool × ((Circle × Circle) × Circle)) := h.connectedSpace
  have _ : ConnectedSpace Bool :=
    (Prod.fst_surjective (β := (Circle × Circle) × Circle)).connectedSpace continuous_fst
  have hne : (true : Bool) = false := by
    have htop := (isClopen_discrete ({true} : Set Bool)).eq_univ (Set.singleton_nonempty true)
    have hmem : false ∈ ({true} : Set Bool) := htop ▸ Set.mem_univ false
    exact hmem.symm
  cases hne

end SharpnessCounterexamples

end TauCeti
