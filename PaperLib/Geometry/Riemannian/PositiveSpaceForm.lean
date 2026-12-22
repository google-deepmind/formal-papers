/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm
import PaperLib.Geometry.Riemannian.BonnetMyers
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Universal Riemannian Covering Bridge and Positive-Curvature Space Forms

Pure-formalization under standard Lean axioms of the universal Riemannian covering bridge and
global isometric
classification of complete simply connected positive-curvature space forms:

1. **Universal Riemannian covering bridge**:
   `TauCeti.Manifold.exists_universalCover_localRiemannianIsometry_of_topological` and
   `TauCeti.Manifold.exists_universalCover_localRiemannianIsometry`.
2. **Simply connected positive-curvature space forms and surface curvature helper**:
   `TauCeti.Manifold.hasConstantSectionalCurvature_of_finrank_eq_two_of_scalarCurvature_eq`,
   `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_geodesicallyComplete`,
   and `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius`.

## Main declarations

- `TauCeti.Manifold.exists_universalCover_localRiemannianIsometry_of_topological`,
  `TauCeti.Manifold.exists_universalCover_localRiemannianIsometry`:
  universal Riemannian covering bridge (geodesic-completeness and `CompleteSpace` forms).
- `TauCeti.Manifold.hasConstantSectionalCurvature_of_finrank_eq_two_of_scalarCurvature_eq`:
  constant scalar curvature `2 * c` on a 2-manifold implies constant sectional curvature `c`.
- `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_geodesicallyComplete`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius`:
  classification of complete simply connected space forms of constant positive sectional curvature.

## References

* Valter Borges, *Rigidity of bach-flat gradient schouten solitons*, arXiv:2103.12796 (2021)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. Universal Riemannian covering bridge -/

section UniversalCoverBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **Universal Riemannian covering bridge (intrinsic geodesic-completeness form)**:
every connected, Hausdorff, boundaryless smooth Riemannian manifold `(M, g)` modeled on `I` admits
a connected, simply connected, Hausdorff, boundaryless smooth Riemannian manifold `(M', g')`
modeled on `I` (equipped with its Riemannian `MetricSpace` structure) and a smooth surjective
covering local Riemannian isometry `f : M' → M`; if `(M, g)` is geodesically complete, then
`M'` is metric-complete. -/
theorem exists_universalCover_localRiemannianIsometry_of_topological
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : ChartedSpace H M')
      (_ : ConnectedSpace M') (_ : SimplyConnectedSpace M')
      (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (f : M' → M),
      IsCoveringMap f ∧ Surjective f ∧ IsLocalRiemannianIsometry I I f ∧
      ((∀ x : M, IsGeodesicallyCompleteAt I M x) → CompleteSpace M') := by
  obtain ⟨p⟩ := (inferInstance : ConnectedSpace M).toNonempty
  let _ : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  let _ : TauCeti.SemilocallySimplyConnectedSpace M := I.semilocallySimplyConnectedSpace M
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hproj_smooth :
      ContMDiff I I ((⊤ : ℕ∞) + 1)
        (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) :=
    TauCeti.UniversalCover.contMDiff_proj (I := I) (n := (⊤ : ℕ∞) + 1) p
  have hproj_inv : ∀ x : TauCeti.UniversalCover p,
      (mfderiv I I (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) x).IsInvertible :=
    fun x ↦ (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I) (n := (⊤ : ℕ∞ω)) p)
      |>.isInvertible_mfderiv (by simp) x
  let gU := gM.pullback (TauCeti.UniversalCover.proj (x₀ := p)) hproj_smooth
    (fun x ↦ (hproj_inv x).injective)
  let _ : RiemannianBundle (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E
      (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle E (fun x : TauCeti.UniversalCover p ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : T2Space (TauCeti.UniversalCover p) := (TauCeti.UniversalCover.isCoveringMap p).t2Space
  let _ : LocallyCompactSpace (TauCeti.UniversalCover p) :=
    Manifold.locallyCompact_of_finiteDimensional I
  let _ : ConnectedSpace (TauCeti.UniversalCover p) := PathConnectedSpace.connectedSpace
  let _ : BoundarylessManifold I (TauCeti.UniversalCover p) :=
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I) (n := 1) p).boundarylessManifold
      one_ne_zero
  let _ : MetricSpace (TauCeti.UniversalCover p) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.UniversalCover p)
  have hloc : TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) :=
    ⟨hproj_smooth.of_le le_self_add, hproj_inv, fun x v w ↦ by
      change inner ℝ (mfderiv I I TauCeti.UniversalCover.proj x v)
          (mfderiv I I TauCeti.UniversalCover.proj x w) = gU.inner x v w
      dsimp only [gU]
      rw [gM.pullback_inner, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl⟩
  have hcov : IsCoveringMap (TauCeti.UniversalCover.proj : TauCeti.UniversalCover p → M) :=
    TauCeti.UniversalCover.isCoveringMap p
  refine ⟨TauCeti.UniversalCover p, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.UniversalCover.proj, hcov, hcov.surjective, hloc, fun hcomp ↦ ?_⟩
  let x₀ : TauCeti.UniversalCover p := TauCeti.UniversalCover.basepointLift p
  have hx₀ : TauCeti.UniversalCover.proj x₀ = p := TauCeti.UniversalCover.proj_basepointLift p
  rw [completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀,
    isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
  intro v
  let w : TangentSpace I p := tangentSpaceCast I (TauCeti.UniversalCover.proj x₀) p
    (mfderiv I I TauCeti.UniversalCover.proj x₀ v)
  have hinterval : geodesicInterval I M p w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.mpr (hcomp p), preimage_univ]
  have hγM : IsGeodesicCurveOnFrom I (maximalGeodesic I M p w) univ p w :=
    hinterval ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p w
  have hγM_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (maximalGeodesic I M p w) :=
    contMDiffOn_univ.mp hγM.isGeodesicCurveOn.contMDiffOn_infty
  let γ_map : C(ℝ, M) := ⟨maximalGeodesic I M p w, hγM_smooth.continuous⟩
  have hγ_coe : (γ_map : ℝ → M) = maximalGeodesic I M p w := rfl
  obtain ⟨γU, ⟨hγU0, hγU_proj⟩, -⟩ :=
    TauCeti.UniversalCover.existsUnique_continuousMap_lifts
      p γ_map (0 : ℝ) x₀ (by rw [hx₀, hγ_coe, maximalGeodesic_zero])
  have hγU_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γU :=
    TauCeti.UniversalCover.contMDiff_iff.mpr ⟨γU.continuous, by rwa [hγU_proj, hγ_coe]⟩
  have hγU_geo : IsGeodesicCurveOn I γU (Ioo (-1) 2) := by
    apply (hloc.isGeodesicCurveOn_comp_iff (hγU_smooth.contMDiffOn.of_le (by simp))).mp
    rw [hγU_proj, hγ_coe]
    exact hγM.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have hγU_from : IsGeodesicCurveOnFrom I γU (Ioo (-1) 2) x₀ v := by
    refine ⟨hγU_geo, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
    have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := I) (u := univ)
      (hloc.mdifferentiableAt (γU 0))
      (hγU_smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [hγU_proj, hγ_coe, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, hγM.initial_eq] at htm
    have htm_v : tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E x₀ v) =
        TotalSpace.mk' E p w :=
      TotalSpace.ext hx₀ (TauCeti.heq_tangentSpaceCast hx₀
        (mfderiv I I TauCeti.UniversalCover.proj x₀ v)).symm
    have hgen : ∀ (y : TauCeti.UniversalCover p) (hy : y = x₀) (u : TangentSpace I y),
        tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E y u) =
          tangentMap I I TauCeti.UniversalCover.proj (TotalSpace.mk' E x₀ v) →
        TotalSpace.mk' E y u = TotalSpace.mk' E x₀ v := fun y hy u hu ↦ by
      subst hy
      have hz' : mfderiv I I TauCeti.UniversalCover.proj x₀ u =
          mfderiv I I TauCeti.UniversalCover.proj x₀ v := by simpa [tangentMap] using hu
      rw [(hproj_inv x₀).injective hz']
    exact hgen (γU 0) hγU0 (curveVelocity I γU 0) (htm.trans htm_v.symm)
  exact hγU_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩

/-- **Universal Riemannian covering bridge (`CompleteSpace` form)**:
every complete, connected, boundaryless smooth Riemannian manifold `(M, g)` modeled on `I` admits a
complete, connected, simply connected, boundaryless smooth Riemannian manifold `(M', g')` modeled
on `I` and a smooth surjective covering local Riemannian isometry `f : M' → M`. -/
theorem exists_universalCover_localRiemannianIsometry
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : ConnectedSpace M') (_ : SimplyConnectedSpace M')
      (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (f : M' → M),
      IsCoveringMap f ∧ Surjective f ∧ IsLocalRiemannianIsometry I I f := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨M', _, _, _, _, _, _, _, _, _, f, hcov, hsurj, hloc, hcomp⟩ :=
    exists_universalCover_localRiemannianIsometry_of_topological (I := I) (M := M)
  exact ⟨M', inferInstance, hcomp fun x ↦ isGeodesicallyCompleteAt_of_completeSpace (I := I) x,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, hcov, hsurj, hloc⟩

end UniversalCoverBridge

/-! ### 2. Positive-curvature space forms and surface constant sectional curvature -/

section PositiveSpaceForms

/-- On a 2-dimensional Hausdorff smooth Riemannian manifold, constant scalar curvature `2 * c`
implies constant sectional curvature `c` for the Levi-Civita connection. -/
theorem hasConstantSectionalCurvature_of_finrank_eq_two_of_scalarCurvature_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2) {c : ℝ}
    (hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 2 * c) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [(leviCivitaConnection I M).hasConstantSectionalCurvature_iff
    (isMetricCompatible_leviCivitaConnection I) c]
  intro x
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hdim]
  have hsec := (leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I) hx
  rwa [hscal x, mul_div_cancel_left₀ c two_ne_zero] at hsec

/-- **Simply connected complete positive-curvature space forms (geodesic-completeness form)**:
every geodesically complete, connected, simply connected, boundaryless, Hausdorff smooth
`(d + 1)`-dimensional Riemannian manifold `(M, g)` (`1 ≤ d`, so dimension `≥ 2`) of constant
sectional curvature `c > 0` is globally smoothly isometric to the round `(d + 1)`-sphere of radius
`r = 1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_geodesicallyComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [SimplyConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {c : ℝ} (hc : 0 < c)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c) :
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * c * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v :=
    fun x v ↦ (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I)
      (fun u w huw ↦ ((hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u w huw).ge) v
  have _ : CompactSpace M :=
    compactSpace_of_isGeodesicallyCompleteAt_of_ricciTensor_ge hcomp (by omega) hc hRic
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hgM_eq :
      RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = gM.toRiemannianMetric := by
    have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
        gM.toRiemannianMetric.inner := by
      ext x v w
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
    cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
    cases h2 : gM.toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  have ht : (leviCivitaConnection I M).torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hgM_curv : gM.IsConstantCurvatureTensor c := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq hgM_eq]
    exact fun x w u v ↦ (hK.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub ht w u v
  let g₁ := gM.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  have hg₁_curv : g₁.IsConstantCurvatureTensor 1 := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff gM hc 1, mul_one]
    exact hgM_curv
  obtain ⟨_, p, -, -, -, -, hp_isom, -⟩ :=
    exists_spherical_covering_of_isConstantCurvatureTensor (by omega : 2 ≤ d + 1) hdim g₁
      hg₁_curv
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  have hp_sm : ContMDiff (𝓡 (d + 1)) I ∞ p := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp_isom.contMDiff
  have hp_inv : ∀ y : S, (mfderiv (𝓡 (d + 1)) I p y).IsInvertible := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp_isom.isInvertible_mfderiv
  have hp_loc : IsLocalDiffeomorph (𝓡 (d + 1)) I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_sm (WithTop.coe_le_coe.mpr le_top) hp_inv
  have _ : ConnectedSpace S := TauCeti.connectedSpace_euclideanSphere (by simp)
  have hbij : Bijective p := IsLocalDiffeomorph.bijective_of_compactSpace hp_loc
  let φ : S ≃ₘ^∞⟮𝓡 (d + 1), I⟯ M := hp_loc.diffeomorphOfBijective hbij
  have hφ_coe : ⇑φ = p := IsLocalDiffeomorph.coe_diffeomorphOfBijective hp_loc hbij
  set r : ℝ := 1 / Real.sqrt c
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hc)
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    r hr
  let ψ : TauCeti.WithMetric gS ≃ₘ^∞⟮𝓡 (d + 1), I⟯ M :=
    (TauCeti.WithMetric.diffeomorph gS ∞).trans φ
  refine ⟨{ toDiffeomorph := ψ
            inner_mfderiv' := fun z v w ↦ ?_ }⟩
  have hψ_eq : ⇑ψ = p ∘ TauCeti.WithMetric.ofWithMetric := by
    change ⇑φ ∘ ⇑(TauCeti.WithMetric.diffeomorph gS ∞) = _
    rw [hφ_coe, TauCeti.WithMetric.coe_diffeomorph]
  let v' : TangentSpace (𝓡 (d + 1)) z.ofWithMetric :=
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric z v
  let w' : TangentSpace (𝓡 (d + 1)) z.ofWithMetric :=
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric z w
  have hp_inner : c * inner ℝ (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric v')
      (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric w') = inner ℝ v' w' := by
    have h1 : g₁.inner (p z.ofWithMetric) (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric v')
        (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric w') = inner ℝ v' w' := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      exact (ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _).symm.trans
        (hp_isom.inner_mfderiv z.ofWithMetric v' w')
    rwa [ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
  have hr_sq : r ^ 2 = c⁻¹ := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hc.le, one_div]
  change inner ℝ (mfderiv (𝓡 (d + 1)) I ψ z v) (mfderiv (𝓡 (d + 1)) I ψ z w) =
    inner ℝ v w
  rw [hψ_eq, TauCeti.WithMetric.mfderiv_comp_ofWithMetric p z,
    TauCeti.WithMetric.inner_def, TauCeti.sphereRoundMetricOfRadius_inner]
  dsimp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  change inner ℝ (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric v')
      (mfderiv (𝓡 (d + 1)) I p z.ofWithMetric w') = r ^ 2 * inner ℝ v' w'
  rw [hr_sq, ← hp_inner, inv_mul_cancel_left₀ hc.ne']

/-- **Simply connected complete positive-curvature space forms (`CompleteSpace` form)**:
every complete, connected, simply connected, boundaryless, smooth `(d + 1)`-dimensional Riemannian
manifold `(M, g)` (`1 ≤ d`) of constant sectional curvature `c > 0` is globally smoothly isometric
to the round `(d + 1)`-sphere of radius `r = 1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {c : ℝ} (hc : 0 < c)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) c) :
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_geodesicallyComplete hd hdim
    (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace (I := I) x) hc hK

end PositiveSpaceForms

end TauCeti.Manifold

end
