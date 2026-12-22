module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Algebra.Group.Quotient
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import PaperLib.Geometry.Lie.HomogeneousSpace.Submersion
import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitManifold
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Smooth Restricted Homogeneous Actions, Subconjugacy Rigidity, and Orbit-Type Finiteness

This module establishes foundational Lie-theoretic and slice-theoretic results for compact smooth
transformation groups under standard Lean axioms:

* Second-countability of compact manifolds modeled on second-countable spaces, smooth Lie structures
  on closed subgroups (Cartan's theorem), and smooth orthogonal actions on universe-lifted spheres
  and open balls.
* Smoothness of the restricted left action of a closed subgroup `H ≤ G` on a homogeneous space
  `G ⧸ L`.
* Rigidity `g K g⁻¹ ≤ K → g K g⁻¹ = K` for closed subgroups of compact Lie groups, antisymmetry of
  subconjugacy, and local constancy of slice-stabilizer orbit types inside a fixed global orbit
  type.
* Finiteness of orbit types on compact Hausdorff boundaryless finite-dimensional smooth
  `G`-manifolds.
* Fixed-orthogonal splitting and radial-sphere decomposition of a slice ball orbit space.

## Main definitions

* `PaperLib.Manifold.fixedSubspace`: the `K`-fixed linear subspace `W^K`.
* `PaperLib.Manifold.ballMulAction`, `PaperLib.Manifold.orthogonalSphereMulAction`: induced
  `K`-actions on `Metric.ball (0 : W) ε` and `Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1`.
* `PaperLib.Manifold.SliceOrbitRadialDecomp`, `PaperLib.Manifold.sliceOrbitRadialDecomp`:
  continuous fixed projection, radial norm, and stabilizer-preserving unit direction on
  `Metric.ball (0 : W) ε / K`.

## Main results

* `PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace`,
  `PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace_euclidean`.
* `PaperLib.Manifold.exists_smooth_closedSubgroup`,
  `PaperLib.Manifold.exists_smooth_orthogonal_sphere_action`,
  `PaperLib.Manifold.exists_smooth_orthogonal_ball_action`.
* `PaperLib.Manifold.exists_smooth_restricted_homogeneous_action`.
* `PaperLib.Manifold.eq_of_conj_le_closed_subgroup`,
  `PaperLib.Manifold.eq_of_conj_le_closed_subgroup_of_lieGroup`.
* `PaperLib.Manifold.isConjugate_of_isSubconjugate_both`,
  `PaperLib.Manifold.locallyConstant_slice_orbitType`,
  `PaperLib.Manifold.isConjugate_stabilizer_of_isPreconnected_slice_orbitType`.
* `PaperLib.Manifold.finite_orbitTypes_of_compact_smooth_action`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972 (Ch. IV, VI).
* T. tom Dieck, *Transformation Groups*, Walter de Gruyter, 1987 (Ch. I).
* R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  **73** (1961), 295–323.
* J.-L. Koszul, *Sur certains groupes de transformations de Lie*, Colloque de Géométrie
  Différentielle (Strasbourg, 1953), CNRS, 1953, 137–141.
* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience, 1955.
* Anton Ayzenberg, Dmitry Gugnin, *On actions of tori and quaternionic tori on products of
  spheres*, arXiv:2309.05611 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Pointwise

namespace PaperLib.Manifold

universe u v w

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Compact manifold second-countability and charted-space transport -/

section SecondCountableAndTransport

/-- Every compact topological space modeled via a `ChartedSpace` on a second-countable space is
second-countable. -/
theorem secondCountableTopology_of_compact_chartedSpace
    {H M : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] :
    SecondCountableTopology M := by
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (chartAt H x).source) (fun x ↦ (chartAt H x).open_source)
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source H x⟩
  have hchart_basis : ∀ x : M, ∃ B : Set (Set M), B.Countable ∧
      (∀ U ∈ B, IsOpen U ∧ U ⊆ (chartAt H x).source) ∧
      ∀ U : Set M, IsOpen U → ∀ y ∈ U ∩ (chartAt H x).source, ∃ V ∈ B, y ∈ V ∧ V ⊆ U := by
    intro x; let e := chartAt H x
    obtain ⟨B₀, hB₀_cnt, _, hB₀_basis⟩ := TopologicalSpace.exists_countable_basis e.target
    let f : Set e.target → Set M := fun W ↦ e.source ∩ e ⁻¹' (Subtype.val '' W)
    refine ⟨f '' B₀, hB₀_cnt.image f, ?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact ⟨e.continuousOn_toFun.isOpen_inter_preimage e.open_source
        (e.open_target.isOpenMap_subtypeVal W (hB₀_basis.isOpen hW)), inter_subset_left⟩
    · intro U hU y ⟨hyU, hysrc⟩
      let U' : Set e.target := Subtype.val ⁻¹' (e.target ∩ e.symm ⁻¹' U)
      have hU'_open : IsOpen U' :=
        (e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU).preimage
          continuous_subtypeVal
      have hey_tgt : e y ∈ e.target := e.map_source hysrc
      obtain ⟨W, hWB₀, heyW, hWU'⟩ := hB₀_basis.isOpen_iff.mp hU'_open ⟨e y, hey_tgt⟩
        ⟨hey_tgt, by change e.symm (e y) ∈ U; rwa [e.left_inv hysrc]⟩
      refine ⟨f W, ⟨W, hWB₀, rfl⟩, ⟨hysrc, ⟨⟨e y, hey_tgt⟩, heyW, rfl⟩⟩, ?_⟩
      rintro z ⟨hzsrc, ⟨⟨w, hwtgt⟩, hwW, hzw⟩⟩
      have hez : e.symm (e z) = e.symm w := congrArg e.symm hzw.symm
      rw [e.left_inv hzsrc] at hez; exact hez ▸ (hWU' hwW).2
  choose B hB_cnt hB_open hB_nbhd using hchart_basis
  refine ⟨⟨⋃ x ∈ s, B x, s.countable_toSet.biUnion fun x _ ↦ hB_cnt x,
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro U hU; rcases mem_iUnion₂.mp hU with ⟨x, _, hxU⟩; exact (hB_open x U hxU).1
  · intro y U hyU hU; rcases mem_iUnion₂.mp (hs_cov (mem_univ y)) with ⟨x, hxs, hysrc⟩
    obtain ⟨V, hVB, hyV, hVU⟩ := hB_nbhd x U hU y ⟨hyU, hysrc⟩
    exact ⟨V, mem_iUnion₂.mpr ⟨x, hxs, hVB⟩, hyV, hVU⟩

/-- Every compact finite-dimensional Euclidean-modeled manifold is second-countable. -/
theorem secondCountableTopology_of_compact_chartedSpace_euclidean
    {M : Type*} {n : ℕ} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    SecondCountableTopology M :=
  secondCountableTopology_of_compact_chartedSpace (H := EuclideanSpace ℝ (Fin n))

/-- Transport `IsManifold 𝓘(ℝ, E) ∞ M` along `TopologicalGroup.chartedSpaceOfCLE cs e`. -/
private theorem isManifold_chartedSpaceOfCLE
    {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [cs : ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (e : E ≃L[ℝ] F) :
    let _ := TopologicalGroup.chartedSpaceOfCLE cs e
    IsManifold 𝓘(ℝ, F) ∞ M := by
  let _ := TopologicalGroup.chartedSpaceOfCLE cs e
  refine isManifold_of_contDiffOn 𝓘(ℝ, F) ∞ M ?_
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  have hcd : ContDiffOn ℝ ∞ (φ.symm ≫ₕ ψ) (φ.symm ≫ₕ ψ).source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using
      ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hφ hψ).1
  have hsrc :
      ((φ ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (ψ ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph)).source ⊆
      e.symm ⁻¹' (φ.symm ≫ₕ ψ).source := by
    intro y hy
    simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] using hy
  have h1 : ContDiffOn ℝ ∞ (fun y : F ↦ e ((φ.symm ≫ₕ ψ) (e.symm y)))
      ((φ ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (ψ ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph)).source :=
    e.contDiff.contDiffOn.comp (hcd.comp e.symm.contDiff.contDiffOn hsrc) (mapsTo_univ _ _)
  rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ]
  exact h1.congr fun y _ ↦ by simp [OpenPartialHomeomorph.trans_apply]

/-- Transport `ContMDiffSMul` on the target manifold along `TopologicalGroup.chartedSpaceOfCLE`. -/
private theorem contMDiffSMul_chartedSpaceOfCLE
    {EG E F G M : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
    [TopologicalSpace M] [cs : ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MulAction G M] [ContMDiffSMul IG 𝓘(ℝ, E) ∞ G M]
    (e : E ≃L[ℝ] F) :
    let _ := TopologicalGroup.chartedSpaceOfCLE cs e
    ContMDiffSMul IG 𝓘(ℝ, F) ∞ G M := by
  have horig := (contMDiff_iff (I := IG.prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (n := ∞)
    (f := fun q : G × M ↦ q.1 • q.2)).mp (ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, E)))
  have hmain : ∀ (p : G × M) (x : M),
      let _ := TopologicalGroup.chartedSpaceOfCLE cs e
      ContDiffOn ℝ ∞
        (extChartAt 𝓘(ℝ, F) x ∘ (fun q : G × M ↦ q.1 • q.2) ∘
          (extChartAt (IG.prod 𝓘(ℝ, F)) p).symm)
        ((extChartAt (IG.prod 𝓘(ℝ, F)) p).target ∩
          (extChartAt (IG.prod 𝓘(ℝ, F)) p).symm ⁻¹'
            ((fun q : G × M ↦ q.1 • q.2) ⁻¹' (extChartAt 𝓘(ℝ, F) x).source)) := by
    intro p x
    have hcd := horig.2 p x
    let epE := extChartAt (IG.prod 𝓘(ℝ, E)) p
    let exE := extChartAt 𝓘(ℝ, E) x
    let csF := TopologicalGroup.chartedSpaceOfCLE cs e
    let _ := csF
    have hchartF : ∀ y : M, chartAt F y = cs.chartAt y ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph :=
      fun _ ↦ rfl
    have hsub :
        (extChartAt (IG.prod 𝓘(ℝ, F)) p).target ∩
          (extChartAt (IG.prod 𝓘(ℝ, F)) p).symm ⁻¹'
            ((fun q : G × M ↦ q.1 • q.2) ⁻¹' (extChartAt 𝓘(ℝ, F) x).source) ⊆
        (fun z : EG × F ↦ (z.1, e.symm z.2)) ⁻¹'
          (epE.target ∩ epE.symm ⁻¹' ((fun q : G × M ↦ q.1 • q.2) ⁻¹' exE.source)) := by
      rintro ⟨u, v⟩ ⟨huv1, huv2⟩
      refine ⟨⟨huv1.1, ⟨huv1.2.1, ?_⟩⟩, ?_⟩
      · have hv := huv1.2.2
        change v ∈ (chartAt F p.2).target at hv
        rw [hchartF] at hv
        exact (by simpa [OpenPartialHomeomorph.trans_target] using hv :
          e.symm v ∈ (cs.chartAt p.2).target)
      · have h2 : (extChartAt (IG.prod 𝓘(ℝ, F)) p).symm (u, v) = epE.symm (u, e.symm v) := rfl
        have hsrc : (extChartAt 𝓘(ℝ, F) x).source = exE.source := by
          simp only [exE, extChartAt, OpenPartialHomeomorph.extend_source, hchartF,
            OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
            preimage_univ, inter_univ]
        change (fun q : G × M ↦ q.1 • q.2) ((extChartAt (IG.prod 𝓘(ℝ, F)) p).symm (u, v)) ∈
          (extChartAt 𝓘(ℝ, F) x).source at huv2
        rwa [h2, hsrc] at huv2
    have hmap : ContDiffOn ℝ ∞ (fun z : EG × F ↦ (z.1, e.symm z.2)) Set.univ :=
      (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
    exact (e.contDiff.contDiffOn.comp (hcd.comp (hmap.mono (subset_univ _)) hsub)
      (mapsTo_univ _ _)).congr fun _ _ ↦ rfl
  let _ := TopologicalGroup.chartedSpaceOfCLE cs e
  have _ : IsManifold 𝓘(ℝ, F) ∞ M := isManifold_chartedSpaceOfCLE e
  constructor
  rw [contMDiff_iff]
  exact ⟨horig.1, hmain⟩

/-- Pull back `IsManifold I ∞ M` along a homeomorphism `f : N ≃ₜ M`. -/
private theorem isManifold_pullbackChartedSpace
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] (f : N ≃ₜ M) :
    let _ := f.pullbackChartedSpace (H := H)
    IsManifold I ∞ N := by
  let _ := f.pullbackChartedSpace (H := H)
  refine isManifold_of_contDiffOn I ∞ N ?_
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  have hcd : ContDiffOn ℝ ∞ (I ∘ (φ.symm ≫ₕ ψ) ∘ I.symm)
      (I.symm ⁻¹' (φ.symm ≫ₕ ψ).source ∩ Set.range I) := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using
      ((contDiffGroupoid ∞ I).compatible hφ hψ).1
  have hsrc :
      (f.transOpenPartialHomeomorph φ).symm ≫ₕ (f.transOpenPartialHomeomorph ψ) = φ.symm ≫ₕ ψ := by
    refine OpenPartialHomeomorph.ext _ _ (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · change ψ (f (f.symm (φ.symm x))) = ψ (φ.symm x); rw [f.apply_symm_apply]
    · change φ (f (f.symm (ψ.symm x))) = φ (ψ.symm x); rw [f.apply_symm_apply]
    · ext x
      change (x ∈ φ.target ∧ f.symm (φ.symm x) ∈ f ⁻¹' ψ.source) ↔
        (x ∈ φ.target ∧ φ.symm x ∈ ψ.source)
      simp [f.apply_symm_apply]
  rwa [hsrc]

/-- A homeomorphism `f : N ≃ₜ M` is smooth with respect to `f.pullbackChartedSpace`. -/
private theorem contMDiff_homeomorph_pullbackChartedSpace
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] (f : N ≃ₜ M) :
    let _ := f.pullbackChartedSpace (H := H)
    ContMDiff I I ∞ f := by
  let _ := f.pullbackChartedSpace (H := H)
  have _ : IsManifold I ∞ N := isManifold_pullbackChartedSpace f
  rw [contMDiff_iff]
  refine ⟨f.continuous, fun x y ↦ ?_⟩
  have hcd : ContDiffOn ℝ ∞ (I ∘ ((chartAt H (f x)).symm ≫ₕ chartAt H y) ∘ I.symm)
      (I.symm ⁻¹' ((chartAt H (f x)).symm ≫ₕ chartAt H y).source ∩ Set.range I) := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using
      ((contDiffGroupoid ∞ I).compatible (chart_mem_atlas H (f x)) (chart_mem_atlas H y)).1
  refine (hcd.mono ?_).congr fun z _ ↦ by simp [extChartAt, Homeomorph.transOpenPartialHomeomorph]
  exact fun z hz ↦ ⟨⟨hz.1.2, by simpa [extChartAt,
    Homeomorph.transOpenPartialHomeomorph] using hz.2⟩,
    I.target_eq ▸ hz.1.1⟩

/-- The inverse of `f : N ≃ₜ M` is smooth with respect to `f.pullbackChartedSpace`. -/
private theorem contMDiff_homeomorph_symm_pullbackChartedSpace
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] (f : N ≃ₜ M) :
    let _ := f.pullbackChartedSpace (H := H)
    ContMDiff I I ∞ f.symm := by
  let _ := f.pullbackChartedSpace (H := H)
  have _ : IsManifold I ∞ N := isManifold_pullbackChartedSpace f
  rw [contMDiff_iff]
  refine ⟨f.symm.continuous, fun x y ↦ ?_⟩
  have hcd : ContDiffOn ℝ ∞ (I ∘ ((chartAt H x).symm ≫ₕ chartAt H (f y)) ∘ I.symm)
      (I.symm ⁻¹' ((chartAt H x).symm ≫ₕ chartAt H (f y)).source ∩ Set.range I) := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using
      ((contDiffGroupoid ∞ I).compatible (chart_mem_atlas H x) (chart_mem_atlas H (f y))).1
  refine (hcd.mono ?_).congr fun z _ ↦ by simp [extChartAt, Homeomorph.transOpenPartialHomeomorph]
  exact fun z hz ↦ ⟨⟨hz.1.2, by simpa [extChartAt,
    Homeomorph.transOpenPartialHomeomorph] using hz.2⟩,
    I.target_eq ▸ hz.1.1⟩

end SecondCountableAndTransport

/-! ### 2. Smooth closed subgroups and smooth orthogonal sphere / ball actions -/

section SmoothSubgroupsAndLinearActions

/-- Every closed subgroup `K` of a finite-dimensional smooth real Lie group `G` admits a smooth
real Lie group structure modeled on `EuclideanSpace ℝ (Fin dK)` such that the subgroup inclusion
`K.subtype : K → G` is smooth. -/
theorem exists_smooth_closedSubgroup
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    ∃ (dK : ℕ) (csK : ChartedSpace (EuclideanSpace ℝ (Fin dK)) K),
      let _ := csK
      LieGroup (𝓡 dK) ∞ K ∧
      ContMDiff (𝓡 dK) (𝓡 d) ∞ (K.subtype : K → G) := by
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G :=
    TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨_, dK, csK, hLieK⟩ := hG.isClosed_subgroup hK
  let _ := csK
  have _ : LieGroup (𝓡 dK) ∞ K := hLieK
  exact ⟨dK, csK, hLieK,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtypeVal⟩

/-- A continuous linear representation `ρ : K →* (W →L[ℝ] W)` of a finite-dimensional smooth real
Lie group on a finite-dimensional real normed space yields a smooth map `K × W → W`. -/
private theorem contMDiff_linearRep_apply
    {K : Type u} [Group K] [TopologicalSpace K]
    {dK : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ) :
    ContMDiff ((𝓡 dK).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞ (fun p : K × W ↦ ρ p.1 p.2) := by
  have _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup (𝓡 dK) ∞
  let φ : K →* (W →L[ℝ] W)ˣ :=
    { toFun := fun k ↦
        ⟨ρ k, ρ k⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
          by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := by ext w; simp
      map_mul' := fun k₁ k₂ ↦ by ext w; simp }
  have hφ_cont : Continuous φ :=
    Units.continuous_iff.mpr ⟨hρ_cont, hρ_cont.comp continuous_inv⟩
  have hρ_smooth : ContMDiff (𝓡 dK) 𝓘(ℝ, W →L[ℝ] W) ∞ (fun k : K ↦ ρ k) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom φ hφ_cont)
  have happ : ContMDiff (𝓘(ℝ, W →L[ℝ] W).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞
      (fun q : (W →L[ℝ] W) × W ↦ q.1 q.2) := by
    rw [contMDiff_iff]
    refine ⟨(isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := W)).continuous, fun _ _ ↦ ?_⟩
    simp only [mfld_simps]
    rw [contDiffOn_univ]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := W)).contDiff
  exact happ.comp ((hρ_smooth.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Any continuous orthogonal representation of a finite-dimensional smooth real Lie group `K` on
a finite-dimensional real inner product space `W` of dimension `m + 1` induces a smooth `K`-action
on the universe-lifted compact unit sphere `ULift.{v} (Metric.sphere (0 : W) 1)`. -/
theorem exists_smooth_orthogonal_sphere_action
    {K : Type u} [Group K] [TopologicalSpace K]
    {dK : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {m : ℕ} (hdim : Module.finrank ℝ W = m + 1)
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    (hρ_norm : ∀ (k : K) (w : W), ‖ρ k w‖ = ‖w‖) :
    ∃ (act : MulAction K (ULift.{v} (Metric.sphere (0 : W) 1)))
      (cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) (ULift.{v} (Metric.sphere (0 : W) 1))),
      let _ := act; let _ := cs
      (∀ (k : K) (u : ULift.{v} (Metric.sphere (0 : W) 1)), ((k • u).down : W) = ρ k u.down) ∧
      IsManifold (𝓡 m) ∞ (ULift.{v} (Metric.sphere (0 : W) 1)) ∧
      T2Space (ULift.{v} (Metric.sphere (0 : W) 1)) ∧
      CompactSpace (ULift.{v} (Metric.sphere (0 : W) 1)) ∧
      SecondCountableTopology (ULift.{v} (Metric.sphere (0 : W) 1)) ∧
      ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K (ULift.{v} (Metric.sphere (0 : W) 1)) := by
  have _ : Fact (Module.finrank ℝ W = m + 1) := ⟨hdim⟩
  let actS : MulAction K (Metric.sphere (0 : W) 1) :=
    { smul := fun k u ↦ ⟨ρ k u.val, by
        rw [Metric.mem_sphere, dist_zero_right, hρ_norm]
        exact mem_sphere_zero_iff_norm.mp u.property⟩
      one_smul := fun u ↦ Subtype.ext <| by change ρ 1 u.val = u.val; simp
      mul_smul := fun k₁ k₂ u ↦ Subtype.ext <| by
        change ρ (k₁ * k₂) u.val = ρ k₁ (ρ k₂ u.val); simp }
  let actU : MulAction K (ULift.{v} (Metric.sphere (0 : W) 1)) :=
    @ULift.mulAction' K (Metric.sphere (0 : W) 1) _ actS
  let f : ULift.{v} (Metric.sphere (0 : W) 1) ≃ₜ Metric.sphere (0 : W) 1 := Homeomorph.ulift
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin m)) (ULift.{v} (Metric.sphere (0 : W) 1)) :=
    f.pullbackChartedSpace
  let _ := actU
  let _ := csU
  have hmanU : IsManifold (𝓡 m) ∞ (ULift.{v} (Metric.sphere (0 : W) 1)) :=
    isManifold_pullbackChartedSpace f
  have _ : CompactSpace (Metric.sphere (0 : W) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : W) 1)
  have hCompU : CompactSpace (ULift.{v} (Metric.sphere (0 : W) 1)) :=
    f.symm.surjective.compactSpace f.symm.continuous
  have hsmulS : ContMDiff ((𝓡 dK).prod (𝓡 m)) (𝓡 m) ∞
      (fun p : K × Metric.sphere (0 : W) 1 ↦ @SMul.smul K _ actS.toSMul p.1 p.2) := by
    have hfst : ContMDiff ((𝓡 dK).prod (𝓡 m)) (𝓡 dK) ∞
        (Prod.fst : K × Metric.sphere (0 : W) 1 → K) := contMDiff_fst
    have hsnd : ContMDiff ((𝓡 dK).prod (𝓡 m)) (𝓡 m) ∞
        (Prod.snd : K × Metric.sphere (0 : W) 1 → Metric.sphere (0 : W) 1) := contMDiff_snd
    have hlin := (contMDiff_linearRep_apply ρ hρ_cont).comp
      (hfst.prodMk ((contMDiff_coe_sphere (E := W) (n := m)).comp hsnd))
    exact hlin.codRestrict_sphere (fun p ↦ by
      simp only [Function.comp_apply, Metric.mem_sphere, dist_zero_right, hρ_norm]
      exact mem_sphere_zero_iff_norm.mp p.2.property)
  have hsmulU : ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K (ULift.{v} (Metric.sphere (0 : W) 1)) :=
    ⟨(contMDiff_homeomorph_symm_pullbackChartedSpace (I := 𝓡 m) f).comp
      (hsmulS.comp (contMDiff_fst.prodMk
        ((contMDiff_homeomorph_pullbackChartedSpace (I := 𝓡 m) f).comp contMDiff_snd)))⟩
  exact ⟨actU, csU, fun _ _ ↦ rfl, hmanU, f.isEmbedding.t2Space, hCompU,
    secondCountableTopology_of_compact_chartedSpace_euclidean (n := m), hsmulU⟩

/-- Any continuous orthogonal representation of a finite-dimensional smooth real Lie group `K` on
a finite-dimensional real inner product space `W` of dimension `m` induces a smooth `K`-action on
the universe-lifted open ball `ULift.{v} (Metric.ball (0 : W) ε)`. -/
theorem exists_smooth_orthogonal_ball_action
    {K : Type u} [Group K] [TopologicalSpace K]
    {dK : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {m : ℕ} (hdim : Module.finrank ℝ W = m) {ε : ℝ}
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    (hρ_norm : ∀ (k : K) (w : W), ‖ρ k w‖ = ‖w‖) :
    ∃ (act : MulAction K (ULift.{v} (Metric.ball (0 : W) ε)))
      (cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) (ULift.{v} (Metric.ball (0 : W) ε))),
      let _ := act; let _ := cs
      (∀ (k : K) (u : ULift.{v} (Metric.ball (0 : W) ε)), ((k • u).down : W) = ρ k u.down) ∧
      IsManifold (𝓡 m) ∞ (ULift.{v} (Metric.ball (0 : W) ε)) ∧
      T2Space (ULift.{v} (Metric.ball (0 : W) ε)) ∧
      SecondCountableTopology (ULift.{v} (Metric.ball (0 : W) ε)) ∧
      ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K (ULift.{v} (Metric.ball (0 : W) ε)) := by
  let U : TopologicalSpace.Opens W := ⟨Metric.ball (0 : W) ε, Metric.isOpen_ball⟩
  let actB : MulAction K U :=
    { smul := fun k u ↦ ⟨ρ k u.val, by
        change ρ k u.val ∈ Metric.ball (0 : W) ε
        rw [Metric.mem_ball, dist_zero_right, hρ_norm]
        exact mem_ball_zero_iff.mp u.property⟩
      one_smul := fun u ↦ Subtype.ext <| by change ρ 1 u.val = u.val; simp
      mul_smul := fun k₁ k₂ u ↦ Subtype.ext <| by
        change ρ (k₁ * k₂) u.val = ρ k₁ (ρ k₂ u.val); simp }
  let eW : W ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofFinrankEq W (EuclideanSpace ℝ (Fin m))
      (hdim.trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  have hsmulB_W :
      let _ := actB
      ContMDiffSMul (𝓡 dK) 𝓘(ℝ, W) ∞ K U := by
    let _ := actB
    constructor
    have hfst : ContMDiff ((𝓡 dK).prod 𝓘(ℝ, W)) (𝓡 dK) ∞ (Prod.fst : K × U → K) := contMDiff_fst
    have hsnd : ContMDiff ((𝓡 dK).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞ (Prod.snd : K × U → U) := contMDiff_snd
    have hlin := (contMDiff_linearRep_apply ρ hρ_cont).comp
      (hfst.prodMk ((contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (U := U)).comp hsnd))
    exact (ContMDiff.subtypeVal_comp_iff U
      (fun p : K × U ↦ @SMul.smul K U actB.toSMul p.1 p.2)).mp hlin
  let csB_Euc : ChartedSpace (EuclideanSpace ℝ (Fin m)) U :=
    TopologicalGroup.chartedSpaceOfCLE U.instChartedSpace eW
  have hmanB_Euc :
      let _ := csB_Euc
      IsManifold (𝓡 m) ∞ U :=
    isManifold_chartedSpaceOfCLE eW
  have hsmulB_Euc :
      let _ := actB; let _ := csB_Euc
      ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K U := by
    let _ := actB
    have _ : ContMDiffSMul (𝓡 dK) 𝓘(ℝ, W) ∞ K U := hsmulB_W
    exact contMDiffSMul_chartedSpaceOfCLE eW
  let actU : MulAction K (ULift.{v} (Metric.ball (0 : W) ε)) :=
    @ULift.mulAction' K U _ actB
  let f : ULift.{v} (Metric.ball (0 : W) ε) ≃ₜ U := Homeomorph.ulift
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin m)) (ULift.{v} (Metric.ball (0 : W) ε)) :=
    let _ := csB_Euc
    f.pullbackChartedSpace
  let _ := actU
  let _ := csU
  have hmanU : IsManifold (𝓡 m) ∞ (ULift.{v} (Metric.ball (0 : W) ε)) := by
    let _ := csB_Euc
    have _ : IsManifold (𝓡 m) ∞ U := hmanB_Euc
    exact isManifold_pullbackChartedSpace f
  have hsmulU : ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K (ULift.{v} (Metric.ball (0 : W) ε)) := by
    constructor
    let _ := csB_Euc
    have _ : IsManifold (𝓡 m) ∞ U := hmanB_Euc
    have hf_sm := contMDiff_homeomorph_pullbackChartedSpace (I := 𝓡 m) f
    have hfs_sm := contMDiff_homeomorph_symm_pullbackChartedSpace (I := 𝓡 m) f
    have hsm : ContMDiff ((𝓡 dK).prod (𝓡 m)) (𝓡 m) ∞
        (fun p : K × U ↦ @SMul.smul K U actB.toSMul p.1 p.2) := by
      let _ := actB
      have _ : ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K U := hsmulB_Euc
      exact ContMDiffSMul.contMDiff_smul (I := 𝓡 dK) (I' := 𝓡 m) (G := K) (M := U)
    exact hfs_sm.comp (hsm.comp (contMDiff_fst.prodMk (hf_sm.comp contMDiff_snd)))
  exact ⟨actU, csU, fun _ _ ↦ rfl, hmanU, f.isEmbedding.t2Space,
    f.isEmbedding.secondCountableTopology, hsmulU⟩

end SmoothSubgroupsAndLinearActions

/-! ### 3. Smooth restricted actions on homogeneous spaces -/

section RestrictedHomogeneousAction

/-- **Smooth restricted homogeneous actions.** If `G` is a compact Hausdorff finite-dimensional
smooth real Lie group and `H, L ≤ G` are closed subgroups, then `H` carries a smooth compact Lie
group structure and `G ⧸ L` carries a compact Hausdorff second-countable smooth manifold structure
making the restricted left `H`-action on `G ⧸ L` smooth. -/
theorem exists_smooth_restricted_homogeneous_action
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H L : Subgroup G) (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G)) :
    let _ : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
    ∃ (dH dM : ℕ)
      (csH : ChartedSpace (EuclideanSpace ℝ (Fin dH)) H)
      (csM : ChartedSpace (EuclideanSpace ℝ (Fin dM)) (G ⧸ L)),
      let _ := csH; let _ := csM
      LieGroup (𝓡 dH) ∞ H ∧
      IsManifold (𝓡 dM) ∞ (G ⧸ L) ∧
      T2Space H ∧ CompactSpace H ∧
      T2Space (G ⧸ L) ∧ CompactSpace (G ⧸ L) ∧ SecondCountableTopology (G ⧸ L) ∧
      ContMDiffSMul (𝓡 dH) (𝓡 dM) ∞ H (G ⧸ L) := by
  let _ : MulAction H (G ⧸ L) := MulAction.compHom (G ⧸ L) H.subtype
  obtain ⟨hT2G, dG, csG, hLieG⟩ := hG
  let _ := hT2G
  let _ := csG
  have _ : LieGroup (𝓡 dG) ∞ G := hLieG
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 dG) ∞
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace_euclidean (n := dG)
  obtain ⟨dH, csH, hLieH, hsub_smooth⟩ := exists_smooth_closedSubgroup (d := dG) H hH
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 dG) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨q, hq⟩ :=
    Submodule.exists_isCompl (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 dG) L).toSubmodule
  let csQ : ChartedSpace q (G ⧸ L) := LieGroup.homogeneousChartedSpace hL q hq
  have hmanQ : let _ := csQ; IsManifold 𝓘(ℝ, q) ∞ (G ⧸ L) :=
    LieGroup.isManifold_homogeneousSpace hL q hq
  have hsmulQ : let _ := csQ; ContMDiffSMul (𝓡 dG) 𝓘(ℝ, q) ∞ G (G ⧸ L) :=
    LieGroup.contMDiffSMul_homogeneousSpace hL q hq
  let dM : ℕ := Module.finrank ℝ q
  let eQ : q ≃L[ℝ] EuclideanSpace ℝ (Fin dM) :=
    (LinearEquiv.ofFinrankEq q (EuclideanSpace ℝ (Fin dM))
      finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
  let csM : ChartedSpace (EuclideanSpace ℝ (Fin dM)) (G ⧸ L) :=
    TopologicalGroup.chartedSpaceOfCLE csQ eQ
  let _ := csH
  let _ := csM
  have hmanM : IsManifold (𝓡 dM) ∞ (G ⧸ L) := by
    let _ := csQ; have _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ L) := hmanQ
    exact isManifold_chartedSpaceOfCLE eQ
  have hsmulG : ContMDiffSMul (𝓡 dG) (𝓡 dM) ∞ G (G ⧸ L) := by
    let _ := csQ
    have _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ L) := hmanQ
    have _ : ContMDiffSMul (𝓡 dG) 𝓘(ℝ, q) ∞ G (G ⧸ L) := hsmulQ
    exact contMDiffSMul_chartedSpaceOfCLE eQ
  have hT2Q : T2Space (G ⧸ L) := by
    have _ : IsClosed (L : Set G) := hL
    exact inferInstance
  have hsmulH : ContMDiffSMul (𝓡 dH) (𝓡 dM) ∞ H (G ⧸ L) :=
    ⟨(hsmulG.contMDiff_smul).comp ((hsub_smooth.comp contMDiff_fst).prodMk contMDiff_snd)⟩
  exact ⟨dH, dM, csH, csM, hLieH, hmanM, inferInstance,
    isCompact_iff_compactSpace.mp hH.isCompact, hT2Q, Quotient.compactSpace,
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology, hsmulH⟩

end RestrictedHomogeneousAction

/-! ### 4. Subconjugacy rigidity and local constancy of slice orbit types -/

section SubconjugacyAndLocalConstancy

/-- **Rigidity of self-conjugate closed subgroups of a compact Lie group.** If `K ≤ G` is a closed
subgroup of a compact finite-dimensional smooth real Lie group and `g K g⁻¹ ≤ K`, then
`g K g⁻¹ = K`. -/
theorem eq_of_conj_le_closed_subgroup
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {g : G}
    (hle : MulAut.conj g • K ≤ K) :
    MulAut.conj g • K = K := by
  obtain ⟨hT2G, d, csG, hLieG⟩ := hG
  let _ := hT2G; let _ := csG
  have _ : LieGroup (𝓡 d) ∞ G := hLieG
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨data⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := 𝓡 d) hK
  let E' := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) K).toSubmodule
  have _ : FiniteDimensional ℝ E' := inferInstance
  let _ := data.chartedSpace
  have _ : LieGroup 𝓘(ℝ, E') ∞ K := data.lieGroup
  have _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, E') ∞
  let c : K →* K :=
    { toFun := fun k ↦ ⟨g * (k : G) * g⁻¹, hle ⟨k, k.property, rfl⟩⟩
      map_one' := Subtype.ext <| by simp
      map_mul' := fun k₁ k₂ ↦ Subtype.ext <| by
        change g * ((k₁ : G) * (k₂ : G)) * g⁻¹ = (g * (k₁ : G) * g⁻¹) * (g * (k₂ : G) * g⁻¹)
        group }
  have hc_inj : Injective c := fun k₁ k₂ h ↦
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  have hc_cont : Continuous c := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _
  have hc_smooth : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ c :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom c hc_cont
  have hconjG_smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : G ↦ g * x * g⁻¹) :=
    (contMDiff_mul_right (I := 𝓡 d) (n := ∞)).comp (contMDiff_mul_left (I := 𝓡 d) (n := ∞))
  have hconjG_inv_smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : G ↦ g⁻¹ * x * g) :=
    (contMDiff_mul_right (I := 𝓡 d) (n := ∞)).comp (contMDiff_mul_left (I := 𝓡 d) (n := ∞))
  have hconjG_deriv_inj : Injective (mfderiv (𝓡 d) (𝓡 d) (fun x : G ↦ g * x * g⁻¹) (1 : G)) := by
    have hcomp_id : (fun x : G ↦ g⁻¹ * x * g) ∘ (fun x : G ↦ g * x * g⁻¹) = id := by
      ext x; simp [mul_assoc]
    have hchain := mfderiv_comp (1 : G)
      ((hconjG_inv_smooth (g * (1 : G) * g⁻¹)).mdifferentiableAt (by simp))
      ((hconjG_smooth (1 : G)).mdifferentiableAt (by simp))
    rw [hcomp_id, mfderiv_id] at hchain
    exact fun v₁ v₂ hv ↦ (DFunLike.congr_fun hchain v₁).trans
      ((congrArg _ hv).trans (DFunLike.congr_fun hchain v₂).symm)
  have hsub_inj : Injective (mfderiv 𝓘(ℝ, E') (𝓡 d) (fun k : K ↦ (k : G)) (1 : K)) :=
    (data.isDiffImmersionAt_subtypeVal (1 : K)).mfderiv_injective
  have hdc_inj : Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') c (1 : K)) := by
    have hL1 := mfderiv_comp (1 : K)
      ((data.contMDiff_subtypeVal (c 1)).mdifferentiableAt (by simp))
      ((hc_smooth (1 : K)).mdifferentiableAt (by simp))
    have hR1 := mfderiv_comp (1 : K)
      ((hconjG_smooth (1 : G)).mdifferentiableAt (by simp))
      ((data.contMDiff_subtypeVal (1 : K)).mdifferentiableAt (by simp))
    rw [OneMemClass.coe_one] at hR1; rw [map_one] at hL1
    have heq : (mfderiv 𝓘(ℝ, E') (𝓡 d) (fun k : K ↦ (k : G)) (1 : K)).comp
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') c (1 : K)) =
      (mfderiv (𝓡 d) (𝓡 d) (fun x : G ↦ g * x * g⁻¹) (1 : G)).comp
        (mfderiv 𝓘(ℝ, E') (𝓡 d) (fun k : K ↦ (k : G)) (1 : K)) := by rw [← hL1, ← hR1]; rfl
    exact fun v₁ v₂ hv ↦ hsub_inj <| hconjG_deriv_inj <|
      (DFunLike.congr_fun heq v₁).symm.trans ((congrArg _ hv).trans (DFunLike.congr_fun heq v₂))
  let dc : E' →L[ℝ] E' := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') c (1 : K)
  have hdc_bij : Bijective dc := ⟨hdc_inj, LinearMap.injective_iff_surjective.mp hdc_inj⟩
  let e_dc : E' ≃L[ℝ] E' := ContinuousLinearEquiv.ofBijective dc
    (LinearMap.ker_eq_bot_of_injective hdc_bij.1) (LinearMap.range_eq_top_of_surjective _ hdc_bij.2)
  have hc_loc : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ c (1 : K) :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hc_smooth.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp) (e :=
        e_dc) (ContinuousLinearMap.ext fun _ ↦ rfl)
  let K0 : Subgroup K := Subgroup.connectedComponentOfOne K
  have hK0_open : IsOpen (K0 : Set K) := by
    have _ : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace E' K
    exact isOpen_connectedComponent
  have hc_maps_K0 : ∀ k ∈ K0, c k ∈ K0 := fun k hk ↦
    (isConnected_connectedComponent.image c
      hc_cont.continuousOn).isPreconnected.subset_connectedComponent
      ⟨1, K0.one_mem, map_one c⟩ ⟨k, hk, rfl⟩
  have hK0_surj : ∀ y ∈ K0, ∃ x ∈ K0, c x = y := by
    let Himg : Subgroup K := K0.map c
    let θ := hc_loc.localInverse.symm
    have h1_tgt : (1 : K) ∈ θ.source := by simpa [θ] using hc_loc.localInverse_mem_target
    have h1_src : (1 : K) ∈ hc_loc.localInverse.source := by
      have h := hc_loc.localInverse_mem_source; rwa [map_one] at h
    have hθV_open : IsOpen (θ '' (θ.source ∩ (K0 : Set K))) :=
      θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (θ.open_source.inter hK0_open) inter_subset_left
    have hθV_sub : θ '' (θ.source ∩ (K0 : Set K)) ⊆ (Himg : Set K) := by
      rintro y ⟨x, ⟨hxθ, hxK0⟩, rfl⟩
      refine ⟨x, hxK0, ?_⟩
      have hright := hc_loc.localInverse_right_inv (by simpa [θ] using θ.map_source hxθ)
      rwa [hc_loc.localInverse.right_inv (by simpa [θ] using hxθ)] at hright
    have h1_θV : (1 : K) ∈ θ '' (θ.source ∩ (K0 : Set K)) := by
      refine ⟨1, ⟨h1_tgt, K0.one_mem⟩, ?_⟩
      have hinv1 := hc_loc.localInverse_left_inv (by simpa [θ] using h1_tgt); rw [map_one] at hinv1
      have hli := hc_loc.localInverse.left_inv h1_src; rwa [hinv1] at hli
    have hHimg_open : IsOpen (Himg : Set K) :=
      Himg.isOpen_of_mem_nhds (mem_of_superset (hθV_open.mem_nhds h1_θV) hθV_sub)
    have hclopen : IsClopen (((↑) : K0 → K) ⁻¹' (Himg : Set K)) :=
      ⟨(Himg.isClosed_of_isOpen hHimg_open).preimage continuous_subtypeVal,
        hHimg_open.preimage continuous_subtypeVal⟩
    have _ : PreconnectedSpace K0 :=
      Subtype.preconnectedSpace isConnected_connectedComponent.isPreconnected
    have huniv : ((↑) : K0 → K) ⁻¹' (Himg : Set K) = Set.univ := hclopen.eq_univ ⟨1, Himg.one_mem⟩
    exact fun y hy ↦ show (⟨y, hy⟩ : K0) ∈ ((↑) : K0 → K) ⁻¹' (Himg : Set K) by rw [huniv]; trivial
  have _ : CompactSpace (K ⧸ K0) := Quotient.compactSpace
  have _ : DiscreteTopology (K ⧸ K0) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q; obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have hpre : (QuotientGroup.mk : K → K ⧸ K0) ⁻¹' {QuotientGroup.mk k} =
        (fun x ↦ k * x) '' (K0 : Set K) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_image]
      exact ⟨fun hx ↦ ⟨k⁻¹ * x, by simpa using K0.inv_mem hx, by simp⟩,
        fun ⟨u, hu, h⟩ ↦ by subst h; simpa using K0.inv_mem hu⟩
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage, hpre]
    exact (Homeomorph.mulLeft k).isOpenMap _ hK0_open
  have _ : Finite (K ⧸ K0) := finite_of_compact_of_discrete
  let cbar : (K ⧸ K0) → (K ⧸ K0) :=
    Quotient.lift (fun k ↦ QuotientGroup.mk (c k)) fun k₁ k₂ h ↦ QuotientGroup.eq.mpr (by
      rw [← map_inv, ← map_mul]; exact hc_maps_K0 (k₁⁻¹ * k₂) (QuotientGroup.leftRel_apply.mp h))
  have hcbar_inj : Injective cbar := Quotient.ind₂ fun k₁ k₂ h ↦ by
    obtain ⟨u, hu, hcu⟩ :=
      hK0_surj (c (k₁⁻¹ * k₂)) (by rw [map_mul, map_inv]; exact QuotientGroup.eq.mp h)
    exact QuotientGroup.eq.mpr (hc_inj hcu ▸ hu)
  have hc_surj : Surjective c := fun k ↦ by
    obtain ⟨q, hq⟩ := (Finite.surjective_of_injective hcbar_inj) (QuotientGroup.mk k)
    obtain ⟨k', rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, _, hcu⟩ := hK0_surj _ (QuotientGroup.eq.mp hq)
    exact ⟨k' * u, by rw [map_mul, hcu, mul_inv_cancel_left]⟩
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := hc_surj ⟨x, hx⟩
  exact ⟨(k : G), k.property, congrArg Subtype.val hk⟩

/-- Convenience variant of `eq_of_conj_le_closed_subgroup` taking a `LieGroup (𝓡 d) ∞ G`
directly. -/
theorem eq_of_conj_le_closed_subgroup_of_lieGroup
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {g : G}
    (hle : MulAut.conj g • K ≤ K) :
    MulAut.conj g • K = K :=
  eq_of_conj_le_closed_subgroup
    (TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := EuclideanSpace ℝ (Fin d))) hK hle

/-- **Antisymmetry of subconjugacy on closed subgroups of a compact Lie group.** If closed
subgroups `K₁, K₂ ≤ G` are mutually subconjugate, then they are conjugate in `G`. -/
theorem isConjugate_of_isSubconjugate_both
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K₁ K₂ : Subgroup G} (_hK₁ : IsClosed (K₁ : Set G)) (hK₂ : IsClosed (K₂ : Set G))
    (h₁₂ : Subgroup.IsSubconjugate K₁ K₂) (h₂₁ : Subgroup.IsSubconjugate K₂ K₁) :
    Subgroup.IsConjugate K₁ K₂ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩
  rcases h₂₁ with ⟨g₂, hg₂⟩
  have hle : MulAut.conj (g₁ * g₂) • K₂ ≤ K₂ := by
    rw [map_mul, mul_smul]
    exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg₂).trans hg₁
  have heq := eq_of_conj_le_closed_subgroup hG hK₂ hle
  refine ⟨g₁, le_antisymm hg₁ ?_⟩
  rw [← heq, map_mul, mul_smul]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg₂

/-- **Local constancy of slice-stabilizer orbit types inside a fixed global orbit type.** If `K`
is a closed subgroup of a compact Lie group `G` acting smoothly on a boundaryless Hausdorff
second-countable manifold `S`, then on any subset `A ⊆ S / K` whose points all share the same
`G`-conjugacy class of stabilizers, the `K`-conjugacy class of `MulAction.stabilizer K w` is
locally constant on `A`. -/
theorem locallyConstant_slice_orbitType
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G))
    {dK n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S]
    [MulAction K S] [ContMDiffSMul (𝓡 dK) (𝓡 n) ∞ K S]
    {A : Set (MulAction.orbitRel.Quotient K S)}
    {L₀ : Subgroup G}
    (hA : ∀ w : S, Quotient.mk (MulAction.orbitRel K S) w ∈ A →
      Subgroup.IsConjugate ((MulAction.stabilizer K w).map K.subtype) L₀) :
    ∀ q₀ ∈ A, ∃ U : Set (MulAction.orbitRel.Quotient K S),
      IsOpen U ∧ q₀ ∈ U ∧
      ∀ w₀ w : S,
        Quotient.mk (MulAction.orbitRel K S) w₀ = q₀ →
        Quotient.mk (MulAction.orbitRel K S) w ∈ A ∩ U →
        Subgroup.IsConjugate (MulAction.stabilizer K w) (MulAction.stabilizer K w₀) := by
  have _ : T2Space G := hG.t2Space
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have _ : ContinuousSMul K S := ContMDiffSMul.continuousSMul (I := 𝓡 dK) (I' := 𝓡 n) ∞
  obtain ⟨g_met, hinv⟩ :=
    _root_.Manifold.exists_invariant_contMDiffRiemannianMetric (𝓡 dK) (𝓡 n) K S
  let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 n) y) := ⟨g_met.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : S ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle g_met
  intro q₀ hq₀A
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
  obtain ⟨ε, hε, _, hopen_swept, _, htube_iff⟩ :=
    _root_.Manifold.exists_riemannian_slice_ball (𝓡 dK) (𝓡 n) K hinv x₀
  let V : Set S := Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 dK) (𝓡 n) K x₀ ε)
  have hV_open : IsOpen V := by
    dsimp only [V]
    rw [← Set.image_univ]
    exact hopen_swept Set.univ isOpen_univ
  have hx₀_V : x₀ ∈ V := ⟨(1, ⟨0, Metric.mem_ball_self hε⟩), by
    simp [_root_.Manifold.sweptExpSliceMap_apply]⟩
  let qMk := Quotient.mk (MulAction.orbitRel K S)
  let U : Set (MulAction.orbitRel.Quotient K S) := qMk '' V
  have hU_open : IsOpen U := MulAction.isOpenQuotientMap_quotientMk.isOpenMap V hV_open
  refine ⟨U, hU_open, ⟨x₀, hx₀_V, rfl⟩, fun w₀ w hw₀ ⟨hwA, hwU⟩ ↦ ?_⟩
  have hconj_w₀_x₀ :
      Subgroup.IsConjugate (MulAction.stabilizer K x₀) (MulAction.stabilizer K w₀) := by
    obtain ⟨k, hk⟩ := Quotient.exact hw₀
    have hsm : k • x₀ = w₀ := hk
    exact ⟨k, by rw [← hsm, MulAction.stabilizer_smul_eq]⟩
  rcases hwU with ⟨y, ⟨⟨k₁, v⟩, rfl⟩, hyw⟩
  obtain ⟨k₂, hk₂⟩ := Quotient.exact hyw
  let z : S := TauCeti.Manifold.riemannianExp (𝓡 n) S x₀
    (((v : (_root_.Manifold.orbitTangentSubspace (𝓡 dK) (𝓡 n) K x₀)ᗮ) :
      TangentSpace (𝓡 n) x₀))
  let k₀ : K := k₂⁻¹ * k₁
  have hw_eq : k₀ • z = w := by
    have hk2' : k₂ • w = k₁ • z := hk₂
    rw [mul_smul, ← hk2', inv_smul_smul]
  have hstab_w_le : MulAut.conj k₀⁻¹ • MulAction.stabilizer K w ≤ MulAction.stabilizer K x₀ := by
    have hsw : MulAction.stabilizer K w = MulAut.conj k₀ • MulAction.stabilizer K z := by
      rw [← hw_eq, MulAction.stabilizer_smul_eq]
    rw [hsw, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    exact fun k hk ↦ ((htube_iff k v v).mp hk).1
  have hH0_closed :
      IsClosed (((MulAction.stabilizer K x₀).map K.subtype : Subgroup G) : Set G) := by
    have hst_closed : IsClosed ((MulAction.stabilizer K x₀ : Subgroup K) : Set K) := by
      have hset : ((MulAction.stabilizer K x₀ : Subgroup K) : Set K) =
          (fun k : K ↦ k • x₀) ⁻¹' {x₀} := by ext k; exact MulAction.mem_stabilizer_iff
      rw [hset]
      exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
    exact (hst_closed.isCompact.image continuous_subtypeVal).isClosed
  obtain ⟨g, hg⟩ := Subgroup.isConjugate_trans (hA x₀ hq₀A) (Subgroup.isConjugate_symm (hA w hwA))
  have hmap_conj :
      MulAut.conj (k₀⁻¹ : G) • ((MulAction.stabilizer K w).map K.subtype) =
        (MulAut.conj k₀⁻¹ • MulAction.stabilizer K w).map K.subtype := by
    ext x
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨MulAut.conj k₀⁻¹ k, ⟨k, hk, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨(k : G), ⟨k, hk, rfl⟩, by simp⟩
  have hleG : MulAut.conj ((k₀⁻¹ : G) * g) • ((MulAction.stabilizer K x₀).map K.subtype) ≤
      ((MulAction.stabilizer K x₀).map K.subtype) := by
    rw [map_mul, mul_smul, hg, hmap_conj]
    exact Subgroup.map_mono hstab_w_le
  have heqG := eq_of_conj_le_closed_subgroup hG hH0_closed hleG
  rw [map_mul, mul_smul, hg, hmap_conj] at heqG
  exact Subgroup.isConjugate_trans ⟨k₀⁻¹, Subgroup.map_injective K.subtype_injective heqG⟩
    hconj_w₀_x₀

/-- On a preconnected subset `A ⊆ S / K` whose points all share a single global `G`-orbit type,
all points have `K`-conjugate stabilizers. -/
theorem isConjugate_stabilizer_of_isPreconnected_slice_orbitType
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G))
    {dK n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S]
    [MulAction K S] [ContMDiffSMul (𝓡 dK) (𝓡 n) ∞ K S]
    {A : Set (MulAction.orbitRel.Quotient K S)}
    {L₀ : Subgroup G}
    (hA : ∀ w : S, Quotient.mk (MulAction.orbitRel K S) w ∈ A →
      Subgroup.IsConjugate ((MulAction.stabilizer K w).map K.subtype) L₀)
    (hconn : IsPreconnected A)
    {w₁ w₂ : S}
    (hw₁ : Quotient.mk (MulAction.orbitRel K S) w₁ ∈ A)
    (hw₂ : Quotient.mk (MulAction.orbitRel K S) w₂ ∈ A) :
    Subgroup.IsConjugate (MulAction.stabilizer K w₂) (MulAction.stabilizer K w₁) := by
  have hloc := locallyConstant_slice_orbitType (dK := dK) (n := n) hG hK hA
  have hsame : ∀ {a b : S}, Quotient.mk (MulAction.orbitRel K S) a =
      Quotient.mk (MulAction.orbitRel K S) b →
      Subgroup.IsConjugate (MulAction.stabilizer K a) (MulAction.stabilizer K b) := by
    intro a b hab
    obtain ⟨k, hk⟩ := Quotient.exact hab
    have hsm : k • b = a := hk
    exact ⟨k⁻¹, by rw [← hsm, MulAction.stabilizer_smul_eq, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]⟩
  let P : MulAction.orbitRel.Quotient K S → Prop := fun q ↦
    ∀ w : S, Quotient.mk (MulAction.orbitRel K S) w = q →
      Subgroup.IsConjugate (MulAction.stabilizer K w) (MulAction.stabilizer K w₁)
  have hU : ∀ q₀ ∈ A, ∃ U : Set (MulAction.orbitRel.Quotient K S),
      IsOpen U ∧ q₀ ∈ U ∧ ∀ q ∈ A ∩ U, P q ↔ P q₀ := by
    intro q₀ hq₀
    obtain ⟨U, hU_open, hq₀U, hU_conj⟩ := hloc q₀ hq₀
    refine ⟨U, hU_open, hq₀U, fun q hq ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q₀
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    have hconj := hU_conj x₀ x hx₀ (hx ▸ hq)
    exact ⟨fun hPq y hy ↦ Subgroup.isConjugate_trans (hsame (hy.trans hx₀.symm))
        (Subgroup.isConjugate_trans (Subgroup.isConjugate_symm hconj) (hPq x hx)),
      fun hPq₀ y hy ↦ Subgroup.isConjugate_trans (hsame (hy.trans hx.symm))
        (Subgroup.isConjugate_trans hconj (hPq₀ x₀ hx₀))⟩
  let U₁ : Set (MulAction.orbitRel.Quotient K S) :=
    ⋃ (q ∈ A) (_ : P q), (hU q ‹_›).choose
  let U₂ : Set (MulAction.orbitRel.Quotient K S) :=
    ⋃ (q ∈ A) (_ : ¬ P q), (hU q ‹_›).choose
  have hU₁_open : IsOpen U₁ :=
    isOpen_iUnion fun q ↦ isOpen_iUnion fun hq ↦ isOpen_iUnion fun _ ↦ (hU q hq).choose_spec.1
  have hU₂_open : IsOpen U₂ :=
    isOpen_iUnion fun q ↦ isOpen_iUnion fun hq ↦ isOpen_iUnion fun _ ↦ (hU q hq).choose_spec.1
  have hcov : A ⊆ U₁ ∪ U₂ := fun q hq ↦ by
    by_cases hp : P q
    · exact Or.inl (mem_iUnion₂.mpr ⟨q, hq, mem_iUnion.mpr ⟨hp, (hU q hq).choose_spec.2.1⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨q, hq, mem_iUnion.mpr ⟨hp, (hU q hq).choose_spec.2.1⟩⟩)
  have hdisj : ¬ (A ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨q, hqA, hq1, hq2⟩
    rcases mem_iUnion₂.mp hq1 with ⟨q₁, hq₁A, hq1'⟩
    rcases mem_iUnion.mp hq1' with ⟨hPq₁, hq_in1⟩
    rcases mem_iUnion₂.mp hq2 with ⟨q₂, hq₂A, hq2'⟩
    rcases mem_iUnion.mp hq2' with ⟨hnPq₂, hq_in2⟩
    exact hnPq₂ (((hU q₂ hq₂A).choose_spec.2.2 q ⟨hqA, hq_in2⟩).mp
      (((hU q₁ hq₁A).choose_spec.2.2 q ⟨hqA, hq_in1⟩).mpr hPq₁))
  have hPw₁ : P (Quotient.mk (MulAction.orbitRel K S) w₁) := fun _ hy ↦ hsame hy
  have hne1 : (A ∩ U₁).Nonempty :=
    ⟨Quotient.mk _ w₁, hw₁,
      mem_iUnion₂.mpr ⟨_, hw₁, mem_iUnion.mpr ⟨hPw₁, (hU _ hw₁).choose_spec.2.1⟩⟩⟩
  by_contra hnot
  have hnPw₂ : ¬ P (Quotient.mk (MulAction.orbitRel K S) w₂) := fun hp ↦ hnot (hp w₂ rfl)
  have hne2 : (A ∩ U₂).Nonempty :=
    ⟨Quotient.mk _ w₂, hw₂,
      mem_iUnion₂.mpr ⟨_, hw₂, mem_iUnion.mpr ⟨hnPw₂, (hU _ hw₂).choose_spec.2.1⟩⟩⟩
  exact hdisj (hconn U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2)

end SubconjugacyAndLocalConstancy

/-! ### 5. Finiteness of orbit types on compact smooth `G`-manifolds -/

section FiniteOrbitTypes

/-- Helper transferring a finite orbit-type cover on the unit sphere `S(W)` of a linear slice
representation to a finite orbit-type cover of the swept slice tube `range (g, v) ↦ g • σ v`. -/
private theorem exists_finset_orbitTypes_in_slice_tube
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [MulAction G M]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {x : M} {m : ℕ} (hdimW : Module.finrank ℝ W = m + 1)
    {ε : ℝ} (hε : 0 < ε)
    (ρ : MulAction.stabilizer G x →* (W →L[ℝ] W))
    (hρ_cont : Continuous ρ) (hρ_norm : ∀ (k : MulAction.stabilizer G x) (w : W), ‖ρ k w‖ = ‖w‖)
    (σ : Metric.ball (0 : W) ε → M)
    (hσ_zero : ∀ v : Metric.ball (0 : W) ε, (v : W) = 0 → σ v = x)
    (hopen_swept : IsOpenMap (fun p : G × Metric.ball (0 : W) ε ↦ p.1 • σ p.2))
    (htube_iff : ∀ (g : G) (v : Metric.ball (0 : W) ε),
      g • σ v = σ v ↔ ∃ hg : g ∈ MulAction.stabilizer G x, ρ ⟨g, hg⟩ (v : W) = (v : W))
    (hGx_closed : IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G))
    (hsphere :
      let S := ULift.{v} (Metric.sphere (0 : W) 1)
      ∀ (dGx : ℕ)
        [ChartedSpace (EuclideanSpace ℝ (Fin dGx)) (MulAction.stabilizer G x)]
        [LieGroup (𝓡 dGx) ∞ (MulAction.stabilizer G x)]
        (actS : MulAction (MulAction.stabilizer G x) S)
        (csS : ChartedSpace (EuclideanSpace ℝ (Fin m)) S),
        let _ := actS; let _ := csS
        IsManifold (𝓡 m) ∞ S → T2Space S → CompactSpace S →
        ContMDiffSMul (𝓡 dGx) (𝓡 m) ∞ (MulAction.stabilizer G x) S →
        ∃ t : Finset (Subgroup (MulAction.stabilizer G x)),
          (∀ L ∈ t, IsClosed (L : Set (MulAction.stabilizer G x))) ∧
          ∀ u : S, ∃ L ∈ t,
            Subgroup.IsConjugate (MulAction.stabilizer (MulAction.stabilizer G x) u) L) :
    ∃ (U : Set M) (sx : Finset (Subgroup G)),
      IsOpen U ∧ x ∈ U ∧ (∀ K ∈ sx, IsClosed (K : Set G)) ∧
      ∀ y ∈ U, ∃ K ∈ sx, Subgroup.IsConjugate (MulAction.stabilizer G y) K := by
  classical
  let Gx : Subgroup G := MulAction.stabilizer G x
  let U : Set M := Set.range (fun p : G × Metric.ball (0 : W) ε ↦ p.1 • σ p.2)
  have hU_open : IsOpen U := by
    dsimp only [U]; rw [← Set.image_univ]; exact hopen_swept Set.univ isOpen_univ
  have hxU : x ∈ U := ⟨(1, ⟨0, Metric.mem_ball_self hε⟩), by
    simp [hσ_zero ⟨0, Metric.mem_ball_self hε⟩ rfl]⟩
  have _ : CompactSpace Gx := isCompact_iff_compactSpace.mp hGx_closed.isCompact
  obtain ⟨dGx, csGx, hLieGx, _⟩ := exists_smooth_closedSubgroup (d := d) Gx hGx_closed
  let _ := csGx; have _ : LieGroup (𝓡 dGx) ∞ Gx := hLieGx
  obtain ⟨actS, csS, hactS, hmanS, hT2S, hCompS, _, hsmulS⟩ :=
    exists_smooth_orthogonal_sphere_action.{u, v, _} (dK := dGx) hdimW ρ hρ_cont hρ_norm
  let _ := actS; let _ := csS
  obtain ⟨t, ht_closed, ht_cov⟩ := hsphere dGx actS csS hmanS hT2S hCompS hsmulS
  let sx : Finset (Subgroup G) := insert Gx (t.image (Subgroup.map Gx.subtype))
  refine ⟨U, sx, hU_open, hxU, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hKimg
    · exact hGx_closed
    · rcases Finset.mem_image.mp hKimg with ⟨L, hLt, rfl⟩
      exact ((ht_closed L hLt).isCompact.image continuous_subtypeVal).isClosed
  · rintro y ⟨⟨g, v⟩, rfl⟩
    dsimp only
    by_cases hv0 : (v : W) = 0
    · rw [hσ_zero v hv0, MulAction.stabilizer_smul_eq]
      exact ⟨Gx, Finset.mem_insert_self Gx _, ⟨g⁻¹, by simp [← mul_smul, Gx]⟩⟩
    · have hnorm_pos : 0 < ‖(v : W)‖ := norm_pos_iff.mpr hv0
      let u : ULift.{v} (Metric.sphere (0 : W) 1) :=
        ULift.up ⟨‖(v : W)‖⁻¹ • (v : W), by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']⟩
      obtain ⟨L, hLt, k, hk⟩ := ht_cov u
      refine ⟨L.map Gx.subtype,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨L, hLt, rfl⟩), ?_⟩
      have hstab_z : MulAction.stabilizer G (σ v) = (MulAction.stabilizer Gx u).map Gx.subtype := by
        ext h
        constructor
        · intro hh
          obtain ⟨hhx, hρv⟩ := (htube_iff h v).mp hh
          refine ⟨⟨h, hhx⟩, ULift.ext (Subtype.ext ?_), rfl⟩
          rw [hactS ⟨h, hhx⟩ u]; change ρ ⟨h, hhx⟩ (‖(v : W)‖⁻¹ • (v : W)) = _; rw [map_smul, hρv]
        · rintro ⟨⟨h, hhx⟩, hhu, rfl⟩
          refine (htube_iff h v).mpr ⟨hhx, ?_⟩
          have hval : (((⟨h, hhx⟩ : Gx) • u).down : W) = (u.down : W) :=
            congrArg (fun a ↦ (a.down : W)) hhu
          rw [hactS ⟨h, hhx⟩ u] at hval
          change ρ ⟨h, hhx⟩ (‖(v : W)‖⁻¹ • (v : W)) = ‖(v : W)‖⁻¹ • (v : W) at hval
          rw [map_smul] at hval
          exact smul_right_injective W (inv_ne_zero hnorm_pos.ne') hval
      have hconj_z : Subgroup.IsConjugate (MulAction.stabilizer G (σ v)) (L.map Gx.subtype) := by
        rw [hstab_z]; refine ⟨(k : G), ?_⟩; rw [← hk]; ext a
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨MulAut.conj k b, ⟨b, hb, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨(b : G), ⟨b, hb, rfl⟩, by simp⟩
      rw [MulAction.stabilizer_smul_eq]
      exact Subgroup.isConjugate_trans ⟨g⁻¹, by simp [← mul_smul]⟩ hconj_z

/-- Internal strong-induction formulation of orbit-type finiteness using `Finset (Subgroup G)`. -/
private theorem exists_finset_orbitTypes_of_compact_smooth_action :
    ∀ n : ℕ,
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
        (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (M : Type v) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M],
      ∃ s : Finset (Subgroup G),
        (∀ K ∈ s, IsClosed (K : Set G)) ∧
        ∀ x : M, ∃ K ∈ s, Subgroup.IsConjugate (MulAction.stabilizer G x) K := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ _ d _ _ M _ _ _ _ _ _ _
    have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
    have hstab_closed : ∀ x : M, IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G) := by
      intro x
      have hset : ((MulAction.stabilizer G x : Subgroup G) : Set G) =
          (fun g : G ↦ g • x) ⁻¹' {x} := by ext g; exact MulAction.mem_stabilizer_iff
      rw [hset]
      exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
    cases n with
    | zero =>
      have _ : DiscreteTopology M := by
        rw [discreteTopology_iff_isOpen_singleton]
        intro x
        have heq : ({x} : Set M) = (chartAt (EuclideanSpace ℝ (Fin 0)) x).source := by
          ext y
          constructor
          · rintro rfl; exact mem_chart_source _ _
          · intro hy
            exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
              (Subsingleton.elim _ _)
        exact heq ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
      have _ : Finite M := finite_of_compact_of_discrete
      let s : Finset (Subgroup G) :=
        (Set.finite_univ (α := M)).toFinset.image (fun x : M ↦ MulAction.stabilizer G x)
      refine ⟨s, ?_, fun x ↦ ⟨MulAction.stabilizer G x, Finset.mem_image.mpr
        ⟨x, (Set.finite_univ (α := M)).mem_toFinset.mpr (mem_univ x), rfl⟩,
        Subgroup.isConjugate_refl _⟩⟩
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨x, _, rfl⟩
      exact hstab_closed x
    | succ n' =>
      have _ : SecondCountableTopology M :=
        secondCountableTopology_of_compact_chartedSpace_euclidean (n := n' + 1)
      obtain ⟨g_met, hinv⟩ :=
        _root_.Manifold.exists_invariant_contMDiffRiemannianMetric (𝓡 d) (𝓡 (n' + 1)) G M
      let _ : Bundle.RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 (n' + 1)) y) :=
        ⟨g_met.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 (n' + 1)) ∞ (EuclideanSpace ℝ (Fin (n' + 1)))
          (fun y : M ↦ TangentSpace (𝓡 (n' + 1)) y) :=
        Bundle.instIsContMDiffRiemannianBundle g_met
      have hlocal : ∀ x : M, ∃ (U : Set M) (sx : Finset (Subgroup G)),
          IsOpen U ∧ x ∈ U ∧ (∀ K ∈ sx, IsClosed (K : Set G)) ∧
          ∀ y ∈ U, ∃ K ∈ sx, Subgroup.IsConjugate (MulAction.stabilizer G y) K := by
        intro x
        obtain ⟨ε, hε, _, hopen_swept, _, htube_iff⟩ :=
          _root_.Manifold.exists_riemannian_slice_ball (𝓡 d) (𝓡 (n' + 1)) G hinv x
        let W := (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 (n' + 1)) G x)ᗮ
        have hdimW_le : Module.finrank ℝ W ≤ n' + 1 := by
          have h1 := Submodule.finrank_le W
          have h2 : Module.finrank ℝ (TangentSpace (𝓡 (n' + 1)) x) = n' + 1 :=
            finrank_euclideanSpace_fin
          omega
        rcases hdimW : Module.finrank ℝ W with _ | m
        · let U : Set M := Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 (n' + 1)) G x ε)
          have hU_open : IsOpen U := by
            dsimp only [U]; rw [← Set.image_univ]; exact hopen_swept Set.univ isOpen_univ
          have hxU : x ∈ U := ⟨(1, ⟨0, Metric.mem_ball_self hε⟩), by
            simp [_root_.Manifold.sweptExpSliceMap_apply]⟩
          refine ⟨U, {MulAction.stabilizer G x}, hU_open, hxU,
            fun K hK ↦ Finset.mem_singleton.mp hK ▸ hstab_closed x, ?_⟩
          rintro y ⟨⟨g, v⟩, rfl⟩
          have _ : Subsingleton W := Module.finrank_zero_iff.mp hdimW
          have hv0 : (v : W) = 0 := Subsingleton.elim _ _
          have hy_eq : _root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 (n' + 1)) G x ε (g, v) =
              g • x := by rw [_root_.Manifold.sweptExpSliceMap_apply, hv0]; simp
          rw [hy_eq, MulAction.stabilizer_smul_eq]
          exact ⟨MulAction.stabilizer G x, Finset.mem_singleton_self _, ⟨g⁻¹, by simp [← mul_smul]⟩⟩
        · have hm_lt : m < n' + 1 := by omega
          have _ : CompactSpace (MulAction.stabilizer G x) :=
            isCompact_iff_compactSpace.mp (hstab_closed x).isCompact
          exact exists_finset_orbitTypes_in_slice_tube (d := d) (W := W) (x := x) hdimW hε
            (_root_.Manifold.orthogonalSubrepresentation (𝓡 d) (𝓡 (n' + 1)) G x hinv)
            (_root_.Manifold.continuous_orthogonalSubrepresentation (𝓡 d) (𝓡 (n' + 1)) G x hinv)
            (_root_.Manifold.norm_orthogonalSubrepresentation_apply (𝓡 d) (𝓡 (n' + 1)) G x hinv)
            (fun v ↦ TauCeti.Manifold.riemannianExp (𝓡 (n' + 1)) M x
              ((v : W) : TangentSpace (𝓡 (n' + 1)) x))
            (fun v hv ↦ by simp [hv]) hopen_swept (fun g v ↦ htube_iff g v v) (hstab_closed x)
            fun dGx _ _ actS csS hmanS hT2S hCompS hsmulS ↦ by
              let _ := actS; let _ := csS
              exact ih m hm_lt (MulAction.stabilizer G x) dGx _
      choose U sx hU_open hxU hsx_closed hU_cov using hlocal
      obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
        fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
      refine ⟨F.biUnion sx, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_biUnion.mp hK with ⟨x, _, hKx⟩
        exact hsx_closed x K hKx
      · intro y
        rcases mem_iUnion₂.mp (hF_cov (mem_univ y)) with ⟨x, hxF, hyUx⟩
        obtain ⟨K, hKx, hconj⟩ := hU_cov x y hyUx
        exact ⟨K, Finset.mem_biUnion.mpr ⟨x, hxF, hKx⟩, hconj⟩

/-- **Finiteness of orbit types on a compact smooth `G`-manifold.** Every smooth action of a
compact Hausdorff finite-dimensional smooth real Lie group `G` on a compact Hausdorff boundaryless
finite-dimensional smooth manifold `M` has finitely many orbit types, represented by closed
subgroups of `G`. -/
theorem finite_orbitTypes_of_compact_smooth_action
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M] :
    ∃ (r : ℕ) (K : Fin r → Subgroup G),
      (∀ j, IsClosed (K j : Set G)) ∧
      ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K j) := by
  obtain ⟨s, hs_closed, hs_cov⟩ :=
    exists_finset_orbitTypes_of_compact_smooth_action n G d M
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun j ↦ (e.symm j : Subgroup G), fun j ↦ hs_closed _
      (e.symm j).property, fun x ↦ ?_⟩
  obtain ⟨K, hKs, hconj⟩ := hs_cov x
  exact ⟨e ⟨K, hKs⟩, by simpa [e.symm_apply_apply] using hconj⟩

end FiniteOrbitTypes

/-! ### 6. Fixed-orthogonal splitting and radial-sphere decomposition of a slice ball -/

section SliceOrbitRadialDecomposition

/-- The `K`-fixed linear subspace `W^K = {w ∈ W | ∀ k : K, k • w = w}`. -/
@[expose] def fixedSubspace (K W : Type*) [Group K] [AddCommMonoid W] [Module ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W] : Submodule ℝ W where
  carrier := {w : W | ∀ k : K, k • w = w}
  add_mem' {u v} hu hv k := by rw [smul_add, hu k, hv k]
  zero_mem' k := smul_zero k
  smul_mem' r {w} hw k := by rw [← smul_comm, hw k]

/-- Membership characterization of `fixedSubspace K W`. -/
theorem mem_fixedSubspace_iff {K W : Type*} [Group K] [AddCommMonoid W] [Module ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W] {w : W} :
    w ∈ fixedSubspace K W ↔ ∀ k : K, k • w = w :=
  Iff.rfl

/-- Any norm-preserving `ℝ`-linear `K`-action preserves the real inner product. -/
theorem inner_smul_smul_of_norm_eq {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [DistribMulAction K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (k : K) (u v : W) :
    inner ℝ (k • u) (k • v) = inner ℝ u v := by
  have h1 := congrArg (fun t : ℝ ↦ t ^ 2) (hnorm k (u + v))
  rw [smul_add, norm_add_sq_real, norm_add_sq_real, hnorm k u, hnorm k v] at h1
  linarith

/-- The orthogonal complement `(fixedSubspace K W)ᗮ` is `K`-invariant. -/
theorem smul_mem_fixedSubspace_orthogonal {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (k : K) {v : W}
    (hv : v ∈ (fixedSubspace K W)ᗮ) :
    k • v ∈ (fixedSubspace K W)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← inner_smul_smul_of_norm_eq hnorm k⁻¹ u (k • v), inv_smul_smul, hu k⁻¹]
  exact hv u hu

/-- `0` is the unique `K`-fixed vector in `(fixedSubspace K W)ᗮ`. -/
theorem eq_zero_of_mem_fixedSubspace_orthogonal_of_fixed {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    {v : W} (hv : v ∈ (fixedSubspace K W)ᗮ) (hfix : ∀ k : K, k • v = v) :
    v = 0 := by
  have hmem : v ∈ fixedSubspace K W ⊓ (fixedSubspace K W)ᗮ := ⟨hfix, hv⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hmem
  exact hmem

/-- Orthogonal projection onto `fixedSubspace K W` is `K`-invariant. -/
theorem orthogonalProjectionOnto_fixedSubspace_smul {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (k : K) (w : W) :
    (fixedSubspace K W).orthogonalProjectionOnto (k • w) =
      (fixedSubspace K W).orthogonalProjectionOnto w := by
  have hdecomp : w = ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
      ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) :=
    (Submodule.starProjection_add_starProjection_orthogonal (K := fixedSubspace K W) w).symm
  have hkw : k • w = ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
      k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) := by
    conv_lhs => rw [hdecomp]
    rw [smul_add, ((fixedSubspace K W).orthogonalProjectionOnto w).property k]
  rw [hkw, map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ((fixedSubspace K W).orthogonalProjectionOnto w),
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      (smul_mem_fixedSubspace_orthogonal hnorm k
        ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w).property),
    add_zero]

/-- Orthogonal projection onto `(fixedSubspace K W)ᗮ` is `K`-equivariant. -/
theorem orthogonalProjectionOnto_fixedSubspace_orthogonal_smul {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (k : K) (w : W) :
    ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • w) : W) =
      k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) := by
  have h1 := Submodule.starProjection_add_starProjection_orthogonal
    (K := fixedSubspace K W) (k • w)
  have h2 := Submodule.starProjection_add_starProjection_orthogonal
    (K := fixedSubspace K W) w
  simp only [Submodule.starProjection_apply] at h1 h2
  have hfix := congrArg Subtype.val (orthogonalProjectionOnto_fixedSubspace_smul hnorm k w)
  have hkw : k • w = ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
      k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) := by
    conv_lhs => rw [← h2]
    rw [smul_add, ((fixedSubspace K W).orthogonalProjectionOnto w).property k]
  have h1' : ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
      ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • w) : W) =
      ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
      k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) :=
    calc ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
          ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • w) : W)
      _ = ((fixedSubspace K W).orthogonalProjectionOnto (k • w) : W) +
          ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • w) : W) := by rw [hfix]
      _ = k • w := h1
      _ = ((fixedSubspace K W).orthogonalProjectionOnto w : W) +
          k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto w : W) := hkw
  exact add_left_cancel h1'

/-- Induced `K`-action on an open ball `Metric.ball (0 : W) ε` for a norm-preserving linear
action. -/
@[expose, instance_reducible] def ballMulAction {K W : Type*} [Group K] [NormedAddCommGroup W]
    [DistribMulAction K W] (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (ε : ℝ) :
    MulAction K (Metric.ball (0 : W) ε) where
  smul k u := ⟨k • (u : W), by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact mem_ball_zero_iff.mp u.property⟩
  one_smul u := Subtype.ext (one_smul K (u : W))
  mul_smul k₁ k₂ u := Subtype.ext (mul_smul k₁ k₂ (u : W))

@[simp]
theorem coe_ballMulAction_smul {K W : Type*} [Group K] [NormedAddCommGroup W]
    [DistribMulAction K W] (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (ε : ℝ)
    (k : K) (u : Metric.ball (0 : W) ε) :
    ((@SMul.smul K _ (ballMulAction hnorm ε).toSMul k u : Metric.ball (0 : W) ε) : W) =
      k • (u : W) :=
  rfl

/-- Induced `K`-action on the unit sphere `Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1`. -/
@[expose, instance_reducible] def orthogonalSphereMulAction {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) :
    MulAction K (Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) where
  smul k u := ⟨⟨k • (u.val : W), smul_mem_fixedSubspace_orthogonal hnorm k u.val.property⟩, by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖k • (u.val : W)‖ = 1
    rw [hnorm]
    exact mem_sphere_zero_iff_norm.mp u.property⟩
  one_smul u := Subtype.ext (Subtype.ext (one_smul K (u.val : W)))
  mul_smul k₁ k₂ u := Subtype.ext (Subtype.ext (mul_smul k₁ k₂ (u.val : W)))

@[simp]
theorem coe_orthogonalSphereMulAction_smul {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖)
    (k : K) (u : Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) :
    (((@SMul.smul K _ (orthogonalSphereMulAction hnorm).toSMul k u :
      Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) : (fixedSubspace K W)ᗮ) : W) =
      k • (u.val : W) :=
  rfl

/-- The stabilizer in `ballMulAction` coincides with the ambient stabilizer in `W`. -/
theorem stabilizer_ballMulAction_eq {K W : Type*} [Group K] [NormedAddCommGroup W]
    [DistribMulAction K W] (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (ε : ℝ)
    (u : Metric.ball (0 : W) ε) :
    @MulAction.stabilizer K _ _ (ballMulAction hnorm ε) u = MulAction.stabilizer K (u : W) := by
  ext k
  change (@SMul.smul K _ (ballMulAction hnorm ε).toSMul k u = u) ↔ k • (u : W) = (u : W)
  exact Subtype.ext_iff

/-- Normalization of a nonzero vector lies on the unit sphere. -/
theorem inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hx]

/-- **Fixed-orthogonal radial-sphere decomposition** of the orbit space of a slice ball
`Metric.ball (0 : W) ε / K`. -/
structure SliceOrbitRadialDecomp (K W : Type*) [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) (ε : ℝ) where
  /-- Continuous projection of an orbit in `B_ε(W) / K` onto `W^K`. -/
  fixedProj :
    @MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε) _ (ballMulAction hnorm ε) →
      fixedSubspace K W
  /-- Continuous radial norm of the `(W^K)ᗮ`-component on `B_ε(W) / K`. -/
  radialNorm :
    @MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε) _ (ballMulAction hnorm ε) → ℝ
  /-- Continuous unit-direction map on `{q | 0 < radialNorm q}` into `S((W^K)ᗮ) / K`. -/
  unitDir :
    {q : @MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε) _ (ballMulAction hnorm ε) //
        0 < radialNorm q} →
      @MulAction.orbitRel.Quotient K (Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) _
        (orthogonalSphereMulAction hnorm)
  /-- Continuity of `fixedProj`. -/
  continuous_fixedProj : Continuous fixedProj
  /-- Continuity of `radialNorm`. -/
  continuous_radialNorm : Continuous radialNorm
  /-- Continuity of `unitDir`. -/
  continuous_unitDir : Continuous unitDir
  /-- Formula for `fixedProj` on orbit classes. -/
  fixedProj_mk : ∀ w : Metric.ball (0 : W) ε,
    fixedProj (Quotient.mk (@MulAction.orbitRel K _ _ (ballMulAction hnorm ε)) w) =
      (fixedSubspace K W).orthogonalProjectionOnto (w : W)
  /-- Formula for `radialNorm` on orbit classes. -/
  radialNorm_mk : ∀ w : Metric.ball (0 : W) ε,
    radialNorm (Quotient.mk (@MulAction.orbitRel K _ _ (ballMulAction hnorm ε)) w) =
      ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖
  /-- Nonnegativity of `radialNorm`. -/
  radialNorm_nonneg : ∀ q, 0 ≤ radialNorm q
  /-- Pythagorean strict inequality `‖fixedProj q‖^2 + (radialNorm q)^2 < ε^2`. -/
  norm_sq_add_radialNorm_sq_lt : ∀ q,
    ‖(fixedProj q : W)‖ ^ 2 + (radialNorm q) ^ 2 < ε ^ 2
  /-- Vanishing of `radialNorm` characterizes `K`-fixed points. -/
  radialNorm_eq_zero_iff : ∀ w : Metric.ball (0 : W) ε,
    radialNorm (Quotient.mk (@MulAction.orbitRel K _ _ (ballMulAction hnorm ε)) w) = 0 ↔
      MulAction.stabilizer K (w : W) = ⊤
  /-- Formula for `unitDir` on nonzero-radial orbit classes. -/
  unitDir_mk : ∀ (w : Metric.ball (0 : W) ε)
    (hw : 0 < radialNorm (Quotient.mk (@MulAction.orbitRel K _ _ (ballMulAction hnorm ε)) w)),
    unitDir ⟨Quotient.mk _ w, hw⟩ =
      Quotient.mk (@MulAction.orbitRel K _ _ (orthogonalSphereMulAction hnorm))
        ⟨‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖⁻¹ •
            (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W),
          inv_norm_smul_mem_sphere (radialNorm_mk w ▸ hw).ne'⟩
  /-- Normalized orthogonal projection preserves exact `K`-stabilizers. -/
  stabilizer_unitDir_eq : ∀ (w : Metric.ball (0 : W) ε)
    (hw : ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖ ≠ 0),
    @MulAction.stabilizer K (Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) _
      (orthogonalSphereMulAction hnorm)
      ⟨‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖⁻¹ •
          (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W),
        inv_norm_smul_mem_sphere hw⟩ =
      MulAction.stabilizer K (w : W)

/-- **Fixed-orthogonal splitting and radial-sphere decomposition of a slice ball.** Constructs
the continuous fixed-subspace projection `fixedProj`, radial norm `radialNorm`, and
stabilizer-preserving unit direction `unitDir` on `Metric.ball (0 : W) ε / K`. -/
def sliceOrbitRadialDecomp {K W : Type*} [Group K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W] [ContinuousConstSMul K W]
    (hnorm : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) {ε : ℝ} (_hε : 0 < ε) :
    SliceOrbitRadialDecomp K W hnorm ε := by
  let _ : MulAction K (Metric.ball (0 : W) ε) := ballMulAction hnorm ε
  let _ : ContinuousConstSMul K (Metric.ball (0 : W) ε) :=
    ⟨fun k ↦ Continuous.subtype_mk ((continuous_const_smul k).comp continuous_subtypeVal) _⟩
  let relB := @MulAction.orbitRel K (Metric.ball (0 : W) ε) _ (ballMulAction hnorm ε)
  let relS := @MulAction.orbitRel K (Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1) _
    (orthogonalSphereMulAction hnorm)
  let πB : Metric.ball (0 : W) ε → Quotient relB := Quotient.mk relB
  let πS : Metric.sphere (0 : (fixedSubspace K W)ᗮ) 1 → Quotient relS := Quotient.mk relS
  let aFun : Quotient relB → fixedSubspace K W :=
    Quotient.lift (fun w : Metric.ball (0 : W) ε ↦
      (fixedSubspace K W).orthogonalProjectionOnto (w : W)) fun w₁ w₂ ⟨k, hk⟩ ↦ by
      have hk' : k • (w₂ : W) = (w₁ : W) := congrArg Subtype.val hk
      rw [← hk', orthogonalProjectionOnto_fixedSubspace_smul hnorm k (w₂ : W)]
  have ha_cont : Continuous aFun :=
    continuous_quot_lift _
      ((fixedSubspace K W).orthogonalProjectionOnto.continuous.comp continuous_subtypeVal)
  let rFun : Quotient relB → ℝ :=
    Quotient.lift (fun w : Metric.ball (0 : W) ε ↦
      ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖) fun w₁ w₂ ⟨k, hk⟩ ↦ by
      have hk' : k • (w₂ : W) = (w₁ : W) := congrArg Subtype.val hk
      rw [← hk']
      change ‖((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • (w₂ : W)) : W)‖ =
        ‖((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₂ : W) : W)‖
      rw [orthogonalProjectionOnto_fixedSubspace_orthogonal_smul hnorm k (w₂ : W), hnorm]
  have hr_cont : Continuous rFun :=
    continuous_quot_lift _
      (continuous_norm.comp
        ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto.continuous.comp continuous_subtypeVal))
  let U : Set (Quotient relB) := {q | 0 < rFun q}
  have hV_open : IsOpen (πB ⁻¹' U) :=
    (isOpen_lt continuous_const hr_cont).preimage continuous_quotient_mk'
  let fRestr : (πB ⁻¹' U) → U := fun w ↦ ⟨πB w.val, w.property⟩
  have hfRestr_openQuot : IsOpenQuotientMap fRestr := by
    refine ⟨?_, Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtypeVal) _, ?_⟩
    · rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      exact ⟨⟨w, hq⟩, rfl⟩
    · intro O hO
      have himg_Q : IsOpen (πB '' (Subtype.val '' O)) :=
        MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hV_open.isOpenMap_subtypeVal O hO)
      have heq : fRestr '' O = Subtype.val ⁻¹' (πB '' (Subtype.val '' O)) := by
        ext ⟨q, hq⟩
        simp only [mem_image, mem_preimage, fRestr]
        constructor
        · rintro ⟨⟨w, hwV⟩, hwO, hqw⟩
          exact ⟨w, ⟨⟨w, hwV⟩, hwO, rfl⟩, congrArg Subtype.val hqw⟩
        · rintro ⟨_, ⟨⟨w', hw'V⟩, hw'O, rfl⟩, hqw⟩
          exact ⟨⟨w', hw'V⟩, hw'O, Subtype.ext hqw⟩
      exact heq ▸ himg_Q.preimage continuous_subtypeVal
  let dirV : (πB ⁻¹' U) → Quotient relS := fun w ↦
    πS ⟨‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W)‖⁻¹ •
        (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W),
      inv_norm_smul_mem_sphere
        (show 0 < ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W)‖ from w.property).ne'⟩
  have hdirV_cont : Continuous dirV := by
    have hproj : Continuous (fun w : (πB ⁻¹' U) ↦
        (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W)) :=
      (fixedSubspace K W)ᗮ.orthogonalProjectionOnto.continuous.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)
    have hinv : Continuous (fun w : (πB ⁻¹' U) ↦
        ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W)‖⁻¹) :=
      (continuous_norm.comp hproj).inv₀ fun w ↦
        (show 0 < ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w.val : W)‖ from w.property).ne'
    exact continuous_quotient_mk'.comp (Continuous.subtype_mk (hinv.smul hproj) _)
  have hdirV_inv : ∀ w₁ w₂ : (πB ⁻¹' U), fRestr w₁ = fRestr w₂ → dirV w₁ = dirV w₂ := by
    intro w₁ w₂ h
    obtain ⟨k, hk⟩ := Quotient.exact (congrArg Subtype.val h)
    have hk' : k • (w₂.val : W) = (w₁.val : W) := congrArg Subtype.val hk
    apply Quotient.sound
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    change k • ((‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₂.val : W)‖⁻¹ •
        (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₂.val : W) : (fixedSubspace K W)ᗮ) : W) =
      ((‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₁.val : W)‖⁻¹ •
        (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₁.val : W) : (fixedSubspace K W)ᗮ) : W)
    have hnorm_eq :
        ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₁.val : W)‖ =
          ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₂.val : W)‖ := by
      rw [← hk']
      change ‖((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (k • (w₂.val : W)) : W)‖ =
        ‖((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w₂.val : W) : W)‖
      rw [orthogonalProjectionOnto_fixedSubspace_orthogonal_smul hnorm k (w₂.val : W), hnorm]
    rw [Submodule.coe_smul, Submodule.coe_smul, ← smul_comm, hnorm_eq, ← hk',
      orthogonalProjectionOnto_fixedSubspace_orthogonal_smul hnorm k (w₂.val : W)]
  let pHat : U → Quotient relS := fun q ↦ dirV (hfRestr_openQuot.surjective q).choose
  have hpHat_comp : ∀ w : (πB ⁻¹' U), pHat (fRestr w) = dirV w := fun w ↦
    hdirV_inv _ w (hfRestr_openQuot.surjective (fRestr w)).choose_spec
  have hpHat_cont : Continuous pHat := by
    rw [hfRestr_openQuot.isQuotientMap.continuous_iff]
    exact (funext hpHat_comp : pHat ∘ fRestr = dirV) ▸ hdirV_cont
  refine
    { fixedProj := aFun, radialNorm := rFun, unitDir := pHat
      continuous_fixedProj := ha_cont, continuous_radialNorm := hr_cont
      continuous_unitDir := hpHat_cont, fixedProj_mk := fun _ ↦ rfl
      radialNorm_mk := fun _ ↦ rfl, radialNorm_nonneg := Quotient.ind fun _ ↦ norm_nonneg _
      norm_sq_add_radialNorm_sq_lt := Quotient.ind fun w ↦ ?_
      radialNorm_eq_zero_iff := fun w ↦ ?_
      unitDir_mk := fun w hw ↦ hpHat_comp ⟨w, hw⟩, stabilizer_unitDir_eq := fun w hw ↦ ?_ }
  · have hpyth := Submodule.norm_sq_eq_add_norm_sq_projection (w : W) (fixedSubspace K W)
    change ‖((fixedSubspace K W).orthogonalProjectionOnto (w : W) : W)‖ ^ 2 +
      ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖ ^ 2 < ε ^ 2
    rw [Submodule.norm_coe, ← hpyth]
    exact sq_lt_sq' (by linarith [norm_nonneg (w : W), mem_ball_zero_iff.mp w.property])
      (mem_ball_zero_iff.mp w.property)
  · change ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖ = 0 ↔
      MulAction.stabilizer K (w : W) = ⊤
    rw [norm_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal, mem_fixedSubspace_iff]
    exact ⟨fun hfix ↦ by ext k; simp [MulAction.mem_stabilizer_iff, hfix k],
      fun htop k ↦ show k ∈ MulAction.stabilizer K (w : W) from htop ▸ Subgroup.mem_top k⟩
  · ext k
    simp only [MulAction.mem_stabilizer_iff]
    change (@SMul.smul K _ (orthogonalSphereMulAction hnorm).toSMul k
        ⟨‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖⁻¹ •
            (fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W), _⟩ = _) ↔
      k • (w : W) = (w : W)
    rw [Subtype.ext_iff, Subtype.ext_iff, coe_orthogonalSphereMulAction_smul,
      Submodule.coe_smul, ← smul_comm]
    have hsmul_iff :
        ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖⁻¹ •
            (k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W) : W)) =
          ‖(fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W)‖⁻¹ •
            ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W) : W) ↔
        k • ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W) : W) =
          ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W) : W) :=
      ⟨fun h ↦ smul_right_injective W (inv_ne_zero hw) h, fun h ↦ congrArg _ h⟩
    rw [hsmul_iff]
    have hdecomp : (w : W) = ((fixedSubspace K W).orthogonalProjectionOnto (w : W) : W) +
        ((fixedSubspace K W)ᗮ.orthogonalProjectionOnto (w : W) : W) :=
      (Submodule.starProjection_add_starProjection_orthogonal
        (K := fixedSubspace K W) (w : W)).symm
    exact ⟨fun hk ↦ by
        conv_lhs => rw [hdecomp]
        rw [smul_add, ((fixedSubspace K W).orthogonalProjectionOnto
            (w : W)).property k, hk, ← hdecomp],
      fun hk ↦ by
        rw [← orthogonalProjectionOnto_fixedSubspace_orthogonal_smul hnorm k (w : W), hk]⟩

end SliceOrbitRadialDecomposition

end PaperLib.Manifold
