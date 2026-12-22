module

public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangleEnergy
public import PaperLib.Geometry.EuclideanConeSurface.EquilateralMetric
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Marked Polyhedral Metrics and Geodesic Delaunay Triangulations

This module develops marked Euclidean polyhedral metrics on surfaces `(S, embed)` over
`TauCeti.EuclideanConeSurface` and `PaperLib.RibbonGraph`, their positive rescalings and
pullbacks, orientation-preserving marked isometries (homotopic to `id` relative to
`Set.range embed`), open-edge and open-face flat-chart realizations, and geodesic Delaunay
triangulations.

## Main declarations

- `DiscreteConformal.PolyhedralMetric`
- `DiscreteConformal.PolyhedralMetric.vertexConeAngle`
- `DiscreteConformal.PolyhedralMetric.vertexCurvature`
- `DiscreteConformal.PolyhedralMetric.scale`
- `DiscreteConformal.PolyhedralMetric.comapHomeomorph`
- `DiscreteConformal.IsMarkedIsometric`
- `DiscreteConformal.two_card_edge_eq_three_card_face`
- `DiscreteConformal.two_eulerChar_eq_two_card_vert_sub_card_face`
- `DiscreteConformal.GeodesicTriangulation`
- `DiscreteConformal.GeodesicTriangulation.IsDelaunay`
- `DiscreteConformal.GeodesicTriangulation.IsAdmissible`
- `PaperLib.DiscreteConformal.openFaceSimplex`
- `PaperLib.DiscreteConformal.triFacePoint`
- `PaperLib.DiscreteConformal.triEuclidVert`
- `PaperLib.DiscreteConformal.triEuclidPoint`
- `PaperLib.DiscreteConformal.OpenFaceFlatRealization`
- `PaperLib.DiscreteConformal.IsFaceOrientationPreserving`
- `PaperLib.DiscreteConformal.IsFaceOrientationReversing`

## References

- X. Gu, F. Luo, J. Sun, and T. Wu, *A discrete uniformization theorem for polyhedral surfaces*,
  J. Differential Geom. **109** (2018), no. 2, 223–256.
* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Metric Real Set TopologicalSpace Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace DiscreteConformal

/-! ### Part 1: Marked Polyhedral Metrics, Scaling, Pullbacks, and Marked Isometries -/

/-- A **polyhedral metric** on a topological surface `S` with marked vertex embedding
`embed : V ↪ S`: a complex $1$-manifold structure together with a `TauCeti.EuclideanConeSurface`
whose singular cone set is contained in `Set.range embed`. -/
structure PolyhedralMetric (S : Type) [TopologicalSpace S] {V : Type*}
    (embed : V ↪ S) where
  /-- Complex coordinate atlas on `S`. -/
  chartedSpace : ChartedSpace ℂ S
  /-- Complex $1$-manifold structure on `S`. -/
  isManifold :
    let _ := chartedSpace
    IsManifold 𝓘(ℂ) 1 S
  /-- Underlying Euclidean cone surface structure on `S`. -/
  coneSurface :
    let _ := chartedSpace
    have _ := isManifold
    TauCeti.EuclideanConeSurface S
  /-- Every conical singularity (`ω_p ≠ 2π`) lies in the marked vertex set `Set.range embed`. -/
  coneSet_subset_range :
    let _ := chartedSpace
    have _ := isManifold
    (coneSurface.coneSet : Set S) ⊆ Set.range embed

namespace PolyhedralMetric

section Basic

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}

/-- Singular cone set `Σ_g ⊆ S` of a polyhedral metric `g`. -/
@[expose] def coneSet (g : PolyhedralMetric S embed) : Finset S :=
  let _ := g.chartedSpace
  have _ := g.isManifold
  g.coneSurface.coneSet

/-- Definitional unfolding of `PolyhedralMetric.coneSet`. -/
theorem coneSet_def (g : PolyhedralMetric S embed) :
    g.coneSet =
      (let _ := g.chartedSpace; have _ := g.isManifold; g.coneSurface.coneSet) := by rfl

/-- Punctured smooth locus `{x : S // x ∉ g.coneSet}` of a polyhedral metric `g`. -/
abbrev SmoothLocus (g : PolyhedralMetric S embed) : Type :=
  {x : S // x ∉ g.coneSet}

/-- Flat `(EuclideanMotion2D, ℂ)`-charted space on `g.SmoothLocus`. -/
@[expose, instance_reducible]
def flatAtlas (g : PolyhedralMetric S embed) : ChartedSpace ℂ g.SmoothLocus :=
  let _ := g.chartedSpace
  have _ := g.isManifold
  g.coneSurface.flatAtlas

/-- Flat chart `chartAt ℂ x` of `g.flatAtlas` at `x : g.SmoothLocus`. -/
@[expose] def flatChartAt (g : PolyhedralMetric S embed) (x : g.SmoothLocus) :
    OpenPartialHomeomorph g.SmoothLocus ℂ :=
  let _ := g.flatAtlas
  chartAt ℂ x

/-- Pointwise cone angle `ω_p(g) > 0` at `p : S`. -/
def coneAngle (g : PolyhedralMetric S embed) (p : S) : ℝ :=
  let _ := g.chartedSpace
  have _ := g.isManifold
  g.coneSurface.coneAngle p

/-- Definitional unfolding of `PolyhedralMetric.coneAngle`. -/
theorem coneAngle_def (g : PolyhedralMetric S embed) (p : S) :
    g.coneAngle p =
      (let _ := g.chartedSpace; have _ := g.isManifold; g.coneSurface.coneAngle p) := by rfl

/-- Cone angle at marked vertex `v : V`: `ω_v(g) = g.coneAngle (embed v)`. -/
def vertexConeAngle (g : PolyhedralMetric S embed) (v : V) : ℝ :=
  g.coneAngle (embed v)

/-- Definitional unfolding of `PolyhedralMetric.vertexConeAngle`. -/
@[grind =]
theorem vertexConeAngle_def (g : PolyhedralMetric S embed) (v : V) :
    g.vertexConeAngle v = g.coneAngle (embed v) := by rfl

/-- Every marked vertex has strictly positive cone angle. -/
theorem vertexConeAngle_pos (g : PolyhedralMetric S embed) (v : V) :
    0 < g.vertexConeAngle v := by
  let _ := g.chartedSpace
  have _ := g.isManifold
  exact g.coneSurface.coneAngle_pos (embed v)

/-- Discrete Gaussian curvature (angle defect) at marked vertex `v : V`:
`K_v(g) = 2π - ω_v(g)`. -/
def vertexCurvature (g : PolyhedralMetric S embed) (v : V) : ℝ :=
  2 * Real.pi - g.vertexConeAngle v

/-- Definitional unfolding of `PolyhedralMetric.vertexCurvature`. -/
theorem vertexCurvature_def (g : PolyhedralMetric S embed) (v : V) :
    g.vertexCurvature v = 2 * Real.pi - g.vertexConeAngle v := by rfl

/-- `g.vertexCurvature v` agrees with `EuclideanConeSurface.curvature` at `embed v`. -/
theorem vertexCurvature_eq_curvature (g : PolyhedralMetric S embed) (v : V) :
    g.vertexCurvature v =
      (let _ := g.chartedSpace; have _ := g.isManifold; g.coneSurface.curvature (embed v)) := by
  let _ := g.chartedSpace; have _ := g.isManifold
  rw [vertexCurvature_def, vertexConeAngle_def, coneAngle_def,
    TauCeti.EuclideanConeSurface.curvature_def]

/-- Discrete Gaussian curvature at every marked vertex is strictly less than `2π`. -/
theorem vertexCurvature_lt_two_pi (g : PolyhedralMetric S embed) (v : V) :
    g.vertexCurvature v < 2 * Real.pi := by
  rw [vertexCurvature_def]; linarith [g.vertexConeAngle_pos v]

/-- Summing `g.vertexCurvature` over a finite marked set `V` recovers `totalCurvature` of the
underlying `EuclideanConeSurface` (regular marked vertices have vanishing curvature). -/
theorem sum_vertexCurvature_eq_totalCurvature [Fintype V] (g : PolyhedralMetric S embed) :
    ∑ v : V, g.vertexCurvature v =
      (let _ := g.chartedSpace; have _ := g.isManifold; g.coneSurface.totalCurvature) := by
  let _ := g.chartedSpace; have _ := g.isManifold; classical
  rw [TauCeti.EuclideanConeSurface.totalCurvature_def]
  have hsub : g.coneSurface.coneSet ⊆ Finset.univ.image embed := fun p hp ↦
    let ⟨v, hv⟩ := g.coneSet_subset_range hp
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
  have himg : ∑ p ∈ Finset.univ.image embed, g.coneSurface.curvature p =
      ∑ v : V, g.vertexCurvature v := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ embed.injective h]
    exact Finset.sum_congr rfl fun v _ ↦ (g.vertexCurvature_eq_curvature v).symm
  rw [← himg]
  exact (Finset.sum_subset hsub fun p _ hp_not ↦
    TauCeti.EuclideanConeSurface.curvature_of_not_mem g.coneSurface hp_not).symm

/-! #### Positive Scalar Rescaling `PolyhedralMetric.scale` -/

private theorem hasGroupoid_scaleFlatChartedSpace {X : Type*} [TopologicalSpace X]
    (cs : ChartedSpace ℂ X)
    (hgrp :
      let _ := cs
      HasGroupoid X (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ))
    (c : ℝ) (hc : 0 < c) :
    let _ := @Homeomorph.chartedSpaceComp ℂ _ ℂ _
      (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')) X _ cs
    HasGroupoid X (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hgrp' := (let _ := cs; TauCeti.hasGroupoid_smulGroupoid_iff.mp hgrp)
  let Φ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (c : ℂ) hc0
  let _ := @Homeomorph.chartedSpaceComp ℂ _ ℂ _ Φ X _ cs
  refine TauCeti.hasGroupoid_smulGroupoid_iff.mpr ?_
  intro e₁' he₁' e₂' he₂' w hw
  rw [@Homeomorph.atlas_chartedSpaceComp ℂ _ ℂ _ Φ X _ cs] at he₁' he₂'
  rcases he₁' with ⟨e₁, he₁, rfl⟩
  rcases he₂' with ⟨e₂, he₂, rfl⟩
  have hw_src : (c : ℂ)⁻¹ * w ∈ (e₁.symm.trans e₂).source := by
    simpa [Φ, Homeomorph.mulLeft₀_symm_apply] using hw
  obtain ⟨m, hm⟩ := hgrp' e₁ he₁ e₂ he₂ ((c : ℂ)⁻¹ * w) hw_src
  let m' : TauCeti.EuclideanMotion2D := ⟨m.rot, (c : ℂ) * m.trans⟩
  refine ⟨m', ?_⟩
  filter_upwards [(continuous_const.mul continuous_id (X := ℂ)).continuousAt.eventually hm]
    with z hz
  change (c : ℂ) * e₂ (e₁.symm ((c : ℂ)⁻¹ * z)) = m' • z
  have hz' : e₂ (e₁.symm ((c : ℂ)⁻¹ * z)) = m • ((c : ℂ)⁻¹ * z) := hz
  rw [hz', TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.smul_def]
  dsimp only [m']
  rw [mul_add, ← mul_assoc (c : ℂ), mul_comm (c : ℂ) (m.rot : ℂ), mul_assoc (m.rot : ℂ),
    ← mul_assoc (c : ℂ), mul_inv_cancel₀ hc0, one_mul]

private lemma pullbackChart_const_mul {M : Type*} [TopologicalSpace M] (s : Finset M)
    (e : OpenPartialHomeomorph M ℂ) (f : {x : M // x ∉ s} → ℂ) (a : ℂ) :
    TauCeti.pullbackChart s e (fun y ↦ a * f y) = fun w ↦ a * TauCeti.pullbackChart s e f w := by
  ext w
  by_cases hw : e.symm w ∉ s
  · simp [TauCeti.pullbackChart_apply_of_not_mem hw]
  · rw [not_not] at hw
    simp [TauCeti.pullbackChart_apply_of_mem hw]

/-- Positive scalar rescaling `c · g` (`c > 0`) of a polyhedral metric `g`, multiplying all flat
Euclidean coordinate charts by `c` while preserving the complex structure, cone set, and cone
angles. -/
def scale (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) : PolyhedralMetric S embed where
  chartedSpace := g.chartedSpace
  isManifold := g.isManifold
  coneSurface :=
    let _ := g.chartedSpace
    have _ := g.isManifold
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    { coneSet := g.coneSurface.coneSet
      coneAngle := g.coneSurface.coneAngle
      coneAngle_pos := g.coneSurface.coneAngle_pos
      coneAngle_eq_two_pi_of_not_mem := g.coneSurface.coneAngle_eq_two_pi_of_not_mem
      coneAngle_ne_two_pi_of_mem := g.coneSurface.coneAngle_ne_two_pi_of_mem
      flatAtlas :=
        @Homeomorph.chartedSpaceComp ℂ _ ℂ _ (Homeomorph.mulLeft₀ (c : ℂ) hc0)
          {y : S // y ∉ g.coneSurface.coneSet} _ g.coneSurface.flatAtlas
      hasGroupoid_flat :=
        hasGroupoid_scaleFlatChartedSpace g.coneSurface.flatAtlas g.coneSurface.hasGroupoid_flat
          c hc
      hasConeChart := fun p ↦ by
        obtain ⟨r, e, hr, he_max, hp_src, hep, he_tgt, h_iso, hderiv⟩ :=
          g.coneSurface.hasConeChart p
        refine ⟨r, e, hr, he_max, hp_src, hep, he_tgt, h_iso, fun x hx ↦ ?_⟩
        obtain ⟨h_ne, h_eq⟩ := hderiv x hx
        let φ₀ : {y : S // y ∉ g.coneSurface.coneSet} → ℂ :=
          let _ := g.coneSurface.flatAtlas; chartAt ℂ x
        have hchart :
            ((@chartAt ℂ _ {y : S // y ∉ g.coneSurface.coneSet} _
                (@Homeomorph.chartedSpaceComp ℂ _ ℂ _ (Homeomorph.mulLeft₀ (c : ℂ) hc0)
                  {y : S // y ∉ g.coneSurface.coneSet} _ g.coneSurface.flatAtlas) x) :
              {y : S // y ∉ g.coneSurface.coneSet} → ℂ) =
            fun y ↦ (c : ℂ) * φ₀ y := by
          ext y
          rw [@Homeomorph.chartAt_chartedSpaceComp ℂ _ ℂ _ (Homeomorph.mulLeft₀ (c : ℂ) hc0)
            {y : S // y ∉ g.coneSurface.coneSet} _ g.coneSurface.flatAtlas x]
          rfl
        refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨c₀, logBranch, hc₀_ne, hev⟩ := h_ne hne
          refine ⟨(c : ℂ) * c₀, logBranch, mul_ne_zero hc0 hc₀_ne, ?_⟩
          filter_upwards [hev] with w ⟨hdiff, hexp, hd⟩
          refine ⟨hdiff, hexp, ?_⟩
          rw [hchart, pullbackChart_const_mul, mul_assoc]; exact hd.const_mul (c : ℂ)
        · obtain ⟨c₀, hc₀_ne, hev⟩ := h_eq heq
          refine ⟨(c : ℂ) * c₀, mul_ne_zero hc0 hc₀_ne, ?_⟩
          filter_upwards [hev] with w hd
          rw [hchart, pullbackChart_const_mul]; exact hd.const_mul (c : ℂ) }
  coneSet_subset_range := g.coneSet_subset_range

/-- Definitional unfolding of `PolyhedralMetric.scale`'s cone set. -/
@[simp, grind =]
theorem coneSet_scale (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) :
    (g.scale c hc).coneSet = g.coneSet := by rfl

@[simp, grind =]
theorem coneAngle_scale (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) (p : S) :
    (g.scale c hc).coneAngle p = g.coneAngle p := by rfl

@[simp, grind =]
theorem vertexConeAngle_scale (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) (v : V) :
    (g.scale c hc).vertexConeAngle v = g.vertexConeAngle v := by rfl

@[simp, grind =]
theorem vertexCurvature_scale (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) (v : V) :
    (g.scale c hc).vertexCurvature v = g.vertexCurvature v := by rfl

@[simp]
theorem flatChartAt_scale_apply (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c)
    {x y : S} (hx : x ∉ (g.scale c hc).coneSet) (hy : y ∉ (g.scale c hc).coneSet) :
    (g.scale c hc).flatChartAt ⟨x, hx⟩ ⟨y, hy⟩ =
      (c : ℂ) * g.flatChartAt ⟨x, by rwa [coneSet_scale] at hx⟩
        ⟨y, by rwa [coneSet_scale] at hy⟩ := by
  let _ := g.chartedSpace
  have _ := g.isManifold
  change (@chartAt ℂ _ {y : S // y ∉ g.coneSurface.coneSet} _
      (@Homeomorph.chartedSpaceComp ℂ _ ℂ _
        (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne'))
        {y : S // y ∉ g.coneSurface.coneSet} _ g.coneSurface.flatAtlas)
      ⟨x, hx⟩) ⟨y, hy⟩ = _
  rw [@Homeomorph.chartAt_chartedSpaceComp ℂ _ ℂ _
    (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne'))
    {y : S // y ∉ g.coneSurface.coneSet} _ g.coneSurface.flatAtlas ⟨x, hx⟩]
  rfl

/-! #### Pullback of a Polyhedral Metric Along a Surface Homeomorphism -/

/-- Pullback of a polyhedral metric `g : PolyhedralMetric S₂ embed₂` along a homeomorphism
`h : S₁ ≃ₜ S₂` mapping `g.coneSet` into `h '' Set.range embed₁`. -/
def comapHomeomorph {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {V₁ V₂ : Type*} {embed₁ : V₁ ↪ S₁} {embed₂ : V₂ ↪ S₂}
    (h : S₁ ≃ₜ S₂) (g : PolyhedralMetric S₂ embed₂)
    (hcone_sub : ∀ p : S₁, h p ∈ g.coneSet → p ∈ Set.range embed₁) :
    PolyhedralMetric S₁ embed₁ :=
  let _ := g.chartedSpace
  have _ := g.isManifold
  let cs₁ : ChartedSpace ℂ S₁ := h.pullbackChartedSpace
  have hm₁ : let _ := cs₁; IsManifold 𝓘(ℂ) 1 S₁ := h.pullback_isManifold 𝓘(ℂ) 1
  let s₁ : Finset S₁ := g.coneSurface.coneSet.preimage h h.injective.injOn
  let hSmooth : {x : S₁ // x ∉ s₁} ≃ₜ {y : S₂ // y ∉ g.coneSurface.coneSet} :=
    { toFun := fun x ↦ ⟨h x.val, fun hm ↦ x.property (Finset.mem_preimage.mpr hm)⟩
      invFun := fun y ↦ ⟨h.symm y.val, fun hm ↦ y.property
          (by simpa [s₁] using Finset.mem_preimage.mp hm)⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (h.apply_symm_apply y.val)
      continuous_toFun := (h.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (h.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  { chartedSpace := cs₁
    isManifold := hm₁
    coneSurface :=
      let _ := cs₁
      have _ := hm₁
      { coneSet := s₁
        coneAngle := fun p ↦ g.coneSurface.coneAngle (h p)
        coneAngle_pos := fun p ↦ g.coneSurface.coneAngle_pos (h p)
        coneAngle_eq_two_pi_of_not_mem := fun p hp ↦
          g.coneSurface.coneAngle_eq_two_pi_of_not_mem (h p)
            (fun hm ↦ hp (Finset.mem_preimage.mpr hm))
        coneAngle_ne_two_pi_of_mem := fun p hp ↦
          g.coneSurface.coneAngle_ne_two_pi_of_mem (h p) (Finset.mem_preimage.mp hp)
        flatAtlas :=
          let _ := g.coneSurface.flatAtlas
          hSmooth.pullbackChartedSpace
        hasGroupoid_flat :=
          let _ := g.coneSurface.flatAtlas
          have _ := g.coneSurface.hasGroupoid_flat
          hSmooth.pullback_hasGroupoid (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ)
        hasConeChart := fun p ↦ by
          obtain ⟨r, e, hr, he_max, hp_src, hep, he_tgt, h_iso, hderiv⟩ :=
            g.coneSurface.hasConeChart (h p)
          let e₁ : OpenPartialHomeomorph S₁ ℂ := h.transOpenPartialHomeomorph e
          have he₁_max : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S₁ := by
            rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
            rintro _ ⟨e', he', rfl⟩
            rw [h.transOpenPartialHomeomorph_symm_trans, h.transOpenPartialHomeomorph_symm_trans]
            exact (mem_maximalAtlas_iff.mp (IsManifold.mem_maximalAtlas_iff.mp he_max)) e' he'
          have hp_src₁ : p ∈ e₁.source := hp_src
          have hep₁ : e₁ p = 0 := hep
          have he_tgt₁ : e₁.target = Metric.ball (0 : ℂ) r := he_tgt
          have h_iso₁ : ∀ q ∈ e₁.source, q ∈ s₁ → q = p := fun q hq hqs ↦
            h.injective (h_iso (h q) hq (Finset.mem_preimage.mp hqs))
          refine ⟨r, e₁, hr, he₁_max, hp_src₁, hep₁, he_tgt₁, h_iso₁, fun x hx ↦ ?_⟩
          let y : {y : S₂ // y ∉ g.coneSurface.coneSet} := hSmooth x
          have hy_src : y.val ∈ e.source := hx
          let φ₁ : OpenPartialHomeomorph {x : S₁ // x ∉ s₁} ℂ :=
            let _ := g.coneSurface.flatAtlas
            let _ := hSmooth.pullbackChartedSpace (H := ℂ)
            chartAt ℂ x
          let φ₂ : OpenPartialHomeomorph {y : S₂ // y ∉ g.coneSurface.coneSet} ℂ :=
            let _ := g.coneSurface.flatAtlas; chartAt ℂ y
          have hpb_eq : TauCeti.pullbackChart s₁ e₁ φ₁ =
              TauCeti.pullbackChart g.coneSurface.coneSet e φ₂ := by
            ext w
            have hmem_iff : e₁.symm w ∈ s₁ ↔ e.symm w ∈ g.coneSurface.coneSet := by simp [e₁, s₁]
            by_cases hw : e.symm w ∉ g.coneSurface.coneSet
            · rw [TauCeti.pullbackChart_apply_of_not_mem (mt hmem_iff.mp hw),
                TauCeti.pullbackChart_apply_of_not_mem hw]
              exact congrArg φ₂ (Subtype.ext (by simp [e₁, hSmooth]))
            · rw [not_not] at hw
              rw [TauCeti.pullbackChart_apply_of_mem (hmem_iff.mpr hw),
                TauCeti.pullbackChart_apply_of_mem hw]
          have hex_eq : e₁ x.val = e y.val := rfl
          obtain ⟨h_ne, h_eq⟩ := hderiv y hy_src
          dsimp only
          change (x.val ≠ p → ∃ c logBranch, c ≠ 0 ∧ ∀ᶠ w in 𝓝 (e₁ x.val),
              DifferentiableAt ℂ logBranch w ∧ Complex.exp (logBranch w) = w ∧
              HasDerivAt (TauCeti.pullbackChart s₁ e₁ φ₁) _ w) ∧
            (x.val = p → ∃ c, c ≠ 0 ∧ ∀ᶠ w in 𝓝 0, HasDerivAt (TauCeti.pullbackChart s₁ e₁ φ₁) c w)
          rw [hpb_eq, hex_eq]
          exact ⟨fun hne ↦ h_ne fun hy_eq ↦ hne (h.injective hy_eq),
            fun heq ↦ h_eq (congrArg h heq)⟩ }
    coneSet_subset_range := fun p (hp : p ∈ s₁) ↦ hcone_sub p (Finset.mem_preimage.mp hp) }

@[simp, grind =]
theorem coneAngle_comapHomeomorph {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {V₁ V₂ : Type*} {embed₁ : V₁ ↪ S₁} {embed₂ : V₂ ↪ S₂}
    (h : S₁ ≃ₜ S₂) (g : PolyhedralMetric S₂ embed₂)
    (hcone_sub : ∀ p : S₁, h p ∈ g.coneSet → p ∈ Set.range embed₁) (p : S₁) :
    (g.comapHomeomorph h hcone_sub).coneAngle p = g.coneAngle (h p) := by
  unfold coneAngle comapHomeomorph
  rfl

@[simp, grind =]
theorem vertexConeAngle_comapHomeomorph {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {V₁ V₂ : Type*} {embed₁ : V₁ ↪ S₁} {embed₂ : V₂ ↪ S₂}
    (h : S₁ ≃ₜ S₂) (g : PolyhedralMetric S₂ embed₂)
    (hcone_sub : ∀ p : S₁, h p ∈ g.coneSet → p ∈ Set.range embed₁) (v : V₁) :
    (g.comapHomeomorph h hcone_sub).vertexConeAngle v = g.coneAngle (h (embed₁ v)) := by
  rw [vertexConeAngle_def, coneAngle_comapHomeomorph]

end Basic

end PolyhedralMetric

/-! #### Orientation-Preserving Marked Isometries -/

/-- Two polyhedral metrics `g₁, g₂` on `(S, embed)` are **marked-isometric** if there exists a
homeomorphism `φ : S ≃ₜ S` homotopic to `ContinuousMap.id S` relative to `Set.range embed` (hence
fixing every marked vertex `embed v`), preserving cone sets and cone angles, and acting locally as
an orientation-preserving Euclidean isometry (`EuclideanMotion2D`) between `g₁.flatAtlas` and
`g₂.flatAtlas` on the smooth loci. -/
def IsMarkedIsometric {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g₁ g₂ : PolyhedralMetric S embed) : Prop :=
  ∃ (φ : S ≃ₜ S) (hcone : ∀ p : S, p ∈ g₁.coneSet ↔ φ p ∈ g₂.coneSet),
    ContinuousMap.HomotopicRel ⟨φ, φ.continuous⟩ (ContinuousMap.id S) (Set.range embed) ∧
    (∀ p : S, g₂.coneAngle (φ p) = g₁.coneAngle p) ∧
    (∀ x : g₁.SmoothLocus,
      let y : g₂.SmoothLocus := ⟨φ x.val, mt (hcone x.val).mpr x.property⟩
      ∃ m : TauCeti.EuclideanMotion2D,
        ∀ᶠ z : g₁.SmoothLocus in 𝓝 x,
          g₂.flatChartAt y ⟨φ z.val, mt (hcone z.val).mpr z.property⟩ =
            m • g₁.flatChartAt x z)

/-- Definitional unfolding of `IsMarkedIsometric`. -/
theorem isMarkedIsometric_def {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g₁ g₂ : PolyhedralMetric S embed) :
    IsMarkedIsometric g₁ g₂ ↔
      ∃ (φ : S ≃ₜ S) (hcone : ∀ p : S, p ∈ g₁.coneSet ↔ φ p ∈ g₂.coneSet),
        ContinuousMap.HomotopicRel ⟨φ, φ.continuous⟩ (ContinuousMap.id S) (Set.range embed) ∧
        (∀ p : S, g₂.coneAngle (φ p) = g₁.coneAngle p) ∧
        (∀ x : g₁.SmoothLocus,
          let y : g₂.SmoothLocus := ⟨φ x.val, mt (hcone x.val).mpr x.property⟩
          ∃ m : TauCeti.EuclideanMotion2D,
            ∀ᶠ z : g₁.SmoothLocus in 𝓝 x,
              g₂.flatChartAt y ⟨φ z.val, mt (hcone z.val).mpr z.property⟩ =
                m • g₁.flatChartAt x z) := by rfl

namespace IsMarkedIsometric

section Equiv

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}

/-- Reflexivity of `IsMarkedIsometric`. -/
theorem refl (g : PolyhedralMetric S embed) : IsMarkedIsometric g g :=
  ⟨Homeomorph.refl S, fun _ ↦ Iff.rfl, ContinuousMap.HomotopicRel.refl (ContinuousMap.id S),
    fun _ ↦ rfl, fun _ ↦ ⟨1, Filter.Eventually.of_forall fun _ ↦ (one_smul _ _).symm⟩⟩

/-- Symmetry of `IsMarkedIsometric`. -/
theorem symm {g₁ g₂ : PolyhedralMetric S embed} (h : IsMarkedIsometric g₁ g₂) :
    IsMarkedIsometric g₂ g₁ := by
  obtain ⟨φ, hcone, hhom, hang, hflat⟩ := h
  have hcone' : ∀ q : S, q ∈ g₂.coneSet ↔ φ.symm q ∈ g₁.coneSet := fun q ↦ by
    rw [hcone (φ.symm q), φ.apply_symm_apply]
  have hhom' : ContinuousMap.HomotopicRel ⟨φ.symm, φ.symm.continuous⟩ (ContinuousMap.id S)
      (Set.range embed) := by
    have h1 := (hhom.comp_continuousMap ⟨φ.symm, φ.symm.continuous⟩).symm
    have hcomp2 : (⟨φ.symm, φ.symm.continuous⟩ : C(S, S)).comp ⟨φ, φ.continuous⟩ =
        ContinuousMap.id S := by ext p; exact φ.symm_apply_apply p
    rwa [hcomp2] at h1
  refine ⟨φ.symm, hcone', hhom',
    fun q ↦ by simpa [φ.apply_symm_apply] using (hang (φ.symm q)).symm, fun y ↦ ?_⟩
  let x : g₁.SmoothLocus := ⟨φ.symm y.val, mt (hcone' y.val).mpr y.property⟩
  have hy_eq : (⟨φ x.val, mt (hcone x.val).mpr x.property⟩ : g₂.SmoothLocus) = y :=
    Subtype.ext (φ.apply_symm_apply y.val)
  obtain ⟨m, hm⟩ := hflat x
  have hcont : Continuous (fun w : g₂.SmoothLocus ↦
      (⟨φ.symm w.val, mt (hcone' w.val).mpr w.property⟩ : g₁.SmoothLocus)) :=
    (φ.symm.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨m⁻¹, ?_⟩
  filter_upwards [hcont.continuousAt.eventually hm] with w hw
  have hw_sub : (⟨φ (φ.symm w.val), mt (hcone (φ.symm w.val)).mpr (mt
      (hcone' w.val).mpr w.property)⟩ :
      g₂.SmoothLocus) = w := Subtype.ext (φ.apply_symm_apply w.val)
  have hw' : g₂.flatChartAt y w =
      m • g₁.flatChartAt x ⟨φ.symm w.val, mt (hcone' w.val).mpr w.property⟩ := by
    simpa only [hy_eq, hw_sub] using hw
  rw [hw', inv_smul_smul]

/-- Transitivity of `IsMarkedIsometric`. -/
theorem trans {g₁ g₂ g₃ : PolyhedralMetric S embed}
    (h₁₂ : IsMarkedIsometric g₁ g₂) (h₂₃ : IsMarkedIsometric g₂ g₃) :
    IsMarkedIsometric g₁ g₃ := by
  obtain ⟨φ₁, hcone₁, hhom₁, hang₁, hflat₁⟩ := h₁₂
  obtain ⟨φ₂, hcone₂, hhom₂, hang₂, hflat₂⟩ := h₂₃
  have hcone₁₃ : ∀ p : S, p ∈ g₁.coneSet ↔ (φ₁.trans φ₂) p ∈ g₃.coneSet :=
    fun p ↦ (hcone₁ p).trans (hcone₂ (φ₁ p))
  have hhom₁₃ : ContinuousMap.HomotopicRel ⟨φ₁.trans φ₂, (φ₁.trans φ₂).continuous⟩
      (ContinuousMap.id S) (Set.range embed) :=
    (hhom₁.comp_continuousMap ⟨φ₂, φ₂.continuous⟩).trans hhom₂
  refine ⟨φ₁.trans φ₂, hcone₁₃, hhom₁₃, fun p ↦ by simp [hang₂ (φ₁ p), hang₁ p], fun x ↦ ?_⟩
  let y : g₂.SmoothLocus := ⟨φ₁ x.val, mt (hcone₁ x.val).mpr x.property⟩
  obtain ⟨m₁, hm₁⟩ := hflat₁ x
  obtain ⟨m₂, hm₂⟩ := hflat₂ y
  have hcont₁ : Continuous (fun z : g₁.SmoothLocus ↦
      (⟨φ₁ z.val, mt (hcone₁ z.val).mpr z.property⟩ : g₂.SmoothLocus)) :=
    (φ₁.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨m₂ * m₁, ?_⟩
  filter_upwards [hm₁, hcont₁.continuousAt.eventually hm₂] with z hz₁ hz₂
  change g₃.flatChartAt ⟨φ₂ y.val, _⟩ ⟨φ₂ (φ₁ z.val), _⟩ = _
  rw [hz₂, hz₁, mul_smul]

/-- Setoid structure of `IsMarkedIsometric` on `PolyhedralMetric S embed`. -/
def setoid (embed : V ↪ S) :
    Setoid (PolyhedralMetric S embed) where
  r := IsMarkedIsometric
  iseqv := ⟨refl, symm, trans⟩

/-- Rescaling by `1` yields a marked-isometric polyhedral metric via the identity homeomorphism. -/
theorem scale_one (g : PolyhedralMetric S embed) :
    IsMarkedIsometric (g.scale 1 one_pos) g := by
  refine ⟨Homeomorph.refl S, fun _ ↦ Iff.rfl, ContinuousMap.HomotopicRel.refl _,
    fun p ↦ (PolyhedralMetric.coneAngle_scale g 1 one_pos p).symm, fun ⟨xv, hxv⟩ ↦ ⟨1, ?_⟩⟩
  refine Filter.Eventually.of_forall fun ⟨zv, hzv⟩ ↦ ?_
  rw [one_smul]
  exact ((PolyhedralMetric.flatChartAt_scale_apply g 1 one_pos hxv hzv).trans (by simp)).symm

/-- Iterated positive rescaling `(g.scale c₁ hc₁).scale c₂ hc₂` is marked-isometric to
`g.scale (c₁ * c₂) (mul_pos hc₁ hc₂)` via the identity homeomorphism. -/
theorem scale_mul (g : PolyhedralMetric S embed) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsMarkedIsometric ((g.scale c₁ hc₁).scale c₂ hc₂) (g.scale (c₁ * c₂) (mul_pos hc₁ hc₂)) := by
  refine ⟨Homeomorph.refl S, fun p ↦ by simp, ContinuousMap.HomotopicRel.refl _,
    fun p ↦ by simp, fun ⟨xv, hxv⟩ ↦ ⟨1, Filter.Eventually.of_forall fun ⟨zv, hzv⟩ ↦ ?_⟩⟩
  rw [one_smul]
  have h1 := PolyhedralMetric.flatChartAt_scale_apply g (c₁ * c₂) (mul_pos hc₁ hc₂)
    (by simpa using hxv) (by simpa using hzv)
  have h2 := PolyhedralMetric.flatChartAt_scale_apply (g.scale c₁ hc₁) c₂ hc₂ hxv hzv
  have h3 := PolyhedralMetric.flatChartAt_scale_apply g c₁ hc₁
    (by simpa using hxv) (by simpa using hzv)
  change (g.scale (c₁ * c₂) (mul_pos hc₁ hc₂)).flatChartAt ⟨xv, _⟩ ⟨zv, _⟩ =
    ((g.scale c₁ hc₁).scale c₂ hc₂).flatChartAt ⟨xv, hxv⟩ ⟨zv, hzv⟩
  rw [h1, h2, h3, Complex.ofReal_mul, mul_comm (c₁ : ℂ) (c₂ : ℂ), mul_assoc]

/-- Marked-isometric polyhedral metrics have equal vertex cone angles at every `v : V`. -/
theorem vertexConeAngle_eq {g₁ g₂ : PolyhedralMetric S embed} (h : IsMarkedIsometric g₁ g₂)
    (v : V) : g₁.vertexConeAngle v = g₂.vertexConeAngle v := by
  obtain ⟨φ, _, hhom, hang, _⟩ := h
  rw [PolyhedralMetric.vertexConeAngle_def, PolyhedralMetric.vertexConeAngle_def, ← hang (embed v),
    show φ (embed v) = embed v from hhom.fst_eq_snd ⟨v, rfl⟩]

/-- Marked-isometric polyhedral metrics have equal discrete Gaussian curvatures at every `v : V`. -/
theorem vertexCurvature_eq {g₁ g₂ : PolyhedralMetric S embed} (h : IsMarkedIsometric g₁ g₂)
    (v : V) : g₁.vertexCurvature v = g₂.vertexCurvature v := by
  rw [PolyhedralMetric.vertexCurvature_def, PolyhedralMetric.vertexCurvature_def,
    h.vertexConeAngle_eq v]

end Equiv

end IsMarkedIsometric

/-! ### Part 2: Combinatorial Triangulation Helpers on `PaperLib.RibbonGraph` -/

section TriangulationCombinatorics

/-- The `k`-th cyclic dart `(G.facePerm^[k.val]) d` (`k : Fin 3`) around the face of dart `d`. -/
@[expose] def triFaceDart (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) : G.D :=
  (G.facePerm^[k.val]) d

/-- Definitional unfolding of `triFaceDart`. -/
theorem triFaceDart_def (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) :
    triFaceDart G d k = (G.facePerm^[k.val]) d := by rfl

@[simp, grind =]
theorem triFaceDart_zero (G : PaperLib.RibbonGraph.{0}) (d : G.D) :
    triFaceDart G d 0 = d := by rfl

@[simp, grind =]
theorem triFaceDart_one (G : PaperLib.RibbonGraph.{0}) (d : G.D) :
    triFaceDart G d 1 = G.facePerm d := by rfl

@[simp, grind =]
theorem triFaceDart_two (G : PaperLib.RibbonGraph.{0}) (d : G.D) :
    triFaceDart G d 2 = G.facePerm (G.facePerm d) := by rfl

/-- On any ribbon graph `G`, `triFaceDart G d k` belongs to the face `G.faceOf d`. -/
@[simp]
theorem faceOf_triFaceDart (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) :
    G.faceOf (triFaceDart G d k) = G.faceOf d := by
  fin_cases k
  · rfl
  · exact G.faceOf_facePerm d
  · change G.faceOf (G.facePerm (G.facePerm d)) = G.faceOf d
    rw [G.faceOf_facePerm, G.faceOf_facePerm]

/-- On a triangulation (`G.IsTriangulation`), `G.facePerm` has minimal period `3` at every dart,
so iterating `G.facePerm` three times is the identity. -/
theorem facePerm_iterate_three {G : PaperLib.RibbonGraph.{0}} (htri : G.IsTriangulation)
    (d : G.D) : (G.facePerm^[3]) d = d := by
  have hper : Function.minimalPeriod G.facePerm d = 3 := by
    rw [← G.faceDegree_faceOf_eq_minimalPeriod, G.isTriangulation_iff.mp htri]
  simpa only [hper] using Function.iterate_minimalPeriod (f := G.facePerm) (x := d)

/-- Cyclic shift equivariance of `triFaceDart` under `G.facePerm` on a triangulation. -/
theorem triFaceDart_facePerm {G : PaperLib.RibbonGraph.{0}} (htri : G.IsTriangulation)
    (d : G.D) (k : Fin 3) :
    triFaceDart G (G.facePerm d) k = triFaceDart G d (k + 1) := by
  fin_cases k
  · rfl
  · rfl
  · exact facePerm_iterate_three htri d

/-- Corner vertex `k : Fin 3` (`G.vertexOf (triFaceDart G d k)`) of the face of dart `d`. -/
@[expose] def triCornerVert (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) : G.Vertex :=
  G.vertexOf (triFaceDart G d k)

/-- Definitional unfolding of `triCornerVert`. -/
theorem triCornerVert_def (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) :
    triCornerVert G d k = G.vertexOf (triFaceDart G d k) := by rfl

@[simp, grind =]
theorem triCornerVert_zero (G : PaperLib.RibbonGraph.{0}) (d : G.D) :
    triCornerVert G d 0 = G.vertexOf d := by rfl

/-- Edge opposite corner `k : Fin 3` (`G.edgeOf (triFaceDart G d (k + 1))`, joining corners `k + 1`
and `k + 2`) on the face of dart `d`. -/
@[expose] def triOppEdge (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) : G.Edge :=
  G.edgeOf (triFaceDart G d (k + 1))

/-- Definitional unfolding of `triOppEdge`. -/
theorem triOppEdge_def (G : PaperLib.RibbonGraph.{0}) (d : G.D) (k : Fin 3) :
    triOppEdge G d k = G.edgeOf (triFaceDart G d (k + 1)) := by rfl

/-- Cyclic shift of `triCornerVert` along `G.facePerm`. -/
theorem triCornerVert_facePerm {G : PaperLib.RibbonGraph.{0}} (htri : G.IsTriangulation)
    (d : G.D) :
    triCornerVert G (G.facePerm d) = triCornerVert G d ∘ Equiv.addRight (1 : Fin 3) := by
  ext k; exact congrArg G.vertexOf (triFaceDart_facePerm htri d k)

/-- Cyclic shift of `triOppEdge` along `G.facePerm`. -/
theorem triOppEdge_facePerm {G : PaperLib.RibbonGraph.{0}} (htri : G.IsTriangulation)
    (d : G.D) :
    triOppEdge G (G.facePerm d) = triOppEdge G d ∘ Equiv.addRight (1 : Fin 3) := by
  ext k
  change G.edgeOf (triFaceDart G (G.facePerm d) (k + 1)) = G.edgeOf (triFaceDart G d (k + 1 + 1))
  rw [triFaceDart_facePerm htri]

/-- On a triangulation, `triFaceDart G d` is injective on `Fin 3`. -/
theorem triFaceDart_injective {G : PaperLib.RibbonGraph.{0}} (htri : G.IsTriangulation)
    (d : G.D) : Function.Injective (triFaceDart G d) := by
  have hper : Function.minimalPeriod G.facePerm d = 3 := by
    rw [← G.faceDegree_faceOf_eq_minimalPeriod, G.isTriangulation_iff.mp htri]
  intro i j hij
  exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (hper.symm ▸ i.isLt) (hper.symm ▸ j.isLt)).mp hij)

/-- Every dart `d'` on `G.faceOf d` in a triangulation equals `triFaceDart G d k` for some
`k : Fin 3`. -/
theorem exists_triFaceDart_eq_of_faceOf_eq {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) {d d' : G.D} (hf : G.faceOf d' = G.faceOf d) :
    ∃ k : Fin 3, triFaceDart G d k = d' := by
  obtain ⟨m, hm⟩ := G.faceOf_eq_faceOf_iff.mp hf.symm
  have hpow3 : G.facePerm ^ (3 : ℤ) = 1 := by
    ext x; exact facePerm_iterate_three htri x
  let r : ℕ := (m % 3).toNat
  have hr_nonneg : 0 ≤ m % 3 := Int.emod_nonneg m (by omega)
  have hr_cast : (r : ℤ) = m % 3 := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < 3 := (Int.toNat_lt hr_nonneg).mpr (Int.emod_lt_of_pos m (by omega))
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  have hm_decomp : m = 3 * (m / 3) + (r : ℤ) := by have := Int.mul_ediv_add_emod m 3; omega
  rw [triFaceDart_def]
  change (G.facePerm ^ (r : ℕ)) d = d'
  rw [← zpow_natCast, ← hm, hm_decomp, zpow_add, zpow_mul, hpow3, one_zpow, one_mul]

/-- On a triangulation, the fiber `{d' : G.D | G.faceOf d' = f}` equals the image of `Fin 3` under
`triFaceDart G (TauCeti.faceBaseDart G f)`. -/
theorem filter_faceOf_eq_image_triFaceDart {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) (f : G.Face) :
    (Finset.univ.filter fun d : G.D ↦ G.faceOf d = f) =
      Finset.univ.image (triFaceDart G (TauCeti.faceBaseDart G f)) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hd
    exact exists_triFaceDart_eq_of_faceOf_eq htri (hd.trans (TauCeti.faceOf_faceBaseDart G f).symm)
  · rintro ⟨k, rfl⟩; rw [faceOf_triFaceDart, TauCeti.faceOf_faceBaseDart]

/-- Every triangulation has all face degrees at least `3`. -/
theorem faceDegree_ge_three_of_isTriangulation {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) (f : G.Face) : 3 ≤ G.faceDegree f := by
  rw [G.isTriangulation_iff.mp htri f]

/-- Double-counting darts on a triangulation: `2 * |E(G)| = 3 * |F(G)|`. -/
theorem two_card_edge_eq_three_card_face {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) :
    2 * Fintype.card G.Edge = 3 * Fintype.card G.Face := by
  have h1 : 2 * Fintype.card G.Edge = Fintype.card G.D := G.two_mul_edgeCount
  have h2 : ∑ f : G.Face, G.faceDegree f = Fintype.card G.D := G.sum_faceDegree
  simp only [G.isTriangulation_iff.mp htri, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm _ 3] at h2
  omega

/-- Doubled Euler characteristic identity on a triangulation:
`2 * χ(G) = 2 * |V(G)| - |F(G)|`. -/
theorem two_eulerChar_eq_two_card_vert_sub_card_face {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) :
    2 * G.eulerChar = 2 * (Fintype.card G.Vertex : ℤ) - (Fintype.card G.Face : ℤ) := by
  have hchi : G.eulerChar =
      (Fintype.card G.Vertex : ℤ) - (Fintype.card G.Edge : ℤ) + (Fintype.card G.Face : ℤ) :=
    G.eulerChar_def
  have h23 : (2 : ℤ) * (Fintype.card G.Edge : ℤ) = 3 * (Fintype.card G.Face : ℤ) :=
    mod_cast two_card_edge_eq_three_card_face htri
  linarith

/-- Real segment point `(t : ℂ) ∈ TauCeti.edgeDiamond G d` for `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem ofReal_mem_edgeDiamond_of_mem_Ioo {G : PaperLib.RibbonGraph.{0}}
    (htri : G.IsTriangulation) (d : G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t : ℝ) : ℂ) ∈ TauCeti.edgeDiamond G d := by
  have hface := faceDegree_ge_three_of_isTriangulation htri
  have hp : 0 < TauCeti.equilateralApothem (G.faceDegree (G.faceOf d)) :=
    TauCeti.equilateralApothem_pos (hface _)
  have hn : 0 < TauCeti.equilateralApothem (G.faceDegree (G.faceOf (G.edgeRev d))) :=
    TauCeti.equilateralApothem_pos (hface _)
  rcases ht with ⟨ht0, ht1⟩
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (t : ℂ).im < 2 * _ * (t : ℂ).re
    simp only [Complex.ofReal_im, Complex.ofReal_re]; positivity
  · change (t : ℂ).im < 2 * _ * (1 - (t : ℂ).re)
    simp only [Complex.ofReal_im, Complex.ofReal_re]; positivity
  · change -(t : ℂ).im < 2 * _ * (t : ℂ).re
    simp only [Complex.ofReal_im, Complex.ofReal_re, neg_zero]; positivity
  · change -(t : ℂ).im < 2 * _ * (1 - (t : ℂ).re)
    simp only [Complex.ofReal_im, Complex.ofReal_re, neg_zero]; positivity

/-- Open-edge point on `TauCeti.EquilateralSurface G hconn` at parameter `t ∈ (0, 1)` along dart
`d : G.D`. -/
@[expose] def triEdgePoint {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.EquilateralSurface G hconn :=
  TauCeti.equilateralEdgeEmbed hconn (faceDegree_ge_three_of_isTriangulation htri) d
    ⟨(t : ℂ), ofReal_mem_edgeDiamond_of_mem_Ioo htri d ht⟩

/-- `triEdgePoint` never hits a vertex point of `EquilateralSurface G hconn`. -/
theorem triEdgePoint_ne_vertexPoint {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : G.Vertex) :
    triEdgePoint hconn htri d ht ≠ TauCeti.vertexPoint (hconn := hconn) v :=
  TauCeti.equilateralEdgeEmbed_ne_vertexPoint hconn
    (faceDegree_ge_three_of_isTriangulation htri) d _ v

end TriangulationCombinatorics

end DiscreteConformal

section

open DiscreteConformal

namespace PaperLib.DiscreteConformal

/-! ### Part 2B: `2`-Dimensional Open-Face Realization and Euclidean Reference Triangles -/

/-- Open standard `2`-simplex `{w : Fin 3 → ℝ | (∀ k, 0 < w k) ∧ ∑ k, w k = 1}`. -/
@[expose] def openFaceSimplex : Set (Fin 3 → ℝ) :=
  {w : Fin 3 → ℝ | (∀ k : Fin 3, 0 < w k) ∧ ∑ k : Fin 3, w k = 1}

/-- Membership characterization for `openFaceSimplex`. -/
@[grind =]
theorem mem_openFaceSimplex_iff (w : Fin 3 → ℝ) :
    w ∈ openFaceSimplex ↔ (∀ k : Fin 3, 0 < w k) ∧ ∑ k : Fin 3, w k = 1 :=
  Iff.rfl

private lemma openFaceSimplex_sum_fin3 (k : Fin 3) (w : openFaceSimplex) :
    w.val k + w.val (k + 1) + w.val (k + 2) = 1 := by
  have hs : w.val 0 + w.val 1 + w.val 2 = 1 := by simpa [Fin.sum_univ_three] using w.property.2
  fin_cases k
  · exact hs
  · change w.val 1 + w.val 2 + w.val 0 = 1; linarith
  · change w.val 2 + w.val 0 + w.val 1 = 1; linarith

/-- Barycentric coordinates of an affine combination of the three vertices of the standard
equilateral triangle `stdTriangle`. -/
theorem stdTriBary_comb0 {a b c : ℝ} (habc : a + b + c = 1) :
    let w := a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 + c • regularPolyVertex 3 2
    stdTriBary 0 w = a ∧ stdTriBary 1 w = b ∧ stdTriBary 2 w = c := by
  simpa only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] using
    stdTriBary_comb 0 habc

/-- Point of `stdTriangle` with nonnegative barycentric coordinates `(a, b, c)` summing to `1`. -/
@[expose] def sectorStdTri (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : stdTriangle :=
  ⟨a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 + c • regularPolyVertex 3 2,
    (mem_stdTriangle_iff _).mpr fun j ↦ by
      have h := stdTriBary_comb0 hsum
      fin_cases j <;> [exact h.1.symm ▸ ha; exact h.2.1.symm ▸ hb; exact h.2.2.symm ▸ hc]⟩

private lemma sectorStdTri_side1_eq {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (d : G.D) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + 3 * y = 1) :
    TauCeti.equilateralQuotMk (hconn := hconn) d
        (sectorStdTri 0 x (3 * y) le_rfl hx (by positivity) (by linarith)) =
      TauCeti.equilateralQuotMk (hconn := hconn) (G.facePerm d)
        (sectorStdTri x 0 (3 * y) hx le_rfl (by positivity) (by linarith)) := by
  let s : unitInterval := ⟨3 * y, by positivity, by linarith⟩
  have hsb1 := stdTriBary_regularPolyParam_three 1 s
  have hsb2 := stdTriBary_regularPolyParam_three 2 (unitInterval.symm s)
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at hsb1
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at hsb2
  have hp1 : regularPolyParam 3 1 s ∈ stdTriangle := (mem_stdTriangle_iff _).mpr fun j ↦ by
    fin_cases j
    · change 0 ≤ stdTriBary 0 _; rw [hsb1.2.2]
    · change 0 ≤ stdTriBary 1 _; rw [hsb1.1]; linarith [s.property.2]
    · change 0 ≤ stdTriBary 2 _; rw [hsb1.2.1]; exact s.property.1
  have hp2 : regularPolyParam 3 2 (unitInterval.symm s) ∈ stdTriangle :=
    (mem_stdTriangle_iff _).mpr fun j ↦ by
      fin_cases j
      · change 0 ≤ stdTriBary 0 _; rw [hsb2.2.1]; exact (unitInterval.symm s).property.1
      · change 0 ≤ stdTriBary 1 _; rw [hsb2.2.2]
      · change 0 ≤ stdTriBary 2 _; rw [hsb2.1]; linarith [(unitInterval.symm s).property.2]
  have hl : sectorStdTri 0 x (3 * y) le_rfl hx (by positivity) (by linarith) =
      ⟨regularPolyParam 3 1 s, hp1⟩ := by
    apply TauCeti.stdTriangle_ext_bary <;> dsimp only [sectorStdTri]
    · rw [(stdTriBary_comb0 (by linarith : 0 + x + 3 * y = 1)).1, hsb1.2.2]
    · rw [(stdTriBary_comb0 (by linarith : 0 + x + 3 * y = 1)).2.1, hsb1.1]
      change x = 1 - 3 * y; linarith
    · rw [(stdTriBary_comb0 (by linarith : 0 + x + 3 * y = 1)).2.2, hsb1.2.1]
  have hr : sectorStdTri x 0 (3 * y) hx le_rfl (by positivity) (by linarith) =
      ⟨regularPolyParam 3 2 (unitInterval.symm s), hp2⟩ := by
    apply TauCeti.stdTriangle_ext_bary <;> dsimp only [sectorStdTri]
    · rw [(stdTriBary_comb0 (by linarith : x + 0 + 3 * y = 1)).1, hsb2.2.1,
        unitInterval.coe_symm_eq]
      change x = 1 - 3 * y; linarith
    · rw [(stdTriBary_comb0 (by linarith : x + 0 + 3 * y = 1)).2.1, hsb2.2.2]
    · rw [(stdTriBary_comb0 (by linarith : x + 0 + 3 * y = 1)).2.2, hsb2.1,
        unitInterval.coe_symm_eq]
      change 3 * y = 1 - (1 - 3 * y); ring
  rw [hl, hr]
  exact TauCeti.equilateralQuotMk_side1 d s

/-- Sector-`k` barycentric representative of a point `w : openFaceSimplex` on
`TauCeti.EquilateralSurface G hconn` when `w (k + 2)` is minimal among `{w 0, w 1, w 2}`. -/
@[expose] def sectorPt {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected) (d : G.D)
    (w : openFaceSimplex) (k : Fin 3)
    (hk : w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)) :
    TauCeti.EquilateralSurface G hconn :=
  TauCeti.equilateralQuotMk (hconn := hconn) ((G.facePerm^[k.val]) d)
    (sectorStdTri (w.val k - w.val (k + 2)) (w.val (k + 1) - w.val (k + 2)) (3 * w.val (k + 2))
      (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hk.2) (by linarith [w.property.1 (k + 2)])
      (by linarith [openFaceSimplex_sum_fin3 k w]))

private lemma sectorPt_step {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) (k : Fin 3)
    (hk1 : w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1))
    (hk2 : w.val k ≤ w.val (k + 1) ∧ w.val k ≤ w.val (k + 2)) :
    sectorPt hconn d w k hk1 =
      sectorPt hconn d w (k + 1) (by
        have h12 : (k + 1 : Fin 3) + 2 = k := by fin_cases k <;> rfl
        have h11 : (k + 1 : Fin 3) + 1 = k + 2 := by fin_cases k <;> rfl
        rwa [h12, h11]) := by
  have heq : w.val (k + 2) = w.val k := le_antisymm hk1.1 hk2.2
  have h12 : (k + 1 : Fin 3) + 2 = k := by fin_cases k <;> rfl
  have h11 : (k + 1 : Fin 3) + 1 = k + 2 := by fin_cases k <;> rfl
  have hfp : G.facePerm ((G.facePerm^[k.val]) d) = (G.facePerm^[(k + 1).val]) d := by
    fin_cases k
    · rfl
    · rfl
    · exact facePerm_iterate_three htri d
  have hs := sectorStdTri_side1_eq hconn ((G.facePerm^[k.val]) d)
    (x := w.val (k + 1) - w.val k) (y := w.val k) (sub_nonneg.mpr hk2.1) (w.property.1 k).le
    (by linarith [openFaceSimplex_sum_fin3 k w])
  rw [hfp] at hs
  refine Eq.trans ?_ (Eq.trans hs ?_)
  · unfold sectorPt; congr 1; apply Subtype.ext; simp [heq]
  · unfold sectorPt; congr 1; apply Subtype.ext; simp [heq, h12, h11]

/-- Canonical barycentric parameterization of the open triangular face of dart `d` inside
`TauCeti.EquilateralSurface G hconn`, gluing the three sub-wedges around
`faceCenter (G.faceOf d)`. -/
@[expose] def triFacePoint {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (_htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) :
    TauCeti.EquilateralSurface G hconn :=
  if h0 : w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1 then sectorPt hconn d w 0 h0
  else if h1 : w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2 then sectorPt hconn d w 1 h1
  else sectorPt hconn d w 2
    ⟨by change w.val 1 ≤ w.val 2
        rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;> linarith,
      by change w.val 1 ≤ w.val 0
         rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;> linarith⟩

/-- On sector `k : Fin 3` (where `w (k + 2)` is minimal), `triFacePoint` equals `sectorPt`. -/
theorem triFacePoint_eq_sectorPt {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) (k : Fin 3)
    (hk : w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)) :
    triFacePoint hconn htri d w = sectorPt hconn d w k hk := by
  unfold triFacePoint
  split_ifs with h0 h1 <;> fin_cases k
  · rfl
  · exact sectorPt_step hconn htri d w 0 h0 hk
  · exact (sectorPt_step hconn htri d w 2 hk h0).symm
  · exact (h0 hk).elim
  · rfl
  · exact sectorPt_step hconn htri d w 1 h1 hk
  · exact (h0 hk).elim
  · exact (h1 hk).elim
  · rfl

/-- `triFacePoint` never hits a vertex point of `TauCeti.EquilateralSurface G hconn`. -/
theorem triFacePoint_ne_vertexPoint {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (w : openFaceSimplex) (v : G.Vertex) :
    triFacePoint hconn htri d w ≠ TauCeti.vertexPoint (hconn := hconn) v := by
  intro heq
  have hch := congrArg (TauCeti.centerHeight (hconn := hconn)) heq
  rw [TauCeti.centerHeight_vertexPoint] at hch
  unfold triFacePoint sectorPt sectorStdTri at hch
  split_ifs at hch
  · rw [TauCeti.centerHeight_equilateralQuotMk,
      (stdTriBary_comb0 (by linarith [openFaceSimplex_sum_fin3 0 w])).2.2] at hch
    change 3 * w.val 2 = 0 at hch; linarith [w.property.1 2]
  · rw [TauCeti.centerHeight_equilateralQuotMk,
      (stdTriBary_comb0 (by linarith [openFaceSimplex_sum_fin3 1 w])).2.2] at hch
    change 3 * w.val 0 = 0 at hch; linarith [w.property.1 0]
  · rw [TauCeti.centerHeight_equilateralQuotMk,
      (stdTriBary_comb0 (by linarith [openFaceSimplex_sum_fin3 2 w])).2.2] at hch
    change 3 * w.val 1 = 0 at hch; linarith [w.property.1 1]

private lemma isClosed_sectorSet (k : Fin 3) :
    IsClosed {w : openFaceSimplex | w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)} :=
  (isClosed_le ((continuous_apply (k + 2)).comp continuous_subtypeVal)
    ((continuous_apply k).comp continuous_subtypeVal)).inter
    (isClosed_le ((continuous_apply (k + 2)).comp continuous_subtypeVal)
      ((continuous_apply (k + 1)).comp continuous_subtypeVal))

private lemma continuousOn_sectorPt {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) (k : Fin 3) :
    ContinuousOn (triFacePoint hconn htri d)
      {w : openFaceSimplex | w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : {w : openFaceSimplex | w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)} →
      TauCeti.EquilateralSurface G hconn := fun w ↦
    TauCeti.equilateralQuotMk (hconn := hconn) ((G.facePerm^[k.val]) d)
      ⟨(w.val.val k - w.val.val (k + 2)) • regularPolyVertex 3 0 +
        (w.val.val (k + 1) - w.val.val (k + 2)) • regularPolyVertex 3 1 +
        (3 * w.val.val (k + 2)) • regularPolyVertex 3 2,
        (sectorStdTri _ _ _ (sub_nonneg.mpr w.property.1) (sub_nonneg.mpr w.property.2)
          (by linarith [w.val.property.1 (k +
              2)]) (by linarith [openFaceSimplex_sum_fin3 k w.val])).property⟩
  have hc : ∀ j : Fin 3, Continuous fun w :
      {w : openFaceSimplex | w.val (k + 2) ≤ w.val k ∧
          w.val (k + 2) ≤ w.val (k + 1)} ↦ w.val.val j :=
    fun j ↦ (continuous_apply j).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hg : Continuous g :=
    (TauCeti.continuous_equilateralQuotMk ((G.facePerm^[k.val]) d)).comp
      (Continuous.subtype_mk
        (((((hc k).sub (hc (k + 2))).smul continuous_const).add
          (((hc (k + 1)).sub (hc (k + 2))).smul continuous_const)).add
          ((continuous_const.mul (hc (k + 2))).smul continuous_const)) _)
  exact hg.congr fun w ↦ by
    rw [Set.domRestrict_apply, triFacePoint_eq_sectorPt hconn htri d w.val k w.property]
    unfold sectorPt sectorStdTri; rfl

/-- `triFacePoint` is continuous on the open `2`-simplex `openFaceSimplex`. -/
theorem continuous_triFacePoint {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (d : G.D) :
    Continuous (triFacePoint hconn htri d) := by
  let S : Fin 3 → Set openFaceSimplex := fun k ↦
    {w | w.val (k + 2) ≤ w.val k ∧ w.val (k + 2) ≤ w.val (k + 1)}
  have hcov : S 0 ∪ S 1 ∪ S 2 = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    change (w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1 ∨ w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2) ∨
      w.val 1 ≤ w.val 2 ∧ w.val 1 ≤ w.val 0
    by_cases h0 : w.val 2 ≤ w.val 0 ∧ w.val 2 ≤ w.val 1
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : w.val 0 ≤ w.val 1 ∧ w.val 0 ≤ w.val 2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr
          ⟨by rcases not_and_or.mp h0 with h | h <;>
                rcases not_and_or.mp h1 with h' | h' <;> linarith,
           by rcases not_and_or.mp h0 with h | h <;>
                rcases not_and_or.mp h1 with h' | h' <;> linarith⟩
  rw [← continuousOn_univ, ← hcov]
  exact ((continuousOn_sectorPt hconn htri d 0).union_of_isClosed
      (continuousOn_sectorPt hconn htri d 1) (isClosed_sectorSet 0)
      (isClosed_sectorSet 1)).union_of_isClosed
    (continuousOn_sectorPt hconn htri d 2) ((isClosed_sectorSet 0).union (isClosed_sectorSet 1))
    (isClosed_sectorSet 2)

/-- Canonical Euclidean vertex coordinates `(p₀, p₁, p₂) : Fin 3 → ℂ` for side lengths `l`
(`l k` opposite corner `k`), placing `p₀ = 0`, `p₁ = (l 2 : ℂ)`, and `p₂` in the upper
half-plane `{z : ℂ | 0 ≤ z.im}`. -/
@[expose] def triEuclidVert (l : Fin 3 → ℝ) : Fin 3 → ℂ
  | 0 => 0
  | 1 => (l 2 : ℂ)
  | 2 =>
    let x : ℝ := (l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)
    (x : ℂ) + (Real.sqrt (l 1 ^ 2 - x ^ 2) : ℂ) * Complex.I

/-- Canonical barycentric Euclidean triangle embedding `w ↦ ∑ k, (w k : ℂ) * triEuclidVert l k`. -/
@[expose] def triEuclidPoint (l : Fin 3 → ℝ) (w : Fin 3 → ℝ) : ℂ :=
  (w 0 : ℂ) * triEuclidVert l 0 + (w 1 : ℂ) * triEuclidVert l 1 +
    (w 2 : ℂ) * triEuclidVert l 2

/-- Rescaling side lengths `l` by `c > 0` scales `triEuclidPoint l w` by `(c : ℂ)`. -/
theorem triEuclidPoint_const_mul (l : Fin 3 → ℝ) {c : ℝ} (hc : 0 < c) (w : Fin 3 → ℝ) :
    triEuclidPoint (fun k ↦ c * l k) w = (c : ℂ) * triEuclidPoint l w := by
  have hx : ((c * l 1) ^ 2 + (c * l 2) ^ 2 - (c * l 0) ^ 2) / (2 * (c * l 2)) =
      c * ((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)) := by field_simp [hc.ne']
  have hy : Real.sqrt ((c * l 1) ^ 2 -
      (((c * l 1) ^ 2 + (c * l 2) ^ 2 - (c * l 0) ^ 2) / (2 * (c * l 2))) ^ 2) =
      c * Real.sqrt (l 1 ^ 2 - ((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)) ^ 2) := by
    rw [hx, show (c * l 1) ^ 2 - (c * ((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2))) ^ 2 =
        c ^ 2 * (l 1 ^ 2 - ((l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  simp only [triEuclidPoint, triEuclidVert]; rw [hy, hx]; push_cast; ring

/-- Under a vertex-marking homeomorphism `surfHomeomorph`, every `triFacePoint` avoids
`g.coneSet`. -/
theorem surfHomeomorph_triFacePoint_not_mem_coneSet
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g : PolyhedralMetric S embed) {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (vertEquiv : G.Vertex ≃ V)
    (surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S)
    (hvert : ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v))
    (d : G.D) (w : openFaceSimplex) :
    surfHomeomorph (triFacePoint hconn htri d w) ∉ g.coneSet := by
  intro hmem
  obtain ⟨v, hv⟩ := g.coneSet_subset_range hmem
  have hw := hvert (vertEquiv.symm v); rw [vertEquiv.apply_symm_apply] at hw
  exact triFacePoint_ne_vertexPoint hconn htri d w (vertEquiv.symm v)
    (surfHomeomorph.injective (hv.symm.trans hw.symm))

/-- Local `EuclideanMotion2D` flat-atlas realization of all `2`-dimensional open triangular faces
of a triangulation, either orientation-preserving (`conj = false`) or orientation-reversing
(`conj = true`). -/
@[expose] def OpenFaceFlatRealization {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} (g : PolyhedralMetric S embed) {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation) (vertEquiv : G.Vertex ≃ V)
    (surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S)
    (hvert : ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v))
    (edgeLen : G.Edge → ℝ) (conj : Bool) : Prop :=
  ∀ (d : G.D) (w₀ : openFaceSimplex),
    let x₀ : g.SmoothLocus :=
      ⟨surfHomeomorph (triFacePoint hconn htri d w₀),
        surfHomeomorph_triFacePoint_not_mem_coneSet g hconn htri vertEquiv surfHomeomorph
          hvert d w₀⟩
    ∃ m : TauCeti.EuclideanMotion2D,
      ∀ᶠ w : openFaceSimplex in 𝓝 w₀,
        g.flatChartAt x₀
          ⟨surfHomeomorph (triFacePoint hconn htri d w),
            surfHomeomorph_triFacePoint_not_mem_coneSet g hconn htri vertEquiv surfHomeomorph
              hvert d w⟩ =
          m • (if conj then
            starRingEnd ℂ (triEuclidPoint (edgeLen ∘ triOppEdge G d) w.val)
          else
            triEuclidPoint (edgeLen ∘ triOppEdge G d) w.val)

/-- Scaling edge lengths and charts by `c > 0` preserves `OpenFaceFlatRealization`. -/
theorem OpenFaceFlatRealization.scale {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} {G : PaperLib.RibbonGraph.{0}} {hconn : G.IsConnected}
    {htri : G.IsTriangulation} {vertEquiv : G.Vertex ≃ V}
    {surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S}
    {hvert : ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v)}
    {edgeLen : G.Edge → ℝ} {conj : Bool}
    (h : OpenFaceFlatRealization g hconn htri vertEquiv surfHomeomorph hvert edgeLen conj)
    (c : ℝ) (hc : 0 < c) :
    OpenFaceFlatRealization (g.scale c hc) hconn htri vertEquiv surfHomeomorph hvert
      (fun e ↦ c * edgeLen e) conj := fun d w₀ ↦ by
  obtain ⟨m, hev⟩ := h d w₀
  refine ⟨⟨m.rot, (c : ℂ) * m.trans⟩, ?_⟩
  filter_upwards [hev] with w hw
  rw [PolyhedralMetric.flatChartAt_scale_apply, hw, TauCeti.EuclideanMotion2D.smul_def,
    TauCeti.EuclideanMotion2D.smul_def]
  have hsc := triEuclidPoint_const_mul (edgeLen ∘ triOppEdge G d) hc w.val
  cases conj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show triEuclidPoint ((fun e ↦ c * edgeLen e) ∘ triOppEdge G d) w.val = _ from hsc]; ring
  · simp only [↓reduceIte]
    rw [show triEuclidPoint ((fun e ↦ c * edgeLen e) ∘ triOppEdge G d) w.val = _ from hsc,
      map_mul, Complex.conj_ofReal]; ring

/-- Transporting `OpenFaceFlatRealization` along a local `EuclideanMotion2D` isometry `φ`. -/
theorem OpenFaceFlatRealization.comp_flat_smul {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g g' : PolyhedralMetric S embed} {G : PaperLib.RibbonGraph.{0}}
    {hconn : G.IsConnected} {htri : G.IsTriangulation} {vertEquiv : G.Vertex ≃ V}
    {surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S}
    {hvert : ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v)}
    (φ : S ≃ₜ S)
    {hvert' : ∀ v : G.Vertex,
      (surfHomeomorph.trans φ) (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v)}
    {edgeLen : G.Edge → ℝ} {conj : Bool}
    (h : OpenFaceFlatRealization g hconn htri vertEquiv surfHomeomorph hvert edgeLen conj)
    (hcone : ∀ p : S, p ∈ g.coneSet ↔ φ p ∈ g'.coneSet)
    (hflat : ∀ x : g.SmoothLocus,
      let y : g'.SmoothLocus := ⟨φ x.val, mt (hcone x.val).mpr x.property⟩
      ∃ m : TauCeti.EuclideanMotion2D, ∀ᶠ z : g.SmoothLocus in 𝓝 x,
        g'.flatChartAt y ⟨φ z.val, mt (hcone z.val).mpr z.property⟩ = m • g.flatChartAt x z) :
    OpenFaceFlatRealization g' hconn htri vertEquiv (surfHomeomorph.trans φ) hvert' edgeLen
      conj := fun d w₀ ↦ by
  let faceSmooth : openFaceSimplex → g.SmoothLocus := fun w ↦
    ⟨surfHomeomorph (triFacePoint hconn htri d w),
      surfHomeomorph_triFacePoint_not_mem_coneSet g hconn htri vertEquiv surfHomeomorph hvert d w⟩
  have hcont : Continuous faceSmooth :=
    (surfHomeomorph.continuous.comp (continuous_triFacePoint hconn htri d)).subtype_mk _
  obtain ⟨m₀, hev₀⟩ := h d w₀
  obtain ⟨m₁, hev₁⟩ := hflat (faceSmooth w₀)
  refine ⟨m₁ * m₀, ?_⟩
  filter_upwards [hev₀, hcont.continuousAt.eventually hev₁] with w hw₀ hw₁
  change g'.flatChartAt ⟨φ (faceSmooth w₀).val, _⟩ ⟨φ (faceSmooth w).val, _⟩ = _
  rw [hw₁, hw₀, mul_smul]

end PaperLib.DiscreteConformal

end

namespace DiscreteConformal

open PaperLib.DiscreteConformal

/-! ### Part 3: Geodesic Delaunay Triangulations and Luo's Surface Energy -/

/-- Under a vertex-marking homeomorphism `surfHomeomorph : EquilateralSurface G hconn ≃ₜ S`, every
open-edge point `triEdgePoint hconn htri d ht` (`ht ∈ Ioo 0 1`) avoids `g.coneSet`. -/
theorem surfHomeomorph_triEdgePoint_not_mem_coneSet
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g : PolyhedralMetric S embed) {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected)
    (htri : G.IsTriangulation) (vertEquiv : G.Vertex ≃ V)
    (surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S)
    (hvert : ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v))
    (d : G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    surfHomeomorph (triEdgePoint hconn htri d ht) ∉ g.coneSet := by
  intro hmem
  obtain ⟨v, hv⟩ := g.coneSet_subset_range hmem
  have hw := hvert (vertEquiv.symm v)
  rw [vertEquiv.apply_symm_apply] at hw
  exact triEdgePoint_ne_vertexPoint hconn htri d ht (vertEquiv.symm v)
    (surfHomeomorph.injective (hv.symm.trans hw.symm))

/-- A **geodesic triangulation** of a marked polyhedral metric `g : PolyhedralMetric S embed`:
a finite connected ribbon-graph triangulation `G`, a bijection `vertEquiv : G.Vertex ≃ V`, a
surface homeomorphism `surfHomeomorph : EquilateralSurface G hconn ≃ₜ S` respecting vertex
markings, and positive edge lengths `edgeLen : G.Edge → ℝ` satisfying the strict Euclidean
triangle inequalities on every face, vertex cone-angle sums at every marked vertex, affine
unit-speed×`edgeLen` flat-chart parameterization along every open edge, and uniform
orientation-preserving or orientation-reversing Euclidean triangle realizations on open faces. -/
structure GeodesicTriangulation {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} (g : PolyhedralMetric S embed) where
  /-- Underlying combinatorial ribbon graph. -/
  G : PaperLib.RibbonGraph.{0}
  /-- Connectivity of `G`. -/
  hconn : G.IsConnected
  /-- Every face of `G` has degree `3`. -/
  htri : G.IsTriangulation
  /-- Bijection identifying `G.Vertex` with the marked set `V`. -/
  vertEquiv : G.Vertex ≃ V
  /-- Homeomorphism from `EquilateralSurface G hconn` onto `S`. -/
  surfHomeomorph : TauCeti.EquilateralSurface G hconn ≃ₜ S
  /-- `surfHomeomorph` maps each combinatorial vertex `v` to `embed (vertEquiv v)`. -/
  surfHomeomorph_vertexPoint :
    ∀ v : G.Vertex,
      surfHomeomorph (TauCeti.vertexPoint (hconn := hconn) v) = embed (vertEquiv v)
  /-- Intrinsic Euclidean edge-length assignment on `G.Edge`. -/
  edgeLen : G.Edge → ℝ
  /-- Strict positivity and Euclidean triangle inequalities on every face at `u = 0`. -/
  edge_admissible :
    ∀ d : G.D, IsVertexScalingAdmissible (edgeLen ∘ triOppEdge G d) 0
  /-- Vertex cone angle at `v : V` equals the sum of incident Euclidean corner angles. -/
  vertexConeAngle_eq_sum :
    ∀ v : V,
      g.vertexConeAngle v =
        ∑ d ∈ Finset.univ.filter (fun d : G.D ↦ G.vertexOf d = vertEquiv.symm v),
          vertexScalingAngle (edgeLen ∘ triOppEdge G d) 0 0
  /-- Open edges map to Euclidean straight geodesic segments of speed `edgeLen (G.edgeOf d)` in
  `g.flatAtlas`. -/
  geodesic_edge :
    ∀ (d : G.D) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1),
      let x₀ : g.SmoothLocus :=
        ⟨surfHomeomorph (triEdgePoint hconn htri d ht₀),
          surfHomeomorph_triEdgePoint_not_mem_coneSet g hconn htri vertEquiv surfHomeomorph
            surfHomeomorph_vertexPoint d ht₀⟩
      ∃ (u : Circle) (z₀ : ℂ),
        ∀ᶠ t : ℝ in 𝓝 t₀,
          ∃ ht : t ∈ Set.Ioo (0 : ℝ) 1,
            g.flatChartAt x₀
              ⟨surfHomeomorph (triEdgePoint hconn htri d ht),
                surfHomeomorph_triEdgePoint_not_mem_coneSet g hconn htri vertEquiv
                  surfHomeomorph surfHomeomorph_vertexPoint d ht⟩ =
              (u : ℂ) * ((t * edgeLen (G.edgeOf d) : ℝ) : ℂ) + z₀
  /-- Open `2`-dimensional faces map locally into `g.flatAtlas` as `EuclideanMotion2D` images of
  the Euclidean reference triangles (all preserving or all reversing orientation). -/
  flat_face :
    OpenFaceFlatRealization g hconn htri vertEquiv surfHomeomorph
      surfHomeomorph_vertexPoint edgeLen false ∨
    OpenFaceFlatRealization g hconn htri vertEquiv surfHomeomorph
      surfHomeomorph_vertexPoint edgeLen true

namespace GeodesicTriangulation

section Definitions

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
  {g : PolyhedralMetric S embed}

/-- Every edge of a geodesic triangulation has strictly positive Euclidean length. -/
theorem edgeLen_pos (T : GeodesicTriangulation g) (e : T.G.Edge) : 0 < T.edgeLen e := by
  obtain ⟨d, rfl⟩ := T.G.edgeOf_surjective e
  exact (T.edge_admissible d).len_pos 2

/-- Corner angle at dart `d : T.G.D` under vertex-scaling conformal factor `u : V → ℝ`. -/
def dartCornerAngle (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) : ℝ :=
  vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d) (u ∘ T.vertEquiv ∘ triCornerVert T.G d) 0

/-- Definitional unfolding of `GeodesicTriangulation.dartCornerAngle`. -/
theorem dartCornerAngle_def (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    T.dartCornerAngle u d =
      vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) 0 := by rfl

/-- Intrinsic corner angle at dart `d : T.G.D` at conformal factor `0`. -/
def dartAngle (T : GeodesicTriangulation g) (d : T.G.D) : ℝ :=
  T.dartCornerAngle 0 d

/-- Definitional unfolding of `GeodesicTriangulation.dartAngle`. -/
theorem dartAngle_def (T : GeodesicTriangulation g) (d : T.G.D) :
    T.dartAngle d = T.dartCornerAngle 0 d := by rfl

@[simp, grind =]
theorem dartCornerAngle_zero (T : GeodesicTriangulation g) (d : T.G.D) :
    T.dartCornerAngle 0 d = T.dartAngle d := by rfl

/-- Cyclic shift of `T.edgeLen ∘ triOppEdge` along `triFaceDart`. -/
theorem triOppEdge_comp_shift (T : GeodesicTriangulation g) (d : T.G.D) (k : Fin 3) :
    T.edgeLen ∘ triOppEdge T.G (triFaceDart T.G d k) =
      (T.edgeLen ∘ triOppEdge T.G d) ∘ Equiv.addRight k := by
  fin_cases k
  · ext i; simp
  · ext i; exact congrArg T.edgeLen (congrFun (triOppEdge_facePerm T.htri d) i)
  · ext i
    change T.edgeLen (triOppEdge T.G (T.G.facePerm (T.G.facePerm d)) i) =
      T.edgeLen (triOppEdge T.G d (i + 2))
    rw [triOppEdge_facePerm T.htri, Function.comp_apply, triOppEdge_facePerm T.htri,
      Function.comp_apply]
    congr 2; change i + 1 + 1 = i + 2; rw [add_assoc]; rfl

/-- Cyclic shift of `u ∘ T.vertEquiv ∘ triCornerVert` along `triFaceDart`. -/
theorem triCornerVert_comp_shift (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D)
    (k : Fin 3) :
    u ∘ T.vertEquiv ∘ triCornerVert T.G (triFaceDart T.G d k) =
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d) ∘ Equiv.addRight k := by
  fin_cases k
  · ext i; simp
  · ext i; exact congrArg (u ∘ T.vertEquiv) (congrFun (triCornerVert_facePerm T.htri d) i)
  · ext i
    change u (T.vertEquiv (triCornerVert T.G (T.G.facePerm (T.G.facePerm d)) i)) =
      u (T.vertEquiv (triCornerVert T.G d (i + 2)))
    rw [triCornerVert_facePerm T.htri, Function.comp_apply, triCornerVert_facePerm T.htri,
      Function.comp_apply]
    congr 3; change i + 1 + 1 = i + 2; rw [add_assoc]; rfl

/-- Evaluating `dartCornerAngle` at `triFaceDart T.G d k` recovers corner `k : Fin 3` of the
triangle based at `d`. -/
theorem dartCornerAngle_triFaceDart (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D)
    (k : Fin 3) :
    T.dartCornerAngle u (triFaceDart T.G d k) =
      vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) k := by
  rw [dartCornerAngle_def, triOppEdge_comp_shift T d k, triCornerVert_comp_shift T u d k,
    vertexScalingAngle_comp_perm]
  simp

/-- **Delaunay condition**: across every edge `{d, edgeRev d}`, the sum of the two interior
Euclidean angles opposite that edge (`(facePerm^[2]) d` and `(facePerm^[2]) (edgeRev d)`) is at
most `π`. -/
def IsDelaunay (T : GeodesicTriangulation g) : Prop :=
  ∀ d : T.G.D,
    T.dartAngle ((T.G.facePerm^[2]) d) +
      T.dartAngle ((T.G.facePerm^[2]) (T.G.edgeRev d)) ≤ Real.pi

/-- Definitional unfolding of `GeodesicTriangulation.IsDelaunay`. -/
theorem isDelaunay_def (T : GeodesicTriangulation g) :
    T.IsDelaunay ↔
      ∀ d : T.G.D,
        T.dartAngle ((T.G.facePerm^[2]) d) +
          T.dartAngle ((T.G.facePerm^[2]) (T.G.edgeRev d)) ≤ Real.pi := by rfl

/-- Surface-level vertex-scaling admissibility `u ∈ Ω_T`: on every triangular face of `T.G`, the
restriction of `u` to the three corners belongs to `IsVertexScalingAdmissible`. -/
def IsAdmissible (T : GeodesicTriangulation g) (u : V → ℝ) : Prop :=
  ∀ d : T.G.D,
    IsVertexScalingAdmissible (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d)

/-- Definitional unfolding of `GeodesicTriangulation.IsAdmissible`. -/
theorem isAdmissible_def (T : GeodesicTriangulation g) (u : V → ℝ) :
    T.IsAdmissible u ↔
      ∀ d : T.G.D,
        IsVertexScalingAdmissible (T.edgeLen ∘ triOppEdge T.G d)
          (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by rfl

/-- Open set `Ω_T = {u : V → ℝ | T.IsAdmissible u}` of admissible conformal factors for `T`. -/
def AdmissibleSet (T : GeodesicTriangulation g) : Set (V → ℝ) :=
  {u : V → ℝ | T.IsAdmissible u}

/-- Definitional unfolding of `GeodesicTriangulation.AdmissibleSet`. -/
theorem admissibleSet_def (T : GeodesicTriangulation g) :
    T.AdmissibleSet = {u : V → ℝ | T.IsAdmissible u} := by rfl

@[simp, grind =]
theorem mem_admissibleSet_iff (T : GeodesicTriangulation g) {u : V → ℝ} :
    u ∈ T.AdmissibleSet ↔ T.IsAdmissible u := by rfl

/-- `0 ∈ Ω_T` for every geodesic triangulation `T`. -/
theorem isAdmissible_zero (T : GeodesicTriangulation g) : T.IsAdmissible 0 :=
  fun d ↦ T.edge_admissible d

/-- `Ω_T` is invariant under uniform additive shifts `u ↦ fun v ↦ u v + c`. -/
theorem isAdmissible_add_const {T : GeodesicTriangulation g} {u : V → ℝ}
    (hu : T.IsAdmissible u) (c : ℝ) : T.IsAdmissible (fun v ↦ u v + c) :=
  fun d ↦ (isVertexScalingAdmissible_add_const_iff _ _ c).mpr (hu d)

/-- `Ω_T` is an open subset of `V → ℝ`. -/
theorem isOpen_admissibleSet (T : GeodesicTriangulation g) : IsOpen T.AdmissibleSet := by
  have heq : T.AdmissibleSet =
      ⋂ d : T.G.D,
        (fun u : V → ℝ ↦ u ∘ T.vertEquiv ∘ triCornerVert T.G d) ⁻¹'
          {v : Fin 3 → ℝ | IsVertexScalingAdmissible (T.edgeLen ∘ triOppEdge T.G d) v} := by
    ext u; simp [AdmissibleSet, IsAdmissible]
  rw [heq]
  refine isOpen_iInter_of_finite fun d ↦ (isOpen_vertexScalingAdmissible _).preimage ?_
  exact continuous_pi fun k ↦ continuous_apply (T.vertEquiv (triCornerVert T.G d k))

private lemma isVertexScalingAdmissible_const_mul {l : Fin 3 → ℝ}
    (hadm : IsVertexScalingAdmissible l 0) (c : ℝ) (hc : 0 < c) :
    IsVertexScalingAdmissible (fun k ↦ c * l k) 0 := by
  rw [isVertexScalingAdmissible_zero_iff, mem_metricTriangleCone_iff]
  have hm := mem_metricTriangleCone_iff.mp (isVertexScalingAdmissible_zero_iff.mp hadm)
  exact ⟨fun k ↦ mul_pos hc (hm.1 k), fun k ↦ by linarith [mul_lt_mul_of_pos_left (hm.2 k) hc]⟩

private lemma vertexScalingAngle_const_mul {l : Fin 3 → ℝ}
    (hadm : IsVertexScalingAdmissible l 0) (c : ℝ) (hc : 0 < c) :
    vertexScalingAngle (fun k ↦ c * l k) 0 0 = vertexScalingAngle l 0 0 := by
  have hadm' := isVertexScalingAdmissible_const_mul hadm c hc
  rw [vertexScalingAngle_def, vertexScalingAngle_def,
    euclidAngle_eq_arccos hadm'.euclidAdmissible 0,
    euclidAngle_eq_arccos hadm.euclidAdmissible 0]
  have hl1 : 0 < l 1 := hadm.len_pos 1
  have hl2 : 0 < l 2 := hadm.len_pos 2
  simp only [euclidEdgeLen_vertexScaling (fun k ↦ (hadm'.len_pos k).le),
    euclidEdgeLen_vertexScaling (fun k ↦ (hadm.len_pos k).le), Pi.zero_apply, add_zero, zero_div,
    Real.exp_zero, mul_one]
  congr 1; field_simp [hc.ne', hl1.ne', hl2.ne']

/-- Rescaling a geodesic triangulation `T` of `g` to `g.scale c hc` (`c > 0`), multiplying all
edge lengths by `c` while preserving all Euclidean corner angles. -/
def scale (T : GeodesicTriangulation g) (c : ℝ) (hc : 0 < c) :
    GeodesicTriangulation (g.scale c hc) where
  G := T.G
  hconn := T.hconn
  htri := T.htri
  vertEquiv := T.vertEquiv
  surfHomeomorph := T.surfHomeomorph
  surfHomeomorph_vertexPoint := T.surfHomeomorph_vertexPoint
  edgeLen e := c * T.edgeLen e
  edge_admissible d := isVertexScalingAdmissible_const_mul (T.edge_admissible d) c hc
  vertexConeAngle_eq_sum v := by
    rw [PolyhedralMetric.vertexConeAngle_scale, T.vertexConeAngle_eq_sum v]
    exact Finset.sum_congr rfl fun d _ ↦
      (vertexScalingAngle_const_mul (T.edge_admissible d) c hc).symm
  geodesic_edge d t₀ ht₀ := by
    obtain ⟨u, z₀, hev⟩ := T.geodesic_edge d t₀ ht₀
    refine ⟨u, (c : ℂ) * z₀, ?_⟩
    filter_upwards [hev] with t ⟨ht, hchart⟩
    refine ⟨ht, ?_⟩
    rw [PolyhedralMetric.flatChartAt_scale_apply, hchart]; push_cast; ring
  flat_face := T.flat_face.elim (fun h ↦ Or.inl (h.scale c hc)) (fun h ↦ Or.inr (h.scale c hc))

@[simp]
theorem scale_G (T : GeodesicTriangulation g) (c : ℝ) (hc : 0 < c) : (T.scale c hc).G = T.G := by
  unfold scale; rfl

theorem isDelaunay_scale_iff (T : GeodesicTriangulation g) (c : ℝ) (hc : 0 < c) :
    (T.scale c hc).IsDelaunay ↔ T.IsDelaunay := by
  unfold IsDelaunay dartAngle dartCornerAngle scale
  refine forall_congr' fun d ↦ ?_
  have h1 := vertexScalingAngle_const_mul (T.edge_admissible ((T.G.facePerm^[2]) d)) c hc
  have h2 := vertexScalingAngle_const_mul (T.edge_admissible ((T.G.facePerm^[2]) (T.G.edgeRev d)))
    c hc
  dsimp only; simp only [Pi.zero_comp]
  rw [show ((fun e ↦ c * T.edgeLen e) ∘ triOppEdge T.G ((T.G.facePerm^[2]) d)) =
        fun k ↦ c * (T.edgeLen ∘ triOppEdge T.G ((T.G.facePerm^[2]) d)) k from rfl,
      show ((fun e ↦ c * T.edgeLen e) ∘ triOppEdge T.G ((T.G.facePerm^[2]) (T.G.edgeRev d))) =
        fun k ↦ c * (T.edgeLen ∘ triOppEdge T.G ((T.G.facePerm^[2]) (T.G.edgeRev d))) k from rfl,
      h1, h2]

/-- Transporting a geodesic triangulation along an orientation-preserving marked isometry
`IsMarkedIsometric g g'`, preserving combinatorics, edge lengths, and Delaunay property. -/
def mapMarkedIsometry {g' : PolyhedralMetric S embed} (T : GeodesicTriangulation g)
    (hiso : IsMarkedIsometric g g') : GeodesicTriangulation g' :=
  let φ := hiso.choose
  let hcone := hiso.choose_spec.choose
  have hrest := hiso.choose_spec.choose_spec
  have hhom := hrest.1
  have hflat := hrest.2.2
  have hvert' : ∀ v : T.G.Vertex,
      (T.surfHomeomorph.trans φ) (TauCeti.vertexPoint (hconn := T.hconn) v) =
        embed (T.vertEquiv v) := fun v ↦ by
    change φ (T.surfHomeomorph (TauCeti.vertexPoint (hconn := T.hconn) v)) = embed (T.vertEquiv v)
    rw [T.surfHomeomorph_vertexPoint v]; exact hhom.fst_eq_snd ⟨T.vertEquiv v, rfl⟩
  { G := T.G
    hconn := T.hconn
    htri := T.htri
    vertEquiv := T.vertEquiv
    surfHomeomorph := T.surfHomeomorph.trans φ
    surfHomeomorph_vertexPoint := hvert'
    edgeLen := T.edgeLen
    edge_admissible := T.edge_admissible
    vertexConeAngle_eq_sum v := by
      rw [← hiso.vertexConeAngle_eq v, T.vertexConeAngle_eq_sum v]
    geodesic_edge d t₀ ht₀ := by
      let edgeSmooth : Set.Ioo (0 : ℝ) 1 → g.SmoothLocus := fun s ↦
        ⟨T.surfHomeomorph (triEdgePoint T.hconn T.htri d s.property),
          surfHomeomorph_triEdgePoint_not_mem_coneSet g T.hconn T.htri T.vertEquiv
            T.surfHomeomorph T.surfHomeomorph_vertexPoint d s.property⟩
      let x₀ : g.SmoothLocus := edgeSmooth ⟨t₀, ht₀⟩
      obtain ⟨u, z₀, hev_edge⟩ := T.geodesic_edge d t₀ ht₀
      obtain ⟨m, hev_m⟩ := hflat x₀
      have hedge_cont : Continuous edgeSmooth :=
        (T.surfHomeomorph.continuous.comp
          ((TauCeti.continuous_equilateralEdgeEmbed T.hconn
            (faceDegree_ge_three_of_isTriangulation T.htri) d).comp
            ((Complex.continuous_ofReal.comp continuous_subtypeVal).subtype_mk _))).subtype_mk _
      have hev_sub : ∀ᶠ s : Set.Ioo (0 : ℝ) 1 in 𝓝 ⟨t₀, ht₀⟩,
          g'.flatChartAt ⟨φ x₀.val, mt (hcone x₀.val).mpr x₀.property⟩
            ⟨φ (edgeSmooth s).val, mt (hcone (edgeSmooth s).val).mpr (edgeSmooth s).property⟩ =
            m • g.flatChartAt x₀ (edgeSmooth s) :=
        hedge_cont.continuousAt.eventually hev_m
      rw [nhds_subtype, Filter.eventually_comap] at hev_sub
      refine ⟨m.rot * u, (m.rot : ℂ) * z₀ + m.trans, ?_⟩
      filter_upwards [hev_edge, hev_sub] with t ⟨ht, hchart⟩ ht_eq
      refine ⟨ht, ?_⟩
      change g'.flatChartAt ⟨φ x₀.val, _⟩ ⟨φ (edgeSmooth ⟨t, ht⟩).val, _⟩ = _
      rw [ht_eq ⟨t, ht⟩ rfl, hchart, TauCeti.EuclideanMotion2D.smul_def, Circle.coe_mul]
      ring
    flat_face :=
      T.flat_face.elim (fun h ↦ Or.inl (h.comp_flat_smul φ hcone hflat (hvert' := hvert')))
        (fun h ↦ Or.inr (h.comp_flat_smul φ hcone hflat (hvert' := hvert'))) }

@[simp, grind =]
theorem isDelaunay_mapMarkedIsometry_iff {g' : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) (hiso : IsMarkedIsometric g g') :
    (T.mapMarkedIsometry hiso).IsDelaunay ↔ T.IsDelaunay := by
  unfold mapMarkedIsometry; rfl

end Definitions

end GeodesicTriangulation

end DiscreteConformal

section

open DiscreteConformal

namespace PaperLib.DiscreteConformal

/-- `T : GeodesicTriangulation g` realizes every open triangular face as an
orientation-preserving Euclidean triangle in `g.flatAtlas`. -/
@[expose] def IsFaceOrientationPreserving {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) : Prop :=
  OpenFaceFlatRealization g T.hconn T.htri T.vertEquiv T.surfHomeomorph
    T.surfHomeomorph_vertexPoint T.edgeLen false

/-- `T : GeodesicTriangulation g` realizes every open triangular face as an
orientation-reversing Euclidean triangle in `g.flatAtlas`. -/
@[expose] def IsFaceOrientationReversing {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) : Prop :=
  OpenFaceFlatRealization g T.hconn T.htri T.vertEquiv T.surfHomeomorph
    T.surfHomeomorph_vertexPoint T.edgeLen true

end PaperLib.DiscreteConformal

end
