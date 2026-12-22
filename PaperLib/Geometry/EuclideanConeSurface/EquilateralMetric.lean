module

public import PaperLib.Geometry.EuclideanConeSurface.EquilateralAtlas

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Canonical Equilateral Euclidean Cone Metric on a Combinatorial Map

Given a finite connected ribbon graph `M : PaperLib.RibbonGraph.{0}` with all face degrees at least
`3` (`∀ f : M.Face, 3 ≤ M.faceDegree f`), this module constructs the canonical
`TauCeti.EuclideanConeSurface` structure `TauCeti.equilateralConeSurface` on
`TauCeti.EquilateralSurface M hconn` (equipped with `equilateralChartedSpace` and
`equilateralIsManifold`), together with its cone-set characterization, curvature and Gauss--Bonnet
total-curvature formulas, smooth-locus membership lemmas, and explicit flat-atlas coordinate charts
with their `EuclideanMotion2D` transitions.

## Main declarations

- `TauCeti.EquilateralFlatChartIdx`, `TauCeti.equilateralFlatChartOpens`,
  `TauCeti.equilateralFlatChartEmbed`, `TauCeti.equilateralFlatChartedSpace`,
  `TauCeti.equilateralHasGroupoidFlat`, `TauCeti.equilateralFlatChart_overlap_smul`.
- `TauCeti.equilateralConeSurface`: canonical `EuclideanConeSurface` structure on
  `EquilateralSurface M hconn`.
- `TauCeti.equilateralConeSurface_coneSet_mem_iff`,
  `TauCeti.equilateralConeSurface_coneAngle_vertexPoint`,
  `TauCeti.equilateralConeSurface_curvature_vertexPoint`,
  `TauCeti.equilateralConeSurface_curvature_regularFaceMap`,
  `TauCeti.equilateralConeSurface_curvature_triangulation`,
  `TauCeti.equilateralConeSurface_curvature_quadrangulation`,
  `TauCeti.equilateralConeSurface_curvature_hexangulation`,
  `TauCeti.equilateralConeSurface_totalCurvature`,
  `TauCeti.dartCenter_mem_smoothLocus`, `TauCeti.faceCenter_mem_smoothLocus`,
  `TauCeti.vertexPoint_mem_smoothLocus_iff`.
- `TauCeti.equilateralFlatChart`, `TauCeti.equilateralFlatEdgeChart`,
  `TauCeti.equilateralFlatFaceChart`, `TauCeti.equilateralFlatSpokeChart`,
  `TauCeti.equilateralFlatVertChart`, `TauCeti.equilateralFlatCharts_cover`,
  `TauCeti.equilateralFlatChart_mem_maximalAtlas`,
  `TauCeti.equilateralFlatChart_transition_exists`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace TauCeti

open PaperLib
section EquilateralMetric

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-! ### Part 1: Cone Set, Cone Angles, and Flat Atlas on the Smooth Locus -/

/-- The finite set of cone singularities of the equilateral metric: vertex points whose total
angle sum differs from `2 * Real.pi`. -/
def equilateralConeSet : Finset (EquilateralSurface M hconn) := by
  classical
  exact (Finset.univ.filter fun v : M.Vertex ↦
    equilateralVertexAngle M v ≠ 2 * Real.pi).image (vertexPoint (hconn := hconn))

/-- Membership characterization for `equilateralConeSet`. -/
theorem mem_equilateralConeSet_iff {p : EquilateralSurface M hconn} :
    p ∈ equilateralConeSet hconn ↔
      ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v ∧
        equilateralVertexAngle M v ≠ 2 * Real.pi := by
  classical
  simp only [equilateralConeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv, hp⟩ ↦ ⟨v, hp.symm, hv⟩, fun ⟨v, hp, hv⟩ ↦ ⟨v, hv, hp.symm⟩⟩

/-- Cone angle function on `EquilateralSurface M hconn`, equal to `equilateralVertexAngle M v` at
each `vertexPoint v` and `2 * Real.pi` at all non-vertex points. -/
def equilateralConeAngle (p : EquilateralSurface M hconn) : ℝ := by
  classical
  exact if h : ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v then
    equilateralVertexAngle M h.choose
  else 2 * Real.pi

/-- At `vertexPoint v`, `equilateralConeAngle` equals `equilateralVertexAngle M v`. -/
@[simp] theorem equilateralConeAngle_vertexPoint (v : M.Vertex) :
    equilateralConeAngle hconn (vertexPoint (hconn := hconn) v) = equilateralVertexAngle M v := by
  classical
  have hex : ∃ w : M.Vertex, vertexPoint (hconn := hconn) v = vertexPoint (hconn := hconn) w :=
    ⟨v, rfl⟩
  simp only [equilateralConeAngle, hex, ↓reduceDIte]
  exact congrArg (equilateralVertexAngle M) (vertexPoint_injective hex.choose_spec).symm

/-- Away from vertices, `equilateralConeAngle` equals `2 * Real.pi`. -/
theorem equilateralConeAngle_of_ne_vertexPoint {p : EquilateralSurface M hconn}
    (hp : ∀ v : M.Vertex, p ≠ vertexPoint (hconn := hconn) v) :
    equilateralConeAngle hconn p = 2 * Real.pi := by
  classical
  have hnex : ¬ ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v := by
    rintro ⟨v, hv⟩; exact hp v hv
  simp only [equilateralConeAngle, hnex, ↓reduceDIte]

/-- Index type for the flat Euclidean charts covering the punctured smooth locus
`{p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}`. -/
inductive EquilateralFlatChartIdx (M : RibbonGraph.{0}) where
  | face (f : M.Face)
  | edge (d : M.D)
  | spoke (d : M.D)
  | regVert (v : M.Vertex) (hv : equilateralVertexAngle M v = 2 * Real.pi)

/-- Inclusion of `EquilateralFlatChartIdx M` into `EquilateralChartIdx M`. -/
@[expose] def EquilateralFlatChartIdx.toChartIdx :
    EquilateralFlatChartIdx M → EquilateralChartIdx M
  | .face f => .face f
  | .edge d => .edge d
  | .spoke d => .spoke d
  | .regVert v _ => .vert v

/-- Open complex domain of a flat chart index `i : EquilateralFlatChartIdx M`. -/
@[expose] def equilateralFlatChartOpens (M : RibbonGraph.{0}) (i : EquilateralFlatChartIdx M) :
    Opens ℂ :=
  equilateralChartOpens M i.toChartIdx

include hface in
/-- Every flat chart domain is nonempty when all face degrees are at least `3`. -/
theorem nonempty_equilateralFlatChartOpens (i : EquilateralFlatChartIdx M) :
    Nonempty (equilateralFlatChartOpens M i) :=
  nonempty_equilateralChartOpens hface i.toChartIdx

/-- Every flat chart image avoids `equilateralConeSet hconn`. -/
theorem equilateralChartEmbed_not_mem_coneSet (i : EquilateralFlatChartIdx M)
    (x : equilateralFlatChartOpens M i) :
    equilateralChartEmbed hconn hface i.toChartIdx x ∉ equilateralConeSet hconn := by
  rw [mem_equilateralConeSet_iff]
  rintro ⟨v, hv_eq, hv_ne⟩
  cases i with
  | face f => exact equilateralFaceEmbed_ne_vertexPoint hconn hface f x v hv_eq
  | edge d => exact equilateralEdgeEmbed_ne_vertexPoint hconn hface d x v hv_eq
  | spoke d => exact equilateralSpokeEmbed_ne_vertexPoint hconn hface d x v hv_eq
  | regVert w hw =>
    obtain ⟨rfl, -⟩ := (equilateralVertEmbed_eq_vertexPoint_iff hconn hface w v x).mp hv_eq
    exact hv_ne hw

/-- Flat coordinate embedding into the punctured smooth locus
`{p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}`. -/
@[expose] def equilateralFlatChartEmbed (i : EquilateralFlatChartIdx M)
    (x : equilateralFlatChartOpens M i) :
    {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn} :=
  ⟨equilateralChartEmbed hconn hface i.toChartIdx x,
    equilateralChartEmbed_not_mem_coneSet hconn hface i x⟩

/-- Each flat coordinate embedding is an open embedding into the smooth locus. -/
theorem isOpenEmbedding_equilateralFlatChartEmbed (i : EquilateralFlatChartIdx M) :
    IsOpenEmbedding (equilateralFlatChartEmbed hconn hface i) := by
  have hemb := isOpenEmbedding_equilateralChartEmbed hconn hface i.toChartIdx
  refine ⟨(Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hemb.isEmbedding, ?_⟩
  have hrange : range (equilateralFlatChartEmbed hconn hface i) =
      Subtype.val ⁻¹' range (equilateralChartEmbed hconn hface i.toChartIdx) := by
    ext ⟨p, hp⟩
    simp only [mem_range, mem_preimage, equilateralFlatChartEmbed, Subtype.mk.injEq]
    exact Iff.rfl
  rw [hrange]
  exact hemb.isOpen_range.preimage continuous_subtypeVal

/-- The four families of flat charts cover `{p // p ∉ equilateralConeSet hconn}`. -/
theorem equilateralFlatChart_cover
    (p : {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}) :
    ∃ (i : EquilateralFlatChartIdx M) (y : equilateralFlatChartOpens M i),
      equilateralFlatChartEmbed hconn hface i y = p := by
  by_cases hv : ∃ v : M.Vertex, p.val = vertexPoint (hconn := hconn) v
  · obtain ⟨v, hpv⟩ := hv
    have hv_eq : equilateralVertexAngle M v = 2 * Real.pi := by
      by_contra hne
      exact p.property ((mem_equilateralConeSet_iff hconn).mpr ⟨v, hpv, hne⟩)
    refine ⟨.regVert v hv_eq, ⟨0, zero_mem_vertConeBall M v⟩, Subtype.ext ?_⟩
    exact (equilateralVertEmbed_zero hconn hface v).trans hpv.symm
  · push Not at hv
    rcases equilateralNonVert_cover hconn hface hv with ⟨f, u, hu⟩ | ⟨d, w, hw⟩ | ⟨d, w, hw⟩
    · exact ⟨.face f, u, Subtype.ext hu⟩
    · exact ⟨.edge d, w, Subtype.ext hw⟩
    · exact ⟨.spoke d, w, Subtype.ext hw⟩

/-- Away from vertices and face centers, every flat chart locally factors via an explicit
`EuclideanMotion2D` into an `edge` or `spoke` chart. -/
theorem flatChart_smul_factor_edge_or_spoke (i : EquilateralFlatChartIdx M)
    (x : equilateralFlatChartOpens M i)
    (hnot_vert : ∀ v : M.Vertex,
      equilateralChartEmbed hconn hface i.toChartIdx x ≠ vertexPoint (hconn := hconn) v)
    (hnot_fc : ∀ f : M.Face,
      equilateralChartEmbed hconn hface i.toChartIdx x ≠ faceCenter (hconn := hconn) f) :
    (∃ (d : M.D) (g : EuclideanMotion2D),
      ∀ᶠ x' : equilateralFlatChartOpens M i in 𝓝 x,
        ∃ hm : g • x'.val ∈ edgeDiamond M d,
          equilateralChartEmbed hconn hface i.toChartIdx x' =
            equilateralEdgeEmbed hconn hface d ⟨_, hm⟩) ∨
    (∃ (d : M.D) (g : EuclideanMotion2D),
      ∀ᶠ x' : equilateralFlatChartOpens M i in 𝓝 x,
        ∃ hm : g • x'.val ∈ spokeDiamond (M.faceDegree (M.faceOf d)),
          equilateralChartEmbed hconn hface i.toChartIdx x' =
            equilateralSpokeEmbed hconn hface d ⟨_, hm⟩) := by
  cases i with
  | edge d =>
    refine Or.inl ⟨d, 1, Filter.Eventually.of_forall fun x' ↦ ?_⟩
    have hx' : (1 : EuclideanMotion2D) • x'.val ∈ edgeDiamond M d := by
      rw [one_smul]; exact x'.property
    exact ⟨hx', congrArg (equilateralEdgeEmbed hconn hface d) (Subtype.ext (one_smul _ _).symm)⟩
  | spoke d =>
    refine Or.inr ⟨d, 1, Filter.Eventually.of_forall fun x' ↦ ?_⟩
    have hx' : (1 : EuclideanMotion2D) • x'.val ∈ spokeDiamond (M.faceDegree (M.faceOf d)) := by
      rw [one_smul]; exact x'.property
    exact ⟨hx', congrArg (equilateralSpokeEmbed hconn hface d) (Subtype.ext (one_smul _ _).symm)⟩
  | face f =>
    have hx0 : x.val ≠ 0 := fun h0 ↦ hnot_fc f
      ((equilateralFaceEmbed_eq_faceCenter_iff hconn hface f f x).mpr ⟨rfl, h0⟩)
    rcases equilateralFaceEmbed_eventually_edge_or_spoke hconn hface f x hx0 with
      ⟨j, hev⟩ | ⟨j, hev⟩
    · exact Or.inl ⟨faceCycleDart M f j, faceToWedgeMotion (M.faceDegree f) j, hev⟩
    · exact Or.inr ⟨faceCycleDart M f j, faceToWedgeMotion (M.faceDegree f) j, hev⟩
  | regVert v hv =>
    have hx0 : x.val ≠ 0 := fun h0 ↦ hnot_vert v
      ((equilateralVertEmbed_eq_vertexPoint_iff hconn hface v v x).mpr ⟨rfl, h0⟩)
    have hb := vertUnfoldedAngle_bounds hface v x.val
    set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
    have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
    rcases eq_or_lt_of_le hj.1 with hray | hgt
    · refine Or.inl ⟨vertCycleDart M v j, ⟨Circle.exp (-vertAngularOffset M v j.val), 0⟩, ?_⟩
      filter_upwards [regularVert_eventually_edge hconn hface hv x hx0 j hray.symm] with z ⟨h, hz⟩
      have hsm : (⟨Circle.exp (-vertAngularOffset M v j.val), 0⟩ : EuclideanMotion2D) • z.val =
          (Circle.exp (-vertAngularOffset M v j.val) : ℂ) * z.val := by
        rw [EuclideanMotion2D.smul_def, add_zero]
      exact ⟨hsm.symm ▸ h,
        hz.trans (congrArg (equilateralEdgeEmbed hconn hface _) (Subtype.ext hsm.symm))⟩
    · have hev := regularVert_eventually_spoke hconn hface hv x hx0 j hgt hj.2
      dsimp only at hev
      refine Or.inr ⟨M.facePerm⁻¹ (vertCycleDart M v j),
        spokeFromNextMotion (M.faceDegree (M.faceOf (vertCycleDart M v j))) *
          { rot := Circle.exp (-vertAngularOffset M v j.val), trans := 0 }, ?_⟩
      exact hev

/-- Helper composing two `EuclideanMotion2D` factorizations across an edge/spoke overlap. -/
private theorem flat_overlap_of_factor {U₁ U₂ V₁ V₂ : Opens ℂ}
    {φ₁ : U₁ → EquilateralSurface M hconn} {φ₂ : U₂ → EquilateralSurface M hconn}
    {e₁ : V₁ → EquilateralSurface M hconn} {e₂ : V₂ → EquilateralSurface M hconn}
    {x₁ : U₁} {x₂ : U₂} {g₁ g₂ : EuclideanMotion2D}
    (hev₁ : ∀ᶠ x : U₁ in 𝓝 x₁, ∃ h₁ : g₁ • x.val ∈ V₁, φ₁ x = e₁ ⟨_, h₁⟩)
    (hev₂ : ∀ᶠ y : U₂ in 𝓝 x₂, ∃ h₂ : g₂ • y.val ∈ V₂, φ₂ y = e₂ ⟨_, h₂⟩)
    (hxy : φ₁ x₁ = φ₂ x₂)
    (hov : ∀ (a : V₁) (b : V₂), e₁ a = e₂ b →
      ∃ g : EuclideanMotion2D, g • a.val = b.val ∧
        ∀ᶠ a' : V₁ in 𝓝 a, ∃ hm : g • a'.val ∈ V₂, e₁ a' = e₂ ⟨_, hm⟩) :
    ∃ g : EuclideanMotion2D, g • x₁.val = x₂.val ∧
      ∀ᶠ x : U₁ in 𝓝 x₁, ∃ hm : g • x.val ∈ U₂, φ₁ x = φ₂ ⟨_, hm⟩ := by
  obtain ⟨hv₁, hφ₁⟩ := hev₁.self_of_nhds
  obtain ⟨hv₂, hφ₂⟩ := hev₂.self_of_nhds
  obtain ⟨gm, hgm, hev_m⟩ := hov ⟨g₁ • x₁.val, hv₁⟩ ⟨g₂ • x₂.val, hv₂⟩
    (hφ₁.symm.trans (hxy.trans hφ₂))
  let G : EuclideanMotion2D := g₂⁻¹ * (gm * g₁)
  have hGx₁ : G • x₁.val = x₂.val := by
    dsimp only [G]; rw [mul_smul, mul_smul, hgm, inv_smul_smul]
  refine ⟨G, hGx₁, ?_⟩
  obtain ⟨S₂, hS₂_ev, hS₂_open, hx₂S₂⟩ := _root_.eventually_nhds_iff.mp hev₂
  obtain ⟨W₂, hW₂_open, hW₂_eq⟩ := isOpen_induced_iff.mp hS₂_open
  have hx₂W₂ : G • x₁.val ∈ W₂ ∩ (U₂ : Set ℂ) := by
    rw [hGx₁]; exact ⟨by have : x₂ ∈ Subtype.val ⁻¹' W₂ :=
        hW₂_eq.symm ▸ hx₂S₂; exact this, x₂.property⟩
  obtain ⟨Sm, hSm_ev, hSm_open, hv₁Sm⟩ := _root_.eventually_nhds_iff.mp hev_m
  obtain ⟨Wm, hWm_open, hWm_eq⟩ := isOpen_induced_iff.mp hSm_open
  have hv₁Wm : g₁ • x₁.val ∈ Wm := by
    have : (⟨g₁ • x₁.val, hv₁⟩ : V₁) ∈ Subtype.val ⁻¹' Wm := hWm_eq.symm ▸ hv₁Sm; exact this
  have hcontG : Continuous (fun x : U₁ ↦ G • x.val) :=
    (continuous_const_smul G).comp continuous_subtypeVal
  have hcont₁ : Continuous (fun x : U₁ ↦ g₁ • x.val) :=
    (continuous_const_smul g₁).comp continuous_subtypeVal
  filter_upwards [hev₁,
    hcontG.continuousAt.eventually ((hW₂_open.inter U₂.isOpen).mem_nhds hx₂W₂),
    hcont₁.continuousAt.eventually (hWm_open.mem_nhds hv₁Wm)] with
    x ⟨hv₁_x, hφ₁_x⟩ ⟨hxW₂, hxU₂⟩ hxWm
  refine ⟨hxU₂, ?_⟩
  have hxS₂ : (⟨G • x.val, hxU₂⟩ : U₂) ∈ S₂ := by rw [← hW₂_eq]; exact hxW₂
  obtain ⟨hv₂_x, hφ₂_x⟩ := hS₂_ev _ hxS₂
  have hxSm : (⟨g₁ • x.val, hv₁_x⟩ : V₁) ∈ Sm := by rw [← hWm_eq]; exact hxWm
  obtain ⟨hm_x, he_x⟩ := hSm_ev _ hxSm
  have hsub : g₂ • (G • x.val) = gm • (g₁ • x.val) := by
    dsimp only [G]; rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
  exact hφ₁_x.trans (he_x.trans ((congrArg e₂ (Subtype.ext hsub.symm)).trans hφ₂_x.symm))

/-- Overlap transition between any two flat charts is locally given by an explicit
`EuclideanMotion2D`. -/
theorem equilateralFlatChart_overlap_smul (j k : EquilateralFlatChartIdx M)
    (x : equilateralFlatChartOpens M j) (y : equilateralFlatChartOpens M k)
    (hxy : equilateralFlatChartEmbed hconn hface j x =
      equilateralFlatChartEmbed hconn hface k y) :
    ∃ g : EuclideanMotion2D, g • x.val = y.val ∧
      ∀ᶠ x' : equilateralFlatChartOpens M j in 𝓝 x,
        ∃ hm : g • x'.val ∈ equilateralFlatChartOpens M k,
          equilateralFlatChartEmbed hconn hface j x' =
            equilateralFlatChartEmbed hconn hface k ⟨_, hm⟩ := by
  have hxy' : equilateralChartEmbed hconn hface j.toChartIdx x =
      equilateralChartEmbed hconn hface k.toChartIdx y := congrArg Subtype.val hxy
  suffices h : ∃ g : EuclideanMotion2D, g • x.val = y.val ∧
      ∀ᶠ x' : equilateralFlatChartOpens M j in 𝓝 x,
        ∃ hm : g • x'.val ∈ equilateralFlatChartOpens M k,
          equilateralChartEmbed hconn hface j.toChartIdx x' =
            equilateralChartEmbed hconn hface k.toChartIdx ⟨_, hm⟩ by
    obtain ⟨g, hgx, hev⟩ := h
    exact ⟨g, hgx, hev.mono fun x' ⟨hm, hval⟩ ↦ ⟨hm, Subtype.ext hval⟩⟩
  by_cases hv : ∃ v : M.Vertex,
      equilateralChartEmbed hconn hface j.toChartIdx x = vertexPoint (hconn := hconn) v
  · obtain ⟨v, hvx⟩ := hv
    have hvy : equilateralChartEmbed hconn hface k.toChartIdx y =
        vertexPoint (hconn := hconn) v := hxy'.symm.trans hvx
    cases j with
    | face f => exact (equilateralFaceEmbed_ne_vertexPoint hconn hface f x v hvx).elim
    | edge d => exact (equilateralEdgeEmbed_ne_vertexPoint hconn hface d x v hvx).elim
    | spoke d => exact (equilateralSpokeEmbed_ne_vertexPoint hconn hface d x v hvx).elim
    | regVert v₁ hv₁ =>
      cases k with
      | face f => exact (equilateralFaceEmbed_ne_vertexPoint hconn hface f y v hvy).elim
      | edge d => exact (equilateralEdgeEmbed_ne_vertexPoint hconn hface d y v hvy).elim
      | spoke d => exact (equilateralSpokeEmbed_ne_vertexPoint hconn hface d y v hvy).elim
      | regVert v₂ hv₂ =>
        obtain ⟨rfl, hx0⟩ :=
          (equilateralVertEmbed_eq_vertexPoint_iff hconn hface v₁ v x).mp hvx
        obtain ⟨hv₂_eq, hy0⟩ :=
          (equilateralVertEmbed_eq_vertexPoint_iff hconn hface v₂ v₁ y).mp hvy
        cases hv₂_eq
        refine ⟨1, by rw [one_smul, hx0, hy0], Filter.Eventually.of_forall fun z ↦ ?_⟩
        exact ⟨by simpa only [one_smul] using z.property,
          congrArg (equilateralVertEmbed hconn hface v₁) (Subtype.ext (one_smul _ _).symm)⟩
  · push Not at hv
    by_cases hf : ∃ f : M.Face,
        equilateralChartEmbed hconn hface j.toChartIdx x = faceCenter (hconn := hconn) f
    · obtain ⟨f, hfx⟩ := hf
      have hfy : equilateralChartEmbed hconn hface k.toChartIdx y =
          faceCenter (hconn := hconn) f := hxy'.symm.trans hfx
      cases j with
      | edge d => exact (equilateralEdgeEmbed_ne_faceCenter hconn hface d x f hfx).elim
      | spoke d => exact (equilateralSpokeEmbed_ne_faceCenter hconn hface d x f hfx).elim
      | regVert v _ => exact (equilateralVertEmbed_ne_faceCenter hconn hface v x f hfx).elim
      | face f₁ =>
        cases k with
        | edge d => exact (equilateralEdgeEmbed_ne_faceCenter hconn hface d y f hfy).elim
        | spoke d => exact (equilateralSpokeEmbed_ne_faceCenter hconn hface d y f hfy).elim
        | regVert v _ => exact (equilateralVertEmbed_ne_faceCenter hconn hface v y f hfy).elim
        | face f₂ =>
          obtain ⟨rfl, hx0⟩ :=
            (equilateralFaceEmbed_eq_faceCenter_iff hconn hface f₁ f x).mp hfx
          obtain ⟨hf₂_eq, hy0⟩ :=
            (equilateralFaceEmbed_eq_faceCenter_iff hconn hface f₂ f₁ y).mp hfy
          cases hf₂_eq
          refine ⟨1, by rw [one_smul, hx0, hy0], Filter.Eventually.of_forall fun z ↦ ?_⟩
          exact ⟨by simpa only [one_smul] using z.property,
            congrArg (equilateralFaceEmbed hconn hface f₁) (Subtype.ext (one_smul _ _).symm)⟩
    · push Not at hf
      have hvy : ∀ v, equilateralChartEmbed hconn hface k.toChartIdx y ≠
          vertexPoint (hconn := hconn) v := fun v h ↦ hv v (hxy'.trans h)
      have hfy : ∀ f, equilateralChartEmbed hconn hface k.toChartIdx y ≠
          faceCenter (hconn := hconn) f := fun f h ↦ hf f (hxy'.trans h)
      obtain ⟨hov_ee, hov_ss, hov_se⟩ := edge_or_spoke_overlap_smul hconn hface
      rcases flatChart_smul_factor_edge_or_spoke hconn hface j x hv hf with
        ⟨d₁, g₁, hev₁⟩ | ⟨d₁, g₁, hev₁⟩ <;>
        rcases flatChart_smul_factor_edge_or_spoke hconn hface k y hvy hfy with
          ⟨d₂, g₂, hev₂⟩ | ⟨d₂, g₂, hev₂⟩
      · exact flat_overlap_of_factor hconn (V₁ := ⟨edgeDiamond M d₁, isOpen_edgeDiamond M d₁⟩)
          (V₂ := ⟨edgeDiamond M d₂, isOpen_edgeDiamond M d₂⟩) hev₁ hev₂ hxy' (hov_ee d₁ d₂)
      · exact flat_overlap_of_factor hconn (V₁ := ⟨edgeDiamond M d₁, isOpen_edgeDiamond M d₁⟩)
          (V₂ := ⟨spokeDiamond _, isOpen_spokeDiamond _⟩) hev₁ hev₂ hxy'
          (edge_spoke_overlap_smul hconn hface d₁ d₂)
      · exact flat_overlap_of_factor hconn (V₁ := ⟨spokeDiamond _, isOpen_spokeDiamond _⟩)
          (V₂ := ⟨edgeDiamond M d₂, isOpen_edgeDiamond M d₂⟩) hev₁ hev₂ hxy' (hov_se d₁ d₂)
      · exact flat_overlap_of_factor hconn (V₁ := ⟨spokeDiamond _, isOpen_spokeDiamond _⟩)
          (V₂ := ⟨spokeDiamond _, isOpen_spokeDiamond _⟩) hev₁ hev₂ hxy' (hov_ss d₁ d₂)

/-- Explicit flat `OpenPartialHomeomorph` coordinate chart on
`{p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}` inverting
`equilateralFlatChartEmbed hconn hface i`. -/
def equilateralFlatChart (i : EquilateralFlatChartIdx M) :
    OpenPartialHomeomorph {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn} ℂ :=
  let _ : Nonempty (equilateralFlatChartOpens M i) := nonempty_equilateralFlatChartOpens hface i
  (((isOpenEmbedding_equilateralFlatChartEmbed hconn hface i).toOpenPartialHomeomorph _).symm).trans
    ((equilateralFlatChartOpens M i).openPartialHomeomorphSubtypeCoe
      (nonempty_equilateralFlatChartOpens hface i))

@[simp] theorem equilateralFlatChart_source (i : EquilateralFlatChartIdx M) :
    (equilateralFlatChart hconn hface i).source =
      range (equilateralFlatChartEmbed hconn hface i) := by
  have _ : Nonempty (equilateralFlatChartOpens M i) := nonempty_equilateralFlatChartOpens hface i
  simp [equilateralFlatChart]

@[simp] theorem equilateralFlatChart_target (i : EquilateralFlatChartIdx M) :
    (equilateralFlatChart hconn hface i).target = (equilateralFlatChartOpens M i : Set ℂ) := by
  have _ : Nonempty (equilateralFlatChartOpens M i) := nonempty_equilateralFlatChartOpens hface i
  simp [equilateralFlatChart]

@[simp] theorem equilateralFlatChart_apply (i : EquilateralFlatChartIdx M)
    (z : equilateralFlatChartOpens M i) :
    equilateralFlatChart hconn hface i (equilateralFlatChartEmbed hconn hface i z) = z.val := by
  have _ : Nonempty (equilateralFlatChartOpens M i) := nonempty_equilateralFlatChartOpens hface i
  simp [equilateralFlatChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

@[simp] theorem equilateralFlatChart_symm_apply (i : EquilateralFlatChartIdx M) {z : ℂ}
    (hz : z ∈ equilateralFlatChartOpens M i) :
    (equilateralFlatChart hconn hface i).symm z =
      equilateralFlatChartEmbed hconn hface i ⟨z, hz⟩ := by
  have h1 : (equilateralFlatChart hconn hface i).symm
      (equilateralFlatChart hconn hface i (equilateralFlatChartEmbed hconn hface i ⟨z, hz⟩)) =
      equilateralFlatChartEmbed hconn hface i ⟨z, hz⟩ :=
    (equilateralFlatChart hconn hface i).left_inv
      (by rw [equilateralFlatChart_source]; exact ⟨⟨z, hz⟩, rfl⟩)
  rwa [equilateralFlatChart_apply] at h1

/-- Flat `ChartedSpace ℂ` structure on `{p // p ∉ equilateralConeSet hconn}` whose atlas consists
of the four explicit flat chart families `equilateralFlatChart hconn hface i`. -/
@[expose, instance_reducible]
def equilateralFlatChartedSpace :
    ChartedSpace ℂ {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn} where
  atlas := range (equilateralFlatChart hconn hface)
  chartAt x := equilateralFlatChart hconn hface (equilateralFlatChart_cover hconn hface x).choose
  mem_chart_source x := by
    rw [equilateralFlatChart_source]
    exact (equilateralFlatChart_cover hconn hface x).choose_spec
  chart_mem_atlas x := ⟨(equilateralFlatChart_cover hconn hface x).choose, rfl⟩

/-- At any smooth point `x`, the flat chart `chartAt ℂ x` of `equilateralFlatChartedSpace` equals
`equilateralFlatChart hconn hface (equilateralFlatChart_cover hconn hface x).choose`. -/
theorem equilateralFlatChartedSpace_chartAt
    (x : {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}) :
    @chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x =
      equilateralFlatChart hconn hface (equilateralFlatChart_cover hconn hface x).choose := by
  rfl

/-- The glued flat atlas on `{p // p ∉ equilateralConeSet hconn}` has structure groupoid
`smulGroupoid EuclideanMotion2D ℂ`. -/
theorem equilateralHasGroupoidFlat :
    @HasGroupoid ℂ _ {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn} _
      (equilateralFlatChartedSpace hconn hface) (smulGroupoid EuclideanMotion2D ℂ) := by
  let _ := equilateralFlatChartedSpace hconn hface
  refine hasGroupoid_smulGroupoid_iff.mpr ?_
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ z hz
  have hz_j : z ∈ equilateralFlatChartOpens M j := by
    have h1 := hz.1
    simp only [OpenPartialHomeomorph.symm_symm, equilateralFlatChart_target] at h1
    exact h1
  have hz_range : equilateralFlatChartEmbed hconn hface j ⟨z, hz_j⟩ ∈
      range (equilateralFlatChartEmbed hconn hface k) := by
    have h2 := hz.2
    simp only [OpenPartialHomeomorph.symm_symm, mem_preimage,
      equilateralFlatChart_symm_apply hconn hface j hz_j, equilateralFlatChart_source] at h2
    exact h2
  obtain ⟨y, hy⟩ := hz_range
  obtain ⟨g, -, hev⟩ := equilateralFlatChart_overlap_smul hconn hface j k ⟨z, hz_j⟩ y hy.symm
  refine ⟨g, ?_⟩
  obtain ⟨S, hS_ev, hS_open, hzS⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  have hzW : z ∈ W ∩ (equilateralFlatChartOpens M j : Set ℂ) :=
    ⟨by have : (⟨z, hz_j⟩ : equilateralFlatChartOpens M j) ∈ Subtype.val ⁻¹' W :=
        hW_eq.symm ▸ hzS; exact this, hz_j⟩
  filter_upwards [(hW_open.inter (equilateralFlatChartOpens M j).isOpen).mem_nhds hzW]
    with w ⟨hwW, hw_j⟩
  have hwS : (⟨w, hw_j⟩ : equilateralFlatChartOpens M j) ∈ S := by rw [← hW_eq]; exact hwW
  obtain ⟨hm, hval⟩ := hS_ev _ hwS
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    equilateralFlatChart_symm_apply hconn hface j hw_j, hval, equilateralFlatChart_apply]

/-! ### Part 2: Canonical `EuclideanConeSurface` Construction -/

/-- Local holomorphic branch of complex logarithm near any nonzero `z₀ : ℂ`. -/
private theorem exists_local_logBranch_of_ne_zero {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ logBranch : ℂ → ℂ, ∀ᶠ w in 𝓝 z₀,
      DifferentiableAt ℂ logBranch w ∧ Complex.exp (logBranch w) = w := by
  let u : ℂ := Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I)
  have hu_mem : u * z₀ ∈ Complex.slitPlane := by
    have hpol := Complex.norm_mul_exp_arg_mul_I z₀
    have hprod : u * z₀ = (‖z₀‖ : ℂ) := by
      dsimp only [u]
      calc Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I) * z₀
          = Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I) *
              ((‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) := by rw [hpol]
        _ = (‖z₀‖ : ℂ) * (Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) := by ring
        _ = (‖z₀‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
        _ = (‖z₀‖ : ℂ) := by rw [Complex.exp_zero, mul_one]
    rw [hprod]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hz₀)
  let logBranch : ℂ → ℂ := fun w ↦ Complex.log (u * w) + (Complex.arg z₀ : ℂ) * Complex.I
  refine ⟨logBranch, ?_⟩
  have hcont : Continuous (fun w : ℂ ↦ u * w) := continuous_const.mul continuous_id
  filter_upwards [hcont.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hu_mem)]
    with w hw
  refine ⟨((Complex.differentiableAt_log hw).comp w
    (differentiableAt_id.const_mul u)).add (differentiableAt_const _), ?_⟩
  dsimp only [logBranch, u]
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw), mul_assoc,
    mul_comm w, ← mul_assoc, ← Complex.exp_add]
  have h0 : -(Complex.arg z₀ : ℂ) * Complex.I + (Complex.arg z₀ : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Local flat-chart relation: for any `x` in the smooth locus and any flat chart `j` containing
`x`, the flat chart `chartAt ℂ x` of `equilateralFlatChartedSpace` locally differs from
`equilateralFlatChartEmbed j` by a `EuclideanMotion2D`. -/
private theorem flatChartAt_eventuallyEq_smul_embed (j : EquilateralFlatChartIdx M)
    (x : {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn})
    (z₀ : equilateralFlatChartOpens M j) (hz₀ : equilateralFlatChartEmbed hconn hface j z₀ = x) :
    ∃ g : EuclideanMotion2D, ∀ᶠ w in 𝓝 z₀.val,
      ∃ hw : w ∈ equilateralFlatChartOpens M j,
        (@chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x)
          (equilateralFlatChartEmbed hconn hface j ⟨w, hw⟩) = g • w := by
  let k := (equilateralFlatChart_cover hconn hface x).choose
  obtain ⟨y, hy⟩ := (equilateralFlatChart_cover hconn hface x).choose_spec
  obtain ⟨g, -, hev⟩ := equilateralFlatChart_overlap_smul hconn hface j k z₀ y (hz₀.trans hy.symm)
  refine ⟨g, ?_⟩
  obtain ⟨S, hS_ev, hS_open, hz₀S⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  have hz₀W : z₀.val ∈ W ∩ (equilateralFlatChartOpens M j : Set ℂ) :=
    ⟨by have : z₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hz₀S; exact this, z₀.property⟩
  filter_upwards [(hW_open.inter (equilateralFlatChartOpens M j).isOpen).mem_nhds hz₀W]
    with w ⟨hwW, hw_j⟩
  refine ⟨hw_j, ?_⟩
  have hwS : (⟨w, hw_j⟩ : equilateralFlatChartOpens M j) ∈ S := by rw [← hW_eq]; exact hwW
  obtain ⟨hm, hval⟩ := hS_ev _ hwS
  change equilateralFlatChart hconn hface k (equilateralFlatChartEmbed hconn hface j ⟨w, hw_j⟩) = _
  rw [hval, equilateralFlatChart_apply]

/-- Canonical `TauCeti.EuclideanConeSurface` structure on `EquilateralSurface M hconn` induced by
a finite connected ribbon graph `M` with all face degrees at least `3`. -/
@[expose]
def equilateralConeSurface :
    @EuclideanConeSurface (EquilateralSurface M hconn) _
      (equilateralChartedSpace hconn hface) (equilateralIsManifold hconn hface) :=
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  {
  coneSet := equilateralConeSet hconn
  coneAngle := equilateralConeAngle hconn
  coneAngle_pos p := by
    by_cases hv : ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v
    · obtain ⟨v, rfl⟩ := hv
      rw [equilateralConeAngle_vertexPoint]
      exact equilateralVertexAngle_pos M hface v
    · push Not at hv
      rw [equilateralConeAngle_of_ne_vertexPoint hconn hv]
      positivity
  coneAngle_eq_two_pi_of_not_mem p hp := by
    by_cases hv : ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v
    · obtain ⟨v, rfl⟩ := hv
      rw [equilateralConeAngle_vertexPoint]
      by_contra hne
      exact hp ((mem_equilateralConeSet_iff hconn).mpr ⟨v, rfl, hne⟩)
    · push Not at hv
      exact equilateralConeAngle_of_ne_vertexPoint hconn hv
  coneAngle_ne_two_pi_of_mem p hp := by
    obtain ⟨v, rfl, hne⟩ := (mem_equilateralConeSet_iff hconn).mp hp
    rwa [equilateralConeAngle_vertexPoint]
  flatAtlas := equilateralFlatChartedSpace hconn hface
  hasGroupoid_flat := equilateralHasGroupoidFlat hconn hface
  hasConeChart p := by
    let _ := equilateralChartedSpace hconn hface
    have _ := equilateralIsManifold hconn hface
    by_cases hp_cone : p ∈ equilateralConeSet hconn
    · -- Case 1: Cone point `p = vertexPoint v`.
      obtain ⟨v, rfl, hv_ne⟩ := (mem_equilateralConeSet_iff hconn).mp hp_cone
      let e := equilateralChart hconn hface (.vert v)
      have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (EquilateralSurface M hconn) :=
        equilateralChart_mem_maximalAtlas hconn hface (.vert v)
      have hp_src : vertexPoint (hconn := hconn) v ∈ e.source := by
        rw [equilateralChart_source]
        exact ⟨⟨0, zero_mem_vertConeBall M v⟩, equilateralVertEmbed_zero hconn hface v⟩
      have hep : e (vertexPoint (hconn := hconn) v) = 0 := by
        rw [← equilateralVertEmbed_zero hconn hface v]
        exact equilateralChart_apply hconn hface (.vert v) ⟨0, zero_mem_vertConeBall M v⟩
      have he_tgt : e.target = Metric.ball (0 : ℂ) (vertConeRad M v) :=
        equilateralChart_target hconn hface (.vert v)
      have h_iso : ∀ q ∈ e.source, q ∈ equilateralConeSet hconn →
          q = vertexPoint (hconn := hconn) v := by
        intro q hq hq_cone
        rw [equilateralChart_source] at hq
        obtain ⟨z, rfl⟩ := hq
        obtain ⟨w, hqw, -⟩ := (mem_equilateralConeSet_iff hconn).mp hq_cone
        obtain ⟨rfl, -⟩ := (equilateralVertEmbed_eq_vertexPoint_iff hconn hface v w z).mp hqw
        exact hqw
      refine ⟨vertConeRad M v, e, vertConeRad_pos M v, he_max, hp_src, hep, he_tgt, h_iso, ?_⟩
      intro x hx_src
      have hx_ne : x.val ≠ vertexPoint (hconn := hconn) v := fun heq ↦ x.property (heq ▸ hp_cone)
      refine ⟨fun _ ↦ ?_, fun heq ↦ (hx_ne heq).elim⟩
      have hex_mem : e x.val ∈ vertConeBall M v := by
        have := e.map_source hx_src
        rwa [he_tgt] at this
      set z₀ : vertConeBall M v := ⟨e x.val, hex_mem⟩
      have hz₀_val : equilateralVertEmbed hconn hface v z₀ = x.val := by
        calc equilateralVertEmbed hconn hface v z₀
            = e.symm (e x.val) := (equilateralChart_symm_apply hconn hface (.vert v) hex_mem).symm
          _ = x.val := e.left_inv hx_src
      have hz₀_ne : z₀.val ≠ 0 := fun h0 ↦ hx_ne <| by
        rw [← hz₀_val, show z₀ = ⟨0, zero_mem_vertConeBall M v⟩ from Subtype.ext h0,
          equilateralVertEmbed_zero]
      have hb := vertUnfoldedAngle_bounds hface v z₀.val
      set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
      have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
      set α : ℝ := equilateralVertexAngle M v / (2 * Real.pi)
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (div_ne_zero (equilateralVertexAngle_pos M hface v).ne'
          (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      have hω_eq : equilateralConeAngle hconn (vertexPoint (hconn := hconn) v) =
          equilateralVertexAngle M v := equilateralConeAngle_vertexPoint hconn v
      -- Helper extracting the logarithmic derivative formula from a linear-in-`vertBranchPower`
      -- local factorization into a flat chart.
      have hfinish : ∀ (β : ℝ) (a b : ℂ) (ha_ne : a ≠ 0)
          (hslit : z₀.val * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane)
          (hev_pb : pullbackChart (equilateralConeSet hconn) e
            (@chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x) =ᶠ[𝓝 z₀.val]
            fun w ↦ a * vertBranchPower M v β w + b),
          ∃ (c : ℂ) (logBranch : ℂ → ℂ), c ≠ 0 ∧
            ∀ᶠ w in 𝓝 (e x.val), DifferentiableAt ℂ logBranch w ∧
              Complex.exp (logBranch w) = w ∧
              HasDerivAt (pullbackChart (equilateralConeSet hconn) e
                (@chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x))
                (c * Complex.exp (((equilateralConeAngle hconn
                  (vertexPoint (hconn := hconn) v) / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                    logBranch w)) w := by
        intro β a b ha_ne hslit hev_pb
        let logBranch : ℂ → ℂ := fun w ↦
          Complex.log (w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) + (β : ℂ) * Complex.I
        let c : ℂ := a * (α : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((α - 1 : ℝ) : ℂ) * ((β : ℂ) * Complex.I)))
        have hc_ne : c ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hα_ne) (Complex.exp_ne_zero _))
            (Complex.exp_ne_zero _)
        refine ⟨c, logBranch, hc_ne, ?_⟩
        obtain ⟨W, hW_eq, hW_open, hz₀W⟩ := _root_.eventually_nhds_iff.mp hev_pb
        have hcont_rot : Continuous (fun w : ℂ ↦ w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) :=
          continuous_id.mul continuous_const
        filter_upwards [hW_open.mem_nhds hz₀W,
          hcont_rot.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)]
          with w hwW hw_slit
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [logBranch]
          have hmul : DifferentiableAt ℂ
              (fun z : ℂ ↦ z * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) w :=
            differentiableAt_id.mul_const _
          exact ((Complex.differentiableAt_log hw_slit).comp w hmul).add (differentiableAt_const _)
        · dsimp only [logBranch]
          rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw_slit), mul_assoc,
            ← Complex.exp_add]
          have h0 : ((-β : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero, mul_one]
        · have hder1 := ((hasDerivAt_vertBranchPower v β hw_slit).const_mul a).add_const b
          have hder2 := hder1.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hwW) hW_eq)
          convert hder2 using 1
          rw [hω_eq, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw_slit)]
          dsimp only [c, logBranch, α]
          rw [mul_add, Complex.exp_add]
          have hcancel :
              Complex.exp (-(((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                ((β : ℂ) * Complex.I))) *
              Complex.exp (((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                ((β : ℂ) * Complex.I)) = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          calc a * ((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) *
                Complex.exp (((-β : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                  ((β : ℂ) * Complex.I))) *
                (Complex.exp (((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                  Complex.log (w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))) *
                Complex.exp (((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                  ((β : ℂ) * Complex.I)))
              = a * (((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) *
                  Complex.exp (Complex.log (w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) *
                    ((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ)) *
                  Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) *
                (Complex.exp (-(((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                  ((β : ℂ) * Complex.I))) *
                Complex.exp (((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ) *
                  ((β : ℂ) * Complex.I))) := by ring_nf
            _ = a * (((equilateralVertexAngle M v / (2 * Real.pi) : ℝ) : ℂ) *
                  Complex.exp (Complex.log (w * Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) *
                    ((equilateralVertexAngle M v / (2 * Real.pi) - 1 : ℝ) : ℂ)) *
                  Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) := by rw [hcancel, mul_one]
      rcases eq_or_lt_of_le hj.1 with hray | hgt
      · obtain ⟨hev_v, hslit⟩ :=
          equilateralVertEmbed_eventuallyEq_edge hconn hface v z₀ hz₀_ne j hray.symm
        set β := 2 * Real.pi / equilateralVertexAngle M v * vertAngularOffset M v j.val
        set d := vertCycleDart M v j
        obtain ⟨hed₀, hval₀⟩ := hev_v.self_of_nhds
        obtain ⟨g, hev_g⟩ := flatChartAt_eventuallyEq_smul_embed hconn hface (.edge d) x
          ⟨vertBranchPower M v β z₀.val, hed₀⟩ (Subtype.ext (hval₀.symm.trans hz₀_val))
        have hcont_bp : ContinuousAt (vertBranchPower M v β) z₀.val :=
          (analyticAt_vertBranchPower M v β hslit).continuousAt
        obtain ⟨Sv, hSv_ev, hSv_open, hz₀Sv⟩ := _root_.eventually_nhds_iff.mp hev_v
        obtain ⟨Wv, hWv_open, hWv_eq⟩ := isOpen_induced_iff.mp hSv_open
        have hz₀Wv : z₀.val ∈ Wv ∩ vertConeBall M v :=
          ⟨by have : z₀ ∈ Subtype.val ⁻¹' Wv := hWv_eq.symm ▸ hz₀Sv; exact this, z₀.property⟩
        refine hfinish β (g.rot : ℂ) g.trans (Circle.coe_ne_zero _) hslit ?_
        filter_upwards [(hWv_open.inter Metric.isOpen_ball).mem_nhds hz₀Wv,
          hcont_bp.eventually hev_g] with w ⟨hwWv, hw_ball⟩ ⟨hw_ed, hch⟩
        have hwSv : (⟨w, hw_ball⟩ : vertConeBall M v) ∈ Sv := by rw [← hWv_eq]; exact hwWv
        obtain ⟨hed_w, hval_w⟩ := hSv_ev _ hwSv
        have hsymm_w : e.symm w = equilateralEdgeEmbed hconn hface d ⟨_, hed_w⟩ :=
          (equilateralChart_symm_apply hconn hface (.vert v) hw_ball).trans hval_w
        have hnot_cone : e.symm w ∉ equilateralConeSet hconn := by
          rw [hsymm_w]
          exact equilateralChartEmbed_not_mem_coneSet hconn hface (.edge d) ⟨_, hed_w⟩
        rw [pullbackChart_apply_of_not_mem hnot_cone]
        have hsub : (⟨e.symm w, hnot_cone⟩ :
            {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}) =
            equilateralFlatChartEmbed hconn hface (.edge d) ⟨_, hw_ed⟩ := Subtype.ext hsymm_w
        rw [hsub, hch, EuclideanMotion2D.smul_def]
      · obtain ⟨hev_v, hslit⟩ :=
          equilateralVertEmbed_eventuallyEq_spoke hconn hface v z₀ hz₀_ne j hgt hj.2
        set d := vertCycleDart M v j; set k := M.faceDegree (M.faceOf d)
        set φ₀ := vertUnfoldedAngle M v z₀.val - vertAngularOffset M v j.val
        set β := 2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v z₀.val
        let ψ : ℂ → ℂ := fun w ↦
          spokeRotFromNext k (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β w)
        obtain ⟨hsp₀, hval₀⟩ := hev_v.self_of_nhds
        obtain ⟨g, hev_g⟩ := flatChartAt_eventuallyEq_smul_embed hconn hface
          (.spoke (M.facePerm⁻¹ d)) x ⟨ψ z₀.val, hsp₀⟩ (Subtype.ext (hval₀.symm.trans hz₀_val))
        have hψ_lin : ∀ w : ℂ, g • ψ w =
            ((g.rot : ℂ) * Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((φ₀ : ℂ) * Complex.I)) * vertBranchPower M v β w +
            ((g.rot : ℂ) * (wedgeApex k -
              Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k) +
              g.trans) := fun w ↦ by
          dsimp only [ψ]; rw [EuclideanMotion2D.smul_def, spokeRotFromNext_def]; ring
        have hcont_ψ : ContinuousAt ψ z₀.val := by
          have h1 := (analyticAt_vertBranchPower M v β hslit).continuousAt.const_mul
            (Complex.exp ((φ₀ : ℂ) * Complex.I))
          exact (continuous_spokeRotFromNext k).continuousAt.comp h1
        obtain ⟨Sv, hSv_ev, hSv_open, hz₀Sv⟩ := _root_.eventually_nhds_iff.mp hev_v
        obtain ⟨Wv, hWv_open, hWv_eq⟩ := isOpen_induced_iff.mp hSv_open
        have hz₀Wv : z₀.val ∈ Wv ∩ vertConeBall M v :=
          ⟨by have : z₀ ∈ Subtype.val ⁻¹' Wv := hWv_eq.symm ▸ hz₀Sv; exact this, z₀.property⟩
        refine hfinish β
          ((g.rot : ℂ) * Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₀ : ℂ) * Complex.I))
          ((g.rot : ℂ) * (wedgeApex k -
            Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k) +
            g.trans)
          (mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _))
            (Complex.exp_ne_zero _)) hslit ?_
        filter_upwards [(hWv_open.inter Metric.isOpen_ball).mem_nhds hz₀Wv,
          hcont_ψ.eventually hev_g] with w ⟨hwWv, hw_ball⟩ ⟨hw_sp, hch⟩
        have hwSv : (⟨w, hw_ball⟩ : vertConeBall M v) ∈ Sv := by rw [← hWv_eq]; exact hwWv
        obtain ⟨hsp_w, hval_w⟩ := hSv_ev _ hwSv
        have hsymm_w : e.symm w = equilateralSpokeEmbed hconn hface (M.facePerm⁻¹ d) ⟨_, hsp_w⟩ :=
          (equilateralChart_symm_apply hconn hface (.vert v) hw_ball).trans hval_w
        have hnot_cone : e.symm w ∉ equilateralConeSet hconn := by
          rw [hsymm_w]
          exact equilateralChartEmbed_not_mem_coneSet hconn hface (.spoke (M.facePerm⁻¹ d))
            ⟨_, hsp_w⟩
        rw [pullbackChart_apply_of_not_mem hnot_cone]
        have hsub : (⟨e.symm w, hnot_cone⟩ :
            {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}) =
            equilateralFlatChartEmbed hconn hface (.spoke (M.facePerm⁻¹ d)) ⟨_, hw_sp⟩ :=
          Subtype.ext hsymm_w
        rw [hsub, hch, hψ_lin]
    · -- Case 2: Smooth point `p ∉ equilateralConeSet hconn`.
      obtain ⟨j, y₀, hy₀⟩ := equilateralFlatChart_cover hconn hface ⟨p, hp_cone⟩
      have hy₀_val : equilateralChartEmbed hconn hface j.toChartIdx y₀ = p :=
        congrArg Subtype.val hy₀
      let c := equilateralChart hconn hface j.toChartIdx
      have hc_max : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (EquilateralSurface M hconn) :=
        equilateralChart_mem_maximalAtlas hconn hface j.toChartIdx
      obtain ⟨r, hr_pos, hball⟩ :=
        Metric.isOpen_iff.mp (equilateralFlatChartOpens M j).isOpen y₀.val y₀.property
      let shiftHomeo : ℂ ≃ₜ ℂ :=
        { toFun := fun z ↦ z - y₀.val, invFun := fun z ↦ z + y₀.val
          left_inv := fun z ↦ sub_add_cancel z y₀.val
          right_inv := fun z ↦ add_sub_cancel_right z y₀.val
          continuous_toFun := continuous_id.sub continuous_const
          continuous_invFun := continuous_id.add continuous_const }
      let shift : OpenPartialHomeomorph ℂ ℂ := shiftHomeo.toOpenPartialHomeomorph
      let e0 : OpenPartialHomeomorph (EquilateralSurface M hconn) ℂ := c.trans shift
      let U : Set (EquilateralSurface M hconn) := e0.source ∩ e0 ⁻¹' Metric.ball (0 : ℂ) r
      have hU_open : IsOpen U :=
        e0.continuousOn.isOpen_inter_preimage e0.open_source Metric.isOpen_ball
      let e : OpenPartialHomeomorph (EquilateralSurface M hconn) ℂ := e0.restr U
      have he0_max : e0 ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (EquilateralSurface M hconn) := by
        have hshift_mem : shift ∈ contDiffGroupoid 1 𝓘(ℂ) := by
          rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
          exact ⟨(contDiff_id.sub contDiff_const).contDiffOn,
            (contDiff_id.add contDiff_const).contDiffOn⟩
        rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]; intro e' he'
        have hc_compat := (IsManifold.mem_maximalAtlas_iff.mp hc_max) e' he'
        refine ⟨?_, ?_⟩
        · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.trans_assoc]
          exact (contDiffGroupoid 1 𝓘(ℂ)).trans ((contDiffGroupoid 1 𝓘(ℂ)).symm hshift_mem)
            hc_compat.1
        · rw [← OpenPartialHomeomorph.trans_assoc]
          exact (contDiffGroupoid 1 𝓘(ℂ)).trans hc_compat.2 hshift_mem
      have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (EquilateralSurface M hconn) :=
        restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) he0_max hU_open
      have hp_c : p ∈ c.source := by
        rw [equilateralChart_source]; exact ⟨y₀, hy₀_val⟩
      have hcp : c p = y₀.val := by
        rw [← hy₀_val]; exact equilateralChart_apply hconn hface j.toChartIdx y₀
      have hep : e p = 0 := by simp [e, e0, shift, shiftHomeo, hcp]
      have hp_src : p ∈ e.source := by
        have hpU : p ∈ U :=
          ⟨by simp [e0, shift, hp_c], by simp [e0, shift, shiftHomeo, hcp, hr_pos]⟩
        rw [OpenPartialHomeomorph.restr_source, interior_eq_iff_isOpen.mpr hU_open]
        exact ⟨hpU.1, hpU⟩
      have he_tgt : e.target = Metric.ball (0 : ℂ) r := by
        ext w; rw [OpenPartialHomeomorph.restr_target, interior_eq_iff_isOpen.mpr hU_open]
        constructor
        · rintro ⟨hw1, -, hw2⟩; simpa [e0.right_inv hw1] using hw2
        · intro hw
          have hw_e0 : w ∈ e0.target := by
            simp only [e0, shift, shiftHomeo, OpenPartialHomeomorph.trans_target,
              Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage]
            change w + y₀.val ∈ c.target
            rw [equilateralChart_target]
            exact hball (by
              rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
              simpa [add_sub_cancel_right] using hw)
          exact ⟨hw_e0, e0.map_target hw_e0, by simpa [e0.right_inv hw_e0] using hw⟩
      have h_iso : ∀ q ∈ e.source, q ∈ equilateralConeSet hconn → q = p := fun q hq hq_cone ↦ by
        have hqc : q ∈ c.source := hq.1.1
        rw [equilateralChart_source] at hqc
        obtain ⟨z, rfl⟩ := hqc
        exact (equilateralChartEmbed_not_mem_coneSet hconn hface j z hq_cone).elim
      refine ⟨r, e, hr_pos, he_max, hp_src, hep, he_tgt, h_iso, ?_⟩
      intro x hx_src
      have hxc : x.val ∈ c.source := hx_src.1.1
      have hcx_mem : c x.val ∈ equilateralFlatChartOpens M j := by
        have := c.map_source hxc
        rwa [equilateralChart_target] at this
      have hcx_embed : equilateralFlatChartEmbed hconn hface j ⟨c x.val, hcx_mem⟩ = x := by
        apply Subtype.ext
        calc equilateralChartEmbed hconn hface j.toChartIdx ⟨c x.val, hcx_mem⟩
            = c.symm (c x.val) :=
                (equilateralChart_symm_apply hconn hface j.toChartIdx hcx_mem).symm
          _ = x.val := c.left_inv hxc
      obtain ⟨g, hev_g⟩ := flatChartAt_eventuallyEq_smul_embed hconn hface j x
        ⟨c x.val, hcx_mem⟩ hcx_embed
      have hshift_tendsto : Filter.Tendsto (fun w : ℂ ↦ w +
          y₀.val) (𝓝 (e x.val)) (𝓝 (c x.val)) := by
        have : e x.val + y₀.val = c x.val := by simp [e, e0, shift, shiftHomeo]
        rw [← this]
        exact (continuousAt_id.add continuousAt_const).tendsto
      have hev_pb : pullbackChart (equilateralConeSet hconn) e
          (@chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x) =ᶠ[𝓝 (e x.val)]
          fun w ↦ (g.rot : ℂ) * w + ((g.rot : ℂ) * y₀.val + g.trans) := by
        filter_upwards [hshift_tendsto.eventually hev_g] with w ⟨hw_j, hch⟩
        have hsymm_w : e.symm w =
            equilateralChartEmbed hconn hface j.toChartIdx ⟨w + y₀.val, hw_j⟩ :=
          by
          change c.symm (w + y₀.val) = _
          exact equilateralChart_symm_apply hconn hface j.toChartIdx hw_j
        have hnot_cone : e.symm w ∉ equilateralConeSet hconn := by
          rw [hsymm_w]; exact equilateralChartEmbed_not_mem_coneSet hconn hface j ⟨w + y₀.val, hw_j⟩
        rw [pullbackChart_apply_of_not_mem hnot_cone]
        have hsub : (⟨e.symm w, hnot_cone⟩ :
            {q : EquilateralSurface M hconn // q ∉ equilateralConeSet hconn}) =
            equilateralFlatChartEmbed hconn hface j ⟨w + y₀.val, hw_j⟩ := Subtype.ext hsymm_w
        rw [hsub, hch, EuclideanMotion2D.smul_def]; ring
      have htrans_ev : ∀ᶠ w in 𝓝 (e x.val),
          HasDerivAt (pullbackChart (equilateralConeSet hconn) e
            (@chartAt ℂ _ _ _ (equilateralFlatChartedSpace hconn hface) x)) (g.rot : ℂ) w := by
        obtain ⟨W, hW_eq, hW_open, hexW⟩ := _root_.eventually_nhds_iff.mp hev_pb
        filter_upwards [hW_open.mem_nhds hexW] with w hw
        have h1 : HasDerivAt (fun z : ℂ ↦ (g.rot : ℂ) * z + ((g.rot : ℂ) * y₀.val + g.trans))
            (g.rot : ℂ) w := by
          have h0 := ((hasDerivAt_id w).const_mul (g.rot : ℂ)).add_const
            ((g.rot : ℂ) * y₀.val + g.trans)
          rwa [mul_one] at h0
        exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hw) hW_eq)
      have hω_p : equilateralConeAngle hconn p = 2 * Real.pi := by
        by_cases hv : ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v
        · obtain ⟨v, rfl⟩ := hv
          rw [equilateralConeAngle_vertexPoint]
          by_contra hne
          exact hp_cone ((mem_equilateralConeSet_iff hconn).mpr ⟨v, rfl, hne⟩)
        · push Not at hv; exact equilateralConeAngle_of_ne_vertexPoint hconn hv
      refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨logBranch, hlog⟩ := exists_local_logBranch_of_ne_zero (z₀ := e x.val) fun h0 ↦
          hne <| by
            calc x.val = e.symm (e x.val) := (e.left_inv hx_src).symm
              _ = e.symm (e p) := by rw [h0, hep]
              _ = p := e.left_inv hp_src
        refine ⟨(g.rot : ℂ), logBranch, Circle.coe_ne_zero _, ?_⟩
        filter_upwards [hlog, htrans_ev] with w ⟨hdiff, hexp⟩ hderiv
        have hzero : (equilateralConeAngle hconn p / (2 * Real.pi) - 1 : ℝ) = 0 := by
          rw [hω_p, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), sub_self]
        exact ⟨hdiff, hexp, by
          simpa only [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using hderiv⟩
      · exact ⟨(g.rot : ℂ), Circle.coe_ne_zero _, by simpa only [heq, hep] using htrans_ev⟩ }

/-! ### Part 3: Cone Set, Curvature, Gauss--Bonnet, and Smooth-Locus API -/

section ConeSurfaceAPI

/-- A point `p : EquilateralSurface M hconn` lies in the cone set of `equilateralConeSurface`
if and only if it is a vertex point whose cone angle differs from `2 * Real.pi`. -/
theorem equilateralConeSurface_coneSet_mem_iff {p : EquilateralSurface M hconn} :
    p ∈ @EuclideanConeSurface.coneSet _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) ↔
      ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v ∧
        equilateralVertexAngle M v ≠ 2 * Real.pi :=
  mem_equilateralConeSet_iff hconn

/-- The cone angle of `equilateralConeSurface` at `vertexPoint v` equals
`equilateralVertexAngle M v`. -/
@[simp] theorem equilateralConeSurface_coneAngle_vertexPoint (v : M.Vertex) :
    @EuclideanConeSurface.coneAngle _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      equilateralVertexAngle M v :=
  equilateralConeAngle_vertexPoint hconn v

/-- The discrete Gaussian curvature of `equilateralConeSurface` at `vertexPoint v` is
`2 * Real.pi - equilateralVertexAngle M v`. -/
@[simp] theorem equilateralConeSurface_curvature_vertexPoint (v : M.Vertex) :
    @EuclideanConeSurface.curvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      2 * Real.pi - equilateralVertexAngle M v := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  rw [EuclideanConeSurface.curvature_def, equilateralConeSurface_coneAngle_vertexPoint]

/-- For an `n`-angulation (`M.IsRegularFaceMap n`), the curvature at vertex `v` is
`2 * Real.pi - M.vertexDegree v * ((n - 2) * Real.pi / n)`. -/
theorem equilateralConeSurface_curvature_regularFaceMap {n : ℕ} (hreg : M.IsRegularFaceMap n)
    (v : M.Vertex) :
    @EuclideanConeSurface.curvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      2 * Real.pi - (M.vertexDegree v : ℝ) * (((n : ℝ) - 2) * Real.pi / (n : ℝ)) := by
  rw [equilateralConeSurface_curvature_vertexPoint,
    equilateralVertexAngle_of_isRegularFaceMap M hreg v, regularPolygonInteriorAngle_def]

/-- For a triangulation (`M.IsTriangulation`), the curvature at vertex `v` is
`(6 - M.vertexDegree v) * Real.pi / 3`. -/
theorem equilateralConeSurface_curvature_triangulation (htri : M.IsTriangulation) (v : M.Vertex) :
    @EuclideanConeSurface.curvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      (6 - (M.vertexDegree v : ℝ)) * Real.pi / 3 := by
  have hreg : M.IsRegularFaceMap 3 := (M.isRegularFaceMap_iff 3).mpr (M.isTriangulation_iff.mp htri)
  rw [equilateralConeSurface_curvature_regularFaceMap hconn hface hreg v]
  push_cast; ring

/-- For a quadrangulation (`M.IsQuadrangulation`), the curvature at vertex `v` is
`(4 - M.vertexDegree v) * Real.pi / 2`. -/
theorem equilateralConeSurface_curvature_quadrangulation (hquad : M.IsQuadrangulation)
    (v : M.Vertex) :
    @EuclideanConeSurface.curvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      (4 - (M.vertexDegree v : ℝ)) * Real.pi / 2 := by
  have hreg : M.IsRegularFaceMap 4 :=
    (M.isRegularFaceMap_iff 4).mpr (M.isQuadrangulation_iff.mp hquad)
  rw [equilateralConeSurface_curvature_regularFaceMap hconn hface hreg v]
  push_cast; ring

/-- For a hexangulation (`M.IsHexangulation`), the curvature at vertex `v` is
`(3 - M.vertexDegree v) * (2 * Real.pi) / 3`. -/
theorem equilateralConeSurface_curvature_hexangulation (hhex : M.IsHexangulation) (v : M.Vertex) :
    @EuclideanConeSurface.curvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)
        (vertexPoint (hconn := hconn) v) =
      (3 - (M.vertexDegree v : ℝ)) * (2 * Real.pi) / 3 := by
  have hreg : M.IsRegularFaceMap 6 :=
    (M.isRegularFaceMap_iff 6).mpr (M.isHexangulation_iff.mp hhex)
  rw [equilateralConeSurface_curvature_regularFaceMap hconn hface hreg v]
  push_cast; ring

/-- **Discrete Gauss--Bonnet Theorem for `equilateralConeSurface`**: the total curvature equals
`2 * Real.pi * M.eulerChar`. -/
theorem equilateralConeSurface_totalCurvature :
    @EuclideanConeSurface.totalCurvature _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) =
      2 * Real.pi * (M.eulerChar : ℝ) := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  classical
  rw [EuclideanConeSurface.totalCurvature_def]
  change ∑ p ∈ equilateralConeSet hconn, (equilateralConeSurface hconn hface).curvature p = _
  rw [equilateralConeSet, Finset.sum_image (fun _ _ _ _ h ↦ vertexPoint_injective h)]
  have hsum_eq :
      ∑ v ∈ Finset.univ.filter (fun v : M.Vertex ↦ equilateralVertexAngle M v ≠ 2 * Real.pi),
        (equilateralConeSurface hconn hface).curvature (vertexPoint (hconn := hconn) v) =
      ∑ v : M.Vertex, (2 * Real.pi - equilateralVertexAngle M v) := by
    rw [Finset.sum_congr rfl fun v _ ↦ equilateralConeSurface_curvature_vertexPoint hconn hface v]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv_not ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv_not
    rw [hv_not, sub_self]
  rw [hsum_eq, sum_equilateralCurvature_eq_two_pi_mul_eulerChar M]

/-- Every dart barycenter lies in the smooth locus of `equilateralConeSurface`. -/
theorem dartCenter_mem_smoothLocus (d : M.D) :
    dartCenter (hconn := hconn) d ∉
      @EuclideanConeSurface.coneSet _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) := by
  rw [equilateralConeSurface_coneSet_mem_iff]
  rintro ⟨v, hv, -⟩
  exact dartCenter_ne_vertexPoint d v hv

/-- Every face center lies in the smooth locus of `equilateralConeSurface`. -/
theorem faceCenter_mem_smoothLocus (f : M.Face) :
    faceCenter (hconn := hconn) f ∉
      @EuclideanConeSurface.coneSet _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) := by
  rw [equilateralConeSurface_coneSet_mem_iff]
  rintro ⟨v, hv, -⟩
  exact vertexPoint_ne_faceCenter v f hv.symm

/-- A vertex point lies in the smooth locus of `equilateralConeSurface` if and only if its cone
angle equals `2 * Real.pi`. -/
theorem vertexPoint_mem_smoothLocus_iff (v : M.Vertex) :
    vertexPoint (hconn := hconn) v ∉
        @EuclideanConeSurface.coneSet _ _ (equilateralChartedSpace hconn hface)
          (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) ↔
      equilateralVertexAngle M v = 2 * Real.pi := by
  rw [equilateralConeSurface_coneSet_mem_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ h ⟨v, rfl, hne⟩, fun hv ⟨w, hvw, hne⟩ ↦ ?_⟩
  rw [← vertexPoint_injective hvw] at hne
  exact hne hv

/-! ### Part 4: Explicit Flat-Atlas Coordinate Charts and Transitions -/

/-- Explicit flat edge chart on `(equilateralConeSurface hconn hface).SmoothLocus` for dart `d`. -/
def equilateralFlatEdgeChart (d : M.D) :
    OpenPartialHomeomorph
      (@EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) ℂ :=
  equilateralFlatChart hconn hface (.edge d)

/-- Explicit flat face chart on `(equilateralConeSurface hconn hface).SmoothLocus` for face `f`. -/
def equilateralFlatFaceChart (f : M.Face) :
    OpenPartialHomeomorph
      (@EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) ℂ :=
  equilateralFlatChart hconn hface (.face f)

/-- Explicit flat spoke chart on `(equilateralConeSurface hconn hface).SmoothLocus` for dart `d`. -/
def equilateralFlatSpokeChart (d : M.D) :
    OpenPartialHomeomorph
      (@EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) ℂ :=
  equilateralFlatChart hconn hface (.spoke d)

/-- Explicit flat regular-vertex chart on `(equilateralConeSurface hconn hface).SmoothLocus` for a
regular vertex `v` (`equilateralVertexAngle M v = 2 * Real.pi`). -/
def equilateralFlatVertChart (v : M.Vertex) (hv : equilateralVertexAngle M v = 2 * Real.pi) :
    OpenPartialHomeomorph
      (@EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) ℂ :=
  equilateralFlatChart hconn hface (.regVert v hv)

/-- The four families of explicit flat charts cover
`(equilateralConeSurface hconn hface).SmoothLocus`. -/
theorem equilateralFlatCharts_cover :
    ∀ x : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
        (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface),
      (∃ f : M.Face, x ∈ (equilateralFlatFaceChart hconn hface f).source) ∨
      (∃ d : M.D, x ∈ (equilateralFlatEdgeChart hconn hface d).source) ∨
      (∃ d : M.D, x ∈ (equilateralFlatSpokeChart hconn hface d).source) ∨
      (∃ (v : M.Vertex) (hv : equilateralVertexAngle M v = 2 * Real.pi),
        x ∈ (equilateralFlatVertChart hconn hface v hv).source) := by
  intro x
  obtain ⟨i, y, hy⟩ := equilateralFlatChart_cover hconn hface x
  cases i with
  | face f =>
    exact Or.inl ⟨f, by
      rw [equilateralFlatFaceChart, equilateralFlatChart_source]; exact ⟨y, hy⟩⟩
  | edge d =>
    exact Or.inr (Or.inl ⟨d, by
      rw [equilateralFlatEdgeChart, equilateralFlatChart_source]; exact ⟨y, hy⟩⟩)
  | spoke d =>
    exact Or.inr (Or.inr (Or.inl ⟨d, by
      rw [equilateralFlatSpokeChart, equilateralFlatChart_source]; exact ⟨y, hy⟩⟩))
  | regVert v hv =>
    exact Or.inr (Or.inr (Or.inr ⟨v, hv, by
      rw [equilateralFlatVertChart, equilateralFlatChart_source]; exact ⟨y, hy⟩⟩))

/-- Every explicit flat chart `equilateralFlatChart hconn hface i` belongs to the maximal
`(EuclideanMotion2D, ℂ)`-atlas of `(equilateralConeSurface hconn hface).SmoothLocus`. -/
theorem equilateralFlatChart_mem_maximalAtlas (i : EquilateralFlatChartIdx M) :
    equilateralFlatChart hconn hface i ∈
      @StructureGroupoid.maximalAtlas ℂ
        (@EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
          (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) _ _
        (@EuclideanConeSurface.instChartedSpaceSmoothLocus _ _ (equilateralChartedSpace hconn hface)
          (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface))
        (smulGroupoid EuclideanMotion2D ℂ) := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  exact subset_maximalAtlas _ ⟨i, rfl⟩

/-- On any overlap of two explicit flat charts `equilateralFlatChart i` and `equilateralFlatChart j`
at `x`, there is a unique `g : EuclideanMotion2D` such that
`equilateralFlatChart j =ᶠ[𝓝 x] (g • equilateralFlatChart i ·)`. -/
theorem equilateralFlatChart_transition_exists (i j : EquilateralFlatChartIdx M)
    {x : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hi : x ∈ (equilateralFlatChart hconn hface i).source)
    (hj : x ∈ (equilateralFlatChart hconn hface j).source) :
    ∃! g : EuclideanMotion2D,
      equilateralFlatChart hconn hface j =ᶠ[𝓝 x]
        fun w ↦ g • equilateralFlatChart hconn hface i w := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  have htrans : (equilateralFlatChart hconn hface i).symm.trans
      (equilateralFlatChart hconn hface j) ∈ smulGroupoid EuclideanMotion2D ℂ :=
    (smulGroupoid EuclideanMotion2D ℂ).compatible_of_mem_maximalAtlas
      (M := (equilateralConeSurface hconn hface).SmoothLocus)
      (equilateralFlatChart_mem_maximalAtlas hconn hface i)
      (equilateralFlatChart_mem_maximalAtlas hconn hface j)
  have hmem_src : equilateralFlatChart hconn hface i x ∈
      ((equilateralFlatChart hconn hface i).symm.trans
        (equilateralFlatChart hconn hface j)).source := by
    refine ⟨(equilateralFlatChart hconn hface i).map_source hi, ?_⟩
    simp only [OpenPartialHomeomorph.symm_symm, mem_preimage,
      (equilateralFlatChart hconn hface i).left_inv hi]
    exact hj
  obtain ⟨g₀, hg₀_ev, hg₀_uniq⟩ := existsUnique_smul_eventuallyEq (G := EuclideanMotion2D)
    (smulPregroupoid_property.mpr (mem_smulGroupoid_iff.mp htrans))
    ⟨equilateralFlatChart hconn hface i x, hmem_src⟩
  refine ⟨g₀, ?_, fun g hg ↦ hg₀_uniq g ?_⟩
  · filter_upwards [((equilateralFlatChart hconn hface i).continuousAt hi).eventually hg₀_ev,
      (equilateralFlatChart hconn hface i).eventually_left_inverse hi] with w hw hws
    change equilateralFlatChart hconn hface j
        ((equilateralFlatChart hconn hface i).symm (equilateralFlatChart hconn hface i w)) =
      g₀ • equilateralFlatChart hconn hface i w at hw
    rwa [hws] at hw
  · filter_upwards [((equilateralFlatChart hconn hface i).tendsto_symm hi).eventually hg,
      (equilateralFlatChart hconn hface i).eventually_right_inverse' hi] with y hy hyt
    change equilateralFlatChart hconn hface j ((equilateralFlatChart hconn hface i).symm y) =
      g • equilateralFlatChart hconn hface i ((equilateralFlatChart hconn hface i).symm y) at hy
    rwa [hyt] at hy

end ConeSurfaceAPI

end EquilateralMetric

end TauCeti
