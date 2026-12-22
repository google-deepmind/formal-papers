module

public import PaperLib.Geometry.EuclideanConeSurface.EquilateralOverlap

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Holomorphic Atlas and Riemann Surface Structure on `EquilateralSurface`

Given a finite connected ribbon graph `M : PaperLib.RibbonGraph.{0}` with all face degrees at least
`3`, this module glues the four open coordinate embeddings (`face`, `edge`, `spoke`, `vert`) into
the canonical complex $1$-manifold (Riemann surface) structure (`equilateralChartedSpace`,
`equilateralIsManifold`) on `TauCeti.EquilateralSurface M hconn`, and exposes each glued chart as
an explicit `OpenPartialHomeomorph` belonging to the maximal $C^1$-holomorphic atlas.

## Main declarations

- `TauCeti.EquilateralChartIdx`, `TauCeti.equilateralChartOpens`, `TauCeti.equilateralChartEmbed`,
  `TauCeti.nonempty_equilateralChartOpens`, `TauCeti.isOpenEmbedding_equilateralChartEmbed`,
  `TauCeti.equilateralChart_cover`, `TauCeti.equilateralChart_deck`.
- `TauCeti.equilateralChartedSpace`, `TauCeti.equilateralIsManifold`: canonical Riemann surface
  structure on `EquilateralSurface M hconn`.
- `TauCeti.equilateralChart`, `TauCeti.equilateralChart_source`, `TauCeti.equilateralChart_target`,
  `TauCeti.equilateralChart_apply`, `TauCeti.equilateralChart_symm_apply`,
  `TauCeti.equilateralChart_mem_maximalAtlas`: explicit `OpenPartialHomeomorph` charts in the
  maximal holomorphic atlas.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace TauCeti

open PaperLib
section EquilateralAtlas

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-! ### Part 1: Gluing Data and Chart Index Family -/

/-- Index type for the four families of holomorphic coordinate charts covering
`EquilateralSurface M hconn`. -/
inductive EquilateralChartIdx (M : RibbonGraph.{0}) where
  | face (f : M.Face)
  | edge (d : M.D)
  | spoke (d : M.D)
  | vert (v : M.Vertex)

/-- Open complex domain associated to each chart index `i : EquilateralChartIdx M`. -/
@[expose] def equilateralChartOpens (M : RibbonGraph.{0}) : EquilateralChartIdx M → Opens ℂ
  | .face f => ⟨faceCenterBall (M.faceDegree f), Metric.isOpen_ball⟩
  | .edge d => ⟨edgeDiamond M d, isOpen_edgeDiamond M d⟩
  | .spoke d => ⟨spokeDiamond (M.faceDegree (M.faceOf d)), isOpen_spokeDiamond _⟩
  | .vert v => ⟨vertConeBall M v, Metric.isOpen_ball⟩

include hface in
/-- Every chart domain `equilateralChartOpens M i` is nonempty when all face degrees are `≥ 3`. -/
theorem nonempty_equilateralChartOpens (i : EquilateralChartIdx M) :
    Nonempty (equilateralChartOpens M i) := by
  cases i with
  | face f => exact ⟨⟨0, zero_mem_faceCenterBall (hface f)⟩⟩
  | edge d => exact ⟨⟨(1 / 2 : ℝ), half_mem_edgeDiamond hface d⟩⟩
  | spoke d => exact ⟨⟨_, spokeMidpoint_mem_spokeDiamond (hface (M.faceOf d))⟩⟩
  | vert v => exact ⟨⟨0, zero_mem_vertConeBall M v⟩⟩

/-- Coordinate embedding from `(equilateralChartOpens M i : Type)` into
`EquilateralSurface M hconn`. -/
@[expose] def equilateralChartEmbed (i : EquilateralChartIdx M) :
    equilateralChartOpens M i → EquilateralSurface M hconn :=
  match i with
  | .face f => equilateralFaceEmbed hconn hface f
  | .edge d => equilateralEdgeEmbed hconn hface d
  | .spoke d => equilateralSpokeEmbed hconn hface d
  | .vert v => equilateralVertEmbed hconn hface v

/-- Each of the four equilateral chart embeddings is an open embedding. -/
theorem isOpenEmbedding_equilateralChartEmbed (i : EquilateralChartIdx M) :
    IsOpenEmbedding (equilateralChartEmbed hconn hface i) := by
  cases i with
  | face f => exact isOpenEmbedding_equilateralFaceEmbed hconn hface f
  | edge d => exact isOpenEmbedding_equilateralEdgeEmbed hconn hface d
  | spoke d => exact isOpenEmbedding_equilateralSpokeEmbed hconn hface d
  | vert v => exact isOpenEmbedding_equilateralVertEmbed hconn hface v

/-- Joint surjectivity of the four chart families onto `EquilateralSurface M hconn`. -/
theorem equilateralChart_cover (p : EquilateralSurface M hconn) :
    ∃ (i : EquilateralChartIdx M) (y : equilateralChartOpens M i),
      equilateralChartEmbed hconn hface i y = p := by
  by_cases hv : ∃ v : M.Vertex, p = vertexPoint (hconn := hconn) v
  · obtain ⟨v, rfl⟩ := hv
    exact ⟨.vert v, ⟨0, zero_mem_vertConeBall M v⟩, equilateralVertEmbed_zero hconn hface v⟩
  · push Not at hv
    rcases equilateralNonVert_cover hconn hface hv with ⟨f, u, hu⟩ | ⟨d, w, hw⟩ | ⟨d, w, hw⟩
    · exact ⟨.face f, u, hu⟩
    · exact ⟨.edge d, w, hw⟩
    · exact ⟨.spoke d, w, hw⟩

/-! ### Part 2: Local Analytic Factorization and Holomorphic Overlap Transitions -/

/-- Helper composing a local analytic factorization `φ₁ =ᶠ e₁ ∘ ψ₁`, an `EuclideanMotion2D`
overlap `e₁ =ᶠ e₂ ∘ (g • ·)`, and `φ₂ =ᶠ e₂ ∘ ψ₂` (`deriv ψ₂ ≠ 0`) into a `C^1` local transition
`T` with `φ₂ ∘ T =ᶠ φ₁`. -/
private theorem exists_contMDiffAt_transition_of_analytic_factor {U₁ U₂ V₁ V₂ : Opens ℂ}
    {φ₁ : U₁ → EquilateralSurface M hconn} {φ₂ : U₂ → EquilateralSurface M hconn}
    {e₁ : V₁ → EquilateralSurface M hconn} {e₂ : V₂ → EquilateralSurface M hconn}
    {x₁ : U₁} {x₂ : U₂}
    {ψ₁ : ℂ → ℂ} {ψ₂ : ℂ → ℂ}
    (hψ₁_an : AnalyticAt ℂ ψ₁ x₁.val)
    (hψ₂_an : AnalyticAt ℂ ψ₂ x₂.val) (hψ₂_der : deriv ψ₂ x₂.val ≠ 0)
    (hev₁ : ∀ᶠ x : U₁ in 𝓝 x₁, ∃ h₁ : ψ₁ x.val ∈ V₁, φ₁ x = e₁ ⟨ψ₁ x.val, h₁⟩)
    (hev₂ : ∀ᶠ y : U₂ in 𝓝 x₂, ∃ h₂ : ψ₂ y.val ∈ V₂, φ₂ y = e₂ ⟨ψ₂ y.val, h₂⟩)
    (hxy : φ₁ x₁ = φ₂ x₂)
    (hov : ∀ (a : V₁) (b : V₂), e₁ a = e₂ b →
      ∃ g : EuclideanMotion2D, g • a.val = b.val ∧
        ∀ᶠ a' : V₁ in 𝓝 a, ∃ hm : g • a'.val ∈ V₂, e₁ a' = e₂ ⟨g • a'.val, hm⟩) :
    ∃ T : U₁ → U₂, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 T x₁ ∧ φ₂ ∘ T =ᶠ[𝓝 x₁] φ₁ := by
  obtain ⟨hv₁, hφ₁_x₁⟩ := hev₁.self_of_nhds
  obtain ⟨hv₂, hφ₂_x₂⟩ := hev₂.self_of_nhds
  obtain ⟨g, hgab, hev_g⟩ := hov ⟨ψ₁ x₁.val, hv₁⟩ ⟨ψ₂ x₂.val, hv₂⟩
    (hφ₁_x₁.symm.trans (hxy.trans hφ₂_x₂))
  obtain ⟨S₂, hS₂_ev, hS₂_open, hx₂S₂⟩ := _root_.eventually_nhds_iff.mp hev₂
  obtain ⟨W₂, hW₂_open, hW₂_eq⟩ := isOpen_induced_iff.mp hS₂_open
  have hx₂W₂ : x₂.val ∈ W₂ ∩ U₂ :=
    ⟨by have : x₂ ∈ Subtype.val ⁻¹' W₂ := hW₂_eq.symm ▸ hx₂S₂; exact this, x₂.property⟩
  set L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hψ₂_der)
  have hfderiv₂ : fderiv ℂ ψ₂ x₂.val = (L : ℂ →L[ℂ] ℂ) :=
    hψ₂_an.differentiableAt.hasDerivAt.hasFDerivAt.fderiv
  obtain ⟨Θ, hΘ_coe, hx₂Θ, hΘ_sub, -, hΘ_symm_an⟩ :=
    hψ₂_an.exists_openPartialHomeomorph hfderiv₂ ((hW₂_open.inter U₂.isOpen).mem_nhds hx₂W₂)
  have hΘx₂ : Θ x₂.val = g • ψ₁ x₁.val := by rw [hΘ_coe]; exact hgab.symm
  have hgψ₁_tgt : g • ψ₁ x₁.val ∈ Θ.target := hΘx₂ ▸ Θ.map_source hx₂Θ
  have hgψ₁_an : AnalyticAt ℂ (fun z : ℂ ↦ g • ψ₁ z) x₁.val := by
    simp only [EuclideanMotion2D.smul_def]
    exact (analyticAt_const.mul hψ₁_an).add analyticAt_const
  have hF_an : AnalyticAt ℂ (fun z : ℂ ↦ Θ.symm (g • ψ₁ z)) x₁.val :=
    AnalyticAt.comp (g := Θ.symm) (f := fun z : ℂ ↦ g • ψ₁ z)
      (hΘ_symm_an _ hgψ₁_tgt) hgψ₁_an
  have hF_mem_ev : ∀ᶠ x : U₁ in 𝓝 x₁, Θ.symm (g • ψ₁ x.val) ∈ Θ.source ∧
      g • ψ₁ x.val ∈ Θ.target := by
    have hc : ContinuousAt (fun x : U₁ ↦ g • ψ₁ x.val) x₁ :=
      ((continuous_const_smul g).continuousAt.comp hψ₁_an.continuousAt).comp
        continuous_subtypeVal.continuousAt
    filter_upwards [hc.eventually (Θ.open_target.mem_nhds hgψ₁_tgt)] with x hx_tgt
    exact ⟨Θ.map_target hx_tgt, hx_tgt⟩
  classical
  let T : U₁ → U₂ := fun x ↦
    if hm : Θ.symm (g • ψ₁ x.val) ∈ U₂ then ⟨Θ.symm (g • ψ₁ x.val), hm⟩ else x₂
  have hT_val_ev : Subtype.val ∘ T =ᶠ[𝓝 x₁] fun x : U₁ ↦ Θ.symm (g • ψ₁ x.val) := by
    filter_upwards [hF_mem_ev] with x ⟨hx_src, _⟩
    have hm : Θ.symm (g • ψ₁ x.val) ∈ U₂ := (hΘ_sub hx_src).2
    simp only [Function.comp_apply, T, hm, ↓reduceDIte]
  have hT_contMDiff : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 T x₁ := by
    rw [← ContMDiffAt.subtypeVal_comp_iff U₂]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hT_val_ev
    have hdiff : ContDiffAt ℂ 1 (fun z : ℂ ↦ Θ.symm (g • ψ₁ z)) x₁.val :=
      hF_an.contDiffAt (n := 1)
    exact (contMDiffAt_iff_contDiffAt.mpr hdiff).comp x₁ contMDiff_subtypeVal.contMDiffAt
  refine ⟨T, hT_contMDiff, ?_⟩
  obtain ⟨Sg, hSg_ev, hSg_open, hv₁Sg⟩ := _root_.eventually_nhds_iff.mp hev_g
  obtain ⟨Wg, hWg_open, hWg_eq⟩ := isOpen_induced_iff.mp hSg_open
  have hv₁Wg : ψ₁ x₁.val ∈ Wg := by
    have : (⟨ψ₁ x₁.val, hv₁⟩ : V₁) ∈ Subtype.val ⁻¹' Wg := hWg_eq.symm ▸ hv₁Sg; exact this
  have hψ₁_cont : ContinuousAt (fun x : U₁ ↦ ψ₁ x.val) x₁ :=
    hψ₁_an.continuousAt.comp continuous_subtypeVal.continuousAt
  filter_upwards [hev₁, hF_mem_ev, hψ₁_cont.eventually (hWg_open.mem_nhds hv₁Wg)] with x
    ⟨hv₁_x, hφ₁_x⟩ ⟨hx_src, hx_tgt⟩ hx_Wg
  obtain ⟨hx_W₂, hx_U₂⟩ := hΘ_sub hx_src
  have hx_U₂' : Θ.symm (g • ψ₁ x.val) ∈ U₂ := hx_U₂
  have hTx : T x = ⟨Θ.symm (g • ψ₁ x.val), hx_U₂'⟩ := by simp only [T, hx_U₂', ↓reduceDIte]
  have hTx_S₂ : T x ∈ S₂ := by rw [hTx, ← hW₂_eq]; exact hx_W₂
  obtain ⟨hv₂_Tx, hφ₂_Tx⟩ := hS₂_ev (T x) hTx_S₂
  have hv₁_Sg : (⟨ψ₁ x.val, hv₁_x⟩ : V₁) ∈ Sg := by rw [← hWg_eq]; exact hx_Wg
  obtain ⟨hm_g, he_g⟩ := hSg_ev _ hv₁_Sg
  have hψ₂_Tx : ψ₂ (T x).val = g • ψ₁ x.val := by
    rw [hTx]; change ψ₂ (Θ.symm (g • ψ₁ x.val)) = g • ψ₁ x.val
    rw [← hΘ_coe]; exact Θ.right_inv hx_tgt
  calc (φ₂ ∘ T) x = e₂ ⟨ψ₂ (T x).val, hv₂_Tx⟩ := hφ₂_Tx
    _ = e₂ ⟨g • ψ₁ x.val, hm_g⟩ := congrArg e₂ (Subtype.ext hψ₂_Tx)
    _ = e₁ ⟨ψ₁ x.val, hv₁_x⟩ := he_g.symm
    _ = φ₁ x := hφ₁_x.symm

/-- Every chart `(i, x)` at a point distinct from all vertices and face centers locally factors via
an analytic map with nonzero derivative into either an `edge` or a `spoke` chart. -/
private theorem chart_analytic_factor_edge_or_spoke (i : EquilateralChartIdx M)
    (x : equilateralChartOpens M i)
    (hnot_vert : ∀ v : M.Vertex, equilateralChartEmbed hconn hface i x ≠
      vertexPoint (hconn := hconn) v)
    (hnot_fc : ∀ f : M.Face, equilateralChartEmbed hconn hface i x ≠
      faceCenter (hconn := hconn) f) :
    (∃ (d : M.D) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ x.val ∧ deriv ψ x.val ≠ 0 ∧
      ∀ᶠ x' : equilateralChartOpens M i in 𝓝 x,
        ∃ hm : ψ x'.val ∈ equilateralChartOpens M (.edge d),
          equilateralChartEmbed hconn hface i x' =
            equilateralEdgeEmbed hconn hface d ⟨ψ x'.val, hm⟩) ∨
    (∃ (d : M.D) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ x.val ∧ deriv ψ x.val ≠ 0 ∧
      ∀ᶠ x' : equilateralChartOpens M i in 𝓝 x,
        ∃ hm : ψ x'.val ∈ equilateralChartOpens M (.spoke d),
          equilateralChartEmbed hconn hface i x' =
            equilateralSpokeEmbed hconn hface d ⟨ψ x'.val, hm⟩) := by
  cases i with
  | edge d =>
    exact Or.inl ⟨d, id, analyticAt_id, by simp, Filter.Eventually.of_forall fun x' ↦
        ⟨x'.property, rfl⟩⟩
  | spoke d =>
    exact Or.inr ⟨d, id, analyticAt_id, by simp, Filter.Eventually.of_forall fun x' ↦
        ⟨x'.property, rfl⟩⟩
  | face f =>
    have hx0 : x.val ≠ 0 := fun h0 ↦ hnot_fc f
      ((equilateralFaceEmbed_eq_faceCenter_iff hconn hface f f x).mpr ⟨rfl, h0⟩)
    rcases equilateralFaceEmbed_eventually_edge_or_spoke hconn hface f x hx0 with
      ⟨j, hev⟩ | ⟨j, hev⟩
    · refine Or.inl ⟨faceCycleDart M f j, fun z ↦ faceToWedgeMotion (M.faceDegree f) j • z,
        EuclideanMotion2D.analyticAt_smul _ _, ?_, hev⟩
      rw [EuclideanMotion2D.deriv_smul]; exact Circle.coe_ne_zero _
    · refine Or.inr ⟨faceCycleDart M f j, fun z ↦ faceToWedgeMotion (M.faceDegree f) j • z,
        EuclideanMotion2D.analyticAt_smul _ _, ?_, hev⟩
      rw [EuclideanMotion2D.deriv_smul]; exact Circle.coe_ne_zero _
  | vert v =>
    have hx0 : x.val ≠ 0 := fun h0 ↦ hnot_vert v
      ((equilateralVertEmbed_eq_vertexPoint_iff hconn hface v v x).mpr ⟨rfl, h0⟩)
    have hb := vertUnfoldedAngle_bounds hface v x.val
    set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
    have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
    rcases eq_or_lt_of_le hj.1 with hray | hgt
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_edge hconn hface v x hx0 j hray.symm
      exact Or.inl ⟨vertCycleDart M v j, vertBranchPower M v _,
        analyticAt_vertBranchPower M v _ hslit, deriv_vertBranchPower_ne_zero hface v _ hslit, hev⟩
    · obtain ⟨hev, hslit⟩ := equilateralVertEmbed_eventuallyEq_spoke hconn hface v x hx0 j hgt hj.2
      set d := vertCycleDart M v j; set k := M.faceDegree (M.faceOf d)
      set φ₀ := vertUnfoldedAngle M v x.val - vertAngularOffset M v j.val
      set β := 2 * Real.pi / equilateralVertexAngle M v * vertUnfoldedAngle M v x.val
      let ψ : ℂ → ℂ := fun w ↦
        spokeRotFromNext k (Complex.exp ((φ₀ : ℂ) * Complex.I) * vertBranchPower M v β w)
      have hψ_eq : ψ = fun w ↦ wedgeApex k +
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₀ : ℂ) * Complex.I)) * vertBranchPower M v β w -
          Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k := by
        funext w; dsimp only [ψ]; rw [spokeRotFromNext_def]; ring
      have hψ_an : AnalyticAt ℂ ψ x.val := by
        rw [hψ_eq]
        exact (analyticAt_const.add
          (analyticAt_const.mul (analyticAt_vertBranchPower M v β hslit))).sub analyticAt_const
      have hψ_der : deriv ψ x.val ≠ 0 := by
        have h1 := (hasDerivAt_vertBranchPower v β hslit).const_mul
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₀ : ℂ) * Complex.I))
        have h2 := (h1.const_add (wedgeApex k)).sub_const
          (Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * wedgeApex k)
        rw [hψ_eq, h2.deriv]
        refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) ?_
        rw [← (hasDerivAt_vertBranchPower v β hslit).deriv]
        exact deriv_vertBranchPower_ne_zero hface v β hslit
      exact Or.inr ⟨M.facePerm⁻¹ d, ψ, hψ_an, hψ_der, hev⟩

/-- Holomorphic transition compatibility (`C^1` local deck map) between any two overlapping
equilateral charts. -/
theorem equilateralChart_deck (j k : EquilateralChartIdx M)
    (x : equilateralChartOpens M j) (y : equilateralChartOpens M k)
    (hxy : equilateralChartEmbed hconn hface j x = equilateralChartEmbed hconn hface k y) :
    ∃ T : equilateralChartOpens M j → equilateralChartOpens M k,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 T x ∧
        equilateralChartEmbed hconn hface k ∘ T =ᶠ[𝓝 x] equilateralChartEmbed hconn hface j := by
  by_cases hv : ∃ v : M.Vertex, equilateralChartEmbed hconn hface j x =
      vertexPoint (hconn := hconn) v
  · obtain ⟨v, hvx⟩ := hv
    have hvy : equilateralChartEmbed hconn hface k y = vertexPoint (hconn := hconn) v :=
      hxy.symm.trans hvx
    cases j with
    | face f => exact (equilateralFaceEmbed_ne_vertexPoint hconn hface f x v hvx).elim
    | edge d => exact (equilateralEdgeEmbed_ne_vertexPoint hconn hface d x v hvx).elim
    | spoke d => exact (equilateralSpokeEmbed_ne_vertexPoint hconn hface d x v hvx).elim
    | vert v₁ =>
      cases k with
      | face f => exact (equilateralFaceEmbed_ne_vertexPoint hconn hface f y v hvy).elim
      | edge d => exact (equilateralEdgeEmbed_ne_vertexPoint hconn hface d y v hvy).elim
      | spoke d => exact (equilateralSpokeEmbed_ne_vertexPoint hconn hface d y v hvy).elim
      | vert v₂ =>
        obtain ⟨rfl, -⟩ :=
          (equilateralVertEmbed_eq_vertexPoint_iff hconn hface v₁ v x).mp hvx
        obtain ⟨hv₂, -⟩ :=
          (equilateralVertEmbed_eq_vertexPoint_iff hconn hface v₂ v₁ y).mp hvy
        cases hv₂
        exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
  · push Not at hv
    by_cases hf : ∃ f : M.Face, equilateralChartEmbed hconn hface j x =
        faceCenter (hconn := hconn) f
    · obtain ⟨f, hfx⟩ := hf
      have hfy : equilateralChartEmbed hconn hface k y = faceCenter (hconn := hconn) f :=
        hxy.symm.trans hfx
      cases j with
      | edge d => exact (equilateralEdgeEmbed_ne_faceCenter hconn hface d x f hfx).elim
      | spoke d => exact (equilateralSpokeEmbed_ne_faceCenter hconn hface d x f hfx).elim
      | vert v => exact (equilateralVertEmbed_ne_faceCenter hconn hface v x f hfx).elim
      | face f₁ =>
        cases k with
        | edge d => exact (equilateralEdgeEmbed_ne_faceCenter hconn hface d y f hfy).elim
        | spoke d => exact (equilateralSpokeEmbed_ne_faceCenter hconn hface d y f hfy).elim
        | vert v => exact (equilateralVertEmbed_ne_faceCenter hconn hface v y f hfy).elim
        | face f₂ =>
          obtain ⟨rfl, -⟩ :=
            (equilateralFaceEmbed_eq_faceCenter_iff hconn hface f₁ f x).mp hfx
          obtain ⟨hf₂, -⟩ :=
            (equilateralFaceEmbed_eq_faceCenter_iff hconn hface f₂ f₁ y).mp hfy
          cases hf₂
          exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
    · push Not at hf
      have hvy : ∀ v, equilateralChartEmbed hconn hface k y ≠ vertexPoint (hconn := hconn) v :=
        fun v h ↦ hv v (hxy.trans h)
      have hfy : ∀ f, equilateralChartEmbed hconn hface k y ≠ faceCenter (hconn := hconn) f :=
        fun f h ↦ hf f (hxy.trans h)
      obtain ⟨hov_ee, hov_ss, hov_se⟩ := edge_or_spoke_overlap_smul hconn hface
      rcases chart_analytic_factor_edge_or_spoke hconn hface j x hv hf with
        ⟨d₁, ψ₁, hψ₁_an, -, hev₁⟩ | ⟨d₁, ψ₁, hψ₁_an, -, hev₁⟩ <;>
        rcases chart_analytic_factor_edge_or_spoke hconn hface k y hvy hfy with
          ⟨d₂, ψ₂, hψ₂_an, hψ₂_der, hev₂⟩ | ⟨d₂, ψ₂, hψ₂_an, hψ₂_der, hev₂⟩
      · exact exists_contMDiffAt_transition_of_analytic_factor hconn hψ₁_an hψ₂_an hψ₂_der
          hev₁ hev₂ hxy (hov_ee d₁ d₂)
      · exact exists_contMDiffAt_transition_of_analytic_factor hconn hψ₁_an hψ₂_an hψ₂_der
          hev₁ hev₂ hxy (edge_spoke_overlap_smul hconn hface d₁ d₂)
      · exact exists_contMDiffAt_transition_of_analytic_factor hconn hψ₁_an hψ₂_an hψ₂_der
          hev₁ hev₂ hxy (hov_se d₁ d₂)
      · exact exists_contMDiffAt_transition_of_analytic_factor hconn hψ₁_an hψ₂_an hψ₂_der
          hev₁ hev₂ hxy (hov_ss d₁ d₂)

/-! ### Part 3: Glued Riemann Surface Structure and Maximal-Atlas Charts -/

/-- Canonical `ChartedSpace ℂ` structure on `EquilateralSurface M hconn` glued from the four open
coordinate embeddings (`face`, `edge`, `spoke`, `vert`). -/
@[instance_reducible]
def equilateralChartedSpace : ChartedSpace ℂ (EquilateralSurface M hconn) :=
  chartedSpaceOfIsOpenEmbedding (H := ℂ) (isOpenEmbedding_equilateralChartEmbed hconn hface)
    (equilateralChart_cover hconn hface)

/-- `EquilateralSurface M hconn` equipped with `equilateralChartedSpace` is a $C^1$ complex
$1$-manifold (Riemann surface). -/
theorem equilateralIsManifold :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 (EquilateralSurface M hconn) _
      (equilateralChartedSpace hconn hface) :=
  isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := 1)
    (isOpenEmbedding_equilateralChartEmbed hconn hface)
    (equilateralChart_cover hconn hface)
    (equilateralChart_deck hconn hface)

/-- Explicit `OpenPartialHomeomorph` coordinate chart `EquilateralSurface M hconn → ℂ` inverting
`equilateralChartEmbed hconn hface i` onto `equilateralChartOpens M i`. -/
def equilateralChart (i : EquilateralChartIdx M) :
    OpenPartialHomeomorph (EquilateralSurface M hconn) ℂ :=
  let _ : Nonempty (equilateralChartOpens M i) := nonempty_equilateralChartOpens hface i
  (((isOpenEmbedding_equilateralChartEmbed hconn hface i).toOpenPartialHomeomorph _).symm).trans
    ((equilateralChartOpens M i).openPartialHomeomorphSubtypeCoe
      (nonempty_equilateralChartOpens hface i))

/-- Source of `equilateralChart hconn hface i` is `range (equilateralChartEmbed hconn hface i)`. -/
@[simp] theorem equilateralChart_source (i : EquilateralChartIdx M) :
    (equilateralChart hconn hface i).source = range (equilateralChartEmbed hconn hface i) := by
  have _ : Nonempty (equilateralChartOpens M i) := nonempty_equilateralChartOpens hface i
  simp [equilateralChart]

/-- Target of `equilateralChart hconn hface i` is `(equilateralChartOpens M i : Set ℂ)`. -/
@[simp] theorem equilateralChart_target (i : EquilateralChartIdx M) :
    (equilateralChart hconn hface i).target = (equilateralChartOpens M i : Set ℂ) := by
  have _ : Nonempty (equilateralChartOpens M i) := nonempty_equilateralChartOpens hface i
  simp [equilateralChart]

/-- Evaluating `equilateralChart hconn hface i` on `equilateralChartEmbed hconn hface i z` recovers
`z.1`. -/
@[simp] theorem equilateralChart_apply (i : EquilateralChartIdx M)
    (z : equilateralChartOpens M i) :
    equilateralChart hconn hface i (equilateralChartEmbed hconn hface i z) = z.val := by
  have _ : Nonempty (equilateralChartOpens M i) := nonempty_equilateralChartOpens hface i
  simp [equilateralChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- Evaluating `(equilateralChart hconn hface i).symm` at `z ∈ equilateralChartOpens M i` gives
`equilateralChartEmbed hconn hface i ⟨z, hz⟩`. -/
@[simp] theorem equilateralChart_symm_apply (i : EquilateralChartIdx M) {z : ℂ}
    (hz : z ∈ equilateralChartOpens M i) :
    (equilateralChart hconn hface i).symm z = equilateralChartEmbed hconn hface i ⟨z, hz⟩ := by
  have h1 : (equilateralChart hconn hface i).symm
      (equilateralChart hconn hface i (equilateralChartEmbed hconn hface i ⟨z, hz⟩)) =
      equilateralChartEmbed hconn hface i ⟨z, hz⟩ :=
    (equilateralChart hconn hface i).left_inv
      (by rw [equilateralChart_source]; exact ⟨⟨z, hz⟩, rfl⟩)
  rwa [equilateralChart_apply] at h1

/-- Every explicit chart `equilateralChart hconn hface i` belongs to the maximal $C^1$-holomorphic
atlas of `(equilateralChartedSpace hconn hface)`. -/
theorem equilateralChart_mem_maximalAtlas (i : EquilateralChartIdx M) :
    equilateralChart hconn hface i ∈
      @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 (EquilateralSurface M hconn) _
        (equilateralChartedSpace hconn hface) := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  rw [IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt]
  intro p hp
  rw [equilateralChart_source] at hp
  obtain ⟨z, rfl⟩ := hp
  have hloc_emb : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 (equilateralChartEmbed hconn hface i) z :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := 1)
      (isOpenEmbedding_equilateralChartEmbed hconn hface)
      (equilateralChart_cover hconn hface) (equilateralChart_deck hconn hface) i z
  refine hloc_emb.comp_iff_right.mp ?_
  have hcomp_eq : (equilateralChart hconn hface i ∘ equilateralChartEmbed hconn hface i) =
      chartAt ℂ z := by
    funext w; exact equilateralChart_apply hconn hface i w
  rw [hcomp_eq]
  exact (IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt (I := 𝓘(ℂ)) (n := 1)
    (chartAt ℂ z)).mp (IsManifold.chart_mem_maximalAtlas z) z (mem_chart_source ℂ z)

end EquilateralAtlas

end TauCeti
