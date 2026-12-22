/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import PaperLib.AlgebraicTopology.ToricTopology.QuadricMomentAngle

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear and Quadratic Manifold-with-Corners Structures on Simple $H$-Polytopes

Equipping the carrier `P.carrier` of a compact simple facet $H$-polytope `P : GeomHPolytope F n`
in $\mathbb{R}^n$ with its vertex open star cover $\{U_v \mid v \in \mathrm{vert}(P)\}$, this module
constructs the two canonical $C^\infty$ manifold-with-corners structures modeled on
`EuclideanQuadrant n` (`𝓡c n`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. `GeomHPolytope.LinearPolytopeCorners`: active facet slack coordinates
   $x \mapsto (\mathrm{slack}_P(x)_{e_v(s)})_{s=1}^n \in \mathbb{R}_{\ge 0}^n$, with affine-linear
   transitions.
2. `GeomHPolytope.QuadraticPolytopeCorners`: square-root active facet slack coordinates
   $x \mapsto (\sqrt{\mathrm{slack}_P(x)_{e_v(s)}})_{s=1}^n \in \mathbb{R}_{\ge 0}^n$, induced by
   the quotient $\mathbb{R}\mathcal{Z}_P / (\mathbb{Z}^\times)^F \simeq P$ and
   $\mathcal{Z}_P / (S^1)^F \simeq P$, with smooth square-root transitions.

## Main definitions

- `GeomHPolytope.LinearPolytopeCorners`, `GeomHPolytope.linearPolytopeCornersHomeomorph`,
  `GeomHPolytope.linearVertexChart`, `GeomHPolytope.chartedSpaceLinearPolytopeCorners`,
  `GeomHPolytope.instChartedSpaceLinearPolytopeCorners`: linear manifold-with-corners wrapper,
  homeomorphism onto `P.carrier`, vertex charts, and `ChartedSpace` instance.
- `GeomHPolytope.QuadraticPolytopeCorners`, `GeomHPolytope.quadraticPolytopeCornersHomeomorph`,
  `GeomHPolytope.quadraticVertexChart`, `GeomHPolytope.chartedSpaceQuadraticPolytopeCorners`,
  `GeomHPolytope.instChartedSpaceQuadraticPolytopeCorners`: quadratic manifold-with-corners
  wrapper, homeomorphism onto `P.carrier`, vertex charts, and `ChartedSpace` instance.

## Main results

- `GeomHPolytope.isManifold_linearPolytopeCorners`,
  `GeomHPolytope.instIsManifoldLinearPolytopeCorners`,
  `GeomHPolytope.contMDiffOn_linearPolytopeCorners_iff`: $C^\infty$ manifold-with-corners
  atlas and chart-level regularity criterion for `P.LinearPolytopeCorners`.
- `GeomHPolytope.isManifold_quadraticPolytopeCorners`,
  `GeomHPolytope.instIsManifoldQuadraticPolytopeCorners`,
  `GeomHPolytope.contMDiffOn_quadraticPolytopeCorners_iff`: $C^\infty$ manifold-with-corners
  atlas and chart-level regularity criterion for `P.QuadraticPolytopeCorners`.

## References

- M. W. Davis and T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*,
  Duke Math. J. 62 (1991), no. 2, 417–451 (`doi:10.1215/s0012-7094-91-06217-4`).
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Mathematical Surveys and Monographs,
  vol. 204, American Mathematical Society, 2015 (`doi:10.1090/surv/204`).
- F. Bosio and L. Meersseman, *Real quadrics in $\mathbb{C}^n$, complex manifolds and convex
  polytopes*, Acta Math. 197 (2006), 53–127 (`doi:10.1007/s11511-006-0008-2`).
* Nikolai Erokhovets, Elena Erokhovets, *On uniqueness of the equivariant smooth structure on a
  real moment-angle manifold*, arXiv:2503.00446 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace GeomHPolytope

section PolytopeCornersBase

variable {F : Type*} {n : ℕ}

/-- Wrapper on `P.carrier` carrying the linear (natural affine) manifold-with-corners structure
modeled on `EuclideanQuadrant n`. -/
structure LinearPolytopeCorners (P : GeomHPolytope F n) : Type where
  /-- The underlying point of `P.carrier`. -/
  toCarrier : P.carrier

/-- Wrapper on `P.carrier` carrying the quadratic (square-root / induced) manifold-with-corners
structure modeled on `EuclideanQuadrant n`. -/
structure QuadraticPolytopeCorners (P : GeomHPolytope F n) : Type where
  /-- The underlying point of `P.carrier`. -/
  toCarrier : P.carrier

@[ext]
lemma LinearPolytopeCorners.ext {P : GeomHPolytope F n}
    {x y : P.LinearPolytopeCorners} (h : x.toCarrier = y.toCarrier) : x = y := by
  cases x; cases y; congr

@[ext]
lemma QuadraticPolytopeCorners.ext {P : GeomHPolytope F n}
    {x y : P.QuadraticPolytopeCorners} (h : x.toCarrier = y.toCarrier) : x = y := by
  cases x; cases y; congr

instance instTopologicalSpaceLinearPolytopeCorners (P : GeomHPolytope F n) :
    TopologicalSpace P.LinearPolytopeCorners :=
  TopologicalSpace.induced LinearPolytopeCorners.toCarrier inferInstance

instance instTopologicalSpaceQuadraticPolytopeCorners (P : GeomHPolytope F n) :
    TopologicalSpace P.QuadraticPolytopeCorners :=
  TopologicalSpace.induced QuadraticPolytopeCorners.toCarrier inferInstance

/-- Homeomorphism between `P.LinearPolytopeCorners` and `P.carrier`. -/
def linearPolytopeCornersHomeomorph (P : GeomHPolytope F n) :
    P.LinearPolytopeCorners ≃ₜ P.carrier where
  toFun := LinearPolytopeCorners.toCarrier
  invFun := LinearPolytopeCorners.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma linearPolytopeCornersHomeomorph_apply (P : GeomHPolytope F n)
    (x : P.LinearPolytopeCorners) : P.linearPolytopeCornersHomeomorph x = x.toCarrier := by rfl

@[simp, grind =]
lemma linearPolytopeCornersHomeomorph_symm_apply (P : GeomHPolytope F n) (x : P.carrier) :
    (P.linearPolytopeCornersHomeomorph.symm x).toCarrier = x := by rfl

/-- Homeomorphism between `P.QuadraticPolytopeCorners` and `P.carrier`. -/
def quadraticPolytopeCornersHomeomorph (P : GeomHPolytope F n) :
    P.QuadraticPolytopeCorners ≃ₜ P.carrier where
  toFun := QuadraticPolytopeCorners.toCarrier
  invFun := QuadraticPolytopeCorners.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma quadraticPolytopeCornersHomeomorph_apply (P : GeomHPolytope F n)
    (x : P.QuadraticPolytopeCorners) :
    P.quadraticPolytopeCornersHomeomorph x = x.toCarrier := by rfl

@[simp, grind =]
lemma quadraticPolytopeCornersHomeomorph_symm_apply (P : GeomHPolytope F n) (x : P.carrier) :
    (P.quadraticPolytopeCornersHomeomorph.symm x).toCarrier = x := by rfl

instance instT2SpaceLinearPolytopeCorners (P : GeomHPolytope F n) :
    T2Space P.LinearPolytopeCorners :=
  P.linearPolytopeCornersHomeomorph.isEmbedding.t2Space

instance instT2SpaceQuadraticPolytopeCorners (P : GeomHPolytope F n) :
    T2Space P.QuadraticPolytopeCorners :=
  P.quadraticPolytopeCornersHomeomorph.isEmbedding.t2Space

end PolytopeCornersBase

section PolytopeCorners

variable {F : Type*} [Fintype F] {n : ℕ}

/-! ### Private vertex-chart helpers -/

private lemma isOpen_vertexChartTarget (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsOpen {q : EuclideanQuadrant n | ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ φ (q.val s))} := by
  have h : {q : EuclideanQuadrant n | ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ φ (q.val s))} =
      ⋂ k : Fin (Fintype.card F - n), {q : EuclideanQuadrant n |
        0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ φ (q.val s))} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const <|
    (contDiff_vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val).continuous.comp
      (continuous_pi fun s ↦ hφ.comp ((PiLp.continuous_apply 2 _ s).comp continuous_subtypeVal))

private lemma vertexSlackHomeomorph_symm_mem_vertexOpen (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {y : Fin n → ℝ} (hy_nn : ∀ s : Fin n, 0 ≤ y s)
    (hy_pos : ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) :
    (⟨(P.vertexSlackHomeomorph hP hv).symm y,
        vertexSlackHomeomorph_symm_mem_carrier hP hv hy_nn (fun k ↦ (hy_pos k).le)⟩ :
      P.carrier) ∈ P.vertexOpen v := by
  classical
  rw [mem_vertexOpen_iff]
  intro f hf
  let k := (P.vertexInactiveEquiv hv).symm ⟨f, hf⟩
  have hk : (P.vertexInactiveEquiv hv k).val = f := congrArg Subtype.val
    ((P.vertexInactiveEquiv hv).apply_symm_apply ⟨f, hf⟩)
  rw [← hk, ← vertexSlackExpr_def hP hv]
  exact hy_pos k

private lemma mem_vertexChartTarget_of_mem_vertexOpen (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v)
    (y : Fin n → ℝ) (hy : y = fun s ↦ P.slack x.val (P.vertexActiveEquiv hv s).val) :
    ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y := by
  intro k
  rw [hy, vertexSlackExpr_slack]
  exact mem_vertexOpen_iff.mp hx (P.vertexInactiveEquiv hv k).val
      (P.vertexInactiveEquiv hv k).property

private lemma symm_chart_mem_target_of_mem_trans_source {M : Type*} [TopologicalSpace M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanQuadrant n)} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (𝓡c n).symm ⁻¹' (e₁.symm.trans e₂).source ∩ Set.range (𝓡c n))
    (hy_range : ∀ s, 0 ≤ y s) :
    (⟨y, hy_range⟩ : EuclideanQuadrant n) ∈ e₁.target := by
  have hy_q : (𝓡c n).symm y = ⟨y, hy_range⟩ :=
    modelWithCornersEuclideanQuadrant_symm_apply_of_le hy_range
  have hy_src : (𝓡c n).symm y ∈ (e₁.symm.trans e₂).source := hy.1
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy_src
  rw [← hy_q]
  exact hy_src.1

/-! ### Linear manifold-with-corners structure -/

/-- Linear vertex chart on `P.vertexOpen v` into `EuclideanQuadrant n` via active facet slacks. -/
noncomputable def linearVertexChart (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    OpenPartialHomeomorph P.LinearPolytopeCorners (EuclideanQuadrant n) := by
  classical
  have hvP : v ∈ P.carrier := (mem_vertices_iff.mp hv).1
  let src : Set P.LinearPolytopeCorners :=
    LinearPolytopeCorners.toCarrier ⁻¹' P.vertexOpen v
  let tgt : Set (EuclideanQuadrant n) :=
    {q | ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ q.val s)}
  let toF : P.LinearPolytopeCorners → EuclideanQuadrant n := fun x ↦
    ⟨WithLp.toLp 2 fun s ↦ P.slack x.toCarrier.val (P.vertexActiveEquiv hv s).val,
      fun s ↦ slack_nonneg_iff_mem_carrier.mpr x.toCarrier.property _⟩
  let invF : EuclideanQuadrant n → P.LinearPolytopeCorners := fun q ↦
    if hq : q ∈ tgt then
      ⟨⟨(P.vertexSlackHomeomorph hP hv).symm (fun s ↦ q.val s),
        vertexSlackHomeomorph_symm_mem_carrier hP hv (fun s ↦ q.property s)
          (fun k ↦ (hq k).le)⟩⟩
    else ⟨⟨v, hvP⟩⟩
  refine
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun x hx ↦
        mem_vertexChartTarget_of_mem_vertexOpen P hP hv hx _ rfl
      map_target' := fun q hq ↦ by
        rw [Set.mem_preimage]
        dsimp only [invF]
        rw [dite_eq_left hq]
        exact vertexSlackHomeomorph_symm_mem_vertexOpen P hP hv (fun s ↦ q.property s) hq
      left_inv' := fun x hx ↦ by
        have hq : toF x ∈ tgt := mem_vertexChartTarget_of_mem_vertexOpen P hP hv hx _ rfl
        apply LinearPolytopeCorners.ext
        apply Subtype.ext
        dsimp only [invF]
        rw [dite_eq_left hq]
        have h : (fun s ↦ (toF x).val s) = P.vertexSlackHomeomorph hP hv x.toCarrier.val := by
          ext s
          exact (P.vertexSlackHomeomorph_apply hP hv x.toCarrier.val s).symm
        change (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ (toF x).val s) = x.toCarrier.val
        rw [h, Homeomorph.symm_apply_apply]
      right_inv' := fun q hq ↦ by
        dsimp only [toF, invF]
        rw [dite_eq_left hq]
        ext s
        exact slack_vertexSlackHomeomorph_symm_active hP hv (fun s' ↦ q.val s') s
      open_source := (P.isOpen_vertexOpen v).preimage continuous_induced_dom
      open_target := isOpen_vertexChartTarget P hP hv continuous_id
      continuousOn_toFun :=
        (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦
          (P.continuous_slack_coord _).comp
            (continuous_subtypeVal.comp continuous_induced_dom))) _).continuousOn
      continuousOn_invFun := by
        rw [(P.linearPolytopeCornersHomeomorph.isInducing).continuousOn_iff,
          IsInducing.subtypeVal.continuousOn_iff]
        have hcont_on : ContinuousOn (fun q : EuclideanQuadrant n ↦
            (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ q.val s)) tgt :=
          ((P.vertexSlackHomeomorph hP hv).symm.continuous.comp
            (continuous_pi fun s ↦ (PiLp.continuous_apply 2 _ s).comp
              continuous_subtypeVal)).continuousOn
        exact hcont_on.congr fun q hq ↦ by
          change (invF q).toCarrier.val = _
          dsimp only [invF]
          rw [dite_eq_left hq] }

@[simp, grind =]
lemma linearVertexChart_source {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    (P.linearVertexChart hP hv).source =
      LinearPolytopeCorners.toCarrier ⁻¹' P.vertexOpen v := by rfl

@[simp, grind =]
lemma linearVertexChart_apply {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (x : P.LinearPolytopeCorners) (s : Fin n) :
    (P.linearVertexChart hP hv x).val s =
      P.slack x.toCarrier.val (P.vertexActiveEquiv hv s).val := by rfl

private lemma linearVertexChart_symm_val {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {q : EuclideanQuadrant n} (hq : q ∈ (P.linearVertexChart hP hv).target) :
    ((P.linearVertexChart hP hv).symm q).toCarrier.val =
      (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ q.val s) := by
  have h1 : P.vertexSlackHomeomorph hP hv ((P.linearVertexChart hP hv).symm q).toCarrier.val =
      fun s ↦ q.val s := by
    ext s
    rw [vertexSlackHomeomorph_apply, ← linearVertexChart_apply hP hv,
      (P.linearVertexChart hP hv).right_inv hq]
  exact ((P.vertexSlackHomeomorph hP hv).eq_symm_apply).mpr h1

/-- Explicit `ChartedSpace (EuclideanQuadrant n)` on `P.LinearPolytopeCorners`. -/
@[instance_reducible]
noncomputable def chartedSpaceLinearPolytopeCorners (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    ChartedSpace (EuclideanQuadrant n) P.LinearPolytopeCorners where
  atlas := Set.range fun v : P.vertices ↦ P.linearVertexChart hP v.property
  chartAt x := P.linearVertexChart hP (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.1
  mem_chart_source x := (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.2
  chart_mem_atlas x := ⟨⟨(exists_vertex_mem_vertexOpen hP x.toCarrier).choose,
    (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.1⟩, rfl⟩

noncomputable instance instChartedSpaceLinearPolytopeCorners (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ChartedSpace (EuclideanQuadrant n) P.LinearPolytopeCorners :=
  P.chartedSpaceLinearPolytopeCorners hP.out

lemma linearVertexChart_mem_atlas (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    P.linearVertexChart hP.out hv ∈ atlas (EuclideanQuadrant n) P.LinearPolytopeCorners :=
  ⟨⟨v, hv⟩, rfl⟩

/-- `P.LinearPolytopeCorners` is a $C^\infty$ manifold with corners modeled on `𝓡c n`. -/
theorem isManifold_linearPolytopeCorners {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) :
    let := P.chartedSpaceLinearPolytopeCorners hP
    IsManifold (𝓡c n) ∞ P.LinearPolytopeCorners := by
  let := P.chartedSpaceLinearPolytopeCorners hP
  refine isManifold_of_contDiffOn (𝓡c n) ∞ P.LinearPolytopeCorners ?_
  rintro _ _ ⟨⟨v, hv⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 fun s ↦
      P.vertexSlackExpr hP hv (P.vertexActiveEquiv hw s).val (fun t ↦ y t)
  have hf : ContDiff ℝ ∞ f :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp <|
      contDiff_pi.mpr fun s ↦ (contDiff_vertexSlackExpr hP hv _).comp
        (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  refine hf.contDiffOn.congr fun y hy ↦ ?_
  have hy_range : y ∈ Set.range (𝓡c n) := hy.2
  rw [range_modelWithCornersEuclideanQuadrant] at hy_range
  have hqt : (⟨y, hy_range⟩ : EuclideanQuadrant n) ∈ (P.linearVertexChart hP hv).target :=
    symm_chart_mem_target_of_mem_trans_source hy hy_range
  have hy_q : (𝓡c n).symm y = ⟨y, hy_range⟩ :=
    modelWithCornersEuclideanQuadrant_symm_apply_of_le hy_range
  simp only [Function.comp_apply, modelWithCornersEuclideanQuadrant_apply,
    OpenPartialHomeomorph.coe_trans]
  rw [hy_q]
  ext s
  change P.slack (((P.linearVertexChart hP hv).symm ⟨y, hy_range⟩).toCarrier.val)
      (P.vertexActiveEquiv hw s).val =
    P.vertexSlackExpr hP hv (P.vertexActiveEquiv hw s).val (fun t ↦ y t)
  rw [linearVertexChart_symm_val hP hv hqt, vertexSlackExpr_def]

noncomputable instance instIsManifoldLinearPolytopeCorners (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    IsManifold (𝓡c n) ∞ P.LinearPolytopeCorners :=
  isManifold_linearPolytopeCorners hP.out

/-! ### Quadratic manifold-with-corners structure -/

/-- Quadratic vertex chart on `P.vertexOpen v` into `EuclideanQuadrant n` via square roots of
active facet slacks. -/
noncomputable def quadraticVertexChart (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    OpenPartialHomeomorph P.QuadraticPolytopeCorners (EuclideanQuadrant n) := by
  classical
  have hvP : v ∈ P.carrier := (mem_vertices_iff.mp hv).1
  let src : Set P.QuadraticPolytopeCorners :=
    QuadraticPolytopeCorners.toCarrier ⁻¹' P.vertexOpen v
  let tgt : Set (EuclideanQuadrant n) :=
    {q | ∀ k : Fin (Fintype.card F - n),
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (q.val s) ^ 2)}
  let toF : P.QuadraticPolytopeCorners → EuclideanQuadrant n := fun x ↦
    ⟨WithLp.toLp 2 fun s ↦ Real.sqrt (P.slack x.toCarrier.val (P.vertexActiveEquiv hv s).val),
      fun s ↦ Real.sqrt_nonneg _⟩
  let invF : EuclideanQuadrant n → P.QuadraticPolytopeCorners := fun q ↦
    if hq : q ∈ tgt then
      ⟨⟨(P.vertexSlackHomeomorph hP hv).symm (fun s ↦ (q.val s) ^ 2),
        vertexSlackHomeomorph_symm_mem_carrier hP hv (fun s ↦ sq_nonneg _)
          (fun k ↦ (hq k).le)⟩⟩
    else ⟨⟨v, hvP⟩⟩
  have htoF_sq (x : P.QuadraticPolytopeCorners) :
      (fun s ↦ ((toF x).val s) ^ 2) =
          fun s ↦ P.slack x.toCarrier.val (P.vertexActiveEquiv hv s).val :=
    funext fun s ↦ Real.sq_sqrt (slack_nonneg_iff_mem_carrier.mpr x.toCarrier.property _)
  refine
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun x hx ↦
        mem_vertexChartTarget_of_mem_vertexOpen P hP hv hx _ (htoF_sq x)
      map_target' := fun q hq ↦ by
        rw [Set.mem_preimage]
        dsimp only [invF]
        rw [dite_eq_left hq]
        exact vertexSlackHomeomorph_symm_mem_vertexOpen P hP hv (fun s ↦ sq_nonneg _) hq
      left_inv' := fun x hx ↦ by
        have hq : toF x ∈ tgt := mem_vertexChartTarget_of_mem_vertexOpen P hP hv hx _ (htoF_sq x)
        apply QuadraticPolytopeCorners.ext
        apply Subtype.ext
        dsimp only [invF]
        rw [dite_eq_left hq]
        have h : (fun s ↦ ((toF x).val s) ^ 2) = P.vertexSlackHomeomorph hP hv x.toCarrier.val := by
          ext s
          rw [vertexSlackHomeomorph_apply]
          exact Real.sq_sqrt (slack_nonneg_iff_mem_carrier.mpr x.toCarrier.property _)
        change (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ ((toF x).val s) ^ 2) = x.toCarrier.val
        rw [h, Homeomorph.symm_apply_apply]
      right_inv' := fun q hq ↦ by
        dsimp only [toF, invF]
        rw [dite_eq_left hq]
        ext s
        rw [show (WithLp.toLp 2 fun s' ↦ Real.sqrt (P.slack
            ((P.vertexSlackHomeomorph hP hv).symm (fun t ↦ (q.val t) ^ 2))
            (P.vertexActiveEquiv hv s').val)) s =
            Real.sqrt (P.slack ((P.vertexSlackHomeomorph hP hv).symm (fun t ↦ (q.val t) ^ 2))
              (P.vertexActiveEquiv hv s).val) from rfl,
          slack_vertexSlackHomeomorph_symm_active, Real.sqrt_sq (q.property s)]
      open_source := (P.isOpen_vertexOpen v).preimage continuous_induced_dom
      open_target := isOpen_vertexChartTarget P hP hv (continuous_pow 2)
      continuousOn_toFun :=
        (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦
          Real.continuous_sqrt.comp ((P.continuous_slack_coord _).comp
            (continuous_subtypeVal.comp continuous_induced_dom)))) _).continuousOn
      continuousOn_invFun := by
        rw [(P.quadraticPolytopeCornersHomeomorph.isInducing).continuousOn_iff,
          IsInducing.subtypeVal.continuousOn_iff]
        have hcont_on : ContinuousOn (fun q : EuclideanQuadrant n ↦
            (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ (q.val s) ^ 2)) tgt :=
          ((P.vertexSlackHomeomorph hP hv).symm.continuous.comp
            (continuous_pi fun s ↦ ((PiLp.continuous_apply 2 _ s).comp
              continuous_subtypeVal).pow 2)).continuousOn
        exact hcont_on.congr fun q hq ↦ by
          change (invF q).toCarrier.val = _
          dsimp only [invF]
          rw [dite_eq_left hq] }

@[simp, grind =]
lemma quadraticVertexChart_source {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    (P.quadraticVertexChart hP hv).source =
      QuadraticPolytopeCorners.toCarrier ⁻¹' P.vertexOpen v := by rfl

@[simp, grind =]
lemma quadraticVertexChart_apply {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (x : P.QuadraticPolytopeCorners) (s : Fin n) :
    (P.quadraticVertexChart hP hv x).val s =
      Real.sqrt (P.slack x.toCarrier.val (P.vertexActiveEquiv hv s).val) := by rfl

private lemma quadraticVertexChart_symm_val {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {q : EuclideanQuadrant n} (hq : q ∈ (P.quadraticVertexChart hP hv).target) :
    ((P.quadraticVertexChart hP hv).symm q).toCarrier.val =
      (P.vertexSlackHomeomorph hP hv).symm (fun s ↦ (q.val s) ^ 2) := by
  have h1 : P.vertexSlackHomeomorph hP hv ((P.quadraticVertexChart hP hv).symm q).toCarrier.val =
      fun s ↦ (q.val s) ^ 2 := by
    ext s
    rw [vertexSlackHomeomorph_apply]
    have hsq := congr_arg (fun a : EuclideanQuadrant n ↦ (a.val s) ^ 2)
      ((P.quadraticVertexChart hP hv).right_inv hq)
    dsimp only at hsq
    rw [quadraticVertexChart_apply,
      Real.sq_sqrt (slack_nonneg_iff_mem_carrier.mpr
        ((P.quadraticVertexChart hP hv).symm q).toCarrier.property _)] at hsq
    exact hsq
  exact ((P.vertexSlackHomeomorph hP hv).eq_symm_apply).mpr h1

/-- Explicit `ChartedSpace (EuclideanQuadrant n)` on `P.QuadraticPolytopeCorners`. -/
@[instance_reducible]
noncomputable def chartedSpaceQuadraticPolytopeCorners (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    ChartedSpace (EuclideanQuadrant n) P.QuadraticPolytopeCorners where
  atlas := Set.range fun v : P.vertices ↦ P.quadraticVertexChart hP v.property
  chartAt x :=
    P.quadraticVertexChart hP (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.1
  mem_chart_source x := (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.2
  chart_mem_atlas x := ⟨⟨(exists_vertex_mem_vertexOpen hP x.toCarrier).choose,
    (exists_vertex_mem_vertexOpen hP x.toCarrier).choose_spec.1⟩, rfl⟩

noncomputable instance instChartedSpaceQuadraticPolytopeCorners (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ChartedSpace (EuclideanQuadrant n) P.QuadraticPolytopeCorners :=
  P.chartedSpaceQuadraticPolytopeCorners hP.out

lemma quadraticVertexChart_mem_atlas (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    P.quadraticVertexChart hP.out hv ∈ atlas (EuclideanQuadrant n) P.QuadraticPolytopeCorners :=
  ⟨⟨v, hv⟩, rfl⟩

private noncomputable def quadraticTransitionCoord (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v w : Fin n → ℝ}
    (hv : v ∈ P.vertices) (hw : w ∈ P.vertices)
    (y : EuclideanSpace ℝ (Fin n)) (s : Fin n) : ℝ := by
  classical
  exact if hmem : (P.vertexActiveEquiv hw s).val ∈ P.activeFacets v then
    y ((P.vertexActiveEquiv hv).symm ⟨(P.vertexActiveEquiv hw s).val, hmem⟩)
  else
    Real.sqrt (P.vertexSlackExpr hP hv (P.vertexActiveEquiv hw s).val (fun t ↦ (y t) ^ 2))

private lemma contDiffAt_quadraticTransitionCoord (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v w : Fin n → ℝ}
    (hv : v ∈ P.vertices) (hw : w ∈ P.vertices)
    {y : EuclideanSpace ℝ (Fin n)} {hy_range : ∀ s, 0 ≤ y s}
    (hqt : (⟨y, hy_range⟩ : EuclideanQuadrant n) ∈ (P.quadraticVertexChart hP hv).target)
    (s : Fin n) :
    ContDiffAt ℝ ∞ (fun z ↦ quadraticTransitionCoord P hP hv hw z s) y := by
  classical
  unfold quadraticTransitionCoord
  split_ifs with hmem
  · exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) _).comp
      (EuclideanSpace.equiv (Fin n) ℝ).contDiff).contDiffAt
  · let k := (P.vertexInactiveEquiv hv).symm ⟨(P.vertexActiveEquiv hw s).val, hmem⟩
    have hk : (P.vertexInactiveEquiv hv k).val = (P.vertexActiveEquiv hw s).val :=
      congrArg Subtype.val ((P.vertexInactiveEquiv hv).apply_symm_apply _)
    have hpos : 0 < P.vertexSlackExpr hP hv (P.vertexActiveEquiv hw s).val (fun t ↦ (y t) ^ 2) := by
      rw [← hk]
      exact hqt k
    have hR : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        P.vertexSlackExpr hP hv (P.vertexActiveEquiv hw s).val (fun t ↦ (z t) ^ 2)) y :=
      ((contDiff_vertexSlackExpr hP hv _).comp
        (contDiff_pi.mpr fun t ↦
          ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) t).comp
            (EuclideanSpace.equiv (Fin n) ℝ).contDiff).pow 2)).contDiffAt
    exact (Real.contDiffAt_sqrt hpos.ne').comp y hR

/-- `P.QuadraticPolytopeCorners` is a $C^\infty$ manifold with corners modeled on `𝓡c n`. -/
theorem isManifold_quadraticPolytopeCorners {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) :
    let := P.chartedSpaceQuadraticPolytopeCorners hP
    IsManifold (𝓡c n) ∞ P.QuadraticPolytopeCorners := by
  classical
  let := P.chartedSpaceQuadraticPolytopeCorners hP
  refine isManifold_of_contDiffOn (𝓡c n) ∞ P.QuadraticPolytopeCorners ?_
  rintro _ _ ⟨⟨v, hv⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 (quadraticTransitionCoord P hP hv hw y)
  -- Step 1: Identify the chart transition on the overlap domain with the coordinate formula `g`.
  have hagree : Set.EqOn
      ((𝓡c n) ∘ ((P.quadraticVertexChart hP hv).symm.trans (P.quadraticVertexChart hP hw)) ∘
        (𝓡c n).symm) g
      ((𝓡c n).symm ⁻¹'
          ((P.quadraticVertexChart hP hv).symm.trans (P.quadraticVertexChart hP hw)).source ∩
        Set.range (𝓡c n)) := by
    intro y hy
    have hy_range : y ∈ Set.range (𝓡c n) := hy.2
    rw [range_modelWithCornersEuclideanQuadrant] at hy_range
    have hqt : (⟨y, hy_range⟩ : EuclideanQuadrant n) ∈ (P.quadraticVertexChart hP hv).target :=
      symm_chart_mem_target_of_mem_trans_source hy hy_range
    have hy_q : (𝓡c n).symm y = ⟨y, hy_range⟩ :=
      modelWithCornersEuclideanQuadrant_symm_apply_of_le hy_range
    simp only [Function.comp_apply, modelWithCornersEuclideanQuadrant_apply,
      OpenPartialHomeomorph.coe_trans]
    rw [hy_q]
    ext s
    change Real.sqrt (P.slack (((P.quadraticVertexChart hP hv).symm ⟨y, hy_range⟩).toCarrier.val)
        (P.vertexActiveEquiv hw s).val) = quadraticTransitionCoord P hP hv hw y s
    rw [quadraticVertexChart_symm_val hP hv hqt]
    unfold quadraticTransitionCoord
    split_ifs with hmem
    · let t₀ := (P.vertexActiveEquiv hv).symm ⟨(P.vertexActiveEquiv hw s).val, hmem⟩
      have ht₀ : (P.vertexActiveEquiv hv t₀).val = (P.vertexActiveEquiv hw s).val :=
        congrArg Subtype.val ((P.vertexActiveEquiv hv).apply_symm_apply _)
      have hslack : P.slack ((P.vertexSlackHomeomorph hP hv).symm (fun t ↦ (y t) ^ 2))
          (P.vertexActiveEquiv hw s).val = (y t₀) ^ 2 := by
        rw [← ht₀, slack_vertexSlackHomeomorph_symm_active]
      rw [hslack, Real.sqrt_sq (hy_range t₀)]
    · rw [vertexSlackExpr_def]
  -- Step 2: Verify `C^∞` differentiability of each coordinate of `g` on the overlap domain.
  refine ContDiffOn.congr (fun y hy ↦ ?_) hagree
  have hy_range : y ∈ Set.range (𝓡c n) := hy.2
  rw [range_modelWithCornersEuclideanQuadrant] at hy_range
  have hqt : (⟨y, hy_range⟩ : EuclideanQuadrant n) ∈ (P.quadraticVertexChart hP hv).target :=
    symm_chart_mem_target_of_mem_trans_source hy hy_range
  have hcoord : ContDiffAt ℝ ∞ (quadraticTransitionCoord P hP hv hw) y :=
    contDiffAt_pi.mpr fun s ↦ contDiffAt_quadraticTransitionCoord P hP hv hw hqt s
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp y hcoord).contDiffWithinAt

noncomputable instance instIsManifoldQuadraticPolytopeCorners (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    IsManifold (𝓡c n) ∞ P.QuadraticPolytopeCorners :=
  isManifold_quadraticPolytopeCorners hP.out

/-! ### Chart-level regularity criteria -/

private lemma contMDiffOn_polytopeCorners_iff_aux {m : ℕ}
    {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanQuadrant n) M] [ChartedSpace (EuclideanQuadrant m) N]
    [IsManifold (𝓡c n) ∞ M] [IsManifold (𝓡c m) ∞ N]
    {φ : OpenPartialHomeomorph M (EuclideanQuadrant n)}
    {ψ : OpenPartialHomeomorph N (EuclideanQuadrant m)}
    (hφ_atlas : φ ∈ atlas (EuclideanQuadrant n) M)
    (hψ_atlas : ψ ∈ atlas (EuclideanQuadrant m) N)
    {g : M → N} {s : Set M} {r : ℕ∞ω} (hr : r ≤ ∞)
    (hs : s ⊆ φ.source) (hmaps : Set.MapsTo g s ψ.source) :
    ContMDiffOn (𝓡c n) (𝓡c m) r g s ↔
      ContDiffOn ℝ r (ψ.extend (𝓡c m) ∘ g ∘ (φ.extend (𝓡c n)).symm) (φ.extend (𝓡c n) '' s) := by
  have : IsManifold (𝓡c n) r M := IsManifold.of_le hr
  have : IsManifold (𝓡c m) r N := IsManifold.of_le hr
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡c n) r M :=
    IsManifold.subset_maximalAtlas (I := 𝓡c n) (n := r) hφ_atlas
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡c m) r N :=
    IsManifold.subset_maximalAtlas (I := 𝓡c m) (n := r) hψ_atlas
  rw [← OpenPartialHomeomorph.contMDiffOn_writtenInExtend_iff hφ hψ hs hmaps,
    contMDiffOn_iff_contDiffOn]

/-- Chart-level regularity criterion for maps between `QuadraticPolytopeCorners`: on any subset
`s ⊆ (P.quadraticVertexChart hP hv).source` mapped into `(Q.quadraticVertexChart hQ hw).source`,
`ContMDiffOn (𝓡c n) (𝓡c m) r g s` holds iff the chart representation is `ContDiffOn ℝ r`. -/
theorem contMDiffOn_quadraticPolytopeCorners_iff {G : Type*} [Fintype G] {m : ℕ}
    (P : GeomHPolytope F n) (Q : GeomHPolytope G m)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {w : Fin m → ℝ} (hw : w ∈ Q.vertices)
    {g : P.QuadraticPolytopeCorners → Q.QuadraticPolytopeCorners}
    {s : Set P.QuadraticPolytopeCorners} {r : ℕ∞ω} (hr : r ≤ ∞)
    (hs : s ⊆ (P.quadraticVertexChart hP.out hv).source)
    (hmaps : Set.MapsTo g s (Q.quadraticVertexChart hQ.out hw).source) :
    ContMDiffOn (𝓡c n) (𝓡c m) r g s ↔
      ContDiffOn ℝ r
        ((Q.quadraticVertexChart hQ.out hw).extend (𝓡c m) ∘ g ∘
          ((P.quadraticVertexChart hP.out hv).extend (𝓡c n)).symm)
        ((P.quadraticVertexChart hP.out hv).extend (𝓡c n) '' s) :=
  contMDiffOn_polytopeCorners_iff_aux
    (P.quadraticVertexChart_mem_atlas hv) (Q.quadraticVertexChart_mem_atlas hw) hr hs hmaps

/-- Chart-level regularity criterion for maps between `LinearPolytopeCorners`. -/
theorem contMDiffOn_linearPolytopeCorners_iff {G : Type*} [Fintype G] {m : ℕ}
    (P : GeomHPolytope F n) (Q : GeomHPolytope G m)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {w : Fin m → ℝ} (hw : w ∈ Q.vertices)
    {g : P.LinearPolytopeCorners → Q.LinearPolytopeCorners}
    {s : Set P.LinearPolytopeCorners} {r : ℕ∞ω} (hr : r ≤ ∞)
    (hs : s ⊆ (P.linearVertexChart hP.out hv).source)
    (hmaps : Set.MapsTo g s (Q.linearVertexChart hQ.out hw).source) :
    ContMDiffOn (𝓡c n) (𝓡c m) r g s ↔
      ContDiffOn ℝ r
        ((Q.linearVertexChart hQ.out hw).extend (𝓡c m) ∘ g ∘
          ((P.linearVertexChart hP.out hv).extend (𝓡c n)).symm)
        ((P.linearVertexChart hP.out hv).extend (𝓡c n) '' s) :=
  contMDiffOn_polytopeCorners_iff_aux
    (P.linearVertexChart_mem_atlas hv) (Q.linearVertexChart_mem_atlas hw) hr hs hmaps

end PolytopeCorners

end GeomHPolytope

