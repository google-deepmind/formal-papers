module

public import PaperLib.Topology.GeometricManifolds.RigidAction
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
import TauCeti.Topology.Circle.AddCircle

/-!
# Transition Cocycles, Monodromy, and the Ehresmann--Thurston Developing Theorem

This module formalizes local chart transition cocycles, fundamental-groupoid path continuation and
holonomy, and the Ehresmann--Thurston developing theorem for `(G, X)`-manifolds, together with
`[Nontrivial]` witnesses on `ℝ` and `AddCircle (1 : ℝ)`.

## Main declarations

- `TauCeti.existsUnique_smul_eventuallyEq_chartAt_overlap`, `TauCeti.chartTransition`,
  `TauCeti.chartTransitionAt`, `TauCeti.isLocallyConstant_chartTransition`,
  `TauCeti.chartTransition_self`, `TauCeti.chartTransition_symm`,
  `TauCeti.chartTransition_mul_chartTransition`
- `TauCeti.localChartTransportFunctor`, `TauCeti.chartTransportFunctor`, `TauCeti.pathTransport`,
  `TauCeti.subdivCenter`, `TauCeti.subdivisionTransport`,
  `TauCeti.pathTransport_eq_subdivisionTransport`, `TauCeti.holonomyHom`
- `TauCeti.universalDevelopingMap`, `TauCeti.isSMulChartedMap_universalDevelopingMap`,
  `TauCeti.universalDevelopingMap_smul`, `TauCeti.existsUnique_universalDevelopingMap`,
  `TauCeti.existsUnique_holonomy_universalDevelopingMap`, `TauCeti.universalDevelopingMapEquiv`,
  `TauCeti.developingHolonomyHom_const_smul_universalDevelopingMap`
- `TauCeti.simplyConnectedCoverHomeomorph`, `TauCeti.simplyConnectedDevelopingMap`,
  `TauCeti.isSMulChartedMap_simplyConnectedDevelopingMap`,
  `TauCeti.existsUnique_simplyConnectedDevelopingMap`, `TauCeti.developingMapEquiv`,
  `TauCeti.simplyConnectedDevelopingMap_real_eq_id`, `TauCeti.nontrivial_holonomyHom_addCircle_one`

## References

* Zhengyu Zou, *Vertex-minimal hyperbolic origami 2-torus*, arXiv:2509.18668 (2025) (source
  licensed under CC BY 4.0).
-/

public section
open Set Filter Topology CategoryTheory ChartedSpace StructureGroupoid
open scoped Manifold unitInterval ContinuousMap

namespace TauCeti

/-! ### Part 1: Local Chart Transition Cocycle on Overlaps -/

section ChartTransition
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [IsAnalyticalSMul G X] {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [HasGroupoid M (smulGroupoid G X)]
/-- On `(chartAt X a).source ∩ (chartAt X b).source` for an analytical `G`-action on `X`, there is
a unique `g : G` such that `chartAt X b =ᶠ[𝓝 z] fun w ↦ g • chartAt X a w`. -/
theorem existsUnique_smul_eventuallyEq_chartAt_overlap (a b : M) {z : M}
    (ha : z ∈ (chartAt X a).source) (hb : z ∈ (chartAt X b).source) :
    ∃! g : G, chartAt X b =ᶠ[𝓝 z] fun w ↦ g • chartAt X a w := by
  obtain ⟨g₀, hg₀_ev, hg₀_uniq⟩ := existsUnique_smul_eventuallyEq (G := G)
    (smulPregroupoid_property.mpr (mem_smulGroupoid_iff.mp (compatible (smulGroupoid G X)
      (chart_mem_atlas X a) (chart_mem_atlas X b)))) ⟨chartAt X a z, by simp [ha, hb]⟩
  refine ⟨g₀, ?_, fun g hg ↦ hg₀_uniq g ?_⟩
  · filter_upwards [((chartAt X a).continuousAt ha).eventually hg₀_ev,
      (chartAt X a).eventually_left_inverse ha] with w hw hws
    simpa [hws] using hw
  · filter_upwards [((chartAt X a).tendsto_symm ha).eventually hg,
      (chartAt X a).eventually_right_inverse' ha] with y hy hyt
    simpa [hyt] using hy

/-- The local transition cocycle `γ_{a, b} : U_a ∩ U_b → G` of a `(G, X)`-manifold, sending `z` in
`U_a ∩ U_b` to the unique `g : G` with `chartAt X b =ᶠ[𝓝 z] (g • chartAt X a ·)`. -/
noncomputable def chartTransition (a b : M)
    (z : ↥((chartAt X a).source ∩ (chartAt X b).source)) : G :=
  (existsUnique_smul_eventuallyEq_chartAt_overlap G X a b z.property.1 z.property.2).choose

/-- Definitional unfolding lemma for `chartTransition`. -/
theorem chartTransition_def (a b : M) (z : ↥((chartAt X a).source ∩ (chartAt X b).source)) :
    chartTransition G X a b z =
      (existsUnique_smul_eventuallyEq_chartAt_overlap G X a b z.property.1 z.property.2).choose :=
          (rfl)

/-- Pointwise evaluation of `chartTransition G X a b` at `z : M` with explicit overlap proofs. -/
noncomputable def chartTransitionAt (a b : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) : G := chartTransition G X a b ⟨z, ha, hb⟩

/-- Evaluating `chartTransition` on a subtype overlap element reduces to `chartTransitionAt`. -/
@[simp, grind =] theorem chartTransition_mk (a b : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) :
    chartTransition G X a b ⟨z, ha, hb⟩ = chartTransitionAt G X a b ha hb := (rfl)

section ImplicitGroup
variable {G X}
/-- Near `(z : M)` in `U_a ∩ U_b`, `chartAt X b` agrees with `γ_{a, b}(z) • chartAt X a`. -/
theorem chartTransition_spec {a b : M} (z : ↥((chartAt X a).source ∩ (chartAt X b).source)) :
    chartAt X b =ᶠ[𝓝 (z : M)] fun w ↦ chartTransition G X a b z • chartAt X a w :=
  (existsUnique_smul_eventuallyEq_chartAt_overlap G X a b z.property.1 z.property.2).choose_spec.1

/-- Near `z ∈ U_a ∩ U_b`, `chartAt X b` agrees with
`chartTransitionAt G X a b ha hb • chartAt X a`. -/
theorem chartTransitionAt_spec {a b z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) :
    chartAt X b =ᶠ[𝓝 z] fun w ↦ chartTransitionAt G X a b ha hb • chartAt X a w :=
  chartTransition_spec ⟨z, ha, hb⟩

/-- Germ uniqueness characterization of `chartTransition G X a b z`. -/
theorem chartTransition_eq_iff {a b : M} {z : ↥((chartAt X a).source ∩ (chartAt X b).source)}
    {g : G} :
    chartTransition G X a b z = g ↔ chartAt X b =ᶠ[𝓝 (z : M)] fun w ↦ g • chartAt X a w :=
  ⟨fun h ↦ h ▸ chartTransition_spec z, fun h ↦
    ((existsUnique_smul_eventuallyEq_chartAt_overlap G X a b z.property.1
        z.property.2).choose_spec.2 g h).symm⟩

/-- Germ uniqueness characterization of `chartTransitionAt G X a b ha hb`. -/
theorem chartTransitionAt_eq_iff {a b z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) {g : G} :
    chartTransitionAt G X a b ha hb = g ↔ chartAt X b =ᶠ[𝓝 z] fun w ↦ g • chartAt X a w :=
  chartTransition_eq_iff (z := ⟨z, ha, hb⟩)

/-- Pointwise coordinate transition identity `φ_b(z) = γ_{a, b}(z) • φ_a(z)` on `U_a ∩ U_b`. -/
theorem chartAt_eq_chartTransition_smul {a b : M}
    (z : ↥((chartAt X a).source ∩ (chartAt X b).source)) :
    chartAt X b z = chartTransition G X a b z • chartAt X a z := (chartTransition_spec z).eq_of_nhds

/-- Pointwise coordinate transition identity `φ_b(z) = γ_{a, b}(z) • φ_a(z)` using explicit overlap
membership proofs `ha` and `hb`. -/
theorem chartAt_eq_chartTransitionAt_smul {a b z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) :
    chartAt X b z = chartTransitionAt G X a b ha hb • chartAt X a z :=
  (chartTransitionAt_spec ha hb).eq_of_nhds

/-- Ambient neighborhood local constancy of `chartTransition` together with local coordinate
agreement on an open overlap neighborhood. -/
theorem eventually_chartTransition_eq {a b : M}
    (z : ↥((chartAt X a).source ∩ (chartAt X b).source)) :
    ∃ W : Set M, IsOpen W ∧ (z : M) ∈ W ∧
      ∃ hW : W ⊆ (chartAt X a).source ∩ (chartAt X b).source, ∀ w (hw : w ∈ W),
        chartAt X b w = chartTransition G X a b z • chartAt X a w ∧
          chartTransition G X a b ⟨w, hW hw⟩ = chartTransition G X a b z := by
  obtain ⟨W₀, hW₀_eq, hW₀_open, hzW₀⟩ := eventually_nhds_iff.mp (chartTransition_spec (G := G) z)
  exact ⟨W₀ ∩ ((chartAt X a).source ∩ (chartAt X b).source),
    hW₀_open.inter ((chartAt X a).open_source.inter (chartAt X b).open_source), ⟨hzW₀, z.property⟩,
    inter_subset_right, fun w hw ↦ ⟨hW₀_eq w hw.1,
      chartTransition_eq_iff.mpr (Filter.eventuallyEq_of_mem (hW₀_open.mem_nhds hw.1) hW₀_eq)⟩⟩
end ImplicitGroup

/-- `chartTransition G X a b` is locally constant on the open overlap `U_a ∩ U_b`. -/
theorem isLocallyConstant_chartTransition (a b : M) : IsLocallyConstant (chartTransition G X a b) :=
  (IsLocallyConstant.iff_exists_open _).mpr fun z ↦ by
    obtain ⟨W, hW_eq, hW_open, hzW⟩ := eventually_nhds_iff.mp (chartTransition_spec (G := G) z)
    exact ⟨Subtype.val ⁻¹' W, hW_open.preimage continuous_subtypeVal, hzW, fun _ hwW ↦
      chartTransition_eq_iff.mpr (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hwW) hW_eq)⟩

/-- Reflexivity of `chartTransitionAt` (`γ_{a, a}(z) = 1`). -/
@[simp, grind =] theorem chartTransitionAt_self (a : M) {z : M} (hz : z ∈ (chartAt X a).source) :
    chartTransitionAt G X a a hz hz = 1 :=
  (chartTransitionAt_eq_iff hz hz).mpr <|
    Eventually.of_forall fun y ↦ (one_smul G (chartAt X a y)).symm

/-- Reflexivity of `chartTransition` (`γ_{a, a}(z) = 1`). -/
@[simp, grind =] theorem chartTransition_self (a : M)
    (z : ↥((chartAt X a).source ∩ (chartAt X a).source)) :
    chartTransition G X a a z = 1 := chartTransitionAt_self G X a z.property.1

/-- **Triple-Overlap Cocycle Identity**: `γ_{b, c}(z) * γ_{a, b}(z) = γ_{a, c}(z)` on overlaps. -/
theorem chartTransitionAt_mul_chartTransitionAt (a b c : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) (hc : z ∈ (chartAt X c).source) :
    chartTransitionAt G X b c hb hc * chartTransitionAt G X a b ha hb =
      chartTransitionAt G X a c ha hc := by
  refine ((chartTransitionAt_eq_iff ha hc).mpr ?_).symm
  filter_upwards [chartTransitionAt_spec (G := G) ha hb,
    chartTransitionAt_spec (G := G) hb hc] with w h₁ h₂
  rw [h₂, h₁, mul_smul]

/-- Subtype form of the triple-overlap cocycle identity for `chartTransition`. -/
theorem chartTransition_mul_chartTransition (a b c : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) (hc : z ∈ (chartAt X c).source) :
    chartTransition G X b c ⟨z, hb, hc⟩ * chartTransition G X a b ⟨z, ha, hb⟩ =
      chartTransition G X a c ⟨z, ha, hc⟩ :=
  chartTransitionAt_mul_chartTransitionAt G X a b c ha hb hc

/-- Symmetry of `chartTransitionAt` (`γ_{b, a}(z) = γ_{a, b}(z)⁻¹` on `U_a ∩ U_b`). -/
theorem chartTransitionAt_symm (a b : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) :
    chartTransitionAt G X b a hb ha = (chartTransitionAt G X a b ha hb)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp <| (chartTransitionAt_mul_chartTransitionAt G X a b a ha hb ha).trans
    (chartTransitionAt_self G X a ha)

/-- Symmetry of `chartTransition` (`γ_{b, a}(z) = γ_{a, b}(z)⁻¹` on `U_a ∩ U_b`). -/
theorem chartTransition_symm (a b : M) {z : M} (ha : z ∈ (chartAt X a).source)
    (hb : z ∈ (chartAt X b).source) :
    chartTransition G X b a ⟨z, hb, ha⟩ = (chartTransition G X a b ⟨z, ha, hb⟩)⁻¹ :=
  chartTransitionAt_symm G X a b ha hb

/-- Along any path `η` inside `U_a ∩ U_b`, `chartTransitionAt G X a b` agrees at `η 0` and `η 1`. -/
theorem chartTransitionAt_eq_of_path {a b x y : M} (η : Path x y)
    (ha : ∀ t, η t ∈ (chartAt X a).source) (hb : ∀ t, η t ∈ (chartAt X b).source) :
    chartTransitionAt G X a b (η.source ▸ ha 0) (η.source ▸ hb 0) =
      chartTransitionAt G X a b (η.target ▸ ha 1) (η.target ▸ hb 1) :=
  (congrArg (chartTransition G X a b) (Subtype.ext η.source)).symm.trans <|
    (((isLocallyConstant_chartTransition G X a b).comp_continuous
      (η.continuous.subtype_mk fun t ↦ ⟨ha t, hb t⟩)).apply_eq_of_preconnectedSpace (0 : I) (1 : I)
      ).trans (congrArg (chartTransition G X a b) (Subtype.ext η.target))
end ChartTransition

/-! ### Part 2: Path Continuation, Adapted Subdivisions, and Fundamental-Groupoid Holonomy -/

section SubdivCenter
variable {α : Type*} {m : ℕ} (x y : α) (b : Fin m → α)

/-- Extended center sequence `(b₀ = x, b₁, …, bₘ, b_{m+1} = y)` for an adapted subdivision. -/
def subdivCenter (k : Fin (m + 2)) : α := Fin.cases x (fun j ↦ Fin.lastCases y b j) k

/-- Definitional unfolding lemma for `subdivCenter`. -/
theorem subdivCenter_def (k : Fin (m + 2)) :
    subdivCenter x y b k = Fin.cases x (fun j ↦ Fin.lastCases y b j) k := (rfl)

/-- The initial vertex `subdivCenter x y b 0` equals `x`. -/
@[simp, grind =] theorem subdivCenter_zero : subdivCenter x y b 0 = x := (rfl)

/-- The terminal vertex `subdivCenter x y b (Fin.last (m + 1))` equals `y`. -/
@[simp, grind =] theorem subdivCenter_last : subdivCenter x y b (Fin.last (m + 1)) = y := by
  change Fin.cases x (fun j ↦ Fin.lastCases y b j) (Fin.last m).succ = y
  rw [Fin.cases_succ, Fin.lastCases_last]

/-- The interior vertex `subdivCenter x y b i.castSucc.succ` equals `b i`. -/
@[simp, grind =] theorem subdivCenter_succ_castSucc (i : Fin m) :
    subdivCenter x y b i.castSucc.succ = b i := by
  rw [subdivCenter, Fin.cases_succ, Fin.lastCases_castSucc]
end SubdivCenter

section PathTransport
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [IsAnalyticalSMul G X] {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [HasGroupoid M (smulGroupoid G X)]

/-- Local transport functor on `(chartAt X a).source`, sending any path class from `x` to `y` in
`U_a` to `MulOpposite.op (γ_{a, x}(x) * γ_{y, a}(y))` in `CategoryTheory.SingleObj Gᵐᵒᵖ`. -/
noncomputable def localChartTransportFunctor (a : M) :
    _root_.FundamentalGroupoid ↥(chartAt X a).source ⥤ CategoryTheory.SingleObj Gᵐᵒᵖ where
  obj _ := CategoryTheory.SingleObj.star Gᵐᵒᵖ
  map {x y} _ := MulOpposite.op
    (chartTransitionAt G X a x.as.val x.as.property (mem_chart_source X x.as.val) *
      chartTransitionAt G X y.as.val a (mem_chart_source X y.as.val) y.as.property)
  map_id x := by
    rw [CategoryTheory.SingleObj.id_as_one, ← MulOpposite.op_one]; congr 1
    rw [chartTransitionAt_mul_chartTransitionAt G X x.as.val a x.as.val
      (mem_chart_source X x.as.val) x.as.property
          (mem_chart_source X x.as.val), chartTransitionAt_self]
  map_comp {x y z} _ _ := by
    rw [CategoryTheory.SingleObj.comp_as_mul, ← MulOpposite.op_mul]; congr 1
    have hmid : chartTransitionAt G X y.as.val a (mem_chart_source X y.as.val) y.as.property *
        chartTransitionAt G X a y.as.val y.as.property (mem_chart_source X y.as.val) = 1 := by
      rw [chartTransitionAt_mul_chartTransitionAt G X a y.as.val a
        y.as.property (mem_chart_source X y.as.val) y.as.property, chartTransitionAt_self]
    rw [mul_assoc, ← mul_assoc (chartTransitionAt G X y.as.val a _ _), hmid, one_mul]

/-- Evaluation of `(localChartTransportFunctor G X a).map q` as an opposite transition product. -/
theorem localChartTransportFunctor_map (a : M)
    {x y : _root_.FundamentalGroupoid ↥(chartAt X a).source} (q : x ⟶ y) :
    (localChartTransportFunctor G X a).map q = MulOpposite.op
      (chartTransitionAt G X a x.as.val x.as.property (mem_chart_source X x.as.val) *
        chartTransitionAt G X y.as.val a (mem_chart_source X y.as.val) y.as.property) := (rfl)

/-- Overlap compatibility of `localChartTransportFunctor` on `U_a ∩ U_b`. -/
theorem localChartTransportFunctor_compat (a b : M) :
    _root_.FundamentalGroupoid.map (ContinuousMap.inclusion (inter_subset_left :
          (chartAt X a).source ∩ (chartAt X b).source ⊆ (chartAt X a).source)) ⋙
        localChartTransportFunctor G X a =
      _root_.FundamentalGroupoid.map (ContinuousMap.inclusion (inter_subset_right :
          (chartAt X a).source ∩ (chartAt X b).source ⊆ (chartAt X b).source)) ⋙
        localChartTransportFunctor G X b := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y q ↦ ?_
  simp only [Functor.comp_map, localChartTransportFunctor_map, eqToHom_refl,
    Category.id_comp, Category.comp_id]; congr 1
  induction q using Path.Homotopic.Quotient.ind with
  | mk η =>
    have hconst := chartTransitionAt_eq_of_path G X (η.map continuous_subtypeVal)
      (fun t ↦ (η t).property.2) (fun t ↦ (η t).property.1)
    have h₁ := chartTransitionAt_mul_chartTransitionAt G X b a x.as.val
      x.as.property.2 x.as.property.1 (mem_chart_source X x.as.val)
    have h₂ := chartTransitionAt_mul_chartTransitionAt G X y.as.val a b
      (mem_chart_source X y.as.val) y.as.property.1 y.as.property.2
    have hinv : chartTransitionAt G X b a y.as.property.2 y.as.property.1 *
        chartTransitionAt G X a b y.as.property.1 y.as.property.2 = 1 := by
      rw [chartTransitionAt_mul_chartTransitionAt G X a b a y.as.property.1 y.as.property.2
          y.as.property.1,
        chartTransitionAt_self]
    calc chartTransitionAt G X a x.as.val x.as.property.1 (mem_chart_source X x.as.val) *
          chartTransitionAt G X y.as.val a (mem_chart_source X y.as.val) y.as.property.1
        = (chartTransitionAt G X a x.as.val x.as.property.1 (mem_chart_source X x.as.val) *
            chartTransitionAt G X b a x.as.property.2 x.as.property.1) *
            (chartTransitionAt G X a b y.as.property.1 y.as.property.2 *
              chartTransitionAt G X y.as.val a (mem_chart_source X y.as.val) y.as.property.1) := by
          rw [hconst, ← mul_assoc, mul_assoc (chartTransitionAt G X a x.as.val _ _), hinv, mul_one]
      _ = chartTransitionAt G X b x.as.val x.as.property.2 (mem_chart_source X x.as.val) *
            chartTransitionAt G X y.as.val b (mem_chart_source X y.as.val) y.as.property.2 := by
                rw [h₁, h₂]

variable (M) in
/-- Global fundamental-groupoid transport functor `Π₁(M) ⥤ SingleObj Gᵐᵒᵖ` glued over charts. -/
noncomputable def chartTransportFunctor :
    _root_.FundamentalGroupoid M ⥤ CategoryTheory.SingleObj Gᵐᵒᵖ :=
  TauCeti.FundamentalGroupoid.glue (fun x : M ↦ ⟨x, chart_source_mem_nhds X x⟩)
    (localChartTransportFunctor G X) (localChartTransportFunctor_compat G X)

/-- Definitional unfolding lemma for `chartTransportFunctor`. -/
theorem chartTransportFunctor_def :
    chartTransportFunctor G X M =
      TauCeti.FundamentalGroupoid.glue (fun x : M ↦ ⟨x, chart_source_mem_nhds X x⟩)
        (localChartTransportFunctor G X) (localChartTransportFunctor_compat G X) := (rfl)

/-- Restricting `chartTransportFunctor G X M` to `(chartAt X a).source` recovers
`localChartTransportFunctor G X a`. -/
@[simp] theorem map_subtypeVal_comp_chartTransportFunctor (a : M) :
    _root_.FundamentalGroupoid.map (ContinuousMap.subtypeVal (chartAt X a).source) ⋙
        chartTransportFunctor G X M = localChartTransportFunctor G X a :=
  TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue
    (fun x : M ↦ ⟨x, chart_source_mem_nhds X x⟩)
    (localChartTransportFunctor G X) (localChartTransportFunctor_compat G X) a

/-- Uniqueness of `chartTransportFunctor G X M` from its restriction to each chart domain. -/
theorem eq_chartTransportFunctor {F : _root_.FundamentalGroupoid M ⥤ CategoryTheory.SingleObj Gᵐᵒᵖ}
    (hF : ∀ a : M, _root_.FundamentalGroupoid.map (ContinuousMap.subtypeVal (chartAt X a).source) ⋙
      F = localChartTransportFunctor G X a) : F = chartTransportFunctor G X M :=
  TauCeti.FundamentalGroupoid.eq_glue (fun x : M ↦ ⟨x, chart_source_mem_nhds X x⟩)
    (localChartTransportFunctor G X) (localChartTransportFunctor_compat G X) hF

/-- The **path-transport operator** `τ_{[α]} : G` along `q : Path.Homotopic.Quotient x y` in a
`(G, X)`-manifold `M`, converting the terminal chart germ `chartAt X y` back into the analytically
continued initial chart germ `chartAt X x`. -/
noncomputable def pathTransport {x y : M} (q : Path.Homotopic.Quotient x y) : G :=
  MulOpposite.unop ((chartTransportFunctor G X M).map
    (q : _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk y))

/-- Definitional unfolding lemma for `pathTransport`. -/
theorem pathTransport_def {x y : M} (q : Path.Homotopic.Quotient x y) :
    pathTransport G X q = MulOpposite.unop ((chartTransportFunctor G X M).map
      (q : _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk y)) := (rfl)

/-- Transport along the constant path class at `x` is the identity `1 : G`. -/
@[simp] theorem pathTransport_refl (x : M) :
    pathTransport G X (Path.Homotopic.Quotient.refl x) = 1 := by
  have hid : (Path.Homotopic.Quotient.refl x :
      _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk x) =
      𝟙 (_root_.FundamentalGroupoid.mk x) := (_root_.FundamentalGroupoid.id_eq_path_refl _).symm
  rw [pathTransport_def, hid, CategoryTheory.Functor.map_id,
    CategoryTheory.SingleObj.id_as_one, MulOpposite.unop_one]

/-- Path transport is multiplicative under path concatenation
(`τ_{[α] * [β]} = τ_{[α]} * τ_{[β]}`). -/
@[simp, grind =] theorem pathTransport_trans {x y z : M}
    (q₁ : Path.Homotopic.Quotient x y) (q₂ : Path.Homotopic.Quotient y z) :
    pathTransport G X (q₁.trans q₂) = pathTransport G X q₁ * pathTransport G X q₂ := by
  rw [pathTransport_def, ← _root_.FundamentalGroupoid.comp_eq, CategoryTheory.Functor.map_comp,
    CategoryTheory.SingleObj.comp_as_mul, MulOpposite.unop_mul]; rfl

/-- Path transport of a reversed path class is the group inverse (`τ_{[α⁻¹]} = (τ_{[α]})⁻¹`). -/
@[simp, grind =] theorem pathTransport_symm {x y : M} (q : Path.Homotopic.Quotient x y) :
    pathTransport G X q.symm = (pathTransport G X q)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp <| by
    rw [← pathTransport_trans, Path.Homotopic.Quotient.symm_trans, pathTransport_refl]

/-- Endpoint casts do not change `pathTransport`. -/
@[simp] theorem pathTransport_cast {x y x' y' : M} (q : Path.Homotopic.Quotient x y)
    (hx : x' = x) (hy : y' = y) : pathTransport G X (q.cast hx hy) = pathTransport G X q := by
  subst hx hy; rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- For `γ : Path x y` inside `(chartAt X a).source`, `τ_{[γ]} = γ_{a, x}(x) * γ_{y, a}(y)`. -/
theorem pathTransport_of_forall_mem_chart_source {a x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ (chartAt X a).source) :
    pathTransport G X (Path.Homotopic.Quotient.mk γ) =
      chartTransitionAt G X a x (γ.source ▸ hγ 0) (mem_chart_source X x) *
        chartTransitionAt G X y a (mem_chart_source X y) (γ.target ▸ hγ 1) := by
  let x' : ↥(chartAt X a).source := ⟨x, γ.source ▸ hγ 0⟩
  let y' : ↥(chartAt X a).source := ⟨y, γ.target ▸ hγ 1⟩
  let γ' : Path x' y' := γ.codRestrict hγ
  have hhom := CategoryTheory.Functor.congr_hom (map_subtypeVal_comp_chartTransportFunctor G X a)
    (Path.Homotopic.Quotient.mk γ' :
      _root_.FundamentalGroupoid.mk x' ⟶ _root_.FundamentalGroupoid.mk y')
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id,
    localChartTransportFunctor_map] at hhom
  have hmap : (_root_.FundamentalGroupoid.map
      (ContinuousMap.subtypeVal (chartAt X a).source)).map
        (Path.Homotopic.Quotient.mk γ' :
          _root_.FundamentalGroupoid.mk x' ⟶ _root_.FundamentalGroupoid.mk y') =
      (Path.Homotopic.Quotient.mk γ :
        _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk y) := by
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ')
      (ContinuousMap.subtypeVal (chartAt X a).source) = _
    rw [← Path.Homotopic.Quotient.mk_map]
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_codRestrict (x := x') (y := y') γ hγ)
  rw [hmap] at hhom; exact congrArg MulOpposite.unop hhom

/-- For `γ : Path x y` inside `(chartAt X x).source`, `pathTransport G X [γ] = γ_{y, x}(y)`. -/
theorem pathTransport_of_forall_mem_source_left {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ (chartAt X x).source) :
    pathTransport G X (Path.Homotopic.Quotient.mk γ) =
      chartTransitionAt G X y x (mem_chart_source X y) (γ.target ▸ hγ 1) := by
  rw [pathTransport_of_forall_mem_chart_source G X γ hγ, chartTransitionAt_self, one_mul]

section SubdivisionFormula
variable {m : ℕ} {x y : M} (α : Path x y) (part : unitInterval.Partition m) (b : Fin m → M)

/-- Membership of the `k`-th subdivision vertex `α(t_k)` in `(chartAt X b_k).source`. -/
theorem mem_subdivCenter_left
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source)
    (k : Fin (m + 1)) : α (part.t k) ∈ (chartAt X (subdivCenter x y b k.castSucc)).source := by
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [Fin.castSucc_zero, subdivCenter_zero, part.t_zero, α.source]; exact mem_chart_source X x
  · rw [show i.succ.castSucc = i.castSucc.succ by ext; rfl, subdivCenter_succ_castSucc]
    exact hb i ⟨part.t_castSucc_le_succ i, le_rfl⟩

/-- Membership of the `k`-th subdivision vertex `α(t_k)` in `(chartAt X b_{k+1}).source`. -/
theorem mem_subdivCenter_right
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source)
    (k : Fin (m + 1)) : α (part.t k) ∈ (chartAt X (subdivCenter x y b k.succ)).source := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [Fin.succ_last, subdivCenter_last, part.t_last, α.target]; exact mem_chart_source X y
  · rw [subdivCenter_succ_castSucc]; exact hb i ⟨le_rfl, part.t_castSucc_le_succ i⟩

/-- Explicit **adapted-subdivision analytic continuation product**
`τ(α; {t_k}, {b_k}) = ∏_{k=0}^m γ_{b_{k+1}, b_k}(α(t_k))` along `part` and `b : Fin m → M`, where
`b₀ = x` and `b_{m+1} = y`. -/
noncomputable def subdivisionTransport
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source) : G :=
  (List.ofFn fun k : Fin (m + 1) ↦
    chartTransitionAt G X (subdivCenter x y b k.succ) (subdivCenter x y b k.castSucc)
      (mem_subdivCenter_right (X := X) α part b hb k)
      (mem_subdivCenter_left (X := X) α part b hb k)).prod

/-- Definitional unfolding lemma for `subdivisionTransport`. -/
theorem subdivisionTransport_def
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source) :
    subdivisionTransport G X α part b hb =
      (List.ofFn fun k : Fin (m + 1) ↦
        chartTransitionAt G X (subdivCenter x y b k.succ) (subdivCenter x y b k.castSucc)
          (mem_subdivCenter_right (X := X) α part b hb k)
          (mem_subdivCenter_left (X := X) α part b hb k)).prod := (rfl)

private theorem chartTransitionAt_congr {a a' c c' z : M} (ha' : a = a') (hc' : c = c')
    (ha1 : z ∈ (chartAt X a).source) (ha2 : z ∈ (chartAt X a').source)
    (hc1 : z ∈ (chartAt X c).source) (hc2 : z ∈ (chartAt X c').source) :
    chartTransitionAt G X a' c' ha2 hc2 = chartTransitionAt G X a c ha1 hc1 := by subst ha' hc'; rfl

private theorem prefix_subpath_transport_eq
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source) :
    ∀ (r : ℕ) (hr : r ≤ m),
      let kr : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      pathTransport G X (Path.Homotopic.Quotient.mk (α.subpath (part.t 0) (part.t kr))) =
        ((List.ofFn fun j : Fin r ↦
          let kj : Fin (m + 1) := ⟨j.val, by omega⟩
          chartTransitionAt G X (subdivCenter x y b kj.succ) (subdivCenter x y b kj.castSucc)
            (mem_subdivCenter_right (X := X) α part b hb kj)
            (mem_subdivCenter_left (X := X) α part b hb kj)).prod) *
          chartTransitionAt G X (α (part.t kr)) (subdivCenter x y b kr.castSucc)
            (mem_chart_source X _) (mem_subdivCenter_left (X := X) α part b hb kr) := by
  intro r hr; induction r with
  | zero =>
    dsimp only
    change pathTransport G X (Path.Homotopic.Quotient.mk (α.subpath (part.t 0) (part.t 0))) = _
    have h0 : α (part.t ⟨0, Nat.lt_succ_of_le hr⟩) =
        subdivCenter x y b (⟨0, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).castSucc := by
      change α (part.t 0) = subdivCenter x y b 0; rw [part.t_zero, α.source, subdivCenter_zero]
    rw [Path.Homotopic.Quotient.subpath_self, pathTransport_refl, List.ofFn_zero, List.prod_nil,
      one_mul, chartTransitionAt_congr G X rfl h0 (mem_chart_source X _) (mem_chart_source X _)
        (mem_chart_source X _) _, chartTransitionAt_self]
  | succ r ih =>
    dsimp only
    let kr : Fin (m + 1) := ⟨r, by omega⟩
    let kr1 : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
    let ir : Fin m := ⟨r, hr⟩
    rw [← Path.Homotopic.mk_subpath_trans_mk_subpath α (part.t 0) (part.t kr) (part.t kr1),
      pathTransport_trans, ih (Nat.le_of_succ_le hr)]
    have hseg : ∀ s, α.subpath (part.t kr) (part.t kr1) s ∈ (chartAt X (b ir)).source :=
      Path.subpath_apply_mem (hb ir) ⟨le_rfl, part.t_castSucc_le_succ ir⟩
        ⟨part.t_castSucc_le_succ ir, le_rfl⟩
    rw [pathTransport_of_forall_mem_chart_source G X _ hseg]
    have hmid : chartTransitionAt G X (α (part.t kr)) (subdivCenter x y b kr.castSucc)
          (mem_chart_source X _) (mem_subdivCenter_left (X := X) α part b hb kr) *
        chartTransitionAt G X (b ir) (α (part.t kr))
          ((α.subpath (part.t kr) (part.t kr1)).source ▸ hseg 0) (mem_chart_source X _) =
        chartTransitionAt G X (subdivCenter x y b kr.succ) (subdivCenter x y b kr.castSucc)
          (mem_subdivCenter_right (X := X) α part b hb kr)
          (mem_subdivCenter_left (X := X) α part b hb kr) := by
      rw [← chartTransitionAt_mul_chartTransitionAt G X _ (α (part.t kr)) _
        (mem_subdivCenter_right (X := X) α part b hb kr) (mem_chart_source X _)
        (mem_subdivCenter_left (X := X) α part b hb kr)]
      exact congrArg (_ * ·)
        (chartTransitionAt_congr G X (subdivCenter_succ_castSucc x y b ir) rfl _ _ _ _)
    have hkr1 : subdivCenter x y b kr1.castSucc = b ir := by
      rw [show kr1.castSucc = ir.castSucc.succ by ext; rfl, subdivCenter_succ_castSucc]
    have htail := chartTransitionAt_congr G X rfl hkr1 (mem_chart_source X _)
      (mem_chart_source X _) (mem_subdivCenter_left (X := X) α part b hb kr1)
      ((α.subpath (part.t kr) (part.t kr1)).target ▸ hseg 1)
    rw [List.ofFn_succ', List.prod_concat, htail, mul_assoc,
      ← mul_assoc (chartTransitionAt G X (α (part.t kr)) _ _ _), hmid, ← mul_assoc]; rfl

/-- **Subdivision Independence and Explicit Product Formula**: for any adapted subdivision `part` of
`[0, 1]` and chart centers `b : Fin m → M` with `α([t_k, t_{k+1}]) ⊆ U_{b_{k+1}}`,
`pathTransport G X [α] = subdivisionTransport G X α part b hb`. -/
theorem pathTransport_eq_subdivisionTransport
    (hb : ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source) :
    pathTransport G X (Path.Homotopic.Quotient.mk α) = subdivisionTransport G X α part b hb := by
  have hsub : (Path.Homotopic.Quotient.mk (α.subpath (part.t 0) (part.t (Fin.last m)))).cast
      (by rw [part.t_zero, α.source]) (by rw [part.t_last, α.target]) =
      Path.Homotopic.Quotient.mk α :=
    eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).trans
      (Path.Homotopic.hpath_hext fun s ↦ by simp [Path.subpath, part.t_zero, part.t_last]))
  rw [← hsub, pathTransport_cast]
  have key := prefix_subpath_transport_eq G X α part b hb m le_rfl; dsimp only at key
  change pathTransport G X
    (Path.Homotopic.Quotient.mk (α.subpath (part.t 0) (part.t (Fin.last m)))) =
    (List.ofFn fun j : Fin m ↦
      chartTransitionAt G X (subdivCenter x y b j.castSucc.succ)
        (subdivCenter x y b j.castSucc.castSucc)
        (mem_subdivCenter_right (X := X) α part b hb j.castSucc)
        (mem_subdivCenter_left (X := X) α part b hb j.castSucc)).prod *
      chartTransitionAt G X (α (part.t (Fin.last m))) (subdivCenter x y b (Fin.last m).castSucc)
        (mem_chart_source X _) (mem_subdivCenter_left (X := X) α part b hb (Fin.last m)) at key
  have hlast : subdivCenter x y b (Fin.last m).succ = α (part.t (Fin.last m)) := by
    rw [Fin.succ_last, subdivCenter_last, part.t_last, α.target]
  rw [key, subdivisionTransport_def, List.ofFn_succ', List.prod_concat]
  exact congrArg (_ * ·) (chartTransitionAt_congr G X hlast rfl _ _ _ _)
end SubdivisionFormula

/-- Existence of an adapted subdivision for any path `α : Path x y` in a `(G, X)`-manifold `M`. -/
theorem exists_adapted_subdivision {x y : M} (α : Path x y) :
    ∃ (m : ℕ) (part : unitInterval.Partition m) (b : Fin m → M), ∀ i : Fin m,
      MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt X (b i)).source := by
  obtain ⟨m, t, ht0, htm, hmono, hcov⟩ := α.exists_monotone_range_subpath_subset
    (U := fun a : M ↦ (chartAt X a).source) fun s ↦
      ⟨α s, α.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds X (α s))⟩
  choose b hb using hcov; refine ⟨m, ⟨t, hmono, ht0, htm⟩, b, fun i s hs ↦ ?_⟩
  have hbi := hb i; rw [Path.range_subpath_of_le _ _ _ (hmono i.castSucc_le_succ)] at hbi
  exact hbi ⟨s, hs, rfl⟩

/-- The **holonomy homomorphism** `holonomyHom G X x₀ : FundamentalGroup M x₀ →* G` of a
`(G, X)`-manifold `M` at basepoint `x₀`, sending `g ↦ pathTransport G X g⁻¹.toPath` so that left
deck action `g • mk p q = mk p (g⁻¹.toPath.trans q)` satisfies
`universalDevelopingMap (g • e) = holonomyHom g • universalDevelopingMap e`. -/
noncomputable def holonomyHom (x₀ : M) : FundamentalGroup M x₀ →* G where
  toFun g := pathTransport G X g⁻¹.toPath
  map_one' := by rw [inv_one, FundamentalGroup.one_def, pathTransport_refl]
  map_mul' g₁ g₂ := by rw [mul_inv_rev, FundamentalGroup.mul_def, pathTransport_trans]

/-- Evaluation of `holonomyHom G X x₀ g` as path transport along `g⁻¹.toPath`. -/
@[simp, grind =] theorem holonomyHom_apply (x₀ : M) (g : FundamentalGroup M x₀) :
    holonomyHom G X x₀ g = pathTransport G X g⁻¹.toPath := (rfl)

/-- Evaluating `holonomyHom G X x₀` at `g⁻¹` gives path transport along `g.toPath`. -/
theorem holonomyHom_inv_apply (x₀ : M) (g : FundamentalGroup M x₀) :
    holonomyHom G X x₀ g⁻¹ = pathTransport G X g.toPath := by rw [holonomyHom_apply, inv_inv]

/-- On `FundamentalGroup.fromPath q`, `holonomyHom` equals `(pathTransport G X q)⁻¹`. -/
@[grind =] theorem holonomyHom_fromPath (x₀ : M) (q : Path.Homotopic.Quotient x₀ x₀) :
    holonomyHom G X x₀ (FundamentalGroup.fromPath q) = (pathTransport G X q)⁻¹ := by
  rw [holonomyHom_apply, show (FundamentalGroup.fromPath q)⁻¹ = FundamentalGroup.fromPath q.symm
    from CategoryTheory.End.ext rfl]
  exact pathTransport_symm G X q
end PathTransport

/-! ### Part 3: Ehresmann--Thurston Developing Theorem -/

section ComapAndCoverSection
/-- Every deck transformation `(g • ·)` on `UniversalCover x₀` is a `(G, X)`-map. -/
theorem isSMulChartedMap_deck_smul (G X : Type*) [Monoid G] [TopologicalSpace X] [MulAction G X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (x₀ : M) (g : FundamentalGroup M x₀) :
    IsSMulChartedMap G X (g • · : UniversalCover x₀ → UniversalCover x₀) :=
  (UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isSMulChartedMap_of_comp
    (continuous_const_smul g) <| by
      rw [show (UniversalCover.proj : UniversalCover x₀ → M) ∘ (g • ·) = UniversalCover.proj
        from funext (UniversalCover.proj_smul g)]
      exact (UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isSMulChartedMap_chartedSpaceComap G

section SimplyConnectedSection
variable {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]

/-- Canonical pointed homeomorphism `UniversalCover x₀ ≃ₜ M` over a simply connected, locally
path-connected space `M`, whose inverse sends `p : M` to `(p, [somePath x₀ p])`. -/
noncomputable def simplyConnectedCoverHomeomorph (x₀ : M) : UniversalCover x₀ ≃ₜ M :=
  (Equiv.mk UniversalCover.proj
    (fun p ↦ UniversalCover.mk p (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ p)))
    (fun ⟨p, _⟩ ↦ congrArg (UniversalCover.mk p) (Subsingleton.elim _ _))
    fun _ ↦ rfl).toHomeomorphOfContinuousOpen (UniversalCover.continuous_proj x₀)
      (UniversalCover.isOpenMap_proj x₀)

/-- Forward evaluation of `simplyConnectedCoverHomeomorph x₀` is `UniversalCover.proj`. -/
@[simp, grind =] theorem simplyConnectedCoverHomeomorph_apply (x₀ : M) (e : UniversalCover x₀) :
    simplyConnectedCoverHomeomorph x₀ e = e.proj := (rfl)

/-- Projecting `(simplyConnectedCoverHomeomorph x₀).symm p` back to `M` yields `p`. -/
@[simp, grind =] theorem proj_simplyConnectedCoverHomeomorph_symm (x₀ p : M) :
    ((simplyConnectedCoverHomeomorph x₀).symm p).proj = p := (rfl)

/-- Over a simply connected space, `(simplyConnectedCoverHomeomorph x₀).symm p` is represented by
any path `γ : Path x₀ p`. -/
theorem simplyConnectedCoverHomeomorph_symm_eq_mk (x₀ : M) {p : M} (γ : Path x₀ p) :
    (simplyConnectedCoverHomeomorph x₀).symm p =
      UniversalCover.mk p (Path.Homotopic.Quotient.mk γ) :=
  congrArg (UniversalCover.mk p) (Subsingleton.elim _ _)

/-- The section `(simplyConnectedCoverHomeomorph x₀).symm` sends `x₀` to `basepointLift x₀`. -/
@[simp] theorem simplyConnectedCoverHomeomorph_symm_self (x₀ : M) :
    (simplyConnectedCoverHomeomorph x₀).symm x₀ =
      (UniversalCover.basepointLift x₀ : UniversalCover x₀) := by
  rw [simplyConnectedCoverHomeomorph_symm_eq_mk x₀ (Path.refl x₀), UniversalCover.basepointLift_coe,
    Path.Homotopic.Quotient.mk_refl]

/-- The section `(simplyConnectedCoverHomeomorph x₀).symm` is a `(G, X)`-map. -/
theorem isSMulChartedMap_simplyConnectedCoverHomeomorph_symm (G X : Type*) [Monoid G]
    [TopologicalSpace X] [MulAction G X] [ChartedSpace X M] (x₀ : M) :
    IsSMulChartedMap G X (simplyConnectedCoverHomeomorph x₀).symm :=
  (UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isSMulChartedMap_of_comp
    (simplyConnectedCoverHomeomorph x₀).continuous_symm isSMulChartedMap_id
end SimplyConnectedSection
end ComapAndCoverSection

section EhresmannThurston
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [IsAnalyticalSMul G X]

namespace UniversalCover

omit [IsAnalyticalSMul G X] in
/-- Pulling back charts along `UniversalCover.proj` makes every transition map between preferred
charts of `UniversalCover x₀` lie in `smulGroupoid G X`. -/
theorem compatible_chartAt_smulGroupoid {M : Type*} [TopologicalSpace M]
    [ChartedSpace X M] [HasGroupoid M (smulGroupoid G X)] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (x₀ : M)
    (e₁ e₂ : _root_.TauCeti.UniversalCover x₀) :
    (chartAt X e₁).symm.trans (chartAt X e₂) ∈ smulGroupoid G X :=
  (_root_.TauCeti.UniversalCover.isCoveringMap x₀).isLocalHomeomorph
    |>.compatible_chartAt_chartedSpaceComap (smulGroupoid G X) e₁ e₂

end UniversalCover

private theorem eventually_exists_path_universalCover {M : Type*} [TopologicalSpace M]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
    (x₀ : M) (e : UniversalCover x₀) {V : Set M} (hV : V ∈ 𝓝 e.proj) :
    ∀ᶠ u in 𝓝 e, ∃ η : Path e.proj u.proj, (∀ t, η t ∈ V) ∧
      u = UniversalCover.mk u.proj (e.path.trans (Path.Homotopic.Quotient.mk η)) := by
  rcases e with ⟨p, q⟩
  set hp := (UniversalCover.isCoveringMap x₀).isLocalHomeomorph
  set L := hp.localInverseAt (UniversalCover.mk p q)
  obtain ⟨W, ⟨hW_open, hpW, hW_pc⟩, hWV⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
    (Filter.inter_mem (L.open_source.mem_nhds hp.apply_self_mem_localInverseAt_source) hV)
  filter_upwards [(L.open_target.inter (hW_open.preimage
    (UniversalCover.continuous_proj x₀))).mem_nhds ⟨hp.self_mem_localInverseAt_target, hpW⟩]
    with u ⟨huL, huW⟩
  obtain ⟨η, hηW⟩ := hW_pc.joinedIn p hpW u.proj huW; refine ⟨η, fun t ↦ (hWV (hηW t)).2, ?_⟩
  induction q using Path.Homotopic.Quotient.ind with
  | mk α =>
    let Γ : C(I, UniversalCover x₀) :=
      ⟨fun t ↦ L (η t), L.continuousOn.comp_continuous η.continuous fun t ↦ (hWV (hηW t)).1⟩
    let δ : Path (BasedPath.endpoint (BasedPath.ofPath α)) u.proj :=
      η.cast (BasedPath.endpoint_ofPath α) rfl
    have hΓ_eq : Γ = (UniversalCover.isCoveringMap x₀).liftPath δ.toContinuousMap
        (UniversalCover.ofBasedPath x₀ (BasedPath.ofPath α)) (by simp) :=
      ((UniversalCover.isCoveringMap x₀).eq_liftPath_iff' (γ := δ.toContinuousMap)
        (Γ := Γ) (by simp)).mpr
        ⟨by ext t; exact hp.apply_localInverseAt_of_mem (hWV (hηW t)).1, by
          change L (η 0) = _; rw [η.source, hp.localInverseAt_apply_self,
            UniversalCover.ofBasedPath_ofPath]⟩
    have hΓ1 : Γ 1 = u := by
      change L (η 1) = u; rw [η.target]
      exact (hp.localInverseAt_symm (UniversalCover.mk p (Path.Homotopic.Quotient.mk α)) ▸
        L.right_inv huL : L u.proj = u)
    have h_lift := UniversalCover.liftPath_apply_one_eq_ofBasedPath_append
      (x₀ := x₀) (α := BasedPath.ofPath α) δ
    rw [← hΓ_eq, hΓ1, UniversalCover.ofBasedPath_def] at h_lift
    refine h_lift.trans (UniversalCover.ext (BasedPath.endpoint_append _ _) ?_)
    rw [← Path.Homotopic.Quotient.mk_trans]; refine Path.Homotopic.hpath_hext fun t ↦ ?_
    rw [BasedPath.toPath_append]; change ((BasedPath.ofPath α).toPath.trans δ) t = (α.trans η) t
    simp only [Path.trans_apply]; split_ifs <;> rfl

private noncomputable def smulDevelopingMapEquiv [T2Space X] {N : Type*} [TopologicalSpace N]
    [ChartedSpace X N] [Nonempty N] [PreconnectedSpace N] {D₀ : N → X}
    (hD₀ : IsSMulChartedMap G X D₀) : G ≃ {D : N → X // IsSMulChartedMap G X D} where
  toFun g := ⟨fun u ↦ g • D₀ u, hD₀.const_smul g⟩
  invFun D := (existsUnique_smul_comp_of_isSMulChartedMap hD₀ D.property).choose
  left_inv g := ((existsUnique_smul_comp_of_isSMulChartedMap hD₀
    (hD₀.const_smul g)).choose_spec.2 g fun _ ↦ rfl).symm
  right_inv D := Subtype.ext <| funext fun u ↦
    ((existsUnique_smul_comp_of_isSMulChartedMap hD₀ D.property).choose_spec.1 u).symm

section UniversalCoverDeveloping
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [HasGroupoid M (smulGroupoid G X)]

/-- The **Ehresmann--Thurston universal-cover developing map**
`universalDevelopingMap G X x₀ : UniversalCover x₀ → X`, sending `e = (p, [α])` to
`pathTransport G X [α] • chartAt X p p`. -/
noncomputable def universalDevelopingMap (x₀ : M) (e : UniversalCover x₀) : X :=
  pathTransport G X e.path • chartAt X e.proj e.proj

/-- Definitional unfolding lemma for `universalDevelopingMap`. -/
theorem universalDevelopingMap_def (x₀ : M) (e : UniversalCover x₀) :
    universalDevelopingMap G X x₀ e = pathTransport G X e.path • chartAt X e.proj e.proj := (rfl)

/-- Evaluation of `universalDevelopingMap G X x₀` on `UniversalCover.mk p q`. -/
@[simp, grind =] theorem universalDevelopingMap_mk (x₀ p : M) (q : Path.Homotopic.Quotient x₀ p) :
    universalDevelopingMap G X x₀ (UniversalCover.mk p q) =
      pathTransport G X q • chartAt X p p := (rfl)

/-- At `UniversalCover.basepointLift x₀`, `universalDevelopingMap G X x₀` equals
`chartAt X x₀ x₀`. -/
theorem universalDevelopingMap_basepointLift (x₀ : M) :
    universalDevelopingMap G X x₀ (UniversalCover.basepointLift x₀ : UniversalCover x₀) =
      chartAt X x₀ x₀ := by
  rw [UniversalCover.basepointLift_coe, universalDevelopingMap_mk, pathTransport_refl, one_smul]

/-- **Deck Equivariance of the Universal Developing Map**:
`universalDevelopingMap G X x₀ (g • e) = holonomyHom G X x₀ g • universalDevelopingMap G X x₀ e`. -/
@[simp, grind =] theorem universalDevelopingMap_smul (x₀ : M) (g : FundamentalGroup M x₀)
    (e : UniversalCover x₀) :
    universalDevelopingMap G X x₀ (g • e) =
      holonomyHom G X x₀ g • universalDevelopingMap G X x₀ e := by
  rcases e with ⟨p, q⟩; rw [UniversalCover.smul_mk, universalDevelopingMap_mk,
    universalDevelopingMap_mk, pathTransport_trans, mul_smul, holonomyHom_apply]

section LocallyPathConnectedSLSC
variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]

/-- Near `e`, `universalDevelopingMap` agrees with `pathTransport G X e.path • chartAt X e`. -/
theorem universalDevelopingMap_eventuallyEq_chartAt (x₀ : M) (e : UniversalCover x₀) :
    universalDevelopingMap G X x₀ =ᶠ[𝓝 e] fun u ↦ pathTransport G X e.path • chartAt X e u := by
  filter_upwards [eventually_exists_path_universalCover x₀ e
    ((chartAt X e.proj).open_source.mem_nhds (mem_chart_source X e.proj))] with u ⟨η, hη, hu_eq⟩
  conv_lhs => rw [hu_eq]
  rw [universalDevelopingMap_mk, pathTransport_trans,
    pathTransport_of_forall_mem_source_left G X η hη, mul_smul,
    ← chartAt_eq_chartTransitionAt_smul (G := G) (mem_chart_source X u.proj) (η.target ▸ hη 1)]
  exact congrArg (pathTransport G X e.path • ·)
    ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.chartAt_chartedSpaceComap_apply e u).symm

/-- `universalDevelopingMap G X x₀` is a `(G, X)`-developing map on `UniversalCover x₀`. -/
theorem isSMulChartedMap_universalDevelopingMap (x₀ : M) :
    IsSMulChartedMap G X (universalDevelopingMap G X x₀) :=
  isSMulChartedMap_model_iff.mpr fun e ↦
    ⟨pathTransport G X e.path, universalDevelopingMap_eventuallyEq_chartAt G X x₀ e⟩

/-- `universalDevelopingMap G X x₀` is continuous. -/
@[fun_prop] theorem continuous_universalDevelopingMap (x₀ : M) :
    Continuous (universalDevelopingMap G X x₀) :=
  (isSMulChartedMap_universalDevelopingMap G X x₀).continuous

/-- `universalDevelopingMap G X x₀` is a local homeomorphism. -/
theorem isLocalHomeomorph_universalDevelopingMap (x₀ : M) :
    IsLocalHomeomorph (universalDevelopingMap G X x₀) :=
  (isSMulChartedMap_universalDevelopingMap G X x₀).isLocalHomeomorph

/-- Near `basepointLift x₀`, `universalDevelopingMap` agrees with `chartAt X x₀ ∘ proj`. -/
theorem universalDevelopingMap_eventuallyEq_basepointLift (x₀ : M) :
    universalDevelopingMap G X x₀ =ᶠ[𝓝 (UniversalCover.basepointLift x₀ : UniversalCover x₀)]
      (chartAt X x₀ ∘ UniversalCover.proj) := by
  rw [UniversalCover.basepointLift_coe]
  refine (universalDevelopingMap_eventuallyEq_chartAt G X x₀
    (UniversalCover.mk x₀ (Path.Homotopic.Quotient.refl x₀))).mono fun u hu ↦ ?_
  dsimp only at hu; rw [hu, pathTransport_refl, one_smul]
  exact (UniversalCover.isCoveringMap x₀).isLocalHomeomorph.chartAt_chartedSpaceComap_apply
    (UniversalCover.mk x₀ (Path.Homotopic.Quotient.refl x₀)) u

section HausdorffModel
variable [T2Space X]

/-- **Ehresmann--Thurston Universal Developing Uniqueness**: on `UniversalCover x₀` into a
Hausdorff model space `X`, `universalDevelopingMap G X x₀` is the unique developing map whose germ
at `UniversalCover.basepointLift x₀` agrees with `chartAt X x₀ ∘ UniversalCover.proj`. -/
theorem existsUnique_universalDevelopingMap (x₀ : M) :
    ∃! D : UniversalCover x₀ → X, IsSMulChartedMap G X D ∧
      D =ᶠ[𝓝 (UniversalCover.basepointLift x₀ : UniversalCover x₀)]
        (chartAt X x₀ ∘ UniversalCover.proj) :=
  ⟨universalDevelopingMap G X x₀, ⟨isSMulChartedMap_universalDevelopingMap G X x₀,
    universalDevelopingMap_eventuallyEq_basepointLift G X x₀⟩,
    fun _ ⟨hD, hgerms⟩ ↦ hD.eq_of_eventuallyEq (isSMulChartedMap_universalDevelopingMap G X x₀)
      (hgerms.trans (universalDevelopingMap_eventuallyEq_basepointLift G X x₀).symm)⟩

/-- Any `(G, X)`-map on `UniversalCover x₀` with germ `chartAt X x₀ ∘ UniversalCover.proj` at
`basepointLift x₀` equals `universalDevelopingMap G X x₀`. -/
theorem eq_universalDevelopingMap_of_eventuallyEq (x₀ : M) {D : UniversalCover x₀ → X}
    (hD : IsSMulChartedMap G X D)
    (hgerms : D =ᶠ[𝓝 (UniversalCover.basepointLift x₀ : UniversalCover x₀)]
      (chartAt X x₀ ∘ UniversalCover.proj)) : D = universalDevelopingMap G X x₀ :=
  (existsUnique_universalDevelopingMap G X x₀).unique ⟨hD, hgerms⟩
    ⟨isSMulChartedMap_universalDevelopingMap G X x₀,
      universalDevelopingMap_eventuallyEq_basepointLift G X x₀⟩

/-- `holonomyHom G X x₀` agrees with `developingHolonomyHom` of `universalDevelopingMap`. -/
theorem holonomyHom_eq_developingHolonomyHom (x₀ : M) :
    holonomyHom G X x₀ = developingHolonomyHom (isSMulChartedMap_universalDevelopingMap G X x₀)
      (isSMulChartedMap_deck_smul G X x₀) :=
  eq_developingHolonomyHom_of_forall_smul (isSMulChartedMap_universalDevelopingMap G X x₀)
    (isSMulChartedMap_deck_smul G X x₀) (universalDevelopingMap_smul G X x₀)

/-- **Uniqueness of the Holonomy Homomorphism**: `holonomyHom G X x₀` is the unique homomorphism
`ρ : FundamentalGroup M x₀ →* G` making `universalDevelopingMap G X x₀` `ρ`-equivariant. -/
theorem existsUnique_holonomy_universalDevelopingMap (x₀ : M) :
    ∃! ρ : FundamentalGroup M x₀ →* G, ∀ (g : FundamentalGroup M x₀) (e : UniversalCover x₀),
      universalDevelopingMap G X x₀ (g • e) = ρ g • universalDevelopingMap G X x₀ e :=
  ⟨holonomyHom G X x₀, universalDevelopingMap_smul G X x₀, fun _ hρ ↦
    (eq_developingHolonomyHom_of_forall_smul (isSMulChartedMap_universalDevelopingMap G X x₀)
      (isSMulChartedMap_deck_smul G X x₀) hρ).trans
      (holonomyHom_eq_developingHolonomyHom G X x₀).symm⟩

/-- Explicit bijection `G ≃ {D : UniversalCover x₀ → X // IsSMulChartedMap G X D}` classifying all
developing maps on `UniversalCover x₀` as left `G`-translates
`g • universalDevelopingMap G X x₀`. -/
noncomputable def universalDevelopingMapEquiv (x₀ : M) :
    G ≃ {D : UniversalCover x₀ → X // IsSMulChartedMap G X D} :=
  smulDevelopingMapEquiv G X (isSMulChartedMap_universalDevelopingMap G X x₀)

/-- Forward evaluation of `universalDevelopingMapEquiv G X x₀ g` at `e`. -/
@[simp, grind =]
theorem universalDevelopingMapEquiv_apply (x₀ : M) (g : G) (e : UniversalCover x₀) :
    (universalDevelopingMapEquiv G X x₀ g).val e = g • universalDevelopingMap G X x₀ e := (rfl)

/-- The unique element `(universalDevelopingMapEquiv G X x₀).symm D : G` translates
`universalDevelopingMap G X x₀` onto `D.1`. -/
@[simp, grind =] theorem universalDevelopingMapEquiv_symm_smul (x₀ : M)
    (D : {D : UniversalCover x₀ → X // IsSMulChartedMap G X D}) (e : UniversalCover x₀) :
    (universalDevelopingMapEquiv G X x₀).symm D • universalDevelopingMap G X x₀ e = D.val e :=
  congrArg (fun F : {D : UniversalCover x₀ → X // IsSMulChartedMap G X D} ↦ F.val e)
    ((universalDevelopingMapEquiv G X x₀).apply_symm_apply D)

/-- Postcomposing `universalDevelopingMap` by `g • ·` conjugates `holonomyHom` by `g`. -/
theorem developingHolonomyHom_const_smul_universalDevelopingMap (x₀ : M) (g : G) :
    developingHolonomyHom ((isSMulChartedMap_universalDevelopingMap G X x₀).const_smul g)
        (isSMulChartedMap_deck_smul G X x₀) =
      (MulAut.conj g).toMonoidHom.comp (holonomyHom G X x₀) := by
  rw [developingHolonomyHom_const_smul (isSMulChartedMap_universalDevelopingMap G X x₀)
    (isSMulChartedMap_deck_smul G X x₀) g, ← holonomyHom_eq_developingHolonomyHom]
end HausdorffModel
end LocallyPathConnectedSLSC
end UniversalCoverDeveloping

/-! ### Part 4: Simply Connected `(G, X)`-Manifolds -/

section SimplyConnectedDeveloping
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [HasGroupoid M (smulGroupoid G X)]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]

/-- The **Ehresmann--Thurston developing map** `simplyConnectedDevelopingMap G X x₀ : M → X` on a
simply connected, locally path-connected `(G, X)`-manifold `M` normalized at `x₀ : M`. -/
noncomputable def simplyConnectedDevelopingMap (x₀ : M) (p : M) : X :=
  universalDevelopingMap G X x₀ ((simplyConnectedCoverHomeomorph x₀).symm p)

/-- Definitional unfolding lemma for `simplyConnectedDevelopingMap`. -/
theorem simplyConnectedDevelopingMap_def (x₀ p : M) :
    simplyConnectedDevelopingMap G X x₀ p =
      universalDevelopingMap G X x₀ ((simplyConnectedCoverHomeomorph x₀).symm p) := (rfl)

/-- Expressing `simplyConnectedDevelopingMap G X x₀ p` via path transport along `γ : Path x₀ p`. -/
theorem simplyConnectedDevelopingMap_eq_pathTransport_smul (x₀ : M) {p : M} (γ : Path x₀ p) :
    simplyConnectedDevelopingMap G X x₀ p =
      pathTransport G X (Path.Homotopic.Quotient.mk γ) • chartAt X p p := by
  rw [simplyConnectedDevelopingMap_def, simplyConnectedCoverHomeomorph_symm_eq_mk x₀ γ,
    universalDevelopingMap_mk]

/-- At the basepoint `x₀`, `simplyConnectedDevelopingMap G X x₀` evaluates to `chartAt X x₀ x₀`. -/
@[simp] theorem simplyConnectedDevelopingMap_self (x₀ : M) :
    simplyConnectedDevelopingMap G X x₀ x₀ = chartAt X x₀ x₀ := by
  rw [simplyConnectedDevelopingMap_def, simplyConnectedCoverHomeomorph_symm_self,
    universalDevelopingMap_basepointLift]

/-- `simplyConnectedDevelopingMap G X x₀ : M → X` is a `(G, X)`-developing map. -/
theorem isSMulChartedMap_simplyConnectedDevelopingMap (x₀ : M) :
    IsSMulChartedMap G X (simplyConnectedDevelopingMap G X x₀) :=
  (isSMulChartedMap_universalDevelopingMap G X x₀).comp
    (isSMulChartedMap_simplyConnectedCoverHomeomorph_symm G X x₀)

/-- `simplyConnectedDevelopingMap G X x₀` is continuous. -/
@[fun_prop] theorem continuous_simplyConnectedDevelopingMap (x₀ : M) :
    Continuous (simplyConnectedDevelopingMap G X x₀) :=
  (isSMulChartedMap_simplyConnectedDevelopingMap G X x₀).continuous

/-- `simplyConnectedDevelopingMap G X x₀` is a local homeomorphism. -/
theorem isLocalHomeomorph_simplyConnectedDevelopingMap (x₀ : M) :
    IsLocalHomeomorph (simplyConnectedDevelopingMap G X x₀) :=
  (isSMulChartedMap_simplyConnectedDevelopingMap G X x₀).isLocalHomeomorph

/-- Near `x₀ : M`, `simplyConnectedDevelopingMap G X x₀` agrees with `chartAt X x₀`. -/
theorem simplyConnectedDevelopingMap_eventuallyEq_chartAt (x₀ : M) :
    simplyConnectedDevelopingMap G X x₀ =ᶠ[𝓝 x₀] chartAt X x₀ := by
  have hc := ((simplyConnectedCoverHomeomorph x₀).continuous_symm.continuousAt (x := x₀)).tendsto
  rw [simplyConnectedCoverHomeomorph_symm_self] at hc
  exact hc.eventually (universalDevelopingMap_eventuallyEq_basepointLift G X x₀)

section HausdorffSimplyConnected
variable [T2Space X]

/-- **Ehresmann--Thurston Simply Connected Developing Theorem**: on a simply connected, locally
path-connected `(G, X)`-manifold `M` into a Hausdorff model space `X`,
`simplyConnectedDevelopingMap G X x₀` is the unique developing map whose germ at `x₀` agrees with
`chartAt X x₀`. -/
theorem existsUnique_simplyConnectedDevelopingMap (x₀ : M) :
    ∃! D : M → X, IsSMulChartedMap G X D ∧ D =ᶠ[𝓝 x₀] chartAt X x₀ :=
  ⟨simplyConnectedDevelopingMap G X x₀, ⟨isSMulChartedMap_simplyConnectedDevelopingMap G X x₀,
    simplyConnectedDevelopingMap_eventuallyEq_chartAt G X x₀⟩,
    fun _ ⟨hD, hgerms⟩ ↦ hD.eq_of_eventuallyEq
      (isSMulChartedMap_simplyConnectedDevelopingMap G X x₀)
      (hgerms.trans (simplyConnectedDevelopingMap_eventuallyEq_chartAt G X x₀).symm)⟩

/-- Any `(G, X)`-map on a simply connected manifold agreeing with `chartAt X x₀` near `x₀` equals
`simplyConnectedDevelopingMap G X x₀`. -/
theorem eq_simplyConnectedDevelopingMap_of_eventuallyEq (x₀ : M) {D : M → X}
    (hD : IsSMulChartedMap G X D) (hgerms : D =ᶠ[𝓝 x₀] chartAt X x₀) :
    D = simplyConnectedDevelopingMap G X x₀ :=
  (existsUnique_simplyConnectedDevelopingMap G X x₀).unique ⟨hD, hgerms⟩
    ⟨isSMulChartedMap_simplyConnectedDevelopingMap G X x₀,
      simplyConnectedDevelopingMap_eventuallyEq_chartAt G X x₀⟩

/-- Explicit bijection `G ≃ {D : M → X // IsSMulChartedMap G X D}` classifying all developing maps
on a simply connected, locally path-connected `(G, X)`-manifold `M` via left `G`-postcomposition
`g ↦ g • simplyConnectedDevelopingMap G X x₀`. -/
noncomputable def developingMapEquiv (x₀ : M) : G ≃ {D : M → X // IsSMulChartedMap G X D} :=
  smulDevelopingMapEquiv G X (isSMulChartedMap_simplyConnectedDevelopingMap G X x₀)

/-- Forward evaluation of `developingMapEquiv G X x₀ g` at `p`. -/
@[simp, grind =] theorem developingMapEquiv_apply (x₀ : M) (g : G) (p : M) :
    (developingMapEquiv G X x₀ g).val p = g • simplyConnectedDevelopingMap G X x₀ p := (rfl)

/-- The unique element `(developingMapEquiv G X x₀).symm D : G` translates
`simplyConnectedDevelopingMap G X x₀` onto `D.1`. -/
@[simp, grind =] theorem developingMapEquiv_symm_smul (x₀ : M)
    (D : {D : M → X // IsSMulChartedMap G X D}) (p : M) :
    (developingMapEquiv G X x₀).symm D • simplyConnectedDevelopingMap G X x₀ p = D.val p :=
  congrArg (fun F : {D : M → X // IsSMulChartedMap G X D} ↦ F.val p)
    ((developingMapEquiv G X x₀).apply_symm_apply D)
end HausdorffSimplyConnected
end SimplyConnectedDeveloping
end EhresmannThurston

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Witnesses (`ℝ` and `AddCircle (1 : ℝ)`) -/

section Witnesses
/-- Simply connected `[Nontrivial]` witness: on `(ℝ ≃ᴬ[ℝ] ℝ, ℝ)`, developing `ℝ` at `0` is `id`. -/
theorem simplyConnectedDevelopingMap_real_eq_id :
    simplyConnectedDevelopingMap (ℝ ≃ᴬ[ℝ] ℝ) ℝ (0 : ℝ) = id :=
  (eq_simplyConnectedDevelopingMap_of_eventuallyEq (ℝ ≃ᴬ[ℝ] ℝ) ℝ (0 : ℝ)
    isSMulChartedMap_id EventuallyEq.rfl).symm

/-- `AddCircle p` (`p > 0`) is a translation `(Multiplicative ℝ, ℝ)`-manifold. -/
instance instHasGroupoidAddCircleSMulGroupoid (p : ℝ) [Fact (0 < p)] :
    HasGroupoid (AddCircle p) (smulGroupoid (Multiplicative ℝ) ℝ) := by
  refine hasGroupoid_smulGroupoid_iff.mpr fun c hc c' hc' x hx ↦ ?_
  obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul
    (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas hc hy)
    (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas hc' hy) (c.map_target hx.1) hx.2
  refine ⟨Multiplicative.ofAdd (k • p), ?_⟩
  filter_upwards [(c.continuousAt_symm hx.1).eventually hk, c.eventually_right_inverse hx.1]
    with y hy1 hy2
  simp only [OpenPartialHomeomorph.trans_apply] at hy1 ⊢
  have hy1' : c' (c.symm y) = c (c.symm y) + k • p := hy1
  rw [hy1', hy2]; exact add_comm y (k • p)

private theorem eventuallyEq_chartAt_addCircle_coe (p : ℝ) [Fact (0 < p)] (x : AddCircle p)
    (t₀ : ℝ) (ht₀ : (t₀ : AddCircle p) = x) :
    (chartAt ℝ x ∘ ((↑) : ℝ → AddCircle p)) =ᶠ[𝓝 t₀] fun z : ℝ ↦ z + (chartAt ℝ x x - t₀) := by
  set c := chartAt ℝ x; let a : ℝ := c x - t₀
  have ha : (a : AddCircle p) = 0 := by
    dsimp only [a]; rw [QuotientAddGroup.mk_sub, AddCircle.coe_apply_of_mem_atlas
      (chart_mem_atlas ℝ x) (mem_chart_source ℝ x), ht₀, sub_self]
  have ht_tgt : t₀ + a ∈ c.target := by simpa [a] using c.map_source (mem_chart_source ℝ x)
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds
    (c.open_target.mem_nhds ht_tgt)] with z hz
  have hz' : z + a ∈ c.target := hz; have hright := c.right_inv hz'
  rwa [AddCircle.symm_apply_of_coe_apply
    (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) hy) hz',
    QuotientAddGroup.mk_add, ha, add_zero] at hright

/-- The covering projection `(↑) : ℝ → AddCircle p` (`p > 0`) is a `(Multiplicative ℝ, ℝ)`-map. -/
theorem isSMulChartedMap_coe_addCircle (p : ℝ) [Fact (0 < p)] :
    IsSMulChartedMap (Multiplicative ℝ) ℝ ((↑) : ℝ → AddCircle p) :=
  isSMulChartedMap_iff.mpr fun t ↦ isSMulChartedMapAt_iff.mpr
    ⟨(AddCircle.contMDiff_coe p 0).continuous.continuousAt,
      Multiplicative.ofAdd (chartAt ℝ (t : AddCircle p) (t : AddCircle p) - t),
      (eventuallyEq_chartAt_addCircle_coe p (t : AddCircle p) t rfl).mono fun z hz ↦
        hz.trans (add_comm z _)⟩

private noncomputable def addCircleUnitLoop : Path (0 : AddCircle (1 : ℝ)) 0 :=
  ⟨⟨fun t ↦ ((t : ℝ) : AddCircle (1 : ℝ)),
    (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous.comp continuous_subtypeVal⟩, by simp,
    AddCircle.coe_period (1 : ℝ)⟩

/-- Non-triviality witness on `AddCircle (1 : ℝ)` (`[Nontrivial]`): the `(Multiplicative ℝ, ℝ)`
holonomy homomorphism `holonomyHom (Multiplicative ℝ) ℝ (0 : AddCircle (1 : ℝ))` sends the inverse
class of the fundamental loop `t ↦ (t : AddCircle 1)` to `Multiplicative.ofAdd (1 : ℝ) ≠ 1`. -/
theorem nontrivial_holonomyHom_addCircle_one :
    Nontrivial (AddCircle (1 : ℝ)) ∧ ∃ g : FundamentalGroup (AddCircle (1 : ℝ)) 0,
      holonomyHom (Multiplicative ℝ) ℝ (0 : AddCircle (1 : ℝ)) g = Multiplicative.ofAdd (1 : ℝ) ∧
        holonomyHom (Multiplicative ℝ) ℝ (0 : AddCircle (1 : ℝ)) g ≠ 1 := by
  have hsurj : Function.Surjective ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.mk_surjective
  let _ : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap hsurj).locallyPathConnectedSpace
  let _ : SemilocallySimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    .of_isCoveringMap (AddCircle.isCoveringMap_coe (1 : ℝ)) hsurj
  let x₀ : AddCircle (1 : ℝ) := 0
  let e₀ : UniversalCover x₀ := (UniversalCover.basepointLift x₀ : UniversalCover x₀)
  obtain ⟨F, ⟨hF0, hF_proj⟩, _⟩ := UniversalCover.existsUnique_continuousMap_lifts x₀
    ⟨((↑) : ℝ → AddCircle (1 : ℝ)), (AddCircle.contMDiff_coe 1 0).continuous⟩ (0 : ℝ) e₀
    (UniversalCover.proj_basepointLift x₀)
  let c₀ : ℝ := chartAt ℝ x₀ x₀
  let G_dev : ℝ → ℝ := universalDevelopingMap (Multiplicative ℝ) ℝ x₀ ∘ F
  have hG_eq : G_dev = fun t : ℝ ↦ Multiplicative.ofAdd c₀ • t := by
    refine ((isSMulChartedMap_universalDevelopingMap (Multiplicative ℝ) ℝ x₀).comp
      ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isSMulChartedMap_of_comp F.continuous
        (hF_proj ▸ isSMulChartedMap_coe_addCircle 1))).eq_of_eventuallyEq
      (isSMulChartedMap_id.const_smul _) (p₀ := (0 : ℝ)) ?_
    have h1 : Tendsto F (𝓝 (0 : ℝ)) (𝓝 e₀) := hF0 ▸ F.continuous.continuousAt (x := (0 : ℝ)).tendsto
    filter_upwards [h1.eventually
      (universalDevelopingMap_eventuallyEq_basepointLift (Multiplicative ℝ) ℝ x₀),
      eventuallyEq_chartAt_addCircle_coe 1 x₀ 0 (QuotientAddGroup.mk_zero _)] with t ht1 ht2
    change universalDevelopingMap (Multiplicative ℝ) ℝ x₀ (F t) = c₀ + t
    have hct : chartAt ℝ x₀ (t : AddCircle (1 : ℝ)) = t + (c₀ - 0) := ht2
    rw [ht1, Function.comp_apply, show (F t).proj = (t : AddCircle (1 : ℝ)) from congrFun hF_proj t,
      hct, sub_zero, add_comm]
  have hF1 : F 1 = UniversalCover.mk x₀ (Path.Homotopic.Quotient.mk addCircleUnitLoop) := by
    simpa only [Function.comp_apply, Icc.coe_one, UniversalCover.ofBasedPath_ofPath] using
      UniversalCover.apply_one_eq_ofBasedPath (F.continuous.comp continuous_subtypeVal)
        (BasedPath.ofPath addCircleUnitLoop) (fun s ↦ congrFun hF_proj (s : ℝ)) (by
          change F 0 = _; rw [hF0]; dsimp only [e₀]
          rw [UniversalCover.basepointLift_coe, ← BasedPath.ofPath_refl,
            UniversalCover.ofBasedPath_ofPath, Path.Homotopic.Quotient.mk_refl])
  let g_loop : FundamentalGroup (AddCircle (1 : ℝ)) x₀ :=
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk addCircleUnitLoop))⁻¹
  have h_eval1 : G_dev 1 = holonomyHom (Multiplicative ℝ) ℝ x₀ g_loop • c₀ := by
    change universalDevelopingMap (Multiplicative ℝ) ℝ x₀ (F 1) = _
    have hg_e0 : g_loop • e₀ = F 1 := by
      rw [hF1]; dsimp only [e₀]; rw [UniversalCover.basepointLift_coe, UniversalCover.smul_mk,
        inv_inv, show (FundamentalGroup.fromPath _).toPath = _ from rfl,
        Path.Homotopic.Quotient.trans_refl]
    rw [← hg_e0, universalDevelopingMap_smul, universalDevelopingMap_basepointLift]
  have h_hol_eq : holonomyHom (Multiplicative ℝ) ℝ x₀ g_loop = Multiplicative.ofAdd (1 : ℝ) := by
    apply Multiplicative.toAdd.injective
    have hadd : (holonomyHom (Multiplicative ℝ) ℝ x₀ g_loop).toAdd + c₀ = c₀ + 1 :=
      h_eval1.symm.trans (by simpa [add_comm] using congrFun hG_eq 1)
    rw [toAdd_ofAdd]; linarith
  refine ⟨⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), 0, AddCircle.coe_half_period_ne_zero one_ne_zero⟩,
    g_loop, h_hol_eq, ?_⟩
  rw [h_hol_eq]; intro h1; have h0 : (1 : ℝ) = 0 := congrArg Multiplicative.toAdd h1; norm_num at h0
end Witnesses

end TauCeti
