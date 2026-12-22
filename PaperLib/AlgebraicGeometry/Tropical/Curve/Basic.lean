module

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Analysis.MetricGraph.Defs
public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Analysis.MetricGraph.PiecewiseAffine
public import PaperLib.Analysis.MetricGraph.Walk
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tropical Curves, End-Compactification, and Rational Functions

Abstract tropical curves modeled as finite connected metric multigraphs with finitely many
unbounded rays, their end-compactification `ExtPoint`, the semifield `RatFunc` of piecewise
integral-affine rational functions over `MaxTropical (WithBot ℝ)`, and concrete tropical curve
witnesses.

## Main declarations
1. `TropicalCurve`, `TropicalCurve.instFactIsConnected`,
   `TropicalCurve.instFactHasPosInfEdgeLen`, `TropicalCurve.ExtPoint`,
   `TropicalCurve.inftySet`, `TropicalCurve.finiteSet`,
   `TropicalCurve.instTopologicalSpaceExtPoint`, `TropicalCurve.isOpen_extPoint_iff`,
   `TropicalCurve.continuous_extPoint_finite`, `TropicalCurve.isOpenMap_extPoint_finite`,
   `TropicalCurve.isOpenEmbedding_extPoint_finite`, `TropicalCurve.tendsto_rayMap_atTop_infty`,
   `TropicalCurve.dense_finiteSet`, `TropicalCurve.t2Space_extPoint`,
   `TropicalCurve.compactSpace_extPoint`, `TropicalCurve.connectedSpace_extPoint`.
2. `isPiecewiseIntegralAffine_const`, `isPiecewiseIntegralAffine_max`,
   `isPiecewiseIntegralAffine_min`, `TropicalCurve.RatFunc`, `TropicalCurve.RatFunc.const`,
   `TropicalCurve.RatFunc.rayLimit`, `TropicalCurve.RatFunc.tendsto_rayLimit`,
   `TropicalCurve.RatFunc.evalExt`, `TropicalCurve.RatFunc.continuous_evalExt`,
   `TropicalCurve.RatFunc.evalExt_injective`, `TropicalCurve.RatFunc.mem_range_evalExt_iff`,
   `TropicalCurve.RatFunc.instSemifield`, `TropicalCurve.RatFunc.ofScalarHom`,
   `TropicalCurve.RatFunc.instAlgebraMaxTropical`, `TropicalCurve.RatFunc.evalFinite`,
   `TropicalCurve.RatFunc.ext_finite`.
3. Concrete witnesses `unitSegmentCurve` and `realLineCurve`.

## References

* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace AlgebraicGeometry.Tropical

/-! ### 1. Tropical Curves and End-Compactification -/

/-- A tropical curve presented by a finite connected metric multigraph with finitely many
bounded edges and finitely many unbounded rays. -/
structure TropicalCurve (V BEdge Ray : Type*) where
  /-- Underlying metric multigraph. -/
  graph : MetricGraph V BEdge Ray
  /-- Finiteness of the vertex set. -/
  finiteV : Finite V
  /-- Finiteness of the bounded edge set. -/
  finiteBEdge : Finite BEdge
  /-- Finiteness of the unbounded ray set. -/
  finiteRay : Finite Ray
  /-- Connectedness of the underlying metric graph (including nonemptiness). -/
  isConnected : graph.IsConnected

namespace TropicalCurve

variable {V BEdge Ray : Type*}

/-- Every tropical curve has a connected underlying metric graph. -/
instance instFactIsConnected (Γ : TropicalCurve V BEdge Ray) : Fact Γ.graph.IsConnected :=
  ⟨Γ.isConnected⟩

/-- Every tropical curve has a positive lower bound on bounded edge lengths. -/
instance instFactHasPosInfEdgeLen (Γ : TropicalCurve V BEdge Ray) :
    Fact Γ.graph.HasPosInfEdgeLen := by
  have := Γ.finiteBEdge
  exact ⟨Γ.graph.hasPosInfEdgeLen_of_finite⟩

/-- Points of the compactified tropical curve, obtained from the finite metric graph
`Γ.graph.Point` by adjoining one point at infinity `infty r` for each ray `r : Ray`. -/
inductive ExtPoint (Γ : TropicalCurve V BEdge Ray) : Type _
  | finite (x : Γ.graph.Point)
  | infty (r : Ray)

/-- The set of points at infinity `Γ_∞` of a tropical curve. -/
def inftySet (Γ : TropicalCurve V BEdge Ray) : Set Γ.ExtPoint :=
  Set.range ExtPoint.infty

lemma inftySet_def (Γ : TropicalCurve V BEdge Ray) :
    Γ.inftySet = Set.range ExtPoint.infty := by rfl

@[simp]
lemma mem_inftySet_iff (Γ : TropicalCurve V BEdge Ray) {p : Γ.ExtPoint} :
    p ∈ Γ.inftySet ↔ ∃ r : Ray, ExtPoint.infty r = p := by rfl

/-- The set of finite points `Γ \ Γ_∞` of a tropical curve. -/
def finiteSet (Γ : TropicalCurve V BEdge Ray) : Set Γ.ExtPoint :=
  Set.range ExtPoint.finite

lemma finiteSet_def (Γ : TropicalCurve V BEdge Ray) :
    Γ.finiteSet = Set.range ExtPoint.finite := by rfl

@[simp]
lemma mem_finiteSet_iff (Γ : TropicalCurve V BEdge Ray) {p : Γ.ExtPoint} :
    p ∈ Γ.finiteSet ↔ ∃ x : Γ.graph.Point, ExtPoint.finite x = p := by rfl

lemma disjoint_finiteSet_inftySet (Γ : TropicalCurve V BEdge Ray) :
    Disjoint Γ.finiteSet Γ.inftySet := by
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨r, h⟩
  cases h

lemma finiteSet_union_inftySet (Γ : TropicalCurve V BEdge Ray) :
    Γ.finiteSet ∪ Γ.inftySet = Set.univ := by
  ext p
  cases p with
  | finite x => exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨x, rfl⟩⟩
  | infty r => exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ⟨r, rfl⟩⟩

/-- Canonical end-compactification topology on `Γ.ExtPoint`: a set `U` is open iff its finite
part is open in `Γ.graph.Point` and each point at infinity `infty r ∈ U` contains a tail
`{finite (rayMap r t) | t > R}` for some `R > 0`. -/
instance instTopologicalSpaceExtPoint (Γ : TropicalCurve V BEdge Ray) :
    TopologicalSpace Γ.ExtPoint where
  IsOpen U :=
    IsOpen (ExtPoint.finite ⁻¹' U) ∧
      ∀ r : Ray, ExtPoint.infty r ∈ U →
        ∃ R : ℝ, 0 < R ∧ ∀ t > R, ExtPoint.finite (Γ.graph.rayMap r t) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨hs.1.inter ht.1, fun r hr ↦ ?_⟩
    obtain ⟨R₁, hR₁, h₁⟩ := hs.2 r hr.1
    obtain ⟨R₂, hR₂, h₂⟩ := ht.2 r hr.2
    exact ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), fun u hu ↦
      ⟨h₁ u (lt_of_le_of_lt (le_max_left _ _) hu),
        h₂ u (lt_of_le_of_lt (le_max_right _ _) hu)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hUS, hrU⟩ := Set.mem_sUnion.mp hr
      obtain ⟨R, hR, htail⟩ := (hS U hUS).2 r hrU
      exact ⟨R, hR, fun t ht ↦ Set.mem_sUnion.mpr ⟨U, hUS, htail t ht⟩⟩

/-- Characterization of open sets in the end-compactification `Γ.ExtPoint`. -/
theorem isOpen_extPoint_iff (Γ : TropicalCurve V BEdge Ray) (U : Set Γ.ExtPoint) :
    IsOpen U ↔
      IsOpen (ExtPoint.finite ⁻¹' U) ∧
        ∀ r : Ray, ExtPoint.infty r ∈ U →
          ∃ R : ℝ, 0 < R ∧ ∀ t > R, ExtPoint.finite (Γ.graph.rayMap r t) ∈ U := by rfl

private lemma extPoint_finite_injective (Γ : TropicalCurve V BEdge Ray) :
    Function.Injective (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) := fun _ _ h ↦ by
  cases h; rfl

theorem continuous_extPoint_finite (Γ : TropicalCurve V BEdge Ray) :
    Continuous (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) :=
  continuous_def.mpr fun U hU ↦ (Γ.isOpen_extPoint_iff U).mp hU |>.1

theorem isOpenMap_extPoint_finite (Γ : TropicalCurve V BEdge Ray) :
    IsOpenMap (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) := fun U hU ↦ by
  rw [Γ.isOpen_extPoint_iff]
  refine ⟨by rwa [Set.preimage_image_eq U Γ.extPoint_finite_injective], fun r hr ↦ ?_⟩
  rcases hr with ⟨_, _, h⟩
  cases h

theorem isOpenEmbedding_extPoint_finite (Γ : TropicalCurve V BEdge Ray) :
    Topology.IsOpenEmbedding (ExtPoint.finite : Γ.graph.Point → Γ.ExtPoint) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    Γ.continuous_extPoint_finite Γ.extPoint_finite_injective Γ.isOpenMap_extPoint_finite

/-- Along any ray `r`, `finite (rayMap r t)` converges to `infty r` as `t → +∞`. -/
theorem tendsto_rayMap_atTop_infty (Γ : TropicalCurve V BEdge Ray) (r : Ray) :
    Tendsto (fun t : ℝ ↦ ExtPoint.finite (Γ.graph.rayMap r t)) atTop (𝓝 (ExtPoint.infty r)) := by
  rw [tendsto_nhds]
  intro U hU hrU
  obtain ⟨R, _, htail⟩ := (Γ.isOpen_extPoint_iff U).mp hU |>.2 r hrU
  exact Filter.eventually_atTop.mpr ⟨R + 1, fun t ht ↦ htail t (by linarith)⟩

/-- The finite locus `Γ.finiteSet` is dense in `Γ.ExtPoint`. -/
theorem dense_finiteSet (Γ : TropicalCurve V BEdge Ray) : Dense Γ.finiteSet := by
  intro p
  rw [mem_closure_iff]
  intro U hU hpU
  cases p with
  | finite x => exact ⟨ExtPoint.finite x, hpU, ⟨x, rfl⟩⟩
  | infty r =>
    obtain ⟨R, _, htail⟩ := (Γ.isOpen_extPoint_iff U).mp hU |>.2 r hpU
    exact ⟨ExtPoint.finite (Γ.graph.rayMap r (R + 1)), htail (R + 1) (by linarith), ⟨_, rfl⟩⟩

private def rayTailSet (Γ : TropicalCurve V BEdge Ray) (r : Ray) (R : ℝ) : Set Γ.ExtPoint :=
  {ExtPoint.infty r} ∪ {p | ∃ t : ℝ, R < t ∧ p = ExtPoint.finite (Γ.graph.rayMap r t)}

private lemma isOpen_rayTailSet (Γ : TropicalCurve V BEdge Ray) (r : Ray) {R : ℝ} (hR : 0 < R) :
    IsOpen (Γ.rayTailSet r R) := by
  rw [Γ.isOpen_extPoint_iff]
  refine ⟨?_, fun r' hr' ↦ ?_⟩
  · rw [Metric.isOpen_iff]
    intro x hx
    rcases hx with hinf | ⟨t, ht, hxeq⟩
    · cases hinf
    · cases hxeq
      have ht0 : 0 < t := lt_trans hR ht
      refine ⟨t - R, sub_pos.mpr ht, fun y hy ↦ Or.inr ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      by_cases hyr : y ∈ Γ.graph.openRaySet r
      · obtain ⟨s, rfl⟩ := (Γ.graph.mem_openRaySet_iff r).mp hyr
        rw [← Γ.graph.rayMap_coe_Ioi r s,
          Γ.graph.dist_rayMap_eq_abs_sub r ht0.le s.property.le] at hy
        exact ⟨s.val, by linarith [(abs_lt.mp hy).1],
          congrArg ExtPoint.finite (Γ.graph.rayMap_coe_Ioi r s).symm⟩
      · have hle := Γ.graph.le_dist_ray_of_notMem_openRaySet r ⟨t, ht0⟩ hyr
        rw [← Γ.graph.rayMap_of_pos r ht0] at hle
        linarith
  · rcases hr' with hEq | ⟨_, _, h⟩
    · cases hEq
      exact ⟨R, hR, fun t ht ↦ Or.inr ⟨t, ht, rfl⟩⟩
    · cases h

private lemma disjoint_ball_rayTailSet (Γ : TropicalCurve V BEdge Ray) (x : Γ.graph.Point)
    (r : Ray) :
    Disjoint (ExtPoint.finite '' Metric.ball x 1)
      (Γ.rayTailSet r (dist x (.vertex (Γ.graph.rayOrigin r)) + 2)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ (hinf | ⟨t, ht, hyeq⟩)
  · cases hinf
  · cases hyeq
    have hR : 0 < dist x (.vertex (Γ.graph.rayOrigin r)) + 2 := by
      linarith [dist_nonneg (x := x) (y := .vertex (Γ.graph.rayOrigin r))]
    have ht0 : 0 ≤ t := (lt_trans hR ht).le
    have htri := dist_triangle (Γ.graph.rayMap r t) x (.vertex (Γ.graph.rayOrigin r))
    have hray : dist (Γ.graph.rayMap r t) (.vertex (Γ.graph.rayOrigin r)) = t := by
      rw [← Γ.graph.rayMap_zero r, Γ.graph.dist_rayMap_eq_abs_sub r ht0 le_rfl]
      simpa using abs_of_nonneg ht0
    rw [Metric.mem_ball] at hy
    linarith

/-- The end-compactification `Γ.ExtPoint` is Hausdorff (`T2Space`). -/
instance t2Space_extPoint (Γ : TropicalCurve V BEdge Ray) : T2Space Γ.ExtPoint where
  t2 p q hpq := by
    cases p with
    | finite x =>
      cases q with
      | finite y =>
        have hxy : x ≠ y := fun h ↦ hpq (congrArg ExtPoint.finite h)
        obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
        exact ⟨ExtPoint.finite '' U, ExtPoint.finite '' V,
          Γ.isOpenMap_extPoint_finite U hU, Γ.isOpenMap_extPoint_finite V hV,
          ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩,
          Set.disjoint_image_of_injective Γ.extPoint_finite_injective hdisj⟩
      | infty r =>
        have hR : 0 < dist x (.vertex (Γ.graph.rayOrigin r)) + 2 := by
          linarith [dist_nonneg (x := x) (y := .vertex (Γ.graph.rayOrigin r))]
        exact ⟨ExtPoint.finite '' Metric.ball x 1,
          Γ.rayTailSet r (dist x (.vertex (Γ.graph.rayOrigin r)) + 2),
          Γ.isOpenMap_extPoint_finite _ Metric.isOpen_ball, Γ.isOpen_rayTailSet r hR,
          ⟨x, Metric.mem_ball_self zero_lt_one, rfl⟩, Or.inl rfl,
          Γ.disjoint_ball_rayTailSet x r⟩
    | infty r =>
      cases q with
      | finite y =>
        have hR : 0 < dist y (.vertex (Γ.graph.rayOrigin r)) + 2 := by
          linarith [dist_nonneg (x := y) (y := .vertex (Γ.graph.rayOrigin r))]
        exact ⟨Γ.rayTailSet r (dist y (.vertex (Γ.graph.rayOrigin r)) + 2),
          ExtPoint.finite '' Metric.ball y 1,
          Γ.isOpen_rayTailSet r hR, Γ.isOpenMap_extPoint_finite _ Metric.isOpen_ball,
          Or.inl rfl, ⟨y, Metric.mem_ball_self zero_lt_one, rfl⟩,
          (Γ.disjoint_ball_rayTailSet y r).symm⟩
      | infty r' =>
        have hne : r ≠ r' := fun h ↦ hpq (congrArg ExtPoint.infty h)
        refine ⟨Γ.rayTailSet r 1, Γ.rayTailSet r' 1,
          Γ.isOpen_rayTailSet r zero_lt_one, Γ.isOpen_rayTailSet r' zero_lt_one,
          Or.inl rfl, Or.inl rfl, ?_⟩
        rw [Set.disjoint_left]
        rintro _ (h1 | ⟨t, ht, rfl⟩) (h2 | ⟨s, hs, hEq⟩)
        · cases h1; exact hne (by cases h2; rfl)
        · cases h1; cases hEq
        · cases h2
        · have hEq' := Γ.extPoint_finite_injective hEq
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          have hs0 : 0 < s := lt_trans zero_lt_one hs
          rw [Γ.graph.rayMap_of_pos r ht0, Γ.graph.rayMap_of_pos r' hs0] at hEq'
          cases hEq'
          exact hne rfl

/-- The end-compactification `Γ.ExtPoint` is compact. -/
instance compactSpace_extPoint (Γ : TropicalCurve V BEdge Ray) : CompactSpace Γ.ExtPoint := by
  have := Γ.finiteV
  have := Γ.finiteBEdge
  have := Γ.finiteRay
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hinf : ∀ r : Ray, ∃ i : ι, ∃ R : ℝ, 0 < R ∧ ExtPoint.infty r ∈ U i ∧
      ∀ t > R, ExtPoint.finite (Γ.graph.rayMap r t) ∈ U i := fun r ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (ExtPoint.infty r)))
    obtain ⟨R, hR, htail⟩ := (Γ.isOpen_extPoint_iff (U i)).mp (hU i) |>.2 r hi
    exact ⟨i, R, hR, hi, htail⟩
  choose iRay RRay hRpos hiRay htail using hinf
  let K : Set Γ.graph.Point :=
    Γ.graph.vertexSet ∪ Γ.graph.compactCore ∪
      ⋃ r : Ray, Γ.graph.rayMap r '' Set.Icc 0 (RRay r)
  have hK : IsCompact K :=
    ((Set.finite_range MetricGraph.Point.vertex).isCompact.union
      Γ.graph.isCompact_compactCore).union
      (isCompact_iUnion fun r ↦ isCompact_Icc.image (Γ.graph.continuous_rayMap r))
  obtain ⟨t, ht⟩ := (hK.image Γ.continuous_extPoint_finite).elim_finite_subcover U hU
    fun p _ ↦ hcov (Set.mem_univ p)
  classical
  let s : Finset ι := t ∪ (Set.finite_range iRay).toFinset
  refine ⟨s, fun p _ ↦ ?_⟩
  cases p with
  | infty r =>
    exact Set.mem_iUnion₂.mpr ⟨iRay r, Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr ⟨r, rfl⟩), hiRay r⟩
  | finite x =>
    cases x with
    | vertex v =>
      obtain ⟨i, hit, hi⟩ := Set.mem_iUnion₂.mp (ht ⟨.vertex v, Or.inl (Or.inl ⟨v, rfl⟩), rfl⟩)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hit, hi⟩
    | edge e u =>
      have hxK : ExtPoint.finite (.edge e u) ∈ ExtPoint.finite '' K :=
        ⟨.edge e u, Or.inl (Or.inr ((Γ.graph.mem_compactCore_iff).mpr
          ⟨e, Γ.graph.openEdgeSet_subset_closedEdgeSet e ⟨u, rfl⟩⟩)), rfl⟩
      obtain ⟨i, hit, hi⟩ := Set.mem_iUnion₂.mp (ht hxK)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hit, hi⟩
    | ray r u =>
      by_cases hu : u.val ≤ RRay r
      · have hxK : ExtPoint.finite (.ray r u) ∈ ExtPoint.finite '' K :=
          ⟨.ray r u, Or.inr (Set.mem_iUnion.mpr ⟨r, u.val, ⟨u.property.le, hu⟩,
            Γ.graph.rayMap_coe_Ioi r u⟩), rfl⟩
        obtain ⟨i, hit, hi⟩ := Set.mem_iUnion₂.mp (ht hxK)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hit, hi⟩
      · refine Set.mem_iUnion₂.mpr ⟨iRay r, Finset.mem_union_right _
          ((Set.Finite.mem_toFinset _).mpr ⟨r, rfl⟩), ?_⟩
        rw [← Γ.graph.rayMap_coe_Ioi r u]
        exact htail r u.val (lt_of_not_ge hu)

private lemma joined_of_segWalk (Γ : TropicalCurve V BEdge Ray) :
    ∀ {x y : Γ.graph.Point}, Γ.graph.SegWalk x y → Joined x y
  | _, _, .nil x => Joined.refl x
  | _, _, .edgeSeg e s t _ _ p => by
    have h1 : Joined (Γ.graph.edgeMap e s) (Γ.graph.edgeMap e t) :=
      ⟨{ toFun := fun u ↦ Γ.graph.edgeMap e ((1 - (u : ℝ)) * s + (u : ℝ) * t)
         continuous_toFun := (Γ.graph.continuous_edgeMap e).comp (by fun_prop)
         source' := by simp
         target' := by simp }⟩
    exact h1.trans (Γ.joined_of_segWalk p)
  | _, _, .raySeg r s t _ _ p => by
    have h1 : Joined (Γ.graph.rayMap r s) (Γ.graph.rayMap r t) :=
      ⟨{ toFun := fun u ↦ Γ.graph.rayMap r ((1 - (u : ℝ)) * s + (u : ℝ) * t)
         continuous_toFun := (Γ.graph.continuous_rayMap r).comp (by fun_prop)
         source' := by simp
         target' := by simp }⟩
    exact h1.trans (Γ.joined_of_segWalk p)

/-- The end-compactification `Γ.ExtPoint` is connected. -/
instance connectedSpace_extPoint (Γ : TropicalCurve V BEdge Ray) : ConnectedSpace Γ.ExtPoint := by
  have : PathConnectedSpace Γ.graph.Point :=
    ⟨inferInstance, fun x y ↦ let ⟨p⟩ := Γ.graph.exists_segWalk Γ.isConnected.isPreconnected x y
      Γ.joined_of_segWalk p⟩
  have hpre : IsPreconnected (Set.univ : Set Γ.ExtPoint) := by
    rw [← Γ.dense_finiteSet.closure_eq, finiteSet_def, ← Set.image_univ]
    exact (isPreconnected_univ.image _ Γ.continuous_extPoint_finite.continuousOn).closure
  exact { isPreconnected_univ := hpre
          toNonempty := ⟨ExtPoint.finite (Classical.arbitrary Γ.graph.Point)⟩ }

end TropicalCurve

/-! ### 2. Piecewise Integral-Affine Closure and Rational Functions -/

/-- Constant functions on a metric graph are piecewise integral-affine. -/
theorem isPiecewiseIntegralAffine_const {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (c : ℝ) :
    G.IsPiecewiseIntegralAffine (fun _ ↦ c) :=
  ⟨MetricGraph.isPiecewiseAffine_const G c,
    fun e t ht ↦ ⟨0, by simp [MetricGraph.rightSlopeOnIcc_const c ht.1 ht.2]⟩,
    fun r t ht ↦ ⟨0, by simp [MetricGraph.rightSlopeOnIci_const c ht]⟩⟩

private lemma rightSlopeOnIcc_max_of_lt {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : MetricGraph.IsPiecewiseAffineOnIcc a b f)
    (hg : MetricGraph.IsPiecewiseAffineOnIcc a b g)
    (ha : a ≤ t) (hb : t < b) (hlt : f t < g t) :
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ max (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b g t := by
  obtain ⟨ε₁, hε₁, hf_aff⟩ := hf.exists_right_affine ha hb
  obtain ⟨ε₂, hε₂, hg_aff⟩ := hg.exists_right_affine ha hb
  set mf := MetricGraph.rightSlopeOnIcc a b f t
  set mg := MetricGraph.rightSlopeOnIcc a b g t
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set δ := min ε ((g t - f t) / (|mf - mg| + 1))
  have hδ : 0 < δ := lt_min hε (div_pos (sub_pos.mpr hlt) (by positivity))
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_q : δ ≤ (g t - f t) / (|mf - mg| + 1) := min_le_right _ _
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := min_le_right _ _
  refine MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hδ fun s hs ↦ ?_
  have hfs := hf_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
  have hgs := hg_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
  have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
  have hst_le : s - t ≤ (g t - f t) / (|mf - mg| + 1) := by
    have := hs.2.trans (min_le_right b (t + δ)); linarith
  have h1 : (mf - mg) * (s - t) ≤ (|mf - mg| + 1) * (s - t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (mf - mg)]) hst
  have hpos : (0 : ℝ) < |mf - mg| + 1 := by positivity
  have h2 : (|mf - mg| + 1) * (s - t) ≤ g t - f t := (le_div_iff₀' hpos).mp hst_le
  have hfg : f s ≤ g s := by linarith
  rw [max_eq_right hfg, max_eq_right hlt.le, hgs]

/-- The right-hand slope of `max f g` at `t` equals the right-hand slope of `f` or of `g`. -/
theorem rightSlopeOnIcc_max_mem {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : MetricGraph.IsPiecewiseAffineOnIcc a b f)
    (hg : MetricGraph.IsPiecewiseAffineOnIcc a b g) (ha : a ≤ t) (hb : t < b) :
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ max (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b f t ∨
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ max (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b g t := by
  rcases lt_trichotomy (f t) (g t) with hlt | heq | hgt
  · exact Or.inr (rightSlopeOnIcc_max_of_lt hf hg ha hb hlt)
  · obtain ⟨ε₁, hε₁, hf_aff⟩ := hf.exists_right_affine ha hb
    obtain ⟨ε₂, hε₂, hg_aff⟩ := hg.exists_right_affine ha hb
    set mf := MetricGraph.rightSlopeOnIcc a b f t
    set mg := MetricGraph.rightSlopeOnIcc a b g t
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hε_le1 : ε ≤ ε₁ := min_le_left _ _
    have hε_le2 : ε ≤ ε₂ := min_le_right _ _
    rcases le_total mf mg with hmg | hmf
    · right
      refine MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ ?_
      have hfs := hf_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
      have hgs := hg_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
      have hfg : f s ≤ g s := by nlinarith [sub_nonneg.mpr hs.1]
      rw [max_eq_right hfg, max_eq_right heq.le, hgs]
    · left
      refine MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ ?_
      have hfs := hf_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
      have hgs := hg_aff s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith))⟩
      have hgf : g s ≤ f s := by nlinarith [sub_nonneg.mpr hs.1]
      rw [max_eq_left hgf, max_eq_left heq.ge, hfs]
  · left
    have hcomm : (fun s ↦ max (f s) (g s)) = fun s ↦ max (g s) (f s) :=
      funext fun s ↦ max_comm (f s) (g s)
    rw [hcomm]
    exact rightSlopeOnIcc_max_of_lt hg hf ha hb hgt

/-- Pointwise maximum of two piecewise integral-affine functions is piecewise integral-affine. -/
theorem isPiecewiseIntegralAffine_max {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseIntegralAffine F)
    (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ max (F x) (H x)) := by
  refine ⟨hF.1.max hH.1, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · rcases rightSlopeOnIcc_max_mem (hF.1.1 e) (hH.1.1 e) ht.1 ht.2 with h | h <;> rw [h]
    · exact hF.2.1 e t ht
    · exact hH.2.1 e t ht
  · rw [MetricGraph.rightSlopeOnIci_def]
    have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
    rcases rightSlopeOnIcc_max_mem ((hF.1.2 r).toIcc _) ((hH.1.2 r).toIcc _) ht hlt with h | h
    · rw [h, ← MetricGraph.rightSlopeOnIci_def]
      exact hF.2.2 r t ht
    · rw [h, ← MetricGraph.rightSlopeOnIci_def]
      exact hH.2.2 r t ht

private lemma min_eq_neg_max_neg_real (a b : ℝ) : min a b = -max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

/-- Pointwise minimum of two piecewise integral-affine functions is piecewise integral-affine. -/
theorem isPiecewiseIntegralAffine_min {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseIntegralAffine F)
    (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ min (F x) (H x)) := by
  have heq : (fun x ↦ min (F x) (H x)) = fun x ↦ -max (-F x) (-H x) :=
    funext fun x ↦ min_eq_neg_max_neg_real (F x) (H x)
  rw [heq]
  exact (isPiecewiseIntegralAffine_max hF.neg hH.neg).neg

namespace TropicalCurve

variable {V BEdge Ray : Type*}

/-- A rational function on a tropical curve `Γ` is either the constant `-∞` function (`bot`)
or a finite-valued piecewise integral-affine function on `Γ.graph.Point`. -/
inductive RatFunc (Γ : TropicalCurve V BEdge Ray) : Type _
  | bot
  | finite (val : Γ.graph.Point → ℝ) (hPIA : Γ.graph.IsPiecewiseIntegralAffine val)

namespace RatFunc

/-- Constant finite rational function with value `c : ℝ`. -/
def const (Γ : TropicalCurve V BEdge Ray) (c : ℝ) : Γ.RatFunc :=
  .finite (fun _ ↦ c) (isPiecewiseIntegralAffine_const Γ.graph c)

lemma const_def (Γ : TropicalCurve V BEdge Ray) (c : ℝ) :
    const Γ c = .finite (fun _ ↦ c) (isPiecewiseIntegralAffine_const Γ.graph c) := by rfl

/-- Asymptotic limit in `EReal` of an eventually affine function `g : ℝ → ℝ` as `t → +∞`. -/
noncomputable def rayLimit (g : ℝ → ℝ) : EReal := by
  classical
  exact
    let m := MetricGraph.terminalSlope g
    if 0 < m then ⊤
    else if m < 0 then ⊥
    else if h : ∃ c : ℝ, ∃ R : ℝ, ∀ t ≥ R, g t = c then ((Classical.choose h : ℝ) : EReal)
    else 0

lemma rayLimit_def (g : ℝ → ℝ) :
    rayLimit g =
      (by
        classical
        exact
          let m := MetricGraph.terminalSlope g
          if 0 < m then ⊤
          else if m < 0 then ⊥
          else if h : ∃ c : ℝ, ∃ R : ℝ, ∀ t ≥ R, g t = c then ((Classical.choose h : ℝ) : EReal)
          else 0) := by rfl

/-- Any piecewise affine function on `[0, +∞)` converges in `EReal` to `rayLimit g` at `+∞`. -/
theorem tendsto_rayLimit {g : ℝ → ℝ} (hg : MetricGraph.IsPiecewiseAffineOnIci g) :
    Tendsto (fun t : ℝ ↦ (g t : EReal)) atTop (𝓝 (rayLimit g)) := by
  classical
  obtain ⟨R, _, _, m, c, hmc⟩ := (MetricGraph.isPiecewiseAffineOnIci_iff g).mp hg
  have hm : MetricGraph.terminalSlope g = m :=
    MetricGraph.terminalSlope_eq_of_eventually_affine hmc
  have hEv : (fun t ↦ (g t : EReal)) =ᶠ[atTop] (fun t ↦ ((m * t + c : ℝ) : EReal)) :=
    Filter.eventually_atTop.mpr ⟨R, fun t ht ↦ congrArg ((↑) : ℝ → EReal) (hmc t ht)⟩
  rw [tendsto_congr' hEv]
  rcases lt_trichotomy 0 m with hmpos | hmzero | hmneg
  · have hlim : rayLimit g = ⊤ := by simp [rayLimit_def, hm, hmpos]
    rw [hlim, EReal.tendsto_coe_nhds_top_iff]
    exact (tendsto_id.const_mul_atTop hmpos).atTop_add tendsto_const_nhds
  · have hmc0 : ∀ t ≥ R, g t = c := fun t ht ↦ by simpa [← hmzero] using hmc t ht
    have hex : ∃ c' : ℝ, ∃ R' : ℝ, ∀ t ≥ R', g t = c' := ⟨c, R, hmc0⟩
    have hc_eq : Classical.choose hex = c := by
      obtain ⟨R', hR'⟩ := Classical.choose_spec hex
      have h1 := hR' (max R R') (le_max_right R R')
      have h2 := hmc0 (max R R') (le_max_left R R')
      linarith
    have hlim : rayLimit g = (c : EReal) := by
      simp [rayLimit_def, hm, ← hmzero, hex, hc_eq]
    rw [hlim]
    simp [← hmzero]
  · have hlim : rayLimit g = ⊥ := by
      have hnot : ¬ (0 < m) := not_lt.mpr hmneg.le
      simp [rayLimit_def, hm, hnot, hmneg]
    rw [hlim, EReal.tendsto_coe_nhds_bot_iff]
    exact (tendsto_id.const_mul_atTop_of_neg hmneg).atBot_add tendsto_const_nhds

/-- Canonical continuous extension of a rational function to `Γ.ExtPoint → EReal`. -/
noncomputable def evalExt {Γ : TropicalCurve V BEdge Ray} (f : Γ.RatFunc) : Γ.ExtPoint → EReal
  | .finite x =>
    match f with
    | .bot => ⊥
    | .finite val _ => (val x : EReal)
  | .infty r =>
    match f with
    | .bot => ⊥
    | .finite val _ => rayLimit (fun t ↦ val (Γ.graph.rayMap r t))

lemma evalExt_def {Γ : TropicalCurve V BEdge Ray} (f : Γ.RatFunc) (p : Γ.ExtPoint) :
    f.evalExt p = match p with
      | .finite x => match f with
        | .bot => ⊥
        | .finite val _ => (val x : EReal)
      | .infty r => match f with
        | .bot => ⊥
        | .finite val _ => rayLimit (fun t ↦ val (Γ.graph.rayMap r t)) := by
  cases p <;> rfl

@[simp]
lemma evalExt_bot {Γ : TropicalCurve V BEdge Ray} (p : Γ.ExtPoint) :
    (RatFunc.bot (Γ := Γ)).evalExt p = ⊥ := by
  cases p <;> rfl

@[simp]
lemma evalExt_finite_point {Γ : TropicalCurve V BEdge Ray} (val : Γ.graph.Point → ℝ)
    (hPIA : Γ.graph.IsPiecewiseIntegralAffine val) (x : Γ.graph.Point) :
    (RatFunc.finite val hPIA).evalExt (.finite x) = (val x : EReal) := by rfl

@[simp]
lemma evalExt_const {Γ : TropicalCurve V BEdge Ray} (c : ℝ) (p : Γ.ExtPoint) :
    (RatFunc.const Γ c).evalExt p = (c : EReal) := by
  cases p with
  | finite x => rfl
  | infty r =>
    have h1 : Tendsto (fun _ : ℝ ↦ (c : EReal)) atTop (𝓝 (rayLimit (fun _ ↦ c))) :=
      tendsto_rayLimit (MetricGraph.isPiecewiseAffineOnIci_const c)
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- Every rational function extends continuously to `Γ.ExtPoint → EReal`. -/
theorem continuous_evalExt {Γ : TropicalCurve V BEdge Ray} (f : Γ.RatFunc) :
    Continuous f.evalExt := by
  have := Γ.finiteBEdge
  have := Γ.finiteRay
  cases f with
  | bot =>
    have : (RatFunc.bot (Γ := Γ)).evalExt = fun _ ↦ ⊥ := funext fun p ↦ evalExt_bot p
    rw [this]; exact continuous_const
  | finite val hPIA =>
    rw [continuous_def]
    intro U hU
    rw [Γ.isOpen_extPoint_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · have hpre : ExtPoint.finite ⁻¹' ((RatFunc.finite val hPIA).evalExt ⁻¹' U) =
          (fun x ↦ (val x : EReal)) ⁻¹' U := rfl
      rw [hpre]
      exact (continuous_coe_real_ereal.comp hPIA.isPiecewiseAffine.continuous).isOpen_preimage U hU
    · have htend := tendsto_rayLimit (hPIA.isPiecewiseAffine.2 r)
      have hev := (tendsto_nhds.mp htend) U hU hr
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
      exact ⟨max 1 R₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀),
        fun t ht ↦ hR₀ t (le_of_lt (lt_of_le_of_lt (le_max_right 1 R₀) ht))⟩

/-- `evalExt` is injective on `Γ.RatFunc`. -/
theorem evalExt_injective {Γ : TropicalCurve V BEdge Ray} :
    Function.Injective (RatFunc.evalExt (Γ := Γ)) := by
  intro f g hfg
  cases f with
  | bot =>
    cases g with
    | bot => rfl
    | finite val hPIA =>
      obtain ⟨x⟩ : Nonempty Γ.graph.Point := inferInstance
      have h := congrFun hfg (.finite x)
      simp at h
  | finite val₁ h₁ =>
    cases g with
    | bot =>
      obtain ⟨x⟩ : Nonempty Γ.graph.Point := inferInstance
      have h := congrFun hfg (.finite x)
      simp at h
    | finite val₂ h₂ =>
      have hval : val₁ = val₂ := funext fun x ↦ by
        have h := congrFun hfg (.finite x)
        simpa using h
      subst hval
      rfl

/-- Characterization of the image of `RatFunc.evalExt` among maps `Γ.ExtPoint → EReal`. -/
theorem mem_range_evalExt_iff {Γ : TropicalCurve V BEdge Ray} (F : Γ.ExtPoint → EReal) :
    F ∈ Set.range (RatFunc.evalExt (Γ := Γ)) ↔
      Continuous F ∧
        ((∀ p, F p = ⊥) ∨
          ∃ val : Γ.graph.Point → ℝ,
            (∀ x, F (.finite x) = (val x : EReal)) ∧ Γ.graph.IsPiecewiseIntegralAffine val) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f.continuous_evalExt, ?_⟩
    cases f with
    | bot => exact Or.inl fun p ↦ evalExt_bot p
    | finite val hPIA => exact Or.inr ⟨val, fun _ ↦ rfl, hPIA⟩
  · rintro ⟨hF, hbot | ⟨val, hval, hPIA⟩⟩
    · exact ⟨.bot, funext fun p ↦ by rw [evalExt_bot, hbot p]⟩
    · refine ⟨.finite val hPIA, ?_⟩
      exact Continuous.ext_on Γ.dense_finiteSet (continuous_evalExt _) hF
        (by rintro _ ⟨x, rfl⟩; simp [hval x])

private lemma finite_eq {Γ : TropicalCurve V BEdge Ray} {v₁ v₂ : Γ.graph.Point → ℝ}
    {h₁ : Γ.graph.IsPiecewiseIntegralAffine v₁} {h₂ : Γ.graph.IsPiecewiseIntegralAffine v₂}
    (h : ∀ x, v₁ x = v₂ x) :
    RatFunc.finite v₁ h₁ = RatFunc.finite v₂ h₂ := by
  have hv : v₁ = v₂ := funext h
  subst hv; rfl

/-- Semifield structure on `Γ.RatFunc` under pointwise tropical max-addition and real addition. -/
noncomputable instance instSemifield {Γ : TropicalCurve V BEdge Ray} : Semifield Γ.RatFunc where
  zero := .bot
  one := const Γ 0
  add f g := match f, g with
    | .bot, g => g
    | f, .bot => f
    | .finite v₁ h₁, .finite v₂ h₂ =>
      .finite (fun x ↦ max (v₁ x) (v₂ x)) (isPiecewiseIntegralAffine_max h₁ h₂)
  mul f g := match f, g with
    | .bot, _ => .bot
    | _, .bot => .bot
    | .finite v₁ h₁, .finite v₂ h₂ =>
      .finite (fun x ↦ v₁ x + v₂ x) (h₁.add h₂)
  inv f := match f with
    | .bot => .bot
    | .finite v h => .finite (fun x ↦ -v x) h.neg
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact finite_eq fun x ↦ max_assoc _ _ _
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;>
      first | rfl | exact finite_eq fun x ↦ max_comm _ _
  nsmul n f := if n = 0 then .bot else f
  nsmul_zero _ := rfl
  nsmul_succ n f := by
    cases n with
    | zero => cases f <;> rfl
    | succ n => cases f <;> first | rfl | exact finite_eq fun x ↦ (max_self _).symm
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact finite_eq fun x ↦ add_assoc _ _ _
  one_mul a := by
    cases a <;> first | rfl | exact finite_eq fun x ↦ zero_add _
  mul_one a := by
    cases a <;> first | rfl | exact finite_eq fun x ↦ add_zero _
  mul_comm a b := by
    cases a <;> cases b <;>
      first | rfl | exact finite_eq fun x ↦ add_comm _ _
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact finite_eq fun x ↦ add_max _ _ _
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact finite_eq fun x ↦ max_add _ _ _
  inv_zero := rfl
  mul_inv_cancel a ha := by
    cases a with
    | bot => exact absurd rfl ha
    | finite v h => exact finite_eq fun x ↦ add_neg_cancel (v x)
  exists_pair_ne := ⟨.bot, const Γ 0, by simp [const]⟩
  nnqsmul := _

@[simp]
lemma zero_eq_bot {Γ : TropicalCurve V BEdge Ray} : (0 : Γ.RatFunc) = .bot := by rfl

@[simp]
lemma one_eq_const_zero {Γ : TropicalCurve V BEdge Ray} : (1 : Γ.RatFunc) = const Γ 0 := by rfl

@[simp]
lemma finite_add_finite {Γ : TropicalCurve V BEdge Ray} {v₁ v₂ : Γ.graph.Point → ℝ}
    (h₁ : Γ.graph.IsPiecewiseIntegralAffine v₁) (h₂ : Γ.graph.IsPiecewiseIntegralAffine v₂) :
    RatFunc.finite v₁ h₁ + RatFunc.finite v₂ h₂ =
      .finite (fun x ↦ max (v₁ x) (v₂ x)) (isPiecewiseIntegralAffine_max h₁ h₂) := by rfl

@[simp]
lemma finite_mul_finite {Γ : TropicalCurve V BEdge Ray} {v₁ v₂ : Γ.graph.Point → ℝ}
    (h₁ : Γ.graph.IsPiecewiseIntegralAffine v₁) (h₂ : Γ.graph.IsPiecewiseIntegralAffine v₂) :
    RatFunc.finite v₁ h₁ * RatFunc.finite v₂ h₂ =
      .finite (fun x ↦ v₁ x + v₂ x) (h₁.add h₂) := by rfl

@[simp]
lemma inv_finite {Γ : TropicalCurve V BEdge Ray} {v : Γ.graph.Point → ℝ}
    (h : Γ.graph.IsPiecewiseIntegralAffine v) :
    (RatFunc.finite v h)⁻¹ = .finite (fun x ↦ -v x) h.neg := by rfl

/-- Constant-scalar semiring homomorphism `MaxTropical (WithBot ℝ) →+* Γ.RatFunc`. -/
noncomputable def ofScalarHom (Γ : TropicalCurve V BEdge Ray) :
    MaxTropical (WithBot ℝ) →+* Γ.RatFunc where
  toFun a := match MaxTropical.untrop a with
    | ⊥ => .bot
    | (c : ℝ) => const Γ c
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by
    cases ha : MaxTropical.untrop a with
    | bot =>
      have ha0 : a = 0 := MaxTropical.untrop_injective ha
      rw [ha0, zero_mul]
      change .bot = (0 : Γ.RatFunc) * _
      rw [zero_mul, zero_eq_bot]
    | coe x =>
      cases hb : MaxTropical.untrop b with
      | bot =>
        have hb0 : b = 0 := MaxTropical.untrop_injective hb
        rw [hb0, mul_zero]
        change .bot = _ * (0 : Γ.RatFunc)
        rw [mul_zero, zero_eq_bot]
      | coe y =>
        have hmul : MaxTropical.untrop (a * b) = ((x + y : ℝ) : WithBot ℝ) := by
          rw [MaxTropical.untrop_mul, ha, hb, ← WithBot.coe_add]
        simp only [hmul, const_def, finite_mul_finite]
  map_add' a b := by
    cases ha : MaxTropical.untrop a with
    | bot =>
      have ha0 : a = 0 := MaxTropical.untrop_injective ha
      rw [ha0, zero_add]
      change _ = (0 : Γ.RatFunc) + _
      rw [zero_add]
    | coe x =>
      cases hb : MaxTropical.untrop b with
      | bot =>
        have hb0 : b = 0 := MaxTropical.untrop_injective hb
        rw [hb0, add_zero]
        change _ = _ + (0 : Γ.RatFunc)
        rw [add_zero, ha]
      | coe y =>
        have hadd : MaxTropical.untrop (a + b) = ((max x y : ℝ) : WithBot ℝ) := by
          rw [MaxTropical.untrop_add, ha, hb, ← WithBot.coe_max]
        simp only [hadd, const_def, finite_add_finite]

lemma ofScalarHom_apply (Γ : TropicalCurve V BEdge Ray) (a : MaxTropical (WithBot ℝ)) :
    ofScalarHom Γ a = match MaxTropical.untrop a with
      | ⊥ => .bot
      | (c : ℝ) => const Γ c := by rfl

/-- `Γ.RatFunc` is a `MaxTropical (WithBot ℝ)`-algebra via constant rational functions. -/
noncomputable instance instAlgebraMaxTropical {Γ : TropicalCurve V BEdge Ray} :
    Algebra (MaxTropical (WithBot ℝ)) Γ.RatFunc :=
  (ofScalarHom Γ).toAlgebra

/-- Evaluation of rational functions at a finite point `x : Γ.graph.Point` as a
`MaxTropical (WithBot ℝ)`-algebra homomorphism. -/
noncomputable def evalFinite {Γ : TropicalCurve V BEdge Ray} (x : Γ.graph.Point) :
    Γ.RatFunc →ₐ[MaxTropical (WithBot ℝ)] MaxTropical (WithBot ℝ) where
  toFun
    | .bot => 0
    | .finite val _ => MaxTropical.trop (val x : WithBot ℝ)
  map_one' := rfl
  map_zero' := rfl
  map_mul' f g := by
    cases f with
    | bot => rw [← zero_eq_bot, zero_mul]; simp
    | finite v₁ h₁ =>
      cases g with
      | bot => rw [← zero_eq_bot, mul_zero]; simp
      | finite v₂ h₂ =>
        rw [finite_mul_finite]
        change MaxTropical.trop ((v₁ x + v₂ x : ℝ) : WithBot ℝ) =
          MaxTropical.trop (v₁ x : WithBot ℝ) * MaxTropical.trop (v₂ x : WithBot ℝ)
        rw [WithBot.coe_add, MaxTropical.trop_add]
  map_add' f g := by
    cases f with
    | bot => rw [← zero_eq_bot, zero_add]; simp
    | finite v₁ h₁ =>
      cases g with
      | bot => rw [← zero_eq_bot, add_zero]; simp
      | finite v₂ h₂ =>
        rw [finite_add_finite]
        change MaxTropical.trop ((max (v₁ x) (v₂ x) : ℝ) : WithBot ℝ) =
          MaxTropical.trop (v₁ x : WithBot ℝ) + MaxTropical.trop (v₂ x : WithBot ℝ)
        rw [WithBot.coe_max, MaxTropical.trop_max]
  commutes' a := by
    change (match ofScalarHom Γ a with
      | .bot => (0 : MaxTropical (WithBot ℝ))
      | .finite val _ => MaxTropical.trop (val x : WithBot ℝ)) = a
    rw [ofScalarHom_apply]
    cases ha : MaxTropical.untrop a with
    | bot => exact (MaxTropical.untrop_injective ha).symm
    | coe c =>
      dsimp only
      rw [const_def]
      exact MaxTropical.untrop_injective (by simp [ha])

lemma evalFinite_def {Γ : TropicalCurve V BEdge Ray} (x : Γ.graph.Point) (f : Γ.RatFunc) :
    evalFinite x f = match f with
      | .bot => 0
      | .finite val _ => MaxTropical.trop (val x : WithBot ℝ) := by rfl

@[simp]
lemma evalFinite_bot {Γ : TropicalCurve V BEdge Ray} (x : Γ.graph.Point) :
    evalFinite x (RatFunc.bot (Γ := Γ)) = 0 := by rfl

@[simp]
lemma evalFinite_finite {Γ : TropicalCurve V BEdge Ray} (x : Γ.graph.Point)
    (val : Γ.graph.Point → ℝ) (hPIA : Γ.graph.IsPiecewiseIntegralAffine val) :
    evalFinite x (RatFunc.finite val hPIA) = MaxTropical.trop (val x : WithBot ℝ) := by rfl

@[simp]
lemma evalFinite_const {Γ : TropicalCurve V BEdge Ray} (x : Γ.graph.Point) (c : ℝ) :
    evalFinite x (RatFunc.const Γ c) = MaxTropical.trop (c : WithBot ℝ) := by rfl

/-- Two rational functions agreeing at all finite points are equal. -/
theorem ext_finite {Γ : TropicalCurve V BEdge Ray} {f g : Γ.RatFunc}
    (h : ∀ x : Γ.graph.Point, evalFinite x f = evalFinite x g) : f = g := by
  cases f with
  | bot =>
    cases g with
    | bot => rfl
    | finite _ _ =>
      obtain ⟨x⟩ : Nonempty Γ.graph.Point := inferInstance
      have hx' := congrArg MaxTropical.untrop (h x); simp at hx'
  | finite v₁ h₁ =>
    cases g with
    | bot =>
      obtain ⟨x⟩ : Nonempty Γ.graph.Point := inferInstance
      have hx' := congrArg MaxTropical.untrop (h x); simp at hx'
    | finite v₂ h₂ =>
      have hv : v₁ = v₂ := funext fun x ↦ by
        simpa using congrArg MaxTropical.untrop (h x)
      subst hv; rfl

end RatFunc

end TropicalCurve

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- The unit segment `[0, 1]` as a compact tropical curve. -/
def unitSegmentCurve : TropicalCurve Bool PUnit.{1} Empty where
  graph := MetricGraph.segmentGraph 1 zero_lt_one
  finiteV := inferInstance
  finiteBEdge := inferInstance
  finiteRay := inferInstance
  isConnected := MetricGraph.isConnected_segmentGraph 1 zero_lt_one

@[simp]
lemma unitSegmentCurve_graph :
    unitSegmentCurve.graph = MetricGraph.segmentGraph 1 zero_lt_one := by rfl

/-- The extended real line `[-∞, +∞]` as a tropical curve with one vertex and two rays. -/
def realLineCurve : TropicalCurve PUnit.{1} Empty Bool where
  graph := MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim
    (fun e ↦ Empty.elim e) (fun _ ↦ ())
  finiteV := inferInstance
  finiteBEdge := inferInstance
  finiteRay := inferInstance
  isConnected := ⟨⟨()⟩, fun () () ↦ ⟨.nil ()⟩⟩

@[simp]
lemma realLineCurve_graph :
    realLineCurve.graph =
      MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim
        (fun e ↦ Empty.elim e) (fun _ ↦ ()) := by rfl

theorem realLineCurve_inftySet_nontrivial :
    ∃ p q : realLineCurve.ExtPoint,
      p ∈ realLineCurve.inftySet ∧ q ∈ realLineCurve.inftySet ∧ p ≠ q :=
  ⟨.infty false, .infty true, ⟨false, rfl⟩, ⟨true, rfl⟩, by simp⟩

end AlgebraicGeometry.Tropical
