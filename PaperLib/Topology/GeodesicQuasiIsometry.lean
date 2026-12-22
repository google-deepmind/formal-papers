module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# Geodesic Quasi-Isometry Invariance, Unit-Edge Metric Graphs, Hyperbolic Groups, and $\mathbb{H}^2$

Bridges connecting `TauCeti.IsGeodesicSpace`, `Metric.IsRoughlyGeodesic`, Gromov/Rips/thickening
hyperbolicity, unit-edge metric graphs (`SimpleGraph.toUnitMetricGraph`),
`TauCeti.IsWordHyperbolicGroup`, `TauCeti.IsCATZeroGroup`, and the isometry
`UpperHalfPlane ≃ᵢ HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- **§1**: `TauCeti.IsGeodesicSpace.{isRoughlyGeodesicWith_one, toIsRoughlyGeodesic}`.
- **§2**: `Metric.{isGromovHyperbolicWith_iff_isDeltaHyperbolic,
  isGromovHyperbolic_iff_isGromovHyperbolicSpace, isGromovHyperbolic_iff_exists_isRipsHyperbolic,
  isGromovHyperbolic_iff_exists_nonneg_isRipsHyperbolic,
  isGromovHyperbolic_iff_exists_thickening_slim,
  isGromovHyperbolic_iff_exists_image_subset_thickening}`,
  `Metric.{IsQuasiIsometricEmbedding, IsQuasiIsometry, IsQuasiIsometric}.*_of_isGeodesicSpace`.
- **§3**: `SimpleGraph.{toUnitMetricGraph, dist_toUnitMetricGraph_vertex_vertex,
  dist_toUnitMetricGraph_edgeMap_eq_abs_sub, dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet,
  dist_toUnitMetricGraph_vertex_edge, exists_segWalk_length_eq_dist_toUnitMetricGraph,
  instIsGeodesicSpaceToUnitMetricGraph, toUnitMetricGraphVertex, isometry_toUnitMetricGraphVertex,
  isQuasiIsometry_toUnitMetricGraphVertex_half, isQuasiIsometry_toUnitMetricGraphVertex,
  isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph}`.
- **§4**: `Group.IsFiniteSymmGenSet.{connected_mulCayley, dist_mulCayley_eq_cayleyWordDist,
  wordMetricEquivWithWordDist, wordMetricEquivWithGraphDist, isRoughlyGeodesicWith_zero,
  isGromovHyperbolic_iff_of_isFiniteSymmGenSet}`, `MulEquiv.{isWordHyperbolicGroup_iff,
  isCATZeroGroup_iff}`, `TauCeti.{IsWordHyperbolicGroup.isGromovHyperbolic,
  isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet,
  isWordHyperbolicGroup_of_isQuasiIsometricEmbedding,
  not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding,
  isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley,
  isWordHyperbolicGroup_iff_exists_unitMetricGraph_mulCayley}`.
- **§5**: `UpperHalfPlane.{toPoincareBall, dist_toPoincareBall, isoHyperboloidSpace,
  instIsGeodesicSpace, isGromovHyperbolicWith_arcosh, instIsGromovHyperbolic}`,
  `HyperboloidSpace.{isoUpperHalfPlane, instIsGromovHyperbolic}`.
- **§6**: `Metric.{isRoughlyGeodesicWith_one_and_isGromovHyperbolic_real,
  isRoughlyGeodesic_and_not_isGromovHyperbolic_euclideanSpace_fin_two}`,
  `Group.{intProdSymmGenSet, cayleyWordLength_intProdSymmGenSet}`,
  `TauCeti.{not_isWordHyperbolicGroup_multiplicative_int_prod,
  not_isWordHyperbolicGroup_prod_multiplicative_int}`.
-/

@[expose] public section

open Set
open scoped ComplexConjugate Pointwise

/-! ### Section 1: Geodesic Spaces are $1$-Roughly Geodesic -/

open PaperLib.Geometry.Hyperbolic
namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- Every geodesic pseudometric space is $1$-roughly geodesic by slicing a geodesic segment at
uniform steps $i / \max(1, \lceil d(x, y) \rceil)$ (including when $d(x, y) = 0$). -/
theorem IsGeodesicSpace.isRoughlyGeodesicWith_one [IsGeodesicSpace X] :
    Metric.IsRoughlyGeodesicWith 1 X := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  let d : ℝ := dist x y; let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ N := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    by_cases h : ⌈d⌉₊ = 0
    · rw [show N = 1 by simp [N, h]]; push_cast; linarith [dist_nonneg (x := x) (y := y)]
    · rw [show N = ⌈d⌉₊ from max_eq_right (Nat.pos_of_ne_zero h)]
      exact (Nat.ceil_lt_add_one dist_nonneg).le
  refine ⟨N, fun i ↦ γ ((i : ℝ) / N), by simp [hγ.source],
    by dsimp only; rw [div_self hN_pos.ne', hγ.target], fun i j hij hjN ↦ ?_⟩
  have hi : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hij.trans hjN)⟩
  have hj : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
  have hij_nn : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hij_le : (j : ℝ) - i ≤ N := by
    linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hdist : dist (γ ((i : ℝ) / N)) (γ ((j : ℝ) / N)) = ((j : ℝ) - i) / N * d := by
    rw [hγ.dist_eq _ hi _ hj, ← sub_div, abs_div, abs_sub_comm, abs_of_nonneg hij_nn,
      abs_of_pos hN_pos]
  rw [hdist, show (j : ℝ) - i - ((j : ℝ) - i) / N * d = (((j : ℝ) - i) / N) * (N - d) by
      field_simp [hN_pos.ne'],
    abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (sub_nonneg.mpr hd_le_N))]
  nlinarith [(div_le_one hN_pos).mpr hij_le, div_nonneg hij_nn hN_pos.le]

/-- Low-priority instance upgrading every geodesic pseudometric space to `Metric.IsRoughlyGeodesic`.
-/
instance (priority := low) IsGeodesicSpace.toIsRoughlyGeodesic [IsGeodesicSpace X] :
    Metric.IsRoughlyGeodesic X := IsGeodesicSpace.isRoughlyGeodesicWith_one.isRoughlyGeodesic

end TauCeti

/-! ### Section 2: Gromov Hyperbolicity Bridges and Quasi-Isometry Invariance -/

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Exact equivalence between `Metric.IsGromovHyperbolicWith` and `Metric.IsDeltaHyperbolic`. -/
@[grind =] theorem isGromovHyperbolicWith_iff_isDeltaHyperbolic {δ : ℝ} :
    IsGromovHyperbolicWith δ X ↔ IsDeltaHyperbolic X δ := Iff.rfl

variable (X) in
/-- Exact equivalence between `Metric.IsGromovHyperbolic` and `Metric.IsGromovHyperbolicSpace`. -/
@[grind =] theorem isGromovHyperbolic_iff_isGromovHyperbolicSpace :
    IsGromovHyperbolic X ↔ IsGromovHyperbolicSpace X := by
  rw [isGromovHyperbolic_iff, isGromovHyperbolicSpace_iff]; rfl

/-- Convert `Metric.IsGromovHyperbolic X` into `Metric.IsGromovHyperbolicSpace X`. -/
theorem IsGromovHyperbolic.toIsGromovHyperbolicSpace (h : IsGromovHyperbolic X) :
    IsGromovHyperbolicSpace X := (isGromovHyperbolic_iff_isGromovHyperbolicSpace X).mp h

/-- Convert `Metric.IsGromovHyperbolicSpace X` into `Metric.IsGromovHyperbolic X`. -/
theorem IsGromovHyperbolicSpace.toIsGromovHyperbolic (h : IsGromovHyperbolicSpace X) :
    IsGromovHyperbolic X := (isGromovHyperbolic_iff_isGromovHyperbolicSpace X).mpr h

variable (X) in
/-- On a geodesic space, `IsGromovHyperbolic X` holds iff `X` is Rips $\delta$-hyperbolic. -/
theorem isGromovHyperbolic_iff_exists_isRipsHyperbolic [TauCeti.IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, IsRipsHyperbolic X δ :=
  (isGromovHyperbolic_iff_isGromovHyperbolicSpace X).trans
    (isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic X)

variable (X) in
/-- On a geodesic space, `IsGromovHyperbolic X` holds iff `∃ δ ≥ 0, IsRipsHyperbolic X δ`. -/
theorem isGromovHyperbolic_iff_exists_nonneg_isRipsHyperbolic [TauCeti.IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, 0 ≤ δ ∧ IsRipsHyperbolic X δ := by
  rw [isGromovHyperbolic_iff_exists_isRipsHyperbolic]
  exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.nonneg, hδ⟩, fun ⟨δ, _, hδ⟩ ↦ ⟨δ, hδ⟩⟩

variable (X) in
/-- Open-`Metric.thickening` slim-triangle characterization of Gromov hyperbolicity on a geodesic
pseudometric space. -/
theorem isGromovHyperbolic_iff_exists_thickening_slim [TauCeti.IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
          TauCeti.IsGeodesicSegment γxy x y → TauCeti.IsGeodesicSegment γyz y z →
          TauCeti.IsGeodesicSegment γxz x z →
          (∀ t ∈ Icc (0 : ℝ) 1, γxy t ∈ thickening δ (γxz '' Icc 0 1 ∪ γyz '' Icc 0 1)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, γyz t ∈ thickening δ (γxy '' Icc 0 1 ∪ γxz '' Icc 0 1)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, γxz t ∈ thickening δ (γxy '' Icc 0 1 ∪ γyz '' Icc 0 1)) := by
  rw [isGromovHyperbolic_iff_exists_isRipsHyperbolic]
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ + 1, by linarith [hδ.nonneg], fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩,
    fun ⟨δ, hδpos, htri⟩ ↦ ⟨δ, hδpos.le, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩⟩
  · obtain ⟨_, h1, h2, h3⟩ := hδ.2 x y z γxy γyz γxz hxy hyz hxz
    exact ⟨fun t ht ↦ let ⟨q, hq, hd⟩ := h1 t ht; mem_thickening_iff.mpr ⟨q, hq, by linarith⟩,
      fun t ht ↦ let ⟨q, hq, hd⟩ := h2 t ht; mem_thickening_iff.mpr ⟨q, hq, by linarith⟩,
      fun t ht ↦ let ⟨q, hq, hd⟩ := h3 t ht; mem_thickening_iff.mpr ⟨q, hq, by linarith⟩⟩
  · obtain ⟨h1, h2, h3⟩ := htri x y z γxy γyz γxz hxy hyz hxz
    exact ⟨hδpos.le,
      fun t ht ↦ let ⟨q, hq, hd⟩ := mem_thickening_iff.mp (h1 t ht); ⟨q, hq, hd.le⟩,
      fun t ht ↦ let ⟨q, hq, hd⟩ := mem_thickening_iff.mp (h2 t ht); ⟨q, hq, hd.le⟩,
      fun t ht ↦ let ⟨q, hq, hd⟩ := mem_thickening_iff.mp (h3 t ht); ⟨q, hq, hd.le⟩⟩

variable (X) in
/-- Set-inclusion form of `Metric.isGromovHyperbolic_iff_exists_thickening_slim`. -/
theorem isGromovHyperbolic_iff_exists_image_subset_thickening [TauCeti.IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
          TauCeti.IsGeodesicSegment γxy x y → TauCeti.IsGeodesicSegment γyz y z →
          TauCeti.IsGeodesicSegment γxz x z →
          γxy '' Icc 0 1 ⊆ thickening δ (γxz '' Icc 0 1 ∪ γyz '' Icc 0 1) ∧
          γyz '' Icc 0 1 ⊆ thickening δ (γxy '' Icc 0 1 ∪ γxz '' Icc 0 1) ∧
          γxz '' Icc 0 1 ⊆ thickening δ (γxy '' Icc 0 1 ∪ γyz '' Icc 0 1) := by
  simp only [image_subset_iff]; simp only [subset_def, mem_preimage]
  exact isGromovHyperbolic_iff_exists_thickening_slim X

/-- Pullback of Gromov hyperbolicity along a quasi-isometric embedding between geodesic spaces. -/
theorem IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] [IsGromovHyperbolic Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding L C f) : IsGromovHyperbolic X :=
  hf.isGromovHyperbolic_of_isRoughlyGeodesic

/-- Quasi-isometry invariance of Gromov hyperbolicity on geodesic spaces (map form). -/
theorem IsQuasiIsometry.isGromovHyperbolic_iff_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y := hf.isGromovHyperbolic_iff

/-- Quasi-isometry invariance of Gromov hyperbolicity on geodesic spaces (existential form). -/
theorem IsQuasiIsometric.isGromovHyperbolic_iff_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    (h : IsQuasiIsometric X Y) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  h.isGromovHyperbolic_iff

end Metric

/-! ### Section 3: Unit-Edge Metric Realization of a Simple Graph -/

section UnitMetricGraphDefs

variable {V : Type*} (Γ : SimpleGraph V)

/-- Unit-edge metric graph realization of a simple graph $\Gamma$ on `V`, with one bounded edge of
length $1$ per unordered edge in `Γ.edgeSet` (endpoints via `Quot.out`) and no rays. -/
noncomputable def SimpleGraph.toUnitMetricGraph :
    MetricGraph V { p : Sym2 V // p ∈ Γ.edgeSet } Empty where
  src e := (Quot.out e.val).1
  tgt e := (Quot.out e.val).2
  edgeLenPos _ := ⟨1, zero_lt_one⟩
  rayOrigin := Empty.elim

lemma SimpleGraph.toUnitMetricGraph_def :
    Γ.toUnitMetricGraph =
      ⟨fun e ↦ (Quot.out e.val).1, fun e ↦ (Quot.out e.val).2, fun _ ↦ ⟨1, zero_lt_one⟩,
        Empty.elim⟩ := rfl

@[simp, grind =] lemma SimpleGraph.toUnitMetricGraph_edgeLen (e : { p : Sym2 V // p ∈ Γ.edgeSet }) :
    Γ.toUnitMetricGraph.edgeLen e = 1 := rfl

@[simp, grind =] lemma SimpleGraph.toUnitMetricGraph_endpoints
    (e : { p : Sym2 V // p ∈ Γ.edgeSet }) :
    s(Γ.toUnitMetricGraph.src e, Γ.toUnitMetricGraph.tgt e) = e.val := Quot.out_eq e.val

/-- Every bounded edge of `Γ.toUnitMetricGraph` joins adjacent vertices of `Γ`. -/
theorem SimpleGraph.toUnitMetricGraph_adj (e : { p : Sym2 V // p ∈ Γ.edgeSet }) :
    Γ.Adj (Γ.toUnitMetricGraph.src e) (Γ.toUnitMetricGraph.tgt e) :=
  Γ.mem_edgeSet.mp ((Γ.toUnitMetricGraph_endpoints e).symm ▸ e.property)

/-- `Γ.toUnitMetricGraph` has positive infimal edge length (`ℓ₀ = 1`). -/
theorem SimpleGraph.toUnitMetricGraph_hasPosInfEdgeLen : Γ.toUnitMetricGraph.HasPosInfEdgeLen :=
  ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩

/-- Canonical `Fact` instance witnessing `HasPosInfEdgeLen` for `Γ.toUnitMetricGraph`. -/
instance SimpleGraph.instFactHasPosInfEdgeLenToUnitMetricGraph :
    Fact Γ.toUnitMetricGraph.HasPosInfEdgeLen := ⟨Γ.toUnitMetricGraph_hasPosInfEdgeLen⟩

/-- Convert a combinatorial walk in `Γ` into a `MetricGraph.Walk` in `Γ.toUnitMetricGraph`. -/
noncomputable def SimpleGraph.Walk.toUnitMetricGraphWalk {Γ : SimpleGraph V} :
    ∀ {u v : V}, Γ.Walk u v → Γ.toUnitMetricGraph.Walk u v
  | u, _, .nil => .nil u
  | u, _, .cons (v := w) h p => by
    classical
    let e : { q : Sym2 V // q ∈ Γ.edgeSet } := ⟨s(u, w), Γ.mem_edgeSet.mpr h⟩
    have hor := Sym2.eq_iff.mp (Γ.toUnitMetricGraph_endpoints e)
    exact if hc : Γ.toUnitMetricGraph.src e = u ∧ Γ.toUnitMetricGraph.tgt e = w then
      .consFwd e hc.1 hc.2 p.toUnitMetricGraphWalk
    else let hc' := hor.resolve_left hc; .consBwd e hc'.2 hc'.1 p.toUnitMetricGraphWalk

@[simp, grind =]
theorem SimpleGraph.length_toUnitMetricGraphWalk {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v) :
    p.toUnitMetricGraphWalk.length = (p.length : ℝ) := by
  induction p with
  | nil => simp [SimpleGraph.Walk.toUnitMetricGraphWalk]
  | cons _ _ ih =>
    classical
    simp only [SimpleGraph.Walk.toUnitMetricGraphWalk, SimpleGraph.Walk.length_cons, Nat.cast_add,
      Nat.cast_one]
    split_ifs <;> simp [ih, add_comm]

/-- Convert a `MetricGraph.Walk` in `Γ.toUnitMetricGraph` back to a `SimpleGraph.Walk` in `Γ`. -/
noncomputable def SimpleGraph.ofUnitMetricGraphWalk {Γ : SimpleGraph V} :
    ∀ {u v : V}, Γ.toUnitMetricGraph.Walk u v → Γ.Walk u v
  | _, _, .nil _ => .nil
  | _, _, .consFwd e hs ht p =>
    .cons (hs ▸ ht ▸ Γ.toUnitMetricGraph_adj e) (SimpleGraph.ofUnitMetricGraphWalk p)
  | _, _, .consBwd e ht hs p =>
    .cons (ht ▸ hs ▸ (Γ.toUnitMetricGraph_adj e).symm) (SimpleGraph.ofUnitMetricGraphWalk p)

@[simp, grind =]
theorem SimpleGraph.length_ofUnitMetricGraphWalk {Γ : SimpleGraph V} {u v : V}
    (p : Γ.toUnitMetricGraph.Walk u v) :
    ((SimpleGraph.ofUnitMetricGraphWalk p).length : ℝ) = p.length := by
  induction p with
  | nil _ => simp [SimpleGraph.ofUnitMetricGraphWalk]
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
    simp [SimpleGraph.ofUnitMetricGraphWalk, ih, add_comm]

/-- `Γ.toUnitMetricGraph` is walk-preconnected iff `Γ` is preconnected. -/
theorem SimpleGraph.isPreconnected_toUnitMetricGraph_iff :
    Γ.toUnitMetricGraph.IsPreconnected ↔ Γ.Preconnected :=
  ⟨fun h u v ↦ let ⟨p⟩ := h u v; ⟨SimpleGraph.ofUnitMetricGraphWalk p⟩,
   fun h u v ↦ let ⟨w⟩ := h u v; ⟨w.toUnitMetricGraphWalk⟩⟩

/-- `Γ.toUnitMetricGraph` is connected iff `Γ` is connected. -/
theorem SimpleGraph.isConnected_toUnitMetricGraph_iff :
    Γ.toUnitMetricGraph.IsConnected ↔ Γ.Connected := by
  rw [MetricGraph.isConnected_iff, Γ.isPreconnected_toUnitMetricGraph_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ { preconnected := h2, nonempty := h1 },
    fun h ↦ ⟨h.nonempty, h.preconnected⟩⟩

/-- Canonical `Fact` instance for `Γ.toUnitMetricGraph.IsPreconnected` when `[Fact Γ.Connected]`. -/
instance SimpleGraph.instFactIsPreconnectedToUnitMetricGraph [hconn : Fact Γ.Connected] :
    Fact Γ.toUnitMetricGraph.IsPreconnected :=
  ⟨Γ.isPreconnected_toUnitMetricGraph_iff.mpr hconn.out.preconnected⟩

/-- Vertex inclusion `SimpleGraph.WithGraphDist Γ → Γ.toUnitMetricGraph.Point`. -/
def SimpleGraph.toUnitMetricGraphVertex (x : Γ.WithGraphDist) : Γ.toUnitMetricGraph.Point :=
  .vertex x.toVert

lemma SimpleGraph.toUnitMetricGraphVertex_def (x : Γ.WithGraphDist) :
    Γ.toUnitMetricGraphVertex x = .vertex x.toVert := rfl

@[simp, grind =] lemma SimpleGraph.toUnitMetricGraphVertex_ofVert (v : V) :
    Γ.toUnitMetricGraphVertex (.ofVert v) = .vertex v := rfl

end UnitMetricGraphDefs

section UnitMetricGraphMetric

variable {V : Type*}

private noncomputable def segWalkParam {BEdge : Type*} {G : MetricGraph V BEdge Empty} :
    ∀ {x y : G.Point}, G.SegWalk x y → ℝ → G.Point
  | x, _, .nil _ => fun _ ↦ x
  | _, _, .edgeSeg e s t _ _ q => fun u ↦
      if u < |t - s| then G.edgeMap e (s + (max 0 u / |t - s|) * (t - s))
      else segWalkParam q (u - |t - s|)
  | _, _, .raySeg r _ _ _ _ _ => Empty.elim r

private lemma segWalkParam_of_le_zero {BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {x y : G.Point} (p : G.SegWalk x y) {u : ℝ} (hu : u ≤ 0) : segWalkParam p u = x := by
  induction p generalizing u with
  | nil _ => rfl
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t _ _ q ih =>
    by_cases hlt : u < |t - s|
    · simp [segWalkParam, hlt, max_eq_left hu]
    · have hst : t = s := sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (t - s)]) (abs_nonneg _)))
      subst hst; simp only [sub_self, abs_zero] at hlt
      simp only [segWalkParam, sub_self, abs_zero, sub_zero, hlt, ↓reduceIte]; exact ih hu

private lemma segWalkParam_of_length_le {BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {x y : G.Point} (p : G.SegWalk x y) {u : ℝ} (hu : p.length ≤ u) : segWalkParam p u = y := by
  induction p generalizing u with
  | nil _ => rfl
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t _ _ q ih =>
    simp only [MetricGraph.SegWalk.length_edgeSeg] at hu
    have hlt : ¬ u < |t - s| := not_lt.mpr (by linarith [q.length_nonneg])
    simp only [segWalkParam, hlt, ↓reduceIte]; exact ih (by linarith)

private lemma dist_segWalkParam_le {BEdge : Type*} {G : MetricGraph V BEdge Empty}
    [Fact G.IsPreconnected] {x y : G.Point} (p : G.SegWalk x y) (u v : ℝ) :
    dist (segWalkParam p u) (segWalkParam p v) ≤ |v - u| := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v u (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  induction p generalizing u v with
  | nil _ => simp [segWalkParam, sub_nonneg.mpr huv]
  | raySeg r => exact Empty.elim r
  | edgeSeg e s t hs ht q ih =>
    have htail : ∀ {w : ℝ}, |t - s| ≤ w →
        segWalkParam (.edgeSeg e s t hs ht q) w = segWalkParam q (w - |t - s|) := fun hw ↦ by
      simp [segWalkParam, not_lt.mpr hw]
    have hhead_dist : ∀ {a b : ℝ}, a ≤ b → b ≤ |t - s| →
        dist (segWalkParam (.edgeSeg e s t hs ht q) a)
          (segWalkParam (.edgeSeg e s t hs ht q) b) ≤ b - a := fun {a b} hab hbd ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hdpos
      · rw [segWalkParam_of_le_zero _ (hab.trans (hbd.trans_eq hd0.symm)),
          segWalkParam_of_le_zero _ (hbd.trans_eq hd0.symm), dist_self]
        exact sub_nonneg.mpr hab
      · have hhead : ∀ {w : ℝ}, w ≤ |t - s| → segWalkParam (.edgeSeg e s t hs ht q) w =
            G.edgeMap e (s + (max 0 w / |t - s|) * (t - s)) := fun {w} hw ↦ by
          by_cases hwd : w < |t - s|
          · simp [segWalkParam, hwd]
          · rw [le_antisymm hw (le_of_not_gt hwd), htail le_rfl, sub_self,
              segWalkParam_of_le_zero q le_rfl, max_eq_right (abs_nonneg _),
              div_self hdpos.ne', one_mul, add_sub_cancel]
        rw [hhead (hab.trans hbd), hhead hbd]
        refine (G.dist_edgeMap_le e _ _).trans ?_
        rw [show (s + (max 0 b / |t - s|) * (t - s)) - (s + (max 0 a / |t - s|) * (t - s)) =
            ((max 0 b - max 0 a) / |t - s|) * (t - s) by ring, abs_mul, abs_div,
          abs_of_pos hdpos, div_mul_cancel₀ _ hdpos.ne',
          abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl hab))]
        exact (max_sub_max_le_max 0 b 0 a).trans (max_le (by linarith) le_rfl)
    rcases le_total |t - s| u with hdu | hud
    · rw [htail hdu, htail (hdu.trans huv)]
      exact (ih (u - |t - s|) (v - |t - s|) (by linarith)).trans_eq (by ring)
    · rcases le_total v |t - s| with hvd | hdv
      · exact hhead_dist huv hvd
      · calc dist (segWalkParam _ u) (segWalkParam _ v)
            ≤ dist (segWalkParam _ u) (segWalkParam _ |t - s|) +
              dist (segWalkParam _ |t - s|) (segWalkParam _ v) := dist_triangle _ _ _
          _ ≤ (|t - s| - u) + (v - |t - s|) := add_le_add (hhead_dist hud le_rfl) (by
              rw [htail le_rfl, htail hdv]; exact (ih _ _ (by linarith)).trans_eq (by ring))
          _ = v - u := by ring

private lemma segWalk_exit_edge_le {BEdge : Type*} {G : MetricGraph V BEdge Empty}
    [Fact G.IsPreconnected] (e : BEdge) :
    ∀ {x y : G.Point} (γ : G.SegWalk x y), y ∉ G.openEdgeSet e →
      ∀ (s : Ioo (0 : ℝ) (G.edgeLen e)), x = .edge e s →
        min (s.val + dist (MetricGraph.Point.vertex (G.src e) : G.Point) y)
          ((G.edgeLen e - s.val) + dist (MetricGraph.Point.vertex (G.tgt e) : G.Point) y) ≤
          γ.length := by
  intro x y γ
  induction γ with
  | nil _ => rintro hy s rfl; exact absurd (G.edge_mem_openEdgeSet e s) hy
  | raySeg r => exact Empty.elim r
  | @edgeSeg e' a b ha hb z q ih =>
    intro hy s hx
    by_cases ha0 : a ≤ 0; · rw [G.edgeMap_of_le_zero e' ha0] at hx; cases hx
    by_cases hal : G.edgeLen e' ≤ a; · rw [G.edgeMap_of_ge_edgeLen e' hal] at hx; cases hx
    rw [G.edgeMap_of_mem_Ioo e' ⟨not_le.mp ha0, not_le.mp hal⟩] at hx
    injection hx with he hval; subst he
    obtain rfl : a = s.val := by simpa using congrArg Subtype.val (eq_of_heq hval)
    simp only [MetricGraph.SegWalk.length_edgeSeg]
    by_cases hb0 : b ≤ 0
    · have hbq : dist (.vertex (G.src e') : G.Point) z ≤ q.length :=
        G.edgeMap_of_le_zero e' hb0 ▸ G.dist_le_segWalk_length q
      obtain rfl : b = 0 := le_antisymm hb0 hb.1
      rw [zero_sub, abs_neg, abs_of_pos s.property.1]; exact (min_le_left _ _).trans (by linarith)
    · by_cases hbl : G.edgeLen e' ≤ b
      · have hbq : dist (.vertex (G.tgt e') : G.Point) z ≤ q.length :=
          G.edgeMap_of_ge_edgeLen e' hbl ▸ G.dist_le_segWalk_length q
        obtain rfl : b = G.edgeLen e' := le_antisymm hb.2 hbl
        rw [abs_of_pos (sub_pos.mpr s.property.2)]; exact (min_le_right _ _).trans (by linarith)
      · have hbI : b ∈ Ioo 0 (G.edgeLen e') := ⟨not_le.mp hb0, not_le.mp hbl⟩
        have hq := ih hy ⟨b, hbI⟩ (G.edgeMap_of_mem_Ioo e' hbI)
        rcases le_total (b + dist (.vertex (G.src e') : G.Point) z)
            ((G.edgeLen e' - b) + dist (.vertex (G.tgt e') : G.Point) z) with h | h
        · rw [min_eq_left h] at hq
          exact (min_le_left _ _).trans (by linarith [neg_le_abs (b - s.val)])
        · rw [min_eq_right h] at hq
          exact (min_le_right _ _).trans (by linarith [le_abs_self (b - s.val)])

private noncomputable def unitEdgeSeg {Γ : SimpleGraph V} (e : { p : Sym2 V // p ∈ Γ.edgeSet })
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e))
    (hb : b ∈ Icc (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e)) {x y : Γ.toUnitMetricGraph.Point}
    (hx : Γ.toUnitMetricGraph.edgeMap e a = x) (hy : Γ.toUnitMetricGraph.edgeMap e b = y) :
    Γ.toUnitMetricGraph.SegWalk x y := (MetricGraph.SegWalk.edgeSeg e a b ha hb (.nil _)).cast hx hy

@[simp] private lemma length_unitEdgeSeg {Γ : SimpleGraph V} (e : { p : Sym2 V // p ∈ Γ.edgeSet })
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e))
    (hb : b ∈ Icc (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e)) {x y : Γ.toUnitMetricGraph.Point}
    (hx : Γ.toUnitMetricGraph.edgeMap e a = x) (hy : Γ.toUnitMetricGraph.edgeMap e b = y) :
    (unitEdgeSeg e a b ha hb hx hy).length = |b - a| := by simp [unitEdgeSeg]

variable {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]

/-- Exact vertex-to-vertex distance in `Γ.toUnitMetricGraph.Point` equals `Γ.dist u v`. -/
@[simp, grind =]
theorem SimpleGraph.dist_toUnitMetricGraph_vertex_vertex (u v : V) :
    Dist.dist (MetricGraph.Point.vertex u : Γ.toUnitMetricGraph.Point) (.vertex v) =
      (Γ.dist u v : ℝ) := by
  let G := Γ.toUnitMetricGraph
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hconn.out.exists_walk_length_eq_dist u v
    simpa [hw] using G.dist_vertex_le_walk_length w.toUnitMetricGraphWalk
  · let fV : V → ℝ := fun w ↦ (Γ.dist u w : ℝ)
    let fE : { p : Sym2 V // p ∈ Γ.edgeSet } → ℝ → ℝ := fun e t ↦
      (1 - t) * (Γ.dist u (G.src e) : ℝ) + t * (Γ.dist u (G.tgt e) : ℝ)
    have hlip := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun fV fE Empty.elim)
      (fun e s hs t ht ↦ by
        rw [G.mkFun_edgeMap fV fE Empty.elim e (by simp [fE, fV]) (by simp [fE, fV, G]) ht,
          G.mkFun_edgeMap fV fE Empty.elim e (by simp [fE, fV]) (by simp [fE, fV, G]) hs]
        have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr (Γ.toUnitMetricGraph_adj e)
        have htri1 := hconn.out.dist_triangle (u := u) (v := G.src e) (w := G.tgt e)
        have htri2 := hconn.out.dist_triangle (u := u) (v := G.tgt e) (w := G.src e)
        rw [Γ.dist_comm (u := G.tgt e) (v := G.src e)] at htri2
        have h1 : (Γ.dist u (G.tgt e) : ℝ) ≤ (Γ.dist u (G.src e) : ℝ) + 1 := by
          exact_mod_cast (hd1 ▸ htri1)
        have h2 : (Γ.dist u (G.src e) : ℝ) ≤ (Γ.dist u (G.tgt e) : ℝ) + 1 := by
          exact_mod_cast (hd1 ▸ htri2)
        rw [show fE e t - fE e s = (t - s) * ((Γ.dist u (G.tgt e) : ℝ) -
          (Γ.dist u (G.src e) : ℝ)) by dsimp only [fE]; ring, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_nonneg _)).trans_eq (mul_one _))
      (fun r ↦ Empty.elim r) (.vertex u) (.vertex v)
    simpa [fV, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Γ.dist u v))] using hlip

/-- Every closed edge of `Γ.toUnitMetricGraph` embeds isometrically via `edgeMap`. -/
theorem SimpleGraph.dist_toUnitMetricGraph_edgeMap_eq_abs_sub
    (e : { p : Sym2 V // p ∈ Γ.edgeSet }) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Dist.dist (Γ.toUnitMetricGraph.edgeMap e s) (Γ.toUnitMetricGraph.edgeMap e t) = |t - s| := by
  have hd : Dist.dist (MetricGraph.Point.vertex (Γ.toUnitMetricGraph.src e) :
      Γ.toUnitMetricGraph.Point) (.vertex (Γ.toUnitMetricGraph.tgt e)) = 1 := by
    rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]
    exact_mod_cast SimpleGraph.dist_eq_one_iff_adj.mpr (Γ.toUnitMetricGraph_adj e)
  rw [Γ.toUnitMetricGraph.dist_edgeMap_eq_min e hs ht, Γ.toUnitMetricGraph_edgeLen e, hd]
  have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  exact min_eq_left (by linarith)

/-- Exact distance from an interior edge point `(.edge e s)` to any point outside `openEdgeSet e`:
every shortest path exits `e` through `src e` (cost `s`) or `tgt e` (cost `1 - s`). -/
theorem SimpleGraph.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet
    (e : { p : Sym2 V // p ∈ Γ.edgeSet }) (s : Ioo (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e))
    {y : Γ.toUnitMetricGraph.Point} (hy : y ∉ Γ.toUnitMetricGraph.openEdgeSet e) :
    Dist.dist (MetricGraph.Point.edge e s : Γ.toUnitMetricGraph.Point) y =
      min (s.val + Dist.dist (MetricGraph.Point.vertex (Γ.toUnitMetricGraph.src e) :
          Γ.toUnitMetricGraph.Point) y)
        ((1 - s.val) + Dist.dist (MetricGraph.Point.vertex (Γ.toUnitMetricGraph.tgt e) :
          Γ.toUnitMetricGraph.Point) y) := by
  let G := Γ.toUnitMetricGraph
  refine le_antisymm (le_min ?_ ?_) (G.le_dist_iff_segWalk.mpr fun γ ↦
    segWalk_exit_edge_le e γ hy s rfl)
  · have h := G.dist_edgeMap_le e s.val 0
    rw [G.edgeMap_coe_Ioo e s, G.edgeMap_zero e, zero_sub, abs_neg, abs_of_pos s.property.1] at h
    linarith [dist_triangle (MetricGraph.Point.edge e s) (.vertex (G.src e)) y]
  · have h := G.dist_edgeMap_le e s.val (G.edgeLen e)
    rw [G.edgeMap_coe_Ioo e s, G.edgeMap_edgeLen e] at h
    have habs : |G.edgeLen e - s.val| = 1 - s.val := abs_of_pos (sub_pos.mpr s.property.2)
    linarith [dist_triangle (MetricGraph.Point.edge e s) (.vertex (G.tgt e)) y, habs]

/-- Exact vertex-to-edge distance in `Γ.toUnitMetricGraph.Point`. -/
theorem SimpleGraph.dist_toUnitMetricGraph_vertex_edge (u : V)
    (e : { p : Sym2 V // p ∈ Γ.edgeSet }) (t : Ioo (0 : ℝ) (Γ.toUnitMetricGraph.edgeLen e)) :
    Dist.dist (MetricGraph.Point.vertex u : Γ.toUnitMetricGraph.Point) (.edge e t) =
      min ((Γ.dist u (Γ.toUnitMetricGraph.src e) : ℝ) + t.val)
        ((Γ.dist u (Γ.toUnitMetricGraph.tgt e) : ℝ) + (1 - t.val)) := by
  have hy : (MetricGraph.Point.vertex u : Γ.toUnitMetricGraph.Point) ∉
      Γ.toUnitMetricGraph.openEdgeSet e :=
    Set.disjoint_left.mp (Γ.toUnitMetricGraph.disjoint_vertexSet_openEdgeSet e)
      (Γ.toUnitMetricGraph.vertex_mem_vertexSet u)
  rw [_root_.dist_comm, SimpleGraph.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet e t hy,
    SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, Γ.dist_comm (u := Γ.toUnitMetricGraph.src e),
    Γ.dist_comm (u := Γ.toUnitMetricGraph.tgt e), add_comm t.val, add_comm (1 - t.val)]

/-- Every pair of points in `Γ.toUnitMetricGraph.Point` (for connected `Γ`) is joined by a
piecewise segment walk realizing the exact shortest-path distance. -/
theorem SimpleGraph.exists_segWalk_length_eq_dist_toUnitMetricGraph
    (x y : Γ.toUnitMetricGraph.Point) :
    ∃ p : Γ.toUnitMetricGraph.SegWalk x y, p.length = Dist.dist x y := by
  classical
  let G := Γ.toUnitMetricGraph
  have hvert : ∀ (u : V) (z : G.Point),
      ∃ p : G.SegWalk (.vertex u) z, p.length = Dist.dist (.vertex u) z := fun u z ↦ by
    cases z with
    | ray r _ => exact Empty.elim r
    | vertex v =>
      obtain ⟨w, hw⟩ := hconn.out.exists_walk_length_eq_dist u v
      exact ⟨w.toUnitMetricGraphWalk.toSegWalk, by
        rw [MetricGraph.Walk.length_toSegWalk, SimpleGraph.length_toUnitMetricGraphWalk, hw,
          SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]⟩
    | edge e t =>
      have h0I : (0 : ℝ) ∈ Icc 0 (G.edgeLen e) := ⟨le_rfl, zero_le_one⟩
      have h1I : G.edgeLen e ∈ Icc 0 (G.edgeLen e) := ⟨zero_le_one, le_rfl⟩
      have htI : t.val ∈ Icc 0 (G.edgeLen e) := ⟨t.property.1.le, t.property.2.le⟩
      rcases le_total ((Γ.dist u (G.src e) : ℝ) + t.val)
          ((Γ.dist u (G.tgt e) : ℝ) + (1 - t.val)) with hle | hle
      · obtain ⟨w, hw⟩ := hconn.out.exists_walk_length_eq_dist u (G.src e)
        exact ⟨w.toUnitMetricGraphWalk.toSegWalk.append
          (unitEdgeSeg e 0 t.val h0I htI (G.edgeMap_zero e) (G.edgeMap_coe_Ioo e t)), by
          rw [MetricGraph.SegWalk.length_append, MetricGraph.Walk.length_toSegWalk,
            SimpleGraph.length_toUnitMetricGraphWalk, hw, length_unitEdgeSeg,
            SimpleGraph.dist_toUnitMetricGraph_vertex_edge, min_eq_left hle, sub_zero,
            abs_of_pos t.property.1]⟩
      · obtain ⟨w, hw⟩ := hconn.out.exists_walk_length_eq_dist u (G.tgt e)
        exact ⟨w.toUnitMetricGraphWalk.toSegWalk.append
          (unitEdgeSeg e (G.edgeLen e) t.val h1I htI (G.edgeMap_edgeLen e) (G.edgeMap_coe_Ioo e t)),
          by rw [MetricGraph.SegWalk.length_append, MetricGraph.Walk.length_toSegWalk,
            SimpleGraph.length_toUnitMetricGraphWalk, hw, length_unitEdgeSeg,
            SimpleGraph.dist_toUnitMetricGraph_vertex_edge, min_eq_right hle, abs_sub_comm,
            abs_of_pos (sub_pos.mpr t.property.2)]; rfl⟩
  cases x with
  | vertex u => exact hvert u y
  | ray r _ => exact Empty.elim r
  | edge e s =>
    have hsI : s.val ∈ Icc 0 (G.edgeLen e) := ⟨s.property.1.le, s.property.2.le⟩
    by_cases hy : y ∈ G.openEdgeSet e
    · rcases hy with ⟨t, rfl⟩
      have htI : t.val ∈ Icc 0 (G.edgeLen e) := ⟨t.property.1.le, t.property.2.le⟩
      exact ⟨unitEdgeSeg e s.val t.val hsI htI (G.edgeMap_coe_Ioo e s) (G.edgeMap_coe_Ioo e t), by
        simpa [G.edgeMap_coe_Ioo] using
          (SimpleGraph.dist_toUnitMetricGraph_edgeMap_eq_abs_sub e hsI htI).symm⟩
    · have h0I : (0 : ℝ) ∈ Icc 0 (G.edgeLen e) := ⟨le_rfl, zero_le_one⟩
      have h1I : G.edgeLen e ∈ Icc 0 (G.edgeLen e) := ⟨zero_le_one, le_rfl⟩
      have hdist := SimpleGraph.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet e s hy
      rcases le_total (s.val + Dist.dist (MetricGraph.Point.vertex (G.src e) : G.Point) y)
          ((1 - s.val) + Dist.dist (MetricGraph.Point.vertex (G.tgt e) : G.Point) y) with hle | hle
      · obtain ⟨q, hq⟩ := hvert (G.src e) y
        exact ⟨(unitEdgeSeg e s.val 0 hsI h0I (G.edgeMap_coe_Ioo e s)
            (G.edgeMap_zero e)).append q, by
          rw [MetricGraph.SegWalk.length_append, length_unitEdgeSeg, hq, hdist, min_eq_left hle,
            zero_sub, abs_neg, abs_of_pos s.property.1]⟩
      · obtain ⟨q, hq⟩ := hvert (G.tgt e) y
        exact ⟨(unitEdgeSeg e s.val (G.edgeLen e) hsI h1I (G.edgeMap_coe_Ioo e s)
          (G.edgeMap_edgeLen e)).append q, by
          rw [MetricGraph.SegWalk.length_append, length_unitEdgeSeg, hq, hdist, min_eq_right hle,
            abs_of_pos (sub_pos.mpr s.property.2)]; rfl⟩

/-- For any connected simple graph `Γ`, its unit-edge metric graph realization is geodesic. -/
instance SimpleGraph.instIsGeodesicSpaceToUnitMetricGraph :
    TauCeti.IsGeodesicSpace Γ.toUnitMetricGraph.Point where
  exists_isGeodesicSegment x y := by
    obtain ⟨p, hp⟩ := SimpleGraph.exists_segWalk_length_eq_dist_toUnitMetricGraph x y
    refine ⟨fun t ↦ segWalkParam p (t * Dist.dist x y),
      TauCeti.isGeodesicSegment_of_dist_le (by rw [zero_mul, segWalkParam_of_le_zero p le_rfl])
        (by rw [one_mul, segWalkParam_of_length_le p hp.le])
        fun s _ t _ hst ↦ (dist_segWalkParam_le p (s * Dist.dist x y) (t * Dist.dist x y)).trans ?_⟩
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg dist_nonneg]

/-- The vertex inclusion `Γ.WithGraphDist → Γ.toUnitMetricGraph.Point` is an exact isometry. -/
theorem SimpleGraph.isometry_toUnitMetricGraphVertex : Isometry Γ.toUnitMetricGraphVertex :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [SimpleGraph.toUnitMetricGraphVertex_def, SimpleGraph.toUnitMetricGraphVertex_def,
      SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, SimpleGraph.dist_withGraphDist,
      SimpleGraph.realDist_def]

/-- Every point of `Γ.toUnitMetricGraph.Point` lies within distance `1 / 2` of some vertex. -/
theorem SimpleGraph.exists_vertex_dist_le_half (p : Γ.toUnitMetricGraph.Point) :
    ∃ v : V, Dist.dist (MetricGraph.Point.vertex v : Γ.toUnitMetricGraph.Point) p ≤ 1 / 2 := by
  cases p with
  | vertex v => exact ⟨v, by simp⟩
  | ray r _ => exact Empty.elim r
  | edge e t =>
    by_cases h : t.val ≤ 1 / 2
    · have hd := Γ.toUnitMetricGraph.dist_edgeMap_le e 0 t.val
      rw [Γ.toUnitMetricGraph.edgeMap_zero, Γ.toUnitMetricGraph.edgeMap_coe_Ioo, sub_zero,
        abs_of_pos t.property.1] at hd
      exact ⟨Γ.toUnitMetricGraph.src e, hd.trans h⟩
    · have hd := Γ.toUnitMetricGraph.dist_edgeMap_le e (Γ.toUnitMetricGraph.edgeLen e) t.val
      rw [Γ.toUnitMetricGraph.edgeMap_edgeLen, Γ.toUnitMetricGraph.edgeMap_coe_Ioo, abs_sub_comm,
        abs_of_pos (sub_pos.mpr t.property.2)] at hd
      change Dist.dist _ _ ≤ 1 - t.val at hd; exact ⟨Γ.toUnitMetricGraph.tgt e, by linarith⟩

/-- The vertex inclusion `Γ.WithGraphDist → Γ.toUnitMetricGraph.Point` is a `(1, 1/2)`-QI. -/
theorem SimpleGraph.isQuasiIsometry_toUnitMetricGraphVertex_half :
    Metric.IsQuasiIsometry 1 (1 / 2) Γ.toUnitMetricGraphVertex :=
  ⟨(SimpleGraph.isometry_toUnitMetricGraphVertex.isRoughIsometricEmbedding_zero).mono (by norm_num),
   fun p ↦ let ⟨v, hv⟩ := SimpleGraph.exists_vertex_dist_le_half p; ⟨.ofVert v, hv⟩⟩

/-- The vertex inclusion `Γ.WithGraphDist → Γ.toUnitMetricGraph.Point` is a `(1, 1)`-QI. -/
theorem SimpleGraph.isQuasiIsometry_toUnitMetricGraphVertex :
    Metric.IsQuasiIsometry 1 1 Γ.toUnitMetricGraphVertex :=
  ⟨(SimpleGraph.isometry_toUnitMetricGraphVertex.isRoughIsometricEmbedding_zero).mono zero_le_one,
   fun p ↦ let ⟨v, hv⟩ := SimpleGraph.exists_vertex_dist_le_half p
     ⟨.ofVert v, hv.trans (by norm_num)⟩⟩

/-- `Γ.WithGraphDist` and `Γ.toUnitMetricGraph.Point` are quasi-isometric. -/
theorem SimpleGraph.isQuasiIsometric_withGraphDist_toUnitMetricGraph :
    Metric.IsQuasiIsometric Γ.WithGraphDist Γ.toUnitMetricGraph.Point :=
  SimpleGraph.isQuasiIsometry_toUnitMetricGraphVertex.isQuasiIsometric

/-- A connected simple graph `Γ` is Gromov hyperbolic iff `Γ.toUnitMetricGraph.Point` is. -/
theorem SimpleGraph.isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph :
    Metric.IsGromovHyperbolic Γ.WithGraphDist ↔
      Metric.IsGromovHyperbolic Γ.toUnitMetricGraph.Point :=
  SimpleGraph.isQuasiIsometry_toUnitMetricGraphVertex.isGromovHyperbolic_iff

end UnitMetricGraphMetric

/-! ### Section 4: Word-Hyperbolic and $\mathrm{CAT}(0)$ Group Bridges -/

namespace Group

variable {G : Type*} [Group G]

private lemma walk_inv_mul_mem_cayleyBall {S : Set G} (hSymm : S⁻¹ = S) {x y : G}
    (w : (SimpleGraph.mulCayley S).Walk x y) : x⁻¹ * y ∈ cayleyBall S w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons, cayleyBall_def, pow_succ']
    have huv : u⁻¹ * v ∈ S := by
      rcases (SimpleGraph.mulCayley_adj S u v).mp hadj with ⟨-, h₁ | h₂⟩
      · exact h₁
      · rw [← hSymm, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂
    exact ⟨u⁻¹ * v, huv, v⁻¹ * z, ih, by group⟩

private lemma exists_walk_mulCayley_of_mem_cayleyBall {S : Set G} :
    ∀ (n : ℕ) {x y : G}, x⁻¹ * y ∈ cayleyBall S n →
      ∃ w : (SimpleGraph.mulCayley S).Walk x y, w.length ≤ n
  | 0, x, y, hmem => by
    obtain rfl := inv_mul_eq_one.mp (by simpa [cayleyBall_zero] using hmem); exact ⟨.nil, le_rfl⟩
  | n + 1, x, y, hmem => by
    rcases (cayleyBall_succ S n ▸ hmem) with ⟨a, ha, s, hs, has⟩
    obtain ⟨w, hw⟩ := exists_walk_mulCayley_of_mem_cayleyBall n (x := x) (y := x * a)
      (by simpa using ha)
    by_cases hzy : x * a = y
    · subst hzy; exact ⟨w, hw.trans (Nat.le_succ n)⟩
    · have hcalc : (x * a)⁻¹ * y = s := by
        rw [mul_inv_rev, mul_assoc, ← (has : a * s = x⁻¹ * y), inv_mul_cancel_left]
      exact ⟨w.concat ((SimpleGraph.mulCayley_adj S (x * a) y).mpr ⟨hzy, Or.inl (hcalc ▸ hs)⟩),
        by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- For any `Group.IsFiniteSymmGenSet S`, `SimpleGraph.mulCayley S` is connected. -/
theorem IsFiniteSymmGenSet.connected_mulCayley {S : Set G} (hS : IsFiniteSymmGenSet S) :
    (SimpleGraph.mulCayley S).Connected where
  preconnected x y :=
    let ⟨n, hn⟩ := hS.exists_mem_cayleyBall (x⁻¹ * y)
    let ⟨w, _⟩ := exists_walk_mulCayley_of_mem_cayleyBall n hn; ⟨w⟩
  nonempty := ⟨1⟩

/-- Shortest-path distance in `SimpleGraph.mulCayley S` equals `Group.cayleyWordDist S`. -/
theorem IsFiniteSymmGenSet.dist_mulCayley_eq_cayleyWordDist {S : Set G}
    (hS : IsFiniteSymmGenSet S) (x y : G) :
    (SimpleGraph.mulCayley S).dist x y = cayleyWordDist S x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_mulCayley_of_mem_cayleyBall (cayleyWordDist S x y)
      (hS.mem_cayleyBall_cayleyWordLength (x⁻¹ * y))
    exact (SimpleGraph.dist_le w).trans hw
  · obtain ⟨w, hw⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist x y
    rw [← hw]; exact cayleyWordLength_le_of_mem (walk_inv_mul_mem_cayleyBall hS.inv_eq_self w)

/-- Explicit isometric equivalence between `(G, hS.wordMetricSpace)` and `Group.WithWordDist S`. -/
noncomputable def IsFiniteSymmGenSet.wordMetricEquivWithWordDist {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
    G ≃ᵢ WithWordDist S :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  { toFun := WithWordDist.ofGroup, invFun := WithWordDist.toGroup,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_withWordDist, wordDist_def, WithWordDist.toGroup_ofGroup,
        WithWordDist.toGroup_ofGroup]
      change (wordLength S (x⁻¹ * y) : ℝ) = (cayleyWordDist S x y : ℝ)
      rw [cayleyWordDist_def, cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self] }

/-- Explicit isometric equivalence between `(G, hS.wordMetricSpace)` and
`SimpleGraph.WithGraphDist (SimpleGraph.mulCayley S)`. -/
noncomputable def IsFiniteSymmGenSet.wordMetricEquivWithGraphDist {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    G ≃ᵢ (SimpleGraph.mulCayley S).WithGraphDist :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  { toFun := SimpleGraph.WithGraphDist.ofVert, invFun := SimpleGraph.WithGraphDist.toVert,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        SimpleGraph.WithGraphDist.toVert_ofVert, SimpleGraph.WithGraphDist.toVert_ofVert,
        hS.dist_mulCayley_eq_cayleyWordDist x y]; rfl }

/-- For any `Group.IsFiniteSymmGenSet S`, `(G, hS.wordMetricSpace)` is $0$-roughly geodesic. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesicWith_zero {S : Set G} (hS : IsFiniteSymmGenSet S) :
    @Metric.IsRoughlyGeodesicWith 0 G hS.wordMetricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, hγ⟩ := (isRoughlyGeodesicWith_zero_withWordDist (A := S)).2
    (.ofGroup x) (.ofGroup y)
  refine ⟨N, fun i ↦ (γ i).toGroup, congrArg WithWordDist.toGroup h0,
    congrArg WithWordDist.toGroup hN, fun i j hij hjN ↦ ?_⟩
  have hdist : dist (γ i).toGroup (γ j).toGroup = dist (γ i) (γ j) :=
    (hS.wordMetricEquivWithWordDist.dist_eq (γ i).toGroup (γ j).toGroup).symm
  simpa only [hdist] using hγ hij hjN

/-- For any `Group.IsFiniteSymmGenSet S`, `(G, hS.wordMetricSpace)` is roughly geodesic. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesic {S : Set G} (hS : IsFiniteSymmGenSet S) :
    @Metric.IsRoughlyGeodesic G hS.wordMetricSpace.toPseudoMetricSpace :=
  @Metric.IsRoughlyGeodesicWith.isRoughlyGeodesic 0 G hS.wordMetricSpace.toPseudoMetricSpace
    hS.isRoughlyGeodesicWith_zero

private lemma subset_symmUnit_pow_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ m : ℕ, S₁ ⊆ symmUnit S₂ ^ m := by
  classical
  refine ⟨hS₁.finite.toFinset.sup (cayleyWordLength S₂), fun s hs ↦ ?_⟩
  have hmem := hS₂.cayleyWordLength_le_iff.mp
    (Finset.le_sup (f := cayleyWordLength S₂) (hS₁.finite.mem_toFinset.mpr hs))
  have hsym : symmUnit S₂ = S₂ := by
    rw [symmUnit_def, hS₂.inv_eq_self, Set.union_self,
      Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hS₂.one_mem)]
  simpa [hsym, cayleyBall_def] using hmem

/-- Any two `IsFiniteSymmGenSet`s on `G` induce quasi-isometric word metrics. -/
theorem IsFiniteSymmGenSet.isQuasiIsometric_wordMetricSpace {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    @Metric.IsQuasiIsometric G G hS₁.wordMetricSpace.toPseudoMetricSpace
      hS₂.wordMetricSpace.toPseudoMetricSpace := by
  let _ : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁.closure_eq_top⟩
  let _ : Fact (Subgroup.closure S₂ = ⊤) := ⟨hS₂.closure_eq_top⟩
  obtain ⟨m, hm⟩ := subset_symmUnit_pow_of_isFiniteSymmGenSet hS₁ hS₂
  obtain ⟨n, hn⟩ := subset_symmUnit_pow_of_isFiniteSymmGenSet hS₂ hS₁
  exact @Metric.IsQuasiIsometric.trans G (WithWordDist S₁) G
    hS₁.wordMetricSpace.toPseudoMetricSpace _ hS₂.wordMetricSpace.toPseudoMetricSpace
    (@IsometryEquiv.isQuasiIsometric G (WithWordDist S₁)
      hS₁.wordMetricSpace.toPseudoMetricSpace _ hS₁.wordMetricEquivWithWordDist)
    (@Metric.IsQuasiIsometric.trans (WithWordDist S₁) (WithWordDist S₂) G
      _ _ hS₂.wordMetricSpace.toPseudoMetricSpace
      (isQuasiIsometric_withWordDist_of_bounded (A := S₂) (B := S₁) hm hn)
      (@IsometryEquiv.isQuasiIsometric (WithWordDist S₂) G
        _ hS₂.wordMetricSpace.toPseudoMetricSpace
        (@IsometryEquiv.symm G (WithWordDist S₂)
          hS₂.wordMetricSpace.toPseudoEMetricSpace _ hS₂.wordMetricEquivWithWordDist)))

/-- Generator independence of Gromov hyperbolicity for finite symmetric generating sets. -/
theorem IsFiniteSymmGenSet.isGromovHyperbolic_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    @Metric.IsGromovHyperbolic G hS₁.wordMetricSpace.toPseudoMetricSpace ↔
      @Metric.IsGromovHyperbolic G hS₂.wordMetricSpace.toPseudoMetricSpace :=
  @Metric.IsQuasiIsometric.isGromovHyperbolic_iff G G
    hS₁.wordMetricSpace.toPseudoMetricSpace hS₂.wordMetricSpace.toPseudoMetricSpace
    hS₁.isRoughlyGeodesic hS₂.isRoughlyGeodesic (hS₁.isQuasiIsometric_wordMetricSpace hS₂)

end Group

section MulEquivBridges

variable {G H : Type*} [Group G] [Group H]

private lemma image_cayleyBall_mulEquiv (e : G ≃* H) (S : Set G) (n : ℕ) :
    e '' Group.cayleyBall S n = Group.cayleyBall (e '' S) n := by
  induction n with
  | zero => rw [Group.cayleyBall_zero, Group.cayleyBall_zero, Set.image_singleton, map_one]
  | succ n ih =>
    rw [Group.cayleyBall_succ, Group.cayleyBall_succ, ← ih]; ext y; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩

private lemma isFiniteSymmGenSet_image_mulEquiv (e : G ≃* H) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) : Group.IsFiniteSymmGenSet (e '' S) := by
  refine ⟨hS.finite.image e, ⟨1, hS.one_mem, map_one e⟩, ?_, ?_⟩
  · ext y; simp only [Set.mem_inv, Set.mem_image]; constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv], by rw [map_inv, hxy, inv_inv]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv], by rw [map_inv]⟩
  · rw [eq_top_iff]; intro y _
    have hmem : e.symm y ∈ Subgroup.closure S := by rw [hS.closure_eq_top]; trivial
    rw [← e.apply_symm_apply y]
    exact Subgroup.closure_induction (fun x hx ↦ Subgroup.subset_closure ⟨x, hx, rfl⟩)
      (by rw [map_one]; exact one_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
      (fun _ _ ha ↦ by rw [map_inv]; exact inv_mem ha) hmem

private lemma isWordHyperbolicGroup_of_mulEquiv (e : G ≃* H)
    (hG : TauCeti.IsWordHyperbolicGroup G) : TauCeti.IsWordHyperbolicGroup H := by
  obtain ⟨_, S, hS, hhyp⟩ := hG
  have hT := isFiniteSymmGenSet_image_mulEquiv e hS
  refine ⟨hT.fg, e '' S, hT, ?_⟩
  have hlen : ∀ g : G, Group.cayleyWordLength (e '' S) (e g) = Group.cayleyWordLength S g := by
    intro g; refine le_antisymm ?_ ?_
    · refine Group.cayleyWordLength_le_of_mem ?_
      rw [← image_cayleyBall_mulEquiv]; exact ⟨g, hS.mem_cayleyBall_cayleyWordLength g, rfl⟩
    · have hmem := hT.mem_cayleyBall_cayleyWordLength (e g)
      rw [← image_cayleyBall_mulEquiv] at hmem
      obtain ⟨g', hg', hgg'⟩ := hmem
      obtain rfl := e.injective hgg'; exact Group.cayleyWordLength_le_of_mem hg'
  let _ : MetricSpace G := hS.wordMetricSpace; let _ : MetricSpace H := hT.wordMetricSpace
  let iso : G ≃ᵢ H := ⟨e.toEquiv, Isometry.of_dist_eq fun x y ↦ by
    change (Group.cayleyWordDist (e '' S) (e x) (e y) : ℝ) = (Group.cayleyWordDist S x y : ℝ)
    rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, ← map_inv, ← map_mul, hlen]⟩
  exact iso.isGromovHyperbolic_iff.mp hhyp

/-- Group isomorphisms preserve word-hyperbolicity (`TauCeti.IsWordHyperbolicGroup`). -/
theorem MulEquiv.isWordHyperbolicGroup_iff (e : G ≃* H) :
    TauCeti.IsWordHyperbolicGroup G ↔ TauCeti.IsWordHyperbolicGroup H :=
  ⟨isWordHyperbolicGroup_of_mulEquiv e, isWordHyperbolicGroup_of_mulEquiv e.symm⟩

private lemma isCATZeroGroup_of_mulEquiv (e : G ≃* H) (hG : TauCeti.IsCATZeroGroup G) :
    TauCeti.IsCATZeroGroup H := by
  rcases hG with ⟨X, hne, hMS, hPS, hCAT, hAct, hIso, hPD, K, hK, hcov⟩
  let actH : MulAction H X := MulAction.compHom X e.symm.toMonoidHom
  let isoH : @IsIsometricSMul H X _ actH.toSMul := ⟨fun h ↦ hIso.isometry_smul (e.symm h)⟩
  let pdH : @ProperlyDiscontinuousSMul H X _ actH.toSMul := ⟨fun {K₁ K₂} hK₁ hK₂ ↦ by
    have heq : {h : H | ((fun x : X ↦ actH.smul h x) '' K₁ ∩ K₂).Nonempty} =
        e.symm ⁻¹' {g : G | ((g • ·) '' K₁ ∩ K₂).Nonempty} := rfl
    exact heq ▸ (hPD.finite_disjoint_inter_image hK₁ hK₂).preimage e.symm.injective.injOn⟩
  refine ⟨X, hne, hMS, hPS, hCAT, actH, isoH, pdH, K, hK, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcov x; refine ⟨e g, ?_⟩
  change e.symm (e g) • x ∈ K; rwa [e.symm_apply_apply]

/-- Group isomorphisms preserve the $\mathrm{CAT}(0)$ group property (`TauCeti.IsCATZeroGroup`). -/
theorem MulEquiv.isCATZeroGroup_iff (e : G ≃* H) :
    TauCeti.IsCATZeroGroup G ↔ TauCeti.IsCATZeroGroup H :=
  ⟨isCATZeroGroup_of_mulEquiv e, isCATZeroGroup_of_mulEquiv e.symm⟩

end MulEquivBridges

namespace TauCeti

variable {G : Type*} [Group G]

/-- Generator independence of `TauCeti.IsWordHyperbolicGroup`. -/
theorem IsWordHyperbolicGroup.isGromovHyperbolic (hG : IsWordHyperbolicGroup G) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) :
    @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace :=
  let ⟨_, _, hS₀, hhyp⟩ := hG; (hS₀.isGromovHyperbolic_iff_of_isFiniteSymmGenSet hS).mp hhyp

/-- Given `hS : Group.IsFiniteSymmGenSet S`, `G` is word-hyperbolic iff `(G, d_S)` is hyperbolic. -/
theorem isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) :
    IsWordHyperbolicGroup G ↔
      @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace :=
  ⟨fun hG ↦ hG.isGromovHyperbolic hS, fun h ↦ ⟨hS.fg, S, hS, h⟩⟩

/-- Word-hyperbolicity from a QI embedding into a roughly geodesic Gromov-hyperbolic space. -/
theorem isWordHyperbolicGroup_of_isQuasiIsometricEmbedding {Y : Type*} [PseudoMetricSpace Y]
    [Metric.IsRoughlyGeodesic Y] [Metric.IsGromovHyperbolic Y]
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {L C : ℝ} {f : G → Y}
    (hf : @Metric.IsQuasiIsometricEmbedding G Y hS.wordMetricSpace.toPseudoMetricSpace _ L C f) :
    IsWordHyperbolicGroup G :=
  (isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS).mpr
    (@Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic G Y
      hS.wordMetricSpace.toPseudoMetricSpace _ hS.isRoughlyGeodesic _ _ L C f hf)

/-- Obstruction to word-hyperbolicity via a QI embedding of a non-hyperbolic space into `(G, d_S)`.
-/
theorem not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding {X : Type*} [PseudoMetricSpace X]
    [Metric.IsRoughlyGeodesic X] (hX : ¬ Metric.IsGromovHyperbolic X)
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {L C : ℝ} {f : X → G}
    (hf : @Metric.IsQuasiIsometricEmbedding X G _ hS.wordMetricSpace.toPseudoMetricSpace L C f) :
    ¬ IsWordHyperbolicGroup G := fun hG ↦
  hX (@Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic X G
    _ hS.wordMetricSpace.toPseudoMetricSpace _ hS.isRoughlyGeodesic (hG.isGromovHyperbolic hS)
    L C f hf)

/-- `G` is word-hyperbolic iff `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` is hyperbolic. -/
theorem isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    IsWordHyperbolicGroup G ↔
      Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  rw [isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS]
  exact (@IsometryEquiv.isGromovHyperbolic_iff G (SimpleGraph.mulCayley S).WithGraphDist
    hS.wordMetricSpace.toPseudoMetricSpace _ hS.wordMetricEquivWithGraphDist).trans
    SimpleGraph.isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph

private lemma insertOne_isFiniteSymmGenSet {S : Set G} (hfin : S.Finite) (hSymm : S⁻¹ = S)
    (hgen : Subgroup.closure S = ⊤) : Group.IsFiniteSymmGenSet (insert (1 : G) S) :=
  ⟨hfin.insert 1, Set.mem_insert 1 S, by rw [Set.inv_insert, inv_one, hSymm],
    by rw [Subgroup.closure_insert_one, hgen]⟩

private lemma isGromovHyperbolic_toUnitMetricGraph_congr {V : Type*} {Γ₁ Γ₂ : SimpleGraph V}
    (h : Γ₁ = Γ₂) [Fact Γ₁.Connected] [Fact Γ₂.Connected] :
    Metric.IsGromovHyperbolic Γ₁.toUnitMetricGraph.Point ↔
      Metric.IsGromovHyperbolic Γ₂.toUnitMetricGraph.Point := by subst h; rfl

variable (G) in
/-- Metric Cayley graph characterization of word-hyperbolic groups without requiring `1 ∈ S`. -/
theorem isWordHyperbolicGroup_iff_exists_unitMetricGraph_mulCayley :
    IsWordHyperbolicGroup G ↔
      ∃ (S : Set G) (hfin : S.Finite) (hSymm : S⁻¹ = S) (hgen : Subgroup.closure S = ⊤),
        let _ : Fact (SimpleGraph.mulCayley S).Connected :=
          ⟨by simpa [SimpleGraph.mulCayley_insert_one] using
            (insertOne_isFiniteSymmGenSet hfin hSymm hgen).connected_mulCayley⟩
        Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
  constructor
  · rintro ⟨_, S, hS, hhyp⟩
    exact ⟨S, hS.finite, hS.inv_eq_self, hS.closure_eq_top,
      (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp ⟨hS.fg, S, hS, hhyp⟩⟩
  · rintro ⟨S, hfin, hSymm, hgen, hhyp⟩
    have hS' := insertOne_isFiniteSymmGenSet hfin hSymm hgen
    let _ : Fact (SimpleGraph.mulCayley (insert (1 : G) S)).Connected := ⟨hS'.connected_mulCayley⟩
    let _ : Fact (SimpleGraph.mulCayley S).Connected :=
      ⟨by simpa [SimpleGraph.mulCayley_insert_one] using hS'.connected_mulCayley⟩
    exact (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS').mpr
      ((isGromovHyperbolic_toUnitMetricGraph_congr (SimpleGraph.mulCayley_insert_one S)).mpr hhyp)

end TauCeti

/-! ### Section 5: `UpperHalfPlane` ↔ `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` -/

namespace Metric

/-- Isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ` sending `v` to `⟨v 0, v 1⟩`. -/
noncomputable def euclideanFinTwoIsoComplex : EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv z := Complex.ext rfl rfl
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Complex.sub_re, Complex.sub_im]; ring

@[simp, grind =] lemma norm_euclideanFinTwoIsoComplex (v : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanFinTwoIsoComplex v‖ = ‖v‖ := by
  have h0 : euclideanFinTwoIsoComplex 0 = 0 := Complex.ext rfl rfl
  simpa [h0, dist_zero_right] using euclideanFinTwoIsoComplex.dist_eq v 0

/-- Induced isometric equivalence `PoincareBall (EuclideanSpace ℝ (Fin 2)) ≃ᵢ PoincareBall ℂ`. -/
noncomputable def poincareBallFinTwoIsoComplex :
    PoincareBall (EuclideanSpace ℝ (Fin 2)) ≃ᵢ PoincareBall ℂ where
  toFun x := PoincareBall.ofBall ⟨euclideanFinTwoIsoComplex x.val, mem_ball_zero_iff.mpr (by
    rw [norm_euclideanFinTwoIsoComplex]; exact x.norm_lt_one)⟩
  invFun w := PoincareBall.ofBall ⟨euclideanFinTwoIsoComplex.symm w.val, mem_ball_zero_iff.mpr (by
    have h := norm_euclideanFinTwoIsoComplex (euclideanFinTwoIsoComplex.symm w.val)
    rw [euclideanFinTwoIsoComplex.apply_symm_apply] at h; rw [← h]; exact w.norm_lt_one)⟩
  left_inv x := Subtype.ext (euclideanFinTwoIsoComplex.symm_apply_apply x.val)
  right_inv w := Subtype.ext (euclideanFinTwoIsoComplex.apply_symm_apply w.val)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [PoincareBall.dist_eq, PoincareBall.dist_eq]
    simp only [PoincareBall.val_ofBall, euclideanFinTwoIsoComplex.dist_eq,
      norm_euclideanFinTwoIsoComplex]

end Metric

namespace UpperHalfPlane

/-- Cayley equivalence from `UpperHalfPlane` to `Metric.PoincareBall ℂ` centered at `z`. -/
noncomputable def toPoincareBall (z : UpperHalfPlane) :
    UpperHalfPlane ≃ Metric.PoincareBall ℂ where
  toFun τ := Metric.PoincareBall.ofBall ⟨UpperHalfPlane.discCoordinate z τ,
    mem_ball_zero_iff.mpr (UpperHalfPlane.norm_discCoordinate_lt_one z τ)⟩
  invFun w := (UpperHalfPlane.discCoordinateHomeomorph z).symm
    (Complex.UnitDisc.mk w.val w.norm_lt_one)
  left_inv τ := by
    have heq : Complex.UnitDisc.mk (UpperHalfPlane.discCoordinate z τ)
        (UpperHalfPlane.norm_discCoordinate_lt_one z τ) =
        UpperHalfPlane.discCoordinateHomeomorph z τ :=
      Subtype.ext (UpperHalfPlane.coe_discCoordinateHomeomorph_apply z τ).symm
    simpa only [Metric.PoincareBall.val_ofBall, heq] using
      (UpperHalfPlane.discCoordinateHomeomorph z).symm_apply_apply τ
  right_inv w := Subtype.ext <| UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z _

@[simp, grind =] lemma val_toPoincareBall (z τ : UpperHalfPlane) :
    (toPoincareBall z τ).val = UpperHalfPlane.discCoordinate z τ := rfl

/-- Exact distance doubling under `UpperHalfPlane.toPoincareBall`:
`dist τ σ = 2 * dist (toPoincareBall z τ) (toPoincareBall z σ)`. -/
theorem dist_toPoincareBall (z τ σ : UpperHalfPlane) :
    dist τ σ = 2 * dist (toPoincareBall z τ) (toPoincareBall z σ) := by
  let c : UpperHalfPlane → ℂ := fun w ↦ (w : ℂ) - conj (z : ℂ)
  have hz := z.im_pos; have hτ := τ.im_pos; have hσ := σ.im_pos
  have hcp : ∀ w : UpperHalfPlane, 0 < ‖c w‖ := fun w ↦
    norm_pos_iff.mpr (UpperHalfPlane.coe_sub_conj_ne_zero z w)
  have hdiff : UpperHalfPlane.discCoordinate z τ - UpperHalfPlane.discCoordinate z σ =
      ((τ : ℂ) - σ) * c z / (c τ * c σ) := by
    rw [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.discCoordinate_def]; dsimp only [c]
    field_simp [UpperHalfPlane.coe_sub_conj_ne_zero z τ, UpperHalfPlane.coe_sub_conj_ne_zero z σ]
    ring
  have hzc : ‖c z‖ = 2 * z.im := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hnum : dist (UpperHalfPlane.discCoordinate z τ) (UpperHalfPlane.discCoordinate z σ) =
      2 * z.im * dist (τ : ℂ) σ / (‖c τ‖ * ‖c σ‖) := by
    rw [Complex.dist_eq, hdiff, norm_div, norm_mul, norm_mul, hzc, Complex.dist_eq]; ring
  have hdef : ∀ w : UpperHalfPlane, 1 - ‖UpperHalfPlane.discCoordinate z w‖ ^ 2 =
      4 * w.im * z.im / ‖c w‖ ^ 2 := fun w ↦ by
    rw [UpperHalfPlane.discCoordinate_def, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 (hcp w).ne')]; congr 1
    simp only [c, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hden : Real.sqrt ((1 - ‖UpperHalfPlane.discCoordinate z τ‖ ^ 2) *
      (1 - ‖UpperHalfPlane.discCoordinate z σ‖ ^ 2)) =
      4 * z.im * Real.sqrt (τ.im * σ.im) / (‖c τ‖ * ‖c σ‖) := by
    rw [hdef τ, hdef σ, show 4 * τ.im * z.im / ‖c τ‖ ^ 2 * (4 * σ.im * z.im / ‖c σ‖ ^ 2) =
        ((4 * z.im) ^ 2 * (τ.im * σ.im)) / (‖c τ‖ * ‖c σ‖) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hτp := hcp τ; have hσp := hcp σ
  rw [UpperHalfPlane.dist_eq, Metric.PoincareBall.dist_eq, val_toPoincareBall, val_toPoincareBall,
    hnum, hden, div_div_div_cancel_right₀ (by positivity)]
  congr 2; field_simp [hz.ne', (Real.sqrt_pos.mpr (mul_pos hτ hσ)).ne']; ring

end UpperHalfPlane

namespace HyperboloidSpace

/-- Isometric equivalence `HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ UpperHalfPlane`. -/
noncomputable def isoUpperHalfPlane :
    HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ UpperHalfPlane where
  toEquiv := hyperboloidToPoincare.trans
    (Metric.poincareBallFinTwoIsoComplex.toEquiv.trans
      (UpperHalfPlane.toPoincareBall ⟨Complex.I, by simp⟩).symm)
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    set e := UpperHalfPlane.toPoincareBall ⟨Complex.I, by simp⟩
    change dist (e.symm (Metric.poincareBallFinTwoIsoComplex (hyperboloidToPoincare p)))
      (e.symm (Metric.poincareBallFinTwoIsoComplex (hyperboloidToPoincare q))) = dist p q
    rw [UpperHalfPlane.dist_toPoincareBall ⟨Complex.I, by simp⟩, e.apply_symm_apply,
      e.apply_symm_apply, Metric.poincareBallFinTwoIsoComplex.dist_eq,
      dist_hyperboloidToPoincare]

/-- Every hyperboloid space `HyperboloidSpace E` is Gromov hyperbolic. -/
instance instIsGromovHyperbolic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Metric.IsGromovHyperbolic (HyperboloidSpace E) := Metric.IsCATNegOneSpace.isGromovHyperbolic

end HyperboloidSpace

namespace UpperHalfPlane

/-- Isometric equivalence `UpperHalfPlane ≃ᵢ HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def isoHyperboloidSpace :
    UpperHalfPlane ≃ᵢ HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
  HyperboloidSpace.isoUpperHalfPlane.symm

/-- `UpperHalfPlane` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace UpperHalfPlane :=
  TauCeti.IsGeodesicSpace.of_isometryEquiv HyperboloidSpace.isoUpperHalfPlane

/-- `UpperHalfPlane` is Gromov $\mathrm{arcosh}(3 / 2)$-hyperbolic. -/
theorem isGromovHyperbolicWith_arcosh :
    Metric.IsGromovHyperbolicWith (Real.arcosh (3 / 2)) UpperHalfPlane :=
  isoHyperboloidSpace.isometry.isGromovHyperbolicWith
    Metric.IsCATNegOneSpace.isGromovHyperbolicWith

/-- `UpperHalfPlane` is Gromov hyperbolic (`Metric.IsGromovHyperbolic`). -/
instance instIsGromovHyperbolic : Metric.IsGromovHyperbolic UpperHalfPlane :=
  isGromovHyperbolicWith_arcosh.isGromovHyperbolic

end UpperHalfPlane

/-! ### Section 6: Nontrivial Witnesses -/

namespace Metric

/-- Positive witness: $\mathbb{R}$ is $1$-roughly geodesic and Gromov hyperbolic. -/
theorem isRoughlyGeodesicWith_one_and_isGromovHyperbolic_real :
    IsRoughlyGeodesicWith 1 ℝ ∧ IsGromovHyperbolic ℝ :=
  ⟨TauCeti.IsGeodesicSpace.isRoughlyGeodesicWith_one, inferInstance⟩

/-- Witness that `EuclideanSpace ℝ (Fin 2)` is $1$-roughly geodesic while non-hyperbolic. -/
theorem isRoughlyGeodesic_and_not_isGromovHyperbolic_euclideanSpace_fin_two :
    IsRoughlyGeodesicWith 1 (EuclideanSpace ℝ (Fin 2)) ∧
      IsRoughlyGeodesic (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsGromovHyperbolic (EuclideanSpace ℝ (Fin 2)) :=
  ⟨TauCeti.IsGeodesicSpace.isRoughlyGeodesicWith_one, inferInstance,
    not_isGromovHyperbolic_euclideanSpace_fin_two⟩

end Metric

namespace Group

/-- Standard $5$-element symmetric generating set of `Multiplicative (ℤ × ℤ)`. -/
def intProdSymmGenSet : Set (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
    Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, -1)}

lemma intProdSymmGenSet_def :
    intProdSymmGenSet =
      {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
        Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, -1)} := rfl

@[simp, grind =] lemma mem_intProdSymmGenSet_iff {x : Multiplicative (ℤ × ℤ)} :
    x ∈ intProdSymmGenSet ↔
      x = Multiplicative.ofAdd (0, 0) ∨ x = Multiplicative.ofAdd (1, 0) ∨
      x = Multiplicative.ofAdd (-1, 0) ∨ x = Multiplicative.ofAdd (0, 1) ∨
      x = Multiplicative.ofAdd (0, -1) := by simp [intProdSymmGenSet_def]

/-- `Group.intProdSymmGenSet` is a finite symmetric generating set of `Multiplicative (ℤ × ℤ)`. -/
theorem isFiniteSymmGenSet_intProdSymmGenSet : IsFiniteSymmGenSet intProdSymmGenSet := by
  refine ⟨?_, mem_intProdSymmGenSet_iff.mpr (Or.inl rfl), ?_, ?_⟩
  · rw [intProdSymmGenSet_def]
    exact ((((Set.finite_singleton _).insert _).insert _).insert _).insert _
  · ext x
    have hneg : ∀ a b : ℤ, (Multiplicative.ofAdd (a, b))⁻¹ = Multiplicative.ofAdd (-a, -b) :=
      fun _ _ ↦ rfl
    simp only [Set.mem_inv, mem_intProdSymmGenSet_iff]; constructor
    · rintro (h | h | h | h | h) <;>
        have hx : x = x⁻¹⁻¹ := (inv_inv x).symm <;> rw [hx, h, hneg] <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> rw [hneg] <;> simp
  · rw [eq_top_iff]; intro x _
    rw [show x = Multiplicative.ofAdd (1, 0) ^ (Multiplicative.toAdd x).1 *
        Multiplicative.ofAdd (0, 1) ^ (Multiplicative.toAdd x).2 from
      Multiplicative.toAdd.injective (by simp [toAdd_mul, toAdd_zpow, Prod.smul_mk])]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)

private lemma mem_cayleyBall_intProdSymmGenSet_iff (n : ℕ) (x : Multiplicative (ℤ × ℤ)) :
    x ∈ cayleyBall intProdSymmGenSet n ↔
      (Multiplicative.toAdd x).1.natAbs + (Multiplicative.toAdd x).2.natAbs ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [cayleyBall_zero, Set.mem_singleton_iff, Nat.le_zero, Nat.add_eq_zero_iff,
      Int.natAbs_eq_zero, Int.natAbs_eq_zero]
    exact ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ Multiplicative.toAdd.injective (Prod.ext h1 h2)⟩
  | succ n ih =>
    rw [cayleyBall_succ]; constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      have ha' := (ih a).mp ha; rw [mem_intProdSymmGenSet_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add] <;> omega
    · intro hx
      let a := (Multiplicative.toAdd x).1; let b := (Multiplicative.toAdd x).2
      have step : ∀ p q : ℤ × ℤ, p.1.natAbs + p.2.natAbs ≤ n →
          Multiplicative.ofAdd q ∈ intProdSymmGenSet → p.1 + q.1 = a → p.2 + q.2 = b →
          x ∈ cayleyBall intProdSymmGenSet n * intProdSymmGenSet :=
        fun p q hp hq h1 h2 ↦ ⟨Multiplicative.ofAdd p, (ih _).mpr hp, Multiplicative.ofAdd q, hq,
          Multiplicative.toAdd.injective (Prod.ext h1 h2)⟩
      by_cases hab : a.natAbs + b.natAbs ≤ n
      · exact step (a, b) (0, 0) hab (by simp) (by omega) (by omega)
      · by_cases ha0 : a ≠ 0
        · rcases lt_or_gt_of_ne ha0 with _ | _ <;>
            [exact step (a + 1, b) (-1, 0) (by omega) (by simp) (by omega) (by omega);
             exact step (a - 1, b) (1, 0) (by omega) (by simp) (by omega) (by omega)]
        · have hb0 : b ≠ 0 := by omega
          rcases lt_or_gt_of_ne hb0 with _ | _ <;>
            [exact step (a, b + 1) (0, -1) (by omega) (by simp) (by omega) (by omega);
             exact step (a, b - 1) (0, 1) (by omega) (by simp) (by omega) (by omega)]

/-- Exact $\ell^1$ Manhattan formula for Cayley word length on `Multiplicative (ℤ × ℤ)`. -/
theorem cayleyWordLength_intProdSymmGenSet (x : Multiplicative (ℤ × ℤ)) :
    cayleyWordLength intProdSymmGenSet x =
      (Multiplicative.toAdd x).1.natAbs + (Multiplicative.toAdd x).2.natAbs :=
  le_antisymm (cayleyWordLength_le_of_mem ((mem_cayleyBall_intProdSymmGenSet_iff _ x).mpr le_rfl))
    ((mem_cayleyBall_intProdSymmGenSet_iff _ x).mp
      (isFiniteSymmGenSet_intProdSymmGenSet.mem_cayleyBall_cayleyWordLength x))

end Group

namespace TauCeti

/-- Negative witness: $\mathbb{Z}^2$ (`Multiplicative (ℤ × ℤ)`) is not word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_multiplicative_int_prod :
    ¬ IsWordHyperbolicGroup (Multiplicative (ℤ × ℤ)) := by
  have hS := Group.isFiniteSymmGenSet_intProdSymmGenSet
  let f : EuclideanSpace ℝ (Fin 2) → Multiplicative (ℤ × ℤ) :=
    fun p ↦ Multiplicative.ofAdd (⌊p 0⌋, ⌊p 1⌋)
  refine not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding
    Metric.not_isGromovHyperbolic_euclideanSpace_fin_two hS (L := 2) (C := 2) (f := f)
    ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hdist : @dist (Multiplicative (ℤ × ℤ)) hS.wordMetricSpace.toDist (f x) (f y) =
      |(⌊y 0⌋ : ℝ) - (⌊x 0⌋ : ℝ)| + |(⌊y 1⌋ : ℝ) - (⌊x 1⌋ : ℝ)| := by
    change (Group.cayleyWordDist Group.intProdSymmGenSet (f x) (f y) : ℝ) = _
    rw [Group.cayleyWordDist_def, Group.cayleyWordLength_intProdSymmGenSet]
    simp only [f, toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.neg_mk,
      Nat.cast_add]
    congr 1 <;> (rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; ring_nf)
  have hfl : ∀ r s : ℝ, |r - s| - 1 ≤ |(⌊s⌋ : ℝ) - (⌊r⌋ : ℝ)| ∧
      |(⌊s⌋ : ℝ) - (⌊r⌋ : ℝ)| ≤ |r - s| + 1 := fun r s ↦ by
    have herr : |((⌊s⌋ : ℝ) - (⌊r⌋ : ℝ)) - (s - r)| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.floor_le r, Int.lt_floor_add_one r, Int.floor_le s, Int.lt_floor_add_one s],
       by linarith [Int.floor_le r, Int.lt_floor_add_one r, Int.floor_le s, Int.lt_floor_add_one s]⟩
    have hrev := abs_abs_sub_abs_le_abs_sub ((⌊s⌋ : ℝ) - (⌊r⌋ : ℝ)) (s - r)
    rw [abs_sub_comm s r] at hrev
    have hle := abs_le.mp (hrev.trans herr); exact ⟨by linarith, by linarith⟩
  have hsq : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hcoord : ∀ i : Fin 2, |x i - y i| ≤ dist x y := fun i ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, hsq]
    fin_cases i
    · change (x 0 - y 0) ^ 2 ≤ _; linarith [sq_nonneg (x 1 - y 1)]
    · change (x 1 - y 1) ^ 2 ≤ _; linarith [sq_nonneg (x 0 - y 0)]
  have hsum : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [← sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), hsq]
    nlinarith [sq_abs (x 0 - y 0), sq_abs (x 1 - y 1), abs_nonneg (x 0 - y 0),
      abs_nonneg (x 1 - y 1)]
  have hfl0 := hfl (x 0) (y 0); have hfl1 := hfl (x 1) (y 1)
  have h0_le := hcoord 0; have h1_le := hcoord 1
  rw [hdist]; exact ⟨by linarith [dist_nonneg (x := x) (y := y)], by linarith⟩

/-- Negative witness: `Multiplicative ℤ × Multiplicative ℤ` is not word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_prod_multiplicative_int :
    ¬ IsWordHyperbolicGroup (Multiplicative ℤ × Multiplicative ℤ) := by
  let e : Multiplicative (ℤ × ℤ) ≃* Multiplicative ℤ × Multiplicative ℤ :=
    { toFun := fun x ↦ (.ofAdd (Multiplicative.toAdd x).1, .ofAdd (Multiplicative.toAdd x).2),
      invFun := fun p ↦ .ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by ext <;> simp,
      map_mul' := fun _ _ ↦ by ext <;> simp }
  exact mt e.isWordHyperbolicGroup_iff.mpr not_isWordHyperbolicGroup_multiplicative_int_prod

end TauCeti
