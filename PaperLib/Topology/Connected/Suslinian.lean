module

public import PaperLib.Topology.Connected.TopologicalGraph
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.Topology.Hyperspace.ConnectedLimits
import PaperLib.Topology.Hyperspace.Polish
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.ConnectedComponents

/-!
# Suslinian Spaces, the Subcontinuum Hyperspace, and Kato's Transfinite Characterization

This module develops the Vietoris and Hausdorff-metric hyperspace `TopologicalSpace.Subcontinuum X`
of subcontinua of a topological space `X`, compact-Hausdorff boundary bumping and open-collar
continuum extraction, compact metric clustering, lower box-counting dimension and uniform-scale
pairwise-disjoint subcontinua inside nondegenerate continua, Suslinian topological spaces
(`TopologicalSpace.IsSuslinian`), and Kato's transfinite hyperspace characterization of Suslinian
compact metric spaces.

## Main declarations

- `TopologicalSpace.Subcontinuum`: the hyperspace of nonempty compact connected subsets of `X`,
  equipped with `SetLike`, the induced Vietoris topology, `MetricSpace` via `Metric.hausdorffDist`
  (whose underlying topology is definitionally the induced Vietoris topology), diameter attainment
  and Lipschitz continuity (`Subcontinuum.exists_mem_dist_eq_diam`,
  `Subcontinuum.abs_diam_sub_diam_le`, `Subcontinuum.continuous_diam`), continuous pushforwards
  (`Subcontinuum.map`, `Subcontinuum.mapHomeomorph`), and continuous scalar actions.
- `TopologicalSpace.exists_mem_sdiff_connectedComponentIn_of_isClosed`,
  `TopologicalSpace.exists_mem_frontier_connectedComponentIn_closure`,
  `TopologicalSpace.IsContinuum.exists_subcontinuum_inter_frontier`,
  `TopologicalSpace.Subcontinuum.exists_subcontinuum_inter_frontier`: compact-Hausdorff boundary
  bumping, Nadler's boundary bumping theorem, and Kato's open-collar subcontinuum extraction.
- `Metric.exists_strictMono_ball_clustering`: uniform length bound on finite tuples in compact
  pseudometric spaces guaranteeing strictly monotone `ε`-clustered subtuples.
- `Metric.one_le_dimH_of_isContinuum_nontrivial`,
  `Metric.one_le_lowerBoxDim_of_isContinuum_nontrivial`, `Metric.one_le_lowerBoxDim_univ`,
  `TopologicalSpace.Subcontinuum.exists_pairwiseDisjoint_diam_ge_of_nontrivial`,
  `Metric.exists_pairwiseDisjoint_subcontinua_diam_ge`: dimension lower bound `1` and uniform-scale
  families of `> 1 / √ε` pairwise-disjoint subcontinua of diameter `≥ ε / 3`.
- `TopologicalSpace.IsSuslinian`, `TopologicalSpace.IsTopologicalGraph.isSuslinian`,
  `TopologicalSpace.isTopologicalGraph_addCircle`,
  `TopologicalSpace.not_isSuslinian_prod_of_nontrivial`: Suslinian spaces, permanence under
  embeddings and homeomorphisms, topological-graph and circle witnesses, and non-Suslinian product
  continua.
- `TopologicalSpace.Subcontinuum.katoDerived`, `TopologicalSpace.Subcontinuum.katoSeq`,
  `TopologicalSpace.isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty`: Kato's derived operator,
  transfinite sequence, group equivariance, countable-ordinal stabilization, Cantor binary-tree
  embedding, and characterization of Suslinian compact metric spaces.

## References

* Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu, *The nonexistence of expansive actions on
  Suslinian continua by groups of subexponential growth*, arXiv:2104.06156 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal Pointwise

universe u

/-! ### Part 1: The Subcontinuum Hyperspace `TopologicalSpace.Subcontinuum` -/

namespace TopologicalSpace

/-- The hyperspace of subcontinua (nonempty compact connected subsets) of a topological space
`X`. -/
@[ext]
structure Subcontinuum (X : Type*) [TopologicalSpace X] where
  /-- The underlying nonempty compact subset of `X`. -/
  toNonemptyCompacts : NonemptyCompacts X
  /-- Connectedness of the underlying subset of `X`. -/
  isConnected' : IsConnected (toNonemptyCompacts : Set X)

namespace Subcontinuum

section Topological

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Coercion of a subcontinuum to its underlying subset of `X`. -/
instance instSetLike : SetLike (Subcontinuum X) X where
  coe A := (A.toNonemptyCompacts : Set X)
  coe_injective _ _ h := Subcontinuum.ext (NonemptyCompacts.ext h)

/-- Inclusion order on `Subcontinuum X` inherited from `Set X`. -/
instance instPartialOrder : PartialOrder (Subcontinuum X) := .ofSetLike (Subcontinuum X)

/-- The forgetful map `Subcontinuum.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective : Injective (toNonemptyCompacts (X := X)) :=
  fun _ _ h ↦ Subcontinuum.ext h

@[simp, grind =]
theorem coe_toNonemptyCompacts (A : Subcontinuum X) :
    (A.toNonemptyCompacts : Set X) = (A : Set X) := rfl

@[simp, grind =]
theorem mem_toNonemptyCompacts {A : Subcontinuum X} {x : X} :
    x ∈ A.toNonemptyCompacts ↔ x ∈ A := Iff.rfl

@[simp, grind =]
theorem coe_mk (K : NonemptyCompacts X) (hK : IsConnected (K : Set X)) :
    ((⟨K, hK⟩ : Subcontinuum X) : Set X) = (K : Set X) := rfl

@[simp]
theorem mem_mk {K : NonemptyCompacts X} {hK : IsConnected (K : Set X)} {x : X} :
    x ∈ (⟨K, hK⟩ : Subcontinuum X) ↔ x ∈ K := Iff.rfl

/-- Every element of `Subcontinuum X` is nonempty as a subset of `X`. -/
protected theorem nonempty (A : Subcontinuum X) : (A : Set X).Nonempty :=
  A.toNonemptyCompacts.nonempty

/-- Every element of `Subcontinuum X` is compact as a subset of `X`. -/
protected theorem isCompact (A : Subcontinuum X) : IsCompact (A : Set X) :=
  A.toNonemptyCompacts.isCompact

/-- Every element of `Subcontinuum X` is connected as a subset of `X`. -/
protected theorem isConnected (A : Subcontinuum X) : IsConnected (A : Set X) := A.isConnected'

/-- Every element of `Subcontinuum X` is preconnected as a subset of `X`. -/
protected theorem isPreconnected (A : Subcontinuum X) : IsPreconnected (A : Set X) :=
  A.isConnected.isPreconnected

/-- Every element of `Subcontinuum X` satisfies `TopologicalSpace.IsContinuum`. -/
theorem isContinuum (A : Subcontinuum X) : IsContinuum (A : Set X) :=
  ⟨A.nonempty, A.isCompact, A.isConnected⟩

/-- In a Hausdorff space `X`, every element of `Subcontinuum X` is closed. -/
protected theorem isClosed [T2Space X] (A : Subcontinuum X) : IsClosed (A : Set X) :=
  A.isCompact.isClosed

/-- Bundle a subset `A : Set X` satisfying `IsContinuum A` as an element of `Subcontinuum X`. -/
def ofIsContinuum {A : Set X} (hA : IsContinuum A) : Subcontinuum X :=
  ⟨⟨⟨A, hA.isCompact⟩, hA.nonempty⟩, hA.isConnected⟩

lemma ofIsContinuum_def {A : Set X} (hA : IsContinuum A) :
    ofIsContinuum hA = ⟨⟨⟨A, hA.isCompact⟩, hA.nonempty⟩, hA.isConnected⟩ := rfl

@[simp, grind =]
theorem coe_ofIsContinuum {A : Set X} (hA : IsContinuum A) :
    (ofIsContinuum hA : Set X) = A := rfl

@[simp]
theorem mem_ofIsContinuum {A : Set X} {hA : IsContinuum A} {x : X} :
    x ∈ ofIsContinuum hA ↔ x ∈ A := Iff.rfl

/-- The singleton subcontinuum `{x}` associated with a point `x : X`. -/
def singleton (x : X) : Subcontinuum X := ⟨{x}, by simpa using isConnected_singleton⟩

lemma singleton_def (x : X) : singleton x = ⟨{x}, by simpa using isConnected_singleton⟩ := rfl

@[simp, grind =]
theorem coe_singleton (x : X) : (singleton x : Set X) = {x} := rfl

@[simp]
theorem toNonemptyCompacts_singleton (x : X) : (singleton x).toNonemptyCompacts = {x} := rfl

@[simp]
theorem mem_singleton_iff {x y : X} : y ∈ singleton x ↔ y = x := Set.mem_singleton_iff

/-- `Subcontinuum.singleton` is injective. -/
theorem singleton_injective : Injective (singleton (X := X)) := fun _ _ h ↦ by
  simpa using congrArg (SetLike.coe : Subcontinuum X → Set X) h

/-- The whole space `Set.univ` bundled as a subcontinuum of a compact connected space `X`. -/
def univ [CompactSpace X] [ConnectedSpace X] : Subcontinuum X := ofIsContinuum isContinuum_univ

lemma univ_def [CompactSpace X] [ConnectedSpace X] :
    (univ : Subcontinuum X) = ofIsContinuum isContinuum_univ := rfl

@[simp, grind =]
theorem coe_univ [CompactSpace X] [ConnectedSpace X] :
    ((univ : Subcontinuum X) : Set X) = Set.univ := rfl

@[simp]
theorem mem_univ [CompactSpace X] [ConnectedSpace X] (x : X) :
    x ∈ (univ : Subcontinuum X) := trivial

/-- If `X` is nonempty, then `Subcontinuum X` is nonempty via singleton subcontinua. -/
instance instNonempty [Nonempty X] : Nonempty (Subcontinuum X) := ‹Nonempty X›.map singleton

@[simp]
theorem range_toNonemptyCompacts :
    range (toNonemptyCompacts (X := X)) = {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  ext K; exact ⟨by rintro ⟨A, rfl⟩; exact A.isConnected, fun hK ↦ ⟨⟨K, hK⟩, rfl⟩⟩

/-- The Vietoris topology on `Subcontinuum X`, induced from `NonemptyCompacts X`. -/
instance instTopologicalSpace : TopologicalSpace (Subcontinuum X) :=
  TopologicalSpace.induced toNonemptyCompacts inferInstance

/-- `Subcontinuum.toNonemptyCompacts` is a topological embedding for the Vietoris topology. -/
@[fun_prop]
theorem isEmbedding_toNonemptyCompacts : Topology.IsEmbedding (toNonemptyCompacts (X := X)) :=
  ⟨⟨rfl⟩, toNonemptyCompacts_injective⟩

/-- `Subcontinuum.toNonemptyCompacts` is continuous. -/
@[fun_prop]
theorem continuous_toNonemptyCompacts : Continuous (toNonemptyCompacts (X := X)) :=
  isEmbedding_toNonemptyCompacts.continuous

/-- In a Hausdorff space `X`, `Subcontinuum.toNonemptyCompacts` is a closed embedding into
`NonemptyCompacts X`. -/
@[fun_prop]
theorem isClosedEmbedding_toNonemptyCompacts [T2Space X] :
    Topology.IsClosedEmbedding (toNonemptyCompacts (X := X)) where
  __ := isEmbedding_toNonemptyCompacts
  isClosed_range := by
    rw [range_toNonemptyCompacts]
    exact NonemptyCompacts.isClosed_setOf_isConnected

/-- `Subcontinuum.singleton` is a topological embedding `X → Subcontinuum X`. -/
@[fun_prop]
theorem isEmbedding_singleton : Topology.IsEmbedding (singleton (X := X)) :=
  isEmbedding_toNonemptyCompacts.of_comp_iff.mp NonemptyCompacts.isEmbedding_singleton

/-- `Subcontinuum.singleton` is continuous. -/
@[fun_prop]
theorem continuous_singleton : Continuous (singleton (X := X)) := isEmbedding_singleton.continuous

/-- If `X` is Hausdorff, then `Subcontinuum X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (Subcontinuum X) :=
  isEmbedding_toNonemptyCompacts.t2Space

/-- If `X` is compact and Hausdorff, then `Subcontinuum X` is compact. -/
instance instCompactSpace [CompactSpace X] [T2Space X] : CompactSpace (Subcontinuum X) :=
  isClosedEmbedding_toNonemptyCompacts.compactSpace

/-- If `X` is second-countable, then `Subcontinuum X` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (Subcontinuum X) :=
  isEmbedding_toNonemptyCompacts.secondCountableTopology

/-- If `X` is metrizable, then `Subcontinuum X` is metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] : MetrizableSpace (Subcontinuum X) :=
  isEmbedding_toNonemptyCompacts.metrizableSpace

/-- Pushforward of subcontinua along `f : C(X, Y)` as a continuous map on `Subcontinuum`. -/
def map (f : C(X, Y)) : C(Subcontinuum X, Subcontinuum Y) where
  toFun A := ⟨A.toNonemptyCompacts.map f f.continuous,
    A.isConnected.image f f.continuous.continuousOn⟩
  continuous_toFun := isEmbedding_toNonemptyCompacts.continuous_iff.mpr
    (f.continuous.nonemptyCompacts_map.comp continuous_toNonemptyCompacts)

lemma map_def (f : C(X, Y)) (A : Subcontinuum X) :
    map f A = ⟨A.toNonemptyCompacts.map f f.continuous,
      A.isConnected.image f f.continuous.continuousOn⟩ := rfl

@[simp, grind =]
theorem coe_map (f : C(X, Y)) (A : Subcontinuum X) : (map f A : Set Y) = f '' (A : Set X) := rfl

@[simp]
theorem toNonemptyCompacts_map (f : C(X, Y)) (A : Subcontinuum X) :
    (map f A).toNonemptyCompacts = A.toNonemptyCompacts.map f f.continuous := rfl

/-- Functorial identity law for `Subcontinuum.map`. -/
@[simp]
theorem map_id : map (ContinuousMap.id X) = ContinuousMap.id (Subcontinuum X) := by ext A x; simp

/-- Functorial composition law for `Subcontinuum.map`. -/
@[simp]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) := by
  ext A z; simp [Set.image_image]

@[simp]
theorem map_singleton (f : C(X, Y)) (x : X) : map f (singleton x) = singleton (f x) := by
  ext y; simp

/-- Homeomorphism of subcontinuum hyperspaces induced by a homeomorphism `e : X ≃ₜ Y`. -/
def mapHomeomorph (e : X ≃ₜ Y) : Subcontinuum X ≃ₜ Subcontinuum Y where
  toFun := map e.toContinuousMap
  invFun := map e.symm.toContinuousMap
  left_inv A := by ext x; simp [Set.mem_image]
  right_inv B := by ext y; simp [Set.mem_image]
  continuous_toFun := (map e.toContinuousMap).continuous
  continuous_invFun := (map e.symm.toContinuousMap).continuous

lemma mapHomeomorph_def (e : X ≃ₜ Y) :
    (mapHomeomorph e : Subcontinuum X → Subcontinuum Y) = map e.toContinuousMap := rfl

@[simp]
theorem mapHomeomorph_apply (e : X ≃ₜ Y) (A : Subcontinuum X) :
    mapHomeomorph e A = map e.toContinuousMap A := rfl

@[simp]
theorem mapHomeomorph_symm_apply (e : X ≃ₜ Y) (B : Subcontinuum Y) :
    (mapHomeomorph e).symm B = map e.symm.toContinuousMap B := rfl

theorem mapHomeomorph_symm (e : X ≃ₜ Y) : (mapHomeomorph e).symm = mapHomeomorph e.symm := rfl

section MulAction

variable {G : Type*} [Monoid G] [MulAction G X] [ContinuousConstSMul G X]

/-- Induced `MulAction` of a monoid `G` acting continuously on `X` upon `Subcontinuum X`. -/
instance instMulAction : MulAction G (Subcontinuum X) where
  smul g A := map ⟨fun x ↦ g • x, continuous_const_smul g⟩ A
  one_smul A := SetLike.ext' (by change ((1 : G) • ·) '' (A : Set X) = (A : Set X); simp)
  mul_smul g₁ g₂ A := SetLike.ext' <| by
    change ((g₁ * g₂) • ·) '' (A : Set X) = (g₁ • ·) '' ((g₂ • ·) '' (A : Set X))
    rw [Set.image_smul, Set.image_smul, Set.image_smul, mul_smul]

/-- Continuous constant scalar multiplications for the `G`-action on `Subcontinuum X`. -/
instance instContinuousConstSMul : ContinuousConstSMul G (Subcontinuum X) where
  continuous_const_smul g := (map ⟨fun x ↦ g • x, continuous_const_smul g⟩).continuous

@[simp, grind =]
theorem coe_smul (g : G) (A : Subcontinuum X) :
    ((g • A : Subcontinuum X) : Set X) = g • (A : Set X) := Set.image_smul.symm

end MulAction

section GroupAction

@[simp]
theorem mem_smul_iff {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    {g : G} {A : Subcontinuum X} {x : X} : x ∈ g • A ↔ g⁻¹ • x ∈ A := by
  rw [← SetLike.mem_coe, coe_smul, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]

end GroupAction

end Topological

section Metric

variable {X : Type*} [MetricSpace X]

/-- The Hausdorff metric on `Subcontinuum X`, pulled back along `toNonemptyCompacts` via
`Topology.IsEmbedding.comapMetricSpace` so its induced topology is definitionally equal to the
Vietoris topology `Subcontinuum.instTopologicalSpace`. -/
noncomputable instance instMetricSpace : MetricSpace (Subcontinuum X) :=
  isEmbedding_toNonemptyCompacts.comapMetricSpace toNonemptyCompacts

/-- Distance in `Subcontinuum X` equals `Metric.hausdorffDist` between the underlying sets. -/
@[simp, grind =]
theorem dist_eq (A B : Subcontinuum X) :
    dist A B = Metric.hausdorffDist (A : Set X) (B : Set X) := rfl

/-- `Subcontinuum.toNonemptyCompacts` is an isometry. -/
theorem isometry_toNonemptyCompacts : Isometry (toNonemptyCompacts (X := X)) := fun _ _ ↦ rfl

/-- Over a complete metric space `X`, `Subcontinuum X` is complete under the Hausdorff metric. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (Subcontinuum X) :=
  isometry_toNonemptyCompacts.isUniformEmbedding.completeSpace
    isClosedEmbedding_toNonemptyCompacts.isClosed_range.isComplete

/-- Every subcontinuum `A` of a metric space attains its metric diameter at points in `A`. -/
theorem exists_mem_dist_eq_diam (A : Subcontinuum X) :
    ∃ x ∈ (A : Set X), ∃ y ∈ (A : Set X), dist x y = Metric.diam (A : Set X) := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (A.isCompact.prod A.isCompact).exists_isMaxOn
    (A.nonempty.prod A.nonempty) continuous_dist.continuousOn
  refine ⟨x, hx, y, hy, le_antisymm (Metric.dist_le_diam_of_mem A.isCompact.isBounded hx hy) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg fun u hu v hv ↦
    isMaxOn_iff.mp hmax (u, v) ⟨hu, hv⟩

/-- A subcontinuum `A` of a metric space is nontrivial iff its metric diameter is positive. -/
theorem nontrivial_coe_iff_diam_pos {A : Subcontinuum X} :
    (A : Set X).Nontrivial ↔ 0 < Metric.diam (A : Set X) := by
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ (dist_pos.mpr hxy).trans_le
    (Metric.dist_le_diam_of_mem A.isCompact.isBounded hx hy), fun hpos ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hdist⟩ := A.exists_mem_dist_eq_diam
  exact ⟨x, hx, y, hy, dist_pos.mp (hdist.symm ▸ hpos)⟩

private lemma hausdorffEDist_coe_ne_top (A B : Subcontinuum X) :
    Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isCompact.isBounded B.isCompact.isBounded

private lemma diam_le_diam_add_two_mul_dist (A B : Subcontinuum X) :
    Metric.diam (A : Set X) ≤ Metric.diam (B : Set X) + 2 * dist A B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := A.exists_mem_dist_eq_diam
  obtain ⟨x', hx', hxx'⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  obtain ⟨y', hy', hyy'⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty y
  have hx_le : dist x x' ≤ dist A B := hxx' ▸
    Metric.infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_coe_ne_top A B)
  have hy_le : dist y y' ≤ dist A B := hyy' ▸
    Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_coe_ne_top A B)
  have hxy'_le : dist x' y' ≤ Metric.diam (B : Set X) :=
    Metric.dist_le_diam_of_mem B.isCompact.isBounded hx' hy'
  have htri : dist x y ≤ dist x x' + dist x' y' + dist y' y := by
    linarith [dist_triangle x x' y, dist_triangle x' y' y]
  rw [dist_comm y' y] at htri; linarith

/-- If `dist A B < ε` in `Subcontinuum X`, then `Metric.diam A - 2 * ε ≤ Metric.diam B`. -/
theorem diam_sub_two_mul_le_diam_of_dist_lt {A B : Subcontinuum X} {ε : ℝ} (h : dist A B < ε) :
    Metric.diam (A : Set X) - 2 * ε ≤ Metric.diam (B : Set X) := by
  linarith [diam_le_diam_add_two_mul_dist A B]

/-- Metric diameter on `Subcontinuum X` is `2`-Lipschitz with respect to Hausdorff distance. -/
theorem abs_diam_sub_diam_le (A B : Subcontinuum X) :
    |Metric.diam (A : Set X) - Metric.diam (B : Set X)| ≤ 2 * dist A B := by
  rw [abs_sub_le_iff]
  have hBA := diam_le_diam_add_two_mul_dist B A; rw [dist_comm] at hBA
  exact ⟨by linarith [diam_le_diam_add_two_mul_dist A B], by linarith⟩

/-- Bundled `LipschitzWith 2` statement for `Metric.diam` on `Subcontinuum X`. -/
theorem lipschitzWith_diam : LipschitzWith 2 (fun A : Subcontinuum X ↦ Metric.diam (A : Set X)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by simpa [Real.dist_eq] using abs_diam_sub_diam_le A B

/-- Metric diameter `A ↦ Metric.diam (A : Set X)` is continuous on `Subcontinuum X`. -/
@[fun_prop]
theorem continuous_diam : Continuous (fun A : Subcontinuum X ↦ Metric.diam (A : Set X)) :=
  lipschitzWith_diam.continuous

private lemma exists_pos_disjoint_of_dist_le {B₀ B₁ : Subcontinuum X}
    (hdisj : Disjoint (B₀ : Set X) (B₁ : Set X)) :
    ∃ η > 0, ∀ C₀ C₁ : Subcontinuum X,
      dist B₀ C₀ ≤ η → dist B₁ C₁ ≤ η → Disjoint (C₀ : Set X) (C₁ : Set X) := by
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (B₀.isCompact.prod B₁.isCompact).exists_isMinOn
    (B₀.nonempty.prod B₁.nonempty) continuous_dist.continuousOn
  have hδ : 0 < dist x₀ y₀ := dist_pos.mpr fun h ↦ Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  refine ⟨dist x₀ y₀ / 3, by positivity, fun C₀ C₁ h₀ h₁ ↦ Set.disjoint_left.mpr fun z hz₀ hz₁ ↦ ?_⟩
  obtain ⟨x, hx, hzx⟩ := B₀.isCompact.exists_infDist_eq_dist B₀.nonempty z
  obtain ⟨y, hy, hzy⟩ := B₁.isCompact.exists_infDist_eq_dist B₁.nonempty z
  have hzx_le : dist z x ≤ dist B₀ C₀ := by
    rw [← hzx, dist_comm B₀ C₀, dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hz₀ (hausdorffEDist_coe_ne_top C₀ B₀)
  have hzy_le : dist z y ≤ dist B₁ C₁ := by
    rw [← hzy, dist_comm B₁ C₁, dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hz₁ (hausdorffEDist_coe_ne_top C₁ B₁)
  have hxy_ge : dist x₀ y₀ ≤ dist x y := isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri; linarith

end Metric

end Subcontinuum

/-! ### Part 2: Boundary Bumping, Open-Collar Continuum Extraction, and Metric Clustering -/

section BoundaryBumping

variable {X : Type*} [TopologicalSpace X]

/-- **General compact-Hausdorff boundary bumping**: in a compact Hausdorff space `X`, let `K` be a
closed connected subset, `U` be an open subset, and `F` be a closed subset with `U ⊆ F`. If
`x₀ ∈ K ∩ U` and `¬ K ⊆ U`, then the connected component of `x₀` in `K ∩ F` meets `F \ U`. -/
theorem exists_mem_sdiff_connectedComponentIn_of_isClosed [CompactSpace X] [T2Space X]
    {K U F : Set X} (hK_cl : IsClosed K) (hK_conn : IsConnected K)
    (hU : IsOpen U) (hF : IsClosed F) (hUF : U ⊆ F)
    {x₀ : X} (hx₀ : x₀ ∈ K ∩ U) (hnot : ¬ K ⊆ U) :
    (connectedComponentIn (K ∩ F) x₀ ∩ (F \ U)).Nonempty := by
  by_contra h_empty
  let Y := ↥(K ∩ F)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (hK_cl.inter hF).isCompact
  have hx₀_KF : x₀ ∈ K ∩ F := ⟨hx₀.1, hUF hx₀.2⟩
  let y₀ : Y := ⟨x₀, hx₀_KF⟩
  let B₀ : Set Y := Subtype.val ⁻¹' (F \ U)
  have hdisj_AB : Disjoint (connectedComponent y₀) B₀ :=
    Set.disjoint_left.mpr fun y hyA hyB ↦ h_empty
      ⟨y.val, connectedComponentIn_eq_image hx₀_KF ▸ mem_image_of_mem Subtype.val hyA, hyB⟩
  obtain ⟨K_A, K_B, hK_A, hK_B, hdisj_KB, hcov_KB, hy₀_KA, hB₀_KB⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed isClosed_connectedComponent
      ((hF.sdiff hU).preimage continuous_subtypeVal) hdisj_AB
      fun y hy ↦ by rw [connectedComponent_eq hy]
  let S : Set X := Subtype.val '' K_A
  have hS_cl : IsClosed S := (hK_A.isClosed.isCompact.image continuous_subtypeVal).isClosed
  have hKB_cl : IsClosed (Subtype.val '' K_B) :=
    (hK_B.isClosed.isCompact.image continuous_subtypeVal).isClosed
  have hS_sub_U : S ⊆ K ∩ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.property.1, by_contra fun hyU ↦ Set.disjoint_left.mp hdisj_KB hy
        (hB₀_KB ⟨y.property.2, hyU⟩)⟩
  have hKS_eq : K \ S = (K \ U) ∪ Subtype.val '' K_B := by
    ext z; refine ⟨fun ⟨hzK, hzS⟩ ↦ ?_, ?_⟩
    · by_cases hzU : z ∈ U
      · have hzY : (⟨z, hzK, hUF hzU⟩ : Y) ∈ K_A ∪ K_B := hcov_KB ▸ mem_univ _
        exact Or.inr ⟨⟨z, hzK, hUF hzU⟩, hzY.resolve_left fun hzA ↦ hzS ⟨_, hzA, rfl⟩, rfl⟩
      · exact Or.inl ⟨hzK, hzU⟩
    · rintro (⟨hzK, hzU⟩ | ⟨y, hyB, rfl⟩)
      · exact ⟨hzK, fun hzS ↦ hzU (hS_sub_U hzS).2⟩
      · exact ⟨y.property.1, fun ⟨y', hy'A, hy'eq⟩ ↦
          Set.disjoint_left.mp hdisj_KB hy'A (Subtype.ext hy'eq ▸ hyB)⟩
  have hKS_cl : IsClosed (K \ S) := hKS_eq ▸ (hK_cl.sdiff hU).union hKB_cl
  obtain ⟨w, hwK, hwU⟩ : ∃ w ∈ K, w ∉ U := not_subset.mp hnot
  have hx₀_S : x₀ ∈ S := ⟨y₀, hy₀_KA mem_connectedComponent, rfl⟩
  obtain ⟨z, hzK, hz1, hz2⟩ := hK_conn.isPreconnected (K \ S)ᶜ Sᶜ
    hKS_cl.isOpen_compl hS_cl.isOpen_compl
    (fun z _ ↦ by_cases (fun h : z ∈ S ↦ Or.inl fun hks ↦ hks.2 h) Or.inr)
    ⟨x₀, hx₀.1, fun hks ↦ hks.2 hx₀_S⟩ ⟨w, hwK, fun hwS ↦ hwU (hS_sub_U hwS).2⟩
  exact hz1 ⟨hzK, hz2⟩

/-- **Nadler's boundary bumping theorem**: in a compact connected Hausdorff space `X`, if `U` is a
proper open subset of `X` and `x ∈ closure U`, then the connected component of `x` in `closure U`
meets `frontier U`. -/
theorem exists_mem_frontier_connectedComponentIn_closure [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {U : Set X} (hU : IsOpen U) (hU_univ : U ≠ Set.univ)
    {x : X} (hx : x ∈ closure U) :
    (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  rw [frontier, hU.interior_eq]
  by_cases hxU : x ∈ U
  · simpa only [univ_inter] using exists_mem_sdiff_connectedComponentIn_of_isClosed
      isClosed_univ isConnected_univ hU isClosed_closure subset_closure ⟨mem_univ x, hxU⟩
      (fun hsub ↦ hU_univ (univ_subset_iff.mp hsub))
  · exact ⟨x, mem_connectedComponentIn hx, hx, hxU⟩

/-- **Open-collar subcontinuum extraction**: in a Hausdorff space `X`, let `U` be an open set and
`V` be a subset with `closure V ⊆ U`. For any continuum `A ⊆ X` meeting both `V` and
`(closure U)ᶜ`, there exists a nontrivial continuum `B ⊆ A ∩ closure U` meeting both `V` and
`frontier U`. -/
theorem IsContinuum.exists_subcontinuum_inter_frontier [T2Space X]
    {U V A : Set X} (hU : IsOpen U) (hVU : closure V ⊆ U) (hA : IsContinuum A)
    (hAV : (A ∩ V).Nonempty) (hAU : (A \ closure U).Nonempty) :
    ∃ B : Set X, IsContinuum B ∧ B.Nontrivial ∧ B ⊆ A ∩ closure U ∧
      (B ∩ V).Nonempty ∧ (B ∩ frontier U).Nonempty := by
  let Y := ↥A
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hA.isCompact
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hA.isConnected
  obtain ⟨x₀, hx₀A, hx₀V⟩ := hAV
  obtain ⟨z₀, hz₀A, hz₀cl⟩ := hAU
  have hx₀U : x₀ ∈ U := hVU (subset_closure hx₀V)
  let U' : Set Y := Subtype.val ⁻¹' U
  let F' : Set Y := Subtype.val ⁻¹' closure U
  have hF' : IsClosed F' := isClosed_closure.preimage continuous_subtypeVal
  let y₀ : Y := ⟨x₀, hx₀A⟩
  obtain ⟨w, hwC, hwdiff⟩ := exists_mem_sdiff_connectedComponentIn_of_isClosed
    isClosed_univ isConnected_univ (hU.preimage continuous_subtypeVal) hF'
    (preimage_mono subset_closure) ⟨mem_univ y₀, hx₀U⟩
    (fun hsub ↦ hz₀cl (subset_closure (hsub (mem_univ (⟨z₀, hz₀A⟩ : Y)))))
  rw [univ_inter] at hwC
  have hy₀F' : y₀ ∈ F' := subset_closure hx₀U
  let C' : Set Y := connectedComponentIn F' y₀
  have hC'_cont : IsContinuum C' :=
    ⟨⟨y₀, mem_connectedComponentIn hy₀F'⟩, hF'.connectedComponentIn.isCompact,
      isConnected_connectedComponentIn_iff.mpr hy₀F'⟩
  let B : Set X := Subtype.val '' C'
  have hx₀B : x₀ ∈ B := ⟨y₀, mem_connectedComponentIn hy₀F', rfl⟩
  have hwB : w.val ∈ B := ⟨w, hwC, rfl⟩
  have hw_fr : w.val ∈ frontier U := by rw [frontier, hU.interior_eq]; exact hwdiff
  exact ⟨B, hC'_cont.image continuous_subtypeVal.continuousOn,
    ⟨x₀, hx₀B, w.val, hwB, fun heq ↦ hwdiff.2 (show w.val ∈ U from heq ▸ hx₀U)⟩,
    by rintro _ ⟨u, hu, rfl⟩; exact ⟨u.property, connectedComponentIn_subset F' y₀ hu⟩,
    ⟨x₀, hx₀B, hx₀V⟩, ⟨w.val, hwB, hw_fr⟩⟩

/-- Hyperspace form of `IsContinuum.exists_subcontinuum_inter_frontier` returning an element of
`Subcontinuum X`. -/
theorem Subcontinuum.exists_subcontinuum_inter_frontier [T2Space X]
    {U V : Set X} (hU : IsOpen U) (hVU : closure V ⊆ U) (A : Subcontinuum X)
    (hAV : ((A : Set X) ∩ V).Nonempty) (hAU : ((A : Set X) \ closure U).Nonempty) :
    ∃ B : Subcontinuum X, (B : Set X).Nontrivial ∧ (B : Set X) ⊆ (A : Set X) ∩ closure U ∧
      ((B : Set X) ∩ V).Nonempty ∧ ((B : Set X) ∩ frontier U).Nonempty := by
  obtain ⟨B, hB, hnt, hsub, hBV, hBfr⟩ :=
    A.isContinuum.exists_subcontinuum_inter_frontier hU hVU hAV hAU
  exact ⟨Subcontinuum.ofIsContinuum hB, hnt, hsub, hBV, hBfr⟩

end BoundaryBumping

end TopologicalSpace

namespace Metric

section ClusteringAndDimension

/-- **Compact metric clustering lemma**: in any compact pseudometric space `Y`, for every `ε > 0`
and `k > 0`, there exists `n ≥ k` such that every `n`-tuple `y : Fin n → Y` admits a center `y₀ : Y`
and a strictly monotone `φ : Fin k → Fin n` with `dist y₀ (y (φ j)) < ε` for all `j : Fin k`. -/
theorem exists_strictMono_ball_clustering {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, k ≤ n ∧ ∀ y : Fin n → Y,
      ∃ (y₀ : Y) (φ : Fin k → Fin n), StrictMono φ ∧ ∀ j : Fin k, dist y₀ (y (φ j)) < ε := by
  classical
  by_cases hY : Nonempty Y
  · obtain ⟨z₀⟩ := hY
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : Y ↦ ball z ε)
      (fun _ ↦ isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self hε⟩)
    obtain ⟨z₁, hz₁t, -⟩ := mem_iUnion₂.mp (ht_cov (mem_univ z₀))
    have hm_pos : 0 < t.card := Finset.card_pos.mpr ⟨z₁, hz₁t⟩
    let n : ℕ := t.card * (k - 1) + 1
    have hkn : k ≤ n := by
      have := Nat.mul_le_mul_right (k - 1) hm_pos; omega
    refine ⟨n, hkn, fun y ↦ ?_⟩
    have hex_c : ∀ i : Fin n, ∃ c ∈ t, dist c (y i) < ε := fun i ↦ by
      obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.mp (ht_cov (mem_univ (y i)))
      exact ⟨c, hct, by simpa [mem_ball, dist_comm] using hyc⟩
    choose c hc_mem hc_dist using hex_c
    have hcard_lt : t.card * (k - 1) < (Finset.univ : Finset (Fin n)).card := by simp [n]
    obtain ⟨y₀, -, hfib_gt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i _ ↦ hc_mem i) hcard_lt
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c i = y₀)
    have hk_le_S : k ≤ S.card := by change k - 1 < S.card at hfib_gt; omega
    let e := S.orderEmbOfFin rfl
    refine ⟨y₀, fun j ↦ e (Fin.castLE hk_le_S j),
      e.strictMono.comp (Fin.castLEOrderEmb hk_le_S).strictMono, fun j ↦ ?_⟩
    have hc_eq : c (e (Fin.castLE hk_le_S j)) = y₀ :=
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl _)).2
    simpa [hc_eq] using hc_dist (e (Fin.castLE hk_le_S j))
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    exact ⟨k, le_rfl, fun y ↦ (IsEmpty.false (y ⟨0, hk⟩)).elim⟩

/-- Every nontrivial continuum `A` in a metric space has Hausdorff dimension at least `1`. -/
theorem one_le_dimH_of_isContinuum_nontrivial {X : Type*} [MetricSpace X] {A : Set X}
    (hA : TopologicalSpace.IsContinuum A) (hnt : A.Nontrivial) : 1 ≤ dimH A := by
  obtain ⟨p, hpA, q, hqA, hpq⟩ := hnt
  set Δ : ℝ := dist p q
  have hΔ : 0 < Δ := dist_pos.mpr hpq
  let f : X → ℝ := dist p
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [f, Real.dist_eq, one_mul, dist_comm p] using abs_dist_sub_le x y p
  have hIcc_sub : Icc 0 Δ ⊆ f '' A :=
    (hA.isPreconnected.image f hf_lip.continuous.continuousOn).ordConnected.out
      ⟨p, hpA, dist_self p⟩ ⟨q, hqA, rfl⟩
  calc
    (1 : ℝ≥0∞) = dimH (Icc (0 : ℝ) Δ) := by rw [← segment_eq_Icc hΔ.le, Real.dimH_segment hΔ.ne]
    _ ≤ dimH (f '' A) := dimH_mono hIcc_sub
    _ ≤ dimH A := hf_lip.dimH_image_le A

/-- Every nontrivial continuum `A` in a metric space has lower box-counting dimension `≥ 1`. -/
theorem one_le_lowerBoxDim_of_isContinuum_nontrivial {X : Type*} [MetricSpace X] {A : Set X}
    (hA : TopologicalSpace.IsContinuum A) (hnt : A.Nontrivial) : 1 ≤ lowerBoxDim A :=
  (one_le_dimH_of_isContinuum_nontrivial hA hnt).trans (dimH_le_lowerBoxDim A)

/-- Every nontrivial compact connected metric space `X` satisfies
`1 ≤ Metric.lowerBoxDim (Set.univ : Set X)`. -/
theorem one_le_lowerBoxDim_univ {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [Nontrivial X] : 1 ≤ lowerBoxDim (Set.univ : Set X) :=
  one_le_lowerBoxDim_of_isContinuum_nontrivial TopologicalSpace.isContinuum_univ Set.nontrivial_univ

end ClusteringAndDimension

end Metric

namespace TopologicalSpace.Subcontinuum

/-- **Uniform-scale pairwise-disjoint subcontinua**: for any nontrivial subcontinuum `A` of a
metric space `X`, there exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`, `A` contains a finite
family `𝒜` of pairwise-disjoint subcontinua of diameter `≥ ε / 3` with `(𝒜.card : ℝ) > 1 / √ε`. -/
theorem exists_pairwiseDisjoint_diam_ge_of_nontrivial {X : Type*} [MetricSpace X]
    {A : Subcontinuum X} (hA : (A : Set X).Nontrivial) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ 𝒜 : Finset (Subcontinuum X),
        (∀ K ∈ 𝒜, (K : Set X) ⊆ (A : Set X)) ∧ 1 / Real.sqrt ε < (𝒜.card : ℝ) ∧
        (𝒜 : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        ∀ K ∈ 𝒜, ε / 3 ≤ Metric.diam (K : Set X) := by
  classical
  obtain ⟨p, hpA, q, hqA, hpq⟩ := hA
  set Δ : ℝ := dist p q
  have hΔ : 0 < Δ := dist_pos.mpr hpq
  refine ⟨min (Δ ^ 2) Δ, lt_min (pow_pos hΔ 2) hΔ, fun ε ⟨hε, hε_lt⟩ ↦ ?_⟩
  have hε_sq : ε < Δ ^ 2 := hε_lt.trans_le (min_le_left _ _)
  have hε_Δ : ε < Δ := hε_lt.trans_le (min_le_right _ _)
  let N : ℕ := ⌊Δ / ε⌋₊ + 1
  have hN_ge_two : 2 ≤ N := by
    have hone_le : 1 ≤ ⌊Δ / ε⌋₊ := Nat.le_floor (by exact_mod_cast ((one_lt_div hε).mpr hε_Δ).le)
    omega
  have hN_card_gt : 1 / Real.sqrt ε < (N : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsqrt_lt : Real.sqrt ε < Δ :=
      (Real.sqrt_lt_sqrt hε.le hε_sq).trans_eq (Real.sqrt_sq hΔ.le)
    have h1 : 1 / Real.sqrt ε < Δ / ε := by
      rw [div_lt_div_iff₀ hsqrt_pos hε, one_mul]
      exact (Real.mul_self_sqrt hε.le).symm.trans_lt (mul_lt_mul_of_pos_right hsqrt_lt hsqrt_pos)
    exact h1.trans (by dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (Δ / ε))
  have hIcc_sub : Icc 0 Δ ⊆ (dist p) '' (A : Set X) :=
    (A.isPreconnected.image (dist p)
      (continuous_const.dist continuous_id).continuousOn).ordConnected.out
      ⟨p, hpA, dist_self p⟩ ⟨q, hqA, rfl⟩
  have hex_x : ∀ i : Fin N, ∃ x ∈ (A : Set X), dist p x = (i.val : ℝ) * ε := fun i ↦ by
    have hmul_le : (i.val : ℝ) * ε ≤ Δ := (le_div_iff₀ hε).mp <|
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans (Nat.floor_le (by positivity))
    exact hIcc_sub ⟨by positivity, hmul_le⟩
  choose x hxA hpx using hex_x
  have hsep : ∀ {i j : Fin N}, i ≠ j → ε ≤ dist (x i) (x j) := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hij_le : ((i.val : ℝ) + 1) * ε ≤ (j.val : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hε.le
      have htri := dist_triangle p (x i) (x j); rw [hpx i, hpx j] at htri; linarith
    · have hji_le : ((j.val : ℝ) + 1) * ε ≤ (i.val : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hε.le
      have htri := dist_triangle p (x j) (x i)
      rw [hpx i, hpx j, dist_comm (x j) (x i)] at htri; linarith
  let Y := ↥(A : Set X)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp A.isCompact
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.mp A.isConnected
  let y : Fin N → Y := fun i ↦ ⟨x i, hxA i⟩
  let U : Fin N → Set Y := fun i ↦ Metric.ball (y i) (ε / 3)
  have hU_proper : ∀ i : Fin N, U i ≠ Set.univ := fun i h_univ ↦ by
    obtain ⟨j, hij⟩ : ∃ j : Fin N, i ≠ j := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, hN_ge_two⟩, fun h ↦ absurd ((congrArg Fin.val h).symm.trans hi0) one_ne_zero⟩
      · exact ⟨⟨0, lt_of_lt_of_le zero_lt_two hN_ge_two⟩, fun h ↦ hi0 (congrArg Fin.val h)⟩
    have hyj : y j ∈ U i := h_univ ▸ mem_univ (y j)
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm] at hyj
    linarith [hsep hij]
  have hy_cl : ∀ i : Fin N, y i ∈ closure (U i) :=
    fun i ↦ subset_closure (Metric.mem_ball_self (by positivity))
  let C : Fin N → Set Y := fun i ↦ connectedComponentIn (closure (U i)) (y i)
  have hC_cont : ∀ i : Fin N, IsContinuum (C i) := fun i ↦
    ⟨⟨y i, mem_connectedComponentIn (hy_cl i)⟩, isClosed_closure.connectedComponentIn.isCompact,
      isConnected_connectedComponentIn_iff.mpr (hy_cl i)⟩
  let K : Fin N → Subcontinuum X := fun i ↦
    Subcontinuum.ofIsContinuum ((hC_cont i).image continuous_subtypeVal.continuousOn)
  have hK_sub_ball : ∀ (i : Fin N) {z : X}, z ∈ (K i : Set X) → dist z (x i) ≤ ε / 3 := by
    rintro i _ ⟨u, huC, rfl⟩
    have hu_cb := Metric.closure_ball_subset_closedBall (connectedComponentIn_subset _ _ huC)
    rwa [Metric.mem_closedBall, Subtype.dist_eq] at hu_cb
  have hK_diam : ∀ i : Fin N, ε / 3 ≤ Metric.diam (K i : Set X) := fun i ↦ by
    obtain ⟨z, hzC, hzfr⟩ :=
      exists_mem_frontier_connectedComponentIn_closure Metric.isOpen_ball (hU_proper i) (hy_cl i)
    have hz_notU : z ∉ U i := by rw [frontier, Metric.isOpen_ball.interior_eq] at hzfr; exact hzfr.2
    rw [Metric.mem_ball, Subtype.dist_eq, not_lt] at hz_notU
    exact hz_notU.trans (Metric.dist_le_diam_of_mem (K i).isCompact.isBounded
      ⟨z, hzC, rfl⟩ ⟨y i, mem_connectedComponentIn (hy_cl i), rfl⟩)
  have hK_disj : Pairwise (fun i j ↦ Disjoint (K i : Set X) (K j : Set X)) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
      have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri
      linarith [hK_sub_ball i hzi, hK_sub_ball j hzj, hsep hij]
  have hK_inj : Injective K := fun i j hij ↦ by_contra fun hne ↦ by
    obtain ⟨w, hw⟩ := (K i).nonempty; exact Set.disjoint_left.mp (hK_disj hne) hw (hij ▸ hw)
  refine ⟨Finset.univ.image K, ?_, ?_, ?_, ?_⟩
  · intro L hL; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL; rintro _ ⟨u, -, rfl⟩; exact u.property
  · rwa [Finset.card_image_of_injective _ hK_inj, Finset.card_fin]
  · intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL₁; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hL₂
    exact hK_disj fun hij ↦ hne (congrArg K hij)
  · intro L hL; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL; exact hK_diam i

end TopologicalSpace.Subcontinuum

namespace Metric

/-- Specialization of `Subcontinuum.exists_pairwiseDisjoint_diam_ge_of_nontrivial` to the whole
space of a nontrivial compact connected metric space `X`. -/
theorem exists_pairwiseDisjoint_subcontinua_diam_ge {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [Nontrivial X] :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ 𝒜 : Finset (TopologicalSpace.Subcontinuum X),
        1 / Real.sqrt ε < (𝒜.card : ℝ) ∧
        (𝒜 : Set (TopologicalSpace.Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        ∀ K ∈ 𝒜, ε / 3 ≤ diam (K : Set X) := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    TopologicalSpace.Subcontinuum.exists_pairwiseDisjoint_diam_ge_of_nontrivial
      (A := TopologicalSpace.Subcontinuum.univ (X := X)) Set.nontrivial_univ
  exact ⟨ε₀, hε₀, fun ε hε ↦ let ⟨𝒜, _, hcard, hdisj, hdiam⟩ := h ε hε; ⟨𝒜, hcard, hdisj, hdiam⟩⟩

end Metric

/-! ### Part 3: Suslinian Spaces and Kato's Transfinite Hyperspace Characterization -/

namespace TopologicalSpace

/-- A topological space `X` is *Suslinian* (in the sense of Lelek) if every pairwise-disjoint
collection of nontrivial continua in `X` is countable. -/
class IsSuslinian (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every pairwise-disjoint family of nontrivial continua in `X` is countable. -/
  countable_of_pairwiseDisjoint :
    ∀ ⦃𝒞 : Set (Set X)⦄, (∀ A ∈ 𝒞, IsContinuum A ∧ A.Nontrivial) → 𝒞.PairwiseDisjoint id →
      𝒞.Countable

section SuslinianBasic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Logical characterization of `TopologicalSpace.IsSuslinian`. -/
@[simp, grind =]
theorem isSuslinian_iff :
    IsSuslinian X ↔
      ∀ ⦃𝒞 : Set (Set X)⦄, (∀ A ∈ 𝒞, IsContinuum A ∧ A.Nontrivial) → 𝒞.PairwiseDisjoint id →
        𝒞.Countable :=
  ⟨fun h ↦ h.countable_of_pairwiseDisjoint, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- Equational unfolding of `TopologicalSpace.IsSuslinian`. -/
lemma isSuslinian_def :
    IsSuslinian X =
      (∀ ⦃𝒞 : Set (Set X)⦄, (∀ A ∈ 𝒞, IsContinuum A ∧ A.Nontrivial) → 𝒞.PairwiseDisjoint id →
        𝒞.Countable) :=
  propext isSuslinian_iff

/-- Any pairwise-disjoint indexed family of nontrivial continua in a Suslinian space has a
countable index type. -/
theorem IsSuslinian.countable_index [IsSuslinian X] {ι : Type*} {A : ι → Set X}
    (hA : ∀ i, IsContinuum (A i) ∧ (A i).Nontrivial) (hdisj : Pairwise (Disjoint on A)) :
    Countable ι := by
  have hinj : Injective A := fun i j hij ↦ by_contra fun hne ↦ by
    obtain ⟨x, hx⟩ := (hA i).1.nonempty; exact Set.disjoint_left.mp (hdisj hne) hx (hij ▸ hx)
  have hrange : (range A).Countable := IsSuslinian.countable_of_pairwiseDisjoint
    (by rintro _ ⟨i, rfl⟩; exact hA i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hdisj fun hij ↦ hne (congrArg A hij))
  have : Countable (range A) := hrange.to_subtype
  exact (rangeFactorization_injective.mpr hinj).countable

end SuslinianBasic

/-- Indexed-family characterization of `TopologicalSpace.IsSuslinian` in the universe of `X`. -/
theorem isSuslinian_iff_countable_index {X : Type u} [TopologicalSpace X] :
    IsSuslinian X ↔
      ∀ (ι : Type u) (A : ι → Set X),
        (∀ i, IsContinuum (A i) ∧ (A i).Nontrivial) → Pairwise (Disjoint on A) → Countable ι := by
  refine ⟨fun _ ι _ hA hdisj ↦ IsSuslinian.countable_index hA hdisj, fun h ↦ ⟨fun 𝒞 hA hdisj ↦ ?_⟩⟩
  exact countable_coe_iff.mp <| h 𝒞 Subtype.val (fun A ↦ hA A.val A.property)
    fun A B hne ↦ hdisj A.property B.property (Subtype.coe_ne_coe.mpr hne)

section SuslinianPermanence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `TopologicalSpace.IsSuslinian` via families in `Subcontinuum X`. -/
theorem isSuslinian_iff_countable_subcontinuum :
    IsSuslinian X ↔
      ∀ ⦃𝒞 : Set (Subcontinuum X)⦄,
        (∀ A ∈ 𝒞, (A : Set X).Nontrivial) →
        𝒞.PairwiseDisjoint (fun A ↦ (A : Set X)) → 𝒞.Countable := by
  refine ⟨fun _ 𝒞 hnt hdisj ↦ ?_, fun h ↦ ⟨fun 𝒞 hA hdisj ↦ ?_⟩⟩
  · exact countable_coe_iff.mp <| IsSuslinian.countable_index (A := fun A : 𝒞 ↦ (A.val : Set X))
      (fun A ↦ ⟨A.val.isContinuum, hnt A.val A.property⟩)
      (fun A B hne ↦ hdisj A.property B.property (Subtype.coe_ne_coe.mpr hne))
  · let f : 𝒞 → Subcontinuum X := fun A ↦ Subcontinuum.ofIsContinuum (hA A.val A.property).1
    have hf_inj : Injective f := fun A B h_eq ↦ Subtype.ext <| by
      simpa [f] using congrArg (SetLike.coe : Subcontinuum X → Set X) h_eq
    have hrng : (range f).Countable := h (by rintro _ ⟨A, rfl⟩; exact (hA A.val A.property).2)
      (by rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
          exact hdisj A.property B.property fun hab ↦ hne (congrArg f (Subtype.ext hab)))
    have : Countable (range f) := hrng.to_subtype
    have : Countable 𝒞 := (rangeFactorization_injective.mpr hf_inj).countable
    exact countable_coe_iff.mp this

/-- Every subsingleton topological space is vacuously Suslinian. -/
theorem IsSuslinian.of_subsingleton [Subsingleton X] : IsSuslinian X :=
  ⟨fun 𝒞 hA _ ↦ (show 𝒞 = ∅ from eq_empty_iff_forall_notMem.mpr fun A hAC ↦
    Set.subsingleton_of_subsingleton.not_nontrivial (hA A hAC).2).symm ▸ countable_empty⟩

/-- Every totally disconnected topological space is Suslinian. -/
theorem IsSuslinian.of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] : IsSuslinian X :=
  ⟨fun 𝒞 hA _ ↦ (show 𝒞 = ∅ from eq_empty_iff_forall_notMem.mpr fun A hAC ↦
    (hA A hAC).1.isPreconnected.subsingleton.not_nontrivial (hA A hAC).2).symm ▸ countable_empty⟩

/-- Lower-priority instance making every totally disconnected space Suslinian. -/
instance (priority := 100) instIsSuslinianOfTotallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : IsSuslinian X := IsSuslinian.of_totallyDisconnectedSpace

/-- Topological embeddings reflect `IsSuslinian`. -/
theorem IsSuslinian.of_isEmbedding [IsSuslinian Y] {f : X → Y} (hf : Topology.IsEmbedding f) :
    IsSuslinian X := ⟨fun 𝒞 hA hdisj ↦ countable_coe_iff.mp <|
  IsSuslinian.countable_index (A := fun A : 𝒞 ↦ f '' A.val)
    (fun A ↦ ⟨(hA A.val A.property).1.image hf.continuous.continuousOn,
        (hA A.val A.property).2.image hf.injective⟩)
    (fun A B hne ↦ Set.disjoint_image_of_injective hf.injective
      (hdisj A.property B.property (Subtype.coe_ne_coe.mpr hne)))⟩

/-- Every subspace of a Suslinian space is Suslinian. -/
instance IsSuslinian.subtype [IsSuslinian X] (S : Set X) : IsSuslinian S :=
  IsSuslinian.of_isEmbedding Topology.IsEmbedding.subtypeVal

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsSuslinian`. -/
theorem _root_.Homeomorph.isSuslinian_iff (e : X ≃ₜ Y) : IsSuslinian X ↔ IsSuslinian Y :=
  ⟨fun _ ↦ IsSuslinian.of_isEmbedding e.symm.isEmbedding,
    fun _ ↦ IsSuslinian.of_isEmbedding e.isEmbedding⟩

end SuslinianPermanence

section SuslinianWitnesses

/-- Every topological graph is a Suslinian space. -/
theorem IsTopologicalGraph.isSuslinian {G : Type*} [TopologicalSpace G]
    (hG : IsTopologicalGraph G) : IsSuslinian G := by
  have : MetrizableSpace G := hG.metrizableSpace
  let _ : MetricSpace G := metrizableSpaceMetric G
  refine ⟨fun 𝒞 hA hdisj ↦ ?_⟩
  have hpair : Pairwise (Disjoint on fun A : 𝒞 ↦ A.val) :=
    fun A B hne ↦ hdisj A.property B.property (Subtype.coe_ne_coe.mpr hne)
  have hcov : (Set.univ : Set 𝒞) = ⋃ n : ℕ, {A : 𝒞 | 1 / ((n : ℝ) + 1) ≤ Metric.diam A.val} := by
    ext A; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((Subcontinuum.nontrivial_coe_iff_diam_pos
      (A := Subcontinuum.ofIsContinuum (hA A.val A.property).1)).mp (hA A.val A.property).2)
    exact ⟨n, hn.le⟩
  have hcount_univ : (Set.univ : Set 𝒞).Countable := hcov ▸ countable_iUnion fun n ↦
    (hG.finite_diam_ge_of_pairwise_disjoint (fun A : 𝒞 ↦ (hA A.val A.property).1) hpair
      (by positivity)).countable
  have : Countable 𝒞 := countable_univ_iff.mp hcount_univ
  exact countable_coe_iff.mp this

/-- The closed unit interval `[0, 1]` (`unitInterval`) is Suslinian. -/
instance instIsSuslinianUnitInterval : IsSuslinian unitInterval :=
  isTopologicalGraph_unitInterval.isSuslinian

/-- Every circle `AddCircle p` (`0 < p`) is a topological graph with two semicircular edges. -/
theorem isTopologicalGraph_addCircle {p : ℝ} [hp : Fact (0 < p)] :
    IsTopologicalGraph (AddCircle p) := by
  have hp_pos : 0 < p := hp.out
  let q : ℝ → AddCircle p := QuotientAddGroup.mk
  have hq_cont : Continuous q := AddCircle.continuous_mk' p
  have hconn : ConnectedSpace (AddCircle p) :=
    QuotientAddGroup.mk_surjective.connectedSpace hq_cont
  let I₀ : Set ℝ := Icc 0 (p / 2)
  let I₁ : Set ℝ := Icc (p / 2) p
  have h₀_lt : (0 : ℝ) < p / 2 := half_pos hp_pos
  have h₁_lt : p / 2 < p := half_lt_self hp_pos
  have hinj₀ : InjOn q I₀ := fun x hx y hy hxy ↦
    (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
      ⟨hy.1, by linarith [hy.2]⟩).mp hxy
  have hinj₁ : InjOn q I₁ := fun x hx y hy hxy ↦
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨h₀_lt.trans_le hx.1, by linarith [hx.2]⟩
      ⟨h₀_lt.trans_le hy.1, by linarith [hy.2]⟩).mp hxy
  have hcont₀ : Continuous (I₀.domRestrict q) := hq_cont.comp continuous_subtypeVal
  have hcont₁ : Continuous (I₁.domRestrict q) := hq_cont.comp continuous_subtypeVal
  have hemb₀ : Topology.IsEmbedding (I₀.domRestrict q) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hcont₀ hinj₀.injective hcont₀.isClosedMap).isEmbedding
  have hemb₁ : Topology.IsEmbedding (I₁.domRestrict q) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hcont₁ hinj₁.injective hcont₁.isClosedMap).isEmbedding
  have harc₀ : IsArcBetween (q '' I₀) (q 0) (q (p / 2)) :=
    ⟨I₀.domRestrict q ∘ (iccHomeomorphUnitInterval h₀_lt).symm,
      hemb₀.comp (iccHomeomorphUnitInterval h₀_lt).symm.isEmbedding,
      by rw [range_comp, (iccHomeomorphUnitInterval h₀_lt).symm.surjective.range_eq, image_univ]
         exact range_domRestrict q I₀,
      by simp [Set.domRestrict], by simp [Set.domRestrict]⟩
  have harc₁ : IsArcBetween (q '' I₁) (q (p / 2)) (q p) :=
    ⟨I₁.domRestrict q ∘ (iccHomeomorphUnitInterval h₁_lt).symm,
      hemb₁.comp (iccHomeomorphUnitInterval h₁_lt).symm.isEmbedding,
      by rw [range_comp, (iccHomeomorphUnitInterval h₁_lt).symm.surjective.range_eq, image_univ]
         exact range_domRestrict q I₁,
      by simp [Set.domRestrict], by simp [Set.domRestrict]⟩
  have hqp : q p = q 0 := by
    change (p : AddCircle p) = (0 : ℝ); rw [AddCircle.coe_period, AddCircle.coe_zero]
  let e : Fin 2 → Set (AddCircle p) := ![q '' I₀, q '' I₁]
  refine ⟨inferInstance, hconn, inferInstance, 2, e, ?_, ?_, ?_⟩
  · ext z; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
    rcases le_total x (p / 2) with hle | hge
    · exact ⟨0, x, ⟨hx.1, hle⟩, rfl⟩
    · exact ⟨1, x, ⟨hge, hx.2.le⟩, rfl⟩
  · intro i; fin_cases i <;> [exact harc₀.isArcSubset; exact harc₁.isArcSubset]
  · intro i j hij z ⟨hzi, hzj⟩
    have hend₀ : subEndPoints (q '' I₀) = {q 0, q (p / 2)} := harc₀.subEndPoints_eq
    have hend₁ : subEndPoints (q '' I₁) = {q 0, q (p / 2)} := by
      rw [harc₁.subEndPoints_eq, hqp, Set.pair_comm]
    have hinter_sub : (q '' I₀) ∩ (q '' I₁) ⊆ {q 0, q (p / 2)} := by
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      rcases eq_or_lt_of_le hy.2 with rfl | hylt
      · exact Or.inl (hyx.symm.trans hqp)
      · have hxy_eq : x = y := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
          ⟨(h₀_lt.trans_le hy.1).le, by linarith⟩).mp hyx.symm
        exact Or.inr (congrArg q (le_antisymm hx.2 (hxy_eq ▸ hy.1)))
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp [e] at hzi hzj ⊢; rw [hend₀, hend₁, inter_self]; exact hinter_sub ⟨hzi, hzj⟩
    · dsimp [e] at hzi hzj ⊢; rw [hend₀, hend₁, inter_self]; exact hinter_sub ⟨hzj, hzi⟩
    · exact absurd rfl hij

/-- Every circle `AddCircle p` (`0 < p`) is Suslinian. -/
instance instIsSuslinianAddCircle {p : ℝ} [Fact (0 < p)] : IsSuslinian (AddCircle p) :=
  isTopologicalGraph_addCircle.isSuslinian

private lemma not_countable_Icc_zero_one : ¬ Countable (Icc (0 : ℝ) 1) := by
  intro _
  let φ : ℤ × Icc (0 : ℝ) 1 → ℝ := fun ⟨n, t⟩ ↦ (n : ℝ) + t.val
  have hsurj : Surjective φ := fun r ↦
    ⟨⟨⌊r⌋, ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩⟩, Int.floor_add_fract r⟩
  have : Countable ℝ := hsurj.countable
  exact Cardinal.not_countable_real (countable_univ)

/-- The product `X × Y` of a nontrivial compact connected Hausdorff space `X` with a nontrivial
compact connected space `Y` is never Suslinian. -/
theorem not_isSuslinian_prod_of_nontrivial {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [Nontrivial X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] [Nontrivial Y] :
    ¬ IsSuslinian (X × Y) := by
  intro hSus
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  obtain ⟨y₁, y₂, hy₁₂⟩ := exists_pair_ne Y
  obtain ⟨f, hfp, hfq, hf_mem⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) (isClosed_singleton (x := q)) (Set.disjoint_singleton.mpr hpq)
  have hf_surj : Surjective (fun x : X ↦ (⟨f x, hf_mem x⟩ : Icc (0 : ℝ) 1)) := by
    rintro ⟨t, ht0, ht1⟩
    obtain ⟨x, hx⟩ := (isConnected_range f.continuous).isPreconnected.ordConnected.out
      ⟨p, hfp (mem_singleton p)⟩ ⟨q, hfq (mem_singleton q)⟩ ⟨ht0, ht1⟩
    exact ⟨x, Subtype.ext hx⟩
  have hX_uncount : ¬ Countable X := fun _ ↦ not_countable_Icc_zero_one hf_surj.countable
  let slice : X → Set (X × Y) := fun x ↦ (fun y : Y ↦ (x, y)) '' Set.univ
  have hslice_cont : ∀ x : X, IsContinuum (slice x) ∧ (slice x).Nontrivial := fun x ↦
    ⟨isContinuum_univ.image (continuous_const.prodMk continuous_id).continuousOn,
      ⟨(x, y₁), ⟨y₁, trivial, rfl⟩, (x, y₂), ⟨y₂, trivial, rfl⟩, fun h ↦ hy₁₂ (Prod.mk.inj h).2⟩⟩
  have hslice_disj : Pairwise (Disjoint on slice) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ hne (congrArg Prod.fst (h₁.trans h₂.symm))
  exact hX_uncount (IsSuslinian.countable_index hslice_cont hslice_disj)

/-- The square `unitInterval × unitInterval` is not Suslinian. -/
theorem not_isSuslinian_unitInterval_prod : ¬ IsSuslinian (unitInterval × unitInterval) :=
  not_isSuslinian_prod_of_nontrivial

/-- The two-torus `AddCircle p × AddCircle q` (`0 < p`, `0 < q`) is not Suslinian. -/
theorem not_isSuslinian_addCircle_prod {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] :
    ¬ IsSuslinian (AddCircle p × AddCircle q) := by
  have := isTopologicalGraph_addCircle (p := p).connectedSpace
  have := isTopologicalGraph_addCircle (p := p).nontrivial
  have := isTopologicalGraph_addCircle (p := q).connectedSpace
  have := isTopologicalGraph_addCircle (p := q).nontrivial
  exact not_isSuslinian_prod_of_nontrivial

end SuslinianWitnesses

namespace Subcontinuum

section KatoDerivedAndSequence

variable {X : Type u} [MetricSpace X]

/-- Kato's derived operator on `Set (Subcontinuum X)`: `A ∈ katoDerived M` if for every `ε > 0` and
every `k : ℕ`, there exist `k` pairwise-disjoint nontrivial subcontinua in `M` within Hausdorff
distance `< ε` of `A`. -/
def katoDerived (M : Set (Subcontinuum X)) : Set (Subcontinuum X) :=
  {A : Subcontinuum X |
    ∀ ε > 0, ∀ k : ℕ, ∃ B : Fin k → Subcontinuum X,
      Pairwise (fun i j ↦ Disjoint (B i : Set X) (B j : Set X)) ∧
      ∀ i, (B i : Set X).Nontrivial ∧ B i ∈ M ∧ dist A (B i) < ε}

lemma katoDerived_def (M : Set (Subcontinuum X)) :
    katoDerived M =
      {A : Subcontinuum X |
        ∀ ε > 0, ∀ k : ℕ, ∃ B : Fin k → Subcontinuum X,
          Pairwise (fun i j ↦ Disjoint (B i : Set X) (B j : Set X)) ∧
          ∀ i, (B i : Set X).Nontrivial ∧ B i ∈ M ∧ dist A (B i) < ε} := rfl

@[simp, grind =]
theorem mem_katoDerived_iff {M : Set (Subcontinuum X)} {A : Subcontinuum X} :
    A ∈ katoDerived M ↔
      ∀ ε > 0, ∀ k : ℕ, ∃ B : Fin k → Subcontinuum X,
        Pairwise (fun i j ↦ Disjoint (B i : Set X) (B j : Set X)) ∧
        ∀ i, (B i : Set X).Nontrivial ∧ B i ∈ M ∧ dist A (B i) < ε := Iff.rfl

/-- `Subcontinuum.katoDerived` is monotone with respect to subset inclusion. -/
theorem katoDerived_mono {M N : Set (Subcontinuum X)} (hMN : M ⊆ N) :
    katoDerived M ⊆ katoDerived N := fun _ hA ε hε k ↦
  let ⟨B, hdisj, hB⟩ := hA ε hε k; ⟨B, hdisj, fun i ↦ ⟨(hB i).1, hMN (hB i).2.1, (hB i).2.2⟩⟩

/-- Kato's derived operator maps `∅` to `∅`. -/
@[simp]
theorem katoDerived_empty : katoDerived (∅ : Set (Subcontinuum X)) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hA ↦ let ⟨_, _, hB⟩ := hA 1 one_pos 1; (hB 0).2.1

/-- `katoDerived M` is always contained in `closure M`. -/
theorem katoDerived_subset_closure (M : Set (Subcontinuum X)) :
    katoDerived M ⊆ closure M := fun _ hA ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ let ⟨B, _, hB⟩ := hA ε hε 1; ⟨B 0, (hB 0).2.1, (hB 0).2.2⟩

/-- For any `M : Set (Subcontinuum X)`, `katoDerived M` is closed in `Subcontinuum X`. -/
theorem isClosed_katoDerived (M : Set (Subcontinuum X)) : IsClosed (katoDerived M) := by
  refine closure_subset_iff_isClosed.mp fun A hA ε hε k ↦ ?_
  obtain ⟨A', hA', hAA'⟩ := Metric.mem_closure_iff.mp hA (ε / 2) (half_pos hε)
  obtain ⟨B, hdisj, hB⟩ := hA' (ε / 2) (half_pos hε) k
  exact ⟨B, hdisj, fun i ↦ ⟨(hB i).1, (hB i).2.1,
    by linarith [dist_triangle A A' (B i), (hB i).2.2]⟩⟩

/-- Over a compact metric space `X`, `katoDerived M` is compact for every `M`. -/
theorem isCompact_katoDerived [CompactSpace X] (M : Set (Subcontinuum X)) :
    IsCompact (katoDerived M) := (isClosed_katoDerived M).isCompact

private lemma smul_mem_katoDerived {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    {M : Set (Subcontinuum X)} {A : Subcontinuum X} (hA : A ∈ katoDerived M) (g : G) :
    g • A ∈ katoDerived (g • M) := by
  intro ε hε k
  have hcont : ContinuousAt (fun C : Subcontinuum X ↦ g • C) A :=
    (continuous_const_smul g).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨B, hdisj, hB⟩ := hA δ hδ k
  refine ⟨fun i ↦ g • B i, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [coe_smul, coe_smul, ← Set.image_smul, ← Set.image_smul]
    exact Set.disjoint_image_of_injective (MulAction.injective g) (hdisj hij)
  · refine ⟨?_, Set.mem_smul_set.mpr ⟨B i, (hB i).2.1, rfl⟩, ?_⟩
    · rw [coe_smul, ← Set.image_smul]; exact (hB i).1.image (MulAction.injective g)
    · have hd : dist (B i) A < δ := by simpa [dist_comm] using (hB i).2.2
      simpa [dist_comm] using hball hd

/-- Group equivariance of `Subcontinuum.katoDerived` under continuous group actions. -/
theorem smul_katoDerived {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (M : Set (Subcontinuum X)) : g • katoDerived M = katoDerived (g • M) := by
  refine Subset.antisymm (by rintro _ ⟨A, hA, rfl⟩; exact smul_mem_katoDerived hA g) fun C hC ↦ ?_
  have hinv := smul_mem_katoDerived hC g⁻¹; rw [inv_smul_smul] at hinv
  exact ⟨g⁻¹ • C, hinv, smul_inv_smul g C⟩

variable (X) in
/-- Kato's transfinite derived sequence on `Subcontinuum X`, indexed by ordinals in the universe of
`X` via `Ordinal.limitRecOn`. -/
noncomputable def katoSeq : Ordinal.{u} → Set (Subcontinuum X) :=
  fun o ↦ Ordinal.limitRecOn o Set.univ (fun _ S ↦ katoDerived S)
    (fun o _ f ↦ ⋂ (α : Ordinal.{u}) (hα : α < o), f α hα)

variable (X) in
lemma katoSeq_def (o : Ordinal.{u}) :
    katoSeq X o = Ordinal.limitRecOn o Set.univ (fun _ S ↦ katoDerived S)
      (fun o _ f ↦ ⋂ (α : Ordinal.{u}) (hα : α < o), f α hα) := rfl

@[simp]
theorem katoSeq_zero : katoSeq X 0 = Set.univ := Ordinal.limitRecOn_zero ..

@[simp]
theorem katoSeq_add_one (α : Ordinal.{u}) : katoSeq X (α + 1) = katoDerived (katoSeq X α) :=
  Ordinal.limitRecOn_add_one ..

/-- Limit-ordinal evaluation of `Subcontinuum.katoSeq`. -/
theorem katoSeq_of_isSuccLimit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    katoSeq X o = ⋂ α < o, katoSeq X α := Ordinal.limitRecOn_limit o _ _ _ ho

/-- Every term `katoSeq X α` of Kato's transfinite sequence is closed in `Subcontinuum X`. -/
theorem isClosed_katoSeq (α : Ordinal.{u}) : IsClosed (katoSeq X α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [katoSeq_zero]; exact isClosed_univ
  | add_one _ _ => rw [katoSeq_add_one]; exact isClosed_katoDerived _
  | limit _ ho ih =>
    rw [katoSeq_of_isSuccLimit ho]; exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

/-- Over a compact metric space `X`, every term `katoSeq X α` is compact. -/
theorem isCompact_katoSeq [CompactSpace X] (α : Ordinal.{u}) : IsCompact (katoSeq X α) :=
  (isClosed_katoSeq α).isCompact

private lemma katoSeq_add_one_subset (α : Ordinal.{u}) : katoSeq X (α + 1) ⊆ katoSeq X α := by
  rw [katoSeq_add_one]
  exact (katoDerived_subset_closure _).trans (isClosed_katoSeq α).closure_eq.le

/-- Kato's transfinite sequence `katoSeq X` is antitone (`α ≤ β → katoSeq X β ⊆ katoSeq X α`). -/
theorem antitone_katoSeq : Antitone (katoSeq X) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hαβ; exact Subset.rfl
  | add_one γ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact Subset.rfl
    · exact (katoSeq_add_one_subset γ).trans (ih (Order.lt_add_one_iff.mp hlt))
  | limit _ ho _ =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact Subset.rfl
    · rw [katoSeq_of_isSuccLimit ho]; exact iInter₂_subset α hlt

/-- Group-invariance of `katoSeq X α` under continuous group actions. -/
theorem smul_katoSeq {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (α : Ordinal.{u}) : g • katoSeq X α = katoSeq X α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [katoSeq_zero]; exact smul_set_univ
  | add_one _ ih => rw [katoSeq_add_one, smul_katoDerived, ih]
  | limit _ ho ih =>
    rw [katoSeq_of_isSuccLimit ho]; ext A
    simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_iInter]
    exact forall_congr' fun β ↦ forall_congr' fun hβ ↦ by
      rw [← Set.mem_smul_set_iff_inv_smul_mem, ih β hβ]

/-- Pointwise membership form of `G`-invariance for `Subcontinuum.katoSeq`. -/
@[simp]
theorem smul_mem_katoSeq_iff {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (α : Ordinal.{u}) (A : Subcontinuum X) :
    g • A ∈ katoSeq X α ↔ A ∈ katoSeq X α := by
  nth_rw 1 [← smul_katoSeq g α]; exact smul_mem_smul_set_iff

/-- **Countable-ordinal stabilization of `katoSeq`**: in any second-countable metric space `X`,
there exists `α₀ < Ordinal.omega 1` such that `katoDerived (katoSeq X α₀) = katoSeq X α₀`. -/
theorem exists_lt_omega_one_katoDerived_katoSeq_eq [SecondCountableTopology X] :
    ∃ α₀ : Ordinal.{u}, α₀ < Ordinal.omega 1 ∧ katoDerived (katoSeq X α₀) = katoSeq X α₀ := by
  let B : Set (Set (Subcontinuum X)) := countableBasis (Subcontinuum X)
  have hB_count : B.Countable := countable_countableBasis (Subcontinuum X)
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis (Subcontinuum X)
  let J : Set (Iio (Ordinal.omega 1 : Ordinal.{u})) :=
    {a | katoSeq X (a.val + 1) ≠ katoSeq X a.val}
  have hex_basis : ∀ a : J, ∃ U : B,
      (U.val ∩ katoSeq X a.val.val).Nonempty ∧ Disjoint U.val (katoSeq X (a.val.val + 1)) :=
          fun a ↦ by
    obtain ⟨A, hA_mem, hA_not⟩ := not_subset.mp fun h ↦
      a.property (Subset.antisymm (katoSeq_add_one_subset a.val.val) h)
    obtain ⟨U, hUB, hAU, hU_sub⟩ := hB_basis.exists_subset_of_mem_open hA_not
      (isClosed_katoSeq (a.val.val + 1)).isOpen_compl
    exact ⟨⟨U, hUB⟩, ⟨A, hAU, hA_mem⟩, subset_compl_iff_disjoint_right.mp hU_sub⟩
  choose ψ hψ_ne hψ_disj using hex_basis
  have hψ_inj : Injective ψ := fun a b hab ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne (fun h : a.val.val =
        b.val.val ↦ hne (Subtype.ext (Subtype.ext h))) with hlt | hgt
    · obtain ⟨A, hAU, hAb⟩ := hψ_ne b
      exact Set.disjoint_left.mp (hψ_disj a) (congrArg Subtype.val hab.symm ▸ hAU)
        (antitone_katoSeq (Order.add_one_le_of_lt hlt) hAb)
    · obtain ⟨A, hAU, hAa⟩ := hψ_ne a
      exact Set.disjoint_left.mp (hψ_disj b) (congrArg Subtype.val hab ▸ hAU)
        (antitone_katoSeq (Order.add_one_le_of_lt hgt) hAa)
  have : Countable B := hB_count.to_subtype
  have : Countable J := hψ_inj.countable
  let f : J → Ordinal.{u} := fun a ↦ a.val.val + 1
  let α₀ : Ordinal.{u} := ⨆ a : J, f a
  have hα₀_lt : α₀ < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one fun a ↦ (Cardinal.isSuccLimit_omega 1).succ_lt a.val.property
  refine ⟨α₀, hα₀_lt, ?_⟩
  rw [← katoSeq_add_one]
  exact by_contra fun hne ↦ (Order.lt_succ α₀).not_ge (Ordinal.le_iSup f ⟨⟨α₀, hα₀_lt⟩, hne⟩)

private def branchPref (σ : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => branchPref σ n ++ [σ (n + 1)]

private lemma branchPref_eq_of_forall_eq {σ τ : ℕ → Bool} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → σ i = τ i) : branchPref σ n = branchPref τ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [branchPref, ih fun i h1 hk ↦ h i h1 (hk.trans (Nat.le_succ k)),
      h (k + 1) (by omega) le_rfl]

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := fun _ ↦ by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have h := congrFun hn n; cases f n n <;> simp at h

/-- **Cantor binary-tree embedding for `katoDerived`-recurrent sets**: over a compact metric space
`X`, if `M ⊆ katoDerived M` is nonempty, then `X` contains a `(ℕ → Bool)`-indexed pairwise-disjoint
family of nontrivial subcontinua and is therefore not Suslinian. -/
theorem not_isSuslinian_of_nonempty_subset_katoDerived [CompactSpace X]
    {M : Set (Subcontinuum X)} (hM_ne : M.Nonempty) (hM_sub : M ⊆ katoDerived M) :
    ¬ IsSuslinian X := by
  obtain ⟨M₀, hM₀⟩ := hM_ne
  obtain ⟨B_init, hdisj_init, hB_init⟩ := hM_sub hM₀ 1 one_pos 2
  let A_init : Bool → Subcontinuum X := fun b ↦ if b then B_init 1 else B_init 0
  have hA_nt : ∀ b : Bool, (A_init b : Set X).Nontrivial := by
    rintro (_ | _) <;> [exact (hB_init 0).1; exact (hB_init 1).1]
  have hA_mem : ∀ b : Bool, A_init b ∈ M := by
    rintro (_ | _) <;> [exact (hB_init 0).2.1; exact (hB_init 1).2.1]
  obtain ⟨η_init, hη_init, hsep_init⟩ :=
    exists_pos_disjoint_of_dist_le (hdisj_init (by decide : (0 : Fin 2) ≠ 1))
  let Δ : ℝ := min (Metric.diam (A_init false : Set X)) (Metric.diam (A_init true : Set X))
  have hΔ_pos : 0 < Δ := lt_min (nontrivial_coe_iff_diam_pos.mp (hA_nt false))
    (nontrivial_coe_iff_diam_pos.mp (hA_nt true))
  let r_root : ℝ := min η_init (min (Δ / 8) 1)
  have hr_root_pos : 0 < r_root := lt_min hη_init (lt_min (by positivity) one_pos)
  let State := {p : Subcontinuum X × ℝ // p.1 ∈ M ∧ 0 < p.2}
  have hex_split : ∀ s : State,
      ∃ (C₀ C₁ : Subcontinuum X) (η : ℝ), 0 < η ∧ C₀ ∈ M ∧ C₁ ∈ M ∧
        dist s.val.1 C₀ < s.val.2 / 2 ∧ dist s.val.1 C₁ < s.val.2 / 2 ∧
        ∀ D₀ D₁ : Subcontinuum X,
          dist C₀ D₀ ≤ η → dist C₁ D₁ ≤ η → Disjoint (D₀ : Set X) (D₁ : Set X) := fun s ↦ by
    obtain ⟨B, hdisj, hB⟩ := hM_sub s.property.1 (s.val.2 / 2) (half_pos s.property.2) 2
    obtain ⟨η, hη, hsep⟩ := exists_pos_disjoint_of_dist_le (hdisj (by decide : (0 : Fin 2) ≠ 1))
    exact ⟨B 0, B 1, η, hη, (hB 0).2.1, (hB 1).2.1, (hB 0).2.2, (hB 1).2.2, hsep⟩
  choose ch₀ ch₁ chη hchη_pos hch₀_M hch₁_M hch₀_dist hch₁_dist hch_sep using hex_split
  let child : State → Bool → State := fun s c ↦
    let R' : ℝ := min (chη s) (s.val.2 / 2)
    have hR' : 0 < R' := lt_min (hchη_pos s) (half_pos s.property.2)
    if c then ⟨(ch₁ s, R'), hch₁_M s, hR'⟩ else ⟨(ch₀ s, R'), hch₀_M s, hR'⟩
  let rootState : Bool → State := fun b ↦ ⟨(A_init b, r_root), hA_mem b, hr_root_pos⟩
  let tree : Bool → List Bool → State := fun b w ↦ w.foldl child (rootState b)
  let nodeA : Bool → List Bool → Subcontinuum X := fun b w ↦ (tree b w).val.1
  let nodeR : Bool → List Bool → ℝ := fun b w ↦ (tree b w).val.2
  have hstep_dist : ∀ (b c : Bool) (w : List Bool),
      dist (nodeA b w) (nodeA b (w ++ [c])) ≤ nodeR b w / 2 := fun b c w ↦ by
    dsimp [nodeA, nodeR, tree]; rw [List.foldl_append]
    cases c <;> [exact (hch₀_dist _).le; exact (hch₁_dist _).le]
  have hstep_R : ∀ (b c : Bool) (w : List Bool),
      nodeR b (w ++ [c]) ≤ nodeR b w / 2 := fun b c w ↦ by
    dsimp [nodeR, tree]; rw [List.foldl_append]; cases c <;> exact min_le_right _ _
  have hstep_sep : ∀ (b : Bool) (w : List Bool) (D₀ D₁ : Subcontinuum X),
      dist (nodeA b (w ++ [false])) D₀ ≤ nodeR b (w ++ [false]) →
      dist (nodeA b (w ++ [true])) D₁ ≤ nodeR b (w ++ [true]) →
      Disjoint (D₀ : Set X) (D₁ : Set X) := fun b w D₀ D₁ h₀ h₁ ↦ by
    dsimp [nodeA, nodeR, tree] at h₀ h₁; rw [List.foldl_append] at h₀ h₁
    exact hch_sep _ D₀ D₁ (h₀.trans (min_le_left _ _)) (h₁.trans (min_le_left _ _))
  let seq : (ℕ → Bool) → ℕ → Subcontinuum X := fun σ n ↦ nodeA (σ 0) (branchPref σ n)
  let rad : (ℕ → Bool) → ℕ → ℝ := fun σ n ↦ nodeR (σ 0) (branchPref σ n)
  have hrad_pos : ∀ (σ : ℕ → Bool) (n : ℕ), 0 < rad σ n :=
    fun σ n ↦ (tree (σ 0) (branchPref σ n)).property.2
  have hrad_decay : ∀ (σ : ℕ → Bool) (n : ℕ), rad σ n ≤ r_root / (2 : ℝ) ^ n := by
    intro σ n; induction n with
    | zero => simp [rad, branchPref, nodeR, tree, rootState]
    | succ k ih =>
      have h1 : rad σ (k + 1) ≤ rad σ k / 2 := hstep_R (σ 0) (σ (k + 1)) (branchPref σ k)
      calc
        rad σ (k + 1) ≤ rad σ k / 2 := h1
        _ ≤ (r_root / (2 : ℝ) ^ k) / 2 := by linarith
        _ = r_root / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]
  have htelescope : ∀ (σ : ℕ → Bool) (n k : ℕ),
      dist (seq σ n) (seq σ (n + k)) + rad σ (n + k) ≤ rad σ n := by
    intro σ n k; induction k with
    | zero => simp
    | succ m ih =>
      have hd : dist (seq σ (n + m)) (seq σ (n + m + 1)) ≤ rad σ (n + m) / 2 :=
        hstep_dist (σ 0) (σ (n + m + 1)) (branchPref σ (n + m))
      have hr : rad σ (n + m + 1) ≤ rad σ (n + m) / 2 :=
        hstep_R (σ 0) (σ (n + m + 1)) (branchPref σ (n + m))
      have htri := dist_triangle (seq σ n) (seq σ (n + m)) (seq σ (n + m + 1))
      change dist (seq σ n) (seq σ (n + m + 1)) + rad σ (n + m + 1) ≤ rad σ n
      linarith
  have hcauchy : ∀ σ : ℕ → Bool, CauchySeq (seq σ) := fun σ ↦ by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    have htend : Tendsto (fun n : ℕ ↦ r_root / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul
          r_root
    obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 ε hε).exists_forall_of_atTop
    refine ⟨N, fun m hm ↦ ?_⟩
    have h := htelescope σ N (m - N); rw [Nat.add_sub_of_le hm] at h
    have hle : dist (seq σ N) (seq σ m) ≤ rad σ N := by linarith [hrad_pos σ m]
    rw [dist_comm]; exact (hle.trans (hrad_decay σ N)).trans_lt (hN N le_rfl)
  choose L hL using fun σ : ℕ → Bool ↦ cauchySeq_tendsto_of_complete (hcauchy σ)
  have htail : ∀ (σ : ℕ → Bool) (n : ℕ), dist (seq σ n) (L σ) ≤ rad σ n := fun σ n ↦ by
    have htend_shift : Tendsto (fun k ↦ dist (seq σ n) (seq σ (k + n))) atTop
        (𝓝 (dist (seq σ n) (L σ))) :=
      ((continuous_const.dist continuous_id).tendsto (L σ)).comp
        ((hL σ).comp (tendsto_add_atTop_nat n))
    refine le_of_tendsto htend_shift <| Eventually.of_forall fun k ↦ ?_
    have h := htelescope σ n k
    rw [Nat.add_comm n k] at h
    linarith [hrad_pos σ (k + n)]
  have hL_nt : ∀ σ : ℕ → Bool, (L σ : Set X).Nontrivial := fun σ ↦ by
    apply nontrivial_coe_iff_diam_pos.mpr
    have hd0 : dist (A_init (σ 0)) (L σ) ≤ r_root := htail σ 0
    have hr_Δ : r_root ≤ Δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hdiam_init : Δ ≤ Metric.diam (A_init (σ 0) : Set X) := by
      cases σ 0 <;> [exact min_le_left _ _; exact min_le_right _ _]
    linarith [(abs_sub_le_iff.mp (abs_diam_sub_diam_le (A_init (σ 0)) (L σ))).1]
  have hL_disj : Pairwise (fun σ τ : ℕ → Bool ↦ Disjoint (L σ : Set X) (L τ : Set X)) := by
    intro σ τ hστ; classical
    have hex_ne : ∃ m : ℕ, σ m ≠ τ m := Function.ne_iff.mp hστ
    let m : ℕ := Nat.find hex_ne
    have hm_ne : σ m ≠ τ m := Nat.find_spec hex_ne
    cases hm_eq : m with
    | zero =>
      rw [hm_eq] at hm_ne
      have hdσ : dist (A_init (σ 0)) (L σ) ≤ η_init := (htail σ 0).trans (min_le_left _ _)
      have hdτ : dist (A_init (τ 0)) (L τ) ≤ η_init := (htail τ 0).trans (min_le_left _ _)
      cases h0 : σ 0 <;> cases h1 : τ 0
      · exact absurd (h0.trans h1.symm) hm_ne
      · rw [h0] at hdσ; rw [h1] at hdτ; exact hsep_init (L σ) (L τ) hdσ hdτ
      · rw [h0] at hdσ; rw [h1] at hdτ; exact (hsep_init (L τ) (L σ) hdτ hdσ).symm
      · exact absurd (h0.trans h1.symm) hm_ne
    | succ k =>
      have hlt_eq : ∀ i ≤ k, σ i = τ i := fun i hi ↦ by
        have hi_lt : i < m := hm_eq ▸ Nat.lt_succ_of_le hi
        exact by_contra fun hne ↦ Nat.find_min hex_ne hi_lt hne
      have h0_eq : σ 0 = τ 0 := hlt_eq 0 (Nat.zero_le k)
      have hpref_eq : branchPref σ k = branchPref τ k :=
        branchPref_eq_of_forall_eq fun i _ hik ↦ hlt_eq i hik
      rw [hm_eq] at hm_ne
      have hdσ : dist (nodeA (σ 0) (branchPref σ k ++ [σ (k + 1)])) (L σ) ≤
          nodeR (σ 0) (branchPref σ k ++ [σ (k + 1)]) := htail σ (k + 1)
      have hdτ : dist (nodeA (σ 0) (branchPref σ k ++ [τ (k + 1)])) (L τ) ≤
          nodeR (σ 0) (branchPref σ k ++ [τ (k + 1)]) := by
        simpa [seq, rad, branchPref, h0_eq, hpref_eq] using htail τ (k + 1)
      cases hc0 : σ (k + 1) <;> cases hc1 : τ (k + 1)
      · exact absurd (hc0.trans hc1.symm) hm_ne
      · rw [hc0] at hdσ; rw [hc1] at hdτ; exact hstep_sep (σ 0) (branchPref σ k) (L σ) (L τ) hdσ hdτ
      · rw [hc0] at hdσ; rw [hc1] at hdτ
        exact (hstep_sep (σ 0) (branchPref σ k) (L τ) (L σ) hdτ hdσ).symm
      · exact absurd (hc0.trans hc1.symm) hm_ne
  exact fun _ ↦ not_countable_nat_to_bool
    (IsSuslinian.countable_index (fun σ ↦ ⟨(L σ).isContinuum, hL_nt σ⟩) hL_disj)

end KatoDerivedAndSequence

end Subcontinuum

/-- **Kato's transfinite characterization of Suslinian continua**: a compact metric space `X` is
Suslinian if and only if there exists a countable ordinal `α < Ordinal.omega 1` (in the universe of
`X`) such that `Subcontinuum.katoSeq X α = ∅`. -/
theorem isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty
    {X : Type u} [MetricSpace X] [CompactSpace X] :
    IsSuslinian X ↔ ∃ α : Ordinal.{u}, α < Ordinal.omega 1 ∧ Subcontinuum.katoSeq X α = ∅ := by
  refine ⟨fun hSus ↦ ?_, fun ⟨α, _, hα_empty⟩ ↦ ?_⟩
  · obtain ⟨α₀, hα₀_lt, hstab⟩ := Subcontinuum.exists_lt_omega_one_katoDerived_katoSeq_eq (X := X)
    exact ⟨α₀, hα₀_lt, by_contra fun hne ↦
      Subcontinuum.not_isSuslinian_of_nonempty_subset_katoDerived
        (Set.ne_empty_iff_nonempty.mp hne) hstab.symm.subset hSus⟩
  · rw [isSuslinian_iff_countable_subcontinuum]
    intro 𝒞 hnt hdisj; by_contra hunc
    let 𝒞' : Set (Subcontinuum X) := {A ∈ 𝒞 | ∀ ε > 0, ¬ (Metric.ball A ε ∩ 𝒞).Countable}
    let B : Set (Set (Subcontinuum X)) := countableBasis (Subcontinuum X)
    have hB_count : B.Countable := countable_countableBasis (Subcontinuum X)
    have hB_basis : IsTopologicalBasis B := isBasis_countableBasis (Subcontinuum X)
    let B₀ : Set (Set (Subcontinuum X)) := {U ∈ B | (U ∩ 𝒞).Countable}
    have hB₀_count : B₀.Countable := hB_count.mono fun _ hU ↦ hU.1
    have hdiff_sub : 𝒞 \ 𝒞' ⊆ ⋃ U ∈ B₀, (U ∩ 𝒞) := fun A ⟨hAC, hAnot⟩ ↦ by
      simp only [𝒞', mem_ofPred_eq, not_and, not_forall, not_not] at hAnot
      obtain ⟨ε, hε, hball_count⟩ := hAnot hAC
      obtain ⟨U, hUB, hAU, hU_sub⟩ :=
        hB_basis.exists_subset_of_mem_open (Metric.mem_ball_self hε) Metric.isOpen_ball
      exact mem_iUnion₂.mpr
        ⟨U, ⟨hUB, hball_count.mono (inter_subset_inter_left 𝒞 hU_sub)⟩, hAU, hAC⟩
    have hdiff_count : (𝒞 \ 𝒞').Countable := (hB₀_count.biUnion fun _ hU ↦ hU.2).mono hdiff_sub
    have h𝒞'_unc : ¬ 𝒞'.Countable := fun hc ↦ hunc ((hc.union hdiff_count).mono fun A hA ↦
      by_cases Or.inl fun hnot ↦ Or.inr ⟨hA, hnot⟩)
    have h𝒞'_ne : 𝒞'.Nonempty := ne_empty_iff_nonempty.mp fun he ↦ h𝒞'_unc (he ▸ countable_empty)
    have h𝒞'_rec : 𝒞' ⊆ Subcontinuum.katoDerived 𝒞' := fun A ⟨_, hA_cond⟩ ε hε k ↦ by
      have hball_unc : ¬ (Metric.ball A ε ∩ 𝒞').Countable := fun hc ↦
        hA_cond ε hε ((hc.union hdiff_count).mono fun C ⟨hCB, hCC⟩ ↦
          by_cases (fun hC' : C ∈ 𝒞' ↦ Or.inl ⟨hCB, hC'⟩) fun hnot ↦ Or.inr ⟨hCC, hnot⟩)
      have hball_inf : (Metric.ball A ε ∩ 𝒞').Infinite := fun hfin ↦ hball_unc hfin.countable
      obtain ⟨s, hs_sub, hs_card⟩ := hball_inf.exists_subset_card_eq k
      let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
      refine ⟨fun i ↦ (e i).val, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · exact hdisj (hs_sub (e i).property).2.1 (hs_sub (e j).property).2.1
          fun hval ↦ hij (e.injective (Subtype.ext hval))
      · obtain ⟨h_ball, h_mem'⟩ := hs_sub (e i).property
        exact ⟨hnt _ h_mem'.1, h_mem', by simpa [Metric.mem_ball, dist_comm] using h_ball⟩
    have h𝒞'_sub_all : ∀ β : Ordinal.{u}, 𝒞' ⊆ Subcontinuum.katoSeq X β := fun β ↦ by
      induction β using Ordinal.limitRecOn with
      | zero => rw [Subcontinuum.katoSeq_zero]; exact subset_univ _
      | add_one _ ih =>
        rw [Subcontinuum.katoSeq_add_one]
        exact h𝒞'_rec.trans (Subcontinuum.katoDerived_mono ih)
      | limit _ ho ih =>
        rw [Subcontinuum.katoSeq_of_isSuccLimit ho]
        exact subset_iInter₂ fun γ hγ ↦ ih γ hγ
    obtain ⟨A₀, hA₀⟩ := h𝒞'_ne
    exact absurd (h𝒞'_sub_all α hA₀) (by simp [hα_empty])

end TopologicalSpace
