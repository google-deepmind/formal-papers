module

public import PaperLib.MeasureTheory.Geometric.AlbertiRepresentation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.TietzeExtension

/-!
# Bounded `[1, M]`-Bi-Lipschitz Curve Fragments and Barycenter Hull

This module develops bounded `[1, M]`-bi-Lipschitz curve fragments and the weak-\* compact
barycenter hull used in Bate's Hahn–Banach Alberti decomposition theorem:

1. **Bounded `[1, M]`-bi-Lipschitz curve fragments (`BoundedBiLipCurve`)**: nonempty
   compact-domain fragments $\gamma : \mathrm{dom}(\gamma) \to K$ with
   $\mathrm{dom}(\gamma) \subseteq [0, L_{\max}]$ and
   $|s - t| \le \mathrm{dist}(\gamma(s), \gamma(t)) \le M |s - t|$. Identifying fragments with their
   graphs in `NonemptyCompacts (WithLp 2 (ℝ × K))` yields compactness, second-countability, and
   Polishness whenever `K` is compact, together with closedness of lower domain-measure
   constraints $\mathcal{L}^1(\mathrm{dom}(\gamma)) \ge \delta_0$, range-containment constraints,
   and directional speed cones.
2. **Pushforward continuity and weak-\* compact barycenter hull**: for a closed fragment cone
   $\Gamma_0$ and mass-density bound $M_0 \ge 1 / \delta_0$, the pushforward map
   $(\gamma, \sigma) \mapsto \gamma_\# \sigma$ into `WeakDual ℝ C(K, ℝ)` is continuous on the
   compact admissible pair space $\{(\gamma, \sigma) : \gamma \in \Gamma_0,
   \sigma(\mathrm{dom}\,\gamma) = 1, \sigma \le M_0 \mathcal{L}^1\}$, and its barycenter hull
   $\mathcal{C}_1$ over probability measures is convex and weak-\* compact.

## Main declarations

- `MeasureTheory.BoundedBiLipCurve`, `MeasureTheory.BoundedBiLipCurve.graph`,
  `MeasureTheory.BoundedBiLipCurve.isClosedEmbedding_graph`,
  `MeasureTheory.BoundedBiLipCurve.instCompactSpace`,
  `MeasureTheory.BoundedBiLipCurve.instSecondCountableTopology`,
  `MeasureTheory.BoundedBiLipCurve.isClosed_le_volume_dom`,
  `MeasureTheory.BoundedBiLipCurve.isClosed_image_subset`,
  `MeasureTheory.BoundedBiLipCurve.isClosed_directionalSpeed`,
  `MeasureTheory.BoundedBiLipCurve.map_volume_le_hausdorffMeasure`,
  `MeasureTheory.BoundedBiLipAlbertiRep`, `MeasureTheory.HasBoundedBiLipAlbertiRep`:
  bounded `[1, M]`-bi-Lipschitz curve fragments, compact graph hyperspace, closed cones, and
  `[1, M]` Alberti representations.
- `MeasureTheory.AdmissibleCurveMeasure`, `MeasureTheory.curvePushforward`,
  `MeasureTheory.continuous_curvePushforward`, `MeasureTheory.curveBarycenter`,
  `MeasureTheory.continuous_curveBarycenter`, `MeasureTheory.albertiBarycenterHull`,
  `MeasureTheory.convex_albertiBarycenterHull`, `MeasureTheory.isCompact_albertiBarycenterHull`:
  admissible curve-measure pairs, pushforward continuity, and convex weak-\* compact barycenter
  hull.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace ProbabilityTheory
  BoundedContinuousFunction
open scoped ENNReal NNReal Topology InnerProductSpace BoundedContinuousFunction

namespace MeasureTheory

/-! ### Part 1: Bounded `[1, M]`-Bi-Lipschitz Curve Fragments and Compact Graph Space -/

section BoundedBiLipDefs

/-- A bounded `[1, M]`-bi-Lipschitz curve fragment in a metric space `K` consists of a nonempty
compact domain `dom ⊆ [0, Lmax]` and a map `toFun : dom → K` satisfying
`|s - t| ≤ dist (toFun s) (toFun t) ≤ M * |s - t|`. -/
structure BoundedBiLipCurve (K : Type*) [MetricSpace K] (M Lmax : ℝ) where
  /-- The parameter domain $\mathrm{dom}(\gamma) \subseteq [0, L_{\max}]$. -/
  dom : Set ℝ
  /-- Nonemptiness of the parameter domain. -/
  dom_nonempty : dom.Nonempty
  /-- Compactness of the parameter domain. -/
  dom_isCompact : IsCompact dom
  /-- Uniform domain bound `dom ⊆ Icc 0 Lmax`. -/
  dom_subset : dom ⊆ Icc 0 Lmax
  /-- Underlying curve map `toFun : dom → K`. -/
  toFun : dom → K
  /-- Lower `1`-antilipschitz bound `|s - t| ≤ dist (toFun s) (toFun t)`. -/
  dist_ge : ∀ s t : dom, |(s : ℝ) - (t : ℝ)| ≤ dist (toFun s) (toFun t)
  /-- Upper `M`-Lipschitz bound `dist (toFun s) (toFun t) ≤ M * |s - t|`. -/
  dist_le : ∀ s t : dom, dist (toFun s) (toFun t) ≤ M * |(s : ℝ) - (t : ℝ)|

namespace BoundedBiLipCurve

variable {K : Type*} [MetricSpace K] {M Lmax : ℝ}

/-- Two bounded `[1, M]`-bi-Lipschitz curve fragments are equal iff they have the same domain and
agree pointwise on it. -/
theorem ext_iff {γ₁ γ₂ : BoundedBiLipCurve K M Lmax} :
    γ₁ = γ₂ ↔ ∃ h : γ₁.dom = γ₂.dom, ∀ t : γ₁.dom, γ₁.toFun t =
        γ₂.toFun ⟨t.val, h ▸ t.property⟩ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
  cases γ₁; cases γ₂; rintro ⟨h, hf⟩; dsimp only at h hf; subst h
  simp only [mk.injEq, heq_eq_eq, true_and]; exact funext hf

/-- Single-point bounded curve fragment `{0} → K` sending `0` to `x₀` when `0 ≤ Lmax`. -/
def single (x₀ : K) (hL : 0 ≤ Lmax) : BoundedBiLipCurve K M Lmax where
  dom := {0}
  dom_nonempty := Set.singleton_nonempty 0
  dom_isCompact := isCompact_singleton
  dom_subset := Set.singleton_subset_iff.mpr ⟨le_rfl, hL⟩
  toFun _ := x₀
  dist_ge s t := by simp [Subsingleton.elim s t]
  dist_le s t := by simp [Subsingleton.elim s t]

@[simp] lemma dom_single (x₀ : K) (hL : 0 ≤ Lmax) : (single (M := M) x₀ hL).dom = {0} := rfl

/-- Every bounded `[1, M]`-bi-Lipschitz fragment is `1`-antilipschitz. -/
theorem antilipschitzWith (γ : BoundedBiLipCurve K M Lmax) : AntilipschitzWith 1 γ.toFun :=
  AntilipschitzWith.of_le_mul_dist fun s t ↦ by
    simpa [Subtype.dist_eq, Real.dist_eq] using γ.dist_ge s t

/-- Every bounded `[1, M]`-bi-Lipschitz fragment is `⟨max 0 M, _⟩`-Lipschitz. -/
theorem lipschitzWith (γ : BoundedBiLipCurve K M Lmax) :
    LipschitzWith ⟨max 0 M, le_max_left 0 M⟩ γ.toFun :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    calc dist (γ.toFun s) (γ.toFun t) ≤ M * |(s : ℝ) - (t : ℝ)| := γ.dist_le s t
      _ ≤ max 0 M * |(s : ℝ) - (t : ℝ)| :=
        mul_le_mul_of_nonneg_right (le_max_right 0 M) (abs_nonneg _)
      _ = (⟨max 0 M, le_max_left 0 M⟩ : ℝ≥0) * dist s t := by
        simp [Subtype.dist_eq, Real.dist_eq]

/-- Continuity of `γ.toFun`. -/
theorem continuous_toFun (γ : BoundedBiLipCurve K M Lmax) : Continuous γ.toFun :=
  γ.lipschitzWith.continuous

/-- Injectivity of `γ.toFun`. -/
theorem injective_toFun (γ : BoundedBiLipCurve K M Lmax) : Injective γ.toFun :=
  γ.antilipschitzWith.injective

/-- The compact image `γ.image = Set.range γ.toFun ⊆ K`. -/
def image (γ : BoundedBiLipCurve K M Lmax) : Set K := Set.range γ.toFun

lemma image_def (γ : BoundedBiLipCurve K M Lmax) : γ.image = Set.range γ.toFun := rfl

@[simp, grind =] lemma mem_image_iff {γ : BoundedBiLipCurve K M Lmax} {x : K} :
    x ∈ γ.image ↔ ∃ t : γ.dom, γ.toFun t = x := Iff.rfl

/-- Nonemptiness of `γ.image`. -/
theorem image_nonempty (γ : BoundedBiLipCurve K M Lmax) : γ.image.Nonempty :=
  have := γ.dom_nonempty.to_subtype; Set.range_nonempty γ.toFun

/-- Compactness of `γ.image`. -/
theorem isCompact_image (γ : BoundedBiLipCurve K M Lmax) : IsCompact γ.image :=
  have := isCompact_iff_compactSpace.mp γ.dom_isCompact; isCompact_range γ.continuous_toFun

/-- Inclusion of parameters `t ∈ γ.dom` into `[0, Lmax]`. -/
def toIcc (γ : BoundedBiLipCurve K M Lmax) (t : γ.dom) : Icc (0 : ℝ) Lmax :=
    ⟨t.val, γ.dom_subset t.property⟩

/-- Convert a `BoundedBiLipCurve K M Lmax` to a `CurveFragment K` when `M ≤ 4`. -/
noncomputable def toCurveFragment (γ : BoundedBiLipCurve K M Lmax) (hM4 : M ≤ 4) :
    CurveFragment K :=
  CurveFragment.ofBiLipschitz γ.dom_nonempty γ.dom_isCompact (c := 1) (L := max 1 M)
    zero_lt_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
    (by rw [show (4 * 1 : ℝ) = 4 from mul_one 4]; exact max_le (by norm_num) hM4)
    (fun s t ↦ by simpa using γ.dist_ge s t)
    (fun s t ↦ (γ.dist_le s t).trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (abs_nonneg _)))

/-- The graph map `t ↦ (t, γ t)` into `CurveGraphPoint K = WithLp 2 (ℝ × K)`. -/
def graphMap (γ : BoundedBiLipCurve K M Lmax) (t : γ.dom) : CurveGraphPoint K :=
  WithLp.toLp 2 ((t : ℝ), γ.toFun t)

@[simp] lemma graphMap_fst (γ : BoundedBiLipCurve K M Lmax) (t : γ.dom) :
    (γ.graphMap t).fst = (t : ℝ) := rfl

@[simp] lemma graphMap_snd (γ : BoundedBiLipCurve K M Lmax) (t : γ.dom) :
    (γ.graphMap t).snd = γ.toFun t := rfl

/-- Continuity of `graphMap`. -/
theorem continuous_graphMap (γ : BoundedBiLipCurve K M Lmax) : Continuous γ.graphMap :=
  (WithLp.prod_continuous_toLp 2 ℝ K).comp (continuous_subtypeVal.prodMk γ.continuous_toFun)

/-- The compact graph `γ.graph` in `NonemptyCompacts (CurveGraphPoint K)`. -/
def graph (γ : BoundedBiLipCurve K M Lmax) : NonemptyCompacts (CurveGraphPoint K) :=
  ⟨⟨Set.range γ.graphMap,
      have := isCompact_iff_compactSpace.mp γ.dom_isCompact; isCompact_range γ.continuous_graphMap⟩,
    have := γ.dom_nonempty.to_subtype; Set.range_nonempty γ.graphMap⟩

lemma coe_graph (γ : BoundedBiLipCurve K M Lmax) :
    (γ.graph : Set (CurveGraphPoint K)) = Set.range γ.graphMap := rfl

@[simp, grind =] lemma mem_graph_iff {γ : BoundedBiLipCurve K M Lmax} {p : CurveGraphPoint K} :
    p ∈ γ.graph ↔ ∃ t : γ.dom, γ.graphMap t = p := Iff.rfl

/-- `BoundedBiLipCurve.graph` is injective. -/
theorem graph_injective : Injective (graph (K := K) (M := M) (Lmax := Lmax)) := by
  intro γ₁ γ₂ h
  have hset : (γ₁.graph : Set (CurveGraphPoint K)) = γ₂.graph := congrArg SetLike.coe h
  have hdom : γ₁.dom = γ₂.dom := by
    ext s; constructor <;> intro hs
    · rcases (hset ▸ ⟨⟨s, hs⟩, rfl⟩ : γ₁.graphMap ⟨s, hs⟩ ∈ (γ₂.graph : Set _)) with ⟨t, ht⟩
      exact (by simpa using congrArg WithLp.fst ht : (t : ℝ) = s) ▸ t.property
    · rcases (hset.symm ▸ ⟨⟨s, hs⟩, rfl⟩ : γ₂.graphMap ⟨s, hs⟩ ∈ (γ₁.graph : Set _)) with ⟨t, ht⟩
      exact (by simpa using congrArg WithLp.fst ht : (t : ℝ) = s) ▸ t.property
  refine ext_iff.mpr ⟨hdom, fun t ↦ ?_⟩
  rcases (hset ▸ ⟨t, rfl⟩ : γ₁.graphMap t ∈ (γ₂.graph : Set _)) with ⟨s, hs⟩
  have hsub : s = ⟨t.val, hdom ▸ t.property⟩ := Subtype.ext (congrArg WithLp.fst hs)
  exact (hsub ▸ congrArg WithLp.snd hs).symm

/-- Metric space structure on `BoundedBiLipCurve K M Lmax` induced by Hausdorff graph distance. -/
noncomputable instance instMetricSpace : MetricSpace (BoundedBiLipCurve K M Lmax) :=
  MetricSpace.induced graph graph_injective inferInstance

/-- Distance between fragments equals Hausdorff distance between their graphs. -/
theorem dist_eq (γ₁ γ₂ : BoundedBiLipCurve K M Lmax) :
    dist γ₁ γ₂ = hausdorffDist (γ₁.graph : Set (CurveGraphPoint K)) γ₂.graph :=
  TopologicalSpace.NonemptyCompacts.dist_eq

/-- `BoundedBiLipCurve.graph` is an isometry. -/
theorem isometry_graph : Isometry (graph (K := K) (M := M) (Lmax := Lmax)) := fun _ _ ↦ rfl

private lemma exists_graphMap_dist_le (γ : BoundedBiLipCurve K M Lmax) (p : CurveGraphPoint K)
    (A : NonemptyCompacts (CurveGraphPoint K)) (hp : p ∈ (A : Set (CurveGraphPoint K))) :
    ∃ s : γ.dom, dist p (γ.graphMap s) ≤
      hausdorffDist (A : Set (CurveGraphPoint K)) γ.graph := by
  obtain ⟨q, hq, hq_min⟩ := γ.graph.isCompact.exists_isMinOn γ.graph.nonempty
    (continuous_const.dist continuous_id).continuousOn
  rcases mem_graph_iff.mp hq with ⟨s, rfl⟩
  refine ⟨s, le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hp (edist_ne_top A γ.graph))⟩
  exact (Metric.le_infDist γ.graph.nonempty).mpr fun z hz ↦ hq_min hz

/-- Every parameter `t ∈ γ'.dom` is within `ε` in both coordinate and image of some `s ∈ γ.dom`
whenever `dist γ' γ < ε`. -/
theorem exists_graph_coord_lt {γ γ' : BoundedBiLipCurve K M Lmax} {ε : ℝ}
    (hdist : dist γ' γ < ε) (t : γ'.dom) :
    ∃ s : γ.dom, |(t : ℝ) - (s : ℝ)| < ε ∧ dist (γ'.toFun t) (γ.toFun s) < ε := by
  obtain ⟨s, hs⟩ := exists_graphMap_dist_le γ (γ'.graphMap t) γ'.graph ⟨t, rfl⟩
  have h : dist (γ'.graphMap t) (γ.graphMap s) < ε :=
    hs.trans_lt (by simpa [BoundedBiLipCurve.dist_eq] using hdist)
  exact ⟨s, by simpa [Real.dist_eq] using (WithLp.dist_fst_le _ _).trans_lt h,
    (WithLp.dist_snd_le _ _).trans_lt h⟩

/-- The graph range `Set.range graph` is closed in `NonemptyCompacts (CurveGraphPoint K)`. -/
theorem isClosed_range_graph : IsClosed (Set.range (graph (K := K) (M := M) (Lmax := Lmax))) := by
  rw [← closure_subset_iff_isClosed]; intro A hA
  have hbilip : ∀ p ∈ (A : Set (CurveGraphPoint K)), ∀ q ∈ (A : Set (CurveGraphPoint K)),
      |p.fst - q.fst| ≤ dist p.snd q.snd ∧ dist p.snd q.snd ≤ M * |p.fst - q.fst| :=
    fun p hp q hq ↦ by
    have happrox : ∀ ε > 0, |p.fst - q.fst| ≤ dist p.snd q.snd + 4 * ε ∧
        dist p.snd q.snd ≤ M * |p.fst - q.fst| + (2 + 2 * |M|) * ε := fun ε hε ↦ by
      obtain ⟨_, ⟨γ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hA ε hε
      rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hdist
      obtain ⟨s, hps⟩ := exists_graphMap_dist_le γ p A hp
      obtain ⟨t, hqt⟩ := exists_graphMap_dist_le γ q A hq
      have hps_t : |p.fst - (s : ℝ)| < ε := by
        simpa [Real.dist_eq] using (WithLp.dist_fst_le p _).trans_lt (hps.trans_lt hdist)
      have hqt_t : |q.fst - (t : ℝ)| < ε := by
        simpa [Real.dist_eq] using (WithLp.dist_fst_le q _).trans_lt (hqt.trans_lt hdist)
      have hps_x : dist p.snd (γ.toFun s) < ε :=
        (WithLp.dist_snd_le p _).trans_lt (hps.trans_lt hdist)
      have hqt_x : dist q.snd (γ.toFun t) < ε :=
        (WithLp.dist_snd_le q _).trans_lt (hqt.trans_lt hdist)
      have h_st : |(s : ℝ) - (t : ℝ)| ≤ |p.fst - q.fst| + 2 * ε := by
        linarith [abs_sub_le (s : ℝ) p.fst (t : ℝ), abs_sub_le p.fst q.fst (t : ℝ),
          abs_sub_comm (s : ℝ) p.fst]
      have h_pq : |p.fst - q.fst| ≤ |(s : ℝ) - (t : ℝ)| + 2 * ε := by
        linarith [abs_sub_le p.fst (s : ℝ) q.fst, abs_sub_le (s : ℝ) (t : ℝ) q.fst,
          abs_sub_comm (t : ℝ) q.fst]
      have hx_st : dist (γ.toFun s) (γ.toFun t) ≤ dist p.snd q.snd + 2 * ε := by
        linarith [dist_triangle4 (γ.toFun s) p.snd q.snd (γ.toFun t),
          dist_comm (γ.toFun s) p.snd]
      have hx_pq : dist p.snd q.snd ≤ dist (γ.toFun s) (γ.toFun t) + 2 * ε := by
        linarith [dist_triangle4 p.snd (γ.toFun s) (γ.toFun t) q.snd,
          dist_comm (γ.toFun t) q.snd]
      have hM_mul : M * |(s : ℝ) - (t : ℝ)| ≤ M * |p.fst - q.fst| + 2 * |M| * ε := by
        rcases le_total 0 M with hM0 | hM0
        · rw [abs_of_nonneg hM0]; nlinarith
        · rw [abs_of_nonpos hM0]; nlinarith
      exact ⟨by linarith [γ.dist_ge s t], by linarith [γ.dist_le s t]⟩
    refine ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(happrox (ε / 4) (by positivity)).1],
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hc : 0 < 2 + 2 * |M| := by positivity
    linarith [(happrox (ε / (2 + 2 * |M|)) (div_pos hε hc)).2,
      show (2 + 2 * |M|) * (ε / (2 + 2 * |M|)) = ε by field_simp]
  let D : Set ℝ := WithLp.fst '' (A : Set (CurveGraphPoint K))
  have hD_sub : D ⊆ Icc 0 Lmax := by
    rintro t ⟨p, hp, rfl⟩; rw [← isClosed_Icc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨_, ⟨γ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hA ε hε
    rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hdist
    obtain ⟨s, hps⟩ := exists_graphMap_dist_le γ p A hp
    exact ⟨(s : ℝ), γ.dom_subset s.property, by
      simpa [Real.dist_eq] using (WithLp.dist_fst_le p _).trans_lt (hps.trans_lt hdist)⟩
  have hex : ∀ t : D, ∃ p ∈ (A : Set (CurveGraphPoint K)), p.fst = (t : ℝ) := fun t ↦ t.property
  let f : D → K := fun t ↦ (hex t).choose.snd
  have hf_mem : ∀ t : D, WithLp.toLp 2 ((t : ℝ), f t) ∈ (A : Set (CurveGraphPoint K)) := fun t ↦
    (WithLp.ofLp_injective 2 (Prod.ext (hex t).choose_spec.2.symm rfl) :
      WithLp.toLp 2 ((t : ℝ), f t) = (hex t).choose) ▸ (hex t).choose_spec.1
  refine ⟨⟨D, A.nonempty.image _, A.isCompact.image (WithLp.continuous_fst 2 ℝ K), hD_sub, f,
    fun s t ↦ (hbilip _ (hf_mem s) _ (hf_mem t)).1,
    fun s t ↦ (hbilip _ (hf_mem s) _ (hf_mem t)).2⟩, NonemptyCompacts.ext ?_⟩
  ext p; simp only [SetLike.mem_coe, mem_graph_iff]
  refine ⟨fun ⟨t, h⟩ ↦ h ▸ hf_mem t, fun hp ↦ ⟨⟨p.fst, p, hp, rfl⟩, ?_⟩⟩
  exact WithLp.ofLp_injective 2 (Prod.ext rfl (dist_le_zero.mp (by
    simpa using (hbilip _ (hf_mem ⟨p.fst, p, hp, rfl⟩) p hp).2)))

/-- `BoundedBiLipCurve.graph` is a closed embedding into
`NonemptyCompacts (CurveGraphPoint K)`. -/
theorem isClosedEmbedding_graph :
    Topology.IsClosedEmbedding (graph (K := K) (M := M) (Lmax := Lmax)) :=
  ⟨isometry_graph.isEmbedding, isClosed_range_graph⟩

/-- Compactness of `BoundedBiLipCurve K M Lmax` whenever `K` is compact. -/
instance instCompactSpace [CompactSpace K] : CompactSpace (BoundedBiLipCurve K M Lmax) := by
  let S : Set (CurveGraphPoint K) := {p : CurveGraphPoint K | p.fst ∈ Icc (0 : ℝ) Lmax}
  have hS_comp : IsCompact S := by
    have heq : S = (WithLp.equiv 2 (ℝ × K)).symm '' (Icc (0 : ℝ) Lmax ×ˢ univ) := by
      ext p; exact ⟨fun hp ↦ ⟨(p.fst, p.snd), ⟨hp, mem_univ _⟩, rfl⟩,
        by rintro ⟨⟨a, x⟩, ⟨ha, _⟩, rfl⟩; exact ha⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_univ).image (WithLp.prod_continuous_toLp 2 ℝ K)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  let ι : NonemptyCompacts S → NonemptyCompacts (CurveGraphPoint K) :=
    NonemptyCompacts.map Subtype.val continuous_subtypeVal
  have hsub : Set.range (graph (K := K) (M := M) (Lmax := Lmax)) ⊆ Set.range ι := by
    rintro _ ⟨γ, rfl⟩
    refine ⟨⟨⟨Subtype.val ⁻¹' γ.graph,
        (γ.graph.isCompact.isClosed.preimage continuous_subtypeVal).isCompact⟩,
        ⟨⟨γ.graphMap ⟨_, γ.dom_nonempty.some_mem⟩, γ.dom_subset γ.dom_nonempty.some_mem⟩,
          ⟨_, rfl⟩⟩⟩, NonemptyCompacts.ext ?_⟩
    ext p; exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨⟨p, by
      rcases hp with ⟨t, rfl⟩; exact γ.dom_subset t.property⟩, hp, rfl⟩⟩
  refine isCompact_univ_iff.mp
    ((isClosedEmbedding_graph.isInducing.isCompact_iff (s := Set.univ)).mpr ?_)
  rw [Set.image_univ]
  exact (isCompact_range continuous_subtypeVal.nonemptyCompacts_map).of_isClosed_subset
    isClosed_range_graph hsub

/-- Second-countability of `BoundedBiLipCurve K M Lmax` whenever `K` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology K] :
    SecondCountableTopology (BoundedBiLipCurve K M Lmax) :=
  let _ : SecondCountableTopology (CurveGraphPoint K) :=
    (WithLp.homeomorphProd 2 ℝ K).isEmbedding.secondCountableTopology
  isClosedEmbedding_graph.isEmbedding.secondCountableTopology

/-- Polishness of `BoundedBiLipCurve K M Lmax` whenever `K` is Polish. -/
instance instPolishSpace [PolishSpace K] : PolishSpace (BoundedBiLipCurve K M Lmax) :=
  let _ : PolishSpace (CurveGraphPoint K) :=
    (WithLp.homeomorphProd 2 ℝ K).isClosedEmbedding.polishSpace
  isClosedEmbedding_graph.polishSpace

/-- Canonical Borel measurable space on `BoundedBiLipCurve K M Lmax`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (BoundedBiLipCurve K M Lmax) :=
  borel (BoundedBiLipCurve K M Lmax)

/-- `BoundedBiLipCurve K M Lmax` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (BoundedBiLipCurve K M Lmax) := ⟨rfl⟩

/-- Upper semicontinuity of `γ ↦ volume γ.dom`: `{γ | δ₀ ≤ volume γ.dom}` is closed. -/
theorem isClosed_le_volume_dom (δ₀ : ℝ≥0∞) :
    IsClosed {γ : BoundedBiLipCurve K M Lmax | δ₀ ≤ volume γ.dom} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro γ hγ
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hγ
  obtain ⟨U, hdomU, hU_open, hU_lt⟩ := γ.dom_isCompact.exists_isOpen_lt_of_lt δ₀ hγ
  obtain ⟨ε, hε_pos, hthick⟩ := γ.dom_isCompact.exists_thickening_subset_open hU_open hdomU
  refine ⟨ε, hε_pos, fun γ' hγ' ↦ ?_⟩; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  refine (measure_mono fun t ht ↦ hthick <| Metric.mem_thickening_iff.mpr ?_).trans_lt hU_lt
  obtain ⟨s, hs, _⟩ := exists_graph_coord_lt (mem_ball.mp hγ') ⟨t, ht⟩
  exact ⟨(s : ℝ), s.property, by simpa [Real.dist_eq] using hs⟩

/-- Closedness of `{γ | γ.image ⊆ F}` for every closed set `F ⊆ K`. -/
theorem isClosed_image_subset {F : Set K} (hF : IsClosed F) :
    IsClosed {γ : BoundedBiLipCurve K M Lmax | γ.image ⊆ F} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro γ hγ
  simp only [mem_compl_iff, mem_ofPred_eq, not_subset] at hγ
  obtain ⟨x, ⟨t, rfl⟩, hxF⟩ := hγ
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl _ hxF
  refine ⟨ε, hε_pos, fun γ' hγ' ↦ ?_⟩; simp only [mem_compl_iff, mem_ofPred_eq, not_subset]
  obtain ⟨s, _, hsx⟩ := exists_graph_coord_lt (by simpa [mem_ball, dist_comm] using hγ') t
  exact ⟨γ'.toFun s, ⟨s, rfl⟩, hball (by rwa [mem_ball, dist_comm])⟩

/-- Closedness of the directional speed cone
`{γ | ∀ s t : γ.dom, (s : ℝ) ≤ t → β * (t - s) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), v⟫_ℝ}`
for continuous `f : K → V`. -/
theorem isClosed_directionalSpeed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : K → V} (hf : Continuous f) (v : V) (β : ℝ) :
    IsClosed {γ : BoundedBiLipCurve K M Lmax |
      ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
        β * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), v⟫_ℝ} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro γ hγ
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hγ
  obtain ⟨s, t, hst, hlt⟩ := hγ
  let Δ : ℝ := β * ((t : ℝ) - (s : ℝ)) - ⟪f (γ.toFun t) - f (γ.toFun s), v⟫_ℝ
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ :=
    Metric.continuous_iff.mp hf (γ.toFun s) (Δ / (8 * (‖v‖ + 1))) (div_pos hΔ_pos (by positivity))
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ :=
    Metric.continuous_iff.mp hf (γ.toFun t) (Δ / (8 * (‖v‖ + 1))) (div_pos hΔ_pos (by positivity))
  have hst_lt : (s : ℝ) < (t : ℝ) := lt_of_le_of_ne hst fun heq ↦ by
    have : s = t := Subtype.ext heq; subst this; simp [Δ] at hΔ_pos
  let ε : ℝ := min (min δ_f δ_g) (min (Δ / (4 * (|β| + 1))) (((t : ℝ) - (s : ℝ)) / 3))
  refine ⟨ε, lt_min (lt_min hδ_f_pos hδ_g_pos) (lt_min (div_pos hΔ_pos (by positivity))
    (by linarith)), fun γ' hγ' ↦ ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le]; rw [mem_ball, dist_comm] at hγ'
  obtain ⟨s', hs'_t, hs'_x⟩ := exists_graph_coord_lt hγ' s
  obtain ⟨t', ht'_t, ht'_x⟩ := exists_graph_coord_lt hγ' t
  rw [abs_sub_comm] at hs'_t ht'_t
  have hfs' : dist (f (γ'.toFun s')) (f (γ.toFun s)) < Δ / (8 * (‖v‖ + 1)) :=
    hδ_f _ (by rw [dist_comm]; exact hs'_x.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hft' : dist (f (γ'.toFun t')) (f (γ.toFun t)) < Δ / (8 * (‖v‖ + 1)) :=
    hδ_g _ (by rw [dist_comm]; exact ht'_x.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h_inner_err : |⟪f (γ'.toFun t') - f (γ'.toFun s'), v⟫_ℝ -
      ⟪f (γ.toFun t) - f (γ.toFun s), v⟫_ℝ| ≤ Δ / 4 := by
    rw [show ⟪f (γ'.toFun t') - f (γ'.toFun s'), v⟫_ℝ - ⟪f (γ.toFun t) - f (γ.toFun s), v⟫_ℝ =
      ⟪(f (γ'.toFun t') - f (γ.toFun t)) - (f (γ'.toFun s') - f (γ.toFun s)), v⟫_ℝ by
        rw [← inner_sub_left]; congr 1; abel]
    calc |⟪(f (γ'.toFun t') - f (γ.toFun t)) - (f (γ'.toFun s') - f (γ.toFun s)), v⟫_ℝ|
        ≤ ‖(f (γ'.toFun t') - f (γ.toFun t)) - (f (γ'.toFun s') - f (γ.toFun s))‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (dist (f (γ'.toFun t')) (f (γ.toFun t)) + dist (f (γ'.toFun s')) (f (γ.toFun s))) *
            ‖v‖ := by gcongr; simpa [dist_eq_norm] using norm_sub_le _ _
      _ ≤ (Δ / (8 * (‖v‖ + 1)) + Δ / (8 * (‖v‖ + 1))) * ‖v‖ := by gcongr
      _ = Δ / 4 * (‖v‖ / (‖v‖ + 1)) := by field_simp; ring
      _ ≤ Δ / 4 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
  have h_time_err : |β * ((t' : ℝ) - (s' : ℝ)) - β * ((t : ℝ) - (s : ℝ))| ≤ Δ / 2 := by
    rw [← mul_sub, abs_mul]
    have hdiff : |((t' : ℝ) - (s' : ℝ)) - ((t : ℝ) - (s : ℝ))| < 2 * ε := by
      rw [show ((t' : ℝ) - (s' : ℝ)) - ((t : ℝ) - (s : ℝ)) =
        ((t' : ℝ) - (t : ℝ)) - ((s' : ℝ) - (s : ℝ)) by ring]
      linarith [abs_sub ((t' : ℝ) - (t : ℝ)) ((s' : ℝ) - (s : ℝ))]
    have hε_le : ε ≤ Δ / (4 * (|β| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc |β| * |((t' : ℝ) - (s' : ℝ)) - ((t : ℝ) - (s : ℝ))|
        ≤ |β| * (2 * (Δ / (4 * (|β| + 1)))) := by gcongr; linarith
      _ = (Δ / 2) * (|β| / (|β| + 1)) := by field_simp; ring
      _ ≤ Δ / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨s', t', ?_, ?_⟩
  · have := (abs_lt.mp hs'_t).2; have := (abs_lt.mp ht'_t).1
    have : ε ≤ ((t : ℝ) - (s : ℝ)) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · have := (abs_le.mp h_inner_err).2; have := (abs_le.mp h_time_err).1; linarith

end BoundedBiLipCurve

/-- A `[1, M]`-bi-Lipschitz Alberti representation of `μ ⌊ A` using `BoundedBiLipCurve X M Lmax`. -/
structure BoundedBiLipAlbertiRep {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) (M Lmax : ℝ) where
  /-- Probability measure $\mathbb{P}$ on `BoundedBiLipCurve X M Lmax`. -/
  prob : Measure (BoundedBiLipCurve X M Lmax)
  /-- `prob` is a probability measure. -/
  isProbabilityMeasure_prob : IsProbabilityMeasure prob
  /-- Fiber measure $\nu_\gamma$ on $X$ for each fragment $\gamma$. -/
  slice : BoundedBiLipCurve X M Lmax → Measure X
  /-- Each fiber measure satisfies $\nu_\gamma \ll \mathcal{H}^1 \llcorner \mathrm{im}(\gamma)$. -/
  absolutelyContinuous_slice : ∀ γ, slice γ ≪ (μH[1]).restrict γ.image
  /-- Borel measurability of $\gamma \mapsto \nu_\gamma(B)$ for measurable $B$. -/
  measurable_slice_apply : ∀ B : Set X, MeasurableSet B → Measurable (fun γ ↦ slice γ B)
  /-- Reconstruction $\int \nu_\gamma(B) \, d\mathbb{P}(\gamma) = \mu(A \cap B)$. -/
  lintegral_slice_eq : ∀ B : Set X, MeasurableSet B → ∫⁻ γ, slice γ B ∂prob = μ (A ∩ B)

attribute [instance] BoundedBiLipAlbertiRep.isProbabilityMeasure_prob

/-- Predicate asserting that `μ ⌊ A` admits a `[1, M]`-bi-Lipschitz Alberti representation
with domains contained in `[0, Lmax]`. -/
def HasBoundedBiLipAlbertiRep {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) (M Lmax : ℝ) : Prop :=
  Nonempty (BoundedBiLipAlbertiRep μ A M Lmax)

namespace BoundedBiLipAlbertiRep

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {A : Set X} {M Lmax : ℝ}

/-- Restrict a `BoundedBiLipAlbertiRep` to a measurable subset `E ⊆ X`. -/
noncomputable def restrict (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax) {E : Set X}
    (hE : MeasurableSet E) : BoundedBiLipAlbertiRep μ (A ∩ E) M Lmax where
  prob := 𝒜.prob
  isProbabilityMeasure_prob := 𝒜.isProbabilityMeasure_prob
  slice γ := (𝒜.slice γ).restrict E
  absolutelyContinuous_slice γ :=
    (Measure.restrict_le_self (μ := 𝒜.slice γ)).absolutelyContinuous.trans
      (𝒜.absolutelyContinuous_slice γ)
  measurable_slice_apply B hB := by
    simp_rw [Measure.restrict_apply hB]; exact 𝒜.measurable_slice_apply (B ∩ E) (hB.inter hE)
  lintegral_slice_eq B hB := by
    simp_rw [Measure.restrict_apply hB, 𝒜.lintegral_slice_eq (B ∩ E) (hB.inter hE)]
    congr 1; ext; simp [and_assoc, and_comm]

/-- Measure reconstruction over `B ⊆ A` for `BoundedBiLipAlbertiRep`. -/
theorem measure_eq_lintegral_of_subset (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax) {B : Set X}
    (hB : MeasurableSet B) (hBA : B ⊆ A) : μ B = ∫⁻ γ, 𝒜.slice γ B ∂𝒜.prob := by
  rw [𝒜.lintegral_slice_eq B hB, Set.inter_eq_self_of_subset_right hBA]

/-- If `E ⊆ A` is measurable and `𝒜.slice γ E = 0` for `𝒜.prob`-a.e. `γ`, then `μ E = 0`. -/
theorem measure_eq_zero_of_ae_slice_eq_zero (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax) {E : Set X}
    (hE : MeasurableSet E) (hEA : E ⊆ A) (hae : ∀ᵐ γ ∂𝒜.prob, 𝒜.slice γ E = 0) : μ E = 0 := by
  rw [𝒜.measure_eq_lintegral_of_subset hE hEA]
  exact (lintegral_eq_zero_iff (𝒜.measurable_slice_apply E hE)).mpr hae

private lemma measurable_lintegral_slice (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax)
    {w : X → ℝ≥0∞} (hw : Measurable w) : Measurable (fun γ ↦ ∫⁻ x, w x ∂𝒜.slice γ) :=
  Measurable.ennreal_induction (motive := fun w ↦ Measurable fun γ ↦ ∫⁻ x, w x ∂𝒜.slice γ)
    (fun c s hs ↦ by
      simp_rw [lintegral_indicator hs, setLIntegral_const]
      exact measurable_const.mul (𝒜.measurable_slice_apply s hs))
    (fun a b _ ha _ hba hbb ↦ by simp_rw [Pi.add_apply, lintegral_add_left ha]; exact hba.add hbb)
    (fun f hf hmono hm ↦ by simp_rw [lintegral_iSup hf hmono]; exact Measurable.iSup hm) hw

/-- Lebesgue integration against a `BoundedBiLipAlbertiRep` commutes with `∫⁻`. -/
theorem lintegral_eq_lintegral_slice (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in A, g x ∂μ = ∫⁻ γ, (∫⁻ x, g x ∂𝒜.slice γ) ∂𝒜.prob := by
  have heq_set : ∀ s : Set X, MeasurableSet s →
      (μ.restrict A) s = ∫⁻ γ, 𝒜.slice γ s ∂𝒜.prob := fun s hs ↦ by
    rw [Measure.restrict_apply hs, Set.inter_comm, 𝒜.lintegral_slice_eq s hs]
  refine Measurable.ennreal_induction (motive := fun g ↦
    ∫⁻ x in A, g x ∂μ = ∫⁻ γ, (∫⁻ x, g x ∂𝒜.slice γ) ∂𝒜.prob) ?_ ?_ ?_ hg
  · intro c s hs; simp only [lintegral_indicator hs, setLIntegral_const]
    rw [heq_set s hs, lintegral_const_mul c (𝒜.measurable_slice_apply s hs)]
  · intro u v _ hu _ hu' hv'; simp only [Pi.add_apply]; rw [lintegral_add_left hu]
    simp_rw [lintegral_add_left hu]
    rw [lintegral_add_left (𝒜.measurable_lintegral_slice hu), hu', hv']
  · intro f hf hmono hind
    have hmonog : Monotone fun n γ ↦ ∫⁻ x, f n x ∂𝒜.slice γ :=
      fun _ _ hmn γ ↦ lintegral_mono (hmono hmn)
    rw [lintegral_iSup hf hmono]; simp_rw [lintegral_iSup hf hmono]
    rw [lintegral_iSup (fun n ↦ 𝒜.measurable_lintegral_slice (hf n)) hmonog]; exact iSup_congr hind

end BoundedBiLipAlbertiRep

end BoundedBiLipDefs

/-! ### Part 2: Pushforward Continuity and Weak-* Compact Barycenter Hull -/

section PushforwardAndHull

variable {K : Type*} [MetricSpace K] {M Lmax : ℝ}

/-- Noncomputable extension of `γ.toFun : γ.dom → K` to all of `ℝ`. -/
noncomputable def BoundedBiLipCurve.extendFun (γ : BoundedBiLipCurve K M Lmax) (t : ℝ) : K := by
  classical exact if ht : t ∈ γ.dom then γ.toFun ⟨t, ht⟩ else γ.toFun ⟨_, γ.dom_nonempty.some_mem⟩

lemma BoundedBiLipCurve.extendFun_apply (γ : BoundedBiLipCurve K M Lmax)
    {t : ℝ} (ht : t ∈ γ.dom) : γ.extendFun t = γ.toFun ⟨t, ht⟩ := by
  classical simp [extendFun, ht]

/-- Measurability of `γ.extendFun : ℝ → K`. -/
theorem BoundedBiLipCurve.measurable_extendFun [MeasurableSpace K] [BorelSpace K]
    (γ : BoundedBiLipCurve K M Lmax) : Measurable γ.extendFun := by
  classical
  refine measurable_of_isClosed fun F hF ↦ ?_
  have hsub : γ.extendFun ⁻¹' F = (Subtype.val '' (γ.toFun ⁻¹' F)) ∪
      (if γ.toFun ⟨_, γ.dom_nonempty.some_mem⟩ ∈ F then (γ.dom)ᶜ else ∅) := by
    ext t; simp only [mem_preimage, mem_union, mem_image]
    by_cases ht : t ∈ γ.dom
    · simp [γ.extendFun_apply ht, ht]
    · split_ifs with h0 <;> simp [extendFun, ht, h0]
  rw [hsub]
  have hc : IsCompact (Subtype.val '' (γ.toFun ⁻¹' F)) := by
    have := isCompact_iff_compactSpace.mp γ.dom_isCompact
    exact (hF.preimage γ.continuous_toFun).isCompact.image continuous_subtypeVal
  refine hc.measurableSet.union ?_
  split_ifs; exacts [γ.dom_isCompact.isClosed.measurableSet.compl, MeasurableSet.empty]

/-- Inverse parameter map `invParam γ : K → ℝ` sending `x ∈ γ.image` to its unique parameter. -/
noncomputable def BoundedBiLipCurve.invParam (γ : BoundedBiLipCurve K M Lmax) (x : K) : ℝ := by
  classical exact if h : ∃ t : γ.dom, γ.toFun t = x then (h.choose : ℝ) else 0

lemma BoundedBiLipCurve.invParam_apply (γ : BoundedBiLipCurve K M Lmax) (t : γ.dom) :
    γ.invParam (γ.toFun t) = (t : ℝ) := by
  classical
  have h : ∃ s : γ.dom, γ.toFun s = γ.toFun t := ⟨t, rfl⟩
  change (@dite ℝ (∃ s : γ.dom, γ.toFun s = γ.toFun t) (Classical.propDecidable _)
    (fun h ↦ (h.choose : ℝ)) (fun _ ↦ 0)) = (t : ℝ)
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg Subtype.val (γ.injective_toFun h.choose_spec)

lemma BoundedBiLipCurve.invParam_eq_zero_of_notMem (γ : BoundedBiLipCurve K M Lmax) {x : K}
    (hx : x ∉ γ.image) : γ.invParam x = 0 := by
  classical
  change (@dite ℝ (∃ s : γ.dom, γ.toFun s = x) (Classical.propDecidable _)
    (fun h ↦ (h.choose : ℝ)) (fun _ ↦ 0)) = 0
  exact dite_eq_right_iff.mpr fun h ↦ absurd (γ.mem_image_iff.mpr h) hx

/-- The inverse parameter map is `1`-Lipschitz on `γ.image`. -/
theorem BoundedBiLipCurve.lipschitzOnWith_invParam (γ : BoundedBiLipCurve K M Lmax) :
    LipschitzOnWith 1 γ.invParam γ.image := by
  rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩
  rw [γ.invParam_apply s, γ.invParam_apply t, edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (γ.dist_ge s t)

/-- Pushing `volume.restrict γ.dom` along `γ.extendFun` is bounded by
`(μH[1]).restrict γ.image`. -/
theorem BoundedBiLipCurve.map_volume_le_hausdorffMeasure [MeasurableSpace K] [BorelSpace K]
    (γ : BoundedBiLipCurve K M Lmax) :
    (volume.restrict γ.dom).map γ.extendFun ≤ (μH[1]).restrict γ.image := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.map_apply γ.measurable_extendFun hE, Measure.restrict_apply hE]
  have hpre : γ.extendFun ⁻¹' E ∩ γ.dom = γ.invParam '' (E ∩ γ.image) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_image]; constructor
    · rintro ⟨htE, ht⟩
      exact ⟨γ.toFun ⟨t, ht⟩, ⟨by simpa [γ.extendFun_apply ht] using htE, ⟨⟨t, ht⟩, rfl⟩⟩,
        γ.invParam_apply ⟨t, ht⟩⟩
    · rintro ⟨x, ⟨hxE, ⟨s, rfl⟩⟩, rfl⟩
      rw [γ.invParam_apply s]; exact ⟨by simpa [γ.extendFun_apply s.property] using hxE, s.property⟩
  rw [Measure.restrict_apply' γ.dom_isCompact.isClosed.measurableSet, hpre, ← hausdorffMeasure_real]
  simpa using (γ.lipschitzOnWith_invParam.mono Set.inter_subset_right).hausdorffMeasure_image_le
    zero_le_one

end PushforwardAndHull

/-- Admissible pairs `(γ, σ)` in `BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc 0 Lmax)`
with `γ ∈ Γ₀`, `σ(γ.dom) = 1`, and `σ ≤ M₀ • volume` (pushed forward to `ℝ`). -/
def AdmissibleCurveMeasure (K : Type*) [MetricSpace K] (M Lmax : ℝ)
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (M₀ : ℝ≥0) :
    Set (BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) :=
  {p | p.1 ∈ Γ₀ ∧
    ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) p.1.dom = 1 ∧
    ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) ≤ (M₀ : ℝ≥0∞) • volume}

lemma mem_admissibleCurveMeasure_iff {K : Type*} [MetricSpace K] {M Lmax : ℝ}
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)} :
    p ∈ AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↔
      p.1 ∈ Γ₀ ∧
        ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) p.1.dom = 1 ∧
        ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) ≤ (M₀ : ℝ≥0∞) • volume :=
  Iff.rfl

section AdmissibleAndPushforward

variable {K : Type*} [MetricSpace K] {M Lmax : ℝ}

/-- Two finite Borel measures on a compact metric space satisfy `μ₁ ≤ μ₂` whenever
`∫ x, φ x ∂μ₁ ≤ ∫ x, φ x ∂μ₂` for every nonnegative continuous function `φ : C(X, ℝ)`. -/
theorem measure_le_of_forall_integral_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ₁ μ₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ φ : C(X, ℝ), 0 ≤ φ → ∫ x, φ x ∂μ₁ ≤ ∫ x, φ x ∂μ₂) : μ₁ ≤ μ₂ := by
  have h_nonneg : 0 ≤ RadonSignedMeasure.ofMeasure μ₂ - RadonSignedMeasure.ofMeasure μ₁ := by
    rw [signedRieszMarkovEquiv_symm_nonneg_iff]; intro φ hφ
    rw [← LinearIsometryEquiv.coe_toLinearEquiv, map_sub, LinearIsometryEquiv.coe_toLinearEquiv,
      _root_.sub_apply, signedRieszMarkovEquiv_symm_ofMeasure,
      signedRieszMarkovEquiv_symm_ofMeasure, sub_nonneg]
    exact h φ hφ
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  have hE_real := RadonSignedMeasure.nonneg_iff.mp h_nonneg E hE
  simp only [RadonSignedMeasure.sub_apply, RadonSignedMeasure.ofMeasure_apply hE,
    sub_nonneg] at hE_real
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hE_real

private lemma measurableSet_image_icc {Lmax : ℝ} {s : Set (Icc (0 : ℝ) Lmax)}
    (hs : MeasurableSet s) : MeasurableSet (Subtype.val '' s) :=
  (MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).measurableSet_image' hs

/-- Reference measure `M₀ • volume.comap Subtype.val` on `Icc (0 : ℝ) Lmax`. -/
noncomputable def iccRefMeasure (Lmax : ℝ) (M₀ : ℝ≥0) : Measure (Icc (0 : ℝ) Lmax) :=
  (M₀ : ℝ≥0∞) • volume.comap Subtype.val

/-- Finiteness of `iccRefMeasure Lmax M₀`. -/
theorem isFiniteMeasure_iccRefMeasure (Lmax : ℝ) (M₀ : ℝ≥0) :
    IsFiniteMeasure (iccRefMeasure Lmax M₀) := by
  refine ⟨?_⟩; rw [iccRefMeasure, smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  rw [Measure.comap_apply _ Subtype.val_injective (fun _ ↦ measurableSet_image_icc) _
    MeasurableSet.univ]
  exact (measure_mono (Subtype.coe_image_subset _ _)).trans_lt isCompact_Icc.measure_lt_top

/-- Pushing a measure on `Icc (0 : ℝ) Lmax` bounded by `M₀ • volume` back along `Subtype.val`
is bounded by `iccRefMeasure Lmax M₀`. -/
theorem le_iccRefMeasure_of_map_le {Lmax : ℝ} {M₀ : ℝ≥0}
    {σ : Measure (Icc (0 : ℝ) Lmax)} (h : σ.map Subtype.val ≤ (M₀ : ℝ≥0∞) • volume) :
    σ ≤ iccRefMeasure Lmax M₀ := Measure.le_iff.mpr fun E hE ↦ by
  have h1 := h (Subtype.val '' E)
  rw [Measure.map_apply measurable_subtypeVal (measurableSet_image_icc hE),
    Set.preimage_image_eq _ Subtype.val_injective, smul_apply, smul_eq_mul] at h1
  simpa [iccRefMeasure, smul_apply, Measure.comap_apply _ Subtype.val_injective
    (fun _ ↦ measurableSet_image_icc) _ hE] using h1

/-- Any measure on `Icc (0 : ℝ) Lmax` bounded by `iccRefMeasure Lmax M₀` pushes forward to
a measure bounded by `M₀ • volume`. -/
theorem map_le_smul_volume_of_le_iccRefMeasure {Lmax : ℝ} {M₀ : ℝ≥0}
    {σ : Measure (Icc (0 : ℝ) Lmax)} (h : σ ≤ iccRefMeasure Lmax M₀) :
    σ.map Subtype.val ≤ (M₀ : ℝ≥0∞) • volume := Measure.le_iff.mpr fun s hs ↦ by
  rw [Measure.map_apply measurable_subtypeVal hs]
  refine (h (Subtype.val ⁻¹' s)).trans ?_
  rw [iccRefMeasure, smul_apply, smul_eq_mul, Measure.comap_apply _ Subtype.val_injective
    (fun _ ↦ measurableSet_image_icc) _ (hs.preimage measurable_subtypeVal),
    smul_apply, smul_eq_mul]
  gcongr; exact Set.image_preimage_subset _ _

/-- Closedness of `AdmissibleCurveMeasure` whenever `Γ₀` is closed. -/
theorem isClosed_admissibleCurveMeasure {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (hΓ₀ : IsClosed Γ₀)
    (M₀ : ℝ≥0) : IsClosed (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) := by
  have h1 : IsClosed {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
      p.1 ∈ Γ₀} := hΓ₀.preimage continuous_fst
  have h2 : IsClosed {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
      ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) p.1.dom = 1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨γ, σ⟩ hp; simp only [mem_compl_iff, mem_ofPred_eq] at hp
    let ν : Measure ℝ := (σ : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    have hle1 : ν γ.dom ≤ 1 := by
      rw [Measure.map_apply measurable_subtypeVal γ.dom_isCompact.isClosed.measurableSet]
      exact (measure_mono (subset_univ _)).trans_eq σ.prop.measure_univ
    obtain ⟨U, hdomU, hU_open, hU_lt⟩ :=
      γ.dom_isCompact.exists_isOpen_lt_of_lt 1 (lt_of_le_of_ne hle1 hp)
    obtain ⟨ε, hε_pos, hthick⟩ := γ.dom_isCompact.exists_thickening_subset_open hU_open hdomU
    let F : Set ℝ := cthickening (ε / 2) γ.dom
    have hFU : F ⊆ U := (cthickening_subset_thickening' hε_pos (half_lt_self hε_pos) _).trans hthick
    have hF_comp : IsCompact F := by
      refine IsCompact.of_isClosed_subset
        (isCompact_Icc : IsCompact (Icc (-(ε / 2 + 1)) (Lmax + ε / 2 + 1)))
        Metric.isClosed_cthickening fun t ht ↦ ?_
      have h_inf : Metric.infEDist t γ.dom < ENNReal.ofReal (ε / 2 + 1) :=
        (Metric.mem_cthickening_iff.mp ht).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      obtain ⟨s, hs, hdist⟩ := Metric.infEDist_lt_iff.mp h_inf
      have hts : |t - s| ≤ ε / 2 + 1 := by
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hdist
        exact hdist.le
      have hsIcc := γ.dom_subset hs
      exact ⟨by linarith [(abs_sub_le_iff.mp hts).2, hsIcc.1],
        by linarith [(abs_sub_le_iff.mp hts).1, hsIcc.2]⟩
    obtain ⟨g, hg_one, _, hg_sub, hg_bounds⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hF_comp hU_open hFU
    let g_bcf : Icc (0 : ℝ) Lmax →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact (g.comp ⟨Subtype.val, continuous_subtypeVal⟩)
    have h_int_lt : ∫ t : Icc (0 : ℝ) Lmax, g_bcf t ∂(σ : Measure _) < 1 := by
      calc ∫ t : Icc (0 : ℝ) Lmax, g_bcf t ∂(σ : Measure _)
          ≤ ∫ t : Icc (0 : ℝ) Lmax,
              (Subtype.val ⁻¹' U).indicator (1 : Icc (0 : ℝ) Lmax → ℝ) t ∂(σ : Measure _) := by
            refine integral_mono (g_bcf.integrable _)
              ((integrable_const (1 : ℝ)).indicator
                (hU_open.preimage continuous_subtypeVal).measurableSet) fun t ↦ ?_
            by_cases htU : (t : ℝ) ∈ U
            · simp [htU, g_bcf, (hg_bounds t.val).2]
            · simp [htU, g_bcf, image_eq_zero_of_notMem_tsupport (fun hs ↦ htU (hg_sub hs))]
        _ = (ν U).toReal := by
            rw [integral_indicator_one (hU_open.preimage continuous_subtypeVal).measurableSet,
              Measure.real_def, ← Measure.map_apply measurable_subtypeVal hU_open.measurableSet]
        _ < 1 := by
            have := hU_lt; rw [← ENNReal.ofReal_toReal (measure_ne_top ν U)] at this
            simpa using ENNReal.ofReal_lt_one.mp this
    have hσ_open : IsOpen {σ' : ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
        ∫ t, g_bcf t ∂(σ' : Measure _) < 1} :=
      isOpen_Iio.preimage (ProbabilityMeasure.continuous_integral g_bcf)
    refine Filter.mem_of_superset (prod_mem_nhds
      (Metric.ball_mem_nhds γ (by positivity : 0 < ε / 3)) (hσ_open.mem_nhds h_int_lt)) ?_
    rintro ⟨γ', σ'⟩ ⟨hγ', hσ'⟩
    dsimp only [mem_ofPred_eq] at hσ'; simp only [mem_compl_iff, mem_ofPred_eq]
    have hdom_sub : γ'.dom ⊆ F := fun t ht ↦ by
      obtain ⟨s, h1, _⟩ := BoundedBiLipCurve.exists_graph_coord_lt (Metric.mem_ball.mp hγ') ⟨t, ht⟩
      refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem s.property).trans ?_)
      rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hle_int : (((σ' : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) γ'.dom).toReal ≤
        ∫ t, g_bcf t ∂(σ' : Measure _) := by
      rw [Measure.map_apply measurable_subtypeVal γ'.dom_isCompact.isClosed.measurableSet,
        ← Measure.real_def, ← integral_indicator_one
          (γ'.dom_isCompact.isClosed.measurableSet.preimage measurable_subtypeVal)]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator
        (γ'.dom_isCompact.isClosed.measurableSet.preimage measurable_subtypeVal))
        (g_bcf.integrable _) fun t ↦ ?_
      by_cases ht : (t : ℝ) ∈ γ'.dom
      · simp [ht, g_bcf, hg_one (hdom_sub ht)]
      · simp [ht, g_bcf, (hg_bounds t.val).1]
    intro heq
    have h1 : (((σ' : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) γ'.dom).toReal = 1 := by
      simp [heq]
    linarith
  have h3 : IsClosed {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
      ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) ≤ (M₀ : ℝ≥0∞) • volume} := by
    have := isFiniteMeasure_iccRefMeasure Lmax M₀
    have heq_set : {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
        ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) ≤ (M₀ : ℝ≥0∞) • volume} =
        ⋂ φ : {φ : C(Icc (0 : ℝ) Lmax, ℝ) // 0 ≤ φ},
          {p | ∫ t, φ.val t ∂(p.2 : Measure _) ≤ ∫ t, φ.val t ∂iccRefMeasure Lmax M₀} := by
      ext ⟨γ, σ⟩; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hle ⟨φ, hφ⟩ ↦ integral_mono_measure (le_iccRefMeasure_of_map_le hle)
          (Eventually.of_forall fun _ ↦ hφ _)
          ((BoundedContinuousFunction.mkOfCompact φ).integrable _),
        fun hall ↦ map_le_smul_volume_of_le_iccRefMeasure
          (measure_le_of_forall_integral_le fun φ hφ ↦ hall ⟨φ, hφ⟩)⟩
    rw [heq_set]
    exact isClosed_iInter fun φ ↦ isClosed_Iic.preimage
      ((ProbabilityMeasure.continuous_integral
        (BoundedContinuousFunction.mkOfCompact φ.val)).comp continuous_snd)
  exact h1.inter (h2.inter h3)

/-- Compactness of `AdmissibleCurveMeasure` whenever `K` is compact and `Γ₀` is closed. -/
theorem isCompact_admissibleCurveMeasure [CompactSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (hΓ₀ : IsClosed Γ₀) (M₀ : ℝ≥0) :
    IsCompact (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :=
  (isClosed_admissibleCurveMeasure hΓ₀ M₀).isCompact

/-- Integrability of `t ↦ φ (p.1.extendFun t)` against `p.2` when `K` is compact. -/
theorem integrable_comp_extendFun [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) (φ : C(K, ℝ)) :
    Integrable (fun t : Icc (0 : ℝ) Lmax ↦ φ (p.1.extendFun t)) (p.2 : Measure _) :=
  Integrable.of_bound
    (φ.continuous.measurable.comp
      (p.1.measurable_extendFun.comp measurable_subtypeVal)).aestronglyMeasurable
    ‖φ‖ (Eventually.of_forall fun t ↦ by simpa using φ.norm_coe_le_norm (p.1.extendFun t))

/-- Pushforward of `(γ, σ)` into `StrongDual ℝ C(K, ℝ)`. -/
noncomputable def curvePushforwardStrong [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) :
    StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ t : Icc (0 : ℝ) Lmax, φ (p.1.extendFun t) ∂(p.2 : Measure _)
      map_add' := fun φ ψ ↦ by
        simp only [add_apply]
        exact integral_add (integrable_comp_extendFun p φ) (integrable_comp_extendFun p ψ)
      map_smul' := fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    1 fun φ ↦ by
      rw [one_mul]
      calc ‖∫ t : Icc (0 : ℝ) Lmax, φ (p.1.extendFun t) ∂(p.2 : Measure _)‖
          ≤ ∫ _t : Icc (0 : ℝ) Lmax, ‖φ‖ ∂(p.2 : Measure _) := norm_integral_le_of_norm_le
              (integrable_const _) (Eventually.of_forall fun _ ↦ φ.norm_coe_le_norm _)
        _ = ‖φ‖ := by simp

@[simp] lemma curvePushforwardStrong_apply [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) (φ : C(K, ℝ)) :
    curvePushforwardStrong p φ = ∫ t : Icc (0 : ℝ) Lmax, φ (p.1.extendFun t) ∂(p.2 : Measure _) :=
  rfl

/-- Pushforward of `(γ, σ)` into `WeakDual ℝ C(K, ℝ)`. -/
noncomputable def curvePushforward [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) :
    WeakDual ℝ C(K, ℝ) :=
  (curvePushforwardStrong p).toWeakDual

@[simp] lemma curvePushforward_apply [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) (φ : C(K, ℝ)) :
    curvePushforward p φ = ∫ t : Icc (0 : ℝ) Lmax, φ (p.1.extendFun t) ∂(p.2 : Measure _) := rfl

/-- For an admissible pair `p = (γ, σ)`, almost every `t : Icc 0 Lmax` under `σ` lies in
`γ.dom`. -/
theorem ae_mem_dom_of_mem_admissible
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    {p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)}
    (hp : p ∈ AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :
    ∀ᵐ t : Icc (0 : ℝ) Lmax ∂(p.2 : Measure _), (t : ℝ) ∈ p.1.dom := by
  rw [ae_iff]; have h1 : ((p.2 : Measure (Icc (0 : ℝ) Lmax)).map Subtype.val) p.1.dom = 1 := hp.2.1
  rw [Measure.map_apply measurable_subtypeVal p.1.dom_isCompact.isClosed.measurableSet] at h1
  have hcompl : (p.2 : Measure (Icc (0 : ℝ) Lmax)) (Subtype.val ⁻¹' p.1.dom)ᶜ = 0 := by
    rw [measure_compl (p.1.dom_isCompact.isClosed.measurableSet.preimage measurable_subtypeVal)
      (measure_ne_top _ _), h1, measure_univ, tsub_self]
  simpa [Set.compl_def] using hcompl

/-- Continuity of `(γ, σ) ↦ γ_# σ` on the subtype `AdmissibleCurveMeasure K M Lmax Γ₀ M₀`. -/
theorem continuous_curvePushforward [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (M₀ : ℝ≥0) :
    Continuous (fun p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↦ curvePushforward p.val) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  rw [continuous_iff_continuousAt]; rintro ⟨p₀, hp₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ_K, hδ_K_pos, hδ_K⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 4) (by positivity)
  have : CompactSpace p₀.1.dom := isCompact_iff_compactSpace.mp p₀.1.dom_isCompact
  let φ_bcf : p₀.1.dom →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact (φ.comp ⟨p₀.1.toFun, p₀.1.continuous_toFun⟩)
  obtain ⟨ψ_bcf, hψ_norm, hψ_ext⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
      φ_bcf p₀.1.dom_isCompact.isClosed
  have hψ_le_φ : ‖ψ_bcf‖ ≤ ‖φ‖ := by
    rw [hψ_norm, BoundedContinuousFunction.norm_le (norm_nonneg φ)]
    intro t; simpa [φ_bcf] using φ.norm_coe_le_norm (p₀.1.toFun t)
  have hψ_dom : ∀ t : ℝ, (ht : t ∈ p₀.1.dom) → ψ_bcf t = φ (p₀.1.extendFun t) := fun t ht ↦ by
    simpa [φ_bcf, p₀.1.extendFun_apply ht] using
      congrArg (fun f : p₀.1.dom →ᵇ ℝ ↦ f ⟨t, ht⟩) hψ_ext
  let gap := ε / (8 * ((M₀ : ℝ) + 1) * (‖φ‖ + 1))
  have h0 : volume p₀.1.dom < volume p₀.1.dom + ENNReal.ofReal gap :=
    ENNReal.lt_add_right p₀.1.dom_isCompact.measure_lt_top.ne
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨U, hdomU, hU_open, hU_lt⟩ := p₀.1.dom_isCompact.exists_isOpen_lt_of_lt _ h0
  have hU_vol : volume (U \ p₀.1.dom) < ENNReal.ofReal gap := by
    rw [measure_sdiff hdomU p₀.1.dom_isCompact.isClosed.nullMeasurableSet
      p₀.1.dom_isCompact.measure_lt_top.ne]
    by_contra! hle
    have h1 := add_le_add_right hle (volume p₀.1.dom)
    rw [add_tsub_cancel_of_le (measure_mono hdomU)] at h1; exact not_lt_of_ge h1 hU_lt
  obtain ⟨η₀, hη₀_pos, hthick⟩ := p₀.1.dom_isCompact.exists_thickening_subset_open hU_open hdomU
  let η : ℝ := min η₀ (δ_K / (2 * (max 0 M + 2)))
  have hη_pos : 0 < η := lt_min hη₀_pos (div_pos hδ_K_pos (by positivity))
  let ψ_icc : Icc (0 : ℝ) Lmax →ᵇ ℝ := ψ_bcf.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  have hp₀_eq : curvePushforward p₀ φ = ∫ t, ψ_icc t ∂(p₀.2 : Measure _) := by
    rw [curvePushforward_apply]; refine integral_congr_ae ?_
    filter_upwards [ae_mem_dom_of_mem_admissible hp₀] with t ht; exact (hψ_dom t.val ht).symm
  have hσ_nhd : {σ : ProbabilityMeasure (Icc (0 : ℝ) Lmax) |
      |∫ t, ψ_icc t ∂(σ : Measure _) - ∫ t, ψ_icc t ∂(p₀.2 : Measure _)| < ε / 4} ∈ 𝓝 p₀.2 :=
    (isOpen_lt (continuous_abs.comp
      ((ProbabilityMeasure.continuous_integral ψ_icc).sub
        continuous_const)) continuous_const).mem_nhds (by simpa using by positivity)
  refine Filter.mem_of_superset (continuous_subtypeVal.continuousAt
    (prod_mem_nhds (Metric.ball_mem_nhds p₀.1 hη_pos) hσ_nhd)) ?_
  rintro ⟨⟨γ, σ⟩, hp⟩ ⟨hγ_ball, hσ_close⟩
  rw [Metric.mem_ball] at hγ_ball
  dsimp only [mem_ofPred_eq] at hσ_close ⊢; rw [Real.dist_eq, curvePushforward_apply, hp₀_eq]
  have hdom_sub_U : γ.dom ⊆ U := fun t ht ↦ hthick <| Metric.mem_thickening_iff.mpr <| by
    obtain ⟨s, hts, _⟩ := BoundedBiLipCurve.exists_graph_coord_lt hγ_ball ⟨t, ht⟩
    exact ⟨(s : ℝ), s.property, by simpa [Real.dist_eq] using hts.trans_le (min_le_left _ _)⟩
  let S_diff : Set (Icc (0 : ℝ) Lmax) := Subtype.val ⁻¹' (U \ p₀.1.dom)
  have hS_diff_meas : MeasurableSet S_diff :=
    (hU_open.measurableSet.diff p₀.1.dom_isCompact.isClosed.measurableSet).preimage
      measurable_subtypeVal
  have hae_bound : ∀ᵐ t : Icc (0 : ℝ) Lmax ∂(σ : Measure _),
      |φ (γ.extendFun t) - ψ_icc t| ≤ ε / 4 + S_diff.indicator (fun _ ↦ 2 * ‖φ‖) t := by
    filter_upwards [ae_mem_dom_of_mem_admissible hp] with t htγ
    by_cases ht0 : (t : ℝ) ∈ p₀.1.dom
    · have := Set.indicator_nonneg (fun _ _ ↦ by positivity : ∀ x ∈ S_diff, 0 ≤ 2 * ‖φ‖) t
      obtain ⟨s, hts, hxs⟩ := BoundedBiLipCurve.exists_graph_coord_lt hγ_ball ⟨t, htγ⟩
      have hs0 : dist (p₀.1.toFun s) (p₀.1.toFun ⟨t, ht0⟩) ≤ max 0 M * η := by
        calc dist (p₀.1.toFun s) (p₀.1.toFun ⟨t, ht0⟩)
            ≤ (⟨max 0 M, le_max_left 0 M⟩ : ℝ≥0) * dist s ⟨t, ht0⟩ :=
              p₀.1.lipschitzWith.dist_le_mul _ _
          _ = max 0 M * |(s : ℝ) - (t : ℝ)| := by simp [Subtype.dist_eq, Real.dist_eq]
          _ ≤ max 0 M * η := by
              rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hts.le (le_max_left 0 M)
      have hx_close : dist (γ.toFun ⟨t, htγ⟩) (p₀.1.toFun ⟨t, ht0⟩) < δ_K := by
        have htri := dist_triangle (γ.toFun ⟨t, htγ⟩) (p₀.1.toFun s) (p₀.1.toFun ⟨t, ht0⟩)
        have hmul : (max 0 M + 1) * η < δ_K := by
          calc (max 0 M + 1) * η ≤ (max 0 M + 1) * (δ_K / (2 * (max 0 M + 2))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = δ_K * ((max 0 M + 1) / (2 * (max 0 M + 2))) := by ring
            _ < δ_K * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith [le_max_left 0 M]
            _ = δ_K := mul_one _
        linarith
      have hφ_close := hδ_K hx_close; rw [Real.dist_eq] at hφ_close
      rw [γ.extendFun_apply htγ, show ψ_icc t = φ (p₀.1.toFun ⟨t, ht0⟩) by
        simpa [ψ_icc, p₀.1.extendFun_apply ht0] using hψ_dom t.val ht0]
      linarith
    · have htS : t ∈ S_diff := ⟨hdom_sub_U htγ, ht0⟩
      rw [Set.indicator_of_mem htS]
      have h1 : |φ (γ.extendFun t)| ≤ ‖φ‖ := by simpa using φ.norm_coe_le_norm (γ.extendFun t)
      have h2 : |ψ_icc t| ≤ ‖φ‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((ψ_bcf.norm_coe_le_norm _).trans hψ_le_φ)
      linarith [abs_sub (φ (γ.extendFun t)) (ψ_icc t)]
  have hσ_S : ((σ : Measure _) S_diff).toReal ≤ (M₀ : ℝ) * gap := by
    have hle1 : (σ : Measure _) S_diff ≤ (M₀ : ℝ≥0∞) * volume (U \ p₀.1.dom) := by
      have hmap := hp.2.2 (U \ p₀.1.dom)
      rw [Measure.map_apply measurable_subtypeVal
        (hU_open.measurableSet.diff p₀.1.dom_isCompact.isClosed.measurableSet)] at hmap
      simpa [S_diff, smul_apply, smul_eq_mul] using hmap
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hle1.trans ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M₀), ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hU_vol.le _
  have h_term1 : |∫ t : Icc (0 : ℝ) Lmax, φ (γ.extendFun t) ∂(σ : Measure _) -
      ∫ t, ψ_icc t ∂(σ : Measure _)| ≤ ε / 2 := by
    rw [← integral_sub (integrable_comp_extendFun (γ, σ) φ) (ψ_icc.integrable _)]
    calc |∫ t : Icc (0 : ℝ) Lmax, (φ (γ.extendFun t) - ψ_icc t) ∂(σ : Measure _)|
        ≤ ∫ t : Icc (0 : ℝ) Lmax, |φ (γ.extendFun t) - ψ_icc t| ∂(σ : Measure _) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t : Icc (0 : ℝ) Lmax, (ε / 4 + S_diff.indicator (fun _ ↦ 2 * ‖φ‖) t) ∂(σ : Measure _) :=
          integral_mono_ae ((integrable_comp_extendFun (γ, σ) φ).sub (ψ_icc.integrable _)).abs
            ((integrable_const _).add ((integrable_const _).indicator hS_diff_meas)) hae_bound
      _ = ε / 4 + (2 * ‖φ‖) * ((σ : Measure _) S_diff).toReal := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_diff_meas),
            integral_const, integral_indicator hS_diff_meas, integral_const]
          simp [Measure.real_def, mul_comm]
      _ ≤ ε / 4 + (2 * ‖φ‖) * ((M₀ : ℝ) * gap) := by gcongr
      _ = ε / 4 + (ε / 4) * ((‖φ‖ / (‖φ‖ + 1)) * ((M₀ : ℝ) / ((M₀ : ℝ) + 1))) := by
          dsimp only [gap]; field_simp; ring
      _ ≤ ε / 4 + (ε / 4) * (1 * 1) := by
          gcongr
          · exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg φ])
          · exact (div_le_one (by positivity)).mpr (by linarith [NNReal.coe_nonneg M₀])
      _ = ε / 2 := by ring
  linarith [abs_sub_le (∫ t : Icc (0 : ℝ) Lmax, φ (γ.extendFun t) ∂(σ : Measure _))
    (∫ t, ψ_icc t ∂(σ : Measure _)) (∫ t, ψ_icc t ∂(p₀.2 : Measure _))]

/-- Continuity of `(γ, σ) ↦ γ_# σ` on `AdmissibleCurveMeasure K M Lmax Γ₀ M₀`. -/
theorem continuousOn_curvePushforward [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (M₀ : ℝ≥0) :
    ContinuousOn (curvePushforward (K := K) (M := M) (Lmax := Lmax))
      (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_curvePushforward M₀)

private lemma norm_curvePushforwardStrong_apply_le [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax))
    (φ : C(K, ℝ)) : ‖curvePushforwardStrong p φ‖ ≤ ‖φ‖ :=
  (curvePushforwardStrong p).le_opNorm φ |>.trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Integrability of `p ↦ curvePushforward p.1 φ` against any probability measure on
`AdmissibleCurveMeasure`. -/
theorem integrable_curvePushforward [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    (P : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)) (φ : C(K, ℝ)) :
    Integrable (fun p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↦ curvePushforward p.val φ)
      (P : Measure _) :=
  Integrable.of_bound
    (WeakDual.continuous_eval (continuous_curvePushforward M₀) φ).aestronglyMeasurable
    ‖φ‖ (Eventually.of_forall fun p ↦ norm_curvePushforwardStrong_apply_le p.val φ)

/-- Barycenter of a probability measure on `AdmissibleCurveMeasure` in `StrongDual ℝ C(K, ℝ)`. -/
noncomputable def curveBarycenterStrong [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    (P : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)) :
    StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀,
        curvePushforward p.val φ ∂(P : Measure _)
      map_add' := fun φ ψ ↦ by
        have heq : (fun p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↦
            curvePushforward p.val (φ + ψ)) =
            fun p ↦ curvePushforward p.val φ + curvePushforward p.val ψ := by
          ext p; simpa [curvePushforward] using (curvePushforwardStrong p.val).map_add φ ψ
        rw [heq]
        exact integral_add (integrable_curvePushforward P φ) (integrable_curvePushforward P ψ)
      map_smul' := fun c φ ↦ by
        have heq : (fun p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↦
            curvePushforward p.val (c • φ)) = fun p ↦ c * curvePushforward p.val φ := by
          ext p; simp [curvePushforward, smul_eq_mul]
        simp only [RingHom.id_apply, smul_eq_mul]; rw [heq]; exact integral_const_mul c _ }
    1 fun φ ↦ by
      rw [one_mul]
      calc ‖∫ p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀, curvePushforward p.val φ ∂(P : Measure _)‖
          ≤ ∫ _p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀, ‖φ‖ ∂(P : Measure _) :=
            norm_integral_le_of_norm_le (integrable_const _)
              (Eventually.of_forall fun p ↦ norm_curvePushforwardStrong_apply_le p.val φ)
        _ = ‖φ‖ := by simp

/-- Barycenter of a probability measure on `AdmissibleCurveMeasure` in `WeakDual ℝ C(K, ℝ)`. -/
noncomputable def curveBarycenter [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    (P : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)) : WeakDual ℝ C(K, ℝ) :=
  (curveBarycenterStrong P).toWeakDual

@[simp] lemma curveBarycenter_apply [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0}
    (P : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)) (φ : C(K, ℝ)) :
    curveBarycenter P φ =
      ∫ p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀, curvePushforward p.val φ ∂(P : Measure _) := rfl

/-- Continuity of `curveBarycenter` into `WeakDual ℝ C(K, ℝ)`. -/
theorem continuous_curveBarycenter [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (M₀ : ℝ≥0) :
    Continuous (curveBarycenter (K := K) (M := M) (Lmax := Lmax) (Γ₀ := Γ₀) (M₀ := M₀)) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  have hcont :
      Continuous (fun p : AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ↦ curvePushforward p.val φ) :=
    WeakDual.continuous_eval (continuous_curvePushforward M₀) φ
  have hbound : ∀ p q : AdmissibleCurveMeasure K M Lmax Γ₀ M₀,
      dist (curvePushforward p.val φ) (curvePushforward q.val φ) ≤ 2 * ‖φ‖ := fun p q ↦ by
    have hp : |curvePushforward p.val φ| ≤ ‖φ‖ := norm_curvePushforwardStrong_apply_le p.val φ
    have hq : |curvePushforward q.val φ| ≤ ‖φ‖ := norm_curvePushforwardStrong_apply_le q.val φ
    rw [Real.dist_eq]; linarith [abs_sub (curvePushforward p.val φ) (curvePushforward q.val φ)]
  exact ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ (2 * ‖φ‖) hbound)

end AdmissibleAndPushforward

/-- Weak-* barycenter hull of pushforwards over `AdmissibleCurveMeasure K M Lmax Γ₀ M₀`. -/
noncomputable def albertiBarycenterHull (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (M Lmax : ℝ)
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (M₀ : ℝ≥0) : Set (WeakDual ℝ C(K, ℝ)) :=
  Set.range (curveBarycenter (K := K) (M := M) (Lmax := Lmax) (Γ₀ := Γ₀) (M₀ := M₀))

@[simp, grind =] lemma mem_albertiBarycenterHull_iff {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {M Lmax : ℝ}
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0} {lam : WeakDual ℝ C(K, ℝ)} :
    lam ∈ albertiBarycenterHull K M Lmax Γ₀ M₀ ↔
      ∃ P : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀),
        curveBarycenter P = lam :=
  Iff.rfl

section HullProperties

variable {K : Type*} [MetricSpace K] {M Lmax : ℝ}

/-- Convexity of `albertiBarycenterHull`. -/
theorem convex_albertiBarycenterHull [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (M₀ : ℝ≥0) :
    Convex ℝ (albertiBarycenterHull K M Lmax Γ₀ M₀) := by
  rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ a b ha hb hab
  let μ_mix : Measure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :=
    ENNReal.ofReal a • (P₁ : Measure _) + ENNReal.ofReal b • (P₂ : Measure _)
  have hprob : IsProbabilityMeasure μ_mix := ⟨by
    simp only [μ_mix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  let P_mix : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) := ⟨μ_mix, hprob⟩
  refine ⟨P_mix, DFunLike.ext _ _ fun φ ↦ ?_⟩
  change curveBarycenter P_mix φ = a * curveBarycenter P₁ φ + b * curveBarycenter P₂ φ
  rw [curveBarycenter_apply, curveBarycenter_apply, curveBarycenter_apply]
  have hP_coe : (P_mix : Measure _) = μ_mix := rfl
  rw [hP_coe]; simp only [μ_mix]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  · simp [smul_eq_mul]
  · exact (integrable_curvePushforward P₁ φ).smul_measure ENNReal.ofReal_lt_top.ne
  · exact (integrable_curvePushforward P₂ φ).smul_measure ENNReal.ofReal_lt_top.ne

/-- Compactness (and closedness) of `albertiBarycenterHull` whenever `Γ₀` is closed. -/
theorem isCompact_albertiBarycenterHull [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (hΓ₀ : IsClosed Γ₀) (M₀ : ℝ≥0) :
    IsCompact (albertiBarycenterHull K M Lmax Γ₀ M₀) := by
  have : CompactSpace (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :=
    isCompact_iff_compactSpace.mp (isCompact_admissibleCurveMeasure hΓ₀ M₀)
  exact isCompact_range (continuous_curveBarycenter Γ₀ M₀)

end HullProperties

end MeasureTheory
