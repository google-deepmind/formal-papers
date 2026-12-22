module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Random Geometric Graphs and Conditional Binomial Degree Distributions

Metric geometric graphs, planar unit disk graphs, isometry-orbit supremum distances, planar
uniform square sampling with almost-surely pairwise distinct distances, hitting-count binomial
laws, conditional binomial degree distributions with stochastic dominance, and deterministic
strip-stepping graph-distance bounds.

## Main declarations

- `SimpleGraph.geometricGraph`, `SimpleGraph.IsGeometricGraphRealization`,
  `SimpleGraph.IsUnitDiskGraph`, `SimpleGraph.isUnitDiskGraph_iff_exists_realization`,
  `SimpleGraph.isUnitDiskGraph_top_fin_two`, `SimpleGraph.not_isUnitDiskGraph_star_seven`,
  `SimpleGraph.dist_le_walk_length_mul_of_geometricGraph`,
  `SimpleGraph.dist_le_mul_dist_of_isGeometricGraphRealization`,
  `SimpleGraph.dist_div_le_dist_of_isGeometricGraphRealization`,
  `SimpleGraph.edist_div_le_edist_of_isGeometricGraphRealization`,
  `SimpleGraph.reachable_and_dist_le_of_chain_closedBall`,
  `SimpleGraph.reachable_and_dist_le_of_segment_closedBall`.
- `ProbabilityTheory.embeddingSupDist`, `ProbabilityTheory.orbitSupDist`,
  `ProbabilityTheory.orbitSupDist_self`, `ProbabilityTheory.orbitSupDist_comm`,
  `ProbabilityTheory.orbitSupDist_triangle`, `ProbabilityTheory.exists_orbitSupDist_eq`.
- `ProbabilityTheory.uniformSquareMeasure`, `ProbabilityTheory.uniformSampleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSquareMeasure`,
  `ProbabilityTheory.measurePreserving_isometryEquiv_uniformSquareMeasure`,
  `ProbabilityTheory.measurePreserving_coordSignSwap_uniformSquareMeasure`,
  `ProbabilityTheory.ae_pairwise_dist_ne_of_absolutelyContinuous`,
  `ProbabilityTheory.ae_pairwise_dist_ne_uniformSquareMeasure`.
- `ProbabilityTheory.hasLaw_card_filter_mem_uniformSample`,
  `ProbabilityTheory.measureReal_forall_not_mem_uniformSample`,
  `ProbabilityTheory.variance_card_filter_mem_uniformSample`,
  `ProbabilityTheory.measureReal_card_filter_mem_ge_one_add_mul_le_exp_div_three`,
  `ProbabilityTheory.measureReal_card_filter_mem_le_one_sub_mul_le_exp`,
  `ProbabilityTheory.closedBallProb`, `ProbabilityTheory.measure_mem_and_degree_uniformSample`,
  `ProbabilityTheory.measureReal_mem_and_degree_uniformSample`,
  `ProbabilityTheory.binomial_real_Iic_anti_prob`,
  `ProbabilityTheory.measureReal_mem_and_degree_ge_le_of_closedBallProb_le`,
  `ProbabilityTheory.measureReal_mem_and_degree_le_le_of_le_closedBallProb`,
  `ProbabilityTheory.measureReal_mem_and_degree_ge_real_le_of_closedBallProb_le`,
  `ProbabilityTheory.measureReal_mem_and_degree_le_real_le_of_le_closedBallProb`,
  `ProbabilityTheory.measureReal_degree_eq_one_uniformSquareMeasure_two`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

/-! ### 1. Geometric graphs, unit disk graphs, and graph-distance bounds -/

namespace SimpleGraph

section GeometricGraph

variable {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The **geometric graph** of an embedding `Ψ : V → X` at threshold `r : ℝ`: distinct vertices
`u` and `v` are adjacent iff `Dist.dist (Ψ u) (Ψ v) ≤ r`. -/
def geometricGraph (Ψ : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.geometricGraph`. -/
theorem geometricGraph_def (Ψ : V → X) (r : ℝ) :
    geometricGraph Ψ r =
      { Adj := fun u v ↦ u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) ≤ r
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem geometricGraph_adj (Ψ : V → X) (r : ℝ) (u v : V) :
    (geometricGraph Ψ r).Adj u v ↔ u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) ≤ r := by rfl

/-- Classical decidability of adjacency in `SimpleGraph.geometricGraph`. -/
instance instDecidableRelGeometricGraphAdj (Ψ : V → X) (r : ℝ) :
    DecidableRel (geometricGraph Ψ r).Adj :=
  Classical.decRel _

/-- Monotonicity of `SimpleGraph.geometricGraph` in the threshold distance. -/
theorem geometricGraph_mono (Ψ : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    geometricGraph Ψ r₁ ≤ geometricGraph Ψ r₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.trans hr⟩

/-- A negative threshold produces the edgeless graph. -/
theorem geometricGraph_eq_bot_of_neg (Ψ : V → X) {r : ℝ} (hr : r < 0) :
    geometricGraph Ψ r = ⊥ := by
  ext u v; simp only [geometricGraph_adj, bot_adj, iff_false, not_and, not_le]
  exact fun _ ↦ hr.trans_le dist_nonneg

@[simp, grind =]
theorem geometricGraph_comp_isometry {f : X → Y} (hf : Isometry f) (Ψ : V → X) (r : ℝ) :
    geometricGraph (f ∘ Ψ) r = geometricGraph Ψ r := by
  ext u v; simp [hf.dist_eq]

/-- Positive scalar rescaling of a normed-space embedding and threshold preserves the graph. -/
theorem geometricGraph_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : V → E) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    geometricGraph (fun v ↦ c • Ψ v) (c * r) = geometricGraph Ψ r := by
  ext u v; simp only [geometricGraph_adj, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]

/-- `G.IsGeometricGraphRealization Ψ r` asserts `0 < r` and `G = geometricGraph Ψ r`. -/
def IsGeometricGraphRealization (G : SimpleGraph V) (Ψ : V → X) (r : ℝ) : Prop :=
  0 < r ∧ G = geometricGraph Ψ r

@[simp, grind =]
theorem isGeometricGraphRealization_iff (G : SimpleGraph V) (Ψ : V → X) (r : ℝ) :
    G.IsGeometricGraphRealization Ψ r ↔ 0 < r ∧ G = geometricGraph Ψ r := by rfl

theorem IsGeometricGraphRealization.comp_isometry {G : SimpleGraph V} {Ψ : V → X} {r : ℝ}
    (h : G.IsGeometricGraphRealization Ψ r) {f : X → Y} (hf : Isometry f) :
    G.IsGeometricGraphRealization (f ∘ Ψ) r :=
  ⟨h.1, by rw [h.2, geometricGraph_comp_isometry hf]⟩

/-- A graph is a **unit disk graph** if it is `geometricGraph Ψ 1` in `EuclideanSpace ℝ (Fin 2)`. -/
def IsUnitDiskGraph (G : SimpleGraph V) : Prop :=
  ∃ Ψ : V → EuclideanSpace ℝ (Fin 2), G = geometricGraph Ψ 1

@[simp, grind =]
theorem isUnitDiskGraph_iff (G : SimpleGraph V) :
    G.IsUnitDiskGraph ↔ ∃ Ψ : V → EuclideanSpace ℝ (Fin 2), G = geometricGraph Ψ 1 := by rfl

/-- Scale invariance: `G` is a unit disk graph iff it has a planar realization at some `r > 0`. -/
theorem isUnitDiskGraph_iff_exists_realization (G : SimpleGraph V) :
    G.IsUnitDiskGraph ↔
      ∃ (Ψ : V → EuclideanSpace ℝ (Fin 2)) (r : ℝ), G.IsGeometricGraphRealization Ψ r := by
  refine ⟨fun ⟨Ψ, hG⟩ ↦ ⟨Ψ, 1, one_pos, hG⟩, fun ⟨Ψ, r, hr, hG⟩ ↦ ⟨fun v ↦ r⁻¹ • Ψ v, ?_⟩⟩
  have hscale := geometricGraph_smul Ψ (inv_pos.mpr hr) r
  rw [inv_mul_cancel₀ hr.ne'] at hscale; exact hG.trans hscale.symm

/-- Being a unit disk graph is invariant under graph isomorphism. -/
theorem IsUnitDiskGraph.congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsUnitDiskGraph) : H.IsUnitDiskGraph := by
  obtain ⟨Ψ, rfl⟩ := hG; refine ⟨Ψ ∘ e.symm, ?_⟩
  ext u v; rw [← e.symm.map_adj_iff, geometricGraph_adj, geometricGraph_adj]
  simp [e.symm.injective.ne_iff]

/-- Every walk of length `k` in `geometricGraph Ψ r` connects endpoints at distance `≤ k * r`. -/
theorem dist_le_walk_length_mul_of_geometricGraph (Ψ : V → X) {r : ℝ}
    {u v : V} (p : (geometricGraph Ψ r).Walk u v) :
    Dist.dist (Ψ u) (Ψ v) ≤ (p.length : ℝ) * r := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    calc Dist.dist (Ψ a) (Ψ c) ≤ Dist.dist (Ψ a) (Ψ b) + Dist.dist (Ψ b) (Ψ c) :=
          dist_triangle _ _ _
      _ ≤ r + (p.length : ℝ) * r := add_le_add hab.2 ih
      _ = ((p.length + 1 : ℕ) : ℝ) * r := by push_cast; ring

/-- Metric lower bound on graph distance for reachable pairs in a geometric graph realization. -/
theorem dist_le_mul_dist_of_isGeometricGraphRealization {G : SimpleGraph V} {Ψ : V → X} {r : ℝ}
    (hG : G.IsGeometricGraphRealization Ψ r) {u v : V} (hreach : G.Reachable u v) :
    Dist.dist (Ψ u) (Ψ v) ≤ (G.dist u v : ℝ) * r := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rcases hG with ⟨_, rfl⟩; exact hp ▸ dist_le_walk_length_mul_of_geometricGraph Ψ p

/-- Quotient form of the metric lower bound on graph distance for reachable pairs. -/
theorem dist_div_le_dist_of_isGeometricGraphRealization {G : SimpleGraph V} {Ψ : V → X} {r : ℝ}
    (hG : G.IsGeometricGraphRealization Ψ r) {u v : V} (hreach : G.Reachable u v) :
    Dist.dist (Ψ u) (Ψ v) / r ≤ (G.dist u v : ℝ) :=
  (div_le_iff₀ hG.1).2 (dist_le_mul_dist_of_isGeometricGraphRealization hG hreach)

/-- Extended-metric lower bound on extended graph distance in `ℝ≥0∞`, valid unconditionally. -/
theorem edist_div_le_edist_of_isGeometricGraphRealization {G : SimpleGraph V} {Ψ : V → X} {r : ℝ}
    (hG : G.IsGeometricGraphRealization Ψ r) (u v : V) :
    EDist.edist (Ψ u) (Ψ v) / ENNReal.ofReal r ≤ (G.edist u v).toENNReal := by
  by_cases hreach : G.Reachable u v
  · rw [← hreach.coe_dist_eq_edist, ENat.toENNReal_coe,
      ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hG.1).ne')
        (Or.inl ENNReal.ofReal_ne_top), edist_dist]
    calc ENNReal.ofReal (Dist.dist (Ψ u) (Ψ v))
        ≤ ENNReal.ofReal ((G.dist u v : ℝ) * r) :=
          ENNReal.ofReal_le_ofReal (dist_le_mul_dist_of_isGeometricGraphRealization hG hreach)
      _ = (G.dist u v : ℝ≥0∞) * ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [edist_eq_top_of_not_reachable hreach, ENat.toENNReal_top]; exact le_top

/-! #### Deterministic strip-stepping graph-distance upper bounds -/

private lemma exists_walk_length_le_one_of_dist_le (Ψ : V → X) {r : ℝ} {a b : V}
    (hab : Dist.dist (Ψ a) (Ψ b) ≤ r) :
    ∃ p : (geometricGraph Ψ r).Walk a b, p.length ≤ 1 := by
  by_cases heq : a = b
  · subst heq; exact ⟨Walk.nil, Nat.zero_le 1⟩
  · exact ⟨Walk.cons ⟨heq, hab⟩ Walk.nil, le_rfl⟩

/-- **Deterministic strip-stepping graph-distance lemma**: a chain of `m` centers `c i` whose
closed balls of radius `(r - δ) / 2` meet the range of `Ψ` yields reachability and
`(geometricGraph Ψ r).dist u v ≤ m + 1`. -/
theorem reachable_and_dist_le_of_chain_closedBall (Ψ : V → X) {r δ : ℝ}
    {u v : V} (m : ℕ) (c : Fin m → X)
    (hzero : m = 0 → Dist.dist (Ψ u) (Ψ v) ≤ r)
    (hstart : ∀ hm : 0 < m, Dist.dist (Ψ u) (c ⟨0, hm⟩) ≤ (r + δ) / 2)
    (hstep : ∀ (i : Fin m) (hi : i.val + 1 < m), Dist.dist (c i) (c ⟨i.val + 1, hi⟩) ≤ δ)
    (hend : ∀ hm : 0 < m, Dist.dist (c ⟨m - 1, Nat.sub_lt hm one_pos⟩) (Ψ v) ≤ (r + δ) / 2)
    (hball : ∀ i : Fin m, ∃ w : V, Ψ w ∈ Metric.closedBall (c i) ((r - δ) / 2)) :
    (geometricGraph Ψ r).Reachable u v ∧ (geometricGraph Ψ r).dist u v ≤ m + 1 := by
  suffices ∃ p : (geometricGraph Ψ r).Walk u v, p.length ≤ m + 1 by
    obtain ⟨p, hp⟩ := this; exact ⟨⟨p⟩, (dist_le p).trans hp⟩
  by_cases hm : m = 0
  · subst hm; exact exists_walk_length_le_one_of_dist_le Ψ (hzero rfl)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    choose w hw using hball
    have hprefix : ∀ (k : ℕ) (hk : k < m),
        ∃ p : (geometricGraph Ψ r).Walk u (w ⟨k, hk⟩), p.length ≤ k + 1 := by
      intro k; induction k with
      | zero =>
        intro hk
        have h1 := hstart hm_pos
        have h2 : Dist.dist (c ⟨0, hk⟩) (Ψ (w ⟨0, hk⟩)) ≤ (r - δ) / 2 := by
          rw [_root_.dist_comm]; exact Metric.mem_closedBall.mp (hw ⟨0, hk⟩)
        have hd : Dist.dist (Ψ u) (Ψ (w ⟨0, hk⟩)) ≤ r :=
          (dist_triangle (Ψ u) (c ⟨0, hk⟩) _).trans (by linarith)
        exact exists_walk_length_le_one_of_dist_le Ψ hd
      | succ k ih =>
        intro hk
        have hk' : k < m := Nat.lt_of_succ_lt hk
        obtain ⟨p, hp⟩ := ih hk'
        have h1 : Dist.dist (Ψ (w ⟨k, hk'⟩)) (c ⟨k, hk'⟩) ≤ (r - δ) / 2 :=
          Metric.mem_closedBall.mp (hw ⟨k, hk'⟩)
        have h2 := hstep ⟨k, hk'⟩ hk
        have h3 : Dist.dist (c ⟨k + 1, hk⟩) (Ψ (w ⟨k + 1, hk⟩)) ≤ (r - δ) / 2 := by
          rw [_root_.dist_comm]; exact Metric.mem_closedBall.mp (hw ⟨k + 1, hk⟩)
        have hd : Dist.dist (Ψ (w ⟨k, hk'⟩)) (Ψ (w ⟨k + 1, hk⟩)) ≤ r := by
          have ht1 := dist_triangle (Ψ (w ⟨k, hk'⟩)) (c ⟨k, hk'⟩) (c ⟨k + 1, hk⟩)
          have ht2 := dist_triangle (Ψ (w ⟨k, hk'⟩)) (c ⟨k + 1, hk⟩) (Ψ (w ⟨k + 1, hk⟩))
          linarith
        obtain ⟨q, hq⟩ := exists_walk_length_le_one_of_dist_le Ψ hd
        exact ⟨p.append q, by rw [Walk.length_append]; omega⟩
    have hlast_lt : m - 1 < m := Nat.sub_lt hm_pos one_pos
    obtain ⟨p, hp⟩ := hprefix (m - 1) hlast_lt
    have h1 : Dist.dist (Ψ (w ⟨m - 1, hlast_lt⟩)) (c ⟨m - 1, hlast_lt⟩) ≤ (r - δ) / 2 :=
      Metric.mem_closedBall.mp (hw ⟨m - 1, hlast_lt⟩)
    have hd : Dist.dist (Ψ (w ⟨m - 1, hlast_lt⟩)) (Ψ v) ≤ r :=
      (dist_triangle (Ψ (w ⟨m - 1, hlast_lt⟩)) (c ⟨m - 1, hlast_lt⟩) (Ψ v)).trans
        (by linarith [hend hm_pos])
    obtain ⟨q, hq⟩ := exists_walk_length_le_one_of_dist_le Ψ hd
    exact ⟨p.append q, by rw [Walk.length_append]; omega⟩

/-- **Segment strip-stepping graph-distance lemma** in any real normed space along `m` evenly
spaced closed balls of radius `(r - δ) / 2` from `Ψ u` to `Ψ v`. -/
theorem reachable_and_dist_le_of_segment_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : V → E) {r δ : ℝ} (hδr : δ ≤ r) {u v : V} (m : ℕ)
    (hdist : Dist.dist (Ψ u) (Ψ v) ≤ (m + 1 : ℝ) * δ)
    (hball : ∀ i : Fin m, ∃ w : V,
      Ψ w ∈ Metric.closedBall
        ((1 - ((i.val + 1 : ℝ) / (m + 1 : ℝ))) • Ψ u + ((i.val + 1 : ℝ) / (m + 1 : ℝ)) • Ψ v)
        ((r - δ) / 2)) :
    (geometricGraph Ψ r).Reachable u v ∧ (geometricGraph Ψ r).dist u v ≤ m + 1 := by
  let t : Fin m → ℝ := fun i ↦ (i.val + 1 : ℝ) / (m + 1 : ℝ)
  let c : Fin m → E := fun i ↦ (1 - t i) • Ψ u + t i • Ψ v
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hseg : Dist.dist (Ψ u) (Ψ v) / (m + 1 : ℝ) ≤ δ := (div_le_iff₀ hm1).2 (by linarith [hdist])
  have haff : ∀ s₁ s₂ : ℝ,
      Dist.dist ((1 - s₁) • Ψ u + s₁ • Ψ v) ((1 - s₂) • Ψ u + s₂ • Ψ v) =
        |s₁ - s₂| * Dist.dist (Ψ u) (Ψ v) := fun s₁ s₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      show ((1 - s₁) • Ψ u + s₁ • Ψ v) - ((1 - s₂) • Ψ u + s₂ • Ψ v) =
        (s₁ - s₂) • (Ψ v - Ψ u) by module, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  have habs : |-(1 / (m + 1 : ℝ))| = 1 / (m + 1 : ℝ) := by
    rw [abs_neg, abs_of_pos (div_pos one_pos hm1)]
  refine reachable_and_dist_le_of_chain_closedBall Ψ m c ?_ ?_ ?_ ?_ hball
  · intro hm0; subst hm0
    simp only [Nat.cast_zero, zero_add, one_mul] at hdist; exact hdist.trans hδr
  · intro hm
    rw [show Ψ u = (1 - (0 : ℝ)) • Ψ u + (0 : ℝ) • Ψ v by simp, haff,
      show 0 - t ⟨0, hm⟩ = -(1 / (m + 1 : ℝ)) by simp [t], habs, one_div_mul_eq_div]; linarith
  · intro i hi
    rw [haff, show t i - t ⟨i.val + 1, hi⟩ = -(1 / (m + 1 : ℝ)) by simp only [t]; push_cast; ring,
      habs, one_div_mul_eq_div]; exact hseg
  · intro hm
    have hmsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    rw [show Ψ v = (1 - (1 : ℝ)) • Ψ u + (1 : ℝ) • Ψ v by simp, haff,
      show t ⟨m - 1, Nat.sub_lt hm one_pos⟩ - 1 = -(1 / (m + 1 : ℝ)) by
        simp only [t, hmsub]; field_simp [hm1.ne']; ring, habs, one_div_mul_eq_div]; linarith

/-! #### Nontrivial unit disk graph positive and negative witnesses -/

/-- Positive `[Nontrivial]` witness: the complete graph on `Fin 2` is a unit disk graph. -/
theorem isUnitDiskGraph_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsUnitDiskGraph :=
  ⟨fun _ ↦ 0, by ext u v; simp⟩

/-- Negative `[Nontrivial]` witness: the star graph $K_{1,6}$ on `Fin 7` is not a unit disk graph
(planar kissing-number obstruction). -/
theorem not_isUnitDiskGraph_star_seven :
    ¬ (SimpleGraph.fromRel (fun u v : Fin 7 ↦ u = 0 ∧ v ≠ 0)).IsUnitDiskGraph := by
  rintro ⟨Ψ, hG⟩
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ ⟨p 0, p 1⟩
  have hnormC : ∀ p q : EuclideanSpace ℝ (Fin 2), ‖toC p - toC q‖ = Dist.dist p q := fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [toC, Complex.sub_re, Complex.sub_im, Fin.sum_univ_two, Real.dist_eq, ← sq, sq_abs]
  let z : Fin 6 → ℂ := fun i ↦ toC (Ψ i.succ) - toC (Ψ 0)
  have hz_le : ∀ i : Fin 6, ‖z i‖ ≤ 1 := fun i ↦ by
    have hadj : (SimpleGraph.fromRel (fun u v : Fin 7 ↦ u = 0 ∧ v ≠ 0)).Adj 0 i.succ := by
      simp [SimpleGraph.fromRel_adj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero i)]
    rw [hG, geometricGraph_adj] at hadj
    rw [show ‖z i‖ = Dist.dist (Ψ i.succ) (Ψ 0) from hnormC _ _, _root_.dist_comm]; exact hadj.2
  have hz_gt : ∀ i j : Fin 6, i ≠ j → 1 < ‖z i - z j‖ := fun i j hij ↦ by
    have hnadj : ¬ (SimpleGraph.fromRel (fun u v : Fin 7 ↦ u = 0 ∧ v ≠ 0)).Adj i.succ j.succ := by
      simp [SimpleGraph.fromRel_adj, Fin.succ_ne_zero]
    rw [hG, geometricGraph_adj] at hnadj
    have hgt : 1 < Dist.dist (Ψ i.succ) (Ψ j.succ) :=
      not_le.mp fun hle ↦ hnadj ⟨(Fin.succ_injective _).ne hij, hle⟩
    rwa [show z i - z j = toC (Ψ i.succ) - toC (Ψ j.succ) by ring, hnormC]
  let θ : Fin 6 → ℝ := fun i ↦ Complex.arg (z i)
  have hcos_lt : ∀ i j : Fin 6, i ≠ j → Real.cos (θ i - θ j) < 1 / 2 := fun i j hij ↦ by
    by_contra hge
    have hge' : (1 : ℝ) / 2 ≤ Real.cos (θ i - θ j) := not_lt.mp hge
    have hsq : ‖z i - z j‖ ^ 2 =
        ‖z i‖ ^ 2 + ‖z j‖ ^ 2 - 2 * ‖z i‖ * ‖z j‖ * Real.cos (θ i - θ j) := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        ← Complex.norm_mul_cos_arg (z i), ← Complex.norm_mul_cos_arg (z j),
        ← Complex.norm_mul_sin_arg (z i), ← Complex.norm_mul_sin_arg (z j), Real.cos_sub]
      nlinarith [Real.cos_sq_add_sin_sq (θ i), Real.cos_sq_add_sin_sq (θ j)]
    have h1 := hz_le i; have h2 := hz_le j; have hgt := hz_gt i j hij
    have hnn1 : 0 ≤ ‖z i‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖z j‖ := norm_nonneg _
    rcases le_total ‖z i‖ ‖z j‖ with h | h <;> nlinarith [mul_nonneg hnn1 hnn2]
  let τ : Equiv.Perm (Fin 6) := Tuple.sort θ
  let α : Fin 6 → ℝ := θ ∘ τ
  have hcos_ge : ∀ d : ℝ, 0 ≤ d → d ≤ Real.pi / 3 → 1 / 2 ≤ Real.cos d := fun d h0 h1 ↦ by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
  have hstep : ∀ k : Fin 5, Real.pi / 3 < α k.succ - α k.castSucc := fun k ↦ by
    by_contra hle
    exact (hcos_lt (τ k.succ) (τ k.castSucc)
      (τ.injective.ne (Fin.castSucc_lt_succ (i := k)).ne')).not_ge
      (hcos_ge _ (sub_nonneg.mpr (Tuple.monotone_sort θ (Fin.castSucc_lt_succ (i := k)).le))
        (not_lt.mp hle))
  have hwrap : Real.pi / 3 < α 0 + 2 * Real.pi - α 5 := by
    by_contra hle
    have hnn : 0 ≤ α 0 + 2 * Real.pi - α 5 := by
      have h0 : -Real.pi < α 0 := Complex.neg_pi_lt_arg (z (τ 0))
      have h5 : α 5 ≤ Real.pi := Complex.arg_le_pi (z (τ 5)); linarith
    have hper : Real.cos (α 0 - α 5) = Real.cos (α 0 + 2 * Real.pi - α 5) := by
      rw [show α 0 + 2 * Real.pi - α 5 = (α 0 - α 5) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    exact (hcos_lt (τ 0) (τ 5) (τ.injective.ne (by decide))).not_ge
      (hper ▸ hcos_ge _ hnn (not_lt.mp hle))
  have hsum : (∑ k : Fin 5, (α k.succ - α k.castSucc)) + (α 0 + 2 * Real.pi - α 5) =
      2 * Real.pi := by
    rw [Fin.sum_univ_five]
    change (α 1 - α 0) + (α 2 - α 1) + (α 3 - α 2) + (α 4 - α 3) + (α 5 - α 4) +
      (α 0 + 2 * Real.pi - α 5) = 2 * Real.pi; ring
  have h5 : 5 * (Real.pi / 3) < ∑ k : Fin 5, (α k.succ - α k.castSucc) :=
    (show 5 * (Real.pi / 3) = ∑ _k : Fin 5, (Real.pi / 3) by simp).trans_lt
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hstep k)
  linarith

end GeometricGraph

end SimpleGraph

/-! ### 2. Embedding supremum distance and group-orbit distance -/

namespace ProbabilityTheory

section OrbitSupDist

variable {G V X Y : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The **embedding supremum distance** $\max_{v \in V} d(\Phi_1(v), \Phi_2(v))$. -/
def embeddingSupDist (Φ₁ Φ₂ : V → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v ↦ dist (Φ₁ v) (Φ₂ v)

/-- Definitional unfolding of `ProbabilityTheory.embeddingSupDist`. -/
theorem embeddingSupDist_def (Φ₁ Φ₂ : V → X) :
    embeddingSupDist Φ₁ Φ₂ = Finset.univ.sup' Finset.univ_nonempty fun v ↦ dist (Φ₁ v) (Φ₂ v) :=
  by rfl

theorem dist_le_embeddingSupDist (Φ₁ Φ₂ : V → X) (v : V) :
    dist (Φ₁ v) (Φ₂ v) ≤ embeddingSupDist Φ₁ Φ₂ :=
  Finset.le_sup' (f := fun w ↦ dist (Φ₁ w) (Φ₂ w)) (Finset.mem_univ v)

theorem embeddingSupDist_le_iff (Φ₁ Φ₂ : V → X) {c : ℝ} :
    embeddingSupDist Φ₁ Φ₂ ≤ c ↔ ∀ v : V, dist (Φ₁ v) (Φ₂ v) ≤ c := by simp [embeddingSupDist]

theorem embeddingSupDist_nonneg (Φ₁ Φ₂ : V → X) : 0 ≤ embeddingSupDist Φ₁ Φ₂ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; exact dist_nonneg.trans (dist_le_embeddingSupDist Φ₁ Φ₂ v₀)

@[simp, grind =]
theorem embeddingSupDist_self (Φ : V → X) : embeddingSupDist Φ Φ = 0 :=
  le_antisymm ((embeddingSupDist_le_iff Φ Φ).2 fun _ ↦ by simp) (embeddingSupDist_nonneg Φ Φ)

theorem embeddingSupDist_comm (Φ₁ Φ₂ : V → X) : embeddingSupDist Φ₁ Φ₂ = embeddingSupDist Φ₂ Φ₁ :=
  by simp only [embeddingSupDist, dist_comm]

theorem embeddingSupDist_triangle (Φ₁ Φ₂ Φ₃ : V → X) :
    embeddingSupDist Φ₁ Φ₃ ≤ embeddingSupDist Φ₁ Φ₂ + embeddingSupDist Φ₂ Φ₃ :=
  (embeddingSupDist_le_iff Φ₁ Φ₃).2 fun v ↦ (dist_triangle _ (Φ₂ v) _).trans
    (add_le_add (dist_le_embeddingSupDist Φ₁ Φ₂ v) (dist_le_embeddingSupDist Φ₂ Φ₃ v))

@[simp, grind =]
theorem embeddingSupDist_comp_isometry {f : X → Y} (hf : Isometry f) (Φ₁ Φ₂ : V → X) :
    embeddingSupDist (f ∘ Φ₁) (f ∘ Φ₂) = embeddingSupDist Φ₁ Φ₂ := by
  simp only [embeddingSupDist, Function.comp_apply, hf.dist_eq]

/-- The **group-orbit supremum distance** modulo a family of isometries `act : G → X ≃ᵢ X`. -/
def orbitSupDist (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) : ℝ :=
  sInf (Set.range fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂)

/-- Definitional unfolding of `ProbabilityTheory.orbitSupDist`. -/
theorem orbitSupDist_def (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) :
    orbitSupDist act Φ₁ Φ₂ = sInf (Set.range fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂) := by rfl

private lemma bddBelow_range_embeddingSupDist (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) :
    BddBelow (Set.range fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact embeddingSupDist_nonneg _ _⟩

theorem orbitSupDist_le (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) (g : G) :
    orbitSupDist act Φ₁ Φ₂ ≤ embeddingSupDist (act g ∘ Φ₁) Φ₂ :=
  csInf_le (bddBelow_range_embeddingSupDist act Φ₁ Φ₂) ⟨g, rfl⟩

theorem le_orbitSupDist_iff [Nonempty G] (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) {c : ℝ} :
    c ≤ orbitSupDist act Φ₁ Φ₂ ↔ ∀ g : G, c ≤ embeddingSupDist (act g ∘ Φ₁) Φ₂ := by
  rw [orbitSupDist, le_csInf_iff (bddBelow_range_embeddingSupDist act Φ₁ Φ₂) (Set.range_nonempty _)]
  simp

theorem orbitSupDist_nonneg [Nonempty G] (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) :
    0 ≤ orbitSupDist act Φ₁ Φ₂ :=
  (le_orbitSupDist_iff act Φ₁ Φ₂).2 fun g ↦ embeddingSupDist_nonneg (act g ∘ Φ₁) Φ₂

/-- For finite nonempty `G`, `orbitSupDist` equals `Finset.inf'`. -/
theorem orbitSupDist_eq_inf' [Fintype G] [Nonempty G] (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) :
    orbitSupDist act Φ₁ Φ₂ =
      Finset.univ.inf' Finset.univ_nonempty fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂ := by
  refine le_antisymm ?_ ((le_orbitSupDist_iff act Φ₁ Φ₂).2 fun g ↦
    Finset.inf'_le (f := fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂) (Finset.mem_univ g))
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂
  exact hg ▸ orbitSupDist_le act Φ₁ Φ₂ g

/-- For finite nonempty `G`, `orbitSupDist` is attained by some `g : G`. -/
theorem exists_orbitSupDist_eq [Finite G] [Nonempty G] (act : G → X ≃ᵢ X) (Φ₁ Φ₂ : V → X) :
    ∃ g : G, orbitSupDist act Φ₁ Φ₂ = embeddingSupDist (act g ∘ Φ₁) Φ₂ := by
  let _ : Fintype G := Fintype.ofFinite G; rw [orbitSupDist_eq_inf']
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun g ↦ embeddingSupDist (act g ∘ Φ₁) Φ₂
  exact ⟨g, hg⟩

/-- Self-distance vanishes whenever `act` contains the identity isometry. -/
theorem orbitSupDist_self [Nonempty G] {act : G → X ≃ᵢ X}
    (hid : ∃ e : G, act e = IsometryEquiv.refl X) (Φ : V → X) :
    orbitSupDist act Φ Φ = 0 := by
  obtain ⟨e, he⟩ := hid
  exact le_antisymm
    ((orbitSupDist_le act Φ Φ e).trans (by rw [he]; exact (embeddingSupDist_self Φ).le))
    (orbitSupDist_nonneg act Φ Φ)

/-- Symmetry of `orbitSupDist` whenever `act` is closed under inverses. -/
theorem orbitSupDist_comm [Nonempty G] {act : G → X ≃ᵢ X}
    (hinv : ∀ g : G, ∃ g' : G, act g' = (act g).symm) (Φ₁ Φ₂ : V → X) :
    orbitSupDist act Φ₁ Φ₂ = orbitSupDist act Φ₂ Φ₁ := by
  have hle : ∀ Ψ₁ Ψ₂ : V → X, orbitSupDist act Ψ₁ Ψ₂ ≤ orbitSupDist act Ψ₂ Ψ₁ := fun Ψ₁ Ψ₂ ↦
    (le_orbitSupDist_iff act Ψ₂ Ψ₁).2 fun g ↦ by
      obtain ⟨g', hg'⟩ := hinv g
      calc orbitSupDist act Ψ₁ Ψ₂ ≤ embeddingSupDist (act g' ∘ Ψ₁) Ψ₂ :=
            orbitSupDist_le act Ψ₁ Ψ₂ g'
        _ = embeddingSupDist (act g ∘ (act g' ∘ Ψ₁)) (act g ∘ Ψ₂) :=
            (embeddingSupDist_comp_isometry (act g).isometry _ _).symm
        _ = embeddingSupDist Ψ₁ (act g ∘ Ψ₂) := by congr 1; ext v; simp [hg']
        _ = embeddingSupDist (act g ∘ Ψ₂) Ψ₁ := embeddingSupDist_comm _ _
  exact le_antisymm (hle Φ₁ Φ₂) (hle Φ₂ Φ₁)

/-- Triangle inequality for `orbitSupDist` whenever `act` is closed under composition. -/
theorem orbitSupDist_triangle [Nonempty G] {act : G → X ≃ᵢ X}
    (hcomp : ∀ g₁ g₂ : G, ∃ g₃ : G, act g₃ = (act g₁).trans (act g₂))
    (Φ₁ Φ₂ Φ₃ : V → X) :
    orbitSupDist act Φ₁ Φ₃ ≤ orbitSupDist act Φ₁ Φ₂ + orbitSupDist act Φ₂ Φ₃ := by
  have hbound : ∀ g₁ g₂ : G, orbitSupDist act Φ₁ Φ₃ ≤
      embeddingSupDist (act g₁ ∘ Φ₁) Φ₂ + embeddingSupDist (act g₂ ∘ Φ₂) Φ₃ := fun g₁ g₂ ↦ by
    obtain ⟨g₃, hg₃⟩ := hcomp g₁ g₂
    calc orbitSupDist act Φ₁ Φ₃ ≤ embeddingSupDist (act g₃ ∘ Φ₁) Φ₃ :=
          orbitSupDist_le act Φ₁ Φ₃ g₃
      _ = embeddingSupDist (act g₂ ∘ (act g₁ ∘ Φ₁)) Φ₃ := by congr 1; ext v; simp [hg₃]
      _ ≤ embeddingSupDist (act g₂ ∘ (act g₁ ∘ Φ₁)) (act g₂ ∘ Φ₂) +
            embeddingSupDist (act g₂ ∘ Φ₂) Φ₃ := embeddingSupDist_triangle _ _ _
      _ = embeddingSupDist (act g₁ ∘ Φ₁) Φ₂ + embeddingSupDist (act g₂ ∘ Φ₂) Φ₃ := by
          rw [embeddingSupDist_comp_isometry (act g₂).isometry]
  have h1 : ∀ g₁ : G, orbitSupDist act Φ₁ Φ₃ - embeddingSupDist (act g₁ ∘ Φ₁) Φ₂ ≤
      orbitSupDist act Φ₂ Φ₃ := fun g₁ ↦
    (le_orbitSupDist_iff act Φ₂ Φ₃).2 fun g₂ ↦ by linarith [hbound g₁ g₂]
  have h2 : orbitSupDist act Φ₁ Φ₃ - orbitSupDist act Φ₂ Φ₃ ≤ orbitSupDist act Φ₁ Φ₂ :=
    (le_orbitSupDist_iff act Φ₁ Φ₂).2 fun g₁ ↦ by linarith [h1 g₁]
  linarith

end OrbitSupDist

/-! ### 3. Planar uniform square measure, product sampling, and pairwise distinct distances -/

section UniformSquare

/-- Normalized uniform probability measure on $[-L/2, L/2]^2 \subset \mathbb{R}^2$ for $L > 0$
(and the zero measure when $L \le 0$). -/
def uniformSquareMeasure (L : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal (L ^ 2))⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)}

/-- Definitional unfolding of `ProbabilityTheory.uniformSquareMeasure`. -/
theorem uniformSquareMeasure_def (L : ℝ) :
    uniformSquareMeasure L =
      (ENNReal.ofReal (L ^ 2))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
          {p : EuclideanSpace ℝ (Fin 2) |
            p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)} := by rfl

private def centeredSquareSet (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) |
    p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)}

private lemma measurableSet_centeredSquareSet (L : ℝ) : MeasurableSet (centeredSquareSet L) :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma volume_centeredSquareSet (L : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (centeredSquareSet L) =
      if 0 ≤ L then ENNReal.ofReal (L ^ 2) else 0 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-(L / 2)) (L / 2)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' box = centeredSquareSet L := by
    ext p; simp only [Set.mem_preimage, box, Set.mem_univ_pi, centeredSquareSet, Set.mem_ofPred_eq,
      Fin.forall_fin_two]; rfl
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc, show L / 2 - -(L / 2) = L by ring]
  by_cases hL : 0 ≤ L
  · simp [hL, sq, ENNReal.ofReal_mul hL]
  · simp [hL, ENNReal.ofReal_of_nonpos (le_of_not_ge hL)]

/-- When `L ≤ 0`, `uniformSquareMeasure L` is the zero measure. -/
theorem uniformSquareMeasure_of_nonpos {L : ℝ} (hL : L ≤ 0) : uniformSquareMeasure L = 0 := by
  rw [uniformSquareMeasure, Measure.ennreal_smul_eq_zero]; right; rw [Measure.restrict_eq_zero]
  change (volume : Measure (EuclideanSpace ℝ (Fin 2))) (centeredSquareSet L) = 0
  rw [volume_centeredSquareSet]; rcases hL.lt_or_eq with hlt | rfl <;> simp [not_le.mpr, *]

/-- Negative witness: `uniformSquareMeasure 0` is not a probability measure. -/
theorem not_isProbabilityMeasure_uniformSquareMeasure_zero :
    ¬ IsProbabilityMeasure (uniformSquareMeasure 0) := fun h ↦ by
  have huniv := h.measure_univ; rw [uniformSquareMeasure_of_nonpos le_rfl] at huniv; simp at huniv

/-- For `0 < L`, `uniformSquareMeasure L` is a Borel probability measure. -/
theorem isProbabilityMeasure_uniformSquareMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformSquareMeasure L) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [uniformSquareMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  change (ENNReal.ofReal (L ^ 2))⁻¹ *
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (centeredSquareSet L) = 1
  rw [volume_centeredSquareSet, ite_eq_left hL.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne'
    ENNReal.ofReal_ne_top

/-- Evaluation of `uniformSquareMeasure L` on a measurable set. -/
theorem uniformSquareMeasure_apply (L : ℝ) {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) :
    uniformSquareMeasure L s =
      (ENNReal.ofReal (L ^ 2))⁻¹ *
        volume (s ∩ {p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)}) := by
  rw [uniformSquareMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- Real-valued mass of a measurable set under `uniformSquareMeasure L` (`0 < L`). -/
theorem uniformSquareMeasure_real_apply {L : ℝ} (hL : 0 < L)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    (uniformSquareMeasure L).real s =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (s ∩ {p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)}) / L ^ 2 := by
  rw [measureReal_def, uniformSquareMeasure_apply L hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sq_pos_of_pos hL).le, measureReal_def, ← div_eq_inv_mul]

/-- `uniformSquareMeasure L` is absolutely continuous with respect to Lebesgue measure. -/
theorem uniformSquareMeasure_absolutelyContinuous_volume (L : ℝ) :
    uniformSquareMeasure L ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [uniformSquareMeasure]; exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _

/-- Almost every point drawn from `uniformSquareMeasure L` lies in $[-L/2, L/2]^2$. -/
theorem uniformSquareMeasure_ae_mem_square (L : ℝ) :
    ∀ᵐ p ∂uniformSquareMeasure L,
      p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2) := by
  rw [ae_iff, uniformSquareMeasure, smul_apply, smul_eq_mul]
  change (ENNReal.ofReal (L ^ 2))⁻¹ *
      (volume.restrict (centeredSquareSet L)) (centeredSquareSet L)ᶜ = 0
  rw [Measure.restrict_apply (measurableSet_centeredSquareSet L).compl, Set.compl_inter_self]; simp

/-- Every isometry equivalence of `EuclideanSpace ℝ (Fin 2)` preserving $[-L/2, L/2]^2$ preserves
`uniformSquareMeasure L`. -/
theorem measurePreserving_isometryEquiv_uniformSquareMeasure (L : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (hsq : ∀ p : EuclideanSpace ℝ (Fin 2),
      (f p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ f p 1 ∈ Set.Icc (-(L / 2)) (L / 2)) ↔
        (p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2))) :
    MeasurePreserving f (uniformSquareMeasure L) (uniformSquareMeasure L) := by
  have hvol : MeasurePreserving f (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume := by
    have hcomp : (fun y ↦ y + f 0) ∘ (f.toRealLinearIsometryEquiv : _ → _) = f := by
      funext x; simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    simpa only [hcomp] using
      (measurePreserving_add_right volume (f 0)).comp f.toRealLinearIsometryEquiv.measurePreserving
  have hpre : f ⁻¹' centeredSquareSet L = centeredSquareSet L := Set.ext hsq
  refine ⟨f.continuous.measurable, ?_⟩
  rw [uniformSquareMeasure, Measure.map_smul _ f.continuous.measurable.aemeasurable]; congr 1
  change ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (centeredSquareSet L)).map f =
    volume.restrict (centeredSquareSet L)
  ext s hs
  rw [Measure.map_apply f.continuous.measurable hs,
    Measure.restrict_apply (f.continuous.measurable hs),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter, hpre]
  exact hvol.measure_preimage (hs.inter (measurableSet_centeredSquareSet L)).nullMeasurableSet

/-- Every coordinate-permuting and coordinate-negating orthogonal isometry preserves
`uniformSquareMeasure L`. -/
theorem measurePreserving_coordSignSwap_uniformSquareMeasure (L : ℝ)
    (τ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ s i * p (τ i))
      (uniformSquareMeasure L) (uniformSquareMeasure L) := by
  have hs_sq : ∀ i, s i * s i = 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  have hs_abs : ∀ i, |s i| = 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  let f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ s i * p (τ i)
      invFun := fun q ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ s (τ.symm j) * q (τ.symm j)
      left_inv := fun p ↦ by ext j; simp [← mul_assoc, hs_sq]
      right_inv := fun q ↦ by ext i; simp [← mul_assoc, hs_sq]
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
        rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
        refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
        simp only [Real.dist_eq, WithLp.equiv_symm_apply, ← mul_sub, abs_mul, hs_abs, one_mul] }
  refine measurePreserving_isometryEquiv_uniformSquareMeasure L f fun p ↦ ?_
  have hneg : ∀ x : ℝ, -x ∈ Set.Icc (-(L / 2)) (L / 2) ↔ x ∈ Set.Icc (-(L / 2)) (L / 2) :=
    fun x ↦ by simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hc : ∀ i : Fin 2,
      (f p) i ∈ Set.Icc (-(L / 2)) (L / 2) ↔ p (τ i) ∈ Set.Icc (-(L / 2)) (L / 2) := fun i ↦ by
    change s i * p (τ i) ∈ Set.Icc (-(L / 2)) (L / 2) ↔ p (τ i) ∈ Set.Icc (-(L / 2)) (L / 2)
    rcases hs i with h | h <;> simp [h, hneg]
  rw [hc 0, hc 1]
  match h0 : τ 0, h1 : τ 1 with
  | 0, 0 | 1, 1 => exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
  | 0, 1 => rfl
  | 1, 0 => exact and_comm

/-- The **i.i.d. product sample measure** `Measure.pi (fun _ : ι ↦ ν)` on `ι → X`. -/
def uniformSampleMeasure (ι : Type*) [Fintype ι] {X : Type*} [MeasurableSpace X]
    (ν : Measure X) : Measure (ι → X) :=
  Measure.pi fun _ : ι ↦ ν

/-- Definitional unfolding of `ProbabilityTheory.uniformSampleMeasure`. -/
theorem uniformSampleMeasure_def (ι : Type*) [Fintype ι] {X : Type*} [MeasurableSpace X]
    (ν : Measure X) :
    uniformSampleMeasure ι ν = Measure.pi fun _ : ι ↦ ν := by rfl

instance isProbabilityMeasure_uniformSampleMeasure (ι : Type*) [Fintype ι]
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (uniformSampleMeasure ι ν) := by
  rw [uniformSampleMeasure]; infer_instance

/-- Every coordinate evaluation `Ψ ↦ Ψ v` is measure-preserving under `uniformSampleMeasure`. -/
theorem measurePreserving_eval_uniformSampleMeasure {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) :
    MeasurePreserving (fun Ψ : ι → X ↦ Ψ v) (uniformSampleMeasure ι ν) ν :=
  measurePreserving_eval (fun _ : ι ↦ ν) v

/-- Coordinate evaluations are mutually independent under `uniformSampleMeasure ι ν`. -/
theorem iIndepFun_eval_uniformSampleMeasure {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    iIndepFun (fun (i : ι) (Ψ : ι → X) ↦ Ψ i) (uniformSampleMeasure ι ν) :=
  iIndepFun_pi (μ := fun _ : ι ↦ ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- **Almost-surely pairwise distinct inter-point distances** for any `ν ≪ μ` where `μ` is an
additive Haar measure on a nontrivial finite-dimensional real normed space `E`. -/
theorem ae_pairwise_dist_ne_of_absolutelyContinuous {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure ν] (hν : ν ≪ μ) :
    ∀ᵐ Ψ ∂uniformSampleMeasure ι ν,
      ∀ u₁ v₁ u₂ v₂ : ι, u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Set ι) ≠ {u₂, v₂} →
        dist (Ψ u₁) (Ψ v₁) ≠ dist (Ψ u₂) (Ψ v₂) := by
  classical
  simp_rw [ae_all_iff]
  intro u₁ v₁ u₂ v₂ hne₁ _ hpair
  have hex_w : ∃ w w' : ι, ({u₁, v₁} : Set ι) = {w, w'} ∧ w ≠ w' ∧ w ≠ u₂ ∧ w ≠ v₂ := by
    by_cases hu : u₁ ≠ u₂ ∧ u₁ ≠ v₂
    · exact ⟨u₁, v₁, rfl, hne₁, hu.1, hu.2⟩
    · by_cases hv : v₁ ≠ u₂ ∧ v₁ ≠ v₂
      · exact ⟨v₁, u₁, Set.pair_comm _ _, hne₁.symm, hv.1, hv.2⟩
      · exfalso; apply hpair; ext x
        have hu' : u₁ = u₂ ∨ u₁ = v₂ := by tauto
        have hv' : v₁ = u₂ ∨ v₁ = v₂ := by tauto
        rcases hu' with rfl | rfl <;> rcases hv' with h | h
        · exact absurd h.symm hne₁
        · subst h; simp
        · subst h; simp [or_comm]
        · exact absurd h.symm hne₁
  obtain ⟨w, w', hww', hne_w, hwu₂, hwv₂⟩ := hex_w
  have hdist_eq : ∀ Ψ : ι → E, dist (Ψ u₁) (Ψ v₁) = dist (Ψ w) (Ψ w') := fun Ψ ↦ by
    have hu_mem : u₁ ∈ ({w, w'} : Set ι) := hww' ▸ Set.mem_insert _ _
    have hv_mem : v₁ ∈ ({w, w'} : Set ι) := hww' ▸ Set.mem_insert_of_mem _ rfl
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with h | h
    · exact absurd h.symm hne₁
    · subst h; rfl
    · subst h; exact dist_comm _ _
    · exact absurd h.symm hne₁
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ ν) w
  let bad : Set (E × ({i : ι // i ≠ w} → E)) :=
    {p | dist p.1 (p.2 ⟨w', hne_w.symm⟩) = dist (p.2 ⟨u₂, hwu₂.symm⟩) (p.2 ⟨v₂, hwv₂.symm⟩)}
  have hbad_meas : MeasurableSet bad := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hpre : (MeasurableEquiv.piSplitAt w fun _ : ι ↦ E) ⁻¹' bad =
      {Ψ : ι → E | dist (Ψ u₁) (Ψ v₁) = dist (Ψ u₂) (Ψ v₂)} := by
    ext Ψ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, MeasurableEquiv.piSplitAt_apply,
      hdist_eq Ψ]
  rw [ae_iff]
  change uniformSampleMeasure ι ν {Ψ : ι → E | ¬ dist (Ψ u₁) (Ψ v₁) ≠ dist (Ψ u₂) (Ψ v₂)} = 0
  simp only [not_not, uniformSampleMeasure, ← hpre]
  rw [hsplit.measure_preimage hbad_meas.nullMeasurableSet, Measure.prod_apply_symm hbad_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).2
    (ae_of_all _ fun y ↦ ?_)
  have hslice : (Prod.mk · y) ⁻¹' bad =
      Metric.sphere (y ⟨w', hne_w.symm⟩) (dist (y ⟨u₂, hwu₂.symm⟩) (y ⟨v₂, hwv₂.symm⟩)) := by
    ext x; simp [bad, dist_eq_norm]
  dsimp only; rw [hslice]; exact hν (Measure.addHaar_sphere μ _ _)

/-- Almost-sure pairwise distinct Euclidean distances under `uniformSquareMeasure L` (`0 < L`). -/
theorem ae_pairwise_dist_ne_uniformSquareMeasure {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) :
    ∀ᵐ Ψ ∂uniformSampleMeasure ι (uniformSquareMeasure L),
      ∀ u₁ v₁ u₂ v₂ : ι, u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Set ι) ≠ {u₂, v₂} →
        dist (Ψ u₁) (Ψ v₁) ≠ dist (Ψ u₂) (Ψ v₂) := by
  have : IsProbabilityMeasure (uniformSquareMeasure L) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  exact ae_pairwise_dist_ne_of_absolutelyContinuous
    (uniformSquareMeasure_absolutelyContinuous_volume L)

end UniformSquare

/-! ### 4. Hitting count binomial law, variance, and multiplicative Chernoff tails -/

section HittingCounts

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

private lemma measurable_card_filter_mem {s : Set X} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) : Measurable (fun Ψ : ι → X ↦ #{i : ι | Ψ i ∈ s}) := by
  have hsum : (fun Ψ : ι → X ↦ #{i : ι | Ψ i ∈ s}) =
      fun Ψ ↦ ∑ i : ι, if Ψ i ∈ s then (1 : ℕ) else 0 := by funext Ψ; rw [Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (hs.preimage (measurable_pi_apply i)) measurable_const measurable_const

/-- **Exact hitting-count binomial law** under `uniformSampleMeasure ι ν`. -/
theorem hasLaw_card_filter_mem_uniformSample (ν : Measure X) [IsProbabilityMeasure ν]
    {s : Set X} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    HasLaw (fun Ψ : ι → X ↦ #{i : ι | Ψ i ∈ s})
      Bin(Fintype.card ι, ⟨ν.real s, measureReal_nonneg, measureReal_le_one⟩)
      (uniformSampleMeasure ι ν) := by
  have h := TauCeti.Probability.hasLaw_card_filter_mem_pi (fun _ : ι ↦ ν)
    (s := fun _ ↦ s) (fun _ ↦ hs)
  rw [uniformSampleMeasure]; convert h using 1
  exact (TauCeti.Probability.poissonBinomialMeasure_const _).symm

/-- Exact avoidance probability under `uniformSampleMeasure ι ν`. -/
theorem measureReal_forall_not_mem_uniformSample (ν : Measure X) [IsProbabilityMeasure ν]
    {s : Set X} (hs : MeasurableSet s) :
    (uniformSampleMeasure ι ν).real {Ψ : ι → X | ∀ i : ι, Ψ i ∉ s} =
      (1 - ν.real s) ^ Fintype.card ι := by
  classical
  have hlaw := hasLaw_card_filter_mem_uniformSample (ι := ι) ν hs
  have hset : {Ψ : ι → X | ∀ i : ι, Ψ i ∉ s} =
      (fun Ψ : ι → X ↦ #{i : ι | Ψ i ∈ s}) ⁻¹' ({0} : Set ℕ) := by
    ext Ψ; simp [Finset.filter_eq_empty_iff]
  rw [hset, ← map_measureReal_apply (measurable_card_filter_mem hs) (measurableSet_singleton 0),
    hlaw.map_eq, binomial_real_zero]

/-- Exact variance of the real-cast hitting count under `uniformSampleMeasure ι ν`. -/
theorem variance_card_filter_mem_uniformSample (ν : Measure X) [IsProbabilityMeasure ν]
    {s : Set X} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Var[fun Ψ : ι → X ↦ (#{i : ι | Ψ i ∈ s} : ℝ); uniformSampleMeasure ι ν] =
      ν.real s * (1 - ν.real s) * Fintype.card ι := by
  have hcast : HasLaw (fun Ψ : ι → X ↦ (#{i : ι | Ψ i ∈ s} : ℝ))
      Bin(ℝ, Fintype.card ι, ⟨ν.real s, measureReal_nonneg, measureReal_le_one⟩)
      (uniformSampleMeasure ι ν) :=
    (hasLaw_map (by fun_prop)).comp (hasLaw_card_filter_mem_uniformSample (ι := ι) ν hs)
  simpa using TauCeti.Probability.variance_of_hasLaw_binomial hcast

/-- Upper-tail multiplicative Chernoff bound for hitting counts (`δ ∈ [0, 1]`). -/
theorem measureReal_card_filter_mem_ge_one_add_mul_le_exp_div_three
    (ν : Measure X) [IsProbabilityMeasure ν] {s : Set X} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | (1 + δ) * (Fintype.card ι * ν.real s) ≤ (#{i : ι | Ψ i ∈ s} : ℝ)} ≤
      Real.exp (-(Fintype.card ι * ν.real s) * δ ^ 2 / 3) := by
  simpa [mul_comm] using measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    (hasLaw_card_filter_mem_uniformSample (ι := ι) ν hs) hδ0 hδ1

/-- Lower-tail multiplicative Chernoff bound for hitting counts (`0 ≤ δ`). -/
theorem measureReal_card_filter_mem_le_one_sub_mul_le_exp
    (ν : Measure X) [IsProbabilityMeasure ν] {s : Set X} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | (#{i : ι | Ψ i ∈ s} : ℝ) ≤ (1 - δ) * (Fintype.card ι * ν.real s)} ≤
      Real.exp (-(Fintype.card ι * ν.real s) * δ ^ 2 / 2) := by
  simpa [mul_comm] using measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_card_filter_mem_uniformSample (ι := ι) ν hs) hδ0

end HittingCounts

/-! ### 5. Conditional binomial degree distribution and stochastic dominance -/

section ConditionalDegree

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **closed-ball probability** `ν.real (Metric.closedBall x r)` packaged in `I = [0, 1]`. -/
def closedBallProb (ν : Measure X) [IsProbabilityMeasure ν] (r : ℝ) (x : X) : I :=
  ⟨ν.real (Metric.closedBall x r), measureReal_nonneg, measureReal_le_one⟩

/-- Definitional unfolding of `ProbabilityTheory.closedBallProb`. -/
theorem closedBallProb_def (ν : Measure X) [IsProbabilityMeasure ν] (r : ℝ) (x : X) :
    closedBallProb ν r x =
      ⟨ν.real (Metric.closedBall x r), measureReal_nonneg, measureReal_le_one⟩ := by rfl

@[simp, grind =]
theorem coe_closedBallProb (ν : Measure X) [IsProbabilityMeasure ν] (r : ℝ) (x : X) :
    (closedBallProb ν r x : ℝ) = ν.real (Metric.closedBall x r) := by rfl

/-- Measurability of `x ↦ closedBallProb ν r x` in a second-countable space. -/
theorem measurable_coe_closedBallProb [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (r : ℝ) :
    Measurable fun x : X ↦ (closedBallProb ν r x : ℝ) := by
  have hset : MeasurableSet {p : X × X | p.2 ∈ Metric.closedBall p.1 r} :=
    measurableSet_le (f := fun p : X × X ↦ dist p.2 p.1) (by fun_prop) measurable_const
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset (ν := ν))

omit [MeasurableSpace X] in
private lemma degree_geometricGraph_eq_card_subtype [DecidableEq ι] (Ψ : ι → X) (r : ℝ) (v : ι)
    [DecidablePred fun w : {w : ι // w ≠ v} ↦ Ψ w.val ∈ Metric.closedBall (Ψ v) r] :
    (SimpleGraph.geometricGraph Ψ r).degree v =
      #{w : {w : ι // w ≠ v} | Ψ w.val ∈ Metric.closedBall (Ψ v) r} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, ((SimpleGraph.mem_neighborFinset _ _ _).1 hw).1.symm⟩)
    (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
  · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    rw [SimpleGraph.geometricGraph_adj] at hadj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall, dist_comm]
    exact hadj.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall] at hw
    refine ⟨w.val, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.geometricGraph_adj]
    exact ⟨w.property.symm, by rwa [dist_comm]⟩

private lemma measurable_binomial_apply [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) (r : ℝ) (A : Set ℕ) :
    Measurable fun x : X ↦ Bin(n, closedBallProb ν r x) A := by
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure ℕ), (∑ k ∈ s, f k) A = ∑ k ∈ s, f k A := by
    intro s f; induction s using Finset.cons_induction with | empty => simp | cons _ _ _ _ => simp
  have hrew : (fun x : X ↦ Bin(n, closedBallProb ν r x) A) =
      fun x : X ↦ ∑ k ∈ Finset.Iic n,
        ENNReal.ofReal ((n.choose k : ℝ) * (closedBallProb ν r x : ℝ) ^ k *
          (1 - (closedBallProb ν r x : ℝ)) ^ (n - k)) * (Measure.dirac k A) := by
    funext x; rw [binomial_eq_sum_dirac, hsum_apply]; simp only [smul_apply, smul_eq_mul]
  rw [hrew]; refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hp := measurable_coe_closedBallProb ν r
  exact (ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (hp.pow_const k)).mul
      ((measurable_const.sub hp).pow_const (n - k)))).mul measurable_const

private lemma integrable_binomial_real_closedBallProb
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) (r : ℝ) (S : Set X) (A : Set ℕ) :
    Integrable (fun x : X ↦ (Bin(n, closedBallProb ν r x)).real A) (ν.restrict S) :=
  Integrable.of_bound
    (ENNReal.measurable_toReal.comp (measurable_binomial_apply ν n r A)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- **Exact conditional binomial degree identity (`ℝ≥0∞` form)** under `uniformSampleMeasure`. -/
theorem measure_mem_and_degree_uniformSample
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) (P : ℕ → Prop) :
    uniformSampleMeasure ι ν
        {Ψ : ι → X | Ψ v ∈ S ∧ P ((SimpleGraph.geometricGraph Ψ r).degree v)} =
      ∫⁻ x in S, Bin(Fintype.card ι - 1, closedBallProb ν r x) {k | P k} ∂ν := by
  classical
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ ν) v
  let cnt : X × ({w : ι // w ≠ v} → X) → ℕ :=
    fun p ↦ #{w : {w : ι // w ≠ v} | p.2 w ∈ Metric.closedBall p.1 r}
  have hcnt_meas : Measurable cnt := by
    have hsum : cnt = fun p ↦ ∑ w : {w : ι // w ≠ v},
        if dist (p.2 w) p.1 ≤ r then (1 : ℕ) else 0 := by funext p; exact Finset.card_filter _ _
    rw [hsum]
    exact Finset.measurable_sum _ fun w _ ↦
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        measurable_const measurable_const
  let Eset : Set (X × ({w : ι // w ≠ v} → X)) := {p | p.1 ∈ S ∧ P (cnt p)}
  have hEset_meas : MeasurableSet Eset :=
    (hS.preimage measurable_fst).inter
      ((MeasurableSet.of_discrete (s := {k | P k})).preimage hcnt_meas)
  have hpre : (MeasurableEquiv.piSplitAt v fun _ : ι ↦ X) ⁻¹' Eset =
      {Ψ : ι → X | Ψ v ∈ S ∧ P ((SimpleGraph.geometricGraph Ψ r).degree v)} := by
    ext Ψ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Eset, MeasurableEquiv.piSplitAt_apply, cnt]
    rw [degree_geometricGraph_eq_card_subtype Ψ r v]
  rw [uniformSampleMeasure, ← hpre, hsplit.measure_preimage hEset_meas.nullMeasurableSet,
    Measure.prod_apply hEset_meas, ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have hslice : Prod.mk x ⁻¹' Eset =
        (fun Ψ' : {w : ι // w ≠ v} → X ↦ #{w | Ψ' w ∈ Metric.closedBall x r}) ⁻¹' {k | P k} := by
      ext Ψ'; simp [Eset, cnt, hx]
    have hbm : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
    have hlaw := hasLaw_card_filter_mem_uniformSample (ι := {w : ι // w ≠ v}) ν hbm
    have hcard : Fintype.card {w : ι // w ≠ v} = Fintype.card ι - 1 := by
      simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun w : ι ↦ w = v)
    rw [hcard] at hlaw
    have hmap := hlaw.map_eq; rw [uniformSampleMeasure] at hmap
    rw [hslice, ← Measure.map_apply (measurable_card_filter_mem hbm) MeasurableSet.of_discrete,
      hmap]; rfl
  · rw [Set.indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹' Eset = ∅ := by ext Ψ'; simp [Eset, hx]
    simp [hemp]

/-- **Exact conditional binomial degree identity (`ℝ` form)** under `uniformSampleMeasure`. -/
theorem measureReal_mem_and_degree_uniformSample
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) (P : ℕ → Prop) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | Ψ v ∈ S ∧ P ((SimpleGraph.geometricGraph Ψ r).degree v)} =
      ∫ x in S, (Bin(Fintype.card ι - 1, closedBallProb ν r x)).real {k | P k} ∂ν := by
  rw [measureReal_def, measure_mem_and_degree_uniformSample ν v r hS P]
  have hint := integrable_binomial_real_closedBallProb ν (Fintype.card ι - 1) r S {k | P k}
  have hof : ∫⁻ x in S, Bin(Fintype.card ι - 1, closedBallProb ν r x) {k | P k} ∂ν =
      ∫⁻ x in S, ENNReal.ofReal
        ((Bin(Fintype.card ι - 1, closedBallProb ν r x)).real {k | P k}) ∂ν :=
    lintegral_congr fun _ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Increasing the success probability decreases `Bin(n, p).real (Set.Iic k)`. -/
theorem binomial_real_Iic_anti_prob (n : ℕ) {p q : I} (hpq : p ≤ q) (k : ℕ) :
    Bin(n, q).real (Set.Iic k) ≤ Bin(n, p).real (Set.Iic k) := by
  have hcdf (r : I) : cdf Bin(ℝ, n, r) (k : ℝ) = Bin(n, r).real (Set.Iic k) := by
    rw [Measure.cdf_map_natCast _ (Nat.cast_nonneg k), Nat.floor_natCast]
  rw [← hcdf q, ← hcdf p]
  exact TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob n hpq (k : ℝ)

/-- **Upper stochastic-dominance degree tail bound (integer threshold)**. -/
theorem measureReal_mem_and_degree_ge_le_of_closedBallProb_le
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) {p_hi : I}
    (hhi : ∀ x ∈ S, closedBallProb ν r x ≤ p_hi) (k : ℕ) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | Ψ v ∈ S ∧ k ≤ (SimpleGraph.geometricGraph Ψ r).degree v} ≤
      ν.real S * Bin(Fintype.card ι - 1, p_hi).real (Set.Ici k) := by
  rw [measureReal_mem_and_degree_uniformSample ν v r hS (fun j ↦ k ≤ j)]
  calc ∫ x in S, (Bin(Fintype.card ι - 1, closedBallProb ν r x)).real (Set.Ici k) ∂ν
      ≤ ∫ _x in S, Bin(Fintype.card ι - 1, p_hi).real (Set.Ici k) ∂ν :=
        integral_mono_ae
          (integrable_binomial_real_closedBallProb ν (Fintype.card ι - 1) r S (Set.Ici k))
          (integrable_const _) (by
            filter_upwards [ae_restrict_mem hS] with x hx
            exact TauCeti.Probability.monotone_binomial_tail (Fintype.card ι - 1) k (hhi x hx))
    _ = ν.real S * Bin(Fintype.card ι - 1, p_hi).real (Set.Ici k) := by
        rw [setIntegral_const, smul_eq_mul]

/-- **Lower stochastic-dominance degree tail bound (integer threshold)**. -/
theorem measureReal_mem_and_degree_le_le_of_le_closedBallProb
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) {p_lo : I}
    (hlo : ∀ x ∈ S, p_lo ≤ closedBallProb ν r x) (k : ℕ) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | Ψ v ∈ S ∧ (SimpleGraph.geometricGraph Ψ r).degree v ≤ k} ≤
      ν.real S * Bin(Fintype.card ι - 1, p_lo).real (Set.Iic k) := by
  rw [measureReal_mem_and_degree_uniformSample ν v r hS (fun j ↦ j ≤ k)]
  calc ∫ x in S, (Bin(Fintype.card ι - 1, closedBallProb ν r x)).real (Set.Iic k) ∂ν
      ≤ ∫ _x in S, Bin(Fintype.card ι - 1, p_lo).real (Set.Iic k) ∂ν :=
        integral_mono_ae
          (integrable_binomial_real_closedBallProb ν (Fintype.card ι - 1) r S (Set.Iic k))
          (integrable_const _) (by
            filter_upwards [ae_restrict_mem hS] with x hx
            exact binomial_real_Iic_anti_prob (Fintype.card ι - 1) (hlo x hx) k)
    _ = ν.real S * Bin(Fintype.card ι - 1, p_lo).real (Set.Iic k) := by
        rw [setIntegral_const, smul_eq_mul]

/-- **Upper stochastic-dominance degree tail bound (real threshold)**. -/
theorem measureReal_mem_and_degree_ge_real_le_of_closedBallProb_le
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) {p_hi : I}
    (hhi : ∀ x ∈ S, closedBallProb ν r x ≤ p_hi) (t : ℝ) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | Ψ v ∈ S ∧ t ≤ ((SimpleGraph.geometricGraph Ψ r).degree v : ℝ)} ≤
      ν.real S * Bin(ℝ, Fintype.card ι - 1, p_hi).real (Set.Ici t) := by
  have hcast : Bin(ℝ, Fintype.card ι - 1, p_hi).real (Set.Ici t) =
      Bin(Fintype.card ι - 1, p_hi).real (Set.Ici ⌈t⌉₊) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]; congr 1; ext k; simp [Nat.ceil_le]
  have hset : {Ψ : ι → X | Ψ v ∈ S ∧ t ≤ ((SimpleGraph.geometricGraph Ψ r).degree v : ℝ)} =
      {Ψ : ι → X | Ψ v ∈ S ∧ ⌈t⌉₊ ≤ (SimpleGraph.geometricGraph Ψ r).degree v} := by
    ext Ψ; simp [Nat.ceil_le]
  rw [hcast, hset]; exact measureReal_mem_and_degree_ge_le_of_closedBallProb_le ν v r hS hhi ⌈t⌉₊

/-- **Lower stochastic-dominance degree tail bound (real threshold)**. -/
theorem measureReal_mem_and_degree_le_real_le_of_le_closedBallProb
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (v : ι) (r : ℝ)
    {S : Set X} (hS : MeasurableSet S) {p_lo : I}
    (hlo : ∀ x ∈ S, p_lo ≤ closedBallProb ν r x) (t : ℝ) :
    (uniformSampleMeasure ι ν).real
        {Ψ : ι → X | Ψ v ∈ S ∧ ((SimpleGraph.geometricGraph Ψ r).degree v : ℝ) ≤ t} ≤
      ν.real S * Bin(ℝ, Fintype.card ι - 1, p_lo).real (Set.Iic t) := by
  by_cases ht : t < 0
  · have hemp :
        {Ψ : ι → X | Ψ v ∈ S ∧ ((SimpleGraph.geometricGraph Ψ r).degree v : ℝ) ≤ t} = ∅ := by
      ext Ψ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun _ ↦ ht.trans_le (Nat.cast_nonneg _)
    rw [hemp, measureReal_empty]; exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · have ht0 : 0 ≤ t := le_of_not_gt ht
    have hcast : Bin(ℝ, Fintype.card ι - 1, p_lo).real (Set.Iic t) =
        Bin(Fintype.card ι - 1, p_lo).real (Set.Iic ⌊t⌋₊) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      congr 1; ext k; simp [Nat.le_floor_iff ht0]
    have hset : {Ψ : ι → X | Ψ v ∈ S ∧ ((SimpleGraph.geometricGraph Ψ r).degree v : ℝ) ≤ t} =
        {Ψ : ι → X | Ψ v ∈ S ∧ (SimpleGraph.geometricGraph Ψ r).degree v ≤ ⌊t⌋₊} := by
      ext Ψ; simp [Nat.le_floor_iff ht0]
    rw [hcast, hset]; exact measureReal_mem_and_degree_le_le_of_le_closedBallProb ν v r hS hlo ⌊t⌋₊

/-- Nontrivial conditional-degree witness on `Fin 2` under `uniformSquareMeasure 1`: at radius `2`
vertex `0` has degree `1` with probability `1`. -/
theorem measureReal_degree_eq_one_uniformSquareMeasure_two :
    (uniformSampleMeasure (Fin 2) (uniformSquareMeasure 1)).real
      {Ψ | (SimpleGraph.geometricGraph Ψ 2).degree 0 = 1} = 1 := by
  have : IsProbabilityMeasure (uniformSquareMeasure 1) :=
    isProbabilityMeasure_uniformSquareMeasure one_pos
  let sq : Set (EuclideanSpace ℝ (Fin 2)) := centeredSquareSet 1
  have hsq_meas : MeasurableSet sq := measurableSet_centeredSquareSet 1
  have hsq_prob : (uniformSquareMeasure 1).real sq = 1 := by
    have hcompl : (uniformSquareMeasure 1) sqᶜ = 0 := by
      have hae := uniformSquareMeasure_ae_mem_square 1; rw [ae_iff] at hae; exact hae
    rw [measureReal_def, (prob_compl_eq_zero_iff hsq_meas).mp hcompl, ENNReal.toReal_one]
  have hball_one : ∀ x ∈ sq, closedBallProb (uniformSquareMeasure 1) 2 x = 1 := fun x hx ↦ by
    ext; simp only [coe_closedBallProb, Set.Icc.coe_one]
    have hsub : sq ⊆ Metric.closedBall x 2 := fun y hy ↦ by
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
      have hx0 := hx.1; have hy0 := hy.1; simp only [Set.mem_Icc] at hx0 hy0
      have hx1 := hx.2; have hy1 := hy.2; simp only [Set.mem_Icc] at hx1 hy1
      have hsum : ∑ i : Fin 2, dist (y i) (x i) ^ 2 ≤ 4 := by
        simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]; nlinarith
      exact (Real.sqrt_le_sqrt hsum).trans
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hmono : (uniformSquareMeasure 1).real sq ≤
        (uniformSquareMeasure 1).real (Metric.closedBall x 2) := measureReal_mono hsub
    exact le_antisymm measureReal_le_one (by linarith)
  have hfull :
      {Ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) | (SimpleGraph.geometricGraph Ψ 2).degree 0 = 1} =ᵐ[
        uniformSampleMeasure (Fin 2) (uniformSquareMeasure 1)]
      {Ψ | Ψ 0 ∈ sq ∧ (SimpleGraph.geometricGraph Ψ 2).degree 0 = 1} := by
    have hae0 : ∀ᵐ Ψ ∂uniformSampleMeasure (Fin 2) (uniformSquareMeasure 1), Ψ 0 ∈ sq :=
      (measurePreserving_eval_uniformSampleMeasure (uniformSquareMeasure 1) (0 : Fin 2)
        ).quasiMeasurePreserving.ae (uniformSquareMeasure_ae_mem_square 1)
    filter_upwards [hae0] with Ψ hΨ; simp [hΨ]
  rw [measureReal_congr hfull,
    measureReal_mem_and_degree_uniformSample (uniformSquareMeasure 1) (0 : Fin 2) 2 hsq_meas
      (fun k ↦ k = 1),
    setIntegral_congr_fun hsq_meas fun x hx ↦ by rw [hball_one x hx],
    setIntegral_const, smul_eq_mul, hsq_prob, one_mul]
  simp

end ConditionalDegree

end ProbabilityTheory
