module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Random Intersection Graphs: Bipartite Feature Model, Measures, and Edge Marginals

This module develops the combinatorial and measure-theoretic foundations of random intersection
graphs $G(V, W, p)$ driven by an independent homogeneous Bernoulli bipartite feature array
$\omega : V \times W \to \mathrm{Bool}$ over arbitrary vertex and feature types $V, W$:

1. **Bipartite feature graphs, feature sets, intersection graphs, and vertex degrees**:
   `PaperLib.SimpleGraph.bipartiteFeatureGraph`, `PaperLib.SimpleGraph.featureSet`,
   `PaperLib.SimpleGraph.featureFinset`, `PaperLib.SimpleGraph.intersectionGraph`,
   `PaperLib.SimpleGraph.randomIntersectionGraph`, and `PaperLib.SimpleGraph.vertexDegree`.
2. **Bipartite Bernoulli product and random intersection graph laws**:
   `PaperLib.ProbabilityTheory.bipartiteBernoulliMeasure`,
   `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure`, coordinate marginals, row
   pushforwards, binomial feature-cardinality law
   (`PaperLib.ProbabilityTheory.hasLaw_card_featureFinset`), exact feature subset masses, and
   boundary Dirac laws at $p = 0$, $p = 1$, `[Subsingleton V]`, `[IsEmpty W]`.
3. **Inclusion–exclusion probabilities and marginal edge probabilities**:
   `PaperLib.ProbabilityTheory.inclusionExclusionProb` ($1 - (1 - x)^m$), unit-interval bounds and
   monotonicity, Bonferroni bounds, the sharp second-order Lagrange Taylor identity
   (`PaperLib.ProbabilityTheory.exists_inclusionExclusionProb_eq_taylor_lagrange`), asymptotic
   equivalence $1 - (1 - x)^m \sim m x$ as $m x \to 0$, disjoint-block independence
   (`PaperLib.ProbabilityTheory.iIndepFun_of_measurable_blockSigma`), and marginal edge probability
   $1 - (1 - p^2)^{|W|}$.

## Main declarations

- `PaperLib.SimpleGraph.bipartiteFeatureGraph`, `PaperLib.SimpleGraph.featureSet`,
  `PaperLib.SimpleGraph.featureFinset`, `PaperLib.SimpleGraph.intersectionGraph`,
  `PaperLib.SimpleGraph.randomIntersectionGraph`, `PaperLib.SimpleGraph.vertexDegree`.
- `PaperLib.ProbabilityTheory.bipartiteBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_card_featureFinset`,
  `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure`.
- `PaperLib.ProbabilityTheory.inclusionExclusionProb`,
  `PaperLib.ProbabilityTheory.exists_inclusionExclusionProb_eq_taylor_lagrange`,
  `PaperLib.ProbabilityTheory.tendsto_inclusionExclusionProb_div_mul_one`.
- `PaperLib.ProbabilityTheory.iIndepFun_of_measurable_blockSigma`,
  `PaperLib.ProbabilityTheory.bipartiteBernoulliMeasure_real_adj`,
  `PaperLib.ProbabilityTheory.randomIntersectionGraphMeasure_real_adj`.
-/

public section

namespace PaperLib.SimpleGraph

open MeasureTheory _root_.SimpleGraph

/-! ### 1. Bipartite feature graphs, intersection graphs, and vertex degrees -/

section CombinatorialDefs

variable {V W : Type*}

/-- Bipartite incidence graph on $V \oplus W$ joining $\mathrm{inl}\,v$ to $\mathrm{inr}\,w$ iff
$\omega(v, w) = \mathrm{true}$. -/
@[expose] def bipartiteFeatureGraph (ω : V × W → Bool) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl v, .inr w => ω (v, w) = true
    | .inr w, .inl v => ω (v, w) = true
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

theorem bipartiteFeatureGraph_def (ω : V × W → Bool) :
    bipartiteFeatureGraph ω = ⟨fun x y ↦ match x, y with
      | .inl v, .inr w => ω (v, w) = true | .inr w, .inl v => ω (v, w) = true | _, _ => False,
      ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩, ⟨by rintro (_ | _) h <;> exact h⟩⟩ := rfl

@[simp, grind =] theorem bipartiteFeatureGraph_adj_inl_inr (ω : V × W → Bool) (v : V) (w : W) :
    (bipartiteFeatureGraph ω).Adj (.inl v) (.inr w) ↔ ω (v, w) = true := Iff.rfl

@[simp, grind =] theorem bipartiteFeatureGraph_adj_inr_inl (ω : V × W → Bool) (w : W) (v : V) :
    (bipartiteFeatureGraph ω).Adj (.inr w) (.inl v) ↔ ω (v, w) = true := Iff.rfl

@[simp] theorem bipartiteFeatureGraph_not_adj_inl_inl (ω : V × W → Bool) (u v : V) :
    ¬ (bipartiteFeatureGraph ω).Adj (.inl u) (.inl v) := not_false

@[simp] theorem bipartiteFeatureGraph_not_adj_inr_inr (ω : V × W → Bool) (w₁ w₂ : W) :
    ¬ (bipartiteFeatureGraph ω).Adj (.inr w₁) (.inr w₂) := not_false

/-- Left vertices `Set.range Sum.inl` form an independent set in `bipartiteFeatureGraph ω`. -/
theorem bipartiteFeatureGraph_pairwise_not_adj_range_inl (ω : V × W → Bool) :
    (Set.range (Sum.inl : V → V ⊕ W)).Pairwise fun x y ↦ ¬ (bipartiteFeatureGraph ω).Adj x y := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _; exact bipartiteFeatureGraph_not_adj_inl_inl ω u v

/-- Right features `Set.range Sum.inr` form an independent set in `bipartiteFeatureGraph ω`. -/
theorem bipartiteFeatureGraph_pairwise_not_adj_range_inr (ω : V × W → Bool) :
    (Set.range (Sum.inr : W → V ⊕ W)).Pairwise fun x y ↦ ¬ (bipartiteFeatureGraph ω).Adj x y := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ _; exact bipartiteFeatureGraph_not_adj_inr_inr ω w₁ w₂

/-- Feature set $W_v(\omega) = \{w \in W \mid \omega(v, w) = \mathrm{true}\}$ of vertex `v`. -/
@[expose] def featureSet (ω : V × W → Bool) (v : V) : Set W := {w | ω (v, w) = true}

theorem featureSet_def (ω : V × W → Bool) (v : V) :
    featureSet ω v = {w | ω (v, w) = true} := rfl

@[simp, grind =] theorem mem_featureSet (ω : V × W → Bool) (v : V) (w : W) :
    w ∈ featureSet ω v ↔ ω (v, w) = true := Iff.rfl

/-- `featureSet ω v` equals the `W`-neighborhood of `.inl v` in `bipartiteFeatureGraph ω`. -/
theorem featureSet_eq_setOf_bipartiteFeatureGraph_adj (ω : V × W → Bool) (v : V) :
    featureSet ω v = {w : W | (bipartiteFeatureGraph ω).Adj (.inl v) (.inr w)} := rfl

@[fun_prop] theorem measurable_featureSet (v : V) :
    Measurable (fun ω : V × W → Bool ↦ featureSet ω v) :=
  measurable_set_iff.2 fun w ↦ by
    simp only [mem_featureSet]
    exact (measurable_of_countable (· = true)).comp (measurable_pi_apply (v, w))

/-- Finite feature set $W_v(\omega) \in \mathrm{Finset}\,W$ assigned to `v` when `[Fintype W]`. -/
@[expose] def featureFinset [Fintype W] (ω : V × W → Bool) (v : V) : Finset W :=
  Finset.univ.filter fun w ↦ ω (v, w) = true

theorem featureFinset_def [Fintype W] (ω : V × W → Bool) (v : V) :
    featureFinset ω v = Finset.univ.filter fun w ↦ ω (v, w) = true := rfl

@[simp, grind =] theorem mem_featureFinset [Fintype W] (ω : V × W → Bool) (v : V) (w : W) :
    w ∈ featureFinset ω v ↔ ω (v, w) = true := by simp [featureFinset]

@[simp, grind =] theorem coe_featureFinset [Fintype W] (ω : V × W → Bool) (v : V) :
    (featureFinset ω v : Set W) = featureSet ω v := by ext w; simp

/-- Cardinality of `featureFinset ω v` expressed as a sum of feature indicators. -/
theorem card_featureFinset_eq_sum [Fintype W] (ω : V × W → Bool) (v : V) :
    (featureFinset ω v).card = ∑ w : W, if ω (v, w) = true then 1 else 0 := by
  rw [featureFinset_def, Finset.card_filter]

@[fun_prop] theorem measurable_featureFinset [Fintype W] (v : V) :
    Measurable (fun ω : V × W → Bool ↦ featureFinset ω v) :=
  measurable_finset_iff_measurable_set.2 (by simp only [coe_featureFinset]; fun_prop)

@[fun_prop] theorem measurable_card_featureFinset [Fintype W] (v : V) :
    Measurable (fun ω : V × W → Bool ↦ (featureFinset ω v).card) := by
  have h : (fun ω : V × W → Bool ↦ (featureFinset ω v).card) =
      Set.ncard ∘ fun ω ↦ featureSet ω v := by
    ext ω; rw [Function.comp_apply, ← coe_featureFinset, Set.ncard_coe_finset]
  rw [h]; exact measurable_ncard.comp (measurable_featureSet v)

@[simp] theorem featureFinset_const_false [Fintype W] (v : V) :
    featureFinset (fun _ : V × W ↦ false) v = ∅ := by ext w; simp

@[simp] theorem featureFinset_const_true [Fintype W] (v : V) :
    featureFinset (fun _ : V × W ↦ true) v = Finset.univ := by ext w; simp

/-- Intersection graph of a family `S : V → Set W`: distinct `u ≠ v` are adjacent iff
`(S u ∩ S v).Nonempty`. -/
@[expose] def intersectionGraph (S : V → Set W) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (S u ∩ S v).Nonempty
  symm := ⟨by rintro u v ⟨hne, w, hwu, hwv⟩; exact ⟨hne.symm, w, hwv, hwu⟩⟩
  loopless := ⟨by rintro v ⟨hne, _⟩; exact hne rfl⟩

theorem intersectionGraph_def (S : V → Set W) :
    intersectionGraph S = ⟨fun u v ↦ u ≠ v ∧ (S u ∩ S v).Nonempty,
      ⟨by rintro u v ⟨hne, w, hwu, hwv⟩; exact ⟨hne.symm, w, hwv, hwu⟩⟩,
      ⟨by rintro v ⟨hne, _⟩; exact hne rfl⟩⟩ := rfl

@[simp, grind =] theorem intersectionGraph_adj (S : V → Set W) (u v : V) :
    (intersectionGraph S).Adj u v ↔ u ≠ v ∧ (S u ∩ S v).Nonempty := Iff.rfl

theorem mem_edgeSet_intersectionGraph_iff (S : V → Set W) (u v : V) :
    s(u, v) ∈ (intersectionGraph S).edgeSet ↔ u ≠ v ∧ (S u ∩ S v).Nonempty := by
  simp [mem_edgeSet]

/-- Random intersection graph induced by `ω : V × W → Bool` as `intersectionGraph (featureSet ω)`.
-/
@[expose] def randomIntersectionGraph (ω : V × W → Bool) : SimpleGraph V :=
  intersectionGraph (featureSet ω)

theorem randomIntersectionGraph_def (ω : V × W → Bool) :
    randomIntersectionGraph ω = intersectionGraph (featureSet ω) := rfl

@[simp, grind =] theorem randomIntersectionGraph_adj (ω : V × W → Bool) (u v : V) :
    (randomIntersectionGraph ω).Adj u v ↔
      u ≠ v ∧ ∃ w : W, ω (u, w) = true ∧ ω (v, w) = true := by
  simp [randomIntersectionGraph, intersectionGraph_adj, Set.Nonempty]

/-- Adjacency in `randomIntersectionGraph ω` via common neighbors in `bipartiteFeatureGraph ω`. -/
theorem randomIntersectionGraph_adj_iff_bipartiteFeatureGraph (ω : V × W → Bool) (u v : V) :
    (randomIntersectionGraph ω).Adj u v ↔
      u ≠ v ∧ ∃ w : W, (bipartiteFeatureGraph ω).Adj (.inl u) (.inr w) ∧
        (bipartiteFeatureGraph ω).Adj (.inl v) (.inr w) := by
  simp [randomIntersectionGraph_adj]

theorem mem_edgeSet_randomIntersectionGraph_iff (ω : V × W → Bool) (u v : V) :
    s(u, v) ∈ (randomIntersectionGraph ω).edgeSet ↔
      u ≠ v ∧ ∃ w : W, ω (u, w) = true ∧ ω (v, w) = true := by simp [mem_edgeSet]

/-- Explicit edge-set description of `PaperLib.SimpleGraph.randomIntersectionGraph`. -/
theorem edgeSet_randomIntersectionGraph_eq (ω : V × W → Bool) :
    (randomIntersectionGraph ω).edgeSet =
      {e : Sym2 V | ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧
        ∃ w : W, ω (u, w) = true ∧ ω (v, w) = true} := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mem_edgeSet_randomIntersectionGraph_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hne, hw⟩ ↦ ⟨u, v, rfl, hne, hw⟩, ?_⟩
  rintro ⟨u', v', heq, hne, w, hwu, hwv⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne, w, hwu, hwv⟩
  · exact ⟨hne.symm, w, hwv, hwu⟩

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.randomIntersectionGraph` on finite `W`.
-/
instance instDecidableRelRandomIntersectionGraphAdj [DecidableEq V] [Fintype W]
    (ω : V × W → Bool) : DecidableRel (randomIntersectionGraph ω).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ∃ w : W, ω (u, w) = true ∧ ω (v, w) = true)
    (randomIntersectionGraph_adj ω u v).symm

@[fun_prop] theorem measurable_randomIntersectionGraph [Countable W] :
    Measurable (randomIntersectionGraph : (V × W → Bool) → SimpleGraph V) := by
  refine measurable_iff_adj.2 fun u v ↦ ?_
  simp only [randomIntersectionGraph_adj]
  refine measurable_const.and (measurable_to_prop ?_)
  have hpre : (fun ω : V × W → Bool ↦ ∃ w : W, ω (u, w) = true ∧ ω (v, w) = true) ⁻¹' {True} =
      ⋃ w : W, ((fun ω ↦ ω (u, w)) ⁻¹' {true}) ∩ ((fun ω ↦ ω (v, w)) ⁻¹' {true}) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun w ↦
    ((measurableSet_singleton true).preimage (measurable_pi_apply (u, w))).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply (v, w)))

@[simp] theorem randomIntersectionGraph_const_false :
    randomIntersectionGraph (fun _ : V × W ↦ false) = ⊥ := by ext u v; simp

/-- When all bipartite indicators are `true` and `W` is nonempty, `randomIntersectionGraph` is
`⊤`. -/
theorem randomIntersectionGraph_const_true_of_nonempty [Nonempty W] :
    randomIntersectionGraph (fun _ : V × W ↦ true) = ⊤ := by
  obtain ⟨w⟩ := ‹Nonempty W›
  ext u v; simp only [randomIntersectionGraph_adj, top_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, w, trivial, trivial⟩⟩

@[simp] theorem randomIntersectionGraph_of_subsingleton [Subsingleton V] (ω : V × W → Bool) :
    randomIntersectionGraph ω = ⊥ := by ext u v; simp [Subsingleton.elim u v]

@[simp] theorem randomIntersectionGraph_of_isEmpty [IsEmpty W] (ω : V × W → Bool) :
    randomIntersectionGraph ω = ⊥ := by ext u v; simp

end CombinatorialDefs

section VertexDegree

variable {V W : Type*} [Fintype V]

/-- Classical degree of vertex `v` in a finite simple graph `G`. -/
@[expose] noncomputable def vertexDegree (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v

theorem vertexDegree_def (G : SimpleGraph V) (v : V) :
    vertexDegree G v = (G.neighborSet v).ncard := by
  classical change G.degree v = (G.neighborSet v).ncard; exact (G.ncard_neighborSet v).symm

/-- Agreement of `PaperLib.SimpleGraph.vertexDegree` with `SimpleGraph.degree` under
`[DecidableRel]`. -/
theorem vertexDegree_eq_degree (G : SimpleGraph V) (v : V) [DecidableRel G.Adj] :
    vertexDegree G v = G.degree v := by rw [vertexDegree_def, G.ncard_neighborSet v]

/-- `vertexDegree G v` expressed as a sum of `Set.indicator` over `V`. -/
theorem vertexDegree_eq_sum_indicator (G : SimpleGraph V) (v : V) :
    vertexDegree G v = ∑ u : V, ({w : V | G.Adj v w}.indicator (fun _ ↦ (1 : ℕ))) u := by
  classical
  let s : Finset V := Finset.univ.filter fun u ↦ G.Adj v u
  have hs : (s : Set V) = G.neighborSet v := by ext u; simp [s]
  rw [vertexDegree_def, ← hs, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases h : G.Adj v u <;> simp [h]

/-- `vertexDegree G v` expressed as a sum over `{u : V // u ≠ v}` with `[DecidableEq V]`. -/
theorem vertexDegree_eq_sum_ite (G : SimpleGraph V) (v : V) [DecidableEq V] [DecidableRel G.Adj] :
    vertexDegree G v = ∑ u : {u : V // u ≠ v}, if G.Adj v u.val then 1 else 0 := by
  rw [vertexDegree_eq_sum_indicator, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, G.loopless.irrefl v, ↓reduceIte, zero_add]
  have heq : ∑ u ∈ Finset.univ.erase v, (if G.Adj v u then (1 : ℕ) else 0) =
      ∑ u : {u : V // u ∈ Finset.univ.erase v}, if G.Adj v u.val then 1 else 0 :=
    (Finset.sum_coe_sort (Finset.univ.erase v) fun u ↦ if G.Adj v u then 1 else 0).symm
  rw [heq]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u ↦ by simp) _ _ fun _ ↦ rfl

/-- Every vertex degree in a finite graph is at most `Fintype.card V - 1`. -/
theorem vertexDegree_le_card_sub_one (G : SimpleGraph V) (v : V) :
    vertexDegree G v ≤ Fintype.card V - 1 := by
  classical rw [vertexDegree_eq_degree]; have hlt := G.degree_lt_card_verts v; omega

/-- A vertex in `intersectionGraph S` whose feature set is disjoint from those of all other
vertices has degree zero. -/
theorem vertexDegree_eq_zero_of_disjoint (S : V → Set W) {v : V}
    (hdisj : ∀ u ≠ v, Disjoint (S v) (S u)) : vertexDegree (intersectionGraph S) v = 0 := by
  rw [vertexDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
  ext u; simp only [mem_neighborSet, intersectionGraph_adj, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro huv hne; exact Set.not_nonempty_empty ((hdisj u huv.symm).inter_eq ▸ hne)

/-- If vertex `v` has an empty feature finset in `ω`, its degree in `randomIntersectionGraph ω`
is zero. -/
theorem vertexDegree_randomIntersectionGraph_eq_zero_of_featureFinset_eq_empty [Fintype W]
    {ω : V × W → Bool} {v : V} (hv : featureFinset ω v = ∅) :
    vertexDegree (randomIntersectionGraph ω) v = 0 := by
  refine vertexDegree_eq_zero_of_disjoint (featureSet ω) fun u _ ↦ ?_
  have hempty : featureSet ω v = ∅ := by rw [← coe_featureFinset, hv, Finset.coe_empty]
  simp [hempty]

@[simp] theorem vertexDegree_bot (v : V) : vertexDegree (⊥ : SimpleGraph V) v = 0 := by
  rw [vertexDegree_def]; simp

@[fun_prop] theorem measurable_vertexDegree (v : V) :
    Measurable (fun G : SimpleGraph V ↦ vertexDegree G v) := by
  have hcomp : (fun G : SimpleGraph V ↦ vertexDegree G v) =
      Set.ncard ∘ fun G : SimpleGraph V ↦ G.neighborSet v := by ext G; exact vertexDegree_def G v
  rw [hcomp]; exact measurable_ncard.comp (measurable_set_iff.2 fun u ↦ by
    simpa only [mem_neighborSet, id_eq] using measurable_iff_adj.1 measurable_id v u)

end VertexDegree

end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory

open MeasureTheory _root_.SimpleGraph _root_.ProbabilityTheory PaperLib.SimpleGraph
open scoped ENNReal Topology unitInterval ProbabilityTheory

/-! ### 2. Bipartite Bernoulli measure and random intersection graph law -/

section BipartiteAndGraphMeasures

/-- Homogeneous bipartite Bernoulli probability measure on `V × W → Bool` with parameter `p`. -/
@[expose] noncomputable def bipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) :
    Measure (V × W → Bool) := bernoulliHomMeasure (V × W) p

theorem bipartiteBernoulliMeasure_def (V W : Type*) (p : unitInterval) :
    bipartiteBernoulliMeasure V W p = bernoulliHomMeasure (V × W) p := rfl

instance instIsProbabilityMeasureBipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) :
    IsProbabilityMeasure (bipartiteBernoulliMeasure V W p) := by
  rw [bipartiteBernoulliMeasure_def]; infer_instance

@[simp] theorem map_eval_bipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) (e : V × W) :
    (bipartiteBernoulliMeasure V W p).map (fun ω ↦ ω e) = bernoulliMeasure true false p := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact map_eval_bernoulliProdMeasure _ e

@[simp] theorem bipartiteBernoulliMeasure_eval_true (V W : Type*) (p : unitInterval) (e : V × W) :
    bipartiteBernoulliMeasure V W p {ω | ω e = true} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_eval_true _ e

@[simp] theorem bipartiteBernoulliMeasure_real_eval_true (V W : Type*) (p : unitInterval)
    (e : V × W) : (bipartiteBernoulliMeasure V W p).real {ω | ω e = true} = (p : ℝ) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_eval_true _ e

@[simp] theorem bipartiteBernoulliMeasure_eval_false (V W : Type*) (p : unitInterval)
    (e : V × W) :
    bipartiteBernoulliMeasure V W p {ω | ω e = false} =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_eval_false _ e

@[simp] theorem bipartiteBernoulliMeasure_real_eval_false (V W : Type*) (p : unitInterval)
    (e : V × W) :
    (bipartiteBernoulliMeasure V W p).real {ω | ω e = false} = 1 - (p : ℝ) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_eval_false _ e

@[simp] theorem bipartiteBernoulliMeasure_zero (V W : Type*) :
    bipartiteBernoulliMeasure V W 0 = Measure.dirac (fun _ ↦ false) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_zero]

@[simp] theorem bipartiteBernoulliMeasure_one (V W : Type*) :
    bipartiteBernoulliMeasure V W 1 = Measure.dirac (fun _ ↦ true) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_one]

/-- All bipartite coordinate evaluations are mutually independent under
`bipartiteBernoulliMeasure V W p`. -/
theorem iIndepFun_eval_bipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) :
    iIndepFun (fun e (ω : V × W → Bool) ↦ ω e) (bipartiteBernoulliMeasure V W p) := by
  rw [bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def]
  exact iIndepFun_eval_bernoulliProdMeasure _

/-- Pushing `bipartiteBernoulliMeasure V W p` forward to the `v`-row recovers
`bernoulliHomMeasure W p`. -/
theorem map_row_bipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) (v : V) :
    (bipartiteBernoulliMeasure V W p).map (fun ω w ↦ ω (v, w)) = bernoulliHomMeasure W p := by
  let S : Set (V × W) := Set.range (Prod.mk v)
  let e : S ≃ W :=
    { toFun := fun x ↦ x.val.2, invFun := fun w ↦ ⟨(v, w), Set.mem_range_self w⟩,
      left_inv := fun ⟨_, ⟨w, hw⟩⟩ ↦ by subst hw; rfl, right_inv := fun _ ↦ rfl }
  have he : (fun ω : V × W → Bool ↦ fun w : W ↦ ω (v, w)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e) ∘ S.domRestrict := by
    ext ω w; rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; rfl
  rw [he, ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).measurable
    (Measurable.of_eval fun x : S ↦ measurable_pi_apply (x : V × W)),
    bipartiteBernoulliMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ : W ↦ p) e

/-- Pushing `bipartiteBernoulliMeasure V W p` forward along `featureSet · v` yields Mathlib's
`setBer(Set.univ, p)`. -/
theorem map_featureSet_bipartiteBernoulliMeasure (V W : Type*) (p : unitInterval) (v : V) :
    (bipartiteBernoulliMeasure V W p).map (fun ω ↦ featureSet ω v) = setBer(Set.univ, p) := by
  have hm₁ : Measurable (fun η : W → Bool ↦ {w : W | η w = true}) :=
    measurable_set_iff.2 fun w ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply w)
  have hm₂ : Measurable (fun ω : V × W → Bool ↦ fun w ↦ ω (v, w)) :=
    Measurable.of_eval fun w ↦ measurable_pi_apply (v, w)
  rw [show (fun ω : V × W → Bool ↦ featureSet ω v) =
      (fun η : W → Bool ↦ {w | η w = true}) ∘ fun ω w ↦ ω (v, w) from rfl,
    ← Measure.map_map hm₁ hm₂, map_row_bipartiteBernoulliMeasure,
    map_trueSet_bernoulliHomMeasure_eq_setBernoulli]

/-- Under `bipartiteBernoulliMeasure V W p`, `|(featureFinset ω v)|` follows Mathlib's binomial
law `Bin(Fintype.card W, p)`. -/
theorem hasLaw_card_featureFinset {V W : Type*} [Fintype W] (p : unitInterval) (v : V) :
    HasLaw (fun ω : V × W → Bool ↦ (featureFinset ω v).card) Bin(Fintype.card W, p)
      (bipartiteBernoulliMeasure V W p) := by
  let ind : Bool → ℕ := fun b ↦ if b = true then 1 else 0
  let X : W → (V × W → Bool) → ℕ := fun w ω ↦ ind (ω (v, w))
  have hind : iIndepFun X (bipartiteBernoulliMeasure V W p) :=
    ((iIndepFun_eval_bipartiteBernoulliMeasure V W p).precomp
      (Prod.mk_right_injective v)).comp (fun _ ↦ ind) fun _ ↦ measurable_of_countable _
  have hX : ∀ w : W, HasLaw (X w) Ber((1 : ℕ), 0, p) (bipartiteBernoulliMeasure V W p) := fun w ↦ by
    refine ⟨((measurable_of_countable ind).comp (measurable_pi_apply (v, w))).aemeasurable, ?_⟩
    change (bipartiteBernoulliMeasure V W p).map (ind ∘ fun ω ↦ ω (v, w)) = Ber((1 : ℕ), 0, p)
    rw [← Measure.map_map (measurable_of_countable ind) (measurable_pi_apply (v, w)),
      map_eval_bipartiteBernoulliMeasure, map_bernoulliMeasure]
    simp [ind]
  exact (TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hX).congr
    (ae_of_all _ fun ω ↦ card_featureFinset_eq_sum ω v)

/-- Exact real probability that vertex `v` draws feature subset `S : Finset W` under
`bipartiteBernoulliMeasure V W p`. -/
theorem bipartiteBernoulliMeasure_real_featureFinset_eq {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (S : Finset W) :
    (bipartiteBernoulliMeasure V W p).real {ω | featureFinset ω v = S} =
      (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Fintype.card W - S.card) := by
  have hpre : {ω : V × W → Bool | featureFinset ω v = S} =
      (fun ω ↦ featureSet ω v) ⁻¹' {(S : Set W)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      ← Finset.coe_inj, coe_featureFinset]
  rw [hpre, ← map_measureReal_apply (measurable_featureSet v) (measurableSet_singleton _),
    map_featureSet_bipartiteBernoulliMeasure,
    setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ,
    Set.ncard_sdiff (Set.subset_univ (S : Set W)), Set.ncard_univ, Nat.card_eq_fintype_card,
    Set.ncard_coe_finset]

/-- Exact `ℝ≥0∞`-valued probability that vertex `v` draws feature subset `S : Finset W`. -/
theorem bipartiteBernoulliMeasure_featureFinset_eq {V W : Type*} [Fintype W]
    (p : unitInterval) (v : V) (S : Finset W) :
    bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} =
      ENNReal.ofReal ((p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Fintype.card W - S.card)) := by
  rw [← ofReal_measureReal (h := measure_ne_top _ _),
    bipartiteBernoulliMeasure_real_featureFinset_eq]

/-- Positivity of `bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S}` whenever realized
and omitted coordinates have positive probability. -/
theorem bipartiteBernoulliMeasure_featureFinset_ne_zero {V W : Type*} [Fintype W]
    {p : unitInterval} (v : V) (S : Finset W)
    (hp0 : S.Nonempty → (p : ℝ) ≠ 0) (hp1 : S ≠ Finset.univ → (p : ℝ) ≠ 1) :
    bipartiteBernoulliMeasure V W p {ω | featureFinset ω v = S} ≠ 0 := by
  rw [← measureReal_ne_zero_iff (measure_ne_top _ _),
    bipartiteBernoulliMeasure_real_featureFinset_eq]
  refine mul_ne_zero ?_ ?_
  · rcases S.eq_empty_or_nonempty with rfl | hS; · simp
    exact pow_ne_zero _ (hp0 hS)
  · by_cases hS : S = Finset.univ; · simp [hS]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hp1 hS).symm)

/-- Law of the random intersection graph $G(V, W, p)$ on `SimpleGraph V`. -/
@[expose] noncomputable def randomIntersectionGraphMeasure (V W : Type*) (p : unitInterval) :
    Measure (SimpleGraph V) := (bipartiteBernoulliMeasure V W p).map randomIntersectionGraph

theorem randomIntersectionGraphMeasure_def (V W : Type*) (p : unitInterval) :
    randomIntersectionGraphMeasure V W p =
      (bipartiteBernoulliMeasure V W p).map randomIntersectionGraph := rfl

theorem randomIntersectionGraphMeasure_apply {V W : Type*} [Countable W] (p : unitInterval)
    {s : Set (SimpleGraph V)} (hs : MeasurableSet s) :
    randomIntersectionGraphMeasure V W p s =
      bipartiteBernoulliMeasure V W p (randomIntersectionGraph ⁻¹' s) := by
  rw [randomIntersectionGraphMeasure_def, Measure.map_apply measurable_randomIntersectionGraph hs]

theorem randomIntersectionGraphMeasure_real_apply {V W : Type*} [Countable W] (p : unitInterval)
    {s : Set (SimpleGraph V)} (hs : MeasurableSet s) :
    (randomIntersectionGraphMeasure V W p).real s =
      (bipartiteBernoulliMeasure V W p).real (randomIntersectionGraph ⁻¹' s) := by
  simp only [measureReal_def, randomIntersectionGraphMeasure_apply p hs]

instance instIsProbabilityMeasureRandomIntersectionGraphMeasure (V W : Type*) [Countable W]
    (p : unitInterval) : IsProbabilityMeasure (randomIntersectionGraphMeasure V W p) :=
  ⟨by rw [randomIntersectionGraphMeasure_apply p MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩

@[simp] theorem randomIntersectionGraphMeasure_zero (V W : Type*) [Countable W] :
    randomIntersectionGraphMeasure V W 0 = Measure.dirac ⊥ := by
  rw [randomIntersectionGraphMeasure_def, bipartiteBernoulliMeasure_zero,
    Measure.map_dirac' measurable_randomIntersectionGraph, randomIntersectionGraph_const_false]

/-- At `p = 1`, for countable nonempty `W`, `randomIntersectionGraphMeasure V W 1 = dirac ⊤`. -/
theorem randomIntersectionGraphMeasure_one_of_nonempty (V W : Type*) [Countable W] [Nonempty W] :
    randomIntersectionGraphMeasure V W 1 = Measure.dirac ⊤ := by
  rw [randomIntersectionGraphMeasure_def, bipartiteBernoulliMeasure_one,
    Measure.map_dirac' measurable_randomIntersectionGraph,
    randomIntersectionGraph_const_true_of_nonempty]

@[simp] theorem randomIntersectionGraphMeasure_of_subsingleton (V W : Type*) [Subsingleton V]
    (p : unitInterval) : randomIntersectionGraphMeasure V W p = Measure.dirac ⊥ := by
  have hc : (randomIntersectionGraph : (V × W → Bool) → SimpleGraph V) = fun _ ↦ ⊥ :=
    funext randomIntersectionGraph_of_subsingleton
  rw [randomIntersectionGraphMeasure_def, hc, Measure.map_const, measure_univ, one_smul]

@[simp] theorem randomIntersectionGraphMeasure_of_isEmpty (V W : Type*) [IsEmpty W]
    (p : unitInterval) : randomIntersectionGraphMeasure V W p = Measure.dirac ⊥ := by
  have hc : (randomIntersectionGraph : (V × W → Bool) → SimpleGraph V) = fun _ ↦ ⊥ :=
    funext randomIntersectionGraph_of_isEmpty
  rw [randomIntersectionGraphMeasure_def, hc, Measure.map_const, measure_univ, one_smul]

end BipartiteAndGraphMeasures

/-! ### 3. Inclusion–exclusion probabilities: calculus, Taylor remainder, and asymptotics -/

section InclusionExclusionProb

/-- Inclusion–exclusion edge-occurrence probability `1 - (1 - x) ^ m`. -/
@[expose] def inclusionExclusionProb (m : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) ^ m

theorem inclusionExclusionProb_def (m : ℕ) (x : ℝ) :
    inclusionExclusionProb m x = 1 - (1 - x) ^ m := rfl

@[simp, grind =] theorem inclusionExclusionProb_zero_left (x : ℝ) :
    inclusionExclusionProb 0 x = 0 := by simp [inclusionExclusionProb_def]

@[simp, grind =] theorem inclusionExclusionProb_zero_right (m : ℕ) :
    inclusionExclusionProb m 0 = 0 := by simp [inclusionExclusionProb_def]

@[simp, grind =] theorem inclusionExclusionProb_one_left (x : ℝ) :
    inclusionExclusionProb 1 x = x := by simp [inclusionExclusionProb_def]

@[simp, grind =] theorem inclusionExclusionProb_succ_one_right (m : ℕ) :
    inclusionExclusionProb (m + 1) 1 = 1 := by simp [inclusionExclusionProb_def]

/-- At `x = 1`, `inclusionExclusionProb m 1 = 1` whenever `m ≠ 0`. -/
theorem inclusionExclusionProb_one_right {m : ℕ} (hm : m ≠ 0) :
    inclusionExclusionProb m 1 = 1 := by simp [inclusionExclusionProb_def, hm]

/-- `inclusionExclusionProb m x` is nonnegative for `x ∈ [0, 1]`. -/
theorem inclusionExclusionProb_nonneg {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ inclusionExclusionProb m x := by
  rw [inclusionExclusionProb_def]
  linarith [pow_le_one₀ (n := m) (sub_nonneg.mpr hx1) (by linarith : 1 - x ≤ 1)]

/-- `inclusionExclusionProb m x ≤ 1` whenever `x ≤ 1`. -/
theorem inclusionExclusionProb_le_one {m : ℕ} {x : ℝ} (hx1 : x ≤ 1) :
    inclusionExclusionProb m x ≤ 1 := by
  rw [inclusionExclusionProb_def]; linarith [pow_nonneg (sub_nonneg.mpr hx1) m]

/-- `inclusionExclusionProb m x ∈ [0, 1]` whenever `x ∈ [0, 1]`. -/
theorem inclusionExclusionProb_mem_Icc {m : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    inclusionExclusionProb m x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨inclusionExclusionProb_nonneg hx.1 hx.2, inclusionExclusionProb_le_one hx.2⟩

/-- `inclusionExclusionProb m` is monotone on `[0, 1]`. -/
theorem monotoneOn_inclusionExclusionProb (m : ℕ) :
    MonotoneOn (inclusionExclusionProb m) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy; simp only [inclusionExclusionProb_def]
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith : 1 - y ≤ 1 - x) m]

/-- `inclusionExclusionProb m x` is monotone in `m` for `x ∈ [0, 1]`. -/
theorem inclusionExclusionProb_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : inclusionExclusionProb m₁ x ≤ inclusionExclusionProb m₂ x := by
  simp only [inclusionExclusionProb_def]
  linarith [pow_le_pow_of_le_one (sub_nonneg.mpr hx1) (by linarith : 1 - x ≤ 1) hm]

/-- First-order union bound `inclusionExclusionProb m x ≤ m * x` for `x ∈ [0, 1]`. -/
theorem inclusionExclusionProb_le_mul (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    inclusionExclusionProb m x ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [inclusionExclusionProb_def] at ih ⊢
    have hpow : (1 - x) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)
    have hstep : 1 - (1 - x) ^ (m + 1) = (1 - (1 - x) ^ m) + (1 - x) ^ m * x := by ring
    have hmul : (1 - x) ^ m * x ≤ x := by nlinarith
    push_cast; linarith

/-- Second-order Bonferroni lower bound `m * x - m * (m - 1) / 2 * x ^ 2 ≤
inclusionExclusionProb m x` for `x ∈ [0, 1]`. -/
theorem sub_le_inclusionExclusionProb (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (m : ℝ) * x - (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 ≤ inclusionExclusionProb m x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := inclusionExclusionProb_le_mul m hx0 hx1
    rw [inclusionExclusionProb_def] at ih h1 ⊢
    have hstep : 1 - (1 - x) ^ (m + 1) = (1 - (1 - x) ^ m) + (1 - x) ^ m * x := by ring
    have hquad : ((1 : ℝ) - m * x) * x ≤ (1 - x) ^ m * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx0
    push_cast; nlinarith

/-- **Sharp second-order Lagrange Taylor identity** for `inclusionExclusionProb`: for `2 ≤ m`
and `0 < x`, there exists `c ∈ Set.Ioo 0 x` such that
`inclusionExclusionProb m x = m * x - (m * (m - 1) / 2) * (1 - c)^(m - 2) * x^2`. -/
theorem exists_inclusionExclusionProb_eq_taylor_lagrange {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    ∃ c ∈ Set.Ioo 0 x, inclusionExclusionProb m x =
      (m : ℝ) * x - ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - c) ^ (m - 2) * x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - (1 - t) ^ m
  have hf_smooth : ContDiff ℝ (1 + 1 : ℕ) f :=
    contDiff_const.sub ((contDiff_const.sub contDiff_id).pow m)
  obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx.ne hf_smooth.contDiffOn
  have hc_ioo : c ∈ Set.Ioo 0 x := by simpa [Set.uIoo_of_le hx.le] using hc
  have hderiv1 : ∀ t : ℝ, HasDerivAt f ((m : ℝ) * (1 - t) ^ (m - 1)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ m) ((m : ℝ) * (1 - t) ^ (m - 1) * (-1)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_pow m
    simpa [f] using (hasDerivAt_const t (1 : ℝ)).fun_sub h1
  have hderiv2 : ∀ t : ℝ, HasDerivAt (deriv f) (-(m : ℝ) * ((m : ℝ) - 1) * (1 - t) ^ (m - 2)) t :=
    fun t ↦ by
      rw [show deriv f = fun s : ℝ ↦ (m : ℝ) * (1 - s) ^ (m - 1) from funext fun s ↦
        (hderiv1 s).deriv]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ m)]
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m - 1))
          (((m - 1 : ℕ) : ℝ) * (1 - t) ^ ((m - 1) - 1) * (-1)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_pow (m - 1)
      convert h1.const_mul (m : ℝ) using 1; rw [show (m - 1 : ℕ) - 1 = m - 2 from by omega, hcast]
      ring
  have hpoly : taylorWithinEval f 1 (Set.uIcc 0 x) 0 x = (m : ℝ) * x := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have hit1 : iteratedDerivWithin 1 f (Set.uIcc 0 x) 0 = (m : ℝ) := by
      rw [iteratedDerivWithin_one,
        (hderiv1 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc hx.ne) 0 Set.left_mem_uIcc)]
      simp
    rw [show f 0 = 0 from by simp [f], hit1]; norm_num [mul_comm]
  have hit2 : iteratedDeriv (1 + 1) f c = -(m : ℝ) * ((m : ℝ) - 1) * (1 - c) ^ (m - 2) := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one, (hderiv2 c).deriv]
  rw [hpoly, hit2] at hrem; refine ⟨c, hc_ioo, ?_⟩; rw [inclusionExclusionProb_def]
  change f x = _; rw [show f x = (f x - (m : ℝ) * x) + (m : ℝ) * x from by ring, hrem]
  norm_num [Nat.factorial]; ring

/-- Asymptotic equivalence `inclusionExclusionProb (m n) (x n) / (m n * x n) → 1` whenever
`1 ≤ m n`, `0 < x n`, and `m n * x n → 0`. -/
theorem tendsto_inclusionExclusionProb_div_mul_one {α : Type*} {l : Filter α}
    {m : α → ℕ} {x : α → ℝ} (hm : ∀ᶠ n in l, 1 ≤ m n) (hx_pos : ∀ᶠ n in l, 0 < x n)
    (hmx : Filter.Tendsto (fun n ↦ (m n : ℝ) * x n) l (𝓝 0)) :
    Filter.Tendsto (fun n ↦ inclusionExclusionProb (m n) (x n) / ((m n : ℝ) * x n)) l (𝓝 1) := by
  have hx_le_one : ∀ᶠ n in l, x n ≤ 1 := by
    filter_upwards [hm, hx_pos, hmx.eventually (Iic_mem_nhds zero_lt_one)] with n hmn hxn hle
    exact (le_mul_of_one_le_left hxn.le (by exact_mod_cast hmn : (1 : ℝ) ≤ m n)).trans
      (by simpa using hle)
  have hlower_lim : Filter.Tendsto (fun n ↦ 1 - (1 / 2 : ℝ) * ((m n : ℝ) * x n)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hmx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hm, hx_pos, hx_le_one] with n hmn hxn_pos hxn_le
    have hm_pos : (0 : ℝ) < m n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hmn
    have hbonf := sub_le_inclusionExclusionProb (m n) hxn_pos.le hxn_le
    have hstep : 1 - (1 / 2 : ℝ) * ((m n : ℝ) * x n) ≤ 1 - ((m n : ℝ) - 1) / 2 * x n := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (m n : ℝ) - 1 ≤ m n) hxn_pos.le]
    refine hstep.trans ((le_div_iff₀ (mul_pos hm_pos hxn_pos)).2 ?_)
    calc (1 - ((m n : ℝ) - 1) / 2 * x n) * ((m n : ℝ) * x n)
          = (m n : ℝ) * x n - (m n : ℝ) * ((m n : ℝ) - 1) / 2 * x n ^ 2 := by ring
      _ ≤ inclusionExclusionProb (m n) (x n) := hbonf
  · filter_upwards [hm, hx_pos, hx_le_one] with n hmn hxn_pos hxn_le
    have hm_pos : (0 : ℝ) < m n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hmn
    exact (div_le_one (mul_pos hm_pos hxn_pos)).2
      (inclusionExclusionProb_le_mul (m n) hxn_pos.le hxn_le)

end InclusionExclusionProb

/-! ### 4. Disjoint-block independence and marginal edge probability -/

section MarginalEdgeProbability

/-- Mutual independence of random variables measurable with respect to pairwise disjoint blocks
`TauCeti.Probability.blockSigma Z (B i)` of a mutually independent family `Z`. -/
theorem iIndepFun_of_measurable_blockSigma {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ k, Ω → β k} (hZ : iIndepFun Z μ) (hZ_meas : ∀ k, Measurable (Z k))
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {B : ι → Set κ} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {f : ∀ i, Ω → γ i} (hf : ∀ i, Measurable[TauCeti.Probability.blockSigma Z (B i)] (f i)) :
    iIndepFun f μ := by
  classical
  have hprob : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hs
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ hB (fun heq ↦ ha (heq ▸ hi))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj
    have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (B a)] (f a ⁻¹' sets a) :=
      hf a (hs a (Finset.mem_insert_self a s))
    have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, f i ⁻¹' sets i) := MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
      TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
        (hf i (hs i (Finset.mem_insert_of_mem hi)))
    rw [(Indep_iff _ _ _).1 hind _ _ ha_meas hs_meas,
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]

/-- Mutual independence of events measurable with respect to pairwise disjoint blocks
`TauCeti.Probability.blockSigma Z (B i)`. -/
theorem iIndepSet_of_measurableSet_blockSigma {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ k, Ω → β k} (hZ : iIndepFun Z μ) (hZ_meas : ∀ k, Measurable (Z k))
    {B : ι → Set κ} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j)) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet[TauCeti.Probability.blockSigma Z (B i)] (A i)) : iIndepSet A μ := by
  classical
  let f : ι → Ω → Bool := fun i ω ↦ decide (ω ∈ A i)
  have hf_ind : iIndepFun f μ := iIndepFun_of_measurable_blockSigma hZ hZ_meas hB fun i ↦
    measurable_to_bool (by convert hA i using 1; ext ω; simp [f])
  rw [iIndepSet_iff_meas_biInter fun i ↦
    TauCeti.Probability.blockSigma_le (B i) (fun k _ ↦ hZ_meas k) _ (hA i)]
  intro s; simp_rw [show ∀ i, A i = f i ⁻¹' {true} from fun i ↦ by ext ω; simp [f]]
  exact hf_ind.measure_inter_preimage_eq_mul s fun _ _ ↦ measurableSet_singleton true

/-- Marginal edge probability under `bipartiteBernoulliMeasure V W p` for finite `W` and
`u ≠ v`: `μ.real {ω | (randomIntersectionGraph ω).Adj u v} = 1 - (1 - p^2)^|W|`. -/
theorem bipartiteBernoulliMeasure_real_adj {V W : Type*} [Fintype W] (p : unitInterval)
    {u v : V} (huv : u ≠ v) :
    (bipartiteBernoulliMeasure V W p).real {ω | (randomIntersectionGraph ω).Adj u v} =
      inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2) := by
  let A : W → Set (V × W → Bool) := fun w ↦ {ω | ω (u, w) = true ∧ ω (v, w) = true}
  have hunion : {ω : V × W → Bool | (randomIntersectionGraph ω).Adj u v} = ⋃ w : W, A w := by
    ext ω; simp only [Set.mem_ofPred_eq, randomIntersectionGraph_adj, Set.mem_iUnion, A]
    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨huv, hw⟩⟩
  let B : W → Set (V × W) := fun w ↦ {(u, w), (v, w)}
  have hB : Pairwise fun w₁ w₂ ↦ Disjoint (B w₁) (B w₂) := fun w₁ w₂ hw ↦
    Set.disjoint_left.2 fun e he₁ he₂ ↦ by
      rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;> exact hw (congrArg Prod.snd h)
  have hA_indep : iIndepSet A (bipartiteBernoulliMeasure V W p) := by
    refine iIndepSet_of_measurableSet_blockSigma (iIndepFun_eval_bipartiteBernoulliMeasure V W p)
      (fun e ↦ measurable_pi_apply e) hB fun w ↦ ?_
    let Z : V × W → (V × W → Bool) → Bool := fun e ω ↦ ω e
    have h₁ : Measurable[TauCeti.Probability.blockSigma Z (B w)] fun ω ↦ ω (u, w) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_insert (u, w) {(v, w)})
    have h₂ : Measurable[TauCeti.Probability.blockSigma Z (B w)] fun ω ↦ ω (v, w) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (Set.mem_insert_of_mem (u, w) (Set.mem_singleton (v, w)))
    exact (h₁ (measurableSet_singleton true)).inter (h₂ (measurableSet_singleton true))
  have hA_meas : ∀ w : W, MeasurableSet (A w) := fun w ↦
    ((measurableSet_singleton true).preimage (measurable_pi_apply (u, w))).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply (v, w)))
  have hA_real : ∀ w : W, (bipartiteBernoulliMeasure V W p).real (A w) = (p : ℝ) ^ 2 := fun w ↦ by
    have hind := (iIndepFun_eval_bipartiteBernoulliMeasure V W p).indepFun
      (fun h : (u, w) = (v, w) ↦ huv (congrArg Prod.fst h))
    have hinter : A w = ((fun ω ↦ ω (u, w)) ⁻¹' {true}) ∩ ((fun ω ↦ ω (v, w)) ⁻¹' {true}) := rfl
    rw [measureReal_def, hinter, hind.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton true) (measurableSet_singleton true), ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
    change (bipartiteBernoulliMeasure V W p).real {ω | ω (u, w) = true} *
        (bipartiteBernoulliMeasure V W p).real {ω | ω (v, w) = true} = (p : ℝ) ^ 2
    rw [bipartiteBernoulliMeasure_real_eval_true, bipartiteBernoulliMeasure_real_eval_true, sq]
  rw [hunion, hA_indep.measureReal_iUnion_eq_one_sub_prod hA_meas]
  simp only [hA_real, Finset.prod_const, Finset.card_univ, inclusionExclusionProb_def]

/-- Marginal edge probability under `randomIntersectionGraphMeasure V W p` for finite `W` and
`u ≠ v`: `μ.real {G | G.Adj u v} = 1 - (1 - p^2)^|W|`. -/
theorem randomIntersectionGraphMeasure_real_adj {V W : Type*} [Fintype W] (p : unitInterval)
    {u v : V} (huv : u ≠ v) :
    (randomIntersectionGraphMeasure V W p).real {G : SimpleGraph V | G.Adj u v} =
      inclusionExclusionProb (Fintype.card W) ((p : ℝ) ^ 2) := by
  have hadj_meas : MeasurableSet {G : SimpleGraph V | G.Adj u v} :=
    measurableSet_setOfPred.2 (measurable_iff_adj.1 measurable_id u v)
  rw [randomIntersectionGraphMeasure_real_apply p hadj_meas]
  exact bipartiteBernoulliMeasure_real_adj p huv

end MarginalEdgeProbability

end PaperLib.ProbabilityTheory
