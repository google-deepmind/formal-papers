module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Concentration.PenroseChernoff
import Mathlib.Probability.Independence.InfinitePi

/-!
# Edge-Indicator Independence, Subgraph Binomial Laws, and Bernstein Concentration

This module develops edge-level probabilistic and concentration infrastructure for the binomial
random graph `G(V, p)` on `SimpleGraph V` under standard Lean axioms:

1. **Graph edge indicators**: `SimpleGraph.graphEdgeIndicator` (`1` on `G.edgeSet`, `0` off
   `G.edgeSet`), with `@[simp]` evaluation (`SimpleGraph.graphEdgeIndicator_apply`), support
   equivalences (`SimpleGraph.graphEdgeIndicator_eq_one_iff`,
   `SimpleGraph.graphEdgeIndicator_eq_zero_iff`), `[0, 1]` bounds
   (`SimpleGraph.graphEdgeIndicator_nonneg`, `SimpleGraph.graphEdgeIndicator_le_one`), and
   measurability (`SimpleGraph.measurable_graphEdgeIndicator`).
2. **Edge-indicator independence, Bernoulli laws, and moments**: mutual independence of
   `(graphEdgeIndicator e.1)` over non-diagonal unordered pairs `e : {e : Sym2 V // ¬ e.IsDiag}`
   under `G(V, p)` (`SimpleGraph.iIndepFun_graphEdgeIndicator_binomialRandom`), marginal
   `Ber((1 : ℝ), 0, p)` laws (`SimpleGraph.hasLaw_graphEdgeIndicator_binomialRandom`), and exact
   first, second, and centered second moments
   (`SimpleGraph.integral_graphEdgeIndicator_binomialRandom`,
   `SimpleGraph.integral_sq_graphEdgeIndicator_binomialRandom`,
   `SimpleGraph.integral_centered_graphEdgeIndicator_sq_binomialRandom`).
3. **Subgraph, total, and bipartite-cut binomial edge-count laws**: `Bin(S.card, p)` laws for
   arbitrary non-diagonal edge subsets (`SimpleGraph.hasLaw_sum_graphEdgeIndicator_binomialRandom`,
   `SimpleGraph.hasLaw_card_edgeFinset_filter_binomialRandom`), the total edge-count law
   `Bin((Fintype.card V).choose 2, p)` (`SimpleGraph.hasLaw_card_edgeFinset_binomialRandom`), and
   the bipartite cut-edge law `Bin(A.card * (Fintype.card V - A.card), p)`
   (`SimpleGraph.hasLaw_card_crossingEdges_binomialRandom`).
4. **Bernstein, Penrose, and multiplicative Chernoff concentration under `G(V, p)`**: weighted
   nonnegative edge-sum upper-tail Bernstein bound
   (`SimpleGraph.binomialRandom_real_sum_weight_ge_le_exp_bernstein`, handling both positive and
   degenerate zero variance), Penrose upper-tail bound for filtered edge counts
   (`SimpleGraph.binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp`), and two-sided
   multiplicative Chernoff bound for total edge counts
   (`SimpleGraph.binomialRandom_real_card_edgeFinset_sub_ge_le`).
5. **Measure-preserving embedding restriction and zero-edge padding**: `MeasurePreserving`
   pullback along vertex embeddings `f : V ↪ W`
   (`SimpleGraph.measurePreserving_comap_embedding_binomialRandom`), zero-edge graph padding
   `SimpleGraph.padGraph` from `Fin n` to `Fin N` with adjacency, `comap (Fin.castLE _)`,
   and edge-finset cardinality lemmas (`SimpleGraph.padGraph_adj`,
   `SimpleGraph.padGraph_eq_map_castLE`, `SimpleGraph.padGraph_le_of_comap_castLE`,
   `SimpleGraph.edgeFinset_padGraph`, `SimpleGraph.card_edgeFinset_padGraph`), and a concrete
   non-vacuity witness on `Fin 3` at `p = 1 / 2`
   (`SimpleGraph.binomialRandom_fin_three_half_edge_witness`).

## Main declarations

- `SimpleGraph.graphEdgeIndicator`, `SimpleGraph.graphEdgeIndicator_def`,
  `SimpleGraph.graphEdgeIndicator_apply`, `SimpleGraph.graphEdgeIndicator_eq_one_iff`,
  `SimpleGraph.graphEdgeIndicator_eq_zero_iff`, `SimpleGraph.graphEdgeIndicator_nonneg`,
  `SimpleGraph.graphEdgeIndicator_le_one`, `SimpleGraph.measurable_graphEdgeIndicator`.
- `SimpleGraph.iIndepFun_graphEdgeIndicator_binomialRandom`,
  `SimpleGraph.hasLaw_graphEdgeIndicator_binomialRandom`,
  `SimpleGraph.integral_graphEdgeIndicator_binomialRandom`,
  `SimpleGraph.integral_sq_graphEdgeIndicator_binomialRandom`,
  `SimpleGraph.integral_centered_graphEdgeIndicator_sq_binomialRandom`.
- `SimpleGraph.hasLaw_sum_graphEdgeIndicator_binomialRandom`,
  `SimpleGraph.hasLaw_card_edgeFinset_filter_binomialRandom`,
  `SimpleGraph.hasLaw_card_edgeFinset_binomialRandom`,
  `SimpleGraph.hasLaw_card_crossingEdges_binomialRandom`.
- `SimpleGraph.binomialRandom_real_sum_weight_ge_le_exp_bernstein`,
  `SimpleGraph.binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp`,
  `SimpleGraph.binomialRandom_real_card_edgeFinset_sub_ge_le`.
- `SimpleGraph.measurePreserving_comap_embedding_binomialRandom`,
  `SimpleGraph.padGraph`, `SimpleGraph.padGraph_adj`,
  `SimpleGraph.padGraph_eq_map_castLE`, `SimpleGraph.padGraph_le_of_comap_castLE`,
  `SimpleGraph.edgeFinset_padGraph`, `SimpleGraph.card_edgeFinset_padGraph`,
  `SimpleGraph.binomialRandom_fin_three_half_edge_witness`.

## References

* Hoang Ta, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*,
  arXiv:2609.33704 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory unitInterval

/-! ### 1. Graph edge indicators and product-measure independence -/

section EdgeIndicator

/-- Real-valued `{0, 1}`-indicator of whether an unordered vertex pair `e : Sym2 V` is an edge
of `G : SimpleGraph V`. -/
noncomputable def graphEdgeIndicator {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : ℝ := by
  classical exact if e ∈ G.edgeSet then 1 else 0

/-- Definitional unfolding of `SimpleGraph.graphEdgeIndicator`. -/
theorem graphEdgeIndicator_def {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    graphEdgeIndicator e G = by classical exact if e ∈ G.edgeSet then 1 else 0 := rfl

/-- Pointwise evaluation of `SimpleGraph.graphEdgeIndicator`. -/
@[simp]
theorem graphEdgeIndicator_apply {V : Type*} (e : Sym2 V) (G : SimpleGraph V)
    [Decidable (e ∈ G.edgeSet)] :
    graphEdgeIndicator e G = if e ∈ G.edgeSet then 1 else 0 := by
  classical
  split_ifs <;> simp_all [graphEdgeIndicator_def]

/-- `SimpleGraph.graphEdgeIndicator e G = 1` holds if and only if `e ∈ G.edgeSet`. -/
theorem graphEdgeIndicator_eq_one_iff {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    graphEdgeIndicator e G = 1 ↔ e ∈ G.edgeSet := by
  classical
  rw [graphEdgeIndicator_apply]
  split_ifs with he
  · simp [he]
  · simp [he]

/-- `SimpleGraph.graphEdgeIndicator e G = 0` holds if and only if `e ∉ G.edgeSet`. -/
theorem graphEdgeIndicator_eq_zero_iff {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    graphEdgeIndicator e G = 0 ↔ e ∉ G.edgeSet := by
  classical
  rw [graphEdgeIndicator_apply]
  split_ifs with he
  · simp [he]
  · simp [he]

/-- `SimpleGraph.graphEdgeIndicator` takes nonnegative values. -/
theorem graphEdgeIndicator_nonneg {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    0 ≤ graphEdgeIndicator e G := by
  classical
  rw [graphEdgeIndicator_apply]
  split_ifs <;> norm_num

/-- `SimpleGraph.graphEdgeIndicator` is bounded above by `1`. -/
theorem graphEdgeIndicator_le_one {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    graphEdgeIndicator e G ≤ 1 := by
  classical
  rw [graphEdgeIndicator_apply]
  split_ifs <;> norm_num

/-- `SimpleGraph.graphEdgeIndicator e` is measurable on `SimpleGraph V` for any vertex type `V`. -/
@[fun_prop]
theorem measurable_graphEdgeIndicator {V : Type*} (e : Sym2 V) :
    Measurable (graphEdgeIndicator e) := by
  classical
  have hm : MeasurableSet {G : SimpleGraph V | e ∈ G.edgeSet} :=
    measurableSet_setOfPred.mpr ((measurable_set_iff.mp measurable_edgeSet) e)
  have hfn : graphEdgeIndicator e =
      fun G : SimpleGraph V ↦ if e ∈ G.edgeSet then (1 : ℝ) else 0 := by
    ext G
    exact graphEdgeIndicator_apply e G
  rw [hfn]
  exact Measurable.ite hm measurable_const measurable_const

private noncomputable def propGraphFromPred {V : Type*} (q : Sym2 V → Prop) : SimpleGraph V :=
  fromEdgeSet {e | q e}

private lemma measurable_propGraphFromPred {V : Type*} :
    Measurable (propGraphFromPred (V := V)) :=
  measurable_fromEdgeSet.comp (measurable_set_iff.mpr fun e ↦ measurable_pi_apply e)

private lemma binomialRandom_eq_map_infinitePi {V : Type*} [Countable V] (p : unitInterval) :
    G(V, p) =
      (Measure.infinitePi fun e : Sym2 V ↦ Ber(e ∈ (Sym2.diagSetᶜ : Set (Sym2 V)), False, p)).map
        propGraphFromPred := by
  rw [binomialRandom_eq_map, setBernoulli_eq_map,
    Measure.map_map measurable_fromEdgeSet (measurable_set_iff.mpr fun e ↦ measurable_pi_apply e)]
  rfl

private lemma graphEdgeIndicator_propGraphFromPred {V : Type*}
    {e : Sym2 V} (he : ¬ e.IsDiag) (q : Sym2 V → Prop) :
    graphEdgeIndicator e (propGraphFromPred q) = by classical exact if q e then 1 else 0 := by
  classical
  rw [graphEdgeIndicator_apply]
  have hmem : e ∈ (propGraphFromPred q).edgeSet ↔ q e := by
    rw [propGraphFromPred, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, he⟩⟩
  simp [hmem]

/-- Under `G(V, p)` on a finite vertex type `V`, the edge indicators `graphEdgeIndicator e.1`
indexed by non-diagonal unordered pairs `e : {e : Sym2 V // ¬ e.IsDiag}` are mutually
independent. -/
theorem iIndepFun_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V] (p : unitInterval) :
    iIndepFun (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ graphEdgeIndicator e.val) G(V, p) := by
  classical
  let μ₀ : Sym2 V → Measure Prop := fun e ↦ Ber(e ∈ (Sym2.diagSetᶜ : Set (Sym2 V)), False, p)
  let indProp : Prop → ℝ := fun b ↦ if b then 1 else 0
  have hind_pi : iIndepFun (fun (e : Sym2 V) (q : Sym2 V → Prop) ↦ indProp (q e))
      (Measure.infinitePi μ₀) :=
    iIndepFun_infinitePi (P := μ₀) (X := fun _ ↦ indProp) (fun _ ↦ measurable_of_countable _)
  have hind_sub : iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (q : Sym2 V → Prop) ↦
        graphEdgeIndicator e.val (propGraphFromPred q))
      (Measure.infinitePi μ₀) := by
    have hpre := hind_pi.precomp
      (g := fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ e.val) Subtype.val_injective
    refine hpre.congr fun e ↦ Filter.Eventually.of_forall fun q ↦ ?_
    exact (graphEdgeIndicator_propGraphFromPred e.property q).symm
  have hmeas_g : ∀ e : {e : Sym2 V // ¬ e.IsDiag}, Measurable (graphEdgeIndicator e.val) :=
    fun e ↦ measurable_graphEdgeIndicator e.val
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas_g]
  have hcomp : (fun (G : SimpleGraph V) (e : {e : Sym2 V // ¬ e.IsDiag}) ↦
      graphEdgeIndicator e.val G) ∘ propGraphFromPred =
      fun (q : Sym2 V → Prop) (e : {e : Sym2 V // ¬ e.IsDiag}) ↦
        graphEdgeIndicator e.val (propGraphFromPred q) := rfl
  rw [binomialRandom_eq_map_infinitePi,
    Measure.map_map (measurable_pi_iff.mpr hmeas_g) measurable_propGraphFromPred, hcomp]
  change (Measure.infinitePi μ₀).map
      (fun q (e : {e : Sym2 V // ¬ e.IsDiag}) ↦
        (graphEdgeIndicator e.val ∘ propGraphFromPred) q) = _
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (e : {e : Sym2 V // ¬ e.IsDiag}) (q : Sym2 V → Prop) ↦
      (graphEdgeIndicator e.val ∘ propGraphFromPred) q)
    (fun e ↦ (measurable_graphEdgeIndicator e.val).comp measurable_propGraphFromPred)).mp hind_sub]
  refine congrArg Measure.infinitePi (funext fun e ↦ ?_)
  rw [Measure.map_map (measurable_graphEdgeIndicator e.val) measurable_propGraphFromPred]

/-- Under `G(V, p)` on a finite vertex type `V`, each non-diagonal pair `e` has edge indicator
distributed as `Ber((1 : ℝ), 0, p)`. -/
theorem hasLaw_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    HasLaw (graphEdgeIndicator e.val) Ber((1 : ℝ), 0, p) G(V, p) := by
  classical
  let μ₀ : Sym2 V → Measure Prop := fun e' ↦ Ber(e' ∈ (Sym2.diagSetᶜ : Set (Sym2 V)), False, p)
  let indProp : Prop → ℝ := fun b ↦ if b then 1 else 0
  have heval : HasLaw (fun q : Sym2 V → Prop ↦ q e.val) (μ₀ e.val) (Measure.infinitePi μ₀) :=
    ⟨measurable_pi_apply e.val |>.aemeasurable, infinitePi_map_eval μ₀ e.val⟩
  have hmem_true : (e.val ∈ (Sym2.diagSetᶜ : Set (Sym2 V))) = True :=
    propext ⟨fun _ ↦ trivial, fun _ ↦ e.property⟩
  have hlaw_ind : HasLaw (fun q : Sym2 V → Prop ↦ indProp (q e.val)) Ber((1 : ℝ), 0, p)
      (Measure.infinitePi μ₀) := by
    have hmap : HasLaw indProp Ber((1 : ℝ), 0, p) (μ₀ e.val) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      dsimp only [μ₀]
      rw [hmem_true, map_bernoulliMeasure]
      simp [indProp]
    exact hmap.fun_comp heval
  have hcongr : (fun q : Sym2 V → Prop ↦ graphEdgeIndicator e.val (propGraphFromPred q)) =
      fun q : Sym2 V → Prop ↦ indProp (q e.val) :=
    funext fun q ↦ graphEdgeIndicator_propGraphFromPred e.property q
  have hlaw_comp : HasLaw (graphEdgeIndicator e.val ∘ propGraphFromPred) Ber((1 : ℝ), 0, p)
      (Measure.infinitePi μ₀) := by
    rw [Function.comp_def, hcongr]
    exact hlaw_ind
  refine ⟨(measurable_graphEdgeIndicator e.val).aemeasurable, ?_⟩
  rw [binomialRandom_eq_map_infinitePi,
    Measure.map_map (measurable_graphEdgeIndicator e.val) measurable_propGraphFromPred]
  exact hlaw_comp.map_eq

/-- Expected value of a non-diagonal edge indicator under `G(V, p)`:
`∫ G, graphEdgeIndicator e.1 G ∂G(V, p) = (p : ℝ)`. -/
theorem integral_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ∫ G, graphEdgeIndicator e.val G ∂G(V, p) = (p : ℝ) :=
  TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (hasLaw_graphEdgeIndicator_binomialRandom p e)

/-- Second raw moment of a non-diagonal edge indicator under `G(V, p)`:
`∫ G, graphEdgeIndicator e.1 G ^ 2 ∂G(V, p) = (p : ℝ)`. -/
theorem integral_sq_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ∫ G, graphEdgeIndicator e.val G ^ 2 ∂G(V, p) = (p : ℝ) := by
  classical
  have hsq : (fun G : SimpleGraph V ↦ graphEdgeIndicator e.val G ^ 2) =
      graphEdgeIndicator e.val := by
    ext G
    rw [graphEdgeIndicator_apply]
    split_ifs <;> norm_num
  rw [hsq, integral_graphEdgeIndicator_binomialRandom]

private lemma integrable_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    Integrable (graphEdgeIndicator e.val) G(V, p) :=
  Integrable.of_bound (measurable_graphEdgeIndicator e.val).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (graphEdgeIndicator_nonneg e.val G)]
      exact graphEdgeIndicator_le_one e.val G)

/-- Centered second moment (variance) of a non-diagonal edge indicator under `G(V, p)`:
`∫ G, (graphEdgeIndicator e.1 G - (p : ℝ)) ^ 2 ∂G(V, p) = (p : ℝ) * (1 - (p : ℝ))`. -/
theorem integral_centered_graphEdgeIndicator_sq_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ∫ G, (graphEdgeIndicator e.val G - (p : ℝ)) ^ 2 ∂G(V, p) = (p : ℝ) * (1 - (p : ℝ)) := by
  have hint1 := integrable_graphEdgeIndicator_binomialRandom p e
  have hint2 : Integrable (fun G : SimpleGraph V ↦ graphEdgeIndicator e.val G ^ 2) G(V, p) := by
    have hsq : (fun G : SimpleGraph V ↦ graphEdgeIndicator e.val G ^ 2) =
        graphEdgeIndicator e.val := by
      ext G
      classical
      rw [graphEdgeIndicator_apply]
      split_ifs <;> norm_num
    rwa [hsq]
  have h12 : Integrable (fun G : SimpleGraph V ↦
      graphEdgeIndicator e.val G ^ 2 - 2 * (p : ℝ) * graphEdgeIndicator e.val G) G(V, p) :=
    hint2.sub (hint1.const_mul _)
  have hexp : (fun G : SimpleGraph V ↦ (graphEdgeIndicator e.val G - (p : ℝ)) ^ 2) =
      fun G : SimpleGraph V ↦
        (graphEdgeIndicator e.val G ^ 2 - 2 * (p : ℝ) * graphEdgeIndicator e.val G) +
            (p : ℝ) ^ 2 := by
    ext G
    ring
  rw [hexp, integral_add h12 (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul,
    integral_sq_graphEdgeIndicator_binomialRandom, integral_graphEdgeIndicator_binomialRandom,
    integral_const]
  simp
  ring

end EdgeIndicator

/-! ### 2. Subgraph, total, and bipartite-cut binomial edge-count laws -/

section SubgraphBinomialLaws

/-- Under `G(V, p)` on a finite vertex type `V`, the number of edges present in any finset `S` of
non-diagonal unordered pairs has law `Bin(S.card, p)`. -/
theorem hasLaw_sum_graphEdgeIndicator_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    HasLaw (fun G : SimpleGraph V ↦ ∑ e ∈ S, G.edgeSet.indicator 1 e.val)
      Bin(S.card, p) G(V, p) := by
  classical
  let toNat : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 0
  have hmeas_toNat : Measurable toNat :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  let Y : S → SimpleGraph V → ℕ := fun e G ↦ toNat (graphEdgeIndicator e.val.val G)
  have hind : iIndepFun Y G(V, p) :=
    ((iIndepFun_graphEdgeIndicator_binomialRandom p).precomp Subtype.val_injective).comp
      (fun _ ↦ toNat) (fun _ ↦ hmeas_toNat)
  have hlaw_each : ∀ e : S, HasLaw (Y e) Ber((1 : ℕ), 0, p) G(V, p) := fun e ↦ by
    have hmap : HasLaw toNat Ber((1 : ℕ), 0, p) Ber((1 : ℝ), 0, p) := by
      refine ⟨hmeas_toNat.aemeasurable, ?_⟩
      rw [map_bernoulliMeasure' _ _ hmeas_toNat]
      simp [toNat]
    exact hmap.fun_comp (hasLaw_graphEdgeIndicator_binomialRandom p e.val)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hlaw_each
  rw [Fintype.card_coe] at hsum
  have hfn : (fun G : SimpleGraph V ↦ ∑ e : S, Y e G) =
      fun G : SimpleGraph V ↦ ∑ e ∈ S, G.edgeSet.indicator 1 e.val := by
    ext G
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [Y, toNat]
    rw [graphEdgeIndicator_apply, Set.indicator_apply]
    split_ifs <;> simp_all
  rwa [hfn] at hsum

/-- Under `G(V, p)` on a finite vertex type `V`, the number `#(G.edgeFinset.filter (· ∈ S))` of
edges falling in a finset `S : Finset (Sym2 V)` of non-diagonal pairs has law `Bin(S.card, p)`. -/
theorem hasLaw_card_edgeFinset_filter_binomialRandom {V : Type*} [Finite V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : unitInterval)
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    HasLaw (fun G : SimpleGraph V ↦ #(G.edgeFinset.filter (· ∈ S))) Bin(S.card, p) G(V, p) := by
  classical
  let S' : Finset {e : Sym2 V // ¬ e.IsDiag} := S.subtype (fun e : Sym2 V ↦ ¬ e.IsDiag)
  have hcard : S'.card = S.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hS]
  have hlaw := hasLaw_sum_graphEdgeIndicator_binomialRandom p S'
  rw [hcard] at hlaw
  have hfn : (fun G : SimpleGraph V ↦ ∑ e ∈ S', G.edgeSet.indicator 1 e.val) =
      fun G : SimpleGraph V ↦ #(G.edgeFinset.filter (· ∈ S)) := by
    ext G
    have hfilt : G.edgeFinset.filter (· ∈ S) = S.filter (· ∈ G.edgeFinset) := by
      ext e
      simp only [Finset.mem_filter]
      exact and_comm
    rw [hfilt, Finset.card_filter]
    have hsub : (∑ e ∈ S', G.edgeSet.indicator 1 e.val) =
        ∑ e ∈ S', if e.val ∈ G.edgeFinset then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [Set.indicator_apply, mem_edgeFinset]
    rw [hsub]
    exact Finset.sum_subtype_of_mem (fun e ↦ if e ∈ G.edgeFinset then (1 : ℕ) else 0) hS
  rwa [hfn] at hlaw

/-- Under `G(V, p)` on a finite vertex type `V`, the total edge count `#G.edgeFinset` has law
`Bin((Fintype.card V).choose 2, p)`. -/
theorem hasLaw_card_edgeFinset_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ #G.edgeFinset) Bin((Fintype.card V).choose 2, p) G(V, p) := by
  classical
  let S : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag)
  have hS : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.mp he).2
  have hcard : S.card = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_of_subtype S (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
      (fun e ↦ by simp [S]), Sym2.card_subtype_not_diag]
  have hlaw := hasLaw_card_edgeFinset_filter_binomialRandom p S hS
  rw [hcard] at hlaw
  have hfn : (fun G : SimpleGraph V ↦ #(G.edgeFinset.filter (· ∈ S))) =
      fun G : SimpleGraph V ↦ #G.edgeFinset := by
    ext G
    congr 1
    exact Finset.filter_true_of_mem fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, G.not_isDiag_of_mem_edgeFinset he⟩
  rwa [hfn] at hlaw

/-- Under `G(V, p)` on a finite vertex type `V`, the number of edges crossing between `A : Finset V`
and `Aᶜ` has law `Bin(A.card * (Fintype.card V - A.card), p)`. -/
theorem hasLaw_card_crossingEdges_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : unitInterval) (A : Finset V) :
    HasLaw (fun G : SimpleGraph V ↦
        #(G.edgeFinset.filter (fun e ↦ ∃ x ∈ A, ∃ y ∉ A, e = s(x, y))))
      Bin(A.card * (Fintype.card V - A.card), p) G(V, p) := by
  let S : Finset (Sym2 V) := (A ×ˢ Aᶜ).image (fun q : V × V ↦ s(q.1, q.2))
  have hS : ∀ e ∈ S, ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    simp only [Sym2.mk_isDiag_iff]
    exact fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)
  have hinj : Set.InjOn (fun q : V × V ↦ s(q.1, q.2))
      ((A ×ˢ Aᶜ : Finset (V × V)) : Set (V × V)) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx₁ (Finset.mem_compl.mp hy₂)
  have hcard : S.card = A.card * (Fintype.card V - A.card) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl]
  have hlaw := hasLaw_card_edgeFinset_filter_binomialRandom p S hS
  rw [hcard] at hlaw
  have hfn : (fun G : SimpleGraph V ↦ #(G.edgeFinset.filter (· ∈ S))) =
      fun G : SimpleGraph V ↦
        #(G.edgeFinset.filter (fun e ↦ ∃ x ∈ A, ∃ y ∉ A, e = s(x, y))) := by
    ext G
    congr 1
    refine Finset.ext fun e ↦ ?_
    simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_product, Finset.mem_compl,
      Prod.exists]
    exact ⟨fun ⟨heG, x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨heG, x, hx, y, hy, h.symm⟩,
      fun ⟨heG, x, hx, y, hy, h⟩ ↦ ⟨heG, x, y, ⟨hx, hy⟩, h.symm⟩⟩
  rwa [hfn] at hlaw

end SubgraphBinomialLaws

/-! ### 3. Bernstein, Penrose, and multiplicative Chernoff concentration under `G(V, p)` -/

section Concentration

/-- **Bernstein upper-tail inequality for weighted edge sums under `G(V, p)`**: for nonnegative
weights `0 ≤ w e ≤ b` (`0 < b`) on a finset `S` of non-diagonal pairs with second-moment bound
`(p : ℝ) * ∑ e ∈ S, w e ^ 2 ≤ V_bound` and any `t ≥ 0`,
`(G(V, p)).real {G | (p : ℝ) * ∑ e ∈ S, w e + t ≤ ∑ e ∈ S, w e * graphEdgeIndicator e.1 G} ≤
  exp (-t ^ 2 / (2 * V_bound + 2 / 3 * b * t))`. -/
theorem binomialRandom_real_sum_weight_ge_le_exp_bernstein {V : Type*} [Finite V]
    (p : unitInterval) (S : Finset {e : Sym2 V // ¬ e.IsDiag})
    (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) {b V_bound t : ℝ}
    (hw_nonneg : ∀ e ∈ S, 0 ≤ w e) (hw_le : ∀ e ∈ S, w e ≤ b) (hb : 0 < b)
    (hV : (p : ℝ) * ∑ e ∈ S, w e ^ 2 ≤ V_bound) (ht : 0 ≤ t) :
    (G(V, p)).real {G : SimpleGraph V |
        (p : ℝ) * (∑ e ∈ S, w e) + t ≤ ∑ e ∈ S, w e * graphEdgeIndicator e.val G} ≤
      Real.exp (-t ^ 2 / (2 * V_bound + 2 / 3 * b * t)) := by
  let X : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → ℝ :=
    fun e G ↦ w e * (graphEdgeIndicator e.val G - (p : ℝ))
  have hX_indep : iIndepFun X G(V, p) :=
    (iIndepFun_graphEdgeIndicator_binomialRandom p).comp
      (fun e y ↦ w e * (y - (p : ℝ))) (fun _ ↦ by fun_prop)
  have hX_memLp : ∀ e ∈ S, MemLp (X e) 2 G(V, p) := fun e he ↦
    MemLp.of_bound
      ((measurable_graphEdgeIndicator e.val).sub_const (p : ℝ) |>.const_mul
        (w e)).aestronglyMeasurable
      b (Filter.Eventually.of_forall fun G ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg e he)]
        have habs : |graphEdgeIndicator e.val G - (p : ℝ)| ≤ 1 := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [graphEdgeIndicator_nonneg e.val G,
            graphEdgeIndicator_le_one e.val G, unitInterval.nonneg p, unitInterval.le_one p]
        exact (mul_le_of_le_one_right (hw_nonneg e he) habs).trans (hw_le e he))
  have hX_mean : ∀ e ∈ S, G(V, p)[X e] = 0 := fun e _ ↦ by
    change ∫ G, w e * (graphEdgeIndicator e.val G - (p : ℝ)) ∂G(V, p) = 0
    rw [integral_const_mul,
      integral_sub (integrable_graphEdgeIndicator_binomialRandom p e) (integrable_const _),
      integral_graphEdgeIndicator_binomialRandom, integral_const]
    simp
  have hX_le : ∀ e ∈ S, ∀ᵐ G ∂G(V, p), X e G ≤ b := fun e he ↦
    Filter.Eventually.of_forall fun G ↦ by
      have hsub : graphEdgeIndicator e.val G - (p : ℝ) ≤ 1 := by
        linarith [graphEdgeIndicator_le_one e.val G, unitInterval.nonneg p]
      exact (mul_le_of_le_one_right (hw_nonneg e he) hsub).trans (hw_le e he)
  have hsum_eq : ∀ G : SimpleGraph V,
      ∑ e ∈ S, X e G = ∑ e ∈ S, w e * graphEdgeIndicator e.val G - (p : ℝ) * (∑ e ∈ S, w e) :=
    fun G ↦ by
      simp_rw [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [mul_comm (∑ e ∈ S, w e) (p : ℝ)]
  have hset : {G : SimpleGraph V |
      (p : ℝ) * (∑ e ∈ S, w e) + t ≤ ∑ e ∈ S, w e * graphEdgeIndicator e.val G} =
      {G : SimpleGraph V | t ≤ ∑ e ∈ S, X e G} := by
    ext G
    simp only [Set.mem_ofPred_eq, hsum_eq G]
    constructor <;> intro h <;> linarith
  rw [hset]
  set v : ℝ := ∑ e ∈ S, ∫ G, X e G ^ 2 ∂G(V, p)
  have hv_eq : v = (p : ℝ) * (1 - (p : ℝ)) * ∑ e ∈ S, w e ^ 2 := by
    have hterm : ∀ e : {e : Sym2 V // ¬ e.IsDiag},
        ∫ G, X e G ^ 2 ∂G(V, p) = w e ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) := fun e ↦ by
      have hsq : (fun G : SimpleGraph V ↦ X e G ^ 2) =
          fun G : SimpleGraph V ↦ w e ^ 2 * (graphEdgeIndicator e.val G - (p : ℝ)) ^ 2 := by
        ext G; dsimp only [X]; ring
      rw [hsq, integral_const_mul, integral_centered_graphEdgeIndicator_sq_binomialRandom]
    dsimp only [v]
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.sum_mul]
    ring
  have hv_nonneg : 0 ≤ v := by
    rw [hv_eq]
    exact mul_nonneg (mul_nonneg (unitInterval.nonneg p) (unitInterval.one_sub_nonneg p))
      (Finset.sum_nonneg fun e _ ↦ sq_nonneg (w e))
  have hv_le : v ≤ V_bound := by
    rw [hv_eq]
    have hmul : (p : ℝ) * (1 - (p : ℝ)) * ∑ e ∈ S, w e ^ 2 ≤
        (p : ℝ) * ∑ e ∈ S, w e ^ 2 := by
      have h1 : ((p : ℝ) * ∑ e ∈ S, w e ^ 2) * (1 - (p : ℝ)) ≤
          ((p : ℝ) * ∑ e ∈ S, w e ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self 1 (unitInterval.nonneg p))
          (mul_nonneg (unitInterval.nonneg p) (Finset.sum_nonneg fun e _ ↦ sq_nonneg (w e)))
      linarith
    exact hmul.trans hV
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · norm_num
    · rw [hX_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_memLp hv0.symm ht_pos]
      exact (Real.exp_pos _).le
  · refine (hX_indep.measureReal_sum_ge_le_exp_bennettRate
      hX_memLp hX_mean hX_le hb hv_pos ht).trans ?_
    refine (exp_neg_bennettRate_le_exp_neg_bernstein hb hv_pos ht).trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 2 * (v + b * t / 3) := by positivity
    have hden_le : 2 * (v + b * t / 3) ≤ 2 * V_bound + 2 / 3 * b * t := by linarith
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
    rw [neg_div, neg_div]
    linarith

/-- **Penrose upper-tail bound for filtered edge counts under `G(V, p)`**: for any finset `S` of
non-diagonal pairs, if `(p : ℝ) * S.card ≤ lam'`, `lam' ≤ t`, and `0 < t`, then
`(G(V, p)).real {G | t ≤ #(G.edgeFinset.filter (· ∈ S))} ≤ (Real.exp 1 * lam' / t) ^ t`. -/
theorem binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp
    {V : Type*} [Finite V] [DecidableEq V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : unitInterval) (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    {lam' t : ℝ} (hlam : (p : ℝ) * S.card ≤ lam') (ht : lam' ≤ t) (ht_pos : 0 < t) :
    (G(V, p)).real {G : SimpleGraph V | t ≤ (#(G.edgeFinset.filter (· ∈ S)) : ℝ)} ≤
      (Real.exp 1 * lam' / t) ^ t := by
  have hlam_nn : 0 ≤ lam' :=
    (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg S.card)).trans hlam
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
  · have hp_eq : p = 0 := Subtype.ext hp0.symm
    have hbot : (#((⊥ : SimpleGraph V).edgeFinset.filter (· ∈ S)) : ℝ) = 0 := by
      simp
    have hnull : (G(V, p)).real {G : SimpleGraph V | t ≤ (#(G.edgeFinset.filter (· ∈ S)) : ℝ)} =
        0 := by
      rw [hp_eq, binomialRandom_zero, measureReal_def,
        Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      rw [Set.indicator_of_notMem (by simp [hbot, ht_pos.not_ge]), ENNReal.toReal_zero]
    rw [hnull]
    exact Real.rpow_nonneg (by positivity) t
  · have hX := hasLaw_card_edgeFinset_filter_binomialRandom p S hS
    have hμt : (S.card : ℝ) * (p : ℝ) ≤ t := by linarith
    have hpen := hX.measureReal_ge_le_rpow_mul_exp_of_binomial hp_pos hμt ht_pos
    have hμ_nn : 0 ≤ (S.card : ℝ) * (p : ℝ) := by positivity
    have hμ_le : (S.card : ℝ) * (p : ℝ) ≤ lam' := by linarith
    have hrpow : ((S.card : ℝ) * (p : ℝ) / t) ^ t ≤ (lam' / t) ^ t :=
      Real.rpow_le_rpow (div_nonneg hμ_nn ht_pos.le)
        (div_le_div_of_nonneg_right hμ_le ht_pos.le) ht_pos.le
    have hexp : Real.exp (t - (S.card : ℝ) * (p : ℝ)) ≤ Real.exp t :=
      Real.exp_le_exp.mpr (sub_le_self t hμ_nn)
    have hprod : ((S.card : ℝ) * (p : ℝ) / t) ^ t * Real.exp (t - (S.card : ℝ) * (p : ℝ)) ≤
        (lam' / t) ^ t * Real.exp t :=
      mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg hlam_nn ht_pos.le) t)
    have hrhs : (lam' / t) ^ t * Real.exp t = (Real.exp 1 * lam' / t) ^ t := by
      rw [← Real.exp_one_rpow t, ← Real.mul_rpow (div_nonneg hlam_nn ht_pos.le) (Real.exp_pos 1).le]
      congr 1
      ring
    exact hpen.trans (hprod.trans_eq hrhs)

/-- **Two-sided multiplicative Chernoff bound for total edge count under `G(V, p)`**: for any
`δ ∈ [0, 1]`, with `μ := (p : ℝ) * ((Fintype.card V).choose 2 : ℝ)`,
`(G(V, p)).real {G | δ * μ < |(#G.edgeFinset : ℝ) - μ|} ≤ 2 * Real.exp (-μ * δ ^ 2 / 3)`. -/
theorem binomialRandom_real_card_edgeFinset_sub_ge_le
    {V : Type*} [Fintype V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : unitInterval) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := (p : ℝ) * ((Fintype.card V).choose 2 : ℝ)
    (G(V, p)).real {G : SimpleGraph V | δ * μ < |(#G.edgeFinset : ℝ) - μ|} ≤
      2 * Real.exp (-μ * δ ^ 2 / 3) := by
  dsimp only
  set μ : ℝ := (p : ℝ) * ((Fintype.card V).choose 2 : ℝ)
  have hX := hasLaw_card_edgeFinset_binomialRandom (V := V) p
  have hsub : {G : SimpleGraph V | δ * μ < |(#G.edgeFinset : ℝ) - μ|} ⊆
      {G : SimpleGraph V | (1 + δ) * μ ≤ (#G.edgeFinset : ℝ)} ∪
        {G : SimpleGraph V | (#G.edgeFinset : ℝ) ≤ (1 - δ) * μ} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hG ⊢
    rcases le_total μ (#G.edgeFinset : ℝ) with hle | hle
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hG
      linarith
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hG
      linarith
  have hunion : (G(V, p)).real {G : SimpleGraph V | δ * μ < |(#G.edgeFinset : ℝ) - μ|} ≤
      (G(V, p)).real {G : SimpleGraph V | (1 + δ) * μ ≤ (#G.edgeFinset : ℝ)} +
        (G(V, p)).real {G : SimpleGraph V | (#G.edgeFinset : ℝ) ≤ (1 - δ) * μ} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hup := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX hδ0 hδ1
  have hlow := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0
  have hμ_nn : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg _)
  have hexp_cmp : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (-μ * δ ^ 2 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ μ * δ ^ 2 := mul_nonneg hμ_nn (sq_nonneg δ)
    linarith
  have hup' : (G(V, p)).real {G : SimpleGraph V | (1 + δ) * μ ≤ (#G.edgeFinset : ℝ)} ≤
      Real.exp (-μ * δ ^ 2 / 3) := by
    simpa [μ, mul_comm (p : ℝ)] using hup
  have hlow' : (G(V, p)).real {G : SimpleGraph V | (#G.edgeFinset : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (-μ * δ ^ 2 / 3) := by
    have hlow_mu : (G(V, p)).real {G : SimpleGraph V | (#G.edgeFinset : ℝ) ≤ (1 - δ) * μ} ≤
        Real.exp (-μ * δ ^ 2 / 2) := by
      simpa [μ, mul_comm (p : ℝ)] using hlow
    exact hlow_mu.trans hexp_cmp
  linarith

end Concentration

/-! ### 4. Measure-preserving embedding restriction, zero-edge padding, and `Fin 3` witness -/

section EmbeddingAndPadding

/-- Pulling back along a vertex embedding `f : V ↪ W` is measure-preserving from `G(W, p)` to
`G(V, p)`. -/
theorem measurePreserving_comap_embedding_binomialRandom {V W : Type*} [Finite V] [Finite W]
    (f : V ↪ W) (p : unitInterval) :
    MeasurePreserving (SimpleGraph.comap f) G(W, p) G(V, p) :=
  ⟨measurable_comap f, map_comap_binomialRandom f.injective p⟩

/-- Zero-edge padding of a simple graph on `Fin n` to `Fin N`, retaining all edges on vertices
`< n` and leaving all vertices `≥ n` isolated. -/
def padGraph {n : ℕ} (N : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin N) where
  Adj u v := ∃ hu : u.val < n, ∃ hv : v.val < n, G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, (G.adj_comm _ _).mp hadj⟩⟩
  loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ G.loopless.irrefl ⟨_, hu⟩ hadj⟩

/-- Adjacency characterization of `SimpleGraph.padGraph`. -/
@[simp]
theorem padGraph_adj {n : ℕ} (N : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin N) :
    (padGraph N G).Adj u v ↔
      ∃ hu : u.val < n, ∃ hv : v.val < n, G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.padGraph` inherited from `[DecidableRel G.Adj]`.
-/
instance instDecidableRelAdjPadGraph {n : ℕ} (N : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel (padGraph N G).Adj :=
  fun u v ↦
    if hu : u.val < n then
      if hv : v.val < n then
        if hadj : G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ then isTrue ⟨hu, hv, hadj⟩
        else isFalse fun ⟨_, _, h⟩ ↦ hadj h
      else isFalse fun ⟨_, hv', _⟩ ↦ hv hv'
    else isFalse fun ⟨hu', _, _⟩ ↦ hu hu'

/-- For `n ≤ N`, `padGraph N H` equals `H.map (Fin.castLEEmb hnN)`. -/
theorem padGraph_eq_map_castLE {n N : ℕ} (hnN : n ≤ N) (H : SimpleGraph (Fin n)) :
    padGraph N H = H.map (Fin.castLEEmb hnN) := by
  ext u v
  simp only [padGraph_adj, map_adj]
  constructor
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨⟨u.val, hu⟩, ⟨v.val, hv⟩, hadj, Fin.ext rfl, Fin.ext rfl⟩
  · rintro ⟨u', v', hadj, rfl, rfl⟩
    exact ⟨u'.isLt, v'.isLt, hadj⟩

/-- If `H ≤ G.comap (Fin.castLE hnN)`, then `padGraph N H ≤ G`. -/
theorem padGraph_le_of_comap_castLE {n N : ℕ} {hnN : n ≤ N} {H : SimpleGraph (Fin n)}
    {G : SimpleGraph (Fin N)} (h : H ≤ G.comap (Fin.castLE hnN)) :
    padGraph N H ≤ G := by
  rw [padGraph_eq_map_castLE hnN]
  exact map_le_iff_le_comap.mpr h

/-- For `n ≤ N`, the edge finset of `padGraph N G` is the image of `G.edgeFinset` under
`Fin.castLEEmb hnN`. -/
@[simp]
theorem edgeFinset_padGraph {n N : ℕ} (hnN : n ≤ N) (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] [Fintype (padGraph N G).edgeSet] :
    (padGraph N G).edgeFinset = G.edgeFinset.map (Fin.castLEEmb hnN).sym2Map := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet, padGraph_adj, Finset.mem_map]
  constructor
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), mem_edgeFinset.mpr hadj, rfl⟩
  · rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ u' v' =>
    rw [mem_edgeFinset, mem_edgeSet] at he'
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u'.isLt, v'.isLt, he'⟩
    · exact ⟨v'.isLt, u'.isLt, (G.adj_comm _ _).mp he'⟩

/-- Zero-edge padding (`n ≤ N`) preserves the number of edges:
`#(padGraph N G).edgeFinset = #G.edgeFinset`. -/
theorem card_edgeFinset_padGraph {n N : ℕ} (hnN : n ≤ N) (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] [Fintype (padGraph N G).edgeSet] :
    #(padGraph N G).edgeFinset = #G.edgeFinset := by
  rw [edgeFinset_padGraph hnN, Finset.card_map]

/-- Concrete non-vacuity witness on the `[Nontrivial]` finite carrier `Fin 3` at `p = 1 / 2`:
verifies exact single-edge mean `1 / 2` and centered second moment `1 / 4`, the `Bin(2, 1 / 2)`
crossing-edge probability `1 / 4` across `({0}, {0}ᶜ)`, the Bernstein upper-tail bound
`≤ exp (-3 / 11) < 1` on the total edge sum, and edge-count preservation under `padGraph` from
`Fin 2` to `Fin 3`. -/
theorem binomialRandom_fin_three_half_edge_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ e : {e : Sym2 (Fin 3) // ¬ e.IsDiag},
        ∫ G, graphEdgeIndicator e.val G ∂G(Fin 3, p) = 1 / 2 ∧
          ∫ G, (graphEdgeIndicator e.val G - (1 / 2 : ℝ)) ^ 2 ∂G(Fin 3, p) = 1 / 4) ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) |
        ({e : Sym2 (Fin 3) | e ∈ G.edgeSet ∧
          ∃ x ∈ ({0} : Finset (Fin 3)), ∃ y ∉ ({0} : Finset (Fin 3)), e = s(x, y)}).ncard =
          2} = 1 / 4 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) |
        (3 / 2 : ℝ) + 1 ≤
          ∑ e : {e : Sym2 (Fin 3) // ¬ e.IsDiag}, graphEdgeIndicator e.val G} ≤
        Real.exp (-3 / 11) ∧
      #(padGraph 3 (⊤ : SimpleGraph (Fin 2))).edgeFinset = 1 := by
  intro p
  refine ⟨fun e ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [p] using integral_graphEdgeIndicator_binomialRandom p e
  · have hvar := integral_centered_graphEdgeIndicator_sq_binomialRandom p e
    simpa [p, show (2⁻¹ : ℝ) * (1 - 2⁻¹) = 4⁻¹ by norm_num] using hvar
  · classical
    have hlaw := hasLaw_card_crossingEdges_binomialRandom p ({0} : Finset (Fin 3))
    have hcard : ({0} : Finset (Fin 3)).card *
        (Fintype.card (Fin 3) - ({0} : Finset (Fin 3)).card) = 2 := by decide
    rw [hcard] at hlaw
    have hmeas := hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 2) (measurableSet_singleton 2)
    have hprob : (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) |
        ({e : Sym2 (Fin 3) | e ∈ G.edgeSet ∧
          ∃ x ∈ ({0} : Finset (Fin 3)), ∃ y ∉ ({0} : Finset (Fin 3)), e = s(x, y)}).ncard =
          2} = Bin(2, p).real {x | x = 2} := by
      convert hmeas using 3
      ext G
      have hset : {e : Sym2 (Fin 3) | e ∈ G.edgeSet ∧
          ∃ x ∈ ({0} : Finset (Fin 3)), ∃ y ∉ ({0} : Finset (Fin 3)), e = s(x, y)} =
          ((G.edgeFinset.filter (fun e ↦ ∃ x ∈ ({0} : Finset (Fin 3)),
            ∃ y ∉ ({0} : Finset (Fin 3)), e = s(x, y)) : Finset (Sym2 (Fin 3))) :
            Set (Sym2 (Fin 3))) := by
        ext e
        simp [mem_edgeFinset]
      rw [hset, Set.ncard_coe_finset]
      congr!
    rw [hprob, show {x : ℕ | x = 2} = ({2} : Set ℕ) from rfl, binomial_real_singleton]
    norm_num [p]
  · have hcard : ∀ inst : Fintype {e : Sym2 (Fin 3) // ¬ e.IsDiag}, @Fintype.card _ inst = 3 :=
      fun inst ↦ by
        rw [@Fintype.card_congr _ _ inst (Subtype.fintype fun a : Sym2 (Fin 3) ↦ ¬ a.IsDiag)
          (Equiv.refl _)]
        exact (Sym2.card_subtype_not_diag (α := Fin 3)).trans
          (show (Fintype.card (Fin 3)).choose 2 = 3 from by decide)
    have hbern := binomialRandom_real_sum_weight_ge_le_exp_bernstein p Finset.univ
      (fun _ ↦ (1 : ℝ)) (b := 1) (V_bound := 3 / 2) (t := 1)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_lt_one
      (by
        simp only [Finset.sum_const, Finset.card_univ, one_pow, nsmul_eq_mul, mul_one]
        rw [hcard inferInstance]
        norm_num [p])
      zero_le_one
    have hsum : (p : ℝ) * (∑ _ ∈ (Finset.univ : Finset {e : Sym2 (Fin 3) // ¬ e.IsDiag}),
        (1 : ℝ)) + 1 = (3 / 2 : ℝ) + 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hcard inferInstance]
      norm_num [p]
    have hexp : -(1 : ℝ) ^ 2 / (2 * (3 / 2 : ℝ) + 2 / 3 * 1 * 1) = -3 / 11 := by norm_num
    rw [hsum, hexp] at hbern
    simp only [one_mul] at hbern
    exact hbern
  · rw [card_edgeFinset_padGraph (by decide : 2 ≤ 3),
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide

end EmbeddingAndPadding

end SimpleGraph
