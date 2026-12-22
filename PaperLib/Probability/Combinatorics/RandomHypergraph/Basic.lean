module

public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Random Uniform Hypergraphs: Counting Laws, Graph Bridge, and Codegree Distribution

This module extends `PaperLib.Combinatorics.RandomHypergraph.Binomial` with finite powerset
counting structure, uniform counting laws at `p = 1 / 2`, the `k = 2` Erdős–Rényi graph bridge,
and pairwise codegree binomial laws under standard Lean axioms:

1. **Finite, decidable, and Erdős–Rényi bridge structure**:
   scoped decidable equality, powerset equivalence `equivEdgePowerset`, finite cardinalities
   `Fintype.card` and `Nat.card` equal to `2 ^ (Fintype.card V).choose k`, uniform `p = 1 / 2`
   laws for `TauCeti.UniformHypergraph.binomialRandomMeasure k V (1 / 2)` (in both
   `Fintype.card` and `Nat.card` forms), a concrete `(n, k, p) = (4, 3, 1/2)` benchmark, and the
   exact `k = 2` measure isomorphism `SimpleGraph.toUniformHypergraphEquiv` pushing
   `SimpleGraph.binomialRandom V p` forward to
   `UniformHypergraph.binomialRandomMeasure 2 V p`.
2. **Exact binomial pairwise codegree law, expectation, and variance**:
   for `2 ≤ k` and `x ≠ y`, `H ↦ H.codegree {x, y}` under `binomialRandomMeasure k V p` has exact
   law `Bin((Fintype.card V - 2).choose (k - 2), p)` with expectation
   `p * (|V| - 2).choose (k - 2)` and variance `p * (1 - p) * (|V| - 2).choose (k - 2)`.

## Main declarations

- `TauCeti.UniformHypergraph.instDecidableEqUniformHypergraph`,
  `TauCeti.UniformHypergraph.equivEdgePowerset`,
  `TauCeti.UniformHypergraph.equivEdgePowerset_apply`,
  `TauCeti.UniformHypergraph.equivEdgePowerset_symm_apply`,
  `TauCeti.UniformHypergraph.instFintypeRandomUniformHypergraph`,
  `TauCeti.UniformHypergraph.card_uniformHypergraph`,
  `TauCeti.UniformHypergraph.natCard_uniformHypergraph`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_half_real_singleton`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_half_real_apply`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_half_real_apply_natCard`,
  `TauCeti.UniformHypergraph.card_uniformHypergraph_three_fin_four`,
  `TauCeti.UniformHypergraph.natCard_uniformHypergraph_three_fin_four`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_three_fin_four_half_singleton`,
  `SimpleGraph.toUniformHypergraphEquiv`,
  `SimpleGraph.toUniformHypergraphEquiv_eq_toUniformHypergraph`,
  `SimpleGraph.insert_mem_toUniformHypergraphEquiv_edges`,
  `SimpleGraph.toUniformHypergraphEquiv_symm_adj`,
  `TauCeti.UniformHypergraph.map_toUniformHypergraphEquiv_binomialRandomMeasure`.
- `TauCeti.UniformHypergraph.hasLaw_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.hasLaw_cast_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.integral_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.variance_codegree_pair_binomialRandomMeasure`.

## References

* Alexander Guterman, Shib Sankar Saha, *Characterizing uniform hypergraphs via Seidel matrix
  and Seidel energy*, arXiv:2606.17817 (2026) (source licensed under CC0 1.0).
-/

public section

open Finset MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset Nat ProbabilityTheory Topology unitInterval

namespace TauCeti.UniformHypergraph

/-! ### 1. Finite, decidable, uniform counting laws, and Erdős–Rényi bridge -/

section CarrierAndModel

/-- Scoped decidable equality on `UniformHypergraph k V`, inherited from `Finset (Finset V)` via
hyperedge extensionality. -/
scoped instance instDecidableEqUniformHypergraph {k : ℕ} {V : Type*} [DecidableEq V] :
    DecidableEq (UniformHypergraph k V) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.edges = H₂.edges) UniformHypergraph.ext_iff.symm

/-- Canonical bijection between `k`-uniform hypergraphs on a finite vertex type `V` and subsets of
the complete hyperedge finset `(complete k V).edges`. -/
def equivEdgePowerset {V : Type*} [Fintype V] (k : ℕ) :
    UniformHypergraph k V ≃ {E : Finset (Finset V) // E ⊆ (complete k V).edges} where
  toFun H := ⟨H.edges, fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)⟩
  invFun E := ⟨E.val, fun _ he ↦ mem_edges_complete.mp (E.property he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `equivEdgePowerset k` at a `k`-uniform hypergraph `H`. -/
@[simp, grind =]
theorem equivEdgePowerset_apply {V : Type*} [Fintype V] (k : ℕ) (H : UniformHypergraph k V) :
    equivEdgePowerset k H = ⟨H.edges, fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)⟩ := by
  rfl

/-- Evaluation of `(equivEdgePowerset k).symm` on a hyperedge subset `E`. -/
@[simp, grind =]
theorem equivEdgePowerset_symm_apply {V : Type*} [Fintype V] (k : ℕ)
    (E : {E : Finset (Finset V) // E ⊆ (complete k V).edges}) :
    (equivEdgePowerset k).symm E = ⟨E.val, fun _ he ↦ mem_edges_complete.mp (E.property he)⟩ := by
  rfl

/-- Scoped computable `Fintype` instance on `UniformHypergraph k V` induced from the powerset of
`(complete k V).edges`. -/
scoped instance instFintypeRandomUniformHypergraph {k : ℕ} {V : Type*} [Fintype V] :
    Fintype (UniformHypergraph k V) :=
  Fintype.ofEquiv {E : Finset (Finset V) // E ∈ (complete k V).edges.powerset}
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset).trans (equivEdgePowerset k).symm)

/-- The space of `k`-uniform hypergraphs on a finite vertex type `V` has `Fintype.card` equal to
`2 ^ (Fintype.card V).choose k`. -/
theorem card_uniformHypergraph {V : Type*} [Fintype V] (k : ℕ) :
    Fintype.card (UniformHypergraph k V) = 2 ^ ((Fintype.card V).choose k) := by
  classical
  rw [Fintype.card_congr (equivEdgePowerset k),
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm),
    Fintype.card_coe, Finset.card_powerset, card_edges_complete]

/-- The space of `k`-uniform hypergraphs on a finite vertex type `V` has `Nat.card` equal to
`2 ^ (Fintype.card V).choose k`. -/
theorem natCard_uniformHypergraph {V : Type*} [Fintype V] (k : ℕ) :
    Nat.card (UniformHypergraph k V) = 2 ^ ((Fintype.card V).choose k) := by
  rw [Nat.card_eq_fintype_card, card_uniformHypergraph]

/-- At `p = 1 / 2`, every `k`-uniform hypergraph `H` carries uniform real probability mass
`1 / 2 ^ (Fintype.card V).choose k` under `binomialRandomMeasure`. -/
theorem binomialRandomMeasure_half_real_singleton {k : ℕ} {V : Type*} [Fintype V]
    (H : UniformHypergraph k V) :
    (binomialRandomMeasure k V ⟨1 / 2, by norm_num, by norm_num⟩).real {H} =
      1 / (2 ^ ((Fintype.card V).choose k) : ℝ) := by
  rw [binomialRandomMeasure_real_singleton]
  have hhalf : (1 : ℝ) - (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 / 2 := by
    change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  have hp : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [hp, hhalf, ← pow_add, Nat.add_sub_of_le H.card_edges_le, one_div_pow, one_div]

/-- At `p = 1 / 2`, `binomialRandomMeasure k V (1 / 2)` assigns uniform counting density
`S.ncard / Fintype.card (UniformHypergraph k V)` to every event `S`. -/
theorem binomialRandomMeasure_half_real_apply {k : ℕ} {V : Type*} [Fintype V]
    (S : Set (UniformHypergraph k V)) :
    (binomialRandomMeasure k V ⟨1 / 2, by norm_num, by norm_num⟩).real S =
      (S.ncard : ℝ) / (Fintype.card (UniformHypergraph k V) : ℝ) := by
  classical
  let hfin : S.Finite := Set.toFinite S
  have hS : S = ⋃ H ∈ hfin.toFinset, ({H} : Set (UniformHypergraph k V)) := by
    ext H; simp
  have hdisj : (hfin.toFinset : Set (UniformHypergraph k V)).PairwiseDisjoint
      (fun H : UniformHypergraph k V ↦ ({H} : Set (UniformHypergraph k V))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
  simp_rw [binomialRandomMeasure_half_real_singleton]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hfin, card_uniformHypergraph,
    Nat.cast_pow, Nat.cast_ofNat, mul_one_div]

/-- `Nat.card` formulation of the uniform counting law at `p = 1 / 2`, requiring no `Fintype`
instance on `UniformHypergraph k V` at call sites. -/
theorem binomialRandomMeasure_half_real_apply_natCard {k : ℕ} {V : Type*} [Fintype V]
    (S : Set (UniformHypergraph k V)) :
    (binomialRandomMeasure k V ⟨1 / 2, by norm_num, by norm_num⟩).real S =
      (S.ncard : ℝ) / (Nat.card (UniformHypergraph k V) : ℝ) := by
  rw [binomialRandomMeasure_half_real_apply, Nat.card_eq_fintype_card]

/-- Concrete `Fintype.card` benchmark on `4` vertices: there are `2 ^ (4.choose 3) = 16`
`3`-uniform hypergraphs on `Fin 4`. -/
theorem card_uniformHypergraph_three_fin_four :
    Fintype.card (UniformHypergraph 3 (Fin 4)) = 16 := by
  rw [card_uniformHypergraph, Fintype.card_fin]
  norm_num

/-- Concrete `Nat.card` benchmark on `4` vertices: there are `2 ^ (4.choose 3) = 16` `3`-uniform
hypergraphs on `Fin 4`. -/
theorem natCard_uniformHypergraph_three_fin_four :
    Nat.card (UniformHypergraph 3 (Fin 4)) = 16 := by
  rw [natCard_uniformHypergraph, Fintype.card_fin]
  norm_num

/-- Concrete benchmark on `4` vertices at `k = 3, p = 1 / 2`: every `3`-uniform hypergraph on
`Fin 4` has singleton probability `1 / 16`. -/
theorem binomialRandomMeasure_three_fin_four_half_singleton (H : UniformHypergraph 3 (Fin 4)) :
    (binomialRandomMeasure 3 (Fin 4) ⟨1 / 2, by norm_num, by norm_num⟩).real {H} = 1 / 16 := by
  rw [binomialRandomMeasure_half_real_singleton, Fintype.card_fin]
  norm_num

end CarrierAndModel

end TauCeti.UniformHypergraph

/-! ### Exact `k = 2` Erdős–Rényi random graph bridge -/

namespace SimpleGraph

/-- Canonical equivalence between simple graphs on a finite vertex type `V` and `2`-uniform
hypergraphs on `V`, agreeing with `SimpleGraph.toUniformHypergraph` without requiring a
constructive `[DecidableRel G.Adj]` assumption. -/
noncomputable def toUniformHypergraphEquiv {V : Type*} [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ TauCeti.UniformHypergraph 2 V where
  toFun G :=
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.toUniformHypergraph
  invFun H :=
    { Adj := fun u v ↦ ({u, v} : Finset V) ∈ H.edges
      symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
      loopless := ⟨fun u hu ↦ by
        have hcard := H.edge_card {u, u} hu
        simp at hcard⟩ }
  left_inv G := by
    ext u v
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges
  right_inv H := by
    ext e
    let G₀ : SimpleGraph V :=
      { Adj := fun u v ↦ ({u, v} : Finset V) ∈ H.edges
        symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun u hu ↦ by
          have hcard := H.edge_card {u, u} hu
          simp at hcard⟩ }
    let _ : DecidableRel G₀.Adj := Classical.decRel G₀.Adj
    change e ∈ G₀.toUniformHypergraph.edges ↔ e ∈ H.edges
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
    refine ⟨fun ⟨hclq, hcard⟩ ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      exact hclq (Finset.mem_insert_self u {v})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact ⟨fun _ ↦ he, Finset.card_pair huv⟩

/-- `toUniformHypergraphEquiv` agrees with `SimpleGraph.toUniformHypergraph` whenever `G.Adj` is
decidable. -/
@[simp]
theorem toUniformHypergraphEquiv_eq_toUniformHypergraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    toUniformHypergraphEquiv G = G.toUniformHypergraph := by
  ext e
  exact (@SimpleGraph.mem_toUniformHypergraph_edges V _ _ G (Classical.decRel G.Adj)).trans
    G.mem_toUniformHypergraph_edges.symm

/-- Two vertices form a `2`-edge in `toUniformHypergraphEquiv G` if and only if they are adjacent
in `G`. -/
@[simp]
theorem insert_mem_toUniformHypergraphEquiv_edges {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {u v : V} :
    ({u, v} : Finset V) ∈ (toUniformHypergraphEquiv G).edges ↔ G.Adj u v := by
  classical
  rw [toUniformHypergraphEquiv_eq_toUniformHypergraph,
    SimpleGraph.insert_mem_toUniformHypergraph_edges]

/-- Adjacency in `toUniformHypergraphEquiv.symm H` is membership of `{u, v}` in `H.edges`. -/
@[simp]
theorem toUniformHypergraphEquiv_symm_adj {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) {u v : V} :
    (toUniformHypergraphEquiv.symm H).Adj u v ↔ ({u, v} : Finset V) ∈ H.edges := by
  rfl

end SimpleGraph

namespace TauCeti.UniformHypergraph

section SimpleGraphBridge

private lemma card_edges_toUniformHypergraphEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    #(SimpleGraph.toUniformHypergraphEquiv G).edges = G.edgeSet.ncard := by
  classical
  rw [SimpleGraph.toUniformHypergraphEquiv_eq_toUniformHypergraph, ← G.coe_edgeFinset,
    Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun s _ ↦ Sym2.toFinset s) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with | _ u v =>
    rw [Sym2.toFinset_mk_eq, SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact G.mem_edgeFinset.mp hs
  · intro s₁ _ s₂ _ hEq
    refine Sym2.ext fun z ↦ ?_
    have hz := Finset.ext_iff.mp hEq z
    simpa only [Sym2.mem_toFinset] using hz
  · intro e he
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card e he)
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
    exact ⟨s(u, v), G.mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq⟩

/-- **Exact `k = 2` Erdős–Rényi random graph bridge**: pushing Mathlib's binomial random graph
`SimpleGraph.binomialRandom V p` forward along `SimpleGraph.toUniformHypergraphEquiv` recovers
`UniformHypergraph.binomialRandomMeasure 2 V p`. -/
theorem map_toUniformHypergraphEquiv_binomialRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    (SimpleGraph.binomialRandom V p).map SimpleGraph.toUniformHypergraphEquiv =
      UniformHypergraph.binomialRandomMeasure 2 V p := by
  have hm : Measurable (SimpleGraph.toUniformHypergraphEquiv (V := V)) :=
    measurable_iff_mem_edges.mpr fun _ ↦ measurable_of_countable _
  refine Measure.ext_of_singleton fun H ↦ ?_
  have hfin₁ :
      ((SimpleGraph.binomialRandom V p).map SimpleGraph.toUniformHypergraphEquiv) {H} ≠ ⊤ :=
    measure_ne_top _ _
  have hfin₂ : UniformHypergraph.binomialRandomMeasure 2 V p {H} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂, ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hm (measurableSet_singleton H)]
  have hpre : SimpleGraph.toUniformHypergraphEquiv ⁻¹' ({H} : Set (UniformHypergraph 2 V)) =
      {SimpleGraph.toUniformHypergraphEquiv.symm H} := by
    ext G
    simp [Equiv.eq_symm_apply]
  let G : SimpleGraph V := SimpleGraph.toUniformHypergraphEquiv.symm H
  have hcard : G.edgeSet.ncard = #H.edges := by
    rw [← card_edges_toUniformHypergraphEquiv G]
    simp [G]
  rw [hpre, measureReal_def, SimpleGraph.binomialRandom_singleton, Nat.card_eq_fintype_card,
    hcard, binomialRandomMeasure_real_singleton]
  simp

end SimpleGraphBridge

/-! ### 2. Pairwise codegree binomial law, expectation, and variance -/

section CodegreeLaw

private lemma codegree_pair_complete {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {x y : V} (hxy : x ≠ y) :
    (complete k V).codegree {x, y} = (Fintype.card V - 2).choose (k - 2) := by
  apply le_antisymm ((complete k V).codegree_pair_le_choose hk hxy)
  rw [← (complete k V).card_pairLink_eq_codegree x y]
  have hsub : (Finset.univ \ ({x, y} : Finset V)).powersetCard (k - 2) ⊆
      (complete k V).pairLink x y := by
    intro f hf
    rcases Finset.mem_powersetCard.mp hf with ⟨hf_sub, hf_card⟩
    have hdisj : Disjoint f ({x, y} : Finset V) :=
      Disjoint.mono_left hf_sub sdiff_disjoint
    refine mem_pairLink_iff.mpr ⟨f ∪ {x, y}, ?_, subset_union_right,
      union_sdiff_cancel_right hdisj⟩
    rw [mem_edges_complete, Finset.card_union_of_disjoint hdisj, hf_card,
      Finset.card_pair hxy, Nat.sub_add_cancel hk]
  calc (Fintype.card V - 2).choose (k - 2)
      = (#(Finset.univ \ ({x, y} : Finset V))).choose (k - 2) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hxy]
    _ = #((Finset.univ \ ({x, y} : Finset V)).powersetCard (k - 2)) :=
          (Finset.card_powersetCard (k - 2) _).symm
    _ ≤ #((complete k V).pairLink x y) := Finset.card_le_card hsub

/-- **Exact binomial law of pairwise codegrees**: for `2 ≤ k` and distinct vertices `x ≠ y` in a
finite vertex type `V`, `H ↦ H.codegree {x, y}` under `binomialRandomMeasure k V p` has binomial
law `Bin((Fintype.card V - 2).choose (k - 2), p)`. -/
theorem hasLaw_codegree_pair_binomialRandomMeasure {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (p : unitInterval) {x y : V} (hxy : x ≠ y) :
    ProbabilityTheory.HasLaw (fun H : UniformHypergraph k V ↦ H.codegree {x, y})
      (ProbabilityTheory.binomial ((Fintype.card V - 2).choose (k - 2)) p)
      (binomialRandomMeasure k V p) := by
  let T : Finset (Finset V) := (complete k V).edges.filter ({x, y} ⊆ ·)
  have hT : ∀ e ∈ T, e.card = k := fun e he ↦
    mem_edges_complete.mp (Finset.mem_filter.mp he).1
  have hTcard : #T = (Fintype.card V - 2).choose (k - 2) := by
    rw [← codegree_pair_complete hk hxy, codegree_def]
  have hfun : (fun H : UniformHypergraph k V ↦ H.codegree {x, y}) =
      fun H : UniformHypergraph k V ↦ #(H.edges ∩ T) := by
    ext H
    rw [codegree_def]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, T, mem_edges_complete]
    exact ⟨fun ⟨he, hsub⟩ ↦ ⟨he, H.edge_card e he, hsub⟩, fun ⟨he, _, hsub⟩ ↦ ⟨he, hsub⟩⟩
  have hlaw := hasLaw_card_edges_inter_binomialRandomMeasure (r := k) (V := V) p hT
  rwa [hTcard, ← hfun] at hlaw

/-- Real-cast binomial law of pairwise codegrees `H ↦ (H.codegree {x, y} : ℝ)` under
`binomialRandomMeasure k V p`. -/
theorem hasLaw_cast_codegree_pair_binomialRandomMeasure {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hk : 2 ≤ k) (p : unitInterval) {x y : V} (hxy : x ≠ y) :
    ProbabilityTheory.HasLaw (fun H : UniformHypergraph k V ↦ (H.codegree {x, y} : ℝ))
      ((ProbabilityTheory.binomial ((Fintype.card V - 2).choose (k - 2)) p).map Nat.cast)
      (binomialRandomMeasure k V p) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ)
      ((binomial ((Fintype.card V - 2).choose (k - 2)) p).map Nat.cast)
      (binomial ((Fintype.card V - 2).choose (k - 2)) p)).fun_comp
    (hasLaw_codegree_pair_binomialRandomMeasure hk p hxy)

/-- Exact expectation of a pairwise codegree `H.codegree {x, y}` (`x ≠ y`, `2 ≤ k`) under
`binomialRandomMeasure k V p`. -/
theorem integral_codegree_pair_binomialRandomMeasure {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hk : 2 ≤ k) (p : unitInterval) {x y : V} (hxy : x ≠ y) :
    ∫ H, (H.codegree {x, y} : ℝ) ∂(binomialRandomMeasure k V p) =
      (p : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) :=
  ProbabilityTheory.integral_of_hasLaw_binomial
    (hasLaw_cast_codegree_pair_binomialRandomMeasure hk p hxy)

/-- Exact variance of a pairwise codegree `H.codegree {x, y}` (`x ≠ y`, `2 ≤ k`) under
`binomialRandomMeasure k V p`. -/
theorem variance_codegree_pair_binomialRandomMeasure {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hk : 2 ≤ k) (p : unitInterval) {x y : V} (hxy : x ≠ y) :
    ProbabilityTheory.variance (fun H : UniformHypergraph k V ↦ (H.codegree {x, y} : ℝ))
        (binomialRandomMeasure k V p) =
      (p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2).choose (k - 2) : ℝ) :=
  TauCeti.Probability.variance_of_hasLaw_binomial
    (hasLaw_cast_codegree_pair_binomialRandomMeasure hk p hxy)

end CodegreeLaw

end TauCeti.UniformHypergraph
