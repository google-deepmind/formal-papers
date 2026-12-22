module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.EdgeFriendly

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Colour-Balanced Edge Labelings, Matching Discrepancy, and Quadratic Weights

Foundational definitions, counting identities, functoriality, the Pardey–Rautenbach conjecture
predicate (`SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`), and concrete `[Nontrivial]`
witnesses for colour-balanced edge labelings (`SimpleGraph.EdgeLabeling.IsEdgeCountBalanced` and
its finite decidable specialization `SimpleGraph.EdgeLabeling.IsColorBalanced`), subgraph
label-class edge counts (`SimpleGraph.EdgeLabeling.subgraphColorCount` and its computable
`G.Subgraph` specialization `SimpleGraph.EdgeLabeling.subgraphEdgeCount`), matching discrepancy
(`SimpleGraph.EdgeLabeling.matchingDiscrepancy`), and quadratic matching weights
(`SimpleGraph.EdgeLabeling.matchingEdgeWeight`,
`SimpleGraph.EdgeLabeling.matchingEdgeWeightSum`,
`SimpleGraph.EdgeLabeling.matchingWeightSqSum`) on simple graphs.

## Main declarations

- `SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching`: any perfect matching `M` of a
  finite graph satisfies `2 * #M.spanningCoe.edgeFinset = Fintype.card V`.
- `SimpleGraph.Subgraph.IsPerfectMatching.comap_iso`: pullback of a perfect matching along a graph
  isomorphism is a perfect matching.
- `SimpleGraph.EdgeLabeling.subgraphColorCount`, `subgraphColorCount_def`,
  `subgraphColorCount_eq_card_edgeFinset`, `sum_subgraphColorCount_eq_ncard`,
  `SimpleGraph.EdgeLabeling.subgraphEdgeCount`, `subgraphEdgeCount_def`,
  `subgraphEdgeCount_congr_decidable`, `subgraphColorCount_spanningCoe_eq_subgraphEdgeCount`,
  `subgraphEdgeCount_eq_card_filter_edgeSet`, `sum_subgraphEdgeCount_eq_card_edgeFinset`,
  `subgraphEdgeCount_le_edgeCount`, `subgraphEdgeCount_le_card_edgeFinset`,
  `edgeCount_eq_subgraphEdgeCount_add`, `card_sdiff_labelGraph_edgeFinset_eq_card_filter_edgeSet`,
  `edgeCount_eq_subgraphEdgeCount_add_card_filter`, `subgraphEdgeCount_top`,
  `subgraphEdgeCount_bot`, `subgraphEdgeCount_compRight_equiv`, `subgraphEdgeCount_pullback_iso`,
  `subgraphEdgeCount_pullback_iso_map`, `sum_degree_inf_labelGraph_eq_two_mul_subgraphEdgeCount`.
- `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`, `isEdgeCountBalanced_def`,
  `isEdgeCountBalanced_iff`, `IsEdgeCountBalanced.ncard_labelGraph_eq`,
  `IsEdgeCountBalanced.card_mul_ncard_eq`, `SimpleGraph.EdgeLabeling.IsColorBalanced`,
  `isColorBalanced_iff_isEdgeCountBalanced`, `isColorBalanced_def`, `isColorBalanced_iff`,
  `IsColorBalanced.edgeCount_eq`, `IsColorBalanced.card_mul_edgeCount_eq`,
  `isColorBalanced_iff_forall_card_mul_edgeCount_eq`, `IsColorBalanced.compRight_equiv`,
  `compRight_equiv_isColorBalanced_iff`, `pullback_iso_isColorBalanced_iff`,
  `SimpleGraph.TopEdgeLabeling.isColorBalanced_iff_forall_edgeCount_eq`.
- `SimpleGraph.EdgeLabeling.matchingDiscrepancy`, `matchingDiscrepancy_def`,
  `matchingDiscrepancy_congr_decidable`, `matchingDiscrepancy_cast_int`,
  `matchingDiscrepancy_cast_real`, `matchingDiscrepancy_eq_zero_iff`,
  `matchingDiscrepancy_le_of_forall_abs_le`, `matchingDiscrepancy_le_of_forall_natAbs_le`,
  `matchingDiscrepancy_cast_real_le_of_forall_abs_le`, `matchingDiscrepancy_compRight_equiv`,
  `matchingDiscrepancy_pullback_iso`, `matchingDiscrepancy_pullback_iso_map`,
  `matchingDiscrepancy_bot`, `matchingDiscrepancy_eq_zero_of_card_one`.
- `SimpleGraph.EdgeLabeling.matchingEdgeWeight`, `matchingEdgeWeight_def`,
  `matchingEdgeWeight_compRight_equiv`, `matchingEdgeWeight_pullback_iso`,
  `matchingEdgeWeight_bot`, `SimpleGraph.EdgeLabeling.matchingEdgeWeightSum`,
  `matchingEdgeWeightSum_def`, `matchingEdgeWeightSum_empty`, `matchingEdgeWeightSum_singleton`,
  `matchingEdgeWeightSum_disjUnion`, `matchingEdgeWeightSum_insert`,
  `matchingEdgeWeightSum_eq_sum_fiberwise`, `matchingEdgeWeightSum_compRight_equiv`,
  `SimpleGraph.EdgeLabeling.matchingWeightSqSum`, `matchingWeightSqSum_def`,
  `matchingWeightSqSum_congr_decidable`, `matchingWeightSqSum_eq_matchingEdgeWeightSum_filter`,
  `matchingWeightSqSum_eq_sum_sq`, `matchingWeightSqSum_compRight_equiv`,
  `matchingWeightSqSum_pullback_iso`, `matchingWeightSqSum_bot`.
- `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`, `pardeyRautenbachConjecture_def`,
  `pardeyRautenbachConjecture_iff_fin`, `pardeyRautenbachConjecture_iff_real`: canonical open
  conjecture of Pardey and Rautenbach (2022) asserting `O(k ^ 2)` matching discrepancy.
- Concrete `[Nontrivial]` witnesses: `k4BalancedLabeling`, `k4BalancedMatching`,
  `witness_k4_colorBalanced_perfectMatching`, `k4UnbalancedLabeling`,
  `witness_k4_not_isColorBalanced`, `k6PardeyRautenbachLabeling`,
  `witness_k6_pardeyRautenbach_obstruction`, and `not_pardeyRautenbachConjecture_const_zero`.

## References

- J. Pardey and D. Rautenbach, *Almost color-balanced perfect matchings in color-balanced complete
  graphs*, Discrete Math. 345 (2022), no. 2, 112701.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998.
* Lawrence Hollom, *A uniform bound on almost colour-balanced perfect matchings in
  colour-balanced cliques*, arXiv:2410.07993 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

namespace EdgeLabeling

section SubgraphDecidable

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Decidability of adjacency in `M.spanningCoe` from decidability of `M.Adj`. -/
scoped instance instDecidableRelSpanningCoeAdj (M : G.Subgraph) [DecidableRel M.Adj] :
    DecidableRel M.spanningCoe.Adj :=
  fun a b ↦ ‹DecidableRel M.Adj› a b

/-- Decidability of edge membership in `M.edgeSet` from decidability of `M.Adj`. -/
scoped instance instDecidablePredMemSubgraphEdgeSet (M : G.Subgraph) [DecidableRel M.Adj] :
    DecidablePred (· ∈ M.edgeSet) :=
  Sym2.fromRel.decidablePred M.symm

/-- Decidability of adjacency in the top subgraph `(⊤ : G.Subgraph)`. -/
scoped instance instDecidableRelTopSubgraphAdj [DecidableRel G.Adj] :
    DecidableRel (⊤ : G.Subgraph).Adj :=
  fun a b ↦ ‹DecidableRel G.Adj› a b

/-- Decidability of adjacency in the empty subgraph `(⊥ : G.Subgraph)`. -/
scoped instance instDecidableRelBotSubgraphAdj : DecidableRel (⊥ : G.Subgraph).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

/-- Decidability of adjacency in the pulled-back subgraph `M'.comap f`. -/
scoped instance instDecidableRelComapSubgraphAdj (f : G →g G') [DecidableRel G.Adj]
    (M' : G'.Subgraph) [DecidableRel M'.Adj] : DecidableRel (M'.comap f).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∧ M'.Adj (f a) (f b)))

end SubgraphDecidable

end EdgeLabeling

open scoped SimpleGraph.EdgeLabeling

section PerfectMatchingCard

/-- Any perfect matching `M` of a finite graph satisfies
`2 * #M.spanningCoe.edgeFinset = Fintype.card V`. -/
theorem card_edgeFinset_spanningCoe_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} [DecidableRel M.Adj] (hM : M.IsPerfectMatching) :
    2 * #M.spanningCoe.edgeFinset = Fintype.card V := by
  have hdeg : ∀ v : V, M.spanningCoe.degree v = 1 := fun v ↦
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := M.spanningCoe) (v := v)).mpr
      ((Subgraph.isPerfectMatching_iff.mp hM) v)
  have hsum := M.spanningCoe.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact hsum.symm

/-- Pulling back a perfect matching along a graph isomorphism yields a perfect matching. -/
theorem Subgraph.IsPerfectMatching.comap_iso {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') {M' : G'.Subgraph} (hM' : M'.IsPerfectMatching) :
    (M'.comap φ.toHom).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff] at hM' ⊢
  intro v
  obtain ⟨w', hw', huniq⟩ := hM' (φ v)
  refine ⟨φ.symm w', ⟨φ.map_adj_iff.mp (by simpa using M'.adj_sub hw'), by simpa using hw'⟩,
    fun w hw ↦ ?_⟩
  exact φ.eq_symm_apply.mpr (huniq (φ w) hw.2)

end PerfectMatchingCard

namespace EdgeLabeling

/-! ### 1. Subgraph Label-Class Edge Counts -/

section SubgraphEdgeCount

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Reindexing labels along an equivalence `e : K ≃ K'` shifts `labelGraph i` by `e.symm`. -/
@[scoped simp, scoped grind =] theorem labelGraph_compRight_equiv (C : G.EdgeLabeling K)
    (e : K ≃ K') (i : K') : (C.compRight e).labelGraph i = C.labelGraph (e.symm i) := by
  ext x y
  simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply]
  exact ⟨fun ⟨h, hk⟩ ↦ ⟨h, by rw [← hk, e.symm_apply_apply]⟩,
    fun ⟨h, hk⟩ ↦ ⟨h, by rw [hk, e.apply_symm_apply]⟩⟩

private def subgraphInfLabelGraphIso (φ : G ≃g G') (C : G'.EdgeLabeling K) (M' : G'.Subgraph)
    (i : K) :
    (M'.comap φ.toHom).spanningCoe ⊓ (C.pullback φ.toHom).labelGraph i ≃g
      M'.spanningCoe ⊓ C.labelGraph i where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj,
      Subgraph.comap_adj, EdgeLabeling.labelGraph_adj, EdgeLabeling.pullback_apply,
      Hom.mapEdgeSet, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, Sym2.map_mk]
    constructor
    · rintro ⟨hm, ⟨_, hc⟩⟩
      have hadj : G.Adj u v := φ.map_adj_iff.mp (M'.adj_sub hm)
      exact ⟨⟨hadj, hm⟩, ⟨hadj, hc⟩⟩
    · rintro ⟨⟨_, hm⟩, ⟨_, hc⟩⟩
      exact ⟨hm, ⟨M'.adj_sub hm, hc⟩⟩

private def subgraphInfLabelGraphMapIso (φ : G ≃g G') (C : G'.EdgeLabeling K) (M : G.Subgraph)
    (i : K) :
    M.spanningCoe ⊓ (C.pullback φ.toHom).labelGraph i ≃g
      (M.map φ.toHom).spanningCoe ⊓ C.labelGraph i where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj,
      Subgraph.map_adj, Relation.Map, EdgeLabeling.labelGraph_adj, EdgeLabeling.pullback_apply,
      Hom.mapEdgeSet, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, Sym2.map_mk]
    constructor
    · rintro ⟨⟨a, b, hm, ha, hb⟩, ⟨_, hc⟩⟩
      have hau : a = u := φ.injective ha
      have hbv : b = v := φ.injective hb
      subst hau hbv
      exact ⟨hm, ⟨M.adj_sub hm, hc⟩⟩
    · rintro ⟨hm, ⟨_, hc⟩⟩
      exact ⟨⟨u, v, hm, rfl, rfl⟩, ⟨φ.map_adj_iff.mpr (M.adj_sub hm), hc⟩⟩

/-- The number of edges of `F : SimpleGraph V` assigned label `i : K` under `C : G.EdgeLabeling K`,
defined as `(F ⊓ C.labelGraph i).edgeSet.ncard`. -/
noncomputable def subgraphColorCount (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K) : ℕ :=
  (F ⊓ C.labelGraph i).edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.subgraphColorCount`. -/
theorem subgraphColorCount_def (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K) :
    C.subgraphColorCount F i = (F ⊓ C.labelGraph i).edgeSet.ncard := by
  rfl

/-- On finite edge sets, `C.subgraphColorCount F i` equals `#(F ⊓ C.labelGraph i).edgeFinset`. -/
@[simp]
theorem subgraphColorCount_eq_card_edgeFinset (C : G.EdgeLabeling K) (F : SimpleGraph V) (i : K)
    [Fintype (F ⊓ C.labelGraph i).edgeSet] :
    C.subgraphColorCount F i = #(F ⊓ C.labelGraph i).edgeFinset := by
  rw [subgraphColorCount_def, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- For any spanning subgraph `F ≤ G` on a finite vertex type `V`, summing
`C.subgraphColorCount F i` over a finite label type `K` recovers `F.edgeSet.ncard`. -/
theorem sum_subgraphColorCount_eq_ncard [Finite V] [Fintype K]
    (C : G.EdgeLabeling K) {F : SimpleGraph V} (hFG : F ≤ G) :
    ∑ i : K, C.subgraphColorCount F i = F.edgeSet.ncard := by
  classical
  let s : Finset (Sym2 V) := (Set.toFinite F.edgeSet).toFinset
  let t : K → Finset (Sym2 V) := fun i ↦ (Set.toFinite (F ⊓ C.labelGraph i).edgeSet).toFinset
  have hbi : s = Finset.univ.biUnion t := by
    ext e
    simp only [s, t, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      edgeSet_inf, Set.mem_inter_iff]
    constructor
    · intro he
      have heG : e ∈ G.edgeSet := edgeSet_mono hFG he
      rw [← C.iSup_labelGraph, edgeSet_iSup, Set.mem_iUnion] at heG
      obtain ⟨i, hi⟩ := heG
      exact ⟨i, he, hi⟩
    · rintro ⟨i, he, -⟩
      exact he
  have hdisj : ((Finset.univ : Finset K) : Set K).Pairwise (fun i j ↦ Disjoint (t i) (t j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro e hi hj
    simp only [t, Set.Finite.mem_toFinset, edgeSet_inf, Set.mem_inter_iff] at hi hj
    exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (C.pairwise_disjoint_labelGraph hij))
      hi.2 hj.2
  have hcard : #s = ∑ i : K, #(t i) := by
    rw [hbi, Finset.card_biUnion hdisj]
  have hncard_s : F.edgeSet.ncard = #s := by
    rw [← Set.ncard_coe_finset s]
    congr 1
    simp [s]
  have hncard_t : ∀ i : K, C.subgraphColorCount F i = #(t i) := fun i ↦ by
    rw [subgraphColorCount_def, ← Set.ncard_coe_finset (t i)]
    congr 1
    simp [t]
  rw [hncard_s, hcard]
  exact Finset.sum_congr rfl fun i _ ↦ hncard_t i

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

private lemma card_edgeFinset_inf_labelGraph_eq_filter [DecidableEq K] (C : G.EdgeLabeling K)
    {H : SimpleGraph V} (hH : H ≤ G) [DecidableRel H.Adj] (i : K)
    (p : G.edgeSet → Prop) [DecidablePred p]
    (hp : ∀ e : G.edgeSet, p e ↔ (e : Sym2 V) ∈ H.edgeSet ∧ C e = i) :
    #(H ⊓ C.labelGraph i).edgeFinset = #{e : G.edgeSet | p e} := by
  refine Finset.card_bij
    (fun e he ↦ ⟨e, SimpleGraph.edgeSet_mono (inf_le_left.trans hH)
      (SimpleGraph.mem_edgeFinset.mp he)⟩)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨e, he⟩ hmem ↦ ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hp _).mpr ?_⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, EdgeLabeling.labelGraph_adj] at he
      exact ⟨he.1, he.2.2⟩
  · rw [Finset.mem_filter] at hmem
    have hmem' := (hp ⟨e, he⟩).mp hmem.2
    refine ⟨e, SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, EdgeLabeling.labelGraph_adj]
      exact ⟨hmem'.1, he, hmem'.2⟩

/-- Number of edges of `M : G.Subgraph` receiving label `i` under `C : G.EdgeLabeling K`. -/
def subgraphEdgeCount [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (i : K) : ℕ :=
  #(M.spanningCoe ⊓ C.labelGraph i).edgeFinset

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.subgraphEdgeCount`. -/
theorem subgraphEdgeCount_def [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (i : K) :
    C.subgraphEdgeCount M i = #(M.spanningCoe ⊓ C.labelGraph i).edgeFinset := by rfl

/-- `SimpleGraph.EdgeLabeling.subgraphEdgeCount` is independent of the choice of
`DecidableRel M.Adj` instance. -/
theorem subgraphEdgeCount_congr_decidable [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) (d₁ d₂ : DecidableRel M.Adj) (i : K) :
    @subgraphEdgeCount V K G _ _ _ C M d₁ i = @subgraphEdgeCount V K G _ _ _ C M d₂ i := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- On a finite graph, `C.subgraphColorCount M.spanningCoe i` coincides with
`C.subgraphEdgeCount M i`. -/
theorem subgraphColorCount_spanningCoe_eq_subgraphEdgeCount [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (i : K) :
    C.subgraphColorCount M.spanningCoe i = C.subgraphEdgeCount M i := by
  rw [subgraphColorCount_eq_card_edgeFinset, subgraphEdgeCount_def]

/-- `C.subgraphEdgeCount M i` equals `#{e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet ∧ C e = i}`. -/
theorem subgraphEdgeCount_eq_card_filter_edgeSet [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (i : K)
    [DecidablePred fun e : G.edgeSet ↦ (e : Sym2 V) ∈ M.edgeSet ∧ C e = i] :
    C.subgraphEdgeCount M i = #{e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet ∧ C e = i} := by
  rw [subgraphEdgeCount_def]
  exact card_edgeFinset_inf_labelGraph_eq_filter C M.spanningCoe_le i
    (fun e ↦ (e : Sym2 V) ∈ M.edgeSet ∧ C e = i) fun e ↦ Iff.rfl

/-- Summing `C.subgraphEdgeCount M i` over all labels recovers `#M.spanningCoe.edgeFinset`. -/
theorem sum_subgraphEdgeCount_eq_card_edgeFinset [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] :
    ∑ i : K, C.subgraphEdgeCount M i = #M.spanningCoe.edgeFinset := by
  simp_rw [← subgraphColorCount_spanningCoe_eq_subgraphEdgeCount]
  rw [sum_subgraphColorCount_eq_ncard C M.spanningCoe_le, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- The number of `i`-labeled edges in `M` is at most `C.edgeCount i`. -/
theorem subgraphEdgeCount_le_edgeCount [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (i : K) : C.subgraphEdgeCount M i ≤ C.edgeCount i := by
  rw [subgraphEdgeCount_def, edgeCount_def]
  exact Finset.card_le_card (SimpleGraph.edgeFinset_mono inf_le_right)

/-- The number of `i`-labeled edges in `M` is at most `#M.spanningCoe.edgeFinset`. -/
theorem subgraphEdgeCount_le_card_edgeFinset [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (i : K) :
    C.subgraphEdgeCount M i ≤ #M.spanningCoe.edgeFinset := by
  rw [subgraphEdgeCount_def]
  exact Finset.card_le_card (SimpleGraph.edgeFinset_mono inf_le_left)

/-- Partition of `C.edgeCount i` into edges inside `M` and edges of `C.labelGraph i` outside `M`. -/
theorem edgeCount_eq_subgraphEdgeCount_add [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (i : K) :
    C.edgeCount i =
      C.subgraphEdgeCount M i + #(C.labelGraph i \ M.spanningCoe).edgeFinset := by
  rw [edgeCount_def, subgraphEdgeCount_def]
  have hdisj : Disjoint (M.spanningCoe ⊓ C.labelGraph i).edgeFinset
      (C.labelGraph i \ M.spanningCoe).edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset, SimpleGraph.disjoint_left]
    intro u v h1 h2
    exact h2.2 h1.1
  rw [← Finset.card_disjUnion _ _ hdisj]
  congr 1
  ext e
  simp only [Finset.mem_disjUnion, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, SimpleGraph.sdiff_adj,
      Subgraph.spanningCoe_adj]
    tauto

/-- `(C.labelGraph i \ M.spanningCoe).edgeFinset` counts `i`-labeled edges outside `M`. -/
theorem card_sdiff_labelGraph_edgeFinset_eq_card_filter_edgeSet [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (i : K)
    [DecidablePred fun e : G.edgeSet ↦ (e : Sym2 V) ∉ M.edgeSet ∧ C e = i] :
    #(C.labelGraph i \ M.spanningCoe).edgeFinset =
      #{e : G.edgeSet | (e : Sym2 V) ∉ M.edgeSet ∧ C e = i} := by
  have heq : C.labelGraph i \ M.spanningCoe = (G \ M.spanningCoe) ⊓ C.labelGraph i := by
    ext x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj]
    exact ⟨fun ⟨hl, hm⟩ ↦ ⟨⟨C.labelGraph_le hl, hm⟩, hl⟩, fun ⟨⟨_, hm⟩, hl⟩ ↦ ⟨hl, hm⟩⟩
  have hcard : #(C.labelGraph i \ M.spanningCoe).edgeFinset =
      #((G \ M.spanningCoe) ⊓ C.labelGraph i).edgeFinset := by
    congr 1
    exact SimpleGraph.edgeFinset_inj.mpr heq
  rw [hcard]
  refine card_edgeFinset_inf_labelGraph_eq_filter C sdiff_le i
    (fun e ↦ (e : Sym2 V) ∉ M.edgeSet ∧ C e = i) fun ⟨e, he⟩ ↦ ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, Subgraph.spanningCoe_adj,
      Subgraph.mem_edgeSet]
    exact ⟨fun ⟨hm, hc⟩ ↦ ⟨⟨he, hm⟩, hc⟩, fun ⟨⟨_, hm⟩, hc⟩ ↦ ⟨hm, hc⟩⟩

/-- Filter-count partition of `C.edgeCount i` into `i`-labeled edges inside and outside `M`. -/
theorem edgeCount_eq_subgraphEdgeCount_add_card_filter [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (i : K)
    [DecidablePred fun e : G.edgeSet ↦ (e : Sym2 V) ∉ M.edgeSet ∧ C e = i] :
    C.edgeCount i =
      C.subgraphEdgeCount M i + #{e : G.edgeSet | (e : Sym2 V) ∉ M.edgeSet ∧ C e = i} := by
  rw [edgeCount_eq_subgraphEdgeCount_add C M i,
    card_sdiff_labelGraph_edgeFinset_eq_card_filter_edgeSet]

/-- On the top subgraph `⊤`, `subgraphEdgeCount` coincides with `edgeCount`. -/
@[simp, grind =] theorem subgraphEdgeCount_top [DecidableEq K] (C : G.EdgeLabeling K) (i : K) :
    C.subgraphEdgeCount ⊤ i = C.edgeCount i := by
  rw [subgraphEdgeCount_def, edgeCount_def]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj,
      Subgraph.top_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨C.labelGraph_le h, h⟩⟩

/-- On the empty subgraph `⊥`, `subgraphEdgeCount` is `0`. -/
@[simp, grind =] theorem subgraphEdgeCount_bot [DecidableEq K] (C : G.EdgeLabeling K) (i : K) :
    C.subgraphEdgeCount ⊥ i = 0 := by
  rw [subgraphEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.inductionOn with
  | _ x y => simp at he

/-- Handshaking formula for `M.spanningCoe ⊓ C.labelGraph i`. -/
theorem sum_degree_inf_labelGraph_eq_two_mul_subgraphEdgeCount [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (i : K) :
    ∑ v : V, (M.spanningCoe ⊓ C.labelGraph i).degree v = 2 * C.subgraphEdgeCount M i := by
  rw [subgraphEdgeCount_def, (M.spanningCoe ⊓ C.labelGraph i).sum_degrees_eq_twice_card_edges]

/-- Reindexing labels along an equivalence `e : K ≃ K'` shifts `edgeCount i` by `e.symm`. -/
@[scoped simp, scoped grind =] theorem edgeCount_compRight_equiv [DecidableEq K]
    [DecidableEq K'] (C : G.EdgeLabeling K) (e : K ≃ K') (i : K') :
    (C.compRight e).edgeCount i = C.edgeCount (e.symm i) := by
  rw [edgeCount_def, edgeCount_def]
  congr 1
  ext x
  simp [SimpleGraph.mem_edgeFinset]

/-- Reindexing labels along an equivalence `e : K ≃ K'` shifts `subgraphEdgeCount M i`
by `e.symm`. -/
@[simp, grind =] theorem subgraphEdgeCount_compRight_equiv [DecidableEq K] [DecidableEq K']
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (e : K ≃ K') (i : K') :
    (C.compRight e).subgraphEdgeCount M i = C.subgraphEdgeCount M (e.symm i) := by
  rw [subgraphEdgeCount_def, subgraphEdgeCount_def]
  congr 1
  ext x
  simp [SimpleGraph.mem_edgeFinset]

/-- Pulling an edge labeling and subgraph back along a graph isomorphism preserves
`subgraphEdgeCount`. -/
@[simp, grind =] theorem subgraphEdgeCount_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') (M' : G'.Subgraph)
    [DecidableRel M'.Adj] (i : K) :
    (C.pullback φ.toHom).subgraphEdgeCount (M'.comap φ.toHom) i = C.subgraphEdgeCount M' i := by
  rw [subgraphEdgeCount_def, subgraphEdgeCount_def]
  exact (subgraphInfLabelGraphIso φ C M' i).card_edgeFinset_eq

/-- Transporting a subgraph forward along a graph isomorphism preserves `subgraphEdgeCount`
against the pulled-back edge labeling. -/
theorem subgraphEdgeCount_pullback_iso_map [Fintype V'] [DecidableRel G'.Adj] [DecidableEq K]
    (C : G'.EdgeLabeling K) (φ : G ≃g G') (M : G.Subgraph) [DecidableRel M.Adj]
    [DecidableRel (M.map φ.toHom).Adj] (i : K) :
    (C.pullback φ.toHom).subgraphEdgeCount M i = C.subgraphEdgeCount (M.map φ.toHom) i := by
  rw [subgraphEdgeCount_def, subgraphEdgeCount_def]
  exact (subgraphInfLabelGraphMapIso φ C M i).card_edgeFinset_eq

end Fintype

end SubgraphEdgeCount

/-! ### 2. Colour-Balanced Edge Labelings -/

section ColorBalanced

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- An edge labeling `C : G.EdgeLabeling K` is **balanced** if all color classes
`C.labelGraph i` have equal `Set.ncard` edge counts. -/
def IsEdgeCountBalanced (C : G.EdgeLabeling K) : Prop :=
  ∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`. -/
theorem isEdgeCountBalanced_def (C : G.EdgeLabeling K) :
    C.IsEdgeCountBalanced =
      (∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard) := by
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`. -/
@[simp, grind =]
theorem isEdgeCountBalanced_iff {C : G.EdgeLabeling K} :
    C.IsEdgeCountBalanced ↔
      ∀ i j : K, (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard := by
  rfl

/-- Any two color classes of a balanced edge labeling have equal `Set.ncard` edge counts. -/
theorem IsEdgeCountBalanced.ncard_labelGraph_eq {C : G.EdgeLabeling K}
    (hC : C.IsEdgeCountBalanced) (i j : K) :
    (C.labelGraph i).edgeSet.ncard = (C.labelGraph j).edgeSet.ncard :=
  hC i j

/-- In a balanced edge labeling of a finite graph with a finite label set `K`, every color class
`C.labelGraph i` satisfies `Fintype.card K * (C.labelGraph i).edgeSet.ncard = G.edgeSet.ncard`. -/
theorem IsEdgeCountBalanced.card_mul_ncard_eq [Finite V] [Fintype K] {C : G.EdgeLabeling K}
    (hC : C.IsEdgeCountBalanced) (i : K) :
    Fintype.card K * (C.labelGraph i).edgeSet.ncard = G.edgeSet.ncard := by
  have hsum := C.sum_subgraphColorCount_eq_ncard (F := G) le_rfl
  have hterm : ∀ j : K, C.subgraphColorCount G j = (C.labelGraph i).edgeSet.ncard := fun j ↦ by
    rw [subgraphColorCount_def, inf_eq_right.mpr C.labelGraph_le]
    exact hC j i
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  exact hsum

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

private lemma edgeCount_eq_ncard_labelGraph [DecidableEq K] (C : G.EdgeLabeling K) (i : K) :
    C.edgeCount i = (C.labelGraph i).edgeSet.ncard := by
  rw [edgeCount_def, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- An edge labeling `C : G.EdgeLabeling K` is *colour-balanced* if every two labels in `K`
appear on equally many edges of `G`. -/
def IsColorBalanced [DecidableEq K] (C : G.EdgeLabeling K) : Prop :=
  ∀ i j : K, C.edgeCount i = C.edgeCount j

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsColorBalanced`. -/
theorem isColorBalanced_def [DecidableEq K] (C : G.EdgeLabeling K) :
    C.IsColorBalanced ↔ ∀ i j : K, C.edgeCount i = C.edgeCount j := Iff.rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsColorBalanced`. -/
@[grind =] theorem isColorBalanced_iff [DecidableEq K] (C : G.EdgeLabeling K) :
    C.IsColorBalanced ↔ ∀ i j : K, C.edgeCount i = C.edgeCount j := Iff.rfl

/-- On finite decidable graphs, `C.IsColorBalanced` coincides with `C.IsEdgeCountBalanced`. -/
theorem isColorBalanced_iff_isEdgeCountBalanced [DecidableEq K] (C : G.EdgeLabeling K) :
    C.IsColorBalanced ↔ C.IsEdgeCountBalanced := by
  simp_rw [isColorBalanced_iff, isEdgeCountBalanced_iff, edgeCount_eq_ncard_labelGraph]

/-- Any two labels have the same edge count under a colour-balanced labeling. -/
theorem IsColorBalanced.edgeCount_eq [DecidableEq K] {C : G.EdgeLabeling K}
    (hC : C.IsColorBalanced) (i j : K) : C.edgeCount i = C.edgeCount j :=
  hC i j

/-- Under a colour-balanced labeling on a finite palette `K`, `Fintype.card K * C.edgeCount i`
equals `#G.edgeFinset` for every colour `i : K`. -/
theorem IsColorBalanced.card_mul_edgeCount_eq [Fintype K] [DecidableEq K]
    {C : G.EdgeLabeling K} (hC : C.IsColorBalanced) (i : K) :
    Fintype.card K * C.edgeCount i = #G.edgeFinset := by
  rw [edgeCount_eq_ncard_labelGraph,
    ((isColorBalanced_iff_isEdgeCountBalanced C).mp hC).card_mul_ncard_eq i,
    ← coe_edgeFinset, Set.ncard_coe_finset]

/-- For a nonempty finite palette `K`, `C.IsColorBalanced` holds iff
`Fintype.card K * C.edgeCount i = #G.edgeFinset` for every `i : K`. -/
theorem isColorBalanced_iff_forall_card_mul_edgeCount_eq [Fintype K] [DecidableEq K] [Nonempty K]
    (C : G.EdgeLabeling K) :
    C.IsColorBalanced ↔ ∀ i : K, Fintype.card K * C.edgeCount i = #G.edgeFinset := by
  refine ⟨fun hC i ↦ hC.card_mul_edgeCount_eq i, fun h i j ↦ ?_⟩
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((h i).trans (h j).symm)

/-- Reindexing labels along an equivalence preserves colour-balancedness. -/
theorem IsColorBalanced.compRight_equiv [DecidableEq K] [DecidableEq K']
    {C : G.EdgeLabeling K} (hC : C.IsColorBalanced) (e : K ≃ K') :
    (C.compRight e).IsColorBalanced := by
  intro i j
  rw [edgeCount_compRight_equiv, edgeCount_compRight_equiv]
  exact hC (e.symm i) (e.symm j)

/-- Reindexing labels along an equivalence preserves and reflects colour-balancedness. -/
@[simp, grind =] theorem compRight_equiv_isColorBalanced_iff [DecidableEq K] [DecidableEq K']
    (C : G.EdgeLabeling K) (e : K ≃ K') :
    (C.compRight e).IsColorBalanced ↔ C.IsColorBalanced := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ h.compRight_equiv e⟩
  simpa only [edgeCount_compRight_equiv, Equiv.symm_apply_apply] using h (e i) (e j)

/-- Graph isomorphisms preserve and reflect colour-balancedness under pullback. -/
@[simp, grind =] theorem pullback_iso_isColorBalanced_iff [Fintype V'] [DecidableRel G'.Adj]
    [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') :
    (C.pullback φ.toHom).IsColorBalanced ↔ C.IsColorBalanced := by
  simp [isColorBalanced_iff, edgeCount_pullback_iso]

end Fintype

end ColorBalanced

end EdgeLabeling

namespace TopEdgeLabeling

open scoped SimpleGraph.EdgeLabeling

/-- On a complete graph of order `2 * n * k` with `k`-element palette `K` (`0 < k`), an edge
labeling `C : TopEdgeLabeling V K` is colour-balanced if and only if every colour appears on
`n * (2 * n * k - 1)` edges. -/
theorem isColorBalanced_iff_forall_edgeCount_eq {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (C : TopEdgeLabeling V K) {n k : ℕ}
    (hV : Fintype.card V = 2 * n * k) (hK : Fintype.card K = k) (hk : 0 < k) :
    C.IsColorBalanced ↔ ∀ i : K, C.edgeCount i = n * (2 * n * k - 1) := by
  have hne : Nonempty K := Fintype.card_pos_iff.mp (hK ▸ hk)
  have hedge : #(⊤ : SimpleGraph V).edgeFinset = k * (n * (2 * n * k - 1)) := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV, Nat.choose_two_right]
    have hmul : 2 * n * k * (2 * n * k - 1) = 2 * (k * (n * (2 * n * k - 1))) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ two_pos]
  rw [EdgeLabeling.isColorBalanced_iff_forall_card_mul_edgeCount_eq, hK, hedge]
  refine forall_congr' fun i ↦ ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hk h, fun h ↦ ?_⟩
  rw [h]

end TopEdgeLabeling

namespace EdgeLabeling

/-! ### 3. Matching Discrepancy -/

section MatchingDiscrepancy

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  [Fintype V] [DecidableRel G.Adj]

/-- Colour discrepancy `∑ i : K, |m_i(M) - n|` of a subgraph `M : G.Subgraph` relative to target
count `n` per colour under `C : G.EdgeLabeling K`. -/
def matchingDiscrepancy [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (n : ℕ) : ℕ :=
  ∑ i : K, Int.natAbs ((C.subgraphEdgeCount M i : ℤ) - n)

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.matchingDiscrepancy`. -/
theorem matchingDiscrepancy_def [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (n : ℕ) :
    C.matchingDiscrepancy M n = ∑ i : K, Int.natAbs ((C.subgraphEdgeCount M i : ℤ) - n) := by rfl

/-- `SimpleGraph.EdgeLabeling.matchingDiscrepancy` is independent of the choice of
`DecidableRel M.Adj` instance. -/
theorem matchingDiscrepancy_congr_decidable [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) (d₁ d₂ : DecidableRel M.Adj) (n : ℕ) :
    @matchingDiscrepancy V K G _ _ _ _ C M d₁ n =
      @matchingDiscrepancy V K G _ _ _ _ C M d₂ n := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- Integer cast of `C.matchingDiscrepancy M n` as a sum of `ℤ`-valued absolute differences. -/
theorem matchingDiscrepancy_cast_int [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (n : ℕ) :
    (C.matchingDiscrepancy M n : ℤ) = ∑ i : K, |(C.subgraphEdgeCount M i : ℤ) - n| := by
  rw [matchingDiscrepancy_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.natCast_natAbs]

/-- Real cast of `C.matchingDiscrepancy M n` as a sum of `ℝ`-valued absolute differences. -/
theorem matchingDiscrepancy_cast_real [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (n : ℕ) :
    (C.matchingDiscrepancy M n : ℝ) = ∑ i : K, |(C.subgraphEdgeCount M i : ℝ) - n| := by
  rw [← Int.cast_natCast (R := ℝ), matchingDiscrepancy_cast_int, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_abs]
  push_cast
  rfl

/-- `C.matchingDiscrepancy M n = 0` iff every label occurs `n` times in `M`. -/
@[simp, grind =] theorem matchingDiscrepancy_eq_zero_iff [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (n : ℕ) :
    C.matchingDiscrepancy M n = 0 ↔ ∀ i : K, C.subgraphEdgeCount M i = n := by
  rw [matchingDiscrepancy_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, Int.natAbs_eq_zero]
  refine forall_congr' fun i ↦ ?_
  omega

/-- Uniform `ℤ`-absolute-deviation bound for `matchingDiscrepancy`. -/
theorem matchingDiscrepancy_le_of_forall_abs_le [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] {n b : ℕ}
    (h : ∀ i : K, |(C.subgraphEdgeCount M i : ℤ) - n| ≤ b) :
    C.matchingDiscrepancy M n ≤ Fintype.card K * b := by
  rw [matchingDiscrepancy_def]
  calc ∑ i : K, Int.natAbs ((C.subgraphEdgeCount M i : ℤ) - n)
      ≤ ∑ _i : K, b := Finset.sum_le_sum fun i _ ↦ by
        have hi := h i
        rw [← Int.natCast_natAbs] at hi
        exact Int.ofNat_le.mp hi
    _ = Fintype.card K * b := by simp [Finset.sum_const]

/-- Uniform `Int.natAbs` bound for `matchingDiscrepancy`. -/
theorem matchingDiscrepancy_le_of_forall_natAbs_le [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] {n b : ℕ}
    (h : ∀ i : K, Int.natAbs ((C.subgraphEdgeCount M i : ℤ) - n) ≤ b) :
    C.matchingDiscrepancy M n ≤ Fintype.card K * b :=
  C.matchingDiscrepancy_le_of_forall_abs_le M fun i ↦ by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (h i)

/-- Uniform `ℝ`-absolute-deviation bound for `(C.matchingDiscrepancy M n : ℝ)`. -/
theorem matchingDiscrepancy_cast_real_le_of_forall_abs_le [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] {n : ℕ} {b : ℝ}
    (h : ∀ i : K, |(C.subgraphEdgeCount M i : ℝ) - n| ≤ b) :
    (C.matchingDiscrepancy M n : ℝ) ≤ Fintype.card K * b := by
  rw [matchingDiscrepancy_cast_real]
  calc ∑ i : K, |(C.subgraphEdgeCount M i : ℝ) - n|
      ≤ ∑ _i : K, b := Finset.sum_le_sum fun i _ ↦ h i
    _ = Fintype.card K * b := by simp [Finset.sum_const]

/-- Reindexing labels along an equivalence preserves `matchingDiscrepancy`. -/
@[simp, grind =] theorem matchingDiscrepancy_compRight_equiv [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj]
    (e : K ≃ K') (n : ℕ) :
    (C.compRight e).matchingDiscrepancy M n = C.matchingDiscrepancy M n := by
  simp only [matchingDiscrepancy_def, subgraphEdgeCount_compRight_equiv]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Pulling an edge labeling and subgraph back along a graph isomorphism preserves
`matchingDiscrepancy`. -/
@[simp, grind =] theorem matchingDiscrepancy_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    [Fintype K] [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') (M' : G'.Subgraph)
    [DecidableRel M'.Adj] (n : ℕ) :
    (C.pullback φ.toHom).matchingDiscrepancy (M'.comap φ.toHom) n = C.matchingDiscrepancy M' n := by
  simp [matchingDiscrepancy_def]

/-- Transporting a subgraph forward along a graph isomorphism preserves `matchingDiscrepancy`
against the pulled-back edge labeling. -/
theorem matchingDiscrepancy_pullback_iso_map [Fintype V'] [DecidableRel G'.Adj]
    [Fintype K] [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') (M : G.Subgraph)
    [DecidableRel M.Adj] [DecidableRel (M.map φ.toHom).Adj] (n : ℕ) :
    (C.pullback φ.toHom).matchingDiscrepancy M n = C.matchingDiscrepancy (M.map φ.toHom) n := by
  simp [matchingDiscrepancy_def, subgraphEdgeCount_pullback_iso_map]

/-- On the empty subgraph `⊥`, `matchingDiscrepancy` equals `Fintype.card K * n`. -/
@[simp, grind =] theorem matchingDiscrepancy_bot [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (n : ℕ) : C.matchingDiscrepancy ⊥ n = Fintype.card K * n := by
  simp [matchingDiscrepancy_def]

/-- For a `1`-colour palette (`Fintype.card K = 1`), any perfect matching `M` on `2 * n` vertices
has colour discrepancy `0`. -/
theorem matchingDiscrepancy_eq_zero_of_card_one [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) {M : G.Subgraph} [DecidableRel M.Adj] {n : ℕ}
    (hV : Fintype.card V = 2 * n) (hK : Fintype.card K = 1) (hM : M.IsPerfectMatching) :
    C.matchingDiscrepancy M n = 0 := by
  rw [matchingDiscrepancy_eq_zero_iff]
  intro i
  have hsum := sum_subgraphEdgeCount_eq_card_edgeFinset C M
  have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
  rw [hV] at hcard
  have hedge : #M.spanningCoe.edgeFinset = n := by omega
  have heq : ∑ j : K, C.subgraphEdgeCount M j = C.subgraphEdgeCount M i := by
    have huniq : ∀ j : K, j = i := by
      intro j
      exact Fintype.card_le_one_iff_subsingleton.mp hK.le |>.elim j i
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      exact absurd (huniq j) hj
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  omega

end MatchingDiscrepancy

/-! ### 4. Quadratic Matching Weights -/

section MatchingWeights

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  [Fintype V] [DecidableRel G.Adj]

/-- Colour-class weight `C.subgraphEdgeCount M (C e)` of an edge `e : G.edgeSet` relative to
`M : G.Subgraph`. -/
def matchingEdgeWeight [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (e : G.edgeSet) : ℕ :=
  C.subgraphEdgeCount M (C e)

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.matchingEdgeWeight`. -/
theorem matchingEdgeWeight_def [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (e : G.edgeSet) :
    C.matchingEdgeWeight M e = C.subgraphEdgeCount M (C e) := by rfl

/-- Reindexing labels along an equivalence preserves `matchingEdgeWeight`. -/
@[simp, grind =] theorem matchingEdgeWeight_compRight_equiv [DecidableEq K] [DecidableEq K']
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (e' : K ≃ K')
    (e : G.edgeSet) :
    (C.compRight e').matchingEdgeWeight M e = C.matchingEdgeWeight M e := by
  simp [matchingEdgeWeight_def]

/-- Pulling an edge labeling and subgraph back along a graph isomorphism preserves
`matchingEdgeWeight`. -/
@[simp, grind =] theorem matchingEdgeWeight_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') (M' : G'.Subgraph)
    [DecidableRel M'.Adj] (e : G.edgeSet) :
    (C.pullback φ.toHom).matchingEdgeWeight (M'.comap φ.toHom) e =
      C.matchingEdgeWeight M' (φ.mapEdgeSet e) := by
  simp [matchingEdgeWeight_def]

/-- On the empty subgraph `⊥`, every edge has matching weight `0`. -/
@[simp, grind =] theorem matchingEdgeWeight_bot [DecidableEq K] (C : G.EdgeLabeling K)
    (e : G.edgeSet) : C.matchingEdgeWeight ⊥ e = 0 := by
  simp [matchingEdgeWeight_def]

/-- Total matching edge weight `∑ e ∈ S, C.matchingEdgeWeight M e` over a finset `S` of edges. -/
def matchingEdgeWeightSum [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (S : Finset G.edgeSet) : ℕ :=
  ∑ e ∈ S, C.matchingEdgeWeight M e

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.matchingEdgeWeightSum`. -/
theorem matchingEdgeWeightSum_def [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (S : Finset G.edgeSet) :
    C.matchingEdgeWeightSum M S = ∑ e ∈ S, C.matchingEdgeWeight M e := by rfl

/-- Matching edge-weight sum over the empty edge finset is `0`. -/
@[simp, grind =] theorem matchingEdgeWeightSum_empty [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] : C.matchingEdgeWeightSum M ∅ = 0 := by
  simp [matchingEdgeWeightSum_def]

/-- Matching edge-weight sum over a singleton `{e}` equals `C.matchingEdgeWeight M e`. -/
@[simp, grind =] theorem matchingEdgeWeightSum_singleton [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] (e : G.edgeSet) :
    C.matchingEdgeWeightSum M {e} = C.matchingEdgeWeight M e := by
  simp [matchingEdgeWeightSum_def]

/-- Additivity of `matchingEdgeWeightSum` over disjoint union. -/
theorem matchingEdgeWeightSum_disjUnion [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] {S T : Finset G.edgeSet} (h : Disjoint S T) :
    C.matchingEdgeWeightSum M (S.disjUnion T h) =
      C.matchingEdgeWeightSum M S + C.matchingEdgeWeightSum M T := by
  simp [matchingEdgeWeightSum_def, Finset.sum_disjUnion]

/-- Insertion formula for `matchingEdgeWeightSum`. -/
theorem matchingEdgeWeightSum_insert [DecidableEq K] [DecidableEq G.edgeSet]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] {S : Finset G.edgeSet}
    {e : G.edgeSet} (he : e ∉ S) :
    C.matchingEdgeWeightSum M (insert e S) =
      C.matchingEdgeWeight M e + C.matchingEdgeWeightSum M S := by
  simp [matchingEdgeWeightSum_def, Finset.sum_insert he]

/-- Fiberwise expansion of `C.matchingEdgeWeightSum M S` by edge colour. -/
theorem matchingEdgeWeightSum_eq_sum_fiberwise [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (S : Finset G.edgeSet)
    [∀ i : K, DecidablePred fun e : G.edgeSet ↦ C e = i] :
    C.matchingEdgeWeightSum M S =
      ∑ i : K, #{e ∈ S | C e = i} * C.subgraphEdgeCount M i := by
  rw [matchingEdgeWeightSum_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset K))
    (g := fun e ↦ C e) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  trans ∑ _e ∈ S.filter (fun e ↦ C e = k), C.subgraphEdgeCount M k
  · refine Finset.sum_congr (by ext; simp) fun e he ↦ ?_
    rw [matchingEdgeWeight_def, (Finset.mem_filter.mp he).2]
  · simp [Finset.sum_const]

/-- Reindexing labels along an equivalence preserves `matchingEdgeWeightSum`. -/
@[simp, grind =] theorem matchingEdgeWeightSum_compRight_equiv [DecidableEq K] [DecidableEq K']
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (e' : K ≃ K')
    (S : Finset G.edgeSet) :
    (C.compRight e').matchingEdgeWeightSum M S = C.matchingEdgeWeightSum M S := by
  simp [matchingEdgeWeightSum_def]

/-- Quadratic weight sum `∑ e ∈ E(M), w_M(e)` of a subgraph `M` under `C`. -/
def matchingWeightSqSum [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] : ℕ :=
  ∑ e : G.edgeSet, if (e : Sym2 V) ∈ M.edgeSet then C.matchingEdgeWeight M e else 0

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.matchingWeightSqSum`. -/
theorem matchingWeightSqSum_def [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] :
    C.matchingWeightSqSum M =
      ∑ e : G.edgeSet, if (e : Sym2 V) ∈ M.edgeSet then C.matchingEdgeWeight M e else 0 := by rfl

/-- `SimpleGraph.EdgeLabeling.matchingWeightSqSum` is independent of the choice of
`DecidableRel M.Adj` instance. -/
theorem matchingWeightSqSum_congr_decidable [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) (d₁ d₂ : DecidableRel M.Adj) :
    @matchingWeightSqSum V K G _ _ _ C M d₁ = @matchingWeightSqSum V K G _ _ _ C M d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- `C.matchingWeightSqSum M` equals `C.matchingEdgeWeightSum M` on the filter of edges in `M`. -/
theorem matchingWeightSqSum_eq_matchingEdgeWeightSum_filter [DecidableEq K]
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj]
    [DecidablePred fun e : G.edgeSet ↦ (e : Sym2 V) ∈ M.edgeSet] :
    C.matchingWeightSqSum M =
      C.matchingEdgeWeightSum M {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet} := by
  rw [matchingWeightSqSum_def, matchingEdgeWeightSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : (e : Sym2 V) ∈ M.edgeSet <;> simp [he]

/-- Quadratic identity `C.matchingWeightSqSum M = ∑ i : K, (C.subgraphEdgeCount M i) ^ 2`. -/
theorem matchingWeightSqSum_eq_sum_sq [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K)
    (M : G.Subgraph) [DecidableRel M.Adj] :
    C.matchingWeightSqSum M = ∑ i : K, (C.subgraphEdgeCount M i) ^ 2 := by
  classical
  rw [matchingWeightSqSum_eq_matchingEdgeWeightSum_filter, matchingEdgeWeightSum_eq_sum_fiberwise]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilter : #{e ∈ {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet} | C e = i} =
      #{e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet ∧ C e = i} := by
    congr 1
    ext e
    simp [Finset.mem_filter]
  rw [hfilter, ← subgraphEdgeCount_eq_card_filter_edgeSet C M i, sq]

/-- Reindexing labels along an equivalence preserves `matchingWeightSqSum`. -/
@[simp, grind =] theorem matchingWeightSqSum_compRight_equiv [DecidableEq K] [DecidableEq K']
    (C : G.EdgeLabeling K) (M : G.Subgraph) [DecidableRel M.Adj] (e' : K ≃ K') :
    (C.compRight e').matchingWeightSqSum M = C.matchingWeightSqSum M := by
  simp [matchingWeightSqSum_def]

/-- Pulling an edge labeling and subgraph back along a graph isomorphism preserves
`matchingWeightSqSum`. -/
@[simp, grind =] theorem matchingWeightSqSum_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    [DecidableEq K] (C : G'.EdgeLabeling K) (φ : G ≃g G') (M' : G'.Subgraph)
    [DecidableRel M'.Adj] :
    (C.pullback φ.toHom).matchingWeightSqSum (M'.comap φ.toHom) = C.matchingWeightSqSum M' := by
  classical
  rw [matchingWeightSqSum_eq_matchingEdgeWeightSum_filter,
    matchingWeightSqSum_eq_matchingEdgeWeightSum_filter,
    matchingEdgeWeightSum_def, matchingEdgeWeightSum_def]
  refine Finset.sum_bij (fun e _ ↦ φ.mapEdgeSet e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ φ.mapEdgeSet.injective h) (fun e' he' ↦ ?_) (fun e _ ↦ ?_)
  · rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases e with ⟨e, heG⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hm := he.2
      change s(x, y) ∈ (M'.comap φ.toHom).edgeSet at hm
      rw [Subgraph.mem_edgeSet, Subgraph.comap_adj] at hm
      change s(φ x, φ y) ∈ M'.edgeSet
      rw [Subgraph.mem_edgeSet]
      exact hm.2
  · rw [Finset.mem_filter] at he'
    refine ⟨φ.symm.mapEdgeSet e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rcases e' with ⟨e', he'G⟩
      induction e' using Sym2.inductionOn with
      | _ x y =>
        have hm := he'.2
        change s(x, y) ∈ M'.edgeSet at hm
        change s(φ.symm x, φ.symm y) ∈ (M'.comap φ.toHom).edgeSet
        rw [Subgraph.mem_edgeSet, Subgraph.comap_adj]
        simp only [RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, RelIso.apply_symm_apply]
        exact ⟨φ.symm.map_adj_iff.mpr he'G, hm⟩
    · rcases e' with ⟨e', he'G⟩
      apply Subtype.ext
      change Sym2.map φ (Sym2.map φ.symm e') = e'
      rw [Sym2.map_map]
      simp only [Function.comp_def, RelIso.apply_symm_apply]
      rw [Sym2.map_id']
      rfl
  · simp

/-- On the empty subgraph `⊥`, `matchingWeightSqSum` is `0`. -/
@[simp, grind =] theorem matchingWeightSqSum_bot [DecidableEq K] (C : G.EdgeLabeling K) :
    C.matchingWeightSqSum ⊥ = 0 := by
  simp [matchingWeightSqSum_def]

end MatchingWeights

/-! ### 5. The Pardey–Rautenbach Conjecture -/

section PardeyRautenbach

universe u v

/-- **Pardey–Rautenbach conjecture (2022).** There exists an absolute constant `C : ℕ` such that
for all positive integers `n` and `k`, every finite vertex type `V : Type u` of cardinality
`2 * k * n`, every finite colour palette `K : Type v` of cardinality `k`, and every colour-balanced
edge labeling `c : SimpleGraph.TopEdgeLabeling V K`, there exists a perfect matching `M` of
`(⊤ : SimpleGraph V)` with colour discrepancy `c.matchingDiscrepancy M n ≤ C * k ^ 2`.

Reference: J. Pardey and D. Rautenbach, *Almost color-balanced perfect matchings in
color-balanced complete graphs*, Discrete Math. 345 (2022), no. 2, 112701, Conjecture 1. -/
def PardeyRautenbachConjecture : Prop :=
  ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
    ∀ {V : Type u} {K : Type v} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K],
      Fintype.card V = 2 * k * n → Fintype.card K = k →
      ∀ c : TopEdgeLabeling V K, c.IsColorBalanced →
        ∃ M : (⊤ : SimpleGraph V).Subgraph,
          M.IsPerfectMatching ∧
            ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ C * k ^ 2

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`. -/
theorem pardeyRautenbachConjecture_def :
    PardeyRautenbachConjecture.{u, v} =
      (∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        ∀ {V : Type u} {K : Type v} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K],
          Fintype.card V = 2 * k * n → Fintype.card K = k →
          ∀ c : TopEdgeLabeling V K, c.IsColorBalanced →
            ∃ M : (⊤ : SimpleGraph V).Subgraph,
              M.IsPerfectMatching ∧
                ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ C * k ^ 2) := by
  rfl

/-- `PardeyRautenbachConjecture.{u, v}` is equivalent to its canonical `Fin (2 * k * n)` / `Fin k`
formulation. -/
theorem pardeyRautenbachConjecture_iff_fin :
    PardeyRautenbachConjecture.{u, v} ↔
      ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsColorBalanced →
          ∃ M : (⊤ : SimpleGraph (Fin (2 * k * n))).Subgraph,
            M.IsPerfectMatching ∧
              ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ C * k ^ 2 := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n k hn hk c hc ↦ ?_⟩
    let φ : (⊤ : SimpleGraph (ULift.{u} (Fin (2 * k * n)))) ≃g
        (⊤ : SimpleGraph (Fin (2 * k * n))) :=
      SimpleGraph.Iso.completeGraph Equiv.ulift
    let eK : Fin k ≃ ULift.{v} (Fin k) := Equiv.ulift.symm
    let c' : TopEdgeLabeling (ULift.{u} (Fin (2 * k * n))) (ULift.{v} (Fin k)) :=
      (EdgeLabeling.pullback c φ.toHom).compRight eK
    have hc' : c'.IsColorBalanced :=
      ((pullback_iso_isColorBalanced_iff c φ).mpr hc).compRight_equiv eK
    have hcardV : Fintype.card (ULift.{u} (Fin (2 * k * n))) = 2 * k * n := by simp
    have hcardK : Fintype.card (ULift.{v} (Fin k)) = k := by simp
    obtain ⟨M', hM'pm, hM'disc⟩ := hC n k hn hk hcardV hcardK c' hc'
    refine ⟨M'.comap φ.symm.toHom, hM'pm.comap_iso φ.symm, fun [DecidableRel _] ↦ ?_⟩
    have hd := @hM'disc (Classical.decRel M'.Adj)
    rw [← matchingDiscrepancy_pullback_iso c' φ.symm M' n] at hd
    have hc_eq : EdgeLabeling.pullback c' φ.symm.toHom = c.compRight eK := by
      ext x y h
      simp [c', φ]
    rw [hc_eq, matchingDiscrepancy_compRight_equiv] at hd
    rwa [matchingDiscrepancy_congr_decidable c (M'.comap φ.symm.toHom) _ _ n]
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n k hn hk V K _ _ _ _ hV hK c hc ↦ ?_⟩
    let eV : V ≃ Fin (2 * k * n) := Fintype.equivFinOfCardEq hV
    let eK : K ≃ Fin k := Fintype.equivFinOfCardEq hK
    let φ : (⊤ : SimpleGraph (Fin (2 * k * n))) ≃g (⊤ : SimpleGraph V) :=
      SimpleGraph.Iso.completeGraph eV.symm
    let c' : TopEdgeLabeling (Fin (2 * k * n)) (Fin k) :=
      (EdgeLabeling.pullback c φ.toHom).compRight eK
    have hc' : c'.IsColorBalanced :=
      ((pullback_iso_isColorBalanced_iff c φ).mpr hc).compRight_equiv eK
    obtain ⟨M', hM'pm, hM'disc⟩ := hC n k hn hk c' hc'
    refine ⟨M'.comap φ.symm.toHom, hM'pm.comap_iso φ.symm, fun [DecidableRel _] ↦ ?_⟩
    have hd := @hM'disc (Classical.decRel M'.Adj)
    rw [← matchingDiscrepancy_pullback_iso c' φ.symm M' n] at hd
    have hc_eq : EdgeLabeling.pullback c' φ.symm.toHom = c.compRight eK := by
      ext x y h
      simp [c', φ]
    rw [hc_eq, matchingDiscrepancy_compRight_equiv] at hd
    rwa [matchingDiscrepancy_congr_decidable c (M'.comap φ.symm.toHom) _ _ n]

/-- Real-constant formulation of `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`. -/
theorem pardeyRautenbachConjecture_iff_real :
    PardeyRautenbachConjecture.{u, v} ↔
      ∃ C : ℝ, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        ∀ {V : Type u} {K : Type v} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K],
          Fintype.card V = 2 * k * n → Fintype.card K = k →
          ∀ c : TopEdgeLabeling V K, c.IsColorBalanced →
            ∃ M : (⊤ : SimpleGraph V).Subgraph,
              M.IsPerfectMatching ∧
                ∀ [DecidableRel M.Adj], (c.matchingDiscrepancy M n : ℝ) ≤ C * (k : ℝ) ^ 2 := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n k hn hk V K _ _ _ _ hV hK c hc ↦ ?_⟩
    obtain ⟨M, hM, hdisc⟩ := hC n k hn hk hV hK c hc
    refine ⟨M, hM, fun [DecidableRel _] ↦ ?_⟩
    exact_mod_cast hdisc
  · rintro ⟨C, hC⟩
    refine ⟨Nat.ceil (max C 0), fun n k hn hk V K _ _ _ _ hV hK c hc ↦ ?_⟩
    obtain ⟨M, hM, hdisc⟩ := hC n k hn hk hV hK c hc
    refine ⟨M, hM, fun [DecidableRel _] ↦ ?_⟩
    have hreal : (c.matchingDiscrepancy M n : ℝ) ≤ ((Nat.ceil (max C 0) * k ^ 2 : ℕ) : ℝ) := by
      calc (c.matchingDiscrepancy M n : ℝ)
          ≤ C * (k : ℝ) ^ 2 := hdisc
        _ ≤ max C 0 * (k : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
        _ ≤ (Nat.ceil (max C 0) : ℝ) * (k : ℝ) ^ 2 := by gcongr; exact Nat.le_ceil _
        _ = ((Nat.ceil (max C 0) * k ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hreal

end PardeyRautenbach

end EdgeLabeling

/-! ### 6. `[Nontrivial]` Positive, Negative, and Obstruction Witnesses -/

section Witnesses

open scoped SimpleGraph.EdgeLabeling

/-- Balanced `2`-colouring of `K_4`: edges incident to vertex `0` receive colour `0` (`3` edges),
and edges inside `{1, 2, 3}` receive colour `1` (`3` edges). -/
def k4BalancedLabeling : TopEdgeLabeling (Fin 4) (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if u = 0 ∨ v = 0 then 0 else 1)
    (fun u v _ ↦ by simp [or_comm])

/-- Evaluation of `k4BalancedLabeling` on an edge `{u, v}`. -/
@[simp] theorem k4BalancedLabeling_get {u v : Fin 4} (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    k4BalancedLabeling.get u v h = if u = 0 ∨ v = 0 then 0 else 1 := by rfl

/-- Partner involution on `Fin 4` defining `{0, 1}, {2, 3}`. -/
def k4Partner (u : Fin 4) : Fin 4 :=
  if u = 0 then 1 else if u = 1 then 0 else if u = 2 then 3 else 2

/-- Perfect matching `{0, 1}, {2, 3}` of `K_4`. -/
def k4BalancedMatching : (⊤ : SimpleGraph (Fin 4)).Subgraph where
  verts := Set.univ
  Adj u v := k4Partner u = v
  adj_sub {u v} h := by fin_cases u <;> fin_cases v <;> revert h <;> decide
  edge_vert _ := Set.mem_univ _
  symm.symm u v h := by fin_cases u <;> fin_cases v <;> simp_all [k4Partner]

/-- Decidability of adjacency in `k4BalancedMatching`. -/
instance instDecidableRelK4BalancedMatchingAdj : DecidableRel k4BalancedMatching.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (k4Partner u = v))

/-- Positive `[Nontrivial]` witness on `K_4`: `k4BalancedLabeling` is colour-balanced (`3` edges
per colour) and `k4BalancedMatching` is a colour-balanced perfect matching with discrepancy `0`. -/
theorem witness_k4_colorBalanced_perfectMatching :
    Nontrivial (Fin 4) ∧ k4BalancedLabeling.IsColorBalanced ∧
      (∀ i : Fin 2, k4BalancedLabeling.edgeCount i = 3) ∧
      k4BalancedMatching.IsPerfectMatching ∧
      k4BalancedLabeling.matchingDiscrepancy k4BalancedMatching 1 = 0 ∧
      k4BalancedLabeling.matchingWeightSqSum k4BalancedMatching = 2 := by
  have he : ∀ i : Fin 2, k4BalancedLabeling.edgeCount i = 3 := by
    intro i
    rw [EdgeLabeling.edgeCount_def]
    fin_cases i <;> decide
  have hbal : k4BalancedLabeling.IsColorBalanced :=
    (EdgeLabeling.isColorBalanced_iff _).mpr fun i j ↦ (he i).trans (he j).symm
  have hpm : k4BalancedMatching.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v <;> exact ⟨_, rfl, fun w (hw : k4Partner _ = w) ↦ hw.symm⟩
  have hdisc : k4BalancedLabeling.matchingDiscrepancy k4BalancedMatching 1 = 0 := by
    rw [EdgeLabeling.matchingDiscrepancy_eq_zero_iff]
    intro i
    rw [EdgeLabeling.subgraphEdgeCount_def]
    fin_cases i <;> decide
  have hsq : k4BalancedLabeling.matchingWeightSqSum k4BalancedMatching = 2 := by
    rw [EdgeLabeling.matchingWeightSqSum_eq_sum_sq]
    have hs : ∀ i : Fin 2, k4BalancedLabeling.subgraphEdgeCount k4BalancedMatching i = 1 :=
      (EdgeLabeling.matchingDiscrepancy_eq_zero_iff _ _ _).mp hdisc
    simp [hs]
  exact ⟨inferInstance, hbal, he, hpm, hdisc, hsq⟩

/-- Unbalanced `2`-colouring of `K_4`: edge `{0, 1}` receives colour `1` and all other `5` edges
receive colour `0`. -/
def k4UnbalancedLabeling : TopEdgeLabeling (Fin 4) (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if min u v = 0 ∧ max u v = 1 then 1 else 0)
    (fun u v _ ↦ by simp [min_comm, max_comm])

/-- Evaluation of `k4UnbalancedLabeling` on an edge `{u, v}`. -/
@[simp] theorem k4UnbalancedLabeling_get {u v : Fin 4} (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    k4UnbalancedLabeling.get u v h = if min u v = 0 ∧ max u v = 1 then 1 else 0 := by rfl

/-- Negative `[Nontrivial]` witness on `K_4`: `k4UnbalancedLabeling` has `5` edges of colour `0`
and `1` edge of colour `1`, so it is not colour-balanced. -/
theorem witness_k4_not_isColorBalanced :
    Nontrivial (Fin 4) ∧ ¬ k4UnbalancedLabeling.IsColorBalanced ∧
      k4UnbalancedLabeling.edgeCount 0 = 5 ∧ k4UnbalancedLabeling.edgeCount 1 = 1 := by
  have h0 : k4UnbalancedLabeling.edgeCount 0 = 5 := by
    rw [EdgeLabeling.edgeCount_def]
    decide
  have h1 : k4UnbalancedLabeling.edgeCount 1 = 1 := by
    rw [EdgeLabeling.edgeCount_def]
    decide
  have hnot : ¬ k4UnbalancedLabeling.IsColorBalanced := fun h ↦ by
    have heq := h.edgeCount_eq 0 1
    omega
  exact ⟨inferInstance, hnot, h0, h1⟩

/-- Colour assignment underlying Pardey–Rautenbach's `K_6` obstruction. -/
def k6PardeyRautenbachColor (u v : Fin 6) : Fin 3 :=
  let a := min u v
  let b := max u v
  if b < 3 then 0
  else if a = 3 then 0
  else if b = 3 ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 5) then 1
  else 2

private lemma k6PardeyRautenbachColor_comm (u v : Fin 6) :
    k6PardeyRautenbachColor v u = k6PardeyRautenbachColor u v := by
  simp [k6PardeyRautenbachColor, min_comm, max_comm]

/-- Pardey–Rautenbach's 2022 colour-balanced `3`-colouring of `K_6` (`5` edges per colour):
- Colour `0`: `{0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}`;
- Colour `1`: `{0, 3}, {1, 3}, {2, 3}, {0, 4}, {4, 5}`;
- Colour `2`: `{0, 5}, {1, 4}, {1, 5}, {2, 4}, {2, 5}`. -/
def k6PardeyRautenbachLabeling : TopEdgeLabeling (Fin 6) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ k6PardeyRautenbachColor u v)
    (fun u v _ ↦ by simp [k6PardeyRautenbachColor, min_comm, max_comm])

/-- Evaluation of `k6PardeyRautenbachLabeling` on an edge `{u, v}`. -/
@[simp] theorem k6PardeyRautenbachLabeling_get {u v : Fin 6}
    (h : (⊤ : SimpleGraph (Fin 6)).Adj u v) :
    k6PardeyRautenbachLabeling.get u v h = k6PardeyRautenbachColor u v := by rfl

private lemma two_mul_subgraphEdgeCount_of_partner {V K : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K) (M : G.Subgraph)
    [DecidableRel M.Adj] (μ : V → V) (hμ : ∀ v w : V, M.Adj v w ↔ w = μ v) (i : K) :
    ∑ v : V, (if C.get v (μ v) (M.adj_sub ((hμ v (μ v)).mpr rfl)) = i then 1 else 0) =
      2 * C.subgraphEdgeCount M i := by
  classical
  rw [← EdgeLabeling.sum_degree_inf_labelGraph_eq_two_mul_subgraphEdgeCount C M i]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (M.spanningCoe ⊓ C.labelGraph i).neighborFinset v =
      if C.get v (μ v) (M.adj_sub ((hμ v (μ v)).mpr rfl)) = i then {μ v} else ∅ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj, hμ v w,
      EdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]
    split_ifs with hcol
    · rw [Finset.mem_singleton]
      exact ⟨fun ⟨hw, _⟩ ↦ hw,
        fun hw ↦ by subst hw; exact ⟨rfl, ⟨M.adj_sub ((hμ v (μ v)).mpr rfl), hcol⟩⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro rfl ⟨_, hcol'⟩
      exact hcol hcol'
  rw [hsub]
  split_ifs <;> simp

private lemma k6PardeyRautenbach_no_rainbow_perm :
    ∀ D : TauCeti.PerfectMatching (Fin 6),
      ¬ ((∑ v : Fin 6, if k6PardeyRautenbachColor v (D.val v) = 0 then 1 else 0) = 2 ∧
         (∑ v : Fin 6, if k6PardeyRautenbachColor v (D.val v) = 1 then 1 else 0) = 2) := by
  decide

/-- Pardey–Rautenbach's 2022 `K_6` obstruction witness: `k6PardeyRautenbachLabeling` is a
colour-balanced `3`-colouring of `K_6` (`5` edges of each colour), yet every perfect matching `M`
of `K_6` has matching discrepancy at least `2` relative to target `n = 1`. -/
theorem witness_k6_pardeyRautenbach_obstruction :
    Nontrivial (Fin 6) ∧ k6PardeyRautenbachLabeling.IsColorBalanced ∧
      (∀ i : Fin 3, k6PardeyRautenbachLabeling.edgeCount i = 5) ∧
      ∀ (M : (⊤ : SimpleGraph (Fin 6)).Subgraph) [DecidableRel M.Adj],
        M.IsPerfectMatching → 2 ≤ k6PardeyRautenbachLabeling.matchingDiscrepancy M 1 := by
  have he : ∀ i : Fin 3, k6PardeyRautenbachLabeling.edgeCount i = 5 := by
    intro i
    rw [EdgeLabeling.edgeCount_def]
    fin_cases i <;> decide
  have hbal : k6PardeyRautenbachLabeling.IsColorBalanced :=
    (EdgeLabeling.isColorBalanced_iff _).mpr fun i j ↦ (he i).trans (he j).symm
  refine ⟨inferInstance, hbal, he, fun M _ hM ↦ ?_⟩
  have hM' := Subgraph.isPerfectMatching_iff.mp hM
  let μ : Fin 6 → Fin 6 := fun v ↦ (hM' v).choose
  have hμ : ∀ v w : Fin 6, M.Adj v w ↔ w = μ v := fun v w ↦
    ⟨fun h ↦ (hM' v).choose_spec.2 w h, fun h ↦ h ▸ (hM' v).choose_spec.1⟩
  have hinv : Function.Involutive μ := fun v ↦
    ((hμ (μ v) v).mp ((hμ v (μ v)).mpr rfl).symm).symm
  have hone : (⊤ : SimpleGraph (Fin 6)).IsOneFactor μ :=
    ⟨hinv, fun v ↦ M.adj_sub ((hμ v (μ v)).mpr rfl)⟩
  have hsum3 : k6PardeyRautenbachLabeling.subgraphEdgeCount M 0 +
      k6PardeyRautenbachLabeling.subgraphEdgeCount M 1 +
      k6PardeyRautenbachLabeling.subgraphEdgeCount M 2 = 3 := by
    have hsum := EdgeLabeling.sum_subgraphEdgeCount_eq_card_edgeFinset k6PardeyRautenbachLabeling M
    rw [Fin.sum_univ_three] at hsum
    have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
    rw [Fintype.card_fin] at hcard
    omega
  have hnot_all_one : ¬ (k6PardeyRautenbachLabeling.subgraphEdgeCount M 0 = 1 ∧
      k6PardeyRautenbachLabeling.subgraphEdgeCount M 1 = 1 ∧
      k6PardeyRautenbachLabeling.subgraphEdgeCount M 2 = 1) := by
    rintro ⟨hm0, hm1, -⟩
    have h2m0 := two_mul_subgraphEdgeCount_of_partner k6PardeyRautenbachLabeling M μ hμ 0
    have h2m1 := two_mul_subgraphEdgeCount_of_partner k6PardeyRautenbachLabeling M μ hμ 1
    simp only [k6PardeyRautenbachLabeling_get, hm0, hm1, mul_one] at h2m0 h2m1
    exact k6PardeyRautenbach_no_rainbow_perm hone.toTauCetiPerfectMatching ⟨h2m0, h2m1⟩
  rw [EdgeLabeling.matchingDiscrepancy_def, Fin.sum_univ_three]
  omega

/-- Constant `C = 0` cannot witness `PardeyRautenbachConjecture` (strictly balanced perfect
matchings do not always exist for `k = 3`, as shown by `k6PardeyRautenbachLabeling`). -/
theorem not_pardeyRautenbachConjecture_const_zero :
    ¬ (∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsColorBalanced →
        ∃ M : (⊤ : SimpleGraph (Fin (2 * k * n))).Subgraph,
          M.IsPerfectMatching ∧ ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ 0 * k ^ 2) := by
  intro h
  obtain ⟨_, hbal, -, hobs⟩ := witness_k6_pardeyRautenbach_obstruction
  obtain ⟨M, hM, hdisc⟩ := h 1 3 le_rfl (by decide) k6PardeyRautenbachLabeling hbal
  classical
  have h2 := hobs M hM
  have h0 := hdisc
  omega

end Witnesses

end SimpleGraph
