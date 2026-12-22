module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Edge-Disjoint Subgraph Decompositions and Walecki Cycle Decompositions

This module develops edge-disjoint `H`-decompositions of simple graphs
(`SimpleGraph.IsHDecomposition`, `SimpleGraph.HasExactHDecomposition`,
`SimpleGraph.HasHDecomposition`), degree-parity and edge-divisibility obstructions for cycle
decompositions, transitivity of vertex equivalences on `1`-factors of complete graphs together
with `1`-factorability after deleting an arbitrary `1`-factor, Walecki's Hamiltonian cycle
decompositions of odd complete graphs and of even complete graphs minus a `1`-factor, and
`4`-cycle decompositions of even complete graphs minus a `1`-factor.

## Main declarations

* `SimpleGraph.IsHDecomposition`, `SimpleGraph.HasExactHDecomposition`,
  `SimpleGraph.HasHDecomposition`, `SimpleGraph.IsHDecomposition.exists_spanning_iso`.
* `SimpleGraph.IsHDecomposition.card_edgeFinset_eq`,
  `SimpleGraph.HasExactHDecomposition.card_edgeFinset_eq`,
  `SimpleGraph.HasHDecomposition.card_edgeFinset_dvd`,
  `SimpleGraph.HasHDecomposition.even_degree_of_forall_even_degree`,
  `SimpleGraph.HasHDecomposition.cycleGraph_necessity`.
* `SimpleGraph.exists_equiv_map_eq_of_isKFactor_one`,
  `SimpleGraph.completeGraph_sdiff_iso_of_isKFactor_one`,
  `SimpleGraph.completeGraph_sdiff_isKFactorable_one`.
* `SimpleGraph.waleckiZigZag`, `SimpleGraph.bijective_waleckiZigZag`,
  `SimpleGraph.waleckiZigZagEquiv`, `SimpleGraph.walecki_odd_cycle_decomposition`,
  `SimpleGraph.walecki_odd_hasHDecomposition`, `SimpleGraph.walecki_even_cycle_decomposition`,
  `SimpleGraph.walecki_even_hasHDecomposition`, `SimpleGraph.even_four_cycle_decomposition`.
* Concrete witnesses on `Fin 4`, `Fin 5`, and `Fin 6`.

## References

* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Decomposition

variable {V V' W W' ι ι' : Type*}

/-- An `ι`-indexed family `B : ι → G.Subgraph` is an **`H`-decomposition** of `G` if each piece
`(B i).coe` is isomorphic to `H`, the spanning projections `(B i).spanningCoe` are pairwise
edge-disjoint, and their supremum equals `G`. -/
def IsHDecomposition (G : SimpleGraph V) (H : SimpleGraph W) (B : ι → G.Subgraph) : Prop :=
  (∀ i, Nonempty ((B i).coe ≃g H)) ∧
    Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe) ∧
    (⨆ i, (B i).spanningCoe) = G

/-- Definitional expansion of `SimpleGraph.IsHDecomposition`. -/
theorem isHDecomposition_def (G : SimpleGraph V) (H : SimpleGraph W) (B : ι → G.Subgraph) :
    G.IsHDecomposition H B = ((∀ i, Nonempty ((B i).coe ≃g H)) ∧
      Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe) ∧
      (⨆ i, (B i).spanningCoe) = G) := by rfl

@[simp, grind =]
theorem isHDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W} {B : ι → G.Subgraph} :
    G.IsHDecomposition H B ↔ (∀ i, Nonempty ((B i).coe ≃g H)) ∧
      Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe) ∧
      (⨆ i, (B i).spanningCoe) = G := by rfl

/-- Each piece `(B i).coe` of an `H`-decomposition is isomorphic to `H`. -/
theorem IsHDecomposition.iso {G : SimpleGraph V} {H : SimpleGraph W} {B : ι → G.Subgraph}
    (hB : G.IsHDecomposition H B) (i : ι) : Nonempty ((B i).coe ≃g H) := hB.1 i

/-- Distinct pieces of an `H`-decomposition have edge-disjoint spanning projections. -/
theorem IsHDecomposition.pairwise_disjoint {G : SimpleGraph V} {H : SimpleGraph W}
    {B : ι → G.Subgraph} (hB : G.IsHDecomposition H B) :
    Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe) := hB.2.1

/-- The supremum of the spanning projections in an `H`-decomposition equals `G`. -/
theorem IsHDecomposition.iSup_eq {G : SimpleGraph V} {H : SimpleGraph W} {B : ι → G.Subgraph}
    (hB : G.IsHDecomposition H B) : (⨆ i, (B i).spanningCoe) = G := hB.2.2

/-- Reindexing an `H`-decomposition along an equivalence of index types. -/
theorem IsHDecomposition.comp_equiv {G : SimpleGraph V} {H : SimpleGraph W} {B : ι → G.Subgraph}
    (hB : G.IsHDecomposition H B) (e : ι' ≃ ι) : G.IsHDecomposition H (B ∘ e) :=
  ⟨fun i ↦ hB.iso (e i), fun _ _ hij ↦ hB.pairwise_disjoint (e.injective.ne hij),
    (e.iSup_comp (g := fun i ↦ (B i).spanningCoe)).trans hB.iSup_eq⟩

private lemma spanningCoe_map_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    (eG : G ≃g G') (K : G.Subgraph) :
    (K.map eG.toHom).spanningCoe = K.spanningCoe.map eG.toEquiv.toEmbedding := by
  ext x y
  have lhs : (K.map eG.toHom).spanningCoe.Adj x y ↔ ∃ a b, K.Adj a b ∧ eG a = x ∧ eG b = y :=
    Iff.rfl
  rw [lhs, K.spanningCoe.map_adj eG.toEquiv.toEmbedding x y]; rfl

/-- Transporting an `H`-decomposition along graph isomorphisms `eG : G ≃g G'` and `eH : H ≃g H'`. -/
theorem IsHDecomposition.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} {B : ι → G.Subgraph}
    (hB : G.IsHDecomposition H B) (eG : G ≃g G') (eH : H ≃g H') :
    G'.IsHDecomposition H' (fun i ↦ (B i).map eG.toHom) := by
  refine ⟨fun i ↦ let ⟨ei⟩ := hB.iso i
    ⟨(eG.toCopy.isoSubgraphMap (B i)).symm.trans (ei.trans eH)⟩, fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [spanningCoe_map_iso, spanningCoe_map_iso, ← disjoint_edgeSet, edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective eG.injective)
      (disjoint_edgeSet.mpr (hB.pairwise_disjoint hij))
  · ext x y
    obtain ⟨u, rfl⟩ := eG.surjective x
    obtain ⟨v, rfl⟩ := eG.surjective y
    have hG : (⨆ i, (B i).spanningCoe).Adj u v ↔ G.Adj u v := by rw [hB.iSup_eq]
    rw [iSup_adj, eG.map_adj_iff, ← hG, iSup_adj]
    exact exists_congr fun i ↦ by
      rw [spanningCoe_map_iso]; exact map_adj_apply (f := eG.toEquiv.toEmbedding)

private lemma spanningCoe_copy_toSubgraph {G : SimpleGraph V} {H : SimpleGraph W}
    (c : Copy H G) : c.toSubgraph.spanningCoe = H.map c.toEmbedding := by
  ext u v
  simp only [Copy.toSubgraph, Subgraph.spanningCoe_adj, Subgraph.map_adj, Subgraph.top_adj,
    Relation.Map, Copy.coe_toHom]
  exact (H.map_adj c.toEmbedding u v).symm

/-- Constructing an `H`-decomposition from injective homomorphisms `c : ι → Copy H G` whose edge
images partition the edges of `G`. -/
theorem IsHDecomposition.of_copy {G : SimpleGraph V} {H : SimpleGraph W} (c : ι → Copy H G)
    (hdisj : Pairwise fun i j ↦ Disjoint (H.map (c i).toEmbedding) (H.map (c j).toEmbedding))
    (hcov : ∀ ⦃u v : V⦄, G.Adj u v → (∃ i : ι, (H.map (c i).toEmbedding).Adj u v)) :
    G.IsHDecomposition H (fun i ↦ (c i).toSubgraph) := by
  refine ⟨fun i ↦ ⟨(c i).isoToSubgraph.symm⟩, fun i j hij ↦ ?_,
    le_antisymm (iSup_le fun i ↦ (c i).toSubgraph.spanningCoe_le) fun u v huv ↦ ?_⟩
  · dsimp only; rw [spanningCoe_copy_toSubgraph, spanningCoe_copy_toSubgraph]; exact hdisj hij
  · obtain ⟨i, hi⟩ := hcov huv
    exact iSup_adj.mpr ⟨i, by rwa [spanningCoe_copy_toSubgraph]⟩

/-- A simple graph `G` admits an **exact `k`-piece `H`-decomposition** if it admits an
`H`-decomposition indexed by `Fin k`. -/
def HasExactHDecomposition (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ B : Fin k → G.Subgraph, G.IsHDecomposition H B

/-- Definitional expansion of `SimpleGraph.HasExactHDecomposition`. -/
theorem hasExactHDecomposition_def (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    G.HasExactHDecomposition H k = ∃ B : Fin k → G.Subgraph, G.IsHDecomposition H B := by rfl

@[simp, grind =]
theorem hasExactHDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    G.HasExactHDecomposition H k ↔ ∃ B : Fin k → G.Subgraph, G.IsHDecomposition H B := by rfl

/-- Any `Fintype`-indexed `H`-decomposition yields `HasExactHDecomposition` of size
`Fintype.card ι`. -/
theorem IsHDecomposition.hasExactHDecomposition [Fintype ι] {G : SimpleGraph V} {H : SimpleGraph W}
    {B : ι → G.Subgraph} (hB : G.IsHDecomposition H B) :
    G.HasExactHDecomposition H (Fintype.card ι) :=
  ⟨B ∘ (Fintype.equivFin ι).symm, hB.comp_equiv (Fintype.equivFin ι).symm⟩

/-- Transporting `HasExactHDecomposition` along `eG : G ≃g G'` and `eH : H ≃g H'`. -/
theorem HasExactHDecomposition.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} {k : ℕ}
    (h : G.HasExactHDecomposition H k) (eG : G ≃g G') (eH : H ≃g H') :
    G'.HasExactHDecomposition H' k := let ⟨_, hB⟩ := h; ⟨_, hB.congr eG eH⟩

/-- Graph isomorphisms preserve and reflect `HasExactHDecomposition`. -/
theorem Iso.hasExactHDecomposition_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {k : ℕ} (e : G ≃g G') :
    G.HasExactHDecomposition H k ↔ G'.HasExactHDecomposition H k :=
  ⟨fun h ↦ h.congr e Iso.refl, fun h ↦ h.congr e.symm Iso.refl⟩

/-- A simple graph `G` **admits an `H`-decomposition** if it admits a `k`-piece `H`-decomposition
for some natural number `k`. -/
def HasHDecomposition (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ k : ℕ, G.HasExactHDecomposition H k

/-- Definitional expansion of `SimpleGraph.HasHDecomposition`. -/
theorem hasHDecomposition_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasHDecomposition H = ∃ k : ℕ, G.HasExactHDecomposition H k := by rfl

@[simp, grind =]
theorem hasHDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.HasHDecomposition H ↔ ∃ k : ℕ, G.HasExactHDecomposition H k := by rfl

/-- An exact `k`-piece `H`-decomposition witnesses `HasHDecomposition`. -/
theorem HasExactHDecomposition.hasHDecomposition {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : G.HasExactHDecomposition H k) : G.HasHDecomposition H := ⟨k, h⟩

/-- Transporting `HasHDecomposition` along `eG : G ≃g G'` and `eH : H ≃g H'`. -/
theorem HasHDecomposition.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : G.HasHDecomposition H) (eG : G ≃g G') (eH : H ≃g H') :
    G'.HasHDecomposition H' := let ⟨k, hk⟩ := h; ⟨k, hk.congr eG eH⟩

/-- Graph isomorphisms preserve and reflect `HasHDecomposition`. -/
theorem Iso.hasHDecomposition_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') :
    G.HasHDecomposition H ↔ G'.HasHDecomposition H :=
  ⟨fun h ↦ h.congr e Iso.refl, fun h ↦ h.congr e.symm Iso.refl⟩

/-- The edgeless graph `⊥` admits a `0`-piece `H`-decomposition for every graph `H`. -/
theorem hasExactHDecomposition_bot_zero (V : Type*) (H : SimpleGraph W) :
    (⊥ : SimpleGraph V).HasExactHDecomposition H 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The edgeless graph `⊥` admits an `H`-decomposition for every graph `H`. -/
theorem hasHDecomposition_bot {V W : Type*} {H : SimpleGraph W} :
    (⊥ : SimpleGraph V).HasHDecomposition H := ⟨0, hasExactHDecomposition_bot_zero V H⟩

/-- When `Fintype.card V = Fintype.card W`, every subgraph `B i` in an `H`-decomposition of `G` is
spanning and `(B i).spanningCoe` is isomorphic to `H`. -/
theorem IsHDecomposition.exists_spanning_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {B : ι → G.Subgraph}
    (hB : G.IsHDecomposition H B) (hcard : Fintype.card V = Fintype.card W) (i : ι) :
    (B i).IsSpanning ∧ Nonempty ((B i).spanningCoe ≃g H) := by
  classical
  obtain ⟨ei⟩ := hB.iso i
  have hspan : (B i).IsSpanning := by
    rw [Subgraph.isSpanning_iff, ← Set.toFinset_eq_univ]
    apply Finset.eq_univ_of_card
    rw [Set.toFinset_card, Fintype.card_congr ei.toEquiv, hcard]
  exact ⟨hspan, ⟨((B i).spanningCoeEquivCoeOfSpanning hspan).trans ei⟩⟩

end Decomposition

section Necessity

variable {V W ι : Type*}

private lemma degree_spanningCoe_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel H.Adj] (K : G.Subgraph)
    [DecidablePred (· ∈ K.verts)] [DecidableRel K.spanningCoe.Adj] (e : K.coe ≃g H) (v : V) :
    K.spanningCoe.degree v = if hv : v ∈ K.verts then H.degree (e ⟨v, hv⟩) else 0 := by
  split_ifs with hv
  · refine (card_neighborSet_eq_degree _ _).symm.trans
      ((Fintype.card_congr ?_).trans (card_neighborSet_eq_degree _ _))
    exact
      { toFun := fun u ↦ let huv : K.Adj v u.val := u.property
          ⟨e ⟨u.val, K.edge_vert huv.symm⟩, e.map_adj_iff.mpr huv⟩
        invFun := fun w ↦ ⟨(e.symm w.val).val, by
          have hadj : K.coe.Adj ⟨v, hv⟩ (e.symm w.val) := by
              simpa using e.symm.map_adj_iff.mpr w.property
          exact hadj⟩
        left_inv := fun u ↦ by ext; simp
        right_inv := fun w ↦ by ext; simp }
  · rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun u hu ↦ hv (K.edge_vert ((K.spanningCoe.mem_neighborFinset v u).mp hu))

private lemma sum_degree_spanningCoe_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel H.Adj] (K : G.Subgraph)
    [DecidableRel K.spanningCoe.Adj] (e : K.coe ≃g H) :
    ∑ v : V, K.spanningCoe.degree v = 2 * H.edgeFinset.card := by
  classical
  simp_rw [degree_spanningCoe_of_iso K e]
  rw [← Finset.sum_subset (Finset.subset_univ K.verts.toFinset)
    (fun v _ hv ↦ by have hnot : v ∉ K.verts := fun h ↦ hv (Set.mem_toFinset.mpr h); simp [hnot])]
  have hbij : (∑ v ∈ K.verts.toFinset,
      if hv : v ∈ K.verts then H.degree (e ⟨v, hv⟩) else 0) = ∑ w : W, H.degree w :=
    Finset.sum_bij' (fun v hv ↦ e ⟨v, Set.mem_toFinset.mp hv⟩) (fun w _ ↦ (e.symm w).val)
      (fun _ _ ↦ Finset.mem_univ _) (fun w _ ↦ Set.mem_toFinset.mpr (e.symm w).property)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ hv ↦ by simp [Set.mem_toFinset.mp hv])
  rw [hbij, H.sum_degrees_eq_twice_card_edges]

private lemma degree_eq_sum_of_isHDecomposition [Fintype V] [Fintype ι] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} {B : ι → G.Subgraph}
    [∀ i, DecidableRel (B i).spanningCoe.Adj] (hB : G.IsHDecomposition H B) (v : V) :
    G.degree v = ∑ i : ι, (B i).spanningCoe.degree v := by
  classical
  have hfin : G.neighborFinset v =
      Finset.univ.biUnion fun i ↦ (B i).spanningCoe.neighborFinset v := by
    ext w
    have hG : (⨆ i, (B i).spanningCoe).Adj v w ↔ G.Adj v w := by rw [hB.iSup_eq]
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, ← hG, iSup_adj]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦
      Disjoint ((B i).spanningCoe.neighborFinset v) ((B j).spanningCoe.neighborFinset v) :=
    fun _ _ _ _ hij ↦ disjoint_neighborFinset_of_disjoint _ _ v (hB.pairwise_disjoint hij)
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_biUnion hdisj]
  simp_rw [card_neighborFinset_eq_degree]

/-- In any finite `H`-decomposition of `G` indexed by `ι`, the number of edges of `G` equals
`Fintype.card ι * H.edgeFinset.card`. -/
theorem IsHDecomposition.card_edgeFinset_eq [Fintype V] [Fintype W] [Fintype ι]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {B : ι → G.Subgraph} (hB : G.IsHDecomposition H B) :
    G.edgeFinset.card = Fintype.card ι * H.edgeFinset.card := by
  classical
  have h2 : 2 * G.edgeFinset.card = 2 * (Fintype.card ι * H.edgeFinset.card) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp_rw [degree_eq_sum_of_isHDecomposition hB]
    rw [Finset.sum_comm]
    have hp : ∀ i : ι, ∑ v : V, (B i).spanningCoe.degree v = 2 * H.edgeFinset.card :=
      fun i ↦ let ⟨ei⟩ := hB.iso i; sum_degree_spanningCoe_of_iso (B i) ei
    simp_rw [hp]; simp [Finset.sum_const, mul_left_comm]
  omega

/-- If `G` admits an exact `k`-piece `H`-decomposition, then
`G.edgeFinset.card = k * H.edgeFinset.card`. -/
theorem HasExactHDecomposition.card_edgeFinset_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} (h : G.HasExactHDecomposition H k) :
    G.edgeFinset.card = k * H.edgeFinset.card :=
  let ⟨_, hB⟩ := h; by simpa using hB.card_edgeFinset_eq

/-- If `G` admits an `H`-decomposition, then `H.edgeFinset.card` divides `G.edgeFinset.card`. -/
theorem HasHDecomposition.card_edgeFinset_dvd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.HasHDecomposition H) : H.edgeFinset.card ∣ G.edgeFinset.card :=
  let ⟨k, hk⟩ := h; ⟨k, by rw [hk.card_edgeFinset_eq, mul_comm]⟩

/-- If every vertex of `H` has even degree and `G` admits an `H`-decomposition, then every vertex
of `G` has even degree. -/
theorem HasHDecomposition.even_degree_of_forall_even_degree [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.HasHDecomposition H) (hH : ∀ w : W, Even (H.degree w)) (v : V) :
    Even (G.degree v) := by
  classical
  obtain ⟨k, B, hB⟩ := h
  rw [degree_eq_sum_of_isHDecomposition hB v, Nat.even_iff, Finset.sum_nat_mod]
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), (B i).spanningCoe.degree v % 2 = 0 := by
    intro i _
    obtain ⟨ei⟩ := hB.iso i
    rw [← Nat.even_iff, degree_spanningCoe_of_iso (B i) ei v]
    split_ifs <;> [exact hH _; exact Even.zero]
  rw [Finset.sum_eq_zero h0]; rfl

private lemma card_edgeFinset_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have h2 := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp_rw [cycleGraph_degree_three_le] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- Necessary conditions for a finite graph `G` to admit a decomposition into `m`-cycles (`3 ≤ m`):
`m` divides `G.edgeFinset.card` and every vertex of `G` has even degree. -/
theorem HasHDecomposition.cycleGraph_necessity [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m) (h : G.HasHDecomposition (cycleGraph m)) :
    m ∣ G.edgeFinset.card ∧ ∀ v : V, Even (G.degree v) := by
  refine ⟨?_, h.even_degree_of_forall_even_degree fun w ↦ ?_⟩
  · have hdvd := h.card_edgeFinset_dvd; rwa [card_edgeFinset_cycleGraph_of_three_le hm] at hdvd
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rw [cycleGraph_degree_three_le]; exact even_two

private theorem isHDecomposition_of_copy_cover [Fintype V] [Fintype W] [Fintype ι]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : ι → Copy H G)
    (hcov : ∀ ⦃u v : V⦄, G.Adj u v → ∃ i : ι, (H.map (c i).toEmbedding).Adj u v)
    (hdeg : 2 * (Fintype.card ι * H.edgeFinset.card) ≤ ∑ v : V, G.degree v) :
    G.IsHDecomposition H (fun i ↦ (c i).toSubgraph) := by
  classical
  refine IsHDecomposition.of_copy c (fun i j hij ↦ ?_) hcov
  let S : ι → V → Finset V := fun r v ↦ ((c r).toSubgraph.spanningCoe).neighborFinset v
  have hbi : ∀ v : V, G.neighborFinset v = Finset.univ.biUnion (fun r ↦ S r v) := fun v ↦ by
    ext w
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, S,
      spanningCoe_copy_toSubgraph]
    exact ⟨fun h ↦ hcov h, fun ⟨r, hr⟩ ↦ by
      rw [← spanningCoe_copy_toSubgraph] at hr; exact (c r).toSubgraph.spanningCoe_le hr⟩
  have hle : ∀ v : V, G.degree v ≤ ∑ r : ι, (S r v).card := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, hbi v]; exact Finset.card_biUnion_le
  have hsum_piece : ∑ v : V, ∑ r : ι, (S r v).card =
      2 * (Fintype.card ι * H.edgeFinset.card) := by
    rw [Finset.sum_comm]
    have hp : ∀ r : ι, ∑ v : V, (S r v).card = 2 * H.edgeFinset.card := fun r ↦ by
      simp_rw [S, card_neighborFinset_eq_degree]
      exact sum_degree_spanningCoe_of_iso (c r).toSubgraph (c r).isoToSubgraph.symm
    simp_rw [hp]; simp [Finset.sum_const, mul_left_comm]
  have heq_deg : ∀ v : V, G.degree v = ∑ r : ι, (S r v).card := by
    have hsum_eq : ∑ v : V, G.degree v = ∑ v : V, ∑ r : ι, (S r v).card :=
      le_antisymm (Finset.sum_le_sum fun v _ ↦ hle v) (hsum_piece.trans_le hdeg)
    exact fun v ↦ (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp hsum_eq v (Finset.mem_univ v)
  dsimp only; rw [SimpleGraph.disjoint_left]; intro v w hvi hvj
  rw [← spanningCoe_copy_toSubgraph] at hvi hvj
  have hmemi : w ∈ S i v := ((c i).toSubgraph.spanningCoe.mem_neighborFinset v w).mpr hvi
  have hmemj : w ∈ (Finset.univ.erase i).biUnion (fun r ↦ S r v) :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩,
      ((c j).toSubgraph.spanningCoe.mem_neighborFinset v w).mpr hvj⟩
  have hunion : Finset.univ.biUnion (fun r ↦ S r v) =
      S i v ∪ (Finset.univ.erase i).biUnion (fun r ↦ S r v) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.biUnion_insert]
  have hinter : 0 < (S i v ∩ (Finset.univ.erase i).biUnion (fun r ↦ S r v)).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hmemi, hmemj⟩⟩
  have hcard := Finset.card_union_add_card_inter (S i v)
    ((Finset.univ.erase i).biUnion (fun r ↦ S r v))
  have h2 : ((Finset.univ.erase i).biUnion (fun r ↦ S r v)).card ≤
      ∑ r ∈ Finset.univ.erase i, (S r v).card := Finset.card_biUnion_le
  have h3 := Finset.add_sum_erase Finset.univ (fun r ↦ (S r v).card) (Finset.mem_univ i)
  have h4 : (Finset.univ.biUnion (fun r ↦ S r v)).card = ∑ r : ι, (S r v).card := by
    rw [← hbi v, G.card_neighborFinset_eq_degree, heq_deg v]
  rw [hunion] at h4; omega

end Necessity

section OneFactorTransitivity

private theorem exists_equiv_fin_prod_bool_perfectMatching :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (D : TauCeti.PerfectMatching V),
      Fintype.card V = 2 * m →
      ∃ e : Fin m × Bool ≃ V, ∀ p : Fin m × Bool, D.val (e p) = e (p.1, !p.2)
  | 0, V, _, _, h0 => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact ⟨Equiv.equivOfIsEmpty (Fin 0 × Bool) V, fun p ↦ p.1.elim0⟩
  | m + 1, V, _, D, hm => by
    classical
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let b := D.val a
    have hab : D.val a = b := rfl
    have hne : a ≠ b := (D.apply_ne a).symm
    let estep : {x : V // x ≠ a ∧ x ≠ b} ⊕ Bool ≃ V :=
      { toFun := fun | .inl x => x.val | .inr false => a | .inr true => b
        invFun := fun y ↦
          if hya : y = a then .inr false else if hyb : y = b then .inr true else .inl ⟨y, hya, hyb⟩
        left_inv := by
          rintro (⟨x, hxa, hxb⟩ | (_ | _))
          · simp [hxa, hxb]
          · simp
          · simp [hne.symm]
        right_inv := fun y ↦ by
          by_cases hya : y = a
          · subst hya; simp
          · by_cases hyb : y = b
            · subst hyb; simp [hya]
            · simp [hya, hyb] }
    have hcard' : Fintype.card {x : V // x ≠ a ∧ x ≠ b} = 2 * m := by
      have hc := Fintype.card_congr estep
      rw [Fintype.card_sum, Fintype.card_bool, hm] at hc; omega
    obtain ⟨e₀, he₀⟩ := exists_equiv_fin_prod_bool_perfectMatching m (D.restrict hab) hcard'
    let efin : Fin (m + 1) × Bool ≃ (Fin m × Bool) ⊕ Bool :=
      { toFun := fun ⟨i, c⟩ ↦
          match finSuccEquiv m i with | some j => .inl (j, c) | none => .inr c
        invFun := fun | .inl (j, c) => (j.succ, c) | .inr c => (0, c)
        left_inv := fun ⟨i, c⟩ ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := by rintro (⟨j, c⟩ | c) <;> simp }
    refine ⟨efin.trans ((e₀.sumCongr (Equiv.refl Bool)).trans estep), fun ⟨i, c⟩ ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases c
      · simp [efin, estep, finSuccEquiv_zero, hab]
      · have hba : D.val b = a := D.apply_apply a
        simp [efin, estep, finSuccEquiv_zero, hba]
    · have hstep := congrArg Subtype.val (he₀ (j, c))
      rw [TauCeti.PerfectMatching.restrict_apply_coe] at hstep
      simp [efin, estep, finSuccEquiv_succ, ← hstep]

/-- Any two `1`-factors `F` and `F'` of equal-order finite complete graphs are related by a vertex
equivalence `e : V ≃ W` satisfying `F.map e.toEmbedding = F'`. -/
theorem exists_equiv_map_eq_of_isKFactor_one {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {F' : SimpleGraph W} (hcard : Fintype.card V = Fintype.card W)
    (hF : (completeGraph V).IsKFactor F 1) (hF' : (completeGraph W).IsKFactor F' 1) :
    ∃ e : V ≃ W, F.map e.toEmbedding = F' := by
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hF
  obtain ⟨μ', hμ', rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hF'
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp (even_card_of_isOneFactor hμ)
  obtain ⟨e₁, he₁⟩ := exists_equiv_fin_prod_bool_perfectMatching m hμ.toTauCetiPerfectMatching hm
  obtain ⟨e₂, he₂⟩ := exists_equiv_fin_prod_bool_perfectMatching m hμ'.toTauCetiPerfectMatching
    (hcard.symm.trans hm)
  let e : V ≃ W := e₁.symm.trans e₂
  have hcomm : ∀ v : V, e (μ v) = μ' (e v) := fun v ↦ by
    obtain ⟨p, rfl⟩ := e₁.surjective v
    have h1 : μ (e₁ p) = e₁ (p.1, !p.2) := he₁ p
    have h2 : μ' (e₂ p) = e₂ (p.1, !p.2) := he₂ p
    simp [e, h1, h2]
  refine ⟨e, ?_⟩
  ext w₁ w₂
  obtain ⟨v₁, rfl⟩ := e.surjective w₁
  obtain ⟨v₂, rfl⟩ := e.surjective w₂
  change (hμ.toSimpleGraph.map e.toEmbedding).Adj (e.toEmbedding v₁) (e.toEmbedding v₂) ↔ _
  rw [map_adj_apply, hμ.toSimpleGraph_adj, hμ'.toSimpleGraph_adj, ← hcomm v₁]
  exact e.injective.eq_iff.symm

/-- Deleting arbitrary `1`-factors from equal-order finite complete graphs produces isomorphic
graphs. -/
theorem completeGraph_sdiff_iso_of_isKFactor_one {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {F' : SimpleGraph W} (hcard : Fintype.card V = Fintype.card W)
    (hF : (completeGraph V).IsKFactor F 1) (hF' : (completeGraph W).IsKFactor F' 1) :
    Nonempty ((completeGraph V \ F) ≃g (completeGraph W \ F')) := by
  obtain ⟨e, he⟩ := exists_equiv_map_eq_of_isKFactor_one hcard hF hF'
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rw [← he, sdiff_adj, sdiff_adj, ← Equiv.coe_toEmbedding, map_adj_apply]
  simp [e.injective.eq_iff]

/-- Deleting any `1`-factor `F` from a finite complete graph `completeGraph V` yields a graph that
is `(1, Fintype.card V - 2)`-factorable. -/
theorem completeGraph_sdiff_isKFactorable_one {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : (completeGraph V).IsKFactor F 1) :
    (completeGraph V \ F).IsKFactorable 1 (Fintype.card V - 2) := by
  have heven : Even (Fintype.card V) := even_card_of_isKFactor_one hF
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hbot : completeGraph V \ F = ⊥ := Subsingleton.elim _ _
    rw [h0, hbot]; exact isKFactorable_bot_zero V 1
  · obtain ⟨H, hH⟩ := exists_isKFactorization_top_of_even_card heven
    let m := Fintype.card V - 2
    have hm1 : Fintype.card V - 1 = m + 1 := by obtain ⟨t, ht⟩ := heven; dsimp [m]; omega
    let H' : Fin (m + 1) → SimpleGraph V := H ∘ finCongr hm1.symm
    have hH' : (⊤ : SimpleGraph V).IsKFactorization 1 H' := hH.comp_equiv (finCongr hm1.symm)
    have hsub : ∀ i : Fin m, H' i.succ ≤ (⊤ : SimpleGraph V) \ H' 0 := fun i u v huv ↦ by
      rw [sdiff_adj]
      exact ⟨(hH'.isKFactor i.succ).le huv,
        SimpleGraph.disjoint_left.mp (hH'.pairwise_disjoint (Fin.succ_ne_zero i)) _ _ huv⟩
    have hrem : ((⊤ : SimpleGraph V) \ H' 0).IsKFactorization 1 (fun i : Fin m ↦ H' i.succ) := by
      refine ⟨fun i ↦ ⟨hsub i, (hH'.isKFactor i.succ).2⟩,
        fun _ _ hij ↦ hH'.pairwise_disjoint ((Fin.succ_injective _).ne hij),
        le_antisymm (iSup_le hsub) fun u v huv ↦ ?_⟩
      rw [sdiff_adj] at huv
      have hall : (⨆ j : Fin (m + 1), H' j).Adj u v := by rw [hH'.iSup_eq]; exact huv.1
      rw [iSup_adj] at hall ⊢
      obtain ⟨j, hj⟩ := hall
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exact absurd hj huv.2
      · exact ⟨i, hj⟩
    obtain ⟨e⟩ := completeGraph_sdiff_iso_of_isKFactor_one rfl (hH'.isKFactor 0) hF
    exact IsKFactorable.congr ⟨_, hrem⟩ e

end OneFactorTransitivity

section Walecki

private lemma cycleGraph_adj_wrap {M : ℕ} (hM : 3 ≤ M) :
    (cycleGraph M).Adj ⟨0, by omega⟩ ⟨M - 1, by omega⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 3 := ⟨M - 3, by omega⟩
  rw [cycleGraph_adj]; left; rw [sub_eq_iff_eq_add]; ext
  change 0 = (1 + (n + 3 - 1)) % (n + 3)
  rw [(by omega : 1 + (n + 3 - 1) = n + 3), Nat.mod_self]

private lemma cycleGraph_adj_succ {M j : ℕ} (hM : 3 ≤ M) (hj : j + 1 < M) :
    (cycleGraph M).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 3 := ⟨M - 3, by omega⟩
  rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; ext
  change j + 1 = (1 + j) % (n + 3)
  rw [Nat.add_comm 1 j, Nat.mod_eq_of_lt hj]

private def copyCycleGraphOfAdj {V : Type*} {G : SimpleGraph V} {M : ℕ} (hM : 3 ≤ M)
    (f : Fin M ↪ V) (h0 : G.Adj (f ⟨0, by omega⟩) (f ⟨M - 1, by omega⟩))
    (hstep : ∀ (j : ℕ) (hj : j + 1 < M), G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩)) :
    Copy (cycleGraph M) G where
  toHom :=
    { toFun := f
      map_rel' := by
        obtain ⟨n, rfl⟩ : ∃ n, M = n + 3 := ⟨M - 3, by omega⟩
        intro a b hab; rw [cycleGraph_adj] at hab
        have hdir : ∀ x y : Fin (n + 3), x - y = 1 → G.Adj (f y) (f x) := fun x y hxy ↦ by
          have hx : x = y + 1 := (sub_eq_iff_eq_add.mp hxy).trans (add_comm _ _)
          subst hx
          by_cases hy : y.val + 1 < n + 3
          · have hy1 : y + 1 = ⟨y.val + 1, hy⟩ := Fin.ext (Nat.mod_eq_of_lt hy)
            rw [hy1]; exact hstep y.val hy
          · have hyl : y = ⟨n + 3 - 1, by omega⟩ := by ext; dsimp; omega
            have hy0 : y + 1 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by
              change (y.val + 1) % (n + 3) = 0
              rw [(by omega : y.val + 1 = n + 3), Nat.mod_self])
            rw [hy0, hyl]; exact h0.symm
        rcases hab with h1 | h2 <;> [exact (hdir a b h1).symm; exact hdir b a h2] }
  injective' := f.injective

private lemma map_cycleGraph_adj_of_sym2 {V : Type*} {M : ℕ} (f : Fin M ↪ V)
    {u v : V} (a b : Fin M) (hab : (cycleGraph M).Adj a b) (hs : s(u, v) = s(f a, f b)) :
    ((cycleGraph M).map f).Adj u v := by
  rw [map_adj]; rw [Sym2.eq_iff] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨a, b, hab, rfl, rfl⟩;
    exact ⟨b, a, hab.symm, rfl, rfl⟩]

private lemma natCast_eq_iff_of_lt {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a : ZMod M) = (b : ZMod M) ↔ a = b :=
  ⟨fun h ↦ by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv, congrArg Nat.cast⟩

/-- Walecki's base zig-zag bijection `Fin (2 * k) → ZMod (2 * k)` sending
`0, 1, 2, 3, ..., 2 * k - 1` to `0, 1, -1, 2, ..., k`. -/
def waleckiZigZag (k : ℕ) (j : Fin (2 * k)) : ZMod (2 * k) :=
  if Even j.val then -((j.val / 2 : ℕ) : ZMod (2 * k))
  else ((j.val / 2 + 1 : ℕ) : ZMod (2 * k))

/-- Definitional expansion of `SimpleGraph.waleckiZigZag`. -/
theorem waleckiZigZag_def (k : ℕ) (j : Fin (2 * k)) :
    waleckiZigZag k j = if Even j.val then -((j.val / 2 : ℕ) : ZMod (2 * k))
      else ((j.val / 2 + 1 : ℕ) : ZMod (2 * k)) := by rfl

private lemma waleckiZigZag_zero {k : ℕ} (hk : 1 ≤ k) :
    waleckiZigZag k ⟨0, by omega⟩ = 0 := by simp [waleckiZigZag]

private lemma waleckiZigZag_last {k : ℕ} (hk : 1 ≤ k) :
    waleckiZigZag k ⟨2 * k - 1, by omega⟩ = (k : ZMod (2 * k)) := by
  have hnot : ¬ Even (2 * k - 1) := by rw [Nat.even_iff]; omega
  simp [waleckiZigZag, hnot, (by omega : (2 * k - 1) / 2 + 1 = k)]

private lemma k_add_k_eq_zero (k : ℕ) : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
  have h : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = ((2 * k : ℕ) : ZMod (2 * k)) := by
    push_cast; ring
  rw [h, ZMod.natCast_self]

private lemma neg_k_eq_k (k : ℕ) : -(k : ZMod (2 * k)) = (k : ZMod (2 * k)) :=
  neg_eq_iff_add_eq_zero.mpr (k_add_k_eq_zero k)

private lemma val_waleckiZigZag {k : ℕ} (j : Fin (2 * k)) :
    (waleckiZigZag k j).val =
      if j.val = 0 then 0 else if Even j.val then 2 * k - j.val / 2 else j.val / 2 + 1 := by
  by_cases hj0 : j.val = 0
  · simp [waleckiZigZag, hj0]
  · by_cases hev : Even j.val
    · have htpos : 1 ≤ j.val / 2 := by obtain ⟨t, ht⟩ := hev; omega
      have hneg : -((j.val / 2 : ℕ) : ZMod (2 * k)) =
          ((2 * k - j.val / 2 : ℕ) : ZMod (2 * k)) := by
        rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
          (by omega : j.val / 2 + (2 * k - j.val / 2) = 2 * k), ZMod.natCast_self]
      simp only [waleckiZigZag, hj0, hev, ↓reduceIte, hneg]
      exact ZMod.val_natCast_of_lt (by omega)
    · simp only [waleckiZigZag, hj0, hev, ↓reduceIte]
      exact ZMod.val_natCast_of_lt (by omega)

/-- Walecki's zig-zag map `waleckiZigZag k` is bijective for every `k ≥ 1`. -/
theorem bijective_waleckiZigZag {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (waleckiZigZag k) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab ↦ ?_, by simp [ZMod.card]⟩
  have hv := congrArg ZMod.val hab
  rw [val_waleckiZigZag, val_waleckiZigZag] at hv; ext
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
    by_cases hae : Even a.val <;> by_cases hbe : Even b.val
  all_goals simp only [ha0, hb0, hae, hbe, ↓reduceIte] at hv; rw [Nat.even_iff] at hae hbe; omega

/-- Walecki's zig-zag equivalence `Fin (2 * k) ≃ ZMod (2 * k)` for `1 ≤ k`. -/
noncomputable def waleckiZigZagEquiv {k : ℕ} (hk : 1 ≤ k) : Fin (2 * k) ≃ ZMod (2 * k) :=
  Equiv.ofBijective (waleckiZigZag k) (bijective_waleckiZigZag hk)

private lemma waleckiZigZag_add_succ {k j : ℕ} (hj : j + 1 < 2 * k) :
    waleckiZigZag k ⟨j, by omega⟩ + waleckiZigZag k ⟨j + 1, hj⟩ =
      if Even j then 1 else 0 := by
  by_cases hev : Even j
  · obtain ⟨t, rfl⟩ := hev
    have h1 : Even (t + t) := ⟨t, rfl⟩
    have h2 : ¬ Even (t + t + 1) := by rw [Nat.even_iff]; omega
    simp only [waleckiZigZag, h1, h2, (by omega : (t + t) / 2 = t),
      (by omega : (t + t + 1) / 2 = t), ↓reduceIte]; push_cast; ring
  · obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have h2 : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
    simp only [waleckiZigZag, hev, h2, (by omega : (2 * t + 1) / 2 = t),
      (by omega : (2 * t + 1 + 1) / 2 = t + 1), ↓reduceIte]; push_cast; ring

private lemma waleckiZigZag_step_eq_add_k_iff {k j : ℕ} (hk : 1 ≤ k) (hj : j + 1 < 2 * k) :
    waleckiZigZag k ⟨j + 1, hj⟩ = waleckiZigZag k ⟨j, by omega⟩ + (k : ZMod (2 * k)) ↔
      j = k - 1 := by
  by_cases hev : Even j
  · obtain ⟨t, rfl⟩ := hev
    have h1 : Even (t + t) := ⟨t, rfl⟩
    have h2 : ¬ Even (t + t + 1) := by rw [Nat.even_iff]; omega
    simp only [waleckiZigZag, h1, h2, (by omega : (t + t) / 2 = t),
      (by omega : (t + t + 1) / 2 = t), ↓reduceIte]
    rw [← sub_eq_zero, (by push_cast; ring : ((t + 1 : ℕ) : ZMod (2 * k)) -
        (-((t : ℕ) : ZMod (2 * k)) + (k : ZMod (2 * k))) =
        ((2 * t + 1 : ℕ) : ZMod (2 * k)) - (k : ZMod (2 * k))),
      sub_eq_zero, natCast_eq_iff_of_lt (by omega) (by omega)]; omega
  · obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have h2 : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
    simp only [waleckiZigZag, hev, h2, (by omega : (2 * t + 1) / 2 = t),
      (by omega : (2 * t + 1 + 1) / 2 = t + 1), ↓reduceIte]
    conv_lhs => rhs; rw [← neg_k_eq_k k]
    rw [← sub_eq_zero, (by push_cast; ring : -((t + 1 : ℕ) : ZMod (2 * k)) -
        (((t + 1 : ℕ) : ZMod (2 * k)) + -(k : ZMod (2 * k))) =
        -(((2 * t + 2 : ℕ) : ZMod (2 * k)) - (k : ZMod (2 * k)))),
      neg_eq_zero, sub_eq_zero, natCast_eq_iff_of_lt (by omega) (by omega)]; omega

private lemma exists_fin_eq_add_or_add_k {k : ℕ} (hk : 1 ≤ k) (z₀ x : ZMod (2 * k)) :
    ∃ s : Fin k, x = z₀ + (s.val : ZMod (2 * k)) ∨
      x = z₀ + (k : ZMod (2 * k)) + (s.val : ZMod (2 * k)) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let w := x - z₀
  let s : Fin k := ⟨w.val % k, Nat.mod_lt _ hk⟩
  have hwlt : w.val < 2 * k := w.val_lt
  refine ⟨s, ?_⟩
  by_cases hw : w.val < k
  · left
    have hws : w = (s.val : ZMod (2 * k)) := ZMod.val_injective (2 * k)
      (by rw [ZMod.val_natCast_of_lt (by have := s.isLt; omega)]; exact (Nat.mod_eq_of_lt hw).symm)
    calc x = z₀ + w := by simp [w]
      _ = z₀ + (s.val : ZMod (2 * k)) := by rw [hws]
  · right
    have heq : w.val = k + s.val := by
      have hmod : s.val = w.val - k := by
        dsimp [s]
        conv_lhs => rw [(by omega : w.val = w.val - k + k), Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hws : w = ((k + s.val : ℕ) : ZMod (2 * k)) := ZMod.val_injective (2 * k)
      (by rw [ZMod.val_natCast_of_lt (by have := s.isLt; omega), heq])
    calc x = z₀ + w := by simp [w]
      _ = z₀ + (k : ZMod (2 * k)) + (s.val : ZMod (2 * k)) := by rw [hws]; push_cast; ring

private lemma exists_shifted_waleckiZigZag_step {k : ℕ} (hk : 1 ≤ k) {x y : ZMod (2 * k)}
    (hxy : x ≠ y) :
    ∃ (s : Fin k) (r : ℕ) (hr : r + 1 < 2 * k),
      s(x, y) = s(waleckiZigZag k ⟨r, by omega⟩ + (s.val : ZMod (2 * k)),
        waleckiZigZag k ⟨r + 1, hr⟩ + (s.val : ZMod (2 * k))) ∧
      (y ≠ x + (k : ZMod (2 * k)) → r ≠ k - 1) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let w := x + y
  let s : Fin k := ⟨w.val / 2, by have := w.val_lt; omega⟩
  let x' := x - (s.val : ZMod (2 * k))
  let y' := y - (s.val : ZMod (2 * k))
  have hne' : x' ≠ y' := sub_left_injective.ne hxy
  have hsum' : x' + y' = 0 ∨ x' + y' = 1 := by
    have hwlt : w.val < 2 * k := w.val_lt
    rcases Nat.even_or_odd' w.val with ⟨t, ht | ht⟩
    · left
      have hw0 : w = ((2 * s.val : ℕ) : ZMod (2 * k)) := ZMod.val_injective (2 * k)
        (by rw [ZMod.val_natCast_of_lt (by have := s.isLt; omega)]; dsimp [s]; omega)
      calc x' + y' = w - ((2 * s.val : ℕ) : ZMod (2 * k)) := by dsimp [x', y', w]; push_cast; ring
        _ = 0 := sub_eq_zero.mpr hw0
    · right
      have hw1 : w = ((2 * s.val + 1 : ℕ) : ZMod (2 * k)) := ZMod.val_injective (2 * k)
        (by rw [ZMod.val_natCast_of_lt (by have := s.isLt; omega)]; dsimp [s]; omega)
      calc x' + y' = w - ((2 * s.val + 1 : ℕ) : ZMod (2 * k)) + 1 := by
            dsimp [x', y', w]; push_cast; ring
        _ = 1 := by rw [sub_eq_zero.mpr hw1, zero_add]
  obtain ⟨i, hix⟩ := (bijective_waleckiZigZag hk).2 x'
  have hexr : ∃ (r : ℕ) (hr : r + 1 < 2 * k),
      s(x', y') = s(waleckiZigZag k ⟨r, by omega⟩, waleckiZigZag k ⟨r + 1, hr⟩) := by
    rw [← hix] at hne' hsum' ⊢
    have hfwd : ∀ (hj : i.val + 1 < 2 * k),
        waleckiZigZag k ⟨i.val, by omega⟩ + waleckiZigZag k ⟨i.val + 1, hj⟩ =
          waleckiZigZag k i + y' →
        ∃ (r : ℕ) (hr : r + 1 < 2 * k), s(waleckiZigZag k i, y') =
          s(waleckiZigZag k ⟨r, by omega⟩, waleckiZigZag k ⟨r + 1, hr⟩) :=
      fun hj hs ↦ ⟨i.val, hj, by rw [add_left_cancel hs.symm]⟩
    have hbwd : ∀ (hi0 : 0 < i.val),
        waleckiZigZag k ⟨i.val - 1, by omega⟩ +
            waleckiZigZag k ⟨(i.val - 1) + 1, by omega⟩ = waleckiZigZag k i + y' →
        ∃ (r : ℕ) (hr : r + 1 < 2 * k), s(waleckiZigZag k i, y') =
          s(waleckiZigZag k ⟨r, by omega⟩, waleckiZigZag k ⟨r + 1, hr⟩) :=
      fun hi0 hs ↦ by
        have hi' : (⟨(i.val - 1) + 1, by omega⟩ : Fin (2 * k)) = i := by ext; dsimp; omega
        rw [hi', add_comm] at hs
        refine ⟨i.val - 1, by omega, ?_⟩
        rw [← add_left_cancel hs, Sym2.eq_swap]; congr 2; exact hi'.symm
    rcases hsum' with hsum | hsum
    · have hi0 : i.val ≠ 0 := fun h0 ↦ by
        have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi, waleckiZigZag_zero hk] at hsum hne'; rw [zero_add] at hsum; exact hne' hsum.symm
      have hilast : i.val ≠ 2 * k - 1 := fun hlast ↦ by
        have hi : i = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast
        rw [hi, waleckiZigZag_last hk] at hsum hne'
        exact hne' ((eq_neg_of_add_eq_zero_right hsum).trans (neg_k_eq_k k)).symm
      by_cases hev : Even i.val
      · have hodd : ¬ Even (i.val - 1) := by rw [Nat.even_iff] at hev ⊢; omega
        exact hbwd (by omega) (by rw [waleckiZigZag_add_succ]; simp [hodd, hsum])
      · exact hfwd (by omega) (by rw [waleckiZigZag_add_succ]; simp [hev, hsum])
    · by_cases hev : Even i.val
      · exact hfwd (by obtain ⟨t, ht⟩ := hev; omega)
          (by rw [waleckiZigZag_add_succ]; simp [hev, hsum])
      · have hi0 : 0 < i.val := by rw [Nat.even_iff] at hev; omega
        have hev' : Even (i.val - 1) := by rw [Nat.even_iff] at hev ⊢; omega
        exact hbwd hi0 (by rw [waleckiZigZag_add_succ]; simp [hev', hsum])
  obtain ⟨r, hr, hsr⟩ := hexr
  refine ⟨s, r, hr, ?_, fun hnotk hreq ↦ hnotk ?_⟩
  · have hsh := congrArg (Sym2.map fun z ↦ z + (s.val : ZMod (2 * k))) hsr
    simpa [x', y', sub_add_cancel] using hsh
  · have hstepk := (waleckiZigZag_step_eq_add_k_iff hk hr).mpr hreq
    rw [Sym2.eq_iff] at hsr
    rcases hsr with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · calc y = y' + (s.val : ZMod (2 * k)) := by simp [y']
        _ = x + (k : ZMod (2 * k)) := by rw [hy', hstepk, ← hx']; dsimp [x']; ring
    · calc y = y' + (s.val : ZMod (2 * k)) + 0 := by simp [y']
        _ = waleckiZigZag k ⟨r, by omega⟩ + (s.val : ZMod (2 * k)) +
            ((k : ZMod (2 * k)) + (k : ZMod (2 * k))) := by rw [hy', k_add_k_eq_zero]
        _ = (waleckiZigZag k ⟨r, by omega⟩ + (k : ZMod (2 * k)) + (s.val : ZMod (2 * k))) +
            (k : ZMod (2 * k)) := by ring
        _ = x + (k : ZMod (2 * k)) := by rw [← hstepk, ← hx']; dsimp [x']; ring

private def waleckiOddFun {k : ℕ} (hk : 1 ≤ k) (s : Fin k) (i : Fin (2 * k + 1)) :
    Option (ZMod (2 * k)) :=
  if hi : i.val = 0 then none
  else some (waleckiZigZag k ⟨i.val - 1, by omega⟩ + (s.val : ZMod (2 * k)))

private def waleckiOddEmb {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    Fin (2 * k + 1) ↪ Option (ZMod (2 * k)) where
  toFun := waleckiOddFun hk s
  inj' a b hab := by
    dsimp only [waleckiOddFun] at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, add_left_inj] at hab
      have hval := congrArg Fin.val ((bijective_waleckiZigZag hk).1 hab)
      dsimp at hval; exact Fin.ext (by omega)

@[simp] private lemma waleckiOddEmb_apply {k : ℕ} (hk : 1 ≤ k) (s : Fin k) (i : Fin (2 * k + 1)) :
    waleckiOddEmb hk s i = waleckiOddFun hk s i := rfl

private def waleckiOddCopy {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    Copy (cycleGraph (2 * k + 1)) (⊤ : SimpleGraph (Option (ZMod (2 * k)))) :=
  copyCycleGraphOfAdj (by omega) (waleckiOddEmb hk s)
    (fun h ↦ by have := (waleckiOddEmb hk s).injective h; simp at this; omega)
    (fun _ _ h ↦ by have := (waleckiOddEmb hk s).injective h; simp at this)

private theorem walecki_odd_option_zmod {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Option (ZMod (2 * k)))).HasExactHDecomposition
      (cycleGraph (2 * k + 1)) k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  classical
  refine ⟨_, isHDecomposition_of_copy_cover (waleckiOddCopy hk) (fun u v huv ↦ ?_) ?_⟩
  · have hnone : ∀ x : ZMod (2 * k), ∃ s : Fin k,
        ((cycleGraph (2 * k + 1)).map (waleckiOddEmb hk s)).Adj none (some x) := fun x ↦ by
      obtain ⟨s, hx | hx⟩ := exists_fin_eq_add_or_add_k hk 0 x
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiOddEmb hk s) ⟨0, by omega⟩ ⟨1, by omega⟩
          (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [zero_add] at hx; simp [waleckiOddFun, waleckiZigZag, ← hx]
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiOddEmb hk s) ⟨0, by omega⟩
          ⟨2 * k + 1 - 1, by omega⟩ (cycleGraph_adj_wrap (by omega)) ?_⟩
        have hidx : (⟨2 * k + 1 - 1 - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ :=
          Fin.ext rfl
        have he1 : waleckiOddEmb hk s ⟨0, by omega⟩ = none := rfl
        have he2 : waleckiOddEmb hk s ⟨2 * k + 1 - 1, by omega⟩ = some x := by
          simp only [waleckiOddEmb_apply, waleckiOddFun]
          split_ifs with h0
          · omega
          · rw [hidx, waleckiZigZag_last hk, hx, zero_add]
        rw [he1, he2]
    rcases u with _ | x <;> rcases v with _ | y
    · exact absurd rfl huv
    · exact hnone y
    · obtain ⟨s, hs⟩ := hnone x; exact ⟨s, hs.symm⟩
    · obtain ⟨s, r, hr, hsr, -⟩ :=
        exists_shifted_waleckiZigZag_step hk (fun h ↦ huv (congrArg some h))
      refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiOddEmb hk s) ⟨r + 1, by omega⟩
        ⟨r + 2, by omega⟩ (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
      simpa [waleckiOddFun] using congrArg (Sym2.map some) hsr
  · rw [card_edgeFinset_cycleGraph_of_three_le (by omega), Fintype.card_fin]
    have hreg : ∀ v : Option (ZMod (2 * k)),
        (⊤ : SimpleGraph (Option (ZMod (2 * k)))).degree v = 2 * k := fun v ↦ by
      have hv := SimpleGraph.IsRegularOfDegree.top v
      rw [Fintype.card_option, ZMod.card] at hv; exact hv
    simp_rw [hreg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]
    exact le_of_eq (by ring)

/-- **Walecki's odd Hamiltonian cycle decomposition**: for every finite type `V` of odd cardinality
at least `3`, `completeGraph V` decomposes into `(Fintype.card V - 1) / 2` edge-disjoint copies of
`cycleGraph (Fintype.card V)`. -/
theorem walecki_odd_cycle_decomposition {V : Type*} [Fintype V]
    (hm : Odd (Fintype.card V)) (h3 : 3 ≤ Fintype.card V) :
    (completeGraph V).HasExactHDecomposition (cycleGraph (Fintype.card V))
      ((Fintype.card V - 1) / 2) := by
  obtain ⟨k, hk⟩ := hm
  have hk1 : 1 ≤ k := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  have hcard : Fintype.card (Option (ZMod (2 * k))) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card, hk]
  let eG : (⊤ : SimpleGraph (Option (ZMod (2 * k)))) ≃g completeGraph V :=
    Iso.completeGraph (Fintype.equivOfCardEq hcard)
  let eH : cycleGraph (2 * k + 1) ≃g cycleGraph (Fintype.card V) := hk ▸ Iso.refl
  rw [(by omega : (Fintype.card V - 1) / 2 = k)]
  exact (walecki_odd_option_zmod hk1).congr eG eH

/-- **Walecki's odd Hamiltonian cycle decomposition (`HasHDecomposition` form)**: every finite
complete graph of odd order at least `3` admits a Hamiltonian cycle decomposition. -/
theorem walecki_odd_hasHDecomposition {V : Type*} [Fintype V]
    (hm : Odd (Fintype.card V)) (h3 : 3 ≤ Fintype.card V) :
    (completeGraph V).HasHDecomposition (cycleGraph (Fintype.card V)) :=
  (walecki_odd_cycle_decomposition hm h3).hasHDecomposition

private def waleckiBasePartner (k : ℕ) : Fin 2 ⊕ ZMod (2 * k) → Fin 2 ⊕ ZMod (2 * k)
  | .inl c => .inl (c + 1)
  | .inr x => .inr (x + (k : ZMod (2 * k)))

private theorem isOneFactor_waleckiBasePartner {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin 2 ⊕ ZMod (2 * k))).IsOneFactor (waleckiBasePartner k) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases u with c | x <;> [fin_cases c <;> rfl;
      simp [waleckiBasePartner, add_assoc, k_add_k_eq_zero]]
  · rcases u with c | x
    · simp only [top_adj, ne_eq, waleckiBasePartner, Sum.inl.injEq]; fin_cases c <;> decide
    · simp only [top_adj, ne_eq, waleckiBasePartner, Sum.inr.injEq]; intro h
      have hk0 : ((k : ℕ) : ZMod (2 * k)) = ((0 : ℕ) : ZMod (2 * k)) := by
        calc ((k : ℕ) : ZMod (2 * k)) = x + (k : ZMod (2 * k)) - x := by ring
          _ = x - x := by rw [← h]
          _ = ((0 : ℕ) : ZMod (2 * k)) := by simp
      have := (natCast_eq_iff_of_lt (by omega) (by omega)).mp hk0; omega

private def waleckiEvenFun {k : ℕ} (hk : 1 ≤ k) (s : Fin k) (i : Fin (2 * k + 2)) :
    Fin 2 ⊕ ZMod (2 * k) :=
  if i.val = 0 then .inl 0
  else if hle : i.val ≤ k then
    .inr (waleckiZigZag k ⟨i.val - 1, by omega⟩ + (s.val : ZMod (2 * k)))
  else if i.val = k + 1 then .inl 1
  else .inr (waleckiZigZag k ⟨i.val - 2, by omega⟩ + (s.val : ZMod (2 * k)))

private def waleckiEvenEmb {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    Fin (2 * k + 2) ↪ Fin 2 ⊕ ZMod (2 * k) where
  toFun := waleckiEvenFun hk s
  inj' a b hab := by
    have hinj := (bijective_waleckiZigZag hk).1
    dsimp only [waleckiEvenFun] at hab
    split_ifs at hab
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, add_left_inj] at hab
    all_goals try contradiction
    all_goals try (have hv := congrArg Fin.val (hinj hab); dsimp at hv)
    all_goals exact Fin.ext (by omega)

@[simp] private lemma waleckiEvenEmb_apply {k : ℕ} (hk : 1 ≤ k) (s : Fin k) (i : Fin (2 * k + 2)) :
    waleckiEvenEmb hk s i = waleckiEvenFun hk s i := rfl

private lemma waleckiEvenEmb_zero {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    waleckiEvenEmb hk s ⟨0, by omega⟩ = .inl 0 := rfl

private lemma waleckiEvenEmb_k_add_one {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    waleckiEvenEmb hk s ⟨k + 1, by omega⟩ = .inl 1 := by
  simp [waleckiEvenFun, show ¬ k + 1 ≤ k by omega]

private lemma waleckiEvenEmb_le_k {k j : ℕ} (hk : 1 ≤ k) (s : Fin k)
    (hj0 : j ≠ 0) (hjk : j ≤ k) :
    waleckiEvenEmb hk s ⟨j, by omega⟩ =
      .inr (waleckiZigZag k ⟨j - 1, by omega⟩ + (s.val : ZMod (2 * k))) := by
  simp only [waleckiEvenEmb_apply, waleckiEvenFun]; split_ifs <;> first | rfl | omega

private lemma waleckiEvenEmb_ge_k_add_two {k j : ℕ} (hk : 1 ≤ k) (s : Fin k)
    (hge : k + 2 ≤ j) (hj : j < 2 * k + 2) :
    waleckiEvenEmb hk s ⟨j, hj⟩ =
      .inr (waleckiZigZag k ⟨j - 2, by omega⟩ + (s.val : ZMod (2 * k))) := by
  simp only [waleckiEvenEmb_apply, waleckiEvenFun]; split_ifs <;> first | rfl | omega

private def waleckiEvenCopy {k : ℕ} (hk : 1 ≤ k) (s : Fin k) :
    Copy (cycleGraph (2 * k + 2))
      ((⊤ : SimpleGraph (Fin 2 ⊕ ZMod (2 * k))) \
        (isOneFactor_waleckiBasePartner hk).toSimpleGraph) :=
  copyCycleGraphOfAdj (by omega) (waleckiEvenEmb hk s)
    (by
      rw [waleckiEvenEmb_zero hk s, waleckiEvenEmb_ge_k_add_two hk s (by omega) (by omega),
        sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]
      simp [waleckiBasePartner])
    (fun j hj ↦ by
      have hinr : ∀ (r : ℕ) (hr : r + 1 < 2 * k), r ≠ k - 1 →
          ((⊤ : SimpleGraph (Fin 2 ⊕ ZMod (2 * k))) \
            (isOneFactor_waleckiBasePartner hk).toSimpleGraph).Adj
              (.inr (waleckiZigZag k ⟨r, by omega⟩ + (s.val : ZMod (2 * k))))
              (.inr (waleckiZigZag k ⟨r + 1, hr⟩ + (s.val : ZMod (2 * k)))) := fun r hr hrne ↦ by
        rw [sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]
        refine ⟨fun h ↦ ?_, fun h ↦ hrne ((waleckiZigZag_step_eq_add_k_iff hk hr).mp ?_)⟩
        · have := (bijective_waleckiZigZag hk).1 (add_right_cancel (Sum.inr.inj h)); simp at this
        · refine add_right_cancel (b := (s.val : ZMod (2 * k))) ?_
          calc waleckiZigZag k ⟨r + 1, hr⟩ + (s.val : ZMod (2 * k))
              = waleckiZigZag k ⟨r, by omega⟩ + (s.val : ZMod (2 * k)) + (k : ZMod (2 * k)) :=
                (Sum.inr.inj h).symm
            _ = waleckiZigZag k ⟨r, by omega⟩ + (k : ZMod (2 * k)) + (s.val : ZMod (2 * k)) := by
                ring
      by_cases hj0 : j = 0
      · subst hj0; rw [waleckiEvenEmb_zero hk s, waleckiEvenEmb_le_k hk s (by omega) hk,
          sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]; simp [waleckiBasePartner]
      · by_cases hjk : j < k
        · rw [waleckiEvenEmb_le_k hk s hj0 (by omega),
            waleckiEvenEmb_le_k hk s (by omega) (by omega)]
          have hidx : (⟨j + 1 - 1, by omega⟩ : Fin (2 * k)) = ⟨j - 1 + 1, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx]; exact hinr (j - 1) (by omega) (by omega)
        · by_cases hjeq : j = k
          · subst hjeq; rw [waleckiEvenEmb_le_k hk s hj0 le_rfl, waleckiEvenEmb_k_add_one hk s,
              sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]; simp [waleckiBasePartner]
          · by_cases hj1 : j = k + 1
            · subst hj1; rw [waleckiEvenEmb_k_add_one hk s,
                waleckiEvenEmb_ge_k_add_two hk s (by omega) hj,
                sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]; simp [waleckiBasePartner]
            · rw [waleckiEvenEmb_ge_k_add_two hk s (by omega) (by omega),
                waleckiEvenEmb_ge_k_add_two hk s (by omega) hj]
              have hidx : (⟨j + 1 - 2, by omega⟩ : Fin (2 * k)) = ⟨j - 2 + 1, by omega⟩ := by
                ext; dsimp; omega
              rw [hidx]; exact hinr (j - 2) (by omega) (by omega))

private theorem walecki_even_sum_zmod {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin 2 ⊕ ZMod (2 * k))) \
      (isOneFactor_waleckiBasePartner hk).toSimpleGraph).HasExactHDecomposition
        (cycleGraph (2 * k + 2)) k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  classical
  refine ⟨_, isHDecomposition_of_copy_cover (waleckiEvenCopy hk) (fun u v huv ↦ ?_) ?_⟩
  · rw [sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj] at huv
    rcases huv with ⟨hne, hnotp⟩
    have hinl0 : ∀ x : ZMod (2 * k), ∃ s : Fin k,
        ((cycleGraph (2 * k + 2)).map (waleckiEvenEmb hk s)).Adj (.inl 0) (.inr x) := fun x ↦ by
      obtain ⟨s, hx | hx⟩ := exists_fin_eq_add_or_add_k hk 0 x
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨0, by omega⟩ ⟨1, by omega⟩
          (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [waleckiEvenEmb_zero hk s, waleckiEvenEmb_le_k hk s (by omega) hk]
        rw [zero_add] at hx; simp [waleckiZigZag, ← hx]
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨0, by omega⟩
          ⟨2 * k + 2 - 1, by omega⟩ (cycleGraph_adj_wrap (by omega)) ?_⟩
        rw [waleckiEvenEmb_zero hk s, waleckiEvenEmb_ge_k_add_two hk s (by omega) (by omega)]
        have hidx : (⟨2 * k + 2 - 1 - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, waleckiZigZag_last hk, hx, zero_add]
    have hinl1 : ∀ x : ZMod (2 * k), ∃ s : Fin k,
        ((cycleGraph (2 * k + 2)).map (waleckiEvenEmb hk s)).Adj (.inl 1) (.inr x) := fun x ↦ by
      obtain ⟨s, hx | hx⟩ := exists_fin_eq_add_or_add_k hk (waleckiZigZag k ⟨k - 1, by omega⟩) x
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨k, by omega⟩
          ⟨k + 1, by omega⟩ (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [waleckiEvenEmb_le_k hk s (by omega) le_rfl, waleckiEvenEmb_k_add_one hk s,
          Sym2.eq_swap, ← hx]
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨k + 1, by omega⟩
          ⟨k + 2, by omega⟩ (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [waleckiEvenEmb_k_add_one hk s, waleckiEvenEmb_ge_k_add_two hk s le_rfl (by omega)]
        have hidx : (⟨k + 2 - 2, by omega⟩ : Fin (2 * k)) = ⟨k - 1 + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, (waleckiZigZag_step_eq_add_k_iff hk (by omega)).mpr rfl, ← hx]
    rcases u with c₁ | x <;> rcases v with c₂ | y
    · exfalso; fin_cases c₁ <;> fin_cases c₂ <;>
        [exact hne rfl; exact hnotp rfl; exact hnotp rfl; exact hne rfl]
    · fin_cases c₁ <;> [exact hinl0 y; exact hinl1 y]
    · fin_cases c₂ <;> [exact let ⟨s, hs⟩ := hinl0 x; ⟨s, hs.symm⟩;
        exact let ⟨s, hs⟩ := hinl1 x; ⟨s, hs.symm⟩]
    · have hxy : x ≠ y := fun h ↦ hne (congrArg Sum.inr h)
      have hnotk : y ≠ x + (k : ZMod (2 * k)) := fun h ↦ hnotp (by simp [waleckiBasePartner, h])
      obtain ⟨s, r, hr, hsr, hrk⟩ := exists_shifted_waleckiZigZag_step hk hxy
      have hrne := hrk hnotk
      have hsh := congrArg (Sym2.map (Sum.inr (α := Fin 2))) hsr
      by_cases hrl : r < k - 1
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨r + 1, by omega⟩
          ⟨r + 2, by omega⟩ (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [waleckiEvenEmb_le_k hk s (by omega) (by omega),
          waleckiEvenEmb_le_k hk s (by omega) (by omega)]; exact hsh
      · refine ⟨s, map_cycleGraph_adj_of_sym2 (waleckiEvenEmb hk s) ⟨r + 2, by omega⟩
          ⟨r + 3, by omega⟩ (cycleGraph_adj_succ (by omega) (by omega)) ?_⟩
        rw [waleckiEvenEmb_ge_k_add_two hk s (by omega) (by omega),
          waleckiEvenEmb_ge_k_add_two hk s (by omega) (by omega)]; exact hsh
  · have hkf := completeGraph_sdiff_isKFactorable_one
      (isOneFactor_waleckiBasePartner hk).isKFactor_toSimpleGraph
    have hreg := hkf.isRegularOfDegree
    have hcardV : Fintype.card (Fin 2 ⊕ ZMod (2 * k)) = 2 * k + 2 := by
      rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]; omega
    rw [card_edgeFinset_cycleGraph_of_three_le (by omega), Fintype.card_fin]
    have hdeg_eq : ∀ u, ((⊤ : SimpleGraph (Fin 2 ⊕ ZMod (2 * k))) \
        (isOneFactor_waleckiBasePartner hk).toSimpleGraph).degree u = 2 * k := fun u ↦ by
      have hu := hreg u; change ((completeGraph _) \ _).degree u = 2 * k; rw [hu, hcardV]; omega
    simp_rw [hdeg_eq]
    simp only [Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul]
    exact le_of_eq (by ring)

/-- **Walecki's even Hamiltonian cycle decomposition**: for every finite type `V` of even
cardinality at least `4` and every `1`-factor `I` of `completeGraph V`, `completeGraph V \ I`
decomposes into `(Fintype.card V - 2) / 2` edge-disjoint copies of `cycleGraph (Fintype.card V)`. -/
theorem walecki_even_cycle_decomposition {V : Type*} [Fintype V]
    (hm : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasExactHDecomposition (cycleGraph (Fintype.card V))
      ((Fintype.card V - 2) / 2) := by
  obtain ⟨t, ht⟩ := hm
  let k := t - 1
  have hk1 : 1 ≤ k := by omega
  have hcardV : Fintype.card V = 2 * k + 2 := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  have hcard : Fintype.card (Fin 2 ⊕ ZMod (2 * k)) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card, hcardV]; omega
  obtain ⟨eG⟩ := completeGraph_sdiff_iso_of_isKFactor_one hcard
    (isOneFactor_waleckiBasePartner hk1).isKFactor_toSimpleGraph hI
  let eH : cycleGraph (2 * k + 2) ≃g cycleGraph (Fintype.card V) := hcardV ▸ Iso.refl
  rw [(by omega : (Fintype.card V - 2) / 2 = k)]
  exact (walecki_even_sum_zmod hk1).congr eG eH

/-- **Walecki's even Hamiltonian cycle decomposition (`HasHDecomposition` form)**: deleting any
`1`-factor from a finite complete graph of even order at least `4` yields a graph admitting a
Hamiltonian cycle decomposition. -/
theorem walecki_even_hasHDecomposition {V : Type*} [Fintype V]
    (hm : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph (Fintype.card V)) :=
  (walecki_even_cycle_decomposition hm h4 hI).hasHDecomposition

private def boolPairPartner (t : ℕ) (x : Fin t × Bool) : Fin t × Bool := (x.1, !x.2)

private theorem isOneFactor_boolPairPartner (t : ℕ) :
    (⊤ : SimpleGraph (Fin t × Bool)).IsOneFactor (boolPairPartner t) :=
  ⟨fun ⟨_, c⟩ ↦ by cases c <;> rfl, fun ⟨_, c⟩ ↦ by cases c <;> simp [boolPairPartner]⟩

private def fourCycleFun {t : ℕ} (p : {q : Fin t × Fin t // q.1 < q.2}) (i : Fin 4) :
    Fin t × Bool :=
  if i.val = 0 then (p.val.1, false) else if i.val = 1 then (p.val.2, false)
  else if i.val = 2 then (p.val.1, true) else (p.val.2, true)

private def fourCycleEmb {t : ℕ} (p : {q : Fin t × Fin t // q.1 < q.2}) : Fin 4 ↪ Fin t × Bool where
  toFun := fourCycleFun p
  inj' i j hij := by
    have hne : p.val.1 ≠ p.val.2 := p.property.ne
    fin_cases i <;> fin_cases j <;> simp_all [fourCycleFun]

@[simp] private lemma fourCycleEmb_apply {t : ℕ} (p : {q : Fin t × Fin t // q.1 < q.2})
    (i : Fin 4) : fourCycleEmb p i = fourCycleFun p i := rfl

private lemma map_fourCycleEmb_adj_iff {t : ℕ} (p : {q : Fin t × Fin t // q.1 < q.2})
    (u v : Fin t × Bool) :
    ((cycleGraph 4).map (fourCycleEmb p)).Adj u v ↔ s(u.1, v.1) = s(p.val.1, p.val.2) := by
  rw [(cycleGraph 4).map_adj (fourCycleEmb p) u v]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    rw [Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;>
      try { exact absurd hab (by decide) } <;> simp [fourCycleFun]
  · intro hs
    rw [Sym2.eq_iff] at hs
    rcases u with ⟨u₁, c₁⟩; rcases v with ⟨v₁, c₂⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨if c₁ then 2 else 0, if c₂ then 3 else 1,
        by cases c₁ <;> cases c₂ <;> decide,
        by cases c₁ <;> rfl, by cases c₂ <;> rfl⟩
    · exact ⟨if c₁ then 3 else 1, if c₂ then 2 else 0,
        by cases c₁ <;> cases c₂ <;> decide,
        by cases c₁ <;> rfl, by cases c₂ <;> rfl⟩

private def fourCycleCopy {t : ℕ} (p : {q : Fin t × Fin t // q.1 < q.2}) :
    Copy (cycleGraph 4)
      ((⊤ : SimpleGraph (Fin t × Bool)) \ (isOneFactor_boolPairPartner t).toSimpleGraph) where
  toHom :=
    { toFun := fourCycleEmb p
      map_rel' := by
        intro a b hab
        have hne : p.val.1 ≠ p.val.2 := p.property.ne
        rw [sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]
        fin_cases a <;> fin_cases b <;>
          try { exact absurd hab (by decide) } <;>
          simp [fourCycleFun, boolPairPartner, hne, hne.symm] }
  injective' := (fourCycleEmb p).injective

/-- Deleting any `1`-factor `I` from a finite complete graph of even order at least `4` yields a
graph that admits a `4`-cycle decomposition (`cycleGraph 4`). -/
theorem even_four_cycle_decomposition {V : Type*} [Fintype V]
    (hm : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph 4) := by
  obtain ⟨m, hm'⟩ := hm
  let t := m - 2 + 2
  have hdecomp : ((⊤ : SimpleGraph (Fin t × Bool)) \
      (isOneFactor_boolPairPartner t).toSimpleGraph).IsHDecomposition (cycleGraph 4)
        (fun p ↦ (fourCycleCopy p).toSubgraph) := by
    refine IsHDecomposition.of_copy (fourCycleCopy (t := t))
      (fun p₁ p₂ hp ↦ ?_) (fun u v huv ↦ ?_)
    · dsimp only; rw [SimpleGraph.disjoint_left]; intro u v h₁ h₂
      have hs := ((map_fourCycleEmb_adj_iff p₁ u v).mp h₁).symm.trans
        ((map_fourCycleEmb_adj_iff p₂ u v).mp h₂)
      rw [Sym2.eq_iff] at hs; apply hp
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext ha hb)
      · exfalso; have := p₁.property; have := p₂.property; omega
    · rw [sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj] at huv
      rcases huv with ⟨hne, hnotp⟩
      have hne1 : u.1 ≠ v.1 := fun heq ↦ by
        rcases u with ⟨a, c₁⟩; rcases v with ⟨b, c₂⟩
        dsimp at heq; subst heq
        cases c₁ <;> cases c₂ <;> [exact hne rfl; exact hnotp rfl; exact hnotp rfl; exact hne rfl]
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact ⟨⟨(u.1, v.1), hlt⟩, (map_fourCycleEmb_adj_iff ⟨(u.1, v.1), hlt⟩ u v).mpr rfl⟩
      · exact ⟨⟨(v.1, u.1), hgt⟩, (map_fourCycleEmb_adj_iff ⟨(v.1, u.1), hgt⟩ u v).mpr Sym2.eq_swap⟩
  have hcard : Fintype.card (Fin t × Bool) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; dsimp [t]; omega
  obtain ⟨eG⟩ := completeGraph_sdiff_iso_of_isKFactor_one hcard
    (isOneFactor_boolPairPartner t).isKFactor_toSimpleGraph hI
  exact hdecomp.hasExactHDecomposition.hasHDecomposition.congr eG Iso.refl

end Walecki

section Witnesses

/-- Concrete odd Walecki witness: `completeGraph (Fin 5)` decomposes into `2` edge-disjoint
`5`-cycles. -/
theorem hasExactHDecomposition_completeGraph_fin_five :
    (completeGraph (Fin 5)).HasExactHDecomposition (cycleGraph 5) 2 :=
  walecki_odd_cycle_decomposition (V := Fin 5) (by decide) (by decide)

/-- Concrete even Walecki and `4`-cycle witness on `Fin 6`: there exists a `1`-factor `I` of
`completeGraph (Fin 6)` such that `completeGraph (Fin 6) \ I` decomposes into `2` `6`-cycles,
admits a `4`-cycle decomposition, and is `(1, 4)`-factorable. -/
theorem exists_oneFactor_sdiff_cycle_decompositions_fin_six :
    ∃ I : SimpleGraph (Fin 6),
      (completeGraph (Fin 6)).IsKFactor I 1 ∧
      (completeGraph (Fin 6) \ I).HasExactHDecomposition (cycleGraph 6) 2 ∧
      (completeGraph (Fin 6) \ I).HasHDecomposition (cycleGraph 4) ∧
      (completeGraph (Fin 6) \ I).IsKFactorable 1 4 := by
  let μ : Fin 6 → Fin 6 := fun i ↦ i + 3
  have hμ : (completeGraph (Fin 6)).IsOneFactor μ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  have hI : (completeGraph (Fin 6)).IsKFactor hμ.toSimpleGraph 1 := hμ.isKFactor_toSimpleGraph
  exact ⟨hμ.toSimpleGraph, hI,
    walecki_even_cycle_decomposition (V := Fin 6) (by decide) (by decide) hI,
    even_four_cycle_decomposition (V := Fin 6) (by decide) (by decide) hI,
    completeGraph_sdiff_isKFactorable_one hI⟩

/-- Degree-parity non-existence witness: `completeGraph (Fin 4)` does not admit a triangle
(`cycleGraph 3`) decomposition because every vertex of `K₄` has odd degree `3`. -/
theorem not_hasHDecomposition_completeGraph_fin_four_cycleGraph_three :
    ¬ (completeGraph (Fin 4)).HasHDecomposition (cycleGraph 3) := fun h ↦ by
  have hdeg := (h.cycleGraph_necessity (by decide)).2 0
  rw [(by decide : (completeGraph (Fin 4)).degree 0 = 3)] at hdeg
  exact absurd hdeg (by decide)

/-- Edge-count divisibility non-existence witness: `completeGraph (Fin 5)` has even vertex degrees
(`4`) yet does not admit a triangle (`cycleGraph 3`) decomposition because `3 ∤ 10`. -/
theorem not_hasHDecomposition_completeGraph_fin_five_cycleGraph_three :
    ¬ (completeGraph (Fin 5)).HasHDecomposition (cycleGraph 3) := fun h ↦ by
  have hdvd := (h.cycleGraph_necessity (by decide)).1
  rw [(by decide : (completeGraph (Fin 5)).edgeFinset.card = 10)] at hdvd
  exact absurd hdvd (by decide)

end Witnesses

end SimpleGraph
