/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Lattice.Nat

/-!
# Bipartite Subgraph Number, Averaging Lower Bounds, and Deletion Surplus

Foundational theory of maximum bipartite subgraphs (`SimpleGraph.maxCutSize`) and the
minimum bipartite subgraph function `SimpleGraph.minBipartiteSubgraphSize` on finite simple
graphs:

1. **Bipartite subgraph characterization and `minBipartiteSubgraphSize`**:
   - `card_edgeFinset_le_maxCutSize_of_isBipartite`: every bipartite subgraph `H ≤ G` has at most
     `G.maxCutSize` edges.
   - `exists_bipartite_subgraph_card_edgeFinset_eq_maxCutSize`: every finite graph contains a
     spanning bipartite subgraph achieving `G.maxCutSize` edges.
   - `minBipartiteSubgraphSize`: the minimum of `G.maxCutSize` over all `n`-vertex simple graphs
     with `m` edges, with `minBipartiteSubgraphSize_le` and
     `exists_eq_minBipartiteSubgraphSize` for `m ≤ Nat.choose n 2`.
2. **Balanced-partition averaging lower bounds**:
   - `card_edgeFinset_le_two_mul_maxCutSize` and `card_edgeFinset_le_mul_sub_maxCutSize`:
     averaging over balanced subsets of size `⌊n / 2⌋` gives `m ≤ 2 * b(G)` and
     `m ≤ n * (2 * b(G) - m)` for `2 ≤ n`.
   - `exists_cut_indep_join` (and `exists_cut_indep_join_of_degree_lt`,
     `exists_cut_indep_join_three`, `exists_cut_indep_join_five`): averaging over balanced
     partitions of a set `L` and greedily assigning vertices of an independent set `S` with even
     degrees to the side with more neighbors.
3. **Vertex deletion, edge-endpoint deletion, and cut-vertex gluing**:
   - `maxCutSize_deleteVert`: deleting a vertex `v` loses `d(v)` edges and at most
     `⌊d(v) / 2⌋` max-cut surplus.
   - `maxCutSize_deleteEdge_endpoints`: deleting the endpoints `{u, v}` of an edge loses
     `d(u) + d(v) - 1` edges and increases `2 * b(G) - m` by at least `1`.
   - `maxCutSize_cutVertex_gluing`: gluing two induced subgraphs along a cut-vertex `v` yields
     `b(G₁) + b(G₂) ≤ b(G)` and `m₁ + m₂ = m`.
4. **Concrete witnesses** on `K₄` and `C₅`.

## Main declarations

- `SimpleGraph.card_edgeFinset_le_maxCutSize_of_isBipartite`,
  `SimpleGraph.exists_bipartite_subgraph_card_edgeFinset_eq_maxCutSize`,
  `SimpleGraph.le_maxCutSize_iff_exists_isBipartite`, `SimpleGraph.Iso.maxCutSize_eq`
- `SimpleGraph.minBipartiteSubgraphSize`, `SimpleGraph.minBipartiteSubgraphSize_def`,
  `SimpleGraph.minBipartiteSubgraphSize_le`, `SimpleGraph.minBipartiteSubgraphSize_le_of_card_eq`,
  `SimpleGraph.exists_eq_minBipartiteSubgraphSize`, `SimpleGraph.le_minBipartiteSubgraphSize`,
  `SimpleGraph.minBipartiteSubgraphSize_four_six`
- `SimpleGraph.card_edgeFinset_le_two_mul_maxCutSize`,
  `SimpleGraph.card_edgeFinset_le_mul_sub_maxCutSize`,
  `SimpleGraph.card_edgeFinset_le_mul_sub_maxCutSize_cycleGraph_five`
- `SimpleGraph.exists_cut_indep_join`, `SimpleGraph.exists_cut_indep_join_of_degree_lt`,
  `SimpleGraph.exists_cut_indep_join_three`, `SimpleGraph.exists_cut_indep_join_five`
- `SimpleGraph.maxCutSize_deleteVert`, `SimpleGraph.maxCutSize_deleteEdge_endpoints`,
  `SimpleGraph.maxCutSize_cutVertex_gluing`

## References

* Ashley Armbruster, Jieqi Di, Nicholas Hanson, Nathan Shank, *On proportional network
  connectivity*, arXiv:2106.16242 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

private lemma card_edgeFinset_congr_fintype {V : Type*} (G : SimpleGraph V)
    (h1 h2 : Fintype G.edgeSet) :
    (@edgeFinset V G h1).card = (@edgeFinset V G h2).card := by
  rw [Subsingleton.elim h1 h2]

private lemma card_edgeFinset_induce_congr {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Set V}
    (h : S₁ = S₂) (h1 : Fintype (G.induce S₁).edgeSet) (h2 : Fintype (G.induce S₂).edgeSet) :
    (@edgeFinset _ (G.induce S₁) h1).card = (@edgeFinset _ (G.induce S₂) h2).card := by
  subst h
  rw [Subsingleton.elim h1 h2]

private lemma cutEdgeCount_congr_decidable {V : Type*} (G : SimpleGraph V)
    (d1 d2 : DecidableRel G.Adj) (X Y : Finset V) :
    @cutEdgeCount V G d1 X Y = @cutEdgeCount V G d2 X Y := by
  simp only [cutEdgeCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

private lemma maxCutSize_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d1 d2 : DecidableRel G.Adj) :
    @maxCutSize V _ _ G d1 = @maxCutSize V _ _ G d2 := by
  simp only [maxCutSize_def, cutEdgeCount_congr_decidable G d1 d2]

private lemma maxCutSize_induce_congr {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S₁ S₂ : Set V} (h : S₁ = S₂)
    (hf1 : Fintype ↥S₁) (hd1 : DecidableRel (G.induce S₁).Adj)
    (hf2 : Fintype ↥S₂) (hd2 : DecidableRel (G.induce S₂).Adj) :
    @maxCutSize ↥S₁ hf1 _ (G.induce S₁) hd1 = @maxCutSize ↥S₂ hf2 _ (G.induce S₂) hd2 := by
  subst h
  rw [Subsingleton.elim hf1 hf2]
  exact maxCutSize_congr_decidable _ hd1 hd2

/-! ### 1. Bipartite Subgraph Characterization and `minBipartiteSubgraphSize` -/

section BipartiteSubgraphNumber

/-- Every bipartite subgraph `H ≤ G` of a finite graph has at most `G.maxCutSize` edges. -/
theorem card_edgeFinset_le_maxCutSize_of_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype H.edgeSet]
    (hHG : H ≤ G) (hH : H.IsBipartite) :
    H.edgeFinset.card ≤ G.maxCutSize := by
  obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hH
  let X : Finset V := (Set.toFinite s).toFinset
  have hXcoe : (X : Set V) = s := Set.Finite.coe_toFinset _
  have hsub : H.edgeFinset ⊆
      (G.between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he ⊢
    rw [between_adj, Finset.coe_compl, hXcoe]
    refine ⟨hHG he, ?_⟩
    rcases hst.mem_of_adj he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, Set.disjoint_right.mp hst.disjoint hv⟩
    · exact Or.inr ⟨Set.disjoint_right.mp hst.disjoint hu, hv⟩
  calc
    H.edgeFinset.card
        ≤ (G.between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset.card :=
      Finset.card_le_card hsub
    _ = G.cutEdgeCount X Xᶜ :=
      (G.cutEdgeCount_eq_card_edgeFinset_between disjoint_compl_right).symm
    _ ≤ G.maxCutSize := G.cutEdgeCount_compl_le_maxCutSize X

/-- Every finite graph `G` contains a spanning bipartite subgraph with `G.maxCutSize` edges. -/
theorem exists_bipartite_subgraph_card_edgeFinset_eq_maxCutSize
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.IsBipartite ∧ H.edgeFinset.card = G.maxCutSize := by
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  let H : SimpleGraph V := G.between (X : Set V) (Y : Set V)
  let decH : DecidableRel H.Adj := fun u v ↦
    decidable_of_iff (G.Adj u v ∧ (u ∈ X ∧ v ∈ Y ∨ u ∈ Y ∧ v ∈ X))
      (by simp [H, between_adj])
  refine ⟨H, decH, between_le, between_isBipartite (Finset.disjoint_coe.mpr hXY.1.1), ?_⟩
  have hcard : H.edgeFinset.card = G.cutEdgeCount X Y := by
    rw [SimpleGraph.edgeFinset_card,
      Fintype.card_congr (Equiv.refl _ : H.edgeSet ≃ (G.between (X : Set V) (Y : Set V)).edgeSet),
      ← SimpleGraph.edgeFinset_card]
    exact (card_edgeFinset_congr_fintype _ _ _).trans
      (G.cutEdgeCount_eq_card_edgeFinset_between hXY.1.1).symm
  exact hcard.trans ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY).2

/-- `k ≤ G.maxCutSize` if and only if `G` has a bipartite subgraph with at least `k` edges. -/
theorem le_maxCutSize_iff_exists_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    k ≤ G.maxCutSize ↔
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ H.IsBipartite ∧ k ≤ H.edgeFinset.card := by
  refine ⟨fun hk ↦ ?_, fun ⟨H, _, hHG, hH, hk⟩ ↦
    hk.trans (card_edgeFinset_le_maxCutSize_of_isBipartite hHG hH)⟩
  obtain ⟨H, decH, hHG, hH, hcard⟩ := G.exists_bipartite_subgraph_card_edgeFinset_eq_maxCutSize
  exact ⟨H, decH, hHG, hH, hcard ▸ hk⟩

private lemma maxCutSize_le_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.maxCutSize ≤ H.maxCutSize := by
  refine Finset.sup_le fun X _ ↦ ?_
  let X' : Finset W := X.map e.toEquiv.toEmbedding
  have hcut : G.cutEdgeCount X Xᶜ = H.cutEdgeCount X' X'ᶜ := by
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [interedges_def, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨Finset.mem_map_of_mem _ hp.1.1, Finset.mem_compl.mpr ?_⟩,
        e.map_rel_iff.mpr hp.2⟩
      intro hmem
      obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp hmem
      exact Finset.mem_compl.mp hp.1.2 (e.injective hweq ▸ hw)
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      ext
      · exact e.injective (Prod.ext_iff.mp h).1
      · exact e.injective (Prod.ext_iff.mp h).2
    · intro ⟨u', v'⟩ hp
      rw [interedges_def, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp.1.1
      have hadj : H.Adj (e u) v' := hp.2
      have hadj' : G.Adj u (e.symm v') := by simpa using e.symm.map_rel_iff.mpr hadj
      refine ⟨(u, e.symm v'),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr ?_⟩, hadj'⟩,
        by simp⟩
      intro hmem
      exact Finset.mem_compl.mp hp.1.2 (Finset.mem_map.mpr ⟨e.symm v', hmem, by simp⟩)
  rw [hcut]
  exact H.cutEdgeCount_compl_le_maxCutSize X'

/-- Graph isomorphisms preserve `SimpleGraph.maxCutSize`. -/
theorem Iso.maxCutSize_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.maxCutSize = H.maxCutSize :=
  le_antisymm (maxCutSize_le_of_iso e) (maxCutSize_le_of_iso e.symm)

/-- The minimum bipartite subgraph size `b(n, m)`: the minimum of `G.maxCutSize` over all
`n`-vertex simple graphs `G` with `m` edges. -/
noncomputable def minBipartiteSubgraphSize (n m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.edgeSet.ncard = m ∧ G.maxCutSize = k}

/-- Definitional expansion of `SimpleGraph.minBipartiteSubgraphSize`. -/
theorem minBipartiteSubgraphSize_def (n m : ℕ) :
    minBipartiteSubgraphSize n m =
      sInf {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.edgeSet.ncard = m ∧ G.maxCutSize = k} :=
  rfl

/-- Every `n`-vertex simple graph with `m` edges has
`minBipartiteSubgraphSize n m ≤ G.maxCutSize`. -/
theorem minBipartiteSubgraphSize_le {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = m) :
    minBipartiteSubgraphSize n m ≤ G.maxCutSize := by
  have hnc : G.edgeSet.ncard = m := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hm]
  exact Nat.sInf_le ⟨G, ‹_›, hnc, rfl⟩

/-- Every finite simple graph `G` on `n` vertices with `m` edges satisfies
`minBipartiteSubgraphSize n m ≤ G.maxCutSize`. -/
theorem minBipartiteSubgraphSize_le_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ}
    (hn : Fintype.card V = n) (hm : G.edgeFinset.card = m) :
    minBipartiteSubgraphSize n m ≤ G.maxCutSize := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  have heq : G'.edgeFinset.card = m := by rw [G.card_edgeFinset_map e.toEmbedding, hm]
  have hmax : G'.maxCutSize = G.maxCutSize := (Iso.map e G).symm.maxCutSize_eq
  rw [← hmax]
  exact minBipartiteSubgraphSize_le G' heq

/-- Whenever `m ≤ Nat.choose n 2`, there exists an `n`-vertex simple graph with `m` edges
achieving `G.maxCutSize = minBipartiteSubgraphSize n m`. -/
theorem exists_eq_minBipartiteSubgraphSize {n m : ℕ} (hm : m ≤ Nat.choose n 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = m ∧ G.maxCutSize = minBipartiteSubgraphSize n m := by
  have htop : m ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; exact hm
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq htop
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))
  let decG : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ s ∧ u ≠ v))
  have hG_eq : G.edgeFinset = s := by
    ext e
    rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨And.left, fun he ↦ ⟨he, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset
      (hs_sub he)⟩⟩
  have hG_ncard : G.edgeSet.ncard = m := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hG_eq, hs_card]
  have hmem : minBipartiteSubgraphSize n m ∈
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.edgeSet.ncard = m ∧ G.maxCutSize = k} :=
    Nat.sInf_mem ⟨G.maxCutSize, G, decG, hG_ncard, rfl⟩
  rcases hmem with ⟨G', decG', hnc, hmax⟩
  exact ⟨G', decG', by rw [← G'.coe_edgeFinset, Set.ncard_coe_finset] at hnc; exact hnc, hmax⟩

/-- For `m ≤ Nat.choose n 2`, `k ≤ minBipartiteSubgraphSize n m` holds whenever `k ≤ G.maxCutSize`
for all `n`-vertex graphs with `m` edges. -/
theorem le_minBipartiteSubgraphSize {n m k : ℕ} (hm : m ≤ Nat.choose n 2)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = m → k ≤ G.maxCutSize) :
    k ≤ minBipartiteSubgraphSize n m := by
  obtain ⟨G, _, hcard, hmax⟩ := exists_eq_minBipartiteSubgraphSize (n := n) (m := m) hm
  exact hmax ▸ h G hcard

end BipartiteSubgraphNumber

/-! ### 2. Balanced-Partition Averaging Lower Bounds -/

section AveragingBounds

private lemma card_filter_powersetCard_mem_notMem {V : Type*} [DecidableEq V]
    (L : Finset V) {u v : V} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (q : ℕ) (hq : 1 ≤ q) :
    ((L.powersetCard q).filter fun X ↦ u ∈ X ∧ v ∉ X).card =
      Nat.choose (L.card - 2) (q - 1) := by
  have hfilt : (L.powersetCard q).filter (fun X ↦ u ∈ X ∧ v ∉ X) =
      ((L.erase v).powersetCard q).filter ({u} ⊆ ·) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff,
      Finset.subset_erase]
    tauto
  rw [hfilt, Finset.card_filter_powersetCard_subset {u} (L.erase v) q
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨huv, hu⟩))
    (by simpa using hq), Finset.card_erase_of_mem hv, Finset.card_singleton, Nat.sub_sub]

private lemma cutEdgeCount_sdiff_eq_card_filter_induce {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L X : Finset V} (hXL : X ⊆ L) :
    G.cutEdgeCount X (L \ X) =
      ((G.induce (L : Set V)).edgeFinset.filter fun e ↦
        ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∈ X) ∧
          ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∉ X)).card := by
  refine Finset.card_bij (fun p hp ↦
    s(⟨p.1, hXL (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
      ⟨p.2, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1⟩))
    ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
    simp only [Finset.mem_filter, mem_edgeFinset]
    refine ⟨hp.2, fun h1 ↦ hp.1.2.2 (h1 ⟨v, hp.1.2.1⟩ (Sym2.mem_mk_right _ _)),
      fun h2 ↦ h2 ⟨u, hXL hp.1.1⟩ (Sym2.mem_mk_left _ _) hp.1.1⟩
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rw [interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · ext
      · exact congrArg Subtype.val h1
      · exact congrArg Subtype.val h2
    · have huv : u₁ = v₂ := congrArg Subtype.val h1
      exact (hp₂.1.2.2 (huv ▸ hp₁.1.1)).elim
  · intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u.val v.val := he.1
    by_cases huX : u.val ∈ X
    · have hvX : v.val ∉ X := fun hvX ↦ he.2.1 fun w hw ↦ by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      refine ⟨(u.val, v.val), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨huX, Finset.mem_sdiff.mpr ⟨v.property, hvX⟩⟩, hadj⟩, rfl⟩
    · have hvX : v.val ∈ X := by
        by_contra hvX
        exact he.2.2 fun w hw ↦ by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      refine ⟨(v.val, u.val), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hvX, Finset.mem_sdiff.mpr ⟨u.property, huX⟩⟩, hadj.symm⟩, Sym2.eq_swap⟩

private lemma sum_powersetCard_cutEdgeCount {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (q : ℕ) (hq : 1 ≤ q) :
    ∑ X ∈ L.powersetCard q, G.cutEdgeCount X (L \ X) =
      2 * Nat.choose (L.card - 2) (q - 1) * (G.induce (L : Set V)).edgeFinset.card := by
  let E_L := (G.induce (L : Set V)).edgeFinset
  have hswap : ∑ X ∈ L.powersetCard q, G.cutEdgeCount X (L \ X) =
      ∑ e ∈ E_L, ((L.powersetCard q).filter fun X ↦
        ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∈ X) ∧
          ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∉ X)).card := by
    have h1 : ∑ X ∈ L.powersetCard q, G.cutEdgeCount X (L \ X) =
        ∑ X ∈ L.powersetCard q, ∑ e ∈ E_L,
          if ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∈ X) ∧
              ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∉ X) then 1 else 0 := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [cutEdgeCount_sdiff_eq_card_filter_induce G (Finset.mem_powersetCard.mp hX).1,
        Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_filter]
  rw [hswap]
  have hterm : ∀ e ∈ E_L,
      ((L.powersetCard q).filter fun X ↦
        ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∈ X) ∧
          ¬ (∀ w : ↥(L : Set V), w ∈ e → (w : V) ∉ X)).card =
        2 * Nat.choose (L.card - 2) (q - 1) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : u.val ≠ v.val := G.ne_of_adj he
    have hunion : (L.powersetCard q).filter
        (fun X ↦ ¬ (∀ w : ↥(L : Set V), w ∈ s(u, v) → (w : V) ∈ X) ∧
          ¬ (∀ w : ↥(L : Set V), w ∈ s(u, v) → (w : V) ∉ X)) =
        (L.powersetCard q).filter (fun X ↦ u.val ∈ X ∧ v.val ∉ X) ∪
          (L.powersetCard q).filter (fun X ↦ v.val ∈ X ∧ u.val ∉ X) := by
      ext X
      simp only [Finset.mem_union, Finset.mem_filter, Sym2.mem_iff]
      constructor
      · rintro ⟨hX, h1, h2⟩
        by_cases hu : u.val ∈ X
        · exact Or.inl ⟨hX, hu, fun hv ↦ h1 fun w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
        · have hv : v.val ∈ X := by
            by_contra hv
            exact h2 fun w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)
          exact Or.inr ⟨hX, hv, hu⟩
      · rintro (⟨hX, hu, hv⟩ | ⟨hX, hv, hu⟩)
        · exact ⟨hX, fun h ↦ hv (h v (Or.inr rfl)), fun h ↦ h u (Or.inl rfl) hu⟩
        · exact ⟨hX, fun h ↦ hu (h u (Or.inl rfl)), fun h ↦ h v (Or.inr rfl) hv⟩
    have hdisj : Disjoint ((L.powersetCard q).filter fun X ↦ u.val ∈ X ∧ v.val ∉ X)
        ((L.powersetCard q).filter fun X ↦ v.val ∈ X ∧ u.val ∉ X) := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_filter_powersetCard_mem_notMem L u.property v.property huv q hq,
      card_filter_powersetCard_mem_notMem L v.property u.property huv.symm q hq, two_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma choose_two_mul_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [show 2 * k + 1 = (k + 1) + k by omega]; exact Nat.choose_symm_add
  have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.succ_eq_add_one, hsym, ← two_mul]
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  nlinarith

private lemma choose_two_mul_add_three (k : ℕ) :
    (k + 2) * Nat.choose (2 * k + 3) (k + 1) =
      2 * (2 * k + 3) * Nat.choose (2 * k + 1) k := by
  have h1 : (2 * k + 3) * Nat.choose (2 * k + 2) (k + 1) =
      Nat.choose (2 * k + 3) (k + 1) * (k + 2) := by
    rw [Nat.choose_symm_of_eq_add (by omega : 2 * k + 3 = (k + 1) + (k + 2))]
    exact Nat.add_one_mul_choose_eq (2 * k + 2) (k + 1)
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [show 2 * k + 1 = (k + 1) + k by omega]; exact Nat.choose_symm_add
  have h2 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.succ_eq_add_one, hsym, ← two_mul]
  nlinarith

private lemma choose_edge_averaging_bound {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.choose (n - 2) (n / 2 - 1) ≤ Nat.choose n (n / 2) ∧
      Nat.choose n (n / 2) ≤ 4 * Nat.choose (n - 2) (n / 2 - 1) ∧
      Nat.choose n (n / 2) ≤ n * (4 * Nat.choose (n - 2) (n / 2 - 1) - Nat.choose n (n / 2)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show (2 * (k + 1)) / 2 = k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
      show k + 1 - 1 = k by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    set N := Nat.choose (2 * k + 2) (k + 1)
    set C := 2 * Nat.choose (2 * k) k
    have hid' : (k + 1) * N = (2 * k + 1) * C := by
      dsimp [N, C]; linarith [choose_two_mul_succ k]
    have hCN : C ≤ N := Nat.le_of_mul_le_mul_left
      (by rw [hid']; exact Nat.mul_le_mul_right C (by omega)) (Nat.succ_pos k)
    have hN2C : N ≤ 2 * C := Nat.le_of_mul_le_mul_left
      (by rw [hid', show (k + 1) * (2 * C) = (2 * k + 2) * C by ring]
          exact Nat.mul_le_mul_right C (by omega)) (Nat.succ_pos k)
    rw [show 4 * Nat.choose (2 * k) k = 2 * C by dsimp [C]; ring]
    have hdiff : (2 * k + 2) * (2 * C - N) = N + (2 * C - N) := by
      have hidZ : ((k : ℤ) + 1) * N = (2 * k + 1) * C := by exact_mod_cast hid'
      zify [hN2C]; linarith
    exact ⟨hCN, hN2C, by omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show (2 * (k + 1) + 1) / 2 = k + 1 by omega,
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega,
      show k + 1 - 1 = k by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    set N := Nat.choose (2 * k + 3) (k + 1)
    set C := 2 * Nat.choose (2 * k + 1) k
    have hid' : (k + 2) * N = (2 * k + 3) * C := by
      dsimp [N, C]; linarith [choose_two_mul_add_three k]
    have hCN : C ≤ N := Nat.le_of_mul_le_mul_left
      (by rw [hid']; exact Nat.mul_le_mul_right C (by omega)) (Nat.succ_pos (k + 1))
    have hN2C : N ≤ 2 * C := Nat.le_of_mul_le_mul_left
      (by rw [hid', show (k + 2) * (2 * C) = (2 * k + 4) * C by ring]
          exact Nat.mul_le_mul_right C (by omega)) (Nat.succ_pos (k + 1))
    rw [show 4 * Nat.choose (2 * k + 1) k = 2 * C by dsimp [C]; ring]
    have hdiff : (2 * k + 3) * (2 * C - N) = N := by
      have hidZ : ((k : ℤ) + 2) * N = (2 * k + 3) * C := by exact_mod_cast hid'
      zify [hN2C]; linarith
    exact ⟨hCN, hN2C, by omega⟩

private lemma card_edgeFinset_induce_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  classical
  have h := G.card_filter_edgeFinset_toFinset_subset Finset.univ
  simp only [Finset.subset_univ, Finset.filter_true] at h
  exact (card_edgeFinset_congr_fintype _ _ _).trans h.symm

/-- Every finite graph `G` has `#G.edgeFinset ≤ 2 * G.maxCutSize`. -/
theorem card_edgeFinset_le_two_mul_maxCutSize
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ 2 * G.maxCutSize := by
  by_cases hn : Fintype.card V ≤ 1
  · have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
    have hc0 : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  · push Not at hn
    set n := Fintype.card V
    set q := n / 2
    have hq : 1 ≤ q := by omega
    set N := Nat.choose n q
    have hN_pos : 0 < N := Nat.choose_pos (Nat.div_le_self n 2)
    have hsum : 2 * Nat.choose (n - 2) (q - 1) * G.edgeFinset.card =
        ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ := by
      have hL := sum_powersetCard_cutEdgeCount G Finset.univ q hq
      have hcard := card_edgeFinset_induce_univ G
      have hcompl : ∀ X : Finset V, (Finset.univ : Finset V) \ X = Xᶜ := fun X ↦ by ext v; simp
      simpa [n, q, hcard, hcompl] using hL.symm
    have hle_sum : ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ ≤
        N * G.maxCutSize := by
      calc ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ
          ≤ ∑ _X ∈ (Finset.univ : Finset V).powersetCard q, G.maxCutSize :=
            Finset.sum_le_sum fun X _ ↦ G.cutEdgeCount_compl_le_maxCutSize X
        _ = N * G.maxCutSize := by simp [N, n, q]
    have hN2C : N ≤ 2 * (2 * Nat.choose (n - 2) (q - 1)) := by
      dsimp [N, q]
      simpa [show 4 * (n - 2).choose (n / 2 - 1) = 2 * (2 * (n - 2).choose (n / 2 - 1)) by ring]
        using (choose_edge_averaging_bound hn).2.1
    have hmul : N * G.edgeFinset.card ≤ N * (2 * G.maxCutSize) := by
      calc N * G.edgeFinset.card
          ≤ 2 * (2 * Nat.choose (n - 2) (q - 1) * G.edgeFinset.card) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hN2C
        _ ≤ 2 * (N * G.maxCutSize) := Nat.mul_le_mul_left 2 (hsum ▸ hle_sum)
        _ = N * (2 * G.maxCutSize) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hN_pos

/-- **Balanced-partition averaging lower bound.** For any finite simple graph `G` on `n ≥ 2`
vertices with `m` edges, `m ≤ n * (2 * G.maxCutSize - m)`. -/
theorem card_edgeFinset_le_mul_sub_maxCutSize
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ Fintype.card V * (2 * G.maxCutSize - G.edgeFinset.card) := by
  set n := Fintype.card V
  set q := n / 2
  have hq : 1 ≤ q := by omega
  set N := Nat.choose n q
  set C := 2 * Nat.choose (n - 2) (q - 1)
  have hN_pos : 0 < N := Nat.choose_pos (Nat.div_le_self n 2)
  have hsum : C * G.edgeFinset.card =
      ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ := by
    have hL := sum_powersetCard_cutEdgeCount G Finset.univ q hq
    have hcard := card_edgeFinset_induce_univ G
    have hcompl : ∀ X : Finset V, (Finset.univ : Finset V) \ X = Xᶜ := fun X ↦ by ext v; simp
    simpa [n, q, C, hcard, hcompl] using hL.symm
  have hle_sum : ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ ≤
      N * G.maxCutSize := by
    calc ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ
        ≤ ∑ _X ∈ (Finset.univ : Finset V).powersetCard q, G.maxCutSize :=
          Finset.sum_le_sum fun X _ ↦ G.cutEdgeCount_compl_le_maxCutSize X
      _ = N * G.maxCutSize := by simp [N, n, q]
  have havg' : N ≤ n * (2 * C - N) := by
    dsimp [n, q, C]
    simpa [show 4 * (n - 2).choose (n / 2 - 1) = 2 * (2 * (n - 2).choose (n / 2 - 1)) by ring]
      using (choose_edge_averaging_bound hn).2.2
  have hC_diff : (2 * C - N) * G.edgeFinset.card ≤ N * (2 * G.maxCutSize - G.edgeFinset.card) := by
    calc (2 * C - N) * G.edgeFinset.card
        = 2 * (C * G.edgeFinset.card) - N * G.edgeFinset.card := by
          rw [Nat.mul_sub_right_distrib, mul_assoc]
      _ ≤ 2 * (N * G.maxCutSize) - N * G.edgeFinset.card :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hsum ▸ hle_sum)) _
      _ = N * (2 * G.maxCutSize - G.edgeFinset.card) := by
          rw [Nat.mul_sub_left_distrib, mul_left_comm]
  have hmul : N * G.edgeFinset.card ≤ N * (n * (2 * G.maxCutSize - G.edgeFinset.card)) := by
    calc N * G.edgeFinset.card
        ≤ n * (2 * C - N) * G.edgeFinset.card := Nat.mul_le_mul_right _ havg'
      _ ≤ n * (N * (2 * G.maxCutSize - G.edgeFinset.card)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left n hC_diff
      _ = N * (n * (2 * G.maxCutSize - G.edgeFinset.card)) := Nat.mul_left_comm _ _ _
  exact Nat.le_of_mul_le_mul_left hmul hN_pos

private lemma choose_mul_choose_even_le {q t : ℕ} (hq : 2 ≤ q) (ht1 : 1 ≤ t) (ht2 : t ≤ q - 1) :
    Nat.choose (2 * t) t * Nat.choose (2 * (q - t)) (q - t) ≤
      2 * Nat.choose (2 * q - 2) (q - 1) := by
  let f : ℕ → ℕ := fun x ↦ Nat.choose (2 * x) x * Nat.choose (2 * (q - x)) (q - x)
  have hf_step : ∀ x, 1 ≤ x → 2 * x + 1 ≤ q → f (x + 1) ≤ f x := by
    intro x hx1 hx2
    set s := q - x - 1
    have hqx : q - x = s + 1 := by omega
    have hqx1 : q - (x + 1) = s := by omega
    have hxs : x ≤ s := by omega
    have h1 := choose_two_mul_succ x
    have h2 := choose_two_mul_succ s
    have hmul : (x + 1) * (s + 1) * f (x + 1) ≤ (x + 1) * (s + 1) * f x := by
      dsimp [f]
      rw [hqx, hqx1, show 2 * (x + 1) = 2 * x + 2 by omega, show 2 * (s + 1) = 2 * s + 2 by omega]
      calc
        (x + 1) * (s + 1) * (Nat.choose (2 * x + 2) (x + 1) * Nat.choose (2 * s) s)
            = (s + 1) * Nat.choose (2 * s) s *
                ((x + 1) * Nat.choose (2 * x + 2) (x + 1)) := by ring
        _ = 2 * (2 * x + 1) * (s + 1) * (Nat.choose (2 * x) x * Nat.choose (2 * s) s) := by
            rw [h1]; ring
        _ ≤ 2 * (2 * s + 1) * (x + 1) * (Nat.choose (2 * x) x * Nat.choose (2 * s) s) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = (x + 1) * Nat.choose (2 * x) x * (2 * (2 * s + 1) * Nat.choose (2 * s) s) := by ring
        _ = (x + 1) * (s + 1) * (Nat.choose (2 * x) x * Nat.choose (2 * s + 2) (s + 1)) := by
            rw [← h2]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hf_half : ∀ x, 1 ≤ x → 2 * x ≤ q → f x ≤ f 1 := by
    intro x hx1 hx2
    induction x with
    | zero => omega
    | succ x ih =>
      rcases eq_or_lt_of_le hx1 with h1 | hxgt
      · rw [← h1]
      · exact (hf_step x (by omega) (by omega)).trans (ih (by omega) (by omega))
  have hf1 : f 1 = 2 * Nat.choose (2 * q - 2) (q - 1) := by simp [f, Nat.mul_sub_left_distrib]
  change f t ≤ 2 * Nat.choose (2 * q - 2) (q - 1)
  rw [← hf1]
  by_cases hhalf : 2 * t ≤ q
  · exact hf_half t ht1 hhalf
  · have hsymm : f t = f (q - t) := by
      dsimp [f]; rw [show q - (q - t) = t by omega, mul_comm]
    rw [hsymm]
    exact hf_half (q - t) (by omega) (by omega)

private lemma choose_mul_choose_odd_le {q t : ℕ} (hq : 1 ≤ q) (ht1 : 1 ≤ t) (ht2 : t ≤ q) :
    Nat.choose (2 * t) t * Nat.choose (2 * (q - t) + 1) (q - t) ≤
      2 * Nat.choose (2 * q - 1) (q - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  let g : ℕ → ℕ := fun x ↦ Nat.choose (2 * x) x * Nat.choose (2 * (k + 1 - x) + 1) (k + 1 - x)
  have hg_step : ∀ x, 1 ≤ x → x + 1 ≤ k + 1 →
      (x + 1) * (2 * (k + 1 - (x + 1)) + 3) * g (x + 1) =
        (2 * x + 1) * ((k + 1 - (x + 1)) + 2) * g x := by
    intro x _ hx2
    set s := k + 1 - (x + 1)
    have hqx : k + 1 - x = s + 1 := by omega
    have h1 := choose_two_mul_succ x
    have h2 := choose_two_mul_add_three s
    dsimp [g]
    rw [hqx, show 2 * (x + 1) = 2 * x + 2 by omega, show 2 * (s + 1) + 1 = 2 * s + 3 by omega]
    calc
      (x + 1) * (2 * s + 3) * (Nat.choose (2 * x + 2) (x + 1) * Nat.choose (2 * s + 1) s)
          = (2 * s + 3) * Nat.choose (2 * s + 1) s *
              ((x + 1) * Nat.choose (2 * x + 2) (x + 1)) := by ring
      _ = (2 * x + 1) * Nat.choose (2 * x) x * (2 * (2 * s + 3) * Nat.choose (2 * s + 1) s) := by
          rw [h1]; ring
      _ = (2 * x + 1) * (s + 2) * (Nat.choose (2 * x) x * Nat.choose (2 * s + 3) (s + 1)) := by
          rw [← h2]; ring
  have hg_down : ∀ x, 1 ≤ x → 2 * x ≤ k + 1 → g x ≤ g 1 := by
    intro x hx1 hx2
    induction x with
    | zero => omega
    | succ x ih =>
      rcases eq_or_lt_of_le hx1 with h1 | hxgt
      · rw [← h1]
      · have hstep := hg_step x (by omega) (by omega)
        set s := k + 1 - (x + 1)
        have hxs : x ≤ s + 1 := by omega
        have hineq : (2 * x + 1) * (s + 2) ≤ (x + 1) * (2 * s + 3) := by nlinarith
        exact (Nat.le_of_mul_le_mul_left (hstep.symm ▸ Nat.mul_le_mul_right _ hineq)
          (by positivity)).trans (ih (by omega) (by omega))
  have hg_up : ∀ d x, 1 ≤ x → k + 1 ≤ 2 * x → x + d ≤ k + 1 → g x ≤ g (x + d) := by
    intro d
    induction d with
    | zero => intro x _ _ _; simp
    | succ d ih =>
      intro x hx1 hx2 hxd
      have hstep := hg_step (x + d) (by omega) (by omega)
      set s := k + 1 - (x + d + 1)
      have hsx : s + 1 ≤ x + d := by omega
      have hineq : (x + d + 1) * (2 * s + 3) ≤ (2 * (x + d) + 1) * (s + 2) := by nlinarith
      exact (ih x hx1 hx2 (by omega)).trans (Nat.le_of_mul_le_mul_left
        (hstep ▸ Nat.mul_le_mul_right _ hineq) (by positivity))
  have hg1 : g 1 = 2 * Nat.choose (2 * k + 1) k := by simp [g]
  have hgq : g (k + 1) = g 1 := by
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      rw [show 2 * k + 1 = (k + 1) + k by omega]; exact Nat.choose_symm_add
    have h2q : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
        Nat.succ_eq_add_one, hsym, ← two_mul]
    simp [g, hg1, h2q]
  change g t ≤ 2 * Nat.choose (2 * (k + 1) - 1) (k + 1 - 1)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega, ← hg1]
  by_cases hhalf : 2 * t ≤ k + 1
  · exact hg_down t ht1 hhalf
  · have hup := hg_up (k + 1 - t) t ht1 (by omega) (by omega)
    rw [show t + (k + 1 - t) = k + 1 by omega, hgq] at hup
    exact hup

private lemma choose_mul_choose_le_two_mul_choose {n t : ℕ}
    (hn : 3 ≤ n) (ht1 : 1 ≤ t) (ht2 : 2 * t < n) :
    Nat.choose (2 * t) t * Nat.choose (n - 2 * t) (n / 2 - t) ≤
      2 * Nat.choose (n - 2) (n / 2 - 1) := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [show (2 * q) / 2 = q by omega, show 2 * q - 2 * t = 2 * (q - t) by omega]
    exact choose_mul_choose_even_le (by omega) ht1 (by omega)
  · rw [show (2 * q + 1) / 2 = q by omega, show 2 * q + 1 - 2 * t = 2 * (q - t) + 1 by omega]
    exact choose_mul_choose_odd_le (by omega) ht1 (by omega)

private lemma card_filter_powersetCard_inter_card_eq {V : Type*} [DecidableEq V]
    (L A : Finset V) (hAL : A ⊆ L) {q t : ℕ} (htq : t ≤ q) :
    ((L.powersetCard q).filter fun X ↦ (X ∩ A).card = t).card =
      Nat.choose A.card t * Nat.choose (L.card - A.card) (q - t) := by
  rw [← Finset.card_sdiff_of_subset hAL, ← Finset.card_powersetCard (q - t) (L \ A),
    ← Finset.card_powersetCard t A, ← Finset.card_product]
  refine Finset.card_bij (fun X _ ↦ (X ∩ A, X \ A)) ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hX.2⟩,
      ⟨Finset.sdiff_subset_sdiff hX.1.1 subset_rfl, ?_⟩⟩
    dsimp; have hadd := Finset.card_sdiff_add_card_inter X A; omega
  · intro X₁ _ X₂ _ h
    have hi : X₁ ∩ A = X₂ ∩ A := (Prod.ext_iff.mp h).1
    have hs : X₁ \ A = X₂ \ A := (Prod.ext_iff.mp h).2
    ext w
    have h1 : w ∈ (X₁ ∩ A) ∪ (X₁ \ A) ↔ w ∈ (X₂ ∩ A) ∪ (X₂ \ A) := by rw [hi, hs]
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1
    tauto
  · intro ⟨Y, Z⟩ hYZ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hYZ
    have hdisj : Disjoint Y Z := disjoint_sdiff_self_right.mono hYZ.1.1 hYZ.2.1
    have hdisjZA : Disjoint Z A := disjoint_sdiff_self_left.mono_left hYZ.2.1
    have hinter : (Y ∪ Z) ∩ A = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hYZ.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjZA, Finset.union_empty]
    have hsdiff : (Y ∪ Z) \ A = Z := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hYZ.1.1,
        Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr hdisjZA]
    refine ⟨Y ∪ Z, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hYZ.1.1.trans hAL) (hYZ.2.1.trans Finset.sdiff_subset), ?_⟩, ?_⟩,
      Prod.ext hinter hsdiff⟩
    · rw [Finset.card_union_of_disjoint hdisj, hYZ.1.2, hYZ.2.2]; omega
    · rw [hinter, hYZ.1.2]

private lemma sum_powersetCard_max_degreeIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} (hL : 3 ≤ L.card)
    {v : V} (hv_nbr : G.neighborFinset v ⊆ L) (hv_even : Even (G.degree v))
    (hv_ge : 2 ≤ G.degree v) :
    let q := L.card / 2
    let N := Nat.choose L.card q
    let C := 2 * Nat.choose (L.card - 2) (q - 1)
    N * G.degree v + (if G.degree v < L.card then 2 * (N - C) else 0) ≤
      2 * ∑ X ∈ L.powersetCard q, max (G.degreeIn X v) (G.degreeIn (L \ X) v) := by
  intro q N C
  obtain ⟨t, ht_eq⟩ := hv_even
  have hdeg_eq : G.degree v = 2 * t := by omega
  have ht1 : 1 ≤ t := by omega
  have hA_card : (G.neighborFinset v).card = 2 * t := by
    rw [G.card_neighborFinset_eq_degree, hdeg_eq]
  have hdeg_le : G.degree v ≤ L.card := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hv_nbr
  have htq : t ≤ q := by omega
  have hsplit : ∀ X ∈ L.powersetCard q,
      G.degreeIn X v + G.degreeIn (L \ X) v = 2 * t := by
    intro X hX
    rw [← G.degreeIn_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hX).1,
      degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.inter_eq_left.mpr hv_nbr, hA_card]
  have hdegIn_inter : ∀ X : Finset V, G.degreeIn X v = (X ∩ G.neighborFinset v).card := fun X ↦ by
    rw [degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.inter_comm]
  have hbase : N * G.degree v ≤
      2 * ∑ X ∈ L.powersetCard q, max (G.degreeIn X v) (G.degreeIn (L \ X) v) := by
    rw [Finset.mul_sum]
    calc
      N * G.degree v = ∑ _X ∈ L.powersetCard q, G.degree v := by simp [N]
      _ ≤ ∑ X ∈ L.powersetCard q, 2 * max (G.degreeIn X v) (G.degreeIn (L \ X) v) := by
        refine Finset.sum_le_sum fun X hX ↦ ?_
        have hs := hsplit X hX
        rcases le_total (G.degreeIn X v) (G.degreeIn (L \ X) v) with hle | hle <;>
          simp [hle] <;> omega
  split_ifs with hlt
  · have hpoint : ∀ X ∈ L.powersetCard q,
        2 * t + (if (X ∩ G.neighborFinset v).card = t then 0 else 2) ≤
          2 * max (G.degreeIn X v) (G.degreeIn (L \ X) v) := by
      intro X hX
      have hs := hsplit X hX
      rw [hdegIn_inter X] at hs ⊢
      rcases le_total ((X ∩ G.neighborFinset v).card) (G.degreeIn (L \ X) v) with hle | hle
      · rw [max_eq_right hle]; split_ifs <;> omega
      · rw [max_eq_left hle]; split_ifs <;> omega
    have hsum_le : ∑ X ∈ L.powersetCard q,
        (2 * t + (if (X ∩ G.neighborFinset v).card = t then 0 else 2)) ≤
        2 * ∑ X ∈ L.powersetCard q, max (G.degreeIn X v) (G.degreeIn (L \ X) v) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpoint
    have hsum_eval : ∑ X ∈ L.powersetCard q,
        (2 * t + (if (X ∩ G.neighborFinset v).card = t then 0 else 2)) =
        N * G.degree v +
          2 * ((L.powersetCard q).filter fun X ↦ (X ∩ G.neighborFinset v).card ≠ t).card := by
      have hite : ∀ X : Finset V,
          (if (X ∩ G.neighborFinset v).card = t then 0 else 2) =
            (if (X ∩ G.neighborFinset v).card ≠ t then 2 else 0) := fun X ↦ by
        split_ifs <;> omega
      simp_rw [hite]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        hdeg_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 2]
    have hmatch := card_filter_powersetCard_inter_card_eq L (G.neighborFinset v) hv_nbr htq
    rw [hA_card] at hmatch
    have hpart := Finset.card_filter_add_card_filter_not
      (s := L.powersetCard q) (p := fun X ↦ (X ∩ G.neighborFinset v).card = t)
    rw [Finset.card_powersetCard, hmatch] at hpart
    have hbinom : Nat.choose (2 * t) t * Nat.choose (L.card - 2 * t) (q - t) ≤ C :=
      choose_mul_choose_le_two_mul_choose hL ht1 (by omega)
    dsimp [N, C] at hsum_eval hpart hbinom ⊢
    omega
  · simpa using hbase

private lemma cutEdgeCount_indep_join_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S X : Finset V}
    (hLS : Disjoint L S) (hXL : X ⊆ L) :
    let X_S := S.filter fun v ↦ G.degreeIn X v < G.degreeIn (L \ X) v
    let Y_S := S \ X_S
    Disjoint (X ∪ X_S) ((L \ X) ∪ Y_S) ∧
      (X ∪ X_S) ∪ ((L \ X) ∪ Y_S) = L ∪ S ∧
      G.cutEdgeCount X (L \ X) +
        ∑ v ∈ S, max (G.degreeIn X v) (G.degreeIn (L \ X) v) ≤
        G.cutEdgeCount (X ∪ X_S) ((L \ X) ∪ Y_S) := by
  intro X_S Y_S
  have hXS_sub : X_S ⊆ S := Finset.filter_subset _ _
  have hYS_sub : Y_S ⊆ S := Finset.sdiff_subset
  have hdisj_AB : Disjoint (X ∪ X_S) ((L \ X) ∪ Y_S) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, hLS.mono hXL hYS_sub⟩,
       Finset.disjoint_union_right.mpr
         ⟨hLS.symm.mono hXS_sub Finset.sdiff_subset, disjoint_sdiff_self_right⟩⟩
  have hunion_AB : (X ∪ X_S) ∪ ((L \ X) ∪ Y_S) = L ∪ S := by
    calc
      (X ∪ X_S) ∪ ((L \ X) ∪ Y_S)
          = (X ∪ (L \ X)) ∪ (X_S ∪ Y_S) := by ext v; simp only [Finset.mem_union]; tauto
      _ = L ∪ S := by
        rw [Finset.union_sdiff_of_subset hXL, Finset.union_sdiff_of_subset hXS_sub]
  have hcut_expand : G.cutEdgeCount (X ∪ X_S) ((L \ X) ∪ Y_S) =
      G.cutEdgeCount X (L \ X) + G.cutEdgeCount X Y_S +
        (G.cutEdgeCount X_S (L \ X) + G.cutEdgeCount X_S Y_S) := by
    rw [G.cutEdgeCount_union_left (hLS.mono hXL hXS_sub),
      G.cutEdgeCount_union_right X (hLS.mono Finset.sdiff_subset hYS_sub),
      G.cutEdgeCount_union_right X_S (hLS.mono Finset.sdiff_subset hYS_sub)]
  have hsum_S : ∑ v ∈ S, max (G.degreeIn X v) (G.degreeIn (L \ X) v) =
      G.cutEdgeCount X Y_S + G.cutEdgeCount X_S (L \ X) := by
    rw [← Finset.sum_sdiff hXS_sub, G.cutEdgeCount_eq_sum_degreeIn_right X Y_S,
      G.cutEdgeCount_eq_sum_degreeIn_left X_S (L \ X)]
    have h1 : ∑ v ∈ Y_S, max (G.degreeIn X v) (G.degreeIn (L \ X) v) =
        ∑ v ∈ Y_S, G.degreeIn X v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [Y_S, X_S, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
      exact max_eq_left (hv.2 hv.1)
    have h2 : ∑ v ∈ X_S, max (G.degreeIn X v) (G.degreeIn (L \ X) v) =
        ∑ v ∈ X_S, G.degreeIn (L \ X) v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [X_S, Finset.mem_filter] at hv
      exact max_eq_right (le_of_lt hv.2)
    rw [h1, h2, add_comm]
  exact ⟨hdisj_AB, hunion_AB, by omega⟩

private lemma d_mul_two_mul_choose_eq {n : ℕ} (hn : 3 ≤ n) :
    let q := n / 2
    let N := Nat.choose n q
    let C := 2 * Nat.choose (n - 2) (q - 1)
    let d := if Even n then n - 1 else n
    d * (2 * C) = (d + 1) * N ∧ d * (2 * (N - C)) = (d - 1) * N := by
  intro q N C d
  have hCN : C ≤ N := (choose_edge_averaging_bound (by omega)).1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hidZ : ((k : ℤ) + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by exact_mod_cast choose_two_mul_succ k
    dsimp [d, N, C, q] at hCN ⊢
    split_ifs with h
    · rw [show (2 * (k + 1)) / 2 = k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
        show k + 1 - 1 = k by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hCN ⊢
      rw [show (2 * k + 2) - 1 = 2 * k + 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega]
      zify [hCN]
      constructor <;> nlinarith
    · exact (h ⟨k + 1, by omega⟩).elim
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hidZ : ((k : ℤ) + 2) * Nat.choose (2 * k + 3) (k + 1) =
        2 * (2 * k + 3) * Nat.choose (2 * k + 1) k := by
      exact_mod_cast choose_two_mul_add_three k
    dsimp [d, N, C, q] at hCN ⊢
    split_ifs with h
    · rcases h with ⟨r, hr⟩; omega
    · rw [show (2 * (k + 1) + 1) / 2 = k + 1 by omega,
        show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
        show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hCN ⊢
      rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
      zify [hCN]
      constructor <;> nlinarith

/-- **Bipartite-set averaging lemma.** Let `L` and `S` be disjoint finite vertex sets with
`3 ≤ #L` such that every `v ∈ S` has all neighbors in `L` and even degree `2 ≤ G.degree v`.
Averaging over subsets `X ⊆ L` of size `⌊#L / 2⌋` and assigning each `v ∈ S` to the side of
`(X, L \ X)` with more neighbors of `v` produces a partition `(A, B)` of `L ∪ S` satisfying
`(d + 1) * #E(G[L]) + ∑ v ∈ S, (d * G.degree v + if G.degree v < #L then d - 1 else 0) ≤
  d * (2 * G.cutEdgeCount A B)`,
where `d = if Even #L then #L - 1 else #L`. -/
theorem exists_cut_indep_join {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (hL : 3 ≤ L.card)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = L ∪ S ∧
      let d := if Even L.card then L.card - 1 else L.card
      (d + 1) * (G.induce (L : Set V)).edgeFinset.card +
        ∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0) ≤
        d * (2 * G.cutEdgeCount A B) := by
  set d := if Even L.card then L.card - 1 else L.card
  set q := L.card / 2
  have hq : 1 ≤ q := by omega
  set N := Nat.choose L.card q
  set C := 2 * Nat.choose (L.card - 2) (q - 1)
  have hN_pos : 0 < N := Nat.choose_pos (Nat.div_le_self L.card 2)
  obtain ⟨hdC, hdNC⟩ := d_mul_two_mul_choose_eq hL
  change d * (2 * C) = (d + 1) * N at hdC
  change d * (2 * (N - C)) = (d - 1) * N at hdNC
  let A_of : Finset V → Finset V := fun X ↦
    X ∪ (S.filter fun v ↦ G.degreeIn X v < G.degreeIn (L \ X) v)
  let B_of : Finset V → Finset V := fun X ↦
    (L \ X) ∪ (S \ (S.filter fun v ↦ G.degreeIn X v < G.degreeIn (L \ X) v))
  have hsum_L := sum_powersetCard_cutEdgeCount G L q hq
  have hsum_S : ∀ v ∈ S,
      N * G.degree v + (if G.degree v < L.card then 2 * (N - C) else 0) ≤
        2 * ∑ X ∈ L.powersetCard q, max (G.degreeIn X v) (G.degreeIn (L \ X) v) :=
    fun v hv ↦ sum_powersetCard_max_degreeIn G hL (hS_nbr v hv) (hS_even v hv) (hS_ge v hv)
  have hsum_all :
      N * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card +
        ∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0)) ≤
      ∑ X ∈ L.powersetCard q, d * (2 * G.cutEdgeCount (A_of X) (B_of X)) := by
    have hL_term :
        N * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card) =
          d * (2 * ∑ X ∈ L.powersetCard q, G.cutEdgeCount X (L \ X)) := by
      rw [hsum_L]
      calc N * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card)
          = ((d + 1) * N) * (G.induce (L : Set V)).edgeFinset.card := by ring
        _ = (d * (2 * C)) * (G.induce (L : Set V)).edgeFinset.card := by rw [hdC]
        _ = d * (2 * (C * (G.induce (L : Set V)).edgeFinset.card)) := by ring
    have hS_term :
        N * (∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0)) ≤
          d * (2 * ∑ v ∈ S, ∑ X ∈ L.powersetCard q,
            max (G.degreeIn X v) (G.degreeIn (L \ X) v)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hmul_d := Nat.mul_le_mul_left d (hsum_S v hv)
      have hrewrite :
          N * (d * G.degree v + if G.degree v < L.card then d - 1 else 0) =
            d * (N * G.degree v + if G.degree v < L.card then 2 * (N - C) else 0) := by
        split_ifs
        · calc N * (d * G.degree v + (d - 1))
              = d * (N * G.degree v) + (d - 1) * N := by ring
            _ = d * (N * G.degree v) + d * (2 * (N - C)) := by rw [hdNC]
            _ = d * (N * G.degree v + 2 * (N - C)) := by ring
        · ring
      exact hrewrite ▸ hmul_d
    rw [Nat.mul_add, hL_term]
    refine (Nat.add_le_add_left hS_term _).trans ?_
    rw [Finset.sum_comm (s := S), ← Nat.mul_add, ← Nat.mul_add, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun X hX ↦ Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2
      (cutEdgeCount_indep_join_ge G hLS (Finset.mem_powersetCard.mp hX).1).2.2)
  have hne : (L.powersetCard q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact hN_pos)
  by_contra hcontra
  push Not at hcontra
  have hlt_sum :
      ∑ X ∈ L.powersetCard q, d * (2 * G.cutEdgeCount (A_of X) (B_of X)) <
        N * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card +
          ∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0)) := by
    have hlt' := Finset.sum_lt_sum_of_nonempty hne fun X hX ↦
      not_le.mp (hcontra (A_of X) (B_of X)
        (cutEdgeCount_indep_join_ge G hLS (Finset.mem_powersetCard.mp hX).1).1
        (cutEdgeCount_indep_join_ge G hLS (Finset.mem_powersetCard.mp hX).1).2.1)
    simpa [N, q] using hlt'
  omega

/-- Specialization of `SimpleGraph.exists_cut_indep_join` when every `v ∈ S` has
`G.degree v < #L`. -/
theorem exists_cut_indep_join_of_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (hL : 3 ≤ L.card)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_lt : ∀ v ∈ S, G.degree v < L.card) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = L ∪ S ∧
      let d := if Even L.card then L.card - 1 else L.card
      (d + 1) * (G.induce (L : Set V)).edgeFinset.card +
        d * (∑ v ∈ S, G.degree v) + (d - 1) * S.card ≤
        d * (2 * G.cutEdgeCount A B) := by
  obtain ⟨A, B, hdisj, hunion, hineq⟩ :=
    exists_cut_indep_join G hLS hL hS_nbr hS_even hS_ge
  refine ⟨A, B, hdisj, hunion, ?_⟩
  dsimp at hineq ⊢
  set d := if Even L.card then L.card - 1 else L.card
  have hsum_eq :
      ∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0) =
        d * (∑ v ∈ S, G.degree v) + (d - 1) * S.card := by
    have hcongr :
        ∑ v ∈ S, (d * G.degree v + if G.degree v < L.card then d - 1 else 0) =
          ∑ v ∈ S, (d * G.degree v + (d - 1)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      split_ifs with h
      · rfl
      · exact (h (hS_lt v hv)).elim
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      mul_comm S.card]
  omega

private lemma exists_cut_indep_join_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (hL : 3 ≤ L.card)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_lt : ∀ v ∈ S, G.degree v < L.card)
    (a b : ℕ) (hab : b * (if Even L.card then L.card - 1 else L.card) ≤
      a * ((if Even L.card then L.card - 1 else L.card) - 1)) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = L ∪ S ∧
      a * (G.induce (L : Set V)).edgeFinset.card + a * (∑ v ∈ S, G.degree v) + b * S.card ≤
        a * (2 * G.cutEdgeCount A B) := by
  obtain ⟨A, B, hdisj, hunion, hineq⟩ :=
    exists_cut_indep_join_of_degree_lt G hLS hL hS_nbr hS_even hS_ge hS_lt
  refine ⟨A, B, hdisj, hunion, ?_⟩
  dsimp at hineq
  set d := if Even L.card then L.card - 1 else L.card
  change b * d ≤ a * (d - 1) at hab
  have hd_pos : 0 < d := by
    change 0 < if Even L.card then L.card - 1 else L.card
    split_ifs <;> omega
  have h1 : a * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card +
      d * (∑ v ∈ S, G.degree v) + (d - 1) * S.card) ≤ a * (d * (2 * G.cutEdgeCount A B)) :=
    Nat.mul_le_mul_left a hineq
  have hmul : d * (a * (G.induce (L : Set V)).edgeFinset.card +
      a * (∑ v ∈ S, G.degree v) + b * S.card) ≤ d * (a * (2 * G.cutEdgeCount A B)) := by
    calc
      d * (a * (G.induce (L : Set V)).edgeFinset.card + a * (∑ v ∈ S, G.degree v) + b * S.card)
          = a * (d * (G.induce (L : Set V)).edgeFinset.card + d * (∑ v ∈ S, G.degree v)) +
              (b * d) * S.card := by ring
      _ ≤ a * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card + d * (∑ v ∈ S, G.degree v)) +
              (a * (d - 1)) * S.card := by
          have hle_mL : d * (G.induce (L : Set V)).edgeFinset.card ≤
              (d + 1) * (G.induce (L : Set V)).edgeFinset.card :=
            Nat.mul_le_mul_right _ (Nat.le_succ d)
          have hle_S : (b * d) * S.card ≤ (a * (d - 1)) * S.card := Nat.mul_le_mul_right _ hab
          nlinarith
      _ = a * ((d + 1) * (G.induce (L : Set V)).edgeFinset.card +
              d * (∑ v ∈ S, G.degree v) + (d - 1) * S.card) := by ring
      _ ≤ a * (d * (2 * G.cutEdgeCount A B)) := h1
      _ = d * (a * (2 * G.cutEdgeCount A B)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hd_pos

/-- Three-denominator corollary of `SimpleGraph.exists_cut_indep_join` for `3 ≤ #L`: gives a
surplus of at least `2 / 3` per vertex of `S`. -/
theorem exists_cut_indep_join_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (hL : 3 ≤ L.card)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_lt : ∀ v ∈ S, G.degree v < L.card) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = L ∪ S ∧
      3 * (G.induce (L : Set V)).edgeFinset.card + 3 * (∑ v ∈ S, G.degree v) + 2 * S.card ≤
        3 * (2 * G.cutEdgeCount A B) := by
  refine exists_cut_indep_join_linear G hLS hL hS_nbr hS_even hS_ge hS_lt 3 2 ?_
  split_ifs with h
  · rcases h with ⟨r, hr⟩; omega
  · omega

/-- Five-denominator corollary of `SimpleGraph.exists_cut_indep_join` for `5 ≤ #L`: gives a
surplus of at least `4 / 5` per vertex of `S`. -/
theorem exists_cut_indep_join_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (hL : 5 ≤ L.card)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_lt : ∀ v ∈ S, G.degree v < L.card) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = L ∪ S ∧
      5 * (G.induce (L : Set V)).edgeFinset.card + 5 * (∑ v ∈ S, G.degree v) + 4 * S.card ≤
        5 * (2 * G.cutEdgeCount A B) := by
  refine exists_cut_indep_join_linear G hLS (by omega) hS_nbr hS_even hS_ge hS_lt 5 4 ?_
  split_ifs with h
  · rcases h with ⟨r, hr⟩; omega
  · omega

end AveragingBounds

/-! ### 3. Single-Vertex Deletion, Adjacent-Pair Deletion, and Cut-Vertex Gluing -/

section DeletionAndGluing

private lemma card_edgeFinset_induce_compl_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    (G.induce ((K : Set V)ᶜ)).edgeFinset.card =
      (G.edgeFinset.filter fun e ↦ ¬ (∃ w ∈ K, w ∈ e)).card := by
  have hcard : (G.induce ((K : Set V)ᶜ)).edgeFinset.card =
      (G.induce ((Kᶜ : Finset V) : Set V)).edgeFinset.card :=
    card_edgeFinset_induce_congr G (Finset.coe_compl K).symm _ _
  rw [hcard, ← G.card_filter_edgeFinset_toFinset_subset Kᶜ]
  have hfilt : (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ Kᶜ) =
      (G.edgeFinset.filter fun e ↦ ¬ (∃ w ∈ K, w ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.subset_compl_iff_disjoint_right, Finset.disjoint_right,
      Sym2.mem_toFinset]
    exact and_congr_right fun _ ↦
      ⟨fun h ⟨w, hw, hwe⟩ ↦ h hw hwe, fun h w hw hwe ↦ h ⟨w, hw, hwe⟩⟩
  rw [hfilt]

private lemma cutEdgeCount_map_subtype {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (X' Y' : Finset ↥S) :
    (G.induce S).cutEdgeCount X' Y' =
      G.cutEdgeCount (X'.map ⟨Subtype.val, Subtype.val_injective⟩)
        (Y'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let emb : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [cutEdgeCount_eq_sum_degreeIn_left, cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.card_bij (fun y _ ↦ (y : V)) ?_ ?_ ?_
  · intro y hy; rw [mem_neighborFinsetIn] at hy
    exact mem_neighborFinsetIn.mpr ⟨Finset.mem_map_of_mem emb hy.1, hy.2⟩
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro y hy; rw [mem_neighborFinsetIn, Finset.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy.1
    exact ⟨w, mem_neighborFinsetIn.mpr ⟨hw, hy.2⟩, rfl⟩

private lemma exists_isMaxCut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = Kᶜ ∧
      (∀ w ∈ K, w ∉ X ∧ w ∉ Y) ∧
      G.cutEdgeCount X Y = (G.induce ((K : Set V)ᶜ)).maxCutSize := by
  obtain ⟨X', Y', hXY'⟩ := (G.induce ((K : Set V)ᶜ)).exists_isMaxCut
  let emb : ↥((K : Set V)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨X'.map emb, Y'.map emb, (Finset.disjoint_map emb).mpr hXY'.1.1, ?_, fun w hw ↦ ?_, ?_⟩
  · ext w
    simp only [emb, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
      Set.mem_compl_iff, Finset.mem_coe, exists_and_right, exists_eq_right, Finset.mem_compl]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases hXY'.1.mem_or_mem ⟨w, hw⟩ with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  · constructor <;> intro hmem <;> obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hmem <;>
      exact z.property (by dsimp [emb] at hz; rw [hz]; exact hw)
  · rw [← ((G.induce ((K : Set V)ᶜ)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hXY').2]
    exact (cutEdgeCount_map_subtype G ((K : Set V)ᶜ) X' Y').symm

/-- Deleting a single vertex `v` from a finite graph `G` reduces `#G.edgeFinset` by `G.degree v`
and satisfies `(G.induce {v}ᶜ).maxCutSize + (G.degree v + 1) / 2 ≤ G.maxCutSize`. -/
theorem maxCutSize_deleteVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).maxCutSize + (G.degree v + 1) / 2 ≤ G.maxCutSize ∧
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hedge : (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
    have hK : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
        (G.edgeFinset.filter fun e ↦ v ∉ e).card := by
      have hcongr : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
          (G.induce (({v} : Finset V) : Set V)ᶜ).edgeFinset.card :=
        card_edgeFinset_induce_congr G (by simp) _ _
      rw [hcongr, card_edgeFinset_induce_compl_eq_filter G {v}]
      simp only [Finset.mem_singleton, exists_eq_left]
    have hdeg_filt : (G.edgeFinset.filter fun e ↦ v ∈ e).card = G.degree v := by
      rw [← G.card_incidenceFinset_eq_degree]; congr 1; ext e; rw [G.incidenceFinset_eq_filter]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := G.edgeFinset) (p := fun e ↦ v ∈ e)
    rw [hdeg_filt, ← hK] at hpart
    omega
  refine ⟨?_, hedge⟩
  obtain ⟨X, Y, hXY_disj, hXY_union, hvXY, hcut_eq⟩ := exists_isMaxCut_compl G {v}
  obtain ⟨hvX, hvY⟩ := hvXY v (Finset.mem_singleton_self v)
  have hdeg_split : G.degreeIn X v + G.degreeIn Y v = G.degree v := by
    rw [← G.degreeIn_union hXY_disj, hXY_union, ← G.degreeIn_univ v]
    have huniv : (Finset.univ : Finset V) = ({v} : Finset V)ᶜ ∪ {v} := by ext w; simp
    rw [huniv, G.degreeIn_union disjoint_compl_left]
    have hzero : G.degreeIn ({v} : Finset V) v = 0 := by
      rw [degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinsetIn, Finset.mem_singleton] at hw
      exact G.ne_of_adj hw.2 hw.1.symm
    omega
  have hbip1 : IsBipartition (insert v X) Y := by
    refine ⟨Finset.disjoint_insert_left.mpr ⟨hvY, hXY_disj⟩, ?_⟩
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hw : w = v
    · exact Or.inl (Or.inl hw)
    · exact (Finset.mem_union.mp (hXY_union ▸ Finset.mem_compl.mpr
        (Finset.mem_singleton.not.mpr hw))).elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
  have hbip2 : IsBipartition X (insert v Y) := by
    refine ⟨Finset.disjoint_insert_right.mpr ⟨hvX, hXY_disj⟩, ?_⟩
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hw : w = v
    · exact Or.inr (Or.inl hw)
    · exact (Finset.mem_union.mp (hXY_union ▸ Finset.mem_compl.mpr
        (Finset.mem_singleton.not.mpr hw))).elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hle1 : G.cutEdgeCount X Y + G.degreeIn Y v ≤ G.maxCutSize := by
    have h1 : G.cutEdgeCount (insert v X) Y = G.cutEdgeCount X Y + G.degreeIn Y v := by
      rw [← Finset.union_singleton,
        G.cutEdgeCount_union_left (Finset.disjoint_singleton_right.mpr hvX),
        G.cutEdgeCount_eq_sum_degreeIn_left {v} Y, Finset.sum_singleton]
    exact h1 ▸ G.cutEdgeCount_le_maxCutSize hbip1
  have hle2 : G.cutEdgeCount X Y + G.degreeIn X v ≤ G.maxCutSize := by
    have h2 : G.cutEdgeCount X (insert v Y) = G.cutEdgeCount X Y + G.degreeIn X v := by
      rw [← Finset.union_singleton,
        G.cutEdgeCount_union_right X (Finset.disjoint_singleton_right.mpr hvY),
        G.cutEdgeCount_eq_sum_degreeIn_right X {v}, Finset.sum_singleton]
    exact h2 ▸ G.cutEdgeCount_le_maxCutSize hbip2
  have hmax_congr : (G.induce ({v}ᶜ : Set V)).maxCutSize =
      (G.induce (({v} : Finset V) : Set V)ᶜ).maxCutSize :=
    maxCutSize_induce_congr G (by simp) _ _ _ _
  rw [hmax_congr, ← hcut_eq]
  omega

/-- Deleting both endpoints `{u, v}` of an edge `G.Adj u v` satisfies
`2 * (G.induce ({u, v} : Set V)ᶜ).maxCutSize + G.degree u + G.degree v ≤ 2 * G.maxCutSize`
and `(G.induce ({u, v} : Set V)ᶜ).edgeFinset.card + G.degree u + G.degree v =
  G.edgeFinset.card + 1`. -/
theorem maxCutSize_deleteEdge_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    2 * (G.induce ({u, v} : Set V)ᶜ).maxCutSize + G.degree u + G.degree v ≤ 2 * G.maxCutSize ∧
      (G.induce ({u, v} : Set V)ᶜ).edgeFinset.card + G.degree u + G.degree v =
        G.edgeFinset.card + 1 := by
  have huv : u ≠ v := hadj.ne
  have hedge : (G.induce ({u, v} : Set V)ᶜ).edgeFinset.card + G.degree u + G.degree v =
      G.edgeFinset.card + 1 := by
    have hK := card_edgeFinset_induce_compl_eq_filter G {u, v}
    have hfilt_eq : (G.edgeFinset.filter fun e ↦ ¬ (∃ w ∈ ({u, v} : Finset V), w ∈ e)) =
        (G.edgeFinset.filter fun e ↦ ¬ (u ∈ e ∨ v ∈ e)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact and_congr_right fun _ ↦ not_congr
        ⟨fun ⟨w, hw, hwe⟩ ↦ hw.elim (fun h ↦ Or.inl (h ▸ hwe)) (fun h ↦ Or.inr (h ▸ hwe)),
         fun h ↦ h.elim (fun h ↦ ⟨u, Or.inl rfl, h⟩) (fun h ↦ ⟨v, Or.inr rfl, h⟩)⟩
    have hunion : G.edgeFinset.filter (fun e ↦ u ∈ e ∨ v ∈ e) =
        G.incidenceFinset u ∪ G.incidenceFinset v := by
      ext e; rw [Finset.mem_union, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter]
      simp only [Finset.mem_filter]; tauto
    have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
      ext e; rw [Finset.mem_inter, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter,
        Finset.mem_singleton]; simp only [Finset.mem_filter, mem_edgeFinset]
      constructor
      · rintro ⟨⟨_, hu_e⟩, ⟨_, hv_e⟩⟩
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff] at hu_e hv_e
        rcases hu_e with rfl | rfl <;> rcases hv_e with rfl | rfl
        · exact (huv rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (huv rfl).elim
      · rintro rfl; exact ⟨⟨hadj, Sym2.mem_mk_left u v⟩, ⟨hadj, Sym2.mem_mk_right u v⟩⟩
    have hu_card := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [← hunion, hinter, Finset.card_singleton, G.card_incidenceFinset_eq_degree,
      G.card_incidenceFinset_eq_degree] at hu_card
    have hpart := Finset.card_filter_add_card_filter_not
      (s := G.edgeFinset) (p := fun e ↦ u ∈ e ∨ v ∈ e)
    have hcongr : (G.induce ({u, v} : Set V)ᶜ).edgeFinset.card =
        (G.induce (({u, v} : Finset V) : Set V)ᶜ).edgeFinset.card :=
      card_edgeFinset_induce_congr G (by ext w; simp) _ _
    rw [hcongr, hK, hfilt_eq] at *
    omega
  refine ⟨?_, hedge⟩
  obtain ⟨X, Y, hXY_disj, hXY_union, huvXY, hcut_eq⟩ := exists_isMaxCut_compl G {u, v}
  obtain ⟨huX, huY⟩ := huvXY u (Finset.mem_insert_self u {v})
  obtain ⟨hvX, hvY⟩ := huvXY v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hdeg_u : G.degree u = G.degreeIn X u + G.degreeIn Y u + 1 := by
    rw [← G.degreeIn_union hXY_disj, hXY_union, ← G.degreeIn_univ u]
    have huniv : (Finset.univ : Finset V) = ({u, v} : Finset V)ᶜ ∪ {u, v} := by ext w; simp; tauto
    rw [huniv, G.degreeIn_union disjoint_compl_left]
    have huv_deg : G.degreeIn {u, v} u = 1 := by
      have hfilt : G.neighborFinsetIn {u, v} u = {v} := by
        ext w; simp only [mem_neighborFinsetIn, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hw, hadjw⟩ ↦ hw.resolve_left (G.ne_of_adj hadjw).symm,
          fun hw ↦ ⟨Or.inr hw, hw ▸ hadj⟩⟩
      rw [degreeIn_def, hfilt, Finset.card_singleton]
    omega
  have hdeg_v : G.degree v = G.degreeIn X v + G.degreeIn Y v + 1 := by
    rw [← G.degreeIn_union hXY_disj, hXY_union, ← G.degreeIn_univ v]
    have huniv : (Finset.univ : Finset V) = ({u, v} : Finset V)ᶜ ∪ {u, v} := by ext w; simp; tauto
    rw [huniv, G.degreeIn_union disjoint_compl_left]
    have huv_deg : G.degreeIn {u, v} v = 1 := by
      have hfilt : G.neighborFinsetIn {u, v} v = {u} := by
        ext w; simp only [mem_neighborFinsetIn, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hw, hadjw⟩ ↦ hw.resolve_right (G.ne_of_adj hadjw).symm,
          fun hw ↦ ⟨Or.inl hw, hw ▸ hadj.symm⟩⟩
      rw [degreeIn_def, hfilt, Finset.card_singleton]
    omega
  have step_pair : ∀ a b : V, G.Adj a b → a ∈ ({u, v} : Finset V) → b ∈ ({u, v} : Finset V) →
      a ∉ X → a ∉ Y → b ∉ X → b ∉ Y →
      G.cutEdgeCount X Y + G.degreeIn X b + G.degreeIn Y a + 1 ≤ G.maxCutSize := by
    intro a b hab ha hb haX haY hbX hbY
    have hab_ne : a ≠ b := hab.ne
    have hbip : IsBipartition (insert a X) (insert b Y) := by
      refine ⟨Finset.disjoint_insert_left.mpr ⟨by simp [hab_ne, haY],
        Finset.disjoint_insert_right.mpr ⟨hbX, hXY_disj⟩⟩, ?_⟩
      ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hwa : w = a
      · exact Or.inl (Or.inl hwa)
      · by_cases hwb : w = b
        · exact Or.inr (Or.inl hwb)
        · have hw_compl : w ∈ ({u, v} : Finset V)ᶜ := by
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb ⊢
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
          exact (Finset.mem_union.mp (hXY_union ▸ hw_compl)).elim
            (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))
    have hab_cut : G.cutEdgeCount {a} {b} = 1 := by
      rw [cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_singleton, degreeIn_def]
      have hfilt : G.neighborFinsetIn {b} a = {b} := by
        ext w; simp only [mem_neighborFinsetIn, Finset.mem_singleton]
        exact ⟨And.left, fun hw ↦ ⟨hw, hw ▸ hab⟩⟩
      rw [hfilt, Finset.card_singleton]
    have h1 : G.cutEdgeCount (insert a X) (insert b Y) =
        G.cutEdgeCount X Y + G.degreeIn X b + G.degreeIn Y a + 1 := by
      rw [← Finset.union_singleton, ← Finset.union_singleton,
        G.cutEdgeCount_union_left (Finset.disjoint_singleton_right.mpr haX),
        G.cutEdgeCount_union_right X (Finset.disjoint_singleton_right.mpr hbY),
        G.cutEdgeCount_union_right {a} (Finset.disjoint_singleton_right.mpr hbY),
        cutEdgeCount_eq_sum_degreeIn_right G X {b}, cutEdgeCount_eq_sum_degreeIn_left G {a} Y,
        hab_cut]
      simp; omega
    exact h1 ▸ G.cutEdgeCount_le_maxCutSize hbip
  have hle1 := step_pair u v hadj (by simp) (by simp) huX huY hvX hvY
  have hle2 := step_pair v u hadj.symm (by simp) (by simp) hvX hvY huX huY
  have hmax_congr : (G.induce ({u, v} : Set V)ᶜ).maxCutSize =
      (G.induce (({u, v} : Finset V) : Set V)ᶜ).maxCutSize :=
    maxCutSize_induce_congr G (by ext w; simp) _ _ _ _
  rw [hmax_congr, ← hcut_eq, hdeg_u, hdeg_v]
  omega

/-- **Cut-vertex gluing.** If `V = A ⊔ B ⊔ {v}` with no edges between `A` and `B`, then setting
`S₁ = insert v A` and `S₂ = insert v B`, we have
`(G.induce (S₁ : Set V)).maxCutSize + (G.induce (S₂ : Set V)).maxCutSize ≤ G.maxCutSize`
and `(G.induce (S₁ : Set V)).edgeFinset.card + (G.induce (S₂ : Set V)).edgeFinset.card =
  G.edgeFinset.card`. -/
theorem maxCutSize_cutVertex_gluing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {v : V}
    (hAB : Disjoint A B) (hvA : v ∉ A) (hvB : v ∉ B)
    (huniv : A ∪ B ∪ {v} = Finset.univ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    let S₁ : Finset V := insert v A
    let S₂ : Finset V := insert v B
    (G.induce (S₁ : Set V)).maxCutSize + (G.induce (S₂ : Set V)).maxCutSize ≤ G.maxCutSize ∧
      (G.induce (S₁ : Set V)).edgeFinset.card + (G.induce (S₂ : Set V)).edgeFinset.card =
        G.edgeFinset.card := by
  intro S₁ S₂
  have hS12 : S₁ ∩ S₂ = {v} := by
    ext w; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    have hdisj := Finset.disjoint_left.mp hAB; tauto
  have hS1_union : S₁ ∪ S₂ = Finset.univ := by
    rw [← huniv]; ext w
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hedge : (G.induce (S₁ : Set V)).edgeFinset.card + (G.induce (S₂ : Set V)).edgeFinset.card =
      G.edgeFinset.card := by
    have h1 := G.card_filter_edgeFinset_toFinset_subset S₁
    have h2 := G.card_filter_edgeFinset_toFinset_subset S₂
    rw [card_edgeFinset_congr_fintype (G.induce (S₁ : Set V)) _ inferInstance] at h1
    rw [card_edgeFinset_congr_fintype (G.induce (S₂ : Set V)) _ inferInstance] at h2
    have hdisj_e : Disjoint (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S₁)
        (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S₂) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_filter, mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr
        ⟨he1.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)),
         he2.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))⟩
      have hy : y ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr
        ⟨he1.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)),
         he2.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))⟩
      rw [hS12, Finset.mem_singleton] at hx hy
      exact G.ne_of_adj he1.1 (hx.trans hy.symm)
    have hunion_e : G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S₁) ∪
        G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S₂) = G.edgeFinset := by
      ext e; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_edgeFinset]
      refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
      induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ A ∪ B ∪ {v} := huniv ▸ Finset.mem_univ x
      have hy : y ∈ A ∪ B ∪ {v} := huniv ▸ Finset.mem_univ y
      simp only [Finset.mem_union, Finset.mem_singleton] at hx hy
      rw [Finset.subset_iff, Finset.subset_iff]
      simp only [S₁, S₂, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert]
      rcases hx with (hxA | hxB) | rfl <;> rcases hy with (hyA | hyB) | rfl
      · exact Or.inl ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inr hxA) (fun h ↦ h ▸ Or.inr hyA)⟩
      · exact (hno x hxA y hyB he).elim
      · exact Or.inl ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inr hxA) (fun h ↦ h ▸ Or.inl rfl)⟩
      · exact (hno y hyA x hxB he.symm).elim
      · exact Or.inr ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inr hxB) (fun h ↦ h ▸ Or.inr hyB)⟩
      · exact Or.inr ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inr hxB) (fun h ↦ h ▸ Or.inl rfl)⟩
      · exact Or.inl ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inl rfl) (fun h ↦ h ▸ Or.inr hyA)⟩
      · exact Or.inr ⟨he, fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inl rfl) (fun h ↦ h ▸ Or.inr hyB)⟩
      · exact (G.ne_of_adj he rfl).elim
    rw [← h1, ← h2, ← Finset.card_union_of_disjoint hdisj_e, hunion_e]
  refine ⟨?_, hedge⟩
  have exists_aligned_maxCut : ∀ (S : Finset V) (hvS : v ∈ S),
      ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = S ∧ v ∈ X ∧
        G.cutEdgeCount X Y = (G.induce (S : Set V)).maxCutSize := by
    intro S hvS
    obtain ⟨X₀, Y₀, hXY₀⟩ := (G.induce (S : Set V)).exists_isMaxCut
    have haligned : ∃ X' Y' : Finset ↥(S : Set V),
        (G.induce (S : Set V)).IsMaxCut X' Y' ∧ ⟨v, hvS⟩ ∈ X' := by
      rcases hXY₀.1.mem_or_mem ⟨v, hvS⟩ with hvX | hvY
      · exact ⟨X₀, Y₀, hXY₀, hvX⟩
      · exact ⟨Y₀, X₀, hXY₀.symm, hvY⟩
    obtain ⟨X', Y', hXY', hvX'⟩ := haligned
    let emb : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨X'.map emb, Y'.map emb, (Finset.disjoint_map emb).mpr hXY'.1.1, ?_,
      Finset.mem_map.mpr ⟨⟨v, hvS⟩, hvX', rfl⟩, ?_⟩
    · ext w
      simp only [emb, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Subtype.exists, Finset.mem_coe, exists_and_right, exists_eq_right]
      constructor
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      · intro hw
        rcases hXY'.1.mem_or_mem ⟨w, hw⟩ with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    · rw [← ((G.induce (S : Set V)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hXY').2]
      exact (cutEdgeCount_map_subtype G (S : Set V) X' Y').symm
  obtain ⟨X₁, Y₁, hdisj1, hunion1, hvX1, hcut1⟩ :=
    exists_aligned_maxCut S₁ (Finset.mem_insert_self v A)
  obtain ⟨X₂, Y₂, hdisj2, hunion2, hvX2, hcut2⟩ :=
    exists_aligned_maxCut S₂ (Finset.mem_insert_self v B)
  have subset_of_part : ∀ {S₀ A₀ X Y : Finset V},
      S₀ = insert v A₀ → Disjoint X Y → X ∪ Y = S₀ → v ∈ X → X \ {v} ⊆ A₀ ∧ Y ⊆ A₀ := by
    intro S₀ A₀ X Y hS hXY hunion hvX
    subst hS
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      exact (Finset.mem_insert.mp (hunion ▸ Finset.mem_union_left Y hw.1)).resolve_left hw.2
    · rcases Finset.mem_insert.mp (hunion ▸ Finset.mem_union_right X hw) with rfl | hwA
      · exact (Finset.disjoint_left.mp hXY hvX hw).elim
      · exact hwA
  obtain ⟨hX1_sub, hY1_sub⟩ := subset_of_part rfl hdisj1 hunion1 hvX1
  obtain ⟨hX2_sub, hY2_sub⟩ := subset_of_part rfl hdisj2 hunion2 hvX2
  have hdisj_X1Y2 : Disjoint X₁ Y₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hwS1 : w ∈ S₁ := hunion1 ▸ Finset.mem_union_left Y₁ hw1; dsimp [S₁] at hwS1
    rcases Finset.mem_insert.mp hwS1 with rfl | hwA
    · exact hvB (hY2_sub hw2)
    · exact Finset.disjoint_left.mp hAB hwA (hY2_sub hw2)
  have hdisj_X2Y1 : Disjoint X₂ Y₁ := by
    rw [Finset.disjoint_left]; intro w hw2 hw1
    have hwS2 : w ∈ S₂ := hunion2 ▸ Finset.mem_union_left Y₂ hw2; dsimp [S₂] at hwS2
    rcases Finset.mem_insert.mp hwS2 with rfl | hwB
    · exact hvA (hY1_sub hw1)
    · exact Finset.disjoint_left.mp hAB (hY1_sub hw1) hwB
  have hbip : IsBipartition (X₁ ∪ X₂) (Y₁ ∪ Y₂) := by
    refine ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj_X1Y2⟩,
       Finset.disjoint_union_right.mpr ⟨hdisj_X2Y1, hdisj2⟩⟩, ?_⟩
    calc (X₁ ∪ X₂) ∪ (Y₁ ∪ Y₂)
        = (X₁ ∪ Y₁) ∪ (X₂ ∪ Y₂) := by ext w; simp only [Finset.mem_union]; tauto
      _ = Finset.univ := by rw [hunion1, hunion2, hS1_union]
  have hX_split : X₁ ∪ X₂ = ((X₁ \ {v}) ∪ (X₂ \ {v})) ∪ {v} := by
    ext w; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hw : w = v <;> simp [hw, hvX1]
  have hdisj_sdiff : Disjoint (X₁ \ {v}) (X₂ \ {v}) := hAB.mono hX1_sub hX2_sub
  have hv_disj_sdiff : Disjoint ((X₁ \ {v}) ∪ (X₂ \ {v})) {v} :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hdisj_Y12 : Disjoint Y₁ Y₂ := hAB.mono hY1_sub hY2_sub
  have hcut_X1 : G.cutEdgeCount X₁ Y₁ = G.cutEdgeCount (X₁ \ {v}) Y₁ + G.cutEdgeCount {v} Y₁ := by
    have hX1_eq : X₁ = (X₁ \ {v}) ∪ {v} := (Finset.sdiff_union_self_eq_union.trans
      (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hvX1))).symm
    conv_lhs => rw [hX1_eq]
    exact G.cutEdgeCount_union_left (Finset.disjoint_singleton_right.mpr (by simp)) Y₁
  have hcut_X2 : G.cutEdgeCount X₂ Y₂ = G.cutEdgeCount (X₂ \ {v}) Y₂ + G.cutEdgeCount {v} Y₂ := by
    have hX2_eq : X₂ = (X₂ \ {v}) ∪ {v} := (Finset.sdiff_union_self_eq_union.trans
      (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hvX2))).symm
    conv_lhs => rw [hX2_eq]
    exact G.cutEdgeCount_union_left (Finset.disjoint_singleton_right.mpr (by simp)) Y₂
  have hcut_total :
      G.cutEdgeCount (X₁ ∪ X₂) (Y₁ ∪ Y₂) =
        (G.cutEdgeCount (X₁ \ {v}) Y₁ + G.cutEdgeCount (X₁ \ {v}) Y₂) +
          (G.cutEdgeCount (X₂ \ {v}) Y₁ + G.cutEdgeCount (X₂ \ {v}) Y₂) +
          (G.cutEdgeCount {v} Y₁ + G.cutEdgeCount {v} Y₂) := by
    rw [hX_split, G.cutEdgeCount_union_left hv_disj_sdiff, G.cutEdgeCount_union_left hdisj_sdiff,
      G.cutEdgeCount_union_right (X₁ \ {v}) hdisj_Y12,
      G.cutEdgeCount_union_right (X₂ \ {v}) hdisj_Y12,
      G.cutEdgeCount_union_right {v} hdisj_Y12]
  have hmax := G.cutEdgeCount_le_maxCutSize hbip
  omega

end DeletionAndGluing

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness for `SimpleGraph.minBipartiteSubgraphSize`: on `4` vertices with `6` edges
(`K₄`), `minBipartiteSubgraphSize 4 6 = 4`. -/
theorem minBipartiteSubgraphSize_four_six : minBipartiteSubgraphSize 4 6 = 4 := by
  have htop_card : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have htop_max : (⊤ : SimpleGraph (Fin 4)).maxCutSize = 4 := by
    refine le_antisymm (Finset.sup_le fun X _ ↦ ?_) ?_
    · have hcut : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount X Xᶜ ≤ X.card * Xᶜ.card :=
        (⊤ : SimpleGraph (Fin 4)).card_interedges_le_mul X Xᶜ
      have hsum : (X.card : ℤ) + (Xᶜ.card : ℤ) = 4 := by
        exact_mod_cast (isBipartition_compl X).card_add_card
      have hprod : (X.card : ℤ) * (Xᶜ.card : ℤ) ≤ 4 := by
        nlinarith [sq_nonneg ((X.card : ℤ) - (Xᶜ.card : ℤ))]
      exact hcut.trans (by exact_mod_cast hprod)
    · have h4 : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0, 1} ({0, 1} : Finset (Fin 4))ᶜ = 4 := by
        decide
      exact h4 ▸ (⊤ : SimpleGraph (Fin 4)).cutEdgeCount_compl_le_maxCutSize {0, 1}
  refine le_antisymm (htop_max ▸ minBipartiteSubgraphSize_le (⊤ : SimpleGraph (Fin 4)) htop_card)
    (le_minBipartiteSubgraphSize (by decide) fun G decG hG ↦ ?_)
  have hGtop : G = ⊤ := by
    rw [← edgeFinset_inj]
    exact Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)
  subst hGtop
  rw [maxCutSize_congr_decidable (⊤ : SimpleGraph (Fin 4)) decG _]
  exact htop_max.ge

/-- Concrete witness for `SimpleGraph.card_edgeFinset_le_mul_sub_maxCutSize` on `cycleGraph 5`. -/
theorem card_edgeFinset_le_mul_sub_maxCutSize_cycleGraph_five :
    (cycleGraph 5).edgeFinset.card ≤
      Fintype.card (Fin 5) * (2 * (cycleGraph 5).maxCutSize - (cycleGraph 5).edgeFinset.card) :=
  (cycleGraph 5).card_edgeFinset_le_mul_sub_maxCutSize (by decide)

end Witnesses

end SimpleGraph
