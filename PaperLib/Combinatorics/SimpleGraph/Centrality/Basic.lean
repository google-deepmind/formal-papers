module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith

/-!
# Single-Edge Surgery, Vicinal Preorder, and Pairwise Network Stability

This module develops single-edge addition and deletion (`SimpleGraph.insertEdge`,
`SimpleGraph.removeEdge`) on simple graphs together with degree, reachability, distance, and
bridge identities, the Foldes–Hammer vicinal preorder (`SimpleGraph.VicinalLe`), the
Jackson–Wolinsky symmetric connection utility and asymptotic pairwise stability
(`SimpleGraph.connectionUtility`, `SimpleGraph.IsPairwiseStable`,
`SimpleGraph.IsAsymptoticallyPairwiseStable`), and the complete characterization of asymptotically
pairwise stable networks under degree centrality (`SimpleGraph.degreeCentrality`).

## Main declarations

* **Single-edge surgery**: `SimpleGraph.insertEdge`, `SimpleGraph.removeEdge`,
  `SimpleGraph.degree_insertEdge_left`, `SimpleGraph.degree_insertEdge_right`,
  `SimpleGraph.degree_insertEdge_of_ne`, `SimpleGraph.degree_removeEdge_left`,
  `SimpleGraph.degree_removeEdge_right`, `SimpleGraph.degree_removeEdge_of_ne`,
  `SimpleGraph.insertEdge_reachable_iff_of_reachable`, `SimpleGraph.insertEdge_dist_le`,
  `SimpleGraph.insertEdge_dist_eq_one`, `SimpleGraph.insertEdge_reachable_iff_of_not_reachable`,
  `SimpleGraph.removeEdge_reachable_iff_of_not_isBridge`,
  `SimpleGraph.removeEdge_reachable_iff_of_isBridge`.
* **Vicinal preorder**: `SimpleGraph.VicinalLe`, `SimpleGraph.vicinalLe_iff`,
  `SimpleGraph.vicinalLe_iff_sdiff_subset`, `SimpleGraph.VicinalLe.refl`,
  `SimpleGraph.VicinalLe.trans`, `SimpleGraph.VicinalLe.degree_le`.
* **Pairwise and asymptotic pairwise stability**: `SimpleGraph.connectionUtility`,
  `SimpleGraph.IsImprovingEdgeAddition`, `SimpleGraph.IsImprovingEdgeDeletion`,
  `SimpleGraph.IsPairwiseStable`, `SimpleGraph.IsAsymptoticallyPairwiseStable`,
  `SimpleGraph.isAsymptoticallyPairwiseStable_iff`,
  `SimpleGraph.isAsymptoticallyPairwiseStable_bot_iff`,
  `SimpleGraph.isAsymptoticallyPairwiseStable_top_iff`.
* **Degree centrality**: `SimpleGraph.degreeCentrality`,
  `SimpleGraph.isAsymptoticallyPairwiseStable_degreeCentrality_iff`.

## References

* S. Foldes and P. L. Hammer, *Split graphs*, Proc. 8th Southeastern Conf. Combinatorics, Graph
  Theory and Computing (1977), 311–315.
* L. C. Freeman, *Centrality in social networks: Conceptual clarification*, Social Networks 1
  (1978), 215–239.
* M. O. Jackson and A. Wolinsky, *A strategic model of social and economic networks*, J. Econom.
  Theory 71 (1996), 44–74.

This formalization relies only on standard Lean axioms.
* Gabriel Istrate, Cosmin Bonchiş, *Being Central on the Cheap: Stability in Heterogeneous
  Multiagent Centrality Games*, arXiv:2011.13163 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Single-Edge Surgery and Reachability/Distance Identities -/

section EdgeSurgery

variable {V : Type*}

/-- Insert an undirected edge `{i, j}` into a simple graph `G` (a no-op when `i = j`). -/
def insertEdge (G : SimpleGraph V) (i j : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(i, j)}

/-- Definitional expansion of `SimpleGraph.insertEdge`. -/
theorem insertEdge_def (G : SimpleGraph V) (i j : V) :
    G.insertEdge i j = G ⊔ SimpleGraph.fromEdgeSet {s(i, j)} := by rfl

/-- Adjacency in `G.insertEdge i j`. -/
@[simp, grind =]
theorem insertEdge_adj (G : SimpleGraph V) (i j u v : V) :
    (G.insertEdge i j).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ s(u, v) = s(i, j)) := by
  rw [insertEdge_def]; simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]; tauto

/-- `SimpleGraph.insertEdge` is symmetric in its endpoint arguments. -/
theorem insertEdge_comm (G : SimpleGraph V) (i j : V) : G.insertEdge i j = G.insertEdge j i := by
  ext u v; simp [Sym2.eq_swap]

/-- Inserting a self-loop leaves a simple graph unchanged. -/
@[simp, grind =]
theorem insertEdge_self (G : SimpleGraph V) (i : V) : G.insertEdge i i = G := by
  ext u v; simp only [insertEdge_adj, Sym2.eq_iff]; grind

/-- Inserting an already-present edge leaves `G` unchanged. -/
theorem insertEdge_eq_self_of_adj {G : SimpleGraph V} {i j : V} (h : G.Adj i j) :
    G.insertEdge i j = G := by
  ext u v; simp only [insertEdge_adj, or_iff_left_iff_imp]; rintro ⟨_, he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]

/-- `G` is a subgraph of `G.insertEdge i j`. -/
theorem le_insertEdge (G : SimpleGraph V) (i j : V) : G ≤ G.insertEdge i j := by
  rw [insertEdge_def]; exact le_sup_left

/-- Distinct endpoints become adjacent in `G.insertEdge i j`. -/
theorem insertEdge_adj_self (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    (G.insertEdge i j).Adj i j := (G.insertEdge_adj i j i j).mpr (Or.inr ⟨hij, rfl⟩)

/-- Inserting a missing edge between distinct vertices strictly enlarges `G`. -/
theorem lt_insertEdge {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    G < G.insertEdge i j := by rw [insertEdge_def]; exact G.lt_sup_edge i j hij hnadj

/-- Remove an undirected edge `{i, j}` from a simple graph `G`. -/
def removeEdge (G : SimpleGraph V) (i j : V) : SimpleGraph V := G.deleteEdges {s(i, j)}

/-- Definitional expansion of `SimpleGraph.removeEdge`. -/
theorem removeEdge_def (G : SimpleGraph V) (i j : V) :
    G.removeEdge i j = G.deleteEdges {s(i, j)} := by rfl

/-- Adjacency in `G.removeEdge i j`. -/
@[simp, grind =]
theorem removeEdge_adj (G : SimpleGraph V) (i j u v : V) :
    (G.removeEdge i j).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(i, j) := by
  rw [removeEdge_def]; simp [deleteEdges_adj]

/-- `SimpleGraph.removeEdge` is symmetric in its endpoint arguments. -/
theorem removeEdge_comm (G : SimpleGraph V) (i j : V) : G.removeEdge i j = G.removeEdge j i := by
  ext u v; simp [Sym2.eq_swap]

/-- Removing a self-pair leaves `G` unchanged. -/
@[simp, grind =]
theorem removeEdge_self (G : SimpleGraph V) (i : V) : G.removeEdge i i = G := by
  ext u v; simp only [removeEdge_adj, ne_eq, Sym2.eq_iff, or_self, and_iff_left_iff_imp]
  rintro hadj ⟨rfl, rfl⟩; exact G.loopless.irrefl _ hadj

/-- Removing a non-edge leaves `G` unchanged. -/
theorem removeEdge_eq_self_of_not_adj {G : SimpleGraph V} {i j : V} (h : ¬ G.Adj i j) :
    G.removeEdge i j = G := by
  ext u v; simp only [removeEdge_adj, ne_eq, and_iff_left_iff_imp]; intro hadj he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h hadj; exact h hadj.symm]

/-- `G.removeEdge i j` is a subgraph of `G`. -/
theorem removeEdge_le (G : SimpleGraph V) (i j : V) : G.removeEdge i j ≤ G := by
  rw [removeEdge_def]; exact G.deleteEdges_le _

/-- Removing an existing edge strictly shrinks `G`. -/
theorem removeEdge_lt {G : SimpleGraph V} {i j : V} (h : G.Adj i j) : G.removeEdge i j < G :=
  (G.removeEdge_le i j).lt_of_ne fun heq ↦ ((G.removeEdge_adj i j i j).mp (heq.symm ▸ h)).2 rfl

/-- Re-inserting a deleted edge restores `G`. -/
theorem insertEdge_removeEdge_of_adj {G : SimpleGraph V} {i j : V} (h : G.Adj i j) :
    (G.removeEdge i j).insertEdge i j = G := by
  ext u v; simp only [insertEdge_adj, removeEdge_adj]
  constructor
  · rintro (⟨hadj, _⟩ | ⟨_, he⟩)
    · exact hadj
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · intro hadj
    by_cases he : s(u, v) = s(i, j)
    · exact Or.inr ⟨hadj.ne, he⟩
    · exact Or.inl ⟨hadj, he⟩

/-- Deleting a newly inserted non-edge restores `G`. -/
theorem removeEdge_insertEdge_of_not_adj {G : SimpleGraph V} {i j : V} (h : ¬ G.Adj i j) :
    (G.insertEdge i j).removeEdge i j = G := by
  ext u v; simp only [removeEdge_adj, insertEdge_adj]
  refine ⟨fun ⟨h', hne⟩ ↦ h'.resolve_right fun ⟨_, he⟩ ↦ hne he,
    fun hadj ↦ ⟨Or.inl hadj, fun he ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h hadj; exact h hadj.symm]

/-- Inserting a missing edge `{i, j}` increases the degree of `i` by `1`. -/
theorem degree_insertEdge_left [Fintype V] (G : SimpleGraph V) {i j : V}
    [DecidableRel G.Adj] [DecidableRel (G.insertEdge i j).Adj]
    (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : (G.insertEdge i j).degree i = G.degree i + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hset : (G.insertEdge i j).neighborFinset i = insert j (G.neighborFinset i) := by
    ext k; simp only [mem_neighborFinset, Finset.mem_insert, insertEdge_adj, Sym2.eq_iff]; grind
  rw [hset, Finset.card_insert_of_notMem (by simpa [mem_neighborFinset] using hnadj)]

/-- Inserting a missing edge `{i, j}` increases the degree of `j` by `1`. -/
theorem degree_insertEdge_right [Fintype V] (G : SimpleGraph V) {i j : V}
    [DecidableRel G.Adj] [DecidableRel (G.insertEdge i j).Adj]
    (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : (G.insertEdge i j).degree j = G.degree j + 1 := by
  classical
  have hdeg : (G.insertEdge i j).degree j = (G.insertEdge j i).degree j := by
    rw [← ncard_neighborSet, ← ncard_neighborSet, G.insertEdge_comm i j]
  rw [hdeg]; exact G.degree_insertEdge_left hij.symm fun hji ↦ hnadj hji.symm

/-- Inserting `{i, j}` leaves the degree of every vertex `k ∉ {i, j}` unchanged. -/
theorem degree_insertEdge_of_ne [Fintype V] (G : SimpleGraph V) (i j k : V)
    [DecidableRel G.Adj] [DecidableRel (G.insertEdge i j).Adj] (hki : k ≠ i) (hkj : k ≠ j) :
    (G.insertEdge i j).degree k = G.degree k := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext x; simp only [mem_neighborFinset, insertEdge_adj, Sym2.eq_iff]; grind

/-- Removing an existing edge `{i, j}` decreases the degree of `i` by `1`. -/
theorem degree_removeEdge_left [Fintype V] (G : SimpleGraph V) {i j : V}
    [DecidableRel G.Adj] [DecidableRel (G.removeEdge i j).Adj] (hadj : G.Adj i j) :
    (G.removeEdge i j).degree i + 1 = G.degree i := by
  classical
  have hdeg := (G.removeEdge i j).degree_insertEdge_left hadj.ne (by simp [removeEdge_adj])
  have heq : ((G.removeEdge i j).insertEdge i j).degree i = G.degree i := by
    rw [← ncard_neighborSet, ← ncard_neighborSet, G.insertEdge_removeEdge_of_adj hadj]
  omega

/-- Removing an existing edge `{i, j}` decreases the degree of `j` by `1`. -/
theorem degree_removeEdge_right [Fintype V] (G : SimpleGraph V) {i j : V}
    [DecidableRel G.Adj] [DecidableRel (G.removeEdge i j).Adj] (hadj : G.Adj i j) :
    (G.removeEdge i j).degree j + 1 = G.degree j := by
  classical
  have hdeg : (G.removeEdge i j).degree j = (G.removeEdge j i).degree j := by
    rw [← ncard_neighborSet, ← ncard_neighborSet, G.removeEdge_comm i j]
  rw [hdeg]; exact G.degree_removeEdge_left hadj.symm

/-- Removing `{i, j}` leaves the degree of every vertex `k ∉ {i, j}` unchanged. -/
theorem degree_removeEdge_of_ne [Fintype V] (G : SimpleGraph V) (i j k : V)
    [DecidableRel G.Adj] [DecidableRel (G.removeEdge i j).Adj] (hki : k ≠ i) (hkj : k ≠ j) :
    (G.removeEdge i j).degree k = G.degree k := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext x; simp only [mem_neighborFinset, removeEdge_adj, ne_eq, Sym2.eq_iff]; grind

/-- Adding an edge between vertices already in the same connected component preserves reachability
between all vertex pairs. -/
theorem insertEdge_reachable_iff_of_reachable {G : SimpleGraph V} {i j : V}
    (hij : G.Reachable i j) (x y : V) :
    (G.insertEdge i j).Reachable x y ↔ G.Reachable x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      rcases (G.insertEdge_adj i j a b).mp hadj with hG | ⟨_, he⟩
      · exact hG.reachable.trans ih
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij.trans ih
        · exact hij.symm.trans ih
  · exact fun hr ↦ hr.mono (G.le_insertEdge i j)

/-- Adding an edge `{i, j}` weakly decreases every finite shortest-path distance among reachable
vertices. -/
theorem insertEdge_dist_le {G : SimpleGraph V} {i j x y : V} (hr : G.Reachable x y) :
    (G.insertEdge i j).dist x y ≤ G.dist x y :=
  (Hom.ofLE (G.le_insertEdge i j)).dist_le hr

/-- Inserting an edge `{i, j}` between distinct vertices sets their shortest-path distance
to `1`. -/
theorem insertEdge_dist_eq_one (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    (G.insertEdge i j).dist i j = 1 :=
  dist_eq_one_iff_adj.mpr (G.insertEdge_adj_self hij)

/-- Adding an edge `{i, j}` between vertices in different components connects precisely those pairs
previously reachable or bridging through `{i, j}`. -/
theorem insertEdge_reachable_iff_of_not_reachable {G : SimpleGraph V} {i j : V}
    (hnr : ¬ G.Reachable i j) (x y : V) :
    (G.insertEdge i j).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x i ∧ G.Reachable j y) ∨
        (G.Reachable x j ∧ G.Reachable i y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a b c hadj _ ih =>
      rcases (G.insertEdge_adj i j a b).mp hadj with hG | ⟨_, he⟩
      · rcases ih with hbc | ⟨hbi, hjc⟩ | ⟨hbj, hic⟩
        · exact Or.inl (hG.reachable.trans hbc)
        · exact Or.inr (Or.inl ⟨hG.reachable.trans hbi, hjc⟩)
        · exact Or.inr (Or.inr ⟨hG.reachable.trans hbj, hic⟩)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hjc | ⟨hji, _⟩ | ⟨_, hic⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, hjc⟩)
          · exact absurd hji.symm hnr
          · exact Or.inl hic
        · rcases ih with hic | ⟨_, hjc⟩ | ⟨hij, _⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, hic⟩)
          · exact Or.inl hjc
          · exact absurd hij hnr
  · intro h
    rcases h with hxy | ⟨hxi, hjy⟩ | ⟨hxj, hiy⟩
    · exact hxy.mono (G.le_insertEdge i j)
    · by_cases hij : i = j
      · subst hij; exact (hxi.trans hjy).mono (G.le_insertEdge i i)
      · exact (hxi.mono (G.le_insertEdge i j)).trans
          ((G.insertEdge_adj_self hij).reachable.trans (hjy.mono (G.le_insertEdge i j)))
    · by_cases hij : i = j
      · subst hij; exact (hxj.trans hiy).mono (G.le_insertEdge i i)
      · exact (hxj.mono (G.le_insertEdge i j)).trans
          ((G.insertEdge_adj_self hij).symm.reachable.trans (hiy.mono (G.le_insertEdge i j)))

/-- Deleting a non-bridge edge preserves reachability between all vertex pairs. -/
theorem removeEdge_reachable_iff_of_not_isBridge {G : SimpleGraph V} {i j : V}
    (hb : ¬ G.IsBridge s(i, j)) (x y : V) :
    (G.removeEdge i j).Reachable x y ↔ G.Reachable x y :=
  ⟨fun hr ↦ hr.mono (G.removeEdge_le i j),
    fun hr ↦ hr.reachable_deleteEdges_of_not_isBridge hb⟩

/-- Deleting a bridge edge `{i, j}` disconnects precisely those pairs whose `G`-connectivity
passed solely through `{i, j}`. -/
theorem removeEdge_reachable_iff_of_isBridge {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) (hb : G.IsBridge s(i, j)) (x y : V) :
    G.Reachable x y ↔
      (G.removeEdge i j).Reachable x y ∨
        ((G.removeEdge i j).Reachable x i ∧ (G.removeEdge i j).Reachable j y) ∨
        ((G.removeEdge i j).Reachable x j ∧ (G.removeEdge i j).Reachable i y) := by
  have hnr : ¬ (G.removeEdge i j).Reachable i j := isBridge_iff.mp hb
  conv_lhs => rw [← insertEdge_removeEdge_of_adj hadj]
  exact insertEdge_reachable_iff_of_not_reachable hnr x y

end EdgeSurgery

/-! ### 2. Foldes–Hammer Vicinal Preorder -/

section VicinalPreorder

variable {V : Type*}

/-- **Foldes–Hammer vicinal preorder**: `G.VicinalLe x y` (`x ≤_vic y`, read "`y` vicinally
dominates `x`") holds when `G.neighborSet x ⊆ insert y (G.neighborSet y)`. -/
def VicinalLe (G : SimpleGraph V) (x y : V) : Prop :=
  G.neighborSet x ⊆ insert y (G.neighborSet y)

/-- Definitional expansion of `SimpleGraph.VicinalLe`. -/
theorem vicinalLe_def (G : SimpleGraph V) (x y : V) :
    G.VicinalLe x y = (G.neighborSet x ⊆ insert y (G.neighborSet y)) := by rfl

/-- Membership characterization of `SimpleGraph.VicinalLe`. -/
@[simp, grind =]
theorem vicinalLe_iff {G : SimpleGraph V} {x y : V} :
    G.VicinalLe x y ↔ ∀ z, G.Adj x z → z = y ∨ G.Adj y z := by
  rw [vicinalLe_def]; simp [Set.subset_def]

/-- Equivalent punctured-neighborhood formulation of the vicinal preorder:
`G.VicinalLe x y ↔ G.neighborSet x \ {y} ⊆ G.neighborSet y \ {x}`. -/
theorem vicinalLe_iff_sdiff_subset {G : SimpleGraph V} {x y : V} :
    G.VicinalLe x y ↔ G.neighborSet x \ {y} ⊆ G.neighborSet y \ {x} := by
  rw [vicinalLe_iff, Set.subset_def]
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun h z ⟨hxz, hzy⟩ ↦
      ⟨(h z hxz).resolve_left hzy, fun hzx ↦ G.loopless.irrefl x (hzx ▸ hxz)⟩,
    fun h z hxz ↦ by
      by_cases hzy : z = y <;> [exact Or.inl hzy; exact Or.inr (h z ⟨hxz, hzy⟩).1]⟩

/-- Reflexivity of the vicinal preorder. -/
@[refl]
theorem VicinalLe.refl (G : SimpleGraph V) (x : V) : G.VicinalLe x x := by
  rw [vicinalLe_def]; exact Set.subset_insert x (G.neighborSet x)

/-- Transitivity of the Foldes–Hammer vicinal preorder on any simple graph. -/
theorem VicinalLe.trans {G : SimpleGraph V} {x y z : V}
    (hxy : G.VicinalLe x y) (hyz : G.VicinalLe y z) : G.VicinalLe x z := by
  rw [vicinalLe_iff] at hxy hyz ⊢; intro u hxu
  rcases hxy u hxu with rfl | hyu
  · rcases hyz x hxu.symm with rfl | hzx
    · exact Or.inr hxu
    · rcases hxy z hzx.symm with rfl | hyz_adj <;> [exact Or.inl rfl; exact Or.inr hyz_adj.symm]
  · exact hyz u hyu

/-- Vicinal domination implies degree monotonicity: if `G.VicinalLe x y`, then
`G.degree x ≤ G.degree y`. -/
theorem VicinalLe.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.VicinalLe x y) : G.degree x ≤ G.degree y := by
  classical
  have hcard := Finset.card_le_card (s := G.neighborFinset x \ {y}) (t := G.neighborFinset y \ {x})
    fun z hz ↦ by
      simpa [mem_neighborFinset] using
        vicinalLe_iff_sdiff_subset.mp h (by simpa [mem_neighborFinset] using hz)
  by_cases hadj : G.Adj x y
  · have hyx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
    have hxy : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hadj.symm
    have hdx : 1 ≤ G.degree x :=
      G.card_neighborFinset_eq_degree (v := x) ▸ Finset.one_le_card.mpr ⟨y, hyx⟩
    have hdy : 1 ≤ G.degree y :=
      G.card_neighborFinset_eq_degree (v := y) ▸ Finset.one_le_card.mpr ⟨x, hxy⟩
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyx),
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxy),
      Finset.card_singleton, Finset.card_singleton, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at hcard; omega
  · have hyx : y ∉ G.neighborFinset x := by simpa [mem_neighborFinset] using hadj
    have hxy : x ∉ G.neighborFinset y := by
      simpa [mem_neighborFinset] using fun h' : G.Adj y x ↦ hadj h'.symm
    simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hyx,
      Finset.erase_eq_of_notMem hxy, card_neighborFinset_eq_degree] using hcard

end VicinalPreorder

/-! ### 3. Jackson–Wolinsky Symmetric Connection Game and Asymptotic Pairwise Stability -/

section PairwiseStability

variable {V : Type*}

/-- **Jackson–Wolinsky symmetric connection utility**: vertex `i` receives benefit `C i G` minus
per-link maintenance cost `c * deg_G(i)`. -/
noncomputable def connectionUtility (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V)
    (i : V) : ℝ :=
  C i G - c * ((G.neighborSet i).ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.connectionUtility`. -/
theorem connectionUtility_def (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V) (i : V) :
    G.connectionUtility C c i = C i G - c * ((G.neighborSet i).ncard : ℝ) := by rfl

/-- Evaluation of `SimpleGraph.connectionUtility` under any `[DecidableRel G.Adj]` instance. -/
@[simp, grind =]
theorem connectionUtility_apply [Fintype V] (C : V → SimpleGraph V → ℝ) (c : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.connectionUtility C c i = C i G - c * (G.degree i : ℝ) := by
  rw [connectionUtility_def, G.ncard_neighborSet i]

/-- Adding a missing edge `{i, j}` (`i ≠ j`) is **pairwise improving** at link cost `c` if neither
endpoint loses connection utility and at least one endpoint strictly gains. -/
def IsImprovingEdgeAddition (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V)
    (i j : V) : Prop :=
  i ≠ j ∧ ¬ G.Adj i j ∧
    G.connectionUtility C c i ≤ (G.insertEdge i j).connectionUtility C c i ∧
    G.connectionUtility C c j ≤ (G.insertEdge i j).connectionUtility C c j ∧
    (G.connectionUtility C c i < (G.insertEdge i j).connectionUtility C c i ∨
      G.connectionUtility C c j < (G.insertEdge i j).connectionUtility C c j)

/-- Definitional expansion of `SimpleGraph.IsImprovingEdgeAddition`. -/
theorem isImprovingEdgeAddition_def (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V)
    (i j : V) :
    G.IsImprovingEdgeAddition C c i j =
      (i ≠ j ∧ ¬ G.Adj i j ∧
        G.connectionUtility C c i ≤ (G.insertEdge i j).connectionUtility C c i ∧
        G.connectionUtility C c j ≤ (G.insertEdge i j).connectionUtility C c j ∧
        (G.connectionUtility C c i < (G.insertEdge i j).connectionUtility C c i ∨
          G.connectionUtility C c j < (G.insertEdge i j).connectionUtility C c j)) := by rfl

/-- Logical characterization of `SimpleGraph.IsImprovingEdgeAddition`. -/
@[simp, grind =]
theorem isImprovingEdgeAddition_iff {C : V → SimpleGraph V → ℝ} {c : ℝ} {G : SimpleGraph V}
    {i j : V} :
    G.IsImprovingEdgeAddition C c i j ↔
      i ≠ j ∧ ¬ G.Adj i j ∧
        G.connectionUtility C c i ≤ (G.insertEdge i j).connectionUtility C c i ∧
        G.connectionUtility C c j ≤ (G.insertEdge i j).connectionUtility C c j ∧
        (G.connectionUtility C c i < (G.insertEdge i j).connectionUtility C c i ∨
          G.connectionUtility C c j < (G.insertEdge i j).connectionUtility C c j) := by
  rw [isImprovingEdgeAddition_def]

/-- Deleting an existing edge `{i, j}` is **unilaterally improving** at link cost `c` if at least
one endpoint strictly gains connection utility upon severing `{i, j}`. -/
def IsImprovingEdgeDeletion (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V)
    (i j : V) : Prop :=
  G.Adj i j ∧
    (G.connectionUtility C c i < (G.removeEdge i j).connectionUtility C c i ∨
      G.connectionUtility C c j < (G.removeEdge i j).connectionUtility C c j)

/-- Definitional expansion of `SimpleGraph.IsImprovingEdgeDeletion`. -/
theorem isImprovingEdgeDeletion_def (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V)
    (i j : V) :
    G.IsImprovingEdgeDeletion C c i j =
      (G.Adj i j ∧
        (G.connectionUtility C c i < (G.removeEdge i j).connectionUtility C c i ∨
          G.connectionUtility C c j < (G.removeEdge i j).connectionUtility C c j)) := by rfl

/-- Logical characterization of `SimpleGraph.IsImprovingEdgeDeletion`. -/
@[simp, grind =]
theorem isImprovingEdgeDeletion_iff {C : V → SimpleGraph V → ℝ} {c : ℝ} {G : SimpleGraph V}
    {i j : V} :
    G.IsImprovingEdgeDeletion C c i j ↔
      G.Adj i j ∧
        (G.connectionUtility C c i < (G.removeEdge i j).connectionUtility C c i ∨
          G.connectionUtility C c j < (G.removeEdge i j).connectionUtility C c j) := by
  rw [isImprovingEdgeDeletion_def]

/-- **Jackson–Wolinsky pairwise stability**: `G` admits neither a mutually beneficial missing-edge
addition nor a unilaterally beneficial existing-edge deletion at per-link cost `c`. -/
def IsPairwiseStable (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V) : Prop :=
  (∀ i j : V, ¬ G.IsImprovingEdgeAddition C c i j) ∧
    (∀ i j : V, ¬ G.IsImprovingEdgeDeletion C c i j)

/-- Definitional expansion of `SimpleGraph.IsPairwiseStable`. -/
theorem isPairwiseStable_def (C : V → SimpleGraph V → ℝ) (c : ℝ) (G : SimpleGraph V) :
    G.IsPairwiseStable C c =
      ((∀ i j : V, ¬ G.IsImprovingEdgeAddition C c i j) ∧
        (∀ i j : V, ¬ G.IsImprovingEdgeDeletion C c i j)) := by rfl

/-- Logical characterization of `SimpleGraph.IsPairwiseStable`. -/
@[simp, grind =]
theorem isPairwiseStable_iff {C : V → SimpleGraph V → ℝ} {c : ℝ} {G : SimpleGraph V} :
    G.IsPairwiseStable C c ↔
      (∀ i j : V, ¬ G.IsImprovingEdgeAddition C c i j) ∧
        (∀ i j : V, ¬ G.IsImprovingEdgeDeletion C c i j) := by
  rw [isPairwiseStable_def]

/-- **Asymptotic pairwise stability**: `G` is pairwise stable for all sufficiently small positive
link costs `0 < ε < ε₀`. -/
def IsAsymptoticallyPairwiseStable (C : V → SimpleGraph V → ℝ) (G : SimpleGraph V) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → G.IsPairwiseStable C ε

/-- Definitional expansion of `SimpleGraph.IsAsymptoticallyPairwiseStable`. -/
theorem isAsymptoticallyPairwiseStable_def (C : V → SimpleGraph V → ℝ) (G : SimpleGraph V) :
    G.IsAsymptoticallyPairwiseStable C =
      (∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → G.IsPairwiseStable C ε) := by rfl

/-- **Algebraic characterization of asymptotically pairwise stable networks**: on a finite vertex
type, `G` is asymptotically pairwise stable with respect to `C` if and only if
1. adding any missing edge `{i, j}` (`i ≠ j`) fails to strictly increase `C` at both endpoints, and
2. deleting any existing edge `{i, j}` strictly decreases `C` at both endpoints. -/
theorem isAsymptoticallyPairwiseStable_iff [Finite V] (C : V → SimpleGraph V → ℝ)
    (G : SimpleGraph V) :
    G.IsAsymptoticallyPairwiseStable C ↔
      (∀ i j : V, i ≠ j → ¬ G.Adj i j →
        C i (G.insertEdge i j) ≤ C i G ∨ C j (G.insertEdge i j) ≤ C j G) ∧
      (∀ i j : V, G.Adj i j →
        C i (G.removeEdge i j) < C i G ∧ C j (G.removeEdge i j) < C j G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isAsymptoticallyPairwiseStable_def]
  constructor
  · rintro ⟨ε₀, hε₀, hstab⟩
    refine ⟨fun i j hij hnadj ↦ ?_, fun i j hadj ↦ ?_⟩
    · by_contra! hboth
      let δ := min (C i (G.insertEdge i j) - C i G) (C j (G.insertEdge i j) - C j G)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hboth.1) (sub_pos.mpr hboth.2)
      let ε := min (ε₀ / 2) (δ / 2)
      have hε_δ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hε_i : ε < C i (G.insertEdge i j) - C i G := hε_δ.trans_le (min_le_left _ _)
      have hε_j : ε < C j (G.insertEdge i j) - C j G := hε_δ.trans_le (min_le_right _ _)
      have hdi : ((G.insertEdge i j).degree i : ℝ) = (G.degree i : ℝ) + 1 := by
        exact_mod_cast G.degree_insertEdge_left hij hnadj
      have hdj : ((G.insertEdge i j).degree j : ℝ) = (G.degree j : ℝ) + 1 := by
        exact_mod_cast G.degree_insertEdge_right hij hnadj
      have hlt_i : G.connectionUtility C ε i < (G.insertEdge i j).connectionUtility C ε i := by
        rw [connectionUtility_apply, connectionUtility_apply, hdi]; linarith
      have hlt_j : G.connectionUtility C ε j < (G.insertEdge i j).connectionUtility C ε j := by
        rw [connectionUtility_apply, connectionUtility_apply, hdj]; linarith
      exact (isPairwiseStable_iff.mp (hstab ε (lt_min (half_pos hε₀) (half_pos hδ))
        ((min_le_left _ _).trans_lt (half_lt_self hε₀)))).1 i j
        (isImprovingEdgeAddition_iff.mpr ⟨hij, hnadj, hlt_i.le, hlt_j.le, Or.inl hlt_i⟩)
    · have haux : ∀ u v : V, G.Adj u v → C u (G.removeEdge u v) < C u G := fun u v huv ↦ by
        by_contra! hge
        have hdu : ((G.removeEdge u v).degree u : ℝ) + 1 = (G.degree u : ℝ) := by
          exact_mod_cast G.degree_removeEdge_left huv
        have hlt_u : G.connectionUtility C (ε₀ / 2) u <
            (G.removeEdge u v).connectionUtility C (ε₀ / 2) u := by
          rw [connectionUtility_apply, connectionUtility_apply]; nlinarith [half_pos hε₀]
        exact (isPairwiseStable_iff.mp (hstab (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀))).2 u v
          (isImprovingEdgeDeletion_iff.mpr ⟨huv, Or.inl hlt_u⟩)
      exact ⟨haux i j hadj, G.removeEdge_comm i j ▸ haux j i hadj.symm⟩
  · rintro ⟨hadd, hdel⟩
    let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
    let f : V × V → ℝ := fun p ↦
      min (C p.1 G - C p.1 (G.removeEdge p.1 p.2)) (C p.2 G - C p.2 (G.removeEdge p.1 p.2))
    let ε₀ : ℝ := if hS : S.Nonempty then S.inf' hS f else 1
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]; split_ifs with hS
      · rw [Finset.lt_inf'_iff]; intro p hp
        have hadj := (Finset.mem_filter.mp hp).2
        exact lt_min (sub_pos.mpr (hdel p.1 p.2 hadj).1) (sub_pos.mpr (hdel p.1 p.2 hadj).2)
      · exact one_pos
    refine ⟨ε₀, hε₀_pos, fun ε _ hε_lt ↦
      isPairwiseStable_iff.mpr ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩⟩
    · obtain ⟨hij, hnadj, hle_i, hle_j, -⟩ := isImprovingEdgeAddition_iff.mp h
      have hdi : ((G.insertEdge i j).degree i : ℝ) = (G.degree i : ℝ) + 1 := by
        exact_mod_cast G.degree_insertEdge_left hij hnadj
      have hdj : ((G.insertEdge i j).degree j : ℝ) = (G.degree j : ℝ) + 1 := by
        exact_mod_cast G.degree_insertEdge_right hij hnadj
      rw [connectionUtility_apply, connectionUtility_apply, hdi] at hle_i
      rw [connectionUtility_apply, connectionUtility_apply, hdj] at hle_j
      rcases hadd i j hij hnadj with hi | hj <;> linarith
    · obtain ⟨hadj, hlt⟩ := isImprovingEdgeDeletion_iff.mp h
      have hp : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hε_f : ε < f (i, j) := hε_lt.trans_le (by
        dsimp only [ε₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨(i, j), hp⟩)]
        exact Finset.inf'_le f hp)
      have hε_i : ε < C i G - C i (G.removeEdge i j) := hε_f.trans_le (min_le_left _ _)
      have hε_j : ε < C j G - C j (G.removeEdge i j) := hε_f.trans_le (min_le_right _ _)
      have hdi : ((G.removeEdge i j).degree i : ℝ) + 1 = (G.degree i : ℝ) := by
        exact_mod_cast G.degree_removeEdge_left hadj
      have hdj : ((G.removeEdge i j).degree j : ℝ) + 1 = (G.degree j : ℝ) := by
        exact_mod_cast G.degree_removeEdge_right hadj
      rw [connectionUtility_apply, connectionUtility_apply,
        connectionUtility_apply, connectionUtility_apply] at hlt
      rcases hlt with hi | hj <;> nlinarith

/-- Asymptotic pairwise stability criterion specialized to the empty graph `⊥`. -/
theorem isAsymptoticallyPairwiseStable_bot_iff [Finite V] (C : V → SimpleGraph V → ℝ) :
    (⊥ : SimpleGraph V).IsAsymptoticallyPairwiseStable C ↔
      ∀ i j : V, i ≠ j →
        C i ((⊥ : SimpleGraph V).insertEdge i j) ≤ C i ⊥ ∨
          C j ((⊥ : SimpleGraph V).insertEdge i j) ≤ C j ⊥ := by
  simp [isAsymptoticallyPairwiseStable_iff]

/-- Asymptotic pairwise stability criterion specialized to the complete graph `⊤`. -/
theorem isAsymptoticallyPairwiseStable_top_iff [Finite V] (C : V → SimpleGraph V → ℝ) :
    (⊤ : SimpleGraph V).IsAsymptoticallyPairwiseStable C ↔
      ∀ i j : V, i ≠ j →
        C i ((⊤ : SimpleGraph V).removeEdge i j) < C i ⊤ ∧
          C j ((⊤ : SimpleGraph V).removeEdge i j) < C j ⊤ := by
  rw [isAsymptoticallyPairwiseStable_iff]
  exact ⟨fun h i j hij ↦ h.2 i j (by simpa using hij),
    fun h ↦ ⟨fun i j hij hnadj ↦ absurd (by simpa using hij) hnadj, fun i j hadj ↦ h i j hadj.ne⟩⟩

end PairwiseStability

/-! ### 4. Degree Centrality and Complete-Graph Stability -/

section DegreeCentrality

variable {V : Type*}

/-- **Degree centrality** `C_deg(i) = deg_G(i)`. -/
noncomputable def degreeCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  ((G.neighborSet i).ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.degreeCentrality`. -/
theorem degreeCentrality_def (G : SimpleGraph V) (i : V) :
    G.degreeCentrality i = ((G.neighborSet i).ncard : ℝ) := by rfl

/-- Evaluation of `SimpleGraph.degreeCentrality` under any `[DecidableRel G.Adj]` instance. -/
@[simp, grind =]
theorem degreeCentrality_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.degreeCentrality i = (G.degree i : ℝ) := by
  rw [degreeCentrality_def, G.ncard_neighborSet i]

/-- Degree centrality on the empty graph `⊥` is identically `0`. -/
@[simp, grind =]
theorem degreeCentrality_bot (i : V) : (⊥ : SimpleGraph V).degreeCentrality i = 0 := by
  rw [degreeCentrality_def]; simp

/-- Degree centrality on the complete graph `⊤` equals `|V| - 1`. -/
@[simp, grind =]
theorem degreeCentrality_top [Fintype V] (i : V) :
    (⊤ : SimpleGraph V).degreeCentrality i = ((Fintype.card V - 1 : ℕ) : ℝ) := by classical simp

/-- Under degree centrality, the unique asymptotically pairwise stable network on any finite
vertex type is the complete graph `⊤`. -/
theorem isAsymptoticallyPairwiseStable_degreeCentrality_iff [Finite V] (G : SimpleGraph V) :
    G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.degreeCentrality i) ↔ G = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isAsymptoticallyPairwiseStable_iff]
  constructor
  · rintro ⟨hadd, -⟩; ext i j; simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hij ↦ ?_⟩; by_contra hnadj
    have hdi : (G.insertEdge i j).degreeCentrality i = G.degreeCentrality i + 1 := by
      simp only [degreeCentrality_apply]; exact_mod_cast G.degree_insertEdge_left hij hnadj
    have hdj : (G.insertEdge i j).degreeCentrality j = G.degreeCentrality j + 1 := by
      simp only [degreeCentrality_apply]; exact_mod_cast G.degree_insertEdge_right hij hnadj
    rcases hadd i j hij hnadj with hi | hj <;> linarith
  · rintro rfl; refine ⟨fun i j hij hnadj ↦ absurd hij hnadj, fun i j hadj ↦ ?_⟩
    simp only [degreeCentrality_apply]
    exact ⟨by exact_mod_cast Nat.lt_of_succ_le ((⊤ : SimpleGraph V).degree_removeEdge_left hadj).le,
      by exact_mod_cast Nat.lt_of_succ_le ((⊤ : SimpleGraph V).degree_removeEdge_right hadj).le⟩

end DegreeCentrality

end SimpleGraph

end
