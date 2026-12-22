module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Split Graphs and the Földes–Hammer Characterization

This module develops the structural theory of split partitions, split graphs, the disjoint-edge
graph `2K₂`, self-complementarity, chordality and co-chordality, and the Földes–Hammer forbidden
induced-subgraph characterization on canonical `SimpleGraph` carriers:

1. **Split partitions, split graphs, and `2K₂` (`def:sd_split_graph`)**:
   `SimpleGraph.IsSplitPartition`, `SimpleGraph.IsSplit`, complement and union characterizations,
   `SimpleGraph.twoK2Graph`, and `SimpleGraph.twoK2GraphIsoComplCycleFour`.
2. **Self-complementarity, hereditary closure, and chordality (`prop:sd_split_basic`)**:
   `SimpleGraph.isSplit_compl`, `SimpleGraph.Embedding.isSplit`, `SimpleGraph.IsSplit.induce`,
   `SimpleGraph.IsSplit.isChordal`, `SimpleGraph.IsSplit.isChordal_compl`, and
   `SimpleGraph.IsSplit.isPerfect` on arbitrary vertex types `V : Type*`.
3. **Földes–Hammer theorem & separation witnesses (`thm:sd_foldes_hammer`)**:
   `SimpleGraph.isSplit_of_isEmpty_twoK2_c4_c5`,
   `SimpleGraph.isSplit_iff_isChordal_and_isChordal_compl`,
   `SimpleGraph.isSplit_iff_isEmpty_twoK2_c4_c5`, `SimpleGraph.tfae_isSplit`, nontrivial split
   witnesses (`diamondGraph`, `pathGraph 4`), and mutual independence of `{2K₂, C₄, C₅}`.

## Main declarations

- `SimpleGraph.IsSplitPartition`, `SimpleGraph.IsSplit`
- `SimpleGraph.twoK2Graph`, `SimpleGraph.twoK2GraphIsoComplCycleFour`,
  `SimpleGraph.isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl`
- `SimpleGraph.isSplit_compl`, `SimpleGraph.Embedding.isSplit`, `SimpleGraph.IsSplit.induce`
- `SimpleGraph.IsSplit.isChordal`, `SimpleGraph.IsSplit.isChordal_compl`,
  `SimpleGraph.IsSplit.isPerfect`
- `SimpleGraph.isSplit_of_isEmpty_twoK2_c4_c5`,
  `SimpleGraph.isSplit_iff_isChordal_and_isChordal_compl`,
  `SimpleGraph.isSplit_iff_isEmpty_twoK2_c4_c5`, `SimpleGraph.tfae_isSplit`
- `SimpleGraph.cycleGraphFiveIsoCompl`

## Source correspondence

- `def:sd_split_graph`: `SimpleGraph.IsSplitPartition`, `SimpleGraph.isSplitPartition_def`,
  `SimpleGraph.isSplitPartition_iff`, `SimpleGraph.IsSplitPartition.disjoint`,
  `SimpleGraph.IsSplitPartition.union_eq_univ`, `SimpleGraph.IsSplitPartition.isClique`,
  `SimpleGraph.IsSplitPartition.isIndepSet`, `SimpleGraph.IsSplitPartition.mem_or_mem`,
  `SimpleGraph.IsSplitPartition.eq_compl_right`,
  `SimpleGraph.IsSplitPartition.eq_compl_left`, `SimpleGraph.isSplitPartition_compl_right_iff`,
  `SimpleGraph.isSplitPartition_compl_left_iff`, `SimpleGraph.IsSplit`, `SimpleGraph.isSplit_def`,
  `SimpleGraph.isSplit_iff`, `SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl`,
  `SimpleGraph.isSplit_iff_exists_union_eq_univ`, `SimpleGraph.twoK2Graph`,
  `SimpleGraph.twoK2Graph_def`, `SimpleGraph.twoK2Graph_adj`,
  `SimpleGraph.twoK2GraphIsoComplCycleFour`,
  `SimpleGraph.isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl`.
- `prop:sd_split_basic`: `SimpleGraph.IsSplitPartition.compl`,
  `SimpleGraph.isSplitPartition_compl_iff`, `SimpleGraph.IsSplit.compl`,
  `SimpleGraph.isSplit_compl`, `SimpleGraph.isSplitPartition_bot`, `SimpleGraph.isSplit_bot`,
  `SimpleGraph.isSplitPartition_top`, `SimpleGraph.isSplit_top`,
  `SimpleGraph.Embedding.isSplitPartition`, `SimpleGraph.Embedding.isSplit`,
  `SimpleGraph.IsSplit.induce`, `SimpleGraph.Iso.isSplit_iff`, `SimpleGraph.IsSplit.isChordal`,
  `SimpleGraph.IsSplit.isChordal_compl`, `SimpleGraph.IsSplit.isPerfect`,
  `SimpleGraph.IsSplit.isPerfect_compl`, `SimpleGraph.IsSplit.isEmpty_twoK2Graph_embedding`,
  `SimpleGraph.IsSplit.isEmpty_cycleGraph_four_embedding`,
  `SimpleGraph.IsSplit.isEmpty_cycleGraph_five_embedding`.
- `thm:sd_foldes_hammer`: `SimpleGraph.isEmpty_forbidden_of_isChordal_and_compl`,
  `SimpleGraph.isSplit_of_isEmpty_twoK2_c4_c5`,
  `SimpleGraph.isSplit_iff_isChordal_and_isChordal_compl`,
  `SimpleGraph.isSplit_iff_isEmpty_twoK2_c4_c5`, `SimpleGraph.tfae_isSplit`,
  `SimpleGraph.isSplitPartition_diamondGraph`, `SimpleGraph.isSplit_diamondGraph`,
  `SimpleGraph.isSplitPartition_pathGraph_four`, `SimpleGraph.isSplit_pathGraph_four`,
  `SimpleGraph.isChordal_twoK2Graph`, `SimpleGraph.not_isChordal_compl_twoK2Graph`,
  `SimpleGraph.isEmpty_cycleGraph_four_embedding_twoK2Graph`,
  `SimpleGraph.isEmpty_cycleGraph_five_embedding_twoK2Graph`,
  `SimpleGraph.not_isSplit_twoK2Graph`, `SimpleGraph.isChordal_compl_cycleGraph_four`,
  `SimpleGraph.isEmpty_twoK2Graph_embedding_cycleGraph_four`,
  `SimpleGraph.isEmpty_cycleGraph_five_embedding_cycleGraph_four`,
  `SimpleGraph.not_isSplit_cycleGraph_four`, `SimpleGraph.cycleGraphFiveIsoCompl`,
  `SimpleGraph.not_isChordal_compl_cycleGraph_five`,
  `SimpleGraph.isEmpty_cycleGraph_four_embedding_cycleGraph_five`,
  `SimpleGraph.isEmpty_twoK2Graph_embedding_cycleGraph_five`,
  `SimpleGraph.not_isSplit_cycleGraph_five`.

## References

* Yaping Mao, Zhiwei Guo, Hongjian Lai, Haixing Zhao, *On the Equitable Vertex Arboricity of
  Graphs*, arXiv:1506.00132 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section Definitions

variable {V : Type*} {G : SimpleGraph V}

/-! ### Split partitions, split graphs, and the graph `2K₂` -/

/-- A pair `(K, I)` of vertex subsets is a split partition of `G` if `K` and `I` are disjoint,
cover `Set.univ`, `K` is a clique in `G`, and `I` is an independent set in `G`. -/
def IsSplitPartition (G : SimpleGraph V) (K I : Set V) : Prop :=
  Disjoint K I ∧ K ∪ I = Set.univ ∧ G.IsClique K ∧ G.IsIndepSet I

/-- Definitional expansion of `SimpleGraph.IsSplitPartition`. -/
lemma isSplitPartition_def (G : SimpleGraph V) (K I : Set V) :
    G.IsSplitPartition K I =
      (Disjoint K I ∧ K ∪ I = Set.univ ∧ G.IsClique K ∧ G.IsIndepSet I) := rfl

-- `@[simp]` omitted on `isSplitPartition_iff` so `isSplitPartition_compl_iff` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsSplitPartition`. -/
@[grind =]
theorem isSplitPartition_iff {K I : Set V} :
    G.IsSplitPartition K I ↔ Disjoint K I ∧ K ∪ I = Set.univ ∧ G.IsClique K ∧ G.IsIndepSet I :=
  Iff.rfl

/-- The clique part and independent part of a split partition are disjoint. -/
theorem IsSplitPartition.disjoint {K I : Set V} (h : G.IsSplitPartition K I) : Disjoint K I := h.1

/-- The clique part and independent part of a split partition cover `Set.univ`. -/
theorem IsSplitPartition.union_eq_univ {K I : Set V} (h : G.IsSplitPartition K I) :
    K ∪ I = Set.univ := h.2.1

/-- The first part `K` of a split partition `(K, I)` is a clique in `G`. -/
theorem IsSplitPartition.isClique {K I : Set V} (h : G.IsSplitPartition K I) : G.IsClique K :=
  h.2.2.1

/-- The second part `I` of a split partition `(K, I)` is an independent set in `G`. -/
theorem IsSplitPartition.isIndepSet {K I : Set V} (h : G.IsSplitPartition K I) : G.IsIndepSet I :=
  h.2.2.2

/-- Every vertex belongs to either `K` or `I` in a split partition `(K, I)`. -/
theorem IsSplitPartition.mem_or_mem {K I : Set V} (h : G.IsSplitPartition K I) (v : V) :
    v ∈ K ∨ v ∈ I := Set.eq_univ_iff_forall.mp h.union_eq_univ v

/-- In any split partition `(K, I)`, the independent part `I` equals `Kᶜ`. -/
theorem IsSplitPartition.eq_compl_right {K I : Set V} (h : G.IsSplitPartition K I) : I = Kᶜ :=
  Set.Subset.antisymm h.disjoint.subset_compl_left fun x hxK ↦ (h.mem_or_mem x).resolve_left hxK

/-- In any split partition `(K, I)`, the clique part `K` equals `Iᶜ`. -/
theorem IsSplitPartition.eq_compl_left {K I : Set V} (h : G.IsSplitPartition K I) : K = Iᶜ :=
  Set.Subset.antisymm h.disjoint.subset_compl_right fun x hxI ↦ (h.mem_or_mem x).resolve_right hxI

/-- `(K, Kᶜ)` is a split partition of `G` if and only if `K` is a clique and `Kᶜ` is an independent
set in `G`. -/
theorem isSplitPartition_compl_right_iff {K : Set V} :
    G.IsSplitPartition K Kᶜ ↔ G.IsClique K ∧ G.IsIndepSet Kᶜ :=
  ⟨fun h ↦ ⟨h.isClique, h.isIndepSet⟩,
    fun ⟨hK, hI⟩ ↦ ⟨disjoint_compl_right, Set.union_compl_self K, hK, hI⟩⟩

/-- `(Iᶜ, I)` is a split partition of `G` if and only if `Iᶜ` is a clique and `I` is an independent
set in `G`. -/
theorem isSplitPartition_compl_left_iff {I : Set V} :
    G.IsSplitPartition Iᶜ I ↔ G.IsClique Iᶜ ∧ G.IsIndepSet I :=
  ⟨fun h ↦ ⟨h.isClique, h.isIndepSet⟩,
    fun ⟨hK, hI⟩ ↦ ⟨disjoint_compl_left, Set.compl_union_self I, hK, hI⟩⟩

/-- A simple graph `G` is a split graph if it admits a split partition `(K, I)` into a clique `K`
and an independent set `I`. -/
def IsSplit (G : SimpleGraph V) : Prop := ∃ K I : Set V, G.IsSplitPartition K I

/-- Definitional expansion of `SimpleGraph.IsSplit`. -/
lemma isSplit_def (G : SimpleGraph V) : G.IsSplit = ∃ K I : Set V, G.IsSplitPartition K I := rfl

-- `@[simp]` omitted on `isSplit_iff` so `isSplit_bot`, `isSplit_top`, and `isSplit_compl` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsSplit`. -/
@[grind =]
theorem isSplit_iff : G.IsSplit ↔ ∃ K I : Set V, G.IsSplitPartition K I := Iff.rfl

/-- A simple graph `G` is split if and only if there exists a clique `K ⊆ V` whose complement `Kᶜ`
is an independent set in `G`. -/
theorem isSplit_iff_exists_isClique_isIndepSet_compl :
    G.IsSplit ↔ ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ :=
  ⟨fun ⟨K, _, h⟩ ↦ ⟨K, h.isClique, h.eq_compl_right ▸ h.isIndepSet⟩,
    fun ⟨K, hK, hI⟩ ↦ ⟨K, Kᶜ, isSplitPartition_compl_right_iff.mpr ⟨hK, hI⟩⟩⟩

/-- A simple graph `G` is split if and only if its vertex set is covered by a clique `K` and a
(not necessarily disjoint) independent set `I`. -/
theorem isSplit_iff_exists_union_eq_univ :
    G.IsSplit ↔ ∃ K I : Set V, K ∪ I = Set.univ ∧ G.IsClique K ∧ G.IsIndepSet I := by
  refine ⟨fun ⟨K, I, h⟩ ↦ ⟨K, I, h.union_eq_univ, h.isClique, h.isIndepSet⟩, ?_⟩
  rintro ⟨K, I, huniv, hK, hI⟩
  refine isSplit_iff_exists_isClique_isIndepSet_compl.mpr ⟨K, hK, hI.mono fun x hxK ↦ ?_⟩
  exact (Set.eq_univ_iff_forall.mp huniv x).resolve_left hxK

/-- The `4`-vertex graph `2K₂` consisting of two vertex-disjoint copies of `K₂`. -/
def twoK2Graph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))

/-- Decidable adjacency instance for `SimpleGraph.twoK2Graph`. -/
instance instDecidableRelTwoK2Graph : DecidableRel twoK2Graph.Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 2)).Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 2)).Adj u v))
  | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm

/-- Definitional expansion of `SimpleGraph.twoK2Graph`. -/
lemma twoK2Graph_def : twoK2Graph = ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := rfl

/-- Adjacency characterization of `SimpleGraph.twoK2Graph`. -/
@[grind =]
theorem twoK2Graph_adj {x y : Fin 2 ⊕ Fin 2} :
    twoK2Graph.Adj x y ↔
      (∃ u v : Fin 2, u ≠ v ∧ x = .inl u ∧ y = .inl v) ∨
        (∃ u v : Fin 2, u ≠ v ∧ x = .inr u ∧ y = .inr v) := by
  cases x <;> cases y <;> simp [twoK2Graph_def]

@[simp]
theorem twoK2Graph_adj_inl {u v : Fin 2} : twoK2Graph.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [twoK2Graph_def]

@[simp]
theorem twoK2Graph_adj_inr {u v : Fin 2} : twoK2Graph.Adj (.inr u) (.inr v) ↔ u ≠ v := by
  simp [twoK2Graph_def]

@[simp]
theorem not_twoK2Graph_adj_inl_inr (u v : Fin 2) : ¬ twoK2Graph.Adj (.inl u) (.inr v) :=
  not_adj_sum_inl_inr u v

@[simp]
theorem not_twoK2Graph_adj_inr_inl (u v : Fin 2) : ¬ twoK2Graph.Adj (.inr u) (.inl v) :=
  fun h ↦ not_adj_sum_inl_inr v u h.symm

/-- Explicit graph isomorphism `twoK2Graph ≃g (cycleGraph 4)ᶜ` sending `.inl 0 ↦ 0`, `.inl 1 ↦ 2`,
`.inr 0 ↦ 1`, and `.inr 1 ↦ 3`. -/
def twoK2GraphIsoComplCycleFour : twoK2Graph ≃g (cycleGraph 4)ᶜ where
  toFun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3
  invFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  left_inv := by rintro (u | u) <;> fin_cases u <;> rfl
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> decide

@[simp]
theorem twoK2GraphIsoComplCycleFour_inl_zero : twoK2GraphIsoComplCycleFour (.inl 0) = 0 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_inl_one : twoK2GraphIsoComplCycleFour (.inl 1) = 2 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_inr_zero : twoK2GraphIsoComplCycleFour (.inr 0) = 1 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_inr_one : twoK2GraphIsoComplCycleFour (.inr 1) = 3 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_symm_zero : twoK2GraphIsoComplCycleFour.symm 0 = .inl 0 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_symm_one : twoK2GraphIsoComplCycleFour.symm 1 = .inr 0 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_symm_two : twoK2GraphIsoComplCycleFour.symm 2 = .inl 1 := rfl

@[simp]
theorem twoK2GraphIsoComplCycleFour_symm_three : twoK2GraphIsoComplCycleFour.symm 3 = .inr 1 := rfl

/-- `twoK2Graph` embeds as an induced subgraph into `G` if and only if `cycleGraph 4` embeds as an
induced subgraph into `Gᶜ`. -/
theorem isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl :
    IsEmpty (twoK2Graph ↪g G) ↔ IsEmpty (cycleGraph 4 ↪g Gᶜ) := by
  refine ⟨fun h ↦ ⟨fun f ↦ ?_⟩, fun h ↦ ⟨fun f ↦ ?_⟩⟩
  · let f' : (cycleGraph 4)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
    exact h.false (f'.comp twoK2GraphIsoComplCycleFour.toEmbedding)
  · let f' : (cycleGraph 4)ᶜ ↪g G := f.comp twoK2GraphIsoComplCycleFour.symm.toEmbedding
    exact h.false (compl_compl (cycleGraph 4) ▸ Embedding.complEquiv f')

end Definitions

section BasicProperties

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Self-complementarity, hereditary closure, and chordality of split graphs -/

/-- Swapping `(K, I) ↦ (I, K)` sends a split partition of `G` to a split partition of `Gᶜ`. -/
theorem IsSplitPartition.compl {K I : Set V} (h : G.IsSplitPartition K I) :
    Gᶜ.IsSplitPartition I K :=
  ⟨h.disjoint.symm, Set.union_comm K I ▸ h.union_eq_univ,
    G.isClique_compl.mpr h.isIndepSet, G.isIndepSet_compl.mpr h.isClique⟩

/-- `(I, K)` is a split partition of `Gᶜ` if and only if `(K, I)` is a split partition of `G`. -/
@[simp]
theorem isSplitPartition_compl_iff {K I : Set V} :
    Gᶜ.IsSplitPartition I K ↔ G.IsSplitPartition K I :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsSplitPartition.compl⟩

/-- The complement `Gᶜ` of any split graph `G` is split. -/
theorem IsSplit.compl (hG : G.IsSplit) : Gᶜ.IsSplit := let ⟨K, I, h⟩ := hG; ⟨I, K, h.compl⟩

/-- `Gᶜ` is a split graph if and only if `G` is a split graph. -/
@[simp]
theorem isSplit_compl : Gᶜ.IsSplit ↔ G.IsSplit := ⟨fun h ↦ compl_compl G ▸ h.compl, IsSplit.compl⟩

/-- `(∅, Set.univ)` is a split partition of the edgeless graph `⊥`. -/
theorem isSplitPartition_bot : (⊥ : SimpleGraph V).IsSplitPartition ∅ Set.univ :=
  ⟨disjoint_bot_left, Set.empty_union _, isClique_empty, fun _ _ _ _ _ ↦ id⟩

/-- The edgeless graph `⊥` on any vertex type is split. -/
@[simp]
theorem isSplit_bot : (⊥ : SimpleGraph V).IsSplit := ⟨∅, Set.univ, isSplitPartition_bot⟩

/-- `(Set.univ, ∅)` is a split partition of the complete graph `⊤`. -/
theorem isSplitPartition_top : (⊤ : SimpleGraph V).IsSplitPartition Set.univ ∅ :=
  ⟨disjoint_bot_right, Set.union_empty _, IsClique.top _, Set.pairwise_empty _⟩

/-- The complete graph `⊤` on any vertex type is split. -/
@[simp]
theorem isSplit_top : (⊤ : SimpleGraph V).IsSplit := ⟨Set.univ, ∅, isSplitPartition_top⟩

/-- Pulling back a split partition `(K, I)` of `G` along an induced graph embedding `f : H ↪g G`
gives a split partition `(f ⁻¹' K, f ⁻¹' I)` of `H`. -/
theorem Embedding.isSplitPartition (f : H ↪g G) {K I : Set V} (h : G.IsSplitPartition K I) :
    H.IsSplitPartition (f ⁻¹' K) (f ⁻¹' I) := by
  refine ⟨h.disjoint.preimage f, ?_, ?_, ?_⟩
  · rw [← Set.preimage_union, h.union_eq_univ, Set.preimage_univ]
  · exact fun x hx y hy hne ↦ f.map_adj_iff.mp (h.isClique hx hy (f.injective.ne hne))
  · exact fun x hx y hy hne hadj ↦ h.isIndepSet hx hy (f.injective.ne hne) (f.map_adj_iff.mpr hadj)

/-- Pulling back along an induced graph embedding `H ↪g G` preserves splitness. -/
theorem Embedding.isSplit (f : H ↪g G) (hG : G.IsSplit) : H.IsSplit :=
  let ⟨K, I, h⟩ := hG; ⟨f ⁻¹' K, f ⁻¹' I, f.isSplitPartition h⟩

/-- Splitness is hereditary: every induced subgraph `G.induce S` of a split graph `G` is split. -/
theorem IsSplit.induce (hG : G.IsSplit) (S : Set V) : (G.induce S).IsSplit :=
  (Embedding.induce S).isSplit hG

/-- Splitness is invariant under graph isomorphism. -/
theorem Iso.isSplit_iff (e : G ≃g H) : G.IsSplit ↔ H.IsSplit :=
  ⟨e.symm.toEmbedding.isSplit, e.toEmbedding.isSplit⟩

/-- In a chordless simple cycle `c`, non-consecutive vertices `c.getVert i` and `c.getVert j`
(`i + 1 < j < c.length`, not the closing pair `(0, c.length - 1)`) are non-adjacent in `G`. -/
private lemma not_adj_getVert_of_isCycle_isChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < c.length) (hclose : ¬ (i = 0 ∧ j + 1 = c.length)) :
    ¬ G.Adj (c.getVert i) (c.getVert j) := by
  intro hadj
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
    (hcl.mem_edges (c.getVert_mem_support i) (c.getVert_mem_support j) hadj)
  rcases Sym2.eq_iff.mp heq with ⟨hik, hjk⟩ | ⟨hjk, hik⟩
  · have hi_eq : k = i := hc.getVert_injOn' (by simp; omega) (by simp; omega) hik
    by_cases hlast : k + 1 = c.length
    · rw [hlast, c.getVert_length] at hjk
      have hj0 : 0 = j := hc.getVert_injOn' (by simp; omega) (by simp; omega)
        (c.getVert_zero.trans hjk)
      omega
    · have hj_eq : k + 1 = j := hc.getVert_injOn' (by simp; omega) (by simp; omega) hjk
      omega
  · have hj_eq : k = j := hc.getVert_injOn' (by simp; omega) (by simp; omega) hjk
    by_cases hlast : k + 1 = c.length
    · rw [hlast, c.getVert_length] at hik
      have hi0 : 0 = i := hc.getVert_injOn' (by simp; omega) (by simp; omega)
        (c.getVert_zero.trans hik)
      exact hclose ⟨hi0.symm, by omega⟩
    · have hi_eq : k + 1 = i := hc.getVert_injOn' (by simp; omega) (by simp; omega) hik
      omega

/-- Every split graph `G` on an arbitrary vertex type `V` is chordal. -/
theorem IsSplit.isChordal (hG : G.IsSplit) : G.IsChordal := by
  rw [isChordal_iff]
  obtain ⟨K, I, hKI⟩ := hG
  intro u c hc hlen hcl
  have memK_of_adj {a b : V} (hab : G.Adj a b) (ha : a ∉ K) : b ∈ K :=
    (hKI.mem_or_mem b).resolve_right fun hbI ↦
      hKI.isIndepSet ((hKI.mem_or_mem a).resolve_left ha) hbI hab.ne hab
  have hn02 : ¬ G.Adj (c.getVert 0) (c.getVert 2) :=
    not_adj_getVert_of_isCycle_isChordless hc hcl (by omega) (by omega) (by omega)
  have hn13 : ¬ G.Adj (c.getVert 1) (c.getVert 3) :=
    not_adj_getVert_of_isCycle_isChordless hc hcl (by omega) (by omega) (by omega)
  have hne02 : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) h; omega
  have hne13 : c.getVert 1 ≠ c.getVert 3 := fun h ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) h; omega
  by_cases hv2 : c.getVert 2 ∈ K
  · by_cases hv0 : c.getVert 0 ∈ K
    · exact hn02 (hKI.isClique hv0 hv2 hne02)
    · have hv1 : c.getVert 1 ∈ K := memK_of_adj (c.adj_getVert_succ (by omega)) hv0
      by_cases hv3 : c.getVert 3 ∈ K
      · exact hn13 (hKI.isClique hv1 hv3 hne13)
      · rcases eq_or_lt_of_le hlen with h4 | h5
        · have hadj30 : G.Adj (c.getVert 3) (c.getVert 0) := by
            have h34 : G.Adj (c.getVert 3) (c.getVert 4) := c.adj_getVert_succ (by omega)
            rw [h4, c.getVert_length] at h34; simpa only [Walk.getVert_zero] using h34
          exact hv0 (memK_of_adj hadj30 hv3)
        · have hv4 : c.getVert 4 ∈ K := memK_of_adj (c.adj_getVert_succ (by omega)) hv3
          have hn24 : ¬ G.Adj (c.getVert 2) (c.getVert 4) :=
            not_adj_getVert_of_isCycle_isChordless hc hcl (by omega) (by omega) (by omega)
          have hne24 : c.getVert 2 ≠ c.getVert 4 := fun h ↦ by
            have := hc.getVert_injOn' (by simp; omega) (by simp; omega) h; omega
          exact hn24 (hKI.isClique hv2 hv4 hne24)
  · exact hn13 (hKI.isClique (memK_of_adj (c.adj_getVert_succ (by omega)).symm hv2)
      (memK_of_adj (c.adj_getVert_succ (by omega)) hv2) hne13)

/-- The complement `Gᶜ` of any split graph `G` on an arbitrary vertex type `V` is chordal. -/
theorem IsSplit.isChordal_compl (hG : G.IsSplit) : Gᶜ.IsChordal := hG.compl.isChordal

/-- Every split graph `G` on an arbitrary vertex type `V` is Berge-perfect. -/
theorem IsSplit.isPerfect (hG : G.IsSplit) : G.IsPerfect := hG.isChordal.isPerfect

/-- The complement `Gᶜ` of any split graph `G` on an arbitrary vertex type `V` is Berge-perfect. -/
theorem IsSplit.isPerfect_compl (hG : G.IsSplit) : Gᶜ.IsPerfect := hG.isChordal_compl.isPerfect

/-- No split graph contains `cycleGraph 4` as an induced subgraph. -/
theorem IsSplit.isEmpty_cycleGraph_four_embedding (hG : G.IsSplit) :
    IsEmpty (cycleGraph 4 ↪g G) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal) 4 le_rfl

/-- No split graph contains `cycleGraph 5` as an induced subgraph. -/
theorem IsSplit.isEmpty_cycleGraph_five_embedding (hG : G.IsSplit) :
    IsEmpty (cycleGraph 5 ↪g G) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal) 5 (by omega)

/-- No split graph contains `twoK2Graph` as an induced subgraph. -/
theorem IsSplit.isEmpty_twoK2Graph_embedding (hG : G.IsSplit) :
    IsEmpty (twoK2Graph ↪g G) :=
  isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
    hG.compl.isEmpty_cycleGraph_four_embedding

end BasicProperties

section FoldesHammer

variable {V : Type*} {G : SimpleGraph V}

/-! ### The Földes–Hammer forbidden induced-subgraph characterization -/

/-- Any simple graph `G` on an arbitrary vertex type `V` for which both `G` and `Gᶜ` are chordal
excludes induced copies of `twoK2Graph`, `cycleGraph 4`, and `cycleGraph 5`. -/
theorem isEmpty_forbidden_of_isChordal_and_compl (hG : G.IsChordal) (hGc : Gᶜ.IsChordal) :
    IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) :=
  ⟨isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
      ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hGc) 4 le_rfl),
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG) 4 le_rfl,
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG) 5 (by omega)⟩

/-- Package an induced graph embedding `H ↪g G` on a finite pattern `H` from pairwise inequality
and symmetric edge/non-edge obligations on strict pairs. -/
private def mkEmbeddingOfRel {W : Type*} {H : SimpleGraph W} [DecidableRel H.Adj]
    (fn : W → V) (hinj : ∀ x y, fn x = fn y → x = y)
    (hrel : ∀ x y, (H.Adj x y → G.Adj (fn x) (fn y)) ∧ (¬ H.Adj x y → ¬ G.Adj (fn x) (fn y))) :
    H ↪g G where
  toFun := fn
  inj' := hinj
  map_rel_iff' {x y} := by
    by_cases h : H.Adj x y
    · exact iff_of_true ((hrel x y).1 h) h
    · exact iff_of_false ((hrel x y).2 h) h

/-- Construct an induced embedding `twoK2Graph ↪g G` from two edges `{a, b}` and `{c, d}` with no
cross-edges between `{a, b}` and `{c, d}`. -/
private def twoK2GraphEmbeddingOfEdges {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) :
    twoK2Graph ↪g G :=
  let fn : Fin 2 ⊕ Fin 2 → V | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd)
  have had_ne : a ≠ d := fun h ↦ hac (h ▸ hcd.symm)
  have hbc_ne : b ≠ c := fun h ↦ hbd (h ▸ hcd)
  have hbd_ne : b ≠ d := fun h ↦ hbc (h ▸ hcd.symm)
  mkEmbeddingOfRel fn
    (by
      rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact hab.ne | exact hab.ne.symm | exact hcd.ne | exact hcd.ne.symm
          | exact hac_ne | exact hac_ne.symm | exact had_ne | exact had_ne.symm
          | exact hbc_ne | exact hbc_ne.symm | exact hbd_ne | exact hbd_ne.symm))
    (fun x y ↦ by
      have hba := hab.symm; have hdc := hcd.symm
      have hca : ¬ G.Adj c a := fun h ↦ hac h.symm; have hda : ¬ G.Adj d a := fun h ↦ had h.symm
      have hcb : ¬ G.Adj c b := fun h ↦ hbc h.symm; have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
      have haa := G.loopless.irrefl a; have hbb := G.loopless.irrefl b
      have hcc := G.loopless.irrefl c; have hdd := G.loopless.irrefl d
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

/-- Construct an induced embedding `cycleGraph 4 ↪g G` from four vertices `(v₀, v₁, v₂, v₃)` with
distinct diagonals, four cycle edges, and two diagonal non-edges. -/
private def cycleFourEmbeddingOfEdges {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G :=
  let fn : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  mkEmbeddingOfRel fn
    (fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
          | exact hne02 | exact hne02.symm | exact hne13 | exact hne13.symm))
    (fun i j ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
      have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
      have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
      have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
      have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
      fin_cases i <;> fin_cases j <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

/-- Construct an induced embedding `cycleGraph 5 ↪g G` from five vertices `(v₀, v₁, v₂, v₃, v₄)`
with five cycle edges and all five non-consecutive non-edges. -/
private def cycleFiveEmbeddingOfEdges {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃)
    (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄) :
    cycleGraph 5 ↪g G :=
  let fn : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have h02_ne : v₀ ≠ v₂ := fun h ↦ h03 (h ▸ h23)
  have h03_ne : v₀ ≠ v₃ := fun h ↦ h02 (h ▸ h23.symm)
  have h13_ne : v₁ ≠ v₃ := fun h ↦ h14 (h ▸ h34)
  have h14_ne : v₁ ≠ v₄ := fun h ↦ h13 (h ▸ h34.symm)
  have h24_ne : v₂ ≠ v₄ := fun h ↦ h02 (h ▸ h40.symm)
  mkEmbeddingOfRel fn
    (fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
          | exact h40.ne | exact h40.ne.symm | exact h02_ne | exact h02_ne.symm
          | exact h03_ne | exact h03_ne.symm | exact h13_ne | exact h13_ne.symm
          | exact h14_ne | exact h14_ne.symm | exact h24_ne | exact h24_ne.symm))
    (fun i j ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
      have h43 := h34.symm; have h04 := h40.symm
      have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
      have h30' : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
      have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
      have h41 : ¬ G.Adj v₄ v₁ := fun h ↦ h14 h.symm
      have h42 : ¬ G.Adj v₄ v₂ := fun h ↦ h24 h.symm
      have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
      have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
      have h44 := G.loopless.irrefl v₄
      fin_cases i <;> fin_cases j <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

/-- Twice the internal edge count of `G[S]`, expressed as the sum of internal degrees in `S`. -/
private def internalDegSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, #(S.filter (G.Adj u))

/-- Inserting `v ∉ R` increases `internalDegSum G` by `2 * #(R.filter (G.Adj v))`. -/
private lemma internalDegSum_insert [DecidableEq V] [DecidableRel G.Adj]
    {R : Finset V} {v : V} (hv : v ∉ R) :
    internalDegSum G (insert v R) = internalDegSum G R + 2 * #(R.filter (G.Adj v)) := by
  dsimp only [internalDegSum]
  rw [Finset.sum_insert hv]
  have hself : (insert v R).filter (G.Adj v) = R.filter (G.Adj v) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left hadj.ne', hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨.inr hw, hadj⟩⟩
  have hterm : ∀ u ∈ R, #((insert v R).filter (G.Adj u)) =
      #(R.filter (G.Adj u)) + if G.Adj v u then 1 else 0 := fun u _ ↦ by
    by_cases huv : G.Adj v u
    · have heq : (insert v R).filter (G.Adj u) = insert v (R.filter (G.Adj u)) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hw, hadj⟩ ↦ hw.elim .inl (fun hwR ↦ .inr ⟨hwR, hadj⟩),
          fun hw ↦ hw.elim (fun h ↦ ⟨.inl h, h ▸ huv.symm⟩) (fun ⟨hwR, hadj⟩ ↦ ⟨.inr hwR, hadj⟩)⟩
      have hvnot : v ∉ R.filter (G.Adj u) := fun h ↦ hv (Finset.mem_filter.mp h).1
      simp only [heq, Finset.card_insert_of_notMem hvnot, huv, ↓reduceIte]
    · have heq : (insert v R).filter (G.Adj u) = R.filter (G.Adj u) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun h ↦ huv (h ▸ hadj.symm), hadj⟩,
          fun ⟨hw, hadj⟩ ↦ ⟨.inr hw, hadj⟩⟩
      simp only [heq, huv, ↓reduceIte, add_zero]
  have hboole : (∑ u ∈ R, if G.Adj v u then 1 else 0) = #(R.filter (G.Adj v)) := by simp
  rw [hself, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hboole]
  omega

/-- Complement identity for a single-vertex swap between `K` and `I = Finset.univ \ K`. -/
private lemma compl_insert_erase_eq [Fintype V] [DecidableEq V] {K : Finset V} {k₀ x : V}
    (hk₀ : k₀ ∈ K) (hx : x ∉ K) :
    Finset.univ \ insert x (K.erase k₀) = insert k₀ ((Finset.univ \ K).erase x) := by
  ext w; by_cases hw1 : w = k₀ <;> by_cases hw2 : w = x <;> by_cases hwK : w ∈ K <;> simp_all

/-- Every vertex `z` outside a maximum clique `K` misses at least one neighbor in `K`. -/
private lemma nonempty_nonNeighbors_of_isNClique_cliqueNum [Finite V] [DecidableRel G.Adj]
    {K : Finset V} (hK : G.IsNClique G.cliqueNum K) {z : V} :
    (K.filter fun k ↦ ¬ G.Adj z k).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall : ∀ k ∈ K, G.Adj z k := fun k hk ↦ by
    by_contra hnadj
    exact Finset.notMem_empty k (hemp ▸ Finset.mem_filter.mpr ⟨hk, hnadj⟩)
  have hbig : G.IsNClique (G.cliqueNum + 1) (insert z K) := hK.insert hall
  have hle : #(insert z K) ≤ G.cliqueNum := hbig.isClique.card_le_cliqueNum
  rw [hbig.card_eq] at hle; omega

/-- Comparability of clique non-neighbor sets `A_x` and `A_y` for adjacent `x, y ∉ K` in a `C₄`-free
graph. -/
private lemma nonNeighbors_subset_or_subset [DecidableRel G.Adj]
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) {K : Finset V} (hK : G.IsClique K)
    {x y : V} (hx : x ∉ K) (hy : y ∉ K) (hxy : G.Adj x y) :
    (K.filter fun k ↦ ¬ G.Adj x k) ⊆ (K.filter fun k ↦ ¬ G.Adj y k) ∨
      (K.filter fun k ↦ ¬ G.Adj y k) ⊆ (K.filter fun k ↦ ¬ G.Adj x k) := by
  classical
  by_contra! hncmp
  obtain ⟨u, huAx, huAy⟩ := Finset.not_subset.mp hncmp.1
  obtain ⟨v, hvAy, hvAx⟩ := Finset.not_subset.mp hncmp.2
  obtain ⟨huK, hnxu⟩ := Finset.mem_filter.mp huAx
  obtain ⟨hvK, hnyv⟩ := Finset.mem_filter.mp hvAy
  have hyu : G.Adj y u := by by_contra h; exact huAy (Finset.mem_filter.mpr ⟨huK, h⟩)
  have hxv : G.Adj x v := by by_contra h; exact hvAx (Finset.mem_filter.mpr ⟨hvK, h⟩)
  have huv : G.Adj u v := hK huK hvK fun h ↦ hnxu (h ▸ hxv)
  have hxu_ne : x ≠ u := fun h ↦ hx (h.symm ▸ huK)
  have hvy_ne : v ≠ y := fun h ↦ hy (h ▸ hvK)
  exact hC4.false (cycleFourEmbeddingOfEdges hxu_ne hvy_ne
    hxv huv.symm hyu.symm hxy.symm hnxu fun h ↦ hnyv h.symm)

/-- Subsingleton intersection `#(A_x ∩ A_y) ≤ 1` for adjacent `x, y ∉ K` in a `2K₂`-free graph. -/
private lemma card_nonNeighbors_inter_le_one [DecidableEq V] [DecidableRel G.Adj]
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) {K : Finset V} (hK : G.IsClique K)
    {x y : V} (hxy : G.Adj x y) :
    #((K.filter fun k ↦ ¬ G.Adj x k) ∩ (K.filter fun k ↦ ¬ G.Adj y k)) ≤ 1 := by
  by_contra! hgt
  obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨huAx, huAy⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvAx, hvAy⟩ := Finset.mem_inter.mp hv
  obtain ⟨huK, hnxu⟩ := Finset.mem_filter.mp huAx
  obtain ⟨_, hnyu⟩ := Finset.mem_filter.mp huAy
  obtain ⟨hvK, hnxv⟩ := Finset.mem_filter.mp hvAx
  obtain ⟨_, hnyv⟩ := Finset.mem_filter.mp hvAy
  exact h2K2.false (twoK2GraphEmbeddingOfEdges hxy (hK huK hvK huv_ne) hnxu hnxv hnyu hnyv)

/-- **Földes–Hammer Theorem (converse direction)**: on a finite vertex type `V`, if none of
`twoK2Graph`, `cycleGraph 4`, or `cycleGraph 5` embeds as an induced subgraph into `G`, then `G` is
a split graph. -/
theorem isSplit_of_isEmpty_twoK2_c4_c5 [Finite V] (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) (hC5 : IsEmpty (cycleGraph 5 ↪g G)) : G.IsSplit := by
  cases nonempty_fintype V
  classical
  obtain ⟨K₀, hK₀⟩ := G.exists_isNClique_cliqueNum
  have hMne : (G.cliqueFinset G.cliqueNum).Nonempty := ⟨K₀, mem_cliqueFinset_iff.mpr hK₀⟩
  obtain ⟨K, hKM, hKmin⟩ := Finset.exists_min_image (G.cliqueFinset G.cliqueNum)
    (fun S ↦ internalDegSum G (Finset.univ \ S)) hMne
  have hK : G.IsNClique G.cliqueNum K := mem_cliqueFinset_iff.mp hKM
  let I : Finset V := Finset.univ \ K
  have hI_coe : (I : Set V) = (K : Set V)ᶜ := by ext v; simp [I]
  suffices hIndep : G.IsIndepSet (I : Set V) by
    exact isSplit_iff_exists_isClique_isIndepSet_compl.mpr ⟨K, hK.isClique, hI_coe ▸ hIndep⟩
  by_contra hnotIndep
  rw [IsIndepSet, Set.Pairwise] at hnotIndep; push Not at hnotIndep
  obtain ⟨x, hxI_set, y, hyI_set, hxy_ne, hxy⟩ := hnotIndep
  have hxK : x ∉ K := by simpa [I] using hxI_set
  have hyK : y ∉ K := by simpa [I] using hyI_set
  let A (w : V) : Finset V := K.filter fun k ↦ ¬ G.Adj w k
  wlog hsub : A x ⊆ A y generalizing x y
  · have hcmp := nonNeighbors_subset_or_subset hC4 hK.isClique hxK hyK hxy
    exact this y hyI_set x hxI_set hxy_ne.symm hxy.symm hyK hxK (hcmp.resolve_left hsub)
  have hcard_le : #(A x) ≤ 1 := by
    have h1 : #(A x ∩ A y) ≤ 1 := card_nonNeighbors_inter_le_one h2K2 hK.isClique hxy
    rwa [Finset.inter_eq_left.mpr hsub] at h1
  have hcard_pos : 0 < #(A x) :=
    Finset.card_pos.mpr (nonempty_nonNeighbors_of_isNClique_cliqueNum hK)
  obtain ⟨k₀, hAx_eq⟩ := Finset.card_eq_one.mp (by omega : #(A x) = 1)
  have hk₀_Ax : k₀ ∈ A x := by simp [hAx_eq]
  obtain ⟨hk₀K, hnadj_xk₀⟩ := Finset.mem_filter.mp hk₀_Ax
  have hnadj_yk₀ : ¬ G.Adj y k₀ := (Finset.mem_filter.mp (hsub hk₀_Ax)).2
  have hadj_x_other : ∀ w ∈ K \ {k₀}, G.Adj x w := fun w hw ↦ by
    obtain ⟨hwK, hwne⟩ := Finset.mem_sdiff.mp hw
    by_contra hnadj; exact hwne (hAx_eq ▸ Finset.mem_filter.mpr ⟨hwK, hnadj⟩)
  let K' : Finset V := insert x (K.erase k₀)
  have hK' : G.IsNClique G.cliqueNum K' := hK.insert_erase hadj_x_other hk₀K
  let R : Finset V := I.erase x
  have hI_eq : I = insert x R := (Finset.insert_erase (Finset.mem_coe.mp hxI_set)).symm
  have hxR : x ∉ R := Finset.notMem_erase x I
  have hk₀R : k₀ ∉ R := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hk₀K
  have hcost_le : internalDegSum G I ≤ internalDegSum G (Finset.univ \ K') :=
    hKmin K' (mem_cliqueFinset_iff.mpr hK')
  rw [hI_eq, internalDegSum_insert hxR, compl_insert_erase_eq hk₀K hxK,
    internalDegSum_insert hk₀R] at hcost_le
  have hnot_sub : ¬ (R.filter (G.Adj k₀) ⊆ R.filter (G.Adj x)) := fun hsubR ↦ by
    have hyR : y ∈ R := Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_coe.mp hyI_set⟩
    have hy_in : y ∈ R.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hyR, hxy⟩
    have hy_out : y ∉ R.filter (G.Adj k₀) := fun h ↦ hnadj_yk₀ (Finset.mem_filter.mp h).2.symm
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hsubR |>.mpr ⟨y, hy_in, hy_out⟩)
    omega
  obtain ⟨z, hz_in, hz_out⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hzR, hadj_k₀z⟩ := Finset.mem_filter.mp hz_in
  have hnadj_xz : ¬ G.Adj x z := fun h ↦ hz_out (Finset.mem_filter.mpr ⟨hzR, h⟩)
  have hzK : z ∉ K := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hzR)).2
  have hadj_yz : G.Adj y z := by
    by_contra hnadj_yz
    exact h2K2.false (twoK2GraphEmbeddingOfEdges hxy hadj_k₀z hnadj_xk₀ hnadj_xz
      hnadj_yk₀ hnadj_yz)
  obtain ⟨k₁, hk₁_Az⟩ := nonempty_nonNeighbors_of_isNClique_cliqueNum hK (z := z)
  obtain ⟨hk₁K, hnadj_zk₁⟩ := Finset.mem_filter.mp hk₁_Az
  have hk₁_ne_k₀ : k₁ ≠ k₀ := fun h ↦ hnadj_zk₁ (h ▸ hadj_k₀z.symm)
  have hadj_k₀k₁ : G.Adj k₀ k₁ := hK.isClique hk₀K hk₁K hk₁_ne_k₀.symm
  have hadj_xk₁ : G.Adj x k₁ :=
    hadj_x_other k₁ (Finset.mem_sdiff.mpr ⟨hk₁K, Finset.notMem_singleton.mpr hk₁_ne_k₀⟩)
  by_cases hadj_yk₁ : G.Adj y k₁
  · have hzk₁_ne : z ≠ k₁ := fun h ↦ hzK (h.symm ▸ hk₁K)
    have hk₀y_ne : k₀ ≠ y := fun h ↦ hyK (h ▸ hk₀K)
    exact hC4.false (cycleFourEmbeddingOfEdges hzk₁_ne hk₀y_ne
      hadj_k₀z.symm hadj_k₀k₁ hadj_yk₁.symm hadj_yz hnadj_zk₁ fun h ↦ hnadj_yk₀ h.symm)
  · exact hC5.false (cycleFiveEmbeddingOfEdges
      hadj_k₀z.symm hadj_k₀k₁ hadj_xk₁.symm hxy hadj_yz
      hnadj_zk₁ (fun h ↦ hnadj_xz h.symm) (fun h ↦ hnadj_xk₀ h.symm)
      (fun h ↦ hnadj_yk₀ h.symm) fun h ↦ hadj_yk₁ h.symm)

/-- **Földes–Hammer Characterization (chordal intersection)**: on a finite vertex type `V`, a
simple graph `G` is split if and only if both `G` and `Gᶜ` are chordal. -/
theorem isSplit_iff_isChordal_and_isChordal_compl [Finite V] :
    G.IsSplit ↔ G.IsChordal ∧ Gᶜ.IsChordal :=
  ⟨fun hG ↦ ⟨hG.isChordal, hG.isChordal_compl⟩, fun ⟨hG, hGc⟩ ↦
    let ⟨h2K2, hC4, hC5⟩ := isEmpty_forbidden_of_isChordal_and_compl hG hGc
    isSplit_of_isEmpty_twoK2_c4_c5 h2K2 hC4 hC5⟩

/-- **Földes–Hammer Characterization (forbidden induced subgraphs)**: on a finite vertex type `V`,
a simple graph `G` is split if and only if none of `twoK2Graph`, `cycleGraph 4`, or `cycleGraph 5`
embeds as an induced subgraph into `G`. -/
theorem isSplit_iff_isEmpty_twoK2_c4_c5 [Finite V] :
    G.IsSplit ↔
      IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) :=
  ⟨fun hG ↦ ⟨hG.isEmpty_twoK2Graph_embedding, hG.isEmpty_cycleGraph_four_embedding,
      hG.isEmpty_cycleGraph_five_embedding⟩,
    fun ⟨h2K2, hC4, hC5⟩ ↦ isSplit_of_isEmpty_twoK2_c4_c5 h2K2 hC4 hC5⟩

/-- **Földes–Hammer Three-Way Equivalence**: on a finite vertex type `V`, splitness of `G`,
simultaneous chordality of `G` and `Gᶜ`, and exclusion of induced `2K₂`, `C₄`, and `C₅` are all
equivalent. -/
theorem tfae_isSplit [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsSplit,
      G.IsChordal ∧ Gᶜ.IsChordal,
      IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G)] := by
  tfae_have 1 → 2 := fun hG ↦ ⟨hG.isChordal, hG.isChordal_compl⟩
  tfae_have 2 → 3 := fun ⟨hG, hGc⟩ ↦ isEmpty_forbidden_of_isChordal_and_compl hG hGc
  tfae_have 3 → 1 := fun ⟨h2K2, hC4, hC5⟩ ↦ isSplit_of_isEmpty_twoK2_c4_c5 h2K2 hC4 hC5
  tfae_finish

end FoldesHammer

section Witnesses

/-! ### Concrete split witnesses and minimality of `{2K₂, C₄, C₅}` -/

/-- `({1, 2}, {0, 3})` is a split partition of `diamondGraph`. -/
theorem isSplitPartition_diamondGraph :
    diamondGraph.IsSplitPartition ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) := by
  refine ⟨by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all,
    by ext x; fin_cases x <;> simp, ?_, ?_⟩ <;>
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all

/-- The `4`-vertex diamond graph `diamondGraph` is split. -/
theorem isSplit_diamondGraph : diamondGraph.IsSplit :=
  ⟨{1, 2}, {0, 3}, isSplitPartition_diamondGraph⟩

/-- `({1, 2}, {0, 3})` is a split partition of `pathGraph 4`. -/
theorem isSplitPartition_pathGraph_four :
    (pathGraph 4).IsSplitPartition ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) := by
  refine ⟨by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all,
    by ext x; fin_cases x <;> simp, ?_, ?_⟩ <;>
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]

/-- The `4`-vertex path graph `pathGraph 4` is split (separating split graphs from cographs). -/
theorem isSplit_pathGraph_four : (pathGraph 4).IsSplit :=
  ⟨{1, 2}, {0, 3}, isSplitPartition_pathGraph_four⟩

/-- `twoK2Graph` is chordal, being the disjoint sum of two complete graphs. -/
theorem isChordal_twoK2Graph : twoK2Graph.IsChordal := isChordal_top.sum isChordal_top

/-- The complement `twoK2Graphᶜ` is not chordal. -/
theorem not_isChordal_compl_twoK2Graph : ¬ twoK2Graphᶜ.IsChordal := fun h ↦
  (isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
    ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp h) 4 le_rfl)).false Embedding.refl

/-- `cycleGraph 4` does not embed as an induced subgraph into `twoK2Graph`. -/
theorem isEmpty_cycleGraph_four_embedding_twoK2Graph : IsEmpty (cycleGraph 4 ↪g twoK2Graph) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp isChordal_twoK2Graph) 4 le_rfl

/-- `cycleGraph 5` does not embed as an induced subgraph into `twoK2Graph`. -/
theorem isEmpty_cycleGraph_five_embedding_twoK2Graph : IsEmpty (cycleGraph 5 ↪g twoK2Graph) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp isChordal_twoK2Graph) 5 (by omega)

/-- `twoK2Graph` is not split (witnessing necessity of excluding `2K₂` even when `C₄` and `C₅` are
excluded and `G` is chordal). -/
theorem not_isSplit_twoK2Graph : ¬ twoK2Graph.IsSplit :=
  fun h ↦ h.isEmpty_twoK2Graph_embedding.false Embedding.refl

/-- `(cycleGraph 4)ᶜ` is chordal, being isomorphic to `twoK2Graph`. -/
theorem isChordal_compl_cycleGraph_four : (cycleGraph 4)ᶜ.IsChordal :=
  twoK2GraphIsoComplCycleFour.isChordal_iff.mp isChordal_twoK2Graph

/-- `twoK2Graph` does not embed as an induced subgraph into `cycleGraph 4`. -/
theorem isEmpty_twoK2Graph_embedding_cycleGraph_four : IsEmpty (twoK2Graph ↪g cycleGraph 4) :=
  isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
    ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp isChordal_compl_cycleGraph_four)
      4 le_rfl)

/-- `cycleGraph 5` does not embed as an induced subgraph into `cycleGraph 4`. -/
theorem isEmpty_cycleGraph_five_embedding_cycleGraph_four :
    IsEmpty (cycleGraph 5 ↪g cycleGraph 4) :=
  ⟨fun f ↦ absurd (Fintype.card_le_of_injective f f.injective) (by decide)⟩

/-- `cycleGraph 4` is not split (witnessing necessity of excluding `C₄` even when `2K₂` and `C₅`
are excluded and `Gᶜ` is chordal). -/
theorem not_isSplit_cycleGraph_four : ¬ (cycleGraph 4).IsSplit :=
  fun h ↦ h.isEmpty_cycleGraph_four_embedding.false Embedding.refl

/-- Explicit self-complementarity isomorphism `cycleGraph 5 ≃g (cycleGraph 5)ᶜ` given by `i ↦ 2 * i`
on `Fin 5` with inverse `j ↦ 3 * j`. -/
def cycleGraphFiveIsoCompl : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toFun i := 2 * i
  invFun j := 3 * j
  left_inv i := by fin_cases i <;> decide
  right_inv j := by fin_cases j <;> decide
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

@[simp] theorem cycleGraphFiveIsoCompl_apply (i : Fin 5) : cycleGraphFiveIsoCompl i = 2 * i := rfl

@[simp] theorem cycleGraphFiveIsoCompl_symm_apply (j : Fin 5) :
    cycleGraphFiveIsoCompl.symm j = 3 * j := rfl

/-- `(cycleGraph 5)ᶜ` is not chordal, being isomorphic to `cycleGraph 5`. -/
theorem not_isChordal_compl_cycleGraph_five : ¬ (cycleGraph 5)ᶜ.IsChordal :=
  fun h ↦ not_isChordal_cycleGraph_five (cycleGraphFiveIsoCompl.isChordal_iff.mpr h)

/-- `cycleGraph 4` does not embed as an induced subgraph into `cycleGraph 5`. -/
theorem isEmpty_cycleGraph_four_embedding_cycleGraph_five :
    IsEmpty (cycleGraph 4 ↪g cycleGraph 5) := by
  refine ⟨fun f ↦ ?_⟩
  have hab : f 1 ∈ (cycleGraph 5).neighborSet (f 0) := f.map_adj_iff.mpr (by decide)
  have had : f 3 ∈ (cycleGraph 5).neighborSet (f 0) := f.map_adj_iff.mpr (by decide)
  have hbc : f 2 ∈ (cycleGraph 5).neighborSet (f 1) := f.map_adj_iff.mpr (by decide)
  have hdc : f 2 ∈ (cycleGraph 5).neighborSet (f 3) := f.map_adj_iff.mpr (by decide)
  have hac : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hbd : f 1 ≠ f 3 := f.injective.ne (by decide)
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hab had hbc hdc
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d at hab had hbc hdc hac hbd
  rcases hab with rfl | rfl <;> rcases had with rfl | rfl
  · exact hbd rfl
  · rcases hbc with rfl | rfl <;> fin_cases a <;> revert hac hbd hdc <;> decide
  · rcases hbc with rfl | rfl <;> fin_cases a <;> revert hac hbd hdc <;> decide
  · exact hbd rfl

/-- `twoK2Graph` does not embed as an induced subgraph into `cycleGraph 5`. -/
theorem isEmpty_twoK2Graph_embedding_cycleGraph_five : IsEmpty (twoK2Graph ↪g cycleGraph 5) :=
  isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
    ⟨fun g ↦ isEmpty_cycleGraph_four_embedding_cycleGraph_five.false
      (cycleGraphFiveIsoCompl.symm.toEmbedding.comp g)⟩

/-- `cycleGraph 5` is not split (witnessing necessity of excluding `C₅` even when `2K₂` and `C₄`
are excluded). -/
theorem not_isSplit_cycleGraph_five : ¬ (cycleGraph 5).IsSplit :=
  fun h ↦ h.isEmpty_cycleGraph_five_embedding.false Embedding.refl

end Witnesses

end SimpleGraph
